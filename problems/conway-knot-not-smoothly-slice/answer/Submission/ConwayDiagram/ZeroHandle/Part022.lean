import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_sssp_half_sector_conformity_and_exhaustion : ∀ (n : ℕ) (isBdry : Finset (Fin n) → Prop)
      (DVerts : Finset (Fin n))
      (qPos : Fin n → ℝ × ℝ)
      (dTris : List (Fin n × Fin n × Fin n))
      (g₁ : ℝ × ℝ → (Fin n → ℝ))
      (zs : List (Fin n))
      (u : Fin n),
      u ∈ DVerts →
      IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) →
      (∀ x : Fin n, x ∈ DVerts ↔ ∃ τ ∈ dTris, x ∈ dTriFinset τ) →
      (∀ τ ∈ dTris, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
          α • simpBarycenter n {τ.1} + β • simpBarycenter n {τ.2.1} +
            γ • simpBarycenter n {τ.2.2}) →
      (∀ x ∈ DVerts, ∀ y ∈ DVerts, x ≠ y →
        (∃ τ ∈ dTris, ({x, y} : Finset (Fin n)) ⊆ dTriFinset τ) →
        ((∃ f : Finset (Fin n), isBdry f ∧ ({x, y} : Finset (Fin n)) ⊆ f) ↔
          segment ℝ (qPos x) (qPos y) ⊆
            {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1})) →
      (zs.Nodup ∧ u ∉ zs ∧ (∀ w ∈ zs, w ∈ DVerts) ∧
        (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
          3 ≤ zs.length ∧
          (∀ w ∈ DVerts, w ≠ u →
            (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin n)) ⊆ dTriFinset τ)) ∧
          (∀ k : Fin zs.length,
            let w₁ := zs[k.val]'k.isLt
            let w₂ := zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
            0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
            ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂})) ∧
        (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
          2 ≤ zs.length ∧
          (∀ w ∈ DVerts, w ≠ u →
            (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin n)) ⊆ dTriFinset τ)) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < zs.length,
            let w₁ := zs[k]'(by omega)
            let w₂ := zs[k + 1]'hk
            0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
            ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}) ∧
          (∀ k : Fin zs.length,
            (∃ f : Finset (Fin n), isBdry f ∧ ({u, zs[k.val]'k.isLt} : Finset (Fin n)) ⊆ f) ↔
              (k.val = 0 ∨ k.val + 1 = zs.length)))) →
      let num_sec := if max (|(qPos u).1|) (|(qPos u).2|) < 1 then zs.length else zs.length - 1
      max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 ∧
      (∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
        let m_e := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
        let c_τ := dTriCentroid2D qPos τ
        det2D (m_e - qPos u) (c_τ - qPos u) ≠ 0 ∧
        (∀ p ∈ segment ℝ m_e c_τ,
          max (|p.1|) (|p.2|) = 1 ↔
            (p = m_e ∧ ∃ f : Finset (Fin n), isBdry f ∧ ({u, v} : Finset (Fin n)) ⊆ f))) ∧
      (∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
       ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
        (v₁ ≠ v₂ ∨ dTriFinset τ₁ ≠ dTriFinset τ₂) →
        let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
        let c₁ := dTriCentroid2D qPos τ₁
        let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
        let c₂ := dTriCentroid2D qPos τ₂
        (∀ p : ℝ × ℝ,
          (∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            p = μ₀ • qPos u + μ₁ • m₁ + μ₂ • c₁) →
          ¬ (∃ ν₀ ν₁ ν₂ : ℝ, 0 < ν₀ ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ ν₀ + ν₁ + ν₂ = 1 ∧
            p = ν₀ • qPos u + ν₁ • m₂ + ν₂ • c₂)) ∧
        (∀ p ∈ segment ℝ m₁ c₁ ∩ segment ℝ m₂ c₂,
          (dTriFinset τ₁ = dTriFinset τ₂ ∧ p = c₁) ∨ (v₁ = v₂ ∧ p = m₁))) ∧
      (∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
       ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
        let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
        let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
        let c₂ := dTriCentroid2D qPos τ₂
        (v₁ ≠ v₂ → segment ℝ (qPos u) m₁ ∩ segment ℝ (qPos u) m₂ ⊆ {qPos u}) ∧
        (∀ p ∈ segment ℝ (qPos u) m₁ ∩ segment ℝ m₂ c₂, v₁ = v₂ ∧ p = m₁)) ∧
      1 ≤ num_sec ∧
      (∀ r : ℕ, r < num_sec →
        ∃ hr : r < zs.length ∧ (r + 1) % zs.length < zs.length,
          let w₁ := zs[r]'hr.1
          let w₂ := zs[(r + 1) % zs.length]'hr.2
          u ≠ w₁ ∧ u ≠ w₂ ∧ w₁ ≠ w₂ ∧
          0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
          ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}) ∧
      (∀ r₁ r₂ : ℕ,
        ∀ hr₁ : r₁ < zs.length ∧ (r₁ + 1) % zs.length < zs.length,
        ∀ hr₂ : r₂ < zs.length ∧ (r₂ + 1) % zs.length < zs.length,
        r₁ < num_sec → r₂ < num_sec → r₁ ≠ r₂ →
        ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin n)) ≠
          {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2}) ∧
      (∀ τ ∈ dTris, u ∈ dTriFinset τ →
        ∃ r : ℕ, r < num_sec ∧
          ∃ hr : r < zs.length ∧ (r + 1) % zs.length < zs.length,
            dTriFinset τ = {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2}) :=
by
  intro n isBdry DVerts qPos dTris g₁ zs u hu hSqTri hDVertsIff hdTriG1 hEdgeBdryIff hFan num_sec
  rcases hFan with ⟨hzs_nodup, hu_not_zs, hzs_sub, hzs_int, hzs_bdry⟩
  have h_abs_one : ∀ {x : ℝ}, |x| = 1 → x = 1 ∨ x = -1 := by
    intro x hx
    rcases le_or_gt 0 x with h0 | h0
    · left; rw [abs_of_nonneg h0] at hx; exact hx
    · right; rw [abs_of_neg h0] at hx; linarith
  have hConvSq : ∀ {p₁ p₂ : ℝ × ℝ} {θ : ℝ},
      p₁ ∈ closedSquare2 1 → p₂ ∈ closedSquare2 1 → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) • p₁ + θ • p₂ ∈ closedSquare2 1 := by
    intro p₁ p₂ θ hp₁ hp₂ hθ0 hθ1
    have h1θ : 0 ≤ 1 - θ := by linarith
    rcases abs_le.mp hp₁.1 with ⟨h1a, h1b⟩
    rcases abs_le.mp hp₁.2 with ⟨h1c, h1d⟩
    rcases abs_le.mp hp₂.1 with ⟨h2a, h2b⟩
    rcases abs_le.mp hp₂.2 with ⟨h2c, h2d⟩
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> dsimp
    · linarith [mul_le_mul_of_nonneg_left h1a h1θ, mul_le_mul_of_nonneg_left h2a hθ0]
    · linarith [mul_le_mul_of_nonneg_left h1b h1θ, mul_le_mul_of_nonneg_left h2b hθ0]
    · linarith [mul_le_mul_of_nonneg_left h1c h1θ, mul_le_mul_of_nonneg_left h2c hθ0]
    · linarith [mul_le_mul_of_nonneg_left h1d h1θ, mul_le_mul_of_nonneg_left h2d hθ0]
  have hSumTriple : ∀ {M : Type} [AddCommMonoid M] (f : Fin n → M) {a b c : Fin n},
      a ≠ b → a ≠ c → b ≠ c →
      ∑ x ∈ ({a, b, c} : Finset (Fin n)), f x = f a + f b + f c := by
    intro M _ f a b c hab hac hbc
    have ha_not : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
    rw [Finset.sum_insert ha_not, Finset.sum_pair hbc, ← add_assoc]
  have hCardTriple : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c →
      ({a, b, c} : Finset (Fin n)).card = 3 := by
    intro a b c hab hac hbc
    have ha_not : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc]
  have hTriProps : ∀ τ ∈ dTris,
      0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) ∧
      (τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2) ∧
      (dTriFinset τ).card = 3 ∧
      (∀ x ∈ dTriFinset τ, x ∈ DVerts ∧ qPos x ∈ closedSquare2 1) ∧
      (|(dTriCentroid2D qPos τ).1| < 1 ∧ |(dTriCentroid2D qPos τ).2| < 1) := by
    intro τ hτ
    have hDet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSqTri.1 _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have hDist : τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro hEq <;> rw [hEq] at hDet <;> (dsimp [det2D] at hDet; linarith)
    have hCard : (dTriFinset τ).card = 3 := hCardTriple hDist.1 hDist.2.1 hDist.2.2
    have hVerts : ∀ x ∈ dTriFinset τ, x ∈ DVerts ∧ qPos x ∈ closedSquare2 1 := by
      intro x hx
      refine ⟨(hDVertsIff x).mpr ⟨τ, hτ, hx⟩, ?_⟩
      have hqx_mem : qPos x ∈ ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) := by
        dsimp [dTriFinset] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      have hqx_hull : qPos x ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) :=
        subset_convexHull ℝ ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) hqx_mem
      rw [hSqTri.2.2]
      exact ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2), List.mem_map.mpr ⟨τ, hτ, rfl⟩, hqx_hull⟩
    have hq1 := (hVerts τ.1 (by simp [dTriFinset])).2
    have hq2 := (hVerts τ.2.1 (by simp [dTriFinset])).2
    have hq3 := (hVerts τ.2.2 (by simp [dTriFinset])).2
    rcases abs_le.mp hq1.1 with ⟨h1x_lo, h1x_hi⟩
    rcases abs_le.mp hq1.2 with ⟨h1y_lo, h1y_hi⟩
    rcases abs_le.mp hq2.1 with ⟨h2x_lo, h2x_hi⟩
    rcases abs_le.mp hq2.2 with ⟨h2y_lo, h2y_hi⟩
    rcases abs_le.mp hq3.1 with ⟨h3x_lo, h3x_hi⟩
    rcases abs_le.mp hq3.2 with ⟨h3y_lo, h3y_hi⟩
    have hCent : |(dTriCentroid2D qPos τ).1| < 1 ∧ |(dTriCentroid2D qPos τ).2| < 1 := by
      refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> dsimp [dTriCentroid2D]
      · by_contra hle
        have e1 : (qPos τ.1).1 = -1 := by linarith
        have e2 : (qPos τ.2.1).1 = -1 := by linarith
        have e3 : (qPos τ.2.2).1 = -1 := by linarith
        dsimp [det2D] at hDet; rw [e1, e2, e3] at hDet; linarith
      · by_contra hge
        have e1 : (qPos τ.1).1 = 1 := by linarith
        have e2 : (qPos τ.2.1).1 = 1 := by linarith
        have e3 : (qPos τ.2.2).1 = 1 := by linarith
        dsimp [det2D] at hDet; rw [e1, e2, e3] at hDet; linarith
      · by_contra hle
        have e1 : (qPos τ.1).2 = -1 := by linarith
        have e2 : (qPos τ.2.1).2 = -1 := by linarith
        have e3 : (qPos τ.2.2).2 = -1 := by linarith
        dsimp [det2D] at hDet; rw [e1, e2, e3] at hDet; linarith
      · by_contra hge
        have e1 : (qPos τ.1).2 = 1 := by linarith
        have e2 : (qPos τ.2.1).2 = 1 := by linarith
        have e3 : (qPos τ.2.2).2 = 1 := by linarith
        dsimp [det2D] at hDet; rw [e1, e2, e3] at hDet; linarith
    exact ⟨hDet, hDist, hCard, hVerts, hCent⟩
  have hu_max_le : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := by
    obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := (hDVertsIff u).mp hu
    have hqu := ((hTriProps τ₀ hτ₀).2.2.2.1 u hu_τ₀).2
    exact max_le hqu.1 hqu.2
  have hThirdVert : ∀ {τ : Fin n × Fin n × Fin n}, τ ∈ dTris →
      u ∈ dTriFinset τ → ∀ {v : Fin n}, v ∈ dTriFinset τ \ {u} →
      ∃ z : Fin n, u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ dTriFinset τ = {u, v, z} := by
    intro τ hτ hu_τ v hv_sd
    have hv_τ : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sd).1
    have hvu : v ≠ u := by simpa using (Finset.mem_sdiff.mp hv_sd).2
    have huv : u ≠ v := hvu.symm
    have hcard_τ : (dTriFinset τ).card = 3 := (hTriProps τ hτ).2.2.1
    have hsub_uv : ({u, v} : Finset (Fin n)) ⊆ dTriFinset τ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hne_uv : ({u, v} : Finset (Fin n)) ≠ dTriFinset τ := by
      intro hEq
      have hc := congrArg Finset.card hEq
      rw [Finset.card_pair huv, hcard_τ] at hc
      omega
    obtain ⟨z, hz_τ, hz_not⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_uv, hne_uv⟩)
    have huz : u ≠ z := fun h => hz_not (by simp [h])
    have hvz : v ≠ z := fun h => hz_not (by simp [h])
    have hsub3 : ({u, v, z} : Finset (Fin n)) ⊆ dTriFinset τ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u, v, z} : Finset (Fin n)).card = 3 := hCardTriple huv huz hvz
    have hEq3 : ({u, v, z} : Finset (Fin n)) = dTriFinset τ :=
      Finset.eq_of_subset_of_card_le hsub3 (by omega)
    exact ⟨z, huv, huz, hvz, hEq3.symm⟩
  have hUnordEval : ∀ {τ : Fin n × Fin n × Fin n}, τ ∈ dTris →
      ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c → dTriFinset τ = {a, b, c} →
      dTriCentroid2D qPos τ = (1 / 3 : ℝ) • qPos a + (1 / 3 : ℝ) • qPos b + (1 / 3 : ℝ) • qPos c ∧
      det2D (qPos b - qPos a) (qPos c - qPos a) ≠ 0 ∧
      (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 → ∀ i : Fin n,
        g₁ (α • qPos a + β • qPos b + γ • qPos c) i =
          (if i = a then α else 0) + (if i = b then β else 0) + (if i = c then γ else 0)) := by
    intro τ hτ a b c hab hac hbc hdτ
    obtain ⟨hDet, ⟨h12, h13, h23⟩, _, _, _⟩ := hTriProps τ hτ
    refine ⟨?_, ?_, ?_⟩
    · have hSum : qPos τ.1 + qPos τ.2.1 + qPos τ.2.2 = qPos a + qPos b + qPos c := by
        have hL : ∑ x ∈ dTriFinset τ, qPos x = qPos τ.1 + qPos τ.2.1 + qPos τ.2.2 :=
          hSumTriple qPos h12 h13 h23
        have hR : ∑ x ∈ ({a, b, c} : Finset (Fin n)), qPos x = qPos a + qPos b + qPos c :=
          hSumTriple qPos hab hac hbc
        rw [← hL, hdτ, hR]
      dsimp [dTriCentroid2D]
      have h1 := congrArg Prod.fst hSum
      have h2 := congrArg Prod.snd hSum
      ext <;> dsimp at h1 h2 ⊢ <;> linarith
    · have ha : a ∈ dTriFinset τ := by rw [hdτ]; simp
      have hb : b ∈ dTriFinset τ := by rw [hdτ]; simp
      have hc : c ∈ dTriFinset τ := by rw [hdτ]; simp
      dsimp [dTriFinset] at ha hb hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      intro hZero
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl
      all_goals try exact absurd rfl hab
      all_goals try exact absurd rfl hac
      all_goals try exact absurd rfl hbc
      · linarith
      · have hEq : det2D (qPos τ.2.2 - qPos τ.1) (qPos τ.2.1 - qPos τ.1) =
            -det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by dsimp [det2D]; ring
        linarith
      · have hEq : det2D (qPos τ.1 - qPos τ.2.1) (qPos τ.2.2 - qPos τ.2.1) =
            -det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by dsimp [det2D]; ring
        linarith
      · have hEq : det2D (qPos τ.2.2 - qPos τ.2.1) (qPos τ.1 - qPos τ.2.1) =
            det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by dsimp [det2D]; ring
        linarith
      · have hEq : det2D (qPos τ.1 - qPos τ.2.2) (qPos τ.2.1 - qPos τ.2.2) =
            det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by dsimp [det2D]; ring
        linarith
      · have hEq : det2D (qPos τ.2.1 - qPos τ.2.2) (qPos τ.1 - qPos τ.2.2) =
            -det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by dsimp [det2D]; ring
        linarith
    · intro α β γ hα hβ hγ hsum i
      let w : Fin n → ℝ := fun x => if x = a then α else if x = b then β else γ
      have hwa : w a = α := by simp [w]
      have hwb : w b = β := by simp [w, hab.symm]
      have hwc : w c = γ := by simp [w, hac.symm, hbc.symm]
      have hw_nonneg : ∀ x : Fin n, 0 ≤ w x := by
        intro x; dsimp [w]; split_ifs <;> assumption
      have hw_sum : w τ.1 + w τ.2.1 + w τ.2.2 = 1 := by
        have h1 : ∑ x ∈ dTriFinset τ, w x = w τ.1 + w τ.2.1 + w τ.2.2 :=
          hSumTriple w h12 h13 h23
        have h2 : ∑ x ∈ ({a, b, c} : Finset (Fin n)), w x = w a + w b + w c :=
          hSumTriple w hab hac hbc
        rw [← h1, hdτ, h2, hwa, hwb, hwc, hsum]
      have hw_qPos : w τ.1 • qPos τ.1 + w τ.2.1 • qPos τ.2.1 + w τ.2.2 • qPos τ.2.2 =
          α • qPos a + β • qPos b + γ • qPos c := by
        have h1 : ∑ x ∈ dTriFinset τ, w x • qPos x =
            w τ.1 • qPos τ.1 + w τ.2.1 • qPos τ.2.1 + w τ.2.2 • qPos τ.2.2 :=
          hSumTriple (fun x => w x • qPos x) h12 h13 h23
        have h2 : ∑ x ∈ ({a, b, c} : Finset (Fin n)), w x • qPos x =
            w a • qPos a + w b • qPos b + w c • qPos c :=
          hSumTriple (fun x => w x • qPos x) hab hac hbc
        rw [← h1, hdτ, h2, hwa, hwb, hwc]
      have hw_bary : w τ.1 • simpBarycenter n {τ.1} + w τ.2.1 • simpBarycenter n {τ.2.1} +
          w τ.2.2 • simpBarycenter n {τ.2.2} =
          α • simpBarycenter n {a} + β • simpBarycenter n {b} + γ • simpBarycenter n {c} := by
        have h1 : ∑ x ∈ dTriFinset τ, w x • simpBarycenter n {x} =
            w τ.1 • simpBarycenter n {τ.1} + w τ.2.1 • simpBarycenter n {τ.2.1} +
              w τ.2.2 • simpBarycenter n {τ.2.2} :=
          hSumTriple (fun x => w x • simpBarycenter n {x}) h12 h13 h23
        have h2 : ∑ x ∈ ({a, b, c} : Finset (Fin n)), w x • simpBarycenter n {x} =
            w a • simpBarycenter n {a} + w b • simpBarycenter n {b} + w c • simpBarycenter n {c} :=
          hSumTriple (fun x => w x • simpBarycenter n {x}) hab hac hbc
        rw [← h1, hdτ, h2, hwa, hwb, hwc]
      have hg := hdTriG1 τ hτ (w τ.1) (w τ.2.1) (w τ.2.2)
        (hw_nonneg τ.1) (hw_nonneg τ.2.1) (hw_nonneg τ.2.2) hw_sum
      rw [hw_qPos, hw_bary] at hg
      have hg_i := congrFun hg i
      have hBary1 : ∀ (r : ℝ) (x : Fin n),
          (r • simpBarycenter n {x}) i = if i = x then r else 0 := by
        intro r x
        simp only [Pi.smul_apply, smul_eq_mul, simpBarycenter, Finset.mem_singleton,
          Finset.card_singleton, Nat.cast_one, div_one, mul_ite, mul_one, mul_zero]
      simpa only [Pi.add_apply, hBary1] using hg_i
  let ind3 : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun x y z a b c i =>
      (if i = x then a else 0) + (if i = y then b else 0) + (if i = z then c else 0)
  have hHalfSecG1 : ∀ {τ : Fin n × Fin n × Fin n}, τ ∈ dTris →
      ∀ {v z : Fin n}, u ≠ v → u ≠ z → v ≠ z → dTriFinset τ = {u, v, z} →
      ∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 → ∀ i : Fin n,
      g₁ (μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
          μ₂ • dTriCentroid2D qPos τ) i =
        ind3 u v z (μ₀ + μ₁ / 2 + μ₂ / 3) (μ₁ / 2 + μ₂ / 3) (μ₂ / 3) i := by
    intro τ hτ v z huv huz hvz hdτ μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμ_sum i
    obtain ⟨hc_eq, _, hEval⟩ := hUnordEval hτ huv huz hvz hdτ
    have hp_eq : μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
        μ₂ • dTriCentroid2D qPos τ =
        (μ₀ + μ₁ / 2 + μ₂ / 3) • qPos u + (μ₁ / 2 + μ₂ / 3) • qPos v + (μ₂ / 3) • qPos z := by
      rw [hc_eq]
      ext <;> dsimp <;> ring
    rw [hp_eq]
    exact hEval (μ₀ + μ₁ / 2 + μ₂ / 3) (μ₁ / 2 + μ₂ / 3) (μ₂ / 3)
      (by linarith) (by linarith) (by linarith) (by linarith) i
  have hInd3PosIff : ∀ {x y z : Fin n} {a b c : ℝ},
      0 < a → 0 < b → 0 < c → ∀ i : Fin n,
      0 < ind3 x y z a b c i ↔ i ∈ ({x, y, z} : Finset (Fin n)) := by
    intro x y z a b c ha hb hc i
    dsimp [ind3]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hpos
      by_contra hnot
      push_neg at hnot
      rcases hnot with ⟨hix, hiy, hiz⟩
      simp [hix, hiy, hiz] at hpos
    · intro hmem
      rcases hmem with rfl | rfl | rfl <;> (simp only [↓reduceIte]; split_ifs <;> linarith)
  have hPosSupportEq : ∀ {v₁ z₁ v₂ z₂ : Fin n} {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ},
      0 < a₁ → 0 < b₁ → 0 < c₁ → 0 < a₂ → 0 < b₂ → 0 < c₂ →
      (∀ i : Fin n, ind3 u v₁ z₁ a₁ b₁ c₁ i = ind3 u v₂ z₂ a₂ b₂ c₂ i) →
      ({u, v₁, z₁} : Finset (Fin n)) = {u, v₂, z₂} := by
    intro v₁ z₁ v₂ z₂ a₁ b₁ c₁ a₂ b₂ c₂ ha₁ hb₁ hc₁ ha₂ hb₂ hc₂ hEq
    ext i
    rw [← hInd3PosIff ha₁ hb₁ hc₁ i, ← hInd3PosIff ha₂ hb₂ hc₂ i, hEq i]
  have hStrictMidEq : ∀ {v₁ z₁ v₂ z₂ : Fin n} {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ},
      u ≠ v₁ → u ≠ z₁ → v₁ ≠ z₁ → u ≠ v₂ → u ≠ z₂ → v₂ ≠ z₂ →
      ({u, v₁, z₁} : Finset (Fin n)) = {u, v₂, z₂} →
      c₁ < b₁ → c₂ < b₂ →
      (∀ i : Fin n, ind3 u v₁ z₁ a₁ b₁ c₁ i = ind3 u v₂ z₂ a₂ b₂ c₂ i) →
      v₁ = v₂ := by
    intro v₁ z₁ v₂ z₂ a₁ b₁ c₁ a₂ b₂ c₂ huv₁ huz₁ hv₁z₁ huv₂ huz₂ hv₂z₂ hSet hc₁b₁ hc₂b₂ hEq
    by_contra hv12
    have hv₂_mem : v₂ ∈ ({u, v₁, z₁} : Finset (Fin n)) := by rw [hSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂_mem
    have hv₂_eq : v₂ = z₁ := by
      rcases hv₂_mem with h | h | h
      · exact absurd h.symm huv₂
      · exact absurd h.symm hv12
      · exact h
    have hz₂_mem : z₂ ∈ ({u, v₁, z₁} : Finset (Fin n)) := by rw [hSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂_mem
    have hz₂_eq : z₂ = v₁ := by
      rcases hz₂_mem with h | h | h
      · exact absurd h.symm huz₂
      · exact h
      · exfalso; apply hv₂z₂; rw [hv₂_eq, h]
    have h1 := hEq v₁
    have h2 := hEq z₁
    dsimp [ind3] at h1 h2
    rw [hz₂_eq] at h1
    rw [hv₂_eq, hz₂_eq] at h2
    simp only [↓reduceIte, if_neg huv₁.symm, if_neg hv₁z₁, if_neg hv12, add_zero, zero_add] at h1
    simp only [↓reduceIte, if_neg huz₁.symm, if_neg hv₁z₁.symm, add_zero, zero_add] at h2
    linarith
  have hConj2 : ∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
      let m_e := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
      let c_τ := dTriCentroid2D qPos τ
      det2D (m_e - qPos u) (c_τ - qPos u) ≠ 0 ∧
      (∀ p ∈ segment ℝ m_e c_τ,
        max (|p.1|) (|p.2|) = 1 ↔
          (p = m_e ∧ ∃ f : Finset (Fin n), isBdry f ∧ ({u, v} : Finset (Fin n)) ⊆ f)) := by
    intro τ hτ hu_τ v hv_sd m_e c_τ
    obtain ⟨z, huv, huz, hvz, hdτ⟩ := hThirdVert hτ hu_τ hv_sd
    obtain ⟨hc_eq, hdet_vz, _⟩ := hUnordEval hτ huv huz hvz hdτ
    obtain ⟨_, _, _, hVerts, hc_int⟩ := hTriProps τ hτ
    have hv_τ : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sd).1
    have hqu : qPos u ∈ closedSquare2 1 := (hVerts u hu_τ).2
    have hqv : qPos v ∈ closedSquare2 1 := (hVerts v hv_τ).2
    have hv_D : v ∈ DVerts := (hVerts v hv_τ).1
    have he_sub : ({u, v} : Finset (Fin n)) ⊆ dTriFinset τ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    refine ⟨?_, ?_⟩
    · have hEq : det2D (m_e - qPos u) (c_τ - qPos u) =
          (1 / 6 : ℝ) * det2D (qPos v - qPos u) (qPos z - qPos u) := by
        dsimp [m_e, c_τ]; rw [hc_eq]; dsimp [det2D]; ring
      rw [hEq]
      intro h0
      exact hdet_vz (by linarith)
    · intro p hp
      rw [segment_eq_image] at hp
      rcases hp with ⟨lam, ⟨hlam0, hlam1⟩, hlam_eq⟩
      dsimp only at hlam_eq
      have hm_sq : m_e ∈ closedSquare2 1 := by
        have h := hConvSq hqu hqv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have heq : (1 - (1 / 2 : ℝ)) • qPos u + (1 / 2 : ℝ) • qPos v = m_e := by
          dsimp [m_e]; ext <;> dsimp <;> ring
        rwa [heq] at h
      rcases abs_le.mp hm_sq.1 with ⟨hmx_lo, hmx_hi⟩
      rcases abs_le.mp hm_sq.2 with ⟨hmy_lo, hmy_hi⟩
      rcases abs_lt.mp hc_int.1 with ⟨hcx_lo, hcx_hi⟩
      rcases abs_lt.mp hc_int.2 with ⟨hcy_lo, hcy_hi⟩
      constructor
      · intro hmax
        have hlam_zero : lam = 0 := by
          by_contra hlam_ne
          have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_ne)
          have h1lam : 0 ≤ 1 - lam := by linarith
          have hp1_lt : |p.1| < 1 := by
            rw [← hlam_eq, abs_lt]; dsimp [c_τ] at hcx_lo hcx_hi ⊢
            exact ⟨by linarith [mul_le_mul_of_nonneg_left hmx_lo h1lam,
                                mul_lt_mul_of_pos_left hcx_lo hlam_pos],
                   by linarith [mul_le_mul_of_nonneg_left hmx_hi h1lam,
                                mul_lt_mul_of_pos_left hcx_hi hlam_pos]⟩
          have hp2_lt : |p.2| < 1 := by
            rw [← hlam_eq, abs_lt]; dsimp [c_τ] at hcy_lo hcy_hi ⊢
            exact ⟨by linarith [mul_le_mul_of_nonneg_left hmy_lo h1lam,
                                mul_lt_mul_of_pos_left hcy_lo hlam_pos],
                   by linarith [mul_le_mul_of_nonneg_left hmy_hi h1lam,
                                mul_lt_mul_of_pos_left hcy_hi hlam_pos]⟩
          have : max (|p.1|) (|p.2|) < 1 := max_lt hp1_lt hp2_lt
          linarith
        have hp_me : p = m_e := by rw [← hlam_eq, hlam_zero]; simp
        refine ⟨hp_me, ?_⟩
        rw [hp_me] at hmax
        rcases abs_le.mp hqu.1 with ⟨hux_lo, hux_hi⟩
        rcases abs_le.mp hqu.2 with ⟨huy_lo, huy_hi⟩
        rcases abs_le.mp hqv.1 with ⟨hvx_lo, hvx_hi⟩
        rcases abs_le.mp hqv.2 with ⟨hvy_lo, hvy_hi⟩
        apply (hEdgeBdryIff u hu v hv_D huv ⟨τ, hτ, he_sub⟩).mpr
        have hm_or : |m_e.1| = 1 ∨ |m_e.2| = 1 := by
          rcases le_total (|m_e.1|) (|m_e.2|) with hle | hle
          · right; rw [max_eq_right hle] at hmax; exact hmax
          · left; rw [max_eq_left hle] at hmax; exact hmax
        intro q hq
        rw [segment_eq_image] at hq
        rcases hq with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hq_sq := hConvSq hqu hqv hθ0 hθ1
        refine ⟨hq_sq, ?_⟩
        rcases hm_or with hm1 | hm2
        · have hq1_abs : |((1 - θ) • qPos u + θ • qPos v).1| = 1 := by
            rcases h_abs_one hm1 with hm_pos | hm_neg
            · dsimp [m_e] at hm_pos ⊢
              have hu1 : (qPos u).1 = 1 := by linarith
              have hv1 : (qPos v).1 = 1 := by linarith
              rw [hu1, hv1, show (1 - θ) * 1 + θ * 1 = (1 : ℝ) by ring, abs_one]
            · dsimp [m_e] at hm_neg ⊢
              have hu1 : (qPos u).1 = -1 := by linarith
              have hv1 : (qPos v).1 = -1 := by linarith
              rw [hu1, hv1, show (1 - θ) * (-1) + θ * (-1) = (-1 : ℝ) by ring, abs_neg, abs_one]
          linarith [max_le hq_sq.1 hq_sq.2,
            le_max_left (|((1 - θ) • qPos u + θ • qPos v).1|) (|((1 - θ) • qPos u + θ • qPos v).2|)]
        · have hq2_abs : |((1 - θ) • qPos u + θ • qPos v).2| = 1 := by
            rcases h_abs_one hm2 with hm_pos | hm_neg
            · dsimp [m_e] at hm_pos ⊢
              have hu2 : (qPos u).2 = 1 := by linarith
              have hv2 : (qPos v).2 = 1 := by linarith
              rw [hu2, hv2, show (1 - θ) * 1 + θ * 1 = (1 : ℝ) by ring, abs_one]
            · dsimp [m_e] at hm_neg ⊢
              have hu2 : (qPos u).2 = -1 := by linarith
              have hv2 : (qPos v).2 = -1 := by linarith
              rw [hu2, hv2, show (1 - θ) * (-1) + θ * (-1) = (-1 : ℝ) by ring, abs_neg, abs_one]
          linarith [max_le hq_sq.1 hq_sq.2,
            le_max_right (|((1 - θ) • qPos u + θ • qPos v).1|) (|((1 - θ) • qPos u + θ • qPos v).2|)]
      · rintro ⟨hp_me, hBdry⟩
        have hSegBdry := (hEdgeBdryIff u hu v hv_D huv ⟨τ, hτ, he_sub⟩).mp hBdry
        have hm_seg : m_e ∈ segment ℝ (qPos u) (qPos v) := by
          rw [segment_eq_image]
          refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          ext <;> dsimp [m_e] <;> ring
        rw [hp_me]
        exact (hSegBdry hm_seg).2
  have hConj3 : ∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
      ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
        (v₁ ≠ v₂ ∨ dTriFinset τ₁ ≠ dTriFinset τ₂) →
        let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
        let c₁ := dTriCentroid2D qPos τ₁
        let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
        let c₂ := dTriCentroid2D qPos τ₂
        (∀ p : ℝ × ℝ,
          (∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            p = μ₀ • qPos u + μ₁ • m₁ + μ₂ • c₁) →
          ¬ (∃ ν₀ ν₁ ν₂ : ℝ, 0 < ν₀ ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ ν₀ + ν₁ + ν₂ = 1 ∧
            p = ν₀ • qPos u + ν₁ • m₂ + ν₂ • c₂)) ∧
        (∀ p ∈ segment ℝ m₁ c₁ ∩ segment ℝ m₂ c₂,
          (dTriFinset τ₁ = dTriFinset τ₂ ∧ p = c₁) ∨ (v₁ = v₂ ∧ p = m₁)) := by
    intro τ₁ hτ₁ hu₁ v₁ hv₁_sd τ₂ hτ₂ hu₂ v₂ hv₂_sd hDiff m₁ c₁ m₂ c₂
    obtain ⟨z₁, huv₁, huz₁, hv₁z₁, hdτ₁⟩ := hThirdVert hτ₁ hu₁ hv₁_sd
    obtain ⟨z₂, huv₂, huz₂, hv₂z₂, hdτ₂⟩ := hThirdVert hτ₂ hu₂ hv₂_sd
    refine ⟨?_, ?_⟩
    · rintro p ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hp₁⟩
        ⟨ν₀, ν₁, ν₂, hν₀, hν₁, hν₂, hν_sum, hp₂⟩
      have hEq : ∀ i : Fin n,
          ind3 u v₁ z₁ (μ₀ + μ₁ / 2 + μ₂ / 3) (μ₁ / 2 + μ₂ / 3) (μ₂ / 3) i =
          ind3 u v₂ z₂ (ν₀ + ν₁ / 2 + ν₂ / 3) (ν₁ / 2 + ν₂ / 3) (ν₂ / 3) i := by
        intro i
        have e1 := hHalfSecG1 hτ₁ huv₁ huz₁ hv₁z₁ hdτ₁ μ₀ μ₁ μ₂
          (le_of_lt hμ₀) (le_of_lt hμ₁) (le_of_lt hμ₂) hμ_sum i
        have e2 := hHalfSecG1 hτ₂ huv₂ huz₂ hv₂z₂ hdτ₂ ν₀ ν₁ ν₂
          (le_of_lt hν₀) (le_of_lt hν₁) (le_of_lt hν₂) hν_sum i
        change g₁ (μ₀ • qPos u + μ₁ • m₁ + μ₂ • c₁) i = _ at e1
        change g₁ (ν₀ • qPos u + ν₁ • m₂ + ν₂ • c₂) i = _ at e2
        rw [← hp₁] at e1; rw [← hp₂] at e2; exact e1.symm.trans e2
      have hSetEq : ({u, v₁, z₁} : Finset (Fin n)) = {u, v₂, z₂} :=
        hPosSupportEq (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) hEq
      have hv_eq : v₁ = v₂ :=
        hStrictMidEq huv₁ huz₁ hv₁z₁ huv₂ huz₂ hv₂z₂ hSetEq (by linarith) (by linarith) hEq
      have hTriEq : dTriFinset τ₁ = dTriFinset τ₂ := by rw [hdτ₁, hdτ₂, hSetEq]
      rcases hDiff with hne | hne <;> exact hne (by assumption)
    · rintro p ⟨hp₁, hp₂⟩
      rw [segment_eq_image] at hp₁ hp₂
      rcases hp₁ with ⟨lam₁, ⟨hl1_0, hl1_1⟩, hlp₁⟩
      rcases hp₂ with ⟨lam₂, ⟨hl2_0, hl2_1⟩, hlp₂⟩
      dsimp only at hlp₁ hlp₂
      have hEq : ∀ i : Fin n,
          ind3 u v₁ z₁ (0 + (1 - lam₁) / 2 + lam₁ / 3) ((1 - lam₁) / 2 + lam₁ / 3) (lam₁ / 3) i =
          ind3 u v₂ z₂ (0 + (1 - lam₂) / 2 + lam₂ / 3) ((1 - lam₂) / 2 + lam₂ / 3) (lam₂ / 3) i := by
        intro i
        have e1 := hHalfSecG1 hτ₁ huv₁ huz₁ hv₁z₁ hdτ₁ 0 (1 - lam₁) lam₁
          le_rfl (by linarith) hl1_0 (by ring) i
        have e2 := hHalfSecG1 hτ₂ huv₂ huz₂ hv₂z₂ hdτ₂ 0 (1 - lam₂) lam₂
          le_rfl (by linarith) hl2_0 (by ring) i
        change g₁ ((0 : ℝ) • qPos u + (1 - lam₁) • m₁ + lam₁ • c₁) i = _ at e1
        change g₁ ((0 : ℝ) • qPos u + (1 - lam₂) • m₂ + lam₂ • c₂) i = _ at e2
        rw [zero_smul, zero_add, hlp₁] at e1
        rw [zero_smul, zero_add, hlp₂] at e2
        exact e1.symm.trans e2
      have hu_eval := hEq u
      dsimp [ind3] at hu_eval
      simp only [↓reduceIte, if_neg huv₁, if_neg huz₁, if_neg huv₂, if_neg huz₂, add_zero] at hu_eval
      have hlam_eq : lam₁ = lam₂ := by linarith
      rcases eq_or_lt_of_le hl1_0 with rfl | hlam_pos
      · right
        have hlam2_0 : lam₂ = 0 := hlam_eq.symm
        have hp_m1 : p = m₁ := by rw [← hlp₁]; simp
        refine ⟨?_, hp_m1⟩
        have hv1_eval := hEq v₁
        rw [hlam2_0] at hv1_eval
        dsimp [ind3] at hv1_eval
        simp only [↓reduceIte, if_neg huv₁.symm, if_neg hv₁z₁] at hv1_eval
        by_cases hv12 : v₁ = v₂
        · exact hv12
        · rw [if_neg hv12] at hv1_eval; split_ifs at hv1_eval <;> linarith
      · rcases eq_or_lt_of_le hl1_1 with rfl | hlam_lt1
        · left
          have hlam2_1 : lam₂ = 1 := hlam_eq.symm
          have hp_c1 : p = c₁ := by rw [← hlp₁]; simp
          refine ⟨?_, hp_c1⟩
          rw [hlam2_1] at hEq
          have hSetEq : ({u, v₁, z₁} : Finset (Fin n)) = {u, v₂, z₂} :=
            hPosSupportEq (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) hEq
          rw [hdτ₁, hdτ₂, hSetEq]
        · exfalso
          rw [← hlam_eq] at hEq
          have hSetEq : ({u, v₁, z₁} : Finset (Fin n)) = {u, v₂, z₂} :=
            hPosSupportEq (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) hEq
          have hv_eq : v₁ = v₂ :=
            hStrictMidEq huv₁ huz₁ hv₁z₁ huv₂ huz₂ hv₂z₂ hSetEq (by linarith) (by linarith) hEq
          have hTriEq : dTriFinset τ₁ = dTriFinset τ₂ := by rw [hdτ₁, hdτ₂, hSetEq]
          rcases hDiff with hne | hne <;> exact hne (by assumption)
  have hConj4 : ∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
      ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
        let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
        let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
        let c₂ := dTriCentroid2D qPos τ₂
        (v₁ ≠ v₂ → segment ℝ (qPos u) m₁ ∩ segment ℝ (qPos u) m₂ ⊆ {qPos u}) ∧
        (∀ p ∈ segment ℝ (qPos u) m₁ ∩ segment ℝ m₂ c₂, v₁ = v₂ ∧ p = m₁) := by
    intro τ₁ hτ₁ hu₁ v₁ hv₁_sd τ₂ hτ₂ hu₂ v₂ hv₂_sd m₁ m₂ c₂
    obtain ⟨z₁, huv₁, huz₁, hv₁z₁, hdτ₁⟩ := hThirdVert hτ₁ hu₁ hv₁_sd
    obtain ⟨z₂, huv₂, huz₂, hv₂z₂, hdτ₂⟩ := hThirdVert hτ₂ hu₂ hv₂_sd
    refine ⟨?_, ?_⟩
    · intro hv12 p ⟨hp₁, hp₂⟩
      rw [segment_eq_image] at hp₁ hp₂
      rcases hp₁ with ⟨t, ⟨ht0, ht1⟩, htp₁⟩
      rcases hp₂ with ⟨s, ⟨hs0, hs1⟩, hsp₂⟩
      dsimp only at htp₁ hsp₂
      have e1 := hHalfSecG1 hτ₁ huv₁ huz₁ hv₁z₁ hdτ₁ (1 - t) t 0
        (by linarith) ht0 le_rfl (by ring) v₁
      have e2 := hHalfSecG1 hτ₂ huv₂ huz₂ hv₂z₂ hdτ₂ (1 - s) s 0
        (by linarith) hs0 le_rfl (by ring) v₁
      change g₁ ((1 - t) • qPos u + t • m₁ + (0 : ℝ) • dTriCentroid2D qPos τ₁) v₁ = _ at e1
      change g₁ ((1 - s) • qPos u + s • m₂ + (0 : ℝ) • c₂) v₁ = _ at e2
      rw [zero_smul, add_zero, htp₁] at e1
      rw [zero_smul, add_zero, hsp₂] at e2
      have hEq := e1.symm.trans e2
      dsimp [ind3] at hEq
      simp only [↓reduceIte, if_neg huv₁.symm, if_neg hv₁z₁, if_neg hv12] at hEq
      have ht_zero : t = 0 := by split_ifs at hEq <;> linarith
      rw [Set.mem_singleton_iff, ← htp₁, ht_zero]
      simp
    · rintro p ⟨hp₁, hp₂⟩
      rw [segment_eq_image] at hp₁ hp₂
      rcases hp₁ with ⟨t, ⟨ht0, ht1⟩, htp₁⟩
      rcases hp₂ with ⟨lam, ⟨hl0, hl1⟩, hlp₂⟩
      dsimp only at htp₁ hlp₂
      have hEq : ∀ i : Fin n,
          ind3 u v₁ z₁ ((1 - t) + t / 2 + 0 / 3) (t / 2 + 0 / 3) (0 / 3) i =
          ind3 u v₂ z₂ (0 + (1 - lam) / 2 + lam / 3) ((1 - lam) / 2 + lam / 3) (lam / 3) i := by
        intro i
        have e1 := hHalfSecG1 hτ₁ huv₁ huz₁ hv₁z₁ hdτ₁ (1 - t) t 0
          (by linarith) ht0 le_rfl (by ring) i
        have e2 := hHalfSecG1 hτ₂ huv₂ huz₂ hv₂z₂ hdτ₂ 0 (1 - lam) lam
          le_rfl (by linarith) hl0 (by ring) i
        change g₁ ((1 - t) • qPos u + t • m₁ + (0 : ℝ) • dTriCentroid2D qPos τ₁) i = _ at e1
        change g₁ ((0 : ℝ) • qPos u + (1 - lam) • m₂ + lam • c₂) i = _ at e2
        rw [zero_smul, add_zero, htp₁] at e1
        rw [zero_smul, zero_add, hlp₂] at e2
        exact e1.symm.trans e2
      have hu_eval := hEq u
      dsimp [ind3] at hu_eval
      simp only [↓reduceIte, if_neg huv₁, if_neg huz₁, if_neg huv₂, if_neg huz₂, add_zero] at hu_eval
      have ht_one : t = 1 := by linarith
      have hlam_zero : lam = 0 := by linarith
      have hp_m1 : p = m₁ := by rw [← htp₁, ht_one]; simp
      refine ⟨?_, hp_m1⟩
      have hv1_eval := hEq v₁
      rw [ht_one, hlam_zero] at hv1_eval
      dsimp [ind3] at hv1_eval
      simp only [↓reduceIte, if_neg huv₁.symm, if_neg hv₁z₁] at hv1_eval
      by_cases hv12 : v₁ = v₂
      · exact hv12
      · rw [if_neg hv12] at hv1_eval; split_ifs at hv1_eval <;> linarith
  have hHalfPlaneUniq : ∀ {τ₁ τ₂ : Fin n × Fin n × Fin n} {v x₁ x₂ : Fin n},
      τ₁ ∈ dTris → τ₂ ∈ dTris →
      u ≠ v → u ≠ x₁ → v ≠ x₁ → dTriFinset τ₁ = {u, v, x₁} →
      u ≠ x₂ → v ≠ x₂ → dTriFinset τ₂ = {u, v, x₂} →
      0 < det2D (qPos v - qPos u) (qPos x₁ - qPos u) *
            det2D (qPos v - qPos u) (qPos x₂ - qPos u) →
      x₁ = x₂ := by
    intro τ₁ τ₂ v x₁ x₂ hτ₁ hτ₂ huv hux₁ hvx₁ hdτ₁ hux₂ hvx₂ hdτ₂ hpos
    let c₁ := det2D (qPos v - qPos u) (qPos x₁ - qPos u)
    let c₂ := det2D (qPos v - qPos u) (qPos x₂ - qPos u)
    have hc₂_ne : c₂ ≠ 0 := by
      intro hc₂; dsimp [c₂] at hc₂; rw [hc₂, mul_zero] at hpos; linarith
    let γ : ℝ := c₁ / c₂
    let α : ℝ := det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) / c₂
    have hγ_pos : 0 < γ := by
      have hsq : 0 < c₂ * c₂ := mul_self_pos.mpr hc₂_ne
      have hdiv : 0 < (c₁ * c₂) / (c₂ * c₂) := div_pos hpos hsq
      rwa [mul_div_mul_right c₁ c₂ hc₂_ne] at hdiv
    have hCramer1 : (qPos x₁).1 - (qPos u).1 =
        α * ((qPos v).1 - (qPos u).1) + γ * ((qPos x₂).1 - (qPos u).1) := by
      apply mul_right_cancel₀ hc₂_ne
      have h1 : α * ((qPos v).1 - (qPos u).1) * c₂ =
          det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) * ((qPos v).1 - (qPos u).1) := by
        dsimp [α]; rw [mul_right_comm, div_mul_cancel₀ _ hc₂_ne]
      have h2 : γ * ((qPos x₂).1 - (qPos u).1) * c₂ = c₁ * ((qPos x₂).1 - (qPos u).1) := by
        dsimp [γ]; rw [mul_right_comm, div_mul_cancel₀ _ hc₂_ne]
      rw [add_mul, h1, h2]
      dsimp [c₁, c₂, det2D]
      ring
    have hCramer2 : (qPos x₁).2 - (qPos u).2 =
        α * ((qPos v).2 - (qPos u).2) + γ * ((qPos x₂).2 - (qPos u).2) := by
      apply mul_right_cancel₀ hc₂_ne
      have h1 : α * ((qPos v).2 - (qPos u).2) * c₂ =
          det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) * ((qPos v).2 - (qPos u).2) := by
        dsimp [α]; rw [mul_right_comm, div_mul_cancel₀ _ hc₂_ne]
      have h2 : γ * ((qPos x₂).2 - (qPos u).2) * c₂ = c₁ * ((qPos x₂).2 - (qPos u).2) := by
        dsimp [γ]; rw [mul_right_comm, div_mul_cancel₀ _ hc₂_ne]
      rw [add_mul, h1, h2]
      dsimp [c₁, c₂, det2D]
      ring
    let M : ℝ := 4 * (1 + |α| + γ)
    have hα_abs : 0 ≤ |α| := abs_nonneg α
    have hM_pos : 0 < M := by dsimp [M]; linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    let δ : ℝ := 1 / M
    have hδ_pos : 0 < δ := one_div_pos.mpr hM_pos
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
    have hδM : δ * M = 1 := one_div_mul_cancel hM_ne
    have hδ_le : δ ≤ 1 / 4 := by
      have h4 : 4 ≤ M := by dsimp [M]; linarith
      have := mul_le_mul_of_nonneg_left h4 hδ_nonneg
      linarith
    have hδα_lo : -(1 / 4 : ℝ) ≤ δ * α := by
      have h_le : 4 * (-α) ≤ M := by dsimp [M]; linarith [neg_abs_le α]
      have := mul_le_mul_of_nonneg_left h_le hδ_nonneg
      linarith
    have hδ_sum_hi : δ * (α + γ) ≤ 1 / 4 := by
      have h_le : 4 * (α + γ) ≤ M := by dsimp [M]; linarith [le_abs_self α]
      have := mul_le_mul_of_nonneg_left h_le hδ_nonneg
      linarith
    let p_δ : ℝ × ℝ := (1 / 2 - δ) • qPos u + (1 / 2 : ℝ) • qPos v + δ • qPos x₁
    have hp_eq2 : p_δ =
        (1 / 2 - δ * (α + γ)) • qPos u + (1 / 2 + δ * α) • qPos v + (δ * γ) • qPos x₂ := by
      have hq1 : (qPos x₁).1 =
          (1 - α - γ) * (qPos u).1 + α * (qPos v).1 + γ * (qPos x₂).1 := by linarith
      have hq2 : (qPos x₁).2 =
          (1 - α - γ) * (qPos u).2 + α * (qPos v).2 + γ * (qPos x₂).2 := by linarith
      ext <;> dsimp [p_δ]
      · rw [hq1]; ring
      · rw [hq2]; ring
    have hEv1 := (hUnordEval hτ₁ huv hux₁ hvx₁ hdτ₁).2.2
      (1 / 2 - δ) (1 / 2) δ (by linarith) (by norm_num) hδ_nonneg (by ring) x₁
    have hEv2 := (hUnordEval hτ₂ huv hux₂ hvx₂ hdτ₂).2.2
      (1 / 2 - δ * (α + γ)) (1 / 2 + δ * α) (δ * γ)
      (by linarith) (by linarith) (mul_nonneg hδ_nonneg (le_of_lt hγ_pos)) (by ring) x₁
    change g₁ p_δ x₁ = _ at hEv1
    rw [← hp_eq2] at hEv2
    rw [hEv1] at hEv2
    simp only [↓reduceIte, if_neg hux₁.symm, if_neg hvx₁.symm, zero_add] at hEv2
    by_contra hx_ne
    rw [if_neg hx_ne] at hEv2
    linarith
  have hBdryWallSameSign : ∀ {v : Fin n} {q₁ q₂ : ℝ × ℝ},
      v ∈ DVerts → u ≠ v →
      (∃ τ ∈ dTris, ({u, v} : Finset (Fin n)) ⊆ dTriFinset τ) →
      (∃ f : Finset (Fin n), isBdry f ∧ ({u, v} : Finset (Fin n)) ⊆ f) →
      q₁ ∈ closedSquare2 1 → q₂ ∈ closedSquare2 1 →
      det2D (qPos v - qPos u) (q₁ - qPos u) ≠ 0 →
      det2D (qPos v - qPos u) (q₂ - qPos u) ≠ 0 →
      0 < det2D (qPos v - qPos u) (q₁ - qPos u) * det2D (qPos v - qPos u) (q₂ - qPos u) := by
    intro v q₁ q₂ hv_D huv he_ex hBdry hq₁ hq₂ hd₁ hd₂
    obtain ⟨τ₀, hτ₀, he_sub₀⟩ := he_ex
    have hqu : qPos u ∈ closedSquare2 1 :=
      ((hTriProps τ₀ hτ₀).2.2.2.1 u (he_sub₀ (by simp))).2
    have hqv : qPos v ∈ closedSquare2 1 :=
      ((hTriProps τ₀ hτ₀).2.2.2.1 v (he_sub₀ (by simp))).2
    rcases abs_le.mp hqu.1 with ⟨hux_lo, hux_hi⟩
    rcases abs_le.mp hqu.2 with ⟨huy_lo, huy_hi⟩
    rcases abs_le.mp hqv.1 with ⟨hvx_lo, hvx_hi⟩
    rcases abs_le.mp hqv.2 with ⟨hvy_lo, hvy_hi⟩
    rcases abs_le.mp hq₁.1 with ⟨hq1x_lo, hq1x_hi⟩
    rcases abs_le.mp hq₁.2 with ⟨hq1y_lo, hq1y_hi⟩
    rcases abs_le.mp hq₂.1 with ⟨hq2x_lo, hq2x_hi⟩
    rcases abs_le.mp hq₂.2 with ⟨hq2y_lo, hq2y_hi⟩
    have hSegBdry := (hEdgeBdryIff u hu v hv_D huv ⟨τ₀, hτ₀, he_sub₀⟩).mp hBdry
    let m_uv : ℝ × ℝ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
    have hm_seg : m_uv ∈ segment ℝ (qPos u) (qPos v) := by
      rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext <;> dsimp [m_uv] <;> ring
    have hmax_m : max (|m_uv.1|) (|m_uv.2|) = 1 := (hSegBdry hm_seg).2
    have hm_or : |m_uv.1| = 1 ∨ |m_uv.2| = 1 := by
      rcases le_total (|m_uv.1|) (|m_uv.2|) with hle | hle
      · right; rw [max_eq_right hle] at hmax_m; exact hmax_m
      · left; rw [max_eq_left hle] at hmax_m; exact hmax_m
    rcases hm_or with hm1 | hm2
    · rcases h_abs_one hm1 with hm1_pos | hm1_neg
      · dsimp [m_uv] at hm1_pos
        have hu1 : (qPos u).1 = 1 := by linarith
        have hv1 : (qPos v).1 = 1 := by linarith
        have hf1 : det2D (qPos v - qPos u) (q₁ - qPos u) =
            ((qPos v).2 - (qPos u).2) * (1 - q₁.1) := by
          dsimp [det2D]; rw [hu1, hv1]; ring
        have hf2 : det2D (qPos v - qPos u) (q₂ - qPos u) =
            ((qPos v).2 - (qPos u).2) * (1 - q₂.1) := by
          dsimp [det2D]; rw [hu1, hv1]; ring
        rw [hf1] at hd₁ ⊢; rw [hf2] at hd₂ ⊢
        have hdy : (qPos v).2 - (qPos u).2 ≠ 0 := fun h => hd₁ (by rw [h, zero_mul])
        have h1q1 : 0 < 1 - q₁.1 :=
          lt_of_le_of_ne (by linarith) (fun h => hd₁ (by rw [← h, mul_zero]))
        have h1q2 : 0 < 1 - q₂.1 :=
          lt_of_le_of_ne (by linarith) (fun h => hd₂ (by rw [← h, mul_zero]))
        have hprod : (((qPos v).2 - (qPos u).2) * (1 - q₁.1)) *
            (((qPos v).2 - (qPos u).2) * (1 - q₂.1)) =
            (((qPos v).2 - (qPos u).2) ^ 2) * ((1 - q₁.1) * (1 - q₂.1)) := by ring
        rw [hprod]
        exact mul_pos (sq_pos_of_ne_zero hdy) (mul_pos h1q1 h1q2)
      · dsimp [m_uv] at hm1_neg
        have hu1 : (qPos u).1 = -1 := by linarith
        have hv1 : (qPos v).1 = -1 := by linarith
        have hf1 : det2D (qPos v - qPos u) (q₁ - qPos u) =
            -(((qPos v).2 - (qPos u).2) * (1 + q₁.1)) := by
          dsimp [det2D]; rw [hu1, hv1]; ring
        have hf2 : det2D (qPos v - qPos u) (q₂ - qPos u) =
            -(((qPos v).2 - (qPos u).2) * (1 + q₂.1)) := by
          dsimp [det2D]; rw [hu1, hv1]; ring
        rw [hf1] at hd₁ ⊢; rw [hf2] at hd₂ ⊢
        have hdy : (qPos v).2 - (qPos u).2 ≠ 0 := fun h => hd₁ (by rw [h, zero_mul, neg_zero])
        have h1q1 : 0 < 1 + q₁.1 :=
          lt_of_le_of_ne (by linarith) (fun h => hd₁ (by rw [← h, mul_zero, neg_zero]))
        have h1q2 : 0 < 1 + q₂.1 :=
          lt_of_le_of_ne (by linarith) (fun h => hd₂ (by rw [← h, mul_zero, neg_zero]))
        have hprod : (-(((qPos v).2 - (qPos u).2) * (1 + q₁.1))) *
            (-(((qPos v).2 - (qPos u).2) * (1 + q₂.1))) =
            (((qPos v).2 - (qPos u).2) ^ 2) * ((1 + q₁.1) * (1 + q₂.1)) := by ring
        rw [hprod]
        exact mul_pos (sq_pos_of_ne_zero hdy) (mul_pos h1q1 h1q2)
    · rcases h_abs_one hm2 with hm2_pos | hm2_neg
      · dsimp [m_uv] at hm2_pos
        have hu2 : (qPos u).2 = 1 := by linarith
        have hv2 : (qPos v).2 = 1 := by linarith
        have hf1 : det2D (qPos v - qPos u) (q₁ - qPos u) =
            -(((qPos v).1 - (qPos u).1) * (1 - q₁.2)) := by
          dsimp [det2D]; rw [hu2, hv2]; ring
        have hf2 : det2D (qPos v - qPos u) (q₂ - qPos u) =
            -(((qPos v).1 - (qPos u).1) * (1 - q₂.2)) := by
          dsimp [det2D]; rw [hu2, hv2]; ring
        rw [hf1] at hd₁ ⊢; rw [hf2] at hd₂ ⊢
        have hdx : (qPos v).1 - (qPos u).1 ≠ 0 := fun h => hd₁ (by rw [h, zero_mul, neg_zero])
        have h1q1 : 0 < 1 - q₁.2 :=
          lt_of_le_of_ne (by linarith) (fun h => hd₁ (by rw [← h, mul_zero, neg_zero]))
        have h1q2 : 0 < 1 - q₂.2 :=
          lt_of_le_of_ne (by linarith) (fun h => hd₂ (by rw [← h, mul_zero, neg_zero]))
        have hprod : (-(((qPos v).1 - (qPos u).1) * (1 - q₁.2))) *
            (-(((qPos v).1 - (qPos u).1) * (1 - q₂.2))) =
            (((qPos v).1 - (qPos u).1) ^ 2) * ((1 - q₁.2) * (1 - q₂.2)) := by ring
        rw [hprod]
        exact mul_pos (sq_pos_of_ne_zero hdx) (mul_pos h1q1 h1q2)
      · dsimp [m_uv] at hm2_neg
        have hu2 : (qPos u).2 = -1 := by linarith
        have hv2 : (qPos v).2 = -1 := by linarith
        have hf1 : det2D (qPos v - qPos u) (q₁ - qPos u) =
            ((qPos v).1 - (qPos u).1) * (1 + q₁.2) := by
          dsimp [det2D]; rw [hu2, hv2]; ring
        have hf2 : det2D (qPos v - qPos u) (q₂ - qPos u) =
            ((qPos v).1 - (qPos u).1) * (1 + q₂.2) := by
          dsimp [det2D]; rw [hu2, hv2]; ring
        rw [hf1] at hd₁ ⊢; rw [hf2] at hd₂ ⊢
        have hdx : (qPos v).1 - (qPos u).1 ≠ 0 := fun h => hd₁ (by rw [h, zero_mul])
        have h1q1 : 0 < 1 + q₁.2 :=
          lt_of_le_of_ne (by linarith) (fun h => hd₁ (by rw [← h, mul_zero]))
        have h1q2 : 0 < 1 + q₂.2 :=
          lt_of_le_of_ne (by linarith) (fun h => hd₂ (by rw [← h, mul_zero]))
        have hprod : (((qPos v).1 - (qPos u).1) * (1 + q₁.2)) *
            (((qPos v).1 - (qPos u).1) * (1 + q₂.2)) =
            (((qPos v).1 - (qPos u).1) ^ 2) * ((1 + q₁.2) * (1 + q₂.2)) := by ring
        rw [hprod]
        exact mul_pos (sq_pos_of_ne_zero hdx) (mul_pos h1q1 h1q2)
  have hPickSpoke : ∀ {τ : Fin n × Fin n × Fin n}, τ ∈ dTris → u ∈ dTriFinset τ →
      ∃ v ∈ dTriFinset τ \ {u}, True := by
    intro τ hτ hu_τ
    have hcard_τ : (dTriFinset τ).card = 3 := (hTriProps τ hτ).2.2.1
    have hsub_u : ({u} : Finset (Fin n)) ⊆ dTriFinset τ := by
      intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; exact hu_τ
    have hne_u : ({u} : Finset (Fin n)) ≠ dTriFinset τ := by
      intro hEq; have hc := congrArg Finset.card hEq
      rw [Finset.card_singleton, hcard_τ] at hc; omega
    obtain ⟨v, hv_τ, hv_not⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_u, hne_u⟩)
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hv_τ, hv_not⟩, trivial⟩
  refine ⟨hu_max_le, hConj2, hConj3, hConj4, ?_⟩
  rcases lt_or_eq_of_le hu_max_le with hu_int | hu_bdry
  · obtain ⟨hL3, hzs_mem_iff, hzs_sec⟩ := hzs_int hu_int
    have hnum_eq : num_sec = zs.length := by dsimp [num_sec]; exact if_pos hu_int
    have h1_sec : 1 ≤ num_sec := by omega
    have hSecData : ∀ r : ℕ, r < num_sec →
        ∃ hr : r < zs.length ∧ (r + 1) % zs.length < zs.length,
          let w₁ := zs[r]'hr.1
          let w₂ := zs[(r + 1) % zs.length]'hr.2
          u ≠ w₁ ∧ u ≠ w₂ ∧ w₁ ≠ w₂ ∧
          0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
          ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂} := by
      intro r hr_sec
      have hr1 : r < zs.length := by omega
      have hr2 : (r + 1) % zs.length < zs.length := Nat.mod_lt _ (by omega)
      refine ⟨⟨hr1, hr2⟩, ?_⟩
      intro w₁ w₂
      have huw1 : u ≠ w₁ := fun h => hu_not_zs (h ▸ List.getElem_mem hr1)
      have huw2 : u ≠ w₂ := fun h => hu_not_zs (h ▸ List.getElem_mem hr2)
      have hw12 : w₁ ≠ w₂ := by
        intro hEq
        have hidx : r = (r + 1) % zs.length := (hzs_nodup.getElem_inj_iff).mp hEq
        by_cases hlt : r + 1 < zs.length
        · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
        · have heqL : r + 1 = zs.length := by omega
          rw [heqL, Nat.mod_self] at hidx; omega
      obtain ⟨hdet, τ, hτ, hdτ⟩ := hzs_sec ⟨r, hr1⟩
      exact ⟨huw1, huw2, hw12, hdet, τ, hτ, hdτ⟩
    have hSecTriNe : ∀ r₁ r₂ : ℕ,
        ∀ hr₁ : r₁ < zs.length ∧ (r₁ + 1) % zs.length < zs.length,
        ∀ hr₂ : r₂ < zs.length ∧ (r₂ + 1) % zs.length < zs.length,
        r₁ < num_sec → r₂ < num_sec → r₁ ≠ r₂ →
        ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin n)) ≠
          {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} := by
      intro r₁ r₂ hr₁ hr₂ hr₁_s hr₂_s hr_ne hSetEq
      have hm1 : zs[r₁]'hr₁.1 ∈ ({u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin n)) := by
        rw [← hSetEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
      have heq1 : r₁ = (r₂ + 1) % zs.length := by
        rcases hm1 with h | h | h
        · exfalso; exact hu_not_zs (h ▸ List.getElem_mem hr₁.1)
        · exfalso; exact hr_ne ((hzs_nodup.getElem_inj_iff).mp h)
        · exact (hzs_nodup.getElem_inj_iff).mp h
      have hm2 : zs[r₂]'hr₂.1 ∈ ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin n)) := by
        rw [hSetEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
      have heq2 : r₂ = (r₁ + 1) % zs.length := by
        rcases hm2 with h | h | h
        · exfalso; exact hu_not_zs (h ▸ List.getElem_mem hr₂.1)
        · exfalso; exact hr_ne ((hzs_nodup.getElem_inj_iff).mp h).symm
        · exact (hzs_nodup.getElem_inj_iff).mp h
      by_cases h1 : r₁ + 1 < zs.length <;> by_cases h2 : r₂ + 1 < zs.length
      · rw [Nat.mod_eq_of_lt h2] at heq1; rw [Nat.mod_eq_of_lt h1] at heq2; omega
      · have h2e : r₂ + 1 = zs.length := by omega
        rw [h2e, Nat.mod_self] at heq1; rw [Nat.mod_eq_of_lt h1] at heq2; omega
      · have h1e : r₁ + 1 = zs.length := by omega
        rw [Nat.mod_eq_of_lt h2] at heq1; rw [h1e, Nat.mod_self] at heq2; omega
      · omega
    refine ⟨h1_sec, hSecData, hSecTriNe, ?_⟩
    intro τ hτ hu_τ
    obtain ⟨v, hv_sd, _⟩ := hPickSpoke hτ hu_τ
    obtain ⟨z, huv, huz, hvz, hdτ⟩ := hThirdVert hτ hu_τ hv_sd
    obtain ⟨_, hdet_vz, _⟩ := hUnordEval hτ huv huz hvz hdτ
    have hv_D : v ∈ DVerts := ((hTriProps τ hτ).2.2.2.1 v (by rw [hdτ]; simp)).1
    have he_sub : ({u, v} : Finset (Fin n)) ⊆ dTriFinset τ := by
      rw [hdτ]; intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> tauto
    have hv_zs : v ∈ zs := (hzs_mem_iff v hv_D huv.symm).mpr ⟨τ, hτ, he_sub⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hv_zs
    rcases lt_or_gt_of_ne hdet_vz with hdet_neg | hdet_pos
    · let rp : ℕ := if k = 0 then zs.length - 1 else k - 1
      have hrp_sec : rp < num_sec := by dsimp [rp]; split_ifs <;> omega
      have hmod_rp : (rp + 1) % zs.length = k := by
        dsimp [rp]; split_ifs with hk0
        · rw [show zs.length - 1 + 1 = zs.length by omega, Nat.mod_self, hk0]
        · rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk_lt]
      obtain ⟨hr_p, hux₂, huw₂, hx₂w₂, hdet_p, τ_p, hτ_p, hdτ_p⟩ := hSecData rp hrp_sec
      let x₂ := zs[rp]'hr_p.1
      have hw₂_eq : zs[(rp + 1) % zs.length]'hr_p.2 = v := by
        rw [← hk_eq]; simp only [hmod_rp]
      have hdτ_p' : dTriFinset τ_p = {u, v, x₂} := by
        rw [hdτ_p, hw₂_eq]; ext y; simp; tauto
      have hdet_p' : det2D (qPos v - qPos u) (qPos x₂ - qPos u) < 0 := by
        rw [← hw₂_eq]
        have hanti : det2D (qPos (zs[(rp + 1) % zs.length]'hr_p.2) - qPos u) (qPos x₂ - qPos u) =
            -det2D (qPos x₂ - qPos u) (qPos (zs[(rp + 1) % zs.length]'hr_p.2) - qPos u) := by
          dsimp [det2D]; ring
        linarith
      have hz_eq : z = x₂ :=
        hHalfPlaneUniq hτ hτ_p huv huz hvz hdτ hux₂
          (by rw [← hw₂_eq]; exact hx₂w₂.symm) hdτ_p'
          (mul_pos_of_neg_of_neg hdet_neg hdet_p')
      refine ⟨rp, hrp_sec, hr_p, ?_⟩
      rw [hdτ, hz_eq, hw₂_eq]
      ext y; simp [x₂]; tauto
    · have hk_sec : k < num_sec := by omega
      obtain ⟨hr_k, huw₁, hux₂, hw₁x₂, hdet_k, τ_k, hτ_k, hdτ_k⟩ := hSecData k hk_sec
      let x₂ := zs[(k + 1) % zs.length]'hr_k.2
      have hw₁_eq : zs[k]'hr_k.1 = v := hk_eq
      have hdτ_k' : dTriFinset τ_k = {u, v, x₂} := by rw [hdτ_k, hw₁_eq]
      have hdet_k' : 0 < det2D (qPos v - qPos u) (qPos x₂ - qPos u) := by
        simpa [hw₁_eq] using hdet_k
      have hz_eq : z = x₂ :=
        hHalfPlaneUniq hτ hτ_k huv huz hvz hdτ hux₂
          (by simpa [hw₁_eq] using hw₁x₂) hdτ_k'
          (mul_pos hdet_pos hdet_k')
      refine ⟨k, hk_sec, hr_k, ?_⟩
      rw [hdτ, hz_eq, ← hw₁_eq]
  · obtain ⟨hL2, hzs_mem_iff, hzs_sec, hzs_end⟩ := hzs_bdry hu_bdry
    have hnot_lt : ¬ (max (|(qPos u).1|) (|(qPos u).2|) < 1) := by linarith
    have hnum_eq : num_sec = zs.length - 1 := by dsimp [num_sec]; exact if_neg hnot_lt
    have h1_sec : 1 ≤ num_sec := by omega
    have hSecData : ∀ r : ℕ, r < num_sec →
        ∃ hr : r < zs.length ∧ (r + 1) % zs.length < zs.length,
          let w₁ := zs[r]'hr.1
          let w₂ := zs[(r + 1) % zs.length]'hr.2
          u ≠ w₁ ∧ u ≠ w₂ ∧ w₁ ≠ w₂ ∧
          0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
          ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂} := by
      intro r hr_sec
      have hr1_lt : r + 1 < zs.length := by omega
      have hr_lt : r < zs.length := by omega
      have hmod : (r + 1) % zs.length = r + 1 := Nat.mod_eq_of_lt hr1_lt
      have hr2 : (r + 1) % zs.length < zs.length := by rw [hmod]; exact hr1_lt
      refine ⟨⟨hr_lt, hr2⟩, ?_⟩
      intro w₁ w₂
      have hw₂_eq : w₂ = zs[r + 1]'hr1_lt := by dsimp [w₂]; simp only [hmod]
      have huw1 : u ≠ w₁ := fun h => hu_not_zs (h ▸ List.getElem_mem hr_lt)
      have huw2 : u ≠ w₂ := fun h => hu_not_zs (h ▸ List.getElem_mem hr2)
      have hw12 : w₁ ≠ w₂ := by
        intro hEq
        rw [hw₂_eq] at hEq
        have hidx := (hzs_nodup.getElem_inj_iff).mp hEq
        omega
      obtain ⟨hdet, τ, hτ, hdτ⟩ := hzs_sec r hr1_lt
      rw [← hw₂_eq] at hdet hdτ
      exact ⟨huw1, huw2, hw12, hdet, τ, hτ, hdτ⟩
    have hSecTriNe : ∀ r₁ r₂ : ℕ,
        ∀ hr₁ : r₁ < zs.length ∧ (r₁ + 1) % zs.length < zs.length,
        ∀ hr₂ : r₂ < zs.length ∧ (r₂ + 1) % zs.length < zs.length,
        r₁ < num_sec → r₂ < num_sec → r₁ ≠ r₂ →
        ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin n)) ≠
          {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} := by
      intro r₁ r₂ hr₁ hr₂ hr₁_s hr₂_s hr_ne hSetEq
      have hmod1 : (r₁ + 1) % zs.length = r₁ + 1 := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (r₂ + 1) % zs.length = r₂ + 1 := Nat.mod_eq_of_lt (by omega)
      have hm1 : zs[r₁]'hr₁.1 ∈ ({u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin n)) := by
        rw [← hSetEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
      have heq1 : r₁ = r₂ + 1 := by
        rcases hm1 with h | h | h
        · exfalso; exact hu_not_zs (h ▸ List.getElem_mem hr₁.1)
        · exfalso; exact hr_ne ((hzs_nodup.getElem_inj_iff).mp h)
        · have := (hzs_nodup.getElem_inj_iff).mp h; omega
      have hm2 : zs[r₂]'hr₂.1 ∈ ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin n)) := by
        rw [hSetEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
      rcases hm2 with h | h | h
      · exact hu_not_zs (h ▸ List.getElem_mem hr₂.1)
      · exact hr_ne ((hzs_nodup.getElem_inj_iff).mp h).symm
      · have := (hzs_nodup.getElem_inj_iff).mp h; omega
    refine ⟨h1_sec, hSecData, hSecTriNe, ?_⟩
    intro τ hτ hu_τ
    obtain ⟨v, hv_sd, _⟩ := hPickSpoke hτ hu_τ
    obtain ⟨z, huv, huz, hvz, hdτ⟩ := hThirdVert hτ hu_τ hv_sd
    obtain ⟨_, hdet_vz, _⟩ := hUnordEval hτ huv huz hvz hdτ
    have hv_D : v ∈ DVerts := ((hTriProps τ hτ).2.2.2.1 v (by rw [hdτ]; simp)).1
    have hqz : qPos z ∈ closedSquare2 1 := ((hTriProps τ hτ).2.2.2.1 z (by rw [hdτ]; simp)).2
    have he_sub : ({u, v} : Finset (Fin n)) ⊆ dTriFinset τ := by
      rw [hdτ]; intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> tauto
    have hv_zs : v ∈ zs := (hzs_mem_iff v hv_D huv.symm).mpr ⟨τ, hτ, he_sub⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hv_zs
    by_cases hk0 : k = 0
    · have hBdry_uv : ∃ f : Finset (Fin n), isBdry f ∧ ({u, v} : Finset (Fin n)) ⊆ f := by
        have hEnd := (hzs_end ⟨k, hk_lt⟩).mpr (Or.inl hk0)
        simpa [hk_eq] using hEnd
      have h0_sec : 0 < num_sec := by omega
      obtain ⟨hr_0, huw₁, hux₂, hw₁x₂, hdet_0, τ_0, hτ_0, hdτ_0⟩ := hSecData 0 h0_sec
      let x₂ := zs[(0 + 1) % zs.length]'hr_0.2
      have hw₁_eq : zs[0]'hr_0.1 = v := by rw [← hk_eq]; simp only [hk0]
      have hdτ_0' : dTriFinset τ_0 = {u, v, x₂} := by rw [hdτ_0, hw₁_eq]
      have hqx₂ : qPos x₂ ∈ closedSquare2 1 :=
        ((hTriProps τ_0 hτ_0).2.2.2.1 x₂ (by rw [hdτ_0']; simp)).2
      have hdet_0' : 0 < det2D (qPos v - qPos u) (qPos x₂ - qPos u) := by
        simpa [hw₁_eq] using hdet_0
      have hSameSign := hBdryWallSameSign hv_D huv ⟨τ, hτ, he_sub⟩ hBdry_uv
        hqz hqx₂ hdet_vz (ne_of_gt hdet_0')
      have hz_eq : z = x₂ :=
        hHalfPlaneUniq hτ hτ_0 huv huz hvz hdτ hux₂
          (by simpa [hw₁_eq] using hw₁x₂) hdτ_0' hSameSign
      refine ⟨0, h0_sec, hr_0, ?_⟩
      rw [hdτ, hz_eq, ← hw₁_eq]
    · by_cases hk_end : k + 1 = zs.length
      · have hBdry_uv : ∃ f : Finset (Fin n), isBdry f ∧ ({u, v} : Finset (Fin n)) ⊆ f := by
          have hEnd := (hzs_end ⟨k, hk_lt⟩).mpr (Or.inr hk_end)
          simpa [hk_eq] using hEnd
        let rp : ℕ := zs.length - 2
        have hrp_sec : rp < num_sec := by dsimp [rp]; omega
        have hmod_rp : (rp + 1) % zs.length = k := by
          rw [show rp + 1 = k by dsimp [rp]; omega, Nat.mod_eq_of_lt hk_lt]
        obtain ⟨hr_p, hux₂, huw₂, hx₂w₂, hdet_p, τ_p, hτ_p, hdτ_p⟩ := hSecData rp hrp_sec
        let x₂ := zs[rp]'hr_p.1
        have hw₂_eq : zs[(rp + 1) % zs.length]'hr_p.2 = v := by
          rw [← hk_eq]; simp only [hmod_rp]
        have hdτ_p' : dTriFinset τ_p = {u, v, x₂} := by
          rw [hdτ_p, hw₂_eq]; ext y; simp; tauto
        have hqx₂ : qPos x₂ ∈ closedSquare2 1 :=
          ((hTriProps τ_p hτ_p).2.2.2.1 x₂ (by rw [hdτ_p']; simp)).2
        have hdet_p' : det2D (qPos v - qPos u) (qPos x₂ - qPos u) < 0 := by
          rw [← hw₂_eq]
          have hanti : det2D (qPos (zs[(rp + 1) % zs.length]'hr_p.2) - qPos u) (qPos x₂ - qPos u) =
              -det2D (qPos x₂ - qPos u) (qPos (zs[(rp + 1) % zs.length]'hr_p.2) - qPos u) := by
            dsimp [det2D]; ring
          linarith
        have hSameSign := hBdryWallSameSign hv_D huv ⟨τ, hτ, he_sub⟩ hBdry_uv
          hqz hqx₂ hdet_vz (ne_of_lt hdet_p')
        have hz_eq : z = x₂ :=
          hHalfPlaneUniq hτ hτ_p huv huz hvz hdτ hux₂
            (by rw [← hw₂_eq]; exact hx₂w₂.symm) hdτ_p' hSameSign
        refine ⟨rp, hrp_sec, hr_p, ?_⟩
        rw [hdτ, hz_eq, hw₂_eq]
        ext y; simp [x₂]; tauto
      · rcases lt_or_gt_of_ne hdet_vz with hdet_neg | hdet_pos
        · let rp : ℕ := k - 1
          have hrp_sec : rp < num_sec := by dsimp [rp]; omega
          have hmod_rp : (rp + 1) % zs.length = k := by
            rw [show rp + 1 = k by dsimp [rp]; omega, Nat.mod_eq_of_lt hk_lt]
          obtain ⟨hr_p, hux₂, huw₂, hx₂w₂, hdet_p, τ_p, hτ_p, hdτ_p⟩ := hSecData rp hrp_sec
          let x₂ := zs[rp]'hr_p.1
          have hw₂_eq : zs[(rp + 1) % zs.length]'hr_p.2 = v := by
            rw [← hk_eq]; simp only [hmod_rp]
          have hdτ_p' : dTriFinset τ_p = {u, v, x₂} := by
            rw [hdτ_p, hw₂_eq]; ext y; simp; tauto
          have hdet_p' : det2D (qPos v - qPos u) (qPos x₂ - qPos u) < 0 := by
            rw [← hw₂_eq]
            have hanti : det2D (qPos (zs[(rp + 1) % zs.length]'hr_p.2) - qPos u) (qPos x₂ - qPos u) =
                -det2D (qPos x₂ - qPos u) (qPos (zs[(rp + 1) % zs.length]'hr_p.2) - qPos u) := by
              dsimp [det2D]; ring
            linarith
          have hz_eq : z = x₂ :=
            hHalfPlaneUniq hτ hτ_p huv huz hvz hdτ hux₂
              (by rw [← hw₂_eq]; exact hx₂w₂.symm) hdτ_p'
              (mul_pos_of_neg_of_neg hdet_neg hdet_p')
          refine ⟨rp, hrp_sec, hr_p, ?_⟩
          rw [hdτ, hz_eq, hw₂_eq]
          ext y; simp [x₂]; tauto
        · have hk_sec : k < num_sec := by omega
          obtain ⟨hr_k, huw₁, hux₂, hw₁x₂, hdet_k, τ_k, hτ_k, hdτ_k⟩ := hSecData k hk_sec
          let x₂ := zs[(k + 1) % zs.length]'hr_k.2
          have hw₁_eq : zs[k]'hr_k.1 = v := hk_eq
          have hdτ_k' : dTriFinset τ_k = {u, v, x₂} := by rw [hdτ_k, hw₁_eq]
          have hdet_k' : 0 < det2D (qPos v - qPos u) (qPos x₂ - qPos u) := by
            simpa [hw₁_eq] using hdet_k
          have hz_eq : z = x₂ :=
            hHalfPlaneUniq hτ hτ_k huv huz hvz hdτ hux₂
              (by simpa [hw₁_eq] using hw₁x₂) hdτ_k'
              (mul_pos hdet_pos hdet_k')
          refine ⟨k, hk_sec, hr_k, ?_⟩
          rw [hdτ, hz_eq, ← hw₁_eq]


theorem zh_sssp_sector_fan_subdiv_hull_and_int : ∀ (q_u q_w1 q_w2 : ℝ × ℝ) (N₁ N₂ : ℕ),
      0 < det2D (q_w1 - q_u) (q_w2 - q_u) → 1 ≤ N₁ → 1 ≤ N₂ →
      let m₁ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w1
      let m₂ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w2
      let c_τ := (1 / 3 : ℝ) • q_u + (1 / 3 : ℝ) • q_w1 + (1 / 3 : ℝ) • q_w2
      let secSegs : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
        ((List.range N₁).map (fun k =>
          (zhWallFanPt2D m₁ c_τ N₁ k, zhWallFanPt2D m₁ c_τ N₁ (k + 1)))) ++
        ((List.range N₂).reverse.map (fun k =>
          (zhWallFanPt2D m₂ c_τ N₂ (k + 1), zhWallFanPt2D m₂ c_τ N₂ k)))
      secSegs.length = N₁ + N₂ ∧
      (∀ h0 : 0 < secSegs.length, (secSegs[0]'h0).1 = m₁) ∧
      (∀ hL : 0 < secSegs.length,
        (secSegs[secSegs.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one)).2 = m₂) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < secSegs.length,
        (secSegs[k]'(Nat.lt_of_succ_lt hk)).2 = (secSegs[k + 1]'hk).1) ∧
      segment ℝ m₁ c_τ ∪ segment ℝ m₂ c_τ = (⋃ seg ∈ secSegs, segment ℝ seg.1 seg.2) ∧
      triHull2D (q_u, m₁, c_τ) ∪ triHull2D (q_u, m₂, c_τ) =
        (⋃ seg ∈ secSegs, triHull2D (q_u, seg.1, seg.2)) ∧
      (∀ seg ∈ secSegs, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - q_u) (seg.2 - q_u)) ∧
      (∀ k : Fin secSegs.length,
        (k.val < N₁ →
          segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 ⊆ segment ℝ m₁ c_τ ∧
          (m₁ ∈ segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 → k.val = 0)) ∧
        (N₁ ≤ k.val →
          segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 ⊆ segment ℝ m₂ c_τ ∧
          (m₂ ∈ segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 →
            k.val + 1 = secSegs.length))) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < secSegs.length,
        segment ℝ (secSegs[k]'(Nat.lt_of_succ_lt hk)).1 (secSegs[k]'(Nat.lt_of_succ_lt hk)).2 ∩
          segment ℝ (secSegs[k + 1]'hk).1 (secSegs[k + 1]'hk).2 ⊆
            {(secSegs[k]'(Nat.lt_of_succ_lt hk)).2}) ∧
      (∀ a b : Fin secSegs.length, a.val + 1 < b.val →
        Disjoint
          (segment ℝ (secSegs[a.val]'a.isLt).1 (secSegs[a.val]'a.isLt).2)
          (segment ℝ (secSegs[b.val]'b.isLt).1 (secSegs[b.val]'b.isLt).2)) ∧
      (∀ i j : Fin secSegs.length, i ≠ j →
        Disjoint
          (interior (triHull2D (q_u, (secSegs[i.val]'i.isLt).1, (secSegs[i.val]'i.isLt).2)))
          (interior (triHull2D (q_u, (secSegs[j.val]'j.isLt).1,
            (secSegs[j.val]'j.isLt).2)))) ∧
      (∀ i : Fin secSegs.length,
        ∀ p ∈ interior (triHull2D (q_u, (secSegs[i.val]'i.isLt).1, (secSegs[i.val]'i.isLt).2)),
          (i.val < N₁ →
            ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
              p = μ₀ • q_u + μ₁ • m₁ + μ₂ • c_τ) ∧
          (N₁ ≤ i.val →
            ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
              p = μ₀ • q_u + μ₁ • m₂ + μ₂ • c_τ)) :=
by
  intro q_u q_w1 q_w2 N₁ N₂ hD hN₁ hN₂ m₁ m₂ c_τ secSegs
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₁_ne : (N₁ : ℝ) ≠ 0 := ne_of_gt hN₁_pos
  have hN₂_ne : (N₂ : ℝ) ≠ 0 := ne_of_gt hN₂_pos
  have hTriHullIff : ∀ (O A B p : ℝ × ℝ),
      p ∈ triHull2D (O, A, B) ↔
        ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
          p = μ₀ • O + μ₁ • A + μ₂ • B := by
    intro O A B p
    let S : Set (ℝ × ℝ) :=
      {x | ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        x = μ₀ • O + μ₁ • A + μ₂ • B}
    have hSub : ({O, A, B} : Set (ℝ × ℝ)) ⊆ S := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConvS : Convex ℝ S := by
      rintro x ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμs, rfl⟩
        y ⟨ν₀, ν₁, ν₂, hν₀, hν₁, hν₂, hνs, rfl⟩ a b ha hb hab
      refine ⟨a * μ₀ + b * ν₀, a * μ₁ + b * ν₁, a * μ₂ + b * ν₂,
        add_nonneg (mul_nonneg ha hμ₀) (mul_nonneg hb hν₀),
        add_nonneg (mul_nonneg ha hμ₁) (mul_nonneg hb hν₁),
        add_nonneg (mul_nonneg ha hμ₂) (mul_nonneg hb hν₂),
        by
          calc (a * μ₀ + b * ν₀) + (a * μ₁ + b * ν₁) + (a * μ₂ + b * ν₂)
              = a * (μ₀ + μ₁ + μ₂) + b * (ν₀ + ν₁ + ν₂) := by ring
            _ = a * 1 + b * 1 := by rw [hμs, hνs]
            _ = 1 := by linarith,
        ?_⟩
      ext <;> dsimp <;> ring
    constructor
    · intro hp
      exact convexHull_min hSub hConvS hp
    · rintro ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμs, rfl⟩
      have hO : O ∈ triHull2D (O, A, B) := subset_convexHull ℝ _ (by simp)
      have hA : A ∈ triHull2D (O, A, B) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (O, A, B) := subset_convexHull ℝ _ (by simp)
      have hC := convex_convexHull ℝ ({O, A, B} : Set (ℝ × ℝ))
      by_cases hs0 : μ₁ + μ₂ = 0
      · have h1 : μ₁ = 0 := by linarith
        have h2 : μ₂ = 0 := by linarith
        have h0 : μ₀ = 1 := by linarith
        simpa [h0, h1, h2] using hO
      · have hs_pos : 0 < μ₁ + μ₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
        have hs_ne : μ₁ + μ₂ ≠ 0 := ne_of_gt hs_pos
        let q := (μ₁ / (μ₁ + μ₂)) • A + (μ₂ / (μ₁ + μ₂)) • B
        have hq : q ∈ triHull2D (O, A, B) :=
          hC hA hB (div_nonneg hμ₁ (le_of_lt hs_pos)) (div_nonneg hμ₂ (le_of_lt hs_pos))
            (by field_simp [hs_ne])
        have hEq : μ₀ • O + μ₁ • A + μ₂ • B = μ₀ • O + (μ₁ + μ₂) • q := by
          dsimp [q]; ext <;> dsimp <;> field_simp [hs_ne] <;> ring
        rw [hEq]
        exact hC hO hq hμ₀ (le_of_lt hs_pos) (by linarith)
  have hSubdivCover : ∀ (O A B : ℝ × ℝ) (N : ℕ), 1 ≤ N →
      (∀ k : ℕ, k < N →
        segment ℝ (zhWallFanPt2D A B N k) (zhWallFanPt2D A B N (k + 1)) ⊆ segment ℝ A B ∧
        triHull2D (O, zhWallFanPt2D A B N k, zhWallFanPt2D A B N (k + 1)) ⊆ triHull2D (O, A, B)) ∧
      (∀ p ∈ segment ℝ A B, ∃ k : ℕ, k < N ∧
        p ∈ segment ℝ (zhWallFanPt2D A B N k) (zhWallFanPt2D A B N (k + 1))) ∧
      (∀ p ∈ triHull2D (O, A, B), ∃ k : ℕ, k < N ∧
        p ∈ triHull2D (O, zhWallFanPt2D A B N k, zhWallFanPt2D A B N (k + 1))) := by
    intro O A B N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hPtSeg : ∀ j : ℕ, j ≤ N → zhWallFanPt2D A B N j ∈ segment ℝ A B := by
      intro j hj
      rw [segment_eq_image]
      refine ⟨(j : ℝ) / (N : ℝ), ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos),
        (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj)⟩, rfl⟩
    have hSegCover : ∀ p ∈ segment ℝ A B, ∃ k : ℕ, k < N ∧
        p ∈ segment ℝ (zhWallFanPt2D A B N k) (zhWallFanPt2D A B N (k + 1)) := by
      intro p hp
      rw [segment_eq_image] at hp
      obtain ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩ := hp
      let s := (N : ℝ) * lam
      have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hlam0
      have hsN : s ≤ (N : ℝ) := by
        dsimp [s]
        exact le_trans (mul_le_mul_of_nonneg_left hlam1 (Nat.cast_nonneg N)) (by rw [mul_one])
      let fl := (Int.floor s).toNat
      have hfl_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
      have hfl_int : (fl : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_nonneg
      have hfl_real : (fl : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hfl_int
      let k : ℕ := min (N - 1) fl
      have hk_lt : k < N := by omega
      let α : ℝ := s - (k : ℝ)
      have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
        by_cases hle : fl ≤ N - 1
        · have hk_fl : k = fl := min_eq_right hle
          dsimp [α]; rw [hk_fl, hfl_real]
          exact ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
        · have hge : N ≤ fl := by omega
          have hN_le_fl : (N : ℝ) ≤ (fl : ℝ) := Nat.cast_le.mpr hge
          have hs_eq : s = (N : ℝ) := by linarith [Int.floor_le s]
          have hk_N1 : k = N - 1 := min_eq_left (by omega)
          have hk_cast : (k : ℝ) = (N : ℝ) - 1 := by
            rw [hk_N1, Nat.cast_sub hN, Nat.cast_one]
          dsimp [α]; rw [hs_eq, hk_cast]
          exact ⟨by norm_num, by norm_num⟩
      refine ⟨k, hk_lt, ?_⟩
      rw [segment_eq_image]
      refine ⟨α, hα, ?_⟩
      dsimp only [zhWallFanPt2D, α, s]
      push_cast
      ext <;> dsimp <;> field_simp [hN_ne] <;> ring
    refine ⟨?_, hSegCover, ?_⟩
    · intro k hk
      refine ⟨(convex_segment A B).segment_subset (hPtSeg k (by omega)) (hPtSeg (k + 1) (by omega)), ?_⟩
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp)
      · have hAB : segment ℝ A B ⊆ triHull2D (O, A, B) :=
          (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        exact hAB (hPtSeg k (by omega))
      · have hAB : segment ℝ A B ⊆ triHull2D (O, A, B) :=
          (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        exact hAB (hPtSeg (k + 1) (by omega))
    · intro p hp
      obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμs, rfl⟩ := (hTriHullIff O A B p).mp hp
      by_cases hs0 : μ₁ + μ₂ = 0
      · have h1 : μ₁ = 0 := by linarith
        have h2 : μ₂ = 0 := by linarith
        have h0 : μ₀ = 1 := by linarith
        refine ⟨0, by omega, ?_⟩
        dsimp [triHull2D]
        simpa [h0, h1, h2] using (subset_convexHull ℝ
          ({O, zhWallFanPt2D A B N 0, zhWallFanPt2D A B N 1} : Set (ℝ × ℝ)) (by simp))
      · have hs_pos : 0 < μ₁ + μ₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
        have hs_ne : μ₁ + μ₂ ≠ 0 := ne_of_gt hs_pos
        let q := (1 - μ₂ / (μ₁ + μ₂)) • A + (μ₂ / (μ₁ + μ₂)) • B
        have hq_seg : q ∈ segment ℝ A B := by
          rw [segment_eq_image]
          refine ⟨μ₂ / (μ₁ + μ₂), ⟨div_nonneg hμ₂ (le_of_lt hs_pos),
            (div_le_one hs_pos).mpr (by linarith)⟩, rfl⟩
        obtain ⟨k, hk_lt, hq_k⟩ := hSegCover q hq_seg
        rw [segment_eq_image] at hq_k
        obtain ⟨α, ⟨hα0, hα1⟩, hq_eq⟩ := hq_k
        refine ⟨k, hk_lt, (hTriHullIff O _ _ _).mpr ?_⟩
        refine ⟨μ₀, (μ₁ + μ₂) * (1 - α), (μ₁ + μ₂) * α,
          hμ₀, mul_nonneg (le_of_lt hs_pos) (by linarith), mul_nonneg (le_of_lt hs_pos) hα0,
          by linarith, ?_⟩
        have h1 : μ₁ • A + μ₂ • B = (μ₁ + μ₂) • q := by
          dsimp [q]; ext <;> dsimp <;> field_simp [hs_ne] <;> ring
        rw [add_assoc, h1, ← hq_eq]
        ext <;> dsimp <;> ring
  have hLineInj : ∀ {A B : ℝ × ℝ} {θ₁ θ₂ : ℝ}, A ≠ B →
      (1 - θ₁) • A + θ₁ • B = (1 - θ₂) • A + θ₂ • B → θ₁ = θ₂ := by
    intro A B θ₁ θ₂ hne hEq
    have hsub : (θ₁ - θ₂) • (B - A) = 0 := by
      ext
      · have h1 := congrArg Prod.fst hEq; dsimp at h1 ⊢; linarith
      · have h2 := congrArg Prod.snd hEq; dsimp at h2 ⊢; linarith
    rcases smul_eq_zero.mp hsub with h0 | hBA
    · linarith
    · exfalso; exact hne (sub_eq_zero.mp hBA).symm
  have hCramerInt : ∀ (O P Q p : ℝ × ℝ),
      0 < det2D (P - O) (Q - O) →
      p ∈ interior (triHull2D (O, P, Q)) →
      ∃ β₀ β₁ β₂ : ℝ, 0 < β₀ ∧ 0 < β₁ ∧ 0 < β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
        p = β₀ • O + β₁ • P + β₂ • Q := by
    intro O P Q p hDs hp
    set Ds := det2D (P - O) (Q - O)
    have hDs_ne : Ds ≠ 0 := ne_of_gt hDs
    let β₁ : ℝ × ℝ → ℝ := fun x => det2D (x - O) (Q - O) / Ds
    let β₂ : ℝ × ℝ → ℝ := fun x => det2D (P - O) (x - O) / Ds
    let β₀ : ℝ × ℝ → ℝ := fun x => 1 - β₁ x - β₂ x
    have hBaryEq : ∀ x : ℝ × ℝ, β₀ x • O + β₁ x • P + β₂ x • Q = x := by
      intro x
      have hb1_mul : β₁ x * Ds = det2D (x - O) (Q - O) := div_mul_cancel₀ _ hDs_ne
      have hb2_mul : β₂ x * Ds = det2D (P - O) (x - O) := div_mul_cancel₀ _ hDs_ne
      ext
      · apply mul_right_cancel₀ hDs_ne
        calc (β₀ x • O + β₁ x • P + β₂ x • Q).1 * Ds
            = (Ds - β₁ x * Ds - β₂ x * Ds) * O.1 + (β₁ x * Ds) * P.1 + (β₂ x * Ds) * Q.1 := by
                dsimp [β₀]; ring
          _ = (Ds - det2D (x - O) (Q - O) - det2D (P - O) (x - O)) * O.1 +
              det2D (x - O) (Q - O) * P.1 + det2D (P - O) (x - O) * Q.1 := by
                rw [hb1_mul, hb2_mul]
          _ = x.1 * Ds := by dsimp [Ds, det2D]; ring
      · apply mul_right_cancel₀ hDs_ne
        calc (β₀ x • O + β₁ x • P + β₂ x • Q).2 * Ds
            = (Ds - β₁ x * Ds - β₂ x * Ds) * O.2 + (β₁ x * Ds) * P.2 + (β₂ x * Ds) * Q.2 := by
                dsimp [β₀]; ring
          _ = (Ds - det2D (x - O) (Q - O) - det2D (P - O) (x - O)) * O.2 +
              det2D (x - O) (Q - O) * P.2 + det2D (P - O) (x - O) * Q.2 := by
                rw [hb1_mul, hb2_mul]
          _ = x.2 * Ds := by dsimp [Ds, det2D]; ring
    have hBaryUniq : ∀ (x : ℝ × ℝ) (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
        x = c₀ • O + c₁ • P + c₂ • Q → β₀ x = c₀ ∧ β₁ x = c₁ ∧ β₂ x = c₂ := by
      intro x c₀ c₁ c₂ hcs hx
      have hc0_eq : c₀ = 1 - c₁ - c₂ := by linarith
      have hb1 : β₁ x = c₁ := by
        dsimp only [β₁]; rw [hx, hc0_eq]; field_simp [hDs_ne]; dsimp [Ds, det2D]; ring
      have hb2 : β₂ x = c₂ := by
        dsimp only [β₂]; rw [hx, hc0_eq]; field_simp [hDs_ne]; dsimp [Ds, det2D]; ring
      exact ⟨by dsimp [β₀]; linarith, hb1, hb2⟩
    have hHullNonneg : ∀ x ∈ triHull2D (O, P, Q), 0 ≤ β₀ x ∧ 0 ≤ β₁ x ∧ 0 ≤ β₂ x := by
      intro x hx
      obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcs, hxeq⟩ := (hTriHullIff O P Q x).mp hx
      obtain ⟨e0, e1, e2⟩ := hBaryUniq x c₀ c₁ c₂ hcs hxeq
      exact ⟨e0 ▸ hc₀, e1 ▸ hc₁, e2 ▸ hc₂⟩
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    let M := 2 * (1 + ‖P - O‖ + ‖Q - O‖)
    have hM_pos : 0 < M := by
      dsimp [M]; linarith [norm_nonneg (P - O), norm_nonneg (Q - O)]
    let δ := ε / M
    have hδ : 0 < δ := div_pos hε hM_pos
    have hInHull : ∀ v : ℝ × ℝ, ‖v‖ ≤ ‖P - O‖ + ‖Q - O‖ → p + δ • v ∈ triHull2D (O, P, Q) := by
      intro v hv
      apply interior_subset
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ)]
      have h1 : δ * ‖v‖ ≤ δ * (‖P - O‖ + ‖Q - O‖) :=
        mul_le_mul_of_nonneg_left hv (le_of_lt hδ)
      have h2 : δ * M = ε := div_mul_cancel₀ ε (ne_of_gt hM_pos)
      have hltM : ‖P - O‖ + ‖Q - O‖ < M := by
        dsimp [M]; linarith [norm_nonneg (P - O), norm_nonneg (Q - O)]
      have h3 : δ * (‖P - O‖ + ‖Q - O‖) < δ * M :=
        mul_lt_mul_of_pos_left hltM hδ
      linarith
    have hx1 : p + δ • (-(P - O)) ∈ triHull2D (O, P, Q) :=
      hInHull (-(P - O)) (by rw [norm_neg]; linarith [norm_nonneg (Q - O)])
    have hx2 : p + δ • (-(Q - O)) ∈ triHull2D (O, P, Q) :=
      hInHull (-(Q - O)) (by rw [norm_neg]; linarith [norm_nonneg (P - O)])
    have hx3 : p + δ • (P - O) ∈ triHull2D (O, P, Q) :=
      hInHull (P - O) (by linarith [norm_nonneg (Q - O)])
    have hb1_pos : 0 < β₁ p := by
      have hnonneg := (hHullNonneg _ hx1).2.1
      have hshift : β₁ (p + δ • (-(P - O))) = β₁ p - δ := by
        dsimp only [β₁]; field_simp [hDs_ne]; dsimp [Ds, det2D]; ring
      linarith
    have hb2_pos : 0 < β₂ p := by
      have hnonneg := (hHullNonneg _ hx2).2.2
      have hshift : β₂ (p + δ • (-(Q - O))) = β₂ p - δ := by
        dsimp only [β₂]; field_simp [hDs_ne]; dsimp [Ds, det2D]; ring
      linarith
    have hb0_pos : 0 < β₀ p := by
      have hnonneg := (hHullNonneg _ hx3).1
      have hshift : β₀ (p + δ • (P - O)) = β₀ p - δ := by
        dsimp only [β₀, β₁, β₂]; field_simp [hDs_ne]; dsimp [Ds, det2D]; ring
      linarith
    exact ⟨β₀ p, β₁ p, β₂ p, hb0_pos, hb1_pos, hb2_pos, by dsimp [β₀]; ring, (hBaryEq p).symm⟩
  have hLen : secSegs.length = N₁ + N₂ := by
    simp [secSegs]
  have hGetLeft : ∀ (k : ℕ) (hk : k < N₁),
      secSegs[k]'(by omega) = (zhWallFanPt2D m₁ c_τ N₁ k, zhWallFanPt2D m₁ c_τ N₁ (k + 1)) := by
    intro k hk
    dsimp only [secSegs]
    rw [List.getElem_append_left (by simp; exact hk)]
    simp
  have hGetRight : ∀ (k : ℕ) (hk1 : N₁ ≤ k) (hk2 : k < N₁ + N₂),
      let r := N₂ - 1 - (k - N₁)
      secSegs[k]'(by omega) = (zhWallFanPt2D m₂ c_τ N₂ (r + 1), zhWallFanPt2D m₂ c_τ N₂ r) := by
    intro k hk1 hk2
    dsimp only [secSegs]
    rw [List.getElem_append_right (by simp; exact hk1)]
    simp
  have hDetM1C : det2D (m₁ - q_u) (c_τ - q_u) = det2D (q_w1 - q_u) (q_w2 - q_u) / 6 := by
    dsimp [m₁, c_τ, det2D]; ring
  have hDetM2C : det2D (c_τ - q_u) (m₂ - q_u) = det2D (q_w1 - q_u) (q_w2 - q_u) / 6 := by
    dsimp [m₂, c_τ, det2D]; ring
  have hDetCrossC : det2D (m₁ - c_τ) (m₂ - c_τ) = - (det2D (q_w1 - q_u) (q_w2 - q_u) / 12) := by
    dsimp [m₁, m₂, c_τ, det2D]; ring
  have hm1_ne_c : m₁ ≠ c_τ := by
    intro hEq
    have hd : det2D (m₁ - c_τ) (m₂ - c_τ) = 0 := by rw [hEq]; simp [det2D]
    linarith [hDetCrossC]
  have hm2_ne_c : m₂ ≠ c_τ := by
    intro hEq
    have hd : det2D (m₁ - c_τ) (m₂ - c_τ) = 0 := by rw [hEq]; simp [det2D]
    linarith [hDetCrossC]
  have hCrossSegInter : segment ℝ m₁ c_τ ∩ segment ℝ m₂ c_τ ⊆ {c_τ} := by
    rintro p ⟨hp1, hp2⟩
    rw [segment_eq_image] at hp1 hp2
    obtain ⟨θ₁, _, rfl⟩ := hp1
    obtain ⟨θ₂, _, hEq⟩ := hp2
    have hDiff : (1 - θ₁) • m₁ + θ₁ • c_τ - c_τ = (1 - θ₂) • m₂ + θ₂ • c_τ - c_τ :=
      congrArg (· - c_τ) hEq.symm
    have hSmul : (1 - θ₁) • (m₁ - c_τ) = (1 - θ₂) • (m₂ - c_τ) := by
      ext
      · have h1 := congrArg Prod.fst hDiff; dsimp at h1 ⊢; linarith
      · have h2 := congrArg Prod.snd hDiff; dsimp at h2 ⊢; linarith
    have hDetEq : det2D ((1 - θ₁) • (m₁ - c_τ)) (m₂ - c_τ) =
        det2D ((1 - θ₂) • (m₂ - c_τ)) (m₂ - c_τ) := by rw [hSmul]
    have hZero : (1 - θ₁) * det2D (m₁ - c_τ) (m₂ - c_τ) = 0 := by
      dsimp [det2D] at hDetEq ⊢; linarith
    have hθ₁ : 1 - θ₁ = 0 := by
      rcases mul_eq_zero.mp hZero with h1 | h2
      · exact h1
      · exfalso; linarith [hDetCrossC]
    have hθ₁_1 : θ₁ = 1 := by linarith
    simp [hθ₁_1]
  have hSegParamLeft : ∀ (k : ℕ) (hk : k < N₁) (p : ℝ × ℝ),
      p ∈ segment ℝ (secSegs[k]'(by omega)).1 (secSegs[k]'(by omega)).2 →
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        p = (1 - (((k : ℝ) + α) / (N₁ : ℝ))) • m₁ + (((k : ℝ) + α) / (N₁ : ℝ)) • c_τ ∧
        p = (1 - α) • zhWallFanPt2D m₁ c_τ N₁ k + α • zhWallFanPt2D m₁ c_τ N₁ (k + 1) := by
    intro k hk p hp
    rw [hGetLeft k hk, segment_eq_image] at hp
    obtain ⟨α, hα, rfl⟩ := hp
    refine ⟨α, hα, ?_, rfl⟩
    dsimp [zhWallFanPt2D]
    push_cast
    ext <;> dsimp <;> field_simp [hN₁_ne] <;> ring
  have hSegParamRight : ∀ (k : ℕ) (hk1 : N₁ ≤ k) (hk2 : k < N₁ + N₂) (p : ℝ × ℝ),
      let r := N₂ - 1 - (k - N₁)
      p ∈ segment ℝ (secSegs[k]'(by omega)).1 (secSegs[k]'(by omega)).2 →
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        p = (1 - (((r : ℝ) + 1 - α) / (N₂ : ℝ))) • m₂ + (((r : ℝ) + 1 - α) / (N₂ : ℝ)) • c_τ ∧
        p = (1 - α) • zhWallFanPt2D m₂ c_τ N₂ (r + 1) + α • zhWallFanPt2D m₂ c_τ N₂ r := by
    intro k hk1 hk2 r p hp
    rw [hGetRight k hk1 hk2, segment_eq_image] at hp
    obtain ⟨α, hα, rfl⟩ := hp
    refine ⟨α, hα, ?_, rfl⟩
    dsimp [zhWallFanPt2D]
    push_cast
    ext <;> dsimp <;> field_simp [hN₂_ne] <;> ring
  have hSegDetPos : ∀ seg ∈ secSegs, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - q_u) (seg.2 - q_u) := by
    intro seg hseg
    have hpos : 0 < det2D (seg.1 - q_u) (seg.2 - q_u) := by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hseg
      by_cases hk : idx < N₁
      · rw [hGetLeft idx hk]
        have hEq : det2D (zhWallFanPt2D m₁ c_τ N₁ idx - q_u)
            (zhWallFanPt2D m₁ c_τ N₁ (idx + 1) - q_u) =
            det2D (q_w1 - q_u) (q_w2 - q_u) / (6 * (N₁ : ℝ)) := by
          dsimp [zhWallFanPt2D, m₁, c_τ, det2D]
          push_cast
          field_simp [hN₁_ne]
          ring
        rw [hEq]
        exact div_pos hD (by positivity)
      · rw [hGetRight idx (by omega) (by omega)]
        set r := N₂ - 1 - (idx - N₁)
        have hEq : det2D (zhWallFanPt2D m₂ c_τ N₂ (r + 1) - q_u)
            (zhWallFanPt2D m₂ c_τ N₂ r - q_u) =
            det2D (q_w1 - q_u) (q_w2 - q_u) / (6 * (N₂ : ℝ)) := by
          dsimp [zhWallFanPt2D, m₂, c_τ, det2D]
          push_cast
          field_simp [hN₂_ne]
          ring
        rw [hEq]
        exact div_pos hD (by positivity)
    refine ⟨?_, hpos⟩
    intro hEq
    rw [hEq] at hpos
    dsimp [det2D] at hpos
    linarith
  have hIntDecomp : ∀ (i : Fin secSegs.length)
      (p : ℝ × ℝ), p ∈ interior (triHull2D (q_u, (secSegs[i.val]'i.isLt).1, (secSegs[i.val]'i.isLt).2)) →
      (i.val < N₁ →
        ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
          p = μ₀ • q_u + μ₁ • m₁ + μ₂ • c_τ ∧
          (i.val : ℝ) * (μ₁ + μ₂) < (N₁ : ℝ) * μ₂ ∧
          (N₁ : ℝ) * μ₂ < ((i.val : ℝ) + 1) * (μ₁ + μ₂)) ∧
      (N₁ ≤ i.val →
        let r := N₂ - 1 - (i.val - N₁)
        ∃ ν₀ ν₁ ν₂ : ℝ, 0 < ν₀ ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ ν₀ + ν₁ + ν₂ = 1 ∧
          p = ν₀ • q_u + ν₁ • m₂ + ν₂ • c_τ ∧
          (r : ℝ) * (ν₁ + ν₂) < (N₂ : ℝ) * ν₂ ∧
          (N₂ : ℝ) * ν₂ < ((r : ℝ) + 1) * (ν₁ + ν₂)) := by
    intro i p hp
    have hDs := (hSegDetPos (secSegs[i.val]'i.isLt) (List.getElem_mem _)).2
    obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, hp_eq⟩ :=
      hCramerInt q_u (secSegs[i.val]'i.isLt).1 (secSegs[i.val]'i.isLt).2 p hDs hp
    refine ⟨?_, ?_⟩
    · intro hi
      rw [hGetLeft i.val hi] at hp_eq
      let k := i.val
      let μ₀ := β₀
      let μ₁ := β₁ * (1 - (k : ℝ) / (N₁ : ℝ)) + β₂ * (1 - ((k + 1 : ℕ) : ℝ) / (N₁ : ℝ))
      let μ₂ := β₁ * ((k : ℝ) / (N₁ : ℝ)) + β₂ * (((k + 1 : ℕ) : ℝ) / (N₁ : ℝ))
      have hk1_le : (k : ℝ) + 1 ≤ (N₁ : ℝ) := by exact_mod_cast hi
      have h1k_pos : 0 < 1 - (k : ℝ) / (N₁ : ℝ) := by
        rw [sub_pos, div_lt_one hN₁_pos]; linarith
      have h1k1_nonneg : 0 ≤ 1 - ((k + 1 : ℕ) : ℝ) / (N₁ : ℝ) := by
        push_cast; rw [sub_nonneg, div_le_one hN₁_pos]; exact hk1_le
      have hμ₁_pos : 0 < μ₁ :=
        add_pos_of_pos_of_nonneg (mul_pos hβ₁ h1k_pos) (mul_nonneg (le_of_lt hβ₂) h1k1_nonneg)
      have hμ₂_pos : 0 < μ₂ :=
        add_pos_of_nonneg_of_pos
          (mul_nonneg (le_of_lt hβ₁) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN₁_pos)))
          (mul_pos hβ₂ (div_pos (by positivity) hN₁_pos))
      have hsum : μ₁ + μ₂ = β₁ + β₂ := by dsimp [μ₁, μ₂]; ring
      have hNμ₂ : (N₁ : ℝ) * μ₂ = (k : ℝ) * (β₁ + β₂) + β₂ := by
        dsimp [μ₂]; push_cast; field_simp [hN₁_ne]; ring
      refine ⟨μ₀, μ₁, μ₂, hβ₀, hμ₁_pos, hμ₂_pos, by linarith, ?_, ?_, ?_⟩
      · rw [hp_eq]
        dsimp [μ₀, μ₁, μ₂, zhWallFanPt2D, k]
        ext <;> dsimp <;> ring
      · dsimp [k] at hNμ₂; linarith
      · dsimp [k] at hNμ₂; linarith
    · intro hi
      have hi2 : i.val < N₁ + N₂ := by omega
      rw [hGetRight i.val hi hi2] at hp_eq
      let r := N₂ - 1 - (i.val - N₁)
      have hr_lt : r < N₂ := by dsimp [r]; omega
      let ν₀ := β₀
      let ν₁ := β₁ * (1 - ((r + 1 : ℕ) : ℝ) / (N₂ : ℝ)) + β₂ * (1 - (r : ℝ) / (N₂ : ℝ))
      let ν₂ := β₁ * (((r + 1 : ℕ) : ℝ) / (N₂ : ℝ)) + β₂ * ((r : ℝ) / (N₂ : ℝ))
      have hr1_le : (r : ℝ) + 1 ≤ (N₂ : ℝ) := by exact_mod_cast hr_lt
      have h1r1_nonneg : 0 ≤ 1 - ((r + 1 : ℕ) : ℝ) / (N₂ : ℝ) := by
        push_cast; rw [sub_nonneg, div_le_one hN₂_pos]; exact hr1_le
      have h1r_pos : 0 < 1 - (r : ℝ) / (N₂ : ℝ) := by
        rw [sub_pos, div_lt_one hN₂_pos]; linarith
      have hν₁_pos : 0 < ν₁ :=
        add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hβ₁) h1r1_nonneg) (mul_pos hβ₂ h1r_pos)
      have hν₂_pos : 0 < ν₂ :=
        add_pos_of_pos_of_nonneg
          (mul_pos hβ₁ (div_pos (by positivity) hN₂_pos))
          (mul_nonneg (le_of_lt hβ₂) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN₂_pos)))
      have hsum : ν₁ + ν₂ = β₁ + β₂ := by dsimp [ν₁, ν₂]; ring
      have hNν₂ : (N₂ : ℝ) * ν₂ = (r : ℝ) * (β₁ + β₂) + β₁ := by
        dsimp [ν₂]; push_cast; field_simp [hN₂_ne]; ring
      refine ⟨ν₀, ν₁, ν₂, hβ₀, hν₁_pos, hν₂_pos, by linarith, ?_, ?_, ?_⟩
      · rw [hp_eq]
        dsimp [ν₀, ν₁, ν₂, zhWallFanPt2D, r]
        ext <;> dsimp <;> ring
      · linarith
      · linarith
  refine ⟨hLen, ?_, ?_, ?_, ?_, ?_, hSegDetPos, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [hGetLeft 0 (by omega)]
    dsimp [zhWallFanPt2D]
    simp
  · intro hL
    have hk1 : N₁ ≤ secSegs.length - 1 := by omega
    have hk2 : secSegs.length - 1 < N₁ + N₂ := by omega
    rw [hGetRight (secSegs.length - 1) hk1 hk2]
    have hr0 : N₂ - 1 - (secSegs.length - 1 - N₁) = 0 := by omega
    dsimp only
    rw [hr0]
    dsimp [zhWallFanPt2D]
    simp
  · intro k hk
    by_cases hk1 : k + 1 < N₁
    · rw [hGetLeft k (by omega), hGetLeft (k + 1) hk1]
    · by_cases hkEq : k + 1 = N₁
      · rw [hGetLeft k (by omega), hGetRight (k + 1) (by omega) (by omega)]
        dsimp only
        have hr_top : N₂ - 1 - (k + 1 - N₁) + 1 = N₂ := by omega
        rw [hr_top, hkEq]
        dsimp [zhWallFanPt2D]
        rw [div_self hN₁_ne, div_self hN₂_ne]
        simp
      · rw [hGetRight k (by omega) (by omega), hGetRight (k + 1) (by omega) (by omega)]
        dsimp only
        have hr_step : N₂ - 1 - (k + 1 - N₁) + 1 = N₂ - 1 - (k - N₁) := by omega
        rw [hr_step]
  · obtain ⟨hSub1, hCovSeg1, _⟩ := hSubdivCover q_u m₁ c_τ N₁ hN₁
    obtain ⟨hSub2, hCovSeg2, _⟩ := hSubdivCover q_u m₂ c_τ N₂ hN₂
    ext p
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hp1 | hp2)
      · obtain ⟨k, hk, hpk⟩ := hCovSeg1 p hp1
        refine ⟨(zhWallFanPt2D m₁ c_τ N₁ k, zhWallFanPt2D m₁ c_τ N₁ (k + 1)), ?_, hpk⟩
        dsimp [secSegs]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
      · obtain ⟨k, hk, hpk⟩ := hCovSeg2 p hp2
        rw [segment_symm] at hpk
        refine ⟨(zhWallFanPt2D m₂ c_τ N₂ (k + 1), zhWallFanPt2D m₂ c_τ N₂ k), ?_, hpk⟩
        dsimp [secSegs]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨k, List.mem_reverse.mpr (List.mem_range.mpr hk), rfl⟩)
    · rintro ⟨seg, hseg, hp⟩
      dsimp [secSegs] at hseg
      rw [List.mem_append] at hseg
      rcases hseg with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨k, hk, rfl⟩ := h1
        exact Or.inl ((hSub1 k (List.mem_range.mp hk)).1 hp)
      · rw [List.mem_map] at h2
        obtain ⟨k, hk, rfl⟩ := h2
        rw [List.mem_reverse, List.mem_range] at hk
        rw [segment_symm] at hp
        exact Or.inr ((hSub2 k hk).1 hp)
  · obtain ⟨hSub1, _, hCovHull1⟩ := hSubdivCover q_u m₁ c_τ N₁ hN₁
    obtain ⟨hSub2, _, hCovHull2⟩ := hSubdivCover q_u m₂ c_τ N₂ hN₂
    have hSwapHull : ∀ A B : ℝ × ℝ, triHull2D (q_u, A, B) = triHull2D (q_u, B, A) := by
      intro A B
      dsimp [triHull2D]
      congr 1
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    ext p
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hp1 | hp2)
      · obtain ⟨k, hk, hpk⟩ := hCovHull1 p hp1
        refine ⟨(zhWallFanPt2D m₁ c_τ N₁ k, zhWallFanPt2D m₁ c_τ N₁ (k + 1)), ?_, hpk⟩
        dsimp [secSegs]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
      · obtain ⟨k, hk, hpk⟩ := hCovHull2 p hp2
        rw [hSwapHull] at hpk
        refine ⟨(zhWallFanPt2D m₂ c_τ N₂ (k + 1), zhWallFanPt2D m₂ c_τ N₂ k), ?_, hpk⟩
        dsimp [secSegs]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨k, List.mem_reverse.mpr (List.mem_range.mpr hk), rfl⟩)
    · rintro ⟨seg, hseg, hp⟩
      dsimp [secSegs] at hseg
      rw [List.mem_append] at hseg
      rcases hseg with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨k, hk, rfl⟩ := h1
        exact Or.inl ((hSub1 k (List.mem_range.mp hk)).2 hp)
      · rw [List.mem_map] at h2
        obtain ⟨k, hk, rfl⟩ := h2
        rw [List.mem_reverse, List.mem_range] at hk
        rw [hSwapHull] at hp
        exact Or.inr ((hSub2 k hk).2 hp)
  · obtain ⟨hSub1, _, _⟩ := hSubdivCover q_u m₁ c_τ N₁ hN₁
    obtain ⟨hSub2, _, _⟩ := hSubdivCover q_u m₂ c_τ N₂ hN₂
    intro k
    refine ⟨?_, ?_⟩
    · intro hk
      refine ⟨?_, ?_⟩
      · rw [hGetLeft k.val hk]
        exact (hSub1 k.val hk).1
      · intro hm1
        obtain ⟨α, ⟨hα0, _⟩, hm1_eq, _⟩ := hSegParamLeft k.val hk m₁ hm1
        have hm1_0 : m₁ = (1 - (0 : ℝ)) • m₁ + (0 : ℝ) • c_τ := by simp
        have hθ0 := hLineInj hm1_ne_c (hm1_0.symm.trans hm1_eq)
        have hkα0 : (k.val : ℝ) + α = 0 := by
          have := (div_eq_iff hN₁_ne).mp hθ0.symm
          linarith
        have hk0_r : (k.val : ℝ) = 0 := by
          have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
          linarith
        exact_mod_cast hk0_r
    · intro hk
      have hk2 : k.val < N₁ + N₂ := by omega
      refine ⟨?_, ?_⟩
      · rw [hGetRight k.val hk hk2, segment_symm]
        exact (hSub2 (N₂ - 1 - (k.val - N₁)) (by omega)).1
      · intro hm2
        obtain ⟨α, ⟨_, hα1⟩, hm2_eq, _⟩ := hSegParamRight k.val hk hk2 m₂ hm2
        have hm2_0 : m₂ = (1 - (0 : ℝ)) • m₂ + (0 : ℝ) • c_τ := by simp
        have hθ0 := hLineInj hm2_ne_c (hm2_0.symm.trans hm2_eq)
        let r := N₂ - 1 - (k.val - N₁)
        have hrα0 : (r : ℝ) + 1 - α = 0 := by
          have := (div_eq_iff hN₂_ne).mp hθ0.symm
          linarith
        have hr0_r : (r : ℝ) = 0 := by
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          linarith
        have hr0 : r = 0 := by exact_mod_cast hr0_r
        dsimp [r] at hr0
        omega
  · intro k hk p ⟨hp1, hp2⟩
    by_cases hk1 : k + 1 < N₁
    · obtain ⟨α₁, ⟨hα₁0, hα₁1⟩, heq1, hform1⟩ := hSegParamLeft k (by omega) p hp1
      obtain ⟨α₂, ⟨hα₂0, hα₂1⟩, heq2, _⟩ := hSegParamLeft (k + 1) hk1 p hp2
      have hθ := hLineInj hm1_ne_c (heq1.symm.trans heq2)
      have hlin : (k : ℝ) + α₁ = ((k + 1 : ℕ) : ℝ) + α₂ := by
        field_simp [hN₁_ne] at hθ
        linarith
      push_cast at hlin
      have hα₁_1 : α₁ = 1 := by linarith
      rw [Set.mem_singleton_iff, hGetLeft k (by omega), hform1, hα₁_1]
      simp
    · by_cases hkEq : k + 1 = N₁
      · obtain ⟨α₁, _, heq1, _⟩ := hSegParamLeft k (by omega) p hp1
        obtain ⟨α₂, _, heq2, _⟩ := hSegParamRight (k + 1) (by omega) (by omega) p hp2
        have hp_in1 : p ∈ segment ℝ m₁ c_τ := by
          rw [hGetLeft k (by omega)] at hp1
          exact ((hSubdivCover q_u m₁ c_τ N₁ hN₁).1 k (by omega)).1 hp1
        have hp_in2 : p ∈ segment ℝ m₂ c_τ := by
          rw [hGetRight (k + 1) (by omega) (by omega), segment_symm] at hp2
          exact ((hSubdivCover q_u m₂ c_τ N₂ hN₂).1 (N₂ - 1 - (k + 1 - N₁)) (by omega)).1 hp2
        have hpc : p = c_τ := Set.mem_singleton_iff.mp (hCrossSegInter ⟨hp_in1, hp_in2⟩)
        rw [Set.mem_singleton_iff, hpc, hGetLeft k (by omega)]
        dsimp [zhWallFanPt2D]
        rw [hkEq, div_self hN₁_ne]
        simp
      · obtain ⟨α₁, ⟨hα₁0, hα₁1⟩, heq1, hform1⟩ :=
          hSegParamRight k (by omega) (by omega) p hp1
        obtain ⟨α₂, ⟨hα₂0, hα₂1⟩, heq2, _⟩ :=
          hSegParamRight (k + 1) (by omega) (by omega) p hp2
        have hθ := hLineInj hm2_ne_c (heq1.symm.trans heq2)
        let r₁ := N₂ - 1 - (k - N₁)
        let r₂ := N₂ - 1 - (k + 1 - N₁)
        have hr_step : r₁ = r₂ + 1 := by dsimp [r₁, r₂]; omega
        have hlin : (r₁ : ℝ) + 1 - α₁ = (r₂ : ℝ) + 1 - α₂ := by
          field_simp [hN₂_ne] at hθ
          linarith
        have hrcast : (r₁ : ℝ) = (r₂ : ℝ) + 1 := by exact_mod_cast hr_step
        have hα₁_1 : α₁ = 1 := by linarith
        rw [Set.mem_singleton_iff, hGetRight k (by omega) (by omega), hform1, hα₁_1]
        simp
  · intro a b hab
    rw [Set.disjoint_left]
    intro p hpa hpb
    by_cases hbN1 : b.val < N₁
    · obtain ⟨α₁, ⟨_, hα₁1⟩, heq1, _⟩ := hSegParamLeft a.val (by omega) p hpa
      obtain ⟨α₂, ⟨hα₂0, _⟩, heq2, _⟩ := hSegParamLeft b.val hbN1 p hpb
      have hθ := hLineInj hm1_ne_c (heq1.symm.trans heq2)
      have hlin : (a.val : ℝ) + α₁ = (b.val : ℝ) + α₂ := by
        field_simp [hN₁_ne] at hθ
        linarith
      have hab_r : (a.val : ℝ) + 2 ≤ (b.val : ℝ) := by exact_mod_cast hab
      linarith
    · by_cases haN1 : a.val < N₁
      · have hp_in1 : p ∈ segment ℝ m₁ c_τ := by
          rw [hGetLeft a.val haN1] at hpa
          exact ((hSubdivCover q_u m₁ c_τ N₁ hN₁).1 a.val haN1).1 hpa
        have hp_in2 : p ∈ segment ℝ m₂ c_τ := by
          rw [hGetRight b.val (by omega) (by omega), segment_symm] at hpb
          exact ((hSubdivCover q_u m₂ c_τ N₂ hN₂).1 (N₂ - 1 - (b.val - N₁)) (by omega)).1 hpb
        have hpc : p = c_τ := Set.mem_singleton_iff.mp (hCrossSegInter ⟨hp_in1, hp_in2⟩)
        subst hpc
        obtain ⟨α₁, ⟨_, hα₁1⟩, heq1, _⟩ := hSegParamLeft a.val haN1 c_τ hpa
        obtain ⟨α₂, ⟨hα₂0, _⟩, heq2, _⟩ := hSegParamRight b.val (by omega) (by omega) c_τ hpb
        have hc1 : c_τ = (1 - (1 : ℝ)) • m₁ + (1 : ℝ) • c_τ := by simp
        have hc2 : c_τ = (1 - (1 : ℝ)) • m₂ + (1 : ℝ) • c_τ := by simp
        have hθ1 := hLineInj hm1_ne_c (hc1.symm.trans heq1)
        have hθ2 := hLineInj hm2_ne_c (hc2.symm.trans heq2)
        have ha_end : (a.val : ℝ) + α₁ = (N₁ : ℝ) := by
          have := (div_eq_iff hN₁_ne).mp hθ1.symm; linarith
        let rb := N₂ - 1 - (b.val - N₁)
        have hb_start : (rb : ℝ) + 1 - α₂ = (N₂ : ℝ) := by
          have := (div_eq_iff hN₂_ne).mp hθ2.symm; linarith
        have ha_ge : (N₁ : ℝ) - 1 ≤ (a.val : ℝ) := by linarith
        have ha_eq : a.val = N₁ - 1 := by
          have : N₁ - 1 ≤ a.val := by
            have hcast : ((N₁ - 1 : ℕ) : ℝ) ≤ (a.val : ℝ) := by
              rw [Nat.cast_sub hN₁, Nat.cast_one]; exact ha_ge
            exact_mod_cast hcast
          omega
        have hrb_ge : (N₂ : ℝ) - 1 ≤ (rb : ℝ) := by linarith
        have hrb_eq : rb = N₂ - 1 := by
          have hlt : rb < N₂ := by dsimp [rb]; omega
          have hle : N₂ - 1 ≤ rb := by
            have hcast : ((N₂ - 1 : ℕ) : ℝ) ≤ (rb : ℝ) := by
              rw [Nat.cast_sub hN₂, Nat.cast_one]; exact hrb_ge
            exact_mod_cast hcast
          omega
        have hb_eq : b.val = N₁ := by dsimp [rb] at hrb_eq; omega
        omega
      · obtain ⟨α₁, ⟨hα₁0, _⟩, heq1, _⟩ :=
          hSegParamRight a.val (by omega) (by omega) p hpa
        obtain ⟨α₂, ⟨_, hα₂1⟩, heq2, _⟩ :=
          hSegParamRight b.val (by omega) (by omega) p hpb
        have hθ := hLineInj hm2_ne_c (heq1.symm.trans heq2)
        let ra := N₂ - 1 - (a.val - N₁)
        let rb := N₂ - 1 - (b.val - N₁)
        have hr_gap : rb + 2 ≤ ra := by dsimp [ra, rb]; omega
        have hr_gap_r : (rb : ℝ) + 2 ≤ (ra : ℝ) := by exact_mod_cast hr_gap
        have hlin : (ra : ℝ) + 1 - α₁ = (rb : ℝ) + 1 - α₂ := by
          field_simp [hN₂_ne] at hθ
          linarith
        linarith
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hD_ne : det2D (q_w1 - q_u) (q_w2 - q_u) ≠ 0 := ne_of_gt hD
    by_cases hi : i.val < N₁ <;> by_cases hj : j.val < N₁
    · obtain ⟨μ₀_i, μ₁_i, μ₂_i, _, hμ₁_i, hμ₂_i, hsum_i, hpi_eq, hlo_i, hhi_i⟩ :=
        (hIntDecomp i p hpi).1 hi
      obtain ⟨μ₀_j, μ₁_j, μ₂_j, _, _, _, hsum_j, hpj_eq, hlo_j, hhi_j⟩ :=
        (hIntDecomp j p hpj).1 hj
      have hDet1_ne : det2D (m₁ - q_u) (c_τ - q_u) ≠ 0 := by linarith [hDetM1C]
      have hDiff_i : (μ₀_i • q_u + μ₁_i • m₁ + μ₂_i • c_τ) - q_u =
          μ₁_i • (m₁ - q_u) + μ₂_i • (c_τ - q_u) := by
        have h0 : μ₀_i = 1 - μ₁_i - μ₂_i := by linarith
        rw [h0]; ext <;> dsimp <;> ring
      have hDiff_j : (μ₀_j • q_u + μ₁_j • m₁ + μ₂_j • c_τ) - q_u =
          μ₁_j • (m₁ - q_u) + μ₂_j • (c_τ - q_u) := by
        have h0 : μ₀_j = 1 - μ₁_j - μ₂_j := by linarith
        rw [h0]; ext <;> dsimp <;> ring
      have hμ₂_eq : μ₂_i = μ₂_j := by
        have h1 : det2D (m₁ - q_u) (p - q_u) = μ₂_i * det2D (m₁ - q_u) (c_τ - q_u) := by
          rw [hpi_eq, hDiff_i]; dsimp [det2D]; ring
        have h2 : det2D (m₁ - q_u) (p - q_u) = μ₂_j * det2D (m₁ - q_u) (c_τ - q_u) := by
          rw [hpj_eq, hDiff_j]; dsimp [det2D]; ring
        exact mul_right_cancel₀ hDet1_ne (h1.symm.trans h2)
      have hμ₁_eq : μ₁_i = μ₁_j := by
        have h1 : det2D (p - q_u) (c_τ - q_u) = μ₁_i * det2D (m₁ - q_u) (c_τ - q_u) := by
          rw [hpi_eq, hDiff_i]; dsimp [det2D]; ring
        have h2 : det2D (p - q_u) (c_τ - q_u) = μ₁_j * det2D (m₁ - q_u) (c_τ - q_u) := by
          rw [hpj_eq, hDiff_j]; dsimp [det2D]; ring
        exact mul_right_cancel₀ hDet1_ne (h1.symm.trans h2)
      rw [← hμ₁_eq, ← hμ₂_eq] at hlo_j hhi_j
      have hpos_sum : 0 ≤ μ₁_i + μ₂_i := by linarith
      rcases Nat.lt_or_gt_of_ne hij_val with hlt | hgt
      · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
        have hmul := mul_le_mul_of_nonneg_right hle hpos_sum
        linarith
      · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
        have hmul := mul_le_mul_of_nonneg_right hle hpos_sum
        linarith
    · obtain ⟨μ₀, μ₁, μ₂, _, hμ₁, _, hsum_μ, hpi_eq, _, _⟩ := (hIntDecomp i p hpi).1 hi
      obtain ⟨ν₀, ν₁, ν₂, _, hν₁, _, hsum_ν, hpj_eq, _, _⟩ :=
        (hIntDecomp j p hpj).2 (by omega)
      have hSub_i : p - q_u = (μ₁ / 2 + μ₂ / 3) • (q_w1 - q_u) + (μ₂ / 3) • (q_w2 - q_u) := by
        have h0 : μ₀ = 1 - μ₁ - μ₂ := by linarith
        rw [hpi_eq, h0]; dsimp [m₁, c_τ]; ext <;> dsimp <;> ring
      have hSub_j : p - q_u = (ν₂ / 3) • (q_w1 - q_u) + (ν₁ / 2 + ν₂ / 3) • (q_w2 - q_u) := by
        have h0 : ν₀ = 1 - ν₁ - ν₂ := by linarith
        rw [hpj_eq, h0]; dsimp [m₂, c_τ]; ext <;> dsimp <;> ring
      have hd1 : det2D (p - q_u) (q_w2 - q_u) = (μ₁ / 2 + μ₂ / 3) * det2D (q_w1 - q_u) (q_w2 - q_u) := by
        rw [hSub_i]; dsimp [det2D]; ring
      have hd1' : det2D (p - q_u) (q_w2 - q_u) = (ν₂ / 3) * det2D (q_w1 - q_u) (q_w2 - q_u) := by
        rw [hSub_j]; dsimp [det2D]; ring
      have hd2 : det2D (q_w1 - q_u) (p - q_u) = (μ₂ / 3) * det2D (q_w1 - q_u) (q_w2 - q_u) := by
        rw [hSub_i]; dsimp [det2D]; ring
      have hd2' : det2D (q_w1 - q_u) (p - q_u) = (ν₁ / 2 + ν₂ / 3) * det2D (q_w1 - q_u) (q_w2 - q_u) := by
        rw [hSub_j]; dsimp [det2D]; ring
      have heq1 : μ₁ / 2 + μ₂ / 3 = ν₂ / 3 := mul_right_cancel₀ hD_ne (hd1.symm.trans hd1')
      have heq2 : μ₂ / 3 = ν₁ / 2 + ν₂ / 3 := mul_right_cancel₀ hD_ne (hd2.symm.trans hd2')
      linarith
    · obtain ⟨ν₀, ν₁, ν₂, _, hν₁, _, hsum_ν, hpi_eq, _, _⟩ :=
        (hIntDecomp i p hpi).2 (by omega)
      obtain ⟨μ₀, μ₁, μ₂, _, hμ₁, _, hsum_μ, hpj_eq, _, _⟩ := (hIntDecomp j p hpj).1 hj
      have hSub_j : p - q_u = (μ₁ / 2 + μ₂ / 3) • (q_w1 - q_u) + (μ₂ / 3) • (q_w2 - q_u) := by
        have h0 : μ₀ = 1 - μ₁ - μ₂ := by linarith
        rw [hpj_eq, h0]; dsimp [m₁, c_τ]; ext <;> dsimp <;> ring
      have hSub_i : p - q_u = (ν₂ / 3) • (q_w1 - q_u) + (ν₁ / 2 + ν₂ / 3) • (q_w2 - q_u) := by
        have h0 : ν₀ = 1 - ν₁ - ν₂ := by linarith
        rw [hpi_eq, h0]; dsimp [m₂, c_τ]; ext <;> dsimp <;> ring
      have hd1 : det2D (p - q_u) (q_w2 - q_u) = (μ₁ / 2 + μ₂ / 3) * det2D (q_w1 - q_u) (q_w2 - q_u) := by
        rw [hSub_j]; dsimp [det2D]; ring
      have hd1' : det2D (p - q_u) (q_w2 - q_u) = (ν₂ / 3) * det2D (q_w1 - q_u) (q_w2 - q_u) := by
        rw [hSub_i]; dsimp [det2D]; ring
      have hd2 : det2D (q_w1 - q_u) (p - q_u) = (μ₂ / 3) * det2D (q_w1 - q_u) (q_w2 - q_u) := by
        rw [hSub_j]; dsimp [det2D]; ring
      have hd2' : det2D (q_w1 - q_u) (p - q_u) = (ν₁ / 2 + ν₂ / 3) * det2D (q_w1 - q_u) (q_w2 - q_u) := by
        rw [hSub_i]; dsimp [det2D]; ring
      have heq1 : μ₁ / 2 + μ₂ / 3 = ν₂ / 3 := mul_right_cancel₀ hD_ne (hd1.symm.trans hd1')
      have heq2 : μ₂ / 3 = ν₁ / 2 + ν₂ / 3 := mul_right_cancel₀ hD_ne (hd2.symm.trans hd2')
      linarith
    · obtain ⟨ν₀_i, ν₁_i, ν₂_i, _, hν₁_i, hν₂_i, hsum_i, hpi_eq, hlo_i, hhi_i⟩ :=
        (hIntDecomp i p hpi).2 (by omega)
      obtain ⟨ν₀_j, ν₁_j, ν₂_j, _, _, _, hsum_j, hpj_eq, hlo_j, hhi_j⟩ :=
        (hIntDecomp j p hpj).2 (by omega)
      have hDet2_ne : det2D (c_τ - q_u) (m₂ - q_u) ≠ 0 := by linarith [hDetM2C]
      have hDiff_i : (ν₀_i • q_u + ν₁_i • m₂ + ν₂_i • c_τ) - q_u =
          ν₁_i • (m₂ - q_u) + ν₂_i • (c_τ - q_u) := by
        have h0 : ν₀_i = 1 - ν₁_i - ν₂_i := by linarith
        rw [h0]; ext <;> dsimp <;> ring
      have hDiff_j : (ν₀_j • q_u + ν₁_j • m₂ + ν₂_j • c_τ) - q_u =
          ν₁_j • (m₂ - q_u) + ν₂_j • (c_τ - q_u) := by
        have h0 : ν₀_j = 1 - ν₁_j - ν₂_j := by linarith
        rw [h0]; ext <;> dsimp <;> ring
      have hν₂_eq : ν₂_i = ν₂_j := by
        have h1 : det2D (p - q_u) (m₂ - q_u) = ν₂_i * det2D (c_τ - q_u) (m₂ - q_u) := by
          rw [hpi_eq, hDiff_i]; dsimp [det2D]; ring
        have h2 : det2D (p - q_u) (m₂ - q_u) = ν₂_j * det2D (c_τ - q_u) (m₂ - q_u) := by
          rw [hpj_eq, hDiff_j]; dsimp [det2D]; ring
        exact mul_right_cancel₀ hDet2_ne (h1.symm.trans h2)
      have hν₁_eq : ν₁_i = ν₁_j := by
        have h1 : det2D (c_τ - q_u) (p - q_u) = ν₁_i * det2D (c_τ - q_u) (m₂ - q_u) := by
          rw [hpi_eq, hDiff_i]; dsimp [det2D]; ring
        have h2 : det2D (c_τ - q_u) (p - q_u) = ν₁_j * det2D (c_τ - q_u) (m₂ - q_u) := by
          rw [hpj_eq, hDiff_j]; dsimp [det2D]; ring
        exact mul_right_cancel₀ hDet2_ne (h1.symm.trans h2)
      rw [← hν₁_eq, ← hν₂_eq] at hlo_j hhi_j
      have hpos_sum : 0 ≤ ν₁_i + ν₂_i := by linarith
      let ri := N₂ - 1 - (i.val - N₁)
      let rj := N₂ - 1 - (j.val - N₁)
      have hri_ne : ri ≠ rj := by dsimp [ri, rj]; omega
      rcases Nat.lt_or_gt_of_ne hri_ne with hlt | hgt
      · have hle : (ri : ℝ) + 1 ≤ (rj : ℝ) := by exact_mod_cast hlt
        have hmul := mul_le_mul_of_nonneg_right hle hpos_sum
        linarith
      · have hle : (rj : ℝ) + 1 ≤ (ri : ℝ) := by exact_mod_cast hgt
        have hmul := mul_le_mul_of_nonneg_right hle hpos_sum
        linarith
  · intro i p hp
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hs, heq, _, _⟩ := (hIntDecomp i p hp).1 hi
      exact ⟨μ₀, μ₁, μ₂, h0, h1, h2, hs, heq⟩
    · obtain ⟨ν₀, ν₁, ν₂, h0, h1, h2, hs, heq, _, _⟩ := (hIntDecomp i p hp).2 hi
      exact ⟨ν₀, ν₁, ν₂, h0, h1, h2, hs, heq⟩


theorem zh_sssp_star_segs_pos_oriented_simple_poly2d : ∀ (q_u : ℝ × ℝ) (segs : List ((ℝ × ℝ) × (ℝ × ℝ))),
      (∀ seg ∈ segs, 0 < det2D (seg.1 - q_u) (seg.2 - q_u)) →
      (∀ k : ℕ, ∀ hk : k + 1 < segs.length, (segs[k]'(Nat.lt_of_succ_lt hk)).2 = (segs[k + 1]'hk).1) →
      (∀ k : ℕ, ∀ hk : k + 1 < segs.length,
        segment ℝ (segs[k]'(Nat.lt_of_succ_lt hk)).1 (segs[k]'(Nat.lt_of_succ_lt hk)).2 ∩
          segment ℝ (segs[k + 1]'hk).1 (segs[k + 1]'hk).2 ⊆
            {(segs[k]'(Nat.lt_of_succ_lt hk)).2}) →
      (3 ≤ segs.length →
        (∀ hne : 0 < segs.length,
          (segs[segs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 = (segs[0]'hne).1 ∧
          segment ℝ (segs[segs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).1
              (segs[segs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 ∩
            segment ℝ (segs[0]'hne).1 (segs[0]'hne).2 ⊆ {(segs[0]'hne).1}) →
        (∀ a b : Fin segs.length, a.val + 1 < b.val → ¬ (a.val = 0 ∧ b.val + 1 = segs.length) →
          Disjoint
            (segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2)
            (segment ℝ (segs[b.val]'b.isLt).1 (segs[b.val]'b.isLt).2)) →
        IsPosOrientedSimplePoly2D (segs.map Prod.fst)) ∧
      (∀ hne : 0 < segs.length,
        let p_first := (segs[0]'hne).1
        let p_last := (segs[segs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2
        (∀ a b : Fin segs.length, a.val + 1 < b.val →
          Disjoint
            (segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2)
            (segment ℝ (segs[b.val]'b.isLt).1 (segs[b.val]'b.isLt).2)) →
        segment ℝ q_u p_first ∩ segment ℝ p_last q_u ⊆ {q_u} →
        (∀ a : Fin segs.length,
          (a.val = 0 →
            segment ℝ q_u p_first ∩ segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2 ⊆
              {p_first}) ∧
          (0 < a.val →
            Disjoint (segment ℝ q_u p_first)
              (segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2))) →
        (∀ a : Fin segs.length,
          (a.val + 1 = segs.length →
            segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2 ∩ segment ℝ p_last q_u ⊆
              {p_last}) ∧
          (a.val + 1 < segs.length →
            Disjoint (segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2)
              (segment ℝ p_last q_u))) →
        IsPosOrientedSimplePoly2D ([q_u] ++ segs.map Prod.fst ++ [p_last])) :=
by
  intro q_u segs hDet hChain hAdj
  have hGetEq : ∀ {α : Type} (L : List α) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro α L a b ha hb hab
    subst hab
    rfl
  
  have hSegNe : ∀ seg ∈ segs, seg.1 ≠ seg.2 ∧ seg.1 ≠ q_u ∧ seg.2 ≠ q_u := by
    intro seg hseg
    have hd := hDet seg hseg
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      rw [hEq] at hd
      unfold det2D at hd
      linarith
    · intro hEq
      rw [hEq] at hd
      simp [det2D] at hd
    · intro hEq
      rw [hEq] at hd
      simp [det2D] at hd
  have hDetCyc1 : ∀ x y z : ℝ × ℝ, det2D (y - x) (z - x) = det2D (z - y) (x - y) := by
    intro x y z
    unfold det2D
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have hDetCyc2 : ∀ x y z : ℝ × ℝ, det2D (y - x) (z - x) = det2D (x - z) (y - z) := by
    intro x y z
    rw [hDetCyc1 x y z, hDetCyc1 y z x]
  
  let inNegHalf2D : ℝ × ℝ → Prop := fun v => v.1 < 0 ∨ (v.1 = 0 ∧ v.2 < 0)
  have hLexIff : ∀ p q : ℝ × ℝ, LexLt2D p q ↔ inNegHalf2D (p - q) := by
    intro p q
    unfold LexLt2D
    dsimp only [inNegHalf2D]
    simp only [Prod.fst_sub, Prod.snd_sub]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩
  have hLexTrans : ∀ {x y z : ℝ × ℝ}, LexLt2D x y → LexLt2D y z → LexLt2D x z := by
    intro x y z hxy hyz
    rcases hxy with hx1 | ⟨hx1, hx2⟩ <;> rcases hyz with hy1 | ⟨hy1, hy2⟩
    · exact Or.inl (lt_trans hx1 hy1)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, lt_trans hx2 hy2⟩
  have hLexTrichot : ∀ {x y : ℝ × ℝ}, x ≠ y → LexLt2D x y ∨ LexLt2D y x := by
    intro x y hne
    rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy x.2 y.2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exfalso
        exact hne (Prod.ext h1 h2)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl h1)
  have hNegHalfFstLe : ∀ {v : ℝ × ℝ}, inNegHalf2D v → v.1 ≤ 0 := by
    intro v hv
    rcases hv with h1 | ⟨h1, _⟩
    · exact le_of_lt h1
    · exact le_of_eq h1
  have hNegHalfFstNeg : ∀ {u v : ℝ × ℝ},
      inNegHalf2D u → inNegHalf2D v → 0 < det2D u v → u.1 < 0 := by
    intro u v hu hv huv
    rcases hu with hu1 | ⟨hu1, hu2⟩
    · exact hu1
    · exfalso
      have hv1 : v.1 ≤ 0 := hNegHalfFstLe hv
      have hdet_eq : det2D u v = (-u.2) * v.1 := by
        unfold det2D
        rw [hu1]
        ring
      have hle : (-u.2) * v.1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hv1
      linarith
  have hNegHalfCCW : ∀ {u v w : ℝ × ℝ},
      inNegHalf2D u → inNegHalf2D v → inNegHalf2D w →
      0 < det2D u v → 0 < det2D v w → 0 < det2D u w := by
    intro u v w hu hv hw huv hvw
    have hu1 : u.1 < 0 := hNegHalfFstNeg hu hv huv
    have hv1 : v.1 < 0 := hNegHalfFstNeg hv hw hvw
    have hw1 : w.1 ≤ 0 := hNegHalfFstLe hw
    have hPlucker : (-v.1) * det2D u w = (-u.1) * det2D v w + (-w.1) * det2D u v := by
      unfold det2D
      ring
    have hTerm1 : 0 < (-u.1) * det2D v w := mul_pos (by linarith) hvw
    have hTerm2 : 0 ≤ (-w.1) * det2D u v := mul_nonneg (by linarith) (le_of_lt huv)
    have hProdPos : 0 < (-v.1) * det2D u w := by
      rw [hPlucker]
      exact add_pos_of_pos_of_nonneg hTerm1 hTerm2
    exact (mul_pos_iff_of_pos_left (by linarith : 0 < -v.1)).mp hProdPos
  have hChainCCW : ∀ (V : List (ℝ × ℝ)),
      (∀ v ∈ V, inNegHalf2D v) →
      (∀ r : ℕ, ∀ hr : r + 1 < V.length,
        0 < det2D (V[r]'(Nat.lt_of_succ_lt hr)) (V[r + 1]'hr)) →
      ∀ (m : ℕ) (hm : m < V.length), 1 ≤ m → ∀ (h0 : 0 < V.length),
        (0 : ℝ) < det2D (V[0]'h0) (V[m]'hm) := by
    intro V hMem hStep m
    induction m with
    | zero =>
      intro _ h1
      omega
    | succ m ih =>
      intro hm _ h0
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact hStep 0 hm
      · have hm_lt : m < V.length := Nat.lt_of_succ_lt hm
        have hIH : (0 : ℝ) < det2D (V[0]'h0) (V[m]'hm_lt) := ih hm_lt hm_pos h0
        have hNext : (0 : ℝ) < det2D (V[m]'hm_lt) (V[m + 1]'hm) := hStep m hm
        exact hNegHalfCCW
          (hMem _ (List.getElem_mem h0))
          (hMem _ (List.getElem_mem hm_lt))
          (hMem _ (List.getElem_mem hm))
          hIH hNext
  
  have hExistsLexMax : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∃ i₀ : Fin Q.length, ∀ j : Fin Q.length, j ≠ i₀ →
        LexLt2D (Q[j.val]'j.isLt) (Q[i₀.val]'i₀.isLt) := by
    intro Q ⟨hLen3, hEdgeNe, _, hDisjQ⟩
    have hInjQ : ∀ i j : Fin Q.length, i ≠ j → Q[i.val]'i.isLt ≠ Q[j.val]'j.isLt := by
      intro i j hij hEq
      have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hi1 : (i.val + 1) % Q.length = j.val
      · have hNextEq :
            Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              Q[j.val]'j.isLt :=
          hGetEq Q _ _ hi1
        exact hEdgeNe i (hEq.trans hNextEq.symm)
      · by_cases hj1 : (j.val + 1) % Q.length = i.val
        · have hNextEq :
              Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
                Q[i.val]'i.isLt :=
            hGetEq Q _ _ hj1
          exact hEdgeNe j (hEq.symm.trans hNextEq.symm)
        · have hDisj := hDisjQ i j hval_ne hi1 hj1
          have hMem1 : Q[i.val]'i.isLt ∈
              segment ℝ (Q[i.val]'i.isLt)
                (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
            left_mem_segment ℝ _ _
          have hMem2 : Q[i.val]'i.isLt ∈
              segment ℝ (Q[j.val]'j.isLt)
                (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
            rw [hEq]
            exact left_mem_segment ℝ _ _
          exact Set.disjoint_left.mp hDisj hMem1 hMem2
    have hPref : ∀ k : ℕ, k < Q.length →
        ∃ i₀ : Fin Q.length, i₀.val ≤ k ∧
          ∀ j : Fin Q.length, j.val ≤ k → j ≠ i₀ →
            LexLt2D (Q[j.val]'j.isLt) (Q[i₀.val]'i₀.isLt) := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨⟨0, hk⟩, le_rfl, ?_⟩
        intro j hj hne
        exfalso
        exact hne (Fin.ext (by dsimp; omega))
      | succ k ih =>
        intro hk
        obtain ⟨i₁, hi₁_le, hi₁_max⟩ := ih (Nat.lt_of_succ_lt hk)
        let i_new : Fin Q.length := ⟨k + 1, hk⟩
        have hne_new : i₁ ≠ i_new := by
          intro hEq
          have hv := congrArg Fin.val hEq
          dsimp [i_new] at hv
          omega
        rcases hLexTrichot (hInjQ i₁ i_new hne_new) with hLt | hGt
        · refine ⟨i_new, le_rfl, ?_⟩
          intro j hj hj_ne
          have hj_le_k : j.val ≤ k := by
            have hval_ne : j.val ≠ k + 1 := fun h => hj_ne (Fin.ext h)
            omega
          by_cases hj_i1 : j = i₁
          · subst hj_i1
            exact hLt
          · exact hLexTrans (hi₁_max j hj_le_k hj_i1) hLt
        · refine ⟨i₁, by omega, ?_⟩
          intro j hj hj_ne
          by_cases hj_k1 : j.val = k + 1
          · have hj_eq : j = i_new := Fin.ext hj_k1
            subst hj_eq
            exact hGt
          · exact hi₁_max j (by omega) hj_ne
    obtain ⟨i₀, _, hi₀_max⟩ := hPref (Q.length - 1) (by omega)
    exact ⟨i₀, fun j hj_ne => hi₀_max j (by omega) hj_ne⟩
  have hModNeighbors : ∀ {M : ℕ}, 3 ≤ M → ∀ i₀ : Fin M,
      let ip := (i₀.val + M - 1) % M
      let inext := (i₀.val + 1) % M
      ip ≠ i₀.val ∧ (ip + 1) % M = i₀.val ∧ inext ≠ i₀.val := by
    intro M hM3 i₀
    dsimp only
    have hi_lt : i₀.val < M := i₀.isLt
    refine ⟨?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i₀.val with hz | hpos
      · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hdecomp : i₀.val + M - 1 = (i₀.val - 1) + M := by omega
        rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    · rw [Nat.mod_add_mod]
      have hsum : i₀.val + M - 1 + 1 = i₀.val + M := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    · by_cases h1 : i₀.val + 1 < M
      · rw [Nat.mod_eq_of_lt h1]
        omega
      · have heq : i₀.val + 1 = M := by omega
        rw [heq, Nat.mod_self]
        omega
  have hModStep2 : ∀ (idx M : ℕ), (idx + 2) % M = ((idx + 1) % M + 1) % M := by
    intro idx M
    rw [Nat.mod_add_mod, Nat.add_assoc]
  
  constructor
  · 
    intro hM3 hWrap hDisj
    set M := segs.length
    have hM_pos : 0 < M := by omega
    let Q : List (ℝ × ℝ) := segs.map Prod.fst
    have hQLen : Q.length = M := List.length_map Prod.fst
    have hQ3 : 3 ≤ Q.length := by rw [hQLen]; exact hM3
    have hQ_pos : 0 < Q.length := by omega
    have hEdgeCyc : ∀ (k : ℕ) (hk : k < M) (hkQ : k < Q.length)
        (hnextQ : (k + 1) % Q.length < Q.length),
        Q[k]'hkQ = (segs[k]'hk).1 ∧ Q[(k + 1) % Q.length]'hnextQ = (segs[k]'hk).2 := by
      intro k hk hkQ hnextQ
      refine ⟨List.getElem_map Prod.fst, ?_⟩
      by_cases hk1 : k + 1 < M
      · have hmod : (k + 1) % Q.length = k + 1 := by
          rw [hQLen]
          exact Nat.mod_eq_of_lt hk1
        have hk1Q : k + 1 < Q.length := by rw [hQLen]; exact hk1
        rw [hGetEq Q hnextQ hk1Q hmod]
        have hmap : Q[k + 1]'hk1Q = (segs[k + 1]'hk1).1 := List.getElem_map Prod.fst
        rw [hmap, (hChain k hk1).symm]
      · have hk_eq : k = M - 1 := by omega
        have hk1_eq : k + 1 = Q.length := by rw [hQLen]; omega
        have hmod : (k + 1) % Q.length = 0 := by rw [hk1_eq, Nat.mod_self]
        rw [hGetEq Q hnextQ hQ_pos hmod]
        have hmap0 : Q[0]'hQ_pos = (segs[0]'hM_pos).1 := List.getElem_map Prod.fst
        rw [hmap0, ← (hWrap hM_pos).1]
        exact congrArg Prod.snd (hGetEq segs _ hk hk_eq.symm)
    have hSimpQ : IsSimplePoly2D Q := by
      refine ⟨hQ3, ?_, ?_, ?_⟩
      · intro i
        have hiM : i.val < M := by rw [← hQLen]; exact i.isLt
        obtain ⟨he1, he2⟩ := hEdgeCyc i.val hiM i.isLt (Nat.mod_lt _ hQ_pos)
        rw [he1, he2]
        exact (hSegNe _ (List.getElem_mem hiM)).1
      · intro i
        have hiM : i.val < M := by rw [← hQLen]; exact i.isLt
        let kn := (i.val + 1) % Q.length
        have hknQ : kn < Q.length := Nat.mod_lt _ hQ_pos
        have hknM : kn < M := by rw [← hQLen]; exact hknQ
        have hkn2Q : (kn + 1) % Q.length < Q.length := Nat.mod_lt _ hQ_pos
        have h2eq : Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ hQ_pos) =
            Q[(kn + 1) % Q.length]'hkn2Q :=
          hGetEq Q _ _ (hModStep2 i.val Q.length)
        rw [h2eq]
        obtain ⟨ha1, ha2⟩ := hEdgeCyc i.val hiM i.isLt hknQ
        obtain ⟨hb1, hb2⟩ := hEdgeCyc kn hknM hknQ hkn2Q
        have hSeg1 : segment ℝ (Q[i.val]'i.isLt) (Q[kn]'hknQ) =
            segment ℝ (segs[i.val]'hiM).1 (segs[i.val]'hiM).2 := by
          rw [ha1, ha2]
        have hSeg2 : segment ℝ (Q[kn]'hknQ) (Q[(kn + 1) % Q.length]'hkn2Q) =
            segment ℝ (segs[kn]'hknM).1 (segs[kn]'hknM).2 := by
          rw [hb1, hb2]
        change segment ℝ (Q[i.val]'i.isLt) (Q[kn]'hknQ) ∩
            segment ℝ (Q[kn]'hknQ) (Q[(kn + 1) % Q.length]'hkn2Q) ⊆ {Q[kn]'hknQ}
        rw [hSeg1, hSeg2, ha2]
        by_cases hi1 : i.val + 1 < M
        · have hkn_eq : kn = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hseg_eq : segs[kn]'hknM = segs[i.val + 1]'hi1 := hGetEq segs hknM hi1 hkn_eq
          rw [hseg_eq]
          exact hAdj i.val hi1
        · have hi_last : i.val = M - 1 := by omega
          have hkn_zero : kn = 0 := by
            dsimp [kn]
            rw [show i.val + 1 = Q.length by omega, Nat.mod_self]
          have hseg_i : segs[i.val]'hiM = segs[M - 1]'(Nat.sub_lt hM_pos Nat.zero_lt_one) :=
            hGetEq segs hiM _ hi_last
          have hseg_kn : segs[kn]'hknM = segs[0]'hM_pos :=
            hGetEq segs hknM hM_pos hkn_zero
          rw [hseg_i, hseg_kn]
          exact (hWrap hM_pos).2.trans (by rw [(hWrap hM_pos).1])
      · have hDisjLt : ∀ u v : Fin Q.length,
            u.val < v.val →
            (u.val + 1) % Q.length ≠ v.val →
            (v.val + 1) % Q.length ≠ u.val →
            Disjoint
              (segment ℝ (Q[u.val]'u.isLt) (Q[(u.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)))
              (segment ℝ (Q[v.val]'v.isLt) (Q[(v.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos))) := by
          intro u v huv hu1 hv1
          have huM : u.val < M := by omega
          have hvM : v.val < M := by omega
          have hu1_eq : (u.val + 1) % Q.length = u.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hu1_lt : u.val + 1 < v.val := by omega
          have hNotWrap : ¬ (u.val = 0 ∧ v.val + 1 = M) := by
            rintro ⟨hu0, hvM_eq⟩
            have hvQ_eq : v.val + 1 = Q.length := by omega
            have hmod0 : (v.val + 1) % Q.length = 0 := by
              rw [hvQ_eq, Nat.mod_self]
            exact hv1 (hmod0.trans hu0.symm)
          obtain ⟨hua, hub⟩ := hEdgeCyc u.val huM u.isLt (Nat.mod_lt _ hQ_pos)
          obtain ⟨hva, hvb⟩ := hEdgeCyc v.val hvM v.isLt (Nat.mod_lt _ hQ_pos)
          rw [hua, hub, hva, hvb]
          exact hDisj ⟨u.val, huM⟩ ⟨v.val, hvM⟩ hu1_lt hNotWrap
        intro i j hij hi1 hj1
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hDisjLt i j hlt hi1 hj1
        · exact (hDisjLt j i hgt hj1 hi1).symm
    
    obtain ⟨i₀, hi₀_max⟩ := hExistsLexMax Q hSimpQ
    refine ⟨hSimpQ, i₀, hi₀_max, ?_⟩
    dsimp only
    let ip := (i₀.val + Q.length - 1) % Q.length
    let inext := (i₀.val + 1) % Q.length
    have hipQ : ip < Q.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)
    have hinextQ : inext < Q.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)
    obtain ⟨hip_ne, hip_succ, hinext_ne⟩ := hModNeighbors hQ3 i₀
    set a := Q[ip]'hipQ
    set b := Q[i₀.val]'i₀.isLt
    set c := Q[inext]'hinextQ
    have ha_neg : inNegHalf2D (a - b) :=
      (hLexIff a b).mp (hi₀_max ⟨ip, hipQ⟩ (fun h => hip_ne (congrArg Fin.val h)))
    have hc_neg : inNegHalf2D (c - b) :=
      (hLexIff c b).mp (hi₀_max ⟨inext, hinextQ⟩ (fun h => hinext_ne (congrArg Fin.val h)))
    have hipM : ip < M := by rw [← hQLen]; exact hipQ
    have hi₀M : i₀.val < M := by rw [← hQLen]; exact i₀.isLt
    obtain ⟨ha_seg1, hb_seg_prev⟩ := hEdgeCyc ip hipM hipQ (Nat.mod_lt _ hQ_pos)
    have hb_eq_ip1 : Q[(ip + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) = b :=
      hGetEq Q _ i₀.isLt hip_succ
    have hb_seg2 : b = (segs[ip]'hipM).2 := hb_eq_ip1.symm.trans hb_seg_prev
    obtain ⟨hb_seg_i0, hc_seg_i0⟩ := hEdgeCyc i₀.val hi₀M i₀.isLt hinextQ
    have hDet_ab : 0 < det2D (a - q_u) (b - q_u) := by
      change 0 < det2D (Q[ip]'hipQ - q_u) (b - q_u)
      rw [ha_seg1, hb_seg2]
      exact hDet _ (List.getElem_mem hipM)
    have hDet_bc : 0 < det2D (b - q_u) (c - q_u) := by
      change 0 < det2D (Q[i₀.val]'i₀.isLt - q_u) (Q[inext]'hinextQ - q_u)
      rw [hb_seg_i0, hc_seg_i0]
      exact hDet _ (List.getElem_mem hi₀M)
    have hqu_ne_b : q_u ≠ b := by
      intro hEq
      have hb_ne : b ≠ q_u := by
        change Q[i₀.val]'i₀.isLt ≠ q_u
        rw [hb_seg_i0]
        exact (hSegNe _ (List.getElem_mem hi₀M)).2.1
      exact hb_ne hEq.symm
    have hqu_neg : inNegHalf2D (q_u - b) := by
      rcases hLexTrichot hqu_ne_b with hLt | hBad
      · exact (hLexIff q_u b).mp hLt
      · exfalso
        have hAllNeg : ∀ j : Fin Q.length, inNegHalf2D (Q[j.val]'j.isLt - q_u) := by
          intro j
          rw [← hLexIff]
          by_cases hj : j = i₀
          · subst hj
            exact hBad
          · exact hLexTrans (hi₀_max j hj) hBad
        let V : List (ℝ × ℝ) :=
          (List.range (M + 1)).map (fun k : ℕ =>
            Q[k % Q.length]'(Nat.mod_lt _ hQ_pos) - q_u)
        have hVLen : V.length = M + 1 := by simp [V]
        have hVMem : ∀ v ∈ V, inNegHalf2D v := by
          intro v hv
          rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
          exact hAllNeg ⟨k % Q.length, Nat.mod_lt _ hQ_pos⟩
        have hVStep : ∀ r : ℕ, ∀ hr : r + 1 < V.length,
            0 < det2D (V[r]'(Nat.lt_of_succ_lt hr)) (V[r + 1]'hr) := by
          intro r hr
          have hrM : r < M := by rw [hVLen] at hr; omega
          have hrQ : r < Q.length := by rw [hQLen]; exact hrM
          have hVr : V[r]'(Nat.lt_of_succ_lt hr) = Q[r]'hrQ - q_u := by
            simp only [V, List.getElem_map, List.getElem_range]
            exact congrArg (· - q_u) (hGetEq Q _ hrQ (Nat.mod_eq_of_lt hrQ))
          have hVr1 : V[r + 1]'hr = Q[(r + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) - q_u := by
            simp only [V, List.getElem_map, List.getElem_range]
          obtain ⟨he1, he2⟩ := hEdgeCyc r hrM hrQ (Nat.mod_lt _ hQ_pos)
          rw [hVr, hVr1, he1, he2]
          exact hDet _ (List.getElem_mem hrM)
        have hV0_pos : 0 < V.length := by omega
        have hVM_lt : M < V.length := by omega
        have hPosSelf := hChainCCW V hVMem hVStep M hVM_lt (by omega) hV0_pos
        have hV0_eq : V[0]'hV0_pos = Q[0]'hQ_pos - q_u := by
          simp only [V, List.getElem_map, List.getElem_range]
          exact congrArg (· - q_u) (hGetEq Q _ hQ_pos (Nat.zero_mod _))
        have hVM_eq : V[M]'hVM_lt = Q[0]'hQ_pos - q_u := by
          simp only [V, List.getElem_map, List.getElem_range]
          have hmodM : M % Q.length = 0 := by rw [hQLen, Nat.mod_self]
          exact congrArg (· - q_u) (hGetEq Q _ hQ_pos hmodM)
        rw [hV0_eq, hVM_eq] at hPosSelf
        unfold det2D at hPosSelf
        linarith
    have hDet1 : 0 < det2D (c - b) (q_u - b) := by
      rw [← hDetCyc1 q_u b c]
      exact hDet_bc
    have hDet2 : 0 < det2D (q_u - b) (a - b) := by
      rw [← hDetCyc2 q_u a b]
      exact hDet_ab
    have hCorner := hNegHalfCCW hc_neg hqu_neg ha_neg hDet1 hDet2
    rwa [← hDetCyc1 a b c] at hCorner
  · 
    intro hne p_first p_last hDisj hRadInter hFirstSeg hLastSeg
    set S := segs.length
    let Q : List (ℝ × ℝ) := [q_u] ++ segs.map Prod.fst ++ [p_last]
    have hPreLen : ([q_u] ++ segs.map Prod.fst).length = 1 + S := by
      simp [S]
      omega
    have hQLen : Q.length = S + 2 := by
      simp [Q, S]
    have hQ3 : 3 ≤ Q.length := by omega
    have hQ_pos : 0 < Q.length := by omega
    have hQ0 : ∀ h0 : 0 < Q.length, Q[0]'h0 = q_u := by
      intro h0
      dsimp only [Q]
      rw [List.getElem_append_left (by rw [hPreLen]; omega),
          List.getElem_append_left (by simp)]
      rfl
    have hQMid : ∀ (s : ℕ) (hs : s < S) (hsQ : s + 1 < Q.length),
        Q[s + 1]'hsQ = (segs[s]'hs).1 := by
      intro s hs hsQ
      dsimp only [Q]
      rw [List.getElem_append_left (by rw [hPreLen]; omega),
          List.getElem_append_right (by simp)]
      simp only [List.length_singleton, Nat.add_sub_cancel, List.getElem_map]
    have hQLast : ∀ hL : S + 1 < Q.length, Q[S + 1]'hL = p_last := by
      intro hL
      dsimp only [Q]
      rw [List.getElem_append_right (by rw [hPreLen]; omega)]
      have hsub : S + 1 - ([q_u] ++ segs.map Prod.fst).length = 0 := by
        rw [hPreLen]
        omega
      simp only [hsub, List.getElem_cons_zero]
    have hEdge0 : ∀ (h0 : 0 < Q.length) (h1 : (0 + 1) % Q.length < Q.length),
        Q[0]'h0 = q_u ∧ Q[(0 + 1) % Q.length]'h1 = p_first := by
      intro h0 h1
      refine ⟨hQ0 h0, ?_⟩
      have hmod : (0 + 1) % Q.length = 0 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1Q : 0 + 1 < Q.length := by omega
      rw [hGetEq Q h1 h1Q hmod]
      exact hQMid 0 hne h1Q
    have hEdgeMid : ∀ (s : ℕ) (hs : s < S) (hs1 : s + 1 < Q.length)
        (hs2 : (s + 1 + 1) % Q.length < Q.length),
        Q[s + 1]'hs1 = (segs[s]'hs).1 ∧ Q[(s + 1 + 1) % Q.length]'hs2 = (segs[s]'hs).2 := by
      intro s hs hs1 hs2
      refine ⟨hQMid s hs hs1, ?_⟩
      have hs2Q : s + 1 + 1 < Q.length := by omega
      have hmod : (s + 1 + 1) % Q.length = s + 1 + 1 := Nat.mod_eq_of_lt hs2Q
      rw [hGetEq Q hs2 hs2Q hmod]
      by_cases hs_next : s + 1 < S
      · rw [hQMid (s + 1) hs_next hs2Q, (hChain s hs_next).symm]
      · have hs_eq : s = S - 1 := by omega
        have hidx_eq : s + 1 + 1 = S + 1 := by omega
        have hS1Q : S + 1 < Q.length := by omega
        rw [hGetEq Q hs2Q hS1Q hidx_eq, hQLast hS1Q]
        dsimp [p_last]
        exact congrArg Prod.snd (hGetEq segs _ hs hs_eq.symm)
    have hEdgeEnd : ∀ (hE : S + 1 < Q.length) (hE1 : (S + 1 + 1) % Q.length < Q.length),
        Q[S + 1]'hE = p_last ∧ Q[(S + 1 + 1) % Q.length]'hE1 = q_u := by
      intro hE hE1
      refine ⟨hQLast hE, ?_⟩
      have hmod : (S + 1 + 1) % Q.length = 0 := by
        rw [show S + 1 + 1 = Q.length by omega, Nat.mod_self]
      rw [hGetEq Q hE1 hQ_pos hmod]
      exact hQ0 hQ_pos
    have hSimpQ : IsSimplePoly2D Q := by
      refine ⟨hQ3, ?_, ?_, ?_⟩
      · intro i
        rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
        · have h0_eq : Q[i.val]'i.isLt = Q[0]'hQ_pos := hGetEq Q i.isLt hQ_pos hi0
          have h1_eq : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) =
              Q[(0 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
            hGetEq Q _ _ (by rw [hi0])
          obtain ⟨he1, he2⟩ := hEdge0 hQ_pos (Nat.mod_lt _ hQ_pos)
          rw [h0_eq, h1_eq, he1, he2]
          exact (hSegNe _ (List.getElem_mem hne)).2.1.symm
        · by_cases hi_le : i.val ≤ S
          · let s := i.val - 1
            have hs : s < S := by omega
            have hi_s1 : i.val = s + 1 := by omega
            have hs1Q : s + 1 < Q.length := by omega
            have h_eq1 : Q[i.val]'i.isLt = Q[s + 1]'hs1Q := hGetEq Q i.isLt hs1Q hi_s1
            have h_eq2 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) =
                Q[(s + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
              hGetEq Q _ _ (by rw [hi_s1])
            obtain ⟨he1, he2⟩ := hEdgeMid s hs hs1Q (Nat.mod_lt _ hQ_pos)
            rw [h_eq1, h_eq2, he1, he2]
            exact (hSegNe _ (List.getElem_mem hs)).1
          · have hi_end : i.val = S + 1 := by omega
            have hS1Q : S + 1 < Q.length := by omega
            have h_eq1 : Q[i.val]'i.isLt = Q[S + 1]'hS1Q := hGetEq Q i.isLt hS1Q hi_end
            have h_eq2 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) =
                Q[(S + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
              hGetEq Q _ _ (by rw [hi_end])
            obtain ⟨he1, he2⟩ := hEdgeEnd hS1Q (Nat.mod_lt _ hQ_pos)
            rw [h_eq1, h_eq2, he1, he2]
            exact (hSegNe _ (List.getElem_mem (Nat.sub_lt hne Nat.zero_lt_one))).2.2
      · intro i
        let kn := (i.val + 1) % Q.length
        have hknQ : kn < Q.length := Nat.mod_lt _ hQ_pos
        have hkn2Q : (kn + 1) % Q.length < Q.length := Nat.mod_lt _ hQ_pos
        have h2eq : Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ hQ_pos) =
            Q[(kn + 1) % Q.length]'hkn2Q :=
          hGetEq Q _ _ (hModStep2 i.val Q.length)
        rw [h2eq]
        rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
        · have hkn_eq : kn = 0 + 1 := by
            dsimp [kn]
            rw [hi0]
            exact Nat.mod_eq_of_lt (by omega)
          have h1Q : 0 + 1 < Q.length := by omega
          have h_i1 : Q[i.val]'i.isLt = Q[0]'hQ_pos := hGetEq Q i.isLt hQ_pos hi0
          have h_kn1 : Q[kn]'hknQ = Q[0 + 1]'h1Q := hGetEq Q hknQ h1Q hkn_eq
          have h_kn2 : Q[(kn + 1) % Q.length]'hkn2Q =
              Q[(0 + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
            hGetEq Q _ _ (by rw [hkn_eq])
          obtain ⟨hb1, hb2⟩ := hEdgeMid 0 hne h1Q (Nat.mod_lt _ hQ_pos)
          rw [h_i1, hQ0 hQ_pos, h_kn1, h_kn2, hb1, hb2]
          exact (hFirstSeg ⟨0, hne⟩).1 rfl
        · by_cases hi_ltS : i.val < S
          · let s := i.val - 1
            have hs1 : s + 1 < S := by omega
            have hs : s < S := Nat.lt_of_succ_lt hs1
            have hi_s1 : i.val = s + 1 := by omega
            have hkn_eq : kn = (s + 1) + 1 := by
              dsimp [kn]
              rw [hi_s1]
              exact Nat.mod_eq_of_lt (by omega)
            have hs1Q : s + 1 < Q.length := by omega
            have hs2Q : (s + 1) + 1 < Q.length := by omega
            have h_i : Q[i.val]'i.isLt = Q[s + 1]'hs1Q := hGetEq Q i.isLt hs1Q hi_s1
            have h_kn : Q[kn]'hknQ = Q[(s + 1) + 1]'hs2Q := hGetEq Q hknQ hs2Q hkn_eq
            have h_kn2 : Q[(kn + 1) % Q.length]'hkn2Q =
                Q[((s + 1) + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
              hGetEq Q _ _ (by rw [hkn_eq])
            obtain ⟨ha1, ha2⟩ := hEdgeMid s hs hs1Q (Nat.mod_lt _ hQ_pos)
            have ha2' : Q[(s + 1) + 1]'hs2Q = (segs[s]'hs).2 := by
              have hmod_s2 : (s + 1 + 1) % Q.length = (s + 1) + 1 := Nat.mod_eq_of_lt hs2Q
              exact (hGetEq Q hs2Q _ hmod_s2.symm).trans ha2
            obtain ⟨hb1, hb2⟩ := hEdgeMid (s + 1) hs1 hs2Q (Nat.mod_lt _ hQ_pos)
            have hSeg1 : segment ℝ (Q[i.val]'i.isLt) (Q[kn]'hknQ) =
                segment ℝ (segs[s]'hs).1 (segs[s]'hs).2 := by
              rw [h_i, ha1, h_kn, ha2']
            have hSeg2 : segment ℝ (Q[kn]'hknQ) (Q[(kn + 1) % Q.length]'hkn2Q) =
                segment ℝ (segs[s + 1]'hs1).1 (segs[s + 1]'hs1).2 := by
              rw [h_kn, hb1, h_kn2, hb2]
            have hRhs : Q[kn]'hknQ = (segs[s]'hs).2 := h_kn.trans ha2'
            change segment ℝ (Q[i.val]'i.isLt) (Q[kn]'hknQ) ∩
                segment ℝ (Q[kn]'hknQ) (Q[(kn + 1) % Q.length]'hkn2Q) ⊆ {Q[kn]'hknQ}
            rw [hSeg1, hSeg2, hRhs]
            exact hAdj s hs1
          · by_cases hi_eqS : i.val = S
            · let s := S - 1
              have hs : s < S := Nat.sub_lt hne Nat.zero_lt_one
              have hi_s1 : i.val = s + 1 := by omega
              have hkn_eq : kn = S + 1 := by
                dsimp [kn]
                rw [hi_eqS]
                exact Nat.mod_eq_of_lt (by omega)
              have hs1Q : s + 1 < Q.length := by omega
              have hS1Q : S + 1 < Q.length := by omega
              have h_i : Q[i.val]'i.isLt = Q[s + 1]'hs1Q := hGetEq Q i.isLt hs1Q hi_s1
              have h_kn : Q[kn]'hknQ = Q[S + 1]'hS1Q := hGetEq Q hknQ hS1Q hkn_eq
              have h_kn2 : Q[(kn + 1) % Q.length]'hkn2Q =
                  Q[(S + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
                hGetEq Q _ _ (by rw [hkn_eq])
              obtain ⟨ha1, _⟩ := hEdgeMid s hs hs1Q (Nat.mod_lt _ hQ_pos)
              obtain ⟨hb1, hb2⟩ := hEdgeEnd hS1Q (Nat.mod_lt _ hQ_pos)
              rw [h_i, ha1, h_kn, h_kn2, hb1, hb2]
              exact (hLastSeg ⟨s, hs⟩).1 (by dsimp [s]; omega)
            · have hi_end : i.val = S + 1 := by omega
              have hkn_eq : kn = 0 := by
                dsimp [kn]
                rw [hi_end, show S + 1 + 1 = Q.length by omega, Nat.mod_self]
              have hS1Q : S + 1 < Q.length := by omega
              have h_i : Q[i.val]'i.isLt = Q[S + 1]'hS1Q := hGetEq Q i.isLt hS1Q hi_end
              have h_kn : Q[kn]'hknQ = Q[0]'hQ_pos := hGetEq Q hknQ hQ_pos hkn_eq
              have h_kn2 : Q[(kn + 1) % Q.length]'hkn2Q =
                  Q[(0 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
                hGetEq Q _ _ (by rw [hkn_eq])
              obtain ⟨ha1, _⟩ := hEdgeEnd hS1Q (Nat.mod_lt _ hQ_pos)
              obtain ⟨hb1, hb2⟩ := hEdge0 hQ_pos (Nat.mod_lt _ hQ_pos)
              rw [h_i, ha1, h_kn, h_kn2, hb1, hb2, Set.inter_comm]
              exact hRadInter
      · have hDisjLt : ∀ u v : Fin Q.length,
            u.val < v.val →
            (u.val + 1) % Q.length ≠ v.val →
            (v.val + 1) % Q.length ≠ u.val →
            Disjoint
              (segment ℝ (Q[u.val]'u.isLt) (Q[(u.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)))
              (segment ℝ (Q[v.val]'v.isLt) (Q[(v.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos))) := by
          intro u v huv hu1 hv1
          have hu1_eq : (u.val + 1) % Q.length = u.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hu1_lt : u.val + 1 < v.val := by omega
          have hNotWrap : ¬ (u.val = 0 ∧ v.val = S + 1) := by
            rintro ⟨hu0, hv_end⟩
            apply hv1
            rw [hv_end, show S + 1 + 1 = Q.length by omega, Nat.mod_self, hu0]
          rcases Nat.eq_zero_or_pos u.val with hu0 | hu_pos
          · have hv_le : v.val ≤ S := by omega
            let b := v.val - 1
            have hb : b < S := by omega
            have hb_pos : 0 < b := by omega
            have hv_b1 : v.val = b + 1 := by omega
            have hb1Q : b + 1 < Q.length := by omega
            have hu_1 : Q[u.val]'u.isLt = Q[0]'hQ_pos := hGetEq Q u.isLt hQ_pos hu0
            have hu_2 : Q[(u.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) =
                Q[(0 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
              hGetEq Q _ _ (by rw [hu0])
            have hv_1 : Q[v.val]'v.isLt = Q[b + 1]'hb1Q := hGetEq Q v.isLt hb1Q hv_b1
            have hv_2 : Q[(v.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) =
                Q[(b + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
              hGetEq Q _ _ (by rw [hv_b1])
            obtain ⟨hea1, hea2⟩ := hEdge0 hQ_pos (Nat.mod_lt _ hQ_pos)
            obtain ⟨heb1, heb2⟩ := hEdgeMid b hb hb1Q (Nat.mod_lt _ hQ_pos)
            rw [hu_1, hu_2, hea1, hea2, hv_1, hv_2, heb1, heb2]
            exact (hFirstSeg ⟨b, hb⟩).2 hb_pos
          · by_cases hv_le : v.val ≤ S
            · let a := u.val - 1
              let b := v.val - 1
              have ha : a < S := by omega
              have hb : b < S := by omega
              have hab : a + 1 < b := by omega
              have hu_a1 : u.val = a + 1 := by omega
              have hv_b1 : v.val = b + 1 := by omega
              have ha1Q : a + 1 < Q.length := by omega
              have hb1Q : b + 1 < Q.length := by omega
              have hu_1 : Q[u.val]'u.isLt = Q[a + 1]'ha1Q := hGetEq Q u.isLt ha1Q hu_a1
              have hu_2 : Q[(u.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) =
                  Q[(a + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
                hGetEq Q _ _ (by rw [hu_a1])
              have hv_1 : Q[v.val]'v.isLt = Q[b + 1]'hb1Q := hGetEq Q v.isLt hb1Q hv_b1
              have hv_2 : Q[(v.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) =
                  Q[(b + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
                hGetEq Q _ _ (by rw [hv_b1])
              obtain ⟨hea1, hea2⟩ := hEdgeMid a ha ha1Q (Nat.mod_lt _ hQ_pos)
              obtain ⟨heb1, heb2⟩ := hEdgeMid b hb hb1Q (Nat.mod_lt _ hQ_pos)
              rw [hu_1, hu_2, hea1, hea2, hv_1, hv_2, heb1, heb2]
              exact hDisj ⟨a, ha⟩ ⟨b, hb⟩ hab
            · have hv_end : v.val = S + 1 := by omega
              let a := u.val - 1
              have ha_lt : a + 1 < S := by omega
              have ha : a < S := Nat.lt_of_succ_lt ha_lt
              have hu_a1 : u.val = a + 1 := by omega
              have ha1Q : a + 1 < Q.length := by omega
              have hS1Q : S + 1 < Q.length := by omega
              have hu_1 : Q[u.val]'u.isLt = Q[a + 1]'ha1Q := hGetEq Q u.isLt ha1Q hu_a1
              have hu_2 : Q[(u.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) =
                  Q[(a + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
                hGetEq Q _ _ (by rw [hu_a1])
              have hv_1 : Q[v.val]'v.isLt = Q[S + 1]'hS1Q := hGetEq Q v.isLt hS1Q hv_end
              have hv_2 : Q[(v.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) =
                  Q[(S + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
                hGetEq Q _ _ (by rw [hv_end])
              obtain ⟨hea1, hea2⟩ := hEdgeMid a ha ha1Q (Nat.mod_lt _ hQ_pos)
              obtain ⟨heb1, heb2⟩ := hEdgeEnd hS1Q (Nat.mod_lt _ hQ_pos)
              rw [hu_1, hu_2, hea1, hea2, hv_1, hv_2, heb1, heb2]
              exact (hLastSeg ⟨a, ha⟩).2 ha_lt
        intro i j hij hi1 hj1
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hDisjLt i j hlt hi1 hj1
        · exact (hDisjLt j i hgt hj1 hi1).symm
    
    obtain ⟨i₀, hi₀_max⟩ := hExistsLexMax Q hSimpQ
    refine ⟨hSimpQ, i₀, hi₀_max, ?_⟩
    dsimp only
    let ip := (i₀.val + Q.length - 1) % Q.length
    let inext := (i₀.val + 1) % Q.length
    have hipQ : ip < Q.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)
    have hinextQ : inext < Q.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)
    obtain ⟨hip_ne, hip_succ, hinext_ne⟩ := hModNeighbors hQ3 i₀
    set a := Q[ip]'hipQ
    set b := Q[i₀.val]'i₀.isLt
    set c := Q[inext]'hinextQ
    rcases Nat.eq_zero_or_pos i₀.val with hi0 | hi_pos
    · 
      have hip_eq : ip = S + 1 := by
        dsimp [ip]
        rw [hi0, hQLen, Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      have hinext_eq : inext = 0 + 1 := by
        dsimp [inext]
        rw [hi0]
        exact Nat.mod_eq_of_lt (by omega)
      have hS1Q : S + 1 < Q.length := by omega
      have h1Q : 0 + 1 < Q.length := by omega
      have ha_eq : a = p_last := (hGetEq Q hipQ hS1Q hip_eq).trans (hQLast hS1Q)
      have hb_eq : b = q_u := (hGetEq Q i₀.isLt hQ_pos hi0).trans (hQ0 hQ_pos)
      have hc_eq : c = p_first := (hGetEq Q hinextQ h1Q hinext_eq).trans (hQMid 0 hne h1Q)
      let V : List (ℝ × ℝ) :=
        (List.range (S + 1)).map (fun k : ℕ =>
          Q[(k + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) - q_u)
      have hVLen : V.length = S + 1 := by simp [V]
      have hVMem : ∀ v ∈ V, inNegHalf2D v := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨k, hk_mem, rfl⟩
        have hk_lt : k < S + 1 := List.mem_range.mp hk_mem
        have hk_mod : (k + 1) % Q.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hkne : (⟨(k + 1) % Q.length, Nat.mod_lt _ hQ_pos⟩ : Fin Q.length) ≠ i₀ := by
          intro hEq
          have hval := congrArg Fin.val hEq
          dsimp at hval
          omega
        rw [← hb_eq, ← hLexIff]
        exact hi₀_max ⟨(k + 1) % Q.length, Nat.mod_lt _ hQ_pos⟩ hkne
      have hVStep : ∀ r : ℕ, ∀ hr : r + 1 < V.length,
          0 < det2D (V[r]'(Nat.lt_of_succ_lt hr)) (V[r + 1]'hr) := by
        intro r hr
        have hrS : r < S := by rw [hVLen] at hr; omega
        have hr1Q : r + 1 < Q.length := by omega
        have hVr : V[r]'(Nat.lt_of_succ_lt hr) = Q[r + 1]'hr1Q - q_u := by
          simp only [V, List.getElem_map, List.getElem_range]
          exact congrArg (· - q_u) (hGetEq Q _ hr1Q (Nat.mod_eq_of_lt hr1Q))
        have hVr1 : V[r + 1]'hr =
            Q[(r + 1 + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) - q_u := by
          simp only [V, List.getElem_map, List.getElem_range]
        obtain ⟨he1, he2⟩ := hEdgeMid r hrS hr1Q (Nat.mod_lt _ hQ_pos)
        rw [hVr, hVr1, he1, he2]
        exact hDet _ (List.getElem_mem hrS)
      have hV0_pos : 0 < V.length := by omega
      have hVS_lt : S < V.length := by omega
      have hChainPos := hChainCCW V hVMem hVStep S hVS_lt hne hV0_pos
      have hV0_eq : V[0]'hV0_pos = p_first - q_u := by
        simp only [V, List.getElem_map, List.getElem_range]
        exact congrArg (· - q_u) ((hGetEq Q _ h1Q (Nat.mod_eq_of_lt h1Q)).trans (hQMid 0 hne h1Q))
      have hVS_eq : V[S]'hVS_lt = p_last - q_u := by
        simp only [V, List.getElem_map, List.getElem_range]
        exact congrArg (· - q_u) ((hGetEq Q _ hS1Q (Nat.mod_eq_of_lt hS1Q)).trans (hQLast hS1Q))
      rw [hV0_eq, hVS_eq] at hChainPos
      rw [ha_eq, hb_eq, hc_eq, hDetCyc1 p_last q_u p_first]
      exact hChainPos
    · by_cases hi1 : i₀.val = 1
      · 
        have hip_eq : ip = 0 := by
          dsimp [ip]
          rw [hi1, show 1 + Q.length - 1 = Q.length by omega, Nat.mod_self]
        have hinext_eq : inext = (0 + 1 + 1) % Q.length := by
          dsimp [inext]
          rw [hi1]
        have h1Q : 0 + 1 < Q.length := by omega
        have ha_eq : a = q_u := (hGetEq Q hipQ hQ_pos hip_eq).trans (hQ0 hQ_pos)
        obtain ⟨hb_seg0, hc_seg0⟩ := hEdgeMid 0 hne h1Q (Nat.mod_lt _ hQ_pos)
        have hb_eq : b = (segs[0]'hne).1 :=
          (hGetEq Q i₀.isLt h1Q hi1).trans hb_seg0
        have hc_eq : c = (segs[0]'hne).2 :=
          (hGetEq Q hinextQ _ hinext_eq).trans hc_seg0
        rw [ha_eq, hb_eq, hc_eq]
        exact hDet _ (List.getElem_mem hne)
      · by_cases hi_leS : i₀.val ≤ S
        · 
          let s := i₀.val - 1
          have hs_pos : 1 ≤ s := by omega
          have hs : s < S := by omega
          have hi_s1 : i₀.val = s + 1 := by omega
          have hs_prev : s - 1 < S := by omega
          have ha_neg : inNegHalf2D (a - b) :=
            (hLexIff a b).mp (hi₀_max ⟨ip, hipQ⟩ (fun h => hip_ne (congrArg Fin.val h)))
          have hc_neg : inNegHalf2D (c - b) :=
            (hLexIff c b).mp (hi₀_max ⟨inext, hinextQ⟩ (fun h => hinext_ne (congrArg Fin.val h)))
          have h0_ne : (⟨0, hQ_pos⟩ : Fin Q.length) ≠ i₀ := by
            intro hEq
            have hval := congrArg Fin.val hEq
            dsimp at hval
            omega
          have hqu_neg : inNegHalf2D (q_u - b) := by
            rw [← hQ0 hQ_pos]
            exact (hLexIff (Q[0]'hQ_pos) b).mp (hi₀_max ⟨0, hQ_pos⟩ h0_ne)
          have hip_eq : ip = (s - 1) + 1 := by
            dsimp [ip]
            have hdecomp : i₀.val + Q.length - 1 = ((s - 1) + 1) + Q.length := by omega
            rw [hdecomp, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          have hsQ : (s - 1) + 1 < Q.length := by omega
          have hs1Q : s + 1 < Q.length := by omega
          obtain ⟨ha_prev, hb_prev⟩ := hEdgeMid (s - 1) hs_prev hsQ (Nat.mod_lt _ hQ_pos)
          have ha_eq : a = (segs[s - 1]'hs_prev).1 :=
            (hGetEq Q hipQ hsQ hip_eq).trans ha_prev
          have hb_eq_prev : b = (segs[s - 1]'hs_prev).2 := by
            have hmod_prev : ((s - 1) + 1 + 1) % Q.length = i₀.val := by
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            exact (hGetEq Q i₀.isLt _ hmod_prev.symm).trans hb_prev
          obtain ⟨hb_cur, hc_cur⟩ := hEdgeMid s hs hs1Q (Nat.mod_lt _ hQ_pos)
          have hb_eq_cur : b = (segs[s]'hs).1 :=
            (hGetEq Q i₀.isLt hs1Q hi_s1).trans hb_cur
          have hc_eq_cur : c = (segs[s]'hs).2 := by
            have hinext_s : inext = (s + 1 + 1) % Q.length := by
              dsimp [inext]
              rw [hi_s1]
            exact (hGetEq Q hinextQ _ hinext_s).trans hc_cur
          have hDet_ab : 0 < det2D (a - q_u) (b - q_u) := by
            rw [ha_eq, hb_eq_prev]
            exact hDet _ (List.getElem_mem hs_prev)
          have hDet_bc : 0 < det2D (b - q_u) (c - q_u) := by
            rw [hb_eq_cur, hc_eq_cur]
            exact hDet _ (List.getElem_mem hs)
          have hDet1 : 0 < det2D (c - b) (q_u - b) := by
            rw [← hDetCyc1 q_u b c]
            exact hDet_bc
          have hDet2 : 0 < det2D (q_u - b) (a - b) := by
            rw [← hDetCyc2 q_u a b]
            exact hDet_ab
          have hCorner := hNegHalfCCW hc_neg hqu_neg ha_neg hDet1 hDet2
          rwa [← hDetCyc1 a b c] at hCorner
        · 
          have hi_end : i₀.val = S + 1 := by omega
          let s := S - 1
          have hs : s < S := Nat.sub_lt hne Nat.zero_lt_one
          have hip_eq : ip = s + 1 := by
            dsimp [ip]
            have hdecomp : i₀.val + Q.length - 1 = (s + 1) + Q.length := by omega
            rw [hdecomp, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          have hinext_eq : inext = 0 := by
            dsimp [inext]
            rw [hi_end, show S + 1 + 1 = Q.length by omega, Nat.mod_self]
          have hs1Q : s + 1 < Q.length := by omega
          obtain ⟨ha_last, hb_last⟩ := hEdgeMid s hs hs1Q (Nat.mod_lt _ hQ_pos)
          have ha_eq : a = (segs[s]'hs).1 :=
            (hGetEq Q hipQ hs1Q hip_eq).trans ha_last
          have hb_eq : b = (segs[s]'hs).2 := by
            have hmod_end : (s + 1 + 1) % Q.length = i₀.val := by
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            exact (hGetEq Q i₀.isLt _ hmod_end.symm).trans hb_last
          have hc_eq : c = q_u := (hGetEq Q hinextQ hQ_pos hinext_eq).trans (hQ0 hQ_pos)
          rw [hc_eq, ← hDetCyc1 q_u a b, ha_eq, hb_eq]
          exact hDet _ (List.getElem_mem hs)


theorem zh_star_sector_subdiv_polygon_pos_oriented_simple : ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ZHCoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ∀ u ∈ DVerts,
        (∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
          let m_e := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
          let c_τ := dTriCentroid2D qPos τ
          det2D (m_e - qPos u) (c_τ - qPos u) ≠ 0 ∧
          (∀ p ∈ segment ℝ m_e c_τ,
            max (|p.1|) (|p.2|) = 1 ↔
              (p = m_e ∧
                ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f))) ∧
        (∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
         ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
          (v₁ ≠ v₂ ∨ dTriFinset τ₁ ≠ dTriFinset τ₂) →
          let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
          let c₁ := dTriCentroid2D qPos τ₁
          let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
          let c₂ := dTriCentroid2D qPos τ₂
          (∀ p : ℝ × ℝ,
            (∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
              p = μ₀ • qPos u + μ₁ • m₁ + μ₂ • c₁) →
            ¬ (∃ ν₀ ν₁ ν₂ : ℝ, 0 < ν₀ ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ ν₀ + ν₁ + ν₂ = 1 ∧
              p = ν₀ • qPos u + ν₁ • m₂ + ν₂ • c₂)) ∧
          (∀ p ∈ segment ℝ m₁ c₁ ∩ segment ℝ m₂ c₂,
            (dTriFinset τ₁ = dTriFinset τ₂ ∧ p = c₁) ∨ (v₁ = v₂ ∧ p = m₁))) ∧
        (∀ (nSub : Fin K₁.n → Finset (Fin K₁.n) → ℕ),
          (∀ v τ_s, 1 ≤ nSub v τ_s) →
          let zs := dStarVerts u
          let num_sec := if max (|(qPos u).1|) (|(qPos u).2|) < 1 then zs.length else zs.length - 1
          let segs2D : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
            (List.range num_sec).flatMap (fun r =>
              if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
                let w₁ := zs[r]'hr.1
                let w₂ := zs[(r + 1) % zs.length]'hr.2
                let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
                let m₁ := zhFinsetCentroid2D qPos {u, w₁}
                let m₂ := zhFinsetCentroid2D qPos {u, w₂}
                let c_τ := zhFinsetCentroid2D qPos τ_s
                let N₁ := nSub w₁ τ_s
                let N₂ := nSub w₂ τ_s
                ((List.range N₁).map (fun k =>
                  (zhWallFanPt2D m₁ c_τ N₁ k, zhWallFanPt2D m₁ c_τ N₁ (k + 1)))) ++
                ((List.range N₂).reverse.map (fun k =>
                  (zhWallFanPt2D m₂ c_τ N₂ (k + 1), zhWallFanPt2D m₂ c_τ N₂ k)))
              else [])
          segs2D ≠ [] ∧
          dualGammaInt2D qPos dTris u = (⋃ seg ∈ segs2D, segment ℝ seg.1 seg.2) ∧
          dualStar2D qPos dTris u = (⋃ seg ∈ segs2D, triHull2D (qPos u, seg.1, seg.2)) ∧
          (∀ seg ∈ segs2D, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - qPos u) (seg.2 - qPos u)) ∧
          (∀ i j : Fin segs2D.length, i ≠ j →
            Disjoint
              (interior (triHull2D (qPos u, (segs2D[i.val]'i.isLt).1, (segs2D[i.val]'i.isLt).2)))
              (interior (triHull2D (qPos u, (segs2D[j.val]'j.isLt).1, (segs2D[j.val]'j.isLt).2)))) ∧
          (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
            3 ≤ segs2D.length ∧ IsPosOrientedSimplePoly2D (segs2D.map Prod.fst)) ∧
          (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
            ∀ hne : 0 < segs2D.length,
              IsPosOrientedSimplePoly2D
                ([qPos u] ++ segs2D.map Prod.fst ++
                  [(segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2]))) :=
by
  have hS5 :
    ∀ (n : ℕ) (isBdry : Finset (Fin n) → Prop)
      (qPos : Fin n → ℝ × ℝ)
      (dTris : List (Fin n × Fin n × Fin n))
      (zs : List (Fin n))
      (u : Fin n),
      zs.Nodup →
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 → 3 ≤ zs.length) →
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 → 2 ≤ zs.length) →
      (∀ τ ∈ dTris, τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2) →
      (let num_sec := if max (|(qPos u).1|) (|(qPos u).2|) < 1 then zs.length else zs.length - 1
       max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 ∧
       (∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
         let m_e := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
         let c_τ := dTriCentroid2D qPos τ
         det2D (m_e - qPos u) (c_τ - qPos u) ≠ 0 ∧
         (∀ p ∈ segment ℝ m_e c_τ,
           max (|p.1|) (|p.2|) = 1 ↔
             (p = m_e ∧ ∃ f : Finset (Fin n), isBdry f ∧ ({u, v} : Finset (Fin n)) ⊆ f))) ∧
       (∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
        ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
         (v₁ ≠ v₂ ∨ dTriFinset τ₁ ≠ dTriFinset τ₂) →
         let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
         let c₁ := dTriCentroid2D qPos τ₁
         let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
         let c₂ := dTriCentroid2D qPos τ₂
         (∀ p : ℝ × ℝ,
           (∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
             p = μ₀ • qPos u + μ₁ • m₁ + μ₂ • c₁) →
           ¬ (∃ ν₀ ν₁ ν₂ : ℝ, 0 < ν₀ ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ ν₀ + ν₁ + ν₂ = 1 ∧
             p = ν₀ • qPos u + ν₁ • m₂ + ν₂ • c₂)) ∧
         (∀ p ∈ segment ℝ m₁ c₁ ∩ segment ℝ m₂ c₂,
           (dTriFinset τ₁ = dTriFinset τ₂ ∧ p = c₁) ∨ (v₁ = v₂ ∧ p = m₁))) ∧
       (∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
        ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
         let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
         let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
         let c₂ := dTriCentroid2D qPos τ₂
         (v₁ ≠ v₂ → segment ℝ (qPos u) m₁ ∩ segment ℝ (qPos u) m₂ ⊆ {qPos u}) ∧
         (∀ p ∈ segment ℝ (qPos u) m₁ ∩ segment ℝ m₂ c₂, v₁ = v₂ ∧ p = m₁)) ∧
       1 ≤ num_sec ∧
       (∀ r : ℕ, r < num_sec →
         ∃ hr : r < zs.length ∧ (r + 1) % zs.length < zs.length,
           let w₁ := zs[r]'hr.1
           let w₂ := zs[(r + 1) % zs.length]'hr.2
           u ≠ w₁ ∧ u ≠ w₂ ∧ w₁ ≠ w₂ ∧
           0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
           ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}) ∧
       (∀ r₁ r₂ : ℕ,
         ∀ hr₁ : r₁ < zs.length ∧ (r₁ + 1) % zs.length < zs.length,
         ∀ hr₂ : r₂ < zs.length ∧ (r₂ + 1) % zs.length < zs.length,
         r₁ < num_sec → r₂ < num_sec → r₁ ≠ r₂ →
         ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin n)) ≠
           {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2}) ∧
       (∀ τ ∈ dTris, u ∈ dTriFinset τ →
         ∃ r : ℕ, r < num_sec ∧
           ∃ hr : r < zs.length ∧ (r + 1) % zs.length < zs.length,
             dTriFinset τ = {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2})) →
      ∀ (nSub : Fin n → Finset (Fin n) → ℕ),
        (∀ v τ_s, 1 ≤ nSub v τ_s) →
        let num_sec := if max (|(qPos u).1|) (|(qPos u).2|) < 1 then zs.length else zs.length - 1
        let segs2D : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
          (List.range num_sec).flatMap (fun r =>
            if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
              let w₁ := zs[r]'hr.1
              let w₂ := zs[(r + 1) % zs.length]'hr.2
              let τ_s : Finset (Fin n) := {u, w₁, w₂}
              let m₁ := zhFinsetCentroid2D qPos {u, w₁}
              let m₂ := zhFinsetCentroid2D qPos {u, w₂}
              let c_τ := zhFinsetCentroid2D qPos τ_s
              let N₁ := nSub w₁ τ_s
              let N₂ := nSub w₂ τ_s
              ((List.range N₁).map (fun k =>
                (zhWallFanPt2D m₁ c_τ N₁ k, zhWallFanPt2D m₁ c_τ N₁ (k + 1)))) ++
              ((List.range N₂).reverse.map (fun k =>
                (zhWallFanPt2D m₂ c_τ N₂ (k + 1), zhWallFanPt2D m₂ c_τ N₂ k)))
            else [])
        segs2D ≠ [] ∧
        dualGammaInt2D qPos dTris u = (⋃ seg ∈ segs2D, segment ℝ seg.1 seg.2) ∧
        dualStar2D qPos dTris u = (⋃ seg ∈ segs2D, triHull2D (qPos u, seg.1, seg.2)) ∧
        (∀ seg ∈ segs2D, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - qPos u) (seg.2 - qPos u)) ∧
        (∀ i j : Fin segs2D.length, i ≠ j →
          Disjoint
            (interior (triHull2D (qPos u, (segs2D[i.val]'i.isLt).1, (segs2D[i.val]'i.isLt).2)))
            (interior (triHull2D (qPos u, (segs2D[j.val]'j.isLt).1, (segs2D[j.val]'j.isLt).2)))) ∧
        (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
          3 ≤ segs2D.length ∧ IsPosOrientedSimplePoly2D (segs2D.map Prod.fst)) ∧
        (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
          ∀ hne : 0 < segs2D.length,
            IsPosOrientedSimplePoly2D
              ([qPos u] ++ segs2D.map Prod.fst ++
                [(segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2])) := by
    intro n isBdry qPos dTris zs u hzs_nodup hzs_int_len hzs_bdry_len hTriDistinct hS1 nSub hnSub num_sec segs2D
    obtain ⟨hu_max_le, _, hCrossSec, hRadSpoke, h1_sec, hSecData, hSecTriNe, hSecExh⟩ := hS1
    have hCent2 : ∀ {a b : Fin n}, a ≠ b →
        zhFinsetCentroid2D qPos {a, b} = (1 / 2 : ℝ) • qPos a + (1 / 2 : ℝ) • qPos b := by
      intro a b hab
      unfold zhFinsetCentroid2D
      rw [Finset.card_pair hab, Finset.sum_pair hab]
      ext <;> dsimp <;> ring
    have hCent3 : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c →
        zhFinsetCentroid2D qPos {a, b, c} =
          (1 / 3 : ℝ) • qPos a + (1 / 3 : ℝ) • qPos b + (1 / 3 : ℝ) • qPos c := by
      intro a b c hab hac hbc
      have ha_not : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
      unfold zhFinsetCentroid2D
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc,
          Finset.sum_insert ha_not, Finset.sum_pair hbc]
      push_cast
      ext <;> dsimp <;> ring
    have hCentTri : ∀ {τ : Fin n × Fin n × Fin n}, τ ∈ dTris →
        ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c → dTriFinset τ = {a, b, c} →
        dTriCentroid2D qPos τ = zhFinsetCentroid2D qPos {a, b, c} := by
      intro τ hτ a b c hab hac hbc hdτ
      obtain ⟨h12, h13, h23⟩ := hTriDistinct τ hτ
      have hSum : qPos τ.1 + qPos τ.2.1 + qPos τ.2.2 = qPos a + qPos b + qPos c := by
        have hL : ∑ x ∈ dTriFinset τ, qPos x = qPos τ.1 + qPos τ.2.1 + qPos τ.2.2 := by
          dsimp [dTriFinset]
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
        have hR : ∑ x ∈ ({a, b, c} : Finset (Fin n)), qPos x = qPos a + qPos b + qPos c := by
          rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
        rw [← hL, hdτ, hR]
      rw [hCent3 hab hac hbc]
      dsimp [dTriCentroid2D]
      have h1 := congrArg Prod.fst hSum
      have h2 := congrArg Prod.snd hSum
      ext <;> dsimp at h1 h2 ⊢ <;> linarith
    let secBlk : ℕ → List ((ℝ × ℝ) × (ℝ × ℝ)) := fun r =>
      if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
        let w₁ := zs[r]'hr.1
        let w₂ := zs[(r + 1) % zs.length]'hr.2
        let τ_s : Finset (Fin n) := {u, w₁, w₂}
        let m₁ := zhFinsetCentroid2D qPos {u, w₁}
        let m₂ := zhFinsetCentroid2D qPos {u, w₂}
        let c_τ := zhFinsetCentroid2D qPos τ_s
        let N₁ := nSub w₁ τ_s
        let N₂ := nSub w₂ τ_s
        ((List.range N₁).map (fun k =>
          (zhWallFanPt2D m₁ c_τ N₁ k, zhWallFanPt2D m₁ c_τ N₁ (k + 1)))) ++
        ((List.range N₂).reverse.map (fun k =>
          (zhWallFanPt2D m₂ c_τ N₂ (k + 1), zhWallFanPt2D m₂ c_τ N₂ k)))
      else []
    let blocks : List (List ((ℝ × ℝ) × (ℝ × ℝ))) := (List.range num_sec).map secBlk
    have hFlatMapEq : ∀ {α β : Type} (l : List α) (f : α → List β),
        l.flatMap f = (l.map f).flatten := by
      intro α β l f
      induction l with
      | nil => rfl
      | cons x xs ih => simp [ih]
    have hSegsFlat : segs2D = blocks.flatten := hFlatMapEq (List.range num_sec) secBlk
    have hBlocksLen : blocks.length = num_sec := by simp [blocks]
    have hBlocksGet : ∀ (r : ℕ) (hr : r < blocks.length), blocks[r]'hr = secBlk r := by
      intro r hr; simp [blocks]
    let off : List (List ((ℝ × ℝ) × (ℝ × ℝ))) → ℕ → ℕ :=
      fun L r => ((L.take r).map List.length).sum
    have hOffZero : ∀ L, off L 0 = 0 := fun L => by simp [off]
    have hOffSucc : ∀ L r (hr : r < L.length),
        off L (r + 1) = off L r + (L[r]'hr).length := by
      intro L
      induction L with
      | nil => intro r hr; simp at hr
      | cons B Bs ih =>
        intro r hr
        rcases r with _ | r'
        · simp [off]
        · have ih' := ih r' (by simp at hr; omega)
          simp only [off, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ] at ih' ⊢
          omega
    have hOffMono : ∀ L r₁ r₂, r₁ ≤ r₂ → r₂ ≤ L.length → off L r₁ ≤ off L r₂ := by
      intro L r₁ r₂
      induction r₂ with
      | zero =>
        intro h1 _
        have hr0 : r₁ = 0 := by omega
        rw [hr0]
      | succ r₂ ih =>
        intro h1 h2
        by_cases heq : r₁ = r₂ + 1
        · subst heq; exact le_rfl
        · have hle := ih (by omega) (by omega)
          rw [hOffSucc L r₂ (by omega)]
          omega
    have hOffFull : ∀ L, off L L.length = L.flatten.length := by
      intro L; dsimp [off]; rw [List.take_length, List.length_flatten]
    have hFlatGet : ∀ L r k (hr : r < L.length) (hk : k < (L[r]'hr).length),
        have hidx : off L r + k < L.flatten.length := by
          have h1 := hOffSucc L r hr
          have h2 := hOffMono L (r + 1) L.length (by omega) le_rfl
          rw [hOffFull] at h2; omega
        L.flatten[off L r + k]'hidx = (L[r]'hr)[k]'hk := by
      intro L
      induction L with
      | nil => intro r _ hr; simp at hr
      | cons B Bs ih =>
        intro r k hr hk
        rcases r with _ | r'
        · simp only [off, List.take_zero, List.map_nil, List.sum_nil, zero_add,
            List.flatten_cons, List.getElem_cons_zero] at hk ⊢
          rw [List.getElem_append_left hk]
        · have hr' : r' < Bs.length := by simp at hr; omega
          have hk' : k < (Bs[r']'hr').length := by simpa using hk
          have hOffCons : off (B :: Bs) (r' + 1) + k = B.length + (off Bs r' + k) := by
            simp only [off, List.take_succ_cons, List.map_cons, List.sum_cons]; omega
          simp only [List.flatten_cons, List.getElem_cons_succ]
          have hge : B.length ≤ off (B :: Bs) (r' + 1) + k := by omega
          rw [List.getElem_append_right hge]
          have hsub : off (B :: Bs) (r' + 1) + k - B.length = off Bs r' + k := by omega
          simpa [hsub] using ih r' k hr' hk'
    have hFlatDecomp : ∀ L idx (hidx : idx < L.flatten.length),
        ∃ (r : ℕ) (hr : r < L.length) (k : ℕ) (hk : k < (L[r]'hr).length),
          idx = off L r + k := by
      intro L
      induction L with
      | nil => intro idx hidx; simp at hidx
      | cons B Bs ih =>
        intro idx hidx
        simp only [List.flatten_cons, List.length_append] at hidx
        by_cases hlt : idx < B.length
        · exact ⟨0, by simp, idx, by simpa using hlt, by simp [off]⟩
        · obtain ⟨r', hr', k, hk, heq⟩ := ih (idx - B.length) (by omega)
          refine ⟨r' + 1, by simp; omega, k, by simpa using hk, ?_⟩
          simp only [off, List.take_succ_cons, List.map_cons, List.sum_cons] at heq ⊢
          omega
    have hSecBlkS2 : ∀ (r : ℕ) (hr_s : r < num_sec),
        ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length)
          (τ : Fin n × Fin n × Fin n),
          let w₁ := zs[r]'hr.1
          let w₂ := zs[(r + 1) % zs.length]'hr.2
          let τ_s : Finset (Fin n) := {u, w₁, w₂}
          let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
          let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
          let c_τ := dTriCentroid2D qPos τ
          let N₁ := nSub w₁ τ_s
          let N₂ := nSub w₂ τ_s
          τ ∈ dTris ∧ dTriFinset τ = τ_s ∧
          u ≠ w₁ ∧ u ≠ w₂ ∧ w₁ ≠ w₂ ∧
          w₁ ∈ dTriFinset τ \ {u} ∧ w₂ ∈ dTriFinset τ \ {u} ∧
          (secBlk r).length = N₁ + N₂ ∧
          2 ≤ (secBlk r).length ∧
          (∀ h0 : 0 < (secBlk r).length, ((secBlk r)[0]'h0).1 = m₁) ∧
          (∀ hL : 0 < (secBlk r).length,
            ((secBlk r)[(secBlk r).length - 1]'(Nat.sub_lt hL Nat.zero_lt_one)).2 = m₂) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < (secBlk r).length,
            ((secBlk r)[k]'(Nat.lt_of_succ_lt hk)).2 = ((secBlk r)[k + 1]'hk).1) ∧
          segment ℝ m₁ c_τ ∪ segment ℝ m₂ c_τ = (⋃ seg ∈ secBlk r, segment ℝ seg.1 seg.2) ∧
          triHull2D (qPos u, m₁, c_τ) ∪ triHull2D (qPos u, m₂, c_τ) =
            (⋃ seg ∈ secBlk r, triHull2D (qPos u, seg.1, seg.2)) ∧
          (∀ seg ∈ secBlk r, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - qPos u) (seg.2 - qPos u)) ∧
          (∀ k : Fin (secBlk r).length,
            (k.val < N₁ →
              segment ℝ ((secBlk r)[k.val]'k.isLt).1 ((secBlk r)[k.val]'k.isLt).2 ⊆ segment ℝ m₁ c_τ ∧
              (m₁ ∈ segment ℝ ((secBlk r)[k.val]'k.isLt).1 ((secBlk r)[k.val]'k.isLt).2 → k.val = 0)) ∧
            (N₁ ≤ k.val →
              segment ℝ ((secBlk r)[k.val]'k.isLt).1 ((secBlk r)[k.val]'k.isLt).2 ⊆ segment ℝ m₂ c_τ ∧
              (m₂ ∈ segment ℝ ((secBlk r)[k.val]'k.isLt).1 ((secBlk r)[k.val]'k.isLt).2 →
                k.val + 1 = (secBlk r).length))) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < (secBlk r).length,
            segment ℝ ((secBlk r)[k]'(Nat.lt_of_succ_lt hk)).1 ((secBlk r)[k]'(Nat.lt_of_succ_lt hk)).2 ∩
              segment ℝ ((secBlk r)[k + 1]'hk).1 ((secBlk r)[k + 1]'hk).2 ⊆
                {((secBlk r)[k]'(Nat.lt_of_succ_lt hk)).2}) ∧
          (∀ a b : Fin (secBlk r).length, a.val + 1 < b.val →
            Disjoint
              (segment ℝ ((secBlk r)[a.val]'a.isLt).1 ((secBlk r)[a.val]'a.isLt).2)
              (segment ℝ ((secBlk r)[b.val]'b.isLt).1 ((secBlk r)[b.val]'b.isLt).2)) ∧
          (∀ i j : Fin (secBlk r).length, i ≠ j →
            Disjoint
              (interior (triHull2D (qPos u, ((secBlk r)[i.val]'i.isLt).1, ((secBlk r)[i.val]'i.isLt).2)))
              (interior (triHull2D (qPos u, ((secBlk r)[j.val]'j.isLt).1, ((secBlk r)[j.val]'j.isLt).2)))) ∧
          (∀ i : Fin (secBlk r).length,
            ∀ p ∈ interior (triHull2D (qPos u, ((secBlk r)[i.val]'i.isLt).1, ((secBlk r)[i.val]'i.isLt).2)),
              (i.val < N₁ →
                ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
                  p = μ₀ • qPos u + μ₁ • m₁ + μ₂ • c_τ) ∧
              (N₁ ≤ i.val →
                ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
                  p = μ₀ • qPos u + μ₁ • m₂ + μ₂ • c_τ)) := by
      intro r hr_s
      obtain ⟨hr, huw1, huw2, hw12, hdet, τ, hτ, hdτ⟩ := hSecData r hr_s
      let w₁ := zs[r]'hr.1
      let w₂ := zs[(r + 1) % zs.length]'hr.2
      let τ_s : Finset (Fin n) := {u, w₁, w₂}
      let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
      let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
      let c₀ := (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂
      let N₁ := nSub w₁ τ_s
      let N₂ := nSub w₂ τ_s
      let L₀ :=
        ((List.range N₁).map (fun k =>
          (zhWallFanPt2D m₁ c₀ N₁ k, zhWallFanPt2D m₁ c₀ N₁ (k + 1)))) ++
        ((List.range N₂).reverse.map (fun k =>
          (zhWallFanPt2D m₂ c₀ N₂ (k + 1), zhWallFanPt2D m₂ c₀ N₂ k)))
      have hm1_eq : zhFinsetCentroid2D qPos {u, w₁} = m₁ := hCent2 huw1
      have hm2_eq : zhFinsetCentroid2D qPos {u, w₂} = m₂ := hCent2 huw2
      have hc_eq : zhFinsetCentroid2D qPos τ_s = c₀ := hCent3 huw1 huw2 hw12
      have hc_tri : dTriCentroid2D qPos τ = zhFinsetCentroid2D qPos τ_s :=
        hCentTri hτ huw1 huw2 hw12 hdτ
      have hc_all : dTriCentroid2D qPos τ = c₀ := hc_tri.trans hc_eq
      have hBlkEq : secBlk r = L₀ := by
        dsimp only [secBlk]
        rw [dif_pos hr, hm1_eq, hm2_eq, hc_eq]
      have hInst := zh_sssp_sector_fan_subdiv_hull_and_int (qPos u) (qPos w₁) (qPos w₂) N₁ N₂ hdet (hnSub w₁ τ_s) (hnSub w₂ τ_s)
      have hw1_sd : w₁ ∈ dTriFinset τ \ {u} := by
        rw [hdτ, Finset.mem_sdiff]; exact ⟨by simp [w₁], by simpa using huw1.symm⟩
      have hw2_sd : w₂ ∈ dTriFinset τ \ {u} := by
        rw [hdτ, Finset.mem_sdiff]; exact ⟨by simp [w₂], by simpa using huw2.symm⟩
      have h1_N1 := hnSub w₁ τ_s
      have h1_N2 := hnSub w₂ τ_s
      refine ⟨hr, τ, hτ, hdτ, huw1, huw2, hw12, hw1_sd, hw2_sd, ?_⟩
      suffices hGen : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ))) (c_τ : ℝ × ℝ),
          L = L₀ → c_τ = c₀ → (
            L.length = N₁ + N₂ ∧
            2 ≤ L.length ∧
            (∀ h0 : 0 < L.length, (L[0]'h0).1 = m₁) ∧
            (∀ hL : 0 < L.length, (L[L.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one)).2 = m₂) ∧
            (∀ k : ℕ, ∀ hk : k + 1 < L.length, (L[k]'(Nat.lt_of_succ_lt hk)).2 = (L[k + 1]'hk).1) ∧
            segment ℝ m₁ c_τ ∪ segment ℝ m₂ c_τ = (⋃ seg ∈ L, segment ℝ seg.1 seg.2) ∧
            triHull2D (qPos u, m₁, c_τ) ∪ triHull2D (qPos u, m₂, c_τ) =
              (⋃ seg ∈ L, triHull2D (qPos u, seg.1, seg.2)) ∧
            (∀ seg ∈ L, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - qPos u) (seg.2 - qPos u)) ∧
            (∀ k : Fin L.length,
              (k.val < N₁ →
                segment ℝ (L[k.val]'k.isLt).1 (L[k.val]'k.isLt).2 ⊆ segment ℝ m₁ c_τ ∧
                (m₁ ∈ segment ℝ (L[k.val]'k.isLt).1 (L[k.val]'k.isLt).2 → k.val = 0)) ∧
              (N₁ ≤ k.val →
                segment ℝ (L[k.val]'k.isLt).1 (L[k.val]'k.isLt).2 ⊆ segment ℝ m₂ c_τ ∧
                (m₂ ∈ segment ℝ (L[k.val]'k.isLt).1 (L[k.val]'k.isLt).2 → k.val + 1 = L.length))) ∧
            (∀ k : ℕ, ∀ hk : k + 1 < L.length,
              segment ℝ (L[k]'(Nat.lt_of_succ_lt hk)).1 (L[k]'(Nat.lt_of_succ_lt hk)).2 ∩
                segment ℝ (L[k + 1]'hk).1 (L[k + 1]'hk).2 ⊆ {(L[k]'(Nat.lt_of_succ_lt hk)).2}) ∧
            (∀ a b : Fin L.length, a.val + 1 < b.val →
              Disjoint
                (segment ℝ (L[a.val]'a.isLt).1 (L[a.val]'a.isLt).2)
                (segment ℝ (L[b.val]'b.isLt).1 (L[b.val]'b.isLt).2)) ∧
            (∀ i j : Fin L.length, i ≠ j →
              Disjoint
                (interior (triHull2D (qPos u, (L[i.val]'i.isLt).1, (L[i.val]'i.isLt).2)))
                (interior (triHull2D (qPos u, (L[j.val]'j.isLt).1, (L[j.val]'j.isLt).2)))) ∧
            (∀ i : Fin L.length,
              ∀ p ∈ interior (triHull2D (qPos u, (L[i.val]'i.isLt).1, (L[i.val]'i.isLt).2)),
                (i.val < N₁ →
                  ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
                    p = μ₀ • qPos u + μ₁ • m₁ + μ₂ • c_τ) ∧
                (N₁ ≤ i.val →
                  ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
                    p = μ₀ • qPos u + μ₁ • m₂ + μ₂ • c_τ))) from
        hGen (secBlk r) (dTriCentroid2D qPos τ) hBlkEq hc_all
      rintro _ _ rfl rfl
      exact ⟨hInst.1, by rw [hInst.1]; omega,
        hInst.2.1, hInst.2.2.1, hInst.2.2.2.1, hInst.2.2.2.2.1, hInst.2.2.2.2.2.1,
        hInst.2.2.2.2.2.2.1, hInst.2.2.2.2.2.2.2.1, hInst.2.2.2.2.2.2.2.2.1,
        hInst.2.2.2.2.2.2.2.2.2.1, hInst.2.2.2.2.2.2.2.2.2.2.1,
        hInst.2.2.2.2.2.2.2.2.2.2.2⟩
    have hBlkGe2 : ∀ (r : ℕ) (hr : r < blocks.length), 2 ≤ (blocks[r]'hr).length := by
      intro r hr
      rw [hBlocksGet r hr]
      exact (hSecBlkS2 r (by omega)).choose_spec.choose_spec.2.2.2.2.2.2.2.2.1
    have hOffStrict : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ ≤ blocks.length →
        off blocks r₁ + 2 ≤ off blocks r₂ := by
      intro r₁ r₂ hlt hle
      have h1 := hOffSucc blocks r₁ (by omega)
      have h2 := hBlkGe2 r₁ (by omega)
      have h3 := hOffMono blocks (r₁ + 1) r₂ (by omega) hle
      omega
    have hSegsLenEq : segs2D.length = blocks.flatten.length := congrArg List.length hSegsFlat
    have hSegsGet : ∀ (idx : ℕ) (hidx : idx < segs2D.length),
        segs2D[idx]'hidx = blocks.flatten[idx]'(by rwa [← hSegsLenEq]) := by
      intro idx hidx; simp only [hSegsFlat]
    have hSegsPos : 0 < segs2D.length := by
      have h0 := hOffZero blocks
      have h2 := hOffStrict (show 0 < blocks.length by omega) le_rfl
      rw [hOffFull, ← hSegsLenEq] at h2
      omega
    have hFirstPair : segs2D[0]'hSegsPos =
        (secBlk 0)[0]'(by have := hBlkGe2 0 (by omega); simp [blocks] at this; omega) := by
      rw [hSegsGet 0 hSegsPos]
      have h0_lt : 0 < blocks.length := by omega
      have hk0 : 0 < (blocks[0]'h0_lt).length := by have := hBlkGe2 0 h0_lt; omega
      have hfg := hFlatGet blocks 0 0 h0_lt hk0
      have hz : off blocks 0 + 0 = 0 := by simp [off]
      have h1 : blocks.flatten[0]'(by rwa [← hSegsLenEq]) = (blocks[0]'h0_lt)[0]'hk0 := by
        simpa [hz] using hfg
      rw [h1]
      simp [blocks]
    have hLastPair : segs2D[segs2D.length - 1]'(Nat.sub_lt hSegsPos Nat.zero_lt_one) =
        (secBlk (num_sec - 1))[(secBlk (num_sec - 1)).length - 1]'(by
          have := hBlkGe2 (num_sec - 1) (by omega); simp [blocks] at this; omega) := by
      rw [hSegsGet (segs2D.length - 1) (Nat.sub_lt hSegsPos Nat.zero_lt_one)]
      let rL := num_sec - 1
      have hrL : rL < blocks.length := by omega
      have hkL_pos : 0 < (blocks[rL]'hrL).length := by have := hBlkGe2 rL hrL; omega
      let kL := (blocks[rL]'hrL).length - 1
      have hkL : kL < (blocks[rL]'hrL).length := by dsimp [kL]; omega
      have hfg := hFlatGet blocks rL kL hrL hkL
      have hidx_eq : off blocks rL + kL = blocks.flatten.length - 1 := by
        have hs := hOffSucc blocks rL hrL
        have hr1 : rL + 1 = blocks.length := by dsimp [rL]; omega
        rw [hr1, hOffFull] at hs
        dsimp [kL]; omega
      have h1 : blocks.flatten[segs2D.length - 1]'(by omega) = (blocks[rL]'hrL)[kL]'hkL := by
        have hlen' : segs2D.length - 1 = off blocks rL + kL := by omega
        simpa [hlen'] using hfg
      rw [h1]
      simp [blocks, rL, kL]
    have hSegDetAll : ∀ seg ∈ segs2D, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - qPos u) (seg.2 - qPos u) := by
      intro seg hseg
      dsimp [segs2D] at hseg
      rw [List.mem_flatMap] at hseg
      obtain ⟨r, hr_mem, hseg_r⟩ := hseg
      have hr_s : r < num_sec := List.mem_range.mp hr_mem
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSegDet_r, _⟩ := hSecBlkS2 r hr_s
      exact hSegDet_r seg hseg_r
    have hChainAll : ∀ (idx : ℕ) (hidx : idx + 1 < segs2D.length),
        (segs2D[idx]'(Nat.lt_of_succ_lt hidx)).2 = (segs2D[idx + 1]'hidx).1 := by
      intro idx hidx
      obtain ⟨r₁, hr₁, k₁, hk₁, heq₁⟩ := hFlatDecomp blocks idx (by omega)
      obtain ⟨r₂, hr₂, k₂, hk₂, heq₂⟩ := hFlatDecomp blocks (idx + 1) (by omega)
      have h1 : segs2D[idx]'(Nat.lt_of_succ_lt hidx) = (blocks[r₁]'hr₁)[k₁]'hk₁ := by
        rw [hSegsGet]; simpa [heq₁] using hFlatGet blocks r₁ k₁ hr₁ hk₁
      have h2 : segs2D[idx + 1]'hidx = (blocks[r₂]'hr₂)[k₂]'hk₂ := by
        rw [hSegsGet]; simpa [heq₂] using hFlatGet blocks r₂ k₂ hr₂ hk₂
      rw [h1, h2]
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · have hs1 := hOffSucc blocks r₁ hr₁
        have hm := hOffMono blocks (r₁ + 1) r₂ (by omega) (by omega)
        have hr2_eq : r₂ = r₁ + 1 := by
          by_contra hne
          have hst := hOffStrict (show r₁ + 1 < r₂ by omega) (by omega)
          omega
        have hk1_end : k₁ = (blocks[r₁]'hr₁).length - 1 := by omega
        have hk2_0 : k₂ = 0 := by subst hr2_eq; omega
        obtain ⟨hr_a, _, _, _, _, _, _, _, _, hLen_a, _, _, hLast_a, _⟩ :=
          hSecBlkS2 r₁ (by omega)
        obtain ⟨hr_b, _, _, _, _, _, _, _, _, hLen_b, _, hFirst_b, _⟩ :=
          hSecBlkS2 r₂ (by omega)
        have hg1 : (blocks[r₁]'hr₁)[k₁]'hk₁ =
            (secBlk r₁)[(secBlk r₁).length - 1]'(by simp [blocks] at hk₁; omega) := by
          simp [blocks, hk1_end]
        have hg2 : (blocks[r₂]'hr₂)[k₂]'hk₂ =
            (secBlk r₂)[0]'(by simp [blocks] at hk₂; omega) := by
          simp [blocks, hk2_0]
        rw [hg1, hg2, hLast_a (by simp [blocks] at hk₁; omega),
            hFirst_b (by simp [blocks] at hk₂; omega)]
        have hmod_r1 : (r₁ + 1) % zs.length = r₂ := by
          rw [← hr2_eq]
          exact Nat.mod_eq_of_lt hr_b.1
        have hw_eq : zs[(r₁ + 1) % zs.length]'hr_a.2 = zs[r₂]'hr_b.1 := by
          simp only [hmod_r1]
        rw [hw_eq]
      · have hk2_eq : k₂ = k₁ + 1 := by omega
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCh_r, _⟩ := hSecBlkS2 r₁ (by omega)
        have hg1 : (blocks[r₁]'hr₁)[k₁]'hk₁ = (secBlk r₁)[k₁]'(by simpa [blocks] using hk₁) := by
          simp [blocks]
        have hg2 : (blocks[r₁]'hr₁)[k₂]'hk₂ = (secBlk r₁)[k₁ + 1]'(by simpa [blocks, hk2_eq] using hk₂) := by
          simp [blocks, hk2_eq]
        rw [hg1, hg2]
        exact hCh_r k₁ (by simpa [blocks, hk2_eq] using hk₂)
      · have hs2 := hOffSucc blocks r₂ hr₂
        have hm := hOffMono blocks (r₂ + 1) r₁ (by omega) (by omega)
        omega
    have hAdjAll : ∀ (idx : ℕ) (hidx : idx + 1 < segs2D.length),
        segment ℝ (segs2D[idx]'(Nat.lt_of_succ_lt hidx)).1 (segs2D[idx]'(Nat.lt_of_succ_lt hidx)).2 ∩
          segment ℝ (segs2D[idx + 1]'hidx).1 (segs2D[idx + 1]'hidx).2 ⊆
            {(segs2D[idx]'(Nat.lt_of_succ_lt hidx)).2} := by
      intro idx hidx
      obtain ⟨r₁, hr₁, k₁, hk₁, heq₁⟩ := hFlatDecomp blocks idx (by omega)
      obtain ⟨r₂, hr₂, k₂, hk₂, heq₂⟩ := hFlatDecomp blocks (idx + 1) (by omega)
      have h1 : segs2D[idx]'(Nat.lt_of_succ_lt hidx) = (blocks[r₁]'hr₁)[k₁]'hk₁ := by
        rw [hSegsGet]; simpa [heq₁] using hFlatGet blocks r₁ k₁ hr₁ hk₁
      have h2 : segs2D[idx + 1]'hidx = (blocks[r₂]'hr₂)[k₂]'hk₂ := by
        rw [hSegsGet]; simpa [heq₂] using hFlatGet blocks r₂ k₂ hr₂ hk₂
      rw [h1, h2]
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · have hs1 := hOffSucc blocks r₁ hr₁
        have hm := hOffMono blocks (r₁ + 1) r₂ (by omega) (by omega)
        have hr2_eq : r₂ = r₁ + 1 := by
          by_contra hne
          have hst := hOffStrict (show r₁ + 1 < r₂ by omega) (by omega)
          omega
        have hk1_end : k₁ = (blocks[r₁]'hr₁).length - 1 := by omega
        have hk2_0 : k₂ = 0 := by subst hr2_eq; omega
        obtain ⟨hr_a, τ_a, hτ_a, hdτ_a, _, _, _, _, hw2_sd_a, hLen_a, _, _, hLast_a, _, _, _, _, hHalf_a, _⟩ :=
          hSecBlkS2 r₁ (by omega)
        obtain ⟨hr_b, τ_b, hτ_b, hdτ_b, _, _, _, hw1_sd_b, _, hLen_b, _, hFirst_b, _, _, _, _, _, hHalf_b, _⟩ :=
          hSecBlkS2 r₂ (by omega)
        have hk1_s : k₁ < (secBlk r₁).length := by simpa [blocks] using hk₁
        have hk2_s : k₂ < (secBlk r₂).length := by simpa [blocks] using hk₂
        have hk1_ge : nSub (zs[r₁]'hr_a.1) {u, zs[r₁]'hr_a.1, zs[(r₁ + 1) % zs.length]'hr_a.2} ≤ k₁ := by
          have := hnSub (zs[(r₁ + 1) % zs.length]'hr_a.2) {u, zs[r₁]'hr_a.1, zs[(r₁ + 1) % zs.length]'hr_a.2}
          simp [blocks] at hk1_end; omega
        have hk2_lt : k₂ < nSub (zs[r₂]'hr_b.1) {u, zs[r₂]'hr_b.1, zs[(r₂ + 1) % zs.length]'hr_b.2} := by
          have := hnSub (zs[r₂]'hr_b.1) {u, zs[r₂]'hr_b.1, zs[(r₂ + 1) % zs.length]'hr_b.2}
          omega
        have hSub1 := ((hHalf_a ⟨k₁, hk1_s⟩).2 hk1_ge).1
        have hSub2 := ((hHalf_b ⟨k₂, hk2_s⟩).1 hk2_lt).1
        have hg1 : (blocks[r₁]'hr₁)[k₁]'hk₁ = (secBlk r₁)[k₁]'hk1_s := by simp [blocks]
        have hg2 : (blocks[r₂]'hr₂)[k₂]'hk₂ = (secBlk r₂)[k₂]'hk2_s := by simp [blocks]
        rw [hg1, hg2]
        rintro p ⟨hp1, hp2⟩
        have hp_inter : p ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[(r₁ + 1) % zs.length]'hr_a.2))
              (dTriCentroid2D qPos τ_a) ∩
            segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[r₂]'hr_b.1))
              (dTriCentroid2D qPos τ_b) := ⟨hSub1 hp1, hSub2 hp2⟩
        have hTriNe : dTriFinset τ_a ≠ dTriFinset τ_b := by
          rw [hdτ_a, hdτ_b]
          exact hSecTriNe r₁ r₂ hr_a hr_b (by omega) (by omega) (by omega)
        have hHit := (hCrossSec τ_a hτ_a (by rw [hdτ_a]; simp) _ hw2_sd_a
          τ_b hτ_b (by rw [hdτ_b]; simp) _ hw1_sd_b (Or.inr hTriNe)).2 p hp_inter
        rcases hHit with ⟨hEq, _⟩ | ⟨_, hp_m⟩
        · exact absurd hEq hTriNe
        · rw [Set.mem_singleton_iff]
          have hk1_end' : k₁ = (secBlk r₁).length - 1 := by simpa [blocks] using hk1_end
          have hEnd2 := hLast_a (Nat.zero_lt_of_lt hk1_s)
          simpa [hk1_end', hEnd2] using hp_m
      · have hk2_eq : k₂ = k₁ + 1 := by omega
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAdj_r, _⟩ :=
          hSecBlkS2 r₁ (by omega)
        have hg1 : (blocks[r₁]'hr₁)[k₁]'hk₁ = (secBlk r₁)[k₁]'(by simpa [blocks] using hk₁) := by
          simp [blocks]
        have hg2 : (blocks[r₁]'hr₁)[k₂]'hk₂ =
            (secBlk r₁)[k₁ + 1]'(by simpa [blocks, hk2_eq] using hk₂) := by
          simp [blocks, hk2_eq]
        rw [hg1, hg2]
        exact hAdj_r k₁ (by simpa [blocks, hk2_eq] using hk₂)
      · have hs2 := hOffSucc blocks r₂ hr₂
        have hm := hOffMono blocks (r₂ + 1) r₁ (by omega) (by omega)
        omega
    refine ⟨?_, ?_, ?_, hSegDetAll, ?_, ?_, ?_⟩
    · intro hNil
      rw [hNil] at hSegsPos
      simp at hSegsPos
    · ext p
      simp only [dualGammaInt2D, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨τ, hτ, hu_τ, v, hv_sd, hp⟩
        obtain ⟨r, hr_s, hr_z, hdτ⟩ := hSecExh τ hτ hu_τ
        obtain ⟨hr, τ_r, hτ_r, hdτ_r, _, _, _, _, _, _, _, _, _, _, hSegCov_r, _⟩ :=
          hSecBlkS2 r hr_s
        have hv_mem : v ∈ ({u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} : Finset (Fin n)) := by
          rw [← hdτ]; exact (Finset.mem_sdiff.mp hv_sd).1
        have hvu : v ≠ u := by simpa using (Finset.mem_sdiff.mp hv_sd).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        have hc_eq : dTriCentroid2D qPos τ = dTriCentroid2D qPos τ_r := by
          obtain ⟨_, _, _, _, huw1, huw2, hw12, _⟩ := hSecBlkS2 r hr_s
          rw [hCentTri hτ huw1 huw2 hw12 hdτ, hCentTri hτ_r huw1 huw2 hw12 hdτ_r]
        have hp_un : p ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[r]'hr.1))
              (dTriCentroid2D qPos τ_r) ∪
            segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[(r + 1) % zs.length]'hr.2))
              (dTriCentroid2D qPos τ_r) := by
          rcases hv_mem with h | h | h
          · exact absurd h hvu
          · left; simpa [h, hc_eq] using hp
          · right; simpa [h, hc_eq] using hp
        rw [hSegCov_r, Set.mem_iUnion₂] at hp_un
        obtain ⟨seg, hseg_r, hp_seg⟩ := hp_un
        refine ⟨seg, ?_, hp_seg⟩
        dsimp [segs2D]
        exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr_s, hseg_r⟩
      · rintro ⟨seg, hseg, hp_seg⟩
        dsimp [segs2D] at hseg
        rw [List.mem_flatMap] at hseg
        obtain ⟨r, hr_mem, hseg_r⟩ := hseg
        have hr_s : r < num_sec := List.mem_range.mp hr_mem
        obtain ⟨hr, τ_r, hτ_r, hdτ_r, _, _, _, hw1_sd, hw2_sd, _, _, _, _, _, hSegCov_r, _⟩ :=
          hSecBlkS2 r hr_s
        have hp_un : p ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[r]'hr.1))
              (dTriCentroid2D qPos τ_r) ∪
            segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[(r + 1) % zs.length]'hr.2))
              (dTriCentroid2D qPos τ_r) := by
          rw [hSegCov_r]; exact Set.mem_biUnion hseg_r hp_seg
        rcases hp_un with hp1 | hp2
        · exact ⟨τ_r, hτ_r, by rw [hdτ_r]; simp, _, hw1_sd, hp1⟩
        · exact ⟨τ_r, hτ_r, by rw [hdτ_r]; simp, _, hw2_sd, hp2⟩
    · ext p
      simp only [dualStar2D, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨τ, hτ, hu_τ, v, hv_sd, hp⟩
        obtain ⟨r, hr_s, hr_z, hdτ⟩ := hSecExh τ hτ hu_τ
        obtain ⟨hr, τ_r, hτ_r, hdτ_r, _, _, _, _, _, _, _, _, _, _, _, hHullCov_r, _⟩ :=
          hSecBlkS2 r hr_s
        have hv_mem : v ∈ ({u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} : Finset (Fin n)) := by
          rw [← hdτ]; exact (Finset.mem_sdiff.mp hv_sd).1
        have hvu : v ≠ u := by simpa using (Finset.mem_sdiff.mp hv_sd).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        have hc_eq : dTriCentroid2D qPos τ = dTriCentroid2D qPos τ_r := by
          obtain ⟨_, _, _, _, huw1, huw2, hw12, _⟩ := hSecBlkS2 r hr_s
          rw [hCentTri hτ huw1 huw2 hw12 hdτ, hCentTri hτ_r huw1 huw2 hw12 hdτ_r]
        have hp_un : p ∈ triHull2D (qPos u, (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[r]'hr.1),
              dTriCentroid2D qPos τ_r) ∪
            triHull2D (qPos u, (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[(r + 1) % zs.length]'hr.2),
              dTriCentroid2D qPos τ_r) := by
          rcases hv_mem with h | h | h
          · exact absurd h hvu
          · left; simpa [h, hc_eq] using hp
          · right; simpa [h, hc_eq] using hp
        rw [hHullCov_r, Set.mem_iUnion₂] at hp_un
        obtain ⟨seg, hseg_r, hp_seg⟩ := hp_un
        refine ⟨seg, ?_, hp_seg⟩
        dsimp [segs2D]
        exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr_s, hseg_r⟩
      · rintro ⟨seg, hseg, hp_seg⟩
        dsimp [segs2D] at hseg
        rw [List.mem_flatMap] at hseg
        obtain ⟨r, hr_mem, hseg_r⟩ := hseg
        have hr_s : r < num_sec := List.mem_range.mp hr_mem
        obtain ⟨hr, τ_r, hτ_r, hdτ_r, _, _, _, hw1_sd, hw2_sd, _, _, _, _, _, _, hHullCov_r, _⟩ :=
          hSecBlkS2 r hr_s
        have hp_un : p ∈ triHull2D (qPos u, (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[r]'hr.1),
              dTriCentroid2D qPos τ_r) ∪
            triHull2D (qPos u, (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[(r + 1) % zs.length]'hr.2),
              dTriCentroid2D qPos τ_r) := by
          rw [hHullCov_r]; exact Set.mem_biUnion hseg_r hp_seg
        rcases hp_un with hp1 | hp2
        · exact ⟨τ_r, hτ_r, by rw [hdτ_r]; simp, _, hw1_sd, hp1⟩
        · exact ⟨τ_r, hτ_r, by rw [hdτ_r]; simp, _, hw2_sd, hp2⟩
    · intro i j hij
      obtain ⟨r₁, hr₁, k₁, hk₁, heq₁⟩ := hFlatDecomp blocks i.val (by omega)
      obtain ⟨r₂, hr₂, k₂, hk₂, heq₂⟩ := hFlatDecomp blocks j.val (by omega)
      have h1 : segs2D[i.val]'i.isLt = (blocks[r₁]'hr₁)[k₁]'hk₁ := by
        rw [hSegsGet]; simpa [heq₁] using hFlatGet blocks r₁ k₁ hr₁ hk₁
      have h2 : segs2D[j.val]'j.isLt = (blocks[r₂]'hr₂)[k₂]'hk₂ := by
        rw [hSegsGet]; simpa [heq₂] using hFlatGet blocks r₂ k₂ hr₂ hk₂
      rw [h1, h2]
      by_cases hr_eq : r₁ = r₂
      · subst hr_eq
        have hk_ne : k₁ ≠ k₂ := fun hk_eq => hij (Fin.ext (by omega))
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hIntDisj_r, _⟩ :=
          hSecBlkS2 r₁ (by omega)
        have hk1_s : k₁ < (secBlk r₁).length := by simpa [blocks] using hk₁
        have hk2_s : k₂ < (secBlk r₁).length := by simpa [blocks] using hk₂
        have hg1 : (blocks[r₁]'hr₁)[k₁]'hk₁ = (secBlk r₁)[k₁]'hk1_s := by simp [blocks]
        have hg2 : (blocks[r₁]'hr₁)[k₂]'hk₂ = (secBlk r₁)[k₂]'hk2_s := by simp [blocks]
        rw [hg1, hg2]
        exact hIntDisj_r ⟨k₁, hk1_s⟩ ⟨k₂, hk2_s⟩ (fun h => hk_ne (congrArg Fin.val h))
      · rw [Set.disjoint_left]
        intro p hpi hpj
        obtain ⟨hr_a, τ_a, hτ_a, hdτ_a, _, _, _, hw1_sd_a, hw2_sd_a, _, _, _, _, _, _, _, _, _, _, _, _, hIntWit_a⟩ :=
          hSecBlkS2 r₁ (by omega)
        obtain ⟨hr_b, τ_b, hτ_b, hdτ_b, _, _, _, hw1_sd_b, hw2_sd_b, _, _, _, _, _, _, _, _, _, _, _, _, hIntWit_b⟩ :=
          hSecBlkS2 r₂ (by omega)
        have hk1_s : k₁ < (secBlk r₁).length := by simpa [blocks] using hk₁
        have hk2_s : k₂ < (secBlk r₂).length := by simpa [blocks] using hk₂
        have hg1 : (blocks[r₁]'hr₁)[k₁]'hk₁ = (secBlk r₁)[k₁]'hk1_s := by simp [blocks]
        have hg2 : (blocks[r₂]'hr₂)[k₂]'hk₂ = (secBlk r₂)[k₂]'hk2_s := by simp [blocks]
        rw [hg1] at hpi
        rw [hg2] at hpj
        have hTriNe : dTriFinset τ_a ≠ dTriFinset τ_b := by
          rw [hdτ_a, hdτ_b]
          exact hSecTriNe r₁ r₂ hr_a hr_b (by omega) (by omega) hr_eq
        have hExA : ∃ v_a ∈ dTriFinset τ_a \ {u}, ∃ μ₀ μ₁ μ₂ : ℝ,
            0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            p = μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v_a) +
              μ₂ • dTriCentroid2D qPos τ_a := by
          by_cases hk : k₁ < nSub (zs[r₁]'hr_a.1) {u, zs[r₁]'hr_a.1, zs[(r₁ + 1) % zs.length]'hr_a.2}
          · exact ⟨_, hw1_sd_a, (hIntWit_a ⟨k₁, hk1_s⟩ p hpi).1 hk⟩
          · exact ⟨_, hw2_sd_a, (hIntWit_a ⟨k₁, hk1_s⟩ p hpi).2 (by dsimp; omega)⟩
        have hExB : ∃ v_b ∈ dTriFinset τ_b \ {u}, ∃ ν₀ ν₁ ν₂ : ℝ,
            0 < ν₀ ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ ν₀ + ν₁ + ν₂ = 1 ∧
            p = ν₀ • qPos u + ν₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v_b) +
              ν₂ • dTriCentroid2D qPos τ_b := by
          by_cases hk : k₂ < nSub (zs[r₂]'hr_b.1) {u, zs[r₂]'hr_b.1, zs[(r₂ + 1) % zs.length]'hr_b.2}
          · exact ⟨_, hw1_sd_b, (hIntWit_b ⟨k₂, hk2_s⟩ p hpj).1 hk⟩
          · exact ⟨_, hw2_sd_b, (hIntWit_b ⟨k₂, hk2_s⟩ p hpj).2 (by dsimp; omega)⟩
        obtain ⟨v_a, hv_a, hWitA⟩ := hExA
        obtain ⟨v_b, hv_b, hWitB⟩ := hExB
        exact (hCrossSec τ_a hτ_a (by rw [hdτ_a]; simp) v_a hv_a
          τ_b hτ_b (by rw [hdτ_b]; simp) v_b hv_b (Or.inr hTriNe)).1 p hWitA hWitB
    · intro hlt_m
      have h3_zs : 3 ≤ zs.length := hzs_int_len hlt_m
      have hnum_eq : num_sec = zs.length := by dsimp [num_sec]; simp [hlt_m]
      have h3_segs : 3 ≤ segs2D.length := by
        have h1 := hOffStrict (show 0 < 1 by omega) (by omega)
        have h2 := hOffStrict (show 1 < 2 by omega) (by omega)
        have h3 := hOffStrict (show 2 < blocks.length by omega) le_rfl
        rw [hOffZero] at h1
        rw [hOffFull, ← hSegsLenEq] at h3
        omega
      refine ⟨h3_segs, ?_⟩
      apply (zh_sssp_star_segs_pos_oriented_simple_poly2d (qPos u) segs2D (fun seg h => (hSegDetAll seg h).2) hChainAll hAdjAll).1 h3_segs
      · intro hne
        obtain ⟨hr_0, τ_0, hτ_0, hdτ_0, _, _, _, hw1_sd_0, _, _, _, hFirst_0, _, _, _, _, _, hHalf_0, _⟩ :=
          hSecBlkS2 0 (by omega)
        obtain ⟨hr_L, τ_L, hτ_L, hdτ_L, _, _, _, _, hw2_sd_L, _, _, _, hLast_L, _, _, _, _, hHalf_L, _⟩ :=
          hSecBlkS2 (num_sec - 1) (by omega)
        have hmod0 : (num_sec - 1 + 1) % zs.length = 0 := by
          rw [show num_sec - 1 + 1 = zs.length by omega, Nat.mod_self]
        have hw_wrap : zs[(num_sec - 1 + 1) % zs.length]'hr_L.2 = zs[0]'hr_0.1 := by
          simp only [hmod0]
        have h0_pos : 0 < (secBlk 0).length := by
          have := hBlkGe2 0 (by omega); simp [blocks] at this; omega
        have hL_pos : 0 < (secBlk (num_sec - 1)).length := by
          have := hBlkGe2 (num_sec - 1) (by omega); simp [blocks] at this; omega
        have hWrapEq : (segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 =
            (segs2D[0]'hne).1 := by
          rw [hLastPair, hFirstPair, hLast_L hL_pos, hFirst_0 h0_pos]
          rw [hw_wrap]
        refine ⟨hWrapEq, ?_⟩
        rintro p ⟨hpL, hp0⟩
        rw [hLastPair] at hpL
        rw [hFirstPair] at hp0
        have hkL_ge : nSub (zs[num_sec - 1]'hr_L.1)
            {u, zs[num_sec - 1]'hr_L.1, zs[(num_sec - 1 + 1) % zs.length]'hr_L.2} ≤
            (secBlk (num_sec - 1)).length - 1 := by
          have hlenL := (hSecBlkS2 (num_sec - 1) (by omega)).choose_spec.choose_spec.2.2.2.2.2.2.2.1
          have := hnSub (zs[(num_sec - 1 + 1) % zs.length]'hr_L.2)
            {u, zs[num_sec - 1]'hr_L.1, zs[(num_sec - 1 + 1) % zs.length]'hr_L.2}
          omega
        have hk0_lt : 0 < nSub (zs[0]'hr_0.1) {u, zs[0]'hr_0.1, zs[(0 + 1) % zs.length]'hr_0.2} := by
          have := hnSub (zs[0]'hr_0.1) {u, zs[0]'hr_0.1, zs[(0 + 1) % zs.length]'hr_0.2}; omega
        have hSubL := ((hHalf_L ⟨(secBlk (num_sec - 1)).length - 1, Nat.sub_lt hL_pos Nat.zero_lt_one⟩).2 hkL_ge).1
        have hSub0 := ((hHalf_0 ⟨0, h0_pos⟩).1 hk0_lt).1
        have hTriNe : dTriFinset τ_L ≠ dTriFinset τ_0 := by
          rw [hdτ_L, hdτ_0]
          exact hSecTriNe (num_sec - 1) 0 hr_L hr_0 (by omega) (by omega) (by omega)
        have hHit := (hCrossSec τ_L hτ_L (by rw [hdτ_L]; simp) _ hw2_sd_L
          τ_0 hτ_0 (by rw [hdτ_0]; simp) _ hw1_sd_0 (Or.inr hTriNe)).2 p ⟨hSubL hpL, hSub0 hp0⟩
        rcases hHit with ⟨hEq, _⟩ | ⟨_, hp_m⟩
        · exact absurd hEq hTriNe
        · rw [Set.mem_singleton_iff, hFirstPair, hFirst_0 h0_pos]
          simpa [hw_wrap] using hp_m
      · intro a b hab hNotWrap
        rw [Set.disjoint_left]
        intro p hpa hpb
        obtain ⟨r₁, hr₁, k₁, hk₁, heq₁⟩ := hFlatDecomp blocks a.val (by omega)
        obtain ⟨r₂, hr₂, k₂, hk₂, heq₂⟩ := hFlatDecomp blocks b.val (by omega)
        have h1 : segs2D[a.val]'a.isLt = (blocks[r₁]'hr₁)[k₁]'hk₁ := by
          rw [hSegsGet]; simpa [heq₁] using hFlatGet blocks r₁ k₁ hr₁ hk₁
        have h2 : segs2D[b.val]'b.isLt = (blocks[r₂]'hr₂)[k₂]'hk₂ := by
          rw [hSegsGet]; simpa [heq₂] using hFlatGet blocks r₂ k₂ hr₂ hk₂
        rw [h1] at hpa
        rw [h2] at hpb
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · obtain ⟨hr_a, τ_a, hτ_a, hdτ_a, _, _, _, hw1_sd_a, hw2_sd_a, _, _, _, _, _, _, _, _, hHalf_a, _⟩ :=
            hSecBlkS2 r₁ (by omega)
          obtain ⟨hr_b, τ_b, hτ_b, hdτ_b, _, _, _, hw1_sd_b, hw2_sd_b, _, _, _, _, _, _, _, _, hHalf_b, _⟩ :=
            hSecBlkS2 r₂ (by omega)
          have hk1_s : k₁ < (secBlk r₁).length := by simpa [blocks] using hk₁
          have hk2_s : k₂ < (secBlk r₂).length := by simpa [blocks] using hk₂
          have hg1 : (blocks[r₁]'hr₁)[k₁]'hk₁ = (secBlk r₁)[k₁]'hk1_s := by simp [blocks]
          have hg2 : (blocks[r₂]'hr₂)[k₂]'hk₂ = (secBlk r₂)[k₂]'hk2_s := by simp [blocks]
          rw [hg1] at hpa
          rw [hg2] at hpb
          have hTriNe : dTriFinset τ_a ≠ dTriFinset τ_b := by
            rw [hdτ_a, hdτ_b]
            exact hSecTriNe r₁ r₂ hr_a hr_b (by omega) (by omega) (by omega)
          let N₁_a := nSub (zs[r₁]'hr_a.1) {u, zs[r₁]'hr_a.1, zs[(r₁ + 1) % zs.length]'hr_a.2}
          let N₁_b := nSub (zs[r₂]'hr_b.1) {u, zs[r₂]'hr_b.1, zs[(r₂ + 1) % zs.length]'hr_b.2}
          by_cases hka : k₁ < N₁_a <;> by_cases hkb : k₂ < N₁_b
          · have hp1 := ((hHalf_a ⟨k₁, hk1_s⟩).1 hka).1 hpa
            have hp2 := ((hHalf_b ⟨k₂, hk2_s⟩).1 hkb).1 hpb
            have hHit := (hCrossSec τ_a hτ_a (by rw [hdτ_a]; simp) _ hw1_sd_a
              τ_b hτ_b (by rw [hdτ_b]; simp) _ hw1_sd_b (Or.inr hTriNe)).2 p ⟨hp1, hp2⟩
            rcases hHit with ⟨hEq, _⟩ | ⟨hw_eq, _⟩
            · exact hTriNe hEq
            · have := (hzs_nodup.getElem_inj_iff).mp hw_eq; omega
          · have hp1 := ((hHalf_a ⟨k₁, hk1_s⟩).1 hka).1 hpa
            have hp2 := ((hHalf_b ⟨k₂, hk2_s⟩).2 (by dsimp [N₁_b] at hkb ⊢; omega)).1 hpb
            have hHit := (hCrossSec τ_a hτ_a (by rw [hdτ_a]; simp) _ hw1_sd_a
              τ_b hτ_b (by rw [hdτ_b]; simp) _ hw2_sd_b (Or.inr hTriNe)).2 p ⟨hp1, hp2⟩
            rcases hHit with ⟨hEq, _⟩ | ⟨hw_eq, hp_m⟩
            · exact hTriNe hEq
            · have hidx_eq := (hzs_nodup.getElem_inj_iff).mp hw_eq
              have hr_wrap : r₁ = 0 ∧ r₂ + 1 = zs.length := by
                by_cases hr2_lt : r₂ + 1 < zs.length
                · rw [Nat.mod_eq_of_lt hr2_lt] at hidx_eq; omega
                · rw [show r₂ + 1 = zs.length by omega, Nat.mod_self] at hidx_eq
                  exact ⟨hidx_eq, by omega⟩
              have hk1_0 : k₁ = 0 := ((hHalf_a ⟨k₁, hk1_s⟩).1 hka).2 (hp_m ▸ hpa)
              have hk2_end : k₂ + 1 = (secBlk r₂).length :=
                ((hHalf_b ⟨k₂, hk2_s⟩).2 (by dsimp [N₁_b] at hkb ⊢; omega)).2 (by rw [← hw_eq]; exact hp_m ▸ hpb)
              have ha0 : a.val = 0 := by
                rw [heq₁, hr_wrap.1, hOffZero, hk1_0]
              have hb_end : b.val + 1 = segs2D.length := by
                have hs := hOffSucc blocks r₂ hr₂
                have hr2_len : r₂ + 1 = blocks.length := by omega
                rw [hr2_len, hOffFull, ← hSegsLenEq] at hs
                have hblk2 : (blocks[r₂]'hr₂).length = (secBlk r₂).length := by simp [blocks]
                omega
              exact hNotWrap ⟨ha0, hb_end⟩
          · have hp1 := ((hHalf_a ⟨k₁, hk1_s⟩).2 (by dsimp [N₁_a] at hka ⊢; omega)).1 hpa
            have hp2 := ((hHalf_b ⟨k₂, hk2_s⟩).1 hkb).1 hpb
            have hHit := (hCrossSec τ_a hτ_a (by rw [hdτ_a]; simp) _ hw2_sd_a
              τ_b hτ_b (by rw [hdτ_b]; simp) _ hw1_sd_b (Or.inr hTriNe)).2 p ⟨hp1, hp2⟩
            rcases hHit with ⟨hEq, _⟩ | ⟨hw_eq, hp_m⟩
            · exact hTriNe hEq
            · have hidx_eq := (hzs_nodup.getElem_inj_iff).mp hw_eq
              have hr2_step : r₂ = r₁ + 1 := by
                by_cases hr1_lt : r₁ + 1 < zs.length
                · rw [Nat.mod_eq_of_lt hr1_lt] at hidx_eq; omega
                · rw [show r₁ + 1 = zs.length by omega, Nat.mod_self] at hidx_eq; omega
              have hk1_end : k₁ + 1 = (secBlk r₁).length :=
                ((hHalf_a ⟨k₁, hk1_s⟩).2 (by dsimp [N₁_a] at hka ⊢; omega)).2 (hp_m ▸ hpa)
              have hk2_0 : k₂ = 0 :=
                ((hHalf_b ⟨k₂, hk2_s⟩).1 hkb).2 (by rw [← hw_eq]; exact hp_m ▸ hpb)
              have hs := hOffSucc blocks r₁ hr₁
              have hblk1 : (blocks[r₁]'hr₁).length = (secBlk r₁).length := by simp [blocks]
              rw [hr2_step] at heq₂
              omega
          · have hp1 := ((hHalf_a ⟨k₁, hk1_s⟩).2 (by dsimp [N₁_a] at hka ⊢; omega)).1 hpa
            have hp2 := ((hHalf_b ⟨k₂, hk2_s⟩).2 (by dsimp [N₁_b] at hkb ⊢; omega)).1 hpb
            have hHit := (hCrossSec τ_a hτ_a (by rw [hdτ_a]; simp) _ hw2_sd_a
              τ_b hτ_b (by rw [hdτ_b]; simp) _ hw2_sd_b (Or.inr hTriNe)).2 p ⟨hp1, hp2⟩
            rcases hHit with ⟨hEq, _⟩ | ⟨hw_eq, _⟩
            · exact hTriNe hEq
            · have hidx_eq := (hzs_nodup.getElem_inj_iff).mp hw_eq
              by_cases hr1_lt : r₁ + 1 < zs.length <;> by_cases hr2_lt : r₂ + 1 < zs.length
              · rw [Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt hr2_lt] at hidx_eq; omega
              · rw [Nat.mod_eq_of_lt hr1_lt, show r₂ + 1 = zs.length by omega, Nat.mod_self] at hidx_eq; omega
              · omega
              · omega
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDisj_r, _⟩ :=
            hSecBlkS2 r₁ (by omega)
          have hk1_s : k₁ < (secBlk r₁).length := by simpa [blocks] using hk₁
          have hk2_s : k₂ < (secBlk r₁).length := by simpa [blocks] using hk₂
          have hg1 : (blocks[r₁]'hr₁)[k₁]'hk₁ = (secBlk r₁)[k₁]'hk1_s := by simp [blocks]
          have hg2 : (blocks[r₁]'hr₁)[k₂]'hk₂ = (secBlk r₁)[k₂]'hk2_s := by simp [blocks]
          rw [hg1] at hpa
          rw [hg2] at hpb
          exact Set.disjoint_left.mp (hDisj_r ⟨k₁, hk1_s⟩ ⟨k₂, hk2_s⟩ (by change k₁ + 1 < k₂; omega)) hpa hpb
        · have hs := hOffSucc blocks r₂ hr₂
          have hm := hOffMono blocks (r₂ + 1) r₁ (by omega) (by omega)
          omega
    · intro heq_m hne
      have h2_zs : 2 ≤ zs.length := hzs_bdry_len heq_m
      have hnum_eq : num_sec = zs.length - 1 := by
        dsimp [num_sec]; simp [show ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 by linarith]
      apply (zh_sssp_star_segs_pos_oriented_simple_poly2d (qPos u) segs2D (fun seg h => (hSegDetAll seg h).2) hChainAll hAdjAll).2 hne
      · intro a b hab
        rw [Set.disjoint_left]
        intro p hpa hpb
        obtain ⟨r₁, hr₁, k₁, hk₁, heq₁⟩ := hFlatDecomp blocks a.val (by omega)
        obtain ⟨r₂, hr₂, k₂, hk₂, heq₂⟩ := hFlatDecomp blocks b.val (by omega)
        have h1 : segs2D[a.val]'a.isLt = (blocks[r₁]'hr₁)[k₁]'hk₁ := by
          rw [hSegsGet]; simpa [heq₁] using hFlatGet blocks r₁ k₁ hr₁ hk₁
        have h2 : segs2D[b.val]'b.isLt = (blocks[r₂]'hr₂)[k₂]'hk₂ := by
          rw [hSegsGet]; simpa [heq₂] using hFlatGet blocks r₂ k₂ hr₂ hk₂
        rw [h1] at hpa
        rw [h2] at hpb
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · obtain ⟨hr_a, τ_a, hτ_a, hdτ_a, _, _, _, hw1_sd_a, hw2_sd_a, _, _, _, _, _, _, _, _, hHalf_a, _⟩ :=
            hSecBlkS2 r₁ (by omega)
          obtain ⟨hr_b, τ_b, hτ_b, hdτ_b, _, _, _, hw1_sd_b, hw2_sd_b, _, _, _, _, _, _, _, _, hHalf_b, _⟩ :=
            hSecBlkS2 r₂ (by omega)
          have hk1_s : k₁ < (secBlk r₁).length := by simpa [blocks] using hk₁
          have hk2_s : k₂ < (secBlk r₂).length := by simpa [blocks] using hk₂
          have hg1 : (blocks[r₁]'hr₁)[k₁]'hk₁ = (secBlk r₁)[k₁]'hk1_s := by simp [blocks]
          have hg2 : (blocks[r₂]'hr₂)[k₂]'hk₂ = (secBlk r₂)[k₂]'hk2_s := by simp [blocks]
          rw [hg1] at hpa
          rw [hg2] at hpb
          have hTriNe : dTriFinset τ_a ≠ dTriFinset τ_b := by
            rw [hdτ_a, hdτ_b]
            exact hSecTriNe r₁ r₂ hr_a hr_b (by omega) (by omega) (by omega)
          have hmod_a : (r₁ + 1) % zs.length = r₁ + 1 := Nat.mod_eq_of_lt (by omega)
          have hmod_b : (r₂ + 1) % zs.length = r₂ + 1 := Nat.mod_eq_of_lt (by omega)
          let N₁_a := nSub (zs[r₁]'hr_a.1) {u, zs[r₁]'hr_a.1, zs[(r₁ + 1) % zs.length]'hr_a.2}
          let N₁_b := nSub (zs[r₂]'hr_b.1) {u, zs[r₂]'hr_b.1, zs[(r₂ + 1) % zs.length]'hr_b.2}
          by_cases hka : k₁ < N₁_a <;> by_cases hkb : k₂ < N₁_b
          · have hp1 := ((hHalf_a ⟨k₁, hk1_s⟩).1 hka).1 hpa
            have hp2 := ((hHalf_b ⟨k₂, hk2_s⟩).1 hkb).1 hpb
            rcases (hCrossSec τ_a hτ_a (by rw [hdτ_a]; simp) _ hw1_sd_a
              τ_b hτ_b (by rw [hdτ_b]; simp) _ hw1_sd_b (Or.inr hTriNe)).2 p ⟨hp1, hp2⟩ with ⟨hEq, _⟩ | ⟨hw_eq, _⟩
            · exact hTriNe hEq
            · have := (hzs_nodup.getElem_inj_iff).mp hw_eq; omega
          · have hp1 := ((hHalf_a ⟨k₁, hk1_s⟩).1 hka).1 hpa
            have hp2 := ((hHalf_b ⟨k₂, hk2_s⟩).2 (by dsimp [N₁_b] at hkb ⊢; omega)).1 hpb
            rcases (hCrossSec τ_a hτ_a (by rw [hdτ_a]; simp) _ hw1_sd_a
              τ_b hτ_b (by rw [hdτ_b]; simp) _ hw2_sd_b (Or.inr hTriNe)).2 p ⟨hp1, hp2⟩ with ⟨hEq, _⟩ | ⟨hw_eq, _⟩
            · exact hTriNe hEq
            · have hidx_eq := (hzs_nodup.getElem_inj_iff).mp hw_eq; omega
          · have hp1 := ((hHalf_a ⟨k₁, hk1_s⟩).2 (by dsimp [N₁_a] at hka ⊢; omega)).1 hpa
            have hp2 := ((hHalf_b ⟨k₂, hk2_s⟩).1 hkb).1 hpb
            rcases (hCrossSec τ_a hτ_a (by rw [hdτ_a]; simp) _ hw2_sd_a
              τ_b hτ_b (by rw [hdτ_b]; simp) _ hw1_sd_b (Or.inr hTriNe)).2 p ⟨hp1, hp2⟩ with ⟨hEq, _⟩ | ⟨hw_eq, hp_m⟩
            · exact hTriNe hEq
            · have hidx_eq := (hzs_nodup.getElem_inj_iff).mp hw_eq
              have hr2_step : r₂ = r₁ + 1 := by omega
              have hk1_end : k₁ + 1 = (secBlk r₁).length :=
                ((hHalf_a ⟨k₁, hk1_s⟩).2 (by dsimp [N₁_a] at hka ⊢; omega)).2 (hp_m ▸ hpa)
              have hk2_0 : k₂ = 0 :=
                ((hHalf_b ⟨k₂, hk2_s⟩).1 hkb).2 (by rw [← hw_eq]; exact hp_m ▸ hpb)
              have hs := hOffSucc blocks r₁ hr₁
              have hblk1 : (blocks[r₁]'hr₁).length = (secBlk r₁).length := by simp [blocks]
              rw [hr2_step] at heq₂
              omega
          · have hp1 := ((hHalf_a ⟨k₁, hk1_s⟩).2 (by dsimp [N₁_a] at hka ⊢; omega)).1 hpa
            have hp2 := ((hHalf_b ⟨k₂, hk2_s⟩).2 (by dsimp [N₁_b] at hkb ⊢; omega)).1 hpb
            rcases (hCrossSec τ_a hτ_a (by rw [hdτ_a]; simp) _ hw2_sd_a
              τ_b hτ_b (by rw [hdτ_b]; simp) _ hw2_sd_b (Or.inr hTriNe)).2 p ⟨hp1, hp2⟩ with ⟨hEq, _⟩ | ⟨hw_eq, _⟩
            · exact hTriNe hEq
            · have hidx_eq := (hzs_nodup.getElem_inj_iff).mp hw_eq; omega
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDisj_r, _⟩ :=
            hSecBlkS2 r₁ (by omega)
          have hk1_s : k₁ < (secBlk r₁).length := by simpa [blocks] using hk₁
          have hk2_s : k₂ < (secBlk r₁).length := by simpa [blocks] using hk₂
          have hg1 : (blocks[r₁]'hr₁)[k₁]'hk₁ = (secBlk r₁)[k₁]'hk1_s := by simp [blocks]
          have hg2 : (blocks[r₁]'hr₁)[k₂]'hk₂ = (secBlk r₁)[k₂]'hk2_s := by simp [blocks]
          rw [hg1] at hpa
          rw [hg2] at hpb
          exact Set.disjoint_left.mp (hDisj_r ⟨k₁, hk1_s⟩ ⟨k₂, hk2_s⟩ (by change k₁ + 1 < k₂; omega)) hpa hpb
        · have hs := hOffSucc blocks r₂ hr₂
          have hm := hOffMono blocks (r₂ + 1) r₁ (by omega) (by omega)
          omega
      · obtain ⟨hr_0, τ_0, hτ_0, hdτ_0, _, _, _, hw1_sd_0, _, _, _, hFirst_0, _⟩ :=
          hSecBlkS2 0 (by omega)
        obtain ⟨hr_L, τ_L, hτ_L, hdτ_L, _, _, _, _, hw2_sd_L, _, _, _, hLast_L, _⟩ :=
          hSecBlkS2 (num_sec - 1) (by omega)
        have h0_pos : 0 < (secBlk 0).length := by
          have := hBlkGe2 0 (by omega); simp [blocks] at this; omega
        have hL_pos : 0 < (secBlk (num_sec - 1)).length := by
          have := hBlkGe2 (num_sec - 1) (by omega); simp [blocks] at this; omega
        have hp_first_eq : (segs2D[0]'hne).1 =
            (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[0]'hr_0.1) := by
          rw [hFirstPair, hFirst_0 h0_pos]
        have hp_last_eq : (segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 =
            (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[(num_sec - 1 + 1) % zs.length]'hr_L.2) := by
          rw [hLastPair, hLast_L hL_pos]
        have hw_ne : zs[0]'hr_0.1 ≠ zs[(num_sec - 1 + 1) % zs.length]'hr_L.2 := by
          intro hEq
          have hidx := (hzs_nodup.getElem_inj_iff).mp hEq
          have hmodL : (num_sec - 1 + 1) % zs.length = zs.length - 1 := by
            rw [show num_sec - 1 + 1 = zs.length - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          omega
        rw [hp_first_eq, hp_last_eq, segment_symm ℝ (_ + _) (qPos u)]
        exact (hRadSpoke τ_0 hτ_0 (by rw [hdτ_0]; simp) _ hw1_sd_0
          τ_L hτ_L (by rw [hdτ_L]; simp) _ hw2_sd_L).1 hw_ne
      · obtain ⟨hr_0, τ_0, hτ_0, hdτ_0, _, _, _, hw1_sd_0, _, _, _, hFirst_0, _⟩ :=
          hSecBlkS2 0 (by omega)
        have h0_pos : 0 < (secBlk 0).length := by
          have := hBlkGe2 0 (by omega); simp [blocks] at this; omega
        have hp_first_eq : (segs2D[0]'hne).1 =
            (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[0]'hr_0.1) := by
          rw [hFirstPair, hFirst_0 h0_pos]
        intro a
        obtain ⟨r_a, hr_a_blk, k_a, hk_a, heq_a⟩ := hFlatDecomp blocks a.val (by omega)
        obtain ⟨hr_a, τ_a, hτ_a, hdτ_a, _, _, _, hw1_sd_a, hw2_sd_a, _, _, _, _, _, _, _, _, hHalf_a, _⟩ :=
          hSecBlkS2 r_a (by omega)
        have hka_s : k_a < (secBlk r_a).length := by simpa [blocks] using hk_a
        have hga : segs2D[a.val]'a.isLt = (secBlk r_a)[k_a]'hka_s := by
          rw [hSegsGet]; have := hFlatGet blocks r_a k_a hr_a_blk hk_a
          simpa [heq_a, blocks] using this
        have hmod_a : (r_a + 1) % zs.length = r_a + 1 := Nat.mod_eq_of_lt (by omega)
        have hHitFirst : ∀ p ∈ segment ℝ (qPos u) (segs2D[0]'hne).1 ∩
            segment ℝ (segs2D[a.val]'a.isLt).1 (segs2D[a.val]'a.isLt).2,
            a.val = 0 ∧ p = (segs2D[0]'hne).1 := by
          rintro p ⟨hp_rad, hp_seg⟩
          rw [hp_first_eq] at hp_rad
          rw [hga] at hp_seg
          let N₁_a := nSub (zs[r_a]'hr_a.1) {u, zs[r_a]'hr_a.1, zs[(r_a + 1) % zs.length]'hr_a.2}
          by_cases hka : k_a < N₁_a
          · have hp_sub := ((hHalf_a ⟨k_a, hka_s⟩).1 hka).1 hp_seg
            obtain ⟨hw_eq, hp_m⟩ := (hRadSpoke τ_0 hτ_0 (by rw [hdτ_0]; simp) _ hw1_sd_0
              τ_a hτ_a (by rw [hdτ_a]; simp) _ hw1_sd_a).2 p ⟨hp_rad, hp_sub⟩
            have hr0 : r_a = 0 := ((hzs_nodup.getElem_inj_iff).mp hw_eq).symm
            have hk0 : k_a = 0 := ((hHalf_a ⟨k_a, hka_s⟩).1 hka).2 (by rw [← hw_eq]; exact hp_m ▸ hp_seg)
            exact ⟨by rw [heq_a, hr0, hOffZero, hk0], hp_first_eq ▸ hp_m⟩
          · have hp_sub := ((hHalf_a ⟨k_a, hka_s⟩).2 (by dsimp [N₁_a] at hka ⊢; omega)).1 hp_seg
            obtain ⟨hw_eq, _⟩ := (hRadSpoke τ_0 hτ_0 (by rw [hdτ_0]; simp) _ hw1_sd_0
              τ_a hτ_a (by rw [hdτ_a]; simp) _ hw2_sd_a).2 p ⟨hp_rad, hp_sub⟩
            have hidx := (hzs_nodup.getElem_inj_iff).mp hw_eq
            omega
        refine ⟨?_, ?_⟩
        · intro _ p hp
          exact Set.mem_singleton_iff.mpr (hHitFirst p hp).2
        · intro ha_pos
          rw [Set.disjoint_left]
          intro p hp1 hp2
          have ha0 := (hHitFirst p ⟨hp1, hp2⟩).1
          omega
      · obtain ⟨hr_L, τ_L, hτ_L, hdτ_L, _, _, _, _, hw2_sd_L, _, _, _, hLast_L, _⟩ :=
          hSecBlkS2 (num_sec - 1) (by omega)
        have hL_pos : 0 < (secBlk (num_sec - 1)).length := by
          have := hBlkGe2 (num_sec - 1) (by omega); simp [blocks] at this; omega
        have hp_last_eq : (segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 =
            (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[(num_sec - 1 + 1) % zs.length]'hr_L.2) := by
          rw [hLastPair, hLast_L hL_pos]
        have hmod_L : (num_sec - 1 + 1) % zs.length = zs.length - 1 := by
          rw [show num_sec - 1 + 1 = zs.length - 1 by omega]
          exact Nat.mod_eq_of_lt (by omega)
        intro a
        obtain ⟨r_a, hr_a_blk, k_a, hk_a, heq_a⟩ := hFlatDecomp blocks a.val (by omega)
        obtain ⟨hr_a, τ_a, hτ_a, hdτ_a, _, _, _, hw1_sd_a, hw2_sd_a, _, _, _, _, _, _, _, _, hHalf_a, _⟩ :=
          hSecBlkS2 r_a (by omega)
        have hka_s : k_a < (secBlk r_a).length := by simpa [blocks] using hk_a
        have hga : segs2D[a.val]'a.isLt = (secBlk r_a)[k_a]'hka_s := by
          rw [hSegsGet]; have := hFlatGet blocks r_a k_a hr_a_blk hk_a
          simpa [heq_a, blocks] using this
        have hmod_a : (r_a + 1) % zs.length = r_a + 1 := Nat.mod_eq_of_lt (by omega)
        have hHitLast : ∀ p ∈ segment ℝ (segs2D[a.val]'a.isLt).1 (segs2D[a.val]'a.isLt).2 ∩
            segment ℝ (segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 (qPos u),
            a.val + 1 = segs2D.length ∧
            p = (segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 := by
          rintro p ⟨hp_seg, hp_rad⟩
          rw [hp_last_eq, segment_symm ℝ (_ + _) (qPos u)] at hp_rad
          rw [hga] at hp_seg
          let N₁_a := nSub (zs[r_a]'hr_a.1) {u, zs[r_a]'hr_a.1, zs[(r_a + 1) % zs.length]'hr_a.2}
          by_cases hka : k_a < N₁_a
          · have hp_sub := ((hHalf_a ⟨k_a, hka_s⟩).1 hka).1 hp_seg
            obtain ⟨hw_eq, _⟩ := (hRadSpoke τ_L hτ_L (by rw [hdτ_L]; simp) _ hw2_sd_L
              τ_a hτ_a (by rw [hdτ_a]; simp) _ hw1_sd_a).2 p ⟨hp_rad, hp_sub⟩
            have hidx := (hzs_nodup.getElem_inj_iff).mp hw_eq
            omega
          · have hp_sub := ((hHalf_a ⟨k_a, hka_s⟩).2 (by dsimp [N₁_a] at hka ⊢; omega)).1 hp_seg
            obtain ⟨hw_eq, hp_m⟩ := (hRadSpoke τ_L hτ_L (by rw [hdτ_L]; simp) _ hw2_sd_L
              τ_a hτ_a (by rw [hdτ_a]; simp) _ hw2_sd_a).2 p ⟨hp_rad, hp_sub⟩
            have hidx := (hzs_nodup.getElem_inj_iff).mp hw_eq
            have hra_last : r_a = num_sec - 1 := by omega
            have hka_end : k_a + 1 = (secBlk r_a).length :=
              ((hHalf_a ⟨k_a, hka_s⟩).2 (by dsimp [N₁_a] at hka ⊢; omega)).2 (by rw [← hw_eq]; exact hp_m ▸ hp_seg)
            have hs := hOffSucc blocks r_a hr_a_blk
            have hr1_len : r_a + 1 = blocks.length := by omega
            rw [hr1_len, hOffFull, ← hSegsLenEq] at hs
            have hblka : (blocks[r_a]'hr_a_blk).length = (secBlk r_a).length := by simp [blocks]
            exact ⟨by omega, hp_last_eq ▸ hp_m⟩
        refine ⟨?_, ?_⟩
        · intro _ p hp
          exact Set.mem_singleton_iff.mpr (hHitLast p hp).2
        · intro ha_lt
          rw [Set.disjoint_left]
          intro p hp1 hp2
          have ha_end := (hHitLast p ⟨hp1, hp2⟩).1
          omega
  intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData hConf hLink u hu
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSqTri, _, hDVertsIff, hdTriSimp, _, _, _, _, _, hEdgeBdryIff, _⟩ := hConf
  have hFan := hLink.2.1 u hu
  have hS1 := zh_sssp_half_sector_conformity_and_exhaustion K₁.n K₁.isBdryFace DVerts qPos dTris g₁ (dStarVerts u) u hu
    hSqTri hDVertsIff (fun τ hτ => (hdTriSimp τ hτ).2.2) hEdgeBdryIff hFan
  have hTriDistinct : ∀ τ ∈ dTris, τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 := by
    intro τ hτ
    have hDet := hSqTri.1 _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    refine ⟨?_, ?_, ?_⟩ <;> intro hEq <;> rw [hEq] at hDet <;> (dsimp [det2D] at hDet; linarith)
  refine ⟨hS1.2.1, hS1.2.2.1, ?_⟩
  intro nSub hnSub
  exact hS5 K₁.n K₁.isBdryFace qPos dTris (dStarVerts u) u
    hFan.1 (fun h => (hFan.2.2.2.1 h).1) (fun h => (hFan.2.2.2.2 h).1)
    hTriDistinct hS1 nSub hnSub


theorem zh_barycentric_flag_level_set_uniqueness_and_support : ∀ (n : ℕ) (u v : Fin n) (s₂ s₃ : Finset (Fin n)) (α₁ α₂ α₃ : ℝ),
      u ≠ v →
      s₂.card = 3 →
      s₃.card = 4 →
      ({u, v} : Finset (Fin n)) ⊂ s₂ →
      s₂ ⊂ s₃ →
      0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ → α₁ + α₂ + α₃ = 1 →
      let z : Fin n → ℝ :=
        α₁ • simpBarycenter n {u, v} + α₂ • simpBarycenter n s₂ + α₃ • simpBarycenter n s₃
      z ∈ simplexCarrier n s₃ ∧
      (∀ i : Fin n, 0 < z i ↔
        (i ∈ ({u, v} : Finset (Fin n)) ∨ (0 < α₂ ∧ i ∈ s₂) ∨ (0 < α₃ ∧ i ∈ s₃))) ∧
      (∀ i : Fin n, z i ≤ z u) ∧
      (∀ v₀ : Fin n, v₀ ≠ u →
        ((∀ i : Fin n, z i ≤ z v₀) ↔
          (v₀ = v ∨ (α₁ = 0 ∧ (0 < α₂ → v₀ ∈ s₂) ∧ (0 < α₃ → v₀ ∈ s₃))))) ∧
      (∀ f : Finset (Fin n), f.card = 3 →
        (z ∈ simplexCarrier n f ↔
          (α₃ = 0 ∧ ({u, v} : Finset (Fin n)) ⊆ f ∧ (0 < α₂ → s₂ = f)))) ∧
      (∀ (v' : Fin n) (s'₂ s'₃ : Finset (Fin n)) (β₁ β₂ β₃ : ℝ),
        u ≠ v' →
        s'₂.card = 3 →
        s'₃.card = 4 →
        ({u, v'} : Finset (Fin n)) ⊂ s'₂ →
        s'₂ ⊂ s'₃ →
        0 ≤ β₁ → 0 ≤ β₂ → 0 ≤ β₃ → β₁ + β₂ + β₃ = 1 →
        α₁ • simpBarycenter n {u, v} + α₂ • simpBarycenter n s₂ + α₃ • simpBarycenter n s₃ =
          β₁ • simpBarycenter n {u, v'} + β₂ • simpBarycenter n s'₂ + β₃ • simpBarycenter n s'₃ →
        α₁ = β₁ ∧ α₂ = β₂ ∧ α₃ = β₃ ∧
          (0 < α₁ → v = v') ∧ (0 < α₂ → s₂ = s'₂) ∧ (0 < α₃ → s₃ = s'₃)) :=
by
  intro n u v s₂ s₃ α₁ α₂ α₃ huv hs₂_c hs₃_c he_s₂ hs₂_s₃ hα₁ hα₂ hα₃ hα_sum z
  have hFlagEval :
      ∀ (v₁ : Fin n) (t₂ t₃ : Finset (Fin n)) (γ₁ γ₂ γ₃ : ℝ),
        u ≠ v₁ →
        t₂.card = 3 →
        t₃.card = 4 →
        ({u, v₁} : Finset (Fin n)) ⊂ t₂ →
        t₂ ⊂ t₃ →
        0 ≤ γ₁ → 0 ≤ γ₂ → 0 ≤ γ₃ → γ₁ + γ₂ + γ₃ = 1 →
        let e₁ : Finset (Fin n) := {u, v₁}
        let y : Fin n → ℝ :=
          γ₁ • simpBarycenter n e₁ + γ₂ • simpBarycenter n t₂ + γ₃ • simpBarycenter n t₃
        let w₁ : ℝ := γ₁ / 2 + γ₂ / 3 + γ₃ / 4
        let w₂ : ℝ := γ₂ / 3 + γ₃ / 4
        let w₃ : ℝ := γ₃ / 4
        e₁.card = 2 ∧
        (∀ i : Fin n, i ∈ e₁ → y i = w₁) ∧
        (∀ i : Fin n, i ∉ e₁ → i ∈ t₂ → y i = w₂) ∧
        (∀ i : Fin n, i ∉ t₂ → i ∈ t₃ → y i = w₃) ∧
        (∀ i : Fin n, i ∉ t₃ → y i = 0) ∧
        0 ≤ w₃ ∧ w₃ ≤ w₂ ∧ w₂ ≤ w₁ ∧ (1 / 4 : ℝ) ≤ w₁ ∧
        (∀ i : Fin n, i ∈ t₂ → w₂ ≤ y i) ∧
        (∀ i : Fin n, i ∈ t₃ → w₃ ≤ y i) ∧
        (∀ i : Fin n, w₂ < y i → i ∈ e₁) ∧
        (∀ i : Fin n, w₃ < y i → i ∈ t₂) ∧
        (∀ i : Fin n, 0 < y i → i ∈ t₃) := by
    intro v₁ t₂ t₃ γ₁ γ₂ γ₃ huv₁ ht₂_c ht₃_c he_t₂ ht₂_t₃ hγ₁ hγ₂ hγ₃ hγ_sum e₁ y w₁ w₂ w₃
    have he_sub₂ : e₁ ⊆ t₂ := he_t₂.1
    have ht₂_sub₃ : t₂ ⊆ t₃ := ht₂_t₃.1
    have he_sub₃ : e₁ ⊆ t₃ := he_sub₂.trans ht₂_sub₃
    have he₁_c : e₁.card = 2 := Finset.card_pair huv₁
    have hy_eval : ∀ i : Fin n,
        y i = γ₁ * (if i ∈ e₁ then (1 : ℝ) / 2 else 0) +
              γ₂ * (if i ∈ t₂ then (1 : ℝ) / 3 else 0) +
              γ₃ * (if i ∈ t₃ then (1 : ℝ) / 4 else 0) := by
      intro i
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        he₁_c, ht₂_c, ht₃_c, Nat.cast_ofNat]
    have hs1 : ∀ i : Fin n, i ∈ e₁ → y i = w₁ := by
      intro i hi_e
      have hi_t₂ : i ∈ t₂ := he_sub₂ hi_e
      have hi_t₃ : i ∈ t₃ := he_sub₃ hi_e
      rw [hy_eval i]
      simp only [hi_e, hi_t₂, hi_t₃, ↓reduceIte, w₁]
      ring
    have hs2 : ∀ i : Fin n, i ∉ e₁ → i ∈ t₂ → y i = w₂ := by
      intro i hi_ne hi_t₂
      have hi_t₃ : i ∈ t₃ := ht₂_sub₃ hi_t₂
      rw [hy_eval i]
      simp only [hi_ne, hi_t₂, hi_t₃, ↓reduceIte, w₂]
      ring
    have hs3 : ∀ i : Fin n, i ∉ t₂ → i ∈ t₃ → y i = w₃ := by
      intro i hi_nt₂ hi_t₃
      have hi_ne : i ∉ e₁ := fun h => hi_nt₂ (he_sub₂ h)
      rw [hy_eval i]
      simp only [hi_ne, hi_nt₂, hi_t₃, ↓reduceIte, w₃]
      ring
    have hs4 : ∀ i : Fin n, i ∉ t₃ → y i = 0 := by
      intro i hi_nt₃
      have hi_nt₂ : i ∉ t₂ := fun h => hi_nt₃ (ht₂_sub₃ h)
      have hi_ne : i ∉ e₁ := fun h => hi_nt₂ (he_sub₂ h)
      rw [hy_eval i]
      simp only [hi_ne, hi_nt₂, hi_nt₃, ↓reduceIte]
      ring
    have hw₃_nn : 0 ≤ w₃ := by dsimp only [w₃]; linarith
    have hw₃₂ : w₃ ≤ w₂ := by dsimp only [w₂, w₃]; linarith
    have hw₂₁ : w₂ ≤ w₁ := by dsimp only [w₁, w₂]; linarith
    have hw₁_lb : (1 / 4 : ℝ) ≤ w₁ := by dsimp only [w₁]; linarith
    have hlb2 : ∀ i : Fin n, i ∈ t₂ → w₂ ≤ y i := by
      intro i hi_t₂
      by_cases hi_e : i ∈ e₁
      · rw [hs1 i hi_e]; exact hw₂₁
      · rw [hs2 i hi_e hi_t₂]
    have hlb3 : ∀ i : Fin n, i ∈ t₃ → w₃ ≤ y i := by
      intro i hi_t₃
      by_cases hi_t₂ : i ∈ t₂
      · exact le_trans hw₃₂ (hlb2 i hi_t₂)
      · rw [hs3 i hi_t₂ hi_t₃]
    have hgt2 : ∀ i : Fin n, w₂ < y i → i ∈ e₁ := by
      intro i hlt
      by_contra hi_ne
      by_cases hi_t₂ : i ∈ t₂
      · rw [hs2 i hi_ne hi_t₂] at hlt; linarith
      · by_cases hi_t₃ : i ∈ t₃
        · rw [hs3 i hi_t₂ hi_t₃] at hlt; linarith
        · rw [hs4 i hi_t₃] at hlt; linarith
    have hgt3 : ∀ i : Fin n, w₃ < y i → i ∈ t₂ := by
      intro i hlt
      by_contra hi_nt₂
      by_cases hi_t₃ : i ∈ t₃
      · rw [hs3 i hi_nt₂ hi_t₃] at hlt; linarith
      · rw [hs4 i hi_t₃] at hlt; linarith
    have hgt0 : ∀ i : Fin n, 0 < y i → i ∈ t₃ := by
      intro i hlt
      by_contra hi_nt₃
      rw [hs4 i hi_nt₃] at hlt; linarith
    exact ⟨he₁_c, hs1, hs2, hs3, hs4, hw₃_nn, hw₃₂, hw₂₁, hw₁_lb, hlb2, hlb3, hgt2, hgt3, hgt0⟩
  have hSumBary : ∀ s : Finset (Fin n), s.Nonempty → ∑ i : Fin n, simpBarycenter n s i = 1 := by
    intro s hs_ne
    have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    unfold simpBarycenter
    rw [← Finset.sum_filter]
    have hfil : Finset.univ.filter (fun i : Fin n => i ∈ s) = s := by
      ext i
      simp
    rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hs_pos)]
  let e : Finset (Fin n) := {u, v}
  let w₁ : ℝ := α₁ / 2 + α₂ / 3 + α₃ / 4
  let w₂ : ℝ := α₂ / 3 + α₃ / 4
  let w₃ : ℝ := α₃ / 4
  obtain ⟨he_c, hz_s1, hz_s2, hz_s3, hz_s4, hw₃_nn, hw₃₂, hw₂₁, hw₁_lb,
      hz_lb2, hz_lb3, hz_gt2, hz_gt3, hz_gt0⟩ :=
    hFlagEval v s₂ s₃ α₁ α₂ α₃ huv hs₂_c hs₃_c he_s₂ hs₂_s₃ hα₁ hα₂ hα₃ hα_sum
  change e.card = 2 at he_c
  change ∀ i : Fin n, i ∈ e → z i = w₁ at hz_s1
  change ∀ i : Fin n, i ∉ e → i ∈ s₂ → z i = w₂ at hz_s2
  change ∀ i : Fin n, i ∉ s₂ → i ∈ s₃ → z i = w₃ at hz_s3
  change ∀ i : Fin n, i ∉ s₃ → z i = 0 at hz_s4
  change 0 ≤ w₃ at hw₃_nn
  change w₃ ≤ w₂ at hw₃₂
  change w₂ ≤ w₁ at hw₂₁
  change (1 / 4 : ℝ) ≤ w₁ at hw₁_lb
  change ∀ i : Fin n, i ∈ s₂ → w₂ ≤ z i at hz_lb2
  change ∀ i : Fin n, i ∈ s₃ → w₃ ≤ z i at hz_lb3
  change ∀ i : Fin n, w₂ < z i → i ∈ e at hz_gt2
  change ∀ i : Fin n, w₃ < z i → i ∈ s₂ at hz_gt3
  change ∀ i : Fin n, 0 < z i → i ∈ s₃ at hz_gt0
  have hConj1 : z ∈ simplexCarrier n s₃ := by
    refine ⟨?_, ?_, hz_s4⟩
    · intro i
      by_cases hi_e : i ∈ e
      · rw [hz_s1 i hi_e]; linarith
      · by_cases hi_s₂ : i ∈ s₂
        · rw [hz_s2 i hi_e hi_s₂]; linarith
        · by_cases hi_s₃ : i ∈ s₃
          · rw [hz_s3 i hi_s₂ hi_s₃]; linarith
          · rw [hz_s4 i hi_s₃]
    · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hSumBary {u, v} ⟨u, by simp⟩,
          hSumBary s₂ (Finset.card_pos.mp (by omega)),
          hSumBary s₃ (Finset.card_pos.mp (by omega))]
      linarith
  have hConj2 : ∀ i : Fin n, 0 < z i ↔
      (i ∈ ({u, v} : Finset (Fin n)) ∨ (0 < α₂ ∧ i ∈ s₂) ∨ (0 < α₃ ∧ i ∈ s₃)) := by
    intro i
    change 0 < z i ↔ (i ∈ e ∨ (0 < α₂ ∧ i ∈ s₂) ∨ (0 < α₃ ∧ i ∈ s₃))
    by_cases hi_e : i ∈ e
    · constructor
      · intro _; exact Or.inl hi_e
      · intro _; rw [hz_s1 i hi_e]; linarith
    · by_cases hi_s₂ : i ∈ s₂
      · have hi_s₃ : i ∈ s₃ := hs₂_s₃.1 hi_s₂
        rw [hz_s2 i hi_e hi_s₂]
        dsimp only [w₂]
        constructor
        · intro hpos
          by_cases hα₂_p : 0 < α₂
          · exact Or.inr (Or.inl ⟨hα₂_p, hi_s₂⟩)
          · exact Or.inr (Or.inr ⟨by linarith, hi_s₃⟩)
        · rintro (h1 | ⟨hα₂_p, _⟩ | ⟨hα₃_p, _⟩)
          · exact absurd h1 hi_e
          · linarith
          · linarith
      · by_cases hi_s₃ : i ∈ s₃
        · rw [hz_s3 i hi_s₂ hi_s₃]
          dsimp only [w₃]
          constructor
          · intro hpos
            exact Or.inr (Or.inr ⟨by linarith, hi_s₃⟩)
          · rintro (h1 | ⟨_, h2⟩ | ⟨hα₃_p, _⟩)
            · exact absurd h1 hi_e
            · exact absurd h2 hi_s₂
            · linarith
        · rw [hz_s4 i hi_s₃]
          constructor
          · intro hpos; linarith
          · rintro (h1 | ⟨_, h2⟩ | ⟨_, h3⟩)
            · exact absurd h1 hi_e
            · exact absurd h2 hi_s₂
            · exact absurd h3 hi_s₃
  have hzu : z u = w₁ := hz_s1 u (by simp [e])
  have hConj3 : ∀ i : Fin n, z i ≤ z u := by
    intro i
    rw [hzu]
    by_cases hi_e : i ∈ e
    · rw [hz_s1 i hi_e]
    · by_cases hi_s₂ : i ∈ s₂
      · rw [hz_s2 i hi_e hi_s₂]; exact hw₂₁
      · by_cases hi_s₃ : i ∈ s₃
        · rw [hz_s3 i hi_s₂ hi_s₃]; linarith
        · rw [hz_s4 i hi_s₃]; linarith
  have hConj4 : ∀ v₀ : Fin n, v₀ ≠ u →
      ((∀ i : Fin n, z i ≤ z v₀) ↔
        (v₀ = v ∨ (α₁ = 0 ∧ (0 < α₂ → v₀ ∈ s₂) ∧ (0 < α₃ → v₀ ∈ s₃)))) := by
    intro v₀ hv₀_u
    have hMax_iff : (∀ i : Fin n, z i ≤ z v₀) ↔ z u ≤ z v₀ :=
      ⟨fun h => h u, fun h i => le_trans (hConj3 i) h⟩
    rw [hMax_iff, hzu]
    by_cases hv₀_v : v₀ = v
    · rw [hv₀_v, hz_s1 v (by simp [e])]
      exact ⟨fun _ => Or.inl rfl, fun _ => le_rfl⟩
    · have hv₀_ne : v₀ ∉ e := by
        simp [e, hv₀_u, hv₀_v]
      by_cases hv₀_s₂ : v₀ ∈ s₂
      · have hv₀_s₃ : v₀ ∈ s₃ := hs₂_s₃.1 hv₀_s₂
        rw [hz_s2 v₀ hv₀_ne hv₀_s₂]
        constructor
        · intro hle
          have hα₁_0 : α₁ = 0 := by dsimp only [w₁, w₂] at hle; linarith
          exact Or.inr ⟨hα₁_0, fun _ => hv₀_s₂, fun _ => hv₀_s₃⟩
        · rintro (h_eq | ⟨hα₁_0, _, _⟩)
          · exact absurd h_eq hv₀_v
          · dsimp only [w₁, w₂]; linarith
      · by_cases hv₀_s₃ : v₀ ∈ s₃
        · rw [hz_s3 v₀ hv₀_s₂ hv₀_s₃]
          constructor
          · intro hle
            have hα₁_0 : α₁ = 0 := by dsimp only [w₁, w₃] at hle; linarith
            have hα₂_0 : α₂ = 0 := by dsimp only [w₁, w₃] at hle; linarith
            exact Or.inr ⟨hα₁_0, fun hα₂_p => absurd hα₂_p (by linarith), fun _ => hv₀_s₃⟩
          · rintro (h_eq | ⟨hα₁_0, h2, _⟩)
            · exact absurd h_eq hv₀_v
            · have hα₂_0 : α₂ = 0 := by
                by_contra hne
                exact hv₀_s₂ (h2 (lt_of_le_of_ne hα₂ (Ne.symm hne)))
              dsimp only [w₁, w₃]; linarith
        · rw [hz_s4 v₀ hv₀_s₃]
          constructor
          · intro hle; linarith
          · rintro (h_eq | ⟨hα₁_0, h2, h3⟩)
            · exact absurd h_eq hv₀_v
            · have hα₂_0 : α₂ = 0 := by
                by_contra hne
                exact hv₀_s₂ (h2 (lt_of_le_of_ne hα₂ (Ne.symm hne)))
              have hα₃_0 : α₃ = 0 := by
                by_contra hne
                exact hv₀_s₃ (h3 (lt_of_le_of_ne hα₃ (Ne.symm hne)))
              linarith
  have hConj5 : ∀ f : Finset (Fin n), f.card = 3 →
      (z ∈ simplexCarrier n f ↔
        (α₃ = 0 ∧ ({u, v} : Finset (Fin n)) ⊆ f ∧ (0 < α₂ → s₂ = f))) := by
    intro f hf_c
    constructor
    · intro hz_f
      have hPosInF : ∀ i : Fin n, 0 < z i → i ∈ f := by
        intro i hpos
        by_contra hnf
        have hz0 : z i = 0 := hz_f.2.2 i hnf
        linarith
      have hα₃_0 : α₃ = 0 := by
        by_contra hne
        have hα₃_p : 0 < α₃ := lt_of_le_of_ne hα₃ (Ne.symm hne)
        have hs₃_sub : s₃ ⊆ f := by
          intro i hi
          exact hPosInF i ((hConj2 i).mpr (Or.inr (Or.inr ⟨hα₃_p, hi⟩)))
        have hcard := Finset.card_le_card hs₃_sub
        omega
      have he_sub_f : ({u, v} : Finset (Fin n)) ⊆ f := by
        intro i hi
        exact hPosInF i ((hConj2 i).mpr (Or.inl hi))
      have hs₂_eq_f : 0 < α₂ → s₂ = f := by
        intro hα₂_p
        have hs₂_sub : s₂ ⊆ f := by
          intro i hi
          exact hPosInF i ((hConj2 i).mpr (Or.inr (Or.inl ⟨hα₂_p, hi⟩)))
        exact Finset.eq_of_subset_of_card_le hs₂_sub (by omega)
      exact ⟨hα₃_0, he_sub_f, hs₂_eq_f⟩
    · rintro ⟨hα₃_0, he_sub_f, hs₂_eq_f⟩
      refine ⟨hConj1.1, hConj1.2.1, ?_⟩
      intro i hi_nf
      by_contra hne
      have hpos : 0 < z i := lt_of_le_of_ne (hConj1.1 i) (Ne.symm hne)
      rcases (hConj2 i).mp hpos with hi_e | ⟨hα₂_p, hi_s₂⟩ | ⟨hα₃_p, _⟩
      · exact hi_nf (he_sub_f hi_e)
      · rw [hs₂_eq_f hα₂_p] at hi_s₂
        exact hi_nf hi_s₂
      · linarith
  have hConj6 : ∀ (v' : Fin n) (s'₂ s'₃ : Finset (Fin n)) (β₁ β₂ β₃ : ℝ),
      u ≠ v' →
      s'₂.card = 3 →
      s'₃.card = 4 →
      ({u, v'} : Finset (Fin n)) ⊂ s'₂ →
      s'₂ ⊂ s'₃ →
      0 ≤ β₁ → 0 ≤ β₂ → 0 ≤ β₃ → β₁ + β₂ + β₃ = 1 →
      α₁ • simpBarycenter n {u, v} + α₂ • simpBarycenter n s₂ + α₃ • simpBarycenter n s₃ =
        β₁ • simpBarycenter n {u, v'} + β₂ • simpBarycenter n s'₂ + β₃ • simpBarycenter n s'₃ →
      α₁ = β₁ ∧ α₂ = β₂ ∧ α₃ = β₃ ∧
        (0 < α₁ → v = v') ∧ (0 < α₂ → s₂ = s'₂) ∧ (0 < α₃ → s₃ = s'₃) := by
    intro v' s'₂ s'₃ β₁ β₂ β₃ huv' hs'₂_c hs'₃_c he'_s'₂ hs'₂_s'₃ hβ₁ hβ₂ hβ₃ hβ_sum hEq
    let e' : Finset (Fin n) := {u, v'}
    let z' : Fin n → ℝ :=
      β₁ • simpBarycenter n e' + β₂ • simpBarycenter n s'₂ + β₃ • simpBarycenter n s'₃
    let w'₁ : ℝ := β₁ / 2 + β₂ / 3 + β₃ / 4
    let w'₂ : ℝ := β₂ / 3 + β₃ / 4
    let w'₃ : ℝ := β₃ / 4
    have hEq_i : ∀ i : Fin n, z i = z' i := congrFun hEq
    obtain ⟨he'_c, hz'_s1, _, _, _, _, _, _, _,
        hz'_lb2, hz'_lb3, hz'_gt2, hz'_gt3, _⟩ :=
      hFlagEval v' s'₂ s'₃ β₁ β₂ β₃ huv' hs'₂_c hs'₃_c he'_s'₂ hs'₂_s'₃ hβ₁ hβ₂ hβ₃ hβ_sum
    change e'.card = 2 at he'_c
    change ∀ i : Fin n, i ∈ e' → z' i = w'₁ at hz'_s1
    change ∀ i : Fin n, i ∈ s'₂ → w'₂ ≤ z' i at hz'_lb2
    change ∀ i : Fin n, i ∈ s'₃ → w'₃ ≤ z' i at hz'_lb3
    change ∀ i : Fin n, w'₂ < z' i → i ∈ e' at hz'_gt2
    change ∀ i : Fin n, w'₃ < z' i → i ∈ s'₂ at hz'_gt3
    have hw₁_eq : w₁ = w'₁ := by
      calc w₁ = z u := hzu.symm
        _ = z' u := hEq_i u
        _ = w'₁ := hz'_s1 u (by simp [e'])
    have hw₂_eq : w₂ = w'₂ := by
      have hnot_lt1 : ¬ (w₂ < w'₂) := by
        intro hlt
        have hsub : s'₂ ⊆ e := by
          intro i hi
          have h1 : w'₂ ≤ z' i := hz'_lb2 i hi
          have h2 : w₂ < z i := by linarith [hEq_i i]
          exact hz_gt2 i h2
        have hcard := Finset.card_le_card hsub
        rw [hs'₂_c, he_c] at hcard
        omega
      have hnot_lt2 : ¬ (w'₂ < w₂) := by
        intro hlt
        have hsub : s₂ ⊆ e' := by
          intro i hi
          have h1 : w₂ ≤ z i := hz_lb2 i hi
          have h2 : w'₂ < z' i := by linarith [hEq_i i]
          exact hz'_gt2 i h2
        have hcard := Finset.card_le_card hsub
        rw [hs₂_c, he'_c] at hcard
        omega
      linarith
    have hw₃_eq : w₃ = w'₃ := by
      have hnot_lt1 : ¬ (w₃ < w'₃) := by
        intro hlt
        have hsub : s'₃ ⊆ s₂ := by
          intro i hi
          have h1 : w'₃ ≤ z' i := hz'_lb3 i hi
          have h2 : w₃ < z i := by linarith [hEq_i i]
          exact hz_gt3 i h2
        have hcard := Finset.card_le_card hsub
        rw [hs'₃_c, hs₂_c] at hcard
        omega
      have hnot_lt2 : ¬ (w'₃ < w₃) := by
        intro hlt
        have hsub : s₃ ⊆ s'₂ := by
          intro i hi
          have h1 : w₃ ≤ z i := hz_lb3 i hi
          have h2 : w'₃ < z' i := by linarith [hEq_i i]
          exact hz'_gt3 i h2
        have hcard := Finset.card_le_card hsub
        rw [hs₃_c, hs'₂_c] at hcard
        omega
      linarith
    have hαβ₃ : α₃ = β₃ := by
      dsimp only [w₃, w'₃] at hw₃_eq
      linarith
    have hαβ₂ : α₂ = β₂ := by
      dsimp only [w₂, w'₂] at hw₂_eq
      linarith
    have hαβ₁ : α₁ = β₁ := by
      dsimp only [w₁, w'₁] at hw₁_eq
      linarith
    refine ⟨hαβ₁, hαβ₂, hαβ₃, ?_, ?_, ?_⟩
    · intro hα₁_p
      have hzv' : z v' = w₁ := by
        calc z v' = z' v' := hEq_i v'
          _ = w'₁ := hz'_s1 v' (by simp [e'])
          _ = w₁ := hw₁_eq.symm
      have hw₂_lt : w₂ < z v' := by
        rw [hzv']
        dsimp only [w₁, w₂]
        linarith
      have hv'_in : v' ∈ e := hz_gt2 v' hw₂_lt
      rcases Finset.mem_insert.mp hv'_in with hv'_u | hv'_v
      · exact absurd hv'_u.symm huv'
      · exact (Finset.mem_singleton.mp hv'_v).symm
    · intro hα₂_p
      have hw₃_lt_w'₂ : w₃ < w'₂ := by
        rw [← hw₂_eq]
        dsimp only [w₂, w₃]
        linarith
      have hsub : s'₂ ⊆ s₂ := by
        intro i hi
        have h1 : w'₂ ≤ z' i := hz'_lb2 i hi
        have h2 : w₃ < z i := by linarith [hEq_i i]
        exact hz_gt3 i h2
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    · intro hα₃_p
      have hw'₃_pos : 0 < w'₃ := by
        rw [← hw₃_eq]
        dsimp only [w₃]
        linarith
      have hsub : s'₃ ⊆ s₃ := by
        intro i hi
        have h1 : w'₃ ≤ z' i := hz'_lb3 i hi
        have h2 : 0 < z i := by linarith [hEq_i i]
        exact hz_gt0 i h2
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6⟩

