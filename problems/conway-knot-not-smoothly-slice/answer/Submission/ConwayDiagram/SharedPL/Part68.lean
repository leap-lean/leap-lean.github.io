import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part67

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ann_fan_and_three_region_conforming_gluing (hWind : WindingEngineSpec)
    (hPoly2D : RelPolyHomeo2DSpec)
    (R₀ : ℝ) (B_k B_k_open : Set (ℝ × ℝ)) (c_k : ℝ × ℝ)
    (fanSegs : List ((ℝ × ℝ) × (ℝ × ℝ))) (P : Fin 3 → List (ℝ × ℝ))
    (hR₀_pos : 0 < R₀)
    (hOpen_Bk : IsOpen B_k_open)
    (hSub_Bk : B_k_open ⊆ B_k)
    (hBk_in_sq : ∀ p ∈ B_k, |p.1| < R₀ ∧ |p.2| < R₀)
    (hFan_det : ∀ s ∈ fanSegs, 0 < det2D (s.1 - c_k) (s.2 - c_k))
    (hFan_pw : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂))
      (fanSegs.map (fun s => (c_k, s.1, s.2))))
    (hFan_cov : (⋃ s ∈ fanSegs, triHull2D (c_k, s.1, s.2)) = B_k)
    (hFan_bdry : ∀ s ∈ fanSegs, triHull2D (c_k, s.1, s.2) \ B_k_open = segment ℝ s.1 s.2)
    (hFan_conf : ∀ t₁ ∈ fanSegs.map (fun s => (c_k, s.1, s.2)),
      ∀ t₂ ∈ fanSegs.map (fun s => (c_k, s.1, s.2)),
        triHull2D t₁ ∩ triHull2D t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}))
    (hSimp : ∀ a : Fin 3, IsSimplePoly2D (P a))
    (hInSq : ∀ a : Fin 3, ∀ v ∈ P a, v ∈ closedSquare2 R₀)
    (hPosWind : ∀ a : Fin 3, ∃ x : ℝ × ℝ, x ∉ polyEdgeSet2D (P a) ∧ wRay (P a) x = 1)
    (hWindSum : ∀ x : ℝ × ℝ,
      (fanSegs.map (fun s => wRay [c_k, s.1, s.2] x)).sum +
        wRay (P 0) x + wRay (P 1) x + wRay (P 2) x = wRay (squareLoop2D R₀) x)
    (hFanInP : ∀ s ∈ fanSegs, ∃ (a : Fin 3) (i : Fin (P a).length),
      segment ℝ s.1 s.2 =
        segment ℝ ((P a)[i.val]'i.isLt)
          ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
    (hOverlap : ∀ a b : Fin 3, a ≠ b →
      ∀ z ∈ polyEdgeSet2D (P a) ∩ polyEdgeSet2D (P b),
        (z ∈ P a ∧ z ∈ P b) ∨
        ∃ (i : Fin (P a).length) (j : Fin (P b).length),
          z ∈ segment ℝ ((P a)[i.val]'i.isLt)
                ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
          segment ℝ ((P a)[i.val]'i.isLt)
              ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ ((P b)[j.val]'j.isLt)
              ((P b)[(j.val + 1) % (P b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) :
    ∃ tris_Ω : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      let fanTris := fanSegs.map (fun s => (c_k, s.1, s.2))
      let fullTris := fanTris ++ tris_Ω
      tris_Ω ≠ [] ∧
      (∀ t ∈ tris_Ω,
        (∃ a : Fin 3, t.1 ∈ P a ∧ t.2.1 ∈ P a ∧ t.2.2 ∈ P a) ∧
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) fullTris ∧
      (⋃ t ∈ tris_Ω, triHull2D t) = closedSquare2 R₀ \ B_k_open ∧
      (⋃ t ∈ fullTris, triHull2D t) = closedSquare2 R₀ ∧
      (∀ t₁ ∈ fullTris, ∀ t₂ ∈ fullTris,
        triHull2D t₁ ∩ triHull2D t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2})) ∧
      (∀ (u v : ℝ × ℝ), u ≠ v →
        (∃ (a : Fin 3) (i : Fin (P a).length),
          segment ℝ u v =
            segment ℝ ((P a)[i.val]'i.isLt)
              ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
        ∃ t ∈ tris_Ω, ({u, v} : Set (ℝ × ℝ)) ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ))) :=
by
  classical
  
  have hGetEq : ∀ (Q : List (ℝ × ℝ)) (a b : ℕ) (ha : a < Q.length) (hb : b < Q.length),
      a = b → Q[a]'ha = Q[b]'hb := by
    intro Q a b ha _ rfl; rfl
  have hModAdd1 : ∀ (m n : ℕ), ((m + 1) % n + 1) % n = (m + 2) % n := by
    intro m n
    rw [Nat.mod_add_mod]
  have hStrictCvx3 : ∀ (α β γ c₁ c₂ c₃ M : ℝ),
      0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
      |c₁| ≤ M → |c₂| ≤ M → |c₃| ≤ M →
      |α * c₁ + β * c₂ + γ * c₃| = M →
      c₂ = c₁ ∧ c₃ = c₁ := by
    clear! hWind hPoly2D R₀ B_k B_k_open c_k fanSegs P
    intro α β γ c₁ c₂ c₃ M hα hβ hγ hsum hc1 hc2 hc3 heq_abs
    rcases abs_le.mp hc1 with ⟨hc1_lo, hc1_hi⟩
    rcases abs_le.mp hc2 with ⟨hc2_lo, hc2_hi⟩
    rcases abs_le.mp hc3 with ⟨hc3_lo, hc3_hi⟩
    rcases eq_or_eq_neg_of_abs_eq heq_abs with hposM | hnegM
    · have hzero : α * (M - c₁) + β * (M - c₂) + γ * (M - c₃) = 0 := by
        calc α * (M - c₁) + β * (M - c₂) + γ * (M - c₃)
            = (α + β + γ) * M - (α * c₁ + β * c₂ + γ * c₃) := by ring
          _ = 1 * M - M := by rw [hsum, hposM]
          _ = 0 := by ring
      have hn1 : 0 ≤ α * (M - c₁) := mul_nonneg (le_of_lt hα) (by linarith)
      have hn2 : 0 ≤ β * (M - c₂) := mul_nonneg (le_of_lt hβ) (by linarith)
      have hn3 : 0 ≤ γ * (M - c₃) := mul_nonneg (le_of_lt hγ) (by linarith)
      have hz1 : M - c₁ = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) hn1)).resolve_left (ne_of_gt hα)
      have hz2 : M - c₂ = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) hn2)).resolve_left (ne_of_gt hβ)
      have hz3 : M - c₃ = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) hn3)).resolve_left (ne_of_gt hγ)
      exact ⟨by linarith, by linarith⟩
    · have hzero : α * (c₁ + M) + β * (c₂ + M) + γ * (c₃ + M) = 0 := by
        calc α * (c₁ + M) + β * (c₂ + M) + γ * (c₃ + M)
            = (α * c₁ + β * c₂ + γ * c₃) + (α + β + γ) * M := by ring
          _ = -M + 1 * M := by rw [hnegM, hsum]
          _ = 0 := by ring
      have hn1 : 0 ≤ α * (c₁ + M) := mul_nonneg (le_of_lt hα) (by linarith)
      have hn2 : 0 ≤ β * (c₂ + M) := mul_nonneg (le_of_lt hβ) (by linarith)
      have hn3 : 0 ≤ γ * (c₃ + M) := mul_nonneg (le_of_lt hγ) (by linarith)
      have hz1 : c₁ + M = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) hn1)).resolve_left (ne_of_gt hα)
      have hz2 : c₂ + M = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) hn2)).resolve_left (ne_of_gt hβ)
      have hz3 : c₃ + M = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) hn3)).resolve_left (ne_of_gt hγ)
      exact ⟨by linarith, by linarith⟩
  have hCard3Sub : ∀ (a b c x y z : ℝ × ℝ),
      a ≠ b → b ≠ c → c ≠ a →
      ({a, b, c} : Set (ℝ × ℝ)) ⊆ {x, y, z} →
      ({x, y, z} : Set (ℝ × ℝ)) ⊆ {a, b, c} := by
    clear! hStrictCvx3 hWind hPoly2D R₀ B_k B_k_open c_k fanSegs P
    intro a b c x y z hab hbc hca hSub w hw
    have ha_in : a ∈ ({x, y, z} : Set (ℝ × ℝ)) := hSub (by simp)
    have hb_in : b ∈ ({x, y, z} : Set (ℝ × ℝ)) := hSub (by simp)
    have hc_in : c ∈ ({x, y, z} : Set (ℝ × ℝ)) := hSub (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_in hb_in hc_in hw ⊢
    rcases ha_in with h1 | h1 | h1 <;>
      rcases hb_in with h2 | h2 | h2 <;>
      rcases hc_in with h3 | h3 | h3
    all_goals
      try (exfalso; exact hab (h1.trans h2.symm))
      try (exfalso; exact hbc (h2.trans h3.symm))
      try (exfalso; exact hca (h3.trans h1.symm))
    all_goals
      rcases hw with rfl | rfl | rfl <;> tauto
  have hSegEnd : ∀ (u v x y : ℝ × ℝ), u ≠ v → segment ℝ u v = segment ℝ x y →
      ({u, v} : Set (ℝ × ℝ)) = {x, y} := by
    clear! hStrictCvx3 hCard3Sub hWind hPoly2D R₀ B_k B_k_open c_k fanSegs P
    intro u v x y huv hEq
    have hu_mem : u ∈ segment ℝ x y := hEq ▸ left_mem_segment ℝ u v
    have hv_mem : v ∈ segment ℝ x y := hEq ▸ right_mem_segment ℝ u v
    have hx_mem : x ∈ segment ℝ u v := hEq.symm ▸ left_mem_segment ℝ x y
    have hy_mem : y ∈ segment ℝ u v := hEq.symm ▸ right_mem_segment ℝ x y
    rw [segment_eq_image] at hu_mem hv_mem hx_mem hy_mem
    rcases hu_mem with ⟨γ, ⟨hγ0, hγ1⟩, hu_eq⟩
    rcases hv_mem with ⟨δ, ⟨hδ0, hδ1⟩, hv_eq⟩
    rcases hx_mem with ⟨α, ⟨hα0, hα1⟩, hx_eq⟩
    rcases hy_mem with ⟨β, ⟨hβ0, hβ1⟩, hy_eq⟩
    have hdiff_ne : v.1 - u.1 ≠ 0 ∨ v.2 - u.2 ≠ 0 := by
      by_contra hnot
      rcases not_or.mp hnot with ⟨h1, h2⟩
      exact huv (Prod.ext (by linarith [not_ne_iff.mp h1]) (by linarith [not_ne_iff.mp h2]))
    have hc1 : (1 - γ) * α + γ * β = 0 := by
      have hu1 := congrArg Prod.fst hu_eq
      have hu2 := congrArg Prod.snd hu_eq
      have hx1 := congrArg Prod.fst hx_eq
      have hx2 := congrArg Prod.snd hx_eq
      have hy1 := congrArg Prod.fst hy_eq
      have hy2 := congrArg Prod.snd hy_eq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hu1 hu2 hx1 hx2 hy1 hy2
      rw [← hx1, ← hy1] at hu1
      rw [← hx2, ← hy2] at hu2
      have eq1 : ((1 - γ) * α + γ * β) * (v.1 - u.1) = 0 := by linarith
      have eq2 : ((1 - γ) * α + γ * β) * (v.2 - u.2) = 0 := by linarith
      rcases hdiff_ne with h1 | h2
      · exact (mul_eq_zero.mp eq1).resolve_right h1
      · exact (mul_eq_zero.mp eq2).resolve_right h2
    have hc2 : (1 - δ) * (1 - α) + δ * (1 - β) = 0 := by
      have hv1 := congrArg Prod.fst hv_eq
      have hv2 := congrArg Prod.snd hv_eq
      have hx1 := congrArg Prod.fst hx_eq
      have hx2 := congrArg Prod.snd hx_eq
      have hy1 := congrArg Prod.fst hy_eq
      have hy2 := congrArg Prod.snd hy_eq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hv1 hv2 hx1 hx2 hy1 hy2
      rw [← hx1, ← hy1] at hv1
      rw [← hx2, ← hy2] at hv2
      have eq1 : ((1 - δ) * (1 - α) + δ * (1 - β)) * (v.1 - u.1) = 0 := by linarith
      have eq2 : ((1 - δ) * (1 - α) + δ * (1 - β)) * (v.2 - u.2) = 0 := by linarith
      rcases hdiff_ne with h1 | h2
      · exact (mul_eq_zero.mp eq1).resolve_right h1
      · exact (mul_eq_zero.mp eq2).resolve_right h2
    have hnn1 : 0 ≤ (1 - γ) * α := mul_nonneg (by linarith) hα0
    have hnn2 : 0 ≤ γ * β := mul_nonneg hγ0 hβ0
    have hnn3 : 0 ≤ (1 - δ) * (1 - α) := mul_nonneg (by linarith) (by linarith)
    have hnn4 : 0 ≤ δ * (1 - β) := mul_nonneg hδ0 (by linarith)
    have hz1 : (1 - γ) * α = 0 := by linarith
    have hz2 : γ * β = 0 := by linarith
    have hz3 : (1 - δ) * (1 - α) = 0 := by linarith
    have hz4 : δ * (1 - β) = 0 := by linarith
    by_cases hα : α = 0
    · have hxu : x = u := by rw [← hx_eq, hα]; simp
      have hδ : δ = 1 := by
        rcases mul_eq_zero.mp hz3 with h | h <;> linarith
      have hβ : β = 1 := by
        rw [hδ, one_mul] at hz4
        linarith
      have hyv : y = v := by rw [← hy_eq, hβ]; simp
      rw [hxu, hyv]
    · have hγ : γ = 1 := by
        have h := (mul_eq_zero.mp hz1).resolve_right hα
        linarith
      have hβ : β = 0 := by
        rw [hγ, one_mul] at hz2
        exact hz2
      have hyu : y = u := by rw [← hy_eq, hβ]; simp
      have hδ : δ = 0 := by
        rcases mul_eq_zero.mp hz4 with h | h <;> linarith
      have hα_one : α = 1 := by
        rw [hδ] at hz3
        linarith
      have hxv : x = v := by rw [← hx_eq, hα_one]; simp
      rw [hxv, hyu, Set.pair_comm]
  have hMemTriHull : ∀ (p₁ p₂ p₃ z : ℝ × ℝ),
      z ∈ triHull2D (p₁, p₂, p₃) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • p₁ + β • p₂ + γ • p₃ = z := by
    clear! hStrictCvx3 hCard3Sub hSegEnd hWind hPoly2D R₀ B_k B_k_open c_k fanSegs P
    intro p₁ p₂ p₃ z
    constructor
    · intro hz
      let S : Set (ℝ × ℝ) := {w | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        α • p₁ + β • p₂ + γ • p₃ = w}
      have hSub : ({p₁, p₂, p₃} : Set (ℝ × ℝ)) ⊆ S := by
        rintro w (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConv : Convex ℝ S := by
        rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩
               y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          by positivity, by positivity, by positivity, ?_, ?_⟩
        · calc a * α₁ + b * α₂ + (a * β₁ + b * β₂) + (a * γ₁ + b * γ₂)
              = a * (α₁ + β₁ + γ₁) + b * (α₂ + β₂ + γ₂) := by ring
            _ = 1 := by rw [hs₁, hs₂, mul_one, mul_one, hab]
        · ext <;> simp [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact convexHull_min hSub hConv hz
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hp1 : p₁ ∈ triHull2D (p₁, p₂, p₃) := subset_convexHull ℝ _ (by simp)
      have hp2 : p₂ ∈ triHull2D (p₁, p₂, p₃) := subset_convexHull ℝ _ (by simp)
      have hp3 : p₃ ∈ triHull2D (p₁, p₂, p₃) := subset_convexHull ℝ _ (by simp)
      have hConvH : Convex ℝ (triHull2D (p₁, p₂, p₃)) := convex_convexHull ℝ _
      by_cases hbg : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        rw [hα1, hβ0, hγ0]
        simpa using hp1
      · have hbg_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbg)
        have hbg_ne : β + γ ≠ 0 := ne_of_gt hbg_pos
        let q := (β / (β + γ)) • p₂ + (γ / (β + γ)) • p₃
        have hq : q ∈ triHull2D (p₁, p₂, p₃) :=
          hConvH hp2 hp3 (div_nonneg hβ (le_of_lt hbg_pos))
            (div_nonneg hγ (le_of_lt hbg_pos)) (by field_simp [hbg_ne])
        have heq : α • p₁ + β • p₂ + γ • p₃ = α • p₁ + (β + γ) • q := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbg_ne,
            mul_div_cancel₀ _ hbg_ne, add_assoc]
        rw [heq]
        exact hConvH hp1 hq hα (le_of_lt hbg_pos) (by linarith)
  have hBaryUniq : ∀ (p₁ p₂ p₃ : ℝ × ℝ), det2D (p₂ - p₁) (p₃ - p₁) ≠ 0 →
      ∀ (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ),
        α₁ + β₁ + γ₁ = 1 → α₂ + β₂ + γ₂ = 1 →
        α₁ • p₁ + β₁ • p₂ + γ₁ • p₃ = α₂ • p₁ + β₂ • p₂ + γ₂ • p₃ →
        α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
    clear! hStrictCvx3 hCard3Sub hSegEnd hMemTriHull hWind hPoly2D R₀ B_k B_k_open c_k fanSegs P
    intro p₁ p₂ p₃ hdet α₁ β₁ γ₁ α₂ β₂ γ₂ hs1 hs2 heq
    have hα1 : α₁ = 1 - β₁ - γ₁ := by linarith
    have hα2 : α₂ = 1 - β₂ - γ₂ := by linarith
    let z := α₁ • p₁ + β₁ • p₂ + γ₁ • p₃
    have hdet_β1 : det2D (z - p₁) (p₃ - p₁) = β₁ * det2D (p₂ - p₁) (p₃ - p₁) := by
      dsimp only [z, det2D]
      rw [hα1]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hdet_β2 : det2D (z - p₁) (p₃ - p₁) = β₂ * det2D (p₂ - p₁) (p₃ - p₁) := by
      dsimp only [z]
      rw [heq, hα2]
      dsimp only [det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hβ_eq : β₁ = β₂ := by
      have hmul : (β₁ - β₂) * det2D (p₂ - p₁) (p₃ - p₁) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet)
    have hdet_γ1 : det2D (p₂ - p₁) (z - p₁) = γ₁ * det2D (p₂ - p₁) (p₃ - p₁) := by
      dsimp only [z, det2D]
      rw [hα1]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hdet_γ2 : det2D (p₂ - p₁) (z - p₁) = γ₂ * det2D (p₂ - p₁) (p₃ - p₁) := by
      dsimp only [z]
      rw [heq, hα2]
      dsimp only [det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hγ_eq : γ₁ = γ₂ := by
      have hmul : (γ₁ - γ₂) * det2D (p₂ - p₁) (p₃ - p₁) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet)
    exact ⟨by linarith, hβ_eq, hγ_eq⟩
  have hPosBaryInInt : ∀ (p₁ p₂ p₃ : ℝ × ℝ), 0 < det2D (p₂ - p₁) (p₃ - p₁) →
      ∀ (α β γ : ℝ), 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
      α • p₁ + β • p₂ + γ • p₃ ∈ triInt2D (p₁, p₂, p₃) := by
    intro p₁ p₂ p₃ hdet_pos α β γ hα hβ hγ hsum
    have hdet : det2D (p₂ - p₁) (p₃ - p₁) ≠ 0 := ne_of_gt hdet_pos
    refine ⟨(hMemTriHull p₁ p₂ p₃ _).mpr
      ⟨α, β, γ, le_of_lt hα, le_of_lt hβ, le_of_lt hγ, hsum, rfl⟩, ?_⟩
    rintro ((h12 | h23) | h31)
    · rw [segment_eq_image] at h12
      rcases h12 with ⟨s, _, hs_eq⟩
      have heq : α • p₁ + β • p₂ + γ • p₃ = (1 - s) • p₁ + s • p₂ + (0 : ℝ) • p₃ := by
        simpa using hs_eq.symm
      have h := hBaryUniq p₁ p₂ p₃ hdet α β γ (1 - s) s 0 hsum (by ring) heq
      linarith [h.2.2]
    · rw [segment_eq_image] at h23
      rcases h23 with ⟨s, _, hs_eq⟩
      have heq : α • p₁ + β • p₂ + γ • p₃ = (0 : ℝ) • p₁ + (1 - s) • p₂ + s • p₃ := by
        simpa using hs_eq.symm
      have h := hBaryUniq p₁ p₂ p₃ hdet α β γ 0 (1 - s) s hsum (by ring) heq
      linarith [h.1]
    · rw [segment_eq_image] at h31
      rcases h31 with ⟨s, _, hs_eq⟩
      have heq : α • p₁ + β • p₂ + γ • p₃ = s • p₁ + (0 : ℝ) • p₂ + (1 - s) • p₃ := by
        rw [← hs_eq]
        dsimp only
        rw [zero_smul, add_zero, add_comm]
      have h := hBaryUniq p₁ p₂ p₃ hdet α β γ s 0 (1 - s) hsum (by ring) heq
      linarith [h.2.1]
  have hIntPosBary : ∀ (p₁ p₂ p₃ z : ℝ × ℝ), z ∈ triInt2D (p₁, p₂, p₃) →
      ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
        α • p₁ + β • p₂ + γ • p₃ = z := by
    intro p₁ p₂ p₃ z ⟨hz_hull, hz_not_edge⟩
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hz_eq⟩ := (hMemTriHull p₁ p₂ p₃ z).mp hz_hull
    have hα_pos : 0 < α := by
      rcases eq_or_lt_of_le hα with rfl | hpos
      · exfalso
        have hz23 : z ∈ segment ℝ p₂ p₃ := by
          rw [segment_eq_image]
          refine ⟨γ, ⟨hγ, by linarith⟩, ?_⟩
          have hβ_eq : β = 1 - γ := by linarith
          rw [← hz_eq, hβ_eq, zero_smul, zero_add]
        exact hz_not_edge (Or.inl (Or.inr hz23))
      · exact hpos
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ with rfl | hpos
      · exfalso
        have hz31 : z ∈ segment ℝ p₃ p₁ := by
          rw [segment_eq_image]
          refine ⟨α, ⟨hα, by linarith⟩, ?_⟩
          have hγ_eq : γ = 1 - α := by linarith
          rw [← hz_eq, hγ_eq, zero_smul, add_zero, add_comm]
        exact hz_not_edge (Or.inr hz31)
      · exact hpos
    have hγ_pos : 0 < γ := by
      rcases eq_or_lt_of_le hγ with rfl | hpos
      · exfalso
        have hz12 : z ∈ segment ℝ p₁ p₂ := by
          rw [segment_eq_image]
          refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
          have hα_eq : α = 1 - β := by linarith
          rw [← hz_eq, hα_eq, zero_smul, add_zero]
        exact hz_not_edge (Or.inl (Or.inl hz12))
      · exact hpos
    exact ⟨α, β, γ, hα_pos, hβ_pos, hγ_pos, hsum, hz_eq⟩
  have hPullToInt : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (z : ℝ × ℝ) (r : ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      z ∈ triHull2D t →
      0 < r →
      ∃ y ∈ Metric.ball z r, y ∈ triInt2D t := by
    rintro ⟨p₁, p₂, p₃⟩ z r hdet hz hr
    dsimp only at hdet
    obtain ⟨α_z, β_z, γ_z, hαz, hβz, hγz, hsum_z, hz_comb⟩ :=
      (hMemTriHull p₁ p₂ p₃ z).mp hz
    let m₀ : ℝ × ℝ := (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂ + (1 / 3 : ℝ) • p₃
    let lam : ℝ := min (1 / 2) (r / (2 * (‖m₀ - z‖ + 1)))
    have hnorm_den_pos : 0 < 2 * (‖m₀ - z‖ + 1) := by linarith [norm_nonneg (m₀ - z)]
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr hnorm_den_pos)
    have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_le_r : lam ≤ r / (2 * (‖m₀ - z‖ + 1)) := min_le_right _ _
    have h1lam_nn : 0 ≤ 1 - lam := by linarith
    let y₀ : ℝ × ℝ := (1 - lam) • z + lam • m₀
    have hy₀_ball : y₀ ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : y₀ - z = lam • (m₀ - z) := by
        dsimp only [y₀]
        ext <;> simp [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hlam_pos)]
      have hmul := mul_le_mul_of_nonneg_right hlam_le_r (le_of_lt hnorm_den_pos)
      have hne_den : 2 * (‖m₀ - z‖ + 1) ≠ 0 := ne_of_gt hnorm_den_pos
      have h2lam : lam * (2 * (‖m₀ - z‖ + 1)) ≤ r := by
        calc lam * (2 * (‖m₀ - z‖ + 1))
            ≤ (r / (2 * (‖m₀ - z‖ + 1))) * (2 * (‖m₀ - z‖ + 1)) := hmul
          _ = r := div_mul_cancel₀ r hne_den
      have hnn_norm : 0 ≤ ‖m₀ - z‖ := norm_nonneg _
      have hextra : 0 < lam * (‖m₀ - z‖ + 2) := mul_pos hlam_pos (by linarith)
      have hsplit : lam * ‖m₀ - z‖ + lam * (‖m₀ - z‖ + 2) = lam * (2 * (‖m₀ - z‖ + 1)) := by ring
      linarith
    let α₀ := (1 - lam) * α_z + lam / 3
    let β₀ := (1 - lam) * β_z + lam / 3
    let γ₀ := (1 - lam) * γ_z + lam / 3
    have hα₀ : 0 < α₀ :=
      add_pos_of_nonneg_of_pos (mul_nonneg h1lam_nn hαz) (div_pos hlam_pos (by norm_num))
    have hβ₀ : 0 < β₀ :=
      add_pos_of_nonneg_of_pos (mul_nonneg h1lam_nn hβz) (div_pos hlam_pos (by norm_num))
    have hγ₀ : 0 < γ₀ :=
      add_pos_of_nonneg_of_pos (mul_nonneg h1lam_nn hγz) (div_pos hlam_pos (by norm_num))
    have hsum₀ : α₀ + β₀ + γ₀ = 1 := by
      dsimp only [α₀, β₀, γ₀]
      calc (1 - lam) * α_z + lam / 3 + ((1 - lam) * β_z + lam / 3) + ((1 - lam) * γ_z + lam / 3)
          = (1 - lam) * (α_z + β_z + γ_z) + lam := by ring
        _ = (1 - lam) * 1 + lam := by rw [hsum_z]
        _ = 1 := by ring
    have hy₀_comb : α₀ • p₁ + β₀ • p₂ + γ₀ • p₃ = y₀ := by
      dsimp only [y₀, m₀, α₀, β₀, γ₀]
      rw [← hz_comb]
      ext <;> simp [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    refine ⟨y₀, hy₀_ball, ?_⟩
    rw [← hy₀_comb]
    exact hPosBaryInInt p₁ p₂ p₃ hdet α₀ β₀ γ₀ hα₀ hβ₀ hγ₀ hsum₀
  have hConvSq : Convex ℝ (closedSquare2 R₀) := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc |a * x.1 + b * y.1|
          ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
        _ = a * |x.1| + b * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R₀ + b * R₀ := add_le_add (mul_le_mul_of_nonneg_left hx1 ha)
            (mul_le_mul_of_nonneg_left hy1 hb)
        _ = (a + b) * R₀ := by ring
        _ = R₀ := by rw [hab, one_mul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc |a * x.2 + b * y.2|
          ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
        _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R₀ + b * R₀ := add_le_add (mul_le_mul_of_nonneg_left hx2 ha)
            (mul_le_mul_of_nonneg_left hy2 hb)
        _ = (a + b) * R₀ := by ring
        _ = R₀ := by rw [hab, one_mul]
  have hIntInOpenSq : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      t.1 ∈ closedSquare2 R₀ → t.2.1 ∈ closedSquare2 R₀ → t.2.2 ∈ closedSquare2 R₀ →
      ∀ y ∈ triInt2D t, |y.1| < R₀ ∧ |y.2| < R₀ := by
    rintro ⟨p₁, p₂, p₃⟩ hdet ⟨hp1_1, hp1_2⟩ ⟨hp2_1, hp2_2⟩ ⟨hp3_1, hp3_2⟩ y hy
    dsimp only at hdet
    have hy_sq : y ∈ closedSquare2 R₀ := by
      refine convexHull_min ?_ hConvSq hy.1
      rintro w (rfl | rfl | rfl)
      · exact ⟨hp1_1, hp1_2⟩
      · exact ⟨hp2_1, hp2_2⟩
      · exact ⟨hp3_1, hp3_2⟩
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hy_comb⟩ := hIntPosBary p₁ p₂ p₃ y hy
    refine ⟨?_, ?_⟩
    · rcases lt_or_eq_of_le hy_sq.1 with hlt | heq_abs
      · exact hlt
      · exfalso
        have hy1_comb : α * p₁.1 + β * p₂.1 + γ * p₃.1 = y.1 := by
          simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hy_comb
        rw [← hy1_comb] at heq_abs
        obtain ⟨he21, he31⟩ := hStrictCvx3 α β γ p₁.1 p₂.1 p₃.1 R₀ hα hβ hγ hsum
          hp1_1 hp2_1 hp3_1 heq_abs
        simp only [det2D, Prod.fst_sub, Prod.snd_sub, he21, he31, sub_self, zero_mul, mul_zero] at hdet
        linarith
    · rcases lt_or_eq_of_le hy_sq.2 with hlt | heq_abs
      · exact hlt
      · exfalso
        have hy2_comb : α * p₁.2 + β * p₂.2 + γ * p₃.2 = y.2 := by
          simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hy_comb
        rw [← hy2_comb] at heq_abs
        obtain ⟨he21, he31⟩ := hStrictCvx3 α β γ p₁.2 p₂.2 p₃.2 R₀ hα hβ hγ hsum
          hp1_2 hp2_2 hp3_2 heq_abs
        simp only [det2D, Prod.fst_sub, Prod.snd_sub, he21, he31, sub_self, zero_mul, mul_zero] at hdet
        linarith
  have hTriEdgesSubHull : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), triEdges2D t ⊆ triHull2D t := by
    rintro ⟨p₁, p₂, p₃⟩ z ((h12 | h23) | h31)
    · rw [← convexHull_pair] at h12
      exact convexHull_mono (by intro w hw; simp at hw ⊢; tauto) h12
    · rw [← convexHull_pair] at h23
      exact convexHull_mono (by intro w hw; simp at hw ⊢; tauto) h23
    · rw [← convexHull_pair] at h31
      exact convexHull_mono (by intro w hw; simp at hw ⊢; tauto) h31
  have hDetDistinct : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    rintro ⟨p₁, p₂, p₃⟩ hdet
    dsimp only at hdet ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [heq] at hdet
      have hz : det2D (p₂ - p₂) (p₃ - p₂) = 0 := by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    · intro heq; rw [heq] at hdet
      have hz : det2D (p₃ - p₁) (p₃ - p₁) = 0 := by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    · intro heq; rw [heq] at hdet
      have hz : det2D (p₂ - p₁) (p₁ - p₁) = 0 := by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
  have hSimpDistinctEdges : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∀ (i i' : Fin Q.length), i ≠ i' →
      ∀ z : ℝ × ℝ,
        z ∈ segment ℝ (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) →
        z ∈ segment ℝ (Q[i'.val]'i'.isLt)
              (Q[(i'.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) →
        z ∈ ({Q[i.val]'i.isLt,
              Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} : Set (ℝ × ℝ)) ∧
        z ∈ ({Q[i'.val]'i'.isLt,
              Q[(i'.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))} : Set (ℝ × ℝ)) := by
    intro Q hQ i i' hii' z hzi hzi'
    have hval_ne : i.val ≠ i'.val := fun h => hii' (Fin.ext h)
    by_cases h1 : (i.val + 1) % Q.length = i'.val
    · have h2_idx : (i'.val + 1) % Q.length = (i.val + 2) % Q.length := by
        rw [← h1]
        exact hModAdd1 i.val Q.length
      have hseg_eq :
          segment ℝ (Q[i'.val]'i'.isLt)
              (Q[(i'.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) =
            segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        rw [hGetEq Q _ _ _ _ h1.symm, hGetEq Q _ _ _ _ h2_idx]
      have hz_eq : z = Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
        Set.mem_singleton_iff.mp (hQ.2.2.1 i ⟨hzi, hseg_eq ▸ hzi'⟩)
      exact ⟨Or.inr hz_eq, Or.inl (hz_eq.trans (hGetEq Q _ _ _ _ h1))⟩
    · by_cases h2 : (i'.val + 1) % Q.length = i.val
      · have h2_idx : (i.val + 1) % Q.length = (i'.val + 2) % Q.length := by
          rw [← h2]
          exact hModAdd1 i'.val Q.length
        have hseg_eq :
            segment ℝ (Q[i.val]'i.isLt)
                (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ (Q[(i'.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)))
                (Q[(i'.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) := by
          rw [hGetEq Q _ _ _ _ h2.symm, hGetEq Q _ _ _ _ h2_idx]
        have hz_eq : z = Q[(i'.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) :=
          Set.mem_singleton_iff.mp (hQ.2.2.1 i' ⟨hzi', hseg_eq ▸ hzi⟩)
        exact ⟨Or.inl (hz_eq.trans (hGetEq Q _ _ _ _ h2)), Or.inr hz_eq⟩
      · exfalso
        exact Set.disjoint_left.mp (hQ.2.2.2 i i' hval_ne h1 h2) hzi hzi'
  have hSimpVertOnEdge : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∀ (i : Fin Q.length) (z : ℝ × ℝ), z ∈ Q →
        z ∈ segment ℝ (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) →
        z ∈ ({Q[i.val]'i.isLt,
              Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} : Set (ℝ × ℝ)) := by
    intro Q hQ i z hzQ hzi
    obtain ⟨k_val, hk_lt, hQk⟩ := List.mem_iff_getElem.mp hzQ
    let k : Fin Q.length := ⟨k_val, hk_lt⟩
    have hzk : z ∈ segment ℝ (Q[k.val]'k.isLt)
        (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
      dsimp only [k]
      rw [← hQk]
      exact left_mem_segment ℝ _ _
    by_cases hik : i = k
    · subst hik
      exact Or.inl hQk.symm
    · exact (hSimpDistinctEdges Q hQ i k hik z hzi hzk).1
  
  have hRegSpec : ∀ a : Fin 3,
      ∃ tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        PolyTriangulationData (P a) 1 tris ∧
        tris ≠ [] ∧
        (∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
          triHull2D t₁ ∩ triHull2D t₂ =
            convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2})) ∧
        (∀ t ∈ tris, ∀ q ∈ P a, q ∈ triHull2D t → q ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ))) ∧
        (∀ i : Fin (P a).length, ∃ t ∈ tris,
          segment ℝ ((P a)[i.val]'i.isLt)
            ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
            ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
              Set (Set (ℝ × ℝ)))) := by
    intro a
    obtain ⟨ε_a, tris, hPT, hne, hConf, hVertFaith, hEdges⟩ := hPoly2D.1 (P a) (hSimp a)
    obtain ⟨x_a, hx_out, hx_w1⟩ := hPosWind a
    have hw_cases := (hPT.2.2.2.2.1 x_a hx_out).2
    have hε1 : ε_a = 1 := by rcases hPT.1 with rfl | rfl <;> omega
    subst hε1
    exact ⟨tris, hPT, hne, hConf, hVertFaith, hEdges⟩
  choose tris hPT hTrisNe hConf hVertFaith hEdges using hRegSpec
  have hDetPos : ∀ a : Fin 3, ∀ t ∈ tris a, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
    intro a t ht
    have h := (hPT a).2.1 t ht
    simpa using h.2.2.2
  have hWRay01 : ∀ a : Fin 3, ∀ x : ℝ × ℝ, wRay (P a) x = 0 ∨ wRay (P a) x = 1 :=
    fun a x => (hPT a).2.2.2.2.2 rfl x
  have hFanTriSpec : ∀ s ∈ fanSegs,
      (∀ x : ℝ × ℝ, x ∉ triHull2D (c_k, s.1, s.2) → wRay [c_k, s.1, s.2] x = 0) ∧
      (∀ x : ℝ × ℝ, x ∈ triInt2D (c_k, s.1, s.2) → wRay [c_k, s.1, s.2] x = 1) ∧
      (∀ x : ℝ × ℝ, wRay [c_k, s.1, s.2] x = 0 ∨ wRay [c_k, s.1, s.2] x = 1) := by
    intro s hs
    obtain ⟨hOut, hInt, h01⟩ := hWind.2.2.2.2.1 c_k s.1 s.2 1 (Or.inl rfl)
      (by simpa using hFan_det s hs)
    exact ⟨hOut, hInt, h01 rfl⟩
  have hFanListNonneg : ∀ (x : ℝ × ℝ),
      ∀ v ∈ fanSegs.map (fun s => wRay [c_k, s.1, s.2] x), (0 : ℤ) ≤ v := by
    intro x v hv
    rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
    rcases (hFanTriSpec s hs).2.2 x with h0 | h1 <;> omega
  have hFanSumNonneg : ∀ x : ℝ × ℝ, 0 ≤ (fanSegs.map (fun s => wRay [c_k, s.1, s.2] x)).sum :=
    fun x => List.sum_nonneg (hFanListNonneg x)
  have hWindLe : ∀ x : ℝ × ℝ,
      wRay (P 0) x + wRay (P 1) x + wRay (P 2) x ≤ wRay (squareLoop2D R₀) x := by
    intro x
    have hsum := hWindSum x
    have hnn := hFanSumNonneg x
    omega
  let D : Fin 3 → Set (ℝ × ℝ) := fun a => ⋃ t ∈ tris a, triHull2D t
  let tris_Ω : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := tris 0 ++ tris 1 ++ tris 2
  let fanTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fanSegs.map (fun s => (c_k, s.1, s.2))
  let fullTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fanTris ++ tris_Ω
  have hMemTrisΩ : ∀ t, t ∈ tris_Ω ↔ ∃ a : Fin 3, t ∈ tris a := by
    intro t
    simp only [tris_Ω, List.mem_append]
    constructor
    · rintro ((h0 | h1) | h2)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    · rintro ⟨a, ha⟩
      fin_cases a
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr ha)
      · exact Or.inr ha
  
  have hDisjIntEdge : ∀ a : Fin 3, ∀ t ∈ tris a, Disjoint (triInt2D t) (polyEdgeSet2D (P a)) := by
    intro a t ht
    rw [Set.disjoint_left]
    intro z hz_int hz_edge
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hz_edge
    rcases hz_edge with ⟨i, hz_seg⟩
    obtain ⟨t', ht', hseg_mem⟩ := hEdges a i
    have hz_edges' : z ∈ triEdges2D t' := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hseg_mem
      dsimp only [triEdges2D]
      rcases hseg_mem with h | h | h
      · exact Or.inl (Or.inl (h ▸ hz_seg))
      · exact Or.inl (Or.inr (h ▸ hz_seg))
      · exact Or.inr (h ▸ hz_seg)
    have hz_hull' : z ∈ triHull2D t' := hTriEdgesSubHull t' hz_edges'
    have hz_inter : z ∈ convexHull ℝ (({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∩ {t'.1, t'.2.1, t'.2.2}) := by
      rw [← hConf a t ht t' ht']
      exact ⟨hz_int.1, hz_hull'⟩
    by_cases hSubV : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ {t'.1, t'.2.1, t'.2.2}
    · obtain ⟨hne12, hne23, hne31⟩ := hDetDistinct t (hDetPos a t ht)
      have hSubV' : ({t'.1, t'.2.1, t'.2.2} : Set (ℝ × ℝ)) ⊆ {t.1, t.2.1, t.2.2} :=
        hCard3Sub t.1 t.2.1 t.2.2 t'.1 t'.2.1 t'.2.2 hne12 hne23 hne31 hSubV
      have hPairSubEdges : ∀ u ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)),
          ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)), segment ℝ u w ⊆ triEdges2D t := by
        intro u hu w hw x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
        dsimp only [triEdges2D]
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · rw [segment_same] at hx; subst hx; exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
        · exact Or.inl (Or.inl hx)
        · rw [segment_symm] at hx; exact Or.inr hx
        · rw [segment_symm] at hx; exact Or.inl (Or.inl hx)
        · rw [segment_same] at hx; subst hx; exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
        · rw [segment_symm] at hx; exact Or.inl (Or.inr hx)
        · rw [segment_same] at hx; subst hx; exact Or.inr (left_mem_segment ℝ _ _)
      have hz_edges_t : z ∈ triEdges2D t := by
        rcases hz_edges' with (h12 | h23) | h31
        · exact hPairSubEdges t'.1 (hSubV' (by simp)) t'.2.1 (hSubV' (by simp)) h12
        · exact hPairSubEdges t'.2.1 (hSubV' (by simp)) t'.2.2 (hSubV' (by simp)) h23
        · exact hPairSubEdges t'.2.2 (hSubV' (by simp)) t'.1 (hSubV' (by simp)) h31
      exact hz_int.2 hz_edges_t
    · rw [Set.not_subset] at hSubV
      rcases hSubV with ⟨v_out, hv_in_t, hv_not_t'⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_in_t
      rcases hv_in_t with rfl | rfl | rfl
      · have hsub23 : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∩ {t'.1, t'.2.1, t'.2.2} ⊆ {t.2.1, t.2.2} := by
          intro w ⟨hw1, hw2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 ⊢
          rcases hw1 with rfl | h | h
          · exact absurd hw2 hv_not_t'
          · exact Or.inl h
          · exact Or.inr h
        have hz23 : z ∈ segment ℝ t.2.1 t.2.2 := by
          rw [← convexHull_pair]
          exact convexHull_mono hsub23 hz_inter
        exact hz_int.2 (Or.inl (Or.inr hz23))
      · have hsub31 : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∩ {t'.1, t'.2.1, t'.2.2} ⊆ {t.2.2, t.1} := by
          intro w ⟨hw1, hw2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 ⊢
          rcases hw1 with h | rfl | h
          · exact Or.inr h
          · exact absurd hw2 hv_not_t'
          · exact Or.inl h
        have hz31 : z ∈ segment ℝ t.2.2 t.1 := by
          rw [← convexHull_pair]
          exact convexHull_mono hsub31 hz_inter
        exact hz_int.2 (Or.inr hz31)
      · have hsub12 : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∩ {t'.1, t'.2.1, t'.2.2} ⊆ {t.1, t.2.1} := by
          intro w ⟨hw1, hw2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 ⊢
          rcases hw1 with h | h | rfl
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd hw2 hv_not_t'
        have hz12 : z ∈ segment ℝ t.1 t.2.1 := by
          rw [← convexHull_pair]
          exact convexHull_mono hsub12 hz_inter
        exact hz_int.2 (Or.inl (Or.inl hz12))
  have hClosedEdgeSet : ∀ a : Fin 3, IsClosed (polyEdgeSet2D (P a)) := by
    intro a
    unfold polyEdgeSet2D
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [← convexHull_pair]
    exact Set.Finite.isClosed_convexHull (𝕜 := ℝ) (Set.toFinite _)
  
  have hOverlapOneSide : ∀ a b : Fin 3, a ≠ b → ∀ z : ℝ × ℝ,
      z ∈ D a → z ∈ D b → z ∈ polyEdgeSet2D (P a) := by
    intro a b hab z hza hzb
    by_contra hz_not_edge_a
    have hw_za : wRay (P a) z = 1 := ((hPT a).2.2.2.2.1 z hz_not_edge_a).1.mp hza
    obtain ⟨r₀, hr₀_pos, hBallSub⟩ :=
      Metric.isOpen_iff.mp (hClosedEdgeSet a).isOpen_compl z hz_not_edge_a
    have hDisjBall : Disjoint (Metric.ball z r₀) (polyEdgeSet2D (P a)) :=
      Set.disjoint_left.mpr fun w hw hwe => hBallSub hw hwe
    have hw_ball : ∀ w ∈ Metric.ball z r₀, wRay (P a) w = 1 := by
      intro w hw
      have hEq := hWind.2.2.1 (P a) (hSimp a).1 (Metric.ball z r₀)
        (convex_ball z r₀).isPreconnected hDisjBall w hw z (Metric.mem_ball_self hr₀_pos)
      rw [hEq, hw_za]
    simp only [D, Set.mem_iUnion] at hzb
    rcases hzb with ⟨t₀, ht₀, hz_t₀⟩
    obtain ⟨y₀, hy₀_ball, hy₀_int⟩ := hPullToInt t₀ z r₀ (hDetPos b t₀ ht₀) hz_t₀ hr₀_pos
    have hw_ya : wRay (P a) y₀ = 1 := hw_ball y₀ hy₀_ball
    have hy₀_not_edge_b : y₀ ∉ polyEdgeSet2D (P b) :=
      Set.disjoint_left.mp (hDisjIntEdge b t₀ ht₀) hy₀_int
    have hy₀_Db : y₀ ∈ D b := by
      simp only [D, Set.mem_iUnion]
      exact ⟨t₀, ht₀, hy₀_int.1⟩
    have hw_yb : wRay (P b) y₀ = 1 := ((hPT b).2.2.2.2.1 y₀ hy₀_not_edge_b).1.mp hy₀_Db
    obtain ⟨hp1_in, hp2_in, hp3_in, _⟩ := (hPT b).2.1 t₀ ht₀
    obtain ⟨hy₀_x_lt, hy₀_y_lt⟩ := hIntInOpenSq t₀ (hDetPos b t₀ ht₀)
      (hInSq b t₀.1 hp1_in) (hInSq b t₀.2.1 hp2_in) (hInSq b t₀.2.2 hp3_in) y₀ hy₀_int
    have hw_sq_y0 : wRay (squareLoop2D R₀) y₀ = 1 :=
      hWind.2.2.2.2.2 R₀ hR₀_pos y₀ hy₀_x_lt hy₀_y_lt
    have hle_y0 := hWindLe y₀
    rw [hw_sq_y0] at hle_y0
    have hw0_nn : 0 ≤ wRay (P 0) y₀ := by rcases hWRay01 0 y₀ with h | h <;> omega
    have hw1_nn : 0 ≤ wRay (P 1) y₀ := by rcases hWRay01 1 y₀ with h | h <;> omega
    have hw2_nn : 0 ≤ wRay (P 2) y₀ := by rcases hWRay01 2 y₀ with h | h <;> omega
    fin_cases a <;> fin_cases b
    all_goals try exact hab rfl
    all_goals
      dsimp at hw_ya hw_yb
      omega
  have hCrossDisjΩ : ∀ a b : Fin 3, a ≠ b → ∀ t₁ ∈ tris a, ∀ t₂ ∈ tris b,
      Disjoint (triInt2D t₁) (triInt2D t₂) := by
    intro a b hab t₁ ht₁ t₂ ht₂
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hza : z ∈ D a := by simp only [D, Set.mem_iUnion]; exact ⟨t₁, ht₁, hz1.1⟩
    have hzb : z ∈ D b := by simp only [D, Set.mem_iUnion]; exact ⟨t₂, ht₂, hz2.1⟩
    exact Set.disjoint_left.mp (hDisjIntEdge a t₁ ht₁) hz1 (hOverlapOneSide a b hab z hza hzb)
  have hFanHullEdge : ∀ s ∈ fanSegs, ∀ b : Fin 3, ∀ w₀ : ℝ × ℝ,
      w₀ ∈ triHull2D (c_k, s.1, s.2) → w₀ ∈ D b → w₀ ∈ polyEdgeSet2D (P b) := by
    intro s hs b w₀ hw₀_fan hw₀_Db
    by_contra hw₀_not_edge
    have hw_b : wRay (P b) w₀ = 1 := ((hPT b).2.2.2.2.1 w₀ hw₀_not_edge).1.mp hw₀_Db
    obtain ⟨r₀, hr₀_pos, hBallSub⟩ :=
      Metric.isOpen_iff.mp (hClosedEdgeSet b).isOpen_compl w₀ hw₀_not_edge
    have hDisjBall : Disjoint (Metric.ball w₀ r₀) (polyEdgeSet2D (P b)) :=
      Set.disjoint_left.mpr fun w hw hwe => hBallSub hw hwe
    have hw_ball : ∀ w ∈ Metric.ball w₀ r₀, wRay (P b) w = 1 := by
      intro w hw
      have hEq := hWind.2.2.1 (P b) (hSimp b).1 (Metric.ball w₀ r₀)
        (convex_ball w₀ r₀).isPreconnected hDisjBall w hw w₀ (Metric.mem_ball_self hr₀_pos)
      rw [hEq, hw_b]
    obtain ⟨y, hy_ball, hy_int⟩ :=
      hPullToInt (c_k, s.1, s.2) w₀ r₀ (hFan_det s hs) hw₀_fan hr₀_pos
    have hw_yb : wRay (P b) y = 1 := hw_ball y hy_ball
    have hw_fan_y : wRay [c_k, s.1, s.2] y = 1 := (hFanTriSpec s hs).2.1 y hy_int
    have h1_le_sum : 1 ≤ (fanSegs.map (fun s' => wRay [c_k, s'.1, s'.2] y)).sum := by
      rw [← hw_fan_y]
      exact List.single_le_sum (hFanListNonneg y) (wRay [c_k, s.1, s.2] y)
        (List.mem_map.mpr ⟨s, hs, rfl⟩)
    have hy_Bk : y ∈ B_k := by
      rw [← hFan_cov]
      exact Set.mem_iUnion₂.mpr ⟨s, hs, hy_int.1⟩
    obtain ⟨hy_x_lt, hy_y_lt⟩ := hBk_in_sq y hy_Bk
    have hw_sq_y : wRay (squareLoop2D R₀) y = 1 :=
      hWind.2.2.2.2.2 R₀ hR₀_pos y hy_x_lt hy_y_lt
    have hsum_y := hWindSum y
    rw [hw_sq_y] at hsum_y
    have hw0_nn : 0 ≤ wRay (P 0) y := by rcases hWRay01 0 y with h | h <;> omega
    have hw1_nn : 0 ≤ wRay (P 1) y := by rcases hWRay01 1 y with h | h <;> omega
    have hw2_nn : 0 ≤ wRay (P 2) y := by rcases hWRay01 2 y with h | h <;> omega
    fin_cases b
    all_goals
      dsimp at hw_yb
      omega
  have hPairΩ : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris_Ω := by
    dsimp only [tris_Ω]
    rw [List.pairwise_append]
    refine ⟨?_, (hPT 2).2.2.1, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨(hPT 0).2.2.1, (hPT 1).2.2.1, fun t₁ ht₁ t₂ ht₂ =>
        hCrossDisjΩ 0 1 (by decide) t₁ ht₁ t₂ ht₂⟩
    · intro t₁ ht₁ t₂ ht₂
      rw [List.mem_append] at ht₁
      rcases ht₁ with h0 | h1
      · exact hCrossDisjΩ 0 2 (by decide) t₁ h0 t₂ ht₂
      · exact hCrossDisjΩ 1 2 (by decide) t₁ h1 t₂ ht₂
  have hPairFull : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) fullTris := by
    dsimp only [fullTris]
    rw [List.pairwise_append]
    refine ⟨hFan_pw, hPairΩ, ?_⟩
    intro t₁ ht₁ t₂ ht₂
    rcases List.mem_map.mp ht₁ with ⟨s, hs, rfl⟩
    obtain ⟨b, htb⟩ := (hMemTrisΩ t₂).mp ht₂
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hz_Db : z ∈ D b := by simp only [D, Set.mem_iUnion]; exact ⟨t₂, htb, hz2.1⟩
    exact Set.disjoint_left.mp (hDisjIntEdge b t₂ htb) hz2
      (hFanHullEdge s hs b z hz1.1 hz_Db)
  have hNoBkOpen : ∀ b : Fin 3, ∀ t ∈ tris b, ∀ p ∈ triHull2D t, p ∉ B_k_open := by
    intro b t ht p hp hp_open
    obtain ⟨r₁, hr₁_pos, hBallSub⟩ := Metric.isOpen_iff.mp hOpen_Bk p hp_open
    obtain ⟨w₀, hw₀_ball, hw₀_int⟩ := hPullToInt t p r₁ (hDetPos b t ht) hp hr₁_pos
    have hw₀_Bk : w₀ ∈ B_k := hSub_Bk (hBallSub hw₀_ball)
    rw [← hFan_cov] at hw₀_Bk
    rcases Set.mem_iUnion₂.mp hw₀_Bk with ⟨s', hs', hw₀_fan⟩
    have hw₀_Db : w₀ ∈ D b := by simp only [D, Set.mem_iUnion]; exact ⟨t, ht, hw₀_int.1⟩
    exact Set.disjoint_left.mp (hDisjIntEdge b t ht) hw₀_int
      (hFanHullEdge s' hs' b w₀ hw₀_fan hw₀_Db)
  
  let U_Ω : Set (ℝ × ℝ) := ⋃ t ∈ tris_Ω, triHull2D t
  let U_full : Set (ℝ × ℝ) := ⋃ t ∈ fullTris, triHull2D t
  have hUΩ_eq : U_Ω = D 0 ∪ D 1 ∪ D 2 := by
    ext x
    simp only [U_Ω, D, Set.mem_iUnion, Set.mem_union, hMemTrisΩ]
    constructor
    · rintro ⟨t, ⟨a, ht⟩, hx⟩
      fin_cases a
      · exact Or.inl (Or.inl ⟨t, ht, hx⟩)
      · exact Or.inl (Or.inr ⟨t, ht, hx⟩)
      · exact Or.inr ⟨t, ht, hx⟩
    · rintro ((⟨t, ht, hx⟩ | ⟨t, ht, hx⟩) | ⟨t, ht, hx⟩)
      · exact ⟨t, ⟨0, ht⟩, hx⟩
      · exact ⟨t, ⟨1, ht⟩, hx⟩
      · exact ⟨t, ⟨2, ht⟩, hx⟩
  have hUfull_eq : U_full = B_k ∪ U_Ω := by
    ext x
    simp only [U_full, U_Ω, fullTris, fanTris, List.mem_append, List.mem_map,
      Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨t, (⟨s, hs, rfl⟩ | htΩ), hx⟩
      · left
        rw [← hFan_cov]
        exact Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩
      · exact Or.inr ⟨t, htΩ, hx⟩
    · rintro (hxBk | ⟨t, htΩ, hx⟩)
      · rw [← hFan_cov] at hxBk
        rcases Set.mem_iUnion₂.mp hxBk with ⟨s, hs, hx⟩
        exact ⟨(c_k, s.1, s.2), Or.inl ⟨s, hs, rfl⟩, hx⟩
      · exact ⟨t, Or.inr htΩ, hx⟩
  have hUΩ_sub_Sq : U_Ω ⊆ closedSquare2 R₀ := by
    intro x hx
    simp only [U_Ω, Set.mem_iUnion, hMemTrisΩ] at hx
    rcases hx with ⟨t, ⟨a, ht⟩, hx_hull⟩
    obtain ⟨h1, h2, h3, _⟩ := (hPT a).2.1 t ht
    refine convexHull_min ?_ hConvSq hx_hull
    rintro w (rfl | rfl | rfl)
    · exact hInSq a t.1 h1
    · exact hInSq a t.2.1 h2
    · exact hInSq a t.2.2 h3
  have hUfull_sub_Sq : U_full ⊆ closedSquare2 R₀ := by
    rw [hUfull_eq]
    rintro x (hxBk | hxΩ)
    · obtain ⟨h1, h2⟩ := hBk_in_sq x hxBk
      exact ⟨le_of_lt h1, le_of_lt h2⟩
    · exact hUΩ_sub_Sq hxΩ
  have hClosedUfull : IsClosed U_full := by
    refine (List.finite_toSet fullTris).isClosed_biUnion fun t _ => ?_
    exact Set.Finite.isClosed_convexHull (𝕜 := ℝ) (Set.toFinite ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)))
  have hOpenSqSubUfull : {x : ℝ × ℝ | |x.1| < R₀ ∧ |x.2| < R₀} ⊆ U_full := by
    rintro x ⟨hx1, hx2⟩
    rw [hUfull_eq, hUΩ_eq]
    by_cases hxBk : x ∈ B_k
    · exact Or.inl hxBk
    · right
      by_cases he0 : x ∈ polyEdgeSet2D (P 0)
      · exact Or.inl (Or.inl ((hPT 0).2.2.2.1 he0))
      · by_cases he1 : x ∈ polyEdgeSet2D (P 1)
        · exact Or.inl (Or.inr ((hPT 1).2.2.2.1 he1))
        · by_cases he2 : x ∈ polyEdgeSet2D (P 2)
          · exact Or.inr ((hPT 2).2.2.2.1 he2)
          · have hFanSum0 : (fanSegs.map (fun s => wRay [c_k, s.1, s.2] x)).sum = 0 := by
              refine List.sum_eq_zero fun v hv => ?_
              rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
              refine (hFanTriSpec s hs).1 x fun hx_hull => hxBk ?_
              rw [← hFan_cov]
              exact Set.mem_iUnion₂.mpr ⟨s, hs, hx_hull⟩
            have hwSq : wRay (squareLoop2D R₀) x = 1 := hWind.2.2.2.2.2 R₀ hR₀_pos x hx1 hx2
            have hsum := hWindSum x
            rw [hFanSum0, zero_add, hwSq] at hsum
            rcases hWRay01 0 x with hw0 | hw0 <;>
              rcases hWRay01 1 x with hw1 | hw1 <;>
              rcases hWRay01 2 x with hw2 | hw2
            · omega
            · exact Or.inr (((hPT 2).2.2.2.2.1 x he2).1.mpr hw2)
            · exact Or.inl (Or.inr (((hPT 1).2.2.2.2.1 x he1).1.mpr hw1))
            · exact Or.inl (Or.inr (((hPT 1).2.2.2.2.1 x he1).1.mpr hw1))
            · exact Or.inl (Or.inl (((hPT 0).2.2.2.2.1 x he0).1.mpr hw0))
            · exact Or.inl (Or.inl (((hPT 0).2.2.2.2.1 x he0).1.mpr hw0))
            · exact Or.inl (Or.inl (((hPT 0).2.2.2.2.1 x he0).1.mpr hw0))
            · exact Or.inl (Or.inl (((hPT 0).2.2.2.2.1 x he0).1.mpr hw0))
  have hSqSubUfull : closedSquare2 R₀ ⊆ U_full := by
    refine Set.Subset.trans ?_ (closure_minimal hOpenSqSubUfull hClosedUfull)
    intro p ⟨hp1, hp2⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * R₀))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε / (2 * R₀) := min_le_right _ _
    have h1δ_pos : 0 < 1 - δ := by linarith
    let y : ℝ × ℝ := ((1 - δ) * p.1, (1 - δ) * p.2)
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · dsimp only [y]
      rw [abs_mul, abs_of_pos h1δ_pos]
      have hδR : 0 < δ * R₀ := mul_pos hδ_pos hR₀_pos
      calc (1 - δ) * |p.1| ≤ (1 - δ) * R₀ := mul_le_mul_of_nonneg_left hp1 (le_of_lt h1δ_pos)
        _ < R₀ := by linarith
    · dsimp only [y]
      rw [abs_mul, abs_of_pos h1δ_pos]
      have hδR : 0 < δ * R₀ := mul_pos hδ_pos hR₀_pos
      calc (1 - δ) * |p.2| ≤ (1 - δ) * R₀ := mul_le_mul_of_nonneg_left hp2 (le_of_lt h1δ_pos)
        _ < R₀ := by linarith
    · rw [dist_eq_norm, Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, y]
      have h1 : |p.1 - (1 - δ) * p.1| ≤ δ * R₀ := by
        rw [show p.1 - (1 - δ) * p.1 = δ * p.1 by ring, abs_mul, abs_of_pos hδ_pos]
        exact mul_le_mul_of_nonneg_left hp1 (le_of_lt hδ_pos)
      have h2 : |p.2 - (1 - δ) * p.2| ≤ δ * R₀ := by
        rw [show p.2 - (1 - δ) * p.2 = δ * p.2 by ring, abs_mul, abs_of_pos hδ_pos]
        exact mul_le_mul_of_nonneg_left hp2 (le_of_lt hδ_pos)
      have hmax : max (|p.1 - (1 - δ) * p.1|) (|p.2 - (1 - δ) * p.2|) ≤ δ * R₀ := max_le h1 h2
      have hmul : δ * R₀ ≤ ε / 2 := by
        have h := mul_le_mul_of_nonneg_right hδ_le_eps (le_of_lt hR₀_pos)
        have hRne : R₀ ≠ 0 := ne_of_gt hR₀_pos
        calc δ * R₀ ≤ (ε / (2 * R₀)) * R₀ := h
          _ = ε / 2 := by field_simp [hRne]
      linarith
  have hCovFull : U_full = closedSquare2 R₀ := Set.Subset.antisymm hUfull_sub_Sq hSqSubUfull
  have hCovΩ : U_Ω = closedSquare2 R₀ \ B_k_open := by
    apply Set.Subset.antisymm
    · intro p hp
      refine ⟨hUΩ_sub_Sq hp, ?_⟩
      simp only [U_Ω, Set.mem_iUnion, hMemTrisΩ] at hp
      rcases hp with ⟨t, ⟨b, htb⟩, hpt⟩
      exact hNoBkOpen b t htb p hpt
    · rintro p ⟨hp_sq, hp_not_open⟩
      have hp_full : p ∈ B_k ∪ U_Ω := by rwa [← hUfull_eq, hCovFull]
      rcases hp_full with hpBk | hpΩ
      · rw [← hFan_cov] at hpBk
        rcases Set.mem_iUnion₂.mp hpBk with ⟨s, hs, hp_hull⟩
        have hp_seg : p ∈ segment ℝ s.1 s.2 := by
          rw [← hFan_bdry s hs]
          exact ⟨hp_hull, hp_not_open⟩
        obtain ⟨a, i, hseg_eq⟩ := hFanInP s hs
        have hp_edge : p ∈ polyEdgeSet2D (P a) :=
          Set.mem_iUnion.mpr ⟨i, hseg_eq ▸ hp_seg⟩
        have hp_Da : p ∈ D a := (hPT a).2.2.2.1 hp_edge
        rw [hUΩ_eq]
        fin_cases a
        · exact Or.inl (Or.inl hp_Da)
        · exact Or.inl (Or.inr hp_Da)
        · exact Or.inr hp_Da
      · exact hpΩ
  
  have hOpenEdgeForcesVerts : ∀ (c : Fin 3) (r : Fin (P c).length)
      (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (θ : ℝ),
      t ∈ tris c → 0 < θ → θ < 1 →
      let u := (P c)[r.val]'r.isLt
      let v := (P c)[(r.val + 1) % (P c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
      (1 - θ) • u + θ • v ∈ triHull2D t →
      u ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∧ v ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) := by
    intro c r t θ ht hθ0 hθ1 u v hz_t
    have huv : u ≠ v := (hSimp c).2.1 r
    let z := (1 - θ) • u + θ • v
    have hz_seg : z ∈ segment ℝ u v := by
      rw [segment_eq_image]
      exact ⟨θ, ⟨le_of_lt hθ0, le_of_lt hθ1⟩, rfl⟩
    obtain ⟨t', ht', hseg_t'⟩ := hEdges c r
    have hdet' : 0 < det2D (t'.2.1 - t'.1) (t'.2.2 - t'.1) := hDetPos c t' ht'
    have hz_t' : z ∈ triHull2D t' := by
      apply hTriEdgesSubHull t'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hseg_t'
      dsimp only [triEdges2D]
      rcases hseg_t' with h | h | h
      · exact Or.inl (Or.inl (h ▸ hz_seg))
      · exact Or.inl (Or.inr (h ▸ hz_seg))
      · exact Or.inr (h ▸ hz_seg)
    have hThirdVert : ∃ w : ℝ × ℝ,
        ({t'.1, t'.2.1, t'.2.2} : Set (ℝ × ℝ)) = {u, v, w} ∧
        det2D (v - u) (w - u) ≠ 0 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hseg_t'
      rcases hseg_t' with h12 | h23 | h31
      · have hp := hSegEnd u v t'.1 t'.2.1 huv h12
        have hu_mem : u ∈ ({t'.1, t'.2.1} : Set (ℝ × ℝ)) := hp ▸ (by simp)
        have hv_mem : v ∈ ({t'.1, t'.2.1} : Set (ℝ × ℝ)) := hp ▸ (by simp)
        refine ⟨t'.2.2, ?_, ?_⟩
        · ext q
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          have hiff : q = u ∨ q = v ↔ q = t'.1 ∨ q = t'.2.1 := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using Set.ext_iff.mp hp q
          tauto
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_mem hv_mem
          rcases hu_mem with hu1 | hu1 <;> rcases hv_mem with hv1 | hv1
          · exact absurd (hu1.trans hv1.symm) huv
          · rw [hu1, hv1]; exact ne_of_gt hdet'
          · rw [hu1, hv1]; intro h0
            have hneg : det2D (t'.1 - t'.2.1) (t'.2.2 - t'.2.1) =
                -det2D (t'.2.1 - t'.1) (t'.2.2 - t'.1) := by simp [det2D]; ring
            linarith
          · exact absurd (hu1.trans hv1.symm) huv
      · have hp := hSegEnd u v t'.2.1 t'.2.2 huv h23
        have hu_mem : u ∈ ({t'.2.1, t'.2.2} : Set (ℝ × ℝ)) := hp ▸ (by simp)
        have hv_mem : v ∈ ({t'.2.1, t'.2.2} : Set (ℝ × ℝ)) := hp ▸ (by simp)
        refine ⟨t'.1, ?_, ?_⟩
        · ext q
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          have hiff : q = u ∨ q = v ↔ q = t'.2.1 ∨ q = t'.2.2 := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using Set.ext_iff.mp hp q
          tauto
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_mem hv_mem
          rcases hu_mem with hu1 | hu1 <;> rcases hv_mem with hv1 | hv1
          · exact absurd (hu1.trans hv1.symm) huv
          · rw [hu1, hv1]; intro h0
            have hpos : det2D (t'.2.2 - t'.2.1) (t'.1 - t'.2.1) =
                det2D (t'.2.1 - t'.1) (t'.2.2 - t'.1) := by simp [det2D]; ring
            linarith
          · rw [hu1, hv1]; intro h0
            have hneg : det2D (t'.2.1 - t'.2.2) (t'.1 - t'.2.2) =
                -det2D (t'.2.1 - t'.1) (t'.2.2 - t'.1) := by simp [det2D]; ring
            linarith
          · exact absurd (hu1.trans hv1.symm) huv
      · have hp := hSegEnd u v t'.2.2 t'.1 huv h31
        have hu_mem : u ∈ ({t'.2.2, t'.1} : Set (ℝ × ℝ)) := hp ▸ (by simp)
        have hv_mem : v ∈ ({t'.2.2, t'.1} : Set (ℝ × ℝ)) := hp ▸ (by simp)
        refine ⟨t'.2.1, ?_, ?_⟩
        · ext q
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          have hiff : q = u ∨ q = v ↔ q = t'.2.2 ∨ q = t'.1 := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using Set.ext_iff.mp hp q
          tauto
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_mem hv_mem
          rcases hu_mem with hu1 | hu1 <;> rcases hv_mem with hv1 | hv1
          · exact absurd (hu1.trans hv1.symm) huv
          · rw [hu1, hv1]; intro h0
            have hpos : det2D (t'.1 - t'.2.2) (t'.2.1 - t'.2.2) =
                det2D (t'.2.1 - t'.1) (t'.2.2 - t'.1) := by simp [det2D]; ring
            linarith
          · rw [hu1, hv1]; intro h0
            have hneg : det2D (t'.2.2 - t'.1) (t'.2.1 - t'.1) =
                -det2D (t'.2.1 - t'.1) (t'.2.2 - t'.1) := by simp [det2D]; ring
            linarith
          · exact absurd (hu1.trans hv1.symm) huv
    obtain ⟨w, hVt', hdet_uvw⟩ := hThirdVert
    have hz_inter : z ∈ convexHull ℝ (({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∩ {u, v, w}) := by
      rw [← hVt', ← hConf c t ht t' ht']
      exact ⟨hz_t, hz_t'⟩
    have hdet_zu : det2D (v - u) (z - u) = 0 := by
      dsimp only [z, det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨?_, ?_⟩
    · by_contra hu_not
      have hsub_vw : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∩ {u, v, w} ⊆ {v, w} := by
        intro q ⟨hq1, hq2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2 ⊢
        rcases hq2 with rfl | h | h
        · exact absurd hq1 hu_not
        · exact Or.inl h
        · exact Or.inr h
      have hz_vw : z ∈ segment ℝ v w := by
        rw [← convexHull_pair]
        exact convexHull_mono hsub_vw hz_inter
      rw [segment_eq_image] at hz_vw
      rcases hz_vw with ⟨s, _, hs_eq⟩
      have hs_det : det2D (v - u) (z - u) = s * det2D (v - u) (w - u) := by
        rw [← hs_eq]
        dsimp only [det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hs0 : s = 0 := (mul_eq_zero.mp (hs_det.symm.trans hdet_zu)).resolve_right hdet_uvw
      have hzv : z = v := by rw [← hs_eq, hs0]; simp
      dsimp only [z] at hzv
      have h1 : (1 - θ) * (u.1 - v.1) = 0 := by
        have h := congrArg Prod.fst hzv
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h
        linarith
      have h2 : (1 - θ) * (u.2 - v.2) = 0 := by
        have h := congrArg Prod.snd hzv
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h
        linarith
      have h1θ_ne : 1 - θ ≠ 0 := by linarith
      have hx_eq : u.1 = v.1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h1θ_ne)
      have hy_eq : u.2 = v.2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h1θ_ne)
      exact huv (Prod.ext hx_eq hy_eq)
    · by_contra hv_not
      have hsub_uw : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∩ {u, v, w} ⊆ {u, w} := by
        intro q ⟨hq1, hq2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2 ⊢
        rcases hq2 with h | rfl | h
        · exact Or.inl h
        · exact absurd hq1 hv_not
        · exact Or.inr h
      have hz_uw : z ∈ segment ℝ u w := by
        rw [← convexHull_pair]
        exact convexHull_mono hsub_uw hz_inter
      rw [segment_eq_image] at hz_uw
      rcases hz_uw with ⟨s, _, hs_eq⟩
      have hs_det : det2D (v - u) (z - u) = s * det2D (v - u) (w - u) := by
        rw [← hs_eq]
        dsimp only [det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hs0 : s = 0 := (mul_eq_zero.mp (hs_det.symm.trans hdet_zu)).resolve_right hdet_uvw
      have hzu : z = u := by rw [← hs_eq, hs0]; simp
      dsimp only [z] at hzu
      have h1 : θ * (v.1 - u.1) = 0 := by
        have h := congrArg Prod.fst hzu
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h
        linarith
      have h2 : θ * (v.2 - u.2) = 0 := by
        have h := congrArg Prod.snd hzu
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h
        linarith
      have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
      have hx_eq : v.1 = u.1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hθ_ne)
      have hy_eq : v.2 = u.2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hθ_ne)
      exact huv (Prod.ext hx_eq.symm hy_eq.symm)
  have hConfΩ : ∀ t₁ ∈ tris_Ω, ∀ t₂ ∈ tris_Ω,
      triHull2D t₁ ∩ triHull2D t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
    intro t₁ ht₁ t₂ ht₂
    obtain ⟨a, hta⟩ := (hMemTrisΩ t₁).mp ht₁
    obtain ⟨b, htb⟩ := (hMemTrisΩ t₂).mp ht₂
    by_cases hab : a = b
    · subst hab
      exact hConf a t₁ hta t₂ htb
    · apply Set.Subset.antisymm
      · rintro z ⟨hz1, hz2⟩
        have hza : z ∈ D a := by simp only [D, Set.mem_iUnion]; exact ⟨t₁, hta, hz1⟩
        have hzb : z ∈ D b := by simp only [D, Set.mem_iUnion]; exact ⟨t₂, htb, hz2⟩
        have hz_ea := hOverlapOneSide a b hab z hza hzb
        have hz_eb := hOverlapOneSide b a (Ne.symm hab) z hzb hza
        rcases hOverlap a b hab z ⟨hz_ea, hz_eb⟩ with ⟨hza_v, hzb_v⟩ | ⟨i, j, hz_seg, hseg_eq⟩
        · exact subset_convexHull ℝ _ ⟨hVertFaith a t₁ hta z hza_v hz1,
            hVertFaith b t₂ htb z hzb_v hz2⟩
        · set u := (P a)[i.val]'i.isLt
          set v := (P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          set u_b := (P b)[j.val]'j.isLt
          set v_b := (P b)[(j.val + 1) % (P b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
          have huv : u ≠ v := (hSimp a).2.1 i
          have hpair_eq := hSegEnd u v u_b v_b huv hseg_eq
          have hu_Pa : u ∈ P a := List.getElem_mem _
          have hv_Pa : v ∈ P a := List.getElem_mem _
          have hu_Pb : u ∈ P b := by
            have hmem : u ∈ ({u_b, v_b} : Set (ℝ × ℝ)) := hpair_eq ▸ (by simp)
            rcases hmem with h | h <;> rw [h] <;> exact List.getElem_mem _
          have hv_Pb : v ∈ P b := by
            have hmem : v ∈ ({u_b, v_b} : Set (ℝ × ℝ)) := hpair_eq ▸ (by simp)
            rcases hmem with h | h <;> rw [h] <;> exact List.getElem_mem _
          rw [segment_eq_image] at hz_seg
          rcases hz_seg with ⟨θ, ⟨hθ0, hθ1⟩, hz_θ⟩
          dsimp only at hz_θ
          rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
          · have hzu : z = u := by rw [← hz_θ]; simp
            subst hzu
            exact subset_convexHull ℝ _ ⟨hVertFaith a t₁ hta u hu_Pa hz1,
              hVertFaith b t₂ htb u hu_Pb hz2⟩
          · rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
            · have hzv : z = v := by rw [← hz_θ]; simp
              subst hzv
              exact subset_convexHull ℝ _ ⟨hVertFaith a t₁ hta v hv_Pa hz1,
                hVertFaith b t₂ htb v hv_Pb hz2⟩
            · obtain ⟨hu_t1, hv_t1⟩ := hOpenEdgeForcesVerts a i t₁ θ hta hθ_pos hθ_lt1 (hz_θ.symm ▸ hz1)
              have hz_θb : (∃ θ' : ℝ, 0 < θ' ∧ θ' < 1 ∧
                  (1 - θ') • u_b + θ' • v_b = z) := by
                have hub_mem : u_b ∈ ({u, v} : Set (ℝ × ℝ)) := hpair_eq.symm ▸ (by simp)
                have hvb_mem : v_b ∈ ({u, v} : Set (ℝ × ℝ)) := hpair_eq.symm ▸ (by simp)
                have hub_ne : u_b ≠ v_b := (hSimp b).2.1 j
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hub_mem hvb_mem
                rcases hub_mem with heq1 | heq1 <;> rcases hvb_mem with heq2 | heq2
                · exact absurd (heq1.trans heq2.symm) hub_ne
                · exact ⟨θ, hθ_pos, hθ_lt1, by rw [heq1, heq2, hz_θ]⟩
                · refine ⟨1 - θ, by linarith, by linarith, ?_⟩
                  rw [heq1, heq2, sub_sub_cancel, ← hz_θ, add_comm]
                · exact absurd (heq1.trans heq2.symm) hub_ne
              obtain ⟨θ', hθ'0, hθ'1, hz_θ'⟩ := hz_θb
              obtain ⟨hub_t2, hvb_t2⟩ :=
                hOpenEdgeForcesVerts b j t₂ θ' htb hθ'0 hθ'1 (hz_θ'.symm ▸ hz2)
              have huv_sub_t2 : ({u, v} : Set (ℝ × ℝ)) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
                rw [hpair_eq]
                rintro w (rfl | rfl)
                · exact hub_t2
                · exact hvb_t2
              have hz_seg_uv : z ∈ convexHull ℝ ({u, v} : Set (ℝ × ℝ)) := by
                rw [convexHull_pair, segment_eq_image]
                exact ⟨θ, ⟨le_of_lt hθ_pos, le_of_lt hθ_lt1⟩, hz_θ⟩
              refine convexHull_mono ?_ hz_seg_uv
              rintro w (rfl | rfl)
              · exact ⟨hu_t1, huv_sub_t2 (by simp)⟩
              · exact ⟨hv_t1, huv_sub_t2 (by simp)⟩
      · intro z hz
        exact ⟨convexHull_mono Set.inter_subset_left hz,
          convexHull_mono Set.inter_subset_right hz⟩
  have hConfSeam : ∀ s ∈ fanSegs, ∀ b : Fin 3, ∀ t₂ ∈ tris b,
      triHull2D (c_k, s.1, s.2) ∩ triHull2D t₂ =
        convexHull ℝ (({c_k, s.1, s.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
    intro s hs b t₂ ht₂
    apply Set.Subset.antisymm
    · rintro z ⟨hz1, hz2⟩
      have hz_Db : z ∈ D b := by simp only [D, Set.mem_iUnion]; exact ⟨t₂, ht₂, hz2⟩
      have hz_eb : z ∈ polyEdgeSet2D (P b) := hFanHullEdge s hs b z hz1 hz_Db
      have hz_not_open : z ∉ B_k_open := hNoBkOpen b t₂ ht₂ z hz2
      have hz_seg_s : z ∈ segment ℝ s.1 s.2 := by
        rw [← hFan_bdry s hs]
        exact ⟨hz1, hz_not_open⟩
      have hs_ne : s.1 ≠ s.2 := (hDetDistinct (c_k, s.1, s.2) (hFan_det s hs)).2.1
      obtain ⟨a, i, hseg_s⟩ := hFanInP s hs
      set u_a := (P a)[i.val]'i.isLt
      set v_a := (P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      have hpair_sa : ({s.1, s.2} : Set (ℝ × ℝ)) = {u_a, v_a} :=
        hSegEnd s.1 s.2 u_a v_a hs_ne hseg_s
      have hz_seg_ai : z ∈ segment ℝ u_a v_a := hseg_s ▸ hz_seg_s
      have hz_ea : z ∈ polyEdgeSet2D (P a) := Set.mem_iUnion.mpr ⟨i, hz_seg_ai⟩
      have hDichot :
          (z ∈ ({s.1, s.2} : Set (ℝ × ℝ)) ∧ z ∈ P b) ∨
          (∃ j' : Fin (P b).length,
            segment ℝ s.1 s.2 =
              segment ℝ ((P b)[j'.val]'j'.isLt)
                ((P b)[(j'.val + 1) % (P b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt)))) := by
        by_cases hab : a = b
        · subst hab
          exact Or.inr ⟨i, hseg_s⟩
        · rcases hOverlap a b hab z ⟨hz_ea, hz_eb⟩ with ⟨hz_Pa, hz_Pb⟩ | ⟨i', j', hz_seg_ai', hseg_ai'_bj'⟩
          · have hz_uv_a := hSimpVertOnEdge (P a) (hSimp a) i z hz_Pa hz_seg_ai
            rw [← hpair_sa] at hz_uv_a
            exact Or.inl ⟨hz_uv_a, hz_Pb⟩
          · by_cases hii' : i' = i
            · subst hii'
              exact Or.inr ⟨j', hseg_s.trans hseg_ai'_bj'⟩
            · obtain ⟨hz_uv_a, hz_uv_a'⟩ :=
                hSimpDistinctEdges (P a) (hSimp a) i i' (Ne.symm hii') z hz_seg_ai hz_seg_ai'
              rw [← hpair_sa] at hz_uv_a
              have hu_a'_ne : (P a)[i'.val]'i'.isLt ≠
                  (P a)[(i'.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) :=
                (hSimp a).2.1 i'
              have hpair_a'b' := hSegEnd _ _ _ _ hu_a'_ne hseg_ai'_bj'
              rw [hpair_a'b'] at hz_uv_a'
              have hz_Pb : z ∈ P b := by
                rcases hz_uv_a' with h | h <;> rw [h] <;> exact List.getElem_mem _
              exact Or.inl ⟨hz_uv_a, hz_Pb⟩
      rcases hDichot with ⟨hz_s12, hz_Pb⟩ | ⟨j', hseg_sbj'⟩
      · have hz_V1 : z ∈ ({c_k, s.1, s.2} : Set (ℝ × ℝ)) := by
          rcases hz_s12 with h | h <;> simp [h]
        exact subset_convexHull ℝ _ ⟨hz_V1, hVertFaith b t₂ ht₂ z hz_Pb hz2⟩
      · set u_b' := (P b)[j'.val]'j'.isLt
        set v_b' := (P b)[(j'.val + 1) % (P b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt))
        have hpair_sb : ({s.1, s.2} : Set (ℝ × ℝ)) = {u_b', v_b'} :=
          hSegEnd s.1 s.2 u_b' v_b' hs_ne hseg_sbj'
        have hz_seg_bj' : z ∈ segment ℝ u_b' v_b' := hseg_sbj' ▸ hz_seg_s
        rw [segment_eq_image] at hz_seg_bj'
        rcases hz_seg_bj' with ⟨θ', ⟨hθ'0, hθ'1⟩, hz_θ'⟩
        dsimp only at hz_θ'
        rcases eq_or_lt_of_le hθ'0 with rfl | hθ'_pos
        · have hzu : z = u_b' := by rw [← hz_θ']; simp
          subst hzu
          have hu_s12 : u_b' ∈ ({s.1, s.2} : Set (ℝ × ℝ)) := hpair_sb.symm ▸ (by simp)
          have hu_V1 : u_b' ∈ ({c_k, s.1, s.2} : Set (ℝ × ℝ)) := by
            rcases hu_s12 with h | h <;> simp [h]
          exact subset_convexHull ℝ _ ⟨hu_V1, hVertFaith b t₂ ht₂ u_b' (List.getElem_mem _) hz2⟩
        · rcases eq_or_lt_of_le hθ'1 with rfl | hθ'_lt1
          · have hzv : z = v_b' := by rw [← hz_θ']; simp
            subst hzv
            have hv_s12 : v_b' ∈ ({s.1, s.2} : Set (ℝ × ℝ)) := hpair_sb.symm ▸ (by simp)
            have hv_V1 : v_b' ∈ ({c_k, s.1, s.2} : Set (ℝ × ℝ)) := by
              rcases hv_s12 with h | h <;> simp [h]
            exact subset_convexHull ℝ _ ⟨hv_V1, hVertFaith b t₂ ht₂ v_b' (List.getElem_mem _) hz2⟩
          · obtain ⟨hub_t2, hvb_t2⟩ :=
              hOpenEdgeForcesVerts b j' t₂ θ' ht₂ hθ'_pos hθ'_lt1 (hz_θ'.symm ▸ hz2)
            have hs_sub_t2 : ({s.1, s.2} : Set (ℝ × ℝ)) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
              rw [hpair_sb]
              rintro w (rfl | rfl)
              · exact hub_t2
              · exact hvb_t2
            have hz_hull_s : z ∈ convexHull ℝ ({s.1, s.2} : Set (ℝ × ℝ)) := by
              rwa [convexHull_pair]
            refine convexHull_mono ?_ hz_hull_s
            rintro w (rfl | rfl)
            · exact ⟨by simp, hs_sub_t2 (by simp)⟩
            · exact ⟨by simp, hs_sub_t2 (by simp)⟩
    · intro z hz
      exact ⟨convexHull_mono Set.inter_subset_left hz,
        convexHull_mono Set.inter_subset_right hz⟩
  have hConfFull : ∀ t₁ ∈ fullTris, ∀ t₂ ∈ fullTris,
      triHull2D t₁ ∩ triHull2D t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
    intro t₁ ht₁ t₂ ht₂
    rcases List.mem_append.mp ht₁ with ht₁_fan | ht₁_Ω <;>
      rcases List.mem_append.mp ht₂ with ht₂_fan | ht₂_Ω
    · exact hFan_conf t₁ ht₁_fan t₂ ht₂_fan
    · rcases List.mem_map.mp ht₁_fan with ⟨s, hs, rfl⟩
      obtain ⟨b, htb⟩ := (hMemTrisΩ t₂).mp ht₂_Ω
      exact hConfSeam s hs b t₂ htb
    · obtain ⟨b, htb⟩ := (hMemTrisΩ t₁).mp ht₁_Ω
      rcases List.mem_map.mp ht₂_fan with ⟨s, hs, rfl⟩
      rw [Set.inter_comm (triHull2D t₁) (triHull2D (c_k, s.1, s.2)),
          Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) {c_k, s.1, s.2}]
      exact hConfSeam s hs b t₁ htb
    · exact hConfΩ t₁ ht₁_Ω t₂ ht₂_Ω
  
  refine ⟨tris_Ω, ?_, ?_, hPairFull, hCovΩ, hCovFull, hConfFull, ?_⟩
  · exact List.append_ne_nil_of_left_ne_nil
      (List.append_ne_nil_of_left_ne_nil (hTrisNe 0) (tris 1)) (tris 2)
  · intro t ht
    obtain ⟨a, hta⟩ := (hMemTrisΩ t).mp ht
    obtain ⟨h1, h2, h3, _⟩ := (hPT a).2.1 t hta
    exact ⟨⟨a, h1, h2, h3⟩, hDetPos a t hta⟩
  · rintro u v huv ⟨a, i, hseg_uv⟩
    obtain ⟨t, ht, hseg_t⟩ := hEdges a i
    refine ⟨t, (hMemTrisΩ t).mpr ⟨a, ht⟩, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hseg_t
    rcases hseg_t with h | h | h
    · rw [hSegEnd u v t.1 t.2.1 huv (hseg_uv.trans h)]
      intro w hw; simp at hw ⊢; tauto
    · rw [hSegEnd u v t.2.1 t.2.2 huv (hseg_uv.trans h)]
      intro w hw; simp at hw ⊢; tauto
    · rw [hSegEnd u v t.2.2 t.1 huv (hseg_uv.trans h)]
      intro w hw; simp at hw ⊢; tauto


theorem annular_complement_static_2d_mesh : WindingEngineSpec → RelPolyHomeo2DSpec →
    ∀ (R₀ : ℝ) (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ) (β : List (ℝ × ℝ)),
      2 < R₀ →
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      (∀ p ∈ rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      3 ≤ β.length →
      IsSimplePoly2D β →
      (∀ h0 : 0 < β.length, ∀ hL : β.length - 1 < β.length,
        let n_k := (-d_k.2, d_k.1)
        let aR := β[0]'h0
        let aL := β[β.length - 1]'hL
        ((aR.1 - c_k.1) * d_k.1 + (aR.2 - c_k.2) * d_k.2 = ρ_d ∧
          |(aR.1 - c_k.1) * n_k.1 + (aR.2 - c_k.2) * n_k.2| < ρ_n) ∧
        ((aL.1 - c_k.1) * d_k.1 + (aL.2 - c_k.2) * d_k.2 = -ρ_d ∧
          |(aL.1 - c_k.1) * n_k.1 + (aL.2 - c_k.2) * n_k.2| < ρ_n) ∧
        (∀ p ∈ polyChainSet2D β \ {aR, aL},
          |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ p ∉ rotRect2D c_k d_k n_k ρ_d ρ_n)) →
      ∃ (y_L y_R : ℝ) (idxTris_Ω : List (ℕ × ℕ × ℕ)),
        IsIndexedAnnularMesh2D R₀ y_L y_R c_k d_k ρ_d ρ_n β idxTris_Ω :=
by
  intro hWind hPoly2D R₀ c_k d_k ρ_d ρ_n β
    hR₀ hd_unit hρd hρn hBk_sub hβ_len hSimple hβ_props
  classical
  set L : ℕ := β.length
  have h0 : 0 < L := by omega
  have hL : L - 1 < L := by omega
  let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
  let B_k : Set (ℝ × ℝ) := rotRect2D c_k d_k n_k ρ_d ρ_n
  let B_k_open : Set (ℝ × ℝ) := openRotRect2D c_k d_k n_k ρ_d ρ_n
  let aR : ℝ × ℝ := β[0]'h0
  let aL : ℝ × ℝ := β[L - 1]'hL
  let C_mm : ℝ × ℝ := vboxPtDN c_k d_k (-ρ_d) (-ρ_n)
  let C_pm : ℝ × ℝ := vboxPtDN c_k d_k ρ_d (-ρ_n)
  let C_pp : ℝ × ℝ := vboxPtDN c_k d_k ρ_d ρ_n
  let C_mp : ℝ × ℝ := vboxPtDN c_k d_k (-ρ_d) ρ_n
  let B_verts : List (ℝ × ℝ) := [C_mm, C_pm, C_pp, C_mp, c_k]
  let fanSegs : List ((ℝ × ℝ) × (ℝ × ℝ)) := vboxBdrySegs c_k d_k ρ_d ρ_n aL aR
  let fanTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fanSegs.map (fun s => (c_k, s.1, s.2))

  
  obtain ⟨hβ_nodup, hB_nodup, hDisj_β_B, hβ_bound, hB_bound,
      hFan_det, hFan_pw, hFan_cov, hFan_bdry, hFan_conf,
      P_in, Q_out'', k_max,
      hSimp_Pin, hSimp_Qout, hNodup_Qout, hVerts_Pin, hVerts_Qout,
      hPos_Pin, hk_lo, hk_hi, hExt_Qout, hWind_Qout,
      hChainEdges, hFanEdges, hInterface_QPin⟩ :=
    ann_box_fan_and_capped_polygons hWind hPoly2D R₀ c_k d_k ρ_d ρ_n β
      hR₀ hd_unit hρd hρn hBk_sub hβ_len hSimple hβ_props h0 hL

  have hq0 : 0 < Q_out''.length := by linarith [hSimp_Qout.1]
  obtain ⟨hSpread, hX_Qout, hX_Pin, hMinMem, hMaxMem⟩ := hExt_Qout hq0 hk_hi

  have hBound_Pin : ∀ p ∈ P_in, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 := by
    intro p hp
    rcases hVerts_Pin p hp with hpβ | hpB
    · exact hβ_bound p hpβ
    · exact hB_bound p hpB
  have hBound_Qout : ∀ p ∈ Q_out'', |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 := by
    intro p hp
    rcases hVerts_Qout p hp with hpβ | hpB
    · exact hβ_bound p hpβ
    · exact hB_bound p hpB

  
  let y_L : ℝ := (Q_out''[0]'hq0).2
  let y_R : ℝ := (Q_out''[k_max]'hk_hi).2
  have hy_L : |y_L| < R₀ / 2 := (hBound_Qout (Q_out''[0]'hq0) (List.getElem_mem _)).2
  have hy_R : |y_R| < R₀ / 2 := (hBound_Qout (Q_out''[k_max]'hk_hi) (List.getElem_mem _)).2

  obtain ⟨P_bot, P_top, hSimp_Pbot, hSimp_Ptop, hVerts_Pbot, hVerts_Ptop,
      hPos_Pbot, hPos_Ptop, hWind_3reg, hRimEdges, hQoutEdges, hOverlap_3reg⟩ :=
    ann_outer_bridge_polygons_and_four_region_winding hWind R₀ P_in Q_out'' k_max
      hR₀ hSimp_Pin hSimp_Qout hNodup_Qout hBound_Pin hBound_Qout
      hk_lo hq0 hk_hi hSpread hX_Qout hX_Pin hMinMem hMaxMem hInterface_QPin

  
  let S_verts : List (ℝ × ℝ) :=
    [(-R₀, -R₀), (R₀, -R₀), (R₀, y_R), (R₀, R₀), (-R₀, R₀), (-R₀, y_L)]
  let P : Fin 3 → List (ℝ × ℝ) := ![P_in, P_bot, P_top]

  have hOpen_Bk : IsOpen B_k_open := by
    have hEq : B_k_open =
        {p : ℝ × ℝ | |(p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2| < ρ_d} ∩
        {p : ℝ × ℝ | |(p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2| < ρ_n} := rfl
    rw [hEq]
    have hc1 : Continuous (fun p : ℝ × ℝ =>
        |(p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2|) :=
      (((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)).abs
    have hc2 : Continuous (fun p : ℝ × ℝ =>
        |(p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2|) :=
      (((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)).abs
    exact (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)

  have hSub_Bk : B_k_open ⊆ B_k := fun _ hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  have hBk_in_sq : ∀ p ∈ B_k, |p.1| < R₀ ∧ |p.2| < R₀ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hBk_sub p hp
    exact ⟨by linarith, by linarith⟩

  have hSimpP : ∀ a : Fin 3, IsSimplePoly2D (P a) := by
    intro a; fin_cases a
    · exact hSimp_Pin
    · exact hSimp_Pbot
    · exact hSimp_Ptop

  have hS_in_sq : ∀ v ∈ S_verts, v ∈ closedSquare2 R₀ := by
    intro v hv
    have hR0_pos : 0 < R₀ := by linarith
    dsimp only [S_verts] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only; rw [abs_neg, abs_of_pos hR0_pos],
             by dsimp only; rw [abs_neg, abs_of_pos hR0_pos]⟩
    · exact ⟨by dsimp only; rw [abs_of_pos hR0_pos],
             by dsimp only; rw [abs_neg, abs_of_pos hR0_pos]⟩
    · exact ⟨by dsimp only; rw [abs_of_pos hR0_pos], by dsimp only; linarith⟩
    · exact ⟨by dsimp only; rw [abs_of_pos hR0_pos],
             by dsimp only; rw [abs_of_pos hR0_pos]⟩
    · exact ⟨by dsimp only; rw [abs_neg, abs_of_pos hR0_pos],
             by dsimp only; rw [abs_of_pos hR0_pos]⟩
    · exact ⟨by dsimp only; rw [abs_neg, abs_of_pos hR0_pos], by dsimp only; linarith⟩

  have hInSqP : ∀ a : Fin 3, ∀ v ∈ P a, v ∈ closedSquare2 R₀ := by
    intro a v hv
    fin_cases a
    · obtain ⟨h1, h2⟩ := hBound_Pin v hv
      exact ⟨by linarith, by linarith⟩
    · rcases hVerts_Pbot v hv with hvQ | hvS
      · obtain ⟨h1, h2⟩ := hBound_Qout v hvQ
        exact ⟨by linarith, by linarith⟩
      · exact hS_in_sq v hvS
    · rcases hVerts_Ptop v hv with hvQ | hvS
      · obtain ⟨h1, h2⟩ := hBound_Qout v hvQ
        exact ⟨by linarith, by linarith⟩
      · exact hS_in_sq v hvS

  have hPosWindP : ∀ a : Fin 3, ∃ x : ℝ × ℝ, x ∉ polyEdgeSet2D (P a) ∧ wRay (P a) x = 1 := by
    intro a; fin_cases a
    · exact hPos_Pin
    · exact hPos_Pbot
    · exact hPos_Ptop

  have hWindSum4 : ∀ x : ℝ × ℝ,
      (fanSegs.map (fun s => wRay [c_k, s.1, s.2] x)).sum +
        wRay (P 0) x + wRay (P 1) x + wRay (P 2) x = wRay (squareLoop2D R₀) x := by
    intro x
    have h1 := hWind_Qout x
    have h2 := hWind_3reg x
    dsimp only [fanSegs, aL, aR, L, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2 ⊢
    change (List.map (fun s => wRay [c_k, s.1, s.2] x)
        (vboxBdrySegs c_k d_k ρ_d ρ_n (β[β.length - 1]'hL) (β[0]'h0))).sum +
      wRay P_in x + wRay P_bot x + wRay P_top x = wRay (squareLoop2D R₀) x
    omega

  have hFanInP : ∀ s ∈ fanSegs, ∃ (a : Fin 3) (i : Fin (P a).length),
      segment ℝ s.1 s.2 =
        segment ℝ ((P a)[i.val]'i.isLt)
          ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
    intro s hs
    rcases hFanEdges s hs with ⟨m, hm⟩ | ⟨r, hr⟩
    · exact ⟨0, m, hm⟩
    · rcases hQoutEdges r with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨1, m, hr.trans hm⟩
      · exact ⟨2, m, hr.trans hm⟩

  obtain ⟨tris_Ω_geom, hTrisΩ_ne, hTrisΩ_verts_det, hFull_pw,
      hCov_Ω, hCov_full, hFull_conf, hUnsplitEdge⟩ :=
    ann_fan_and_three_region_conforming_gluing hWind hPoly2D R₀ B_k B_k_open c_k fanSegs P
      (by linarith) hOpen_Bk hSub_Bk hBk_in_sq hFan_det hFan_pw hFan_cov hFan_bdry hFan_conf
      hSimpP hInSqP hPosWindP hWindSum4 hFanInP hOverlap_3reg

  
  let tail : List (ℝ × ℝ) := annFixedTail2D R₀ y_L y_R c_k d_k ρ_d ρ_n
  let V : List (ℝ × ℝ) := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β
  have hTailEq : tail = B_verts ++ S_verts := rfl
  have hVEq : V = (β ++ B_verts) ++ S_verts := by
    change β ++ tail = (β ++ B_verts) ++ S_verts
    rw [hTailEq, List.append_assoc]

  have hβB_nodup : (β ++ B_verts).Nodup :=
    List.nodup_append.mpr ⟨hβ_nodup, hB_nodup, hDisj_β_B⟩

  have hS_nodup : S_verts.Nodup := by
    rcases abs_lt.mp hy_L with ⟨hyL1, hyL2⟩
    rcases abs_lt.mp hy_R with ⟨hyR1, hyR2⟩
    dsimp only [S_verts]
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> linarith
    · rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
      · rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
        · rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
          · rw [List.nodup_cons]
            refine ⟨?_, List.nodup_singleton _⟩
            simp only [List.mem_singleton, Prod.mk.injEq]
            rintro ⟨_, h⟩; linarith

  have hDisj_βB_S : ∀ p ∈ β ++ B_verts, ∀ q ∈ S_verts, p ≠ q := by
    intro p hp q hq heq
    have hp1 : |p.1| < R₀ / 2 := by
      rcases List.mem_append.mp hp with hpβ | hpB
      · exact (hβ_bound p hpβ).1
      · exact (hB_bound p hpB).1
    subst heq
    have hR0_pos : 0 < R₀ := by linarith
    dsimp only [S_verts] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      { simp only [abs_neg, abs_of_pos hR0_pos] at hp1; linarith }

  have hVNodup : V.Nodup := by
    rw [hVEq]
    exact List.nodup_append.mpr ⟨hβB_nodup, hS_nodup, hDisj_βB_S⟩

  
  have hTailLen : tail.length = 11 := by simp [tail, annFixedTail2D]
  have hVLen : V.length = L + 11 := by
    change (β ++ tail).length = L + 11
    rw [List.length_append, hTailLen]

  have hGetHead : ∀ (idx : ℕ) (hidx : idx < L), V.getD idx (0, 0) = β[idx]'hidx := by
    intro idx hidx
    have hidxV : idx < V.length := by rw [hVLen]; omega
    rw [List.getD_eq_getElem V (0, 0) hidxV]
    exact List.getElem_append_left hidx

  have hGetTail : ∀ (k : ℕ) (hk : k < 11),
      V.getD (L + k) (0, 0) = tail[k]'(by rw [hTailLen]; exact hk) := by
    intro k hk
    have hkV : L + k < V.length := by rw [hVLen]; omega
    rw [List.getD_eq_getElem V (0, 0) hkV]
    have hge : β.length ≤ L + k := Nat.le_add_right L k
    have h1 : V[L + k]'hkV = tail[L + k - β.length]'(by rw [hTailLen]; omega) :=
      List.getElem_append_right hge
    rw [h1]
    congr 1
    exact Nat.add_sub_cancel_left L k

  have hV0 : V.getD 0 (0, 0) = aR := hGetHead 0 h0
  have hVL1 : V.getD (L - 1) (0, 0) = aL := hGetHead (L - 1) hL
  have hVT0 : V.getD (L + 0) (0, 0) = C_mm := hGetTail 0 (by omega)
  have hVT1 : V.getD (L + 1) (0, 0) = C_pm := hGetTail 1 (by omega)
  have hVT2 : V.getD (L + 2) (0, 0) = C_pp := hGetTail 2 (by omega)
  have hVT3 : V.getD (L + 3) (0, 0) = C_mp := hGetTail 3 (by omega)
  have hVT4 : V.getD (L + 4) (0, 0) = c_k := hGetTail 4 (by omega)
  have hVT5 : V.getD (L + 5) (0, 0) = (-R₀, -R₀) := hGetTail 5 (by omega)
  have hVT6 : V.getD (L + 6) (0, 0) = (R₀, -R₀) := hGetTail 6 (by omega)
  have hVT7 : V.getD (L + 7) (0, 0) = (R₀, y_R) := hGetTail 7 (by omega)
  have hVT8 : V.getD (L + 8) (0, 0) = (R₀, R₀) := hGetTail 8 (by omega)
  have hVT9 : V.getD (L + 9) (0, 0) = (-R₀, R₀) := hGetTail 9 (by omega)
  have hVT10 : V.getD (L + 10) (0, 0) = (-R₀, y_L) := hGetTail 10 (by omega)

  have hPa_in_V : ∀ (a : Fin 3), ∀ v ∈ P a, v ∈ V := by
    intro a v hv
    rw [hVEq, List.mem_append, List.mem_append]
    fin_cases a
    · exact Or.inl (hVerts_Pin v hv)
    · rcases hVerts_Pbot v hv with hvQ | hvS
      · exact Or.inl (hVerts_Qout v hvQ)
      · exact Or.inr hvS
    · rcases hVerts_Ptop v hv with hvQ | hvS
      · exact Or.inl (hVerts_Qout v hvQ)
      · exact Or.inr hvS

  let idxInV : ℝ × ℝ → ℕ := fun p =>
    if h : ∃ m : Fin V.length, V[m.val]'m.isLt = p then (Classical.choose h).val else 0
  have hIdxProps : ∀ p ∈ V, idxInV p < V.length ∧ V.getD (idxInV p) (0, 0) = p := by
    intro p hp
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hp
    have hex : ∃ k : Fin V.length, V[k.val]'k.isLt = p := ⟨⟨m, hm⟩, hget⟩
    have hidx_eq : idxInV p = (Classical.choose hex).val := dite_eq_left hex
    have hlt : idxInV p < V.length := by rw [hidx_eq]; exact (Classical.choose hex).isLt
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    simpa only [hidx_eq] using Classical.choose_spec hex

  let encodeΩ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℕ × ℕ × ℕ := fun t =>
    (idxInV t.1, idxInV t.2.1, idxInV t.2.2)
  let idxTris_Ω : List (ℕ × ℕ × ℕ) := tris_Ω_geom.map encodeΩ
  let idxTris_fan : List (ℕ × ℕ × ℕ) := annFanIdxTris L
  let idxTris_full : List (ℕ × ℕ × ℕ) := idxTris_fan ++ idxTris_Ω

  have hEncodeΩSpec : ∀ t ∈ tris_Ω_geom,
      let e := encodeΩ t
      e.1 < V.length ∧ e.2.1 < V.length ∧ e.2.2 < V.length ∧
      annEvalIdxTri V e = t := by
    intro t ht
    obtain ⟨⟨a, h1, h2, h3⟩, _⟩ := hTrisΩ_verts_det t ht
    obtain ⟨hl1, hg1⟩ := hIdxProps t.1 (hPa_in_V a t.1 h1)
    obtain ⟨hl2, hg2⟩ := hIdxProps t.2.1 (hPa_in_V a t.2.1 h2)
    obtain ⟨hl3, hg3⟩ := hIdxProps t.2.2 (hPa_in_V a t.2.2 h3)
    refine ⟨hl1, hl2, hl3, ?_⟩
    dsimp only [encodeΩ, annEvalIdxTri]
    rw [hg1, hg2, hg3]

  have hMapΩ : idxTris_Ω.map (annEvalIdxTri V) = tris_Ω_geom := by
    have hMapIdOn : ∀ (ls : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ t ∈ ls, annEvalIdxTri V (encodeΩ t) = t) →
        ls.map (fun t => annEvalIdxTri V (encodeΩ t)) = ls := by
      intro ls hls
      induction ls with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, hls hd (by simp),
          ih (fun t ht => hls t (List.mem_cons_of_mem _ ht))]
    dsimp only [idxTris_Ω]
    rw [List.map_map]
    exact hMapIdOn tris_Ω_geom (fun t ht => (hEncodeΩSpec t ht).2.2.2)

  have hMapFan : idxTris_fan.map (annEvalIdxTri V) = fanTris := by
    dsimp only [idxTris_fan, annFanIdxTris, fanTris, fanSegs, vboxBdrySegs]
    simp only [List.map_cons, List.map_nil, annEvalIdxTri,
      hV0, hVL1, hVT0, hVT1, hVT2, hVT3, hVT4]
    rfl

  have hMapFull : idxTris_full.map (annEvalIdxTri V) = fanTris ++ tris_Ω_geom := by
    dsimp only [idxTris_full]
    rw [List.map_append, hMapFan, hMapΩ]

  
  have hPairInIdxΩ : ∀ (i₁ i₂ : ℕ), i₁ < V.length → i₂ < V.length → i₁ ≠ i₂ →
      (∃ (a : Fin 3) (m : Fin (P a).length),
        segment ℝ (V.getD i₁ (0, 0)) (V.getD i₂ (0, 0)) =
          segment ℝ ((P a)[m.val]'m.isLt)
            ((P a)[(m.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) →
      ∃ e ∈ idxTris_Ω, ({i₁, i₂} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ) := by
    intro i₁ i₂ hi₁ hi₂ hne hex_edge
    have hpt_ne : V.getD i₁ (0, 0) ≠ V.getD i₂ (0, 0) := by
      rw [List.getD_eq_getElem V (0, 0) hi₁, List.getD_eq_getElem V (0, 0) hi₂]
      intro heq
      exact hne ((hVNodup.getElem_inj_iff).mp heq)
    obtain ⟨t, ht, hsub_t⟩ := hUnsplitEdge (V.getD i₁ (0, 0)) (V.getD i₂ (0, 0)) hpt_ne hex_edge
    obtain ⟨he1, he2, he3, he_eval⟩ := hEncodeΩSpec t ht
    set e := encodeΩ t
    refine ⟨e, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
    have hLookup : ∀ (idx : ℕ) (hidx : idx < V.length),
        V.getD idx (0, 0) ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        idx ∈ ({e.1, e.2.1, e.2.2} : Set ℕ) := by
      intro idx hidx hmem
      rw [← he_eval] at hmem
      dsimp only [annEvalIdxTri] at hmem
      rw [List.getD_eq_getElem V (0, 0) hidx,
          List.getD_eq_getElem V (0, 0) he1,
          List.getD_eq_getElem V (0, 0) he2,
          List.getD_eq_getElem V (0, 0) he3] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
      rcases hmem with h | h | h
      · exact Or.inl ((hVNodup.getElem_inj_iff).mp h)
      · exact Or.inr (Or.inl ((hVNodup.getElem_inj_iff).mp h))
      · exact Or.inr (Or.inr ((hVNodup.getElem_inj_iff).mp h))
    intro idx hidx_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hidx_mem
    rcases hidx_mem with rfl | rfl
    · exact hLookup idx hi₁ (hsub_t (by simp))
    · exact hLookup idx hi₂ (hsub_t (by simp))

  
  refine ⟨y_L, y_R, idxTris_Ω, hy_L, hy_R, hVNodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro hnil
    exact hTrisΩ_ne (List.map_eq_nil_iff.mp hnil)
  · 
    intro e he
    rcases List.mem_append.mp he with he_fan | he_Ω
    · have hmem_eval : annEvalIdxTri V e ∈ fanTris := by
        rw [← hMapFan]
        exact List.mem_map_of_mem he_fan
      rcases List.mem_map.mp hmem_eval with ⟨s, hs, hs_eq⟩
      have hdet : 0 < det2D ((annEvalIdxTri V e).2.1 - (annEvalIdxTri V e).1)
          ((annEvalIdxTri V e).2.2 - (annEvalIdxTri V e).1) := by
        rw [← hs_eq]
        exact hFan_det s hs
      dsimp only [idxTris_fan, annFanIdxTris] at he_fan
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_fan
      rcases he_fan with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by dsimp only; rw [hVLen]; omega,
               by dsimp only; rw [hVLen]; omega,
               by dsimp only; rw [hVLen]; omega, hdet⟩
    · rcases List.mem_map.mp he_Ω with ⟨t, ht, rfl⟩
      obtain ⟨he1, he2, he3, he_eval⟩ := hEncodeΩSpec t ht
      refine ⟨he1, he2, he3, ?_⟩
      rw [he_eval]
      exact (hTrisΩ_verts_det t ht).2
  · 
    rw [← List.pairwise_map (R := fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)), hMapFull]
    exact hFull_pw
  · 
    rw [← hCov_Ω]
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨e, he, hz⟩
      refine ⟨annEvalIdxTri V e, ?_, hz⟩
      rw [← hMapΩ]
      exact List.mem_map_of_mem he
    · rintro ⟨t, ht, hz⟩
      rw [← hMapΩ] at ht
      rcases List.mem_map.mp ht with ⟨e, he, rfl⟩
      exact ⟨e, he, hz⟩
  · 
    rw [← hFan_cov]
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨e, he, hz⟩
      have hmem : annEvalIdxTri V e ∈ fanTris := by
        rw [← hMapFan]
        exact List.mem_map_of_mem he
      rcases List.mem_map.mp hmem with ⟨s, hs, hs_eq⟩
      exact ⟨s, hs, hs_eq ▸ hz⟩
    · rintro ⟨s, hs, hz⟩
      have hmem : (c_k, s.1, s.2) ∈ idxTris_fan.map (annEvalIdxTri V) := by
        rw [hMapFan]
        exact List.mem_map_of_mem hs
      rcases List.mem_map.mp hmem with ⟨e, he, he_eq⟩
      exact ⟨e, he, he_eq.symm ▸ hz⟩
  · 
    rw [← hCov_full]
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨e, he, hz⟩
      refine ⟨annEvalIdxTri V e, ?_, hz⟩
      rw [← hMapFull]
      exact List.mem_map_of_mem he
    · rintro ⟨t, ht, hz⟩
      rw [← hMapFull] at ht
      rcases List.mem_map.mp ht with ⟨e, he, rfl⟩
      exact ⟨e, he, hz⟩
  · 
    intro e₁ he₁ e₂ he₂
    have hm1 : annEvalIdxTri V e₁ ∈ fanTris ++ tris_Ω_geom := by
      rw [← hMapFull]; exact List.mem_map_of_mem he₁
    have hm2 : annEvalIdxTri V e₂ ∈ fanTris ++ tris_Ω_geom := by
      rw [← hMapFull]; exact List.mem_map_of_mem he₂
    exact hFull_conf (annEvalIdxTri V e₁) hm1 (annEvalIdxTri V e₂) hm2
  · 
    intro i
    have hi1 : i.val < L := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
    have hi2 : i.val + 1 < L := Nat.add_lt_of_lt_sub i.isLt
    refine hPairInIdxΩ i.val (i.val + 1) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
      (by omega) ?_
    rw [hGetHead i.val hi1, hGetHead (i.val + 1) hi2]
    obtain ⟨m, hm⟩ := hChainEdges i
    exact ⟨0, m, hm⟩
  · 
    intro k
    have hRimInP : ∀ s_rim ∈ vboxOuterRimSegs R₀ y_L y_R,
        ∃ (a : Fin 3) (m : Fin (P a).length),
          segment ℝ s_rim.1 s_rim.2 =
            segment ℝ ((P a)[m.val]'m.isLt)
              ((P a)[(m.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) := by
      intro s_rim hs
      rcases hRimEdges s_rim hs with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨1, m, hm⟩
      · exact ⟨2, m, hm⟩
    fin_cases k
    · dsimp only [annOuterRimIdx]
      refine hPairInIdxΩ (L + 5) (L + 6) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVT5, hVT6]
      exact hRimInP ((-R₀, -R₀), (R₀, -R₀)) (by simp [vboxOuterRimSegs])
    · dsimp only [annOuterRimIdx]
      refine hPairInIdxΩ (L + 6) (L + 7) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVT6, hVT7]
      exact hRimInP ((R₀, -R₀), (R₀, y_R)) (by simp [vboxOuterRimSegs])
    · dsimp only [annOuterRimIdx]
      refine hPairInIdxΩ (L + 7) (L + 8) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVT7, hVT8]
      exact hRimInP ((R₀, y_R), (R₀, R₀)) (by simp [vboxOuterRimSegs])
    · dsimp only [annOuterRimIdx]
      refine hPairInIdxΩ (L + 8) (L + 9) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVT8, hVT9]
      exact hRimInP ((R₀, R₀), (-R₀, R₀)) (by simp [vboxOuterRimSegs])
    · dsimp only [annOuterRimIdx]
      refine hPairInIdxΩ (L + 9) (L + 10) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVT9, hVT10]
      exact hRimInP ((-R₀, R₀), (-R₀, y_L)) (by simp [vboxOuterRimSegs])
    · dsimp only [annOuterRimIdx]
      refine hPairInIdxΩ (L + 10) (L + 5) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVT10, hVT5]
      exact hRimInP ((-R₀, y_L), (-R₀, -R₀)) (by simp [vboxOuterRimSegs])
  · 
    intro k
    fin_cases k
    · dsimp only [annBdryIdx]
      refine hPairInIdxΩ (L + 0) (L + 1) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVT0, hVT1]
      exact hFanInP (C_mm, C_pm) (by simp [fanSegs, vboxBdrySegs, C_mm, C_pm])
    · dsimp only [annBdryIdx]
      refine hPairInIdxΩ (L + 1) 0 (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVT1, hV0]
      exact hFanInP (C_pm, aR) (by simp [fanSegs, vboxBdrySegs, C_pm])
    · dsimp only [annBdryIdx]
      refine hPairInIdxΩ 0 (L + 2) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hV0, hVT2]
      exact hFanInP (aR, C_pp) (by simp [fanSegs, vboxBdrySegs, C_pp])
    · dsimp only [annBdryIdx]
      refine hPairInIdxΩ (L + 2) (L + 3) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVT2, hVT3]
      exact hFanInP (C_pp, C_mp) (by simp [fanSegs, vboxBdrySegs, C_pp, C_mp])
    · dsimp only [annBdryIdx]
      refine hPairInIdxΩ (L + 3) (L - 1) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVT3, hVL1]
      exact hFanInP (C_mp, aL) (by simp [fanSegs, vboxBdrySegs, C_mp])
    · dsimp only [annBdryIdx]
      refine hPairInIdxΩ (L - 1) (L + 0) (by rw [hVLen]; omega) (by rw [hVLen]; omega)
        (by omega) ?_
      rw [hVL1, hVT0]
      exact hFanInP (aL, C_mm) (by simp [fanSegs, vboxBdrySegs, C_mm])


theorem tet3_cramer_and_lex_kf_prism_props : (∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      (interior (polyCellSet (tetCell T))).Nonempty ∧
      Set.MapsTo (tetAffineMap T S) (polyCellSet (tetCell T)) (polyCellSet (tetCell S)) ∧
      (∀ x : R3, tetAffineMap S T (tetAffineMap T S x) = x) ∧
      (∀ α₀ α₁ α₂ α₃ : ℝ, α₀ + α₁ + α₂ + α₃ = 1 →
        tetAffineMap T S (α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2) =
          α₀ • S.1 + α₁ • S.2.1 + α₂ • S.2.2.1 + α₃ • S.2.2.2)) ∧
    (∀ (V_lo V_hi : List (ℝ × ℝ)) (e : ℕ × ℕ × ℕ) (z_lo z_hi : ℝ),
      z_lo < z_hi →
      let ka := V_lo.getD e.1 (0, 0)
      let kb := V_lo.getD e.2.1 (0, 0)
      let kc := V_lo.getD e.2.2 (0, 0)
      let s_lo := annLexSortTriple ka kb kc ka kb kc
      let s_hi := annLexSortTriple ka kb kc
        (V_hi.getD e.1 (0, 0)) (V_hi.getD e.2.1 (0, 0)) (V_hi.getD e.2.2 (0, 0))
      let σ : ℝ := if annLexSortPos ka kb kc then 1 else -1
      0 < σ * det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) →
      0 < σ * det2D (s_lo.2.1 - s_lo.1) (s_hi.2.2 - s_hi.2.1) →
      0 < σ * det2D (s_hi.2.1 - s_hi.1) (s_hi.2.2 - s_hi.1) →
      (∀ p ∈ annLexKfPrismPairs V_lo V_hi e z_lo z_hi,
        0 < tetDet p.1 ∧ 0 < tetDet p.2 ∧
        ∀ y ∈ polyCellSet (tetCell p.2),
          tetAffineMap p.2 p.1 y =
            liftPt2D (y 2) ((y 0, y 1) +
              annKfSliceDisp s_lo.1 s_lo.2.1 s_lo.2.2
                (s_hi.1 - s_lo.1) (s_hi.2.1 - s_lo.2.1) (s_hi.2.2 - s_lo.2.2)
                ((y 2 - z_lo) / (z_hi - z_lo)) (y 0, y 1)))) ∧
    (∀ (X : Set (ℝ × ℝ)) (V_lo V_hi : List (ℝ × ℝ)) (idxTris : List (ℕ × ℕ × ℕ)) (z_lo z_hi : ℝ),
      z_lo < z_hi →
      idxTris ≠ [] →
      (∀ e ∈ idxTris,
        0 < det2D ((annEvalIdxTri V_lo e).2.1 - (annEvalIdxTri V_lo e).1)
                  ((annEvalIdxTri V_lo e).2.2 - (annEvalIdxTri V_lo e).1)) →
      List.Pairwise (fun e₁ e₂ =>
        Disjoint (triInt2D (annEvalIdxTri V_lo e₁)) (triInt2D (annEvalIdxTri V_lo e₂))) idxTris →
      (⋃ e ∈ idxTris, triHull2D (annEvalIdxTri V_lo e)) = X →
      let L := idxTris.flatMap (fun e => annLexKfPrismPairs V_lo V_hi e z_lo z_hi)
      L ≠ [] ∧
      IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ X ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi}
        (L.map (fun p => tetCell p.2))) :=
by
  
  
  
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hLift0 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 0 = p.1 := fun _ _ => rfl
  have hLift1 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 1 = p.2 := fun _ _ => rfl
  have hLift2 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 2 = z := fun _ _ => rfl

  have hInnerExpand : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring

  have hCrossTriple : ∀ u₁ u₂ u₃ : R3,
      inner ℝ (crossR3 u₂ u₃) u₁ = det3Vec u₁ u₂ u₃ ∧
      inner ℝ (crossR3 u₂ u₃) u₂ = 0 ∧
      inner ℝ (crossR3 u₂ u₃) u₃ = 0 ∧
      inner ℝ (crossR3 u₃ u₁) u₁ = 0 ∧
      inner ℝ (crossR3 u₃ u₁) u₂ = det3Vec u₁ u₂ u₃ ∧
      inner ℝ (crossR3 u₃ u₁) u₃ = 0 ∧
      inner ℝ (crossR3 u₁ u₂) u₁ = 0 ∧
      inner ℝ (crossR3 u₁ u₂) u₂ = 0 ∧
      inner ℝ (crossR3 u₁ u₂) u₃ = det3Vec u₁ u₂ u₃ := by
    intro u₁ u₂ u₃
    simp only [hInnerExpand, crossR3, det3Vec, hMkR3_0, hMkR3_1, hMkR3_2]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

  have hCramer : ∀ (u₁ u₂ u₃ w : R3),
      det3Vec u₁ u₂ u₃ • w =
        inner ℝ (crossR3 u₂ u₃) w • u₁ +
        inner ℝ (crossR3 u₃ u₁) w • u₂ +
        inner ℝ (crossR3 u₁ u₂) w • u₃ := by
    intro u₁ u₂ u₃ w
    ext i
    fin_cases i <;>
      simp [hInnerExpand, crossR3, det3Vec, BraidClosure.mkR3] <;>
      ring

  have hAffSub : ∀ (v₀ v₁ v₂ v₃ : R3) (w₀ w₁ w₂ w₃ : ℝ),
      w₀ + w₁ + w₂ + w₃ = 1 →
      (w₀ • v₀ + w₁ • v₁ + w₂ • v₂ + w₃ • v₃) - v₀ =
        w₁ • (v₁ - v₀) + w₂ • (v₂ - v₀) + w₃ • (v₃ - v₀) := by
    intro v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ hw
    have hw0 : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
    rw [hw0]
    ext i
    simp
    ring

  have hBarySum : ∀ (T : Tet3) (x : R3),
      tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
    intro T x
    dsimp only [tetBary0]
    ring

  have hBaryRecon : ∀ (T : Tet3) (x : R3),
      tetDet T ≠ 0 →
      x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
    intro T x hne
    have hc := hCramer (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (x - T.1)
    change tetDet T • (x - T.1) =
      inner ℝ (tetNormal1 T) (x - T.1) • (T.2.1 - T.1) +
      inner ℝ (tetNormal2 T) (x - T.1) • (T.2.2.1 - T.1) +
      inner ℝ (tetNormal3 T) (x - T.1) • (T.2.2.2 - T.1) at hc
    have hc' := congrArg (fun v : R3 => (tetDet T)⁻¹ • v) hc
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, ← div_eq_inv_mul] at hc'
    change x - T.1 =
      tetBary1 T x • (T.2.1 - T.1) + tetBary2 T x • (T.2.2.1 - T.1) +
      tetBary3 T x • (T.2.2.2 - T.1) at hc'
    have hsub := hAffSub T.1 T.2.1 T.2.2.1 T.2.2.2
      (tetBary0 T x) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x) (hBarySum T x)
    exact sub_left_inj.mp (hc'.trans hsub.symm)

  have hBaryUnique : ∀ (T : Tet3), tetDet T ≠ 0 →
      ∀ (w₀ w₁ w₂ w₃ : ℝ), w₀ + w₁ + w₂ + w₃ = 1 →
        let x := w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2
        tetBary0 T x = w₀ ∧ tetBary1 T x = w₁ ∧ tetBary2 T x = w₂ ∧ tetBary3 T x = w₃ := by
    intro T hne w₀ w₁ w₂ w₃ hw
    dsimp only
    set x : R3 := w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2
    have hx_sub : x - T.1 =
        w₁ • (T.2.1 - T.1) + w₂ • (T.2.2.1 - T.1) + w₃ • (T.2.2.2 - T.1) :=
      hAffSub T.1 T.2.1 T.2.2.1 T.2.2.2 w₀ w₁ w₂ w₃ hw
    obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ :=
      hCrossTriple (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)
    have hb1 : tetBary1 T x = w₁ := by
      dsimp only [tetBary1, tetNormal1, tetDet]
      rw [hx_sub, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, h11, h12, h13]
      rw [show w₁ * det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) + w₂ * 0 + w₃ * 0 =
        w₁ * tetDet T by dsimp only [tetDet]; ring]
      exact mul_div_cancel_right₀ w₁ hne
    have hb2 : tetBary2 T x = w₂ := by
      dsimp only [tetBary2, tetNormal2, tetDet]
      rw [hx_sub, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, h21, h22, h23]
      rw [show w₁ * 0 + w₂ * det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) + w₃ * 0 =
        w₂ * tetDet T by dsimp only [tetDet]; ring]
      exact mul_div_cancel_right₀ w₂ hne
    have hb3 : tetBary3 T x = w₃ := by
      dsimp only [tetBary3, tetNormal3, tetDet]
      rw [hx_sub, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, h31, h32, h33]
      rw [show w₁ * 0 + w₂ * 0 + w₃ * det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) =
        w₃ * tetDet T by dsimp only [tetDet]; ring]
      exact mul_div_cancel_right₀ w₃ hne
    have hb0 : tetBary0 T x = w₀ := by
      dsimp only [tetBary0]
      rw [hb1, hb2, hb3]
      linarith
    exact ⟨hb0, hb1, hb2, hb3⟩

  have hTetEval : ∀ (T S : Tet3) (x : R3),
      tetAffineMap T S x - S.1 = tetLinearPart T S (x - T.1) := by
    intro T S x
    change (tetLinearPart T S x + (S.1 - tetLinearPart T S T.1)) - S.1 =
      tetLinearPart T S (x - T.1)
    rw [map_sub]
    abel

  have hTetAffBary : ∀ (T S : Tet3), tetDet T ≠ 0 →
      ∀ (w₀ w₁ w₂ w₃ : ℝ), w₀ + w₁ + w₂ + w₃ = 1 →
        tetAffineMap T S (w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2) =
          w₀ • S.1 + w₁ • S.2.1 + w₂ • S.2.2.1 + w₃ • S.2.2.2 := by
    intro T S hne w₀ w₁ w₂ w₃ hw
    set x : R3 := w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2
    obtain ⟨_, hb1, hb2, hb3⟩ := hBaryUnique T hne w₀ w₁ w₂ w₃ hw
    have hev := hTetEval T S x
    change tetAffineMap T S x - S.1 =
      tetBary1 T x • (S.2.1 - S.1) + tetBary2 T x • (S.2.2.1 - S.1) +
      tetBary3 T x • (S.2.2.2 - S.1) at hev
    rw [hb1, hb2, hb3, ← hAffSub S.1 S.2.1 S.2.2.1 S.2.2.2 w₀ w₁ w₂ w₃ hw] at hev
    exact sub_left_inj.mp hev

  have hTetCellIffBary : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      x ∈ polyCellSet (tetCell T) ↔
        (0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x) := by
    intro T hDT x
    have hne : tetDet T ≠ 0 := ne_of_gt hDT
    constructor
    · intro hx
      have hx1 : inner ℝ (-tetNormal1 T) x ≤ inner ℝ (-tetNormal1 T) T.1 :=
        hx (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (by simp [tetCell])
      have hx2 : inner ℝ (-tetNormal2 T) x ≤ inner ℝ (-tetNormal2 T) T.1 :=
        hx (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (by simp [tetCell])
      have hx3 : inner ℝ (-tetNormal3 T) x ≤ inner ℝ (-tetNormal3 T) T.1 :=
        hx (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) (by simp [tetCell])
      have hx0 : inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T :=
        hx (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) (by simp [tetCell])
      rw [inner_neg_left, inner_neg_left] at hx1 hx2 hx3
      have hn1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by rw [inner_sub_right]; linarith
      have hn2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by rw [inner_sub_right]; linarith
      have hn3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by rw [inner_sub_right]; linarith
      have hn0 : inner ℝ (tetNormal1 T) (x - T.1) +
          inner ℝ (tetNormal2 T) (x - T.1) +
          inner ℝ (tetNormal3 T) (x - T.1) ≤ tetDet T := by
        have hsub : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
          rw [inner_sub_right]; linarith
        simpa only [tetNormal0, inner_add_left] using hsub
      have hb1 : 0 ≤ tetBary1 T x := div_nonneg hn1 (le_of_lt hDT)
      have hb2 : 0 ≤ tetBary2 T x := div_nonneg hn2 (le_of_lt hDT)
      have hb3 : 0 ≤ tetBary3 T x := div_nonneg hn3 (le_of_lt hDT)
      have hsum_le : tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
        dsimp only [tetBary1, tetBary2, tetBary3]
        rw [← add_div, ← add_div]
        exact (div_le_one hDT).mpr hn0
      exact ⟨by dsimp only [tetBary0]; linarith, hb1, hb2, hb3⟩
    · rintro ⟨hb0, hb1, hb2, hb3⟩ p hp
      simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
      have hn1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by
        have hm := mul_nonneg hb1 (le_of_lt hDT)
        dsimp only [tetBary1] at hm
        rwa [div_mul_cancel₀ _ hne] at hm
      have hn2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by
        have hm := mul_nonneg hb2 (le_of_lt hDT)
        dsimp only [tetBary2] at hm
        rwa [div_mul_cancel₀ _ hne] at hm
      have hn3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by
        have hm := mul_nonneg hb3 (le_of_lt hDT)
        dsimp only [tetBary3] at hm
        rwa [div_mul_cancel₀ _ hne] at hm
      have hn0 : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
        have hsum_le : tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
          dsimp only [tetBary0] at hb0; linarith
        have hm := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hDT)
        dsimp only [tetBary1, tetBary2, tetBary3] at hm
        rw [add_mul, add_mul, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne,
          div_mul_cancel₀ _ hne, one_mul] at hm
        simpa only [tetNormal0, inner_add_left] using hm
      rcases hp with rfl | rfl | rfl | rfl
      · dsimp only; rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at hn1; linarith
      · dsimp only; rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at hn2; linarith
      · dsimp only; rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at hn3; linarith
      · dsimp only; rw [inner_sub_right] at hn0; linarith

  have hTetCellExists : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      x ∈ polyCellSet (tetCell T) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2 := by
    intro T hDT x
    rw [hTetCellIffBary T hDT x]
    constructor
    · rintro ⟨hb0, hb1, hb2, hb3⟩
      exact ⟨tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x,
        hb0, hb1, hb2, hb3, hBarySum T x, hBaryRecon T x (ne_of_gt hDT)⟩
    · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, rfl⟩
      obtain ⟨h0, h1, h2, h3⟩ := hBaryUnique T (ne_of_gt hDT) w₀ w₁ w₂ w₃ hw
      exact ⟨h0.symm ▸ hw0, h1.symm ▸ hw1, h2.symm ▸ hw2, h3.symm ▸ hw3⟩

  have hPolyCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hTetCellHull : ∀ (T : Tet3), 0 < tetDet T →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) := by
    intro T hDT
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, hx_eq⟩ :=
        (hTetCellExists T hDT x).mp hx
      refine mem_convexHull_of_exists_fintype
        (![w₀, w₁, w₂, w₃] : Fin 4 → ℝ)
        (![T.1, T.2.1, T.2.2.1, T.2.2.2] : Fin 4 → R3) ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> simp [hw0, hw1, hw2, hw3]
      · rw [Fin.sum_univ_four]; simp; linarith
      · intro i; fin_cases i <;> simp
      · rw [Fin.sum_univ_four]; simp; exact hx_eq.symm
    · refine convexHull_min ?_ (hPolyCellConvex (tetCell T))
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rw [hTetCellExists T hDT v]
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by simp⟩
      · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by simp⟩
      · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by simp⟩
      · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by simp⟩

  have hTetIntIffBary : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      x ∈ interior (polyCellSet (tetCell T)) ↔
        (0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x) := by
    intro T hDT x
    have hne : tetDet T ≠ 0 := ne_of_gt hDT
    let O_T : Set R3 :=
      {z : R3 | 0 < tetBary0 T z ∧ 0 < tetBary1 T z ∧ 0 < tetBary2 T z ∧ 0 < tetBary3 T z}
    have hCont1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont0 : Continuous (tetBary0 T) :=
      (((continuous_const : Continuous (fun _ : R3 => (1 : ℝ))).sub hCont1).sub hCont2).sub hCont3
    have hOpenO : IsOpen O_T :=
      (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter
          ((isOpen_lt continuous_const hCont2).inter (isOpen_lt continuous_const hCont3)))
    have hSubO : O_T ⊆ polyCellSet (tetCell T) := by
      intro z ⟨h0, h1, h2, h3⟩
      exact (hTetCellIffBary T hDT z).mpr ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
    constructor
    · intro hx
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      let e₁ : R3 := T.2.1 - T.1
      let e₂ : R3 := T.2.2.1 - T.1
      let e₃ : R3 := T.2.2.2 - T.1
      let v_sum : R3 := e₁ + e₂ + e₃
      have hden_pos : 0 < ‖v_sum‖ + 1 := by linarith [norm_nonneg v_sum]
      let δ : ℝ := (ε / 2) / (‖v_sum‖ + 1)
      have hδ_pos : 0 < δ := div_pos (by linarith) hden_pos
      have hδ_norm_lt : ‖δ • v_sum‖ < ε := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
        calc δ * ‖v_sum‖
            ≤ δ * (‖v_sum‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
          _ = ε / 2 := div_mul_cancel₀ (ε / 2) (ne_of_gt hden_pos)
          _ < ε := by linarith
      have hx_minus_mem : x - δ • v_sum ∈ polyCellSet (tetCell T) := by
        apply interior_subset
        apply hBall
        rw [Metric.mem_ball, dist_eq_norm, show (x - δ • v_sum) - x = -(δ • v_sum) by abel,
          norm_neg]
        exact hδ_norm_lt
      have hx_plus_mem : x + δ • v_sum ∈ polyCellSet (tetCell T) := by
        apply interior_subset
        apply hBall
        rw [Metric.mem_ball, dist_eq_norm, show (x + δ • v_sum) - x = δ • v_sum by abel]
        exact hδ_norm_lt
      obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := hCrossTriple e₁ e₂ e₃
      have hn1_v : inner ℝ (tetNormal1 T) v_sum = tetDet T := by
        dsimp only [tetNormal1, tetDet, v_sum, e₁, e₂, e₃]
        rw [inner_add_right, inner_add_right, h11, h12, h13]; ring
      have hn2_v : inner ℝ (tetNormal2 T) v_sum = tetDet T := by
        dsimp only [tetNormal2, tetDet, v_sum, e₁, e₂, e₃]
        rw [inner_add_right, inner_add_right, h21, h22, h23]; ring
      have hn3_v : inner ℝ (tetNormal3 T) v_sum = tetDet T := by
        dsimp only [tetNormal3, tetDet, v_sum, e₁, e₂, e₃]
        rw [inner_add_right, inner_add_right, h31, h32, h33]; ring
      have hShift : ∀ s : ℝ,
          tetBary1 T (x + s • v_sum) = tetBary1 T x + s ∧
          tetBary2 T (x + s • v_sum) = tetBary2 T x + s ∧
          tetBary3 T (x + s • v_sum) = tetBary3 T x + s := by
        intro s
        have hsub : (x + s • v_sum) - T.1 = (x - T.1) + s • v_sum := by abel
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [tetBary1]
          rw [hsub, inner_add_right, inner_smul_right, hn1_v, add_div,
            mul_div_cancel_right₀ s hne]
        · dsimp only [tetBary2]
          rw [hsub, inner_add_right, inner_smul_right, hn2_v, add_div,
            mul_div_cancel_right₀ s hne]
        · dsimp only [tetBary3]
          rw [hsub, inner_add_right, inner_smul_right, hn3_v, add_div,
            mul_div_cancel_right₀ s hne]
      have hx_minus_eq : x - δ • v_sum = x + (-δ) • v_sum := by
        rw [neg_smul]; abel
      rw [hx_minus_eq] at hx_minus_mem
      obtain ⟨_, hm1, hm2, hm3⟩ := (hTetCellIffBary T hDT _).mp hx_minus_mem
      obtain ⟨hs_m1, hs_m2, hs_m3⟩ := hShift (-δ)
      rw [hs_m1] at hm1; rw [hs_m2] at hm2; rw [hs_m3] at hm3
      obtain ⟨hp0, _, _, _⟩ := (hTetCellIffBary T hDT _).mp hx_plus_mem
      obtain ⟨hs_p1, hs_p2, hs_p3⟩ := hShift δ
      dsimp only [tetBary0] at hp0 ⊢
      rw [hs_p1, hs_p2, hs_p3] at hp0
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro hO
      exact interior_maximal hSubO hOpenO hO

  have hTetIntExists : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      x ∈ interior (polyCellSet (tetCell T)) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2 := by
    intro T hDT x
    rw [hTetIntIffBary T hDT x]
    constructor
    · rintro ⟨hb0, hb1, hb2, hb3⟩
      exact ⟨tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x,
        hb0, hb1, hb2, hb3, hBarySum T x, hBaryRecon T x (ne_of_gt hDT)⟩
    · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, rfl⟩
      obtain ⟨h0, h1, h2, h3⟩ := hBaryUnique T (ne_of_gt hDT) w₀ w₁ w₂ w₃ hw
      exact ⟨h0.symm ▸ hw0, h1.symm ▸ hw1, h2.symm ▸ hw2, h3.symm ▸ hw3⟩

  have hTetIntNonempty : ∀ (T : Tet3), 0 < tetDet T →
      (interior (polyCellSet (tetCell T))).Nonempty := by
    intro T hDT
    refine ⟨(1 / 4 : ℝ) • T.1 + (1 / 4 : ℝ) • T.2.1 +
      (1 / 4 : ℝ) • T.2.2.1 + (1 / 4 : ℝ) • T.2.2.2, ?_⟩
    rw [hTetIntExists T hDT]
    exact ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

  have hConj1 : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      (interior (polyCellSet (tetCell T))).Nonempty ∧
      Set.MapsTo (tetAffineMap T S) (polyCellSet (tetCell T)) (polyCellSet (tetCell S)) ∧
      (∀ x : R3, tetAffineMap S T (tetAffineMap T S x) = x) ∧
      (∀ α₀ α₁ α₂ α₃ : ℝ, α₀ + α₁ + α₂ + α₃ = 1 →
        tetAffineMap T S (α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2) =
          α₀ • S.1 + α₁ • S.2.1 + α₂ • S.2.2.1 + α₃ • S.2.2.2) := by
    intro T S hDT hDS
    refine ⟨hTetCellHull T hDT, hTetIntNonempty T hDT, ?_, ?_,
      hTetAffBary T S (ne_of_gt hDT)⟩
    · intro x hx
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, rfl⟩ :=
        (hTetCellExists T hDT x).mp hx
      rw [hTetAffBary T S (ne_of_gt hDT) w₀ w₁ w₂ w₃ hw, hTetCellExists S hDS]
      exact ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, rfl⟩
    · intro x
      have hrec := hBaryRecon T x (ne_of_gt hDT)
      have hsum := hBarySum T x
      conv_lhs => rw [hrec]
      rw [hTetAffBary T S (ne_of_gt hDT) _ _ _ _ hsum,
        hTetAffBary S T (ne_of_gt hDS) _ _ _ _ hsum, ← hrec]

  
  
  
  have hAnnBary2Unique : ∀ (U V W : ℝ × ℝ), det2D (V - U) (W - U) ≠ 0 →
      ∀ (bU bV bW : ℝ), bU + bV + bW = 1 →
        annBary2 U V W (bU • U + bV • V + bW • W) = (bU, bV, bW) := by
    intro U V W hD_ne bU bV bW hb
    have hbU : bU = 1 - bV - bW := by linarith
    have hdV : det2D ((bU • U + bV • V + bW • W) - U) (W - U) =
        bV * det2D (V - U) (W - U) := by
      rw [hbU]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hdW : det2D (V - U) ((bU • U + bV • V + bW • W) - U) =
        bW * det2D (V - U) (W - U) := by
      rw [hbU]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    dsimp only [annBary2]
    rw [hdV, hdW, mul_div_cancel_right₀ bV hD_ne, mul_div_cancel_right₀ bW hD_ne]
    ext <;> simp [hbU]

  let swapTet34 : Tet3 → Tet3 := fun T => (T.1, T.2.1, T.2.2.2, T.2.2.1)
  have hSwapDet : ∀ T : Tet3, tetDet (swapTet34 T) = -tetDet T := by
    intro T
    dsimp only [swapTet34, tetDet, det3Vec]
    ring

  have hPrismBaseDets : ∀ (z_lo z_hi : ℝ) (U_lo V_lo' W_lo U_hi V_hi' W_hi : ℝ × ℝ),
      let U₀ := liftPt2D z_lo U_lo
      let V₀ := liftPt2D z_lo V_lo'
      let W₀ := liftPt2D z_lo W_lo
      let U₁ := liftPt2D z_hi U_hi
      let V₁ := liftPt2D z_hi V_hi'
      let W₁ := liftPt2D z_hi W_hi
      tetDet (U₀, V₀, W₀, W₁) =
        (z_hi - z_lo) * det2D (V_lo' - U_lo) (W_lo - U_lo) ∧
      tetDet (U₀, V₀, W₁, V₁) =
        (z_hi - z_lo) * det2D (V_lo' - U_lo) (W_hi - V_hi') ∧
      tetDet (U₀, U₁, V₁, W₁) =
        (z_hi - z_lo) * det2D (V_hi' - U_hi) (W_hi - U_hi) := by
    intro z_lo z_hi U_lo V_lo' W_lo U_hi V_hi' W_hi
    dsimp only [tetDet, det3Vec, det2D]
    simp [liftPt2D, BraidClosure.mkR3]
    exact ⟨by ring, by ring, by ring⟩

  have hPrismStaticDets : ∀ (z_lo z_hi : ℝ) (U_lo V_lo' W_lo : ℝ × ℝ),
      let U₀ := liftPt2D z_lo U_lo
      let V₀ := liftPt2D z_lo V_lo'
      let W₀ := liftPt2D z_lo W_lo
      let U₁' := liftPt2D z_hi U_lo
      let V₁' := liftPt2D z_hi V_lo'
      let W₁' := liftPt2D z_hi W_lo
      tetDet (U₀, V₀, W₀, W₁') =
        (z_hi - z_lo) * det2D (V_lo' - U_lo) (W_lo - U_lo) ∧
      tetDet (U₀, V₀, W₁', V₁') =
        (z_hi - z_lo) * det2D (V_lo' - U_lo) (W_lo - U_lo) ∧
      tetDet (U₀, U₁', V₁', W₁') =
        (z_hi - z_lo) * det2D (V_lo' - U_lo) (W_lo - U_lo) := by
    intro z_lo z_hi U_lo V_lo' W_lo
    obtain ⟨h1, h2, h3⟩ := hPrismBaseDets z_lo z_hi U_lo V_lo' W_lo U_lo V_lo' W_lo
    refine ⟨h1, h2.trans ?_, h3⟩
    dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
    ring

  
  
  
  have hConj2 : ∀ (V_lo V_hi : List (ℝ × ℝ)) (e : ℕ × ℕ × ℕ) (z_lo z_hi : ℝ),
      z_lo < z_hi →
      let ka := V_lo.getD e.1 (0, 0)
      let kb := V_lo.getD e.2.1 (0, 0)
      let kc := V_lo.getD e.2.2 (0, 0)
      let s_lo := annLexSortTriple ka kb kc ka kb kc
      let s_hi := annLexSortTriple ka kb kc
        (V_hi.getD e.1 (0, 0)) (V_hi.getD e.2.1 (0, 0)) (V_hi.getD e.2.2 (0, 0))
      let σ : ℝ := if annLexSortPos ka kb kc then 1 else -1
      0 < σ * det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) →
      0 < σ * det2D (s_lo.2.1 - s_lo.1) (s_hi.2.2 - s_hi.2.1) →
      0 < σ * det2D (s_hi.2.1 - s_hi.1) (s_hi.2.2 - s_hi.1) →
      (∀ p ∈ annLexKfPrismPairs V_lo V_hi e z_lo z_hi,
        0 < tetDet p.1 ∧ 0 < tetDet p.2 ∧
        ∀ y ∈ polyCellSet (tetCell p.2),
          tetAffineMap p.2 p.1 y =
            liftPt2D (y 2) ((y 0, y 1) +
              annKfSliceDisp s_lo.1 s_lo.2.1 s_lo.2.2
                (s_hi.1 - s_lo.1) (s_hi.2.1 - s_lo.2.1) (s_hi.2.2 - s_lo.2.2)
                ((y 2 - z_lo) / (z_hi - z_lo)) (y 0, y 1))) := by
    intro V_lo V_hi e z_lo z_hi hz ka kb kc s_lo s_hi σ hD_lo hD_mix hD_hi p hp
    have hdz_pos : 0 < z_hi - z_lo := sub_pos.mpr hz
    have hdz_ne : z_hi - z_lo ≠ 0 := ne_of_gt hdz_pos
    have hD_ne : det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hD_lo
      exact lt_irrefl 0 hD_lo
    let U₀ := liftPt2D z_lo s_lo.1
    let V₀ := liftPt2D z_lo s_lo.2.1
    let W₀ := liftPt2D z_lo s_lo.2.2
    let U₁ := liftPt2D z_hi s_hi.1
    let V₁ := liftPt2D z_hi s_hi.2.1
    let W₁ := liftPt2D z_hi s_hi.2.2
    let U₁' := liftPt2D z_hi s_lo.1
    let V₁' := liftPt2D z_hi s_lo.2.1
    let W₁' := liftPt2D z_hi s_lo.2.2
    let q₁ : Tet3 × Tet3 := ((U₀, V₀, W₀, W₁), (U₀, V₀, W₀, W₁'))
    let q₂ : Tet3 × Tet3 := ((U₀, V₀, W₁, V₁), (U₀, V₀, W₁', V₁'))
    let q₃ : Tet3 × Tet3 := ((U₀, U₁, V₁, W₁), (U₀, U₁', V₁', W₁'))
    obtain ⟨hd_q1, hd_q2, hd_q3⟩ :=
      hPrismBaseDets z_lo z_hi s_lo.1 s_lo.2.1 s_lo.2.2 s_hi.1 s_hi.2.1 s_hi.2.2
    obtain ⟨hs_q1, hs_q2, hs_q3⟩ :=
      hPrismStaticDets z_lo z_hi s_lo.1 s_lo.2.1 s_lo.2.2
    have hEvalQ1 : ∀ (w₀ w₁ w₂ w₃ : ℝ),
        0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
        let y := w₀ • q₁.2.1 + w₁ • q₁.2.2.1 + w₂ • q₁.2.2.2.1 + w₃ • q₁.2.2.2.2
        w₀ • q₁.1.1 + w₁ • q₁.1.2.1 + w₂ • q₁.1.2.2.1 + w₃ • q₁.1.2.2.2 =
          liftPt2D (y 2) ((y 0, y 1) +
            annKfSliceDisp s_lo.1 s_lo.2.1 s_lo.2.2
              (s_hi.1 - s_lo.1) (s_hi.2.1 - s_lo.2.1) (s_hi.2.2 - s_lo.2.2)
              ((y 2 - z_lo) / (z_hi - z_lo)) (y 0, y 1)) := by
      intro w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 hw
      dsimp only
      set y : R3 := w₀ • U₀ + w₁ • V₀ + w₂ • W₀ + w₃ • W₁'
      have hy_xy : (y 0, y 1) = w₀ • s_lo.1 + w₁ • s_lo.2.1 + (w₂ + w₃) • s_lo.2.2 := by
        ext <;> simp [y, U₀, V₀, W₀, W₁', liftPt2D, BraidClosure.mkR3] <;> ring
      have hy_z : y 2 = z_lo + w₃ * (z_hi - z_lo) := by
        have hz_raw : y 2 = w₀ * z_lo + w₁ * z_lo + w₂ * z_lo + w₃ * z_hi := by
          simp [y, U₀, V₀, W₀, W₁', liftPt2D, BraidClosure.mkR3]
        rw [hz_raw]; linear_combination z_lo * hw
      have hlam : (y 2 - z_lo) / (z_hi - z_lo) = w₃ := by
        rw [hy_z, add_sub_cancel_left, mul_div_cancel_right₀ w₃ hdz_ne]
      have hbary := hAnnBary2Unique s_lo.1 s_lo.2.1 s_lo.2.2 hD_ne
        w₀ w₁ (w₂ + w₃) (by linarith)
      rw [← hy_xy] at hbary
      have hcU : max (0 : ℝ) (w₃ - w₁ - (w₂ + w₃)) = 0 := max_eq_left (by linarith)
      have hminVW : min w₃ (w₁ + (w₂ + w₃)) = w₃ := min_eq_left (by linarith)
      have hcV : max (0 : ℝ) (w₃ - (w₂ + w₃)) = 0 := max_eq_left (by linarith)
      have hcW : min w₃ (w₂ + w₃) = w₃ := min_eq_left (by linarith)
      have hdisp : annKfSliceDisp s_lo.1 s_lo.2.1 s_lo.2.2
          (s_hi.1 - s_lo.1) (s_hi.2.1 - s_lo.2.1) (s_hi.2.2 - s_lo.2.2)
          ((y 2 - z_lo) / (z_hi - z_lo)) (y 0, y 1) = w₃ • (s_hi.2.2 - s_lo.2.2) := by
        dsimp only [annKfSliceDisp]
        rw [hbary, hlam]
        dsimp only
        rw [hcU, hminVW, hcV, hcW, zero_smul, zero_smul, zero_add, zero_add]
      rw [hdisp]
      ext i
      fin_cases i <;>
        simp [y, q₁, U₀, V₀, W₀, W₁, W₁', liftPt2D, BraidClosure.mkR3] <;>
        ring
    have hEvalQ2 : ∀ (w₀ w₁ w₂ w₃ : ℝ),
        0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
        let y := w₀ • q₂.2.1 + w₁ • q₂.2.2.1 + w₂ • q₂.2.2.2.1 + w₃ • q₂.2.2.2.2
        w₀ • q₂.1.1 + w₁ • q₂.1.2.1 + w₂ • q₂.1.2.2.1 + w₃ • q₂.1.2.2.2 =
          liftPt2D (y 2) ((y 0, y 1) +
            annKfSliceDisp s_lo.1 s_lo.2.1 s_lo.2.2
              (s_hi.1 - s_lo.1) (s_hi.2.1 - s_lo.2.1) (s_hi.2.2 - s_lo.2.2)
              ((y 2 - z_lo) / (z_hi - z_lo)) (y 0, y 1)) := by
      intro w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 hw
      dsimp only
      set y : R3 := w₀ • U₀ + w₁ • V₀ + w₂ • W₁' + w₃ • V₁'
      have hy_xy : (y 0, y 1) = w₀ • s_lo.1 + (w₁ + w₃) • s_lo.2.1 + w₂ • s_lo.2.2 := by
        ext <;> simp [y, U₀, V₀, W₁', V₁', liftPt2D, BraidClosure.mkR3] <;> ring
      have hy_z : y 2 = z_lo + (w₂ + w₃) * (z_hi - z_lo) := by
        have hz_raw : y 2 = w₀ * z_lo + w₁ * z_lo + w₂ * z_hi + w₃ * z_hi := by
          simp [y, U₀, V₀, W₁', V₁', liftPt2D, BraidClosure.mkR3]
        rw [hz_raw]; linear_combination z_lo * hw
      have hlam : (y 2 - z_lo) / (z_hi - z_lo) = w₂ + w₃ := by
        rw [hy_z, add_sub_cancel_left, mul_div_cancel_right₀ (w₂ + w₃) hdz_ne]
      have hbary := hAnnBary2Unique s_lo.1 s_lo.2.1 s_lo.2.2 hD_ne
        w₀ (w₁ + w₃) w₂ (by linarith)
      rw [← hy_xy] at hbary
      have hcU : max (0 : ℝ) ((w₂ + w₃) - (w₁ + w₃) - w₂) = 0 := max_eq_left (by linarith)
      have hminVW : min (w₂ + w₃) ((w₁ + w₃) + w₂) = w₂ + w₃ := min_eq_left (by linarith)
      have hcV : max (0 : ℝ) ((w₂ + w₃) - w₂) = w₃ := by
        rw [show (w₂ + w₃) - w₂ = w₃ by ring]; exact max_eq_right hw3
      have hcW : min (w₂ + w₃) w₂ = w₂ := min_eq_right (by linarith)
      have hdisp : annKfSliceDisp s_lo.1 s_lo.2.1 s_lo.2.2
          (s_hi.1 - s_lo.1) (s_hi.2.1 - s_lo.2.1) (s_hi.2.2 - s_lo.2.2)
          ((y 2 - z_lo) / (z_hi - z_lo)) (y 0, y 1) =
          w₃ • (s_hi.2.1 - s_lo.2.1) + w₂ • (s_hi.2.2 - s_lo.2.2) := by
        dsimp only [annKfSliceDisp]
        rw [hbary, hlam]
        dsimp only
        rw [hcU, hminVW, hcV, hcW, zero_smul, zero_add]
      rw [hdisp]
      ext i
      fin_cases i <;>
        simp [y, q₂, U₀, V₀, W₁, V₁, W₁', V₁', liftPt2D, BraidClosure.mkR3] <;>
        ring
    have hEvalQ3 : ∀ (w₀ w₁ w₂ w₃ : ℝ),
        0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
        let y := w₀ • q₃.2.1 + w₁ • q₃.2.2.1 + w₂ • q₃.2.2.2.1 + w₃ • q₃.2.2.2.2
        w₀ • q₃.1.1 + w₁ • q₃.1.2.1 + w₂ • q₃.1.2.2.1 + w₃ • q₃.1.2.2.2 =
          liftPt2D (y 2) ((y 0, y 1) +
            annKfSliceDisp s_lo.1 s_lo.2.1 s_lo.2.2
              (s_hi.1 - s_lo.1) (s_hi.2.1 - s_lo.2.1) (s_hi.2.2 - s_lo.2.2)
              ((y 2 - z_lo) / (z_hi - z_lo)) (y 0, y 1)) := by
      intro w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 hw
      dsimp only
      set y : R3 := w₀ • U₀ + w₁ • U₁' + w₂ • V₁' + w₃ • W₁'
      have hy_xy : (y 0, y 1) = (w₀ + w₁) • s_lo.1 + w₂ • s_lo.2.1 + w₃ • s_lo.2.2 := by
        ext <;> simp [y, U₀, U₁', V₁', W₁', liftPt2D, BraidClosure.mkR3] <;> ring
      have hy_z : y 2 = z_lo + (w₁ + w₂ + w₃) * (z_hi - z_lo) := by
        have hz_raw : y 2 = w₀ * z_lo + w₁ * z_hi + w₂ * z_hi + w₃ * z_hi := by
          simp [y, U₀, U₁', V₁', W₁', liftPt2D, BraidClosure.mkR3]
        rw [hz_raw]; linear_combination z_lo * hw
      have hlam : (y 2 - z_lo) / (z_hi - z_lo) = w₁ + w₂ + w₃ := by
        rw [hy_z, add_sub_cancel_left, mul_div_cancel_right₀ (w₁ + w₂ + w₃) hdz_ne]
      have hbary := hAnnBary2Unique s_lo.1 s_lo.2.1 s_lo.2.2 hD_ne
        (w₀ + w₁) w₂ w₃ (by linarith)
      rw [← hy_xy] at hbary
      have hcU : max (0 : ℝ) ((w₁ + w₂ + w₃) - w₂ - w₃) = w₁ := by
        rw [show (w₁ + w₂ + w₃) - w₂ - w₃ = w₁ by ring]; exact max_eq_right hw1
      have hminVW : min (w₁ + w₂ + w₃) (w₂ + w₃) = w₂ + w₃ := min_eq_right (by linarith)
      have hcV : max (0 : ℝ) ((w₂ + w₃) - w₃) = w₂ := by
        rw [show (w₂ + w₃) - w₃ = w₂ by ring]; exact max_eq_right hw2
      have hcW : min (w₁ + w₂ + w₃) w₃ = w₃ := min_eq_right (by linarith)
      have hdisp : annKfSliceDisp s_lo.1 s_lo.2.1 s_lo.2.2
          (s_hi.1 - s_lo.1) (s_hi.2.1 - s_lo.2.1) (s_hi.2.2 - s_lo.2.2)
          ((y 2 - z_lo) / (z_hi - z_lo)) (y 0, y 1) =
          w₁ • (s_hi.1 - s_lo.1) + w₂ • (s_hi.2.1 - s_lo.2.1) + w₃ • (s_hi.2.2 - s_lo.2.2) := by
        dsimp only [annKfSliceDisp]
        rw [hbary, hlam]
        dsimp only
        rw [hcU, hminVW, hcV, hcW]
      rw [hdisp]
      ext i
      fin_cases i <;>
        simp [y, q₃, U₀, U₁, V₁, W₁, U₁', V₁', W₁', liftPt2D, BraidClosure.mkR3] <;>
        ring
    dsimp only [annLexKfPrismPairs] at hp
    dsimp only [σ] at hD_lo hD_mix hD_hi
    change p ∈
      (if annLexSortPos ka kb kc then [q₁, q₂, q₃]
       else [(swapTet34 q₁.1, swapTet34 q₁.2),
             (swapTet34 q₂.1, swapTet34 q₂.2),
             (swapTet34 q₃.1, swapTet34 q₃.2)]) at hp
    cases hPos : annLexSortPos ka kb kc
    · simp only [hPos, Bool.false_eq_true, ↓reduceIte] at hp hD_lo hD_mix hD_hi
      have hD_lo' : det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) < 0 := by linarith
      have hD_mix' : det2D (s_lo.2.1 - s_lo.1) (s_hi.2.2 - s_hi.2.1) < 0 := by linarith
      have hD_hi' : det2D (s_hi.2.1 - s_hi.1) (s_hi.2.2 - s_hi.1) < 0 := by linarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · have hd1 : 0 < tetDet (swapTet34 q₁.1) := by
          rw [hSwapDet, hd_q1]; nlinarith
        have hd2 : 0 < tetDet (swapTet34 q₁.2) := by
          rw [hSwapDet, hs_q1]; nlinarith
        refine ⟨hd1, hd2, ?_⟩
        intro y hy
        obtain ⟨w₀, w₁, w₃, w₂, hw0, hw1, hw3, hw2, hw, rfl⟩ :=
          (hTetCellExists (swapTet34 q₁.2) hd2 y).mp hy
        rw [hTetAffBary (swapTet34 q₁.2) (swapTet34 q₁.1) (ne_of_gt hd2) w₀ w₁ w₃ w₂ hw]
        have hswap_dom :
            w₀ • (swapTet34 q₁.2).1 + w₁ • (swapTet34 q₁.2).2.1 +
              w₃ • (swapTet34 q₁.2).2.2.1 + w₂ • (swapTet34 q₁.2).2.2.2 =
            w₀ • q₁.2.1 + w₁ • q₁.2.2.1 + w₂ • q₁.2.2.2.1 + w₃ • q₁.2.2.2.2 := by
          dsimp only [swapTet34]; abel
        have hswap_tgt :
            w₀ • (swapTet34 q₁.1).1 + w₁ • (swapTet34 q₁.1).2.1 +
              w₃ • (swapTet34 q₁.1).2.2.1 + w₂ • (swapTet34 q₁.1).2.2.2 =
            w₀ • q₁.1.1 + w₁ • q₁.1.2.1 + w₂ • q₁.1.2.2.1 + w₃ • q₁.1.2.2.2 := by
          dsimp only [swapTet34]; abel
        rw [hswap_dom, hswap_tgt]
        exact hEvalQ1 w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 (by linarith)
      · have hd1 : 0 < tetDet (swapTet34 q₂.1) := by
          rw [hSwapDet, hd_q2]; nlinarith
        have hd2 : 0 < tetDet (swapTet34 q₂.2) := by
          rw [hSwapDet, hs_q2]; nlinarith
        refine ⟨hd1, hd2, ?_⟩
        intro y hy
        obtain ⟨w₀, w₁, w₃, w₂, hw0, hw1, hw3, hw2, hw, rfl⟩ :=
          (hTetCellExists (swapTet34 q₂.2) hd2 y).mp hy
        rw [hTetAffBary (swapTet34 q₂.2) (swapTet34 q₂.1) (ne_of_gt hd2) w₀ w₁ w₃ w₂ hw]
        have hswap_dom :
            w₀ • (swapTet34 q₂.2).1 + w₁ • (swapTet34 q₂.2).2.1 +
              w₃ • (swapTet34 q₂.2).2.2.1 + w₂ • (swapTet34 q₂.2).2.2.2 =
            w₀ • q₂.2.1 + w₁ • q₂.2.2.1 + w₂ • q₂.2.2.2.1 + w₃ • q₂.2.2.2.2 := by
          dsimp only [swapTet34]; abel
        have hswap_tgt :
            w₀ • (swapTet34 q₂.1).1 + w₁ • (swapTet34 q₂.1).2.1 +
              w₃ • (swapTet34 q₂.1).2.2.1 + w₂ • (swapTet34 q₂.1).2.2.2 =
            w₀ • q₂.1.1 + w₁ • q₂.1.2.1 + w₂ • q₂.1.2.2.1 + w₃ • q₂.1.2.2.2 := by
          dsimp only [swapTet34]; abel
        rw [hswap_dom, hswap_tgt]
        exact hEvalQ2 w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 (by linarith)
      · have hd1 : 0 < tetDet (swapTet34 q₃.1) := by
          rw [hSwapDet, hd_q3]; nlinarith
        have hd2 : 0 < tetDet (swapTet34 q₃.2) := by
          rw [hSwapDet, hs_q3]; nlinarith
        refine ⟨hd1, hd2, ?_⟩
        intro y hy
        obtain ⟨w₀, w₁, w₃, w₂, hw0, hw1, hw3, hw2, hw, rfl⟩ :=
          (hTetCellExists (swapTet34 q₃.2) hd2 y).mp hy
        rw [hTetAffBary (swapTet34 q₃.2) (swapTet34 q₃.1) (ne_of_gt hd2) w₀ w₁ w₃ w₂ hw]
        have hswap_dom :
            w₀ • (swapTet34 q₃.2).1 + w₁ • (swapTet34 q₃.2).2.1 +
              w₃ • (swapTet34 q₃.2).2.2.1 + w₂ • (swapTet34 q₃.2).2.2.2 =
            w₀ • q₃.2.1 + w₁ • q₃.2.2.1 + w₂ • q₃.2.2.2.1 + w₃ • q₃.2.2.2.2 := by
          dsimp only [swapTet34]; abel
        have hswap_tgt :
            w₀ • (swapTet34 q₃.1).1 + w₁ • (swapTet34 q₃.1).2.1 +
              w₃ • (swapTet34 q₃.1).2.2.1 + w₂ • (swapTet34 q₃.1).2.2.2 =
            w₀ • q₃.1.1 + w₁ • q₃.1.2.1 + w₂ • q₃.1.2.2.1 + w₃ • q₃.1.2.2.2 := by
          dsimp only [swapTet34]; abel
        rw [hswap_dom, hswap_tgt]
        exact hEvalQ3 w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 (by linarith)
    · simp only [hPos, ↓reduceIte, one_mul] at hp hD_lo hD_mix hD_hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · have hd1 : 0 < tetDet q₁.1 := by rw [hd_q1]; exact mul_pos hdz_pos hD_lo
        have hd2 : 0 < tetDet q₁.2 := by rw [hs_q1]; exact mul_pos hdz_pos hD_lo
        refine ⟨hd1, hd2, ?_⟩
        intro y hy
        obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, rfl⟩ :=
          (hTetCellExists q₁.2 hd2 y).mp hy
        rw [hTetAffBary q₁.2 q₁.1 (ne_of_gt hd2) w₀ w₁ w₂ w₃ hw]
        exact hEvalQ1 w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 hw
      · have hd1 : 0 < tetDet q₂.1 := by rw [hd_q2]; exact mul_pos hdz_pos hD_mix
        have hd2 : 0 < tetDet q₂.2 := by rw [hs_q2]; exact mul_pos hdz_pos hD_lo
        refine ⟨hd1, hd2, ?_⟩
        intro y hy
        obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, rfl⟩ :=
          (hTetCellExists q₂.2 hd2 y).mp hy
        rw [hTetAffBary q₂.2 q₂.1 (ne_of_gt hd2) w₀ w₁ w₂ w₃ hw]
        exact hEvalQ2 w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 hw
      · have hd1 : 0 < tetDet q₃.1 := by rw [hd_q3]; exact mul_pos hdz_pos hD_hi
        have hd2 : 0 < tetDet q₃.2 := by rw [hs_q3]; exact mul_pos hdz_pos hD_lo
        refine ⟨hd1, hd2, ?_⟩
        intro y hy
        obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, rfl⟩ :=
          (hTetCellExists q₃.2 hd2 y).mp hy
        rw [hTetAffBary q₃.2 q₃.1 (ne_of_gt hd2) w₀ w₁ w₂ w₃ hw]
        exact hEvalQ3 w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 hw

  
  
  
  have hLexSortProps : ∀ (ka kb kc : ℝ × ℝ),
      let s_lo := annLexSortTriple ka kb kc ka kb kc
      let σ : ℝ := if annLexSortPos ka kb kc then 1 else -1
      σ * det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) = det2D (kb - ka) (kc - ka) ∧
      triHull2D s_lo = triHull2D (ka, kb, kc) ∧
      triInt2D s_lo = triInt2D (ka, kb, kc) := by
    intro ka kb kc
    have hEven2 : (1 : ℝ) * det2D (ka - kc) (kb - kc) = det2D (kb - ka) (kc - ka) ∧
        triHull2D (kc, ka, kb) = triHull2D (ka, kb, kc) ∧
        triInt2D (kc, ka, kb) = triInt2D (ka, kb, kc) := by
      have hHull : triHull2D (kc, ka, kb) = triHull2D (ka, kb, kc) := by
        dsimp only [triHull2D]; congr 1; ext p; simp; tauto
      have hEdges : triEdges2D (kc, ka, kb) = triEdges2D (ka, kb, kc) := by
        dsimp only [triEdges2D]; ext p; simp; tauto
      refine ⟨by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring, hHull, ?_⟩
      dsimp only [triInt2D]; rw [hHull, hEdges]
    have hEven3 : (1 : ℝ) * det2D (kc - kb) (ka - kb) = det2D (kb - ka) (kc - ka) ∧
        triHull2D (kb, kc, ka) = triHull2D (ka, kb, kc) ∧
        triInt2D (kb, kc, ka) = triInt2D (ka, kb, kc) := by
      have hHull : triHull2D (kb, kc, ka) = triHull2D (ka, kb, kc) := by
        dsimp only [triHull2D]; congr 1; ext p; simp; tauto
      have hEdges : triEdges2D (kb, kc, ka) = triEdges2D (ka, kb, kc) := by
        dsimp only [triEdges2D]; ext p; simp; tauto
      refine ⟨by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring, hHull, ?_⟩
      dsimp only [triInt2D]; rw [hHull, hEdges]
    have hOdd1 : (-1 : ℝ) * det2D (kc - ka) (kb - ka) = det2D (kb - ka) (kc - ka) ∧
        triHull2D (ka, kc, kb) = triHull2D (ka, kb, kc) ∧
        triInt2D (ka, kc, kb) = triInt2D (ka, kb, kc) := by
      have hHull : triHull2D (ka, kc, kb) = triHull2D (ka, kb, kc) := by
        dsimp only [triHull2D]; congr 1; ext p; simp; tauto
      have hEdges : triEdges2D (ka, kc, kb) = triEdges2D (ka, kb, kc) := by
        dsimp only [triEdges2D]
        rw [segment_symm ℝ ka kc, segment_symm ℝ kc kb, segment_symm ℝ kb ka]
        ext p; simp; tauto
      refine ⟨by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring, hHull, ?_⟩
      dsimp only [triInt2D]; rw [hHull, hEdges]
    have hOdd2 : (-1 : ℝ) * det2D (ka - kb) (kc - kb) = det2D (kb - ka) (kc - ka) ∧
        triHull2D (kb, ka, kc) = triHull2D (ka, kb, kc) ∧
        triInt2D (kb, ka, kc) = triInt2D (ka, kb, kc) := by
      have hHull : triHull2D (kb, ka, kc) = triHull2D (ka, kb, kc) := by
        dsimp only [triHull2D]; congr 1; ext p; simp; tauto
      have hEdges : triEdges2D (kb, ka, kc) = triEdges2D (ka, kb, kc) := by
        dsimp only [triEdges2D]
        rw [segment_symm ℝ kb ka, segment_symm ℝ ka kc, segment_symm ℝ kc kb]
        ext p; simp; tauto
      refine ⟨by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring, hHull, ?_⟩
      dsimp only [triInt2D]; rw [hHull, hEdges]
    have hOdd3 : (-1 : ℝ) * det2D (kb - kc) (ka - kc) = det2D (kb - ka) (kc - ka) ∧
        triHull2D (kc, kb, ka) = triHull2D (ka, kb, kc) ∧
        triInt2D (kc, kb, ka) = triInt2D (ka, kb, kc) := by
      have hHull : triHull2D (kc, kb, ka) = triHull2D (ka, kb, kc) := by
        dsimp only [triHull2D]; congr 1; ext p; simp; tauto
      have hEdges : triEdges2D (kc, kb, ka) = triEdges2D (ka, kb, kc) := by
        dsimp only [triEdges2D]
        rw [segment_symm ℝ kc kb, segment_symm ℝ kb ka, segment_symm ℝ ka kc]
        ext p; simp; tauto
      refine ⟨by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring, hHull, ?_⟩
      dsimp only [triInt2D]; rw [hHull, hEdges]
    dsimp only
    unfold annLexSortTriple annLexSortPos
    dsimp only
    set lab := @decide (LexLt2D ka kb) (Classical.propDecidable _)
    set lbc := @decide (LexLt2D kb kc) (Classical.propDecidable _)
    set lac := @decide (LexLt2D ka kc) (Classical.propDecidable _)
    cases lab <;> cases lbc <;> cases lac <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hOdd3
    · exact hOdd2
    · exact hEven3
    · exact hOdd2
    · exact hEven2
    · exact hOdd1
    · exact ⟨one_mul _, trivial, trivial⟩
    · exact ⟨one_mul _, trivial, trivial⟩

  have hTriHull2DBary : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ triHull2D t ↔
        ∃ cU cV cW : ℝ, 0 ≤ cU ∧ 0 ≤ cV ∧ 0 ≤ cW ∧ cU + cV + cW = 1 ∧
          p = cU • t.1 + cV • t.2.1 + cW • t.2.2 := by
    intro t p
    constructor
    · intro hp
      let S_bary : Set (ℝ × ℝ) :=
        {q : ℝ × ℝ | ∃ cU cV cW : ℝ, 0 ≤ cU ∧ 0 ≤ cV ∧ 0 ≤ cW ∧ cU + cV + cW = 1 ∧
          q = cU • t.1 + cV • t.2.1 + cW • t.2.2}
      have hConv : Convex ℝ S_bary := by
        rintro x ⟨xU, xV, xW, hxU, hxV, hxW, hxsum, rfl⟩
          y ⟨yU, yV, yW, hyU, hyV, hyW, hysum, rfl⟩ a b ha hb hab
        refine ⟨a * xU + b * yU, a * xV + b * yV, a * xW + b * yW,
          add_nonneg (mul_nonneg ha hxU) (mul_nonneg hb hyU),
          add_nonneg (mul_nonneg ha hxV) (mul_nonneg hb hyV),
          add_nonneg (mul_nonneg ha hxW) (mul_nonneg hb hyW),
          by linear_combination a * hxsum + b * hysum + hab, ?_⟩
        ext <;> simp <;> ring
      have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ S_bary := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      exact convexHull_min hSub hConv hp
    · rintro ⟨cU, cV, cW, hcU, hcV, hcW, hcsum, rfl⟩
      refine mem_convexHull_of_exists_fintype
        (![cU, cV, cW] : Fin 3 → ℝ)
        (![t.1, t.2.1, t.2.2] : Fin 3 → ℝ × ℝ) ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> simp [hcU, hcV, hcW]
      · rw [Fin.sum_univ_three]; simp; linarith
      · intro i; fin_cases i <;> simp
      · rw [Fin.sum_univ_three]; simp

  have hTriInt2DStrict : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      ∀ (cU cV cW : ℝ), 0 < cU → 0 < cV → 0 < cW → cU + cV + cW = 1 →
        cU • t.1 + cV • t.2.1 + cW • t.2.2 ∈ triInt2D t := by
    intro t hD_ne cU cV cW hcU hcV hcW hcsum
    set p : ℝ × ℝ := cU • t.1 + cV • t.2.1 + cW • t.2.2
    have hp_hull : p ∈ triHull2D t :=
      (hTriHull2DBary t p).mpr
        ⟨cU, cV, cW, le_of_lt hcU, le_of_lt hcV, le_of_lt hcW, hcsum, rfl⟩
    have hb_p := hAnnBary2Unique t.1 t.2.1 t.2.2 hD_ne cU cV cW hcsum
    refine ⟨hp_hull, ?_⟩
    rintro ((hseg1 | hseg2) | hseg3)
    · rcases hseg1 with ⟨a, b, _, _, hab, hseg_eq⟩
      have hp2 : p = a • t.1 + b • t.2.1 + (0 : ℝ) • t.2.2 := by
        rw [zero_smul, add_zero]; exact hseg_eq.symm
      have hb2 := hAnnBary2Unique t.1 t.2.1 t.2.2 hD_ne a b 0 (by linarith)
      rw [← hp2, hb_p] at hb2
      have h0 : cW = 0 := (Prod.mk.inj (Prod.mk.inj hb2).2).2
      linarith
    · rcases hseg2 with ⟨a, b, _, _, hab, hseg_eq⟩
      have hp2 : p = (0 : ℝ) • t.1 + a • t.2.1 + b • t.2.2 := by
        rw [zero_smul, zero_add]; exact hseg_eq.symm
      have hb2 := hAnnBary2Unique t.1 t.2.1 t.2.2 hD_ne 0 a b (by linarith)
      rw [← hp2, hb_p] at hb2
      have h0 : cU = 0 := (Prod.mk.inj hb2).1
      linarith
    · rcases hseg3 with ⟨a, b, _, _, hab, hseg_eq⟩
      have hp2 : p = b • t.1 + (0 : ℝ) • t.2.1 + a • t.2.2 := by
        rw [zero_smul, add_zero, add_comm (b • t.1)]; exact hseg_eq.symm
      have hb2 := hAnnBary2Unique t.1 t.2.1 t.2.2 hD_ne b 0 a (by linarith)
      rw [← hp2, hb_p] at hb2
      have h0 : cV = 0 := (Prod.mk.inj (Prod.mk.inj hb2).2).1
      linarith

  have hFlatMap3Len : ∀ {α β : Type} (l : List α) (f : α → List β),
      (∀ a, (f a).length = 3) → (l.flatMap f).length = 3 * l.length := by
    intro α β l f hf
    induction l with
    | nil => simp
    | cons a rest ih =>
        rw [List.flatMap_cons, List.length_append, hf a, ih, List.length_cons]
        ring

  have hFlatMap3Get : ∀ {α β : Type} (l : List α) (f : α → List β)
      (hf : ∀ a, (f a).length = 3) (k : ℕ) (hk : k < (l.flatMap f).length),
      ∃ hq : k / 3 < l.length,
        (l.flatMap f)[k]'hk =
          (f (l[k / 3]'hq))[k % 3]'(by rw [hf]; exact Nat.mod_lt k (by decide)) := by
    intro α β l f hf
    induction l with
    | nil =>
        intro k hk
        simp at hk
    | cons a rest ih =>
        intro k hk
        have hlen_fa : (f a).length = 3 := hf a
        by_cases hk3 : k < 3
        · have hq0 : k / 3 = 0 := Nat.div_eq_of_lt hk3
          have hr0 : k % 3 = k := Nat.mod_eq_of_lt hk3
          refine ⟨by simp [hq0], ?_⟩
          simp only [List.flatMap_cons] at hk ⊢
          rw [List.getElem_append_left (by omega)]
          simp [hq0, hr0]
        · have hk_ge : 3 ≤ k := Nat.le_of_not_lt hk3
          have hk_rest : k - 3 < (rest.flatMap f).length := by
            rw [List.flatMap_cons, List.length_append, hlen_fa] at hk
            omega
          obtain ⟨hq_rest, hget_rest⟩ := ih (k - 3) hk_rest
          have hq_succ : k / 3 = (k - 3) / 3 + 1 := by omega
          have hr_eq : k % 3 = (k - 3) % 3 := by omega
          refine ⟨by simp [hq_succ]; omega, ?_⟩
          simp only [List.flatMap_cons] at hk ⊢
          rw [List.getElem_append_right (by omega)]
          have hsub_eq : k - (f a).length = k - 3 := by rw [hlen_fa]
          have hget' : (rest.flatMap f)[k - (f a).length]'(by omega) =
              (rest.flatMap f)[k - 3]'hk_rest := by congr 1
          rw [hget', hget_rest]
          simp only [hq_succ, List.getElem_cons_succ]
          congr 1
          exact hr_eq.symm

  have hConj3 : ∀ (X : Set (ℝ × ℝ)) (V_lo V_hi : List (ℝ × ℝ))
      (idxTris : List (ℕ × ℕ × ℕ)) (z_lo z_hi : ℝ),
      z_lo < z_hi →
      idxTris ≠ [] →
      (∀ e ∈ idxTris,
        0 < det2D ((annEvalIdxTri V_lo e).2.1 - (annEvalIdxTri V_lo e).1)
                  ((annEvalIdxTri V_lo e).2.2 - (annEvalIdxTri V_lo e).1)) →
      List.Pairwise (fun e₁ e₂ =>
        Disjoint (triInt2D (annEvalIdxTri V_lo e₁)) (triInt2D (annEvalIdxTri V_lo e₂))) idxTris →
      (⋃ e ∈ idxTris, triHull2D (annEvalIdxTri V_lo e)) = X →
      let L := idxTris.flatMap (fun e => annLexKfPrismPairs V_lo V_hi e z_lo z_hi)
      L ≠ [] ∧
      IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ X ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi}
        (L.map (fun p => tetCell p.2)) := by
    intro X V_lo V_hi idxTris z_lo z_hi hz hIdxNe hIdxDet hIdxPw hCov L
    have hdz_pos : 0 < z_hi - z_lo := sub_pos.mpr hz
    have hdz_ne : z_hi - z_lo ≠ 0 := ne_of_gt hdz_pos
    let emit := fun e => annLexKfPrismPairs V_lo V_hi e z_lo z_hi
    have hEmitLen : ∀ e, (emit e).length = 3 := by
      intro e
      dsimp only [emit, annLexKfPrismPairs]
      split_ifs <;> rfl
    have hL_ne : L ≠ [] := by
      have hlen_eq : L.length = 3 * idxTris.length :=
        hFlatMap3Len idxTris emit hEmitLen
      have hpos : 0 < idxTris.length := List.length_pos_of_ne_nil hIdxNe
      exact List.ne_nil_of_length_pos (by omega)
    let baseTgt : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℕ → Tet3 := fun s r =>
      let U₀ := liftPt2D z_lo s.1
      let V₀ := liftPt2D z_lo s.2.1
      let W₀ := liftPt2D z_lo s.2.2
      let U₁' := liftPt2D z_hi s.1
      let V₁' := liftPt2D z_hi s.2.1
      let W₁' := liftPt2D z_hi s.2.2
      match r with
      | 0 => (U₀, V₀, W₀, W₁')
      | 1 => (U₀, V₀, W₁', V₁')
      | _ => (U₀, U₁', V₁', W₁')
    have hTgtChar : ∀ e ∈ idxTris, ∀ (r : ℕ) (hr : r < 3),
        let ka := V_lo.getD e.1 (0, 0)
        let kb := V_lo.getD e.2.1 (0, 0)
        let kc := V_lo.getD e.2.2 (0, 0)
        let s_lo := annLexSortTriple ka kb kc ka kb kc
        let T_er := ((emit e)[r]'(by rw [hEmitLen]; exact hr)).2
        let B_er := baseTgt s_lo r
        0 < tetDet T_er ∧
        (∀ x : R3, x ∈ polyCellSet (tetCell T_er) ↔
          ∃ w₀ w₁ w₂ w₃ : ℝ,
            0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
            x = w₀ • B_er.1 + w₁ • B_er.2.1 + w₂ • B_er.2.2.1 + w₃ • B_er.2.2.2) ∧
        (∀ x : R3, x ∈ interior (polyCellSet (tetCell T_er)) ↔
          ∃ w₀ w₁ w₂ w₃ : ℝ,
            0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
            x = w₀ • B_er.1 + w₁ • B_er.2.1 + w₂ • B_er.2.2.1 + w₃ • B_er.2.2.2) := by
      intro e he r hr ka kb kc s_lo T_er B_er
      have hDetOrig : 0 < det2D (kb - ka) (kc - ka) := hIdxDet e he
      obtain ⟨hSigDet, _, _⟩ := hLexSortProps ka kb kc
      have hSigPos :
          0 < (if annLexSortPos ka kb kc then (1 : ℝ) else -1) *
            det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) := by
        dsimp only [s_lo]; linarith
      obtain ⟨hs0, hs1, hs2⟩ := hPrismStaticDets z_lo z_hi s_lo.1 s_lo.2.1 s_lo.2.2
      have hBaseDet : tetDet B_er =
          (z_hi - z_lo) * det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) := by
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr_cases with rfl | rfl | rfl
        · exact hs0
        · exact hs1
        · exact hs2
      have hTerEq : T_er =
          if annLexSortPos ka kb kc then B_er else swapTet34 B_er := by
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr_cases with rfl | rfl | rfl
        · dsimp only [T_er, B_er, emit, annLexKfPrismPairs, baseTgt, swapTet34]
          split_ifs <;> rfl
        · dsimp only [T_er, B_er, emit, annLexKfPrismPairs, baseTgt, swapTet34]
          split_ifs <;> rfl
        · dsimp only [T_er, B_er, emit, annLexKfPrismPairs, baseTgt, swapTet34]
          split_ifs <;> rfl
      cases hPos : annLexSortPos ka kb kc
      · simp only [hPos, Bool.false_eq_true, ↓reduceIte] at hSigPos hTerEq
        have hD_neg : det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) < 0 := by linarith
        have hDetPos : 0 < tetDet T_er := by
          rw [hTerEq, hSwapDet, hBaseDet]; nlinarith
        refine ⟨hDetPos, ?_, ?_⟩
        · intro x
          rw [hTetCellExists T_er hDetPos x, hTerEq]
          dsimp only [swapTet34]
          constructor
          · rintro ⟨w₀, w₁, w₃, w₂, hw0, hw1, hw3, hw2, hw, hx⟩
            exact ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, by linarith,
              by rw [hx]; abel⟩
          · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, hx⟩
            exact ⟨w₀, w₁, w₃, w₂, hw0, hw1, hw3, hw2, by linarith,
              by rw [hx]; abel⟩
        · intro x
          rw [hTetIntExists T_er hDetPos x, hTerEq]
          dsimp only [swapTet34]
          constructor
          · rintro ⟨w₀, w₁, w₃, w₂, hw0, hw1, hw3, hw2, hw, hx⟩
            exact ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, by linarith,
              by rw [hx]; abel⟩
          · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, hx⟩
            exact ⟨w₀, w₁, w₃, w₂, hw0, hw1, hw3, hw2, by linarith,
              by rw [hx]; abel⟩
      · simp only [hPos, ↓reduceIte, one_mul] at hSigPos hTerEq
        have hDetPos : 0 < tetDet T_er := by
          rw [hTerEq, hBaseDet]; exact mul_pos hdz_pos hSigPos
        exact ⟨hDetPos,
          fun x => by rw [hTetCellExists T_er hDetPos x, hTerEq],
          fun x => by rw [hTetIntExists T_er hDetPos x, hTerEq]⟩

    let cells := L.map (fun p => tetCell p.2)
    refine ⟨hL_ne, ?_, ?_, ?_⟩
    
    · intro H hH
      rcases List.mem_map.mp hH with ⟨p, hpL, rfl⟩
      rcases List.mem_flatMap.mp hpL with ⟨e, he, hp_emit⟩
      obtain ⟨r, hr, hp_eq⟩ := List.mem_iff_getElem.mp hp_emit
      have hr3 : r < 3 := by rwa [hEmitLen e] at hr
      have hDetPos := (hTgtChar e he r hr3).1
      rw [← hp_eq]
      exact hTetIntNonempty ((emit e)[r]'hr).2 hDetPos

    
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hiL : i.val < (idxTris.flatMap emit).length := by
        simpa only [L, List.length_map] using i.isLt
      have hjL : j.val < (idxTris.flatMap emit).length := by
        simpa only [L, List.length_map] using j.isLt
      have hxi' : x ∈ interior (polyCellSet (tetCell ((idxTris.flatMap emit)[i.val]'hiL).2)) := by
        simpa only [L, Fin.getElem_fin, List.getElem_map] using hxi
      have hxj' : x ∈ interior (polyCellSet (tetCell ((idxTris.flatMap emit)[j.val]'hjL).2)) := by
        simpa only [L, Fin.getElem_fin, List.getElem_map] using hxj
      obtain ⟨hqi, hgeti⟩ := hFlatMap3Get idxTris emit hEmitLen i.val hiL
      obtain ⟨hqj, hgetj⟩ := hFlatMap3Get idxTris emit hEmitLen j.val hjL
      rw [hgeti] at hxi'
      rw [hgetj] at hxj'
      set qi := i.val / 3
      set ri := i.val % 3
      set qj := j.val / 3
      set rj := j.val % 3
      have hri3 : ri < 3 := Nat.mod_lt i.val (by decide)
      have hrj3 : rj < 3 := Nat.mod_lt j.val (by decide)
      have hUnpackInt : ∀ (q r : ℕ) (hq : q < idxTris.length) (hr3 : r < 3),
          let e := idxTris[q]'hq
          let ka := V_lo.getD e.1 (0, 0)
          let kb := V_lo.getD e.2.1 (0, 0)
          let kc := V_lo.getD e.2.2 (0, 0)
          let s_lo := annLexSortTriple ka kb kc ka kb kc
          x ∈ interior (polyCellSet (tetCell ((emit e)[r]'(by rw [hEmitLen]; exact hr3)).2)) →
          (x 0, x 1) ∈ triInt2D (annEvalIdxTri V_lo e) ∧
          ∃ cU cV cW : ℝ,
            0 < cU ∧ 0 < cV ∧ 0 < cW ∧ cU + cV + cW = 1 ∧
            (x 0, x 1) = cU • s_lo.1 + cV • s_lo.2.1 + cW • s_lo.2.2 ∧
            let lam := (x 2 - z_lo) / (z_hi - z_lo)
            (r = 0 → 0 < lam ∧ lam < cW) ∧
            (r = 1 → cW < lam ∧ lam < cV + cW) ∧
            (r = 2 → cV + cW < lam ∧ lam < 1) := by
        intro q r hq hr3 e ka kb kc s_lo hx_int
        have he_mem : e ∈ idxTris := List.getElem_mem hq
        obtain ⟨hSigDet, _, hIntEq⟩ := hLexSortProps ka kb kc
        have hD_slo_ne : det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) ≠ 0 := by
          intro h0
          have hpos := hIdxDet e he_mem
          dsimp only [annEvalIdxTri] at hpos
          change 0 < det2D (kb - ka) (kc - ka) at hpos
          rw [← hSigDet, h0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, hx_eq⟩ :=
          ((hTgtChar e he_mem r hr3).2.2 x).mp hx_int
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr_cases with rfl | rfl | rfl
        · dsimp only [baseTgt] at hx_eq
          have hxy : (x 0, x 1) = w₀ • s_lo.1 + w₁ • s_lo.2.1 + (w₂ + w₃) • s_lo.2.2 := by
            ext <;> simp [hx_eq, s_lo, ka, kb, kc, liftPt2D, BraidClosure.mkR3] <;> ring
          have hz_eq : x 2 = z_lo + w₃ * (z_hi - z_lo) := by
            have hz_raw : x 2 = w₀ * z_lo + w₁ * z_lo + w₂ * z_lo + w₃ * z_hi := by
              simp [hx_eq, liftPt2D, BraidClosure.mkR3]
            rw [hz_raw]; linear_combination z_lo * hw
          have hlam : (x 2 - z_lo) / (z_hi - z_lo) = w₃ := by
            rw [hz_eq, add_sub_cancel_left, mul_div_cancel_right₀ w₃ hdz_ne]
          have hint_slo : (x 0, x 1) ∈ triInt2D s_lo := by
            rw [hxy]
            exact hTriInt2DStrict s_lo hD_slo_ne w₀ w₁ (w₂ + w₃)
              hw0 hw1 (by linarith) (by linarith)
          rw [hIntEq] at hint_slo
          exact ⟨hint_slo, w₀, w₁, w₂ + w₃, hw0, hw1, by linarith, by linarith, hxy,
            fun _ => ⟨by linarith, by linarith⟩,
            fun h => absurd h (by decide),
            fun h => absurd h (by decide)⟩
        · dsimp only [baseTgt] at hx_eq
          have hxy : (x 0, x 1) = w₀ • s_lo.1 + (w₁ + w₃) • s_lo.2.1 + w₂ • s_lo.2.2 := by
            ext <;> simp [hx_eq, s_lo, ka, kb, kc, liftPt2D, BraidClosure.mkR3] <;> ring
          have hz_eq : x 2 = z_lo + (w₂ + w₃) * (z_hi - z_lo) := by
            have hz_raw : x 2 = w₀ * z_lo + w₁ * z_lo + w₂ * z_hi + w₃ * z_hi := by
              simp [hx_eq, liftPt2D, BraidClosure.mkR3]
            rw [hz_raw]; linear_combination z_lo * hw
          have hlam : (x 2 - z_lo) / (z_hi - z_lo) = w₂ + w₃ := by
            rw [hz_eq, add_sub_cancel_left, mul_div_cancel_right₀ (w₂ + w₃) hdz_ne]
          have hint_slo : (x 0, x 1) ∈ triInt2D s_lo := by
            rw [hxy]
            exact hTriInt2DStrict s_lo hD_slo_ne w₀ (w₁ + w₃) w₂
              hw0 (by linarith) hw2 (by linarith)
          rw [hIntEq] at hint_slo
          exact ⟨hint_slo, w₀, w₁ + w₃, w₂, hw0, by linarith, hw2, by linarith, hxy,
            fun h => absurd h (by decide),
            fun _ => ⟨by linarith, by linarith⟩,
            fun h => absurd h (by decide)⟩
        · dsimp only [baseTgt] at hx_eq
          have hxy : (x 0, x 1) = (w₀ + w₁) • s_lo.1 + w₂ • s_lo.2.1 + w₃ • s_lo.2.2 := by
            ext <;> simp [hx_eq, s_lo, ka, kb, kc, liftPt2D, BraidClosure.mkR3] <;> ring
          have hz_eq : x 2 = z_lo + (w₁ + w₂ + w₃) * (z_hi - z_lo) := by
            have hz_raw : x 2 = w₀ * z_lo + w₁ * z_hi + w₂ * z_hi + w₃ * z_hi := by
              simp [hx_eq, liftPt2D, BraidClosure.mkR3]
            rw [hz_raw]; linear_combination z_lo * hw
          have hlam : (x 2 - z_lo) / (z_hi - z_lo) = w₁ + w₂ + w₃ := by
            rw [hz_eq, add_sub_cancel_left, mul_div_cancel_right₀ (w₁ + w₂ + w₃) hdz_ne]
          have hint_slo : (x 0, x 1) ∈ triInt2D s_lo := by
            rw [hxy]
            exact hTriInt2DStrict s_lo hD_slo_ne (w₀ + w₁) w₂ w₃
              (by linarith) hw2 hw3 (by linarith)
          rw [hIntEq] at hint_slo
          exact ⟨hint_slo, w₀ + w₁, w₂, w₃, by linarith, hw2, hw3, by linarith, hxy,
            fun h => absurd h (by decide),
            fun h => absurd h (by decide),
            fun _ => ⟨by linarith, by linarith⟩⟩
      obtain ⟨hInt_i, cUi, cVi, cWi, _, _, _, hsum_i, hxy_i, hi0, hi1, hi2⟩ :=
        hUnpackInt qi ri hqi hri3 hxi'
      obtain ⟨hInt_j, cUj, cVj, cWj, _, _, _, hsum_j, hxy_j, hj0, hj1, hj2⟩ :=
        hUnpackInt qj rj hqj hrj3 hxj'
      by_cases hq_eq : qi = qj
      · have hval_ne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
        have hr_ne : ri ≠ rj := by omega
        have hIdx_eq : idxTris[qj]'hqj = idxTris[qi]'hqi := by
          congr 1
          exact hq_eq.symm
        rw [hIdx_eq] at hxy_j
        let e := idxTris[qi]'hqi
        let ka := V_lo.getD e.1 (0, 0)
        let kb := V_lo.getD e.2.1 (0, 0)
        let kc := V_lo.getD e.2.2 (0, 0)
        let s_lo := annLexSortTriple ka kb kc ka kb kc
        have hD_slo_ne : det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) ≠ 0 := by
          intro h0
          have hpos := hIdxDet e (List.getElem_mem hqi)
          obtain ⟨hSigDet, _, _⟩ := hLexSortProps ka kb kc
          dsimp only [annEvalIdxTri] at hpos
          change 0 < det2D (kb - ka) (kc - ka) at hpos
          dsimp only [s_lo] at h0
          rw [← hSigDet, h0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        have hb_i := hAnnBary2Unique s_lo.1 s_lo.2.1 s_lo.2.2 hD_slo_ne cUi cVi cWi hsum_i
        have hb_j := hAnnBary2Unique s_lo.1 s_lo.2.1 s_lo.2.2 hD_slo_ne cUj cVj cWj hsum_j
        rw [← hxy_i] at hb_i
        rw [← hxy_j] at hb_j
        have hb_eq : (cUi, cVi, cWi) = (cUj, cVj, cWj) := hb_i.symm.trans hb_j
        have hcV_eq : cVi = cVj := (Prod.mk.inj (Prod.mk.inj hb_eq).2).1
        have hcW_eq : cWi = cWj := (Prod.mk.inj (Prod.mk.inj hb_eq).2).2
        rw [← hcW_eq] at hj0
        rw [← hcV_eq, ← hcW_eq] at hj1 hj2
        have hri_cases : ri = 0 ∨ ri = 1 ∨ ri = 2 := by omega
        have hrj_cases : rj = 0 ∨ rj = 1 ∨ rj = 2 := by omega
        rcases hri_cases with hri0 | hri1 | hri2 <;>
          rcases hrj_cases with hrj0 | hrj1 | hrj2
        · exact hr_ne (hri0.trans hrj0.symm)
        · linarith [(hi0 hri0).2, (hj1 hrj1).1]
        · linarith [(hi0 hri0).2, (hj2 hrj2).1, ‹0 < cVi›]
        · linarith [(hi1 hri1).1, (hj0 hrj0).2]
        · exact hr_ne (hri1.trans hrj1.symm)
        · linarith [(hi1 hri1).2, (hj2 hrj2).1]
        · linarith [(hi2 hri2).1, (hj0 hrj0).2, ‹0 < cVi›]
        · linarith [(hi2 hri2).1, (hj1 hrj1).2]
        · exact hr_ne (hri2.trans hrj2.symm)
      · have hpw := List.pairwise_iff_getElem.mp hIdxPw
        rcases lt_trichotomy qi qj with hlt | heq | hgt
        · exact Set.disjoint_left.mp (hpw qi qj hqi hqj hlt) hInt_i hInt_j
        · exact hq_eq heq
        · exact Set.disjoint_left.mp (hpw qj qi hqj hqi hgt).symm hInt_i hInt_j

    
    · ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxX, hz1, hz2⟩
        rw [← hCov, Set.mem_iUnion₂] at hxX
        rcases hxX with ⟨e, he, hxTri⟩
        let ka := V_lo.getD e.1 (0, 0)
        let kb := V_lo.getD e.2.1 (0, 0)
        let kc := V_lo.getD e.2.2 (0, 0)
        let s_lo := annLexSortTriple ka kb kc ka kb kc
        obtain ⟨_, hHullEq, _⟩ := hLexSortProps ka kb kc
        have hxSlo : (x 0, x 1) ∈ triHull2D s_lo := by
          dsimp only [s_lo]; rw [hHullEq]; exact hxTri
        obtain ⟨cU, cV, cW, hcU, hcV, hcW, hcsum, hxy⟩ :=
          (hTriHull2DBary s_lo (x 0, x 1)).mp hxSlo
        let lam : ℝ := (x 2 - z_lo) / (z_hi - z_lo)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdz_pos)
        have hlam1 : lam ≤ 1 := (div_le_one hdz_pos).mpr (by linarith)
        have hz_rec : (1 - lam) * z_lo + lam * z_hi = x 2 := by
          dsimp only [lam]
          field_simp [hdz_ne]
          ring
        have hxy0 : x 0 = cU * s_lo.1.1 + cV * s_lo.2.1.1 + cW * s_lo.2.2.1 :=
          congrArg Prod.fst hxy
        have hxy1 : x 1 = cU * s_lo.1.2 + cV * s_lo.2.1.2 + cW * s_lo.2.2.2 :=
          congrArg Prod.snd hxy
        have hTgt0 := (hTgtChar e he 0 (by decide)).2.1 x
        have hTgt1 := (hTgtChar e he 1 (by decide)).2.1 x
        have hTgt2 := (hTgtChar e he 2 (by decide)).2.1 x
        change x ∈ polyCellSet (tetCell ((emit e)[0]'(by rw [hEmitLen]; decide)).2) ↔
          ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
            x = w₀ • liftPt2D z_lo s_lo.1 + w₁ • liftPt2D z_lo s_lo.2.1 +
                w₂ • liftPt2D z_lo s_lo.2.2 + w₃ • liftPt2D z_hi s_lo.2.2 at hTgt0
        change x ∈ polyCellSet (tetCell ((emit e)[1]'(by rw [hEmitLen]; decide)).2) ↔
          ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
            x = w₀ • liftPt2D z_lo s_lo.1 + w₁ • liftPt2D z_lo s_lo.2.1 +
                w₂ • liftPt2D z_hi s_lo.2.2 + w₃ • liftPt2D z_hi s_lo.2.1 at hTgt1
        change x ∈ polyCellSet (tetCell ((emit e)[2]'(by rw [hEmitLen]; decide)).2) ↔
          ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
            x = w₀ • liftPt2D z_lo s_lo.1 + w₁ • liftPt2D z_hi s_lo.1 +
                w₂ • liftPt2D z_hi s_lo.2.1 + w₃ • liftPt2D z_hi s_lo.2.2 at hTgt2
        by_cases hcase1 : lam ≤ cW
        · have hmem_emit : (emit e)[0]'(by rw [hEmitLen]; decide) ∈ L :=
            List.mem_flatMap.mpr ⟨e, he, List.getElem_mem _⟩
          refine ⟨tetCell ((emit e)[0]'(by rw [hEmitLen]; decide)).2,
            List.mem_map.mpr ⟨_, hmem_emit, rfl⟩, ?_⟩
          rw [hTgt0]
          refine ⟨cU, cV, cW - lam, lam, hcU, hcV, by linarith, hlam0, by linarith, ?_⟩
          ext k
          fin_cases k <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              hLift0, hLift1, hLift2]
          · rw [hxy0]; ring
          · rw [hxy1]; ring
          · linear_combination -hz_rec - z_lo * hcsum
        · by_cases hcase2 : lam ≤ cV + cW
          · have hmem_emit : (emit e)[1]'(by rw [hEmitLen]; decide) ∈ L :=
              List.mem_flatMap.mpr ⟨e, he, List.getElem_mem _⟩
            refine ⟨tetCell ((emit e)[1]'(by rw [hEmitLen]; decide)).2,
              List.mem_map.mpr ⟨_, hmem_emit, rfl⟩, ?_⟩
            rw [hTgt1]
            refine ⟨cU, cV + cW - lam, cW, lam - cW,
              hcU, by linarith, hcW, by linarith, by linarith, ?_⟩
            ext k
            fin_cases k <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                hLift0, hLift1, hLift2]
            · rw [hxy0]; ring
            · rw [hxy1]; ring
            · linear_combination -hz_rec - z_lo * hcsum
          · have hmem_emit : (emit e)[2]'(by rw [hEmitLen]; decide) ∈ L :=
              List.mem_flatMap.mpr ⟨e, he, List.getElem_mem _⟩
            refine ⟨tetCell ((emit e)[2]'(by rw [hEmitLen]; decide)).2,
              List.mem_map.mpr ⟨_, hmem_emit, rfl⟩, ?_⟩
            rw [hTgt2]
            refine ⟨1 - lam, lam - cV - cW, cV, cW,
              by linarith, by linarith, hcV, hcW, by ring, ?_⟩
            have hcU_eq : cU = 1 - cV - cW := by linarith
            ext k
            fin_cases k <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                hLift0, hLift1, hLift2]
            · rw [hxy0, hcU_eq]; ring
            · rw [hxy1, hcU_eq]; ring
            · linear_combination -hz_rec
      · rintro ⟨H, hH, hxH⟩
        rcases List.mem_map.mp hH with ⟨p, hpL, rfl⟩
        rcases List.mem_flatMap.mp hpL with ⟨e, he, hp_emit⟩
        obtain ⟨r, hr, hp_eq⟩ := List.mem_iff_getElem.mp hp_emit
        have hr3 : r < 3 := by rwa [hEmitLen e] at hr
        rw [← hp_eq] at hxH
        obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw, hx_eq⟩ :=
          ((hTgtChar e he r hr3).2.1 x).mp hxH
        let ka := V_lo.getD e.1 (0, 0)
        let kb := V_lo.getD e.2.1 (0, 0)
        let kc := V_lo.getD e.2.2 (0, 0)
        let s_lo := annLexSortTriple ka kb kc ka kb kc
        obtain ⟨_, hHullEq, _⟩ := hLexSortProps ka kb kc
        have hConvZ : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
            z_lo ≤ a * z_lo + b * z_hi ∧ a * z_lo + b * z_hi ≤ z_hi := by
          intro a b ha hb hab
          exact ⟨by linarith [mul_nonneg hb (le_of_lt hdz_pos),
                      show a * z_lo + b * z_hi - z_lo = b * (z_hi - z_lo) by linear_combination z_lo * hab],
                 by linarith [mul_nonneg ha (le_of_lt hdz_pos),
                      show z_hi - (a * z_lo + b * z_hi) = a * (z_hi - z_lo) by linear_combination -z_hi * hab]⟩
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        have hInSlab : (x 0, x 1) ∈ triHull2D s_lo ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi := by
          rcases hr_cases with rfl | rfl | rfl
          · dsimp only [baseTgt] at hx_eq
            have hxy : (x 0, x 1) = w₀ • s_lo.1 + w₁ • s_lo.2.1 + (w₂ + w₃) • s_lo.2.2 := by
              ext <;> simp [hx_eq, s_lo, ka, kb, kc, liftPt2D, BraidClosure.mkR3] <;> ring
            have hz_val : x 2 = (w₀ + w₁ + w₂) * z_lo + w₃ * z_hi := by
              simp [hx_eq, liftPt2D, BraidClosure.mkR3]; ring
            have hz_bd := hConvZ (w₀ + w₁ + w₂) w₃ (by linarith) hw3 (by linarith)
            rw [← hz_val] at hz_bd
            exact ⟨(hTriHull2DBary s_lo _).mpr
              ⟨w₀, w₁, w₂ + w₃, hw0, hw1, by linarith, by linarith, hxy⟩, hz_bd.1, hz_bd.2⟩
          · dsimp only [baseTgt] at hx_eq
            have hxy : (x 0, x 1) = w₀ • s_lo.1 + (w₁ + w₃) • s_lo.2.1 + w₂ • s_lo.2.2 := by
              ext <;> simp [hx_eq, s_lo, ka, kb, kc, liftPt2D, BraidClosure.mkR3] <;> ring
            have hz_val : x 2 = (w₀ + w₁) * z_lo + (w₂ + w₃) * z_hi := by
              simp [hx_eq, liftPt2D, BraidClosure.mkR3]; ring
            have hz_bd := hConvZ (w₀ + w₁) (w₂ + w₃) (by linarith) (by linarith) (by linarith)
            rw [← hz_val] at hz_bd
            exact ⟨(hTriHull2DBary s_lo _).mpr
              ⟨w₀, w₁ + w₃, w₂, hw0, by linarith, hw2, by linarith, hxy⟩, hz_bd.1, hz_bd.2⟩
          · dsimp only [baseTgt] at hx_eq
            have hxy : (x 0, x 1) = (w₀ + w₁) • s_lo.1 + w₂ • s_lo.2.1 + w₃ • s_lo.2.2 := by
              ext <;> simp [hx_eq, s_lo, ka, kb, kc, liftPt2D, BraidClosure.mkR3] <;> ring
            have hz_val : x 2 = w₀ * z_lo + (w₁ + w₂ + w₃) * z_hi := by
              simp [hx_eq, liftPt2D, BraidClosure.mkR3]; ring
            have hz_bd := hConvZ w₀ (w₁ + w₂ + w₃) hw0 (by linarith) (by linarith)
            rw [← hz_val] at hz_bd
            exact ⟨(hTriHull2DBary s_lo _).mpr
              ⟨w₀ + w₁, w₂, w₃, by linarith, hw2, hw3, by linarith, hxy⟩, hz_bd.1, hz_bd.2⟩
        refine ⟨?_, hInSlab.2.1, hInSlab.2.2⟩
        rw [← hCov, Set.mem_iUnion₂]
        refine ⟨e, he, ?_⟩
        dsimp only [annEvalIdxTri]
        rw [← hHullEq]
        exact hInSlab.1

  exact ⟨hConj1, hConj2, hConj3⟩


theorem annular_perturbation_radius_and_lex_det_bounds : ∀ (R₀ ε y_L y_R : ℝ) (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
      (β_lo β_hi : List (ℝ × ℝ)) (idxTris_Ω : List (ℕ × ℕ × ℕ)),
      2 < R₀ →
      0 < ε →
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      (∀ p ∈ rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n,
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      3 ≤ β_lo.length →
      β_lo.length = β_hi.length →
      (∀ hblo0 : 0 < β_lo.length, ∀ hbloL : β_lo.length - 1 < β_lo.length,
       ∀ hbhi0 : 0 < β_hi.length, ∀ hbhiL : β_hi.length - 1 < β_hi.length,
        let n_k := (-d_k.2, d_k.1)
        ((β_lo[0]'hblo0).1 - c_k.1) * d_k.1 + ((β_lo[0]'hblo0).2 - c_k.2) * d_k.2 = ρ_d ∧
        |((β_lo[0]'hblo0).1 - c_k.1) * n_k.1 + ((β_lo[0]'hblo0).2 - c_k.2) * n_k.2| < ρ_n ∧
        ((β_hi[0]'hbhi0).1 - c_k.1) * d_k.1 + ((β_hi[0]'hbhi0).2 - c_k.2) * d_k.2 = ρ_d ∧
        |((β_hi[0]'hbhi0).1 - c_k.1) * n_k.1 + ((β_hi[0]'hbhi0).2 - c_k.2) * n_k.2| < ρ_n ∧
        ((β_lo[β_lo.length - 1]'hbloL).1 - c_k.1) * d_k.1 +
          ((β_lo[β_lo.length - 1]'hbloL).2 - c_k.2) * d_k.2 = -ρ_d ∧
        |((β_lo[β_lo.length - 1]'hbloL).1 - c_k.1) * n_k.1 +
          ((β_lo[β_lo.length - 1]'hbloL).2 - c_k.2) * n_k.2| < ρ_n ∧
        ((β_hi[β_hi.length - 1]'hbhiL).1 - c_k.1) * d_k.1 +
          ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * d_k.2 = -ρ_d ∧
        |((β_hi[β_hi.length - 1]'hbhiL).1 - c_k.1) * n_k.1 +
          ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * n_k.2| < ρ_n) →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ∀ hblo0 : 0 < β_lo.length, ∀ hbloL : β_lo.length - 1 < β_lo.length,
        ∀ hbhi0 : 0 < β_hi.length, ∀ hbhiL : β_hi.length - 1 < β_hi.length,
        let β_θ := lerpChain2D β_lo β_hi θ
        let aR_θ := (1 - θ) • (β_lo[0]'hblo0) + θ • (β_hi[0]'hbhi0)
        let aL_θ := (1 - θ) • (β_lo[β_lo.length - 1]'hbloL) + θ • (β_hi[β_hi.length - 1]'hbhiL)
        IsSimplePoly2D β_θ ∧
        (∀ p ∈ polyChainSet2D β_θ \ {aR_θ, aL_θ},
          |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧
          p ∉ rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n)) →
      IsIndexedAnnularMesh2D R₀ y_L y_R c_k d_k ρ_d ρ_n
        (lerpChain2D β_lo β_hi (1 / 2)) idxTris_Ω →
      ∃ (ε₁ μ_half η₀ η₁ : ℝ),
        ε₁ ∈ Set.Ioo (0 : ℝ) (ε / 4) ∧
        0 < μ_half ∧
        0 ≤ η₀ ∧
        0 ≤ η₁ ∧
        64 * R₀ * η₀ ≤ μ_half ∧
        64 * R₀ * η₁ ≤ μ_half / 2 ∧
        let θ_lo := (ε - ε₁) / (2 * ε)
        let θ_hi := (ε + ε₁) / (2 * ε)
        let β_half := lerpChain2D β_lo β_hi (1 / 2)
        let β_lo₁ := lerpChain2D β_lo β_hi θ_lo
        let β_hi₁ := lerpChain2D β_lo β_hi θ_hi
        let V_half := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_half
        let V_lo := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_lo₁
        let V_hi := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_hi₁
        let idxTris_full := annFanIdxTris β_lo.length ++ idxTris_Ω
        β_half.length = β_lo.length ∧
        β_lo₁.length = β_lo.length ∧
        β_hi₁.length = β_lo.length ∧
        (∀ m : ℕ,
          dist (V_lo.getD m (0, 0)) (V_half.getD m (0, 0)) ≤ η₀ ∧
          (max (|(V_half.getD m (0, 0)).1|) (|(V_half.getD m (0, 0)).2|) = R₀ →
            V_lo.getD m (0, 0) = V_half.getD m (0, 0))) ∧
        (∀ m : ℕ,
          dist (V_hi.getD m (0, 0)) (V_lo.getD m (0, 0)) ≤ η₁ ∧
          (max (|(V_lo.getD m (0, 0)).1|) (|(V_lo.getD m (0, 0)).2|) = R₀ →
            V_hi.getD m (0, 0) = V_lo.getD m (0, 0))) ∧
        (∀ h0_h : 0 < β_half.length, ∀ hL_h : β_half.length - 1 < β_half.length,
         ∀ h0_lo : 0 < β_lo₁.length, ∀ hL_lo : β_lo₁.length - 1 < β_lo₁.length,
         ∀ h0_hi : 0 < β_hi₁.length, ∀ hL_hi : β_hi₁.length - 1 < β_hi₁.length,
          ((β_lo₁[0]'h0_lo).1 - (β_half[0]'h0_h).1) * d_k.1 +
            ((β_lo₁[0]'h0_lo).2 - (β_half[0]'h0_h).2) * d_k.2 = 0 ∧
          ((β_lo₁[β_lo₁.length - 1]'hL_lo).1 - (β_half[β_half.length - 1]'hL_h).1) * d_k.1 +
            ((β_lo₁[β_lo₁.length - 1]'hL_lo).2 - (β_half[β_half.length - 1]'hL_h).2) * d_k.2 = 0 ∧
          ((β_hi₁[0]'h0_hi).1 - (β_lo₁[0]'h0_lo).1) * d_k.1 +
            ((β_hi₁[0]'h0_hi).2 - (β_lo₁[0]'h0_lo).2) * d_k.2 = 0 ∧
          ((β_hi₁[β_hi₁.length - 1]'hL_hi).1 - (β_lo₁[β_lo₁.length - 1]'hL_lo).1) * d_k.1 +
            ((β_hi₁[β_hi₁.length - 1]'hL_hi).2 - (β_lo₁[β_lo₁.length - 1]'hL_lo).2) * d_k.2 = 0) ∧
        (∀ e ∈ idxTris_full,
          μ_half ≤ det2D ((annEvalIdxTri V_half e).2.1 - (annEvalIdxTri V_half e).1)
                         ((annEvalIdxTri V_half e).2.2 - (annEvalIdxTri V_half e).1) ∧
          μ_half / 2 ≤ det2D ((annEvalIdxTri V_lo e).2.1 - (annEvalIdxTri V_lo e).1)
                             ((annEvalIdxTri V_lo e).2.2 - (annEvalIdxTri V_lo e).1) ∧
          μ_half / 2 ≤ det2D ((annEvalIdxTri V_hi e).2.1 - (annEvalIdxTri V_hi e).1)
                             ((annEvalIdxTri V_hi e).2.2 - (annEvalIdxTri V_hi e).1)) ∧
        (∀ e ∈ idxTris_Ω,
          let ka := V_lo.getD e.1 (0, 0)
          let kb := V_lo.getD e.2.1 (0, 0)
          let kc := V_lo.getD e.2.2 (0, 0)
          let s_lo := annLexSortTriple ka kb kc ka kb kc
          let s_hi := annLexSortTriple ka kb kc
            (V_hi.getD e.1 (0, 0)) (V_hi.getD e.2.1 (0, 0)) (V_hi.getD e.2.2 (0, 0))
          let σ : ℝ := if annLexSortPos ka kb kc then 1 else -1
          0 < σ * det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) ∧
          0 < σ * det2D (s_lo.2.1 - s_lo.1) (s_hi.2.2 - s_hi.2.1) ∧
          0 < σ * det2D (s_hi.2.1 - s_hi.1) (s_hi.2.2 - s_hi.1)) :=
by
  intro R₀ ε y_L y_R c_k d_k ρ_d ρ_n β_lo β_hi idxTris_Ω
    hR₀ hε hdk hρd hρn hBk_in hβ_len hβ_eq hβ_ends hβ_flow hMesh
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_nn : 0 ≤ R₀ := le_of_lt hR₀_pos
  have hblo0 : 0 < β_lo.length := by omega
  have hbloL : β_lo.length - 1 < β_lo.length := by omega
  have hbhi0 : 0 < β_hi.length := by omega
  have hbhiL : β_hi.length - 1 < β_hi.length := by omega
  rcases hMesh with ⟨hy_L, hy_R, _, _, hIdx_half, _, _, _, _, _, _, _, _⟩
  rcases hβ_ends hblo0 hbloL hbhi0 hbhiL with
    ⟨hu_lo0, hv_lo0, hu_hi0, hv_hi0, hu_loL, hv_loL, hu_hiL, hv_hiL⟩

  have hGetCongr : ∀ (xs : List (ℝ × ℝ)) (i j : ℕ), i = j →
      ∀ (hi : i < xs.length) (hj : j < xs.length), xs[i]'hi = xs[j]'hj := by
    intro xs i j hij hi _
    cases hij
    rfl

  have hLerpLen : ∀ θ : ℝ, (lerpChain2D β_lo β_hi θ).length = β_lo.length := by
    intro θ
    simp [lerpChain2D, List.length_zipWith, hβ_eq]

  have hLerpGet : ∀ (θ : ℝ) (m : ℕ) (hm : m < β_lo.length)
      (hm_θ : m < (lerpChain2D β_lo β_hi θ).length),
      (lerpChain2D β_lo β_hi θ)[m]'hm_θ =
        (1 - θ) • (β_lo[m]'hm) + θ • (β_hi[m]'(hβ_eq ▸ hm)) := by
    intro θ m hm hm_θ
    simp [lerpChain2D, List.getElem_zipWith]

  let tail : List (ℝ × ℝ) := annFixedTail2D R₀ y_L y_R c_k d_k ρ_d ρ_n
  let VOf : ℝ → List (ℝ × ℝ) := fun θ =>
    annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n (lerpChain2D β_lo β_hi θ)

  have hVGetLeft : ∀ (θ : ℝ) (m : ℕ) (hm : m < β_lo.length),
      (VOf θ).getD m (0, 0) =
        (lerpChain2D β_lo β_hi θ)[m]'(by rw [hLerpLen]; exact hm) := by
    intro θ m hm
    have hm_θ : m < (lerpChain2D β_lo β_hi θ).length := by rw [hLerpLen]; exact hm
    dsimp only [VOf, annMeshVerts2D]
    rw [List.getD_append _ _ _ _ hm_θ, List.getD_eq_getElem _ _ hm_θ]

  have hVGetRight : ∀ (θ : ℝ) (m : ℕ), β_lo.length ≤ m →
      (VOf θ).getD m (0, 0) = tail.getD (m - β_lo.length) (0, 0) := by
    intro θ m hm
    have hm_θ : (lerpChain2D β_lo β_hi θ).length ≤ m := by rw [hLerpLen]; exact hm
    dsimp only [VOf, annMeshVerts2D, tail]
    rw [List.getD_append_right _ _ _ _ hm_θ, hLerpLen]

  let V_inf : ℝ := 1 + ∑ i : Fin β_lo.length,
    dist (β_hi.getD i.val (0, 0)) (β_lo.getD i.val (0, 0))
  have hSum_nn : 0 ≤ ∑ i : Fin β_lo.length,
      dist (β_hi.getD i.val (0, 0)) (β_lo.getD i.val (0, 0)) :=
    Finset.sum_nonneg (fun _ _ => dist_nonneg)
  have hV_one : 1 ≤ V_inf := by dsimp only [V_inf]; linarith
  have hV_pos : 0 < V_inf := by linarith

  have hVertDist : ∀ (θ₁ θ₂ : ℝ) (m : ℕ),
      dist ((VOf θ₂).getD m (0, 0)) ((VOf θ₁).getD m (0, 0)) ≤ V_inf * |θ₂ - θ₁| := by
    intro θ₁ θ₂ m
    by_cases hm : m < β_lo.length
    · have hm_hi : m < β_hi.length := hβ_eq ▸ hm
      rw [hVGetLeft θ₂ m hm, hVGetLeft θ₁ m hm, hLerpGet θ₂ m hm, hLerpGet θ₁ m hm]
      let a : ℝ × ℝ := β_lo[m]'hm
      let b : ℝ × ℝ := β_hi[m]'hm_hi
      have ha_getD : β_lo.getD m (0, 0) = a := List.getD_eq_getElem β_lo (0, 0) hm
      have hb_getD : β_hi.getD m (0, 0) = b := List.getD_eq_getElem β_hi (0, 0) hm_hi
      have hdist_ab :
          dist ((1 - θ₂) • a + θ₂ • b) ((1 - θ₁) • a + θ₁ • b) ≤ |θ₂ - θ₁| * dist b a := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have h1 : |(1 - θ₂) * a.1 + θ₂ * b.1 - ((1 - θ₁) * a.1 + θ₁ * b.1)| =
            |θ₂ - θ₁| * |b.1 - a.1| := by
          rw [show (1 - θ₂) * a.1 + θ₂ * b.1 - ((1 - θ₁) * a.1 + θ₁ * b.1) =
            (θ₂ - θ₁) * (b.1 - a.1) by ring, abs_mul]
        have h2 : |(1 - θ₂) * a.2 + θ₂ * b.2 - ((1 - θ₁) * a.2 + θ₁ * b.2)| =
            |θ₂ - θ₁| * |b.2 - a.2| := by
          rw [show (1 - θ₂) * a.2 + θ₂ * b.2 - ((1 - θ₁) * a.2 + θ₁ * b.2) =
            (θ₂ - θ₁) * (b.2 - a.2) by ring, abs_mul]
        rw [h1, h2]
        exact max_le
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      have hsingle : dist b a ≤ ∑ i : Fin β_lo.length,
          dist (β_hi.getD i.val (0, 0)) (β_lo.getD i.val (0, 0)) := by
        have hterm : dist b a =
            dist (β_hi.getD (⟨m, hm⟩ : Fin β_lo.length).val (0, 0))
                 (β_lo.getD (⟨m, hm⟩ : Fin β_lo.length).val (0, 0)) := by
          dsimp only
          rw [hb_getD, ha_getD]
        rw [hterm]
        exact Finset.single_le_sum
          (f := fun (i : Fin β_lo.length) =>
            dist (β_hi.getD i.val (0, 0)) (β_lo.getD i.val (0, 0)))
          (fun _ _ => dist_nonneg)
          (Finset.mem_univ (⟨m, hm⟩ : Fin β_lo.length))
      have hba_le : dist b a ≤ V_inf := by dsimp only [V_inf]; linarith
      calc dist ((1 - θ₂) • a + θ₂ • b) ((1 - θ₁) • a + θ₁ • b)
          ≤ |θ₂ - θ₁| * dist b a := hdist_ab
        _ ≤ |θ₂ - θ₁| * V_inf := mul_le_mul_of_nonneg_left hba_le (abs_nonneg _)
        _ = V_inf * |θ₂ - θ₁| := mul_comm _ _
    · have hm' : β_lo.length ≤ m := Nat.le_of_not_lt hm
      rw [hVGetRight θ₂ m hm', hVGetRight θ₁ m hm', dist_self]
      exact mul_nonneg (le_of_lt hV_pos) (abs_nonneg _)

  have hChainHalfSq : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ (m : ℕ) (hm : m < β_lo.length),
      let q := (lerpChain2D β_lo β_hi θ)[m]'(by rw [hLerpLen]; exact hm)
      |q.1| < R₀ / 2 ∧ |q.2| < R₀ / 2 := by
    intro θ hθ m hm
    rcases hθ with ⟨hθ0, hθ1⟩
    have h1θ0 : 0 ≤ (1 : ℝ) - θ := by linarith
    let aR_θ : ℝ × ℝ := ((1 : ℝ) - θ) • (β_lo[0]'hblo0) + θ • (β_hi[0]'hbhi0)
    let aL_θ : ℝ × ℝ :=
      ((1 : ℝ) - θ) • (β_lo[β_lo.length - 1]'hbloL) + θ • (β_hi[β_hi.length - 1]'hbhiL)
    have haR_Bk : aR_θ ∈ rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n := by
      refine ⟨?_, ?_⟩
      · have hval : (aR_θ.1 - c_k.1) * d_k.1 + (aR_θ.2 - c_k.2) * d_k.2 = ρ_d := by
          dsimp only [aR_θ]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination ((1 : ℝ) - θ) * hu_lo0 + θ * hu_hi0
        rw [hval, abs_of_pos hρd]
      · have hv0 : |((β_lo[0]'hblo0).1 - c_k.1) * (-d_k.2) +
                    ((β_lo[0]'hblo0).2 - c_k.2) * d_k.1| < ρ_n := hv_lo0
        have hv1 : |((β_hi[0]'hbhi0).1 - c_k.1) * (-d_k.2) +
                    ((β_hi[0]'hbhi0).2 - c_k.2) * d_k.1| < ρ_n := hv_hi0
        rcases abs_lt.mp hv0 with ⟨hv0_l, hv0_r⟩
        rcases abs_lt.mp hv1 with ⟨hv1_l, hv1_r⟩
        have hlin :
            (aR_θ.1 - c_k.1) * (-d_k.2) + (aR_θ.2 - c_k.2) * d_k.1 =
              ((1 : ℝ) - θ) * (((β_lo[0]'hblo0).1 - c_k.1) * (-d_k.2) +
                               ((β_lo[0]'hblo0).2 - c_k.2) * d_k.1) +
              θ * (((β_hi[0]'hbhi0).1 - c_k.1) * (-d_k.2) +
                   ((β_hi[0]'hbhi0).2 - c_k.2) * d_k.1) := by
          dsimp only [aR_θ]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hlin]
        exact abs_le.mpr
          ⟨by
            have hA := mul_le_mul_of_nonneg_left (le_of_lt hv0_l) h1θ0
            have hB := mul_le_mul_of_nonneg_left (le_of_lt hv1_l) hθ0
            linarith,
           by
            have hA := mul_le_mul_of_nonneg_left (le_of_lt hv0_r) h1θ0
            have hB := mul_le_mul_of_nonneg_left (le_of_lt hv1_r) hθ0
            linarith⟩
    have haL_Bk : aL_θ ∈ rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n := by
      refine ⟨?_, ?_⟩
      · have hval : (aL_θ.1 - c_k.1) * d_k.1 + (aL_θ.2 - c_k.2) * d_k.2 = -ρ_d := by
          dsimp only [aL_θ]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination ((1 : ℝ) - θ) * hu_loL + θ * hu_hiL
        rw [hval, abs_neg, abs_of_pos hρd]
      · have hv0 : |((β_lo[β_lo.length - 1]'hbloL).1 - c_k.1) * (-d_k.2) +
                    ((β_lo[β_lo.length - 1]'hbloL).2 - c_k.2) * d_k.1| < ρ_n := hv_loL
        have hv1 : |((β_hi[β_hi.length - 1]'hbhiL).1 - c_k.1) * (-d_k.2) +
                    ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * d_k.1| < ρ_n := hv_hiL
        rcases abs_lt.mp hv0 with ⟨hv0_l, hv0_r⟩
        rcases abs_lt.mp hv1 with ⟨hv1_l, hv1_r⟩
        have hlin :
            (aL_θ.1 - c_k.1) * (-d_k.2) + (aL_θ.2 - c_k.2) * d_k.1 =
              ((1 : ℝ) - θ) * (((β_lo[β_lo.length - 1]'hbloL).1 - c_k.1) * (-d_k.2) +
                               ((β_lo[β_lo.length - 1]'hbloL).2 - c_k.2) * d_k.1) +
              θ * (((β_hi[β_hi.length - 1]'hbhiL).1 - c_k.1) * (-d_k.2) +
                   ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * d_k.1) := by
          dsimp only [aL_θ]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hlin]
        exact abs_le.mpr
          ⟨by
            have hA := mul_le_mul_of_nonneg_left (le_of_lt hv0_l) h1θ0
            have hB := mul_le_mul_of_nonneg_left (le_of_lt hv1_l) hθ0
            linarith,
           by
            have hA := mul_le_mul_of_nonneg_left (le_of_lt hv0_r) h1θ0
            have hB := mul_le_mul_of_nonneg_left (le_of_lt hv1_r) hθ0
            linarith⟩
    let C : List (ℝ × ℝ) := lerpChain2D β_lo β_hi θ
    have hClen : C.length = β_lo.length := hLerpLen θ
    have hm_C : m < C.length := by rw [hClen]; exact hm
    let q : ℝ × ℝ := C[m]'hm_C
    have hq_mem : q ∈ polyChainSet2D C := by
      dsimp only [polyChainSet2D]
      by_cases hm_sub : m < β_lo.length - 1
      · let idx : Fin (C.length - 1) := ⟨m, by rw [hClen]; exact hm_sub⟩
        refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
        exact left_mem_segment ℝ _ _
      · have hm_eq : m = β_lo.length - 1 := by omega
        let idx : Fin (C.length - 1) := ⟨β_lo.length - 2, by rw [hClen]; omega⟩
        refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
        have hidx1 : idx.val + 1 = m := by dsimp only [idx]; omega
        have heq_r : C[idx.val + 1]'(by omega) = q :=
          hGetCongr C (idx.val + 1) m hidx1 _ hm_C
        rw [heq_r]
        exact right_mem_segment ℝ _ _
    change |q.1| < R₀ / 2 ∧ |q.2| < R₀ / 2
    by_cases hEnd : q ∈ ({aR_θ, aL_θ} : Set (ℝ × ℝ))
    · rcases hEnd with hq_eq | hq_eq
      · rw [hq_eq]; exact hBk_in aR_θ haR_Bk
      · rw [hq_eq]; exact hBk_in aL_θ haL_Bk
    · have hfl := (hβ_flow θ ⟨hθ0, hθ1⟩ hblo0 hbloL hbhi0 hbhiL).2 q ⟨hq_mem, hEnd⟩
      exact ⟨hfl.1, hfl.2.1⟩

  have hRimFix : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ (θ' : ℝ) (m : ℕ),
      max (|((VOf θ).getD m (0, 0)).1|) (|((VOf θ).getD m (0, 0)).2|) = R₀ →
      (VOf θ').getD m (0, 0) = (VOf θ).getD m (0, 0) := by
    intro θ hθ θ' m hmax
    by_cases hm : m < β_lo.length
    · exfalso
      rcases hChainHalfSq θ hθ m hm with ⟨hx, hy⟩
      rw [hVGetLeft θ m hm] at hmax
      have hlt : max (|((lerpChain2D β_lo β_hi θ)[m]'(by rw [hLerpLen]; exact hm)).1|)
                     (|((lerpChain2D β_lo β_hi θ)[m]'(by rw [hLerpLen]; exact hm)).2|) < R₀ / 2 :=
        max_lt hx hy
      linarith
    · have hm' : β_lo.length ≤ m := Nat.le_of_not_lt hm
      rw [hVGetRight θ' m hm', hVGetRight θ m hm']

  have hvbox_sq : ∀ u v : ℝ, |u| ≤ ρ_d → |v| ≤ ρ_n → vboxPtDN c_k d_k u v ∈ closedSquare2 R₀ := by
    intro u v hu hv
    let q := vboxPtDN c_k d_k u v
    have hqu : (q.1 - c_k.1) * d_k.1 + (q.2 - c_k.2) * d_k.2 = u := by
      dsimp only [q, vboxPtDN]; linear_combination u * hdk
    have hqv : (q.1 - c_k.1) * (-d_k.2) + (q.2 - c_k.2) * d_k.1 = v := by
      dsimp only [q, vboxPtDN]; linear_combination v * hdk
    rcases hBk_in q ⟨by rw [hqu]; exact hu, by rw [hqv]; exact hv⟩ with ⟨hq1, hq2⟩
    exact ⟨by linarith, by linarith⟩

  have hc_sq : c_k ∈ closedSquare2 R₀ := by
    have hc_eq : c_k = vboxPtDN c_k d_k 0 0 := by ext <;> simp [vboxPtDN]
    rw [hc_eq]
    exact hvbox_sq 0 0 (by simp [le_of_lt hρd]) (by simp [le_of_lt hρn])

  have hTailMemSq : ∀ p ∈ tail, p ∈ closedSquare2 R₀ := by
    intro p hp
    simp only [tail, annFixedTail2D, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hvbox_sq (-ρ_d) (-ρ_n) (by rw [abs_neg, abs_of_pos hρd]) (by rw [abs_neg, abs_of_pos hρn])
    · exact hvbox_sq ρ_d (-ρ_n) (by rw [abs_of_pos hρd]) (by rw [abs_neg, abs_of_pos hρn])
    · exact hvbox_sq ρ_d ρ_n (by rw [abs_of_pos hρd]) (by rw [abs_of_pos hρn])
    · exact hvbox_sq (-ρ_d) ρ_n (by rw [abs_neg, abs_of_pos hρd]) (by rw [abs_of_pos hρn])
    · exact hc_sq
    · exact ⟨by simp [abs_of_pos hR₀_pos], by simp [abs_of_pos hR₀_pos]⟩
    · exact ⟨by simp [abs_of_pos hR₀_pos], by simp [abs_of_pos hR₀_pos]⟩
    · exact ⟨by simp [abs_of_pos hR₀_pos], by dsimp only; linarith [hy_R]⟩
    · exact ⟨by simp [abs_of_pos hR₀_pos], by simp [abs_of_pos hR₀_pos]⟩
    · exact ⟨by simp [abs_of_pos hR₀_pos], by simp [abs_of_pos hR₀_pos]⟩
    · exact ⟨by simp [abs_of_pos hR₀_pos], by dsimp only; linarith [hy_L]⟩

  have hVertSq : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ, (VOf θ).getD m (0, 0) ∈ closedSquare2 R₀ := by
    intro θ hθ m
    by_cases hm : m < β_lo.length
    · rw [hVGetLeft θ m hm]
      rcases hChainHalfSq θ hθ m hm with ⟨hx, hy⟩
      exact ⟨by linarith, by linarith⟩
    · have hm' : β_lo.length ≤ m := Nat.le_of_not_lt hm
      rw [hVGetRight θ m hm']
      let k := m - β_lo.length
      by_cases hk : k < tail.length
      · rw [List.getD_eq_getElem tail (0, 0) hk]
        exact hTailMemSq _ (List.getElem_mem hk)
      · rw [List.getD_eq_default tail (0, 0) (Nat.le_of_not_lt hk)]
        exact ⟨by simp [hR₀_nn], by simp [hR₀_nn]⟩

  have hEndsOrthoPair : ∀ (θ₁ θ₂ : ℝ)
      (h0_1 : 0 < (lerpChain2D β_lo β_hi θ₁).length)
      (hL_1 : (lerpChain2D β_lo β_hi θ₁).length - 1 < (lerpChain2D β_lo β_hi θ₁).length)
      (h0_2 : 0 < (lerpChain2D β_lo β_hi θ₂).length)
      (hL_2 : (lerpChain2D β_lo β_hi θ₂).length - 1 < (lerpChain2D β_lo β_hi θ₂).length),
      (((lerpChain2D β_lo β_hi θ₂)[0]'h0_2).1 - ((lerpChain2D β_lo β_hi θ₁)[0]'h0_1).1) * d_k.1 +
        (((lerpChain2D β_lo β_hi θ₂)[0]'h0_2).2 - ((lerpChain2D β_lo β_hi θ₁)[0]'h0_1).2) * d_k.2 = 0 ∧
      (((lerpChain2D β_lo β_hi θ₂)[(lerpChain2D β_lo β_hi θ₂).length - 1]'hL_2).1 -
        ((lerpChain2D β_lo β_hi θ₁)[(lerpChain2D β_lo β_hi θ₁).length - 1]'hL_1).1) * d_k.1 +
        (((lerpChain2D β_lo β_hi θ₂)[(lerpChain2D β_lo β_hi θ₂).length - 1]'hL_2).2 -
          ((lerpChain2D β_lo β_hi θ₁)[(lerpChain2D β_lo β_hi θ₁).length - 1]'hL_1).2) * d_k.2 = 0 := by
    intro θ₁ θ₂ h0_1 hL_1 h0_2 hL_2
    constructor
    · rw [hLerpGet θ₂ 0 hblo0 h0_2, hLerpGet θ₁ 0 hblo0 h0_1]
      have hhi_eq : β_hi[0]'(hβ_eq ▸ hblo0) = β_hi[0]'hbhi0 := rfl
      rw [hhi_eq]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (θ₂ - θ₁) * hu_hi0 - (θ₂ - θ₁) * hu_lo0
    · have hidx1 : (lerpChain2D β_lo β_hi θ₁).length - 1 = β_lo.length - 1 := by rw [hLerpLen]
      have hidx2 : (lerpChain2D β_lo β_hi θ₂).length - 1 = β_lo.length - 1 := by rw [hLerpLen]
      have hlast1 :
          (lerpChain2D β_lo β_hi θ₁)[(lerpChain2D β_lo β_hi θ₁).length - 1]'hL_1 =
            (lerpChain2D β_lo β_hi θ₁)[β_lo.length - 1]'(by rw [hLerpLen]; exact hbloL) :=
        hGetCongr _ _ _ hidx1 _ _
      have hlast2 :
          (lerpChain2D β_lo β_hi θ₂)[(lerpChain2D β_lo β_hi θ₂).length - 1]'hL_2 =
            (lerpChain2D β_lo β_hi θ₂)[β_lo.length - 1]'(by rw [hLerpLen]; exact hbloL) :=
        hGetCongr _ _ _ hidx2 _ _
      have hhi_last : β_hi[β_lo.length - 1]'(hβ_eq ▸ hbloL) = β_hi[β_hi.length - 1]'hbhiL :=
        hGetCongr β_hi _ _ (by rw [hβ_eq]) _ hbhiL
      rw [hlast2, hlast1, hLerpGet θ₂ (β_lo.length - 1) hbloL, hLerpGet θ₁ (β_lo.length - 1) hbloL,
          hhi_last]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (θ₂ - θ₁) * hu_hiL - (θ₂ - θ₁) * hu_loL

  have hDistCoord : ∀ (p q : ℝ × ℝ) (r : ℝ),
      dist p q ≤ r → |p.1 - q.1| ≤ r ∧ |p.2 - q.2| ≤ r := by
    intro p q r h
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
    exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩

  have hSubAbs : ∀ {x y B : ℝ}, |x| ≤ B → |y| ≤ B → |x - y| ≤ 2 * B := by
    intro x y B hx hy
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hx).1, (abs_le.mp hy).2],
                      by linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]⟩

  have hAbsMulBound : ∀ (x y B₁ B₂ : ℝ), 0 ≤ B₁ → |x| ≤ B₁ → |y| ≤ B₂ →
      -(B₁ * B₂) ≤ x * y ∧ x * y ≤ B₁ * B₂ := by
    intro x y B₁ B₂ hB₁ hx hy
    have habs : |x * y| ≤ B₁ * B₂ := by
      rw [abs_mul]
      exact mul_le_mul hx hy (abs_nonneg y) hB₁
    exact abs_le.mp habs

  have hDetPerturb : ∀ (μ₀ η : ℝ) (a b c a' b' c' : ℝ × ℝ),
      0 < μ₀ → 0 ≤ η → 64 * R₀ * η ≤ μ₀ →
      a ∈ closedSquare2 R₀ → b ∈ closedSquare2 R₀ → c ∈ closedSquare2 R₀ →
      μ₀ ≤ det2D (b - a) (c - a) →
      dist a' a ≤ η → dist b' b ≤ η → dist c' c ≤ η →
      μ₀ / 2 ≤ det2D (b' - a') (c' - a') := by
    intro μ₀ η a b c a' b' c' _hμ₀ hη_nn hLip ha hb hc hdet hda hdb hdc
    let u : ℝ × ℝ := b - a
    let v : ℝ × ℝ := c - a
    let du : ℝ × ℝ := (b' - b) - (a' - a)
    let dv : ℝ × ℝ := (c' - c) - (a' - a)
    have hu1 : |u.1| ≤ 2 * R₀ := hSubAbs hb.1 ha.1
    have hu2 : |u.2| ≤ 2 * R₀ := hSubAbs hb.2 ha.2
    have hv1 : |v.1| ≤ 2 * R₀ := hSubAbs hc.1 ha.1
    have hv2 : |v.2| ≤ 2 * R₀ := hSubAbs hc.2 ha.2
    have hp1 := (hAbsMulBound u.1 v.2 (2 * R₀) (2 * R₀) (by linarith) hu1 hv2).2
    have hp2 := (hAbsMulBound u.2 v.1 (2 * R₀) (2 * R₀) (by linarith) hu2 hv1).1
    have hμ_le : μ₀ ≤ 8 * (R₀ * R₀) := by
      dsimp only [det2D, u, v] at hdet hp1 hp2
      linarith
    have h64 : R₀ * (64 * η) ≤ R₀ * (8 * R₀) := by linarith
    have h8 : 64 * η ≤ 8 * R₀ := le_of_mul_le_mul_left h64 hR₀_pos
    have hη_le_R₀ : η ≤ R₀ := by linarith
    have hdu1 : |du.1| ≤ 2 * η := hSubAbs (hDistCoord b' b η hdb).1 (hDistCoord a' a η hda).1
    have hdu2 : |du.2| ≤ 2 * η := hSubAbs (hDistCoord b' b η hdb).2 (hDistCoord a' a η hda).2
    have hdv1 : |dv.1| ≤ 2 * η := hSubAbs (hDistCoord c' c η hdc).1 (hDistCoord a' a η hda).1
    have hdv2 : |dv.2| ≤ 2 * η := hSubAbs (hDistCoord c' c η hdc).2 (hDistCoord a' a η hda).2
    have t1 := (hAbsMulBound u.1 dv.2 (2 * R₀) (2 * η) (by linarith) hu1 hdv2).1
    have t2 := (hAbsMulBound u.2 dv.1 (2 * R₀) (2 * η) (by linarith) hu2 hdv1).2
    have t3 := (hAbsMulBound du.1 v.2 (2 * η) (2 * R₀) (by linarith) hdu1 hv2).1
    have t4 := (hAbsMulBound du.2 v.1 (2 * η) (2 * R₀) (by linarith) hdu2 hv1).2
    have t5 := (hAbsMulBound du.1 dv.2 (2 * η) (2 * η) (by linarith) hdu1 hdv2).1
    have t6 := (hAbsMulBound du.2 dv.1 (2 * η) (2 * η) (by linarith) hdu2 hdv1).2
    have hsq : η * η ≤ R₀ * η := mul_le_mul_of_nonneg_right hη_le_R₀ hη_nn
    have hR₀η_nn : 0 ≤ R₀ * η := mul_nonneg hR₀_nn hη_nn
    have hExp : det2D (b' - a') (c' - a') =
        det2D (b - a) (c - a) +
        (u.1 * dv.2 - u.2 * dv.1 + du.1 * v.2 - du.2 * v.1 + du.1 * dv.2 - du.2 * dv.1) := by
      dsimp only [det2D, u, v, du, dv]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    linarith

  have hLexPerturb : ∀ (μ₀ η₁ : ℝ) (ka kb kc ha hb hc : ℝ × ℝ),
      0 < μ₀ → 0 ≤ η₁ → 64 * R₀ * η₁ ≤ μ₀ →
      ka ∈ closedSquare2 R₀ → kb ∈ closedSquare2 R₀ → kc ∈ closedSquare2 R₀ →
      μ₀ ≤ det2D (kb - ka) (kc - ka) →
      0 < det2D (hb - ha) (hc - ha) →
      dist ha ka ≤ η₁ → dist hb kb ≤ η₁ → dist hc kc ≤ η₁ →
      let s_lo := annLexSortTriple ka kb kc ka kb kc
      let s_hi := annLexSortTriple ka kb kc ha hb hc
      let σ : ℝ := if annLexSortPos ka kb kc then 1 else -1
      0 < σ * det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) ∧
      0 < σ * det2D (s_lo.2.1 - s_lo.1) (s_hi.2.2 - s_hi.2.1) ∧
      0 < σ * det2D (s_hi.2.1 - s_hi.1) (s_hi.2.2 - s_hi.1) := by
    intro μ₀ η₁ ka kb kc ha hb hc hμ₀ hη₁_nn hLip₁ hka hkb hkc hdet_lo hdet_hi hda hdb hdc
    let s_lo := annLexSortTriple ka kb kc ka kb kc
    let s_hi := annLexSortTriple ka kb kc ha hb hc
    let σ : ℝ := if annLexSortPos ka kb kc then 1 else -1
    have hStruct :
        |σ| = 1 ∧
        σ * det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) = det2D (kb - ka) (kc - ka) ∧
        σ * det2D (s_hi.2.1 - s_hi.1) (s_hi.2.2 - s_hi.1) = det2D (hb - ha) (hc - ha) ∧
        s_lo.1 ∈ closedSquare2 R₀ ∧ s_lo.2.1 ∈ closedSquare2 R₀ ∧
        dist s_hi.2.1 s_lo.2.1 ≤ η₁ ∧ dist s_hi.2.2 s_lo.2.2 ≤ η₁ := by
      dsimp only [σ, s_lo, s_hi, annLexSortTriple, annLexSortPos]
      by_cases hab : LexLt2D ka kb <;>
      by_cases hbc : LexLt2D kb kc <;>
      by_cases hac : LexLt2D ka kc <;>
        simp only [decide_eq_true_eq, hab, hbc, hac, Bool.false_eq_true, ↓reduceIte] <;>
        refine ⟨by norm_num,
          by dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring,
          by dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring,
          by assumption, by assumption, by assumption, by assumption⟩
    rcases hStruct with ⟨hσ_abs, hpure_lo, hpure_hi, hs1_sq, hs2_sq, hd_v, hd_w⟩
    refine ⟨by linarith, ?_, by linarith⟩
    let e_lo : ℝ × ℝ := s_lo.2.1 - s_lo.1
    let dw : ℝ × ℝ := (s_hi.2.2 - s_lo.2.2) - (s_hi.2.1 - s_lo.2.1)
    have hMixId :
        σ * det2D (s_lo.2.1 - s_lo.1) (s_hi.2.2 - s_hi.2.1) =
          σ * det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) + σ * det2D e_lo dw := by
      dsimp only [det2D, e_lo, dw]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have he1 : |e_lo.1| ≤ 2 * R₀ := hSubAbs hs2_sq.1 hs1_sq.1
    have he2 : |e_lo.2| ≤ 2 * R₀ := hSubAbs hs2_sq.2 hs1_sq.2
    have hdw1 : |dw.1| ≤ 2 * η₁ := hSubAbs (hDistCoord _ _ η₁ hd_w).1 (hDistCoord _ _ η₁ hd_v).1
    have hdw2 : |dw.2| ≤ 2 * η₁ := hSubAbs (hDistCoord _ _ η₁ hd_w).2 (hDistCoord _ _ η₁ hd_v).2
    have m1 := hAbsMulBound e_lo.1 dw.2 (2 * R₀) (2 * η₁) (by linarith) he1 hdw2
    have m2 := hAbsMulBound e_lo.2 dw.1 (2 * R₀) (2 * η₁) (by linarith) he2 hdw1
    have hdet_abs : |det2D e_lo dw| ≤ 8 * R₀ * η₁ := by
      dsimp only [det2D]
      exact abs_le.mpr ⟨by linarith [m1.1, m2.2], by linarith [m1.2, m2.1]⟩
    have hsig_abs : |σ * det2D e_lo dw| ≤ 8 * R₀ * η₁ := by
      rw [abs_mul, hσ_abs, one_mul]
      exact hdet_abs
    have hmix_lo : -(8 * R₀ * η₁) ≤ σ * det2D e_lo dw := (abs_le.mp hsig_abs).1
    have hR₀η₁_nn : 0 ≤ R₀ * η₁ := mul_nonneg hR₀_nn hη₁_nn
    linarith

  let β_half : List (ℝ × ℝ) := lerpChain2D β_lo β_hi (1 / 2)
  let V_half : List (ℝ × ℝ) := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_half
  let idxTris_full : List (ℕ × ℕ × ℕ) := annFanIdxTris β_lo.length ++ idxTris_Ω
  have hFin_ne : idxTris_full.toFinset.Nonempty :=
    ⟨(β_lo.length + 4, β_lo.length + 0, β_lo.length + 1),
      List.mem_toFinset.mpr (by simp [idxTris_full, annFanIdxTris])⟩
  let f_det : ℕ × ℕ × ℕ → ℝ := fun e =>
    det2D ((annEvalIdxTri V_half e).2.1 - (annEvalIdxTri V_half e).1)
          ((annEvalIdxTri V_half e).2.2 - (annEvalIdxTri V_half e).1)
  obtain ⟨e_min, he_min_fin, he_min_le⟩ :=
    Finset.exists_min_image idxTris_full.toFinset f_det hFin_ne
  have he_min : e_min ∈ idxTris_full := List.mem_toFinset.mp he_min_fin
  let μ_half : ℝ := f_det e_min
  have hFull_eq : annFanIdxTris β_half.length ++ idxTris_Ω = idxTris_full := by
    dsimp only [idxTris_full, β_half]
    rw [hLerpLen (1 / 2)]
  have hμ_pos : 0 < μ_half := (hIdx_half e_min (hFull_eq ▸ he_min)).2.2.2
  have hμ_le_all : ∀ e ∈ idxTris_full, μ_half ≤ f_det e :=
    fun e he => he_min_le e (List.mem_toFinset.mpr he)

  let denom : ℝ := 256 * R₀ * V_inf
  have hdenom_pos : 0 < denom := by positivity
  let δ_max : ℝ := min (1 / 8) (μ_half / denom)
  have hδ_pos : 0 < δ_max := lt_min (by norm_num) (div_pos hμ_pos hdenom_pos)
  have hδ_nn : 0 ≤ δ_max := le_of_lt hδ_pos
  have hδ_le_eighth : δ_max ≤ 1 / 8 := min_le_left _ _
  have hδ_mul_le : 256 * R₀ * V_inf * δ_max ≤ μ_half := by
    have h1 : δ_max ≤ μ_half / denom := min_le_right _ _
    have h2 : δ_max * denom ≤ μ_half := (le_div_iff₀ hdenom_pos).mp h1
    dsimp only [denom] at h2
    linarith

  let ε₁ : ℝ := ε * δ_max
  let η₀ : ℝ := (1 / 2 : ℝ) * V_inf * δ_max
  let η₁ : ℝ := V_inf * δ_max
  let θ_lo : ℝ := (ε - ε₁) / (2 * ε)
  let θ_hi : ℝ := (ε + ε₁) / (2 * ε)
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  have hθ_lo_eq : θ_lo = 1 / 2 - δ_max / 2 := by
    dsimp only [θ_lo, ε₁]
    field_simp
  have hθ_hi_eq : θ_hi = 1 / 2 + δ_max / 2 := by
    dsimp only [θ_hi, ε₁]
    field_simp
  have hHalf_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hLo_Icc : θ_lo ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hθ_lo_eq]
    exact ⟨by linarith, by linarith⟩
  have hHi_Icc : θ_hi ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hθ_hi_eq]
    exact ⟨by linarith, by linarith⟩
  have habs_lo_half : |θ_lo - 1 / 2| = δ_max / 2 := by
    rw [show θ_lo - 1 / 2 = -(δ_max / 2) by linarith [hθ_lo_eq], abs_neg,
        abs_of_pos (by linarith)]
  have habs_hi_half : |θ_hi - 1 / 2| = δ_max / 2 := by
    rw [show θ_hi - 1 / 2 = δ_max / 2 by linarith [hθ_hi_eq],
        abs_of_pos (by linarith)]
  have habs_hi_lo : |θ_hi - θ_lo| = δ_max := by
    rw [show θ_hi - θ_lo = δ_max by linarith [hθ_lo_eq, hθ_hi_eq],
        abs_of_pos hδ_pos]

  have hη₀_nn : 0 ≤ η₀ := by positivity
  have hη₁_nn : 0 ≤ η₁ := by positivity
  have hR₀Vδ_nn : 0 ≤ R₀ * V_inf * δ_max := by positivity
  have hLip₀ : 64 * R₀ * η₀ ≤ μ_half := by
    have heq : 64 * R₀ * η₀ = 32 * (R₀ * V_inf * δ_max) := by dsimp only [η₀]; ring
    linarith
  have hLip₁ : 64 * R₀ * η₁ ≤ μ_half / 2 := by
    have heq : 64 * R₀ * η₁ = 64 * (R₀ * V_inf * δ_max) := by dsimp only [η₁]; ring
    linarith

  have hDist_lo_half : ∀ m : ℕ,
      dist ((VOf θ_lo).getD m (0, 0)) ((VOf (1 / 2)).getD m (0, 0)) ≤ η₀ := by
    intro m
    calc dist ((VOf θ_lo).getD m (0, 0)) ((VOf (1 / 2)).getD m (0, 0))
        ≤ V_inf * |θ_lo - 1 / 2| := hVertDist (1 / 2) θ_lo m
      _ = η₀ := by rw [habs_lo_half]; dsimp only [η₀]; ring

  have hDist_hi_half : ∀ m : ℕ,
      dist ((VOf θ_hi).getD m (0, 0)) ((VOf (1 / 2)).getD m (0, 0)) ≤ η₀ := by
    intro m
    calc dist ((VOf θ_hi).getD m (0, 0)) ((VOf (1 / 2)).getD m (0, 0))
        ≤ V_inf * |θ_hi - 1 / 2| := hVertDist (1 / 2) θ_hi m
      _ = η₀ := by rw [habs_hi_half]; dsimp only [η₀]; ring

  have hDist_hi_lo : ∀ m : ℕ,
      dist ((VOf θ_hi).getD m (0, 0)) ((VOf θ_lo).getD m (0, 0)) ≤ η₁ := by
    intro m
    calc dist ((VOf θ_hi).getD m (0, 0)) ((VOf θ_lo).getD m (0, 0))
        ≤ V_inf * |θ_hi - θ_lo| := hVertDist θ_lo θ_hi m
      _ = η₁ := by rw [habs_hi_lo]

  refine ⟨ε₁, μ_half, η₀, η₁,
    ⟨mul_pos hε hδ_pos, by
      have hle : ε * δ_max ≤ ε * (1 / 8) := mul_le_mul_of_nonneg_left hδ_le_eighth (le_of_lt hε)
      dsimp only [ε₁]; linarith⟩,
    hμ_pos, hη₀_nn, hη₁_nn, hLip₀, hLip₁,
    hLerpLen (1 / 2), hLerpLen θ_lo, hLerpLen θ_hi,
    fun m => ⟨hDist_lo_half m, hRimFix (1 / 2) hHalf_Icc θ_lo m⟩,
    fun m => ⟨hDist_hi_lo m, hRimFix θ_lo hLo_Icc θ_hi m⟩,
    fun h0_h hL_h h0_lo hL_lo h0_hi hL_hi => by
      rcases hEndsOrthoPair (1 / 2) θ_lo h0_h hL_h h0_lo hL_lo with ⟨h1, h2⟩
      rcases hEndsOrthoPair θ_lo θ_hi h0_lo hL_lo h0_hi hL_hi with ⟨h3, h4⟩
      exact ⟨h1, h2, h3, h4⟩,
    ?_, ?_⟩
  · intro e he
    refine ⟨hμ_le_all e he, ?_, ?_⟩
    · exact hDetPerturb μ_half η₀
        (V_half.getD e.1 (0, 0)) (V_half.getD e.2.1 (0, 0)) (V_half.getD e.2.2 (0, 0))
        ((VOf θ_lo).getD e.1 (0, 0)) ((VOf θ_lo).getD e.2.1 (0, 0)) ((VOf θ_lo).getD e.2.2 (0, 0))
        hμ_pos hη₀_nn hLip₀
        (hVertSq (1 / 2) hHalf_Icc e.1)
        (hVertSq (1 / 2) hHalf_Icc e.2.1)
        (hVertSq (1 / 2) hHalf_Icc e.2.2)
        (hμ_le_all e he)
        (hDist_lo_half e.1) (hDist_lo_half e.2.1) (hDist_lo_half e.2.2)
    · exact hDetPerturb μ_half η₀
        (V_half.getD e.1 (0, 0)) (V_half.getD e.2.1 (0, 0)) (V_half.getD e.2.2 (0, 0))
        ((VOf θ_hi).getD e.1 (0, 0)) ((VOf θ_hi).getD e.2.1 (0, 0)) ((VOf θ_hi).getD e.2.2 (0, 0))
        hμ_pos hη₀_nn hLip₀
        (hVertSq (1 / 2) hHalf_Icc e.1)
        (hVertSq (1 / 2) hHalf_Icc e.2.1)
        (hVertSq (1 / 2) hHalf_Icc e.2.2)
        (hμ_le_all e he)
        (hDist_hi_half e.1) (hDist_hi_half e.2.1) (hDist_hi_half e.2.2)
  · intro e he
    have he_full : e ∈ idxTris_full := List.mem_append_right _ he
    have hdet_lo_e : μ_half / 2 ≤
        det2D ((annEvalIdxTri (VOf θ_lo) e).2.1 - (annEvalIdxTri (VOf θ_lo) e).1)
              ((annEvalIdxTri (VOf θ_lo) e).2.2 - (annEvalIdxTri (VOf θ_lo) e).1) :=
      hDetPerturb μ_half η₀
        (V_half.getD e.1 (0, 0)) (V_half.getD e.2.1 (0, 0)) (V_half.getD e.2.2 (0, 0))
        ((VOf θ_lo).getD e.1 (0, 0)) ((VOf θ_lo).getD e.2.1 (0, 0)) ((VOf θ_lo).getD e.2.2 (0, 0))
        hμ_pos hη₀_nn hLip₀
        (hVertSq (1 / 2) hHalf_Icc e.1)
        (hVertSq (1 / 2) hHalf_Icc e.2.1)
        (hVertSq (1 / 2) hHalf_Icc e.2.2)
        (hμ_le_all e he_full)
        (hDist_lo_half e.1) (hDist_lo_half e.2.1) (hDist_lo_half e.2.2)
    have hdet_hi_e : μ_half / 2 ≤
        det2D ((annEvalIdxTri (VOf θ_hi) e).2.1 - (annEvalIdxTri (VOf θ_hi) e).1)
              ((annEvalIdxTri (VOf θ_hi) e).2.2 - (annEvalIdxTri (VOf θ_hi) e).1) :=
      hDetPerturb μ_half η₀
        (V_half.getD e.1 (0, 0)) (V_half.getD e.2.1 (0, 0)) (V_half.getD e.2.2 (0, 0))
        ((VOf θ_hi).getD e.1 (0, 0)) ((VOf θ_hi).getD e.2.1 (0, 0)) ((VOf θ_hi).getD e.2.2 (0, 0))
        hμ_pos hη₀_nn hLip₀
        (hVertSq (1 / 2) hHalf_Icc e.1)
        (hVertSq (1 / 2) hHalf_Icc e.2.1)
        (hVertSq (1 / 2) hHalf_Icc e.2.2)
        (hμ_le_all e he_full)
        (hDist_hi_half e.1) (hDist_hi_half e.2.1) (hDist_hi_half e.2.2)
    exact hLexPerturb (μ_half / 2) η₁
      ((VOf θ_lo).getD e.1 (0, 0)) ((VOf θ_lo).getD e.2.1 (0, 0)) ((VOf θ_lo).getD e.2.2 (0, 0))
      ((VOf θ_hi).getD e.1 (0, 0)) ((VOf θ_hi).getD e.2.1 (0, 0)) ((VOf θ_hi).getD e.2.2 (0, 0))
      (by linarith) hη₁_nn hLip₁
      (hVertSq θ_lo hLo_Icc e.1)
      (hVertSq θ_lo hLo_Icc e.2.1)
      (hVertSq θ_lo hLo_Icc e.2.2)
      hdet_lo_e
      (lt_of_lt_of_le (by linarith : 0 < μ_half / 2) hdet_hi_e)
      (hDist_hi_lo e.1) (hDist_hi_lo e.2.1) (hDist_hi_lo e.2.2)


theorem ann_kf_slice_global_lipschitz_contraction : ∀ (R₀ μ₀ η : ℝ) (V_src V_dst : List (ℝ × ℝ)) (idxTris : List (ℕ × ℕ × ℕ)),
      0 < R₀ →
      0 < μ₀ →
      0 ≤ η →
      64 * R₀ * η ≤ μ₀ →
      V_src.Nodup →
      (∀ e ∈ idxTris,
        e.1 < V_src.length ∧ e.2.1 < V_src.length ∧ e.2.2 < V_src.length ∧
        μ₀ ≤ det2D ((annEvalIdxTri V_src e).2.1 - (annEvalIdxTri V_src e).1)
                   ((annEvalIdxTri V_src e).2.2 - (annEvalIdxTri V_src e).1)) →
      (⋃ e ∈ idxTris, triHull2D (annEvalIdxTri V_src e)) = closedSquare2 R₀ →
      (∀ e₁ ∈ idxTris, ∀ e₂ ∈ idxTris,
        triHull2D (annEvalIdxTri V_src e₁) ∩ triHull2D (annEvalIdxTri V_src e₂) =
          convexHull ℝ
            (({V_src.getD e₁.1 (0, 0), V_src.getD e₁.2.1 (0, 0), V_src.getD e₁.2.2 (0, 0)} : Set (ℝ × ℝ)) ∩
             {V_src.getD e₂.1 (0, 0), V_src.getD e₂.2.1 (0, 0), V_src.getD e₂.2.2 (0, 0)})) →
      (∀ m : ℕ,
        dist (V_dst.getD m (0, 0)) (V_src.getD m (0, 0)) ≤ η ∧
        (max (|(V_src.getD m (0, 0)).1|) (|(V_src.getD m (0, 0)).2|) = R₀ →
          V_dst.getD m (0, 0) = V_src.getD m (0, 0))) →
      ∃ (G Ψ : ℝ → ℝ × ℝ → ℝ × ℝ),
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ idxTris, ∀ p ∈ triHull2D (annEvalIdxTri V_src e),
          let ka := V_src.getD e.1 (0, 0)
          let kb := V_src.getD e.2.1 (0, 0)
          let kc := V_src.getD e.2.2 (0, 0)
          let s_src := annLexSortTriple ka kb kc ka kb kc
          let s_dst := annLexSortTriple ka kb kc
            (V_dst.getD e.1 (0, 0)) (V_dst.getD e.2.1 (0, 0)) (V_dst.getD e.2.2 (0, 0))
          G lam p = annKfSliceDisp s_src.1 s_src.2.1 s_src.2.2
            (s_dst.1 - s_src.1) (s_dst.2.1 - s_src.2.1) (s_dst.2.2 - s_src.2.2) lam p) ∧
        (∀ p : ℝ × ℝ, G 0 p = (0, 0) ∧ Ψ 0 p = p) ∧
        (∀ lam : ℝ, ∀ p : ℝ × ℝ, R₀ ≤ max (|p.1|) (|p.2|) → G lam p = (0, 0) ∧ Ψ lam p = p) ∧
        (∀ lam : ℝ, ∀ p : ℝ × ℝ, Ψ lam (p + G lam p) = p) ∧
        (∀ lam : ℝ, ∀ w : ℝ × ℝ, Ψ lam w + G lam (Ψ lam w) = w) ∧
        (∀ lam₁ lam₂ : ℝ, ∀ p₁ p₂ : ℝ × ℝ,
          dist (G lam₁ p₁) (G lam₂ p₂) ≤ (1 / 2) * dist p₁ p₂ + 3 * η * |lam₁ - lam₂|) ∧
        (∀ lam₁ lam₂ : ℝ, ∀ w₁ w₂ : ℝ × ℝ,
          dist (Ψ lam₁ w₁) (Ψ lam₂ w₂) ≤ 2 * dist w₁ w₂ + 6 * η * |lam₁ - lam₂|) ∧
        (∀ e ∈ idxTris, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          let t_src := annEvalIdxTri V_src e
          let t_dst := annEvalIdxTri V_dst e
          (α • t_src.1 + β • t_src.2.1 + γ • t_src.2.2) +
            G 1 (α • t_src.1 + β • t_src.2.1 + γ • t_src.2.2) =
            α • t_dst.1 + β • t_dst.2.1 + γ • t_dst.2.2) :=
by
  intro R₀ μ₀ η V_src V_dst idxTris hR₀ hμ₀ hη hLipBound hNodup hIdx hCov hConf hPert
  classical

  
  
  
  have hMaxLip : ∀ (c x y : ℝ), |max c x - max c y| ≤ |x - y| := by
    intro c x y
    rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy <;>
      simp only [max_eq_left, max_eq_right, hx, hy] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

  have hMinLip : ∀ (c x y : ℝ), |min c x - min c y| ≤ |x - y| := by
    intro c x y
    rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

  have hMinLipR : ∀ (c x y : ℝ), |min x c - min y c| ≤ |x - y| := by
    intro c x y
    rw [min_comm x c, min_comm y c]
    exact hMinLip c x y

  have hLinCombDist : ∀ (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (d₁ d₂ d₃ : ℝ × ℝ),
      ‖d₁‖ ≤ η → ‖d₂‖ ≤ η → ‖d₃‖ ≤ η →
      dist (a₁ • d₁ + a₂ • d₂ + a₃ • d₃) (b₁ • d₁ + b₂ • d₂ + b₃ • d₃) ≤
        (|a₁ - b₁| + |a₂ - b₂| + |a₃ - b₃|) * η := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ d₁ d₂ d₃ hd₁ hd₂ hd₃
    have hdiff :
        (a₁ • d₁ + a₂ • d₂ + a₃ • d₃) - (b₁ • d₁ + b₂ • d₂ + b₃ • d₃) =
          (a₁ - b₁) • d₁ + (a₂ - b₂) • d₂ + (a₃ - b₃) • d₃ := by
      ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [dist_eq_norm, hdiff]
    calc ‖(a₁ - b₁) • d₁ + (a₂ - b₂) • d₂ + (a₃ - b₃) • d₃‖
        ≤ ‖(a₁ - b₁) • d₁ + (a₂ - b₂) • d₂‖ + ‖(a₃ - b₃) • d₃‖ := norm_add_le _ _
      _ ≤ ‖(a₁ - b₁) • d₁‖ + ‖(a₂ - b₂) • d₂‖ + ‖(a₃ - b₃) • d₃‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = |a₁ - b₁| * ‖d₁‖ + |a₂ - b₂| * ‖d₂‖ + |a₃ - b₃| * ‖d₃‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ |a₁ - b₁| * η + |a₂ - b₂| * η + |a₃ - b₃| * η :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hd₁ (abs_nonneg _))
                        (mul_le_mul_of_nonneg_left hd₂ (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left hd₃ (abs_nonneg _))
      _ = (|a₁ - b₁| + |a₂ - b₂| + |a₃ - b₃|) * η := by ring

  have hDet2DBound : ∀ (u v : ℝ × ℝ) (A B : ℝ),
      0 ≤ A → 0 ≤ B → |u.1| ≤ A → |u.2| ≤ A → |v.1| ≤ B → |v.2| ≤ B →
      |det2D u v| ≤ 2 * A * B := by
    intro u v A B hA hB hu1 hu2 hv1 hv2
    unfold det2D
    calc |u.1 * v.2 - u.2 * v.1|
        ≤ |u.1 * v.2| + |u.2 * v.1| := abs_sub _ _
      _ = |u.1| * |v.2| + |u.2| * |v.1| := by rw [abs_mul, abs_mul]
      _ ≤ A * B + A * B :=
          add_le_add
            (mul_le_mul hu1 hv2 (abs_nonneg _) hA)
            (mul_le_mul hu2 hv1 (abs_nonneg _) hA)
      _ = 2 * A * B := by ring

  
  
  
  have hLexIrrefl : ∀ p : ℝ × ℝ, ¬ LexLt2D p p := by
    intro p hp
    rcases hp with h1 | ⟨_, h2⟩ <;> linarith

  have hLexAsymm : ∀ {p q : ℝ × ℝ}, LexLt2D p q → ¬ LexLt2D q p := by
    rintro p q (h1 | ⟨h1, h2⟩) (g1 | ⟨g1, g2⟩) <;> linarith

  have hLexTrans : ∀ {p q r : ℝ × ℝ}, LexLt2D p q → LexLt2D q r → LexLt2D p r := by
    rintro p q r (h1 | ⟨h1, h2⟩) (g1 | ⟨g1, g2⟩)
    · left; linarith
    · left; linarith
    · left; linarith
    · right; exact ⟨by linarith, by linarith⟩

  have hLexTrichot : ∀ {p q : ℝ × ℝ}, p ≠ q → LexLt2D p q ∨ LexLt2D q p := by
    intro p q hne
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lt_trichotomy p.2 q.2 with hlt2 | heq2 | hgt2
      · exact Or.inl (Or.inr ⟨heq, hlt2⟩)
      · exact False.elim (hne (Prod.ext heq heq2))
      · exact Or.inr (Or.inr ⟨heq.symm, hgt2⟩)
    · exact Or.inr (Or.inl hgt)

  have hSortMap : ∀ {α β : Type} (f : α → β) (ka kb kc : ℝ × ℝ) (a b c : α),
      annLexSortTriple ka kb kc (f a) (f b) (f c) =
        (f (annLexSortTriple ka kb kc a b c).1,
         f (annLexSortTriple ka kb kc a b c).2.1,
         f (annLexSortTriple ka kb kc a b c).2.2) := by
    intro α β f ka kb kc a b c
    dsimp only [annLexSortTriple]
    split_ifs <;> rfl

  have hSortSet : ∀ {α : Type} (ka kb kc : ℝ × ℝ) (a b c : α),
      ({(annLexSortTriple ka kb kc a b c).1,
        (annLexSortTriple ka kb kc a b c).2.1,
        (annLexSortTriple ka kb kc a b c).2.2} : Set α) = {a, b, c} := by
    intro α ka kb kc a b c
    dsimp only [annLexSortTriple]
    split_ifs <;> (ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; try tauto)

  have hSortLin : ∀ (ka kb kc : ℝ × ℝ) (α β γ : ℝ) (ua ub uc : ℝ × ℝ),
      let w := annLexSortTriple ka kb kc α β γ
      let u := annLexSortTriple ka kb kc ua ub uc
      (0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2) ∧
      w.1 + w.2.1 + w.2.2 = α + β + γ ∧
      w.1 • u.1 + w.2.1 • u.2.1 + w.2.2 • u.2.2 = α • ua + β • ub + γ • uc := by
    intro ka kb kc α β γ ua ub uc
    dsimp only [annLexSortTriple]
    split_ifs <;>
      refine ⟨fun h1 h2 h3 => ⟨?_, ?_, ?_⟩, by ring,
        by ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring⟩ <;>
      assumption

  have hSortOrdDet : ∀ (ka kb kc : ℝ × ℝ),
      0 < det2D (kb - ka) (kc - ka) →
      let s := annLexSortTriple ka kb kc ka kb kc
      LexLt2D s.1 s.2.1 ∧ LexLt2D s.2.1 s.2.2 ∧ LexLt2D s.1 s.2.2 ∧
      |det2D (s.2.1 - s.1) (s.2.2 - s.1)| = det2D (kb - ka) (kc - ka) := by
    intro ka kb kc hpos
    have h_ab_ne : ka ≠ kb := by
      rintro rfl
      simp [det2D] at hpos
    have h_bc_ne : kb ≠ kc := by
      rintro rfl
      have h0 : det2D (kb - ka) (kb - ka) = 0 := by unfold det2D; ring
      linarith
    have h_ac_ne : ka ≠ kc := by
      rintro rfl
      simp [det2D] at hpos
    dsimp only [annLexSortTriple]
    split_ifs with h1 h2 h3 h4 h5 <;> simp only [decide_eq_true_eq] at *
    · exact ⟨h1, h2, hLexTrans h1 h2, abs_of_pos hpos⟩
    · have hcb : LexLt2D kc kb := (hLexTrichot h_bc_ne).resolve_left h2
      have hdet : det2D (kc - ka) (kb - ka) = -det2D (kb - ka) (kc - ka) := by
        unfold det2D; simp; ring
      exact ⟨h3, hcb, h1, by rw [hdet, abs_neg, abs_of_pos hpos]⟩
    · have hca : LexLt2D kc ka := (hLexTrichot h_ac_ne).resolve_left h3
      have hdet : det2D (ka - kc) (kb - kc) = det2D (kb - ka) (kc - ka) := by
        unfold det2D; simp; ring
      exact ⟨hca, h1, hLexTrans hca h1, by rw [hdet, abs_of_pos hpos]⟩
    · have hba : LexLt2D kb ka := (hLexTrichot h_ab_ne).resolve_left h1
      have hdet : det2D (ka - kb) (kc - kb) = -det2D (kb - ka) (kc - ka) := by
        unfold det2D; simp; ring
      exact ⟨hba, h4, hLexTrans hba h4, by rw [hdet, abs_neg, abs_of_pos hpos]⟩
    · have hba : LexLt2D kb ka := (hLexTrichot h_ab_ne).resolve_left h1
      have hca : LexLt2D kc ka := (hLexTrichot h_ac_ne).resolve_left h4
      have hdet : det2D (kc - kb) (ka - kb) = det2D (kb - ka) (kc - ka) := by
        unfold det2D; simp; ring
      exact ⟨h5, hca, hba, by rw [hdet, abs_of_pos hpos]⟩
    · have hba : LexLt2D kb ka := (hLexTrichot h_ab_ne).resolve_left h1
      have hca : LexLt2D kc ka := (hLexTrichot h_ac_ne).resolve_left h4
      have hcb : LexLt2D kc kb := (hLexTrichot h_bc_ne).resolve_left h5
      have hdet : det2D (kb - kc) (ka - kc) = -det2D (kb - ka) (kc - ka) := by
        unfold det2D; simp; ring
      exact ⟨hcb, hba, hca, by rw [hdet, abs_neg, abs_of_pos hpos]⟩

  
  
  
  have hHull3 : ∀ (u₀ u₁ u₂ p : ℝ × ℝ),
      p ∈ convexHull ℝ ({u₀, u₁, u₂} : Set (ℝ × ℝ)) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • u₀ + β • u₁ + γ • u₂ := by
    intro u₀ u₁ u₂ p
    let H : Set (ℝ × ℝ) :=
      {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        q = α • u₀ + β • u₁ + γ • u₂}
    constructor
    · have hSub : ({u₀, u₁, u₂} : Set (ℝ × ℝ)) ⊆ H := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvH : Convex ℝ H := by
        rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
               y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          by nlinarith, by nlinarith, by nlinarith,
          by linear_combination a * hsum₁ + b * hsum₂ + hab, ?_⟩
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact fun hp => convexHull_min hSub hConvH hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hC_conv : Convex ℝ (convexHull ℝ ({u₀, u₁, u₂} : Set (ℝ × ℝ))) :=
        convex_convexHull ℝ _
      have hu₀ : u₀ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hu₁ : u₁ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hu₂ : u₂ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hβγ0 | hβγ_pos
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        rw [hα1, hβ0, hγ0]
        simpa using hu₀
      · let s := β + γ
        have hs_pos : 0 < s := hβγ_pos
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        let q₁₂ := (β / s) • u₁ + (γ / s) • u₂
        have hq₁₂ : q₁₂ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set (ℝ × ℝ)) :=
          hC_conv hu₁ hu₂ (div_nonneg hβ (le_of_lt hs_pos)) (div_nonneg hγ (le_of_lt hs_pos))
            (by dsimp [s]; field_simp [hs_ne])
        have hEq : α • u₀ + β • u₁ + γ • u₂ = α • u₀ + s • q₁₂ := by
          dsimp only [q₁₂]
          ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hs_ne] <;> ring
        rw [hEq]
        exact hC_conv hu₀ hq₁₂ hα (le_of_lt hs_pos) (by dsimp [s]; linarith)

  have hBaryUnique : ∀ (U V W : ℝ × ℝ),
      det2D (V - U) (W - U) ≠ 0 →
      ∀ (wU wV wW : ℝ), wU + wV + wW = 1 →
      annBary2 U V W (wU • U + wV • V + wW • W) = (wU, wV, wW) := by
    intro U V W hD wU wV wW hw
    let p := wU • U + wV • V + wW • W
    have hwU : wU = 1 - wV - wW := by linarith
    have h1 : det2D (p - U) (W - U) = wV * det2D (V - U) (W - U) := by
      dsimp only [p]
      rw [hwU]
      unfold det2D
      simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have h2 : det2D (V - U) (p - U) = wW * det2D (V - U) (W - U) := by
      dsimp only [p]
      rw [hwU]
      unfold det2D
      simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    change annBary2 U V W p = (wU, wV, wW)
    unfold annBary2
    dsimp only
    rw [h1, h2, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ hD]
    ext <;> simp [hwU]

  have hBaryAff : ∀ (U V W p q : ℝ × ℝ) (s t : ℝ), s + t = 1 →
      (annBary2 U V W (s • p + t • q)).1 = s * (annBary2 U V W p).1 + t * (annBary2 U V W q).1 ∧
      (annBary2 U V W (s • p + t • q)).2.1 = s * (annBary2 U V W p).2.1 + t * (annBary2 U V W q).2.1 ∧
      (annBary2 U V W (s • p + t • q)).2.2 = s * (annBary2 U V W p).2.2 + t * (annBary2 U V W q).2.2 := by
    intro U V W p q s t hst
    have hs : s = 1 - t := by linarith
    unfold annBary2 det2D
    dsimp only
    rw [hs]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  
  
  
  let N : ℕ := V_src.length
  let v_src : ℕ → ℝ × ℝ := fun m => V_src.getD m (0, 0)
  let v_dst : ℕ → ℝ × ℝ := fun m => V_dst.getD m (0, 0)

  let disp : (ℕ × ℕ × ℕ) → ℝ → ℝ × ℝ → ℝ × ℝ := fun e lam p =>
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    let s_src := annLexSortTriple ka kb kc ka kb kc
    let s_dst := annLexSortTriple ka kb kc (v_dst e.1) (v_dst e.2.1) (v_dst e.2.2)
    annKfSliceDisp s_src.1 s_src.2.1 s_src.2.2
      (s_dst.1 - s_src.1) (s_dst.2.1 - s_src.2.1) (s_dst.2.2 - s_src.2.2) lam p

  have hTriSubSq : ∀ e ∈ idxTris, triHull2D (annEvalIdxTri V_src e) ⊆ closedSquare2 R₀ := by
    intro e he p hp
    rw [← hCov]
    exact Set.mem_biUnion he hp

  let S_ge : ℕ → Finset ℕ := fun m =>
    (Finset.range N).filter (fun r => r = m ∨ LexLt2D (v_src m) (v_src r))
  let S_gt : ℕ → Finset ℕ := fun m =>
    (Finset.range N).filter (fun r => LexLt2D (v_src m) (v_src r))
  let F_op : ℝ → (ℕ → ℝ) → ℝ × ℝ := fun lam γ =>
    ∑ m ∈ Finset.range N,
      (min lam (∑ r ∈ S_ge m, γ r) - min lam (∑ r ∈ S_gt m, γ r)) • (v_dst m - v_src m)

  let γ_of : (ℕ × ℕ × ℕ) → ℝ × ℝ → ℕ → ℝ := fun e q r =>
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    let idx := annLexSortTriple ka kb kc e.1 e.2.1 e.2.2
    let s_src := annLexSortTriple ka kb kc ka kb kc
    let b := annBary2 s_src.1 s_src.2.1 s_src.2.2 q
    (if r = idx.1 then b.1 else 0) +
    (if r = idx.2.1 then b.2.1 else 0) +
    (if r = idx.2.2 then b.2.2 else 0)

  have hGammaSum : ∀ (e : ℕ × ℕ × ℕ) (q : ℝ × ℝ) (A : Finset ℕ),
      let ka := v_src e.1
      let kb := v_src e.2.1
      let kc := v_src e.2.2
      let idx := annLexSortTriple ka kb kc e.1 e.2.1 e.2.2
      let s_src := annLexSortTriple ka kb kc ka kb kc
      let b := annBary2 s_src.1 s_src.2.1 s_src.2.2 q
      (∑ r ∈ A, γ_of e q r) =
        (if idx.1 ∈ A then b.1 else 0) +
        (if idx.2.1 ∈ A then b.2.1 else 0) +
        (if idx.2.2 ∈ A then b.2.2 else 0) := by
    intro e q A
    dsimp only [γ_of]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']

  have hTriBaryMem : ∀ e ∈ idxTris, ∀ p ∈ triHull2D (annEvalIdxTri V_src e),
      let ka := v_src e.1
      let kb := v_src e.2.1
      let kc := v_src e.2.2
      let s_src := annLexSortTriple ka kb kc ka kb kc
      let b := annBary2 s_src.1 s_src.2.1 s_src.2.2 p
      0 ≤ b.1 ∧ 0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ b.1 + b.2.1 + b.2.2 = 1 ∧
      p = b.1 • s_src.1 + b.2.1 • s_src.2.1 + b.2.2 • s_src.2.2 := by
    intro e he p hp
    rcases hIdx e he with ⟨_, _, _, hμ_le⟩
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    have hpos : 0 < det2D (kb - ka) (kc - ka) :=
      lt_of_lt_of_le hμ₀ hμ_le
    let s_src := annLexSortTriple ka kb kc ka kb kc
    have hOrd := hSortOrdDet ka kb kc hpos
    have hD_ne : det2D (s_src.2.1 - s_src.1) (s_src.2.2 - s_src.1) ≠ 0 := by
      intro h0
      have habs : |det2D (s_src.2.1 - s_src.1) (s_src.2.2 - s_src.1)| =
          det2D (kb - ka) (kc - ka) := hOrd.2.2.2
      rw [h0, abs_zero] at habs
      linarith [hpos]
    have hp_hull : p ∈ convexHull ℝ ({s_src.1, s_src.2.1, s_src.2.2} : Set (ℝ × ℝ)) := by
      dsimp only [s_src]
      rw [hSortSet ka kb kc ka kb kc]
      exact hp
    obtain ⟨wU, wV, wW, hwU, hwV, hwW, hwsum, hp_eq⟩ := (hHull3 _ _ _ p).mp hp_hull
    have hb_eq : annBary2 s_src.1 s_src.2.1 s_src.2.2 p = (wU, wV, wW) := by
      rw [hp_eq]
      exact hBaryUnique s_src.1 s_src.2.1 s_src.2.2 hD_ne wU wV wW hwsum
    dsimp only
    rw [hb_eq]
    exact ⟨hwU, hwV, hwW, hwsum, hp_eq⟩

  have hDispTailEq : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ idxTris,
      ∀ p ∈ triHull2D (annEvalIdxTri V_src e),
      disp e lam p = F_op lam (γ_of e p) := by
    intro lam hlam e he p hp
    rcases hIdx e he with ⟨he1, he2, he3, hμ_le⟩
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    have hpos : 0 < det2D (kb - ka) (kc - ka) :=
      lt_of_lt_of_le hμ₀ hμ_le
    let idx := annLexSortTriple ka kb kc e.1 e.2.1 e.2.2
    let s_src := annLexSortTriple ka kb kc ka kb kc
    let s_dst := annLexSortTriple ka kb kc (v_dst e.1) (v_dst e.2.1) (v_dst e.2.2)
    have hs_src_eq : s_src = (v_src idx.1, v_src idx.2.1, v_src idx.2.2) :=
      hSortMap v_src ka kb kc e.1 e.2.1 e.2.2
    have hs_dst_eq : s_dst = (v_dst idx.1, v_dst idx.2.1, v_dst idx.2.2) :=
      hSortMap v_dst ka kb kc e.1 e.2.1 e.2.2
    have hOrd : LexLt2D s_src.1 s_src.2.1 ∧ LexLt2D s_src.2.1 s_src.2.2 ∧
        LexLt2D s_src.1 s_src.2.2 ∧
        |det2D (s_src.2.1 - s_src.1) (s_src.2.2 - s_src.1)| = det2D (kb - ka) (kc - ka) :=
      hSortOrdDet ka kb kc hpos
    rcases hOrd with ⟨hUV, hVW, hUW, _⟩
    let b := annBary2 s_src.1 s_src.2.1 s_src.2.2 p
    have hGS : ∀ A : Finset ℕ,
        (∑ r ∈ A, γ_of e p r) =
          (if idx.1 ∈ A then b.1 else 0) +
          (if idx.2.1 ∈ A then b.2.1 else 0) +
          (if idx.2.2 ∈ A then b.2.2 else 0) :=
      fun A => hGammaSum e p A
    have hUV_ne : s_src.1 ≠ s_src.2.1 := fun h => hLexIrrefl _ (h ▸ hUV)
    have hVW_ne : s_src.2.1 ≠ s_src.2.2 := fun h => hLexIrrefl _ (h ▸ hVW)
    have hUW_ne : s_src.1 ≠ s_src.2.2 := fun h => hLexIrrefl _ (h ▸ hUW)
    have hiUV_ne : idx.1 ≠ idx.2.1 := by
      intro h; apply hUV_ne; rw [hs_src_eq, h]
    have hiVW_ne : idx.2.1 ≠ idx.2.2 := by
      intro h; apply hVW_ne; rw [hs_src_eq, h]
    have hiUW_ne : idx.1 ≠ idx.2.2 := by
      intro h; apply hUW_ne; rw [hs_src_eq, h]
    have hIdxSet : ({idx.1, idx.2.1, idx.2.2} : Set ℕ) = {e.1, e.2.1, e.2.2} :=
      hSortSet ka kb kc e.1 e.2.1 e.2.2
    have hBoundIdx : ∀ r ∈ ({idx.1, idx.2.1, idx.2.2} : Set ℕ), r < N := by
      intro r hr
      rw [hIdxSet] at hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    have hiU_lt : idx.1 < N := hBoundIdx idx.1 (by simp)
    have hiV_lt : idx.2.1 < N := hBoundIdx idx.2.1 (by simp)
    have hiW_lt : idx.2.2 < N := hBoundIdx idx.2.2 (by simp)
    let T : Finset ℕ := {idx.1, idx.2.1, idx.2.2}
    have hT_sub : T ⊆ Finset.range N := by
      intro r hr
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hr
      rw [Finset.mem_range]
      rcases hr with rfl | rfl | rfl <;> assumption
    have hZeroOff : ∀ m ∈ Finset.range N, m ∉ T →
        (min lam (∑ r ∈ S_ge m, γ_of e p r) - min lam (∑ r ∈ S_gt m, γ_of e p r)) •
          (v_dst m - v_src m) = 0 := by
      intro m _ hm_not
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
      rcases hm_not with ⟨hmU, hmV, hmW⟩
      have hSameMem : ∀ r : ℕ, r ≠ m → (r ∈ S_ge m ↔ r ∈ S_gt m) := by
        intro r hrm
        simp [S_ge, S_gt, hrm]
      have hSumEq : (∑ r ∈ S_ge m, γ_of e p r) = (∑ r ∈ S_gt m, γ_of e p r) := by
        rw [hGS (S_ge m), hGS (S_gt m)]
        simp only [hSameMem idx.1 (Ne.symm hmU),
                   hSameMem idx.2.1 (Ne.symm hmV),
                   hSameMem idx.2.2 (Ne.symm hmW)]
      rw [hSumEq, sub_self, zero_smul]
    have hiU_notin : idx.1 ∉ ({idx.2.1, idx.2.2} : Finset ℕ) := by
      simp [hiUV_ne, hiUW_ne]
    have hiV_notin : idx.2.1 ∉ ({idx.2.2} : Finset ℕ) := by
      simp [hiVW_ne]
    dsimp only [F_op]
    rw [← Finset.sum_subset hT_sub hZeroOff]
    dsimp only [T]
    rw [Finset.sum_insert hiU_notin, Finset.sum_insert hiV_notin, Finset.sum_singleton,
        ← add_assoc]
    have hBaryP : 0 ≤ b.1 ∧ 0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ b.1 + b.2.1 + b.2.2 = 1 ∧
        p = b.1 • s_src.1 + b.2.1 • s_src.2.1 + b.2.2 • s_src.2.2 :=
      hTriBaryMem e he p hp
    rcases hBaryP with ⟨hbU, hbV, hbW, hbsum, _⟩
    have hUV' : LexLt2D (v_src idx.1) (v_src idx.2.1) := by
      rw [hs_src_eq] at hUV; exact hUV
    have hVW' : LexLt2D (v_src idx.2.1) (v_src idx.2.2) := by
      rw [hs_src_eq] at hVW; exact hVW
    have hUW' : LexLt2D (v_src idx.1) (v_src idx.2.2) := by
      rw [hs_src_eq] at hUW; exact hUW
    have hSum_ge_U : (∑ r ∈ S_ge idx.1, γ_of e p r) = b.1 + b.2.1 + b.2.2 := by
      rw [hGS]
      have h1 : idx.1 ∈ S_ge idx.1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiU_lt, Or.inl rfl⟩
      have h2 : idx.2.1 ∈ S_ge idx.1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiV_lt, Or.inr hUV'⟩
      have h3 : idx.2.2 ∈ S_ge idx.1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiW_lt, Or.inr hUW'⟩
      simp only [h1, h2, h3, ↓reduceIte]
    have hSum_gt_U : (∑ r ∈ S_gt idx.1, γ_of e p r) = b.2.1 + b.2.2 := by
      rw [hGS]
      have h1 : idx.1 ∉ S_gt idx.1 := by simp [S_gt, hLexIrrefl]
      have h2 : idx.2.1 ∈ S_gt idx.1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiV_lt, hUV'⟩
      have h3 : idx.2.2 ∈ S_gt idx.1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiW_lt, hUW'⟩
      simp only [h1, h2, h3, ↓reduceIte, zero_add]
    have hSum_ge_V : (∑ r ∈ S_ge idx.2.1, γ_of e p r) = b.2.1 + b.2.2 := by
      rw [hGS]
      have h1 : idx.1 ∉ S_ge idx.2.1 := by
        simp [S_ge, hiUV_ne, hLexAsymm hUV']
      have h2 : idx.2.1 ∈ S_ge idx.2.1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiV_lt, Or.inl rfl⟩
      have h3 : idx.2.2 ∈ S_ge idx.2.1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiW_lt, Or.inr hVW'⟩
      simp only [h1, h2, h3, ↓reduceIte, zero_add]
    have hSum_gt_V : (∑ r ∈ S_gt idx.2.1, γ_of e p r) = b.2.2 := by
      rw [hGS]
      have h1 : idx.1 ∉ S_gt idx.2.1 := by simp [S_gt, hLexAsymm hUV']
      have h2 : idx.2.1 ∉ S_gt idx.2.1 := by simp [S_gt, hLexIrrefl]
      have h3 : idx.2.2 ∈ S_gt idx.2.1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiW_lt, hVW'⟩
      simp only [h1, h2, h3, ↓reduceIte, zero_add]
    have hSum_ge_W : (∑ r ∈ S_ge idx.2.2, γ_of e p r) = b.2.2 := by
      rw [hGS]
      have h1 : idx.1 ∉ S_ge idx.2.2 := by simp [S_ge, hiUW_ne, hLexAsymm hUW']
      have h2 : idx.2.1 ∉ S_ge idx.2.2 := by simp [S_ge, hiVW_ne, hLexAsymm hVW']
      have h3 : idx.2.2 ∈ S_ge idx.2.2 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiW_lt, Or.inl rfl⟩
      simp only [h1, h2, h3, ↓reduceIte, zero_add]
    have hSum_gt_W : (∑ r ∈ S_gt idx.2.2, γ_of e p r) = 0 := by
      rw [hGS]
      have h1 : idx.1 ∉ S_gt idx.2.2 := by simp [S_gt, hLexAsymm hUW']
      have h2 : idx.2.1 ∉ S_gt idx.2.2 := by simp [S_gt, hLexAsymm hVW']
      have h3 : idx.2.2 ∉ S_gt idx.2.2 := by simp [S_gt, hLexIrrefl]
      simp only [h1, h2, h3, ↓reduceIte, add_zero]
    rw [hSum_ge_U, hSum_gt_U, hSum_ge_V, hSum_gt_V, hSum_ge_W, hSum_gt_W,
        min_eq_right hlam.1, sub_zero]
    have hcU : max 0 (lam - b.2.1 - b.2.2) = min lam (b.1 + b.2.1 + b.2.2) - min lam (b.2.1 + b.2.2) := by
      rw [hbsum, min_eq_left hlam.2]
      rcases le_total lam (b.2.1 + b.2.2) with hle | hle
      · rw [min_eq_left hle, max_eq_left (by linarith), sub_self]
      · rw [min_eq_right hle, max_eq_right (by linarith)]; ring
    have hcV : max 0 (min lam (b.2.1 + b.2.2) - b.2.2) = min lam (b.2.1 + b.2.2) - min lam b.2.2 := by
      rcases le_total lam b.2.2 with hle | hle
      · have hle2 : lam ≤ b.2.1 + b.2.2 := by linarith
        rw [min_eq_left hle2, min_eq_left hle, max_eq_left (by linarith), sub_self]
      · have hmin_ge : b.2.2 ≤ min lam (b.2.1 + b.2.2) := le_min hle (by linarith)
        rw [min_eq_right hle, max_eq_right (by linarith)]
    dsimp only [disp, annKfSliceDisp]
    change max 0 (lam - b.2.1 - b.2.2) • (s_dst.1 - s_src.1) +
           max 0 (min lam (b.2.1 + b.2.2) - b.2.2) • (s_dst.2.1 - s_src.2.1) +
           min lam b.2.2 • (s_dst.2.2 - s_src.2.2) = _
    rw [hcU, hcV, hs_src_eq, hs_dst_eq]

  have hGammaVert : ∀ e ∈ idxTris, ∀ v ∈ ({v_src e.1, v_src e.2.1, v_src e.2.2} : Set (ℝ × ℝ)),
      ∃ r < N, v = v_src r ∧ ∀ m : ℕ, γ_of e v m = if m = r then 1 else 0 := by
    intro e he v hv
    rcases hIdx e he with ⟨he1, he2, he3, hμ_le⟩
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    have hpos : 0 < det2D (kb - ka) (kc - ka) :=
      lt_of_lt_of_le hμ₀ hμ_le
    let idx := annLexSortTriple ka kb kc e.1 e.2.1 e.2.2
    let s_src := annLexSortTriple ka kb kc ka kb kc
    have hs_src_eq : s_src = (v_src idx.1, v_src idx.2.1, v_src idx.2.2) :=
      hSortMap v_src ka kb kc e.1 e.2.1 e.2.2
    have hOrd : LexLt2D s_src.1 s_src.2.1 ∧ LexLt2D s_src.2.1 s_src.2.2 ∧
        LexLt2D s_src.1 s_src.2.2 ∧
        |det2D (s_src.2.1 - s_src.1) (s_src.2.2 - s_src.1)| = det2D (kb - ka) (kc - ka) :=
      hSortOrdDet ka kb kc hpos
    rcases hOrd with ⟨hUV, hVW, hUW, habsD⟩
    have hD_ne : det2D (s_src.2.1 - s_src.1) (s_src.2.2 - s_src.1) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at habsD; linarith [hpos]
    have hiUV_ne : idx.1 ≠ idx.2.1 := by
      intro h; exact hLexIrrefl _ (by rw [hs_src_eq, h] at hUV; exact hUV)
    have hiVW_ne : idx.2.1 ≠ idx.2.2 := by
      intro h; exact hLexIrrefl _ (by rw [hs_src_eq, h] at hVW; exact hVW)
    have hiUW_ne : idx.1 ≠ idx.2.2 := by
      intro h; exact hLexIrrefl _ (by rw [hs_src_eq, h] at hUW; exact hUW)
    have hIdxSet : ({idx.1, idx.2.1, idx.2.2} : Set ℕ) = {e.1, e.2.1, e.2.2} :=
      hSortSet ka kb kc e.1 e.2.1 e.2.2
    have hBoundIdx : ∀ r ∈ ({idx.1, idx.2.1, idx.2.2} : Set ℕ), r < N := by
      intro r hr; rw [hIdxSet] at hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    have hv_sort : v ∈ ({s_src.1, s_src.2.1, s_src.2.2} : Set (ℝ × ℝ)) := by
      dsimp only [s_src]
      rwa [hSortSet ka kb kc ka kb kc]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_sort
    rcases hv_sort with rfl | rfl | rfl
    · refine ⟨idx.1, hBoundIdx idx.1 (by simp), by rw [hs_src_eq], fun m => ?_⟩
      have hb : annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.1 = (1, 0, 0) := by
        simpa using hBaryUnique s_src.1 s_src.2.1 s_src.2.2 hD_ne 1 0 0 (by ring)
      dsimp only [γ_of]
      change (if m = idx.1 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.1).1 else 0) +
             (if m = idx.2.1 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.1).2.1 else 0) +
             (if m = idx.2.2 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.1).2.2 else 0) = _
      rw [hb]
      simp
    · refine ⟨idx.2.1, hBoundIdx idx.2.1 (by simp), by rw [hs_src_eq], fun m => ?_⟩
      have hb : annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.2.1 = (0, 1, 0) := by
        simpa using hBaryUnique s_src.1 s_src.2.1 s_src.2.2 hD_ne 0 1 0 (by ring)
      dsimp only [γ_of]
      change (if m = idx.1 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.2.1).1 else 0) +
             (if m = idx.2.1 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.2.1).2.1 else 0) +
             (if m = idx.2.2 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.2.1).2.2 else 0) = _
      rw [hb]
      simp
    · refine ⟨idx.2.2, hBoundIdx idx.2.2 (by simp), by rw [hs_src_eq], fun m => ?_⟩
      have hb : annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.2.2 = (0, 0, 1) := by
        simpa using hBaryUnique s_src.1 s_src.2.1 s_src.2.2 hD_ne 0 0 1 (by ring)
      dsimp only [γ_of]
      change (if m = idx.1 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.2.2).1 else 0) +
             (if m = idx.2.1 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.2.2).2.1 else 0) +
             (if m = idx.2.2 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 s_src.2.2).2.2 else 0) = _
      rw [hb]
      simp

  have hGammaAff : ∀ (e : ℕ × ℕ × ℕ) (p q : ℝ × ℝ) (s t : ℝ), s + t = 1 →
      ∀ m : ℕ, γ_of e (s • p + t • q) m = s * γ_of e p m + t * γ_of e q m := by
    intro e p q s t hst m
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    let idx := annLexSortTriple ka kb kc e.1 e.2.1 e.2.2
    let s_src := annLexSortTriple ka kb kc ka kb kc
    rcases hBaryAff s_src.1 s_src.2.1 s_src.2.2 p q s t hst with ⟨ha1, ha2, ha3⟩
    dsimp only [γ_of]
    change (if m = idx.1 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 (s • p + t • q)).1 else 0) +
           (if m = idx.2.1 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 (s • p + t • q)).2.1 else 0) +
           (if m = idx.2.2 then (annBary2 s_src.1 s_src.2.1 s_src.2.2 (s • p + t • q)).2.2 else 0) = _
    rw [ha1, ha2, ha3]
    split_ifs <;> ring

  have hDispOverlap : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ e₁ ∈ idxTris, ∀ e₂ ∈ idxTris,
      ∀ p ∈ triHull2D (annEvalIdxTri V_src e₁) ∩ triHull2D (annEvalIdxTri V_src e₂),
      disp e₁ lam p = disp e₂ lam p := by
    intro lam hlam e₁ he₁ e₂ he₂ p ⟨hp₁, hp₂⟩
    rw [hDispTailEq lam hlam e₁ he₁ p hp₁, hDispTailEq lam hlam e₂ he₂ p hp₂]
    have hp_hull : p ∈ convexHull ℝ
        (({v_src e₁.1, v_src e₁.2.1, v_src e₁.2.2} : Set (ℝ × ℝ)) ∩
         {v_src e₂.1, v_src e₂.2.1, v_src e₂.2.2}) := by
      have hMem : p ∈ triHull2D (annEvalIdxTri V_src e₁) ∩ triHull2D (annEvalIdxTri V_src e₂) :=
        ⟨hp₁, hp₂⟩
      rwa [hConf e₁ he₁ e₂ he₂] at hMem
    have hGammaEq : γ_of e₁ p = γ_of e₂ p := by
      funext m
      let E_m : Set (ℝ × ℝ) := {q | γ_of e₁ q m = γ_of e₂ q m}
      have hConvE : Convex ℝ E_m := by
        intro q₁ hq₁ q₂ hq₂ a b _ _ hab
        change γ_of e₁ (a • q₁ + b • q₂) m = γ_of e₂ (a • q₁ + b • q₂) m
        rw [hGammaAff e₁ q₁ q₂ a b hab m, hGammaAff e₂ q₁ q₂ a b hab m]
        have hq₁' : γ_of e₁ q₁ m = γ_of e₂ q₁ m := hq₁
        have hq₂' : γ_of e₁ q₂ m = γ_of e₂ q₂ m := hq₂
        rw [hq₁', hq₂']
      have hSubE :
          (({v_src e₁.1, v_src e₁.2.1, v_src e₁.2.2} : Set (ℝ × ℝ)) ∩
           {v_src e₂.1, v_src e₂.2.1, v_src e₂.2.2}) ⊆ E_m := by
        rintro v ⟨hv₁, hv₂⟩
        obtain ⟨r₁, hr₁, hv_r₁, hγ₁⟩ := hGammaVert e₁ he₁ v hv₁
        obtain ⟨r₂, hr₂, hv_r₂, hγ₂⟩ := hGammaVert e₂ he₂ v hv₂
        have hget_eq : V_src[r₁]'hr₁ = V_src[r₂]'hr₂ := by
          have h1 : v_src r₁ = V_src[r₁]'hr₁ := List.getD_eq_getElem V_src (0, 0) hr₁
          have h2 : v_src r₂ = V_src[r₂]'hr₂ := List.getD_eq_getElem V_src (0, 0) hr₂
          rw [← h1, ← h2, ← hv_r₁, ← hv_r₂]
        have hr_eq : r₁ = r₂ := (hNodup.getElem_inj_iff).mp hget_eq
        change γ_of e₁ v m = γ_of e₂ v m
        rw [hγ₁ m, hγ₂ m, hr_eq]
      exact convexHull_min hSubE hConvE hp_hull
    rw [hGammaEq]

  have hDispZero : ∀ e ∈ idxTris, ∀ p ∈ triHull2D (annEvalIdxTri V_src e),
      disp e 0 p = (0, 0) := by
    intro e he p hp
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    let s_src := annLexSortTriple ka kb kc ka kb kc
    let s_dst := annLexSortTriple ka kb kc (v_dst e.1) (v_dst e.2.1) (v_dst e.2.2)
    let b := annBary2 s_src.1 s_src.2.1 s_src.2.2 p
    have hBaryP : 0 ≤ b.1 ∧ 0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ b.1 + b.2.1 + b.2.2 = 1 ∧
        p = b.1 • s_src.1 + b.2.1 • s_src.2.1 + b.2.2 • s_src.2.2 :=
      hTriBaryMem e he p hp
    rcases hBaryP with ⟨_, hbV, hbW, _, _⟩
    have hc1 : max 0 (0 - b.2.1 - b.2.2) = 0 :=
      max_eq_left (by linarith)
    have hc2 : max 0 (min 0 (b.2.1 + b.2.2) - b.2.2) = 0 := by
      rw [min_eq_left (by linarith)]
      exact max_eq_left (by linarith)
    have hc3 : min 0 b.2.2 = 0 := min_eq_left hbW
    dsimp only [disp, annKfSliceDisp]
    change max 0 (0 - b.2.1 - b.2.2) • (s_dst.1 - s_src.1) +
           max 0 (min 0 (b.2.1 + b.2.2) - b.2.2) • (s_dst.2.1 - s_src.2.1) +
           min 0 b.2.2 • (s_dst.2.2 - s_src.2.2) = (0, 0)
    rw [hc1, hc2, hc3, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
    rfl

  have hDispRim : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ idxTris,
      ∀ p ∈ triHull2D (annEvalIdxTri V_src e),
      max (|p.1|) (|p.2|) = R₀ → disp e lam p = (0, 0) := by
    intro lam hlam e he p hp hp_rim
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    let idx := annLexSortTriple ka kb kc e.1 e.2.1 e.2.2
    let s_src := annLexSortTriple ka kb kc ka kb kc
    let s_dst := annLexSortTriple ka kb kc (v_dst e.1) (v_dst e.2.1) (v_dst e.2.2)
    have hs_src_eq : s_src = (v_src idx.1, v_src idx.2.1, v_src idx.2.2) :=
      hSortMap v_src ka kb kc e.1 e.2.1 e.2.2
    have hs_dst_eq : s_dst = (v_dst idx.1, v_dst idx.2.1, v_dst idx.2.2) :=
      hSortMap v_dst ka kb kc e.1 e.2.1 e.2.2
    have hVertsInSq : ∀ Q ∈ ({s_src.1, s_src.2.1, s_src.2.2} : Set (ℝ × ℝ)),
        Q ∈ closedSquare2 R₀ := by
      intro Q hQ
      dsimp only [s_src] at hQ
      rw [hSortSet ka kb kc ka kb kc] at hQ
      exact hTriSubSq e he (subset_convexHull ℝ _ hQ)
    have hU_sq : s_src.1 ∈ closedSquare2 R₀ := hVertsInSq _ (by simp)
    have hV_sq : s_src.2.1 ∈ closedSquare2 R₀ := hVertsInSq _ (by simp)
    have hW_sq : s_src.2.2 ∈ closedSquare2 R₀ := hVertsInSq _ (by simp)
    let b := annBary2 s_src.1 s_src.2.1 s_src.2.2 p
    have hBaryP : 0 ≤ b.1 ∧ 0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ b.1 + b.2.1 + b.2.2 = 1 ∧
        p = b.1 • s_src.1 + b.2.1 • s_src.2.1 + b.2.2 • s_src.2.2 :=
      hTriBaryMem e he p hp
    rcases hBaryP with ⟨hbU, hbV, hbW, hbsum, hp_eq⟩
    have hp1_abs : |p.1| ≤ b.1 * |s_src.1.1| + b.2.1 * |s_src.2.1.1| + b.2.2 * |s_src.2.2.1| := by
      have hp1 : p.1 = b.1 * s_src.1.1 + b.2.1 * s_src.2.1.1 + b.2.2 * s_src.2.2.1 := by
        simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hp_eq
      rw [hp1]
      calc |b.1 * s_src.1.1 + b.2.1 * s_src.2.1.1 + b.2.2 * s_src.2.2.1|
          ≤ |b.1 * s_src.1.1 + b.2.1 * s_src.2.1.1| + |b.2.2 * s_src.2.2.1| := abs_add_le _ _
        _ ≤ |b.1 * s_src.1.1| + |b.2.1 * s_src.2.1.1| + |b.2.2 * s_src.2.2.1| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = b.1 * |s_src.1.1| + b.2.1 * |s_src.2.1.1| + b.2.2 * |s_src.2.2.1| := by
            simp only [abs_mul, abs_of_nonneg hbU, abs_of_nonneg hbV, abs_of_nonneg hbW]
    have hp2_abs : |p.2| ≤ b.1 * |s_src.1.2| + b.2.1 * |s_src.2.1.2| + b.2.2 * |s_src.2.2.2| := by
      have hp2 : p.2 = b.1 * s_src.1.2 + b.2.1 * s_src.2.1.2 + b.2.2 * s_src.2.2.2 := by
        simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hp_eq
      rw [hp2]
      calc |b.1 * s_src.1.2 + b.2.1 * s_src.2.1.2 + b.2.2 * s_src.2.2.2|
          ≤ |b.1 * s_src.1.2 + b.2.1 * s_src.2.1.2| + |b.2.2 * s_src.2.2.2| := abs_add_le _ _
        _ ≤ |b.1 * s_src.1.2| + |b.2.1 * s_src.2.1.2| + |b.2.2 * s_src.2.2.2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = b.1 * |s_src.1.2| + b.2.1 * |s_src.2.1.2| + b.2.2 * |s_src.2.2.2| := by
            simp only [abs_mul, abs_of_nonneg hbU, abs_of_nonneg hbV, abs_of_nonneg hbW]
    have hcU_bounds : 0 ≤ max 0 (lam - b.2.1 - b.2.2) ∧ max 0 (lam - b.2.1 - b.2.2) ≤ b.1 :=
      ⟨le_max_left _ _, max_le hbU (by linarith [hlam.2])⟩
    have hcV_bounds : 0 ≤ max 0 (min lam (b.2.1 + b.2.2) - b.2.2) ∧
        max 0 (min lam (b.2.1 + b.2.2) - b.2.2) ≤ b.2.1 :=
      ⟨le_max_left _ _, max_le hbV (by linarith [min_le_right lam (b.2.1 + b.2.2)])⟩
    have hcW_bounds : 0 ≤ min lam b.2.2 ∧ min lam b.2.2 ≤ b.2.2 :=
      ⟨le_min hlam.1 hbW, min_le_right _ _⟩
    have hSlotZero : ∀ (r : ℕ) (bQ cQ : ℝ),
        v_src r ∈ closedSquare2 R₀ →
        0 ≤ bQ → 0 ≤ cQ → cQ ≤ bQ →
        (max (|(v_src r).1|) (|(v_src r).2|) < R₀ → 0 < bQ → |p.1| < R₀ ∧ |p.2| < R₀) →
        cQ • (v_dst r - v_src r) = (0, 0) := by
      intro r bQ cQ hr_sq hbQ hcQ hcQ_le hStrict
      have hmax_le : max (|(v_src r).1|) (|(v_src r).2|) ≤ R₀ :=
        max_le hr_sq.1 hr_sq.2
      rcases lt_or_eq_of_le hmax_le with hlt | heq
      · rcases eq_or_lt_of_le hbQ with rfl | hb_pos
        · have hc0 : cQ = 0 := le_antisymm hcQ_le hcQ
          rw [hc0, zero_smul]; rfl
        · rcases hStrict hlt hb_pos with ⟨hp1_lt, hp2_lt⟩
          have hlt_max : max (|p.1|) (|p.2|) < R₀ := max_lt hp1_lt hp2_lt
          linarith [hp_rim]
      · dsimp only [v_dst, v_src]
        rw [(hPert r).2 heq, sub_self, smul_zero]; rfl
    have hTermU : max 0 (lam - b.2.1 - b.2.2) • (v_dst idx.1 - v_src idx.1) = (0, 0) := by
      apply hSlotZero idx.1 b.1 _ (by simpa [hs_src_eq] using hU_sq)
        hbU hcU_bounds.1 hcU_bounds.2
      intro hlt hb_pos
      have hlt1 : |(v_src idx.1).1| < R₀ := lt_of_le_of_lt (le_max_left _ _) hlt
      have hlt2 : |(v_src idx.1).2| < R₀ := lt_of_le_of_lt (le_max_right _ _) hlt
      have hlt1' : |s_src.1.1| < R₀ := by simpa [hs_src_eq] using hlt1
      have hlt2' : |s_src.1.2| < R₀ := by simpa [hs_src_eq] using hlt2
      exact ⟨by nlinarith [hV_sq.1, hW_sq.1], by nlinarith [hV_sq.2, hW_sq.2]⟩
    have hTermV : max 0 (min lam (b.2.1 + b.2.2) - b.2.2) • (v_dst idx.2.1 - v_src idx.2.1) = (0, 0) := by
      apply hSlotZero idx.2.1 b.2.1 _ (by simpa [hs_src_eq] using hV_sq)
        hbV hcV_bounds.1 hcV_bounds.2
      intro hlt hb_pos
      have hlt1 : |(v_src idx.2.1).1| < R₀ := lt_of_le_of_lt (le_max_left _ _) hlt
      have hlt2 : |(v_src idx.2.1).2| < R₀ := lt_of_le_of_lt (le_max_right _ _) hlt
      have hlt1' : |s_src.2.1.1| < R₀ := by simpa [hs_src_eq] using hlt1
      have hlt2' : |s_src.2.1.2| < R₀ := by simpa [hs_src_eq] using hlt2
      exact ⟨by nlinarith [hU_sq.1, hW_sq.1], by nlinarith [hU_sq.2, hW_sq.2]⟩
    have hTermW : min lam b.2.2 • (v_dst idx.2.2 - v_src idx.2.2) = (0, 0) := by
      apply hSlotZero idx.2.2 b.2.2 _ (by simpa [hs_src_eq] using hW_sq)
        hbW hcW_bounds.1 hcW_bounds.2
      intro hlt hb_pos
      have hlt1 : |(v_src idx.2.2).1| < R₀ := lt_of_le_of_lt (le_max_left _ _) hlt
      have hlt2 : |(v_src idx.2.2).2| < R₀ := lt_of_le_of_lt (le_max_right _ _) hlt
      have hlt1' : |s_src.2.2.1| < R₀ := by simpa [hs_src_eq] using hlt1
      have hlt2' : |s_src.2.2.2| < R₀ := by simpa [hs_src_eq] using hlt2
      exact ⟨by nlinarith [hU_sq.1, hV_sq.1], by nlinarith [hU_sq.2, hV_sq.2]⟩
    dsimp only [disp, annKfSliceDisp]
    change max 0 (lam - b.2.1 - b.2.2) • (s_dst.1 - s_src.1) +
           max 0 (min lam (b.2.1 + b.2.2) - b.2.2) • (s_dst.2.1 - s_src.2.1) +
           min lam b.2.2 • (s_dst.2.2 - s_src.2.2) = (0, 0)
    rw [hs_src_eq, hs_dst_eq, hTermU, hTermV, hTermW]
    simp

  have hDispLipP : ∀ (lam : ℝ), ∀ e ∈ idxTris, ∀ (p q : ℝ × ℝ),
      dist (disp e lam p) (disp e lam q) ≤ (1 / 2) * dist p q := by
    intro lam e he p q
    rcases hIdx e he with ⟨_, _, _, hμ_le⟩
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    have hpos : 0 < det2D (kb - ka) (kc - ka) :=
      lt_of_lt_of_le hμ₀ hμ_le
    let idx := annLexSortTriple ka kb kc e.1 e.2.1 e.2.2
    let s_src := annLexSortTriple ka kb kc ka kb kc
    let s_dst := annLexSortTriple ka kb kc (v_dst e.1) (v_dst e.2.1) (v_dst e.2.2)
    have hs_src_eq : s_src = (v_src idx.1, v_src idx.2.1, v_src idx.2.2) :=
      hSortMap v_src ka kb kc e.1 e.2.1 e.2.2
    have hs_dst_eq : s_dst = (v_dst idx.1, v_dst idx.2.1, v_dst idx.2.2) :=
      hSortMap v_dst ka kb kc e.1 e.2.1 e.2.2
    have hVertsInSq : ∀ Q ∈ ({s_src.1, s_src.2.1, s_src.2.2} : Set (ℝ × ℝ)),
        Q ∈ closedSquare2 R₀ := by
      intro Q hQ
      dsimp only [s_src] at hQ
      rw [hSortSet ka kb kc ka kb kc] at hQ
      exact hTriSubSq e he (subset_convexHull ℝ _ hQ)
    have hU_sq : s_src.1 ∈ closedSquare2 R₀ := hVertsInSq _ (by simp)
    have hV_sq : s_src.2.1 ∈ closedSquare2 R₀ := hVertsInSq _ (by simp)
    have hW_sq : s_src.2.2 ∈ closedSquare2 R₀ := hVertsInSq _ (by simp)
    let U := s_src.1; let V := s_src.2.1; let W := s_src.2.2
    let D := det2D (V - U) (W - U)
    have hAbsD : |D| = det2D (kb - ka) (kc - ka) := (hSortOrdDet ka kb kc hpos).2.2.2
    have hD_ge : μ₀ ≤ |D| := by
      rw [hAbsD]
      exact hμ_le
    have hVU1 : |(V - U).1| ≤ 2 * R₀ := by
      calc |V.1 - U.1| ≤ |V.1| + |U.1| := abs_sub _ _
        _ ≤ R₀ + R₀ := add_le_add hV_sq.1 hU_sq.1
        _ = 2 * R₀ := by ring
    have hVU2 : |(V - U).2| ≤ 2 * R₀ := by
      calc |V.2 - U.2| ≤ |V.2| + |U.2| := abs_sub _ _
        _ ≤ R₀ + R₀ := add_le_add hV_sq.2 hU_sq.2
        _ = 2 * R₀ := by ring
    have hWV1 : |(W - V).1| ≤ 2 * R₀ := by
      calc |W.1 - V.1| ≤ |W.1| + |V.1| := abs_sub _ _
        _ ≤ R₀ + R₀ := add_le_add hW_sq.1 hV_sq.1
        _ = 2 * R₀ := by ring
    have hWV2 : |(W - V).2| ≤ 2 * R₀ := by
      calc |W.2 - V.2| ≤ |W.2| + |V.2| := abs_sub _ _
        _ ≤ R₀ + R₀ := add_le_add hW_sq.2 hV_sq.2
        _ = 2 * R₀ := by ring
    have hpq1 : |(p - q).1| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_left _ _
    have hpq2 : |(p - q).2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_right _ _
    let bp := annBary2 U V W p
    let bq := annBary2 U V W q
    let L_w : ℝ := 4 * R₀ * dist p q / μ₀
    have hbw_diff : bp.2.2 - bq.2.2 = det2D (V - U) (p - q) / D := by
      dsimp only [bp, bq, annBary2, D]
      unfold det2D
      simp
      ring
    have hbs_diff : (bp.2.1 + bp.2.2) - (bq.2.1 + bq.2.2) = det2D (p - q) (W - V) / D := by
      dsimp only [bp, bq, annBary2, D]
      unfold det2D
      simp
      ring
    have hbw_le : |bp.2.2 - bq.2.2| ≤ L_w := by
      rw [hbw_diff, abs_div]
      have hnum : |det2D (V - U) (p - q)| ≤ 4 * R₀ * dist p q := by
        calc |det2D (V - U) (p - q)|
            ≤ 2 * (2 * R₀) * dist p q :=
              hDet2DBound (V - U) (p - q) (2 * R₀) (dist p q)
                (by linarith) dist_nonneg hVU1 hVU2 hpq1 hpq2
          _ = 4 * R₀ * dist p q := by ring
      calc |det2D (V - U) (p - q)| / |D|
          ≤ (4 * R₀ * dist p q) / |D| :=
            div_le_div_of_nonneg_right hnum (abs_nonneg D)
        _ ≤ (4 * R₀ * dist p q) / μ₀ :=
            div_le_div_of_nonneg_left (by positivity) hμ₀ hD_ge
    have hbs_le : |(bp.2.1 + bp.2.2) - (bq.2.1 + bq.2.2)| ≤ L_w := by
      rw [hbs_diff, abs_div]
      have hnum : |det2D (p - q) (W - V)| ≤ 4 * R₀ * dist p q := by
        calc |det2D (p - q) (W - V)|
            ≤ 2 * dist p q * (2 * R₀) :=
              hDet2DBound (p - q) (W - V) (dist p q) (2 * R₀)
                dist_nonneg (by linarith) hpq1 hpq2 hWV1 hWV2
          _ = 4 * R₀ * dist p q := by ring
      calc |det2D (p - q) (W - V)| / |D|
          ≤ (4 * R₀ * dist p q) / |D| :=
            div_le_div_of_nonneg_right hnum (abs_nonneg D)
        _ ≤ (4 * R₀ * dist p q) / μ₀ :=
            div_le_div_of_nonneg_left (by positivity) hμ₀ hD_ge
    have hcU_lip : |max 0 (lam - bp.2.1 - bp.2.2) - max 0 (lam - bq.2.1 - bq.2.2)| ≤ L_w := by
      calc |max 0 (lam - bp.2.1 - bp.2.2) - max 0 (lam - bq.2.1 - bq.2.2)|
          ≤ |(lam - bp.2.1 - bp.2.2) - (lam - bq.2.1 - bq.2.2)| := hMaxLip 0 _ _
        _ = |(bp.2.1 + bp.2.2) - (bq.2.1 + bq.2.2)| := by
            rw [← abs_neg]; congr 1; ring
        _ ≤ L_w := hbs_le
    have hcV_lip :
        |max 0 (min lam (bp.2.1 + bp.2.2) - bp.2.2) -
         max 0 (min lam (bq.2.1 + bq.2.2) - bq.2.2)| ≤ 2 * L_w := by
      calc |max 0 (min lam (bp.2.1 + bp.2.2) - bp.2.2) -
            max 0 (min lam (bq.2.1 + bq.2.2) - bq.2.2)|
          ≤ |(min lam (bp.2.1 + bp.2.2) - bp.2.2) -
             (min lam (bq.2.1 + bq.2.2) - bq.2.2)| := hMaxLip 0 _ _
        _ = |(min lam (bp.2.1 + bp.2.2) - min lam (bq.2.1 + bq.2.2)) -
             (bp.2.2 - bq.2.2)| := by congr 1; ring
        _ ≤ |min lam (bp.2.1 + bp.2.2) - min lam (bq.2.1 + bq.2.2)| +
            |bp.2.2 - bq.2.2| := abs_sub _ _
        _ ≤ |(bp.2.1 + bp.2.2) - (bq.2.1 + bq.2.2)| + |bp.2.2 - bq.2.2| :=
            add_le_add (hMinLip lam _ _) le_rfl
        _ ≤ L_w + L_w := add_le_add hbs_le hbw_le
        _ = 2 * L_w := by ring
    have hcW_lip : |min lam bp.2.2 - min lam bq.2.2| ≤ L_w :=
      le_trans (hMinLip lam _ _) hbw_le
    have hdU : ‖s_dst.1 - s_src.1‖ ≤ η := by
      rw [hs_src_eq, hs_dst_eq, ← dist_eq_norm]
      exact (hPert idx.1).1
    have hdV : ‖s_dst.2.1 - s_src.2.1‖ ≤ η := by
      rw [hs_src_eq, hs_dst_eq, ← dist_eq_norm]
      exact (hPert idx.2.1).1
    have hdW : ‖s_dst.2.2 - s_src.2.2‖ ≤ η := by
      rw [hs_src_eq, hs_dst_eq, ← dist_eq_norm]
      exact (hPert idx.2.2).1
    have hcomb := hLinCombDist
      (max 0 (lam - bp.2.1 - bp.2.2))
      (max 0 (min lam (bp.2.1 + bp.2.2) - bp.2.2))
      (min lam bp.2.2)
      (max 0 (lam - bq.2.1 - bq.2.2))
      (max 0 (min lam (bq.2.1 + bq.2.2) - bq.2.2))
      (min lam bq.2.2)
      (s_dst.1 - s_src.1) (s_dst.2.1 - s_src.2.1) (s_dst.2.2 - s_src.2.2)
      hdU hdV hdW
    have hcoeff_le : 16 * R₀ * η / μ₀ ≤ 1 / 2 := by
      rw [div_le_iff₀ hμ₀]
      have hnn : 0 ≤ R₀ * η := mul_nonneg (le_of_lt hR₀) hη
      linarith [hLipBound]
    dsimp only [disp, annKfSliceDisp]
    calc dist
          (max 0 (lam - bp.2.1 - bp.2.2) • (s_dst.1 - s_src.1) +
           max 0 (min lam (bp.2.1 + bp.2.2) - bp.2.2) • (s_dst.2.1 - s_src.2.1) +
           min lam bp.2.2 • (s_dst.2.2 - s_src.2.2))
          (max 0 (lam - bq.2.1 - bq.2.2) • (s_dst.1 - s_src.1) +
           max 0 (min lam (bq.2.1 + bq.2.2) - bq.2.2) • (s_dst.2.1 - s_src.2.1) +
           min lam bq.2.2 • (s_dst.2.2 - s_src.2.2))
        ≤ (L_w + 2 * L_w + L_w) * η :=
          le_trans hcomb (mul_le_mul_of_nonneg_right
            (add_le_add (add_le_add hcU_lip hcV_lip) hcW_lip) hη)
      _ = (16 * R₀ * η / μ₀) * dist p q := by dsimp [L_w]; ring
      _ ≤ (1 / 2) * dist p q :=
          mul_le_mul_of_nonneg_right hcoeff_le dist_nonneg

  have hDispLipT : ∀ (lam₁ lam₂ : ℝ), ∀ e ∈ idxTris, ∀ (p : ℝ × ℝ),
      dist (disp e lam₁ p) (disp e lam₂ p) ≤ 3 * η * |lam₁ - lam₂| := by
    intro lam₁ lam₂ e _ p
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    let idx := annLexSortTriple ka kb kc e.1 e.2.1 e.2.2
    let s_src := annLexSortTriple ka kb kc ka kb kc
    let s_dst := annLexSortTriple ka kb kc (v_dst e.1) (v_dst e.2.1) (v_dst e.2.2)
    have hs_src_eq : s_src = (v_src idx.1, v_src idx.2.1, v_src idx.2.2) :=
      hSortMap v_src ka kb kc e.1 e.2.1 e.2.2
    have hs_dst_eq : s_dst = (v_dst idx.1, v_dst idx.2.1, v_dst idx.2.2) :=
      hSortMap v_dst ka kb kc e.1 e.2.1 e.2.2
    let b := annBary2 s_src.1 s_src.2.1 s_src.2.2 p
    have hdU : ‖s_dst.1 - s_src.1‖ ≤ η := by
      rw [hs_src_eq, hs_dst_eq, ← dist_eq_norm]; exact (hPert idx.1).1
    have hdV : ‖s_dst.2.1 - s_src.2.1‖ ≤ η := by
      rw [hs_src_eq, hs_dst_eq, ← dist_eq_norm]; exact (hPert idx.2.1).1
    have hdW : ‖s_dst.2.2 - s_src.2.2‖ ≤ η := by
      rw [hs_src_eq, hs_dst_eq, ← dist_eq_norm]; exact (hPert idx.2.2).1
    have hc1 : |max 0 (lam₁ - b.2.1 - b.2.2) - max 0 (lam₂ - b.2.1 - b.2.2)| ≤ |lam₁ - lam₂| := by
      calc |max 0 (lam₁ - b.2.1 - b.2.2) - max 0 (lam₂ - b.2.1 - b.2.2)|
          ≤ |(lam₁ - b.2.1 - b.2.2) - (lam₂ - b.2.1 - b.2.2)| := hMaxLip 0 _ _
        _ = |lam₁ - lam₂| := by congr 1; ring
    have hc2 :
        |max 0 (min lam₁ (b.2.1 + b.2.2) - b.2.2) -
         max 0 (min lam₂ (b.2.1 + b.2.2) - b.2.2)| ≤ |lam₁ - lam₂| := by
      calc |max 0 (min lam₁ (b.2.1 + b.2.2) - b.2.2) -
            max 0 (min lam₂ (b.2.1 + b.2.2) - b.2.2)|
          ≤ |(min lam₁ (b.2.1 + b.2.2) - b.2.2) -
             (min lam₂ (b.2.1 + b.2.2) - b.2.2)| := hMaxLip 0 _ _
        _ = |min lam₁ (b.2.1 + b.2.2) - min lam₂ (b.2.1 + b.2.2)| := by congr 1; ring
        _ ≤ |lam₁ - lam₂| := hMinLipR (b.2.1 + b.2.2) lam₁ lam₂
    have hc3 : |min lam₁ b.2.2 - min lam₂ b.2.2| ≤ |lam₁ - lam₂| :=
      hMinLipR b.2.2 lam₁ lam₂
    have hcomb := hLinCombDist
      (max 0 (lam₁ - b.2.1 - b.2.2))
      (max 0 (min lam₁ (b.2.1 + b.2.2) - b.2.2))
      (min lam₁ b.2.2)
      (max 0 (lam₂ - b.2.1 - b.2.2))
      (max 0 (min lam₂ (b.2.1 + b.2.2) - b.2.2))
      (min lam₂ b.2.2)
      (s_dst.1 - s_src.1) (s_dst.2.1 - s_src.2.1) (s_dst.2.2 - s_src.2.2)
      hdU hdV hdW
    dsimp only [disp, annKfSliceDisp]
    calc dist
          (max 0 (lam₁ - b.2.1 - b.2.2) • (s_dst.1 - s_src.1) +
           max 0 (min lam₁ (b.2.1 + b.2.2) - b.2.2) • (s_dst.2.1 - s_src.2.1) +
           min lam₁ b.2.2 • (s_dst.2.2 - s_src.2.2))
          (max 0 (lam₂ - b.2.1 - b.2.2) • (s_dst.1 - s_src.1) +
           max 0 (min lam₂ (b.2.1 + b.2.2) - b.2.2) • (s_dst.2.1 - s_src.2.1) +
           min lam₂ b.2.2 • (s_dst.2.2 - s_src.2.2))
        ≤ (|lam₁ - lam₂| + |lam₁ - lam₂| + |lam₁ - lam₂|) * η :=
          le_trans hcomb (mul_le_mul_of_nonneg_right
            (add_le_add (add_le_add hc1 hc2) hc3) hη)
      _ = 3 * η * |lam₁ - lam₂| := by ring

  have hDispOne : ∀ e ∈ idxTris, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      let t_src := annEvalIdxTri V_src e
      let t_dst := annEvalIdxTri V_dst e
      let p := α • t_src.1 + β • t_src.2.1 + γ • t_src.2.2
      p ∈ triHull2D t_src ∧ p + disp e 1 p = α • t_dst.1 + β • t_dst.2.1 + γ • t_dst.2.2 := by
    intro e he α β γ hα hβ hγ hsum
    rcases hIdx e he with ⟨_, _, _, hμ_le⟩
    let ka := v_src e.1
    let kb := v_src e.2.1
    let kc := v_src e.2.2
    have hpos : 0 < det2D (kb - ka) (kc - ka) :=
      lt_of_lt_of_le hμ₀ hμ_le
    let t_src := annEvalIdxTri V_src e
    let t_dst := annEvalIdxTri V_dst e
    let p := α • t_src.1 + β • t_src.2.1 + γ • t_src.2.2
    have hp_mem : p ∈ triHull2D t_src :=
      (hHull3 t_src.1 t_src.2.1 t_src.2.2 p).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨hp_mem, ?_⟩
    let w := annLexSortTriple ka kb kc α β γ
    let s_src := annLexSortTriple ka kb kc ka kb kc
    let s_dst := annLexSortTriple ka kb kc (v_dst e.1) (v_dst e.2.1) (v_dst e.2.2)
    rcases hSortLin ka kb kc α β γ ka kb kc with ⟨hw_nn_fn, hw_sum_eq, hw_src_comb⟩
    rcases hw_nn_fn hα hβ hγ with ⟨hwU, hwV, hwW⟩
    have hw_sum : w.1 + w.2.1 + w.2.2 = 1 := by rw [hw_sum_eq, hsum]
    have hp_w : p = w.1 • s_src.1 + w.2.1 • s_src.2.1 + w.2.2 • s_src.2.2 := hw_src_comb.symm
    have hdst_w : w.1 • s_dst.1 + w.2.1 • s_dst.2.1 + w.2.2 • s_dst.2.2 =
        α • t_dst.1 + β • t_dst.2.1 + γ • t_dst.2.2 :=
      (hSortLin ka kb kc α β γ (v_dst e.1) (v_dst e.2.1) (v_dst e.2.2)).2.2
    have habsD := (hSortOrdDet ka kb kc hpos).2.2.2
    have hD_ne : det2D (s_src.2.1 - s_src.1) (s_src.2.2 - s_src.1) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at habsD; linarith [hpos]
    have hb_eq : annBary2 s_src.1 s_src.2.1 s_src.2.2 p = w := by
      rw [hp_w]
      exact hBaryUnique s_src.1 s_src.2.1 s_src.2.2 hD_ne w.1 w.2.1 w.2.2 hw_sum
    have hcU1 : max 0 (1 - w.2.1 - w.2.2) = w.1 := by
      have : 1 - w.2.1 - w.2.2 = w.1 := by linarith
      rw [this, max_eq_right hwU]
    have hcV1 : max 0 (min 1 (w.2.1 + w.2.2) - w.2.2) = w.2.1 := by
      rw [min_eq_right (by linarith), add_sub_cancel_right, max_eq_right hwV]
    have hcW1 : min 1 w.2.2 = w.2.2 := min_eq_right (by linarith)
    dsimp only [disp, annKfSliceDisp]
    change p +
      (max 0 (1 - (annBary2 s_src.1 s_src.2.1 s_src.2.2 p).2.1 -
                  (annBary2 s_src.1 s_src.2.1 s_src.2.2 p).2.2) • (s_dst.1 - s_src.1) +
       max 0 (min 1 ((annBary2 s_src.1 s_src.2.1 s_src.2.2 p).2.1 +
                     (annBary2 s_src.1 s_src.2.1 s_src.2.2 p).2.2) -
              (annBary2 s_src.1 s_src.2.1 s_src.2.2 p).2.2) • (s_dst.2.1 - s_src.2.1) +
       min 1 (annBary2 s_src.1 s_src.2.1 s_src.2.2 p).2.2 • (s_dst.2.2 - s_src.2.2)) = _
    rw [hb_eq, hcU1, hcV1, hcW1, hp_w, ← hdst_w]
    ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  
  
  
  let K : ℕ := idxTris.length
  let C : Fin K → Set (ℝ × ℝ) := fun i =>
    triHull2D (annEvalIdxTri V_src (idxTris[i.val]'i.isLt))
  let g_cell : Fin K → ℝ → ℝ × ℝ → ℝ × ℝ := fun i =>
    disp (idxTris[i.val]'i.isLt)

  have hC_closed : ∀ i : Fin K, IsClosed (C i) := by
    intro i
    let t := annEvalIdxTri V_src (idxTris[i.val]'i.isLt)
    let Δ₂ : Set (ℝ × ℝ × ℝ) :=
      (({w : ℝ × ℝ × ℝ | (0 : ℝ) ≤ w.1} ∩ {w | (0 : ℝ) ≤ w.2.1}) ∩
        {w | (0 : ℝ) ≤ w.2.2}) ∩
        {w | w.1 + w.2.1 + w.2.2 = (1 : ℝ)}
    have hΔ₂_sub : Δ₂ ⊆ Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      rintro ⟨a, b, c⟩ ⟨⟨⟨ha, hb⟩, hc⟩, hsum⟩
      change 0 ≤ a at ha
      change 0 ≤ b at hb
      change 0 ≤ c at hc
      change a + b + c = 1 at hsum
      exact ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩, ⟨hc, by linarith⟩⟩
    have hΔ₂_closed : IsClosed Δ₂ := by
      have h1 : Continuous (fun w : ℝ × ℝ × ℝ => w.1) := continuous_fst
      have h2 : Continuous (fun w : ℝ × ℝ × ℝ => w.2.1) := continuous_fst.comp continuous_snd
      have h3 : Continuous (fun w : ℝ × ℝ × ℝ => w.2.2) := continuous_snd.comp continuous_snd
      have hsum_cont : Continuous (fun w : ℝ × ℝ × ℝ => w.1 + w.2.1 + w.2.2) :=
        (h1.add h2).add h3
      exact (((isClosed_le (continuous_const : Continuous fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) h1).inter
              (isClosed_le (continuous_const : Continuous fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) h2)).inter
              (isClosed_le (continuous_const : Continuous fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) h3)).inter
              (isClosed_eq hsum_cont (continuous_const : Continuous fun _ : ℝ × ℝ × ℝ => (1 : ℝ)))
    have hΔ₂_comp : IsCompact Δ₂ :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hΔ₂_closed hΔ₂_sub
    have hContAff : Continuous (fun w : ℝ × ℝ × ℝ =>
        w.1 • t.1 + w.2.1 • t.2.1 + w.2.2 • t.2.2) :=
      (((continuous_fst.smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const))
    have hImgEq : C i = (fun w : ℝ × ℝ × ℝ => w.1 • t.1 + w.2.1 • t.2.1 + w.2.2 • t.2.2) '' Δ₂ := by
      change triHull2D t = (fun w : ℝ × ℝ × ℝ => w.1 • t.1 + w.2.1 • t.2.1 + w.2.2 • t.2.2) '' Δ₂
      ext p
      rw [triHull2D, hHull3 t.1 t.2.1 t.2.2 p]
      constructor
      · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        exact ⟨(α, β, γ), ⟨⟨⟨hα, hβ⟩, hγ⟩, hsum⟩, rfl⟩
      · rintro ⟨⟨α, β, γ⟩, ⟨⟨⟨hα, hβ⟩, hγ⟩, hsum⟩, rfl⟩
        exact ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hImgEq]
    exact (hΔ₂_comp.image hContAff).isClosed

  have hExCell : ∀ {q : ℝ × ℝ}, q ∈ closedSquare2 R₀ → ∃ i : Fin K, q ∈ C i := by
    intro q hq
    rw [← hCov, Set.mem_iUnion₂] at hq
    rcases hq with ⟨e, he, hqe⟩
    rcases List.mem_iff_getElem.mp he with ⟨n, hn, rfl⟩
    exact ⟨⟨n, hn⟩, hqe⟩

  let clamp01 : ℝ → ℝ := fun lam => max 0 (min 1 lam)
  let clamp1D : ℝ → ℝ := fun x => max (-R₀) (min R₀ x)
  let clampSq : ℝ × ℝ → ℝ × ℝ := fun p => (clamp1D p.1, clamp1D p.2)

  have hClamp01_mem : ∀ lam : ℝ, clamp01 lam ∈ Set.Icc (0 : ℝ) 1 := by
    intro lam
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

  have hClamp01_id : ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 → clamp01 lam = lam := by
    intro lam hlam
    dsimp only [clamp01]
    rw [min_eq_right hlam.2, max_eq_right hlam.1]

  have hClamp01_lip : ∀ a b : ℝ, |clamp01 a - clamp01 b| ≤ |a - b| := by
    intro a b
    exact le_trans (hMaxLip 0 _ _) (hMinLip 1 a b)

  have hClamp1D_abs : ∀ x : ℝ, |clamp1D x| ≤ R₀ := by
    intro x
    dsimp only [clamp1D]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

  have hClampSq_mem : ∀ p : ℝ × ℝ, clampSq p ∈ closedSquare2 R₀ :=
    fun p => ⟨hClamp1D_abs p.1, hClamp1D_abs p.2⟩

  have hClampSq_id : ∀ {p : ℝ × ℝ}, p ∈ closedSquare2 R₀ → clampSq p = p := by
    rintro p ⟨hp1, hp2⟩
    rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
    rcases abs_le.mp hp2 with ⟨hp2_lo, hp2_hi⟩
    ext
    · dsimp only [clampSq, clamp1D]
      rw [min_eq_right hp1_hi, max_eq_right hp1_lo]
    · dsimp only [clampSq, clamp1D]
      rw [min_eq_right hp2_hi, max_eq_right hp2_lo]

  have hClamp1D_lip : ∀ x y : ℝ, |clamp1D x - clamp1D y| ≤ |x - y| :=
    fun x y => le_trans (hMaxLip (-R₀) _ _) (hMinLip R₀ x y)

  have hClampSq_lip : ∀ p₁ p₂ : ℝ × ℝ, dist (clampSq p₁) (clampSq p₂) ≤ dist p₁ p₂ := by
    intro p₁ p₂
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le
      (le_trans (hClamp1D_lip p₁.1 p₂.1) (le_max_left _ _))
      (le_trans (hClamp1D_lip p₁.2 p₂.2) (le_max_right _ _))

  have hClamp1D_rim : ∀ {x : ℝ}, R₀ ≤ |x| → |clamp1D x| = R₀ := by
    intro x hx
    dsimp only [clamp1D]
    rcases le_abs.mp hx with hpos | hneg
    · rw [min_eq_left hpos, max_eq_right (by linarith), abs_of_pos hR₀]
    · have hx_le : x ≤ -R₀ := by linarith
      rw [min_eq_right (by linarith), max_eq_left hx_le, abs_neg, abs_of_pos hR₀]

  have hClampSq_rim : ∀ {p : ℝ × ℝ}, R₀ ≤ max (|p.1|) (|p.2|) →
      max (|(clampSq p).1|) (|(clampSq p).2|) = R₀ := by
    intro p hp
    have hle : max (|(clampSq p).1|) (|(clampSq p).2|) ≤ R₀ :=
      max_le (hClamp1D_abs p.1) (hClamp1D_abs p.2)
    have hge : R₀ ≤ max (|(clampSq p).1|) (|(clampSq p).2|) := by
      rcases le_max_iff.mp hp with hp1 | hp2
      · rw [show (clampSq p).1 = clamp1D p.1 from rfl, hClamp1D_rim hp1]
        exact le_max_left _ _
      · rw [show (clampSq p).2 = clamp1D p.2 from rfl, hClamp1D_rim hp2]
        exact le_max_right _ _
    exact le_antisymm hle hge

  let G_raw : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q =>
    if hq : q ∈ closedSquare2 R₀ then
      g_cell (Classical.choose (hExCell hq)) t q
    else
      (0, 0)

  let G : ℝ → ℝ × ℝ → ℝ × ℝ := fun lam p =>
    G_raw (clamp01 lam) (clampSq p)

  have hGraw_cell : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (i : Fin K), ∀ q ∈ C i,
      G_raw t q = g_cell i t q := by
    intro t ht i q hqi
    have hq_sq : q ∈ closedSquare2 R₀ :=
      hTriSubSq (idxTris[i.val]'i.isLt) (List.getElem_mem i.isLt) hqi
    dsimp only [G_raw]
    simp only [hq_sq, ↓reduceDIte]
    let i₀ := Classical.choose (hExCell hq_sq)
    have hqi₀ : q ∈ C i₀ := Classical.choose_spec (hExCell hq_sq)
    exact hDispOverlap t ht
      (idxTris[i₀.val]'i₀.isLt) (List.getElem_mem i₀.isLt)
      (idxTris[i.val]'i.isLt) (List.getElem_mem i.isLt)
      q ⟨hqi₀, hqi⟩

  have hG_eval : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ idxTris,
      ∀ p ∈ triHull2D (annEvalIdxTri V_src e),
      G lam p = disp e lam p := by
    intro lam hlam e he p hp
    rcases List.mem_iff_getElem.mp he with ⟨n, hn, rfl⟩
    have hp_sq : p ∈ closedSquare2 R₀ :=
      hTriSubSq (idxTris[n]'hn) (List.getElem_mem hn) hp
    dsimp only [G]
    rw [hClamp01_id hlam, hClampSq_id hp_sq]
    exact hGraw_cell lam hlam ⟨n, hn⟩ p hp

  have hG_zero : ∀ p : ℝ × ℝ, G 0 p = (0, 0) := by
    intro p
    let q := clampSq p
    have hq_sq : q ∈ closedSquare2 R₀ := hClampSq_mem p
    obtain ⟨i, hqi⟩ := hExCell hq_sq
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    dsimp only [G]
    rw [hClamp01_id h0_mem, hGraw_cell 0 h0_mem i q hqi]
    exact hDispZero (idxTris[i.val]'i.isLt) (List.getElem_mem i.isLt) q hqi

  have hG_rim : ∀ (lam : ℝ) (p : ℝ × ℝ), R₀ ≤ max (|p.1|) (|p.2|) → G lam p = (0, 0) := by
    intro lam p hp
    let t := clamp01 lam
    let q := clampSq p
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := hClamp01_mem lam
    have hq_sq : q ∈ closedSquare2 R₀ := hClampSq_mem p
    obtain ⟨i, hqi⟩ := hExCell hq_sq
    dsimp only [G]
    rw [hGraw_cell t ht i q hqi]
    exact hDispRim t ht (idxTris[i.val]'i.isLt) (List.getElem_mem i.isLt) q hqi (hClampSq_rim hp)

  have hGraw_lipP : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q₁ ∈ closedSquare2 R₀, ∀ q₂ ∈ closedSquare2 R₀,
      dist (G_raw t q₁) (G_raw t q₂) ≤ (1 / 2) * dist q₁ q₂ := by
    intro t ht q₁ hq₁ q₂ hq₂
    let γ : ℝ → ℝ × ℝ := fun s => (1 - s) • q₁ + s • q₂
    let M : ℝ := (1 / 2) * dist q₁ q₂
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_dist : ∀ s s' : ℝ, dist (γ s) (γ s') = |s - s'| * dist q₁ q₂ := by
      intro s s'
      have hdiff : γ s - γ s' = (s - s') • (q₂ - q₁) := by
        ext <;> simp [γ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
    have hγ_in_sq : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ closedSquare2 R₀ := by
      rintro s ⟨hs0, hs1⟩
      have h1s : 0 ≤ 1 - s := by linarith
      constructor
      · calc |((1 - s) • q₁ + s • q₂).1|
            = |(1 - s) * q₁.1 + s * q₂.1| := by simp [Prod.smul_fst, smul_eq_mul]
          _ ≤ |(1 - s) * q₁.1| + |s * q₂.1| := abs_add_le _ _
          _ = (1 - s) * |q₁.1| + s * |q₂.1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg hs0]
          _ ≤ (1 - s) * R₀ + s * R₀ :=
              add_le_add (mul_le_mul_of_nonneg_left hq₁.1 h1s)
                         (mul_le_mul_of_nonneg_left hq₂.1 hs0)
          _ = R₀ := by ring
      · calc |((1 - s) • q₁ + s • q₂).2|
            = |(1 - s) * q₁.2 + s * q₂.2| := by simp [Prod.smul_snd, smul_eq_mul]
          _ ≤ |(1 - s) * q₁.2| + |s * q₂.2| := abs_add_le _ _
          _ = (1 - s) * |q₁.2| + s * |q₂.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg hs0]
          _ ≤ (1 - s) * R₀ + s * R₀ :=
              add_le_add (mul_le_mul_of_nonneg_left hq₁.2 h1s)
                         (mul_le_mul_of_nonneg_left hq₂.2 hs0)
          _ = R₀ := by ring
    let I : Fin K → Set ℝ := fun i => γ ⁻¹' (C i)
    have hI_closed : ∀ i : Fin K, IsClosed (I i) :=
      fun i => (hC_closed i).preimage hCont_γ
    have hI_lip : ∀ (i : Fin K) {s s' : ℝ}, s ∈ I i → s' ∈ I i →
        dist (G_raw t (γ s)) (G_raw t (γ s')) ≤ M * |s - s'| := by
      intro i s s' hs hs'
      rw [hGraw_cell t ht i (γ s) hs, hGraw_cell t ht i (γ s') hs']
      calc dist (g_cell i t (γ s)) (g_cell i t (γ s'))
          ≤ (1 / 2) * dist (γ s) (γ s') :=
            hDispLipP t (idxTris[i.val]'i.isLt) (List.getElem_mem i.isLt) (γ s) (γ s')
        _ = M * |s - s'| := by rw [hγ_dist]; dsimp [M]; ring
    have hSegInd : ∀ (n : ℕ) (S : Finset (Fin K)), S.card = n →
        ∀ (s₀ s₁ : ℝ), s₀ ≤ s₁ → Set.Icc s₀ s₁ ⊆ (⋃ i ∈ S, I i) →
        dist (G_raw t (γ s₀)) (G_raw t (γ s₁)) ≤ M * (s₁ - s₀) := by
      intro n
      induction n with
      | zero =>
          intro S hcard s₀ s₁ hs₀₁ hSub
          rw [Finset.card_eq_zero.mp hcard] at hSub
          have hs₀ : s₀ ∈ (⋃ i ∈ (∅ : Finset (Fin K)), I i) := hSub ⟨le_rfl, hs₀₁⟩
          simp at hs₀
      | succ n ih =>
          intro S hcard s₀ s₁ hs₀₁ hSub
          rcases lt_or_eq_of_le hs₀₁ with hlt | rfl
          · have hs₀_mem : s₀ ∈ ⋃ i ∈ S, I i := hSub ⟨le_rfl, hs₀₁⟩
            rw [Set.mem_iUnion₂] at hs₀_mem
            rcases hs₀_mem with ⟨i₀, hi₀_S, hi₀_I⟩
            let A : Set ℝ := I i₀ ∩ Set.Icc s₀ s₁
            have hA_closed : IsClosed A := (hI_closed i₀).inter isClosed_Icc
            have hA_ne : A.Nonempty := ⟨s₀, hi₀_I, le_rfl, hs₀₁⟩
            have hA_bdd : BddAbove A := ⟨s₁, fun u hu => hu.2.2⟩
            let m : ℝ := sSup A
            have hm_A : m ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
            rcases hm_A with ⟨hm_I, hs₀_m, hm_s₁⟩
            have hStep1 : dist (G_raw t (γ s₀)) (G_raw t (γ m)) ≤ M * (m - s₀) := by
              calc dist (G_raw t (γ s₀)) (G_raw t (γ m))
                  ≤ M * |s₀ - m| := hI_lip i₀ hi₀_I hm_I
                _ = M * (m - s₀) := by
                    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            rcases lt_or_eq_of_le hm_s₁ with hm_lt | hm_eq
            · let S' : Finset (Fin K) := S.erase i₀
              have hcard' : S'.card = n := by
                rw [Finset.card_erase_of_mem hi₀_S, hcard]
                rfl
              have hIoc_sub : Set.Ioc m s₁ ⊆ ⋃ j ∈ S', I j := by
                rintro u ⟨hmu, hus₁⟩
                have hu_mem : u ∈ ⋃ j ∈ S, I j := hSub ⟨by linarith, hus₁⟩
                rw [Set.mem_iUnion₂] at hu_mem
                rcases hu_mem with ⟨j, hj_S, hj_I⟩
                have hj_ne : j ≠ i₀ := by
                  rintro rfl
                  have hu_A : u ∈ A := ⟨hj_I, by linarith, hus₁⟩
                  linarith [le_csSup hA_bdd hu_A]
                exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hj_ne, hj_S⟩) hj_I
              have hClosedU : IsClosed (⋃ j ∈ S', I j) :=
                S'.finite_toSet.isClosed_biUnion (fun j _ => hI_closed j)
              have hIcc_sub : Set.Icc m s₁ ⊆ ⋃ j ∈ S', I j := by
                rw [← closure_Ioc (ne_of_lt hm_lt)]
                exact closure_minimal hIoc_sub hClosedU
              have hStep2 : dist (G_raw t (γ m)) (G_raw t (γ s₁)) ≤ M * (s₁ - m) :=
                ih S' hcard' m s₁ (le_of_lt hm_lt) hIcc_sub
              calc dist (G_raw t (γ s₀)) (G_raw t (γ s₁))
                  ≤ dist (G_raw t (γ s₀)) (G_raw t (γ m)) +
                    dist (G_raw t (γ m)) (G_raw t (γ s₁)) := dist_triangle _ _ _
                _ ≤ M * (m - s₀) + M * (s₁ - m) := add_le_add hStep1 hStep2
                _ = M * (s₁ - s₀) := by ring
            · rw [hm_eq] at hStep1
              exact hStep1
          · simp
    have hSub01 : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin K)), I i := by
      intro s hs
      obtain ⟨i, hi⟩ := hExCell (hγ_in_sq s hs)
      exact Set.mem_biUnion (Finset.mem_univ i) hi
    have h01 := hSegInd (Finset.univ : Finset (Fin K)).card Finset.univ rfl 0 1 zero_le_one hSub01
    have hγ0 : γ 0 = q₁ := by simp [γ]
    have hγ1 : γ 1 = q₂ := by simp [γ]
    rw [hγ0, hγ1] at h01
    dsimp only [M] at h01
    linarith

  have hG_lip : ∀ (lam₁ lam₂ : ℝ) (p₁ p₂ : ℝ × ℝ),
      dist (G lam₁ p₁) (G lam₂ p₂) ≤ (1 / 2) * dist p₁ p₂ + 3 * η * |lam₁ - lam₂| := by
    intro lam₁ lam₂ p₁ p₂
    let t₁ := clamp01 lam₁
    let t₂ := clamp01 lam₂
    let q₁ := clampSq p₁
    let q₂ := clampSq p₂
    have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := hClamp01_mem lam₁
    have ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1 := hClamp01_mem lam₂
    have hq₁ : q₁ ∈ closedSquare2 R₀ := hClampSq_mem p₁
    have hq₂ : q₂ ∈ closedSquare2 R₀ := hClampSq_mem p₂
    obtain ⟨i, hq₂_i⟩ := hExCell hq₂
    have hStepP : dist (G_raw t₁ q₁) (G_raw t₁ q₂) ≤ (1 / 2) * dist p₁ p₂ :=
      le_trans (hGraw_lipP t₁ ht₁ q₁ hq₁ q₂ hq₂)
        (mul_le_mul_of_nonneg_left (hClampSq_lip p₁ p₂) (by norm_num))
    have hStepT : dist (G_raw t₁ q₂) (G_raw t₂ q₂) ≤ 3 * η * |lam₁ - lam₂| := by
      rw [hGraw_cell t₁ ht₁ i q₂ hq₂_i, hGraw_cell t₂ ht₂ i q₂ hq₂_i]
      exact le_trans
        (hDispLipT t₁ t₂ (idxTris[i.val]'i.isLt) (List.getElem_mem i.isLt) q₂)
        (mul_le_mul_of_nonneg_left (hClamp01_lip lam₁ lam₂) (by linarith))
    dsimp only [G]
    calc dist (G_raw t₁ q₁) (G_raw t₂ q₂)
        ≤ dist (G_raw t₁ q₁) (G_raw t₁ q₂) + dist (G_raw t₁ q₂) (G_raw t₂ q₂) :=
          dist_triangle _ _ _
      _ ≤ (1 / 2) * dist p₁ p₂ + 3 * η * |lam₁ - lam₂| :=
          add_le_add hStepP hStepT

  
  
  
  let Φ_contr : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ := fun lam w u => w - G lam u
  let K_half : NNReal := ⟨1 / 2, by norm_num⟩
  have hK_lt_one : K_half < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num

  have hContr : ∀ (lam : ℝ) (w : ℝ × ℝ), ContractingWith K_half (Φ_contr lam w) := by
    intro lam w
    refine ⟨hK_lt_one, LipschitzWith.of_dist_le_mul (fun u₁ u₂ => ?_)⟩
    change dist (w - G lam u₁) (w - G lam u₂) ≤ (1 / 2 : ℝ) * dist u₁ u₂
    have hdist_eq : dist (w - G lam u₁) (w - G lam u₂) = dist (G lam u₁) (G lam u₂) := by
      rw [dist_eq_norm, show (w - G lam u₁) - (w - G lam u₂) = G lam u₂ - G lam u₁ by abel,
          ← dist_eq_norm, dist_comm]
    rw [hdist_eq]
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hG_lip lam lam u₁ u₂

  let Ψ : ℝ → ℝ × ℝ → ℝ × ℝ := fun lam w =>
    ContractingWith.fixedPoint (Φ_contr lam w) (hContr lam w)

  have hΨ_right : ∀ (lam : ℝ) (w : ℝ × ℝ), Ψ lam w + G lam (Ψ lam w) = w := by
    intro lam w
    have hfp : w - G lam (Ψ lam w) = Ψ lam w :=
      ContractingWith.fixedPoint_isFixedPt (hContr lam w)
    calc Ψ lam w + G lam (Ψ lam w)
        = (w - G lam (Ψ lam w)) + G lam (Ψ lam w) := by rw [hfp]
      _ = w := sub_add_cancel _ _

  have hΨ_left : ∀ (lam : ℝ) (p : ℝ × ℝ), Ψ lam (p + G lam p) = p := by
    intro lam p
    have hfp : Function.IsFixedPt (Φ_contr lam (p + G lam p)) p := by
      change (p + G lam p) - G lam p = p
      exact add_sub_cancel_right p (G lam p)
    exact ((hContr lam (p + G lam p)).fixedPoint_unique hfp).symm

  have hΨ_zero : ∀ p : ℝ × ℝ, Ψ 0 p = p := by
    intro p
    have h := hΨ_left 0 p
    rw [hG_zero p, show p + ((0 : ℝ), (0 : ℝ)) = p from add_zero p] at h
    exact h

  have hΨ_rim : ∀ (lam : ℝ) (p : ℝ × ℝ), R₀ ≤ max (|p.1|) (|p.2|) → Ψ lam p = p := by
    intro lam p hp
    have h := hΨ_left lam p
    rw [hG_rim lam p hp, show p + ((0 : ℝ), (0 : ℝ)) = p from add_zero p] at h
    exact h

  have hΨ_lip : ∀ (lam₁ lam₂ : ℝ) (w₁ w₂ : ℝ × ℝ),
      dist (Ψ lam₁ w₁) (Ψ lam₂ w₂) ≤ 2 * dist w₁ w₂ + 6 * η * |lam₁ - lam₂| := by
    intro lam₁ lam₂ w₁ w₂
    let u₁ := Ψ lam₁ w₁
    let u₂ := Ψ lam₂ w₂
    have hw₁_eq : u₁ + G lam₁ u₁ = w₁ := hΨ_right lam₁ w₁
    have hw₂_eq : u₂ + G lam₂ u₂ = w₂ := hΨ_right lam₂ w₂
    have hsub : u₁ - u₂ = (w₁ - w₂) - (G lam₁ u₁ - G lam₂ u₂) := by
      rw [← hw₁_eq, ← hw₂_eq]
      abel
    have htri : dist u₁ u₂ ≤ dist w₁ w₂ + dist (G lam₁ u₁) (G lam₂ u₂) := by
      rw [dist_eq_norm, hsub]
      calc ‖(w₁ - w₂) - (G lam₁ u₁ - G lam₂ u₂)‖
          ≤ ‖w₁ - w₂‖ + ‖G lam₁ u₁ - G lam₂ u₂‖ := norm_sub_le _ _
        _ = dist w₁ w₂ + dist (G lam₁ u₁) (G lam₂ u₂) := by rw [← dist_eq_norm, ← dist_eq_norm]
    have hGlip := hG_lip lam₁ lam₂ u₁ u₂
    change dist u₁ u₂ ≤ 2 * dist w₁ w₂ + 6 * η * |lam₁ - lam₂|
    linarith

  
  
  
  refine ⟨G, Ψ, ?_, ?_, ?_, hΨ_left, hΨ_right, hG_lip, hΨ_lip, ?_⟩
  · intro lam hlam e he p hp
    exact hG_eval lam hlam e he p hp
  · intro p
    exact ⟨hG_zero p, hΨ_zero p⟩
  · intro lam p hp
    exact ⟨hG_rim lam p hp, hΨ_rim lam p hp⟩
  · intro e he α β γ hα hβ hγ hsum
    dsimp only
    rcases hDispOne e he α β γ hα hβ hγ hsum with ⟨hp_mem, hp_eq⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [hG_eval 1 h1_mem e he _ hp_mem]
    exact hp_eq


theorem annular_box_invariance_and_2d_mesh_transfer : ∀ (R₀ y_L y_R : ℝ) (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
      (β_src β_dst : List (ℝ × ℝ)) (idxTris_Ω : List (ℕ × ℕ × ℕ))
      (G Ψ : ℝ → ℝ × ℝ → ℝ × ℝ),
      2 < R₀ →
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      3 ≤ β_src.length →
      β_dst.length = β_src.length →
      (∀ h0_s : 0 < β_src.length, ∀ hL_s : β_src.length - 1 < β_src.length,
       ∀ h0_d : 0 < β_dst.length, ∀ hL_d : β_dst.length - 1 < β_dst.length,
        ((β_dst[0]'h0_d).1 - (β_src[0]'h0_s).1) * d_k.1 +
          ((β_dst[0]'h0_d).2 - (β_src[0]'h0_s).2) * d_k.2 = 0 ∧
        ((β_dst[β_dst.length - 1]'hL_d).1 - (β_src[β_src.length - 1]'hL_s).1) * d_k.1 +
          ((β_dst[β_dst.length - 1]'hL_d).2 - (β_src[β_src.length - 1]'hL_s).2) * d_k.2 = 0) →
      IsIndexedAnnularMesh2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_src idxTris_Ω →
      let V_src := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_src
      let V_dst := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_dst
      let idxTris_full := annFanIdxTris β_src.length ++ idxTris_Ω
      let Ω_k := closedSquare2 R₀ \ openRotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n
      (∀ e ∈ idxTris_full,
        0 < det2D ((annEvalIdxTri V_dst e).2.1 - (annEvalIdxTri V_dst e).1)
                  ((annEvalIdxTri V_dst e).2.2 - (annEvalIdxTri V_dst e).1)) →
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ idxTris_full, ∀ p ∈ triHull2D (annEvalIdxTri V_src e),
        let ka := V_src.getD e.1 (0, 0)
        let kb := V_src.getD e.2.1 (0, 0)
        let kc := V_src.getD e.2.2 (0, 0)
        let s_src := annLexSortTriple ka kb kc ka kb kc
        let s_dst := annLexSortTriple ka kb kc
          (V_dst.getD e.1 (0, 0)) (V_dst.getD e.2.1 (0, 0)) (V_dst.getD e.2.2 (0, 0))
        G lam p = annKfSliceDisp s_src.1 s_src.2.1 s_src.2.2
          (s_dst.1 - s_src.1) (s_dst.2.1 - s_src.2.1) (s_dst.2.2 - s_src.2.2) lam p) →
      (∀ lam : ℝ, ∀ p : ℝ × ℝ, R₀ ≤ max (|p.1|) (|p.2|) → G lam p = (0, 0)) →
      (∀ lam : ℝ, ∀ p : ℝ × ℝ, Ψ lam (p + G lam p) = p) →
      (∀ lam : ℝ, ∀ w : ℝ × ℝ, Ψ lam w + G lam (Ψ lam w) = w) →
      (∀ lam : ℝ, ∀ p₁ p₂ : ℝ × ℝ, dist (G lam p₁) (G lam p₂) ≤ (1 / 2) * dist p₁ p₂) →
      (∀ e ∈ idxTris_full, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        let t_src := annEvalIdxTri V_src e
        let t_dst := annEvalIdxTri V_dst e
        (α • t_src.1 + β • t_src.2.1 + γ • t_src.2.2) +
          G 1 (α • t_src.1 + β • t_src.2.1 + γ • t_src.2.2) =
          α • t_dst.1 + β • t_dst.2.1 + γ • t_dst.2.2) →
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, (fun p => p + G lam p) '' Ω_k = Ω_k) ∧
      IsIndexedAnnularMesh2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_dst idxTris_Ω ∧
      IsPairedTri2D Ω_k (idxTris_Ω.map (annEvalIdxTri V_dst))
        (idxTris_Ω.map (annEvalIdxTri V_src)) (Ψ 1) (fun p => p + G 1 p) :=
by
  have hAdd0 : ∀ x : ℝ × ℝ, x + (0, 0) = x :=
    fun x => Prod.ext (add_zero x.1) (add_zero x.2)

  
  
  
  have hImgDiff : ∀ {f : ℝ × ℝ → ℝ × ℝ}, Function.Injective f →
      ∀ (A B : Set (ℝ × ℝ)), f '' (A \ B) = (f '' A) \ (f '' B) := by
    intro f hInj A B
    ext w
    constructor
    · rintro ⟨p, ⟨hpA, hpB⟩, rfl⟩
      refine ⟨⟨p, hpA, rfl⟩, ?_⟩
      rintro ⟨q, hqB, hfq⟩
      exact hpB (hInj hfq ▸ hqB)
    · rintro ⟨⟨p, hpA, rfl⟩, hwB⟩
      exact ⟨p, ⟨hpA, fun hpB => hwB ⟨p, hpB, rfl⟩⟩, rfl⟩

  have hTriHullBary : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      triHull2D t = {p : ℝ × ℝ | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        α • t.1 + β • t.2.1 + γ • t.2.2 = p} := by
    intro t
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · intro p hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro p₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩
               p₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩ u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by positivity, by positivity, by positivity, ?_, ?_⟩
        · calc (u * α₁ + v * α₂) + (u * β₁ + v * β₂) + (u * γ₁ + v * γ₂)
              = u * (α₁ + β₁ + γ₁) + v * (α₂ + β₂ + γ₂) := by ring
            _ = u * 1 + v * 1 := by rw [hs₁, hs₂]
            _ = 1 := by linarith
        · ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    · rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have ht1 : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have ht2 : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have ht3 : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have hConv : Convex ℝ (triHull2D t) := convex_convexHull ℝ _
      by_cases hbg0 : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        simpa [hα1, hβ0, hγ0] using ht1
      · have hbg_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbg0)
        let q : ℝ × ℝ := (β / (β + γ)) • t.2.1 + (γ / (β + γ)) • t.2.2
        have hq : q ∈ triHull2D t :=
          hConv ht2 ht3 (div_nonneg hβ (le_of_lt hbg_pos))
            (div_nonneg hγ (le_of_lt hbg_pos)) (by field_simp [hbg0])
        have hp_mem : α • t.1 + (β + γ) • q ∈ triHull2D t :=
          hConv ht1 hq hα (le_of_lt hbg_pos) (by linarith)
        have hp_eq : α • t.1 + (β + γ) • q = α • t.1 + β • t.2.1 + γ • t.2.2 := by
          dsimp only [q]
          ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hbg0] <;> ring
        rwa [hp_eq] at hp_mem

  have hBaryPush : ∀ (f : ℝ × ℝ → ℝ × ℝ), Function.Injective f →
      ∀ (t_src t_dst : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        f (α • t_src.1 + β • t_src.2.1 + γ • t_src.2.2) =
          α • t_dst.1 + β • t_dst.2.1 + γ • t_dst.2.2) →
      f t_src.1 = t_dst.1 ∧
      f t_src.2.1 = t_dst.2.1 ∧
      f t_src.2.2 = t_dst.2.2 ∧
      f '' triHull2D t_src = triHull2D t_dst ∧
      f '' triInt2D t_src = triInt2D t_dst := by
    intro f hInj t_src t_dst hBary
    have hv1 : f t_src.1 = t_dst.1 := by
      simpa using hBary 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hv2 : f t_src.2.1 = t_dst.2.1 := by
      simpa using hBary 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hv3 : f t_src.2.2 = t_dst.2.2 := by
      simpa using hBary 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hHull : f '' triHull2D t_src = triHull2D t_dst := by
      rw [hTriHullBary t_src, hTriHullBary t_dst]
      ext w
      constructor
      · rintro ⟨p, ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩, rfl⟩
        exact ⟨α, β, γ, hα, hβ, hγ, hs, (hBary α β γ hα hβ hγ hs).symm⟩
      · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
        exact ⟨α • t_src.1 + β • t_src.2.1 + γ • t_src.2.2,
          ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩, hBary α β γ hα hβ hγ hs⟩
    have hSeg12 : f '' segment ℝ t_src.1 t_src.2.1 = segment ℝ t_dst.1 t_dst.2.1 := by
      ext w
      constructor
      · rintro ⟨p, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
        refine ⟨a, b, ha, hb, hab, ?_⟩
        simpa using (hBary a b 0 ha hb le_rfl (by linarith)).symm
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨a • t_src.1 + b • t_src.2.1, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
        simpa using hBary a b 0 ha hb le_rfl (by linarith)
    have hSeg23 : f '' segment ℝ t_src.2.1 t_src.2.2 = segment ℝ t_dst.2.1 t_dst.2.2 := by
      ext w
      constructor
      · rintro ⟨p, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
        refine ⟨a, b, ha, hb, hab, ?_⟩
        simpa using (hBary 0 a b le_rfl ha hb (by linarith)).symm
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨a • t_src.2.1 + b • t_src.2.2, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
        simpa using hBary 0 a b le_rfl ha hb (by linarith)
    have hSeg31 : f '' segment ℝ t_src.2.2 t_src.1 = segment ℝ t_dst.2.2 t_dst.1 := by
      ext w
      constructor
      · rintro ⟨p, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
        refine ⟨a, b, ha, hb, hab, ?_⟩
        have hEq_s : a • t_src.2.2 + b • t_src.1 = b • t_src.1 + (0 : ℝ) • t_src.2.1 + a • t_src.2.2 := by
          simp [add_comm]
        have hEq_d : b • t_dst.1 + (0 : ℝ) • t_dst.2.1 + a • t_dst.2.2 = a • t_dst.2.2 + b • t_dst.1 := by
          simp [add_comm]
        rw [hEq_s, hBary b 0 a hb le_rfl ha (by linarith), hEq_d]
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨a • t_src.2.2 + b • t_src.1, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
        have hEq_s : a • t_src.2.2 + b • t_src.1 = b • t_src.1 + (0 : ℝ) • t_src.2.1 + a • t_src.2.2 := by
          simp [add_comm]
        have hEq_d : b • t_dst.1 + (0 : ℝ) • t_dst.2.1 + a • t_dst.2.2 = a • t_dst.2.2 + b • t_dst.1 := by
          simp [add_comm]
        rw [hEq_s, hBary b 0 a hb le_rfl ha (by linarith), hEq_d]
    have hEdges : f '' triEdges2D t_src = triEdges2D t_dst := by
      dsimp only [triEdges2D]
      rw [Set.image_union, Set.image_union, hSeg12, hSeg23, hSeg31]
    have hInt : f '' triInt2D t_src = triInt2D t_dst := by
      dsimp only [triInt2D]
      rw [hImgDiff hInj, hHull, hEdges]
    exact ⟨hv1, hv2, hv3, hHull, hInt⟩

  have hConfPush : ∀ (f : ℝ × ℝ → ℝ × ℝ), Function.Injective f →
      ∀ (t_src₁ t_dst₁ t_src₂ t_dst₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t_src₁.2.1 - t_src₁.1) (t_src₁.2.2 - t_src₁.1) →
      (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        f (α • t_src₁.1 + β • t_src₁.2.1 + γ • t_src₁.2.2) =
          α • t_dst₁.1 + β • t_dst₁.2.1 + γ • t_dst₁.2.2) →
      (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        f (α • t_src₂.1 + β • t_src₂.2.1 + γ • t_src₂.2.2) =
          α • t_dst₂.1 + β • t_dst₂.2.1 + γ • t_dst₂.2.2) →
      triHull2D t_src₁ ∩ triHull2D t_src₂ =
        convexHull ℝ (({t_src₁.1, t_src₁.2.1, t_src₁.2.2} : Set (ℝ × ℝ)) ∩
          {t_src₂.1, t_src₂.2.1, t_src₂.2.2}) →
      triHull2D t_dst₁ ∩ triHull2D t_dst₂ =
        convexHull ℝ (({t_dst₁.1, t_dst₁.2.1, t_dst₁.2.2} : Set (ℝ × ℝ)) ∩
          {t_dst₂.1, t_dst₂.2.1, t_dst₂.2.2}) := by
    intro f hInj t_src₁ t_dst₁ t_src₂ t_dst₂ hD hBary₁ hBary₂ hConf
    rcases hBaryPush f hInj t_src₁ t_dst₁ hBary₁ with ⟨hv1_a, hv1_b, hv1_c, hHull₁, _⟩
    rcases hBaryPush f hInj t_src₂ t_dst₂ hBary₂ with ⟨hv2_a, hv2_b, hv2_c, hHull₂, _⟩
    let u₁ : ℝ × ℝ := t_src₁.2.1 - t_src₁.1
    let u₂ : ℝ × ℝ := t_src₁.2.2 - t_src₁.1
    let D : ℝ := det2D u₁ u₂
    have hD_ne : D ≠ 0 := ne_of_gt hD
    let L_lin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun w =>
        (det2D w u₂ / D) • (t_dst₁.2.1 - t_dst₁.1) +
        (det2D u₁ w / D) • (t_dst₁.2.2 - t_dst₁.1)
      map_add' := fun x y => by
        ext <;> simp [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      map_smul' := fun r x => by
        ext <;> simp [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    }
    let L_aff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := {
      toFun := fun p => t_dst₁.1 + L_lin (p - t_src₁.1)
      linear := L_lin
      map_vadd' := fun p v => by
        simp only [vadd_eq_add]
        have hv : v + p - t_src₁.1 = v + (p - t_src₁.1) := by abel
        rw [hv, map_add]
        abel
    }
    have hEqOn : Set.EqOn f L_aff (triHull2D t_src₁) := by
      intro p hp
      rw [hTriHullBary t_src₁] at hp
      rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      rw [hBary₁ α β γ hα hβ hγ hsum]
      have hα_eq : α = 1 - β - γ := by linarith
      have hp_sub : (α • t_src₁.1 + β • t_src₁.2.1 + γ • t_src₁.2.2) - t_src₁.1 =
          β • u₁ + γ • u₂ := by
        dsimp only [u₁, u₂]
        rw [hα_eq]
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hd1 : det2D (β • u₁ + γ • u₂) u₂ / D = β := by
        have hnum : det2D (β • u₁ + γ • u₂) u₂ = β * D := by
          dsimp only [D, det2D]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hnum, mul_div_cancel_right₀ β hD_ne]
      have hd2 : det2D u₁ (β • u₁ + γ • u₂) / D = γ := by
        have hnum : det2D u₁ (β • u₁ + γ • u₂) = γ * D := by
          dsimp only [D, det2D]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hnum, mul_div_cancel_right₀ γ hD_ne]
      change α • t_dst₁.1 + β • t_dst₁.2.1 + γ • t_dst₁.2.2 =
        t_dst₁.1 + L_lin ((α • t_src₁.1 + β • t_src₁.2.1 + γ • t_src₁.2.2) - t_src₁.1)
      rw [hp_sub]
      change α • t_dst₁.1 + β • t_dst₁.2.1 + γ • t_dst₁.2.2 =
        t_dst₁.1 + ((det2D (β • u₁ + γ • u₂) u₂ / D) • (t_dst₁.2.1 - t_dst₁.1) +
                    (det2D u₁ (β • u₁ + γ • u₂) / D) • (t_dst₁.2.2 - t_dst₁.1))
      rw [hd1, hd2, hα_eq]
      ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    let S_s1 : Set (ℝ × ℝ) := {t_src₁.1, t_src₁.2.1, t_src₁.2.2}
    let S_s2 : Set (ℝ × ℝ) := {t_src₂.1, t_src₂.2.1, t_src₂.2.2}
    let S_d1 : Set (ℝ × ℝ) := {t_dst₁.1, t_dst₁.2.1, t_dst₁.2.2}
    let S_d2 : Set (ℝ × ℝ) := {t_dst₂.1, t_dst₂.2.1, t_dst₂.2.2}
    have hImg_S1 : f '' S_s1 = S_d1 := by
      dsimp only [S_s1, S_d1]
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hv1_a, hv1_b, hv1_c]
    have hImg_S2 : f '' S_s2 = S_d2 := by
      dsimp only [S_s2, S_d2]
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hv2_a, hv2_b, hv2_c]
    have hImg_inter : f '' (S_s1 ∩ S_s2) = S_d1 ∩ S_d2 := by
      rw [Set.image_inter hInj, hImg_S1, hImg_S2]
    have hSub_verts : S_s1 ∩ S_s2 ⊆ triHull2D t_src₁ :=
      Set.Subset.trans Set.inter_subset_left (subset_convexHull ℝ S_s1)
    have hSub_hull : convexHull ℝ (S_s1 ∩ S_s2) ⊆ triHull2D t_src₁ :=
      convexHull_mono Set.inter_subset_left
    calc triHull2D t_dst₁ ∩ triHull2D t_dst₂
        = (f '' triHull2D t_src₁) ∩ (f '' triHull2D t_src₂) := by rw [hHull₁, hHull₂]
      _ = f '' (triHull2D t_src₁ ∩ triHull2D t_src₂) := (Set.image_inter hInj).symm
      _ = f '' convexHull ℝ (S_s1 ∩ S_s2) := by rw [hConf]
      _ = L_aff '' convexHull ℝ (S_s1 ∩ S_s2) := (hEqOn.mono hSub_hull).image_eq
      _ = convexHull ℝ (L_aff '' (S_s1 ∩ S_s2)) := L_aff.image_convexHull (S_s1 ∩ S_s2)
      _ = convexHull ℝ (f '' (S_s1 ∩ S_s2)) := by rw [(hEqOn.mono hSub_verts).image_eq]
      _ = convexHull ℝ (S_d1 ∩ S_d2) := by rw [hImg_inter]

  
  
  
  intro R₀ y_L y_R c_k d_k ρ_d ρ_n β_src β_dst idxTris_Ω G Ψ
    hR₀ hdk hρd hρn hL3 hLen_dst hEndsOrtho hMesh_src
    V_src V_dst idxTris_full Ω_k
    hDet_dst hG_eval hG_rim hΨ_left hΨ_right hG_lip hG_bary

  rcases hMesh_src with
    ⟨hy_L, hy_R, hNodup_src, hΩ_ne, hIdx_src, hPw_src_full,
     hCov_src_Ω, hCov_src_fan, hCov_src_full, hConf_src,
     hEdge_chain, hEdge_rim, hEdge_bdry⟩

  let L : ℕ := β_src.length
  let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
  let B_k : Set (ℝ × ℝ) := rotRect2D c_k d_k n_k ρ_d ρ_n
  let B_k_open : Set (ℝ × ℝ) := openRotRect2D c_k d_k n_k ρ_d ρ_n
  let tail : List (ℝ × ℝ) := annFixedTail2D R₀ y_L y_R c_k d_k ρ_d ρ_n

  have h0_s : 0 < β_src.length := by omega
  have hL_s : β_src.length - 1 < β_src.length := by omega
  have h0_d : 0 < β_dst.length := by omega
  have hL_d : β_dst.length - 1 < β_dst.length := by omega

  have hTail_len : tail.length = 11 := by simp [tail, annFixedTail2D]
  have hVsrc_len : V_src.length = L + 11 := by
    simp [V_src, L, annMeshVerts2D, annFixedTail2D]
  have hVdst_len : V_dst.length = L + 11 := by
    simp [V_dst, L, annMeshVerts2D, annFixedTail2D, hLen_dst]
  have hVlen_eq : V_dst.length = V_src.length := by rw [hVdst_len, hVsrc_len]

  
  
  
  let uCoord : ℝ × ℝ → ℝ := fun p => (p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2
  let vCoord : ℝ × ℝ → ℝ := fun p => (p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2
  let dotDk : ℝ × ℝ → ℝ := fun w => w.1 * d_k.1 + w.2 * d_k.2

  have hu_vbox : ∀ u₀ v₀ : ℝ, uCoord (vboxPtDN c_k d_k u₀ v₀) = u₀ := by
    intro u₀ v₀
    dsimp only [uCoord, vboxPtDN]
    linear_combination u₀ * hdk

  have hv_vbox : ∀ u₀ v₀ : ℝ, vCoord (vboxPtDN c_k d_k u₀ v₀) = v₀ := by
    intro u₀ v₀
    dsimp only [vCoord, n_k, vboxPtDN]
    linear_combination v₀ * hdk

  have hvbox_uv : ∀ p : ℝ × ℝ, vboxPtDN c_k d_k (uCoord p) (vCoord p) = p := by
    intro p
    ext
    · dsimp only [vboxPtDN, uCoord, vCoord, n_k]
      linear_combination (p.1 - c_k.1) * hdk
    · dsimp only [vboxPtDN, uCoord, vCoord, n_k]
      linear_combination (p.2 - c_k.2) * hdk

  have hu_add : ∀ p g : ℝ × ℝ, uCoord (p + g) = uCoord p + dotDk g := by
    intro p g
    dsimp only [uCoord, dotDk]
    simp only [Prod.fst_add, Prod.snd_add]
    ring

  have hFixed_getD : ∀ (j : ℕ) (hj : j < 11),
      V_src.getD (L + j) (0, 0) = tail[j]'(hTail_len ▸ hj) ∧
      V_dst.getD (L + j) (0, 0) = tail[j]'(hTail_len ▸ hj) := by
    intro j hj
    constructor
    · have hi : L + j < V_src.length := by rw [hVsrc_len]; omega
      dsimp only [V_src, annMeshVerts2D] at hi ⊢
      rw [List.getD_eq_getElem _ _ hi,
        List.getElem_append_right (Nat.le_add_right L j)]
      simp [L, tail]
    · have hi : β_dst.length + j < V_dst.length := by rw [hLen_dst, hVdst_len]; omega
      have hidx : L + j = β_dst.length + j := by dsimp only [L]; rw [hLen_dst]
      rw [hidx]
      dsimp only [V_dst, annMeshVerts2D] at hi ⊢
      rw [List.getD_eq_getElem _ _ hi,
        List.getElem_append_right (Nat.le_add_right β_dst.length j)]
      simp [tail]

  have hFixed_diff : ∀ j < 11,
      V_dst.getD (L + j) (0, 0) - V_src.getD (L + j) (0, 0) = (0, 0) := by
    intro j hj
    rcases hFixed_getD j hj with ⟨hs, hd⟩
    rw [hs, hd, sub_self]
    rfl

  have hEnd0_ortho : dotDk (V_dst.getD 0 (0, 0) - V_src.getD 0 (0, 0)) = 0 := by
    have hs : V_src.getD 0 (0, 0) = β_src[0]'h0_s := by
      have hi : 0 < V_src.length := by rw [hVsrc_len]; omega
      dsimp only [V_src, annMeshVerts2D] at hi ⊢
      rw [List.getD_eq_getElem _ _ hi, List.getElem_append_left h0_s]
    have hd : V_dst.getD 0 (0, 0) = β_dst[0]'h0_d := by
      have hi : 0 < V_dst.length := by rw [hVdst_len]; omega
      dsimp only [V_dst, annMeshVerts2D] at hi ⊢
      rw [List.getD_eq_getElem _ _ hi, List.getElem_append_left h0_d]
    rw [hs, hd]
    exact (hEndsOrtho h0_s hL_s h0_d hL_d).1

  have hEndL_ortho : dotDk (V_dst.getD (L - 1) (0, 0) - V_src.getD (L - 1) (0, 0)) = 0 := by
    have hs : V_src.getD (L - 1) (0, 0) = β_src[β_src.length - 1]'hL_s := by
      have hi : L - 1 < V_src.length := by rw [hVsrc_len]; omega
      dsimp only [V_src, annMeshVerts2D] at hi ⊢
      rw [List.getD_eq_getElem _ _ hi, List.getElem_append_left hL_s]
    have hd : V_dst.getD (L - 1) (0, 0) = β_dst[β_dst.length - 1]'hL_d := by
      have hidx : L - 1 = β_dst.length - 1 := by dsimp only [L]; rw [hLen_dst]
      rw [hidx]
      have hi : β_dst.length - 1 < V_dst.length := by rw [hLen_dst, hVdst_len]; omega
      dsimp only [V_dst, annMeshVerts2D] at hi ⊢
      rw [List.getD_eq_getElem _ _ hi, List.getElem_append_left hL_d]
    rw [hs, hd]
    exact (hEndsOrtho h0_s hL_s h0_d hL_d).2

  have hSortDiffProp : ∀ (P : ℝ × ℝ → Prop) (ka kb kc a₁ b₁ c₁ a₂ b₂ c₂ : ℝ × ℝ),
      P (a₂ - a₁) → P (b₂ - b₁) → P (c₂ - c₁) →
      let s₁ := annLexSortTriple ka kb kc a₁ b₁ c₁
      let s₂ := annLexSortTriple ka kb kc a₂ b₂ c₂
      P (s₂.1 - s₁.1) ∧ P (s₂.2.1 - s₁.2.1) ∧ P (s₂.2.2 - s₁.2.2) := by
    intro P ka kb kc a₁ b₁ c₁ a₂ b₂ c₂ ha hb hc
    dsimp only [annLexSortTriple]
    split_ifs <;> exact ⟨‹_›, ‹_›, ‹_›⟩

  have hFanIdxOrtho : ∀ r : ℕ,
      (r = L + 4 ∨ r = L + 0 ∨ r = L + 1 ∨ r = L + 2 ∨ r = L + 3 ∨ r = 0 ∨ r = L - 1) →
      dotDk (V_dst.getD r (0, 0) - V_src.getD r (0, 0)) = 0 := by
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [hFixed_diff 4 (by omega)]; simp [dotDk]
    · rw [hFixed_diff 0 (by omega)]; simp [dotDk]
    · rw [hFixed_diff 1 (by omega)]; simp [dotDk]
    · rw [hFixed_diff 2 (by omega)]; simp [dotDk]
    · rw [hFixed_diff 3 (by omega)]; simp [dotDk]
    · exact hEnd0_ortho
    · exact hEndL_ortho

  have hG_ortho_Bk : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ B_k, dotDk (G lam p) = 0 := by
    intro lam hlam p hp
    have hp_fan : p ∈ ⋃ e ∈ annFanIdxTris L, triHull2D (annEvalIdxTri V_src e) := by
      rwa [hCov_src_fan]
    rcases Set.mem_iUnion₂.mp hp_fan with ⟨e, he_fan, hp_tri⟩
    have he_full : e ∈ idxTris_full := List.mem_append_left _ he_fan
    have hEval := hG_eval lam hlam e he_full p hp_tri
    dsimp only at hEval
    rw [hEval]
    have he_verts :
        (e.1 = L + 4 ∨ e.1 = L + 0 ∨ e.1 = L + 1 ∨ e.1 = L + 2 ∨ e.1 = L + 3 ∨ e.1 = 0 ∨ e.1 = L - 1) ∧
        (e.2.1 = L + 4 ∨ e.2.1 = L + 0 ∨ e.2.1 = L + 1 ∨ e.2.1 = L + 2 ∨ e.2.1 = L + 3 ∨ e.2.1 = 0 ∨ e.2.1 = L - 1) ∧
        (e.2.2 = L + 4 ∨ e.2.2 = L + 0 ∨ e.2.2 = L + 1 ∨ e.2.2 = L + 2 ∨ e.2.2 = L + 3 ∨ e.2.2 = 0 ∨ e.2.2 = L - 1) := by
      simp only [annFanIdxTris, List.mem_cons, List.not_mem_nil, or_false] at he_fan
      rcases he_fan with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases hSortDiffProp (fun w => dotDk w = 0)
      (V_src.getD e.1 (0, 0)) (V_src.getD e.2.1 (0, 0)) (V_src.getD e.2.2 (0, 0))
      (V_src.getD e.1 (0, 0)) (V_src.getD e.2.1 (0, 0)) (V_src.getD e.2.2 (0, 0))
      (V_dst.getD e.1 (0, 0)) (V_dst.getD e.2.1 (0, 0)) (V_dst.getD e.2.2 (0, 0))
      (hFanIdxOrtho e.1 he_verts.1)
      (hFanIdxOrtho e.2.1 he_verts.2.1)
      (hFanIdxOrtho e.2.2 he_verts.2.2) with ⟨hdU, hdV, hdW⟩
    dsimp only [annKfSliceDisp]
    have hLin : ∀ (cU cV cW : ℝ) (dU dV dW : ℝ × ℝ),
        dotDk dU = 0 → dotDk dV = 0 → dotDk dW = 0 →
        dotDk (cU • dU + cV • dV + cW • dW) = 0 := by
      intro cU cV cW dU dV dW h1 h2 h3
      have : dotDk (cU • dU + cV • dV + cW • dW) =
          cU * dotDk dU + cV * dotDk dV + cW * dotDk dW := by
        dsimp only [dotDk]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [this, h1, h2, h3]
      ring
    exact hLin _ _ _ _ _ _ hdU hdV hdW

  have hG_bot_zero : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ u₀ ∈ Set.Icc (-ρ_d) ρ_d,
      G lam (vboxPtDN c_k d_k u₀ (-ρ_n)) = (0, 0) := by
    intro lam hlam u₀ hu₀
    let f₀ : ℕ × ℕ × ℕ := (L + 4, L + 0, L + 1)
    have hf₀_full : f₀ ∈ idxTris_full :=
      List.mem_append_left _ (by simp [f₀, L, annFanIdxTris])
    let s : ℝ := (u₀ + ρ_d) / (2 * ρ_d)
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hu₀.1]) (by linarith)
    have hs1 : 0 ≤ 1 - s := by
      have hle1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hu₀.2])
      linarith
    have hp_mem : vboxPtDN c_k d_k u₀ (-ρ_n) ∈ triHull2D (annEvalIdxTri V_src f₀) := by
      rw [hTriHullBary]
      refine ⟨0, 1 - s, s, le_rfl, hs1, hs0, by ring, ?_⟩
      have hv4 : V_src.getD (L + 4) (0, 0) = c_k := by
        simpa [tail, annFixedTail2D] using (hFixed_getD 4 (by omega)).1
      have hv0 : V_src.getD (L + 0) (0, 0) = vboxPtDN c_k d_k (-ρ_d) (-ρ_n) := by
        simpa [tail, annFixedTail2D] using (hFixed_getD 0 (by omega)).1
      have hv1 : V_src.getD (L + 1) (0, 0) = vboxPtDN c_k d_k ρ_d (-ρ_n) := by
        simpa [tail, annFixedTail2D] using (hFixed_getD 1 (by omega)).1
      dsimp only [f₀, annEvalIdxTri, s]
      rw [hv4, hv0, hv1]
      have h2ρd : (2 : ℝ) * ρ_d ≠ 0 := by linarith
      ext <;> simp [vboxPtDN, smul_eq_mul] <;>
        field_simp [h2ρd] <;> ring
    have hEval := hG_eval lam hlam f₀ hf₀_full _ hp_mem
    dsimp only [f₀] at hEval
    rcases hSortDiffProp (fun w => w = (0, 0))
      (V_src.getD (L + 4) (0, 0)) (V_src.getD (L + 0) (0, 0)) (V_src.getD (L + 1) (0, 0))
      (V_src.getD (L + 4) (0, 0)) (V_src.getD (L + 0) (0, 0)) (V_src.getD (L + 1) (0, 0))
      (V_dst.getD (L + 4) (0, 0)) (V_dst.getD (L + 0) (0, 0)) (V_dst.getD (L + 1) (0, 0))
      (hFixed_diff 4 (by omega)) (hFixed_diff 0 (by omega)) (hFixed_diff 1 (by omega))
      with ⟨hdU, hdV, hdW⟩
    rw [hEval, hdU, hdV, hdW]
    simp [annKfSliceDisp]

  have hG_top_zero : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ u₀ ∈ Set.Icc (-ρ_d) ρ_d,
      G lam (vboxPtDN c_k d_k u₀ ρ_n) = (0, 0) := by
    intro lam hlam u₀ hu₀
    let f₃ : ℕ × ℕ × ℕ := (L + 4, L + 2, L + 3)
    have hf₃_full : f₃ ∈ idxTris_full :=
      List.mem_append_left _ (by simp [f₃, L, annFanIdxTris])
    let s : ℝ := (u₀ + ρ_d) / (2 * ρ_d)
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hu₀.1]) (by linarith)
    have hs1 : 0 ≤ 1 - s := by
      have hle1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hu₀.2])
      linarith
    have hp_mem : vboxPtDN c_k d_k u₀ ρ_n ∈ triHull2D (annEvalIdxTri V_src f₃) := by
      rw [hTriHullBary]
      refine ⟨0, s, 1 - s, le_rfl, hs0, hs1, by ring, ?_⟩
      have hv4 : V_src.getD (L + 4) (0, 0) = c_k := by
        simpa [tail, annFixedTail2D] using (hFixed_getD 4 (by omega)).1
      have hv2 : V_src.getD (L + 2) (0, 0) = vboxPtDN c_k d_k ρ_d ρ_n := by
        simpa [tail, annFixedTail2D] using (hFixed_getD 2 (by omega)).1
      have hv3 : V_src.getD (L + 3) (0, 0) = vboxPtDN c_k d_k (-ρ_d) ρ_n := by
        simpa [tail, annFixedTail2D] using (hFixed_getD 3 (by omega)).1
      dsimp only [f₃, annEvalIdxTri, s]
      rw [hv4, hv2, hv3]
      have h2ρd : (2 : ℝ) * ρ_d ≠ 0 := by linarith
      ext <;> simp [vboxPtDN, smul_eq_mul] <;>
        field_simp [h2ρd] <;> ring
    have hEval := hG_eval lam hlam f₃ hf₃_full _ hp_mem
    dsimp only [f₃] at hEval
    rcases hSortDiffProp (fun w => w = (0, 0))
      (V_src.getD (L + 4) (0, 0)) (V_src.getD (L + 2) (0, 0)) (V_src.getD (L + 3) (0, 0))
      (V_src.getD (L + 4) (0, 0)) (V_src.getD (L + 2) (0, 0)) (V_src.getD (L + 3) (0, 0))
      (V_dst.getD (L + 4) (0, 0)) (V_dst.getD (L + 2) (0, 0)) (V_dst.getD (L + 3) (0, 0))
      (hFixed_diff 4 (by omega)) (hFixed_diff 2 (by omega)) (hFixed_diff 3 (by omega))
      with ⟨hdU, hdV, hdW⟩
    rw [hEval, hdU, hdV, hdW]
    simp [annKfSliceDisp]

  
  
  
  have hSliceInvariance : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      let f := fun p : ℝ × ℝ => p + G lam p
      f '' closedSquare2 R₀ = closedSquare2 R₀ ∧
      f '' B_k = B_k ∧
      f '' B_k_open = B_k_open ∧
      f '' Ω_k = Ω_k := by
    intro lam hlam
    let f : ℝ × ℝ → ℝ × ℝ := fun p => p + G lam p
    have hInj_f : Function.Injective f := Function.LeftInverse.injective (hΨ_left lam)
    have hCont_G : Continuous (G lam) := by
      rw [Metric.continuous_iff]
      intro p ε hε
      refine ⟨ε, hε, fun q hq => ?_⟩
      have h1 := hG_lip lam q p
      have h2 : 0 ≤ dist q p := dist_nonneg
      linarith
    have hCont_f : Continuous f := continuous_id.add hCont_G
    have hf_out_sq : ∀ q : ℝ × ℝ, q ∉ closedSquare2 R₀ → f q = q := by
      intro q hq
      have hmax : R₀ ≤ max (|q.1|) (|q.2|) := by
        by_contra hlt
        have hlt' : max (|q.1|) (|q.2|) < R₀ := not_le.mp hlt
        exact hq ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hlt'),
                  le_of_lt (lt_of_le_of_lt (le_max_right _ _) hlt')⟩
      dsimp only [f]
      rw [hG_rim lam q hmax, hAdd0]
    have hSqInv : f '' closedSquare2 R₀ = closedSquare2 R₀ := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        by_contra hfp
        have hff : f (f p) = f p := hf_out_sq (f p) hfp
        have hfp_eq : f p = p := hInj_f hff
        rw [hfp_eq] at hfp
        exact hfp hp
      · intro hw
        let p := Ψ lam w
        have hfp : f p = w := hΨ_right lam w
        have hp : p ∈ closedSquare2 R₀ := by
          by_contra hnp
          have hfp_id : f p = p := hf_out_sq p hnp
          rw [← hfp, hfp_id] at hw
          exact hnp hw
        exact ⟨p, hp, hfp⟩
    have hCont_vCoord : Continuous vCoord :=
      ((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)
    have hFiberProps : ∀ u₀ ∈ Set.Icc (-ρ_d) ρ_d,
        let φ : ℝ → ℝ := fun v₀ => vCoord (f (vboxPtDN c_k d_k u₀ v₀))
        Set.Icc (-ρ_n) ρ_n ⊆ φ '' Set.Icc (-ρ_n) ρ_n ∧
        (∀ v₀ ∈ Set.Ioo (-ρ_n) ρ_n, φ v₀ ∈ Set.Ioo (-ρ_n) ρ_n) ∧
        (∀ v₀ ∈ Set.Icc (-ρ_n) ρ_n, φ v₀ ∈ Set.Icc (-ρ_n) ρ_n) ∧
        (∀ y ∈ Set.Ioo (-ρ_n) ρ_n, ∃ v₀ ∈ Set.Ioo (-ρ_n) ρ_n, φ v₀ = y) := by
      intro u₀ hu₀
      let φ : ℝ → ℝ := fun v₀ => vCoord (f (vboxPtDN c_k d_k u₀ v₀))
      have hCont_vbox : Continuous (fun v₀ : ℝ => vboxPtDN c_k d_k u₀ v₀) :=
        ((continuous_const.sub (continuous_id.mul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))
      have hCont_φ : Continuous φ := hCont_vCoord.comp (hCont_f.comp hCont_vbox)
      have hφ_bot : φ (-ρ_n) = -ρ_n := by
        dsimp only [φ, f]
        rw [hG_bot_zero lam hlam u₀ hu₀, hAdd0, hv_vbox]
      have hφ_top : φ ρ_n = ρ_n := by
        dsimp only [φ, f]
        rw [hG_top_zero lam hlam u₀ hu₀, hAdd0, hv_vbox]
      have hInjOn_φ : Set.InjOn φ (Set.Icc (-ρ_n) ρ_n) := by
        intro v₁ hv₁ v₂ hv₂ hφ_eq
        let p₁ := vboxPtDN c_k d_k u₀ v₁
        let p₂ := vboxPtDN c_k d_k u₀ v₂
        have hp₁_Bk : p₁ ∈ B_k := by
          change |uCoord p₁| ≤ ρ_d ∧ |vCoord p₁| ≤ ρ_n
          rw [hu_vbox, hv_vbox]
          exact ⟨abs_le.mpr hu₀, abs_le.mpr hv₁⟩
        have hp₂_Bk : p₂ ∈ B_k := by
          change |uCoord p₂| ≤ ρ_d ∧ |vCoord p₂| ≤ ρ_n
          rw [hu_vbox, hv_vbox]
          exact ⟨abs_le.mpr hu₀, abs_le.mpr hv₂⟩
        have hu_fp₁ : uCoord (f p₁) = u₀ := by
          dsimp only [f]
          rw [hu_add, hG_ortho_Bk lam hlam p₁ hp₁_Bk, add_zero, hu_vbox]
        have hu_fp₂ : uCoord (f p₂) = u₀ := by
          dsimp only [f]
          rw [hu_add, hG_ortho_Bk lam hlam p₂ hp₂_Bk, add_zero, hu_vbox]
        have hfp_eq : f p₁ = f p₂ := by
          rw [← hvbox_uv (f p₁), ← hvbox_uv (f p₂), hu_fp₁, hu_fp₂]
          change vboxPtDN c_k d_k u₀ (φ v₁) = vboxPtDN c_k d_k u₀ (φ v₂)
          rw [hφ_eq]
        have hp_eq : p₁ = p₂ := hInj_f hfp_eq
        calc v₁ = vCoord p₁ := (hv_vbox u₀ v₁).symm
          _ = vCoord p₂ := by rw [hp_eq]
          _ = v₂ := hv_vbox u₀ v₂
      have hSurj_Icc : Set.Icc (-ρ_n) ρ_n ⊆ φ '' Set.Icc (-ρ_n) ρ_n := by
        have hIVT := intermediate_value_Icc (by linarith : -ρ_n ≤ ρ_n) hCont_φ.continuousOn
        rwa [hφ_bot, hφ_top] at hIVT
      have hMap_Ioo : ∀ v₀ ∈ Set.Ioo (-ρ_n) ρ_n, φ v₀ ∈ Set.Ioo (-ρ_n) ρ_n := by
        intro v₀ hv₀
        constructor
        · by_contra hle
          have hle' : φ v₀ ≤ -ρ_n := not_lt.mp hle
          have hmem : -ρ_n ∈ Set.Icc (φ v₀) (φ ρ_n) := ⟨hle', by rw [hφ_top]; linarith⟩
          obtain ⟨w, hw, hφw⟩ :=
            intermediate_value_Icc (le_of_lt hv₀.2) hCont_φ.continuousOn hmem
          have hw_Icc : w ∈ Set.Icc (-ρ_n) ρ_n := ⟨by linarith [hv₀.1, hw.1], hw.2⟩
          have hbot_Icc : -ρ_n ∈ Set.Icc (-ρ_n) ρ_n := ⟨le_rfl, by linarith⟩
          have hw_eq : w = -ρ_n := hInjOn_φ hw_Icc hbot_Icc (hφw.trans hφ_bot.symm)
          linarith [hv₀.1, hw.1]
        · by_contra hge
          have hge' : ρ_n ≤ φ v₀ := not_lt.mp hge
          have hmem : ρ_n ∈ Set.Icc (φ (-ρ_n)) (φ v₀) := ⟨by rw [hφ_bot]; linarith, hge'⟩
          obtain ⟨w, hw, hφw⟩ :=
            intermediate_value_Icc (le_of_lt hv₀.1) hCont_φ.continuousOn hmem
          have hw_Icc : w ∈ Set.Icc (-ρ_n) ρ_n := ⟨hw.1, by linarith [hv₀.2, hw.2]⟩
          have htop_Icc : ρ_n ∈ Set.Icc (-ρ_n) ρ_n := ⟨by linarith, le_rfl⟩
          have hw_eq : w = ρ_n := hInjOn_φ hw_Icc htop_Icc (hφw.trans hφ_top.symm)
          linarith [hv₀.2, hw.2]
      have hMap_Icc : ∀ v₀ ∈ Set.Icc (-ρ_n) ρ_n, φ v₀ ∈ Set.Icc (-ρ_n) ρ_n := by
        intro v₀ hv₀
        rcases eq_or_lt_of_le hv₀.1 with rfl | hgt
        · rw [hφ_bot]; exact ⟨le_rfl, by linarith⟩
        · rcases eq_or_lt_of_le hv₀.2 with rfl | hlt
          · rw [hφ_top]; exact ⟨by linarith, le_rfl⟩
          · rcases hMap_Ioo v₀ ⟨hgt, hlt⟩ with ⟨h1, h2⟩
            exact ⟨le_of_lt h1, le_of_lt h2⟩
      have hSurj_Ioo : ∀ y ∈ Set.Ioo (-ρ_n) ρ_n, ∃ v₀ ∈ Set.Ioo (-ρ_n) ρ_n, φ v₀ = y := by
        intro y hy
        obtain ⟨v₀, hv₀, hφv₀⟩ := hSurj_Icc ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        have hv₀_ne_bot : v₀ ≠ -ρ_n := by
          intro hEq; rw [hEq, hφ_bot] at hφv₀; linarith [hy.1]
        have hv₀_ne_top : v₀ ≠ ρ_n := by
          intro hEq; rw [hEq, hφ_top] at hφv₀; linarith [hy.2]
        exact ⟨v₀, ⟨lt_of_le_of_ne hv₀.1 hv₀_ne_bot.symm,
          lt_of_le_of_ne hv₀.2 hv₀_ne_top⟩, hφv₀⟩
      exact ⟨hSurj_Icc, hMap_Ioo, hMap_Icc, hSurj_Ioo⟩
    have hBkInv : f '' B_k = B_k := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases hp with ⟨hu_p, hv_p⟩
        have hu₀ : uCoord p ∈ Set.Icc (-ρ_d) ρ_d := abs_le.mp hu_p
        have hv₀ : vCoord p ∈ Set.Icc (-ρ_n) ρ_n := abs_le.mp hv_p
        have hp_Bk : p ∈ B_k := ⟨hu_p, hv_p⟩
        have hu_fp : uCoord (f p) = uCoord p := by
          dsimp only [f]
          rw [hu_add, hG_ortho_Bk lam hlam p hp_Bk, add_zero]
        have hv_fp : vCoord (f p) ∈ Set.Icc (-ρ_n) ρ_n := by
          have h := (hFiberProps (uCoord p) hu₀).2.2.1 (vCoord p) hv₀
          simpa only [hvbox_uv p] using h
        change |uCoord (f p)| ≤ ρ_d ∧ |vCoord (f p)| ≤ ρ_n
        rw [hu_fp]
        exact ⟨hu_p, abs_le.mpr hv_fp⟩
      · intro hw
        rcases hw with ⟨hu_w, hv_w⟩
        have hu₀ : uCoord w ∈ Set.Icc (-ρ_d) ρ_d := abs_le.mp hu_w
        have hy : vCoord w ∈ Set.Icc (-ρ_n) ρ_n := abs_le.mp hv_w
        obtain ⟨v₀, hv₀, hφv₀⟩ := (hFiberProps (uCoord w) hu₀).1 hy
        dsimp only at hφv₀
        let p := vboxPtDN c_k d_k (uCoord w) v₀
        have hp_Bk : p ∈ B_k := by
          change |uCoord p| ≤ ρ_d ∧ |vCoord p| ≤ ρ_n
          rw [hu_vbox, hv_vbox]
          exact ⟨hu_w, abs_le.mpr hv₀⟩
        have hu_fp : uCoord (f p) = uCoord w := by
          dsimp only [f]
          rw [hu_add, hG_ortho_Bk lam hlam p hp_Bk, add_zero, hu_vbox]
        have hv_fp : vCoord (f p) = vCoord w := hφv₀
        have hfp : f p = w := by
          rw [← hvbox_uv (f p), hu_fp, hv_fp, hvbox_uv]
        exact ⟨p, hp_Bk, hfp⟩
    have hBkOpenInv : f '' B_k_open = B_k_open := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases hp with ⟨hu_p, hv_p⟩
        have hu₀ : uCoord p ∈ Set.Icc (-ρ_d) ρ_d :=
          ⟨le_of_lt (abs_lt.mp hu_p).1, le_of_lt (abs_lt.mp hu_p).2⟩
        have hv₀ : vCoord p ∈ Set.Ioo (-ρ_n) ρ_n := abs_lt.mp hv_p
        have hp_Bk : p ∈ B_k := ⟨abs_le.mpr hu₀,
          abs_le.mpr ⟨le_of_lt hv₀.1, le_of_lt hv₀.2⟩⟩
        have hu_fp : uCoord (f p) = uCoord p := by
          dsimp only [f]
          rw [hu_add, hG_ortho_Bk lam hlam p hp_Bk, add_zero]
        have hv_fp : vCoord (f p) ∈ Set.Ioo (-ρ_n) ρ_n := by
          have h := (hFiberProps (uCoord p) hu₀).2.1 (vCoord p) hv₀
          simpa only [hvbox_uv p] using h
        change |uCoord (f p)| < ρ_d ∧ |vCoord (f p)| < ρ_n
        rw [hu_fp]
        exact ⟨hu_p, abs_lt.mpr hv_fp⟩
      · intro hw
        rcases hw with ⟨hu_w, hv_w⟩
        have hu₀ : uCoord w ∈ Set.Icc (-ρ_d) ρ_d :=
          ⟨le_of_lt (abs_lt.mp hu_w).1, le_of_lt (abs_lt.mp hu_w).2⟩
        have hy : vCoord w ∈ Set.Ioo (-ρ_n) ρ_n := abs_lt.mp hv_w
        obtain ⟨v₀, hv₀, hφv₀⟩ := (hFiberProps (uCoord w) hu₀).2.2.2 (vCoord w) hy
        dsimp only at hφv₀
        let p := vboxPtDN c_k d_k (uCoord w) v₀
        have hp_open : p ∈ B_k_open := by
          change |uCoord p| < ρ_d ∧ |vCoord p| < ρ_n
          rw [hu_vbox, hv_vbox]
          exact ⟨hu_w, abs_lt.mpr hv₀⟩
        have hp_Bk : p ∈ B_k :=
          ⟨le_of_lt hp_open.1, le_of_lt hp_open.2⟩
        have hu_fp : uCoord (f p) = uCoord w := by
          dsimp only [f]
          rw [hu_add, hG_ortho_Bk lam hlam p hp_Bk, add_zero, hu_vbox]
        have hv_fp : vCoord (f p) = vCoord w := hφv₀
        have hfp : f p = w := by
          rw [← hvbox_uv (f p), hu_fp, hv_fp, hvbox_uv]
        exact ⟨p, hp_open, hfp⟩
    have hΩInv : f '' Ω_k = Ω_k := by
      dsimp only [Ω_k]
      change f '' (closedSquare2 R₀ \ B_k_open) = closedSquare2 R₀ \ B_k_open
      rw [hImgDiff hInj_f, hSqInv, hBkOpenInv]
    exact ⟨hSqInv, hBkInv, hBkOpenInv, hΩInv⟩

  
  
  
  let f₁ : ℝ × ℝ → ℝ × ℝ := fun p => p + G 1 p
  let ψ₁ : ℝ × ℝ → ℝ × ℝ := Ψ 1
  have hInj₁ : Function.Injective f₁ := Function.LeftInverse.injective (hΨ_left 1)
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases hSliceInvariance 1 h1_mem with ⟨hSq_1, hBk_1, _, hΩ_1⟩

  have hTriPush₁ : ∀ e ∈ idxTris_full,
      f₁ (V_src.getD e.1 (0, 0)) = V_dst.getD e.1 (0, 0) ∧
      f₁ (V_src.getD e.2.1 (0, 0)) = V_dst.getD e.2.1 (0, 0) ∧
      f₁ (V_src.getD e.2.2 (0, 0)) = V_dst.getD e.2.2 (0, 0) ∧
      f₁ '' triHull2D (annEvalIdxTri V_src e) = triHull2D (annEvalIdxTri V_dst e) ∧
      f₁ '' triInt2D (annEvalIdxTri V_src e) = triInt2D (annEvalIdxTri V_dst e) := by
    intro e he
    exact hBaryPush f₁ hInj₁ (annEvalIdxTri V_src e) (annEvalIdxTri V_dst e)
      (fun α β γ hα hβ hγ hs => hG_bary e he α β γ hα hβ hγ hs)

  have hCoverIdx : ∀ m < L + 11, ∃ e ∈ idxTris_full,
      m = e.1 ∨ m = e.2.1 ∨ m = e.2.2 := by
    intro m hm
    by_cases hm1 : m < L - 1
    · obtain ⟨e, he, hsub⟩ := hEdge_chain ⟨m, hm1⟩
      have hm_in : m ∈ ({e.1, e.2.1, e.2.2} : Set ℕ) := hsub (by simp)
      rcases hm_in with rfl | rfl | rfl
      · exact ⟨e, List.mem_append_right _ he, Or.inl rfl⟩
      · exact ⟨e, List.mem_append_right _ he, Or.inr (Or.inl rfl)⟩
      · exact ⟨e, List.mem_append_right _ he, Or.inr (Or.inr rfl)⟩
    · by_cases hm2 : m = L - 1
      · exact ⟨(L + 4, L + 3, L - 1),
          List.mem_append_left _ (by simp [L, annFanIdxTris]), Or.inr (Or.inr hm2)⟩
      · by_cases hm3 : m = L ∨ m = L + 1 ∨ m = L + 4
        · refine ⟨(L + 4, L + 0, L + 1),
            List.mem_append_left _ (by simp [L, annFanIdxTris]), ?_⟩
          dsimp only
          omega
        · by_cases hm4 : m = L + 2 ∨ m = L + 3
          · refine ⟨(L + 4, L + 2, L + 3),
              List.mem_append_left _ (by simp [L, annFanIdxTris]), ?_⟩
            dsimp only
            omega
          · have hm_rim : L + 5 ≤ m ∧ m < L + 11 := by omega
            let k : Fin 6 := ⟨m - (L + 5), by omega⟩
            have hr_fst :
                ((annOuterRimIdx β_src.length)[k.val]'(by simp [annOuterRimIdx])).1 = m := by
              have hk_cases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨
                  k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
              have hk_val : k.val = m - (L + 5) := rfl
              rcases hk_cases with h | h | h | h | h | h <;>
                simp [annOuterRimIdx, h] <;> omega
            obtain ⟨e, he, hsub⟩ := hEdge_rim k
            have hm_in : m ∈ ({e.1, e.2.1, e.2.2} : Set ℕ) := by
              rw [← hr_fst]
              exact hsub (by simp)
            rcases hm_in with rfl | rfl | rfl
            · exact ⟨e, List.mem_append_right _ he, Or.inl rfl⟩
            · exact ⟨e, List.mem_append_right _ he, Or.inr (Or.inl rfl)⟩
            · exact ⟨e, List.mem_append_right _ he, Or.inr (Or.inr rfl)⟩

  have hVertMap : ∀ (m : ℕ) (hms : m < V_src.length) (hmd : m < V_dst.length),
      f₁ (V_src[m]'hms) = V_dst[m]'hmd := by
    intro m hms hmd
    have hm_lt : m < L + 11 := hVsrc_len ▸ hms
    obtain ⟨e, he, hm_e⟩ := hCoverIdx m hm_lt
    rcases hTriPush₁ e he with ⟨he1, he2, he3, _, _⟩
    rw [← List.getD_eq_getElem V_src (0, 0) hms, ← List.getD_eq_getElem V_dst (0, 0) hmd]
    rcases hm_e with rfl | rfl | rfl
    · exact he1
    · exact he2
    · exact he3

  have hNodup_dst : V_dst.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hInj_Vsrc := List.nodup_iff_injective_getElem.mp hNodup_src
    intro i j hij
    have hi_s : i.val < V_src.length := hVlen_eq ▸ i.isLt
    have hj_s : j.val < V_src.length := hVlen_eq ▸ j.isLt
    have hfi : f₁ (V_src[i.val]'hi_s) = f₁ (V_src[j.val]'hj_s) := by
      rw [hVertMap i.val hi_s i.isLt, hVertMap j.val hj_s j.isLt]
      exact hij
    have hEq_s : (⟨i.val, hi_s⟩ : Fin V_src.length) = ⟨j.val, hj_s⟩ :=
      hInj_Vsrc (hInj₁ hfi)
    exact Fin.ext (Fin.mk.inj hEq_s)

  have hPw_dst_full : List.Pairwise (fun e₁ e₂ =>
      Disjoint (triInt2D (annEvalIdxTri V_dst e₁))
               (triInt2D (annEvalIdxTri V_dst e₂))) idxTris_full := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hDisj_s := (List.pairwise_iff_getElem.mp hPw_src_full) i j hi hj hij
    have he_i : idxTris_full[i] ∈ idxTris_full := List.getElem_mem hi
    have he_j : idxTris_full[j] ∈ idxTris_full := List.getElem_mem hj
    rw [← (hTriPush₁ _ he_i).2.2.2.2, ← (hTriPush₁ _ he_j).2.2.2.2]
    exact Set.disjoint_image_of_injective hInj₁ hDisj_s

  have hTransCov : ∀ (sub : List (ℕ × ℕ × ℕ)) (S : Set (ℝ × ℝ)),
      (∀ e ∈ sub, e ∈ idxTris_full) →
      (⋃ e ∈ sub, triHull2D (annEvalIdxTri V_src e)) = S →
      f₁ '' S = S →
      (⋃ e ∈ sub, triHull2D (annEvalIdxTri V_dst e)) = S := by
    intro sub S hSub hCov_s hInv_S
    have hEqUnion : (⋃ e ∈ sub, triHull2D (annEvalIdxTri V_dst e)) =
        f₁ '' (⋃ e ∈ sub, triHull2D (annEvalIdxTri V_src e)) := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨e, he, hw⟩
        rw [← (hTriPush₁ e (hSub e he)).2.2.2.1] at hw
        rcases hw with ⟨p, hp, rfl⟩
        exact ⟨p, ⟨e, he, hp⟩, rfl⟩
      · rintro ⟨p, ⟨e, he, hp⟩, rfl⟩
        refine ⟨e, he, ?_⟩
        rw [← (hTriPush₁ e (hSub e he)).2.2.2.1]
        exact ⟨p, hp, rfl⟩
    rw [hEqUnion, hCov_s, hInv_S]

  have hCov_dst_Ω : (⋃ e ∈ idxTris_Ω, triHull2D (annEvalIdxTri V_dst e)) = Ω_k :=
    hTransCov idxTris_Ω Ω_k (fun e he => List.mem_append_right _ he) hCov_src_Ω hΩ_1

  have hCov_dst_fan :
      (⋃ e ∈ annFanIdxTris β_src.length, triHull2D (annEvalIdxTri V_dst e)) = B_k :=
    hTransCov (annFanIdxTris β_src.length) B_k
      (fun e he => List.mem_append_left _ he) hCov_src_fan hBk_1

  have hCov_dst_full :
      (⋃ e ∈ idxTris_full, triHull2D (annEvalIdxTri V_dst e)) = closedSquare2 R₀ :=
    hTransCov idxTris_full (closedSquare2 R₀) (fun _ he => he) hCov_src_full hSq_1

  have hConf_dst : ∀ e₁ ∈ idxTris_full, ∀ e₂ ∈ idxTris_full,
      triHull2D (annEvalIdxTri V_dst e₁) ∩ triHull2D (annEvalIdxTri V_dst e₂) =
        convexHull ℝ
          (({V_dst.getD e₁.1 (0, 0), V_dst.getD e₁.2.1 (0, 0), V_dst.getD e₁.2.2 (0, 0)} : Set (ℝ × ℝ)) ∩
           {V_dst.getD e₂.1 (0, 0), V_dst.getD e₂.2.1 (0, 0), V_dst.getD e₂.2.2 (0, 0)}) := by
    intro e₁ he₁ e₂ he₂
    exact hConfPush f₁ hInj₁
      (annEvalIdxTri V_src e₁) (annEvalIdxTri V_dst e₁)
      (annEvalIdxTri V_src e₂) (annEvalIdxTri V_dst e₂)
      (hIdx_src e₁ he₁).2.2.2
      (fun α β γ hα hβ hγ hs => hG_bary e₁ he₁ α β γ hα hβ hγ hs)
      (fun α β γ hα hβ hγ hs => hG_bary e₂ he₂ α β γ hα hβ hγ hs)
      (hConf_src e₁ he₁ e₂ he₂)

  refine ⟨?_, ?_, ?_⟩
  · 
    intro lam hlam
    exact (hSliceInvariance lam hlam).2.2.2
  · 
    dsimp only [IsIndexedAnnularMesh2D]
    refine ⟨hy_L, hy_R, hNodup_dst, hΩ_ne, ?_, ?_, hCov_dst_Ω, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [hLen_dst] at he
      rcases hIdx_src e he with ⟨h1, h2, h3, _⟩
      rw [← hVlen_eq] at h1 h2 h3
      exact ⟨h1, h2, h3, hDet_dst e he⟩
    · simpa only [hLen_dst] using hPw_dst_full
    · simpa only [hLen_dst] using hCov_dst_fan
    · simpa only [hLen_dst] using hCov_dst_full
    · simpa only [hLen_dst] using hConf_dst
    · intro i
      exact hEdge_chain ⟨i.val, hLen_dst ▸ i.isLt⟩
    · simpa only [hLen_dst] using hEdge_rim
    · simpa only [hLen_dst] using hEdge_bdry
  · 
    let domTris := idxTris_Ω.map (annEvalIdxTri V_dst)
    let tgtTris := idxTris_Ω.map (annEvalIdxTri V_src)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hnil
      exact hΩ_ne (List.map_eq_nil_iff.mp hnil)
    · simp only [List.length_map]
    · intro t ht
      rcases List.mem_map.mp ht with ⟨e, he, rfl⟩
      exact hDet_dst e (List.mem_append_right _ he)
    · intro u hu
      rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      exact (hIdx_src e (List.mem_append_right _ he)).2.2.2
    · exact List.pairwise_map.mpr (List.pairwise_append.mp hPw_dst_full).2.1
    · exact List.pairwise_map.mpr (List.pairwise_append.mp hPw_src_full).2.1
    · have hMapCov : (⋃ t ∈ domTris, triHull2D t) =
          ⋃ e ∈ idxTris_Ω, triHull2D (annEvalIdxTri V_dst e) := by
        ext p
        simp only [domTris, Set.mem_iUnion, List.mem_map]
        constructor
        · rintro ⟨_, ⟨e, he, rfl⟩, hp⟩; exact ⟨e, he, hp⟩
        · rintro ⟨e, he, hp⟩; exact ⟨_, ⟨e, he, rfl⟩, hp⟩
      rw [hMapCov, hCov_dst_Ω]
    · have hMapCov : (⋃ u ∈ tgtTris, triHull2D u) =
          ⋃ e ∈ idxTris_Ω, triHull2D (annEvalIdxTri V_src e) := by
        ext p
        simp only [tgtTris, Set.mem_iUnion, List.mem_map]
        constructor
        · rintro ⟨_, ⟨e, he, rfl⟩, hp⟩; exact ⟨e, he, hp⟩
        · rintro ⟨e, he, hp⟩; exact ⟨_, ⟨e, he, rfl⟩, hp⟩
      rw [hMapCov, hCov_src_Ω]
    · intro w hw
      rw [← hΩ_1] at hw
      rcases hw with ⟨p, hp, rfl⟩
      simpa only [hΨ_left 1 p] using hp
    · intro p hp
      rw [← hΩ_1]
      exact ⟨p, hp, rfl⟩
    · intro p _
      exact hΨ_right 1 p
    · intro q _
      exact hΨ_left 1 q
    · intro r hr d u α β γ hα hβ hγ hsum
      have hr_Ω : r.val < idxTris_Ω.length := by simpa [domTris] using r.isLt
      let e := idxTris_Ω[r.val]'hr_Ω
      have he_full : e ∈ idxTris_full := List.mem_append_right _ (List.getElem_mem hr_Ω)
      have hd_eq : d = annEvalIdxTri V_dst e := by
        simp [d, e]
      have hu_eq : u = annEvalIdxTri V_src e := by
        simp [u, e]
      have hFwd := hG_bary e he_full α β γ hα hβ hγ hsum
      dsimp only at hFwd
      rw [hd_eq, hu_eq]
      refine ⟨?_, hFwd⟩
      rw [← hFwd]
      exact hΨ_left 1 _

