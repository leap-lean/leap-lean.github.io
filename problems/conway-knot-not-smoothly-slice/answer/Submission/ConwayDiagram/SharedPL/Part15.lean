import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part14

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem collar_single_tri_level_cut_and_barycentric : ∀ (a b d : ℝ × ℝ) (h : ℝ × ℝ → ℝ) (c : ℝ),
      0 < det2D (b - a) (d - a) →
      (∀ p ∈ triHull2D (a, b, d), ∀ q ∈ triHull2D (a, b, d), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        h ((1 - t) • p + t • q) = (1 - t) * h p + t * h q) →
      0 < c →
      (h a = 0 → 4 * c < h b → 4 * c < h d →
        let q₀ := (1 - c / h b) • a + (c / h b) • b
        let q₁ := (1 - c / h d) • a + (c / h d) • d
        let p_star := (1 / 2 : ℝ) • a + (1 / 4 : ℝ) • q₀ + (1 / 4 : ℝ) • q₁
        0 < det2D (q₀ - a) (q₁ - a) ∧
        {q ∈ triHull2D (a, b, d) | h q = c} = segment ℝ q₀ q₁ ∧
        {q ∈ triHull2D (a, b, d) | h q ≤ c} = triHull2D (a, q₀, q₁) ∧
        p_star ∈ triHull2D (a, b, d) ∧
        h p_star < c ∧
        p_star ∈ triInt2D (a, q₀, q₁) ∧
        (∀ Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
          ({a, b, d} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ → p_star ∈ triInt2D Δ) ∧
        (∀ S : Set (ℝ × ℝ),
          S ⊆ ({a, b, d} : Set (ℝ × ℝ)) →
          ¬ (({a, b, d} : Set (ℝ × ℝ)) ⊆ S) →
          p_star ∉ convexHull ℝ S)) ∧
      (h a = 0 → h d = 0 → 4 * c < h b →
        let q₀ := (1 - c / h b) • a + (c / h b) • b
        let q₁ := (1 - c / h b) • d + (c / h b) • b
        let p_star := (1 / 2 : ℝ) • a + (1 / 4 : ℝ) • q₀ + (1 / 4 : ℝ) • q₁
        0 < det2D (q₀ - a) (q₁ - a) ∧
        0 < det2D (q₁ - a) (d - a) ∧
        {q ∈ triHull2D (a, b, d) | h q = c} = segment ℝ q₀ q₁ ∧
        {q ∈ triHull2D (a, b, d) | h q ≤ c} = triHull2D (a, q₀, q₁) ∪ triHull2D (a, q₁, d) ∧
        p_star ∈ triHull2D (a, b, d) ∧
        h p_star < c ∧
        p_star ∈ triInt2D (a, q₀, q₁) ∧
        p_star ∉ triHull2D (a, q₁, d) ∧
        (∀ Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
          ({a, b, d} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ → p_star ∈ triInt2D Δ) ∧
        (∀ S : Set (ℝ × ℝ),
          S ⊆ ({a, b, d} : Set (ℝ × ℝ)) →
          ¬ (({a, b, d} : Set (ℝ × ℝ)) ⊆ S) →
          p_star ∉ convexHull ℝ S)) :=
by
  classical
  let baryβ : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun x₀ x₁ x₂ z => det2D (z - x₀) (x₂ - x₀) / det2D (x₁ - x₀) (x₂ - x₀)
  let baryγ : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun x₀ x₁ x₂ z => det2D (x₁ - x₀) (z - x₀) / det2D (x₁ - x₀) (x₂ - x₀)
  let baryα : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun x₀ x₁ x₂ z => 1 - baryβ x₀ x₁ x₂ z - baryγ x₀ x₁ x₂ z

  have hBaryEngine : ∀ (x₀ x₁ x₂ : ℝ × ℝ),
      0 < det2D (x₁ - x₀) (x₂ - x₀) →
      let α := baryα x₀ x₁ x₂
      let β := baryβ x₀ x₁ x₂
      let γ := baryγ x₀ x₁ x₂
      (∀ z : ℝ × ℝ, α z + β z + γ z = 1) ∧
      (∀ z : ℝ × ℝ, α z • x₀ + β z • x₁ + γ z • x₂ = z) ∧
      (∀ (u v w : ℝ) (z : ℝ × ℝ),
        u + v + w = 1 → u • x₀ + v • x₁ + w • x₂ = z →
        u = α z ∧ v = β z ∧ w = γ z) ∧
      (∀ z : ℝ × ℝ, z ∈ triHull2D (x₀, x₁, x₂) ↔ 0 ≤ α z ∧ 0 ≤ β z ∧ 0 ≤ γ z) ∧
      (∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → u + v + w = 1 →
        u • x₀ + v • x₁ + w • x₂ ∈ triHull2D (x₀, x₁, x₂)) ∧
      (∀ z : ℝ × ℝ, 0 < α z → 0 < β z → 0 < γ z →
        ∀ S : Set (ℝ × ℝ),
          S ⊆ ({x₀, x₁, x₂} : Set (ℝ × ℝ)) →
          ¬ (({x₀, x₁, x₂} : Set (ℝ × ℝ)) ⊆ S) →
          z ∉ convexHull ℝ S) ∧
      (∀ z : ℝ × ℝ, 0 < α z → 0 < β z → 0 < γ z →
        ∀ Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
          ({x₀, x₁, x₂} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ → z ∈ triInt2D Δ) := by
    intro x₀ x₁ x₂ hD
    let D : ℝ := det2D (x₁ - x₀) (x₂ - x₀)
    have hD_pos : 0 < D := hD
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let β : (ℝ × ℝ) → ℝ := baryβ x₀ x₁ x₂
    let γ : (ℝ × ℝ) → ℝ := baryγ x₀ x₁ x₂
    let α : (ℝ × ℝ) → ℝ := baryα x₀ x₁ x₂
    have hβ_eq : ∀ z : ℝ × ℝ, β z = det2D (z - x₀) (x₂ - x₀) / D := fun _ => rfl
    have hγ_eq : ∀ z : ℝ × ℝ, γ z = det2D (x₁ - x₀) (z - x₀) / D := fun _ => rfl
    have hα_eq : ∀ z : ℝ × ℝ, α z = 1 - β z - γ z := fun _ => rfl
    have hSum : ∀ z : ℝ × ℝ, α z + β z + γ z = 1 := by
      intro z
      rw [hα_eq]
      ring
    have hRec : ∀ z : ℝ × ℝ, α z • x₀ + β z • x₁ + γ z • x₂ = z := by
      intro z
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hα_eq, hβ_eq, hγ_eq]
        field_simp [hD_ne]
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hα_eq, hβ_eq, hγ_eq]
        field_simp [hD_ne]
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
    have hUniq : ∀ (u v w : ℝ) (z : ℝ × ℝ),
        u + v + w = 1 → u • x₀ + v • x₁ + w • x₂ = z →
        u = α z ∧ v = β z ∧ w = γ z := by
      intro u v w z hsum hcomb
      have hz1 : u * x₀.1 + v * x₁.1 + w * x₂.1 = z.1 := by
        simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hcomb
      have hz2 : u * x₀.2 + v * x₁.2 + w * x₂.2 = z.2 := by
        simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hcomb
      have hu : u = 1 - v - w := by linarith
      have hv : v = β z := by
        rw [hβ_eq, eq_div_iff hD_ne]
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub]
        rw [← hz1, ← hz2, hu]
        ring
      have hw : w = γ z := by
        rw [hγ_eq, eq_div_iff hD_ne]
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub]
        rw [← hz1, ← hz2, hu]
        ring
      refine ⟨?_, hv, hw⟩
      rw [hα_eq]
      linarith
    have hV0 : α x₀ = 1 ∧ β x₀ = 0 ∧ γ x₀ = 0 := by
      have h := hUniq 1 0 0 x₀ (by ring) (by simp)
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    have hV1 : α x₁ = 0 ∧ β x₁ = 1 ∧ γ x₁ = 0 := by
      have h := hUniq 0 1 0 x₁ (by ring) (by simp)
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    have hV2 : α x₂ = 0 ∧ β x₂ = 0 ∧ γ x₂ = 1 := by
      have h := hUniq 0 0 1 x₂ (by ring) (by simp)
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    have hx01 : x₀ ≠ x₁ := by
      intro heq
      have h1 := hV0.1
      rw [heq, hV1.1] at h1
      norm_num at h1
    have hx12 : x₁ ≠ x₂ := by
      intro heq
      have h1 := hV1.2.1
      rw [heq, hV2.2.1] at h1
      norm_num at h1
    have hx02 : x₀ ≠ x₂ := by
      intro heq
      have h1 := hV0.1
      rw [heq, hV2.1] at h1
      norm_num at h1
    have hAffβ : ∀ (p q : ℝ × ℝ) (s t : ℝ), s + t = 1 →
        β (s • p + t • q) = s * β p + t * β q := by
      intro p q s t hst
      have hs : s = 1 - t := by linarith
      rw [hβ_eq, hβ_eq, hβ_eq, hs]
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hAffγ : ∀ (p q : ℝ × ℝ) (s t : ℝ), s + t = 1 →
        γ (s • p + t • q) = s * γ p + t * γ q := by
      intro p q s t hst
      have hs : s = 1 - t := by linarith
      rw [hγ_eq, hγ_eq, hγ_eq, hs]
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hAffα : ∀ (p q : ℝ × ℝ) (s t : ℝ), s + t = 1 →
        α (s • p + t • q) = s * α p + t * α q := by
      intro p q s t hst
      have hs : s = 1 - t := by linarith
      rw [hα_eq, hα_eq, hα_eq, hAffβ p q s t hst, hAffγ p q s t hst, hs]
      ring
    have hHull : ∀ z : ℝ × ℝ, z ∈ triHull2D (x₀, x₁, x₂) ↔ 0 ≤ α z ∧ 0 ≤ β z ∧ 0 ≤ γ z := by
      intro z
      constructor
      · intro hz
        let T : Set (ℝ × ℝ) := {w | 0 ≤ α w ∧ 0 ≤ β w ∧ 0 ≤ γ w}
        have hSub : ({x₀, x₁, x₂} : Set (ℝ × ℝ)) ⊆ T := by
          rintro w (rfl | rfl | rfl)
          · exact ⟨by linarith [hV0.1], by linarith [hV0.2.1], by linarith [hV0.2.2]⟩
          · exact ⟨by linarith [hV1.1], by linarith [hV1.2.1], by linarith [hV1.2.2]⟩
          · exact ⟨by linarith [hV2.1], by linarith [hV2.2.1], by linarith [hV2.2.2]⟩
        have hConvT : Convex ℝ T := by
          intro p hp q hq s t hs ht hst
          refine ⟨?_, ?_, ?_⟩
          · rw [hAffα p q s t hst]; nlinarith [hp.1, hq.1]
          · rw [hAffβ p q s t hst]; nlinarith [hp.2.1, hq.2.1]
          · rw [hAffγ p q s t hst]; nlinarith [hp.2.2, hq.2.2]
        exact convexHull_min hSub hConvT hz
      · rintro ⟨hα0, hβ0, hγ0⟩
        have hConvC : Convex ℝ (triHull2D (x₀, x₁, x₂)) :=
          convex_convexHull ℝ ({x₀, x₁, x₂} : Set (ℝ × ℝ))
        have hx0_mem : x₀ ∈ triHull2D (x₀, x₁, x₂) :=
          subset_convexHull ℝ ({x₀, x₁, x₂} : Set (ℝ × ℝ)) (by simp)
        have hx1_mem : x₁ ∈ triHull2D (x₀, x₁, x₂) :=
          subset_convexHull ℝ ({x₀, x₁, x₂} : Set (ℝ × ℝ)) (by simp)
        have hx2_mem : x₂ ∈ triHull2D (x₀, x₁, x₂) :=
          subset_convexHull ℝ ({x₀, x₁, x₂} : Set (ℝ × ℝ)) (by simp)
        by_cases hs0 : β z + γ z = 0
        · have hβz : β z = 0 := by linarith
          have hγz : γ z = 0 := by linarith
          have hαz : α z = 1 := by linarith [hSum z]
          have hz_eq : z = x₀ := by
            calc z = α z • x₀ + β z • x₁ + γ z • x₂ := (hRec z).symm
              _ = (1 : ℝ) • x₀ + (0 : ℝ) • x₁ + (0 : ℝ) • x₂ := by rw [hαz, hβz, hγz]
              _ = x₀ := by simp
          rwa [hz_eq]
        · let s : ℝ := β z + γ z
          have hs_pos : 0 < s := lt_of_le_of_ne (by dsimp [s]; linarith) (Ne.symm hs0)
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let w : ℝ × ℝ := (β z / s) • x₁ + (γ z / s) • x₂
          have hw_mem : w ∈ triHull2D (x₀, x₁, x₂) := by
            refine hConvC hx1_mem hx2_mem (div_nonneg hβ0 (le_of_lt hs_pos))
              (div_nonneg hγ0 (le_of_lt hs_pos)) ?_
            dsimp [s]
            field_simp [hs_ne]
          have hz_eq : α z • x₀ + s • w = z := by
            calc α z • x₀ + s • w
                = α z • x₀ + β z • x₁ + γ z • x₂ := by
                  apply Prod.ext
                  · simp only [w, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                    field_simp [hs_ne]
                    ring
                  · simp only [w, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                    field_simp [hs_ne]
                    ring
              _ = z := hRec z
          rw [← hz_eq]
          exact hConvC hx0_mem hw_mem hα0 (le_of_lt hs_pos) (by dsimp [s]; linarith [hSum z])
    have hCombMem : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → u + v + w = 1 →
        u • x₀ + v • x₁ + w • x₂ ∈ triHull2D (x₀, x₁, x₂) := by
      intro u v w hu hv hw hsum
      obtain ⟨hu', hv', hw'⟩ := hUniq u v w (u • x₀ + v • x₁ + w • x₂) hsum rfl
      exact (hHull _).mpr ⟨hu' ▸ hu, hv' ▸ hv, hw' ▸ hw⟩
    have hProperExcl : ∀ z : ℝ × ℝ, 0 < α z → 0 < β z → 0 < γ z →
        ∀ S : Set (ℝ × ℝ),
          S ⊆ ({x₀, x₁, x₂} : Set (ℝ × ℝ)) →
          ¬ (({x₀, x₁, x₂} : Set (ℝ × ℝ)) ⊆ S) →
          z ∉ convexHull ℝ S := by
      intro z hα_pos hβ_pos hγ_pos S hS_sub hNotFull hz_in
      by_cases hx0 : x₀ ∈ S
      · by_cases hx1 : x₁ ∈ S
        · by_cases hx2 : x₂ ∈ S
          · apply hNotFull
            rintro p (rfl | rfl | rfl) <;> assumption
          · let H₂ : Set (ℝ × ℝ) := {w | γ w ≤ 0}
            have hSubH : S ⊆ H₂ := by
              intro p hp
              rcases hS_sub hp with hp_eq | hp_eq | hp_eq
              · change γ p ≤ 0; rw [hp_eq]; linarith [hV0.2.2]
              · change γ p ≤ 0; rw [hp_eq]; linarith [hV1.2.2]
              · exact False.elim (hx2 (hp_eq ▸ hp))
            have hConvH : Convex ℝ H₂ := by
              intro p hp q hq s t hs ht hst
              change γ (s • p + t • q) ≤ 0
              rw [hAffγ p q s t hst]
              have hp' : γ p ≤ 0 := hp
              have hq' : γ q ≤ 0 := hq
              nlinarith
            have hle : γ z ≤ 0 := convexHull_min hSubH hConvH hz_in
            linarith
        · let H₁ : Set (ℝ × ℝ) := {w | β w ≤ 0}
          have hSubH : S ⊆ H₁ := by
            intro p hp
            rcases hS_sub hp with hp_eq | hp_eq | hp_eq
            · change β p ≤ 0; rw [hp_eq]; linarith [hV0.2.1]
            · exact False.elim (hx1 (hp_eq ▸ hp))
            · change β p ≤ 0; rw [hp_eq]; linarith [hV2.2.1]
          have hConvH : Convex ℝ H₁ := by
            intro p hp q hq s t hs ht hst
            change β (s • p + t • q) ≤ 0
            rw [hAffβ p q s t hst]
            have hp' : β p ≤ 0 := hp
            have hq' : β q ≤ 0 := hq
            nlinarith
          have hle : β z ≤ 0 := convexHull_min hSubH hConvH hz_in
          linarith
      · let H₀ : Set (ℝ × ℝ) := {w | α w ≤ 0}
        have hSubH : S ⊆ H₀ := by
          intro p hp
          rcases hS_sub hp with hp_eq | hp_eq | hp_eq
          · exact False.elim (hx0 (hp_eq ▸ hp))
          · change α p ≤ 0; rw [hp_eq]; linarith [hV1.1]
          · change α p ≤ 0; rw [hp_eq]; linarith [hV2.1]
        have hConvH : Convex ℝ H₀ := by
          intro p hp q hq s t hs ht hst
          change α (s • p + t • q) ≤ 0
          rw [hAffα p q s t hst]
          have hp' : α p ≤ 0 := hp
          have hq' : α q ≤ 0 := hq
          nlinarith
        have hle : α z ≤ 0 := convexHull_min hSubH hConvH hz_in
        linarith
    have hStrictIntPerm : ∀ z : ℝ × ℝ, 0 < α z → 0 < β z → 0 < γ z →
        ∀ Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
          ({x₀, x₁, x₂} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ → z ∈ triInt2D Δ := by
      intro z hα_pos hβ_pos hγ_pos Δ hSubΔ
      have hNotSubPair : ∀ u v : ℝ × ℝ,
          ¬ (({x₀, x₁, x₂} : Set (ℝ × ℝ)) ⊆ ({u, v} : Set (ℝ × ℝ))) := by
        intro u v hsub
        have h0 : x₀ = u ∨ x₀ = v := by simpa using hsub (by simp)
        have h1 : x₁ = u ∨ x₁ = v := by simpa using hsub (by simp)
        have h2 : x₂ = u ∨ x₂ = v := by simpa using hsub (by simp)
        rcases h0 with h0u | h0v <;> rcases h1 with h1u | h1v <;> rcases h2 with h2u | h2v
        · exact hx01 (h0u.trans h1u.symm)
        · exact hx01 (h0u.trans h1u.symm)
        · exact hx02 (h0u.trans h2u.symm)
        · exact hx12 (h1v.trans h2v.symm)
        · exact hx12 (h1u.trans h2u.symm)
        · exact hx02 (h0v.trans h2v.symm)
        · exact hx01 (h0v.trans h1v.symm)
        · exact hx01 (h0v.trans h1v.symm)
      have hΔ1_mem : Δ.1 ∈ ({x₀, x₁, x₂} : Set (ℝ × ℝ)) := by
        by_contra hnot
        refine hNotSubPair Δ.2.1 Δ.2.2 ?_
        intro p hp
        rcases hSubΔ hp with rfl | rfl | rfl
        · exact False.elim (hnot hp)
        · simp
        · simp
      have hΔ2_mem : Δ.2.1 ∈ ({x₀, x₁, x₂} : Set (ℝ × ℝ)) := by
        by_contra hnot
        refine hNotSubPair Δ.1 Δ.2.2 ?_
        intro p hp
        rcases hSubΔ hp with rfl | rfl | rfl
        · simp
        · exact False.elim (hnot hp)
        · simp
      have hΔ3_mem : Δ.2.2 ∈ ({x₀, x₁, x₂} : Set (ℝ × ℝ)) := by
        by_contra hnot
        refine hNotSubPair Δ.1 Δ.2.1 ?_
        intro p hp
        rcases hSubΔ hp with rfl | rfl | rfl
        · simp
        · simp
        · exact False.elim (hnot hp)
      have hNotSeg : ∀ u ∈ ({x₀, x₁, x₂} : Set (ℝ × ℝ)),
          ∀ v ∈ ({x₀, x₁, x₂} : Set (ℝ × ℝ)), z ∉ segment ℝ u v := by
        intro u hu v hv hz_seg
        have hz_hull : z ∈ convexHull ℝ ({u, v} : Set (ℝ × ℝ)) :=
          segment_subset_convexHull (by simp) (by simp) hz_seg
        have huv_sub : ({u, v} : Set (ℝ × ℝ)) ⊆ ({x₀, x₁, x₂} : Set (ℝ × ℝ)) := by
          rintro p (rfl | rfl) <;> assumption
        exact hProperExcl z hα_pos hβ_pos hγ_pos {u, v} huv_sub (hNotSubPair u v) hz_hull
      have hz_hull0 : z ∈ triHull2D (x₀, x₁, x₂) :=
        (hHull z).mpr ⟨le_of_lt hα_pos, le_of_lt hβ_pos, le_of_lt hγ_pos⟩
      have hz_hullΔ : z ∈ triHull2D Δ := convexHull_mono hSubΔ hz_hull0
      refine ⟨hz_hullΔ, ?_⟩
      rintro ((h12 | h23) | h31)
      · exact hNotSeg Δ.1 hΔ1_mem Δ.2.1 hΔ2_mem h12
      · exact hNotSeg Δ.2.1 hΔ2_mem Δ.2.2 hΔ3_mem h23
      · exact hNotSeg Δ.2.2 hΔ3_mem Δ.1 hΔ1_mem h31
    exact ⟨hSum, hRec, hUniq, hHull, hCombMem, hProperExcl, hStrictIntPerm⟩

  intro a b d h c hDet hAff hc
  let α : (ℝ × ℝ) → ℝ := baryα a b d
  let β : (ℝ × ℝ) → ℝ := baryβ a b d
  let γ : (ℝ × ℝ) → ℝ := baryγ a b d
  obtain ⟨hSum, hRec, hUniq, hHull, _hCombMem, hProperExcl, hStrictIntPerm⟩ :=
    hBaryEngine a b d hDet
  have hConv_abd : Convex ℝ (triHull2D (a, b, d)) :=
    convex_convexHull ℝ ({a, b, d} : Set (ℝ × ℝ))
  have ha_mem : a ∈ triHull2D (a, b, d) :=
    subset_convexHull ℝ ({a, b, d} : Set (ℝ × ℝ)) (by simp)
  have hb_mem : b ∈ triHull2D (a, b, d) :=
    subset_convexHull ℝ ({a, b, d} : Set (ℝ × ℝ)) (by simp)
  have hd_mem : d ∈ triHull2D (a, b, d) :=
    subset_convexHull ℝ ({a, b, d} : Set (ℝ × ℝ)) (by simp)

  have hEval3 : ∀ q ∈ triHull2D (a, b, d),
      h q = α q * h a + β q * h b + γ q * h d := by
    intro q hq
    obtain ⟨hα0, hβ0, hγ0⟩ := (hHull q).mp hq
    by_cases hs0 : β q + γ q = 0
    · have hβz : β q = 0 := by linarith
      have hγz : γ q = 0 := by linarith
      have hαz : α q = 1 := by linarith [hSum q]
      have hq_eq : q = a := by
        calc q = α q • a + β q • b + γ q • d := (hRec q).symm
          _ = (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • d := by rw [hαz, hβz, hγz]
          _ = a := by simp
      rw [hαz, hβz, hγz, hq_eq]
      ring
    · let s : ℝ := β q + γ q
      have hs_pos : 0 < s := lt_of_le_of_ne (by dsimp [s]; linarith) (Ne.symm hs0)
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs_pos, by dsimp [s]; linarith [hSum q]⟩
      let τ : ℝ := γ q / s
      have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hγ0 (le_of_lt hs_pos), (div_le_one hs_pos).mpr (by dsimp [s]; linarith)⟩
      have h1τ : 1 - τ = β q / s := by
        dsimp [τ, s]
        field_simp [hs_ne]
        ring
      let w : ℝ × ℝ := (1 - τ) • b + τ • d
      have hw_mem : w ∈ triHull2D (a, b, d) :=
        hConv_abd hb_mem hd_mem (sub_nonneg.mpr hτ_Icc.2) hτ_Icc.1 (sub_add_cancel 1 τ)
      have hw_h : h w = (β q / s) * h b + (γ q / s) * h d := by
        dsimp [w]
        rw [hAff b hb_mem d hd_mem τ hτ_Icc, h1τ]
      have h1s : 1 - s = α q := by dsimp [s]; linarith [hSum q]
      have hq_eq : (1 - s) • a + s • w = q := by
        calc (1 - s) • a + s • w
            = α q • a + β q • b + γ q • d := by
              rw [h1s]
              apply Prod.ext
              · simp only [w, h1τ, τ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                field_simp [hs_ne]
                ring
              · simp only [w, h1τ, τ, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                field_simp [hs_ne]
                ring
          _ = q := hRec q
      calc h q = h ((1 - s) • a + s • w) := congrArg h hq_eq.symm
        _ = (1 - s) * h a + s * h w := hAff a ha_mem w hw_mem s hs_Icc
        _ = α q * h a + β q * h b + γ q * h d := by
          rw [h1s, hw_h]
          field_simp [hs_ne]
          ring

  have hConvSub : Convex ℝ {q ∈ triHull2D (a, b, d) | h q ≤ c} := by
    intro p hp q hq u v hu hv huv
    have hu_eq : u = 1 - v := by linarith
    have hv_Icc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv, by linarith⟩
    rw [hu_eq]
    refine ⟨hConv_abd hp.1 hq.1 (by linarith) hv (by ring), ?_⟩
    rw [hAff p hp.1 q hq.1 v hv_Icc]
    nlinarith [hp.2, hq.2]

  refine ⟨?_, ?_⟩
  · 
    intro ha0 hb4 hd4
    let β_b : ℝ := c / h b
    let β_d : ℝ := c / h d
    let q₀ : ℝ × ℝ := (1 - β_b) • a + β_b • b
    let q₁ : ℝ × ℝ := (1 - β_d) • a + β_d • d
    let p_star : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 4 : ℝ) • q₀ + (1 / 4 : ℝ) • q₁
    have hb_pos : 0 < h b := by linarith
    have hd_pos : 0 < h d := by linarith
    have hb_ne : h b ≠ 0 := ne_of_gt hb_pos
    have hd_ne : h d ≠ 0 := ne_of_gt hd_pos
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hβb_pos : 0 < β_b := div_pos hc hb_pos
    have hβd_pos : 0 < β_d := div_pos hc hd_pos
    have hβb_lt : β_b < 1 / 4 := by
      dsimp [β_b]
      rw [div_lt_iff₀ hb_pos]
      linarith
    have hβd_lt : β_d < 1 / 4 := by
      dsimp [β_d]
      rw [div_lt_iff₀ hd_pos]
      linarith
    have hβb_Icc : β_b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hβb_pos, by linarith⟩
    have hβd_Icc : β_d ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hβd_pos, by linarith⟩
    have hq0_mem : q₀ ∈ triHull2D (a, b, d) :=
      hConv_abd ha_mem hb_mem (by linarith) (le_of_lt hβb_pos) (by ring)
    have hq1_mem : q₁ ∈ triHull2D (a, b, d) :=
      hConv_abd ha_mem hd_mem (by linarith) (le_of_lt hβd_pos) (by ring)
    have hq0_h : h q₀ = c := by
      dsimp [q₀]
      rw [hAff a ha_mem b hb_mem β_b hβb_Icc, ha0]
      dsimp [β_b]
      field_simp [hb_ne]
      ring
    have hq1_h : h q₁ = c := by
      dsimp [q₁]
      rw [hAff a ha_mem d hd_mem β_d hβd_Icc, ha0]
      dsimp [β_d]
      field_simp [hd_ne]
      ring
    have hDet1 : 0 < det2D (q₀ - a) (q₁ - a) := by
      have hId : det2D (q₀ - a) (q₁ - a) = β_b * β_d * det2D (b - a) (d - a) := by
        simp only [q₀, q₁, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hId]
      exact mul_pos (mul_pos hβb_pos hβd_pos) hDet
    have hEq_c : {q ∈ triHull2D (a, b, d) | h q = c} = segment ℝ q₀ q₁ := by
      apply Set.Subset.antisymm
      · rintro q ⟨hq_mem, hq_c⟩
        obtain ⟨hα0, hβ0, hγ0⟩ := (hHull q).mp hq_mem
        have hlin : c = β q * h b + γ q * h d := by
          have hev := hEval3 q hq_mem
          rw [hq_c, ha0] at hev
          linarith
        let t : ℝ := γ q * h d / c
        have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hγ0 (le_of_lt hd_pos)) (le_of_lt hc)
        have ht1 : t ≤ 1 := (div_le_one hc).mpr (by nlinarith)
        have h1t : 1 - t = β q * h b / c := by
          dsimp [t]
          field_simp [hc_ne]
          linarith
        have htb : (1 - t) * β_b = β q := by
          rw [h1t]
          dsimp [β_b]
          field_simp [hc_ne, hb_ne]
        have htd : t * β_d = γ q := by
          dsimp [t, β_d]
          field_simp [hc_ne, hd_ne]
        rw [segment_eq_image ℝ q₀ q₁]
        refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
        calc (1 - t) • q₀ + t • q₁
            = α q • a + β q • b + γ q • d := by
              have hα_rel : α q = 1 - β q - γ q := by linarith [hSum q]
              rw [hα_rel, ← htb, ← htd]
              apply Prod.ext
              · simp only [q₀, q₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
              · simp only [q₀, q₁, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
          _ = q := hRec q
      · intro q hq_seg
        rw [segment_eq_image ℝ q₀ q₁] at hq_seg
        rcases hq_seg with ⟨t, ht, rfl⟩
        refine ⟨hConv_abd hq0_mem hq1_mem (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t), ?_⟩
        rw [hAff q₀ hq0_mem q₁ hq1_mem t ht, hq0_h, hq1_h]
        ring
    obtain ⟨_, _, hUniq1, _, hCombMem1, _, hStrictInt1⟩ := hBaryEngine a q₀ q₁ hDet1
    have hLe_c : {q ∈ triHull2D (a, b, d) | h q ≤ c} = triHull2D (a, q₀, q₁) := by
      apply Set.Subset.antisymm
      · rintro q ⟨hq_mem, hq_le⟩
        obtain ⟨hα0, hβ0, hγ0⟩ := (hHull q).mp hq_mem
        have hlin : β q * h b + γ q * h d ≤ c := by
          have hev := hEval3 q hq_mem
          rw [ha0] at hev
          linarith
        let μ₁ : ℝ := β q * h b / c
        let μ₂ : ℝ := γ q * h d / c
        let μ₀ : ℝ := 1 - μ₁ - μ₂
        have hμ1_0 : 0 ≤ μ₁ := div_nonneg (mul_nonneg hβ0 (le_of_lt hb_pos)) (le_of_lt hc)
        have hμ2_0 : 0 ≤ μ₂ := div_nonneg (mul_nonneg hγ0 (le_of_lt hd_pos)) (le_of_lt hc)
        have hμ12_le : μ₁ + μ₂ ≤ 1 := by
          have hsum_eq : μ₁ + μ₂ = (β q * h b + γ q * h d) / c := by
            dsimp [μ₁, μ₂]
            ring
          rw [hsum_eq]
          exact (div_le_one hc).mpr hlin
        have hμ0_0 : 0 ≤ μ₀ := by dsimp [μ₀]; linarith
        have hμb : μ₁ * β_b = β q := by
          dsimp [μ₁, β_b]
          field_simp [hc_ne, hb_ne]
        have hμd : μ₂ * β_d = γ q := by
          dsimp [μ₂, β_d]
          field_simp [hc_ne, hd_ne]
        have hq_comb : μ₀ • a + μ₁ • q₀ + μ₂ • q₁ = q := by
          calc μ₀ • a + μ₁ • q₀ + μ₂ • q₁
              = α q • a + β q • b + γ q • d := by
                have hα_rel : α q = 1 - β q - γ q := by linarith [hSum q]
                rw [hα_rel, ← hμb, ← hμd]
                apply Prod.ext
                · simp only [μ₀, q₀, q₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
                · simp only [μ₀, q₀, q₁, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
            _ = q := hRec q
        rw [← hq_comb]
        exact hCombMem1 μ₀ μ₁ μ₂ hμ0_0 hμ1_0 hμ2_0 (by dsimp [μ₀]; ring)
      · refine convexHull_min ?_ hConvSub
        rintro p (rfl | rfl | rfl)
        · exact ⟨ha_mem, by linarith [ha0]⟩
        · exact ⟨hq0_mem, le_of_eq hq0_h⟩
        · exact ⟨hq1_mem, le_of_eq hq1_h⟩
    have hp_lt_c : h p_star < c := by
      let m : ℝ × ℝ := (1 - (1 / 2 : ℝ)) • q₀ + (1 / 2 : ℝ) • q₁
      have hm_mem : m ∈ triHull2D (a, b, d) :=
        hConv_abd hq0_mem hq1_mem (by norm_num) (by norm_num) (by norm_num)
      have hm_h : h m = c := by
        dsimp [m]
        rw [hAff q₀ hq0_mem q₁ hq1_mem (1 / 2) ⟨by norm_num, by norm_num⟩, hq0_h, hq1_h]
        ring
      have hp_eq : p_star = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • m := by
        apply Prod.ext
        · simp only [p_star, m, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · simp only [p_star, m, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      rw [hp_eq, hAff a ha_mem m hm_mem (1 / 2) ⟨by norm_num, by norm_num⟩, ha0, hm_h]
      linarith
    have hp_int1 : p_star ∈ triInt2D (a, q₀, q₁) := by
      obtain ⟨h1, h2, h3⟩ := hUniq1 (1 / 2) (1 / 4) (1 / 4) p_star (by norm_num) rfl
      exact hStrictInt1 p_star (by linarith) (by linarith) (by linarith) (a, q₀, q₁) Set.Subset.rfl
    have hp_abd_comb :
        (1 - β_b / 4 - β_d / 4) • a + (β_b / 4) • b + (β_d / 4) • d = p_star := by
      apply Prod.ext
      · simp only [p_star, q₀, q₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [p_star, q₀, q₁, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    obtain ⟨hw_a, hw_b, hw_d⟩ :=
      hUniq (1 - β_b / 4 - β_d / 4) (β_b / 4) (β_d / 4) p_star (by ring) hp_abd_comb
    have hα_p_pos : 0 < α p_star := by linarith
    have hβ_p_pos : 0 < β p_star := by linarith
    have hγ_p_pos : 0 < γ p_star := by linarith
    have hp_hull : p_star ∈ triHull2D (a, b, d) :=
      (hHull p_star).mpr ⟨le_of_lt hα_p_pos, le_of_lt hβ_p_pos, le_of_lt hγ_p_pos⟩
    exact ⟨hDet1, hEq_c, hLe_c, hp_hull, hp_lt_c, hp_int1,
      hStrictIntPerm p_star hα_p_pos hβ_p_pos hγ_p_pos,
      hProperExcl p_star hα_p_pos hβ_p_pos hγ_p_pos⟩
  · 
    intro ha0 hd0 hb4
    let β₀ : ℝ := c / h b
    let q₀ : ℝ × ℝ := (1 - β₀) • a + β₀ • b
    let q₁ : ℝ × ℝ := (1 - β₀) • d + β₀ • b
    let p_star : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 4 : ℝ) • q₀ + (1 / 4 : ℝ) • q₁
    have hb_pos : 0 < h b := by linarith
    have hb_ne : h b ≠ 0 := ne_of_gt hb_pos
    have hβ0_pos : 0 < β₀ := div_pos hc hb_pos
    have hβ0_ne : β₀ ≠ 0 := ne_of_gt hβ0_pos
    have hβ0_lt : β₀ < 1 / 4 := by
      dsimp [β₀]
      rw [div_lt_iff₀ hb_pos]
      linarith
    have h1β_pos : 0 < 1 - β₀ := by linarith
    have h1β_ne : 1 - β₀ ≠ 0 := ne_of_gt h1β_pos
    have hβ0_Icc : β₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hβ0_pos, by linarith⟩
    have hq0_mem : q₀ ∈ triHull2D (a, b, d) :=
      hConv_abd ha_mem hb_mem (le_of_lt h1β_pos) (le_of_lt hβ0_pos) (by ring)
    have hq1_mem : q₁ ∈ triHull2D (a, b, d) :=
      hConv_abd hd_mem hb_mem (le_of_lt h1β_pos) (le_of_lt hβ0_pos) (by ring)
    have hq0_h : h q₀ = c := by
      dsimp [q₀]
      rw [hAff a ha_mem b hb_mem β₀ hβ0_Icc, ha0]
      dsimp [β₀]
      field_simp [hb_ne]
      ring
    have hq1_h : h q₁ = c := by
      dsimp [q₁]
      rw [hAff d hd_mem b hb_mem β₀ hβ0_Icc, hd0]
      dsimp [β₀]
      field_simp [hb_ne]
      ring
    have hDet1 : 0 < det2D (q₀ - a) (q₁ - a) := by
      have hId : det2D (q₀ - a) (q₁ - a) = β₀ * (1 - β₀) * det2D (b - a) (d - a) := by
        simp only [q₀, q₁, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hId]
      exact mul_pos (mul_pos hβ0_pos h1β_pos) hDet
    have hDet2 : 0 < det2D (q₁ - a) (d - a) := by
      have hId : det2D (q₁ - a) (d - a) = β₀ * det2D (b - a) (d - a) := by
        simp only [q₁, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hId]
      exact mul_pos hβ0_pos hDet
    have hEq_c : {q ∈ triHull2D (a, b, d) | h q = c} = segment ℝ q₀ q₁ := by
      apply Set.Subset.antisymm
      · rintro q ⟨hq_mem, hq_c⟩
        obtain ⟨hα0, _hβ0_q, hγ0⟩ := (hHull q).mp hq_mem
        have hβ_eq_β0 : β q = β₀ := by
          have hev := hEval3 q hq_mem
          rw [hq_c, ha0, hd0] at hev
          have hmul : β q * h b = c := by linarith
          dsimp [β₀]
          exact (eq_div_iff hb_ne).mpr hmul
        let t : ℝ := γ q / (1 - β₀)
        have ht0 : 0 ≤ t := div_nonneg hγ0 (le_of_lt h1β_pos)
        have ht1 : t ≤ 1 := (div_le_one h1β_pos).mpr (by linarith [hSum q, hβ_eq_β0])
        have ht_mul : t * (1 - β₀) = γ q := div_mul_cancel₀ (γ q) h1β_ne
        have h1t_mul : (1 - t) * (1 - β₀) = α q := by linarith [hSum q, hβ_eq_β0, ht_mul]
        rw [segment_eq_image ℝ q₀ q₁]
        refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
        calc (1 - t) • q₀ + t • q₁
            = α q • a + β q • b + γ q • d := by
              rw [← h1t_mul, ← ht_mul, hβ_eq_β0]
              apply Prod.ext
              · simp only [q₀, q₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
              · simp only [q₀, q₁, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
          _ = q := hRec q
      · intro q hq_seg
        rw [segment_eq_image ℝ q₀ q₁] at hq_seg
        rcases hq_seg with ⟨t, ht, rfl⟩
        refine ⟨hConv_abd hq0_mem hq1_mem (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t), ?_⟩
        rw [hAff q₀ hq0_mem q₁ hq1_mem t ht, hq0_h, hq1_h]
        ring
    obtain ⟨_, _, hUniq1, _, hCombMem1, _, hStrictInt1⟩ := hBaryEngine a q₀ q₁ hDet1
    obtain ⟨_, _, _, hHull2, hCombMem2, _, _⟩ := hBaryEngine a q₁ d hDet2
    have hLe_c : {q ∈ triHull2D (a, b, d) | h q ≤ c} =
        triHull2D (a, q₀, q₁) ∪ triHull2D (a, q₁, d) := by
      apply Set.Subset.antisymm
      · rintro q ⟨hq_mem, hq_le⟩
        obtain ⟨hα0, hβ0_q, hγ0⟩ := (hHull q).mp hq_mem
        have hβ_le : β q ≤ β₀ := by
          have hev := hEval3 q hq_mem
          rw [ha0, hd0] at hev
          dsimp [β₀]
          exact (le_div_iff₀ hb_pos).mpr (by linarith)
        have hβ_div_le : β q / β₀ ≤ 1 := (div_le_one hβ0_pos).mpr hβ_le
        by_cases hDiag : γ q * β₀ ≤ β q * (1 - β₀)
        · left
          have hdiv_le : γ q / (1 - β₀) ≤ β q / β₀ :=
            (div_le_div_iff₀ h1β_pos hβ0_pos).mpr hDiag
          let μ₀ : ℝ := 1 - β q / β₀
          let μ₁ : ℝ := β q / β₀ - γ q / (1 - β₀)
          let μ₂ : ℝ := γ q / (1 - β₀)
          have hμ0_0 : 0 ≤ μ₀ := by dsimp [μ₀]; linarith
          have hμ1_0 : 0 ≤ μ₁ := by dsimp [μ₁]; linarith
          have hμ2_0 : 0 ≤ μ₂ := div_nonneg hγ0 (le_of_lt h1β_pos)
          have hq_comb : μ₀ • a + μ₁ • q₀ + μ₂ • q₁ = q := by
            calc μ₀ • a + μ₁ • q₀ + μ₂ • q₁
                = α q • a + β q • b + γ q • d := by
                  have hα_rel : α q = 1 - β q - γ q := by linarith [hSum q]
                  rw [hα_rel]
                  apply Prod.ext
                  · simp only [μ₀, μ₁, μ₂, q₀, q₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                    field_simp [hβ0_ne, h1β_ne]
                    ring
                  · simp only [μ₀, μ₁, μ₂, q₀, q₁, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                    field_simp [hβ0_ne, h1β_ne]
                    ring
              _ = q := hRec q
          rw [← hq_comb]
          exact hCombMem1 μ₀ μ₁ μ₂ hμ0_0 hμ1_0 hμ2_0 (by dsimp [μ₀, μ₁, μ₂]; ring)
        · right
          have hDiag' : β q * (1 - β₀) < γ q * β₀ := not_le.mp hDiag
          have hdiv_lt : β q * (1 - β₀) / β₀ < γ q := (div_lt_iff₀ hβ0_pos).mpr hDiag'
          let ν₀ : ℝ := α q
          let ν₁ : ℝ := β q / β₀
          let ν₂ : ℝ := γ q - β q * (1 - β₀) / β₀
          have hν0_0 : 0 ≤ ν₀ := hα0
          have hν1_0 : 0 ≤ ν₁ := div_nonneg hβ0_q (le_of_lt hβ0_pos)
          have hν2_0 : 0 ≤ ν₂ := by dsimp [ν₂]; linarith
          have hν_sum : ν₀ + ν₁ + ν₂ = 1 := by
            have h12 : ν₁ + ν₂ = β q + γ q := by
              dsimp [ν₁, ν₂]
              field_simp [hβ0_ne]
              ring
            dsimp [ν₀]
            linarith [hSum q, h12]
          have hq_comb : ν₀ • a + ν₁ • q₁ + ν₂ • d = q := by
            calc ν₀ • a + ν₁ • q₁ + ν₂ • d
                = α q • a + β q • b + γ q • d := by
                  apply Prod.ext
                  · simp only [ν₀, ν₁, ν₂, q₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                    field_simp [hβ0_ne]
                    ring
                  · simp only [ν₀, ν₁, ν₂, q₁, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                    field_simp [hβ0_ne]
                    ring
              _ = q := hRec q
          rw [← hq_comb]
          exact hCombMem2 ν₀ ν₁ ν₂ hν0_0 hν1_0 hν2_0 hν_sum
      · refine Set.union_subset (convexHull_min ?_ hConvSub) (convexHull_min ?_ hConvSub)
        · rintro p (rfl | rfl | rfl)
          · exact ⟨ha_mem, by linarith [ha0]⟩
          · exact ⟨hq0_mem, le_of_eq hq0_h⟩
          · exact ⟨hq1_mem, le_of_eq hq1_h⟩
        · rintro p (rfl | rfl | rfl)
          · exact ⟨ha_mem, by linarith [ha0]⟩
          · exact ⟨hq1_mem, le_of_eq hq1_h⟩
          · exact ⟨hd_mem, by linarith [hd0]⟩
    have hp_lt_c : h p_star < c := by
      let m : ℝ × ℝ := (1 - (1 / 2 : ℝ)) • q₀ + (1 / 2 : ℝ) • q₁
      have hm_mem : m ∈ triHull2D (a, b, d) :=
        hConv_abd hq0_mem hq1_mem (by norm_num) (by norm_num) (by norm_num)
      have hm_h : h m = c := by
        dsimp [m]
        rw [hAff q₀ hq0_mem q₁ hq1_mem (1 / 2) ⟨by norm_num, by norm_num⟩, hq0_h, hq1_h]
        ring
      have hp_eq : p_star = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • m := by
        apply Prod.ext
        · simp only [p_star, m, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · simp only [p_star, m, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      rw [hp_eq, hAff a ha_mem m hm_mem (1 / 2) ⟨by norm_num, by norm_num⟩, ha0, hm_h]
      linarith
    have hp_int1 : p_star ∈ triInt2D (a, q₀, q₁) := by
      obtain ⟨h1, h2, h3⟩ := hUniq1 (1 / 2) (1 / 4) (1 / 4) p_star (by norm_num) rfl
      exact hStrictInt1 p_star (by linarith) (by linarith) (by linarith) (a, q₀, q₁) Set.Subset.rfl
    have hp_not_τ2 : p_star ∉ triHull2D (a, q₁, d) := by
      intro hp_in2
      have hγ2_nonneg : 0 ≤ baryγ a q₁ d p_star := ((hHull2 p_star).mp hp_in2).2.2
      have hNum_eq :
          det2D (q₁ - a) (p_star - a) =
            -((1 / 4 : ℝ) * β₀ * (1 - β₀) * det2D (b - a) (d - a)) := by
        simp only [p_star, q₀, q₁, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hPos : 0 < (1 / 4 : ℝ) * β₀ * (1 - β₀) * det2D (b - a) (d - a) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hβ0_pos) h1β_pos) hDet
      have hNum_neg : det2D (q₁ - a) (p_star - a) < 0 := by linarith
      have hγ2_neg : baryγ a q₁ d p_star < 0 :=
        div_neg_of_neg_of_pos hNum_neg hDet2
      linarith
    have hp_abd_comb :
        ((3 - β₀) / 4) • a + (β₀ / 2) • b + ((1 - β₀) / 4) • d = p_star := by
      apply Prod.ext
      · simp only [p_star, q₀, q₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [p_star, q₀, q₁, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    obtain ⟨hw_a, hw_b, hw_d⟩ :=
      hUniq ((3 - β₀) / 4) (β₀ / 2) ((1 - β₀) / 4) p_star (by ring) hp_abd_comb
    have hα_p_pos : 0 < α p_star := by linarith
    have hβ_p_pos : 0 < β p_star := by linarith
    have hγ_p_pos : 0 < γ p_star := by linarith
    have hp_hull : p_star ∈ triHull2D (a, b, d) :=
      (hHull p_star).mpr ⟨le_of_lt hα_p_pos, le_of_lt hβ_p_pos, le_of_lt hγ_p_pos⟩
    exact ⟨hDet1, hDet2, hEq_c, hLe_c, hp_hull, hp_lt_c, hp_int1, hp_not_τ2,
      hStrictIntPerm p_star hα_p_pos hβ_p_pos hγ_p_pos,
      hProperExcl p_star hα_p_pos hβ_p_pos hγ_p_pos⟩


theorem collar_ring_chord_intersections_and_simple_polys : ∀ (C₂ C₂_rim : List (ℝ × ℝ)) (σ_side : ℝ) (Φ₂₁ : R3 → R3)
      (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (h_touch : ℝ) (M₀ : ℕ)
      (idx_base : Fin M₀ → Fin C₂_sub.length)
      (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
      (u_base v_out : Fin M₀ → ℝ × ℝ)
      (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (c : ℝ),
      (∀ (P : List (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × ℝ),
        IsSimplePoly2D P →
        Set.InjOn ψ (polyEdgeSet2D P) →
        (∀ j : Fin P.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          ψ ((1 - α) • (P[j.val]'j.isLt) +
              α • (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) =
            (1 - α) • ψ (P[j.val]'j.isLt) +
              α • ψ (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) →
        IsSimplePoly2D (P.map ψ) ∧ polyEdgeSet2D (P.map ψ) = ψ '' polyEdgeSet2D P) →
      (σ_side = 1 ∨ σ_side = -1) →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2_0 : Set R3 := {mkCubePt q 0 | q ∈ B_col2}
       Set.InjOn Φ₂₁ W_col2_0 →
       (∀ q ∈ polyEdgeSet2D C₂, (Φ₂₁ (mkCubePt q 0)) 2 = 0) →
       CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ →
       0 < h_touch →
       (∀ Δ ∈ T₀, ∀ p ∈ tri2Verts Δ, p ∉ polyEdgeSet2D C₂ →
         h_touch ≤ σ_side * (Φ₂₁ (mkCubePt p 0)) 2) →
       ctr_OrientedRingData C₂ C₂_rim C₂_sub T₀
         M₀ idx_base first_ring last_ring u_base v_out Δ_ring →
       0 < c →
       4 * c < h_touch →
       let K_c : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
         let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
         (1 - c / hv) • u_base k + (c / hv) • v_out k)
       let Γ_c : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
         let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
         let qk := (1 - c / hv) • u_base k + (c / hv) • v_out k
         ((Φ₂₁ (mkCubePt qk 0)) 0, (Φ₂₁ (mkCubePt qk 0)) 1))
       IsSimplePoly2D K_c ∧
       IsSimplePoly2D Γ_c ∧
       polyEdgeSet2D K_c ⊆ {q ∈ B_col2 | σ_side * (Φ₂₁ (mkCubePt q 0)) 2 = c} ∧
       (∀ k : Fin M₀,
         K_c.getD k.val (0, 0) ∈ B_col2 ∧
         Φ₂₁ (mkCubePt (K_c.getD k.val (0, 0)) 0) =
           mkCubePt (Γ_c.getD k.val (0, 0)) (σ_side * c))) :=
by
  classical
  intro C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀ h_touch M₀
    idx_base first_ring last_ring u_base v_out Δ_ring c
    hPolyMap hσ_side B_col2 W_col2_0
    hInj_Wcol2_0 hZero_C2 hBaseTri hh_touch_pos hh_touch_spec
    hRing hc_pos h4c_touch K_c Γ_c
  obtain ⟨_, hEdge_sub, _, _, _, _, _, hT0_union, hT0_inter, _, hT0_baseEdge, hT0_radEdge, hT0_aff⟩ :=
    id hBaseTri
  obtain ⟨hM0_ge3, _, _, _, _, _, hInj_Δring, hRing_k, _⟩ := id hRing

  let h : ℝ × ℝ → ℝ := fun q => σ_side * (Φ₂₁ (mkCubePt q 0)) 2
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q =>
    ((Φ₂₁ (mkCubePt q 0)) 0, (Φ₂₁ (mkCubePt q 0)) 1)

  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hMk_self : ∀ x : R3, mkCubePt (x 0, x 1) (x 2) = x := by
    intro x
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
  have hMk_inj : ∀ {p q : ℝ × ℝ}, mkCubePt p 0 = mkCubePt q 0 → p = q := by
    intro p q hEq
    have h1 : p.1 = q.1 := by
      have := congrArg (fun x : R3 => x 0) hEq
      simpa only [hMk_0] using this
    have h2 : p.2 = q.2 := by
      have := congrArg (fun x : R3 => x 1) hEq
      simpa only [hMk_1] using this
    exact Prod.ext h1 h2
  have hMk_comb : ∀ (p q : ℝ × ℝ) (t : ℝ),
      mkCubePt ((1 - t) • p + t • q) 0 =
        (1 - t) • mkCubePt p 0 + t • mkCubePt q 0 := by
    intro p q t
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
  have hσ_sq : σ_side * σ_side = 1 := by
    rcases hσ_side with rfl | rfl <;> norm_num

  have hTriAff : ∀ Δ ∈ T₀, ∀ p ∈ triHull2D Δ, ∀ q ∈ triHull2D Δ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • p + t • q ∈ triHull2D Δ ∧
      h ((1 - t) • p + t • q) = (1 - t) * h p + t * h q ∧
      ψ ((1 - t) • p + t • q) = (1 - t) • ψ p + t • ψ q := by
    intro Δ hΔ p hp q hq t ht
    obtain ⟨A, hA⟩ := hT0_aff Δ hΔ
    have hcomb : (1 - t) • p + t • q ∈ triHull2D Δ :=
      (convex_convexHull ℝ (tri2Verts Δ)) hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hΦ : Φ₂₁ (mkCubePt ((1 - t) • p + t • q) 0) =
        (1 - t) • Φ₂₁ (mkCubePt p 0) + t • Φ₂₁ (mkCubePt q 0) := by
      rw [hA _ hcomb, hA _ hp, hA _ hq, hMk_comb]
      calc A ((1 - t) • mkCubePt p 0 + t • mkCubePt q 0)
          = A (AffineMap.lineMap (mkCubePt p 0) (mkCubePt q 0) t) := by
            rw [AffineMap.lineMap_apply_module]
        _ = AffineMap.lineMap (A (mkCubePt p 0)) (A (mkCubePt q 0)) t :=
            AffineMap.apply_lineMap A _ _ t
        _ = (1 - t) • A (mkCubePt p 0) + t • A (mkCubePt q 0) :=
            AffineMap.lineMap_apply_module _ _ t
    refine ⟨hcomb, ?_, ?_⟩
    · dsimp only [h]
      have h2 : (Φ₂₁ (mkCubePt ((1 - t) • p + t • q) 0)) 2 =
          (1 - t) * (Φ₂₁ (mkCubePt p 0)) 2 + t * (Φ₂₁ (mkCubePt q 0)) 2 := by
        rw [hΦ]
        simp
      rw [h2]
      ring
    · dsimp only [ψ]
      rw [hΦ]
      ext <;> simp

  let nextIdx : Fin M₀ → Fin M₀ := fun k =>
    ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let prevIdx : Fin M₀ → Fin M₀ := fun k =>
    ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

  have hNext_val : ∀ k : Fin M₀,
      (k.val + 1 < M₀ ∧ (nextIdx k).val = k.val + 1) ∨
      (k.val + 1 = M₀ ∧ (nextIdx k).val = 0) := by
    intro k
    have hk_lt : k.val < M₀ := k.isLt
    by_cases hk1 : k.val + 1 < M₀
    · exact Or.inl ⟨hk1, Nat.mod_eq_of_lt hk1⟩
    · have heq : k.val + 1 = M₀ := by omega
      refine Or.inr ⟨heq, ?_⟩
      change (k.val + 1) % M₀ = 0
      rw [heq, Nat.mod_self]

  have hPrev_val : ∀ k : Fin M₀,
      (k.val = 0 ∧ (prevIdx k).val = M₀ - 1) ∨
      (0 < k.val ∧ (prevIdx k).val = k.val - 1) := by
    intro k
    have hk_lt : k.val < M₀ := k.isLt
    by_cases hk0 : k.val = 0
    · refine Or.inl ⟨hk0, ?_⟩
      change (k.val + M₀ - 1) % M₀ = M₀ - 1
      rw [hk0, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
      refine Or.inr ⟨hk_pos, ?_⟩
      change (k.val + M₀ - 1) % M₀ = k.val - 1
      have hrew : k.val + M₀ - 1 = (k.val - 1) + M₀ := by omega
      rw [hrew, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)

  have hNext_ne : ∀ k : Fin M₀, nextIdx k ≠ k := by
    intro k hEq
    have hv : (nextIdx k).val = k.val := congrArg Fin.val hEq
    rcases hNext_val k with ⟨_, h1⟩ | ⟨h2, h0⟩ <;> omega

  have hPrev_ne : ∀ k : Fin M₀, prevIdx k ≠ k := by
    intro k hEq
    have hv : (prevIdx k).val = k.val := congrArg Fin.val hEq
    rcases hPrev_val k with ⟨h0, h1⟩ | ⟨hpos, h1⟩ <;> omega

  have hNext_ne_prev : ∀ k : Fin M₀, nextIdx k ≠ prevIdx k := by
    intro k hEq
    have hv : (nextIdx k).val = (prevIdx k).val := congrArg Fin.val hEq
    rcases hNext_val k with ⟨hk1, hn⟩ | ⟨hk1, hn⟩ <;>
      rcases hPrev_val k with ⟨hk0, hp⟩ | ⟨hk0, hp⟩ <;> omega

  have hPrev_next : ∀ k : Fin M₀, prevIdx (nextIdx k) = k := by
    intro k
    apply Fin.ext
    rcases hNext_val k with ⟨hk1, hn⟩ | ⟨hk1, hn⟩ <;>
      rcases hPrev_val (nextIdx k) with ⟨hn0, hp⟩ | ⟨hn0, hp⟩ <;> omega

  have hNext_prev : ∀ k : Fin M₀, nextIdx (prevIdx k) = k := by
    intro k
    apply Fin.ext
    rcases hPrev_val k with ⟨hk0, hp⟩ | ⟨hk0, hp⟩ <;>
      rcases hNext_val (prevIdx k) with ⟨hp1, hn⟩ | ⟨hp1, hn⟩ <;> omega

  have hNext2_val : ∀ k : Fin M₀, (nextIdx (nextIdx k)).val = (k.val + 2) % M₀ := by
    intro k
    change ((k.val + 1) % M₀ + 1) % M₀ = (k.val + 2) % M₀
    rw [Nat.mod_add_mod, Nat.add_assoc]

  let q_vert : Fin M₀ → ℝ × ℝ := fun k =>
    (1 - c / h (v_out k)) • u_base k + (c / h (v_out k)) • v_out k
  have hKc_def : K_c = List.ofFn q_vert := rfl
  have hΓc_def : Γ_c = List.ofFn (ψ ∘ q_vert) := rfl

  have hu_mem_sub : ∀ r : Fin M₀, u_base r ∈ C₂_sub := by
    intro r
    rw [(hRing_k r).1]
    exact List.getElem_mem _

  have hu_mem_C2 : ∀ r : Fin M₀, u_base r ∈ polyEdgeSet2D C₂ := by
    intro r
    rw [← hEdge_sub, (hRing_k r).1]
    exact Set.mem_iUnion.mpr ⟨idx_base r, left_mem_segment ℝ _ _⟩

  have hu_zero : ∀ r : Fin M₀, h (u_base r) = 0 := by
    intro r
    dsimp only [h]
    rw [hZero_C2 _ (hu_mem_C2 r), mul_zero]

  have hv_not_C2 : ∀ r : Fin M₀, v_out r ∉ polyEdgeSet2D C₂ :=
    fun r => (hRing_k r).2.1.2

  have hv_gt4c : ∀ r : Fin M₀, 4 * c < h (v_out r) := by
    intro r
    obtain ⟨_, hv_out, hΔr_mem, _, huv_sub, _⟩ := hRing_k r
    have hv_vert : v_out r ∈ tri2Verts (Δ_ring r) := huv_sub (Or.inr rfl)
    have hv_ge : h_touch ≤ h (v_out r) :=
      hh_touch_spec (Δ_ring r) hΔr_mem (v_out r) hv_vert hv_out.2
    linarith

  have hv_pos : ∀ r : Fin M₀, 0 < h (v_out r) := by
    intro r
    linarith [hv_gt4c r, hc_pos]

  have hβ_pos : ∀ r : Fin M₀, 0 < c / h (v_out r) :=
    fun r => div_pos hc_pos (hv_pos r)

  have hβ_lt_quarter : ∀ r : Fin M₀, c / h (v_out r) < 1 / 4 := by
    intro r
    rw [div_lt_iff₀ (hv_pos r)]
    linarith [hv_gt4c r]

  have hβ_Icc : ∀ r : Fin M₀, c / h (v_out r) ∈ Set.Icc (0 : ℝ) 1 := by
    intro r
    exact ⟨le_of_lt (hβ_pos r), by linarith [hβ_lt_quarter r]⟩

  have hΔring_sub_Bcol2 : ∀ r : Fin M₀, triHull2D (Δ_ring r) ⊆ B_col2 := by
    intro r q hq
    dsimp only [B_col2]
    rw [← hT0_union]
    exact Set.mem_biUnion (hRing_k r).2.2.1 hq

  have hq_hull_cur : ∀ r : Fin M₀, q_vert r ∈ triHull2D (Δ_ring r) := by
    intro r
    obtain ⟨_, _, hΔr_mem, _, huv_r, _⟩ := hRing_k r
    have hu_h : u_base r ∈ triHull2D (Δ_ring r) :=
      subset_convexHull ℝ (tri2Verts (Δ_ring r)) (huv_r (Or.inl rfl))
    have hv_h : v_out r ∈ triHull2D (Δ_ring r) :=
      subset_convexHull ℝ (tri2Verts (Δ_ring r)) (huv_r (Or.inr rfl))
    exact (hTriAff (Δ_ring r) hΔr_mem (u_base r) hu_h (v_out r) hv_h _ (hβ_Icc r)).1

  have hq_Bcol2 : ∀ r : Fin M₀, q_vert r ∈ B_col2 :=
    fun r => hΔring_sub_Bcol2 r (hq_hull_cur r)

  have hq_ht : ∀ r : Fin M₀, h (q_vert r) = c := by
    intro r
    obtain ⟨_, _, hΔr_mem, _, huv_r, _⟩ := hRing_k r
    have hu_h : u_base r ∈ triHull2D (Δ_ring r) :=
      subset_convexHull ℝ (tri2Verts (Δ_ring r)) (huv_r (Or.inl rfl))
    have hv_h : v_out r ∈ triHull2D (Δ_ring r) :=
      subset_convexHull ℝ (tri2Verts (Δ_ring r)) (huv_r (Or.inr rfl))
    have hEq := (hTriAff (Δ_ring r) hΔr_mem (u_base r) hu_h (v_out r) hv_h _ (hβ_Icc r)).2.1
    dsimp only [q_vert]
    rw [hEq, hu_zero r, mul_zero, zero_add, div_mul_cancel₀ c (ne_of_gt (hv_pos r))]

  have huv_prev : ∀ r : Fin M₀,
      ({u_base r, v_out r} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring (prevIdx r)) :=
    fun r => (hRing_k r).2.2.2.1

  have hq_next_hull : ∀ k : Fin M₀, q_vert (nextIdx k) ∈ triHull2D (Δ_ring k) := by
    intro k
    have hSub : ({u_base (nextIdx k), v_out (nextIdx k)} : Set (ℝ × ℝ)) ⊆
        tri2Verts (Δ_ring k) := by
      simpa only [hPrev_next k] using huv_prev (nextIdx k)
    have hΔk_mem : Δ_ring k ∈ T₀ := (hRing_k k).2.2.1
    have hu_h : u_base (nextIdx k) ∈ triHull2D (Δ_ring k) :=
      subset_convexHull ℝ (tri2Verts (Δ_ring k)) (hSub (Or.inl rfl))
    have hv_h : v_out (nextIdx k) ∈ triHull2D (Δ_ring k) :=
      subset_convexHull ℝ (tri2Verts (Δ_ring k)) (hSub (Or.inr rfl))
    exact (hTriAff (Δ_ring k) hΔk_mem _ hu_h _ hv_h _ (hβ_Icc (nextIdx k))).1

  have hChordEval : ∀ (k : Fin M₀) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      let q_α := (1 - α) • q_vert k + α • q_vert (nextIdx k)
      q_α ∈ triHull2D (Δ_ring k) ∧
      h q_α = c ∧
      ψ q_α = (1 - α) • ψ (q_vert k) + α • ψ (q_vert (nextIdx k)) := by
    intro k α hα
    have hΔk_mem : Δ_ring k ∈ T₀ := (hRing_k k).2.2.1
    obtain ⟨hHull, hHt, hPsi⟩ :=
      hTriAff (Δ_ring k) hΔk_mem (q_vert k) (hq_hull_cur k)
        (q_vert (nextIdx k)) (hq_next_hull k) α hα
    refine ⟨hHull, ?_, hPsi⟩
    rw [hHt, hq_ht k, hq_ht (nextIdx k)]
    ring

  have hSeg_in_ring : ∀ (k : Fin M₀) (x : ℝ × ℝ),
      x ∈ segment ℝ (q_vert k) (q_vert (nextIdx k)) →
      x ∈ triHull2D (Δ_ring k) ∧ h x = c := by
    intro k x hx
    rw [segment_eq_image ℝ] at hx
    rcases hx with ⟨α, hα, rfl⟩
    have hc_ev := hChordEval k α hα
    exact ⟨hc_ev.1, hc_ev.2.1⟩

  have hLen : K_c.length = M₀ := by
    rw [hKc_def, List.length_ofFn]

  have hGetKc : ∀ (a : ℕ) (ha : a < K_c.length),
      K_c[a]'ha = q_vert ⟨a, hLen ▸ ha⟩ := by
    intro a ha
    change (List.ofFn q_vert)[a]'ha = q_vert ⟨a, hLen ▸ ha⟩
    rw [List.getElem_ofFn]

  have hEdge_Kc_sub : polyEdgeSet2D K_c ⊆
      {q ∈ B_col2 | σ_side * (Φ₂₁ (mkCubePt q 0)) 2 = c} := by
    intro q hq
    rcases Set.mem_iUnion.mp hq with ⟨i, hi_seg⟩
    let k : Fin M₀ := ⟨i.val, hLen ▸ i.isLt⟩
    have hg0 : K_c[i.val]'i.isLt = q_vert k := hGetKc i.val i.isLt
    have hg1 : K_c[(i.val + 1) % K_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        q_vert (nextIdx k) := by
      rw [hGetKc]
      congr 1
      apply Fin.ext
      simp only [k, nextIdx, hLen]
    rw [hg0, hg1] at hi_seg
    obtain ⟨hq_hull, hq_c⟩ := hSeg_in_ring k q hi_seg
    exact ⟨hΔring_sub_Bcol2 k hq_hull, hq_c⟩

  have hVerts_Kc : ∀ k : Fin M₀,
      K_c.getD k.val (0, 0) ∈ B_col2 ∧
      Φ₂₁ (mkCubePt (K_c.getD k.val (0, 0)) 0) =
        mkCubePt (Γ_c.getD k.val (0, 0)) (σ_side * c) := by
    intro k
    have hk_Kc : k.val < K_c.length := hLen.symm ▸ k.isLt
    have hLenΓ : Γ_c.length = M₀ := by rw [hΓc_def, List.length_ofFn]
    have hk_Γc : k.val < Γ_c.length := hLenΓ.symm ▸ k.isLt
    have hgetK : K_c.getD k.val (0, 0) = q_vert k := by
      rw [List.getD_eq_getElem K_c (0, 0) hk_Kc, hGetKc]
    have hgetΓ : Γ_c.getD k.val (0, 0) = ψ (q_vert k) := by
      rw [List.getD_eq_getElem Γ_c (0, 0) hk_Γc]
      change (List.ofFn (ψ ∘ q_vert))[k.val]'hk_Γc = ψ (q_vert k)
      rw [List.getElem_ofFn]
      rfl
    rw [hgetK, hgetΓ]
    refine ⟨hq_Bcol2 k, ?_⟩
    have hz_c : (Φ₂₁ (mkCubePt (q_vert k) 0)) 2 = σ_side * c := by
      have hh_c : σ_side * (Φ₂₁ (mkCubePt (q_vert k) 0)) 2 = c := hq_ht k
      calc (Φ₂₁ (mkCubePt (q_vert k) 0)) 2
          = (σ_side * σ_side) * (Φ₂₁ (mkCubePt (q_vert k) 0)) 2 := by rw [hσ_sq, one_mul]
        _ = σ_side * (σ_side * (Φ₂₁ (mkCubePt (q_vert k) 0)) 2) := by ring
        _ = σ_side * c := by rw [hh_c]
    dsimp only [ψ]
    conv_lhs => rw [← hMk_self (Φ₂₁ (mkCubePt (q_vert k) 0))]
    rw [hz_c]

  have hVert_ne : ∀ k : Fin M₀, q_vert k ≠ q_vert (nextIdx k) := by
    intro k hEq
    let kp1 := nextIdx k
    rcases (hRing_k k).2.2.2.2.2 with ⟨hu_eq, _, _, hDet⟩ | ⟨hv_eq, hu_ne, _, _, _⟩
    · let β_k := c / h (v_out k)
      let β_kp1 := c / h (v_out kp1)
      have hdiff0 : q_vert k - u_base k = β_k • (v_out k - u_base k) := by
        ext <;> simp [q_vert, β_k] <;> ring
      have hdiff1 : q_vert kp1 - u_base k = β_kp1 • (v_out kp1 - u_base k) := by
        have hq1 : q_vert kp1 = (1 - β_kp1) • u_base k + β_kp1 • v_out kp1 := by
          dsimp only [q_vert, β_kp1, kp1]
          rw [← hu_eq]
        rw [hq1]
        ext <;> simp <;> ring
      have hDet_pos : 0 < det2D (q_vert k - u_base k) (q_vert kp1 - u_base k) := by
        rw [hdiff0, hdiff1]
        have hscale : det2D (β_k • (v_out k - u_base k)) (β_kp1 • (v_out kp1 - u_base k)) =
            β_k * β_kp1 * det2D (v_out k - u_base k) (v_out kp1 - u_base k) := by
          simp [det2D]
          ring
        rw [hscale]
        exact mul_pos (mul_pos (hβ_pos k) (hβ_pos kp1)) hDet
      have hDet_zero : det2D (q_vert k - u_base k) (q_vert kp1 - u_base k) = 0 := by
        change det2D (q_vert k - u_base k) (q_vert (nextIdx k) - u_base k) = 0
        rw [← hEq]
        simp [det2D]
        ring
      linarith
    · let β_k := c / h (v_out k)
      have hsub : q_vert kp1 - q_vert k = (1 - β_k) • (u_base kp1 - u_base k) := by
        have hq1 : q_vert kp1 = (1 - β_k) • u_base kp1 + β_k • v_out k := by
          dsimp only [q_vert, β_k, kp1]
          rw [← hv_eq]
        rw [hq1]
        ext <;> simp [q_vert, β_k] <;> ring
      have hzero : (1 - β_k) • (u_base kp1 - u_base k) = 0 := by
        rw [← hsub]
        exact sub_eq_zero.mpr hEq.symm
      have h1β_ne : (1 - β_k : ℝ) ≠ 0 := by
        have hlt := hβ_lt_quarter k
        dsimp only [β_k] at *
        linarith
      rcases smul_eq_zero.mp hzero with hbad | huv0
      · exact h1β_ne hbad
      · exact hu_ne (sub_eq_zero.mp huv0).symm

  have hRadStep : ∀ (r m : Fin M₀),
      ({u_base r, v_out r} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring m) →
      m = r ∨ m = prevIdx r := by
    intro r m hSub_m
    have hΔr_mem : Δ_ring r ∈ T₀ := (hRing_k r).2.2.1
    have hΔp_mem : Δ_ring (prevIdx r) ∈ T₀ := (hRing_k (prevIdx r)).2.2.1
    have hΔm_mem : Δ_ring m ∈ T₀ := (hRing_k m).2.2.1
    have huv_r : ({u_base r, v_out r} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring r) :=
      (hRing_k r).2.2.2.2.1
    have huv_p : ({u_base r, v_out r} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring (prevIdx r)) :=
      (hRing_k r).2.2.2.1
    obtain ⟨Δ₁, _, Δ₂, _, _, _, _, hOnlyTwo⟩ :=
      hT0_radEdge (u_base r) (hu_mem_sub r) (v_out r) (hv_not_C2 r)
        ⟨Δ_ring r, hΔr_mem, huv_r⟩
    have hr12 : Δ_ring r = Δ₁ ∨ Δ_ring r = Δ₂ := hOnlyTwo (Δ_ring r) hΔr_mem huv_r
    have hp12 : Δ_ring (prevIdx r) = Δ₁ ∨ Δ_ring (prevIdx r) = Δ₂ :=
      hOnlyTwo (Δ_ring (prevIdx r)) hΔp_mem huv_p
    have hm12 : Δ_ring m = Δ₁ ∨ Δ_ring m = Δ₂ := hOnlyTwo (Δ_ring m) hΔm_mem hSub_m
    have hrp_ne : Δ_ring r ≠ Δ_ring (prevIdx r) :=
      fun hEq => hPrev_ne r (hInj_Δring hEq).symm
    have hm_eq : Δ_ring m = Δ_ring r ∨ Δ_ring m = Δ_ring (prevIdx r) := by
      rcases hr12 with hr1 | hr2 <;> rcases hp12 with hp1 | hp2 <;>
        rcases hm12 with hm1 | hm2
      · exact False.elim (hrp_ne (hr1.trans hp1.symm))
      · exact False.elim (hrp_ne (hr1.trans hp1.symm))
      · exact Or.inl (hm1.trans hr1.symm)
      · exact Or.inr (hm2.trans hp2.symm)
      · exact Or.inr (hm1.trans hp1.symm)
      · exact Or.inl (hm2.trans hr2.symm)
      · exact False.elim (hrp_ne (hr2.trans hp2.symm))
      · exact False.elim (hrp_ne (hr2.trans hp2.symm))
    rcases hm_eq with hmr | hmp
    · exact Or.inl (hInj_Δring hmr)
    · exact Or.inr (hInj_Δring hmp)

  have hRadPt : ∀ (r : Fin M₀) (x : ℝ × ℝ),
      x ∈ convexHull ℝ ({u_base r, v_out r} : Set (ℝ × ℝ)) →
      h x = c →
      x = q_vert r := by
    intro r x hx_hull hx_ht
    rw [convexHull_pair, segment_eq_image ℝ] at hx_hull
    rcases hx_hull with ⟨t, ht, rfl⟩
    obtain ⟨_, _, hΔr_mem, _, huv_r, _⟩ := hRing_k r
    have hu_h : u_base r ∈ triHull2D (Δ_ring r) :=
      subset_convexHull ℝ (tri2Verts (Δ_ring r)) (huv_r (Or.inl rfl))
    have hv_h : v_out r ∈ triHull2D (Δ_ring r) :=
      subset_convexHull ℝ (tri2Verts (Δ_ring r)) (huv_r (Or.inr rfl))
    have hAff := (hTriAff (Δ_ring r) hΔr_mem (u_base r) hu_h (v_out r) hv_h t ht).2.1
    rw [hAff, hu_zero r, mul_zero, zero_add] at hx_ht
    have ht_eq : t = c / h (v_out r) :=
      eq_div_of_mul_eq (ne_of_gt (hv_pos r)) hx_ht
    dsimp only [q_vert]
    rw [ht_eq]

  have hGetSub_eq : ∀ (a b : ℕ) (ha : a < C₂_sub.length) (hb : b < C₂_sub.length),
      a = b → C₂_sub[a]'ha = C₂_sub[b]'hb := by
    rintro _ _ _ _ rfl
    rfl

  have hChordInter : ∀ (k m : Fin M₀), k ≠ m →
      ∀ x : ℝ × ℝ,
        x ∈ segment ℝ (q_vert k) (q_vert (nextIdx k)) →
        x ∈ segment ℝ (q_vert m) (q_vert (nextIdx m)) →
        (m = prevIdx k ∧ x = q_vert k) ∨
        (m = nextIdx k ∧ x = q_vert (nextIdx k)) := by
    intro k m hkm x hx_k hx_m
    let kp1 := nextIdx k
    let km1 := prevIdx k
    let S_km : Set (ℝ × ℝ) := tri2Verts (Δ_ring k) ∩ tri2Verts (Δ_ring m)
    obtain ⟨hx_hull_k, hx_c⟩ := hSeg_in_ring k x hx_k
    obtain ⟨hx_hull_m, _⟩ := hSeg_in_ring m x hx_m
    have hΔk_mem : Δ_ring k ∈ T₀ := (hRing_k k).2.2.1
    have hΔm_mem : Δ_ring m ∈ T₀ := (hRing_k m).2.2.1
    have hx_S : x ∈ convexHull ℝ S_km := by
      rw [← hT0_inter (Δ_ring k) hΔk_mem (Δ_ring m) hΔm_mem]
      exact ⟨hx_hull_k, hx_hull_m⟩
    have hEx_offC2 : ∃ v_star ∈ S_km, v_star ∉ polyEdgeSet2D C₂ := by
      by_contra hNotEx
      let H_le0 : Set (ℝ × ℝ) := {q ∈ triHull2D (Δ_ring k) | h q ≤ 0}
      have hSub0 : S_km ⊆ H_le0 := by
        intro p hp
        refine ⟨subset_convexHull ℝ (tri2Verts (Δ_ring k)) hp.1, ?_⟩
        have hp_C2 : p ∈ polyEdgeSet2D C₂ := by
          by_contra hp_not
          exact hNotEx ⟨p, hp, hp_not⟩
        dsimp only [h]
        rw [hZero_C2 p hp_C2, mul_zero]
      have hConv0 : Convex ℝ H_le0 := by
        intro p hp q hq a b ha hb hab
        have ha_eq : a = 1 - b := by linarith
        have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
        rw [ha_eq]
        obtain ⟨hcomb, hht, _⟩ := hTriAff (Δ_ring k) hΔk_mem p hp.1 q hq.1 b hb_Icc
        refine ⟨hcomb, ?_⟩
        rw [hht]
        nlinarith [hp.2, hq.2]
      have hx_le0 : h x ≤ 0 := (convexHull_min hSub0 hConv0 hx_S).2
      linarith
    have hEx_onC2 : ∃ u_star ∈ S_km, u_star ∈ polyEdgeSet2D C₂ := by
      by_contra hNotEx
      let H_ge : Set (ℝ × ℝ) := {q ∈ triHull2D (Δ_ring k) | h_touch ≤ h q}
      have hSubGe : S_km ⊆ H_ge := by
        intro p hp
        exact ⟨subset_convexHull ℝ (tri2Verts (Δ_ring k)) hp.1,
          hh_touch_spec (Δ_ring k) hΔk_mem p hp.1 (fun hp_C2 => hNotEx ⟨p, hp, hp_C2⟩)⟩
      have hConvGe : Convex ℝ H_ge := by
        intro p hp q hq a b ha hb hab
        have ha_eq : a = 1 - b := by linarith
        have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
        rw [ha_eq]
        obtain ⟨hcomb, hht, _⟩ := hTriAff (Δ_ring k) hΔk_mem p hp.1 q hq.1 b hb_Icc
        refine ⟨hcomb, ?_⟩
        rw [hht]
        nlinarith [hp.2, hq.2]
      have hx_ge : h_touch ≤ h x := (convexHull_min hSubGe hConvGe hx_S).2
      linarith
    obtain ⟨v_star, hv_star_S, hv_star_notC2⟩ := hEx_offC2
    obtain ⟨u_star, hu_star_S, hu_star_C2⟩ := hEx_onC2
    rcases (hRing_k k).2.2.2.2.2 with ⟨hu_eq, _, hVerts, _⟩ | ⟨hv_eq, _, hIdx_step, hVerts, _⟩
    · have hu_in_S : u_base k ∈ S_km := by
        have hu_mem : u_star ∈ ({u_base k, v_out k, v_out kp1} : Set (ℝ × ℝ)) :=
          hVerts ▸ hu_star_S.1
        rcases hu_mem with rfl | rfl | rfl
        · exact hu_star_S
        · exact False.elim (hv_not_C2 k hu_star_C2)
        · exact False.elim (hv_not_C2 kp1 hu_star_C2)
      have hv_or : v_out k ∈ S_km ∨ v_out kp1 ∈ S_km := by
        have hv_mem : v_star ∈ ({u_base k, v_out k, v_out kp1} : Set (ℝ × ℝ)) :=
          hVerts ▸ hv_star_S.1
        rcases hv_mem with rfl | rfl | rfl
        · exact False.elim (hv_star_notC2 (hu_mem_C2 k))
        · exact Or.inl hv_star_S
        · exact Or.inr hv_star_S
      have hNotBoth : ¬ (v_out k ∈ S_km ∧ v_out kp1 ∈ S_km) := by
        rintro ⟨hv0, hv1⟩
        have hSub0 : ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring m) := by
          rintro p (rfl | rfl)
          · exact hu_in_S.2
          · exact hv0.2
        have hm1 : m = km1 := by
          rcases hRadStep k m hSub0 with rfl | hm_eq
          · exact False.elim (hkm rfl)
          · exact hm_eq
        have hSub1 : ({u_base kp1, v_out kp1} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring m) := by
          rintro p (rfl | rfl)
          · rw [← hu_eq]; exact hu_in_S.2
          · exact hv1.2
        have hm2 : m = kp1 := by
          rcases hRadStep kp1 m hSub1 with hm_eq | hm_prev
          · exact hm_eq
          · rw [hPrev_next k] at hm_prev
            exact False.elim (hkm hm_prev.symm)
        exact hNext_ne_prev k (hm2.symm.trans hm1)
      rcases hv_or with hv0 | hv1
      · have hv1_not : v_out kp1 ∉ S_km := fun h => hNotBoth ⟨hv0, h⟩
        have hSub0 : ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring m) := by
          rintro p (rfl | rfl)
          · exact hu_in_S.2
          · exact hv0.2
        have hm_eq : m = km1 := by
          rcases hRadStep k m hSub0 with rfl | hm'
          · exact False.elim (hkm rfl)
          · exact hm'
        have hS_sub : S_km ⊆ ({u_base k, v_out k} : Set (ℝ × ℝ)) := by
          intro p hp
          have hp_mem : p ∈ ({u_base k, v_out k, v_out kp1} : Set (ℝ × ℝ)) := hVerts ▸ hp.1
          rcases hp_mem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (hv1_not hp)
        exact Or.inl ⟨hm_eq, hRadPt k x (convexHull_mono hS_sub hx_S) hx_c⟩
      · have hv0_not : v_out k ∉ S_km := fun h => hNotBoth ⟨h, hv1⟩
        have hSub1 : ({u_base kp1, v_out kp1} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring m) := by
          rintro p (rfl | rfl)
          · rw [← hu_eq]; exact hu_in_S.2
          · exact hv1.2
        have hm_eq : m = kp1 := by
          rcases hRadStep kp1 m hSub1 with hm' | hm_prev
          · exact hm'
          · rw [hPrev_next k] at hm_prev
            exact False.elim (hkm hm_prev.symm)
        have hS_sub : S_km ⊆ ({u_base kp1, v_out kp1} : Set (ℝ × ℝ)) := by
          intro p hp
          have hp_mem : p ∈ ({u_base k, v_out k, v_out kp1} : Set (ℝ × ℝ)) := hVerts ▸ hp.1
          rcases hp_mem with rfl | rfl | rfl
          · exact Or.inl hu_eq
          · exact False.elim (hv0_not hp)
          · exact Or.inr rfl
        exact Or.inr ⟨hm_eq, hRadPt kp1 x (convexHull_mono hS_sub hx_S) hx_c⟩
    · have hv_in_S : v_out k ∈ S_km := by
        have hv_mem : v_star ∈ ({u_base k, u_base kp1, v_out k} : Set (ℝ × ℝ)) :=
          hVerts ▸ hv_star_S.1
        rcases hv_mem with rfl | rfl | rfl
        · exact False.elim (hv_star_notC2 (hu_mem_C2 k))
        · exact False.elim (hv_star_notC2 (hu_mem_C2 kp1))
        · exact hv_star_S
      have hu_or : u_base k ∈ S_km ∨ u_base kp1 ∈ S_km := by
        have hu_mem : u_star ∈ ({u_base k, u_base kp1, v_out k} : Set (ℝ × ℝ)) :=
          hVerts ▸ hu_star_S.1
        rcases hu_mem with rfl | rfl | rfl
        · exact Or.inl hu_star_S
        · exact Or.inr hu_star_S
        · exact False.elim (hv_not_C2 k hu_star_C2)
      have hNotBoth : ¬ (u_base k ∈ S_km ∧ u_base kp1 ∈ S_km) := by
        rintro ⟨hu0, hu1⟩
        let j := idx_base k
        have hu0_eq : u_base k = C₂_sub[j.val]'j.isLt := (hRing_k k).1
        have hu1_eq : u_base kp1 =
            C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
          (hRing_k kp1).1.trans (hGetSub_eq _ _ _ _ hIdx_step)
        obtain ⟨Δ_u, _, hUniq⟩ := hT0_baseEdge j
        have hk_eq : Δ_ring k = Δ_u := by
          refine hUniq (Δ_ring k) ⟨hΔk_mem, ?_⟩
          rintro p (rfl | rfl)
          · exact hu0_eq ▸ hu0.1
          · exact hu1_eq ▸ hu1.1
        have hm_eq : Δ_ring m = Δ_u := by
          refine hUniq (Δ_ring m) ⟨hΔm_mem, ?_⟩
          rintro p (rfl | rfl)
          · exact hu0_eq ▸ hu0.2
          · exact hu1_eq ▸ hu1.2
        exact hkm (hInj_Δring (hk_eq.trans hm_eq.symm))
      rcases hu_or with hu0 | hu1
      · have hu1_not : u_base kp1 ∉ S_km := fun h => hNotBoth ⟨hu0, h⟩
        have hSub0 : ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring m) := by
          rintro p (rfl | rfl)
          · exact hu0.2
          · exact hv_in_S.2
        have hm_eq : m = km1 := by
          rcases hRadStep k m hSub0 with rfl | hm'
          · exact False.elim (hkm rfl)
          · exact hm'
        have hS_sub : S_km ⊆ ({u_base k, v_out k} : Set (ℝ × ℝ)) := by
          intro p hp
          have hp_mem : p ∈ ({u_base k, u_base kp1, v_out k} : Set (ℝ × ℝ)) := hVerts ▸ hp.1
          rcases hp_mem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hu1_not hp)
          · exact Or.inr rfl
        exact Or.inl ⟨hm_eq, hRadPt k x (convexHull_mono hS_sub hx_S) hx_c⟩
      · have hu0_not : u_base k ∉ S_km := fun h => hNotBoth ⟨h, hu1⟩
        have hSub1 : ({u_base kp1, v_out kp1} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring m) := by
          rintro p (rfl | rfl)
          · exact hu1.2
          · rw [← hv_eq]; exact hv_in_S.2
        have hm_eq : m = kp1 := by
          rcases hRadStep kp1 m hSub1 with hm' | hm_prev
          · exact hm'
          · rw [hPrev_next k] at hm_prev
            exact False.elim (hkm hm_prev.symm)
        have hS_sub : S_km ⊆ ({u_base kp1, v_out kp1} : Set (ℝ × ℝ)) := by
          intro p hp
          have hp_mem : p ∈ ({u_base k, u_base kp1, v_out k} : Set (ℝ × ℝ)) := hVerts ▸ hp.1
          rcases hp_mem with rfl | rfl | rfl
          · exact False.elim (hu0_not hp)
          · exact Or.inl rfl
          · exact Or.inr hv_eq
        exact Or.inr ⟨hm_eq, hRadPt kp1 x (convexHull_mono hS_sub hx_S) hx_c⟩

  have hSimp_Kc : IsSimplePoly2D K_c := by
    refine ⟨hLen.symm ▸ hM0_ge3, ?_, ?_, ?_⟩
    · intro i
      let k : Fin M₀ := ⟨i.val, hLen ▸ i.isLt⟩
      have hg0 : K_c[i.val]'i.isLt = q_vert k := hGetKc i.val i.isLt
      have hg1 : K_c[(i.val + 1) % K_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          q_vert (nextIdx k) := by
        rw [hGetKc]
        congr 1
        apply Fin.ext
        simp only [k, nextIdx, hLen]
      rw [hg0, hg1]
      exact hVert_ne k
    · intro i x hx
      let k : Fin M₀ := ⟨i.val, hLen ▸ i.isLt⟩
      have hg0 : K_c[i.val]'i.isLt = q_vert k := hGetKc i.val i.isLt
      have hg1 : K_c[(i.val + 1) % K_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          q_vert (nextIdx k) := by
        rw [hGetKc]
        congr 1
        apply Fin.ext
        simp only [k, nextIdx, hLen]
      have hg2 : K_c[(i.val + 2) % K_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          q_vert (nextIdx (nextIdx k)) := by
        rw [hGetKc]
        congr 1
        apply Fin.ext
        simp only [k, hLen, hNext2_val]
      rcases hx with ⟨hx1, hx2⟩
      rw [hg0, hg1] at hx1
      rw [hg1, hg2] at hx2
      rcases hChordInter k (nextIdx k) (hNext_ne k).symm x hx1 hx2 with ⟨hbad, _⟩ | ⟨_, hxeq⟩
      · exact False.elim (hNext_ne_prev k hbad)
      · rw [Set.mem_singleton_iff, hg1]
        exact hxeq
    · intro i j hij hij1 hji1
      let k : Fin M₀ := ⟨i.val, hLen ▸ i.isLt⟩
      let m : Fin M₀ := ⟨j.val, hLen ▸ j.isLt⟩
      have hkm : k ≠ m := fun hEq => hij (congrArg (fun z : Fin M₀ => z.val) hEq)
      have hm_ne_next : m ≠ nextIdx k := by
        intro hEq
        have hv : j.val = (i.val + 1) % K_c.length := by
          have := congrArg Fin.val hEq
          simpa only [k, m, nextIdx, hLen] using this
        exact hij1 hv.symm
      have hm_ne_prev : m ≠ prevIdx k := by
        intro hEq
        have hnm : nextIdx m = k := by
          rw [hEq]
          exact hNext_prev k
        have hv : (j.val + 1) % K_c.length = i.val := by
          have := congrArg Fin.val hnm
          simpa only [k, m, nextIdx, hLen] using this
        exact hji1 hv
      have hgi0 : K_c[i.val]'i.isLt = q_vert k := hGetKc i.val i.isLt
      have hgi1 : K_c[(i.val + 1) % K_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          q_vert (nextIdx k) := by
        rw [hGetKc]
        congr 1
        apply Fin.ext
        simp only [k, nextIdx, hLen]
      have hgj0 : K_c[j.val]'j.isLt = q_vert m := hGetKc j.val j.isLt
      have hgj1 : K_c[(j.val + 1) % K_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          q_vert (nextIdx m) := by
        rw [hGetKc]
        congr 1
        apply Fin.ext
        simp only [m, nextIdx, hLen]
      rw [hgi0, hgi1, hgj0, hgj1, Set.disjoint_left]
      intro x hxk hxm
      rcases hChordInter k m hkm x hxk hxm with ⟨hm_prev, _⟩ | ⟨hm_next, _⟩
      · exact hm_ne_prev hm_prev
      · exact hm_ne_next hm_next

  have hInj_ψ : Set.InjOn ψ (polyEdgeSet2D K_c) := by
    intro q₁ hq₁ q₂ hq₂ hψ_eq
    obtain ⟨hq₁_B, hq₁_c⟩ := hEdge_Kc_sub hq₁
    obtain ⟨hq₂_B, hq₂_c⟩ := hEdge_Kc_sub hq₂
    have hz₁ : (Φ₂₁ (mkCubePt q₁ 0)) 2 = σ_side * c := by
      calc (Φ₂₁ (mkCubePt q₁ 0)) 2
          = (σ_side * σ_side) * (Φ₂₁ (mkCubePt q₁ 0)) 2 := by rw [hσ_sq, one_mul]
        _ = σ_side * (σ_side * (Φ₂₁ (mkCubePt q₁ 0)) 2) := by ring
        _ = σ_side * c := by rw [hq₁_c]
    have hz₂ : (Φ₂₁ (mkCubePt q₂ 0)) 2 = σ_side * c := by
      calc (Φ₂₁ (mkCubePt q₂ 0)) 2
          = (σ_side * σ_side) * (Φ₂₁ (mkCubePt q₂ 0)) 2 := by rw [hσ_sq, one_mul]
        _ = σ_side * (σ_side * (Φ₂₁ (mkCubePt q₂ 0)) 2) := by ring
        _ = σ_side * c := by rw [hq₂_c]
    have hΦ_eq : Φ₂₁ (mkCubePt q₁ 0) = Φ₂₁ (mkCubePt q₂ 0) := by
      rw [← hMk_self (Φ₂₁ (mkCubePt q₁ 0)), ← hMk_self (Φ₂₁ (mkCubePt q₂ 0))]
      change mkCubePt (ψ q₁) ((Φ₂₁ (mkCubePt q₁ 0)) 2) =
        mkCubePt (ψ q₂) ((Φ₂₁ (mkCubePt q₂ 0)) 2)
      rw [hψ_eq, hz₁, hz₂]
    exact hMk_inj (hInj_Wcol2_0 ⟨q₁, hq₁_B, rfl⟩ ⟨q₂, hq₂_B, rfl⟩ hΦ_eq)

  have hAff_ψ_Kc : ∀ j : Fin K_c.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ψ ((1 - α) • (K_c[j.val]'j.isLt) +
          α • (K_c[(j.val + 1) % K_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) =
        (1 - α) • ψ (K_c[j.val]'j.isLt) +
          α • ψ (K_c[(j.val + 1) % K_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
    intro j α hα
    let k : Fin M₀ := ⟨j.val, hLen ▸ j.isLt⟩
    have hg0 : K_c[j.val]'j.isLt = q_vert k := hGetKc j.val j.isLt
    have hg1 : K_c[(j.val + 1) % K_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
        q_vert (nextIdx k) := by
      rw [hGetKc]
      congr 1
      apply Fin.ext
      simp only [k, nextIdx, hLen]
    rw [hg0, hg1]
    exact (hChordEval k α hα).2.2

  have hMap_eq : K_c.map ψ = Γ_c := by
    rw [hKc_def, hΓc_def, List.map_ofFn]

  have hSimp_Γc : IsSimplePoly2D Γ_c := by
    rw [← hMap_eq]
    exact (hPolyMap K_c ψ hSimp_Kc hInj_ψ hAff_ψ_Kc).1

  exact ⟨hSimp_Kc, hSimp_Γc, hEdge_Kc_sub, hVerts_Kc⟩


theorem contig_block_ring_wray_subtriangle_telescoping : ∀ (Q : List (ℝ × ℝ)) (M₀ : ℕ)
      (idx_base : Fin M₀ → Fin Q.length)
      (first_ring last_ring : Fin Q.length → Fin M₀)
      (q_vert : Fin M₀ → ℝ × ℝ),
      (∀ a b x : ℝ × ℝ, edgeCrossInt b a x = -edgeCrossInt a b x) →
      3 ≤ Q.length →
      3 ≤ M₀ →
      Monotone (fun k : Fin M₀ => (idx_base k).val) →
      (∀ j : Fin Q.length,
        (first_ring j).val ≤ (last_ring j).val ∧
        (∀ k : Fin M₀, idx_base k = j ↔
          (first_ring j).val ≤ k.val ∧ k.val ≤ (last_ring j).val)) →
      (∀ h0 : 0 < Q.length, (first_ring ⟨0, h0⟩).val = 0) →
      (∀ (j : Fin Q.length) (hj1 : j.val + 1 < Q.length),
        (last_ring j).val + 1 = (first_ring ⟨j.val + 1, hj1⟩).val) →
      (∀ hL : 0 < Q.length,
        (last_ring ⟨Q.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).val + 1 = M₀) →
      (∀ u q x : ℝ × ℝ, wRay [u, q, u] x = 0) ∧
      (∀ x : ℝ × ℝ,
        wRay (List.ofFn q_vert) x =
          wRay Q x +
            ∑ k : Fin M₀,
              (let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
               let u₀ := Q[(idx_base k).val]'(idx_base k).isLt
               let u₁ := Q[(idx_base kp1).val]'(idx_base kp1).isLt
               wRay [u₀, q_vert k, q_vert kp1] x + wRay [u₀, q_vert kp1, u₁] x)) :=
by
  intro Q M₀ idx_base first_ring last_ring q_vert hAnti hQ3 hM3 _hMono hBlock hFirst0 hStep hLast
  have hQ_pos : 0 < Q.length := by omega
  have hM_pos : 0 < M₀ := by omega
  have hSelf : ∀ a x : ℝ × ℝ, edgeCrossInt a a x = 0 := by
    intro a x
    have h := hAnti a a x
    omega
  have hwRay3 : ∀ a b d x : ℝ × ℝ,
      wRay [a, b, d] x = edgeCrossInt a b x + edgeCrossInt b d x + edgeCrossInt d a x := by
    intro a b d x
    unfold wRay
    rw [← Fin.sum_univ_def]
    change ∑ i : Fin 3, edgeCrossInt ([a, b, d][i.val]'i.isLt)
      ([a, b, d][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) x = _
    rw [Fin.sum_univ_three]
    rfl
  have hwRay_deg : ∀ u q x : ℝ × ℝ, wRay [u, q, u] x = 0 := by
    intro u q x
    rw [hwRay3 u q u x]
    have h := hAnti u q x
    have hs := hSelf u x
    omega
  let σ : Fin M₀ ≃ Fin M₀ := {
    toFun := fun k => ⟨(k.val + 1) % M₀, Nat.mod_lt _ hM_pos⟩
    invFun := fun k => ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ hM_pos⟩
    left_inv := fun k => by
      apply Fin.ext
      dsimp only
      by_cases hk : k.val + 1 < M₀
      · rw [Nat.mod_eq_of_lt hk, show k.val + 1 + M₀ - 1 = k.val + M₀ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      · have hk1 : k.val + 1 = M₀ := by omega
        rw [hk1, Nat.mod_self, show 0 + M₀ - 1 = M₀ - 1 by omega,
          Nat.mod_eq_of_lt (by omega : M₀ - 1 < M₀)]
        omega
    right_inv := fun k => by
      apply Fin.ext
      dsimp only
      by_cases hk0 : k.val = 0
      · rw [hk0, show 0 + M₀ - 1 = M₀ - 1 by omega,
          Nat.mod_eq_of_lt (by omega : M₀ - 1 < M₀),
          show M₀ - 1 + 1 = M₀ by omega, Nat.mod_self]
      · rw [show k.val + M₀ - 1 = (k.val - 1) + M₀ by omega,
          Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k.val - 1 < M₀),
          show k.val - 1 + 1 = k.val by omega,
          Nat.mod_eq_of_lt k.isLt]
  }
  let qAt : Fin Q.length → ℝ × ℝ := fun j => Q[j.val]'j.isLt
  let u : Fin M₀ → ℝ × ℝ := fun k => qAt (idx_base k)
  have hStepId : ∀ (x : ℝ × ℝ) (k : Fin M₀),
      wRay [u k, q_vert k, q_vert (σ k)] x + wRay [u k, q_vert (σ k), u (σ k)] x =
        (edgeCrossInt (q_vert k) (q_vert (σ k)) x +
          (edgeCrossInt (u k) (q_vert k) x - edgeCrossInt (u (σ k)) (q_vert (σ k)) x)) -
        edgeCrossInt (u k) (u (σ k)) x := by
    intro x k
    rw [hwRay3 (u k) (q_vert k) (q_vert (σ k)) x,
      hwRay3 (u k) (q_vert (σ k)) (u (σ k)) x]
    have h1 := hAnti (u k) (q_vert (σ k)) x
    have h2 := hAnti (u (σ k)) (q_vert (σ k)) x
    have h3 := hAnti (u k) (u (σ k)) x
    omega
  have hwRay_ofFn : ∀ x : ℝ × ℝ,
      wRay (List.ofFn q_vert) x =
        ∑ k : Fin M₀, edgeCrossInt (q_vert k) (q_vert (σ k)) x := by
    intro x
    unfold wRay
    rw [← Fin.sum_univ_def]
    let e : Fin (List.ofFn q_vert).length ≃ Fin M₀ := finCongr List.length_ofFn
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hg0 : (List.ofFn q_vert)[i.val]'i.isLt = q_vert (e i) := by
      rw [List.getElem_ofFn]
      rfl
    have hg1 : (List.ofFn q_vert)[(i.val + 1) % (List.ofFn q_vert).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt i.isLt)) = q_vert (σ (e i)) := by
      rw [List.getElem_ofFn]
      exact congrArg q_vert (Fin.ext (congrArg (fun n => ((e i).val + 1) % n) List.length_ofFn))
    rw [hg0, hg1]
  have hRad_zero : ∀ x : ℝ × ℝ,
      ∑ k : Fin M₀,
        (edgeCrossInt (u k) (q_vert k) x - edgeCrossInt (u (σ k)) (q_vert (σ k)) x) = 0 := by
    intro x
    let f : Fin M₀ → ℤ := fun k => edgeCrossInt (u k) (q_vert k) x
    change ∑ k : Fin M₀, (f k - f (σ k)) = 0
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ f, sub_self]
  have hOwn_first : ∀ j : Fin Q.length, idx_base (first_ring j) = j :=
    fun j => ((hBlock j).2 (first_ring j)).mpr ⟨le_rfl, (hBlock j).1⟩
  have hOwn_last : ∀ j : Fin Q.length, idx_base (last_ring j) = j :=
    fun j => ((hBlock j).2 (last_ring j)).mpr ⟨(hBlock j).1, le_rfl⟩
  have hInj_last : Set.InjOn last_ring ↑(Finset.univ : Finset (Fin Q.length)) := by
    intro j₁ _ j₂ _ heq
    rw [← hOwn_last j₁, heq, hOwn_last j₂]
  have hIntra : ∀ k : Fin M₀, k ≠ last_ring (idx_base k) → idx_base (σ k) = idx_base k := by
    intro k hne
    let j := idx_base k
    have hk_bounds : (first_ring j).val ≤ k.val ∧ k.val ≤ (last_ring j).val :=
      ((hBlock j).2 k).mp rfl
    have hk_val_ne : k.val ≠ (last_ring j).val := fun heq => hne (Fin.ext heq)
    have hk_lt_last : k.val < (last_ring j).val := by omega
    have hk1_lt : k.val + 1 < M₀ := Nat.lt_of_le_of_lt hk_lt_last (last_ring j).isLt
    have hσ_val : (σ k).val = k.val + 1 := Nat.mod_eq_of_lt hk1_lt
    exact ((hBlock j).2 (σ k)).mpr ⟨by omega, by omega⟩
  have hInter : ∀ j : Fin Q.length,
      idx_base (σ (last_ring j)) = ⟨(j.val + 1) % Q.length, Nat.mod_lt _ hQ_pos⟩ := by
    intro j
    let jp1 : Fin Q.length := ⟨(j.val + 1) % Q.length, Nat.mod_lt _ hQ_pos⟩
    have hσ_eq : σ (last_ring j) = first_ring jp1 := by
      apply Fin.ext
      change ((last_ring j).val + 1) % M₀ = (first_ring jp1).val
      by_cases hj1 : j.val + 1 < Q.length
      · have hjp1_eq : jp1 = ⟨j.val + 1, hj1⟩ := Fin.ext (Nat.mod_eq_of_lt hj1)
        rw [hStep j hj1, ← hjp1_eq]
        exact Nat.mod_eq_of_lt (first_ring jp1).isLt
      · have hj_eq : j = ⟨Q.length - 1, Nat.sub_lt hQ_pos Nat.zero_lt_one⟩ :=
          Fin.ext (by change j.val = Q.length - 1; omega)
        have hjp1_eq : jp1 = ⟨0, hQ_pos⟩ := by
          apply Fin.ext
          change (j.val + 1) % Q.length = 0
          rw [show j.val + 1 = Q.length by omega, Nat.mod_self]
        rw [hj_eq, hLast hQ_pos, Nat.mod_self, hjp1_eq, hFirst0 hQ_pos]
    rw [hσ_eq, hOwn_first jp1]
  have hInner_eq : ∀ x : ℝ × ℝ,
      ∑ k : Fin M₀, edgeCrossInt (u k) (u (σ k)) x = wRay Q x := by
    intro x
    have hZero_off : ∀ k ∈ (Finset.univ : Finset (Fin M₀)),
        k ∉ Finset.univ.image last_ring →
        edgeCrossInt (u k) (u (σ k)) x = 0 := by
      intro k _ hnot
      have hne : k ≠ last_ring (idx_base k) := fun heq =>
        hnot (Finset.mem_image.mpr ⟨idx_base k, Finset.mem_univ _, heq.symm⟩)
      have hu_eq : u (σ k) = u k := congrArg qAt (hIntra k hne)
      rw [hu_eq, hSelf (u k) x]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image last_ring)) hZero_off,
      Finset.sum_image hInj_last]
    unfold wRay
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hu0 : u (last_ring j) = Q[j.val]'j.isLt :=
      congrArg qAt (hOwn_last j)
    have hu1 : u (σ (last_ring j)) =
        Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
      congrArg qAt (hInter j)
    rw [hu0, hu1]
  refine ⟨hwRay_deg, fun x => ?_⟩
  have hSum_eq :
      ∑ k : Fin M₀,
        (let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
         let u₀ := Q[(idx_base k).val]'(idx_base k).isLt
         let u₁ := Q[(idx_base kp1).val]'(idx_base kp1).isLt
         wRay [u₀, q_vert k, q_vert kp1] x + wRay [u₀, q_vert kp1, u₁] x) =
      (wRay (List.ofFn q_vert) x + 0) - wRay Q x := by
    calc
      ∑ k : Fin M₀,
          (let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
           let u₀ := Q[(idx_base k).val]'(idx_base k).isLt
           let u₁ := Q[(idx_base kp1).val]'(idx_base kp1).isLt
           wRay [u₀, q_vert k, q_vert kp1] x + wRay [u₀, q_vert kp1, u₁] x)
        = ∑ k : Fin M₀,
            ((edgeCrossInt (q_vert k) (q_vert (σ k)) x +
              (edgeCrossInt (u k) (q_vert k) x - edgeCrossInt (u (σ k)) (q_vert (σ k)) x)) -
             edgeCrossInt (u k) (u (σ k)) x) :=
          Finset.sum_congr rfl fun k _ => hStepId x k
      _ = (∑ k : Fin M₀, edgeCrossInt (q_vert k) (q_vert (σ k)) x +
            ∑ k : Fin M₀,
              (edgeCrossInt (u k) (q_vert k) x - edgeCrossInt (u (σ k)) (q_vert (σ k)) x)) -
          ∑ k : Fin M₀, edgeCrossInt (u k) (u (σ k)) x := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (wRay (List.ofFn q_vert) x + 0) - wRay Q x := by
          rw [← hwRay_ofFn x, hRad_zero x, hInner_eq x]
  omega


theorem collar_base_level_curves_and_sublevel_disk : ∀ (C₂ C₂_rim : List (ℝ × ℝ)) (σ_side : ℝ) (Φ₂₁ : R3 → R3)
      (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (d_rim h_touch h_rim : ℝ) (M₀ : ℕ)
      (idx_base : Fin M₀ → Fin C₂_sub.length)
      (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
      (u_base v_out : Fin M₀ → ℝ × ℝ)
      (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ (P : List (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × ℝ),
        IsSimplePoly2D P →
        Set.InjOn ψ (polyEdgeSet2D P) →
        (∀ j : Fin P.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          ψ ((1 - α) • (P[j.val]'j.isLt) +
              α • (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) =
            (1 - α) • ψ (P[j.val]'j.isLt) +
              α • ψ (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) →
        IsSimplePoly2D (P.map ψ) ∧ polyEdgeSet2D (P.map ψ) = ψ '' polyEdgeSet2D P) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      jordanInt2D C₂_sub = jordanInt2D C₂ →
      jordanDisk2D C₂_sub = jordanDisk2D C₂ →
      (σ_side = 1 ∨ σ_side = -1) →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2_0 : Set R3 := {mkCubePt q 0 | q ∈ B_col2}
       Set.InjOn Φ₂₁ W_col2_0 →
       (∀ q ∈ polyEdgeSet2D C₂, (Φ₂₁ (mkCubePt q 0)) 2 = 0) →
       (∀ q ∈ B_col2 \ polyEdgeSet2D C₂, 0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2) →
       CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ →
       0 < d_rim →
       0 < h_touch →
       0 < h_rim →
       (∀ q ∈ B_col2,
         (∃ r ∈ (jordanInt2D C₂_rim)ᶜ, ‖mkCubePt q 0 - mkCubePt r 0‖ ≤ d_rim) →
         h_rim ≤ σ_side * (Φ₂₁ (mkCubePt q 0)) 2) →
       (∀ Δ ∈ T₀, ∀ p ∈ tri2Verts Δ, p ∉ polyEdgeSet2D C₂ →
         h_touch ≤ σ_side * (Φ₂₁ (mkCubePt p 0)) 2) →
       ctr_TouchingTriDichotomy C₂ C₂_rim C₂_sub T₀ →
       ctr_OrientedRingData C₂ C₂_rim C₂_sub T₀
         M₀ idx_base first_ring last_ring u_base v_out Δ_ring →
       ∀ c ∈ Set.Ioo (0 : ℝ) (min (h_touch / 4) (h_rim / 4)),
         let K_c : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
           let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
           (1 - c / hv) • u_base k + (c / hv) • v_out k)
         let Γ_c : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
           let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
           let qk := (1 - c / hv) • u_base k + (c / hv) • v_out k
           ((Φ₂₁ (mkCubePt qk 0)) 0, (Φ₂₁ (mkCubePt qk 0)) 1))
         IsSimplePoly2D K_c ∧
         IsSimplePoly2D Γ_c ∧
         (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D K_c → wRay K_c x = 0 ∨ wRay K_c x = 1) ∧
         polyEdgeSet2D K_c = {q ∈ B_col2 | σ_side * (Φ₂₁ (mkCubePt q 0)) 2 = c} ∧
         jordanDisk2D K_c =
           jordanDisk2D C₂ ∪ {q ∈ B_col2 | σ_side * (Φ₂₁ (mkCubePt q 0)) 2 ≤ c} ∧
         jordanDisk2D K_c ⊆ jordanInt2D C₂_rim ∧
         (∀ k : Fin M₀,
           K_c.getD k.val (0, 0) ∈ B_col2 ∧
           Φ₂₁ (mkCubePt (K_c.getD k.val (0, 0)) 0) =
             mkCubePt (Γ_c.getD k.val (0, 0)) (σ_side * c))) :=
by
  classical
  intro C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀ d_rim h_touch h_rim M₀
    idx_base first_ring last_ring u_base v_out Δ_ring
    hPolyMap hC2_sub_rim hIntEq hDiskEq hσ_side B_col2 W_col2_0
    hInj_Wcol2_0 hZero_C2 _hSign_Φ21 hBaseTri
    hd_rim_pos hh_touch_pos hh_rim_pos hh_rim_spec hh_touch_spec
    hDichot hRing c hc K_c Γ_c
  have hc_pos : 0 < c := hc.1
  have hc_lt_touch4 : c < h_touch / 4 := lt_of_lt_of_le hc.2 (min_le_left _ _)
  have hc_lt_rim4 : c < h_rim / 4 := lt_of_lt_of_le hc.2 (min_le_right _ _)
  have h4c_touch : 4 * c < h_touch := by linarith
  have h4c_rim : 4 * c < h_rim := by linarith

  have hs4 :
      IsSimplePoly2D K_c ∧
      IsSimplePoly2D Γ_c ∧
      polyEdgeSet2D K_c ⊆ {q ∈ B_col2 | σ_side * (Φ₂₁ (mkCubePt q 0)) 2 = c} ∧
      (∀ k : Fin M₀,
        K_c.getD k.val (0, 0) ∈ B_col2 ∧
        Φ₂₁ (mkCubePt (K_c.getD k.val (0, 0)) 0) =
          mkCubePt (Γ_c.getD k.val (0, 0)) (σ_side * c)) :=
    collar_ring_chord_intersections_and_simple_polys
      C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀ h_touch M₀
      idx_base first_ring last_ring u_base v_out Δ_ring c
      hPolyMap hσ_side hInj_Wcol2_0 hZero_C2 hBaseTri
      hh_touch_pos hh_touch_spec hRing hc_pos h4c_touch
  obtain ⟨hSimp_Kc, hSimp_Γc, hEdge_Kc_sub, hVerts_Kc⟩ := hs4

  let h : ℝ × ℝ → ℝ := fun q => σ_side * (Φ₂₁ (mkCubePt q 0)) 2
  let q_vert : Fin M₀ → ℝ × ℝ := fun k =>
    (1 - c / h (v_out k)) • u_base k + (c / h (v_out k)) • v_out k
  have hKc_def : K_c = List.ofFn q_vert := rfl

  obtain ⟨hSimp_sub, hEdge_sub, hwRay_sub, _, _, _, hT0_pw, hT0_union,
    hT0_inter, _, _, _, hT0_aff⟩ := id hBaseTri
  obtain ⟨hDisj_triInt_C2, _, _⟩ := id hDichot
  obtain ⟨hM0_ge3, hMono_ring, hBlock_ring, hFirst0_ring,
    hStep_ring, hLast_ring, hInj_Δring, hRing_k, hRing_iff⟩ := id hRing
  obtain ⟨hCross_anti, _, hwRay_const, _, hwRay_tri, _⟩ := w_ray_engine_and_triangle

  have hMk_comb : ∀ (p q : ℝ × ℝ) (t : ℝ),
      mkCubePt ((1 - t) • p + t • q) 0 =
        (1 - t) • mkCubePt p 0 + t • mkCubePt q 0 := by
    intro p q t
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]

  have h_aff_Δ : ∀ Δ ∈ T₀, ∀ p ∈ triHull2D Δ, ∀ q ∈ triHull2D Δ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      h ((1 - t) • p + t • q) = (1 - t) * h p + t * h q := by
    intro Δ hΔ p hp q hq t ht
    obtain ⟨A, hA⟩ := hT0_aff Δ hΔ
    have hcomb : (1 - t) • p + t • q ∈ triHull2D Δ :=
      (convex_convexHull ℝ (tri2Verts Δ)) hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hΦ : Φ₂₁ (mkCubePt ((1 - t) • p + t • q) 0) =
        (1 - t) • Φ₂₁ (mkCubePt p 0) + t • Φ₂₁ (mkCubePt q 0) := by
      rw [hA _ hcomb, hA _ hp, hA _ hq, hMk_comb]
      calc A ((1 - t) • mkCubePt p 0 + t • mkCubePt q 0)
          = A (AffineMap.lineMap (mkCubePt p 0) (mkCubePt q 0) t) := by
            rw [AffineMap.lineMap_apply_module]
        _ = AffineMap.lineMap (A (mkCubePt p 0)) (A (mkCubePt q 0)) t :=
            AffineMap.apply_lineMap A _ _ t
        _ = (1 - t) • A (mkCubePt p 0) + t • A (mkCubePt q 0) :=
            AffineMap.lineMap_apply_module _ _ t
    dsimp only [h]
    have h2 : (Φ₂₁ (mkCubePt ((1 - t) • p + t • q) 0)) 2 =
        (1 - t) * (Φ₂₁ (mkCubePt p 0)) 2 + t * (Φ₂₁ (mkCubePt q 0)) 2 := by
      rw [hΦ]
      simp
    rw [h2]
    ring

  have h_nonTouch : ∀ Δ ∈ T₀, (¬ ∃ k : Fin M₀, Δ = Δ_ring k) →
      ∀ q ∈ triHull2D Δ, h_touch ≤ h q := by
    intro Δ hΔ hnot
    let S_ge : Set (ℝ × ℝ) := {q ∈ triHull2D Δ | h_touch ≤ h q}
    have hSub : tri2Verts Δ ⊆ S_ge := by
      intro p hp
      refine ⟨subset_convexHull ℝ (tri2Verts Δ) hp, ?_⟩
      have hp_not_C2 : p ∉ polyEdgeSet2D C₂ := fun hpC2 =>
        hnot ((hRing_iff Δ hΔ).mp ⟨p, hp, hpC2⟩)
      exact hh_touch_spec Δ hΔ p hp hp_not_C2
    have hConv : Convex ℝ S_ge := by
      intro p hp q hq a b ha hb hab
      have ha_eq : a = 1 - b := by linarith
      have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
      rw [ha_eq]
      refine ⟨(convex_convexHull ℝ (tri2Verts Δ)) hp.1 hq.1 (by linarith) hb (by ring), ?_⟩
      rw [h_aff_Δ Δ hΔ p hp.1 q hq.1 b hb_Icc]
      nlinarith [hp.2, hq.2]
    intro q hq
    exact (convexHull_min hSub hConv hq).2

  have h_le_c_in_ring : ∀ q ∈ B_col2, h q ≤ c → ∃ k : Fin M₀, q ∈ triHull2D (Δ_ring k) := by
    intro q hqB hqc
    have hq_un : q ∈ ⋃ Δ ∈ T₀, triHull2D Δ := hT0_union.symm ▸ hqB
    rcases Set.mem_iUnion₂.mp hq_un with ⟨Δ, hΔ, hqΔ⟩
    by_contra hnot
    have hnot' : ¬ ∃ k : Fin M₀, Δ = Δ_ring k := fun ⟨k, hk⟩ => hnot ⟨k, hk ▸ hqΔ⟩
    have hge : h_touch ≤ h q := h_nonTouch Δ hΔ hnot' q hqΔ
    linarith

  have hΔring_sub_Bcol2 : ∀ k : Fin M₀, triHull2D (Δ_ring k) ⊆ B_col2 := by
    intro k q hq
    dsimp only [B_col2]
    rw [← hT0_union]
    exact Set.mem_biUnion (hRing_k k).2.2.1 hq

  have hDisj_T0 : ∀ ⦃Δ₁⦄, Δ₁ ∈ T₀ → ∀ ⦃Δ₂⦄, Δ₂ ∈ T₀ → Δ₁ ≠ Δ₂ →
      Disjoint (triInt2D Δ₁) (triInt2D Δ₂) := by
    intro Δ₁ hΔ₁ Δ₂ hΔ₂ hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hΔ₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hΔ₂
    have hij : i ≠ j := fun heq => hne (by subst heq; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hT0_pw i j hi hj hlt
    · exact (List.pairwise_iff_getElem.mp hT0_pw j i hj hi hgt).symm

  have hu_zero : ∀ r : Fin M₀, h (u_base r) = 0 := by
    intro r
    have hu_sub : u_base r ∈ polyEdgeSet2D C₂_sub := by
      rw [(hRing_k r).1]
      exact Set.mem_iUnion.mpr ⟨idx_base r, left_mem_segment ℝ _ _⟩
    have hu_C2 : u_base r ∈ polyEdgeSet2D C₂ := hEdge_sub ▸ hu_sub
    dsimp only [h]
    rw [hZero_C2 _ hu_C2, mul_zero]

  have hv_gt4c : ∀ r : Fin M₀, 4 * c < h (v_out r) := by
    intro r
    obtain ⟨_, hv_out, hΔr_mem, _, huv_sub, _⟩ := hRing_k r
    have hv_vert : v_out r ∈ tri2Verts (Δ_ring r) := huv_sub (Or.inr rfl)
    have hv_ge : h_touch ≤ h (v_out r) :=
      hh_touch_spec (Δ_ring r) hΔr_mem (v_out r) hv_vert hv_out.2
    linarith

  let nextIdx : Fin M₀ → Fin M₀ := fun k =>
    ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let p_star : Fin M₀ → ℝ × ℝ := fun k =>
    (1 / 2 : ℝ) • u_base k + (1 / 4 : ℝ) • q_vert k + (1 / 4 : ℝ) • q_vert (nextIdx k)

  have hStepCut : ∀ k : Fin M₀,
      let kp1 := nextIdx k
      let τ₁ := (u_base k, q_vert k, q_vert kp1)
      let τ₂ := (u_base k, q_vert kp1, u_base kp1)
      0 < det2D (q_vert k - u_base k) (q_vert kp1 - u_base k) ∧
      (u_base k ≠ u_base kp1 → 0 < det2D (q_vert kp1 - u_base k) (u_base kp1 - u_base k)) ∧
      {q ∈ triHull2D (Δ_ring k) | h q = c} = segment ℝ (q_vert k) (q_vert kp1) ∧
      {q ∈ triHull2D (Δ_ring k) | h q ≤ c} = triHull2D τ₁ ∪ triHull2D τ₂ ∧
      p_star k ∈ triHull2D (Δ_ring k) ∧
      h (p_star k) < c ∧
      p_star k ∈ triInt2D τ₁ ∧
      p_star k ∈ triInt2D (Δ_ring k) ∧
      (u_base k ≠ u_base kp1 → p_star k ∉ triHull2D τ₂) ∧
      (∀ m : Fin M₀, m ≠ k → p_star k ∉ triHull2D (Δ_ring m)) := by
    intro k
    let kp1 := nextIdx k
    obtain ⟨_, _, hΔk_mem, _, _, hCases⟩ := hRing_k k
    rcases hCases with ⟨hu_eq, _, hVerts_eq, hDet⟩ | ⟨hv_eq, hu_ne, _, hVerts_eq, hDet⟩
    · let a := u_base k
      let b := v_out k
      let d := v_out kp1
      have hHull_eq : triHull2D (Δ_ring k) = triHull2D (a, b, d) := by
        change convexHull ℝ (tri2Verts (Δ_ring k)) = convexHull ℝ {a, b, d}
        rw [hVerts_eq]
      have hAff_abd : ∀ p ∈ triHull2D (a, b, d), ∀ q ∈ triHull2D (a, b, d),
          ∀ t ∈ Set.Icc (0 : ℝ) 1, h ((1 - t) • p + t • q) = (1 - t) * h p + t * h q := by
        rw [← hHull_eq]
        exact h_aff_Δ (Δ_ring k) hΔk_mem
      have hs3 := (collar_single_tri_level_cut_and_barycentric a b d h c
        hDet hAff_abd hc_pos).1 (hu_zero k) (hv_gt4c k) (hv_gt4c kp1)
      have hq0_eq : (1 - c / h b) • a + (c / h b) • b = q_vert k := rfl
      have hq1_eq : (1 - c / h d) • a + (c / h d) • d = q_vert kp1 := by
        dsimp only [q_vert, a, d]
        rw [hu_eq]
      dsimp only at hs3
      rw [hq0_eq, hq1_eq, ← hHull_eq] at hs3
      obtain ⟨hDet1, hEq_c, hLe_c, hp_hull, hp_lt, hp_int1, hp_intΔ, hp_excl⟩ := hs3
      have hτ2_sub : triHull2D (u_base k, q_vert kp1, u_base kp1) ⊆
          triHull2D (u_base k, q_vert k, q_vert kp1) := by
        rw [← hu_eq]
        exact convexHull_mono (by rintro x (rfl | rfl | rfl) <;> simp)
      have hp_in_Δk : p_star k ∈ triInt2D (Δ_ring k) :=
        hp_intΔ (Δ_ring k) (by rw [hVerts_eq])
      refine ⟨hDet1, fun hne => False.elim (hne hu_eq), hEq_c,
        hLe_c.trans (Set.union_eq_self_of_subset_right hτ2_sub).symm,
        hp_hull, hp_lt, hp_int1, hp_in_Δk, fun hne => False.elim (hne hu_eq), ?_⟩
      intro m hmk hp_m
      have hΔm_mem : Δ_ring m ∈ T₀ := (hRing_k m).2.2.1
      have hΔ_ne : Δ_ring k ≠ Δ_ring m := fun heq => hmk (hInj_Δring heq).symm
      let S_km : Set (ℝ × ℝ) := tri2Verts (Δ_ring k) ∩ tri2Verts (Δ_ring m)
      have hp_inter : p_star k ∈ convexHull ℝ S_km := by
        rw [← hT0_inter (Δ_ring k) hΔk_mem (Δ_ring m) hΔm_mem]
        exact ⟨hp_hull, hp_m⟩
      have hS_sub : S_km ⊆ ({a, b, d} : Set (ℝ × ℝ)) := by
        rw [← hVerts_eq]
        exact Set.inter_subset_left
      by_cases hFull : ({a, b, d} : Set (ℝ × ℝ)) ⊆ S_km
      · have hp_in_Δm : p_star k ∈ triInt2D (Δ_ring m) :=
          hp_intΔ (Δ_ring m) (hFull.trans Set.inter_subset_right)
        exact Set.disjoint_left.mp (hDisj_T0 hΔk_mem hΔm_mem hΔ_ne) hp_in_Δk hp_in_Δm
      · exact hp_excl S_km hS_sub hFull hp_inter
    · let a := u_base k
      let b := v_out k
      let d := u_base kp1
      have hVerts_abd : tri2Verts (Δ_ring k) = ({a, b, d} : Set (ℝ × ℝ)) := by
        rw [hVerts_eq]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, a, b, d]
        tauto
      have hHull_eq : triHull2D (Δ_ring k) = triHull2D (a, b, d) := by
        change convexHull ℝ (tri2Verts (Δ_ring k)) = convexHull ℝ {a, b, d}
        rw [hVerts_abd]
      have hAff_abd : ∀ p ∈ triHull2D (a, b, d), ∀ q ∈ triHull2D (a, b, d),
          ∀ t ∈ Set.Icc (0 : ℝ) 1, h ((1 - t) • p + t • q) = (1 - t) * h p + t * h q := by
        rw [← hHull_eq]
        exact h_aff_Δ (Δ_ring k) hΔk_mem
      have hs3 := (collar_single_tri_level_cut_and_barycentric a b d h c
        hDet hAff_abd hc_pos).2 (hu_zero k) (hu_zero kp1) (hv_gt4c k)
      have hq0_eq : (1 - c / h b) • a + (c / h b) • b = q_vert k := rfl
      have hq1_eq : (1 - c / h b) • d + (c / h b) • b = q_vert kp1 := by
        dsimp only [q_vert, b, d]
        rw [hv_eq]
      dsimp only at hs3
      rw [hq0_eq, hq1_eq, ← hHull_eq] at hs3
      obtain ⟨hDet1, hDet2, hEq_c, hLe_c, hp_hull, hp_lt,
        hp_int1, hp_not_τ2, hp_intΔ, hp_excl⟩ := hs3
      have hp_in_Δk : p_star k ∈ triInt2D (Δ_ring k) :=
        hp_intΔ (Δ_ring k) (by rw [hVerts_abd])
      refine ⟨hDet1, fun _ => hDet2, hEq_c, hLe_c,
        hp_hull, hp_lt, hp_int1, hp_in_Δk, fun _ => hp_not_τ2, ?_⟩
      intro m hmk hp_m
      have hΔm_mem : Δ_ring m ∈ T₀ := (hRing_k m).2.2.1
      have hΔ_ne : Δ_ring k ≠ Δ_ring m := fun heq => hmk (hInj_Δring heq).symm
      let S_km : Set (ℝ × ℝ) := tri2Verts (Δ_ring k) ∩ tri2Verts (Δ_ring m)
      have hp_inter : p_star k ∈ convexHull ℝ S_km := by
        rw [← hT0_inter (Δ_ring k) hΔk_mem (Δ_ring m) hΔm_mem]
        exact ⟨hp_hull, hp_m⟩
      have hS_sub : S_km ⊆ ({a, b, d} : Set (ℝ × ℝ)) := by
        rw [← hVerts_abd]
        exact Set.inter_subset_left
      by_cases hFull : ({a, b, d} : Set (ℝ × ℝ)) ⊆ S_km
      · have hp_in_Δm : p_star k ∈ triInt2D (Δ_ring m) :=
          hp_intΔ (Δ_ring m) (hFull.trans Set.inter_subset_right)
        exact Set.disjoint_left.mp (hDisj_T0 hΔk_mem hΔm_mem hΔ_ne) hp_in_Δk hp_in_Δm
      · exact hp_excl S_km hS_sub hFull hp_inter

  have hEdge_Kc_eq : polyEdgeSet2D K_c = {q ∈ B_col2 | h q = c} := by
    apply Set.Subset.antisymm hEdge_Kc_sub
    rintro q ⟨hqB, hqc⟩
    obtain ⟨k, hqk⟩ := h_le_c_in_ring q hqB (le_of_eq hqc)
    have hq_seg : q ∈ segment ℝ (q_vert k) (q_vert (nextIdx k)) := by
      rw [← (hStepCut k).2.2.1]
      exact ⟨hqk, hqc⟩
    rw [hKc_def]
    let i : Fin (List.ofFn q_vert).length := ⟨k.val, by rw [List.length_ofFn]; exact k.isLt⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hg0 : (List.ofFn q_vert)[i.val]'i.isLt = q_vert k := List.getElem_ofFn _
    have hg1 : (List.ofFn q_vert)[(i.val + 1) % (List.ofFn q_vert).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt i.isLt)) = q_vert (nextIdx k) := by
      rw [List.getElem_ofFn]
      congr 1
      apply Fin.ext
      simp only [i, nextIdx, List.length_ofFn]
    rw [hg0, hg1]
    exact hq_seg

  obtain ⟨hwRay_deg, hwRay_tele_raw⟩ :=
    contig_block_ring_wray_subtriangle_telescoping
      C₂_sub M₀ idx_base first_ring last_ring q_vert
      hCross_anti hSimp_sub.1 hM0_ge3 hMono_ring hBlock_ring
      hFirst0_ring hStep_ring hLast_ring

  have hwRay_tele : ∀ x : ℝ × ℝ,
      wRay K_c x = wRay C₂_sub x +
        ∑ k : Fin M₀,
          (wRay [u_base k, q_vert k, q_vert (nextIdx k)] x +
           wRay [u_base k, q_vert (nextIdx k), u_base (nextIdx k)] x) := by
    intro x
    rw [hKc_def, hwRay_tele_raw x]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [← (hRing_k k).1, ← (hRing_k (nextIdx k)).1]

  have hwRay_pos_tri : ∀ {a b d : ℝ × ℝ}, 0 < det2D (b - a) (d - a) →
      (∀ x : ℝ × ℝ, x ∉ triHull2D (a, b, d) → wRay [a, b, d] x = 0) ∧
      (∀ x : ℝ × ℝ, x ∈ triInt2D (a, b, d) → wRay [a, b, d] x = 1) := by
    intro a b d hD
    have ht := hwRay_tri a b d 1 (Or.inl rfl) (by simpa using hD)
    exact ⟨ht.1, ht.2.1⟩

  have hSubTri_zero : ∀ (k : Fin M₀) (x : ℝ × ℝ),
      x ∉ triHull2D (u_base k, q_vert k, q_vert (nextIdx k)) ∪
          triHull2D (u_base k, q_vert (nextIdx k), u_base (nextIdx k)) →
      wRay [u_base k, q_vert k, q_vert (nextIdx k)] x +
        wRay [u_base k, q_vert (nextIdx k), u_base (nextIdx k)] x = 0 := by
    intro k x hx_out
    have hx1 : x ∉ triHull2D (u_base k, q_vert k, q_vert (nextIdx k)) :=
      fun h1 => hx_out (Or.inl h1)
    have hx2 : x ∉ triHull2D (u_base k, q_vert (nextIdx k), u_base (nextIdx k)) :=
      fun h2 => hx_out (Or.inr h2)
    have hw1 : wRay [u_base k, q_vert k, q_vert (nextIdx k)] x = 0 :=
      (hwRay_pos_tri (hStepCut k).1).1 x hx1
    have hw2 : wRay [u_base k, q_vert (nextIdx k), u_base (nextIdx k)] x = 0 := by
      by_cases hu : u_base k = u_base (nextIdx k)
      · rw [← hu, hwRay_deg]
      · exact (hwRay_pos_tri ((hStepCut k).2.1 hu)).1 x hx2
    rw [hw1, hw2, add_zero]

  let D_c : Set (ℝ × ℝ) := jordanDisk2D C₂ ∪ {q ∈ B_col2 | h q ≤ c}

  have hwRay_C2sub_zero_of_not_disk : ∀ y : ℝ × ℝ, y ∉ jordanDisk2D C₂ → wRay C₂_sub y = 0 := by
    intro y hy
    rw [← hDiskEq] at hy
    have hy_not_edge : y ∉ polyEdgeSet2D C₂_sub := fun he => hy (Or.inl he)
    by_contra hne
    exact hy (Or.inr ⟨hy_not_edge, hne⟩)

  have hwRay_out : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D K_c → x ∉ D_c → wRay K_c x = 0 := by
    intro x _ hx_not_Dc
    rw [hwRay_tele x]
    have hw0 : wRay C₂_sub x = 0 :=
      hwRay_C2sub_zero_of_not_disk x (fun hC2 => hx_not_Dc (Or.inl hC2))
    have hsum0 : ∑ k : Fin M₀,
        (wRay [u_base k, q_vert k, q_vert (nextIdx k)] x +
         wRay [u_base k, q_vert (nextIdx k), u_base (nextIdx k)] x) = 0 := by
      refine Finset.sum_eq_zero fun k _ => hSubTri_zero k x ?_
      rw [← (hStepCut k).2.2.2.1]
      rintro ⟨hx_hull, hx_le⟩
      exact hx_not_Dc (Or.inr ⟨hΔring_sub_Bcol2 k hx_hull, hx_le⟩)
    rw [hw0, hsum0, add_zero]

  have hwRay_in : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D K_c → x ∈ D_c → wRay K_c x = 1 := by
    intro x hx_not_Kc hx_Dc
    by_cases hx_int : x ∈ jordanInt2D C₂
    · rw [hwRay_tele x]
      have hx_int_sub : x ∈ jordanInt2D C₂_sub := hIntEq.symm ▸ hx_int
      have hw1 : wRay C₂_sub x = 1 := by
        rcases hwRay_sub x hx_int_sub.1 with h0 | h1
        · exact False.elim (hx_int_sub.2 h0)
        · exact h1
      have hsum0 : ∑ k : Fin M₀,
          (wRay [u_base k, q_vert k, q_vert (nextIdx k)] x +
           wRay [u_base k, q_vert (nextIdx k), u_base (nextIdx k)] x) = 0 := by
        refine Finset.sum_eq_zero fun k _ => hSubTri_zero k x ?_
        rw [← (hStepCut k).2.2.2.1]
        rintro ⟨hx_hull, _⟩
        exact (hΔring_sub_Bcol2 k hx_hull).2 hx_int
      rw [hw1, hsum0, add_zero]
    · have hx_B_lt : x ∈ B_col2 ∧ h x < c := by
        rcases hx_Dc with hx_C2 | ⟨hxB, hx_le⟩
        · rcases hx_C2 with hx_edge | hx_int'
          · refine ⟨⟨Or.inr (hC2_sub_rim (Or.inl hx_edge)), hx_int⟩, ?_⟩
            dsimp only [h]
            rw [hZero_C2 x hx_edge, mul_zero]
            exact hc_pos
          · exact False.elim (hx_int hx_int')
        · refine ⟨hxB, lt_of_le_of_ne hx_le ?_⟩
          intro hEq
          rw [hEdge_Kc_eq] at hx_not_Kc
          exact hx_not_Kc ⟨hxB, hEq⟩
      obtain ⟨k, hxk_hull⟩ := h_le_c_in_ring x hx_B_lt.1 (le_of_lt hx_B_lt.2)
      obtain ⟨hDet1, hDet2_opt, _, _, hp_hull, hp_lt,
        hp_int1, hp_in_Δk, hp_not_τ2, hp_not_other⟩ := hStepCut k
      have hΔk_mem : Δ_ring k ∈ T₀ := (hRing_k k).2.2.1
      let P_k : Set (ℝ × ℝ) := {p ∈ triHull2D (Δ_ring k) | h p < c}
      have hConv_Pk : Convex ℝ P_k := by
        intro p hp q hq a b ha hb hab
        have ha_eq : a = 1 - b := by linarith
        have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
        rw [ha_eq]
        refine ⟨(convex_convexHull ℝ (tri2Verts (Δ_ring k))) hp.1 hq.1 (by linarith) hb (by ring), ?_⟩
        rw [h_aff_Δ (Δ_ring k) hΔk_mem p hp.1 q hq.1 b hb_Icc]
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · linarith [hp.2]
        · nlinarith [hp.2, hq.2]
      have hDisj_Pk : Disjoint P_k (polyEdgeSet2D K_c) := by
        rw [hEdge_Kc_eq, Set.disjoint_left]
        rintro z ⟨_, hz_lt⟩ ⟨_, hz_eq⟩
        linarith
      have hConst_eq : wRay K_c x = wRay K_c (p_star k) :=
        hwRay_const K_c hSimp_Kc.1 P_k hConv_Pk.isPreconnected hDisj_Pk
          x ⟨hxk_hull, hx_B_lt.2⟩ (p_star k) ⟨hp_hull, hp_lt⟩
      rw [hConst_eq, hwRay_tele (p_star k)]
      have hp_not_C2 : p_star k ∉ jordanDisk2D C₂ := by
        rintro (hp_edge | hp_intC2)
        · exact Set.disjoint_left.mp (hDisj_triInt_C2 (Δ_ring k) hΔk_mem) hp_in_Δk hp_edge
        · exact (hΔring_sub_Bcol2 k hp_hull).2 hp_intC2
      have hw_C2_p : wRay C₂_sub (p_star k) = 0 :=
        hwRay_C2sub_zero_of_not_disk (p_star k) hp_not_C2
      have hsum_p : ∑ m : Fin M₀,
          (wRay [u_base m, q_vert m, q_vert (nextIdx m)] (p_star k) +
           wRay [u_base m, q_vert (nextIdx m), u_base (nextIdx m)] (p_star k)) = 1 := by
        rw [Fintype.sum_eq_single k]
        · have hw_τ1 : wRay [u_base k, q_vert k, q_vert (nextIdx k)] (p_star k) = 1 :=
            (hwRay_pos_tri hDet1).2 (p_star k) hp_int1
          have hw_τ2 : wRay [u_base k, q_vert (nextIdx k), u_base (nextIdx k)] (p_star k) = 0 := by
            by_cases hu : u_base k = u_base (nextIdx k)
            · rw [← hu, hwRay_deg]
            · exact (hwRay_pos_tri (hDet2_opt hu)).1 (p_star k) (hp_not_τ2 hu)
          rw [hw_τ1, hw_τ2, add_zero]
        · intro m hmk
          refine hSubTri_zero m (p_star k) ?_
          rw [← (hStepCut m).2.2.2.1]
          rintro ⟨hp_m, _⟩
          exact hp_not_other m hmk hp_m
      rw [hw_C2_p, hsum_p, zero_add]

  have hwRay_Kc_dichot : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D K_c → wRay K_c x = 0 ∨ wRay K_c x = 1 := by
    intro x hx
    by_cases hxD : x ∈ D_c
    · exact Or.inr (hwRay_in x hx hxD)
    · exact Or.inl (hwRay_out x hx hxD)

  have hDisk_Kc_eq : jordanDisk2D K_c = D_c := by
    ext x
    by_cases hx_edge : x ∈ polyEdgeSet2D K_c
    · constructor
      · intro _
        have hx_c : x ∈ {q ∈ B_col2 | h q = c} := hEdge_Kc_eq ▸ hx_edge
        exact Or.inr ⟨hx_c.1, le_of_eq hx_c.2⟩
      · intro _
        exact Or.inl hx_edge
    · constructor
      · rintro (hx_e | ⟨_, hw_ne⟩)
        · exact False.elim (hx_edge hx_e)
        · by_contra hx_not_Dc
          exact hw_ne (hwRay_out x hx_edge hx_not_Dc)
      · intro hx_Dc
        refine Or.inr ⟨hx_edge, ?_⟩
        rw [hwRay_in x hx_edge hx_Dc]
        decide

  have hDisk_Kc_sub_rim : jordanDisk2D K_c ⊆ jordanInt2D C₂_rim := by
    rw [hDisk_Kc_eq]
    rintro q (hq_C2 | ⟨hqB, hqc⟩)
    · exact hC2_sub_rim hq_C2
    · by_contra hnot
      have hge : h_rim ≤ h q :=
        hh_rim_spec q hqB ⟨q, hnot, by rw [sub_self, norm_zero]; exact le_of_lt hd_rim_pos⟩
      linarith

  exact ⟨hSimp_Kc, hSimp_Γc, hwRay_Kc_dichot, hEdge_Kc_eq,
    hDisk_Kc_eq, hDisk_Kc_sub_rim, hVerts_Kc⟩


theorem collar_touching_ring_and_base_curves : ∀ (C₁ C₂ C₂_rim : List (ℝ × ℝ)) (σ_side : ℝ) (Φ₂₁ : R3 → R3)
      (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D C₁ →
      IsSimplePoly2D C₂ →
      IsSimplePoly2D C₂_rim →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      (σ_side = 1 ∨ σ_side = -1) →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2_0 : Set R3 := {mkCubePt q 0 | q ∈ B_col2}
       IsCompact B_col2 →
       Set.InjOn Φ₂₁ W_col2_0 →
       Φ₂₁ '' {mkCubePt q 0 | q ∈ polyEdgeSet2D C₂} = {mkCubePt p 0 | p ∈ polyEdgeSet2D C₁} →
       (∀ q ∈ B_col2 \ polyEdgeSet2D C₂, 0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2) →
       CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ →
       ∃ (d_rim h_touch h_rim : ℝ) (M₀ : ℕ)
         (idx_base : Fin M₀ → Fin C₂_sub.length)
         (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
         (u_base v_out : Fin M₀ → ℝ × ℝ)
         (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
         (W₁ : List (ℝ × ℝ)),
         CollarTouchingRingSpec C₁ C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
           d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁) :=
by
  intro C₁ C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
    hSimp_C1 hSimp_C2 hSimp_rim hComp_C2 hComp_rim hOpen_C2 hOpen_rim
    hC2_sub_rim hσ_side B_col2 W_col2_0
    hComp_Bcol2 hInj_Wcol2_0 hImgC2_Φ21 hSign_Φ21 hBaseTri
  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hMk_self : ∀ x : R3, mkCubePt (x 0, x 1) (x 2) = x := by
    intro x
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
  have hMk_inj : ∀ p q : ℝ × ℝ, mkCubePt p 0 = mkCubePt q 0 → p = q := by
    intro p q h
    have h1 : p.1 = q.1 := by
      have := congrArg (fun x : R3 => x 0) h
      simpa only [hMk_0] using this
    have h2 : p.2 = q.2 := by
      have := congrArg (fun x : R3 => x 1) h
      simpa only [hMk_1] using this
    exact Prod.ext h1 h2
  have hMk_comb : ∀ (a b : ℝ × ℝ) (α : ℝ),
      mkCubePt ((1 - α) • a + α • b) 0 =
        (1 - α) • mkCubePt a 0 + α • mkCubePt b 0 := by
    intro a b α
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
  obtain ⟨hSimp_sub, hEdge_sub, _, _, _, _, _, _, _, _, hT0_baseEdge, _, hT0_aff⟩ := id hBaseTri
  have hC2_in_Bcol2 : polyEdgeSet2D C₂ ⊆ B_col2 := by
    intro q hq
    exact ⟨Or.inr (hC2_sub_rim (Or.inl hq)), fun hInt => hInt.1 hq⟩
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q =>
    ((Φ₂₁ (mkCubePt q 0)) 0, (Φ₂₁ (mkCubePt q 0)) 1)
  have hOnC2 : ∀ q ∈ polyEdgeSet2D C₂,
      (Φ₂₁ (mkCubePt q 0)) 2 = 0 ∧
      ψ q ∈ polyEdgeSet2D C₁ ∧
      Φ₂₁ (mkCubePt q 0) = mkCubePt (ψ q) 0 := by
    intro q hq
    have hmem : Φ₂₁ (mkCubePt q 0) ∈ Φ₂₁ '' {mkCubePt q' 0 | q' ∈ polyEdgeSet2D C₂} :=
      Set.mem_image_of_mem Φ₂₁ ⟨q, hq, rfl⟩
    rw [hImgC2_Φ21] at hmem
    rcases hmem with ⟨p, hp, heq⟩
    have hz : (Φ₂₁ (mkCubePt q 0)) 2 = 0 := by
      rw [← heq, hMk_2]
    have hψ_eq : ψ q = p := by
      dsimp only [ψ]
      rw [← heq, hMk_0, hMk_1]
    refine ⟨hz, hψ_eq ▸ hp, ?_⟩
    dsimp only [ψ]
    conv_lhs => rw [← hMk_self (Φ₂₁ (mkCubePt q 0))]
    rw [hz]
  have hZero_C2 : ∀ q ∈ polyEdgeSet2D C₂, (Φ₂₁ (mkCubePt q 0)) 2 = 0 :=
    fun q hq => (hOnC2 q hq).1
  have hImg_ψ : ψ '' polyEdgeSet2D C₂ = polyEdgeSet2D C₁ := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hOnC2 q hq).2.1
    · intro hp
      have hmem : mkCubePt p 0 ∈ {mkCubePt p' 0 | p' ∈ polyEdgeSet2D C₁} := ⟨p, hp, rfl⟩
      rw [← hImgC2_Φ21] at hmem
      rcases hmem with ⟨_, ⟨q, hq, rfl⟩, heq⟩
      refine ⟨q, hq, ?_⟩
      dsimp only [ψ]
      rw [heq, hMk_0, hMk_1]
  have hInj_ψ : Set.InjOn ψ (polyEdgeSet2D C₂_sub) := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hq₁_C2 : q₁ ∈ polyEdgeSet2D C₂ := hEdge_sub ▸ hq₁
    have hq₂_C2 : q₂ ∈ polyEdgeSet2D C₂ := hEdge_sub ▸ hq₂
    have hΦ_eq : Φ₂₁ (mkCubePt q₁ 0) = Φ₂₁ (mkCubePt q₂ 0) := by
      rw [(hOnC2 q₁ hq₁_C2).2.2, (hOnC2 q₂ hq₂_C2).2.2, hEq]
    have hmk_eq : mkCubePt q₁ 0 = mkCubePt q₂ 0 :=
      hInj_Wcol2_0 ⟨q₁, hC2_in_Bcol2 hq₁_C2, rfl⟩ ⟨q₂, hC2_in_Bcol2 hq₂_C2, rfl⟩ hΦ_eq
    exact hMk_inj q₁ q₂ hmk_eq
  have hAff_ψ : ∀ j : Fin C₂_sub.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ψ ((1 - α) • (C₂_sub[j.val]'j.isLt) +
          α • (C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) =
        (1 - α) • ψ (C₂_sub[j.val]'j.isLt) +
          α • ψ (C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
    intro j α hα
    let u₀ := C₂_sub[j.val]'j.isLt
    let u₁ := C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    obtain ⟨Δ_j, ⟨hΔ_mem, huv_sub⟩, _⟩ := hT0_baseEdge j
    obtain ⟨A_j, hA_j⟩ := hT0_aff Δ_j hΔ_mem
    have hu₀_hull : u₀ ∈ triHull2D Δ_j :=
      subset_convexHull ℝ (tri2Verts Δ_j) (huv_sub (Or.inl rfl))
    have hu₁_hull : u₁ ∈ triHull2D Δ_j :=
      subset_convexHull ℝ (tri2Verts Δ_j) (huv_sub (Or.inr rfl))
    have hcomb_hull : (1 - α) • u₀ + α • u₁ ∈ triHull2D Δ_j :=
      (convex_convexHull ℝ (tri2Verts Δ_j)) hu₀_hull hu₁_hull
        (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)
    have hΦ_comb : Φ₂₁ (mkCubePt ((1 - α) • u₀ + α • u₁) 0) =
        (1 - α) • Φ₂₁ (mkCubePt u₀ 0) + α • Φ₂₁ (mkCubePt u₁ 0) := by
      rw [hA_j _ hcomb_hull, hA_j _ hu₀_hull, hA_j _ hu₁_hull, hMk_comb]
      calc A_j ((1 - α) • mkCubePt u₀ 0 + α • mkCubePt u₁ 0)
          = A_j (AffineMap.lineMap (mkCubePt u₀ 0) (mkCubePt u₁ 0) α) := by
            rw [AffineMap.lineMap_apply_module]
        _ = AffineMap.lineMap (A_j (mkCubePt u₀ 0)) (A_j (mkCubePt u₁ 0)) α :=
            AffineMap.apply_lineMap A_j _ _ α
        _ = (1 - α) • A_j (mkCubePt u₀ 0) + α • A_j (mkCubePt u₁ 0) :=
            AffineMap.lineMap_apply_module _ _ α
    change ψ ((1 - α) • u₀ + α • u₁) = (1 - α) • ψ u₀ + α • ψ u₁
    dsimp only [ψ]
    rw [hΦ_comb]
    ext <;> simp
  obtain ⟨hIntEq, hDiskEq⟩ :=
    simple_poly_edge_eq_jordan_and_inj_image.1 C₂_sub C₂ hSimp_sub hSimp_C2 hEdge_sub
  let W₁ : List (ℝ × ℝ) := C₂_sub.map ψ
  obtain ⟨hSimp_W1, hEdge_W1_raw⟩ :=
    simple_poly_edge_eq_jordan_and_inj_image.2 C₂_sub ψ hSimp_sub hInj_ψ hAff_ψ
  have hLen_W1 : W₁.length = C₂_sub.length := List.length_map ψ
  have hEdge_W1 : polyEdgeSet2D W₁ = polyEdgeSet2D C₁ := by
    rw [hEdge_W1_raw, hEdge_sub, hImg_ψ]
  have hVerts_W1 : ∀ j : Fin C₂_sub.length,
      Φ₂₁ (mkCubePt (C₂_sub[j.val]'j.isLt) 0) = mkCubePt (W₁.getD j.val (0, 0)) 0 := by
    intro j
    have hj_sub : C₂_sub[j.val]'j.isLt ∈ polyEdgeSet2D C₂_sub :=
      Set.mem_iUnion.mpr ⟨j, left_mem_segment ℝ _ _⟩
    have hj_C2 : C₂_sub[j.val]'j.isLt ∈ polyEdgeSet2D C₂ := hEdge_sub ▸ hj_sub
    have hj_len : j.val < W₁.length := hLen_W1.symm ▸ j.isLt
    rw [(hOnC2 _ hj_C2).2.2, List.getD_eq_getElem W₁ (0, 0) hj_len]
    dsimp only [W₁]
    rw [List.getElem_map]
  obtain ⟨d_rim, h_touch, h_rim, hd_rim_pos, hh_touch_pos, hh_rim_pos,
      hSep_rim, hh_rim_spec, hh_touch_spec, hDichot⟩ :=
    collar_rim_touch_bounds_and_tri_dichotomy C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
      hSimp_C2 hSimp_rim hComp_C2 hComp_rim hOpen_C2 hOpen_rim
      hC2_sub_rim hIntEq hσ_side hComp_Bcol2 hZero_C2 hSign_Φ21 hBaseTri
  obtain ⟨M₀, idx_base, first_ring, last_ring, u_base, v_out, Δ_ring, hRing⟩ :=
    collar_vertex_fans_and_touching_ring_cycle C₂ C₂_rim Φ₂₁ C₂_sub T₀
      hOpen_rim hC2_sub_rim hIntEq hBaseTri hDichot
  have hBaseCurves :=
    collar_base_level_curves_and_sublevel_disk C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring
      simple_poly_edge_eq_jordan_and_inj_image.2
      hC2_sub_rim hIntEq hDiskEq hσ_side
      hInj_Wcol2_0 hZero_C2 hSign_Φ21 hBaseTri
      hd_rim_pos hh_touch_pos hh_rim_pos hh_rim_spec hh_touch_spec hDichot hRing
  rcases hRing with ⟨hM0_ge3, hMono_ring, hBlock_ring, hFirst0_ring,
    hStep_ring, hLast_ring, hInj_Δring, hRing_k_ori, hRing_iff⟩
  have hRing_k : ∀ k : Fin M₀,
      u_base k = C₂_sub[(idx_base k).val]'(idx_base k).isLt ∧
      v_out k ∈ B_col2 \ polyEdgeSet2D C₂ ∧
      Δ_ring k ∈ T₀ ∧
      let km1 : Fin M₀ := ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring km1) ∧
      ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring k) ∧
      ((u_base k = u_base kp1 ∧ v_out k ≠ v_out kp1 ∧
          tri2Verts (Δ_ring k) = {u_base k, v_out k, v_out kp1}) ∨
       (v_out k = v_out kp1 ∧ u_base k ≠ u_base kp1 ∧
          tri2Verts (Δ_ring k) = {u_base k, u_base kp1, v_out k})) := by
    intro k
    obtain ⟨hu, hv, hΔ, hkm1, hkp0, hori⟩ := hRing_k_ori k
    refine ⟨hu, hv, hΔ, hkm1, hkp0, ?_⟩
    rcases hori with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _, h3, _⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  exact ⟨d_rim, h_touch, h_rim, M₀, idx_base, first_ring, last_ring,
    u_base, v_out, Δ_ring, W₁,
    hd_rim_pos, hh_touch_pos, hh_rim_pos, hM0_ge3,
    hSep_rim, hh_rim_spec, hh_touch_spec,
    hSimp_W1, hLen_W1, hEdge_W1, hVerts_W1,
    hMono_ring, hBlock_ring, hFirst0_ring, hStep_ring, hLast_ring,
    hInj_Δring, hRing_k, hRing_iff, hBaseCurves⟩


theorem pa_homeo_sq4_lattice_and_comp : PASq4LatticeToolkit :=
by
  classical
  have hDotComb : ∀ (u x y : ℝ × ℝ) (a b : ℝ),
      dot2D u (a • x + b • y) = a * dot2D u x + b * dot2D u y := by
    intro u x y a b
    simp only [dot2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hConvSq4 : Convex ℝ (closedSquare2 4) := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc |a * x.1 + b * y.1|
          ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
        _ = a * |x.1| + b * |y.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 4 + b * 4 :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = 4 := by linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc |a * x.2 + b * y.2|
          ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
        _ = a * |x.2| + b * |y.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 4 + b * 4 :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = 4 := by linarith
  have hConvLe : ∀ l : (ℝ × ℝ) × ℝ, Convex ℝ {p : ℝ × ℝ | dot2D l.1 p ≤ l.2} := by
    intro l x hx y hy a b ha hb hab
    change dot2D l.1 (a • x + b • y) ≤ l.2
    rw [hDotComb]
    have hx' : dot2D l.1 x ≤ l.2 := hx
    have hy' : dot2D l.1 y ≤ l.2 := hy
    calc a * dot2D l.1 x + b * dot2D l.1 y
        ≤ a * l.2 + b * l.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = (a + b) * l.2 := by ring
      _ = l.2 := by rw [hab, one_mul]
  have hConvGe : ∀ l : (ℝ × ℝ) × ℝ, Convex ℝ {p : ℝ × ℝ | l.2 ≤ dot2D l.1 p} := by
    intro l x hx y hy a b ha hb hab
    change l.2 ≤ dot2D l.1 (a • x + b • y)
    rw [hDotComb]
    have hx' : l.2 ≤ dot2D l.1 x := hx
    have hy' : l.2 ≤ dot2D l.1 y := hy
    calc l.2 = (a + b) * l.2 := by rw [hab, one_mul]
      _ = a * l.2 + b * l.2 := by ring
      _ ≤ a * dot2D l.1 x + b * dot2D l.1 y :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

  let sq4Chambers : List ((ℝ × ℝ) × ℝ) → List (Set (ℝ × ℝ)) :=
    fun L => L.foldr
      (fun l acc =>
        acc.map (fun S => S ∩ {p : ℝ × ℝ | dot2D l.1 p ≤ l.2}) ++
        acc.map (fun S => S ∩ {p : ℝ × ℝ | l.2 ≤ dot2D l.1 p}))
      [closedSquare2 4]

  have hChSub : ∀ (L : List ((ℝ × ℝ) × ℝ)) (S : Set (ℝ × ℝ)),
      S ∈ sq4Chambers L → S ⊆ closedSquare2 4 := by
    intro L
    induction L with
    | nil =>
      intro S hS
      rw [List.mem_singleton.mp hS]
    | cons l ls ih =>
      intro S hS
      rcases List.mem_append.mp hS with hL | hR
      · rcases List.mem_map.mp hL with ⟨S', hS', rfl⟩
        exact Set.inter_subset_left.trans (ih S' hS')
      · rcases List.mem_map.mp hR with ⟨S', hS', rfl⟩
        exact Set.inter_subset_left.trans (ih S' hS')

  have hChConv : ∀ (L : List ((ℝ × ℝ) × ℝ)) (S : Set (ℝ × ℝ)),
      S ∈ sq4Chambers L → Convex ℝ S := by
    intro L
    induction L with
    | nil =>
      intro S hS
      rw [List.mem_singleton.mp hS]
      exact hConvSq4
    | cons l ls ih =>
      intro S hS
      rcases List.mem_append.mp hS with hL | hR
      · rcases List.mem_map.mp hL with ⟨S', hS', rfl⟩
        exact (ih S' hS').inter (hConvLe l)
      · rcases List.mem_map.mp hR with ⟨S', hS', rfl⟩
        exact (ih S' hS').inter (hConvGe l)

  have hChUnsplit : ∀ (L : List ((ℝ × ℝ) × ℝ)) (S : Set (ℝ × ℝ)),
      S ∈ sq4Chambers L →
      ∀ m ∈ L, (∀ p ∈ S, dot2D m.1 p ≤ m.2) ∨ (∀ p ∈ S, m.2 ≤ dot2D m.1 p) := by
    intro L
    induction L with
    | nil =>
      intro S _ m hm
      nomatch hm
    | cons l ls ih =>
      intro S hS m hm
      rcases List.mem_append.mp hS with hL | hR
      · rcases List.mem_map.mp hL with ⟨S', hS', rfl⟩
        rcases List.mem_cons.mp hm with rfl | hmls
        · exact Or.inl (fun _ hp => hp.2)
        · rcases ih S' hS' m hmls with h1 | h2
          · exact Or.inl (fun p hp => h1 p hp.1)
          · exact Or.inr (fun p hp => h2 p hp.1)
      · rcases List.mem_map.mp hR with ⟨S', hS', rfl⟩
        rcases List.mem_cons.mp hm with rfl | hmls
        · exact Or.inr (fun _ hp => hp.2)
        · rcases ih S' hS' m hmls with h1 | h2
          · exact Or.inl (fun p hp => h1 p hp.1)
          · exact Or.inr (fun p hp => h2 p hp.1)

  have hChCover : ∀ (L : List ((ℝ × ℝ) × ℝ)) (C : Set (ℝ × ℝ)),
      C ⊆ closedSquare2 4 →
      (∀ m ∈ L, (∀ p ∈ C, dot2D m.1 p ≤ m.2) ∨ (∀ p ∈ C, m.2 ≤ dot2D m.1 p)) →
      ∃ S ∈ sq4Chambers L, C ⊆ S := by
    intro L
    induction L with
    | nil =>
      intro C hC_sub _
      exact ⟨closedSquare2 4, List.mem_singleton.mpr rfl, hC_sub⟩
    | cons l ls ih =>
      intro C hC_sub hC_un
      obtain ⟨S', hS'_mem, hCS'⟩ :=
        ih C hC_sub (fun m hm => hC_un m (List.mem_cons.mpr (Or.inr hm)))
      rcases hC_un l (List.mem_cons.mpr (Or.inl rfl)) with hLe | hGe
      · refine ⟨S' ∩ {p : ℝ × ℝ | dot2D l.1 p ≤ l.2}, ?_, Set.subset_inter hCS' hLe⟩
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨S', hS'_mem, rfl⟩))
      · refine ⟨S' ∩ {p : ℝ × ℝ | l.2 ≤ dot2D l.1 p}, ?_, Set.subset_inter hCS' hGe⟩
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨S', hS'_mem, rfl⟩))

  let getScalarAff : (ℝ × ℝ → ℝ) → Set (ℝ × ℝ) → ℝ × ℝ × ℝ := fun f S =>
    if h : ∃ a b c : ℝ, ∀ p ∈ S, f p = a * p.1 + b * p.2 + c then
      let a := Classical.choose h
      let h1 := Classical.choose_spec h
      let b := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let c := Classical.choose h2
      (a, b, c)
    else (0, 0, 0)

  have hGetScalarAff : ∀ (f : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)),
      (∃ a b c : ℝ, ∀ p ∈ S, f p = a * p.1 + b * p.2 + c) →
      ∀ p ∈ S,
        f p = (getScalarAff f S).1 * p.1 + (getScalarAff f S).2.1 * p.2 +
          (getScalarAff f S).2.2 := by
    intro f S hex
    dsimp only [getScalarAff]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))

  have hAffBase : ∀ a b c : ℝ, IsPAScalarSq4 (fun p => a * p.1 + b * p.2 + c) := by
    intro a b c
    refine ⟨?_, [], fun C _ _ _ => ⟨a, b, c, fun _ _ => rfl⟩⟩
    exact (((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)).add continuous_const).continuousOn

  have hScale : ∀ (k : ℝ) (f : ℝ × ℝ → ℝ),
      IsPAScalarSq4 f → IsPAScalarSq4 (fun p => k * f p) := by
    rintro k f ⟨hCont, lines, hAff⟩
    refine ⟨continuousOn_const.mul hCont, lines, ?_⟩
    intro C hC_sub hC_conv hC_un
    obtain ⟨a, b, c, hEq⟩ := hAff C hC_sub hC_conv hC_un
    exact ⟨k * a, k * b, k * c, fun p hp => by dsimp only; rw [hEq p hp]; ring⟩

  have hAdd : ∀ f g : ℝ × ℝ → ℝ,
      IsPAScalarSq4 f → IsPAScalarSq4 g → IsPAScalarSq4 (fun p => f p + g p) := by
    rintro f g ⟨hCont_f, lines_f, hAff_f⟩ ⟨hCont_g, lines_g, hAff_g⟩
    refine ⟨hCont_f.add hCont_g, lines_f ++ lines_g, ?_⟩
    intro C hC_sub hC_conv hC_un
    obtain ⟨a₁, b₁, c₁, hEq₁⟩ :=
      hAff_f C hC_sub hC_conv (fun l hl => hC_un l (List.mem_append.mpr (Or.inl hl)))
    obtain ⟨a₂, b₂, c₂, hEq₂⟩ :=
      hAff_g C hC_sub hC_conv (fun l hl => hC_un l (List.mem_append.mpr (Or.inr hl)))
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, fun p hp => by dsimp only; rw [hEq₁ p hp, hEq₂ p hp]; ring⟩

  have hSub : ∀ f g : ℝ × ℝ → ℝ,
      IsPAScalarSq4 f → IsPAScalarSq4 g → IsPAScalarSq4 (fun p => f p - g p) := by
    intro f g hf hg
    have hEqFn : (fun p : ℝ × ℝ => f p - g p) = (fun p => f p + (-1 : ℝ) * g p) := by
      funext p
      ring
    rw [hEqFn]
    exact hAdd f (fun p => (-1 : ℝ) * g p) hf (hScale (-1) g hg)

  have hMax : ∀ f g : ℝ × ℝ → ℝ,
      IsPAScalarSq4 f → IsPAScalarSq4 g → IsPAScalarSq4 (fun p => max (f p) (g p)) := by
    rintro f g ⟨hCont_f, lines_f, hAff_f⟩ ⟨hCont_g, lines_g, hAff_g⟩
    let L := lines_f ++ lines_g
    let diffLine : Set (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun S =>
      let cf := getScalarAff f S
      let cg := getScalarAff g S
      ((cf.1 - cg.1, cf.2.1 - cg.2.1), cg.2.2 - cf.2.2)
    refine ⟨hCont_f.sup hCont_g, L ++ (sq4Chambers L).map diffLine, ?_⟩
    intro C hC_sub hC_conv hC_un
    have hC_un_L : ∀ m ∈ L, (∀ p ∈ C, dot2D m.1 p ≤ m.2) ∨ (∀ p ∈ C, m.2 ≤ dot2D m.1 p) :=
      fun m hm => hC_un m (List.mem_append.mpr (Or.inl hm))
    obtain ⟨S, hS_mem, hCS⟩ := hChCover L C hC_sub hC_un_L
    have hS_sub : S ⊆ closedSquare2 4 := hChSub L S hS_mem
    have hS_conv : Convex ℝ S := hChConv L S hS_mem
    have hS_un_L := hChUnsplit L S hS_mem
    have hex_f : ∃ a b c : ℝ, ∀ p ∈ S, f p = a * p.1 + b * p.2 + c :=
      hAff_f S hS_sub hS_conv (fun m hm => hS_un_L m (List.mem_append.mpr (Or.inl hm)))
    have hex_g : ∃ a b c : ℝ, ∀ p ∈ S, g p = a * p.1 + b * p.2 + c :=
      hAff_g S hS_sub hS_conv (fun m hm => hS_un_L m (List.mem_append.mpr (Or.inr hm)))
    have hEq_f := hGetScalarAff f S hex_f
    have hEq_g := hGetScalarAff g S hex_g
    let cf := getScalarAff f S
    let cg := getScalarAff g S
    have hDiff_mem : diffLine S ∈ L ++ (sq4Chambers L).map diffLine :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨S, hS_mem, rfl⟩))
    rcases hC_un (diffLine S) hDiff_mem with hLe | hGe
    · refine ⟨cg.1, cg.2.1, cg.2.2, fun p hp => ?_⟩
      dsimp only
      have hf_p : f p = cf.1 * p.1 + cf.2.1 * p.2 + cf.2.2 := hEq_f p (hCS hp)
      have hg_p : g p = cg.1 * p.1 + cg.2.1 * p.2 + cg.2.2 := hEq_g p (hCS hp)
      have hd : (cf.1 - cg.1) * p.1 + (cf.2.1 - cg.2.1) * p.2 ≤ cg.2.2 - cf.2.2 := hLe p hp
      have hfg : f p ≤ g p := by linarith
      rw [max_eq_right hfg, hg_p]
    · refine ⟨cf.1, cf.2.1, cf.2.2, fun p hp => ?_⟩
      dsimp only
      have hf_p : f p = cf.1 * p.1 + cf.2.1 * p.2 + cf.2.2 := hEq_f p (hCS hp)
      have hg_p : g p = cg.1 * p.1 + cg.2.1 * p.2 + cg.2.2 := hEq_g p (hCS hp)
      have hd : cg.2.2 - cf.2.2 ≤ (cf.1 - cg.1) * p.1 + (cf.2.1 - cg.2.1) * p.2 := hGe p hp
      have hgf : g p ≤ f p := by linarith
      rw [max_eq_left hgf, hf_p]

  have hMin : ∀ f g : ℝ × ℝ → ℝ,
      IsPAScalarSq4 f → IsPAScalarSq4 g → IsPAScalarSq4 (fun p => min (f p) (g p)) := by
    intro f g hf hg
    have hEqFn : (fun p : ℝ × ℝ => min (f p) (g p)) =
        (fun p => (-1 : ℝ) * max ((-1 : ℝ) * f p) ((-1 : ℝ) * g p)) := by
      funext p
      rw [show (-1 : ℝ) * f p = -f p by ring, show (-1 : ℝ) * g p = -g p by ring, max_neg_neg]
      ring
    rw [hEqFn]
    exact hScale (-1) _ (hMax _ _ (hScale (-1) f hf) (hScale (-1) g hg))

  have hPairPA : ∀ Ψ : ℝ × ℝ → ℝ × ℝ,
      IsPAScalarSq4 (fun p => (Ψ p).1) →
      IsPAScalarSq4 (fun p => (Ψ p).2) →
      ContinuousOn Ψ (closedSquare2 4) ∧
      ∃ lines : List ((ℝ × ℝ) × ℝ),
        ∀ C : Set (ℝ × ℝ), C ⊆ closedSquare2 4 → Convex ℝ C →
          (∀ l ∈ lines, (∀ p ∈ C, dot2D l.1 p ≤ l.2) ∨ (∀ p ∈ C, l.2 ≤ dot2D l.1 p)) →
          IsAffine2DOn C Ψ := by
    rintro Ψ ⟨hCont₁, lines₁, hAff₁⟩ ⟨hCont₂, lines₂, hAff₂⟩
    refine ⟨hCont₁.prodMk hCont₂, lines₁ ++ lines₂, ?_⟩
    intro C hC_sub hC_conv hC_un
    obtain ⟨m00, m01, b0, hEq₁⟩ :=
      hAff₁ C hC_sub hC_conv (fun l hl => hC_un l (List.mem_append.mpr (Or.inl hl)))
    obtain ⟨m10, m11, b1, hEq₂⟩ :=
      hAff₂ C hC_sub hC_conv (fun l hl => hC_un l (List.mem_append.mpr (Or.inr hl)))
    exact ⟨m00, m01, m10, m11, b0, b1, fun p hp => Prod.ext (hEq₁ p hp) (hEq₂ p hp)⟩

  have hMkHomeo : ∀ (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ),
      IsPAScalarSq4 (fun p => (Φ p).1) →
      IsPAScalarSq4 (fun p => (Φ p).2) →
      IsPAScalarSq4 (fun q => (Φ_inv q).1) →
      IsPAScalarSq4 (fun q => (Φ_inv q).2) →
      Set.MapsTo Φ (closedSquare2 4) (closedSquare2 4) →
      Set.MapsTo Φ_inv (closedSquare2 4) (closedSquare2 4) →
      (∀ p ∈ closedSquare2 4, Φ_inv (Φ p) = p) →
      (∀ q ∈ closedSquare2 4, Φ (Φ_inv q) = q) →
      (∀ p ∈ closedSquare2 4, max (|p.1|) (|p.2|) = 4 → Φ p = p) →
      IsPAHomeoSq4 Φ Φ_inv := by
    intro Φ Φ_inv hΦ₁ hΦ₂ hΦi₁ hΦi₂ hMaps hMaps_inv hLeft hRight hBdry
    obtain ⟨hCont, hLines⟩ := hPairPA Φ hΦ₁ hΦ₂
    obtain ⟨hCont_inv, hLines_inv⟩ := hPairPA Φ_inv hΦi₁ hΦi₂
    exact ⟨hCont, hCont_inv, hMaps, hMaps_inv, hLeft, hRight, hBdry, hLines, hLines_inv⟩

  let evalAff2D : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ → ℝ × ℝ := fun M p =>
    (M.1.1 * p.1 + M.1.2.1 * p.2 + M.1.2.2,
     M.2.1 * p.1 + M.2.2.1 * p.2 + M.2.2.2)

  let getMapAff : (ℝ × ℝ → ℝ × ℝ) → Set (ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun F S =>
    if h : IsAffine2DOn S F then
      let m00 := Classical.choose h
      let h1 := Classical.choose_spec h
      let m01 := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let m10 := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let m11 := Classical.choose h3
      let h4 := Classical.choose_spec h3
      let b0 := Classical.choose h4
      let h5 := Classical.choose_spec h4
      let b1 := Classical.choose h5
      ((m00, m01, b0), (m10, m11, b1))
    else ((0, 0, 0), (0, 0, 0))

  have hGetMapAff : ∀ (F : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ)),
      IsAffine2DOn S F →
      ∀ p ∈ S, F p = evalAff2D (getMapAff F S) p := by
    intro F S hex
    dsimp only [getMapAff, evalAff2D]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))))

  let pullLine2D : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun M l =>
    ((l.1.1 * M.1.1 + l.1.2 * M.2.1, l.1.1 * M.1.2.1 + l.1.2 * M.2.2.1),
     l.2 - l.1.1 * M.1.2.2 - l.1.2 * M.2.2.2)

  have hPullDot : ∀ (M : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (l : (ℝ × ℝ) × ℝ) (p : ℝ × ℝ),
      dot2D (pullLine2D M l).1 p - (pullLine2D M l).2 = dot2D l.1 (evalAff2D M p) - l.2 := by
    intro M l p
    dsimp only [pullLine2D, evalAff2D, dot2D]
    ring

  have hCompLines : ∀ (F G : ℝ × ℝ → ℝ × ℝ) (lines_F lines_G : List ((ℝ × ℝ) × ℝ)),
      Set.MapsTo F (closedSquare2 4) (closedSquare2 4) →
      (∀ C : Set (ℝ × ℝ), C ⊆ closedSquare2 4 → Convex ℝ C →
        (∀ l ∈ lines_F, (∀ p ∈ C, dot2D l.1 p ≤ l.2) ∨ (∀ p ∈ C, l.2 ≤ dot2D l.1 p)) →
        IsAffine2DOn C F) →
      (∀ D : Set (ℝ × ℝ), D ⊆ closedSquare2 4 → Convex ℝ D →
        (∀ l ∈ lines_G, (∀ q ∈ D, dot2D l.1 q ≤ l.2) ∨ (∀ q ∈ D, l.2 ≤ dot2D l.1 q)) →
        IsAffine2DOn D G) →
      ∃ lines_GF : List ((ℝ × ℝ) × ℝ),
        ∀ C : Set (ℝ × ℝ), C ⊆ closedSquare2 4 → Convex ℝ C →
          (∀ l ∈ lines_GF, (∀ p ∈ C, dot2D l.1 p ≤ l.2) ∨ (∀ p ∈ C, l.2 ≤ dot2D l.1 p)) →
          IsAffine2DOn C (G ∘ F) := by
    intro F G lines_F lines_G hMapsF hLinesF hLinesG
    let lines_GF :=
      lines_F ++ (sq4Chambers lines_F).flatMap (fun S => lines_G.map (pullLine2D (getMapAff F S)))
    refine ⟨lines_GF, ?_⟩
    intro C hC_sub hC_conv hC_un
    have hC_un_F : ∀ l ∈ lines_F, (∀ p ∈ C, dot2D l.1 p ≤ l.2) ∨ (∀ p ∈ C, l.2 ≤ dot2D l.1 p) :=
      fun l hl => hC_un l (List.mem_append.mpr (Or.inl hl))
    obtain ⟨S, hS_mem, hCS⟩ := hChCover lines_F C hC_sub hC_un_F
    have hexF : IsAffine2DOn S F :=
      hLinesF S (hChSub lines_F S hS_mem) (hChConv lines_F S hS_mem) (hChUnsplit lines_F S hS_mem)
    have hEqF := hGetMapAff F S hexF
    let M := getMapAff F S
    have hD_sub : F '' C ⊆ closedSquare2 4 := by
      rintro _ ⟨p, hpC, rfl⟩
      exact hMapsF (hC_sub hpC)
    have hD_conv : Convex ℝ (F '' C) := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
      let p := a • p₁ + b • p₂
      have hpC : p ∈ C := hC_conv hp₁ hp₂ ha hb hab
      have hFp₁ : F p₁ = evalAff2D M p₁ := hEqF p₁ (hCS hp₁)
      have hFp₂ : F p₂ = evalAff2D M p₂ := hEqF p₂ (hCS hp₂)
      have hFp : F p = evalAff2D M p := hEqF p (hCS hpC)
      have hComb : a • F p₁ + b • F p₂ = F p := by
        rw [hFp₁, hFp₂, hFp]
        apply Prod.ext
        · simp only [evalAff2D, p, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]
          calc a * (M.1.1 * p₁.1 + M.1.2.1 * p₁.2 + M.1.2.2) +
                b * (M.1.1 * p₂.1 + M.1.2.1 * p₂.2 + M.1.2.2)
              = M.1.1 * (a * p₁.1 + b * p₂.1) + M.1.2.1 * (a * p₁.2 + b * p₂.2) +
                  (a + b) * M.1.2.2 := by ring
            _ = M.1.1 * (a * p₁.1 + b * p₂.1) + M.1.2.1 * (a * p₁.2 + b * p₂.2) + M.1.2.2 := by
                rw [hab, one_mul]
        · simp only [evalAff2D, p, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]
          calc a * (M.2.1 * p₁.1 + M.2.2.1 * p₁.2 + M.2.2.2) +
                b * (M.2.1 * p₂.1 + M.2.2.1 * p₂.2 + M.2.2.2)
              = M.2.1 * (a * p₁.1 + b * p₂.1) + M.2.2.1 * (a * p₁.2 + b * p₂.2) +
                  (a + b) * M.2.2.2 := by ring
            _ = M.2.1 * (a * p₁.1 + b * p₂.1) + M.2.2.1 * (a * p₁.2 + b * p₂.2) + M.2.2.2 := by
                rw [hab, one_mul]
      rw [hComb]
      exact Set.mem_image_of_mem F hpC
    have hD_un : ∀ l ∈ lines_G,
        (∀ q ∈ F '' C, dot2D l.1 q ≤ l.2) ∨ (∀ q ∈ F '' C, l.2 ≤ dot2D l.1 q) := by
      intro l hl
      have hl'_mem : pullLine2D M l ∈ lines_GF :=
        List.mem_append.mpr (Or.inr
          (List.mem_flatMap.mpr ⟨S, hS_mem, List.mem_map.mpr ⟨l, hl, rfl⟩⟩))
      rcases hC_un (pullLine2D M l) hl'_mem with hLe | hGe
      · left
        rintro _ ⟨p, hpC, rfl⟩
        have hFp : F p = evalAff2D M p := hEqF p (hCS hpC)
        have hd := hPullDot M l p
        have hp_le := hLe p hpC
        rw [hFp]
        linarith
      · right
        rintro _ ⟨p, hpC, rfl⟩
        have hFp : F p = evalAff2D M p := hEqF p (hCS hpC)
        have hd := hPullDot M l p
        have hp_ge := hGe p hpC
        rw [hFp]
        linarith
    obtain ⟨n00, n01, n10, n11, c0, c1, hEqG⟩ := hLinesG (F '' C) hD_sub hD_conv hD_un
    refine ⟨n00 * M.1.1 + n01 * M.2.1, n00 * M.1.2.1 + n01 * M.2.2.1,
            n10 * M.1.1 + n11 * M.2.1, n10 * M.1.2.1 + n11 * M.2.2.1,
            n00 * M.1.2.2 + n01 * M.2.2.2 + c0, n10 * M.1.2.2 + n11 * M.2.2.2 + c1, ?_⟩
    intro p hpC
    change G (F p) = _
    rw [hEqG (F p) (Set.mem_image_of_mem F hpC), hEqF p (hCS hpC)]
    dsimp only [evalAff2D]
    apply Prod.ext <;> ring

  have hCompHomeo : ∀ Φ₁ Φ₁_inv Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ,
      IsPAHomeoSq4 Φ₁ Φ₁_inv →
      IsPAHomeoSq4 Φ₂ Φ₂_inv →
      IsPAHomeoSq4 (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv) := by
    rintro Φ₁ Φ₁_inv Φ₂ Φ₂_inv
      ⟨hCont₁, hCont₁_inv, hMaps₁, hMaps₁_inv, hLeft₁, hRight₁, hBdry₁,
        ⟨lines₁, hLines₁⟩, ⟨lines₁_inv, hLines₁_inv⟩⟩
      ⟨hCont₂, hCont₂_inv, hMaps₂, hMaps₂_inv, hLeft₂, hRight₂, hBdry₂,
        ⟨lines₂, hLines₂⟩, ⟨lines₂_inv, hLines₂_inv⟩⟩
    refine ⟨hCont₂.comp hCont₁ hMaps₁, hCont₁_inv.comp hCont₂_inv hMaps₂_inv,
      hMaps₂.comp hMaps₁, hMaps₁_inv.comp hMaps₂_inv, ?_, ?_, ?_,
      hCompLines Φ₁ Φ₂ lines₁ lines₂ hMaps₁ hLines₁ hLines₂,
      hCompLines Φ₂_inv Φ₁_inv lines₂_inv lines₁_inv hMaps₂_inv hLines₂_inv hLines₁_inv⟩
    · intro p hp
      change Φ₁_inv (Φ₂_inv (Φ₂ (Φ₁ p))) = p
      rw [hLeft₂ (Φ₁ p) (hMaps₁ hp), hLeft₁ p hp]
    · intro q hq
      change Φ₂ (Φ₁ (Φ₁_inv (Φ₂_inv q))) = q
      rw [hRight₁ (Φ₂_inv q) (hMaps₂_inv hq), hRight₂ q hq]
    · intro p hp hmax
      change Φ₂ (Φ₁ p) = p
      rw [hBdry₁ p hp hmax, hBdry₂ p hp hmax]

  exact ⟨hAffBase, hScale,
    fun f g hf hg => ⟨hAdd f g hf hg, hSub f g hf hg, hMax f g hf hg, hMin f g hf hg⟩,
    hMkHomeo, hCompHomeo⟩


theorem simple_poly2d_two_strict_ears (Q : List (ℝ × ℝ))
    (hSimp : IsSimplePoly2D Q)
    (hn4 : 4 ≤ Q.length) :
    ∃ i₁ i₂ : Fin Q.length,
      i₁.val ≠ i₂.val ∧
      (i₁.val + 1) % Q.length ≠ i₂.val ∧
      (i₂.val + 1) % Q.length ≠ i₁.val ∧
      IsStrictEmptyEarSq4 Q i₁ ∧
      IsStrictEmptyEarSq4 Q i₂ :=
by
  let IsBoundedEar (P : List (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (i : Fin P.length) : Prop :=
    let n := P.length
    let hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    let a := P[(i.val + n - 1) % n]'(Nat.mod_lt _ hn)
    let b := P[i.val]'i.isLt
    let c := P[(i.val + 1) % n]'(Nat.mod_lt _ hn)
    IsStrictEmptyEarSq4 P i ∧ triHull2D (a, b, c) ⊆ D
  let HasTwoBoundedEars (P : List (ℝ × ℝ)) (D : Set (ℝ × ℝ)) : Prop :=
    ∃ i₁ i₂ : Fin P.length,
      i₁.val ≠ i₂.val ∧
      (i₁.val + 1) % P.length ≠ i₂.val ∧
      (i₂.val + 1) % P.length ≠ i₁.val ∧
      IsBoundedEar P D i₁ ∧
      IsBoundedEar P D i₂

  have hGetCongr : ∀ (L : List (ℝ × ℝ)) (k₁ k₂ : ℕ) (h₁ : k₁ < L.length) (h₂ : k₂ < L.length),
      k₁ = k₂ → L[k₁]'h₁ = L[k₂]'h₂ := by
    intro L k₁ k₂ h₁ h₂ hk
    subst hk
    rfl

  have hSegSubTri : ∀ a b c : ℝ × ℝ,
      segment ℝ a b ∪ segment ℝ b c ⊆ triHull2D (a, b, c) := by
    intro a b c
    exact Set.union_subset
      (segment_subset_convexHull (by simp) (by simp))
      (segment_subset_convexHull (by simp) (by simp))

  have hTriHullRot : ∀ a b c : ℝ × ℝ,
      triHull2D (a, b, c) = triHull2D (c, a, b) := by
    intro a b c
    dsimp only [triHull2D]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

  have hDetRot : ∀ a b c : ℝ × ℝ,
      det2D (b - a) (c - a) = det2D (a - c) (b - c) := by
    intro a b c
    dsimp [det2D]
    ring

  have hEdgeSub : ∀ (L : List (ℝ × ℝ)) (k : ℕ) (hk : k < L.length) (k1 : ℕ) (hk1 : k1 < L.length),
      (k + 1) % L.length = k1 →
      segment ℝ (L[k]'hk) (L[k1]'hk1) ⊆ polyEdgeSet2D L := by
    intro L k hk k1 hk1 hmod p hp
    refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
    have heq : L[(k + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = L[k1]'hk1 :=
      hGetCongr L ((k + 1) % L.length) k1 _ _ hmod
    rwa [heq]

  have hMkBoundedEar : ∀ (P : List (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (i : Fin P.length) (a b c : ℝ × ℝ),
      P[(i.val + P.length - 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = a →
      P[i.val]'i.isLt = b →
      P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = c →
      det2D (b - a) (c - a) ≠ 0 →
      triHull2D (a, b, c) ∩ polyEdgeSet2D P = segment ℝ a b ∪ segment ℝ b c →
      triHull2D (a, b, c) ⊆ D →
      IsBoundedEar P D i := by
    intro P D i a b c ha hb hc hdet hinter hsub
    dsimp only [IsBoundedEar, IsStrictEmptyEarSq4]
    rw [ha, hb, hc]
    exact ⟨⟨hdet, hinter⟩, hsub⟩

  have hUnpackBoundedEar : ∀ (P : List (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (i : Fin P.length) (a b c : ℝ × ℝ),
      IsBoundedEar P D i →
      P[(i.val + P.length - 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = a →
      P[i.val]'i.isLt = b →
      P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = c →
      det2D (b - a) (c - a) ≠ 0 ∧
      triHull2D (a, b, c) ∩ polyEdgeSet2D P = segment ℝ a b ∪ segment ℝ b c ∧
      triHull2D (a, b, c) ⊆ D := by
    intro P D i a b c hEar ha hb hc
    dsimp only [IsBoundedEar, IsStrictEmptyEarSq4] at hEar
    rw [ha, hb, hc] at hEar
    exact ⟨hEar.1.1, hEar.1.2, hEar.2⟩

  have hLenRot : ∀ (P : List (ℝ × ℝ)) (u : ℕ), u < P.length → (rotList2D P u).length = P.length := by
    intro P u hu
    simp [rotList2D]
    omega

  have hLenLeft : ∀ (Q' : List (ℝ × ℝ)) (d : ℕ),
      d + 2 ≤ Q'.length → (chordPolyLeft Q' d).length = d + 1 := by
    intro Q' d hd
    simp [chordPolyLeft]
    omega

  have hLenRight : ∀ (Q' : List (ℝ × ℝ)) (d : ℕ),
      d + 2 ≤ Q'.length → (chordPolyRight Q' d).length = Q'.length - d + 1 := by
    intro Q' d hd
    rcases Q' with _ | ⟨x₀, xs⟩
    · simp at hd
    · simp [chordPolyRight]

  have hGetLeft : ∀ (Q' : List (ℝ × ℝ)) (d k : ℕ)
      (hk1 : k < (chordPolyLeft Q' d).length) (hk : k < Q'.length),
      (chordPolyLeft Q' d)[k]'hk1 = Q'[k]'hk := by
    intro Q' d k hk1 _
    simp [chordPolyLeft]

  have hGetRightZero : ∀ (Q' : List (ℝ × ℝ)) (d : ℕ)
      (h0₂ : 0 < (chordPolyRight Q' d).length) (h0 : 0 < Q'.length),
      (chordPolyRight Q' d)[0]'h0₂ = Q'[0]'h0 := by
    intro Q' d h0₂ h0
    rcases Q' with _ | ⟨x₀, xs⟩
    · simp at h0
    · rfl

  have hGetRightPos : ∀ (Q' : List (ℝ × ℝ)) (d t : ℕ)
      (ht1 : 1 ≤ t) (ht2 : t < (chordPolyRight Q' d).length)
      (hdt : d + t - 1 < Q'.length),
      (chordPolyRight Q' d)[t]'ht2 = Q'[d + t - 1]'hdt := by
    intro Q' d t ht1 ht2 hdt
    rcases Q' with _ | ⟨x₀, xs⟩
    · simp [chordPolyRight] at ht2
    · rcases t with _ | t'
      · omega
      · simp only [chordPolyRight, List.getElem_cons_succ, List.getElem_drop]
        exact hGetCongr (x₀ :: xs) (d + t') (d + (t' + 1) - 1) _ _ (by omega)

  have hChordLift :
      ∀ (Q' : List (ℝ × ℝ)) (d : ℕ) (D₁ D₂ : Set (ℝ × ℝ)),
        2 ≤ d → d + 2 ≤ Q'.length →
        let Q₁ := chordPolyLeft Q' d
        let Q₂ := chordPolyRight Q' d
        ∀ (h0 : 0 < Q'.length) (hd : d < Q'.length),
          let q₀ := Q'[0]'h0
          let q_d := Q'[d]'hd
          Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q') →
          polyEdgeSet2D Q₁ ⊆ D₁ →
          polyEdgeSet2D Q₂ ⊆ D₂ →
          D₁ ∩ D₂ = segment ℝ q₀ q_d →
          (Q₁.length = 3 → ∀ (h0₁ : 0 < Q₁.length) (h1₁ : 1 < Q₁.length) (h2₁ : 2 < Q₁.length),
            det2D (Q₁[1]'h1₁ - Q₁[0]'h0₁) (Q₁[2]'h2₁ - Q₁[0]'h0₁) ≠ 0 ∧
            triHull2D (Q₁[0]'h0₁, Q₁[1]'h1₁, Q₁[2]'h2₁) ⊆ D₁) →
          (4 ≤ Q₁.length → HasTwoBoundedEars Q₁ D₁) →
          (Q₂.length = 3 → ∀ (h0₂ : 0 < Q₂.length) (h1₂ : 1 < Q₂.length) (h2₂ : 2 < Q₂.length),
            det2D (Q₂[1]'h1₂ - Q₂[0]'h0₂) (Q₂[2]'h2₂ - Q₂[0]'h0₂) ≠ 0 ∧
            triHull2D (Q₂[0]'h0₂, Q₂[1]'h1₂, Q₂[2]'h2₂) ⊆ D₂) →
          (4 ≤ Q₂.length → HasTwoBoundedEars Q₂ D₂) →
          HasTwoBoundedEars Q' (D₁ ∪ D₂) := by
    intro Q' d D₁ D₂ hd2 hdM Q₁ Q₂ h0 hd q₀ q_d hDisjOpen hEdge1 hEdge2 hInterD hBase1 hStep1 hBase2 hStep2
    have hLen1 : Q₁.length = d + 1 := hLenLeft Q' d hdM
    have hLen1' : (chordPolyLeft Q' d).length = d + 1 := hLen1
    have hLen2 : Q₂.length = Q'.length - d + 1 := hLenRight Q' d hdM
    have hLen2' : (chordPolyRight Q' d).length = Q'.length - d + 1 := hLen2
    have hChordSub1 : segment ℝ q₀ q_d ⊆ polyEdgeSet2D Q₁ := by
      have hd1 : d < Q₁.length := by omega
      have h0₁ : 0 < Q₁.length := by omega
      have hmod : (d + 1) % Q₁.length = 0 := by rw [hLen1, Nat.mod_self]
      have hsub := hEdgeSub Q₁ d hd1 0 h0₁ hmod
      rw [hGetLeft Q' d d hd1 hd, hGetLeft Q' d 0 h0₁ h0] at hsub
      rwa [segment_symm ℝ q₀ q_d]
    have hChordSub2 : segment ℝ q₀ q_d ⊆ polyEdgeSet2D Q₂ := by
      have h0₂ : 0 < Q₂.length := by omega
      have h1₂ : 1 < Q₂.length := by omega
      have hmod : (0 + 1) % Q₂.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hsub := hEdgeSub Q₂ 0 h0₂ 1 h1₂ hmod
      have heq1 : Q₂[1]'h1₂ = q_d := by
        rw [hGetRightPos Q' d 1 (by omega) h1₂ (by omega)]
        exact hGetCongr Q' (d + 1 - 1) d _ _ (by omega)
      rwa [hGetRightZero Q' d h0₂ h0, heq1] at hsub
    have hEdgeLeft : ∀ (j : Fin Q'.length) (p : ℝ × ℝ),
        j.val < d →
        p ∈ segment ℝ (Q'[j.val]'j.isLt)
          (Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
        p ∈ polyEdgeSet2D Q₁ := by
      intro j p hjd hp
      have hj1 : j.val < Q₁.length := by omega
      have hj1_succ : j.val + 1 < Q₁.length := by omega
      have hmodM : (j.val + 1) % Q'.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hmod1 : (j.val + 1) % Q₁.length = j.val + 1 := Nat.mod_eq_of_lt hj1_succ
      have hp' : p ∈ segment ℝ (Q₁[j.val]'hj1) (Q₁[j.val + 1]'hj1_succ) := by
        rw [hGetLeft Q' d j.val hj1 j.isLt,
            hGetLeft Q' d (j.val + 1) hj1_succ (by omega)]
        have heq : Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
            Q'[j.val + 1]'(by omega) := hGetCongr Q' _ _ _ _ hmodM
        rwa [← heq]
      exact hEdgeSub Q₁ j.val hj1 (j.val + 1) hj1_succ hmod1 hp'
    have hEdgeRight : ∀ (j : Fin Q'.length) (p : ℝ × ℝ),
        d ≤ j.val →
        p ∈ segment ℝ (Q'[j.val]'j.isLt)
          (Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
        p ∈ polyEdgeSet2D Q₂ := by
      intro j p hdj hp
      let t := j.val - d + 1
      have ht1 : 1 ≤ t := by omega
      have ht_lt : t < Q₂.length := by omega
      have hQt : Q₂[t]'ht_lt = Q'[j.val]'j.isLt := by
        rw [hGetRightPos Q' d t ht1 ht_lt (by omega)]
        exact hGetCongr Q' (d + t - 1) j.val _ _ (by omega)
      by_cases hj_last : j.val + 1 < Q'.length
      · have ht1_lt : t + 1 < Q₂.length := by omega
        have hmodM : (j.val + 1) % Q'.length = j.val + 1 := Nat.mod_eq_of_lt hj_last
        have hmod2 : (t + 1) % Q₂.length = t + 1 := Nat.mod_eq_of_lt ht1_lt
        have hQt1 : Q₂[t + 1]'ht1_lt = Q'[j.val + 1]'hj_last := by
          rw [hGetRightPos Q' d (t + 1) (by omega) ht1_lt (by omega)]
          exact hGetCongr Q' (d + (t + 1) - 1) (j.val + 1) _ _ (by omega)
        have hp' : p ∈ segment ℝ (Q₂[t]'ht_lt) (Q₂[t + 1]'ht1_lt) := by
          rw [hQt, hQt1]
          have heq : Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              Q'[j.val + 1]'hj_last := hGetCongr Q' _ _ _ _ hmodM
          rwa [← heq]
        exact hEdgeSub Q₂ t ht_lt (t + 1) ht1_lt hmod2 hp'
      · have hj_eq : j.val + 1 = Q'.length := by omega
        have h0₂ : 0 < Q₂.length := by omega
        have hmodM : (j.val + 1) % Q'.length = 0 := by rw [hj_eq, Nat.mod_self]
        have ht_eq : t + 1 = Q₂.length := by omega
        have hmod2 : (t + 1) % Q₂.length = 0 := by rw [ht_eq, Nat.mod_self]
        have hp' : p ∈ segment ℝ (Q₂[t]'ht_lt) (Q₂[0]'h0₂) := by
          rw [hQt, hGetRightZero Q' d h0₂ h0]
          have heq : Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              Q'[0]'h0 := hGetCongr Q' _ _ _ _ hmodM
          rwa [← heq]
        exact hEdgeSub Q₂ t ht_lt 0 h0₂ hmod2 hp'

    have hLeftEar : ∃ k_L : Fin Q'.length,
        1 ≤ k_L.val ∧ k_L.val ≤ d - 1 ∧ IsBoundedEar Q' (D₁ ∪ D₂) k_L := by
      by_cases hd_eq2 : d = 2
      · let k_L : Fin Q'.length := ⟨1, by omega⟩
        refine ⟨k_L, by dsimp [k_L]; omega, by dsimp [k_L]; omega, ?_⟩
        have h1 : 1 < Q'.length := by omega
        have h2 : 2 < Q'.length := by omega
        let a := Q'[0]'h0
        let b := Q'[1]'h1
        let c := Q'[2]'h2
        have ha : Q'[(k_L.val + Q'.length - 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_L.isLt)) = a := by
          refine hGetCongr Q' _ 0 _ _ ?_
          have hsum : k_L.val + Q'.length - 1 = Q'.length := by dsimp [k_L]; omega
          rw [hsum, Nat.mod_self]
        have hb : Q'[k_L.val]'k_L.isLt = b := rfl
        have hc : Q'[(k_L.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_L.isLt)) = c :=
          hGetCongr Q' _ 2 _ _ (Nat.mod_eq_of_lt (by dsimp [k_L]; omega))
        have hLen1_3 : Q₁.length = 3 := by omega
        have h0₁ : 0 < Q₁.length := by omega
        have h1₁ : 1 < Q₁.length := by omega
        have h2₁ : 2 < Q₁.length := by omega
        obtain ⟨hdet1, hsub1⟩ := hBase1 hLen1_3 h0₁ h1₁ h2₁
        rw [hGetLeft Q' d 0 h0₁ h0, hGetLeft Q' d 1 h1₁ h1, hGetLeft Q' d 2 h2₁ h2] at hdet1 hsub1
        refine hMkBoundedEar Q' (D₁ ∪ D₂) k_L a b c ha hb hc hdet1 ?_
          (Set.Subset.trans hsub1 Set.subset_union_left)
        apply Set.Subset.antisymm
        · rintro p ⟨hpT, hpE⟩
          rcases Set.mem_iUnion.mp hpE with ⟨j, hp_seg⟩
          by_cases hj2 : j.val < 2
          · have hj01 : j.val = 0 ∨ j.val = 1 := by omega
            rcases hj01 with hj0 | hj1
            · left
              have heq0 : Q'[j.val]'j.isLt = a := hGetCongr Q' _ _ _ _ hj0
              have heq1 : Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = b :=
                hGetCongr Q' _ 1 _ _ (by rw [hj0]; exact Nat.mod_eq_of_lt (by omega))
              rwa [heq0, heq1] at hp_seg
            · right
              have heq0 : Q'[j.val]'j.isLt = b := hGetCongr Q' _ _ _ _ hj1
              have heq1 : Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = c :=
                hGetCongr Q' _ 2 _ _ (by rw [hj1]; exact Nat.mod_eq_of_lt (by omega))
              rwa [heq0, heq1] at hp_seg
          · have hpQ₂ : p ∈ polyEdgeSet2D Q₂ := hEdgeRight j p (by omega) hp_seg
            have hpChord : p ∈ segment ℝ q₀ q_d := by
              rw [← hInterD]
              exact ⟨hsub1 hpT, hEdge2 hpQ₂⟩
            rw [← insert_endpoints_openSegment ℝ q₀ q_d] at hpChord
            rcases hpChord with rfl | rfl | hpOpen
            · exact Or.inl (left_mem_segment ℝ a b)
            · have hcd : q_d = c := hGetCongr Q' d 2 _ _ hd_eq2
              rw [hcd]
              exact Or.inr (right_mem_segment ℝ b c)
            · exact absurd hpE (Set.disjoint_left.mp hDisjOpen hpOpen)
        · refine Set.subset_inter (hSegSubTri a b c) (Set.union_subset ?_ ?_)
          · exact hEdgeSub Q' 0 h0 1 h1 (Nat.mod_eq_of_lt (by omega))
          · exact hEdgeSub Q' 1 h1 2 h2 (Nat.mod_eq_of_lt (by omega))
      · obtain ⟨r₁, r₂, hr_ne, hr_adj1, hr_adj2, hEar_r1, hEar_r2⟩ := hStep1 (by omega)
        have hPickL : ∃ r : Fin Q₁.length, 1 ≤ r.val ∧ r.val ≤ d - 1 ∧ IsBoundedEar Q₁ D₁ r := by
          by_cases hr1_in : 1 ≤ r₁.val ∧ r₁.val ≤ d - 1
          · exact ⟨r₁, hr1_in.1, hr1_in.2, hEar_r1⟩
          · refine ⟨r₂, ?_, ?_, hEar_r2⟩
            · by_contra hr2_zero
              have hr1_lt : r₁.val < d + 1 := by omega
              have hr2_eq0 : r₂.val = 0 := by omega
              have hr1_eqd : r₁.val = d := by omega
              have hmod : (r₁.val + 1) % Q₁.length = r₂.val := by
                rw [hr1_eqd, hr2_eq0, hLen1, Nat.mod_self]
              exact hr_adj1 hmod
            · by_contra hr2_gt
              have hr1_lt : r₁.val < d + 1 := by omega
              have hr2_lt : r₂.val < d + 1 := by omega
              have hr2_eqd : r₂.val = d := by omega
              have hr1_eq0 : r₁.val = 0 := by omega
              have hmod : (r₂.val + 1) % Q₁.length = r₁.val := by
                rw [hr2_eqd, hr1_eq0, hLen1, Nat.mod_self]
              exact hr_adj2 hmod
        obtain ⟨r, hr_lo, hr_hi, hEar_r⟩ := hPickL
        let k_L : Fin Q'.length := ⟨r.val, by omega⟩
        refine ⟨k_L, hr_lo, hr_hi, ?_⟩
        have hr_prev : r.val - 1 < Q'.length := by omega
        have hr_cur : r.val < Q'.length := by omega
        have hr_next : r.val + 1 < Q'.length := by omega
        let a := Q'[r.val - 1]'hr_prev
        let b := Q'[r.val]'hr_cur
        let c := Q'[r.val + 1]'hr_next
        have ha₁ : Q₁[(r.val + Q₁.length - 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) = a := by
          have hmod : (r.val + Q₁.length - 1) % Q₁.length = r.val - 1 := by
            have hsum : r.val + Q₁.length - 1 = (r.val - 1) + Q₁.length := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hGetCongr Q₁ _ (r.val - 1) _ (by omega) hmod]
          exact hGetLeft Q' d (r.val - 1) (by omega) hr_prev
        have hb₁ : Q₁[r.val]'r.isLt = b := hGetLeft Q' d r.val r.isLt hr_cur
        have hc₁ : Q₁[(r.val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) = c := by
          have hmod : (r.val + 1) % Q₁.length = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hGetCongr Q₁ _ (r.val + 1) _ (by omega) hmod]
          exact hGetLeft Q' d (r.val + 1) (by omega) hr_next
        obtain ⟨hdet, hinter₁, hsub₁⟩ := hUnpackBoundedEar Q₁ D₁ r a b c hEar_r ha₁ hb₁ hc₁
        have ha : Q'[(k_L.val + Q'.length - 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_L.isLt)) = a := by
          refine hGetCongr Q' _ (r.val - 1) _ _ ?_
          have hsum : k_L.val + Q'.length - 1 = (r.val - 1) + Q'.length := by dsimp [k_L]; omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr_prev]
        have hb : Q'[k_L.val]'k_L.isLt = b := rfl
        have hc : Q'[(k_L.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_L.isLt)) = c :=
          hGetCongr Q' _ (r.val + 1) _ _ (Nat.mod_eq_of_lt hr_next)
        refine hMkBoundedEar Q' (D₁ ∪ D₂) k_L a b c ha hb hc hdet ?_
          (Set.Subset.trans hsub₁ Set.subset_union_left)
        apply Set.Subset.antisymm
        · rintro p ⟨hpT, hpE⟩
          have hpQ₁ : p ∈ polyEdgeSet2D Q₁ := by
            rcases Set.mem_iUnion.mp hpE with ⟨j, hp_seg⟩
            by_cases hjd : j.val < d
            · exact hEdgeLeft j p hjd hp_seg
            · have hpQ₂ : p ∈ polyEdgeSet2D Q₂ := hEdgeRight j p (by omega) hp_seg
              have hpChord : p ∈ segment ℝ q₀ q_d := by
                rw [← hInterD]
                exact ⟨hsub₁ hpT, hEdge2 hpQ₂⟩
              exact hChordSub1 hpChord
          rw [← hinter₁]
          exact ⟨hpT, hpQ₁⟩
        · refine Set.subset_inter (hSegSubTri a b c) (Set.union_subset ?_ ?_)
          · refine hEdgeSub Q' (r.val - 1) hr_prev r.val hr_cur ?_
            have hsum : r.val - 1 + 1 = r.val := by omega
            rw [hsum, Nat.mod_eq_of_lt hr_cur]
          · exact hEdgeSub Q' r.val hr_cur (r.val + 1) hr_next (Nat.mod_eq_of_lt hr_next)

    have hRightEar : ∃ k_R : Fin Q'.length,
        d + 1 ≤ k_R.val ∧ k_R.val ≤ Q'.length - 1 ∧ IsBoundedEar Q' (D₁ ∪ D₂) k_R := by
      by_cases hd_last : d + 2 = Q'.length
      · let k_R : Fin Q'.length := ⟨Q'.length - 1, by omega⟩
        refine ⟨k_R, by dsimp [k_R]; omega, by dsimp [k_R]; omega, ?_⟩
        have hm1 : Q'.length - 1 < Q'.length := by omega
        let a_R := Q'[d]'hd
        let b_R := Q'[Q'.length - 1]'hm1
        let c_R := Q'[0]'h0
        have ha : Q'[(k_R.val + Q'.length - 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_R.isLt)) = a_R := by
          refine hGetCongr Q' _ d _ _ ?_
          have hsum : k_R.val + Q'.length - 1 = d + Q'.length := by dsimp [k_R]; omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
        have hb : Q'[k_R.val]'k_R.isLt = b_R := rfl
        have hc : Q'[(k_R.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_R.isLt)) = c_R := by
          refine hGetCongr Q' _ 0 _ _ ?_
          have hsum : k_R.val + 1 = Q'.length := by dsimp [k_R]; omega
          rw [hsum, Nat.mod_self]
        have hLen2_3 : Q₂.length = 3 := by omega
        have h0₂ : 0 < Q₂.length := by omega
        have h1₂ : 1 < Q₂.length := by omega
        have h2₂ : 2 < Q₂.length := by omega
        obtain ⟨hdet2, hsub2⟩ := hBase2 hLen2_3 h0₂ h1₂ h2₂
        have hQ2_0 : Q₂[0]'h0₂ = c_R := hGetRightZero Q' d h0₂ h0
        have hQ2_1 : Q₂[1]'h1₂ = a_R := by
          rw [hGetRightPos Q' d 1 (by omega) h1₂ (by omega)]
          exact hGetCongr Q' (d + 1 - 1) d _ _ (by omega)
        have hQ2_2 : Q₂[2]'h2₂ = b_R := by
          rw [hGetRightPos Q' d 2 (by omega) h2₂ (by omega)]
          exact hGetCongr Q' (d + 2 - 1) (Q'.length - 1) _ _ (by omega)
        rw [hQ2_0, hQ2_1, hQ2_2] at hdet2 hsub2
        have hdetR : det2D (b_R - a_R) (c_R - a_R) ≠ 0 := by
          rw [hDetRot a_R b_R c_R]
          exact hdet2
        have hsubR : triHull2D (a_R, b_R, c_R) ⊆ D₂ := by
          rw [hTriHullRot a_R b_R c_R]
          exact hsub2
        refine hMkBoundedEar Q' (D₁ ∪ D₂) k_R a_R b_R c_R ha hb hc hdetR ?_
          (Set.Subset.trans hsubR Set.subset_union_right)
        apply Set.Subset.antisymm
        · rintro p ⟨hpT, hpE⟩
          rcases Set.mem_iUnion.mp hpE with ⟨j, hp_seg⟩
          by_cases hdj : d ≤ j.val
          · have hjd_cases : j.val = d ∨ j.val = Q'.length - 1 := by omega
            rcases hjd_cases with hjd0 | hjd1
            · left
              have heq0 : Q'[j.val]'j.isLt = a_R := hGetCongr Q' _ _ _ _ hjd0
              have heq1 : Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = b_R := by
                refine hGetCongr Q' _ (Q'.length - 1) _ _ ?_
                have h1 : j.val + 1 = Q'.length - 1 := by omega
                rw [h1, Nat.mod_eq_of_lt hm1]
              rwa [heq0, heq1] at hp_seg
            · right
              have heq0 : Q'[j.val]'j.isLt = b_R := hGetCongr Q' _ _ _ _ hjd1
              have heq1 : Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = c_R := by
                refine hGetCongr Q' _ 0 _ _ ?_
                have h1 : j.val + 1 = Q'.length := by omega
                rw [h1, Nat.mod_self]
              rwa [heq0, heq1] at hp_seg
          · have hpQ₁ : p ∈ polyEdgeSet2D Q₁ := hEdgeLeft j p (by omega) hp_seg
            have hpChord : p ∈ segment ℝ q₀ q_d := by
              rw [← hInterD]
              exact ⟨hEdge1 hpQ₁, hsubR hpT⟩
            rw [← insert_endpoints_openSegment ℝ q₀ q_d] at hpChord
            rcases hpChord with rfl | rfl | hpOpen
            · exact Or.inr (right_mem_segment ℝ b_R c_R)
            · exact Or.inl (left_mem_segment ℝ a_R b_R)
            · exact absurd hpE (Set.disjoint_left.mp hDisjOpen hpOpen)
        · refine Set.subset_inter (hSegSubTri a_R b_R c_R) (Set.union_subset ?_ ?_)
          · refine hEdgeSub Q' d hd (Q'.length - 1) hm1 ?_
            have h1 : d + 1 = Q'.length - 1 := by omega
            rw [h1, Nat.mod_eq_of_lt hm1]
          · refine hEdgeSub Q' (Q'.length - 1) hm1 0 h0 ?_
            have h1 : Q'.length - 1 + 1 = Q'.length := by omega
            rw [h1, Nat.mod_self]
      · obtain ⟨s₁, s₂, hs_ne, hs_adj1, hs_adj2, hEar_s1, hEar_s2⟩ := hStep2 (by omega)
        have hPickR : ∃ s : Fin Q₂.length, 2 ≤ s.val ∧ s.val ≤ Q'.length - d ∧ IsBoundedEar Q₂ D₂ s := by
          by_cases hs1_ge2 : 2 ≤ s₁.val
          · exact ⟨s₁, hs1_ge2, by omega, hEar_s1⟩
          · refine ⟨s₂, ?_, by omega, hEar_s2⟩
            by_contra hs2_lt2
            have hs1_01 : s₁.val = 0 ∨ s₁.val = 1 := by omega
            have hs2_01 : s₂.val = 0 ∨ s₂.val = 1 := by omega
            rcases hs1_01 with hs1_0 | hs1_1
            · have hs2_1 : s₂.val = 1 := by omega
              have hmod : (s₁.val + 1) % Q₂.length = s₂.val := by
                rw [hs1_0, hs2_1]
                exact Nat.mod_eq_of_lt (by omega)
              exact hs_adj1 hmod
            · have hs2_0 : s₂.val = 0 := by omega
              have hmod : (s₂.val + 1) % Q₂.length = s₁.val := by
                rw [hs2_0, hs1_1]
                exact Nat.mod_eq_of_lt (by omega)
              exact hs_adj2 hmod
        obtain ⟨s, hs_lo, hs_hi, hEar_s⟩ := hPickR
        let k_R : Fin Q'.length := ⟨d + s.val - 1, by omega⟩
        refine ⟨k_R, by dsimp [k_R]; omega, by dsimp [k_R]; omega, ?_⟩
        have hkR_prev : k_R.val - 1 < Q'.length := by dsimp [k_R]; omega
        let a_R := Q'[k_R.val - 1]'hkR_prev
        let b_R := Q'[k_R.val]'k_R.isLt
        let c_R := Q'[(k_R.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_R.isLt))
        have ha₂ : Q₂[(s.val + Q₂.length - 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) = a_R := by
          have hmod2 : (s.val + Q₂.length - 1) % Q₂.length = s.val - 1 := by
            have hsum : s.val + Q₂.length - 1 = (s.val - 1) + Q₂.length := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hGetCongr Q₂ _ (s.val - 1) _ (by omega) hmod2]
          rw [hGetRightPos Q' d (s.val - 1) (by omega) (by omega) (by omega)]
          exact hGetCongr Q' (d + (s.val - 1) - 1) (k_R.val - 1) _ _ (by dsimp [k_R]; omega)
        have hb₂ : Q₂[s.val]'s.isLt = b_R :=
          hGetRightPos Q' d s.val (by omega) s.isLt k_R.isLt
        have hc₂ : Q₂[(s.val + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) = c_R := by
          by_cases hs_last : s.val < Q'.length - d
          · have hmod2 : (s.val + 1) % Q₂.length = s.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hmodM : (k_R.val + 1) % Q'.length = d + s.val := by
              have h1 : k_R.val + 1 = d + s.val := by dsimp [k_R]; omega
              rw [h1, Nat.mod_eq_of_lt (by omega)]
            rw [hGetCongr Q₂ _ (s.val + 1) _ (by omega) hmod2]
            rw [hGetRightPos Q' d (s.val + 1) (by omega) (by omega) (by omega)]
            exact hGetCongr Q' (d + (s.val + 1) - 1) ((k_R.val + 1) % Q'.length) _ _ (by omega)
          · have hs_eq : s.val + 1 = Q₂.length := by omega
            have hmod2 : (s.val + 1) % Q₂.length = 0 := by rw [hs_eq, Nat.mod_self]
            have hkR_eq : k_R.val + 1 = Q'.length := by dsimp [k_R]; omega
            have hmodM : (k_R.val + 1) % Q'.length = 0 := by rw [hkR_eq, Nat.mod_self]
            rw [hGetCongr Q₂ _ 0 _ (by omega) hmod2, hGetRightZero Q' d (by omega) h0]
            exact hGetCongr Q' 0 ((k_R.val + 1) % Q'.length) _ _ hmodM.symm
        obtain ⟨hdet, hinter₂, hsub₂⟩ := hUnpackBoundedEar Q₂ D₂ s a_R b_R c_R hEar_s ha₂ hb₂ hc₂
        have ha : Q'[(k_R.val + Q'.length - 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_R.isLt)) = a_R := by
          refine hGetCongr Q' _ (k_R.val - 1) _ _ ?_
          have hsum : k_R.val + Q'.length - 1 = (k_R.val - 1) + Q'.length := by dsimp [k_R]; omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hkR_prev]
        have hb : Q'[k_R.val]'k_R.isLt = b_R := rfl
        have hc : Q'[(k_R.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_R.isLt)) = c_R := rfl
        refine hMkBoundedEar Q' (D₁ ∪ D₂) k_R a_R b_R c_R ha hb hc hdet ?_
          (Set.Subset.trans hsub₂ Set.subset_union_right)
        apply Set.Subset.antisymm
        · rintro p ⟨hpT, hpE⟩
          have hpQ₂ : p ∈ polyEdgeSet2D Q₂ := by
            rcases Set.mem_iUnion.mp hpE with ⟨j, hp_seg⟩
            by_cases hdj : d ≤ j.val
            · exact hEdgeRight j p hdj hp_seg
            · have hpQ₁ : p ∈ polyEdgeSet2D Q₁ := hEdgeLeft j p (by omega) hp_seg
              have hpChord : p ∈ segment ℝ q₀ q_d := by
                rw [← hInterD]
                exact ⟨hEdge1 hpQ₁, hsub₂ hpT⟩
              exact hChordSub2 hpChord
          rw [← hinter₂]
          exact ⟨hpT, hpQ₂⟩
        · refine Set.subset_inter (hSegSubTri a_R b_R c_R) (Set.union_subset ?_ ?_)
          · refine hEdgeSub Q' (k_R.val - 1) hkR_prev k_R.val k_R.isLt ?_
            have hsum : k_R.val - 1 + 1 = k_R.val := by dsimp [k_R]; omega
            rw [hsum, Nat.mod_eq_of_lt k_R.isLt]
          · exact hEdgeSub Q' k_R.val k_R.isLt ((k_R.val + 1) % Q'.length)
              (Nat.mod_lt _ (Nat.zero_lt_of_lt k_R.isLt)) rfl

    obtain ⟨k_L, hkL_lo, hkL_hi, hEarL⟩ := hLeftEar
    obtain ⟨k_R, hkR_lo, hkR_hi, hEarR⟩ := hRightEar
    refine ⟨k_L, k_R, by omega, ?_, ?_, hEarL, hEarR⟩
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · by_cases hkR_lt : k_R.val + 1 < Q'.length
      · rw [Nat.mod_eq_of_lt hkR_lt]
        omega
      · have hkR_eq : k_R.val + 1 = Q'.length := by omega
        rw [hkR_eq, Nat.mod_self]
        omega

  have hRotPullback :
      ∀ (P : List (ℝ × ℝ)) (u : ℕ) (D : Set (ℝ × ℝ)),
        4 ≤ P.length → u < P.length →
        HasTwoBoundedEars (rotList2D P u) D →
        HasTwoBoundedEars P D := by
    intro P u D h4 hu hEarsRot
    have hM_pos : 0 < P.length := by omega
    have hLenQ' : (rotList2D P u).length = P.length := hLenRot P u hu
    have hModLen : ∀ x : ℕ, x % (rotList2D P u).length = x % P.length :=
      fun x => by rw [hLenQ']
    have hPrevLen : ∀ x : ℕ,
        (x + (rotList2D P u).length - 1) % (rotList2D P u).length =
          (x + P.length - 1) % P.length :=
      fun x => by rw [hLenQ']
    have hMod2 : ∀ x : ℕ, x < 2 * P.length → x % P.length = if x < P.length then x else x - P.length := by
      intro x hx2
      split_ifs with hx
      · exact Nat.mod_eq_of_lt hx
      · calc x % P.length = (x - P.length + P.length) % P.length := by congr 1; omega
          _ = (x - P.length) % P.length := Nat.add_mod_right (x - P.length) P.length
          _ = x - P.length := Nat.mod_eq_of_lt (by omega)
    have hRotGet : ∀ (m : ℕ) (hm : m < (rotList2D P u).length),
        (rotList2D P u)[m]'hm = P[(u + m) % P.length]'(Nat.mod_lt _ hM_pos) := by
      intro m hm
      have hmM : m < P.length := Nat.lt_of_lt_of_eq hm hLenQ'
      have hm_app : m < (P.drop u ++ P.take u).length := hm
      change (P.drop u ++ P.take u)[m]'hm_app = P[(u + m) % P.length]'(Nat.mod_lt _ hM_pos)
      by_cases hm_drop : m < (P.drop u).length
      · rw [List.getElem_append_left hm_drop, List.getElem_drop]
        have hum_lt : u + m < P.length := by simp [List.length_drop] at hm_drop; omega
        exact hGetCongr P (u + m) ((u + m) % P.length) _ _ (Nat.mod_eq_of_lt hum_lt).symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hm_drop), List.getElem_take]
        have hum_ge : P.length ≤ u + m := by simp [List.length_drop] at hm_drop; omega
        refine hGetCongr P (m - (P.drop u).length) ((u + m) % P.length) _ _ ?_
        rw [hMod2 (u + m) (by omega), ite_eq_right (by omega)]
        simp [List.length_drop]
        omega
    have hShiftNext : ∀ m < P.length,
        ((u + m) % P.length + 1) % P.length = (u + (m + 1) % P.length) % P.length := by
      intro m hm
      have h1 : (u + m) % P.length < P.length := Nat.mod_lt _ hM_pos
      have h2 : (m + 1) % P.length < P.length := Nat.mod_lt _ hM_pos
      rw [hMod2 ((u + m) % P.length + 1) (by omega), hMod2 (u + (m + 1) % P.length) (by omega)]
      rw [hMod2 (u + m) (by omega), hMod2 (m + 1) (by omega)]
      split_ifs <;> omega
    have hShiftPrev : ∀ m < P.length,
        ((u + m) % P.length + P.length - 1) % P.length =
          (u + (m + P.length - 1) % P.length) % P.length := by
      intro m hm
      have h1 : (u + m) % P.length < P.length := Nat.mod_lt _ hM_pos
      have h2 : (m + P.length - 1) % P.length < P.length := Nat.mod_lt _ hM_pos
      rw [hMod2 ((u + m) % P.length + P.length - 1) (by omega),
          hMod2 (u + (m + P.length - 1) % P.length) (by omega)]
      rw [hMod2 (u + m) (by omega), hMod2 (m + P.length - 1) (by omega)]
      split_ifs <;> omega
    have hShiftInj : ∀ m₁ m₂ : ℕ, m₁ < P.length → m₂ < P.length →
        (u + m₁) % P.length = (u + m₂) % P.length → m₁ = m₂ := by
      intro m₁ m₂ hm₁ hm₂ heq
      rw [hMod2 (u + m₁) (by omega), hMod2 (u + m₂) (by omega)] at heq
      split_ifs at heq <;> omega
    have hShiftSurj : ∀ i < P.length, (u + (i + P.length - u) % P.length) % P.length = i := by
      intro i hi
      have h1 : (i + P.length - u) % P.length < P.length := Nat.mod_lt _ hM_pos
      rw [hMod2 (u + (i + P.length - u) % P.length) (by omega),
          hMod2 (i + P.length - u) (by omega)]
      split_ifs <;> omega
    have hEdgeEq : polyEdgeSet2D (rotList2D P u) = polyEdgeSet2D P := by
      apply Set.Subset.antisymm
      · intro p hp
        rcases Set.mem_iUnion.mp hp with ⟨m, hp_seg⟩
        have hmM : m.val < P.length := Nat.lt_of_lt_of_eq m.isLt hLenQ'
        let idx : ℕ := (u + m.val) % P.length
        have hidx_lt : idx < P.length := Nat.mod_lt _ hM_pos
        have hm1_lt : (m.val + 1) % (rotList2D P u).length < (rotList2D P u).length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)
        have h0eq : (rotList2D P u)[m.val]'m.isLt = P[idx]'hidx_lt := hRotGet m.val m.isLt
        have h1eq : (rotList2D P u)[(m.val + 1) % (rotList2D P u).length]'hm1_lt =
            P[(idx + 1) % P.length]'(Nat.mod_lt _ hM_pos) := by
          rw [hRotGet _ hm1_lt]
          refine hGetCongr P _ _ _ _ ?_
          rw [hModLen (m.val + 1)]
          exact (hShiftNext m.val hmM).symm
        rw [h0eq, h1eq] at hp_seg
        exact Set.mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, hp_seg⟩
      · intro p hp
        rcases Set.mem_iUnion.mp hp with ⟨i, hp_seg⟩
        let m : ℕ := (i.val + P.length - u) % P.length
        have hm_ltM : m < P.length := Nat.mod_lt _ hM_pos
        have hm_ltQ' : m < (rotList2D P u).length := by omega
        have hm1_ltQ' : (m + 1) % (rotList2D P u).length < (rotList2D P u).length :=
          Nat.mod_lt _ (by omega)
        have h0eq : P[i.val]'i.isLt = (rotList2D P u)[m]'hm_ltQ' := by
          rw [hRotGet m hm_ltQ']
          exact hGetCongr P i.val ((u + m) % P.length) _ _ (hShiftSurj i.val i.isLt).symm
        have h1eq : P[(i.val + 1) % P.length]'(Nat.mod_lt _ hM_pos) =
            (rotList2D P u)[(m + 1) % (rotList2D P u).length]'hm1_ltQ' := by
          rw [hRotGet _ hm1_ltQ']
          refine hGetCongr P _ _ _ _ ?_
          rw [hModLen (m + 1), ← hShiftNext m hm_ltM, hShiftSurj i.val i.isLt]
        rw [h0eq, h1eq] at hp_seg
        exact Set.mem_iUnion.mpr ⟨⟨m, hm_ltQ'⟩, hp_seg⟩
    have hTransEar : ∀ k : Fin (rotList2D P u).length,
        IsBoundedEar (rotList2D P u) D k →
        IsBoundedEar P D ⟨(u + k.val) % P.length, Nat.mod_lt _ hM_pos⟩ := by
      intro k hEar_k
      have hkM : k.val < P.length := Nat.lt_of_lt_of_eq k.isLt hLenQ'
      let i : Fin P.length := ⟨(u + k.val) % P.length, Nat.mod_lt _ hM_pos⟩
      let a := (rotList2D P u)[(k.val + (rotList2D P u).length - 1) % (rotList2D P u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let b := (rotList2D P u)[k.val]'k.isLt
      let c := (rotList2D P u)[(k.val + 1) % (rotList2D P u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      obtain ⟨hdet, hinter, hsub⟩ := hUnpackBoundedEar (rotList2D P u) D k a b c hEar_k rfl rfl rfl
      have ha : P[(i.val + P.length - 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = a := by
        dsimp only [a]
        rw [hRotGet _ (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
        refine hGetCongr P _ _ _ _ ?_
        dsimp only [i]
        rw [hPrevLen k.val]
        exact hShiftPrev k.val hkM
      have hb : P[i.val]'i.isLt = b := (hRotGet k.val k.isLt).symm
      have hc : P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = c := by
        dsimp only [c]
        rw [hRotGet _ (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
        refine hGetCongr P _ _ _ _ ?_
        dsimp only [i]
        rw [hModLen (k.val + 1)]
        exact hShiftNext k.val hkM
      rw [hEdgeEq] at hinter
      exact hMkBoundedEar P D i a b c ha hb hc hdet hinter hsub
    obtain ⟨k₁, k₂, hk_ne, hk_adj1, hk_adj2, hEar1, hEar2⟩ := hEarsRot
    have hk1M : k₁.val < P.length := Nat.lt_of_lt_of_eq k₁.isLt hLenQ'
    have hk2M : k₂.val < P.length := Nat.lt_of_lt_of_eq k₂.isLt hLenQ'
    let i₁ : Fin P.length := ⟨(u + k₁.val) % P.length, Nat.mod_lt _ hM_pos⟩
    let i₂ : Fin P.length := ⟨(u + k₂.val) % P.length, Nat.mod_lt _ hM_pos⟩
    refine ⟨i₁, i₂, ?_, ?_, ?_, hTransEar k₁ hEar1, hTransEar k₂ hEar2⟩
    · intro heq
      exact hk_ne (hShiftInj k₁.val k₂.val hk1M hk2M heq)
    · intro heq
      dsimp only [i₁, i₂] at heq
      rw [hShiftNext k₁.val hk1M] at heq
      have hk_eq := hShiftInj ((k₁.val + 1) % P.length) k₂.val (Nat.mod_lt _ hM_pos) hk2M heq
      rw [hModLen (k₁.val + 1)] at hk_adj1
      exact hk_adj1 hk_eq
    · intro heq
      dsimp only [i₁, i₂] at heq
      rw [hShiftNext k₂.val hk2M] at heq
      have hk_eq := hShiftInj ((k₂.val + 1) % P.length) k₁.val (Nat.mod_lt _ hM_pos) hk1M heq
      rw [hModLen (k₂.val + 1)] at hk_adj2
      exact hk_adj2 hk_eq

  let hWind : WindingEngineSpec := w_ray_engine_and_triangle
  let hMergePkg := base_merge_and_rotate_poly_triangulation hWind

  have hInd : ∀ M : ℕ, ∀ P : List (ℝ × ℝ),
      P.length = M →
      IsSimplePoly2D P →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData P ε tris ∧
        (P.length = 3 → ∀ (h0 : 0 < P.length) (h1 : 1 < P.length) (h2 : 2 < P.length),
          det2D (P[1]'h1 - P[0]'h0) (P[2]'h2 - P[0]'h0) ≠ 0 ∧
          triHull2D (P[0]'h0, P[1]'h1, P[2]'h2) ⊆ ⋃ t ∈ tris, triHull2D t) ∧
        (4 ≤ P.length → HasTwoBoundedEars P (⋃ t ∈ tris, triHull2D t)) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro P hlen hSimpP
      by_cases h4 : 4 ≤ P.length
      · obtain ⟨u, d, ε, hu, hd2, hdP, hε, hSplit⟩ :=
          meisters_rotated_head_chord_split hWind P hSimpP h4
        let Q' := rotList2D P u
        let Q₁ := chordPolyLeft Q' d
        let Q₂ := chordPolyRight Q' d
        have hLenQ' : Q'.length = P.length := hLenRot P u hu
        have hdQ' : d + 2 ≤ Q'.length := by omega
        have h0 : 0 < Q'.length := by omega
        have hd : d < Q'.length := by omega
        obtain ⟨hSimpQ', hSimpQ₁, hSimpQ₂, hChordSpec⟩ := hSplit
        obtain ⟨hDisj, hwChord, ⟨x₁, hx₁_not, hwx₁⟩, ⟨x₂, hx₂_not, hwx₂⟩, hSep₁, hSep₂⟩ :=
          hChordSpec h0 hd
        have hLenQ₁ : Q₁.length = d + 1 := hLenLeft Q' d hdQ'
        have hLenQ₂ : Q₂.length = M - d + 1 := by
          rw [hLenRight Q' d hdQ', hLenQ', hlen]
        obtain ⟨ε₁, tris₁, hPT₁, hBase₁, hStep₁⟩ :=
          ih (d + 1) (by omega) Q₁ hLenQ₁ hSimpQ₁
        obtain ⟨ε₂, tris₂, hPT₂, hBase₂, hStep₂⟩ :=
          ih (M - d + 1) (by omega) Q₂ hLenQ₂ hSimpQ₂
        have hε₁ : ε₁ = ε := by
          have hDich := (hPT₁.2.2.2.2.1 x₁ hx₁_not).2
          rw [show wRay Q₁ x₁ = ε from hwx₁] at hDich
          rcases hDich with h0_ε | heq_ε
          · rcases hε with rfl | rfl <;> norm_num at h0_ε
          · exact heq_ε.symm
        have hε₂ : ε₂ = ε := by
          have hDich := (hPT₂.2.2.2.2.1 x₂ hx₂_not).2
          rw [show wRay Q₂ x₂ = ε from hwx₂] at hDich
          rcases hDich with h0_ε | heq_ε
          · rcases hε with rfl | rfl <;> norm_num at h0_ε
          · exact heq_ε.symm
        rw [hε₁] at hPT₁
        rw [hε₂] at hPT₂
        obtain ⟨hPT', hInterD⟩ :=
          hMergePkg.2.1 Q' d ε tris₁ tris₂ hd2 hdQ' hε hSimpQ' hSimpQ₁ hSimpQ₂
            h0 hd hDisj hwChord hSep₁ hSep₂ hPT₁ hPT₂
        have hPT_P : PolyTriangulationData P ε (tris₁ ++ tris₂) :=
          hMergePkg.2.2 P u hSimpP.1 hu ε (tris₁ ++ tris₂) hPT'
        have hUnionD :
            (⋃ t ∈ tris₁ ++ tris₂, triHull2D t) =
              (⋃ t ∈ tris₁, triHull2D t) ∪ (⋃ t ∈ tris₂, triHull2D t) := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union, List.mem_append]
          constructor
          · rintro ⟨t, ht1 | ht2, hx⟩
            · exact Or.inl ⟨t, ht1, hx⟩
            · exact Or.inr ⟨t, ht2, hx⟩
          · rintro (⟨t, ht1, hx⟩ | ⟨t, ht2, hx⟩)
            · exact ⟨t, Or.inl ht1, hx⟩
            · exact ⟨t, Or.inr ht2, hx⟩
        have hEarsQ' : HasTwoBoundedEars Q' ((⋃ t ∈ tris₁, triHull2D t) ∪ (⋃ t ∈ tris₂, triHull2D t)) :=
          hChordLift Q' d (⋃ t ∈ tris₁, triHull2D t) (⋃ t ∈ tris₂, triHull2D t)
            hd2 hdQ' h0 hd hDisj hPT₁.2.2.2.1 hPT₂.2.2.2.1 hInterD
            hBase₁ hStep₁ hBase₂ hStep₂
        rw [← hUnionD] at hEarsQ'
        have hEarsP : HasTwoBoundedEars P (⋃ t ∈ tris₁ ++ tris₂, triHull2D t) :=
          hRotPullback P u (⋃ t ∈ tris₁ ++ tris₂, triHull2D t) h4 hu hEarsQ'
        refine ⟨ε, tris₁ ++ tris₂, hPT_P, ?_, fun _ => hEarsP⟩
        intro h3
        omega
      · have h3 : P.length = 3 := by
          have hge3 : 3 ≤ P.length := hSimpP.1
          omega
        obtain ⟨ε, hPT⟩ := hMergePkg.1 P h3 hSimpP
        let t₀ := (P[0]'(by omega), P[1]'(by omega), P[2]'(by omega))
        refine ⟨ε, [t₀], hPT, ?_, ?_⟩
        · intro _ h0 h1 h2
          have ht₀_mem : (P[0]'h0, P[1]'h1, P[2]'h2) ∈ [t₀] := List.mem_singleton.mpr rfl
          have hpos := (hPT.2.1 (P[0]'h0, P[1]'h1, P[2]'h2) ht₀_mem).2.2.2
          dsimp only at hpos
          refine ⟨?_, ?_⟩
          · intro hdet0
            rw [hdet0, mul_zero] at hpos
            linarith
          · intro x hx
            exact Set.mem_iUnion₂.mpr ⟨(P[0]'h0, P[1]'h1, P[2]'h2), ht₀_mem, hx⟩
        · intro h4'
          omega

  obtain ⟨_, _, _, _, hTwoEars⟩ := hInd Q.length Q rfl hSimp
  obtain ⟨i₁, i₂, hne, hadj1, hadj2, ⟨hEar₁, _⟩, ⟨hEar₂, _⟩⟩ := hTwoEars hn4
  exact ⟨i₁, i₂, hne, hadj1, hadj2, hEar₁, hEar₂⟩


theorem strict_ear_diamond_push_sq4 (hToolkit : PASq4LatticeToolkit)
    (Q : List (ℝ × ℝ)) (i : Fin Q.length)
    (hSimp : IsSimplePoly2D Q)
    (hn4 : 4 ≤ Q.length)
    (hInSq : ∀ q ∈ Q, |q.1| < 4 ∧ |q.2| < 4)
    (hEar : IsStrictEmptyEarSq4 Q i) :
    let Q' := Q.eraseIdx i.val
    IsSimplePoly2D Q' ∧
    (∀ q ∈ Q', |q.1| < 4 ∧ |q.2| < 4) ∧
    ∃ ψ ψ_inv : ℝ × ℝ → ℝ × ℝ,
      IsPAHomeoSq4 ψ ψ_inv ∧
      ψ '' polyEdgeSet2D Q = polyEdgeSet2D Q' :=
by
  
  
  
  let n : ℕ := Q.length
  have hi_lt : i.val < n := i.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt hi_lt
  let Q' : List (ℝ × ℝ) := Q.eraseIdx i.val
  let m : ℕ := Q'.length
  have hm_add : m + 1 = n := List.length_eraseIdx_add_one hi_lt
  have hm_pos : 0 < m := by omega
  have hm3 : 3 ≤ m := by omega
  have hInSq' : ∀ q ∈ Q', |q.1| < 4 ∧ |q.2| < 4 :=
    fun q hq => hInSq q (List.mem_of_mem_eraseIdx hq)
  have hGetEq : ∀ {L : List (ℝ × ℝ)} {u v : ℕ} (hu : u < L.length) (hv : v < L.length),
      u = v → L[u]'hu = L[v]'hv := by
    rintro L u _ hu _ rfl; rfl
  have hModSub : ∀ {x M : ℕ}, M ≤ x → x < 2 * M → x % M = x - M := by
    intro x M hle hlt
    calc x % M = (M + (x - M)) % M := congrArg (· % M) (by omega)
      _ = (x - M) % M := Nat.add_mod_left M (x - M)
      _ = x - M := Nat.mod_eq_of_lt (by omega)
  have hSuccMod : ∀ {x M : ℕ}, x < M → (x + 1) % M = if x + 1 < M then x + 1 else 0 := by
    intro x M hx
    split_ifs with h1
    · exact Nat.mod_eq_of_lt h1
    · rw [show x + 1 = M by omega, Nat.mod_self]
  have hSuccInj : ∀ {x y M : ℕ}, x < M → y < M → (x + 1) % M = (y + 1) % M → x = y := by
    intro x y M hx hy hEq
    rw [hSuccMod hx, hSuccMod hy] at hEq
    split_ifs at hEq <;> omega
  have hAdd2Mod : ∀ {x M : ℕ}, (x + 2) % M = ((x + 1) % M + 1) % M := by
    intro x M
    calc (x + 2) % M = ((x + 1) + 1) % M := congrArg (· % M) (by omega)
      _ = ((x + 1) % M + 1) % M := (Nat.mod_add_mod (x + 1) M 1).symm
  let j_prev : ℕ := (i.val + n - 2) % n
  let j_ab : ℕ := (i.val + n - 1) % n
  let j_next : ℕ := (i.val + 1) % n
  let j_next2 : ℕ := (i.val + 2) % n
  have hj_prev_lt : j_prev < n := Nat.mod_lt _ hn
  have hj_ab_lt : j_ab < n := Nat.mod_lt _ hn
  have hj_next_lt : j_next < n := Nat.mod_lt _ hn
  have hj_next2_lt : j_next2 < n := Nat.mod_lt _ hn
  have hj_prev_val : j_prev = if i.val < 2 then i.val + n - 2 else i.val - 2 := by
    dsimp only [j_prev]
    split_ifs with h2
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [hModSub (by omega) (by omega)]; omega
  have hj_ab_val : j_ab = if i.val = 0 then n - 1 else i.val - 1 := by
    dsimp only [j_ab]
    split_ifs with h0
    · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    · rw [hModSub (by omega) (by omega)]; omega
  have hj_next_val : j_next = if i.val + 1 < n then i.val + 1 else 0 := hSuccMod hi_lt
  have hj_next2_val : j_next2 = if i.val + 2 < n then i.val + 2 else i.val + 2 - n := by
    dsimp only [j_next2]
    split_ifs with h2
    · exact Nat.mod_eq_of_lt h2
    · exact hModSub (by omega) (by omega)
  have hSucc_prev : (j_prev + 1) % n = j_ab := by
    rw [hSuccMod hj_prev_lt, hj_prev_val, hj_ab_val]; split_ifs <;> omega
  have hSucc_ab : (j_ab + 1) % n = i.val := by
    rw [hSuccMod hj_ab_lt, hj_ab_val]; split_ifs <;> omega
  have hSucc_next : (j_next + 1) % n = j_next2 := (hAdd2Mod (x := i.val) (M := n)).symm
  let a : ℝ × ℝ := Q[j_ab]'hj_ab_lt
  let b : ℝ × ℝ := Q[i.val]'hi_lt
  let c : ℝ × ℝ := Q[j_next]'hj_next_lt
  let x_prev : ℝ × ℝ := Q[j_prev]'hj_prev_lt
  let x_next : ℝ × ℝ := Q[j_next2]'hj_next2_lt
  obtain ⟨hDet0, hEarInter⟩ := hEar
  change det2D (b - a) (c - a) ≠ 0 at hDet0
  change triHull2D (a, b, c) ∩ polyEdgeSet2D Q = segment ℝ a b ∪ segment ℝ b c at hEarInter
  have hac_ne : a ≠ c := by
    intro hEq
    apply hDet0
    rw [hEq, sub_self]
    simp [det2D]
  have hac_sub : segment ℝ a c ⊆ triHull2D (a, b, c) :=
    (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))).segment_subset
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
  let eQ : Fin n → Set (ℝ × ℝ) := fun j =>
    segment ℝ (Q[j.val]'j.isLt) (Q[(j.val + 1) % n]'(Nat.mod_lt _ hn))
  have heQ_sub : ∀ j : Fin n, eQ j ⊆ polyEdgeSet2D Q := fun j => Set.subset_iUnion eQ j
  have heQ_prev : eQ ⟨j_prev, hj_prev_lt⟩ = segment ℝ x_prev a := by
    dsimp only [eQ, x_prev, a]
    congr 1
    exact hGetEq _ _ hSucc_prev
  have heQ_ab : eQ ⟨j_ab, hj_ab_lt⟩ = segment ℝ a b := by
    dsimp only [eQ, a, b]
    congr 1
    exact hGetEq _ _ hSucc_ab
  have heQ_bc : eQ ⟨i.val, hi_lt⟩ = segment ℝ b c := rfl
  have heQ_next : eQ ⟨j_next, hj_next_lt⟩ = segment ℝ c x_next := by
    dsimp only [eQ, c, x_next]
    congr 1
    exact hGetEq _ _ hSucc_next
  have hInterEar : ∀ j : Fin n,
      eQ j ∩ triHull2D (a, b, c) ⊆ eQ j ∩ (segment ℝ a b ∪ segment ℝ b c) := by
    intro j p ⟨hp1, hp2⟩
    have hp_inter : p ∈ triHull2D (a, b, c) ∩ polyEdgeSet2D Q := ⟨hp2, heQ_sub j hp1⟩
    rw [hEarInter] at hp_inter
    exact ⟨hp1, hp_inter⟩
  have hIncA : segment ℝ x_prev a ∩ triHull2D (a, b, c) ⊆ {a} := by
    have hDisj_prev_bc : Disjoint (segment ℝ x_prev a) (segment ℝ b c) := by
      rw [← heQ_prev, ← heQ_bc]
      apply hSimp.2.2.2 ⟨j_prev, hj_prev_lt⟩ ⟨i.val, hi_lt⟩
      · change j_prev ≠ i.val; rw [hj_prev_val]; split_ifs <;> omega
      · change (j_prev + 1) % n ≠ i.val; rw [hSucc_prev, hj_ab_val]; split_ifs <;> omega
      · change j_next ≠ j_prev; rw [hj_next_val, hj_prev_val]; split_ifs <;> omega
    have hAdj_prev : segment ℝ x_prev a ∩ segment ℝ a b ⊆ {a} := by
      have h2 : (j_prev + 2) % n = i.val := by rw [hAdd2Mod, hSucc_prev, hSucc_ab]
      have hraw := hSimp.2.2.1 ⟨j_prev, hj_prev_lt⟩
      have hseg1 : segment ℝ (Q[j_prev]'hj_prev_lt) (Q[(j_prev + 1) % n]'(Nat.mod_lt _ hn)) =
          segment ℝ x_prev a := heQ_prev
      have hseg2 : segment ℝ (Q[(j_prev + 1) % n]'(Nat.mod_lt _ hn))
          (Q[(j_prev + 2) % n]'(Nat.mod_lt _ hn)) = segment ℝ a b := by
        dsimp only [a, b]
        congr 1 <;> [exact hGetEq _ _ hSucc_prev; exact hGetEq _ _ h2]
      have hpt : Q[(j_prev + 1) % n]'(Nat.mod_lt _ hn) = a := hGetEq _ _ hSucc_prev
      rw [← hseg1, ← hseg2, ← hpt]
      exact hraw
    intro p hp
    have hp' : p ∈ segment ℝ x_prev a ∩ (segment ℝ a b ∪ segment ℝ b c) := by
      rw [← heQ_prev] at hp ⊢
      exact hInterEar ⟨j_prev, hj_prev_lt⟩ hp
    rcases hp'.2 with hab | hbc
    · exact hAdj_prev ⟨hp'.1, hab⟩
    · exact False.elim (Set.disjoint_left.mp hDisj_prev_bc hp'.1 hbc)
  have hIncC : segment ℝ c x_next ∩ triHull2D (a, b, c) ⊆ {c} := by
    have hDisj_next_ab : Disjoint (segment ℝ c x_next) (segment ℝ a b) := by
      rw [← heQ_next, ← heQ_ab]
      apply hSimp.2.2.2 ⟨j_next, hj_next_lt⟩ ⟨j_ab, hj_ab_lt⟩
      · change j_next ≠ j_ab; rw [hj_next_val, hj_ab_val]; split_ifs <;> omega
      · change (j_next + 1) % n ≠ j_ab
        rw [hSucc_next, hj_next2_val, hj_ab_val]; split_ifs <;> omega
      · change (j_ab + 1) % n ≠ j_next; rw [hSucc_ab, hj_next_val]; split_ifs <;> omega
    have hAdj_bc : segment ℝ b c ∩ segment ℝ c x_next ⊆ {c} := hSimp.2.2.1 i
    intro p hp
    have hp' : p ∈ segment ℝ c x_next ∩ (segment ℝ a b ∪ segment ℝ b c) := by
      rw [← heQ_next] at hp ⊢
      exact hInterEar ⟨j_next, hj_next_lt⟩ hp
    rcases hp'.2 with hab | hbc
    · exact False.elim (Set.disjoint_left.mp hDisj_next_ab hp'.1 hab)
    · exact hAdj_bc ⟨hbc, hp'.1⟩
  have hDisjNonIncIdx : ∀ j : Fin n,
      j.val ≠ j_prev → j.val ≠ j_ab → j.val ≠ i.val → j.val ≠ j_next →
      Disjoint (eQ j) (triHull2D (a, b, c)) := by
    intro j h1 h2 h3 h4
    have hDisj_ab : Disjoint (eQ j) (segment ℝ a b) := by
      rw [← heQ_ab]
      apply hSimp.2.2.2 j ⟨j_ab, hj_ab_lt⟩ h2
      · intro hEq
        exact h1 (hSuccInj j.isLt hj_prev_lt (hEq.trans hSucc_prev.symm))
      · change (j_ab + 1) % n ≠ j.val; rw [hSucc_ab]; exact Ne.symm h3
    have hDisj_bc : Disjoint (eQ j) (segment ℝ b c) := by
      rw [← heQ_bc]
      apply hSimp.2.2.2 j ⟨i.val, hi_lt⟩ h3
      · intro hEq
        exact h2 (hSuccInj j.isLt hj_ab_lt (hEq.trans hSucc_ab.symm))
      · exact Ne.symm h4
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro p hp
    rcases (hInterEar j hp).2 with hab | hbc
    · exact Set.disjoint_left.mp hDisj_ab hp.1 hab
    · exact Set.disjoint_left.mp hDisj_bc hp.1 hbc
  let vIdx : ℕ → ℕ := fun r => if r < i.val then r else r + 1
  let k_new : ℕ := if i.val = 0 then n - 2 else i.val - 1
  have hk_new_lt : k_new < m := by dsimp only [k_new]; split_ifs <;> omega
  have hvIdx_inj : ∀ r₁ r₂ : ℕ, vIdx r₁ = vIdx r₂ → r₁ = r₂ := by
    intro r₁ r₂ hEq; dsimp only [vIdx] at hEq; split_ifs at hEq <;> omega
  have hvIdx_ne_i : ∀ r : ℕ, vIdx r ≠ i.val := by
    intro r; dsimp only [vIdx]; split_ifs <;> omega
  have hvIdx_lt : ∀ r : ℕ, r < m → vIdx r < n := by
    intro r hr; dsimp only [vIdx]; split_ifs <;> omega
  have hQ'_get : ∀ (r : ℕ) (hr : r < m), Q'[r]'hr = Q[vIdx r]'(hvIdx_lt r hr) := by
    intro r hr
    by_cases hlt : r < i.val
    · have heq := List.getElem_eraseIdx_of_lt (l := Q) (i := i.val) (j := r) hr hlt
      simpa only [Q', vIdx, hlt, ↓reduceIte] using heq
    · have hge : i.val ≤ r := Nat.le_of_not_lt hlt
      have heq := List.getElem_eraseIdx_of_ge (l := Q) (i := i.val) (j := r) hr hge
      simpa only [Q', vIdx, hlt, ↓reduceIte] using heq
  have hvIdx_knew : vIdx k_new = j_ab := by
    dsimp only [vIdx, k_new]; rw [hj_ab_val]; split_ifs <;> omega
  have hvIdx_knew_succ : vIdx ((k_new + 1) % m) = j_next := by
    rw [hSuccMod hk_new_lt, hj_next_val]
    dsimp only [vIdx, k_new]; split_ifs <;> omega
  have hvIdx_succ_other : ∀ k : ℕ, k < m → k ≠ k_new →
      vIdx ((k + 1) % m) = (vIdx k + 1) % n := by
    intro k hk hne
    rw [hSuccMod hk, hSuccMod (hvIdx_lt k hk)]
    dsimp only [vIdx, k_new] at hne ⊢
    split_ifs at hne ⊢ <;> omega
  have hvIdx_surj : ∀ j : ℕ, j < n → j ≠ j_ab → j ≠ i.val →
      ∃ k : ℕ, ∃ hk : k < m, k ≠ k_new ∧ vIdx k = j := by
    intro j hj hj_ab hj_i
    let k : ℕ := if j < i.val then j else j - 1
    have hk_lt : k < m := by
      dsimp only [k]; rw [hj_ab_val] at hj_ab; split_ifs at hj_ab ⊢ <;> omega
    have hvk : vIdx k = j := by dsimp only [vIdx, k]; split_ifs <;> omega
    have hk_ne : k ≠ k_new := by
      intro hEq; rw [hEq, hvIdx_knew] at hvk; exact hj_ab hvk.symm
    exact ⟨k, hk_lt, hk_ne, hvk⟩
  let eQ' : Fin m → Set (ℝ × ℝ) := fun k =>
    segment ℝ (Q'[k.val]'k.isLt) (Q'[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos))
  have heQ'_new : eQ' ⟨k_new, hk_new_lt⟩ = segment ℝ a c := by
    dsimp only [eQ', a, c]
    rw [hQ'_get k_new hk_new_lt, hQ'_get ((k_new + 1) % m) (Nat.mod_lt _ hm_pos)]
    congr 1 <;> [exact hGetEq _ _ hvIdx_knew; exact hGetEq _ _ hvIdx_knew_succ]
  have heQ'_other : ∀ (k : Fin m), k.val ≠ k_new →
      eQ' k = eQ ⟨vIdx k.val, hvIdx_lt k.val k.isLt⟩ := by
    intro k hne
    dsimp only [eQ', eQ]
    rw [hQ'_get k.val k.isLt, hQ'_get ((k.val + 1) % m) (Nat.mod_lt _ hm_pos)]
    congr 1
    exact hGetEq _ _ (hvIdx_succ_other k.val k.isLt hne)
  have hSimpQ' : IsSimplePoly2D Q' := by
    refine ⟨hm3, ?_, ?_, ?_⟩
    · intro k
      rw [hQ'_get k.val k.isLt, hQ'_get ((k.val + 1) % m) (Nat.mod_lt _ hm_pos)]
      by_cases hk : k.val = k_new
      · have h1 : vIdx k.val = j_ab := hk ▸ hvIdx_knew
        have h2 : vIdx ((k.val + 1) % m) = j_next := by rw [hk, hvIdx_knew_succ]
        intro hEq
        apply hac_ne
        calc a = Q[vIdx k.val]'(hvIdx_lt k.val k.isLt) := hGetEq _ _ h1.symm
          _ = Q[vIdx ((k.val + 1) % m)]'(hvIdx_lt _ (Nat.mod_lt _ hm_pos)) := hEq
          _ = c := hGetEq _ _ h2
      · have h2 := hvIdx_succ_other k.val k.isLt hk
        intro hEq
        apply hSimp.2.1 ⟨vIdx k.val, hvIdx_lt k.val k.isLt⟩
        calc Q[vIdx k.val]'(hvIdx_lt k.val k.isLt)
            = Q[vIdx ((k.val + 1) % m)]'(hvIdx_lt _ (Nat.mod_lt _ hm_pos)) := hEq
          _ = Q[(vIdx k.val + 1) % n]'(Nat.mod_lt _ hn) := hGetEq _ _ h2
    · intro k
      let k₁ : ℕ := (k.val + 1) % m
      have hk₁_lt : k₁ < m := Nat.mod_lt _ hm_pos
      have hk2_eq : (k.val + 2) % m = (k₁ + 1) % m := hAdd2Mod
      change eQ' k ∩
        segment ℝ (Q'[k₁]'hk₁_lt) (Q'[(k.val + 2) % m]'(Nat.mod_lt _ hm_pos)) ⊆
        {Q'[k₁]'hk₁_lt}
      have hSeg2 : segment ℝ (Q'[k₁]'hk₁_lt) (Q'[(k.val + 2) % m]'(Nat.mod_lt _ hm_pos)) =
          eQ' ⟨k₁, hk₁_lt⟩ := by
        dsimp only [eQ']
        congr 1
        exact hGetEq _ _ hk2_eq
      rw [hSeg2]
      by_cases hk : k.val = k_new
      · have hk_fin : k = ⟨k_new, hk_new_lt⟩ := Fin.ext hk
        have hk₁_ne : k₁ ≠ k_new := by
          dsimp only [k₁]; rw [hk, hSuccMod hk_new_lt]; split_ifs <;> omega
        have hvk₁ : vIdx k₁ = j_next := by dsimp only [k₁]; rw [hk, hvIdx_knew_succ]
        have he1 : eQ' k = segment ℝ a c := hk_fin ▸ heQ'_new
        have he2 : eQ' ⟨k₁, hk₁_lt⟩ = segment ℝ c x_next := by
          rw [heQ'_other ⟨k₁, hk₁_lt⟩ hk₁_ne]
          have hfin : (⟨vIdx k₁, hvIdx_lt k₁ hk₁_lt⟩ : Fin n) = ⟨j_next, hj_next_lt⟩ :=
            Fin.ext hvk₁
          rw [hfin, heQ_next]
        have hq₁ : Q'[k₁]'hk₁_lt = c := by
          rw [hQ'_get k₁ hk₁_lt]
          exact hGetEq _ _ hvk₁
        rw [he1, he2, hq₁]
        intro p ⟨hp1, hp2⟩
        exact hIncC ⟨hp2, hac_sub hp1⟩
      · by_cases hk₁ : k₁ = k_new
        · have hk₁_fin : (⟨k₁, hk₁_lt⟩ : Fin m) = ⟨k_new, hk_new_lt⟩ := Fin.ext hk₁
          have hvk_succ : (vIdx k.val + 1) % n = j_ab := by
            calc (vIdx k.val + 1) % n = vIdx k₁ := (hvIdx_succ_other k.val k.isLt hk).symm
              _ = vIdx k_new := congrArg vIdx hk₁
              _ = j_ab := hvIdx_knew
          have hvk : vIdx k.val = j_prev :=
            hSuccInj (hvIdx_lt k.val k.isLt) hj_prev_lt (hvk_succ.trans hSucc_prev.symm)
          have he1 : eQ' k = segment ℝ x_prev a := by
            rw [heQ'_other k hk]
            have hfin : (⟨vIdx k.val, hvIdx_lt k.val k.isLt⟩ : Fin n) = ⟨j_prev, hj_prev_lt⟩ :=
              Fin.ext hvk
            rw [hfin, heQ_prev]
          have he2 : eQ' ⟨k₁, hk₁_lt⟩ = segment ℝ a c := hk₁_fin ▸ heQ'_new
          have hq₁ : Q'[k₁]'hk₁_lt = a := by
            rw [hQ'_get k₁ hk₁_lt]
            exact hGetEq _ _ (by rw [hk₁, hvIdx_knew])
          rw [he1, he2, hq₁]
          intro p ⟨hp1, hp2⟩
          exact hIncA ⟨hp1, hac_sub hp2⟩
        · rw [heQ'_other k hk, heQ'_other ⟨k₁, hk₁_lt⟩ hk₁]
          have hvk₁ : vIdx k₁ = (vIdx k.val + 1) % n := hvIdx_succ_other k.val k.isLt hk
          have he2_eq : eQ ⟨vIdx k₁, hvIdx_lt k₁ hk₁_lt⟩ =
              segment ℝ (Q[(vIdx k.val + 1) % n]'(Nat.mod_lt _ hn))
                (Q[(vIdx k.val + 2) % n]'(Nat.mod_lt _ hn)) := by
            dsimp only [eQ]
            congr 1
            · exact hGetEq _ _ hvk₁
            · exact hGetEq _ _ (by rw [hvk₁, ← hAdd2Mod])
          have hq₁ : Q'[k₁]'hk₁_lt = Q[(vIdx k.val + 1) % n]'(Nat.mod_lt _ hn) := by
            rw [hQ'_get k₁ hk₁_lt]
            exact hGetEq _ _ hvk₁
          rw [he2_eq, hq₁]
          exact hSimp.2.2.1 ⟨vIdx k.val, hvIdx_lt k.val k.isLt⟩
    · intro k₁ k₂ hne hna12 hna21
      change Disjoint (eQ' k₁) (eQ' k₂)
      have hCaseNew : ∀ (u : Fin m), u.val ≠ k_new →
          (k_new + 1) % m ≠ u.val → (u.val + 1) % m ≠ k_new →
          Disjoint (segment ℝ a c) (eQ' u) := by
        intro u hu1 hu2 hu3
        rw [heQ'_other u hu1]
        have hj_ne_prev : vIdx u.val ≠ j_prev := by
          intro hEq
          have h1 : vIdx ((u.val + 1) % m) = (vIdx u.val + 1) % n :=
            hvIdx_succ_other u.val u.isLt hu1
          rw [hEq, hSucc_prev, ← hvIdx_knew] at h1
          exact hu3 (hvIdx_inj _ _ h1)
        have hj_ne_ab : vIdx u.val ≠ j_ab := by
          intro hEq; rw [← hvIdx_knew] at hEq; exact hu1 (hvIdx_inj _ _ hEq)
        have hj_ne_i : vIdx u.val ≠ i.val := hvIdx_ne_i u.val
        have hj_ne_next : vIdx u.val ≠ j_next := by
          intro hEq; rw [← hvIdx_knew_succ] at hEq; exact hu2 (hvIdx_inj _ _ hEq).symm
        have hDisjTri := hDisjNonIncIdx ⟨vIdx u.val, hvIdx_lt u.val u.isLt⟩
          hj_ne_prev hj_ne_ab hj_ne_i hj_ne_next
        exact (hDisjTri.mono_right hac_sub).symm
      by_cases hk₁ : k₁.val = k_new
      · have hk₁_fin : k₁ = ⟨k_new, hk_new_lt⟩ := Fin.ext hk₁
        rw [hk₁_fin, heQ'_new]
        exact hCaseNew k₂ (fun h => hne (hk₁.trans h.symm))
          (by change (k_new + 1) % m ≠ k₂.val; rwa [← hk₁])
          (by change (k₂.val + 1) % m ≠ k_new; rwa [← hk₁])
      · by_cases hk₂ : k₂.val = k_new
        · have hk₂_fin : k₂ = ⟨k_new, hk_new_lt⟩ := Fin.ext hk₂
          rw [hk₂_fin, heQ'_new]
          exact (hCaseNew k₁ hk₁
            (by change (k_new + 1) % m ≠ k₁.val; rwa [← hk₂])
            (by change (k₁.val + 1) % m ≠ k_new; rwa [← hk₂])).symm
        · rw [heQ'_other k₁ hk₁, heQ'_other k₂ hk₂]
          apply hSimp.2.2.2 ⟨vIdx k₁.val, hvIdx_lt k₁.val k₁.isLt⟩
            ⟨vIdx k₂.val, hvIdx_lt k₂.val k₂.isLt⟩
          · intro hEq; exact hne (hvIdx_inj _ _ hEq)
          · change (vIdx k₁.val + 1) % n ≠ vIdx k₂.val
            rw [← hvIdx_succ_other k₁.val k₁.isLt hk₁]
            intro hEq; exact hna12 (hvIdx_inj _ _ hEq)
          · change (vIdx k₂.val + 1) % n ≠ vIdx k₁.val
            rw [← hvIdx_succ_other k₂.val k₂.isLt hk₂]
            intro hEq; exact hna21 (hvIdx_inj _ _ hEq)
  let E_keep : Set (ℝ × ℝ) :=
    ⋃ (j : Fin n) (_ : j.val ≠ j_ab ∧ j.val ≠ i.val), eQ j
  let nonIncIdx : List (Fin n) :=
    (List.finRange n).filter (fun j =>
      decide (j.val ≠ j_prev ∧ j.val ≠ j_ab ∧ j.val ≠ i.val ∧ j.val ≠ j_next))
  let nonInc : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    nonIncIdx.map (fun j => (Q[j.val]'j.isLt, Q[(j.val + 1) % n]'(Nat.mod_lt _ hn)))
  have hEdgeQ : polyEdgeSet2D Q = (segment ℝ a b ∪ segment ℝ b c) ∪ E_keep := by
    ext p
    simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_union, E_keep]
    constructor
    · rintro ⟨j, hp⟩
      by_cases h1 : j.val = j_ab
      · have hj : j = ⟨j_ab, hj_ab_lt⟩ := Fin.ext h1
        exact Or.inl (Or.inl (by rwa [← heQ_ab, ← hj]))
      · by_cases h2 : j.val = i.val
        · have hj : j = ⟨i.val, hi_lt⟩ := Fin.ext h2
          exact Or.inl (Or.inr (by rwa [← heQ_bc, ← hj]))
        · exact Or.inr ⟨j, ⟨h1, h2⟩, hp⟩
    · rintro ((hab | hbc) | ⟨j, _, hp⟩)
      · exact ⟨⟨j_ab, hj_ab_lt⟩, by rwa [← heQ_ab] at hab⟩
      · exact ⟨⟨i.val, hi_lt⟩, by rwa [← heQ_bc] at hbc⟩
      · exact ⟨j, hp⟩
  have hEdgeQ' : polyEdgeSet2D Q' = segment ℝ a c ∪ E_keep := by
    ext p
    simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_union, E_keep]
    constructor
    · rintro ⟨k, hp⟩
      change p ∈ eQ' k at hp
      by_cases hk : k.val = k_new
      · have hk_fin : k = ⟨k_new, hk_new_lt⟩ := Fin.ext hk
        rw [hk_fin, heQ'_new] at hp
        exact Or.inl hp
      · rw [heQ'_other k hk] at hp
        have hj_ne_ab : vIdx k.val ≠ j_ab := by
          intro hEq; rw [← hvIdx_knew] at hEq; exact hk (hvIdx_inj _ _ hEq)
        exact Or.inr ⟨⟨vIdx k.val, hvIdx_lt k.val k.isLt⟩, ⟨hj_ne_ab, hvIdx_ne_i k.val⟩, hp⟩
    · rintro (hac | ⟨j, ⟨hj_ab, hj_i⟩, hp⟩)
      · refine ⟨⟨k_new, hk_new_lt⟩, ?_⟩
        change p ∈ eQ' ⟨k_new, hk_new_lt⟩
        rwa [heQ'_new]
      · obtain ⟨k, hk_lt, hk_ne, hvk⟩ := hvIdx_surj j.val j.isLt hj_ab hj_i
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        change p ∈ eQ' ⟨k, hk_lt⟩
        rw [heQ'_other ⟨k, hk_lt⟩ hk_ne]
        have hj_fin : (⟨vIdx k, hvIdx_lt k hk_lt⟩ : Fin n) = j := Fin.ext hvk
        rwa [hj_fin]
  have hDisjNonInc : ∀ e ∈ nonInc, Disjoint (segment ℝ e.1 e.2) (triHull2D (a, b, c)) := by
    intro e he
    rcases List.mem_map.mp he with ⟨j, hj_mem, rfl⟩
    have hj_cond : j.val ≠ j_prev ∧ j.val ≠ j_ab ∧ j.val ≠ i.val ∧ j.val ≠ j_next := by
      simpa only [nonIncIdx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        using hj_mem
    exact hDisjNonIncIdx j hj_cond.1 hj_cond.2.1 hj_cond.2.2.1 hj_cond.2.2.2
  have hCoverKeep : ∀ p ∈ E_keep,
      p ∈ segment ℝ x_prev a ∨ p ∈ segment ℝ c x_next ∨
      ∃ e ∈ nonInc, p ∈ segment ℝ e.1 e.2 := by
    intro p hp
    rcases Set.mem_iUnion₂.mp hp with ⟨j, ⟨hj_ab, hj_i⟩, hpj⟩
    by_cases hprev : j.val = j_prev
    · have hj : j = ⟨j_prev, hj_prev_lt⟩ := Fin.ext hprev
      rw [hj, heQ_prev] at hpj
      exact Or.inl hpj
    · by_cases hnext : j.val = j_next
      · have hj : j = ⟨j_next, hj_next_lt⟩ := Fin.ext hnext
        rw [hj, heQ_next] at hpj
        exact Or.inr (Or.inl hpj)
      · right; right
        refine ⟨(Q[j.val]'j.isLt, Q[(j.val + 1) % n]'(Nat.mod_lt _ hn)), ?_, hpj⟩
        apply List.mem_map.mpr
        refine ⟨j, ?_, rfl⟩
        simp only [nonIncIdx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨hprev, hj_ab, hj_i, hnext⟩

  
  
  
  have hNormLt4 : ∀ q : ℝ × ℝ, (|q.1| < 4 ∧ |q.2| < 4) ↔ ‖q‖ < 4 := by
    intro q; simp [Prod.norm_def, max_lt_iff]
  have hClosedSq4 : ∀ q : ℝ × ℝ, q ∈ closedSquare2 4 ↔ ‖q‖ ≤ 4 := by
    intro q; simp [closedSquare2, Prod.norm_def]
  have hRaySep : ∀ (A B C X : ℝ × ℝ),
      det2D (B - A) (C - A) ≠ 0 →
      segment ℝ C X ∩ triHull2D (A, B, C) ⊆ {C} →
      ∃ η_ray : ℝ, 0 < η_ray ∧ η_ray ≤ 1 / 4 ∧
        ∀ η : ℝ, 0 < η → η ≤ η_ray →
          segment ℝ C X ∩ sedp_earDiamond A B C η ⊆ {C} := by
    intro A B C X hDetABC hIncCX
    let M : ℝ × ℝ := (1 / 2 : ℝ) • (A + C)
    let d_CA : ℝ × ℝ := C - A
    let d_BM : ℝ × ℝ := B - M
    have hD_eq : det2D d_CA d_BM = -det2D (B - A) (C - A) := by
      dsimp only [d_CA, d_BM, M, det2D]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hD : det2D d_CA d_BM ≠ 0 := by intro h0; apply hDetABC; linarith
    have hRec : ∀ p : ℝ × ℝ,
        M + (sedp_earU A B C p / 2) • d_CA + (sedp_earT A B C p) • d_BM = p := by
      intro p
      ext <;> {
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        dsimp only [sedp_earU, sedp_earT]
        change _ + ((2 * det2D (p - M) d_BM / det2D d_CA d_BM) / 2) * _ +
          (det2D d_CA (p - M) / det2D d_CA d_BM) * _ = _
        field_simp [hD]
        dsimp only [M, d_CA, d_BM, det2D]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      }
    have hUEval : ∀ u₀ t₀ : ℝ, sedp_earU A B C (M + (u₀ / 2) • d_CA + t₀ • d_BM) = u₀ := by
      intro u₀ t₀
      dsimp only [sedp_earU]
      change 2 * det2D (M + (u₀ / 2) • d_CA + t₀ • d_BM - M) d_BM / det2D d_CA d_BM = u₀
      field_simp [hD]
      dsimp only [M, d_CA, d_BM, det2D]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hTEval : ∀ u₀ t₀ : ℝ, sedp_earT A B C (M + (u₀ / 2) • d_CA + t₀ • d_BM) = t₀ := by
      intro u₀ t₀
      dsimp only [sedp_earT]
      change det2D d_CA (M + (u₀ / 2) • d_CA + t₀ • d_BM - M) / det2D d_CA d_BM = t₀
      field_simp [hD]
      dsimp only [M, d_CA, d_BM, det2D]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hUAff : ∀ (p q : ℝ × ℝ) (w₁ w₂ : ℝ), w₁ + w₂ = 1 →
        sedp_earU A B C (w₁ • p + w₂ • q) = w₁ * sedp_earU A B C p + w₂ * sedp_earU A B C q := by
      intro p q w₁ w₂ hw
      have hw₂ : w₂ = 1 - w₁ := by linarith
      subst hw₂
      dsimp only [sedp_earU]
      change 2 * det2D ((w₁ • p + (1 - w₁) • q) - M) d_BM / det2D d_CA d_BM =
        w₁ * (2 * det2D (p - M) d_BM / det2D d_CA d_BM) +
        (1 - w₁) * (2 * det2D (q - M) d_BM / det2D d_CA d_BM)
      field_simp [hD]
      dsimp only [det2D]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hTAff : ∀ (p q : ℝ × ℝ) (w₁ w₂ : ℝ), w₁ + w₂ = 1 →
        sedp_earT A B C (w₁ • p + w₂ • q) = w₁ * sedp_earT A B C p + w₂ * sedp_earT A B C q := by
      intro p q w₁ w₂ hw
      have hw₂ : w₂ = 1 - w₁ := by linarith
      subst hw₂
      dsimp only [sedp_earT]
      change det2D d_CA ((w₁ • p + (1 - w₁) • q) - M) / det2D d_CA d_BM =
        w₁ * (det2D d_CA (p - M) / det2D d_CA d_BM) +
        (1 - w₁) * (det2D d_CA (q - M) / det2D d_CA d_BM)
      field_simp [hD]
      dsimp only [det2D]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    let lamA : ℝ × ℝ → ℝ := fun p => (1 - sedp_earT A B C p - sedp_earU A B C p) / 2
    let lamB : ℝ × ℝ → ℝ := fun p => sedp_earT A B C p
    let lamC : ℝ × ℝ → ℝ := fun p => (1 - sedp_earT A B C p + sedp_earU A B C p) / 2
    have hLamSum : ∀ p : ℝ × ℝ, lamA p + lamB p + lamC p = 1 := fun p => by
      dsimp only [lamA, lamB, lamC]; ring
    have hLamRec : ∀ p : ℝ × ℝ, lamA p • A + lamB p • B + lamC p • C = p := by
      intro p
      have hEq : lamA p • A + lamB p • B + lamC p • C =
          M + (sedp_earU A B C p / 2) • d_CA + (sedp_earT A B C p) • d_BM := by
        dsimp only [lamA, lamB, lamC, M, d_CA, d_BM]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
      rw [hEq, hRec p]
    have hC_decomp : C = M + (1 / 2 : ℝ) • d_CA + (0 : ℝ) • d_BM := by
      dsimp only [M, d_CA, d_BM]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have hUC : sedp_earU A B C C = 1 := by
      have h := hUEval 1 0; rwa [← hC_decomp] at h
    have hTC : sedp_earT A B C C = 0 := by
      have h := hTEval 1 0; rwa [← hC_decomp] at h
    have hLamA_C : lamA C = 0 := by dsimp only [lamA]; rw [hUC, hTC]; ring
    have hLamB_C : lamB C = 0 := by dsimp only [lamB]; exact hTC
    have hLamC_C : lamC C = 1 := by dsimp only [lamC]; rw [hUC, hTC]; ring
    have hLamA_aff : ∀ (p q : ℝ × ℝ) (w₁ w₂ : ℝ), w₁ + w₂ = 1 →
        lamA (w₁ • p + w₂ • q) = w₁ * lamA p + w₂ * lamA q := by
      intro p q w₁ w₂ hw
      dsimp only [lamA]; rw [hUAff p q w₁ w₂ hw, hTAff p q w₁ w₂ hw]; linarith
    have hLamB_aff : ∀ (p q : ℝ × ℝ) (w₁ w₂ : ℝ), w₁ + w₂ = 1 →
        lamB (w₁ • p + w₂ • q) = w₁ * lamB p + w₂ * lamB q := hTAff
    have hLamC_aff : ∀ (p q : ℝ × ℝ) (w₁ w₂ : ℝ), w₁ + w₂ = 1 →
        lamC (w₁ • p + w₂ • q) = w₁ * lamC p + w₂ * lamC q := by
      intro p q w₁ w₂ hw
      dsimp only [lamC]; rw [hUAff p q w₁ w₂ hw, hTAff p q w₁ w₂ hw]; linarith
    have hMemTri_of_nonneg : ∀ p : ℝ × ℝ,
        0 ≤ lamA p → 0 ≤ lamB p → 0 ≤ lamC p → p ∈ triHull2D (A, B, C) := by
      intro p hA0 hB0 hC0
      have hConv := convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
      have hAmem : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hBmem : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hCmem : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hSum1 := hLamSum p
      rcases eq_or_lt_of_le (add_nonneg hB0 hC0) with hBC0 | hBC_pos
      · have hB_z : lamB p = 0 := by linarith
        have hC_z : lamC p = 0 := by linarith
        have hA_one : lamA p = 1 := by linarith
        have hpA : p = A := by
          rw [← hLamRec p, hA_one, hB_z, hC_z]; simp
        rw [hpA]; exact hAmem
      · let sBC := lamB p + lamC p
        let q := (lamB p / sBC) • B + (lamC p / sBC) • C
        have hq_mem : q ∈ triHull2D (A, B, C) := by
          refine hConv hBmem hCmem (div_nonneg hB0 (le_of_lt hBC_pos))
            (div_nonneg hC0 (le_of_lt hBC_pos)) ?_
          dsimp only [sBC]; field_simp [ne_of_gt hBC_pos]
        have hp_eq : lamA p • A + sBC • q = p := by
          calc lamA p • A + sBC • q
              = lamA p • A + lamB p • B + lamC p • C := by
                dsimp only [q, sBC]
                ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                  smul_eq_mul] <;> field_simp [ne_of_gt hBC_pos] <;> ring
            _ = p := hLamRec p
        rw [← hp_eq]
        exact hConv hAmem hq_mem hA0 (le_of_lt hBC_pos) (by dsimp only [sBC]; linarith)
    have hDiamFacets : ∀ (η : ℝ) (p : ℝ × ℝ),
        0 < η → η ≤ 1 / 4 → p ∈ sedp_earDiamond A B C η →
        0 ≤ 2 * η * lamA p + (1 + η) * lamB p ∧
        0 ≤ 2 * (1 + η) * lamA p + η * lamB p ∧
        0 ≤ lamA p + lamB p := by
      intro η p hη0 hη4 hp
      rcases hp with ⟨hu_le, ht_lo, ht_hi⟩
      have hu_self : sedp_earU A B C p ≤ |sedp_earU A B C p| := le_abs_self _
      have h_le : 1 - |sedp_earU A B C p| ≤ 2 * lamA p + lamB p := by
        dsimp only [lamA, lamB]; linarith
      have hF1 : 0 ≤ 2 * η * lamA p + (1 + η) * lamB p := by
        have h1 : -η * (2 * lamA p + lamB p) ≤ -η * (1 - |sedp_earU A B C p|) := by
          nlinarith
        dsimp only [lamB] at h1 ⊢
        linarith
      have hF2 : 0 ≤ 2 * (1 + η) * lamA p + η * lamB p := by
        have h2 : (1 + η) * (1 - |sedp_earU A B C p|) ≤ (1 + η) * (2 * lamA p + lamB p) := by
          nlinarith
        dsimp only [lamB] at h2 ⊢
        linarith
      have hId : 2 * (1 + 2 * η) * (lamA p + lamB p) =
          (2 + η) * (2 * η * lamA p + (1 + η) * lamB p) +
          (1 - η) * (2 * (1 + η) * lamA p + η * lamB p) := by ring
      have hPosComb : 0 ≤ 2 * (1 + 2 * η) * (lamA p + lamB p) := by
        rw [hId]; nlinarith
      refine ⟨hF1, hF2, ?_⟩
      nlinarith
    by_cases hXC : X = C
    · refine ⟨1 / 4, by norm_num, le_rfl, ?_⟩
      intro η _ _ p ⟨hp_seg, _⟩
      rw [hXC] at hp_seg
      rcases hp_seg with ⟨w₁, w₂, _, _, hw, rfl⟩
      rw [← add_smul, hw, one_smul]
      exact rfl
    · let α₀ : ℝ := lamA X
      let β₀ : ℝ := lamB X
      have hαβ_ne : ¬ (α₀ = 0 ∧ β₀ = 0) := by
        rintro ⟨hα0, hβ0⟩
        apply hXC
        dsimp only [α₀, β₀] at hα0 hβ0
        have hγ1 : lamC X = 1 := by have := hLamSum X; linarith
        calc X = lamA X • A + lamB X • B + lamC X • C := (hLamRec X).symm
          _ = (0 : ℝ) • A + (0 : ℝ) • B + (1 : ℝ) • C := by rw [hα0, hβ0, hγ1]
          _ = C := by simp
      have hSegEval : ∀ p ∈ segment ℝ C X,
          p = C ∨ ∃ b : ℝ, 0 < b ∧ lamA p = b * α₀ ∧ lamB p = b * β₀ := by
        rintro p ⟨w₁, w₂, _, hw₂0, hw, rfl⟩
        rcases eq_or_lt_of_le hw₂0 with rfl | hw₂_pos
        · left
          have hw₁ : w₁ = 1 := by linarith
          rw [hw₁]; simp
        · right
          refine ⟨w₂, hw₂_pos, ?_, ?_⟩
          · rw [hLamA_aff C X w₁ w₂ hw, hLamA_C]; ring
          · rw [hLamB_aff C X w₁ w₂ hw, hLamB_C]; ring
      rcases lt_or_ge α₀ 0 with hα_neg | hα_nonneg
      · rcases le_or_gt β₀ 0 with hβ_nonpos | hβ_pos
        · refine ⟨1 / 4, by norm_num, le_rfl, ?_⟩
          intro η hη0 hη4 p ⟨hp_seg, hp_diam⟩
          rcases hSegEval p hp_seg with hpC | ⟨b, hb_pos, hLA, hLB⟩
          · exact hpC
          · exfalso
            have hSum_ge := (hDiamFacets η p hη0 hη4 hp_diam).2.2
            rw [hLA, hLB] at hSum_ge
            have : b * α₀ + b * β₀ < 0 := by nlinarith
            linarith
        · let η_ray : ℝ := min (1 / 4) ((-2 * α₀) / (β₀ + 1))
          have hη_pos : 0 < η_ray :=
            lt_min (by norm_num) (div_pos (by linarith) (by linarith))
          refine ⟨η_ray, hη_pos, min_le_left _ _, ?_⟩
          intro η hη0 hη_le p ⟨hp_seg, hp_diam⟩
          rcases hSegEval p hp_seg with hpC | ⟨b, hb_pos, hLA, hLB⟩
          · exact hpC
          · exfalso
            have hη4 : η ≤ 1 / 4 := le_trans hη_le (min_le_left _ _)
            have hη_bound : η ≤ (-2 * α₀) / (β₀ + 1) := le_trans hη_le (min_le_right _ _)
            have hmul : η * (β₀ + 1) ≤ -2 * α₀ :=
              (le_div_iff₀ (by linarith : 0 < β₀ + 1)).mp hη_bound
            have hF2_ge := (hDiamFacets η p hη0 hη4 hp_diam).2.1
            rw [hLA, hLB] at hF2_ge
            have hCoeff_neg : 2 * (1 + η) * α₀ + η * β₀ < 0 := by nlinarith
            have hF2_neg : 2 * (1 + η) * (b * α₀) + η * (b * β₀) < 0 := by
              calc 2 * (1 + η) * (b * α₀) + η * (b * β₀)
                  = b * (2 * (1 + η) * α₀ + η * β₀) := by ring
                _ < 0 := mul_neg_of_pos_of_neg hb_pos hCoeff_neg
            linarith
      · rcases lt_or_ge β₀ 0 with hβ_neg | hβ_nonneg
        · rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
          · refine ⟨1 / 4, by norm_num, le_rfl, ?_⟩
            intro η hη0 hη4 p ⟨hp_seg, hp_diam⟩
            rcases hSegEval p hp_seg with hpC | ⟨b, hb_pos, hLA, hLB⟩
            · exact hpC
            · exfalso
              have hSum_ge := (hDiamFacets η p hη0 hη4 hp_diam).2.2
              rw [hLA, hLB, ← hα0] at hSum_ge
              have : b * 0 + b * β₀ < 0 := by nlinarith
              linarith
          · let η_ray : ℝ := min (1 / 4) ((-β₀) / (2 * α₀ + 1))
            have hη_pos : 0 < η_ray :=
              lt_min (by norm_num) (div_pos (by linarith) (by linarith))
            refine ⟨η_ray, hη_pos, min_le_left _ _, ?_⟩
            intro η hη0 hη_le p ⟨hp_seg, hp_diam⟩
            rcases hSegEval p hp_seg with hpC | ⟨b, hb_pos, hLA, hLB⟩
            · exact hpC
            · exfalso
              have hη4 : η ≤ 1 / 4 := le_trans hη_le (min_le_left _ _)
              have hη_bound : η ≤ (-β₀) / (2 * α₀ + 1) := le_trans hη_le (min_le_right _ _)
              have hmul : η * (2 * α₀ + 1) ≤ -β₀ :=
                (le_div_iff₀ (by linarith : 0 < 2 * α₀ + 1)).mp hη_bound
              have hF1_ge := (hDiamFacets η p hη0 hη4 hp_diam).1
              rw [hLA, hLB] at hF1_ge
              have hCoeff_neg : 2 * η * α₀ + (1 + η) * β₀ < 0 := by nlinarith
              have hF1_neg : 2 * η * (b * α₀) + (1 + η) * (b * β₀) < 0 := by
                calc 2 * η * (b * α₀) + (1 + η) * (b * β₀)
                    = b * (2 * η * α₀ + (1 + η) * β₀) := by ring
                  _ < 0 := mul_neg_of_pos_of_neg hb_pos hCoeff_neg
              linarith
        · exfalso
          have hsum_pos : 0 < α₀ + β₀ := by
            rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
            · rcases eq_or_lt_of_le hβ_nonneg with hβ0 | hβ_pos
              · exact False.elim (hαβ_ne ⟨hα0.symm, hβ0.symm⟩)
              · linarith
            · linarith
          let s : ℝ := min 1 (1 / (α₀ + β₀))
          have hs_pos : 0 < s := lt_min zero_lt_one (div_pos zero_lt_one hsum_pos)
          have hs_le1 : s ≤ 1 := min_le_left _ _
          have hs_mul_le1 : s * (α₀ + β₀) ≤ 1 :=
            (le_div_iff₀ hsum_pos).mp (min_le_right _ _)
          let q : ℝ × ℝ := (1 - s) • C + s • X
          have hq_seg : q ∈ segment ℝ C X :=
            ⟨1 - s, s, by linarith, le_of_lt hs_pos, by ring, rfl⟩
          have hLA_q : lamA q = s * α₀ := by
            rw [hLamA_aff C X (1 - s) s (by ring), hLamA_C]; ring
          have hLB_q : lamB q = s * β₀ := by
            rw [hLamB_aff C X (1 - s) s (by ring), hLamB_C]; ring
          have hLC_q : lamC q = 1 - s * (α₀ + β₀) := by
            have := hLamSum q; linarith
          have hq_tri : q ∈ triHull2D (A, B, C) :=
            hMemTri_of_nonneg q
              (by rw [hLA_q]; exact mul_nonneg (le_of_lt hs_pos) hα_nonneg)
              (by rw [hLB_q]; exact mul_nonneg (le_of_lt hs_pos) hβ_nonneg)
              (by rw [hLC_q]; linarith)
          have hqC : q = C := hIncCX ⟨hq_seg, hq_tri⟩
          have h0 : lamA q + lamB q = 0 := by rw [hqC, hLamA_C, hLamB_C, add_zero]
          have hpos : 0 < lamA q + lamB q := by
            rw [hLA_q, hLB_q, show s * α₀ + s * β₀ = s * (α₀ + β₀) by ring]
            exact mul_pos hs_pos hsum_pos
          linarith

  let M : ℝ × ℝ := (1 / 2 : ℝ) • (a + c)
  let d_CA : ℝ × ℝ := c - a
  let d_BM : ℝ × ℝ := b - M
  have hD_eq : det2D d_CA d_BM = -det2D (b - a) (c - a) := by
    dsimp only [d_CA, d_BM, M, det2D]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have hD : det2D d_CA d_BM ≠ 0 := by intro h0; apply hDet0; linarith
  have hRec : ∀ p : ℝ × ℝ,
      M + (sedp_earU a b c p / 2) • d_CA + (sedp_earT a b c p) • d_BM = p := by
    intro p
    ext <;> {
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      dsimp only [sedp_earU, sedp_earT]
      change _ + ((2 * det2D (p - M) d_BM / det2D d_CA d_BM) / 2) * _ +
        (det2D d_CA (p - M) / det2D d_CA d_BM) * _ = _
      field_simp [hD]
      dsimp only [M, d_CA, d_BM, det2D]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    }
  have hUEval : ∀ u₀ t₀ : ℝ, sedp_earU a b c (M + (u₀ / 2) • d_CA + t₀ • d_BM) = u₀ := by
    intro u₀ t₀
    dsimp only [sedp_earU]
    change 2 * det2D (M + (u₀ / 2) • d_CA + t₀ • d_BM - M) d_BM / det2D d_CA d_BM = u₀
    field_simp [hD]
    dsimp only [M, d_CA, d_BM, det2D]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have hTEval : ∀ u₀ t₀ : ℝ, sedp_earT a b c (M + (u₀ / 2) • d_CA + t₀ • d_BM) = t₀ := by
    intro u₀ t₀
    dsimp only [sedp_earT]
    change det2D d_CA (M + (u₀ / 2) • d_CA + t₀ • d_BM - M) / det2D d_CA d_BM = t₀
    field_simp [hD]
    dsimp only [M, d_CA, d_BM, det2D]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have hUShift : ∀ (p : ℝ × ℝ) (δ : ℝ), sedp_earU a b c (p + δ • d_BM) = sedp_earU a b c p := by
    intro p δ
    dsimp only [sedp_earU]
    change 2 * det2D (p + δ • d_BM - M) d_BM / det2D d_CA d_BM =
      2 * det2D (p - M) d_BM / det2D d_CA d_BM
    field_simp [hD]
    dsimp only [det2D]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have hTShift : ∀ (p : ℝ × ℝ) (δ : ℝ), sedp_earT a b c (p + δ • d_BM) = sedp_earT a b c p + δ := by
    intro p δ
    dsimp only [sedp_earT]
    change det2D d_CA (p + δ • d_BM - M) / det2D d_CA d_BM =
      det2D d_CA (p - M) / det2D d_CA d_BM + δ
    field_simp [hD]
    dsimp only [det2D]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have hDiamDecomp : ∀ (η : ℝ) (p : ℝ × ℝ),
      0 < η → p ∈ sedp_earDiamond a b c η →
      ∃ w_A w_C w_pos w_neg : ℝ,
        0 ≤ w_A ∧ 0 ≤ w_C ∧ 0 ≤ w_pos ∧ 0 ≤ w_neg ∧
        w_A + w_C + w_pos + w_neg = 1 ∧
        w_pos + w_neg ≤ 1 ∧
        p = w_A • a + w_C • c + w_pos • ((1 + η) • b - η • M) + w_neg • ((1 + η) • M - η • b) ∧
        w_A • a + w_C • c + w_pos • b + w_neg • M ∈ triHull2D (a, b, c) ∧
        p - (w_A • a + w_C • c + w_pos • b + w_neg • M) = (η * (w_pos - w_neg)) • d_BM := by
    intro η p hη0 ⟨hu_le, ht_lo, ht_hi⟩
    let u := sedp_earU a b c p
    let t := sedp_earT a b c p
    let h := 1 - |u|
    have hh0 : 0 ≤ h := by dsimp only [h, u]; linarith
    have hden_pos : 0 < 1 + 2 * η := by linarith
    let w_A : ℝ := max 0 (-u)
    let w_C : ℝ := max 0 u
    let w_pos : ℝ := (t + η * h) / (1 + 2 * η)
    let w_neg : ℝ := ((1 + η) * h - t) / (1 + 2 * η)
    have hwA0 : 0 ≤ w_A := le_max_left 0 (-u)
    have hwC0 : 0 ≤ w_C := le_max_left 0 u
    have hwpos0 : 0 ≤ w_pos := div_nonneg (by dsimp only [t, h, u]; linarith) (le_of_lt hden_pos)
    have hwneg0 : 0 ≤ w_neg := div_nonneg (by dsimp only [t, h, u]; linarith) (le_of_lt hden_pos)
    have hwAC : w_A + w_C = |u| ∧ w_C - w_A = u := by
      dsimp only [w_A, w_C]
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0, max_eq_left (by linarith : -u ≤ 0), max_eq_right hu0]
        exact ⟨by ring, by ring⟩
      · rw [abs_of_nonpos hu0, max_eq_right (by linarith : 0 ≤ -u), max_eq_left hu0]
        exact ⟨by ring, by ring⟩
    have hwPN : w_pos + w_neg = h := by
      dsimp only [w_pos, w_neg]
      field_simp [ne_of_gt hden_pos]; ring
    have hwSum : w_A + w_C + w_pos + w_neg = 1 := by
      calc w_A + w_C + w_pos + w_neg = (w_A + w_C) + (w_pos + w_neg) := by ring
        _ = |u| + (1 - |u|) := by rw [hwAC.1, hwPN]
        _ = 1 := by ring
    have hwPN_le1 : w_pos + w_neg ≤ 1 := by
      rw [hwPN]; dsimp only [h]; linarith [abs_nonneg u]
    have hp_eq : p =
        w_A • a + w_C • c + w_pos • ((1 + η) • b - η • M) + w_neg • ((1 + η) • M - η • b) := by
      have hRHS : w_A • a + w_C • c + w_pos • ((1 + η) • b - η • M) +
          w_neg • ((1 + η) • M - η • b) =
          M + (u / 2) • d_CA + t • d_BM := by
        have h1 : w_A • a + w_C • c = (w_A + w_C) • M + ((w_C - w_A) / 2) • d_CA := by
          dsimp only [M, d_CA]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        have h2 : w_pos • ((1 + η) • b - η • M) + w_neg • ((1 + η) • M - η • b) =
            (w_pos + w_neg) • M + (w_pos * (1 + η) - w_neg * η) • d_BM := by
          dsimp only [d_BM]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        have h3 : w_pos * (1 + η) - w_neg * η = t := by
          dsimp only [w_pos, w_neg]
          field_simp [ne_of_gt hden_pos]; ring
        rw [add_assoc (w_A • a + w_C • c), h1, h2, hwAC.1, hwAC.2, hwPN, h3]
        dsimp only [h]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul] <;> ring
      rw [hRHS]
      exact (hRec p).symm
    have hq_tri : w_A • a + w_C • c + w_pos • b + w_neg • M ∈ triHull2D (a, b, c) := by
      have hConv := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
      have ha_m : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hb_m : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hc_m : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hM_m : M ∈ triHull2D (a, b, c) := by
        have hMeq : M = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c := by
          dsimp only [M]; rw [smul_add]
        rw [hMeq]
        exact hConv ha_m hc_m (by norm_num) (by norm_num) (by norm_num)
      rcases eq_or_lt_of_le (add_nonneg hwA0 hwC0) with hAC0 | hAC_pos
      · have hwA_z : w_A = 0 := by linarith
        have hwC_z : w_C = 0 := by linarith
        have hPN1 : w_pos + w_neg = 1 := by linarith
        rw [hwA_z, hwC_z, zero_smul, zero_smul, add_zero, zero_add]
        exact hConv hb_m hM_m hwpos0 hwneg0 hPN1
      · rcases eq_or_lt_of_le (add_nonneg hwpos0 hwneg0) with hPN0 | hPN_pos
        · have hwp_z : w_pos = 0 := by linarith
          have hwn_z : w_neg = 0 := by linarith
          have hAC1 : w_A + w_C = 1 := by linarith
          rw [hwp_z, hwn_z, zero_smul, zero_smul, add_zero, add_zero]
          exact hConv ha_m hc_m hwA0 hwC0 hAC1
        · let s1 := w_A + w_C
          let s2 := w_pos + w_neg
          let q1 := (w_A / s1) • a + (w_C / s1) • c
          let q2 := (w_pos / s2) • b + (w_neg / s2) • M
          have hq1 : q1 ∈ triHull2D (a, b, c) :=
            hConv ha_m hc_m (div_nonneg hwA0 (le_of_lt hAC_pos))
              (div_nonneg hwC0 (le_of_lt hAC_pos)) (by dsimp only [s1]; field_simp [ne_of_gt hAC_pos])
          have hq2 : q2 ∈ triHull2D (a, b, c) :=
            hConv hb_m hM_m (div_nonneg hwpos0 (le_of_lt hPN_pos))
              (div_nonneg hwneg0 (le_of_lt hPN_pos)) (by dsimp only [s2]; field_simp [ne_of_gt hPN_pos])
          have hcomb : w_A • a + w_C • c + w_pos • b + w_neg • M = s1 • q1 + s2 • q2 := by
            dsimp only [q1, q2, s1, s2]
            ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              smul_eq_mul] <;> field_simp [ne_of_gt hAC_pos, ne_of_gt hPN_pos] <;> ring
          rw [hcomb]
          exact hConv hq1 hq2 (le_of_lt hAC_pos) (le_of_lt hPN_pos) (by dsimp only [s1, s2]; linarith)
    have hDiff : p - (w_A • a + w_C • c + w_pos • b + w_neg • M) =
        (η * (w_pos - w_neg)) • d_BM := by
      conv_lhs => rw [hp_eq]
      dsimp only [d_BM]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    exact ⟨w_A, w_C, w_pos, w_neg, hwA0, hwC0, hwpos0, hwneg0, hwSum, hwPN_le1,
      hp_eq, hq_tri, hDiff⟩

  obtain ⟨η_C, hηC_pos, _, hRayC⟩ := hRaySep a b c x_next hDet0 hIncC
  have hDetCBA : det2D (b - c) (a - c) ≠ 0 := by
    have hAnti : det2D (b - c) (a - c) = -det2D (b - a) (c - a) := by
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    rw [hAnti]; exact neg_ne_zero.mpr hDet0
  have hTriCBA : triHull2D (c, b, a) = triHull2D (a, b, c) := by
    dsimp only [triHull2D]
    congr 1; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hIncA_symm : segment ℝ a x_prev ∩ triHull2D (c, b, a) ⊆ {a} := by
    rw [segment_symm ℝ a x_prev, hTriCBA]; exact hIncA
  have hDiamCBA : ∀ η : ℝ, sedp_earDiamond c b a η = sedp_earDiamond a b c η := by
    intro η
    ext p
    have hM_symm : (1 / 2 : ℝ) • (c + a) = (1 / 2 : ℝ) • (a + c) := by rw [add_comm]
    have hU_neg : sedp_earU c b a p = -sedp_earU a b c p := by
      dsimp only [sedp_earU]
      rw [hM_symm]
      have hden : det2D (a - c) (b - (1 / 2 : ℝ) • (a + c)) =
          -det2D (c - a) (b - (1 / 2 : ℝ) • (a + c)) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hden, div_neg]
    have hT_eq : sedp_earT c b a p = sedp_earT a b c p := by
      dsimp only [sedp_earT]
      rw [hM_symm]
      have hnum : det2D (a - c) (p - (1 / 2 : ℝ) • (a + c)) =
          -det2D (c - a) (p - (1 / 2 : ℝ) • (a + c)) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hden : det2D (a - c) (b - (1 / 2 : ℝ) • (a + c)) =
          -det2D (c - a) (b - (1 / 2 : ℝ) • (a + c)) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hnum, hden, neg_div_neg_eq]
    simp only [sedp_earDiamond, Set.mem_ofPred, hU_neg, hT_eq, abs_neg]
  obtain ⟨η_A, hηA_pos, _, hRayA_raw⟩ := hRaySep c b a x_prev hDetCBA hIncA_symm
  have hRayA : ∀ η : ℝ, 0 < η → η ≤ η_A →
      segment ℝ x_prev a ∩ sedp_earDiamond a b c η ⊆ {a} := by
    intro η hη0 hη_le
    rw [segment_symm ℝ x_prev a, ← hDiamCBA η]
    exact hRayA_raw η hη0 hη_le

  have ha_sq : ‖a‖ < 4 := (hNormLt4 a).mp (hInSq a (List.getElem_mem _))
  have hb_sq : ‖b‖ < 4 := (hNormLt4 b).mp (hInSq b (List.getElem_mem _))
  have hc_sq : ‖c‖ < 4 := (hNormLt4 c).mp (hInSq c (List.getElem_mem _))
  have hM_sq : ‖M‖ < 4 := by
    have hMeq : M = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c := by dsimp only [M]; rw [smul_add]
    rw [hMeq]
    calc ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c‖
        ≤ ‖(1 / 2 : ℝ) • a‖ + ‖(1 / 2 : ℝ) • c‖ := norm_add_le _ _
      _ = (1 / 2) * ‖a‖ + (1 / 2) * ‖c‖ := by
          rw [norm_smul, norm_smul]; norm_num
      _ < 4 := by linarith
  let m_BM : ℝ := max ‖b‖ ‖M‖
  have hm_BM_lt4 : m_BM < 4 := max_lt hb_sq hM_sq
  let η_sq : ℝ := (4 - m_BM) / (2 * ‖d_BM‖ + 1)
  have hη_sq_pos : 0 < η_sq :=
    div_pos (by linarith) (by linarith [norm_nonneg d_BM])

  have hNonIncClear : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ)),
      (∀ e ∈ L, Disjoint (segment ℝ e.1 e.2) (triHull2D (a, b, c))) →
      ∃ η_L : ℝ, 0 < η_L ∧
        ∀ η : ℝ, 0 < η → η ≤ η_L →
          ∀ e ∈ L, Disjoint (segment ℝ e.1 e.2) (sedp_earDiamond a b c η) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨1 / 4, by norm_num, fun _ _ _ _ he => False.elim (List.not_mem_nil he)⟩
    | cons e es ih =>
      intro hDisjAll
      have hDisj_e : Disjoint (segment ℝ e.1 e.2) (triHull2D (a, b, c)) :=
        hDisjAll e List.mem_cons_self
      obtain ⟨η_es, hη_es_pos, hClear_es⟩ :=
        ih (fun e' he' => hDisjAll e' (List.mem_cons_of_mem e he'))
      have hCompSeg : IsCompact (segment ℝ e.1 e.2) := by
        rw [← convexHull_pair]
        exact Set.Finite.isCompact_convexHull ℝ ({e.1, e.2} : Set (ℝ × ℝ)).toFinite
      have hCompTri : IsCompact (triHull2D (a, b, c)) :=
        Set.Finite.isCompact_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)).toFinite
      have hNeSeg : (segment ℝ e.1 e.2).Nonempty := ⟨e.1, left_mem_segment ℝ e.1 e.2⟩
      have hNeTri : (triHull2D (a, b, c)).Nonempty :=
        ⟨a, subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)⟩
      obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hMin⟩ :=
        (hCompSeg.prod hCompTri).exists_isMinOn (hNeSeg.prod hNeTri) continuous_dist.continuousOn
      have hMin' : ∀ x ∈ segment ℝ e.1 e.2, ∀ y ∈ triHull2D (a, b, c),
          dist x₀ y₀ ≤ dist x y :=
        fun x hx y hy => isMinOn_iff.mp hMin (x, y) ⟨hx, hy⟩
      have hxy_ne : x₀ ≠ y₀ := by
        intro hEq; rw [hEq] at hx₀; exact Set.disjoint_left.mp hDisj_e hx₀ hy₀
      let d_e : ℝ := dist x₀ y₀
      have hd_pos : 0 < d_e := dist_pos.mpr hxy_ne
      let η_e : ℝ := d_e / (2 * ‖d_BM‖ + 1)
      have hη_e_pos : 0 < η_e := div_pos hd_pos (by linarith [norm_nonneg d_BM])
      refine ⟨min η_e η_es, lt_min hη_e_pos hη_es_pos, ?_⟩
      intro η hη0 hη_le e' he'
      rcases List.mem_cons.mp he' with rfl | hes
      · rw [Set.disjoint_left]
        intro p hp_seg hp_diam
        obtain ⟨w_A, w_C, w_pos, w_neg, _, _, hwpos0, hwneg0, _, hwPN_le1, _, hq_tri, hDiff⟩ :=
          hDiamDecomp η p hη0 hp_diam
        let q_tri := w_A • a + w_C • c + w_pos • b + w_neg • M
        have hd_le : d_e ≤ dist p q_tri := hMin' p hp_seg q_tri hq_tri
        have hw_abs : |w_pos - w_neg| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hη_le_e : η ≤ η_e := le_trans hη_le (min_le_left _ _)
        have hη_mul : η * (2 * ‖d_BM‖ + 1) ≤ d_e :=
          (le_div_iff₀ (by linarith [norm_nonneg d_BM] : 0 < 2 * ‖d_BM‖ + 1)).mp hη_le_e
        have hdist_lt : dist p q_tri < d_e := by
          rw [dist_eq_norm, hDiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hη0]
          have h1 : η * |w_pos - w_neg| * ‖d_BM‖ ≤ η * 1 * ‖d_BM‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw_abs (le_of_lt hη0)) (norm_nonneg d_BM)
          linarith [norm_nonneg d_BM]
        linarith
      · exact hClear_es η hη0 (le_trans hη_le (min_le_right _ _)) e' hes
  obtain ⟨η_ni, hη_ni_pos, hClearNonInc⟩ := hNonIncClear nonInc hDisjNonInc

  let η : ℝ := min (1 / 4) (min η_sq (min η_C (min η_A η_ni)))
  have hη_pos : 0 < η :=
    lt_min (by norm_num)
      (lt_min hη_sq_pos (lt_min hηC_pos (lt_min hηA_pos hη_ni_pos)))
  have hη_le_sq : η ≤ η_sq := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le_C : η ≤ η_C :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_le_A : η ≤ η_A :=
    le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hη_le_ni : η ≤ η_ni :=
    le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

  have hη_dBM_lt : η * ‖d_BM‖ < 4 - m_BM := by
    have hmul : η * (2 * ‖d_BM‖ + 1) ≤ 4 - m_BM :=
      (le_div_iff₀ (by linarith [norm_nonneg d_BM] : 0 < 2 * ‖d_BM‖ + 1)).mp hη_le_sq
    linarith [norm_nonneg d_BM]
  let E_pos : ℝ × ℝ := (1 + η) • b - η • M
  let E_neg : ℝ × ℝ := (1 + η) • M - η • b
  have hEpos_sq : ‖E_pos‖ < 4 := by
    have hEq : E_pos = b + η • d_BM := by
      dsimp only [E_pos, d_BM]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have h1 : ‖b + η • d_BM‖ ≤ ‖b‖ + ‖η • d_BM‖ := norm_add_le _ _
    have h2 : ‖η • d_BM‖ = η * ‖d_BM‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
    have h3 : ‖b‖ ≤ m_BM := le_max_left ‖b‖ ‖M‖
    rw [hEq]; linarith
  have hEneg_sq : ‖E_neg‖ < 4 := by
    have hEq : E_neg = M + (-η) • d_BM := by
      dsimp only [E_neg, d_BM]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have h1 : ‖M + (-η) • d_BM‖ ≤ ‖M‖ + ‖(-η) • d_BM‖ := norm_add_le _ _
    have h2 : ‖(-η) • d_BM‖ = η * ‖d_BM‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
    have h3 : ‖M‖ ≤ m_BM := le_max_right ‖b‖ ‖M‖
    rw [hEq]; linarith
  have hDiamInOpenSq4 : ∀ p ∈ sedp_earDiamond a b c η, ‖p‖ < 4 := by
    intro p hp
    obtain ⟨w_A, w_C, w_pos, w_neg, hwA0, hwC0, hwpos0, hwneg0, hwSum, _, hp_eq, _, _⟩ :=
      hDiamDecomp η p hη_pos hp
    let m4 : ℝ := max (max ‖a‖ ‖c‖) (max ‖E_pos‖ ‖E_neg‖)
    have hm4_lt : m4 < 4 := max_lt (max_lt ha_sq hc_sq) (max_lt hEpos_sq hEneg_sq)
    have hha : ‖a‖ ≤ m4 := le_trans (le_max_left _ _) (le_max_left _ _)
    have hhc : ‖c‖ ≤ m4 := le_trans (le_max_right _ _) (le_max_left _ _)
    have hhp : ‖E_pos‖ ≤ m4 := le_trans (le_max_left _ _) (le_max_right _ _)
    have hhn : ‖E_neg‖ ≤ m4 := le_trans (le_max_right _ _) (le_max_right _ _)
    have htri1 : ‖w_A • a + w_C • c + w_pos • E_pos + w_neg • E_neg‖ ≤
        ‖w_A • a + w_C • c + w_pos • E_pos‖ + ‖w_neg • E_neg‖ := norm_add_le _ _
    have htri2 : ‖w_A • a + w_C • c + w_pos • E_pos‖ ≤
        ‖w_A • a + w_C • c‖ + ‖w_pos • E_pos‖ := norm_add_le _ _
    have htri3 : ‖w_A • a + w_C • c‖ ≤ ‖w_A • a‖ + ‖w_C • c‖ := norm_add_le _ _
    have hns1 : ‖w_A • a‖ = w_A * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg hwA0]
    have hns2 : ‖w_C • c‖ = w_C * ‖c‖ := by rw [norm_smul, Real.norm_of_nonneg hwC0]
    have hns3 : ‖w_pos • E_pos‖ = w_pos * ‖E_pos‖ := by
      rw [norm_smul, Real.norm_of_nonneg hwpos0]
    have hns4 : ‖w_neg • E_neg‖ = w_neg * ‖E_neg‖ := by
      rw [norm_smul, Real.norm_of_nonneg hwneg0]
    have hb1 : w_A * ‖a‖ ≤ w_A * m4 := mul_le_mul_of_nonneg_left hha hwA0
    have hb2 : w_C * ‖c‖ ≤ w_C * m4 := mul_le_mul_of_nonneg_left hhc hwC0
    have hb3 : w_pos * ‖E_pos‖ ≤ w_pos * m4 := mul_le_mul_of_nonneg_left hhp hwpos0
    have hb4 : w_neg * ‖E_neg‖ ≤ w_neg * m4 := mul_le_mul_of_nonneg_left hhn hwneg0
    have hsum_m4 : w_A * m4 + w_C * m4 + w_pos * m4 + w_neg * m4 = m4 := by
      calc w_A * m4 + w_C * m4 + w_pos * m4 + w_neg * m4
          = (w_A + w_C + w_pos + w_neg) * m4 := by ring
        _ = m4 := by rw [hwSum, one_mul]
    rw [hp_eq]; linarith

  
  
  
  have h1pη : 0 < 1 + η := by linarith
  have hη1pη : 0 < η * (1 + η) := mul_pos hη_pos h1pη
  have hPhi_le_lo : ∀ h t : ℝ, 0 ≤ h → t ≤ -η * h → sedp_phiEar η h t = t := by
    intro h t hh ht
    unfold sedp_phiEar
    rw [max_eq_left (by nlinarith : t + η * h ≤ 0),
        max_eq_left (by nlinarith : t - h ≤ 0),
        max_eq_left (by nlinarith : t - (1 + η) * h ≤ 0)]
    ring
  have hPhi_mid1 : ∀ h t : ℝ, 0 ≤ h → -η * h ≤ t → t ≤ h →
      sedp_phiEar η h t = η * (t - h) / (1 + η) := by
    intro h t hh ht1 ht2
    unfold sedp_phiEar
    rw [max_eq_right (by linarith : 0 ≤ t + η * h),
        max_eq_left (by linarith : t - h ≤ 0),
        max_eq_left (by nlinarith : t - (1 + η) * h ≤ 0)]
    field_simp [ne_of_gt h1pη]; ring
  have hPhi_mid2 : ∀ h t : ℝ, 0 ≤ h → h ≤ t → t ≤ (1 + η) * h →
      sedp_phiEar η h t = (1 + η) * (t - h) / η := by
    intro h t hh ht1 ht2
    unfold sedp_phiEar
    rw [max_eq_right (by nlinarith : 0 ≤ t + η * h),
        max_eq_right (by linarith : 0 ≤ t - h),
        max_eq_left (by linarith : t - (1 + η) * h ≤ 0)]
    field_simp [ne_of_gt hη_pos, ne_of_gt h1pη]; ring
  have hPhi_ge_hi : ∀ h t : ℝ, 0 ≤ h → (1 + η) * h ≤ t → sedp_phiEar η h t = t := by
    intro h t hh ht
    unfold sedp_phiEar
    rw [max_eq_right (by nlinarith : 0 ≤ t + η * h),
        max_eq_right (by nlinarith : 0 ≤ t - h),
        max_eq_right (by linarith : 0 ≤ t - (1 + η) * h)]
    field_simp [ne_of_gt hη_pos, ne_of_gt h1pη]; ring
  have hPhiInv_le_lo : ∀ h w : ℝ, 0 ≤ h → w ≤ -η * h → sedp_phiEarInv η h w = w := by
    intro h w hh hw
    unfold sedp_phiEarInv
    rw [max_eq_left (by linarith : w + η * h ≤ 0),
        max_eq_left (by nlinarith : w ≤ 0),
        max_eq_left (by nlinarith : w - (1 + η) * h ≤ 0)]
    ring
  have hPhiInv_mid1 : ∀ h w : ℝ, 0 ≤ h → -η * h ≤ w → w ≤ 0 →
      sedp_phiEarInv η h w = (1 + η) * w / η + h := by
    intro h w hh hw1 hw2
    unfold sedp_phiEarInv
    rw [max_eq_right (by linarith : 0 ≤ w + η * h),
        max_eq_left hw2,
        max_eq_left (by nlinarith : w - (1 + η) * h ≤ 0)]
    field_simp [ne_of_gt hη_pos]; ring
  have hPhiInv_mid2 : ∀ h w : ℝ, 0 ≤ h → 0 ≤ w → w ≤ (1 + η) * h →
      sedp_phiEarInv η h w = η * w / (1 + η) + h := by
    intro h w hh hw1 hw2
    unfold sedp_phiEarInv
    rw [max_eq_right (by nlinarith : 0 ≤ w + η * h),
        max_eq_right hw1,
        max_eq_left (by linarith : w - (1 + η) * h ≤ 0)]
    field_simp [ne_of_gt hη_pos, ne_of_gt h1pη]; ring
  have hPhiInv_ge_hi : ∀ h w : ℝ, 0 ≤ h → (1 + η) * h ≤ w → sedp_phiEarInv η h w = w := by
    intro h w hh hw
    unfold sedp_phiEarInv
    rw [max_eq_right (by nlinarith : 0 ≤ w + η * h),
        max_eq_right (by nlinarith : 0 ≤ w),
        max_eq_right (by linarith : 0 ≤ w - (1 + η) * h)]
    field_simp [ne_of_gt hη_pos, ne_of_gt h1pη]; ring
  have hPhi_left_inv : ∀ h t : ℝ, 0 ≤ h → sedp_phiEarInv η h (sedp_phiEar η h t) = t := by
    intro h t hh
    rcases le_total t (-η * h) with ht1 | ht1
    · rw [hPhi_le_lo h t hh ht1, hPhiInv_le_lo h t hh ht1]
    · rcases le_total t h with ht2 | ht2
      · rw [hPhi_mid1 h t hh ht1 ht2]
        have hw1 : -η * h ≤ η * (t - h) / (1 + η) := by
          rw [le_div_iff₀ h1pη]; nlinarith
        have hw2 : η * (t - h) / (1 + η) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt h1pη)
        rw [hPhiInv_mid1 h _ hh hw1 hw2]
        field_simp [ne_of_gt hη_pos, ne_of_gt h1pη]; ring
      · rcases le_total t ((1 + η) * h) with ht3 | ht3
        · rw [hPhi_mid2 h t hh ht2 ht3]
          have hw1 : 0 ≤ (1 + η) * (t - h) / η :=
            div_nonneg (by nlinarith) (le_of_lt hη_pos)
          have hw2 : (1 + η) * (t - h) / η ≤ (1 + η) * h := by
            rw [div_le_iff₀ hη_pos]; nlinarith
          rw [hPhiInv_mid2 h _ hh hw1 hw2]
          field_simp [ne_of_gt hη_pos, ne_of_gt h1pη]; ring
        · rw [hPhi_ge_hi h t hh ht3, hPhiInv_ge_hi h t hh ht3]
  have hPhi_right_inv : ∀ h w : ℝ, 0 ≤ h → sedp_phiEar η h (sedp_phiEarInv η h w) = w := by
    intro h w hh
    rcases le_total w (-η * h) with hw1 | hw1
    · rw [hPhiInv_le_lo h w hh hw1, hPhi_le_lo h w hh hw1]
    · rcases le_total w 0 with hw2 | hw2
      · rw [hPhiInv_mid1 h w hh hw1 hw2]
        have ht1 : -η * h ≤ (1 + η) * w / η + h := by
          have : -(1 + η) * h ≤ (1 + η) * w / η := by rw [le_div_iff₀ hη_pos]; nlinarith
          linarith
        have ht2 : (1 + η) * w / η + h ≤ h := by
          have : (1 + η) * w / η ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hη_pos)
          linarith
        rw [hPhi_mid1 h _ hh ht1 ht2]
        field_simp [ne_of_gt hη_pos, ne_of_gt h1pη]; ring
      · rcases le_total w ((1 + η) * h) with hw3 | hw3
        · rw [hPhiInv_mid2 h w hh hw2 hw3]
          have ht1 : h ≤ η * w / (1 + η) + h := by
            have : 0 ≤ η * w / (1 + η) := div_nonneg (by nlinarith) (le_of_lt h1pη)
            linarith
          have ht2 : η * w / (1 + η) + h ≤ (1 + η) * h := by
            have : η * w / (1 + η) ≤ η * h := by rw [div_le_iff₀ h1pη]; nlinarith
            linarith
          rw [hPhi_mid2 h _ hh ht1 ht2]
          field_simp [ne_of_gt hη_pos, ne_of_gt h1pη]; ring
        · rw [hPhiInv_ge_hi h w hh hw3, hPhi_ge_hi h w hh hw3]
  have hPhi_zero_h : ∀ t : ℝ, sedp_phiEar η 0 t = t := by
    intro t
    rcases le_total t 0 with ht | ht
    · exact hPhi_le_lo 0 t le_rfl (by linarith)
    · exact hPhi_ge_hi 0 t le_rfl (by linarith)
  have hPhiInv_zero_h : ∀ w : ℝ, sedp_phiEarInv η 0 w = w := by
    intro w
    rcases le_total w 0 with hw | hw
    · exact hPhiInv_le_lo 0 w le_rfl (by linarith)
    · exact hPhiInv_ge_hi 0 w le_rfl (by linarith)
  have hPhi_maps : ∀ h t : ℝ, 0 ≤ h → -η * h ≤ t → t ≤ (1 + η) * h →
      -η * h ≤ sedp_phiEar η h t ∧ sedp_phiEar η h t ≤ (1 + η) * h := by
    intro h t hh ht1 ht2
    rcases le_total t h with hth | hth
    · rw [hPhi_mid1 h t hh ht1 hth]
      refine ⟨by rw [le_div_iff₀ h1pη]; nlinarith, ?_⟩
      have : η * (t - h) / (1 + η) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt h1pη)
      nlinarith
    · rw [hPhi_mid2 h t hh hth ht2]
      refine ⟨?_, by rw [div_le_iff₀ hη_pos]; nlinarith⟩
      have : 0 ≤ (1 + η) * (t - h) / η := div_nonneg (by nlinarith) (le_of_lt hη_pos)
      nlinarith
  have hPhiInv_maps : ∀ h w : ℝ, 0 ≤ h → -η * h ≤ w → w ≤ (1 + η) * h →
      -η * h ≤ sedp_phiEarInv η h w ∧ sedp_phiEarInv η h w ≤ (1 + η) * h := by
    intro h w hh hw1 hw2
    rcases le_total w 0 with hw0 | hw0
    · rw [hPhiInv_mid1 h w hh hw1 hw0]
      have hlo : -(1 + η) * h ≤ (1 + η) * w / η := by rw [le_div_iff₀ hη_pos]; nlinarith
      have hhi : (1 + η) * w / η ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hη_pos)
      exact ⟨by linarith, by nlinarith⟩
    · rw [hPhiInv_mid2 h w hh hw0 hw2]
      have hlo : 0 ≤ η * w / (1 + η) := div_nonneg (by nlinarith) (le_of_lt h1pη)
      have hhi : η * w / (1 + η) ≤ η * h := by rw [div_le_iff₀ h1pη]; nlinarith
      exact ⟨by nlinarith, by linarith⟩

  let ψ : ℝ × ℝ → ℝ × ℝ := sedp_psiEar a b c η
  let ψ_inv : ℝ × ℝ → ℝ × ℝ := sedp_psiEarInv a b c η
  have hPsi_left_inv : ∀ p : ℝ × ℝ, ψ_inv (ψ p) = p := by
    intro p
    dsimp only [ψ, ψ_inv, sedp_psiEar, sedp_psiEarInv]
    change (let h := max 0 (1 - |sedp_earU a b c p|)
            let t := sedp_earT a b c p
            let q := p + (sedp_phiEar η h t - t) • d_BM
            let h' := max 0 (1 - |sedp_earU a b c q|)
            let t' := sedp_earT a b c q
            q + (sedp_phiEarInv η h' t' - t') • d_BM) = p
    dsimp only
    rw [hUShift p _, hTShift p _, add_sub_cancel,
        hPhi_left_inv _ _ (le_max_left 0 _)]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
  have hPsi_right_inv : ∀ q : ℝ × ℝ, ψ (ψ_inv q) = q := by
    intro q
    dsimp only [ψ, ψ_inv, sedp_psiEar, sedp_psiEarInv]
    change (let h := max 0 (1 - |sedp_earU a b c q|)
            let t := sedp_earT a b c q
            let p := q + (sedp_phiEarInv η h t - t) • d_BM
            let h' := max 0 (1 - |sedp_earU a b c p|)
            let t' := sedp_earT a b c p
            p + (sedp_phiEar η h' t' - t') • d_BM) = q
    dsimp only
    rw [hUShift q _, hTShift q _, add_sub_cancel,
        hPhi_right_inv _ _ (le_max_left 0 _)]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
  have hPsi_fix_not_diam : ∀ p : ℝ × ℝ, p ∉ sedp_earDiamond a b c η → ψ p = p := by
    intro p hp_not
    dsimp only [ψ, sedp_psiEar]
    suffices hEq : sedp_phiEar η (max 0 (1 - |sedp_earU a b c p|)) (sedp_earT a b c p) =
        sedp_earT a b c p by
      rw [hEq, sub_self, zero_smul, add_zero]
    by_cases hu : |sedp_earU a b c p| ≤ 1
    · have hh : max 0 (1 - |sedp_earU a b c p|) = 1 - |sedp_earU a b c p| :=
        max_eq_right (by linarith)
      rw [hh]
      by_cases ht1 : -η * (1 - |sedp_earU a b c p|) ≤ sedp_earT a b c p
      · have ht2 : ¬ (sedp_earT a b c p ≤ (1 + η) * (1 - |sedp_earU a b c p|)) :=
          fun ht2 => hp_not ⟨hu, ht1, ht2⟩
        exact hPhi_ge_hi _ _ (by linarith) (le_of_lt (lt_of_not_ge ht2))
      · exact hPhi_le_lo _ _ (by linarith) (le_of_lt (lt_of_not_ge ht1))
    · have hh0 : max 0 (1 - |sedp_earU a b c p|) = 0 := max_eq_left (by linarith)
      rw [hh0, hPhi_zero_h]
  have hPsiInv_fix_not_diam : ∀ q : ℝ × ℝ, q ∉ sedp_earDiamond a b c η → ψ_inv q = q := by
    intro q hq_not
    dsimp only [ψ_inv, sedp_psiEarInv]
    suffices hEq : sedp_phiEarInv η (max 0 (1 - |sedp_earU a b c q|)) (sedp_earT a b c q) =
        sedp_earT a b c q by
      rw [hEq, sub_self, zero_smul, add_zero]
    by_cases hu : |sedp_earU a b c q| ≤ 1
    · have hh : max 0 (1 - |sedp_earU a b c q|) = 1 - |sedp_earU a b c q| :=
        max_eq_right (by linarith)
      rw [hh]
      by_cases hw1 : -η * (1 - |sedp_earU a b c q|) ≤ sedp_earT a b c q
      · have hw2 : ¬ (sedp_earT a b c q ≤ (1 + η) * (1 - |sedp_earU a b c q|)) :=
          fun hw2 => hq_not ⟨hu, hw1, hw2⟩
        exact hPhiInv_ge_hi _ _ (by linarith) (le_of_lt (lt_of_not_ge hw2))
      · exact hPhiInv_le_lo _ _ (by linarith) (le_of_lt (lt_of_not_ge hw1))
    · have hh0 : max 0 (1 - |sedp_earU a b c q|) = 0 := max_eq_left (by linarith)
      rw [hh0, hPhiInv_zero_h]
  have hUa : sedp_earU a b c a = -1 := by
    have ha_eq : a = M + (-1 / 2 : ℝ) • d_CA + (0 : ℝ) • d_BM := by
      dsimp only [M, d_CA, d_BM]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have h := hUEval (-1) 0; rwa [← ha_eq] at h
  have hUc : sedp_earU a b c c = 1 := by
    have hc_eq : c = M + (1 / 2 : ℝ) • d_CA + (0 : ℝ) • d_BM := by
      dsimp only [M, d_CA, d_BM]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have h := hUEval 1 0; rwa [← hc_eq] at h
  have hPsi_a : ψ a = a := by
    dsimp only [ψ, sedp_psiEar]
    rw [hUa, abs_neg, abs_one, sub_self, max_self, hPhi_zero_h, sub_self, zero_smul, add_zero]
  have hPsi_c : ψ c = c := by
    dsimp only [ψ, sedp_psiEar]
    rw [hUc, abs_one, sub_self, max_self, hPhi_zero_h, sub_self, zero_smul, add_zero]

  have hPsi_maps_diam : ∀ p ∈ sedp_earDiamond a b c η, ψ p ∈ sedp_earDiamond a b c η := by
    intro p ⟨hu, ht1, ht2⟩
    dsimp only [sedp_earDiamond, ψ, sedp_psiEar]
    change |sedp_earU a b c (p + _ • d_BM)| ≤ 1 ∧
      -η * (1 - |sedp_earU a b c (p + _ • d_BM)|) ≤ sedp_earT a b c (p + _ • d_BM) ∧
      sedp_earT a b c (p + _ • d_BM) ≤ (1 + η) * (1 - |sedp_earU a b c (p + _ • d_BM)|)
    rw [hUShift p _, hTShift p _, add_sub_cancel]
    have hh : max 0 (1 - |sedp_earU a b c p|) = 1 - |sedp_earU a b c p| :=
      max_eq_right (by linarith)
    rw [hh]
    exact ⟨hu, hPhi_maps _ _ (by linarith) ht1 ht2⟩
  have hPsiInv_maps_diam : ∀ q ∈ sedp_earDiamond a b c η, ψ_inv q ∈ sedp_earDiamond a b c η := by
    intro q ⟨hu, hw1, hw2⟩
    dsimp only [sedp_earDiamond, ψ_inv, sedp_psiEarInv]
    change |sedp_earU a b c (q + _ • d_BM)| ≤ 1 ∧
      -η * (1 - |sedp_earU a b c (q + _ • d_BM)|) ≤ sedp_earT a b c (q + _ • d_BM) ∧
      sedp_earT a b c (q + _ • d_BM) ≤ (1 + η) * (1 - |sedp_earU a b c (q + _ • d_BM)|)
    rw [hUShift q _, hTShift q _, add_sub_cancel]
    have hh : max 0 (1 - |sedp_earU a b c q|) = 1 - |sedp_earU a b c q| :=
      max_eq_right (by linarith)
    rw [hh]
    exact ⟨hu, hPhiInv_maps _ _ (by linarith) hw1 hw2⟩
  have hMaps_ψ : Set.MapsTo ψ (closedSquare2 4) (closedSquare2 4) := by
    intro p hp
    by_cases hpd : p ∈ sedp_earDiamond a b c η
    · exact (hClosedSq4 (ψ p)).mpr (le_of_lt (hDiamInOpenSq4 (ψ p) (hPsi_maps_diam p hpd)))
    · rw [hPsi_fix_not_diam p hpd]; exact hp
  have hMaps_ψ_inv : Set.MapsTo ψ_inv (closedSquare2 4) (closedSquare2 4) := by
    intro q hq
    by_cases hqd : q ∈ sedp_earDiamond a b c η
    · exact (hClosedSq4 (ψ_inv q)).mpr
        (le_of_lt (hDiamInOpenSq4 (ψ_inv q) (hPsiInv_maps_diam q hqd)))
    · rw [hPsiInv_fix_not_diam q hqd]; exact hq
  have hBdryFix_ψ : ∀ p ∈ closedSquare2 4, max (|p.1|) (|p.2|) = 4 → ψ p = p := by
    intro p _ hmax4
    apply hPsi_fix_not_diam p
    intro hpd
    have hlt := hDiamInOpenSq4 p hpd
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hmax4] at hlt
    exact lt_irrefl 4 hlt

  obtain ⟨hBase, hScale, hBin, hMkHomeo, _⟩ := hToolkit
  have hConst : ∀ c₀ : ℝ, IsPAScalarSq4 (fun _ => c₀) := by
    intro c₀
    have h := hBase 0 0 c₀
    simpa only [zero_mul, add_zero, zero_add] using h
  have hFst : IsPAScalarSq4 (fun p => p.1) := by
    simpa only [one_mul, zero_mul, add_zero] using hBase 1 0 0
  have hSnd : IsPAScalarSq4 (fun p => p.2) := by
    simpa only [zero_mul, one_mul, zero_add, add_zero] using hBase 0 1 0
  have hPA_U : IsPAScalarSq4 (sedp_earU a b c) := by
    have hEq : sedp_earU a b c = fun p : ℝ × ℝ =>
        (2 * d_BM.2 / det2D d_CA d_BM) * p.1 +
        (-2 * d_BM.1 / det2D d_CA d_BM) * p.2 +
        (2 * (-M.1 * d_BM.2 + M.2 * d_BM.1) / det2D d_CA d_BM) := by
      funext p
      dsimp only [sedp_earU]
      change 2 * det2D (p - M) d_BM / det2D d_CA d_BM = _
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hEq]; exact hBase _ _ _
  have hPA_T : IsPAScalarSq4 (sedp_earT a b c) := by
    have hEq : sedp_earT a b c = fun p : ℝ × ℝ =>
        (-d_CA.2 / det2D d_CA d_BM) * p.1 +
        (d_CA.1 / det2D d_CA d_BM) * p.2 +
        ((d_CA.2 * M.1 - d_CA.1 * M.2) / det2D d_CA d_BM) := by
      funext p
      dsimp only [sedp_earT]
      change det2D d_CA (p - M) / det2D d_CA d_BM = _
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hEq]; exact hBase _ _ _
  have hPA_absU : IsPAScalarSq4 (fun p => |sedp_earU a b c p|) := by
    have hEq : (fun p => |sedp_earU a b c p|) =
        (fun p => max (sedp_earU a b c p) ((-1 : ℝ) * sedp_earU a b c p)) := by
      funext p; rw [abs_eq_max_neg, neg_eq_neg_one_mul]
    rw [hEq]
    exact (hBin _ _ hPA_U (hScale (-1) _ hPA_U)).2.2.1
  have hPA_h : IsPAScalarSq4 (fun p => max 0 (1 - |sedp_earU a b c p|)) :=
    (hBin _ _ (hConst 0) ((hBin _ _ (hConst 1) hPA_absU).2.1)).2.2.1
  have hPA_delta : IsPAScalarSq4 (fun p =>
      sedp_phiEar η (max 0 (1 - |sedp_earU a b c p|)) (sedp_earT a b c p) - sedp_earT a b c p) := by
    have hm1 : IsPAScalarSq4 (fun p =>
        max 0 (sedp_earT a b c p + η * max 0 (1 - |sedp_earU a b c p|))) :=
      (hBin _ _ (hConst 0) ((hBin _ _ hPA_T (hScale η _ hPA_h)).1)).2.2.1
    have hm2 : IsPAScalarSq4 (fun p =>
        max 0 (sedp_earT a b c p - max 0 (1 - |sedp_earU a b c p|))) :=
      (hBin _ _ (hConst 0) ((hBin _ _ hPA_T hPA_h).2.1)).2.2.1
    have hm3 : IsPAScalarSq4 (fun p =>
        max 0 (sedp_earT a b c p - (1 + η) * max 0 (1 - |sedp_earU a b c p|))) :=
      (hBin _ _ (hConst 0) ((hBin _ _ hPA_T (hScale (1 + η) _ hPA_h)).2.1)).2.2.1
    have hEq : (fun p =>
        sedp_phiEar η (max 0 (1 - |sedp_earU a b c p|)) (sedp_earT a b c p) - sedp_earT a b c p) =
        fun p =>
          ((-1 / (1 + η)) * max 0 (sedp_earT a b c p + η * max 0 (1 - |sedp_earU a b c p|)) +
           ((1 + 2 * η) / (η * (1 + η))) *
             max 0 (sedp_earT a b c p - max 0 (1 - |sedp_earU a b c p|))) -
          (1 / η) * max 0 (sedp_earT a b c p - (1 + η) * max 0 (1 - |sedp_earU a b c p|)) := by
      funext p; unfold sedp_phiEar; ring
    rw [hEq]
    exact (hBin _ _
      ((hBin _ _ (hScale (-1 / (1 + η)) _ hm1)
        (hScale ((1 + 2 * η) / (η * (1 + η))) _ hm2)).1)
      (hScale (1 / η) _ hm3)).2.1
  have hPA_delta_inv : IsPAScalarSq4 (fun q =>
      sedp_phiEarInv η (max 0 (1 - |sedp_earU a b c q|)) (sedp_earT a b c q) - sedp_earT a b c q) := by
    have hm1 : IsPAScalarSq4 (fun q =>
        max 0 (sedp_earT a b c q + η * max 0 (1 - |sedp_earU a b c q|))) :=
      (hBin _ _ (hConst 0) ((hBin _ _ hPA_T (hScale η _ hPA_h)).1)).2.2.1
    have hm2 : IsPAScalarSq4 (fun q => max 0 (sedp_earT a b c q)) :=
      (hBin _ _ (hConst 0) hPA_T).2.2.1
    have hm3 : IsPAScalarSq4 (fun q =>
        max 0 (sedp_earT a b c q - (1 + η) * max 0 (1 - |sedp_earU a b c q|))) :=
      (hBin _ _ (hConst 0) ((hBin _ _ hPA_T (hScale (1 + η) _ hPA_h)).2.1)).2.2.1
    have hEq : (fun q =>
        sedp_phiEarInv η (max 0 (1 - |sedp_earU a b c q|)) (sedp_earT a b c q) - sedp_earT a b c q) =
        fun q =>
          ((1 / η) * max 0 (sedp_earT a b c q + η * max 0 (1 - |sedp_earU a b c q|)) -
           ((1 + 2 * η) / (η * (1 + η))) * max 0 (sedp_earT a b c q)) +
          (1 / (1 + η)) * max 0 (sedp_earT a b c q - (1 + η) * max 0 (1 - |sedp_earU a b c q|)) := by
      funext q; unfold sedp_phiEarInv; ring
    rw [hEq]
    exact (hBin _ _
      ((hBin _ _ (hScale (1 / η) _ hm1)
        (hScale ((1 + 2 * η) / (η * (1 + η))) _ hm2)).2.1)
      (hScale (1 / (1 + η)) _ hm3)).1
  have hPA_ψ1 : IsPAScalarSq4 (fun p => (ψ p).1) := by
    have hEq : (fun p => (ψ p).1) = fun p =>
        p.1 + d_BM.1 * (sedp_phiEar η (max 0 (1 - |sedp_earU a b c p|)) (sedp_earT a b c p) -
          sedp_earT a b c p) := by
      funext p; dsimp only [ψ, sedp_psiEar, M, d_BM]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    rw [hEq]; exact (hBin _ _ hFst (hScale d_BM.1 _ hPA_delta)).1
  have hPA_ψ2 : IsPAScalarSq4 (fun p => (ψ p).2) := by
    have hEq : (fun p => (ψ p).2) = fun p =>
        p.2 + d_BM.2 * (sedp_phiEar η (max 0 (1 - |sedp_earU a b c p|)) (sedp_earT a b c p) -
          sedp_earT a b c p) := by
      funext p; dsimp only [ψ, sedp_psiEar, M, d_BM]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    rw [hEq]; exact (hBin _ _ hSnd (hScale d_BM.2 _ hPA_delta)).1
  have hPA_ψinv1 : IsPAScalarSq4 (fun q => (ψ_inv q).1) := by
    have hEq : (fun q => (ψ_inv q).1) = fun q =>
        q.1 + d_BM.1 * (sedp_phiEarInv η (max 0 (1 - |sedp_earU a b c q|)) (sedp_earT a b c q) -
          sedp_earT a b c q) := by
      funext q; dsimp only [ψ_inv, sedp_psiEarInv, M, d_BM]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    rw [hEq]; exact (hBin _ _ hFst (hScale d_BM.1 _ hPA_delta_inv)).1
  have hPA_ψinv2 : IsPAScalarSq4 (fun q => (ψ_inv q).2) := by
    have hEq : (fun q => (ψ_inv q).2) = fun q =>
        q.2 + d_BM.2 * (sedp_phiEarInv η (max 0 (1 - |sedp_earU a b c q|)) (sedp_earT a b c q) -
          sedp_earT a b c q) := by
      funext q; dsimp only [ψ_inv, sedp_psiEarInv, M, d_BM]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    rw [hEq]; exact (hBin _ _ hSnd (hScale d_BM.2 _ hPA_delta_inv)).1
  have hPAHomeo : IsPAHomeoSq4 ψ ψ_inv :=
    hMkHomeo ψ ψ_inv hPA_ψ1 hPA_ψ2 hPA_ψinv1 hPA_ψinv2 hMaps_ψ hMaps_ψ_inv
      (fun p _ => hPsi_left_inv p) (fun q _ => hPsi_right_inv q) hBdryFix_ψ

  
  
  
  have hImgEar : ψ '' (segment ℝ a b ∪ segment ℝ b c) = segment ℝ a c := by
    ext q
    constructor
    · rintro ⟨p, hp_ab | hp_bc, rfl⟩
      · rcases hp_ab with ⟨s₁, s, hs₁0, hs0, hsum, rfl⟩
        have hs₁ : s₁ = 1 - s := by linarith
        subst hs₁
        have hp_decomp : (1 - s) • a + s • b = M + ((s - 1) / 2) • d_CA + s • d_BM := by
          dsimp only [M, d_CA, d_BM]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        have hu : sedp_earU a b c ((1 - s) • a + s • b) = s - 1 := by
          rw [hp_decomp]; exact hUEval (s - 1) s
        have ht : sedp_earT a b c ((1 - s) • a + s • b) = s := by
          rw [hp_decomp]; exact hTEval (s - 1) s
        have habs : |s - 1| = -(s - 1) := abs_of_nonpos (by linarith)
        have hh : max 0 (1 - |s - 1|) = s := by
          rw [habs, show 1 - -(s - 1) = s by ring, max_eq_right hs0]
        have hphi0 : sedp_phiEar η s s = 0 := by
          rw [hPhi_mid1 s s hs0 (by nlinarith) le_rfl]; ring
        have hpsi_eq : ψ ((1 - s) • a + s • b) = (1 - s / 2) • a + (s / 2) • c := by
          dsimp only [ψ, sedp_psiEar]
          rw [hu, ht, hh, hphi0]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        rw [hpsi_eq]
        exact ⟨1 - s / 2, s / 2, by linarith, by linarith, by ring, rfl⟩
      · rcases hp_bc with ⟨s₁, s, hs₁0, hs0, hsum, rfl⟩
        have hs₁ : s₁ = 1 - s := by linarith
        subst hs₁
        have hp_decomp : (1 - s) • b + s • c = M + (s / 2) • d_CA + (1 - s) • d_BM := by
          dsimp only [M, d_CA, d_BM]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        have hu : sedp_earU a b c ((1 - s) • b + s • c) = s := by
          rw [hp_decomp]; exact hUEval s (1 - s)
        have ht : sedp_earT a b c ((1 - s) • b + s • c) = 1 - s := by
          rw [hp_decomp]; exact hTEval s (1 - s)
        have habs : |s| = s := abs_of_nonneg hs0
        have hh : max 0 (1 - |s|) = 1 - s := by
          rw [habs, max_eq_right hs₁0]
        have hphi0 : sedp_phiEar η (1 - s) (1 - s) = 0 := by
          rw [hPhi_mid1 (1 - s) (1 - s) hs₁0 (by nlinarith) le_rfl]; ring
        have hpsi_eq : ψ ((1 - s) • b + s • c) = ((1 - s) / 2) • a + ((1 + s) / 2) • c := by
          dsimp only [ψ, sedp_psiEar]
          rw [hu, ht, hh, hphi0]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        rw [hpsi_eq]
        exact ⟨(1 - s) / 2, (1 + s) / 2, by linarith, by linarith, by ring, rfl⟩
    · intro hq_ac
      refine ⟨ψ_inv q, ?_, hPsi_right_inv q⟩
      rcases hq_ac with ⟨r₁, r, hr₁0, hr0, hsum, rfl⟩
      have hr₁ : r₁ = 1 - r := by linarith
      subst hr₁
      have hq_decomp : (1 - r) • a + r • c = M + ((2 * r - 1) / 2) • d_CA + (0 : ℝ) • d_BM := by
        dsimp only [M, d_CA, d_BM]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
      have hu : sedp_earU a b c ((1 - r) • a + r • c) = 2 * r - 1 := by
        rw [hq_decomp]; exact hUEval (2 * r - 1) 0
      have ht : sedp_earT a b c ((1 - r) • a + r • c) = 0 := by
        rw [hq_decomp]; exact hTEval (2 * r - 1) 0
      rcases le_total r (1 / 2) with hr_half | hr_half
      · left
        have habs : |2 * r - 1| = -(2 * r - 1) := abs_of_nonpos (by linarith)
        have hh : max 0 (1 - |2 * r - 1|) = 2 * r := by
          rw [habs, show 1 - -(2 * r - 1) = 2 * r by ring, max_eq_right (by linarith)]
        have hphi_inv : sedp_phiEarInv η (2 * r) 0 = 2 * r := by
          rw [hPhiInv_mid1 (2 * r) 0 (by linarith) (by nlinarith) le_rfl]; ring
        have hp_eq : ψ_inv ((1 - r) • a + r • c) = (1 - 2 * r) • a + (2 * r) • b := by
          dsimp only [ψ_inv, sedp_psiEarInv]
          rw [hu, ht, hh, hphi_inv]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        rw [hp_eq]
        exact ⟨1 - 2 * r, 2 * r, by linarith, by linarith, by ring, rfl⟩
      · right
        have habs : |2 * r - 1| = 2 * r - 1 := abs_of_nonneg (by linarith)
        have hh : max 0 (1 - |2 * r - 1|) = 2 - 2 * r := by
          rw [habs, show 1 - (2 * r - 1) = 2 - 2 * r by ring, max_eq_right (by linarith)]
        have hphi_inv : sedp_phiEarInv η (2 - 2 * r) 0 = 2 - 2 * r := by
          rw [hPhiInv_mid1 (2 - 2 * r) 0 (by linarith) (by nlinarith) le_rfl]; ring
        have hp_eq : ψ_inv ((1 - r) • a + r • c) = (2 - 2 * r) • b + (2 * r - 1) • c := by
          dsimp only [ψ_inv, sedp_psiEarInv]
          rw [hu, ht, hh, hphi_inv]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        rw [hp_eq]
        exact ⟨2 - 2 * r, 2 * r - 1, by linarith, by linarith, by ring, rfl⟩

  have hFixKeep : Set.EqOn ψ id E_keep := by
    intro p hp
    change ψ p = p
    rcases hCoverKeep p hp with hp_prev | hp_next | ⟨e, he_mem, hp_e⟩
    · by_cases hpd : p ∈ sedp_earDiamond a b c η
      · have hp_a : p = a := hRayA η hη_pos hη_le_A ⟨hp_prev, hpd⟩
        rw [hp_a, hPsi_a]
      · exact hPsi_fix_not_diam p hpd
    · by_cases hpd : p ∈ sedp_earDiamond a b c η
      · have hp_c : p = c := hRayC η hη_pos hη_le_C ⟨hp_next, hpd⟩
        rw [hp_c, hPsi_c]
      · exact hPsi_fix_not_diam p hpd
    · have hDisj := hClearNonInc η hη_pos hη_le_ni e he_mem
      exact hPsi_fix_not_diam p (Set.disjoint_left.mp hDisj hp_e)

  refine ⟨hSimpQ', hInSq', ψ, ψ_inv, hPAHomeo, ?_⟩
  rw [hEdgeQ, hEdgeQ', Set.image_union, hImgEar, hFixKeep.image_eq, Set.image_id]

