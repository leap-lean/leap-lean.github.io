import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03
import Submission.Shared.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem signed_parabola_chord_homeo_extraction (hWind : WindingEngineSpec)
    (hMeisters : MeistersParabolaProp)
    (P : List (ℝ × ℝ))
    (hSimp : IsSimplePoly2D P)
    (hCCW : StrictConvexCCW (parabolaPoly P.length)) :
    ∃ (σ : ℤ) (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
      SignedParabolaChordHomeo P σ uTris Φ ∧
      ((∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P → wRay P x = 0 ∨ wRay P x = 1) → σ = 1) :=
by
  classical
  
  have hPart1 :
      (∀ (a b c p : ℝ × ℝ),
        p ∈ triHull2D (a, b, c) ↔
          ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
            p = α • a + β • b + γ • c) ∧
      (∀ (A B D : ℝ × ℝ), 0 < det2D (B - A) (D - A) →
        let Δ := det2D (B - A) (D - A)
        let β_fn : ℝ × ℝ → ℝ := fun p => det2D (p - A) (D - A) / Δ
        let γ_fn : ℝ × ℝ → ℝ := fun p => det2D (B - A) (p - A) / Δ
        let α_fn : ℝ × ℝ → ℝ := fun p => 1 - β_fn p - γ_fn p
        (∀ p : ℝ × ℝ, α_fn p • A + β_fn p • B + γ_fn p • D = p) ∧
        (∀ (a b c : ℝ) (p : ℝ × ℝ), a + b + c = 1 → a • A + b • B + c • D = p →
          a = α_fn p ∧ b = β_fn p ∧ c = γ_fn p) ∧
        (∀ p : ℝ × ℝ, p ∈ triHull2D (A, B, D) ↔
          0 ≤ α_fn p ∧ 0 ≤ β_fn p ∧ 0 ≤ γ_fn p) ∧
        (∀ p : ℝ × ℝ, p ∈ triInt2D (A, B, D) ↔
          0 < α_fn p ∧ 0 < β_fn p ∧ 0 < γ_fn p) ∧
        (∀ (lam : ℝ) (v : ℝ × ℝ), lam ∈ Set.Ioo (0 : ℝ) 1 → 0 < det2D (B - A) v →
          ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
            (1 - lam) • A + lam • B + δ • v ∈ triInt2D (A, B, D))) ∧
      (∀ (X Y : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        ({Y.1, Y.2.1, Y.2.2} : Set (ℝ × ℝ)) ⊆ {X.1, X.2.1, X.2.2} →
        0 < det2D (X.2.1 - X.1) (X.2.2 - X.1) →
        0 < det2D (Y.2.1 - Y.1) (Y.2.2 - Y.1) →
        (Y = X ∨ Y = (X.2.1, X.2.2, X.1) ∨ Y = (X.2.2, X.1, X.2.1)) ∧
        triHull2D Y = triHull2D X ∧
        triEdges2D Y = triEdges2D X ∧
        triInt2D Y = triInt2D X) := by
    clear hWind hMeisters P hSimp hCCW
    have hHullBary : ∀ (a b c p : ℝ × ℝ),
        p ∈ triHull2D (a, b, c) ↔
          ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
            p = α • a + β • b + γ • c := by
      intro a b c p
      dsimp only [triHull2D]
      rw [← convexJoin_singleton_segment a b c, mem_convexJoin]
      constructor
      · rintro ⟨x, hx, y, hy, α, θ, hα, hθ, hαθ, rfl⟩
        rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [segment_eq_image] at hy
        rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨α, θ * (1 - t), θ * t, hα, mul_nonneg hθ (by linarith), mul_nonneg hθ ht0,
          by ring_nf; linarith, ?_⟩
        ext <;> simp <;> ring
      · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        by_cases hbc : β + γ = 0
        · have hβ0 : β = 0 := by linarith
          have hγ0 : γ = 0 := by linarith
          have hα1 : α = 1 := by linarith
          refine ⟨a, Set.mem_singleton a, b, left_mem_segment ℝ b c, 1, 0,
            zero_le_one, le_rfl, by ring, ?_⟩
          simp [hα1, hβ0, hγ0]
        · have hbc_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
          let y : ℝ × ℝ := (β / (β + γ)) • b + (γ / (β + γ)) • c
          have hy : y ∈ segment ℝ b c := by
            rw [segment_eq_image]
            refine ⟨γ / (β + γ), ⟨div_nonneg hγ hbc_pos.le,
              (div_le_one hbc_pos).mpr (by linarith)⟩, ?_⟩
            have h1 : 1 - γ / (β + γ) = β / (β + γ) := by field_simp [hbc_pos.ne']; ring
            dsimp only [y]
            rw [h1]
          refine ⟨a, Set.mem_singleton a, y, hy, α, β + γ, hα, hbc_pos.le, by linarith, ?_⟩
          dsimp only [y]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hbc_pos.ne', mul_div_cancel₀ _ hbc_pos.ne', add_assoc]
    refine ⟨hHullBary, ?_, ?_⟩
    · intro A B D hΔ Δ β_fn γ_fn α_fn
      have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
      have hRecon : ∀ p : ℝ × ℝ, α_fn p • A + β_fn p • B + γ_fn p • D = p := by
        intro p
        dsimp only [α_fn, β_fn, γ_fn]
        ext <;> simp <;> field_simp [hΔ_ne] <;> dsimp only [Δ, det2D] <;> simp <;> ring
      have hUniq : ∀ (a b c : ℝ) (p : ℝ × ℝ), a + b + c = 1 → a • A + b • B + c • D = p →
          a = α_fn p ∧ b = β_fn p ∧ c = γ_fn p := by
        intro a b c p hsum hp
        subst hp
        have ha : a = 1 - b - c := by linarith
        have hb : b = β_fn (a • A + b • B + c • D) := by
          dsimp only [β_fn]
          field_simp [hΔ_ne]
          rw [ha]
          dsimp only [Δ, det2D]
          simp
          ring
        have hc : c = γ_fn (a • A + b • B + c • D) := by
          dsimp only [γ_fn]
          field_simp [hΔ_ne]
          rw [ha]
          dsimp only [Δ, det2D]
          simp
          ring
        exact ⟨by dsimp only [α_fn]; linarith, hb, hc⟩
      have hHullIff : ∀ p : ℝ × ℝ, p ∈ triHull2D (A, B, D) ↔
          0 ≤ α_fn p ∧ 0 ≤ β_fn p ∧ 0 ≤ γ_fn p := by
        intro p
        rw [hHullBary]
        constructor
        · rintro ⟨a, b, c, ha, hb, hc, hsum, hp⟩
          obtain ⟨rfl, rfl, rfl⟩ := hUniq a b c p hsum hp.symm
          exact ⟨ha, hb, hc⟩
        · rintro ⟨hα, hβ, hγ⟩
          exact ⟨α_fn p, β_fn p, γ_fn p, hα, hβ, hγ, by dsimp [α_fn]; ring, (hRecon p).symm⟩
      have hEdgesIff : ∀ p ∈ triHull2D (A, B, D),
          p ∈ triEdges2D (A, B, D) ↔ (α_fn p = 0 ∨ β_fn p = 0 ∨ γ_fn p = 0) := by
        intro p hp
        obtain ⟨hα, hβ, hγ⟩ := (hHullIff p).mp hp
        have hα_def : α_fn p = 1 - β_fn p - γ_fn p := rfl
        dsimp only [triEdges2D]
        simp only [Set.mem_union, segment_eq_image, Set.mem_image]
        constructor
        · rintro ((⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩)
          · have h := hUniq (1 - t) t 0 ((1 - t) • A + t • B) (by ring) (by simp)
            exact Or.inr (Or.inr h.2.2.symm)
          · have h := hUniq 0 (1 - t) t ((1 - t) • B + t • D) (by ring) (by simp)
            exact Or.inl h.1.symm
          · have h := hUniq t 0 (1 - t) ((1 - t) • D + t • A) (by ring) (by ext <;> simp <;> ring)
            exact Or.inr (Or.inl h.2.1.symm)
        · rintro (hα0 | hβ0 | hγ0)
          · left; right
            refine ⟨γ_fn p, ⟨hγ, by linarith⟩, ?_⟩
            have hβ1 : β_fn p = 1 - γ_fn p := by linarith
            calc (1 - γ_fn p) • B + γ_fn p • D
                = α_fn p • A + β_fn p • B + γ_fn p • D := by rw [hα0, zero_smul, zero_add, hβ1]
              _ = p := hRecon p
          · right
            refine ⟨α_fn p, ⟨hα, by linarith⟩, ?_⟩
            have hγ1 : γ_fn p = 1 - α_fn p := by linarith
            calc (1 - α_fn p) • D + α_fn p • A
                = α_fn p • A + β_fn p • B + γ_fn p • D := by
                    rw [hβ0, zero_smul, add_zero, hγ1, add_comm]
              _ = p := hRecon p
          · left; left
            refine ⟨β_fn p, ⟨hβ, by linarith⟩, ?_⟩
            have hα1 : α_fn p = 1 - β_fn p := by linarith
            calc (1 - β_fn p) • A + β_fn p • B
                = α_fn p • A + β_fn p • B + γ_fn p • D := by rw [hγ0, zero_smul, add_zero, hα1]
              _ = p := hRecon p
      have hIntIff : ∀ p : ℝ × ℝ, p ∈ triInt2D (A, B, D) ↔
          0 < α_fn p ∧ 0 < β_fn p ∧ 0 < γ_fn p := by
        intro p
        dsimp only [triInt2D]
        rw [Set.mem_sdiff]
        constructor
        · rintro ⟨hpH, hpE⟩
          have hnot := mt (hEdgesIff p hpH).mpr hpE
          obtain ⟨hα, hβ, hγ⟩ := (hHullIff p).mp hpH
          rcases eq_or_lt_of_le hα with h0 | hα'
          · exact absurd (Or.inl h0.symm) hnot
          · rcases eq_or_lt_of_le hβ with h0 | hβ'
            · exact absurd (Or.inr (Or.inl h0.symm)) hnot
            · rcases eq_or_lt_of_le hγ with h0 | hγ'
              · exact absurd (Or.inr (Or.inr h0.symm)) hnot
              · exact ⟨hα', hβ', hγ'⟩
        · rintro ⟨hα, hβ, hγ⟩
          have hpH : p ∈ triHull2D (A, B, D) := (hHullIff p).mpr ⟨hα.le, hβ.le, hγ.le⟩
          refine ⟨hpH, fun hpE => ?_⟩
          rcases (hEdgesIff p hpH).mp hpE with h0 | h0 | h0 <;> linarith
      refine ⟨hRecon, hUniq, hHullIff, hIntIff, ?_⟩
      intro lam v hlam hv
      let sγ : ℝ := det2D (B - A) v / Δ
      let sβ : ℝ := det2D v (D - A) / Δ
      let sα : ℝ := sβ + sγ
      have hsγ_pos : 0 < sγ := div_pos hv hΔ
      let K : ℝ := |sβ| + |sα| + 1
      have hK_pos : 0 < K := by positivity
      let μ : ℝ := min lam (1 - lam)
      have hμ_pos : 0 < μ := lt_min hlam.1 (by linarith [hlam.2])
      refine ⟨μ / (2 * K), div_pos hμ_pos (by positivity), ?_⟩
      intro δ hδ0 hδ_lt
      rw [hIntIff]
      let p := (1 - lam) • A + lam • B + δ • v
      have hγ_eq : γ_fn p = δ * sγ := by
        dsimp only [γ_fn, p, sγ]
        field_simp [hΔ_ne]
        dsimp only [Δ, det2D]
        simp
        ring
      have hβ_eq : β_fn p = lam + δ * sβ := by
        dsimp only [β_fn, p, sβ]
        field_simp [hΔ_ne]
        dsimp only [Δ, det2D]
        simp
        ring
      have hα_eq : α_fn p = (1 - lam) - δ * sα := by
        dsimp only [α_fn, sα]
        rw [hβ_eq, hγ_eq]
        ring
      have hδK : δ * K < μ / 2 := by
        have h2K : (0 : ℝ) < 2 * K := by positivity
        have h1 := (lt_div_iff₀ h2K).mp hδ_lt
        linarith
      have hμ_le1 : μ ≤ lam := min_le_left _ _
      have hμ_le2 : μ ≤ 1 - lam := min_le_right _ _
      have hsβ_bd : -(δ * K) ≤ δ * sβ := by
        have h1 : -|sβ| ≤ sβ := neg_abs_le sβ
        have h2 : |sβ| ≤ K := by dsimp [K]; linarith [abs_nonneg sα]
        nlinarith
      have hsα_bd : δ * sα ≤ δ * K := by
        have h1 : sα ≤ |sα| := le_abs_self sα
        have h2 : |sα| ≤ K := by dsimp [K]; linarith [abs_nonneg sβ]
        nlinarith
      have hγ_pos : 0 < γ_fn p := by rw [hγ_eq]; exact mul_pos hδ0 hsγ_pos
      exact ⟨by linarith, by linarith, hγ_pos⟩
    · clear hHullBary
      rintro ⟨x₁, x₂, x₃⟩ ⟨y₁, y₂, y₃⟩ hSub hDetX hDetY
      have h1 : y₁ ∈ ({x₁, x₂, x₃} : Set (ℝ × ℝ)) := hSub (by simp)
      have h2 : y₂ ∈ ({x₁, x₂, x₃} : Set (ℝ × ℝ)) := hSub (by simp)
      have h3 : y₃ ∈ ({x₁, x₂, x₃} : Set (ℝ × ℝ)) := hSub (by simp)
      have hOr : (y₁, y₂, y₃) = (x₁, x₂, x₃) ∨
          (y₁, y₂, y₃) = (x₂, x₃, x₁) ∨ (y₁, y₂, y₃) = (x₃, x₁, x₂) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
        rcases h1 with rfl | rfl | rfl <;>
          rcases h2 with rfl | rfl | rfl <;>
          rcases h3 with rfl | rfl | rfl
        all_goals
          first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl)
          | (exfalso; simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hDetX hDetY; linarith)
      refine ⟨hOr, ?_⟩
      have hHull : triHull2D (y₁, y₂, y₃) = triHull2D (x₁, x₂, x₃) := by
        rcases hOr with h | h | h <;> cases h <;> dsimp only [triHull2D] <;>
          congr 1 <;> ext z <;> simp <;> tauto
      have hEdges : triEdges2D (y₁, y₂, y₃) = triEdges2D (x₁, x₂, x₃) := by
        rcases hOr with h | h | h <;> cases h <;> dsimp only [triEdges2D] <;>
          ext z <;> simp <;> tauto
      exact ⟨hHull, hEdges, by dsimp only [triInt2D]; rw [hHull, hEdges]⟩

  obtain ⟨hHullBary, hPosDet, hCycOfSub⟩ := hPart1

  
  have hPart2 :
      P.Nodup ∧
      IsSimplePoly2D P.reverse ∧
      polyEdgeSet2D P.reverse = polyEdgeSet2D P ∧
      (∀ x : ℝ × ℝ, wRay P.reverse x = -wRay P x) ∧
      jordanDisk2D P.reverse = jordanDisk2D P ∧
      (∀ (R : List (ℝ × ℝ)) (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData R ε tris → (⋃ t ∈ tris, triHull2D t) = jordanDisk2D R) ∧
      (∃ x_pos x_neg : ℝ × ℝ,
        x_pos ∉ polyEdgeSet2D P ∧ x_neg ∉ polyEdgeSet2D P ∧
        wRay P x_pos - wRay P x_neg = 1) := by
    clear hMeisters hCCW hHullBary hPosDet hCycOfSub
    let M := P.length
    have hM3 : 3 ≤ M := hSimp.1
    have hM_pos : 0 < M := by omega
    have hNodup : P.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hij' : P[i.val]'i.isLt = P[j.val]'j.isLt := hij
      by_contra hne
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      by_cases hij1 : (i.val + 1) % M = j.val
      · apply hSimp.2.1 i
        calc P[i.val]'i.isLt = P[j.val]'j.isLt := hij'
          _ = P[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos) := by congr 1; exact hij1.symm
      · by_cases hji1 : (j.val + 1) % M = i.val
        · apply hSimp.2.1 j
          calc P[j.val]'j.isLt = P[i.val]'i.isLt := hij'.symm
            _ = P[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) := by congr 1; exact hji1.symm
        · have hDisj := hSimp.2.2.2 i j hval_ne hij1 hji1
          have hmem_i : P[i.val]'i.isLt ∈
              segment ℝ (P[i.val]'i.isLt) (P[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)) :=
            left_mem_segment ℝ _ _
          have hmem_j : P[i.val]'i.isLt ∈
              segment ℝ (P[j.val]'j.isLt) (P[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
            rw [hij']; exact left_mem_segment ℝ _ _
          exact Set.disjoint_left.mp hDisj hmem_i hmem_j

    let Q := P.reverse
    have hQLen : Q.length = M := List.length_reverse
    let invIdx : Fin M → Fin M := fun r =>
      if r.val + 1 < M then ⟨M - 2 - r.val, by omega⟩ else ⟨M - 1, by omega⟩
    have hInvInv : ∀ r : Fin M, invIdx (invIdx r) = r := by
      intro r
      apply Fin.ext
      dsimp only [invIdx]
      split_ifs with h1 h2 h3 <;> dsimp only at * <;> omega
    let e_inv : Fin M ≃ Fin M := {
      toFun := invIdx
      invFun := invIdx
      left_inv := hInvInv
      right_inv := hInvInv
    }
    have hRevEnd0 : ∀ (r : Fin M),
        Q[r.val]'(by rw [hQLen]; exact r.isLt) =
          P[((invIdx r).val + 1) % M]'(Nat.mod_lt _ hM_pos) := by
      intro r
      rw [List.getElem_reverse]
      congr 1
      dsimp only [invIdx]
      split_ifs with hr
      · dsimp only
        have hlt : M - 2 - r.val + 1 < M := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · dsimp only
        have heq : M - 1 + 1 = M := by omega
        rw [heq, Nat.mod_self]
        omega
    have hRevEnd1 : ∀ (r : Fin M),
        Q[(r.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos) =
          P[(invIdx r).val]'(invIdx r).isLt := by
      intro r
      rw [List.getElem_reverse]
      congr 1
      dsimp only [invIdx]
      split_ifs with hr
      · dsimp only
        rw [Nat.mod_eq_of_lt hr]
        omega
      · dsimp only
        have hr_eq : r.val + 1 = M := by omega
        rw [hr_eq, Nat.mod_self]
        omega
    let nextFin : Fin M → Fin M := fun r => ⟨(r.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    have hNextInj : Function.Injective nextFin := by
      intro a b hab
      apply Fin.ext
      have hval : (a.val + 1) % M = (b.val + 1) % M := Fin.mk.inj hab
      by_cases ha : a.val + 1 < M <;> by_cases hb : b.val + 1 < M
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
      · have hb' : b.val + 1 = M := by omega
        rw [Nat.mod_eq_of_lt ha, hb', Nat.mod_self] at hval; omega
      · have ha' : a.val + 1 = M := by omega
        rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
      · omega
    have hCycInv : ∀ r : Fin M, nextFin (invIdx (nextFin r)) = invIdx r := by
      intro r
      apply Fin.ext
      dsimp only [nextFin, invIdx]
      by_cases h2 : r.val + 2 < M
      · have h1 : r.val + 1 < M := by omega
        have hmod1 : (r.val + 1) % M = r.val + 1 := Nat.mod_eq_of_lt h1
        simp only [hmod1, h2, h1, ↓reduceIte]
        have hlt : M - 2 - (r.val + 1) + 1 < M := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · by_cases h1 : r.val + 1 < M
        · have hr_eq : r.val = M - 2 := by omega
          have hmod1 : (r.val + 1) % M = M - 1 := by
            rw [Nat.mod_eq_of_lt h1]; omega
          have hnlt : ¬ ((M - 1) + 1 < M) := by omega
          simp only [hmod1, hnlt, h1, ↓reduceIte]
          have hm : M - 1 + 1 = M := by omega
          rw [hm, Nat.mod_self]
          omega
        · have hr_eq : r.val + 1 = M := by omega
          have h0lt : 0 + 1 < M := by omega
          simp only [hr_eq, Nat.mod_self, h0lt, ↓reduceIte]
          have hlt2 : M - 2 - 0 + 1 < M := by omega
          rw [Nat.mod_eq_of_lt hlt2]
          by_cases hc : M < M
          · omega
          · simp only [hc, ↓reduceIte]; omega
    have hAdd2Mod : ∀ n : ℕ, ((n + 1) % M + 1) % M = (n + 2) % M := by
      intro n
      rw [Nat.mod_add_mod]
    have hRevSeg : ∀ r : Fin M,
        segment ℝ (Q[r.val]'(by rw [hQLen]; exact r.isLt))
            (Q[(r.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos)) =
          segment ℝ (P[(invIdx r).val]'(invIdx r).isLt)
            (P[((invIdx r).val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
      intro r
      rw [hRevEnd0 r, hRevEnd1 r, segment_symm]

    have hGetIdx : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by
      rintro L a _ ha _ rfl
      rfl

    have hSimpQ : IsSimplePoly2D Q := by
      refine ⟨by rw [hQLen]; exact hM3, ?_, ?_, ?_⟩
      · intro i
        let r : Fin M := ⟨i.val, by rw [← hQLen]; exact i.isLt⟩
        have h0 : Q[i.val]'i.isLt = P[((invIdx r).val + 1) % M]'(Nat.mod_lt _ hM_pos) := hRevEnd0 r
        have h1 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            P[(invIdx r).val]'(invIdx r).isLt := by
          have heq := hRevEnd1 r
          have hidx : (i.val + 1) % Q.length = (r.val + 1) % M := by
            change (r.val + 1) % Q.length = (r.val + 1) % M
            rw [hQLen]
          exact (hGetIdx Q _ _ hidx).trans heq
        rw [h0, h1]
        exact (hSimp.2.1 (invIdx r)).symm
      · intro i
        let r : Fin M := ⟨i.val, by rw [← hQLen]; exact i.isLt⟩
        let r₁ : Fin M := nextFin r
        let j : Fin M := invIdx r₁
        have hj1 : nextFin j = invIdx r := hCycInv r
        have hj1_val : (j.val + 1) % M = (invIdx r).val := congrArg Fin.val hj1
        have hj2_val : (j.val + 2) % M = ((invIdx r).val + 1) % M := by
          rw [← hAdd2Mod j.val, hj1_val]
        have hidx1 : (i.val + 1) % Q.length = (r.val + 1) % M := by
          change (r.val + 1) % Q.length = (r.val + 1) % M
          rw [hQLen]
        have hidx2 : (i.val + 2) % Q.length = (r₁.val + 1) % M := by
          change (r.val + 2) % Q.length = ((r.val + 1) % M + 1) % M
          rw [hQLen, hAdd2Mod]
        have hseg1 : segment ℝ (Q[i.val]'i.isLt)
            (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (P[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos))
              (P[(j.val + 2) % M]'(Nat.mod_lt _ hM_pos)) := by
          have hq : segment ℝ (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ (Q[r.val]'(by rw [hQLen]; exact r.isLt))
                (Q[(r.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos)) := by
            congr 1
            exact hGetIdx Q _ _ hidx1
          rw [hq, hRevSeg r]
          have hp1 : P[(invIdx r).val]'(invIdx r).isLt =
              P[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) := hGetIdx P _ _ hj1_val.symm
          have hp2 : P[((invIdx r).val + 1) % M]'(Nat.mod_lt _ hM_pos) =
              P[(j.val + 2) % M]'(Nat.mod_lt _ hM_pos) := hGetIdx P _ _ hj2_val.symm
          rw [hp1, hp2]
        have hseg2 : segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (P[j.val]'j.isLt) (P[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
          have hq : segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ (Q[r₁.val]'(by rw [hQLen]; exact r₁.isLt))
                (Q[(r₁.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos)) := by
            have hc1 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                Q[r₁.val]'(by rw [hQLen]; exact r₁.isLt) := hGetIdx Q _ _ hidx1
            have hc2 : Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                Q[(r₁.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos) := hGetIdx Q _ _ hidx2
            rw [hc1, hc2]
          rw [hq, hRevSeg r₁]
        have hpt : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            P[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) := by
          calc Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
              = Q[(r.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos) :=
                hGetIdx Q _ _ hidx1
            _ = P[(invIdx r).val]'(invIdx r).isLt := hRevEnd1 r
            _ = P[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
                hGetIdx P _ _ hj1_val.symm
        rw [hseg1, hseg2, hpt, Set.inter_comm]
        exact hSimp.2.2.1 j
      · intro i k hik hik1 hki1
        let r : Fin M := ⟨i.val, by rw [← hQLen]; exact i.isLt⟩
        let s : Fin M := ⟨k.val, by rw [← hQLen]; exact k.isLt⟩
        have hidx_i : (i.val + 1) % Q.length = (r.val + 1) % M := by
          change (r.val + 1) % Q.length = (r.val + 1) % M; rw [hQLen]
        have hidx_k : (k.val + 1) % Q.length = (s.val + 1) % M := by
          change (s.val + 1) % Q.length = (s.val + 1) % M; rw [hQLen]
        have hrs : (invIdx r).val ≠ (invIdx s).val := by
          intro heq
          have hfin : invIdx r = invIdx s := Fin.ext heq
          have h1 : r = s := e_inv.injective hfin
          exact hik (Fin.mk.inj h1)
        have hrs1 : ((invIdx r).val + 1) % M ≠ (invIdx s).val := by
          intro heq
          have hfin : nextFin (invIdx r) = invIdx s := Fin.ext heq
          rw [← hCycInv s] at hfin
          have h1 : invIdx r = invIdx (nextFin s) := hNextInj hfin
          have h2 : r = nextFin s := e_inv.injective h1
          apply hki1
          rw [hidx_k]
          exact (Fin.mk.inj h2).symm
        have hsr1 : ((invIdx s).val + 1) % M ≠ (invIdx r).val := by
          intro heq
          have hfin : nextFin (invIdx s) = invIdx r := Fin.ext heq
          rw [← hCycInv r] at hfin
          have h1 : invIdx s = invIdx (nextFin r) := hNextInj hfin
          have h2 : s = nextFin r := e_inv.injective h1
          apply hik1
          rw [hidx_i]
          exact (Fin.mk.inj h2).symm
        have hq1 : segment ℝ (Q[i.val]'i.isLt)
            (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (P[(invIdx r).val]'(invIdx r).isLt)
              (P[((invIdx r).val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
          have h0 : segment ℝ (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ (Q[r.val]'(by rw [hQLen]; exact r.isLt))
                (Q[(r.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos)) := by
            congr 1; exact hGetIdx Q _ _ hidx_i
          rw [h0, hRevSeg r]
        have hq2 : segment ℝ (Q[k.val]'k.isLt)
            (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
            segment ℝ (P[(invIdx s).val]'(invIdx s).isLt)
              (P[((invIdx s).val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
          have h0 : segment ℝ (Q[k.val]'k.isLt)
              (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
              segment ℝ (Q[s.val]'(by rw [hQLen]; exact s.isLt))
                (Q[(s.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos)) := by
            congr 1; exact hGetIdx Q _ _ hidx_k
          rw [h0, hRevSeg s]
        rw [hq1, hq2]
        exact hSimp.2.2.2 (invIdx r) (invIdx s) hrs hrs1 hsr1

    have hEdgeEq : polyEdgeSet2D Q = polyEdgeSet2D P := by
      ext x
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        let r : Fin M := ⟨i.val, by rw [← hQLen]; exact i.isLt⟩
        have hidx : (i.val + 1) % Q.length = (r.val + 1) % M := by
          change (r.val + 1) % Q.length = (r.val + 1) % M; rw [hQLen]
        refine ⟨invIdx r, ?_⟩
        have hq : segment ℝ (Q[i.val]'i.isLt)
            (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (Q[r.val]'(by rw [hQLen]; exact r.isLt))
              (Q[(r.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos)) := by
          congr 1; exact hGetIdx Q _ _ hidx
        rwa [hq, hRevSeg r] at hx
      · rintro ⟨j, hx⟩
        let r : Fin M := invIdx j
        let i : Fin Q.length := ⟨r.val, by rw [hQLen]; exact r.isLt⟩
        have hidx : (i.val + 1) % Q.length = (r.val + 1) % M := by
          change (r.val + 1) % Q.length = (r.val + 1) % M; rw [hQLen]
        refine ⟨i, ?_⟩
        have hq : segment ℝ (Q[i.val]'i.isLt)
            (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (Q[r.val]'(by rw [hQLen]; exact r.isLt))
              (Q[(r.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos)) := by
          congr 1; exact hGetIdx Q _ _ hidx
        rw [hq, hRevSeg r, hInvInv j]
        exact hx

    have hwRayRev : ∀ x : ℝ × ℝ, wRay Q x = -wRay P x := by
      intro x
      have hP_sum : wRay P x = ∑ j : Fin M,
          edgeCrossInt (P[j.val]'j.isLt) (P[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)) x := by
        dsimp only [wRay, M]
        rw [← Fin.sum_univ_def]
      have hQ_sum : wRay Q x = ∑ r : Fin M,
          edgeCrossInt (Q[r.val]'(by rw [hQLen]; exact r.isLt))
            (Q[(r.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos)) x := by
        dsimp only [wRay]
        rw [← Fin.sum_univ_def]
        refine (Equiv.sum_comp (finCongr hQLen.symm) _).symm.trans ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        have h0 : Q[(finCongr hQLen.symm r).val]'(finCongr hQLen.symm r).isLt =
            Q[r.val]'(by rw [hQLen]; exact r.isLt) := hGetIdx Q _ _ rfl
        have hidx : ((finCongr hQLen.symm r).val + 1) % Q.length = (r.val + 1) % M := by
          change (r.val + 1) % Q.length = (r.val + 1) % M
          rw [hQLen]
        have h1 : Q[((finCongr hQLen.symm r).val + 1) % Q.length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt (finCongr hQLen.symm r).isLt)) =
            Q[(r.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos) := hGetIdx Q _ _ hidx
        rw [h0, h1]
      rw [hQ_sum, hP_sum]
      have hterm : ∀ r : Fin M,
          edgeCrossInt (Q[r.val]'(by rw [hQLen]; exact r.isLt))
            (Q[(r.val + 1) % M]'(by rw [hQLen]; exact Nat.mod_lt _ hM_pos)) x =
          -edgeCrossInt (P[(e_inv r).val]'(e_inv r).isLt)
            (P[((e_inv r).val + 1) % M]'(Nat.mod_lt _ hM_pos)) x := by
        intro r
        rw [hRevEnd0 r, hRevEnd1 r]
        exact hWind.1 _ _ x
      simp_rw [hterm, Finset.sum_neg_distrib]
      congr 1
      exact Equiv.sum_comp e_inv
        (fun j : Fin M => edgeCrossInt (P[j.val]'j.isLt) (P[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)) x)

    have hDiskRev : jordanDisk2D Q = jordanDisk2D P := by
      dsimp only [jordanDisk2D, jordanInt2D]
      rw [hEdgeEq]
      congr 1
      ext p
      simp only [Set.mem_ofPred_eq, hwRayRev p, neg_ne_zero]

    have hDiskEq : ∀ (R : List (ℝ × ℝ)) (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData R ε tris → (⋃ t ∈ tris, triHull2D t) = jordanDisk2D R := by
      intro R ε tris hPT
      have hε_ne : ε ≠ 0 := by rcases hPT.1 with rfl | rfl <;> omega
      ext x
      by_cases hx : x ∈ polyEdgeSet2D R
      · exact ⟨fun _ => Or.inl hx, fun _ => hPT.2.2.2.1 hx⟩
      · obtain ⟨hiff, hcases⟩ := hPT.2.2.2.2.1 x hx
        dsimp only [jordanDisk2D, jordanInt2D]
        simp only [Set.mem_union, Set.mem_ofPred_eq, hx, false_or, not_false_eq_true, true_and, hiff]
        constructor
        · intro h; rw [h]; exact hε_ne
        · intro hne
          rcases hcases with h0 | hε
          · exact absurd h0 hne
          · exact hε

    obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 P hSimp ⟨0, hM_pos⟩
    obtain ⟨hx_pos, hx_neg, hw_diff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
    exact ⟨hNodup, hSimpQ, hEdgeEq, hwRayRev, hDiskRev, hDiskEq, _, _, hx_pos, hx_neg, hw_diff⟩

  
  have hPart3 : ∀ (Q : List (ℝ × ℝ))
      (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → ℝ × ℝ),
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris →
      (⋃ t ∈ tris, triHull2D t) = jordanDisk2D Q →
      ParabolaHomeoData Q tris uTris Φ →
      let M := Q.length
      let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M}
      (⋃ u ∈ uTris, triHull2D u) = convC ∧
      (∀ u ∈ uTris, u.1 ∈ parabolaPoly M ∧ u.2.1 ∈ parabolaPoly M ∧ u.2.2 ∈ parabolaPoly M ∧
        0 < det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
      List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris ∧
      Set.BijOn Φ convC (jordanDisk2D Q) ∧
      ContinuousOn Φ convC ∧
      (∀ u ∈ uTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        Set.EqOn Φ A (triHull2D u) ∧
        ∀ p q r : ℝ × ℝ, 0 < det2D (q - p) (r - p) →
          0 < ((1 : ℤ) : ℝ) * det2D (A q - A p) (A r - A p)) ∧
      (∀ k : Fin M, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ ((1 - α) • parabolaPt2D k.val + α • parabolaPt2D ((k.val + 1) % M)) =
          (1 - α) • (Q[k.val]'k.isLt) +
            α • (Q[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) := by
    clear hWind hMeisters P hSimp hCCW hPosDet hPart2
    intro Q tris uTris Φ hPW_tris hDiskEq hPH M convC
    rcases hPH with ⟨hLenEq, hUnionU, hTrisQ, hUDet, hBijD, _hEdgeImg, hCellAff, hBdry0⟩
    have hBij : Set.BijOn Φ convC (jordanDisk2D Q) := hDiskEq ▸ hBijD
    have hU_sub_conv : ∀ u ∈ uTris, triHull2D u ⊆ convC := by
      intro u hu x hx
      dsimp only [convC, M]
      rw [← hUnionU]
      exact Set.mem_biUnion hu hx
    have hParabPt_mem : ∀ i : ℕ, i < M → parabolaPt2D i ∈ parabolaPoly M := by
      intro i hi
      simp only [parabolaPoly, List.mem_ofFn]
      exact ⟨⟨i, hi⟩, rfl⟩
    have hΦ_vert : ∀ (i : ℕ) (hi : i < M), Φ (parabolaPt2D i) = Q[i]'hi := by
      intro i hi
      have h := hBdry0 ⟨i, hi⟩ 0 ⟨le_rfl, zero_le_one⟩
      simpa [parabolaPt2D] using h

    have hExtPt : ∀ (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ × ℝ),
        0 < det2D (x₂ - x₁) (x₃ - x₁) →
        triHull2D (x₁, x₂, x₃) = triHull2D (y₁, y₂, y₃) →
        x₁ ∈ ({y₁, y₂, y₃} : Set (ℝ × ℝ)) := by
      intro x₁ x₂ x₃ y₁ y₂ y₃ hDet hHullEq
      let f₁ : ℝ × ℝ → ℝ := fun p => det2D (x₂ - x₁) (p - x₁) + det2D (p - x₁) (x₃ - x₁)
      have hf₁_hull : ∀ p ∈ triHull2D (x₁, x₂, x₃), 0 ≤ f₁ p ∧ (f₁ p = 0 → p = x₁) := by
        intro p hp
        rcases (hHullBary x₁ x₂ x₃ p).mp hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        have hα_eq : α = 1 - β - γ := by linarith
        have hf_eq : f₁ (α • x₁ + β • x₂ + γ • x₃) = (β + γ) * det2D (x₂ - x₁) (x₃ - x₁) := by
          rw [hα_eq]
          simp [f₁, det2D]
          ring
        refine ⟨by rw [hf_eq]; exact mul_nonneg (by linarith) hDet.le, ?_⟩
        intro hf0
        rw [hf_eq, mul_eq_zero] at hf0
        have hβγ0 : β + γ = 0 := hf0.resolve_right (ne_of_gt hDet)
        have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        simp [hα1, hβ0, hγ0]
      have hy1_mem : y₁ ∈ triHull2D (x₁, x₂, x₃) := by
        rw [hHullEq]; exact subset_convexHull ℝ _ (by simp)
      have hy2_mem : y₂ ∈ triHull2D (x₁, x₂, x₃) := by
        rw [hHullEq]; exact subset_convexHull ℝ _ (by simp)
      have hy3_mem : y₃ ∈ triHull2D (x₁, x₂, x₃) := by
        rw [hHullEq]; exact subset_convexHull ℝ _ (by simp)
      obtain ⟨hf_y1, hz_y1⟩ := hf₁_hull y₁ hy1_mem
      obtain ⟨hf_y2, hz_y2⟩ := hf₁_hull y₂ hy2_mem
      obtain ⟨hf_y3, hz_y3⟩ := hf₁_hull y₃ hy3_mem
      have hx1_mem : x₁ ∈ triHull2D (y₁, y₂, y₃) := by
        rw [← hHullEq]; exact subset_convexHull ℝ _ (by simp)
      rcases (hHullBary y₁ y₂ y₃ x₁).mp hx1_mem with ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcsum, hx1_eq⟩
      have hc1_eq : c₁ = 1 - c₂ - c₃ := by linarith
      have hf_lin : c₁ * f₁ y₁ + c₂ * f₁ y₂ + c₃ * f₁ y₃ = 0 := by
        calc c₁ * f₁ y₁ + c₂ * f₁ y₂ + c₃ * f₁ y₃
            = f₁ (c₁ • y₁ + c₂ • y₂ + c₃ • y₃) := by
                rw [hc1_eq]; simp [f₁, det2D]; ring
          _ = f₁ x₁ := by rw [← hx1_eq]
          _ = 0 := by simp [f₁, det2D]
      have ht1 : 0 ≤ c₁ * f₁ y₁ := mul_nonneg hc₁ hf_y1
      have ht2 : 0 ≤ c₂ * f₁ y₂ := mul_nonneg hc₂ hf_y2
      have ht3 : 0 ≤ c₃ * f₁ y₃ := mul_nonneg hc₃ hf_y3
      by_cases h1_pos : 0 < c₁
      · have hfy1 : f₁ y₁ = 0 := by nlinarith
        simp [(hz_y1 hfy1).symm]
      · by_cases h2_pos : 0 < c₂
        · have hfy2 : f₁ y₂ = 0 := by nlinarith
          simp [(hz_y2 hfy2).symm]
        · have h3_pos : 0 < c₃ := by linarith
          have hfy3 : f₁ y₃ = 0 := by nlinarith
          simp [(hz_y3 hfy3).symm]

    have hIdxProps : ∀ (k : ℕ) (hk : k < uTris.length),
        let hk_t : k < tris.length := hLenEq ▸ hk
        let u := uTris[k]'hk
        let t := tris[k]'hk_t
        u.1 ∈ parabolaPoly M ∧ u.2.1 ∈ parabolaPoly M ∧ u.2.2 ∈ parabolaPoly M ∧
        Φ '' triInt2D u = triInt2D t ∧
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
          Set.EqOn Φ A (triHull2D u) ∧
          ∀ p q r : ℝ × ℝ, 0 < det2D (q - p) (r - p) →
            0 < ((1 : ℤ) : ℝ) * det2D (A q - A p) (A r - A p)) := by
      intro k hk hk_t u t
      obtain ⟨hImgHull, m00, m01, m10, m11, b0, b1, hDetM, hFormula⟩ := hCellAff ⟨k, hk_t⟩ hk
      let L_k : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
        toFun := fun p => (m00 * p.1 + m01 * p.2, m10 * p.1 + m11 * p.2)
        map_add' := fun p q => by ext <;> dsimp <;> ring
        map_smul' := fun r p => by ext <;> dsimp <;> ring
      }
      let A_k : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
        L_k.toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (b0, b1)
      have hEqA : Set.EqOn Φ A_k (triHull2D u) := by
        intro p hp
        rw [hFormula p hp]
        dsimp only [A_k, L_k]
        ext <;> simp
      have hDetA : ∀ p q r : ℝ × ℝ,
          det2D (A_k q - A_k p) (A_k r - A_k p) =
            (m00 * m11 - m01 * m10) * det2D (q - p) (r - p) := by
        intro p q r
        dsimp only [A_k, L_k, det2D]
        simp
        ring
      have hu_mem : u ∈ uTris := List.getElem_mem hk
      have ht_mem : t ∈ tris := List.getElem_mem hk_t
      have hDet_u : 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) := hUDet u hu_mem
      obtain ⟨ht1_Q, ht21_Q, ht22_Q, hDet_t⟩ := hTrisQ t ht_mem
      have hDet_Au : 0 < det2D (A_k u.2.1 - A_k u.1) (A_k u.2.2 - A_k u.1) := by
        rw [hDetA]
        exact mul_pos hDetM hDet_u
      have hHull_Au : triHull2D (A_k u.1, A_k u.2.1, A_k u.2.2) = triHull2D t := by
        dsimp only [triHull2D]
        have hset : ({A_k u.1, A_k u.2.1, A_k u.2.2} : Set (ℝ × ℝ)) =
            A_k '' ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) := by simp
        rw [hset, ← AffineMap.image_convexHull]
        change A_k '' triHull2D u = triHull2D t
        rw [← hEqA.image_eq]
        exact hImgHull
      have hAu1_t : A_k u.1 ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) :=
        hExtPt (A_k u.1) (A_k u.2.1) (A_k u.2.2) t.1 t.2.1 t.2.2 hDet_Au hHull_Au
      have hAu21_t : A_k u.2.1 ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) := by
        refine hExtPt (A_k u.2.1) (A_k u.2.2) (A_k u.1) t.1 t.2.1 t.2.2 ?_ ?_
        · simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hDet_Au ⊢; linarith
        · rw [← hHull_Au]; dsimp only [triHull2D]; congr 1; ext z; simp; tauto
      have hAu22_t : A_k u.2.2 ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) := by
        refine hExtPt (A_k u.2.2) (A_k u.1) (A_k u.2.1) t.1 t.2.1 t.2.2 ?_ ?_
        · simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hDet_Au ⊢; linarith
        · rw [← hHull_Au]; dsimp only [triHull2D]; congr 1; ext z; simp; tauto
      have hSub_Au_t : ({A_k u.1, A_k u.2.1, A_k u.2.2} : Set (ℝ × ℝ)) ⊆ {t.1, t.2.1, t.2.2} := by
        rintro z (rfl | rfl | rfl) <;> assumption
      have hVertInC : ∀ v : ℝ × ℝ, v ∈ triHull2D u → A_k v ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
          v ∈ parabolaPoly M := by
        intro v hv_u hAv_t
        have hAv_Q : A_k v ∈ Q := by
          rcases hAv_t with h | h | h <;> rw [h] <;> assumption
        obtain ⟨i, hi, hQi⟩ := List.mem_iff_getElem.mp hAv_Q
        have hΦv : Φ v = Q[i]'hi := (hEqA hv_u).trans hQi.symm
        have hΦp : Φ (parabolaPt2D i) = Q[i]'hi := hΦ_vert i hi
        have hv_conv : v ∈ convC := hU_sub_conv u hu_mem hv_u
        have hp_conv : parabolaPt2D i ∈ convC :=
          subset_convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M} (hParabPt_mem i hi)
        have heq : v = parabolaPt2D i := hBij.injOn hv_conv hp_conv (hΦv.trans hΦp.symm)
        rw [heq]
        exact hParabPt_mem i hi
      have hu1_C : u.1 ∈ parabolaPoly M :=
        hVertInC u.1 (subset_convexHull ℝ _ (by simp)) hAu1_t
      have hu21_C : u.2.1 ∈ parabolaPoly M :=
        hVertInC u.2.1 (subset_convexHull ℝ _ (by simp)) hAu21_t
      have hu22_C : u.2.2 ∈ parabolaPoly M :=
        hVertInC u.2.2 (subset_convexHull ℝ _ (by simp)) hAu22_t
      have hConv_u : Convex ℝ (triHull2D u) := convex_convexHull ℝ _
      have hSeg12 : segment ℝ u.1 u.2.1 ⊆ triHull2D u :=
        hConv_u.segment_subset (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      have hSeg23 : segment ℝ u.2.1 u.2.2 ⊆ triHull2D u :=
        hConv_u.segment_subset (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      have hSeg31 : segment ℝ u.2.2 u.1 ⊆ triHull2D u :=
        hConv_u.segment_subset (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      have hEdges_sub : triEdges2D u ⊆ triHull2D u :=
        Set.union_subset (Set.union_subset hSeg12 hSeg23) hSeg31
      have hImgEdges : Φ '' triEdges2D u = triEdges2D t := by
        dsimp only [triEdges2D]
        rw [Set.image_union, Set.image_union,
            (hEqA.mono hSeg12).image_eq, (hEqA.mono hSeg23).image_eq, (hEqA.mono hSeg31).image_eq,
            image_segment ℝ A_k, image_segment ℝ A_k, image_segment ℝ A_k]
        exact (hCycOfSub t (A_k u.1, A_k u.2.1, A_k u.2.2) hSub_Au_t hDet_t hDet_Au).2.2.1
      have hInj_u : Set.InjOn Φ (triHull2D u) := hBij.injOn.mono (hU_sub_conv u hu_mem)
      have hImgInt : Φ '' triInt2D u = triInt2D t := by
        dsimp only [triInt2D]
        have hdiff : Φ '' (triHull2D u \ triEdges2D u) =
            (Φ '' triHull2D u) \ (Φ '' triEdges2D u) := by
          ext y
          constructor
          · rintro ⟨x, ⟨hxH, hxE⟩, rfl⟩
            refine ⟨Set.mem_image_of_mem Φ hxH, ?_⟩
            rintro ⟨x', hx'E, hfx⟩
            have hxx' : x' = x := hInj_u (hEdges_sub hx'E) hxH hfx
            exact hxE (hxx' ▸ hx'E)
          · rintro ⟨⟨x, hxH, rfl⟩, hyNot⟩
            exact ⟨x, ⟨hxH, fun hxE => hyNot (Set.mem_image_of_mem Φ hxE)⟩, rfl⟩
        rw [hdiff, hImgHull, hImgEdges]
      refine ⟨hu1_C, hu21_C, hu22_C, hImgInt, ⟨A_k, hEqA, ?_⟩⟩
      intro p q r hpqr
      rw [Int.cast_one, one_mul, hDetA]
      exact mul_pos hDetM hpqr

    have hVertsAll : ∀ u ∈ uTris,
        u.1 ∈ parabolaPoly M ∧ u.2.1 ∈ parabolaPoly M ∧ u.2.2 ∈ parabolaPoly M ∧
        0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨h1, h2, h3, _, _⟩ := hIdxProps k hk
      exact ⟨h1, h2, h3, hUDet _ hu⟩

    have hAffAll : ∀ u ∈ uTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        Set.EqOn Φ A (triHull2D u) ∧
        ∀ p q r : ℝ × ℝ, 0 < det2D (q - p) (r - p) →
          0 < ((1 : ℤ) : ℝ) * det2D (A q - A p) (A r - A p) := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      exact (hIdxProps k hk).2.2.2.2

    have hPW_uTris : List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris := by
      rw [List.pairwise_iff_getElem] at hPW_tris ⊢
      intro i j hi hj hij
      have hi_t : i < tris.length := hLenEq ▸ hi
      have hj_t : j < tris.length := hLenEq ▸ hj
      have hDisj_t := hPW_tris i j hi_t hj_t hij
      have hImg_i := (hIdxProps i hi).2.2.2.1
      have hImg_j := (hIdxProps j hj).2.2.2.1
      rw [Set.disjoint_left] at hDisj_t ⊢
      intro x hxi hxj
      exact hDisj_t (hImg_i ▸ Set.mem_image_of_mem Φ hxi) (hImg_j ▸ Set.mem_image_of_mem Φ hxj)

    have hContUnion : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ u ∈ L, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Φ A (triHull2D u)) →
        IsClosed (⋃ u ∈ L, triHull2D u) ∧ ContinuousOn Φ (⋃ u ∈ L, triHull2D u) := by
      intro L hL
      induction L with
      | nil =>
        have hEmpty : (⋃ u ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D u) = ∅ := by simp
        rw [hEmpty]
        exact ⟨isClosed_empty, continuousOn_empty Φ⟩
      | cons u₀ rest ih =>
        have hSplit : (⋃ u ∈ u₀ :: rest, triHull2D u) =
            triHull2D u₀ ∪ (⋃ u ∈ rest, triHull2D u) := by simp
        rw [hSplit]
        obtain ⟨hCl_rest, hCont_rest⟩ := ih (fun u hu => hL u (List.mem_cons_of_mem u₀ hu))
        obtain ⟨A₀, hEq₀⟩ := hL u₀ List.mem_cons_self
        have hFin₀ : ({u₀.1, u₀.2.1, u₀.2.2} : Set (ℝ × ℝ)).Finite := by simp
        have hCl₀ : IsClosed (triHull2D u₀) := (hFin₀.isCompact_convexHull (𝕜 := ℝ)).isClosed
        have hCont₀ : ContinuousOn Φ (triHull2D u₀) :=
          (AffineMap.continuous_of_finiteDimensional A₀).continuousOn.congr hEq₀
        exact ⟨hCl₀.union hCl_rest, hCont₀.union_of_isClosed hCont_rest hCl₀ hCl_rest⟩

    have hCont : ContinuousOn Φ convC := by
      dsimp only [convC, M]
      rw [← hUnionU]
      exact (hContUnion uTris (fun u hu => by obtain ⟨A, hA, _⟩ := hAffAll u hu; exact ⟨A, hA⟩)).2

    exact ⟨hUnionU, hVertsAll, hPW_uTris, hBij, hCont, hAffAll, fun k α hα => hBdry0 k α hα⟩

  
  have hPart4 : ∀ (uTris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ' : ℝ × ℝ → ℝ × ℝ),
      jordanDisk2D P.reverse = jordanDisk2D P →
      let M := P.length
      let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M}
      (⋃ u' ∈ uTris', triHull2D u') = convC →
      (∀ u' ∈ uTris', u'.1 ∈ parabolaPoly M ∧ u'.2.1 ∈ parabolaPoly M ∧ u'.2.2 ∈ parabolaPoly M ∧
        0 < det2D (u'.2.1 - u'.1) (u'.2.2 - u'.1)) →
      List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris' →
      Set.BijOn Φ' convC (jordanDisk2D P.reverse) →
      ContinuousOn Φ' convC →
      (∀ u' ∈ uTris', ∃ A' : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        Set.EqOn Φ' A' (triHull2D u') ∧
        ∀ p q r : ℝ × ℝ, 0 < det2D (q - p) (r - p) →
          0 < ((1 : ℤ) : ℝ) * det2D (A' q - A' p) (A' r - A' p)) →
      (∀ k : Fin M, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ' ((1 - α) • parabolaPt2D k.val + α • parabolaPt2D ((k.val + 1) % M)) =
          (1 - α) • (P.reverse[k.val]'(by rw [List.length_reverse]; exact k.isLt)) +
            α • (P.reverse[(k.val + 1) % M]'(by
              rw [List.length_reverse]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) →
      ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
        (⋃ u ∈ uTris, triHull2D u) = convC ∧
        (∀ u ∈ uTris, u.1 ∈ parabolaPoly M ∧ u.2.1 ∈ parabolaPoly M ∧ u.2.2 ∈ parabolaPoly M ∧
          0 < det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
        List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris ∧
        Set.BijOn Φ convC (jordanDisk2D P) ∧
        ContinuousOn Φ convC ∧
        (∀ u ∈ uTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
          Set.EqOn Φ A (triHull2D u) ∧
          ∀ p q r : ℝ × ℝ, 0 < det2D (q - p) (r - p) →
            0 < ((-1 : ℤ) : ℝ) * det2D (A q - A p) (A r - A p)) ∧
        (∀ k : Fin M, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          Φ ((1 - α) • parabolaPt2D k.val + α • parabolaPt2D ((k.val + 1) % M)) =
            (1 - α) • (P[k.val]'k.isLt) +
              α • (P[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) := by
    have hM3 : 3 ≤ P.length := hSimp.1
    clear hWind hMeisters hSimp hCCW hHullBary hPosDet hCycOfSub hPart2 hPart3
    intro uTris' Φ' hDiskRev M convC hUnion' hVerts' hPW' hBij' hCont' hAff' hBdry'
    have hM_pos : 0 < M := by omega
    let A_rev : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := parabolaRevAff M
    have hArev_inv : ∀ p : ℝ × ℝ, A_rev (A_rev p) = p := by
      intro p
      dsimp only [A_rev, parabolaRevAff, parabolaRevLin]
      ext <;> simp <;> ring
    have hArev_inj : Function.Injective A_rev :=
      Function.LeftInverse.injective hArev_inv
    have hArev_det : ∀ p q r : ℝ × ℝ,
        det2D (A_rev q - A_rev p) (A_rev r - A_rev p) = -det2D (q - p) (r - p) := by
      intro p q r
      dsimp only [A_rev, parabolaRevAff, parabolaRevLin, det2D]
      simp
      ring
    have hArev_pt : ∀ (k : ℕ), k < M →
        A_rev (parabolaPt2D k) = parabolaPt2D (M - 1 - k) := by
      intro k hk
      have hk_le : k ≤ M - 1 := by omega
      have h1_le : 1 ≤ M := by omega
      have hcast : ((M - 1 - k : ℕ) : ℝ) = (M : ℝ) - 1 - (k : ℝ) := by
        rw [Nat.cast_sub hk_le, Nat.cast_sub h1_le, Nat.cast_one]
      dsimp only [A_rev, parabolaRevAff, parabolaRevLin, parabolaPt2D]
      rw [hcast]
      ext <;> simp <;> ring
    have hArev_memC : ∀ p ∈ parabolaPoly M, A_rev p ∈ parabolaPoly M := by
      intro p hp
      simp only [parabolaPoly, List.mem_ofFn] at hp ⊢
      rcases hp with ⟨m, rfl⟩
      have hm_pt : ((m.val : ℝ), (m.val : ℝ) ^ 2) = parabolaPt2D m.val := rfl
      rw [hm_pt, hArev_pt m.val m.isLt]
      exact ⟨⟨M - 1 - m.val, by omega⟩, rfl⟩
    have hArev_setC : A_rev '' {p : ℝ × ℝ | p ∈ parabolaPoly M} =
        {p : ℝ × ℝ | p ∈ parabolaPoly M} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hArev_memC x hx
      · intro hy
        exact ⟨A_rev y, hArev_memC y hy, hArev_inv y⟩
    have hArev_conv : A_rev '' convC = convC := by
      dsimp only [convC]
      rw [AffineMap.image_convexHull, hArev_setC]
    have hBij_Arev : Set.BijOn A_rev convC convC := by
      refine ⟨fun x hx => hArev_conv ▸ Set.mem_image_of_mem A_rev hx,
        hArev_inj.injOn, ?_⟩
      intro y hy
      rw [← hArev_conv] at hy
      exact hy

    let flipTri : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      fun u' => (A_rev u'.1, A_rev u'.2.2, A_rev u'.2.1)
    let uTris := uTris'.map flipTri
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p => Φ' (A_rev p)

    have hFlipHull : ∀ u' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        triHull2D (flipTri u') = A_rev '' triHull2D u' := by
      intro u'
      dsimp only [triHull2D, flipTri]
      rw [AffineMap.image_convexHull]
      congr 1
      ext z
      simp
      tauto
    have hFlipEdges : ∀ u' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        triEdges2D (flipTri u') = A_rev '' triEdges2D u' := by
      intro u'
      dsimp only [triEdges2D, flipTri]
      rw [Set.image_union, Set.image_union,
          image_segment ℝ A_rev, image_segment ℝ A_rev, image_segment ℝ A_rev,
          segment_symm ℝ (A_rev u'.1) (A_rev u'.2.2),
          segment_symm ℝ (A_rev u'.2.2) (A_rev u'.2.1),
          segment_symm ℝ (A_rev u'.2.1) (A_rev u'.1)]
      ext z
      simp
      tauto
    have hFlipInt : ∀ u' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        triInt2D (flipTri u') = A_rev '' triInt2D u' := by
      intro u'
      dsimp only [triInt2D]
      rw [hFlipHull u', hFlipEdges u', ← Set.image_sdiff hArev_inj]

    refine ⟨uTris, Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : (⋃ u ∈ uTris, triHull2D u) = A_rev '' (⋃ u' ∈ uTris', triHull2D u') := by
        ext y
        simp only [uTris, List.mem_map, Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨u', hu', rfl⟩, hy⟩
          rw [hFlipHull u'] at hy
          rcases hy with ⟨x, hx, rfl⟩
          exact ⟨x, ⟨u', hu', hx⟩, rfl⟩
        · rintro ⟨x, ⟨u', hu', hx⟩, rfl⟩
          refine ⟨flipTri u', ⟨u', hu', rfl⟩, ?_⟩
          rw [hFlipHull u']
          exact Set.mem_image_of_mem A_rev hx
      rw [h1, hUnion', hArev_conv]
    · intro u hu
      rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
      obtain ⟨h1, h2, h3, hdet⟩ := hVerts' u' hu'
      refine ⟨hArev_memC u'.1 h1, hArev_memC u'.2.2 h3, hArev_memC u'.2.1 h2, ?_⟩
      dsimp only [flipTri]
      rw [hArev_det u'.1 u'.2.2 u'.2.1]
      simp only [det2D] at hdet ⊢
      linarith
    · dsimp only [uTris]
      rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ hPW'
      intro u₁ u₂ hDisj
      rw [hFlipInt u₁, hFlipInt u₂]
      exact Set.disjoint_image_of_injective hArev_inj hDisj
    · rw [← hDiskRev]
      exact hBij'.comp hBij_Arev
    · exact hCont'.comp (AffineMap.continuous_of_finiteDimensional A_rev).continuousOn
        hBij_Arev.mapsTo
    · intro u hu
      rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
      obtain ⟨A', hEqA', hDetA'⟩ := hAff' u' hu'
      refine ⟨A'.comp A_rev, ?_, ?_⟩
      · intro x hx
        rw [hFlipHull u'] at hx
        rcases hx with ⟨y, hy, rfl⟩
        change Φ' (A_rev (A_rev y)) = A' (A_rev (A_rev y))
        rw [hArev_inv y]
        exact hEqA' hy
      · intro p q r hpqr
        have h1 : 0 < det2D (A_rev r - A_rev p) (A_rev q - A_rev p) := by
          rw [hArev_det p r q]
          simp only [det2D] at hpqr ⊢
          linarith
        have h2 := hDetA' (A_rev p) (A_rev r) (A_rev q) h1
        rw [Int.cast_one, one_mul] at h2
        change 0 < ((-1 : ℤ) : ℝ) * det2D (A' (A_rev q) - A' (A_rev p)) (A' (A_rev r) - A' (A_rev p))
        rw [Int.cast_neg, Int.cast_one]
        simp only [det2D] at h2 ⊢
        linarith
    · intro k α hα
      have hAffSeg2 : ∀ (B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (a b : ℝ × ℝ) (θ : ℝ),
          B ((1 - θ) • a + θ • b) = (1 - θ) • B a + θ • B b := by
        intro B a b θ
        have h : (1 - θ) • a + θ • b = (θ • (b -ᵥ a)) +ᵥ a := by
          ext <;> simp [vsub_eq_sub, vadd_eq_add] <;> ring
        rw [h, AffineMap.map_vadd, LinearMap.map_smul, AffineMap.linear_apply_vsub]
        ext <;> simp [vsub_eq_sub, vadd_eq_add] <;> ring
      dsimp only [Φ]
      have hkp1_lt : (k.val + 1) % M < M := Nat.mod_lt _ hM_pos
      rw [hAffSeg2 A_rev (parabolaPt2D k.val) (parabolaPt2D ((k.val + 1) % M)) α,
          hArev_pt k.val k.isLt, hArev_pt ((k.val + 1) % M) hkp1_lt]
      let β : ℝ := 1 - α
      have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have h1β : 1 - β = α := by dsimp [β]; ring
      by_cases hk1 : k.val + 1 < M
      · have hmod_k : (k.val + 1) % M = k.val + 1 := Nat.mod_eq_of_lt hk1
        let r : ℕ := M - 2 - k.val
        have hr_lt : r < M := by omega
        have hr1_lt : r + 1 < M := by omega
        have hr1_eq : (r + 1) % M = M - 1 - k.val := by
          rw [Nat.mod_eq_of_lt hr1_lt]; omega
        have hr_eq : r = M - 1 - (k.val + 1) % M := by
          rw [hmod_k]; omega
        have harg : (1 - α) • parabolaPt2D (M - 1 - k.val) +
            α • parabolaPt2D (M - 1 - (k.val + 1) % M) =
            (1 - β) • parabolaPt2D r + β • parabolaPt2D ((r + 1) % M) := by
          rw [h1β, hr1_eq, ← hr_eq, add_comm]
        rw [harg, hBdry' ⟨r, hr_lt⟩ β hβ]
        simp only [h1β, List.getElem_reverse]
        have hidx0 : M - 1 - r = (k.val + 1) % M := by rw [hmod_k]; omega
        have hidx1 : M - 1 - (r + 1) % M = k.val := by rw [hr1_eq]; omega
        have h0 : P[M - 1 - r]'(by omega) = P[(k.val + 1) % M]'hkp1_lt := by
          congr 1
        have h1 : P[M - 1 - (r + 1) % M]'(by omega) = P[k.val]'k.isLt := by
          congr 1
        rw [h0, h1, add_comm]
      · have hk_eq : k.val = M - 1 := by omega
        have hmod_k : (k.val + 1) % M = 0 := by
          have h : k.val + 1 = M := by omega
          rw [h, Nat.mod_self]
        let r : ℕ := M - 1
        have hr_lt : r < M := by omega
        have hr1_eq : (r + 1) % M = 0 := by
          have h : r + 1 = M := by omega
          rw [h, Nat.mod_self]
        have harg : (1 - α) • parabolaPt2D (M - 1 - k.val) +
            α • parabolaPt2D (M - 1 - (k.val + 1) % M) =
            (1 - β) • parabolaPt2D r + β • parabolaPt2D ((r + 1) % M) := by
          have hsub0 : M - 1 - k.val = 0 := by omega
          have hsub1 : M - 1 - (k.val + 1) % M = r := by rw [hmod_k]; omega
          rw [hsub0, hsub1, h1β, hr1_eq, add_comm]
        rw [harg, hBdry' ⟨r, hr_lt⟩ β hβ]
        simp only [h1β, List.getElem_reverse]
        have h0 : P[M - 1 - r]'(by omega) = P[(k.val + 1) % M]'hkp1_lt := by
          congr 1; rw [hmod_k]; omega
        have h1 : P[M - 1 - (r + 1) % M]'(by omega) = P[k.val]'k.isLt := by
          congr 1; rw [hr1_eq, hk_eq]; omega
        rw [h0, h1, add_comm]

  
  have hPart5 : ∀ (M : ℕ) (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      3 ≤ M →
      StrictConvexCCW (parabolaPoly M) →
      (⋃ u ∈ uTris, triHull2D u) = convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M} →
      (∀ u ∈ uTris,
        u.1 ∈ parabolaPoly M ∧ u.2.1 ∈ parabolaPoly M ∧ u.2.2 ∈ parabolaPoly M ∧
        0 < det2D (u.2.1 - u.1) (u.2.2 - u.1)) →
      List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris →
      IsParabolaChordTri M uTris := by
    clear hWind hMeisters P hSimp hCCW hPart2 hPart3 hPart4
    intro M uTris hM3 hCCW hUnion hVerts hPW
    have hM_pos : 0 < M := by omega
    let C := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ C}
    have hCLen : C.length = M := by simp [C, parabolaPoly]
    have hCMemIff : ∀ p : ℝ × ℝ, p ∈ C ↔ ∃ m < M, p = parabolaPt2D m := by
      intro p
      simp only [C, parabolaPoly, List.mem_ofFn, parabolaPt2D]
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨m.val, m.isLt, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨⟨m, hm⟩, rfl⟩
    have hPtMemC : ∀ m < M, parabolaPt2D m ∈ C := fun m hm => (hCMemIff _).mpr ⟨m, hm, rfl⟩
    have hPtInj : ∀ {i j : ℕ}, parabolaPt2D i = parabolaPt2D j → i = j := by
      intro i j h
      exact Nat.cast_inj.mp (congrArg Prod.fst h)
    have hCCW_pts : ∀ {i j k : ℕ}, i < j → j < k → k < M →
        0 < det2D (parabolaPt2D j - parabolaPt2D i) (parabolaPt2D k - parabolaPt2D i) := by
      intro i j k hij hjk hk
      have hkC : k < C.length := by rw [hCLen]; exact hk
      have h := hCCW i j k hij hjk hkC
      simpa only [C, parabolaPoly, List.getElem_ofFn, parabolaPt2D] using h

    have hChordSign : ∀ {p q m : ℕ}, p < q → q < M → m < M →
        (p < m → m < q →
          det2D (parabolaPt2D q - parabolaPt2D p) (parabolaPt2D m - parabolaPt2D p) < 0) ∧
        ((m < p ∨ q < m) →
          0 < det2D (parabolaPt2D q - parabolaPt2D p) (parabolaPt2D m - parabolaPt2D p)) := by
      intro p q m hpq hq hm
      refine ⟨?_, ?_⟩
      · intro hpm hmq
        have h := hCCW_pts hpm hmq hq
        simp only [det2D, Prod.fst_sub, Prod.snd_sub] at h ⊢
        linarith
      · rintro (hmp | hqm)
        · have h := hCCW_pts hmp hpq hq
          simp only [det2D, Prod.fst_sub, Prod.snd_sub] at h ⊢
          linarith
        · exact hCCW_pts hpq hqm hm

    have hCentInInt : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
        (1 / 3 : ℝ) • u.1 + (1 / 3 : ℝ) • u.2.1 + (1 / 3 : ℝ) • u.2.2 ∈ triInt2D u := by
      intro u hdet
      obtain ⟨_, hUniq, _, hIntIff, _⟩ := hPosDet u.1 u.2.1 u.2.2 hdet
      let c := (1 / 3 : ℝ) • u.1 + (1 / 3 : ℝ) • u.2.1 + (1 / 3 : ℝ) • u.2.2
      obtain ⟨hα, hβ, hγ⟩ := hUniq (1 / 3) (1 / 3) (1 / 3) c (by norm_num) rfl
      exact (hIntIff c).mpr ⟨by linarith, by linarith, by linarith⟩

    have hDisjIdx : ∀ i j : Fin uTris.length, i ≠ j →
        Disjoint (triInt2D (uTris[i.val]'i.isLt)) (triInt2D (uTris[j.val]'j.isLt)) := by
      intro i j hij
      have hpw := List.pairwise_iff_getElem.mp hPW
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact hpw i.val j.val i.isLt j.isLt hlt
      · exact absurd (Fin.ext heq) hij
      · exact (hpw j.val i.val j.isLt i.isLt hgt).symm

    have hC2 : uTris ≠ [] := by
      intro hnil
      have h0 : parabolaPt2D 0 ∈ convC :=
        subset_convexHull ℝ {p : ℝ × ℝ | p ∈ C} (hPtMemC 0 hM_pos)
      dsimp only [convC, C] at h0
      rw [← hUnion, hnil] at h0
      simp at h0

    have hC4 : ∀ i j : Fin uTris.length, i ≠ j →
        ({(uTris[i.val]'i.isLt).1, (uTris[i.val]'i.isLt).2.1, (uTris[i.val]'i.isLt).2.2} :
          Set (ℝ × ℝ)) ≠
        {(uTris[j.val]'j.isLt).1, (uTris[j.val]'j.isLt).2.1, (uTris[j.val]'j.isLt).2.2} := by
      intro i j hij hSetEq
      let u_i := uTris[i.val]'i.isLt
      let u_j := uTris[j.val]'j.isLt
      have hdet_i : 0 < det2D (u_i.2.1 - u_i.1) (u_i.2.2 - u_i.1) :=
        (hVerts u_i (List.getElem_mem i.isLt)).2.2.2
      have hdet_j : 0 < det2D (u_j.2.1 - u_j.1) (u_j.2.2 - u_j.1) :=
        (hVerts u_j (List.getElem_mem j.isLt)).2.2.2
      have hIntEq : triInt2D u_j = triInt2D u_i :=
        (hCycOfSub u_i u_j (le_of_eq hSetEq.symm) hdet_i hdet_j).2.2.2
      have hc_i : (1 / 3 : ℝ) • u_i.1 + (1 / 3 : ℝ) • u_i.2.1 + (1 / 3 : ℝ) • u_i.2.2 ∈ triInt2D u_i :=
        hCentInInt u_i hdet_i
      exact Set.disjoint_left.mp (hDisjIdx i j hij) hc_i (hIntEq ▸ hc_i)

    have hC3 : uTris.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      have hij' : uTris[i.val]'i.isLt = uTris[j.val]'j.isLt := hij
      exact hC4 i j hne (by rw [hij'])

    have hSortTri : ∀ u ∈ uTris, ∃ a b c : ℕ,
        a < b ∧ b < c ∧ c < M ∧
        ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) = {parabolaPt2D a, parabolaPt2D b, parabolaPt2D c} ∧
        triHull2D u = triHull2D (parabolaPt2D a, parabolaPt2D b, parabolaPt2D c) ∧
        triInt2D u = triInt2D (parabolaPt2D a, parabolaPt2D b, parabolaPt2D c) := by
      intro u hu
      obtain ⟨hc1, hc2, hc3, hdet⟩ := hVerts u hu
      obtain ⟨i, hi, hu1⟩ := (hCMemIff u.1).mp hc1
      obtain ⟨j, hj, hu2⟩ := (hCMemIff u.2.1).mp hc2
      obtain ⟨k, hk, hu3⟩ := (hCMemIff u.2.2).mp hc3
      have hij_ne : i ≠ j := by
        rintro rfl; rw [hu1, hu2] at hdet; simp [det2D] at hdet
      have hjk_ne : j ≠ k := by
        rintro rfl; rw [hu2, hu3] at hdet; simp [det2D] at hdet; linarith
      have hik_ne : i ≠ k := by
        rintro rfl; rw [hu1, hu3] at hdet; simp [det2D] at hdet
      have hSort3 : ∃ a b c : ℕ, a < b ∧ b < c ∧ c < M ∧
          ({i, j, k} : Set ℕ) = {a, b, c} := by
        by_cases hij : i < j
        · by_cases hjk : j < k
          · exact ⟨i, j, k, hij, hjk, hk, rfl⟩
          · by_cases hik : i < k
            · exact ⟨i, k, j, hik, by omega, hj, by ext; simp; tauto⟩
            · exact ⟨k, i, j, by omega, hij, hj, by ext; simp; tauto⟩
        · by_cases hjk : j < k
          · by_cases hik : i < k
            · exact ⟨j, i, k, by omega, hik, hk, by ext; simp; tauto⟩
            · exact ⟨j, k, i, hjk, by omega, hi, by ext; simp; tauto⟩
          · exact ⟨k, j, i, by omega, by omega, hi, by ext; simp; tauto⟩
      obtain ⟨a, b, c, hab, hbc, hc, hSetIdx⟩ := hSort3
      have hSetPts : ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) =
          {parabolaPt2D a, parabolaPt2D b, parabolaPt2D c} := by
        rw [hu1, hu2, hu3]
        have h1 : ({parabolaPt2D i, parabolaPt2D j, parabolaPt2D k} : Set (ℝ × ℝ)) =
            parabolaPt2D '' ({i, j, k} : Set ℕ) := by simp
        have h2 : ({parabolaPt2D a, parabolaPt2D b, parabolaPt2D c} : Set (ℝ × ℝ)) =
            parabolaPt2D '' ({a, b, c} : Set ℕ) := by simp
        rw [h1, h2, hSetIdx]
      obtain ⟨_, hHull, _, hInt⟩ := hCycOfSub
        (parabolaPt2D a, parabolaPt2D b, parabolaPt2D c) u
        (le_of_eq hSetPts) (hCCW_pts hab hbc hc) hdet
      exact ⟨a, b, c, hab, hbc, hc, hSetPts, hHull, hInt⟩

    have hPosCombInHull : ∀ (K : Set (ℝ × ℝ)) (v₁ v₂ v₃ : ℝ × ℝ) (α β γ : ℝ),
        0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        (0 < α → v₁ ∈ K) → (0 < β → v₂ ∈ K) → (0 < γ → v₃ ∈ K) →
        α • v₁ + β • v₂ + γ • v₃ ∈ convexHull ℝ K := by
      intro K v₁ v₂ v₃ α β γ hα hβ hγ hsum h1 h2 h3
      have hConv : Convex ℝ (convexHull ℝ K) := convex_convexHull ℝ K
      have hSub : K ⊆ convexHull ℝ K := subset_convexHull ℝ K
      rcases eq_or_lt_of_le hα with rfl | hα_pos <;>
        rcases eq_or_lt_of_le hβ with rfl | hβ_pos <;>
        rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · linarith
      · have hγ1 : γ = 1 := by linarith
        simpa [hγ1] using hSub (h3 hγ_pos)
      · have hβ1 : β = 1 := by linarith
        simpa [hβ1] using hSub (h2 hβ_pos)
      · simp only [zero_smul, zero_add]
        exact hConv (hSub (h2 hβ_pos)) (hSub (h3 hγ_pos)) hβ_pos.le hγ_pos.le (by linarith)
      · have hα1 : α = 1 := by linarith
        simpa [hα1] using hSub (h1 hα_pos)
      · simp only [zero_smul, add_zero]
        exact hConv (hSub (h1 hα_pos)) (hSub (h3 hγ_pos)) hα_pos.le hγ_pos.le (by linarith)
      · simp only [zero_smul, add_zero]
        exact hConv (hSub (h1 hα_pos)) (hSub (h2 hβ_pos)) hα_pos.le hβ_pos.le (by linarith)
      · have hbc_pos : 0 < β + γ := by linarith
        let q := (β / (β + γ)) • v₂ + (γ / (β + γ)) • v₃
        have hq : q ∈ convexHull ℝ K :=
          hConv (hSub (h2 hβ_pos)) (hSub (h3 hγ_pos))
            (div_nonneg hβ_pos.le hbc_pos.le) (div_nonneg hγ_pos.le hbc_pos.le)
            (by field_simp [hbc_pos.ne'])
        have heq : α • v₁ + β • v₂ + γ • v₃ = α • v₁ + (β + γ) • q := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hbc_pos.ne', mul_div_cancel₀ _ hbc_pos.ne', add_assoc]
        rw [heq]
        exact hConv (hSub (h1 hα_pos)) hq hα_pos.le hbc_pos.le (by linarith)

    have hC8 : ∀ u₁ ∈ uTris, ∀ u₂ ∈ uTris,
        triHull2D u₁ ∩ triHull2D u₂ =
          convexHull ℝ (({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) ∩ {u₂.1, u₂.2.1, u₂.2.2}) := by
      have hHalfspaceInter : ∀ (u₁ u₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (P₀ Q₀ : ℝ × ℝ) (ε : ℝ),
          let L : ℝ × ℝ → ℝ := fun x => ε * det2D (Q₀ - P₀) (x - P₀)
          (∀ v ∈ ({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)), 0 ≤ L v) →
          (∀ w ∈ ({u₂.1, u₂.2.1, u₂.2.2} : Set (ℝ × ℝ)),
            L w ≤ 0 ∧ (L w = 0 → w ∈ ({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)))) →
          triHull2D u₁ ∩ triHull2D u₂ ⊆
            convexHull ℝ (({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) ∩ {u₂.1, u₂.2.1, u₂.2.2}) := by
        intro u₁ u₂ P₀ Q₀ ε L hL1 hL2 x ⟨hx1, hx2⟩
        have hLAff : ∀ (x₁ x₂ x₃ : ℝ × ℝ) (a b c : ℝ), a + b + c = 1 →
            L (a • x₁ + b • x₂ + c • x₃) = a * L x₁ + b * L x₂ + c * L x₃ := by
          intro x₁ x₂ x₃ a b c hsum
          have ha : a = 1 - b - c := by linarith
          rw [ha]
          simp [L, det2D]
          ring
        rcases (hHullBary u₁.1 u₁.2.1 u₁.2.2 x).mp hx1 with ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, hx_eq1⟩
        have hLx_nonneg : 0 ≤ L x := by
          rw [hx_eq1, hLAff _ _ _ _ _ _ hsum₁]
          exact add_nonneg (add_nonneg (mul_nonneg ha₁ (hL1 u₁.1 (by simp)))
            (mul_nonneg hb₁ (hL1 u₁.2.1 (by simp))))
            (mul_nonneg hc₁ (hL1 u₁.2.2 (by simp)))
        rcases (hHullBary u₂.1 u₂.2.1 u₂.2.2 x).mp hx2 with ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hsum₂, hx_eq2⟩
        have hL2_1 := hL2 u₂.1 (by simp)
        have hL2_2 := hL2 u₂.2.1 (by simp)
        have hL2_3 := hL2 u₂.2.2 (by simp)
        have hLx_eq2 : L x = a₂ * L u₂.1 + b₂ * L u₂.2.1 + c₂ * L u₂.2.2 := by
          rw [hx_eq2, hLAff _ _ _ _ _ _ hsum₂]
        have ht1 : a₂ * L u₂.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha₂ hL2_1.1
        have ht2 : b₂ * L u₂.2.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb₂ hL2_2.1
        have ht3 : c₂ * L u₂.2.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₂ hL2_3.1
        rw [hx_eq2]
        refine hPosCombInHull _ u₂.1 u₂.2.1 u₂.2.2 a₂ b₂ c₂ ha₂ hb₂ hc₂ hsum₂ ?_ ?_ ?_
        · intro ha_pos
          have h0 : L u₂.1 = 0 := by nlinarith
          exact ⟨hL2_1.2 h0, by simp⟩
        · intro hb_pos
          have h0 : L u₂.2.1 = 0 := by nlinarith
          exact ⟨hL2_2.2 h0, by simp⟩
        · intro hc_pos
          have h0 : L u₂.2.2 = 0 := by nlinarith
          exact ⟨hL2_3.2 h0, by simp⟩

      have hEdgeRep : ∀ {a b c p q : ℕ}, a < b → b < c → c < M → p < q →
          p ∈ ({a, b, c} : Set ℕ) → q ∈ ({a, b, c} : Set ℕ) →
          ∃ (X Y Z : ℝ × ℝ) (ε : ℝ),
            ((ε = 1 ∧ X = parabolaPt2D p ∧ Y = parabolaPt2D q) ∨
             (ε = -1 ∧ X = parabolaPt2D q ∧ Y = parabolaPt2D p)) ∧
            0 < det2D (Y - X) (Z - X) ∧
            triInt2D (X, Y, Z) = triInt2D (parabolaPt2D a, parabolaPt2D b, parabolaPt2D c) := by
        intro a b c p q hab hbc hc hpq hp hq
        have hdet0 : 0 < det2D (parabolaPt2D b - parabolaPt2D a) (parabolaPt2D c - parabolaPt2D a) :=
          hCCW_pts hab hbc hc
        have hPair : (p = a ∧ q = b) ∨ (p = b ∧ q = c) ∨ (p = a ∧ q = c) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
          omega
        rcases hPair with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
        · rw [hp_eq, hq_eq]
          exact ⟨parabolaPt2D a, parabolaPt2D b, parabolaPt2D c, 1,
            Or.inl ⟨rfl, rfl, rfl⟩, hdet0, rfl⟩
        · rw [hp_eq, hq_eq]
          have hdet1 : 0 < det2D (parabolaPt2D c - parabolaPt2D b) (parabolaPt2D a - parabolaPt2D b) := by
            simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hdet0 ⊢; linarith
          have hInt1 := (hCycOfSub (parabolaPt2D a, parabolaPt2D b, parabolaPt2D c)
            (parabolaPt2D b, parabolaPt2D c, parabolaPt2D a)
            (by intro z hz; simp at hz ⊢; tauto) hdet0 hdet1).2.2.2
          exact ⟨parabolaPt2D b, parabolaPt2D c, parabolaPt2D a, 1,
            Or.inl ⟨rfl, rfl, rfl⟩, hdet1, hInt1⟩
        · rw [hp_eq, hq_eq]
          have hdet2 : 0 < det2D (parabolaPt2D a - parabolaPt2D c) (parabolaPt2D b - parabolaPt2D c) := by
            simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hdet0 ⊢; linarith
          have hInt2 := (hCycOfSub (parabolaPt2D a, parabolaPt2D b, parabolaPt2D c)
            (parabolaPt2D c, parabolaPt2D a, parabolaPt2D b)
            (by intro z hz; simp at hz ⊢; tauto) hdet0 hdet2).2.2.2
          exact ⟨parabolaPt2D c, parabolaPt2D a, parabolaPt2D b, -1,
            Or.inr ⟨rfl, rfl, rfl⟩, hdet2, hInt2⟩

      have hAlt4NotDisj : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ p₁ q₁ p₂ q₂ : ℕ},
          a₁ < b₁ → b₁ < c₁ → c₁ < M →
          a₂ < b₂ → b₂ < c₂ → c₂ < M →
          p₁ < p₂ → p₂ < q₁ → q₁ < q₂ → q₂ < M →
          p₁ ∈ ({a₁, b₁, c₁} : Set ℕ) → q₁ ∈ ({a₁, b₁, c₁} : Set ℕ) →
          p₂ ∈ ({a₂, b₂, c₂} : Set ℕ) → q₂ ∈ ({a₂, b₂, c₂} : Set ℕ) →
          ¬ Disjoint (triInt2D (parabolaPt2D a₁, parabolaPt2D b₁, parabolaPt2D c₁))
                     (triInt2D (parabolaPt2D a₂, parabolaPt2D b₂, parabolaPt2D c₂)) := by
        intro a₁ b₁ c₁ a₂ b₂ c₂ p₁ q₁ p₂ q₂
          hab₁ hbc₁ hc₁ hab₂ hbc₂ hc₂ h12 h23 h34 h4M hp₁ hq₁ hp₂ hq₂ hDisj
        obtain ⟨X₁, Y₁, Z₁, ε₁, hXY₁, hdet₁, hInt₁⟩ :=
          hEdgeRep hab₁ hbc₁ hc₁ (lt_trans h12 h23) hp₁ hq₁
        obtain ⟨X₂, Y₂, Z₂, ε₂, hXY₂, hdet₂, hInt₂⟩ :=
          hEdgeRep hab₂ hbc₂ hc₂ (lt_trans h23 h34) hp₂ hq₂
        let A := parabolaPt2D p₁
        let B := parabolaPt2D p₂
        let D := parabolaPt2D q₁
        let E := parabolaPt2D q₂
        have hΔ₁ : 0 < det2D (B - A) (D - A) := hCCW_pts h12 h23 (lt_trans h34 h4M)
        have hΔ₂ : 0 < det2D (D - A) (E - A) := hCCW_pts (lt_trans h12 h23) h34 h4M
        have hΔ₃ : 0 < det2D (D - B) (E - B) := hCCW_pts h23 h34 h4M
        have hΔ₄ : 0 < det2D (B - A) (E - A) := hCCW_pts h12 (lt_trans h23 h34) h4M
        let S : ℝ := det2D (D - A) (E - B)
        have hS_eq12 : S = det2D (B - A) (D - A) + det2D (D - A) (E - A) := by
          dsimp only [S, det2D]; simp; ring
        have hS_eq34 : S = det2D (D - B) (E - B) + det2D (B - A) (E - A) := by
          dsimp only [S, det2D]; simp; ring
        have hS_pos : 0 < S := by linarith
        have hS_ne : S ≠ 0 := ne_of_gt hS_pos
        let lam₁ : ℝ := det2D (B - A) (E - A) / S
        let lam₂ : ℝ := det2D (B - A) (D - A) / S
        have hlam₁_mem : lam₁ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hΔ₄ hS_pos, (div_lt_one hS_pos).mpr (by linarith)⟩
        have hlam₂_mem : lam₂ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hΔ₁ hS_pos, (div_lt_one hS_pos).mpr (by linarith)⟩
        let w_star : ℝ × ℝ := (1 - lam₁) • A + lam₁ • D
        have hw_eq2 : w_star = (1 - lam₂) • B + lam₂ • E := by
          dsimp only [w_star, lam₁, lam₂]
          ext <;> simp <;> field_simp [hS_ne] <;> dsimp only [S, det2D] <;> simp <;> ring
        let d_vec : ℝ × ℝ := (-ε₂) • (D - A) + ε₁ • (E - B)
        have hNudge₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
            w_star + δ • d_vec ∈ triInt2D (X₁, Y₁, Z₁) := by
          have hInw := (hPosDet X₁ Y₁ Z₁ hdet₁).2.2.2.2
          rcases hXY₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have hd1 : 0 < det2D (D - A) d_vec := by
              have heq : det2D (D - A) d_vec = S := by
                dsimp only [d_vec, S, det2D]; simp; ring
              linarith
            exact hInw lam₁ d_vec hlam₁_mem hd1
          · have hd1 : 0 < det2D (A - D) d_vec := by
              have heq : det2D (A - D) d_vec = S := by
                dsimp only [d_vec, S, det2D]; simp; ring
              linarith
            have h1m : 1 - lam₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hlam₁_mem.2], by linarith [hlam₁_mem.1]⟩
            obtain ⟨δ₁, hδ₁, hsub⟩ := hInw (1 - lam₁) d_vec h1m hd1
            refine ⟨δ₁, hδ₁, fun δ h0 hlt => ?_⟩
            have hw' : w_star = (1 - (1 - lam₁)) • D + (1 - lam₁) • A := by
              dsimp only [w_star]; ext <;> simp <;> ring
            rw [hw']
            exact hsub δ h0 hlt
        have hNudge₂ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₂ →
            w_star + δ • d_vec ∈ triInt2D (X₂, Y₂, Z₂) := by
          have hInw := (hPosDet X₂ Y₂ Z₂ hdet₂).2.2.2.2
          rcases hXY₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have hd2 : 0 < det2D (E - B) d_vec := by
              have heq : det2D (E - B) d_vec = S := by
                dsimp only [d_vec, S, det2D]; simp; ring
              linarith
            obtain ⟨δ₂, hδ₂, hsub⟩ := hInw lam₂ d_vec hlam₂_mem hd2
            refine ⟨δ₂, hδ₂, fun δ h0 hlt => ?_⟩
            rw [hw_eq2]
            exact hsub δ h0 hlt
          · have hd2 : 0 < det2D (B - E) d_vec := by
              have heq : det2D (B - E) d_vec = S := by
                dsimp only [d_vec, S, det2D]; simp; ring
              linarith
            have h1m : 1 - lam₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hlam₂_mem.2], by linarith [hlam₂_mem.1]⟩
            obtain ⟨δ₂, hδ₂, hsub⟩ := hInw (1 - lam₂) d_vec h1m hd2
            refine ⟨δ₂, hδ₂, fun δ h0 hlt => ?_⟩
            have hw' : w_star = (1 - (1 - lam₂)) • E + (1 - lam₂) • B := by
              rw [hw_eq2]; ext <;> simp <;> ring
            rw [hw']
            exact hsub δ h0 hlt
        obtain ⟨δ₁, hδ₁, hN₁⟩ := hNudge₁
        obtain ⟨δ₂, hδ₂, hN₂⟩ := hNudge₂
        let δ := min δ₁ δ₂ / 2
        have hδ_pos : 0 < δ := div_pos (lt_min hδ₁ hδ₂) two_pos
        have hδ_lt1 : δ < δ₁ := lt_of_lt_of_le (div_two_lt_of_pos (lt_min hδ₁ hδ₂)) (min_le_left _ _)
        have hδ_lt2 : δ < δ₂ := lt_of_lt_of_le (div_two_lt_of_pos (lt_min hδ₁ hδ₂)) (min_le_right _ _)
        have hm1 : w_star + δ • d_vec ∈ triInt2D (parabolaPt2D a₁, parabolaPt2D b₁, parabolaPt2D c₁) :=
          hInt₁ ▸ hN₁ δ hδ_pos hδ_lt1
        have hm2 : w_star + δ • d_vec ∈ triInt2D (parabolaPt2D a₂, parabolaPt2D b₂, parabolaPt2D c₂) :=
          hInt₂ ▸ hN₂ δ hδ_pos hδ_lt2
        exact Set.disjoint_left.mp hDisj hm1 hm2

      have hPresburgerDichot : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ),
          a₁ < b₁ → b₁ < c₁ → a₂ < b₂ → b₂ < c₂ →
          ¬ (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) →
          (a₁ ≤ a₂ ∧ c₂ ≤ b₁) ∨
          (b₁ ≤ a₂ ∧ c₂ ≤ c₁) ∨
          ((a₂ ≤ a₁ ∨ c₁ ≤ a₂) ∧ (b₂ ≤ a₁ ∨ c₁ ≤ b₂) ∧ (c₂ ≤ a₁ ∨ c₁ ≤ c₂)) ∨
          ∃ p₁ q₁ p₂ q₂ : ℕ,
            p₁ ∈ ({a₁, b₁, c₁} : Set ℕ) ∧ q₁ ∈ ({a₁, b₁, c₁} : Set ℕ) ∧
            p₂ ∈ ({a₂, b₂, c₂} : Set ℕ) ∧ q₂ ∈ ({a₂, b₂, c₂} : Set ℕ) ∧
            ((p₁ < p₂ ∧ p₂ < q₁ ∧ q₁ < q₂) ∨ (p₂ < p₁ ∧ p₁ < q₂ ∧ q₂ < q₁)) := by
        clear hHalfspaceInter hEdgeRep hAlt4NotDisj
        intro a₁ b₁ c₁ a₂ b₂ c₂ hab₁ hbc₁ hab₂ hbc₂ hne
        by_cases hS1 : a₁ ≤ a₂ ∧ c₂ ≤ b₁
        · exact Or.inl hS1
        · by_cases hS2 : b₁ ≤ a₂ ∧ c₂ ≤ c₁
          · exact Or.inr (Or.inl hS2)
          · by_cases hS3 : (a₂ ≤ a₁ ∨ c₁ ≤ a₂) ∧ (b₂ ≤ a₁ ∨ c₁ ≤ b₂) ∧ (c₂ ≤ a₁ ∨ c₁ ≤ c₂)
            · exact Or.inr (Or.inr (Or.inl hS3))
            · right; right; right
              have hAlt18 :
                  (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁) ∨
                  (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < c₂) ∨ (a₂ < a₁ ∧ a₁ < c₂ ∧ c₂ < b₁) ∨
                  (a₁ < b₂ ∧ b₂ < b₁ ∧ b₁ < c₂) ∨ (b₂ < a₁ ∧ a₁ < c₂ ∧ c₂ < b₁) ∨
                  (b₁ < a₂ ∧ a₂ < c₁ ∧ c₁ < b₂) ∨ (a₂ < b₁ ∧ b₁ < b₂ ∧ b₂ < c₁) ∨
                  (b₁ < a₂ ∧ a₂ < c₁ ∧ c₁ < c₂) ∨ (a₂ < b₁ ∧ b₁ < c₂ ∧ c₂ < c₁) ∨
                  (b₁ < b₂ ∧ b₂ < c₁ ∧ c₁ < c₂) ∨ (b₂ < b₁ ∧ b₁ < c₂ ∧ c₂ < c₁) ∨
                  (a₁ < a₂ ∧ a₂ < c₁ ∧ c₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < c₁) ∨
                  (a₁ < a₂ ∧ a₂ < c₁ ∧ c₁ < c₂) ∨ (a₂ < a₁ ∧ a₁ < c₂ ∧ c₂ < c₁) ∨
                  (a₁ < b₂ ∧ b₂ < c₁ ∧ c₁ < c₂) ∨ (b₂ < a₁ ∧ a₁ < c₂ ∧ c₂ < c₁) := by
                omega
              rcases hAlt18 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
              · exact ⟨a₁, b₁, a₂, b₂, by simp, by simp, by simp, by simp, Or.inl h⟩
              · exact ⟨a₁, b₁, a₂, b₂, by simp, by simp, by simp, by simp, Or.inr h⟩
              · exact ⟨a₁, b₁, a₂, c₂, by simp, by simp, by simp, by simp, Or.inl h⟩
              · exact ⟨a₁, b₁, a₂, c₂, by simp, by simp, by simp, by simp, Or.inr h⟩
              · exact ⟨a₁, b₁, b₂, c₂, by simp, by simp, by simp, by simp, Or.inl h⟩
              · exact ⟨a₁, b₁, b₂, c₂, by simp, by simp, by simp, by simp, Or.inr h⟩
              · exact ⟨b₁, c₁, a₂, b₂, by simp, by simp, by simp, by simp, Or.inl h⟩
              · exact ⟨b₁, c₁, a₂, b₂, by simp, by simp, by simp, by simp, Or.inr h⟩
              · exact ⟨b₁, c₁, a₂, c₂, by simp, by simp, by simp, by simp, Or.inl h⟩
              · exact ⟨b₁, c₁, a₂, c₂, by simp, by simp, by simp, by simp, Or.inr h⟩
              · exact ⟨b₁, c₁, b₂, c₂, by simp, by simp, by simp, by simp, Or.inl h⟩
              · exact ⟨b₁, c₁, b₂, c₂, by simp, by simp, by simp, by simp, Or.inr h⟩
              · exact ⟨a₁, c₁, a₂, b₂, by simp, by simp, by simp, by simp, Or.inl h⟩
              · exact ⟨a₁, c₁, a₂, b₂, by simp, by simp, by simp, by simp, Or.inr h⟩
              · exact ⟨a₁, c₁, a₂, c₂, by simp, by simp, by simp, by simp, Or.inl h⟩
              · exact ⟨a₁, c₁, a₂, c₂, by simp, by simp, by simp, by simp, Or.inr h⟩
              · exact ⟨a₁, c₁, b₂, c₂, by simp, by simp, by simp, by simp, Or.inl h⟩
              · exact ⟨a₁, c₁, b₂, c₂, by simp, by simp, by simp, by simp, Or.inr h⟩

      intro u₁ hu₁ u₂ hu₂
      apply Set.Subset.antisymm
      · by_cases heq_u : u₁ = u₂
        · subst heq_u
          rw [Set.inter_self, Set.inter_self]
          rfl
        · obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hu₁
          obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hu₂
          have hij_fin : (⟨i₁, hi₁⟩ : Fin uTris.length) ≠ ⟨i₂, hi₂⟩ := by
            intro h; exact heq_u (by congr 1; exact Fin.mk.inj h)
          have hDisj12 := hDisjIdx ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hij_fin
          have hSetNe := hC4 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hij_fin
          obtain ⟨a₁, b₁, c₁, hab₁, hbc₁, hc₁, hSet₁, hHull₁, hInt₁⟩ :=
            hSortTri (uTris[i₁]'hi₁) (List.getElem_mem hi₁)
          obtain ⟨a₂, b₂, c₂, hab₂, hbc₂, hc₂, hSet₂, hHull₂, hInt₂⟩ :=
            hSortTri (uTris[i₂]'hi₂) (List.getElem_mem hi₂)
          have hTupleNe : ¬ (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) := by
            rintro ⟨rfl, rfl, rfl⟩
            exact hSetNe (hSet₁.trans hSet₂.symm)
          rw [hHull₁, hHull₂, hSet₁, hSet₂]
          rw [hInt₁, hInt₂] at hDisj12
          rcases hPresburgerDichot a₁ b₁ c₁ a₂ b₂ c₂ hab₁ hbc₁ hab₂ hbc₂ hTupleNe with
              ⟨ha12, hc2b1⟩ | ⟨hb1a2, hc2c1⟩ | ⟨h3a, h3b, h3c⟩ |
              ⟨p₁, q₁, p₂, q₂, hp₁, hq₁, hp₂, hq₂, hAlt⟩
          · refine hHalfspaceInter
              (parabolaPt2D a₁, parabolaPt2D b₁, parabolaPt2D c₁)
              (parabolaPt2D a₂, parabolaPt2D b₂, parabolaPt2D c₂)
              (parabolaPt2D a₁) (parabolaPt2D b₁) 1 ?_ ?_
            · rintro v (rfl | rfl | rfl)
              · simp [det2D]
              · simp [det2D]; linarith
              · dsimp only
                rw [one_mul]
                exact le_of_lt ((hChordSign hab₁ (lt_trans hbc₁ hc₁) hc₁).2 (Or.inr hbc₁))
            · have hCheck : ∀ m : ℕ, m < M → a₁ ≤ m → m ≤ b₁ →
                  (1 : ℝ) * det2D (parabolaPt2D b₁ - parabolaPt2D a₁)
                    (parabolaPt2D m - parabolaPt2D a₁) ≤ 0 ∧
                  ((1 : ℝ) * det2D (parabolaPt2D b₁ - parabolaPt2D a₁)
                    (parabolaPt2D m - parabolaPt2D a₁) = 0 →
                    parabolaPt2D m ∈ ({parabolaPt2D a₁, parabolaPt2D b₁, parabolaPt2D c₁} : Set (ℝ × ℝ))) := by
                intro m hm hlo hhi
                rw [one_mul]
                rcases eq_or_lt_of_le hlo with rfl | hgt
                · exact ⟨by simp [det2D], fun _ => by simp⟩
                · rcases eq_or_lt_of_le hhi with rfl | hlt
                  · exact ⟨by simp [det2D]; linarith, fun _ => by simp⟩
                  · have hneg := (hChordSign hab₁ (lt_trans hbc₁ hc₁) hm).1 hgt hlt
                    exact ⟨le_of_lt hneg, fun h0 => absurd h0 (ne_of_lt hneg)⟩
              rintro w (rfl | rfl | rfl)
              · exact hCheck a₂ (lt_trans hab₂ (lt_trans hbc₂ hc₂)) ha12 (by omega)
              · exact hCheck b₂ (lt_trans hbc₂ hc₂) (by omega) (by omega)
              · exact hCheck c₂ hc₂ (by omega) hc2b1
          · refine hHalfspaceInter
              (parabolaPt2D a₁, parabolaPt2D b₁, parabolaPt2D c₁)
              (parabolaPt2D a₂, parabolaPt2D b₂, parabolaPt2D c₂)
              (parabolaPt2D b₁) (parabolaPt2D c₁) 1 ?_ ?_
            · rintro v (rfl | rfl | rfl)
              · dsimp only
                rw [one_mul]
                exact le_of_lt ((hChordSign hbc₁ hc₁ (lt_trans hab₁ (lt_trans hbc₁ hc₁))).2 (Or.inl hab₁))
              · simp [det2D]
              · simp [det2D]; linarith
            · have hCheck : ∀ m : ℕ, m < M → b₁ ≤ m → m ≤ c₁ →
                  (1 : ℝ) * det2D (parabolaPt2D c₁ - parabolaPt2D b₁)
                    (parabolaPt2D m - parabolaPt2D b₁) ≤ 0 ∧
                  ((1 : ℝ) * det2D (parabolaPt2D c₁ - parabolaPt2D b₁)
                    (parabolaPt2D m - parabolaPt2D b₁) = 0 →
                    parabolaPt2D m ∈ ({parabolaPt2D a₁, parabolaPt2D b₁, parabolaPt2D c₁} : Set (ℝ × ℝ))) := by
                intro m hm hlo hhi
                rw [one_mul]
                rcases eq_or_lt_of_le hlo with rfl | hgt
                · exact ⟨by simp [det2D], fun _ => by simp⟩
                · rcases eq_or_lt_of_le hhi with rfl | hlt
                  · exact ⟨by simp [det2D]; linarith, fun _ => by simp⟩
                  · have hneg := (hChordSign hbc₁ hc₁ hm).1 hgt hlt
                    exact ⟨le_of_lt hneg, fun h0 => absurd h0 (ne_of_lt hneg)⟩
              rintro w (rfl | rfl | rfl)
              · exact hCheck a₂ (lt_trans hab₂ (lt_trans hbc₂ hc₂)) hb1a2 (by omega)
              · exact hCheck b₂ (lt_trans hbc₂ hc₂) (by omega) (by omega)
              · exact hCheck c₂ hc₂ (by omega) hc2c1
          · refine hHalfspaceInter
              (parabolaPt2D a₁, parabolaPt2D b₁, parabolaPt2D c₁)
              (parabolaPt2D a₂, parabolaPt2D b₂, parabolaPt2D c₂)
              (parabolaPt2D a₁) (parabolaPt2D c₁) (-1) ?_ ?_
            · rintro v (rfl | rfl | rfl)
              · simp [det2D]
              · dsimp only
                have hneg := (hChordSign (lt_trans hab₁ hbc₁) hc₁ (lt_trans hbc₁ hc₁)).1 hab₁ hbc₁
                linarith
              · simp [det2D]; linarith
            · have hCheck : ∀ m : ℕ, m < M → (m ≤ a₁ ∨ c₁ ≤ m) →
                  (-1 : ℝ) * det2D (parabolaPt2D c₁ - parabolaPt2D a₁)
                    (parabolaPt2D m - parabolaPt2D a₁) ≤ 0 ∧
                  ((-1 : ℝ) * det2D (parabolaPt2D c₁ - parabolaPt2D a₁)
                    (parabolaPt2D m - parabolaPt2D a₁) = 0 →
                    parabolaPt2D m ∈ ({parabolaPt2D a₁, parabolaPt2D b₁, parabolaPt2D c₁} : Set (ℝ × ℝ))) := by
                intro m hm hout
                rcases hout with hle | hge
                · rcases eq_or_lt_of_le hle with rfl | hlt
                  · exact ⟨by simp [det2D], fun _ => by simp⟩
                  · have hpos := (hChordSign (lt_trans hab₁ hbc₁) hc₁ hm).2 (Or.inl hlt)
                    exact ⟨by linarith, fun h0 => by linarith⟩
                · rcases eq_or_lt_of_le hge with rfl | hgt
                  · exact ⟨by simp [det2D]; linarith, fun _ => by simp⟩
                  · have hpos := (hChordSign (lt_trans hab₁ hbc₁) hc₁ hm).2 (Or.inr hgt)
                    exact ⟨by linarith, fun h0 => by linarith⟩
              rintro w (rfl | rfl | rfl)
              · exact hCheck a₂ (lt_trans hab₂ (lt_trans hbc₂ hc₂)) h3a
              · exact hCheck b₂ (lt_trans hbc₂ hc₂) h3b
              · exact hCheck c₂ hc₂ h3c
          · exfalso
            have hq₁_lt : q₁ < M := by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq₁
              rcases hq₁ with rfl | rfl | rfl <;> omega
            have hq₂_lt : q₂ < M := by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq₂
              rcases hq₂ with rfl | rfl | rfl <;> omega
            rcases hAlt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact hAlt4NotDisj hab₁ hbc₁ hc₁ hab₂ hbc₂ hc₂ h1 h2 h3 hq₂_lt hp₁ hq₁ hp₂ hq₂ hDisj12
            · exact hAlt4NotDisj hab₂ hbc₂ hc₂ hab₁ hbc₁ hc₁ h1 h2 h3 hq₁_lt hp₂ hq₂ hp₁ hq₁ hDisj12.symm
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)

    have hDirEdgeCyc : ∀ (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ × ℝ),
        0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
        (a, b) ∈ [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)] →
        ∃ c : ℝ × ℝ,
          c ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) ∧
          ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) = {a, b, c} ∧
          0 < det2D (b - a) (c - a) ∧
          triHull2D u = triHull2D (a, b, c) ∧
          triInt2D u = triInt2D (a, b, c) := by
      intro u a b hdet hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with heq | heq | heq
      · cases heq
        exact ⟨u.2.2, by simp, rfl, hdet, rfl, rfl⟩
      · cases heq
        have hdet' : 0 < det2D (u.2.2 - u.2.1) (u.1 - u.2.1) := by
          simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hdet ⊢; linarith
        obtain ⟨_, hH, _, hI⟩ := hCycOfSub u (u.2.1, u.2.2, u.1)
          (by intro z hz; simp at hz ⊢; tauto) hdet hdet'
        exact ⟨u.1, by simp, by ext z; simp; tauto, hdet', hH.symm, hI.symm⟩
      · cases heq
        have hdet' : 0 < det2D (u.1 - u.2.2) (u.2.1 - u.2.2) := by
          simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hdet ⊢; linarith
        obtain ⟨_, hH, _, hI⟩ := hCycOfSub u (u.2.2, u.1, u.2.1)
          (by intro z hz; simp at hz ⊢; tauto) hdet hdet'
        exact ⟨u.2.1, by simp, by ext z; simp; tauto, hdet', hH.symm, hI.symm⟩

    have hDirEdgeUniq : ∀ (a b : ℝ × ℝ) (idx₁ idx₂ : Fin uTris.length),
        a ≠ b →
        (a, b) ∈ [((uTris[idx₁.val]'idx₁.isLt).1, (uTris[idx₁.val]'idx₁.isLt).2.1),
                  ((uTris[idx₁.val]'idx₁.isLt).2.1, (uTris[idx₁.val]'idx₁.isLt).2.2),
                  ((uTris[idx₁.val]'idx₁.isLt).2.2, (uTris[idx₁.val]'idx₁.isLt).1)] →
        (a, b) ∈ [((uTris[idx₂.val]'idx₂.isLt).1, (uTris[idx₂.val]'idx₂.isLt).2.1),
                  ((uTris[idx₂.val]'idx₂.isLt).2.1, (uTris[idx₂.val]'idx₂.isLt).2.2),
                  ((uTris[idx₂.val]'idx₂.isLt).2.2, (uTris[idx₂.val]'idx₂.isLt).1)] →
        idx₁ = idx₂ := by
      intro a b idx₁ idx₂ hab hmem₁ hmem₂
      by_contra hne
      obtain ⟨c₁, _, _, hdet₁, _, hInt₁⟩ := hDirEdgeCyc (uTris[idx₁.val]'idx₁.isLt) a b
        (hVerts _ (List.getElem_mem idx₁.isLt)).2.2.2 hmem₁
      obtain ⟨c₂, _, _, hdet₂, _, hInt₂⟩ := hDirEdgeCyc (uTris[idx₂.val]'idx₂.isLt) a b
        (hVerts _ (List.getElem_mem idx₂.isLt)).2.2.2 hmem₂
      let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
      have hnL_pos : 0 < det2D (b - a) nL := by
        have hsq : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
          by_contra hle
          have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
          have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
          exact hab (Prod.ext (by linarith) (by linarith))
        have heq : det2D (b - a) nL = (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
          dsimp only [det2D, nL]; simp; ring
        linarith
      obtain ⟨δ₁, hδ₁, hN₁⟩ := (hPosDet a b c₁ hdet₁).2.2.2.2 (1 / 2) nL ⟨by norm_num, by norm_num⟩ hnL_pos
      obtain ⟨δ₂, hδ₂, hN₂⟩ := (hPosDet a b c₂ hdet₂).2.2.2.2 (1 / 2) nL ⟨by norm_num, by norm_num⟩ hnL_pos
      let δ := min δ₁ δ₂ / 2
      have hδ_pos : 0 < δ := div_pos (lt_min hδ₁ hδ₂) two_pos
      have hδ_lt1 : δ < δ₁ := lt_of_lt_of_le (div_two_lt_of_pos (lt_min hδ₁ hδ₂)) (min_le_left _ _)
      have hδ_lt2 : δ < δ₂ := lt_of_lt_of_le (div_two_lt_of_pos (lt_min hδ₁ hδ₂)) (min_le_right _ _)
      exact Set.disjoint_left.mp (hDisjIdx idx₁ idx₂ hne)
        (hInt₁.symm ▸ hN₁ δ hδ_pos hδ_lt1) (hInt₂.symm ▸ hN₂ δ hδ_pos hδ_lt2)

    have hTwoVertsEdge : ∀ (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ × ℝ),
        a ≠ b →
        a ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) →
        b ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) →
        (a, b) ∈ [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)] ∨
        (b, a) ∈ [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)] := by
      intro u a b hab ha hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with h | h | h
      · exact absurd h.symm hab
      · rw [h]; exact Or.inl (by simp)
      · rw [h]; exact Or.inr (by simp)
      · rw [h]; exact Or.inr (by simp)
      · exact absurd h.symm hab
      · rw [h]; exact Or.inl (by simp)
      · rw [h]; exact Or.inl (by simp)
      · rw [h]; exact Or.inr (by simp)
      · exact absurd h.symm hab

    have hBdryFunc : ∀ (k : Fin M) (m : ℕ), m < M →
        let a := parabolaPt2D k.val
        let b := parabolaPt2D ((k.val + 1) % M)
        0 ≤ det2D (b - a) (parabolaPt2D m - a) ∧
        (det2D (b - a) (parabolaPt2D m - a) = 0 ↔ m = k.val ∨ m = (k.val + 1) % M) := by
      intro k m hm a b
      by_cases hk1 : k.val + 1 < M
      · have hmod : (k.val + 1) % M = k.val + 1 := Nat.mod_eq_of_lt hk1
        have hb : b = parabolaPt2D (k.val + 1) := by dsimp [b]; rw [hmod]
        rw [hb, hmod]
        by_cases hmk : m = k.val
        · subst hmk; exact ⟨by simp [a, det2D], by simp [a, det2D]⟩
        · by_cases hmk1 : m = k.val + 1
          · subst hmk1; exact ⟨by simp [det2D]; linarith, by simp [det2D]; ring⟩
          · have hout : m < k.val ∨ k.val + 1 < m := by omega
            have hpos : 0 < det2D (parabolaPt2D (k.val + 1) - a) (parabolaPt2D m - a) :=
              (hChordSign (Nat.lt_succ_self k.val) hk1 hm).2 hout
            exact ⟨hpos.le, ⟨fun h0 => absurd h0 (ne_of_gt hpos),
              fun hor => by rcases hor with h | h <;> omega⟩⟩
      · have hk_eq : k.val = M - 1 := by omega
        have hmod : (k.val + 1) % M = 0 := by
          have h : k.val + 1 = M := by omega
          rw [h, Nat.mod_self]
        have ha : a = parabolaPt2D (M - 1) := by dsimp [a]; rw [hk_eq]
        have hb : b = parabolaPt2D 0 := by dsimp [b]; rw [hmod]
        rw [ha, hb, hmod, hk_eq]
        by_cases hm0 : m = 0
        · subst hm0; exact ⟨by simp [det2D]; linarith, by simp [det2D]; ring⟩
        · by_cases hmL : m = M - 1
          · subst hmL; exact ⟨by simp [det2D], by simp [det2D]⟩
          · have hmid : 0 < m ∧ m < M - 1 := by omega
            have hccw := hCCW_pts hmid.1 hmid.2 (by omega : M - 1 < M)
            have hpos : 0 < det2D (parabolaPt2D 0 - parabolaPt2D (M - 1))
                (parabolaPt2D m - parabolaPt2D (M - 1)) := by
              simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hccw ⊢
              linarith
            exact ⟨hpos.le, ⟨fun h0 => absurd h0 (ne_of_gt hpos),
              fun hor => by rcases hor with h | h <;> omega⟩⟩

    have hC9 : ∀ k : Fin M,
        (∃! idx : Fin uTris.length,
          let u := uTris[idx.val]'idx.isLt
          (parabolaPt2D k.val, parabolaPt2D ((k.val + 1) % M)) ∈
            [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)]) ∧
        ∀ u ∈ uTris,
          (parabolaPt2D ((k.val + 1) % M), parabolaPt2D k.val) ∉
            [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)] := by
      clear hSortTri hCycOfSub
      intro k
      let a := parabolaPt2D k.val
      let b := parabolaPt2D ((k.val + 1) % M)
      have hkp1_lt : (k.val + 1) % M < M := Nat.mod_lt _ hM_pos
      have hab_ne : a ≠ b := by
        intro heq
        have hidx := hPtInj heq
        by_cases hk1 : k.val + 1 < M
        · rw [Nat.mod_eq_of_lt hk1] at hidx; omega
        · have h : k.val + 1 = M := by omega
          rw [h, Nat.mod_self] at hidx; omega
      have hBdryC : ∀ v ∈ C,
          0 ≤ det2D (b - a) (v - a) ∧ (det2D (b - a) (v - a) = 0 → v = a ∨ v = b) := by
        intro v hv
        obtain ⟨m, hm, rfl⟩ := (hCMemIff v).mp hv
        obtain ⟨hge, hiff⟩ := hBdryFunc k m hm
        refine ⟨hge, fun h0 => ?_⟩
        rcases hiff.mp h0 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hNoRev : ∀ u ∈ uTris,
          (b, a) ∉ [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)] := by
        intro u hu hrev
        obtain ⟨c, hc_mem, _, hdet_ba, _, _⟩ := hDirEdgeCyc u b a (hVerts u hu).2.2.2 hrev
        have hc_C : c ∈ C := by
          obtain ⟨h1, h2, h3, _⟩ := hVerts u hu
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
          rcases hc_mem with rfl | rfl | rfl <;> assumption
        have hge := (hBdryC c hc_C).1
        simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hdet_ba hge
        linarith
      refine ⟨?_, hNoRev⟩
      let m_k : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      have hm_conv : m_k ∈ convC :=
        (convex_convexHull ℝ {p : ℝ × ℝ | p ∈ C})
          (subset_convexHull ℝ _ (hPtMemC k.val k.isLt))
          (subset_convexHull ℝ _ (hPtMemC _ hkp1_lt))
          (by norm_num) (by norm_num) (by norm_num)
      have hm_union : m_k ∈ ⋃ u ∈ uTris, triHull2D u := by
        rw [hUnion]; exact hm_conv
      obtain ⟨u, hu, hm_u⟩ := Set.mem_iUnion₂.mp hm_union
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
      let u₀ := uTris[idx]'hidx
      obtain ⟨hc1, hc2, hc3, _⟩ := hVerts u₀ (List.getElem_mem hidx)
      rcases (hHullBary u₀.1 u₀.2.1 u₀.2.2 m_k).mp hm_u with ⟨α, β, γ, hα, hβ, hγ, hsum, hm_eq⟩
      let ℓ : ℝ × ℝ → ℝ := fun p => det2D (b - a) (p - a)
      have hℓ_mk : ℓ m_k = 0 := by
        dsimp only [ℓ, m_k, det2D]; simp; ring
      have hℓ_sum : α * ℓ u₀.1 + β * ℓ u₀.2.1 + γ * ℓ u₀.2.2 = 0 := by
        have hα' : α = 1 - β - γ := by linarith
        calc α * ℓ u₀.1 + β * ℓ u₀.2.1 + γ * ℓ u₀.2.2
            = ℓ (α • u₀.1 + β • u₀.2.1 + γ • u₀.2.2) := by
                rw [hα']; dsimp only [ℓ, det2D]; simp; ring
          _ = ℓ m_k := by rw [← hm_eq]
          _ = 0 := hℓ_mk
      obtain ⟨hge1, hz1⟩ := hBdryC u₀.1 hc1
      obtain ⟨hge2, hz2⟩ := hBdryC u₀.2.1 hc2
      obtain ⟨hge3, hz3⟩ := hBdryC u₀.2.2 hc3
      have ht1 : 0 ≤ α * ℓ u₀.1 := mul_nonneg hα hge1
      have ht2 : 0 ≤ β * ℓ u₀.2.1 := mul_nonneg hβ hge2
      have ht3 : 0 ≤ γ * ℓ u₀.2.2 := mul_nonneg hγ hge3
      have hPosInAB : (0 < α → u₀.1 = a ∨ u₀.1 = b) ∧
          (0 < β → u₀.2.1 = a ∨ u₀.2.1 = b) ∧
          (0 < γ → u₀.2.2 = a ∨ u₀.2.2 = b) := by
        refine ⟨fun h => hz1 (by dsimp [ℓ] at *; nlinarith),
                fun h => hz2 (by dsimp [ℓ] at *; nlinarith),
                fun h => hz3 (by dsimp [ℓ] at *; nlinarith)⟩
      have ha_in : a ∈ ({u₀.1, u₀.2.1, u₀.2.2} : Set (ℝ × ℝ)) := by
        by_contra hna
        have hInB : m_k ∈ convexHull ℝ ({b} : Set (ℝ × ℝ)) := by
          rw [hm_eq]
          refine hPosCombInHull {b} u₀.1 u₀.2.1 u₀.2.2 α β γ hα hβ hγ hsum ?_ ?_ ?_
          · intro h; rcases hPosInAB.1 h with heq | heq
            · exact absurd (by simp [heq]) hna
            · exact Set.mem_singleton_iff.mpr heq
          · intro h; rcases hPosInAB.2.1 h with heq | heq
            · exact absurd (by simp [heq]) hna
            · exact Set.mem_singleton_iff.mpr heq
          · intro h; rcases hPosInAB.2.2 h with heq | heq
            · exact absurd (by simp [heq]) hna
            · exact Set.mem_singleton_iff.mpr heq
        rw [convexHull_singleton, Set.mem_singleton_iff] at hInB
        dsimp only [m_k] at hInB
        exact hab_ne (Prod.ext
          (by have h := congrArg Prod.fst hInB; simp at h; linarith)
          (by have h := congrArg Prod.snd hInB; simp at h; linarith))
      have hb_in : b ∈ ({u₀.1, u₀.2.1, u₀.2.2} : Set (ℝ × ℝ)) := by
        by_contra hnb
        have hInA : m_k ∈ convexHull ℝ ({a} : Set (ℝ × ℝ)) := by
          rw [hm_eq]
          refine hPosCombInHull {a} u₀.1 u₀.2.1 u₀.2.2 α β γ hα hβ hγ hsum ?_ ?_ ?_
          · intro h; rcases hPosInAB.1 h with heq | heq
            · exact Set.mem_singleton_iff.mpr heq
            · exact absurd (by simp [heq]) hnb
          · intro h; rcases hPosInAB.2.1 h with heq | heq
            · exact Set.mem_singleton_iff.mpr heq
            · exact absurd (by simp [heq]) hnb
          · intro h; rcases hPosInAB.2.2 h with heq | heq
            · exact Set.mem_singleton_iff.mpr heq
            · exact absurd (by simp [heq]) hnb
        rw [convexHull_singleton, Set.mem_singleton_iff] at hInA
        dsimp only [m_k] at hInA
        exact hab_ne (Prod.ext
          (by have h := congrArg Prod.fst hInA; simp at h; linarith)
          (by have h := congrArg Prod.snd hInA; simp at h; linarith))
      have hFwd : (a, b) ∈ [(u₀.1, u₀.2.1), (u₀.2.1, u₀.2.2), (u₀.2.2, u₀.1)] :=
        (hTwoVertsEdge u₀ a b hab_ne ha_in hb_in).resolve_right
          (hNoRev u₀ (List.getElem_mem hidx))
      exact ⟨⟨idx, hidx⟩, hFwd, fun idx' hFwd' =>
        (hDirEdgeUniq a b ⟨idx, hidx⟩ idx' hab_ne hFwd hFwd').symm⟩

    have hC10 : ∀ idx : Fin uTris.length, ∀ a b : ℝ × ℝ,
        let u := uTris[idx.val]'idx.isLt
        (a, b) ∈ [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)] →
        (¬ ∃ k : Fin M, a = parabolaPt2D k.val ∧ b = parabolaPt2D ((k.val + 1) % M)) →
        ∃! idx' : Fin uTris.length,
          let u' := uTris[idx'.val]'idx'.isLt
          (b, a) ∈ [(u'.1, u'.2.1), (u'.2.1, u'.2.2), (u'.2.2, u'.1)] := by
      clear hSortTri hCycOfSub hBdryFunc hPosCombInHull
      intro idx a b u hab_edge hNotFwd
      have hu_mem : u ∈ uTris := List.getElem_mem idx.isLt
      obtain ⟨hc1_u, hc2_u, hc3_u, hdet_u⟩ := hVerts u hu_mem
      obtain ⟨c_u, _, hSet_u, hdet_ab_cu, hHull_u, _⟩ := hDirEdgeCyc u a b hdet_u hab_edge
      have hab_ne : a ≠ b := by
        intro heq; rw [heq] at hdet_ab_cu; simp [det2D] at hdet_ab_cu
      have ha_C : a ∈ C := by
        have ha_v : a ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) := by rw [hSet_u]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_v
        rcases ha_v with rfl | rfl | rfl <;> assumption
      have hb_C : b ∈ C := by
        have hb_v : b ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) := by rw [hSet_u]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb_v
        rcases hb_v with rfl | rfl | rfl <;> assumption
      obtain ⟨i, hi, ha_eq⟩ := (hCMemIff a).mp ha_C
      obtain ⟨j, hj, hb_eq⟩ := (hCMemIff b).mp hb_C
      have hij_ne : i ≠ j := fun heq => hab_ne (by rw [ha_eq, hb_eq, heq])
      have hExistsR : ∃ r < M, 0 < det2D (a - b) (parabolaPt2D r - b) := by
        rcases lt_or_gt_of_ne hij_ne with hij | hji
        · have hj_ne1 : j ≠ i + 1 := by
            intro hjeq
            apply hNotFwd
            refine ⟨⟨i, hi⟩, ha_eq, ?_⟩
            have hmod : (i + 1) % M = i + 1 := Nat.mod_eq_of_lt (hjeq ▸ hj)
            rw [hb_eq, hmod, hjeq]
          have hi1j : i + 1 < j := by omega
          refine ⟨i + 1, lt_trans hi1j hj, ?_⟩
          have hccw := hCCW_pts (Nat.lt_succ_self i) hi1j hj
          rw [ha_eq, hb_eq]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hccw ⊢
          linarith
        · by_cases hj0 : 0 < j
          · refine ⟨0, hM_pos, ?_⟩
            have hccw := hCCW_pts hj0 hji hi
            rw [ha_eq, hb_eq]
            simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hccw ⊢
            linarith
          · have hj_eq0 : j = 0 := by omega
            have hi_neL : i ≠ M - 1 := by
              intro hieq
              apply hNotFwd
              refine ⟨⟨M - 1, by omega⟩, by simpa only [hieq] using ha_eq, ?_⟩
              dsimp only
              have hmod : (M - 1 + 1) % M = 0 := by
                have h : M - 1 + 1 = M := by omega
                rw [h, Nat.mod_self]
              rw [hb_eq, hj_eq0, hmod]
            have hi_ltL : i < M - 1 := by omega
            refine ⟨M - 1, by omega, ?_⟩
            have hccw := hCCW_pts (hj_eq0 ▸ hji : 0 < i) hi_ltL (by omega : M - 1 < M)
            rw [ha_eq, hb_eq, hj_eq0]
            exact hccw
      obtain ⟨r, hr_lt, hdet_r⟩ := hExistsR
      let m_ab : ℝ × ℝ := (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • a
      let nL' : ℝ × ℝ := (-(a.2 - b.2), a.1 - b.1)
      have hsq_pos : 0 < (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by
        by_contra hle
        have h1 : a.1 - b.1 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
        have h2 : a.2 - b.2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
        exact hab_ne (Prod.ext (by linarith) (by linarith))
      have hnL'_pos : 0 < det2D (a - b) nL' := by
        have heq : det2D (a - b) nL' = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by
          dsimp only [det2D, nL']; simp; ring
        linarith
      obtain ⟨δ₀, hδ₀, hNudgeR⟩ :=
        (hPosDet b a (parabolaPt2D r) hdet_r).2.2.2.2 (1 / 2) nL' ⟨by norm_num, by norm_num⟩ hnL'_pos
      let S_bad : Set (ℝ × ℝ) :=
        ⋃ u' ∈ uTris, if m_ab ∈ triHull2D u' then (∅ : Set (ℝ × ℝ)) else triHull2D u'
      have hCl_bad : IsClosed S_bad := by
        have hClList : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
            IsClosed (⋃ u' ∈ L, if m_ab ∈ triHull2D u' then (∅ : Set (ℝ × ℝ)) else triHull2D u') := by
          intro L
          induction L with
          | nil => simp
          | cons w rest ih =>
            have hSplit : (⋃ u' ∈ w :: rest,
                if m_ab ∈ triHull2D u' then (∅ : Set (ℝ × ℝ)) else triHull2D u') =
                (if m_ab ∈ triHull2D w then (∅ : Set (ℝ × ℝ)) else triHull2D w) ∪
                (⋃ u' ∈ rest, if m_ab ∈ triHull2D u' then (∅ : Set (ℝ × ℝ)) else triHull2D u') := by
              simp
            rw [hSplit]
            have hCl_w : IsClosed (if m_ab ∈ triHull2D w then (∅ : Set (ℝ × ℝ)) else triHull2D w) := by
              split_ifs
              · exact isClosed_empty
              · have hFin : ({w.1, w.2.1, w.2.2} : Set (ℝ × ℝ)).Finite := by simp
                exact (hFin.isCompact_convexHull (𝕜 := ℝ)).isClosed
            exact hCl_w.union ih
        exact hClList uTris
      have hm_not_bad : m_ab ∉ S_bad := by
        dsimp only [S_bad]
        simp only [Set.mem_iUnion, exists_prop]
        rintro ⟨u', _, hm_if⟩
        split_ifs at hm_if with h
        · exact hm_if
        · exact h hm_if
      have hCont_ray : Continuous (fun δ : ℝ => m_ab + δ • nL') :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hOpen_good : IsOpen S_badᶜ := isOpen_compl_iff.mpr hCl_bad
      have h0_good : (fun δ : ℝ => m_ab + δ • nL') 0 ∈ S_badᶜ := by
        simpa using hm_not_bad
      obtain ⟨δ₁, hδ₁, hBall_good⟩ :=
        Metric.mem_nhds_iff.mp (hCont_ray.continuousAt.preimage_mem_nhds (hOpen_good.mem_nhds h0_good))
      let δ : ℝ := min δ₀ δ₁ / 2
      have hδ_pos : 0 < δ := div_pos (lt_min hδ₀ hδ₁) two_pos
      have hδ_lt0 : δ < δ₀ := lt_of_lt_of_le (div_two_lt_of_pos (lt_min hδ₀ hδ₁)) (min_le_left _ _)
      have hδ_lt1 : δ < δ₁ := lt_of_lt_of_le (div_two_lt_of_pos (lt_min hδ₀ hδ₁)) (min_le_right _ _)
      let p_δ : ℝ × ℝ := m_ab + δ • nL'
      have hp_intR : p_δ ∈ triInt2D (b, a, parabolaPt2D r) := by
        have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        simpa only [p_δ, m_ab, h12] using hNudgeR δ hδ_pos hδ_lt0
      have hp_conv : p_δ ∈ convC := by
        have hSubR : triHull2D (b, a, parabolaPt2D r) ⊆ convC := by
          dsimp only [triHull2D, convC]
          refine convexHull_mono ?_
          rintro z (rfl | rfl | rfl)
          · exact hb_C
          · exact ha_C
          · exact hPtMemC r hr_lt
        exact hSubR hp_intR.1
      have hp_not_bad : p_δ ∉ S_bad := by
        have hmem_ball : δ ∈ Metric.ball (0 : ℝ) δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
          exact hδ_lt1
        exact hBall_good hmem_ball
      have hp_union : p_δ ∈ ⋃ u' ∈ uTris, triHull2D u' := by
        rw [hUnion]; exact hp_conv
      obtain ⟨u', hu', hp_u'⟩ := Set.mem_iUnion₂.mp hp_union
      obtain ⟨idx', hidx', rfl⟩ := List.mem_iff_getElem.mp hu'
      let u₁ := uTris[idx']'hidx'
      have hm_u1 : m_ab ∈ triHull2D u₁ := by
        by_contra hnm
        apply hp_not_bad
        dsimp only [S_bad]
        refine Set.mem_iUnion₂.mpr ⟨u₁, List.getElem_mem hidx', ?_⟩
        simp only [hnm, ↓reduceIte]
        exact hp_u'
      have hm_u : m_ab ∈ triHull2D u := by
        rw [hHull_u]
        exact (hHullBary a b c_u m_ab).mpr ⟨1 / 2, 1 / 2, 0,
          by norm_num, by norm_num, by norm_num, by norm_num,
          by dsimp [m_ab]; rw [zero_smul, add_zero, add_comm]⟩
      have hm_inter : m_ab ∈ convexHull ℝ
          (({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) ∩ {u₁.1, u₁.2.1, u₁.2.2}) := by
        rw [← hC8 u hu_mem u₁ (List.getElem_mem hidx')]
        exact ⟨hm_u, hm_u1⟩
      obtain ⟨_, hUniq_u, _, _, _⟩ := hPosDet a b c_u hdet_ab_cu
      have hm_bary_u := hUniq_u (1 / 2) (1 / 2) 0 m_ab (by norm_num)
        (by dsimp [m_ab]; rw [zero_smul, add_zero, add_comm])
      let K := ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) ∩ {u₁.1, u₁.2.1, u₁.2.2}
      have hK_sub : K ⊆ {a, b, c_u} := by
        rw [← hSet_u]; exact Set.inter_subset_left
      have ha_u1 : a ∈ ({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) := by
        by_contra hna1
        have hSubBC : K ⊆ {b, c_u} := by
          intro z hz
          rcases hK_sub hz with rfl | hbc
          · exact absurd hz.2 hna1
          · exact hbc
        have hm_seg : m_ab ∈ segment ℝ b c_u := by
          rw [← convexHull_pair]
          exact convexHull_mono hSubBC hm_inter
        rw [segment_eq_image] at hm_seg
        rcases hm_seg with ⟨t, _, hmt⟩
        have h0 := (hUniq_u 0 (1 - t) t m_ab (by ring) (by simpa using hmt)).1
        linarith [hm_bary_u.1]
      have hb_u1 : b ∈ ({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) := by
        by_contra hnb1
        have hSubAC : K ⊆ {a, c_u} := by
          intro z hz
          have hza := hK_sub hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hza ⊢
          rcases hza with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz.2 hnb1
          · exact Or.inr rfl
        have hm_seg : m_ab ∈ segment ℝ a c_u := by
          rw [← convexHull_pair]
          exact convexHull_mono hSubAC hm_inter
        rw [segment_eq_image] at hm_seg
        rcases hm_seg with ⟨t, _, hmt⟩
        have h0 := (hUniq_u (1 - t) 0 t m_ab (by ring)
          (by rw [zero_smul, add_zero]; exact hmt)).2.1
        linarith [hm_bary_u.2.1]
      have hNotAB_u1 : (a, b) ∉ [(u₁.1, u₁.2.1), (u₁.2.1, u₁.2.2), (u₁.2.2, u₁.1)] := by
        intro hab_u1
        obtain ⟨c', _, _, hdet_c', hHull_u1, _⟩ :=
          hDirEdgeCyc u₁ a b (hVerts u₁ (List.getElem_mem hidx')).2.2.2 hab_u1
        have hp_abc' : p_δ ∈ triHull2D (a, b, c') := hHull_u1 ▸ hp_u'
        have hγ_nonneg : 0 ≤ det2D (b - a) (p_δ - a) / det2D (b - a) (c' - a) :=
          ((hPosDet a b c' hdet_c').2.2.1 p_δ).mp hp_abc' |>.2.2
        have hdet_neg : det2D (b - a) (p_δ - a) < 0 := by
          have heq : det2D (b - a) (p_δ - a) = -δ * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by
            dsimp only [p_δ, m_ab, nL', det2D]; simp; ring
          rw [heq]
          nlinarith
        have hdiv_neg : det2D (b - a) (p_δ - a) / det2D (b - a) (c' - a) < 0 :=
          div_neg_of_neg_of_pos hdet_neg hdet_c'
        linarith
      have hBA_u1 : (b, a) ∈ [(u₁.1, u₁.2.1), (u₁.2.1, u₁.2.2), (u₁.2.2, u₁.1)] :=
        (hTwoVertsEdge u₁ a b hab_ne ha_u1 hb_u1).resolve_left hNotAB_u1
      exact ⟨⟨idx', hidx'⟩, hBA_u1, fun idx₂ hBA_2 =>
        (hDirEdgeUniq b a ⟨idx', hidx'⟩ idx₂ hab_ne.symm hBA_u1 hBA_2).symm⟩

    exact ⟨hM3, hC2, hC3, hC4, hUnion, hVerts, hPW, hC8, hC9, hC10⟩

  
  clear hHullBary hPosDet hCycOfSub
  obtain ⟨hNodupP, hSimpRev, hEdgeRev, hwRayRev, hDiskRev, hDiskEq,
      x_pos, x_neg, hx_pos, hx_neg, hw_jump⟩ := hPart2
  obtain ⟨σ, tris, hPT, hParaImp⟩ := hMeisters P hSimp
  have hPos : (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P → wRay P x = 0 ∨ wRay P x = 1) → σ = 1 := by
    intro hw01
    rcases hPT.1 with h1 | hm1
    · exact h1
    · exfalso
      have hw_p1 := (hPT.2.2.2.2.1 x_pos hx_pos).2
      have hw_n1 := (hPT.2.2.2.2.1 x_neg hx_neg).2
      have hw_p2 := hw01 x_pos hx_pos
      have hw_n2 := hw01 x_neg hx_neg
      rw [hm1] at hw_p1 hw_n1
      omega

  rcases hPT.1 with rfl | rfl
  · 
    obtain ⟨uTris, Φ, hPH⟩ := hParaImp rfl
    obtain ⟨hUnion, hVerts, hPW, hBij, hCont, hAff, hBdry⟩ :=
      hPart3 P tris uTris Φ hPT.2.2.1 (hDiskEq P 1 tris hPT) hPH
    have hChord : IsParabolaChordTri P.length uTris :=
      hPart5 P.length uTris hSimp.1 hCCW hUnion hVerts hPW
    exact ⟨1, uTris, Φ, ⟨Or.inl rfl, hNodupP, hChord, hBij, hCont, hAff, hBdry⟩, hPos⟩
  · 
    have hw_p := (hPT.2.2.2.2.1 x_pos hx_pos).2
    have hw_n := (hPT.2.2.2.2.1 x_neg hx_neg).2
    have hx_neg_val : wRay P x_neg = -1 := by omega
    obtain ⟨ε_Q, tris', hPT', hParaImp'⟩ := hMeisters P.reverse hSimpRev
    have hx_neg_rev : x_neg ∉ polyEdgeSet2D P.reverse := by rwa [hEdgeRev]
    have hw_rev_val : wRay P.reverse x_neg = 1 := by
      rw [hwRayRev x_neg, hx_neg_val]
      norm_num
    have hε_Q : ε_Q = 1 := by
      have hcases := (hPT'.2.2.2.2.1 x_neg hx_neg_rev).2
      omega
    obtain ⟨uTris', Φ', hPH'⟩ := hParaImp' hε_Q
    obtain ⟨hUnion'_r, hVerts'_r, hPW', hBij'_r, hCont'_r, hAff', hBdry'_r⟩ :=
      hPart3 P.reverse tris' uTris' Φ' hPT'.2.2.1 (hDiskEq P.reverse ε_Q tris' hPT') hPH'
    have hLenRev : P.reverse.length = P.length := List.length_reverse
    have hUnion' : (⋃ u' ∈ uTris', triHull2D u') =
        convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly P.length} := by
      simpa only [hLenRev] using hUnion'_r
    have hVerts' : ∀ u' ∈ uTris',
        u'.1 ∈ parabolaPoly P.length ∧ u'.2.1 ∈ parabolaPoly P.length ∧
        u'.2.2 ∈ parabolaPoly P.length ∧ 0 < det2D (u'.2.1 - u'.1) (u'.2.2 - u'.1) := by
      simpa only [hLenRev] using hVerts'_r
    have hBij' : Set.BijOn Φ'
        (convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly P.length}) (jordanDisk2D P.reverse) := by
      simpa only [hLenRev] using hBij'_r
    have hCont' : ContinuousOn Φ'
        (convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly P.length}) := by
      simpa only [hLenRev] using hCont'_r
    have hBdry' : ∀ k : Fin P.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ' ((1 - α) • parabolaPt2D k.val + α • parabolaPt2D ((k.val + 1) % P.length)) =
          (1 - α) • (P.reverse[k.val]'(by rw [List.length_reverse]; exact k.isLt)) +
            α • (P.reverse[(k.val + 1) % P.length]'(by
              rw [List.length_reverse]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
      intro k α hα
      have h := hBdry'_r ⟨k.val, by rw [hLenRev]; exact k.isLt⟩ α hα
      simpa only [hLenRev] using h
    obtain ⟨uTris, Φ, hUnion, hVerts, hPW, hBij, hCont, hAff, hBdry⟩ :=
      hPart4 uTris' Φ' hDiskRev hUnion' hVerts' hPW' hBij' hCont' hAff' hBdry'
    have hChord : IsParabolaChordTri P.length uTris :=
      hPart5 P.length uTris hSimp.1 hCCW hUnion hVerts hPW
    exact ⟨-1, uTris, Φ, ⟨Or.inr rfl, hNodupP, hChord, hBij, hCont, hAff, hBdry⟩, hPos⟩


theorem two_tri_cramer_clip_and_ray_hull (u₁ u₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
    (hDet₁ : 0 < det2D (u₁.2.1 - u₁.1) (u₁.2.2 - u₁.1))
    (hDet₂ : 0 < det2D (u₂.2.1 - u₂.1) (u₂.2.2 - u₂.1))
    (hIntNe : (triInt2D u₁ ∩ triInt2D u₂).Nonempty) :
    let P : Set (ℝ × ℝ) := triHull2D u₁ ∩ triHull2D u₂
    let edges₁ := pccTriEdges u₁
    let edges₂ := pccTriEdges u₂
    let V_cand := pccCandVerts u₁ u₂
    let c_P := pccCentroid V_cand
    3 ≤ V_cand.length ∧
    V_cand.Nodup ∧
    c_P ∈ triInt2D u₁ ∩ triInt2D u₂ ∧
    (∀ e ∈ edges₁ ++ edges₂, e.1 ≠ e.2) ∧
    (∀ p : ℝ × ℝ, p ∈ P ↔ ∀ e ∈ edges₁ ++ edges₂, 0 ≤ det2D (e.2 - e.1) (p - e.1)) ∧
    (∀ p : ℝ × ℝ, p ∈ triInt2D u₁ ∩ triInt2D u₂ ↔
      ∀ e ∈ edges₁ ++ edges₂, 0 < det2D (e.2 - e.1) (p - e.1)) ∧
    (∀ e ∈ edges₁ ++ edges₂, ∀ p ∈ P,
      det2D (e.2 - e.1) (p - e.1) = 0 ↔ p ∈ segment ℝ e.1 e.2) ∧
    (∀ m ∈ P, ∀ n : ℝ × ℝ,
      (∀ δ : ℝ, 0 < δ → m + δ • n ∉ P) →
      ∃ e ∈ edges₁ ++ edges₂, det2D (e.2 - e.1) (m - e.1) = 0) ∧
    (∀ w : ℝ × ℝ, w ∈ V_cand ↔
      w ∈ P ∧
      (w ∈ ({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) ∨
       w ∈ ({u₂.1, u₂.2.1, u₂.2.2} : Set (ℝ × ℝ)) ∨
       ∃ e₁ ∈ edges₁, ∃ e₂ ∈ edges₂,
         det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 ∧
         w ∈ openSegment ℝ e₁.1 e₁.2 ∩ openSegment ℝ e₂.1 e₂.2)) ∧
    (∀ e ∈ edges₁ ++ edges₂, (P ∩ segment ℝ e.1 e.2).Nonempty →
      ∃ u_e ∈ V_cand, ∃ v_e ∈ V_cand,
        P ∩ segment ℝ e.1 e.2 = segment ℝ u_e v_e ∧
        (u_e ≠ v_e → ∃ κ : ℝ, 0 < κ ∧ v_e - u_e = κ • (e.2 - e.1))) ∧
    P = convexHull ℝ {w : ℝ × ℝ | w ∈ V_cand} :=
by
  intro P edges₁ edges₂ V_cand c_P
  
  
  
  have hDetComb : ∀ (d x₀ x y : ℝ × ℝ) (c₁ c₂ : ℝ), c₁ + c₂ = 1 →
      det2D d ((c₁ • x + c₂ • y) - x₀) = c₁ * det2D d (x - x₀) + c₂ * det2D d (y - x₀) := by
    intro d x₀ x y c₁ c₂ hc₁₂
    have hc₁ : c₁ = 1 - c₂ := by linarith
    rw [hc₁]
    dsimp only [det2D]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hDetRay : ∀ (d x₀ m n : ℝ × ℝ) (t : ℝ),
      det2D d ((m + t • n) - x₀) = det2D d (m - x₀) + t * det2D d n := by
    intro d x₀ m n t
    dsimp only [det2D]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hHalfConv : ∀ (a b : ℝ × ℝ),
      Convex ℝ {p : ℝ × ℝ | 0 ≤ det2D (b - a) (p - a)} := by
    intro a b x hx y hy c₁ c₂ hc₁ hc₂ hc₁₂
    change 0 ≤ det2D (b - a) ((c₁ • x + c₂ • y) - a)
    rw [hDetComb (b - a) a x y c₁ c₂ hc₁₂]
    exact add_nonneg (mul_nonneg hc₁ hx) (mul_nonneg hc₂ hy)

  have hHalfLeConv : ∀ (a b : ℝ × ℝ),
      Convex ℝ {p : ℝ × ℝ | det2D (b - a) (p - a) ≤ 0} := by
    intro a b x hx y hy c₁ c₂ hc₁ hc₂ hc₁₂
    change det2D (b - a) ((c₁ • x + c₂ • y) - a) ≤ 0
    rw [hDetComb (b - a) a x y c₁ c₂ hc₁₂]
    have h1 : c₁ * det2D (b - a) (x - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₁ hx
    have h2 : c₂ * det2D (b - a) (y - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₂ hy
    linarith

  have hSegDetZero : ∀ (a b p : ℝ × ℝ),
      p ∈ segment ℝ a b → det2D (b - a) (p - a) = 0 := by
    rintro a b _ ⟨c₁, c₂, _, _, hc₁₂, rfl⟩
    have hc₁ : c₁ = 1 - c₂ := by linarith
    rw [hc₁]
    dsimp only [det2D]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  
  
  
  have hSingle : ∀ (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
      (∀ e ∈ pccTriEdges u, e.1 ≠ e.2) ∧
      (∀ p : ℝ × ℝ, p ∈ triHull2D u ↔ ∀ e ∈ pccTriEdges u, 0 ≤ det2D (e.2 - e.1) (p - e.1)) ∧
      (∀ p : ℝ × ℝ, p ∈ triInt2D u ↔ ∀ e ∈ pccTriEdges u, 0 < det2D (e.2 - e.1) (p - e.1)) ∧
      (∀ e ∈ pccTriEdges u, ∀ p ∈ triHull2D u,
        det2D (e.2 - e.1) (p - e.1) = 0 ↔ p ∈ segment ℝ e.1 e.2) ∧
      (∀ d : ℝ × ℝ, d ≠ (0, 0) → ∃ e ∈ pccTriEdges u, det2D (e.2 - e.1) d < 0) := by
    intro u hDet
    let A := u.1
    let B := u.2.1
    let D := u.2.2
    let Δ := det2D (B - A) (D - A)
    have hΔ_pos : 0 < Δ := hDet
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos

    have hEdgeNe_u : ∀ e ∈ pccTriEdges u, e.1 ≠ e.2 := by
      intro e he hEq
      simp only [pccTriEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · dsimp only at hEq
        have h0 : Δ = 0 := by
          dsimp only [Δ, A, B, D, det2D]
          rw [hEq]
          simp only [Prod.fst_sub, Prod.snd_sub]
          ring
        linarith
      · dsimp only at hEq
        have h0 : Δ = 0 := by
          dsimp only [Δ, A, B, D, det2D]
          rw [hEq]
          simp only [Prod.fst_sub, Prod.snd_sub]
          ring
        linarith
      · dsimp only at hEq
        have h0 : Δ = 0 := by
          dsimp only [Δ, A, B, D, det2D]
          rw [hEq]
          simp only [Prod.fst_sub, Prod.snd_sub]
          ring
        linarith

    have hBaryId : ∀ p : ℝ × ℝ,
        let α := det2D (D - B) (p - B) / Δ
        let β := det2D (A - D) (p - D) / Δ
        let γ := det2D (B - A) (p - A) / Δ
        α + β + γ = 1 ∧ α • A + β • B + γ • D = p := by
      intro p α β γ
      have hSum : det2D (D - B) (p - B) + det2D (A - D) (p - D) + det2D (B - A) (p - A) = Δ := by
        dsimp only [Δ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      have hR1 : det2D (D - B) (p - B) * A.1 + det2D (A - D) (p - D) * B.1 +
          det2D (B - A) (p - A) * D.1 = Δ * p.1 := by
        dsimp only [Δ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      have hR2 : det2D (D - B) (p - B) * A.2 + det2D (A - D) (p - D) * B.2 +
          det2D (B - A) (p - A) * D.2 = Δ * p.2 := by
        dsimp only [Δ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      refine ⟨?_, ?_⟩
      · dsimp only [α, β, γ]
        rw [← add_div, ← add_div, hSum, div_self hΔ_ne]
      · ext
        · dsimp only [α, β, γ]
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
          rw [hR1, mul_div_cancel_left₀ p.1 hΔ_ne]
        · dsimp only [α, β, γ]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
          rw [hR2, mul_div_cancel_left₀ p.2 hΔ_ne]

    have hHull_u : ∀ p : ℝ × ℝ,
        p ∈ triHull2D u ↔ ∀ e ∈ pccTriEdges u, 0 ≤ det2D (e.2 - e.1) (p - e.1) := by
      intro p
      constructor
      · intro hp e he
        simp only [pccTriEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · refine convexHull_min ?_ (hHalfConv A B) hp
          rintro x (rfl | rfl | rfl)
          · change 0 ≤ det2D (B - A) (A - A)
            have : det2D (B - A) (A - A) = 0 := by dsimp [det2D]; ring
            linarith
          · change 0 ≤ det2D (B - A) (B - A)
            have : det2D (B - A) (B - A) = 0 := by dsimp [det2D]; ring
            linarith
          · change 0 ≤ Δ
            exact le_of_lt hΔ_pos
        · refine convexHull_min ?_ (hHalfConv B D) hp
          rintro x (rfl | rfl | rfl)
          · change 0 ≤ det2D (D - B) (A - B)
            have : det2D (D - B) (A - B) = Δ := by dsimp [Δ, det2D]; ring
            linarith
          · change 0 ≤ det2D (D - B) (B - B)
            have : det2D (D - B) (B - B) = 0 := by dsimp [det2D]; ring
            linarith
          · change 0 ≤ det2D (D - B) (D - B)
            have : det2D (D - B) (D - B) = 0 := by dsimp [det2D]; ring
            linarith
        · refine convexHull_min ?_ (hHalfConv D A) hp
          rintro x (rfl | rfl | rfl)
          · change 0 ≤ det2D (A - D) (A - D)
            have : det2D (A - D) (A - D) = 0 := by dsimp [det2D]; ring
            linarith
          · change 0 ≤ det2D (A - D) (B - D)
            have : det2D (A - D) (B - D) = Δ := by dsimp [Δ, det2D]; ring
            linarith
          · change 0 ≤ det2D (A - D) (D - D)
            have : det2D (A - D) (D - D) = 0 := by dsimp [det2D]; ring
            linarith
      · intro hAll
        have h1 : 0 ≤ det2D (B - A) (p - A) :=
          hAll (A, B) (by simp [pccTriEdges, A, B])
        have h2 : 0 ≤ det2D (D - B) (p - B) :=
          hAll (B, D) (by simp [pccTriEdges, B, D])
        have h3 : 0 ≤ det2D (A - D) (p - D) :=
          hAll (D, A) (by simp [pccTriEdges, D, A])
        let α := det2D (D - B) (p - B) / Δ
        let β := det2D (A - D) (p - D) / Δ
        let γ := det2D (B - A) (p - A) / Δ
        have hα : 0 ≤ α := div_nonneg h2 (le_of_lt hΔ_pos)
        have hβ : 0 ≤ β := div_nonneg h3 (le_of_lt hΔ_pos)
        have hγ : 0 ≤ γ := div_nonneg h1 (le_of_lt hΔ_pos)
        have hBary : α + β + γ = 1 ∧ α • A + β • B + γ • D = p := hBaryId p
        obtain ⟨hSum, hComb⟩ := hBary
        have hA_mem : A ∈ triHull2D u := subset_convexHull ℝ _ (by simp [A])
        have hB_mem : B ∈ triHull2D u := subset_convexHull ℝ _ (by simp [B])
        have hD_mem : D ∈ triHull2D u := subset_convexHull ℝ _ (by simp [D])
        have hConv : Convex ℝ (triHull2D u) := convex_convexHull ℝ _
        rw [← hComb]
        by_cases hβγ : β + γ = 0
        · have hβ0 : β = 0 := by linarith
          have hγ0 : γ = 0 := by linarith
          have hα1 : α = 1 := by linarith
          rw [hα1, hβ0, hγ0]
          simpa using hA_mem
        · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hβγ)
          let qBD : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • D
          have hq_mem : qBD ∈ triHull2D u :=
            hConv hB_mem hD_mem (div_nonneg hβ (le_of_lt hβγ_pos))
              (div_nonneg hγ (le_of_lt hβγ_pos)) (by field_simp [ne_of_gt hβγ_pos])
          have hEq : α • A + β • B + γ • D = α • A + (β + γ) • qBD := by
            dsimp only [qBD]
            rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ (ne_of_gt hβγ_pos), mul_div_cancel₀ _ (ne_of_gt hβγ_pos), add_assoc]
          rw [hEq]
          exact hConv hA_mem hq_mem hα (le_of_lt hβγ_pos) (by linarith)

    have hZero_u : ∀ e ∈ pccTriEdges u, ∀ p ∈ triHull2D u,
        det2D (e.2 - e.1) (p - e.1) = 0 ↔ p ∈ segment ℝ e.1 e.2 := by
      intro e he p hp
      constructor
      · intro h0
        have hAll := (hHull_u p).mp hp
        have h1 : 0 ≤ det2D (B - A) (p - A) :=
          hAll (A, B) (by simp [pccTriEdges, A, B])
        have h2 : 0 ≤ det2D (D - B) (p - B) :=
          hAll (B, D) (by simp [pccTriEdges, B, D])
        have h3 : 0 ≤ det2D (A - D) (p - D) :=
          hAll (D, A) (by simp [pccTriEdges, D, A])
        let α := det2D (D - B) (p - B) / Δ
        let β := det2D (A - D) (p - D) / Δ
        let γ := det2D (B - A) (p - A) / Δ
        have hα : 0 ≤ α := div_nonneg h2 (le_of_lt hΔ_pos)
        have hβ : 0 ≤ β := div_nonneg h3 (le_of_lt hΔ_pos)
        have hγ : 0 ≤ γ := div_nonneg h1 (le_of_lt hΔ_pos)
        have hBary : α + β + γ = 1 ∧ α • A + β • B + γ • D = p := hBaryId p
        obtain ⟨hSum, hComb⟩ := hBary
        simp only [pccTriEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · have hγ0 : γ = 0 := by dsimp only [γ, A, B]; rw [h0, zero_div]
          change p ∈ segment ℝ A B
          refine ⟨α, β, hα, hβ, by linarith, ?_⟩
          rw [← hComb, hγ0]
          simp
        · have hα0 : α = 0 := by dsimp only [α, B, D]; rw [h0, zero_div]
          change p ∈ segment ℝ B D
          refine ⟨β, γ, hβ, hγ, by linarith, ?_⟩
          rw [← hComb, hα0]
          simp
        · have hβ0 : β = 0 := by dsimp only [β, D, A]; rw [h0, zero_div]
          change p ∈ segment ℝ D A
          refine ⟨γ, α, hγ, hα, by linarith, ?_⟩
          rw [← hComb, hβ0]
          simp [add_comm]
      · exact hSegDetZero e.1 e.2 p

    have hInt_u : ∀ p : ℝ × ℝ,
        p ∈ triInt2D u ↔ ∀ e ∈ pccTriEdges u, 0 < det2D (e.2 - e.1) (p - e.1) := by
      intro p
      dsimp only [triInt2D, triEdges2D]
      constructor
      · rintro ⟨hp, hNotEdge⟩ e he
        have hge : 0 ≤ det2D (e.2 - e.1) (p - e.1) := (hHull_u p).mp hp e he
        refine lt_of_le_of_ne hge (fun h0 => ?_)
        have hseg : p ∈ segment ℝ e.1 e.2 := (hZero_u e he p hp).mp h0.symm
        simp only [pccTriEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact hNotEdge (Or.inl (Or.inl hseg))
        · exact hNotEdge (Or.inl (Or.inr hseg))
        · exact hNotEdge (Or.inr hseg)
      · intro hPos
        have hp : p ∈ triHull2D u :=
          (hHull_u p).mpr (fun e he => le_of_lt (hPos e he))
        refine ⟨hp, ?_⟩
        rintro ((hAB | hBD) | hDA)
        · have h0 := (hZero_u (u.1, u.2.1) (by simp [pccTriEdges]) p hp).mpr hAB
          linarith [hPos (u.1, u.2.1) (by simp [pccTriEdges])]
        · have h0 := (hZero_u (u.2.1, u.2.2) (by simp [pccTriEdges]) p hp).mpr hBD
          linarith [hPos (u.2.1, u.2.2) (by simp [pccTriEdges])]
        · have h0 := (hZero_u (u.2.2, u.1) (by simp [pccTriEdges]) p hp).mpr hDA
          linarith [hPos (u.2.2, u.1) (by simp [pccTriEdges])]

    have hEsc_u : ∀ d : ℝ × ℝ, d ≠ (0, 0) → ∃ e ∈ pccTriEdges u, det2D (e.2 - e.1) d < 0 := by
      intro d hd
      by_contra hNot
      push Not at hNot
      have hα1 : 0 ≤ det2D (B - A) d := hNot (A, B) (by simp [pccTriEdges, A, B])
      have hα2 : 0 ≤ det2D (D - B) d := hNot (B, D) (by simp [pccTriEdges, B, D])
      have hα3 : 0 ≤ det2D (A - D) d := hNot (D, A) (by simp [pccTriEdges, D, A])
      have hSum0 : det2D (B - A) d + det2D (D - B) d + det2D (A - D) d = 0 := by
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      have h1_zero : det2D (B - A) d = 0 := by linarith
      have h3_zero : det2D (A - D) d = 0 := by linarith
      have hd1 : Δ * d.1 = (B - A).1 * det2D (A - D) d + (D - A).1 * det2D (B - A) d := by
        dsimp only [Δ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      have hd2 : Δ * d.2 = (B - A).2 * det2D (A - D) d + (D - A).2 * det2D (B - A) d := by
        dsimp only [Δ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      rw [h1_zero, h3_zero, mul_zero, mul_zero, add_zero] at hd1 hd2
      have hd1_0 : d.1 = 0 := (mul_eq_zero.mp hd1).resolve_left hΔ_ne
      have hd2_0 : d.2 = 0 := (mul_eq_zero.mp hd2).resolve_left hΔ_ne
      exact hd (Prod.ext hd1_0 hd2_0)

    exact ⟨hEdgeNe_u, hHull_u, hInt_u, hZero_u, hEsc_u⟩

  obtain ⟨hNe₁, hHull₁, hInt₁, hZero₁, hEsc₁⟩ := hSingle u₁ hDet₁
  obtain ⟨hNe₂, hHull₂, hInt₂, hZero₂, _⟩ := hSingle u₂ hDet₂

  
  
  
  have hConj4 : ∀ e ∈ edges₁ ++ edges₂, e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hNe₁ e h1
    · exact hNe₂ e h2

  have hConj5 : ∀ p : ℝ × ℝ,
      p ∈ P ↔ ∀ e ∈ edges₁ ++ edges₂, 0 ≤ det2D (e.2 - e.1) (p - e.1) := by
    intro p
    dsimp only [P]
    rw [Set.mem_inter_iff, hHull₁ p, hHull₂ p]
    constructor
    · rintro ⟨hp1, hp2⟩ e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hp1 e h1
      · exact hp2 e h2
    · intro hAll
      exact ⟨fun e h1 => hAll e (List.mem_append_left _ h1),
        fun e h2 => hAll e (List.mem_append_right _ h2)⟩

  have hConj6 : ∀ p : ℝ × ℝ,
      p ∈ triInt2D u₁ ∩ triInt2D u₂ ↔
        ∀ e ∈ edges₁ ++ edges₂, 0 < det2D (e.2 - e.1) (p - e.1) := by
    intro p
    rw [Set.mem_inter_iff, hInt₁ p, hInt₂ p]
    constructor
    · rintro ⟨hp1, hp2⟩ e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hp1 e h1
      · exact hp2 e h2
    · intro hAll
      exact ⟨fun e h1 => hAll e (List.mem_append_left _ h1),
        fun e h2 => hAll e (List.mem_append_right _ h2)⟩

  have hConj7 : ∀ e ∈ edges₁ ++ edges₂, ∀ p ∈ P,
      det2D (e.2 - e.1) (p - e.1) = 0 ↔ p ∈ segment ℝ e.1 e.2 := by
    intro e he p hp
    rcases List.mem_append.mp he with h1 | h2
    · exact hZero₁ e h1 p hp.1
    · exact hZero₂ e h2 p hp.2

  
  
  
  have hConj2 : V_cand.Nodup := by
    dsimp only [V_cand, pccCandVerts]
    exact @List.nodup_dedup (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)) _

  have hConj9 : ∀ w : ℝ × ℝ, w ∈ V_cand ↔
      w ∈ P ∧
      (w ∈ ({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) ∨
       w ∈ ({u₂.1, u₂.2.1, u₂.2.2} : Set (ℝ × ℝ)) ∨
       ∃ e₁ ∈ edges₁, ∃ e₂ ∈ edges₂,
         det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 ∧
         w ∈ openSegment ℝ e₁.1 e₁.2 ∩ openSegment ℝ e₂.1 e₂.2) := by
    intro w
    dsimp only [V_cand, pccCandVerts]
    rw [@List.mem_dedup (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)), List.mem_append, List.mem_filter,
      List.mem_flatMap]
    constructor
    · rintro (⟨hw_list, hw_dec⟩ | ⟨e₁, he₁, hw_fmap⟩)
      · have hw_P : w ∈ P := @of_decide_eq_true (w ∈ P) (Classical.propDecidable _) hw_dec
        refine ⟨hw_P, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_list
        rcases hw_list with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inl (by simp))
      · rw [List.mem_filterMap] at hw_fmap
        rcases hw_fmap with ⟨e₂, he₂, hOpt⟩
        split_ifs at hOpt with hdec
        have hw_eq : pccCramerCross e₁ e₂ = w := Option.some.inj hOpt
        have hProp := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        rw [hw_eq] at hProp
        exact ⟨hProp.2.1, Or.inr (Or.inr ⟨e₁, he₁, e₂, he₂, hProp.1, hProp.2.2.1, hProp.2.2.2⟩)⟩
    · rintro ⟨hw_P, hw_cases⟩
      have hw_decP : @decide (w ∈ P) (Classical.propDecidable _) = true :=
        @decide_eq_true (w ∈ P) (Classical.propDecidable _) hw_P
      rcases hw_cases with hw1 | hw2 | ⟨e₁, he₁, e₂, he₂, hDetNe, hw_open1, hw_open2⟩
      · left
        refine ⟨?_, hw_decP⟩
        rcases hw1 with rfl | rfl | rfl <;> simp
      · left
        refine ⟨?_, hw_decP⟩
        rcases hw2 with rfl | rfl | rfl <;> simp
      · right
        refine ⟨e₁, he₁, ?_⟩
        rw [List.mem_filterMap]
        refine ⟨e₂, he₂, ?_⟩
        rcases hw_open1 with ⟨a₁, b₁, ha₁_pos, hb₁_pos, hab₁, hw₁_eq⟩
        rcases hw_open2 with ⟨a₂, b₂, ha₂_pos, hb₂_pos, hab₂, hw₂_eq⟩
        have ha₁ : a₁ = 1 - b₁ := by linarith
        have ha₂ : a₂ = 1 - b₂ := by linarith
        have hEq12 : (1 - b₁) • e₁.1 + b₁ • e₁.2 = (1 - b₂) • e₂.1 + b₂ • e₂.2 := by
          rw [← ha₁, ← ha₂, hw₁_eq, hw₂_eq]
        have hCoord1 : (1 - b₁) * e₁.1.1 + b₁ * e₁.2.1 = (1 - b₂) * e₂.1.1 + b₂ * e₂.2.1 := by
          simpa using congrArg Prod.fst hEq12
        have hCoord2 : (1 - b₁) * e₁.1.2 + b₁ * e₁.2.2 = (1 - b₂) * e₂.1.2 + b₂ * e₂.2.2 := by
          simpa using congrArg Prod.snd hEq12
        have hb₁_mul : b₁ * det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) =
            det2D (e₂.1 - e₁.1) (e₂.2 - e₂.1) := by
          dsimp only [det2D]
          simp only [Prod.fst_sub, Prod.snd_sub]
          linear_combination
            (e₂.2.2 - e₂.1.2) * hCoord1 - (e₂.2.1 - e₂.1.1) * hCoord2
        have hb₁_eq : det2D (e₂.1 - e₁.1) (e₂.2 - e₂.1) / det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) = b₁ :=
          (div_eq_iff hDetNe).mpr hb₁_mul.symm
        have hCrossEq : pccCramerCross e₁ e₂ = w := by
          dsimp only [pccCramerCross]
          rw [hb₁_eq, ← ha₁]
          exact hw₁_eq
        have hCond : det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 ∧
            pccCramerCross e₁ e₂ ∈ P ∧
            pccCramerCross e₁ e₂ ∈ openSegment ℝ e₁.1 e₁.2 ∧
            pccCramerCross e₁ e₂ ∈ openSegment ℝ e₂.1 e₂.2 := by
          rw [hCrossEq]
          exact ⟨hDetNe, hw_P, ⟨a₁, b₁, ha₁_pos, hb₁_pos, hab₁, hw₁_eq⟩,
            ⟨a₂, b₂, ha₂_pos, hb₂_pos, hab₂, hw₂_eq⟩⟩
        have hDecTrue : @decide _ (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hCond
        rw [hDecTrue]
        exact congrArg Option.some hCrossEq

  
  have hClipStep : ∀ (s₀ s₁ s_star α β : ℝ),
      s₀ ≤ s_star → s_star ≤ s₁ → 0 ≤ β + α * s_star →
      ∃ s₀' s₁' : ℝ,
        s₀ ≤ s₀' ∧ s₀' ≤ s_star ∧ s_star ≤ s₁' ∧ s₁' ≤ s₁ ∧
        (∀ s : ℝ, (s ∈ Set.Icc s₀ s₁ ∧ 0 ≤ β + α * s) ↔ s ∈ Set.Icc s₀' s₁') ∧
        (s₀' = s₀ ∨ (α ≠ 0 ∧ β + α * s₀' = 0)) ∧
        (s₁' = s₁ ∨ (α ≠ 0 ∧ β + α * s₁' = 0)) := by
    intro s₀ s₁ s_star α β hs₀ hs₁ hStar
    rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
    · have hα_ne : α ≠ 0 := ne_of_lt hα_neg
      let r : ℝ := -β / α
      have hr_mul : α * r = -β := mul_div_cancel₀ (-β) hα_ne
      have hFactor : ∀ s : ℝ, β + α * s = α * (s - r) := by
        intro s
        linarith [hr_mul]
      have hs_le_r : s_star ≤ r := by
        have h1 : 0 ≤ α * (s_star - r) := hFactor s_star ▸ hStar
        nlinarith
      refine ⟨s₀, min s₁ r, le_rfl, hs₀, le_min hs₁ hs_le_r, min_le_left s₁ r, ?_, Or.inl rfl, ?_⟩
      · intro s
        rw [hFactor s, Set.mem_Icc, Set.mem_Icc, le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, h2, by nlinarith⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h2⟩, by nlinarith⟩
      · rcases min_choice s₁ r with hmin | hmin
        · exact Or.inl hmin
        · exact Or.inr ⟨hα_ne, by rw [hmin, hFactor r, sub_self, mul_zero]⟩
    · refine ⟨s₀, s₁, le_rfl, hs₀, hs₁, le_rfl, ?_, Or.inl rfl, Or.inl rfl⟩
      intro s
      have hβ : 0 ≤ β := by linarith
      simp only [zero_mul, add_zero]
      exact ⟨fun h => h.1, fun h => ⟨h, hβ⟩⟩
    · have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      let r : ℝ := -β / α
      have hr_mul : α * r = -β := mul_div_cancel₀ (-β) hα_ne
      have hFactor : ∀ s : ℝ, β + α * s = α * (s - r) := by
        intro s
        linarith [hr_mul]
      have hr_le_s : r ≤ s_star := by
        have h1 : 0 ≤ α * (s_star - r) := hFactor s_star ▸ hStar
        nlinarith
      refine ⟨max s₀ r, s₁, le_max_left s₀ r, max_le hs₀ hr_le_s, hs₁, le_rfl, ?_, ?_, Or.inl rfl⟩
      · intro s
        rw [hFactor s, Set.mem_Icc, Set.mem_Icc, max_le_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, by nlinarith⟩, h2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩
          exact ⟨⟨h1, h2⟩, by nlinarith⟩
      · rcases max_choice s₀ r with hmax | hmax
        · exact Or.inl hmax
        · exact Or.inr ⟨hα_ne, by rw [hmax, hFactor r, sub_self, mul_zero]⟩

  
  have hClipList : ∀ (a b : ℝ × ℝ) (s_star : ℝ) (hs_star : s_star ∈ Set.Icc (0 : ℝ) 1)
      (L : List ((ℝ × ℝ) × (ℝ × ℝ))),
      (∀ f ∈ L, 0 ≤ det2D (f.2 - f.1) (((1 - s_star) • a + s_star • b) - f.1)) →
      ∃ s_lo s_hi : ℝ,
        0 ≤ s_lo ∧ s_lo ≤ s_star ∧ s_star ≤ s_hi ∧ s_hi ≤ 1 ∧
        (∀ s : ℝ,
          (s ∈ Set.Icc (0 : ℝ) 1 ∧
            ∀ f ∈ L, 0 ≤ det2D (f.2 - f.1) (((1 - s) • a + s • b) - f.1)) ↔
          s ∈ Set.Icc s_lo s_hi) ∧
        (s_lo = 0 ∨ ∃ f ∈ L,
          det2D (f.2 - f.1) (b - a) ≠ 0 ∧
          det2D (f.2 - f.1) (((1 - s_lo) • a + s_lo • b) - f.1) = 0) ∧
        (s_hi = 1 ∨ ∃ f ∈ L,
          det2D (f.2 - f.1) (b - a) ≠ 0 ∧
          det2D (f.2 - f.1) (((1 - s_hi) • a + s_hi • b) - f.1) = 0) := by
    intro a b s_star hs_star L
    induction L with
    | nil =>
      intro _
      refine ⟨0, 1, le_rfl, hs_star.1, hs_star.2, le_rfl, ?_, Or.inl rfl, Or.inl rfl⟩
      intro s
      simp
    | cons f tl ih =>
      intro hAll
      obtain ⟨s₀, s₁, hs₀_0, hs₀_st, hs₁_st, hs₁_1, hIff_tl, hProv₀, hProv₁⟩ :=
        ih (fun f' hf' => hAll f' (List.mem_cons_of_mem f hf'))
      let α : ℝ := det2D (f.2 - f.1) (b - a)
      let β : ℝ := det2D (f.2 - f.1) (a - f.1)
      have hLin : ∀ s : ℝ,
          det2D (f.2 - f.1) (((1 - s) • a + s • b) - f.1) = β + α * s := by
        intro s
        dsimp only [α, β, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hStar_f : 0 ≤ β + α * s_star := by
        rw [← hLin s_star]
        exact hAll f List.mem_cons_self
      obtain ⟨s₀', s₁', hle₀, hst₀', hst₁', hle₁, hIff_step, hP₀', hP₁'⟩ :=
        hClipStep s₀ s₁ s_star α β hs₀_st hs₁_st hStar_f
      refine ⟨s₀', s₁', le_trans hs₀_0 hle₀, hst₀', hst₁', le_trans hle₁ hs₁_1, ?_, ?_, ?_⟩
      · intro s
        rw [← hIff_step s, ← hIff_tl s]
        simp only [List.mem_cons, forall_eq_or_imp, hLin]
        tauto
      · rcases hP₀' with rfl | ⟨hα_ne, hZero⟩
        · rcases hProv₀ with rfl | ⟨f', hf', hne', hz'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨f', List.mem_cons_of_mem f hf', hne', hz'⟩
        · exact Or.inr ⟨f, List.mem_cons_self, hα_ne, by rwa [hLin s₀']⟩
      · rcases hP₁' with rfl | ⟨hα_ne, hZero⟩
        · rcases hProv₁ with rfl | ⟨f', hf', hne', hz'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨f', List.mem_cons_of_mem f hf', hne', hz'⟩
        · exact Or.inr ⟨f, List.mem_cons_self, hα_ne, by rwa [hLin s₁']⟩

  
  have hClipOneSide : ∀ (ua ub : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ p : ℝ × ℝ, p ∈ triHull2D ub ↔ ∀ f ∈ pccTriEdges ub, 0 ≤ det2D (f.2 - f.1) (p - f.1)) →
      (∀ f ∈ pccTriEdges ub, ∀ p ∈ triHull2D ub,
        det2D (f.2 - f.1) (p - f.1) = 0 → p ∈ segment ℝ f.1 f.2) →
      ∀ e ∈ pccTriEdges ua,
        ((triHull2D ua ∩ triHull2D ub) ∩ segment ℝ e.1 e.2).Nonempty →
        ∃ u_e v_e : ℝ × ℝ,
          (u_e ∈ triHull2D ua ∩ triHull2D ub ∧
            (u_e ∈ ({ua.1, ua.2.1, ua.2.2} : Set (ℝ × ℝ)) ∨
             u_e ∈ ({ub.1, ub.2.1, ub.2.2} : Set (ℝ × ℝ)) ∨
             ∃ f ∈ pccTriEdges ub,
               det2D (e.2 - e.1) (f.2 - f.1) ≠ 0 ∧
               u_e ∈ openSegment ℝ e.1 e.2 ∩ openSegment ℝ f.1 f.2)) ∧
          (v_e ∈ triHull2D ua ∩ triHull2D ub ∧
            (v_e ∈ ({ua.1, ua.2.1, ua.2.2} : Set (ℝ × ℝ)) ∨
             v_e ∈ ({ub.1, ub.2.1, ub.2.2} : Set (ℝ × ℝ)) ∨
             ∃ f ∈ pccTriEdges ub,
               det2D (e.2 - e.1) (f.2 - f.1) ≠ 0 ∧
               v_e ∈ openSegment ℝ e.1 e.2 ∩ openSegment ℝ f.1 f.2)) ∧
          (triHull2D ua ∩ triHull2D ub) ∩ segment ℝ e.1 e.2 = segment ℝ u_e v_e ∧
          (u_e ≠ v_e → ∃ κ : ℝ, 0 < κ ∧ v_e - u_e = κ • (e.2 - e.1)) := by
    intro ua ub hHull_b hZero_b e he hNe
    have he_verts : e.1 ∈ ({ua.1, ua.2.1, ua.2.2} : Set (ℝ × ℝ)) ∧
        e.2 ∈ ({ua.1, ua.2.1, ua.2.2} : Set (ℝ × ℝ)) := by
      simp only [pccTriEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp
    have hVerts_b : ∀ f ∈ pccTriEdges ub,
        f.1 ∈ ({ub.1, ub.2.1, ub.2.2} : Set (ℝ × ℝ)) ∧
        f.2 ∈ ({ub.1, ub.2.1, ub.2.2} : Set (ℝ × ℝ)) := by
      intro f hf
      simp only [pccTriEdges, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp
    have hSeg_sub_ua : segment ℝ e.1 e.2 ⊆ triHull2D ua :=
      segment_subset_convexHull he_verts.1 he_verts.2
    rcases hNe with ⟨p_star, ⟨_, hp_ub⟩, c₁_st, s_star, hc₁_st, hs_st0, hc₁s_st, hp_eq⟩
    have hc₁_eq : c₁_st = 1 - s_star := by linarith
    have hs_star_Icc : s_star ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_st0, by linarith⟩
    have hp_star_g : (1 - s_star) • e.1 + s_star • e.2 = p_star := by
      rw [← hc₁_eq, hp_eq]
    have hStar_all : ∀ f ∈ pccTriEdges ub,
        0 ≤ det2D (f.2 - f.1) (((1 - s_star) • e.1 + s_star • e.2) - f.1) := by
      rw [hp_star_g]
      exact (hHull_b p_star).mp hp_ub
    obtain ⟨s_lo, s_hi, hs_lo0, hs_lo_st, hs_st_hi, hs_hi1, hClipIff, hProvLo, hProvHi⟩ :=
      hClipList e.1 e.2 s_star hs_star_Icc (pccTriEdges ub) hStar_all
    have hs_lo_le_hi : s_lo ≤ s_hi := le_trans hs_lo_st hs_st_hi
    let g : ℝ → ℝ × ℝ := fun s => (1 - s) • e.1 + s • e.2
    let u_e := g s_lo
    let v_e := g s_hi
    have hg_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, g s ∈ segment ℝ e.1 e.2 := by
      intro s hs
      exact ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩
    have hLo_Icc01 : s_lo ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_lo0, le_trans hs_lo_le_hi hs_hi1⟩
    have hHi_Icc01 : s_hi ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hs_lo0 hs_lo_le_hi, hs_hi1⟩
    have hu_seg : u_e ∈ segment ℝ e.1 e.2 := hg_seg s_lo hLo_Icc01
    have hv_seg : v_e ∈ segment ℝ e.1 e.2 := hg_seg s_hi hHi_Icc01
    have hu_ub : u_e ∈ triHull2D ub :=
      (hHull_b u_e).mpr ((hClipIff s_lo).mpr ⟨le_rfl, hs_lo_le_hi⟩).2
    have hv_ub : v_e ∈ triHull2D ub :=
      (hHull_b v_e).mpr ((hClipIff s_hi).mpr ⟨hs_lo_le_hi, le_rfl⟩).2
    have hu_Pab : u_e ∈ triHull2D ua ∩ triHull2D ub := ⟨hSeg_sub_ua hu_seg, hu_ub⟩
    have hv_Pab : v_e ∈ triHull2D ua ∩ triHull2D ub := ⟨hSeg_sub_ua hv_seg, hv_ub⟩

    have hEndProvenance : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → g s ∈ triHull2D ub →
        (s = 0 ∨ s = 1 ∨ ∃ f ∈ pccTriEdges ub,
          det2D (f.2 - f.1) (e.2 - e.1) ≠ 0 ∧ det2D (f.2 - f.1) (g s - f.1) = 0) →
        g s ∈ ({ua.1, ua.2.1, ua.2.2} : Set (ℝ × ℝ)) ∨
        g s ∈ ({ub.1, ub.2.1, ub.2.2} : Set (ℝ × ℝ)) ∨
        ∃ f ∈ pccTriEdges ub,
          det2D (e.2 - e.1) (f.2 - f.1) ≠ 0 ∧
          g s ∈ openSegment ℝ e.1 e.2 ∩ openSegment ℝ f.1 f.2 := by
      intro s hs hgs_ub hProv
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · left
        simpa [g] using he_verts.1
      · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt1
        · left
          simpa [g] using he_verts.2
        · rcases hProv with rfl | rfl | ⟨f, hf, hDet_fe, hZero_f⟩
          · linarith
          · linarith
          · have hgs_fseg : g s ∈ segment ℝ f.1 f.2 := hZero_b f hf (g s) hgs_ub hZero_f
            rcases hgs_fseg with ⟨θ₀, θ₁, hθ₀, hθ₁, hθ₀₁, hθ_eq⟩
            rcases eq_or_lt_of_le hθ₀ with rfl | hθ₀_pos
            · have hθ₁_1 : θ₁ = 1 := by linarith
                
              right; left
              have hEq2 : g s = f.2 := by
                rw [← hθ_eq, hθ₁_1]
                simp
              rw [hEq2]
              exact (hVerts_b f hf).2
            · rcases eq_or_lt_of_le hθ₁ with rfl | hθ₁_pos
              · have hθ₀_1 : θ₀ = 1 := by linarith
                right; left
                have hEq1 : g s = f.1 := by
                  rw [← hθ_eq, hθ₀_1]
                  simp
                rw [hEq1]
                exact (hVerts_b f hf).1
              · right; right
                have hDet_ef : det2D (e.2 - e.1) (f.2 - f.1) ≠ 0 := by
                  intro h0
                  apply hDet_fe
                  have hSkew : det2D (f.2 - f.1) (e.2 - e.1) = -det2D (e.2 - e.1) (f.2 - f.1) := by
                    dsimp [det2D]; ring
                  rw [hSkew, h0, neg_zero]
                refine ⟨f, hf, hDet_ef, ?_, ?_⟩
                · exact ⟨1 - s, s, by linarith, hs_pos, by ring, rfl⟩
                · exact ⟨θ₀, θ₁, hθ₀_pos, hθ₁_pos, hθ₀₁, hθ_eq⟩

    have hu_cand := hEndProvenance s_lo hLo_Icc01 hu_ub
      (hProvLo.elim Or.inl (fun h => Or.inr (Or.inr h)))
    have hv_cand := hEndProvenance s_hi hHi_Icc01 hv_ub
      (hProvHi.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))

    refine ⟨u_e, v_e, ⟨hu_Pab, hu_cand⟩, ⟨hv_Pab, hv_cand⟩, ?_, ?_⟩
    · refine Set.Subset.antisymm ?_ ?_
      · rintro p ⟨⟨_, hp_ub⟩, c₁, θ, hc₁, hθ0, hc₁θ, rfl⟩
        have hc₁' : c₁ = 1 - θ := by linarith
        rw [hc₁'] at hp_ub ⊢
        have hθ_Icc01 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ0, by linarith⟩
        have hθ_clip : θ ∈ Set.Icc s_lo s_hi :=
          (hClipIff θ).mp ⟨hθ_Icc01, (hHull_b (g θ)).mp hp_ub⟩
        rcases eq_or_lt_of_le hs_lo_le_hi with hEq_lh | hLt_lh
        · have hθ_eq : θ = s_lo := le_antisymm (hEq_lh ▸ hθ_clip.2) hθ_clip.1
          change g θ ∈ segment ℝ u_e v_e
          rw [hθ_eq]
          exact left_mem_segment ℝ u_e v_e
        · let τ : ℝ := (θ - s_lo) / (s_hi - s_lo)
          have hDiff_pos : 0 < s_hi - s_lo := sub_pos.mpr hLt_lh
          have hDiff_ne : s_hi - s_lo ≠ 0 := ne_of_gt hDiff_pos
          have hτ0 : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hθ_clip.1) (le_of_lt hDiff_pos)
          have h1τ0 : 0 ≤ 1 - τ := by
            have hle : τ ≤ 1 := (div_le_one hDiff_pos).mpr (by linarith [hθ_clip.2])
            linarith
          refine ⟨1 - τ, τ, h1τ0, hτ0, by ring, ?_⟩
          have hτ_id : (1 - τ) * s_lo + τ * s_hi = θ := by
            dsimp only [τ]
            field_simp [hDiff_ne]
            ring
          dsimp only [u_e, v_e, g]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · linear_combination (e.2.1 - e.1.1) * hτ_id
          · linear_combination (e.2.2 - e.1.2) * hτ_id
      · have hConvLHS : Convex ℝ ((triHull2D ua ∩ triHull2D ub) ∩ segment ℝ e.1 e.2) :=
          ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)).inter (convex_segment e.1 e.2)
        exact hConvLHS.segment_subset ⟨hu_Pab, hu_seg⟩ ⟨hv_Pab, hv_seg⟩
    · intro huv
      have hLt_lh : s_lo < s_hi :=
        lt_of_le_of_ne hs_lo_le_hi (fun hEq => huv (by dsimp [u_e, v_e]; rw [hEq]))
      refine ⟨s_hi - s_lo, sub_pos.mpr hLt_lh, ?_⟩
      dsimp only [u_e, v_e, g]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  have hConj10 : ∀ e ∈ edges₁ ++ edges₂, (P ∩ segment ℝ e.1 e.2).Nonempty →
      ∃ u_e ∈ V_cand, ∃ v_e ∈ V_cand,
        P ∩ segment ℝ e.1 e.2 = segment ℝ u_e v_e ∧
        (u_e ≠ v_e → ∃ κ : ℝ, 0 < κ ∧ v_e - u_e = κ • (e.2 - e.1)) := by
    intro e he hNe
    rcases List.mem_append.mp he with he₁ | he₂
    · obtain ⟨u_e, v_e, ⟨hu_P, hu_c⟩, ⟨hv_P, hv_c⟩, hSegEq, hDir⟩ :=
        hClipOneSide u₁ u₂ hHull₂ (fun f hf p hp hz => (hZero₂ f hf p hp).mp hz) e he₁ hNe
      have hMapCand₁ : ∀ w : ℝ × ℝ, w ∈ P →
          (w ∈ ({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) ∨
           w ∈ ({u₂.1, u₂.2.1, u₂.2.2} : Set (ℝ × ℝ)) ∨
           ∃ f ∈ edges₂, det2D (e.2 - e.1) (f.2 - f.1) ≠ 0 ∧
             w ∈ openSegment ℝ e.1 e.2 ∩ openSegment ℝ f.1 f.2) →
          w ∈ V_cand := by
        intro w hwP hc
        rw [hConj9]
        refine ⟨hwP, ?_⟩
        rcases hc with h1 | h2 | ⟨f, hf, hdet, hopen⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨e, he₁, f, hf, hdet, hopen⟩)
      exact ⟨u_e, hMapCand₁ u_e hu_P hu_c, v_e, hMapCand₁ v_e hv_P hv_c, hSegEq, hDir⟩
    · have hP_swap : triHull2D u₂ ∩ triHull2D u₁ = P := Set.inter_comm _ _
      have hNe' : ((triHull2D u₂ ∩ triHull2D u₁) ∩ segment ℝ e.1 e.2).Nonempty := by
        rwa [hP_swap]
      obtain ⟨u_e, v_e, ⟨hu_P', hu_c⟩, ⟨hv_P', hv_c⟩, hSegEq', hDir⟩ :=
        hClipOneSide u₂ u₁ hHull₁ (fun f hf p hp hz => (hZero₁ f hf p hp).mp hz) e he₂ hNe'
      rw [hP_swap] at hu_P' hv_P' hSegEq'
      have hMapCand₂ : ∀ w : ℝ × ℝ, w ∈ P →
          (w ∈ ({u₂.1, u₂.2.1, u₂.2.2} : Set (ℝ × ℝ)) ∨
           w ∈ ({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) ∨
           ∃ f ∈ edges₁, det2D (e.2 - e.1) (f.2 - f.1) ≠ 0 ∧
             w ∈ openSegment ℝ e.1 e.2 ∩ openSegment ℝ f.1 f.2) →
          w ∈ V_cand := by
        intro w hwP hc
        rw [hConj9]
        refine ⟨hwP, ?_⟩
        rcases hc with h2 | h1 | ⟨f, hf, hdet, hopen⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inl h1
        · have hdet' : det2D (f.2 - f.1) (e.2 - e.1) ≠ 0 := by
            intro h0
            apply hdet
            have hSkew : det2D (e.2 - e.1) (f.2 - f.1) = -det2D (f.2 - f.1) (e.2 - e.1) := by
              dsimp [det2D]; ring
            rw [hSkew, h0, neg_zero]
          exact Or.inr (Or.inr ⟨f, hf, e, he₂, hdet', hopen.2, hopen.1⟩)
      exact ⟨u_e, hMapCand₂ u_e hu_P' hu_c, v_e, hMapCand₂ v_e hv_P' hv_c, hSegEq', hDir⟩

  
  
  
  let E := edges₁ ++ edges₂
  let H : Set (ℝ × ℝ) := convexHull ℝ {w : ℝ × ℝ | w ∈ V_cand}
  obtain ⟨p₀, hp₀_int⟩ := hIntNe
  have hp₀ : ∀ e ∈ E, 0 < det2D (e.2 - e.1) (p₀ - e.1) := (hConj6 p₀).mp hp₀_int

  have hConvP : Convex ℝ P :=
    (convex_convexHull ℝ _).inter (convex_convexHull ℝ _)

  have hV_in_P : ∀ v ∈ V_cand, v ∈ P := fun v hv => ((hConj9 v).mp hv).1

  have hH_sub_P : H ⊆ P := convexHull_min hV_in_P hConvP

  have hBdry_in_H : ∀ e ∈ E, ∀ p ∈ P,
      det2D (e.2 - e.1) (p - e.1) = 0 → p ∈ H := by
    intro e he p hp hz
    have hp_seg : p ∈ segment ℝ e.1 e.2 := (hConj7 e he p hp).mp hz
    obtain ⟨u_e, hu_V, v_e, hv_V, hClipEq, _⟩ := hConj10 e he ⟨p, hp, hp_seg⟩
    have hp_uv : p ∈ segment ℝ u_e v_e := hClipEq ▸ ⟨hp, hp_seg⟩
    have hu_set : u_e ∈ ({w : ℝ × ℝ | w ∈ V_cand} : Set (ℝ × ℝ)) := hu_V
    have hv_set : v_e ∈ ({w : ℝ × ℝ | w ∈ V_cand} : Set (ℝ × ℝ)) := hv_V
    exact segment_subset_convexHull hu_set hv_set hp_uv

  
  have hStep : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ))) (m n : ℝ × ℝ),
      (∀ e ∈ L, 0 < det2D (e.2 - e.1) (m - e.1)) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) δ, ∀ e ∈ L, 0 < det2D (e.2 - e.1) ((m + t • n) - e.1) := by
    intro L m n
    induction L with
    | nil =>
      intro _
      refine ⟨1, one_pos, ?_⟩
      intro _ _ e he
      cases he
    | cons e tl ih =>
      intro hPos
      have hm_e : 0 < det2D (e.2 - e.1) (m - e.1) := hPos e List.mem_cons_self
      obtain ⟨δ_tl, hδ_tl, hStep_tl⟩ := ih (fun e' he' => hPos e' (List.mem_cons_of_mem e he'))
      let α : ℝ := det2D (e.2 - e.1) n
      let M_e : ℝ := |α| + 1
      have hM_pos : 0 < M_e := by dsimp [M_e]; linarith [abs_nonneg α]
      have h2M_pos : 0 < 2 * M_e := by linarith
      let δ_e : ℝ := det2D (e.2 - e.1) (m - e.1) / (2 * M_e)
      have hδ_e : 0 < δ_e := div_pos hm_e h2M_pos
      refine ⟨min δ_e δ_tl, lt_min hδ_e hδ_tl, ?_⟩
      intro t ht e' he'
      rcases List.mem_cons.mp he' with rfl | htl
      · rw [hDetRay]
        have ht_le : t ≤ δ_e := le_trans ht.2 (min_le_left _ _)
        have hδ_mul : δ_e * (2 * M_e) = det2D (e'.2 - e'.1) (m - e'.1) :=
          div_mul_cancel₀ _ (ne_of_gt h2M_pos)
        have htM_le : 2 * (t * M_e) ≤ det2D (e'.2 - e'.1) (m - e'.1) := by
          nlinarith [ht.1]
        have hα_lo : -M_e ≤ α := by
          dsimp only [M_e, α]
          linarith [neg_abs_le (det2D (e'.2 - e'.1) n)]
        have htα_lo : -(t * M_e) ≤ t * det2D (e'.2 - e'.1) n := by
          dsimp only [α] at hα_lo
          nlinarith [ht.1]
        linarith
      · exact hStep_tl t ⟨ht.1, le_trans ht.2 (min_le_right _ _)⟩ e' htl

  
  have hConj8 : ∀ m ∈ P, ∀ n : ℝ × ℝ,
      (∀ δ : ℝ, 0 < δ → m + δ • n ∉ P) →
      ∃ e ∈ E, det2D (e.2 - e.1) (m - e.1) = 0 := by
    intro m hm n hOut
    by_contra hNoZero
    push Not at hNoZero
    have hm_pos : ∀ e ∈ E, 0 < det2D (e.2 - e.1) (m - e.1) := by
      intro e he
      exact lt_of_le_of_ne ((hConj5 m).mp hm e he) (Ne.symm (hNoZero e he))
    obtain ⟨δ, hδ_pos, hδ_step⟩ := hStep E m n hm_pos
    have hInP : m + δ • n ∈ P :=
      (hConj5 _).mpr (fun e he => le_of_lt (hδ_step δ ⟨hδ_pos, le_rfl⟩ e he))
    exact hOut δ hδ_pos hInP

  
  have hRayMin : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ))) (d : ℝ × ℝ),
      (∃ e ∈ L, det2D (e.2 - e.1) d < 0) →
      ∃ e_star ∈ L,
        det2D (e_star.2 - e_star.1) d < 0 ∧
        ∀ e ∈ L, det2D (e.2 - e.1) d < 0 →
          -det2D (e_star.2 - e_star.1) (p₀ - e_star.1) / det2D (e_star.2 - e_star.1) d ≤
          -det2D (e.2 - e.1) (p₀ - e.1) / det2D (e.2 - e.1) d := by
    intro L d
    induction L with
    | nil =>
      rintro ⟨e, he, _⟩
      cases he
    | cons hd tl ih =>
      intro hEx
      let τ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
        fun e => -det2D (e.2 - e.1) (p₀ - e.1) / det2D (e.2 - e.1) d
      by_cases htl : ∃ e ∈ tl, det2D (e.2 - e.1) d < 0
      · obtain ⟨e₁, he₁, hα₁, hMin₁⟩ := ih htl
        by_cases hhd : det2D (hd.2 - hd.1) d < 0
        · rcases le_total (τ hd) (τ e₁) with hle | hge
          · refine ⟨hd, List.mem_cons_self, hhd, ?_⟩
            intro e he hα
            rcases List.mem_cons.mp he with rfl | hetl
            · exact le_rfl
            · exact le_trans hle (hMin₁ e hetl hα)
          · refine ⟨e₁, List.mem_cons_of_mem hd he₁, hα₁, ?_⟩
            intro e he hα
            rcases List.mem_cons.mp he with rfl | hetl
            · exact hge
            · exact hMin₁ e hetl hα
        · refine ⟨e₁, List.mem_cons_of_mem hd he₁, hα₁, ?_⟩
          intro e he hα
          rcases List.mem_cons.mp he with rfl | hetl
          · exact absurd hα hhd
          · exact hMin₁ e hetl hα
      · rcases hEx with ⟨e₀, he₀, hα₀⟩
        rcases List.mem_cons.mp he₀ with rfl | h₀tl
        · refine ⟨e₀, List.mem_cons_self, hα₀, ?_⟩
          intro e he hα
          rcases List.mem_cons.mp he with rfl | hetl
          · exact le_rfl
          · exact absurd ⟨e, hetl, hα⟩ htl
        · exact absurd ⟨e₀, h₀tl, hα₀⟩ htl

  have hRayExit : ∀ d : ℝ × ℝ, d ≠ (0, 0) →
      ∃ t_star : ℝ, 0 < t_star ∧
        p₀ + t_star • d ∈ H ∧
        (p₀ + d ∈ P → p₀ + d ∈ segment ℝ p₀ (p₀ + t_star • d)) := by
    intro d hd
    obtain ⟨e₁, he₁, hα₁⟩ := hEsc₁ d hd
    have hExE : ∃ e ∈ E, det2D (e.2 - e.1) d < 0 :=
      ⟨e₁, List.mem_append_left _ he₁, hα₁⟩
    obtain ⟨e_star, he_star, hα_star, hMin_star⟩ := hRayMin E d hExE
    let α_star : ℝ := det2D (e_star.2 - e_star.1) d
    let t_star : ℝ := -det2D (e_star.2 - e_star.1) (p₀ - e_star.1) / α_star
    have hp₀_star : 0 < det2D (e_star.2 - e_star.1) (p₀ - e_star.1) := hp₀ e_star he_star
    have ht_mul : t_star * α_star = -det2D (e_star.2 - e_star.1) (p₀ - e_star.1) :=
      div_mul_cancel₀ _ (ne_of_lt hα_star)
    have ht_pos : 0 < t_star := by
      have : α_star < 0 := hα_star
      nlinarith
    let q : ℝ × ℝ := p₀ + t_star • d
    have hq_P : q ∈ P := by
      rw [hConj5]
      intro e he
      rw [hDetRay]
      have hp₀_e : 0 < det2D (e.2 - e.1) (p₀ - e.1) := hp₀ e he
      rcases lt_or_ge (det2D (e.2 - e.1) d) 0 with hα_neg | hα_nonneg
      · let t_e : ℝ := -det2D (e.2 - e.1) (p₀ - e.1) / det2D (e.2 - e.1) d
        have hte_mul : t_e * det2D (e.2 - e.1) d = -det2D (e.2 - e.1) (p₀ - e.1) :=
          div_mul_cancel₀ _ (ne_of_lt hα_neg)
        have hle_te : t_star ≤ t_e := hMin_star e he hα_neg
        nlinarith
      · nlinarith
    have hq_zero : det2D (e_star.2 - e_star.1) (q - e_star.1) = 0 := by
      rw [hDetRay]
      dsimp only [α_star] at ht_mul
      linarith
    have hq_H : q ∈ H := hBdry_in_H e_star he_star q hq_P hq_zero
    refine ⟨t_star, ht_pos, hq_H, ?_⟩
    intro hd_P
    have hd_nonneg : 0 ≤ det2D (e_star.2 - e_star.1) ((p₀ + (1 : ℝ) • d) - e_star.1) := by
      rw [one_smul]
      exact (hConj5 (p₀ + d)).mp hd_P e_star he_star
    rw [hDetRay, one_mul] at hd_nonneg
    have ht_ge1 : 1 ≤ t_star := by
      have : α_star < 0 := hα_star
      dsimp only [α_star] at ht_mul
      nlinarith
    let lam : ℝ := t_star⁻¹
    have hlam_pos : 0 < lam := inv_pos.mpr ht_pos
    have hlam_mul : lam * t_star = 1 := inv_mul_cancel₀ (ne_of_gt ht_pos)
    have hlam_le1 : lam ≤ 1 := by nlinarith
    refine ⟨1 - lam, lam, by linarith, le_of_lt hlam_pos, by ring, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination d.1 * hlam_mul
    · linear_combination d.2 * hlam_mul

  
  have hp₀_H : p₀ ∈ H := by
    have hd_pos_ne : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by
      intro h
      have := congrArg Prod.fst h
      norm_num at this
    have hd_neg_ne : ((-1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by
      intro h
      have := congrArg Prod.fst h
      norm_num at this
    obtain ⟨t_p, ht_p, hq_p, _⟩ := hRayExit (1, 0) hd_pos_ne
    obtain ⟨t_m, ht_m, hq_m, _⟩ := hRayExit (-1, 0) hd_neg_ne
    have hsum_pos : 0 < t_p + t_m := by linarith
    have hsum_ne : t_p + t_m ≠ 0 := ne_of_gt hsum_pos
    let w_p : ℝ := t_m / (t_p + t_m)
    let w_m : ℝ := t_p / (t_p + t_m)
    have hComb_p₀ : w_p • (p₀ + t_p • ((1 : ℝ), (0 : ℝ))) +
        w_m • (p₀ + t_m • ((-1 : ℝ), (0 : ℝ))) = p₀ := by
      dsimp only [w_p, w_m]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        (field_simp [hsum_ne]; ring)
    rw [← hComb_p₀]
    exact (convex_convexHull ℝ _) hq_p hq_m
      (div_nonneg (le_of_lt ht_m) (le_of_lt hsum_pos))
      (div_nonneg (le_of_lt ht_p) (le_of_lt hsum_pos))
      (by dsimp only [w_p, w_m]; field_simp [hsum_ne]; ring)

  have hConj11 : P = H := by
    refine Set.Subset.antisymm ?_ hH_sub_P
    intro x hx
    by_cases hxp : x = p₀
    · rwa [hxp]
    · have hd_ne : x - p₀ ≠ (0, 0) := sub_ne_zero.mpr hxp
      obtain ⟨t_x, _, hqx_H, hSeg_x⟩ := hRayExit (x - p₀) hd_ne
      have hpx_eq : p₀ + (x - p₀) = x := add_sub_cancel p₀ x
      have hx_in : p₀ + (x - p₀) ∈ P := by rwa [hpx_eq]
      have hx_seg : x ∈ segment ℝ p₀ (p₀ + t_x • (x - p₀)) := by
        have h := hSeg_x hx_in
        rwa [hpx_eq] at h
      exact (convex_convexHull ℝ _).segment_subset hp₀_H hqx_H hx_seg

  
  have hConj1 : 3 ≤ V_cand.length := by
    obtain ⟨δ₁, hδ₁, hStep₁⟩ := hStep E p₀ (1, 0) hp₀
    obtain ⟨δ₂, hδ₂, hStep₂⟩ := hStep E p₀ (0, 1) hp₀
    let ρ : ℝ := min δ₁ δ₂
    have hρ_pos : 0 < ρ := lt_min hδ₁ hδ₂
    let x₁ : ℝ × ℝ := p₀ + ρ • ((1 : ℝ), (0 : ℝ))
    let x₂ : ℝ × ℝ := p₀ + ρ • ((0 : ℝ), (1 : ℝ))
    have hx₁_H : x₁ ∈ H := by
      rw [← hConj11, hConj5]
      intro e he
      exact le_of_lt (hStep₁ ρ ⟨hρ_pos, min_le_left _ _⟩ e he)
    have hx₂_H : x₂ ∈ H := by
      rw [← hConj11, hConj5]
      intro e he
      exact le_of_lt (hStep₂ ρ ⟨hρ_pos, min_le_right _ _⟩ e he)
    have hDetCorner : det2D (x₁ - p₀) (x₂ - p₀) = ρ ^ 2 := by
      dsimp only [x₁, x₂, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    rcases hV : V_cand with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · have hEmpty : H = ∅ := by
        dsimp only [H]
        rw [hV]
        have hSetEmpty : ({w : ℝ × ℝ | w ∈ ([] : List (ℝ × ℝ))} : Set (ℝ × ℝ)) = ∅ := by
          ext w; simp
        rw [hSetEmpty, convexHull_empty]
      rw [hEmpty] at hp₀_H
      exact False.elim hp₀_H
    · have hSing : H = {a} := by
        dsimp only [H]
        rw [hV]
        have hSetSing : ({w : ℝ × ℝ | w ∈ [a]} : Set (ℝ × ℝ)) = {a} := by
          ext w; simp
        rw [hSetSing, convexHull_singleton]
      rw [hSing, Set.mem_singleton_iff] at hp₀_H hx₁_H
      have hx₁_eq : x₁ = p₀ := hx₁_H.trans hp₀_H.symm
      rw [hx₁_eq, sub_self] at hDetCorner
      have h0 : det2D (0 : ℝ × ℝ) (x₂ - p₀) = 0 := by dsimp [det2D]; simp
      linarith
    · have hPair : H = segment ℝ a b := by
        dsimp only [H]
        rw [hV]
        have hSetPair : ({w : ℝ × ℝ | w ∈ [a, b]} : Set (ℝ × ℝ)) = {a, b} := by
          ext w; simp
        rw [hSetPair, convexHull_pair]
      rw [hPair] at hp₀_H hx₁_H hx₂_H
      rcases hp₀_H with ⟨α₀, β₀, _, _, hαβ₀, hp₀_eq⟩
      rcases hx₁_H with ⟨α₁, β₁, _, _, hαβ₁, hx₁_eq⟩
      rcases hx₂_H with ⟨α₂, β₂, _, _, hαβ₂, hx₂_eq⟩
      have hα₀ : α₀ = 1 - β₀ := by linarith
      have hα₁ : α₁ = 1 - β₁ := by linarith
      have hα₂ : α₂ = 1 - β₂ := by linarith
      have hCollin : det2D (x₁ - p₀) (x₂ - p₀) = 0 := by
        rw [← hp₀_eq, ← hx₁_eq, ← hx₂_eq, hα₀, hα₁, hα₂]
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      linarith
    · simp

  
  have hListDetSum : ∀ (e : (ℝ × ℝ) × (ℝ × ℝ)) (L : List (ℝ × ℝ)),
      (L.map (fun v => det2D (e.2 - e.1) (v - e.1))).sum =
        det2D (e.2 - e.1) L.sum - (L.length : ℝ) * det2D (e.2 - e.1) e.1 := by
    intro e L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul, sub_zero]
      dsimp only [det2D]
      simp only [Prod.fst_zero, Prod.snd_zero]
      ring
    | cons v tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]
      dsimp only [det2D]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      ring

  have hConj3 : c_P ∈ triInt2D u₁ ∩ triInt2D u₂ := by
    rw [hConj6]
    intro e he
    let f_e : ℝ × ℝ → ℝ := fun v => det2D (e.2 - e.1) (v - e.1)
    have hf_nonneg : ∀ v ∈ V_cand, 0 ≤ f_e v :=
      fun v hv => (hConj5 v).mp (hV_in_P v hv) e he
    have hMapNonneg : ∀ y ∈ V_cand.map f_e, (0 : ℝ) ≤ y := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
      exact hf_nonneg v hv
    have hExPos : ∃ v₀ ∈ V_cand, 0 < f_e v₀ := by
      by_contra hAllLe
      push Not at hAllLe
      have hSubLe : {w : ℝ × ℝ | w ∈ V_cand} ⊆ {p : ℝ × ℝ | det2D (e.2 - e.1) (p - e.1) ≤ 0} :=
        fun v hv => hAllLe v hv
      have hp₀_le : det2D (e.2 - e.1) (p₀ - e.1) ≤ 0 :=
        convexHull_min hSubLe (hHalfLeConv e.1 e.2) hp₀_H
      linarith [hp₀ e he]
    obtain ⟨v₀, hv₀, hv₀_pos⟩ := hExPos
    have hSumPos : 0 < (V_cand.map f_e).sum :=
      lt_of_lt_of_le hv₀_pos
        (List.single_le_sum hMapNonneg (f_e v₀) (List.mem_map_of_mem hv₀))
    let r : ℝ := (V_cand.length : ℝ)
    have hr_pos : 0 < r := by
      dsimp only [r]
      exact Nat.cast_pos.mpr (by omega)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hc_eq : det2D (e.2 - e.1) (c_P - e.1) = r⁻¹ * (V_cand.map f_e).sum := by
      dsimp only [c_P, pccCentroid, f_e]
      rw [hListDetSum e V_cand]
      have h1 : det2D (e.2 - e.1) (r⁻¹ • V_cand.sum - e.1) =
          r⁻¹ * det2D (e.2 - e.1) V_cand.sum - det2D (e.2 - e.1) e.1 := by
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [h1]
      have hr_inv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr_ne
      dsimp only [r] at hr_inv ⊢
      linear_combination det2D (e.2 - e.1) e.1 * hr_inv
    rw [hc_eq]
    exact mul_pos (inv_pos.mpr hr_pos) hSumPos

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7,
    hConj8, hConj9, hConj10, hConj11⟩


theorem parabola_cand_strict_supporting_functionals (M : ℕ) (u₁ u₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
    (hM3 : 3 ≤ M)
    (hu₁_1 : u₁.1 ∈ parabolaPoly M)
    (hu₁_21 : u₁.2.1 ∈ parabolaPoly M)
    (hu₁_22 : u₁.2.2 ∈ parabolaPoly M)
    (hDet₁ : 0 < det2D (u₁.2.1 - u₁.1) (u₁.2.2 - u₁.1))
    (hu₂_1 : u₂.1 ∈ parabolaPoly M)
    (hu₂_21 : u₂.2.1 ∈ parabolaPoly M)
    (hu₂_22 : u₂.2.2 ∈ parabolaPoly M)
    (hDet₂ : 0 < det2D (u₂.2.1 - u₂.1) (u₂.2.2 - u₂.1)) :
    let P : Set (ℝ × ℝ) := triHull2D u₁ ∩ triHull2D u₂
    let V_cand := pccCandVerts u₁ u₂
    (∀ w ∈ V_cand, w ∉ parabolaPoly M →
      w ∈ triEdges2D u₁ ∩ triEdges2D u₂ ∧
      w ∈ convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M}) ∧
    (∀ v ∈ V_cand, ∃ a b c : ℝ,
      ∀ p ∈ P, 0 ≤ a * p.1 + b * p.2 + c ∧ (a * p.1 + b * p.2 + c = 0 ↔ p = v)) :=
by
  let _ := hM3
  intro P V_cand
  have hSubConv₁ : triHull2D u₁ ⊆ convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M} := by
    dsimp only [triHull2D]
    apply convexHull_mono
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact hu₁_1
    · exact hu₁_21
    · exact hu₁_22
  have hParabEq : ∀ q ∈ parabolaPoly M, q.1 ^ 2 = q.2 := by
    intro q hq
    dsimp only [parabolaPoly] at hq
    rw [List.mem_ofFn] at hq
    rcases hq with ⟨_, rfl⟩
    rfl
  have hConvEpi : Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := by
    intro x hx y hy α β hα hβ hαβ
    have hx' : x.1 ^ 2 ≤ x.2 := hx
    have hy' : y.1 ^ 2 ≤ y.2 := hy
    change (α * x.1 + β * y.1) ^ 2 ≤ α * x.2 + β * y.2
    have hsq : (α * x.1 + β * y.1) ^ 2 =
        (α + β) * (α * x.1 ^ 2 + β * y.1 ^ 2) - α * β * (x.1 - y.1) ^ 2 := by ring
    rw [hsq, hαβ, one_mul]
    have hnonneg : 0 ≤ α * β * (x.1 - y.1) ^ 2 :=
      mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
    have hlin : α * x.1 ^ 2 + β * y.1 ^ 2 ≤ α * x.2 + β * y.2 :=
      add_le_add (mul_le_mul_of_nonneg_left hx' hα) (mul_le_mul_of_nonneg_left hy' hβ)
    linarith
  have hEpiConv : convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M} ⊆ {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := by
    refine convexHull_min ?_ hConvEpi
    intro q hq
    exact le_of_eq (hParabEq q hq)
  have hEpiP : ∀ p ∈ P, p.1 ^ 2 ≤ p.2 :=
    fun p hp => hEpiConv (hSubConv₁ hp.1)
  have hSegSubEdges : ∀ (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (e : (ℝ × ℝ) × (ℝ × ℝ)),
      e ∈ pccTriEdges u → segment ℝ e.1 e.2 ⊆ triEdges2D u := by
    intro u e he x hx
    simp only [pccTriEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    dsimp only [triEdges2D]
    rcases he with rfl | rfl | rfl
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have hHalfConv : ∀ d q : ℝ × ℝ, Convex ℝ {p : ℝ × ℝ | 0 ≤ det2D d (p - q)} := by
    intro d q x hx y hy α β hα hβ hαβ
    have hx' : 0 ≤ det2D d (x - q) := hx
    have hy' : 0 ≤ det2D d (y - q) := hy
    change 0 ≤ det2D d ((α • x + β • y) - q)
    have hα_eq : α = 1 - β := by linarith
    have hlin : det2D d ((α • x + β • y) - q) = α * det2D d (x - q) + β * det2D d (y - q) := by
      rw [hα_eq]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hlin]
    exact add_nonneg (mul_nonneg hα hx') (mul_nonneg hβ hy')
  have hEdgeNonneg : ∀ (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
      ∀ e ∈ pccTriEdges u, ∀ p ∈ triHull2D u, 0 ≤ det2D (e.2 - e.1) (p - e.1) := by
    intro u hDet e he
    change triHull2D u ⊆ {p : ℝ × ℝ | 0 ≤ det2D (e.2 - e.1) (p - e.1)}
    dsimp only [triHull2D]
    refine convexHull_min ?_ (hHalfConv (e.2 - e.1) e.1)
    intro z hz
    simp only [pccTriEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hcyc₁ : det2D (u.2.2 - u.2.1) (u.1 - u.2.1) = det2D (u.2.1 - u.1) (u.2.2 - u.1) := by
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hcyc₂ : det2D (u.1 - u.2.2) (u.2.1 - u.2.2) = det2D (u.2.1 - u.1) (u.2.2 - u.1) := by
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hzero₁ : ∀ a b : ℝ × ℝ, det2D a (b - b) = 0 := by
      intro a b; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hzero₂ : ∀ a : ℝ × ℝ, det2D a a = 0 := by
      intro a; simp only [det2D]; ring
    rcases he with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
    · exact le_of_eq (hzero₁ (u.2.1 - u.1) u.1).symm
    · exact le_of_eq (hzero₂ (u.2.1 - u.1)).symm
    · exact le_of_lt hDet
    · change 0 ≤ det2D (u.2.2 - u.2.1) (u.1 - u.2.1); rw [hcyc₁]; exact le_of_lt hDet
    · exact le_of_eq (hzero₁ (u.2.2 - u.2.1) u.2.1).symm
    · exact le_of_eq (hzero₂ (u.2.2 - u.2.1)).symm
    · exact le_of_eq (hzero₂ (u.1 - u.2.2)).symm
    · change 0 ≤ det2D (u.1 - u.2.2) (u.2.1 - u.2.2); rw [hcyc₂]; exact le_of_lt hDet
    · exact le_of_eq (hzero₁ (u.1 - u.2.2) u.2.2).symm
  have hSegZero : ∀ a b v : ℝ × ℝ, v ∈ segment ℝ a b → det2D (b - a) (v - a) = 0 := by
    rintro a b v ⟨α, β, _, _, hαβ, rfl⟩
    have hα_eq : α = 1 - β := by linarith
    rw [hα_eq]
    simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hCramerUniq : ∀ d₁ d₂ p v : ℝ × ℝ,
      det2D d₁ d₂ ≠ 0 → det2D d₁ (p - v) = 0 → det2D d₂ (p - v) = 0 → p = v := by
    intro d₁ d₂ p v hD hz₁ hz₂
    have hc₁ : det2D d₁ d₂ * (p.1 - v.1) =
        d₂.1 * det2D d₁ (p - v) - d₁.1 * det2D d₂ (p - v) := by
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hc₂ : det2D d₁ d₂ * (p.2 - v.2) =
        d₂.2 * det2D d₁ (p - v) - d₁.2 * det2D d₂ (p - v) := by
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    rw [hz₁, hz₂, mul_zero, mul_zero, sub_zero] at hc₁ hc₂
    have hp1 : p.1 - v.1 = 0 := (mul_eq_zero.mp hc₁).resolve_left hD
    have hp2 : p.2 - v.2 = 0 := (mul_eq_zero.mp hc₂).resolve_left hD
    exact Prod.ext (by linarith) (by linarith)
  have hCandSplit : ∀ v ∈ V_cand,
      (v ∈ parabolaPoly M ∧ v ∈ P) ∨
      (∃ e₁ ∈ pccTriEdges u₁, ∃ e₂ ∈ pccTriEdges u₂,
        det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 ∧
        v ∈ P ∧
        v ∈ openSegment ℝ e₁.1 e₁.2 ∧
        v ∈ openSegment ℝ e₂.1 e₂.2) := by
    intro v hv
    dsimp only [V_cand, pccCandVerts] at hv
    have hvRaw := (@List.mem_dedup (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)) v _).mp hv
    rcases List.mem_append.mp hvRaw with hvA | hvB
    · obtain ⟨hv6, hvDec⟩ := List.mem_filter.mp hvA
      have hvP : v ∈ P := @of_decide_eq_true _ (Classical.propDecidable _) hvDec
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv6
      rcases hv6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨hu₁_1, hvP⟩
      · exact Or.inl ⟨hu₁_21, hvP⟩
      · exact Or.inl ⟨hu₁_22, hvP⟩
      · exact Or.inl ⟨hu₂_1, hvP⟩
      · exact Or.inl ⟨hu₂_21, hvP⟩
      · exact Or.inl ⟨hu₂_22, hvP⟩
    · rcases List.mem_flatMap.mp hvB with ⟨e₁, he₁, hvB₂⟩
      rcases List.mem_filterMap.mp hvB₂ with ⟨e₂, he₂, hOpt⟩
      split_ifs at hOpt with hDec
      have hw_eq : pccCramerCross e₁ e₂ = v := Option.some.inj hOpt
      have hProps := @of_decide_eq_true _ (Classical.propDecidable _) hDec
      rcases hProps with ⟨hD_ne, hwP, hw_open₁, hw_open₂⟩
      rw [hw_eq] at hwP hw_open₁ hw_open₂
      exact Or.inr ⟨e₁, he₁, e₂, he₂, hD_ne, hwP, hw_open₁, hw_open₂⟩
  refine ⟨?_, ?_⟩
  · intro w hw hw_not
    rcases hCandSplit w hw with ⟨hw_parab, _⟩ | ⟨e₁, he₁, e₂, he₂, _, hwP, hw_open₁, hw_open₂⟩
    · exact False.elim (hw_not hw_parab)
    · refine ⟨⟨?_, ?_⟩, hSubConv₁ hwP.1⟩
      · exact hSegSubEdges u₁ e₁ he₁ (openSegment_subset_segment ℝ e₁.1 e₁.2 hw_open₁)
      · exact hSegSubEdges u₂ e₂ he₂ (openSegment_subset_segment ℝ e₂.1 e₂.2 hw_open₂)
  · intro v hv
    rcases hCandSplit v hv with ⟨hv_parab, _⟩ | ⟨e₁, he₁, e₂, he₂, hD_ne, _, hv_open₁, hv_open₂⟩
    · have hv_sq : v.1 ^ 2 = v.2 := hParabEq v hv_parab
      refine ⟨-2 * v.1, 1, v.1 ^ 2, ?_⟩
      intro p hp
      have hp_epi : p.1 ^ 2 ≤ p.2 := hEpiP p hp
      have hp_sq_nonneg : 0 ≤ (p.1 - v.1) ^ 2 := sq_nonneg (p.1 - v.1)
      have hid : (-2 * v.1) * p.1 + 1 * p.2 + v.1 ^ 2 = (p.2 - p.1 ^ 2) + (p.1 - v.1) ^ 2 := by
        ring
      refine ⟨by linarith, ?_⟩
      constructor
      · intro hzero
        have hdiff_zero : (p.1 - v.1) ^ 2 = 0 := by linarith
        have hp2_eq : p.2 = p.1 ^ 2 := by linarith
        have hp1_sub : p.1 - v.1 = 0 := sq_eq_zero_iff.mp hdiff_zero
        have hp1 : p.1 = v.1 := by linarith
        have hp2 : p.2 = v.2 := by rw [hp2_eq, hp1, hv_sq]
        exact Prod.ext hp1 hp2
      · rintro rfl
        rw [← hv_sq]
        ring
    · let d₁ : ℝ × ℝ := e₁.2 - e₁.1
      let d₂ : ℝ × ℝ := e₂.2 - e₂.1
      refine ⟨-d₁.2 - d₂.2, d₁.1 + d₂.1, -det2D d₁ e₁.1 - det2D d₂ e₂.1, ?_⟩
      have hsum_id : ∀ q : ℝ × ℝ,
          (-d₁.2 - d₂.2) * q.1 + (d₁.1 + d₂.1) * q.2 + (-det2D d₁ e₁.1 - det2D d₂ e₂.1) =
            det2D d₁ (q - e₁.1) + det2D d₂ (q - e₂.1) := by
        intro q
        simp only [d₁, d₂, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      have hv_z₁ : det2D d₁ (v - e₁.1) = 0 :=
        hSegZero e₁.1 e₁.2 v (openSegment_subset_segment ℝ e₁.1 e₁.2 hv_open₁)
      have hv_z₂ : det2D d₂ (v - e₂.1) = 0 :=
        hSegZero e₂.1 e₂.2 v (openSegment_subset_segment ℝ e₂.1 e₂.2 hv_open₂)
      intro p hp
      have hh₁ : 0 ≤ det2D d₁ (p - e₁.1) := hEdgeNonneg u₁ hDet₁ e₁ he₁ p hp.1
      have hh₂ : 0 ≤ det2D d₂ (p - e₂.1) := hEdgeNonneg u₂ hDet₂ e₂ he₂ p hp.2
      rw [hsum_id p]
      refine ⟨by linarith, ?_⟩
      constructor
      · intro hzero
        have hp_z₁ : det2D d₁ (p - e₁.1) = 0 := by linarith
        have hp_z₂ : det2D d₂ (p - e₂.1) = 0 := by linarith
        have hsub₁ : det2D d₁ (p - v) = det2D d₁ (p - e₁.1) - det2D d₁ (v - e₁.1) := by
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        have hsub₂ : det2D d₂ (p - v) = det2D d₂ (p - e₂.1) - det2D d₂ (v - e₂.1) := by
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        rw [hp_z₁, hv_z₁, sub_zero] at hsub₁
        rw [hp_z₂, hv_z₂, sub_zero] at hsub₂
        exact hCramerUniq d₁ d₂ p v hD_ne hsub₁ hsub₂
      · rintro rfl
        rw [hv_z₁, hv_z₂, add_zero]


theorem strict_extreme_pts_polar_sort_ccw_and_cones (V : List (ℝ × ℝ))
    (hLen : 3 ≤ V.length)
    (hNodup : V.Nodup)
    (hSupp : ∀ v ∈ V, ∃ a b c : ℝ,
      ∀ p ∈ convexHull ℝ {u : ℝ × ℝ | u ∈ V},
        0 ≤ a * p.1 + b * p.2 + c ∧ (a * p.1 + b * p.2 + c = 0 ↔ p = v)) :
    let c₀ := pccCentroid V
    let W := pccPolarSort V
    let r := W.length
    W.Perm V ∧
    StrictConvexCCW W ∧
    (∀ j : Fin r,
      0 < det2D (W[j.val]'j.isLt - c₀)
        (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀)) ∧
    (∀ z : ℝ × ℝ, ∃ j : Fin r, ∃ α β : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧
      z = α • (W[j.val]'j.isLt - c₀) +
          β • (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀)) ∧
    (∀ i j : Fin r, ∀ α_i β_i α_j β_j : ℝ,
      0 < α_i → 0 < β_i → 0 ≤ α_j → 0 ≤ β_j →
      α_i • (W[i.val]'i.isLt - c₀) +
        β_i • (W[(i.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - c₀) =
      α_j • (W[j.val]'j.isLt - c₀) +
        β_j • (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀) →
      i = j) ∧
    (∀ i j : Fin r, ∀ s t : ℝ,
      0 < s → 0 < t →
      s • (W[i.val]'i.isLt - c₀) = t • (W[j.val]'j.isLt - c₀) →
      i = j) :=
by
  let c₀ : ℝ × ℝ := pccCentroid V
  let W : List (ℝ × ℝ) := pccPolarSort V
  let r : ℕ := W.length
  change W.Perm V ∧
    StrictConvexCCW W ∧
    (∀ j : Fin r,
      0 < det2D (W[j.val]'j.isLt - c₀)
        (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀)) ∧
    (∀ z : ℝ × ℝ, ∃ j : Fin r, ∃ α β : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧
      z = α • (W[j.val]'j.isLt - c₀) +
          β • (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀)) ∧
    (∀ i j : Fin r, ∀ α_i β_i α_j β_j : ℝ,
      0 < α_i → 0 < β_i → 0 ≤ α_j → 0 ≤ β_j →
      α_i • (W[i.val]'i.isLt - c₀) +
        β_i • (W[(i.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - c₀) =
      α_j • (W[j.val]'j.isLt - c₀) +
        β_j • (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀) →
      i = j) ∧
    (∀ i j : Fin r, ∀ s t : ℝ,
      0 < s → 0 < t →
      s • (W[i.val]'i.isLt - c₀) = t • (W[j.val]'j.isLt - c₀) →
      i = j)

  
  
  
  have hDetSwap : ∀ x y : ℝ × ℝ, det2D y x = -det2D x y := by
    intro x y; dsimp only [det2D]; ring

  have hDetSelf : ∀ x : ℝ × ℝ, det2D x x = 0 := by
    intro x; dsimp only [det2D]; ring

  have hDetNegL : ∀ x y : ℝ × ℝ, det2D (-x) y = -det2D x y := by
    intro x y; dsimp only [det2D]; simp only [Prod.fst_neg, Prod.snd_neg]; ring

  have hDetNegR : ∀ x y : ℝ × ℝ, det2D x (-y) = -det2D x y := by
    intro x y; dsimp only [det2D]; simp only [Prod.fst_neg, Prod.snd_neg]; ring

  have hDetNegNeg : ∀ x y : ℝ × ℝ, det2D (-x) (-y) = det2D x y := by
    intro x y; dsimp only [det2D]; simp only [Prod.fst_neg, Prod.snd_neg]; ring

  have hDet3Id : ∀ u v w : ℝ × ℝ,
      v.2 * det2D u w = u.2 * det2D v w + w.2 * det2D u v := by
    intro u v w; dsimp only [det2D]; ring

  have hUpSndNonneg : ∀ {d : ℝ × ℝ}, pccIsUpper d → 0 ≤ d.2 := by
    rintro d (h | ⟨h, _⟩) <;> linarith

  have hUpNeZero : ∀ {d : ℝ × ℝ}, pccIsUpper d → d ≠ (0, 0) := by
    rintro d (h | ⟨_, h⟩) h0
    · rw [h0] at h; norm_num at h
    · rw [h0] at h; norm_num at h

  have hUpTrichotomy : ∀ d : ℝ × ℝ, d = (0, 0) ∨ pccIsUpper d ∨ pccIsUpper (-d) := by
    intro d
    rcases lt_trichotomy 0 d.2 with hd2 | hd2 | hd2
    · exact Or.inr (Or.inl (Or.inl hd2))
    · rcases lt_trichotomy 0 d.1 with hd1 | hd1 | hd1
      · exact Or.inr (Or.inl (Or.inr ⟨hd2.symm, hd1⟩))
      · exact Or.inl (Prod.ext hd1.symm hd2.symm)
      · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
        · simp only [Prod.snd_neg]; linarith
        · simp only [Prod.fst_neg]; linarith
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp only [Prod.snd_neg]; linarith

  have hUpNotBoth : ∀ {d : ℝ × ℝ}, pccIsUpper d → pccIsUpper (-d) → False := by
    rintro d (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩) <;>
      simp only [Prod.fst_neg, Prod.snd_neg] at * <;> linarith

  have hUpComb : ∀ {u v : ℝ × ℝ} {α β : ℝ},
      pccIsUpper u → pccIsUpper v → 0 ≤ α → 0 ≤ β → 0 < α + β →
      pccIsUpper (α • u + β • v) := by
    intro u v α β hu hv hα hβ hαβ
    have hu2 : 0 ≤ u.2 := hUpSndNonneg hu
    have hv2 : 0 ≤ v.2 := hUpSndNonneg hv
    have hz2 : 0 ≤ (α • u + β • v).2 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact add_nonneg (mul_nonneg hα hu2) (mul_nonneg hβ hv2)
    rcases lt_or_eq_of_le hz2 with hpos | hzero
    · exact Or.inl hpos
    · refine Or.inr ⟨hzero.symm, ?_⟩
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hzero
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hαu2 : α * u.2 = 0 := by nlinarith [mul_nonneg hα hu2, mul_nonneg hβ hv2]
      have hβv2 : β * v.2 = 0 := by nlinarith [mul_nonneg hα hu2, mul_nonneg hβ hv2]
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ_pos : 0 < β := by linarith
        have hv2_0 : v.2 = 0 := (mul_eq_zero.mp hβv2).resolve_left hβ_pos.ne'
        have hv1_pos : 0 < v.1 := by rcases hv with h | ⟨_, h⟩ <;> linarith
        nlinarith
      · have hu2_0 : u.2 = 0 := (mul_eq_zero.mp hαu2).resolve_left hα_pos.ne'
        have hu1_pos : 0 < u.1 := by rcases hu with h | ⟨_, h⟩ <;> linarith
        rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · nlinarith
        · have hv2_0 : v.2 = 0 := (mul_eq_zero.mp hβv2).resolve_left hβ_pos.ne'
          have hv1_pos : 0 < v.1 := by rcases hv with h | ⟨_, h⟩ <;> linarith
          nlinarith

  have hSndZeroBack : ∀ {a b : ℝ × ℝ},
      pccIsUpper a → pccIsUpper b → 0 ≤ det2D a b → b.2 = 0 →
      a.2 = 0 ∧ det2D a b = 0 := by
    intro a b ha hb hab hb2
    have ha2 : 0 ≤ a.2 := hUpSndNonneg ha
    have hb1 : 0 < b.1 := by rcases hb with h | ⟨_, h⟩ <;> linarith
    have hd : det2D a b = -a.2 * b.1 := by dsimp only [det2D]; rw [hb2]; ring
    have ha2_0 : a.2 = 0 := by nlinarith
    exact ⟨ha2_0, by rw [hd, ha2_0]; ring⟩

  have hUpWeakTrans : ∀ {u v w : ℝ × ℝ},
      pccIsUpper u → pccIsUpper v → pccIsUpper w →
      0 ≤ det2D u v → 0 ≤ det2D v w → 0 ≤ det2D u w := by
    intro u v w hu hv hw huv hvw
    have hu2 : 0 ≤ u.2 := hUpSndNonneg hu
    have hw2 : 0 ≤ w.2 := hUpSndNonneg hw
    rcases hv with hv2_pos | ⟨hv2_0, _⟩
    · have hid := hDet3Id u v w
      have hrhs : 0 ≤ u.2 * det2D v w + w.2 * det2D u v :=
        add_nonneg (mul_nonneg hu2 hvw) (mul_nonneg hw2 huv)
      nlinarith
    · have hu2_0 : u.2 = 0 := (hSndZeroBack hu (Or.inr ⟨hv2_0, ‹_›⟩) huv hv2_0).1
      have hu1_pos : 0 < u.1 := by rcases hu with h | ⟨_, h⟩ <;> linarith
      dsimp only [det2D]
      rw [hu2_0]
      nlinarith

  have hUpStrictTrans : ∀ {u v w : ℝ × ℝ},
      pccIsUpper u → pccIsUpper v → pccIsUpper w →
      0 ≤ det2D u v → 0 ≤ det2D v w → (0 < det2D u v ∨ 0 < det2D v w) →
      0 < det2D u w := by
    intro u v w hu hv hw huv hvw hstrict
    have hw2_pos : 0 < w.2 := by
      rcases lt_or_eq_of_le (hUpSndNonneg hw) with hpos | hw2_0
      · exact hpos
      · exfalso
        obtain ⟨hv2_0, hvw_0⟩ := hSndZeroBack hv hw hvw hw2_0.symm
        obtain ⟨_, huv_0⟩ := hSndZeroBack hu hv huv hv2_0
        rcases hstrict with h | h <;> linarith
    rcases hu with hu2_pos | ⟨hu2_0, hu1_pos⟩
    · have hv2_pos : 0 < v.2 := by
        rcases lt_or_eq_of_le (hUpSndNonneg hv) with hpos | hv2_0
        · exact hpos
        · exfalso
          have := (hSndZeroBack (Or.inl hu2_pos) hv huv hv2_0.symm).1
          linarith
      have hid := hDet3Id u v w
      rcases hstrict with huv_pos | hvw_pos
      · have hrhs : 0 < u.2 * det2D v w + w.2 * det2D u v := by
          nlinarith [mul_nonneg hu2_pos.le hvw, mul_pos hw2_pos huv_pos]
        nlinarith
      · have hrhs : 0 < u.2 * det2D v w + w.2 * det2D u v := by
          nlinarith [mul_pos hu2_pos hvw_pos, mul_nonneg hw2_pos.le huv]
        nlinarith
    · dsimp only [det2D]
      rw [hu2_0]
      nlinarith

  have hUpZeroDet : ∀ {u v : ℝ × ℝ},
      pccIsUpper u → pccIsUpper v → det2D u v = 0 →
      ∃ t : ℝ, 0 < t ∧ v = t • u := by
    intro u v hu hv h0
    dsimp only [det2D] at h0
    rcases hu with hu2_pos | ⟨hu2_0, hu1_pos⟩
    · have hv2_pos : 0 < v.2 := by
        rcases lt_or_eq_of_le (hUpSndNonneg hv) with hpos | hv2_0
        · exact hpos
        · exfalso
          have := (hSndZeroBack (Or.inl hu2_pos) hv (by dsimp only [det2D]; linarith) hv2_0.symm).1
          linarith
      refine ⟨v.2 / u.2, div_pos hv2_pos hu2_pos, ?_⟩
      ext
      · simp only [Prod.smul_fst, smul_eq_mul]
        field_simp [hu2_pos.ne']
        linarith
      · simp only [Prod.smul_snd, smul_eq_mul]
        exact (div_mul_cancel₀ v.2 hu2_pos.ne').symm
    · rw [hu2_0] at h0
      have hv2_0 : v.2 = 0 := by nlinarith
      have hv1_pos : 0 < v.1 := by rcases hv with h | ⟨_, h⟩ <;> linarith
      refine ⟨v.1 / u.1, div_pos hv1_pos hu1_pos, ?_⟩
      ext
      · simp only [Prod.smul_fst, smul_eq_mul]
        exact (div_mul_cancel₀ v.1 hu1_pos.ne').symm
      · simp only [Prod.smul_snd, smul_eq_mul, hu2_0, hv2_0, mul_zero]

  
  
  
  let n : ℕ := V.length
  let P₀ : Set (ℝ × ℝ) := convexHull ℝ {u : ℝ × ℝ | u ∈ V}
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_rpos.ne'
  have hn_inv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_rpos
  have hn_inv_nonneg : 0 ≤ (n : ℝ)⁻¹ := hn_inv_pos.le

  have hSumInv : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_ne]

  have hCentSum : c₀ = ∑ i : Fin n, (n : ℝ)⁻¹ • (V[i.val]'i.isLt) := by
    change ((n : ℝ))⁻¹ • V.sum = _
    rw [← Fin.sum_univ_getElem V, Finset.smul_sum]

  have hMemP₀ : ∀ {v : ℝ × ℝ}, v ∈ V → v ∈ P₀ :=
    fun hv => subset_convexHull ℝ {u : ℝ × ℝ | u ∈ V} hv

  have hc₀_in_P₀ : c₀ ∈ P₀ := by
    rw [hCentSum]
    exact (convex_convexHull ℝ {u : ℝ × ℝ | u ∈ V}).sum_mem
      (fun _ _ => hn_inv_nonneg) hSumInv (fun i _ => hMemP₀ (List.getElem_mem i.isLt))

  have hExt3 : ∀ {v x y z : ℝ × ℝ} {α β γ : ℝ},
      v ∈ V → x ∈ P₀ → y ∈ P₀ → z ∈ P₀ →
      0 < α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      v = α • x + β • y + γ • z → x = v := by
    intro v x y z α β γ hv hx hy hz hα hβ hγ hsum hcomb
    obtain ⟨a, b, c, hℓ⟩ := hSupp v hv
    have hℓv : a * v.1 + b * v.2 + c = 0 := (hℓ v (hMemP₀ hv)).2.mpr rfl
    have hℓx : 0 ≤ a * x.1 + b * x.2 + c := (hℓ x hx).1
    have hℓy : 0 ≤ a * y.1 + b * y.2 + c := (hℓ y hy).1
    have hℓz : 0 ≤ a * z.1 + b * z.2 + c := (hℓ z hz).1
    have hv1 : v.1 = α * x.1 + β * y.1 + γ * z.1 := by
      have := congrArg Prod.fst hcomb
      simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using this
    have hv2 : v.2 = α * x.2 + β * y.2 + γ * z.2 := by
      have := congrArg Prod.snd hcomb
      simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using this
    have hlin : α * (a * x.1 + b * x.2 + c) + β * (a * y.1 + b * y.2 + c) +
        γ * (a * z.1 + b * z.2 + c) = 0 := by
      calc α * (a * x.1 + b * x.2 + c) + β * (a * y.1 + b * y.2 + c) +
             γ * (a * z.1 + b * z.2 + c)
          = a * (α * x.1 + β * y.1 + γ * z.1) + b * (α * x.2 + β * y.2 + γ * z.2) +
              (α + β + γ) * c := by ring
        _ = a * v.1 + b * v.2 + c := by rw [← hv1, ← hv2, hsum, one_mul]
        _ = 0 := hℓv
    have hx0 : a * x.1 + b * x.2 + c = 0 := by
      nlinarith [mul_nonneg hβ hℓy, mul_nonneg hγ hℓz]
    exact (hℓ x hx).2.mp hx0

  have hNeCent : ∀ v ∈ V, v ≠ c₀ := by
    intro v hv heq
    obtain ⟨a, b, c, hℓ⟩ := hSupp v hv
    have hℓv : a * v.1 + b * v.2 + c = 0 := (hℓ v (hMemP₀ hv)).2.mpr rfl
    have hc1 : c₀.1 = ∑ i : Fin n, (n : ℝ)⁻¹ * (V[i.val]'i.isLt).1 := by
      rw [hCentSum, Prod.fst_sum]
      simp only [Prod.smul_fst, smul_eq_mul]
    have hc2 : c₀.2 = ∑ i : Fin n, (n : ℝ)⁻¹ * (V[i.val]'i.isLt).2 := by
      rw [hCentSum, Prod.snd_sum]
      simp only [Prod.smul_snd, smul_eq_mul]
    have hℓc₀_eq : a * c₀.1 + b * c₀.2 + c =
        ∑ i : Fin n, (n : ℝ)⁻¹ * (a * (V[i.val]'i.isLt).1 + b * (V[i.val]'i.isLt).2 + c) := by
      have hsplit : ∑ i : Fin n, (n : ℝ)⁻¹ * (a * (V[i.val]'i.isLt).1 + b * (V[i.val]'i.isLt).2 + c) =
          a * (∑ i : Fin n, (n : ℝ)⁻¹ * (V[i.val]'i.isLt).1) +
          b * (∑ i : Fin n, (n : ℝ)⁻¹ * (V[i.val]'i.isLt).2) +
          (∑ _i : Fin n, (n : ℝ)⁻¹) * c := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsplit, ← hc1, ← hc2, hSumInv, one_mul]
    have h01_ne : V[0]'(by omega) ≠ V[1]'(by omega) := by
      intro h01
      have hidx := (hNodup.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h01
      omega
    have hex_ne : ∃ i : Fin n, V[i.val]'i.isLt ≠ v := by
      by_cases h0v : V[0]'(by omega) = v
      · exact ⟨⟨1, by omega⟩, fun h1v => h01_ne (h0v.trans h1v.symm)⟩
      · exact ⟨⟨0, by omega⟩, h0v⟩
    obtain ⟨i₀, hi₀_ne⟩ := hex_ne
    have hpos_i₀ : 0 < (n : ℝ)⁻¹ * (a * (V[i₀.val]'i₀.isLt).1 + b * (V[i₀.val]'i₀.isLt).2 + c) := by
      have hmem_i₀ : V[i₀.val]'i₀.isLt ∈ P₀ := hMemP₀ (List.getElem_mem i₀.isLt)
      have hge := (hℓ _ hmem_i₀).1
      have hne0 : a * (V[i₀.val]'i₀.isLt).1 + b * (V[i₀.val]'i₀.isLt).2 + c ≠ 0 :=
        fun hz => hi₀_ne ((hℓ _ hmem_i₀).2.mp hz)
      exact mul_pos hn_inv_pos (lt_of_le_of_ne hge (Ne.symm hne0))
    have hnonneg_all : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (n : ℝ)⁻¹ * (a * (V[i.val]'i.isLt).1 + b * (V[i.val]'i.isLt).2 + c) :=
      fun i _ => mul_nonneg hn_inv_nonneg (hℓ _ (hMemP₀ (List.getElem_mem i.isLt))).1
    have hℓc₀_pos : 0 < a * c₀.1 + b * c₀.2 + c := by
      rw [hℓc₀_eq]
      exact Finset.sum_pos' hnonneg_all ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
    rw [heq] at hℓv
    linarith

  have hRaySep : ∀ u ∈ V, ∀ v ∈ V, ∀ s t : ℝ,
      0 < s → 0 < t → s • (u - c₀) = t • (v - c₀) → u = v := by
    intro u hu v hv s t hs ht hst_eq
    have h1 : s * (u.1 - c₀.1) = t * (v.1 - c₀.1) := by
      have := congrArg Prod.fst hst_eq
      simpa only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul] using this
    have h2 : s * (u.2 - c₀.2) = t * (v.2 - c₀.2) := by
      have := congrArg Prod.snd hst_eq
      simpa only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul] using this
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exfalso
      let lam : ℝ := s / t
      have hlam_pos : 0 < lam := div_pos hs ht
      have hlam_lt1 : lam < 1 := (div_lt_one ht).mpr hlt
      have hv_comb : v = (1 - lam) • c₀ + lam • u + (0 : ℝ) • c₀ := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          lam] <;> field_simp [ht.ne'] <;> linarith
      exact hNeCent v hv (hExt3 hv hc₀_in_P₀ (hMemP₀ hu) hc₀_in_P₀
        (by linarith) hlam_pos.le le_rfl (by ring) hv_comb).symm
    · have hu1 : u.1 - c₀.1 = v.1 - c₀.1 := mul_left_cancel₀ hs.ne' h1
      have hu2 : u.2 - c₀.2 = v.2 - c₀.2 := mul_left_cancel₀ hs.ne' h2
      exact Prod.ext (by linarith) (by linarith)
    · exfalso
      let mu : ℝ := t / s
      have hmu_pos : 0 < mu := div_pos ht hs
      have hmu_lt1 : mu < 1 := (div_lt_one hs).mpr hgt
      have hu_comb : u = (1 - mu) • c₀ + mu • v + (0 : ℝ) • c₀ := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          mu] <;> field_simp [hs.ne'] <;> linarith
      exact hNeCent u hu (hExt3 hu hc₀_in_P₀ (hMemP₀ hv) hc₀_in_P₀
        (by linarith) hmu_pos.le le_rfl (by ring) hu_comb).symm

  have hTriNeZero : ∀ {x y z : ℝ × ℝ},
      x ∈ V → y ∈ V → z ∈ V → x ≠ y → y ≠ z → x ≠ z →
      det2D (y - x) (z - x) ≠ 0 := by
    intro x y z hx hy hz hxy hyz hxz hdet0
    dsimp only [det2D] at hdet0
    simp only [Prod.fst_sub, Prod.snd_sub] at hdet0
    have hex_lam : ∃ lam : ℝ, z = (1 - lam) • x + lam • y := by
      by_cases hdx : y.1 - x.1 ≠ 0
      · refine ⟨(z.1 - x.1) / (y.1 - x.1), ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · field_simp [hdx]; ring
        · field_simp [hdx]; linarith
      · have hdx0 : y.1 - x.1 = 0 := not_ne_iff.mp hdx
        have hdy : y.2 - x.2 ≠ 0 := by
          intro hdy0
          exact hxy (Prod.ext (by linarith) (by linarith))
        have hzx : z.1 - x.1 = 0 := by
          rw [hdx0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet0
          exact hdet0.resolve_left hdy
        refine ⟨(z.2 - x.2) / (y.2 - x.2), ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · have hyx1 : y.1 = x.1 := by linarith
          rw [hyx1]; linarith
        · field_simp [hdy]; ring
    obtain ⟨lam, hz_eq⟩ := hex_lam
    have hz1 : z.1 = (1 - lam) * x.1 + lam * y.1 := by
      have := congrArg Prod.fst hz_eq
      simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using this
    have hz2 : z.2 = (1 - lam) * x.2 + lam * y.2 := by
      have := congrArg Prod.snd hz_eq
      simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using this
    rcases le_or_gt lam 0 with hlam_le0 | hlam_pos
    · have h1lam_pos : 0 < 1 - lam := by linarith
      let θ : ℝ := (1 - lam)⁻¹
      have hθ_pos : 0 < θ := inv_pos.mpr h1lam_pos
      have h1θ_nonneg : 0 ≤ 1 - θ := by
        change 0 ≤ 1 - (1 - lam)⁻¹
        rw [sub_nonneg, inv_le_one₀ h1lam_pos]
        linarith
      have hx_comb : x = θ • z + (1 - θ) • y + (0 : ℝ) • y := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          θ, hz1, hz2] <;> field_simp [h1lam_pos.ne'] <;> ring
      exact hxz (hExt3 hx (hMemP₀ hz) (hMemP₀ hy) (hMemP₀ hy)
        hθ_pos h1θ_nonneg le_rfl (by ring) hx_comb).symm
    · rcases lt_trichotomy lam 1 with hlam_lt1 | rfl | hlam_gt1
      · have hz_comb : z = (1 - lam) • x + lam • y + (0 : ℝ) • y := by
          rw [hz_eq]; simp
        exact hxz (hExt3 hz (hMemP₀ hx) (hMemP₀ hy) (hMemP₀ hy)
          (by linarith) hlam_pos.le le_rfl (by ring) hz_comb)
      · refine hyz (Prod.ext ?_ ?_).symm
        · linarith
        · linarith
      · let mu : ℝ := lam⁻¹
        have hmu_pos : 0 < mu := inv_pos.mpr hlam_pos
        have h1mu_pos : 0 < 1 - mu := by
          change 0 < 1 - lam⁻¹
          rw [sub_pos, inv_lt_one₀ hlam_pos]
          exact hlam_gt1
        have hy_comb : y = (1 - mu) • x + mu • z + (0 : ℝ) • z := by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            mu, hz1, hz2] <;> field_simp [hlam_pos.ne'] <;> ring
        exact hxy (hExt3 hy (hMemP₀ hx) (hMemP₀ hz) (hMemP₀ hz)
          h1mu_pos hmu_pos.le le_rfl (by ring) hy_comb)

  have hNonCol : ∀ d : ℝ × ℝ, d ≠ (0, 0) → ∃ v ∈ V, det2D d (v - c₀) ≠ 0 := by
    intro d hd
    by_contra! hAll0
    let v₀ : ℝ × ℝ := V[0]'(by omega)
    let v₁ : ℝ × ℝ := V[1]'(by omega)
    let v₂ : ℝ × ℝ := V[2]'(by omega)
    have hv₀_mem : v₀ ∈ V := List.getElem_mem (by omega)
    have hv₁_mem : v₁ ∈ V := List.getElem_mem (by omega)
    have hv₂_mem : v₂ ∈ V := List.getElem_mem (by omega)
    have h01 : v₀ ≠ v₁ := fun h => by
      have := (hNodup.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h; omega
    have h12 : v₁ ≠ v₂ := fun h => by
      have := (hNodup.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h; omega
    have h02 : v₀ ≠ v₂ := fun h => by
      have := (hNodup.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h; omega
    have hΔ012 : det2D (v₁ - v₀) (v₂ - v₀) ≠ 0 :=
      hTriNeZero hv₀_mem hv₁_mem hv₂_mem h01 h12 h02
    have hz0 := hAll0 v₀ hv₀_mem
    have hz1 := hAll0 v₁ hv₁_mem
    have hz2 := hAll0 v₂ hv₂_mem
    have hE1 : det2D d (v₁ - v₀) = 0 := by
      have : det2D d (v₁ - v₀) = det2D d (v₁ - c₀) - det2D d (v₀ - c₀) := by
        dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, hz1, hz0, sub_zero]
    have hE2 : det2D d (v₂ - v₀) = 0 := by
      have : det2D d (v₂ - v₀) = det2D d (v₂ - c₀) - det2D d (v₀ - c₀) := by
        dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, hz2, hz0, sub_zero]
    have hd1 : det2D (v₁ - v₀) (v₂ - v₀) * d.1 = 0 := by
      calc det2D (v₁ - v₀) (v₂ - v₀) * d.1
          = (v₁.1 - v₀.1) * det2D d (v₂ - v₀) - (v₂.1 - v₀.1) * det2D d (v₁ - v₀) := by
              dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        _ = 0 := by rw [hE1, hE2]; ring
    have hd2 : det2D (v₁ - v₀) (v₂ - v₀) * d.2 = 0 := by
      calc det2D (v₁ - v₀) (v₂ - v₀) * d.2
          = (v₁.2 - v₀.2) * det2D d (v₂ - v₀) - (v₂.2 - v₀.2) * det2D d (v₁ - v₀) := by
              dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        _ = 0 := by rw [hE1, hE2]; ring
    exact hd (Prod.ext ((mul_eq_zero.mp hd1).resolve_left hΔ012)
                       ((mul_eq_zero.mp hd2).resolve_left hΔ012))

  have hTwoPos : ∀ {u v w : ℝ × ℝ},
      u ∈ V → v ∈ V → w ∈ V →
      0 < det2D (u - c₀) (v - c₀) →
      0 < det2D (v - c₀) (w - c₀) →
      0 < det2D (u - c₀) (w - c₀) →
      0 < det2D (v - u) (w - u) := by
    intro u v w hu hv hw huv hvw huw
    let a : ℝ := det2D (v - c₀) (w - c₀) / det2D (u - c₀) (w - c₀)
    let b : ℝ := det2D (u - c₀) (v - c₀) / det2D (u - c₀) (w - c₀)
    have ha_pos : 0 < a := div_pos hvw huw
    have hb_pos : 0 < b := div_pos huv huw
    have haΔ : a * det2D (u - c₀) (w - c₀) = det2D (v - c₀) (w - c₀) :=
      div_mul_cancel₀ _ huw.ne'
    have hbΔ : b * det2D (u - c₀) (w - c₀) = det2D (u - c₀) (v - c₀) :=
      div_mul_cancel₀ _ huw.ne'
    have hv_eq : v = a • u + b • w + (1 - a - b) • c₀ := by
      ext
      · apply mul_right_cancel₀ huw.ne'
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc v.1 * det2D (u - c₀) (w - c₀)
            = det2D (v - c₀) (w - c₀) * u.1 + det2D (u - c₀) (v - c₀) * w.1 +
                (det2D (u - c₀) (w - c₀) - det2D (v - c₀) (w - c₀) - det2D (u - c₀) (v - c₀)) * c₀.1 := by
                  dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
          _ = (a * det2D (u - c₀) (w - c₀)) * u.1 + (b * det2D (u - c₀) (w - c₀)) * w.1 +
                (det2D (u - c₀) (w - c₀) - a * det2D (u - c₀) (w - c₀) - b * det2D (u - c₀) (w - c₀)) * c₀.1 := by
                  rw [haΔ, hbΔ]
          _ = (a * u.1 + b * w.1 + (1 - a - b) * c₀.1) * det2D (u - c₀) (w - c₀) := by ring
      · apply mul_right_cancel₀ huw.ne'
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc v.2 * det2D (u - c₀) (w - c₀)
            = det2D (v - c₀) (w - c₀) * u.2 + det2D (u - c₀) (v - c₀) * w.2 +
                (det2D (u - c₀) (w - c₀) - det2D (v - c₀) (w - c₀) - det2D (u - c₀) (v - c₀)) * c₀.2 := by
                  dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
          _ = (a * det2D (u - c₀) (w - c₀)) * u.2 + (b * det2D (u - c₀) (w - c₀)) * w.2 +
                (det2D (u - c₀) (w - c₀) - a * det2D (u - c₀) (w - c₀) - b * det2D (u - c₀) (w - c₀)) * c₀.2 := by
                  rw [haΔ, hbΔ]
          _ = (a * u.2 + b * w.2 + (1 - a - b) * c₀.2) * det2D (u - c₀) (w - c₀) := by ring
    have hab_gt1 : 1 < a + b := by
      by_contra hle
      have hle' : a + b ≤ 1 := le_of_not_gt hle
      have huv_eq : u = v :=
        hExt3 hv (hMemP₀ hu) (hMemP₀ hw) hc₀_in_P₀ ha_pos hb_pos.le (by linarith) (by ring) hv_eq
      rw [huv_eq, hDetSelf] at huv
      linarith
    have hsum_det : (a + b) * det2D (u - c₀) (w - c₀) =
        det2D (v - c₀) (w - c₀) + det2D (u - c₀) (v - c₀) := by
      dsimp only [a, b]
      field_simp [huw.ne']
    have hgt : det2D (u - c₀) (w - c₀) < det2D (v - c₀) (w - c₀) + det2D (u - c₀) (v - c₀) := by
      nlinarith
    have hshift : det2D (v - u) (w - u) =
        det2D (u - c₀) (v - c₀) + det2D (v - c₀) (w - c₀) - det2D (u - c₀) (w - c₀) := by
      dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    linarith

  
  
  
  have hDecTrue : ∀ {P : Prop} (inst : Decidable P), @decide P inst = true ↔ P := by
    intro P inst
    cases inst with
    | isFalse hn => simp [decide, hn]
    | isTrue hp => simp [decide, hp]

  have hDecFalse : ∀ {P : Prop} (inst : Decidable P), @decide P inst = false ↔ ¬ P := by
    intro P inst
    cases inst with
    | isFalse hn => simp [decide, hn]
    | isTrue hp => simp [decide, hp]

  have hRepU_up : ∀ x : ℝ × ℝ, pccIsUpper (pccRayRepU c₀ x) := by
    intro x
    unfold pccRayRepU
    split_ifs with h
    · exact (hDecTrue _).mp h
    · exact Or.inr ⟨rfl, zero_lt_one⟩

  have hRepL_up : ∀ x : ℝ × ℝ, pccIsUpper (-(pccRayRepL c₀ x)) := by
    intro x
    unfold pccRayRepL
    split_ifs with h
    · obtain ⟨hnotU_b, hne⟩ := (hDecTrue _).mp h
      have hfalse : pccIsUpperBool c₀ x = false := by
        cases hb : pccIsUpperBool c₀ x
        · rfl
        · rw [hb] at hnotU_b; contradiction
      have hnotU : ¬ pccIsUpper (x - c₀) := (hDecFalse _).mp hfalse
      have hsub_ne : x - c₀ ≠ (0, 0) := fun hz =>
        hne (Prod.ext (by have := congrArg Prod.fst hz; simp at this; linarith)
                      (by have := congrArg Prod.snd hz; simp at this; linarith))
      rcases hUpTrichotomy (x - c₀) with hz | hU | hL
      · exact absurd hz hsub_ne
      · exact absurd hU hnotU
      · exact hL
    · exact Or.inr ⟨by simp, by simp⟩

  let decU : DecidableRel (pccLeRayU c₀) := fun _ _ => Classical.propDecidable _
  let decL : DecidableRel (pccLeRayL c₀) := fun _ _ => Classical.propDecidable _

  have hTotU : Std.Total (pccLeRayU c₀) := ⟨fun a b => by
    unfold pccLeRayU
    rcases le_total 0 (det2D (pccRayRepU c₀ a) (pccRayRepU c₀ b)) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [hDetSwap]
      linarith⟩

  have hTransU : IsTrans (ℝ × ℝ) (pccLeRayU c₀) := ⟨fun a b c hab hbc =>
    hUpWeakTrans (hRepU_up a) (hRepU_up b) (hRepU_up c) hab hbc⟩

  have hTotL : Std.Total (pccLeRayL c₀) := ⟨fun a b => by
    unfold pccLeRayL
    rcases le_total 0 (det2D (pccRayRepL c₀ a) (pccRayRepL c₀ b)) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [hDetSwap]
      linarith⟩

  have hTransL : IsTrans (ℝ × ℝ) (pccLeRayL c₀) := ⟨fun a b c hab hbc => by
    unfold pccLeRayL at hab hbc ⊢
    rw [← hDetNegNeg] at hab hbc ⊢
    exact hUpWeakTrans (hRepL_up a) (hRepL_up b) (hRepL_up c) hab hbc⟩

  let U : List (ℝ × ℝ) := V.filter (pccIsUpperBool c₀)
  let L : List (ℝ × ℝ) := V.filter (fun v => !pccIsUpperBool c₀ v)
  let U_s : List (ℝ × ℝ) := @List.insertionSort (ℝ × ℝ) (pccLeRayU c₀) decU U
  let L_s : List (ℝ × ℝ) := @List.insertionSort (ℝ × ℝ) (pccLeRayL c₀) decL L

  have hW_eq : W = U_s ++ L_s := rfl

  have hPermU : U_s.Perm U := @List.perm_insertionSort (ℝ × ℝ) (pccLeRayU c₀) decU U
  have hPermL : L_s.Perm L := @List.perm_insertionSort (ℝ × ℝ) (pccLeRayL c₀) decL L
  have hPerm : W.Perm V :=
    (hPermU.append hPermL).trans (List.filter_append_perm (pccIsUpperBool c₀) V)

  have hr_eq_n : r = n := hPerm.length_eq
  have hr_ge3 : 3 ≤ r := by omega
  have hr_pos : 0 < r := by omega
  have hWNodup : W.Nodup := hPerm.nodup_iff.mpr hNodup
  have hNodupU : U_s.Nodup := hPermU.nodup_iff.mpr (hNodup.filter _)
  have hNodupL : L_s.Nodup := hPermL.nodup_iff.mpr (hNodup.filter _)

  have hMemU : ∀ {a : ℝ × ℝ}, a ∈ U_s →
      a ∈ V ∧ pccIsUpper (a - c₀) ∧ pccRayRepU c₀ a = a - c₀ := by
    intro a ha
    have haU : a ∈ U := hPermU.mem_iff.mp ha
    obtain ⟨haV, haBool⟩ := List.mem_filter.mp haU
    refine ⟨haV, (hDecTrue _).mp haBool, ?_⟩
    simp only [pccRayRepU, haBool, ↓reduceIte]

  have hMemL : ∀ {b : ℝ × ℝ}, b ∈ L_s →
      b ∈ V ∧ pccIsUpper (-(b - c₀)) ∧ pccRayRepL c₀ b = b - c₀ := by
    intro b hb
    have hbL : b ∈ L := hPermL.mem_iff.mp hb
    obtain ⟨hbV, hbBool⟩ := List.mem_filter.mp hbL
    have hb_ne : b ≠ c₀ := hNeCent b hbV
    have hcond : @decide (!pccIsUpperBool c₀ b = true ∧ b ≠ c₀) (Classical.propDecidable _) = true :=
      (hDecTrue _).mpr ⟨hbBool, hb_ne⟩
    have hrep : pccRayRepL c₀ b = b - c₀ := by
      simp only [pccRayRepL, hcond, ↓reduceIte]
    refine ⟨hbV, ?_, hrep⟩
    rw [← hrep]
    exact hRepL_up b

  have hPairWeakU : List.Pairwise (pccLeRayU c₀) U_s :=
    @List.pairwise_insertionSort (ℝ × ℝ) (pccLeRayU c₀) decU hTotU hTransU U

  have hPairWeakL : List.Pairwise (pccLeRayL c₀) L_s :=
    @List.pairwise_insertionSort (ℝ × ℝ) (pccLeRayL c₀) decL hTotL hTransL L

  have hPairU : U_s.Pairwise (fun a b => 0 < det2D (a - c₀) (b - c₀)) := by
    rw [List.pairwise_iff_getElem] at hPairWeakU ⊢
    intro i j hi hj hij
    let a := U_s[i]'hi
    let b := U_s[j]'hj
    obtain ⟨haV, haUp, haRep⟩ := hMemU (List.getElem_mem hi)
    obtain ⟨hbV, hbUp, hbRep⟩ := hMemU (List.getElem_mem hj)
    have hab_ne : a ≠ b := fun heq => by
      have := (hNodupU.getElem_inj_iff (hi := hi) (hj := hj)).mp heq; omega
    have hle : 0 ≤ det2D (a - c₀) (b - c₀) := by
      have h0 := hPairWeakU i j hi hj hij
      unfold pccLeRayU at h0
      rwa [haRep, hbRep] at h0
    rcases lt_or_eq_of_le hle with hpos | hzero
    · exact hpos
    · exfalso
      obtain ⟨t, ht_pos, ht_eq⟩ := hUpZeroDet haUp hbUp hzero.symm
      exact hab_ne (hRaySep a haV b hbV t 1 ht_pos zero_lt_one (by rw [one_smul, ht_eq]))

  have hPairL : L_s.Pairwise (fun a b => 0 < det2D (a - c₀) (b - c₀)) := by
    rw [List.pairwise_iff_getElem] at hPairWeakL ⊢
    intro i j hi hj hij
    let a := L_s[i]'hi
    let b := L_s[j]'hj
    obtain ⟨haV, haUp, haRep⟩ := hMemL (List.getElem_mem hi)
    obtain ⟨hbV, hbUp, hbRep⟩ := hMemL (List.getElem_mem hj)
    have hab_ne : a ≠ b := fun heq => by
      have := (hNodupL.getElem_inj_iff (hi := hi) (hj := hj)).mp heq; omega
    have hle : 0 ≤ det2D (a - c₀) (b - c₀) := by
      have h0 := hPairWeakL i j hi hj hij
      unfold pccLeRayL at h0
      rwa [haRep, hbRep] at h0
    rcases lt_or_eq_of_le hle with hpos | hzero
    · exact hpos
    · exfalso
      have hzero' : det2D (-(a - c₀)) (-(b - c₀)) = 0 := by rw [hDetNegNeg, ← hzero]
      obtain ⟨t, ht_pos, ht_eq⟩ := hUpZeroDet haUp hbUp hzero'
      have hray : t • (a - c₀) = (1 : ℝ) • (b - c₀) := by
        have h1 := congrArg Prod.fst ht_eq
        have h2 := congrArg Prod.snd ht_eq
        simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, one_mul] <;> linarith
      exact hab_ne (hRaySep a haV b hbV t 1 ht_pos zero_lt_one hray)

  
  
  
  let p : ℕ := U_s.length
  let q : ℕ := L_s.length
  have hpq_eq_r : p + q = r := by
    change U_s.length + L_s.length = (U_s ++ L_s).length
    exact List.length_append.symm

  have hGetCongr : ∀ {a b : ℕ} (ha : a < r) (hb : b < r), a = b → W[a]'ha = W[b]'hb := by
    rintro a _ ha hb rfl; rfl

  have hW_mem_V : ∀ {m : ℕ} (hm : m < r), W[m]'hm ∈ V :=
    fun hm => hPerm.mem_iff.mp (List.getElem_mem hm)

  have hW_up : ∀ {m : ℕ} (hm : m < r), m < p → pccIsUpper (W[m]'hm - c₀) := by
    intro m hm hmp
    have heq : W[m]'hm = U_s[m]'hmp := List.getElem_append_left hmp
    rw [heq]
    exact (hMemU (List.getElem_mem hmp)).2.1

  have hW_lo : ∀ {m : ℕ} (hm : m < r), p ≤ m → pccIsUpper (-(W[m]'hm - c₀)) := by
    intro m hm hpm
    have hmq : m - p < q := by omega
    have heq : W[m]'hm = L_s[m - p]'hmq := List.getElem_append_right hpm
    rw [heq]
    exact (hMemL (List.getElem_mem hmq)).2.1

  have hDetU : ∀ {a b : ℕ} (ha : a < r) (hb : b < r),
      a < b → b < p → 0 < det2D (W[a]'ha - c₀) (W[b]'hb - c₀) := by
    intro a b ha hb hab hbp
    have hap : a < p := by omega
    have ha_eq : W[a]'ha = U_s[a]'hap := List.getElem_append_left hap
    have hb_eq : W[b]'hb = U_s[b]'hbp := List.getElem_append_left hbp
    rw [ha_eq, hb_eq]
    exact (List.pairwise_iff_getElem.mp hPairU) a b hap hbp hab

  have hDetL : ∀ {a b : ℕ} (ha : a < r) (hb : b < r),
      p ≤ a → a < b → 0 < det2D (W[a]'ha - c₀) (W[b]'hb - c₀) := by
    intro a b ha hb hpa hab
    have hpb : p ≤ b := by omega
    have haq : a - p < q := by omega
    have hbq : b - p < q := by omega
    have ha_eq : W[a]'ha = L_s[a - p]'haq := List.getElem_append_right hpa
    have hb_eq : W[b]'hb = L_s[b - p]'hbq := List.getElem_append_right hpb
    rw [ha_eq, hb_eq]
    exact (List.pairwise_iff_getElem.mp hPairL) (a - p) (b - p) haq hbq (by omega)

  have hZeroSum : ∑ m : Fin r, (W[m.val]'m.isLt - c₀) = (0, 0) := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_getElem W, hPerm.sum_eq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    change V.sum - r • (((n : ℝ))⁻¹ • V.sum) = (0, 0)
    rw [hr_eq_n, Nat.cast_smul_eq_nsmul ℝ n (((n : ℝ))⁻¹ • V.sum) |>.symm,
        smul_smul, mul_inv_cancel₀ hn_ne, one_smul, sub_self]
    rfl

  have hSum1 : ∑ m : Fin r, (W[m.val]'m.isLt - c₀).1 = 0 := by
    have := congrArg Prod.fst hZeroSum
    rwa [Prod.fst_sum] at this

  have hSum2 : ∑ m : Fin r, (W[m.val]'m.isLt - c₀).2 = 0 := by
    have := congrArg Prod.snd hZeroSum
    rwa [Prod.snd_sum] at this

  have hq_ge1 : 1 ≤ q := by
    by_contra hq0
    have hpr : p = r := by omega
    have hall_up : ∀ m : Fin r, pccIsUpper (W[m.val]'m.isLt - c₀) :=
      fun m => hW_up m.isLt (by omega)
    have hall_ge2 : ∀ m ∈ (Finset.univ : Finset (Fin r)), 0 ≤ (W[m.val]'m.isLt - c₀).2 :=
      fun m _ => hUpSndNonneg (hall_up m)
    have hall_eq2 : ∀ m : Fin r, (W[m.val]'m.isLt - c₀).2 = 0 := by
      intro m
      rcases lt_or_eq_of_le (hUpSndNonneg (hall_up m)) with hpos | hz
      · exfalso
        have := Finset.sum_pos' hall_ge2 ⟨m, Finset.mem_univ m, hpos⟩
        linarith
      · exact hz.symm
    have hall_pos1 : ∀ m : Fin r, 0 < (W[m.val]'m.isLt - c₀).1 := by
      intro m
      rcases hall_up m with h | ⟨_, h⟩
      · linarith [hall_eq2 m]
      · exact h
    let m₀ : Fin r := ⟨0, hr_pos⟩
    have := Finset.sum_pos' (fun m _ => (hall_pos1 m).le) ⟨m₀, Finset.mem_univ m₀, hall_pos1 m₀⟩
    linarith

  have hp_ge1 : 1 ≤ p := by
    by_contra hp0
    have hall_lo : ∀ m : Fin r, pccIsUpper (-(W[m.val]'m.isLt - c₀)) :=
      fun m => hW_lo m.isLt (by omega)
    have hSumNeg1 : ∑ m : Fin r, (-(W[m.val]'m.isLt - c₀)).1 = 0 := by
      simp only [Prod.fst_neg, Finset.sum_neg_distrib, hSum1, neg_zero]
    have hSumNeg2 : ∑ m : Fin r, (-(W[m.val]'m.isLt - c₀)).2 = 0 := by
      simp only [Prod.snd_neg, Finset.sum_neg_distrib, hSum2, neg_zero]
    have hall_ge2 : ∀ m ∈ (Finset.univ : Finset (Fin r)), 0 ≤ (-(W[m.val]'m.isLt - c₀)).2 :=
      fun m _ => hUpSndNonneg (hall_lo m)
    have hall_eq2 : ∀ m : Fin r, (-(W[m.val]'m.isLt - c₀)).2 = 0 := by
      intro m
      rcases lt_or_eq_of_le (hUpSndNonneg (hall_lo m)) with hpos | hz
      · exfalso
        have := Finset.sum_pos' hall_ge2 ⟨m, Finset.mem_univ m, hpos⟩
        linarith
      · exact hz.symm
    have hall_pos1 : ∀ m : Fin r, 0 < (-(W[m.val]'m.isLt - c₀)).1 := by
      intro m
      rcases hall_lo m with h | ⟨_, h⟩
      · linarith [hall_eq2 m]
      · exact h
    let m₀ : Fin r := ⟨0, hr_pos⟩
    have := Finset.sum_pos' (fun m _ => (hall_pos1 m).le) ⟨m₀, Finset.mem_univ m₀, hall_pos1 m₀⟩
    linarith

  
  have hCCW : StrictConvexCCW W := by
    intro i j k hij hjk hk
    have hj : j < r := Nat.lt_trans hjk hk
    have hi : i < r := Nat.lt_trans hij hj
    let wi := W[i]'hi
    let wj := W[j]'hj
    let wk := W[k]'hk
    let ui := wi - c₀
    let uj := wj - c₀
    let uk := wk - c₀
    have hwiV : wi ∈ V := hW_mem_V hi
    have hwjV : wj ∈ V := hW_mem_V hj
    have hwkV : wk ∈ V := hW_mem_V hk
    have hDecomp : det2D (wj - wi) (wk - wi) = det2D ui uj + det2D uj uk + det2D uk ui := by
      dsimp only [ui, uj, uk, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hRot1 : det2D (wi - wk) (wj - wk) = det2D (wj - wi) (wk - wi) := by
      dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hRot2 : det2D (wk - wj) (wi - wj) = det2D (wj - wi) (wk - wi) := by
      dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    by_cases hkp : k < p
    · 
      exact hTwoPos hwiV hwjV hwkV
        (hDetU hi hj hij (by omega)) (hDetU hj hk hjk hkp) (hDetU hi hk (by omega) hkp)
    · have hkp' : p ≤ k := Nat.le_of_not_lt hkp
      by_cases hip : p ≤ i
      · 
        exact hTwoPos hwiV hwjV hwkV
          (hDetL hi hj hip hij) (hDetL hj hk (by omega) hjk) (hDetL hi hk hip (by omega))
      · have hip' : i < p := Nat.lt_of_not_le hip
        by_cases hjp : j < p
        · 
          have hui : pccIsUpper ui := hW_up hi hip'
          have huj : pccIsUpper uj := hW_up hj hjp
          have huk : pccIsUpper (-uk) := hW_lo hk hkp'
          have hDij : 0 < det2D ui uj := hDetU hi hj hij hjp
          have hImp : det2D uj uk ≤ 0 → 0 < det2D uk ui := by
            intro hle
            have h1 : 0 ≤ det2D uj (-uk) := by rw [hDetNegR]; linarith
            have h2 := hUpStrictTrans hui huj huk hDij.le h1 (Or.inl hDij)
            rw [hDetNegR, hDetSwap] at h2
            linarith
          by_cases hDki : det2D uk ui < 0
          · have hDjk : 0 < det2D uj uk := by
              by_contra hle
              linarith [hImp (le_of_not_gt hle)]
            have hDik : 0 < det2D ui uk := by rw [hDetSwap]; linarith
            exact hTwoPos hwiV hwjV hwkV hDij hDjk hDik
          · by_cases hDjk : det2D uj uk < 0
            · have hDki_pos : 0 < det2D uk ui := hImp hDjk.le
              have hDkj : 0 < det2D uk uj := by rw [hDetSwap]; linarith
              rw [← hRot1]
              exact hTwoPos hwkV hwiV hwjV hDki_pos hDij hDkj
            · rw [hDecomp]; linarith
        · 
          have hjp' : p ≤ j := Nat.le_of_not_lt hjp
          have hui : pccIsUpper ui := hW_up hi hip'
          have huj : pccIsUpper (-uj) := hW_lo hj hjp'
          have huk : pccIsUpper (-uk) := hW_lo hk hkp'
          have hDjk : 0 < det2D uj uk := hDetL hj hk hjp' hjk
          have hDjk' : 0 < det2D (-uj) (-uk) := by rwa [hDetNegNeg]
          have hImp : det2D ui uj ≤ 0 → 0 < det2D uk ui := by
            intro hle
            have h1 : 0 ≤ det2D ui (-uj) := by rw [hDetNegR]; linarith
            have h2 := hUpStrictTrans hui huj huk h1 hDjk'.le (Or.inr hDjk')
            rw [hDetNegR, hDetSwap] at h2
            linarith
          by_cases hDki : det2D uk ui < 0
          · have hDij : 0 < det2D ui uj := by
              by_contra hle
              linarith [hImp (le_of_not_gt hle)]
            have hDik : 0 < det2D ui uk := by rw [hDetSwap]; linarith
            exact hTwoPos hwiV hwjV hwkV hDij hDjk hDik
          · by_cases hDij : det2D ui uj < 0
            · have hDki_pos : 0 < det2D uk ui := hImp hDij.le
              have hDji : 0 < det2D uj ui := by rw [hDetSwap]; linarith
              rw [← hRot2]
              exact hTwoPos hwjV hwkV hwiV hDjk hDki_pos hDji
            · rw [hDecomp]; linarith

  
  have hSumDet0 : ∀ d : ℝ × ℝ, ∑ m : Fin r, det2D d (W[m.val]'m.isLt - c₀) = 0 := by
    intro d
    have hlin : ∑ m : Fin r, det2D d (W[m.val]'m.isLt - c₀) =
        d.1 * (∑ m : Fin r, (W[m.val]'m.isLt - c₀).2) -
        d.2 * (∑ m : Fin r, (W[m.val]'m.isLt - c₀).1) := by
      dsimp only [det2D]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlin, hSum1, hSum2]; ring

  have hNonColW : ∀ d : ℝ × ℝ, d ≠ (0, 0) →
      ∃ m : Fin r, det2D d (W[m.val]'m.isLt - c₀) ≠ 0 := by
    intro d hd
    obtain ⟨v, hvV, hne⟩ := hNonCol d hd
    have hvW : v ∈ W := hPerm.mem_iff.mpr hvV
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hvW
    exact ⟨⟨idx, hidx⟩, hne⟩

  have hSpokes : ∀ j : Fin r,
      0 < det2D (W[j.val]'j.isLt - c₀)
        (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀) := by
    intro j
    by_cases hA : j.val + 1 < p
    · 
      have hj1_r : j.val + 1 < r := by omega
      have hmod : (j.val + 1) % r = j.val + 1 := Nat.mod_eq_of_lt hj1_r
      rw [hGetCongr _ hj1_r hmod]
      exact hDetU j.isLt hj1_r (by omega) hA
    · by_cases hB : j.val = p - 1
      · 
        have hp_lt_r : p < r := by omega
        have hpm1_lt_r : p - 1 < r := by omega
        have hmod : (j.val + 1) % r = p := by
          have : j.val + 1 = p := by omega
          rw [this, Nat.mod_eq_of_lt hp_lt_r]
        rw [hGetCongr j.isLt hpm1_lt_r hB, hGetCongr _ hp_lt_r hmod]
        by_contra hle
        have hle' : det2D (W[p - 1]'hpm1_lt_r - c₀) (W[p]'hp_lt_r - c₀) ≤ 0 := le_of_not_gt hle
        let u_pm1 := W[p - 1]'hpm1_lt_r - c₀
        let d := W[p]'hp_lt_r - c₀
        have hd_lo : pccIsUpper (-d) := hW_lo hp_lt_r le_rfl
        have hd_ne : d ≠ (0, 0) := fun hz => hUpNeZero hd_lo (by rw [hz]; simp)
        have hpm1_up : pccIsUpper u_pm1 := hW_up hpm1_lt_r (by omega)
        have hstep : 0 ≤ det2D u_pm1 (-d) := by
          change 0 ≤ det2D (W[p - 1]'hpm1_lt_r - c₀) (-(W[p]'hp_lt_r - c₀))
          rw [hDetNegR]; linarith
        have hall_ge : ∀ m : Fin r, 0 ≤ det2D d (W[m.val]'m.isLt - c₀) := by
          intro m
          by_cases hm1 : m.val < p - 1
          · have hm_up : pccIsUpper (W[m.val]'m.isLt - c₀) := hW_up m.isLt (by omega)
            have hm_pm1 : 0 < det2D (W[m.val]'m.isLt - c₀) u_pm1 :=
              hDetU m.isLt hpm1_lt_r hm1 (by omega)
            have ht := hUpWeakTrans hm_up hpm1_up hd_lo hm_pm1.le hstep
            rwa [hDetNegR, hDetSwap, neg_neg] at ht
          · by_cases hm2 : m.val = p - 1
            · rw [hGetCongr m.isLt hpm1_lt_r hm2, hDetSwap]
              linarith
            · by_cases hm3 : m.val = p
              · rw [hGetCongr m.isLt hp_lt_r hm3]
                exact (hDetSelf d).ge
              · exact (hDetL hp_lt_r m.isLt le_rfl (by omega)).le
        obtain ⟨m₀, hm₀_ne⟩ := hNonColW d hd_ne
        have hm₀_pos : 0 < det2D d (W[m₀.val]'m₀.isLt - c₀) :=
          lt_of_le_of_ne (hall_ge m₀) (Ne.symm hm₀_ne)
        have := Finset.sum_pos' (fun m _ => hall_ge m) ⟨m₀, Finset.mem_univ m₀, hm₀_pos⟩
        linarith [hSumDet0 d]
      · by_cases hC : j.val + 1 < r
        · 
          have hmod : (j.val + 1) % r = j.val + 1 := Nat.mod_eq_of_lt hC
          rw [hGetCongr _ hC hmod]
          exact hDetL j.isLt hC (by omega) (by omega)
        · 
          have hj_rm1 : j.val = r - 1 := by omega
          have hrm1_lt_r : r - 1 < r := by omega
          have hmod : (j.val + 1) % r = 0 := by
            have : j.val + 1 = r := by omega
            rw [this, Nat.mod_self]
          rw [hGetCongr j.isLt hrm1_lt_r hj_rm1, hGetCongr _ hr_pos hmod]
          by_contra hle
          have hle' : det2D (W[r - 1]'hrm1_lt_r - c₀) (W[0]'hr_pos - c₀) ≤ 0 := le_of_not_gt hle
          let u_rm1 := W[r - 1]'hrm1_lt_r - c₀
          let d := W[0]'hr_pos - c₀
          have hd_up : pccIsUpper d := hW_up hr_pos hp_ge1
          have hd_ne : d ≠ (0, 0) := hUpNeZero hd_up
          have hrm1_lo : pccIsUpper (-u_rm1) := hW_lo hrm1_lt_r (by omega)
          have hstep : 0 ≤ det2D (-u_rm1) d := by
            change 0 ≤ det2D (-(W[r - 1]'hrm1_lt_r - c₀)) d
            rw [hDetNegL]; linarith
          have hall_ge : ∀ m : Fin r, 0 ≤ det2D d (W[m.val]'m.isLt - c₀) := by
            intro m
            by_cases hm0 : m.val = 0
            · rw [hGetCongr m.isLt hr_pos hm0]
              exact (hDetSelf d).ge
            · by_cases hm1 : m.val < p
              · exact (hDetU hr_pos m.isLt (by omega) hm1).le
              · by_cases hm2 : m.val < r - 1
                · have hm_lo : pccIsUpper (-(W[m.val]'m.isLt - c₀)) := hW_lo m.isLt (by omega)
                  have hm_rm1 : 0 < det2D (-(W[m.val]'m.isLt - c₀)) (-u_rm1) := by
                    rw [hDetNegNeg]
                    exact hDetL m.isLt hrm1_lt_r (by omega) hm2
                  have ht := hUpWeakTrans hm_lo hrm1_lo hd_up hm_rm1.le hstep
                  rwa [hDetNegL, hDetSwap, neg_neg] at ht
                · have hmeq : m.val = r - 1 := by omega
                  rw [hGetCongr m.isLt hrm1_lt_r hmeq, hDetSwap]
                  linarith
          obtain ⟨m₀, hm₀_ne⟩ := hNonColW d hd_ne
          have hm₀_pos : 0 < det2D d (W[m₀.val]'m₀.isLt - c₀) :=
            lt_of_le_of_ne (hall_ge m₀) (Ne.symm hm₀_ne)
          have := Finset.sum_pos' (fun m _ => hall_ge m) ⟨m₀, Finset.mem_univ m₀, hm₀_pos⟩
          linarith [hSumDet0 d]

  
  
  
  have hConeOfDet : ∀ (j : Fin r) (z : ℝ × ℝ),
      0 ≤ det2D (W[j.val]'j.isLt - c₀) z →
      0 ≤ det2D z (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀) →
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        z = α • (W[j.val]'j.isLt - c₀) +
            β • (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀) := by
    intro j z huz hzv
    let u := W[j.val]'j.isLt - c₀
    let v := W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀
    have hΔ : 0 < det2D u v := hSpokes j
    let α := det2D z v / det2D u v
    let β := det2D u z / det2D u v
    have hαΔ : α * det2D u v = det2D z v := div_mul_cancel₀ _ hΔ.ne'
    have hβΔ : β * det2D u v = det2D u z := div_mul_cancel₀ _ hΔ.ne'
    refine ⟨α, β, div_nonneg hzv hΔ.le, div_nonneg huz hΔ.le, ?_⟩
    ext
    · apply mul_right_cancel₀ hΔ.ne'
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc z.1 * det2D u v
          = det2D z v * u.1 + det2D u z * v.1 := by dsimp only [det2D]; ring
        _ = (α * det2D u v) * u.1 + (β * det2D u v) * v.1 := by rw [hαΔ, hβΔ]
        _ = (α * u.1 + β * v.1) * det2D u v := by ring
    · apply mul_right_cancel₀ hΔ.ne'
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc z.2 * det2D u v
          = det2D z v * u.2 + det2D u z * v.2 := by dsimp only [det2D]; ring
        _ = (α * det2D u v) * u.2 + (β * det2D u v) * v.2 := by rw [hαΔ, hβΔ]
        _ = (α * u.2 + β * v.2) * det2D u v := by ring

  have hFindCross : ∀ (f : ℕ → ℝ), 0 ≤ f 0 → ∀ k : ℕ, f k < 0 →
      ∃ m : ℕ, m + 1 ≤ k ∧ 0 ≤ f m ∧ f (m + 1) ≤ 0 := by
    intro f hf0 k
    induction k with
    | zero => intro hk; linarith
    | succ k ih =>
      intro hk1
      by_cases hfk : 0 ≤ f k
      · exact ⟨k, le_rfl, hfk, hk1.le⟩
      · obtain ⟨m, hm, h1, h2⟩ := ih (lt_of_not_ge hfk)
        exact ⟨m, by omega, h1, h2⟩

  have hp_lt_r : p < r := by omega
  have hpm1_lt_r : p - 1 < r := by omega
  have hrm1_lt_r : r - 1 < r := by omega
  have hmod_pm1 : ((p - 1) + 1) % r = p := by
    have : (p - 1) + 1 = p := by omega
    rw [this, Nat.mod_eq_of_lt hp_lt_r]
  have hmod_rm1 : ((r - 1) + 1) % r = 0 := by
    have : (r - 1) + 1 = r := by omega
    rw [this, Nat.mod_self]

  
  have hSecCov : ∀ z : ℝ × ℝ, ∃ j : Fin r, ∃ α β : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧
      z = α • (W[j.val]'j.isLt - c₀) +
          β • (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀) := by
    intro z
    let u₀ : ℝ × ℝ := W[0]'hr_pos - c₀
    let u_pm1 : ℝ × ℝ := W[p - 1]'hpm1_lt_r - c₀
    let u_p : ℝ × ℝ := W[p]'hp_lt_r - c₀
    let u_rm1 : ℝ × ℝ := W[r - 1]'hrm1_lt_r - c₀
    rcases hUpTrichotomy z with rfl | hzU | hzL
    · refine ⟨⟨0, hr_pos⟩, 0, 0, le_rfl, le_rfl, ?_⟩
      simp
    · 
      by_cases h1a : (0 : ℝ) ≤ det2D z u₀
      · refine ⟨⟨r - 1, hrm1_lt_r⟩, hConeOfDet ⟨r - 1, hrm1_lt_r⟩ z ?_ ?_⟩
        · change (0 : ℝ) ≤ det2D u_rm1 z
          by_contra hlt
          have hlt' : det2D u_rm1 z < 0 := lt_of_not_ge hlt
          have h1 : (0 : ℝ) < det2D (-u_rm1) z := by rw [hDetNegL]; linarith
          have ht := hUpStrictTrans (hW_lo hrm1_lt_r (by omega)) hzU (hW_up hr_pos hp_ge1)
            h1.le h1a (Or.inl h1)
          have hsp := hSpokes ⟨r - 1, hrm1_lt_r⟩
          dsimp only at hsp
          rw [hGetCongr _ hr_pos hmod_rm1] at hsp
          change (0 : ℝ) < det2D u_rm1 u₀ at hsp
          rw [hDetNegL] at ht
          linarith
        · dsimp only
          rw [hGetCongr _ hr_pos hmod_rm1]
          exact h1a
      · have h1a' : det2D z u₀ < 0 := lt_of_not_ge h1a
        have hw0z : (0 : ℝ) < det2D u₀ z := by rw [hDetSwap]; linarith
        by_cases h1b : (0 : ℝ) ≤ det2D u_pm1 z
        · refine ⟨⟨p - 1, hpm1_lt_r⟩, hConeOfDet ⟨p - 1, hpm1_lt_r⟩ z h1b ?_⟩
          dsimp only
          rw [hGetCongr _ hp_lt_r hmod_pm1]
          change (0 : ℝ) ≤ det2D z u_p
          by_contra hlt
          have hlt' : det2D z u_p < 0 := lt_of_not_ge hlt
          have h1 : (0 : ℝ) < det2D z (-u_p) := by rw [hDetNegR]; linarith
          have ht := hUpStrictTrans (hW_up hpm1_lt_r (by omega)) hzU (hW_lo hp_lt_r le_rfl)
            h1b h1.le (Or.inr h1)
          have hsp := hSpokes ⟨p - 1, hpm1_lt_r⟩
          dsimp only at hsp
          rw [hGetCongr _ hp_lt_r hmod_pm1] at hsp
          change (0 : ℝ) < det2D u_pm1 u_p at hsp
          rw [hDetNegR] at ht
          linarith
        · have h1b' : det2D u_pm1 z < 0 := lt_of_not_ge h1b
          let f : ℕ → ℝ := fun m => if hm : m < r then det2D (W[m]'hm - c₀) z else 0
          have hf0 : 0 ≤ f 0 := by
            dsimp only [f]
            simp only [hr_pos, ↓reduceDIte]
            exact hw0z.le
          have hfk : f (p - 1) < 0 := by
            dsimp only [f]
            simp only [hpm1_lt_r, ↓reduceDIte]
            exact h1b'
          obtain ⟨m, hm_le, hfm, hfm1⟩ := hFindCross f hf0 (p - 1) hfk
          have hm_lt_r : m < r := by omega
          have hm1_lt_r : m + 1 < r := by omega
          have hfm' : 0 ≤ det2D (W[m]'hm_lt_r - c₀) z := by
            dsimp only [f] at hfm
            simpa only [hm_lt_r, ↓reduceDIte] using hfm
          have hfm1' : det2D (W[m + 1]'hm1_lt_r - c₀) z ≤ 0 := by
            dsimp only [f] at hfm1
            simpa only [hm1_lt_r, ↓reduceDIte] using hfm1
          refine ⟨⟨m, hm_lt_r⟩, hConeOfDet ⟨m, hm_lt_r⟩ z hfm' ?_⟩
          dsimp only
          rw [hGetCongr _ hm1_lt_r (Nat.mod_eq_of_lt hm1_lt_r), hDetSwap]
          linarith
    · 
      by_cases h2a : (0 : ℝ) ≤ det2D z u_p
      · refine ⟨⟨p - 1, hpm1_lt_r⟩, hConeOfDet ⟨p - 1, hpm1_lt_r⟩ z ?_ ?_⟩
        · change (0 : ℝ) ≤ det2D u_pm1 z
          by_contra hlt
          have hlt' : det2D u_pm1 z < 0 := lt_of_not_ge hlt
          have h1 : (0 : ℝ) < det2D u_pm1 (-z) := by rw [hDetNegR]; linarith
          have h2 : (0 : ℝ) ≤ det2D (-z) (-u_p) := by rwa [hDetNegNeg]
          have ht := hUpStrictTrans (hW_up hpm1_lt_r (by omega)) hzL (hW_lo hp_lt_r le_rfl)
            h1.le h2 (Or.inl h1)
          have hsp := hSpokes ⟨p - 1, hpm1_lt_r⟩
          dsimp only at hsp
          rw [hGetCongr _ hp_lt_r hmod_pm1] at hsp
          change (0 : ℝ) < det2D u_pm1 u_p at hsp
          rw [hDetNegR] at ht
          linarith
        · dsimp only
          rw [hGetCongr _ hp_lt_r hmod_pm1]
          exact h2a
      · have h2a' : det2D z u_p < 0 := lt_of_not_ge h2a
        have hwpz : (0 : ℝ) < det2D u_p z := by rw [hDetSwap]; linarith
        by_cases h2b : (0 : ℝ) ≤ det2D u_rm1 z
        · refine ⟨⟨r - 1, hrm1_lt_r⟩, hConeOfDet ⟨r - 1, hrm1_lt_r⟩ z h2b ?_⟩
          dsimp only
          rw [hGetCongr _ hr_pos hmod_rm1]
          change (0 : ℝ) ≤ det2D z u₀
          by_contra hlt
          have hlt' : det2D z u₀ < 0 := lt_of_not_ge hlt
          have h1 : (0 : ℝ) ≤ det2D (-u_rm1) (-z) := by rwa [hDetNegNeg]
          have h2 : (0 : ℝ) < det2D (-z) u₀ := by rw [hDetNegL]; linarith
          have ht := hUpStrictTrans (hW_lo hrm1_lt_r (by omega)) hzL (hW_up hr_pos hp_ge1)
            h1 h2.le (Or.inr h2)
          have hsp := hSpokes ⟨r - 1, hrm1_lt_r⟩
          dsimp only at hsp
          rw [hGetCongr _ hr_pos hmod_rm1] at hsp
          change (0 : ℝ) < det2D u_rm1 u₀ at hsp
          rw [hDetNegL] at ht
          linarith
        · have h2b' : det2D u_rm1 z < 0 := lt_of_not_ge h2b
          let g : ℕ → ℝ := fun s => if hs : p + s < r then det2D (W[p + s]'hs - c₀) z else 0
          have hg0 : 0 ≤ g 0 := by
            have hp0 : p + 0 < r := by omega
            dsimp only [g]
            simp only [hp0, ↓reduceDIte]
            rw [hGetCongr hp0 hp_lt_r (Nat.add_zero p)]
            exact hwpz.le
          have hgk : g (q - 1) < 0 := by
            have hpq1 : p + (q - 1) < r := by omega
            dsimp only [g]
            simp only [hpq1, ↓reduceDIte]
            rw [hGetCongr hpq1 hrm1_lt_r (by omega)]
            exact h2b'
          obtain ⟨s, hs_le, hgs, hgs1⟩ := hFindCross g hg0 (q - 1) hgk
          have hps_lt_r : p + s < r := by omega
          have hps1_lt_r : p + (s + 1) < r := by omega
          have hps1_lt_r' : p + s + 1 < r := by omega
          have hgs' : 0 ≤ det2D (W[p + s]'hps_lt_r - c₀) z := by
            dsimp only [g] at hgs
            simpa only [hps_lt_r, ↓reduceDIte] using hgs
          have hgs1' : det2D (W[p + s + 1]'hps1_lt_r' - c₀) z ≤ 0 := by
            dsimp only [g] at hgs1
            simp only [hps1_lt_r, ↓reduceDIte] at hgs1
            rwa [hGetCongr hps1_lt_r hps1_lt_r' (by omega)] at hgs1
          refine ⟨⟨p + s, hps_lt_r⟩, hConeOfDet ⟨p + s, hps_lt_r⟩ z hgs' ?_⟩
          dsimp only
          rw [hGetCongr _ hps1_lt_r' (Nat.mod_eq_of_lt hps1_lt_r'), hDetSwap]
          linarith

  
  have hDetCombL : ∀ (u v : ℝ × ℝ) (α β : ℝ),
      det2D u (α • u + β • v) = β * det2D u v := by
    intro u v α β; dsimp only [det2D]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

  have hDetCombR : ∀ (u v : ℝ × ℝ) (α β : ℝ),
      det2D v (α • u + β • v) = -α * det2D u v := by
    intro u v α β; dsimp only [det2D]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

  have hSecUniq : ∀ i j : Fin r, ∀ α_i β_i α_j β_j : ℝ,
      0 < α_i → 0 < β_i → 0 ≤ α_j → 0 ≤ β_j →
      α_i • (W[i.val]'i.isLt - c₀) +
        β_i • (W[(i.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - c₀) =
      α_j • (W[j.val]'j.isLt - c₀) +
        β_j • (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀) →
      i = j := by
    intro i j α_i β_i α_j β_j hα_i hβ_i hα_j hβ_j hz_eq
    let ui := W[i.val]'i.isLt - c₀
    let vi := W[(i.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - c₀
    let uj := W[j.val]'j.isLt - c₀
    let vj := W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀
    let z := α_i • ui + β_i • vi
    have hz_j : z = α_j • uj + β_j • vj := hz_eq
    have hΔi : 0 < det2D ui vi := hSpokes i
    have hΔj : 0 < det2D uj vj := hSpokes j
    have hui_z : 0 < det2D ui z := by
      dsimp only [z]; rw [hDetCombL]; exact mul_pos hβ_i hΔi
    have hvi_z : det2D vi z < 0 := by
      dsimp only [z]; rw [hDetCombR]; nlinarith
    have huj_z : 0 ≤ det2D uj z := by
      rw [hz_j, hDetCombL]; exact mul_nonneg hβ_j hΔj.le
    have hvj_z : det2D vj z ≤ 0 := by
      rw [hz_j, hDetCombR]; nlinarith
    have hz_ne : z ≠ (0, 0) := by
      intro hz0
      rw [hz0] at hui_z
      dsimp only [det2D] at hui_z
      linarith
    have hαβ_j_pos : 0 < α_j + β_j := by
      by_contra hle
      have hle' : α_j + β_j ≤ 0 := le_of_not_gt hle
      have hα0 : α_j = 0 := by linarith
      have hβ0 : β_j = 0 := by linarith
      rw [hα0, hβ0, zero_smul, zero_smul, add_zero] at hz_j
      exact hz_ne hz_j
    rcases hUpTrichotomy z with hz0 | hzU | hzL
    · exact absurd hz0 hz_ne
    · 
      have hExclL : ∀ (k : Fin r) (α β : ℝ),
          0 ≤ α → 0 ≤ β → 0 < α + β →
          z = α • (W[k.val]'k.isLt - c₀) +
              β • (W[(k.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - c₀) →
          ¬ (p ≤ k.val ∧ k.val + 1 < r) := by
        rintro k α β hα hβ hαβ hzk ⟨hpk, hk1r⟩
        have h1 : pccIsUpper (-(W[k.val]'k.isLt - c₀)) := hW_lo k.isLt hpk
        have h2 : pccIsUpper (-(W[(k.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - c₀)) := by
          rw [hGetCongr _ hk1r (Nat.mod_eq_of_lt hk1r)]
          exact hW_lo hk1r (by omega)
        have hnegz : -z = α • (-(W[k.val]'k.isLt - c₀)) +
            β • (-(W[(k.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - c₀)) := by
          rw [hzk]; ext <;> simp <;> ring
        have hzL' : pccIsUpper (-z) := by
          rw [hnegz]
          exact hUpComb h1 h2 hα hβ hαβ
        exact hUpNotBoth hzU hzL'
      have hi_notL := hExclL i α_i β_i hα_i.le hβ_i.le (by linarith) rfl
      have hj_notL := hExclL j α_j β_j hα_j hβ_j hαβ_j_pos hz_j
      have hDownU : ∀ {a b : ℕ} (ha : a < r) (hb : b < r),
          a < b → b < p → 0 ≤ det2D (W[b]'hb - c₀) z → 0 < det2D (W[a]'ha - c₀) z := by
        intro a b ha hb hab hbp hbz
        have hab_det := hDetU ha hb hab hbp
        exact hUpStrictTrans (hW_up ha (by omega)) (hW_up hb hbp) hzU hab_det.le hbz (Or.inl hab_det)
      have hPosLeU : ∀ {a b : ℕ} (ha : a < r) (hb : b < r),
          a ≤ b → b < p → 0 < det2D (W[b]'hb - c₀) z → 0 < det2D (W[a]'ha - c₀) z := by
        intro a b ha hb hab hbp hbz
        rcases eq_or_lt_of_le hab with heq | hlt
        · rwa [hGetCongr ha hb heq]
        · exact hDownU ha hb hlt hbp hbz.le
      have hNegGeU : ∀ {a b : ℕ} (ha : a < r) (hb : b < r),
          a ≤ b → b < p → det2D (W[a]'ha - c₀) z < 0 → det2D (W[b]'hb - c₀) z < 0 := by
        intro a b ha hb hab hbp haz
        by_contra hge
        have hge' : 0 ≤ det2D (W[b]'hb - c₀) z := le_of_not_gt hge
        rcases eq_or_lt_of_le hab with heq | hlt
        · rw [hGetCongr ha hb heq] at haz; linarith
        · linarith [hDownU ha hb hlt hbp hge']
      apply Fin.ext
      by_cases hi1 : i.val = r - 1
      · have hw0_neg : det2D (W[0]'hr_pos - c₀) z < 0 := by
          have : vi = W[0]'hr_pos - c₀ := by
            dsimp only [vi]
            rw [hGetCongr _ hr_pos (by rw [hi1]; exact hmod_rm1)]
          rwa [← this]
        by_cases hjp : j.val < p
        · exfalso
          have := hNegGeU hr_pos j.isLt (Nat.zero_le _) hjp hw0_neg
          linarith [huj_z]
        · omega
      · by_cases hi2 : i.val = p - 1
        · have hwpm1_pos : 0 < det2D (W[p - 1]'hpm1_lt_r - c₀) z := by
            have : ui = W[p - 1]'hpm1_lt_r - c₀ := by
              dsimp only [ui]; rw [hGetCongr i.isLt hpm1_lt_r hi2]
            rwa [← this]
          by_cases hj1 : j.val = r - 1
          · exfalso
            have hvj_eq : vj = W[0]'hr_pos - c₀ := by
              dsimp only [vj]; rw [hGetCongr _ hr_pos (by rw [hj1]; exact hmod_rm1)]
            have := hPosLeU hr_pos hpm1_lt_r (by omega) (by omega) hwpm1_pos
            rw [← hvj_eq] at this
            linarith [hvj_z]
          · by_cases hj2 : j.val < p - 1
            · exfalso
              have hj1_lt_r : j.val + 1 < r := by omega
              have hvj_eq : vj = W[j.val + 1]'hj1_lt_r - c₀ := by
                dsimp only [vj]; rw [hGetCongr _ hj1_lt_r (Nat.mod_eq_of_lt hj1_lt_r)]
              have := hPosLeU hj1_lt_r hpm1_lt_r (by omega) (by omega) hwpm1_pos
              rw [← hvj_eq] at this
              linarith [hvj_z]
            · omega
        · have hipm1 : i.val < p - 1 := by omega
          have hi1_lt_r : i.val + 1 < r := by omega
          have hvi_eq : vi = W[i.val + 1]'hi1_lt_r - c₀ := by
            dsimp only [vi]; rw [hGetCongr _ hi1_lt_r (Nat.mod_eq_of_lt hi1_lt_r)]
          have hwi1_neg : det2D (W[i.val + 1]'hi1_lt_r - c₀) z < 0 := by rwa [← hvi_eq]
          have hj_ne_rm1 : j.val ≠ r - 1 := by
            intro hj1
            have hvj_eq : vj = W[0]'hr_pos - c₀ := by
              dsimp only [vj]; rw [hGetCongr _ hr_pos (by rw [hj1]; exact hmod_rm1)]
            have := hPosLeU hr_pos i.isLt (Nat.zero_le _) (by omega) hui_z
            rw [← hvj_eq] at this
            linarith [hvj_z]
          have hjp : j.val < p := by omega
          have hj_le_i : j.val ≤ i.val := by
            by_contra hgt
            have := hNegGeU hi1_lt_r j.isLt (by omega) hjp hwi1_neg
            linarith [huj_z]
          have hj1_lt_r : j.val + 1 < r := by omega
          have hvj_eq : vj = W[j.val + 1]'hj1_lt_r - c₀ := by
            dsimp only [vj]; rw [hGetCongr _ hj1_lt_r (Nat.mod_eq_of_lt hj1_lt_r)]
          have hi_lt_j1 : i.val < j.val + 1 := by
            by_contra hge
            have := hPosLeU hj1_lt_r i.isLt (by omega) (by omega) hui_z
            rw [← hvj_eq] at this
            linarith [hvj_z]
          omega
    · 
      have hExclU : ∀ (k : Fin r) (α β : ℝ),
          0 ≤ α → 0 ≤ β → 0 < α + β →
          z = α • (W[k.val]'k.isLt - c₀) +
              β • (W[(k.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - c₀) →
          ¬ (k.val + 1 < p) := by
        rintro k α β hα hβ hαβ hzk hk1p
        have hk1r : k.val + 1 < r := by omega
        have h1 : pccIsUpper (W[k.val]'k.isLt - c₀) := hW_up k.isLt (by omega)
        have h2 : pccIsUpper (W[(k.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - c₀) := by
          rw [hGetCongr _ hk1r (Nat.mod_eq_of_lt hk1r)]
          exact hW_up hk1r hk1p
        exact hUpNotBoth (by rw [hzk]; exact hUpComb h1 h2 hα hβ hαβ) hzL
      have hi_notU := hExclU i α_i β_i hα_i.le hβ_i.le (by linarith) rfl
      have hj_notU := hExclU j α_j β_j hα_j hβ_j hαβ_j_pos hz_j
      have hDownL : ∀ {a b : ℕ} (ha : a < r) (hb : b < r),
          p ≤ a → a < b → 0 ≤ det2D (W[b]'hb - c₀) z → 0 < det2D (W[a]'ha - c₀) z := by
        intro a b ha hb hpa hab hbz
        have hab_det : 0 < det2D (-(W[a]'ha - c₀)) (-(W[b]'hb - c₀)) := by
          rw [hDetNegNeg]; exact hDetL ha hb hpa hab
        have hbz' : 0 ≤ det2D (-(W[b]'hb - c₀)) (-z) := by rwa [hDetNegNeg]
        have ht := hUpStrictTrans (hW_lo ha hpa) (hW_lo hb (by omega)) hzL hab_det.le hbz' (Or.inl hab_det)
        rwa [hDetNegNeg] at ht
      have hPosLeL : ∀ {a b : ℕ} (ha : a < r) (hb : b < r),
          p ≤ a → a ≤ b → 0 < det2D (W[b]'hb - c₀) z → 0 < det2D (W[a]'ha - c₀) z := by
        intro a b ha hb hpa hab hbz
        rcases eq_or_lt_of_le hab with heq | hlt
        · rwa [hGetCongr ha hb heq]
        · exact hDownL ha hb hpa hlt hbz.le
      have hNegGeL : ∀ {a b : ℕ} (ha : a < r) (hb : b < r),
          p ≤ a → a ≤ b → det2D (W[a]'ha - c₀) z < 0 → det2D (W[b]'hb - c₀) z < 0 := by
        intro a b ha hb hpa hab haz
        by_contra hge
        have hge' : 0 ≤ det2D (W[b]'hb - c₀) z := le_of_not_gt hge
        rcases eq_or_lt_of_le hab with heq | hlt
        · rw [hGetCongr ha hb heq] at haz; linarith
        · linarith [hDownL ha hb hpa hlt hge']
      apply Fin.ext
      by_cases hi1 : i.val = p - 1
      · have hwp_neg : det2D (W[p]'hp_lt_r - c₀) z < 0 := by
          have : vi = W[p]'hp_lt_r - c₀ := by
            dsimp only [vi]; rw [hGetCongr _ hp_lt_r (by rw [hi1]; exact hmod_pm1)]
          rwa [← this]
        by_cases hjp : p ≤ j.val
        · exfalso
          have := hNegGeL hp_lt_r j.isLt le_rfl hjp hwp_neg
          linarith [huj_z]
        · omega
      · by_cases hi2 : i.val = r - 1
        · have hwrm1_pos : 0 < det2D (W[r - 1]'hrm1_lt_r - c₀) z := by
            have : ui = W[r - 1]'hrm1_lt_r - c₀ := by
              dsimp only [ui]; rw [hGetCongr i.isLt hrm1_lt_r hi2]
            rwa [← this]
          by_cases hj1 : j.val = p - 1
          · exfalso
            have hvj_eq : vj = W[p]'hp_lt_r - c₀ := by
              dsimp only [vj]; rw [hGetCongr _ hp_lt_r (by rw [hj1]; exact hmod_pm1)]
            have := hPosLeL hp_lt_r hrm1_lt_r le_rfl (by omega) hwrm1_pos
            rw [← hvj_eq] at this
            linarith [hvj_z]
          · by_cases hj2 : j.val < r - 1
            · exfalso
              have hj1_lt_r : j.val + 1 < r := by omega
              have hvj_eq : vj = W[j.val + 1]'hj1_lt_r - c₀ := by
                dsimp only [vj]; rw [hGetCongr _ hj1_lt_r (Nat.mod_eq_of_lt hj1_lt_r)]
              have := hPosLeL hj1_lt_r hrm1_lt_r (by omega) (by omega) hwrm1_pos
              rw [← hvj_eq] at this
              linarith [hvj_z]
            · omega
        · have hip : p ≤ i.val := by omega
          have hirm1 : i.val < r - 1 := by omega
          have hi1_lt_r : i.val + 1 < r := by omega
          have hvi_eq : vi = W[i.val + 1]'hi1_lt_r - c₀ := by
            dsimp only [vi]; rw [hGetCongr _ hi1_lt_r (Nat.mod_eq_of_lt hi1_lt_r)]
          have hwi1_neg : det2D (W[i.val + 1]'hi1_lt_r - c₀) z < 0 := by rwa [← hvi_eq]
          have hj_ne_pm1 : j.val ≠ p - 1 := by
            intro hj1
            have hvj_eq : vj = W[p]'hp_lt_r - c₀ := by
              dsimp only [vj]; rw [hGetCongr _ hp_lt_r (by rw [hj1]; exact hmod_pm1)]
            have := hPosLeL hp_lt_r i.isLt le_rfl hip hui_z
            rw [← hvj_eq] at this
            linarith [hvj_z]
          have hjp : p ≤ j.val := by omega
          have hj_le_i : j.val ≤ i.val := by
            by_contra hgt
            have := hNegGeL hi1_lt_r j.isLt (by omega) (by omega) hwi1_neg
            linarith [huj_z]
          have hj1_lt_r : j.val + 1 < r := by omega
          have hvj_eq : vj = W[j.val + 1]'hj1_lt_r - c₀ := by
            dsimp only [vj]; rw [hGetCongr _ hj1_lt_r (Nat.mod_eq_of_lt hj1_lt_r)]
          have hi_lt_j1 : i.val < j.val + 1 := by
            by_contra hge
            have := hPosLeL hj1_lt_r i.isLt (by omega) (by omega) hui_z
            rw [← hvj_eq] at this
            linarith [hvj_z]
          omega

  
  have hRayUniq : ∀ i j : Fin r, ∀ s t : ℝ,
      0 < s → 0 < t →
      s • (W[i.val]'i.isLt - c₀) = t • (W[j.val]'j.isLt - c₀) →
      i = j := by
    intro i j s t hs ht hst
    have hwij : W[i.val]'i.isLt = W[j.val]'j.isLt :=
      hRaySep _ (hW_mem_V i.isLt) _ (hW_mem_V j.isLt) s t hs ht hst
    exact Fin.ext ((hWNodup.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp hwij)

  exact ⟨hPerm, hCCW, hSpokes, hSecCov, hSecUniq, hRayUniq⟩


theorem ccw_star_cone_fan_and_edge_matching (W : List (ℝ × ℝ)) (c₀ : ℝ × ℝ)
    (hLen : 3 ≤ W.length)
    (hNodup : W.Nodup)
    (hCCW : StrictConvexCCW W)
    (hRotCCW : ∀ u : ℕ, u < W.length → StrictConvexCCW (rotList2D W u)) :
    let P₀ : Set (ℝ × ℝ) := convexHull ℝ {w : ℝ × ℝ | w ∈ W}
    let r : ℕ := W.length
    let cellTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      (List.finRange r).map (fun j =>
        (c₀, W[j.val]'j.isLt, W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))
    c₀ ∈ P₀ →
    (∀ w ∈ W, ∀ x ∈ P₀, ∀ y ∈ P₀, w ∈ segment ℝ x y → w = x ∨ w = y) →
    (∀ j : Fin r,
      0 < det2D (W[j.val]'j.isLt - c₀)
        (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀)) →
    (∀ z : ℝ × ℝ, ∃ j : Fin r, ∃ α β : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧
      z = α • (W[j.val]'j.isLt - c₀) +
          β • (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀)) →
    (∀ i j : Fin r, ∀ α_i β_i α_j β_j : ℝ,
      0 < α_i → 0 < β_i → 0 ≤ α_j → 0 ≤ β_j →
      α_i • (W[i.val]'i.isLt - c₀) +
        β_i • (W[(i.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - c₀) =
      α_j • (W[j.val]'j.isLt - c₀) +
        β_j • (W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c₀) →
      i = j) →
    (∀ i j : Fin r, ∀ s t : ℝ,
      0 < s → 0 < t →
      s • (W[i.val]'i.isLt - c₀) = t • (W[j.val]'j.isLt - c₀) →
      i = j) →
    (∀ τ ∈ cellTris, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
    List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) cellTris ∧
    (⋃ τ ∈ cellTris, triHull2D τ) = P₀ ∧
    (∀ i j : Fin r,
      let τ_i := (c₀, W[i.val]'i.isLt,
        W[(i.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      let τ_j := (c₀, W[j.val]'j.isLt,
        W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
      triHull2D τ_i ∩ triHull2D τ_j =
        convexHull ℝ (({τ_i.1, τ_i.2.1, τ_i.2.2} : Set (ℝ × ℝ)) ∩ {τ_j.1, τ_j.2.1, τ_j.2.2})) ∧
    (∀ j : Fin r,
      let w₀ := W[j.val]'j.isLt
      let w₁ := W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      let m := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁
      let n_R := (w₁.2 - w₀.2, -(w₁.1 - w₀.1))
      m ∈ P₀ ∧ 0 < det2D (w₁ - w₀) (c₀ - w₀) ∧ ∀ δ : ℝ, 0 < δ → m + δ • n_R ∉ P₀) ∧
    (∀ (a b u_e v_e : ℝ × ℝ) (κ₀ : ℝ),
      a ≠ b → u_e ∈ W → v_e ∈ W → u_e ≠ v_e → 0 < κ₀ →
      v_e - u_e = κ₀ • (b - a) →
      P₀ ∩ segment ℝ a b = segment ℝ u_e v_e →
      (∀ x ∈ P₀, 0 ≤ det2D (b - a) (x - a)) →
      (∀ x ∈ P₀, det2D (b - a) (x - a) = 0 → x ∈ segment ℝ a b) →
      ∃! j : Fin r,
        let w₀ := W[j.val]'j.isLt
        let w₁ := W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        P₀ ∩ segment ℝ a b = segment ℝ w₀ w₁ ∧
        ∃ κ : ℝ, 0 < κ ∧ w₁ - w₀ = κ • (b - a)) :=
by
  have _ := hRotCCW
  intro P₀ r cellTris hc₀ hExt hSpokePos hSecCov hSecUniq hRayUniq
  have hr_pos : 0 < r := by dsimp [r]; omega

  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb h
    subst h
    rfl

  have hDetSwap : ∀ u v : ℝ × ℝ, det2D v u = -det2D u v := by
    intro u v
    dsimp [det2D]
    ring

  have hDetSelf : ∀ u : ℝ × ℝ, det2D u u = 0 := by
    intro u
    dsimp [det2D]
    ring

  have hDetZeroLeft : ∀ u : ℝ × ℝ, det2D (0 : ℝ × ℝ) u = 0 := by
    intro u
    simp [det2D]

  have hDetZeroRight : ∀ u : ℝ × ℝ, det2D u (0 : ℝ × ℝ) = 0 := by
    intro u
    simp [det2D]

  have hDetCyclic : ∀ A B D : ℝ × ℝ,
      det2D (B - A) (D - A) = det2D (D - B) (A - B) ∧
      det2D (B - A) (D - A) = det2D (A - D) (B - D) := by
    intro A B D
    constructor <;> simp [det2D] <;> ring

  have hDetAffComb : ∀ (u a x y : ℝ × ℝ) (α β : ℝ),
      α + β = 1 →
      det2D u ((α • x + β • y) - a) = α * det2D u (x - a) + β * det2D u (y - a) := by
    intro u a x y α β hab
    have hrew : (α • x + β • y) - a = (α • x + β • y) - (α + β) • a := by
      rw [hab, one_smul]
    rw [hrew]
    simp [det2D]
    ring

  have hHullNonneg : ∀ (S : Set (ℝ × ℝ)) (u a : ℝ × ℝ),
      (∀ p ∈ S, 0 ≤ det2D u (p - a)) →
      ∀ p ∈ convexHull ℝ S, 0 ≤ det2D u (p - a) := by
    intro S u a hS
    have hConv : Convex ℝ {p : ℝ × ℝ | 0 ≤ det2D u (p - a)} := by
      intro x hx y hy α β hα hβ hab
      change 0 ≤ det2D u ((α • x + β • y) - a)
      rw [hDetAffComb u a x y α β hab]
      exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
    exact convexHull_min hS hConv

  let nextIdx : Fin r → Fin r := fun j => ⟨(j.val + 1) % r, Nat.mod_lt _ hr_pos⟩

  have hNextNe : ∀ j : Fin r, (j.val + 1) % r ≠ j.val := by
    intro j
    by_cases hlt : j.val + 1 < r
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · have heq : j.val + 1 = r := by omega
      rw [heq, Nat.mod_self]
      dsimp [r] at heq
      omega

  have hEdgeStrict : ∀ (j m : Fin r),
      m.val ≠ j.val →
      m.val ≠ (j.val + 1) % r →
      0 < det2D (W[(j.val + 1) % r]'(Nat.mod_lt _ hr_pos) - W[j.val]'j.isLt)
            (W[m.val]'m.isLt - W[j.val]'j.isLt) := by
    intro j m hm0 hm1
    by_cases hlt : j.val + 1 < r
    · have hmod : (j.val + 1) % r = j.val + 1 := Nat.mod_eq_of_lt hlt
      have hWnext : W[(j.val + 1) % r]'(Nat.mod_lt _ hr_pos) = W[j.val + 1]'hlt :=
        hGetEq W _ _ _ hlt hmod
      rw [hWnext]
      have hm1' : m.val ≠ j.val + 1 := hmod ▸ hm1
      by_cases hmj : m.val < j.val
      · have hpos := hCCW m.val j.val (j.val + 1) hmj (by omega) hlt
        have hcyc := (hDetCyclic (W[m.val]'m.isLt) (W[j.val]'j.isLt) (W[j.val + 1]'hlt)).1
        linarith
      · have hj1m : j.val + 1 < m.val := by omega
        exact hCCW j.val (j.val + 1) m.val (by omega) hj1m m.isLt
    · have heq : j.val + 1 = r := by omega
      have hmod : (j.val + 1) % r = 0 := by rw [heq, Nat.mod_self]
      have hWnext : W[(j.val + 1) % r]'(Nat.mod_lt _ hr_pos) = W[0]'hr_pos :=
        hGetEq W _ _ _ hr_pos hmod
      rw [hWnext]
      have hm_ne0 : m.val ≠ 0 := hmod ▸ hm1
      have h0m : 0 < m.val := by omega
      have hmj : m.val < j.val := by omega
      have hpos := hCCW 0 m.val j.val h0m hmj j.isLt
      have hcyc := (hDetCyclic (W[0]'hr_pos) (W[m.val]'m.isLt) (W[j.val]'j.isLt)).2
      linarith

  have hEdgeHull : ∀ (j : Fin r), ∀ x ∈ P₀,
      0 ≤ det2D (W[(j.val + 1) % r]'(Nat.mod_lt _ hr_pos) - W[j.val]'j.isLt)
            (x - W[j.val]'j.isLt) := by
    intro j x hx
    refine hHullNonneg {w : ℝ × ℝ | w ∈ W} _ _ ?_ x hx
    intro w hw
    rcases List.mem_iff_getElem.mp hw with ⟨m_nat, hm_lt, rfl⟩
    let m : Fin r := ⟨m_nat, hm_lt⟩
    by_cases hm0 : m_nat = j.val
    · have hWm : W[m_nat]'hm_lt = W[j.val]'j.isLt := hGetEq W _ _ _ _ hm0
      rw [hWm, sub_self, hDetZeroRight]
    · by_cases hm1 : m_nat = (j.val + 1) % r
      · have hWm : W[m_nat]'hm_lt = W[(j.val + 1) % r]'(Nat.mod_lt _ hr_pos) :=
          hGetEq W _ _ _ _ hm1
        rw [hWm, hDetSelf]
      · exact le_of_lt (hEdgeStrict j m hm0 hm1)

  have hTriHullFwd : ∀ (A B D x : ℝ × ℝ),
      0 < det2D (B - A) (D - A) →
      x ∈ triHull2D (A, B, D) →
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ x - A = α • (B - A) + β • (D - A) := by
    intro A B D x hΔ hx
    let Δ : ℝ := det2D (B - A) (D - A)
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    let α : ℝ := det2D (x - A) (D - A) / Δ
    let β : ℝ := det2D (B - A) (x - A) / Δ
    have hRecons : x - A = α • (B - A) + β • (D - A) := by
      ext
      · dsimp only [α, β]
        simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          div_mul_eq_mul_div, ← add_div]
        rw [eq_div_iff hΔ_ne]
        dsimp only [Δ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      · dsimp only [α, β]
        simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
          div_mul_eq_mul_div, ← add_div]
        rw [eq_div_iff hΔ_ne]
        dsimp only [Δ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
    have hRemId : (1 - α - β) * Δ = det2D (D - B) (x - B) := by
      have hRemPoly : Δ - det2D (x - A) (D - A) - det2D (B - A) (x - A) =
          det2D (D - B) (x - B) := by
        dsimp only [Δ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      calc (1 - α - β) * Δ
          = Δ - (det2D (x - A) (D - A) / Δ) * Δ - (det2D (B - A) (x - A) / Δ) * Δ := by
            dsimp only [α, β]
            ring
        _ = Δ - det2D (x - A) (D - A) - det2D (B - A) (x - A) := by
            rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
        _ = det2D (D - B) (x - B) := hRemPoly
    have hAlphaNum : det2D (x - A) (D - A) = det2D (A - D) (x - D) := by
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    have hg1 : 0 ≤ det2D (B - A) (x - A) := by
      refine hHullNonneg ({A, B, D} : Set (ℝ × ℝ)) (B - A) A ?_ x hx
      intro p hp
      rcases hp with hp | hp | hp
      · rw [hp, sub_self, hDetZeroRight]
      · rw [hp, hDetSelf]
      · rw [hp]; exact le_of_lt hΔ
    have hg2 : 0 ≤ det2D (D - B) (x - B) := by
      refine hHullNonneg ({A, B, D} : Set (ℝ × ℝ)) (D - B) B ?_ x hx
      intro p hp
      rcases hp with hp | hp | hp
      · rw [hp, ← (hDetCyclic A B D).1]
        exact le_of_lt hΔ
      · rw [hp, sub_self, hDetZeroRight]
      · rw [hp, hDetSelf]
    have hg3 : 0 ≤ det2D (A - D) (x - D) := by
      refine hHullNonneg ({A, B, D} : Set (ℝ × ℝ)) (A - D) D ?_ x hx
      intro p hp
      rcases hp with hp | hp | hp
      · rw [hp, hDetSelf]
      · rw [hp, ← (hDetCyclic A B D).2]
        exact le_of_lt hΔ
      · rw [hp, sub_self, hDetZeroRight]
    have hα0 : 0 ≤ α := by
      dsimp only [α, Δ]
      rw [hAlphaNum]
      exact div_nonneg hg3 (le_of_lt hΔ)
    have hβ0 : 0 ≤ β := div_nonneg hg1 (le_of_lt hΔ)
    have hαβ1 : α + β ≤ 1 := by
      have hΔ_pos : 0 < Δ := hΔ
      nlinarith [hRemId, hg2, hΔ_pos]
    exact ⟨α, β, hα0, hβ0, hαβ1, hRecons⟩

  have hTriHullBwd : ∀ (A B D x : ℝ × ℝ) (α β : ℝ),
      0 ≤ α → 0 ≤ β → α + β ≤ 1 →
      x - A = α • (B - A) + β • (D - A) →
      x ∈ triHull2D (A, B, D) := by
    intro A B D x α β hα hβ hαβ hcomb
    let γ : ℝ := 1 - α - β
    have hγ : 0 ≤ γ := by dsimp [γ]; linarith
    have hx_bary : x = γ • A + α • B + β • D := by
      have h1 := congrArg Prod.fst hcomb
      have h2 := congrArg Prod.snd hcomb
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      dsimp only [γ]
      ext <;> simp only [Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
    have hA_mem : A ∈ triHull2D (A, B, D) := subset_convexHull ℝ _ (by simp)
    have hB_mem : B ∈ triHull2D (A, B, D) := subset_convexHull ℝ _ (by simp)
    have hD_mem : D ∈ triHull2D (A, B, D) := subset_convexHull ℝ _ (by simp)
    have hConv := convex_convexHull ℝ ({A, B, D} : Set (ℝ × ℝ))
    by_cases hsum0 : α + β = 0
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by dsimp [γ]; linarith
      rw [hx_bary, hα0, hβ0, hγ1]
      simpa using hA_mem
    · have hpos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
      have hne : α + β ≠ 0 := ne_of_gt hpos
      let q : ℝ × ℝ := (α / (α + β)) • B + (β / (α + β)) • D
      have hq_mem : q ∈ triHull2D (A, B, D) :=
        hConv hB_mem hD_mem (div_nonneg hα hpos.le) (div_nonneg hβ hpos.le)
          (by field_simp [hne])
      have hx_q : x = γ • A + (α + β) • q := by
        rw [hx_bary]
        dsimp only [q]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> field_simp [hne] <;> ring
      rw [hx_q]
      exact hConv hA_mem hq_mem hγ hpos.le (by dsimp [γ]; ring)

  have hTriIntPos : ∀ (A B D x : ℝ × ℝ),
      0 < det2D (B - A) (D - A) →
      x ∈ triInt2D (A, B, D) →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ x - A = α • (B - A) + β • (D - A) := by
    intro A B D x hΔ hx
    obtain ⟨α, β, hα0, hβ0, hαβ1, hcomb⟩ := hTriHullFwd A B D x hΔ hx.1
    have hx_bary : x = (1 - α - β) • A + α • B + β • D := by
      have h1 := congrArg Prod.fst hcomb
      have h2 := congrArg Prod.snd hcomb
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      ext <;> simp only [Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
    have hα_pos : 0 < α := by
      rcases eq_or_lt_of_le hα0 with rfl | hpos
      · exfalso
        have hx_seg : x ∈ segment ℝ D A := by
          refine ⟨β, 1 - β, hβ0, by linarith, by ring, ?_⟩
          rw [hx_bary]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> ring
        exact hx.2 (Or.inr hx_seg)
      · exact hpos
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ0 with rfl | hpos
      · exfalso
        have hx_seg : x ∈ segment ℝ A B := by
          refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
          rw [hx_bary]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> ring
        exact hx.2 (Or.inl (Or.inl hx_seg))
      · exact hpos
    exact ⟨α, β, hα_pos, hβ_pos, hcomb⟩

  let fanTri : Fin r → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun j =>
    (c₀, W[j.val]'j.isLt, W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))

  have hFanDet : ∀ τ ∈ cellTris, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨j, _, rfl⟩
    exact hSpokePos j

  have hFanDisj : List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) cellTris := by
    dsimp only [cellTris]
    refine List.pairwise_map.mpr ((List.nodup_finRange r).imp ?_)
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨α_i, β_i, hα_i, hβ_i, heq_i⟩ := hTriIntPos _ _ _ x (hSpokePos i) hxi
    obtain ⟨α_j, β_j, hα_j, hβ_j, heq_j⟩ := hTriIntPos _ _ _ x (hSpokePos j) hxj
    exact hij (hSecUniq i j α_i β_i α_j β_j hα_i hβ_i hα_j.le hβ_j.le (heq_i.symm.trans heq_j))

  have hFanUnion : (⋃ τ ∈ cellTris, triHull2D τ) = P₀ := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨τ, hτ, hxτ⟩
      rcases List.mem_map.mp hτ with ⟨j, _, rfl⟩
      refine convexHull_min ?_ (convex_convexHull ℝ {w : ℝ × ℝ | w ∈ W}) hxτ
      rintro p (rfl | rfl | rfl)
      · exact hc₀
      · exact subset_convexHull ℝ {w : ℝ × ℝ | w ∈ W} (List.getElem_mem _)
      · exact subset_convexHull ℝ {w : ℝ × ℝ | w ∈ W} (List.getElem_mem _)
    · intro x hx
      obtain ⟨j, α, β, hα0, hβ0, hcomb⟩ := hSecCov (x - c₀)
      let w₀ := W[j.val]'j.isLt
      let w₁ := W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      have hx_eq : x = c₀ + (α • (w₀ - c₀) + β • (w₁ - c₀)) := by
        have h1 := congrArg Prod.fst hcomb
        have h2 := congrArg Prod.snd hcomb
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
      have hDetFactor :
          det2D (w₁ - w₀) (x - w₀) = (1 - α - β) * det2D (w₀ - c₀) (w₁ - c₀) := by
        rw [hx_eq]
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hEdgeNonneg : 0 ≤ det2D (w₁ - w₀) (x - w₀) := hEdgeHull j x hx
      have hSpoke_j : 0 < det2D (w₀ - c₀) (w₁ - c₀) := hSpokePos j
      have hαβ1 : α + β ≤ 1 := by
        nlinarith [hDetFactor, hEdgeNonneg, hSpoke_j]
      have hx_tri : x ∈ triHull2D (fanTri j) :=
        hTriHullBwd c₀ w₀ w₁ x α β hα0 hβ0 hαβ1 hcomb
      have hmem_tris : fanTri j ∈ cellTris :=
        List.mem_map_of_mem (List.mem_finRange j)
      exact Set.mem_biUnion hmem_tris hx_tri

  have hSpokeRed : ∀ (k : Fin r) (x : ℝ × ℝ) (α_k β_k : ℝ),
      0 ≤ α_k → 0 ≤ β_k → α_k + β_k ≤ 1 →
      x - c₀ = α_k • (W[k.val]'k.isLt - c₀) +
        β_k • (W[(k.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - c₀) →
      ¬ (0 < α_k ∧ 0 < β_k) →
      ∃ (p_k : Fin r) (s_k : ℝ),
        0 ≤ s_k ∧ s_k ≤ 1 ∧
        W[p_k.val]'p_k.isLt ∈ ({(fanTri k).1, (fanTri k).2.1, (fanTri k).2.2} : Set (ℝ × ℝ)) ∧
        x - c₀ = s_k • (W[p_k.val]'p_k.isLt - c₀) := by
    intro k x α_k β_k hα0 hβ0 hαβ1 hcomb hnotBoth
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · refine ⟨nextIdx k, β_k, hβ0, by linarith, ?_, ?_⟩
      · exact Or.inr (Or.inr rfl)
      · rw [hcomb, zero_smul, zero_add]
    · have hβ_zero : β_k = 0 := by
        by_contra hβ_ne
        exact hnotBoth ⟨hα_pos, lt_of_le_of_ne hβ0 (Ne.symm hβ_ne)⟩
      refine ⟨k, α_k, hα0, by linarith, ?_, ?_⟩
      · exact Or.inr (Or.inl rfl)
      · rw [hcomb, hβ_zero, zero_smul, add_zero]

  have hFanInter : ∀ i j : Fin r,
      let τ_i := (c₀, W[i.val]'i.isLt,
        W[(i.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      let τ_j := (c₀, W[j.val]'j.isLt,
        W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
      triHull2D τ_i ∩ triHull2D τ_j =
        convexHull ℝ (({τ_i.1, τ_i.2.1, τ_i.2.2} : Set (ℝ × ℝ)) ∩ {τ_j.1, τ_j.2.1, τ_j.2.2}) := by
    intro i j τ_i τ_j
    let V_i : Set (ℝ × ℝ) := {τ_i.1, τ_i.2.1, τ_i.2.2}
    let V_j : Set (ℝ × ℝ) := {τ_j.1, τ_j.2.1, τ_j.2.2}
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right))
    by_cases hij : i = j
    · subst hij
      intro x hx
      simpa [triHull2D, V_i, V_j, τ_i, τ_j] using hx.1
    · intro x hx
      obtain ⟨α_i, β_i, hα_i0, hβ_i0, hαβ_i1, hcomb_i⟩ :=
        hTriHullFwd _ _ _ x (hSpokePos i) hx.1
      obtain ⟨α_j, β_j, hα_j0, hβ_j0, hαβ_j1, hcomb_j⟩ :=
        hTriHullFwd _ _ _ x (hSpokePos j) hx.2
      have hnot_i : ¬ (0 < α_i ∧ 0 < β_i) := fun ⟨h1, h2⟩ =>
        hij (hSecUniq i j α_i β_i α_j β_j h1 h2 hα_j0 hβ_j0 (hcomb_i.symm.trans hcomb_j))
      have hnot_j : ¬ (0 < α_j ∧ 0 < β_j) := fun ⟨h1, h2⟩ =>
        hij (hSecUniq j i α_j β_j α_i β_i h1 h2 hα_i0 hβ_i0 (hcomb_j.symm.trans hcomb_i)).symm
      obtain ⟨p_i, s_i, hs_i0, hs_i1, hp_i_mem, heq_si⟩ :=
        hSpokeRed i x α_i β_i hα_i0 hβ_i0 hαβ_i1 hcomb_i hnot_i
      obtain ⟨p_j, s_j, hs_j0, _, hp_j_mem, heq_sj⟩ :=
        hSpokeRed j x α_j β_j hα_j0 hβ_j0 hαβ_j1 hcomb_j hnot_j
      have hc₀_mem : c₀ ∈ V_i ∩ V_j := ⟨Or.inl rfl, Or.inl rfl⟩
      rcases eq_or_lt_of_le hs_i0 with rfl | hs_i_pos
      · rw [zero_smul] at heq_si
        have hx_c₀ : x = c₀ := sub_eq_zero.mp heq_si
        rw [hx_c₀]
        exact subset_convexHull ℝ (V_i ∩ V_j) hc₀_mem
      · have hWpi_ne : W[p_i.val]'p_i.isLt - c₀ ≠ 0 := by
          intro hzero
          have hsp := hSpokePos p_i
          rw [hzero, hDetZeroLeft] at hsp
          linarith
        have hxc₀_ne : x - c₀ ≠ 0 := by
          rw [heq_si]
          exact smul_ne_zero (ne_of_gt hs_i_pos) hWpi_ne
        have hs_j_ne : s_j ≠ 0 := by
          intro hs0
          rw [hs0, zero_smul] at heq_sj
          exact hxc₀_ne heq_sj
        have hs_j_pos : 0 < s_j := lt_of_le_of_ne hs_j0 (Ne.symm hs_j_ne)
        have hp_eq : p_i = p_j :=
          hRayUniq p_i p_j s_i s_j hs_i_pos hs_j_pos (heq_si.symm.trans heq_sj)
        have hWpi_Vj : W[p_i.val]'p_i.isLt ∈ V_j := by
          subst hp_eq
          exact hp_j_mem
        have hWpi_mem : W[p_i.val]'p_i.isLt ∈ V_i ∩ V_j := ⟨hp_i_mem, hWpi_Vj⟩
        have hx_seg : x = (1 - s_i) • c₀ + s_i • (W[p_i.val]'p_i.isLt) := by
          have h1 := congrArg Prod.fst heq_si
          have h2 := congrArg Prod.snd heq_si
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at h1 h2
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> linarith
        rw [hx_seg]
        exact (convex_convexHull ℝ (V_i ∩ V_j))
          (subset_convexHull ℝ (V_i ∩ V_j) hc₀_mem)
          (subset_convexHull ℝ (V_i ∩ V_j) hWpi_mem)
          (by linarith) hs_i_pos.le (by ring)

  have hMidOut : ∀ j : Fin r,
      let w₀ := W[j.val]'j.isLt
      let w₁ := W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      let m := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁
      let n_R := (w₁.2 - w₀.2, -(w₁.1 - w₀.1))
      m ∈ P₀ ∧ 0 < det2D (w₁ - w₀) (c₀ - w₀) ∧ ∀ δ : ℝ, 0 < δ → m + δ • n_R ∉ P₀ := by
    intro j w₀ w₁ m n_R
    have hm_in : m ∈ P₀ :=
      (convex_convexHull ℝ {w : ℝ × ℝ | w ∈ W})
        (subset_convexHull ℝ _ (List.getElem_mem _))
        (subset_convexHull ℝ _ (List.getElem_mem _))
        (by norm_num) (by norm_num) (by norm_num)
    have hDet_c : 0 < det2D (w₁ - w₀) (c₀ - w₀) := by
      rw [← (hDetCyclic c₀ w₀ w₁).1]
      exact hSpokePos j
    refine ⟨hm_in, hDet_c, ?_⟩
    intro δ hδ hin
    have hSqPos : 0 < (w₁.1 - w₀.1) ^ 2 + (w₁.2 - w₀.2) ^ 2 := by
      by_contra hle
      have hd1 : w₁.1 - w₀.1 = 0 := by
        nlinarith [sq_nonneg (w₁.1 - w₀.1), sq_nonneg (w₁.2 - w₀.2)]
      have hd2 : w₁.2 - w₀.2 = 0 := by
        nlinarith [sq_nonneg (w₁.1 - w₀.1), sq_nonneg (w₁.2 - w₀.2)]
      have hzero : det2D (w₁ - w₀) (c₀ - w₀) = 0 := by
        dsimp [det2D]
        rw [hd1, hd2]
        ring
      linarith [hDet_c, hzero]
    have hge : 0 ≤ det2D (w₁ - w₀) ((m + δ • n_R) - w₀) := hEdgeHull j (m + δ • n_R) hin
    have hneg_id : det2D (w₁ - w₀) ((m + δ • n_R) - w₀) =
        -δ * ((w₁.1 - w₀.1) ^ 2 + (w₁.2 - w₀.2) ^ 2) := by
      dsimp [m, n_R, det2D]
      ring
    have hlt : det2D (w₁ - w₀) ((m + δ • n_R) - w₀) < 0 := by
      rw [hneg_id]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) hSqPos
    linarith

  have hUniqueEdge : ∀ (a b u_e v_e : ℝ × ℝ) (κ₀ : ℝ),
      a ≠ b → u_e ∈ W → v_e ∈ W → u_e ≠ v_e → 0 < κ₀ →
      v_e - u_e = κ₀ • (b - a) →
      P₀ ∩ segment ℝ a b = segment ℝ u_e v_e →
      (∀ x ∈ P₀, 0 ≤ det2D (b - a) (x - a)) →
      (∀ x ∈ P₀, det2D (b - a) (x - a) = 0 → x ∈ segment ℝ a b) →
      ∃! j : Fin r,
        let w₀ := W[j.val]'j.isLt
        let w₁ := W[(j.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        P₀ ∩ segment ℝ a b = segment ℝ w₀ w₁ ∧
        ∃ κ : ℝ, 0 < κ ∧ w₁ - w₀ = κ • (b - a) := by
    intro a b u_e v_e κ₀ hab huW hvW huv hκ₀ hdir₀ hClip hNonneg hZeroSeg
    rcases List.mem_iff_getElem.mp huW with ⟨i₀_nat, hi₀_lt, hi₀_eq⟩
    rcases List.mem_iff_getElem.mp hvW with ⟨i₁_nat, hi₁_lt, hi₁_eq⟩
    let i₀ : Fin r := ⟨i₀_nat, hi₀_lt⟩
    let i₁ : Fin r := ⟨i₁_nat, hi₁_lt⟩
    have hi₀ : W[i₀.val]'i₀.isLt = u_e := hi₀_eq
    have hi₁ : W[i₁.val]'i₁.isLt = v_e := hi₁_eq
    have hi₀₁_ne : i₀ ≠ i₁ := by
      intro heq
      have hWeq : W[i₀.val]'i₀.isLt = W[i₁.val]'i₁.isLt :=
        hGetEq W i₀.val i₁.val i₀.isLt i₁.isLt (congrArg Fin.val heq)
      rw [hi₀, hi₁] at hWeq
      exact huv hWeq
    have hu_P₀ : u_e ∈ P₀ := subset_convexHull ℝ {w : ℝ × ℝ | w ∈ W} huW
    have hv_P₀ : v_e ∈ P₀ := subset_convexHull ℝ {w : ℝ × ℝ | w ∈ W} hvW
    have hu_ab : u_e ∈ segment ℝ a b := by
      have hu_uv : u_e ∈ segment ℝ u_e v_e := left_mem_segment ℝ u_e v_e
      rw [← hClip] at hu_uv
      exact hu_uv.2
    have hZero_u : det2D (b - a) (u_e - a) = 0 := by
      rcases hu_ab with ⟨α_u, β_u, _, _, hαβ_u, hcomb_u⟩
      have hcomb1 := congrArg Prod.fst hcomb_u
      have hcomb2 := congrArg Prod.snd hcomb_u
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hcomb1 hcomb2
      have hα_u : α_u = 1 - β_u := by linarith
      rw [hα_u] at hcomb1 hcomb2
      dsimp [det2D]
      rw [← hcomb1, ← hcomb2]
      ring
    have hScaleDet : ∀ x : ℝ × ℝ,
        det2D (v_e - u_e) (x - u_e) = κ₀ * det2D (b - a) (x - a) := by
      intro x
      have hshift : det2D (κ₀ • (b - a)) (x - u_e) =
          κ₀ * (det2D (b - a) (x - a) - det2D (b - a) (u_e - a)) := by
        simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [hdir₀, hshift, hZero_u, sub_zero]
    have hPosOther : ∀ m : Fin r, m ≠ i₀ → m ≠ i₁ →
        0 < det2D (v_e - u_e) (W[m.val]'m.isLt - u_e) := by
      intro m hm0 hm1
      let wm := W[m.val]'m.isLt
      have hwm_P₀ : wm ∈ P₀ := subset_convexHull ℝ _ (List.getElem_mem _)
      have hge_wm : 0 ≤ det2D (v_e - u_e) (wm - u_e) := by
        rw [hScaleDet wm]
        exact mul_nonneg hκ₀.le (hNonneg wm hwm_P₀)
      rcases lt_or_eq_of_le hge_wm with hpos | hzero
      · exact hpos
      · exfalso
        have hz_ba : det2D (b - a) (wm - a) = 0 := by
          have hz_prod : κ₀ * det2D (b - a) (wm - a) = 0 := by
            rw [← hScaleDet wm]
            exact hzero.symm
          exact (mul_eq_zero.mp hz_prod).resolve_left (ne_of_gt hκ₀)
        have hwm_uv : wm ∈ segment ℝ u_e v_e := by
          rw [← hClip]
          exact ⟨hwm_P₀, hZeroSeg wm hwm_P₀ hz_ba⟩
        have hcases := hExt wm (List.getElem_mem _) u_e hu_P₀ v_e hv_P₀ hwm_uv
        rcases hcases with heq_u | heq_v
        · rw [← hi₀] at heq_u
          have hidx := (hNodup.getElem_inj_iff (hi := m.isLt) (hj := i₀.isLt)).mp heq_u
          exact hm0 (Fin.ext hidx)
        · rw [← hi₁] at heq_v
          have hidx := (hNodup.getElem_inj_iff (hi := m.isLt) (hj := i₁.isLt)).mp heq_v
          exact hm1 (Fin.ext hidx)
    have hi₁_next : i₁.val = (i₀.val + 1) % r := by
      by_contra hne
      let m_star : Fin r := nextIdx i₀
      have hm_ne0 : m_star ≠ i₀ := fun h => hNextNe i₀ (congrArg Fin.val h)
      have hm_ne1 : m_star ≠ i₁ := fun h => hne (congrArg Fin.val h).symm
      have hpos1 : 0 < det2D (W[i₁.val]'i₁.isLt - W[i₀.val]'i₀.isLt)
          (W[m_star.val]'m_star.isLt - W[i₀.val]'i₀.isLt) := by
        rw [hi₀, hi₁]
        exact hPosOther m_star hm_ne0 hm_ne1
      have hpos2 : 0 < det2D (W[m_star.val]'m_star.isLt - W[i₀.val]'i₀.isLt)
          (W[i₁.val]'i₁.isLt - W[i₀.val]'i₀.isLt) :=
        hEdgeStrict i₀ i₁ (Fin.val_ne_of_ne hi₀₁_ne.symm) hne
      rw [hDetSwap] at hpos2
      linarith
    have hWi₀_next : W[(i₀.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) = v_e := by
      rw [hGetEq W ((i₀.val + 1) % r) i₁.val _ i₁.isLt hi₁_next.symm]
      exact hi₁
    refine ExistsUnique.intro i₀ ?_ ?_
    · dsimp only
      rw [hi₀, hWi₀_next]
      exact ⟨hClip, κ₀, hκ₀, hdir₀⟩
    · rintro j' ⟨hSeg', κ', hκ'_pos, hdir'⟩
      let w₀' := W[j'.val]'j'.isLt
      let w₁' := W[(j'.val + 1) % r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt))
      have hSegEq : segment ℝ w₀' w₁' = segment ℝ u_e v_e := hSeg'.symm.trans hClip
      have hw₀'_uv : w₀' ∈ segment ℝ u_e v_e := hSegEq ▸ left_mem_segment ℝ w₀' w₁'
      have hw₁'_uv : w₁' ∈ segment ℝ u_e v_e := hSegEq ▸ right_mem_segment ℝ w₀' w₁'
      have hw₀'_cases : w₀' = u_e ∨ w₀' = v_e :=
        hExt w₀' (List.getElem_mem _) u_e hu_P₀ v_e hv_P₀ hw₀'_uv
      have hw₁'_cases : w₁' = u_e ∨ w₁' = v_e :=
        hExt w₁' (List.getElem_mem _) u_e hu_P₀ v_e hv_P₀ hw₁'_uv
      have hw₀₁'_ne : w₀' ≠ w₁' := by
        intro heq
        have hidx := (hNodup.getElem_inj_iff (hi := j'.isLt)
          (hj := Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt))).mp heq
        exact hNextNe j' hidx.symm
      rcases hw₀'_cases with hw₀_u | hw₀_v
      · rw [← hi₀] at hw₀_u
        have hidx := (hNodup.getElem_inj_iff (hi := j'.isLt) (hj := i₀.isLt)).mp hw₀_u
        exact Fin.ext hidx
      · exfalso
        have hw₁_u : w₁' = u_e := by
          rcases hw₁'_cases with h1 | h1
          · exact h1
          · exact absurd (hw₀_v.trans h1.symm) hw₀₁'_ne
        have hsum_zero : (κ' + κ₀) • (b - a) = 0 := by
          have hdir'_w : w₁' - w₀' = κ' • (b - a) := hdir'
          rw [add_smul, ← hdir'_w, ← hdir₀, hw₀_v, hw₁_u]
          abel
        have hκ_sum_ne : κ' + κ₀ ≠ 0 := ne_of_gt (add_pos hκ'_pos hκ₀)
        have hba_zero : b - a = 0 := (smul_eq_zero.mp hsum_zero).resolve_left hκ_sum_ne
        exact hab (sub_eq_zero.mp hba_zero).symm

  exact ⟨hFanDet, hFanDisj, hFanUnion, hFanInter, hMidOut, hUniqueEdge⟩


theorem two_parabola_triangles_convex_cell_coning : ParabolaCellConeSpec :=
by
  intro M u₁ u₂ hM3 _hCCW_M hu₁_1 hu₁_21 hu₁_22 hDet₁ hu₂_1 hu₂_21 hu₂_22 hDet₂ hIntNe
  let P : Set (ℝ × ℝ) := triHull2D u₁ ∩ triHull2D u₂
  let edges₁ : List ((ℝ × ℝ) × (ℝ × ℝ)) := pccTriEdges u₁
  let edges₂ : List ((ℝ × ℝ) × (ℝ × ℝ)) := pccTriEdges u₂
  let V_cand : List (ℝ × ℝ) := pccCandVerts u₁ u₂
  let c_P : ℝ × ℝ := pccCentroid V_cand
  let W : List (ℝ × ℝ) := pccPolarSort V_cand

  obtain ⟨hVLen, hVNodup, hcP_int, hEdgeNe, hHalfP, hHalfInt, hZeroSeg, hBdryHit,
      hCandMem, hEdgeClip, hPHull⟩ :=
    two_tri_cramer_clip_and_ray_hull u₁ u₂ hDet₁ hDet₂ hIntNe

  obtain ⟨hNonParab, hSuppP⟩ :=
    parabola_cand_strict_supporting_functionals M u₁ u₂ hM3
      hu₁_1 hu₁_21 hu₁_22 hDet₁ hu₂_1 hu₂_21 hu₂_22 hDet₂

  have hSuppHull : ∀ v ∈ V_cand, ∃ a b c : ℝ,
      ∀ p ∈ convexHull ℝ {u : ℝ × ℝ | u ∈ V_cand},
        0 ≤ a * p.1 + b * p.2 + c ∧ (a * p.1 + b * p.2 + c = 0 ↔ p = v) := by
    intro v hv
    rw [← hPHull]
    exact hSuppP v hv

  obtain ⟨hPerm, hCCW_W, hSpokePos, hSecCov, hSecUniq, hRayUniq⟩ :=
    strict_extreme_pts_polar_sort_ccw_and_cones V_cand hVLen hVNodup hSuppHull

  have hWLen : 3 ≤ W.length := by
    rw [hPerm.length_eq]
    exact hVLen

  have hWNodup : W.Nodup := hPerm.nodup_iff.mpr hVNodup

  have hSetEq : ({w : ℝ × ℝ | w ∈ W} : Set (ℝ × ℝ)) = {w : ℝ × ℝ | w ∈ V_cand} := by
    ext w
    exact hPerm.mem_iff

  let P₀ : Set (ℝ × ℝ) := convexHull ℝ {w : ℝ × ℝ | w ∈ W}
  have hP₀_eq : P₀ = P := by
    dsimp only [P₀]
    rw [hSetEq, ← hPHull]

  have hcP_in_P : c_P ∈ P := ⟨hcP_int.1.1, hcP_int.2.1⟩
  have hcP_in_P₀ : c_P ∈ P₀ := hP₀_eq.symm ▸ hcP_in_P

  have hExt : ∀ w ∈ W, ∀ x ∈ P₀, ∀ y ∈ P₀, w ∈ segment ℝ x y → w = x ∨ w = y := by
    intro w hwW x hx₀ y hy₀ hseg
    have hwV : w ∈ V_cand := hPerm.mem_iff.mp hwW
    have hxP : x ∈ P := hP₀_eq ▸ hx₀
    have hyP : y ∈ P := hP₀_eq ▸ hy₀
    have hwP : w ∈ P := (hCandMem w).mp hwV |>.1
    obtain ⟨a₀, b₀, c₀_f, hℓ⟩ := hSuppP w hwV
    have hℓw : a₀ * w.1 + b₀ * w.2 + c₀_f = 0 := (hℓ w hwP).2.mpr rfl
    have hℓx_ge : 0 ≤ a₀ * x.1 + b₀ * x.2 + c₀_f := (hℓ x hxP).1
    have hℓy_ge : 0 ≤ a₀ * y.1 + b₀ * y.2 + c₀_f := (hℓ y hyP).1
    rcases hseg with ⟨α, β, hα, hβ, hαβ, hcomb⟩
    have hcomb1 : α * x.1 + β * y.1 = w.1 := by
      have := congrArg Prod.fst hcomb
      simpa using this
    have hcomb2 : α * x.2 + β * y.2 = w.2 := by
      have := congrArg Prod.snd hcomb
      simpa using this
    have hlin : α * (a₀ * x.1 + b₀ * x.2 + c₀_f) + β * (a₀ * y.1 + b₀ * y.2 + c₀_f) = 0 := by
      calc α * (a₀ * x.1 + b₀ * x.2 + c₀_f) + β * (a₀ * y.1 + b₀ * y.2 + c₀_f)
          = a₀ * (α * x.1 + β * y.1) + b₀ * (α * x.2 + β * y.2) + (α + β) * c₀_f := by ring
        _ = a₀ * w.1 + b₀ * w.2 + c₀_f := by rw [hcomb1, hcomb2, hαβ, one_mul]
        _ = 0 := hℓw
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      right
      rw [hβ1, zero_smul, one_smul, zero_add] at hcomb
      exact hcomb.symm
    · have hℓx_zero : a₀ * x.1 + b₀ * x.2 + c₀_f = 0 := by
        nlinarith [mul_nonneg hβ hℓy_ge]
      left
      exact ((hℓ x hxP).2.mp hℓx_zero).symm

  have hRotCCW : ∀ u : ℕ, u < W.length → StrictConvexCCW (rotList2D W u) :=
    fun u hu => strict_convex_ccw_parabola_and_chord_hull_split.2.1 W u hu hCCW_W

  obtain ⟨hFanDet, hFanDisj, hFanUnion, hFanInter, hMidOut, hUniqueEdge⟩ :=
    ccw_star_cone_fan_and_edge_matching W c_P hWLen hWNodup hCCW_W hRotCCW
      hcP_in_P₀ hExt hSpokePos hSecCov hSecUniq hRayUniq

  refine ⟨W, c_P, ?_⟩
  dsimp only [ParabolaCellConeData]
  refine ⟨hWLen, hWNodup, hCCW_W, hcP_int, ?_, ?_, ?_, ?_,
      hFanDet, hFanDisj, ?_, hFanInter⟩
  · intro w
    rw [hPerm.mem_iff]
    exact hCandMem w
  · intro w hwW hnotP
    exact hNonParab w (hPerm.mem_iff.mp hwW) hnotP
  · intro j
    let r := W.length
    have hr_pos : 0 < r := Nat.zero_lt_of_lt j.isLt
    let jp1 : ℕ := (j.val + 1) % r
    have hjp1 : jp1 < r := Nat.mod_lt _ hr_pos
    let w₀ : ℝ × ℝ := W[j.val]'j.isLt
    let w₁ : ℝ × ℝ := W[jp1]'hjp1
    have hj_ne : jp1 ≠ j.val := by
      dsimp only [jp1]
      by_cases hlt : j.val + 1 < r
      · rw [Nat.mod_eq_of_lt hlt]
        omega
      · have heq : j.val + 1 = r := by omega
        rw [heq, Nat.mod_self]
        dsimp only [r] at heq hWLen
        omega
    have hw₀_ne_w₁ : w₀ ≠ w₁ := by
      intro hEq
      have hidx := (hWNodup.getElem_inj_iff (hi := j.isLt) (hj := hjp1)).mp hEq
      exact hj_ne hidx.symm
    have hw₀_in_P : w₀ ∈ P :=
      (hCandMem w₀).mp (hPerm.mem_iff.mp (List.getElem_mem j.isLt)) |>.1
    have hw₁_in_P : w₁ ∈ P :=
      (hCandMem w₁).mp (hPerm.mem_iff.mp (List.getElem_mem hjp1)) |>.1
    let m : ℝ × ℝ := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁
    let n_R : ℝ × ℝ := (w₁.2 - w₀.2, -(w₁.1 - w₀.1))
    obtain ⟨hm_in_P₀, hDet_c, hm_out_P₀⟩ := hMidOut j
    have hm_in_P : m ∈ P := hP₀_eq ▸ hm_in_P₀
    have hm_out_P : ∀ δ : ℝ, 0 < δ → m + δ • n_R ∉ P := by
      intro δ hδ
      rw [← hP₀_eq]
      exact hm_out_P₀ δ hδ
    obtain ⟨e, he_mem, hZero_m⟩ := hBdryHit m hm_in_P n_R hm_out_P
    have hge₀ : 0 ≤ det2D (e.2 - e.1) (w₀ - e.1) := (hHalfP w₀).mp hw₀_in_P e he_mem
    have hge₁ : 0 ≤ det2D (e.2 - e.1) (w₁ - e.1) := (hHalfP w₁).mp hw₁_in_P e he_mem
    have hm_avg : det2D (e.2 - e.1) (m - e.1) =
        (1 / 2 : ℝ) * det2D (e.2 - e.1) (w₀ - e.1) +
        (1 / 2 : ℝ) * det2D (e.2 - e.1) (w₁ - e.1) := by
      dsimp only [m, det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
    have hZero₀ : det2D (e.2 - e.1) (w₀ - e.1) = 0 := by linarith
    have hZero₁ : det2D (e.2 - e.1) (w₁ - e.1) = 0 := by linarith
    have hw₀_seg : w₀ ∈ segment ℝ e.1 e.2 := (hZeroSeg e he_mem w₀ hw₀_in_P).mp hZero₀
    have hw₁_seg : w₁ ∈ segment ℝ e.1 e.2 := (hZeroSeg e he_mem w₁ hw₁_in_P).mp hZero₁
    obtain ⟨u_e, hu_mem, v_e, hv_mem, hClip, hDir⟩ :=
      hEdgeClip e he_mem ⟨w₀, hw₀_in_P, hw₀_seg⟩
    have hu_in_P₀ : u_e ∈ P₀ := by
      rw [hP₀_eq]
      exact (hCandMem u_e).mp hu_mem |>.1
    have hv_in_P₀ : v_e ∈ P₀ := by
      rw [hP₀_eq]
      exact (hCandMem v_e).mp hv_mem |>.1
    have hw₀_uv_seg : w₀ ∈ segment ℝ u_e v_e := hClip ▸ ⟨hw₀_in_P, hw₀_seg⟩
    have hw₁_uv_seg : w₁ ∈ segment ℝ u_e v_e := hClip ▸ ⟨hw₁_in_P, hw₁_seg⟩
    have hw₀_cases : w₀ = u_e ∨ w₀ = v_e :=
      hExt w₀ (List.getElem_mem j.isLt) u_e hu_in_P₀ v_e hv_in_P₀ hw₀_uv_seg
    have hw₁_cases : w₁ = u_e ∨ w₁ = v_e :=
      hExt w₁ (List.getElem_mem hjp1) u_e hu_in_P₀ v_e hv_in_P₀ hw₁_uv_seg
    have hu_ne_v : u_e ≠ v_e := by
      intro huv
      rcases hw₀_cases with h0 | h0 <;> rcases hw₁_cases with h1 | h1
      · exact hw₀_ne_w₁ (h0.trans h1.symm)
      · exact hw₀_ne_w₁ (h0.trans (huv.trans h1.symm))
      · exact hw₀_ne_w₁ (h0.trans (huv.symm.trans h1.symm))
      · exact hw₀_ne_w₁ (h0.trans h1.symm)
    obtain ⟨κ, hκ_pos, hκ_eq⟩ := hDir hu_ne_v
    rcases hw₀_cases with h0 | h0
    · rcases hw₁_cases with h1 | h1
      · exact absurd (h0.trans h1.symm) hw₀_ne_w₁
      · refine ⟨e, he_mem, ?_, κ, hκ_pos, ?_⟩
        · change P ∩ segment ℝ e.1 e.2 = segment ℝ w₀ w₁
          rw [h0, h1]
          exact hClip
        · change w₁ - w₀ = κ • (e.2 - e.1)
          rw [h0, h1]
          exact hκ_eq
    · rcases hw₁_cases with h1 | h1
      · exfalso
        have hw₁₀_eq : w₁ - w₀ = (-κ) • (e.2 - e.1) := by
          rw [h0, h1]
          calc u_e - v_e = -(v_e - u_e) := by abel
            _ = -(κ • (e.2 - e.1)) := by rw [hκ_eq]
            _ = (-κ) • (e.2 - e.1) := (neg_smul κ (e.2 - e.1)).symm
        have hcP_edge_pos : 0 < det2D (e.2 - e.1) (c_P - e.1) :=
          (hHalfInt c_P).mp hcP_int e he_mem
        have hDet_neg : det2D (w₁ - w₀) (c_P - w₀) =
            -κ * det2D (e.2 - e.1) (c_P - e.1) := by
          have hshift : det2D (e.2 - e.1) (c_P - w₀) =
              det2D (e.2 - e.1) (c_P - e.1) - det2D (e.2 - e.1) (w₀ - e.1) := by
            dsimp only [det2D]
            simp only [Prod.fst_sub, Prod.snd_sub]
            ring
          have hscale : det2D ((-κ) • (e.2 - e.1)) (c_P - w₀) =
              -κ * det2D (e.2 - e.1) (c_P - w₀) := by
            dsimp only [det2D]
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [hw₁₀_eq, hscale, hshift, hZero₀, sub_zero]
        have hlt_zero : det2D (w₁ - w₀) (c_P - w₀) < 0 := by
          rw [hDet_neg]
          nlinarith
        linarith [hDet_c, hlt_zero]
      · exact absurd (h0.trans h1.symm) hw₀_ne_w₁
  · intro e he_mem hTwoPts
    rcases hTwoPts with ⟨p, q, hpq, hp_mem, hq_mem⟩
    have he_ne : e.1 ≠ e.2 := hEdgeNe e he_mem
    obtain ⟨u_e, hu_mem, v_e, hv_mem, hClip, hDir⟩ := hEdgeClip e he_mem ⟨p, hp_mem⟩
    have hu_ne_v : u_e ≠ v_e := by
      intro huv
      rw [huv, segment_same ℝ v_e] at hClip
      have hp_eq : p = v_e := Set.mem_singleton_iff.mp (hClip ▸ hp_mem)
      have hq_eq : q = v_e := Set.mem_singleton_iff.mp (hClip ▸ hq_mem)
      exact hpq (hp_eq.trans hq_eq.symm)
    obtain ⟨κ₀, hκ₀_pos, hκ₀_eq⟩ := hDir hu_ne_v
    have hu_in_W : u_e ∈ W := hPerm.mem_iff.mpr hu_mem
    have hv_in_W : v_e ∈ W := hPerm.mem_iff.mpr hv_mem
    have hClip₀ : P₀ ∩ segment ℝ e.1 e.2 = segment ℝ u_e v_e := by
      rw [hP₀_eq]
      exact hClip
    have hNonneg₀ : ∀ x ∈ P₀, 0 ≤ det2D (e.2 - e.1) (x - e.1) := by
      intro x hx
      rw [hP₀_eq] at hx
      exact (hHalfP x).mp hx e he_mem
    have hZero₀ : ∀ x ∈ P₀, det2D (e.2 - e.1) (x - e.1) = 0 → x ∈ segment ℝ e.1 e.2 := by
      intro x hx hz
      rw [hP₀_eq] at hx
      exact (hZeroSeg e he_mem x hx).mp hz
    have hUniq := hUniqueEdge e.1 e.2 u_e v_e κ₀ he_ne hu_in_W hv_in_W hu_ne_v
      hκ₀_pos hκ₀_eq hClip₀ hNonneg₀ hZero₀
    have hHullW_eq : convexHull ℝ {w : ℝ × ℝ | w ∈ W} = triHull2D u₁ ∩ triHull2D u₂ := hP₀_eq
    dsimp only at hUniq
    rwa [hHullW_eq] at hUniq
  · rw [hFanUnion]
    exact hP₀_eq


theorem parabola_chord_barycentric_nudge_and_active_union (M : ℕ)
    (uTris₁ uTris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (hCCW : StrictConvexCCW (parabolaPoly M))
    (hTri₁ : IsParabolaChordTri M uTris₁)
    (hTri₂ : IsParabolaChordTri M uTris₂) :
    ParabolaTriGeomSpec M uTris₁ uTris₂ :=
by
  classical
  let _ := hCCW
  dsimp only [ParabolaTriGeomSpec]
  let C : List (ℝ × ℝ) := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ C}

  have hAff2 : ∀ (u a x y : ℝ × ℝ) (r s : ℝ), r + s = 1 →
      det2D u ((r • x + s • y) - a) = r * det2D u (x - a) + s * det2D u (y - a) := by
    intro u a x y r s hrs
    have hr : r = 1 - s := by linarith
    rw [hr]
    dsimp [det2D]
    ring

  have hAff3 : ∀ (u a x y z : ℝ × ℝ) (r s t : ℝ), r + s + t = 1 →
      det2D u ((r • x + s • y + t • z) - a) =
        r * det2D u (x - a) + s * det2D u (y - a) + t * det2D u (z - a) := by
    intro u a x y z r s t hrst
    have hr : r = 1 - s - t := by linarith
    rw [hr]
    dsimp [det2D]
    ring

  have hHalfConv : ∀ (u a : ℝ × ℝ), Convex ℝ {p : ℝ × ℝ | 0 ≤ det2D u (p - a)} := by
    intro u a x hx y hy r s hr hs hrs
    change 0 ≤ det2D u ((r • x + s • y) - a)
    rw [hAff2 u a x y r s hrs]
    exact add_nonneg (mul_nonneg hr hx) (mul_nonneg hs hy)

  have hHalfOpen : ∀ (u a : ℝ × ℝ), IsOpen {p : ℝ × ℝ | 0 < det2D u (p - a)} := by
    intro u a
    change IsOpen {p : ℝ × ℝ | 0 < u.1 * (p.2 - a.2) - u.2 * (p.1 - a.1)}
    exact isOpen_lt continuous_const
      ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const)))

  have hBaryMem : ∀ (A B D : ℝ × ℝ) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • A + β • B + γ • D ∈ triHull2D (A, B, D) := by
    intro A B D α β γ hα hβ hγ hsum
    have hA : A ∈ triHull2D (A, B, D) := subset_convexHull ℝ _ (by simp)
    have hB : B ∈ triHull2D (A, B, D) := subset_convexHull ℝ _ (by simp)
    have hD : D ∈ triHull2D (A, B, D) := subset_convexHull ℝ _ (by simp)
    have hConv : Convex ℝ (triHull2D (A, B, D)) := convex_convexHull ℝ _
    by_cases hbg : β + γ = 0
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      simpa [hα1, hβ0, hγ0] using hA
    · have hbg_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbg)
      let q : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • D
      have hq : q ∈ triHull2D (A, B, D) :=
        hConv hB hD (div_nonneg hβ hbg_pos.le) (div_nonneg hγ hbg_pos.le)
          (by field_simp [hbg_pos.ne'])
      have heq : α • A + β • B + γ • D = α • A + (β + γ) • q := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ hbg_pos.ne', mul_div_cancel₀ _ hbg_pos.ne', add_assoc]
      rw [heq]
      exact hConv hA hq hα hbg_pos.le (by linarith)

  let rotT : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun U => (U.2.1, U.2.2, U.1)

  have hRotDet : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      det2D ((rotT U).2.1 - (rotT U).1) ((rotT U).2.2 - (rotT U).1) =
        det2D (U.2.1 - U.1) (U.2.2 - U.1) := by
    intro U
    dsimp [rotT, det2D]
    ring

  have hRotHull : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      triHull2D (rotT U) = triHull2D U := by
    intro U
    dsimp only [rotT, triHull2D]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

  have hRotEdges : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      triEdges2D (rotT U) = triEdges2D U := by
    intro U
    dsimp only [rotT, triEdges2D]
    ext x
    simp only [Set.mem_union]
    tauto

  have hRotInt : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      triInt2D (rotT U) = triInt2D U := by
    intro U
    dsimp only [triInt2D]
    rw [hRotHull, hRotEdges]

  have hCramerSum : ∀ (A B D p : ℝ × ℝ),
      det2D (D - B) (p - B) + det2D (A - D) (p - D) + det2D (B - A) (p - A) =
        det2D (B - A) (D - A) := by
    intro A B D p
    dsimp [det2D]
    ring

  have hCramerRec : ∀ (A B D p : ℝ × ℝ),
      0 < det2D (B - A) (D - A) →
      (det2D (D - B) (p - B) / det2D (B - A) (D - A)) • A +
      (det2D (A - D) (p - D) / det2D (B - A) (D - A)) • B +
      (det2D (B - A) (p - A) / det2D (B - A) (D - A)) • D = p := by
    intro A B D p hΔ
    have hne : det2D (B - A) (D - A) ≠ 0 := ne_of_gt hΔ
    ext
    · change (det2D (D - B) (p - B) / det2D (B - A) (D - A)) * A.1 +
        (det2D (A - D) (p - D) / det2D (B - A) (D - A)) * B.1 +
        (det2D (B - A) (p - A) / det2D (B - A) (D - A)) * D.1 = p.1
      field_simp [hne]
      dsimp [det2D]
      ring
    · change (det2D (D - B) (p - B) / det2D (B - A) (D - A)) * A.2 +
        (det2D (A - D) (p - D) / det2D (B - A) (D - A)) * B.2 +
        (det2D (B - A) (p - A) / det2D (B - A) (D - A)) * D.2 = p.2
      field_simp [hne]
      dsimp [det2D]
      ring

  have hEdgeNonnegAB : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      ∀ p ∈ triHull2D U, 0 ≤ det2D (U.2.1 - U.1) (p - U.1) := by
    intro U hΔ
    refine convexHull_min ?_ (hHalfConv (U.2.1 - U.1) U.1)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · change 0 ≤ det2D (U.2.1 - U.1) (U.1 - U.1); dsimp [det2D]; linarith
    · change 0 ≤ det2D (U.2.1 - U.1) (U.2.1 - U.1); dsimp [det2D]; linarith
    · exact le_of_lt hΔ

  have hEdgeZeroAB : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      ∀ p ∈ triHull2D U,
        det2D (U.2.1 - U.1) (p - U.1) = 0 ↔ p ∈ segment ℝ U.1 U.2.1 := by
    intro U hΔ p hp
    let A := U.1
    let B := U.2.1
    let D := U.2.2
    let Δ := det2D (B - A) (D - A)
    have hΔ_pos : 0 < Δ := hΔ
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
    constructor
    · intro h0
      have hRot1_det : 0 < det2D ((rotT U).2.1 - (rotT U).1) ((rotT U).2.2 - (rotT U).1) := by
        rw [hRotDet]; exact hΔ
      have hRot2_det : 0 < det2D ((rotT (rotT U)).2.1 - (rotT (rotT U)).1)
          ((rotT (rotT U)).2.2 - (rotT (rotT U)).1) := by
        rw [hRotDet, hRotDet]; exact hΔ
      have hp1 : p ∈ triHull2D (rotT U) := by rwa [hRotHull]
      have hp2 : p ∈ triHull2D (rotT (rotT U)) := by rwa [hRotHull, hRotHull]
      have h2_nonneg : 0 ≤ det2D (D - B) (p - B) := hEdgeNonnegAB (rotT U) hRot1_det p hp1
      have h3_nonneg : 0 ≤ det2D (A - D) (p - D) := hEdgeNonnegAB (rotT (rotT U)) hRot2_det p hp2
      have hsum : det2D (D - B) (p - B) + det2D (A - D) (p - D) = Δ := by
        have hs := hCramerSum A B D p
        dsimp only [A, B, D, Δ] at hs ⊢
        linarith
      let θ : ℝ := det2D (A - D) (p - D) / Δ
      have hθ0 : 0 ≤ θ := div_nonneg h3_nonneg (le_of_lt hΔ_pos)
      have hθ1 : θ ≤ 1 := (div_le_one hΔ_pos).mpr (by linarith)
      have h1θ : 1 - θ = det2D (D - B) (p - B) / Δ := by
        dsimp only [θ]
        field_simp [hΔ_ne]
        linarith
      rw [segment_eq_image]
      refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
      have hrec := hCramerRec A B D p hΔ_pos
      change (det2D (D - B) (p - B) / Δ) • A + (θ) • B + (det2D (B - A) (p - A) / Δ) • D = p at hrec
      rw [← h1θ, show det2D (B - A) (p - A) = 0 from h0, zero_div, zero_smul, add_zero] at hrec
      exact hrec
    · intro hseg
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨θ, _, rfl⟩
      rw [hAff2 (U.2.1 - U.1) U.1 U.1 U.2.1 (1 - θ) θ (by ring)]
      dsimp [det2D]
      ring

  have hEdgeAll : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      ∀ p ∈ triHull2D U, ∀ a b : ℝ × ℝ,
        (a, b) ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)] →
        0 ≤ det2D (b - a) (p - a) ∧
        (det2D (b - a) (p - a) = 0 ↔ p ∈ segment ℝ a b) := by
    intro U hΔ p hp a b hab
    have hRot1_det : 0 < det2D ((rotT U).2.1 - (rotT U).1) ((rotT U).2.2 - (rotT U).1) := by
      rw [hRotDet]; exact hΔ
    have hRot2_det : 0 < det2D ((rotT (rotT U)).2.1 - (rotT (rotT U)).1)
        ((rotT (rotT U)).2.2 - (rotT (rotT U)).1) := by
      rw [hRotDet, hRotDet]; exact hΔ
    have hp1 : p ∈ triHull2D (rotT U) := by rwa [hRotHull]
    have hp2 : p ∈ triHull2D (rotT (rotT U)) := by rwa [hRotHull, hRotHull]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hEdgeNonnegAB U hΔ p hp, hEdgeZeroAB U hΔ p hp⟩
    · exact ⟨hEdgeNonnegAB (rotT U) hRot1_det p hp1, hEdgeZeroAB (rotT U) hRot1_det p hp1⟩
    · exact ⟨hEdgeNonnegAB (rotT (rotT U)) hRot2_det p hp2,
        hEdgeZeroAB (rotT (rotT U)) hRot2_det p hp2⟩

  have hTriIntIff : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      ∀ p : ℝ × ℝ, p ∈ triInt2D U ↔
        (0 < det2D (U.2.1 - U.1) (p - U.1) ∧
         0 < det2D (U.2.2 - U.2.1) (p - U.2.1) ∧
         0 < det2D (U.1 - U.2.2) (p - U.2.2)) := by
    intro U hΔ p
    have he1 : (U.1, U.2.1) ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)] := by simp
    have he2 : (U.2.1, U.2.2) ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)] := by simp
    have he3 : (U.2.2, U.1) ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)] := by simp
    constructor
    · rintro ⟨hp_hull, hp_not_edges⟩
      obtain ⟨h1_ge, h1_z⟩ := hEdgeAll U hΔ p hp_hull U.1 U.2.1 he1
      obtain ⟨h2_ge, h2_z⟩ := hEdgeAll U hΔ p hp_hull U.2.1 U.2.2 he2
      obtain ⟨h3_ge, h3_z⟩ := hEdgeAll U hΔ p hp_hull U.2.2 U.1 he3
      refine ⟨lt_of_le_of_ne h1_ge (fun h => hp_not_edges (Or.inl (Or.inl (h1_z.mp h.symm)))),
              lt_of_le_of_ne h2_ge (fun h => hp_not_edges (Or.inl (Or.inr (h2_z.mp h.symm)))),
              lt_of_le_of_ne h3_ge (fun h => hp_not_edges (Or.inr (h3_z.mp h.symm)))⟩
    · rintro ⟨h1_pos, h2_pos, h3_pos⟩
      let Δ := det2D (U.2.1 - U.1) (U.2.2 - U.1)
      have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
      have hp_hull : p ∈ triHull2D U := by
        have hrec := hCramerRec U.1 U.2.1 U.2.2 p hΔ
        have hsum := hCramerSum U.1 U.2.1 U.2.2 p
        have hsum1 :
            det2D (U.2.2 - U.2.1) (p - U.2.1) / Δ +
            det2D (U.1 - U.2.2) (p - U.2.2) / Δ +
            det2D (U.2.1 - U.1) (p - U.1) / Δ = 1 := by
          dsimp only [Δ]
          field_simp [hΔ_ne]
          linarith
        have hmem := hBaryMem U.1 U.2.1 U.2.2
          (det2D (U.2.2 - U.2.1) (p - U.2.1) / Δ)
          (det2D (U.1 - U.2.2) (p - U.2.2) / Δ)
          (det2D (U.2.1 - U.1) (p - U.1) / Δ)
          (div_nonneg (le_of_lt h2_pos) (le_of_lt hΔ))
          (div_nonneg (le_of_lt h3_pos) (le_of_lt hΔ))
          (div_nonneg (le_of_lt h1_pos) (le_of_lt hΔ))
          hsum1
        rwa [hrec] at hmem
      refine ⟨hp_hull, ?_⟩
      rintro ((hs1 | hs2) | hs3)
      · exact ne_of_gt h1_pos ((hEdgeAll U hΔ p hp_hull U.1 U.2.1 he1).2.mpr hs1)
      · exact ne_of_gt h2_pos ((hEdgeAll U hΔ p hp_hull U.2.1 U.2.2 he2).2.mpr hs2)
      · exact ne_of_gt h3_pos ((hEdgeAll U hΔ p hp_hull U.2.2 U.1 he3).2.mpr hs3)

  have hTriIntOpen : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) → IsOpen (triInt2D U) := by
    intro U hΔ
    have hEq : triInt2D U =
        ({p : ℝ × ℝ | 0 < det2D (U.2.1 - U.1) (p - U.1)} ∩
         {p : ℝ × ℝ | 0 < det2D (U.2.2 - U.2.1) (p - U.2.1)}) ∩
        {p : ℝ × ℝ | 0 < det2D (U.1 - U.2.2) (p - U.2.2)} := by
      ext p
      rw [hTriIntIff U hΔ p]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [hEq]
    exact ((hHalfOpen _ _).inter (hHalfOpen _ _)).inter (hHalfOpen _ _)

  have hSubCone : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      ∀ c ∈ triInt2D U, ∀ w₀ ∈ triHull2D U, ∀ w₁ ∈ triHull2D U,
        0 < det2D (w₀ - c) (w₁ - c) →
        triInt2D (c, w₀, w₁) ⊆ triInt2D U := by
    intro U hΔ c hc w₀ hw₀ w₁ hw₁ hΔ_sub p hp
    obtain ⟨hc1, hc2, hc3⟩ := (hTriIntIff U hΔ c).mp hc
    obtain ⟨hp1, hp2, hp3⟩ := (hTriIntIff (c, w₀, w₁) hΔ_sub p).mp hp
    let Δs := det2D (w₀ - c) (w₁ - c)
    have hΔs_ne : Δs ≠ 0 := ne_of_gt hΔ_sub
    let lam₀ := det2D (w₁ - w₀) (p - w₀) / Δs
    let lam₁ := det2D (c - w₁) (p - w₁) / Δs
    let lam₂ := det2D (w₀ - c) (p - c) / Δs
    have hlam₀ : 0 < lam₀ := div_pos hp2 hΔ_sub
    have hlam₁ : 0 < lam₁ := div_pos hp3 hΔ_sub
    have hlam₂ : 0 < lam₂ := div_pos hp1 hΔ_sub
    have hsum : lam₀ + lam₁ + lam₂ = 1 := by
      have hs := hCramerSum c w₀ w₁ p
      dsimp only [lam₀, lam₁, lam₂, Δs]
      field_simp [hΔs_ne]
      linarith
    have hp_eq : p = lam₀ • c + lam₁ • w₀ + lam₂ • w₁ := (hCramerRec c w₀ w₁ p hΔ_sub).symm
    have hw₀_1 := (hEdgeAll U hΔ w₀ hw₀ U.1 U.2.1 (by simp)).1
    have hw₀_2 := (hEdgeAll U hΔ w₀ hw₀ U.2.1 U.2.2 (by simp)).1
    have hw₀_3 := (hEdgeAll U hΔ w₀ hw₀ U.2.2 U.1 (by simp)).1
    have hw₁_1 := (hEdgeAll U hΔ w₁ hw₁ U.1 U.2.1 (by simp)).1
    have hw₁_2 := (hEdgeAll U hΔ w₁ hw₁ U.2.1 U.2.2 (by simp)).1
    have hw₁_3 := (hEdgeAll U hΔ w₁ hw₁ U.2.2 U.1 (by simp)).1
    rw [hTriIntIff U hΔ p, hp_eq]
    rw [hAff3 (U.2.1 - U.1) U.1 c w₀ w₁ lam₀ lam₁ lam₂ hsum,
        hAff3 (U.2.2 - U.2.1) U.2.1 c w₀ w₁ lam₀ lam₁ lam₂ hsum,
        hAff3 (U.1 - U.2.2) U.2.2 c w₀ w₁ lam₀ lam₁ lam₂ hsum]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

  have hNudgeAB : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      ∀ m ∈ openSegment ℝ U.1 U.2.1, ∀ v : ℝ × ℝ,
      0 < det2D (U.2.1 - U.1) v →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → m + δ • v ∈ triInt2D U := by
    intro U hΔ m hm v hv
    rcases hm with ⟨α, β, hα, hβ, hαβ, rfl⟩
    let A := U.1
    let B := U.2.1
    let D := U.2.2
    let Δ := det2D (B - A) (D - A)
    let Mv : ℝ := |det2D (D - B) v| + |det2D (A - D) v| + 1
    have hMv_pos : 0 < Mv := by
      dsimp only [Mv]
      linarith [abs_nonneg (det2D (D - B) v), abs_nonneg (det2D (A - D) v)]
    let δ₀ : ℝ := (min α β * Δ) / Mv
    have hδ₀_pos : 0 < δ₀ := div_pos (mul_pos (lt_min hα hβ) hΔ) hMv_pos
    refine ⟨δ₀, hδ₀_pos, ?_⟩
    intro δ hδ_pos hδ_lt
    have hδMv : δ * Mv < min α β * Δ := (lt_div_iff₀ hMv_pos).mp hδ_lt
    have hmin_α : min α β * Δ ≤ α * Δ := mul_le_mul_of_nonneg_right (min_le_left α β) (le_of_lt hΔ)
    have hmin_β : min α β * Δ ≤ β * Δ := mul_le_mul_of_nonneg_right (min_le_right α β) (le_of_lt hΔ)
    have h_v2 : -Mv < det2D (D - B) v := by
      dsimp only [Mv]
      linarith [neg_le_abs (det2D (D - B) v), abs_nonneg (det2D (A - D) v)]
    have h_v3 : -Mv < det2D (A - D) v := by
      dsimp only [Mv]
      linarith [neg_le_abs (det2D (A - D) v), abs_nonneg (det2D (D - B) v)]
    let p := (α • A + β • B) + δ • v
    have h1_eq : det2D (B - A) (p - A) = δ * det2D (B - A) v := by
      have hα_eq : α = 1 - β := by linarith
      dsimp only [p, A, B]
      rw [hα_eq]
      dsimp [det2D]
      ring
    have h2_eq : det2D (D - B) (p - B) = α * Δ + δ * det2D (D - B) v := by
      have hβ_eq : β = 1 - α := by linarith
      dsimp only [p, A, B, D, Δ]
      rw [hβ_eq]
      dsimp [det2D]
      ring
    have h3_eq : det2D (A - D) (p - D) = β * Δ + δ * det2D (A - D) v := by
      have hα_eq : α = 1 - β := by linarith
      dsimp only [p, A, B, D, Δ]
      rw [hα_eq]
      dsimp [det2D]
      ring
    rw [hTriIntIff U hΔ p]
    change 0 < det2D (B - A) (p - A) ∧ 0 < det2D (D - B) (p - B) ∧ 0 < det2D (A - D) (p - D)
    rw [h1_eq, h2_eq, h3_eq]
    exact ⟨mul_pos hδ_pos hv, by nlinarith, by nlinarith⟩

  have hLeftNudge : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ a b : ℝ × ℝ, (a, b) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] →
      ∀ m ∈ openSegment ℝ a b, ∀ v : ℝ × ℝ,
      0 < det2D (b - a) v →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → m + δ • v ∈ triInt2D T := by
    intro T hΔ a b hab m hm v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hNudgeAB T hΔ m hm v hv
    · have hRot1_det : 0 < det2D ((rotT T).2.1 - (rotT T).1) ((rotT T).2.2 - (rotT T).1) := by
        rw [hRotDet]; exact hΔ
      obtain ⟨δ₀, hδ₀, hN⟩ := hNudgeAB (rotT T) hRot1_det m hm v hv
      refine ⟨δ₀, hδ₀, fun δ h1 h2 => ?_⟩
      rw [← hRotInt T]
      exact hN δ h1 h2
    · have hRot2_det : 0 < det2D ((rotT (rotT T)).2.1 - (rotT (rotT T)).1)
          ((rotT (rotT T)).2.2 - (rotT (rotT T)).1) := by
        rw [hRotDet, hRotDet]; exact hΔ
      obtain ⟨δ₀, hδ₀, hN⟩ := hNudgeAB (rotT (rotT T)) hRot2_det m hm v hv
      refine ⟨δ₀, hδ₀, fun δ h1 h2 => ?_⟩
      rw [← hRotInt T, ← hRotInt (rotT T)]
      exact hN δ h1 h2

  have hMidExcl : ∀ w₀ ∈ convC, ∀ w₁ ∈ convC, w₀ ≠ w₁ →
      (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∉ C := by
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}
    have hE_conv : Convex ℝ E := by
      intro x hx y hy a b ha hb hab
      change (a * x.1 + b * y.1) ^ 2 ≤ a * x.2 + b * y.2
      have hx' : x.1 ^ 2 ≤ x.2 := hx
      have hy' : y.1 ^ 2 ≤ y.2 := hy
      have hdiff : 0 ≤ (a * x.1 ^ 2 + b * y.1 ^ 2) - (a * x.1 + b * y.1) ^ 2 := by
        have hid : (a * x.1 ^ 2 + b * y.1 ^ 2) - (a * x.1 + b * y.1) ^ 2 =
            a * b * (x.1 - y.1) ^ 2 + (1 - (a + b)) * (a * x.1 ^ 2 + b * y.1 ^ 2) := by ring
        rw [hid, hab, sub_self, zero_mul, add_zero]
        exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hlin : a * x.1 ^ 2 + b * y.1 ^ 2 ≤ a * x.2 + b * y.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      linarith
    have hC_sub_E : {p : ℝ × ℝ | p ∈ C} ⊆ E := by
      intro p hp
      rcases List.mem_ofFn.mp hp with ⟨m, rfl⟩
      change (m.val : ℝ) ^ 2 ≤ (m.val : ℝ) ^ 2
      exact le_rfl
    have hConv_sub_E : convC ⊆ E := convexHull_min hC_sub_E hE_conv
    intro w₀ hw₀ w₁ hw₁ hne hmem
    have hw₀E : w₀.1 ^ 2 ≤ w₀.2 := hConv_sub_E hw₀
    have hw₁E : w₁.1 ^ 2 ≤ w₁.2 := hConv_sub_E hw₁
    rcases List.mem_ofFn.mp hmem with ⟨m, hm_eq⟩
    have hm1 : (m.val : ℝ) = (1 / 2 : ℝ) * w₀.1 + (1 / 2 : ℝ) * w₁.1 :=
      congrArg Prod.fst hm_eq
    have hm2 : (m.val : ℝ) ^ 2 = (1 / 2 : ℝ) * w₀.2 + (1 / 2 : ℝ) * w₁.2 :=
      congrArg Prod.snd hm_eq
    have hsq0 : (w₀.1 - w₁.1) ^ 2 = 0 := by
      have hnonneg : 0 ≤ (w₀.1 - w₁.1) ^ 2 := sq_nonneg _
      nlinarith
    have hx_eq : w₀.1 = w₁.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hy_eq : w₀.2 = w₁.2 := by nlinarith
    exact hne (Prod.ext hx_eq hy_eq)

  have hBdryHalf : ∀ k : Fin M, ∀ p ∈ convC,
      0 ≤ det2D (parabolaPt2D ((k.val + 1) % M) - parabolaPt2D k.val)
                (p - parabolaPt2D k.val) := by
    intro k
    let p₀ := parabolaPt2D k.val
    let p₁ := parabolaPt2D ((k.val + 1) % M)
    refine convexHull_min ?_ (hHalfConv (p₁ - p₀) p₀)
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨m, rfl⟩
    change 0 ≤ det2D (p₁ - p₀) (parabolaPt2D m.val - p₀)
    by_cases hk1 : k.val + 1 < M
    · have hmod : (k.val + 1) % M = k.val + 1 := Nat.mod_eq_of_lt hk1
      have hfac : det2D (p₁ - p₀) (parabolaPt2D m.val - p₀) =
          ((m.val : ℝ) - (k.val : ℝ)) * ((m.val : ℝ) - ((k.val : ℝ) + 1)) := by
        dsimp only [p₀, p₁]
        rw [hmod]
        dsimp [parabolaPt2D, det2D]
        push_cast
        ring
      rw [hfac]
      rcases le_or_gt m.val k.val with hmk | hkm
      · have hmk_r : (m.val : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hmk
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hkm1 : k.val + 1 ≤ m.val := by omega
        have hkm1_r : (k.val : ℝ) + 1 ≤ (m.val : ℝ) := by exact_mod_cast hkm1
        exact mul_nonneg (by linarith) (by linarith)
    · have hkM : k.val + 1 = M := by omega
      have hmod : (k.val + 1) % M = 0 := by rw [hkM, Nat.mod_self]
      have hmk : m.val ≤ k.val := by omega
      have hmk_r : (m.val : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hmk
      have hfac : det2D (p₁ - p₀) (parabolaPt2D m.val - p₀) =
          (k.val : ℝ) * (m.val : ℝ) * ((k.val : ℝ) - (m.val : ℝ)) := by
        dsimp only [p₀, p₁]
        rw [hmod]
        dsimp [parabolaPt2D, det2D]
        ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)

  let triCent : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ :=
    fun U => (1 / 3 : ℝ) • U.1 + (1 / 3 : ℝ) • U.2.1 + (1 / 3 : ℝ) • U.2.2

  have hShrinkInt : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      ∀ p ∈ triHull2D U, ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      (1 - θ) • p + θ • triCent U ∈ triInt2D U := by
    intro U hΔ p hp θ hθ0 hθ1
    let c := triCent U
    let Δ := det2D (U.2.1 - U.1) (U.2.2 - U.1)
    have hc1 : det2D (U.2.1 - U.1) (c - U.1) = (1 / 3 : ℝ) * Δ := by
      dsimp [c, triCent, Δ, det2D]; ring
    have hc2 : det2D (U.2.2 - U.2.1) (c - U.2.1) = (1 / 3 : ℝ) * Δ := by
      dsimp [c, triCent, Δ, det2D]; ring
    have hc3 : det2D (U.1 - U.2.2) (c - U.2.2) = (1 / 3 : ℝ) * Δ := by
      dsimp [c, triCent, Δ, det2D]; ring
    have hp1 := (hEdgeAll U hΔ p hp U.1 U.2.1 (by simp)).1
    have hp2 := (hEdgeAll U hΔ p hp U.2.1 U.2.2 (by simp)).1
    have hp3 := (hEdgeAll U hΔ p hp U.2.2 U.1 (by simp)).1
    rw [hTriIntIff U hΔ ((1 - θ) • p + θ • c),
        hAff2 (U.2.1 - U.1) U.1 p c (1 - θ) θ (by ring),
        hAff2 (U.2.2 - U.2.1) U.2.1 p c (1 - θ) θ (by ring),
        hAff2 (U.1 - U.2.2) U.2.2 p c (1 - θ) θ (by ring),
        hc1, hc2, hc3]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

  have hCentInt : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) → triCent U ∈ triInt2D U := by
    intro U hΔ
    have h := hShrinkInt U hΔ U.1 (subset_convexHull ℝ _ (by simp)) 1 zero_lt_one le_rfl
    simpa using h

  have hParabNonVert : ∀ {a b : ℝ × ℝ}, a ∈ C → b ∈ C → a ≠ b → b.1 - a.1 ≠ 0 := by
    intro a b ha hb hab hdx
    rcases List.mem_ofFn.mp ha with ⟨ia, rfl⟩
    rcases List.mem_ofFn.mp hb with ⟨ib, rfl⟩
    have hx : (ib.val : ℝ) = (ia.val : ℝ) := by dsimp at hdx; linarith
    apply hab
    ext
    · exact hx.symm
    · dsimp; rw [hx]

  let E₂ : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    uTris₂.flatMap (fun u => [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)])

  have hE₂_nonVert : ∀ e ∈ E₂, e.2.1 - e.1.1 ≠ 0 := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨u, hu, he_u⟩
    obtain ⟨hu1, hu2, hu3, hu_det⟩ := hTri₂.2.2.2.2.2.1 u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_u
    rcases he_u with rfl | rfl | rfl
    · change u.2.1.1 - u.1.1 ≠ 0
      refine hParabNonVert hu1 hu2 (fun heq => ?_)
      rw [heq] at hu_det; dsimp [det2D] at hu_det; linarith
    · change u.2.2.1 - u.2.1.1 ≠ 0
      refine hParabNonVert hu2 hu3 (fun heq => ?_)
      rw [heq] at hu_det; dsimp [det2D] at hu_det; linarith
    · change u.1.1 - u.2.2.1 ≠ 0
      refine hParabNonVert hu3 hu1 (fun heq => ?_)
      rw [heq] at hu_det; dsimp [det2D] at hu_det; linarith

  have hFinAvoid : ∀ (bad : Finset ℝ) (r : ℝ), 0 < r →
      ∃ t : ℝ, 0 < t ∧ t < r ∧ t ∉ bad := by
    intro bad r hr
    let N : ℕ := bad.card + 1
    have hN_pos : 0 < (N : ℝ) + 1 := by positivity
    have hN_ne : (N : ℝ) + 1 ≠ 0 := ne_of_gt hN_pos
    have hr2_pos : 0 < r / 2 := half_pos hr
    have hr2_ne : r / 2 ≠ 0 := ne_of_gt hr2_pos
    let f : ℕ → ℝ := fun m => (r / 2) * (((m : ℝ) + 1) / ((N : ℝ) + 1))
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ hfeq
      have h1 : ((m₁ : ℝ) + 1) / ((N : ℝ) + 1) = ((m₂ : ℝ) + 1) / ((N : ℝ) + 1) :=
        mul_left_cancel₀ hr2_ne hfeq
      have h2 : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := by
        have := congrArg (· * ((N : ℝ) + 1)) h1
        simpa only [div_mul_cancel₀ _ hN_ne] using this
      have h3 : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
      exact Nat.cast_injective h3
    let cand : Finset ℝ := (Finset.range N).image f
    have hcard : bad.card < cand.card := by
      dsimp only [cand]
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
      dsimp only [N]
      omega
    obtain ⟨t, ht_cand, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    rcases Finset.mem_image.mp ht_cand with ⟨m, hm_range, rfl⟩
    have hm_lt : m < N := Finset.mem_range.mp hm_range
    have hm_r : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hm_lt
    have hfrac_pos : 0 < ((m : ℝ) + 1) / ((N : ℝ) + 1) := div_pos (by positivity) hN_pos
    have hfrac_lt1 : ((m : ℝ) + 1) / ((N : ℝ) + 1) < 1 :=
      (div_lt_one hN_pos).mpr (by linarith)
    refine ⟨f m, mul_pos hr2_pos hfrac_pos, ?_, ht_not⟩
    dsimp only [f]
    nlinarith

  have hVertDense : ∀ (i₁ : Fin uTris₁.length) (q : ℝ × ℝ),
      q ∈ triInt2D (uTris₁[i₁.val]'i₁.isLt) → ∀ ε : ℝ, 0 < ε →
      ∃ (i₂ : Fin uTris₂.length) (z : ℝ × ℝ),
        z ∈ triInt2D (uTris₁[i₁.val]'i₁.isLt) ∩ triInt2D (uTris₂[i₂.val]'i₂.isLt) ∧
        dist q z < ε := by
    intro i₁ q hq ε hε
    let u₁ := uTris₁[i₁.val]'i₁.isLt
    have hu₁_det : 0 < det2D (u₁.2.1 - u₁.1) (u₁.2.2 - u₁.1) :=
      (hTri₁.2.2.2.2.2.1 u₁ (List.getElem_mem i₁.isLt)).2.2.2
    obtain ⟨r₀, hr₀_pos, hBall⟩ := Metric.isOpen_iff.mp (hTriIntOpen u₁ hu₁_det) q hq
    let r : ℝ := min r₀ ε
    have hr_pos : 0 < r := lt_min hr₀_pos hε
    let tOfEdge : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
      fun e => e.1.2 - q.2 + ((q.1 - e.1.1) / (e.2.1 - e.1.1)) * (e.2.2 - e.1.2)
    let bad : Finset ℝ := E₂.toFinset.image tOfEdge
    obtain ⟨t, ht_pos, ht_lt, ht_not⟩ := hFinAvoid bad r hr_pos
    let z : ℝ × ℝ := (q.1, q.2 + t)
    have hdist_zq : dist z q = t := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [z, abs_of_pos ht_pos, le_of_lt ht_pos]
    have hz_u₁ : z ∈ triInt2D u₁ := by
      apply hBall
      rw [Metric.mem_ball, hdist_zq]
      exact lt_of_lt_of_le ht_lt (min_le_left r₀ ε)
    have hz_conv : z ∈ convC := by
      dsimp only [convC, C]
      rw [← hTri₁.2.2.2.2.1]
      exact Set.mem_biUnion (List.getElem_mem i₁.isLt) hz_u₁.1
    have hz_union₂ : z ∈ ⋃ u ∈ uTris₂, triHull2D u := by
      rw [hTri₂.2.2.2.2.1]
      exact hz_conv
    rcases Set.mem_iUnion₂.mp hz_union₂ with ⟨u₂, hu₂_mem, hz_hull₂⟩
    obtain ⟨k₂, hk₂, hk₂_eq⟩ := List.mem_iff_getElem.mp hu₂_mem
    let i₂ : Fin uTris₂.length := ⟨k₂, hk₂⟩
    have hu₂_eq : uTris₂[i₂.val]'i₂.isLt = u₂ := hk₂_eq
    have hz_not_edges₂ : z ∉ triEdges2D u₂ := by
      intro hz_ed
      have hex_e : ∃ e ∈ [(u₂.1, u₂.2.1), (u₂.2.1, u₂.2.2), (u₂.2.2, u₂.1)],
          z ∈ segment ℝ e.1 e.2 := by
        rcases hz_ed with (hs1 | hs2) | hs3
        · exact ⟨(u₂.1, u₂.2.1), by simp, hs1⟩
        · exact ⟨(u₂.2.1, u₂.2.2), by simp, hs2⟩
        · exact ⟨(u₂.2.2, u₂.1), by simp, hs3⟩
      rcases hex_e with ⟨e, he_tri, hz_seg⟩
      have he_E₂ : e ∈ E₂ := List.mem_flatMap.mpr ⟨u₂, hu₂_mem, he_tri⟩
      have hdx_ne : e.2.1 - e.1.1 ≠ 0 := hE₂_nonVert e he_E₂
      rw [segment_eq_image] at hz_seg
      rcases hz_seg with ⟨θ, _, hθ_eq⟩
      have hx_eq : (1 - θ) * e.1.1 + θ * e.2.1 = q.1 := congrArg Prod.fst hθ_eq
      have hy_eq : (1 - θ) * e.1.2 + θ * e.2.2 = q.2 + t := congrArg Prod.snd hθ_eq
      have hθ_val : θ = (q.1 - e.1.1) / (e.2.1 - e.1.1) :=
        (eq_div_iff hdx_ne).mpr (by linarith)
      have ht_eq : t = tOfEdge e := by
        dsimp only [tOfEdge]
        rw [← hθ_val]
        linarith
      exact ht_not (ht_eq ▸ Finset.mem_image_of_mem tOfEdge (List.mem_toFinset.mpr he_E₂))
    refine ⟨i₂, z, ⟨hz_u₁, ?_⟩, ?_⟩
    · rw [hu₂_eq]
      exact ⟨hz_hull₂, hz_not_edges₂⟩
    · rw [dist_comm, hdist_zq]
      exact lt_of_lt_of_le ht_lt (min_le_right r₀ ε)

  have hActNe : ∃ i₁ : Fin uTris₁.length, ∃ i₂ : Fin uTris₂.length,
      (triInt2D (uTris₁[i₁.val]'i₁.isLt) ∩ triInt2D (uTris₂[i₂.val]'i₂.isLt)).Nonempty := by
    let i₁ : Fin uTris₁.length := ⟨0, List.length_pos_of_ne_nil hTri₁.2.1⟩
    let u₁ := uTris₁[i₁.val]'i₁.isLt
    have hu₁_det : 0 < det2D (u₁.2.1 - u₁.1) (u₁.2.2 - u₁.1) :=
      (hTri₁.2.2.2.2.2.1 u₁ (List.getElem_mem i₁.isLt)).2.2.2
    obtain ⟨i₂, z, hz, _⟩ := hVertDense i₁ (triCent u₁) (hCentInt u₁ hu₁_det) 1 zero_lt_one
    exact ⟨i₁, i₂, z, hz⟩

  let I_act : Set (Fin uTris₁.length × Fin uTris₂.length) :=
    {p | (triInt2D (uTris₁[p.1.val]'p.1.isLt) ∩ triInt2D (uTris₂[p.2.val]'p.2.isLt)).Nonempty}
  let S_act : Set (ℝ × ℝ) :=
    ⋃ q ∈ I_act, triHull2D (uTris₁[q.1.val]'q.1.isLt) ∩ triHull2D (uTris₂[q.2.val]'q.2.isLt)

  have hClosedHull : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D u) := by
    intro u
    change IsClosed (convexHull ℝ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)))
    exact ((Set.toFinite ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ))).isCompact_convexHull (𝕜 := ℝ)).isClosed

  have hClosedSact : IsClosed S_act :=
    (Set.toFinite I_act).isClosed_biUnion
      (fun q _ => (hClosedHull _).inter (hClosedHull _))

  have hIntSubSact : ∀ i₁ : Fin uTris₁.length,
      triInt2D (uTris₁[i₁.val]'i₁.isLt) ⊆ S_act := by
    intro i₁ q hq
    rw [← hClosedSact.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨i₂, z, hz, hdist⟩ := hVertDense i₁ q hq ε hε
    refine ⟨z, ?_, hdist⟩
    exact Set.mem_biUnion (x := (i₁, i₂)) ⟨z, hz⟩ ⟨hz.1.1, hz.2.1⟩

  have hHullSubSact : ∀ i₁ : Fin uTris₁.length,
      triHull2D (uTris₁[i₁.val]'i₁.isLt) ⊆ S_act := by
    intro i₁ p hp
    let u₁ := uTris₁[i₁.val]'i₁.isLt
    have hu₁_det : 0 < det2D (u₁.2.1 - u₁.1) (u₁.2.2 - u₁.1) :=
      (hTri₁.2.2.2.2.2.1 u₁ (List.getElem_mem i₁.isLt)).2.2.2
    let c₁ := triCent u₁
    rw [← hClosedSact.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hd1_pos : 0 < dist p c₁ + 1 := by linarith [dist_nonneg (x := p) (y := c₁)]
    let θ : ℝ := min (1 / 2) (ε / (dist p c₁ + 1))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε hd1_pos)
    have hθ_le1 : θ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let w : ℝ × ℝ := (1 - θ) • p + θ • c₁
    have hw_int : w ∈ triInt2D u₁ := hShrinkInt u₁ hu₁_det p hp θ hθ_pos hθ_le1
    have hw_sact : w ∈ S_act := hIntSubSact i₁ hw_int
    have hsub_w : p - w = θ • (p - c₁) := by ext <;> dsimp [w] <;> ring
    have hdist_w : dist p w = θ * dist p c₁ := by
      rw [dist_eq_norm, hsub_w, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos), ← dist_eq_norm]
    have hθ_prod : θ * (dist p c₁ + 1) ≤ ε :=
      (le_div_iff₀ hd1_pos).mp (min_le_right _ _)
    refine ⟨w, hw_sact, ?_⟩
    rw [hdist_w]
    linarith

  have hActUnion : S_act = convC := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨q, _, hxq⟩
      dsimp only [convC, C]
      rw [← hTri₁.2.2.2.2.1]
      exact Set.mem_biUnion (List.getElem_mem q.1.isLt) hxq.1
    · intro x hx
      dsimp only [convC, C] at hx
      rw [← hTri₁.2.2.2.2.1] at hx
      rcases Set.mem_iUnion₂.mp hx with ⟨u₁, hu₁_mem, hxu₁⟩
      obtain ⟨k₁, hk₁, hk₁_eq⟩ := List.mem_iff_getElem.mp hu₁_mem
      let i₁ : Fin uTris₁.length := ⟨k₁, hk₁⟩
      apply hHullSubSact i₁
      simpa only [show uTris₁[i₁.val]'i₁.isLt = u₁ from hk₁_eq] using hxu₁

  exact ⟨fun U hΔ => ⟨hTriIntOpen U hΔ, hEdgeAll U hΔ, hSubCone U hΔ⟩,
         hLeftNudge, hMidExcl, hBdryHalf, hActNe, hActUnion⟩

