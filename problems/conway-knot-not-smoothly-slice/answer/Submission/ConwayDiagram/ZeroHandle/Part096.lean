import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part095

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1ls_square_and_star_cut_fans (p₀ : ℝ × ℝ) (P_rim : List (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ)
    (M_sub : ℕ) (tCut : Fin (M_sub + 1) → ℝ) (θ : ℝ → ℝ) :
    let M := P_rim.length
    let rimTri : Fin M → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
      (p₀, P_rim[r.val]'r.isLt, P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
    3 ≤ M →
    (∀ r : Fin M, 0 < det2D ((rimTri r).2.1 - p₀) ((rimTri r).2.2 - p₀)) →
    (∀ r : Fin M, ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      ρ (α₀ • p₀ + α₁ • (rimTri r).2.1 + α₂ • (rimTri r).2.2) = α₁ + α₂) →
    (∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      ∀ q ∈ triHull2D (rimTri r₁) ∩ triHull2D (rimTri r₂),
        q = p₀ ∨
        ((r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ p₀ (P_rim[r₂.val]'r₂.isLt)) ∨
        ((r₂.val + 1) % M = r₁.val ∧ q ∈ segment ℝ p₀ (P_rim[r₁.val]'r₁.isLt))) →
    4 ≤ M_sub →
    tCut 0 = 0 →
    tCut (Fin.last M_sub) = 1 →
    StrictMono tCut →
    θ 0 = 0 →
    θ 1 = 1 →
    StrictMonoOn θ (Set.Icc (0 : ℝ) 1) →
    (∀ s : Fin 4, ∃ a b : Fin (M_sub + 1),
      a.val < b.val ∧ tCut a = (s.val : ℝ) / 4 ∧ tCut b = ((s.val : ℝ) + 1) / 4) →
    (∀ r : Fin M, ∃ a b : Fin (M_sub + 1),
      a.val < b.val ∧ θ (tCut a) = (r.val : ℝ) / (M : ℝ) ∧ θ (tCut b) = ((r.val : ℝ) + 1) / (M : ℝ)) →
    (∀ m : Fin M_sub,
      (∃ s : Fin 4, (s.val : ℝ) / 4 ≤ tCut m.castSucc ∧ tCut m.succ ≤ ((s.val : ℝ) + 1) / 4) ∧
      (∃ r : Fin M, (r.val : ℝ) / (M : ℝ) ≤ θ (tCut m.castSucc) ∧ θ (tCut m.succ) ≤ ((r.val : ℝ) + 1) / (M : ℝ))) →
    let Z : Fin M_sub → ℝ × ℝ := fun m => sqPerimParam 1 (8 * tCut m.castSucc)
    let W : Fin M_sub → ℝ × ℝ := fun m => fc1cwPolyLoop2D P_rim (θ (tCut m.castSucc))
    let T_sq : Fin M_sub → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
      ((0, 0), Z m, Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)
    let T_dom : Fin M_sub → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
      (p₀, W m, W ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)
    (∀ m : Fin M_sub,
      Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ = sqPerimParam 1 (8 * tCut m.succ) ∧
      W ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ = fc1cwPolyLoop2D P_rim (θ (tCut m.succ))) ∧
    (∀ r : Fin M, ∀ u ∈ Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val : ℝ) + 1) / (M : ℝ)),
      let γ : ℝ := (M : ℝ) * u - (r.val : ℝ)
      fc1cwPolyLoop2D P_rim u =
        (1 - γ) • (P_rim[r.val]'r.isLt) +
        γ • (P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) ∧
    IsSquareTri2 (List.ofFn T_sq) ∧
    (∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
      ∀ p ∈ triHull2D (T_sq m₁) ∩ triHull2D (T_sq m₂),
        p = (0, 0) ∨
        ((m₁.val + 1) % M_sub = m₂.val ∧ p ∈ segment ℝ (0, 0) (Z m₂)) ∨
        ((m₂.val + 1) % M_sub = m₁.val ∧ p ∈ segment ℝ (0, 0) (Z m₁))) ∧
    (∀ m : Fin M_sub, ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      max (|(α₁ • Z m + α₂ • Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).1|)
          (|(α₁ • Z m + α₂ • Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).2|) = α₁ + α₂) ∧
    (∀ m : Fin M_sub, 0 < det2D ((T_dom m).2.1 - p₀) ((T_dom m).2.2 - p₀)) ∧
    (∀ m : Fin M_sub,
      (∃ r : Fin M, triHull2D (T_dom m) ⊆ triHull2D (rimTri r)) ∧
      (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        ρ (α₀ • p₀ + α₁ • (T_dom m).2.1 + α₂ • (T_dom m).2.2) = α₁ + α₂)) ∧
    (⋃ r : Fin M, triHull2D (rimTri r)) = (⋃ m : Fin M_sub, triHull2D (T_dom m)) ∧
    (∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
      ∀ q ∈ triHull2D (T_dom m₁) ∩ triHull2D (T_dom m₂),
        q = p₀ ∨
        ((m₁.val + 1) % M_sub = m₂.val ∧ q ∈ segment ℝ p₀ (W m₂)) ∨
        ((m₂.val + 1) % M_sub = m₁.val ∧ q ∈ segment ℝ p₀ (W m₁))) :=
by
  intro M rimTri hM3 hDet_rim hGauge_rim hInter_rim hMsub4 htCut0 htCutLast hStrictCut
    hθ0 hθ1 hStrictθ hQtrHits hRimHits hSubQtrRim Z W T_sq T_dom

  
  have hTriBary : ∀ (A B C q : ℝ × ℝ),
      q ∈ triHull2D (A, B, C) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • A + α₁ • B + α₂ • C := by
    intro A B C q
    constructor
    · intro hq
      let S : Set (ℝ × ℝ) :=
        {z | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          z = α₀ • A + α₁ • B + α₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S := by
        rintro x ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
          y ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, rfl⟩ a b ha hb hab
        refine ⟨a * α₀ + b * β₀, a * α₁ + b * β₁, a * α₂ + b * β₂,
          add_nonneg (mul_nonneg ha hα₀) (mul_nonneg hb hβ₀),
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hβ₁),
          add_nonneg (mul_nonneg ha hα₂) (mul_nonneg hb hβ₂),
          by linear_combination a * hα + b * hβ + hab, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      have hH_conv : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using hA
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have h12_ne : α₁ + α₂ ≠ 0 := ne_of_gt h12_pos
        let w : ℝ × ℝ := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
        have hw_mem : w ∈ triHull2D (A, B, C) :=
          hH_conv hB hC (div_nonneg hα₁ (le_of_lt h12_pos))
            (div_nonneg hα₂ (le_of_lt h12_pos)) (by field_simp)
        have hEq : α₀ • A + α₁ • B + α₂ • C = α₀ • A + (α₁ + α₂) • w := by
          dsimp only [w]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp <;> ring
        rw [hEq]
        exact hH_conv hA hw_mem hα₀ (le_of_lt h12_pos) (by linarith)

  have hBaryUniq : ∀ {A B C : ℝ × ℝ} {α₀ α₁ α₂ β₀ β₁ β₂ : ℝ},
      det2D (B - A) (C - A) ≠ 0 →
      α₀ + α₁ + α₂ = 1 →
      β₀ + β₁ + β₂ = 1 →
      α₀ • A + α₁ • B + α₂ • C = β₀ • A + β₁ • B + β₂ • C →
      α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
    intro A B C α₀ α₁ α₂ β₀ β₁ β₂ hdet hα hβ hEq
    have h1 : α₀ * A.1 + α₁ * B.1 + α₂ * C.1 = β₀ * A.1 + β₁ * B.1 + β₂ * C.1 := by
      simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hEq
    have h2 : α₀ * A.2 + α₁ * B.2 + α₂ * C.2 = β₀ * A.2 + β₁ * B.2 + β₂ * C.2 := by
      simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hEq
    have hd1 : (α₁ - β₁) * det2D (B - A) (C - A) = 0 := by
      dsimp [det2D]
      linear_combination
        (C.2 - A.2) * h1 - (C.1 - A.1) * h2 -
          ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hα +
          ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hβ
    have hd2 : (α₂ - β₂) * det2D (B - A) (C - A) = 0 := by
      dsimp [det2D]
      linear_combination
        -(B.2 - A.2) * h1 + (B.1 - A.1) * h2 +
          ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hα -
          ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hβ
    have hα₁ : α₁ = β₁ := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hdet)
    have hα₂ : α₂ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_right hdet)
    exact ⟨by linarith, hα₁, hα₂⟩

  
  have htCut_Icc : ∀ i : Fin (M_sub + 1), tCut i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [← htCut0]; exact hStrictCut.monotone (Fin.zero_le i)
    · rw [← htCutLast]; exact hStrictCut.monotone (Fin.le_last i)

  have hStrict_θCut : StrictMono (fun i : Fin (M_sub + 1) => θ (tCut i)) := by
    intro i j hij
    exact hStrictθ (htCut_Icc i) (htCut_Icc j) (hStrictCut hij)

  have hGetEq : ∀ {i j : ℕ} (hi : i < P_rim.length) (hj : j < P_rim.length),
      i = j → P_rim[i]'hi = P_rim[j]'hj := by
    rintro i j hi hj rfl
    rfl

  have hPolyEvalAt : ∀ (u : ℝ) (k₀ : ℕ) (hk₀ : k₀ < M) (α₀ : ℝ),
      min (M - 1) (Int.floor ((M : ℝ) * (u - (Int.floor u : ℝ)))).toNat = k₀ →
      (M : ℝ) * (u - (Int.floor u : ℝ)) - (k₀ : ℝ) = α₀ →
      fc1cwPolyLoop2D P_rim u =
        (1 - α₀) • (P_rim[k₀]'hk₀) +
        α₀ • (P_rim[(k₀ + 1) % M]'(Nat.mod_lt _ (by omega))) := by
    intro u k₀ hk₀ α₀ hk_eq hα_eq
    have hM_ne0 : P_rim.length ≠ 0 := by change M ≠ 0; omega
    simp only [fc1cwPolyLoop2D, hM_ne0, ↓reduceDIte]
    have hk_eq' :
        min (P_rim.length - 1) (Int.floor ((P_rim.length : ℝ) * (u - (Int.floor u : ℝ)))).toNat =
          k₀ := hk_eq
    have h1 := hGetEq (by omega) hk₀ hk_eq'
    have h2 := hGetEq (Nat.mod_lt _ (Nat.pos_of_ne_zero hM_ne0)) (Nat.mod_lt _ (by omega))
      (congrArg (fun x => (x + 1) % P_rim.length) hk_eq')
    rw [h1, h2]
    have hα' :
        (P_rim.length : ℝ) * (u - (Int.floor u : ℝ)) -
          ((min (P_rim.length - 1)
            (Int.floor ((P_rim.length : ℝ) * (u - (Int.floor u : ℝ)))).toNat : ℕ) : ℝ) = α₀ := by
      change (M : ℝ) * (u - (Int.floor u : ℝ)) -
        ((min (M - 1) (Int.floor ((M : ℝ) * (u - (Int.floor u : ℝ)))).toNat : ℕ) : ℝ) = α₀
      rw [hk_eq]
      exact hα_eq
    rw [hα']

  have hPoly2DSeg : ∀ r : Fin M, ∀ u ∈ Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val : ℝ) + 1) / (M : ℝ)),
      let γ : ℝ := (M : ℝ) * u - (r.val : ℝ)
      fc1cwPolyLoop2D P_rim u =
        (1 - γ) • (P_rim[r.val]'r.isLt) +
        γ • (P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
    intro r u hu γ
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hu0 : 0 ≤ u := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)) hu.1
    have hr1_le_M : ((r.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast r.isLt
    rcases lt_or_eq_of_le hu.2 with hu_lt | rfl
    · 
      have hu_lt1 : u < 1 :=
        lt_of_lt_of_le hu_lt ((div_le_one hM_pos).mpr hr1_le_M)
      have hfl_u : Int.floor u = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by norm_num; exact hu0, by norm_num; exact hu_lt1⟩
      have hs_lo : (r.val : ℝ) ≤ (M : ℝ) * (u - (Int.floor u : ℝ)) := by
        rw [hfl_u, Int.cast_zero, sub_zero]
        have hmul := mul_le_mul_of_nonneg_left hu.1 (le_of_lt hM_pos)
        have hdiv : (M : ℝ) * ((r.val : ℝ) / (M : ℝ)) = (r.val : ℝ) := mul_div_cancel₀ _ hM_ne
        linarith
      have hs_hi : (M : ℝ) * (u - (Int.floor u : ℝ)) < (r.val : ℝ) + 1 := by
        rw [hfl_u, Int.cast_zero, sub_zero]
        have hmul := mul_lt_mul_of_pos_left hu_lt hM_pos
        have hdiv : (M : ℝ) * (((r.val : ℝ) + 1) / (M : ℝ)) = (r.val : ℝ) + 1 :=
          mul_div_cancel₀ _ hM_ne
        linarith
      have hfl_s : Int.floor ((M : ℝ) * (u - (Int.floor u : ℝ))) = (r.val : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by simpa using hs_lo, by simpa using hs_hi⟩
      have hk_eq : min (M - 1) (Int.floor ((M : ℝ) * (u - (Int.floor u : ℝ)))).toNat = r.val := by
        rw [hfl_s, Int.toNat_natCast]
        exact min_eq_right (by omega)
      exact hPolyEvalAt u r.val r.isLt γ hk_eq (by rw [hfl_u, Int.cast_zero, sub_zero])
    · 
      have hγ1 : γ = 1 := by
        dsimp only [γ]; field_simp; ring
      rw [hγ1, sub_self, zero_smul, zero_add, one_smul]
      by_cases hr1 : r.val + 1 < M
      · 
        have hu_lt1 : ((r.val : ℝ) + 1) / (M : ℝ) < 1 := by
          rw [div_lt_one hM_pos]
          exact_mod_cast hr1
        have hfl_u : Int.floor (((r.val : ℝ) + 1) / (M : ℝ)) = 0 := by
          rw [Int.floor_eq_iff]
          exact ⟨by norm_num; exact hu0, by norm_num; exact hu_lt1⟩
        have hs_eq : (M : ℝ) * ((((r.val : ℝ) + 1) / (M : ℝ)) -
            (Int.floor (((r.val : ℝ) + 1) / (M : ℝ)) : ℝ)) = ((r.val + 1 : ℕ) : ℝ) := by
          rw [hfl_u, Int.cast_zero, sub_zero]; push_cast; field_simp
        have hk_eq : min (M - 1)
            (Int.floor ((M : ℝ) * ((((r.val : ℝ) + 1) / (M : ℝ)) -
              (Int.floor (((r.val : ℝ) + 1) / (M : ℝ)) : ℝ)))).toNat = r.val + 1 := by
          rw [hs_eq, Int.floor_natCast, Int.toNat_natCast]
          exact min_eq_right (by omega)
        have hmod_eq : (r.val + 1) % M = r.val + 1 := Nat.mod_eq_of_lt hr1
        rw [hPolyEvalAt _ (r.val + 1) hr1 0 hk_eq (by rw [hs_eq, sub_self])]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact hGetEq hr1 _ hmod_eq.symm
      · 
        have hr1_eq : r.val + 1 = M := by omega
        have hu_eq1 : ((r.val : ℝ) + 1) / (M : ℝ) = 1 := by
          have : (r.val : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hr1_eq
          rw [this, div_self hM_ne]
        have hmod_eq : (r.val + 1) % M = 0 := by rw [hr1_eq, Nat.mod_self]
        rw [hu_eq1, hPolyEvalAt 1 0 (by omega) 0 (by simp) (by simp)]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact hGetEq (by omega) _ hmod_eq.symm

  have hPoly01 : fc1cwPolyLoop2D P_rim 0 = fc1cwPolyLoop2D P_rim 1 := by
    have hM_pos_nat : 0 < M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have h0 := hPoly2DSeg ⟨0, hM_pos_nat⟩ 0 ⟨by simp, by positivity⟩
    dsimp only at h0
    have h0' : fc1cwPolyLoop2D P_rim 0 = P_rim[0]'hM_pos_nat := by
      rw [h0]; simp
    have hlast : M - 1 < M := by omega
    have h1_mem : (1 : ℝ) ∈ Set.Icc (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ((((M - 1 : ℕ) : ℝ) + 1) / (M : ℝ)) := by
      have hnum : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (show (M - 1) + 1 = M by omega)
      refine ⟨?_, ?_⟩
      · rw [div_le_one hM_pos]; linarith
      · rw [hnum, div_self hM_ne]
    have h1 := hPoly2DSeg ⟨M - 1, hlast⟩ 1 h1_mem
    dsimp only at h1
    have hγ1 : (M : ℝ) * 1 - ((M - 1 : ℕ) : ℝ) = 1 := by
      have hnum : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (show (M - 1) + 1 = M by omega)
      linarith
    have hmod : (M - 1 + 1) % M = 0 := by
      rw [show M - 1 + 1 = M by omega, Nat.mod_self]
    rw [h0', h1, hγ1, sub_self, zero_smul, zero_add, one_smul]
    exact hGetEq _ _ hmod.symm

  have hSqSeg : ∀ s : Fin 4, ∀ t ∈ Set.Icc ((s.val : ℝ) / 4) (((s.val : ℝ) + 1) / 4),
      let σ : ℝ := 4 * t - (s.val : ℝ)
      sqPerimParam 1 (8 * t) =
        (1 - σ) • stdCorner2 s + σ • stdCorner2 ⟨(s.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
    intro s t ht σ
    have h1_not_le : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hdiv8 : (8 * t) / (8 * (1 : ℝ)) = t := by ring
    fin_cases s
    · 
      have ht' : 0 ≤ t ∧ t ≤ 1 / 4 := by simpa [Set.mem_Icc] using ht
      have hfl : Int.floor t = 0 := by
        rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hσ_eq : σ = 4 * t := by dsimp [σ]; norm_num
      rw [hσ_eq]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte, hdiv8, hfl, Int.cast_zero, mul_zero, sub_zero]
        split_ifs with h1 h2 h3
        · dsimp [stdCorner2]; (ext <;> simp); ring
        · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte]
        have hfl4 : Int.floor ((8 * (1 / 4 : ℝ)) / (8 * 1)) = 0 := by
          rw [show (8 * (1 / 4 : ℝ)) / (8 * 1) = 1 / 4 by ring, Int.floor_eq_iff]; norm_num
        rw [hfl4]
        dsimp [stdCorner2]
        norm_num
    · 
      have ht' : (1 : ℝ) / 4 ≤ t ∧ t ≤ 1 / 2 := by
        rcases ht with ⟨h1, h2⟩
        exact ⟨by simpa using h1, by norm_num at h2 ⊢; exact h2⟩
      have hfl : Int.floor t = 0 := by
        rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hσ_eq : σ = 4 * t - 1 := by dsimp [σ]; norm_num
      rw [hσ_eq]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte, hdiv8, hfl, Int.cast_zero, mul_zero, sub_zero]
        split_ifs with h1 h2 h3
        · exfalso; linarith
        · dsimp [stdCorner2]; (ext <;> simp); ring
        · exfalso; linarith
        · exfalso; linarith
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte]
        have hfl2 : Int.floor ((8 * (1 / 2 : ℝ)) / (8 * 1)) = 0 := by
          rw [show (8 * (1 / 2 : ℝ)) / (8 * 1) = 1 / 2 by ring, Int.floor_eq_iff]; norm_num
        rw [hfl2]
        dsimp [stdCorner2]
        norm_num
    · 
      have ht' : (1 : ℝ) / 2 ≤ t ∧ t ≤ 3 / 4 := by
        rcases ht with ⟨h1, h2⟩
        exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
      have hfl : Int.floor t = 0 := by
        rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hσ_eq : σ = 4 * t - 2 := rfl
      rw [hσ_eq]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte, hdiv8, hfl, Int.cast_zero, mul_zero, sub_zero]
        split_ifs with h1 h2 h3
        · exfalso; linarith
        · exfalso; linarith
        · dsimp [stdCorner2]; ext <;> simp <;> ring
        · exfalso; linarith
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte]
        have hfl3 : Int.floor ((8 * (3 / 4 : ℝ)) / (8 * 1)) = 0 := by
          rw [show (8 * (3 / 4 : ℝ)) / (8 * 1) = 3 / 4 by ring, Int.floor_eq_iff]; norm_num
        rw [hfl3]
        dsimp [stdCorner2]
        norm_num
    · 
      have ht' : (3 : ℝ) / 4 ≤ t ∧ t ≤ 1 := by
        rcases ht with ⟨h1, h2⟩
        exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
      have hσ_eq : σ = 4 * t - 3 := rfl
      rw [hσ_eq]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · have hfl : Int.floor t = 0 := by
          rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
        simp only [sqPerimParam, h1_not_le, ↓reduceIte, hdiv8, hfl, Int.cast_zero, mul_zero, sub_zero]
        split_ifs with h1 h2 h3
        · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
        · dsimp [stdCorner2]; ext <;> simp <;> ring
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte]
        have hfl1 : Int.floor ((8 * (1 : ℝ)) / (8 * 1)) = 1 := by
          rw [show (8 * (1 : ℝ)) / (8 * 1) = 1 by ring, Int.floor_one]
        rw [hfl1]
        dsimp [stdCorner2]
        norm_num

  have hSq08 : sqPerimParam 1 (8 * 0) = sqPerimParam 1 (8 * 1) := by
    have h0 := hSqSeg 0 0 ⟨by norm_num, by norm_num⟩
    have h1 := hSqSeg 3 1 ⟨by norm_num, by norm_num⟩
    dsimp only at h0 h1
    rw [h0, h1]
    dsimp [stdCorner2]
    norm_num

  have hZW_succ : ∀ m : Fin M_sub,
      Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ =
        sqPerimParam 1 (8 * tCut m.succ) ∧
      W ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ =
        fc1cwPolyLoop2D P_rim (θ (tCut m.succ)) := by
    intro m
    let nxt : Fin M_sub := ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    change sqPerimParam 1 (8 * tCut nxt.castSucc) = sqPerimParam 1 (8 * tCut m.succ) ∧
      fc1cwPolyLoop2D P_rim (θ (tCut nxt.castSucc)) = fc1cwPolyLoop2D P_rim (θ (tCut m.succ))
    by_cases hm : m.val + 1 < M_sub
    · have hcast : nxt.castSucc = m.succ := by
        ext
        dsimp [nxt]
        exact Nat.mod_eq_of_lt hm
      rw [hcast]
      exact ⟨rfl, rfl⟩
    · have hm_eq : m.val + 1 = M_sub := by omega
      have hcast0 : nxt.castSucc = 0 := by
        ext
        dsimp [nxt]
        rw [hm_eq, Nat.mod_self]
      have hsuccLast : m.succ = Fin.last M_sub := by
        ext
        exact hm_eq
      rw [hcast0, hsuccLast, htCut0, htCutLast, hθ0, hθ1]
      exact ⟨hSq08, hPoly01⟩

  
  let Q_sq : Fin 4 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun s =>
    ((0, 0), stdCorner2 s, stdCorner2 ⟨(s.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)

  have hSqBaseDet : ∀ s : Fin 4, 0 < det2D ((Q_sq s).2.1 - (0, 0)) ((Q_sq s).2.2 - (0, 0)) := by
    intro s
    fin_cases s <;> norm_num [Q_sq, stdCorner2, det2D]

  have hSqBaseGauge : ∀ s : Fin 4, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      max (|(α₀ • ((0 : ℝ), (0 : ℝ)) + α₁ • (Q_sq s).2.1 + α₂ • (Q_sq s).2.2).1|)
          (|(α₀ • ((0 : ℝ), (0 : ℝ)) + α₁ • (Q_sq s).2.1 + α₂ • (Q_sq s).2.2).2|) = α₁ + α₂ := by
    intro s α₀ α₁ α₂ _ hα₁ hα₂ _
    have hsum : 0 ≤ α₁ + α₂ := by linarith
    fin_cases s
    · change max |α₀ * 0 + α₁ * 1 + α₂ * 1| |α₀ * 0 + α₁ * (-1) + α₂ * 1| = α₁ + α₂
      have h1 : |α₀ * 0 + α₁ * 1 + α₂ * 1| = α₁ + α₂ := by
        rw [show α₀ * 0 + α₁ * 1 + α₂ * 1 = α₁ + α₂ by ring, abs_of_nonneg hsum]
      have h2 : |α₀ * 0 + α₁ * (-1) + α₂ * 1| ≤ α₁ + α₂ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h1]; exact max_eq_left h2
    · change max |α₀ * 0 + α₁ * 1 + α₂ * (-1)| |α₀ * 0 + α₁ * 1 + α₂ * 1| = α₁ + α₂
      have h2 : |α₀ * 0 + α₁ * 1 + α₂ * 1| = α₁ + α₂ := by
        rw [show α₀ * 0 + α₁ * 1 + α₂ * 1 = α₁ + α₂ by ring, abs_of_nonneg hsum]
      have h1 : |α₀ * 0 + α₁ * 1 + α₂ * (-1)| ≤ α₁ + α₂ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h2]; exact max_eq_right h1
    · change max |α₀ * 0 + α₁ * (-1) + α₂ * (-1)| |α₀ * 0 + α₁ * 1 + α₂ * (-1)| = α₁ + α₂
      have h1 : |α₀ * 0 + α₁ * (-1) + α₂ * (-1)| = α₁ + α₂ := by
        rw [show α₀ * 0 + α₁ * (-1) + α₂ * (-1) = -(α₁ + α₂) by ring, abs_neg, abs_of_nonneg hsum]
      have h2 : |α₀ * 0 + α₁ * 1 + α₂ * (-1)| ≤ α₁ + α₂ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h1]; exact max_eq_left h2
    · change max |α₀ * 0 + α₁ * (-1) + α₂ * 1| |α₀ * 0 + α₁ * (-1) + α₂ * (-1)| = α₁ + α₂
      have h2 : |α₀ * 0 + α₁ * (-1) + α₂ * (-1)| = α₁ + α₂ := by
        rw [show α₀ * 0 + α₁ * (-1) + α₂ * (-1) = -(α₁ + α₂) by ring, abs_neg, abs_of_nonneg hsum]
      have h1 : |α₀ * 0 + α₁ * (-1) + α₂ * 1| ≤ α₁ + α₂ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h2]; exact max_eq_right h1

  have hWedge0 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 0) ↔ p.1 ≤ 1 ∧ |p.2| ≤ p.1 := by
    intro p
    rw [hTriBary]
    dsimp [Q_sq, stdCorner2]
    constructor
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp2 with ⟨hlo, hhi⟩
      refine ⟨1 - p.1, (p.1 - p.2) / 2, (p.1 + p.2) / 2,
        by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp <;> ring

  have hWedge1 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 1) ↔ p.2 ≤ 1 ∧ |p.1| ≤ p.2 := by
    intro p
    rw [hTriBary]
    dsimp [Q_sq, stdCorner2]
    constructor
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hp2, hp1⟩
      rcases abs_le.mp hp1 with ⟨hlo, hhi⟩
      refine ⟨1 - p.2, (p.2 + p.1) / 2, (p.2 - p.1) / 2,
        by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp <;> ring

  have hWedge2 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 2) ↔ -1 ≤ p.1 ∧ |p.2| ≤ -p.1 := by
    intro p
    rw [hTriBary]
    dsimp [Q_sq, stdCorner2]
    constructor
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp2 with ⟨hlo, hhi⟩
      refine ⟨1 + p.1, (-p.1 + p.2) / 2, (-p.1 - p.2) / 2,
        by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp <;> ring

  have hWedge3 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 3) ↔ -1 ≤ p.2 ∧ |p.1| ≤ -p.2 := by
    intro p
    rw [hTriBary]
    dsimp [Q_sq, stdCorner2]
    constructor
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hp2, hp1⟩
      rcases abs_le.mp hp1 with ⟨hlo, hhi⟩
      refine ⟨1 + p.2, (-p.2 - p.1) / 2, (-p.2 + p.1) / 2,
        by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp <;> ring

  have hSqBaseCover : closedSquare2 1 = ⋃ s : Fin 4, triHull2D (Q_sq s) := by
    ext p
    simp only [closedSquare2, Set.mem_ofPred, Set.mem_iUnion]
    constructor
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
      rcases abs_le.mp hp2 with ⟨hp2_lo, hp2_hi⟩
      rcases le_total |p.2| |p.1| with h21 | h12
      · rcases le_total 0 p.1 with hpos | hneg
        · exact ⟨0, (hWedge0 p).mpr ⟨hp1_hi, by rwa [abs_of_nonneg hpos] at h21⟩⟩
        · exact ⟨2, (hWedge2 p).mpr ⟨hp1_lo, by rwa [abs_of_nonpos hneg] at h21⟩⟩
      · rcases le_total 0 p.2 with hpos | hneg
        · exact ⟨1, (hWedge1 p).mpr ⟨hp2_hi, by rwa [abs_of_nonneg hpos] at h12⟩⟩
        · exact ⟨3, (hWedge3 p).mpr ⟨hp2_lo, by rwa [abs_of_nonpos hneg] at h12⟩⟩
    · rintro ⟨s, hs⟩
      fin_cases s
      · rcases (hWedge0 p).mp hs with ⟨h1, h2⟩
        have h0 : 0 ≤ p.1 := le_trans (abs_nonneg _) h2
        exact ⟨abs_le.mpr ⟨by linarith, h1⟩, le_trans h2 h1⟩
      · rcases (hWedge1 p).mp hs with ⟨h2, h1⟩
        have h0 : 0 ≤ p.2 := le_trans (abs_nonneg _) h1
        exact ⟨le_trans h1 h2, abs_le.mpr ⟨by linarith, h2⟩⟩
      · rcases (hWedge2 p).mp hs with ⟨h1, h2⟩
        have h0 : p.1 ≤ 0 := by linarith [abs_nonneg p.2]
        exact ⟨abs_le.mpr ⟨h1, by linarith⟩, le_trans h2 (by linarith)⟩
      · rcases (hWedge3 p).mp hs with ⟨h2, h1⟩
        have h0 : p.2 ≤ 0 := by linarith [abs_nonneg p.1]
        exact ⟨le_trans h1 (by linarith), abs_le.mpr ⟨h2, by linarith⟩⟩

  have hRayCorner : ∀ (s : Fin 4) (p : ℝ × ℝ) (t : ℝ),
      0 ≤ t → t ≤ 1 → p = t • stdCorner2 s → p ∈ segment ℝ (0, 0) (stdCorner2 s) := by
    intro s p t ht0 ht1 hp
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    rw [hp]; simp

  have hAdj01 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 0) → p ∈ triHull2D (Q_sq 1) →
      p ∈ segment ℝ (0, 0) (stdCorner2 1) := by
    intro p h0 h1
    rcases (hWedge0 p).mp h0 with ⟨hp1_le, h2_le_1⟩
    rcases (hWedge1 p).mp h1 with ⟨_, h1_le_2⟩
    have hp1_nonneg : 0 ≤ p.1 := le_trans (abs_nonneg _) h2_le_1
    have hp_eq : p.2 = p.1 := by
      have := (abs_le.mp h2_le_1).2
      have := (abs_le.mp h1_le_2).2
      linarith
    refine hRayCorner 1 p p.1 hp1_nonneg hp1_le ?_
    ext <;> simp [stdCorner2, hp_eq]

  have hAdj12 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 1) → p ∈ triHull2D (Q_sq 2) →
      p ∈ segment ℝ (0, 0) (stdCorner2 2) := by
    intro p h1 h2
    rcases (hWedge1 p).mp h1 with ⟨hp2_le, h1_le_2⟩
    rcases (hWedge2 p).mp h2 with ⟨_, h2_le_n1⟩
    have hp2_nonneg : 0 ≤ p.2 := le_trans (abs_nonneg _) h1_le_2
    have hp_eq : p.1 = -p.2 := by
      have := (abs_le.mp h1_le_2).1
      have := (abs_le.mp h2_le_n1).2
      linarith
    refine hRayCorner 2 p p.2 hp2_nonneg hp2_le ?_
    ext <;> simp [stdCorner2, hp_eq]

  have hAdj23 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 2) → p ∈ triHull2D (Q_sq 3) →
      p ∈ segment ℝ (0, 0) (stdCorner2 3) := by
    intro p h2 h3
    rcases (hWedge2 p).mp h2 with ⟨hp1_ge, h2_le_n1⟩
    rcases (hWedge3 p).mp h3 with ⟨_, h1_le_n2⟩
    have hnp1_nonneg : 0 ≤ -p.1 := le_trans (abs_nonneg _) h2_le_n1
    have hp_eq : p.2 = p.1 := by
      have := (abs_le.mp h2_le_n1).1
      have := (abs_le.mp h1_le_n2).1
      linarith
    refine hRayCorner 3 p (-p.1) hnp1_nonneg (by linarith) ?_
    ext <;> simp [stdCorner2, hp_eq]

  have hAdj30 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 3) → p ∈ triHull2D (Q_sq 0) →
      p ∈ segment ℝ (0, 0) (stdCorner2 0) := by
    intro p h3 h0
    rcases (hWedge3 p).mp h3 with ⟨hp2_ge, h1_le_n2⟩
    rcases (hWedge0 p).mp h0 with ⟨hp1_le, h2_le_1⟩
    have hp1_nonneg : 0 ≤ p.1 := le_trans (abs_nonneg _) h2_le_1
    have hp_eq : p.2 = -p.1 := by
      have := (abs_le.mp h1_le_n2).2
      have := (abs_le.mp h2_le_1).1
      linarith
    refine hRayCorner 0 p p.1 hp1_nonneg hp1_le ?_
    ext <;> simp [stdCorner2, hp_eq]

  have hSqBaseInter : ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ →
      ∀ p ∈ triHull2D (Q_sq s₁) ∩ triHull2D (Q_sq s₂),
        p = (0, 0) ∨
        ((s₁.val + 1) % 4 = s₂.val ∧ p ∈ segment ℝ (0, 0) (stdCorner2 s₂)) ∨
        ((s₂.val + 1) % 4 = s₁.val ∧ p ∈ segment ℝ (0, 0) (stdCorner2 s₁)) := by
    intro s₁ s₂ hne p ⟨hp1, hp2⟩
    fin_cases s₁ <;> fin_cases s₂
    · exact absurd rfl hne
    · exact Or.inr (Or.inl ⟨rfl, hAdj01 p hp1 hp2⟩)
    · left
      rcases (hWedge0 p).mp hp1 with ⟨_, ha⟩
      rcases (hWedge2 p).mp hp2 with ⟨_, hb⟩
      have hx : p.1 = 0 := by linarith [abs_nonneg p.2]
      have hy : p.2 = 0 := abs_nonpos_iff.mp (by linarith)
      exact Prod.ext hx hy
    · exact Or.inr (Or.inr ⟨rfl, hAdj30 p hp2 hp1⟩)
    · exact Or.inr (Or.inr ⟨rfl, hAdj01 p hp2 hp1⟩)
    · exact absurd rfl hne
    · exact Or.inr (Or.inl ⟨rfl, hAdj12 p hp1 hp2⟩)
    · left
      rcases (hWedge1 p).mp hp1 with ⟨_, ha⟩
      rcases (hWedge3 p).mp hp2 with ⟨_, hb⟩
      have hy : p.2 = 0 := by linarith [abs_nonneg p.1]
      have hx : p.1 = 0 := abs_nonpos_iff.mp (by linarith)
      exact Prod.ext hx hy
    · left
      rcases (hWedge2 p).mp hp1 with ⟨_, ha⟩
      rcases (hWedge0 p).mp hp2 with ⟨_, hb⟩
      have hx : p.1 = 0 := by linarith [abs_nonneg p.2]
      have hy : p.2 = 0 := abs_nonpos_iff.mp (by linarith)
      exact Prod.ext hx hy
    · exact Or.inr (Or.inr ⟨rfl, hAdj12 p hp2 hp1⟩)
    · exact absurd rfl hne
    · exact Or.inr (Or.inl ⟨rfl, hAdj23 p hp1 hp2⟩)
    · exact Or.inr (Or.inl ⟨rfl, hAdj30 p hp1 hp2⟩)
    · left
      rcases (hWedge3 p).mp hp1 with ⟨_, ha⟩
      rcases (hWedge1 p).mp hp2 with ⟨_, hb⟩
      have hy : p.2 = 0 := by linarith [abs_nonneg p.1]
      have hx : p.1 = 0 := abs_nonpos_iff.mp (by linarith)
      exact Prod.ext hx hy
    · exact Or.inr (Or.inr ⟨rfl, hAdj23 p hp2 hp1⟩)
    · exact absurd rfl hne

  
  have hRadialSubdiv : ∀ (c₀ : ℝ × ℝ) (L : ℕ) (V : Fin L → ℝ × ℝ) (g : ℝ × ℝ → ℝ)
      (uCut : Fin (M_sub + 1) → ℝ) (evalLoop : ℝ → ℝ × ℝ) (U : Fin M_sub → ℝ × ℝ),
      let baseTri : Fin L → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
        (c₀, V r, V ⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)
      let subTri : Fin M_sub → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
        (c₀, U m, U ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)
      3 ≤ L →
      (∀ r : Fin L, 0 < det2D ((baseTri r).2.1 - c₀) ((baseTri r).2.2 - c₀)) →
      (∀ r : Fin L, ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        g (α₀ • c₀ + α₁ • (baseTri r).2.1 + α₂ • (baseTri r).2.2) = α₁ + α₂) →
      (∀ r₁ r₂ : Fin L, r₁ ≠ r₂ →
        ∀ q ∈ triHull2D (baseTri r₁) ∩ triHull2D (baseTri r₂),
          q = c₀ ∨
          ((r₁.val + 1) % L = r₂.val ∧ q ∈ segment ℝ c₀ (V r₂)) ∨
          ((r₂.val + 1) % L = r₁.val ∧ q ∈ segment ℝ c₀ (V r₁))) →
      uCut 0 = 0 →
      uCut (Fin.last M_sub) = 1 →
      StrictMono uCut →
      (∀ r : Fin L, ∃ a b : Fin (M_sub + 1),
        a.val < b.val ∧ uCut a = (r.val : ℝ) / (L : ℝ) ∧ uCut b = ((r.val : ℝ) + 1) / (L : ℝ)) →
      (∀ m : Fin M_sub, ∃ r : Fin L,
        (r.val : ℝ) / (L : ℝ) ≤ uCut m.castSucc ∧ uCut m.succ ≤ ((r.val : ℝ) + 1) / (L : ℝ)) →
      (∀ r : Fin L, ∀ u ∈ Set.Icc ((r.val : ℝ) / (L : ℝ)) (((r.val : ℝ) + 1) / (L : ℝ)),
        let γ : ℝ := (L : ℝ) * u - (r.val : ℝ)
        evalLoop u =
          (1 - γ) • V r + γ • V ⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩) →
      (∀ m : Fin M_sub,
        U m = evalLoop (uCut m.castSucc) ∧
        U ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ = evalLoop (uCut m.succ)) →
      (∀ m : Fin M_sub, 0 < det2D ((subTri m).2.1 - c₀) ((subTri m).2.2 - c₀)) ∧
      (∀ m : Fin M_sub,
        (∃ r : Fin L, triHull2D (subTri m) ⊆ triHull2D (baseTri r)) ∧
        (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          g (α₀ • c₀ + α₁ • (subTri m).2.1 + α₂ • (subTri m).2.2) = α₁ + α₂)) ∧
      (⋃ r : Fin L, triHull2D (baseTri r)) = (⋃ m : Fin M_sub, triHull2D (subTri m)) ∧
      (∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
        ∀ q ∈ triHull2D (subTri m₁) ∩ triHull2D (subTri m₂),
          q = c₀ ∨
          ((m₁.val + 1) % M_sub = m₂.val ∧ q ∈ segment ℝ c₀ (U m₂)) ∨
          ((m₂.val + 1) % M_sub = m₁.val ∧ q ∈ segment ℝ c₀ (U m₁))) ∧
      (∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
        Disjoint (interior (triHull2D (subTri m₁))) (interior (triHull2D (subTri m₂)))) := by
    intro c₀ L V g uCut evalLoop U baseTri subTri hL3 hDet_b hGauge_b hInter_b
      hu0 huLast hStrict hHits hSub hLoopSeg hUEnds
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
    let nxtBase : Fin L → Fin L := fun r =>
      ⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
    let nxtSub : Fin M_sub → Fin M_sub := fun m =>
      ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    let rOf : Fin M_sub → Fin L := fun m => Classical.choose (hSub m)
    have hrOf : ∀ m : Fin M_sub,
        ((rOf m).val : ℝ) / (L : ℝ) ≤ uCut m.castSucc ∧
        uCut m.succ ≤ (((rOf m).val : ℝ) + 1) / (L : ℝ) :=
      fun m => Classical.choose_spec (hSub m)
    let γ₀ : Fin M_sub → ℝ := fun m => (L : ℝ) * uCut m.castSucc - ((rOf m).val : ℝ)
    let γ₁ : Fin M_sub → ℝ := fun m => (L : ℝ) * uCut m.succ - ((rOf m).val : ℝ)

    have hu_lt : ∀ m : Fin M_sub, uCut m.castSucc < uCut m.succ :=
      fun m => hStrict Fin.castSucc_lt_succ

    have hγ_props : ∀ m : Fin M_sub,
        0 ≤ γ₀ m ∧ γ₀ m < γ₁ m ∧ γ₁ m ≤ 1 ∧
        U m = (1 - γ₀ m) • V (rOf m) + γ₀ m • V (nxtBase (rOf m)) ∧
        U (nxtSub m) = (1 - γ₁ m) • V (rOf m) + γ₁ m • V (nxtBase (rOf m)) := by
      intro m
      obtain ⟨hlo, hhi⟩ := hrOf m
      have hlt := hu_lt m
      have hγ₀_nonneg : 0 ≤ γ₀ m := by
        have hmul := mul_le_mul_of_nonneg_left hlo (le_of_lt hL_pos)
        have hdiv : (L : ℝ) * (((rOf m).val : ℝ) / (L : ℝ)) = ((rOf m).val : ℝ) :=
          mul_div_cancel₀ _ hL_ne
        dsimp [γ₀]; linarith
      have hγ_lt : γ₀ m < γ₁ m := by
        have hdiff : γ₁ m - γ₀ m = (L : ℝ) * (uCut m.succ - uCut m.castSucc) := by
          dsimp [γ₀, γ₁]; ring
        linarith [mul_pos hL_pos (sub_pos.mpr hlt)]
      have hγ₁_le : γ₁ m ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hhi (le_of_lt hL_pos)
        have hdiv : (L : ℝ) * ((((rOf m).val : ℝ) + 1) / (L : ℝ)) = ((rOf m).val : ℝ) + 1 :=
          mul_div_cancel₀ _ hL_ne
        dsimp [γ₁]; linarith
      have hUm : U m = (1 - γ₀ m) • V (rOf m) + γ₀ m • V (nxtBase (rOf m)) := by
        rw [(hUEnds m).1]
        exact hLoopSeg (rOf m) (uCut m.castSucc) ⟨hlo, le_trans (le_of_lt hlt) hhi⟩
      have hUnxt : U (nxtSub m) = (1 - γ₁ m) • V (rOf m) + γ₁ m • V (nxtBase (rOf m)) := by
        dsimp [nxtSub]
        rw [(hUEnds m).2]
        exact hLoopSeg (rOf m) (uCut m.succ) ⟨le_trans hlo (le_of_lt hlt), hhi⟩
      exact ⟨hγ₀_nonneg, hγ_lt, hγ₁_le, hUm, hUnxt⟩

    have hCombEq : ∀ (m : Fin M_sub) (α₀ α₁ α₂ : ℝ),
        α₀ • c₀ + α₁ • U m + α₂ • U (nxtSub m) =
          α₀ • c₀ + (α₁ * (1 - γ₀ m) + α₂ * (1 - γ₁ m)) • V (rOf m) +
            (α₁ * γ₀ m + α₂ * γ₁ m) • V (nxtBase (rOf m)) := by
      intro m α₀ α₁ α₂
      obtain ⟨_, _, _, hUm, hUnxt⟩ := hγ_props m
      rw [hUm, hUnxt]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

    
    have hDet_sub : ∀ m : Fin M_sub, 0 < det2D ((subTri m).2.1 - c₀) ((subTri m).2.2 - c₀) := by
      intro m
      obtain ⟨_, hγ_lt, _, hUm, hUnxt⟩ := hγ_props m
      change 0 < det2D (U m - c₀) (U (nxtSub m) - c₀)
      have hdet_eq : det2D (U m - c₀) (U (nxtSub m) - c₀) =
          (γ₁ m - γ₀ m) * det2D (V (rOf m) - c₀) (V (nxtBase (rOf m)) - c₀) := by
        rw [hUm, hUnxt]
        dsimp [det2D]
        ring
      rw [hdet_eq]
      exact mul_pos (sub_pos.mpr hγ_lt) (hDet_b (rOf m))

    
    have hContGauge_sub : ∀ m : Fin M_sub,
        (∃ r : Fin L, triHull2D (subTri m) ⊆ triHull2D (baseTri r)) ∧
        (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          g (α₀ • c₀ + α₁ • (subTri m).2.1 + α₂ • (subTri m).2.2) = α₁ + α₂) := by
      intro m
      obtain ⟨hγ₀, hγ_lt, hγ₁, _, _⟩ := hγ_props m
      refine ⟨⟨rOf m, ?_⟩, ?_⟩
      · intro q hq
        rcases (hTriBary c₀ (U m) (U (nxtSub m)) q).mp hq with
          ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
        rw [hCombEq m α₀ α₁ α₂, hTriBary]
        refine ⟨α₀, α₁ * (1 - γ₀ m) + α₂ * (1 - γ₁ m), α₁ * γ₀ m + α₂ * γ₁ m,
          hα₀,
          add_nonneg (mul_nonneg hα₁ (by linarith)) (mul_nonneg hα₂ (by linarith)),
          add_nonneg (mul_nonneg hα₁ hγ₀) (mul_nonneg hα₂ (by linarith)),
          by linear_combination hα, rfl⟩
      · intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hα
        change g (α₀ • c₀ + α₁ • U m + α₂ • U (nxtSub m)) = α₁ + α₂
        rw [hCombEq m α₀ α₁ α₂]
        have hg := hGauge_b (rOf m) α₀
          (α₁ * (1 - γ₀ m) + α₂ * (1 - γ₁ m))
          (α₁ * γ₀ m + α₂ * γ₁ m)
          hα₀
          (add_nonneg (mul_nonneg hα₁ (by linarith)) (mul_nonneg hα₂ (by linarith)))
          (add_nonneg (mul_nonneg hα₁ hγ₀) (mul_nonneg hα₂ (by linarith)))
          (by linear_combination hα)
        dsimp [baseTri, nxtBase] at hg ⊢
        linarith

    
    have hUnion_sub : (⋃ r : Fin L, triHull2D (baseTri r)) = (⋃ m : Fin M_sub, triHull2D (subTri m)) := by
      apply Set.Subset.antisymm
      · intro q hq
        rcases Set.mem_iUnion.mp hq with ⟨r, hr⟩
        rcases (hTriBary c₀ (V r) (V (nxtBase r)) q).mp hr with
          ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, rfl⟩
        by_cases hβ12 : β₁ + β₂ = 0
        · have hb1 : β₁ = 0 := by linarith
          have hb2 : β₂ = 0 := by linarith
          have hb0 : β₀ = 1 := by linarith
          rw [hb0, hb1, hb2]
          simp only [one_smul, zero_smul, add_zero, Set.mem_iUnion]
          exact ⟨⟨0, by omega⟩, subset_convexHull ℝ _ (by simp [subTri])⟩
        · have hβ12_pos : 0 < β₁ + β₂ := lt_of_le_of_ne (by linarith) (Ne.symm hβ12)
          have hβ12_ne : β₁ + β₂ ≠ 0 := ne_of_gt hβ12_pos
          let γ : ℝ := β₂ / (β₁ + β₂)
          have hγ0 : 0 ≤ γ := div_nonneg hβ₂ (le_of_lt hβ12_pos)
          have h1γ : 1 - γ = β₁ / (β₁ + β₂) := by dsimp [γ]; field_simp; ring
          have hγ1 : γ ≤ 1 := by
            have : 0 ≤ 1 - γ := by rw [h1γ]; exact div_nonneg hβ₁ (le_of_lt hβ12_pos)
            linarith
          let u_star : ℝ := ((r.val : ℝ) + γ) / (L : ℝ)
          have hu_lo : (r.val : ℝ) / (L : ℝ) ≤ u_star := by
            dsimp [u_star]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
          have hu_hi : u_star ≤ ((r.val : ℝ) + 1) / (L : ℝ) := by
            dsimp [u_star]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
          obtain ⟨a, b, hab, ha, hb⟩ := hHits r
          classical
          let S_cand : Finset (Fin M_sub) := Finset.univ.filter
            (fun m => a.val ≤ m.val ∧ m.val < b.val ∧ uCut m.castSucc ≤ u_star)
          have hS_ne : S_cand.Nonempty := by
            have ha_lt : a.val < M_sub := by omega
            refine ⟨⟨a.val, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab, ?_⟩⟩
            have hcast_a : (⟨a.val, ha_lt⟩ : Fin M_sub).castSucc = a := Fin.ext rfl
            rw [hcast_a, ha]
            exact hu_lo
          let m := S_cand.max' hS_ne
          obtain ⟨_, ha_le_m, hm_lt_b, hm_lo_star⟩ := Finset.mem_filter.mp (Finset.max'_mem S_cand hS_ne)
          have hm_hi_star : u_star ≤ uCut m.succ := by
            by_cases hmb : m.val + 1 = b.val
            · have hsucc_b : m.succ = b := Fin.ext hmb
              rw [hsucc_b, hb]
              exact hu_hi
            · have hm1_lt_b : m.val + 1 < b.val := by omega
              have hm1_lt_M : m.val + 1 < M_sub := by omega
              let m' : Fin M_sub := ⟨m.val + 1, hm1_lt_M⟩
              by_contra hnot
              have hle' : uCut m'.castSucc ≤ u_star := by
                have hcast' : m'.castSucc = m.succ := Fin.ext rfl
                rw [hcast']; linarith
              have hm'_mem : m' ∈ S_cand :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [m']; omega, hm1_lt_b, hle'⟩
              have hle_max : m'.val ≤ m.val := Finset.le_max' S_cand m' hm'_mem
              dsimp [m'] at hle_max
              omega
          have hm_lo_r : (r.val : ℝ) / (L : ℝ) ≤ uCut m.castSucc := by
            rw [← ha]
            exact hStrict.monotone (show a ≤ m.castSucc from ha_le_m)
          have hm_hi_r : uCut m.succ ≤ ((r.val : ℝ) + 1) / (L : ℝ) := by
            rw [← hb]
            exact hStrict.monotone (show m.succ ≤ b by change m.val + 1 ≤ b.val; omega)
          have hm_lt : uCut m.castSucc < uCut m.succ := hu_lt m
          let g₀ : ℝ := (L : ℝ) * uCut m.castSucc - (r.val : ℝ)
          let g₁ : ℝ := (L : ℝ) * uCut m.succ - (r.val : ℝ)
          have hg_diff_pos : 0 < g₁ - g₀ := by
            have : g₁ - g₀ = (L : ℝ) * (uCut m.succ - uCut m.castSucc) := by dsimp [g₀, g₁]; ring
            linarith [mul_pos hL_pos (sub_pos.mpr hm_lt)]
          have hg_diff_ne : g₁ - g₀ ≠ 0 := ne_of_gt hg_diff_pos
          have hustar_L : (L : ℝ) * u_star - (r.val : ℝ) = γ := by
            dsimp [u_star]; field_simp; ring
          have hg₀_le_γ : g₀ ≤ γ := by
            have := mul_le_mul_of_nonneg_left hm_lo_star (le_of_lt hL_pos)
            dsimp [g₀]; linarith
          have hγ_le_g₁ : γ ≤ g₁ := by
            have := mul_le_mul_of_nonneg_left hm_hi_star (le_of_lt hL_pos)
            dsimp [g₁]; linarith
          let δ : ℝ := (γ - g₀) / (g₁ - g₀)
          have hδ0 : 0 ≤ δ := div_nonneg (by linarith) (le_of_lt hg_diff_pos)
          have h1δ_eq : 1 - δ = (g₁ - γ) / (g₁ - g₀) := by dsimp [δ]; field_simp; ring
          have h1δ0 : 0 ≤ 1 - δ := by
            rw [h1δ_eq]; exact div_nonneg (by linarith) (le_of_lt hg_diff_pos)
          have hUm_r : U m = (1 - g₀) • V r + g₀ • V (nxtBase r) := by
            rw [(hUEnds m).1]
            exact hLoopSeg r (uCut m.castSucc) ⟨hm_lo_r, le_trans (le_of_lt hm_lt) hm_hi_r⟩
          have hUnxt_r : U (nxtSub m) = (1 - g₁) • V r + g₁ • V (nxtBase r) := by
            dsimp [nxtSub]
            rw [(hUEnds m).2]
            exact hLoopSeg r (uCut m.succ) ⟨le_trans hm_lo_r (le_of_lt hm_lt), hm_hi_r⟩
          have hc1 : (β₁ + β₂) * ((1 - δ) * (1 - g₀) + δ * (1 - g₁)) = β₁ := by
            have hmid : (1 - δ) * (1 - g₀) + δ * (1 - g₁) = 1 - γ := by
              dsimp [δ]; field_simp; ring
            rw [hmid, h1γ]; field_simp
          have hc2 : (β₁ + β₂) * ((1 - δ) * g₀ + δ * g₁) = β₂ := by
            have hmid : (1 - δ) * g₀ + δ * g₁ = γ := by
              dsimp [δ]; field_simp; ring
            rw [hmid]; dsimp [γ]; field_simp
          rw [Set.mem_iUnion]
          refine ⟨m, (hTriBary c₀ (U m) (U (nxtSub m)) _).mpr
            ⟨β₀, (β₁ + β₂) * (1 - δ), (β₁ + β₂) * δ,
              hβ₀, mul_nonneg (le_of_lt hβ12_pos) h1δ0, mul_nonneg (le_of_lt hβ12_pos) hδ0,
              by linear_combination hβ, ?_⟩⟩
          rw [hUm_r, hUnxt_r]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · linear_combination -hc1 * (V r).1 - hc2 * (V (nxtBase r)).1
          · linear_combination -hc1 * (V r).2 - hc2 * (V (nxtBase r)).2
      · intro q hq
        rcases Set.mem_iUnion.mp hq with ⟨m, hm⟩
        obtain ⟨⟨r, hSub_r⟩, _⟩ := hContGauge_sub m
        exact Set.mem_iUnion.mpr ⟨r, hSub_r hm⟩

    
    have hSameLt : ∀ (a b : Fin M_sub) (q : ℝ × ℝ),
        q ≠ c₀ → a.val < b.val → rOf a = rOf b →
        q ∈ triHull2D (subTri a) → q ∈ triHull2D (subTri b) →
        (a.val + 1) % M_sub = b.val ∧ q ∈ segment ℝ c₀ (U b) := by
      intro a b q hq_ne hab hr_eq hqa hqb
      rcases (hTriBary c₀ (U a) (U (nxtSub a)) q).mp hqa with
        ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hq_a⟩
      rcases (hTriBary c₀ (U b) (U (nxtSub b)) q).mp hqb with
        ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hq_b⟩
      have hα12_pos : 0 < α₁ + α₂ := by
        by_contra hle
        have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        apply hq_ne
        rw [hq_a, h0, h1, h2]; simp
      let r := rOf a
      have hComb_a : q = α₀ • c₀ + (α₁ * (1 - γ₀ a) + α₂ * (1 - γ₁ a)) • V r +
          (α₁ * γ₀ a + α₂ * γ₁ a) • V (nxtBase r) := by
        rw [hq_a, hCombEq a α₀ α₁ α₂]
      have hComb_b : q = β₀ • c₀ + (β₁ * (1 - γ₀ b) + β₂ * (1 - γ₁ b)) • V r +
          (β₁ * γ₀ b + β₂ * γ₁ b) • V (nxtBase r) := by
        rw [hq_b, hCombEq b β₀ β₁ β₂]
        dsimp [r]; rw [hr_eq]
      obtain ⟨h0_eq, _, h2_eq⟩ := hBaryUniq (ne_of_gt (hDet_b r))
        (by linear_combination hα) (by linear_combination hβ) (hComb_a.symm.trans hComb_b)
      have hS_eq : β₁ + β₂ = α₁ + α₂ := by linarith
      obtain ⟨_, hγa_lt, _, _, _⟩ := hγ_props a
      obtain ⟨_, hγb_lt, _, _, _⟩ := hγ_props b
      have hu_ab : uCut a.succ ≤ uCut b.castSucc :=
        hStrict.monotone (show a.succ ≤ b.castSucc by change a.val + 1 ≤ b.val; omega)
      have hγ_ab : γ₁ a ≤ γ₀ b := by
        have hmul := mul_le_mul_of_nonneg_left hu_ab (le_of_lt hL_pos)
        dsimp [γ₁, γ₀]
        rw [← hr_eq]
        linarith
      have h_upper : α₁ * γ₀ a + α₂ * γ₁ a ≤ (α₁ + α₂) * γ₁ a := by nlinarith
      have h_lower : (β₁ + β₂) * γ₀ b ≤ β₁ * γ₀ b + β₂ * γ₁ b := by nlinarith
      have hγ_eq : γ₁ a = γ₀ b := by nlinarith
      have hα₁_zero : α₁ = 0 := by nlinarith
      have hu_eq : uCut a.succ = uCut b.castSucc := by
        have h1 : (L : ℝ) * uCut a.succ - ((rOf a).val : ℝ) =
            (L : ℝ) * uCut b.castSucc - ((rOf b).val : ℝ) := hγ_eq
        rw [← hr_eq] at h1
        have hdiff : (L : ℝ) * (uCut a.succ - uCut b.castSucc) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hL_ne)
      have hab_succ : a.val + 1 = b.val := by
        have hinj := hStrict.injective hu_eq
        exact congrArg Fin.val hinj
      have hmod : (a.val + 1) % M_sub = b.val := by
        rw [hab_succ, Nat.mod_eq_of_lt b.isLt]
      have hnxt_eq : nxtSub a = b := Fin.ext hmod
      refine ⟨hmod, α₀, α₂, hα₀, hα₂, by linarith, ?_⟩
      rw [hq_a, hα₁_zero, hnxt_eq]
      simp

    have hDiffAdj : ∀ (a b : Fin M_sub) (q : ℝ × ℝ),
        q ≠ c₀ → ((rOf a).val + 1) % L = (rOf b).val →
        q ∈ segment ℝ c₀ (V (rOf b)) →
        q ∈ triHull2D (subTri a) → q ∈ triHull2D (subTri b) →
        (a.val + 1) % M_sub = b.val ∧ q ∈ segment ℝ c₀ (U b) := by
      intro a b q hq_ne hr_adj hq_seg hqa hqb
      rcases hq_seg with ⟨s₀, s₁, hs₀, hs₁, hs_sum, hq_s⟩
      rcases (hTriBary c₀ (U a) (U (nxtSub a)) q).mp hqa with
        ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hq_a⟩
      rcases (hTriBary c₀ (U b) (U (nxtSub b)) q).mp hqb with
        ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hq_b⟩
      have hα12_pos : 0 < α₁ + α₂ := by
        by_contra hle
        have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        apply hq_ne; rw [hq_a, h0, h1, h2]; simp
      have hβ12_pos : 0 < β₁ + β₂ := by
        by_contra hle
        have h1 : β₁ = 0 := by linarith
        have h2 : β₂ = 0 := by linarith
        have h0 : β₀ = 1 := by linarith
        apply hq_ne; rw [hq_b, h0, h1, h2]; simp
      let r₁ := rOf a
      let r₂ := rOf b
      have hnxt_r : nxtBase r₁ = r₂ := Fin.ext hr_adj
      obtain ⟨_, hγa_lt, hγa_le1, _, _⟩ := hγ_props a
      obtain ⟨hγb_0, hγb_lt, _, _, _⟩ := hγ_props b
      
      have hEq_r1 : α₀ • c₀ + (α₁ * (1 - γ₀ a) + α₂ * (1 - γ₁ a)) • V r₁ +
          (α₁ * γ₀ a + α₂ * γ₁ a) • V (nxtBase r₁) =
          s₀ • c₀ + (0 : ℝ) • V r₁ + s₁ • V (nxtBase r₁) := by
        rw [← hCombEq a α₀ α₁ α₂, ← hq_a, ← hq_s, hnxt_r]
        dsimp [r₂]
        simp
      obtain ⟨_, hα1'_zero, _⟩ := hBaryUniq (ne_of_gt (hDet_b r₁))
        (by linear_combination hα) (by linarith) hEq_r1
      have hα₁_zero : α₁ = 0 := by nlinarith
      have hα₂_pos : 0 < α₂ := by linarith
      have hγ₁a_one : γ₁ a = 1 := by nlinarith
      have hu_a : uCut a.succ = ((r₁.val : ℝ) + 1) / (L : ℝ) := by
        have h1 : (L : ℝ) * uCut a.succ - (r₁.val : ℝ) = 1 := hγ₁a_one
        field_simp; linarith
      
      have hEq_r2 : β₀ • c₀ + (β₁ * (1 - γ₀ b) + β₂ * (1 - γ₁ b)) • V r₂ +
          (β₁ * γ₀ b + β₂ * γ₁ b) • V (nxtBase r₂) =
          s₀ • c₀ + s₁ • V r₂ + (0 : ℝ) • V (nxtBase r₂) := by
        rw [← hCombEq b β₀ β₁ β₂, ← hq_b, ← hq_s]
        dsimp [r₂]
        simp
      obtain ⟨_, _, hβ2'_zero⟩ := hBaryUniq (ne_of_gt (hDet_b r₂))
        (by linear_combination hβ) (by linarith) hEq_r2
      have hβ₂_zero : β₂ = 0 := by nlinarith
      have hβ₁_pos : 0 < β₁ := by linarith
      have hγ₀b_zero : γ₀ b = 0 := by nlinarith
      have hu_b : uCut b.castSucc = (r₂.val : ℝ) / (L : ℝ) := by
        have h1 : (L : ℝ) * uCut b.castSucc - (r₂.val : ℝ) = 0 := hγ₀b_zero
        field_simp; linarith
      have hmod : (a.val + 1) % M_sub = b.val := by
        by_cases hr_lt : r₁.val + 1 < L
        · have hr2_val : r₂.val = r₁.val + 1 := by
            rw [← hr_adj, Nat.mod_eq_of_lt hr_lt]
          have hr2_cast : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast hr2_val
          have hu_eq : uCut a.succ = uCut b.castSucc := by rw [hu_a, hu_b, hr2_cast]
          have hab_val : a.val + 1 = b.val := congrArg Fin.val (hStrict.injective hu_eq)
          rw [hab_val, Nat.mod_eq_of_lt b.isLt]
        · have hr1_eq : r₁.val + 1 = L := by omega
          have hr2_val : r₂.val = 0 := by rw [← hr_adj, hr1_eq, Nat.mod_self]
          have hu_a1 : uCut a.succ = uCut (Fin.last M_sub) := by
            rw [hu_a, huLast]
            have : (r₁.val : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hr1_eq
            rw [this, div_self hL_ne]
          have ha_last : a.val + 1 = M_sub := congrArg Fin.val (hStrict.injective hu_a1)
          have hu_b0 : uCut b.castSucc = uCut 0 := by
            rw [hu_b, hu0, hr2_val]; simp
          have hb_zero : b.val = 0 := congrArg Fin.val (hStrict.injective hu_b0)
          rw [ha_last, Nat.mod_self, hb_zero]
      have hnxt_eq : nxtSub a = b := Fin.ext hmod
      refine ⟨hmod, α₀, α₂, hα₀, hα₂, by linarith, ?_⟩
      rw [hq_a, hα₁_zero, hnxt_eq]
      simp

    have hInter_sub : ∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
        ∀ q ∈ triHull2D (subTri m₁) ∩ triHull2D (subTri m₂),
          q = c₀ ∨
          ((m₁.val + 1) % M_sub = m₂.val ∧ q ∈ segment ℝ c₀ (U m₂)) ∨
          ((m₂.val + 1) % M_sub = m₁.val ∧ q ∈ segment ℝ c₀ (U m₁)) := by
      intro m₁ m₂ hm_ne q ⟨hq1, hq2⟩
      by_cases hq_eq : q = c₀
      · exact Or.inl hq_eq
      · by_cases hr : rOf m₁ = rOf m₂
        · have hval_ne : m₁.val ≠ m₂.val := fun h => hm_ne (Fin.ext h)
          rcases lt_trichotomy m₁.val m₂.val with hlt | heq | hgt
          · exact Or.inr (Or.inl (hSameLt m₁ m₂ q hq_eq hlt hr hq1 hq2))
          · exact absurd heq hval_ne
          · exact Or.inr (Or.inr (hSameLt m₂ m₁ q hq_eq hgt hr.symm hq2 hq1))
        · have hq1_b : q ∈ triHull2D (baseTri (rOf m₁)) := by
            rcases (hTriBary c₀ (U m₁) (U (nxtSub m₁)) q).mp hq1 with
              ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
            obtain ⟨hγ₀, hγ_lt, hγ₁, _, _⟩ := hγ_props m₁
            rw [hCombEq m₁ α₀ α₁ α₂, hTriBary]
            exact ⟨α₀, α₁ * (1 - γ₀ m₁) + α₂ * (1 - γ₁ m₁), α₁ * γ₀ m₁ + α₂ * γ₁ m₁,
              hα₀, add_nonneg (mul_nonneg hα₁ (by linarith)) (mul_nonneg hα₂ (by linarith)),
              add_nonneg (mul_nonneg hα₁ hγ₀) (mul_nonneg hα₂ (by linarith)),
              by linear_combination hα, rfl⟩
          have hq2_b : q ∈ triHull2D (baseTri (rOf m₂)) := by
            rcases (hTriBary c₀ (U m₂) (U (nxtSub m₂)) q).mp hq2 with
              ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
            obtain ⟨hγ₀, hγ_lt, hγ₁, _, _⟩ := hγ_props m₂
            rw [hCombEq m₂ α₀ α₁ α₂, hTriBary]
            exact ⟨α₀, α₁ * (1 - γ₀ m₂) + α₂ * (1 - γ₁ m₂), α₁ * γ₀ m₂ + α₂ * γ₁ m₂,
              hα₀, add_nonneg (mul_nonneg hα₁ (by linarith)) (mul_nonneg hα₂ (by linarith)),
              add_nonneg (mul_nonneg hα₁ hγ₀) (mul_nonneg hα₂ (by linarith)),
              by linear_combination hα, rfl⟩
          rcases hInter_b (rOf m₁) (rOf m₂) hr q ⟨hq1_b, hq2_b⟩ with
            rfl | ⟨hadj12, hseg2⟩ | ⟨hadj21, hseg1⟩
          · exact absurd rfl hq_eq
          · exact Or.inr (Or.inl (hDiffAdj m₁ m₂ q hq_eq hadj12 hseg2 hq1 hq2))
          · exact Or.inr (Or.inr (hDiffAdj m₂ m₁ q hq_eq hadj21 hseg1 hq2 hq1))

    
    have hDisj_sub : ∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
        Disjoint (interior (triHull2D (subTri m₁))) (interior (triHull2D (subTri m₂))) := by
      intro m₁ m₂ hm_ne
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have hNotBothAdj : ¬ ((m₁.val + 1) % M_sub = m₂.val ∧ (m₂.val + 1) % M_sub = m₁.val) := by
        rintro ⟨h12, h21⟩
        have hm1 := m₁.isLt
        have hm2 := m₂.isLt
        by_cases ha : m₁.val + 1 < M_sub <;> by_cases hb : m₂.val + 1 < M_sub
        · rw [Nat.mod_eq_of_lt ha] at h12; rw [Nat.mod_eq_of_lt hb] at h21; omega
        · rw [Nat.mod_eq_of_lt ha] at h12
          have hb' : m₂.val + 1 = M_sub := by omega
          rw [hb', Nat.mod_self] at h21; omega
        · have ha' : m₁.val + 1 = M_sub := by omega
          rw [ha', Nat.mod_self] at h12
          rw [Nat.mod_eq_of_lt hb] at h21; omega
        · omega
      let m_ray : Fin M_sub := if (m₁.val + 1) % M_sub = m₂.val then m₂ else m₁
      let w : ℝ × ℝ := U m_ray
      have hSubSeg : triHull2D (subTri m₁) ∩ triHull2D (subTri m₂) ⊆ segment ℝ c₀ w := by
        intro z hz
        rcases hInter_sub m₁ m₂ hm_ne z hz with hz_eq | ⟨h12, hseg2⟩ | ⟨h21, hseg1⟩
        · rw [hz_eq]; exact left_mem_segment ℝ c₀ w
        · have hw_eq : w = U m₂ := by dsimp [w, m_ray]; simp [h12]
          rw [hw_eq]; exact hseg2
        · have hnot12 : (m₁.val + 1) % M_sub ≠ m₂.val := fun h12 => hNotBothAdj ⟨h12, h21⟩
          have hw_eq : w = U m₁ := by dsimp [w, m_ray]; simp [hnot12]
          rw [hw_eq]; exact hseg1
      have hSegDet0 : ∀ z ∈ segment ℝ c₀ w, det2D (w - c₀) (z - c₀) = 0 := by
        rintro z ⟨a, b, _, _, hab, hcomb⟩
        have hz1 : z.1 = a * c₀.1 + b * w.1 := by
          simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using (congrArg Prod.fst hcomb).symm
        have hz2 : z.2 = a * c₀.2 + b * w.2 := by
          simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using (congrArg Prod.snd hcomb).symm
        have ha_eq : a = 1 - b := by linarith
        dsimp [det2D]
        rw [hz1, hz2, ha_eq]
        ring
      let d : ℝ × ℝ := w - c₀
      have hd_pos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
        by_contra hle
        have hd1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
        have hd2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
        have hdet_m := hDet_sub m_ray
        change 0 < (U m_ray - c₀).1 * (U (nxtSub m_ray) - c₀).2 -
          (U m_ray - c₀).2 * (U (nxtSub m_ray) - c₀).1 at hdet_m
        change (U m_ray - c₀).1 = 0 at hd1
        change (U m_ray - c₀).2 = 0 at hd2
        rw [hd1, hd2] at hdet_m
        linarith
      let v_perp : ℝ × ℝ := (-d.2, d.1)
      let φ : ℝ → ℝ × ℝ := fun t => q + t • v_perp
      have hCont_φ : Continuous φ :=
        continuous_const.add (continuous_id.smul continuous_const)
      let I_set := triHull2D (subTri m₁) ∩ triHull2D (subTri m₂)
      have hq_int : q ∈ interior I_set := by
        dsimp [I_set]; rw [interior_inter]; exact ⟨hq1, hq2⟩
      have hOpen_pre : IsOpen (φ ⁻¹' interior I_set) :=
        isOpen_interior.preimage hCont_φ
      have h0_mem : (0 : ℝ) ∈ φ ⁻¹' interior I_set := by
        simpa [φ] using hq_int
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen_pre 0 h0_mem
      have hInBall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have hq_mem : q ∈ I_set := interior_subset hq_int
      have hφ_mem : φ (ε / 2) ∈ I_set := interior_subset (hBall hInBall)
      have hdet_q : det2D d (q - c₀) = 0 := hSegDet0 q (hSubSeg hq_mem)
      have hdet_φ : det2D d (φ (ε / 2) - c₀) = 0 := hSegDet0 (φ (ε / 2)) (hSubSeg hφ_mem)
      have hdiff_eq : det2D d (φ (ε / 2) - c₀) - det2D d (q - c₀) = (ε / 2) * (d.1 ^ 2 + d.2 ^ 2) := by
        dsimp [det2D, φ, v_perp]
        ring
      have hpos_rhs : 0 < (ε / 2) * (d.1 ^ 2 + d.2 ^ 2) := mul_pos (by linarith) hd_pos
      linarith

    exact ⟨hDet_sub, hContGauge_sub, hUnion_sub, hInter_sub, hDisj_sub⟩

  
  obtain ⟨hSqDet, hSqGauge, hSqUnion, hSqInter, hSqDisj⟩ :=
    hRadialSubdiv (0, 0) 4 stdCorner2 (fun p => max (|p.1|) (|p.2|))
      tCut (fun t => sqPerimParam 1 (8 * t)) Z
      (by decide) hSqBaseDet hSqBaseGauge hSqBaseInter
      htCut0 htCutLast hStrictCut hQtrHits
      (fun m => (hSubQtrRim m).1) hSqSeg
      (fun m => ⟨rfl, (hZW_succ m).1⟩)

  obtain ⟨hDomDet, hDomGauge, hDomUnion, hDomInter, _⟩ :=
    hRadialSubdiv p₀ M (fun r => P_rim[r.val]'r.isLt) ρ
      (fun i => θ (tCut i)) (fc1cwPolyLoop2D P_rim) W
      hM3 hDet_rim hGauge_rim hInter_rim
      (by simp only [htCut0, hθ0])
      (by simp only [htCutLast, hθ1])
      hStrict_θCut hRimHits
      (fun m => (hSubQtrRim m).2) hPoly2DSeg
      (fun m => ⟨rfl, (hZW_succ m).2⟩)

  have hSqFan : IsSquareTri2 (List.ofFn T_sq) := by
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rcases List.mem_ofFn.mp hT with ⟨m, rfl⟩
      exact hSqDet m
    · intro i j hij
      let mi : Fin M_sub := ⟨i.val, by simpa [List.length_ofFn] using i.isLt⟩
      let mj : Fin M_sub := ⟨j.val, by simpa [List.length_ofFn] using j.isLt⟩
      have hmij : mi ≠ mj := fun h => hij (Fin.ext (Fin.mk.inj h))
      have hi_eq : (List.ofFn T_sq)[i] = T_sq mi := by simp [mi]
      have hj_eq : (List.ofFn T_sq)[j] = T_sq mj := by simp [mj]
      rw [hi_eq, hj_eq]
      exact hSqDisj mi mj hmij
    · rw [hSqBaseCover, hSqUnion]
      ext p
      simp [List.mem_ofFn, T_sq]

  have hNorm_sq : ∀ m : Fin M_sub, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      max (|(α₁ • Z m + α₂ • Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).1|)
          (|(α₁ • Z m + α₂ • Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).2|) =
        α₁ + α₂ := by
    intro m α₀ α₁ α₂ hα₀ hα₁ hα₂ hα
    have hg := (hSqGauge m).2 α₀ α₁ α₂ hα₀ hα₁ hα₂ hα
    simpa using hg

  exact ⟨hZW_succ, hPoly2DSeg, hSqFan, hSqInter, hNorm_sq,
    hDomDet, hDomGauge, hDomUnion, hDomInter⟩


theorem fc1ls_sector_homeo_and_clipped_lid (hRef2D : ∀ tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsSquareTri2 tris₁ → IsSquareTri2 tris₂ →
      let refTris := tris₁.flatMap (fun T => tris₂.flatMap (fun U => clipTriPair2D T U))
      IsSquareTri2 refTris ∧
      (∀ τ ∈ refTris,
        (∃ T ∈ tris₁, triHull2D τ ⊆ triHull2D T) ∧
        (∃ U ∈ tris₂, triHull2D τ ⊆ triHull2D U)))
    (N : ℕ) (tris : List (Finset (Fin N)))
    (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ : ℝ × ℝ → (Fin N → ℝ))
    (p₀ : ℝ × ℝ)
    (secs : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (ρ : ℝ × ℝ → ℝ)
    (D_star : Set (ℝ × ℝ))
    (M_sub : ℕ) (W Z : Fin M_sub → ℝ × ℝ) :
    let T_sq : Fin M_sub → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
      ((0, 0), Z m, Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)
    let T_dom : Fin M_sub → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
      (p₀, W m, W ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)
    IsSquareTri2 sqTris →
    ContinuousOn Φ (closedSquare2 1) →
    Set.InjOn Φ (closedSquare2 1) →
    Φ '' (closedSquare2 1) = surf2Carrier N tris →
    (∀ U ∈ sqTris,
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D U)) ∧
      (∃ f ∈ tris, Φ '' (triHull2D U) ⊆ simplexCarrier N f)) →
    (∀ p ∈ closedSquare2 1, Φ p ∈ surf2BdryCarrier N tris ↔ max (|p.1|) (|p.2|) = 1) →
    3 ≤ M_sub →
    IsSquareTri2 (List.ofFn T_sq) →
    (∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
      ∀ p ∈ triHull2D (T_sq m₁) ∩ triHull2D (T_sq m₂),
        p = (0, 0) ∨
        ((m₁.val + 1) % M_sub = m₂.val ∧ p ∈ segment ℝ (0, 0) (Z m₂)) ∨
        ((m₂.val + 1) % M_sub = m₁.val ∧ p ∈ segment ℝ (0, 0) (Z m₁))) →
    (∀ m : Fin M_sub, ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      max (|(α₁ • Z m + α₂ • Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).1|)
          (|(α₁ • Z m + α₂ • Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).2|) = α₁ + α₂) →
    (∀ m : Fin M_sub, 0 < det2D ((T_dom m).2.1 - p₀) ((T_dom m).2.2 - p₀)) →
    (∀ m : Fin M_sub,
      (∃ S ∈ secs, triHull2D (T_dom m) ⊆ triHull2D S) ∧
      (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        ρ (α₀ • p₀ + α₁ • (T_dom m).2.1 + α₂ • (T_dom m).2.2) = α₁ + α₂)) →
    D_star = (⋃ m : Fin M_sub, triHull2D (T_dom m)) →
    (∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
      ∀ q ∈ triHull2D (T_dom m₁) ∩ triHull2D (T_dom m₂),
        q = p₀ ∨
        ((m₁.val + 1) % M_sub = m₂.val ∧ q ∈ segment ℝ p₀ (W m₂)) ∨
        ((m₂.val + 1) % M_sub = m₁.val ∧ q ∈ segment ℝ p₀ (W m₁))) →
    (∀ m : Fin M_sub, ∃ U ∈ sqTris,
      segment ℝ (Z m) (Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ⊆ triHull2D U) →
    ∃ (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ_star : ℝ × ℝ → (Fin N → ℝ)),
      (∀ d ∈ lidTris2D, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) ∧
      (∀ i j : Fin lidTris2D.length, i ≠ j →
        Disjoint (interior (triHull2D (lidTris2D[i.val]'i.isLt)))
                 (interior (triHull2D (lidTris2D[j.val]'j.isLt)))) ∧
      D_star = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} ∧
      (∀ d ∈ lidTris2D,
        (∃ S ∈ secs, triHull2D d ⊆ triHull2D S) ∧
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ_star A (triHull2D d)) ∧
        (∀ q ∈ interior (triHull2D d), ρ q < 1) ∧
        (∃ f ∈ tris, Φ_star '' (triHull2D d) ⊆ simplexCarrier N f)) ∧
      ContinuousOn Φ_star D_star ∧
      Set.InjOn Φ_star D_star ∧
      Φ_star '' D_star = surf2Carrier N tris ∧
      (∀ q ∈ D_star, Φ_star q ∈ surf2BdryCarrier N tris ↔ ρ q = 1) ∧
      (∀ m : Fin M_sub, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
        Φ_star ((1 - δ) • W m + δ • W ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) =
          (1 - δ) • Φ (Z m) + δ • Φ (Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)) :=
by
  classical
  intro T_sq T_dom hSqTris hContΦ hInjΦ hImgΦ hTriΦ hBdryΦ _hM3 hSqFan hInterSq hNormSq
    hDetDom hSecGaugeDom hDstarEq hInterDom hSegSq
  let nxt : Fin M_sub → Fin M_sub := fun m =>
    ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩

  
  let cramerLin : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
    fun u v z w =>
      { toFun := fun ξ =>
          (det2D ξ v / det2D u v) • z + (det2D u ξ / det2D u v) • w
        map_add' := fun ξ₁ ξ₂ => by
          ext <;> simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> ring
        map_smul' := fun r ξ => by
          ext <;> simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, RingHom.id_apply] <;> ring }

  let cramerAff : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) →
      ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) :=
    fun A₀ A₁ A₂ B₀ B₁ B₂ =>
      let L := cramerLin (A₁ - A₀) (A₂ - A₀) (B₁ - B₀) (B₂ - B₀)
      L.toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (B₀ - L A₀)

  have hCramerEval : ∀ (A₀ A₁ A₂ B₀ B₁ B₂ x : ℝ × ℝ),
      cramerAff A₀ A₁ A₂ B₀ B₁ B₂ x =
        B₀ + cramerLin (A₁ - A₀) (A₂ - A₀) (B₁ - B₀) (B₂ - B₀) (x - A₀) := by
    intro A₀ A₁ A₂ B₀ B₁ B₂ x
    let L := cramerLin (A₁ - A₀) (A₂ - A₀) (B₁ - B₀) (B₂ - B₀)
    change L x + (B₀ - L A₀) = B₀ + L (x - A₀)
    rw [map_sub]
    abel

  have hCramerLinInv : ∀ {u v z w : ℝ × ℝ}, det2D u v ≠ 0 → det2D z w ≠ 0 →
      ∀ ξ : ℝ × ℝ, cramerLin z w u v (cramerLin u v z w ξ) = ξ := by
    intro u v z w huv hzw ξ
    let c₁ := det2D ξ v / det2D u v
    let c₂ := det2D u ξ / det2D u v
    have hd1 : det2D (c₁ • z + c₂ • w) w = c₁ * det2D z w := by
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hd2 : det2D z (c₁ • z + c₂ • w) = c₂ * det2D z w := by
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    change (det2D (c₁ • z + c₂ • w) w / det2D z w) • u +
           (det2D z (c₁ • z + c₂ • w) / det2D z w) • v = ξ
    rw [hd1, hd2, mul_div_cancel_right₀ c₁ hzw, mul_div_cancel_right₀ c₂ hzw]
    dsimp only [c₁, c₂]
    have hnum1 : det2D ξ v * u.1 + det2D u ξ * v.1 = ξ.1 * det2D u v := by
      simp only [det2D]; ring
    have hnum2 : det2D ξ v * u.2 + det2D u ξ * v.2 = ξ.2 * det2D u v := by
      simp only [det2D]; ring
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
      rw [hnum1, mul_div_cancel_right₀ _ huv]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
      rw [hnum2, mul_div_cancel_right₀ _ huv]

  have hCramerInv : ∀ {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ × ℝ},
      det2D (A₁ - A₀) (A₂ - A₀) ≠ 0 → det2D (B₁ - B₀) (B₂ - B₀) ≠ 0 →
      ∀ x : ℝ × ℝ, cramerAff B₀ B₁ B₂ A₀ A₁ A₂ (cramerAff A₀ A₁ A₂ B₀ B₁ B₂ x) = x := by
    intro A₀ A₁ A₂ B₀ B₁ B₂ hA hB x
    rw [hCramerEval, hCramerEval, add_sub_cancel_left, hCramerLinInv hA hB, add_sub_cancel]

  have hCramerBary : ∀ {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ × ℝ},
      det2D (A₁ - A₀) (A₂ - A₀) ≠ 0 →
      ∀ α₀ α₁ α₂ : ℝ, α₀ + α₁ + α₂ = 1 →
        cramerAff A₀ A₁ A₂ B₀ B₁ B₂ (α₀ • A₀ + α₁ • A₁ + α₂ • A₂) =
          α₀ • B₀ + α₁ • B₁ + α₂ • B₂ := by
    intro A₀ A₁ A₂ B₀ B₁ B₂ hA α₀ α₁ α₂ hsum
    let u := A₁ - A₀
    let v := A₂ - A₀
    let z := B₁ - B₀
    let w := B₂ - B₀
    have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
    have hdiff : (α₀ • A₀ + α₁ • A₁ + α₂ • A₂) - A₀ = α₁ • u + α₂ • v := by
      rw [hα₀]
      dsimp only [u, v]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hd1 : det2D (α₁ • u + α₂ • v) v = α₁ * det2D u v := by
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hd2 : det2D u (α₁ • u + α₂ • v) = α₂ * det2D u v := by
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hCramerEval]
    change B₀ + cramerLin u v z w ((α₀ • A₀ + α₁ • A₁ + α₂ • A₂) - A₀) = _
    rw [hdiff]
    change B₀ + ((det2D (α₁ • u + α₂ • v) v / det2D u v) • z +
                 (det2D u (α₁ • u + α₂ • v) / det2D u v) • w) = _
    rw [hd1, hd2, mul_div_cancel_right₀ α₁ hA, mul_div_cancel_right₀ α₂ hA, hα₀]
    dsimp only [z, w]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  have hCramerDet : ∀ {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ × ℝ},
      0 < det2D (A₁ - A₀) (A₂ - A₀) → 0 < det2D (B₁ - B₀) (B₂ - B₀) →
      ∀ τ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) →
        let G := cramerAff B₀ B₁ B₂ A₀ A₁ A₂
        let d := (G τ.1, G τ.2.1, G τ.2.2)
        0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
    intro A₀ A₁ A₂ B₀ B₁ B₂ hΔA hΔB τ hτ G d
    let u := A₁ - A₀
    let v := A₂ - A₀
    let z := B₁ - B₀
    let w := B₂ - B₀
    let η₁ := τ.2.1 - τ.1
    let η₂ := τ.2.2 - τ.1
    have hB_ne : det2D z w ≠ 0 := ne_of_gt hΔB
    have hd1 : d.2.1 - d.1 = cramerLin z w u v η₁ := by
      dsimp only [d, G, u, v, z, w, η₁]
      rw [hCramerEval, hCramerEval, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    have hd2 : d.2.2 - d.1 = cramerLin z w u v η₂ := by
      dsimp only [d, G, u, v, z, w, η₂]
      rw [hCramerEval, hCramerEval, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    let a₁ := det2D η₁ w / det2D z w
    let a₂ := det2D z η₁ / det2D z w
    let b₁ := det2D η₂ w / det2D z w
    let b₂ := det2D z η₂ / det2D z w
    have hbilin : det2D (a₁ • u + a₂ • v) (b₁ • u + b₂ • v) = (a₁ * b₂ - a₂ * b₁) * det2D u v := by
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hnum : det2D η₁ w * det2D z η₂ - det2D z η₁ * det2D η₂ w = det2D z w * det2D η₁ η₂ := by
      simp only [det2D]
      ring
    have hcoef : a₁ * b₂ - a₂ * b₁ = det2D η₁ η₂ / det2D z w := by
      dsimp only [a₁, a₂, b₁, b₂]
      calc (det2D η₁ w / det2D z w) * (det2D z η₂ / det2D z w) -
             (det2D z η₁ / det2D z w) * (det2D η₂ w / det2D z w)
          = (det2D η₁ w * det2D z η₂ - det2D z η₁ * det2D η₂ w) / (det2D z w * det2D z w) := by ring
        _ = (det2D z w * det2D η₁ η₂) / (det2D z w * det2D z w) := by rw [hnum]
        _ = det2D η₁ η₂ / det2D z w := mul_div_mul_left _ _ hB_ne
    rw [hd1, hd2]
    change 0 < det2D (a₁ • u + a₂ • v) (b₁ • u + b₂ • v)
    rw [hbilin, hcoef]
    exact mul_pos (div_pos hτ hΔB) hΔA

  have hAffTriHull : ∀ (G : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (τ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      triHull2D (G τ.1, G τ.2.1, G τ.2.2) = G '' triHull2D τ := by
    intro G τ
    unfold triHull2D
    rw [G.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]

  have hCramerSelfHull : ∀ {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ × ℝ},
      det2D (A₁ - A₀) (A₂ - A₀) ≠ 0 →
      cramerAff A₀ A₁ A₂ B₀ B₁ B₂ '' triHull2D (A₀, A₁, A₂) = triHull2D (B₀, B₁, B₂) := by
    intro A₀ A₁ A₂ B₀ B₁ B₂ hA
    rw [← hAffTriHull]
    have h0 : cramerAff A₀ A₁ A₂ B₀ B₁ B₂ A₀ = B₀ := by
      simpa using hCramerBary (B₀ := B₀) (B₁ := B₁) (B₂ := B₂) hA 1 0 0 (by norm_num)
    have h1 : cramerAff A₀ A₁ A₂ B₀ B₁ B₂ A₁ = B₁ := by
      simpa using hCramerBary (B₀ := B₀) (B₁ := B₁) (B₂ := B₂) hA 0 1 0 (by norm_num)
    have h2 : cramerAff A₀ A₁ A₂ B₀ B₁ B₂ A₂ = B₂ := by
      simpa using hCramerBary (B₀ := B₀) (B₁ := B₁) (B₂ := B₂) hA 0 0 1 (by norm_num)
    rw [h0, h1, h2]

  have hCramerInt : ∀ {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ × ℝ},
      det2D (A₁ - A₀) (A₂ - A₀) ≠ 0 → det2D (B₁ - B₀) (B₂ - B₀) ≠ 0 →
      ∀ τ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        let G := cramerAff B₀ B₁ B₂ A₀ A₁ A₂
        interior (triHull2D (G τ.1, G τ.2.1, G τ.2.2)) = G '' interior (triHull2D τ) := by
    intro A₀ A₁ A₂ B₀ B₁ B₂ hA hB τ G
    let F₀ := cramerAff A₀ A₁ A₂ B₀ B₁ B₂
    let h_aff : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := G
        invFun := F₀
        left_inv := hCramerInv hB hA
        right_inv := hCramerInv hA hB
        continuous_toFun := G.continuous_of_finiteDimensional
        continuous_invFun := F₀.continuous_of_finiteDimensional }
    rw [hAffTriHull G τ]
    exact (h_aff.image_interior (triHull2D τ)).symm

  
  have hDetSq : ∀ m : Fin M_sub, 0 < det2D (Z m - (0, 0)) (Z (nxt m) - (0, 0)) := by
    intro m
    exact hSqFan.1 (T_sq m) (List.mem_ofFn.mpr ⟨m, rfl⟩)

  let F : Fin M_sub → ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) := fun m =>
    cramerAff p₀ (W m) (W (nxt m)) (0, 0) (Z m) (Z (nxt m))
  let F_inv : Fin M_sub → ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) := fun m =>
    cramerAff (0, 0) (Z m) (Z (nxt m)) p₀ (W m) (W (nxt m))

  have hF_bary : ∀ (m : Fin M_sub) (α₀ α₁ α₂ : ℝ), α₀ + α₁ + α₂ = 1 →
      F m (α₀ • p₀ + α₁ • W m + α₂ • W (nxt m)) =
        α₀ • (0, 0) + α₁ • Z m + α₂ • Z (nxt m) := by
    intro m α₀ α₁ α₂ hsum
    exact hCramerBary (ne_of_gt (hDetDom m)) α₀ α₁ α₂ hsum

  have hFinv_bary : ∀ (m : Fin M_sub) (α₀ α₁ α₂ : ℝ), α₀ + α₁ + α₂ = 1 →
      F_inv m (α₀ • (0, 0) + α₁ • Z m + α₂ • Z (nxt m)) =
        α₀ • p₀ + α₁ • W m + α₂ • W (nxt m) := by
    intro m α₀ α₁ α₂ hsum
    exact hCramerBary (ne_of_gt (hDetSq m)) α₀ α₁ α₂ hsum

  have hRayCompat : ∀ (c₀ c₁ : ℝ × ℝ) (V U : Fin M_sub → ℝ × ℝ)
      (G : Fin M_sub → (ℝ × ℝ) → (ℝ × ℝ)),
      (∀ (m : Fin M_sub) (α₀ α₁ α₂ : ℝ), α₀ + α₁ + α₂ = 1 →
        G m (α₀ • c₀ + α₁ • V m + α₂ • V (nxt m)) =
          α₀ • c₁ + α₁ • U m + α₂ • U (nxt m)) →
      (∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
        ∀ x ∈ triHull2D (c₀, V m₁, V (nxt m₁)) ∩ triHull2D (c₀, V m₂, V (nxt m₂)),
          x = c₀ ∨
          ((m₁.val + 1) % M_sub = m₂.val ∧ x ∈ segment ℝ c₀ (V m₂)) ∨
          ((m₂.val + 1) % M_sub = m₁.val ∧ x ∈ segment ℝ c₀ (V m₁))) →
      ∀ (m₁ m₂ : Fin M_sub) (x : ℝ × ℝ),
        x ∈ triHull2D (c₀, V m₁, V (nxt m₁)) →
        x ∈ triHull2D (c₀, V m₂, V (nxt m₂)) →
        G m₁ x = G m₂ x := by
    intro c₀ c₁ V U G hBary hInter m₁ m₂ x hx₁ hx₂
    by_cases hm : m₁ = m₂
    · subst hm; rfl
    · rcases hInter m₁ m₂ hm x ⟨hx₁, hx₂⟩ with rfl | ⟨hadj, hseg⟩ | ⟨hadj, hseg⟩
      · have h1 := hBary m₁ 1 0 0 (by norm_num)
        have h2 := hBary m₂ 1 0 0 (by norm_num)
        simp only [one_smul, zero_smul, add_zero] at h1 h2
        rw [h1, h2]
      · have hnxt : nxt m₁ = m₂ := Fin.ext hadj
        rcases hseg with ⟨a, b, _ha, _hb, hab, rfl⟩
        have h1 : G m₁ (a • c₀ + (0 : ℝ) • V m₁ + b • V (nxt m₁)) =
            a • c₁ + (0 : ℝ) • U m₁ + b • U (nxt m₁) :=
          hBary m₁ a 0 b (by linarith)
        have h2 : G m₂ (a • c₀ + b • V m₂ + (0 : ℝ) • V (nxt m₂)) =
            a • c₁ + b • U m₂ + (0 : ℝ) • U (nxt m₂) :=
          hBary m₂ a b 0 (by linarith)
        rw [hnxt] at h1
        simp only [zero_smul, add_zero] at h1 h2
        rw [h1, h2]
      · have hnxt : nxt m₂ = m₁ := Fin.ext hadj
        rcases hseg with ⟨a, b, _ha, _hb, hab, rfl⟩
        have h1 : G m₁ (a • c₀ + b • V m₁ + (0 : ℝ) • V (nxt m₁)) =
            a • c₁ + b • U m₁ + (0 : ℝ) • U (nxt m₁) :=
          hBary m₁ a b 0 (by linarith)
        have h2 : G m₂ (a • c₀ + (0 : ℝ) • V m₂ + b • V (nxt m₂)) =
            a • c₁ + (0 : ℝ) • U m₂ + b • U (nxt m₂) :=
          hBary m₂ a 0 b (by linarith)
        rw [hnxt] at h2
        simp only [zero_smul, add_zero] at h1 h2
        rw [h1, h2]

  let Ω : ℝ × ℝ → ℝ × ℝ := fun q =>
    if h : ∃ m : Fin M_sub, q ∈ triHull2D (T_dom m) then F (Classical.choose h) q else (0, 0)
  let Ω_inv : ℝ × ℝ → ℝ × ℝ := fun p =>
    if h : ∃ m : Fin M_sub, p ∈ triHull2D (T_sq m) then F_inv (Classical.choose h) p else p₀

  have hEqΩ : ∀ m : Fin M_sub, Set.EqOn Ω (F m) (triHull2D (T_dom m)) := by
    intro m q hq
    have hex : ∃ m' : Fin M_sub, q ∈ triHull2D (T_dom m') := ⟨m, hq⟩
    dsimp only [Ω]
    rw [dif_pos hex]
    exact hRayCompat p₀ (0, 0) W Z (fun k => F k) hF_bary hInterDom
      (Classical.choose hex) m q (Classical.choose_spec hex) hq

  have hEqΩinv : ∀ m : Fin M_sub, Set.EqOn Ω_inv (F_inv m) (triHull2D (T_sq m)) := by
    intro m p hp
    have hex : ∃ m' : Fin M_sub, p ∈ triHull2D (T_sq m') := ⟨m, hp⟩
    dsimp only [Ω_inv]
    rw [dif_pos hex]
    exact hRayCompat (0, 0) p₀ Z W (fun k => F_inv k) hFinv_bary hInterSq
      (Classical.choose hex) m p (Classical.choose_spec hex) hp

  have hMemDstar : ∀ q : ℝ × ℝ, q ∈ D_star ↔ ∃ m : Fin M_sub, q ∈ triHull2D (T_dom m) := by
    intro q
    rw [hDstarEq, Set.mem_iUnion]

  have hMemSqFan : ∀ p : ℝ × ℝ, p ∈ closedSquare2 1 ↔ ∃ m : Fin M_sub, p ∈ triHull2D (T_sq m) := by
    intro p
    rw [hSqFan.2.2]
    simp only [Set.mem_setOf_eq, List.mem_ofFn, exists_exists_eq_and]

  have hF_mem : ∀ (m : Fin M_sub) {q : ℝ × ℝ},
      q ∈ triHull2D (T_dom m) → F m q ∈ triHull2D (T_sq m) := by
    intro m q hq
    have hImg := hCramerSelfHull (B₀ := (0, 0)) (B₁ := Z m) (B₂ := Z (nxt m)) (ne_of_gt (hDetDom m))
    change F m '' triHull2D (T_dom m) = triHull2D (T_sq m) at hImg
    rw [← hImg]
    exact Set.mem_image_of_mem (F m) hq

  have hFinv_mem : ∀ (m : Fin M_sub) {p : ℝ × ℝ},
      p ∈ triHull2D (T_sq m) → F_inv m p ∈ triHull2D (T_dom m) := by
    intro m p hp
    have hImg := hCramerSelfHull (B₀ := p₀) (B₁ := W m) (B₂ := W (nxt m)) (ne_of_gt (hDetSq m))
    change F_inv m '' triHull2D (T_sq m) = triHull2D (T_dom m) at hImg
    rw [← hImg]
    exact Set.mem_image_of_mem (F_inv m) hp

  have hMapsΩ : Set.MapsTo Ω D_star (closedSquare2 1) := by
    intro q hq
    obtain ⟨m, hqm⟩ := (hMemDstar q).mp hq
    rw [hMemSqFan]
    exact ⟨m, hEqΩ m hqm ▸ hF_mem m hqm⟩

  have hMapsΩinv : Set.MapsTo Ω_inv (closedSquare2 1) D_star := by
    intro p hp
    obtain ⟨m, hpm⟩ := (hMemSqFan p).mp hp
    rw [hMemDstar]
    exact ⟨m, hEqΩinv m hpm ▸ hFinv_mem m hpm⟩

  have hLeftΩ : ∀ q ∈ D_star, Ω_inv (Ω q) = q := by
    intro q hq
    obtain ⟨m, hqm⟩ := (hMemDstar q).mp hq
    rw [hEqΩ m hqm, hEqΩinv m (hF_mem m hqm)]
    exact hCramerInv (ne_of_gt (hDetDom m)) (ne_of_gt (hDetSq m)) q

  have hRightΩ : ∀ p ∈ closedSquare2 1, Ω (Ω_inv p) = p := by
    intro p hp
    obtain ⟨m, hpm⟩ := (hMemSqFan p).mp hp
    rw [hEqΩinv m hpm, hEqΩ m (hFinv_mem m hpm)]
    exact hCramerInv (ne_of_gt (hDetSq m)) (ne_of_gt (hDetDom m)) p

  have hContList : ∀ L : List (Fin M_sub),
      IsClosed {q : ℝ × ℝ | ∃ m ∈ L, q ∈ triHull2D (T_dom m)} ∧
      ContinuousOn Ω {q : ℝ × ℝ | ∃ m ∈ L, q ∈ triHull2D (T_dom m)} := by
    intro L
    induction L with
    | nil =>
      have hEmpty : {q : ℝ × ℝ | ∃ m ∈ ([] : List (Fin M_sub)), q ∈ triHull2D (T_dom m)} = ∅ := by
        ext q; simp
      rw [hEmpty]
      exact ⟨isClosed_empty, continuousOn_empty Ω⟩
    | cons m ms ih =>
      have hSetEq : {q : ℝ × ℝ | ∃ k ∈ m :: ms, q ∈ triHull2D (T_dom k)} =
          triHull2D (T_dom m) ∪ {q : ℝ × ℝ | ∃ k ∈ ms, q ∈ triHull2D (T_dom k)} := by
        ext q
        simp only [List.mem_cons, exists_eq_or_imp, Set.mem_setOf_eq, Set.mem_union]
      rw [hSetEq]
      have hFin_m : ({p₀, W m, W (nxt m)} : Set (ℝ × ℝ)).Finite :=
        Set.Finite.insert p₀ (Set.Finite.insert (W m) (Set.finite_singleton (W (nxt m))))
      have hCl_m : IsClosed (triHull2D (T_dom m)) :=
        (hFin_m.isCompact_convexHull ℝ).isClosed
      have hCont_m : ContinuousOn Ω (triHull2D (T_dom m)) :=
        (F m).continuous_of_finiteDimensional.continuousOn.congr (fun q hq => hEqΩ m hq)
      exact ⟨hCl_m.union ih.1, hCont_m.union_of_isClosed ih.2 hCl_m ih.1⟩

  have hContΩ : ContinuousOn Ω D_star := by
    have hAll : D_star = {q : ℝ × ℝ | ∃ m ∈ List.finRange M_sub, q ∈ triHull2D (T_dom m)} := by
      ext q
      rw [hMemDstar]
      simp only [List.mem_finRange, true_and, Set.mem_setOf_eq]
    rw [hAll]
    exact (hContList (List.finRange M_sub)).2

  have hTriHullBary : ∀ (A B C q : ℝ × ℝ),
      q ∈ triHull2D (A, B, C) →
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • A + α₁ • B + α₂ • C := by
    intro A B C q hq
    let M : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ p = α₀ • A + α₁ • B + α₂ • C}
    have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ M := by
      rintro p (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConv : Convex ℝ M := by
      rintro p₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
             p₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ a c ha hc hac
      refine ⟨a * α₀ + c * β₀, a * α₁ + c * β₁, a * α₂ + c * β₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      ext <;> simp <;> ring
    exact convexHull_min hSub hConv hq

  have hGaugeEq : ∀ q ∈ D_star, max (|(Ω q).1|) (|(Ω q).2|) = ρ q := by
    intro q hq
    obtain ⟨m, hqm⟩ := (hMemDstar q).mp hq
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, hq_eq⟩ := hTriHullBary p₀ (W m) (W (nxt m)) q hqm
    have hΩq : Ω q = α₁ • Z m + α₂ • Z (nxt m) := by
      rw [hEqΩ m hqm, hq_eq, hF_bary m α₀ α₁ α₂ hsum]
      ext <;> simp
    have hρq : ρ q = α₁ + α₂ := by
      rw [hq_eq]
      exact (hSecGaugeDom m).2 α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
    rw [hΩq, hρq]
    exact hNormSq m α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum

  
  have hIntSqLt : ∀ p ∈ interior (closedSquare2 1), max (|p.1|) (|p.2|) < 1 := by
    intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let s₁ : ℝ := if 0 ≤ p.1 then 1 else -1
    let s₂ : ℝ := if 0 ≤ p.2 then 1 else -1
    let p' : ℝ × ℝ := (p.1 + δ * s₁, p.2 + δ * s₂)
    have hs₁_abs : |s₁| = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hs₂_abs : |s₂| = 1 := by dsimp [s₂]; split_ifs <;> norm_num
    have hp'_ball : p' ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      have hd1 : dist p'.1 p.1 < ε := by
        rw [Real.dist_eq]
        have heq : p'.1 - p.1 = δ * s₁ := by dsimp [p']; ring
        rw [heq, abs_mul, abs_of_pos hδ_pos, hs₁_abs, mul_one]
        dsimp [δ]; linarith
      have hd2 : dist p'.2 p.2 < ε := by
        rw [Real.dist_eq]
        have heq : p'.2 - p.2 = δ * s₂ := by dsimp [p']; ring
        rw [heq, abs_mul, abs_of_pos hδ_pos, hs₂_abs, mul_one]
        dsimp [δ]; linarith
      exact max_lt hd1 hd2
    have hp'_sq : p' ∈ closedSquare2 1 := interior_subset (hball hp'_ball)
    rcases hp'_sq with ⟨h1, h2⟩
    have hp1 : |p.1| < 1 := by
      dsimp [p', s₁] at h1
      split_ifs at h1 with hp1_nn
      · linarith [abs_of_nonneg hp1_nn, le_abs_self (p.1 + δ * 1)]
      · push_neg at hp1_nn
        linarith [abs_of_neg hp1_nn, neg_le_abs (p.1 + δ * (-1))]
    have hp2 : |p.2| < 1 := by
      dsimp [p', s₂] at h2
      split_ifs at h2 with hp2_nn
      · linarith [abs_of_nonneg hp2_nn, le_abs_self (p.2 + δ * 1)]
      · push_neg at hp2_nn
        linarith [abs_of_neg hp2_nn, neg_le_abs (p.2 + δ * (-1))]
    exact max_lt hp1 hp2

  let refTris := (List.ofFn T_sq).flatMap (fun T => sqTris.flatMap (fun U => clipTriPair2D T U))
  obtain ⟨⟨hRefDet, hRefDisj, hRefCov⟩, hRefSub⟩ :=
    hRef2D (List.ofFn T_sq) sqTris hSqFan hSqTris
  let dOf : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun τ => (Ω_inv τ.1, Ω_inv τ.2.1, Ω_inv τ.2.2)
  let lidTris2D := refTris.map dOf
  let Φ_star : ℝ × ℝ → (Fin N → ℝ) := fun q => Φ (Ω q)

  have hTauProps : ∀ τ ∈ refTris,
      triHull2D τ ⊆ closedSquare2 1 ∧
      0 < det2D ((dOf τ).2.1 - (dOf τ).1) ((dOf τ).2.2 - (dOf τ).1) ∧
      triHull2D (dOf τ) = Ω_inv '' triHull2D τ ∧
      interior (triHull2D (dOf τ)) = Ω_inv '' interior (triHull2D τ) ∧
      ∃ m : Fin M_sub, ∃ U ∈ sqTris,
        triHull2D (dOf τ) ⊆ triHull2D (T_dom m) ∧
        triHull2D τ ⊆ triHull2D U := by
    intro τ hτ
    have hτ_sq : triHull2D τ ⊆ closedSquare2 1 := by
      intro p hp
      rw [hRefCov]
      exact ⟨τ, hτ, hp⟩
    obtain ⟨⟨T, hT_mem, hτ_T⟩, ⟨U, hU_mem, hτ_U⟩⟩ := hRefSub τ hτ
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hT_mem
    have hv1 : τ.1 ∈ triHull2D (T_sq m) := hτ_T (subset_convexHull ℝ _ (by simp))
    have hv2 : τ.2.1 ∈ triHull2D (T_sq m) := hτ_T (subset_convexHull ℝ _ (by simp))
    have hv3 : τ.2.2 ∈ triHull2D (T_sq m) := hτ_T (subset_convexHull ℝ _ (by simp))
    have hd_eq_F : dOf τ = (F_inv m τ.1, F_inv m τ.2.1, F_inv m τ.2.2) := by
      dsimp only [dOf]
      rw [hEqΩinv m hv1, hEqΩinv m hv2, hEqΩinv m hv3]
    have hdet : 0 < det2D ((dOf τ).2.1 - (dOf τ).1) ((dOf τ).2.2 - (dOf τ).1) := by
      rw [hd_eq_F]
      exact hCramerDet (hDetDom m) (hDetSq m) τ (hRefDet τ hτ)
    have hhull_F : triHull2D (dOf τ) = F_inv m '' triHull2D τ := by
      rw [hd_eq_F]
      exact hAffTriHull (F_inv m) τ
    have hhull_Ω : triHull2D (dOf τ) = Ω_inv '' triHull2D τ := by
      rw [hhull_F, ((hEqΩinv m).mono hτ_T).image_eq]
    have hint_F : interior (triHull2D (dOf τ)) = F_inv m '' interior (triHull2D τ) := by
      rw [hd_eq_F]
      exact hCramerInt (ne_of_gt (hDetDom m)) (ne_of_gt (hDetSq m)) τ
    have hint_Ω : interior (triHull2D (dOf τ)) = Ω_inv '' interior (triHull2D τ) := by
      rw [hint_F, ((hEqΩinv m).mono (interior_subset.trans hτ_T)).image_eq]
    have hsub_dom : triHull2D (dOf τ) ⊆ triHull2D (T_dom m) := by
      rw [hhull_F]
      rintro _ ⟨p, hp, rfl⟩
      exact hFinv_mem m (hτ_T hp)
    exact ⟨hτ_sq, hdet, hhull_Ω, hint_Ω, m, U, hU_mem, hsub_dom, hτ_U⟩

  
  refine ⟨lidTris2D, Φ_star, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro d hd
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hd
    exact (hTauProps τ hτ).2.1
  · 
    intro i j hij
    have hlen : lidTris2D.length = refTris.length := List.length_map _
    let i' : Fin refTris.length := ⟨i.val, hlen ▸ i.isLt⟩
    let j' : Fin refTris.length := ⟨j.val, hlen ▸ j.isLt⟩
    have hij' : i' ≠ j' := by
      intro h
      have hval : i'.val = j'.val := congrArg Fin.val h
      exact hij (Fin.ext hval)
    have hi_eq : lidTris2D[i.val]'i.isLt = dOf (refTris[i'.val]'i'.isLt) := by
      simp [lidTris2D, i']
    have hj_eq : lidTris2D[j.val]'j.isLt = dOf (refTris[j'.val]'j'.isLt) := by
      simp [lidTris2D, j']
    rw [hi_eq, hj_eq, Set.disjoint_left]
    have hPi := hTauProps (refTris[i'.val]'i'.isLt) (List.getElem_mem _)
    have hPj := hTauProps (refTris[j'.val]'j'.isLt) (List.getElem_mem _)
    rw [hPi.2.2.2.1, hPj.2.2.2.1]
    rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
    have hp₁_sq : p₁ ∈ closedSquare2 1 := hPi.1 (interior_subset hp₁)
    have hp₂_sq : p₂ ∈ closedSquare2 1 := hPj.1 (interior_subset hp₂)
    have hp_eq : p₁ = p₂ := by
      calc p₁ = Ω (Ω_inv p₁) := (hRightΩ p₁ hp₁_sq).symm
        _ = Ω (Ω_inv p₂) := by rw [heq]
        _ = p₂ := hRightΩ p₂ hp₂_sq
    subst hp_eq
    exact Set.disjoint_left.mp (hRefDisj i' j' hij') hp₁ hp₂
  · 
    ext q
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hq
      have hΩq : Ω q ∈ closedSquare2 1 := hMapsΩ hq
      rw [hRefCov] at hΩq
      obtain ⟨τ, hτ, hq_τ⟩ := hΩq
      refine ⟨dOf τ, List.mem_map_of_mem hτ, ?_⟩
      rw [(hTauProps τ hτ).2.2.1]
      exact ⟨Ω q, hq_τ, hLeftΩ q hq⟩
    · rintro ⟨d, hd, hqd⟩
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hd
      obtain ⟨m, _U, _hU, hsub_dom, _⟩ := (hTauProps τ hτ).2.2.2.2
      exact (hMemDstar q).mpr ⟨m, hsub_dom hqd⟩
  · 
    intro d hd
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hτ_sq, _hdet, hhull_Ω, hint_Ω, m, U, hU_mem, hsub_dom, hτ_U⟩ := hTauProps τ hτ
    have hImg_d_U : Ω '' triHull2D (dOf τ) ⊆ triHull2D U := by
      rw [hhull_Ω]
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [hRightΩ p (hτ_sq hp)]
      exact hτ_U hp
    obtain ⟨⟨A_U, hEqU⟩, ⟨f, hf_mem, hSub_f⟩⟩ := hTriΦ U hU_mem
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨S, hS_mem, hSub_S⟩ := (hSecGaugeDom m).1
      exact ⟨S, hS_mem, hsub_dom.trans hSub_S⟩
    · refine ⟨A_U.comp (F m), ?_⟩
      intro q hqd
      have hΩq_U : Ω q ∈ triHull2D U := hImg_d_U (Set.mem_image_of_mem Ω hqd)
      dsimp only [Φ_star]
      rw [hEqU hΩq_U, hEqΩ m (hsub_dom hqd)]
      rfl
    · intro q hq_int
      rw [hint_Ω] at hq_int
      rcases hq_int with ⟨p, hp_int, rfl⟩
      have hp_int_sq : p ∈ interior (closedSquare2 1) := interior_mono hτ_sq hp_int
      have hp_sq : p ∈ closedSquare2 1 := interior_subset hp_int_sq
      have hq_D : Ω_inv p ∈ D_star := hMapsΩinv hp_sq
      rw [← hGaugeEq (Ω_inv p) hq_D, hRightΩ p hp_sq]
      exact hIntSqLt p hp_int_sq
    · refine ⟨f, hf_mem, ?_⟩
      rintro _ ⟨q, hqd, rfl⟩
      exact hSub_f ⟨Ω q, hImg_d_U (Set.mem_image_of_mem Ω hqd), rfl⟩
  · 
    exact hContΦ.comp hContΩ hMapsΩ
  · 
    intro q₁ hq₁ q₂ hq₂ hEq
    have hΩ_eq : Ω q₁ = Ω q₂ := hInjΦ (hMapsΩ hq₁) (hMapsΩ hq₂) hEq
    calc q₁ = Ω_inv (Ω q₁) := (hLeftΩ q₁ hq₁).symm
      _ = Ω_inv (Ω q₂) := by rw [hΩ_eq]
      _ = q₂ := hLeftΩ q₂ hq₂
  · 
    have hImgΩ : Ω '' D_star = closedSquare2 1 := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hMapsΩ hq
      · intro hp
        exact ⟨Ω_inv p, hMapsΩinv hp, hRightΩ p hp⟩
    change (Φ ∘ Ω) '' D_star = surf2Carrier N tris
    rw [Set.image_comp, hImgΩ, hImgΦ]
  · 
    intro q hq
    dsimp only [Φ_star]
    rw [hBdryΦ (Ω q) (hMapsΩ hq), hGaugeEq q hq]
  · 
    intro m δ hδ
    have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
    have hsum1 : (1 - δ) + δ = 1 := sub_add_cancel 1 δ
    let q_δ : ℝ × ℝ := (1 - δ) • W m + δ • W (nxt m)
    have hWm_mem : W m ∈ triHull2D (T_dom m) := subset_convexHull ℝ _ (by simp [T_dom, nxt])
    have hWnxt_mem : W (nxt m) ∈ triHull2D (T_dom m) := subset_convexHull ℝ _ (by simp [T_dom, nxt])
    have hqδ_mem : q_δ ∈ triHull2D (T_dom m) :=
      (convex_convexHull ℝ _) hWm_mem hWnxt_mem h1δ hδ.1 hsum1
    have hΩ_qδ : Ω q_δ = (1 - δ) • Z m + δ • Z (nxt m) := by
      rw [hEqΩ m hqδ_mem]
      have hqδ_bary : q_δ = (0 : ℝ) • p₀ + (1 - δ) • W m + δ • W (nxt m) := by
        simp [q_δ]
      rw [hqδ_bary, hF_bary m 0 (1 - δ) δ (by ring), zero_smul, zero_add]
    obtain ⟨U, hU_mem, hSeg_U⟩ := hSegSq m
    obtain ⟨A_U, hEqU⟩ := (hTriΦ U hU_mem).1
    have hZm_U : Z m ∈ triHull2D U := hSeg_U (left_mem_segment ℝ _ _)
    have hZnxt_U : Z (nxt m) ∈ triHull2D U := hSeg_U (right_mem_segment ℝ _ _)
    have hpδ_U : (1 - δ) • Z m + δ • Z (nxt m) ∈ triHull2D U :=
      hSeg_U ⟨1 - δ, δ, h1δ, hδ.1, hsum1, rfl⟩
    change Φ (Ω q_δ) = (1 - δ) • Φ (Z m) + δ • Φ (Z (nxt m))
    rw [hΩ_qδ, hEqU hpδ_U, hEqU hZm_U, hEqU hZnxt_U]
    exact Convex.combo_affine_apply hsum1


theorem fc1c_star_lid_param_and_triangulation (hDiskParam : CombDisk2SquareParamProp)
    (hRef2D : ∀ tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsSquareTri2 tris₁ → IsSquareTri2 tris₂ →
      let refTris := tris₁.flatMap (fun T => tris₂.flatMap (fun U => clipTriPair2D T U))
      IsSquareTri2 refTris ∧
      (∀ τ ∈ refTris,
        (∃ T ∈ tris₁, triHull2D τ ⊆ triHull2D T) ∧
        (∃ U ∈ tris₂, triHull2D τ ⊆ triHull2D U)))
    (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
    (p₀ : ℝ × ℝ) (Q : List (ℝ × ℝ)) (mOf : Fin Q.length → ℕ)
    (hDisk : IsCombDisk2 N tris)
    (hCyc : IsBdryCycleWalk2 N tris cyc)
    (hQ3 : 3 ≤ Q.length)
    (hmPos : ∀ i : Fin Q.length, 1 ≤ mOf i)
    (hLen : (fc1cwRimVerts2D p₀ Q mOf).length = cyc.length)
    (hDet : ∀ S ∈ fc1cDualSectors p₀ Q, 0 < det2D (S.2.1 - p₀) (S.2.2 - p₀))
    (hDisjInt : ∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
      Disjoint (interior (triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt)))
               (interior (triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt))))
    (hInter : ∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
      ∀ q ∈ triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt) ∩
            triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt),
        q = p₀ ∨
        ((a.val + 1) % (fc1cDualSectors p₀ Q).length = b.val ∧
          q ∈ segment ℝ p₀ ((fc1cDualSectors p₀ Q)[a.val]'a.isLt).2.2) ∨
        ((b.val + 1) % (fc1cDualSectors p₀ Q).length = a.val ∧
          q ∈ segment ℝ p₀ ((fc1cDualSectors p₀ Q)[b.val]'b.isLt).2.2))
    (hGauge : ∀ S ∈ fc1cDualSectors p₀ Q, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      fc1cDualGauge p₀ Q (α₀ • p₀ + α₁ • S.2.1 + α₂ • S.2.2) = α₁ + α₂) :
    let P_rim := fc1cwRimVerts2D p₀ Q mOf
    let D_star := fc1cDualStarSet p₀ Q
    ∃ (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ_star : ℝ × ℝ → (Fin N → ℝ)),
      (∀ d ∈ lidTris2D, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) ∧
      (∀ i j : Fin lidTris2D.length, i ≠ j →
        Disjoint (interior (triHull2D (lidTris2D[i.val]'i.isLt)))
                 (interior (triHull2D (lidTris2D[j.val]'j.isLt)))) ∧
      D_star = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} ∧
      (∀ d ∈ lidTris2D,
        (∃ S ∈ fc1cDualSectors p₀ Q, triHull2D d ⊆ triHull2D S) ∧
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ_star A (triHull2D d)) ∧
        (∀ q ∈ interior (triHull2D d), fc1cDualGauge p₀ Q q < 1) ∧
        (∃ f ∈ tris, Φ_star '' (triHull2D d) ⊆ simplexCarrier N f)) ∧
      ContinuousOn Φ_star D_star ∧
      Set.InjOn Φ_star D_star ∧
      Φ_star '' D_star = surf2Carrier N tris ∧
      (∀ q ∈ D_star, Φ_star q ∈ surf2BdryCarrier N tris ↔ fc1cDualGauge p₀ Q q = 1) ∧
      (∀ r : Fin P_rim.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        Φ_star ((1 - β) • (P_rim[r.val]'r.isLt) +
                β • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
          (1 - β) • (Pi.single (cyc[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLen)) (1 : ℝ) : Fin N → ℝ) +
          β • (Pi.single (cyc[(r.val + 1) % cyc.length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLen)))) (1 : ℝ) : Fin N → ℝ)) :=
by
  intro P_rim D_star
  obtain ⟨sqTris, Φ, θ, hSqTris, hContΦ, hInjΦ, hImgΦ, hTriΦ, hBdryΦ,
    hContθ, hθ0, hθ1, hθIcc, hPerimΦ⟩ := hDiskParam N tris cyc hDisk hCyc
  obtain ⟨hM3, hDet_rim, hSecGauge_rim, hUnion_rim, _hDisj_rim, hInter_rim⟩ :=
    fc1ls_dual_rim_subsector_fan p₀ Q mOf hQ3 hmPos hDet hDisjInt hInter hGauge
  obtain ⟨hStrictθ, hLoopSeg, M_sub, tCut, hMsub4, htCut0, htCutLast, hStrictCut,
    hQtrHits, hRimHits_cyc, hSubProps, hBetaLookup⟩ :=
    fc1ls_perim_strict_mono_and_cuts N cyc sqTris Φ θ hCyc.1 hCyc.2.1
      hSqTris hInjΦ hContθ hθ0 hθ1 hθIcc hPerimΦ
  have hLen_cast : (cyc.length : ℝ) = (P_rim.length : ℝ) := by
    change (cyc.length : ℝ) = ((fc1cwRimVerts2D p₀ Q mOf).length : ℝ)
    exact_mod_cast hLen.symm
  have hRimHits_P : ∀ r : Fin P_rim.length, ∃ a b : Fin (M_sub + 1),
      a.val < b.val ∧
      θ (tCut a) = (r.val : ℝ) / (P_rim.length : ℝ) ∧
      θ (tCut b) = ((r.val : ℝ) + 1) / (P_rim.length : ℝ) := by
    intro r
    obtain ⟨a, b, hab, ha, hb⟩ := hRimHits_cyc ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLen⟩
    rw [hLen_cast] at ha hb
    exact ⟨a, b, hab, ha, hb⟩
  have hSubQtrRim : ∀ m : Fin M_sub,
      (∃ s : Fin 4, (s.val : ℝ) / 4 ≤ tCut m.castSucc ∧ tCut m.succ ≤ ((s.val : ℝ) + 1) / 4) ∧
      (∃ r : Fin P_rim.length,
        (r.val : ℝ) / (P_rim.length : ℝ) ≤ θ (tCut m.castSucc) ∧
        θ (tCut m.succ) ≤ ((r.val : ℝ) + 1) / (P_rim.length : ℝ)) := by
    intro m
    obtain ⟨hQtr_m, _hSeg_m, ⟨r_c, hlo, hhi⟩⟩ := hSubProps m
    rw [hLen_cast] at hlo hhi
    exact ⟨hQtr_m, ⟨⟨r_c.val, Nat.lt_of_lt_of_eq r_c.isLt hLen.symm⟩, hlo, hhi⟩⟩
  obtain ⟨hZW_succ, hPoly2DSeg, hSqFan, hInter_sq, hNorm_sq,
    hDet_dom, hRim_dom, hUnion_dom, hInter_dom⟩ :=
    fc1ls_square_and_star_cut_fans p₀ P_rim (fc1cDualGauge p₀ Q) M_sub tCut θ
      hM3 hDet_rim (fun r => (hSecGauge_rim r).2) hInter_rim
      hMsub4 htCut0 htCutLast hStrictCut hθ0 hθ1 hStrictθ
      hQtrHits hRimHits_P hSubQtrRim
  let Z : Fin M_sub → ℝ × ℝ := fun m => sqPerimParam 1 (8 * tCut m.castSucc)
  let W : Fin M_sub → ℝ × ℝ := fun m => fc1cwPolyLoop2D P_rim (θ (tCut m.castSucc))
  let T_dom : Fin M_sub → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
    (p₀, W m, W ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)
  have hZ_nxt : ∀ m : Fin M_sub,
      Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ =
        sqPerimParam 1 (8 * tCut m.succ) := fun m => (hZW_succ m).1
  have hW_nxt : ∀ m : Fin M_sub,
      W ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ =
        fc1cwPolyLoop2D P_rim (θ (tCut m.succ)) := fun m => (hZW_succ m).2
  have hMsub3 : 3 ≤ M_sub := by omega
  have hSecGauge_dom : ∀ m : Fin M_sub,
      (∃ S ∈ fc1cDualSectors p₀ Q, triHull2D (T_dom m) ⊆ triHull2D S) ∧
      (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        fc1cDualGauge p₀ Q (α₀ • p₀ + α₁ • (T_dom m).2.1 + α₂ • (T_dom m).2.2) = α₁ + α₂) := by
    intro m
    obtain ⟨⟨r, hSub_r⟩, hGauge_m⟩ := hRim_dom m
    obtain ⟨S, hS_mem, hSub_S⟩ := (hSecGauge_rim r).1
    exact ⟨⟨S, hS_mem, Set.Subset.trans hSub_r hSub_S⟩, hGauge_m⟩
  have hSeg_sq : ∀ m : Fin M_sub, ∃ U ∈ sqTris,
      segment ℝ (Z m) (Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ⊆
        triHull2D U := by
    intro m
    obtain ⟨_hQtr_m, ⟨U, hU_mem, hSeg_U⟩, _hRim_m⟩ := hSubProps m
    refine ⟨U, hU_mem, ?_⟩
    rw [hZ_nxt m]
    exact hSeg_U
  obtain ⟨lidTris2D, Φ_star, hLidDet, hLidDisj, hLidCover, hLidTri,
    hContStar, hInjStar, hImgStar, hBdryStar, hChord⟩ :=
    fc1ls_sector_homeo_and_clipped_lid hRef2D N tris sqTris Φ p₀
      (fc1cDualSectors p₀ Q) (fc1cDualGauge p₀ Q) D_star M_sub W Z
      hSqTris hContΦ hInjΦ hImgΦ hTriΦ hBdryΦ hMsub3
      hSqFan hInter_sq hNorm_sq hDet_dom hSecGauge_dom
      (hUnion_rim.trans hUnion_dom) hInter_dom hSeg_sq
  refine ⟨lidTris2D, Φ_star, hLidDet, hLidDisj, hLidCover, hLidTri,
    hContStar, hInjStar, hImgStar, hBdryStar, ?_⟩
  intro r β hβ
  let r_c : Fin cyc.length := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLen⟩
  obtain ⟨m, hθ_lo_r, hθ_hi_r, hθ_lo_β, hθ_hi_β⟩ := hBetaLookup r_c β hβ
  have ht_lo_Icc : tCut m.castSucc ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [← htCut0]; exact hStrictCut.monotone (Fin.zero_le _)
    · rw [← htCutLast]; exact hStrictCut.monotone (Fin.le_last _)
  have ht_hi_Icc : tCut m.succ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [← htCut0]; exact hStrictCut.monotone (Fin.zero_le _)
    · rw [← htCutLast]; exact hStrictCut.monotone (Fin.le_last _)
  have ht_lt : tCut m.castSucc < tCut m.succ :=
    hStrictCut (show m.castSucc < m.succ from Nat.lt_succ_self m.val)
  have hθ_lt : θ (tCut m.castSucc) < θ (tCut m.succ) :=
    hStrictθ ht_lo_Icc ht_hi_Icc ht_lt
  have hM_pos : (0 : ℝ) < (P_rim.length : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt r.isLt)
  have hM_ne : (P_rim.length : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hu₀_Icc_c : θ (tCut m.castSucc) ∈
      Set.Icc ((r_c.val : ℝ) / (cyc.length : ℝ)) (((r_c.val : ℝ) + 1) / (cyc.length : ℝ)) :=
    ⟨hθ_lo_r, le_trans (le_of_lt hθ_lt) hθ_hi_r⟩
  have hu₁_Icc_c : θ (tCut m.succ) ∈
      Set.Icc ((r_c.val : ℝ) / (cyc.length : ℝ)) (((r_c.val : ℝ) + 1) / (cyc.length : ℝ)) :=
    ⟨le_trans hθ_lo_r (le_of_lt hθ_lt), hθ_hi_r⟩
  have hu₀_Icc_P : θ (tCut m.castSucc) ∈
      Set.Icc ((r.val : ℝ) / (P_rim.length : ℝ)) (((r.val : ℝ) + 1) / (P_rim.length : ℝ)) := by
    simpa only [r_c, hLen_cast] using hu₀_Icc_c
  have hu₁_Icc_P : θ (tCut m.succ) ∈
      Set.Icc ((r.val : ℝ) / (P_rim.length : ℝ)) (((r.val : ℝ) + 1) / (P_rim.length : ℝ)) := by
    simpa only [r_c, hLen_cast] using hu₁_Icc_c
  let γ₀ : ℝ := (P_rim.length : ℝ) * θ (tCut m.castSucc) - (r.val : ℝ)
  let γ₁ : ℝ := (P_rim.length : ℝ) * θ (tCut m.succ) - (r.val : ℝ)
  have hγ_diff_pos : 0 < γ₁ - γ₀ := by
    have heq : γ₁ - γ₀ = (P_rim.length : ℝ) * (θ (tCut m.succ) - θ (tCut m.castSucc)) := by
      dsimp only [γ₀, γ₁]; ring
    rw [heq]
    exact mul_pos hM_pos (sub_pos.mpr hθ_lt)
  have hγ_diff_ne : γ₁ - γ₀ ≠ 0 := ne_of_gt hγ_diff_pos
  have hβ_ge_γ₀ : γ₀ ≤ β := by
    have hmul := mul_le_mul_of_nonneg_left hθ_lo_β (le_of_lt hM_pos)
    have hrhs : (P_rim.length : ℝ) * (((r_c.val : ℝ) + β) / (cyc.length : ℝ)) =
        (r.val : ℝ) + β := by
      dsimp only [r_c]; rw [hLen_cast]; field_simp
    dsimp only [γ₀]
    linarith
  have hβ_le_γ₁ : β ≤ γ₁ := by
    have hmul := mul_le_mul_of_nonneg_left hθ_hi_β (le_of_lt hM_pos)
    have hlhs : (P_rim.length : ℝ) * (((r_c.val : ℝ) + β) / (cyc.length : ℝ)) =
        (r.val : ℝ) + β := by
      dsimp only [r_c]; rw [hLen_cast]; field_simp
    dsimp only [γ₁]
    linarith
  let δ : ℝ := (β - γ₀) / (γ₁ - γ₀)
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith) (le_of_lt hγ_diff_pos)
  have h1δ_eq : 1 - δ = (γ₁ - β) / (γ₁ - γ₀) := by
    dsimp only [δ]; field_simp; ring
  have hδ1 : δ ≤ 1 := by
    have h1δ_nonneg : 0 ≤ 1 - δ := by
      rw [h1δ_eq]; exact div_nonneg (by linarith) (le_of_lt hγ_diff_pos)
    linarith
  have hδ_Icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0, hδ1⟩
  have hw_coeff1 : (1 - δ) * (1 - γ₀) + δ * (1 - γ₁) = 1 - β := by
    dsimp only [δ]; field_simp; ring
  have hw_coeff2 : (1 - δ) * γ₀ + δ * γ₁ = β := by
    dsimp only [δ]; field_simp; ring
  let nxt : Fin M_sub := ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
  have hWm : W m =
      (1 - γ₀) • (P_rim[r.val]'r.isLt) +
      γ₀ • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) :=
    hPoly2DSeg r (θ (tCut m.castSucc)) hu₀_Icc_P
  have hWnxt : W nxt =
      (1 - γ₁) • (P_rim[r.val]'r.isLt) +
      γ₁ • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
    dsimp only [nxt]
    rw [hW_nxt m]
    exact hPoly2DSeg r (θ (tCut m.succ)) hu₁_Icc_P
  have hDomPt :
      (1 - β) • (P_rim[r.val]'r.isLt) +
      β • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) =
      (1 - δ) • W m + δ • W nxt := by
    rw [hWm, hWnxt]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination -hw_coeff1 * (P_rim[r.val]'r.isLt).1 -
        hw_coeff2 * (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))).1
    · linear_combination -hw_coeff1 * (P_rim[r.val]'r.isLt).2 -
        hw_coeff2 * (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))).2
  have hΦZm : Φ (Z m) =
      (1 - γ₀) • (Pi.single (cyc[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLen)) (1 : ℝ) : Fin N → ℝ) +
      γ₀ • (Pi.single (cyc[(r.val + 1) % cyc.length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLen)))) (1 : ℝ) : Fin N → ℝ) := by
    dsimp only [Z]
    rw [hPerimΦ (tCut m.castSucc) ht_lo_Icc]
    have hseg := hLoopSeg r_c (θ (tCut m.castSucc)) hu₀_Icc_c
    dsimp only [r_c] at hseg
    rw [hLen_cast] at hseg
    exact hseg
  have hΦZnxt : Φ (Z nxt) =
      (1 - γ₁) • (Pi.single (cyc[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLen)) (1 : ℝ) : Fin N → ℝ) +
      γ₁ • (Pi.single (cyc[(r.val + 1) % cyc.length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLen)))) (1 : ℝ) : Fin N → ℝ) := by
    dsimp only [nxt]
    rw [hZ_nxt m, hPerimΦ (tCut m.succ) ht_hi_Icc]
    have hseg := hLoopSeg r_c (θ (tCut m.succ)) hu₁_Icc_c
    dsimp only [r_c] at hseg
    rw [hLen_cast] at hseg
    exact hseg
  rw [hDomPt]
  dsimp only [nxt]
  rw [hChord m δ hδ_Icc]
  change (1 - δ) • Φ (Z m) + δ • Φ (Z nxt) = _
  rw [hΦZm, hΦZnxt]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    hw_coeff1 * (Pi.single (cyc[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLen)) (1 : ℝ) : Fin N → ℝ) j +
    hw_coeff2 * (Pi.single (cyc[(r.val + 1) % cyc.length]'
      (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLen)))) (1 : ℝ) : Fin N → ℝ) j


theorem fc1c_cup_cone_tets_and_wall_affinity {n N₂ : ℕ} (v_u : Fin n) (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin n)
    (us : List (Fin N₂)) (Q : List (ℝ × ℝ))
    (tChainOf : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainOf : Fin N₂ → List (Fin n))
    (hlen : Q.length = us.length)
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Ψ_lid : ℝ × ℝ → (Fin n → ℝ))
    (hus3 : 3 ≤ us.length)
    (hus_nd : us.Nodup)
    (hv_ne : ∀ v ∈ us, vMap v ≠ v_u)
    (hv_inj : Set.InjOn vMap {v | v ∈ us})
    (hChainLen : ∀ i : Fin us.length,
      1 ≤ (wChainOf (us[i.val]'i.isLt)).length ∧
      (wChainOf (us[i.val]'i.isLt)).length + 1 = (tChainOf (us[i.val]'i.isLt)).length)
    (hCornerTet : ∀ i : Fin us.length,
      ∀ hL : (tChainOf (us[i.val]'i.isLt)).length - 1 < (tChainOf (us[i.val]'i.isLt)).length,
      ∀ h0 : 0 < (tChainOf (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).length,
      zhTetFinset ((tChainOf (us[i.val]'i.isLt))[(tChainOf (us[i.val]'i.isLt)).length - 1]'hL) =
        zhTetFinset ((tChainOf (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))[0]'h0))
    (hSecDet : ∀ S ∈ fc1cDualSectors p₀ Q, 0 < det2D (S.2.1 - p₀) (S.2.2 - p₀))
    (hSecDisj : ∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
      Disjoint (interior (triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt)))
               (interior (triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt))))
    (hSecInter : ∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
      ∀ q ∈ triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt) ∩
            triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt),
        q = p₀ ∨
        ((a.val + 1) % (fc1cDualSectors p₀ Q).length = b.val ∧
          q ∈ segment ℝ p₀ ((fc1cDualSectors p₀ Q)[a.val]'a.isLt).2.2) ∨
        ((b.val + 1) % (fc1cDualSectors p₀ Q).length = a.val ∧
          q ∈ segment ℝ p₀ ((fc1cDualSectors p₀ Q)[b.val]'b.isLt).2.2))
    (hGauge : ∀ S ∈ fc1cDualSectors p₀ Q, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      fc1cDualGauge p₀ Q (α₀ • p₀ + α₁ • S.2.1 + α₂ • S.2.2) = α₁ + α₂)
    (hCoreDom : ∀ i : Fin us.length, ∀ hiQ : i.val < Q.length,
      ∀ hjQ : (i.val + 1) % us.length < Q.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      α₀ • p₀ + α₁ • (Q[i.val]'hiQ) + α₂ • (Q[(i.val + 1) % us.length]'hjQ) ∈
        fc1cDualStarSet p₀ Q →
      α₁ ≤ α₀ ∧ α₂ ≤ α₀)
    (hLidProps : ∀ d ∈ lidTris2D,
      0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) ∧
      (∃ S ∈ fc1cDualSectors p₀ Q, triHull2D d ⊆ triHull2D S) ∧
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn Ψ_lid A (triHull2D d)) ∧
      (∀ q ∈ interior (triHull2D d), fc1cDualGauge p₀ Q q < 1))
    (hLidDisj : ∀ i j : Fin lidTris2D.length, i ≠ j →
      Disjoint (interior (triHull2D (lidTris2D[i.val]'i.isLt)))
               (interior (triHull2D (lidTris2D[j.val]'j.isLt))))
    (hLidCover : fc1cDualStarSet p₀ Q = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d})
    (hLidRimSegs : ∀ i : Fin us.length,
      let prev := (i.val + us.length - 1) % us.length
      let next := (i.val + 1) % us.length
      let v := us[i.val]'i.isLt
      let A := Q[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let fullRim := fc1cEdgeRimSimps v_u (vMap v) (tChainOf v) (wChainOf v)
      let m := (wChainOf v).length
      ∀ (r' : Fin m) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (hr0 : r'.val < fullRim.length) (hr1 : r'.val + 1 < fullRim.length)
          (hm0 : m + r'.val < fullRim.length) (hm1 : m + r'.val + 1 < fullRim.length),
          let α₀ : ℝ := (r'.val : ℝ) / (m : ℝ)
          let α₁ : ℝ := ((r'.val + 1 : ℕ) : ℝ) / (m : ℝ)
          Ψ_lid ((1 - β) • ((1 - α₀) • c_R + α₀ • m_B) + β • ((1 - α₁) • c_R + α₁ • m_B)) =
            (1 - β) • simpBarycenter n (fullRim[r'.val]'hr0) +
            β • simpBarycenter n (fullRim[r'.val + 1]'hr1) ∧
          Ψ_lid ((1 - β) • ((1 - α₀) • m_B + α₀ • c_L) + β • ((1 - α₁) • m_B + α₁ • c_L)) =
            (1 - β) • simpBarycenter n (fullRim[m + r'.val]'hm0) +
            β • simpBarycenter n (fullRim[m + r'.val + 1]'hm1)) :
    let mOf : Fin Q.length → ℕ := fun i =>
      (wChainOf (us[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen))).length
    let Ψ_cup := fc1cwCupMap v_u p₀ vMap us Q tChainOf wChainOf Ψ_lid
    let cupTets := fc1cwCupTets p₀ Q mOf lidTris2D
    let Cyl_u : Set R3 := {x : R3 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 1, x 2) ∈ fc1cDualStarSet p₀ Q}
    (∀ T ∈ cupTets, 0 < tetDet T) ∧
    (∀ i j : Fin cupTets.length, i ≠ j →
      Disjoint (interior (polyCellSet (tetCell (cupTets[i.val]'i.isLt))))
               (interior (polyCellSet (tetCell (cupTets[j.val]'j.isLt))))) ∧
    Cyl_u = {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)} ∧
    ContinuousOn Ψ_cup Cyl_u ∧
    (∀ T ∈ cupTets,
      (∃ A : R3 →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn Ψ_cup A (polyCellSet (tetCell T))) ∧
      (∀ x ∈ polyCellSet (tetCell T),
        Ψ_cup x = tetBary0 T x • Ψ_cup T.1 + tetBary1 T x • Ψ_cup T.2.1 +
                  tetBary2 T x • Ψ_cup T.2.2.1 + tetBary3 T x • Ψ_cup T.2.2.2)) ∧
    (∀ i : Fin us.length, ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % us.length < Q.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        let q := α₀ • p₀ + α₁ • (Q[i.val]'hiQ) + α₂ • (Q[(i.val + 1) % us.length]'hjQ)
        q ∈ fc1cDualStarSet p₀ Q →
        Ψ_cup (fc1cMkSlabPt 0 q) =
          α₀ • simpBarycenter n {v_u} +
          α₁ • simpBarycenter n {vMap (us[i.val]'i.isLt)} +
          α₂ • simpBarycenter n
            {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) ∧
    (∀ i : Fin us.length,
      let prev := (i.val + us.length - 1) % us.length
      let next := (i.val + 1) % us.length
      let v := us[i.val]'i.isLt
      let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let A := Q[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let fullRim := fc1cEdgeRimSimps v_u (vMap v) (tChainOf v) (wChainOf v)
      let m_cnt := (wChainOf v).length
      let rim_R := (fullRim.take (m_cnt + 1)).reverse
      let rim_L := fullRim.drop m_cnt
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_R)) =
          fc1cEvalWallHalf {v_u, vMap v} {v_u, vMap v, vMap y_R} rim_R τ s ∧
        Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_L)) =
          fc1cEvalWallHalf {v_u, vMap v} {v_u, vMap v, vMap y_L} rim_L τ s) :=
by
  intro mOf Ψ_cup cupTets Cyl_u

  
  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]

  have hCrossInner : ∀ a b c : R3, inner ℝ (crossR3 a b) c = det3Vec c a b := by
    intro a b c
    rw [hInnerR3]
    dsimp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hDet3Alt12 : ∀ a b : R3, det3Vec a a b = 0 := by intro a b; dsimp [det3Vec]; ring
  have hDet3Alt13 : ∀ a b : R3, det3Vec a b a = 0 := by intro a b; dsimp [det3Vec]; ring
  have hDet3Cyc1 : ∀ a b c : R3, det3Vec b c a = det3Vec a b c := by
    intro a b c; dsimp [det3Vec]; ring
  have hDet3Cyc2 : ∀ a b c : R3, det3Vec c a b = det3Vec a b c := by
    intro a b c; dsimp [det3Vec]; ring

  have hTetCramer : ∀ (T : Tet3), tetDet T ≠ 0 → ∀ x : R3,
      x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
    intro T hD x
    let D := tetDet T
    have hD' : D ≠ 0 := hD
    have h1 := hCrossInner (T.2.2.1 - T.1) (T.2.2.2 - T.1) (x - T.1)
    have h2 := hCrossInner (T.2.2.2 - T.1) (T.2.1 - T.1) (x - T.1)
    have h3 := hCrossInner (T.2.1 - T.1) (T.2.2.1 - T.1) (x - T.1)
    have hc : ∀ u v w a b c d : ℝ,
        ((1 - u / D - v / D - w / D) * a + u / D * b + v / D * c + w / D * d) * D =
          (D - u - v - w) * a + u * b + v * c + w * d := by
      intro u v w a b c d; field_simp [hD']
    ext idx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change x idx =
      (1 - inner ℝ (crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)) (x - T.1) / D -
           inner ℝ (crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)) (x - T.1) / D -
           inner ℝ (crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)) (x - T.1) / D) * T.1 idx +
      (inner ℝ (crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)) (x - T.1) / D) * T.2.1 idx +
      (inner ℝ (crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)) (x - T.1) / D) * T.2.2.1 idx +
      (inner ℝ (crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)) (x - T.1) / D) * T.2.2.2 idx
    rw [h1, h2, h3]
    refine mul_right_cancel₀ hD' ?_
    rw [hc]
    dsimp [D, tetDet, det3Vec]
    fin_cases idx <;> simp <;> ring

  have hTetBaryUniq : ∀ (T : Tet3), tetDet T ≠ 0 → ∀ (c₀ c₁ c₂ c₃ : ℝ),
      c₀ + c₁ + c₂ + c₃ = 1 →
      let x := c₀ • T.1 + c₁ • T.2.1 + c₂ • T.2.2.1 + c₃ • T.2.2.2
      tetBary0 T x = c₀ ∧ tetBary1 T x = c₁ ∧ tetBary2 T x = c₂ ∧ tetBary3 T x = c₃ := by
    intro T hD c₀ c₁ c₂ c₃ hsum x
    have hdiff : x - T.1 = c₁ • (T.2.1 - T.1) + c₂ • (T.2.2.1 - T.1) + c₃ • (T.2.2.2 - T.1) := by
      dsimp [x]
      have hc₀ : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
      rw [hc₀]
      ext idx; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hb1 : tetBary1 T x = c₁ := by
      dsimp [tetBary1, tetNormal1]
      rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hCrossInner, hCrossInner, hCrossInner, hDet3Alt12, hDet3Alt13]
      change (c₁ * tetDet T + c₂ * 0 + c₃ * 0) / tetDet T = c₁
      field_simp [hD]; ring
    have hb2 : tetBary2 T x = c₂ := by
      dsimp [tetBary2, tetNormal2]
      rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hCrossInner, hCrossInner, hCrossInner, hDet3Alt13, hDet3Alt12, hDet3Cyc1]
      change (c₁ * 0 + c₂ * tetDet T + c₃ * 0) / tetDet T = c₂
      field_simp [hD]; ring
    have hb3 : tetBary3 T x = c₃ := by
      dsimp [tetBary3, tetNormal3]
      rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hCrossInner, hCrossInner, hCrossInner, hDet3Alt12, hDet3Alt13, hDet3Cyc2]
      change (c₁ * 0 + c₂ * 0 + c₃ * tetDet T) / tetDet T = c₃
      field_simp [hD]; ring
    refine ⟨?_, hb1, hb2, hb3⟩
    dsimp [tetBary0]; rw [hb1, hb2, hb3]; linarith

  have hTetCellIff : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x := by
    intro T hD x
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    simp only [inner_neg_left]
    have hSub : ∀ nv : R3, inner ℝ nv (x - T.1) = inner ℝ nv x - inner ℝ nv T.1 :=
      fun nv => inner_sub_right nv x T.1
    have h0_sum : inner ℝ (tetNormal0 T) (x - T.1) =
        inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1) +
        inner ℝ (tetNormal3 T) (x - T.1) := by
      dsimp [tetNormal0]; rw [inner_add_left, inner_add_left]
    constructor
    · rintro ⟨h1, h2, h3, h0⟩
      have hi1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by rw [hSub]; linarith
      have hi2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by rw [hSub]; linarith
      have hi3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by rw [hSub]; linarith
      have hi0 : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by rw [hSub]; linarith
      rw [h0_sum] at hi0
      refine ⟨?_, div_nonneg hi1 hD.le, div_nonneg hi2 hD.le, div_nonneg hi3 hD.le⟩
      dsimp [tetBary0, tetBary1, tetBary2, tetBary3]
      have hdiv : (inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1) +
          inner ℝ (tetNormal3 T) (x - T.1)) / tetDet T ≤ 1 := (div_le_one hD).mpr hi0
      linarith [add_div (inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1))
        (inner ℝ (tetNormal3 T) (x - T.1)) (tetDet T),
        add_div (inner ℝ (tetNormal1 T) (x - T.1)) (inner ℝ (tetNormal2 T) (x - T.1)) (tetDet T)]
    · rintro ⟨hb0, hb1, hb2, hb3⟩
      have hi1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by
        have := mul_nonneg hb1 hD.le; dsimp [tetBary1] at this; rwa [div_mul_cancel₀ _ hD_ne] at this
      have hi2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by
        have := mul_nonneg hb2 hD.le; dsimp [tetBary2] at this; rwa [div_mul_cancel₀ _ hD_ne] at this
      have hi3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by
        have := mul_nonneg hb3 hD.le; dsimp [tetBary3] at this; rwa [div_mul_cancel₀ _ hD_ne] at this
      have hsum_le : tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
        dsimp [tetBary0] at hb0; linarith
      have hi0 : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
        rw [h0_sum]
        have hm := mul_le_mul_of_nonneg_right hsum_le hD.le
        dsimp [tetBary1, tetBary2, tetBary3] at hm
        rw [add_mul, add_mul, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne,
          div_mul_cancel₀ _ hD_ne, one_mul] at hm
        exact hm
      exact ⟨by linarith [hSub (tetNormal1 T)], by linarith [hSub (tetNormal2 T)],
        by linarith [hSub (tetNormal3 T)], by linarith [hSub (tetNormal0 T)]⟩

  have hTetCombMem : ∀ (T : Tet3), 0 < tetDet T → ∀ (c₀ c₁ c₂ c₃ : ℝ),
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
      c₀ • T.1 + c₁ • T.2.1 + c₂ • T.2.2.1 + c₃ • T.2.2.2 ∈ polyCellSet (tetCell T) := by
    intro T hD c₀ c₁ c₂ c₃ h0 h1 h2 h3 hs
    obtain ⟨e0, e1, e2, e3⟩ := hTetBaryUniq T (ne_of_gt hD) c₀ c₁ c₂ c₃ hs
    rw [hTetCellIff T hD, e0, e1, e2, e3]
    exact ⟨h0, h1, h2, h3⟩

  have hTriHullBary : ∀ (P₀ P₁ P₂ q : ℝ × ℝ),
      q ∈ triHull2D (P₀, P₁, P₂) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • P₀ + α₁ • P₁ + α₂ • P₂ := by
    intro P₀ P₁ P₂ q
    let S_b : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ p = α₀ • P₀ + α₁ • P₁ + α₂ • P₂}
    have hConvSb : Convex ℝ S_b := by
      rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩ y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbs, rfl⟩ u v hu hv huv
      refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      ext <;> simp <;> ring
    have hSub1 : triHull2D (P₀, P₁, P₂) ⊆ S_b := by
      refine convexHull_min ?_ hConvSb
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hSub2 : S_b ⊆ triHull2D (P₀, P₁, P₂) := by
      rintro p ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
      have hH : Convex ℝ (triHull2D (P₀, P₁, P₂)) := convex_convexHull ℝ _
      have h0 : P₀ ∈ triHull2D (P₀, P₁, P₂) := subset_convexHull ℝ _ (by simp)
      have h1 : P₁ ∈ triHull2D (P₀, P₁, P₂) := subset_convexHull ℝ _ (by simp)
      have h2 : P₂ ∈ triHull2D (P₀, P₁, P₂) := subset_convexHull ℝ _ (by simp)
      by_cases h12 : α₁ + α₂ = 0
      · have hα₁0 : α₁ = 0 := by linarith
        have hα₂0 : α₂ = 0 := by linarith
        have hα₀1 : α₀ = 1 := by linarith
        rw [hα₀1, hα₁0, hα₂0]; simpa using h0
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hmid : (α₁ / (α₁ + α₂)) • P₁ + (α₂ / (α₁ + α₂)) • P₂ ∈ triHull2D (P₀, P₁, P₂) :=
          hH h1 h2 (div_nonneg hα₁ h12_pos.le) (div_nonneg hα₂ h12_pos.le) (by field_simp)
        have hcomb := hH h0 hmid hα₀ h12_pos.le (by linarith)
        have heq : α₀ • P₀ + (α₁ + α₂) • ((α₁ / (α₁ + α₂)) • P₁ + (α₂ / (α₁ + α₂)) • P₂) =
            α₀ • P₀ + α₁ • P₁ + α₂ • P₂ := by
          ext <;> simp <;> field_simp [ne_of_gt h12_pos] <;> ring
        rwa [heq] at hcomb
    exact ⟨fun h => hSub1 h, fun h => hSub2 h⟩

  have hFlat2Len : ∀ {α β : Type} (L : List α) (g : α → List β),
      (∀ a, (g a).length = 2) → (L.flatMap g).length = 2 * L.length := by
    intro α β L g hg
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, hg a, ih, List.length_cons]
      omega

  have hFlat2Get? : ∀ {α β : Type} (L : List α) (g : α → List β)
      (hg : ∀ a, (g a).length = 2) (i : ℕ) (hi : i < L.length),
      (L.flatMap g)[2 * i]? = (g (L[i]'hi))[0]? ∧
      (L.flatMap g)[2 * i + 1]? = (g (L[i]'hi))[1]? := by
    intro α β L g hg
    induction L with
    | nil => intro i hi; simp at hi
    | cons a tl ih =>
      intro i hi
      cases i with
      | zero =>
        simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
        have hlen_a : (g a).length = 2 := hg a
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        exact ⟨rfl, rfl⟩
      | succ i' =>
        have hi' : i' < tl.length := by simp at hi; omega
        obtain ⟨ih0, ih1⟩ := ih i' hi'
        have hlen_a : (g a).length = 2 := hg a
        show (g a ++ tl.flatMap g)[2 * (i' + 1)]? = (g (tl[i']'hi'))[0]? ∧
             (g a ++ tl.flatMap g)[2 * (i' + 1) + 1]? = (g (tl[i']'hi'))[1]?
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have hs0 : 2 * (i' + 1) - (g a).length = 2 * i' := by omega
        have hs1 : 2 * (i' + 1) + 1 - (g a).length = 2 * i' + 1 := by omega
        rw [hs0, hs1]
        exact ⟨ih0, ih1⟩

  have hLastD : ∀ {α : Type} (L : List α) (d : α) (h : 0 < L.length),
      L.getLastD d = L[L.length - 1]'(by omega) := by
    intro α L d h
    have hne : L ≠ [] := List.ne_nil_of_length_pos h
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
      List.getLast_eq_getElem hne]

  
  
  
  obtain ⟨hCupDet, hCupDisj, hCupCover⟩ :
      (∀ T ∈ cupTets, 0 < tetDet T) ∧
      (∀ i j : Fin cupTets.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (cupTets[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell (cupTets[j.val]'j.isLt))))) ∧
      Cyl_u = {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)} := by
    have hQ3 : 3 ≤ Q.length := by omega
    have hmPos : ∀ i : Fin Q.length, 1 ≤ mOf i :=
      fun i => (hChainLen ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩).1
    have hLidProps_s1 : ∀ d ∈ lidTris2D,
        0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) ∧
        (∃ S ∈ fc1cDualSectors p₀ Q, triHull2D d ⊆ triHull2D S) ∧
        (∀ q ∈ interior (triHull2D d), fc1cDualGauge p₀ Q q < 1) :=
      fun d hd => ⟨(hLidProps d hd).1, (hLidProps d hd).2.1, (hLidProps d hd).2.2.2⟩
    clear hus_nd hv_ne hv_inj hChainLen hCornerTet hSecInter hCoreDom hLidProps hLidRimSegs hus3
    have hQ_pos : 0 < Q.length := by omega
    let O_u : R3 := fc1cMkSlabPt 0 p₀

    let tetsROf : Fin Q.length → List Tet3 := fun i =>
      let prev := (i.val + Q.length - 1) % Q.length
      let A := Q[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let B := Q[i.val]'i.isLt
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let M₀ := fc1cMkSlabPt 0 m_B
      let m := mOf i
      (O_u, M₀, fc1cMkSlabPt 1 c_R, fc1cMkSlabPt 0 c_R) ::
      (List.finRange m).map (fun k =>
        let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
        (O_u, M₀, fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_R),
                  fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_R)))

    let tetsLOf : Fin Q.length → List Tet3 := fun i =>
      let next := (i.val + 1) % Q.length
      let B := Q[i.val]'i.isLt
      let C := Q[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let M₀ := fc1cMkSlabPt 0 m_B
      let m := mOf i
      (O_u, M₀, fc1cMkSlabPt 0 c_L, fc1cMkSlabPt 1 c_L) ::
      (List.finRange m).map (fun k =>
        let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
        (O_u, M₀, fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_L),
                  fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_L)))

    have hCupTets_eq : cupTets =
        lidTris2D.map (fun d => (O_u, fc1cMkSlabPt 1 d.1, fc1cMkSlabPt 1 d.2.1, fc1cMkSlabPt 1 d.2.2)) ++
        (List.finRange Q.length).flatMap (fun i => tetsROf i ++ tetsLOf i) := rfl

    have hTetIntPos : ∀ (T : Tet3), 0 < tetDet T → ∀ x ∈ interior (polyCellSet (tetCell T)),
        0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x := by
      intro T hD x hx
      have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hPert : ∀ v : R3, ∃ δ : ℝ, 0 < δ ∧ x + δ • v ∈ polyCellSet (tetCell T) := by
        intro v
        let δ := ε / (2 * (‖v‖ + 1))
        have hdenom : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
        have hδ : 0 < δ := div_pos hε hdenom
        refine ⟨δ, hδ, interior_subset (hball ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
        have hmul : δ * ‖v‖ < δ * (2 * (‖v‖ + 1)) := by nlinarith [norm_nonneg v]
        have heq : δ * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε (ne_of_gt hdenom)
        linarith
      have hx_eq := hTetCramer T hD_ne x
      have hsum : tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
        dsimp [tetBary0]; ring
      obtain ⟨δ₀, hδ₀, hm0⟩ := hPert (T.2.1 - T.1)
      have hx0_eq : x + δ₀ • (T.2.1 - T.1) =
          (tetBary0 T x - δ₀) • T.1 + (tetBary1 T x + δ₀) • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
        conv_lhs => rw [hx_eq]
        ext idx; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hb0_p := (hTetBaryUniq T hD_ne (tetBary0 T x - δ₀) (tetBary1 T x + δ₀)
        (tetBary2 T x) (tetBary3 T x) (by linarith)).1
      rw [← hx0_eq] at hb0_p
      have hb0_pos : 0 < tetBary0 T x := by
        have := ((hTetCellIff T hD _).mp hm0).1; linarith
      obtain ⟨δ₁, hδ₁, hm1⟩ := hPert (-(T.2.1 - T.1))
      have hx1_eq : x + δ₁ • (-(T.2.1 - T.1)) =
          (tetBary0 T x + δ₁) • T.1 + (tetBary1 T x - δ₁) • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
        conv_lhs => rw [hx_eq]
        ext idx; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hb1_p := (hTetBaryUniq T hD_ne (tetBary0 T x + δ₁) (tetBary1 T x - δ₁)
        (tetBary2 T x) (tetBary3 T x) (by linarith)).2.1
      rw [← hx1_eq] at hb1_p
      have hb1_pos : 0 < tetBary1 T x := by
        have := ((hTetCellIff T hD _).mp hm1).2.1; linarith
      obtain ⟨δ₂, hδ₂, hm2⟩ := hPert (-(T.2.2.1 - T.1))
      have hx2_eq : x + δ₂ • (-(T.2.2.1 - T.1)) =
          (tetBary0 T x + δ₂) • T.1 + tetBary1 T x • T.2.1 +
          (tetBary2 T x - δ₂) • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
        conv_lhs => rw [hx_eq]
        ext idx; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hb2_p := (hTetBaryUniq T hD_ne (tetBary0 T x + δ₂) (tetBary1 T x)
        (tetBary2 T x - δ₂) (tetBary3 T x) (by linarith)).2.2.1
      rw [← hx2_eq] at hb2_p
      have hb2_pos : 0 < tetBary2 T x := by
        have := ((hTetCellIff T hD _).mp hm2).2.2.1; linarith
      obtain ⟨δ₃, hδ₃, hm3⟩ := hPert (-(T.2.2.2 - T.1))
      have hx3_eq : x + δ₃ • (-(T.2.2.2 - T.1)) =
          (tetBary0 T x + δ₃) • T.1 + tetBary1 T x • T.2.1 +
          tetBary2 T x • T.2.2.1 + (tetBary3 T x - δ₃) • T.2.2.2 := by
        conv_lhs => rw [hx_eq]
        ext idx; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hb3_p := (hTetBaryUniq T hD_ne (tetBary0 T x + δ₃) (tetBary1 T x)
        (tetBary2 T x) (tetBary3 T x - δ₃) (by linarith)).2.2.2
      rw [← hx3_eq] at hb3_p
      have hb3_pos : 0 < tetBary3 T x := by
        have := ((hTetCellIff T hD _).mp hm3).2.2.2; linarith
      exact ⟨hb0_pos, hb1_pos, hb2_pos, hb3_pos⟩

    have hBary2D : ∀ (P₀ P₁ P₂ : ℝ × ℝ), det2D (P₁ - P₀) (P₂ - P₀) ≠ 0 →
        ∀ (α₀ α₁ α₂ : ℝ), α₀ + α₁ + α₂ = 1 →
        let q := α₀ • P₀ + α₁ • P₁ + α₂ • P₂
        let D := det2D (P₁ - P₀) (P₂ - P₀)
        det2D (q - P₀) (P₂ - P₀) / D = α₁ ∧ det2D (P₁ - P₀) (q - P₀) / D = α₂ := by
      intro P₀ P₁ P₂ hD α₀ α₁ α₂ hsum q D
      have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
      exact ⟨(div_eq_iff hD).mpr (by dsimp [q, D, det2D]; rw [hα₀]; ring),
             (div_eq_iff hD).mpr (by dsimp [q, D, det2D]; rw [hα₀]; ring)⟩

    have hTriInt2D : ∀ (P₀ P₁ P₂ : ℝ × ℝ), 0 < det2D (P₁ - P₀) (P₂ - P₀) →
        ∀ (α₀ α₁ α₂ : ℝ), 0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
          α₀ • P₀ + α₁ • P₁ + α₂ • P₂ ∈ interior (triHull2D (P₀, P₁, P₂)) := by
      intro P₀ P₁ P₂ hD α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
      have hD_ne : det2D (P₁ - P₀) (P₂ - P₀) ≠ 0 := ne_of_gt hD
      let D := det2D (P₁ - P₀) (P₂ - P₀)
      let w₁ : ℝ × ℝ → ℝ := fun p => det2D (p - P₀) (P₂ - P₀) / D
      let w₂ : ℝ × ℝ → ℝ := fun p => det2D (P₁ - P₀) (p - P₀) / D
      let w₀ : ℝ × ℝ → ℝ := fun p => 1 - w₁ p - w₂ p
      have hw₁_cont : Continuous w₁ := by dsimp [w₁, det2D]; fun_prop
      have hw₂_cont : Continuous w₂ := by dsimp [w₂, det2D]; fun_prop
      have hw₀_cont : Continuous w₀ := (continuous_const.sub hw₁_cont).sub hw₂_cont
      let U : Set (ℝ × ℝ) := {p | 0 < w₀ p ∧ 0 < w₁ p ∧ 0 < w₂ p}
      have hOpenU : IsOpen U :=
        (isOpen_lt continuous_const hw₀_cont).inter
          ((isOpen_lt continuous_const hw₁_cont).inter (isOpen_lt continuous_const hw₂_cont))
      have hSubU : U ⊆ triHull2D (P₀, P₁, P₂) := by
        rintro p ⟨h0, h1, h2⟩
        rw [hTriHullBary]
        refine ⟨w₀ p, w₁ p, w₂ p, h0.le, h1.le, h2.le, by dsimp [w₀]; ring, ?_⟩
        have hD' : D ≠ 0 := hD_ne
        have hc2 : ∀ u v a b c : ℝ,
            ((1 - u / D - v / D) * a + u / D * b + v / D * c) * D =
              (D - u - v) * a + u * b + v * c := by
          intro u v a b c; field_simp [hD']
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          dsimp only [w₀, w₁, w₂]
          refine mul_right_cancel₀ hD' ?_
          rw [hc2]; dsimp [D, det2D]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          dsimp only [w₀, w₁, w₂]
          refine mul_right_cancel₀ hD' ?_
          rw [hc2]; dsimp [D, det2D]; ring
      refine interior_maximal hSubU hOpenU ?_
      obtain ⟨hw1_eq, hw2_eq⟩ := hBary2D P₀ P₁ P₂ hD_ne α₀ α₁ α₂ hsum
      change 0 < w₀ _ ∧ 0 < w₁ _ ∧ 0 < w₂ _
      have hw1' : w₁ (α₀ • P₀ + α₁ • P₁ + α₂ • P₂) = α₁ := hw1_eq
      have hw2' : w₂ (α₀ • P₀ + α₁ • P₁ + α₂ • P₂) = α₂ := hw2_eq
      have hw0' : w₀ (α₀ • P₀ + α₁ • P₁ + α₂ • P₂) = α₀ := by
        dsimp [w₀]; rw [hw1', hw2']; linarith
      exact ⟨by rwa [hw0'], by rwa [hw1'], by rwa [hw2']⟩

    have hS_len : (fc1cDualSectors p₀ Q).length = 2 * Q.length := by
      dsimp [fc1cDualSectors]
      rw [hFlat2Len _ _ (fun _ => by simp), List.length_finRange]

    have hS_get : ∀ (i : ℕ) (hi : i < Q.length),
        let B := Q[i]'hi
        let C := Q[(i + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)
        let m₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c  := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m₂ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
        (fc1cDualSectors p₀ Q)[2 * i]'(by omega) = (p₀, m₁, c) ∧
        (fc1cDualSectors p₀ Q)[2 * i + 1]'(by omega) = (p₀, c, m₂) := by
      intro i hi B C m₁ c m₂
      let g_sec : Fin Q.length → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun idx =>
        let B' := Q[idx.val]'idx.isLt
        let C' := Q[(idx.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        [(p₀, (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B',
              (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B' + (1 / 3 : ℝ) • C'),
         (p₀, (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B' + (1 / 3 : ℝ) • C',
              (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C')]
      obtain ⟨h0, h1⟩ := hFlat2Get? (List.finRange Q.length) g_sec (fun _ => rfl) i (by simp [hi])
      change (fc1cDualSectors p₀ Q)[2 * i]? = _ at h0
      change (fc1cDualSectors p₀ Q)[2 * i + 1]? = _ at h1
      rw [List.getElem?_eq_getElem (by omega)] at h0 h1
      simp only [List.getElem_finRange, g_sec] at h0 h1
      exact ⟨Option.some.inj h0, Option.some.inj h1⟩

    have hNextOfPrev : ∀ i < Q.length, ((i + Q.length - 1) % Q.length + 1) % Q.length = i := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        have hsub : (0 + Q.length - 1) % Q.length = Q.length - 1 := by
          have h1 : 0 + Q.length - 1 = Q.length - 1 := by omega
          rw [h1]; exact Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        have hadd : Q.length - 1 + 1 = Q.length := by omega
        rw [hadd, Nat.mod_self]
      · have hsub : (i + Q.length - 1) % Q.length = i - 1 := by
          have h1 : i + Q.length - 1 = (i - 1) + Q.length := by omega
          rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        have h2 : i - 1 + 1 = i := by omega
        rw [h2, Nat.mod_eq_of_lt hi]

    have hS_getR : ∀ (i : Fin Q.length),
        let prev := (i.val + Q.length - 1) % Q.length
        let A := Q[prev]'(Nat.mod_lt _ hQ_pos)
        let B := Q[i.val]'i.isLt
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        (fc1cDualSectors p₀ Q)[2 * prev + 1]'(by have := Nat.mod_lt (i.val + Q.length - 1) hQ_pos; omega) =
          (p₀, c_R, m_B) := by
      intro i prev A B c_R m_B
      have hprev_lt : prev < Q.length := Nat.mod_lt _ hQ_pos
      have h1 := (hS_get prev hprev_lt).2
      have hBeq : Q[(prev + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) = B := by
        dsimp [B, prev]; congr 1; exact hNextOfPrev i.val i.isLt
      rw [hBeq] at h1
      exact h1

    have hS_p0_of_mem : ∀ S ∈ fc1cDualSectors p₀ Q, S.1 = p₀ := by
      intro S hS
      obtain ⟨a, ha_lt, rfl⟩ := List.mem_iff_getElem.mp hS
      by_cases hpar : a % 2 = 0
      · have htmp : (fc1cDualSectors p₀ Q)[a]'ha_lt =
            (fc1cDualSectors p₀ Q)[2 * (a / 2)]'(by omega) := by congr 1; omega
        rw [htmp, (hS_get (a / 2) (by omega)).1]
      · have htmp : (fc1cDualSectors p₀ Q)[a]'ha_lt =
            (fc1cDualSectors p₀ Q)[2 * (a / 2) + 1]'(by omega) := by congr 1; omega
        rw [htmp, (hS_get (a / 2) (by omega)).2]

    have hDetLid : ∀ d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        tetDet (O_u, fc1cMkSlabPt 1 d.1, fc1cMkSlabPt 1 d.2.1, fc1cMkSlabPt 1 d.2.2) =
          det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
      intro d; dsimp [O_u, tetDet, det3Vec, fc1cMkSlabPt, BraidClosure.mkR3, det2D]; ring

    have hDetRTri : ∀ m_B c_R : ℝ × ℝ,
        tetDet (O_u, fc1cMkSlabPt 0 m_B, fc1cMkSlabPt 1 c_R, fc1cMkSlabPt 0 c_R) =
          det2D (c_R - p₀) (m_B - p₀) := by
      intro m_B c_R; dsimp [O_u, tetDet, det3Vec, fc1cMkSlabPt, BraidClosure.mkR3, det2D]; ring

    have hDetRSeg : ∀ (m_B c_R : ℝ × ℝ) (s₀ s₁ : ℝ),
        tetDet (O_u, fc1cMkSlabPt 0 m_B,
          fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_R),
          fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_R)) =
          (s₁ - s₀) * det2D (c_R - p₀) (m_B - p₀) := by
      intro m_B c_R s₀ s₁; dsimp [O_u, tetDet, det3Vec, fc1cMkSlabPt, BraidClosure.mkR3, det2D]; ring

    have hDetLTri : ∀ m_B c_L : ℝ × ℝ,
        tetDet (O_u, fc1cMkSlabPt 0 m_B, fc1cMkSlabPt 0 c_L, fc1cMkSlabPt 1 c_L) =
          det2D (m_B - p₀) (c_L - p₀) := by
      intro m_B c_L; dsimp [O_u, tetDet, det3Vec, fc1cMkSlabPt, BraidClosure.mkR3, det2D]; ring

    have hDetLSeg : ∀ (m_B c_L : ℝ × ℝ) (s₀ s₁ : ℝ),
        tetDet (O_u, fc1cMkSlabPt 0 m_B,
          fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_L),
          fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_L)) =
          (s₁ - s₀) * det2D (m_B - p₀) (c_L - p₀) := by
      intro m_B c_L s₀ s₁; dsimp [O_u, tetDet, det3Vec, fc1cMkSlabPt, BraidClosure.mkR3, det2D]; ring

    have hCupDet : ∀ T ∈ cupTets, 0 < tetDet T := by
      intro T hT
      rw [hCupTets_eq] at hT
      rcases List.mem_append.mp hT with hLid | hWall
      · rcases List.mem_map.mp hLid with ⟨d, hd, rfl⟩
        rw [hDetLid]
        exact (hLidProps_s1 d hd).1
      · rcases List.mem_flatMap.mp hWall with ⟨i, _, hiT⟩
        let prev := (i.val + Q.length - 1) % Q.length
        have hprev_lt : prev < Q.length := Nat.mod_lt _ hQ_pos
        have hSR_mem : (p₀,
            (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[prev]'hprev_lt) + (1 / 3 : ℝ) • (Q[i.val]'i.isLt),
            (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i.val]'i.isLt)) ∈ fc1cDualSectors p₀ Q := by
          rw [← hS_getR i]; exact List.getElem_mem _
        have hDR := hSecDet _ hSR_mem
        have hSL_mem : (p₀,
            (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i.val]'i.isLt),
            (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[i.val]'i.isLt) +
              (1 / 3 : ℝ) • (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos))) ∈ fc1cDualSectors p₀ Q := by
          rw [← (hS_get i.val i.isLt).1]; exact List.getElem_mem _
        have hDL := hSecDet _ hSL_mem
        have hm_pos : (0 : ℝ) < (mOf i : ℝ) := Nat.cast_pos.mpr (by have := hmPos i; omega)
        rcases List.mem_append.mp hiT with hR | hL
        · dsimp only [tetsROf] at hR
          rcases List.mem_cons.mp hR with rfl | hR_seg
          · rw [hDetRTri]; exact hDR
          · rcases List.mem_map.mp hR_seg with ⟨k, _, rfl⟩
            rw [hDetRSeg]
            have hs_diff : (((k.val + 1 : ℕ) : ℝ) / (mOf i : ℝ) - (k.val : ℝ) / (mOf i : ℝ)) =
                1 / (mOf i : ℝ) := by push_cast; field_simp [ne_of_gt hm_pos]; ring
            rw [hs_diff]
            exact mul_pos (div_pos one_pos hm_pos) hDR
        · dsimp only [tetsLOf] at hL
          rcases List.mem_cons.mp hL with rfl | hL_seg
          · rw [hDetLTri]; exact hDL
          · rcases List.mem_map.mp hL_seg with ⟨k, _, rfl⟩
            rw [hDetLSeg]
            have hs_diff : (((k.val + 1 : ℕ) : ℝ) / (mOf i : ℝ) - (k.val : ℝ) / (mOf i : ℝ)) =
                1 / (mOf i : ℝ) := by push_cast; field_simp [ne_of_gt hm_pos]; ring
            rw [hs_diff]
            exact mul_pos (div_pos one_pos hm_pos) hDL

    have hTetInPrism : ∀ (T : Tet3) (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < tetDet T → S ∈ fc1cDualSectors p₀ Q →
        (∀ V ∈ ([T.1, T.2.1, T.2.2.1, T.2.2.2] : List R3),
          V 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (V 1, V 2) ∈ triHull2D S) →
        ∀ x ∈ polyCellSet (tetCell T), x ∈ Cyl_u := by
      intro T S hD hS hV x hx
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (hTetCellIff T hD x).mp hx
      have hbs : tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
        dsimp [tetBary0]; ring
      have hx_eq := hTetCramer T (ne_of_gt hD) x
      have hV0 := hV T.1 (by simp)
      have hV1 := hV T.2.1 (by simp)
      have hV2 := hV T.2.2.1 (by simp)
      have hV3 := hV T.2.2.2 (by simp)
      have hx0_val : x 0 = tetBary0 T x * T.1 0 + tetBary1 T x * T.2.1 0 +
          tetBary2 T x * T.2.2.1 0 + tetBary3 T x * T.2.2.2 0 := by
        conv_lhs => rw [hx_eq]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hx0_mem : x 0 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.mem_Icc, hx0_val]
        rcases hV0.1 with ⟨l0, u0⟩; rcases hV1.1 with ⟨l1, u1⟩
        rcases hV2.1 with ⟨l2, u2⟩; rcases hV3.1 with ⟨l3, u3⟩
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨a00, a01, a02, ha00, ha01, ha02, has0, hq0⟩ := (hTriHullBary S.1 S.2.1 S.2.2 _).mp hV0.2
      obtain ⟨a10, a11, a12, ha10, ha11, ha12, has1, hq1⟩ := (hTriHullBary S.1 S.2.1 S.2.2 _).mp hV1.2
      obtain ⟨a20, a21, a22, ha20, ha21, ha22, has2, hq2⟩ := (hTriHullBary S.1 S.2.1 S.2.2 _).mp hV2.2
      obtain ⟨a30, a31, a32, ha30, ha31, ha32, has3, hq3⟩ := (hTriHullBary S.1 S.2.1 S.2.2 _).mp hV3.2
      have hq_mem : (x 1, x 2) ∈ triHull2D S := by
        rw [hTriHullBary]
        refine ⟨tetBary0 T x * a00 + tetBary1 T x * a10 + tetBary2 T x * a20 + tetBary3 T x * a30,
          tetBary0 T x * a01 + tetBary1 T x * a11 + tetBary2 T x * a21 + tetBary3 T x * a31,
          tetBary0 T x * a02 + tetBary1 T x * a12 + tetBary2 T x * a22 + tetBary3 T x * a32,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        have hx12 : (x 1, x 2) =
            tetBary0 T x • (T.1 1, T.1 2) + tetBary1 T x • (T.2.1 1, T.2.1 2) +
            tetBary2 T x • (T.2.2.1 1, T.2.2.1 2) + tetBary3 T x • (T.2.2.2 1, T.2.2.2 2) := by
          conv_lhs => rw [hx_eq]
          ext <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hx12, hq0, hq1, hq2, hq3]
        ext <;> simp <;> ring
      exact ⟨hx0_mem, Set.mem_biUnion hS hq_mem⟩

    have hCupCover : Cyl_u = {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)} := by
      ext x
      constructor
      · rintro ⟨⟨ht0, ht1⟩, hq_star⟩
        let t := x 0
        let q : ℝ × ℝ := (x 1, x 2)
        have hx_slab : x = fc1cMkSlabPt t q := by
          ext idx; fin_cases idx <;> rfl
        simp only [fc1cDualStarSet, Set.mem_iUnion, exists_prop] at hq_star
        obtain ⟨S, hS_mem, hqS⟩ := hq_star
        obtain ⟨a, ha_lt, hSa⟩ := List.mem_iff_getElem.mp hS_mem
        have hS_p0 : S.1 = p₀ := hS_p0_of_mem S hS_mem
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, hq_α⟩ := (hTriHullBary S.1 S.2.1 S.2.2 q).mp hqS
        rw [hS_p0] at hq_α
        let r := α₁ + α₂
        have hr0 : 0 ≤ r := by linarith
        have hr1 : r ≤ 1 := by linarith
        by_cases htr0 : t = 0 ∧ r = 0
        · have hα₁0 : α₁ = 0 := by linarith [htr0.2]
          have hα₂0 : α₂ = 0 := by linarith [htr0.2]
          have hα₀1 : α₀ = 1 := by linarith
          have hq_eq : q = p₀ := by rw [hq_α, hα₀1, hα₁0, hα₂0]; simp
          let i0 : Fin Q.length := ⟨0, hQ_pos⟩
          let prev0 := (i0.val + Q.length - 1) % Q.length
          let c_R0 := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[prev0]'(Nat.mod_lt _ hQ_pos)) +
            (1 / 3 : ℝ) • (Q[i0.val]'i0.isLt)
          let m_B0 := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i0.val]'i0.isLt)
          let T0 : Tet3 := (O_u, fc1cMkSlabPt 0 m_B0, fc1cMkSlabPt 1 c_R0, fc1cMkSlabPt 0 c_R0)
          have hT0_mem : T0 ∈ cupTets := by
            rw [hCupTets_eq]
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i0, List.mem_finRange i0,
              List.mem_append_left _ List.mem_cons_self⟩)
          refine ⟨T0, hT0_mem, ?_⟩
          have hx_T0 : x = (1 : ℝ) • T0.1 + (0 : ℝ) • T0.2.1 + (0 : ℝ) • T0.2.2.1 + (0 : ℝ) • T0.2.2.2 := by
            rw [hx_slab, htr0.1, hq_eq]; simp [T0, O_u]
          rw [hx_T0]
          exact hTetCombMem T0 (hCupDet T0 hT0_mem) 1 0 0 0
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · by_cases hrt : r ≤ t
          · have ht_pos : 0 < t := by
              rcases eq_or_lt_of_le ht0 with ht_z | ht_p
              · exfalso; exact htr0 ⟨ht_z.symm, le_antisymm (by linarith) hr0⟩
              · exact ht_p
            let q_lid : ℝ × ℝ := (1 - r / t) • p₀ + (α₁ / t) • S.2.1 + (α₂ / t) • S.2.2
            have hqlid_S : q_lid ∈ triHull2D S := by
              rw [hTriHullBary, hS_p0]
              refine ⟨1 - r / t, α₁ / t, α₂ / t,
                sub_nonneg.mpr ((div_le_one ht_pos).mpr hrt),
                div_nonneg hα₁ ht_pos.le, div_nonneg hα₂ ht_pos.le,
                by dsimp [r]; field_simp [ne_of_gt ht_pos]; ring, rfl⟩
            have hqlid_star : q_lid ∈ fc1cDualStarSet p₀ Q := Set.mem_biUnion hS_mem hqlid_S
            rw [hLidCover] at hqlid_star
            obtain ⟨d, hd_mem, hqlid_d⟩ := hqlid_star
            obtain ⟨μ₁, μ₂, μ₃, hμ₁, hμ₂, hμ₃, hμs, hqlid_eq⟩ :=
              (hTriHullBary d.1 d.2.1 d.2.2 q_lid).mp hqlid_d
            let Td : Tet3 := (O_u, fc1cMkSlabPt 1 d.1, fc1cMkSlabPt 1 d.2.1, fc1cMkSlabPt 1 d.2.2)
            have hTd_mem : Td ∈ cupTets := by
              rw [hCupTets_eq]
              exact List.mem_append_left _ (List.mem_map.mpr ⟨d, hd_mem, rfl⟩)
            refine ⟨Td, hTd_mem, ?_⟩
            have hq_rec : q = (1 - t) • p₀ + (t * μ₁) • d.1 + (t * μ₂) • d.2.1 + (t * μ₃) • d.2.2 := by
              have h1 : (1 - t) • p₀ + t • q_lid = q := by
                dsimp [q_lid, r]
                rw [hq_α]
                have hα₀_eq : α₀ = 1 - α₁ - α₂ := by linarith
                rw [hα₀_eq]
                ext <;> simp <;> field_simp [ne_of_gt ht_pos] <;> ring
              rw [← h1, hqlid_eq]
              ext <;> simp <;> ring
            have hx_Td : x = (1 - t) • Td.1 + (t * μ₁) • Td.2.1 +
                (t * μ₂) • Td.2.2.1 + (t * μ₃) • Td.2.2.2 := by
              rw [hx_slab, hq_rec]
              ext idx
              fin_cases idx
              · simp [Td, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; nlinarith
              · simp [Td, O_u, fc1cMkSlabPt, BraidClosure.mkR3]
              · simp [Td, O_u, fc1cMkSlabPt, BraidClosure.mkR3]
            rw [hx_Td]
            exact hTetCombMem Td (hCupDet Td hTd_mem) (1 - t) (t * μ₁) (t * μ₂) (t * μ₃)
              (by linarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
          · have hrt' : t < r := lt_of_not_ge hrt
            have hr_pos : 0 < r := lt_of_le_of_lt ht0 hrt'
            have hr_ne : r ≠ 0 := ne_of_gt hr_pos
            let τ := t / r
            have hτ0 : 0 ≤ τ := div_nonneg ht0 hr_pos.le
            have hτ1 : τ < 1 := (div_lt_one hr_pos).mpr hrt'
            by_cases hpar : a % 2 = 0
            · let i_idx : Fin Q.length := ⟨a / 2, by omega⟩
              have hSa_eq : S = (p₀,
                  (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i_idx.val]'i_idx.isLt),
                  (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[i_idx.val]'i_idx.isLt) +
                    (1 / 3 : ℝ) • (Q[(i_idx.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos))) := by
                rw [← hSa]
                have htmp : (fc1cDualSectors p₀ Q)[a]'ha_lt =
                    (fc1cDualSectors p₀ Q)[2 * i_idx.val]'(by dsimp [i_idx]; omega) := by
                  congr 1; dsimp [i_idx]; omega
                rw [htmp, (hS_get i_idx.val i_idx.isLt).1]
              let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i_idx.val]'i_idx.isLt)
              let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[i_idx.val]'i_idx.isLt) +
                (1 / 3 : ℝ) • (Q[(i_idx.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos))
              have hS21 : S.2.1 = m_B := by rw [hSa_eq]
              have hS22 : S.2.2 = c_L := by rw [hSa_eq]
              let s := α₂ / r
              have hs0 : 0 ≤ s := div_nonneg hα₂ hr_pos.le
              have hs1 : s ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [r]; linarith)
              have h1s : 1 - s = α₁ / r := by
                dsimp only [s]; have hr_def : α₁ + α₂ = r := rfl
                field_simp [hr_ne]; linarith
              by_cases hτs : τ ≤ s
              · let TL : Tet3 := (O_u, fc1cMkSlabPt 0 m_B, fc1cMkSlabPt 0 c_L, fc1cMkSlabPt 1 c_L)
                have hTL_mem : TL ∈ cupTets := by
                  rw [hCupTets_eq]
                  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i_idx, List.mem_finRange i_idx,
                    List.mem_append_right _ List.mem_cons_self⟩)
                refine ⟨TL, hTL_mem, ?_⟩
                have hx_TL : x = (1 - r) • TL.1 + (r * (1 - s)) • TL.2.1 +
                    (r * (s - τ)) • TL.2.2.1 + (r * τ) • TL.2.2.2 := by
                  rw [hx_slab, hq_α, hS21, hS22]
                  have hα₀_eq : α₀ = 1 - r := by dsimp [r]; linarith
                  have hα₁_eq : α₁ = r * (1 - s) := by rw [h1s]; field_simp [hr_ne]
                  have hα₂_eq : α₂ = r * s := by dsimp only [s]; field_simp [hr_ne]
                  have hrt_eq : r * τ = t := by dsimp only [τ]; field_simp [hr_ne]
                  rw [hα₀_eq, hα₁_eq, hα₂_eq]
                  ext idx; fin_cases idx
                  · simp [TL, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; linarith
                  · simp [TL, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; ring
                  · simp [TL, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; ring
                rw [hx_TL]
                exact hTetCombMem TL (hCupDet TL hTL_mem)
                  (1 - r) (r * (1 - s)) (r * (s - τ)) (r * τ)
                  (by linarith) (by nlinarith) (by nlinarith) (by nlinarith) (by ring)
              · have hτs' : s < τ := lt_of_not_ge hτs
                have hτ_pos : 0 < τ := lt_of_le_of_lt hs0 hτs'
                have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
                let m := mOf i_idx
                have hm_pos_nat : 1 ≤ m := hmPos i_idx
                have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
                have hm_rne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
                let u := (m : ℝ) * (s / τ)
                have hu0 : 0 ≤ u := mul_nonneg hm_rpos.le (div_nonneg hs0 hτ_pos.le)
                have hu_lt : u < (m : ℝ) := by
                  have hdiv_lt : s / τ < 1 := (div_lt_one hτ_pos).mpr hτs'
                  nlinarith
                let k_nat : ℕ := (Int.floor u).toNat
                have hfl0 : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
                have hk_int : (k_nat : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl0
                have hk_real : (k_nat : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hk_int
                have hk_lt_m : k_nat < m := by
                  have hle : (k_nat : ℝ) ≤ u := by rw [hk_real]; exact Int.floor_le u
                  have hlt : (k_nat : ℝ) < (m : ℝ) := lt_of_le_of_lt hle hu_lt
                  exact_mod_cast hlt
                let kFin : Fin m := ⟨k_nat, hk_lt_m⟩
                let γ : ℝ := u - (k_nat : ℝ)
                have hγ0 : 0 ≤ γ := by dsimp [γ]; rw [hk_real]; linarith [Int.floor_le u]
                have hγ1 : γ < 1 := by dsimp [γ]; rw [hk_real]; linarith [Int.lt_floor_add_one u]
                let s₀ : ℝ := (kFin.val : ℝ) / (m : ℝ)
                let s₁ : ℝ := ((kFin.val + 1 : ℕ) : ℝ) / (m : ℝ)
                let L₀ := fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_L)
                let L₁ := fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_L)
                let TLk : Tet3 := (O_u, fc1cMkSlabPt 0 m_B, L₁, L₀)
                have hTLk_mem : TLk ∈ cupTets := by
                  rw [hCupTets_eq]
                  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i_idx, List.mem_finRange i_idx, ?_⟩)
                  refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
                  exact List.mem_map.mpr ⟨kFin, List.mem_finRange kFin, rfl⟩
                refine ⟨TLk, hTLk_mem, ?_⟩
                have hs_interp : γ * s₁ + (1 - γ) * s₀ = s / τ := by
                  dsimp [s₀, s₁, kFin, γ, u]
                  push_cast
                  field_simp [hm_rne]
                  ring
                have hx_TLk : x = (1 - r) • TLk.1 + (r * (1 - τ)) • TLk.2.1 +
                    (r * τ * γ) • TLk.2.2.1 + (r * τ * (1 - γ)) • TLk.2.2.2 := by
                  rw [hx_slab, hq_α, hS21, hS22]
                  have hα₀_eq : α₀ = 1 - r := by dsimp [r]; linarith
                  have hα₁_eq : α₁ = r * (1 - s) := by rw [h1s]; field_simp [hr_ne]
                  have hα₂_eq : α₂ = r * s := by dsimp only [s]; field_simp [hr_ne]
                  have hs_eq : s = τ * (γ * s₁ + (1 - γ) * s₀) := by
                    rw [hs_interp]; field_simp [hτ_ne]
                  have hrt_eq : r * τ = t := by dsimp only [τ]; field_simp [hr_ne]
                  rw [hα₀_eq, hα₁_eq, hα₂_eq, hs_eq]
                  ext idx; fin_cases idx
                  · simp [TLk, L₀, L₁, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; linarith
                  · simp [TLk, L₀, L₁, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; ring
                  · simp [TLk, L₀, L₁, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; ring
                rw [hx_TLk]
                exact hTetCombMem TLk (hCupDet TLk hTLk_mem)
                  (1 - r) (r * (1 - τ)) (r * τ * γ) (r * τ * (1 - γ))
                  (by linarith) (by nlinarith)
                  (mul_nonneg (mul_nonneg hr0 hτ0) hγ0)
                  (mul_nonneg (mul_nonneg hr0 hτ0) (by linarith))
                  (by ring)
            · let j_val := a / 2
              have hj_lt : j_val < Q.length := by omega
              let i_val := (j_val + 1) % Q.length
              let i_idx : Fin Q.length := ⟨i_val, Nat.mod_lt _ hQ_pos⟩
              have hprev_eq : (i_idx.val + Q.length - 1) % Q.length = j_val := by
                dsimp [i_idx, i_val]
                by_cases hj1 : j_val + 1 < Q.length
                · rw [Nat.mod_eq_of_lt hj1]
                  have hsum : j_val + 1 + Q.length - 1 = j_val + Q.length := by omega
                  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
                · have hjeq : j_val + 1 = Q.length := by omega
                  rw [hjeq, Nat.mod_self]
                  have hsub : 0 + Q.length - 1 = j_val := by omega
                  rw [hsub, Nat.mod_eq_of_lt hj_lt]
              let prev_i := (i_idx.val + Q.length - 1) % Q.length
              let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[prev_i]'(Nat.mod_lt _ hQ_pos)) +
                (1 / 3 : ℝ) • (Q[i_idx.val]'i_idx.isLt)
              let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i_idx.val]'i_idx.isLt)
              have hSa_eq : S = (p₀, c_R, m_B) := by
                rw [← hSa]
                have htmp : (fc1cDualSectors p₀ Q)[a]'ha_lt =
                    (fc1cDualSectors p₀ Q)[2 * prev_i + 1]'(by
                      have := Nat.mod_lt (i_idx.val + Q.length - 1) hQ_pos; omega) := by
                  congr 1; dsimp only [prev_i]; rw [hprev_eq]; omega
                rw [htmp, hS_getR i_idx]
              have hS21 : S.2.1 = c_R := by rw [hSa_eq]
              have hS22 : S.2.2 = m_B := by rw [hSa_eq]
              let s := α₁ / r
              have hs0 : 0 ≤ s := div_nonneg hα₁ hr_pos.le
              have hs1 : s ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [r]; linarith)
              have h1s : 1 - s = α₂ / r := by
                dsimp only [s]; have hr_def : α₁ + α₂ = r := rfl
                field_simp [hr_ne]; linarith
              by_cases hτs : τ ≤ s
              · let TR : Tet3 := (O_u, fc1cMkSlabPt 0 m_B, fc1cMkSlabPt 1 c_R, fc1cMkSlabPt 0 c_R)
                have hTR_mem : TR ∈ cupTets := by
                  rw [hCupTets_eq]
                  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i_idx, List.mem_finRange i_idx,
                    List.mem_append_left _ List.mem_cons_self⟩)
                refine ⟨TR, hTR_mem, ?_⟩
                have hx_TR : x = (1 - r) • TR.1 + (r * (1 - s)) • TR.2.1 +
                    (r * τ) • TR.2.2.1 + (r * (s - τ)) • TR.2.2.2 := by
                  rw [hx_slab, hq_α, hS21, hS22]
                  have hα₀_eq : α₀ = 1 - r := by dsimp [r]; linarith
                  have hα₂_eq : α₂ = r * (1 - s) := by rw [h1s]; field_simp [hr_ne]
                  have hα₁_eq : α₁ = r * s := by dsimp only [s]; field_simp [hr_ne]
                  have hrt_eq : r * τ = t := by dsimp only [τ]; field_simp [hr_ne]
                  rw [hα₀_eq, hα₁_eq, hα₂_eq]
                  ext idx; fin_cases idx
                  · simp [TR, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; linarith
                  · simp [TR, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; ring
                  · simp [TR, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; ring
                rw [hx_TR]
                exact hTetCombMem TR (hCupDet TR hTR_mem)
                  (1 - r) (r * (1 - s)) (r * τ) (r * (s - τ))
                  (by linarith) (by nlinarith) (by nlinarith) (by nlinarith) (by ring)
              · have hτs' : s < τ := lt_of_not_ge hτs
                have hτ_pos : 0 < τ := lt_of_le_of_lt hs0 hτs'
                have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
                let m := mOf i_idx
                have hm_pos_nat : 1 ≤ m := hmPos i_idx
                have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
                have hm_rne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
                let u := (m : ℝ) * (s / τ)
                have hu0 : 0 ≤ u := mul_nonneg hm_rpos.le (div_nonneg hs0 hτ_pos.le)
                have hu_lt : u < (m : ℝ) := by
                  have hdiv_lt : s / τ < 1 := (div_lt_one hτ_pos).mpr hτs'
                  nlinarith
                let k_nat : ℕ := (Int.floor u).toNat
                have hfl0 : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
                have hk_int : (k_nat : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl0
                have hk_real : (k_nat : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hk_int
                have hk_lt_m : k_nat < m := by
                  have hle : (k_nat : ℝ) ≤ u := by rw [hk_real]; exact Int.floor_le u
                  have hlt : (k_nat : ℝ) < (m : ℝ) := lt_of_le_of_lt hle hu_lt
                  exact_mod_cast hlt
                let kFin : Fin m := ⟨k_nat, hk_lt_m⟩
                let γ : ℝ := u - (k_nat : ℝ)
                have hγ0 : 0 ≤ γ := by dsimp [γ]; rw [hk_real]; linarith [Int.floor_le u]
                have hγ1 : γ < 1 := by dsimp [γ]; rw [hk_real]; linarith [Int.lt_floor_add_one u]
                let s₀ : ℝ := (kFin.val : ℝ) / (m : ℝ)
                let s₁ : ℝ := ((kFin.val + 1 : ℕ) : ℝ) / (m : ℝ)
                let R₀ := fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_R)
                let R₁ := fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_R)
                let TRk : Tet3 := (O_u, fc1cMkSlabPt 0 m_B, R₀, R₁)
                have hTRk_mem : TRk ∈ cupTets := by
                  rw [hCupTets_eq]
                  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i_idx, List.mem_finRange i_idx, ?_⟩)
                  refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
                  exact List.mem_map.mpr ⟨kFin, List.mem_finRange kFin, rfl⟩
                refine ⟨TRk, hTRk_mem, ?_⟩
                have hs_interp : (1 - γ) * s₀ + γ * s₁ = s / τ := by
                  dsimp [s₀, s₁, kFin, γ, u]
                  push_cast
                  field_simp [hm_rne]
                  ring
                have hx_TRk : x = (1 - r) • TRk.1 + (r * (1 - τ)) • TRk.2.1 +
                    (r * τ * (1 - γ)) • TRk.2.2.1 + (r * τ * γ) • TRk.2.2.2 := by
                  rw [hx_slab, hq_α, hS21, hS22]
                  have hα₀_eq : α₀ = 1 - r := by dsimp [r]; linarith
                  have hα₂_eq : α₂ = r * (1 - s) := by rw [h1s]; field_simp [hr_ne]
                  have hα₁_eq : α₁ = r * s := by dsimp only [s]; field_simp [hr_ne]
                  have hs_eq : s = τ * ((1 - γ) * s₀ + γ * s₁) := by
                    rw [hs_interp]; field_simp [hτ_ne]
                  have hrt_eq : r * τ = t := by dsimp only [τ]; field_simp [hr_ne]
                  rw [hα₀_eq, hα₁_eq, hα₂_eq, hs_eq]
                  ext idx; fin_cases idx
                  · simp [TRk, R₀, R₁, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; linarith
                  · simp [TRk, R₀, R₁, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; ring
                  · simp [TRk, R₀, R₁, O_u, fc1cMkSlabPt, BraidClosure.mkR3]; ring
                rw [hx_TRk]
                exact hTetCombMem TRk (hCupDet TRk hTRk_mem)
                  (1 - r) (r * (1 - τ)) (r * τ * (1 - γ)) (r * τ * γ)
                  (by linarith) (by nlinarith)
                  (mul_nonneg (mul_nonneg hr0 hτ0) (by linarith))
                  (mul_nonneg (mul_nonneg hr0 hτ0) hγ0)
                  (by ring)
      · rintro ⟨T, hT, hxT⟩
        have hDT : 0 < tetDet T := hCupDet T hT
        rw [hCupTets_eq] at hT
        rcases List.mem_append.mp hT with hLid | hWall
        · rcases List.mem_map.mp hLid with ⟨d, hd, rfl⟩
          obtain ⟨_, ⟨S, hS_mem, hdS⟩, _⟩ := hLidProps_s1 d hd
          have hS_p0 : S.1 = p₀ := hS_p0_of_mem S hS_mem
          refine hTetInPrism _ S hDT hS_mem ?_ x hxT
          intro V hV
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
          rcases hV with rfl | rfl | rfl | rfl
          · refine ⟨⟨by simp [O_u, fc1cMkSlabPt, BraidClosure.mkR3],
              by simp [O_u, fc1cMkSlabPt, BraidClosure.mkR3]⟩, ?_⟩
            change p₀ ∈ triHull2D S; rw [← hS_p0]; exact subset_convexHull ℝ _ (by simp)
          · exact ⟨⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by simp [fc1cMkSlabPt, BraidClosure.mkR3]⟩,
              hdS (subset_convexHull ℝ _ (by simp [fc1cMkSlabPt, BraidClosure.mkR3]))⟩
          · exact ⟨⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by simp [fc1cMkSlabPt, BraidClosure.mkR3]⟩,
              hdS (subset_convexHull ℝ _ (by simp [fc1cMkSlabPt, BraidClosure.mkR3]))⟩
          · exact ⟨⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by simp [fc1cMkSlabPt, BraidClosure.mkR3]⟩,
              hdS (subset_convexHull ℝ _ (by simp [fc1cMkSlabPt, BraidClosure.mkR3]))⟩
        · rcases List.mem_flatMap.mp hWall with ⟨i, _, hiT⟩
          let prev := (i.val + Q.length - 1) % Q.length
          have hprev_lt : prev < Q.length := Nat.mod_lt _ hQ_pos
          let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[prev]'hprev_lt) + (1 / 3 : ℝ) • (Q[i.val]'i.isLt)
          let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i.val]'i.isLt)
          let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[i.val]'i.isLt) +
            (1 / 3 : ℝ) • (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos))
          have hSegInHull : ∀ (P₁ P₂ : ℝ × ℝ) (s : ℝ), 0 ≤ s → s ≤ 1 →
              (1 - s) • P₁ + s • P₂ ∈ triHull2D (p₀, P₁, P₂) ∧
              (1 - s) • P₂ + s • P₁ ∈ triHull2D (p₀, P₁, P₂) := by
            intro P₁ P₂ s hs0 hs1
            constructor
            · rw [hTriHullBary]; exact ⟨0, 1 - s, s, le_refl 0, by linarith, hs0, by ring, by simp⟩
            · rw [hTriHullBary]; exact ⟨0, s, 1 - s, le_refl 0, hs0, by linarith, by ring, by simp; abel⟩
          have hProjSlab : ∀ (s : ℝ) (p : ℝ × ℝ),
              (fc1cMkSlabPt s p) 0 = s ∧ ((fc1cMkSlabPt s p) 1, (fc1cMkSlabPt s p) 2) = p := by
            intro s p; simp [fc1cMkSlabPt, BraidClosure.mkR3]
          rcases List.mem_append.mp hiT with hR | hL
          · dsimp only [tetsROf] at hR
            have hSR_mem : (p₀, c_R, m_B) ∈ fc1cDualSectors p₀ Q := by
              rw [← hS_getR i]; exact List.getElem_mem _
            refine hTetInPrism T (p₀, c_R, m_B) hDT hSR_mem ?_ x hxT
            rcases List.mem_cons.mp hR with rfl | hR_seg
            · intro V hV
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
              rcases hV with rfl | rfl | rfl | rfl
              · exact ⟨by simp [O_u, fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 0 p₀).2]; exact subset_convexHull ℝ _ (by simp)⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 0 m_B).2]; exact subset_convexHull ℝ _ (by simp)⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 1 c_R).2]; exact subset_convexHull ℝ _ (by simp)⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 0 c_R).2]; exact subset_convexHull ℝ _ (by simp)⟩
            · rcases List.mem_map.mp hR_seg with ⟨k, _, rfl⟩
              have hm_rpos : (0 : ℝ) < (mOf i : ℝ) := Nat.cast_pos.mpr (by have := hmPos i; omega)
              have hs0_0 : 0 ≤ (k.val : ℝ) / (mOf i : ℝ) := div_nonneg (Nat.cast_nonneg _) hm_rpos.le
              have hs0_1 : (k.val : ℝ) / (mOf i : ℝ) ≤ 1 :=
                (div_le_one hm_rpos).mpr (by exact_mod_cast le_of_lt k.isLt)
              have hs1_0 : 0 ≤ ((k.val + 1 : ℕ) : ℝ) / (mOf i : ℝ) := div_nonneg (Nat.cast_nonneg _) hm_rpos.le
              have hs1_1 : ((k.val + 1 : ℕ) : ℝ) / (mOf i : ℝ) ≤ 1 :=
                (div_le_one hm_rpos).mpr (by exact_mod_cast k.isLt)
              intro V hV
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
              rcases hV with rfl | rfl | rfl | rfl
              · exact ⟨by simp [O_u, fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 0 p₀).2]; exact subset_convexHull ℝ _ (by simp)⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 0 m_B).2]; exact subset_convexHull ℝ _ (by simp)⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 1 _).2]; exact (hSegInHull c_R m_B _ hs0_0 hs0_1).2⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 1 _).2]; exact (hSegInHull c_R m_B _ hs1_0 hs1_1).2⟩
          · dsimp only [tetsLOf] at hL
            have hSL_mem : (p₀, m_B, c_L) ∈ fc1cDualSectors p₀ Q := by
              rw [← (hS_get i.val i.isLt).1]; exact List.getElem_mem _
            refine hTetInPrism T (p₀, m_B, c_L) hDT hSL_mem ?_ x hxT
            rcases List.mem_cons.mp hL with rfl | hL_seg
            · intro V hV
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
              rcases hV with rfl | rfl | rfl | rfl
              · exact ⟨by simp [O_u, fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 0 p₀).2]; exact subset_convexHull ℝ _ (by simp)⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 0 m_B).2]; exact subset_convexHull ℝ _ (by simp)⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 0 c_L).2]; exact subset_convexHull ℝ _ (by simp)⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 1 c_L).2]; exact subset_convexHull ℝ _ (by simp)⟩
            · rcases List.mem_map.mp hL_seg with ⟨k, _, rfl⟩
              have hm_rpos : (0 : ℝ) < (mOf i : ℝ) := Nat.cast_pos.mpr (by have := hmPos i; omega)
              have hs0_0 : 0 ≤ (k.val : ℝ) / (mOf i : ℝ) := div_nonneg (Nat.cast_nonneg _) hm_rpos.le
              have hs0_1 : (k.val : ℝ) / (mOf i : ℝ) ≤ 1 :=
                (div_le_one hm_rpos).mpr (by exact_mod_cast le_of_lt k.isLt)
              have hs1_0 : 0 ≤ ((k.val + 1 : ℕ) : ℝ) / (mOf i : ℝ) := div_nonneg (Nat.cast_nonneg _) hm_rpos.le
              have hs1_1 : ((k.val + 1 : ℕ) : ℝ) / (mOf i : ℝ) ≤ 1 :=
                (div_le_one hm_rpos).mpr (by exact_mod_cast k.isLt)
              intro V hV
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
              rcases hV with rfl | rfl | rfl | rfl
              · exact ⟨by simp [O_u, fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 0 p₀).2]; exact subset_convexHull ℝ _ (by simp)⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 0 m_B).2]; exact subset_convexHull ℝ _ (by simp)⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 1 _).2]; exact (hSegInHull m_B c_L _ hs1_0 hs1_1).1⟩
              · exact ⟨by simp [fc1cMkSlabPt, BraidClosure.mkR3], by rw [(hProjSlab 1 _).2]; exact (hSegInHull m_B c_L _ hs0_0 hs0_1).1⟩

    let R_disj : Tet3 → Tet3 → Prop := fun T₁ T₂ =>
      Disjoint (interior (polyCellSet (tetCell T₁))) (interior (polyCellSet (tetCell T₂)))

    have hLidIntInv : ∀ d ∈ lidTris2D,
        let Td : Tet3 := (O_u, fc1cMkSlabPt 1 d.1, fc1cMkSlabPt 1 d.2.1, fc1cMkSlabPt 1 d.2.2)
        ∀ x ∈ interior (polyCellSet (tetCell Td)),
          0 < x 0 ∧
          (p₀ + (x 0)⁻¹ • ((x 1, x 2) - p₀)) ∈ interior (triHull2D d) ∧
          fc1cDualGauge p₀ Q (x 1, x 2) < x 0 := by
      intro d hd Td x hx
      obtain ⟨hDd, ⟨S, hS_mem, hdS⟩, hGlid⟩ := hLidProps_s1 d hd
      have hDT : 0 < tetDet Td := by rw [hDetLid]; exact hDd
      obtain ⟨hb0, hb1, hb2, hb3⟩ := hTetIntPos Td hDT x hx
      have hbs : tetBary0 Td x + tetBary1 Td x + tetBary2 Td x + tetBary3 Td x = 1 := by
        dsimp [tetBary0]; ring
      have hx_eq := hTetCramer Td (ne_of_gt hDT) x
      have ht_eq : x 0 = tetBary1 Td x + tetBary2 Td x + tetBary3 Td x := by
        conv_lhs => rw [hx_eq]
        simp [Td, O_u, fc1cMkSlabPt, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have ht_pos : 0 < x 0 := by linarith
      have ht_ne : x 0 ≠ 0 := ne_of_gt ht_pos
      have hq_eq : (x 1, x 2) = tetBary0 Td x • p₀ + tetBary1 Td x • d.1 +
          tetBary2 Td x • d.2.1 + tetBary3 Td x • d.2.2 := by
        conv_lhs => rw [hx_eq]
        ext <;> simp [Td, O_u, fc1cMkSlabPt, BraidClosure.mkR3]
      let q_lid := (tetBary1 Td x / x 0) • d.1 + (tetBary2 Td x / x 0) • d.2.1 +
        (tetBary3 Td x / x 0) • d.2.2
      have hqlid_id : p₀ + (x 0)⁻¹ • ((x 1, x 2) - p₀) = q_lid := by
        rw [hq_eq]
        have hb0_eq : tetBary0 Td x = 1 - x 0 := by linarith
        rw [hb0_eq]
        dsimp [q_lid]
        ext <;> simp <;> field_simp [ht_ne] <;> ring
      have hqlid_int : q_lid ∈ interior (triHull2D d) :=
        hTriInt2D d.1 d.2.1 d.2.2 hDd _ _ _
          (div_pos hb1 ht_pos) (div_pos hb2 ht_pos) (div_pos hb3 ht_pos)
          (by rw [← add_div, ← add_div, ← ht_eq, div_self ht_ne])
      have hS_p0 : S.1 = p₀ := hS_p0_of_mem S hS_mem
      obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, hqlid_β⟩ :=
        (hTriHullBary S.1 S.2.1 S.2.2 q_lid).mp (hdS (interior_subset hqlid_int))
      rw [hS_p0] at hqlid_β
      have hg_qlid : fc1cDualGauge p₀ Q q_lid = β₁ + β₂ := by
        rw [hqlid_β]; exact hGauge S hS_mem β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβs
      have hlt1 : β₁ + β₂ < 1 := by rw [← hg_qlid]; exact hGlid q_lid hqlid_int
      have hq_S : (x 1, x 2) = (tetBary0 Td x + x 0 * β₀) • p₀ +
          (x 0 * β₁) • S.2.1 + (x 0 * β₂) • S.2.2 := by
        have h1 : (x 1, x 2) = tetBary0 Td x • p₀ + x 0 • q_lid := by
          rw [hq_eq]; dsimp [q_lid]; ext <;> simp <;> field_simp [ht_ne] <;> ring
        rw [h1, hqlid_β]; ext <;> simp <;> ring
      have hg_x : fc1cDualGauge p₀ Q (x 1, x 2) = x 0 * (β₁ + β₂) := by
        rw [hq_S, hGauge S hS_mem _ _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)]
        ring
      exact ⟨ht_pos, by rwa [hqlid_id], by rw [hg_x]; nlinarith⟩

    have hTetsRProps : ∀ (i : Fin Q.length),
        let prev := (i.val + Q.length - 1) % Q.length
        let S_R := (fc1cDualSectors p₀ Q)[2 * prev + 1]'(by
          have := Nat.mod_lt (i.val + Q.length - 1) hQ_pos; omega)
        (∀ T ∈ tetsROf i, ∀ x ∈ interior (polyCellSet (tetCell T)),
          (x 1, x 2) ∈ interior (triHull2D S_R) ∧
          x 0 < fc1cDualGauge p₀ Q (x 1, x 2)) ∧
        List.Pairwise R_disj (tetsROf i) := by
      intro i prev S_R
      have hprev_lt : prev < Q.length := Nat.mod_lt _ hQ_pos
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[prev]'hprev_lt) + (1 / 3 : ℝ) • (Q[i.val]'i.isLt)
      let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i.val]'i.isLt)
      have hSR_eq : S_R = (p₀, c_R, m_B) := hS_getR i
      have hSR_mem : (p₀, c_R, m_B) ∈ fc1cDualSectors p₀ Q := by
        rw [← hSR_eq]; exact List.getElem_mem _
      have hD : 0 < det2D (c_R - p₀) (m_B - p₀) := hSecDet _ hSR_mem
      have hD_ne : det2D (c_R - p₀) (m_B - p₀) ≠ 0 := ne_of_gt hD
      let m := mOf i
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := hmPos i; omega)
      have hm_rne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
      let w_R : ℝ × ℝ → ℝ := fun q => det2D (q - p₀) (m_B - p₀) / det2D (c_R - p₀) (m_B - p₀)
      let T_tri : Tet3 := (O_u, fc1cMkSlabPt 0 m_B, fc1cMkSlabPt 1 c_R, fc1cMkSlabPt 0 c_R)
      have hTri : ∀ x ∈ interior (polyCellSet (tetCell T_tri)),
          (x 1, x 2) ∈ interior (triHull2D S_R) ∧
          x 0 < fc1cDualGauge p₀ Q (x 1, x 2) ∧
          x 0 < w_R (x 1, x 2) := by
        intro x hx
        have hDT : 0 < tetDet T_tri := by dsimp [T_tri]; rw [hDetRTri]; exact hD
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hTetIntPos T_tri hDT x hx
        have hbs : tetBary0 T_tri x + tetBary1 T_tri x + tetBary2 T_tri x + tetBary3 T_tri x = 1 := by
          dsimp [tetBary0]; ring
        have hx_eq := hTetCramer T_tri (ne_of_gt hDT) x
        have hx0 : x 0 = tetBary2 T_tri x := by
          conv_lhs => rw [hx_eq]
          simp [T_tri, O_u, fc1cMkSlabPt, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hq : (x 1, x 2) = tetBary0 T_tri x • p₀ +
            (tetBary2 T_tri x + tetBary3 T_tri x) • c_R + tetBary1 T_tri x • m_B := by
          conv_lhs => rw [hx_eq]
          ext <;> simp [T_tri, O_u, fc1cMkSlabPt, BraidClosure.mkR3] <;> ring
        have hInt : (x 1, x 2) ∈ interior (triHull2D S_R) := by
          rw [hSR_eq, hq]; exact hTriInt2D p₀ c_R m_B hD _ _ _ hb0 (by linarith) hb1 (by linarith)
        have hG : fc1cDualGauge p₀ Q (x 1, x 2) = (tetBary2 T_tri x + tetBary3 T_tri x) + tetBary1 T_tri x := by
          rw [hq]; exact hGauge (p₀, c_R, m_B) hSR_mem _ _ _ hb0.le (by linarith) hb1.le (by linarith)
        have hw : w_R (x 1, x 2) = tetBary2 T_tri x + tetBary3 T_tri x := by
          dsimp [w_R]; rw [hq]; exact (hBary2D p₀ c_R m_B hD_ne _ _ _ (by linarith)).1
        exact ⟨hInt, by linarith, by linarith⟩
      let T_seg : Fin m → Tet3 := fun k =>
        let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
        (O_u, fc1cMkSlabPt 0 m_B,
          fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_R),
          fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_R))
      have hSeg : ∀ (k : Fin m) (x : R3), x ∈ interior (polyCellSet (tetCell (T_seg k))) →
          (x 1, x 2) ∈ interior (triHull2D S_R) ∧
          x 0 < fc1cDualGauge p₀ Q (x 1, x 2) ∧
          0 < x 0 ∧
          w_R (x 1, x 2) < x 0 ∧
          (k.val : ℝ) * x 0 < (m : ℝ) * w_R (x 1, x 2) ∧
          (m : ℝ) * w_R (x 1, x 2) < ((k.val + 1 : ℕ) : ℝ) * x 0 := by
        intro k x hx
        let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
        have hs0_0 : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) hm_rpos.le
        have hs1_1 : s₁ ≤ 1 := (div_le_one hm_rpos).mpr (by exact_mod_cast k.isLt)
        have hs_lt : s₀ < s₁ :=
          div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.val) hm_rpos
        have hs_diff : s₁ - s₀ = 1 / (m : ℝ) := by
          dsimp [s₀, s₁]; push_cast; field_simp [hm_rne]; ring
        let Tk := T_seg k
        have hDT : 0 < tetDet Tk := by
          dsimp [Tk, T_seg]; rw [hDetRSeg, hs_diff]; exact mul_pos (div_pos one_pos hm_rpos) hD
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hTetIntPos Tk hDT x hx
        have hbs : tetBary0 Tk x + tetBary1 Tk x + tetBary2 Tk x + tetBary3 Tk x = 1 := by
          dsimp [tetBary0]; ring
        have hx_eq := hTetCramer Tk (ne_of_gt hDT) x
        have hx0 : x 0 = tetBary2 Tk x + tetBary3 Tk x := by
          conv_lhs => rw [hx_eq]
          simp [Tk, T_seg, O_u, fc1cMkSlabPt, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        let μ₁ := tetBary2 Tk x * s₀ + tetBary3 Tk x * s₁
        let μ₂ := tetBary1 Tk x + tetBary2 Tk x * (1 - s₀) + tetBary3 Tk x * (1 - s₁)
        have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; nlinarith
        have hμ₂_pos : 0 < μ₂ := by dsimp [μ₂]; nlinarith
        have hq : (x 1, x 2) = tetBary0 Tk x • p₀ + μ₁ • c_R + μ₂ • m_B := by
          have hTk_21 : Tk.1 = O_u := rfl
          have hTk_22 : Tk.2.1 = fc1cMkSlabPt 0 m_B := rfl
          have hTk_23 : Tk.2.2.1 = fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_R) := rfl
          have hTk_24 : Tk.2.2.2 = fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_R) := rfl
          conv_lhs => rw [hx_eq, hTk_21, hTk_22, hTk_23, hTk_24]
          dsimp only [μ₁, μ₂]
          ext <;> simp [O_u, fc1cMkSlabPt, BraidClosure.mkR3] <;> ring
        have hμ_sum : tetBary0 Tk x + μ₁ + μ₂ = 1 := by dsimp [μ₁, μ₂]; linarith
        have hInt : (x 1, x 2) ∈ interior (triHull2D S_R) := by
          rw [hSR_eq, hq]; exact hTriInt2D p₀ c_R m_B hD _ _ _ hb0 hμ₁_pos hμ₂_pos hμ_sum
        have hG : fc1cDualGauge p₀ Q (x 1, x 2) = μ₁ + μ₂ := by
          rw [hq]; exact hGauge (p₀, c_R, m_B) hSR_mem _ _ _ hb0.le hμ₁_pos.le hμ₂_pos.le hμ_sum
        have hw : w_R (x 1, x 2) = μ₁ := by
          dsimp [w_R]; rw [hq]; exact (hBary2D p₀ c_R m_B hD_ne _ _ _ hμ_sum).1
        have hmμ₁ : (m : ℝ) * μ₁ =
            tetBary2 Tk x * (k.val : ℝ) + tetBary3 Tk x * ((k.val + 1 : ℕ) : ℝ) := by
          dsimp [μ₁, s₀, s₁]; field_simp [hm_rne]
        have hkn1 : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; ring
        refine ⟨hInt, ?_, by linarith, ?_, ?_, ?_⟩
        · rw [hG]; dsimp [μ₁, μ₂]; linarith
        · rw [hw]; dsimp [μ₁]; nlinarith
        · rw [hw, hmμ₁, hx0, hkn1]; nlinarith
        · rw [hw, hmμ₁, hx0, hkn1]; nlinarith
      change (∀ T ∈ T_tri :: (List.finRange m).map T_seg, _) ∧ List.Pairwise R_disj (T_tri :: (List.finRange m).map T_seg)
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
      · intro T hT x hx
        rcases List.mem_cons.mp hT with rfl | hs
        · exact ⟨(hTri x hx).1, (hTri x hx).2.1⟩
        · rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
          exact ⟨(hSeg k x hx).1, (hSeg k x hx).2.1⟩
      · intro T' hT'
        rcases List.mem_map.mp hT' with ⟨k, _, rfl⟩
        dsimp only [R_disj]; rw [Set.disjoint_left]
        intro x hx1 hx2; linarith [(hTri x hx1).2.2, (hSeg k x hx2).2.2.2.1]
      · rw [List.pairwise_map]
        refine (List.nodup_finRange m).pairwise_of_forall_ne ?_
        intro k₁ _ k₂ _ hne
        dsimp only [R_disj]; rw [Set.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, ht_pos, _, hk1_lo, hk1_hi⟩ := hSeg k₁ x hx1
        obtain ⟨_, _, _, _, hk2_lo, hk2_hi⟩ := hSeg k₂ x hx2
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hle : ((k₁.val + 1 : ℕ) : ℝ) ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
          nlinarith
        · have hle : ((k₂.val + 1 : ℕ) : ℝ) ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
          nlinarith

    have hTetsLProps : ∀ (i : Fin Q.length),
        let S_L := (fc1cDualSectors p₀ Q)[2 * i.val]'(by omega)
        (∀ T ∈ tetsLOf i, ∀ x ∈ interior (polyCellSet (tetCell T)),
          (x 1, x 2) ∈ interior (triHull2D S_L) ∧
          x 0 < fc1cDualGauge p₀ Q (x 1, x 2)) ∧
        List.Pairwise R_disj (tetsLOf i) := by
      intro i S_L
      let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i.val]'i.isLt)
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[i.val]'i.isLt) +
        (1 / 3 : ℝ) • (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos))
      have hSL_eq : S_L = (p₀, m_B, c_L) := (hS_get i.val i.isLt).1
      have hSL_mem : (p₀, m_B, c_L) ∈ fc1cDualSectors p₀ Q := by
        rw [← hSL_eq]; exact List.getElem_mem _
      have hD : 0 < det2D (m_B - p₀) (c_L - p₀) := hSecDet _ hSL_mem
      have hD_ne : det2D (m_B - p₀) (c_L - p₀) ≠ 0 := ne_of_gt hD
      let m := mOf i
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := hmPos i; omega)
      have hm_rne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
      let w_L : ℝ × ℝ → ℝ := fun q => det2D (m_B - p₀) (q - p₀) / det2D (m_B - p₀) (c_L - p₀)
      let T_tri : Tet3 := (O_u, fc1cMkSlabPt 0 m_B, fc1cMkSlabPt 0 c_L, fc1cMkSlabPt 1 c_L)
      have hTri : ∀ x ∈ interior (polyCellSet (tetCell T_tri)),
          (x 1, x 2) ∈ interior (triHull2D S_L) ∧
          x 0 < fc1cDualGauge p₀ Q (x 1, x 2) ∧
          x 0 < w_L (x 1, x 2) := by
        intro x hx
        have hDT : 0 < tetDet T_tri := by dsimp [T_tri]; rw [hDetLTri]; exact hD
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hTetIntPos T_tri hDT x hx
        have hbs : tetBary0 T_tri x + tetBary1 T_tri x + tetBary2 T_tri x + tetBary3 T_tri x = 1 := by
          dsimp [tetBary0]; ring
        have hx_eq := hTetCramer T_tri (ne_of_gt hDT) x
        have hx0 : x 0 = tetBary3 T_tri x := by
          conv_lhs => rw [hx_eq]
          simp [T_tri, O_u, fc1cMkSlabPt, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hq : (x 1, x 2) = tetBary0 T_tri x • p₀ +
            tetBary1 T_tri x • m_B + (tetBary2 T_tri x + tetBary3 T_tri x) • c_L := by
          conv_lhs => rw [hx_eq]
          ext <;> simp [T_tri, O_u, fc1cMkSlabPt, BraidClosure.mkR3] <;> ring
        have hInt : (x 1, x 2) ∈ interior (triHull2D S_L) := by
          rw [hSL_eq, hq]; exact hTriInt2D p₀ m_B c_L hD _ _ _ hb0 hb1 (by linarith) (by linarith)
        have hG : fc1cDualGauge p₀ Q (x 1, x 2) = tetBary1 T_tri x + (tetBary2 T_tri x + tetBary3 T_tri x) := by
          rw [hq]; exact hGauge (p₀, m_B, c_L) hSL_mem _ _ _ hb0.le hb1.le (by linarith) (by linarith)
        have hw : w_L (x 1, x 2) = tetBary2 T_tri x + tetBary3 T_tri x := by
          dsimp [w_L]; rw [hq]; exact (hBary2D p₀ m_B c_L hD_ne _ _ _ (by linarith)).2
        exact ⟨hInt, by linarith, by linarith⟩
      let T_seg : Fin m → Tet3 := fun k =>
        let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
        (O_u, fc1cMkSlabPt 0 m_B,
          fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_L),
          fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_L))
      have hSeg : ∀ (k : Fin m) (x : R3), x ∈ interior (polyCellSet (tetCell (T_seg k))) →
          (x 1, x 2) ∈ interior (triHull2D S_L) ∧
          x 0 < fc1cDualGauge p₀ Q (x 1, x 2) ∧
          0 < x 0 ∧
          w_L (x 1, x 2) < x 0 ∧
          (k.val : ℝ) * x 0 < (m : ℝ) * w_L (x 1, x 2) ∧
          (m : ℝ) * w_L (x 1, x 2) < ((k.val + 1 : ℕ) : ℝ) * x 0 := by
        intro k x hx
        let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
        have hs0_0 : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) hm_rpos.le
        have hs1_1 : s₁ ≤ 1 := (div_le_one hm_rpos).mpr (by exact_mod_cast k.isLt)
        have hs_lt : s₀ < s₁ :=
          div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.val) hm_rpos
        have hs_diff : s₁ - s₀ = 1 / (m : ℝ) := by
          dsimp [s₀, s₁]; push_cast; field_simp [hm_rne]; ring
        let Tk := T_seg k
        have hDT : 0 < tetDet Tk := by
          dsimp [Tk, T_seg]; rw [hDetLSeg, hs_diff]; exact mul_pos (div_pos one_pos hm_rpos) hD
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hTetIntPos Tk hDT x hx
        have hbs : tetBary0 Tk x + tetBary1 Tk x + tetBary2 Tk x + tetBary3 Tk x = 1 := by
          dsimp [tetBary0]; ring
        have hx_eq := hTetCramer Tk (ne_of_gt hDT) x
        have hx0 : x 0 = tetBary2 Tk x + tetBary3 Tk x := by
          conv_lhs => rw [hx_eq]
          simp [Tk, T_seg, O_u, fc1cMkSlabPt, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        let μ₁ := tetBary1 Tk x + tetBary2 Tk x * (1 - s₁) + tetBary3 Tk x * (1 - s₀)
        let μ₂ := tetBary2 Tk x * s₁ + tetBary3 Tk x * s₀
        have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; nlinarith
        have hμ₂_pos : 0 < μ₂ := by dsimp [μ₂]; nlinarith
        have hq : (x 1, x 2) = tetBary0 Tk x • p₀ + μ₁ • m_B + μ₂ • c_L := by
          have hTk_21 : Tk.1 = O_u := rfl
          have hTk_22 : Tk.2.1 = fc1cMkSlabPt 0 m_B := rfl
          have hTk_23 : Tk.2.2.1 = fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_L) := rfl
          have hTk_24 : Tk.2.2.2 = fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_L) := rfl
          conv_lhs => rw [hx_eq, hTk_21, hTk_22, hTk_23, hTk_24]
          dsimp only [μ₁, μ₂]
          ext <;> simp [O_u, fc1cMkSlabPt, BraidClosure.mkR3] <;> ring
        have hμ_sum : tetBary0 Tk x + μ₁ + μ₂ = 1 := by dsimp [μ₁, μ₂]; linarith
        have hInt : (x 1, x 2) ∈ interior (triHull2D S_L) := by
          rw [hSL_eq, hq]; exact hTriInt2D p₀ m_B c_L hD _ _ _ hb0 hμ₁_pos hμ₂_pos hμ_sum
        have hG : fc1cDualGauge p₀ Q (x 1, x 2) = μ₁ + μ₂ := by
          rw [hq]; exact hGauge (p₀, m_B, c_L) hSL_mem _ _ _ hb0.le hμ₁_pos.le hμ₂_pos.le hμ_sum
        have hw : w_L (x 1, x 2) = μ₂ := by
          dsimp [w_L]; rw [hq]; exact (hBary2D p₀ m_B c_L hD_ne _ _ _ hμ_sum).2
        have hmμ₂ : (m : ℝ) * μ₂ =
            tetBary2 Tk x * ((k.val + 1 : ℕ) : ℝ) + tetBary3 Tk x * (k.val : ℝ) := by
          dsimp [μ₂, s₀, s₁]; field_simp [hm_rne]
        have hkn1 : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; ring
        refine ⟨hInt, ?_, by linarith, ?_, ?_, ?_⟩
        · rw [hG]; dsimp [μ₁, μ₂]; linarith
        · rw [hw]; dsimp [μ₂]; nlinarith
        · rw [hw, hmμ₂, hx0, hkn1]; nlinarith
        · rw [hw, hmμ₂, hx0, hkn1]; nlinarith
      change (∀ T ∈ T_tri :: (List.finRange m).map T_seg, _) ∧ List.Pairwise R_disj (T_tri :: (List.finRange m).map T_seg)
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
      · intro T hT x hx
        rcases List.mem_cons.mp hT with rfl | hs
        · exact ⟨(hTri x hx).1, (hTri x hx).2.1⟩
        · rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
          exact ⟨(hSeg k x hx).1, (hSeg k x hx).2.1⟩
      · intro T' hT'
        rcases List.mem_map.mp hT' with ⟨k, _, rfl⟩
        dsimp only [R_disj]; rw [Set.disjoint_left]
        intro x hx1 hx2; linarith [(hTri x hx1).2.2, (hSeg k x hx2).2.2.2.1]
      · rw [List.pairwise_map]
        refine (List.nodup_finRange m).pairwise_of_forall_ne ?_
        intro k₁ _ k₂ _ hne
        dsimp only [R_disj]; rw [Set.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, ht_pos, _, hk1_lo, hk1_hi⟩ := hSeg k₁ x hx1
        obtain ⟨_, _, _, _, hk2_lo, hk2_hi⟩ := hSeg k₂ x hx2
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hle : ((k₁.val + 1 : ℕ) : ℝ) ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
          nlinarith
        · have hle : ((k₂.val + 1 : ℕ) : ℝ) ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
          nlinarith

    have hPairwiseCup : List.Pairwise R_disj cupTets := by
      rw [hCupTets_eq, List.pairwise_append]
      let hSecR : Fin Q.length → Fin (fc1cDualSectors p₀ Q).length := fun i =>
        ⟨2 * ((i.val + Q.length - 1) % Q.length) + 1, by
          have := Nat.mod_lt (i.val + Q.length - 1) hQ_pos; omega⟩
      let hSecL : Fin Q.length → Fin (fc1cDualSectors p₀ Q).length := fun i =>
        ⟨2 * i.val, by omega⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map, List.pairwise_iff_getElem]
        intro a b ha hb hab
        dsimp only [R_disj]; rw [Set.disjoint_left]
        intro x hxa hxb
        obtain ⟨_, hqa, _⟩ := hLidIntInv (lidTris2D[a]'ha) (List.getElem_mem _) x hxa
        obtain ⟨_, hqb, _⟩ := hLidIntInv (lidTris2D[b]'hb) (List.getElem_mem _) x hxb
        have hne : (⟨a, ha⟩ : Fin lidTris2D.length) ≠ ⟨b, hb⟩ := by
          intro heq; simp at heq; omega
        exact Set.disjoint_left.mp (hLidDisj ⟨a, ha⟩ ⟨b, hb⟩ hne) hqa hqb
      · rw [List.pairwise_flatMap]
        refine ⟨?_, ?_⟩
        · intro i _
          rw [List.pairwise_append]
          refine ⟨(hTetsRProps i).2, (hTetsLProps i).2, ?_⟩
          intro T₁ hT₁ T₂ hT₂
          dsimp only [R_disj]; rw [Set.disjoint_left]
          intro x hx1 hx2
          have hne_sec : hSecR i ≠ hSecL i := by
            intro h; have hv := congrArg Fin.val h; dsimp [hSecR, hSecL] at hv; omega
          exact Set.disjoint_left.mp (hSecDisj (hSecR i) (hSecL i) hne_sec)
            ((hTetsRProps i).1 T₁ hT₁ x hx1).1 ((hTetsLProps i).1 T₂ hT₂ x hx2).1
        · refine (List.nodup_finRange Q.length).pairwise_of_forall_ne ?_
          intro i₁ _ i₂ _ hi_ne T₁ hT₁ T₂ hT₂
          dsimp only [R_disj]; rw [Set.disjoint_left]
          intro x hx1 hx2
          have hPrevInj : (i₁.val + Q.length - 1) % Q.length ≠ (i₂.val + Q.length - 1) % Q.length := by
            intro hp_eq
            have h1 := hNextOfPrev i₁.val i₁.isLt
            have h2 := hNextOfPrev i₂.val i₂.isLt
            rw [hp_eq] at h1
            exact hi_ne (Fin.ext (h1.symm.trans h2))
          rcases List.mem_append.mp hT₁ with h1R | h1L <;> rcases List.mem_append.mp hT₂ with h2R | h2L
          · have hne : hSecR i₁ ≠ hSecR i₂ := by
              intro h; have hv := congrArg Fin.val h; dsimp [hSecR] at hv; omega
            exact Set.disjoint_left.mp (hSecDisj _ _ hne)
              ((hTetsRProps i₁).1 T₁ h1R x hx1).1 ((hTetsRProps i₂).1 T₂ h2R x hx2).1
          · have hne : hSecR i₁ ≠ hSecL i₂ := by
              intro h; have hv := congrArg Fin.val h; dsimp [hSecR, hSecL] at hv; omega
            exact Set.disjoint_left.mp (hSecDisj _ _ hne)
              ((hTetsRProps i₁).1 T₁ h1R x hx1).1 ((hTetsLProps i₂).1 T₂ h2L x hx2).1
          · have hne : hSecL i₁ ≠ hSecR i₂ := by
              intro h; have hv := congrArg Fin.val h; dsimp [hSecR, hSecL] at hv; omega
            exact Set.disjoint_left.mp (hSecDisj _ _ hne)
              ((hTetsLProps i₁).1 T₁ h1L x hx1).1 ((hTetsRProps i₂).1 T₂ h2R x hx2).1
          · have hne : hSecL i₁ ≠ hSecL i₂ := by
              intro h; have hv := congrArg Fin.val h; dsimp [hSecL] at hv
              exact hi_ne (Fin.ext (by omega))
            exact Set.disjoint_left.mp (hSecDisj _ _ hne)
              ((hTetsLProps i₁).1 T₁ h1L x hx1).1 ((hTetsLProps i₂).1 T₂ h2L x hx2).1
      · intro T₁ hT₁ T₂ hT₂
        rcases List.mem_map.mp hT₁ with ⟨d, hd, rfl⟩
        rcases List.mem_flatMap.mp hT₂ with ⟨i, _, hiT₂⟩
        dsimp only [R_disj]; rw [Set.disjoint_left]
        intro x hx1 hx2
        have hlt1 := (hLidIntInv d hd x hx1).2.2
        rcases List.mem_append.mp hiT₂ with h2R | h2L
        · linarith [((hTetsRProps i).1 T₂ h2R x hx2).2]
        · linarith [((hTetsLProps i).1 T₂ h2L x hx2).2]

    have hCupDisj : ∀ i j : Fin cupTets.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (cupTets[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell (cupTets[j.val]'j.isLt)))) := by
      intro i j hij
      have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hpw := List.pairwise_iff_getElem.mp hPairwiseCup
      rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hpw i.val j.val i.isLt j.isLt hlt
      · exact (hpw j.val i.val j.isLt i.isLt hgt).symm

    exact ⟨hCupDet, hCupDisj, hCupCover⟩

  have hRimLen : ∀ (i : Fin us.length),
      let v := us[i.val]'i.isLt
      let m := (wChainOf v).length
      let fR := fc1cEdgeRimSimps v_u (vMap v) (tChainOf v) (wChainOf v)
      fR.length = 2 * m + 1 ∧
      ((fR.take (m + 1)).reverse).length = m + 1 ∧
      (fR.drop m).length = m + 1 := by
    intro i v m fR
    obtain ⟨hm1, htC_len⟩ := hChainLen i
    have htC_pos : 0 < (tChainOf v).length := by dsimp [v]; omega
    have htC_ne : tChainOf v ≠ [] := List.ne_nil_of_length_pos htC_pos
    have hlast : (tChainOf v).getLast? = some ((tChainOf v).getLast htC_ne) :=
      List.getLast?_eq_some_getLast htC_ne
    have hfR_len : fR.length = 2 * m + 1 := by
      dsimp [fR, fc1cEdgeRimSimps]
      rw [hlast, List.length_append, hFlat2Len _ _ (fun _ => rfl), List.length_finRange]
      simp [m]
    exact ⟨hfR_len, by simp [hfR_len]; omega, by simp [hfR_len]; omega⟩

  
  
  
  obtain ⟨hCupCore, hCupWalls⟩ :
      (∀ i : Fin us.length, ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % us.length < Q.length,
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          let q := α₀ • p₀ + α₁ • (Q[i.val]'hiQ) + α₂ • (Q[(i.val + 1) % us.length]'hjQ)
          q ∈ fc1cDualStarSet p₀ Q →
          Ψ_cup (fc1cMkSlabPt 0 q) =
            α₀ • simpBarycenter n {v_u} +
            α₁ • simpBarycenter n {vMap (us[i.val]'i.isLt)} +
            α₂ • simpBarycenter n
              {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) ∧
      (∀ i : Fin us.length,
        let prev := (i.val + us.length - 1) % us.length
        let next := (i.val + 1) % us.length
        let v := us[i.val]'i.isLt
        let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let A := Q[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
        let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
        let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let fullRim := fc1cEdgeRimSimps v_u (vMap v) (tChainOf v) (wChainOf v)
        let m_cnt := (wChainOf v).length
        let rim_R := (fullRim.take (m_cnt + 1)).reverse
        let rim_L := fullRim.drop m_cnt
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_R)) =
            fc1cEvalWallHalf {v_u, vMap v} {v_u, vMap v, vMap y_R} rim_R τ s ∧
          Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_L)) =
            fc1cEvalWallHalf {v_u, vMap v} {v_u, vMap v, vMap y_L} rim_L τ s) := by
    clear hSecDisj hLidProps hLidDisj hLidCover hCupDet hCupDisj hCupCover
    clear hInnerR3 hCrossInner hDet3Alt12 hDet3Alt13 hDet3Cyc1 hDet3Cyc2
    clear hTetCramer hTetBaryUniq hTetCellIff hTetCombMem
    let k := us.length
    have hk_pos : 0 < k := by omega
    have hQ_pos : 0 < Q.length := by omega

    have hGetD_Q : ∀ (idx : ℕ) (h : idx < Q.length), Q.getD idx p₀ = Q[idx]'h := by
      intro idx h
      simp [List.getD, List.getElem?_eq_getElem h]

    have hNextOfPrevM : ∀ (m_len idx : ℕ), 2 ≤ m_len → idx < m_len →
        ((idx + m_len - 1) % m_len + 1) % m_len = idx := by
      intro m_len idx hm hlt
      by_cases hi0 : idx = 0
      · subst hi0
        have hm1 : (0 + m_len - 1) % m_len = m_len - 1 := by
          have hsub : 0 + m_len - 1 = m_len - 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
        rw [hm1]
        have hadd : m_len - 1 + 1 = m_len := by omega
        rw [hadd, Nat.mod_self]
      · have hm2 : (idx + m_len - 1) % m_len = idx - 1 := by
          have h1 : idx + m_len - 1 = (idx - 1) + m_len := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm2]
        have h2 : idx - 1 + 1 = idx := by omega
        rw [h2, Nat.mod_eq_of_lt hlt]

    have hPrevOfNextM : ∀ (m_len idx : ℕ), 2 ≤ m_len → idx < m_len →
        ((idx + 1) % m_len + m_len - 1) % m_len = idx := by
      intro m_len idx hm hlt
      by_cases hi1 : idx + 1 < m_len
      · rw [Nat.mod_eq_of_lt hi1]
        have hsum : idx + 1 + m_len - 1 = idx + m_len := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      · have heq : idx + 1 = m_len := by omega
        rw [heq, Nat.mod_self]
        have hsub : 0 + m_len - 1 = idx := by omega
        rw [hsub, Nat.mod_eq_of_lt hlt]

    have hCramer2D : ∀ (P₀ P₁ P₂ q : ℝ × ℝ), det2D (P₁ - P₀) (P₂ - P₀) ≠ 0 →
        let D := det2D (P₁ - P₀) (P₂ - P₀)
        let u₁ := det2D (q - P₀) (P₂ - P₀) / D
        let u₂ := det2D (P₁ - P₀) (q - P₀) / D
        q = (1 - u₁ - u₂) • P₀ + u₁ • P₁ + u₂ • P₂ := by
      intro P₀ P₁ P₂ q hD D u₁ u₂
      have hD' : D ≠ 0 := hD
      have hc2 : ∀ u v a b c : ℝ,
          ((1 - u / D - v / D) * a + u / D * b + v / D * c) * D =
            (D - u - v) * a + u * b + v * c := by
        intro u v a b c; field_simp [hD']
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        dsimp only [u₁, u₂]
        refine mul_right_cancel₀ hD' ?_
        rw [hc2]; dsimp [D, det2D]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        dsimp only [u₁, u₂]
        refine mul_right_cancel₀ hD' ?_
        rw [hc2]; dsimp [D, det2D]; ring

    have hBaryUniq2D : ∀ (P₀ P₁ P₂ : ℝ × ℝ), det2D (P₁ - P₀) (P₂ - P₀) ≠ 0 →
        ∀ (α₀ α₁ α₂ β₀ β₁ β₂ : ℝ),
          α₀ + α₁ + α₂ = 1 → β₀ + β₁ + β₂ = 1 →
          α₀ • P₀ + α₁ • P₁ + α₂ • P₂ = β₀ • P₀ + β₁ • P₁ + β₂ • P₂ →
          α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
      intro P₀ P₁ P₂ hD α₀ α₁ α₂ β₀ β₁ β₂ hαs hβs heq
      let D := det2D (P₁ - P₀) (P₂ - P₀)
      have hBary12 : ∀ (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
          let p := c₀ • P₀ + c₁ • P₁ + c₂ • P₂
          det2D (p - P₀) (P₂ - P₀) / D = c₁ ∧ det2D (P₁ - P₀) (p - P₀) / D = c₂ := by
        intro c₀ c₁ c₂ hcs p
        have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
        exact ⟨(div_eq_iff hD).mpr (by dsimp [p, D, det2D]; rw [hc₀]; ring),
               (div_eq_iff hD).mpr (by dsimp [p, D, det2D]; rw [hc₀]; ring)⟩
      obtain ⟨ha1, ha2⟩ := hBary12 α₀ α₁ α₂ hαs
      obtain ⟨hb1, hb2⟩ := hBary12 β₀ β₁ β₂ hβs
      have he1 : α₁ = β₁ := by rw [← ha1, heq, hb1]
      have he2 : α₂ = β₂ := by rw [← ha2, heq, hb2]
      exact ⟨by linarith, he1, he2⟩

    have hS_len : (fc1cDualSectors p₀ Q).length = 2 * us.length := by
      dsimp [fc1cDualSectors]
      rw [hFlat2Len _ _ (fun _ => by simp), List.length_finRange, hlen]

    have hS_get : ∀ (i : ℕ) (hi : i < us.length),
        let hiQ : i < Q.length := Nat.lt_of_lt_of_eq hi hlen.symm
        let hnQ : (i + 1) % us.length < Q.length := Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm
        let B := Q[i]'hiQ
        let C := Q[(i + 1) % us.length]'hnQ
        let m₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c  := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m₂ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
        (fc1cDualSectors p₀ Q)[2 * i]'(by omega) = (p₀, m₁, c) ∧
        (fc1cDualSectors p₀ Q)[2 * i + 1]'(by omega) = (p₀, c, m₂) := by
      intro i hi hiQ hnQ B C m₁ c m₂
      let g_sec : Fin Q.length → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun idx =>
        let B' := Q[idx.val]'idx.isLt
        let C' := Q[(idx.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        [(p₀, (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B',
              (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B' + (1 / 3 : ℝ) • C'),
         (p₀, (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B' + (1 / 3 : ℝ) • C',
              (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C')]
      obtain ⟨h0, h1⟩ := hFlat2Get? (List.finRange Q.length) g_sec (fun _ => rfl) i (by simp [hiQ])
      change (fc1cDualSectors p₀ Q)[2 * i]? = _ at h0
      change (fc1cDualSectors p₀ Q)[2 * i + 1]? = _ at h1
      rw [List.getElem?_eq_getElem (by omega)] at h0 h1
      simp only [List.getElem_finRange, Fin.val_cast, g_sec] at h0 h1
      have hC_eq : Q[(i + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) = C := by
        dsimp [C]; congr 1; rw [hlen]
      rw [hC_eq] at h0 h1
      exact ⟨Option.some.inj h0, Option.some.inj h1⟩

    have hS_getR : ∀ (i : ℕ) (hi : i < us.length),
        let prev := (i + us.length - 1) % us.length
        let hpQ : prev < Q.length := Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm
        let hiQ : i < Q.length := Nat.lt_of_lt_of_eq hi hlen.symm
        let A := Q[prev]'hpQ
        let B := Q[i]'hiQ
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        (fc1cDualSectors p₀ Q)[2 * prev + 1]'(by have := Nat.mod_lt (i + us.length - 1) hk_pos; omega) =
          (p₀, c_R, m_B) := by
      intro i hi prev hpQ hiQ A B c_R m_B
      have hp_lt : prev < us.length := Nat.mod_lt _ hk_pos
      have h1 := (hS_get prev hp_lt).2
      rw [h1]
      have hnp : (prev + 1) % us.length = i := hNextOfPrevM us.length i (by omega) hi
      have hB_eq : Q[(prev + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm) = B := by
        dsimp [B]; congr 1
      rw [hB_eq]

    have hGaugeP0 : fc1cDualGauge p₀ Q p₀ = 0 := by
      have hS0 : (fc1cDualSectors p₀ Q)[0]'(by omega) ∈ fc1cDualSectors p₀ Q := List.getElem_mem _
      have h := hGauge _ hS0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simpa using h

    have hRimElem : ∀ (i : Fin us.length),
        let v := us[i.val]'i.isLt
        let tC := tChainOf v
        let wC := wChainOf v
        let m := wC.length
        let fR := fc1cEdgeRimSimps v_u (vMap v) tC wC
        let rimR := (fR.take (m + 1)).reverse
        let rimL := fR.drop m
        (∀ (j : ℕ) (hj : j ≤ m),
          rimR[j]'(by have hL : rimR.length = m + 1 := (hRimLen i).2.1; omega) =
            fR[m - j]'(by have hL : fR.length = 2 * m + 1 := (hRimLen i).1; omega)) ∧
        (∀ (j : ℕ) (hj : j ≤ m),
          rimL[j]'(by have hL : rimL.length = m + 1 := (hRimLen i).2.2; omega) =
            fR[m + j]'(by have hL : fR.length = 2 * m + 1 := (hRimLen i).1; omega)) ∧
        fR[0]'(by have := (hChainLen i).1; have hL : fR.length = 2 * m + 1 := (hRimLen i).1; omega) =
          zhTetFinset (tC[0]'(by have h1 : 1 ≤ m := (hChainLen i).1; have h2 : m + 1 = tC.length := (hChainLen i).2; omega)) ∧
        fR[2 * m]'(by have hL : fR.length = 2 * m + 1 := (hRimLen i).1; omega) =
          zhTetFinset (tC[tC.length - 1]'(by have h1 : 1 ≤ m := (hChainLen i).1; have h2 : m + 1 = tC.length := (hChainLen i).2; omega)) := by
      intro i v tC wC m fR rimR rimL
      obtain ⟨hm1, htC_len⟩ := hChainLen i
      have hm1' : 1 ≤ m := hm1
      have htC_len' : m + 1 = tC.length := htC_len
      have hfR_len : fR.length = 2 * m + 1 := (hRimLen i).1
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        dsimp only [rimR]
        rw [List.getElem_reverse, List.getElem_take]
        congr 1
        simp [hfR_len]; omega
      · intro j hj
        dsimp only [rimL]
        rw [List.getElem_drop]
      · let g_rim : Fin m → List (Finset (Fin n)) := fun r =>
          [zhTetFinset (tC.getD r.val (v_u, v_u, v_u, v_u)), {v_u, vMap v, wC[r.val]'r.isLt}]
        have hflat_len : ((List.finRange m).flatMap g_rim).length = 2 * m := by
          rw [hFlat2Len _ _ (fun _ => rfl), List.length_finRange]
        have h0? : fR[0]? = some (zhTetFinset (tC[0]'(by omega))) := by
          dsimp [fR, fc1cEdgeRimSimps]
          rw [List.getElem?_append_left (by change 0 < ((List.finRange m).flatMap g_rim).length; omega)]
          have hg0 := (hFlat2Get? (List.finRange m) g_rim (fun _ => rfl) 0 (by simp; omega)).1
          change ((List.finRange m).flatMap g_rim)[0]? = _ at hg0
          rw [hg0]
          simp [g_rim, List.getD, List.getElem?_eq_getElem (show 0 < tC.length by omega)]
        rw [List.getElem?_eq_getElem (by omega)] at h0?
        exact Option.some.inj h0?
      · have htC_ne : tC ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast : tC.getLast? = some (tC[tC.length - 1]'(by omega)) := by
          rw [List.getLast?_eq_some_getLast htC_ne, List.getLast_eq_getElem htC_ne]
        let g_rim : Fin m → List (Finset (Fin n)) := fun r =>
          [zhTetFinset (tC.getD r.val (v_u, v_u, v_u, v_u)), {v_u, vMap v, wC[r.val]'r.isLt}]
        have hflat_len : ((List.finRange m).flatMap g_rim).length = 2 * m := by
          rw [hFlat2Len _ _ (fun _ => rfl), List.length_finRange]
        have h2m? : fR[2 * m]? = some (zhTetFinset (tC[tC.length - 1]'(by omega))) := by
          dsimp [fR, fc1cEdgeRimSimps]
          rw [hlast]
          change ((List.finRange m).flatMap g_rim ++ [zhTetFinset (tC[tC.length - 1]'(by omega))])[2 * m]? = _
          rw [List.getElem?_append_right (by omega), hflat_len, Nat.sub_self]
          rfl
        rw [List.getElem?_eq_getElem (by omega)] at h2m?
        exact Option.some.inj h2m?

    have hInterpZero : ∀ (pts : List (Fin n → ℝ)) (h2 : 2 ≤ pts.length),
        fc1cInterpChain pts 0 = pts[0]'(by omega) := by
      intro pts h2
      unfold fc1cInterpChain
      split_ifs with h_le
      · omega
      · have hs : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)) = 0 := by
          rw [mul_zero, min_eq_right (Nat.cast_nonneg _), max_self]
        generalize h_s : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)) = s_val
        rw [hs] at h_s
        subst h_s
        simp

    have hInterpDecomp : ∀ (pts : List (Fin n → ℝ)) (m : ℕ),
        1 ≤ m → ∀ (hplen : pts.length = m + 1), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∃ (k_idx : ℕ) (hk_lt : k_idx < m) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 ∧
          s = ((k_idx : ℝ) + α) / (m : ℝ) ∧
          fc1cInterpChain pts s =
            (1 - α) • (pts[k_idx]'(by omega)) + α • (pts[k_idx + 1]'(by omega)) := by
      intro pts m hm1 hplen s hs
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_rne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
      let n_ch : ℕ := pts.length - 1
      have hn_eq : n_ch = m := by dsimp [n_ch]; omega
      let s_ch : ℝ := max 0 (min (n_ch : ℝ) ((n_ch : ℝ) * s))
      let k_idx : ℕ := min (n_ch - 1) (Int.floor s_ch).toNat
      let α : ℝ := s_ch - (k_idx : ℝ)
      have hsch_eq : s_ch = (m : ℝ) * s := by
        dsimp [s_ch]
        rw [hn_eq, min_eq_right (mul_le_of_le_one_right (Nat.cast_nonneg m) hs.2),
          max_eq_right (mul_nonneg (Nat.cast_nonneg m) hs.1)]
      have hk_lt : k_idx < m := by
        have : k_idx ≤ n_ch - 1 := Nat.min_le_left _ _
        omega
      have hs_rec : s = ((k_idx : ℝ) + α) / (m : ℝ) := by
        dsimp [α]; rw [hsch_eq]; field_simp [hm_rne]; ring
      have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := by
        by_cases hs_lt1 : s < 1
        · have h_lt_m : s_ch < ((m : ℤ) : ℝ) := by
            rw [hsch_eq, Int.cast_natCast]
            simpa using mul_lt_mul_of_pos_left hs_lt1 hm_rpos
          have h_nonneg : 0 ≤ s_ch := by
            rw [hsch_eq]; exact mul_nonneg (Nat.cast_nonneg m) hs.1
          let z := Int.floor s_ch
          have hz0 : 0 ≤ z := Int.floor_nonneg.mpr h_nonneg
          have hzm : z < (m : ℤ) := Int.floor_lt.mpr h_lt_m
          have htonat_lt : z.toNat ≤ m - 1 := by omega
          have hk_eq : k_idx = z.toNat := by
            dsimp [k_idx, z]; rw [hn_eq]; exact Nat.min_eq_right htonat_lt
          have hk_cast : (k_idx : ℝ) = (z : ℝ) := by
            rw [hk_eq]
            exact_mod_cast Int.toNat_of_nonneg hz0
          have hfl_le : (z : ℝ) ≤ s_ch := Int.floor_le s_ch
          have hfl_lt : s_ch < (z : ℝ) + 1 := Int.lt_floor_add_one s_ch
          refine ⟨?_, ?_⟩ <;> { dsimp [α]; rw [hk_cast]; linarith }
        · have hs1 : s = 1 := le_antisymm hs.2 (le_of_not_gt hs_lt1)
          have hsch_m : s_ch = ((m : ℤ) : ℝ) := by
            rw [hsch_eq, hs1, mul_one, Int.cast_natCast]
          have hfl_m : Int.floor s_ch = (m : ℤ) := by rw [hsch_m, Int.floor_intCast]
          have hk_eq : k_idx = m - 1 := by
            dsimp [k_idx]; rw [hn_eq, hfl_m]; simp
          have hα1 : α = 1 := by
            dsimp [α]; rw [hsch_eq, hs1, mul_one, hk_eq, Nat.cast_sub hm1]; push_cast; ring
          rw [hα1]; exact ⟨zero_le_one, le_refl 1⟩
      have hinterp : fc1cInterpChain pts s =
          (1 - α) • (pts[k_idx]'(by omega)) + α • (pts[k_idx + 1]'(by omega)) := by
        unfold fc1cInterpChain
        split_ifs with h_le
        · omega
        · rfl
      exact ⟨k_idx, hk_lt, α, hα_icc, hs_rec, hinterp⟩

    let items := fc1cwWallItems v_u p₀ vMap us Q tChainOf wChainOf
    have hItems_len : (fc1cwWallItems v_u p₀ vMap us Q tChainOf wChainOf).length = 2 * us.length := by
      dsimp [fc1cwWallItems]
      rw [hFlat2Len _ _ (fun _ => rfl), List.length_finRange]

    have hItems_get : ∀ (i : Fin us.length),
        let prev := (i.val + us.length - 1) % us.length
        let next := (i.val + 1) % us.length
        let v := us[i.val]'i.isLt
        let y_R := us[prev]'(Nat.mod_lt _ hk_pos)
        let y_L := us[next]'(Nat.mod_lt _ hk_pos)
        let A := Q[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm)
        let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
        let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm)
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let fullRim := fc1cEdgeRimSimps v_u (vMap v) (tChainOf v) (wChainOf v)
        let m_cnt := (wChainOf v).length
        let rim_R := (fullRim.take (m_cnt + 1)).reverse
        let rim_L := fullRim.drop m_cnt
        items[2 * i.val]'(by dsimp [items]; omega) =
          (c_R, m_B, true, {v_u, vMap v}, {v_u, vMap v, vMap y_R}, rim_R) ∧
        items[2 * i.val + 1]'(by dsimp [items]; omega) =
          (m_B, c_L, false, {v_u, vMap v}, {v_u, vMap v, vMap y_L}, rim_L) := by
      intro i prev next v y_R y_L A B C c_R m_B c_L fullRim m_cnt rim_R rim_L
      let g_it : Fin us.length → List (FC1CWWallItem n) := fun idx =>
        let k' := us.length
        let prev' := (idx.val + k' - 1) % k'
        let next' := (idx.val + 1) % k'
        let v' := us[idx.val]'idx.isLt
        let y_R' := us[prev']'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        let y_L' := us[next']'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        let A' := Q.getD prev' p₀
        let B' := Q.getD idx.val p₀
        let C' := Q.getD next' p₀
        let c_R' := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A' + (1 / 3 : ℝ) • B'
        let m_B' := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B'
        let c_L' := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B' + (1 / 3 : ℝ) • C'
        let fullRim' := fc1cEdgeRimSimps v_u (vMap v') (tChainOf v') (wChainOf v')
        let m_cnt' := (wChainOf v').length
        let rim_R' := (fullRim'.take (m_cnt' + 1)).reverse
        let rim_L' := fullRim'.drop m_cnt'
        [(c_R', m_B', true, {v_u, vMap v'}, {v_u, vMap v', vMap y_R'}, rim_R'),
         (m_B', c_L', false, {v_u, vMap v'}, {v_u, vMap v', vMap y_L'}, rim_L')]
      obtain ⟨h0, h1⟩ := hFlat2Get? (List.finRange us.length) g_it (fun _ => rfl) i.val (by simp)
      change items[2 * i.val]? = _ at h0
      change items[2 * i.val + 1]? = _ at h1
      rw [List.getElem?_eq_getElem (by dsimp [items]; omega)] at h0 h1
      simp only [List.getElem_finRange, Fin.val_cast, g_it] at h0 h1
      have hA : Q.getD prev p₀ = A := hGetD_Q prev _
      have hB : Q.getD i.val p₀ = B := hGetD_Q i.val _
      have hC : Q.getD next p₀ = C := hGetD_Q next _
      change some (items[2 * i.val]'(by dsimp [items]; omega)) = _ at h0
      change some (items[2 * i.val + 1]'(by dsimp [items]; omega)) = _ at h1
      rw [hA, hB] at h0
      rw [hB, hC] at h1
      exact ⟨Option.some.inj h0, Option.some.inj h1⟩

    let σ_sec : ℕ → ℕ := fun idx => (idx + 2 * us.length - 1) % (2 * us.length)
    have hSigma_lt : ∀ idx, σ_sec idx < 2 * us.length := fun idx => Nat.mod_lt _ (by omega)
    have hSigma_inv : ∀ idx < 2 * us.length, (σ_sec idx + 1) % (2 * us.length) = idx :=
      fun idx hlt => hNextOfPrevM (2 * us.length) idx (by omega) hlt

    have hItemSector : ∀ (idx : ℕ) (hidx : idx < 2 * us.length),
        (p₀, (items[idx]'(by dsimp [items]; omega)).1, (items[idx]'(by dsimp [items]; omega)).2.1) =
          (fc1cDualSectors p₀ Q)[σ_sec idx]'(by have := hSigma_lt idx; omega) := by
      intro idx hidx
      let j : Fin us.length := ⟨idx / 2, by omega⟩
      by_cases hpar : idx % 2 = 0
      · have hidx_eq : idx = 2 * j.val := by dsimp [j]; omega
        have hsig_eq : σ_sec idx = 2 * ((j.val + us.length - 1) % us.length) + 1 := by
          dsimp [σ_sec]
          rw [hidx_eq]
          by_cases hj0 : j.val = 0
          · rw [hj0]
            have h1 : (0 + us.length - 1) % us.length = us.length - 1 := by
              have : 0 + us.length - 1 = us.length - 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have h2 : (2 * 0 + 2 * us.length - 1) % (2 * us.length) = 2 * us.length - 1 := by
              have : 2 * 0 + 2 * us.length - 1 = 2 * us.length - 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [h1, h2]; omega
          · have h1 : (j.val + us.length - 1) % us.length = j.val - 1 := by
              have : j.val + us.length - 1 = (j.val - 1) + us.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : (2 * j.val + 2 * us.length - 1) % (2 * us.length) = 2 * j.val - 1 := by
              have : 2 * j.val + 2 * us.length - 1 = (2 * j.val - 1) + 2 * us.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, h2]; omega
        have hit_eq : items[idx]'(by dsimp [items]; omega) =
            items[2 * j.val]'(by dsimp [items]; omega) := by congr 1
        have hsec_eq : (fc1cDualSectors p₀ Q)[σ_sec idx]'(by have := hSigma_lt idx; omega) =
            (fc1cDualSectors p₀ Q)[2 * ((j.val + us.length - 1) % us.length) + 1]'(by
              have := Nat.mod_lt (j.val + us.length - 1) (show 0 < us.length by omega); omega) := by
          congr 1
        rw [hit_eq, (hItems_get j).1, hsec_eq, hS_getR j.val j.isLt]
      · have hidx_eq : idx = 2 * j.val + 1 := by dsimp [j]; omega
        have hsig_eq : σ_sec idx = 2 * j.val := by
          dsimp [σ_sec]
          rw [hidx_eq]
          have : 2 * j.val + 1 + 2 * us.length - 1 = 2 * j.val + 2 * us.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hit_eq : items[idx]'(by dsimp [items]; omega) =
            items[2 * j.val + 1]'(by dsimp [items]; omega) := by congr 1
        have hsec_eq : (fc1cDualSectors p₀ Q)[σ_sec idx]'(by have := hSigma_lt idx; omega) =
            (fc1cDualSectors p₀ Q)[2 * j.val]'(by omega) := by congr 1
        rw [hit_eq, (hItems_get j).2, hsec_eq, (hS_get j.val j.isLt).1]

    have hAdjItemAgree : ∀ (idx : ℕ) (hidx : idx < 2 * us.length) (τ : ℝ),
        0 ≤ τ → τ < 1 →
        let q_end := (items[idx]'(by dsimp [items]; omega)).2.1
        fc1cwEvalItem p₀ (items[idx]'(by dsimp [items]; omega)) τ q_end =
          fc1cwEvalItem p₀ (items[(idx + 1) % (2 * us.length)]'(by
            dsimp [items]; have := Nat.mod_lt (idx + 1) (show 0 < 2 * us.length by omega); omega)) τ q_end := by
      intro idx hidx τ hτ0 hτ1 q_end
      let j : Fin us.length := ⟨idx / 2, by omega⟩
      by_cases hpar : idx % 2 = 0
      · have hidx_eq : idx = 2 * j.val := by dsimp [j]; omega
        have hnext_eq : (idx + 1) % (2 * us.length) = 2 * j.val + 1 := by
          rw [hidx_eq, Nat.mod_eq_of_lt (by omega)]
        have hit0 : items[idx]'(by dsimp [items]; omega) =
            items[2 * j.val]'(by dsimp [items]; omega) := by congr 1
        have hit1 : items[(idx + 1) % (2 * us.length)]'(by
            dsimp [items]; have := Nat.mod_lt (idx + 1) (show 0 < 2 * us.length by omega); omega) =
            items[2 * j.val + 1]'(by dsimp [items]; omega) := by congr 1
        have hq_eq : q_end = (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) •
            (Q[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)) := by
          dsimp [q_end]; rw [hit0, (hItems_get j).1]
        rw [hit0, hit1, hq_eq, (hItems_get j).1, (hItems_get j).2]
        unfold fc1cwEvalItem
        have hdet0 : ∀ u : ℝ × ℝ, det2D u u = 0 := fun u => by dsimp [det2D]; ring
        simp only [ite_true, Bool.false_eq_true, ite_false, hdet0, zero_div]
        unfold fc1cEvalWallHalf
        by_cases hmax : max τ (0 : ℝ) ≤ 0
        · rw [if_pos hmax, if_pos hmax]
        · rw [if_neg hmax, if_neg hmax, if_pos hτ0, if_pos hτ0]
          congr 2
          let v := us[j.val]'j.isLt
          let m := (wChainOf v).length
          let fR := fc1cEdgeRimSimps v_u (vMap v) (tChainOf v) (wChainOf v)
          let rimR := (fR.take (m + 1)).reverse
          let rimL := fR.drop m
          have hm1 : 1 ≤ m := (hChainLen j).1
          have hlen_rR : rimR.length = m + 1 := (hRimLen j).2.1
          have hlen_rL : rimL.length = m + 1 := (hRimLen j).2.2
          have hrR_len : (rimR.map (simpBarycenter n)).length = m + 1 := by
            rw [List.length_map, hlen_rR]
          have hrL_len : (rimL.map (simpBarycenter n)).length = m + 1 := by
            rw [List.length_map, hlen_rL]
          rw [zero_div, hInterpZero (rimR.map (simpBarycenter n)) (by omega),
            hInterpZero (rimL.map (simpBarycenter n)) (by omega)]
          simp only [List.getElem_map]
          have heR := (hRimElem j).1 0 (Nat.zero_le m)
          have heL := (hRimElem j).2.1 0 (Nat.zero_le m)
          change simpBarycenter n (rimR[0]'(by omega)) =
                 simpBarycenter n (rimL[0]'(by omega))
          rw [heR, heL]
          simp
      · have hidx_eq : idx = 2 * j.val + 1 := by dsimp [j]; omega
        let jn : Fin us.length := ⟨(j.val + 1) % us.length, Nat.mod_lt _ hk_pos⟩
        have hnext_eq : (idx + 1) % (2 * us.length) = 2 * jn.val := by
          rw [hidx_eq]; dsimp [jn]
          by_cases hj1 : j.val + 1 < us.length
          · rw [Nat.mod_eq_of_lt hj1]
            have : 2 * j.val + 1 + 1 = 2 * (j.val + 1) := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · have heq_u : j.val + 1 = us.length := by omega
            have h2eq : 2 * j.val + 1 + 1 = 2 * us.length := by omega
            rw [heq_u, Nat.mod_self, h2eq, Nat.mod_self, Nat.mul_zero]
        have hit0 : items[idx]'(by dsimp [items]; omega) =
            items[2 * j.val + 1]'(by dsimp [items]; omega) := by congr 1
        have hit1 : items[(idx + 1) % (2 * us.length)]'(by
            dsimp [items]; have := Nat.mod_lt (idx + 1) (show 0 < 2 * us.length by omega); omega) =
            items[2 * jn.val]'(by dsimp [items]; omega) := by congr 1
        have hprev_jn : (jn.val + us.length - 1) % us.length = j.val :=
          hPrevOfNextM us.length j.val (by omega) j.isLt
        let B_j := Q[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
        let C_j := Q[jn.val]'(Nat.lt_of_lt_of_eq jn.isLt hlen.symm)
        let m_Bj := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B_j
        let c_Lj := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_j + (1 / 3 : ℝ) • C_j
        let m_Bjn := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C_j
        have hA_jn : Q[(jn.val + us.length - 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm) = B_j := by
          dsimp [B_j]; congr 1
        have hyR_jn : us[(jn.val + us.length - 1) % us.length]'(Nat.mod_lt _ hk_pos) = us[j.val]'j.isLt := by
          congr 1
        have hq_eq : q_end = c_Lj := by
          dsimp [q_end, c_Lj, B_j, C_j, jn]; rw [hit0, (hItems_get j).2]
        have hDL : 0 < det2D (m_Bj - p₀) (c_Lj - p₀) := by
          have hmem : (p₀, m_Bj, c_Lj) ∈ fc1cDualSectors p₀ Q := by
            rw [← (hS_get j.val j.isLt).1]; exact List.getElem_mem _
          exact hSecDet _ hmem
        have hDR : 0 < det2D (c_Lj - p₀) (m_Bjn - p₀) := by
          have hmem : (p₀, c_Lj, m_Bjn) ∈ fc1cDualSectors p₀ Q := by
            rw [← (hS_get j.val j.isLt).2]; exact List.getElem_mem _
          exact hSecDet _ hmem
        let v_j := us[j.val]'j.isLt
        let m_j := (wChainOf v_j).length
        let fR_j := fc1cEdgeRimSimps v_u (vMap v_j) (tChainOf v_j) (wChainOf v_j)
        let rimL_j := fR_j.drop m_j
        let v_jn := us[jn.val]'jn.isLt
        let m_jn := (wChainOf v_jn).length
        let fR_jn := fc1cEdgeRimSimps v_u (vMap v_jn) (tChainOf v_jn) (wChainOf v_jn)
        let rimR_jn := (fR_jn.take (m_jn + 1)).reverse
        have hftri_eq : ({v_u, vMap v_j, vMap v_jn} : Finset (Fin n)) =
            {v_u, vMap v_jn, vMap v_j} :=
          congrArg (insert v_u) (Finset.pair_comm (vMap v_j) (vMap v_jn))
        have hlast_eq : rimL_j.getLastD {v_u, vMap v_j, vMap v_jn} =
            rimR_jn.getLastD {v_u, vMap v_jn, vMap v_j} := by
          have hm_j1 : 1 ≤ m_j := (hChainLen j).1
          have hm_jn1 : 1 ≤ m_jn := (hChainLen jn).1
          have hlenL_j : rimL_j.length = m_j + 1 := (hRimLen j).2.2
          have hlenR_jn : rimR_jn.length = m_jn + 1 := (hRimLen jn).2.1
          rw [hLastD rimL_j _ (by omega), hLastD rimR_jn _ (by omega)]
          have hidxL : rimL_j[rimL_j.length - 1]'(by omega) = rimL_j[m_j]'(by omega) := by
            congr 1; omega
          have hidxR : rimR_jn[rimR_jn.length - 1]'(by omega) = rimR_jn[m_jn]'(by omega) := by
            congr 1; omega
          rw [hidxL, hidxR, (hRimElem j).2.1 m_j (le_refl m_j), (hRimElem jn).1 m_jn (le_refl m_jn)]
          have hlen_fRj : fR_j.length = 2 * m_j + 1 := (hRimLen j).1
          have hlen_fRjn : fR_jn.length = 2 * m_jn + 1 := (hRimLen jn).1
          have h2mj : fR_j[m_j + m_j]'(by omega) = fR_j[2 * m_j]'(by omega) := by congr 1; omega
          have h0jn : fR_jn[m_jn - m_jn]'(by omega) = fR_jn[0]'(by omega) := by congr 1; omega
          rw [h2mj, h0jn, (hRimElem j).2.2.2, (hRimElem jn).2.2.1]
          exact hCornerTet j _ _
        rw [hit0, hit1, hq_eq, (hItems_get j).2, (hItems_get jn).1]
        rw [hA_jn, hyR_jn]
        change fc1cwEvalItem p₀ (m_Bj, c_Lj, false, {v_u, vMap v_j},
            {v_u, vMap v_j, vMap v_jn}, rimL_j) τ c_Lj =
          fc1cwEvalItem p₀ (c_Lj, m_Bjn, true, {v_u, vMap v_jn},
            {v_u, vMap v_jn, vMap v_j}, rimR_jn) τ c_Lj
        unfold fc1cwEvalItem
        simp only [Bool.false_eq_true, ite_false, ite_true,
          div_self (ne_of_gt hDL), div_self (ne_of_gt hDR)]
        unfold fc1cEvalWallHalf
        have hmax_not : ¬ max τ (1 : ℝ) ≤ 0 := by
          have : (1 : ℝ) ≤ max τ 1 := le_max_right _ _
          linarith
        have hnot_le : ¬ (1 : ℝ) ≤ τ := not_le_of_gt hτ1
        rw [if_neg hmax_not, if_neg hmax_not, if_neg hnot_le, if_neg hnot_le]
        simp only [sub_self, zero_smul, zero_add]
        rw [hlast_eq, hftri_eq]

    have hSecNext21 : ∀ (a : ℕ) (ha : a < 2 * us.length),
        ((fc1cDualSectors p₀ Q)[a]'(by omega)).2.2 =
          ((fc1cDualSectors p₀ Q)[(a + 1) % (2 * us.length)]'(by
            have := Nat.mod_lt (a + 1) (show 0 < 2 * us.length by omega); omega)).2.1 := by
      intro a ha
      let j : ℕ := a / 2
      have hj : j < us.length := by omega
      by_cases hpar : a % 2 = 0
      · have ha_eq : a = 2 * j := by omega
        have ha1_eq : (a + 1) % (2 * us.length) = 2 * j + 1 := by
          rw [ha_eq, Nat.mod_eq_of_lt (by omega)]
        have hs0 : (fc1cDualSectors p₀ Q)[a]'(by omega) =
            (fc1cDualSectors p₀ Q)[2 * j]'(by omega) := by congr 1
        have hs1 : (fc1cDualSectors p₀ Q)[(a + 1) % (2 * us.length)]'(by
            have := Nat.mod_lt (a + 1) (show 0 < 2 * us.length by omega); omega) =
            (fc1cDualSectors p₀ Q)[2 * j + 1]'(by omega) := by congr 1
        rw [hs0, hs1, (hS_get j hj).1, (hS_get j hj).2]
      · have ha_eq : a = 2 * j + 1 := by omega
        let jn := (j + 1) % us.length
        have hjn : jn < us.length := Nat.mod_lt _ hk_pos
        have ha1_eq : (a + 1) % (2 * us.length) = 2 * jn := by
          rw [ha_eq]; dsimp [jn]
          by_cases hj1 : j + 1 < us.length
          · rw [Nat.mod_eq_of_lt hj1]
            have : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · have heq_u : j + 1 = us.length := by omega
            have h2eq : 2 * j + 1 + 1 = 2 * us.length := by omega
            rw [heq_u, Nat.mod_self, h2eq, Nat.mod_self, Nat.mul_zero]
        have hs0 : (fc1cDualSectors p₀ Q)[a]'(by omega) =
            (fc1cDualSectors p₀ Q)[2 * j + 1]'(by omega) := by congr 1
        have hs1 : (fc1cDualSectors p₀ Q)[(a + 1) % (2 * us.length)]'(by
            have := Nat.mod_lt (a + 1) (show 0 < 2 * us.length by omega); omega) =
            (fc1cDualSectors p₀ Q)[2 * jn]'(by omega) := by congr 1
        rw [hs0, hs1, (hS_get j hj).2, (hS_get jn hjn).1]

    let W_pred : FC1CWWallItem n → (ℝ × ℝ) → Prop := fun it q =>
      0 ≤ det2D (q - p₀) (it.2.1 - p₀) ∧ 0 ≤ det2D (it.1 - p₀) (q - p₀)

    have hWallAuxEq : ∀ (L : List (FC1CWWallItem n)) (τ : ℝ) (q : ℝ × ℝ) (V : Fin n → ℝ),
        (∃ it₀ ∈ L, W_pred it₀ q ∧ fc1cwEvalItem p₀ it₀ τ q = V) →
        (∀ it ∈ L, W_pred it q → fc1cwEvalItem p₀ it τ q = V) →
        fc1cwWallEvalAux v_u p₀ τ q L = V := by
      intro L τ q V
      induction L with
      | nil =>
        rintro ⟨_, hmem, _⟩ _
        simp at hmem
      | cons it tl ih =>
        intro hEx hAll
        cases tl with
        | nil =>
          rcases hEx with ⟨it₀, hmem, _, hev⟩
          simp only [List.mem_singleton] at hmem
          subst hmem
          exact hev
        | cons it₂ tl' =>
          unfold fc1cwWallEvalAux
          by_cases hw : W_pred it q
          · rw [if_pos hw]
            exact hAll it (List.mem_cons_self ..) hw
          · rw [if_neg hw]
            refine ih ?_ (fun it' hmem' hw' => hAll it' (List.mem_cons_of_mem it hmem') hw')
            rcases hEx with ⟨it₀, hmem₀, hw₀, hev₀⟩
            rcases List.mem_cons.mp hmem₀ with rfl | htl
            · exact absurd hw₀ hw
            · exact ⟨it₀, htl, hw₀, hev₀⟩

    have hWallEvalRim : ∀ (a : ℕ) (ha : a < 2 * us.length) (w₁ w₂ : ℝ),
        0 ≤ w₁ → 0 ≤ w₂ → w₁ + w₂ = 1 →
        ∀ (τ : ℝ), 0 ≤ τ → τ < 1 →
        let it_a := items[a]'(by dsimp [items]; omega)
        let q_s := w₁ • it_a.1 + w₂ • it_a.2.1
        fc1cwWallEval v_u p₀ vMap us Q tChainOf wChainOf τ q_s =
          fc1cwEvalItem p₀ it_a τ q_s := by
      intro a ha w₁ w₂ hw₁ hw₂ hws τ hτ0 hτ1 it_a q_s
      let S_a := (fc1cDualSectors p₀ Q)[σ_sec a]'(by have := hSigma_lt a; omega)
      have hSa_eq : (p₀, it_a.1, it_a.2.1) = S_a := hItemSector a ha
      have hSa_mem : (p₀, it_a.1, it_a.2.1) ∈ fc1cDualSectors p₀ Q := by
        rw [hSa_eq]; exact List.getElem_mem _
      have hDa_pos : 0 < det2D (it_a.1 - p₀) (it_a.2.1 - p₀) := hSecDet _ hSa_mem
      have hDa_ne : det2D (it_a.1 - p₀) (it_a.2.1 - p₀) ≠ 0 := ne_of_gt hDa_pos
      have hqs_bary : (0 : ℝ) • p₀ + w₁ • it_a.1 + w₂ • it_a.2.1 = q_s := by simp [q_s]
      have hqs_hull : q_s ∈ triHull2D S_a := by
        rw [← hSa_eq, hTriHullBary]
        exact ⟨0, w₁, w₂, le_refl 0, hw₁, hw₂, by linarith, hqs_bary.symm⟩
      have hqs_gauge : fc1cDualGauge p₀ Q q_s = 1 := by
        have hg := hGauge (p₀, it_a.1, it_a.2.1) hSa_mem 0 w₁ w₂ (le_refl 0) hw₁ hw₂ (by linarith)
        dsimp only at hg
        rw [hqs_bary, hws] at hg
        exact hg
      have hqs_ne_p0 : q_s ≠ p₀ := by
        intro heq; rw [heq, hGaugeP0] at hqs_gauge; norm_num at hqs_gauge
      have hWa : W_pred it_a q_s := by
        have hc1 : det2D (q_s - p₀) (it_a.2.1 - p₀) = w₁ * det2D (it_a.1 - p₀) (it_a.2.1 - p₀) := by
          dsimp [q_s, det2D]; have : w₂ = 1 - w₁ := by linarith
          rw [this]; ring
        have hc2 : det2D (it_a.1 - p₀) (q_s - p₀) = w₂ * det2D (it_a.1 - p₀) (it_a.2.1 - p₀) := by
          dsimp [q_s, det2D]; have : w₁ = 1 - w₂ := by linarith
          rw [this]; ring
        exact ⟨by rw [hc1]; exact mul_nonneg hw₁ hDa_pos.le,
               by rw [hc2]; exact mul_nonneg hw₂ hDa_pos.le⟩
      refine hWallAuxEq items τ q_s (fc1cwEvalItem p₀ it_a τ q_s)
        ⟨it_a, List.getElem_mem _, hWa, rfl⟩ ?_
      intro it_b hmem_b hWb
      obtain ⟨b, hb_len, rfl⟩ := List.mem_iff_getElem.mp hmem_b
      have hb : b < 2 * us.length := by dsimp [items] at hb_len; omega
      by_cases hba : b = a
      · subst hba; rfl
      · let it_b := items[b]'hb_len
        let S_b := (fc1cDualSectors p₀ Q)[σ_sec b]'(by have := hSigma_lt b; omega)
        have hSb_eq : (p₀, it_b.1, it_b.2.1) = S_b := hItemSector b hb
        have hSb_mem : (p₀, it_b.1, it_b.2.1) ∈ fc1cDualSectors p₀ Q := by
          rw [hSb_eq]; exact List.getElem_mem _
        have hDb_pos : 0 < det2D (it_b.1 - p₀) (it_b.2.1 - p₀) := hSecDet _ hSb_mem
        have hDb_ne : det2D (it_b.1 - p₀) (it_b.2.1 - p₀) ≠ 0 := ne_of_gt hDb_pos
        let D_b := det2D (it_b.1 - p₀) (it_b.2.1 - p₀)
        let u₁ := det2D (q_s - p₀) (it_b.2.1 - p₀) / D_b
        let u₂ := det2D (it_b.1 - p₀) (q_s - p₀) / D_b
        have hu₁ : 0 ≤ u₁ := div_nonneg hWb.1 hDb_pos.le
        have hu₂ : 0 ≤ u₂ := div_nonneg hWb.2 hDb_pos.le
        have hqs_ub : q_s = (1 - u₁ - u₂) • p₀ + u₁ • it_b.1 + u₂ • it_b.2.1 :=
          hCramer2D p₀ it_b.1 it_b.2.1 q_s hDb_ne
        have hu_pos : 0 < u₁ + u₂ := by
          by_contra hnot
          have hu0 : u₁ + u₂ = 0 := by linarith
          have hu1_0 : u₁ = 0 := by linarith
          have hu2_0 : u₂ = 0 := by linarith
          apply hqs_ne_p0
          rw [hqs_ub, hu1_0, hu2_0]; simp
        let lam : ℝ := min 1 (1 / (u₁ + u₂))
        have hlam_pos : 0 < lam := lt_min one_pos (div_pos one_pos hu_pos)
        have hlam_le1 : lam ≤ 1 := min_le_left _ _
        have hlam_u : lam * (u₁ + u₂) ≤ 1 := by
          have hle : lam ≤ 1 / (u₁ + u₂) := min_le_right _ _
          calc lam * (u₁ + u₂) ≤ (1 / (u₁ + u₂)) * (u₁ + u₂) :=
                mul_le_mul_of_nonneg_right hle hu_pos.le
            _ = 1 := one_div_mul_cancel (ne_of_gt hu_pos)
        let q' := (1 - lam) • p₀ + lam • q_s
        have hq'_ne_p0 : q' ≠ p₀ := by
          intro heq
          have hsub : lam • (q_s - p₀) = 0 := by
            have h1 : q' - p₀ = lam • (q_s - p₀) := by dsimp [q']; ext <;> simp <;> ring
            rw [← h1, heq, sub_self]
          rcases smul_eq_zero.mp hsub with h0 | h0
          · linarith
          · exact hqs_ne_p0 (sub_eq_zero.mp h0)
        have hq'_Sa : q' ∈ triHull2D S_a := by
          rw [← hSa_eq, hTriHullBary]
          refine ⟨1 - lam, lam * w₁, lam * w₂, by linarith, mul_nonneg hlam_pos.le hw₁,
            mul_nonneg hlam_pos.le hw₂, by nlinarith, ?_⟩
          dsimp [q', q_s]; ext <;> simp <;> ring
        have hq'_Sb : q' ∈ triHull2D S_b := by
          rw [← hSb_eq, hTriHullBary]
          refine ⟨1 - lam * u₁ - lam * u₂, lam * u₁, lam * u₂, by linarith,
            mul_nonneg hlam_pos.le hu₁, mul_nonneg hlam_pos.le hu₂, by ring, ?_⟩
          dsimp [q']; rw [hqs_ub]; ext <;> simp <;> ring
        let fin_a : Fin (fc1cDualSectors p₀ Q).length := ⟨σ_sec a, by have := hSigma_lt a; omega⟩
        let fin_b : Fin (fc1cDualSectors p₀ Q).length := ⟨σ_sec b, by have := hSigma_lt b; omega⟩
        have hfin_ne : fin_a ≠ fin_b := by
          intro heq
          have hval : σ_sec a = σ_sec b := congrArg Fin.val heq
          have h1 := hSigma_inv a ha
          have h2 := hSigma_inv b hb
          rw [hval] at h1
          exact hba (h2.symm.trans h1)
        have hinter := hSecInter fin_a fin_b hfin_ne q' ⟨hq'_Sa, hq'_Sb⟩
        rcases hinter with hp0 | ⟨hnext_ab, hseg_a⟩ | ⟨hnext_ba, hseg_b⟩
        · exact absurd hp0 hq'_ne_p0
        · dsimp [fin_a, fin_b] at hnext_ab hseg_a
          rw [hS_len, hSigma_inv a ha] at hnext_ab
          have hb_eq : b = (a + 1) % (2 * us.length) := by
            have h2 := hSigma_inv b hb
            rw [← hnext_ab] at h2
            exact h2.symm
          rcases hseg_a with ⟨c₀, c₂, _, _, hcs, hcq⟩
          have hSa22 : ((fc1cDualSectors p₀ Q)[σ_sec a]'(by have := hSigma_lt a; omega)).2.2 = it_a.2.1 := by
            change S_a.2.2 = it_a.2.1; rw [← hSa_eq]
          rw [hSa22] at hcq
          have hq'_exp1 : q' = c₀ • p₀ + (0 : ℝ) • it_a.1 + c₂ • it_a.2.1 := by
            rw [← hcq]; simp
          have hq'_exp2 : q' = (1 - lam) • p₀ + (lam * w₁) • it_a.1 + (lam * w₂) • it_a.2.1 := by
            dsimp [q', q_s]; ext <;> simp <;> ring
          have huniq := hBaryUniq2D p₀ it_a.1 it_a.2.1 hDa_ne
            c₀ 0 c₂ (1 - lam) (lam * w₁) (lam * w₂) (by linarith) (by nlinarith)
            (hq'_exp1.symm.trans hq'_exp2)
          have hw1_0 : w₁ = 0 := by
            rcases mul_eq_zero.mp huniq.2.1.symm with h0 | h0
            · linarith
            · exact h0
          have hw2_1 : w₂ = 1 := by linarith
          have hqs_eq : q_s = it_a.2.1 := by dsimp [q_s]; rw [hw1_0, hw2_1]; simp
          have hitb_eq : items[b]'hb_len = items[(a + 1) % (2 * us.length)]'(by
              dsimp [items]; have := Nat.mod_lt (a + 1) (show 0 < 2 * us.length by omega); omega) := by
            congr 1
          rw [hitb_eq, hqs_eq]
          exact (hAdjItemAgree a ha τ hτ0 hτ1).symm
        · dsimp [fin_a, fin_b] at hnext_ba hseg_b
          rw [hS_len, hSigma_inv b hb] at hnext_ba
          have ha_eq : a = (b + 1) % (2 * us.length) := by
            have h1 := hSigma_inv a ha
            rw [← hnext_ba] at h1
            exact h1.symm
          rcases hseg_b with ⟨c₀, c₂, _, _, hcs, hcq⟩
          have hSb22_Sa21 : ((fc1cDualSectors p₀ Q)[σ_sec b]'(by have := hSigma_lt b; omega)).2.2 =
              it_a.1 := by
            have hstep := hSecNext21 (σ_sec b) (hSigma_lt b)
            have hstep_eq : (fc1cDualSectors p₀ Q)[(σ_sec b + 1) % (2 * us.length)]'(by
                have := Nat.mod_lt (σ_sec b + 1) (show 0 < 2 * us.length by omega); omega) =
                S_a := by
              dsimp [S_a]; congr 1; rw [hSigma_inv b hb, hnext_ba]
            rw [hstep_eq, ← hSa_eq] at hstep
            exact hstep
          rw [hSb22_Sa21] at hcq
          have hq'_exp1 : q' = c₀ • p₀ + c₂ • it_a.1 + (0 : ℝ) • it_a.2.1 := by
            rw [← hcq]; simp
          have hq'_exp2 : q' = (1 - lam) • p₀ + (lam * w₁) • it_a.1 + (lam * w₂) • it_a.2.1 := by
            dsimp [q', q_s]; ext <;> simp <;> ring
          have huniq := hBaryUniq2D p₀ it_a.1 it_a.2.1 hDa_ne
            c₀ c₂ 0 (1 - lam) (lam * w₁) (lam * w₂) (by linarith) (by nlinarith)
            (hq'_exp1.symm.trans hq'_exp2)
          have hw2_0 : w₂ = 0 := by
            rcases mul_eq_zero.mp huniq.2.2.symm with h0 | h0
            · linarith
            · exact h0
          have hw1_1 : w₁ = 1 := by linarith
          have hqs_eq : q_s = it_b.2.1 := by
            have h1 : q_s = it_a.1 := by dsimp [q_s]; rw [hw1_1, hw2_0]; simp
            have h2 : it_b.2.1 = it_a.1 := by
              have hb22 : S_b.2.2 = it_b.2.1 := by rw [← hSb_eq]
              exact hb22.symm.trans hSb22_Sa21
            exact h1.trans h2.symm
          have hita_eq : it_a = items[(b + 1) % (2 * us.length)]'(by
              dsimp [items]; have := Nat.mod_lt (b + 1) (show 0 < 2 * us.length by omega); omega) := by
            dsimp [it_a]; congr 1
          rw [hqs_eq, hita_eq]
          exact hAdjItemAgree b hb τ hτ0 hτ1

    have hCupMapDef : ∀ (t' : ℝ) (p : ℝ × ℝ),
        Ψ_cup (fc1cMkSlabPt t' p) =
          let r' := fc1cDualGauge p₀ Q p
          let b_u := simpBarycenter n {v_u}
          if max t' r' ≤ 0 then b_u
          else if r' ≤ t' then (1 - t') • b_u + t' • Ψ_lid (p₀ + t'⁻¹ • (p - p₀))
          else (1 - r') • b_u + r' • fc1cwWallEval v_u p₀ vMap us Q tChainOf wChainOf
            (t' / r') (p₀ + r'⁻¹ • (p - p₀)) := by
      intro t' p
      dsimp [Ψ_cup, fc1cwCupMap, fc1cMkSlabPt, BraidClosure.mkR3]

    have hCupWalls : ∀ i : Fin us.length,
        let prev := (i.val + us.length - 1) % us.length
        let next := (i.val + 1) % us.length
        let v := us[i.val]'i.isLt
        let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let A := Q[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
        let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
        let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let fullRim := fc1cEdgeRimSimps v_u (vMap v) (tChainOf v) (wChainOf v)
        let m_cnt := (wChainOf v).length
        let rim_R := (fullRim.take (m_cnt + 1)).reverse
        let rim_L := fullRim.drop m_cnt
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_R)) =
            fc1cEvalWallHalf {v_u, vMap v} {v_u, vMap v, vMap y_R} rim_R τ s ∧
          Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_L)) =
            fc1cEvalWallHalf {v_u, vMap v} {v_u, vMap v, vMap y_L} rim_L τ s := by
      intro i prev next v y_R y_L A B C c_R m_B c_L fullRim m_cnt rim_R rim_L τ hτ s hs
      have hm1 : 1 ≤ m_cnt := (hChainLen i).1
      have hm_rpos : (0 : ℝ) < (m_cnt : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_rne : (m_cnt : ℝ) ≠ 0 := ne_of_gt hm_rpos
      have hSR_mem : (p₀, c_R, m_B) ∈ fc1cDualSectors p₀ Q := by
        rw [← hS_getR i.val i.isLt]; exact List.getElem_mem _
      have hSL_mem : (p₀, m_B, c_L) ∈ fc1cDualSectors p₀ Q := by
        rw [← (hS_get i.val i.isLt).1]; exact List.getElem_mem _
      have hDR : 0 < det2D (c_R - p₀) (m_B - p₀) := hSecDet _ hSR_mem
      have hDL : 0 < det2D (m_B - p₀) (c_L - p₀) := hSecDet _ hSL_mem
      let qR := (1 - s) • m_B + s • c_R
      let qL := (1 - s) • m_B + s • c_L
      have hGR : fc1cDualGauge p₀ Q qR = 1 := by
        have hg := hGauge (p₀, c_R, m_B) hSR_mem 0 s (1 - s) (le_refl 0) hs.1 (by linarith [hs.2]) (by ring)
        dsimp only at hg
        have heq : (0 : ℝ) • p₀ + s • c_R + (1 - s) • m_B = qR := by dsimp [qR]; ext <;> simp <;> ring
        rw [heq] at hg; linarith
      have hGL : fc1cDualGauge p₀ Q qL = 1 := by
        have hg := hGauge (p₀, m_B, c_L) hSL_mem 0 (1 - s) s (le_refl 0) (by linarith [hs.2]) hs.1 (by ring)
        dsimp only at hg
        have heq : (0 : ℝ) • p₀ + (1 - s) • m_B + s • c_L = qL := by dsimp [qL]; ext <;> simp
        rw [heq] at hg; linarith
      have hmax_not : ¬ max τ (1 : ℝ) ≤ 0 := by
        have : (1 : ℝ) ≤ max τ 1 := le_max_right _ _; linarith
      constructor
      · rw [hCupMapDef τ qR]
        dsimp only
        rw [hGR, if_neg hmax_not]
        by_cases hτ1 : 1 ≤ τ
        · have hτ_eq1 : τ = 1 := le_antisymm hτ.2 hτ1
          rw [if_pos hτ1, hτ_eq1]
          simp only [sub_self, zero_smul, one_smul, inv_one, zero_add, add_sub_cancel]
          unfold fc1cEvalWallHalf
          have hmax_s : ¬ max (1 : ℝ) s ≤ 0 := by
            have : (1 : ℝ) ≤ max 1 s := le_max_left _ _; linarith
          rw [if_neg hmax_s, if_pos hs.2]
          simp only [sub_self, zero_smul, one_smul, div_one, zero_add]
          have hrR_len : (rim_R.map (simpBarycenter n)).length = m_cnt + 1 := by
            rw [List.length_map]; exact (hRimLen i).2.1
          obtain ⟨k_idx, hk_lt, α, hα_icc, hs_rec, hinterp⟩ :=
            hInterpDecomp (rim_R.map (simpBarycenter n)) m_cnt hm1 hrR_len s hs
          rw [hinterp]
          simp only [List.getElem_map]
          let r' : Fin m_cnt := ⟨m_cnt - 1 - k_idx, by omega⟩
          let β : ℝ := 1 - α
          have hβ_icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα_icc.2], by linarith [hα_icc.1]⟩
          have hfR_len : fullRim.length = 2 * m_cnt + 1 := (hRimLen i).1
          have hlid := (hLidRimSegs i r' β hβ_icc
            (by dsimp [r', fullRim, m_cnt, v] at hfR_len hm1 ⊢; omega)
            (by dsimp [r', fullRim, m_cnt, v] at hfR_len hm1 ⊢; omega)
            (by dsimp [r', fullRim, m_cnt, v] at hfR_len hm1 ⊢; omega)
            (by dsimp [r', fullRim, m_cnt, v] at hfR_len hm1 ⊢; omega)).1
          have hpt_eq : (1 - β) • ((1 - (r'.val : ℝ) / (m_cnt : ℝ)) • c_R + ((r'.val : ℝ) / (m_cnt : ℝ)) • m_B) +
              β • ((1 - ((r'.val + 1 : ℕ) : ℝ) / (m_cnt : ℝ)) • c_R + (((r'.val + 1 : ℕ) : ℝ) / (m_cnt : ℝ)) • m_B) =
              qR := by
            have hr'_val : (r'.val : ℝ) = (m_cnt : ℝ) - 1 - (k_idx : ℝ) := by
              dsimp [r']
              have h1 : m_cnt - 1 - k_idx + (1 + k_idx) = m_cnt := by omega
              have h1r : ((m_cnt - 1 - k_idx : ℕ) : ℝ) + (1 + (k_idx : ℝ)) = (m_cnt : ℝ) := by
                exact_mod_cast h1
              linarith
            have hr'1_val : ((r'.val + 1 : ℕ) : ℝ) = (m_cnt : ℝ) - (k_idx : ℝ) := by
              push_cast; rw [hr'_val]; ring
            dsimp [qR, β]
            rw [hr'_val, hr'1_val, hs_rec]
            ext <;> simp <;> field_simp [hm_rne] <;> ring
          rw [← hpt_eq, hlid]
          have he0 := (hRimElem i).1 k_idx (by dsimp [m_cnt, v] at hk_lt ⊢; omega)
          have he1 := (hRimElem i).1 (k_idx + 1) (by dsimp [m_cnt, v] at hk_lt ⊢; omega)
          have hlenR_i : rim_R.length = m_cnt + 1 := (hRimLen i).2.1
          have hidx0 : fullRim[r'.val + 1]'(by dsimp [r']; omega) =
              rim_R[k_idx]'(by omega) := by
            rw [he0]; congr 1; dsimp [r', m_cnt, v] at hk_lt ⊢; omega
          have hidx1 : fullRim[r'.val]'(by dsimp [r']; omega) =
              rim_R[k_idx + 1]'(by omega) := by
            rw [he1]; congr 1; dsimp [r', m_cnt, v] at hk_lt ⊢; omega
          rw [hidx0, hidx1]
          have h1β : 1 - β = α := by dsimp [β]; ring
          rw [h1β]
          exact add_comm _ _
        · have hτ_lt1 : τ < 1 := lt_of_not_ge hτ1
          rw [if_neg hτ1]
          simp only [sub_self, zero_smul, one_smul, div_one, inv_one, zero_add, add_sub_cancel]
          have hitR := (hItems_get i).1
          have hqR_it : s • (items[2 * i.val]'(by dsimp [items]; omega)).1 +
              (1 - s) • (items[2 * i.val]'(by dsimp [items]; omega)).2.1 = qR := by
            rw [hitR]; dsimp [qR, c_R, m_B, A, B, prev]; ext <;> simp <;> ring
          have hw_ev := hWallEvalRim (2 * i.val) (by omega) s (1 - s)
            hs.1 (by linarith [hs.2]) (by ring) τ hτ.1 hτ_lt1
          dsimp only at hw_ev
          rw [hqR_it] at hw_ev
          rw [hw_ev, hitR]
          unfold fc1cwEvalItem
          simp only [ite_true]
          have hs_det : det2D (qR - p₀) (m_B - p₀) / det2D (c_R - p₀) (m_B - p₀) = s := by
            refine (div_eq_iff (ne_of_gt hDR)).mpr ?_
            dsimp [qR, det2D]; ring
          rw [hs_det]
      · rw [hCupMapDef τ qL]
        dsimp only
        rw [hGL, if_neg hmax_not]
        by_cases hτ1 : 1 ≤ τ
        · have hτ_eq1 : τ = 1 := le_antisymm hτ.2 hτ1
          rw [if_pos hτ1, hτ_eq1]
          simp only [sub_self, zero_smul, one_smul, inv_one, zero_add, add_sub_cancel]
          unfold fc1cEvalWallHalf
          have hmax_s : ¬ max (1 : ℝ) s ≤ 0 := by
            have : (1 : ℝ) ≤ max 1 s := le_max_left _ _; linarith
          rw [if_neg hmax_s, if_pos hs.2]
          simp only [sub_self, zero_smul, one_smul, div_one, zero_add]
          have hrL_len : (rim_L.map (simpBarycenter n)).length = m_cnt + 1 := by
            rw [List.length_map]; exact (hRimLen i).2.2
          obtain ⟨k_idx, hk_lt, α, hα_icc, hs_rec, hinterp⟩ :=
            hInterpDecomp (rim_L.map (simpBarycenter n)) m_cnt hm1 hrL_len s hs
          rw [hinterp]
          simp only [List.getElem_map]
          let r' : Fin m_cnt := ⟨k_idx, hk_lt⟩
          have hfR_len : fullRim.length = 2 * m_cnt + 1 := (hRimLen i).1
          have hlid := (hLidRimSegs i r' α hα_icc
            (by dsimp [r', fullRim, m_cnt, v] at hfR_len hm1 hk_lt ⊢; omega)
            (by dsimp [r', fullRim, m_cnt, v] at hfR_len hm1 hk_lt ⊢; omega)
            (by dsimp [r', fullRim, m_cnt, v] at hfR_len hm1 hk_lt ⊢; omega)
            (by dsimp [r', fullRim, m_cnt, v] at hfR_len hm1 hk_lt ⊢; omega)).2
          have hpt_eq : (1 - α) • ((1 - (r'.val : ℝ) / (m_cnt : ℝ)) • m_B + ((r'.val : ℝ) / (m_cnt : ℝ)) • c_L) +
              α • ((1 - ((r'.val + 1 : ℕ) : ℝ) / (m_cnt : ℝ)) • m_B + (((r'.val + 1 : ℕ) : ℝ) / (m_cnt : ℝ)) • c_L) =
              qL := by
            dsimp [qL, r']
            push_cast
            rw [hs_rec]
            ext <;> simp <;> field_simp [hm_rne] <;> ring
          rw [← hpt_eq, hlid]
          have he0 := (hRimElem i).2.1 k_idx (by dsimp [m_cnt, v] at hk_lt ⊢; omega)
          have he1 := (hRimElem i).2.1 (k_idx + 1) (by dsimp [m_cnt, v] at hk_lt ⊢; omega)
          have hlenL_i : rim_L.length = m_cnt + 1 := (hRimLen i).2.2
          have hidx0 : fullRim[m_cnt + r'.val]'(by dsimp [r']; omega) =
              rim_L[k_idx]'(by omega) := by
            rw [he0]
          have hidx1 : fullRim[m_cnt + r'.val + 1]'(by dsimp [r']; omega) =
              rim_L[k_idx + 1]'(by omega) := by
            rw [he1]; congr 1
          rw [hidx0, hidx1]
        · have hτ_lt1 : τ < 1 := lt_of_not_ge hτ1
          rw [if_neg hτ1]
          simp only [sub_self, zero_smul, one_smul, div_one, inv_one, zero_add, add_sub_cancel]
          have hitL := (hItems_get i).2
          have hqL_it : (1 - s) • (items[2 * i.val + 1]'(by dsimp [items]; omega)).1 +
              s • (items[2 * i.val + 1]'(by dsimp [items]; omega)).2.1 = qL := by
            rw [hitL]
          have hw_ev := hWallEvalRim (2 * i.val + 1) (by omega) (1 - s) s
            (by linarith [hs.2]) hs.1 (by ring) τ hτ.1 hτ_lt1
          dsimp only at hw_ev
          rw [hqL_it] at hw_ev
          rw [hw_ev, hitL]
          unfold fc1cwEvalItem
          simp only [Bool.false_eq_true, ite_false]
          have hs_det : det2D (m_B - p₀) (qL - p₀) / det2D (m_B - p₀) (c_L - p₀) = s := by
            refine (div_eq_iff (ne_of_gt hDL)).mpr ?_
            dsimp [qL, det2D]; ring
          rw [hs_det]

    have hBary2 : ∀ (x y : Fin n), x ≠ y →
        (2 : ℝ) • simpBarycenter n {x, y} = simpBarycenter n {x} + simpBarycenter n {y} := by
      intro x y hxy
      have hcard : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
      ext z
      simp only [Pi.smul_apply, Pi.add_apply, simpBarycenter, hcard, Finset.card_singleton,
        Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat, Nat.cast_one, smul_eq_mul]
      by_cases hzx : z = x
      · subst hzx; simp [hxy]
      · by_cases hzy : z = y
        · subst hzy; simp [hzx]
        · simp [hzx, hzy]

    have hBary3 : ∀ (x y w : Fin n), x ≠ y → x ≠ w → y ≠ w →
        (3 : ℝ) • simpBarycenter n {x, y, w} =
          simpBarycenter n {x} + simpBarycenter n {y} + simpBarycenter n {w} := by
      intro x y w hxy hxw hyw
      have hcard : ({x, y, w} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxw]), Finset.card_pair hyw]
      ext z
      simp only [Pi.smul_apply, Pi.add_apply, simpBarycenter, hcard, Finset.card_singleton,
        Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat, Nat.cast_one, smul_eq_mul]
      by_cases hzx : z = x
      · subst hzx; simp [hxy, hxw]
      · by_cases hzy : z = y
        · subst hzy; simp [hzx, hyw]
        · by_cases hzw : z = w
          · subst hzw; simp [hzx, hzy]
          · simp [hzx, hzy, hzw]

    have hEvalHalfZero : ∀ (e f : Finset (Fin n)) (rim : List (Finset (Fin n))) (s : ℝ),
        0 ≤ s → fc1cEvalWallHalf e f rim 0 s =
          (1 - s) • simpBarycenter n e + s • simpBarycenter n f := by
      intro e f rim s hs0
      unfold fc1cEvalWallHalf
      by_cases hs_zero : s = 0
      · subst hs_zero; simp
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
        have hmax : ¬ max (0 : ℝ) s ≤ 0 := by
          have : s ≤ max 0 s := le_max_right _ _; linarith
        have hnot_le : ¬ s ≤ 0 := not_le_of_gt hs_pos
        rw [if_neg hmax, if_neg hnot_le]
        simp

    have hCupCore : ∀ i : Fin us.length, ∀ hiQ : i.val < Q.length,
        ∀ hjQ : (i.val + 1) % us.length < Q.length,
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          let q := α₀ • p₀ + α₁ • (Q[i.val]'hiQ) + α₂ • (Q[(i.val + 1) % us.length]'hjQ)
          q ∈ fc1cDualStarSet p₀ Q →
          Ψ_cup (fc1cMkSlabPt 0 q) =
            α₀ • simpBarycenter n {v_u} +
            α₁ • simpBarycenter n {vMap (us[i.val]'i.isLt)} +
            α₂ • simpBarycenter n
              {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} := by
      intro i hiQ hjQ α₀ α₁ α₂ hα₀ hα₁ hα₂ hαs q hq_star
      obtain ⟨h10, h20⟩ := hCoreDom i hiQ hjQ α₀ α₁ α₂ hα₀ hα₁ hα₂ hαs hq_star
      let B := Q[i.val]'hiQ
      let C := Q[(i.val + 1) % us.length]'hjQ
      let u_B := us[i.val]'i.isLt
      let u_C := us[(i.val + 1) % us.length]'(Nat.mod_lt _ hk_pos)
      let v_B := vMap u_B
      let v_C := vMap u_C
      have hvB_u : v_u ≠ v_B := (hv_ne u_B (List.getElem_mem _)).symm
      have hvC_u : v_u ≠ v_C := (hv_ne u_C (List.getElem_mem _)).symm
      have hidx_ne : i.val ≠ (i.val + 1) % us.length := by
        by_cases hi1 : i.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hi1]; omega
        · have heq : i.val + 1 = us.length := by omega
          rw [heq, Nat.mod_self]; omega
      have huBC_ne : u_B ≠ u_C := by
        intro heq
        have hinj : (⟨i.val, i.isLt⟩ : Fin us.length) = ⟨(i.val + 1) % us.length, Nat.mod_lt _ hk_pos⟩ :=
          (List.nodup_iff_injective_getElem.mp hus_nd) heq
        exact hidx_ne (congrArg Fin.val hinj)
      have hvBC_ne : v_B ≠ v_C := fun heq =>
        huBC_ne (hv_inj (List.getElem_mem _) (List.getElem_mem _) heq)
      by_cases h12 : α₂ ≤ α₁
      · let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let β₀ := α₀ - α₁
        let β₁ := 2 * (α₁ - α₂)
        let β₂ := 3 * α₂
        have hβ₀ : 0 ≤ β₀ := by dsimp [β₀]; linarith
        have hβ₁ : 0 ≤ β₁ := by dsimp [β₁]; linarith
        have hβ₂ : 0 ≤ β₂ := by dsimp [β₂]; linarith
        have hβs : β₀ + β₁ + β₂ = 1 := by dsimp [β₀, β₁, β₂]; linarith
        have hq_β : q = β₀ • p₀ + β₁ • m_B + β₂ • c_L := by
          dsimp [q, B, C, m_B, c_L, β₀, β₁, β₂]
          ext <;> simp <;> ring
        have hSL_mem : (p₀, m_B, c_L) ∈ fc1cDualSectors p₀ Q := by
          rw [← (hS_get i.val i.isLt).1]; exact List.getElem_mem _
        have hG : fc1cDualGauge p₀ Q q = β₁ + β₂ := by
          rw [hq_β]; exact hGauge (p₀, m_B, c_L) hSL_mem β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβs
        let r := β₁ + β₂
        by_cases hr0 : r = 0
        · have hα₂0 : α₂ = 0 := by dsimp [r, β₁, β₂] at hr0; linarith
          have hα₁0 : α₁ = 0 := by dsimp [r, β₁, β₂] at hr0; linarith
          have hα₀1 : α₀ = 1 := by linarith
          rw [hCupMapDef 0 q]
          dsimp only
          rw [hG, show β₁ + β₂ = (0 : ℝ) from hr0, if_pos (by simp), hα₀1, hα₁0, hα₂0]
          simp
        · have hr_pos : 0 < r := lt_of_le_of_ne (by dsimp [r]; linarith) (Ne.symm hr0)
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          let s := β₂ / r
          have hs0 : 0 ≤ s := div_nonneg hβ₂ hr_pos.le
          have hs1 : s ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [r]; linarith)
          let q_rim := (1 - s) • m_B + s • c_L
          have hq_ray : p₀ + r⁻¹ • (q - p₀) = q_rim := by
            have hβ₀_eq : β₀ = 1 - r := by dsimp [r]; linarith
            rw [hq_β, hβ₀_eq]
            dsimp only [q_rim, s]
            ext <;> simp <;> field_simp [hr_ne] <;> dsimp [r] <;> ring
          have hmax_not : ¬ max (0 : ℝ) (β₁ + β₂) ≤ 0 := by
            have : r ≤ max 0 r := le_max_right _ _; dsimp [r] at this; linarith
          have hnot_le : ¬ β₁ + β₂ ≤ (0 : ℝ) := not_le_of_gt hr_pos
          rw [hCupMapDef 0 q]
          dsimp only
          rw [hG, if_neg hmax_not, if_neg hnot_le]
          change (1 - r) • simpBarycenter n {v_u} +
              r • fc1cwWallEval v_u p₀ vMap us Q tChainOf wChainOf (0 / r) (p₀ + r⁻¹ • (q - p₀)) = _
          rw [zero_div, hq_ray]
          have hitL := (hItems_get i).2
          have hqL_it : (1 - s) • (items[2 * i.val + 1]'(by dsimp [items]; omega)).1 +
              s • (items[2 * i.val + 1]'(by dsimp [items]; omega)).2.1 = q_rim := by
            rw [hitL]
          have hw_ev := hWallEvalRim (2 * i.val + 1) (by omega) (1 - s) s
            (by linarith) hs0 (by ring) 0 (le_refl 0) zero_lt_one
          dsimp only at hw_ev
          rw [hqL_it] at hw_ev
          have hDL : 0 < det2D (m_B - p₀) (c_L - p₀) := hSecDet _ hSL_mem
          have hs_det : det2D (m_B - p₀) (q_rim - p₀) / det2D (m_B - p₀) (c_L - p₀) = s := by
            refine (div_eq_iff (ne_of_gt hDL)).mpr ?_
            dsimp [q_rim, det2D]; ring
          rw [hw_ev, hitL]
          unfold fc1cwEvalItem
          simp only [Bool.false_eq_true, ite_false]
          rw [hs_det, hEvalHalfZero _ _ _ s hs0]
          have hrs1 : r * (1 - s) = β₁ := by dsimp only [s]; field_simp [hr_ne]; dsimp [r]; ring
          have hrs2 : r * s = β₂ := by dsimp [s]; field_simp [hr_ne]
          have h1r : 1 - r = β₀ := by dsimp [r]; linarith
          have hb2 := hBary2 v_u v_B hvB_u
          have hb3 := hBary3 v_u v_B v_C hvB_u hvC_u hvBC_ne
          ext z
          have hb2z := congrFun hb2 z
          have hb3z := congrFun hb3 z
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hb2z hb3z ⊢
          calc (1 - r) * simpBarycenter n {v_u} z +
                r * ((1 - s) * simpBarycenter n {v_u, v_B} z + s * simpBarycenter n {v_u, v_B, v_C} z)
              = β₀ * simpBarycenter n {v_u} z +
                (α₁ - α₂) * (2 * simpBarycenter n {v_u, v_B} z) +
                α₂ * (3 * simpBarycenter n {v_u, v_B, v_C} z) := by
                rw [h1r]
                have : r * ((1 - s) * simpBarycenter n {v_u, v_B} z + s * simpBarycenter n {v_u, v_B, v_C} z) =
                    (r * (1 - s)) * simpBarycenter n {v_u, v_B} z + (r * s) * simpBarycenter n {v_u, v_B, v_C} z := by ring
                rw [this, hrs1, hrs2]; dsimp [β₁, β₂]; ring
            _ = α₀ * simpBarycenter n {v_u} z + α₁ * simpBarycenter n {v_B} z +
                α₂ * simpBarycenter n {v_C} z := by
                rw [hb2z, hb3z]; dsimp [β₀]; ring
      · have h21 : α₁ < α₂ := lt_of_not_ge h12
        let j : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ hk_pos⟩
        have hprev_j : (j.val + us.length - 1) % us.length = i.val :=
          hPrevOfNextM us.length i.val (by omega) i.isLt
        let c_Rj := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m_Bj := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
        let β₀ := α₀ - α₂
        let β₁ := 3 * α₁
        let β₂ := 2 * (α₂ - α₁)
        have hβ₀ : 0 ≤ β₀ := by dsimp [β₀]; linarith
        have hβ₁ : 0 ≤ β₁ := by dsimp [β₁]; linarith
        have hβ₂_pos : 0 < β₂ := by dsimp [β₂]; linarith
        have hβs : β₀ + β₁ + β₂ = 1 := by dsimp [β₀, β₁, β₂]; linarith
        have hq_β : q = β₀ • p₀ + β₁ • c_Rj + β₂ • m_Bj := by
          dsimp [q, B, C, c_Rj, m_Bj, β₀, β₁, β₂]
          ext <;> simp <;> ring
        have hSR_mem : (p₀, c_Rj, m_Bj) ∈ fc1cDualSectors p₀ Q := by
          rw [← (hS_get i.val i.isLt).2]; exact List.getElem_mem _
        have hG : fc1cDualGauge p₀ Q q = β₁ + β₂ := by
          rw [hq_β]; exact hGauge (p₀, c_Rj, m_Bj) hSR_mem β₀ β₁ β₂ hβ₀ hβ₁ hβ₂_pos.le hβs
        let r := β₁ + β₂
        have hr_pos : 0 < r := by dsimp [r]; linarith
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        let s := β₁ / r
        have hs0 : 0 ≤ s := div_nonneg hβ₁ hr_pos.le
        have hs1 : s ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [r]; linarith)
        let q_rim := (1 - s) • m_Bj + s • c_Rj
        have hq_ray : p₀ + r⁻¹ • (q - p₀) = q_rim := by
          have hβ₀_eq : β₀ = 1 - r := by dsimp [r]; linarith
          rw [hq_β, hβ₀_eq]
          dsimp only [q_rim, s]
          ext <;> simp <;> field_simp [hr_ne] <;> dsimp [r] <;> ring
        have hmax_not : ¬ max (0 : ℝ) (β₁ + β₂) ≤ 0 := by
          have : r ≤ max 0 r := le_max_right _ _; dsimp [r] at this; linarith
        have hnot_le : ¬ β₁ + β₂ ≤ (0 : ℝ) := not_le_of_gt hr_pos
        rw [hCupMapDef 0 q]
        dsimp only
        rw [hG, if_neg hmax_not, if_neg hnot_le]
        change (1 - r) • simpBarycenter n {v_u} +
            r • fc1cwWallEval v_u p₀ vMap us Q tChainOf wChainOf (0 / r) (p₀ + r⁻¹ • (q - p₀)) = _
        rw [zero_div, hq_ray]
        have hitR := (hItems_get j).1
        have hA_j : Q[(j.val + us.length - 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm) = B := by
          dsimp [B]; congr 1
        have hyR_j : us[(j.val + us.length - 1) % us.length]'(Nat.mod_lt _ hk_pos) = u_B := by
          dsimp [u_B]; congr 1
        rw [hA_j, hyR_j] at hitR
        have hqR_it : s • (items[2 * j.val]'(by dsimp [items]; omega)).1 +
            (1 - s) • (items[2 * j.val]'(by dsimp [items]; omega)).2.1 = q_rim := by
          rw [hitR]; dsimp [q_rim, c_Rj, m_Bj, C, j]; ext <;> simp <;> ring
        have hw_ev := hWallEvalRim (2 * j.val) (by omega) s (1 - s)
          hs0 (by linarith) (by ring) 0 (le_refl 0) zero_lt_one
        dsimp only at hw_ev
        rw [hqR_it] at hw_ev
        have hDR : 0 < det2D (c_Rj - p₀) (m_Bj - p₀) := hSecDet _ hSR_mem
        have hs_det : det2D (q_rim - p₀) (m_Bj - p₀) / det2D (c_Rj - p₀) (m_Bj - p₀) = s := by
          refine (div_eq_iff (ne_of_gt hDR)).mpr ?_
          dsimp [q_rim, det2D]; ring
        rw [hw_ev, hitR]
        change (1 - r) • simpBarycenter n {v_u} +
            r • fc1cwEvalItem p₀ (c_Rj, m_Bj, true, {v_u, v_C}, {v_u, v_C, v_B}, _) 0 q_rim = _
        unfold fc1cwEvalItem
        simp only [ite_true]
        rw [hs_det, hEvalHalfZero _ _ _ s hs0]
        have hrs1 : r * (1 - s) = β₂ := by dsimp only [s]; field_simp [hr_ne]; dsimp [r]; ring
        have hrs2 : r * s = β₁ := by dsimp [s]; field_simp [hr_ne]
        have h1r : 1 - r = β₀ := by dsimp [r]; linarith
        have hb2 := hBary2 v_u v_C hvC_u
        have hb3 := hBary3 v_u v_C v_B hvC_u hvB_u hvBC_ne.symm
        ext z
        have hb2z := congrFun hb2 z
        have hb3z := congrFun hb3 z
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hb2z hb3z ⊢
        calc (1 - r) * simpBarycenter n {v_u} z +
              r * ((1 - s) * simpBarycenter n {v_u, v_C} z + s * simpBarycenter n {v_u, v_C, v_B} z)
            = β₀ * simpBarycenter n {v_u} z +
              (α₂ - α₁) * (2 * simpBarycenter n {v_u, v_C} z) +
              α₁ * (3 * simpBarycenter n {v_u, v_C, v_B} z) := by
              rw [h1r]
              have : r * ((1 - s) * simpBarycenter n {v_u, v_C} z + s * simpBarycenter n {v_u, v_C, v_B} z) =
                  (r * (1 - s)) * simpBarycenter n {v_u, v_C} z + (r * s) * simpBarycenter n {v_u, v_C, v_B} z := by ring
              rw [this, hrs1, hrs2]; dsimp [β₁, β₂]; ring
          _ = α₀ * simpBarycenter n {v_u} z + α₁ * simpBarycenter n {v_B} z +
              α₂ * simpBarycenter n {v_C} z := by
              rw [hb2z, hb3z]; dsimp [β₀]; ring

    exact ⟨hCupCore, hCupWalls⟩

  
  
  
  obtain ⟨hContCup, hConj5⟩ :
      ContinuousOn Ψ_cup Cyl_u ∧
      (∀ T ∈ cupTets,
        (∃ A : R3 →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn Ψ_cup A (polyCellSet (tetCell T))) ∧
        (∀ x ∈ polyCellSet (tetCell T),
          Ψ_cup x = tetBary0 T x • Ψ_cup T.1 + tetBary1 T x • Ψ_cup T.2.1 +
                    tetBary2 T x • Ψ_cup T.2.2.1 + tetBary3 T x • Ψ_cup T.2.2.2)) := by
    have hmOf_eq : ∀ i : Fin Q.length,
        mOf i = (wChainOf (us[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen))).length :=
      fun _ => rfl
    clear hus_nd hv_ne hv_inj hCornerTet hSecDet hSecDisj hSecInter hCoreDom
    clear hLidDisj hLidCover hLidRimSegs hCupDisj hCupCore
    clear hInnerR3 hCrossInner hDet3Alt12 hDet3Alt13 hDet3Cyc1 hDet3Cyc2 hTetBaryUniq hTetCombMem
    have hk_pos : 0 < us.length := by omega
    have hQ_pos : 0 < Q.length := by omega
    let O_u := fc1cMkSlabPt 0 p₀
    let b_u := simpBarycenter n {v_u}

    have hS_len : (fc1cDualSectors p₀ Q).length = 2 * Q.length := by
      dsimp [fc1cDualSectors]
      rw [hFlat2Len _ _ (fun _ => rfl), List.length_finRange]

    have hS_get : ∀ (i : ℕ) (hi : i < Q.length),
        let B := Q[i]'hi
        let C := Q[(i + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)
        let m₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c  := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m₂ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
        (fc1cDualSectors p₀ Q)[2 * i]'(by omega) = (p₀, m₁, c) ∧
        (fc1cDualSectors p₀ Q)[2 * i + 1]'(by omega) = (p₀, c, m₂) := by
      intro i hi B C m₁ c m₂
      let g_sec : Fin Q.length → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun idx =>
        let B' := Q[idx.val]'idx.isLt
        let C' := Q[(idx.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        [(p₀, (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B',
              (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B' + (1 / 3 : ℝ) • C'),
         (p₀, (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B' + (1 / 3 : ℝ) • C',
              (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C')]
      obtain ⟨h0, h1⟩ := hFlat2Get? (List.finRange Q.length) g_sec (fun _ => rfl) i (by simp [hi])
      change (fc1cDualSectors p₀ Q)[2 * i]? = _ at h0
      change (fc1cDualSectors p₀ Q)[2 * i + 1]? = _ at h1
      rw [List.getElem?_eq_getElem (by omega)] at h0 h1
      simp only [List.getElem_finRange, Fin.val_cast, g_sec] at h0 h1
      exact ⟨Option.some.inj h0, Option.some.inj h1⟩

    have hS_getR : ∀ (i : Fin Q.length),
        let prev := (i.val + Q.length - 1) % Q.length
        let A := Q[prev]'(Nat.mod_lt _ hQ_pos)
        let B := Q[i.val]'i.isLt
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        (fc1cDualSectors p₀ Q)[2 * prev + 1]'(by have := Nat.mod_lt (i.val + Q.length - 1) hQ_pos; omega) =
          (p₀, c_R, m_B) := by
      intro i prev A B c_R m_B
      have hprev_lt : prev < Q.length := Nat.mod_lt _ hQ_pos
      have h1 := (hS_get prev hprev_lt).2
      rw [h1]
      have hnext_prev : (prev + 1) % Q.length = i.val := by
        dsimp only [prev]
        by_cases hi0 : i.val = 0
        · rw [hi0]
          have hm1 : (0 + Q.length - 1) % Q.length = Q.length - 1 := by
            have : 0 + Q.length - 1 = Q.length - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hm1]
          have hadd : Q.length - 1 + 1 = Q.length := by omega
          rw [hadd, Nat.mod_self]
        · have hm2 : (i.val + Q.length - 1) % Q.length = i.val - 1 := by
            have : i.val + Q.length - 1 = (i.val - 1) + Q.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm2]
          have hadd : i.val - 1 + 1 = i.val := by omega
          rw [hadd, Nat.mod_eq_of_lt i.isLt]
      have hB_eq : Q[(prev + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) = B := by
        dsimp [B]; congr 1
      rw [hB_eq]

    have hS_p0_of_mem : ∀ S ∈ fc1cDualSectors p₀ Q, S.1 = p₀ := by
      intro S hS
      dsimp [fc1cDualSectors] at hS
      rcases List.mem_flatMap.mp hS with ⟨_, _, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> rfl

    have hCupMapDef : ∀ (t' : ℝ) (p : ℝ × ℝ),
        Ψ_cup (fc1cMkSlabPt t' p) =
          let r' := fc1cDualGauge p₀ Q p
          if max t' r' ≤ 0 then b_u
          else if r' ≤ t' then (1 - t') • b_u + t' • Ψ_lid (p₀ + t'⁻¹ • (p - p₀))
          else (1 - r') • b_u + r' • fc1cwWallEval v_u p₀ vMap us Q tChainOf wChainOf
            (t' / r') (p₀ + r'⁻¹ • (p - p₀)) := by
      intro t' p
      dsimp [Ψ_cup, b_u, fc1cwCupMap, fc1cMkSlabPt, BraidClosure.mkR3]

    have hGaugeP0 : fc1cDualGauge p₀ Q p₀ = 0 := by
      have hS0 : (fc1cDualSectors p₀ Q)[0]'(by omega) ∈ fc1cDualSectors p₀ Q := List.getElem_mem _
      have h := hGauge _ hS0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simpa using h

    have hCupO : Ψ_cup O_u = b_u := by
      dsimp [O_u]
      rw [hCupMapDef 0 p₀]
      dsimp only
      rw [hGaugeP0, if_pos (by simp)]

    have hRadHom : ∀ (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), S ∈ fc1cDualSectors p₀ Q →
        ∀ (w₁ w₂ : ℝ), 0 ≤ w₁ → 0 ≤ w₂ → w₁ + w₂ = 1 →
        ∀ (r t : ℝ), 0 < r → r ≤ 1 → 0 ≤ t → t ≤ r →
        let q_rim := w₁ • S.2.1 + w₂ • S.2.2
        Ψ_cup (fc1cMkSlabPt t ((1 - r) • p₀ + r • q_rim)) =
          (1 - r) • b_u + r • Ψ_cup (fc1cMkSlabPt (t / r) q_rim) := by
      intro S hS w₁ w₂ hw₁ hw₂ hws r t hr_pos hr_le1 ht0 htr q_rim
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      let q := (1 - r) • p₀ + r • q_rim
      have hGrim : fc1cDualGauge p₀ Q q_rim = 1 := by
        have hg := hGauge S hS 0 w₁ w₂ (le_refl 0) hw₁ hw₂ (by linarith)
        have heq : (0 : ℝ) • p₀ + w₁ • S.2.1 + w₂ • S.2.2 = q_rim := by simp [q_rim]
        rw [heq, hws] at hg
        exact hg
      have hGq : fc1cDualGauge p₀ Q q = r := by
        have hg := hGauge S hS (1 - r) (r * w₁) (r * w₂) (by linarith)
          (mul_nonneg hr_pos.le hw₁) (mul_nonneg hr_pos.le hw₂) (by nlinarith)
        have heq : (1 - r) • p₀ + (r * w₁) • S.2.1 + (r * w₂) • S.2.2 = q := by
          dsimp [q, q_rim]; ext <;> simp <;> ring
        rw [heq] at hg
        have hsum : r * w₁ + r * w₂ = r := by nlinarith
        rwa [hsum] at hg
      have hray : p₀ + r⁻¹ • (q - p₀) = q_rim := by
        dsimp [q]
        ext <;> simp <;> field_simp [hr_ne] <;> ring
      have hmax_tr : ¬ max t r ≤ 0 := by
        have : r ≤ max t r := le_max_right _ _; linarith
      have hmax_tdiv : ¬ max (t / r) (1 : ℝ) ≤ 0 := by
        have : (1 : ℝ) ≤ max (t / r) 1 := le_max_right _ _; linarith
      rw [hCupMapDef t q, hCupMapDef (t / r) q_rim]
      dsimp only
      rw [hGq, hGrim, if_neg hmax_tr, if_neg hmax_tdiv]
      by_cases hrt : r ≤ t
      · have htr_eq : t = r := le_antisymm htr hrt
        rw [if_pos hrt, htr_eq, div_self hr_ne, if_pos (le_refl (1 : ℝ)), hray]
        simp
      · have htr_lt : t < r := lt_of_not_ge hrt
        have hdiv_lt1 : t / r < 1 := (div_lt_one hr_pos).mpr htr_lt
        rw [if_neg hrt, if_neg (not_le_of_gt hdiv_lt1), hray]
        simp

    have hInterpSeg : ∀ (pts : List (Fin n → ℝ)) (m : ℕ),
        1 ≤ m → ∀ (hplen : pts.length = m + 1) (k : Fin m) (α : ℝ),
        α ∈ Set.Icc (0 : ℝ) 1 →
        fc1cInterpChain pts (((k.val : ℝ) + α) / (m : ℝ)) =
          (1 - α) • (pts[k.val]'(by omega)) + α • (pts[k.val + 1]'(by omega)) := by
      intro pts m hm1 hplen k α hα
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_rne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
      let u := ((k.val : ℝ) + α) / (m : ℝ)
      let n_ch : ℕ := pts.length - 1
      have hn_eq : n_ch = m := by dsimp [n_ch]; omega
      let s_ch : ℝ := max 0 (min (n_ch : ℝ) ((n_ch : ℝ) * u))
      let k_ch : ℕ := min (n_ch - 1) (Int.floor s_ch).toNat
      let α_ch : ℝ := s_ch - (k_ch : ℝ)
      have hinterp : fc1cInterpChain pts u =
          (1 - α_ch) • (pts[k_ch]'(by omega)) + α_ch • (pts[k_ch + 1]'(by omega)) := by
        unfold fc1cInterpChain
        split_ifs with h_le
        · omega
        · rfl
      rw [hinterp]
      have hsch_eq : s_ch = (k.val : ℝ) + α := by
        dsimp [s_ch, u]
        have hmul : (n_ch : ℝ) * (((k.val : ℝ) + α) / (m : ℝ)) = (k.val : ℝ) + α := by
          rw [hn_eq, mul_div_cancel₀ _ hm_rne]
        have hk1_le : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
        have hle_m : (k.val : ℝ) + α ≤ (n_ch : ℝ) := by rw [hn_eq]; linarith [hα.2]
        have hge_0 : 0 ≤ (k.val : ℝ) + α := add_nonneg (Nat.cast_nonneg k.val) hα.1
        rw [hmul, min_eq_right hle_m, max_eq_right hge_0]
      by_cases hα_lt1 : α < 1
      · have hfl : Int.floor s_ch = (k.val : ℤ) := by
          rw [Int.floor_eq_iff, hsch_eq, Int.cast_natCast]
          exact ⟨by linarith [hα.1], by linarith⟩
        have hkch_eq : k_ch = k.val := by
          dsimp [k_ch]; rw [hn_eq, hfl]; simp; omega
        have hαch_eq : α_ch = α := by
          dsimp [α_ch]; rw [hsch_eq, hkch_eq]; ring
        have hp0 : pts[k_ch]'(by omega) = pts[k.val]'(by omega) := by congr 1
        have hp1 : pts[k_ch + 1]'(by omega) = pts[k.val + 1]'(by omega) := by congr 1; omega
        rw [hp0, hp1, hαch_eq]
      · have hα1 : α = 1 := le_antisymm hα.2 (le_of_not_gt hα_lt1)
        have hsch_int : s_ch = (((k.val + 1 : ℕ) : ℤ) : ℝ) := by
          rw [hsch_eq, hα1]; push_cast; ring
        have hfl : Int.floor s_ch = ((k.val + 1 : ℕ) : ℤ) := by
          rw [hsch_int, Int.floor_intCast]
        by_cases hk_pen : k.val + 1 ≤ m - 1
        · have hkch_eq : k_ch = k.val + 1 := by
            dsimp [k_ch]; rw [hn_eq, hfl]; simp; omega
          have hαch_0 : α_ch = 0 := by
            dsimp [α_ch]; rw [hsch_eq, hα1, hkch_eq]; push_cast; ring
          have hp0 : pts[k_ch]'(by omega) = pts[k.val + 1]'(by omega) := by congr 1
          conv_rhs => rw [hα1]
          rw [hp0, hαch_0]
          simp
        · have hk_last : k.val = m - 1 := by omega
          have hkch_eq : k_ch = k.val := by
            dsimp [k_ch]; rw [hn_eq, hfl]; simp; omega
          have hαch_1 : α_ch = 1 := by
            dsimp [α_ch]; rw [hsch_eq, hα1, hkch_eq]; ring
          have hp0 : pts[k_ch]'(by omega) = pts[k.val]'(by omega) := by congr 1
          have hp1 : pts[k_ch + 1]'(by omega) = pts[k.val + 1]'(by omega) := by congr 1; omega
          conv_rhs => rw [hα1]
          rw [hp0, hp1, hαch_1]

    have hInterpOne : ∀ (rimHalf : List (Finset (Fin n))) (f_tri : Finset (Fin n)) (m : ℕ),
        1 ≤ m → rimHalf.length = m + 1 →
        fc1cInterpChain (rimHalf.map (simpBarycenter n)) 1 =
          simpBarycenter n (rimHalf.getLastD f_tri) := by
      intro rimHalf f_tri m hm1 hlen_r
      have hm_rne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
      have h1_eq : (1 : ℝ) = (((m - 1 : ℕ) : ℝ) + 1) / (m : ℝ) := by
        rw [Nat.cast_sub hm1]; push_cast; field_simp [hm_rne]; ring
      have hmap_len : (rimHalf.map (simpBarycenter n)).length = m + 1 := by
        rw [List.length_map, hlen_r]
      rw [h1_eq, hInterpSeg _ m hm1 hmap_len ⟨m - 1, by omega⟩ 1 ⟨zero_le_one, le_refl 1⟩]
      simp only [sub_self, zero_smul, one_smul, zero_add, List.getElem_map]
      rw [hLastD rimHalf f_tri (by omega)]
      congr 2; omega

    have hSlabComb : ∀ (c₀ c₁ c₂ c₃ t₀ t₁ t₂ t₃ : ℝ) (p₀' p₁' p₂' p₃' : ℝ × ℝ),
        c₀ • fc1cMkSlabPt t₀ p₀' + c₁ • fc1cMkSlabPt t₁ p₁' +
          c₂ • fc1cMkSlabPt t₂ p₂' + c₃ • fc1cMkSlabPt t₃ p₃' =
        fc1cMkSlabPt (c₀ * t₀ + c₁ * t₁ + c₂ * t₂ + c₃ * t₃)
          (c₀ • p₀' + c₁ • p₁' + c₂ • p₂' + c₃ • p₃') := by
      intro c₀ c₁ c₂ c₃ t₀ t₁ t₂ t₃ p₀' p₁' p₂' p₃'
      ext idx
      fin_cases idx <;> simp [fc1cMkSlabPt, BraidClosure.mkR3]

    have hLidConeBary : ∀ d ∈ lidTris2D,
        let Td : Tet3 := (O_u, fc1cMkSlabPt 1 d.1, fc1cMkSlabPt 1 d.2.1, fc1cMkSlabPt 1 d.2.2)
        ∀ (c₀ c₁ c₂ c₃ : ℝ), 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
        Ψ_cup (c₀ • Td.1 + c₁ • Td.2.1 + c₂ • Td.2.2.1 + c₃ • Td.2.2.2) =
          c₀ • Ψ_cup Td.1 + c₁ • Ψ_cup Td.2.1 + c₂ • Ψ_cup Td.2.2.1 + c₃ • Ψ_cup Td.2.2.2 := by
      intro d hd Td c₀ c₁ c₂ c₃ hc₀ hc₁ hc₂ hc₃ hcs
      obtain ⟨_, ⟨S, hS_mem, hd_sub_S⟩, ⟨A_d, hA_d⟩, _⟩ := hLidProps d hd
      have hS_p0 : S.1 = p₀ := hS_p0_of_mem S hS_mem
      have hCupAt1 : ∀ q ∈ triHull2D d, Ψ_cup (fc1cMkSlabPt 1 q) = A_d q := by
        intro q hqd
        have hqS : q ∈ triHull2D (p₀, S.2.1, S.2.2) := by
          have := hd_sub_S hqd; rwa [← hS_p0]
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, hq_eq⟩ := (hTriHullBary p₀ S.2.1 S.2.2 q).mp hqS
        have hGq : fc1cDualGauge p₀ Q q ≤ 1 := by
          rw [hq_eq, hGauge S hS_mem α₀ α₁ α₂ hα₀ hα₁ hα₂ hαs]; linarith
        have hmax : ¬ max (1 : ℝ) (fc1cDualGauge p₀ Q q) ≤ 0 := by
          have : (1 : ℝ) ≤ max 1 (fc1cDualGauge p₀ Q q) := le_max_left _ _; linarith
        rw [hCupMapDef 1 q]
        dsimp only
        rw [if_neg hmax, if_pos hGq]
        simp [hA_d hqd]
      have hd1_mem : d.1 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
      have hd2_mem : d.2.1 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
      have hd3_mem : d.2.2 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
      have hV0 : Ψ_cup Td.1 = b_u := hCupO
      have hV1 : Ψ_cup Td.2.1 = A_d d.1 := hCupAt1 d.1 hd1_mem
      have hV2 : Ψ_cup Td.2.2.1 = A_d d.2.1 := hCupAt1 d.2.1 hd2_mem
      have hV3 : Ψ_cup Td.2.2.2 = A_d d.2.2 := hCupAt1 d.2.2 hd3_mem
      rw [hV0, hV1, hV2, hV3]
      let t := c₁ + c₂ + c₃
      by_cases ht0 : t = 0
      · have hc₁0 : c₁ = 0 := by dsimp [t] at ht0; linarith
        have hc₂0 : c₂ = 0 := by dsimp [t] at ht0; linarith
        have hc₃0 : c₃ = 0 := by dsimp [t] at ht0; linarith
        have hc₀1 : c₀ = 1 := by linarith
        rw [hc₀1, hc₁0, hc₂0, hc₃0]
        simpa using hCupO
      · have ht_pos : 0 < t := lt_of_le_of_ne (by dsimp [t]; linarith) (Ne.symm ht0)
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        have hc₀_eq : c₀ = 1 - t := by dsimp [t]; linarith
        let q_lid := (c₁ / t) • d.1 + (c₂ / t) • d.2.1 + (c₃ / t) • d.2.2
        have hqlid_d : q_lid ∈ triHull2D d := by
          rw [hTriHullBary]
          exact ⟨c₁ / t, c₂ / t, c₃ / t, div_nonneg hc₁ ht_pos.le,
            div_nonneg hc₂ ht_pos.le, div_nonneg hc₃ ht_pos.le,
            by dsimp [t] at ht_ne ⊢; field_simp [ht_ne], rfl⟩
        have hqlid_S : q_lid ∈ triHull2D (p₀, S.2.1, S.2.2) := by
          have := hd_sub_S hqlid_d; rwa [← hS_p0]
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, hqlid_α⟩ :=
          (hTriHullBary p₀ S.2.1 S.2.2 q_lid).mp hqlid_S
        let q := (1 - t) • p₀ + t • q_lid
        have hx_slab : c₀ • Td.1 + c₁ • Td.2.1 + c₂ • Td.2.2.1 + c₃ • Td.2.2.2 =
            fc1cMkSlabPt t q := by
          dsimp [Td, O_u]
          rw [hSlabComb, hc₀_eq]
          congr 1
          · dsimp [t]; ring
          · dsimp only [q, q_lid]
            ext <;> simp <;> field_simp [ht_ne] <;> ring
        have hGq : fc1cDualGauge p₀ Q q ≤ t := by
          have hq_exp : q = (1 - t + t * α₀) • p₀ + (t * α₁) • S.2.1 + (t * α₂) • S.2.2 := by
            dsimp [q]; rw [hqlid_α]; ext <;> simp <;> ring
          have ht_le1 : t ≤ 1 := by linarith
          have hg := hGauge S hS_mem (1 - t + t * α₀) (t * α₁) (t * α₂)
            (by nlinarith) (mul_nonneg ht_pos.le hα₁) (mul_nonneg ht_pos.le hα₂) (by nlinarith)
          rw [← hq_exp] at hg
          rw [hg]
          nlinarith
        have hray : p₀ + t⁻¹ • (q - p₀) = q_lid := by
          dsimp [q]; ext <;> simp <;> field_simp [ht_ne] <;> ring
        have hmax : ¬ max t (fc1cDualGauge p₀ Q q) ≤ 0 := by
          have : t ≤ max t (fc1cDualGauge p₀ Q q) := le_max_left _ _; linarith
        rw [hx_slab, hCupMapDef t q]
        dsimp only
        rw [if_neg hmax, if_pos hGq, hray, hA_d hqlid_d, ← hc₀_eq]
        have hAd_lin : ∀ p : ℝ × ℝ, A_d p = A_d.linear p + A_d 0 := by
          intro p
          have h := A_d.map_vadd (0 : ℝ × ℝ) p
          simpa [vadd_eq_add] using h
        have hlin : t • A_d q_lid = c₁ • A_d d.1 + c₂ • A_d d.2.1 + c₃ • A_d d.2.2 := by
          rw [hAd_lin q_lid, hAd_lin d.1, hAd_lin d.2.1, hAd_lin d.2.2]
          dsimp only [q_lid]
          rw [map_add, map_add, map_smul, map_smul, map_smul]
          ext z
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          have ht_def : c₁ + c₂ + c₃ = t := rfl
          field_simp [ht_ne]
          rw [← ht_def]
          ring
        rw [hlin]; abel

    have hWallTriBary : ∀ (e_edge f_tri : Finset (Fin n)) (rimHalf : List (Finset (Fin n)))
        (m : ℕ) (m_B c_end : ℝ × ℝ),
        1 ≤ m → rimHalf.length = m + 1 →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_end)) =
            fc1cEvalWallHalf e_edge f_tri rimHalf τ s) →
        (∀ (r t : ℝ), 0 < r → r ≤ 1 → 0 ≤ t → t ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Ψ_cup (fc1cMkSlabPt t ((1 - r) • p₀ + r • ((1 - s) • m_B + s • c_end))) =
            (1 - r) • b_u + r • Ψ_cup (fc1cMkSlabPt (t / r) ((1 - s) • m_B + s • c_end))) →
        ∀ (c₀ c_M c_C0 c_C1 : ℝ),
          0 ≤ c₀ → 0 ≤ c_M → 0 ≤ c_C0 → 0 ≤ c_C1 → c₀ + c_M + c_C0 + c_C1 = 1 →
          let M₀ := fc1cMkSlabPt 0 m_B
          let C₀ := fc1cMkSlabPt 0 c_end
          let C₁ := fc1cMkSlabPt 1 c_end
          Ψ_cup (c₀ • O_u + c_M • M₀ + c_C0 • C₀ + c_C1 • C₁) =
            c₀ • Ψ_cup O_u + c_M • Ψ_cup M₀ + c_C0 • Ψ_cup C₀ + c_C1 • Ψ_cup C₁ := by
      intro e_edge f_tri rimHalf m m_B c_end hm1 hlen_r hWall hHom c₀ c_M c_C0 c_C1
        hc₀ hcM hcC0 hcC1 hcs M₀ C₀ C₁
      let b_e := simpBarycenter n e_edge
      let b_f := simpBarycenter n f_tri
      let b_last := simpBarycenter n (rimHalf.getLastD f_tri)
      have hVM0 : Ψ_cup M₀ = b_e := by
        have hm_eq : m_B = (1 - (0 : ℝ)) • m_B + (0 : ℝ) • c_end := by simp
        dsimp [M₀]; rw [hm_eq, hWall 0 ⟨le_refl 0, zero_le_one⟩ 0 ⟨le_refl 0, zero_le_one⟩]
        unfold fc1cEvalWallHalf; simp [b_e]
      have hVC0 : Ψ_cup C₀ = b_f := by
        have hc_eq : c_end = (1 - (1 : ℝ)) • m_B + (1 : ℝ) • c_end := by simp
        dsimp [C₀]; rw [hc_eq, hWall 0 ⟨le_refl 0, zero_le_one⟩ 1 ⟨zero_le_one, le_refl 1⟩]
        unfold fc1cEvalWallHalf
        have hmax : ¬ max (0 : ℝ) 1 ≤ 0 := by norm_num
        have hle : ¬ (1 : ℝ) ≤ 0 := by norm_num
        rw [if_neg hmax, if_neg hle]; simp [b_f]
      have hVC1 : Ψ_cup C₁ = b_last := by
        have hc_eq : c_end = (1 - (1 : ℝ)) • m_B + (1 : ℝ) • c_end := by simp
        dsimp [C₁]; rw [hc_eq, hWall 1 ⟨zero_le_one, le_refl 1⟩ 1 ⟨zero_le_one, le_refl 1⟩]
        unfold fc1cEvalWallHalf
        have hmax : ¬ max (1 : ℝ) 1 ≤ 0 := by norm_num
        rw [if_neg hmax, if_pos (le_refl (1 : ℝ))]
        simp only [sub_self, zero_smul, one_smul, div_one, zero_add]
        exact hInterpOne rimHalf f_tri m hm1 hlen_r
      rw [hCupO, hVM0, hVC0, hVC1]
      let r := c_M + c_C0 + c_C1
      by_cases hr0 : r = 0
      · have h1 : c_M = 0 := by dsimp [r] at hr0; linarith
        have h2 : c_C0 = 0 := by dsimp [r] at hr0; linarith
        have h3 : c_C1 = 0 := by dsimp [r] at hr0; linarith
        have h0 : c₀ = 1 := by linarith
        rw [h0, h1, h2, h3]; simpa using hCupO
      · have hr_pos : 0 < r := lt_of_le_of_ne (by dsimp [r]; linarith) (Ne.symm hr0)
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hr_le1 : r ≤ 1 := by dsimp [r]; linarith
        have hc₀_eq : c₀ = 1 - r := by dsimp [r]; linarith
        let s := (c_C0 + c_C1) / r
        have hs0 : 0 ≤ s := div_nonneg (by linarith) hr_pos.le
        have hs1 : s ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [r]; linarith)
        let τ := c_C1 / r
        have hτ0 : 0 ≤ τ := div_nonneg hcC1 hr_pos.le
        have hτ1 : τ ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [r]; linarith)
        have hx_eq : c₀ • O_u + c_M • M₀ + c_C0 • C₀ + c_C1 • C₁ =
            fc1cMkSlabPt c_C1 ((1 - r) • p₀ + r • ((1 - s) • m_B + s • c_end)) := by
          dsimp [O_u, M₀, C₀, C₁]
          rw [hSlabComb, hc₀_eq]
          congr 1
          · ring
          · have hrs1 : r * (1 - s) = c_M := by
              have : c_M = r - (c_C0 + c_C1) := by dsimp [r]; ring
              dsimp only [s]; field_simp [hr_ne]; linarith
            have hrs2 : r * s = c_C0 + c_C1 := by dsimp only [s]; field_simp [hr_ne]
            have hdist : ∀ a b x y : ℝ, r * (a * x + b * y) = (r * a) * x + (r * b) * y :=
              fun a b x y => by ring
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              { rw [hdist, hrs1, hrs2]; ring }
        rw [hx_eq, hHom r c_C1 hr_pos hr_le1 hcC1 (by dsimp [r]; linarith) s ⟨hs0, hs1⟩]
        change (1 - r) • b_u + r • Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_end)) = _
        rw [hWall τ ⟨hτ0, hτ1⟩ s ⟨hs0, hs1⟩]
        unfold fc1cEvalWallHalf
        by_cases hs_zero : c_C0 + c_C1 = 0
        · have hc0_0 : c_C0 = 0 := by linarith
          have hc1_0 : c_C1 = 0 := by linarith
          have hs_eq0 : s = 0 := by dsimp [s]; rw [hs_zero, zero_div]
          have hτ_eq0 : τ = 0 := by dsimp [τ]; rw [hc1_0, zero_div]
          have hr_cM : r = c_M := by dsimp [r]; linarith
          rw [hs_eq0, hτ_eq0, if_pos (by simp), ← hc₀_eq, hr_cM, hc0_0, hc1_0]
          simp [b_e]
        · have hs_pos : 0 < s := div_pos (lt_of_le_of_ne (by linarith) (Ne.symm hs_zero)) hr_pos
          have hmax : ¬ max τ s ≤ 0 := by
            have : s ≤ max τ s := le_max_right _ _; linarith
          rw [if_neg hmax]
          by_cases hc0_zero : c_C0 = 0
          · have hs_eq_τ : s = τ := by dsimp [s, τ]; rw [hc0_zero, zero_add]
            have hτ_pos : 0 < τ := by rwa [← hs_eq_τ]
            rw [hs_eq_τ, if_pos (le_refl τ), div_self (ne_of_gt hτ_pos),
              hInterpOne rimHalf f_tri m hm1 hlen_r]
            have hr1τ : r * (1 - τ) = c_M := by
              have : c_M = r - c_C1 := by dsimp [r]; linarith
              dsimp only [τ]; field_simp [hr_ne]; linarith
            have hrτ : r * τ = c_C1 := by dsimp only [τ]; field_simp [hr_ne]
            have hdist : ∀ a b x y : ℝ, r * (a * x + b * y) = (r * a) * x + (r * b) * y :=
              fun a b x y => by ring
            rw [hc0_zero, ← hc₀_eq]
            ext z; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, zero_mul, add_zero]
            rw [hdist, hr1τ, hrτ]; dsimp [b_e, b_last]; ring
          · have hc0_pos : 0 < c_C0 := lt_of_le_of_ne hcC0 (Ne.symm hc0_zero)
            have hτ_lt_s : τ < s := by
              dsimp [τ, s]; exact div_lt_div_of_pos_right (by linarith) hr_pos
            rw [if_neg (not_le_of_gt hτ_lt_s)]
            have hrs1 : r * (1 - s) = c_M := by
              have : c_M = r - (c_C0 + c_C1) := by dsimp [r]; ring
              dsimp only [s]; field_simp [hr_ne]; linarith
            have hrst : r * (s - τ) = c_C0 := by
              dsimp only [s, τ]; field_simp [hr_ne]; ring
            have hrτ : r * τ = c_C1 := by dsimp only [τ]; field_simp [hr_ne]
            have hdist3 : ∀ a b c x y w : ℝ,
                r * (a * x + b * y + c * w) = (r * a) * x + (r * b) * y + (r * c) * w :=
              fun a b c x y w => by ring
            rw [← hc₀_eq]
            ext z; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            rw [hdist3, hrs1, hrst, hrτ]; dsimp [b_e, b_f, b_last]; ring

    have hWallSegBary : ∀ (e_edge f_tri : Finset (Fin n)) (rimHalf : List (Finset (Fin n)))
        (m : ℕ) (hm1 : 1 ≤ m) (hlen_r : rimHalf.length = m + 1) (k : Fin m)
        (m_B c_end : ℝ × ℝ),
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_end)) =
            fc1cEvalWallHalf e_edge f_tri rimHalf τ s) →
        (∀ (r t : ℝ), 0 < r → r ≤ 1 → 0 ≤ t → t ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Ψ_cup (fc1cMkSlabPt t ((1 - r) • p₀ + r • ((1 - s) • m_B + s • c_end))) =
            (1 - r) • b_u + r • Ψ_cup (fc1cMkSlabPt (t / r) ((1 - s) • m_B + s • c_end))) →
        ∀ (c₀ c_M c_Q0 c_Q1 : ℝ),
          0 ≤ c₀ → 0 ≤ c_M → 0 ≤ c_Q0 → 0 ≤ c_Q1 → c₀ + c_M + c_Q0 + c_Q1 = 1 →
          let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
          let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
          let M₀ := fc1cMkSlabPt 0 m_B
          let Q₀ := fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_end)
          let Q₁ := fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_end)
          Ψ_cup (c₀ • O_u + c_M • M₀ + c_Q0 • Q₀ + c_Q1 • Q₁) =
            c₀ • Ψ_cup O_u + c_M • Ψ_cup M₀ + c_Q0 • Ψ_cup Q₀ + c_Q1 • Ψ_cup Q₁ := by
      intro e_edge f_tri rimHalf m hm1 hlen_r k m_B c_end hWall hHom
        c₀ c_M c_Q0 c_Q1 hc₀ hcM hcQ0 hcQ1 hcs s₀ s₁ M₀ Q₀ Q₁
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_rne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
      have hs0_icc : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hm_rpos.le,
         (div_le_one hm_rpos).mpr (by exact_mod_cast le_of_lt k.isLt)⟩
      have hs1_icc : s₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hm_rpos.le,
         (div_le_one hm_rpos).mpr (by exact_mod_cast k.isLt)⟩
      let b_e := simpBarycenter n e_edge
      let rimVecs := rimHalf.map (simpBarycenter n)
      have hrV_len : rimVecs.length = m + 1 := by rw [List.length_map, hlen_r]
      have hVM0 : Ψ_cup M₀ = b_e := by
        have hm_eq : m_B = (1 - (0 : ℝ)) • m_B + (0 : ℝ) • c_end := by simp
        dsimp [M₀]; rw [hm_eq, hWall 0 ⟨le_refl 0, zero_le_one⟩ 0 ⟨le_refl 0, zero_le_one⟩]
        unfold fc1cEvalWallHalf; simp [b_e]
      have hVQ0 : Ψ_cup Q₀ = rimVecs[k.val]'(by omega) := by
        dsimp [Q₀]
        rw [hWall 1 ⟨zero_le_one, le_refl 1⟩ s₀ hs0_icc]
        unfold fc1cEvalWallHalf
        have hmax : ¬ max (1 : ℝ) s₀ ≤ 0 := by
          have : (1 : ℝ) ≤ max 1 s₀ := le_max_left _ _; linarith
        rw [if_neg hmax, if_pos hs0_icc.2]
        simp only [sub_self, zero_smul, one_smul, div_one, zero_add]
        have hs0_eq : s₀ = ((k.val : ℝ) + 0) / (m : ℝ) := by dsimp [s₀]; ring
        rw [hs0_eq, hInterpSeg rimVecs m hm1 hrV_len k 0 ⟨le_refl 0, zero_le_one⟩]
        simp
      have hVQ1 : Ψ_cup Q₁ = rimVecs[k.val + 1]'(by omega) := by
        dsimp [Q₁]
        rw [hWall 1 ⟨zero_le_one, le_refl 1⟩ s₁ hs1_icc]
        unfold fc1cEvalWallHalf
        have hmax : ¬ max (1 : ℝ) s₁ ≤ 0 := by
          have : (1 : ℝ) ≤ max 1 s₁ := le_max_left _ _; linarith
        rw [if_neg hmax, if_pos hs1_icc.2]
        simp only [sub_self, zero_smul, one_smul, div_one, zero_add]
        have hs1_eq : s₁ = ((k.val : ℝ) + 1) / (m : ℝ) := by dsimp [s₁]; push_cast; ring
        rw [hs1_eq, hInterpSeg rimVecs m hm1 hrV_len k 1 ⟨zero_le_one, le_refl 1⟩]
        simp
      rw [hCupO, hVM0, hVQ0, hVQ1]
      let r := c_M + c_Q0 + c_Q1
      by_cases hr0 : r = 0
      · have h1 : c_M = 0 := by dsimp [r] at hr0; linarith
        have h2 : c_Q0 = 0 := by dsimp [r] at hr0; linarith
        have h3 : c_Q1 = 0 := by dsimp [r] at hr0; linarith
        have h0 : c₀ = 1 := by linarith
        rw [h0, h1, h2, h3]; simpa using hCupO
      · have hr_pos : 0 < r := lt_of_le_of_ne (by dsimp [r]; linarith) (Ne.symm hr0)
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hr_le1 : r ≤ 1 := by dsimp [r]; linarith
        have hc₀_eq : c₀ = 1 - r := by dsimp [r]; linarith
        let t := c_Q0 + c_Q1
        by_cases ht0 : t = 0
        · have hq0_0 : c_Q0 = 0 := by dsimp [t] at ht0; linarith
          have hq1_0 : c_Q1 = 0 := by dsimp [t] at ht0; linarith
          have hr_cM : r = c_M := by dsimp [r]; linarith
          have hx_eq : c₀ • O_u + c_M • M₀ + c_Q0 • Q₀ + c_Q1 • Q₁ =
              fc1cMkSlabPt 0 ((1 - r) • p₀ + r • ((1 - (0 : ℝ)) • m_B + (0 : ℝ) • c_end)) := by
            rw [hq0_0, hq1_0, ← hr_cM, hc₀_eq]
            dsimp [O_u, M₀]
            ext idx; fin_cases idx <;> simp [fc1cMkSlabPt, BraidClosure.mkR3]
          rw [hx_eq, hHom r 0 hr_pos hr_le1 (le_refl 0) hr_pos.le 0 ⟨le_refl 0, zero_le_one⟩,
            zero_div, hWall 0 ⟨le_refl 0, zero_le_one⟩ 0 ⟨le_refl 0, zero_le_one⟩]
          unfold fc1cEvalWallHalf
          rw [if_pos (by simp), ← hc₀_eq, hr_cM, hq0_0, hq1_0]
          simp [b_e]
        · have ht_pos : 0 < t := lt_of_le_of_ne (by dsimp [t]; linarith) (Ne.symm ht0)
          have ht_ne : t ≠ 0 := ne_of_gt ht_pos
          have htr : t ≤ r := by dsimp [t, r]; linarith
          let α := c_Q1 / t
          have hα0 : 0 ≤ α := div_nonneg hcQ1 ht_pos.le
          have hα1 : α ≤ 1 := (div_le_one ht_pos).mpr (by dsimp [t]; linarith)
          let u := ((k.val : ℝ) + α) / (m : ℝ)
          have hu_eq : (1 - α) * s₀ + α * s₁ = u := by
            dsimp [u, s₀, s₁]; push_cast; field_simp [hm_rne]; ring
          have hu0 : 0 ≤ u := by rw [← hu_eq]; nlinarith [hs0_icc.1, hs1_icc.1]
          have hu1 : u ≤ 1 := by rw [← hu_eq]; nlinarith [hs0_icc.2, hs1_icc.2]
          let τ := t / r
          have hτ_pos : 0 < τ := div_pos ht_pos hr_pos
          have hτ_le1 : τ ≤ 1 := (div_le_one hr_pos).mpr htr
          let s := τ * u
          have hs0 : 0 ≤ s := mul_nonneg hτ_pos.le hu0
          have hs_le_τ : s ≤ τ := mul_le_of_le_one_right hτ_pos.le hu1
          have hs1 : s ≤ 1 := le_trans hs_le_τ hτ_le1
          have hrs_sum : r * s = c_Q0 * s₀ + c_Q1 * s₁ := by
            have hrτ : r * τ = t := by dsimp only [τ]; field_simp [hr_ne]
            have ht1 : t * (1 - α) = c_Q0 := by
              have : c_Q0 = t - c_Q1 := by dsimp [t]; ring
              dsimp only [α]; field_simp [ht_ne]; linarith
            have ht2 : t * α = c_Q1 := by dsimp only [α]; field_simp [ht_ne]
            calc r * s = (r * τ) * u := by dsimp [s]; ring
              _ = t * ((1 - α) * s₀ + α * s₁) := by rw [hrτ, ← hu_eq]
              _ = (t * (1 - α)) * s₀ + (t * α) * s₁ := by ring
              _ = c_Q0 * s₀ + c_Q1 * s₁ := by rw [ht1, ht2]
          have hrs_1ms : r * (1 - s) = c_M + c_Q0 * (1 - s₀) + c_Q1 * (1 - s₁) := by
            have : r = c_M + c_Q0 + c_Q1 := rfl
            linarith
          have hx_eq : c₀ • O_u + c_M • M₀ + c_Q0 • Q₀ + c_Q1 • Q₁ =
              fc1cMkSlabPt t ((1 - r) • p₀ + r • ((1 - s) • m_B + s • c_end)) := by
            dsimp [O_u, M₀, Q₀, Q₁]
            rw [hSlabComb, hc₀_eq]
            congr 1
            · dsimp [t]; ring
            · have hdist : ∀ a b x y : ℝ, r * (a * x + b * y) = (r * a) * x + (r * b) * y :=
                fun a b x y => by ring
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
                { rw [hdist, hrs_1ms, hrs_sum]; ring }
          rw [hx_eq, hHom r t hr_pos hr_le1 ht_pos.le htr s ⟨hs0, hs1⟩]
          change (1 - r) • b_u + r • Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_end)) = _
          rw [hWall τ ⟨hτ_pos.le, hτ_le1⟩ s ⟨hs0, hs1⟩]
          unfold fc1cEvalWallHalf
          have hmax : ¬ max τ s ≤ 0 := by
            have : τ ≤ max τ s := le_max_left _ _; linarith
          have hs_div_τ : s / τ = u := by dsimp [s]; exact mul_div_cancel_left₀ u (ne_of_gt hτ_pos)
          rw [if_neg hmax, if_pos hs_le_τ, hs_div_τ]
          change (1 - r) • b_u + r • ((1 - τ) • b_e + τ • fc1cInterpChain rimVecs u) = _
          rw [hInterpSeg rimVecs m hm1 hrV_len k α ⟨hα0, hα1⟩]
          have hr1τ : r * (1 - τ) = c_M := by
            have : c_M = r - t := by dsimp [r, t]; ring
            dsimp only [τ]; field_simp [hr_ne]; linarith
          have hrτ : r * τ = t := by dsimp only [τ]; field_simp [hr_ne]
          have ht1 : t * (1 - α) = c_Q0 := by
            have : c_Q0 = t - c_Q1 := by dsimp [t]; ring
            dsimp only [α]; field_simp [ht_ne]; linarith
          have ht2 : t * α = c_Q1 := by dsimp only [α]; field_simp [ht_ne]
          have hdist_rt : ∀ x y w : ℝ,
              r * ((1 - τ) * x + τ * ((1 - α) * y + α * w)) =
                (r * (1 - τ)) * x + ((r * τ) * (1 - α)) * y + ((r * τ) * α) * w :=
            fun x y w => by ring
          rw [← hc₀_eq]
          ext z
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          rw [hdist_rt, hr1τ, hrτ, ht1, ht2]
          ring

    let tetsROf : Fin Q.length → List Tet3 := fun i =>
      let prev := (i.val + Q.length - 1) % Q.length
      let A := Q[prev]'(Nat.mod_lt _ hQ_pos)
      let B := Q[i.val]'i.isLt
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let M₀ := fc1cMkSlabPt 0 m_B
      let m := mOf i
      (O_u, M₀, fc1cMkSlabPt 1 c_R, fc1cMkSlabPt 0 c_R) ::
      (List.finRange m).map (fun k =>
        let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
        (O_u, M₀,
          fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_R),
          fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_R)))

    let tetsLOf : Fin Q.length → List Tet3 := fun i =>
      let next := (i.val + 1) % Q.length
      let B := Q[i.val]'i.isLt
      let C := Q[next]'(Nat.mod_lt _ hQ_pos)
      let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let M₀ := fc1cMkSlabPt 0 m_B
      let m := mOf i
      (O_u, M₀, fc1cMkSlabPt 0 c_L, fc1cMkSlabPt 1 c_L) ::
      (List.finRange m).map (fun k =>
        let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
        (O_u, M₀,
          fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_L),
          fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_L)))

    have hCupTets_eq : cupTets =
        lidTris2D.map (fun d => (O_u, fc1cMkSlabPt 1 d.1, fc1cMkSlabPt 1 d.2.1, fc1cMkSlabPt 1 d.2.2)) ++
        (List.finRange Q.length).flatMap (fun i => tetsROf i ++ tetsLOf i) := rfl

    have hAllBary : ∀ T ∈ cupTets, ∀ x ∈ polyCellSet (tetCell T),
        Ψ_cup x = tetBary0 T x • Ψ_cup T.1 + tetBary1 T x • Ψ_cup T.2.1 +
                  tetBary2 T x • Ψ_cup T.2.2.1 + tetBary3 T x • Ψ_cup T.2.2.2 := by
      intro T hT x hx
      have hDT : 0 < tetDet T := hCupDet T hT
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (hTetCellIff T hDT x).mp hx
      have hbs : tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
        dsimp [tetBary0]; ring
      have hx_eq := hTetCramer T (ne_of_gt hDT) x
      rw [hCupTets_eq] at hT
      rcases List.mem_append.mp hT with hLid | hWall
      · rcases List.mem_map.mp hLid with ⟨d, hd, rfl⟩
        conv_lhs => rw [hx_eq]
        exact hLidConeBary d hd _ _ _ _ hb0 hb1 hb2 hb3 hbs
      · rcases List.mem_flatMap.mp hWall with ⟨i_Q, _, hiT⟩
        let b₀ := tetBary0 T x
        let b₁ := tetBary1 T x
        let b₂ := tetBary2 T x
        let b₃ := tetBary3 T x
        have hx_b : x = b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2 := hx_eq
        let idx_val : ℕ := i_Q.val
        let i_u : Fin us.length := ⟨idx_val, Nat.lt_of_lt_of_eq i_Q.isLt hlen⟩
        let prev_Q := (idx_val + Q.length - 1) % Q.length
        let next_Q := (idx_val + 1) % Q.length
        let prev_u := (i_u.val + us.length - 1) % us.length
        let next_u := (i_u.val + 1) % us.length
        have hiu_val : i_u.val = idx_val := rfl
        have hprev_eq : prev_Q = prev_u := by dsimp only [prev_Q, prev_u]; rw [hiu_val, hlen]
        have hnext_eq : next_Q = next_u := by dsimp only [next_Q, next_u]; rw [hiu_val, hlen]
        let v := us[i_u.val]'i_u.isLt
        let y_R := us[prev_u]'(Nat.mod_lt _ hk_pos)
        let y_L := us[next_u]'(Nat.mod_lt _ hk_pos)
        let A := Q[prev_Q]'(Nat.mod_lt _ hQ_pos)
        let B := Q[i_Q.val]'i_Q.isLt
        let C := Q[next_Q]'(Nat.mod_lt _ hQ_pos)
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let fullRim := fc1cEdgeRimSimps v_u (vMap v) (tChainOf v) (wChainOf v)
        let m_cnt := (wChainOf v).length
        let rim_R := (fullRim.take (m_cnt + 1)).reverse
        let rim_L := (fullRim.drop m_cnt)
        have hm_eq : mOf i_Q = m_cnt := hmOf_eq i_Q
        have hm1 : 1 ≤ m_cnt := (hChainLen i_u).1
        have hWallR_i : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
            Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_R)) =
              fc1cEvalWallHalf {v_u, vMap v} {v_u, vMap v, vMap y_R} rim_R τ s := by
          intro τ hτ s hs
          have hw := (hCupWalls i_u τ hτ s hs).1
          have hA_eq : Q[prev_u]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm) = A := by
            dsimp [A]; congr 1; exact hprev_eq.symm
          change Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B +
              s • ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) •
                (Q[prev_u]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm)) + (1 / 3 : ℝ) • B))) =
            fc1cEvalWallHalf {v_u, vMap v} {v_u, vMap v, vMap y_R} rim_R τ s at hw
          rw [hA_eq] at hw
          exact hw
        have hWallL_i : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
            Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_L)) =
              fc1cEvalWallHalf {v_u, vMap v} {v_u, vMap v, vMap y_L} rim_L τ s := by
          intro τ hτ s hs
          have hw := (hCupWalls i_u τ hτ s hs).2
          have hC_eq : Q[next_u]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm) = C := by
            dsimp [C]; congr 1; exact hnext_eq.symm
          change Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B +
              s • ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) •
                (Q[next_u]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm))))) =
            fc1cEvalWallHalf {v_u, vMap v} {v_u, vMap v, vMap y_L} rim_L τ s at hw
          rw [hC_eq] at hw
          exact hw
        have hSR_mem : (p₀, c_R, m_B) ∈ fc1cDualSectors p₀ Q := by
          rw [← hS_getR i_Q]; exact List.getElem_mem _
        have hSL_mem : (p₀, m_B, c_L) ∈ fc1cDualSectors p₀ Q := by
          rw [← (hS_get i_Q.val i_Q.isLt).1]; exact List.getElem_mem _
        have hHomR : ∀ (r t : ℝ), 0 < r → r ≤ 1 → 0 ≤ t → t ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) 1,
            Ψ_cup (fc1cMkSlabPt t ((1 - r) • p₀ + r • ((1 - s) • m_B + s • c_R))) =
              (1 - r) • b_u + r • Ψ_cup (fc1cMkSlabPt (t / r) ((1 - s) • m_B + s • c_R)) := by
          intro r t hr_pos hr_le1 ht0 htr s hs
          have h := hRadHom (p₀, c_R, m_B) hSR_mem s (1 - s) hs.1 (by linarith [hs.2]) (by ring)
            r t hr_pos hr_le1 ht0 htr
          have hcomm : s • c_R + (1 - s) • m_B = (1 - s) • m_B + s • c_R := add_comm _ _
          simpa [hcomm] using h
        have hHomL : ∀ (r t : ℝ), 0 < r → r ≤ 1 → 0 ≤ t → t ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) 1,
            Ψ_cup (fc1cMkSlabPt t ((1 - r) • p₀ + r • ((1 - s) • m_B + s • c_L))) =
              (1 - r) • b_u + r • Ψ_cup (fc1cMkSlabPt (t / r) ((1 - s) • m_B + s • c_L)) := by
          intro r t hr_pos hr_le1 ht0 htr s hs
          exact hRadHom (p₀, m_B, c_L) hSL_mem (1 - s) s (by linarith [hs.2]) hs.1 (by ring)
            r t hr_pos hr_le1 ht0 htr
        change Ψ_cup x = b₀ • Ψ_cup T.1 + b₁ • Ψ_cup T.2.1 + b₂ • Ψ_cup T.2.2.1 + b₃ • Ψ_cup T.2.2.2
        rcases List.mem_append.mp hiT with hR | hL
        · dsimp only [tetsROf] at hR
          rcases List.mem_cons.mp hR with hT_eq | hR_seg
          · rw [hT_eq] at hx_b ⊢
            conv_lhs => rw [hx_b]
            dsimp only
            have hswap : b₀ • O_u + b₁ • fc1cMkSlabPt 0 m_B +
                b₂ • fc1cMkSlabPt 1 c_R + b₃ • fc1cMkSlabPt 0 c_R =
                b₀ • O_u + b₁ • fc1cMkSlabPt 0 m_B +
                b₃ • fc1cMkSlabPt 0 c_R + b₂ • fc1cMkSlabPt 1 c_R := by abel
            rw [hswap, hWallTriBary {v_u, vMap v} {v_u, vMap v, vMap y_R} rim_R m_cnt m_B c_R
              hm1 (hRimLen i_u).2.1 hWallR_i hHomR
              b₀ b₁ b₃ b₂ hb0 hb1 hb3 hb2 (by dsimp [b₀, b₁, b₂, b₃]; linarith)]
            abel
          · rcases List.mem_map.mp hR_seg with ⟨k_m, _, hT_eq⟩
            let km_val : ℕ := k_m.val
            have hkm_val : k_m.val = km_val := rfl
            let k_cnt : Fin m_cnt := ⟨km_val, by rw [← hm_eq]; exact k_m.isLt⟩
            let s₀ : ℝ := (k_cnt.val : ℝ) / (m_cnt : ℝ)
            let s₁ : ℝ := ((k_cnt.val + 1 : ℕ) : ℝ) / (m_cnt : ℝ)
            let R₀ := fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_R)
            let R₁ := fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_R)
            have hT_R : T = (O_u, fc1cMkSlabPt 0 m_B, R₀, R₁) := hT_eq.symm
            rw [hT_R] at hx_b ⊢
            conv_lhs => rw [hx_b]
            exact hWallSegBary {v_u, vMap v} {v_u, vMap v, vMap y_R} rim_R m_cnt
              hm1 (hRimLen i_u).2.1 k_cnt m_B c_R hWallR_i hHomR
              b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbs
        · dsimp only [tetsLOf] at hL
          rcases List.mem_cons.mp hL with hT_eq | hL_seg
          · rw [hT_eq] at hx_b ⊢
            conv_lhs => rw [hx_b]
            exact hWallTriBary {v_u, vMap v} {v_u, vMap v, vMap y_L} rim_L m_cnt m_B c_L
              hm1 (hRimLen i_u).2.2 hWallL_i hHomL
              b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbs
          · rcases List.mem_map.mp hL_seg with ⟨k_m, _, hT_eq⟩
            let km_val : ℕ := k_m.val
            have hkm_val : k_m.val = km_val := rfl
            let k_cnt : Fin m_cnt := ⟨km_val, by rw [← hm_eq]; exact k_m.isLt⟩
            let s₀ : ℝ := (k_cnt.val : ℝ) / (m_cnt : ℝ)
            let s₁ : ℝ := ((k_cnt.val + 1 : ℕ) : ℝ) / (m_cnt : ℝ)
            let L₀ := fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_L)
            let L₁ := fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_L)
            have hT_L : T = (O_u, fc1cMkSlabPt 0 m_B, L₁, L₀) := hT_eq.symm
            rw [hT_L] at hx_b ⊢
            conv_lhs => rw [hx_b]
            dsimp only
            have hswap : b₀ • O_u + b₁ • fc1cMkSlabPt 0 m_B + b₂ • L₁ + b₃ • L₀ =
                b₀ • O_u + b₁ • fc1cMkSlabPt 0 m_B + b₃ • L₀ + b₂ • L₁ := by abel
            rw [hswap, hWallSegBary {v_u, vMap v} {v_u, vMap v, vMap y_L} rim_L m_cnt
              hm1 (hRimLen i_u).2.2 k_cnt m_B c_L hWallL_i hHomL
              b₀ b₁ b₃ b₂ hb0 hb1 hb3 hb2 (by dsimp [b₀, b₁, b₂, b₃]; linarith)]
            abel

    have hConj5 : ∀ T ∈ cupTets,
        (∃ A : R3 →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn Ψ_cup A (polyCellSet (tetCell T))) ∧
        (∀ x ∈ polyCellSet (tetCell T),
          Ψ_cup x = tetBary0 T x • Ψ_cup T.1 + tetBary1 T x • Ψ_cup T.2.1 +
                    tetBary2 T x • Ψ_cup T.2.2.1 + tetBary3 T x • Ψ_cup T.2.2.2) := by
      intro T hT
      refine ⟨?_, hAllBary T hT⟩
      let L_T : R3 →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun v =>
            (inner ℝ (tetNormal1 T) v / tetDet T) • (Ψ_cup T.2.1 - Ψ_cup T.1) +
            (inner ℝ (tetNormal2 T) v / tetDet T) • (Ψ_cup T.2.2.1 - Ψ_cup T.1) +
            (inner ℝ (tetNormal3 T) v / tetDet T) • (Ψ_cup T.2.2.2 - Ψ_cup T.1)
          map_add' := fun u v => by
            ext z; simp [inner_add_right, add_div]; ring
          map_smul' := fun c v => by
            ext z; simp [inner_smul_right, mul_div_assoc]; ring }
      let A_T : R3 →ᵃ[ℝ] (Fin n → ℝ) :=
        { toFun := fun x => L_T (x - T.1) + Ψ_cup T.1
          linear := L_T
          map_vadd' := fun p v => by
            change L_T ((v + p) - T.1) + Ψ_cup T.1 = L_T v + (L_T (p - T.1) + Ψ_cup T.1)
            have hv : (v + p) - T.1 = v + (p - T.1) := by abel
            rw [hv, L_T.map_add, add_assoc] }
      refine ⟨A_T, ?_⟩
      intro x hx
      rw [hAllBary T hT x hx]
      ext z
      change (tetBary0 T x • Ψ_cup T.1 + tetBary1 T x • Ψ_cup T.2.1 +
          tetBary2 T x • Ψ_cup T.2.2.1 + tetBary3 T x • Ψ_cup T.2.2.2) z =
        (L_T (x - T.1) + Ψ_cup T.1) z
      dsimp [L_T, tetBary0, tetBary1, tetBary2, tetBary3]
      ring

    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [this]; exact isClosed_univ
      | cons p tl ih =>
        have : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
          ext x; simp [polyCellSet]
        rw [this]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

    have hClosedUnionCont : ∀ (L : List Tet3),
        (∀ T ∈ L, ContinuousOn Ψ_cup (polyCellSet (tetCell T))) →
        IsClosed {x : R3 | ∃ T ∈ L, x ∈ polyCellSet (tetCell T)} ∧
        ContinuousOn Ψ_cup {x : R3 | ∃ T ∈ L, x ∈ polyCellSet (tetCell T)} := by
      intro L
      induction L with
      | nil =>
        intro _
        have heq : {x : R3 | ∃ T ∈ ([] : List Tet3), x ∈ polyCellSet (tetCell T)} = ∅ := by
          ext x; simp
        rw [heq]
        exact ⟨isClosed_empty, continuousOn_empty _⟩
      | cons T tl ih =>
        intro hContL
        obtain ⟨hcl_tl, hcont_tl⟩ := ih (fun T' hT' => hContL T' (List.mem_cons_of_mem T hT'))
        have hcl_T : IsClosed (polyCellSet (tetCell T)) := hClosedCell (tetCell T)
        have hcont_T : ContinuousOn Ψ_cup (polyCellSet (tetCell T)) :=
          hContL T (List.mem_cons_self ..)
        have heq : {x : R3 | ∃ T' ∈ T :: tl, x ∈ polyCellSet (tetCell T')} =
            polyCellSet (tetCell T) ∪ {x : R3 | ∃ T' ∈ tl, x ∈ polyCellSet (tetCell T')} := by
          ext x; simp [List.mem_cons, exists_eq_or_imp]
        rw [heq]
        exact ⟨hcl_T.union hcl_tl, ContinuousOn.union_of_isClosed hcont_T hcont_tl hcl_T hcl_tl⟩

    have hContCup : ContinuousOn Ψ_cup Cyl_u := by
      rw [hCupCover]
      refine (hClosedUnionCont cupTets ?_).2
      intro T hT
      obtain ⟨⟨A_T, hEqOn⟩, _⟩ := hConj5 T hT
      exact A_T.continuous_of_finiteDimensional.continuousOn.congr (fun x hx => hEqOn hx)

    exact ⟨hContCup, hConj5⟩

  exact ⟨hCupDet, hCupDisj, hCupCover, hContCup, hConj5, hCupCore, hCupWalls⟩

