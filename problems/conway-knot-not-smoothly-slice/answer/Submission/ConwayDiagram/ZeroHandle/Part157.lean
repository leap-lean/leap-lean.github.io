import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part156

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rect_chord_local_pa_homeo : WindingEngineSpec → MeistersParabolaProp → PairedPolyHomeoProp →
    ∀ (x₀ y_lo y_hi y_star : ℝ) (γ : ℝ → ℝ × ℝ),
      0 < y_hi - y_lo →
      y_star ∈ Set.Ioo y_lo y_hi →
      wt2Is1DPAOn 0 1 γ →
      γ 0 = (x₀, y_star) →
      γ 1 = (x₀ + 1, y_star) →
      Set.InjOn γ (Set.Icc (0 : ℝ) 1) →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (γ u).1 ∈ Set.Ioo x₀ (x₀ + 1) ∧ (γ u).2 ∈ Set.Ioo y_lo y_hi) →
      let R_box : List (ℝ × ℝ) := [(x₀, y_lo), (x₀ + 1, y_lo), (x₀ + 1, y_hi), (x₀, y_hi)]
      ∃ (domTris_rect : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (ψ_rect ψ_rect_inv : ℝ × ℝ → ℝ × ℝ),
        wt2IsLocalDiskPAHomeo R_box domTris_rect ψ_rect ψ_rect_inv ∧
        jordanInt2D R_box = {p : ℝ × ℝ | p.1 ∈ Set.Ioo x₀ (x₀ + 1) ∧ p.2 ∈ Set.Ioo y_lo y_hi} ∧
        jordanDisk2D R_box = {p : ℝ × ℝ | p.1 ∈ Set.Icc x₀ (x₀ + 1) ∧ p.2 ∈ Set.Icc y_lo y_hi} ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ψ_rect (γ u) = (x₀ + u, y_star)) :=
by
  classical
  intro hWind hMeisters hPair x₀ y_lo y_hi y_star γ hy_pos hystar hPA_γ hγ0 hγ1 hInj_γ hγ_int
  intro R_box
  rcases hWind with ⟨hWind_rev, hWind_split, hWind_conn, hWind_jump, _, _⟩

  
  
  
  have hGetEq : ∀ {α : Type} (L : List α) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro _ _ _ _ _ _ rfl
    rfl

  have hNextInj : ∀ {n a b : ℕ}, a < n → b < n → (a + 1) % n = (b + 1) % n → a = b := by
    intro n a b ha hb hEq
    by_cases ha1 : a + 1 < n
    · rw [Nat.mod_eq_of_lt ha1] at hEq
      by_cases hb1 : b + 1 < n
      · rw [Nat.mod_eq_of_lt hb1] at hEq
        omega
      · have hbn : b + 1 = n := by omega
        rw [hbn, Nat.mod_self] at hEq
        omega
    · have han : a + 1 = n := by omega
      rw [han, Nat.mod_self] at hEq
      by_cases hb1 : b + 1 < n
      · rw [Nat.mod_eq_of_lt hb1] at hEq
        omega
      · omega

  have hModAdd1 : ∀ (n a : ℕ), ((a + 1) % n + 1) % n = (a + 2) % n := by
    intro n a
    rw [Nat.add_mod ((a + 1) % n) 1 n, Nat.mod_mod, ← Nat.add_mod (a + 1) 1 n]

  have hRevSimple : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q → IsSimplePoly2D Q.reverse := by
    intro Q hSimple
    have hL3 : 3 ≤ Q.length := hSimple.1
    have hL0 : 0 < Q.length := by omega
    have hL0_rev : 0 < Q.reverse.length := by simp [hL0]
    have hmod_rev : ∀ m : ℕ, m % Q.reverse.length = m % Q.length :=
      fun m => by rw [List.length_reverse]
    let τ : Fin Q.reverse.length ≃ Fin Q.length := {
      toFun := fun k =>
        ⟨if k.val + 1 < Q.length then Q.length - 2 - k.val else Q.length - 1,
         by split_ifs <;> omega⟩
      invFun := fun j =>
        ⟨if j.val + 1 < Q.length then Q.length - 2 - j.val else Q.length - 1,
         by rw [List.length_reverse]; split_ifs <;> omega⟩
      left_inv := fun k => by
        ext
        have hk : k.val < Q.length := by simpa only [List.length_reverse] using k.isLt
        dsimp only
        split_ifs <;> omega
      right_inv := fun j => by
        ext
        have hj : j.val < Q.length := j.isLt
        dsimp only
        split_ifs <;> omega
    }
    have hV0 : ∀ k : Fin Q.reverse.length,
        Q.reverse[k.val]'k.isLt = Q[((τ k).val + 1) % Q.length]'(Nat.mod_lt _ hL0) := by
      intro k
      rw [List.getElem_reverse]
      apply hGetEq
      have hk : k.val < Q.length := by simpa only [List.length_reverse] using k.isLt
      change Q.length - 1 - k.val =
        ((if k.val + 1 < Q.length then Q.length - 2 - k.val else Q.length - 1) + 1) % Q.length
      split_ifs with hlt
      · have hlt' : Q.length - 2 - k.val + 1 < Q.length := by omega
        rw [Nat.mod_eq_of_lt hlt']
        omega
      · have heq : Q.length - 1 + 1 = Q.length := by omega
        rw [heq, Nat.mod_self]
        omega
    have hV1 : ∀ k : Fin Q.reverse.length,
        Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ hL0_rev) =
          Q[(τ k).val]'(τ k).isLt := by
      intro k
      rw [List.getElem_reverse]
      apply hGetEq
      have hk : k.val < Q.length := by simpa only [List.length_reverse] using k.isLt
      rw [hmod_rev]
      change Q.length - 1 - (k.val + 1) % Q.length =
        if k.val + 1 < Q.length then Q.length - 2 - k.val else Q.length - 1
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt hlt]
        omega
      · have heq : k.val + 1 = Q.length := by omega
        rw [heq, Nat.mod_self]
        omega
    have hSeg : ∀ k : Fin Q.reverse.length,
        segment ℝ (Q.reverse[k.val]'k.isLt)
          (Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ hL0_rev)) =
        segment ℝ (Q[(τ k).val]'(τ k).isLt)
          (Q[((τ k).val + 1) % Q.length]'(Nat.mod_lt _ hL0)) := by
      intro k
      rw [hV0 k, hV1 k, segment_symm]
    let nxtR : Fin Q.reverse.length → Fin Q.reverse.length :=
      fun k => ⟨(k.val + 1) % Q.reverse.length, Nat.mod_lt _ hL0_rev⟩
    have hStep : ∀ k : Fin Q.reverse.length,
        ((τ (nxtR k)).val + 1) % Q.length = (τ k).val := by
      intro k
      have hk : k.val < Q.length := by simpa only [List.length_reverse] using k.isLt
      have hnx : (nxtR k).val = (k.val + 1) % Q.length := by
        dsimp [nxtR]
        exact hmod_rev (k.val + 1)
      change ((if (nxtR k).val + 1 < Q.length then Q.length - 2 - (nxtR k).val else Q.length - 1) + 1) % Q.length =
        if k.val + 1 < Q.length then Q.length - 2 - k.val else Q.length - 1
      rw [hnx]
      by_cases hk2 : k.val + 2 < Q.length
      · have hk1 : k.val + 1 < Q.length := by omega
        rw [Nat.mod_eq_of_lt hk1]
        have hlt2 : (k.val + 1) + 1 < Q.length := hk2
        simp only [hlt2, hk1, ↓reduceIte]
        have hmod : Q.length - 2 - (k.val + 1) + 1 < Q.length := by omega
        rw [Nat.mod_eq_of_lt hmod]
        omega
      · by_cases hk1 : k.val + 1 < Q.length
        · rw [Nat.mod_eq_of_lt hk1]
          have hnot : ¬ ((k.val + 1) + 1 < Q.length) := hk2
          simp only [hnot, hk1, ↓reduceIte]
          have heqL : Q.length - 1 + 1 = Q.length := by omega
          rw [heqL, Nat.mod_self]
          omega
        · have hmod0 : (k.val + 1) % Q.length = 0 := by
            have heq1 : k.val + 1 = Q.length := by omega
            rw [heq1, Nat.mod_self]
          rw [hmod0]
          have h0lt : 0 + 1 < Q.length := by omega
          simp only [h0lt, hk1, ↓reduceIte]
          have hmod : Q.length - 2 - 0 + 1 < Q.length := by omega
          rw [Nat.mod_eq_of_lt hmod]
          omega
    refine ⟨by simpa only [List.length_reverse] using hL3, ?_, ?_, ?_⟩
    · intro k
      rw [hV0 k, hV1 k]
      exact (hSimple.2.1 (τ k)).symm
    · intro k
      let j : Fin Q.length := τ (nxtR k)
      have hj1 : (j.val + 1) % Q.length = (τ k).val := hStep k
      have hj2 : (j.val + 2) % Q.length = ((τ k).val + 1) % Q.length := by
        rw [← hj1, hModAdd1 Q.length j.val]
      have hSeg1 :
          segment ℝ (Q.reverse[k.val]'k.isLt)
            (Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
          segment ℝ (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
            (Q[(j.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
        rw [hSeg k]
        congr 1
        · exact hGetEq Q _ _ _ _ hj1.symm
        · exact hGetEq Q _ _ _ _ hj2.symm
      have hSeg2 :
          segment ℝ
            (Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
            (Q.reverse[(k.val + 2) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
          segment ℝ (Q[j.val]'j.isLt)
            (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
        have hk2_eq : (k.val + 2) % Q.reverse.length = ((nxtR k).val + 1) % Q.reverse.length :=
          (hModAdd1 Q.reverse.length k.val).symm
        have hEnd2 :
            Q.reverse[(k.val + 2) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            Q.reverse[((nxtR k).val + 1) % Q.reverse.length]'(Nat.mod_lt _ hL0_rev) :=
          hGetEq Q.reverse _ _ _ _ hk2_eq
        rw [hEnd2]
        exact hSeg (nxtR k)
      have hMid :
          Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) := by
        rw [hV1 k]
        exact hGetEq Q _ _ _ _ hj1.symm
      rw [hSeg1, hSeg2, hMid, Set.inter_comm]
      exact hSimple.2.2.1 j
    · intro k₁ k₂ hne hne12 hne21
      rw [hSeg k₁, hSeg k₂]
      apply hSimple.2.2.2 (τ k₁) (τ k₂)
      · intro hEq
        exact hne (congrArg Fin.val (τ.injective (Fin.ext hEq)))
      · intro hEq
        have hEq' : ((τ k₁).val + 1) % Q.length = ((τ (nxtR k₂)).val + 1) % Q.length :=
          hEq.trans (hStep k₂).symm
        have hVal := hNextInj (τ k₁).isLt (τ (nxtR k₂)).isLt hEq'
        have hk_eq : k₁ = nxtR k₂ := τ.injective (Fin.ext hVal)
        exact hne21 (congrArg Fin.val hk_eq).symm
      · intro hEq
        have hEq' : ((τ k₂).val + 1) % Q.length = ((τ (nxtR k₁)).val + 1) % Q.length :=
          hEq.trans (hStep k₁).symm
        have hVal := hNextInj (τ k₂).isLt (τ (nxtR k₁)).isLt hEq'
        have hk_eq : k₂ = nxtR k₁ := τ.injective (Fin.ext hVal)
        exact hne12 (congrArg Fin.val hk_eq).symm

  let negY : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)
  have hNegY_inv : ∀ p : ℝ × ℝ, negY (negY p) = p := by
    intro p; ext <;> dsimp [negY] <;> ring
  have hNegY_inj : Function.Injective negY :=
    Function.LeftInverse.injective hNegY_inv
  have hNegY_seg : ∀ a b : ℝ × ℝ, segment ℝ (negY a) (negY b) = negY '' segment ℝ a b := by
    intro a b
    rw [segment_eq_image, segment_eq_image, ← Set.image_comp]
    refine Set.image_congr fun θ _ => ?_
    ext <;> dsimp [Function.comp, negY] <;> ring

  have hMapNegY_simple : ∀ (P : List (ℝ × ℝ)),
      IsSimplePoly2D P → IsSimplePoly2D (P.map negY) := by
    intro P hSimple
    have hL : (P.map negY).length = P.length := List.length_map _
    refine ⟨by rw [hL]; exact hSimple.1, ?_, ?_, ?_⟩
    · intro i
      let i' : Fin P.length := ⟨i.val, by rw [← hL]; exact i.isLt⟩
      have h1 : (P.map negY)[i.val]'i.isLt = negY (P[i'.val]'i'.isLt) := by simp [i']
      have h2 : (P.map negY)[(i.val + 1) % (P.map negY).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          negY (P[(i'.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) := by
        simp [i', hL]
      rw [h1, h2]
      intro hEq
      exact hSimple.2.1 i' (hNegY_inj hEq)
    · intro i q hq
      let i' : Fin P.length := ⟨i.val, by rw [← hL]; exact i.isLt⟩
      have hSeg1 : segment ℝ ((P.map negY)[i.val]'i.isLt)
          ((P.map negY)[(i.val + 1) % (P.map negY).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          negY '' segment ℝ (P[i'.val]'i'.isLt)
            (P[(i'.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) := by
        rw [← hNegY_seg]; simp [i', hL]
      have hSeg2 : segment ℝ
          ((P.map negY)[(i.val + 1) % (P.map negY).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
          ((P.map negY)[(i.val + 2) % (P.map negY).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          negY '' segment ℝ
            (P[(i'.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)))
            (P[(i'.val + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) := by
        rw [← hNegY_seg]; simp [i', hL]
      rw [hSeg1, hSeg2] at hq
      rcases hq with ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, hEq⟩⟩
      have hp12 : p₁ = p₂ := hNegY_inj hEq.symm
      rw [← hp12] at hp₂
      have hp_eq : p₁ = P[(i'.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) :=
        hSimple.2.2.1 i' ⟨hp₁, hp₂⟩
      rw [Set.mem_singleton_iff, hp_eq]
      simp [i', hL]
    · intro i j hne hne12 hne21
      let i' : Fin P.length := ⟨i.val, by rw [← hL]; exact i.isLt⟩
      let j' : Fin P.length := ⟨j.val, by rw [← hL]; exact j.isLt⟩
      rw [Set.disjoint_left]
      intro q hqi hqj
      have hSeg1 : segment ℝ ((P.map negY)[i.val]'i.isLt)
          ((P.map negY)[(i.val + 1) % (P.map negY).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          negY '' segment ℝ (P[i'.val]'i'.isLt)
            (P[(i'.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) := by
        rw [← hNegY_seg]; simp [i', hL]
      have hSeg2 : segment ℝ ((P.map negY)[j.val]'j.isLt)
          ((P.map negY)[(j.val + 1) % (P.map negY).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) =
          negY '' segment ℝ (P[j'.val]'j'.isLt)
            (P[(j'.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt))) := by
        rw [← hNegY_seg]; simp [j', hL]
      rw [hSeg1] at hqi
      rw [hSeg2] at hqj
      rcases hqi with ⟨p₁, hp₁, rfl⟩
      rcases hqj with ⟨p₂, hp₂, hEq⟩
      have hp12 : p₁ = p₂ := hNegY_inj hEq.symm
      rw [← hp12] at hp₂
      have hDisj := hSimple.2.2.2 i' j' hne (by simpa [i', j', hL] using hne12)
        (by simpa [i', j', hL] using hne21)
      exact Set.disjoint_left.mp hDisj hp₁ hp₂

  have hSegHoriz : ∀ (xa xb y : ℝ), xa ≤ xb →
      segment ℝ (xa, y) (xb, y) = {p : ℝ × ℝ | p.1 ∈ Set.Icc xa xb ∧ p.2 = y} := by
    intro xa xb y hle
    rw [segment_eq_image]
    ext p
    rw [Set.mem_image]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change xa ≤ (1 - θ) * xa + θ * xb; nlinarith
      · change (1 - θ) * xa + θ * xb ≤ xb; nlinarith
      · change (1 - θ) * y + θ * y = y; ring
    · rintro ⟨⟨hx1, hx2⟩, hpy⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        ext <;> dsimp <;> linarith
      · have hpos : 0 < xb - xa := by linarith
        refine ⟨(p.1 - xa) / (xb - xa), ⟨div_nonneg (by linarith) (le_of_lt hpos),
          (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
        ext <;> dsimp
        · field_simp [ne_of_gt hpos]; ring
        · rw [hpy]; ring

  have hSegVert : ∀ (x ya yb : ℝ), ya ≤ yb →
      segment ℝ (x, ya) (x, yb) = {p : ℝ × ℝ | p.1 = x ∧ p.2 ∈ Set.Icc ya yb} := by
    intro x ya yb hle
    rw [segment_eq_image]
    ext p
    rw [Set.mem_image]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      refine ⟨?_, ⟨?_, ?_⟩⟩
      · change (1 - θ) * x + θ * x = x; ring
      · change ya ≤ (1 - θ) * ya + θ * yb; nlinarith
      · change (1 - θ) * ya + θ * yb ≤ yb; nlinarith
    · rintro ⟨hpx, ⟨hy1, hy2⟩⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        ext <;> dsimp <;> linarith
      · have hpos : 0 < yb - ya := by linarith
        refine ⟨(p.2 - ya) / (yb - ya), ⟨div_nonneg (by linarith) (le_of_lt hpos),
          (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
        ext <;> dsimp
        · rw [hpx]; ring
        · field_simp [ne_of_gt hpos]; ring

  have hCrossHoriz : ∀ (xa xb y : ℝ) (p : ℝ × ℝ),
      edgeCrossInt (xa, y) (xb, y) p = 0 := by
    intro xa xb y p
    unfold edgeCrossInt
    dsimp only
    have hfalse : ¬ (y ≤ p.2 ∧ p.2 < y) := fun h => by linarith [h.1, h.2]
    rw [if_neg hfalse, if_neg hfalse]

  have hCrossVertUp : ∀ (x ya yb : ℝ), ya < yb → ∀ (p : ℝ × ℝ),
      edgeCrossInt (x, ya) (x, yb) p =
        if ya ≤ p.2 ∧ p.2 < yb ∧ p.1 < x then 1 else 0 := by
    intro x ya yb hy p
    unfold edgeCrossInt
    dsimp only
    by_cases h_in : ya ≤ p.2 ∧ p.2 < yb
    · rw [if_pos h_in]
      by_cases hx : p.1 < x
      · have hmul : (p.1 - x) * (yb - ya) < (x - x) * (p.2 - ya) := by nlinarith
        rw [if_pos hmul, if_pos ⟨h_in.1, h_in.2, hx⟩]
      · have hmul : ¬ ((p.1 - x) * (yb - ya) < (x - x) * (p.2 - ya)) := by nlinarith
        rw [if_neg hmul, if_neg (fun h => hx h.2.2)]
    · rw [if_neg h_in]
      have h_rev : ¬ (yb ≤ p.2 ∧ p.2 < ya) := fun hr => by linarith [hr.1, hr.2]
      rw [if_neg h_rev, if_neg (fun h => h_in ⟨h.1, h.2.1⟩)]

  have hwRayRange : ∀ (Q : List (ℝ × ℝ)) (p : ℝ × ℝ), 0 < Q.length →
      wRay Q p = ∑ k ∈ Finset.range Q.length,
        edgeCrossInt (Q.getD k (0, 0)) (Q.getD ((k + 1) % Q.length) (0, 0)) p := by
    intro Q p hpos
    unfold wRay
    rw [← Fin.sum_univ_def, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < Q.length := Finset.mem_range.mp hk
    have hkn : (k + 1) % Q.length < Q.length := Nat.mod_lt _ hpos
    rw [dif_pos hk', List.getD_eq_getElem Q (0, 0) hk', List.getD_eq_getElem Q (0, 0) hkn]

  
  
  
  have hy_lt : y_lo < y_hi := by linarith
  have hx_le : x₀ ≤ x₀ + 1 := by linarith
  have hy_le : y_lo ≤ y_hi := le_of_lt hy_lt

  have hR_seg0 : segment ℝ (x₀, y_lo) (x₀ + 1, y_lo) =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc x₀ (x₀ + 1) ∧ p.2 = y_lo} :=
    hSegHoriz x₀ (x₀ + 1) y_lo hx_le
  have hR_seg1 : segment ℝ (x₀ + 1, y_lo) (x₀ + 1, y_hi) =
      {p : ℝ × ℝ | p.1 = x₀ + 1 ∧ p.2 ∈ Set.Icc y_lo y_hi} :=
    hSegVert (x₀ + 1) y_lo y_hi hy_le
  have hR_seg2 : segment ℝ (x₀ + 1, y_hi) (x₀, y_hi) =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc x₀ (x₀ + 1) ∧ p.2 = y_hi} := by
    rw [segment_symm, hSegHoriz x₀ (x₀ + 1) y_hi hx_le]
  have hR_seg3 : segment ℝ (x₀, y_hi) (x₀, y_lo) =
      {p : ℝ × ℝ | p.1 = x₀ ∧ p.2 ∈ Set.Icc y_lo y_hi} := by
    rw [segment_symm, hSegVert x₀ y_lo y_hi hy_le]

  have hR_len : R_box.length = 4 := rfl
  have hR_get0 : ∀ h : 0 < R_box.length, R_box[0]'h = (x₀, y_lo) := fun _ => rfl
  have hR_get1 : ∀ h : 1 < R_box.length, R_box[1]'h = (x₀ + 1, y_lo) := fun _ => rfl
  have hR_get2 : ∀ h : 2 < R_box.length, R_box[2]'h = (x₀ + 1, y_hi) := fun _ => rfl
  have hR_get3 : ∀ h : 3 < R_box.length, R_box[3]'h = (x₀, y_hi) := fun _ => rfl
  have hR_seg_at : ∀ (k : ℕ) (hk : k < R_box.length),
      let seg := segment ℝ (R_box[k]'hk)
        (R_box[(k + 1) % R_box.length]'(Nat.mod_lt _ (by omega)))
      (k = 0 → seg = {p : ℝ × ℝ | p.1 ∈ Set.Icc x₀ (x₀ + 1) ∧ p.2 = y_lo}) ∧
      (k = 1 → seg = {p : ℝ × ℝ | p.1 = x₀ + 1 ∧ p.2 ∈ Set.Icc y_lo y_hi}) ∧
      (k = 2 → seg = {p : ℝ × ℝ | p.1 ∈ Set.Icc x₀ (x₀ + 1) ∧ p.2 = y_hi}) ∧
      (k = 3 → seg = {p : ℝ × ℝ | p.1 = x₀ ∧ p.2 ∈ Set.Icc y_lo y_hi}) := by
    intro k hk seg
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      have hmod : (0 + 1) % R_box.length = 1 := rfl
      dsimp [seg]
      rw [hR_get0 hk, hGetEq R_box _ 1 _ (by omega) hmod, hR_get1 _, hR_seg0]
    · rintro rfl
      have hmod : (1 + 1) % R_box.length = 2 := rfl
      dsimp [seg]
      rw [hR_get1 hk, hGetEq R_box _ 2 _ (by omega) hmod, hR_get2 _, hR_seg1]
    · rintro rfl
      have hmod : (2 + 1) % R_box.length = 3 := rfl
      dsimp [seg]
      rw [hR_get2 hk, hGetEq R_box _ 3 _ (by omega) hmod, hR_get3 _, hR_seg2]
    · rintro rfl
      have hmod : (3 + 1) % R_box.length = 0 := by rw [hR_len]
      dsimp [seg]
      rw [hR_get3 hk, hGetEq R_box _ 0 _ (by omega) hmod, hR_get0 _, hR_seg3]

  have hEdge_R : polyEdgeSet2D R_box =
      {p : ℝ × ℝ | (p.1 ∈ Set.Icc x₀ (x₀ + 1) ∧ (p.2 = y_lo ∨ p.2 = y_hi)) ∨
        ((p.1 = x₀ ∨ p.1 = x₀ + 1) ∧ p.2 ∈ Set.Icc y_lo y_hi)} := by
    unfold polyEdgeSet2D
    ext p
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hi⟩
      have hi4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
      rcases hi4 with h0 | h1 | h2 | h3
      · rw [(hR_seg_at i.val i.isLt).1 h0] at hi
        exact Or.inl ⟨hi.1, Or.inl hi.2⟩
      · rw [(hR_seg_at i.val i.isLt).2.1 h1] at hi
        exact Or.inr ⟨Or.inr hi.1, hi.2⟩
      · rw [(hR_seg_at i.val i.isLt).2.2.1 h2] at hi
        exact Or.inl ⟨hi.1, Or.inr hi.2⟩
      · rw [(hR_seg_at i.val i.isLt).2.2.2 h3] at hi
        exact Or.inr ⟨Or.inl hi.1, hi.2⟩
    · rintro (⟨hx, hpy | hpy⟩ | ⟨hpx | hpx, hy⟩)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [(hR_seg_at 0 (by omega)).1 rfl]; exact ⟨hx, hpy⟩
      · refine ⟨⟨2, by omega⟩, ?_⟩
        rw [(hR_seg_at 2 (by omega)).2.2.1 rfl]; exact ⟨hx, hpy⟩
      · refine ⟨⟨3, by omega⟩, ?_⟩
        rw [(hR_seg_at 3 (by omega)).2.2.2 rfl]; exact ⟨hpx, hy⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [(hR_seg_at 1 (by omega)).2.1 rfl]; exact ⟨hpx, hy⟩

  have hSimple_R : IsSimplePoly2D R_box := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      have hi4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
      rcases hi4 with h0 | h1 | h2 | h3
      · have hm : (i.val + 1) % R_box.length = 1 := by rw [h0]; rfl
        rw [hGetEq R_box i.val 0 i.isLt (by omega) h0, hR_get0 _,
          hGetEq R_box _ 1 _ (by omega) hm, hR_get1 _]
        intro h; have := congrArg Prod.fst h; dsimp at this; linarith
      · have hm : (i.val + 1) % R_box.length = 2 := by rw [h1]; rfl
        rw [hGetEq R_box i.val 1 i.isLt (by omega) h1, hR_get1 _,
          hGetEq R_box _ 2 _ (by omega) hm, hR_get2 _]
        intro h; have := congrArg Prod.snd h; dsimp at this; linarith
      · have hm : (i.val + 1) % R_box.length = 3 := by rw [h2]; rfl
        rw [hGetEq R_box i.val 2 i.isLt (by omega) h2, hR_get2 _,
          hGetEq R_box _ 3 _ (by omega) hm, hR_get3 _]
        intro h; have := congrArg Prod.fst h; dsimp at this; linarith
      · have hm : (i.val + 1) % R_box.length = 0 := by rw [h3, hR_len]
        rw [hGetEq R_box i.val 3 i.isLt (by omega) h3, hR_get3 _,
          hGetEq R_box _ 0 _ (by omega) hm, hR_get0 _]
        intro h; have := congrArg Prod.snd h; dsimp at this; linarith
    · intro i p hp
      rw [Set.mem_singleton_iff]
      have hi4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
      have h2_eq : R_box[(i.val + 2) % R_box.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          R_box[((i.val + 1) % R_box.length + 1) % R_box.length]'(Nat.mod_lt _ (by omega)) :=
        hGetEq R_box _ _ _ _ (hModAdd1 R_box.length i.val).symm
      rw [h2_eq] at hp
      rcases hi4 with h0 | h1 | h2 | h3
      · have hm : (i.val + 1) % R_box.length = 1 := by rw [h0]; rfl
        rw [(hR_seg_at i.val i.isLt).1 h0,
          (hR_seg_at ((i.val + 1) % R_box.length) (Nat.mod_lt _ (by omega))).2.1 hm] at hp
        rw [hGetEq R_box _ 1 _ (by omega) hm, hR_get1 _]
        exact Prod.ext hp.2.1 hp.1.2
      · have hm : (i.val + 1) % R_box.length = 2 := by rw [h1]; rfl
        rw [(hR_seg_at i.val i.isLt).2.1 h1,
          (hR_seg_at ((i.val + 1) % R_box.length) (Nat.mod_lt _ (by omega))).2.2.1 hm] at hp
        rw [hGetEq R_box _ 2 _ (by omega) hm, hR_get2 _]
        exact Prod.ext hp.1.1 hp.2.2
      · have hm : (i.val + 1) % R_box.length = 3 := by rw [h2]; rfl
        rw [(hR_seg_at i.val i.isLt).2.2.1 h2,
          (hR_seg_at ((i.val + 1) % R_box.length) (Nat.mod_lt _ (by omega))).2.2.2 hm] at hp
        rw [hGetEq R_box _ 3 _ (by omega) hm, hR_get3 _]
        exact Prod.ext hp.2.1 hp.1.2
      · have hm : (i.val + 1) % R_box.length = 0 := by rw [h3, hR_len]
        rw [(hR_seg_at i.val i.isLt).2.2.2 h3,
          (hR_seg_at ((i.val + 1) % R_box.length) (Nat.mod_lt _ (by omega))).1 hm] at hp
        rw [hGetEq R_box _ 0 _ (by omega) hm, hR_get0 _]
        exact Prod.ext hp.1.1 hp.2.2
    · intro i j hne hne12 hne21
      rw [Set.disjoint_left]
      intro p hpi hpj
      have hne12' : (i.val + 1) % 4 ≠ j.val := hne12
      have hne21' : (j.val + 1) % 4 ≠ i.val := hne21
      have hi4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
      have hj4 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by have := j.isLt; omega
      rcases hi4 with hi0 | hi1 | hi2 | hi3 <;>
        rcases hj4 with hj0 | hj1 | hj2 | hj3 <;> try omega
      · rw [(hR_seg_at i.val i.isLt).1 hi0] at hpi
        rw [(hR_seg_at j.val j.isLt).2.2.1 hj2] at hpj
        linarith [hpi.2, hpj.2]
      · rw [(hR_seg_at i.val i.isLt).2.1 hi1] at hpi
        rw [(hR_seg_at j.val j.isLt).2.2.2 hj3] at hpj
        linarith [hpi.1, hpj.1]
      · rw [(hR_seg_at i.val i.isLt).2.2.1 hi2] at hpi
        rw [(hR_seg_at j.val j.isLt).1 hj0] at hpj
        linarith [hpi.2, hpj.2]
      · rw [(hR_seg_at i.val i.isLt).2.2.2 hi3] at hpi
        rw [(hR_seg_at j.val j.isLt).2.1 hj1] at hpj
        linarith [hpi.1, hpj.1]

  have hwRay_R : ∀ p : ℝ × ℝ,
      wRay R_box p = if x₀ ≤ p.1 ∧ p.1 < x₀ + 1 ∧ y_lo ≤ p.2 ∧ p.2 < y_hi then 1 else 0 := by
    intro p
    have hEq4 : wRay R_box p =
        edgeCrossInt (x₀, y_lo) (x₀ + 1, y_lo) p +
        edgeCrossInt (x₀ + 1, y_lo) (x₀ + 1, y_hi) p +
        edgeCrossInt (x₀ + 1, y_hi) (x₀, y_hi) p +
        edgeCrossInt (x₀, y_hi) (x₀, y_lo) p := by
      rw [hwRayRange R_box p (by simp [R_box])]
      change ∑ k ∈ Finset.range 4, _ = _
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      simp [R_box]
    rw [hEq4, hCrossHoriz, hCrossHoriz, hWind_rev (x₀, y_lo) (x₀, y_hi) p,
      hCrossVertUp (x₀ + 1) y_lo y_hi hy_lt p, hCrossVertUp x₀ y_lo y_hi hy_lt p]
    by_cases hy : y_lo ≤ p.2 ∧ p.2 < y_hi
    · rcases lt_or_ge p.1 x₀ with hx0 | hx0
      · have hx1 : p.1 < x₀ + 1 := by linarith
        rw [if_pos ⟨hy.1, hy.2, hx1⟩, if_pos ⟨hy.1, hy.2, hx0⟩,
          if_neg (fun h => by linarith [h.1])]
        norm_num
      · by_cases hx1 : p.1 < x₀ + 1
        · rw [if_pos ⟨hy.1, hy.2, hx1⟩, if_neg (fun h => by linarith [h.2.2]),
            if_pos ⟨hx0, hx1, hy.1, hy.2⟩]
          norm_num
        · rw [if_neg (fun h => hx1 h.2.2), if_neg (fun h => by linarith [h.2.2]),
            if_neg (fun h => hx1 h.2.1)]
          norm_num
    · rw [if_neg (fun h => hy ⟨h.1, h.2.1⟩), if_neg (fun h => hy ⟨h.1, h.2.1⟩),
        if_neg (fun h => hy h.2.2)]
      norm_num

  have hInt_R : jordanInt2D R_box =
      {p : ℝ × ℝ | p.1 ∈ Set.Ioo x₀ (x₀ + 1) ∧ p.2 ∈ Set.Ioo y_lo y_hi} := by
    ext p
    simp only [jordanInt2D, hEdge_R, hwRay_R, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨h_not_edge, hw_ne⟩
      split_ifs at hw_ne with h_in
      · rcases h_in with ⟨hx0, hx1, hy0, hy1⟩
        have hx_ne0 : p.1 ≠ x₀ := fun h =>
          h_not_edge (Or.inr ⟨Or.inl h, ⟨hy0, le_of_lt hy1⟩⟩)
        have hy_ne0 : p.2 ≠ y_lo := fun h =>
          h_not_edge (Or.inl ⟨⟨hx0, le_of_lt hx1⟩, Or.inl h⟩)
        exact ⟨⟨lt_of_le_of_ne hx0 hx_ne0.symm, hx1⟩, ⟨lt_of_le_of_ne hy0 hy_ne0.symm, hy1⟩⟩
      · exact (hw_ne rfl).elim
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      refine ⟨?_, ?_⟩
      · rintro (⟨_, hylo | hyhi⟩ | ⟨hxlo | hxhi, _⟩) <;> linarith
      · rw [if_pos ⟨le_of_lt hx0, hx1, le_of_lt hy0, hy1⟩]
        decide

  have hDisk_R : jordanDisk2D R_box =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc x₀ (x₀ + 1) ∧ p.2 ∈ Set.Icc y_lo y_hi} := by
    ext p
    simp only [jordanDisk2D, hEdge_R, hInt_R, Set.mem_union, Set.mem_setOf_eq,
      Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ((⟨hx, hpy | hpy⟩ | ⟨hpx | hpx, hy⟩) | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩)
      · exact ⟨hx, by rw [hpy]; exact ⟨le_rfl, hy_le⟩⟩
      · exact ⟨hx, by rw [hpy]; exact ⟨hy_le, le_rfl⟩⟩
      · exact ⟨by rw [hpx]; exact ⟨le_rfl, hx_le⟩, hy⟩
      · exact ⟨by rw [hpx]; exact ⟨hx_le, le_rfl⟩, hy⟩
      · exact ⟨⟨le_of_lt hx0, le_of_lt hx1⟩, ⟨le_of_lt hy0, le_of_lt hy1⟩⟩
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rcases eq_or_lt_of_le hx0 with h_eq | hx0'
      · exact Or.inl (Or.inr ⟨Or.inl h_eq.symm, ⟨hy0, hy1⟩⟩)
      · rcases eq_or_lt_of_le hx1 with h_eq | hx1'
        · exact Or.inl (Or.inr ⟨Or.inr h_eq, ⟨hy0, hy1⟩⟩)
        · rcases eq_or_lt_of_le hy0 with h_eq | hy0'
          · exact Or.inl (Or.inl ⟨⟨hx0, hx1⟩, Or.inl h_eq.symm⟩)
          · rcases eq_or_lt_of_le hy1 with h_eq | hy1'
            · exact Or.inl (Or.inl ⟨⟨hx0, hx1⟩, Or.inr h_eq⟩)
            · exact Or.inr ⟨⟨hx0', hx1'⟩, ⟨hy0', hy1'⟩⟩

  
  
  
  have hLastGet : ∀ (L : List ℝ) (v : ℝ), 2 ≤ L.length → L.getLast? = some v →
      ∀ hL : L.length - 1 < L.length, L[L.length - 1]'hL = v := by
    intro L v
    induction L with
    | nil => intro hlen; simp at hlen
    | cons a tl ih =>
      cases tl with
      | nil => intro hlen; simp at hlen
      | cons b rest =>
        cases rest with
        | nil =>
          intro _ hlast _
          simpa using hlast
        | cons c rest' =>
          intro _ hlast _
          exact ih (by simp) (by simpa using hlast) (by simp)

  have hSubdivList : ∀ (L : List ℝ), 2 ≤ L.length → List.Pairwise (· < ·) L →
      ∀ (h0 : 0 < L.length) (hL : L.length - 1 < L.length),
      ∀ u : ℝ, L[0]'h0 ≤ u → u ≤ L[L.length - 1]'hL →
      ∃ (i : ℕ) (hi : i + 1 < L.length),
        L[i]'(Nat.lt_of_succ_lt hi) ≤ u ∧ u ≤ L[i + 1]'hi := by
    intro L
    induction L with
    | nil => intro hlen; simp at hlen
    | cons a tl ih =>
      cases tl with
      | nil => intro hlen; simp at hlen
      | cons b rest =>
        cases rest with
        | nil =>
          intro _ _ _ _ u hu0 hu1
          exact ⟨0, by simp, hu0, hu1⟩
        | cons c rest' =>
          intro _ hpw _ hL u hu0 hu1
          rcases le_or_gt u b with hub | hbu
          · exact ⟨0, by simp, hu0, hub⟩
          · have hpw' : List.Pairwise (· < ·) (b :: c :: rest') := (List.pairwise_cons.mp hpw).2
            obtain ⟨j, hj, hj0, hj1⟩ := ih (by simp) hpw' (by simp) (by simp) u
              (le_of_lt hbu) (by simpa using hu1)
            exact ⟨j + 1, Nat.succ_lt_succ hj, hj0, hj1⟩

  have hTopSimpleGen : ∀ (x₀' y_lo' y_hi' y_star' : ℝ) (γ' : ℝ → ℝ × ℝ) (ts' : List ℝ),
      0 < y_hi' - y_lo' →
      y_star' ∈ Set.Ioo y_lo' y_hi' →
      2 ≤ ts'.length →
      List.Pairwise (· < ·) ts' →
      ts'.head? = some 0 →
      ts'.getLast? = some 1 →
      (∀ i : ℕ, ∀ hi : i + 1 < ts'.length,
        let t₀ := ts'[i]'(Nat.lt_of_succ_lt hi)
        let t₁ := ts'[i + 1]'hi
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          γ' ((1 - α) * t₀ + α * t₁) = (1 - α) • γ' t₀ + α • γ' t₁) →
      γ' 0 = (x₀', y_star') →
      γ' 1 = (x₀' + 1, y_star') →
      Set.InjOn γ' (Set.Icc (0 : ℝ) 1) →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (γ' u).1 ∈ Set.Ioo x₀' (x₀' + 1) ∧ (γ' u).2 ∈ Set.Ioo y_lo' y_hi') →
      IsSimplePoly2D ((ts'.map γ') ++ [(x₀' + 1, y_hi'), (x₀', y_hi')]) := by
    intro x₀' y_lo' y_hi' y_star' γ' ts' hy_pos' hystar' hlen' hpw' hhead' hlast'
      haff' hγ0' hγ1' hInj' hγ_int'
    let N := ts'.length
    have hN2 : 2 ≤ N := hlen'
    have hN0 : 0 < N := by omega
    have hNL : N - 1 < N := by omega
    have hts_lt : ∀ {a b : ℕ} (ha : a < N) (hb : b < N), a < b → ts'[a]'ha < ts'[b]'hb :=
      fun ha hb hab => List.pairwise_iff_getElem.mp hpw' _ _ ha hb hab
    have hts0 : ts'[0]'hN0 = 0 := by
      cases ts' with
      | nil => simp [N] at hN2
      | cons a tl => simpa using hhead'
    have htsL : ts'[N - 1]'hNL = 1 := hLastGet ts' 1 hlen' hlast' hNL
    have hts_mem : ∀ (k : ℕ) (hk : k < N), ts'[k]'hk ∈ Set.Icc (0 : ℝ) 1 := by
      intro k hk
      constructor
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [hts0]
        · linarith [hts_lt hN0 hk hk_pos, hts0]
      · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with hk_eq | hk_lt
        · have : ts'[k]'hk = ts'[N - 1]'hNL := hGetEq ts' k (N - 1) hk hNL hk_eq
          linarith [this, htsL]
        · linarith [hts_lt hk hNL hk_lt, htsL]
    have hγ_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (γ' u).2 < y_hi' ∧ ((γ' u).1 = x₀' ↔ u = 0) ∧ ((γ' u).1 = x₀' + 1 ↔ u = 1) := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [hγ0']
        exact ⟨hystar'.2, ⟨fun _ => rfl, fun _ => rfl⟩,
          ⟨fun h => by dsimp at h; linarith, fun h => by norm_num at h⟩⟩
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · rw [hγ1']
          exact ⟨hystar'.2, ⟨fun h => by dsimp at h; linarith, fun h => by norm_num at h⟩,
            ⟨fun _ => rfl, fun _ => rfl⟩⟩
        · obtain ⟨hux, huy⟩ := hγ_int' u ⟨hu0, hu1⟩
          exact ⟨huy.2,
            ⟨fun h => by linarith [hux.1], fun h => by linarith⟩,
            ⟨fun h => by linarith [hux.2], fun h => by linarith⟩⟩
    have hChordSeg : ∀ (k : ℕ) (hk : k + 1 < N),
        segment ℝ (γ' (ts'[k]'(Nat.lt_of_succ_lt hk))) (γ' (ts'[k + 1]'hk)) =
          γ' '' Set.Icc (ts'[k]'(Nat.lt_of_succ_lt hk)) (ts'[k + 1]'hk) := by
      intro k hk
      let t₀ := ts'[k]'(Nat.lt_of_succ_lt hk)
      let t₁ := ts'[k + 1]'hk
      have ht_lt : t₀ < t₁ := hts_lt (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
      rw [segment_eq_image]
      ext p
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩
        refine ⟨(1 - α) * t₀ + α * t₁, ⟨by nlinarith, by nlinarith⟩, ?_⟩
        exact haff' k hk α ⟨hα0, hα1⟩
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        have hpos : 0 < t₁ - t₀ := by linarith
        let α := (u - t₀) / (t₁ - t₀)
        have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩
        have hu_eq : (1 - α) * t₀ + α * t₁ = u := by
          dsimp [α]; field_simp [ne_of_gt hpos]; ring
        refine ⟨α, hα, ?_⟩
        rw [← haff' k hk α hα, hu_eq]
    let Q := (ts'.map γ') ++ [(x₀' + 1, y_hi'), (x₀', y_hi')]
    have hQ_len : Q.length = N + 2 := by simp [Q, N]
    have hQ_get_lt : ∀ (k : ℕ) (hkQ : k < Q.length) (hkN : k < N),
        Q[k]'hkQ = γ' (ts'[k]'hkN) := by
      intro k hkQ hkN
      dsimp [Q]
      rw [List.getElem_append_left (by simpa [N] using hkN), List.getElem_map]
    have hQ_get_N : ∀ (hkQ : N < Q.length), Q[N]'hkQ = (x₀' + 1, y_hi') := by
      intro hkQ
      dsimp [Q]
      rw [List.getElem_append_right (by simp [N])]
      simp [N]
    have hQ_get_N1 : ∀ (hkQ : N + 1 < Q.length), Q[N + 1]'hkQ = (x₀', y_hi') := by
      intro hkQ
      dsimp [Q]
      rw [List.getElem_append_right (by simp [N])]
      have h1 : N + 1 - (ts'.map γ').length = 1 := by simp [N]
      rw [hGetEq [(x₀' + 1, y_hi'), (x₀', y_hi')] _ 1 _ (by simp) h1]
      rfl
    have hEdgeTop : ∀ (k : ℕ) (hkQ : k < Q.length),
        let seg := segment ℝ (Q[k]'hkQ)
          (Q[(k + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkQ)))
        (∀ hk1 : k + 1 < N,
          seg = γ' '' Set.Icc (ts'[k]'(Nat.lt_of_succ_lt hk1)) (ts'[k + 1]'hk1)) ∧
        (k = N - 1 → seg = {p : ℝ × ℝ | p.1 = x₀' + 1 ∧ p.2 ∈ Set.Icc y_star' y_hi'}) ∧
        (k = N → seg = {p : ℝ × ℝ | p.1 ∈ Set.Icc x₀' (x₀' + 1) ∧ p.2 = y_hi'}) ∧
        (k = N + 1 → seg = {p : ℝ × ℝ | p.1 = x₀' ∧ p.2 ∈ Set.Icc y_star' y_hi'}) := by
      intro k hkQ seg
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hk1
        have hmod : (k + 1) % Q.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        have h0 : Q[k]'hkQ = γ' (ts'[k]'(Nat.lt_of_succ_lt hk1)) :=
          hQ_get_lt k hkQ (Nat.lt_of_succ_lt hk1)
        have h1 : Q[(k + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkQ)) =
            γ' (ts'[k + 1]'hk1) := by
          rw [hGetEq Q _ (k + 1) _ (by omega) hmod]
          exact hQ_get_lt (k + 1) _ hk1
        dsimp [seg]
        rw [h0, h1, hChordSeg k hk1]
      · rintro rfl
        have hmod : (N - 1 + 1) % Q.length = N := by
          have heq : N - 1 + 1 = N := by omega
          rw [heq, Nat.mod_eq_of_lt (by omega)]
        have h0 : Q[N - 1]'hkQ = (x₀' + 1, y_star') := by
          rw [hQ_get_lt (N - 1) hkQ hNL, htsL, hγ1']
        have h1 : Q[(N - 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkQ)) =
            (x₀' + 1, y_hi') := by
          rw [hGetEq Q _ N _ (by omega) hmod]
          exact hQ_get_N _
        dsimp [seg]
        rw [h0, h1, hSegVert (x₀' + 1) y_star' y_hi' (le_of_lt hystar'.2)]
      · rintro rfl
        have hmod : (N + 1) % Q.length = N + 1 := Nat.mod_eq_of_lt (by omega)
        have h0 : Q[N]'hkQ = (x₀' + 1, y_hi') := hQ_get_N hkQ
        have h1 : Q[(N + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkQ)) = (x₀', y_hi') := by
          rw [hGetEq Q _ (N + 1) _ (by omega) hmod]
          exact hQ_get_N1 _
        dsimp [seg]
        rw [h0, h1, segment_symm, hSegHoriz x₀' (x₀' + 1) y_hi' (by linarith)]
      · rintro rfl
        have hmod : (N + 1 + 1) % Q.length = 0 := by rw [hQ_len, Nat.mod_self]
        have h0 : Q[N + 1]'hkQ = (x₀', y_hi') := hQ_get_N1 hkQ
        have h1 : Q[(N + 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkQ)) =
            (x₀', y_star') := by
          rw [hGetEq Q _ 0 _ (by omega) hmod, hQ_get_lt 0 _ hN0, hts0, hγ0']
        dsimp [seg]
        rw [h0, h1, segment_symm, hSegVert x₀' y_star' y_hi' (le_of_lt hystar'.2)]
    refine ⟨by change 3 ≤ Q.length; omega, ?_, ?_, ?_⟩
    · intro k
      have hkL : k.val < N + 2 := by rw [← hQ_len]; exact k.isLt
      by_cases hk1 : k.val + 1 < N
      · have hmod : (k.val + 1) % Q.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hQ_get_lt k.val k.isLt (Nat.lt_of_succ_lt hk1),
          hGetEq Q _ (k.val + 1) _ (by omega) hmod,
          hQ_get_lt (k.val + 1) _ hk1]
        intro hEq
        have ht_eq := hInj' (hts_mem k.val (Nat.lt_of_succ_lt hk1)) (hts_mem (k.val + 1) hk1) hEq
        linarith [hts_lt (Nat.lt_of_succ_lt hk1) hk1 (Nat.lt_succ_self k.val)]
      · by_cases hk_eq1 : k.val = N - 1
        · have hmod : (k.val + 1) % Q.length = N := by
            have : k.val + 1 = N := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hGetEq Q k.val (N - 1) k.isLt (by omega) hk_eq1,
            hQ_get_lt (N - 1) _ hNL, htsL, hγ1',
            hGetEq Q _ N _ (by omega) hmod, hQ_get_N _]
          intro hEq
          have := congrArg Prod.snd hEq; dsimp at this; linarith [hystar'.2]
        · by_cases hk_eq2 : k.val = N
          · have hmod : (k.val + 1) % Q.length = N + 1 := by
              rw [hk_eq2, Nat.mod_eq_of_lt (by omega)]
            rw [hGetEq Q k.val N k.isLt (by omega) hk_eq2, hQ_get_N _,
              hGetEq Q _ (N + 1) _ (by omega) hmod, hQ_get_N1 _]
            intro hEq
            have := congrArg Prod.fst hEq; dsimp at this; linarith
          · have hk_eq3 : k.val = N + 1 := by omega
            have hmod : (k.val + 1) % Q.length = 0 := by
              have : k.val + 1 = Q.length := by omega
              rw [this, Nat.mod_self]
            rw [hGetEq Q k.val (N + 1) k.isLt (by omega) hk_eq3, hQ_get_N1 _,
              hGetEq Q _ 0 _ (by omega) hmod, hQ_get_lt 0 _ hN0, hts0, hγ0']
            intro hEq
            have := congrArg Prod.snd hEq; dsimp at this; linarith [hystar'.2]
    · intro k p hp
      have hkL : k.val < N + 2 := by rw [← hQ_len]; exact k.isLt
      rw [Set.mem_singleton_iff]
      by_cases hk2 : k.val + 2 < N
      · have hk1 : k.val + 1 < N := by omega
        have hmod1 : (k.val + 1) % Q.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hseg1 := (hEdgeTop k.val k.isLt).1 hk1
        have hseg2 : segment ℝ
            (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
            (Q[(k.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
            γ' '' Set.Icc (ts'[k.val + 1]'hk1) (ts'[k.val + 2]'hk2) := by
          have hmod2 : (k.val + 2) % Q.length = ((k.val + 1) % Q.length + 1) % Q.length :=
            (hModAdd1 Q.length k.val).symm
          rw [hGetEq Q ((k.val + 2) % Q.length) _
            (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
            (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) hmod2]
          have h := (hEdgeTop ((k.val + 1) % Q.length)
            (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).1 (by rw [hmod1]; exact hk2)
          simpa [hmod1] using h
        rw [hseg1, hseg2] at hp
        rcases hp with ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hEq⟩⟩
        have hu1_01 : u₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (hts_mem k.val (Nat.lt_of_succ_lt hk1)).1 hu₁.1,
           le_trans hu₁.2 (hts_mem (k.val + 1) hk1).2⟩
        have hu2_01 : u₂ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (hts_mem (k.val + 1) hk1).1 hu₂.1,
           le_trans hu₂.2 (hts_mem (k.val + 2) hk2).2⟩
        have hu_eq : u₁ = u₂ := hInj' hu1_01 hu2_01 hEq.symm
        have hu_mid : u₁ = ts'[k.val + 1]'hk1 := by linarith [hu₁.2, hu₂.1]
        rw [hu_mid, hGetEq Q _ (k.val + 1) _ (by omega) hmod1,
          hQ_get_lt (k.val + 1) _ hk1]
      · by_cases hk_eq0 : k.val + 2 = N
        · have hk1 : k.val + 1 < N := by omega
          have hmod1 : (k.val + 1) % Q.length = N - 1 := by
            have : k.val + 1 = N - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have hseg1 := (hEdgeTop k.val k.isLt).1 hk1
          have hseg2 : segment ℝ
              (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
              (Q[(k.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
              {q : ℝ × ℝ | q.1 = x₀' + 1 ∧ q.2 ∈ Set.Icc y_star' y_hi'} := by
            have hmod2 : (k.val + 2) % Q.length = ((k.val + 1) % Q.length + 1) % Q.length :=
              (hModAdd1 Q.length k.val).symm
            rw [hGetEq Q ((k.val + 2) % Q.length) _
              (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
              (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) hmod2]
            exact (hEdgeTop ((k.val + 1) % Q.length) _).2.1 hmod1
          rw [hseg1, hseg2] at hp
          rcases hp with ⟨⟨u, hu, rfl⟩, hx1, _⟩
          have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_trans (hts_mem k.val (Nat.lt_of_succ_lt hk1)).1 hu.1,
             le_trans hu.2 (hts_mem (k.val + 1) hk1).2⟩
          have hu1 : u = 1 := ((hγ_bounds u hu_01).2.2).mp hx1
          rw [hu1, hγ1', hGetEq Q _ (N - 1) _ (by omega) hmod1,
            hQ_get_lt (N - 1) _ hNL, htsL, hγ1']
        · by_cases hk_eq1 : k.val = N - 1
          · have hmod1 : (k.val + 1) % Q.length = N := by
              have : k.val + 1 = N := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have hseg1 := (hEdgeTop k.val k.isLt).2.1 hk_eq1
            have hseg2 : segment ℝ
                (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
                (Q[(k.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
                {q : ℝ × ℝ | q.1 ∈ Set.Icc x₀' (x₀' + 1) ∧ q.2 = y_hi'} := by
              have hmod2 : (k.val + 2) % Q.length = ((k.val + 1) % Q.length + 1) % Q.length :=
                (hModAdd1 Q.length k.val).symm
              rw [hGetEq Q ((k.val + 2) % Q.length) _
                (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
                (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) hmod2]
              exact (hEdgeTop ((k.val + 1) % Q.length) _).2.2.1 hmod1
            rw [hseg1, hseg2] at hp
            rw [hGetEq Q _ N _ (by omega) hmod1, hQ_get_N _]
            exact Prod.ext hp.1.1 hp.2.2
          · by_cases hk_eq2 : k.val = N
            · have hmod1 : (k.val + 1) % Q.length = N + 1 := by
                rw [hk_eq2, Nat.mod_eq_of_lt (by omega)]
              have hseg1 := (hEdgeTop k.val k.isLt).2.2.1 hk_eq2
              have hseg2 : segment ℝ
                  (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
                  (Q[(k.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
                  {q : ℝ × ℝ | q.1 = x₀' ∧ q.2 ∈ Set.Icc y_star' y_hi'} := by
                have hmod2 : (k.val + 2) % Q.length = ((k.val + 1) % Q.length + 1) % Q.length :=
                  (hModAdd1 Q.length k.val).symm
                rw [hGetEq Q ((k.val + 2) % Q.length) _
                  (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
                  (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) hmod2]
                exact (hEdgeTop ((k.val + 1) % Q.length) _).2.2.2 hmod1
              rw [hseg1, hseg2] at hp
              rw [hGetEq Q _ (N + 1) _ (by omega) hmod1, hQ_get_N1 _]
              exact Prod.ext hp.2.1 hp.1.2
            · have hk_eq3 : k.val = N + 1 := by omega
              have hmod1 : (k.val + 1) % Q.length = 0 := by
                have : k.val + 1 = Q.length := by omega
                rw [this, Nat.mod_self]
              have hseg1 := (hEdgeTop k.val k.isLt).2.2.2 hk_eq3
              have hseg2 : segment ℝ
                  (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
                  (Q[(k.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
                  γ' '' Set.Icc (ts'[0]'hN0) (ts'[1]'(by omega)) := by
                have hmod2 : (k.val + 2) % Q.length = ((k.val + 1) % Q.length + 1) % Q.length :=
                  (hModAdd1 Q.length k.val).symm
                rw [hGetEq Q ((k.val + 2) % Q.length) _
                  (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
                  (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) hmod2]
                have h := (hEdgeTop ((k.val + 1) % Q.length)
                  (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).1 (by rw [hmod1]; omega)
                simpa [hmod1] using h
              rw [hseg1, hseg2] at hp
              rcases hp with ⟨⟨hx0, _⟩, ⟨u, hu, rfl⟩⟩
              have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨le_trans (hts_mem 0 hN0).1 hu.1, le_trans hu.2 (hts_mem 1 (by omega)).2⟩
              have hu0 : u = 0 := ((hγ_bounds u hu_01).2.1).mp hx0
              rw [hu0, hGetEq Q _ 0 _ (by omega) hmod1, hQ_get_lt 0 _ hN0, hts0]
    · have hNonAdjLt : ∀ (i j : Fin Q.length),
          i.val < j.val →
          (i.val + 1) % Q.length ≠ j.val →
          (j.val + 1) % Q.length ≠ i.val →
          ∀ p : ℝ × ℝ,
            p ∈ segment ℝ (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) →
            p ∈ segment ℝ (Q[j.val]'j.isLt)
              (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
            False := by
        intro i j hij hne12 hne21 p hpi hpj
        have hjL : j.val < N + 2 := by rw [← hQ_len]; exact j.isLt
        have hi1_mod : (i.val + 1) % Q.length = i.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hi2 : i.val + 2 ≤ j.val := by rw [hi1_mod] at hne12; omega
        by_cases hj_ch : j.val + 1 < N
        · have hi_ch : i.val + 1 < N := by omega
          rw [(hEdgeTop i.val i.isLt).1 hi_ch] at hpi
          rw [(hEdgeTop j.val j.isLt).1 hj_ch] at hpj
          rcases hpi with ⟨u₁, hu₁, rfl⟩
          rcases hpj with ⟨u₂, hu₂, hEq⟩
          have hu1_01 : u₁ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_trans (hts_mem i.val (Nat.lt_of_succ_lt hi_ch)).1 hu₁.1,
             le_trans hu₁.2 (hts_mem (i.val + 1) hi_ch).2⟩
          have hu2_01 : u₂ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_trans (hts_mem j.val (Nat.lt_of_succ_lt hj_ch)).1 hu₂.1,
             le_trans hu₂.2 (hts_mem (j.val + 1) hj_ch).2⟩
          have hu_eq : u₁ = u₂ := hInj' hu1_01 hu2_01 hEq.symm
          have ht_lt : ts'[i.val + 1]'hi_ch < ts'[j.val]'(Nat.lt_of_succ_lt hj_ch) :=
            hts_lt hi_ch (Nat.lt_of_succ_lt hj_ch) (by omega)
          linarith [hu₁.2, hu₂.1]
        · by_cases hj_eq1 : j.val = N - 1
          · have hi_ch : i.val + 1 < N := by omega
            rw [(hEdgeTop i.val i.isLt).1 hi_ch] at hpi
            rw [(hEdgeTop j.val j.isLt).2.1 hj_eq1] at hpj
            rcases hpi with ⟨u, hu, rfl⟩
            have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨le_trans (hts_mem i.val (Nat.lt_of_succ_lt hi_ch)).1 hu.1,
               le_trans hu.2 (hts_mem (i.val + 1) hi_ch).2⟩
            have hu1 : u = 1 := ((hγ_bounds u hu_01).2.2).mp hpj.1
            have ht_lt : ts'[i.val + 1]'hi_ch < ts'[N - 1]'hNL :=
              hts_lt hi_ch hNL (by omega)
            linarith [hu.2, ht_lt, htsL]
          · by_cases hj_eq2 : j.val = N
            · have hi_ch : i.val + 1 < N := by omega
              rw [(hEdgeTop i.val i.isLt).1 hi_ch] at hpi
              rw [(hEdgeTop j.val j.isLt).2.2.1 hj_eq2] at hpj
              rcases hpi with ⟨u, hu, rfl⟩
              have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨le_trans (hts_mem i.val (Nat.lt_of_succ_lt hi_ch)).1 hu.1,
                 le_trans hu.2 (hts_mem (i.val + 1) hi_ch).2⟩
              linarith [(hγ_bounds u hu_01).1, hpj.2]
            · have hj_eq3 : j.val = N + 1 := by omega
              have hi_ne0 : i.val ≠ 0 := by
                intro hi0
                apply hne21
                have hj1_len : j.val + 1 = Q.length := by omega
                rw [hj1_len, Nat.mod_self]
                omega
              by_cases hi_ch : i.val + 1 < N
              · rw [(hEdgeTop i.val i.isLt).1 hi_ch] at hpi
                rw [(hEdgeTop j.val j.isLt).2.2.2 hj_eq3] at hpj
                rcases hpi with ⟨u, hu, rfl⟩
                have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨le_trans (hts_mem i.val (Nat.lt_of_succ_lt hi_ch)).1 hu.1,
                   le_trans hu.2 (hts_mem (i.val + 1) hi_ch).2⟩
                have hu0 : u = 0 := ((hγ_bounds u hu_01).2.1).mp hpj.1
                have ht_gt : ts'[0]'hN0 < ts'[i.val]'(Nat.lt_of_succ_lt hi_ch) :=
                  hts_lt hN0 (Nat.lt_of_succ_lt hi_ch) (Nat.pos_of_ne_zero hi_ne0)
                linarith [hu.1, ht_gt, hts0]
              · have hi_eq1 : i.val = N - 1 := by omega
                rw [(hEdgeTop i.val i.isLt).2.1 hi_eq1] at hpi
                rw [(hEdgeTop j.val j.isLt).2.2.2 hj_eq3] at hpj
                linarith [hpi.1, hpj.1]
      intro i j hne hne12 hne21
      rw [Set.disjoint_left]
      intro p hpi hpj
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hNonAdjLt i j hij hne12 hne21 p hpi hpj
      · exact hNonAdjLt j i hji hne21 hne12 p hpj hpi

  have hBotSimpleGen : ∀ (x₀' y_lo' y_hi' y_star' : ℝ) (γ' : ℝ → ℝ × ℝ) (ts' : List ℝ),
      0 < y_hi' - y_lo' →
      y_star' ∈ Set.Ioo y_lo' y_hi' →
      2 ≤ ts'.length →
      List.Pairwise (· < ·) ts' →
      ts'.head? = some 0 →
      ts'.getLast? = some 1 →
      (∀ i : ℕ, ∀ hi : i + 1 < ts'.length,
        let t₀ := ts'[i]'(Nat.lt_of_succ_lt hi)
        let t₁ := ts'[i + 1]'hi
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          γ' ((1 - α) * t₀ + α * t₁) = (1 - α) • γ' t₀ + α • γ' t₁) →
      γ' 0 = (x₀', y_star') →
      γ' 1 = (x₀' + 1, y_star') →
      Set.InjOn γ' (Set.Icc (0 : ℝ) 1) →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (γ' u).1 ∈ Set.Ioo x₀' (x₀' + 1) ∧ (γ' u).2 ∈ Set.Ioo y_lo' y_hi') →
      IsSimplePoly2D ([(x₀', y_lo'), (x₀' + 1, y_lo')] ++ (ts'.map γ').reverse) := by
    intro x₀' y_lo' y_hi' y_star' γ' ts' hy_pos' hystar' hlen' hpw' hhead' hlast'
      haff' hγ0' hγ1' hInj' hγ_int'
    have hTopNeg : IsSimplePoly2D
        ((ts'.map (negY ∘ γ')) ++ [(x₀' + 1, -y_lo'), (x₀', -y_lo')]) := by
      apply hTopSimpleGen x₀' (-y_hi') (-y_lo') (-y_star') (negY ∘ γ') ts'
      · linarith
      · exact ⟨by linarith [hystar'.2], by linarith [hystar'.1]⟩
      · exact hlen'
      · exact hpw'
      · exact hhead'
      · exact hlast'
      · intro i hi t₀ t₁ α hα
        dsimp only [Function.comp_apply, t₀, t₁]
        rw [haff' i hi α hα]
        ext <;> dsimp [negY] <;> ring
      · change negY (γ' 0) = _; rw [hγ0']
      · change negY (γ' 1) = _; rw [hγ1']
      · exact hNegY_inj.comp_injOn hInj'
      · intro u hu
        obtain ⟨hx, hy⟩ := hγ_int' u hu
        exact ⟨hx, ⟨by dsimp [negY]; linarith [hy.2], by dsimp [negY]; linarith [hy.1]⟩⟩
    have hSimpleRev := hRevSimple _ (hMapNegY_simple _ hTopNeg)
    have hListEq : (((ts'.map (negY ∘ γ')) ++ [(x₀' + 1, -y_lo'), (x₀', -y_lo')]).map negY).reverse =
        [(x₀', y_lo'), (x₀' + 1, y_lo')] ++ (ts'.map γ').reverse := by
      have hmap : (ts'.map (negY ∘ γ')).map negY = ts'.map γ' := by
        rw [List.map_map]
        refine List.map_congr_left fun t _ => ?_
        exact hNegY_inv (γ' t)
      rw [List.map_append, hmap]
      simp [negY, List.reverse_append]
    rwa [hListEq] at hSimpleRev

  
  
  
  have hJordanSplitGen : ∀ (γ' : ℝ → ℝ × ℝ) (ts' : List ℝ),
      2 ≤ ts'.length →
      List.Pairwise (· < ·) ts' →
      ts'.head? = some 0 →
      ts'.getLast? = some 1 →
      (∀ i : ℕ, ∀ hi : i + 1 < ts'.length,
        let t₀ := ts'[i]'(Nat.lt_of_succ_lt hi)
        let t₁ := ts'[i + 1]'hi
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          γ' ((1 - α) * t₀ + α * t₁) = (1 - α) • γ' t₀ + α • γ' t₁) →
      γ' 0 = (x₀, y_star) →
      γ' 1 = (x₀ + 1, y_star) →
      Set.InjOn γ' (Set.Icc (0 : ℝ) 1) →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (γ' u).1 ∈ Set.Ioo x₀ (x₀ + 1) ∧ (γ' u).2 ∈ Set.Ioo y_lo y_hi) →
      let Q_bot := [(x₀, y_lo), (x₀ + 1, y_lo)] ++ (ts'.map γ').reverse
      let Q_top := (ts'.map γ') ++ [(x₀ + 1, y_hi), (x₀, y_hi)]
      IsSimplePoly2D Q_bot ∧
      IsSimplePoly2D Q_top ∧
      (∀ x : ℝ × ℝ, wRay Q_bot x = 0 ∨ wRay Q_bot x = 1) ∧
      (∀ x : ℝ × ℝ, wRay Q_top x = 0 ∨ wRay Q_top x = 1) ∧
      jordanDisk2D Q_bot ∪ jordanDisk2D Q_top = jordanDisk2D R_box ∧
      jordanDisk2D Q_bot ∩ jordanDisk2D Q_top = γ' '' Set.Icc (0 : ℝ) 1 := by
    intro γ' ts' hlen' hpw' hhead' hlast' haff' hγ0' hγ1' hInj' hγ_int' Q_bot Q_top
    have hSimple_bot : IsSimplePoly2D Q_bot :=
      hBotSimpleGen x₀ y_lo y_hi y_star γ' ts' hy_pos hystar hlen' hpw' hhead' hlast'
        haff' hγ0' hγ1' hInj' hγ_int'
    have hSimple_top : IsSimplePoly2D Q_top :=
      hTopSimpleGen x₀ y_lo y_hi y_star γ' ts' hy_pos hystar hlen' hpw' hhead' hlast'
        haff' hγ0' hγ1' hInj' hγ_int'
    let N := ts'.length
    have hN2 : 2 ≤ N := hlen'
    have hN0 : 0 < N := by omega
    have hNL : N - 1 < N := by omega
    let K := N - 1
    have hK1 : 1 ≤ K := by omega
    have hNK : N = K + 1 := by omega
    have hts_lt : ∀ {a b : ℕ} (ha : a < N) (hb : b < N), a < b → ts'[a]'ha < ts'[b]'hb :=
      fun ha hb hab => List.pairwise_iff_getElem.mp hpw' _ _ ha hb hab
    have hts0 : ts'[0]'hN0 = 0 := by
      cases ts' with
      | nil => simp [N] at hN2
      | cons a tl => simpa using hhead'
    have htsL : ts'[N - 1]'hNL = 1 := hLastGet ts' 1 hlen' hlast' hNL
    have hts_mem : ∀ (k : ℕ) (hk : k < N), ts'[k]'hk ∈ Set.Icc (0 : ℝ) 1 := by
      intro k hk
      constructor
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [hts0]
        · linarith [hts_lt hN0 hk hk_pos, hts0]
      · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with hk_eq | hk_lt
        · have : ts'[k]'hk = ts'[N - 1]'hNL := hGetEq ts' k (N - 1) hk hNL hk_eq
          linarith [this, htsL]
        · linarith [hts_lt hk hNL hk_lt, htsL]
    have hγ_box : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (γ' u).1 ∈ Set.Icc x₀ (x₀ + 1) ∧ (γ' u).2 ∈ Set.Ioo y_lo y_hi ∧
        (x₀ < (γ' u).1 ∨ u = 0) := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [hγ0']
        exact ⟨⟨le_rfl, hx_le⟩, hystar, Or.inr rfl⟩
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · rw [hγ1']
          exact ⟨⟨hx_le, le_rfl⟩, hystar, Or.inl (by dsimp; linarith)⟩
        · obtain ⟨hx, hy⟩ := hγ_int' u ⟨hu0, hu1⟩
          exact ⟨⟨le_of_lt hx.1, le_of_lt hx.2⟩, hy, Or.inl hx.1⟩
    have hChordSeg : ∀ (k : ℕ) (hk : k + 1 < N),
        segment ℝ (γ' (ts'[k]'(Nat.lt_of_succ_lt hk))) (γ' (ts'[k + 1]'hk)) =
          γ' '' Set.Icc (ts'[k]'(Nat.lt_of_succ_lt hk)) (ts'[k + 1]'hk) := by
      intro k hk
      let t₀ := ts'[k]'(Nat.lt_of_succ_lt hk)
      let t₁ := ts'[k + 1]'hk
      have ht_lt : t₀ < t₁ := hts_lt (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
      rw [segment_eq_image]
      ext p
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩
        exact ⟨(1 - α) * t₀ + α * t₁, ⟨by nlinarith, by nlinarith⟩, haff' k hk α ⟨hα0, hα1⟩⟩
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        have hpos : 0 < t₁ - t₀ := by linarith
        let α := (u - t₀) / (t₁ - t₀)
        have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩
        have hu_eq : (1 - α) * t₀ + α * t₁ = u := by
          dsimp [α]; field_simp [ne_of_gt hpos]; ring
        refine ⟨α, hα, ?_⟩
        rw [← haff' k hk α hα, hu_eq]
    have hBotLen : Q_bot.length = N + 2 := by simp [Q_bot, N]
    have hTopLen : Q_top.length = N + 2 := by simp [Q_top, N]
    have hBotGet0 : ∀ h0 : 0 < Q_bot.length, Q_bot[0]'h0 = (x₀, y_lo) := fun _ => rfl
    have hBotGet1 : ∀ h1 : 1 < Q_bot.length, Q_bot[1]'h1 = (x₀ + 1, y_lo) := fun _ => rfl
    have hBotGetChord : ∀ (j : ℕ) (hj : j < N) (hjb : j + 2 < Q_bot.length),
        Q_bot[j + 2]'hjb = γ' (ts'[N - 1 - j]'(by omega)) := by
      intro j hj hjb
      dsimp [Q_bot]
      rw [List.getElem_reverse, List.getElem_map]
      exact congrArg γ' (hGetEq ts' _ _ _ _ (by simp [N]))
    have hTopGetChord : ∀ (k : ℕ) (hk : k < N) (hkt : k < Q_top.length),
        Q_top[k]'hkt = γ' (ts'[k]'hk) := by
      intro k hk hkt
      dsimp [Q_top]
      rw [List.getElem_append_left (by simpa [N] using hk), List.getElem_map]
    have hTopGetN : ∀ hk : N < Q_top.length, Q_top[N]'hk = (x₀ + 1, y_hi) := by
      intro hk
      dsimp [Q_top]
      rw [List.getElem_append_right (by simp [N])]
      simp [N]
    have hTopGetN1 : ∀ hk : N + 1 < Q_top.length, Q_top[N + 1]'hk = (x₀, y_hi) := by
      intro hk
      dsimp [Q_top]
      rw [List.getElem_append_right (by simp [N])]
      have h1 : N + 1 - (ts'.map γ').length = 1 := by simp [N]
      rw [hGetEq [(x₀ + 1, y_hi), (x₀, y_hi)] _ 1 _ (by simp) h1]
      rfl

    
    let Γ : Set (ℝ × ℝ) := γ' '' Set.Icc (0 : ℝ) 1
    have hEdge_top : polyEdgeSet2D Q_top =
        Γ ∪ {p : ℝ × ℝ | p.1 = x₀ + 1 ∧ p.2 ∈ Set.Icc y_star y_hi} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Icc x₀ (x₀ + 1) ∧ p.2 = y_hi} ∪
        {p : ℝ × ℝ | p.1 = x₀ ∧ p.2 ∈ Set.Icc y_star y_hi} := by
      unfold polyEdgeSet2D
      ext p
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        have hiL : i.val < N + 2 := by rw [← hTopLen]; exact i.isLt
        by_cases hi1 : i.val + 1 < N
        · left; left; left
          have hmod : (i.val + 1) % Q_top.length = i.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          rw [hTopGetChord i.val (Nat.lt_of_succ_lt hi1) i.isLt,
            hGetEq Q_top _ (i.val + 1) _ (by omega) hmod,
            hTopGetChord (i.val + 1) hi1 _, hChordSeg i.val hi1] at hi
          rcases hi with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨le_trans (hts_mem i.val (Nat.lt_of_succ_lt hi1)).1 hu.1,
            le_trans hu.2 (hts_mem (i.val + 1) hi1).2⟩, rfl⟩
        · by_cases hi_eq1 : i.val = N - 1
          · left; left; right
            have hmod : (i.val + 1) % Q_top.length = N := by
              have : i.val + 1 = N := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hGetEq Q_top i.val (N - 1) i.isLt (by omega) hi_eq1,
              hTopGetChord (N - 1) hNL _, htsL, hγ1',
              hGetEq Q_top _ N _ (by omega) hmod, hTopGetN _,
              hSegVert (x₀ + 1) y_star y_hi (le_of_lt hystar.2)] at hi
            exact hi
          · by_cases hi_eq2 : i.val = N
            · left; right
              have hmod : (i.val + 1) % Q_top.length = N + 1 := by
                rw [hi_eq2, Nat.mod_eq_of_lt (by omega)]
              rw [hGetEq Q_top i.val N i.isLt (by omega) hi_eq2, hTopGetN _,
                hGetEq Q_top _ (N + 1) _ (by omega) hmod, hTopGetN1 _,
                segment_symm, hSegHoriz x₀ (x₀ + 1) y_hi hx_le] at hi
              exact hi
            · right
              have hi_eq3 : i.val = N + 1 := by omega
              have hmod : (i.val + 1) % Q_top.length = 0 := by
                have : i.val + 1 = Q_top.length := by omega
                rw [this, Nat.mod_self]
              rw [hGetEq Q_top i.val (N + 1) i.isLt (by omega) hi_eq3, hTopGetN1 _,
                hGetEq Q_top _ 0 _ (by omega) hmod,
                hTopGetChord 0 hN0 _, hts0, hγ0',
                segment_symm, hSegVert x₀ y_star y_hi (le_of_lt hystar.2)] at hi
              exact hi
      · rintro (((⟨u, hu, rfl⟩ | h_right) | h_top) | h_left)
        · obtain ⟨k, hk, huk⟩ := hSubdivList ts' hlen' hpw' hN0 hNL u
            (by rw [hts0]; exact hu.1) (by rw [htsL]; exact hu.2)
          refine ⟨⟨k, by omega⟩, ?_⟩
          have hmod : (k + 1) % Q_top.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hTopGetChord k (Nat.lt_of_succ_lt hk) _,
            hGetEq Q_top _ (k + 1) _ (by omega) hmod,
            hTopGetChord (k + 1) hk _, hChordSeg k hk]
          exact ⟨u, huk, rfl⟩
        · refine ⟨⟨N - 1, by omega⟩, ?_⟩
          have hmod : (N - 1 + 1) % Q_top.length = N := by
            have : N - 1 + 1 = N := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hTopGetChord (N - 1) hNL _, htsL, hγ1',
            hGetEq Q_top _ N _ (by omega) hmod, hTopGetN _,
            hSegVert (x₀ + 1) y_star y_hi (le_of_lt hystar.2)]
          exact h_right
        · refine ⟨⟨N, by omega⟩, ?_⟩
          have hmod : (N + 1) % Q_top.length = N + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hTopGetN _, hGetEq Q_top _ (N + 1) _ (by omega) hmod, hTopGetN1 _,
            segment_symm, hSegHoriz x₀ (x₀ + 1) y_hi hx_le]
          exact h_top
        · refine ⟨⟨N + 1, by omega⟩, ?_⟩
          have hmod : (N + 1 + 1) % Q_top.length = 0 := by rw [hTopLen, Nat.mod_self]
          rw [hTopGetN1 _, hGetEq Q_top _ 0 _ (by omega) hmod,
            hTopGetChord 0 hN0 _, hts0, hγ0',
            segment_symm, hSegVert x₀ y_star y_hi (le_of_lt hystar.2)]
          exact h_left

    have hEdge_bot : polyEdgeSet2D Q_bot =
        Γ ∪ {p : ℝ × ℝ | p.1 ∈ Set.Icc x₀ (x₀ + 1) ∧ p.2 = y_lo} ∪
        {p : ℝ × ℝ | p.1 = x₀ + 1 ∧ p.2 ∈ Set.Icc y_lo y_star} ∪
        {p : ℝ × ℝ | p.1 = x₀ ∧ p.2 ∈ Set.Icc y_lo y_star} := by
      unfold polyEdgeSet2D
      ext p
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        have hiL : i.val < N + 2 := by rw [← hBotLen]; exact i.isLt
        by_cases hi0 : i.val = 0
        · left; left; right
          have hmod : (i.val + 1) % Q_bot.length = 1 := by
            rw [hi0, Nat.mod_eq_of_lt (by omega)]
          rw [hGetEq Q_bot i.val 0 i.isLt (by omega) hi0, hBotGet0 _,
            hGetEq Q_bot _ 1 _ (by omega) hmod, hBotGet1 _,
            hSegHoriz x₀ (x₀ + 1) y_lo hx_le] at hi
          exact hi
        · by_cases hi1 : i.val = 1
          · left; right
            have hmod : (i.val + 1) % Q_bot.length = 2 := by
              rw [hi1, Nat.mod_eq_of_lt (by omega)]
            rw [hGetEq Q_bot i.val 1 i.isLt (by omega) hi1, hBotGet1 _,
              hGetEq Q_bot _ 2 _ (by omega) hmod,
              hBotGetChord 0 hN0 _, hGetEq ts' _ (N - 1) _ hNL (by omega), htsL, hγ1',
              hSegVert (x₀ + 1) y_lo y_star (le_of_lt hystar.1)] at hi
            exact hi
          · by_cases hiL1 : i.val < N + 1
            · left; left; left
              let j := i.val - 2
              have hj1 : j + 1 < N := by omega
              let k := N - 2 - j
              have hk1 : k + 1 < N := by omega
              have hmod : (i.val + 1) % Q_bot.length = j + 3 := by
                have : i.val + 1 = j + 3 := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
              have h0 : Q_bot[i.val]'i.isLt = γ' (ts'[k + 1]'hk1) := by
                have hij : i.val = j + 2 := by omega
                rw [hGetEq Q_bot i.val (j + 2) i.isLt (by omega) hij,
                  hBotGetChord j (by omega) _]
                exact congrArg γ' (hGetEq ts' _ _ _ _ (by omega))
              have h1 : Q_bot[(i.val + 1) % Q_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  γ' (ts'[k]'(Nat.lt_of_succ_lt hk1)) := by
                rw [hGetEq Q_bot _ ((j + 1) + 2) _ (by omega) hmod,
                  hBotGetChord (j + 1) hj1 _]
                exact congrArg γ' (hGetEq ts' _ _ _ _ (by omega))
              rw [h0, h1, segment_symm, hChordSeg k hk1] at hi
              rcases hi with ⟨u, hu, rfl⟩
              exact ⟨u, ⟨le_trans (hts_mem k (Nat.lt_of_succ_lt hk1)).1 hu.1,
                le_trans hu.2 (hts_mem (k + 1) hk1).2⟩, rfl⟩
            · right
              have hi_eq : i.val = N + 1 := by omega
              have hmod : (i.val + 1) % Q_bot.length = 0 := by
                have : i.val + 1 = Q_bot.length := by omega
                rw [this, Nat.mod_self]
              have h0 : Q_bot[i.val]'i.isLt = (x₀, y_star) := by
                have hij : i.val = (N - 1) + 2 := by omega
                rw [hGetEq Q_bot i.val ((N - 1) + 2) i.isLt (by omega) hij,
                  hBotGetChord (N - 1) hNL _]
                have hsub0 : N - 1 - (N - 1) = 0 := by omega
                rw [hGetEq ts' _ 0 _ hN0 hsub0, hts0, hγ0']
              rw [h0, hGetEq Q_bot _ 0 _ (by omega) hmod, hBotGet0 _,
                segment_symm, hSegVert x₀ y_lo y_star (le_of_lt hystar.1)] at hi
              exact hi
      · rintro (((⟨u, hu, rfl⟩ | h_bot) | h_right) | h_left)
        · obtain ⟨k, hk, huk⟩ := hSubdivList ts' hlen' hpw' hN0 hNL u
            (by rw [hts0]; exact hu.1) (by rw [htsL]; exact hu.2)
          let i_idx := N - k
          refine ⟨⟨i_idx, by omega⟩, ?_⟩
          let j := N - 2 - k
          have hij : i_idx = j + 2 := by omega
          have hmod : (i_idx + 1) % Q_bot.length = (j + 1) + 2 := by
            have : i_idx + 1 = j + 3 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have h0 : Q_bot[i_idx]'(by omega) = γ' (ts'[k + 1]'hk) := by
            rw [hGetEq Q_bot i_idx (j + 2) _ (by omega) hij,
              hBotGetChord j (by omega) _]
            exact congrArg γ' (hGetEq ts' _ _ _ _ (by omega))
          have h1 : Q_bot[(i_idx + 1) % Q_bot.length]'(Nat.mod_lt _ (by omega)) =
              γ' (ts'[k]'(Nat.lt_of_succ_lt hk)) := by
            rw [hGetEq Q_bot _ ((j + 1) + 2) _ (by omega) hmod,
              hBotGetChord (j + 1) (by omega) _]
            exact congrArg γ' (hGetEq ts' _ _ _ _ (by omega))
          rw [h0, h1, segment_symm, hChordSeg k hk]
          exact ⟨u, huk, rfl⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩
          have hmod : (0 + 1) % Q_bot.length = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hBotGet0 _, hGetEq Q_bot _ 1 _ (by omega) hmod, hBotGet1 _,
            hSegHoriz x₀ (x₀ + 1) y_lo hx_le]
          exact h_bot
        · refine ⟨⟨1, by omega⟩, ?_⟩
          have hmod : (1 + 1) % Q_bot.length = 2 := Nat.mod_eq_of_lt (by omega)
          rw [hBotGet1 _, hGetEq Q_bot _ 2 _ (by omega) hmod,
            hBotGetChord 0 hN0 _, hGetEq ts' _ (N - 1) _ hNL (by omega), htsL, hγ1',
            hSegVert (x₀ + 1) y_lo y_star (le_of_lt hystar.1)]
          exact h_right
        · refine ⟨⟨N + 1, by omega⟩, ?_⟩
          have hmod : (N + 1 + 1) % Q_bot.length = 0 := by rw [hBotLen, Nat.mod_self]
          have h0 : Q_bot[N + 1]'(by omega) = (x₀, y_star) := by
            have hij : N + 1 = (N - 1) + 2 := by omega
            rw [hGetEq Q_bot (N + 1) ((N - 1) + 2) _ (by omega) hij,
              hBotGetChord (N - 1) hNL _]
            have hsub0 : N - 1 - (N - 1) = 0 := by omega
            rw [hGetEq ts' _ 0 _ hN0 hsub0, hts0, hγ0']
          rw [h0, hGetEq Q_bot _ 0 _ (by omega) hmod, hBotGet0 _,
            segment_symm, hSegVert x₀ y_lo y_star (le_of_lt hystar.1)]
          exact h_left

    
    have hVertBotY : ∀ v ∈ Q_bot, y_lo ≤ v.2 := by
      intro v hv
      simp only [Q_bot, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_reverse, List.mem_map] at hv
      rcases hv with (rfl | rfl) | ⟨t, ht, rfl⟩
      · exact le_rfl
      · exact le_rfl
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
        exact le_of_lt (hγ_box _ (hts_mem k hk)).2.1.1
    have hwRayBot_below : ∀ p : ℝ × ℝ, p.2 < y_lo → wRay Q_bot p = 0 := by
      intro p hp
      unfold wRay
      rw [← Fin.sum_univ_def]
      refine Finset.sum_eq_zero fun i _ => ?_
      have ha : y_lo ≤ (Q_bot[i.val]'i.isLt).2 := hVertBotY _ (List.getElem_mem _)
      have hb : y_lo ≤ (Q_bot[(i.val + 1) % Q_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 :=
        hVertBotY _ (List.getElem_mem _)
      unfold edgeCrossInt
      split_ifs with h1 _ h3
      · linarith [h1.1]
      · rfl
      · linarith [h3.1]
      · rfl
      · rfl
    have hBin_bot : ∀ x : ℝ × ℝ, wRay Q_bot x = 0 ∨ wRay Q_bot x = 1 := by
      obtain ⟨ε_b, tris_b, hPT_b, _⟩ := hMeisters Q_bot hSimple_bot
      obtain ⟨δ₀, hδ₀, hJump⟩ := hWind_jump Q_bot hSimple_bot ⟨0, by omega⟩
      have hmod : (0 + 1) % Q_bot.length = 1 := Nat.mod_eq_of_lt (by omega)
      have ha : Q_bot[0]'(by omega) = (x₀, y_lo) := hBotGet0 _
      have hb : Q_bot[(0 + 1) % Q_bot.length]'(Nat.mod_lt _ (by omega)) =
          (x₀ + 1, y_lo) := by
        rw [hGetEq Q_bot _ 1 _ (by omega) hmod]; exact hBotGet1 _
      obtain ⟨hp_plus_ne, _, hw_diff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
      have hp_minus_y : (((1 / 2 : ℝ) • Q_bot[0]'(by omega) +
          (1 / 2 : ℝ) • Q_bot[(0 + 1) % Q_bot.length]'(Nat.mod_lt _ (by omega))) -
          (δ₀ / 2) • (-((Q_bot[(0 + 1) % Q_bot.length]'(Nat.mod_lt _ (by omega))).2 -
            (Q_bot[0]'(by omega)).2),
            (Q_bot[(0 + 1) % Q_bot.length]'(Nat.mod_lt _ (by omega))).1 -
            (Q_bot[0]'(by omega)).1)).2 < y_lo := by
        rw [ha, hb]; dsimp; linarith
      have hw_minus0 : wRay Q_bot _ = 0 := hwRayBot_below _ hp_minus_y
      rw [hw_minus0, sub_zero] at hw_diff
      have h_or := (hPT_b.2.2.2.2.1 _ hp_plus_ne).2
      rw [hw_diff] at h_or
      have hε1 : ε_b = 1 := by omega
      exact hPT_b.2.2.2.2.2 hε1

    have hVertTopY : ∀ v ∈ Q_top, v.2 ≤ y_hi := by
      intro v hv
      simp only [Q_top, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hv
      rcases hv with ⟨t, ht, rfl⟩ | (rfl | rfl)
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
        exact le_of_lt (hγ_box _ (hts_mem k hk)).2.1.2
      · exact le_rfl
      · exact le_rfl
    have hwRayTop_above : ∀ p : ℝ × ℝ, y_hi < p.2 → wRay Q_top p = 0 := by
      intro p hp
      unfold wRay
      rw [← Fin.sum_univ_def]
      refine Finset.sum_eq_zero fun i _ => ?_
      have ha : (Q_top[i.val]'i.isLt).2 ≤ y_hi := hVertTopY _ (List.getElem_mem _)
      have hb : (Q_top[(i.val + 1) % Q_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 ≤ y_hi :=
        hVertTopY _ (List.getElem_mem _)
      unfold edgeCrossInt
      split_ifs with h1 _ h3
      · linarith [h1.2]
      · rfl
      · linarith [h3.2]
      · rfl
      · rfl
    have hBin_top : ∀ x : ℝ × ℝ, wRay Q_top x = 0 ∨ wRay Q_top x = 1 := by
      obtain ⟨ε_t, tris_t, hPT_t, _⟩ := hMeisters Q_top hSimple_top
      obtain ⟨δ₀, hδ₀, hJump⟩ := hWind_jump Q_top hSimple_top ⟨N, by omega⟩
      have hmod : (N + 1) % Q_top.length = N + 1 := Nat.mod_eq_of_lt (by omega)
      have ha : Q_top[N]'(by omega) = (x₀ + 1, y_hi) := hTopGetN _
      have hb : Q_top[(N + 1) % Q_top.length]'(Nat.mod_lt _ (by omega)) =
          (x₀, y_hi) := by
        rw [hGetEq Q_top _ (N + 1) _ (by omega) hmod]; exact hTopGetN1 _
      obtain ⟨hp_plus_ne, _, hw_diff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
      have hp_minus_y : y_hi < (((1 / 2 : ℝ) • Q_top[N]'(by omega) +
          (1 / 2 : ℝ) • Q_top[(N + 1) % Q_top.length]'(Nat.mod_lt _ (by omega))) -
          (δ₀ / 2) • (-((Q_top[(N + 1) % Q_top.length]'(Nat.mod_lt _ (by omega))).2 -
            (Q_top[N]'(by omega)).2),
            (Q_top[(N + 1) % Q_top.length]'(Nat.mod_lt _ (by omega))).1 -
            (Q_top[N]'(by omega)).1)).2 := by
        rw [ha, hb]; dsimp; linarith
      have hw_minus0 : wRay Q_top _ = 0 := hwRayTop_above _ hp_minus_y
      rw [hw_minus0, sub_zero] at hw_diff
      have h_or := (hPT_t.2.2.2.2.1 _ hp_plus_ne).2
      rw [hw_diff] at h_or
      have hε1 : ε_t = 1 := by omega
      exact hPT_t.2.2.2.2.2 hε1

    
    have hwRay_sum : ∀ p : ℝ × ℝ, wRay Q_bot p + wRay Q_top p = wRay R_box p := by
      intro p
      let c_chord : ℕ → ℤ := fun k =>
        if hk : k + 1 < N then
          edgeCrossInt (γ' (ts'[k]'(Nat.lt_of_succ_lt hk))) (γ' (ts'[k + 1]'hk)) p
        else 0
      have hTopSum : wRay Q_top p =
          (∑ k ∈ Finset.range K, c_chord k) +
          edgeCrossInt (x₀ + 1, y_star) (x₀ + 1, y_hi) p +
          edgeCrossInt (x₀ + 1, y_hi) (x₀, y_hi) p +
          edgeCrossInt (x₀, y_hi) (x₀, y_star) p := by
        rw [hwRayRange Q_top p (by omega)]
        have hLenK : Q_top.length = K + 3 := by omega
        rw [hLenK, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hSumCh : ∑ k ∈ Finset.range K,
            edgeCrossInt (Q_top.getD k (0, 0)) (Q_top.getD ((k + 1) % (K + 3)) (0, 0)) p =
            ∑ k ∈ Finset.range K, c_chord k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkK : k < K := Finset.mem_range.mp hk
          have hk1 : k + 1 < N := by omega
          rw [Nat.mod_eq_of_lt (by omega : k + 1 < K + 3),
            List.getD_eq_getElem Q_top (0, 0) (by omega),
            List.getD_eq_getElem Q_top (0, 0) (by omega),
            hTopGetChord k (Nat.lt_of_succ_lt hk1) _, hTopGetChord (k + 1) hk1 _]
          dsimp [c_chord]; rw [dif_pos hk1]
        have hTermK : edgeCrossInt (Q_top.getD K (0, 0)) (Q_top.getD ((K + 1) % (K + 3)) (0, 0)) p =
            edgeCrossInt (x₀ + 1, y_star) (x₀ + 1, y_hi) p := by
          rw [Nat.mod_eq_of_lt (by omega : K + 1 < K + 3),
            List.getD_eq_getElem Q_top (0, 0) (by omega),
            List.getD_eq_getElem Q_top (0, 0) (by omega)]
          have hK_eq : K = N - 1 := rfl
          have hK1_eq : K + 1 = N := by omega
          rw [hTopGetChord K hNL _, hGetEq ts' K (N - 1) hNL hNL hK_eq, htsL, hγ1',
            hGetEq Q_top (K + 1) N _ (by omega) hK1_eq, hTopGetN _]
        have hTermK1 : edgeCrossInt (Q_top.getD (K + 1) (0, 0))
            (Q_top.getD ((K + 1 + 1) % (K + 3)) (0, 0)) p =
            edgeCrossInt (x₀ + 1, y_hi) (x₀, y_hi) p := by
          rw [Nat.mod_eq_of_lt (by omega : K + 1 + 1 < K + 3),
            List.getD_eq_getElem Q_top (0, 0) (by omega),
            List.getD_eq_getElem Q_top (0, 0) (by omega),
            hGetEq Q_top (K + 1) N _ (by omega) (by omega), hTopGetN _,
            hGetEq Q_top (K + 1 + 1) (N + 1) _ (by omega) (by omega), hTopGetN1 _]
        have hTermK2 : edgeCrossInt (Q_top.getD (K + 2) (0, 0))
            (Q_top.getD ((K + 2 + 1) % (K + 3)) (0, 0)) p =
            edgeCrossInt (x₀, y_hi) (x₀, y_star) p := by
          have hmod0 : (K + 2 + 1) % (K + 3) = 0 := Nat.mod_self (K + 3)
          rw [hmod0,
            List.getD_eq_getElem Q_top (0, 0) (by omega),
            List.getD_eq_getElem Q_top (0, 0) (by omega),
            hGetEq Q_top (K + 2) (N + 1) _ (by omega) (by omega), hTopGetN1 _,
            hTopGetChord 0 hN0 _, hts0, hγ0']
        rw [hSumCh, hTermK, hTermK1, hTermK2]
      have hBotSum : wRay Q_bot p =
          edgeCrossInt (x₀, y_lo) (x₀ + 1, y_lo) p +
          edgeCrossInt (x₀ + 1, y_lo) (x₀ + 1, y_star) p -
          (∑ k ∈ Finset.range K, c_chord k) +
          edgeCrossInt (x₀, y_star) (x₀, y_lo) p := by
        rw [hwRayRange Q_bot p (by omega)]
        have hLenK : Q_bot.length = K + 3 := by omega
        rw [hLenK, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
        have hTerm0 : edgeCrossInt (Q_bot.getD 0 (0, 0)) (Q_bot.getD ((0 + 1) % (K + 3)) (0, 0)) p =
            edgeCrossInt (x₀, y_lo) (x₀ + 1, y_lo) p := by
          rw [Nat.mod_eq_of_lt (by omega : 1 < K + 3),
            List.getD_eq_getElem Q_bot (0, 0) (by omega),
            List.getD_eq_getElem Q_bot (0, 0) (by omega),
            hBotGet0 _, hBotGet1 _]
        have hTerm1 : edgeCrossInt (Q_bot.getD 1 (0, 0)) (Q_bot.getD ((1 + 1) % (K + 3)) (0, 0)) p =
            edgeCrossInt (x₀ + 1, y_lo) (x₀ + 1, y_star) p := by
          rw [Nat.mod_eq_of_lt (by omega : 2 < K + 3),
            List.getD_eq_getElem Q_bot (0, 0) (by omega),
            List.getD_eq_getElem Q_bot (0, 0) (by omega),
            hBotGet1 _, hBotGetChord 0 hN0 _, hGetEq ts' _ (N - 1) _ hNL (by omega), htsL, hγ1']
        have hSumCh : ∑ j ∈ Finset.range K,
            edgeCrossInt (Q_bot.getD (j + 1 + 1) (0, 0))
              (Q_bot.getD ((j + 1 + 1 + 1) % (K + 3)) (0, 0)) p =
            - ∑ k ∈ Finset.range K, c_chord k := by
          have hStepEq : ∀ j ∈ Finset.range K,
              edgeCrossInt (Q_bot.getD (j + 1 + 1) (0, 0))
                (Q_bot.getD ((j + 1 + 1 + 1) % (K + 3)) (0, 0)) p =
              - c_chord (K - 1 - j) := by
            intro j hj
            have hjK : j < K := Finset.mem_range.mp hj
            have hk1 : (K - 1 - j) + 1 < N := by omega
            rw [Nat.mod_eq_of_lt (by omega : j + 1 + 1 + 1 < K + 3),
              List.getD_eq_getElem Q_bot (0, 0) (by omega),
              List.getD_eq_getElem Q_bot (0, 0) (by omega)]
            have hA : Q_bot[j + 1 + 1]'(by omega) =
                γ' (ts'[(K - 1 - j) + 1]'hk1) := by
              rw [hBotGetChord j (by omega) _]
              exact congrArg γ' (hGetEq ts' _ _ _ _ (by omega))
            have hB : Q_bot[j + 1 + 1 + 1]'(by omega) =
                γ' (ts'[K - 1 - j]'(Nat.lt_of_succ_lt hk1)) := by
              have hj3 : j + 1 + 1 + 1 = (j + 1) + 2 := by omega
              rw [hGetEq Q_bot _ ((j + 1) + 2) _ (by omega) hj3,
                hBotGetChord (j + 1) (by omega) _]
              exact congrArg γ' (hGetEq ts' _ _ _ _ (by omega))
            rw [hA, hB, hWind_rev]
            dsimp [c_chord]; rw [dif_pos hk1]
          rw [Finset.sum_congr rfl hStepEq, Finset.sum_neg_distrib,
            Finset.sum_range_reflect c_chord K]
        have hTermLast : edgeCrossInt (Q_bot.getD (K + 2) (0, 0))
            (Q_bot.getD ((K + 2 + 1) % (K + 3)) (0, 0)) p =
            edgeCrossInt (x₀, y_star) (x₀, y_lo) p := by
          have hmod0 : (K + 2 + 1) % (K + 3) = 0 := Nat.mod_self (K + 3)
          rw [hmod0,
            List.getD_eq_getElem Q_bot (0, 0) (by omega),
            List.getD_eq_getElem Q_bot (0, 0) (by omega)]
          have h0 : Q_bot[K + 2]'(by omega) = (x₀, y_star) := by
            have hij : K + 2 = (N - 1) + 2 := by omega
            rw [hGetEq Q_bot (K + 2) ((N - 1) + 2) _ (by omega) hij,
              hBotGetChord (N - 1) hNL _]
            have hsub0 : N - 1 - (N - 1) = 0 := by omega
            rw [hGetEq ts' _ 0 _ hN0 hsub0, hts0, hγ0']
          rw [h0, hBotGet0 _]
        rw [hTerm0, hTerm1, hSumCh, hTermLast]
        ring
      have hMemR : (x₀ + 1, y_star) ∈ segment ℝ (x₀ + 1, y_lo) (x₀ + 1, y_hi) := by
        rw [hR_seg1]; exact ⟨rfl, ⟨le_of_lt hystar.1, le_of_lt hystar.2⟩⟩
      have hMemL : (x₀, y_star) ∈ segment ℝ (x₀, y_hi) (x₀, y_lo) := by
        rw [hR_seg3]; exact ⟨rfl, ⟨le_of_lt hystar.1, le_of_lt hystar.2⟩⟩
      have hMergeR := hWind_split (x₀ + 1, y_lo) (x₀ + 1, y_hi) (x₀ + 1, y_star) p hMemR
      have hMergeL := hWind_split (x₀, y_hi) (x₀, y_lo) (x₀, y_star) p hMemL
      have hR4 : wRay R_box p =
          edgeCrossInt (x₀, y_lo) (x₀ + 1, y_lo) p +
          edgeCrossInt (x₀ + 1, y_lo) (x₀ + 1, y_hi) p +
          edgeCrossInt (x₀ + 1, y_hi) (x₀, y_hi) p +
          edgeCrossInt (x₀, y_hi) (x₀, y_lo) p := by
        rw [hwRayRange R_box p (by simp [R_box])]
        change ∑ k ∈ Finset.range 4, _ = _
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero]
        simp [R_box]
      rw [hBotSum, hTopSum, hR4]
      linarith [hMergeR, hMergeL]

    
    have hEdgeBot_sub : polyEdgeSet2D Q_bot ⊆ jordanDisk2D R_box := by
      intro p hp
      rw [hDisk_R]
      rw [hEdge_bot] at hp
      rcases hp with (((⟨u, hu, rfl⟩ | ⟨hx, hpy⟩) | ⟨hpx, hy⟩) | ⟨hpx, hy⟩)
      · obtain ⟨hx, hy, _⟩ := hγ_box u hu
        exact ⟨hx, ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩
      · exact ⟨hx, by rw [hpy]; exact ⟨le_rfl, hy_le⟩⟩
      · exact ⟨by rw [hpx]; exact ⟨hx_le, le_rfl⟩, ⟨hy.1, le_trans hy.2 (le_of_lt hystar.2)⟩⟩
      · exact ⟨by rw [hpx]; exact ⟨le_rfl, hx_le⟩, ⟨hy.1, le_trans hy.2 (le_of_lt hystar.2)⟩⟩
    have hEdgeTop_sub : polyEdgeSet2D Q_top ⊆ jordanDisk2D R_box := by
      intro p hp
      rw [hDisk_R]
      rw [hEdge_top] at hp
      rcases hp with (((⟨u, hu, rfl⟩ | ⟨hpx, hy⟩) | ⟨hx, hpy⟩) | ⟨hpx, hy⟩)
      · obtain ⟨hx, hy, _⟩ := hγ_box u hu
        exact ⟨hx, ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩
      · exact ⟨by rw [hpx]; exact ⟨hx_le, le_rfl⟩, ⟨le_trans (le_of_lt hystar.1) hy.1, hy.2⟩⟩
      · exact ⟨hx, by rw [hpy]; exact ⟨hy_le, le_rfl⟩⟩
      · exact ⟨by rw [hpx]; exact ⟨le_rfl, hx_le⟩, ⟨le_trans (le_of_lt hystar.1) hy.1, hy.2⟩⟩
    have hΓ_in_edges : Γ ⊆ polyEdgeSet2D Q_bot ∩ polyEdgeSet2D Q_top := by
      intro p hp
      exact ⟨by rw [hEdge_bot]; exact Or.inl (Or.inl (Or.inl hp)),
             by rw [hEdge_top]; exact Or.inl (Or.inl (Or.inl hp))⟩
    have hBot_not_Γ : ∀ p ∈ polyEdgeSet2D Q_bot, p ∉ Γ →
        p.2 < y_star ∧ (p.2 = y_lo ∨ p.1 = x₀ + 1 ∨ p.1 = x₀) := by
      intro p hp hnΓ
      have h0_mem : (x₀, y_star) ∈ Γ := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0'⟩
      have h1_mem : (x₀ + 1, y_star) ∈ Γ := ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1'⟩
      rw [hEdge_bot] at hp
      rcases hp with (((hpΓ | ⟨_, hpy⟩) | ⟨hpx, hpy⟩) | ⟨hpx, hpy⟩)
      · exact (hnΓ hpΓ).elim
      · exact ⟨by linarith [hystar.1], Or.inl hpy⟩
      · refine ⟨lt_of_le_of_ne hpy.2 (fun heq => hnΓ ?_), Or.inr (Or.inl hpx)⟩
        rw [show p = (x₀ + 1, y_star) from Prod.ext hpx heq]; exact h1_mem
      · refine ⟨lt_of_le_of_ne hpy.2 (fun heq => hnΓ ?_), Or.inr (Or.inr hpx)⟩
        rw [show p = (x₀, y_star) from Prod.ext hpx heq]; exact h0_mem
    have hTop_not_Γ : ∀ p ∈ polyEdgeSet2D Q_top, p ∉ Γ →
        y_star < p.2 ∧ (p.1 = x₀ + 1 ∨ p.2 = y_hi ∨ p.1 = x₀) := by
      intro p hp hnΓ
      have h0_mem : (x₀, y_star) ∈ Γ := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0'⟩
      have h1_mem : (x₀ + 1, y_star) ∈ Γ := ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1'⟩
      rw [hEdge_top] at hp
      rcases hp with (((hpΓ | ⟨hpx, hpy⟩) | ⟨_, hpy⟩) | ⟨hpx, hpy⟩)
      · exact (hnΓ hpΓ).elim
      · refine ⟨lt_of_le_of_ne hpy.1 (fun heq => hnΓ ?_), Or.inl hpx⟩
        rw [show p = (x₀ + 1, y_star) from Prod.ext hpx heq.symm]; exact h1_mem
      · exact ⟨by linarith [hystar.2], Or.inr (Or.inl hpy)⟩
      · refine ⟨lt_of_le_of_ne hpy.1 (fun heq => hnΓ ?_), Or.inr (Or.inr hpx)⟩
        rw [show p = (x₀, y_star) from Prod.ext hpx heq.symm]; exact h0_mem

    
    have hDisk_union : jordanDisk2D Q_bot ∪ jordanDisk2D Q_top = jordanDisk2D R_box := by
      ext p
      constructor
      · rintro ((hp_eb | ⟨_, hw_b⟩) | (hp_et | ⟨_, hw_t⟩))
        · exact hEdgeBot_sub hp_eb
        · have hb1 : wRay Q_bot p = 1 := by rcases hBin_bot p with h0 | h1; exact (hw_b h0).elim; exact h1
          have ht0 : 0 ≤ wRay Q_top p := by rcases hBin_top p with h0 | h1 <;> omega
          have hR_pos : 0 < wRay R_box p := by linarith [hwRay_sum p]
          rw [hwRay_R] at hR_pos
          split_ifs at hR_pos with h_in
          · rw [hDisk_R]
            exact ⟨⟨h_in.1, le_of_lt h_in.2.1⟩, ⟨h_in.2.2.1, le_of_lt h_in.2.2.2⟩⟩
          · omega
        · exact hEdgeTop_sub hp_et
        · have ht1 : wRay Q_top p = 1 := by rcases hBin_top p with h0 | h1; exact (hw_t h0).elim; exact h1
          have hb0 : 0 ≤ wRay Q_bot p := by rcases hBin_bot p with h0 | h1 <;> omega
          have hR_pos : 0 < wRay R_box p := by linarith [hwRay_sum p]
          rw [hwRay_R] at hR_pos
          split_ifs at hR_pos with h_in
          · rw [hDisk_R]
            exact ⟨⟨h_in.1, le_of_lt h_in.2.1⟩, ⟨h_in.2.2.1, le_of_lt h_in.2.2.2⟩⟩
          · omega
      · intro hp
        by_cases hp_edgeR : p ∈ polyEdgeSet2D R_box
        · rw [hEdge_R] at hp_edgeR
          rcases hp_edgeR with (⟨hx, hpy | hpy⟩ | ⟨hpx | hpx, hy⟩)
          · left; left; rw [hEdge_bot]; exact Or.inl (Or.inl (Or.inr ⟨hx, hpy⟩))
          · right; left; rw [hEdge_top]; exact Or.inl (Or.inr ⟨hx, hpy⟩)
          · rcases le_total p.2 y_star with hle | hge
            · left; left; rw [hEdge_bot]; exact Or.inr ⟨hpx, ⟨hy.1, hle⟩⟩
            · right; left; rw [hEdge_top]; exact Or.inr ⟨hpx, ⟨hge, hy.2⟩⟩
          · rcases le_total p.2 y_star with hle | hge
            · left; left; rw [hEdge_bot]; exact Or.inl (Or.inr ⟨hpx, ⟨hy.1, hle⟩⟩)
            · right; left; rw [hEdge_top]; exact Or.inl (Or.inl (Or.inr ⟨hpx, ⟨hge, hy.2⟩⟩))
        · have hp_intR : p ∈ jordanInt2D R_box := by
            rcases hp with hp_e | hp_i
            · exact (hp_edgeR hp_e).elim
            · exact hp_i
          have hwR1 : wRay R_box p = 1 := by
            rw [hInt_R] at hp_intR
            rw [hwRay_R, if_pos ⟨le_of_lt hp_intR.1.1, hp_intR.1.2,
              le_of_lt hp_intR.2.1, hp_intR.2.2⟩]
          have hsum1 : wRay Q_bot p + wRay Q_top p = 1 := (hwRay_sum p).trans hwR1
          by_cases hwb : wRay Q_bot p = 0
          · have hwt : wRay Q_top p ≠ 0 := by omega
            right
            by_cases hpe : p ∈ polyEdgeSet2D Q_top
            · exact Or.inl hpe
            · exact Or.inr ⟨hpe, hwt⟩
          · left
            by_cases hpe : p ∈ polyEdgeSet2D Q_bot
            · exact Or.inl hpe
            · exact Or.inr ⟨hpe, hwb⟩

    
    have hDisk_inter : jordanDisk2D Q_bot ∩ jordanDisk2D Q_top = Γ := by
      ext p
      constructor
      · rintro ⟨hp_b, hp_t⟩
        by_contra hnΓ
        rcases hp_b with hp_eb | ⟨_, hw_b⟩
        · rcases hp_t with hp_et | ⟨_, hw_t⟩
          · linarith [(hBot_not_Γ p hp_eb hnΓ).1, (hTop_not_Γ p hp_et hnΓ).1]
          · have hwt1 : wRay Q_top p = 1 := by
              rcases hBin_top p with h0 | h1; exact (hw_t h0).elim; exact h1
            obtain ⟨hpy_lt, h_wall⟩ := hBot_not_Γ p hp_eb hnΓ
            rcases h_wall with hpy_lo | hpx_1 | hpx_0
            · 
              let S := segment ℝ (p.1, y_lo - 1) p
              have hS_eq : S = {q : ℝ × ℝ | q.1 = p.1 ∧ q.2 ∈ Set.Icc (y_lo - 1) y_lo} := by
                have hp_pair : p = (p.1, y_lo) := Prod.ext rfl hpy_lo
                dsimp [S]
                rw [hp_pair, hSegVert p.1 (y_lo - 1) y_lo (by linarith)]
              have hDisj : Disjoint S (polyEdgeSet2D Q_top) := by
                rw [Set.disjoint_left]
                intro q hqS hqT
                rw [hS_eq] at hqS
                rw [hEdge_top] at hqT
                rcases hqT with (((⟨u, hu, rfl⟩ | ⟨_, hqy⟩) | ⟨_, hqy⟩) | ⟨_, hqy⟩)
                · linarith [(hγ_box u hu).2.1.1, hqS.2.2]
                · linarith [hqy.1, hystar.1, hqS.2.2]
                · linarith [hqy, hy_lt, hqS.2.2]
                · linarith [hqy.1, hystar.1, hqS.2.2]
              have hw_eq : wRay Q_top (p.1, y_lo - 1) = wRay Q_top p :=
                hWind_conn Q_top hSimple_top.1 S (convex_segment _ _).isPreconnected hDisj
                  (p.1, y_lo - 1) (left_mem_segment ℝ _ _) p (right_mem_segment ℝ _ _)
              have hwR0 : wRay R_box (p.1, y_lo - 1) = 0 := by
                rw [hwRay_R, if_neg (fun h => by dsimp at h; linarith [h.2.2.1])]
              have hsum0 := (hwRay_sum (p.1, y_lo - 1)).trans hwR0
              rcases hBin_bot (p.1, y_lo - 1) with hb0 | hb1 <;> omega
            · 
              have hwR0 : wRay R_box p = 0 := by
                rw [hwRay_R, if_neg (fun h => by linarith [h.2.1])]
              have hsum0 := (hwRay_sum p).trans hwR0
              rcases hBin_bot p with hb0 | hb1 <;> omega
            · 
              let S := segment ℝ (x₀ - 1, p.2) p
              have hS_eq : S = {q : ℝ × ℝ | q.1 ∈ Set.Icc (x₀ - 1) x₀ ∧ q.2 = p.2} := by
                have hp_pair : p = (x₀, p.2) := Prod.ext hpx_0 rfl
                dsimp [S]
                rw [hp_pair, hSegHoriz (x₀ - 1) x₀ p.2 (by linarith)]
              have hDisj : Disjoint S (polyEdgeSet2D Q_top) := by
                rw [Set.disjoint_left]
                intro q hqS hqT
                rw [hS_eq] at hqS
                rw [hEdge_top] at hqT
                rcases hqT with (((⟨u, hu, rfl⟩ | ⟨hqx, _⟩) | ⟨hqx, hqy⟩) | ⟨_, hqy⟩)
                · rcases (hγ_box u hu).2.2 with hgt | rfl
                  · linarith [hqS.1.2]
                  · rw [hγ0'] at hqS; dsimp at hqS; linarith [hqS.2, hpy_lt]
                · linarith [hqx, hqS.1.2]
                · linarith [hqy, hqS.2, hpy_lt, hystar.2]
                · linarith [hqy.1, hqS.2, hpy_lt]
              have hw_eq : wRay Q_top (x₀ - 1, p.2) = wRay Q_top p :=
                hWind_conn Q_top hSimple_top.1 S (convex_segment _ _).isPreconnected hDisj
                  (x₀ - 1, p.2) (left_mem_segment ℝ _ _) p (right_mem_segment ℝ _ _)
              have hwR0 : wRay R_box (x₀ - 1, p.2) = 0 := by
                rw [hwRay_R, if_neg (fun h => by dsimp at h; linarith [h.1])]
              have hsum0 := (hwRay_sum (x₀ - 1, p.2)).trans hwR0
              rcases hBin_bot (x₀ - 1, p.2) with hb0 | hb1 <;> omega
        · rcases hp_t with hp_et | ⟨_, hw_t⟩
          · have hwb1 : wRay Q_bot p = 1 := by
              rcases hBin_bot p with h0 | h1; exact (hw_b h0).elim; exact h1
            obtain ⟨hpy_gt, h_wall⟩ := hTop_not_Γ p hp_et hnΓ
            rcases h_wall with hpx_1 | hpy_hi | hpx_0
            · have hwR0 : wRay R_box p = 0 := by
                rw [hwRay_R, if_neg (fun h => by linarith [h.2.1])]
              have hsum0 := (hwRay_sum p).trans hwR0
              rcases hBin_top p with ht0 | ht1 <;> omega
            · have hwR0 : wRay R_box p = 0 := by
                rw [hwRay_R, if_neg (fun h => by linarith [h.2.2.2])]
              have hsum0 := (hwRay_sum p).trans hwR0
              rcases hBin_top p with ht0 | ht1 <;> omega
            · 
              let S := segment ℝ (x₀ - 1, p.2) p
              have hS_eq : S = {q : ℝ × ℝ | q.1 ∈ Set.Icc (x₀ - 1) x₀ ∧ q.2 = p.2} := by
                have hp_pair : p = (x₀, p.2) := Prod.ext hpx_0 rfl
                dsimp [S]
                rw [hp_pair, hSegHoriz (x₀ - 1) x₀ p.2 (by linarith)]
              have hDisj : Disjoint S (polyEdgeSet2D Q_bot) := by
                rw [Set.disjoint_left]
                intro q hqS hqT
                rw [hS_eq] at hqS
                rw [hEdge_bot] at hqT
                rcases hqT with (((⟨u, hu, rfl⟩ | ⟨_, hqy⟩) | ⟨hqx, _⟩) | ⟨_, hqy⟩)
                · rcases (hγ_box u hu).2.2 with hgt | rfl
                  · linarith [hqS.1.2]
                  · rw [hγ0'] at hqS; dsimp at hqS; linarith [hqS.2, hpy_gt]
                · linarith [hqy, hqS.2, hpy_gt, hystar.1]
                · linarith [hqx, hqS.1.2]
                · linarith [hqy.2, hqS.2, hpy_gt]
              have hw_eq : wRay Q_bot (x₀ - 1, p.2) = wRay Q_bot p :=
                hWind_conn Q_bot hSimple_bot.1 S (convex_segment _ _).isPreconnected hDisj
                  (x₀ - 1, p.2) (left_mem_segment ℝ _ _) p (right_mem_segment ℝ _ _)
              have hwR0 : wRay R_box (x₀ - 1, p.2) = 0 := by
                rw [hwRay_R, if_neg (fun h => by dsimp at h; linarith [h.1])]
              have hsum0 := (hwRay_sum (x₀ - 1, p.2)).trans hwR0
              rcases hBin_top (x₀ - 1, p.2) with ht0 | ht1 <;> omega
          · 
            have hwb1 : wRay Q_bot p = 1 := by
              rcases hBin_bot p with h0 | h1; exact (hw_b h0).elim; exact h1
            have hwt1 : wRay Q_top p = 1 := by
              rcases hBin_top p with h0 | h1; exact (hw_t h0).elim; exact h1
            have hsum2 : wRay R_box p = 2 := by linarith [hwRay_sum p]
            rw [hwRay_R] at hsum2
            split_ifs at hsum2 <;> omega
      · intro hp
        obtain ⟨hpb, hpt⟩ := hΓ_in_edges hp
        exact ⟨Or.inl hpb, Or.inl hpt⟩

    exact ⟨hSimple_bot, hSimple_top, hBin_bot, hBin_top, hDisk_union, hDisk_inter⟩

  
  
  
  rcases hPA_γ with ⟨_, ts, hlen, hpw, hhead, hlast, haff⟩
  let γ_flat : ℝ → ℝ × ℝ := fun u => (x₀ + u, y_star)

  have haff_flat : ∀ i : ℕ, ∀ hi : i + 1 < ts.length,
      let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
      let t₁ := ts[i + 1]'hi
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        γ_flat ((1 - α) * t₀ + α * t₁) = (1 - α) • γ_flat t₀ + α • γ_flat t₁ := by
    intro i hi t₀ t₁ α _
    ext <;> dsimp [γ_flat] <;> ring
  have hγf0 : γ_flat 0 = (x₀, y_star) := by ext <;> dsimp [γ_flat] <;> ring
  have hγf1 : γ_flat 1 = (x₀ + 1, y_star) := rfl
  have hInj_flat : Set.InjOn γ_flat (Set.Icc (0 : ℝ) 1) := by
    intro u₁ _ u₂ _ hEq
    have := congrArg Prod.fst hEq; dsimp [γ_flat] at this; linarith
  have hγf_int : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (γ_flat u).1 ∈ Set.Ioo x₀ (x₀ + 1) ∧ (γ_flat u).2 ∈ Set.Ioo y_lo y_hi := by
    intro u hu
    exact ⟨⟨by dsimp [γ_flat]; linarith [hu.1], by dsimp [γ_flat]; linarith [hu.2]⟩, hystar⟩

  let Q_bot_dom := [(x₀, y_lo), (x₀ + 1, y_lo)] ++ (ts.map γ).reverse
  let Q_top_dom := (ts.map γ) ++ [(x₀ + 1, y_hi), (x₀, y_hi)]
  let Q_bot_tgt := [(x₀, y_lo), (x₀ + 1, y_lo)] ++ (ts.map γ_flat).reverse
  let Q_top_tgt := (ts.map γ_flat) ++ [(x₀ + 1, y_hi), (x₀, y_hi)]

  obtain ⟨hSimple_bd, hSimple_td, hBin_bd, hBin_td, hUnion_dom, hInter_dom⟩ :=
    hJordanSplitGen γ ts hlen hpw hhead hlast haff hγ0 hγ1 hInj_γ hγ_int
  obtain ⟨hSimple_bt, hSimple_tt, _, _, hUnion_tgt, hInter_tgt⟩ :=
    hJordanSplitGen γ_flat ts hlen hpw hhead hlast haff_flat hγf0 hγf1 hInj_flat hγf_int

  have hLen_bot : Q_bot_dom.length = Q_bot_tgt.length := by simp [Q_bot_dom, Q_bot_tgt]
  have hLen_top : Q_top_dom.length = Q_top_tgt.length := by simp [Q_top_dom, Q_top_tgt]

  obtain ⟨_, _, intDom_b, intTgt_b, idxTris_b, φ_b, φ_b_inv, hPb⟩ :=
    hPair Q_bot_dom Q_bot_tgt hSimple_bd hSimple_bt hLen_bot (fun x _ => hBin_bd x)
  obtain ⟨_, _, intDom_t, intTgt_t, idxTris_t, φ_t, φ_t_inv, hPt⟩ :=
    hPair Q_top_dom Q_top_tgt hSimple_td hSimple_tt hLen_top (fun x _ => hBin_td x)

  let domTris_b := idxTris_b.map (evalIdxTri2D intDom_b Q_bot_dom)
  let tgtTris_b := idxTris_b.map (evalIdxTri2D intTgt_b Q_bot_tgt)
  let domTris_t := idxTris_t.map (evalIdxTri2D intDom_t Q_top_dom)
  let tgtTris_t := idxTris_t.map (evalIdxTri2D intTgt_t Q_top_tgt)

  have hConf_b : IsConforming2DTriList domTris_b := hPb.2.2.2.2.2.2.1
  have hHull_bd : (⋃ d ∈ domTris_b, triHull2D d) = jordanDisk2D Q_bot_dom :=
    hPb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHull_bt : (⋃ u ∈ tgtTris_b, triHull2D u) = jordanDisk2D Q_bot_tgt :=
    hPb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCont_φb : ContinuousOn φ_b (jordanDisk2D Q_bot_dom) :=
    hPb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCont_φbinv : ContinuousOn φ_b_inv (jordanDisk2D Q_bot_tgt) :=
    hPb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaps_φb : Set.MapsTo φ_b (jordanDisk2D Q_bot_dom) (jordanDisk2D Q_bot_tgt) :=
    hPb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaps_φbinv : Set.MapsTo φ_b_inv (jordanDisk2D Q_bot_tgt) (jordanDisk2D Q_bot_dom) :=
    hPb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLeft_φb : ∀ p ∈ jordanDisk2D Q_bot_dom, φ_b_inv (φ_b p) = p :=
    hPb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRight_φb : ∀ q ∈ jordanDisk2D Q_bot_tgt, φ_b (φ_b_inv q) = q :=
    hPb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAff_φb := hPb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBdry_φb := hPb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

  have hConf_t : IsConforming2DTriList domTris_t := hPt.2.2.2.2.2.2.1
  have hHull_td : (⋃ d ∈ domTris_t, triHull2D d) = jordanDisk2D Q_top_dom :=
    hPt.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHull_tt : (⋃ u ∈ tgtTris_t, triHull2D u) = jordanDisk2D Q_top_tgt :=
    hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCont_φt : ContinuousOn φ_t (jordanDisk2D Q_top_dom) :=
    hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCont_φtinv : ContinuousOn φ_t_inv (jordanDisk2D Q_top_tgt) :=
    hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaps_φt : Set.MapsTo φ_t (jordanDisk2D Q_top_dom) (jordanDisk2D Q_top_tgt) :=
    hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaps_φtinv : Set.MapsTo φ_t_inv (jordanDisk2D Q_top_tgt) (jordanDisk2D Q_top_dom) :=
    hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLeft_φt : ∀ p ∈ jordanDisk2D Q_top_dom, φ_t_inv (φ_t p) = p :=
    hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRight_φt : ∀ q ∈ jordanDisk2D Q_top_tgt, φ_t (φ_t_inv q) = q :=
    hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAff_φt := hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBdry_φt := hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

  
  have hBaryInHull : ∀ (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (α β γ_c : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ_c → α + β + γ_c = 1 →
      d.1 ∈ triHull2D d ∧ d.2.1 ∈ triHull2D d ∧ d.2.2 ∈ triHull2D d ∧
      α • d.1 + β • d.2.1 + γ_c • d.2.2 ∈ triHull2D d := by
    intro d α β γ_c hα hβ hγ hsum
    have h1 : d.1 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
    have h2 : d.2.1 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
    have h3 : d.2.2 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
    refine ⟨h1, h2, h3, ?_⟩
    rcases eq_or_lt_of_le (add_nonneg hβ hγ) with h0 | hpos
    · have hβ0 : β = 0 := by linarith
      have hγ0_c : γ_c = 0 := by linarith
      have hα1 : α = 1 := by linarith
      rw [hα1, hβ0, hγ0_c, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact h1
    · let q := (β / (β + γ_c)) • d.2.1 + (γ_c / (β + γ_c)) • d.2.2
      have hq : q ∈ triHull2D d := by
        refine (convex_convexHull ℝ _) h2 h3
          (div_nonneg hβ (le_of_lt hpos)) (div_nonneg hγ (le_of_lt hpos)) ?_
        field_simp [ne_of_gt hpos]
      have hp : α • d.1 + (β + γ_c) • q ∈ triHull2D d :=
        (convex_convexHull ℝ _) h1 hq hα (le_of_lt hpos) (by linarith)
      have hEq : α • d.1 + (β + γ_c) • q = α • d.1 + β • d.2.1 + γ_c • d.2.2 := by
        dsimp [q]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · field_simp [ne_of_gt hpos]; ring
        · field_simp [ne_of_gt hpos]; ring
      rwa [hEq] at hp

  have hTriClosed : ∀ d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D d) := by
    intro d
    let K_cube : Set (ℝ × ℝ × ℝ) :=
      Set.prod (Set.Icc (0 : ℝ) 1) (Set.prod (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    have hK_comp : IsCompact K_cube :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    let Δ : Set (ℝ × ℝ × ℝ) :=
      {w | 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧ w.1 + w.2.1 + w.2.2 = 1}
    have hc1 : Continuous (fun w : ℝ × ℝ × ℝ => w.1) := continuous_fst
    have hc2 : Continuous (fun w : ℝ × ℝ × ℝ => w.2.1) := continuous_fst.comp continuous_snd
    have hc3 : Continuous (fun w : ℝ × ℝ × ℝ => w.2.2) := continuous_snd.comp continuous_snd
    have hΔ_closed : IsClosed Δ :=
      (isClosed_le continuous_const hc1).inter
        ((isClosed_le continuous_const hc2).inter
          ((isClosed_le continuous_const hc3).inter
            (isClosed_eq ((hc1.add hc2).add hc3) continuous_const)))
    have hΔ_sub : Δ ⊆ K_cube := fun w ⟨h1, h2, h3, hs⟩ =>
      ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩⟩
    have hΔ_comp : IsCompact Δ := hK_comp.of_isClosed_subset hΔ_closed hΔ_sub
    let bary : ℝ × ℝ × ℝ → ℝ × ℝ := fun w => w.1 • d.1 + w.2.1 • d.2.1 + w.2.2 • d.2.2
    have hbary_cont : Continuous bary := by
      have hEq : bary = fun w : ℝ × ℝ × ℝ =>
          (w.1 * d.1.1 + w.2.1 * d.2.1.1 + w.2.2 * d.2.2.1,
           w.1 * d.1.2 + w.2.1 * d.2.1.2 + w.2.2 * d.2.2.2) := by
        funext w; ext <;> dsimp [bary]
      rw [hEq]
      exact (((hc1.mul continuous_const).add (hc2.mul continuous_const)).add
        (hc3.mul continuous_const)).prodMk
        (((hc1.mul continuous_const).add (hc2.mul continuous_const)).add
          (hc3.mul continuous_const))
    have hHullEq : triHull2D d = bary '' Δ := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl
          · refine ⟨(1, 0, 0), ⟨zero_le_one, le_rfl, le_rfl, by norm_num⟩, ?_⟩
            ext <;> dsimp [bary] <;> ring
          · refine ⟨(0, 1, 0), ⟨le_rfl, zero_le_one, le_rfl, by norm_num⟩, ?_⟩
            ext <;> dsimp [bary] <;> ring
          · refine ⟨(0, 0, 1), ⟨le_rfl, le_rfl, zero_le_one, by norm_num⟩, ?_⟩
            ext <;> dsimp [bary] <;> ring
        · rintro _ ⟨w₁, ⟨ha₁, hb₁, hc₁, hs₁⟩, rfl⟩ _ ⟨w₂, ⟨ha₂, hb₂, hc₂, hs₂⟩, rfl⟩
            θ₁ θ₂ hθ₁ hθ₂ hθsum
          refine ⟨(θ₁ * w₁.1 + θ₂ * w₂.1, θ₁ * w₁.2.1 + θ₂ * w₂.2.1, θ₁ * w₁.2.2 + θ₂ * w₂.2.2),
            ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
          ext <;> dsimp [bary] <;> ring
      · rintro _ ⟨w, ⟨h1, h2, h3, hs⟩, rfl⟩
        exact (hBaryInHull d w.1 w.2.1 w.2.2 h1 h2 h3 hs).2.2.2
    rw [hHullEq]
    exact (hΔ_comp.image hbary_cont).isClosed

  have hClosedTris : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsClosed (⋃ d ∈ L, triHull2D d) := by
    intro L
    induction L with
    | nil =>
      have : (⋃ d ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D d) = ∅ := by simp
      rw [this]; exact isClosed_empty
    | cons d tl ih =>
      have hEq : (⋃ x ∈ d :: tl, triHull2D x) = triHull2D d ∪ ⋃ x ∈ tl, triHull2D x := by
        ext p; simp
      rw [hEq]
      exact (hTriClosed d).union ih

  have hClosed_bd : IsClosed (jordanDisk2D Q_bot_dom) := by rw [← hHull_bd]; exact hClosedTris _
  have hClosed_td : IsClosed (jordanDisk2D Q_top_dom) := by rw [← hHull_td]; exact hClosedTris _
  have hClosed_bt : IsClosed (jordanDisk2D Q_bot_tgt) := by rw [← hHull_bt]; exact hClosedTris _
  have hClosed_tt : IsClosed (jordanDisk2D Q_top_tgt) := by rw [← hHull_tt]; exact hClosedTris _

  
  let N := ts.length
  have hN0 : 0 < N := by omega
  have hNL : N - 1 < N := by omega
  have hts0 : ts[0]'hN0 = 0 := by
    cases ts with
    | nil => simp at hlen
    | cons a tl => simpa using hhead
  have htsL : ts[N - 1]'hNL = 1 := hLastGet ts 1 hlen hlast hNL
  have hLen_bd : Q_bot_dom.length = N + 2 := by simp [Q_bot_dom, N]
  have hLen_td : Q_top_dom.length = N + 2 := by simp [Q_top_dom, N]
  have hLen_bt : Q_bot_tgt.length = N + 2 := by simp [Q_bot_tgt, N]
  have hLen_tt : Q_top_tgt.length = N + 2 := by simp [Q_top_tgt, N]
  have hBD_chord : ∀ (j : ℕ) (hj : j < N) (hjb : j + 2 < Q_bot_dom.length),
      Q_bot_dom[j + 2]'hjb = γ (ts[N - 1 - j]'(by omega)) := by
    intro j hj hjb; dsimp [Q_bot_dom]
    rw [List.getElem_reverse, List.getElem_map]
    exact congrArg γ (hGetEq ts _ _ _ _ (by simp [N]))
  have hBT_chord : ∀ (j : ℕ) (hj : j < N) (hjb : j + 2 < Q_bot_tgt.length),
      Q_bot_tgt[j + 2]'hjb = γ_flat (ts[N - 1 - j]'(by omega)) := by
    intro j hj hjb; dsimp [Q_bot_tgt]
    rw [List.getElem_reverse, List.getElem_map]
    exact congrArg γ_flat (hGetEq ts _ _ _ _ (by simp [N]))
  have hTD_chord : ∀ (k : ℕ) (hk : k < N) (hkt : k < Q_top_dom.length),
      Q_top_dom[k]'hkt = γ (ts[k]'hk) := by
    intro k hk hkt; dsimp [Q_top_dom]
    rw [List.getElem_append_left (by simpa [N] using hk), List.getElem_map]
  have hTT_chord : ∀ (k : ℕ) (hk : k < N) (hkt : k < Q_top_tgt.length),
      Q_top_tgt[k]'hkt = γ_flat (ts[k]'hk) := by
    intro k hk hkt; dsimp [Q_top_tgt]
    rw [List.getElem_append_left (by simpa [N] using hk), List.getElem_map]
  have hTD_N : ∀ hk : N < Q_top_dom.length, Q_top_dom[N]'hk = (x₀ + 1, y_hi) := by
    intro hk; dsimp [Q_top_dom]; rw [List.getElem_append_right (by simp [N])]; simp [N]
  have hTT_N : ∀ hk : N < Q_top_tgt.length, Q_top_tgt[N]'hk = (x₀ + 1, y_hi) := by
    intro hk; dsimp [Q_top_tgt]; rw [List.getElem_append_right (by simp [N])]; simp [N]
  have hTD_N1 : ∀ hk : N + 1 < Q_top_dom.length, Q_top_dom[N + 1]'hk = (x₀, y_hi) := by
    intro hk; dsimp [Q_top_dom]; rw [List.getElem_append_right (by simp [N])]
    have h1 : N + 1 - (ts.map γ).length = 1 := by simp [N]
    rw [hGetEq [(x₀ + 1, y_hi), (x₀, y_hi)] _ 1 _ (by simp) h1]; rfl
  have hTT_N1 : ∀ hk : N + 1 < Q_top_tgt.length, Q_top_tgt[N + 1]'hk = (x₀, y_hi) := by
    intro hk; dsimp [Q_top_tgt]; rw [List.getElem_append_right (by simp [N])]
    have h1 : N + 1 - (ts.map γ_flat).length = 1 := by simp [N]
    rw [hGetEq [(x₀ + 1, y_hi), (x₀, y_hi)] _ 1 _ (by simp) h1]; rfl

  have hSeamEval : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      φ_b (γ u) = γ_flat u ∧ φ_t (γ u) = γ_flat u := by
    intro u hu
    obtain ⟨i, hi, hui⟩ := hSubdivList ts hlen hpw hN0 hNL u
      (by rw [hts0]; exact hu.1) (by rw [htsL]; exact hu.2)
    let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
    let t₁ := ts[i + 1]'hi
    have ht_lt : t₀ < t₁ :=
      List.pairwise_iff_getElem.mp hpw i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
    have hpos : 0 < t₁ - t₀ := by linarith
    let α := (u - t₀) / (t₁ - t₀)
    have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hui.1]) (le_of_lt hpos),
       (div_le_one hpos).mpr (by linarith [hui.2])⟩
    have hu_eq : u = (1 - α) * t₀ + α * t₁ := by
      dsimp [α]; field_simp [ne_of_gt hpos]; ring
    have hγu : γ u = (1 - α) • γ t₀ + α • γ t₁ := by
      conv_lhs => rw [hu_eq]
      exact haff i hi α hα
    have hγfu : γ_flat u = (1 - α) • γ_flat t₀ + α • γ_flat t₁ := by
      conv_lhs => rw [hu_eq]
      exact haff_flat i hi α hα
    constructor
    · 
      have hiN : i + 1 < N := hi
      let kb : Fin Q_bot_dom.length := ⟨N - i, by omega⟩
      have hαb : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have hmod : (kb.val + 1) % Q_bot_dom.length = (N - 1 - i) + 2 := by
        dsimp [kb]
        have heq : N - i + 1 = (N - 1 - i) + 2 := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      have hDom0 : Q_bot_dom[kb.val]'kb.isLt = γ t₁ := by
        rw [hGetEq Q_bot_dom kb.val ((N - 2 - i) + 2) kb.isLt (by omega) (by dsimp [kb]; omega),
          hBD_chord (N - 2 - i) (by omega) _]
        exact congrArg γ (hGetEq ts _ (i + 1) _ hi (by omega))
      have hDom1 : Q_bot_dom[(kb.val + 1) % Q_bot_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kb.isLt)) =
          γ t₀ := by
        rw [hGetEq Q_bot_dom _ ((N - 1 - i) + 2) _ (by omega) hmod,
          hBD_chord (N - 1 - i) (by omega) _]
        exact congrArg γ (hGetEq ts _ i _ (Nat.lt_of_succ_lt hi) (by omega))
      have hTgt0 : Q_bot_tgt.getD kb.val (0, 0) = γ_flat t₁ := by
        rw [List.getD_eq_getElem Q_bot_tgt (0, 0) (by rw [← hLen_bot]; exact kb.isLt),
          hGetEq Q_bot_tgt kb.val ((N - 2 - i) + 2) _ (by omega) (by dsimp [kb]; omega),
          hBT_chord (N - 2 - i) (by omega) _]
        exact congrArg γ_flat (hGetEq ts _ (i + 1) _ hi (by omega))
      have hTgt1 : Q_bot_tgt.getD ((kb.val + 1) % Q_bot_dom.length) (0, 0) = γ_flat t₀ := by
        rw [hmod, List.getD_eq_getElem Q_bot_tgt (0, 0) (by omega),
          hBT_chord (N - 1 - i) (by omega) _]
        exact congrArg γ_flat (hGetEq ts _ i _ (Nat.lt_of_succ_lt hi) (by omega))
      have hCombDom : (1 - (1 - α)) • (Q_bot_dom[kb.val]'kb.isLt) +
          (1 - α) • (Q_bot_dom[(kb.val + 1) % Q_bot_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kb.isLt))) =
          γ u := by
        rw [hDom0, hDom1, hγu]; ext <;> dsimp <;> ring
      rw [← hCombDom, hBdry_φb kb (1 - α) hαb, hTgt0, hTgt1, hγfu]
      ext <;> dsimp <;> ring
    · 
      have hiN : i + 1 < N := hi
      let kt : Fin Q_top_dom.length := ⟨i, by omega⟩
      have hmod : (kt.val + 1) % Q_top_dom.length = i + 1 :=
        Nat.mod_eq_of_lt (by dsimp [kt]; omega)
      have hDom0 : Q_top_dom[kt.val]'kt.isLt = γ t₀ :=
        hTD_chord i (Nat.lt_of_succ_lt hiN) kt.isLt
      have hDom1 : Q_top_dom[(kt.val + 1) % Q_top_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kt.isLt)) =
          γ t₁ := by
        rw [hGetEq Q_top_dom _ (i + 1) _ (by omega) hmod]
        exact hTD_chord (i + 1) hiN _
      have hTgt0 : Q_top_tgt.getD kt.val (0, 0) = γ_flat t₀ := by
        rw [List.getD_eq_getElem Q_top_tgt (0, 0) (by rw [← hLen_top]; exact kt.isLt)]
        exact hTT_chord i (Nat.lt_of_succ_lt hiN) _
      have hTgt1 : Q_top_tgt.getD ((kt.val + 1) % Q_top_dom.length) (0, 0) = γ_flat t₁ := by
        rw [hmod, List.getD_eq_getElem Q_top_tgt (0, 0) (by omega)]
        exact hTT_chord (i + 1) hiN _
      have hCombDom : (1 - α) • (Q_top_dom[kt.val]'kt.isLt) +
          α • (Q_top_dom[(kt.val + 1) % Q_top_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kt.isLt))) =
          γ u := by
        rw [hDom0, hDom1, hγu]
      rw [← hCombDom, hBdry_φt kt α hα, hTgt0, hTgt1, hγfu]

  
  have hFixSharedEdge : ∀ (P₁ P₂ : List (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ × ℝ),
      P₁.length = P₂.length →
      (∀ k : Fin P₁.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        φ ((1 - α) • (P₁[k.val]'k.isLt) +
            α • (P₁[(k.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) =
          (1 - α) • (P₂.getD k.val (0, 0)) + α • (P₂.getD ((k.val + 1) % P₁.length) (0, 0))) →
      ∀ (k : Fin P₁.length) (a b : ℝ × ℝ),
        P₁[k.val]'k.isLt = a →
        P₁[(k.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = b →
        P₂.getD k.val (0, 0) = a →
        P₂.getD ((k.val + 1) % P₁.length) (0, 0) = b →
        ∀ p ∈ segment ℝ a b, p ∈ jordanDisk2D P₁ ∧ φ p = p := by
    intro P₁ P₂ φ _ hBdry k a b ha₁ hb₁ ha₂ hb₂ p hp
    have hp_edge : p ∈ polyEdgeSet2D P₁ := by
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rwa [ha₁, hb₁]
    rw [segment_eq_image] at hp
    rcases hp with ⟨α, hα, rfl⟩
    refine ⟨Or.inl hp_edge, ?_⟩
    have hEq := hBdry k α hα
    rwa [ha₁, hb₁, ha₂, hb₂] at hEq

  have hOuterFix : ∀ p ∈ polyEdgeSet2D R_box,
      (p ∈ jordanDisk2D Q_bot_dom ∧ φ_b p = p) ∨
      (p ∈ jordanDisk2D Q_top_dom ∧ φ_t p = p) := by
    intro p hp
    rw [hEdge_R] at hp
    rcases hp with (⟨hx, hpy | hpy⟩ | ⟨hpx | hpx, hy⟩)
    · 
      left
      let k0 : Fin Q_bot_dom.length := ⟨0, by omega⟩
      have hmod : (k0.val + 1) % Q_bot_dom.length = 1 :=
        Nat.mod_eq_of_lt (by dsimp [k0]; omega)
      apply hFixSharedEdge Q_bot_dom Q_bot_tgt φ_b hLen_bot hBdry_φb k0 (x₀, y_lo) (x₀ + 1, y_lo)
      · rfl
      · rw [hGetEq Q_bot_dom _ 1 _ (by omega) hmod]; rfl
      · rw [List.getD_eq_getElem Q_bot_tgt (0, 0) (by dsimp [k0]; omega)]; rfl
      · rw [hmod, List.getD_eq_getElem Q_bot_tgt (0, 0) (by omega)]; rfl
      · rw [hSegHoriz x₀ (x₀ + 1) y_lo hx_le]; exact ⟨hx, hpy⟩
    · 
      right
      let kN : Fin Q_top_dom.length := ⟨N, by omega⟩
      have hmod : (kN.val + 1) % Q_top_dom.length = N + 1 :=
        Nat.mod_eq_of_lt (by dsimp [kN]; omega)
      apply hFixSharedEdge Q_top_dom Q_top_tgt φ_t hLen_top hBdry_φt kN
        (x₀ + 1, y_hi) (x₀, y_hi)
      · exact hTD_N kN.isLt
      · rw [hGetEq Q_top_dom _ (N + 1) _ (by omega) hmod]; exact hTD_N1 _
      · rw [List.getD_eq_getElem Q_top_tgt (0, 0) (by dsimp [kN]; omega)]; exact hTT_N _
      · rw [hmod, List.getD_eq_getElem Q_top_tgt (0, 0) (by omega)]; exact hTT_N1 _
      · rw [segment_symm, hSegHoriz x₀ (x₀ + 1) y_hi hx_le]; exact ⟨hx, hpy⟩
    · 
      rcases le_total p.2 y_star with hle | hge
      · 
        left
        let kL : Fin Q_bot_dom.length := ⟨N + 1, by omega⟩
        have hmod : (kL.val + 1) % Q_bot_dom.length = 0 := by
          dsimp [kL]; rw [hLen_bd, Nat.mod_self]
        apply hFixSharedEdge Q_bot_dom Q_bot_tgt φ_b hLen_bot hBdry_φb kL (x₀, y_star) (x₀, y_lo)
        · rw [hGetEq Q_bot_dom kL.val ((N - 1) + 2) kL.isLt (by omega) (by dsimp [kL]; omega),
            hBD_chord (N - 1) hNL _, hGetEq ts _ 0 _ hN0 (by omega), hts0, hγ0]
        · rw [hGetEq Q_bot_dom _ 0 _ (by omega) hmod]; rfl
        · rw [List.getD_eq_getElem Q_bot_tgt (0, 0) (by dsimp [kL]; omega),
            hGetEq Q_bot_tgt kL.val ((N - 1) + 2) _ (by omega) (by dsimp [kL]; omega),
            hBT_chord (N - 1) hNL _, hGetEq ts _ 0 _ hN0 (by omega), hts0, hγf0]
        · rw [hmod, List.getD_eq_getElem Q_bot_tgt (0, 0) (by omega)]; rfl
        · rw [segment_symm, hSegVert x₀ y_lo y_star (le_of_lt hystar.1)]
          exact ⟨hpx, ⟨hy.1, hle⟩⟩
      · 
        right
        let kL : Fin Q_top_dom.length := ⟨N + 1, by omega⟩
        have hmod : (kL.val + 1) % Q_top_dom.length = 0 := by
          dsimp [kL]; rw [hLen_td, Nat.mod_self]
        apply hFixSharedEdge Q_top_dom Q_top_tgt φ_t hLen_top hBdry_φt kL (x₀, y_hi) (x₀, y_star)
        · exact hTD_N1 kL.isLt
        · rw [hGetEq Q_top_dom _ 0 _ (by omega) hmod, hTD_chord 0 hN0 _, hts0, hγ0]
        · rw [List.getD_eq_getElem Q_top_tgt (0, 0) (by dsimp [kL]; omega)]; exact hTT_N1 _
        · rw [hmod, List.getD_eq_getElem Q_top_tgt (0, 0) (by omega),
            hTT_chord 0 hN0 _, hts0, hγf0]
        · rw [segment_symm, hSegVert x₀ y_star y_hi (le_of_lt hystar.2)]
          exact ⟨hpx, ⟨hge, hy.2⟩⟩
    · 
      rcases le_total p.2 y_star with hle | hge
      · 
        left
        let k1 : Fin Q_bot_dom.length := Fin.mk 1 (by omega)
        have hk1_val : k1.val = 1 := rfl
        have hmod : (k1.val + 1) % Q_bot_dom.length = 2 := by
          rw [hk1_val]; exact Nat.mod_eq_of_lt (by omega)
        apply hFixSharedEdge Q_bot_dom Q_bot_tgt φ_b hLen_bot hBdry_φb k1
          (x₀ + 1, y_lo) (x₀ + 1, y_star)
        · rfl
        · rw [hGetEq Q_bot_dom _ (0 + 2) _ (by omega) hmod,
            hBD_chord 0 hN0 _, hGetEq ts _ (N - 1) _ hNL (by omega), htsL, hγ1]
        · rw [hk1_val, List.getD_eq_getElem Q_bot_tgt (0, 0) (by omega)]; rfl
        · rw [hmod, List.getD_eq_getElem Q_bot_tgt (0, 0) (by omega),
            hGetEq Q_bot_tgt 2 (0 + 2) _ (by omega) rfl,
            hBT_chord 0 hN0 _, hGetEq ts _ (N - 1) _ hNL (by omega), htsL, hγf1]
        · rw [hSegVert (x₀ + 1) y_lo y_star (le_of_lt hystar.1)]
          exact ⟨hpx, ⟨hy.1, hle⟩⟩
      · 
        right
        let kR : Fin Q_top_dom.length := ⟨N - 1, by omega⟩
        have hmod : (kR.val + 1) % Q_top_dom.length = N := by
          dsimp [kR]
          have heq : N - 1 + 1 = N := by omega
          rw [heq, Nat.mod_eq_of_lt (by omega)]
        apply hFixSharedEdge Q_top_dom Q_top_tgt φ_t hLen_top hBdry_φt kR
          (x₀ + 1, y_star) (x₀ + 1, y_hi)
        · rw [hTD_chord (N - 1) hNL kR.isLt, htsL, hγ1]
        · rw [hGetEq Q_top_dom _ N _ (by omega) hmod]; exact hTD_N _
        · rw [List.getD_eq_getElem Q_top_tgt (0, 0) (by dsimp [kR]; omega),
            hTT_chord (N - 1) hNL _, htsL, hγf1]
        · rw [hmod, List.getD_eq_getElem Q_top_tgt (0, 0) (by omega)]; exact hTT_N _
        · rw [hSegVert (x₀ + 1) y_star y_hi (le_of_lt hystar.2)]
          exact ⟨hpx, ⟨hge, hy.2⟩⟩

  
  let domTris_rect := domTris_b ++ domTris_t
  let ψ_rect : ℝ × ℝ → ℝ × ℝ := fun p => if p ∈ jordanDisk2D Q_bot_dom then φ_b p else φ_t p
  let ψ_rect_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
    if q ∈ jordanDisk2D Q_bot_tgt then φ_b_inv q else φ_t_inv q

  have hEq_ψ_b : Set.EqOn ψ_rect φ_b (jordanDisk2D Q_bot_dom) :=
    fun p hp => if_pos hp
  have hEq_ψ_t : Set.EqOn ψ_rect φ_t (jordanDisk2D Q_top_dom) := by
    intro p hp
    by_cases hpb : p ∈ jordanDisk2D Q_bot_dom
    · have hp_inter : p ∈ jordanDisk2D Q_bot_dom ∩ jordanDisk2D Q_top_dom := ⟨hpb, hp⟩
      rw [hInter_dom] at hp_inter
      rcases hp_inter with ⟨u, hu, rfl⟩
      dsimp [ψ_rect]; rw [if_pos hpb, (hSeamEval u hu).1, (hSeamEval u hu).2]
    · dsimp [ψ_rect]; rw [if_neg hpb]

  have hEq_ψinv_b : Set.EqOn ψ_rect_inv φ_b_inv (jordanDisk2D Q_bot_tgt) :=
    fun q hq => if_pos hq
  have hEq_ψinv_t : Set.EqOn ψ_rect_inv φ_t_inv (jordanDisk2D Q_top_tgt) := by
    intro q hq
    by_cases hqb : q ∈ jordanDisk2D Q_bot_tgt
    · have hq_inter : q ∈ jordanDisk2D Q_bot_tgt ∩ jordanDisk2D Q_top_tgt := ⟨hqb, hq⟩
      rw [hInter_tgt] at hq_inter
      rcases hq_inter with ⟨u, hu, rfl⟩
      have hγu_inter : γ u ∈ jordanDisk2D Q_bot_dom ∩ jordanDisk2D Q_top_dom := by
        rw [hInter_dom]; exact ⟨u, hu, rfl⟩
      dsimp [ψ_rect_inv]
      rw [if_pos hqb, ← (hSeamEval u hu).1, hLeft_φb (γ u) hγu_inter.1]
      rw [(hSeamEval u hu).1, ← (hSeamEval u hu).2, hLeft_φt (γ u) hγu_inter.2]
    · dsimp [ψ_rect_inv]; rw [if_neg hqb]

  refine ⟨domTris_rect, ψ_rect, ψ_rect_inv, ?_, hInt_R, hDisk_R, ?_⟩
  · refine ⟨hSimple_R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      rw [hwRay_R]
      split_ifs <;> simp
    · intro d hd
      rw [List.mem_append] at hd
      rcases hd with hdb | hdt
      · exact hConf_b.2.1 d hdb
      · exact hConf_t.2.1 d hdt
    · have hSplit : (⋃ d ∈ domTris_rect, triHull2D d) =
          (⋃ d ∈ domTris_b, triHull2D d) ∪ (⋃ d ∈ domTris_t, triHull2D d) := by
        ext p
        simp only [domTris_rect, Set.mem_iUnion, Set.mem_union, List.mem_append]
        constructor
        · rintro ⟨d, hdb | hdt, hp⟩
          · exact Or.inl ⟨d, hdb, hp⟩
          · exact Or.inr ⟨d, hdt, hp⟩
        · rintro (⟨d, hdb, hp⟩ | ⟨d, hdt, hp⟩)
          · exact ⟨d, Or.inl hdb, hp⟩
          · exact ⟨d, Or.inr hdt, hp⟩
      rw [hSplit, hHull_bd, hHull_td, hUnion_dom]
    · rw [← hUnion_dom]
      exact (hCont_φb.congr hEq_ψ_b).union_of_isClosed (hCont_φt.congr hEq_ψ_t)
        hClosed_bd hClosed_td
    · rw [← hUnion_tgt]
      exact (hCont_φbinv.congr hEq_ψinv_b).union_of_isClosed (hCont_φtinv.congr hEq_ψinv_t)
        hClosed_bt hClosed_tt
    · intro p hp
      rw [← hUnion_dom] at hp
      rw [← hUnion_tgt]
      rcases hp with hpb | hpt
      · rw [hEq_ψ_b hpb]; exact Or.inl (hMaps_φb hpb)
      · rw [hEq_ψ_t hpt]; exact Or.inr (hMaps_φt hpt)
    · intro q hq
      rw [← hUnion_tgt] at hq
      rw [← hUnion_dom]
      rcases hq with hqb | hqt
      · rw [hEq_ψinv_b hqb]; exact Or.inl (hMaps_φbinv hqb)
      · rw [hEq_ψinv_t hqt]; exact Or.inr (hMaps_φtinv hqt)
    · intro p hp
      rw [← hUnion_dom] at hp
      rcases hp with hpb | hpt
      · rw [hEq_ψ_b hpb, hEq_ψinv_b (hMaps_φb hpb), hLeft_φb p hpb]
      · rw [hEq_ψ_t hpt, hEq_ψinv_t (hMaps_φt hpt), hLeft_φt p hpt]
    · intro q hq
      rw [← hUnion_tgt] at hq
      rcases hq with hqb | hqt
      · rw [hEq_ψinv_b hqb, hEq_ψ_b (hMaps_φbinv hqb), hRight_φb q hqb]
      · rw [hEq_ψinv_t hqt, hEq_ψ_t (hMaps_φtinv hqt), hRight_φt q hqt]
    · intro p hp
      rcases hOuterFix p hp with ⟨hpb, heqb⟩ | ⟨hpt, heqt⟩
      · rw [hEq_ψ_b hpb, heqb]
      · rw [hEq_ψ_t hpt, heqt]
    · intro d hd α β γ_c hα hβ hγ hsum
      obtain ⟨hd1, hd2, hd3, hdp⟩ := hBaryInHull d α β γ_c hα hβ hγ hsum
      rw [List.mem_append] at hd
      rcases hd with hdb | hdt
      · have hSub : triHull2D d ⊆ jordanDisk2D Q_bot_dom := by
          rw [← hHull_bd]; exact Set.subset_biUnion_of_mem hdb
        rcases List.mem_map.mp hdb with ⟨t, ht, rfl⟩
        let d₀ := evalIdxTri2D intDom_b Q_bot_dom t
        let u₀ := evalIdxTri2D intTgt_b Q_bot_tgt t
        have hv1 : φ_b d₀.1 = u₀.1 := by
          simpa using hAff_φb t ht 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
        have hv2 : φ_b d₀.2.1 = u₀.2.1 := by
          simpa using hAff_φb t ht 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
        have hv3 : φ_b d₀.2.2 = u₀.2.2 := by
          simpa using hAff_φb t ht 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)
        rw [hEq_ψ_b (hSub hdp), hEq_ψ_b (hSub hd1), hEq_ψ_b (hSub hd2), hEq_ψ_b (hSub hd3),
          hv1, hv2, hv3]
        exact hAff_φb t ht α β γ_c hα hβ hγ hsum
      · have hSub : triHull2D d ⊆ jordanDisk2D Q_top_dom := by
          rw [← hHull_td]; exact Set.subset_biUnion_of_mem hdt
        rcases List.mem_map.mp hdt with ⟨t, ht, rfl⟩
        let d₀ := evalIdxTri2D intDom_t Q_top_dom t
        let u₀ := evalIdxTri2D intTgt_t Q_top_tgt t
        have hv1 : φ_t d₀.1 = u₀.1 := by
          simpa using hAff_φt t ht 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
        have hv2 : φ_t d₀.2.1 = u₀.2.1 := by
          simpa using hAff_φt t ht 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
        have hv3 : φ_t d₀.2.2 = u₀.2.2 := by
          simpa using hAff_φt t ht 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)
        rw [hEq_ψ_t (hSub hdp), hEq_ψ_t (hSub hd1), hEq_ψ_t (hSub hd2), hEq_ψ_t (hSub hd3),
          hv1, hv2, hv3]
        exact hAff_φt t ht α β γ_c hα hβ hγ hsum
  · intro u hu
    have hγu_mem : γ u ∈ jordanDisk2D Q_bot_dom := by
      have h : γ u ∈ jordanDisk2D Q_bot_dom ∩ jordanDisk2D Q_top_dom := by
        rw [hInter_dom]; exact ⟨u, hu, rfl⟩
      exact h.1
    rw [hEq_ψ_b hγu_mem, (hSeamEval u hu).1]


theorem substrip_slab_shear_and_unit_box_cone : (∀ (x₀ Δ_x y_lo y_hi y_star y_tgt : ℝ),
      0 < y_hi - y_lo → y_hi - y_lo ≤ 1 →
      y_star ∈ Set.Ioo y_lo y_hi →
      y_tgt ∈ Set.Ioo y_lo y_hi →
      ∃ Ψ_slide Ψ_slide_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_slide Ψ_slide_inv ∧
        (∀ p : ℝ × ℝ, (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ_slide p = p) ∧
        (∀ u : ℝ, Ψ_slide (x₀ + u, y_star) = (Δ_x + u, y_tgt))) ∧
    (∀ Φ Φ_inv : ℝ × ℝ → ℝ × ℝ,
      wt2IsZ2EquivBij Φ Φ_inv →
      (∀ θ : ℝ, Φ (θ, 1 / 8) = (θ, 1 / 8)) →
      (∀ z : ℝ, Φ (0, z) = (0, z)) →
      wt2IsZ2EquivIsotopicToId Φ) :=
by
  constructor
  · intro x₀ Δ_x y_lo y_hi y_star y_tgt hy_pos hy_le1 hystar hytgt
    classical
    let tentMu : ℝ → ℝ → ℝ := fun y_a z =>
      max 0 (min ((z - y_lo) / (y_a - y_lo)) ((y_hi - z) / (y_hi - y_a)))
    let tentWeight : ℝ → ℝ → ℝ := fun y_a y =>
      tentMu y_a (y - (Int.floor (y - y_lo) : ℝ))
    let slideMap : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun δ_x y_a y_b p =>
      let w := tentWeight y_a p.2
      (p.1 + w * δ_x, p.2 + w * (y_b - y_a))

    have hMu_le_lo : ∀ y_a ∈ Set.Ioo y_lo y_hi, ∀ z : ℝ, z ≤ y_lo → tentMu y_a z = 0 := by
      intro y_a hy_a z hz
      have hd1 : 0 < y_a - y_lo := sub_pos.mpr hy_a.1
      have hq1 : (z - y_lo) / (y_a - y_lo) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hd1)
      exact max_eq_left (le_trans (min_le_left _ _) hq1)

    have hMu_ge_hi : ∀ y_a ∈ Set.Ioo y_lo y_hi, ∀ z : ℝ, y_hi ≤ z → tentMu y_a z = 0 := by
      intro y_a hy_a z hz
      have hd2 : 0 < y_hi - y_a := sub_pos.mpr hy_a.2
      have hq2 : (y_hi - z) / (y_hi - y_a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hd2)
      exact max_eq_left (le_trans (min_le_right _ _) hq2)

    have hMu_lo_mid : ∀ y_a ∈ Set.Ioo y_lo y_hi, ∀ z : ℝ,
        y_lo ≤ z → z ≤ y_a → tentMu y_a z = (z - y_lo) / (y_a - y_lo) := by
      intro y_a hy_a z hz1 hz2
      have hd1 : 0 < y_a - y_lo := sub_pos.mpr hy_a.1
      have hd2 : 0 < y_hi - y_a := sub_pos.mpr hy_a.2
      have hq1_0 : 0 ≤ (z - y_lo) / (y_a - y_lo) := div_nonneg (by linarith) (le_of_lt hd1)
      have hq1_1 : (z - y_lo) / (y_a - y_lo) ≤ 1 := (div_le_one hd1).mpr (by linarith)
      have hq2_1 : 1 ≤ (y_hi - z) / (y_hi - y_a) := (one_le_div hd2).mpr (by linarith)
      dsimp only [tentMu]
      rw [min_eq_left (le_trans hq1_1 hq2_1), max_eq_right hq1_0]

    have hMu_mid_hi : ∀ y_a ∈ Set.Ioo y_lo y_hi, ∀ z : ℝ,
        y_a ≤ z → z ≤ y_hi → tentMu y_a z = (y_hi - z) / (y_hi - y_a) := by
      intro y_a hy_a z hz1 hz2
      have hd1 : 0 < y_a - y_lo := sub_pos.mpr hy_a.1
      have hd2 : 0 < y_hi - y_a := sub_pos.mpr hy_a.2
      have hq2_0 : 0 ≤ (y_hi - z) / (y_hi - y_a) := div_nonneg (by linarith) (le_of_lt hd2)
      have hq2_1 : (y_hi - z) / (y_hi - y_a) ≤ 1 := (div_le_one hd2).mpr (by linarith)
      have hq1_1 : 1 ≤ (z - y_lo) / (y_a - y_lo) := (one_le_div hd1).mpr (by linarith)
      dsimp only [tentMu]
      rw [min_eq_right (le_trans hq2_1 hq1_1), max_eq_right hq2_0]

    have hMu_bounds : ∀ y_a ∈ Set.Ioo y_lo y_hi, ∀ z : ℝ,
        0 ≤ tentMu y_a z ∧ tentMu y_a z ≤ 1 := by
      intro y_a hy_a z
      refine ⟨le_max_left 0 _, max_le zero_le_one ?_⟩
      rcases le_total z y_a with hle | hge
      · exact le_trans (min_le_left _ _) ((div_le_one (sub_pos.mpr hy_a.1)).mpr (by linarith))
      · exact le_trans (min_le_right _ _) ((div_le_one (sub_pos.mpr hy_a.2)).mpr (by linarith))

    have hWeight_per : ∀ (y_a y : ℝ) (n : ℤ),
        tentWeight y_a (y + (n : ℝ)) = tentWeight y_a y := by
      intro y_a y n
      dsimp only [tentWeight]
      have hfl : Int.floor (y + (n : ℝ) - y_lo) = Int.floor (y - y_lo) + n := by
        rw [show y + (n : ℝ) - y_lo = (y - y_lo) + (n : ℝ) by ring]
        exact Int.floor_add_intCast (y - y_lo) n
      rw [hfl]
      push_cast
      congr 1
      ring

    have hWeight_strip : ∀ y_a ∈ Set.Ioo y_lo y_hi, ∀ (N : ℤ),
        ∀ y ∈ Set.Icc (y_lo + (N : ℝ)) (y_lo + (N : ℝ) + 1),
          tentWeight y_a y = tentMu y_a (y - (N : ℝ)) := by
      intro y_a hy_a N y hy
      rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · dsimp only [tentWeight]
        have hfl : Int.floor (y_lo + (N : ℝ) + 1 - y_lo) = N + 1 := by
          rw [show y_lo + (N : ℝ) + 1 - y_lo = ((N + 1 : ℤ) : ℝ) by push_cast; ring]
          exact Int.floor_intCast (N + 1)
        rw [hfl]
        have hL : y_lo + (N : ℝ) + 1 - ((N + 1 : ℤ) : ℝ) = y_lo := by push_cast; ring
        have hR : y_lo + (N : ℝ) + 1 - (N : ℝ) = y_lo + 1 := by ring
        rw [hL, hR, hMu_le_lo y_a hy_a y_lo le_rfl, hMu_ge_hi y_a hy_a (y_lo + 1) (by linarith)]
      · dsimp only [tentWeight]
        have hfl : Int.floor (y - y_lo) = N :=
          Int.floor_eq_iff.mpr ⟨by linarith [hy.1], by linarith⟩
        rw [hfl]

    have hWeight_cont : ∀ y_a ∈ Set.Ioo y_lo y_hi, Continuous (tentWeight y_a) := by
      intro y_a hy_a
      have hCont_mu : Continuous (tentMu y_a) :=
        continuous_const.max
          (((continuous_id.sub continuous_const).div_const _).min
            ((continuous_const.sub continuous_id).div_const _))
      rw [continuous_iff_continuousAt]
      intro y₀
      let N : ℤ := Int.floor (y₀ - y_lo)
      let I₁ : Set ℝ := Set.Icc (y_lo + ((N - 1 : ℤ) : ℝ)) (y_lo + ((N - 1 : ℤ) : ℝ) + 1)
      let I₂ : Set ℝ := Set.Icc (y_lo + (N : ℝ)) (y_lo + (N : ℝ) + 1)
      have hC₁ : ContinuousOn (tentWeight y_a) I₁ :=
        (hCont_mu.comp (continuous_id.sub continuous_const)).continuousOn.congr
          (fun y hy => hWeight_strip y_a hy_a (N - 1) y hy)
      have hC₂ : ContinuousOn (tentWeight y_a) I₂ :=
        (hCont_mu.comp (continuous_id.sub continuous_const)).continuousOn.congr
          (fun y hy => hWeight_strip y_a hy_a N y hy)
      have hCU : ContinuousOn (tentWeight y_a) (I₁ ∪ I₂) :=
        hC₁.union_of_isClosed hC₂ isClosed_Icc isClosed_Icc
      have hlo : y_lo + (N : ℝ) - 1 < y₀ := by
        dsimp only [N]
        linarith [Int.floor_le (y₀ - y_lo)]
      have hhi : y₀ < y_lo + (N : ℝ) + 1 := by
        dsimp only [N]
        linarith [Int.lt_floor_add_one (y₀ - y_lo)]
      refine hCU.continuousAt (Filter.mem_of_superset (Icc_mem_nhds hlo hhi) ?_)
      rintro y ⟨hy1, hy2⟩
      rcases le_total y (y_lo + (N : ℝ)) with hle | hge
      · exact Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩
      · exact Or.inr ⟨hge, hy2⟩

    have hSlide_cont : ∀ (δ_x y_a y_b : ℝ), y_a ∈ Set.Ioo y_lo y_hi →
        Continuous (slideMap δ_x y_a y_b) := by
      intro δ_x y_a y_b hy_a
      exact (continuous_fst.add (((hWeight_cont y_a hy_a).comp continuous_snd).mul continuous_const)).prodMk
        (continuous_snd.add (((hWeight_cont y_a hy_a).comp continuous_snd).mul continuous_const))

    have hWeight_self_inv : ∀ y_a ∈ Set.Ioo y_lo y_hi, ∀ y_b ∈ Set.Ioo y_lo y_hi, ∀ y : ℝ,
        tentWeight y_b (y + tentWeight y_a y * (y_b - y_a)) = tentWeight y_a y := by
      intro y_a hy_a y_b hy_b y
      let n : ℤ := Int.floor (y - y_lo)
      let y₀ : ℝ := y - (n : ℝ)
      have hy₀_lo : y_lo ≤ y₀ := by
        dsimp only [y₀, n]
        linarith [Int.floor_le (y - y_lo)]
      have hy₀_hi : y₀ < y_lo + 1 := by
        dsimp only [y₀, n]
        linarith [Int.lt_floor_add_one (y - y_lo)]
      let σ : ℝ := tentMu y_a y₀
      have hσ_eq_w : tentWeight y_a y = σ := rfl
      have hσ_bounds : 0 ≤ σ ∧ σ ≤ 1 := hMu_bounds y_a hy_a y₀
      let y₀' : ℝ := y₀ + σ * (y_b - y_a)
      have h_shift : y + tentWeight y_a y * (y_b - y_a) = y₀' + (n : ℝ) := by
        rw [hσ_eq_w]
        dsimp only [y₀', y₀]
        ring
      rw [h_shift, hWeight_per y_b y₀' n, hσ_eq_w]
      rcases le_or_gt y₀ y_a with h1 | h1
      · have hσ_val : σ = (y₀ - y_lo) / (y_a - y_lo) := hMu_lo_mid y_a hy_a y₀ hy₀_lo h1
        have h_mul : σ * (y_a - y_lo) = y₀ - y_lo := by
          rw [hσ_val]
          exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hy_a.1))
        have hy₀'_diff : y₀' - y_lo = σ * (y_b - y_lo) := by
          calc y₀' - y_lo = (y₀ - y_lo) + σ * (y_b - y_a) := by dsimp only [y₀']; ring
            _ = σ * (y_a - y_lo) + σ * (y_b - y_a) := by rw [← h_mul]
            _ = σ * (y_b - y_lo) := by ring
        have hd_b1 : 0 < y_b - y_lo := sub_pos.mpr hy_b.1
        have h_nonneg : 0 ≤ σ * (y_b - y_lo) := mul_nonneg hσ_bounds.1 (le_of_lt hd_b1)
        have h_le_b : σ * (y_b - y_lo) ≤ y_b - y_lo := by
          calc σ * (y_b - y_lo) ≤ 1 * (y_b - y_lo) :=
              mul_le_mul_of_nonneg_right hσ_bounds.2 (le_of_lt hd_b1)
            _ = y_b - y_lo := one_mul _
        have hy₀'_lo : y_lo ≤ y₀' := by linarith
        have hy₀'_ub : y₀' ≤ y_b := by linarith
        have hy₀'_strip : y₀' ∈ Set.Icc (y_lo + ((0 : ℤ) : ℝ)) (y_lo + ((0 : ℤ) : ℝ) + 1) :=
          ⟨by push_cast; linarith, by push_cast; linarith [hy_b.2]⟩
        rw [hWeight_strip y_b hy_b 0 y₀' hy₀'_strip]
        simp only [Int.cast_zero, sub_zero]
        rw [hMu_lo_mid y_b hy_b y₀' hy₀'_lo hy₀'_ub, hy₀'_diff]
        exact mul_div_cancel_right₀ σ (ne_of_gt hd_b1)
      · rcases le_or_gt y₀ y_hi with h2 | h2
        · have hσ_val : σ = (y_hi - y₀) / (y_hi - y_a) :=
            hMu_mid_hi y_a hy_a y₀ (le_of_lt h1) h2
          have h_mul : σ * (y_hi - y_a) = y_hi - y₀ := by
            rw [hσ_val]
            exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hy_a.2))
          have hy₀'_diff : y_hi - y₀' = σ * (y_hi - y_b) := by
            calc y_hi - y₀' = (y_hi - y₀) - σ * (y_b - y_a) := by dsimp only [y₀']; ring
              _ = σ * (y_hi - y_a) - σ * (y_b - y_a) := by rw [← h_mul]
              _ = σ * (y_hi - y_b) := by ring
          have hd_b2 : 0 < y_hi - y_b := sub_pos.mpr hy_b.2
          have h_nonneg : 0 ≤ σ * (y_hi - y_b) := mul_nonneg hσ_bounds.1 (le_of_lt hd_b2)
          have h_le_b : σ * (y_hi - y_b) ≤ y_hi - y_b := by
            calc σ * (y_hi - y_b) ≤ 1 * (y_hi - y_b) :=
                mul_le_mul_of_nonneg_right hσ_bounds.2 (le_of_lt hd_b2)
              _ = y_hi - y_b := one_mul _
          have hy₀'_lb : y_b ≤ y₀' := by linarith
          have hy₀'_hi : y₀' ≤ y_hi := by linarith
          have hy₀'_strip : y₀' ∈ Set.Icc (y_lo + ((0 : ℤ) : ℝ)) (y_lo + ((0 : ℤ) : ℝ) + 1) :=
            ⟨by push_cast; linarith [hy_b.1], by push_cast; linarith⟩
          rw [hWeight_strip y_b hy_b 0 y₀' hy₀'_strip]
          simp only [Int.cast_zero, sub_zero]
          rw [hMu_mid_hi y_b hy_b y₀' hy₀'_lb hy₀'_hi, hy₀'_diff]
          exact mul_div_cancel_right₀ σ (ne_of_gt hd_b2)
        · have hσ_val : σ = 0 := hMu_ge_hi y_a hy_a y₀ (le_of_lt h2)
          have hy₀'_eq : y₀' = y₀ := by
            dsimp only [y₀']
            rw [hσ_val]
            ring
          have hy₀_strip : y₀ ∈ Set.Icc (y_lo + ((0 : ℤ) : ℝ)) (y_lo + ((0 : ℤ) : ℝ) + 1) :=
            ⟨by push_cast; linarith, by push_cast; linarith⟩
          rw [hy₀'_eq, hσ_val, hWeight_strip y_b hy_b 0 y₀ hy₀_strip]
          simp only [Int.cast_zero, sub_zero]
          exact hMu_ge_hi y_b hy_b y₀ (le_of_lt h2)

    have hSlide_left_inv : ∀ (δ_x : ℝ), ∀ y_a ∈ Set.Ioo y_lo y_hi, ∀ y_b ∈ Set.Ioo y_lo y_hi,
        ∀ p : ℝ × ℝ, slideMap (-δ_x) y_b y_a (slideMap δ_x y_a y_b p) = p := by
      intro δ_x y_a hy_a y_b hy_b p
      dsimp only [slideMap]
      rw [hWeight_self_inv y_a hy_a y_b hy_b p.2]
      ext <;> dsimp <;> ring

    have hSlide_z2 : ∀ (δ_x y_a y_b : ℝ) (p : ℝ × ℝ) (k n : ℤ),
        slideMap δ_x y_a y_b (p.1 + (k : ℝ), p.2 + (n : ℝ)) =
          ((slideMap δ_x y_a y_b p).1 + (k : ℝ), (slideMap δ_x y_a y_b p).2 + (n : ℝ)) := by
      intro δ_x y_a y_b p k n
      dsimp only [slideMap]
      rw [hWeight_per y_a p.2 n]
      ext <;> dsimp <;> ring

    let Ψ_slide : ℝ × ℝ → ℝ × ℝ := slideMap (Δ_x - x₀) y_star y_tgt
    let Ψ_slide_inv : ℝ × ℝ → ℝ × ℝ := slideMap (x₀ - Δ_x) y_tgt y_star

    have hBij_slide : wt2IsZ2EquivBij Ψ_slide Ψ_slide_inv := by
      refine ⟨hSlide_cont _ _ _ hystar, hSlide_cont _ _ _ hytgt, ?_, ?_,
        hSlide_z2 (Δ_x - x₀) y_star y_tgt⟩
      · intro p
        have hneg : x₀ - Δ_x = -(Δ_x - x₀) := by ring
        dsimp only [Ψ_slide, Ψ_slide_inv]
        rw [hneg]
        exact hSlide_left_inv (Δ_x - x₀) y_star hystar y_tgt hytgt p
      · intro q
        have hneg : Δ_x - x₀ = -(x₀ - Δ_x) := by ring
        dsimp only [Ψ_slide, Ψ_slide_inv]
        rw [hneg]
        exact hSlide_left_inv (x₀ - Δ_x) y_tgt hytgt y_star hystar q

    have hIso_slide : wt2IsZ2EquivIsotopicToId Ψ_slide := by
      let H_slide : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tp =>
        ((1 - tp.1) * tp.2.1 + tp.1 * (Ψ_slide tp.2).1,
         (1 - tp.1) * tp.2.2 + tp.1 * (Ψ_slide tp.2).2)
      have hCont_H : Continuous H_slide := by
        have hCΨ : Continuous Ψ_slide := hBij_slide.1
        exact (((continuous_const.sub continuous_fst).mul (continuous_fst.comp continuous_snd)).add
          (continuous_fst.mul (continuous_fst.comp (hCΨ.comp continuous_snd)))).prodMk
          (((continuous_const.sub continuous_fst).mul (continuous_snd.comp continuous_snd)).add
            (continuous_fst.mul (continuous_snd.comp (hCΨ.comp continuous_snd))))
      refine ⟨H_slide, hCont_H.continuousOn, ?_, ?_, ?_, ?_⟩
      · intro t ht
        let y_bt : ℝ := (1 - t) * y_star + t * y_tgt
        have hy_bt : y_bt ∈ Set.Ioo y_lo y_hi := by
          rcases ht with ⟨ht0, ht1⟩
          constructor
          · have h1 : 0 ≤ (1 - t) * (y_star - y_lo) :=
              mul_nonneg (by linarith) (by linarith [hystar.1])
            have h2 : 0 ≤ t * (y_tgt - y_lo) :=
              mul_nonneg ht0 (by linarith [hytgt.1])
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · dsimp only [y_bt]; linarith [hystar.1]
            · have h2' : 0 < t * (y_tgt - y_lo) :=
                mul_pos ht_pos (by linarith [hytgt.1])
              dsimp only [y_bt]; linarith
          · have h1 : 0 ≤ (1 - t) * (y_hi - y_star) :=
              mul_nonneg (by linarith) (by linarith [hystar.2])
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · dsimp only [y_bt]; linarith [hystar.2]
            · have h2' : 0 < t * (y_hi - y_tgt) :=
                mul_pos ht_pos (by linarith [hytgt.2])
              dsimp only [y_bt]; linarith
        have hEq_slice : (fun p : ℝ × ℝ => H_slide (t, p)) =
            slideMap (t * (Δ_x - x₀)) y_star y_bt := by
          funext p
          dsimp only [H_slide, Ψ_slide, slideMap, y_bt]
          ext <;> dsimp <;> ring
        rw [hEq_slice]
        exact Function.bijective_iff_has_inverse.mpr
          ⟨slideMap (-(t * (Δ_x - x₀))) y_bt y_star,
           hSlide_left_inv (t * (Δ_x - x₀)) y_star hystar y_bt hy_bt,
           fun q => by
             simpa only [neg_neg] using
               hSlide_left_inv (-(t * (Δ_x - x₀))) y_bt hy_bt y_star hystar q⟩
      · intro t _ p k n
        dsimp only [H_slide]
        rw [hBij_slide.2.2.2.2 p k n]
        ext <;> dsimp <;> ring
      · intro p
        dsimp only [H_slide]
        ext <;> dsimp <;> ring
      · intro p
        dsimp only [H_slide]
        ext <;> dsimp <;> ring

    have hFix_slide : ∀ p : ℝ × ℝ,
        (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ_slide p = p := by
      intro p hp
      let n : ℤ := Int.floor (p.2 - y_lo)
      let z : ℝ := p.2 - (n : ℝ)
      have hz_lo : y_lo ≤ z := by
        dsimp only [z, n]
        linarith [Int.floor_le (p.2 - y_lo)]
      have hz_not : z ∉ Set.Ioo y_lo y_hi := hp n
      have hw0 : tentWeight y_star p.2 = 0 := by
        change tentMu y_star z = 0
        rcases eq_or_lt_of_le hz_lo with heq | hgt
        · exact hMu_le_lo y_star hystar z (le_of_eq heq.symm)
        · have hge_hi : y_hi ≤ z := by
            by_contra hlt
            exact hz_not ⟨hgt, lt_of_not_ge hlt⟩
          exact hMu_ge_hi y_star hystar z hge_hi
      dsimp only [Ψ_slide, slideMap]
      rw [hw0]
      ext <;> dsimp <;> ring

    have hTgt_slide : ∀ u : ℝ, Ψ_slide (x₀ + u, y_star) = (Δ_x + u, y_tgt) := by
      intro u
      have hfl : Int.floor (y_star - y_lo) = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hystar.1],
          by norm_num; linarith [hystar.2]⟩
      have hw1 : tentWeight y_star y_star = 1 := by
        dsimp only [tentWeight]
        rw [hfl]
        simp only [Int.cast_zero, sub_zero]
        rw [hMu_lo_mid y_star hystar y_star (le_of_lt hystar.1) le_rfl]
        exact div_self (ne_of_gt (sub_pos.mpr hystar.1))
      dsimp only [Ψ_slide, slideMap]
      rw [hw1]
      ext <;> dsimp <;> ring

    
    have hPA_slide : ∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ),
        a < b → wt2Is1DPAOn a b γ → wt2Is1DPAOn a b (Ψ_slide ∘ γ) := by
      have hAffOnInterval : ∀ (L R A B : ℝ),
          (∀ y ∈ Set.Icc L R, tentWeight y_star y = A * y + B) →
          ∀ q₀ q₁ : ℝ × ℝ, q₀.2 ∈ Set.Icc L R → q₁.2 ∈ Set.Icc L R →
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            Ψ_slide ((1 - α) • q₀ + α • q₁) = (1 - α) • Ψ_slide q₀ + α • Ψ_slide q₁ := by
        intro L R A B hAB q₀ q₁ hq₀ hq₁ α ⟨hα0, hα1⟩
        have h1α : 0 ≤ 1 - α := by linarith
        have hqα_mem : ((1 - α) • q₀ + α • q₁).2 ∈ Set.Icc L R := by
          change L ≤ (1 - α) * q₀.2 + α * q₁.2 ∧ (1 - α) * q₀.2 + α * q₁.2 ≤ R
          constructor
          · calc L = (1 - α) * L + α * L := by ring
              _ ≤ (1 - α) * q₀.2 + α * q₁.2 :=
                add_le_add (mul_le_mul_of_nonneg_left hq₀.1 h1α)
                  (mul_le_mul_of_nonneg_left hq₁.1 hα0)
          · calc (1 - α) * q₀.2 + α * q₁.2 ≤ (1 - α) * R + α * R :=
                add_le_add (mul_le_mul_of_nonneg_left hq₀.2 h1α)
                  (mul_le_mul_of_nonneg_left hq₁.2 hα0)
              _ = R := by ring
        have hw₀ := hAB q₀.2 hq₀
        have hw₁ := hAB q₁.2 hq₁
        have hwα := hAB ((1 - α) • q₀ + α • q₁).2 hqα_mem
        dsimp only [Ψ_slide, slideMap]
        rw [hw₀, hw₁, hwα]
        ext <;> simp <;> ring

      have hSlab1 : ∀ (N : ℤ), ∀ y ∈ Set.Icc (y_lo + (N : ℝ)) (y_star + (N : ℝ)),
          tentWeight y_star y =
            (1 / (y_star - y_lo)) * y + (-((N : ℝ) + y_lo) / (y_star - y_lo)) := by
        intro N y hy
        have hy_strip : y ∈ Set.Icc (y_lo + (N : ℝ)) (y_lo + (N : ℝ) + 1) :=
          ⟨hy.1, by linarith [hy.2, hystar.2]⟩
        rw [hWeight_strip y_star hystar N y hy_strip,
            hMu_lo_mid y_star hystar (y - (N : ℝ)) (by linarith [hy.1]) (by linarith [hy.2])]
        ring

      have hSlab2 : ∀ (N : ℤ), ∀ y ∈ Set.Icc (y_star + (N : ℝ)) (y_hi + (N : ℝ)),
          tentWeight y_star y =
            (-1 / (y_hi - y_star)) * y + ((y_hi + (N : ℝ)) / (y_hi - y_star)) := by
        intro N y hy
        have hy_strip : y ∈ Set.Icc (y_lo + (N : ℝ)) (y_lo + (N : ℝ) + 1) :=
          ⟨by linarith [hy.1, hystar.1], by linarith [hy.2]⟩
        rw [hWeight_strip y_star hystar N y hy_strip,
            hMu_mid_hi y_star hystar (y - (N : ℝ)) (by linarith [hy.1]) (by linarith [hy.2])]
        ring

      have hSlab3 : ∀ (N : ℤ), ∀ y ∈ Set.Icc (y_hi + (N : ℝ)) (y_lo + (N : ℝ) + 1),
          tentWeight y_star y = 0 * y + 0 := by
        intro N y hy
        have hy_strip : y ∈ Set.Icc (y_lo + (N : ℝ)) (y_lo + (N : ℝ) + 1) :=
          ⟨by linarith [hy.1], hy.2⟩
        rw [hWeight_strip y_star hystar N y hy_strip,
            hMu_ge_hi y_star hystar (y - (N : ℝ)) (by linarith [hy.1])]
        ring

      let isSeam : ℝ → Prop := fun c =>
        ∃ N : ℤ, c = y_lo + (N : ℝ) ∨ c = y_star + (N : ℝ) ∨ c = y_hi + (N : ℝ)

      have hTrap : ∀ u₀ u₁ : ℝ,
          (∀ c : ℝ, isSeam c → ¬ (min u₀ u₁ < c ∧ c < max u₀ u₁)) →
          ∃ L R A B : ℝ,
            (∀ y ∈ Set.Icc L R, tentWeight y_star y = A * y + B) ∧
            u₀ ∈ Set.Icc L R ∧ u₁ ∈ Set.Icc L R := by
        intro u₀ u₁ hNoSeam
        by_cases hu_eq : u₀ = u₁
        · subst hu_eq
          let N : ℤ := Int.floor (u₀ - y_lo)
          have hlo : y_lo + (N : ℝ) ≤ u₀ := by dsimp only [N]; linarith [Int.floor_le (u₀ - y_lo)]
          have hhi : u₀ < y_lo + (N : ℝ) + 1 := by
            dsimp only [N]; linarith [Int.lt_floor_add_one (u₀ - y_lo)]
          rcases le_total u₀ (y_star + (N : ℝ)) with h1 | h1
          · exact ⟨_, _, _, _, hSlab1 N, ⟨hlo, h1⟩, ⟨hlo, h1⟩⟩
          · rcases le_total u₀ (y_hi + (N : ℝ)) with h2 | h2
            · exact ⟨_, _, _, _, hSlab2 N, ⟨h1, h2⟩, ⟨h1, h2⟩⟩
            · exact ⟨_, _, _, _, hSlab3 N, ⟨h2, le_of_lt hhi⟩, ⟨h2, le_of_lt hhi⟩⟩
        · let a_y : ℝ := min u₀ u₁
          let b_y : ℝ := max u₀ u₁
          have hab_y : a_y < b_y := by
            dsimp only [a_y, b_y]
            rcases lt_or_gt_of_ne hu_eq with hlt | hgt
            · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact hlt
            · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact hgt
          let m_y : ℝ := (a_y + b_y) / 2
          have ham : a_y < m_y := by dsimp only [m_y]; linarith
          have hmb : m_y < b_y := by dsimp only [m_y]; linarith
          have hSeamNe : ∀ c : ℝ, isSeam c → m_y ≠ c := by
            intro c hc heq
            exact hNoSeam c hc ⟨by linarith, by linarith⟩
          have hSeamLo : ∀ c : ℝ, isSeam c → c < m_y → c ≤ a_y := by
            intro c hc hcm
            by_contra hlt
            exact hNoSeam c hc ⟨lt_of_not_ge hlt, lt_trans hcm hmb⟩
          have hSeamHi : ∀ c : ℝ, isSeam c → m_y < c → b_y ≤ c := by
            intro c hc hmc
            by_contra hgt
            exact hNoSeam c hc ⟨lt_trans ham hmc, lt_of_not_ge hgt⟩
          let N : ℤ := Int.floor (m_y - y_lo)
          have hc₀ : isSeam (y_lo + (N : ℝ)) := ⟨N, Or.inl rfl⟩
          have hc₁ : isSeam (y_star + (N : ℝ)) := ⟨N, Or.inr (Or.inl rfl)⟩
          have hc₂ : isSeam (y_hi + (N : ℝ)) := ⟨N, Or.inr (Or.inr rfl)⟩
          have hc₃ : isSeam (y_lo + (N : ℝ) + 1) :=
            ⟨N + 1, Or.inl (by push_cast; ring)⟩
          have hm_ge : y_lo + (N : ℝ) ≤ m_y := by
            dsimp only [N]; linarith [Int.floor_le (m_y - y_lo)]
          have hm_gt₀ : y_lo + (N : ℝ) < m_y :=
            lt_of_le_of_ne hm_ge (hSeamNe _ hc₀).symm
          have hm_lt₃ : m_y < y_lo + (N : ℝ) + 1 := by
            dsimp only [N]; linarith [Int.lt_floor_add_one (m_y - y_lo)]
          have hu₀_ab : a_y ≤ u₀ ∧ u₀ ≤ b_y := ⟨min_le_left _ _, le_max_left _ _⟩
          have hu₁_ab : a_y ≤ u₁ ∧ u₁ ≤ b_y := ⟨min_le_right _ _, le_max_right _ _⟩
          rcases lt_or_ge m_y (y_star + (N : ℝ)) with hs1 | hs1
          · have hL := hSeamLo _ hc₀ hm_gt₀
            have hR := hSeamHi _ hc₁ hs1
            exact ⟨_, _, _, _, hSlab1 N,
              ⟨le_trans hL hu₀_ab.1, le_trans hu₀_ab.2 hR⟩,
              ⟨le_trans hL hu₁_ab.1, le_trans hu₁_ab.2 hR⟩⟩
          · have hs1' : y_star + (N : ℝ) < m_y :=
              lt_of_le_of_ne hs1 (hSeamNe _ hc₁).symm
            rcases lt_or_ge m_y (y_hi + (N : ℝ)) with hs2 | hs2
            · have hL := hSeamLo _ hc₁ hs1'
              have hR := hSeamHi _ hc₂ hs2
              exact ⟨_, _, _, _, hSlab2 N,
                ⟨le_trans hL hu₀_ab.1, le_trans hu₀_ab.2 hR⟩,
                ⟨le_trans hL hu₁_ab.1, le_trans hu₁_ab.2 hR⟩⟩
            · have hs2' : y_hi + (N : ℝ) < m_y :=
                lt_of_le_of_ne hs2 (hSeamNe _ hc₂).symm
              have hL := hSeamLo _ hc₂ hs2'
              have hR := hSeamHi _ hc₃ hm_lt₃
              exact ⟨_, _, _, _, hSlab3 N,
                ⟨le_trans hL hu₀_ab.1, le_trans hu₀_ab.2 hR⟩,
                ⟨le_trans hL hu₁_ab.1, le_trans hu₁_ab.2 hR⟩⟩

      
      have hSingleSeg : ∀ (t₀ t₁ : ℝ) (γ : ℝ → ℝ × ℝ), t₀ < t₁ →
          (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * t₀ + α * t₁) = (1 - α) • γ t₀ + α • γ t₁) →
          wt2Is1DPAOn t₀ t₁ (Ψ_slide ∘ γ) := by
        intro t₀ t₁ γ ht₀₁ hAff_γ
        let p₀ : ℝ × ℝ := γ t₀
        let p₁ : ℝ × ℝ := γ t₁
        have hdt_pos : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
        have hdt_ne : t₁ - t₀ ≠ 0 := ne_of_gt hdt_pos
        have hγ_eq : ∀ t ∈ Set.Icc t₀ t₁,
            γ t = (1 - (t - t₀) / (t₁ - t₀)) • p₀ + ((t - t₀) / (t₁ - t₀)) • p₁ := by
          intro t ⟨ht1, ht2⟩
          have hα : (t - t₀) / (t₁ - t₀) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt hdt_pos), (div_le_one hdt_pos).mpr (by linarith)⟩
          have hcomb : (1 - (t - t₀) / (t₁ - t₀)) * t₀ + ((t - t₀) / (t₁ - t₀)) * t₁ = t := by
            field_simp [hdt_ne]
            ring
          simpa only [hcomb] using hAff_γ ((t - t₀) / (t₁ - t₀)) hα
        have hCont_γ_seg : ContinuousOn γ (Set.Icc t₀ t₁) := by
          have hCont_aff : Continuous (fun t : ℝ =>
              (1 - (t - t₀) / (t₁ - t₀)) • p₀ + ((t - t₀) / (t₁ - t₀)) • p₁) :=
            ((continuous_const.sub ((continuous_id.sub continuous_const).div_const _)).smul
              continuous_const).add
              (((continuous_id.sub continuous_const).div_const _).smul continuous_const)
          exact hCont_aff.continuousOn.congr hγ_eq
        have hCont_comp : ContinuousOn (Ψ_slide ∘ γ) (Set.Icc t₀ t₁) :=
          hBij_slide.1.comp_continuousOn hCont_γ_seg
        have hγ_sub_aff : ∀ s₀ ∈ Set.Icc t₀ t₁, ∀ s₁ ∈ Set.Icc t₀ t₁,
            ∀ α ∈ Set.Icc (0 : ℝ) 1,
              γ ((1 - α) * s₀ + α * s₁) = (1 - α) • γ s₀ + α • γ s₁ := by
          intro s₀ hs₀ s₁ hs₁ α ⟨hα0, hα1⟩
          have h1α : 0 ≤ 1 - α := by linarith
          have hsα : (1 - α) * s₀ + α * s₁ ∈ Set.Icc t₀ t₁ := by
            constructor
            · calc t₀ = (1 - α) * t₀ + α * t₀ := by ring
                _ ≤ (1 - α) * s₀ + α * s₁ :=
                  add_le_add (mul_le_mul_of_nonneg_left hs₀.1 h1α)
                    (mul_le_mul_of_nonneg_left hs₁.1 hα0)
            · calc (1 - α) * s₀ + α * s₁ ≤ (1 - α) * t₁ + α * t₁ :=
                  add_le_add (mul_le_mul_of_nonneg_left hs₀.2 h1α)
                    (mul_le_mul_of_nonneg_left hs₁.2 hα0)
                _ = t₁ := by ring
          rw [hγ_eq _ hsα, hγ_eq _ hs₀, hγ_eq _ hs₁]
          ext <;> simp <;> field_simp [hdt_ne] <;> ring

        by_cases hdy : p₁.2 = p₀.2
        · refine ⟨hCont_comp, [t₀, t₁], by simp, by simp [ht₀₁], rfl, rfl, ?_⟩
          intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          dsimp only
          intro α hα
          have hNoSeam : ∀ c : ℝ, isSeam c → ¬ (min p₀.2 p₁.2 < c ∧ c < max p₀.2 p₁.2) := by
            intro c _ ⟨h1, h2⟩
            rw [hdy, min_self] at h1
            rw [hdy, max_self] at h2
            linarith
          obtain ⟨L, R, A, B, hAB, h0_in, h1_in⟩ := hTrap p₀.2 p₁.2 hNoSeam
          change Ψ_slide (γ ((1 - α) * t₀ + α * t₁)) = (1 - α) • Ψ_slide p₀ + α • Ψ_slide p₁
          rw [hAff_γ α hα]
          exact hAffOnInterval L R A B hAB p₀ p₁ h0_in h1_in α hα
        · let Δy : ℝ := p₁.2 - p₀.2
          have hΔy_ne : Δy ≠ 0 := sub_ne_zero.mpr hdy
          let y_min : ℝ := min p₀.2 p₁.2
          let y_max : ℝ := max p₀.2 p₁.2
          let N_lo : ℤ := Int.floor (y_min - y_lo) - 1
          let N_hi : ℤ := Int.floor (y_max - y_lo) + 1
          let B_fin : Finset ℝ := {y_lo, y_star, y_hi}
          let C_fin : Finset ℝ :=
            (Finset.Icc N_lo N_hi).biUnion (fun N : ℤ => B_fin.image (fun base : ℝ => base + (N : ℝ)))
          let timeOfY : ℝ → ℝ := fun c => t₀ + (t₁ - t₀) * ((c - p₀.2) / Δy)
          let T_raw : Finset ℝ := C_fin.image timeOfY
          let S_pts : Finset ℝ :=
            insert t₀ (insert t₁ (T_raw.filter (fun t => t₀ ≤ t ∧ t ≤ t₁)))
          let ts_seg : List ℝ := S_pts.sort (· ≤ ·)

          have hMem_seg : ∀ x : ℝ, x ∈ ts_seg ↔ x ∈ S_pts :=
            fun x => Finset.mem_sort (· ≤ ·)
          have ht₀_mem : t₀ ∈ ts_seg :=
            (hMem_seg t₀).mpr (Finset.mem_insert_self t₀ _)
          have ht₁_mem : t₁ ∈ ts_seg :=
            (hMem_seg t₁).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self t₁ _))
          have hBounds_seg : ∀ x ∈ ts_seg, t₀ ≤ x ∧ x ≤ t₁ := by
            intro x hx
            rw [hMem_seg] at hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ⟨le_rfl, le_of_lt ht₀₁⟩
            · rcases Finset.mem_insert.mp hx' with rfl | hx''
              · exact ⟨le_of_lt ht₀₁, le_rfl⟩
              · exact (Finset.mem_filter.mp hx'').2
          have hpw_seg : List.Pairwise (· < ·) ts_seg := by
            have h1 : List.Pairwise (· ≤ ·) ts_seg := S_pts.pairwise_sort (· ≤ ·)
            have h2 : List.Pairwise (· ≠ ·) ts_seg := S_pts.sort_nodup (· ≤ ·)
            rw [List.pairwise_iff_getElem] at h1 h2 ⊢
            intro i j hi hj hij
            exact lt_of_le_of_ne (h1 i j hi hj hij) (h2 i j hi hj hij)
          have hlen_seg : 2 ≤ ts_seg.length := by
            rcases h_eq : ts_seg with _ | ⟨x, _ | ⟨y, tl⟩⟩
            · rw [h_eq] at ht₀_mem; cases ht₀_mem
            · rw [h_eq] at ht₀_mem ht₁_mem
              simp only [List.mem_singleton] at ht₀_mem ht₁_mem
              linarith
            · simp
          have hhead_seg : ts_seg.head? = some t₀ := by
            rcases h_eq : ts_seg with _ | ⟨x, tl⟩
            · rw [h_eq] at hlen_seg; simp at hlen_seg
            · simp only [List.head?_cons, Option.some.injEq]
              have hx_mem : x ∈ ts_seg := by rw [h_eq]; exact List.mem_cons_self
              have ht₀_le : t₀ ≤ x := (hBounds_seg x hx_mem).1
              have ht₀_in : t₀ ∈ x :: tl := by rwa [← h_eq]
              rcases List.mem_cons.mp ht₀_in with rfl | h_tl
              · rfl
              · rw [h_eq] at hpw_seg
                have hx_lt : x < t₀ := (List.pairwise_cons.mp hpw_seg).1 t₀ h_tl
                linarith
          have hlast_seg : ts_seg.getLast? = some t₁ := by
            have hne : ts_seg ≠ [] := by intro h; rw [h] at hlen_seg; simp at hlen_seg
            rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
            have hl_le : ts_seg.getLast hne ≤ t₁ := (hBounds_seg _ (List.getLast_mem hne)).2
            rw [List.getLast_eq_getElem hne] at hl_le ⊢
            obtain ⟨k, hk, htk⟩ := List.mem_iff_getElem.mp ht₁_mem
            rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with heq_k | hlt_k
            · subst heq_k
              exact htk
            · have hlt_val := List.pairwise_iff_getElem.mp hpw_seg k (ts_seg.length - 1)
                hk (by omega) hlt_k
              rw [htk] at hlt_val
              linarith

          refine ⟨hCont_comp, ts_seg, hlen_seg, hpw_seg, hhead_seg, hlast_seg, ?_⟩
          intro i hi
          dsimp only
          let s₀ := ts_seg[i]'(Nat.lt_of_succ_lt hi)
          let s₁ := ts_seg[i + 1]'hi
          have hs₀₁ : s₀ < s₁ :=
            List.pairwise_iff_getElem.mp hpw_seg i (i + 1) (Nat.lt_of_succ_lt hi) hi (by omega)
          have hs₀_in : s₀ ∈ Set.Icc t₀ t₁ := hBounds_seg s₀ (List.getElem_mem _)
          have hs₁_in : s₁ ∈ Set.Icc t₀ t₁ := hBounds_seg s₁ (List.getElem_mem _)
          have hY_formula : ∀ s ∈ Set.Icc t₀ t₁,
              (γ s).2 = p₀.2 + ((s - t₀) / (t₁ - t₀)) * Δy := by
            intro s hs
            rw [hγ_eq s hs]
            dsimp only [Δy]
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            ring
          have hTime_inv : ∀ s ∈ Set.Icc t₀ t₁, timeOfY (γ s).2 = s := by
            intro s hs
            rw [hY_formula s hs]
            dsimp only [timeOfY]
            field_simp [hdt_ne, hΔy_ne]
            ring
          have hY_in_minmax : ∀ s ∈ Set.Icc t₀ t₁, y_min ≤ (γ s).2 ∧ (γ s).2 ≤ y_max := by
            intro s hs
            rw [hγ_eq s hs]
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            let β := (s - t₀) / (t₁ - t₀)
            have hβ0 : 0 ≤ β := div_nonneg (by linarith [hs.1]) (le_of_lt hdt_pos)
            have hβ1 : β ≤ 1 := (div_le_one hdt_pos).mpr (by linarith [hs.2])
            have h1β : 0 ≤ 1 - β := by linarith
            constructor
            · calc y_min = (1 - β) * y_min + β * y_min := by ring
                _ ≤ (1 - β) * p₀.2 + β * p₁.2 :=
                  add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1β)
                    (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ0)
            · calc (1 - β) * p₀.2 + β * p₁.2 ≤ (1 - β) * y_max + β * y_max :=
                  add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1β)
                    (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ0)
                _ = y_max := by ring

          have hNoSeam_seg : ∀ c : ℝ, isSeam c →
              ¬ (min (γ s₀).2 (γ s₁).2 < c ∧ c < max (γ s₀).2 (γ s₁).2) := by
            rintro c ⟨N, hc_base⟩ ⟨hc_gt, hc_lt⟩
            have hc_ym : y_min < c ∧ c < y_max := by
              have h0b := hY_in_minmax s₀ hs₀_in
              have h1b := hY_in_minmax s₁ hs₁_in
              exact ⟨lt_of_le_of_lt (le_min h0b.1 h1b.1) hc_gt,
                     lt_of_lt_of_le hc_lt (max_le h0b.2 h1b.2)⟩
            obtain ⟨base, hbase_mem, rfl⟩ : ∃ base ∈ B_fin, c = base + (N : ℝ) := by
              rcases hc_base with rfl | rfl | rfl
              · exact ⟨y_lo, by simp [B_fin], rfl⟩
              · exact ⟨y_star, by simp [B_fin], rfl⟩
              · exact ⟨y_hi, by simp [B_fin], rfl⟩
            have hbase_bounds : y_lo ≤ base ∧ base ≤ y_lo + 1 := by
              rcases Finset.mem_insert.mp hbase_mem with rfl | hb'
              · exact ⟨le_rfl, by linarith⟩
              · rcases Finset.mem_insert.mp hb' with rfl | hb''
                · exact ⟨le_of_lt hystar.1, by linarith [hystar.2]⟩
                · rw [Finset.mem_singleton.mp hb'']
                  exact ⟨by linarith, by linarith⟩
            have hN_lo : N_lo ≤ N := by
              have h_real : ((Int.floor (y_min - y_lo) - 1 : ℤ) : ℝ) ≤ (N : ℝ) := by
                push_cast
                linarith [Int.floor_le (y_min - y_lo), hc_ym.1, hbase_bounds.2]
              exact Int.cast_le.mp h_real
            have hN_hi : N ≤ N_hi := by
              have h_real : (N : ℝ) ≤ ((Int.floor (y_max - y_lo) + 1 : ℤ) : ℝ) := by
                push_cast
                linarith [Int.lt_floor_add_one (y_max - y_lo), hc_ym.2, hbase_bounds.1]
              exact Int.cast_le.mp h_real
            have hc_Cfin : base + (N : ℝ) ∈ C_fin :=
              Finset.mem_biUnion.mpr ⟨N, Finset.mem_Icc.mpr ⟨hN_lo, hN_hi⟩,
                Finset.mem_image.mpr ⟨base, hbase_mem, rfl⟩⟩
            let t_c := timeOfY (base + (N : ℝ))
            have htc_between : s₀ < t_c ∧ t_c < s₁ := by
              have h_diff_Y : (γ s₁).2 - (γ s₀).2 = ((s₁ - s₀) / (t₁ - t₀)) * Δy := by
                rw [hY_formula s₁ hs₁_in, hY_formula s₀ hs₀_in]
                ring
              have h_ratio_pos : 0 < (s₁ - s₀) / (t₁ - t₀) :=
                div_pos (sub_pos.mpr hs₀₁) hdt_pos
              have h_time_diff : ∀ u v : ℝ,
                  timeOfY u - timeOfY v = ((t₁ - t₀) / Δy) * (u - v) := by
                intro u v
                dsimp only [timeOfY]
                ring
              rcases lt_or_gt_of_ne hΔy_ne with hΔ_neg | hΔ_pos
              · have hy_ord : (γ s₁).2 < (γ s₀).2 := by
                  have hneg : (γ s₁).2 - (γ s₀).2 < 0 := by
                    rw [h_diff_Y]
                    exact mul_neg_of_pos_of_neg h_ratio_pos hΔ_neg
                  linarith
                rw [min_eq_right (le_of_lt hy_ord)] at hc_gt
                rw [max_eq_left (le_of_lt hy_ord)] at hc_lt
                have hfac_neg : (t₁ - t₀) / Δy < 0 := div_neg_of_pos_of_neg hdt_pos hΔ_neg
                constructor
                · rw [← hTime_inv s₀ hs₀_in]
                  have hd := h_time_diff (base + (N : ℝ)) (γ s₀).2
                  have hp : 0 < ((t₁ - t₀) / Δy) * ((base + (N : ℝ)) - (γ s₀).2) :=
                    mul_pos_of_neg_of_neg hfac_neg (by linarith)
                  dsimp only [t_c]
                  linarith
                · rw [← hTime_inv s₁ hs₁_in]
                  have hd := h_time_diff (γ s₁).2 (base + (N : ℝ))
                  have hp : 0 < ((t₁ - t₀) / Δy) * ((γ s₁).2 - (base + (N : ℝ))) :=
                    mul_pos_of_neg_of_neg hfac_neg (by linarith)
                  dsimp only [t_c]
                  linarith
              · have hy_ord : (γ s₀).2 < (γ s₁).2 := by
                  have hpos : 0 < (γ s₁).2 - (γ s₀).2 := by
                    rw [h_diff_Y]
                    exact mul_pos h_ratio_pos hΔ_pos
                  linarith
                rw [min_eq_left (le_of_lt hy_ord)] at hc_gt
                rw [max_eq_right (le_of_lt hy_ord)] at hc_lt
                have hfac_pos : 0 < (t₁ - t₀) / Δy := div_pos hdt_pos hΔ_pos
                constructor
                · rw [← hTime_inv s₀ hs₀_in]
                  have hd := h_time_diff (base + (N : ℝ)) (γ s₀).2
                  have hp : 0 < ((t₁ - t₀) / Δy) * ((base + (N : ℝ)) - (γ s₀).2) :=
                    mul_pos hfac_pos (by linarith)
                  dsimp only [t_c]
                  linarith
                · rw [← hTime_inv s₁ hs₁_in]
                  have hd := h_time_diff (γ s₁).2 (base + (N : ℝ))
                  have hp : 0 < ((t₁ - t₀) / Δy) * ((γ s₁).2 - (base + (N : ℝ))) :=
                    mul_pos hfac_pos (by linarith)
                  dsimp only [t_c]
                  linarith
            have htc_seg : t_c ∈ ts_seg := by
              rw [hMem_seg]
              refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_⟩))
              · exact Finset.mem_image.mpr ⟨base + (N : ℝ), hc_Cfin, rfl⟩
              · exact ⟨by linarith [hs₀_in.1, htc_between.1], by linarith [hs₁_in.2, htc_between.2]⟩
            obtain ⟨k, hk, htk⟩ := List.mem_iff_getElem.mp htc_seg
            rcases Nat.lt_or_ge k (i + 1) with hk_lt | hk_ge
            · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk_lt) with rfl | hk_lt_i
              · dsimp only [s₀] at htc_between
                rw [htk] at htc_between
                linarith [htc_between.1]
              · have hlt := List.pairwise_iff_getElem.mp hpw_seg k i hk (Nat.lt_of_succ_lt hi) hk_lt_i
                rw [htk] at hlt
                dsimp only [s₀] at htc_between
                linarith [htc_between.1]
            · rcases Nat.eq_or_lt_of_le hk_ge with heq | hk_gt
              · have hs₁_eq : s₁ = t_c := by
                  dsimp only [s₁]
                  rw [← htk]
                  congr 1
                linarith [htc_between.2, hs₁_eq]
              · have hlt := List.pairwise_iff_getElem.mp hpw_seg (i + 1) k hi hk hk_gt
                rw [htk] at hlt
                dsimp only [s₁] at htc_between
                linarith [htc_between.2]

          obtain ⟨L, R, A, B, hAB, h0_in, h1_in⟩ := hTrap (γ s₀).2 (γ s₁).2 hNoSeam_seg
          intro α hα
          change Ψ_slide (γ ((1 - α) * s₀ + α * s₁)) =
            (1 - α) • Ψ_slide (γ s₀) + α • Ψ_slide (γ s₁)
          rw [hγ_sub_aff s₀ hs₀_in s₁ hs₁_in α hα]
          exact hAffOnInterval L R A B hAB (γ s₀) (γ s₁) h0_in h1_in α hα

      
      have hPastePA : ∀ {a m b : ℝ} {f : ℝ → ℝ × ℝ},
          a < m → m < b → wt2Is1DPAOn a m f → wt2Is1DPAOn m b f → wt2Is1DPAOn a b f := by
        rintro a m b f ham hmb ⟨hC₁, ts₁, hlen₁, hpw₁, hhead₁, hlast₁, haff₁⟩
          ⟨hC₂, ts₂, hlen₂, hpw₂, hhead₂, hlast₂, haff₂⟩
        have hIcc_eq : Set.Icc a b = Set.Icc a m ∪ Set.Icc m b := by
          ext x
          simp only [Set.mem_Icc, Set.mem_union]
          constructor
          · rintro ⟨hx1, hx2⟩
            rcases le_total x m with hle | hge
            · exact Or.inl ⟨hx1, hle⟩
            · exact Or.inr ⟨hge, hx2⟩
          · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
            · exact ⟨hx1, by linarith⟩
            · exact ⟨by linarith, hx2⟩
        have hC_all : ContinuousOn f (Set.Icc a b) := by
          rw [hIcc_eq]
          exact hC₁.union_of_isClosed hC₂ isClosed_Icc isClosed_Icc
        rcases ts₂ with _ | ⟨m₀, _ | ⟨u, tl₂⟩⟩
        · simp at hlen₂
        · simp at hlen₂
        · simp only [List.head?_cons, Option.some.injEq] at hhead₂
          subst m₀
          have hts₁_ne : ts₁ ≠ [] := by intro h; rw [h] at hlen₁; simp at hlen₁
          have hts₁_last_eq : ts₁[ts₁.length - 1]'(by omega) = m := by
            rw [List.getLast?_eq_some_getLast hts₁_ne, Option.some.injEq] at hlast₁
            rw [← List.getLast_eq_getElem hts₁_ne, hlast₁]
          let ts := ts₁ ++ (u :: tl₂)
          refine ⟨hC_all, ts, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [ts]
            simp only [List.length_append, List.length_cons]
            omega
          · dsimp only [ts]
            rw [List.pairwise_append]
            refine ⟨hpw₁, (List.pairwise_cons.mp hpw₂).2, ?_⟩
            intro x hx y hy
            have hym : m < y := (List.pairwise_cons.mp hpw₂).1 y hy
            obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
            have hxm : x ≤ m := by
              rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with heq | hlt
              · subst heq
                rw [← hxk, hts₁_last_eq]
              · have hlt' := List.pairwise_iff_getElem.mp hpw₁ k (ts₁.length - 1) hk (by omega) hlt
                rw [hxk, hts₁_last_eq] at hlt'
                exact le_of_lt hlt'
            exact lt_of_le_of_lt hxm hym
          · dsimp only [ts]
            rw [List.head?_append_of_ne_nil _ hts₁_ne]
            exact hhead₁
          · dsimp only [ts]
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u tl₂)]
            simpa using hlast₂
          · intro i hi
            dsimp only [ts] at hi ⊢
            by_cases hi1 : i + 1 < ts₁.length
            · have hi0 : i < ts₁.length := Nat.lt_of_succ_lt hi1
              simp only [List.getElem_append_left hi0, List.getElem_append_left hi1]
              exact haff₁ i hi1
            · by_cases hi_eq : i + 1 = ts₁.length
              · have hi0 : i < ts₁.length := by omega
                have h_left : (ts₁ ++ u :: tl₂)[i]'(Nat.lt_of_succ_lt hi) = m := by
                  rw [List.getElem_append_left hi0]
                  have h_idx : i = ts₁.length - 1 := by omega
                  subst h_idx
                  exact hts₁_last_eq
                have h_right : (ts₁ ++ u :: tl₂)[i + 1]'hi = u := by
                  rw [List.getElem_append_right (by omega : ts₁.length ≤ i + 1)]
                  have h_zero : i + 1 - ts₁.length = 0 := by omega
                  simp [h_zero]
                rw [h_left, h_right]
                exact haff₂ 0 (by simp)
              · have hge : ts₁.length ≤ i := by omega
                have hge1 : ts₁.length ≤ i + 1 := by omega
                rw [List.getElem_append_right hge, List.getElem_append_right hge1]
                let j := i - ts₁.length
                have hj_eq : i + 1 - ts₁.length = j + 1 := by omega
                have hj_lt : j + 2 < (m :: u :: tl₂).length := by
                  simp only [List.length_append, List.length_cons] at hi ⊢
                  omega
                have h_l : (u :: tl₂)[i - ts₁.length]'(by
                    simp only [List.length_append] at hi; omega) =
                    (m :: u :: tl₂)[j + 1]'(Nat.lt_of_succ_lt hj_lt) := rfl
                have h_r : (u :: tl₂)[i + 1 - ts₁.length]'(by
                    simp only [List.length_append] at hi; omega) =
                    (m :: u :: tl₂)[j + 2]'hj_lt := by
                  simp only [hj_eq]
                  rfl
                rw [h_l, h_r]
                exact haff₂ (j + 1) hj_lt

      
      have hChainPA : ∀ (tl : List ℝ) (t₀ t₁ b : ℝ) (γ : ℝ → ℝ × ℝ),
          List.Pairwise (· < ·) (t₀ :: t₁ :: tl) →
          (t₀ :: t₁ :: tl).getLast? = some b →
          (∀ i : ℕ, ∀ hi : i + 1 < (t₀ :: t₁ :: tl).length,
            ∀ α ∈ Set.Icc (0 : ℝ) 1,
              γ ((1 - α) * ((t₀ :: t₁ :: tl)[i]'(Nat.lt_of_succ_lt hi)) +
                 α * ((t₀ :: t₁ :: tl)[i + 1]'hi)) =
              (1 - α) • γ ((t₀ :: t₁ :: tl)[i]'(Nat.lt_of_succ_lt hi)) +
                α • γ ((t₀ :: t₁ :: tl)[i + 1]'hi)) →
          wt2Is1DPAOn t₀ b (Ψ_slide ∘ γ) := by
        intro tl
        induction tl with
        | nil =>
            intro t₀ t₁ b γ hpw hlast haff
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
            subst b
            have ht₀₁ : t₀ < t₁ := (List.pairwise_cons.mp hpw).1 t₁ (List.mem_singleton_self t₁)
            exact hSingleSeg t₀ t₁ γ ht₀₁ (haff 0 (by simp))
        | cons t₂ tl' ih =>
            intro t₀ t₁ b γ hpw hlast haff
            have ht₀₁ : t₀ < t₁ := (List.pairwise_cons.mp hpw).1 t₁ List.mem_cons_self
            have hpw_rest : List.Pairwise (· < ·) (t₁ :: t₂ :: tl') :=
              (List.pairwise_cons.mp hpw).2
            have hlast_rest : (t₁ :: t₂ :: tl').getLast? = some b := by
              simpa using hlast
            have hb_mem : b ∈ t₂ :: tl' := by
              have hne : t₂ :: tl' ≠ [] := List.cons_ne_nil t₂ tl'
              have hlast_tl : (t₂ :: tl').getLast? = some b := by simpa using hlast_rest
              rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast_tl
              rw [← hlast_tl]
              exact List.getLast_mem hne
            have ht₁b : t₁ < b := (List.pairwise_cons.mp hpw_rest).1 b hb_mem
            have hFirst : wt2Is1DPAOn t₀ t₁ (Ψ_slide ∘ γ) :=
              hSingleSeg t₀ t₁ γ ht₀₁ (haff 0 (by simp))
            have hRest : wt2Is1DPAOn t₁ b (Ψ_slide ∘ γ) :=
              ih t₁ t₂ b γ hpw_rest hlast_rest (fun j hj => haff (j + 1) (by simp at hj ⊢; omega))
            exact hPastePA ht₀₁ ht₁b hFirst hRest

      intro a b γ _ ⟨_, ts, hlen, hpw, hhead, hlast, haff⟩
      rcases ts with _ | ⟨t₀, _ | ⟨t₁, tl⟩⟩
      · simp at hlen
      · simp at hlen
      · simp only [List.head?_cons, Option.some.injEq] at hhead
        subst t₀
        exact hChainPA tl a t₁ b γ hpw hlast haff

    exact ⟨Ψ_slide, Ψ_slide_inv, ⟨hBij_slide, hIso_slide, hPA_slide⟩, hFix_slide, hTgt_slide⟩

  · 
    intro Φ Φ_inv hBij_Φ hFix_h hFix_v
    let B₀ : Set (ℝ × ℝ) :=
      {u : ℝ × ℝ | u.1 ∈ Set.Icc (0 : ℝ) 1 ∧ u.2 ∈ Set.Icc (1 / 8 : ℝ) (9 / 8)}
    let c₀ : ℝ × ℝ := (1 / 2, 5 / 8)
    let boxGauge : ℝ × ℝ → ℝ := fun u =>
      2 * max (|u.1 - 1 / 2|) (|u.2 - 5 / 8|)
    let boxCone : (ℝ × ℝ → ℝ × ℝ) → ℝ × (ℝ × ℝ) → ℝ × ℝ := fun Ψ tp =>
      let s : ℝ := min tp.1 1
      if s ≤ 0 then tp.2
      else if s ≤ boxGauge tp.2 then tp.2
      else c₀ + s • (Ψ (c₀ + s⁻¹ • (tp.2 - c₀)) - c₀)
    let liftBox : (ℝ × (ℝ × ℝ) → ℝ × ℝ) → ℝ × (ℝ × ℝ) → ℝ × ℝ := fun G tp =>
      let k : ℤ := Int.floor tp.2.1
      let n : ℤ := Int.floor (tp.2.2 - 1 / 8)
      let q : ℝ × ℝ := G (tp.1, (tp.2.1 - (k : ℝ), tp.2.2 - (n : ℝ)))
      (q.1 + (k : ℝ), q.2 + (n : ℝ))

    have hGauge_cont : Continuous boxGauge :=
      continuous_const.mul
        (((continuous_fst.sub continuous_const).abs).max
          ((continuous_snd.sub continuous_const).abs))

    have hGauge_le1 : ∀ u : ℝ × ℝ, boxGauge u ≤ 1 ↔ u ∈ B₀ := by
      intro u
      dsimp only [boxGauge, B₀, Set.mem_setOf_eq, Set.mem_Icc]
      constructor
      · intro h
        have hm : max (|u.1 - 1 / 2|) (|u.2 - 5 / 8|) ≤ 1 / 2 := by linarith
        rcases max_le_iff.mp hm with ⟨h1, h2⟩
        rcases abs_le.mp h1 with ⟨h1a, h1b⟩
        rcases abs_le.mp h2 with ⟨h2a, h2b⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        have hm : max (|u.1 - 1 / 2|) (|u.2 - 5 / 8|) ≤ 1 / 2 :=
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                 (abs_le.mpr ⟨by linarith, by linarith⟩)
        linarith

    have hGauge_lt1 : ∀ u : ℝ × ℝ,
        boxGauge u < 1 ↔ (u.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ u.2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8)) := by
      intro u
      dsimp only [boxGauge, Set.mem_Ioo]
      constructor
      · intro h
        have hm : max (|u.1 - 1 / 2|) (|u.2 - 5 / 8|) < 1 / 2 := by linarith
        rcases max_lt_iff.mp hm with ⟨h1, h2⟩
        rcases abs_lt.mp h1 with ⟨h1a, h1b⟩
        rcases abs_lt.mp h2 with ⟨h2a, h2b⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        have hm : max (|u.1 - 1 / 2|) (|u.2 - 5 / 8|) < 1 / 2 :=
          max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
                 (abs_lt.mpr ⟨by linarith, by linarith⟩)
        linarith

    have hGauge_eq1 : ∀ u : ℝ × ℝ,
        boxGauge u = 1 ↔ (u ∈ B₀ ∧ (u.1 = 0 ∨ u.1 = 1 ∨ u.2 = 1 / 8 ∨ u.2 = 9 / 8)) := by
      intro u
      constructor
      · intro h
        have huB : u ∈ B₀ := (hGauge_le1 u).mp (le_of_eq h)
        refine ⟨huB, ?_⟩
        by_contra hnb
        push_neg at hnb
        rcases huB with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        have hlt : boxGauge u < 1 := (hGauge_lt1 u).mpr
          ⟨⟨lt_of_le_of_ne h1a hnb.1.symm, lt_of_le_of_ne h1b hnb.2.1⟩,
           ⟨lt_of_le_of_ne h2a hnb.2.2.1.symm, lt_of_le_of_ne h2b hnb.2.2.2⟩⟩
        linarith
      · rintro ⟨huB, hbdry⟩
        have hle : boxGauge u ≤ 1 := (hGauge_le1 u).mpr huB
        have hge : 1 ≤ boxGauge u := by
          dsimp only [boxGauge]
          rcases hbdry with h | h | h | h
          · have h1 : (1 / 2 : ℝ) ≤ |u.1 - 1 / 2| := by rw [h]; norm_num
            linarith [le_max_left (|u.1 - 1 / 2|) (|u.2 - 5 / 8|)]
          · have h1 : (1 / 2 : ℝ) ≤ |u.1 - 1 / 2| := by rw [h]; norm_num
            linarith [le_max_left (|u.1 - 1 / 2|) (|u.2 - 5 / 8|)]
          · have h2 : (1 / 2 : ℝ) ≤ |u.2 - 5 / 8| := by rw [h]; norm_num
            linarith [le_max_right (|u.1 - 1 / 2|) (|u.2 - 5 / 8|)]
          · have h2 : (1 / 2 : ℝ) ≤ |u.2 - 5 / 8| := by rw [h]; norm_num
            linarith [le_max_right (|u.1 - 1 / 2|) (|u.2 - 5 / 8|)]
        linarith

    have hGauge_scale : ∀ (s : ℝ) (u : ℝ × ℝ), 0 ≤ s →
        boxGauge (c₀ + s • (u - c₀)) = s * boxGauge u := by
      intro s u hs
      dsimp only [boxGauge, c₀]
      have h1 : (1 / 2 : ℝ) + s * (u.1 - 1 / 2) - 1 / 2 = s * (u.1 - 1 / 2) := by ring
      have h2 : (5 / 8 : ℝ) + s * (u.2 - 5 / 8) - 5 / 8 = s * (u.2 - 5 / 8) := by ring
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul, h1, h2, abs_mul, abs_of_nonneg hs]
      rw [← mul_max_of_nonneg _ _ hs]
      ring

    
    have hStrip1D : ∀ {F : ℝ × ℝ → ℝ × ℝ} {a b : ℝ},
        Continuous F → Function.Injective F → a < b →
        (∀ x : ℝ, F (x, a) = (x, a)) →
        (∀ x : ℝ, F (x, b) = (x, b)) →
        ∀ p : ℝ × ℝ, p.2 ∈ Set.Ioo a b → (F p).2 ∈ Set.Ioo a b := by
      intro F a b hCF hInj hab hFa hFb p ⟨hp_lo, hp_hi⟩
      let g : ℝ → ℝ := fun y => (F (p.1, y)).2
      have hg_cont : Continuous g :=
        continuous_snd.comp (hCF.comp (continuous_const.prodMk continuous_id))
      have hne_a : ∀ y : ℝ, y ≠ a → g y ≠ a := by
        intro y hy hgy
        have hEq : F (p.1, y) = F ((F (p.1, y)).1, a) := by
          rw [hFa]
          exact Prod.ext rfl hgy
        exact hy (congrArg Prod.snd (hInj hEq))
      have hne_b : ∀ y : ℝ, y ≠ b → g y ≠ b := by
        intro y hy hgy
        have hEq : F (p.1, y) = F ((F (p.1, y)).1, b) := by
          rw [hFb]
          exact Prod.ext rfl hgy
        exact hy (congrArg Prod.snd (hInj hEq))
      constructor
      · by_contra hle
        push_neg at hle
        have hlt : g p.2 < a := lt_of_le_of_ne hle (hne_a p.2 (ne_of_gt hp_lo))
        have hgb : g b = b := by dsimp only [g]; rw [hFb]
        obtain ⟨y', ⟨hy'_lo, _⟩, hy'_eq⟩ :=
          intermediate_value_Icc (le_of_lt hp_hi) hg_cont.continuousOn
            ⟨le_of_lt hlt, by rw [hgb]; exact le_of_lt hab⟩
        exact hne_a y' (by linarith) hy'_eq
      · by_contra hge
        push_neg at hge
        have hgt : b < g p.2 := lt_of_le_of_ne hge (hne_b p.2 (ne_of_lt hp_hi)).symm
        have hga : g a = a := by dsimp only [g]; rw [hFa]
        obtain ⟨y', ⟨_, hy'_hi⟩, hy'_eq⟩ :=
          intermediate_value_Icc (le_of_lt hp_lo) hg_cont.continuousOn
            ⟨by rw [hga]; exact le_of_lt hab, le_of_lt hgt⟩
        exact hne_b y' (by linarith) hy'_eq

    
    have hConeProps : ∀ (Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ),
        wt2IsZ2EquivBij Ψ Ψ_inv →
        (∀ θ : ℝ, Ψ (θ, 1 / 8) = (θ, 1 / 8)) →
        (∀ z : ℝ, Ψ (0, z) = (0, z)) →
        (∀ u : ℝ × ℝ, boxGauge u < 1 → boxGauge (Ψ u) < 1) ∧
        (∀ u : ℝ × ℝ, boxGauge u = 1 → Ψ u = u) ∧
        Continuous (boxCone Ψ) ∧
        (∀ t : ℝ, ∀ u ∈ B₀,
          (u.1 = 0 ∨ u.1 = 1 ∨ u.2 = 1 / 8 ∨ u.2 = 9 / 8) → boxCone Ψ (t, u) = u) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo (fun u => boxCone Ψ (t, u)) B₀ B₀) ∧
        (∀ u : ℝ × ℝ, boxCone Ψ (0, u) = u) ∧
        (∀ u ∈ B₀, boxCone Ψ (1, u) = Ψ u) := by
      rintro Ψ Ψ_inv ⟨hCΨ, _, hLeftΨ, _, hEqΨ⟩ hΨ_h hΨ_v
      have hInjΨ : Function.Injective Ψ := Function.LeftInverse.injective hLeftΨ
      have hΨ_top : ∀ θ : ℝ, Ψ (θ, 9 / 8) = (θ, 9 / 8) := by
        intro θ
        have h1 : ((θ : ℝ), (9 / 8 : ℝ)) = (θ + ((0 : ℤ) : ℝ), (1 / 8 : ℝ) + ((1 : ℤ) : ℝ)) := by
          ext <;> norm_num
        rw [h1, hEqΨ (θ, 1 / 8) 0 1, hΨ_h θ]
      have hΨ_right : ∀ z : ℝ, Ψ (1, z) = (1, z) := by
        intro z
        have h1 : ((1 : ℝ), z) = ((0 : ℝ) + ((1 : ℤ) : ℝ), z + ((0 : ℤ) : ℝ)) := by
          ext <;> norm_num
        rw [h1, hEqΨ (0, z) 1 0, hΨ_v z]
      have hFix_r1 : ∀ u : ℝ × ℝ, boxGauge u = 1 → Ψ u = u := by
        intro u hr1
        rcases ((hGauge_eq1 u).mp hr1).2 with hx0 | hx1 | hy0 | hy1
        · rcases u with ⟨x, y⟩; dsimp only at hx0; subst hx0; exact hΨ_v y
        · rcases u with ⟨x, y⟩; dsimp only at hx1; subst hx1; exact hΨ_right y
        · rcases u with ⟨x, y⟩; dsimp only at hy0; subst hy0; exact hΨ_h x
        · rcases u with ⟨x, y⟩; dsimp only at hy1; subst hy1; exact hΨ_top x
      have hOpen_r1 : ∀ u : ℝ × ℝ, boxGauge u < 1 → boxGauge (Ψ u) < 1 := by
        intro u hlt
        rcases (hGauge_lt1 u).mp hlt with ⟨hx_in, hy_in⟩
        rw [hGauge_lt1]
        have hy_out : (Ψ u).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8) :=
          hStrip1D hCΨ hInjΨ (by norm_num) hΨ_h hΨ_top u hy_in
        let Ψ_sw : ℝ × ℝ → ℝ × ℝ := Prod.swap ∘ Ψ ∘ Prod.swap
        have hC_sw : Continuous Ψ_sw := continuous_swap.comp (hCΨ.comp continuous_swap)
        have hInj_sw : Function.Injective Ψ_sw :=
          Prod.swap_injective.comp (hInjΨ.comp Prod.swap_injective)
        have hx_out : (Ψ_sw (u.2, u.1)).2 ∈ Set.Ioo (0 : ℝ) 1 :=
          hStrip1D hC_sw hInj_sw zero_lt_one
            (fun y => by change Prod.swap (Ψ (0, y)) = (y, 0); rw [hΨ_v y]; rfl)
            (fun y => by change Prod.swap (Ψ (1, y)) = (y, 1); rw [hΨ_right y]; rfl)
            (u.2, u.1) hx_in
        exact ⟨by simpa [Ψ_sw] using hx_out, hy_out⟩

      have hBdry_cone : ∀ t : ℝ, ∀ u ∈ B₀,
          (u.1 = 0 ∨ u.1 = 1 ∨ u.2 = 1 / 8 ∨ u.2 = 9 / 8) → boxCone Ψ (t, u) = u := by
        intro t u huB hbdry
        have hr1 : boxGauge u = 1 := (hGauge_eq1 u).mpr ⟨huB, hbdry⟩
        have hs_le : min t 1 ≤ boxGauge u := by rw [hr1]; exact min_le_right t 1
        dsimp only [boxCone]
        split_ifs with h0
        · rfl
        · rfl

      have hMaps_cone : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Set.MapsTo (fun u => boxCone Ψ (t, u)) B₀ B₀ := by
        intro t ⟨_, ht1⟩ u huB
        have hs_eq : min t 1 = t := min_eq_left ht1
        dsimp only [boxCone]
        rw [hs_eq]
        split_ifs with ht_le0 ht_ler
        · exact huB
        · exact huB
        · have ht_pos : 0 < t := lt_of_not_ge ht_le0
          have hr_lt : boxGauge u < t := lt_of_not_ge ht_ler
          let w := c₀ + t⁻¹ • (u - c₀)
          have hrw : boxGauge w < 1 := by
            dsimp only [w]
            rw [hGauge_scale t⁻¹ u (le_of_lt (inv_pos.mpr ht_pos))]
            calc t⁻¹ * boxGauge u < t⁻¹ * t := mul_lt_mul_of_pos_left hr_lt (inv_pos.mpr ht_pos)
              _ = 1 := inv_mul_cancel₀ (ne_of_gt ht_pos)
          have hrΨw : boxGauge (Ψ w) < 1 := hOpen_r1 w hrw
          rw [← hGauge_le1]
          rw [hGauge_scale t (Ψ w) (le_of_lt ht_pos)]
          calc t * boxGauge (Ψ w) ≤ t * 1 :=
              mul_le_mul_of_nonneg_left (le_of_lt hrΨw) (le_of_lt ht_pos)
            _ = t := mul_one t
            _ ≤ 1 := ht1

      have hCone_0 : ∀ u : ℝ × ℝ, boxCone Ψ (0, u) = u := by
        intro u
        dsimp only [boxCone]
        rw [min_eq_left zero_le_one, if_pos le_rfl]

      have hCone_1 : ∀ u ∈ B₀, boxCone Ψ (1, u) = Ψ u := by
        intro u huB
        dsimp only [boxCone]
        rw [min_self, if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
        split_ifs with h1r
        · have hr1 : boxGauge u = 1 := le_antisymm ((hGauge_le1 u).mpr huB) h1r
          exact (hFix_r1 u hr1).symm
        · simp only [inv_one, one_smul, add_sub_cancel]

      have hCont_cone : Continuous (boxCone Ψ) := by
        rw [continuous_iff_continuousAt]
        rintro ⟨t₀, u₀⟩
        let sFun : ℝ × (ℝ × ℝ) → ℝ := fun tp => min tp.1 1
        have hCont_s : Continuous sFun := continuous_fst.min continuous_const
        rcases lt_trichotomy (sFun (t₀, u₀)) 0 with hs_neg | hs_zero | hs_pos
        · let U : Set (ℝ × (ℝ × ℝ)) := {tp | sFun tp < 0}
          have hOpen_U : IsOpen U := isOpen_lt hCont_s continuous_const
          have hEq_U : boxCone Ψ =ᶠ[nhds (t₀, u₀)] Prod.snd := by
            filter_upwards [hOpen_U.mem_nhds hs_neg] with tp htp
            have hle : min tp.1 1 ≤ 0 := le_of_lt htp
            dsimp only [boxCone]
            rw [if_pos hle]
          exact continuous_snd.continuousAt.congr_of_eventuallyEq hEq_U
        · have hAt0 : boxCone Ψ (t₀, u₀) = u₀ := by
            dsimp only [boxCone]
            have hle : min t₀ 1 ≤ 0 := le_of_eq hs_zero
            rw [if_pos hle]
          have hDiff_bound : ∀ tp : ℝ × (ℝ × ℝ),
              ‖boxCone Ψ tp - tp.2‖ ≤ |sFun tp| := by
            intro tp
            let s := min tp.1 1
            change ‖boxCone Ψ tp - tp.2‖ ≤ |s|
            dsimp only [boxCone]
            split_ifs with hs0 hsr
            · simp
            · simp
            · have hs_pos' : 0 < s := lt_of_not_ge hs0
              have hsr' : boxGauge tp.2 < s := lt_of_not_ge hsr
              let w := c₀ + s⁻¹ • (tp.2 - c₀)
              have hu_eq : c₀ + s • (w - c₀) = tp.2 := by
                dsimp only [w]
                ext <;> dsimp <;> field_simp [ne_of_gt hs_pos'] <;> ring
              have hdiff_eq : (c₀ + s • (Ψ w - c₀)) - tp.2 = s • (Ψ w - w) := by
                conv_lhs => rw [← hu_eq]
                ext <;> dsimp <;> ring
              have hrw : boxGauge w < 1 := by
                dsimp only [w]
                rw [hGauge_scale s⁻¹ tp.2 (le_of_lt (inv_pos.mpr hs_pos'))]
                calc s⁻¹ * boxGauge tp.2 < s⁻¹ * s :=
                    mul_lt_mul_of_pos_left hsr' (inv_pos.mpr hs_pos')
                  _ = 1 := inv_mul_cancel₀ (ne_of_gt hs_pos')
              have hw_B : w ∈ B₀ := (hGauge_le1 w).mp (le_of_lt hrw)
              have hΨw_B : Ψ w ∈ B₀ := (hGauge_le1 (Ψ w)).mp (le_of_lt (hOpen_r1 w hrw))
              have hnorm_le1 : ‖Ψ w - w‖ ≤ 1 := by
                rw [Prod.norm_def]
                simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
                exact max_le
                  (abs_le.mpr ⟨by linarith [hΨw_B.1.1, hw_B.1.2],
                               by linarith [hΨw_B.1.2, hw_B.1.1]⟩)
                  (abs_le.mpr ⟨by linarith [hΨw_B.2.1, hw_B.2.2],
                               by linarith [hΨw_B.2.2, hw_B.2.1]⟩)
              rw [hdiff_eq, norm_smul, Real.norm_eq_abs]
              calc |s| * ‖Ψ w - w‖ ≤ |s| * 1 :=
                  mul_le_mul_of_nonneg_left hnorm_le1 (abs_nonneg s)
                _ = |s| := mul_one _
          rw [ContinuousAt, hAt0, tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (g := fun tp : ℝ × (ℝ × ℝ) => |sFun tp| + ‖tp.2 - u₀‖)
            (fun _ => norm_nonneg _)
            (fun tp => ?_)
            ?_
          · calc ‖boxCone Ψ tp - u₀‖
                = ‖(boxCone Ψ tp - tp.2) + (tp.2 - u₀)‖ := by congr 1; abel
              _ ≤ ‖boxCone Ψ tp - tp.2‖ + ‖tp.2 - u₀‖ := norm_add_le _ _
              _ ≤ |sFun tp| + ‖tp.2 - u₀‖ := add_le_add (hDiff_bound tp) le_rfl
          · have hCont_bound : Continuous (fun tp : ℝ × (ℝ × ℝ) => |sFun tp| + ‖tp.2 - u₀‖) :=
              hCont_s.abs.add (continuous_snd.sub continuous_const).norm
            have hZero_at : |sFun (t₀, u₀)| + ‖(t₀, u₀).2 - u₀‖ = 0 := by
              rw [hs_zero]
              simp
            rw [← hZero_at]
            exact hCont_bound.continuousAt.tendsto
        · let δ₀ : ℝ := sFun (t₀, u₀) / 2
          have hδ₀_pos : 0 < δ₀ := half_pos hs_pos
          let W₁ : Set (ℝ × (ℝ × ℝ)) := {tp | δ₀ ≤ sFun tp ∧ sFun tp ≤ boxGauge tp.2}
          let W₂ : Set (ℝ × (ℝ × ℝ)) := {tp | δ₀ ≤ sFun tp ∧ boxGauge tp.2 ≤ sFun tp}
          have hClosed₁ : IsClosed W₁ :=
            (isClosed_le continuous_const hCont_s).inter
              (isClosed_le hCont_s (hGauge_cont.comp continuous_snd))
          have hClosed₂ : IsClosed W₂ :=
            (isClosed_le continuous_const hCont_s).inter
              (isClosed_le (hGauge_cont.comp continuous_snd) hCont_s)
          have hC₁ : ContinuousOn (boxCone Ψ) W₁ := by
            refine continuousOn_snd.congr ?_
            rintro tp ⟨hδ, hsr⟩
            have hs_nle0 : ¬ (min tp.1 1 ≤ 0) := not_le.mpr (lt_of_lt_of_le hδ₀_pos hδ)
            dsimp only [boxCone]
            rw [if_neg hs_nle0, if_pos hsr]
          let f₂ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tp =>
            c₀ + (sFun tp) • (Ψ (c₀ + (sFun tp)⁻¹ • (tp.2 - c₀)) - c₀)
          have hC_f₂ : ContinuousOn f₂ W₂ := by
            have hs_inv : ContinuousOn (fun tp => (sFun tp)⁻¹) W₂ :=
              hCont_s.continuousOn.inv₀ (fun tp htp => ne_of_gt (lt_of_lt_of_le hδ₀_pos htp.1))
            have hw_cont : ContinuousOn (fun tp : ℝ × (ℝ × ℝ) =>
                c₀ + (sFun tp)⁻¹ • (tp.2 - c₀)) W₂ :=
              continuousOn_const.add (hs_inv.smul (continuousOn_snd.sub continuousOn_const))
            exact continuousOn_const.add
              (hCont_s.continuousOn.smul ((hCΨ.comp_continuousOn hw_cont).sub continuousOn_const))
          have hC₂ : ContinuousOn (boxCone Ψ) W₂ := by
            refine hC_f₂.congr ?_
            rintro tp ⟨hδ, hrs⟩
            have hs_pos' : 0 < sFun tp := lt_of_lt_of_le hδ₀_pos hδ
            have hs_nle0 : ¬ (min tp.1 1 ≤ 0) := not_le.mpr hs_pos'
            dsimp only [boxCone, f₂, sFun] at hrs hs_pos' ⊢
            rw [if_neg hs_nle0]
            split_ifs with hsr
            · have hrs_eq : boxGauge tp.2 = min tp.1 1 := le_antisymm hrs hsr
              let w := c₀ + (min tp.1 1)⁻¹ • (tp.2 - c₀)
              have hrw1 : boxGauge w = 1 := by
                dsimp only [w]
                rw [hGauge_scale (min tp.1 1)⁻¹ tp.2 (le_of_lt (inv_pos.mpr hs_pos')), hrs_eq]
                exact inv_mul_cancel₀ (ne_of_gt hs_pos')
              change tp.2 = c₀ + (min tp.1 1) • (Ψ w - c₀)
              rw [hFix_r1 w hrw1]
              dsimp only [w]
              ext <;> dsimp <;> field_simp [ne_of_gt hs_pos'] <;> ring
            · rfl
          have hCU : ContinuousOn (boxCone Ψ) (W₁ ∪ W₂) :=
            hC₁.union_of_isClosed hC₂ hClosed₁ hClosed₂
          have hOpen_nhd : IsOpen {tp : ℝ × (ℝ × ℝ) | δ₀ < sFun tp} :=
            isOpen_lt continuous_const hCont_s
          have hMem_nhd : (t₀, u₀) ∈ {tp : ℝ × (ℝ × ℝ) | δ₀ < sFun tp} := by
            change sFun (t₀, u₀) / 2 < sFun (t₀, u₀)
            linarith
          refine hCU.continuousAt
            (Filter.mem_of_superset (hOpen_nhd.mem_nhds hMem_nhd) ?_)
          intro tp htp
          have hδ : δ₀ ≤ sFun tp := le_of_lt htp
          rcases le_total (sFun tp) (boxGauge tp.2) with hle | hge
          · exact Or.inl ⟨hδ, hle⟩
          · exact Or.inr ⟨hδ, hge⟩

      exact ⟨hOpen_r1, hFix_r1, hCont_cone, hBdry_cone, hMaps_cone, hCone_0, hCone_1⟩

    
    have hBij_Φinv : wt2IsZ2EquivBij Φ_inv Φ := by
      refine ⟨hBij_Φ.2.1, hBij_Φ.1, hBij_Φ.2.2.2.1, hBij_Φ.2.2.1, ?_⟩
      intro q k n
      have h1 := hBij_Φ.2.2.2.2 (Φ_inv q) k n
      rw [hBij_Φ.2.2.2.1 q] at h1
      have h2 := congrArg Φ_inv h1
      rw [hBij_Φ.2.2.1] at h2
      exact h2.symm
    have hFix_h_inv : ∀ θ : ℝ, Φ_inv (θ, 1 / 8) = (θ, 1 / 8) := by
      intro θ
      calc Φ_inv (θ, 1 / 8) = Φ_inv (Φ (θ, 1 / 8)) := by rw [hFix_h θ]
        _ = (θ, 1 / 8) := hBij_Φ.2.2.1 _
    have hFix_v_inv : ∀ z : ℝ, Φ_inv (0, z) = (0, z) := by
      intro z
      calc Φ_inv (0, z) = Φ_inv (Φ (0, z)) := by rw [hFix_v z]
        _ = (0, z) := hBij_Φ.2.2.1 _

    obtain ⟨hOpen_Φ, _, hCont_Hbox, hBdry_Hbox, hMaps_Hbox, hHbox_0, hHbox_1⟩ :=
      hConeProps Φ Φ_inv hBij_Φ hFix_h hFix_v
    obtain ⟨hOpen_Φinv, _, hCont_Hbox_inv, hBdry_Hbox_inv, hMaps_Hbox_inv, _, _⟩ :=
      hConeProps Φ_inv Φ hBij_Φinv hFix_h_inv hFix_v_inv

    
    have hCone_inv_pair : ∀ (Ψ₁ Ψ₂ : ℝ × ℝ → ℝ × ℝ),
        (∀ p : ℝ × ℝ, Ψ₂ (Ψ₁ p) = p) →
        (∀ u : ℝ × ℝ, boxGauge u < 1 → boxGauge (Ψ₁ u) < 1) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ B₀,
          boxCone Ψ₂ (t, boxCone Ψ₁ (t, u)) = u := by
      intro Ψ₁ Ψ₂ hLeft12 hOpen1 t ⟨_, ht1⟩ u _
      have hs_eq : min t 1 = t := min_eq_left ht1
      rcases le_or_gt t 0 with ht0 | ht_pos
      · have h1 : boxCone Ψ₁ (t, u) = u := by
          dsimp only [boxCone]; rw [hs_eq, if_pos ht0]
        rw [h1]
        dsimp only [boxCone]; rw [hs_eq, if_pos ht0]
      · have hnt0 : ¬ (t ≤ 0) := not_le.mpr ht_pos
        rcases le_or_gt t (boxGauge u) with htr | hr_lt
        · have h1 : boxCone Ψ₁ (t, u) = u := by
            dsimp only [boxCone]; rw [hs_eq, if_neg hnt0, if_pos htr]
          rw [h1]
          dsimp only [boxCone]; rw [hs_eq, if_neg hnt0, if_pos htr]
        · have hntr : ¬ (t ≤ boxGauge u) := not_le.mpr hr_lt
          let w := c₀ + t⁻¹ • (u - c₀)
          have hrw : boxGauge w < 1 := by
            dsimp only [w]
            rw [hGauge_scale t⁻¹ u (le_of_lt (inv_pos.mpr ht_pos))]
            calc t⁻¹ * boxGauge u < t⁻¹ * t := mul_lt_mul_of_pos_left hr_lt (inv_pos.mpr ht_pos)
              _ = 1 := inv_mul_cancel₀ (ne_of_gt ht_pos)
          let v := c₀ + t • (Ψ₁ w - c₀)
          have h1 : boxCone Ψ₁ (t, u) = v := by
            dsimp only [boxCone, v, w]; rw [hs_eq, if_neg hnt0, if_neg hntr]
          have hrv : boxGauge v < t := by
            dsimp only [v]
            rw [hGauge_scale t (Ψ₁ w) (le_of_lt ht_pos)]
            calc t * boxGauge (Ψ₁ w) < t * 1 := mul_lt_mul_of_pos_left (hOpen1 w hrw) ht_pos
              _ = t := mul_one t
          rw [h1]
          dsimp only [boxCone]
          rw [hs_eq, if_neg hnt0, if_neg (not_le.mpr hrv)]
          have hv_unscale : c₀ + t⁻¹ • (v - c₀) = Ψ₁ w := by
            dsimp only [v, c₀]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> field_simp [ne_of_gt ht_pos] <;> ring
          rw [hv_unscale, hLeft12 w]
          dsimp only [w, c₀]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> field_simp [ne_of_gt ht_pos] <;> ring

    
    have hLiftProps : ∀ (G : ℝ × (ℝ × ℝ) → ℝ × ℝ),
        Continuous G →
        (∀ t : ℝ, ∀ u ∈ B₀,
          (u.1 = 0 ∨ u.1 = 1 ∨ u.2 = 1 / 8 ∨ u.2 = 9 / 8) → G (t, u) = u) →
        (∀ (K N : ℤ) (t : ℝ) (p : ℝ × ℝ),
          (p.1 - (K : ℝ), p.2 - (N : ℝ)) ∈ B₀ →
          liftBox G (t, p) =
            ((G (t, (p.1 - (K : ℝ), p.2 - (N : ℝ)))).1 + (K : ℝ),
             (G (t, (p.1 - (K : ℝ), p.2 - (N : ℝ)))).2 + (N : ℝ))) ∧
        Continuous (liftBox G) := by
      intro G hCG hBdryG
      have hAgree : ∀ (K N : ℤ) (t : ℝ) (p : ℝ × ℝ),
          (p.1 - (K : ℝ), p.2 - (N : ℝ)) ∈ B₀ →
          liftBox G (t, p) =
            ((G (t, (p.1 - (K : ℝ), p.2 - (N : ℝ)))).1 + (K : ℝ),
             (G (t, (p.1 - (K : ℝ), p.2 - (N : ℝ)))).2 + (N : ℝ)) := by
        intro K N t p hpB
        rcases hpB with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        dsimp only at hx1 hx2 hy1 hy2
        by_cases hInt : p.1 < (K : ℝ) + 1 ∧ p.2 < (N : ℝ) + 9 / 8
        · have hk : Int.floor p.1 = K :=
            Int.floor_eq_iff.mpr ⟨by linarith, hInt.1⟩
          have hn : Int.floor (p.2 - 1 / 8) = N :=
            Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hInt.2]⟩
          dsimp only [liftBox]
          rw [hk, hn]
        · have hOnBdry_KN : p.1 - (K : ℝ) = 1 ∨ p.2 - (N : ℝ) = 9 / 8 := by
            by_contra hnb
            push_neg at hnb
            exact hInt ⟨by linarith [lt_of_le_of_ne hx2 hnb.1],
                        by linarith [lt_of_le_of_ne hy2 hnb.2]⟩
          have hRHS : ((G (t, (p.1 - (K : ℝ), p.2 - (N : ℝ)))).1 + (K : ℝ),
              (G (t, (p.1 - (K : ℝ), p.2 - (N : ℝ)))).2 + (N : ℝ)) = p := by
            have hG_id : G (t, (p.1 - (K : ℝ), p.2 - (N : ℝ))) = (p.1 - (K : ℝ), p.2 - (N : ℝ)) :=
              hBdryG t _ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
                (hOnBdry_KN.elim (fun h => Or.inr (Or.inl h))
                                 (fun h => Or.inr (Or.inr (Or.inr h))))
            rw [hG_id]
            ext <;> dsimp only <;> ring
          let k := Int.floor p.1
          let n := Int.floor (p.2 - 1 / 8)
          let u₀ : ℝ × ℝ := (p.1 - (k : ℝ), p.2 - (n : ℝ))
          have hu₀_B : u₀ ∈ B₀ :=
            ⟨⟨by dsimp only [u₀, k]; linarith [Int.floor_le p.1],
              by dsimp only [u₀, k]; linarith [Int.lt_floor_add_one p.1]⟩,
             ⟨by dsimp only [u₀, n]; linarith [Int.floor_le (p.2 - 1 / 8)],
              by dsimp only [u₀, n]; linarith [Int.lt_floor_add_one (p.2 - 1 / 8)]⟩⟩
          have hu₀_bdry : u₀.1 = 0 ∨ u₀.1 = 1 ∨ u₀.2 = 1 / 8 ∨ u₀.2 = 9 / 8 := by
            rcases hOnBdry_KN with hx_eq | hy_eq
            · left
              have hp1 : p.1 = ((K + 1 : ℤ) : ℝ) := by push_cast; linarith
              have hk_eq : k = K + 1 := by dsimp only [k]; rw [hp1]; exact Int.floor_intCast (K + 1)
              dsimp only [u₀]
              rw [hk_eq, hp1]
              ring
            · right; right; left
              have hp2 : p.2 - 1 / 8 = ((N + 1 : ℤ) : ℝ) := by push_cast; linarith
              have hn_eq : n = N + 1 := by dsimp only [n]; rw [hp2]; exact Int.floor_intCast (N + 1)
              dsimp only [u₀]
              rw [hn_eq]
              push_cast
              linarith
          have hLHS : liftBox G (t, p) = p := by
            dsimp only [liftBox]
            change ((G (t, u₀)).1 + (k : ℝ), (G (t, u₀)).2 + (n : ℝ)) = p
            rw [hBdryG t u₀ hu₀_B hu₀_bdry]
            dsimp only [u₀]
            ext <;> dsimp only <;> ring
          rw [hLHS, hRHS]

      refine ⟨hAgree, ?_⟩
      rw [continuous_iff_continuousAt]
      rintro ⟨t₀, p₀⟩
      let K : ℤ := Int.floor p₀.1
      let N : ℤ := Int.floor (p₀.2 - 1 / 8)
      let cellSet : ℤ → ℤ → Set (ℝ × (ℝ × ℝ)) := fun K' N' =>
        {tp | tp.2.1 ∈ Set.Icc (K' : ℝ) ((K' : ℝ) + 1) ∧
              tp.2.2 ∈ Set.Icc ((N' : ℝ) + 1 / 8) ((N' : ℝ) + 9 / 8)}
      have hClosed_cell : ∀ K' N' : ℤ, IsClosed (cellSet K' N') := by
        intro K' N'
        have hc1 : Continuous (fun tp : ℝ × (ℝ × ℝ) => tp.2.1) :=
          continuous_fst.comp continuous_snd
        have hc2 : Continuous (fun tp : ℝ × (ℝ × ℝ) => tp.2.2) :=
          continuous_snd.comp continuous_snd
        exact ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const)).inter
              ((isClosed_le continuous_const hc2).inter (isClosed_le hc2 continuous_const))
      have hCont_cell : ∀ K' N' : ℤ, ContinuousOn (liftBox G) (cellSet K' N') := by
        intro K' N'
        let g_KN : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tp =>
          let q := G (tp.1, (tp.2.1 - (K' : ℝ), tp.2.2 - (N' : ℝ)))
          (q.1 + (K' : ℝ), q.2 + (N' : ℝ))
        have hCont_g : Continuous g_KN := by
          have hSub : Continuous (fun tp : ℝ × (ℝ × ℝ) =>
              (tp.1, (tp.2.1 - (K' : ℝ), tp.2.2 - (N' : ℝ)))) :=
            continuous_fst.prodMk
              (((continuous_fst.comp continuous_snd).sub continuous_const).prodMk
               ((continuous_snd.comp continuous_snd).sub continuous_const))
          have hComp : Continuous (fun tp : ℝ × (ℝ × ℝ) =>
              G (tp.1, (tp.2.1 - (K' : ℝ), tp.2.2 - (N' : ℝ)))) :=
            hCG.comp hSub
          exact ((continuous_fst.comp hComp).add continuous_const).prodMk
                ((continuous_snd.comp hComp).add continuous_const)
        refine hCont_g.continuousOn.congr ?_
        rintro ⟨t, p⟩ ⟨hx, hy⟩
        exact hAgree K' N' t p
          ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      let U_L := cellSet (K - 1) (N - 1) ∪ cellSet (K - 1) N
      let U_R := cellSet K (N - 1) ∪ cellSet K N
      have hCont_L : ContinuousOn (liftBox G) U_L :=
        (hCont_cell (K - 1) (N - 1)).union_of_isClosed (hCont_cell (K - 1) N)
          (hClosed_cell _ _) (hClosed_cell _ _)
      have hCont_R : ContinuousOn (liftBox G) U_R :=
        (hCont_cell K (N - 1)).union_of_isClosed (hCont_cell K N)
          (hClosed_cell _ _) (hClosed_cell _ _)
      have hCont_4 : ContinuousOn (liftBox G) (U_L ∪ U_R) :=
        hCont_L.union_of_isClosed hCont_R
          ((hClosed_cell _ _).union (hClosed_cell _ _))
          ((hClosed_cell _ _).union (hClosed_cell _ _))
      have hx_lo : (K : ℝ) - 1 < p₀.1 := by dsimp only [K]; linarith [Int.floor_le p₀.1]
      have hx_hi : p₀.1 < (K : ℝ) + 1 := by dsimp only [K]; linarith [Int.lt_floor_add_one p₀.1]
      have hy_lo : (N : ℝ) - 7 / 8 < p₀.2 := by dsimp only [N]; linarith [Int.floor_le (p₀.2 - 1 / 8)]
      have hy_hi : p₀.2 < (N : ℝ) + 9 / 8 := by
        dsimp only [N]; linarith [Int.lt_floor_add_one (p₀.2 - 1 / 8)]
      have hNhd : (Set.univ ×ˢ
          (Set.Icc ((K : ℝ) - 1) ((K : ℝ) + 1) ×ˢ
           Set.Icc ((N : ℝ) - 7 / 8) ((N : ℝ) + 9 / 8))) ∈ nhds (t₀, p₀) :=
        prod_mem_nhds Filter.univ_mem
          (prod_mem_nhds (Icc_mem_nhds hx_lo hx_hi) (Icc_mem_nhds hy_lo hy_hi))
      refine hCont_4.continuousAt (Filter.mem_of_superset hNhd ?_)
      rintro ⟨t, p⟩ ⟨_, ⟨hpx1, hpx2⟩, ⟨hpy1, hpy2⟩⟩
      rcases le_total p.1 (K : ℝ) with hx_split | hx_split <;>
        rcases le_total p.2 ((N : ℝ) + 1 / 8) with hy_split | hy_split
      · exact Or.inl (Or.inl ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
                              ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)
      · exact Or.inl (Or.inr ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
                              ⟨hy_split, hpy2⟩⟩)
      · exact Or.inr (Or.inl ⟨⟨hx_split, hpx2⟩,
                              ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨hx_split, hpx2⟩, ⟨hy_split, hpy2⟩⟩)

    obtain ⟨hAgree_H, hCont_H⟩ := hLiftProps (boxCone Φ) hCont_Hbox hBdry_Hbox
    obtain ⟨hAgree_Hinv, _⟩ := hLiftProps (boxCone Φ_inv) hCont_Hbox_inv hBdry_Hbox_inv

    let H : ℝ × (ℝ × ℝ) → ℝ × ℝ := liftBox (boxCone Φ)
    let H_inv : ℝ × (ℝ × ℝ) → ℝ × ℝ := liftBox (boxCone Φ_inv)

    refine ⟨H, hCont_H.continuousOn, ?_, ?_, ?_, ?_⟩
    · intro t ht
      refine Function.bijective_iff_has_inverse.mpr ⟨fun q => H_inv (t, q), ?_, ?_⟩
      · intro p
        let k := Int.floor p.1
        let n := Int.floor (p.2 - 1 / 8)
        let u : ℝ × ℝ := (p.1 - (k : ℝ), p.2 - (n : ℝ))
        have hu_B : u ∈ B₀ :=
          ⟨⟨by dsimp only [u, k]; linarith [Int.floor_le p.1],
            by dsimp only [u, k]; linarith [Int.lt_floor_add_one p.1]⟩,
           ⟨by dsimp only [u, n]; linarith [Int.floor_le (p.2 - 1 / 8)],
            by dsimp only [u, n]; linarith [Int.lt_floor_add_one (p.2 - 1 / 8)]⟩⟩
        let v := boxCone Φ (t, u)
        have hv_B : v ∈ B₀ := hMaps_Hbox t ht hu_B
        have hHp_eq : ((H (t, p)).1 - (k : ℝ), (H (t, p)).2 - (n : ℝ)) = v := by
          dsimp only [H, liftBox, u, v, k, n]
          ext <;> dsimp only <;> ring
        have hHp_B : ((H (t, p)).1 - (k : ℝ), (H (t, p)).2 - (n : ℝ)) ∈ B₀ := by
          rwa [hHp_eq]
        change liftBox (boxCone Φ_inv) (t, H (t, p)) = p
        rw [hAgree_Hinv k n t (H (t, p)) hHp_B, hHp_eq,
            hCone_inv_pair Φ Φ_inv hBij_Φ.2.2.1 hOpen_Φ t ht u hu_B]
        dsimp only [u]
        ext <;> dsimp only <;> ring
      · intro q
        let k := Int.floor q.1
        let n := Int.floor (q.2 - 1 / 8)
        let u : ℝ × ℝ := (q.1 - (k : ℝ), q.2 - (n : ℝ))
        have hu_B : u ∈ B₀ :=
          ⟨⟨by dsimp only [u, k]; linarith [Int.floor_le q.1],
            by dsimp only [u, k]; linarith [Int.lt_floor_add_one q.1]⟩,
           ⟨by dsimp only [u, n]; linarith [Int.floor_le (q.2 - 1 / 8)],
            by dsimp only [u, n]; linarith [Int.lt_floor_add_one (q.2 - 1 / 8)]⟩⟩
        let v := boxCone Φ_inv (t, u)
        have hv_B : v ∈ B₀ := hMaps_Hbox_inv t ht hu_B
        have hHq_eq : ((H_inv (t, q)).1 - (k : ℝ), (H_inv (t, q)).2 - (n : ℝ)) = v := by
          dsimp only [H_inv, liftBox, u, v, k, n]
          ext <;> dsimp only <;> ring
        have hHq_B : ((H_inv (t, q)).1 - (k : ℝ), (H_inv (t, q)).2 - (n : ℝ)) ∈ B₀ := by
          rwa [hHq_eq]
        change liftBox (boxCone Φ) (t, H_inv (t, q)) = q
        rw [hAgree_H k n t (H_inv (t, q)) hHq_B, hHq_eq,
            hCone_inv_pair Φ_inv Φ hBij_Φ.2.2.2.1 hOpen_Φinv t ht u hu_B]
        dsimp only [u]
        ext <;> dsimp only <;> ring
    · intro t _ p k n
      dsimp only [H, liftBox]
      have hfk : Int.floor (p.1 + (k : ℝ)) = Int.floor p.1 + k :=
        Int.floor_add_intCast p.1 k
      have hfn : Int.floor (p.2 + (n : ℝ) - 1 / 8) = Int.floor (p.2 - 1 / 8) + n := by
        rw [show p.2 + (n : ℝ) - 1 / 8 = (p.2 - 1 / 8) + (n : ℝ) by ring]
        exact Int.floor_add_intCast (p.2 - 1 / 8) n
      rw [hfk, hfn]
      have hsub : (p.1 + (k : ℝ) - ((Int.floor p.1 + k : ℤ) : ℝ),
          p.2 + (n : ℝ) - ((Int.floor (p.2 - 1 / 8) + n : ℤ) : ℝ)) =
          (p.1 - (Int.floor p.1 : ℝ), p.2 - (Int.floor (p.2 - 1 / 8) : ℝ)) := by
        ext <;> push_cast <;> ring
      rw [hsub]
      ext <;> push_cast <;> ring
    · intro p
      dsimp only [H, liftBox]
      rw [hHbox_0]
      ext <;> dsimp only <;> ring
    · intro p
      let k := Int.floor p.1
      let n := Int.floor (p.2 - 1 / 8)
      let u : ℝ × ℝ := (p.1 - (k : ℝ), p.2 - (n : ℝ))
      have hu_B : u ∈ B₀ :=
        ⟨⟨by dsimp only [u, k]; linarith [Int.floor_le p.1],
          by dsimp only [u, k]; linarith [Int.lt_floor_add_one p.1]⟩,
         ⟨by dsimp only [u, n]; linarith [Int.floor_le (p.2 - 1 / 8)],
          by dsimp only [u, n]; linarith [Int.lt_floor_add_one (p.2 - 1 / 8)]⟩⟩
      change ((boxCone Φ (1, u)).1 + (k : ℝ), (boxCone Φ (1, u)).2 + (n : ℝ)) = Φ p
      rw [hHbox_1 u hu_B, ← hBij_Φ.2.2.2.2 u k n]
      dsimp only [u]
      congr 1
      ext <;> dsimp only <;> ring


theorem clamped_miter_and_rect_chord_pa_moves : WindingEngineSpec → MeistersParabolaProp → PairedPolyHomeoProp → wt2LocalMoveToolkit :=
by
  intro hWind hMeisters hPair
  have hPA_comp : ∀ {Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv : ℝ × ℝ → ℝ × ℝ},
      wt2IsZ2PAHomeo Ψ₁ Ψ₁_inv →
      wt2IsZ2PAHomeo Ψ₂ Ψ₂_inv →
      wt2IsZ2PAHomeo (Ψ₂ ∘ Ψ₁) (Ψ₁_inv ∘ Ψ₂_inv) := by
    rintro Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv
      ⟨⟨hC₁, hC₁i, hL₁, hR₁, hEq₁⟩, ⟨H₁, hHC₁, hHB₁, hHEq₁, hH0₁, hH1₁⟩, hPA₁⟩
      ⟨⟨hC₂, hC₂i, hL₂, hR₂, hEq₂⟩, ⟨H₂, hHC₂, hHB₂, hHEq₂, hH0₂, hH1₂⟩, hPA₂⟩
    refine ⟨⟨hC₂.comp hC₁, hC₁i.comp hC₂i, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro p
      change Ψ₁_inv (Ψ₂_inv (Ψ₂ (Ψ₁ p))) = p
      rw [hL₂, hL₁]
    · intro q
      change Ψ₂ (Ψ₁ (Ψ₁_inv (Ψ₂_inv q))) = q
      rw [hR₁, hR₂]
    · intro p k n
      change Ψ₂ (Ψ₁ (p.1 + (k : ℝ), p.2 + (n : ℝ))) =
        ((Ψ₂ (Ψ₁ p)).1 + (k : ℝ), (Ψ₂ (Ψ₁ p)).2 + (n : ℝ))
      rw [hEq₁, hEq₂]
    · refine ⟨fun tp => H₂ (tp.1, H₁ tp), ?_, ?_, ?_, ?_, ?_⟩
      · have hG_cont : ContinuousOn (fun tp : ℝ × (ℝ × ℝ) => (tp.1, H₁ tp))
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
          continuousOn_fst.prodMk hHC₁
        have hG_maps : Set.MapsTo (fun tp : ℝ × (ℝ × ℝ) => (tp.1, H₁ tp))
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
          fun tp htp => ⟨htp.1, trivial⟩
        exact hHC₂.comp hG_cont hG_maps
      · intro t ht
        change Function.Bijective ((fun q => H₂ (t, q)) ∘ (fun p => H₁ (t, p)))
        exact (hHB₂ t ht).comp (hHB₁ t ht)
      · intro t ht p k n
        dsimp only
        rw [hHEq₁ t ht p k n, hHEq₂ t ht (H₁ (t, p)) k n]
      · intro p
        dsimp only
        rw [hH0₁ p, hH0₂ p]
      · intro p
        dsimp only
        rw [hH1₁ p, hH1₂ (Ψ₁ p)]
        rfl
    · intro a b γ hab hγ
      exact hPA₂ a b (Ψ₁ ∘ γ) hab (hPA₁ a b γ hab hγ)

  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro _ _ _ _ _ rfl
    rfl

  have hNextInj : ∀ {n a b : ℕ}, a < n → b < n → (a + 1) % n = (b + 1) % n → a = b := by
    intro n a b ha hb hEq
    by_cases ha1 : a + 1 < n
    · rw [Nat.mod_eq_of_lt ha1] at hEq
      by_cases hb1 : b + 1 < n
      · rw [Nat.mod_eq_of_lt hb1] at hEq
        omega
      · have hbn : b + 1 = n := by omega
        rw [hbn, Nat.mod_self] at hEq
        omega
    · have han : a + 1 = n := by omega
      rw [han, Nat.mod_self] at hEq
      by_cases hb1 : b + 1 < n
      · rw [Nat.mod_eq_of_lt hb1] at hEq
        omega
      · omega

  have hModAdd1 : ∀ (n a : ℕ), ((a + 1) % n + 1) % n = (a + 2) % n := by
    intro n a
    rw [Nat.add_mod ((a + 1) % n) 1 n, Nat.mod_mod, ← Nat.add_mod (a + 1) 1 n]

  have hRevSimpleDisk : ∀ (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q →
      IsSimplePoly2D Q.reverse ∧ jordanDisk2D Q.reverse = jordanDisk2D Q := by
    intro Q hSimple
    have hL3 : 3 ≤ Q.length := hSimple.1
    have hL0 : 0 < Q.length := by omega
    have hL0_rev : 0 < Q.reverse.length := by simp [hL0]
    have hmod_rev : ∀ m : ℕ, m % Q.reverse.length = m % Q.length :=
      fun m => by rw [List.length_reverse]
    let τ : Fin Q.reverse.length ≃ Fin Q.length := {
      toFun := fun k =>
        ⟨if k.val + 1 < Q.length then Q.length - 2 - k.val else Q.length - 1,
         by split_ifs <;> omega⟩
      invFun := fun j =>
        ⟨if j.val + 1 < Q.length then Q.length - 2 - j.val else Q.length - 1,
         by rw [List.length_reverse]; split_ifs <;> omega⟩
      left_inv := fun k => by
        ext
        have hk : k.val < Q.length := by simpa only [List.length_reverse] using k.isLt
        dsimp only
        split_ifs <;> omega
      right_inv := fun j => by
        ext
        have hj : j.val < Q.length := j.isLt
        dsimp only
        split_ifs <;> omega
    }
    have hV0 : ∀ k : Fin Q.reverse.length,
        Q.reverse[k.val]'k.isLt = Q[((τ k).val + 1) % Q.length]'(Nat.mod_lt _ hL0) := by
      intro k
      rw [List.getElem_reverse]
      apply hGetEq
      have hk : k.val < Q.length := by simpa only [List.length_reverse] using k.isLt
      change Q.length - 1 - k.val =
        ((if k.val + 1 < Q.length then Q.length - 2 - k.val else Q.length - 1) + 1) % Q.length
      split_ifs with hlt
      · have hlt' : Q.length - 2 - k.val + 1 < Q.length := by omega
        rw [Nat.mod_eq_of_lt hlt']
        omega
      · have heq : Q.length - 1 + 1 = Q.length := by omega
        rw [heq, Nat.mod_self]
        omega
    have hV1 : ∀ k : Fin Q.reverse.length,
        Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ hL0_rev) =
          Q[(τ k).val]'(τ k).isLt := by
      intro k
      rw [List.getElem_reverse]
      apply hGetEq
      have hk : k.val < Q.length := by simpa only [List.length_reverse] using k.isLt
      rw [hmod_rev]
      change Q.length - 1 - (k.val + 1) % Q.length =
        if k.val + 1 < Q.length then Q.length - 2 - k.val else Q.length - 1
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt hlt]
        omega
      · have heq : k.val + 1 = Q.length := by omega
        rw [heq, Nat.mod_self]
        omega
    have hSeg : ∀ k : Fin Q.reverse.length,
        segment ℝ (Q.reverse[k.val]'k.isLt)
          (Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ hL0_rev)) =
        segment ℝ (Q[(τ k).val]'(τ k).isLt)
          (Q[((τ k).val + 1) % Q.length]'(Nat.mod_lt _ hL0)) := by
      intro k
      rw [hV0 k, hV1 k, segment_symm]
    have hEdgeSet : polyEdgeSet2D Q.reverse = polyEdgeSet2D Q := by
      unfold polyEdgeSet2D
      have h1 : (⋃ i : Fin Q.reverse.length,
          segment ℝ (Q.reverse[i.val]'i.isLt)
            (Q.reverse[(i.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
        ⋃ i : Fin Q.reverse.length,
          segment ℝ (Q[(τ i).val]'(τ i).isLt)
            (Q[((τ i).val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (τ i).isLt))) :=
        Set.iUnion_congr (fun i => hSeg i)
      rw [h1]
      exact τ.surjective.iUnion_comp
        (fun j : Fin Q.length =>
          segment ℝ (Q[j.val]'j.isLt)
            (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))
    let nxtR : Fin Q.reverse.length → Fin Q.reverse.length :=
      fun k => ⟨(k.val + 1) % Q.reverse.length, Nat.mod_lt _ hL0_rev⟩
    have hStep : ∀ k : Fin Q.reverse.length,
        ((τ (nxtR k)).val + 1) % Q.length = (τ k).val := by
      intro k
      have hk : k.val < Q.length := by simpa only [List.length_reverse] using k.isLt
      have hnx : (nxtR k).val = (k.val + 1) % Q.length := by
        dsimp [nxtR]
        exact hmod_rev (k.val + 1)
      change ((if (nxtR k).val + 1 < Q.length then Q.length - 2 - (nxtR k).val else Q.length - 1) + 1) % Q.length =
        if k.val + 1 < Q.length then Q.length - 2 - k.val else Q.length - 1
      rw [hnx]
      by_cases hk2 : k.val + 2 < Q.length
      · have hk1 : k.val + 1 < Q.length := by omega
        rw [Nat.mod_eq_of_lt hk1]
        have hlt2 : (k.val + 1) + 1 < Q.length := hk2
        simp only [hlt2, hk1, ↓reduceIte]
        have hmod : Q.length - 2 - (k.val + 1) + 1 < Q.length := by omega
        rw [Nat.mod_eq_of_lt hmod]
        omega
      · by_cases hk1 : k.val + 1 < Q.length
        · rw [Nat.mod_eq_of_lt hk1]
          have hnot : ¬ ((k.val + 1) + 1 < Q.length) := hk2
          simp only [hnot, hk1, ↓reduceIte]
          have heqL : Q.length - 1 + 1 = Q.length := by omega
          rw [heqL, Nat.mod_self]
          omega
        · have hmod0 : (k.val + 1) % Q.length = 0 := by
            have heq1 : k.val + 1 = Q.length := by omega
            rw [heq1, Nat.mod_self]
          rw [hmod0]
          have h0lt : 0 + 1 < Q.length := by omega
          simp only [h0lt, hk1, ↓reduceIte]
          have hmod : Q.length - 2 - 0 + 1 < Q.length := by omega
          rw [Nat.mod_eq_of_lt hmod]
          omega
    have hSimpleRev : IsSimplePoly2D Q.reverse := by
      refine ⟨by simpa only [List.length_reverse] using hL3, ?_, ?_, ?_⟩
      · intro k
        rw [hV0 k, hV1 k]
        exact (hSimple.2.1 (τ k)).symm
      · intro k
        let j : Fin Q.length := τ (nxtR k)
        have hj1 : (j.val + 1) % Q.length = (τ k).val := hStep k
        have hj2 : (j.val + 2) % Q.length = ((τ k).val + 1) % Q.length := by
          rw [← hj1, hModAdd1 Q.length j.val]
        have hSeg1 :
            segment ℝ (Q.reverse[k.val]'k.isLt)
              (Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
            segment ℝ (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
              (Q[(j.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
          rw [hSeg k]
          congr 1
          · exact hGetEq Q _ _ _ _ hj1.symm
          · exact hGetEq Q _ _ _ _ hj2.symm
        have hSeg2 :
            segment ℝ
              (Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
              (Q.reverse[(k.val + 2) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
            segment ℝ (Q[j.val]'j.isLt)
              (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
          have hk2_eq : (k.val + 2) % Q.reverse.length = ((nxtR k).val + 1) % Q.reverse.length :=
            (hModAdd1 Q.reverse.length k.val).symm
          have hEnd2 :
              Q.reverse[(k.val + 2) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              Q.reverse[((nxtR k).val + 1) % Q.reverse.length]'(Nat.mod_lt _ hL0_rev) :=
            hGetEq Q.reverse _ _ _ _ hk2_eq
          rw [hEnd2]
          exact hSeg (nxtR k)
        have hMid :
            Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) := by
          rw [hV1 k]
          exact hGetEq Q _ _ _ _ hj1.symm
        rw [hSeg1, hSeg2, hMid, Set.inter_comm]
        exact hSimple.2.2.1 j
      · intro k₁ k₂ hne hne12 hne21
        rw [hSeg k₁, hSeg k₂]
        apply hSimple.2.2.2 (τ k₁) (τ k₂)
        · intro hEq
          exact hne (congrArg Fin.val (τ.injective (Fin.ext hEq)))
        · intro hEq
          have hEq' : ((τ k₁).val + 1) % Q.length = ((τ (nxtR k₂)).val + 1) % Q.length :=
            hEq.trans (hStep k₂).symm
          have hVal := hNextInj (τ k₁).isLt (τ (nxtR k₂)).isLt hEq'
          have hk_eq : k₁ = nxtR k₂ := τ.injective (Fin.ext hVal)
          exact hne21 (congrArg Fin.val hk_eq).symm
        · intro hEq
          have hEq' : ((τ k₂).val + 1) % Q.length = ((τ (nxtR k₁)).val + 1) % Q.length :=
            hEq.trans (hStep k₁).symm
          have hVal := hNextInj (τ k₂).isLt (τ (nxtR k₁)).isLt hEq'
          have hk_eq : k₂ = nxtR k₁ := τ.injective (Fin.ext hVal)
          exact hne12 (congrArg Fin.val hk_eq).symm
    have hwRay : ∀ x : ℝ × ℝ, wRay Q.reverse x = -wRay Q x := by
      intro x
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      have hTerm : ∀ k : Fin Q.reverse.length,
          edgeCrossInt (Q.reverse[k.val]'k.isLt)
            (Q.reverse[(k.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) x =
          -edgeCrossInt (Q[(τ k).val]'(τ k).isLt)
            (Q[((τ k).val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (τ k).isLt))) x := by
        intro k
        rw [hV0 k, hV1 k]
        exact hWind.1 _ _ x
      simp_rw [hTerm, Finset.sum_neg_distrib]
      congr 1
      exact τ.sum_comp (fun j : Fin Q.length =>
        edgeCrossInt (Q[j.val]'j.isLt)
          (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) x)
    have hDisk : jordanDisk2D Q.reverse = jordanDisk2D Q := by
      unfold jordanDisk2D jordanInt2D
      rw [hEdgeSet]
      congr 1
      ext p
      simp only [Set.mem_setOf_eq, hwRay p, neg_ne_zero]
    exact ⟨hSimpleRev, hDisk⟩

  refine ⟨?_, ?_, substrip_slab_shear_and_unit_box_cone.2⟩
  · 
    intro A E_in E_out δ W_open hLen3 hδ_pos hδ_lt hProps
    have h0 : 0 < A.length := by omega
    have hL : A.length - 1 < A.length := by omega
    obtain ⟨hp₀_x, hpL_x, hp_ne, hp_diff, hE_diff, hEin_x, hEout_x,
        hOrd_up, hOrd_dn, hSimpleA, hIntA, _, hDisj_seg, hDisj_Z2, hOpenW, hSubW⟩ :=
      hProps h0 hL
    rcases lt_or_gt_of_ne hp_ne with hp_up | hp_dn
    · 
      have hEin_lt : E_in.2 < E_out.2 := hOrd_up hp_up
      have hp_diff' : (A[A.length - 1]'hL).2 - (A[0]'h0).2 < 1 :=
        lt_of_le_of_lt (le_abs_self _) hp_diff
      have hE_diff' : E_out.2 - E_in.2 < 1 :=
        lt_of_le_of_lt (le_abs_self _) hE_diff
      obtain ⟨P_out, domTris, ψ_loc, ψ_loc_inv, hLocPA, hComp_supp, hSupp_W,
          hSupp_x, hSupp_Z2, hChain_loc⟩ :=
        clamped_miter_polygon_local_pa_homeo hWind hMeisters hPair A E_in E_out δ W_open
          hLen3 hδ_pos hδ_lt (fun h0' hL' =>
            ⟨hp₀_x, hpL_x, hp_up, hp_diff', hE_diff', hEin_x, hEout_x, hEin_lt,
             hSimpleA, hIntA, hDisj_seg, hDisj_Z2, hOpenW, hSubW⟩)
      have hInt_sub_supp : jordanInt2D P_out ⊆ jordanDisk2D P_out := Set.subset_union_right
      have hDisj_int : ∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
          Disjoint (jordanInt2D P_out)
            ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' jordanInt2D P_out) :=
        fun k n hkn => (hSupp_Z2 k n hkn).mono hInt_sub_supp (Set.image_mono hInt_sub_supp)
      obtain ⟨Ψ, Ψ_inv, hPA_Ψ, hEq_disk, hFix_out⟩ :=
        z2_periodic_polygon_disk_pa_lift_and_cone hWind hMeisters P_out domTris ψ_loc ψ_loc_inv
          hLocPA hDisj_int
      refine ⟨jordanDisk2D P_out, Ψ, Ψ_inv, hComp_supp, hSupp_W, hSupp_x, hSupp_Z2, hPA_Ψ,
          ?_, ?_⟩
      · intro p hp
        exact hFix_out p (fun k n hmem => hp k n (hInt_sub_supp hmem))
      · intro h0' hL'
        obtain ⟨hEin_in, hEout_in, hChain_sub, hψ_Ein, hψ_Eout, hψ_img⟩ := hChain_loc h0' hL'
        have hEqOn_chain : Set.EqOn Ψ ψ_loc
            (segment ℝ E_in (A[0]'h0') ∪
              (⋃ i : Fin (A.length - 1),
                segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                  (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) ∪
              segment ℝ (A[A.length - 1]'hL') E_out) :=
          fun p hp => hEq_disk p (hChain_sub hp)
        exact ⟨(hEq_disk E_in hEin_in).trans hψ_Ein,
               (hEq_disk E_out hEout_in).trans hψ_Eout,
               hEqOn_chain.image_eq.trans hψ_img⟩
    · 
      let A' : List (ℝ × ℝ) := A.reverse
      have hLenA' : A'.length = A.length := List.length_reverse
      have hLen3' : 3 ≤ A'.length := by rw [hLenA']; exact hLen3
      have h0' : 0 < A'.length := by omega
      have hL' : A'.length - 1 < A'.length := by omega
      have hA'0 : A'[0]'h0' = A[A.length - 1]'hL := by
        dsimp [A']
        rw [List.getElem_reverse]
        exact hGetEq A _ _ _ _ (by omega)
      have hA'L : A'[A'.length - 1]'hL' = A[0]'h0 := by
        dsimp [A']
        rw [List.getElem_reverse]
        exact hGetEq A _ _ _ _ (by rw [hLenA']; omega)
      obtain ⟨hSimpleA', hDiskA'⟩ := hRevSimpleDisk A hSimpleA
      have hSet4 : ({E_out, A'[0]'h0', A'[A'.length - 1]'hL', E_in} : Set (ℝ × ℝ)) =
          {E_in, A[0]'h0, A[A.length - 1]'hL, E_out} := by
        rw [hA'0, hA'L]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hKbase_eq :
          jordanDisk2D A' ∪ convexHull ℝ ({E_out, A'[0]'h0', A'[A'.length - 1]'hL', E_in} : Set (ℝ × ℝ)) =
          jordanDisk2D A ∪ convexHull ℝ ({E_in, A[0]'h0, A[A.length - 1]'hL, E_out} : Set (ℝ × ℝ)) := by
        rw [hDiskA', hSet4]
      have hEout_lt : E_out.2 < E_in.2 := hOrd_dn hp_dn
      have hp_diff' : (A'[A'.length - 1]'hL').2 - (A'[0]'h0').2 < 1 := by
        rw [hA'0, hA'L]
        have hle : (A[0]'h0).2 - (A[A.length - 1]'hL).2 ≤ |(A[A.length - 1]'hL).2 - (A[0]'h0).2| := by
          linarith [neg_le_abs ((A[A.length - 1]'hL).2 - (A[0]'h0).2)]
        exact lt_of_le_of_lt hle hp_diff
      have hE_diff' : E_in.2 - E_out.2 < 1 := by
        have hle : E_in.2 - E_out.2 ≤ |E_out.2 - E_in.2| := by
          linarith [neg_le_abs (E_out.2 - E_in.2)]
        exact lt_of_le_of_lt hle hE_diff
      have hIntA' : ∀ i : ℕ, ∀ hi : i + 1 < A'.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let q := (1 - α) • (A'[i]'(Nat.lt_of_succ_lt hi)) + α • (A'[i + 1]'hi)
          ((i = 0 ∧ α = 0) ∨ (i + 1 = A'.length - 1 ∧ α = 1)) ∨ (0 < q.1 ∧ q.1 < 1 - 4 * δ) := by
        intro i hi α hα
        have hiA : i + 1 < A.length := by rwa [← hLenA']
        let j : ℕ := A.length - 2 - i
        have hj : j + 1 < A.length := by omega
        have hβ : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
        have hAi0 : A'[i]'(Nat.lt_of_succ_lt hi) = A[j + 1]'hj := by
          dsimp [A']
          rw [List.getElem_reverse]
          exact hGetEq A _ _ _ _ (by omega)
        have hAi1 : A'[i + 1]'hi = A[j]'(Nat.lt_of_succ_lt hj) := by
          dsimp [A']
          rw [List.getElem_reverse]
          exact hGetEq A _ _ _ _ (by omega)
        have hq_eq : (1 - α) • (A'[i]'(Nat.lt_of_succ_lt hi)) + α • (A'[i + 1]'hi) =
            (1 - (1 - α)) • (A[j]'(Nat.lt_of_succ_lt hj)) + (1 - α) • (A[j + 1]'hj) := by
          rw [hAi0, hAi1]
          ext <;> simp <;> ring
        dsimp only
        rw [hq_eq]
        rcases hIntA j hj (1 - α) hβ with (⟨hj0, hβ0⟩ | ⟨hjL, hβ1⟩) | hq_in
        · left; right
          exact ⟨by rw [hLenA']; omega, by linarith⟩
        · left; left
          exact ⟨by omega, by linarith⟩
        · exact Or.inr hq_in
      have hDisj_seg' : Disjoint (segment ℝ E_out (A'[0]'h0')) (segment ℝ (A'[A'.length - 1]'hL') E_in) := by
        rw [hA'0, hA'L, segment_symm ℝ E_out _, segment_symm ℝ _ E_in]
        exact hDisj_seg.symm
      obtain ⟨P_out, domTris, ψ_loc, ψ_loc_inv, hLocPA, hComp_supp, hSupp_W,
          hSupp_x, hSupp_Z2, hChain_loc⟩ :=
        clamped_miter_polygon_local_pa_homeo hWind hMeisters hPair A' E_out E_in δ W_open
          hLen3' hδ_pos hδ_lt (fun h0_a hL_a => by
            have h0_eq : A'[0]'h0_a = A'[0]'h0' := rfl
            have hL_eq : A'[A'.length - 1]'hL_a = A'[A'.length - 1]'hL' := rfl
            dsimp only
            rw [h0_eq, hL_eq, hKbase_eq]
            exact ⟨by rw [hA'0]; exact hpL_x,
                   by rw [hA'L]; exact hp₀_x,
                   by rw [hA'0, hA'L]; exact hp_dn,
                   hp_diff', hE_diff', hEout_x, hEin_x, hEout_lt,
                   hSimpleA', hIntA', hDisj_seg', hDisj_Z2, hOpenW, hSubW⟩)
      have hInt_sub_supp : jordanInt2D P_out ⊆ jordanDisk2D P_out := Set.subset_union_right
      have hDisj_int : ∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
          Disjoint (jordanInt2D P_out)
            ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' jordanInt2D P_out) :=
        fun k n hkn => (hSupp_Z2 k n hkn).mono hInt_sub_supp (Set.image_mono hInt_sub_supp)
      obtain ⟨Ψ, Ψ_inv, hPA_Ψ, hEq_disk, hFix_out⟩ :=
        z2_periodic_polygon_disk_pa_lift_and_cone hWind hMeisters P_out domTris ψ_loc ψ_loc_inv
          hLocPA hDisj_int
      refine ⟨jordanDisk2D P_out, Ψ, Ψ_inv, hComp_supp, hSupp_W, hSupp_x, hSupp_Z2, hPA_Ψ,
          ?_, ?_⟩
      · intro p hp
        exact hFix_out p (fun k n hmem => hp k n (hInt_sub_supp hmem))
      · intro h0_orig hL_orig
        obtain ⟨hEout_in, hEin_in, hChain'_sub, hψ_Eout, hψ_Ein, hψ_img'⟩ := hChain_loc h0' hL'
        let τ_ch : Fin (A'.length - 1) ≃ Fin (A.length - 1) := {
          toFun := fun i => ⟨A.length - 2 - i.val, by have := i.isLt; omega⟩
          invFun := fun j => ⟨A.length - 2 - j.val, by have := j.isLt; rw [hLenA']; omega⟩
          left_inv := fun i => by ext; have := i.isLt; dsimp only; omega
          right_inv := fun j => by ext; have := j.isLt; dsimp only; omega
        }
        have hOpenChain_eq :
            (⋃ i : Fin (A'.length - 1),
              segment ℝ (A'[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                (A'[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) =
            (⋃ j : Fin (A.length - 1),
              segment ℝ (A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                (A[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))) := by
          have hSeg_ch : ∀ i : Fin (A'.length - 1),
              segment ℝ (A'[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                (A'[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) =
              segment ℝ (A[(τ_ch i).val]'(Nat.lt_of_lt_of_le (τ_ch i).isLt (Nat.sub_le _ _)))
                (A[(τ_ch i).val + 1]'(Nat.add_lt_of_lt_sub (τ_ch i).isLt)) := by
            intro i
            have hiLt : i.val < A.length - 1 := by have := i.isLt; omega
            have h1 : A'[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) =
                A[(τ_ch i).val + 1]'(Nat.add_lt_of_lt_sub (τ_ch i).isLt) := by
              dsimp [A', τ_ch]
              rw [List.getElem_reverse]
              exact hGetEq A _ _ _ _ (by omega)
            have h2 : A'[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) =
                A[(τ_ch i).val]'(Nat.lt_of_lt_of_le (τ_ch i).isLt (Nat.sub_le _ _)) := by
              dsimp [A', τ_ch]
              rw [List.getElem_reverse]
              exact hGetEq A _ _ _ _ (by omega)
            rw [h1, h2, segment_symm]
          rw [Set.iUnion_congr hSeg_ch]
          exact τ_ch.surjective.iUnion_comp
            (fun j : Fin (A.length - 1) =>
              segment ℝ (A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                (A[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)))
        have hChain_eq :
            segment ℝ E_out (A'[0]'h0') ∪
              (⋃ i : Fin (A'.length - 1),
                segment ℝ (A'[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                  (A'[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) ∪
              segment ℝ (A'[A'.length - 1]'hL') E_in =
            segment ℝ E_in (A[0]'h0_orig) ∪
              (⋃ j : Fin (A.length - 1),
                segment ℝ (A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                  (A[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))) ∪
              segment ℝ (A[A.length - 1]'hL_orig) E_out := by
          have hp0_eq : A[0]'h0_orig = A[0]'h0 := rfl
          have hpL_eq : A[A.length - 1]'hL_orig = A[A.length - 1]'hL := rfl
          rw [hp0_eq, hpL_eq, hA'0, hA'L, hOpenChain_eq,
              segment_symm ℝ E_out (A[A.length - 1]'hL), segment_symm ℝ (A[0]'h0) E_in]
          ext x
          simp only [Set.mem_union]
          tauto
        have hTgt_eq :
            let M'_in : ℝ × ℝ := (1 / 2 : ℝ) • (E_out + A'[0]'h0')
            let M'_out : ℝ × ℝ := (1 / 2 : ℝ) • (E_in + A'[A'.length - 1]'hL')
            let M_in : ℝ × ℝ := (1 / 2 : ℝ) • (E_in + A[0]'h0_orig)
            let M_out : ℝ × ℝ := (1 / 2 : ℝ) • (E_out + A[A.length - 1]'hL_orig)
            segment ℝ E_out M'_in ∪ segment ℝ M'_in M'_out ∪ segment ℝ M'_out E_in =
            segment ℝ E_in M_in ∪ segment ℝ M_in M_out ∪ segment ℝ M_out E_out := by
          have hp0_eq : A[0]'h0_orig = A[0]'h0 := rfl
          have hpL_eq : A[A.length - 1]'hL_orig = A[A.length - 1]'hL := rfl
          dsimp only
          rw [hp0_eq, hpL_eq, hA'0, hA'L,
              segment_symm ℝ E_out ((1 / 2 : ℝ) • (E_out + A[A.length - 1]'hL)),
              segment_symm ℝ ((1 / 2 : ℝ) • (E_out + A[A.length - 1]'hL))
                ((1 / 2 : ℝ) • (E_in + A[0]'h0)),
              segment_symm ℝ ((1 / 2 : ℝ) • (E_in + A[0]'h0)) E_in]
          ext x
          simp only [Set.mem_union]
          tauto
        have hChain_sub_orig :
            segment ℝ E_in (A[0]'h0_orig) ∪
              (⋃ j : Fin (A.length - 1),
                segment ℝ (A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                  (A[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))) ∪
              segment ℝ (A[A.length - 1]'hL_orig) E_out ⊆ jordanDisk2D P_out := by
          rwa [← hChain_eq]
        have hEqOn_chain : Set.EqOn Ψ ψ_loc
            (segment ℝ E_in (A[0]'h0_orig) ∪
              (⋃ j : Fin (A.length - 1),
                segment ℝ (A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                  (A[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))) ∪
              segment ℝ (A[A.length - 1]'hL_orig) E_out) :=
          fun p hp => hEq_disk p (hChain_sub_orig hp)
        refine ⟨(hEq_disk E_in hEin_in).trans hψ_Ein,
                (hEq_disk E_out hEout_in).trans hψ_Eout, ?_⟩
        rw [hEqOn_chain.image_eq, ← hChain_eq]
        exact hψ_img'.trans hTgt_eq
  · 
    intro x₀ y_lo y_hi y_star y_tgt Δ_x γ hy_pos hy_le1 hystar hytgt hPA_γ hγ0 hγ1 hInj_γ hγ_int
    obtain ⟨domTris_rect, ψ_rect, ψ_rect_inv, hLoc_rect, hInt_rect, hDisk_rect, hψ_γ⟩ :=
      rect_chord_local_pa_homeo hWind hMeisters hPair x₀ y_lo y_hi y_star γ
        hy_pos hystar hPA_γ hγ0 hγ1 hInj_γ hγ_int
    let R_box : List (ℝ × ℝ) := [(x₀, y_lo), (x₀ + 1, y_lo), (x₀ + 1, y_hi), (x₀, y_hi)]
    have hDisj_rect : ∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
        Disjoint (jordanInt2D R_box)
          ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' jordanInt2D R_box) := by
      intro k n hkn
      rw [Set.disjoint_left]
      rintro q hq ⟨p, hp, rfl⟩
      rw [hInt_rect] at hp hq
      rcases hp with ⟨⟨hpx1, hpx2⟩, ⟨hpy1, hpy2⟩⟩
      rcases hq with ⟨⟨hqx1, hqx2⟩, ⟨hqy1, hqy2⟩⟩
      dsimp only at hqx1 hqx2 hqy1 hqy2
      have hk_lo : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk_hi : (k : ℝ) < (1 : ℝ) := by linarith
      have hn_lo : (-1 : ℝ) < (n : ℝ) := by linarith
      have hn_hi : (n : ℝ) < (1 : ℝ) := by linarith
      have hk_lo' : (-1 : ℤ) < k := by exact_mod_cast hk_lo
      have hk_hi' : k < (1 : ℤ) := by exact_mod_cast hk_hi
      have hn_lo' : (-1 : ℤ) < n := by exact_mod_cast hn_lo
      have hn_hi' : n < (1 : ℤ) := by exact_mod_cast hn_hi
      have hk0 : k = 0 := by omega
      have hn0 : n = 0 := by omega
      exact hkn.elim (fun h => h hk0) (fun h => h hn0)
    obtain ⟨Ψ_rect, Ψ_rect_inv, hPA_rect, hEq_rect, hFix_rect⟩ :=
      z2_periodic_polygon_disk_pa_lift_and_cone hWind hMeisters R_box domTris_rect ψ_rect ψ_rect_inv
        hLoc_rect hDisj_rect
    have hγ_in_disk : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ jordanDisk2D R_box := by
      intro u hu
      rw [hDisk_rect]
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [hγ0]
        exact ⟨⟨le_rfl, by linarith⟩, ⟨le_of_lt hystar.1, le_of_lt hystar.2⟩⟩
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · rw [hγ1]
          exact ⟨⟨by linarith, le_rfl⟩, ⟨le_of_lt hystar.1, le_of_lt hystar.2⟩⟩
        · obtain ⟨hx_u, hy_u⟩ := hγ_int u ⟨hu0, hu1⟩
          exact ⟨⟨le_of_lt hx_u.1, le_of_lt hx_u.2⟩, ⟨le_of_lt hy_u.1, le_of_lt hy_u.2⟩⟩
    have hΨ_rect_γ : ∀ u ∈ Set.Icc (0 : ℝ) 1, Ψ_rect (γ u) = (x₀ + u, y_star) :=
      fun u hu => (hEq_rect (γ u) (hγ_in_disk u hu)).trans (hψ_γ u hu)
    have hΨ_rect_fixY : ∀ p : ℝ × ℝ,
        (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ_rect p = p := by
      intro p hp
      apply hFix_rect p
      intro k n hmem
      rw [hInt_rect] at hmem
      exact hp n hmem.2
    have hΨ_rect_fixX : ∀ p : ℝ × ℝ,
        (∃ k₀ : ℤ, p.1 = x₀ + (k₀ : ℝ)) → Ψ_rect p = p := by
      rintro p ⟨k₀, hk₀⟩
      apply hFix_rect p
      intro k n hmem
      rw [hInt_rect] at hmem
      rcases hmem.1 with ⟨hx1, hx2⟩
      dsimp only at hx1 hx2
      rw [hk₀] at hx1 hx2
      have hlo : ((0 : ℤ) : ℝ) < ((k₀ - k : ℤ) : ℝ) := by push_cast; linarith
      have hhi : ((k₀ - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have hlo' : (0 : ℤ) < k₀ - k := Int.cast_lt.mp hlo
      have hhi' : k₀ - k < (1 : ℤ) := Int.cast_lt.mp hhi
      omega
    by_cases hId : y_tgt = y_star ∧ Δ_x = x₀
    · rcases hId with ⟨rfl, rfl⟩
      exact ⟨Ψ_rect, Ψ_rect_inv, hPA_rect, hΨ_rect_fixY,
             fun _ _ p hp => hΨ_rect_fixX p hp, hΨ_rect_γ⟩
    · obtain ⟨Ψ_slide, Ψ_slide_inv, hPA_slide, hFix_slide, hSlide_tgt⟩ :=
        substrip_slab_shear_and_unit_box_cone.1 x₀ Δ_x y_lo y_hi y_star y_tgt
          hy_pos hy_le1 hystar hytgt
      refine ⟨Ψ_slide ∘ Ψ_rect, Ψ_rect_inv ∘ Ψ_slide_inv,
              hPA_comp hPA_rect hPA_slide, ?_, ?_, ?_⟩
      · intro p hp
        change Ψ_slide (Ψ_rect p) = p
        rw [hΨ_rect_fixY p hp, hFix_slide p hp]
      · intro hy hx
        exact (hId ⟨hy, hx⟩).elim
      · intro u hu
        change Ψ_slide (Ψ_rect (γ u)) = (Δ_x + u, y_tgt)
        rw [hΨ_rect_γ u hu, hSlide_tgt u]

