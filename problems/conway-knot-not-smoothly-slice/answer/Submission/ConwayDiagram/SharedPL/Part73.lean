import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part72

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ccw_poly_orientation_and_shoelace_pos (hWind : WindingEngineSpec)
    (hTri : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), PolyTriangulationData Q ε tris)
    (hChordSplit : ∀ (Q_p : List (ℝ × ℝ)), IsSimplePoly2D Q_p → 4 ≤ Q_p.length →
      ∃ (u d : ℕ) (ε : ℤ),
        u < Q_p.length ∧ 2 ≤ d ∧ d + 2 ≤ Q_p.length ∧ (ε = 1 ∨ ε = -1) ∧
        (let Q' := rotList2D Q_p u
         let Q₁ := chordPolyLeft Q' d
         let Q₂ := chordPolyRight Q' d
         IsSimplePoly2D Q' ∧ IsSimplePoly2D Q₁ ∧ IsSimplePoly2D Q₂ ∧
         ∀ (h0 : 0 < Q'.length) (hd : d < Q'.length),
           let q₀ := Q'[0]'h0
           let q_d := Q'[d]'hd
           Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q') ∧
           (∀ p ∈ openSegment ℝ q₀ q_d, wRay Q' p = ε) ∧
           (∃ x₁ ∉ polyEdgeSet2D Q₁, wRay Q₁ x₁ = ε) ∧
           (∃ x₂ ∉ polyEdgeSet2D Q₂, wRay Q₂ x₂ = ε) ∧
           (∀ z ∈ polyEdgeSet2D Q₁ \ segment ℝ q₀ q_d, z ∉ polyEdgeSet2D Q₂ ∧ wRay Q₂ z = 0) ∧
           (∀ z ∈ polyEdgeSet2D Q₂ \ segment ℝ q₀ q_d, z ∉ polyEdgeSet2D Q₁ ∧ wRay Q₁ z = 0))) :
    (∀ P : List (ℝ × ℝ), IsSimplePoly2D P →
      IsSimplePoly2D (revKeepHead P) ∧
      polyEdgeSet2D (revKeepHead P) = polyEdgeSet2D P ∧
      (∀ x : ℝ × ℝ, wRay (revKeepHead P) x = - wRay P x)) ∧
    (∀ P : List (ℝ × ℝ), IsSimplePoly2D P →
      (∃ x₀ ∉ polyEdgeSet2D P, wRay P x₀ = 1) →
      0 < shoelace2D P) :=
by
  have hGetEq : ∀ (Q : List (ℝ × ℝ)) {m₁ m₂ : ℕ} (h₁ : m₁ < Q.length) (h₂ : m₂ < Q.length),
      m₁ = m₂ → Q[m₁]'h₁ = Q[m₂]'h₂ :=
    fun _ {_ _} _ _ hEq => by subst hEq; rfl

  have hConj1 : ∀ P : List (ℝ × ℝ), IsSimplePoly2D P →
      IsSimplePoly2D (revKeepHead P) ∧
      polyEdgeSet2D (revKeepHead P) = polyEdgeSet2D P ∧
      (∀ x : ℝ × ℝ, wRay (revKeepHead P) x = - wRay P x) := by
    intro P hSimp
    have hL3 : 3 ≤ P.length := hSimp.1
    have hL0 : 0 < P.length := by omega
    have hLenR : (revKeepHead P).length = P.length := by cases P <;> simp [revKeepHead]
    have hModR : ∀ m : ℕ, m % (revKeepHead P).length = m % P.length :=
      fun m => congrArg (m % ·) hLenR
    have hGet0 : ∀ h0 : 0 < (revKeepHead P).length, (revKeepHead P)[0]'h0 = P[0]'hL0 := by
      intro h0
      cases P with
      | nil => simp [revKeepHead] at h0
      | cons x₀ xs => rfl
    have hGetPos : ∀ (k : ℕ) (hk : k < (revKeepHead P).length) (hk_pos : 0 < k),
        (revKeepHead P)[k]'hk =
          P[P.length - k]'(by have hk' := Nat.lt_of_lt_of_eq hk hLenR; omega) := by
      intro k hk hk_pos
      cases P with
      | nil => simp [revKeepHead] at hk
      | cons x₀ xs =>
        cases k with
        | zero => omega
        | succ r =>
          have hr_rev : r < xs.reverse.length := by simpa [revKeepHead] using hk
          have hr_xs : r < xs.length := by simpa using hr_rev
          have hLhs : (revKeepHead (x₀ :: xs))[r + 1]'hk = xs[xs.length - 1 - r]'(by omega) := by
            change xs.reverse[r]'hr_rev = xs[xs.length - 1 - r]'(by omega)
            exact List.getElem_reverse hr_rev
          have hIdx : (x₀ :: xs).length - (r + 1) = (xs.length - 1 - r) + 1 := by
            simp only [List.length_cons]; omega
          have hRhs : (x₀ :: xs)[(x₀ :: xs).length - (r + 1)]'(by simp only [List.length_cons]; omega) =
              xs[xs.length - 1 - r]'(by omega) := by
            simp only [hIdx, List.getElem_cons_succ]
          exact hLhs.trans hRhs.symm
    let e_rev : Fin (revKeepHead P).length ≃ Fin P.length := {
      toFun := fun i => ⟨P.length - 1 - i.val, by have := Nat.lt_of_lt_of_eq i.isLt hLenR; omega⟩
      invFun := fun k => ⟨P.length - 1 - k.val, by have := k.isLt; rw [hLenR]; omega⟩
      left_inv := fun i => Fin.ext (by have := Nat.lt_of_lt_of_eq i.isLt hLenR; dsimp only; omega)
      right_inv := fun k => Fin.ext (by have := k.isLt; dsimp only; omega)
    }
    have he_val : ∀ i : Fin (revKeepHead P).length, (e_rev i).val = P.length - 1 - i.val :=
      fun _ => rfl
    have hRevEnd1 : ∀ i : Fin (revKeepHead P).length,
        (revKeepHead P)[i.val]'i.isLt = P[((e_rev i).val + 1) % P.length]'(Nat.mod_lt _ hL0) := by
      intro i
      have hiL : i.val < P.length := Nat.lt_of_lt_of_eq i.isLt hLenR
      by_cases hi0 : i.val = 0
      · have h0R : 0 < (revKeepHead P).length := by omega
        have hLhs : (revKeepHead P)[i.val]'i.isLt = P[0]'hL0 :=
          (hGetEq (revKeepHead P) i.isLt h0R hi0).trans (hGet0 h0R)
        have hSum : (e_rev i).val + 1 = P.length := by rw [he_val]; omega
        have hMod : ((e_rev i).val + 1) % P.length = 0 := by rw [hSum, Nat.mod_self]
        exact hLhs.trans (hGetEq P hL0 (Nat.mod_lt _ hL0) hMod.symm)
      · have hi_pos : 0 < i.val := by omega
        have hLhs : (revKeepHead P)[i.val]'i.isLt = P[P.length - i.val]'(by omega) :=
          hGetPos i.val i.isLt hi_pos
        have hSum : (e_rev i).val + 1 = P.length - i.val := by rw [he_val]; omega
        have hMod : ((e_rev i).val + 1) % P.length = P.length - i.val := by
          rw [hSum]
          exact Nat.mod_eq_of_lt (by omega)
        exact hLhs.trans (hGetEq P (by omega) (Nat.mod_lt _ hL0) hMod.symm)
    have hRevEnd2 : ∀ i : Fin (revKeepHead P).length,
        (revKeepHead P)[(i.val + 1) % (revKeepHead P).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          P[(e_rev i).val]'(e_rev i).isLt := by
      intro i
      have hiL : i.val < P.length := Nat.lt_of_lt_of_eq i.isLt hLenR
      have h0R : 0 < (revKeepHead P).length := Nat.zero_lt_of_lt i.isLt
      by_cases hi1 : i.val + 1 < P.length
      · have hMod : (i.val + 1) % (revKeepHead P).length = i.val + 1 := by
          rw [hModR]
          exact Nat.mod_eq_of_lt hi1
        have hi1R : i.val + 1 < (revKeepHead P).length := by omega
        have hLhs : (revKeepHead P)[(i.val + 1) % (revKeepHead P).length]'(Nat.mod_lt _ h0R) =
            (revKeepHead P)[i.val + 1]'hi1R :=
          hGetEq (revKeepHead P) _ hi1R hMod
        have hPos := hGetPos (i.val + 1) hi1R (by omega)
        have hIdx : P.length - (i.val + 1) = (e_rev i).val := by rw [he_val]; omega
        exact (hLhs.trans hPos).trans (hGetEq P _ (e_rev i).isLt hIdx)
      · have hi_eq : i.val + 1 = P.length := by omega
        have hMod : (i.val + 1) % (revKeepHead P).length = 0 := by
          rw [hModR, hi_eq, Nat.mod_self]
        have hLhs : (revKeepHead P)[(i.val + 1) % (revKeepHead P).length]'(Nat.mod_lt _ h0R) = P[0]'hL0 :=
          (hGetEq (revKeepHead P) _ h0R hMod).trans (hGet0 h0R)
        have hIdx : (0 : ℕ) = (e_rev i).val := by rw [he_val]; omega
        exact hLhs.trans (hGetEq P hL0 (e_rev i).isLt hIdx)
    have hRevSeg : ∀ i : Fin (revKeepHead P).length,
        segment ℝ ((revKeepHead P)[i.val]'i.isLt)
          ((revKeepHead P)[(i.val + 1) % (revKeepHead P).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ (P[(e_rev i).val]'(e_rev i).isLt)
          (P[((e_rev i).val + 1) % P.length]'(Nat.mod_lt _ hL0)) := by
      intro i
      rw [hRevEnd1 i, hRevEnd2 i, segment_symm ℝ]
    have hNextSwap : ∀ {a b : ℕ}, a < P.length → b < P.length →
        (P.length - 1 - a + 1) % P.length = P.length - 1 - b → (b + 1) % P.length = a := by
      intro a b ha hb hEq
      by_cases ha0 : a = 0
      · have hSum : P.length - 1 - a + 1 = P.length := by omega
        rw [hSum, Nat.mod_self] at hEq
        have hb1 : b + 1 = P.length := by omega
        rw [hb1, Nat.mod_self]
        omega
      · have hSum : P.length - 1 - a + 1 = P.length - a := by omega
        rw [hSum, Nat.mod_eq_of_lt (by omega : P.length - a < P.length)] at hEq
        have hb1 : b + 1 = a := by omega
        rw [hb1, Nat.mod_eq_of_lt ha]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨by rw [hLenR]; exact hL3, ?_, ?_, ?_⟩
      · intro i
        rw [hRevEnd1 i, hRevEnd2 i]
        exact (hSimp.2.1 (e_rev i)).symm
      · intro i
        have h0R : 0 < (revKeepHead P).length := Nat.zero_lt_of_lt i.isLt
        let i₁ : Fin (revKeepHead P).length := ⟨(i.val + 1) % (revKeepHead P).length, Nat.mod_lt _ h0R⟩
        have hi₁_val : i₁.val = (i.val + 1) % (revKeepHead P).length := rfl
        have hi₁_next : (i₁.val + 1) % (revKeepHead P).length = (i.val + 2) % (revKeepHead P).length := by
          rw [hi₁_val]
          exact Nat.mod_add_mod (i.val + 1) (revKeepHead P).length 1
        have hSeg2 : segment ℝ ((revKeepHead P)[(i.val + 1) % (revKeepHead P).length]'(Nat.mod_lt _ h0R))
            ((revKeepHead P)[(i.val + 2) % (revKeepHead P).length]'(Nat.mod_lt _ h0R)) =
            segment ℝ ((revKeepHead P)[i₁.val]'i₁.isLt)
              ((revKeepHead P)[(i₁.val + 1) % (revKeepHead P).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt))) := by
          rw [hGetEq (revKeepHead P) (Nat.mod_lt _ h0R) (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) hi₁_next.symm]
        let k₀ : Fin P.length := e_rev i₁
        have hk₀_next : (k₀.val + 1) % P.length = (e_rev i).val := by
          have hiL : i.val < P.length := Nat.lt_of_lt_of_eq i.isLt hLenR
          have hk₀_val : k₀.val = P.length - 1 - (i.val + 1) % P.length := by
            change (e_rev i₁).val = _
            rw [he_val i₁, hi₁_val, hModR]
          rw [hk₀_val, he_val i]
          by_cases hi1 : i.val + 1 < P.length
          · rw [Nat.mod_eq_of_lt hi1]
            have h1 : P.length - 1 - (i.val + 1) + 1 = P.length - 1 - i.val := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          · have hi_eq : i.val + 1 = P.length := by omega
            rw [hi_eq, Nat.mod_self]
            have h1 : P.length - 1 - 0 + 1 = P.length := by omega
            rw [h1, Nat.mod_self]
            omega
        have hk₀_next2 : (k₀.val + 2) % P.length = ((e_rev i).val + 1) % P.length := by
          calc (k₀.val + 2) % P.length = ((k₀.val + 1) + 1) % P.length := rfl
            _ = ((k₀.val + 1) % P.length + 1) % P.length := (Nat.mod_add_mod (k₀.val + 1) P.length 1).symm
            _ = ((e_rev i).val + 1) % P.length := by rw [hk₀_next]
        have hSeg_i : segment ℝ (P[(e_rev i).val]'(e_rev i).isLt)
            (P[((e_rev i).val + 1) % P.length]'(Nat.mod_lt _ hL0)) =
            segment ℝ (P[(k₀.val + 1) % P.length]'(Nat.mod_lt _ hL0))
              (P[(k₀.val + 2) % P.length]'(Nat.mod_lt _ hL0)) := by
          rw [hGetEq P (e_rev i).isLt (Nat.mod_lt _ hL0) hk₀_next.symm,
              hGetEq P (Nat.mod_lt _ hL0) (Nat.mod_lt _ hL0) hk₀_next2.symm]
        rw [hSeg2, hRevSeg i, hRevSeg i₁, hSeg_i, Set.inter_comm]
        refine Set.Subset.trans (hSimp.2.2.1 k₀) ?_
        rw [hRevEnd2 i, hGetEq P (Nat.mod_lt _ hL0) (e_rev i).isLt hk₀_next]
      · intro i j hij hij1 hji1
        have hiL : i.val < P.length := Nat.lt_of_lt_of_eq i.isLt hLenR
        have hjL : j.val < P.length := Nat.lt_of_lt_of_eq j.isLt hLenR
        rw [hRevSeg i, hRevSeg j]
        refine hSimp.2.2.2 (e_rev i) (e_rev j) ?_ ?_ ?_
        · rw [he_val, he_val]
          omega
        · intro hEq
          rw [he_val, he_val] at hEq
          have hSwap := hNextSwap hiL hjL hEq
          rw [← hModR] at hSwap
          exact hji1 hSwap
        · intro hEq
          rw [he_val, he_val] at hEq
          have hSwap := hNextSwap hjL hiL hEq
          rw [← hModR] at hSwap
          exact hij1 hSwap
    · ext z
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e_rev i, (hRevSeg i) ▸ hi⟩
      · rintro ⟨k, hk⟩
        refine ⟨e_rev.symm k, ?_⟩
        rw [hRevSeg (e_rev.symm k), e_rev.apply_symm_apply k]
        exact hk
    · intro x
      simp only [wRay, ← Fin.sum_univ_def]
      have hSumNeg : (∑ i : Fin (revKeepHead P).length,
          edgeCrossInt ((revKeepHead P)[i.val]'i.isLt)
            ((revKeepHead P)[(i.val + 1) % (revKeepHead P).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x) =
          ∑ i : Fin (revKeepHead P).length,
            - edgeCrossInt (P[(e_rev i).val]'(e_rev i).isLt)
                (P[((e_rev i).val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e_rev i).isLt))) x := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hRevEnd1 i, hRevEnd2 i, hWind.1]
      rw [hSumNeg, Finset.sum_neg_distrib]
      congr 1
      exact Equiv.sum_comp e_rev (fun k : Fin P.length =>
        edgeCrossInt (P[k.val]'k.isLt)
          (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) x)

  have hRotInv : ∀ (Q : List (ℝ × ℝ)) (u : ℕ), 3 ≤ Q.length → u < Q.length →
      (rotList2D Q u).length = Q.length ∧
      polyEdgeSet2D (rotList2D Q u) = polyEdgeSet2D Q ∧
      (∀ x : ℝ × ℝ, wRay (rotList2D Q u) x = wRay Q x) ∧
      shoelace2D (rotList2D Q u) = shoelace2D Q := by
    intro Q u hQ3 hu
    have hM0 : 0 < Q.length := by omega
    have hLen' : (rotList2D Q u).length = Q.length := by
      simp only [rotList2D, List.length_append, List.length_drop, List.length_take]
      omega
    have hMod' : ∀ m : ℕ, m % (rotList2D Q u).length = m % Q.length :=
      fun m => congrArg (m % ·) hLen'
    have hGet' : ∀ (i : ℕ) (hi' : i < (rotList2D Q u).length),
        (rotList2D Q u)[i]'hi' = Q[(u + i) % Q.length]'(Nat.mod_lt _ hM0) := by
      intro i hi'
      have hiM : i < Q.length := Nat.lt_of_lt_of_eq hi' hLen'
      have hi_app : i < (Q.drop u ++ Q.take u).length := hi'
      change (Q.drop u ++ Q.take u)[i]'hi_app = Q[(u + i) % Q.length]'(Nat.mod_lt _ hM0)
      rw [List.getElem_append]
      split_ifs with hlt
      · rw [List.getElem_drop]
        have hlt' : i < Q.length - u := by simpa [List.length_drop] using hlt
        have hModEq : u + i = (u + i) % Q.length := (Nat.mod_eq_of_lt (by omega)).symm
        exact hGetEq Q _ _ hModEq
      · rw [List.getElem_take]
        have hge' : ¬ (i < Q.length - u) := by simpa [List.length_drop] using hlt
        have hDropLen : (Q.drop u).length = Q.length - u := List.length_drop
        have hModEq : i - (Q.drop u).length = (u + i) % Q.length := by
          rw [hDropLen]
          have hSum : u + i = Q.length + (i - (Q.length - u)) := by omega
          rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        exact hGetEq Q _ _ hModEq
    let σ : Fin (rotList2D Q u).length ≃ Fin Q.length := {
      toFun := fun i => ⟨(u + i.val) % Q.length, Nat.mod_lt _ hM0⟩
      invFun := fun j => ⟨(j.val + (Q.length - u)) % Q.length, by rw [hLen']; exact Nat.mod_lt _ hM0⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp only
        have hiM : i.val < Q.length := Nat.lt_of_lt_of_eq i.isLt hLen'
        rw [Nat.mod_add_mod]
        have hSum : u + i.val + (Q.length - u) = Q.length + i.val := by omega
        rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt hiM]
      right_inv := fun j => by
        apply Fin.ext
        dsimp only
        have hjM : j.val < Q.length := j.isLt
        rw [Nat.add_mod_mod]
        have hSum : u + (j.val + (Q.length - u)) = Q.length + j.val := by omega
        rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt hjM]
    }
    have hσ_val : ∀ i : Fin (rotList2D Q u).length, (σ i).val = (u + i.val) % Q.length :=
      fun _ => rfl
    have hEnd1 : ∀ i : Fin (rotList2D Q u).length,
        (rotList2D Q u)[i.val]'i.isLt = Q[(σ i).val]'(σ i).isLt :=
      fun i => hGet' i.val i.isLt
    have hEnd2 : ∀ i : Fin (rotList2D Q u).length,
        (rotList2D Q u)[(i.val + 1) % (rotList2D Q u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Q[((σ i).val + 1) % Q.length]'(Nat.mod_lt _ hM0) := by
      intro i
      rw [hGet' ((i.val + 1) % (rotList2D Q u).length) _]
      apply hGetEq Q
      rw [hσ_val, hMod', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    refine ⟨hLen', ?_, ?_, ?_⟩
    · ext z
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨σ i, ?_⟩
        rwa [← hEnd1 i, ← hEnd2 i]
      · rintro ⟨j, hj⟩
        refine ⟨σ.symm j, ?_⟩
        rw [hEnd1 (σ.symm j), hEnd2 (σ.symm j), σ.apply_symm_apply j]
        exact hj
    · intro x
      simp only [wRay, ← Fin.sum_univ_def]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hEnd1 i, hEnd2 i]
    · simp only [shoelace2D, ← Fin.sum_univ_def]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hEnd1 i, hEnd2 i]

  have hChordShoe : ∀ (Q' : List (ℝ × ℝ)) (d : ℕ),
      2 ≤ d → d + 2 ≤ Q'.length →
      (chordPolyLeft Q' d).length = d + 1 ∧
      (chordPolyRight Q' d).length = Q'.length - d + 1 ∧
      shoelace2D Q' = shoelace2D (chordPolyLeft Q' d) + shoelace2D (chordPolyRight Q' d) := by
    intro Q' d hd2 hd2M
    cases Q' with
    | nil => simp at hd2M
    | cons q₀ qs =>
      have h0 : 0 < (q₀ :: qs).length := by simp
      have hd : d < (q₀ :: qs).length := by omega
      have hK2 : 2 ≤ (q₀ :: qs).length - d := by omega
      have hdK : d + ((q₀ :: qs).length - d) = (q₀ :: qs).length := by omega
      let q_d := (q₀ :: qs)[d]'hd
      have hLen₁ : (chordPolyLeft (q₀ :: qs) d).length = d + 1 := by
        simp only [chordPolyLeft, List.length_take]
        omega
      have hMod₁ : ∀ m : ℕ, m % (chordPolyLeft (q₀ :: qs) d).length = m % (d + 1) :=
        fun m => congrArg (m % ·) hLen₁
      have hGet₁ : ∀ (k : ℕ) (hk : k < (chordPolyLeft (q₀ :: qs) d).length),
          (chordPolyLeft (q₀ :: qs) d)[k]'hk =
            (q₀ :: qs)[k]'(by have := Nat.lt_of_lt_of_eq hk hLen₁; omega) :=
        fun _ _ => List.getElem_take
      have hLen₂ : (chordPolyRight (q₀ :: qs) d).length = ((q₀ :: qs).length - d) + 1 := by
        simp only [chordPolyRight, List.length_cons, List.length_drop]
      have hMod₂ : ∀ m : ℕ, m % (chordPolyRight (q₀ :: qs) d).length =
          m % (((q₀ :: qs).length - d) + 1) :=
        fun m => congrArg (m % ·) hLen₂
      have hGet₂_zero : ∀ h0₂ : 0 < (chordPolyRight (q₀ :: qs) d).length,
          (chordPolyRight (q₀ :: qs) d)[0]'h0₂ = q₀ := fun _ => rfl
      have hGet₂_succ : ∀ (m : ℕ) (hm : m + 1 < (chordPolyRight (q₀ :: qs) d).length),
          (chordPolyRight (q₀ :: qs) d)[m + 1]'hm =
            (q₀ :: qs)[d + m]'(by have := Nat.lt_of_lt_of_eq hm hLen₂; omega) := by
        intro m hm
        have hm' : m + 1 < (q₀ :: (q₀ :: qs).drop d).length := hm
        change (q₀ :: (q₀ :: qs).drop d)[m + 1]'hm' =
          (q₀ :: qs)[d + m]'(by have := Nat.lt_of_lt_of_eq hm hLen₂; omega)
        rw [List.getElem_cons_succ, List.getElem_drop]
      refine ⟨hLen₁, hLen₂, ?_⟩
      let termM : ℕ → ℝ := fun k =>
        if hk : k < (q₀ :: qs).length then
          det2D ((q₀ :: qs)[k]'hk) ((q₀ :: qs)[(k + 1) % (q₀ :: qs).length]'(Nat.mod_lt _ h0))
        else 0
      have hShoe₁ : shoelace2D (chordPolyLeft (q₀ :: qs) d) =
          (∑ i : Fin d, termM i.val) + det2D q_d q₀ := by
        simp only [shoelace2D, ← Fin.sum_univ_def]
        rw [← Equiv.sum_comp (finCongr hLen₁.symm), Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi_d : i.val < d := i.isLt
          have hi_M : i.val < (q₀ :: qs).length := by omega
          simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc, termM, hi_M, ↓reduceDIte]
          have hModEq1 : (i.val + 1) % (chordPolyLeft (q₀ :: qs) d).length = i.val + 1 := by
            rw [hMod₁]
            exact Nat.mod_eq_of_lt (by omega)
          have hModEqM : (i.val + 1) % (q₀ :: qs).length = i.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have h1 : (chordPolyLeft (q₀ :: qs) d)[i.val]'(by rw [hLen₁]; omega) =
              (q₀ :: qs)[i.val]'hi_M := hGet₁ i.val _
          have h2 : (chordPolyLeft (q₀ :: qs) d)[(i.val + 1) % (chordPolyLeft (q₀ :: qs) d).length]'(Nat.mod_lt _ (by rw [hLen₁]; omega)) =
              (q₀ :: qs)[(i.val + 1) % (q₀ :: qs).length]'(Nat.mod_lt _ h0) := by
            have hA := hGetEq (chordPolyLeft (q₀ :: qs) d)
              (Nat.mod_lt _ (by rw [hLen₁]; omega)) (by rw [hLen₁]; omega) hModEq1
            have hB := hGet₁ (i.val + 1) (by rw [hLen₁]; omega)
            have hC := hGetEq (q₀ :: qs) (by omega) (Nat.mod_lt _ h0) hModEqM.symm
            exact (hA.trans hB).trans hC
          rw [h1, h2]
        · simp only [finCongr_apply, Fin.val_cast, Fin.val_last]
          have hModLast : (d + 1) % (chordPolyLeft (q₀ :: qs) d).length = 0 := by
            rw [hMod₁, Nat.mod_self]
          have h1 : (chordPolyLeft (q₀ :: qs) d)[d]'(by rw [hLen₁]; omega) = q_d := hGet₁ d _
          have h2 : (chordPolyLeft (q₀ :: qs) d)[(d + 1) % (chordPolyLeft (q₀ :: qs) d).length]'(Nat.mod_lt _ (by rw [hLen₁]; omega)) = q₀ := by
            have hA := hGetEq (chordPolyLeft (q₀ :: qs) d)
              (Nat.mod_lt _ (by rw [hLen₁]; omega)) (by rw [hLen₁]; omega) hModLast
            have hB := hGet₁ 0 (by rw [hLen₁]; omega)
            exact hA.trans hB
          rw [h1, h2]
      have hShoe₂ : shoelace2D (chordPolyRight (q₀ :: qs) d) =
          det2D q₀ q_d + ∑ m : Fin ((q₀ :: qs).length - d), termM (d + m.val) := by
        simp only [shoelace2D, ← Fin.sum_univ_def]
        rw [← Equiv.sum_comp (finCongr hLen₂.symm), Fin.sum_univ_succ]
        congr 1
        · simp only [finCongr_apply, Fin.val_cast, Fin.val_zero]
          have hMod0 : (0 + 1) % (chordPolyRight (q₀ :: qs) d).length = 1 := by
            rw [hMod₂]
            exact Nat.mod_eq_of_lt (by omega)
          have h1 : (chordPolyRight (q₀ :: qs) d)[0]'(by rw [hLen₂]; omega) = q₀ := hGet₂_zero _
          have h2 : (chordPolyRight (q₀ :: qs) d)[(0 + 1) % (chordPolyRight (q₀ :: qs) d).length]'(Nat.mod_lt _ (by rw [hLen₂]; omega)) = q_d := by
            have hA := hGetEq (chordPolyRight (q₀ :: qs) d)
              (Nat.mod_lt _ (by rw [hLen₂]; omega)) (by rw [hLen₂]; omega) hMod0
            have hB := hGet₂_succ 0 (by rw [hLen₂]; omega)
            have hC := hGetEq (q₀ :: qs) (by omega) hd (Nat.add_zero d)
            exact (hA.trans hB).trans hC
          rw [h1, h2]
        · refine Finset.sum_congr rfl (fun m _ => ?_)
          have hm_K : m.val < (q₀ :: qs).length - d := m.isLt
          have hdm_M : d + m.val < (q₀ :: qs).length := by omega
          simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, termM, hdm_M, ↓reduceDIte]
          have h1 : (chordPolyRight (q₀ :: qs) d)[m.val + 1]'(by rw [hLen₂]; omega) =
              (q₀ :: qs)[d + m.val]'hdm_M :=
            hGet₂_succ m.val _
          have h2 : (chordPolyRight (q₀ :: qs) d)[(m.val + 1 + 1) % (chordPolyRight (q₀ :: qs) d).length]'(Nat.mod_lt _ (by rw [hLen₂]; omega)) =
              (q₀ :: qs)[(d + m.val + 1) % (q₀ :: qs).length]'(Nat.mod_lt _ h0) := by
            by_cases hm1 : m.val + 1 < (q₀ :: qs).length - d
            · have hMod2 : (m.val + 1 + 1) % (chordPolyRight (q₀ :: qs) d).length = (m.val + 1) + 1 := by
                rw [hMod₂]
                exact Nat.mod_eq_of_lt (by omega)
              have hModM : (d + m.val + 1) % (q₀ :: qs).length = d + (m.val + 1) := by
                have hEq : d + m.val + 1 = d + (m.val + 1) := by omega
                rw [hEq]
                exact Nat.mod_eq_of_lt (by omega)
              have hA := hGetEq (chordPolyRight (q₀ :: qs) d)
                (Nat.mod_lt _ (by rw [hLen₂]; omega)) (by rw [hLen₂]; omega) hMod2
              have hB := hGet₂_succ (m.val + 1) (by rw [hLen₂]; omega)
              have hC := hGetEq (q₀ :: qs) (by omega) (Nat.mod_lt _ h0) hModM.symm
              exact (hA.trans hB).trans hC
            · have hm_eq : m.val + 1 = (q₀ :: qs).length - d := by omega
              have hMod2 : (m.val + 1 + 1) % (chordPolyRight (q₀ :: qs) d).length = 0 := by
                rw [hMod₂, show m.val + 1 + 1 = ((q₀ :: qs).length - d) + 1 by omega, Nat.mod_self]
              have hModM : (d + m.val + 1) % (q₀ :: qs).length = 0 := by
                rw [show d + m.val + 1 = (q₀ :: qs).length by omega, Nat.mod_self]
              have hA := hGetEq (chordPolyRight (q₀ :: qs) d)
                (Nat.mod_lt _ (by rw [hLen₂]; omega)) (by rw [hLen₂]; omega) hMod2
              have hB := hGet₂_zero (by rw [hLen₂]; omega)
              have hC := hGetEq (q₀ :: qs) h0 (Nat.mod_lt _ h0) hModM.symm
              exact (hA.trans hB).trans hC
          rw [h1, h2]
      have hShoe' : shoelace2D (q₀ :: qs) =
          (∑ i : Fin d, termM i.val) + (∑ m : Fin ((q₀ :: qs).length - d), termM (d + m.val)) := by
        simp only [shoelace2D, ← Fin.sum_univ_def]
        rw [← Equiv.sum_comp (finCongr hdK), Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi_M : i.val < (q₀ :: qs).length := by have := i.isLt; omega
          simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, termM, hi_M, ↓reduceDIte]
        · refine Finset.sum_congr rfl (fun m _ => ?_)
          have hdm_M : d + m.val < (q₀ :: qs).length := by have := m.isLt; omega
          simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, termM, hdm_M, ↓reduceDIte]
      have hCancel : det2D q_d q₀ + det2D q₀ q_d = 0 := by
        unfold det2D
        ring
      linarith [hShoe₁, hShoe₂, hShoe', hCancel]

  have hTriZero : ∀ (a b c u v w : ℝ × ℝ),
      det2D (b - a) (c - a) = 0 →
      (u = a ∨ u = b ∨ u = c) →
      (v = a ∨ v = b ∨ v = c) →
      (w = a ∨ w = b ∨ w = c) →
      det2D (v - u) (w - u) = 0 := by
    intro a b c u v w h0 hu hv hw
    simp only [det2D, Prod.fst_sub, Prod.snd_sub] at h0 ⊢
    rcases hu with rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;>
      linarith

  have hSignedShoe : ∀ n : ℕ, ∀ (P : List (ℝ × ℝ)) (ε : ℤ),
      P.length = n → IsSimplePoly2D P → (ε = 1 ∨ ε = -1) →
      (∃ x₀ ∉ polyEdgeSet2D P, wRay P x₀ = ε) →
      0 < (ε : ℝ) * shoelace2D P := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P ε hn hSimp hε ⟨x₀, hx₀_out, hx₀_w⟩
      have hn3 : 3 ≤ n := hn ▸ hSimp.1
      obtain ⟨ε_P, tris_P, hTP⟩ := hTri P hSimp
      have hεP_eq : ε_P = ε := by
        have hw_cases := (hTP.2.2.2.2.1 x₀ hx₀_out).2
        rw [hx₀_w] at hw_cases
        rcases hε with rfl | rfl <;> rcases hw_cases with h0 | hEq <;> omega
      have hOffW : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P → wRay P x = 0 ∨ wRay P x = ε := by
        intro x hx
        rw [← hεP_eq]
        exact (hTP.2.2.2.2.1 x hx).2
      by_cases hn_eq3 : n = 3
      · have hP3 : P.length = 3 := hn.trans hn_eq3
        rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d_extra, rest⟩⟩⟩⟩
        · simp at hP3
        · simp at hP3
        · simp at hP3
        · have hShoe3 : shoelace2D [a, b, c] = det2D (b - a) (c - a) := by
            unfold shoelace2D det2D
            simp [List.finRange_succ]
            ring
          have hEdges3 : polyEdgeSet2D [a, b, c] = triEdges2D (a, b, c) := by
            ext z
            simp only [polyEdgeSet2D, triEdges2D, Set.mem_iUnion, Set.mem_union]
            constructor
            · rintro ⟨i, hi⟩
              fin_cases i
              · exact Or.inl (Or.inl (by simpa using hi))
              · exact Or.inl (Or.inr (by simpa using hi))
              · exact Or.inr (by simpa using hi)
            · rintro ((h01 | h12) | h20)
              · exact ⟨⟨0, by simp⟩, by simpa using h01⟩
              · exact ⟨⟨1, by simp⟩, by simpa using h12⟩
              · exact ⟨⟨2, by simp⟩, by simpa using h20⟩
          have hDetNe : det2D (b - a) (c - a) ≠ 0 := by
            intro h0
            have ha_edge : a ∈ polyEdgeSet2D [a, b, c] := by
              rw [hEdges3]
              exact Or.inl (Or.inl (left_mem_segment ℝ a b))
            have ha_D : a ∈ ⋃ t ∈ tris_P, triHull2D t := hTP.2.2.2.1 ha_edge
            simp only [Set.mem_iUnion] at ha_D
            rcases ha_D with ⟨t, ht_mem, _⟩
            obtain ⟨ht1, ht2, ht3, ht_pos⟩ := hTP.2.1 t ht_mem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1 ht2 ht3
            have hZero := hTriZero a b c t.1 t.2.1 t.2.2 h0 ht1 ht2 ht3
            rw [hZero, mul_zero] at ht_pos
            exact lt_irrefl 0 ht_pos
          let ε₀ : ℤ := if 0 < det2D (b - a) (c - a) then 1 else -1
          have hε₀_cases : ε₀ = 1 ∨ ε₀ = -1 := by
            dsimp only [ε₀]
            split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
          have hε₀_det : 0 < (ε₀ : ℝ) * det2D (b - a) (c - a) := by
            dsimp only [ε₀]
            split_ifs with hpos
            · simpa using hpos
            · have hlt : det2D (b - a) (c - a) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hDetNe
              push_cast
              linarith
          obtain ⟨hOut, hIn, _⟩ := hWind.2.2.2.2.1 a b c ε₀ hε₀_cases hε₀_det
          have hx₀_hull : x₀ ∈ triHull2D (a, b, c) := by
            by_contra hx₀_not_hull
            have hw0 : wRay [a, b, c] x₀ = 0 := hOut x₀ hx₀_not_hull
            rw [hx₀_w] at hw0
            rcases hε with rfl | rfl <;> norm_num at hw0
          have hx₀_int : x₀ ∈ triInt2D (a, b, c) :=
            ⟨hx₀_hull, fun h_ed => hx₀_out (hEdges3.symm ▸ h_ed)⟩
          have hw_eq : wRay [a, b, c] x₀ = ε₀ := hIn x₀ hx₀_int
          have hε_eq : ε = ε₀ := hx₀_w.symm.trans hw_eq
          rw [hShoe3, hε_eq]
          exact hε₀_det
        · simp at hP3
      · have hn4 : 4 ≤ P.length := by omega
        obtain ⟨u, d, ε', hu, hd2, hd2P, hε', hSimp', hSimp₁, hSimp₂, hSplitProps⟩ :=
          hChordSplit P hSimp hn4
        obtain ⟨hLen', hEdgeRot, hwRot, hShoeRot⟩ := hRotInv P u hSimp.1 hu
        have h0' : 0 < (rotList2D P u).length := by omega
        have hd' : d < (rotList2D P u).length := by omega
        obtain ⟨hDisjOpen, hChordW, hEx₁, hEx₂, _, _⟩ := hSplitProps h0' hd'
        let q₀ := (rotList2D P u)[0]'h0'
        let q_d := (rotList2D P u)[d]'hd'
        let p_mid : ℝ × ℝ := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q_d
        have hp_mid : p_mid ∈ openSegment ℝ q₀ q_d := by
          rw [openSegment_eq_image₂ ℝ q₀ q_d]
          exact ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
        have hp_mid_out' : p_mid ∉ polyEdgeSet2D (rotList2D P u) :=
          Set.disjoint_left.mp hDisjOpen hp_mid
        have hp_mid_outP : p_mid ∉ polyEdgeSet2D P := by
          rwa [← hEdgeRot]
        have hw_mid_ε' : wRay P p_mid = ε' := by
          rw [← hwRot p_mid]
          exact hChordW p_mid hp_mid
        have hε'_eq : ε' = ε := by
          have hw_cases := hOffW p_mid hp_mid_outP
          rw [hw_mid_ε'] at hw_cases
          rcases hε' with rfl | rfl <;> rcases hw_cases with h0 | hEq <;> omega
        obtain ⟨hLen₁, hLen₂, hShoeAdd⟩ := hChordShoe (rotList2D P u) d hd2 (by omega)
        have hEx₁_ε : ∃ x₁ ∉ polyEdgeSet2D (chordPolyLeft (rotList2D P u) d),
            wRay (chordPolyLeft (rotList2D P u) d) x₁ = ε := hε'_eq ▸ hEx₁
        have hEx₂_ε : ∃ x₂ ∉ polyEdgeSet2D (chordPolyRight (rotList2D P u) d),
            wRay (chordPolyRight (rotList2D P u) d) x₂ = ε := hε'_eq ▸ hEx₂
        have hPos₁ : 0 < (ε : ℝ) * shoelace2D (chordPolyLeft (rotList2D P u) d) :=
          ih (d + 1) (by omega) (chordPolyLeft (rotList2D P u) d) ε hLen₁ hSimp₁ hε hEx₁_ε
        have hPos₂ : 0 < (ε : ℝ) * shoelace2D (chordPolyRight (rotList2D P u) d) :=
          ih ((rotList2D P u).length - d + 1) (by omega) (chordPolyRight (rotList2D P u) d)
            ε hLen₂ hSimp₂ hε hEx₂_ε
        have hEqShoe : (ε : ℝ) * shoelace2D P =
            (ε : ℝ) * shoelace2D (chordPolyLeft (rotList2D P u) d) +
            (ε : ℝ) * shoelace2D (chordPolyRight (rotList2D P u) d) := by
          rw [← hShoeRot, hShoeAdd, mul_add]
        linarith

  refine ⟨hConj1, ?_⟩
  intro P hSimp hEx
  have hPos := hSignedShoe P.length P 1 rfl hSimp (Or.inl rfl) hEx
  simpa using hPos


theorem punctured_pinch_innermost_poly_selection (hWind : WindingEngineSpec)
    (hParab : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris ∧
        (ε = 1 →
          ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
            ParabolaHomeoData Q tris uTris Φ))
    (q₀ : ℝ × ℝ) (M : ℕ) (hM : 0 < M)
    (P : Fin M → List (ℝ × ℝ))
    (hSimp : ∀ i : Fin M, IsSimplePoly2D (P i))
    (hPosW : ∀ i : Fin M, ∃ x₀ ∉ polyEdgeSet2D (P i), wRay (P i) x₀ = 1)
    (hPinch : ∀ i : Fin M,
      ((P i)[0]? = some q₀ ∧ ∀ k : Fin (P i).length, 0 < k.val → (P i)[k.val]'k.isLt ≠ q₀) ∨
      q₀ ∉ polyEdgeSet2D (P i))
    (hDisj : ∀ i j : Fin M, i ≠ j → polyEdgeSet2D (P i) ∩ polyEdgeSet2D (P j) ⊆ {q₀}) :
    ∃ i_min : Fin M, ∀ j : Fin M, ∀ x ∈ polyEdgeSet2D (P j),
      x ∉ polyEdgeSet2D (P i_min) → wRay (P i_min) x ≠ 1 :=
by
  classical
  let polyPosInt : List (ℝ × ℝ) → Set (ℝ × ℝ) :=
    fun Q => {x : ℝ × ℝ | x ∉ polyEdgeSet2D Q ∧ wRay Q x = 1}
  let polyPosDisk : List (ℝ × ℝ) → Set (ℝ × ℝ) :=
    fun Q => polyEdgeSet2D Q ∪ polyPosInt Q

  
  have hBallStep : ∀ (p v : ℝ × ℝ) (r : ℝ), 0 < r →
      ∀ (t : ℝ), 0 < t → t ≤ r / (2 * ‖v‖ + 1) →
      p + t • v ∈ Metric.ball p r ∧ p - t • v ∈ Metric.ball p r := by
    intro p v r hr t ht_pos ht_le
    have hden_pos : 0 < 2 * ‖v‖ + 1 := by linarith [norm_nonneg v]
    have hmul_le : t * (2 * ‖v‖ + 1) ≤ r := (le_div_iff₀ hden_pos).mp ht_le
    have htv_lt : t * ‖v‖ < r := by
      have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
      nlinarith
    have hnorm_tv : ‖t • v‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact htv_lt
    constructor
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hnorm_tv
    · have hsub : (p - t • v) - p = -(t • v) := by abel
      rw [Metric.mem_ball, dist_eq_norm, hsub, norm_neg]
      exact hnorm_tv

  have hCompSeg : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
    intro a b
    rw [← convexHull_pair]
    exact Set.Finite.isCompact_convexHull ℝ ((Set.finite_singleton b).insert a)

  have hCompTri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsCompact (triHull2D t) := by
    intro t
    unfold triHull2D
    exact Set.Finite.isCompact_convexHull ℝ (((Set.finite_singleton t.2.2).insert t.2.1).insert t.1)

  have hCompTriList : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsCompact (⋃ t ∈ L, triHull2D t) := by
    intro L
    induction L with
    | nil =>
      have hEmp : (⋃ t ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D t) = ∅ := by simp
      rw [hEmp]
      exact isCompact_empty
    | cons hd tl ih =>
      have hCons : (⋃ t ∈ hd :: tl, triHull2D t) = triHull2D hd ∪ (⋃ t ∈ tl, triHull2D t) := by
        ext x
        simp
      rw [hCons]
      exact (hCompTri hd).union ih

  have hContTriList : ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ u ∈ L, ContinuousOn Φ (triHull2D u)) →
      ContinuousOn Φ (⋃ u ∈ L, triHull2D u) := by
    intro Φ L hContU
    induction L with
    | nil =>
      have hEmp : (⋃ u ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D u) = ∅ := by simp
      rw [hEmp]
      exact continuousOn_empty Φ
    | cons hd tl ih =>
      have hCons : (⋃ u ∈ hd :: tl, triHull2D u) = triHull2D hd ∪ (⋃ u ∈ tl, triHull2D u) := by
        ext x
        simp
      rw [hCons]
      exact ContinuousOn.union_of_isClosed
        (hContU hd (by simp))
        (ih (fun u hu => hContU u (by simp [hu])))
        (hCompTri hd).isClosed
        (hCompTriList tl).isClosed

  
  have hSingleTop : ∀ i : Fin M,
      IsOpen (polyPosInt (P i)) ∧
      IsPreconnected (polyPosInt (P i)) ∧
      IsCompact (polyPosDisk (P i)) ∧
      (∀ x : ℝ × ℝ, wRay (P i) x = 0 ∨ wRay (P i) x = 1) := by
    intro i
    have hSimpQ : IsSimplePoly2D (P i) := hSimp i
    obtain ⟨ε, tris, hPT, hPH_imp⟩ := hParab (P i) hSimpQ
    obtain ⟨hε_cases, _, _, hEdgeSubD, hOutsideChar, hW01All⟩ := hPT
    obtain ⟨x₀, hx₀_out, hx₀_w1⟩ := hPosW i
    have hε1 : ε = 1 := by
      have hw := (hOutsideChar x₀ hx₀_out).2
      rcases hε_cases with rfl | hneg
      · rfl
      · omega
    have hW01 : ∀ x : ℝ × ℝ, wRay (P i) x = 0 ∨ wRay (P i) x = 1 := hW01All hε1
    let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
    have hDiskEqD : polyPosDisk (P i) = D := by
      ext x
      constructor
      · rintro (hxE | ⟨hxNotE, hw1⟩)
        · exact hEdgeSubD hxE
        · exact (hOutsideChar x hxNotE).1.mpr (hw1.trans hε1.symm)
      · intro hxD
        by_cases hxE : x ∈ polyEdgeSet2D (P i)
        · exact Or.inl hxE
        · right
          have hw := (hOutsideChar x hxE).1.mp hxD
          exact ⟨hxE, hw.trans hε1⟩
    have hDiffEqInt : D \ polyEdgeSet2D (P i) = polyPosInt (P i) := by
      ext x
      constructor
      · rintro ⟨hxD, hxNotE⟩
        have hw := (hOutsideChar x hxNotE).1.mp hxD
        exact ⟨hxNotE, hw.trans hε1⟩
      · rintro ⟨hxNotE, hw1⟩
        exact ⟨(hOutsideChar x hxNotE).1.mpr (hw1.trans hε1.symm), hxNotE⟩
    have hCompDisk : IsCompact (polyPosDisk (P i)) := by
      rw [hDiskEqD]
      exact hCompTriList tris
    have hCompEdge : IsCompact (polyEdgeSet2D (P i)) :=
      isCompact_iUnion (fun k => hCompSeg _ _)
    have hOpenInt : IsOpen (polyPosInt (P i)) := by
      rw [Metric.isOpen_iff]
      rintro p ⟨hpNotE, hpW1⟩
      obtain ⟨r, hr_pos, hBallSub⟩ :=
        Metric.isOpen_iff.mp hCompEdge.isClosed.isOpen_compl p hpNotE
      refine ⟨r, hr_pos, fun q hq => ?_⟩
      have hqNotE : q ∉ polyEdgeSet2D (P i) := hBallSub hq
      have hDisjBall : Disjoint (Metric.ball p r) (polyEdgeSet2D (P i)) :=
        Set.disjoint_left.mpr (fun z hz hzE => hBallSub hz hzE)
      have hwEq : wRay (P i) p = wRay (P i) q :=
        hWind.2.2.1 (P i) hSimpQ.1 (Metric.ball p r) (convex_ball p r).isPreconnected
          hDisjBall p (Metric.mem_ball_self hr_pos) q hq
      exact ⟨hqNotE, hwEq.symm.trans hpW1⟩
    obtain ⟨uTris, Φ, hPH⟩ := hPH_imp hε1
    obtain ⟨hLenU, hUnionU, _, _, hBijΦ, hImgEdgeΦ, hAffΦ, _⟩ := hPH
    have hContΦ_U : ∀ u ∈ uTris, ContinuousOn Φ (triHull2D u) := by
      intro u hu
      obtain ⟨k_nat, hk_u, rfl⟩ := List.mem_iff_getElem.mp hu
      have hk_t : k_nat < tris.length := hLenU ▸ hk_u
      obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hEqAff⟩ := hAffΦ ⟨k_nat, hk_t⟩ hk_u
      let fAff : ℝ × ℝ → ℝ × ℝ :=
        fun p => (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)
      have hContAff : Continuous fAff :=
        (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).add continuous_const).prodMk
        (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).add continuous_const)
      exact hContAff.continuousOn.congr (fun p hp => hEqAff p hp)
    let C := parabolaPoly (P i).length
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
    have hL3 : 3 ≤ (P i).length := hSimpQ.1
    have hContΦ : ContinuousOn Φ convC := by
      dsimp only [convC, C]
      rw [← hUnionU]
      exact hContTriList Φ uTris hContΦ_U
    have hLenC : C.length = (P i).length := by simp [C, parabolaPoly]
    have hGetC : ∀ (m : ℕ) (hm : m < C.length), C[m]'hm = ((m : ℝ), (m : ℝ) ^ 2) := by
      intro m hm
      simp [C, parabolaPoly]
    have hVertConvC : ∀ m < (P i).length, (((m : ℝ), (m : ℝ) ^ 2) : ℝ × ℝ) ∈ convC := by
      intro m hm
      have hmC : m < C.length := by omega
      rw [← hGetC m hmC]
      exact subset_convexHull ℝ {p | p ∈ C} (List.getElem_mem hmC)
    have hEdgeSubConvC : polyEdgeSet2D C ⊆ convC := by
      intro x hx
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hx
      rcases hx with ⟨k, hxk⟩
      have hk_mem : C[k.val]'k.isLt ∈ convC :=
        subset_convexHull ℝ {p | p ∈ C} (List.getElem_mem k.isLt)
      have hk1_lt : (k.val + 1) % C.length < C.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      have hk1_mem : C[(k.val + 1) % C.length]'hk1_lt ∈ convC :=
        subset_convexHull ℝ {p | p ∈ C} (List.getElem_mem hk1_lt)
      exact (convex_convexHull ℝ {p | p ∈ C}).segment_subset hk_mem hk1_mem hxk
    have hImgSdiff : Φ '' (convC \ polyEdgeSet2D C) = polyPosInt (P i) := by
      rw [Set.image_sdiff_of_injOn hBijΦ.injOn hEdgeSubConvC, hBijΦ.image_eq, hImgEdgeΦ,
          hDiffEqInt]
    let b_C : ℝ × ℝ := (1, 5 / 3)
    have hbC_conv : b_C ∈ convC := by
      have hc0 : ((0 : ℝ), (0 : ℝ) ^ 2) ∈ convC := by simpa using hVertConvC 0 (by omega)
      have hc1 : ((1 : ℝ), (1 : ℝ) ^ 2) ∈ convC := by simpa using hVertConvC 1 (by omega)
      have hc2 : ((2 : ℝ), (2 : ℝ) ^ 2) ∈ convC := by simpa using hVertConvC 2 (by omega)
      have hm12 :
          (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ) ^ 2) + (1 / 2 : ℝ) • ((2 : ℝ), (2 : ℝ) ^ 2) ∈ convC :=
        (convex_convexHull ℝ {p | p ∈ C}) hc1 hc2 (by norm_num) (by norm_num) (by norm_num)
      have hb_comb :
          (1 / 3 : ℝ) • ((0 : ℝ), (0 : ℝ) ^ 2) +
            (2 / 3 : ℝ) •
              ((1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ) ^ 2) +
                (1 / 2 : ℝ) • ((2 : ℝ), (2 : ℝ) ^ 2)) ∈ convC :=
        (convex_convexHull ℝ {p | p ∈ C}) hc0 hm12 (by norm_num) (by norm_num) (by norm_num)
      have hb_eq :
          (1 / 3 : ℝ) • ((0 : ℝ), (0 : ℝ) ^ 2) +
            (2 / 3 : ℝ) •
              ((1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ) ^ 2) +
                (1 / 2 : ℝ) • ((2 : ℝ), (2 : ℝ) ^ 2)) = b_C := by
        ext <;> simp [b_C] <;> norm_num
      exact hb_eq ▸ hb_comb
    have hEdgeSep : ∀ k : Fin C.length,
        ∃ φ : ℝ × ℝ → ℝ,
          (∀ (a b : ℝ) (p q : ℝ × ℝ), a + b = 1 → φ (a • p + b • q) = a * φ p + b * φ q) ∧
          (∀ p ∈ convC, φ p ≤ 0) ∧
          (∀ p ∈ segment ℝ (C[k.val]'k.isLt)
              (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))), φ p = 0) ∧
          φ b_C < 0 := by
      intro k
      have hkL : k.val < (P i).length := by omega
      by_cases hk_lt : k.val + 1 < (P i).length
      · let r : ℝ := (k.val : ℝ)
        let φ : ℝ × ℝ → ℝ := fun p => (2 * r + 1) * p.1 - p.2 - r * (r + 1)
        have hAff : ∀ (a b : ℝ) (p q : ℝ × ℝ), a + b = 1 →
            φ (a • p + b • q) = a * φ p + b * φ q := by
          intro a b p q hab
          dsimp only [φ]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          calc (2 * r + 1) * (a * p.1 + b * q.1) - (a * p.2 + b * q.2) - r * (r + 1)
              = (2 * r + 1) * (a * p.1 + b * q.1) - (a * p.2 + b * q.2) -
                  (a + b) * (r * (r + 1)) := by rw [hab, one_mul]
            _ = a * ((2 * r + 1) * p.1 - p.2 - r * (r + 1)) +
                  b * ((2 * r + 1) * q.1 - q.2 - r * (r + 1)) := by ring
        refine ⟨φ, hAff, ?_, ?_, ?_⟩
        · refine convexHull_min ?_ ?_
          · intro v hv
            obtain ⟨j, hjC, rfl⟩ := List.mem_iff_getElem.mp hv
            rw [hGetC j hjC]
            change (2 * r + 1) * (j : ℝ) - (j : ℝ) ^ 2 - r * (r + 1) ≤ 0
            by_cases hjk : j ≤ k.val
            · have hj_le : (j : ℝ) ≤ r := by
                dsimp only [r]
                exact_mod_cast hjk
              have hprod : 0 ≤ ((j : ℝ) - r) * ((j : ℝ) - r - 1) :=
                mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
              nlinarith
            · have hk1_le : k.val + 1 ≤ j := by omega
              have hj_ge : r + 1 ≤ (j : ℝ) := by
                dsimp only [r]
                exact_mod_cast hk1_le
              have hprod : 0 ≤ ((j : ℝ) - r) * ((j : ℝ) - r - 1) :=
                mul_nonneg (by linarith) (by linarith)
              nlinarith
          · intro p hp q hq a b ha hb hab
            change φ (a • p + b • q) ≤ 0
            rw [hAff a b p q hab]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp)
              (mul_nonpos_of_nonneg_of_nonpos hb hq)
        · intro p hp
          have hk1C : k.val + 1 < C.length := by omega
          have hMod : (k.val + 1) % C.length = k.val + 1 := Nat.mod_eq_of_lt hk1C
          have hEnd0 : C[k.val]'k.isLt = (r, r ^ 2) := hGetC k.val k.isLt
          have hEnd1 : C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              (r + 1, (r + 1) ^ 2) := by
            have hEqGet :
                C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                  C[k.val + 1]'hk1C := by
              simp only [hMod]
            rw [hEqGet, hGetC (k.val + 1) hk1C]
            dsimp only [r]
            push_cast
            rfl
          rw [hEnd0, hEnd1, segment_eq_image₂] at hp
          rcases hp with ⟨⟨a, b⟩, ⟨_, _, hab⟩, rfl⟩
          dsimp only at hab ⊢
          rw [hAff a b _ _ hab]
          dsimp only [φ]
          ring
        · dsimp only [φ, b_C]
          nlinarith [sq_nonneg (r - 1 / 2)]
      · have hk_eq : k.val = (P i).length - 1 := by omega
        let R : ℝ := (((P i).length - 1 : ℕ) : ℝ)
        have hR2 : (2 : ℝ) ≤ R := by
          dsimp only [R]
          exact_mod_cast (show 2 ≤ (P i).length - 1 by omega)
        let φ : ℝ × ℝ → ℝ := fun p => p.2 - R * p.1
        have hAff : ∀ (a b : ℝ) (p q : ℝ × ℝ), a + b = 1 →
            φ (a • p + b • q) = a * φ p + b * φ q := by
          intro a b p q _
          dsimp only [φ]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        refine ⟨φ, hAff, ?_, ?_, ?_⟩
        · refine convexHull_min ?_ ?_
          · intro v hv
            obtain ⟨j, hjC, rfl⟩ := List.mem_iff_getElem.mp hv
            rw [hGetC j hjC]
            change (j : ℝ) ^ 2 - R * (j : ℝ) ≤ 0
            have hjL1 : j ≤ (P i).length - 1 := by omega
            have hjR : (j : ℝ) ≤ R := by
              dsimp only [R]
              exact_mod_cast hjL1
            have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            have hprod : (j : ℝ) * ((j : ℝ) - R) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hj0 (by linarith)
            linarith
          · intro p hp q hq a b ha hb hab
            change φ (a • p + b • q) ≤ 0
            rw [hAff a b p q hab]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp)
              (mul_nonpos_of_nonneg_of_nonpos hb hq)
        · intro p hp
          have hMod0 : (k.val + 1) % C.length = 0 := by
            have hSum : k.val + 1 = C.length := by omega
            rw [hSum, Nat.mod_self]
          have hEnd0 : C[k.val]'k.isLt = (R, R ^ 2) := by
            have hEqGet : C[k.val]'k.isLt = C[(P i).length - 1]'(by omega) := by
              simp only [hk_eq]
            rw [hEqGet, hGetC ((P i).length - 1) (by omega)]
          have hEnd1 : C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              ((0 : ℝ), (0 : ℝ)) := by
            have hEqGet :
                C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                  C[0]'(by omega) := by
              simp only [hMod0]
            rw [hEqGet, hGetC 0 (by omega)]
            norm_num
          rw [hEnd0, hEnd1, segment_eq_image₂] at hp
          rcases hp with ⟨⟨a, b⟩, ⟨_, _, hab⟩, rfl⟩
          dsimp only at hab ⊢
          rw [hAff a b _ _ hab]
          dsimp only [φ]
          ring
        · dsimp only [φ, b_C]
          linarith
    have hPreconnC : IsPreconnected (convC \ polyEdgeSet2D C) := by
      refine isPreconnected_of_forall b_C (fun y hy => ?_)
      refine ⟨segment ℝ b_C y, ?_, left_mem_segment ℝ b_C y, right_mem_segment ℝ b_C y,
        (convex_segment b_C y).isPreconnected⟩
      intro z hz
      have hz_conv : z ∈ convC :=
        (convex_convexHull ℝ {p | p ∈ C}).segment_subset hbC_conv hy.1 hz
      refine ⟨hz_conv, fun hzE => ?_⟩
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hzE
      rcases hzE with ⟨k, hzk⟩
      obtain ⟨φ, hAff, hLe, hZero, hNeg⟩ := hEdgeSep k
      have hz0 : φ z = 0 := hZero z hzk
      rw [segment_eq_image₂] at hz
      rcases hz with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      dsimp only at ha hb hab hz0 ⊢
      rw [hAff a b b_C y hab] at hz0
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        have hzy : a • b_C + b • y = y := by simp [ha0, hb1]
        exact hy.2 (hzy ▸ Set.mem_iUnion.mpr ⟨k, hzk⟩)
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * φ b_C < 0 := mul_neg_of_pos_of_neg ha_pos hNeg
        have h2 : b * φ y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hLe y hy.1)
        linarith
    have hPreconnInt : IsPreconnected (polyPosInt (P i)) := by
      rw [← hImgSdiff]
      exact hPreconnC.image Φ (hContΦ.mono Set.sdiff_subset)
    exact ⟨hOpenInt, hPreconnInt, hCompDisk, hW01⟩

  
  have hSegPuncPreconn : ∀ u : ℝ × ℝ, u ≠ q₀ → IsPreconnected (segment ℝ q₀ u \ {q₀}) := by
    intro u hu
    let γ : ℝ → ℝ × ℝ := fun t => (1 - t) • q₀ + t • u
    have hContγ : Continuous γ :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hEqImg : segment ℝ q₀ u \ {q₀} = γ '' Set.Ioc (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨hx_seg, hx_not_q₀⟩
        have hx_ne : x ≠ q₀ := Set.mem_singleton_iff.not.mp hx_not_q₀
        rw [segment_eq_image] at hx_seg
        rcases hx_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have ht_pos : 0 < t := by
          refine lt_of_le_of_ne ht0 ?_
          intro ht_eq
          apply hx_ne
          simp [← ht_eq]
        exact ⟨t, ⟨ht_pos, ht1⟩, rfl⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [segment_eq_image]
          exact ⟨t, ⟨le_of_lt ht0, ht1⟩, rfl⟩
        · rw [Set.mem_singleton_iff]
          intro hEq
          dsimp only [γ] at hEq
          have h1 : (1 - t) * q₀.1 + t * u.1 = q₀.1 := congrArg Prod.fst hEq
          have h2 : (1 - t) * q₀.2 + t * u.2 = q₀.2 := congrArg Prod.snd hEq
          have ht_ne : t ≠ 0 := ne_of_gt ht0
          have hu1 : u.1 = q₀.1 := by
            have hmul : t * (u.1 - q₀.1) = 0 := by linarith
            rcases mul_eq_zero.mp hmul with h0 | hsub
            · exact absurd h0 ht_ne
            · linarith
          have hu2 : u.2 = q₀.2 := by
            have hmul : t * (u.2 - q₀.2) = 0 := by linarith
            rcases mul_eq_zero.mp hmul with h0 | hsub
            · exact absurd h0 ht_ne
            · linarith
          exact hu (Prod.ext hu1 hu2)
    rw [hEqImg]
    exact isPreconnected_Ioc.image γ hContγ.continuousOn

  have hChainPreconn : ∀ (L : ℕ) (seg : ℕ → Set (ℝ × ℝ)),
      1 ≤ L →
      (∀ m < L, IsPreconnected (seg m)) →
      (∀ m, m + 1 < L → (seg m ∩ seg (m + 1)).Nonempty) →
      IsPreconnected (⋃ idx : Fin L, seg idx.val) := by
    intro L seg hL1 hPre hAdj
    have hPreInit : ∀ n : ℕ, n < L → IsPreconnected (⋃ idx : Fin (n + 1), seg idx.val) := by
      intro n
      induction n with
      | zero =>
        intro hn0
        have hEq0 : (⋃ idx : Fin 1, seg idx.val) = seg 0 := by
          ext x
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨idx, hx⟩
            have hz : idx.val = 0 := by omega
            simpa [hz] using hx
          · intro hx
            exact ⟨⟨0, by omega⟩, hx⟩
        rw [hEq0]
        exact hPre 0 hn0
      | succ n ih =>
        intro hn1
        have hn : n < L := by omega
        have hSplit : (⋃ idx : Fin (n + 2), seg idx.val) =
            (⋃ idx : Fin (n + 1), seg idx.val) ∪ seg (n + 1) := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨idx, hx⟩
            by_cases hle : idx.val < n + 1
            · exact Or.inl ⟨⟨idx.val, hle⟩, hx⟩
            · have heq : idx.val = n + 1 := by omega
              exact Or.inr (heq ▸ hx)
          · rintro (⟨idx, hx⟩ | hx)
            · exact ⟨⟨idx.val, by omega⟩, hx⟩
            · exact ⟨⟨n + 1, by omega⟩, hx⟩
        rw [hSplit]
        obtain ⟨p, hp_n, hp_n1⟩ := hAdj n hn1
        have hp_left : p ∈ ⋃ idx : Fin (n + 1), seg idx.val :=
          Set.mem_iUnion.mpr ⟨⟨n, by omega⟩, hp_n⟩
        exact (ih hn).union p hp_left hp_n1 (hPre (n + 1) hn1)
    have hL_eq : L - 1 + 1 = L := by omega
    have hUnionEq : (⋃ idx : Fin L, seg idx.val) = ⋃ idx : Fin (L - 1 + 1), seg idx.val := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨idx, hx⟩
        exact ⟨⟨idx.val, by omega⟩, hx⟩
      · rintro ⟨idx, hx⟩
        exact ⟨⟨idx.val, by omega⟩, hx⟩
    rw [hUnionEq]
    exact hPreInit (L - 1) (by omega)

  have hSinglePunc : ∀ i : Fin M,
      (polyEdgeSet2D (P i) \ {q₀}).Nonempty ∧
      IsPreconnected (polyEdgeSet2D (P i) \ {q₀}) := by
    intro i
    have hSimpQ : IsSimplePoly2D (P i) := hSimp i
    have hL3 : 3 ≤ (P i).length := hSimpQ.1
    have h1_lt : 1 < (P i).length := by omega
    have hQ1_edge : (P i)[1]'h1_lt ∈ polyEdgeSet2D (P i) :=
      Set.mem_iUnion.mpr ⟨⟨1, h1_lt⟩, left_mem_segment ℝ _ _⟩
    have hQ1_ne : (P i)[1]'h1_lt ≠ q₀ := by
      rcases hPinch i with ⟨_, hPosNe⟩ | hFree
      · exact hPosNe ⟨1, h1_lt⟩ (by simp)
      · intro hEq
        exact hFree (hEq ▸ hQ1_edge)
    refine ⟨⟨(P i)[1]'h1_lt, hQ1_edge, Set.mem_singleton_iff.not.mpr hQ1_ne⟩, ?_⟩
    let seg : ℕ → Set (ℝ × ℝ) := fun m =>
      if hm : m < (P i).length then
        segment ℝ ((P i)[m]'hm) ((P i)[(m + 1) % (P i).length]'(Nat.mod_lt _ (by omega))) \ {q₀}
      else ∅
    have hEqSegU : polyEdgeSet2D (P i) \ {q₀} = ⋃ idx : Fin (P i).length, seg idx.val := by
      ext x
      simp only [polyEdgeSet2D, Set.mem_sdiff, Set.mem_iUnion, seg]
      constructor
      · rintro ⟨⟨idx, hx⟩, hxq⟩
        exact ⟨idx, by simp only [idx.isLt, ↓reduceDIte, Set.mem_sdiff]; exact ⟨hx, hxq⟩⟩
      · rintro ⟨idx, hx⟩
        simp only [idx.isLt, ↓reduceDIte, Set.mem_sdiff] at hx
        exact ⟨⟨idx, hx.1⟩, hx.2⟩
    rw [hEqSegU]
    refine hChainPreconn (P i).length seg (by omega) ?_ ?_
    · intro m hm
      simp only [seg, hm, ↓reduceDIte]
      rcases hPinch i with ⟨h0_opt, hPosNe⟩ | hFree
      · have h0_lt : 0 < (P i).length := by omega
        have hQ0 : (P i)[0]'h0_lt = q₀ :=
          Option.some.inj ((List.getElem?_eq_getElem h0_lt).symm.trans h0_opt)
        by_cases hm0 : m = 0
        · subst hm0
          have hMod1 : (0 + 1) % (P i).length = 1 := Nat.mod_eq_of_lt h1_lt
          have hGet1 : (P i)[(0 + 1) % (P i).length]'(Nat.mod_lt _ h0_lt) = (P i)[1]'h1_lt := by
            simp only [hMod1]
          rw [hQ0, hGet1]
          exact hSegPuncPreconn ((P i)[1]'h1_lt) (hPosNe ⟨1, h1_lt⟩ (by simp))
        · by_cases hm_last : m = (P i).length - 1
          · have hMod0 : (m + 1) % (P i).length = 0 := by
              have hSum : m + 1 = (P i).length := by omega
              rw [hSum, Nat.mod_self]
            have hGet0 : (P i)[(m + 1) % (P i).length]'(Nat.mod_lt _ h0_lt) = q₀ := by
              have hEq0 : (P i)[(m + 1) % (P i).length]'(Nat.mod_lt _ h0_lt) = (P i)[0]'h0_lt := by
                simp only [hMod0]
              exact hEq0.trans hQ0
            rw [hGet0, segment_symm]
            exact hSegPuncPreconn ((P i)[m]'hm) (hPosNe ⟨m, hm⟩ (by simp; omega))
          · have hq_not_m : q₀ ∉ segment ℝ ((P i)[m]'hm)
                ((P i)[(m + 1) % (P i).length]'(Nat.mod_lt _ h0_lt)) := by
              intro hq_m
              have hq_0 : q₀ ∈ segment ℝ ((P i)[0]'h0_lt)
                  ((P i)[(0 + 1) % (P i).length]'(Nat.mod_lt _ h0_lt)) := by
                rw [← hQ0]
                exact left_mem_segment ℝ _ _
              by_cases hm1 : m = 1
              · subst hm1
                have hMod01 : (0 + 1) % (P i).length = 1 := Nat.mod_eq_of_lt h1_lt
                have hAdj0 := hSimpQ.2.2.1 ⟨0, h0_lt⟩
                dsimp only at hAdj0
                have hG1 : (P i)[(0 + 1) % (P i).length]'(Nat.mod_lt _ h0_lt) = (P i)[1]'h1_lt := by
                  simp only [hMod01]
                have hSeg1Eq :
                    segment ℝ ((P i)[(0 + 1) % (P i).length]'(Nat.mod_lt _ h0_lt))
                      ((P i)[(0 + 2) % (P i).length]'(Nat.mod_lt _ h0_lt)) =
                    segment ℝ ((P i)[1]'h1_lt)
                      ((P i)[(1 + 1) % (P i).length]'(Nat.mod_lt _ h0_lt)) := by
                  rw [hG1]
                have hInSingle :
                    q₀ ∈ ({(P i)[(0 + 1) % (P i).length]'(Nat.mod_lt _ h0_lt)} : Set (ℝ × ℝ)) := by
                  apply hAdj0
                  rw [hSeg1Eq]
                  exact ⟨hq_0, hq_m⟩
                rw [Set.mem_singleton_iff, hG1] at hInSingle
                exact hPosNe ⟨1, h1_lt⟩ (by simp) hInSingle.symm
              · have hm_ge2 : 2 ≤ m := by omega
                have hm1_lt : m + 1 < (P i).length := by omega
                have hMod01 : (0 + 1) % (P i).length = 1 := Nat.mod_eq_of_lt h1_lt
                have hModm1 : (m + 1) % (P i).length = m + 1 := Nat.mod_eq_of_lt hm1_lt
                have hNe0m : (⟨0, h0_lt⟩ : Fin (P i).length).val ≠ (⟨m, hm⟩ : Fin (P i).length).val := by
                  dsimp only
                  omega
                have hNeNext0 : ((⟨0, h0_lt⟩ : Fin (P i).length).val + 1) % (P i).length ≠
                    (⟨m, hm⟩ : Fin (P i).length).val := by
                  dsimp only
                  rw [hMod01]
                  omega
                have hNeNextm : ((⟨m, hm⟩ : Fin (P i).length).val + 1) % (P i).length ≠
                    (⟨0, h0_lt⟩ : Fin (P i).length).val := by
                  dsimp only
                  rw [hModm1]
                  omega
                have hDisj0m := hSimpQ.2.2.2 ⟨0, h0_lt⟩ ⟨m, hm⟩ hNe0m hNeNext0 hNeNextm
                exact Set.disjoint_left.mp hDisj0m hq_0 hq_m
            rw [Set.sdiff_singleton_eq_self hq_not_m]
            exact (convex_segment _ _).isPreconnected
      · have hq_not_m : q₀ ∉ segment ℝ ((P i)[m]'hm)
            ((P i)[(m + 1) % (P i).length]'(Nat.mod_lt _ (by omega))) :=
          fun hq_m => hFree (Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hq_m⟩)
        rw [Set.sdiff_singleton_eq_self hq_not_m]
        exact (convex_segment _ _).isPreconnected
    · intro m hm1
      have hm : m < (P i).length := by omega
      simp only [seg, hm, hm1, ↓reduceDIte]
      have hMod : (m + 1) % (P i).length = m + 1 := Nat.mod_eq_of_lt hm1
      let v := (P i)[m + 1]'hm1
      have hv_in_next :
          v ∈ segment ℝ ((P i)[m + 1]'hm1)
            ((P i)[(m + 1 + 1) % (P i).length]'(Nat.mod_lt _ (by omega))) :=
        left_mem_segment ℝ _ _
      have hv_in_cur :
          v ∈ segment ℝ ((P i)[m]'hm)
            ((P i)[(m + 1) % (P i).length]'(Nat.mod_lt _ (by omega))) := by
        have hEqGet : (P i)[(m + 1) % (P i).length]'(Nat.mod_lt _ (by omega)) = v := by
          simp [v, hMod]
        rw [hEqGet]
        exact right_mem_segment ℝ _ _
      have hv_ne : v ≠ q₀ := by
        rcases hPinch i with ⟨_, hPosNe⟩ | hFree
        · exact hPosNe ⟨m + 1, hm1⟩ (by simp)
        · intro hEq
          exact hFree (hEq ▸ Set.mem_iUnion.mpr ⟨⟨m + 1, hm1⟩, hv_in_next⟩)
      exact ⟨v, ⟨hv_in_cur, Set.mem_singleton_iff.not.mpr hv_ne⟩,
        ⟨hv_in_next, Set.mem_singleton_iff.not.mpr hv_ne⟩⟩

  
  have hPromote : ∀ i j : Fin M, i ≠ j →
      (∃ x ∈ polyEdgeSet2D (P j), x ∈ polyPosInt (P i)) →
      polyEdgeSet2D (P j) \ {q₀} ⊆ polyPosInt (P i) := by
    intro i j hij ⟨x, hx_edge_j, hx_int_i⟩
    have hDisjJI : Disjoint (polyEdgeSet2D (P j) \ {q₀}) (polyEdgeSet2D (P i)) := by
      rw [Set.disjoint_left]
      rintro z ⟨hz_j, hzq⟩ hz_i
      exact hzq (hDisj i j hij ⟨hz_i, hz_j⟩)
    have hExZ0 : ∃ z₀ ∈ polyEdgeSet2D (P j) \ {q₀}, z₀ ∈ polyPosInt (P i) := by
      by_cases hxq : x = q₀
      · rw [hxq] at hx_edge_j hx_int_i
        rcases hPinch j with ⟨h0_opt, hPosNe⟩ | hFree
        · have hLj3 : 3 ≤ (P j).length := (hSimp j).1
          have h0_lt : 0 < (P j).length := by omega
          have h1_lt : 1 < (P j).length := by omega
          have hB0 : (P j)[0]'h0_lt = q₀ :=
            Option.some.inj ((List.getElem?_eq_getElem h0_lt).symm.trans h0_opt)
          let b₁ := (P j)[1]'h1_lt
          have hb₁_ne : b₁ ≠ q₀ := hPosNe ⟨1, h1_lt⟩ (by simp)
          obtain ⟨r, hr_pos, hBallSub⟩ :=
            Metric.isOpen_iff.mp (hSingleTop i).1 q₀ hx_int_i
          let v := b₁ - q₀
          have hden_pos : 0 < 2 * ‖v‖ + 1 := by linarith [norm_nonneg v]
          let t := min (1 / 2 : ℝ) (r / (2 * ‖v‖ + 1))
          have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos hden_pos)
          have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
          have ht_le_r : t ≤ r / (2 * ‖v‖ + 1) := min_le_right _ _
          let z₀ := (1 - t) • q₀ + t • b₁
          have hz₀_eq_step : z₀ = q₀ + t • v := by
            ext <;> simp [z₀, v] <;> ring
          have hz₀_seg : z₀ ∈ segment ℝ ((P j)[0]'h0_lt)
              ((P j)[(0 + 1) % (P j).length]'(Nat.mod_lt _ h0_lt)) := by
            have hMod1 : (0 + 1) % (P j).length = 1 := Nat.mod_eq_of_lt h1_lt
            have hGet1 : (P j)[(0 + 1) % (P j).length]'(Nat.mod_lt _ h0_lt) = b₁ := by
              simp [b₁, hMod1]
            rw [hB0, hGet1, segment_eq_image]
            exact ⟨t, ⟨le_of_lt ht_pos, ht_le1⟩, rfl⟩
          have hz₀_edge : z₀ ∈ polyEdgeSet2D (P j) :=
            Set.mem_iUnion.mpr ⟨⟨0, h0_lt⟩, hz₀_seg⟩
          have hz₀_ne : z₀ ≠ q₀ := by
            intro hEq
            rw [hz₀_eq_step] at hEq
            have h1 : q₀.1 + t * (b₁.1 - q₀.1) = q₀.1 := congrArg Prod.fst hEq
            have h2 : q₀.2 + t * (b₁.2 - q₀.2) = q₀.2 := congrArg Prod.snd hEq
            have ht_ne : t ≠ 0 := ne_of_gt ht_pos
            have hb1_1 : b₁.1 = q₀.1 := by
              have hmul : t * (b₁.1 - q₀.1) = 0 := by linarith
              rcases mul_eq_zero.mp hmul with h0 | hsub
              · exact absurd h0 ht_ne
              · linarith
            have hb1_2 : b₁.2 = q₀.2 := by
              have hmul : t * (b₁.2 - q₀.2) = 0 := by linarith
              rcases mul_eq_zero.mp hmul with h0 | hsub
              · exact absurd h0 ht_ne
              · linarith
            exact hb₁_ne (Prod.ext hb1_1 hb1_2)
          have hz₀_int : z₀ ∈ polyPosInt (P i) := by
            apply hBallSub
            rw [hz₀_eq_step]
            exact (hBallStep q₀ v r hr_pos t ht_pos ht_le_r).1
          exact ⟨z₀, ⟨hz₀_edge, Set.mem_singleton_iff.not.mpr hz₀_ne⟩, hz₀_int⟩
        · exact absurd hx_edge_j hFree
      · exact ⟨x, ⟨hx_edge_j, Set.mem_singleton_iff.not.mpr hxq⟩, hx_int_i⟩
    obtain ⟨z₀, hz₀_punc, hz₀_int⟩ := hExZ0
    intro z hz_punc
    have hz_not_i : z ∉ polyEdgeSet2D (P i) := Set.disjoint_left.mp hDisjJI hz_punc
    have hwEq : wRay (P i) z₀ = wRay (P i) z :=
      hWind.2.2.1 (P i) (hSimp i).1 (polyEdgeSet2D (P j) \ {q₀}) (hSinglePunc j).2
        hDisjJI z₀ hz₀_punc z hz_punc
    exact ⟨hz_not_i, hwEq.symm.trans hz₀_int.2⟩

  have hNoMutualPunc : ∀ i j : Fin M,
      polyEdgeSet2D (P j) \ {q₀} ⊆ polyPosInt (P i) →
      polyEdgeSet2D (P i) \ {q₀} ⊆ polyPosInt (P j) →
      False := by
    intro i j hSubJI hSubIJ
    let K : Set (ℝ × ℝ) := polyPosDisk (P i) ∪ polyPosDisk (P j)
    let U : Set (ℝ × ℝ) := polyPosInt (P i) ∪ polyPosInt (P j)
    have hCompK : IsCompact K := (hSingleTop i).2.2.1.union (hSingleTop j).2.2.1
    have hOpenU : IsOpen U := (hSingleTop i).1.union (hSingleTop j).1
    have hUSubK : U ⊆ K := by
      rintro z (hzi | hzj)
      · exact Or.inl (Or.inr hzi)
      · exact Or.inr (Or.inr hzj)
    obtain ⟨p₁, hp₁_edge, hp₁_not_q₀⟩ := (hSinglePunc i).1
    have hp₁_ne : p₁ ≠ q₀ := Set.mem_singleton_iff.not.mp hp₁_not_q₀
    have hp₁_K : p₁ ∈ K := Or.inl (Or.inl hp₁_edge)
    let g : ℝ × ℝ → ℝ := fun p => (p.1 - q₀.1) ^ 2 + (p.2 - q₀.2) ^ 2
    have hContG : Continuous g :=
      ((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)
    obtain ⟨p_max, hp_max_K, hMax⟩ := hCompK.exists_isMaxOn ⟨p₁, hp₁_K⟩ hContG.continuousOn
    have hMax' : ∀ p ∈ K, g p ≤ g p_max := isMaxOn_iff.mp hMax
    have hg_p1_pos : 0 < g p₁ := by
      by_contra hnot
      have hle : g p₁ ≤ 0 := le_of_not_gt hnot
      have hsq1_le : (p₁.1 - q₀.1) ^ 2 ≤ 0 := by
        dsimp only [g] at hle
        linarith [sq_nonneg (p₁.2 - q₀.2)]
      have hsq2_le : (p₁.2 - q₀.2) ^ 2 ≤ 0 := by
        dsimp only [g] at hle
        linarith [sq_nonneg (p₁.1 - q₀.1)]
      have h1 : p₁.1 - q₀.1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq1_le (sq_nonneg _))
      have h2 : p₁.2 - q₀.2 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq2_le (sq_nonneg _))
      exact hp₁_ne (Prod.ext (by linarith) (by linarith))
    have hg_max_pos : 0 < g p_max := lt_of_lt_of_le hg_p1_pos (hMax' p₁ hp₁_K)
    have hp_max_ne : p_max ≠ q₀ := by
      intro hEq
      rw [hEq] at hg_max_pos
      dsimp only [g] at hg_max_pos
      norm_num at hg_max_pos
    have hp_max_U : p_max ∈ U := by
      rcases hp_max_K with (hEi | hIi) | (hEj | hIj)
      · exact Or.inr (hSubIJ ⟨hEi, Set.mem_singleton_iff.not.mpr hp_max_ne⟩)
      · exact Or.inl hIi
      · exact Or.inl (hSubJI ⟨hEj, Set.mem_singleton_iff.not.mpr hp_max_ne⟩)
      · exact Or.inr hIj
    obtain ⟨r, hr_pos, hBallU⟩ := Metric.isOpen_iff.mp hOpenU p_max hp_max_U
    let w := p_max - q₀
    have hden_pos : 0 < 2 * ‖w‖ + 1 := by linarith [norm_nonneg w]
    let δ := r / (2 * ‖w‖ + 1)
    have hδ_pos : 0 < δ := div_pos hr_pos hden_pos
    let p' := p_max + δ • w
    have hp'_K : p' ∈ K :=
      hUSubK (hBallU (hBallStep p_max w r hr_pos δ hδ_pos le_rfl).1)
    have hp'_le : g p' ≤ g p_max := hMax' p' hp'_K
    have hg_scale : g p' = (1 + 2 * δ + δ ^ 2) * g p_max := by
      dsimp only [g, p', w]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hgt : 0 < (2 * δ + δ ^ 2) * g p_max :=
      mul_pos (by positivity) hg_max_pos
    linarith

  have hStrictNest : ∀ i j : Fin M, i ≠ j →
      (∃ x ∈ polyEdgeSet2D (P j), x ∈ polyPosInt (P i)) →
      polyPosInt (P j) ⊂ polyPosInt (P i) := by
    intro i j hij hHit
    have hSubJI : polyEdgeSet2D (P j) \ {q₀} ⊆ polyPosInt (P i) :=
      hPromote i j hij hHit
    have hDisjIntJEdgeI : Disjoint (polyPosInt (P j)) (polyEdgeSet2D (P i)) := by
      rw [Set.disjoint_left]
      intro y hy_int_j hy_edge_i
      have hSubIJ : polyEdgeSet2D (P i) \ {q₀} ⊆ polyPosInt (P j) :=
        hPromote j i hij.symm ⟨y, hy_edge_i, hy_int_j⟩
      exact hNoMutualPunc i j hSubJI hSubIJ
    have hLj3 : 3 ≤ (P j).length := (hSimp j).1
    have h0_lt : 0 < (P j).length := by omega
    have h1_lt : 1 < (P j).length := by omega
    let a := (P j)[0]'h0_lt
    let b := (P j)[(0 + 1) % (P j).length]'(Nat.mod_lt _ h0_lt)
    let mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hmid_edge : mid ∈ polyEdgeSet2D (P j) := by
      refine Set.mem_iUnion.mpr ⟨⟨0, h0_lt⟩, ?_⟩
      rw [segment_eq_image]
      refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
      ext <;> simp [mid] <;> ring
    have hmid_ne : mid ≠ q₀ := by
      rcases hPinch j with ⟨h0_opt, hPosNe⟩ | hFree
      · intro hEq
        have ha_eq : a = q₀ :=
          Option.some.inj ((List.getElem?_eq_getElem h0_lt).symm.trans h0_opt)
        have hMod1 : (0 + 1) % (P j).length = 1 := Nat.mod_eq_of_lt h1_lt
        have hb_eq : b = (P j)[1]'h1_lt := by simp [b, hMod1]
        have hb_ne : b ≠ q₀ := by
          rw [hb_eq]
          exact hPosNe ⟨1, h1_lt⟩ (by simp)
        dsimp only [mid] at hEq
        rw [ha_eq] at hEq
        have h1 : (1 / 2 : ℝ) * q₀.1 + (1 / 2 : ℝ) * b.1 = q₀.1 := congrArg Prod.fst hEq
        have h2 : (1 / 2 : ℝ) * q₀.2 + (1 / 2 : ℝ) * b.2 = q₀.2 := congrArg Prod.snd hEq
        exact hb_ne (Prod.ext (by linarith) (by linarith))
      · intro hEq
        exact hFree (hEq ▸ hmid_edge)
    have hmid_int_i : mid ∈ polyPosInt (P i) :=
      hSubJI ⟨hmid_edge, Set.mem_singleton_iff.not.mpr hmid_ne⟩
    obtain ⟨r₁, hr₁_pos, hBallMid⟩ :=
      Metric.isOpen_iff.mp (hSingleTop i).1 mid hmid_int_i
    obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 (P j) (hSimp j) ⟨0, h0_lt⟩
    let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
    have hden_pos : 0 < 2 * ‖nL‖ + 1 := by linarith [norm_nonneg nL]
    let δ := min (δ₀ / 2) (r₁ / (2 * ‖nL‖ + 1))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr₁_pos hden_pos)
    have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le_r : δ ≤ r₁ / (2 * ‖nL‖ + 1) := min_le_right _ _
    let p_plus := mid + δ • nL
    let p_minus := mid - δ • nL
    have hStepMid := hBallStep mid nL r₁ hr₁_pos δ hδ_pos hδ_le_r
    have hp_plus_int_i : p_plus ∈ polyPosInt (P i) := hBallMid hStepMid.1
    have hp_minus_int_i : p_minus ∈ polyPosInt (P i) := hBallMid hStepMid.2
    obtain ⟨hp_plus_out_j, hp_minus_out_j, hDiffW⟩ := hJump δ hδ_pos hδ_lt
    change wRay (P j) p_plus - wRay (P j) p_minus = 1 at hDiffW
    have hw_plus_cases : wRay (P j) p_plus = 0 ∨ wRay (P j) p_plus = 1 :=
      (hSingleTop j).2.2.2 p_plus
    have hw_minus_cases : wRay (P j) p_minus = 0 ∨ wRay (P j) p_minus = 1 :=
      (hSingleTop j).2.2.2 p_minus
    have hw_plus1 : wRay (P j) p_plus = 1 := by
      rcases hw_plus_cases with h0 | h1 <;> rcases hw_minus_cases with h2 | h3 <;> omega
    have hw_minus0 : wRay (P j) p_minus = 0 := by
      rcases hw_plus_cases with h0 | h1 <;> rcases hw_minus_cases with h2 | h3 <;> omega
    have hp_plus_int_j : p_plus ∈ polyPosInt (P j) := ⟨hp_plus_out_j, hw_plus1⟩
    have hp_minus_not_int_j : p_minus ∉ polyPosInt (P j) := by
      rintro ⟨_, hw1⟩
      omega
    have hSubInt : polyPosInt (P j) ⊆ polyPosInt (P i) := by
      intro y hy_int_j
      have hy_not_edge_i : y ∉ polyEdgeSet2D (P i) :=
        Set.disjoint_left.mp hDisjIntJEdgeI hy_int_j
      have hwEq : wRay (P i) p_plus = wRay (P i) y :=
        hWind.2.2.1 (P i) (hSimp i).1 (polyPosInt (P j)) (hSingleTop j).2.1
          hDisjIntJEdgeI p_plus hp_plus_int_j y hy_int_j
      exact ⟨hy_not_edge_i, hwEq.symm.trans hp_plus_int_i.2⟩
    have hNotSubInt : ¬ (polyPosInt (P i) ⊆ polyPosInt (P j)) :=
      fun hSubIJ_int => hp_minus_not_int_j (hSubIJ_int hp_minus_int_i)
    exact ssubset_iff_subset_not_subset.mpr ⟨hSubInt, hNotSubInt⟩

  
  let nestSet : Fin M → Finset (Fin M) := fun i =>
    Finset.univ.filter (fun j => polyPosInt (P j) ⊂ polyPosInt (P i))
  have hUnivNe : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨i_min, _, hMinCard⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin M)) (fun i => (nestSet i).card) hUnivNe
  refine ⟨i_min, ?_⟩
  intro j x hx_edge_j hx_not_edge_min hw1
  have hij : i_min ≠ j := by
    intro hEq
    subst hEq
    exact hx_not_edge_min hx_edge_j
  have hStrict : polyPosInt (P j) ⊂ polyPosInt (P i_min) :=
    hStrictNest i_min j hij ⟨x, hx_edge_j, hx_not_edge_min, hw1⟩
  have hSubFin : nestSet j ⊆ nestSet i_min := by
    intro k hk
    simp only [nestSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ssubset_trans hk hStrict
  have hj_in : j ∈ nestSet i_min := by
    simp only [nestSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hStrict
  have hj_not_in : j ∉ nestSet j := by
    simp only [nestSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ssubset_irrefl _
  have hSSubFin : nestSet j ⊂ nestSet i_min :=
    (Finset.ssubset_iff_of_subset hSubFin).mpr ⟨j, hj_in, hj_not_in⟩
  have hCardLt : (nestSet j).card < (nestSet i_min).card :=
    Finset.card_lt_card hSSubFin
  have hCardLe : (nestSet i_min).card ≤ (nestSet j).card :=
    hMinCard j (Finset.mem_univ j)
  omega


theorem saddle_level_cycle_decomposition_and_innermost (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hMan : PolySphereManifoldSpec K)
    (hGen : IsGenericHeightDir K eVertical)
    (hPos : 0 < sphereSaddleMult K eVertical)
    (hWind : WindingEngineSpec)
    (hChordSplit : ∀ (Q_p : List (ℝ × ℝ)), IsSimplePoly2D Q_p → 4 ≤ Q_p.length →
      ∃ (u d : ℕ) (ε : ℤ),
        u < Q_p.length ∧ 2 ≤ d ∧ d + 2 ≤ Q_p.length ∧ (ε = 1 ∨ ε = -1) ∧
        (let Q' := rotList2D Q_p u
         let Q₁ := chordPolyLeft Q' d
         let Q₂ := chordPolyRight Q' d
         IsSimplePoly2D Q' ∧ IsSimplePoly2D Q₁ ∧ IsSimplePoly2D Q₂ ∧
         ∀ (h0 : 0 < Q'.length) (hd : d < Q'.length),
           let q₀ := Q'[0]'h0
           let q_d := Q'[d]'hd
           Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q') ∧
           (∀ p ∈ openSegment ℝ q₀ q_d, wRay Q' p = ε) ∧
           (∃ x₁ ∉ polyEdgeSet2D Q₁, wRay Q₁ x₁ = ε) ∧
           (∃ x₂ ∉ polyEdgeSet2D Q₂, wRay Q₂ x₂ = ε) ∧
           (∀ z ∈ polyEdgeSet2D Q₁ \ segment ℝ q₀ q_d, z ∉ polyEdgeSet2D Q₂ ∧ wRay Q₂ z = 0) ∧
           (∀ z ∈ polyEdgeSet2D Q₂ \ segment ℝ q₀ q_d, z ∉ polyEdgeSet2D Q₁ ∧ wRay Q₁ z = 0))) :
    ∃ (Q : R3) (W_γ : List R3), SaddleSliceCurveSpec K Q W_γ :=
by
  classical
  have hOfDec : ∀ {P : Prop} {inst : Decidable P}, @decide P inst = true → P :=
    fun h => @of_decide_eq_true _ _ h
  have hToDec : ∀ {P : Prop} {inst : Decidable P}, P → @decide P inst = true :=
    fun h => @decide_eq_true _ _ h
  have hInnerZ : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [eVertical, BraidClosure.mkR3]
  have hMemVertListIff : ∀ (t : R3 × R3 × R3) (v : R3),
      v ∈ surfTriVertList t ↔ v ∈ surfTriVerts t := by
    intro t v
    simp [surfTriVertList, surfTriVerts]

  
  have hSadNe : (surfSaddleFinset K eVertical).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmp
    have hZero : sphereSaddleMult K eVertical = 0 := by
      unfold sphereSaddleMult
      rw [hEmp, Finset.sum_empty]
    omega
  obtain ⟨Q, hQ_sad, hQ_min⟩ :=
    Finset.exists_min_image (surfSaddleFinset K eVertical) (fun v : R3 => v 2) hSadNe
  have hQ_filt := Finset.mem_filter.mp hQ_sad
  have hQ_vert : Q ∈ surfVertFinset K := hQ_filt.1
  have hQ_mid4 : 4 ≤ surfMidTriCount K eVertical Q := hQ_filt.2

  let K_s : List (R3 × R3 × R3) := stradTris K (Q 2)
  have hExRootKs : ∃ idx₀ : Fin K_s.length, Q ∈ surfTriVerts (K_s[idx₀.val]'idx₀.isLt) := by
    let L_mid := K.filter (fun t =>
      @decide (Q ∈ surfTriVertList t ∧
        (∃ u ∈ surfTriVertList t, inner ℝ eVertical u < inner ℝ eVertical Q) ∧
        (∃ w ∈ surfTriVertList t, inner ℝ eVertical Q < inner ℝ eVertical w))
        (Classical.propDecidable _))
    have hL_len : 4 ≤ L_mid.length := hQ_mid4
    have h0_lt_L : 0 < L_mid.length := by omega
    let t₀ := L_mid[0]'h0_lt_L
    have ht₀_mem : t₀ ∈ L_mid := List.getElem_mem h0_lt_L
    obtain ⟨ht₀_K, ht₀_dec⟩ := List.mem_filter.mp ht₀_mem
    obtain ⟨hQ_in_t₀, ⟨u₀, hu₀_in, hu₀_lt⟩, ⟨w₀, hw₀_in, hw₀_gt⟩⟩ := hOfDec ht₀_dec
    rw [hInnerZ u₀, hInnerZ Q] at hu₀_lt
    rw [hInnerZ Q, hInnerZ w₀] at hw₀_gt
    have ht₀_strad : isStradTri (Q 2) t₀ := ⟨⟨u₀, hu₀_in, hu₀_lt⟩, ⟨w₀, hw₀_in, hw₀_gt⟩⟩
    have ht₀_Ks : t₀ ∈ K_s :=
      List.mem_filter.mpr ⟨ht₀_K, hToDec ht₀_strad⟩
    obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp ht₀_Ks
    refine ⟨⟨i₀, hi₀_lt⟩, ?_⟩
    rw [hi₀_eq]
    exact (hMemVertListIff t₀ Q).mp hQ_in_t₀
  obtain ⟨idx₀, hQ_in_idx₀⟩ := hExRootKs

  
  obtain ⟨hQ_hull_verts, hNonStrad, ends, hEndsSpec, hEndsPair, hEndsTwin⟩ :=
    saddle_level_tri_slice_classification K hConf hMan hGen Q hQ_vert
  have hRootEnds : Q = (ends idx₀).1 ∨ Q = (ends idx₀).2 := by
    rcases ((hEndsSpec idx₀).2.2.2.2.2).mp hQ_in_idx₀ with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  have hNoLoop : ∀ i : Fin K_s.length, (ends i).1 ≠ (ends i).2 :=
    fun i => (hEndsSpec i).1
  have hNoTwo : ∀ i j : Fin K_s.length,
      ({(ends i).1, (ends i).2} : Set R3) = {(ends j).1, (ends j).2} → i = j := by
    intro i j hEq
    by_contra hne
    exact (hEndsPair i j hne).2 hEq
  have hDegTwo : ∀ (i : Fin K_s.length) (v : R3),
      (v = (ends i).1 ∨ v = (ends i).2) → v ≠ Q →
      ∃! j : Fin K_s.length, j ≠ i ∧ (v = (ends j).1 ∨ v = (ends j).2) :=
    fun i v hv hvQ => (hEndsTwin i v hv hvQ).2
  obtain ⟨M, W_raw, T_raw, hM_pos, ⟨c₀, hc₀_raw⟩, hRawCyc, hRawCov, hRawDisjT, hRawDisjV⟩ :=
    twin_flag_lobe_and_cycle_partition R3 Q K_s.length ends hNoLoop hNoTwo hDegTwo ⟨idx₀, hRootEnds⟩

  
  have hSegFromPair : ∀ {a b c d : R3},
      ({a, b} : Set R3) = {c, d} → segment ℝ a b = segment ℝ c d := by
    intro a b c d hEq
    rw [← convexHull_pair, ← convexHull_pair, hEq]

  let projXYLin : R3 →ₗ[ℝ] (ℝ × ℝ) := {
    toFun := projXY
    map_add' := fun x y => by ext <;> simp [projXY]
    map_smul' := fun r x => by ext <;> simp [projXY]
  }
  have hProjSeg : ∀ a b : R3, projXY '' segment ℝ a b = segment ℝ (projXY a) (projXY b) := by
    intro a b
    rw [← convexHull_pair, ← convexHull_pair]
    simpa [projXYLin, Set.image_pair] using
      LinearMap.image_convexHull projXYLin ({a, b} : Set R3)
  have hProjEmbed : ∀ (z : ℝ) (x : ℝ × ℝ), projXY (embedXYAtZ z x) = x := by
    intro z x
    ext <;> simp [projXY, embedXYAtZ, BraidClosure.mkR3]
  have hEmbedZ : ∀ (z : ℝ) (x : ℝ × ℝ), (embedXYAtZ z x) 2 = z := by
    intro z x
    simp [embedXYAtZ, BraidClosure.mkR3]
  have hEmbedProj : ∀ (z : ℝ) (y : R3), y 2 = z → embedXYAtZ z (projXY y) = y := by
    intro z y hy
    ext idx
    fin_cases idx
    · simp [embedXYAtZ, projXY, BraidClosure.mkR3]
    · simp [embedXYAtZ, projXY, BraidClosure.mkR3]
    · simpa [embedXYAtZ, BraidClosure.mkR3] using hy.symm
  have hInjOnPlane : ∀ y₁ y₂ : R3, y₁ 2 = Q 2 → y₂ 2 = Q 2 → projXY y₁ = projXY y₂ → y₁ = y₂ := by
    intro y₁ y₂ h1 h2 hp
    rw [← hEmbedProj (Q 2) y₁ h1, ← hEmbedProj (Q 2) y₂ h2, hp]
  have hSegZ : ∀ a b : R3, a 2 = Q 2 → b 2 = Q 2 → ∀ y ∈ segment ℝ a b, y 2 = Q 2 := by
    intro a b ha hb y hy
    rw [segment_eq_image₂] at hy
    rcases hy with ⟨⟨u, w⟩, ⟨_, _, huw⟩, rfl⟩
    dsimp only at huw ⊢
    change u * a 2 + w * b 2 = Q 2
    rw [ha, hb, ← add_mul, huw, one_mul]
  have hEmbedMemSegIff : ∀ a b : R3, a 2 = Q 2 → b 2 = Q 2 → ∀ x : ℝ × ℝ,
      x ∈ segment ℝ (projXY a) (projXY b) ↔ embedXYAtZ (Q 2) x ∈ segment ℝ a b := by
    intro a b ha hb x
    rw [← hProjSeg a b]
    constructor
    · rintro ⟨y, hy_seg, rfl⟩
      rwa [hEmbedProj (Q 2) y (hSegZ a b ha hb y hy_seg)]
    · intro hx_emb
      have h := Set.mem_image_of_mem projXY hx_emb
      rwa [hProjEmbed (Q 2) x] at h

  have hNextNeSelf : ∀ {m a : ℕ}, 3 ≤ m → a < m → (a + 1) % m ≠ a := by
    intro m a hm3 ha
    by_cases hlt : a + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : a + 1 = m := by omega
      rw [heq, Nat.mod_self]; omega
  have hNext2NeSelf : ∀ {m a : ℕ}, 3 ≤ m → a < m → (a + 2) % m ≠ a := by
    intro m a hm3 ha
    by_cases hlt : a + 2 < m
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · by_cases heq : a + 2 = m
      · rw [heq, Nat.mod_self]; omega
      · have heq1 : a + 2 = 1 + m := by omega
        rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < m)]
        omega
  have hNextInj : ∀ {m a b : ℕ}, a < m → b < m → (a + 1) % m = (b + 1) % m → a = b := by
    intro m a b ha hb hEq
    by_cases ha1 : a + 1 < m <;> by_cases hb1 : b + 1 < m
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hEq; omega
    · have hbm : b + 1 = m := by omega
      rw [Nat.mod_eq_of_lt ha1, hbm, Nat.mod_self] at hEq; omega
    · have ham : a + 1 = m := by omega
      rw [ham, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hEq; omega
    · omega

  have hCycleToSimple2D : ∀ (W : List R3) (T : Fin W.length → Fin K_s.length),
      3 ≤ W.length →
      W.Nodup →
      Function.Injective T →
      (∀ k : Fin W.length,
        let next := (k.val + 1) % W.length
        have hn : next < W.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
        ({(ends (T k)).1, (ends (T k)).2} : Set R3) = {W[k.val]'k.isLt, W[next]'hn}) →
      (∀ k : Fin W.length, (W[k.val]'k.isLt) 2 = Q 2) ∧
      IsSimplePoly2D (W.map projXY) := by
    intro W T hm3 hNodupW hInjT hMatch
    have hVertZ : ∀ k : Fin W.length, (W[k.val]'k.isLt) 2 = Q 2 := by
      intro k
      have hMem : W[k.val]'k.isLt ∈ ({(ends (T k)).1, (ends (T k)).2} : Set R3) := by
        rw [hMatch k]
        exact Or.inl rfl
      rcases hMem with hEq | hEq
      · rw [hEq]; exact (hEndsSpec (T k)).2.1
      · rw [hEq]; exact (hEndsSpec (T k)).2.2.1
    refine ⟨hVertZ, ?_⟩
    let P := W.map projXY
    have hLenP : P.length = W.length := List.length_map _
    have hm_pos : 0 < W.length := by omega
    refine ⟨by rw [hLenP]; exact hm3, ?_, ?_, ?_⟩
    · intro i hEqP
      let i0 : Fin W.length := ⟨i.val, hLenP ▸ i.isLt⟩
      let i1 : Fin W.length := ⟨(i.val + 1) % W.length, Nat.mod_lt _ hm_pos⟩
      have hEqP' : projXY (W[i0.val]'i0.isLt) = projXY (W[i1.val]'i1.isLt) := by
        simpa [P, i0, i1, hLenP] using hEqP
      have hEqW : W[i0.val]'i0.isLt = W[i1.val]'i1.isLt :=
        hInjOnPlane _ _ (hVertZ i0) (hVertZ i1) hEqP'
      have hIdxEq : i0.val = i1.val := (hNodupW.getElem_inj_iff).mp hEqW
      exact hNextNeSelf hm3 i0.isLt hIdxEq.symm
    · intro i x ⟨hx1, hx2⟩
      let i0 : Fin W.length := ⟨i.val, hLenP ▸ i.isLt⟩
      let i1 : Fin W.length := ⟨(i.val + 1) % W.length, Nat.mod_lt _ hm_pos⟩
      let i2 : Fin W.length := ⟨(i.val + 2) % W.length, Nat.mod_lt _ hm_pos⟩
      have hx1' : x ∈ segment ℝ (projXY (W[i0.val]'i0.isLt)) (projXY (W[i1.val]'i1.isLt)) := by
        simpa [P, i0, i1, hLenP] using hx1
      have hx2' : x ∈ segment ℝ (projXY (W[i1.val]'i1.isLt)) (projXY (W[i2.val]'i2.isLt)) := by
        simpa [P, i1, i2, hLenP] using hx2
      let y : R3 := embedXYAtZ (Q 2) x
      have hy1 : y ∈ segment ℝ (W[i0.val]'i0.isLt) (W[i1.val]'i1.isLt) :=
        (hEmbedMemSegIff _ _ (hVertZ i0) (hVertZ i1) x).mp hx1'
      have hy2 : y ∈ segment ℝ (W[i1.val]'i1.isLt) (W[i2.val]'i2.isLt) :=
        (hEmbedMemSegIff _ _ (hVertZ i1) (hVertZ i2) x).mp hx2'
      have hi1_next : (i1.val + 1) % W.length = i2.val := by
        dsimp only [i1, i2]
        exact Nat.mod_add_mod (i.val + 1) W.length 1
      have hPair1 : ({(ends (T i1)).1, (ends (T i1)).2} : Set R3) =
          {W[i1.val]'i1.isLt, W[i2.val]'i2.isLt} := by
        have hM1 := hMatch i1
        dsimp only at hM1
        have hGetEq : W[(i1.val + 1) % W.length]'(Nat.mod_lt _ hm_pos) = W[i2.val]'i2.isLt := by
          simp only [hi1_next]
        rwa [hGetEq] at hM1
      have hSeg0 : segment ℝ (ends (T i0)).1 (ends (T i0)).2 =
          segment ℝ (W[i0.val]'i0.isLt) (W[i1.val]'i1.isLt) :=
        hSegFromPair (hMatch i0)
      have hSeg1 : segment ℝ (ends (T i1)).1 (ends (T i1)).2 =
          segment ℝ (W[i1.val]'i1.isLt) (W[i2.val]'i2.isLt) :=
        hSegFromPair hPair1
      have hNe01 : i0 ≠ i1 :=
        fun h => hNextNeSelf hm3 i0.isLt (congrArg (Fin.val : Fin W.length → ℕ) h).symm
      have hNeT : T i0 ≠ T i1 := fun h => hNe01 (hInjT h)
      have hy_inter : y ∈ ({(ends (T i0)).1, (ends (T i0)).2} : Set R3) ∩
          {(ends (T i1)).1, (ends (T i1)).2} := by
        rw [← (hEndsPair (T i0) (T i1) hNeT).1, hSeg0, hSeg1]
        exact ⟨hy1, hy2⟩
      rw [hMatch i0, hPair1] at hy_inter
      have hy_eq : y = W[i1.val]'i1.isLt := by
        rcases hy_inter with ⟨hA | hA, hB | hB⟩
        · exact hB
        · exfalso
          have h02 : i0.val = i2.val := (hNodupW.getElem_inj_iff).mp (hA.symm.trans hB)
          exact hNext2NeSelf hm3 i0.isLt h02.symm
        · exact hA
        · exact hA
      have hx_eq : x = projXY (W[i1.val]'i1.isLt) := by
        rw [← hProjEmbed (Q 2) x]
        exact congrArg projXY hy_eq
      rw [Set.mem_singleton_iff]
      simpa [P, i1, hLenP] using hx_eq
    · intro i j hij hij1 hji1
      rw [Set.disjoint_left]
      intro x hxi hxj
      let i0 : Fin W.length := ⟨i.val, hLenP ▸ i.isLt⟩
      let i1 : Fin W.length := ⟨(i.val + 1) % W.length, Nat.mod_lt _ hm_pos⟩
      let j0 : Fin W.length := ⟨j.val, hLenP ▸ j.isLt⟩
      let j1 : Fin W.length := ⟨(j.val + 1) % W.length, Nat.mod_lt _ hm_pos⟩
      have hxi' : x ∈ segment ℝ (projXY (W[i0.val]'i0.isLt)) (projXY (W[i1.val]'i1.isLt)) := by
        simpa [P, i0, i1, hLenP] using hxi
      have hxj' : x ∈ segment ℝ (projXY (W[j0.val]'j0.isLt)) (projXY (W[j1.val]'j1.isLt)) := by
        simpa [P, j0, j1, hLenP] using hxj
      let y : R3 := embedXYAtZ (Q 2) x
      have hyi : y ∈ segment ℝ (W[i0.val]'i0.isLt) (W[i1.val]'i1.isLt) :=
        (hEmbedMemSegIff _ _ (hVertZ i0) (hVertZ i1) x).mp hxi'
      have hyj : y ∈ segment ℝ (W[j0.val]'j0.isLt) (W[j1.val]'j1.isLt) :=
        (hEmbedMemSegIff _ _ (hVertZ j0) (hVertZ j1) x).mp hxj'
      have hNe_ij : i0 ≠ j0 := fun h => hij (congrArg (Fin.val : Fin W.length → ℕ) h)
      have hNeT : T i0 ≠ T j0 := fun h => hNe_ij (hInjT h)
      have hy_inter : y ∈ ({(ends (T i0)).1, (ends (T i0)).2} : Set R3) ∩
          {(ends (T j0)).1, (ends (T j0)).2} := by
        rw [← (hEndsPair (T i0) (T j0) hNeT).1,
            hSegFromPair (hMatch i0), hSegFromPair (hMatch j0)]
        exact ⟨hyi, hyj⟩
      rw [hMatch i0, hMatch j0] at hy_inter
      rcases hy_inter with ⟨hA | hA, hB | hB⟩
      · exact hij ((hNodupW.getElem_inj_iff).mp (hA.symm.trans hB))
      · have hEq : i0.val = j1.val := (hNodupW.getElem_inj_iff).mp (hA.symm.trans hB)
        exact hji1 (by simpa [i0, j1, hLenP] using hEq.symm)
      · have hEq : i1.val = j0.val := (hNodupW.getElem_inj_iff).mp (hA.symm.trans hB)
        exact hij1 (by simpa [i1, j0, hLenP] using hEq)
      · have hEq1 : i1.val = j1.val := (hNodupW.getElem_inj_iff).mp (hA.symm.trans hB)
        exact hij (hNextInj i0.isLt j0.isLt hEq1)

  
  have hRevLen : ∀ {α : Type} (L : List α), (revKeepHead L).length = L.length := by
    intro α L; cases L <;> simp [revKeepHead]
  have hRevMap : ∀ {α β : Type} (f : α → β) (L : List α),
      (revKeepHead L).map f = revKeepHead (L.map f) := by
    intro α β f L; cases L <;> simp [revKeepHead, List.map_reverse]
  have hRevHeadOpt : ∀ {α : Type} (L : List α), (revKeepHead L)[0]? = L[0]? := by
    intro α L; cases L <;> rfl
  have hRevMemIff : ∀ {α : Type} (L : List α) (v : α), v ∈ revKeepHead L ↔ v ∈ L := by
    intro α L v; cases L <;> simp [revKeepHead, List.mem_reverse]
  have hRevNodup : ∀ {α : Type} (L : List α), L.Nodup → (revKeepHead L).Nodup := by
    intro α L hN
    cases L with
    | nil => exact hN
    | cons x xs =>
      dsimp only [revKeepHead]
      rw [List.nodup_cons] at hN ⊢
      exact ⟨fun hm => hN.1 (List.mem_reverse.mp hm), List.nodup_reverse.mpr hN.2⟩
  have hRevGetZero : ∀ {α : Type} (L : List α) (h0 : 0 < (revKeepHead L).length),
      (revKeepHead L)[0]'h0 = L[0]'(Nat.lt_of_lt_of_eq h0 (hRevLen L)) := by
    intro α L h0
    cases L with
    | nil => simp [revKeepHead] at h0
    | cons x xs => rfl
  have hRevGetPos : ∀ {α : Type} (L : List α) (k : ℕ) (hk : k < (revKeepHead L).length)
      (hk_pos : 0 < k),
      (revKeepHead L)[k]'hk =
        L[L.length - k]'(by have hk' := Nat.lt_of_lt_of_eq hk (hRevLen L); omega) := by
    intro α L k hk hk_pos
    cases L with
    | nil => simp [revKeepHead] at hk
    | cons x xs =>
      cases k with
      | zero => omega
      | succ r =>
        have hr_rev : r < xs.reverse.length := by simpa [revKeepHead] using hk
        have hr_xs : r < xs.length := by simpa using hr_rev
        have hLhs : (revKeepHead (x :: xs))[r + 1]'hk = xs[xs.length - 1 - r]'(by omega) := by
          change xs.reverse[r]'hr_rev = xs[xs.length - 1 - r]'(by omega)
          exact List.getElem_reverse hr_rev
        have hIdx : (x :: xs).length - (r + 1) = (xs.length - 1 - r) + 1 := by
          simp only [List.length_cons]; omega
        have hRhs : (x :: xs)[(x :: xs).length - (r + 1)]'(by simp only [List.length_cons]; omega) =
            xs[xs.length - 1 - r]'(by omega) := by
          simp only [hIdx, List.getElem_cons_succ]
        exact hLhs.trans hRhs.symm
  have hRevEdgePair : ∀ (L : List R3), 3 ≤ L.length →
      ∀ (k : ℕ) (hk_rev : k < (revKeepHead L).length),
        let m := L.length
        let next := (k + 1) % (revKeepHead L).length
        have hn : next < (revKeepHead L).length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk_rev)
        let rk := m - 1 - k
        have hrk : rk < m := by have hkL := Nat.lt_of_lt_of_eq hk_rev (hRevLen L); omega
        let rnext := (rk + 1) % m
        have hrn : rnext < m := Nat.mod_lt _ (by omega)
        ({(revKeepHead L)[k]'hk_rev, (revKeepHead L)[next]'hn} : Set R3) =
          {L[rk]'hrk, L[rnext]'hrn} := by
    intro L hm3 k hk_rev
    have hk_lt : k < L.length := Nat.lt_of_lt_of_eq hk_rev (hRevLen L)
    by_cases hk0 : k = 0
    · have hNext1 : (k + 1) % (revKeepHead L).length = 1 := by
        rw [hk0, hRevLen]; exact Nat.mod_eq_of_lt (by omega)
      have hRk : L.length - 1 - k = L.length - 1 := by omega
      have hRn : (L.length - 1 - k + 1) % L.length = 0 := by
        have hsum : L.length - 1 - k + 1 = L.length := by omega
        rw [hsum, Nat.mod_self]
      have hA : (revKeepHead L)[k]'hk_rev = L[0]'(by omega) := by
        have h0 : (revKeepHead L)[k]'hk_rev = (revKeepHead L)[0]'(by rw [hRevLen]; omega) := by
          simp only [hk0]
        exact h0.trans (hRevGetZero L _)
      have hB : (revKeepHead L)[(k + 1) % (revKeepHead L).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_rev)) =
          L[L.length - 1]'(by omega) := by
        have h1 : (revKeepHead L)[(k + 1) % (revKeepHead L).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_rev)) =
            (revKeepHead L)[1]'(by rw [hRevLen]; omega) := by
          simp only [hNext1]
        exact h1.trans (hRevGetPos L 1 (by rw [hRevLen]; omega) (by omega))
      have hC : L[L.length - 1 - k]'(by omega) = L[L.length - 1]'(by omega) := by
        simp only [hRk]
      have hD : L[(L.length - 1 - k + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
          L[0]'(by omega) := by
        simp only [hRn]
      dsimp only
      rw [hA, hB, hC, hD]
      exact Set.pair_comm _ _
    · by_cases hk_last : k + 1 = L.length
      · have hNext0 : (k + 1) % (revKeepHead L).length = 0 := by
          rw [hRevLen, hk_last, Nat.mod_self]
        have hRk : L.length - 1 - k = 0 := by omega
        have hRn : (L.length - 1 - k + 1) % L.length = 1 := by
          rw [hRk]; exact Nat.mod_eq_of_lt (by omega)
        have hSub1 : L.length - k = 1 := by omega
        have hA : (revKeepHead L)[k]'hk_rev = L[1]'(by omega) := by
          rw [hRevGetPos L k hk_rev (by omega)]
          simp only [hSub1]
        have hB : (revKeepHead L)[(k + 1) % (revKeepHead L).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_rev)) =
            L[0]'(by omega) := by
          have h0 : (revKeepHead L)[(k + 1) % (revKeepHead L).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_rev)) =
              (revKeepHead L)[0]'(by rw [hRevLen]; omega) := by
            simp only [hNext0]
          exact h0.trans (hRevGetZero L _)
        have hC : L[L.length - 1 - k]'(by omega) = L[0]'(by omega) := by
          simp only [hRk]
        have hD : L[(L.length - 1 - k + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
            L[1]'(by omega) := by
          simp only [hRn]
        dsimp only
        rw [hA, hB, hC, hD]
        exact Set.pair_comm _ _
      · have hk_lt1 : k + 1 < L.length := by omega
        have hNext : (k + 1) % (revKeepHead L).length = k + 1 := by
          rw [hRevLen]; exact Nat.mod_eq_of_lt hk_lt1
        have hRn : (L.length - 1 - k + 1) % L.length = L.length - k := by
          have hsum : L.length - 1 - k + 1 = L.length - k := by omega
          rw [hsum]; exact Nat.mod_eq_of_lt (by omega)
        have hSubNext : L.length - (k + 1) = L.length - 1 - k := by omega
        have hA : (revKeepHead L)[k]'hk_rev = L[L.length - k]'(by omega) :=
          hRevGetPos L k hk_rev (by omega)
        have hB : (revKeepHead L)[(k + 1) % (revKeepHead L).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_rev)) =
            L[L.length - 1 - k]'(by omega) := by
          have h1 : (revKeepHead L)[(k + 1) % (revKeepHead L).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_rev)) =
              (revKeepHead L)[k + 1]'(by rw [hRevLen]; omega) := by
            simp only [hNext]
          rw [h1, hRevGetPos L (k + 1) (by rw [hRevLen]; omega) (by omega)]
          simp only [hSubNext]
        have hD : L[(L.length - 1 - k + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
            L[L.length - k]'(by omega) := by
          simp only [hRn]
        dsimp only
        rw [hA, hB, hD]
        exact Set.pair_comm _ _

  have hTriOnly : ∀ Q_p : List (ℝ × ℝ), IsSimplePoly2D Q_p →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), PolyTriangulationData Q_p ε tris := by
    intro Q_p hS
    obtain ⟨ε, tris, hT, _⟩ := meisters_polygon_triangulation_and_parabola_homeo hWind Q_p hS
    exact ⟨ε, tris, hT⟩
  obtain ⟨hRevPoly2D, hShoelacePos⟩ :=
    ccw_poly_orientation_and_shoelace_pos hWind hTriOnly hChordSplit

  have hRawSimp : ∀ c : Fin M,
      (∀ k : Fin (W_raw c).length, ((W_raw c)[k.val]'k.isLt) 2 = Q 2) ∧
      IsSimplePoly2D ((W_raw c).map projXY) := by
    intro c
    obtain ⟨hm3, hNod, hInj, _, hMatch⟩ := hRawCyc c
    exact hCycleToSimple2D (W_raw c) (T_raw c) hm3 hNod hInj hMatch

  let isPosRaw : Fin M → Bool := fun c =>
    @decide (∃ x₀ ∉ polyEdgeSet2D ((W_raw c).map projXY), wRay ((W_raw c).map projXY) x₀ = 1)
      (Classical.propDecidable _)
  let W_ori : Fin M → List R3 := fun c =>
    if isPosRaw c = true then W_raw c else revKeepHead (W_raw c)
  have hOriLenEq : ∀ c : Fin M, (W_ori c).length = (W_raw c).length := by
    intro c
    dsimp only [W_ori]
    split_ifs with h
    · rfl
    · exact hRevLen (W_raw c)
  let T_ori : ∀ c : Fin M, Fin (W_ori c).length → Fin K_s.length := fun c k =>
    if h : isPosRaw c = true then
      T_raw c ⟨k.val, (hOriLenEq c) ▸ k.isLt⟩
    else
      T_raw c ⟨(W_raw c).length - 1 - k.val,
        by have hk := Nat.lt_of_lt_of_eq k.isLt (hOriLenEq c); omega⟩

  have hc₀_ori : (W_ori c₀)[0]? = some Q := by
    dsimp only [W_ori]
    split_ifs with h
    · exact hc₀_raw
    · rw [hRevHeadOpt]; exact hc₀_raw

  have hOriCyc : ∀ c : Fin M,
      3 ≤ (W_ori c).length ∧
      (W_ori c).Nodup ∧
      Function.Injective (T_ori c) ∧
      (((W_ori c)[0]? = some Q ∧ ∀ k : Fin (W_ori c).length, 0 < k.val → (W_ori c)[k.val]'k.isLt ≠ Q) ∨
       (∀ k : Fin (W_ori c).length, (W_ori c)[k.val]'k.isLt ≠ Q)) ∧
      (∀ k : Fin (W_ori c).length,
        let next := (k.val + 1) % (W_ori c).length
        have hn : next < (W_ori c).length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
        ({(ends (T_ori c k)).1, (ends (T_ori c k)).2} : Set R3) =
          {(W_ori c)[k.val]'k.isLt, (W_ori c)[next]'hn}) := by
    intro c
    obtain ⟨hm3, hNod, hInj, hPinch, hMatch⟩ := hRawCyc c
    by_cases hPos_c : isPosRaw c = true
    · have hW : W_ori c = W_raw c := if_pos hPos_c
      refine ⟨by rw [hW]; exact hm3, by rw [hW]; exact hNod, ?_, ?_, ?_⟩
      · intro k₁ k₂ hEq
        dsimp only [T_ori] at hEq
        rw [dif_pos hPos_c, dif_pos hPos_c] at hEq
        have hFin := hInj hEq
        exact Fin.ext (congrArg (Fin.val : Fin (W_raw c).length → ℕ) hFin)
      · rcases hPinch with ⟨h0, hRest⟩ | hFree
        · left
          refine ⟨by rw [hW]; exact h0, fun k hk => ?_⟩
          have hk' : k.val < (W_raw c).length := Nat.lt_of_lt_of_eq k.isLt (hOriLenEq c)
          have hGet : (W_ori c)[k.val]'k.isLt = (W_raw c)[k.val]'hk' := by simp [hW]
          rw [hGet]
          exact hRest ⟨k.val, hk'⟩ hk
        · right
          intro k
          have hk' : k.val < (W_raw c).length := Nat.lt_of_lt_of_eq k.isLt (hOriLenEq c)
          have hGet : (W_ori c)[k.val]'k.isLt = (W_raw c)[k.val]'hk' := by simp [hW]
          rw [hGet]
          exact hFree ⟨k.val, hk'⟩
      · intro k
        dsimp only [T_ori]
        rw [dif_pos hPos_c]
        have hk' : k.val < (W_raw c).length := Nat.lt_of_lt_of_eq k.isLt (hOriLenEq c)
        have hM := hMatch ⟨k.val, hk'⟩
        simpa [hW] using hM
    · have hW : W_ori c = revKeepHead (W_raw c) := if_neg hPos_c
      refine ⟨by rw [hW, hRevLen]; exact hm3, by rw [hW]; exact hRevNodup _ hNod, ?_, ?_, ?_⟩
      · intro k₁ k₂ hEq
        dsimp only [T_ori] at hEq
        rw [dif_neg hPos_c, dif_neg hPos_c] at hEq
        have hVal : (W_raw c).length - 1 - k₁.val = (W_raw c).length - 1 - k₂.val :=
          congrArg (Fin.val : Fin (W_raw c).length → ℕ) (hInj hEq)
        have hk₁ : k₁.val < (W_raw c).length := Nat.lt_of_lt_of_eq k₁.isLt (hOriLenEq c)
        have hk₂ : k₂.val < (W_raw c).length := Nat.lt_of_lt_of_eq k₂.isLt (hOriLenEq c)
        exact Fin.ext (by omega)
      · rcases hPinch with ⟨h0, hRest⟩ | hFree
        · left
          refine ⟨by rw [hW, hRevHeadOpt]; exact h0, fun k hk => ?_⟩
          have hk_raw : k.val < (W_raw c).length := Nat.lt_of_lt_of_eq k.isLt (hOriLenEq c)
          have hk_rev : k.val < (revKeepHead (W_raw c)).length :=
            Nat.lt_of_lt_of_eq hk_raw (hRevLen (W_raw c)).symm
          have hk_pos : 0 < k.val := hk
          have hGet : (W_ori c)[k.val]'k.isLt = (revKeepHead (W_raw c))[k.val]'hk_rev := by
            simp [hW]
          rw [hGet, hRevGetPos (W_raw c) k.val hk_rev hk_pos]
          exact hRest ⟨(W_raw c).length - k.val, by omega⟩
            (show 0 < (W_raw c).length - k.val by omega)
        · right
          intro k
          let v_k : R3 := (W_ori c)[k.val]'k.isLt
          have hMem : v_k ∈ W_raw c := by
            have hm : v_k ∈ W_ori c := List.getElem_mem k.isLt
            rw [hW, hRevMemIff] at hm
            exact hm
          obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hMem
          change v_k ≠ Q
          rw [← hr_eq]
          exact hFree ⟨r, hr⟩
      · intro k
        dsimp only [T_ori]
        rw [dif_neg hPos_c]
        have hk_raw : k.val < (W_raw c).length := Nat.lt_of_lt_of_eq k.isLt (hOriLenEq c)
        have hk_rev : k.val < (revKeepHead (W_raw c)).length :=
          Nat.lt_of_lt_of_eq hk_raw (hRevLen (W_raw c)).symm
        let rk : Fin (W_raw c).length := ⟨(W_raw c).length - 1 - k.val, by omega⟩
        have hPairRev := hRevEdgePair (W_raw c) hm3 k.val hk_rev
        have hM := hMatch rk
        have hLhsEq : ({(W_ori c)[k.val]'k.isLt,
            (W_ori c)[(k.val + 1) % (W_ori c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Set R3) =
            {(revKeepHead (W_raw c))[k.val]'hk_rev,
             (revKeepHead (W_raw c))[(k.val + 1) % (revKeepHead (W_raw c)).length]'
               (Nat.mod_lt _ (Nat.zero_lt_of_lt hk_rev))} := by
          simp [hW]
        rw [hLhsEq]
        exact hM.trans hPairRev.symm

  have hOriCov : ∀ idx : Fin K_s.length, ∃ (c : Fin M) (k : Fin (W_ori c).length), T_ori c k = idx := by
    intro idx
    obtain ⟨c, k_raw, hk_raw⟩ := hRawCov idx
    by_cases hPos_c : isPosRaw c = true
    · refine ⟨c, ⟨k_raw.val, by rw [hOriLenEq c]; exact k_raw.isLt⟩, ?_⟩
      dsimp only [T_ori]
      rw [dif_pos hPos_c]
      exact hk_raw
    · refine ⟨c, ⟨(W_raw c).length - 1 - k_raw.val, by rw [hOriLenEq c]; omega⟩, ?_⟩
      dsimp only [T_ori]
      rw [dif_neg hPos_c]
      have hSub : (W_raw c).length - 1 - ((W_raw c).length - 1 - k_raw.val) = k_raw.val := by
        omega
      have hFinEq : (⟨(W_raw c).length - 1 - ((W_raw c).length - 1 - k_raw.val),
          by omega⟩ : Fin (W_raw c).length) = k_raw := Fin.ext hSub
      rw [hFinEq]
      exact hk_raw

  have hOriDisjT : ∀ (c₁ c₂ : Fin M) (k₁ : Fin (W_ori c₁).length) (k₂ : Fin (W_ori c₂).length),
      c₁ ≠ c₂ → T_ori c₁ k₁ ≠ T_ori c₂ k₂ := by
    intro c₁ c₂ k₁ k₂ hne
    have hExR : ∀ (c : Fin M) (k : Fin (W_ori c).length),
        ∃ kr : Fin (W_raw c).length, T_ori c k = T_raw c kr := by
      intro c k
      dsimp only [T_ori]
      split_ifs with h <;> exact ⟨_, rfl⟩
    obtain ⟨kr₁, hkr₁⟩ := hExR c₁ k₁
    obtain ⟨kr₂, hkr₂⟩ := hExR c₂ k₂
    rw [hkr₁, hkr₂]
    exact hRawDisjT c₁ c₂ kr₁ kr₂ hne

  have hOriDisjV : ∀ c₁ c₂ : Fin M, c₁ ≠ c₂ → ∀ v : R3, v ≠ Q → v ∈ W_ori c₁ → v ∉ W_ori c₂ := by
    intro c₁ c₂ hne v hvQ hv1 hv2
    have hv1' : v ∈ W_raw c₁ := by
      dsimp only [W_ori] at hv1
      split_ifs at hv1 with h1
      · exact hv1
      · exact (hRevMemIff _ _).mp hv1
    have hv2' : v ∈ W_raw c₂ := by
      dsimp only [W_ori] at hv2
      split_ifs at hv2 with h2
      · exact hv2
      · exact (hRevMemIff _ _).mp hv2
    exact hRawDisjV c₁ c₂ hne v hvQ hv1' hv2'

  let P_ori : Fin M → List (ℝ × ℝ) := fun c => (W_ori c).map projXY
  have hOriVertZAndSimp : ∀ c : Fin M,
      (∀ k : Fin (W_ori c).length, ((W_ori c)[k.val]'k.isLt) 2 = Q 2) ∧
      IsSimplePoly2D (P_ori c) := by
    intro c
    obtain ⟨hm3, hNod, hInj, _, hMatch⟩ := hOriCyc c
    exact hCycleToSimple2D (W_ori c) (T_ori c) hm3 hNod hInj hMatch

  have hOriPosW : ∀ c : Fin M, ∃ x₀ ∉ polyEdgeSet2D (P_ori c), wRay (P_ori c) x₀ = 1 := by
    intro c
    by_cases hPos_c : isPosRaw c = true
    · have hW : W_ori c = W_raw c := if_pos hPos_c
      dsimp only [P_ori]
      rw [hW]
      exact hOfDec hPos_c
    · have hNotEx : ¬ ∃ x₀ ∉ polyEdgeSet2D ((W_raw c).map projXY),
          wRay ((W_raw c).map projXY) x₀ = 1 := by
        intro hEx
        exact hPos_c (hToDec hEx)
      let P_r := (W_raw c).map projXY
      have hSimp_r : IsSimplePoly2D P_r := (hRawSimp c).2
      obtain ⟨ε_r, tris_r, hPT_r, _⟩ :=
        meisters_polygon_triangulation_and_parabola_homeo hWind P_r hSimp_r
      have h0_lt_Pr : 0 < P_r.length := by have h3 := hSimp_r.1; omega
      obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 P_r hSimp_r ⟨0, h0_lt_Pr⟩
      let a_r := P_r[0]'h0_lt_Pr
      let b_r := P_r[(0 + 1) % P_r.length]'(Nat.mod_lt _ h0_lt_Pr)
      let mid_r := (1 / 2 : ℝ) • a_r + (1 / 2 : ℝ) • b_r
      let nL_r := (-(b_r.2 - a_r.2), b_r.1 - a_r.1)
      let p_plus := mid_r + (δ₀ / 2) • nL_r
      let p_minus := mid_r - (δ₀ / 2) • nL_r
      have hJumpHalf : p_plus ∉ polyEdgeSet2D P_r ∧ p_minus ∉ polyEdgeSet2D P_r ∧
          wRay P_r p_plus - wRay P_r p_minus = 1 :=
        hJump (δ₀ / 2) (by linarith) (by linarith)
      rcases hJumpHalf with ⟨hp_plus_out, hp_minus_out, hDiff1⟩
      have hw_plus_cases : wRay P_r p_plus = 0 ∨ wRay P_r p_plus = ε_r :=
        (hPT_r.2.2.2.2.1 p_plus hp_plus_out).2
      have hw_minus_cases : wRay P_r p_minus = 0 ∨ wRay P_r p_minus = ε_r :=
        (hPT_r.2.2.2.2.1 p_minus hp_minus_out).2
      have hε_neg : ε_r = -1 := by
        rcases hPT_r.1 with rfl | hneg
        · exfalso
          have hw1 : wRay P_r p_plus = 1 := by
            rcases hw_plus_cases with h0 | h1 <;> rcases hw_minus_cases with h2 | h3 <;> omega
          exact hNotEx ⟨p_plus, hp_plus_out, hw1⟩
        · exact hneg
      have hw_minus_neg1 : wRay P_r p_minus = -1 := by
        rw [hε_neg] at hw_plus_cases hw_minus_cases
        rcases hw_plus_cases with h0 | h1 <;> rcases hw_minus_cases with h2 | h3 <;> omega
      obtain ⟨_, hEdgeEq_r, hwRev_r⟩ := hRevPoly2D P_r hSimp_r
      have hP_ori_eq : P_ori c = revKeepHead P_r := by
        dsimp only [P_ori, W_ori, P_r]
        rw [if_neg hPos_c, hRevMap]
      refine ⟨p_minus, ?_, ?_⟩
      · rw [hP_ori_eq, hEdgeEq_r]
        exact hp_minus_out
      · rw [hP_ori_eq, hwRev_r p_minus, hw_minus_neg1]
        norm_num

  
  let q₀ : ℝ × ℝ := projXY Q
  have hOriPinch2D : ∀ c : Fin M,
      ((P_ori c)[0]? = some q₀ ∧ ∀ k : Fin (P_ori c).length, 0 < k.val → (P_ori c)[k.val]'k.isLt ≠ q₀) ∨
      q₀ ∉ polyEdgeSet2D (P_ori c) := by
    intro c
    have hLenP : (P_ori c).length = (W_ori c).length := List.length_map _
    rcases (hOriCyc c).2.2.2.1 with ⟨h0, hPosNe⟩ | hFree
    · left
      refine ⟨by simp [P_ori, q₀, List.getElem?_map, h0], fun k hk_pos hEq_q => ?_⟩
      let kW : Fin (W_ori c).length := ⟨k.val, hLenP ▸ k.isLt⟩
      have hProjEq : projXY ((W_ori c)[kW.val]'kW.isLt) = projXY Q := by
        simpa [P_ori, q₀, kW] using hEq_q
      have hWEq : (W_ori c)[kW.val]'kW.isLt = Q :=
        hInjOnPlane _ _ ((hOriVertZAndSimp c).1 kW) rfl hProjEq
      exact hPosNe kW hk_pos hWEq
    · right
      intro hq_mem
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hq_mem
      rcases hq_mem with ⟨kP, hq_seg⟩
      have hm_pos : 0 < (W_ori c).length := by have h3 := (hOriCyc c).1; omega
      let kW : Fin (W_ori c).length := ⟨kP.val, hLenP ▸ kP.isLt⟩
      let kWn : Fin (W_ori c).length := ⟨(kW.val + 1) % (W_ori c).length, Nat.mod_lt _ hm_pos⟩
      have hq_seg' : q₀ ∈ segment ℝ (projXY ((W_ori c)[kW.val]'kW.isLt))
          (projXY ((W_ori c)[kWn.val]'kWn.isLt)) := by
        simpa [P_ori, kW, kWn, hLenP] using hq_seg
      have hQ_seg : Q ∈ segment ℝ ((W_ori c)[kW.val]'kW.isLt) ((W_ori c)[kWn.val]'kWn.isLt) := by
        have hEmb := (hEmbedMemSegIff _ _ ((hOriVertZAndSimp c).1 kW)
          ((hOriVertZAndSimp c).1 kWn) q₀).mp hq_seg'
        rwa [hEmbedProj (Q 2) Q rfl] at hEmb
      let idx := T_ori c kW
      have hSegEq : segment ℝ (ends idx).1 (ends idx).2 =
          segment ℝ ((W_ori c)[kW.val]'kW.isLt) ((W_ori c)[kWn.val]'kWn.isLt) :=
        hSegFromPair ((hOriCyc c).2.2.2.2 kW)
      have hQ_hull : Q ∈ surfTriHull (K_s[idx.val]'idx.isLt) := by
        have hSlice := (hEndsSpec idx).2.2.2.1
        rw [hSegEq] at hSlice
        rw [← hSlice] at hQ_seg
        exact hQ_seg.1
      have ht_K : K_s[idx.val]'idx.isLt ∈ K :=
        (List.mem_filter.mp (List.getElem_mem idx.isLt)).1
      have hQ_vert_t : Q ∈ surfTriVerts (K_s[idx.val]'idx.isLt) :=
        hQ_hull_verts _ ht_K hQ_hull
      have hQ_ends : (ends idx).1 = Q ∨ (ends idx).2 = Q :=
        ((hEndsSpec idx).2.2.2.2.2).mp hQ_vert_t
      have hQ_pair : Q ∈ ({(ends idx).1, (ends idx).2} : Set R3) := by
        rcases hQ_ends with h1 | h2
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      rw [(hOriCyc c).2.2.2.2 kW] at hQ_pair
      rcases hQ_pair with hEq | hEq
      · exact hFree kW hEq.symm
      · exact hFree kWn hEq.symm

  have hOriDisj2D : ∀ c₁ c₂ : Fin M, c₁ ≠ c₂ →
      polyEdgeSet2D (P_ori c₁) ∩ polyEdgeSet2D (P_ori c₂) ⊆ {q₀} := by
    intro c₁ c₂ hne x ⟨hx1, hx2⟩
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hx1 hx2
    rcases hx1 with ⟨k₁P, hx1_seg⟩
    rcases hx2 with ⟨k₂P, hx2_seg⟩
    have hLen1 : (P_ori c₁).length = (W_ori c₁).length := List.length_map _
    have hLen2 : (P_ori c₂).length = (W_ori c₂).length := List.length_map _
    have hm1_pos : 0 < (W_ori c₁).length := by have h3 := (hOriCyc c₁).1; omega
    have hm2_pos : 0 < (W_ori c₂).length := by have h3 := (hOriCyc c₂).1; omega
    let k₁ : Fin (W_ori c₁).length := ⟨k₁P.val, hLen1 ▸ k₁P.isLt⟩
    let k₁n : Fin (W_ori c₁).length := ⟨(k₁.val + 1) % (W_ori c₁).length, Nat.mod_lt _ hm1_pos⟩
    let k₂ : Fin (W_ori c₂).length := ⟨k₂P.val, hLen2 ▸ k₂P.isLt⟩
    let k₂n : Fin (W_ori c₂).length := ⟨(k₂.val + 1) % (W_ori c₂).length, Nat.mod_lt _ hm2_pos⟩
    have hx1' : x ∈ segment ℝ (projXY ((W_ori c₁)[k₁.val]'k₁.isLt))
        (projXY ((W_ori c₁)[k₁n.val]'k₁n.isLt)) := by
      simpa [P_ori, k₁, k₁n, hLen1] using hx1_seg
    have hx2' : x ∈ segment ℝ (projXY ((W_ori c₂)[k₂.val]'k₂.isLt))
        (projXY ((W_ori c₂)[k₂n.val]'k₂n.isLt)) := by
      simpa [P_ori, k₂, k₂n, hLen2] using hx2_seg
    let y : R3 := embedXYAtZ (Q 2) x
    have hy1 : y ∈ segment ℝ ((W_ori c₁)[k₁.val]'k₁.isLt) ((W_ori c₁)[k₁n.val]'k₁n.isLt) :=
      (hEmbedMemSegIff _ _ ((hOriVertZAndSimp c₁).1 k₁) ((hOriVertZAndSimp c₁).1 k₁n) x).mp hx1'
    have hy2 : y ∈ segment ℝ ((W_ori c₂)[k₂.val]'k₂.isLt) ((W_ori c₂)[k₂n.val]'k₂n.isLt) :=
      (hEmbedMemSegIff _ _ ((hOriVertZAndSimp c₂).1 k₂) ((hOriVertZAndSimp c₂).1 k₂n) x).mp hx2'
    have hNeT : T_ori c₁ k₁ ≠ T_ori c₂ k₂ := hOriDisjT c₁ c₂ k₁ k₂ hne
    have hy_inter : y ∈ ({(ends (T_ori c₁ k₁)).1, (ends (T_ori c₁ k₁)).2} : Set R3) ∩
        {(ends (T_ori c₂ k₂)).1, (ends (T_ori c₂ k₂)).2} := by
      rw [← (hEndsPair _ _ hNeT).1,
          hSegFromPair ((hOriCyc c₁).2.2.2.2 k₁),
          hSegFromPair ((hOriCyc c₂).2.2.2.2 k₂)]
      exact ⟨hy1, hy2⟩
    rw [(hOriCyc c₁).2.2.2.2 k₁, (hOriCyc c₂).2.2.2.2 k₂] at hy_inter
    have hy_mem1 : y ∈ W_ori c₁ := by
      rcases hy_inter.1 with hEq | hEq <;> rw [hEq] <;> exact List.getElem_mem _
    have hy_mem2 : y ∈ W_ori c₂ := by
      rcases hy_inter.2 with hEq | hEq <;> rw [hEq] <;> exact List.getElem_mem _
    have hy_eq_Q : y = Q := by
      by_contra hy_ne
      exact hOriDisjV c₁ c₂ hne y hy_ne hy_mem1 hy_mem2
    have hx_eq : x = q₀ := by
      rw [← hProjEmbed (Q 2) x]
      exact congrArg projXY hy_eq_Q
    exact Set.mem_singleton_iff.mpr hx_eq

  obtain ⟨i_min, hInnermostSel⟩ :=
    punctured_pinch_innermost_poly_selection hWind
      (meisters_polygon_triangulation_and_parabola_homeo hWind)
      q₀ M hM_pos P_ori (fun c => (hOriVertZAndSimp c).2) hOriPosW hOriPinch2D hOriDisj2D

  
  let W_γ : List R3 := W_ori i_min
  obtain ⟨hm3_γ, hNodup_γ, hInjT_γ, hPinch_γ, hMatch_γ⟩ := hOriCyc i_min
  have hm3_Wγ : 3 ≤ W_γ.length := hm3_γ
  have hVertZ_γ : ∀ k : Fin W_γ.length, (W_γ[k.val]'k.isLt) 2 = Q 2 :=
    (hOriVertZAndSimp i_min).1
  have hSimp_γ : IsSimplePoly2D (W_γ.map projXY) :=
    (hOriVertZAndSimp i_min).2

  have hFinRangeCastSum : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f₁ : Fin n₁ → ℝ) (f₂ : Fin n₂ → ℝ),
      (∀ i : Fin n₁, f₁ i = f₂ ⟨i.val, h ▸ i.isLt⟩) →
      ((List.finRange n₁).map f₁).sum = ((List.finRange n₂).map f₂).sum := by
    rintro n₁ _ rfl f₁ f₂ hfg
    congr 1
    exact List.map_congr_left (fun i _ => hfg i)

  refine ⟨Q, W_γ, hQ_sad, hQ_min, hm3_γ, hSimp_γ, ?_, ?_, hPinch_γ, ?_, ?_, ?_⟩
  · 
    have hPosShoe : 0 < shoelace2D (W_γ.map projXY) :=
      hShoelacePos (W_γ.map projXY) hSimp_γ (hOriPosW i_min)
    have hLenEq : (W_γ.map projXY).length = W_γ.length := List.length_map _
    have hSumEq : shoelace2D (W_γ.map projXY) =
        ((List.finRange W_γ.length).map (fun i =>
          let next := (i.val + 1) % W_γ.length
          have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
          det2D (projXY (W_γ[i.val]'i.isLt)) (projXY (W_γ[next]'hn)))).sum := by
      unfold shoelace2D
      refine hFinRangeCastSum hLenEq _ _ (fun i => ?_)
      simp [hLenEq]
    rw [← hSumEq]
    simpa using hPosShoe
  · 
    intro x hx_not_edge hx_w1 hy_car
    let y : R3 := embedXYAtZ (Q 2) x
    have hy_z : y 2 = Q 2 := hEmbedZ (Q 2) x
    have hx_proj : projXY y = x := hProjEmbed (Q 2) x
    simp only [surfCarrier, Set.mem_iUnion] at hy_car
    rcases hy_car with ⟨t, ht_K, hy_hull⟩
    by_cases hy_eq_Q : y = Q
    · have h0_lt_c0 : 0 < (W_ori c₀).length := by have h3 := (hOriCyc c₀).1; omega
      have hW0_eq : (W_ori c₀)[0]'h0_lt_c0 = Q :=
        Option.some.inj ((List.getElem?_eq_getElem h0_lt_c0).symm.trans hc₀_ori)
      have hx_eq_q0 : x = q₀ := by rw [← hx_proj, hy_eq_Q]
      have hx_in_c0 : x ∈ polyEdgeSet2D (P_ori c₀) := by
        have hLenP0 : (P_ori c₀).length = (W_ori c₀).length := List.length_map _
        have h0_lt_P0 : 0 < (P_ori c₀).length := by omega
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        refine ⟨⟨0, h0_lt_P0⟩, ?_⟩
        have hP0_get : (P_ori c₀)[0]'h0_lt_P0 = q₀ := by
          simp [P_ori, q₀, hW0_eq]
        rw [hx_eq_q0, ← hP0_get]
        exact left_mem_segment ℝ _ _
      exact hInnermostSel c₀ x hx_in_c0 hx_not_edge hx_w1
    · have ht_strad : isStradTri (Q 2) t := by
        by_contra hNot
        exact hy_eq_Q (Set.mem_singleton_iff.mp (hNonStrad t ht_K hNot ⟨hy_hull, hy_z⟩))
      have ht_Ks : t ∈ K_s := List.mem_filter.mpr ⟨ht_K, hToDec ht_strad⟩
      obtain ⟨idx_nat, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp ht_Ks
      let idx : Fin K_s.length := ⟨idx_nat, hidx_lt⟩
      obtain ⟨c, k, hk_eq⟩ := hOriCov idx
      have hy_seg_ends : y ∈ segment ℝ (ends idx).1 (ends idx).2 := by
        rw [← (hEndsSpec idx).2.2.2.1]
        exact ⟨hidx_eq ▸ hy_hull, hy_z⟩
      have hm_pos : 0 < (W_ori c).length := by have h3 := (hOriCyc c).1; omega
      let kn : Fin (W_ori c).length := ⟨(k.val + 1) % (W_ori c).length, Nat.mod_lt _ hm_pos⟩
      have hy_seg_W : y ∈ segment ℝ ((W_ori c)[k.val]'k.isLt) ((W_ori c)[kn.val]'kn.isLt) := by
        have hSegEq : segment ℝ (ends idx).1 (ends idx).2 =
            segment ℝ ((W_ori c)[k.val]'k.isLt) ((W_ori c)[kn.val]'kn.isLt) := by
          rw [← hk_eq]
          exact hSegFromPair ((hOriCyc c).2.2.2.2 k)
        rwa [← hSegEq]
      have hx_seg_P : x ∈ segment ℝ (projXY ((W_ori c)[k.val]'k.isLt))
          (projXY ((W_ori c)[kn.val]'kn.isLt)) :=
        (hEmbedMemSegIff _ _ ((hOriVertZAndSimp c).1 k) ((hOriVertZAndSimp c).1 kn) x).mpr hy_seg_W
      have hx_in_Pc : x ∈ polyEdgeSet2D (P_ori c) := by
        have hLenPc : (P_ori c).length = (W_ori c).length := List.length_map _
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        refine ⟨⟨k.val, hLenPc.symm ▸ k.isLt⟩, ?_⟩
        simpa [P_ori, kn, hLenPc] using hx_seg_P
      exact hInnermostSel c x hx_in_Pc hx_not_edge hx_w1
  · 
    intro k
    refine ⟨hVertZ_γ k, fun hk_ne => ?_⟩
    let idx := T_ori i_min k
    have hk_ends : W_γ[k.val]'k.isLt = (ends idx).1 ∨ W_γ[k.val]'k.isLt = (ends idx).2 := by
      have hMem : W_γ[k.val]'k.isLt ∈ ({(ends idx).1, (ends idx).2} : Set R3) := by
        rw [hMatch_γ k]
        exact Or.inl rfl
      exact hMem
    exact (hEndsTwin idx (W_γ[k.val]'k.isLt) hk_ends hk_ne).1
  · 
    intro k
    let next := (k.val + 1) % W_γ.length
    have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
    let idx := T_ori i_min k
    let t := K_s[idx.val]'idx.isLt
    obtain ⟨ht_K, ht_dec⟩ := List.mem_filter.mp (List.getElem_mem idx.isLt)
    obtain ⟨hu_lt, hw_gt⟩ := hOfDec ht_dec
    have hSegEq : segment ℝ (ends idx).1 (ends idx).2 =
        segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) :=
      hSegFromPair (hMatch_γ k)
    obtain ⟨_, _, _, hSlice_idx, hOwner_idx, _⟩ := hEndsSpec idx
    refine ⟨t, ht_K, ?_, ?_, hu_lt, hw_gt⟩
    · intro t' ht' hSub
      rw [← hSegEq] at hSub
      exact hOwner_idx t' ht' hSub
    · rwa [← hSegEq]
  · 
    intro t ht_K hNotSub y ⟨hy_hull, hy_edge⟩
    simp only [plEdgeUnion, Set.mem_iUnion] at hy_edge
    rcases hy_edge with ⟨k, hy_seg⟩
    have hm_pos : 0 < W_γ.length := by omega
    let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
    have hy_z : y 2 = Q 2 := hSegZ _ _ (hVertZ_γ k) (hVertZ_γ kn) y hy_seg
    by_cases ht_strad : isStradTri (Q 2) t
    · have ht_Ks : t ∈ K_s := List.mem_filter.mpr ⟨ht_K, hToDec ht_strad⟩
      obtain ⟨idx_nat, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp ht_Ks
      let idx : Fin K_s.length := ⟨idx_nat, hidx_lt⟩
      have hIdxNeAll : ∀ r : Fin W_γ.length, idx ≠ T_ori i_min r := by
        intro r hEqIdx
        apply hNotSub r
        have hSegEq : segment ℝ (ends (T_ori i_min r)).1 (ends (T_ori i_min r)).2 =
            segment ℝ (W_γ[r.val]'r.isLt)
              (W_γ[(r.val + 1) % W_γ.length]'(Nat.mod_lt _ hm_pos)) :=
          hSegFromPair (hMatch_γ r)
        intro z hz
        rw [← hSegEq, ← (hEndsSpec (T_ori i_min r)).2.2.2.1] at hz
        have ht_eq : K_s[(T_ori i_min r).val]'(T_ori i_min r).isLt = t := by
          rw [← hEqIdx]; exact hidx_eq
        exact ht_eq ▸ hz.1
      have hy_seg_idx : y ∈ segment ℝ (ends idx).1 (ends idx).2 := by
        rw [← (hEndsSpec idx).2.2.2.1]
        exact ⟨hidx_eq ▸ hy_hull, hy_z⟩
      have hy_seg_Tk : y ∈ segment ℝ (ends (T_ori i_min k)).1 (ends (T_ori i_min k)).2 := by
        rwa [hSegFromPair (hMatch_γ k)]
      have hy_inter : y ∈ ({(ends idx).1, (ends idx).2} : Set R3) ∩
          {(ends (T_ori i_min k)).1, (ends (T_ori i_min k)).2} := by
        rw [← (hEndsPair idx (T_ori i_min k) (hIdxNeAll k)).1]
        exact ⟨hy_seg_idx, hy_seg_Tk⟩
      have hy_ends_idx : y = (ends idx).1 ∨ y = (ends idx).2 := hy_inter.1
      have hy_pair_k : y ∈ ({W_γ[k.val]'k.isLt, W_γ[kn.val]'kn.isLt} : Set R3) := by
        rw [← hMatch_γ k]
        exact hy_inter.2
      have hex_r0 : ∃ r₀ : Fin W_γ.length, y = W_γ[r₀.val]'r₀.isLt := by
        rcases hy_pair_k with h1 | h2
        · exact ⟨k, h1⟩
        · exact ⟨kn, h2⟩
      obtain ⟨r₀, hr₀_eq⟩ := hex_r0
      by_contra hy_not_Q
      have hy_ne_Q : y ≠ Q := fun h => hy_not_Q (Set.mem_singleton_iff.mpr h)
      let r_prev : Fin W_γ.length := ⟨(r₀.val + W_γ.length - 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
      have hr_prev_next : (r_prev.val + 1) % W_γ.length = r₀.val := by
        dsimp only [r_prev]
        rw [Nat.mod_add_mod]
        have hsum : r₀.val + W_γ.length - 1 + 1 = r₀.val + W_γ.length := by omega
        rw [hsum, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt r₀.isLt
      have hr_prev_ne : r_prev ≠ r₀ := by
        intro hEq
        have hVal : (r_prev.val + 1) % W_γ.length = r_prev.val := by
          rw [hr_prev_next, hEq]
        exact hNextNeSelf hm3_γ r_prev.isLt hVal
      have hT_prev_ne : T_ori i_min r_prev ≠ T_ori i_min r₀ :=
        fun h => hr_prev_ne (hInjT_γ h)
      have hy_ends_r0 : y = (ends (T_ori i_min r₀)).1 ∨ y = (ends (T_ori i_min r₀)).2 := by
        change y ∈ ({(ends (T_ori i_min r₀)).1, (ends (T_ori i_min r₀)).2} : Set R3)
        rw [hMatch_γ r₀]
        exact Or.inl hr₀_eq
      have hy_ends_prev : y = (ends (T_ori i_min r_prev)).1 ∨
          y = (ends (T_ori i_min r_prev)).2 := by
        change y ∈ ({(ends (T_ori i_min r_prev)).1, (ends (T_ori i_min r_prev)).2} : Set R3)
        rw [hMatch_γ r_prev]
        right
        have hGet : W_γ[(r_prev.val + 1) % W_γ.length]'(Nat.mod_lt _ hm_pos) =
            W_γ[r₀.val]'r₀.isLt := by
          simp only [hr_prev_next]
        rw [hGet]
        exact hr₀_eq
      obtain ⟨j_uniq, _, hj_uniq⟩ :=
        (hEndsTwin (T_ori i_min r₀) y hy_ends_r0 hy_ne_Q).2
      have h1 : idx = j_uniq :=
        hj_uniq idx ⟨hIdxNeAll r₀, hy_ends_idx⟩
      have h2 : T_ori i_min r_prev = j_uniq :=
        hj_uniq (T_ori i_min r_prev) ⟨hT_prev_ne, hy_ends_prev⟩
      exact hIdxNeAll r_prev (h1.trans h2.symm)
    · exact hNonStrad t ht_K ht_strad ⟨hy_hull, hy_z⟩


theorem bipyramid_conjugation_and_lens_shear (hSplitCube : ∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) :
    (∃ F_pyr F_pyr_inv : R3 → R3,
      IsGlobalPLHomeoR3 F_pyr F_pyr_inv ∧
      F_pyr '' closedCube3 1 = plBipyramid ∧
      F_pyr '' plCubeUpper = plBipyramidUpper ∧
      F_pyr '' plCubeLower = plBipyramidLower ∧
      (∀ x ∈ plCubeEquator, F_pyr x = x)) ∧
    (∀ polys_pyr : List (List R3),
      (∀ P ∈ polys_pyr, ∀ y ∈ convexHull ℝ {v : R3 | v ∈ P},
        y ∈ plBipyramid → y ∈ plCubeEquator) →
      ∃ Θ_mod Θ_mod_inv : R3 → R3,
        IsGlobalPLHomeoR3 Θ_mod Θ_mod_inv ∧
        Θ_mod '' plBipyramidUpper = plBipyramidLower ∧
        (∀ P ∈ polys_pyr, ∀ y ∈ convexHull ℝ {v : R3 | v ∈ P}, Θ_mod y = y)) :=
by
  classical

  
  have hInnerMkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ a (x 0) + inner ℝ b (x 1) + inner ℝ c (x 2) = a * x 0 + b * x 1 + c * x 2
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  let e_vec : Fin 3 → R3 := fun i =>
    if i = 0 then BraidClosure.mkR3 1 0 0
    else if i = 1 then BraidClosure.mkR3 0 1 0
    else BraidClosure.mkR3 0 0 1
  have hInnerE : ∀ (i : Fin 3) (x : R3), inner ℝ (e_vec i) x = x i := by
    intro i x
    fin_cases i <;> dsimp [e_vec] <;> rw [hInnerMkR3] <;> ring

  have hSumCoord : ∀ (T : Finset R3) (w : R3 → ℝ) (i : Fin 3),
      (∑ q ∈ T, w q • q) i = ∑ q ∈ T, w q * (q i) := by
    intro T w i
    rw [← hInnerE i, inner_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [real_inner_smul_right, hInnerE i]

  
  let SignDefOn : List (R3 × ℝ) → Set R3 → Prop := fun planes S =>
    ∀ p ∈ planes, (∀ x ∈ S, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ S, p.2 ≤ inner ℝ p.1 x)
  let HasSplitPA : (R3 → ℝ) → Prop := fun f =>
    Continuous f ∧
    ∃ (planes : List (R3 × ℝ)) (pieces : List (R3 × ℝ)),
      ∀ S : Set R3, SignDefOn planes S →
        ∃ wc ∈ pieces, ∀ x ∈ S, f x = inner ℝ wc.1 x + wc.2

  have hSignLeft : ∀ {L₁ L₂ : List (R3 × ℝ)} {S : Set R3},
      SignDefOn (L₁ ++ L₂) S → SignDefOn L₁ S :=
    fun h p hp => h p (List.mem_append_left _ hp)
  have hSignRight : ∀ {L₁ L₂ : List (R3 × ℝ)} {S : Set R3},
      SignDefOn (L₁ ++ L₂) S → SignDefOn L₂ S :=
    fun h p hp => h p (List.mem_append_right _ hp)

  have hPA_aff : ∀ (w : R3) (c : ℝ), HasSplitPA (fun x => inner ℝ w x + c) := by
    intro w c
    refine ⟨(continuous_const.inner continuous_id).add continuous_const, [], [(w, c)], ?_⟩
    intro S _
    exact ⟨(w, c), List.mem_singleton.mpr rfl, fun _ _ => rfl⟩

  have hPA_const : ∀ c : ℝ, HasSplitPA (fun _ : R3 => c) := by
    intro c
    have hEq : (fun _ : R3 => c) = (fun x : R3 => inner ℝ (0 : R3) x + c) := by
      funext x; rw [inner_zero_left, zero_add]
    rw [hEq]; exact hPA_aff 0 c

  have hPA_coord : ∀ i : Fin 3, HasSplitPA (fun x : R3 => x i) := by
    intro i
    have hEq : (fun x : R3 => x i) = (fun x : R3 => inner ℝ (e_vec i) x + 0) := by
      funext x; rw [hInnerE i, add_zero]
    rw [hEq]; exact hPA_aff (e_vec i) 0

  have hPA_smul : ∀ (a : ℝ) {f : R3 → ℝ}, HasSplitPA f → HasSplitPA (fun x => a * f x) := by
    rintro a f ⟨hCont, planes, pieces, hS⟩
    refine ⟨continuous_const.mul hCont, planes,
      pieces.map (fun wc => (a • wc.1, a * wc.2)), fun S hSign => ?_⟩
    obtain ⟨wc, hwc, hEq⟩ := hS S hSign
    refine ⟨(a • wc.1, a * wc.2), List.mem_map_of_mem hwc, fun x hx => ?_⟩
    dsimp only
    rw [hEq x hx, real_inner_smul_left]; ring

  have hPA_neg : ∀ {f : R3 → ℝ}, HasSplitPA f → HasSplitPA (fun x => -f x) := by
    intro f hf
    have hEq : (fun x : R3 => -f x) = (fun x : R3 => (-1 : ℝ) * f x) := by
      funext x; ring
    rw [hEq]; exact hPA_smul (-1) hf

  have hPA_add : ∀ {f g : R3 → ℝ}, HasSplitPA f → HasSplitPA g →
      HasSplitPA (fun x => f x + g x) := by
    rintro f g ⟨hCf, planes_f, pieces_f, hSf⟩ ⟨hCg, planes_g, pieces_g, hSg⟩
    refine ⟨hCf.add hCg, planes_f ++ planes_g,
      pieces_f.flatMap (fun u => pieces_g.map (fun v => (u.1 + v.1, u.2 + v.2))),
      fun S hSign => ?_⟩
    obtain ⟨u, hu, huEq⟩ := hSf S (hSignLeft hSign)
    obtain ⟨v, hv, hvEq⟩ := hSg S (hSignRight hSign)
    refine ⟨(u.1 + v.1, u.2 + v.2),
      List.mem_flatMap.mpr ⟨u, hu, List.mem_map_of_mem hv⟩, fun x hx => ?_⟩
    dsimp only
    rw [huEq x hx, hvEq x hx, inner_add_left]; ring

  have hPA_sub : ∀ {f g : R3 → ℝ}, HasSplitPA f → HasSplitPA g →
      HasSplitPA (fun x => f x - g x) := by
    intro f g hf hg
    have hEq : (fun x : R3 => f x - g x) = (fun x : R3 => f x + -g x) := by
      funext x; ring
    rw [hEq]; exact hPA_add hf (hPA_neg hg)

  have hPA_max : ∀ {f g : R3 → ℝ}, HasSplitPA f → HasSplitPA g →
      HasSplitPA (fun x => max (f x) (g x)) := by
    rintro f g ⟨hCf, planes_f, pieces_f, hSf⟩ ⟨hCg, planes_g, pieces_g, hSg⟩
    let crossPlanes : List (R3 × ℝ) :=
      pieces_f.flatMap (fun u => pieces_g.map (fun v => (u.1 - v.1, v.2 - u.2)))
    refine ⟨hCf.max hCg, (planes_f ++ planes_g) ++ crossPlanes, pieces_f ++ pieces_g,
      fun S hSign => ?_⟩
    obtain ⟨u, hu, huEq⟩ := hSf S (hSignLeft (hSignLeft hSign))
    obtain ⟨v, hv, hvEq⟩ := hSg S (hSignRight (hSignLeft hSign))
    have hp_mem : (u.1 - v.1, v.2 - u.2) ∈ crossPlanes :=
      List.mem_flatMap.mpr ⟨u, hu, List.mem_map_of_mem hv⟩
    rcases hSignRight hSign _ hp_mem with hle | hge
    · refine ⟨v, List.mem_append_right _ hv, fun x hx => ?_⟩
      dsimp only
      have hfg : f x ≤ g x := by
        have h1 := hle x hx
        dsimp only at h1
        rw [inner_sub_left] at h1
        linarith [huEq x hx, hvEq x hx]
      rw [max_eq_right hfg, hvEq x hx]
    · refine ⟨u, List.mem_append_left _ hu, fun x hx => ?_⟩
      dsimp only
      have hgf : g x ≤ f x := by
        have h1 := hge x hx
        dsimp only at h1
        rw [inner_sub_left] at h1
        linarith [huEq x hx, hvEq x hx]
      rw [max_eq_left hgf, huEq x hx]

  have hPA_min : ∀ {f g : R3 → ℝ}, HasSplitPA f → HasSplitPA g →
      HasSplitPA (fun x => min (f x) (g x)) := by
    intro f g hf hg
    have hEq : (fun x : R3 => min (f x) (g x)) = (fun x : R3 => -max (-f x) (-g x)) := by
      funext x
      rcases le_total (f x) (g x) with h | h
      · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
      · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
    rw [hEq]; exact hPA_neg (hPA_max (hPA_neg hf) (hPA_neg hg))

  have hPA_abs : ∀ {f : R3 → ℝ}, HasSplitPA f → HasSplitPA (fun x => |f x|) := by
    intro f hf
    have hEq : (fun x : R3 => |f x|) = (fun x : R3 => max (f x) (-f x)) := by
      funext x; exact abs_eq_max_neg
    rw [hEq]; exact hPA_max hf (hPA_neg hf)

  let clampSymBip : ℝ → ℝ → ℝ := fun u v => max (-v) (min v u)
  have hPA_clamp : ∀ {f g : R3 → ℝ}, HasSplitPA f → HasSplitPA g →
      HasSplitPA (fun x => clampSymBip (f x) (g x)) := by
    intro f g hf hg
    dsimp only [clampSymBip]
    exact hPA_max (hPA_neg hg) (hPA_min hg hf)

  have hCubePA_vec : ∀ {f₀ f₁ f₂ : R3 → ℝ} (R : ℝ), 0 < R →
      HasSplitPA f₀ → HasSplitPA f₁ → HasSplitPA f₂ →
      IsPiecewiseAffineMapOn (closedCube3 R)
        (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    rintro f₀ f₁ f₂ R hR ⟨hC₀, pl₀, _, hS₀⟩ ⟨hC₁, pl₁, _, hS₁⟩ ⟨hC₂, pl₂, _, hS₂⟩
    have hCont : Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hC₀
      · exact hC₁
      · exact hC₂
    obtain ⟨cells, hPart, hCellSign⟩ := hSplitCube R hR ((pl₀ ++ pl₁) ++ pl₂)
    refine ⟨hCont.continuousOn, cells, hPart, fun H hH => ?_⟩
    have hSignAll : SignDefOn ((pl₀ ++ pl₁) ++ pl₂) (polyCellSet H) := hCellSign H hH
    obtain ⟨wc₀, _, hEq₀⟩ := hS₀ _ (hSignLeft (hSignLeft hSignAll))
    obtain ⟨wc₁, _, hEq₁⟩ := hS₁ _ (hSignRight (hSignLeft hSignAll))
    obtain ⟨wc₂, _, hEq₂⟩ := hS₂ _ (hSignRight hSignAll)
    let L : R3 →ₗ[ℝ] R3 := {
      toFun := fun x =>
        BraidClosure.mkR3 (inner ℝ wc₀.1 x) (inner ℝ wc₁.1 x) (inner ℝ wc₂.1 x)
      map_add' := fun x y => by
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3] <;> rw [inner_add_right]
      map_smul' := fun r x => by
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3] <;> rw [real_inner_smul_right]
    }
    refine ⟨L.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 wc₀.2 wc₁.2 wc₂.2),
      fun x hx => ?_⟩
    ext i
    fin_cases i
    · change f₀ x = inner ℝ wc₀.1 x + wc₀.2; exact hEq₀ x hx
    · change f₁ x = inner ℝ wc₁.1 x + wc₁.2; exact hEq₁ x hx
    · change f₂ x = inner ℝ wc₂.1 x + wc₂.2; exact hEq₂ x hx

  have mkGlobalPLHomeo : ∀ {f₀ f₁ f₂ g₀ g₁ g₂ : R3 → ℝ},
      HasSplitPA f₀ → HasSplitPA f₁ → HasSplitPA f₂ →
      HasSplitPA g₀ → HasSplitPA g₁ → HasSplitPA g₂ →
      (∀ x : R3, BraidClosure.mkR3 (g₀ (BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)))
        (g₁ (BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)))
        (g₂ (BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))) = x) →
      (∀ y : R3, BraidClosure.mkR3 (f₀ (BraidClosure.mkR3 (g₀ y) (g₁ y) (g₂ y)))
        (f₁ (BraidClosure.mkR3 (g₀ y) (g₁ y) (g₂ y)))
        (f₂ (BraidClosure.mkR3 (g₀ y) (g₁ y) (g₂ y))) = y) →
      IsGlobalPLHomeoR3 (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))
        (fun y => BraidClosure.mkR3 (g₀ y) (g₁ y) (g₂ y)) := by
    intro f₀ f₁ f₂ g₀ g₁ g₂ hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ hL hR_inv
    have hContF : Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hf₀.1
      · exact hf₁.1
      · exact hf₂.1
    have hContG : Continuous (fun y => BraidClosure.mkR3 (g₀ y) (g₁ y) (g₂ y)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hg₀.1
      · exact hg₁.1
      · exact hg₂.1
    refine ⟨hContF, hContG, hL, hR_inv, fun R hR =>
      ⟨hCubePA_vec R hR hf₀ hf₁ hf₂, hCubePA_vec R hR hg₀ hg₁ hg₂⟩⟩

  constructor
  · 
    let α : ℝ → ℝ → ℝ := fun u v => u - (1 / 2 : ℝ) * clampSymBip u v
    let β : ℝ → ℝ → ℝ := fun w s => w + clampSymBip w s
    let f₀ : R3 → ℝ := fun x => α (x 0) (|x 2|)
    let f₁ : R3 → ℝ := fun x => α (x 1) (|x 2|)
    let f₂ : R3 → ℝ := fun x => α (x 2) (max (|x 0|) (|x 1|))
    let g₀ : R3 → ℝ := fun y => β (y 0) (|y 2|)
    let g₁ : R3 → ℝ := fun y => β (y 1) (|y 2|)
    let g₂ : R3 → ℝ := fun y => β (y 2) (max (|y 0|) (|y 1|))
    let F_pyr : R3 → R3 := fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)
    let F_pyr_inv : R3 → R3 := fun y => BraidClosure.mkR3 (g₀ y) (g₁ y) (g₂ y)

    have hClamp_le : ∀ {u v : ℝ}, u ≤ -v → 0 ≤ v → clampSymBip u v = -v := by
      intro u v huv hv
      dsimp only [clampSymBip]
      rw [min_eq_right (by linarith), max_eq_left huv]

    have hClamp_mid : ∀ {u v : ℝ}, -v ≤ u → u ≤ v → clampSymBip u v = u := by
      intro u v hlo hhi
      dsimp only [clampSymBip]
      rw [min_eq_right hhi, max_eq_right hlo]

    have hClamp_ge : ∀ {u v : ℝ}, v ≤ u → 0 ≤ v → clampSymBip u v = v := by
      intro u v huv hv
      dsimp only [clampSymBip]
      rw [min_eq_left huv, max_eq_right (by linarith)]

    have hAbs_α : ∀ (u v : ℝ), 0 ≤ v → |α u v| = |u| - (1 / 2 : ℝ) * min v (|u|) := by
      intro u v hv
      dsimp only [α]
      rcases le_total u (-v) with huv | hnuv
      · rw [hClamp_le huv hv, abs_of_nonpos (by linarith : u ≤ 0),
            min_eq_left (by linarith : v ≤ -u),
            abs_of_nonpos (by linarith : u - (1 / 2 : ℝ) * (-v) ≤ 0)]
        ring
      · rcases le_total u v with huv2 | huv2
        · have habs : |u| ≤ v := abs_le.mpr ⟨hnuv, huv2⟩
          rw [hClamp_mid hnuv huv2, min_eq_right habs]
          have hhalf : u - (1 / 2 : ℝ) * u = (1 / 2 : ℝ) * u := by ring
          rw [hhalf, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          ring
        · rw [hClamp_ge huv2 hv, abs_of_nonneg (by linarith : 0 ≤ u),
              min_eq_left huv2,
              abs_of_nonneg (by linarith : 0 ≤ u - (1 / 2 : ℝ) * v)]

    have hSign_α_nonneg : ∀ (u v : ℝ), 0 ≤ v → (0 ≤ α u v ↔ 0 ≤ u) := by
      intro u v hv
      dsimp only [α]
      rcases le_total u (-v) with huv | hnuv
      · rw [hClamp_le huv hv]
        constructor <;> intro h <;> linarith
      · rcases le_total u v with huv2 | huv2
        · rw [hClamp_mid hnuv huv2]
          constructor <;> intro h <;> linarith
        · rw [hClamp_ge huv2 hv]
          constructor <;> intro h <;> linarith

    have hSign_α_nonpos : ∀ (u v : ℝ), 0 ≤ v → (α u v ≤ 0 ↔ u ≤ 0) := by
      intro u v hv
      dsimp only [α]
      rcases le_total u (-v) with huv | hnuv
      · rw [hClamp_le huv hv]
        constructor <;> intro h <;> linarith
      · rcases le_total u v with huv2 | huv2
        · rw [hClamp_mid hnuv huv2]
          constructor <;> intro h <;> linarith
        · rw [hClamp_ge huv2 hv]
          constructor <;> intro h <;> linarith

    have hAbs_β : ∀ (w v : ℝ), 0 ≤ v → |β w v| = |w| + min v (|w|) := by
      intro w v hv
      dsimp only [β]
      rcases le_total w (-v) with hwv | hnwv
      · rw [hClamp_le hwv hv, abs_of_nonpos (by linarith : w ≤ 0),
            min_eq_left (by linarith : v ≤ -w),
            abs_of_nonpos (by linarith : w + (-v) ≤ 0)]
        ring
      · rcases le_total w v with hwv2 | hwv2
        · have habs : |w| ≤ v := abs_le.mpr ⟨hnwv, hwv2⟩
          rw [hClamp_mid hnwv hwv2, min_eq_right habs]
          have htwo : w + w = (2 : ℝ) * w := by ring
          rw [htwo, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        · rw [hClamp_ge hwv2 hv, abs_of_nonneg (by linarith : 0 ≤ w),
              min_eq_left hwv2,
              abs_of_nonneg (by linarith : 0 ≤ w + v)]

    have hMax_α : ∀ (a b v : ℝ),
        max (a - (1 / 2 : ℝ) * min v a) (b - (1 / 2 : ℝ) * min v b) =
          max a b - (1 / 2 : ℝ) * min v (max a b) := by
      intro a b v
      have hMono : ∀ {x y : ℝ}, x ≤ y →
          x - (1 / 2 : ℝ) * min v x ≤ y - (1 / 2 : ℝ) * min v y := by
        intro x y hxy
        rcases le_total v x with hvx | hx_v <;> rcases le_total v y with hvy | hy_v
        · rw [min_eq_left hvx, min_eq_left hvy]; linarith
        · rw [min_eq_left hvx, min_eq_right hy_v]; linarith
        · rw [min_eq_right hx_v, min_eq_left hvy]; linarith
        · rw [min_eq_right hx_v, min_eq_right hy_v]; linarith
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab, max_eq_right (hMono hab)]
      · rw [max_eq_left hba, max_eq_left (hMono hba)]

    have hMax_β : ∀ (a b v : ℝ),
        max (a + min v a) (b + min v b) = max a b + min v (max a b) := by
      intro a b v
      have hMono : ∀ {x y : ℝ}, x ≤ y → x + min v x ≤ y + min v y := by
        intro x y hxy
        rcases le_total v x with hvx | hx_v <;> rcases le_total v y with hvy | hy_v
        · rw [min_eq_left hvx, min_eq_left hvy]; linarith
        · rw [min_eq_left hvx, min_eq_right hy_v]; linarith
        · rw [min_eq_right hx_v, min_eq_left hvy]; linarith
        · rw [min_eq_right hx_v, min_eq_right hy_v]; linarith
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab, max_eq_right (hMono hab)]
      · rw [max_eq_left hba, max_eq_left (hMono hba)]

    have hInv1D_L : ∀ (u v r : ℝ), 0 ≤ v → |u| ≤ r →
        β (α u v) (v - (1 / 2 : ℝ) * min r v) = u := by
      intro u v r hv hur
      have hmin_le : min r v ≤ v := min_le_right r v
      rcases le_total (|u|) v with huv | hvu
      · rcases abs_le.mp huv with ⟨hlo, hhi⟩
        have hα_eq : α u v = (1 / 2 : ℝ) * u := by
          dsimp only [α]; rw [hClamp_mid hlo hhi]; ring
        rw [hα_eq]
        dsimp only [β]
        rw [hClamp_mid (by linarith) (by linarith)]
        ring
      · have hvr : v ≤ r := le_trans hvu hur
        rw [min_eq_right hvr]
        have hv' : v - (1 / 2 : ℝ) * v = (1 / 2 : ℝ) * v := by ring
        rw [hv']
        rcases le_abs.mp hvu with hpos | hneg
        · have hα_eq : α u v = u - (1 / 2 : ℝ) * v := by
            dsimp only [α]; rw [hClamp_ge hpos hv]
          rw [hα_eq]
          dsimp only [β]
          rw [hClamp_ge (by linarith) (by linarith)]
          ring
        · have hα_eq : α u v = u + (1 / 2 : ℝ) * v := by
            dsimp only [α]; rw [hClamp_le (by linarith) hv]; ring
          rw [hα_eq]
          dsimp only [β]
          rw [hClamp_le (by linarith) (by linarith)]
          ring

    have hInv1D_R : ∀ (w v' r' : ℝ), 0 ≤ v' → |w| ≤ r' →
        α (β w v') (v' + min r' v') = w := by
      intro w v' r' hv' hwr'
      rcases le_total (|w|) v' with hwv' | hv'w
      · rcases abs_le.mp hwv' with ⟨hlo, hhi⟩
        have hmin_ge : |w| ≤ min r' v' := le_min hwr' hwv'
        rcases abs_le.mp hmin_ge with ⟨hmlo, hmhi⟩
        have hβ_eq : β w v' = 2 * w := by
          dsimp only [β]; rw [hClamp_mid hlo hhi]; ring
        rw [hβ_eq]
        dsimp only [α]
        rw [hClamp_mid (by linarith) (by linarith)]
        ring
      · have hv'r' : v' ≤ r' := le_trans hv'w hwr'
        rw [min_eq_right hv'r']
        have hv : v' + v' = 2 * v' := by ring
        rw [hv]
        rcases le_abs.mp hv'w with hpos | hneg
        · have hβ_eq : β w v' = w + v' := by
            dsimp only [β]; rw [hClamp_ge hpos hv']
          rw [hβ_eq]
          dsimp only [α]
          rw [hClamp_ge (by linarith) (by linarith)]
          ring
        · have hβ_eq : β w v' = w - v' := by
            dsimp only [β]; rw [hClamp_le (by linarith) hv']; ring
          rw [hβ_eq]
          dsimp only [α]
          rw [hClamp_le (by linarith) (by linarith)]
          ring

    have hMaxPyr : ∀ x : R3,
        max (|(F_pyr x) 0|) (|(F_pyr x) 1|) =
          max (|x 0|) (|x 1|) - (1 / 2 : ℝ) * min (|x 2|) (max (|x 0|) (|x 1|)) ∧
        |(F_pyr x) 2| =
          |x 2| - (1 / 2 : ℝ) * min (max (|x 0|) (|x 1|)) (|x 2|) := by
      intro x
      have hv : 0 ≤ |x 2| := abs_nonneg _
      have hr : 0 ≤ max (|x 0|) (|x 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
      have h0 : (F_pyr x) 0 = α (x 0) (|x 2|) := rfl
      have h1 : (F_pyr x) 1 = α (x 1) (|x 2|) := rfl
      have h2 : (F_pyr x) 2 = α (x 2) (max (|x 0|) (|x 1|)) := rfl
      rw [h0, h1, h2, hAbs_α (x 0) _ hv, hAbs_α (x 1) _ hv, hAbs_α (x 2) _ hr, hMax_α]
      exact ⟨rfl, rfl⟩

    have hNormPyr : ∀ x : R3,
        max (|(F_pyr x) 0|) (|(F_pyr x) 1|) + |(F_pyr x) 2| =
          max (max (|x 0|) (|x 1|)) (|x 2|) := by
      intro x
      obtain ⟨hM, hZ⟩ := hMaxPyr x
      rw [hM, hZ]
      rcases le_total (max (|x 0|) (|x 1|)) (|x 2|) with hle | hge
      · rw [min_eq_right hle, min_eq_left hle, max_eq_right hle]; ring
      · rw [min_eq_left hge, min_eq_right hge, max_eq_left hge]; ring

    have hLeftPyr : ∀ x : R3, F_pyr_inv (F_pyr x) = x := by
      intro x
      obtain ⟨hM, hZ⟩ := hMaxPyr x
      have hv : 0 ≤ |x 2| := abs_nonneg _
      have hr : 0 ≤ max (|x 0|) (|x 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
      ext i
      fin_cases i
      · change β ((F_pyr x) 0) (|(F_pyr x) 2|) = x 0
        rw [hZ]; exact hInv1D_L (x 0) (|x 2|) (max (|x 0|) (|x 1|)) hv (le_max_left _ _)
      · change β ((F_pyr x) 1) (|(F_pyr x) 2|) = x 1
        rw [hZ]; exact hInv1D_L (x 1) (|x 2|) (max (|x 0|) (|x 1|)) hv (le_max_right _ _)
      · change β ((F_pyr x) 2) (max (|(F_pyr x) 0|) (|(F_pyr x) 1|)) = x 2
        rw [hM]; exact hInv1D_L (x 2) (max (|x 0|) (|x 1|)) (|x 2|) hr le_rfl

    have hRightPyr : ∀ y : R3, F_pyr (F_pyr_inv y) = y := by
      intro y
      have hv' : 0 ≤ |y 2| := abs_nonneg _
      have hr' : 0 ≤ max (|y 0|) (|y 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
      have h0 : (F_pyr_inv y) 0 = β (y 0) (|y 2|) := rfl
      have h1 : (F_pyr_inv y) 1 = β (y 1) (|y 2|) := rfl
      have h2 : (F_pyr_inv y) 2 = β (y 2) (max (|y 0|) (|y 1|)) := rfl
      have hM : max (|(F_pyr_inv y) 0|) (|(F_pyr_inv y) 1|) =
          max (|y 0|) (|y 1|) + min (|y 2|) (max (|y 0|) (|y 1|)) := by
        rw [h0, h1, hAbs_β (y 0) _ hv', hAbs_β (y 1) _ hv', hMax_β]
      have hZ : |(F_pyr_inv y) 2| = |y 2| + min (max (|y 0|) (|y 1|)) (|y 2|) := by
        rw [h2, hAbs_β (y 2) _ hr']
      ext i
      fin_cases i
      · change α ((F_pyr_inv y) 0) (|(F_pyr_inv y) 2|) = y 0
        rw [h0, hZ]; exact hInv1D_R (y 0) (|y 2|) (max (|y 0|) (|y 1|)) hv' (le_max_left _ _)
      · change α ((F_pyr_inv y) 1) (|(F_pyr_inv y) 2|) = y 1
        rw [h1, hZ]; exact hInv1D_R (y 1) (|y 2|) (max (|y 0|) (|y 1|)) hv' (le_max_right _ _)
      · change α ((F_pyr_inv y) 2) (max (|(F_pyr_inv y) 0|) (|(F_pyr_inv y) 1|)) = y 2
        rw [h2, hM]; exact hInv1D_R (y 2) (max (|y 0|) (|y 1|)) (|y 2|) hr' le_rfl

    have hPA_abs0 : HasSplitPA (fun x : R3 => |x 0|) := hPA_abs (hPA_coord 0)
    have hPA_abs1 : HasSplitPA (fun x : R3 => |x 1|) := hPA_abs (hPA_coord 1)
    have hPA_abs2 : HasSplitPA (fun x : R3 => |x 2|) := hPA_abs (hPA_coord 2)
    have hPA_max01 : HasSplitPA (fun x : R3 => max (|x 0|) (|x 1|)) :=
      hPA_max hPA_abs0 hPA_abs1
    have hPA_f₀ : HasSplitPA f₀ :=
      hPA_sub (hPA_coord 0) (hPA_smul (1 / 2) (hPA_clamp (hPA_coord 0) hPA_abs2))
    have hPA_f₁ : HasSplitPA f₁ :=
      hPA_sub (hPA_coord 1) (hPA_smul (1 / 2) (hPA_clamp (hPA_coord 1) hPA_abs2))
    have hPA_f₂ : HasSplitPA f₂ :=
      hPA_sub (hPA_coord 2) (hPA_smul (1 / 2) (hPA_clamp (hPA_coord 2) hPA_max01))
    have hPA_g₀ : HasSplitPA g₀ :=
      hPA_add (hPA_coord 0) (hPA_clamp (hPA_coord 0) hPA_abs2)
    have hPA_g₁ : HasSplitPA g₁ :=
      hPA_add (hPA_coord 1) (hPA_clamp (hPA_coord 1) hPA_abs2)
    have hPA_g₂ : HasSplitPA g₂ :=
      hPA_add (hPA_coord 2) (hPA_clamp (hPA_coord 2) hPA_max01)

    have hPL_pyr : IsGlobalPLHomeoR3 F_pyr F_pyr_inv :=
      mkGlobalPLHomeo hPA_f₀ hPA_f₁ hPA_f₂ hPA_g₀ hPA_g₁ hPA_g₂ hLeftPyr hRightPyr

    have hCube_iff : ∀ x : R3, x ∈ closedCube3 1 ↔ max (max (|x 0|) (|x 1|)) (|x 2|) ≤ 1 := by
      intro x
      constructor
      · intro hx
        exact max_le (max_le (hx 0) (hx 1)) (hx 2)
      · intro h i
        have h01 : max (|x 0|) (|x 1|) ≤ 1 := le_trans (le_max_left _ _) h
        fin_cases i
        · exact le_trans (le_max_left (|x 0|) (|x 1|)) h01
        · exact le_trans (le_max_right (|x 0|) (|x 1|)) h01
        · exact le_trans (le_max_right _ _) h

    have hBdry_iff : ∀ x : R3, x ∈ plCubeBdry 1 ↔ max (max (|x 0|) (|x 1|)) (|x 2|) = 1 := by
      intro x
      have hOpen_iff : x ∈ openCube3 1 ↔ max (max (|x 0|) (|x 1|)) (|x 2|) < 1 := by
        constructor
        · intro hx
          exact max_lt (max_lt (hx 0) (hx 1)) (hx 2)
        · intro h i
          have h01 : max (|x 0|) (|x 1|) < 1 := lt_of_le_of_lt (le_max_left _ _) h
          fin_cases i
          · exact lt_of_le_of_lt (le_max_left (|x 0|) (|x 1|)) h01
          · exact lt_of_le_of_lt (le_max_right (|x 0|) (|x 1|)) h01
          · exact lt_of_le_of_lt (le_max_right _ _) h
      change x ∈ closedCube3 1 ∧ x ∉ openCube3 1 ↔ _
      rw [hCube_iff, hOpen_iff]
      constructor
      · rintro ⟨hle, hnlt⟩; linarith
      · intro heq; exact ⟨le_of_eq heq, by linarith⟩

    have hBijImage : ∀ (A B : Set R3), (∀ x : R3, x ∈ A ↔ F_pyr x ∈ B) → F_pyr '' A = B := by
      intro A B hIff
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hIff x).mp hx
      · intro hy
        refine ⟨F_pyr_inv y, (hIff (F_pyr_inv y)).mpr ?_, hRightPyr y⟩
        rwa [hRightPyr y]

    refine ⟨F_pyr, F_pyr_inv, hPL_pyr, ?_, ?_, ?_, ?_⟩
    · refine hBijImage _ _ fun x => ?_
      rw [hCube_iff]
      change _ ↔ max (|(F_pyr x) 0|) (|(F_pyr x) 1|) + |(F_pyr x) 2| ≤ 1
      rw [hNormPyr x]
    · refine hBijImage _ _ fun x => ?_
      change (x ∈ plCubeBdry 1 ∧ 0 ≤ x 2) ↔
        (max (|(F_pyr x) 0|) (|(F_pyr x) 1|) + (F_pyr x) 2 = 1 ∧ 0 ≤ (F_pyr x) 2)
      have hr : 0 ≤ max (|x 0|) (|x 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
      have hSign : 0 ≤ (F_pyr x) 2 ↔ 0 ≤ x 2 :=
        hSign_α_nonneg (x 2) (max (|x 0|) (|x 1|)) hr
      rw [hBdry_iff, ← hNormPyr x]
      constructor
      · rintro ⟨hN, hx2⟩
        have hy2 : 0 ≤ (F_pyr x) 2 := hSign.mpr hx2
        rw [abs_of_nonneg hy2] at hN
        exact ⟨hN, hy2⟩
      · rintro ⟨hN, hy2⟩
        rw [abs_of_nonneg hy2]
        exact ⟨hN, hSign.mp hy2⟩
    · refine hBijImage _ _ fun x => ?_
      change (x ∈ plCubeBdry 1 ∧ x 2 ≤ 0) ↔
        (max (|(F_pyr x) 0|) (|(F_pyr x) 1|) - (F_pyr x) 2 = 1 ∧ (F_pyr x) 2 ≤ 0)
      have hr : 0 ≤ max (|x 0|) (|x 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
      have hSign : (F_pyr x) 2 ≤ 0 ↔ x 2 ≤ 0 :=
        hSign_α_nonpos (x 2) (max (|x 0|) (|x 1|)) hr
      rw [hBdry_iff, ← hNormPyr x]
      constructor
      · rintro ⟨hN, hx2⟩
        have hy2 : (F_pyr x) 2 ≤ 0 := hSign.mpr hx2
        rw [abs_of_nonpos hy2] at hN
        exact ⟨by linarith, hy2⟩
      · rintro ⟨hN, hy2⟩
        rw [abs_of_nonpos hy2]
        exact ⟨by linarith, hSign.mp hy2⟩
    · rintro x ⟨hmax, hx2⟩
      have hClamp0 : ∀ u : ℝ, clampSymBip u 0 = 0 := by
        intro u
        dsimp only [clampSymBip]
        rcases le_total u 0 with hu | hu
        · rw [min_eq_right hu, neg_zero, max_eq_left hu]
        · rw [min_eq_left hu, neg_zero, max_eq_right le_rfl]
      ext i
      fin_cases i
      · change x 0 - (1 / 2 : ℝ) * clampSymBip (x 0) (|x 2|) = x 0
        rw [hx2, abs_zero, hClamp0]; ring
      · change x 1 - (1 / 2 : ℝ) * clampSymBip (x 1) (|x 2|) = x 1
        rw [hx2, abs_zero, hClamp0]; ring
      · change x 2 - (1 / 2 : ℝ) * clampSymBip (x 2) (max (|x 0|) (|x 1|)) = x 2
        rw [hx2, hmax, hClamp_mid (by norm_num) (by norm_num)]; ring

  · 
    intro polys_pyr hExt

    
    let crossPt : R3 → ℝ → R3 → R3 → R3 := fun n c u v =>
      ((inner ℝ n v - c) / (inner ℝ n v - inner ℝ n u)) • u +
      ((c - inner ℝ n u) / (inner ℝ n v - inner ℝ n u)) • v
    let cutHalfSpaceFinset : R3 → ℝ → Finset R3 → Finset R3 := fun n c S =>
      let S_le := S.filter (fun u => inner ℝ n u ≤ c)
      let S_gt := S.filter (fun v => ¬ inner ℝ n v ≤ c)
      S_le ∪ (S_le ×ˢ S_gt).image (fun p => crossPt n c p.1 p.2)

    have hCutHalf : ∀ (n : R3) (c : ℝ) (S : Finset R3),
        convexHull ℝ (S : Set R3) ∩ {x : R3 | inner ℝ n x ≤ c} =
          convexHull ℝ (cutHalfSpaceFinset n c S : Set R3) := by
      intro n c S
      let S_le := S.filter (fun u => inner ℝ n u ≤ c)
      let S_gt := S.filter (fun v => ¬ inner ℝ n v ≤ c)
      let S' : Finset R3 := cutHalfSpaceFinset n c S
      have hConvHalf : Convex ℝ {x : R3 | inner ℝ n x ≤ c} := by
        intro x hx y hy a b ha hb hab
        change inner ℝ n (a • x + b • y) ≤ c
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hx' : inner ℝ n x ≤ c := hx
        have hy' : inner ℝ n y ≤ c := hy
        calc a * inner ℝ n x + b * inner ℝ n y
            ≤ a * c + b * c :=
              add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
          _ = (a + b) * c := by ring
          _ = c := by rw [hab, one_mul]
      apply Set.Subset.antisymm
      · rintro x ⟨hx_hull, hx_le⟩
        have hx_c : inner ℝ n x ≤ c := hx_le
        obtain ⟨w, hw_nn, hw_sum, hw_x⟩ := Finset.mem_convexHull'.mp hx_hull
        have hConvS' : Convex ℝ (convexHull ℝ (S' : Set R3)) := convex_convexHull ℝ (S' : Set R3)
        let αf : R3 → ℝ := fun u => c - inner ℝ n u
        let βf : R3 → ℝ := fun v => inner ℝ n v - c
        let E_plus : ℝ := ∑ v ∈ S_gt, w v * βf v
        let E_minus : ℝ := ∑ u ∈ S_le, w u * αf u
        have hE_plus_nn : 0 ≤ E_plus := by
          refine Finset.sum_nonneg fun v hv => ?_
          have hv_mem := Finset.mem_filter.mp hv
          exact mul_nonneg (hw_nn v hv_mem.1) (by dsimp [βf]; linarith [not_le.mp hv_mem.2])
        have hBal : E_plus - E_minus = inner ℝ n x - c := by
          have h1 : inner ℝ n x - c = ∑ z ∈ S, w z * (inner ℝ n z - c) := by
            rw [← hw_x, inner_sum]
            calc (∑ z ∈ S, inner ℝ n (w z • z)) - c
                = (∑ z ∈ S, w z * inner ℝ n z) - (∑ z ∈ S, w z) * c := by
                    rw [hw_sum, one_mul]
                    congr 1
                    exact Finset.sum_congr rfl fun z _ => real_inner_smul_right n z (w z)
              _ = ∑ z ∈ S, w z * (inner ℝ n z - c) := by
                    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                    exact Finset.sum_congr rfl fun z _ => by ring
          have h2 : ∑ z ∈ S, w z * (inner ℝ n z - c) =
              (∑ u ∈ S_le, w u * (inner ℝ n u - c)) + E_plus := by
            dsimp only [S_le, S_gt, E_plus, βf]
            exact (Finset.sum_filter_add_sum_filter_not S (fun u => inner ℝ n u ≤ c)
              (fun z => w z * (inner ℝ n z - c))).symm
          have h3 : ∑ u ∈ S_le, w u * (inner ℝ n u - c) = -E_minus := by
            dsimp only [E_minus, αf]
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
          linarith
        have hE_le : E_plus ≤ E_minus := by linarith
        rcases eq_or_lt_of_le hE_plus_nn with hE0 | hE_pos
        · have hw_gt_zero : ∀ v ∈ S_gt, w v = 0 := by
            intro v hv
            have hprod0 : ∀ z ∈ S_gt, w z * βf z = 0 := by
              refine (Finset.sum_eq_zero_iff_of_nonneg fun z hz => ?_).mp hE0.symm
              have hz_mem := Finset.mem_filter.mp hz
              exact mul_nonneg (hw_nn z hz_mem.1) (by dsimp [βf]; linarith [not_le.mp hz_mem.2])
            have hv_gt : 0 < βf v := by
              dsimp [βf]; linarith [not_le.mp (Finset.mem_filter.mp hv).2]
            exact (mul_eq_zero.mp (hprod0 v hv)).resolve_right (ne_of_gt hv_gt)
          have hSumW_le : ∑ u ∈ S_le, w u = 1 := by
            have hSplit := Finset.sum_filter_add_sum_filter_not S (fun u => inner ℝ n u ≤ c) w
            have hZ : ∑ v ∈ S_gt, w v = 0 := Finset.sum_eq_zero hw_gt_zero
            dsimp only [S_le, S_gt] at hZ ⊢
            linarith
          have hSumX_le : ∑ u ∈ S_le, w u • u = x := by
            have hSplit := Finset.sum_filter_add_sum_filter_not S
              (fun u => inner ℝ n u ≤ c) (fun z => w z • z)
            have hZ : ∑ v ∈ S_gt, w v • v = 0 :=
              Finset.sum_eq_zero fun v hv => by rw [hw_gt_zero v hv, zero_smul]
            dsimp only [S_le, S_gt] at hZ ⊢
            rw [hZ, add_zero] at hSplit
            exact hSplit.trans hw_x
          rw [← hSumX_le]
          refine hConvS'.sum_mem (fun u hu => hw_nn u (Finset.mem_filter.mp hu).1) hSumW_le ?_
          intro u hu
          exact subset_convexHull ℝ (S' : Set R3) (Finset.mem_union_left _ hu)
        · have hE_minus_pos : 0 < E_minus := lt_of_lt_of_le hE_pos hE_le
          have hEp_ne : E_plus ≠ 0 := ne_of_gt hE_pos
          have hEm_ne : E_minus ≠ 0 := ne_of_gt hE_minus_pos
          let θ : ℝ := E_plus / E_minus
          have hθ_nn : 0 ≤ θ := div_nonneg (le_of_lt hE_pos) (le_of_lt hE_minus_pos)
          have hθ_le1 : θ ≤ 1 := (div_le_one hE_minus_pos).mpr hE_le
          have h1θ_nn : 0 ≤ 1 - θ := by linarith
          let I : Finset (R3 ⊕ (R3 × R3)) := S_le.disjSum (S_le ×ˢ S_gt)
          let wt : R3 ⊕ (R3 × R3) → ℝ := fun q =>
            match q with
            | Sum.inl u => (1 - θ) * w u
            | Sum.inr p => θ * w p.1 * w p.2 * (αf p.1 + βf p.2) / E_plus
          let pt : R3 ⊕ (R3 × R3) → R3 := fun q =>
            match q with
            | Sum.inl u => u
            | Sum.inr p => crossPt n c p.1 p.2
          let af : R3 → R3 → ℝ := fun u v => (θ * w u / E_plus) * (w v * βf v)
          let bf : R3 → R3 → ℝ := fun u v => ((θ / E_plus) * (w u * αf u)) * w v
          have hWt_split : ∀ p ∈ S_le ×ˢ S_gt, wt (Sum.inr p) = af p.1 p.2 + bf p.1 p.2 := by
            intro p _; dsimp only [wt, af, bf]; ring
          have hPt_split : ∀ p ∈ S_le ×ˢ S_gt,
              wt (Sum.inr p) • pt (Sum.inr p) = af p.1 p.2 • p.1 + bf p.1 p.2 • p.2 := by
            intro p hp
            rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
            have hu_le : inner ℝ n p.1 ≤ c := (Finset.mem_filter.mp hu).2
            have hv_gt : c < inner ℝ n p.2 := not_le.mp (Finset.mem_filter.mp hv).2
            have hD_ne : inner ℝ n p.2 - inner ℝ n p.1 ≠ 0 := by linarith
            dsimp only [wt, pt, crossPt, af, bf, αf, βf]
            rw [smul_add, smul_smul, smul_smul]
            congr 1
            · congr 1; field_simp [hEp_ne, hD_ne]; ring
            · congr 1; field_simp [hEp_ne, hD_ne]; ring
          have hSum_af : ∑ p ∈ S_le ×ˢ S_gt, af p.1 p.2 = ∑ u ∈ S_le, θ * w u := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp only [af]
            rw [← Finset.mul_sum]
            change (θ * w u / E_plus) * E_plus = θ * w u
            exact div_mul_cancel₀ _ hEp_ne
          have hSum_bf : ∑ p ∈ S_le ×ˢ S_gt, bf p.1 p.2 = ∑ v ∈ S_gt, w v := by
            rw [Finset.sum_product, Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            dsimp only [bf]
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            change ((θ / E_plus) * E_minus) * w v = w v
            have hCancel : (θ / E_plus) * E_minus = 1 := by
              dsimp only [θ]; field_simp [hEp_ne, hEm_ne]
            rw [hCancel, one_mul]
          have hSum_af_vec : ∑ p ∈ S_le ×ˢ S_gt, af p.1 p.2 • p.1 = ∑ u ∈ S_le, (θ * w u) • u := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_smul]
            congr 1
            dsimp only [af]
            rw [← Finset.mul_sum]
            change (θ * w u / E_plus) * E_plus = θ * w u
            exact div_mul_cancel₀ _ hEp_ne
          have hSum_bf_vec : ∑ p ∈ S_le ×ˢ S_gt, bf p.1 p.2 • p.2 = ∑ v ∈ S_gt, w v • v := by
            rw [Finset.sum_product, Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_smul]
            congr 1
            dsimp only [bf]
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            change ((θ / E_plus) * E_minus) * w v = w v
            have hCancel : (θ / E_plus) * E_minus = 1 := by
              dsimp only [θ]; field_simp [hEp_ne, hEm_ne]
            rw [hCancel, one_mul]
          have hWt_nn : ∀ q ∈ I, 0 ≤ wt q := by
            intro q hq
            rcases Finset.mem_disjSum.mp hq with ⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩
            · exact mul_nonneg h1θ_nn (hw_nn u (Finset.mem_filter.mp hu).1)
            · rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
              have hu_m := Finset.mem_filter.mp hu
              have hv_m := Finset.mem_filter.mp hv
              have hD_nn : 0 ≤ αf p.1 + βf p.2 := by
                dsimp [αf, βf]; linarith [not_le.mp hv_m.2]
              exact div_nonneg
                (mul_nonneg (mul_nonneg (mul_nonneg hθ_nn (hw_nn p.1 hu_m.1)) (hw_nn p.2 hv_m.1)) hD_nn)
                (le_of_lt hE_pos)
          have hWt_sum : ∑ q ∈ I, wt q = 1 := by
            dsimp only [I]
            rw [Finset.sum_disjSum, Finset.sum_congr rfl hWt_split, Finset.sum_add_distrib,
                hSum_af, hSum_bf]
            have hComb : (∑ u ∈ S_le, (1 - θ) * w u) + (∑ u ∈ S_le, θ * w u) = ∑ u ∈ S_le, w u := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ => by ring
            have hSplit := Finset.sum_filter_add_sum_filter_not S (fun u => inner ℝ n u ≤ c) w
            dsimp only [S_le, S_gt] at hComb hSplit ⊢
            linarith
          have hPt_sum : ∑ q ∈ I, wt q • pt q = x := by
            dsimp only [I]
            rw [Finset.sum_disjSum, Finset.sum_congr rfl hPt_split, Finset.sum_add_distrib,
                hSum_af_vec, hSum_bf_vec, ← add_assoc]
            have hComb : (∑ u ∈ S_le, ((1 - θ) * w u) • u) + (∑ u ∈ S_le, (θ * w u) • u) =
                ∑ u ∈ S_le, w u • u := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← add_smul]
              congr 1; ring
            rw [hComb]
            have hSplit := Finset.sum_filter_add_sum_filter_not S
              (fun u => inner ℝ n u ≤ c) (fun z => w z • z)
            dsimp only [S_le, S_gt]
            exact hSplit.trans hw_x
          have hPt_mem : ∀ q ∈ I, pt q ∈ convexHull ℝ (S' : Set R3) := by
            intro q hq
            rcases Finset.mem_disjSum.mp hq with ⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩
            · exact subset_convexHull ℝ (S' : Set R3) (Finset.mem_union_left _ hu)
            · exact subset_convexHull ℝ (S' : Set R3)
                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
          rw [← hPt_sum]
          exact hConvS'.sum_mem hWt_nn hWt_sum hPt_mem
      · refine convexHull_min ?_ ((convex_convexHull ℝ (S : Set R3)).inter hConvHalf)
        intro q hq
        have hq' : q ∈ S' := hq
        rcases Finset.mem_union.mp hq' with hq_le | hq_img
        · have hm := Finset.mem_filter.mp hq_le
          exact ⟨subset_convexHull ℝ (S : Set R3) hm.1, hm.2⟩
        · rcases Finset.mem_image.mp hq_img with ⟨⟨u, v⟩, hp, rfl⟩
          rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
          have hu_m := Finset.mem_filter.mp hu
          have hv_m := Finset.mem_filter.mp hv
          have hv_gt : c < inner ℝ n v := not_le.mp hv_m.2
          have hD_pos : 0 < inner ℝ n v - inner ℝ n u := by linarith [hu_m.2]
          have hD_ne : inner ℝ n v - inner ℝ n u ≠ 0 := ne_of_gt hD_pos
          have ha_nn : 0 ≤ (inner ℝ n v - c) / (inner ℝ n v - inner ℝ n u) :=
            div_nonneg (by linarith) (le_of_lt hD_pos)
          have hb_nn : 0 ≤ (c - inner ℝ n u) / (inner ℝ n v - inner ℝ n u) :=
            div_nonneg (by linarith [hu_m.2]) (le_of_lt hD_pos)
          have hab1 : (inner ℝ n v - c) / (inner ℝ n v - inner ℝ n u) +
              (c - inner ℝ n u) / (inner ℝ n v - inner ℝ n u) = 1 := by
            field_simp [hD_ne]; ring
          refine ⟨(convex_convexHull ℝ (S : Set R3))
            (subset_convexHull ℝ (S : Set R3) hu_m.1)
            (subset_convexHull ℝ (S : Set R3) hv_m.1) ha_nn hb_nn hab1, ?_⟩
          change inner ℝ n (crossPt n c u v) ≤ c
          dsimp only [crossPt]
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hEqC : ((inner ℝ n v - c) / (inner ℝ n v - inner ℝ n u)) * inner ℝ n u +
              ((c - inner ℝ n u) / (inner ℝ n v - inner ℝ n u)) * inner ℝ n v = c := by
            field_simp [hD_ne]; ring
          linarith

    let cutCellFinset : PolyCell3 → Finset R3 → Finset R3 := fun H S =>
      H.foldr (fun p acc => cutHalfSpaceFinset p.1 p.2 acc) S

    have hCutCell : ∀ (H : PolyCell3) (S : Finset R3),
        convexHull ℝ (S : Set R3) ∩ polyCellSet H =
          convexHull ℝ (cutCellFinset H S : Set R3) := by
      intro H S
      induction H with
      | nil =>
        have hUniv : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hUniv, Set.inter_univ]; rfl
      | cons p ps ih =>
        have hCons : polyCellSet (p :: ps) = polyCellSet ps ∩ {x : R3 | inner ℝ p.1 x ≤ p.2} := by
          ext x
          simp only [polyCellSet, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, Set.mem_inter_iff]
          exact and_comm
        rw [hCons, ← Set.inter_assoc, ih, hCutHalf]; rfl

    let octSigma : Bool × Bool × Bool → ℝ := fun o => if o.1 then 1 else -1
    let octK : Bool × Bool × Bool → Fin 3 := fun o => if o.2.1 then 0 else 1
    let octJ : Bool × Bool × Bool → Fin 3 := fun o => if o.2.1 then 1 else 0
    let octTau : Bool × Bool × Bool → ℝ := fun o => if o.2.2 then 1 else -1
    let octCell : Bool × Bool × Bool → PolyCell3 := fun o =>
      let σ := octSigma o
      let k := octK o
      let j := octJ o
      let τ := octTau o
      [(-(σ • e_vec k), 0),
       (σ • e_vec k, 1),
       (e_vec j - σ • e_vec k, 0),
       (-e_vec j - σ • e_vec k, 0),
       (-(τ • e_vec 2), 0)]

    have hOctMem_iff : ∀ (o : Bool × Bool × Bool) (y : R3),
        y ∈ polyCellSet (octCell o) ↔
          0 ≤ octSigma o * y (octK o) ∧
          octSigma o * y (octK o) ≤ 1 ∧
          y (octJ o) ≤ octSigma o * y (octK o) ∧
          -y (octJ o) ≤ octSigma o * y (octK o) ∧
          0 ≤ octTau o * y 2 := by
      intro o y
      simp only [polyCellSet, octCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, inner_neg_left, inner_sub_left,
        real_inner_smul_left, hInnerE]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨by linarith, h2, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨by linarith, h2, by linarith, by linarith, by linarith⟩

    have hOctProps : ∀ (o : Bool × Bool × Bool) (y : R3),
        y ∈ polyCellSet (octCell o) →
        max (|y 0|) (|y 1|) = octSigma o * y (octK o) ∧
        octSigma o * y (octK o) ≤ 1 ∧
        |y 2| = octTau o * y 2 ∧
        0 ≤ octTau o * y 2 := by
      rintro ⟨b_s, b_k, b_t⟩ y hy
      obtain ⟨h1, h2, h3, h4, h5⟩ := (hOctMem_iff (b_s, b_k, b_t) y).mp hy
      have hAbsK : |y (octK (b_s, b_k, b_t))| =
          octSigma (b_s, b_k, b_t) * y (octK (b_s, b_k, b_t)) := by
        cases b_s <;> simp only [octSigma, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        · rw [abs_of_nonpos (by linarith)]; ring
        · rw [abs_of_nonneg (by linarith)]; ring
      have hAbsJ : |y (octJ (b_s, b_k, b_t))| ≤
          octSigma (b_s, b_k, b_t) * y (octK (b_s, b_k, b_t)) :=
        abs_le.mpr ⟨by linarith, h3⟩
      have hMax : max (|y 0|) (|y 1|) =
          octSigma (b_s, b_k, b_t) * y (octK (b_s, b_k, b_t)) := by
        cases b_k <;> simp only [octK, octJ, Bool.false_eq_true, ↓reduceIte] at hAbsK hAbsJ ⊢
        · rw [← hAbsK]; exact max_eq_right (by linarith)
        · rw [← hAbsK]; exact max_eq_left (by linarith)
      have hAbs2 : |y 2| = octTau (b_s, b_k, b_t) * y 2 := by
        cases b_t <;> simp only [octTau, Bool.false_eq_true, ↓reduceIte] at h5 ⊢
        · rw [abs_of_nonpos (by linarith)]; ring
        · rw [abs_of_nonneg (by linarith)]; ring
      exact ⟨hMax, h2, hAbs2, h5⟩

    have hOctCover : ∀ y : R3, max (|y 0|) (|y 1|) ≤ 1 →
        ∃ o : Bool × Bool × Bool, y ∈ polyCellSet (octCell o) := by
      intro y hmax
      let b_k : Bool := decide (|y 1| ≤ |y 0|)
      let k : Fin 3 := if b_k then 0 else 1
      let b_s : Bool := decide (0 ≤ y k)
      let b_t : Bool := decide (0 ≤ y 2)
      refine ⟨(b_s, b_k, b_t), (hOctMem_iff (b_s, b_k, b_t) y).mpr ?_⟩
      have hSig : octSigma (b_s, b_k, b_t) * y (octK (b_s, b_k, b_t)) = |y k| := by
        change (if b_s then (1 : ℝ) else -1) * y k = |y k|
        by_cases hs : 0 ≤ y k
        · simp only [b_s, hs, decide_true, ↓reduceIte, one_mul, abs_of_nonneg hs]
        · simp only [b_s, hs, decide_false, Bool.false_eq_true, ↓reduceIte,
            abs_of_neg (not_le.mp hs)]
          ring
      have hTau : 0 ≤ octTau (b_s, b_k, b_t) * y 2 := by
        change 0 ≤ (if b_t then (1 : ℝ) else -1) * y 2
        by_cases ht : 0 ≤ y 2
        · simp only [b_t, ht, decide_true, ↓reduceIte, one_mul]
        · simp only [b_t, ht, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith
      rw [hSig]
      refine ⟨abs_nonneg _, ?_, ?_, ?_, hTau⟩
      · by_cases hk : |y 1| ≤ |y 0| <;> simp only [k, b_k, hk, decide_true, decide_false, ↓reduceIte]
        · exact le_trans (le_max_left _ _) hmax
        · exact le_trans (le_max_right _ _) hmax
      · by_cases hk : |y 1| ≤ |y 0|
        · simp only [octJ, k, b_k, hk, decide_true, ↓reduceIte]
          exact le_trans (le_abs_self _) hk
        · simp only [octJ, k, b_k, hk, decide_false, Bool.false_eq_true, ↓reduceIte]
          linarith [le_abs_self (y 0), not_le.mp hk]
      · by_cases hk : |y 1| ≤ |y 0|
        · simp only [octJ, k, b_k, hk, decide_true, ↓reduceIte]
          exact le_trans (neg_le_abs _) hk
        · simp only [octJ, k, b_k, hk, decide_false, Bool.false_eq_true, ↓reduceIte]
          linarith [neg_le_abs (y 0), not_le.mp hk]

    let R_set : Finset ℝ :=
      polys_pyr.toFinset.biUnion (fun P =>
        (Finset.univ : Finset (Bool × Bool × Bool)).biUnion (fun o =>
          let Q := cutCellFinset (octCell o) P.toFinset
          let σ := octSigma o
          let k := octK o
          let τ := octTau o
          (Q.filter (fun z => 0 < 1 - σ * z k ∧ 1 - σ * z k < τ * z 2)).image
            (fun z => (τ * z 2 - (1 - σ * z k)) / (1 - σ * z k))))

    have hR_pos : ∀ r ∈ R_set, 0 < r := by
      intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨P, _, hr1⟩
      rcases Finset.mem_biUnion.mp hr1 with ⟨o, _, hr2⟩
      rcases Finset.mem_image.mp hr2 with ⟨z, hz, rfl⟩
      rcases (Finset.mem_filter.mp hz).2 with ⟨hu_pos, huw⟩
      exact div_pos (by linarith) hu_pos

    let ε : ℝ := if hR : R_set.Nonempty then R_set.min' hR / 2 else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with hR
      · linarith [hR_pos _ (R_set.min'_mem hR)]
      · norm_num

    have hε_lt_R : ∀ r ∈ R_set, ε < r := by
      intro r hr
      have hne : R_set.Nonempty := ⟨r, hr⟩
      dsimp only [ε]
      simp only [hne, ↓reduceDIte]
      have hmin_pos : 0 < R_set.min' hne := hR_pos _ (R_set.min'_mem hne)
      have hmin_le : R_set.min' hne ≤ r := R_set.min'_le r hr
      linarith

    have hClear : ∀ P ∈ polys_pyr, ∀ y ∈ convexHull ℝ {v : R3 | v ∈ P},
        max (|y 0|) (|y 1|) ≤ 1 →
        |y 2| ≤ (1 + ε) * (1 - max (|y 0|) (|y 1|)) →
        y ∈ plCubeEquator := by
      intro P hP y hy_hull hy_max hy_lens
      have hSetEq : ({v : R3 | v ∈ P} : Set R3) = (P.toFinset : Set R3) := by
        ext v; simp
      obtain ⟨o, hy_oct⟩ := hOctCover y hy_max
      let Q : Finset R3 := cutCellFinset (octCell o) P.toFinset
      have hHullInter : convexHull ℝ {v : R3 | v ∈ P} ∩ polyCellSet (octCell o) =
          convexHull ℝ (Q : Set R3) := by
        rw [hSetEq]; exact hCutCell (octCell o) P.toFinset
      have hy_Q : y ∈ convexHull ℝ (Q : Set R3) := by
        rw [← hHullInter]; exact ⟨hy_hull, hy_oct⟩
      obtain ⟨lam, hlam_nn, hlam_sum, hlam_y⟩ := Finset.mem_convexHull'.mp hy_Q
      let σ := octSigma o
      let k := octK o
      let τ := octTau o
      let gf : R3 → ℝ := fun p => τ * p 2 - (1 + ε) * (1 - σ * p k)
      have hz_props : ∀ z ∈ Q, 0 ≤ gf z ∧ (gf z = 0 → σ * z k = 1 ∧ z 2 = 0) := by
        intro z hz
        have hz_mem : z ∈ convexHull ℝ {v : R3 | v ∈ P} ∩ polyCellSet (octCell o) := by
          rw [hHullInter]; exact subset_convexHull ℝ (Q : Set R3) hz
        obtain ⟨hz_max, hz_le1, hz_abs2, hz_nn2⟩ := hOctProps o z hz_mem.2
        let u : ℝ := 1 - σ * z k
        let w : ℝ := τ * z 2
        have hu_nn : 0 ≤ u := by dsimp [u]; linarith
        rcases le_or_gt w u with hwu | huw
        · have hz_bip : z ∈ plBipyramid := by
            change max (|z 0|) (|z 1|) + |z 2| ≤ 1
            rw [hz_max, hz_abs2]; dsimp [u, w] at hwu; linarith
          have hz_eq : z ∈ plCubeEquator := hExt P hP z hz_mem.1 hz_bip
          have hzk1 : σ * z k = 1 := by rw [← hz_max]; exact hz_eq.1
          have hz20 : z 2 = 0 := hz_eq.2
          have hg0 : gf z = 0 := by dsimp [gf]; rw [hzk1, hz20]; ring
          exact ⟨le_of_eq hg0.symm, fun _ => ⟨hzk1, hz20⟩⟩
        · rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
          · have hg_pos : 0 < gf z := by
              dsimp [gf]
              have h1 : 1 - σ * z k = 0 := hu0.symm
              rw [h1]; dsimp [u, w] at huw; linarith
            exact ⟨le_of_lt hg_pos, fun h0 => absurd h0 (ne_of_gt hg_pos)⟩
          · have hRatioMem : (w - u) / u ∈ R_set := by
              refine Finset.mem_biUnion.mpr ⟨P, List.mem_toFinset.mpr hP, ?_⟩
              refine Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ o, ?_⟩
              exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hu_pos, huw⟩, rfl⟩
            have hε_lt : ε < (w - u) / u := hε_lt_R _ hRatioMem
            have hmul : ε * u < w - u := (lt_div_iff₀ hu_pos).mp hε_lt
            have hg_pos : 0 < gf z := by dsimp [gf]; dsimp [u, w] at hmul; linarith
            exact ⟨le_of_lt hg_pos, fun h0 => absurd h0 (ne_of_gt hg_pos)⟩
      obtain ⟨hy_max_eq, _, hy_abs2_eq, _⟩ := hOctProps o y hy_oct
      have hSumG_eq : ∑ z ∈ Q, lam z * gf z = gf y := by
        have hyk : y k = ∑ z ∈ Q, lam z * z k := by
          rw [← hlam_y, hSumCoord]
        have hy2 : y 2 = ∑ z ∈ Q, lam z * z 2 := by
          rw [← hlam_y, hSumCoord]
        dsimp only [gf]
        rw [hyk, hy2]
        calc ∑ z ∈ Q, lam z * (τ * z 2 - (1 + ε) * (1 - σ * z k))
            = τ * (∑ z ∈ Q, lam z * z 2) -
                (1 + ε) * ((∑ z ∈ Q, lam z) - σ * (∑ z ∈ Q, lam z * z k)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
                  ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun z _ => by ring
          _ = τ * (∑ z ∈ Q, lam z * z 2) - (1 + ε) * (1 - σ * (∑ z ∈ Q, lam z * z k)) := by
              rw [hlam_sum]
      have hGy_nonpos : gf y ≤ 0 := by
        dsimp only [gf]
        rw [← hy_abs2_eq, ← hy_max_eq]
        linarith
      have hSumG_nn : 0 ≤ ∑ z ∈ Q, lam z * gf z :=
        Finset.sum_nonneg fun z hz => mul_nonneg (hlam_nn z hz) (hz_props z hz).1
      have hSumG_zero : ∑ z ∈ Q, lam z * gf z = 0 :=
        le_antisymm (hSumG_eq.trans_le hGy_nonpos) hSumG_nn
      have hTermZero : ∀ z ∈ Q, lam z * gf z = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
          mul_nonneg (hlam_nn z hz) (hz_props z hz).1).mp hSumG_zero
      have hTermEq : ∀ z ∈ Q, lam z * (σ * z k - 1) = 0 ∧ lam z * z 2 = 0 := by
        intro z hz
        rcases mul_eq_zero.mp (hTermZero z hz) with hl0 | hg0
        · exact ⟨by rw [hl0, zero_mul], by rw [hl0, zero_mul]⟩
        · obtain ⟨h1, h2⟩ := (hz_props z hz).2 hg0
          exact ⟨by rw [h1, sub_self, mul_zero], by rw [h2, mul_zero]⟩
      have hy2_zero : y 2 = 0 := by
        rw [← hlam_y, hSumCoord]
        exact Finset.sum_eq_zero fun z hz => (hTermEq z hz).2
      have hyk_one : σ * y k = 1 := by
        have hSub0 : ∑ z ∈ Q, lam z * (σ * z k - 1) = 0 :=
          Finset.sum_eq_zero fun z hz => (hTermEq z hz).1
        have hSubEq : ∑ z ∈ Q, lam z * (σ * z k - 1) = σ * y k - 1 := by
          rw [← hlam_y, hSumCoord]
          calc ∑ z ∈ Q, lam z * (σ * z k - 1)
              = σ * (∑ z ∈ Q, lam z * z k) - ∑ z ∈ Q, lam z := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun z _ => by ring
            _ = σ * (∑ z ∈ Q, lam z * z k) - 1 := by rw [hlam_sum]
        linarith
      exact ⟨hy_max_eq.trans hyk_one, hy2_zero⟩

    
    let lensH : R3 → ℝ := fun y => max (0 : ℝ) (1 - max (|y 0|) (|y 1|))
    let phiKink : ℝ → ℝ → ℝ := fun h z =>
      z - (2 / (2 + ε)) * max (0 : ℝ) (z + (1 + ε) * h)
        + (4 * (1 + ε) / (ε * (2 + ε))) * max (0 : ℝ) (z - h)
        - (2 / ε) * max (0 : ℝ) (z - (1 + ε) * h)
    let Θ_mod : R3 → R3 := fun y => BraidClosure.mkR3 (y 0) (y 1) (phiKink (lensH y) (y 2))
    let Θ_mod_inv : R3 → R3 := fun w => BraidClosure.mkR3 (w 0) (w 1) (-phiKink (lensH w) (-w 2))

    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    have h2ε_pos : 0 < 2 + ε := by linarith
    have h2ε_ne : 2 + ε ≠ 0 := ne_of_gt h2ε_pos

    have hPhi_I1 : ∀ {h z : ℝ}, 0 ≤ h → z ≤ -(1 + ε) * h → phiKink h z = z := by
      intro h z hh hz
      have h_ord1 : -(1 + ε) * h ≤ h := by nlinarith
      have h_ord2 : h ≤ (1 + ε) * h := by nlinarith
      dsimp only [phiKink]
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring

    have hPhi_I2 : ∀ {h z : ℝ}, 0 ≤ h → -(1 + ε) * h ≤ z → z ≤ h →
        phiKink h z = (ε * z - 2 * (1 + ε) * h) / (2 + ε) := by
      intro h z hh hz1 hz2
      have h_ord2 : h ≤ (1 + ε) * h := by nlinarith
      dsimp only [phiKink]
      rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      field_simp [h2ε_ne]
      ring

    have hPhi_I3 : ∀ {h z : ℝ}, 0 ≤ h → h ≤ z → z ≤ (1 + ε) * h →
        phiKink h z = ((2 + ε) * z - 2 * (1 + ε) * h) / ε := by
      intro h z hh hz1 hz2
      have h_ord1 : -(1 + ε) * h ≤ h := by nlinarith
      dsimp only [phiKink]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      field_simp [hε_ne, h2ε_ne]
      ring

    have hPhi_I4 : ∀ {h z : ℝ}, 0 ≤ h → (1 + ε) * h ≤ z → phiKink h z = z := by
      intro h z hh hz
      have h_ord1 : -(1 + ε) * h ≤ h := by nlinarith
      have h_ord2 : h ≤ (1 + ε) * h := by nlinarith
      dsimp only [phiKink]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      field_simp [hε_ne, h2ε_ne]
      ring

    have hInvol : ∀ (h z : ℝ), 0 ≤ h → -phiKink h (-phiKink h z) = z := by
      intro h z hh
      rcases le_total z (-(1 + ε) * h) with hz1 | hz1
      · rw [hPhi_I1 hh hz1, hPhi_I4 hh (by linarith)]
        ring
      · rcases le_total z h with hz2 | hz2
        · have hw : -phiKink h z = (2 * (1 + ε) * h - ε * z) / (2 + ε) := by
            rw [hPhi_I2 hh hz1 hz2]; ring
          have hw_lo : h ≤ -phiKink h z := by
            rw [hw, le_div_iff₀ h2ε_pos]; nlinarith
          have hw_hi : -phiKink h z ≤ (1 + ε) * h := by
            rw [hw, div_le_iff₀ h2ε_pos]; nlinarith
          rw [hPhi_I3 hh hw_lo hw_hi, hw]
          field_simp [hε_ne, h2ε_ne]
          ring
        · rcases le_total z ((1 + ε) * h) with hz3 | hz3
          · have hw : -phiKink h z = (2 * (1 + ε) * h - (2 + ε) * z) / ε := by
              rw [hPhi_I3 hh hz2 hz3]; ring
            have hw_lo : -(1 + ε) * h ≤ -phiKink h z := by
              rw [hw, le_div_iff₀ hε_pos]; nlinarith
            have hw_hi : -phiKink h z ≤ h := by
              rw [hw, div_le_iff₀ hε_pos]; nlinarith
            rw [hPhi_I2 hh hw_lo hw_hi, hw]
            field_simp [hε_ne, h2ε_ne]
            ring
          · rw [hPhi_I4 hh hz3, hPhi_I1 hh (by linarith)]
            ring

    have hLeftMod : ∀ y : R3, Θ_mod_inv (Θ_mod y) = y := by
      intro y
      have hh : 0 ≤ lensH y := le_max_left 0 _
      have hH_eq : lensH (Θ_mod y) = lensH y := rfl
      ext i
      fin_cases i
      · rfl
      · rfl
      · change -phiKink (lensH (Θ_mod y)) (-(phiKink (lensH y) (y 2))) = y 2
        rw [hH_eq]
        exact hInvol (lensH y) (y 2) hh

    have hRightMod : ∀ w : R3, Θ_mod (Θ_mod_inv w) = w := by
      intro w
      have hh : 0 ≤ lensH w := le_max_left 0 _
      have hH_eq : lensH (Θ_mod_inv w) = lensH w := rfl
      ext i
      fin_cases i
      · rfl
      · rfl
      · change phiKink (lensH (Θ_mod_inv w)) (-phiKink (lensH w) (-w 2)) = w 2
        rw [hH_eq]
        have hInv := hInvol (lensH w) (-w 2) hh
        linarith

    have hPA_abs0 : HasSplitPA (fun y : R3 => |y 0|) := hPA_abs (hPA_coord 0)
    have hPA_abs1 : HasSplitPA (fun y : R3 => |y 1|) := hPA_abs (hPA_coord 1)
    have hPA_max01 : HasSplitPA (fun y : R3 => max (|y 0|) (|y 1|)) :=
      hPA_max hPA_abs0 hPA_abs1
    have hPA_lensH : HasSplitPA lensH :=
      hPA_max (hPA_const 0) (hPA_sub (hPA_const 1) hPA_max01)
    have hPA_phi_gen : ∀ {ζ : R3 → ℝ}, HasSplitPA ζ →
        HasSplitPA (fun y : R3 => phiKink (lensH y) (ζ y)) := by
      intro ζ hζ
      dsimp only [phiKink]
      have ht1 : HasSplitPA (fun y => max (0 : ℝ) (ζ y + (1 + ε) * lensH y)) :=
        hPA_max (hPA_const 0) (hPA_add hζ (hPA_smul (1 + ε) hPA_lensH))
      have ht2 : HasSplitPA (fun y => max (0 : ℝ) (ζ y - lensH y)) :=
        hPA_max (hPA_const 0) (hPA_sub hζ hPA_lensH)
      have ht3 : HasSplitPA (fun y => max (0 : ℝ) (ζ y - (1 + ε) * lensH y)) :=
        hPA_max (hPA_const 0) (hPA_sub hζ (hPA_smul (1 + ε) hPA_lensH))
      have hs1 := hPA_sub hζ (hPA_smul (2 / (2 + ε)) ht1)
      have hs2 := hPA_add hs1 (hPA_smul (4 * (1 + ε) / (ε * (2 + ε))) ht2)
      exact hPA_sub hs2 (hPA_smul (2 / ε) ht3)

    have hPL_mod : IsGlobalPLHomeoR3 Θ_mod Θ_mod_inv :=
      mkGlobalPLHomeo (hPA_coord 0) (hPA_coord 1) (hPA_phi_gen (hPA_coord 2))
        (hPA_coord 0) (hPA_coord 1) (hPA_neg (hPA_phi_gen (hPA_neg (hPA_coord 2))))
        hLeftMod hRightMod

    have hPhi_at_h : ∀ h : ℝ, 0 ≤ h → phiKink h h = -h := by
      intro h hh
      rw [hPhi_I2 hh (by nlinarith) le_rfl]
      field_simp [h2ε_ne]
      ring

    have hPhi_zero : ∀ z : ℝ, phiKink 0 z = z := by
      intro z
      rcases le_total z 0 with hz | hz
      · exact hPhi_I1 le_rfl (by linarith)
      · exact hPhi_I4 le_rfl (by linarith)

    refine ⟨Θ_mod, Θ_mod_inv, hPL_mod, ?_, ?_⟩
    · ext w
      constructor
      · rintro ⟨y, ⟨hmax_y, hy2_nn⟩, rfl⟩
        have hh_eq : lensH y = y 2 := by
          dsimp only [lensH]
          have h1 : 1 - max (|y 0|) (|y 1|) = y 2 := by linarith
          rw [h1, max_eq_right hy2_nn]
        have hΘ2 : (Θ_mod y) 2 = -y 2 := by
          change phiKink (lensH y) (y 2) = -y 2
          rw [hh_eq, hPhi_at_h (y 2) hy2_nn]
        change max (|y 0|) (|y 1|) - (Θ_mod y) 2 = 1 ∧ (Θ_mod y) 2 ≤ 0
        rw [hΘ2]
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hmax_w, hw2_np⟩
        refine ⟨Θ_mod_inv w, ?_, hRightMod w⟩
        have hh_eq : lensH w = -w 2 := by
          dsimp only [lensH]
          have h1 : 1 - max (|w 0|) (|w 1|) = -w 2 := by linarith
          rw [h1, max_eq_right (by linarith)]
        have hInv2 : (Θ_mod_inv w) 2 = -w 2 := by
          change -phiKink (lensH w) (-w 2) = -w 2
          rw [hh_eq, hPhi_at_h (-w 2) (by linarith), neg_neg]
        change max (|w 0|) (|w 1|) + (Θ_mod_inv w) 2 = 1 ∧ 0 ≤ (Θ_mod_inv w) 2
        rw [hInv2]
        exact ⟨by linarith, by linarith⟩
    · intro P hP y hy_hull
      have hFixZ : phiKink (lensH y) (y 2) = y 2 := by
        rcases lt_or_ge 1 (max (|y 0|) (|y 1|)) with hgt1 | hle1
        · have hh0 : lensH y = 0 := by
            dsimp only [lensH]; exact max_eq_left (by linarith)
          rw [hh0, hPhi_zero]
        · rcases lt_or_ge ((1 + ε) * (1 - max (|y 0|) (|y 1|))) (|y 2|) with hgt_lens | hle_lens
          · have hh_eq : lensH y = 1 - max (|y 0|) (|y 1|) := by
              dsimp only [lensH]; exact max_eq_right (by linarith)
            have hh_nn : 0 ≤ 1 - max (|y 0|) (|y 1|) := by linarith
            rw [hh_eq]
            rcases lt_abs.mp hgt_lens with hy_pos | hy_neg
            · exact hPhi_I4 hh_nn (le_of_lt hy_pos)
            · exact hPhi_I1 hh_nn (by linarith)
          · have hy_eq : y ∈ plCubeEquator := hClear P hP y hy_hull hle1 hle_lens
            have hh0 : lensH y = 0 := by
              dsimp only [lensH]; rw [hy_eq.1, sub_self, max_self]
            rw [hh0, hPhi_zero]
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hFixZ


theorem square_equator_subdiv_and_bdry_poly (hWind : WindingEngineSpec)
    (hSubdiv : ∀ (Q : List (ℝ × ℝ)) (subPts : ℕ → List ℝ),
      IsSimplePoly2D Q →
      (∀ m : ℕ, m < Q.length → List.IsChain (· < ·) ((0 : ℝ) :: (subPts m ++ [1]))) →
      let Q_sub := subdivPoly2D Q subPts
      IsSimplePoly2D Q_sub ∧
      polyEdgeSet2D Q_sub = polyEdgeSet2D Q ∧
      (∀ x : ℝ × ℝ, wRay Q_sub x = wRay Q x) ∧
      jordanDisk2D Q_sub = jordanDisk2D Q)
    (V_bdry : List R3) (domTris_eq : List (R3 × R3 × R3))
    (f_eq : R3 → R3) (L_cap : ℝ × ℝ → R3)
    (hSimpP : IsSimplePoly2D (V_bdry.map projXY))
    (hCarEq : surfCarrier domTris_eq = plCubeBdry 1)
    (hInjEq : Set.InjOn f_eq (plCubeBdry 1))
    (hAffEq : ∀ d ∈ domTris_eq, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f_eq A (surfTriHull d))
    (hImgEq : f_eq '' plCubeEquator = plEdgeUnion V_bdry)
    (hLcapBdry : ∀ k : Fin V_bdry.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let next := (k.val + 1) % V_bdry.length
      have hn : next < V_bdry.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      L_cap ((1 - α) • projXY (V_bdry[k.val]'k.isLt) + α • projXY (V_bdry[next]'hn)) =
        (1 - α) • (V_bdry[k.val]'k.isLt) + α • (V_bdry[next]'hn)) :
    ∃ P₁ P₂ : List (ℝ × ℝ),
      let β : ℝ × ℝ → ℝ × ℝ := fun p => projXY (f_eq (mkCubePt p 0))
      IsSimplePoly2D P₁ ∧
      IsSimplePoly2D P₂ ∧
      P₁.length = P₂.length ∧
      polyEdgeSet2D P₁ = {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1} ∧
      (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P₁ → wRay P₁ x = 0 ∨ wRay P₁ x = 1) ∧
      jordanDisk2D P₁ = closedSquare2 1 ∧
      polyEdgeSet2D P₂ = polyEdgeSet2D (V_bdry.map projXY) ∧
      (∀ k : Fin P₁.length, ∀ hk₂ : k.val < P₂.length,
        ∀ hkn₂ : (k.val + 1) % P₁.length < P₂.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let q₀ := P₁[k.val]'k.isLt
        let q₁ := P₁[(k.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        β ((1 - α) • q₀ + α • q₁) =
          (1 - α) • (P₂[k.val]'hk₂) + α • (P₂[(k.val + 1) % P₁.length]'hkn₂)) ∧
      (∀ x ∈ plCubeEquator, L_cap (β (x 0, x 1)) = f_eq x) :=
by
  classical
  have _ := hSimpP

  
  
  
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hCube0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun p z => hMk0 p.1 p.2 z
  have hCube1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun p z => hMk1 p.1 p.2 z
  have hCube2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun p z => hMk2 p.1 p.2 z

  have hLift2D : ∀ (a b : ℝ × ℝ) (c : ℝ),
      mkCubePt ((1 - c) • a + c • b) 0 = (1 - c) • mkCubePt a 0 + c • mkCubePt b 0 := by
    intro a b c
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]

  have hProjLin : ∀ (y₀ y₁ : R3) (c : ℝ),
      projXY ((1 - c) • y₀ + c • y₁) = (1 - c) • projXY y₀ + c • projXY y₁ := by
    intro y₀ y₁ c
    ext <;> simp [projXY]

  have hMkProj : ∀ x : R3, x 2 = 0 → mkCubePt (x 0, x 1) 0 = x := by
    intro x hx2
    ext i
    fin_cases i
    · exact hMk0 (x 0) (x 1) 0
    · exact hMk1 (x 0) (x 1) 0
    · exact (hMk2 (x 0) (x 1) 0).trans hx2.symm

  have hEqSubBdry : plCubeEquator ⊆ plCubeBdry 1 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change |x 0| ≤ 1; exact le_trans (le_max_left _ _) (le_of_eq hx.1)
      · change |x 1| ≤ 1; exact le_trans (le_max_right _ _) (le_of_eq hx.1)
      · change |x 2| ≤ 1; rw [hx.2, abs_zero]; norm_num
    · intro ho
      have hlt : max (|x 0|) (|x 1|) < 1 := max_lt (ho 0) (ho 1)
      linarith [hx.1]

  have hGetCongr2D : ∀ (K : List (ℝ × ℝ)) (a b : ℕ) (ha : a < K.length) (hb : b < K.length),
      a = b → K[a]'ha = K[b]'hb := by
    intro K a b ha _ hab
    subst hab
    rfl

  
  
  
  let Q₀ : List (ℝ × ℝ) := squareLoop2D 1
  have hE₀ : segment ℝ ((1 : ℝ), (-1 : ℝ)) (1, 1) = {p : ℝ × ℝ | p.1 = 1 ∧ |p.2| ≤ 1} := by
    ext p
    rw [segment_eq_image]
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩
      refine ⟨by simp [Prod.fst_add, Prod.smul_fst], abs_le.mpr ⟨?_, ?_⟩⟩
      · simp [Prod.snd_add, Prod.smul_snd]; linarith
      · simp [Prod.snd_add, Prod.smul_snd]; linarith
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp2 with ⟨hp2_lo, hp2_hi⟩
      refine ⟨(p.2 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> dsimp <;> linarith

  have hE₁ : segment ℝ ((1 : ℝ), (1 : ℝ)) (-1, 1) = {p : ℝ × ℝ | |p.1| ≤ 1 ∧ p.2 = 1} := by
    ext p
    rw [segment_eq_image]
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩
      refine ⟨abs_le.mpr ⟨?_, ?_⟩, by simp [Prod.snd_add, Prod.smul_snd]⟩
      · simp [Prod.fst_add, Prod.smul_fst]; linarith
      · simp [Prod.fst_add, Prod.smul_fst]; linarith
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
      refine ⟨(1 - p.1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> dsimp <;> linarith

  have hE₂ : segment ℝ ((-1 : ℝ), (1 : ℝ)) (-1, -1) = {p : ℝ × ℝ | p.1 = -1 ∧ |p.2| ≤ 1} := by
    ext p
    rw [segment_eq_image]
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩
      refine ⟨by simp [Prod.fst_add, Prod.smul_fst]; ring, abs_le.mpr ⟨?_, ?_⟩⟩
      · simp [Prod.snd_add, Prod.smul_snd]; linarith
      · simp [Prod.snd_add, Prod.smul_snd]; linarith
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp2 with ⟨hp2_lo, hp2_hi⟩
      refine ⟨(1 - p.2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> dsimp <;> linarith

  have hE₃ : segment ℝ ((-1 : ℝ), (-1 : ℝ)) (1, -1) = {p : ℝ × ℝ | |p.1| ≤ 1 ∧ p.2 = -1} := by
    ext p
    rw [segment_eq_image]
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩
      refine ⟨abs_le.mpr ⟨?_, ?_⟩, by simp [Prod.snd_add, Prod.smul_snd]; ring⟩
      · simp [Prod.fst_add, Prod.smul_fst]; linarith
      · simp [Prod.fst_add, Prod.smul_fst]; linarith
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
      refine ⟨(p.1 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> dsimp <;> linarith

  have hSimpQ₀ : IsSimplePoly2D Q₀ := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [Q₀, squareLoop2D] <;> norm_num
    · intro i p hp
      fin_cases i
      · have hp' : p ∈ segment ℝ ((1 : ℝ), (-1 : ℝ)) (1, 1) ∩ segment ℝ (1, 1) (-1, 1) := by
          simpa [Q₀, squareLoop2D] using hp
        rw [hE₀, hE₁] at hp'
        suffices p = (1, 1) by simpa [Q₀, squareLoop2D] using this
        ext; exact hp'.1.1; exact hp'.2.2
      · have hp' : p ∈ segment ℝ ((1 : ℝ), (1 : ℝ)) (-1, 1) ∩ segment ℝ (-1, 1) (-1, -1) := by
          simpa [Q₀, squareLoop2D] using hp
        rw [hE₁, hE₂] at hp'
        suffices p = (-1, 1) by simpa [Q₀, squareLoop2D] using this
        ext; exact hp'.2.1; exact hp'.1.2
      · have hp' : p ∈ segment ℝ ((-1 : ℝ), (1 : ℝ)) (-1, -1) ∩ segment ℝ (-1, -1) (1, -1) := by
          simpa [Q₀, squareLoop2D] using hp
        rw [hE₂, hE₃] at hp'
        suffices p = (-1, -1) by simpa [Q₀, squareLoop2D] using this
        ext; exact hp'.1.1; exact hp'.2.2
      · have hp' : p ∈ segment ℝ ((-1 : ℝ), (-1 : ℝ)) (1, -1) ∩ segment ℝ (1, -1) (1, 1) := by
          simpa [Q₀, squareLoop2D] using hp
        rw [hE₃, hE₀] at hp'
        suffices p = (1, -1) by simpa [Q₀, squareLoop2D] using this
        ext; exact hp'.2.1; exact hp'.1.2
    · intro i j hij hij1 hji1
      rw [Set.disjoint_left]
      intro p hpi hpj
      fin_cases i <;> fin_cases j
      · exact absurd (by decide) hij
      · exact absurd (by decide) hij1
      · have hpi' : p ∈ segment ℝ ((1 : ℝ), (-1 : ℝ)) (1, 1) := by
          simpa [Q₀, squareLoop2D] using hpi
        have hpj' : p ∈ segment ℝ ((-1 : ℝ), (1 : ℝ)) (-1, -1) := by
          simpa [Q₀, squareLoop2D] using hpj
        rw [hE₀] at hpi'; rw [hE₂] at hpj'; linarith [hpi'.1, hpj'.1]
      · exact absurd (by decide) hji1
      · exact absurd (by decide) hji1
      · exact absurd (by decide) hij
      · exact absurd (by decide) hij1
      · have hpi' : p ∈ segment ℝ ((1 : ℝ), (1 : ℝ)) (-1, 1) := by
          simpa [Q₀, squareLoop2D] using hpi
        have hpj' : p ∈ segment ℝ ((-1 : ℝ), (-1 : ℝ)) (1, -1) := by
          simpa [Q₀, squareLoop2D] using hpj
        rw [hE₁] at hpi'; rw [hE₃] at hpj'; linarith [hpi'.2, hpj'.2]
      · have hpi' : p ∈ segment ℝ ((-1 : ℝ), (1 : ℝ)) (-1, -1) := by
          simpa [Q₀, squareLoop2D] using hpi
        have hpj' : p ∈ segment ℝ ((1 : ℝ), (-1 : ℝ)) (1, 1) := by
          simpa [Q₀, squareLoop2D] using hpj
        rw [hE₂] at hpi'; rw [hE₀] at hpj'; linarith [hpi'.1, hpj'.1]
      · exact absurd (by decide) hji1
      · exact absurd (by decide) hij
      · exact absurd (by decide) hij1
      · exact absurd (by decide) hij1
      · have hpi' : p ∈ segment ℝ ((-1 : ℝ), (-1 : ℝ)) (1, -1) := by
          simpa [Q₀, squareLoop2D] using hpi
        have hpj' : p ∈ segment ℝ ((1 : ℝ), (1 : ℝ)) (-1, 1) := by
          simpa [Q₀, squareLoop2D] using hpj
        rw [hE₃] at hpi'; rw [hE₁] at hpj'; linarith [hpi'.2, hpj'.2]
      · exact absurd (by decide) hji1
      · exact absurd (by decide) hij

  have hEdgesQ₀_union : polyEdgeSet2D Q₀ =
      segment ℝ ((1 : ℝ), (-1 : ℝ)) (1, 1) ∪
      segment ℝ ((1 : ℝ), (1 : ℝ)) (-1, 1) ∪
      segment ℝ ((-1 : ℝ), (1 : ℝ)) (-1, -1) ∪
      segment ℝ ((-1 : ℝ), (-1 : ℝ)) (1, -1) := by
    ext p
    simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · left; left; left; simpa [Q₀, squareLoop2D] using hi
      · left; left; right; simpa [Q₀, squareLoop2D] using hi
      · left; right; simpa [Q₀, squareLoop2D] using hi
      · right; simpa [Q₀, squareLoop2D] using hi
    · rintro (((h0 | h1) | h2) | h3)
      · exact ⟨⟨0, by decide⟩, by simpa [Q₀, squareLoop2D] using h0⟩
      · exact ⟨⟨1, by decide⟩, by simpa [Q₀, squareLoop2D] using h1⟩
      · exact ⟨⟨2, by decide⟩, by simpa [Q₀, squareLoop2D] using h2⟩
      · exact ⟨⟨3, by decide⟩, by simpa [Q₀, squareLoop2D] using h3⟩

  have hEdgesQ₀ : polyEdgeSet2D Q₀ =
      {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1} := by
    rw [hEdgesQ₀_union, hE₀, hE₁, hE₂, hE₃]
    ext p
    simp only [Set.mem_union, Set.mem_setOf_eq, closedSquare2]
    constructor
    · rintro (((⟨hp1, hp2⟩ | ⟨hp1, hp2⟩) | ⟨hp1, hp2⟩) | ⟨hp1, hp2⟩)
      · have ha1 : |p.1| = 1 := by rw [hp1]; norm_num
        exact ⟨⟨le_of_eq ha1, hp2⟩, by rw [ha1, max_eq_left hp2]⟩
      · have ha2 : |p.2| = 1 := by rw [hp2]; norm_num
        exact ⟨⟨hp1, le_of_eq ha2⟩, by rw [ha2, max_eq_right hp1]⟩
      · have ha1 : |p.1| = 1 := by rw [hp1]; norm_num
        exact ⟨⟨le_of_eq ha1, hp2⟩, by rw [ha1, max_eq_left hp2]⟩
      · have ha2 : |p.2| = 1 := by rw [hp2]; norm_num
        exact ⟨⟨hp1, le_of_eq ha2⟩, by rw [ha2, max_eq_right hp1]⟩
    · rintro ⟨⟨hp1, hp2⟩, hmax⟩
      rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
      · have ha1 : |p.1| = 1 := hm1.symm.trans hmax
        rcases eq_or_eq_neg_of_abs_eq ha1 with hpos | hneg
        · left; left; left; exact ⟨hpos, hp2⟩
        · left; right; exact ⟨hneg, hp2⟩
      · have ha2 : |p.2| = 1 := hm2.symm.trans hmax
        rcases eq_or_eq_neg_of_abs_eq ha2 with hpos | hneg
        · left; left; right; exact ⟨hp1, hpos⟩
        · right; exact ⟨hp1, hneg⟩

  have hwRayQ₀_ext : ∀ x : ℝ × ℝ, x ∉ closedSquare2 1 → wRay Q₀ x = 0 := by
    intro x hx_out
    have hSumEq : wRay Q₀ x =
        edgeCrossInt (1, -1) (1, 1) x +
        (edgeCrossInt (1, 1) (-1, 1) x +
          (edgeCrossInt (-1, 1) (-1, -1) x +
            edgeCrossInt (-1, -1) (1, -1) x)) := by
      have hfr : List.finRange Q₀.length =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
      unfold wRay
      rw [hfr]
      simp [Q₀, squareLoop2D, add_assoc]
    rw [hSumEq]
    have hc1 : edgeCrossInt (1, 1) (-1, 1) x = 0 := by
      unfold edgeCrossInt; split_ifs <;> linarith
    have hc3 : edgeCrossInt (-1, -1) (1, -1) x = 0 := by
      unfold edgeCrossInt; split_ifs <;> linarith
    rw [hc1, hc3]
    by_cases hy : -1 ≤ x.2 ∧ x.2 < 1
    · have hx2_le : |x.2| ≤ 1 := abs_le.mpr ⟨hy.1, le_of_lt hy.2⟩
      have hx1_gt1 : 1 < |x.1| := by
        by_contra hle
        exact hx_out ⟨not_lt.mp hle, hx2_le⟩
      rcases lt_abs.mp hx1_gt1 with hx1_pos | hx1_neg
      · have hc0 : edgeCrossInt (1, -1) (1, 1) x = 0 := by
          unfold edgeCrossInt; dsimp only
          rw [if_pos hy, if_neg (by linarith)]
        have hc2 : edgeCrossInt (-1, 1) (-1, -1) x = 0 := by
          unfold edgeCrossInt; dsimp only
          rw [if_neg (by intro h; linarith [h.1, h.2]), if_pos hy, if_neg (by linarith)]
        rw [hc0, hc2]; norm_num
      · have hc0 : edgeCrossInt (1, -1) (1, 1) x = 1 := by
          unfold edgeCrossInt; dsimp only
          rw [if_pos hy, if_pos (by linarith)]
        have hc2 : edgeCrossInt (-1, 1) (-1, -1) x = -1 := by
          unfold edgeCrossInt; dsimp only
          rw [if_neg (by intro h; linarith [h.1, h.2]), if_pos hy, if_pos (by linarith)]
        rw [hc0, hc2]; norm_num
    · have hc0 : edgeCrossInt (1, -1) (1, 1) x = 0 := by
        unfold edgeCrossInt; dsimp only
        rw [if_neg hy, if_neg (by intro h; linarith [h.1, h.2])]
      have hc2 : edgeCrossInt (-1, 1) (-1, -1) x = 0 := by
        unfold edgeCrossInt; dsimp only
        rw [if_neg (by intro h; linarith [h.1, h.2]), if_neg hy]
      rw [hc0, hc2]; norm_num

  have hwRayQ₀_int : ∀ x : ℝ × ℝ, x ∈ closedSquare2 1 → x ∉ polyEdgeSet2D Q₀ →
      wRay Q₀ x = 1 := by
    intro x hx_in hx_not_edge
    rw [hEdgesQ₀] at hx_not_edge
    have hmax_le : max (|x.1|) (|x.2|) ≤ 1 := max_le hx_in.1 hx_in.2
    have hmax_ne : max (|x.1|) (|x.2|) ≠ 1 := fun h => hx_not_edge ⟨hx_in, h⟩
    have hmax_lt : max (|x.1|) (|x.2|) < 1 := lt_of_le_of_ne hmax_le hmax_ne
    exact hWind.2.2.2.2.2 1 one_pos x
      (lt_of_le_of_lt (le_max_left _ _) hmax_lt)
      (lt_of_le_of_lt (le_max_right _ _) hmax_lt)

  have hwRayQ₀_dichot : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q₀ →
      wRay Q₀ x = 0 ∨ wRay Q₀ x = 1 := by
    intro x hx_not
    by_cases hx_in : x ∈ closedSquare2 1
    · exact Or.inr (hwRayQ₀_int x hx_in hx_not)
    · exact Or.inl (hwRayQ₀_ext x hx_in)

  have hDiskQ₀ : jordanDisk2D Q₀ = closedSquare2 1 := by
    ext x
    simp only [jordanDisk2D, jordanInt2D, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (hx_e | ⟨hx_ne, hw_ne⟩)
      · rw [hEdgesQ₀] at hx_e; exact hx_e.1
      · by_contra hx_out
        exact hw_ne (hwRayQ₀_ext x hx_out)
    · intro hx_in
      by_cases hx_e : x ∈ polyEdgeSet2D Q₀
      · exact Or.inl hx_e
      · refine Or.inr ⟨hx_e, ?_⟩
        rw [hwRayQ₀_int x hx_in hx_e]
        decide

  
  
  
  have hSubdivSeg : ∀ (u₀ u₁ : R3),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • u₀ + t • u₁ ∈ plCubeBdry 1) →
      ∃ cuts : List ℝ,
        List.IsChain (· < ·) ((0 : ℝ) :: (cuts ++ [1])) ∧
        ∀ t_a t_b : ℝ, 0 ≤ t_a → t_a < t_b → t_b ≤ 1 →
          (∀ s ∈ cuts, ¬ (t_a < s ∧ s < t_b)) →
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            let x_a := (1 - t_a) • u₀ + t_a • u₁
            let x_b := (1 - t_b) • u₀ + t_b • u₁
            f_eq ((1 - α) • x_a + α • x_b) =
              (1 - α) • f_eq x_a + α • f_eq x_b := by
    intro u₀ u₁ hSegBdry
    let γ : ℝ → R3 := fun t => (1 - t) • u₀ + t • u₁
    have hContGamma : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hGammaComb : ∀ (t₁ t₂ a b : ℝ), a + b = 1 →
        a • γ t₁ + b • γ t₂ = γ (a * t₁ + b * t₂) := by
      intro t₁ t₂ a b hab
      have ha : a = 1 - b := by linarith
      ext i
      dsimp only [γ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha]
      ring

    let I_of : R3 × R3 × R3 → Set ℝ := fun d =>
      Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' surfTriHull d

    have hCompI : ∀ d : R3 × R3 × R3, IsCompact (I_of d) := by
      intro d
      have hFin : (surfTriVerts d).Finite :=
        ((Set.finite_singleton d.2.2).insert d.2.1).insert d.1
      have hClosedHull : IsClosed (surfTriHull d) :=
        Set.Finite.isClosed_convexHull ℝ hFin
      exact isCompact_Icc.inter_right (hClosedHull.preimage hContGamma)

    have hConvI : ∀ d : R3 × R3 × R3, Convex ℝ (I_of d) := by
      intro d t₁ ht₁ t₂ ht₂ a b ha hb hab
      refine ⟨convex_Icc (0 : ℝ) 1 ht₁.1 ht₂.1 ha hb hab, ?_⟩
      change γ (a * t₁ + b * t₂) ∈ surfTriHull d
      rw [← hGammaComb t₁ t₂ a b hab]
      exact (convex_convexHull ℝ (surfTriVerts d)) ht₁.2 ht₂.2 ha hb hab

    let α_pt : R3 × R3 × R3 → ℝ := fun d =>
      if h : (I_of d).Nonempty then
        Classical.choose ((hCompI d).exists_isMinOn h continuousOn_id)
      else 0
    let β_pt : R3 × R3 × R3 → ℝ := fun d =>
      if h : (I_of d).Nonempty then
        Classical.choose ((hCompI d).exists_isMaxOn h continuousOn_id)
      else 0

    have hIntervalI : ∀ (d : R3 × R3 × R3), (I_of d).Nonempty →
        α_pt d ∈ I_of d ∧ β_pt d ∈ I_of d ∧
        I_of d = Set.Icc (α_pt d) (β_pt d) := by
      intro d hne
      have hα_spec := Classical.choose_spec ((hCompI d).exists_isMinOn hne continuousOn_id)
      have hβ_spec := Classical.choose_spec ((hCompI d).exists_isMaxOn hne continuousOn_id)
      have hα_eq : α_pt d =
          Classical.choose ((hCompI d).exists_isMinOn hne continuousOn_id) := dif_pos hne
      have hβ_eq : β_pt d =
          Classical.choose ((hCompI d).exists_isMaxOn hne continuousOn_id) := dif_pos hne
      have hα_mem : α_pt d ∈ I_of d := hα_eq ▸ hα_spec.1
      have hβ_mem : β_pt d ∈ I_of d := hβ_eq ▸ hβ_spec.1
      have hα_min : ∀ t ∈ I_of d, α_pt d ≤ t := by
        rw [hα_eq]; exact isMinOn_iff.mp hα_spec.2
      have hβ_max : ∀ t ∈ I_of d, t ≤ β_pt d := by
        rw [hβ_eq]; exact isMaxOn_iff.mp hβ_spec.2
      refine ⟨hα_mem, hβ_mem, Set.Subset.antisymm ?_ ?_⟩
      · intro t ht
        exact ⟨hα_min t ht, hβ_max t ht⟩
      · rintro t ⟨ht_lo, ht_hi⟩
        rcases eq_or_lt_of_le (le_trans ht_lo ht_hi) with hEq | hLt
        · have ht_eq : t = α_pt d := by linarith
          rwa [ht_eq]
        · have hden_pos : 0 < β_pt d - α_pt d := by linarith
          have hden_ne : β_pt d - α_pt d ≠ 0 := ne_of_gt hden_pos
          let s : ℝ := (t - α_pt d) / (β_pt d - α_pt d)
          have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hden_pos)
          have h1s0 : 0 ≤ 1 - s := by
            have h1s : 1 - s = (β_pt d - t) / (β_pt d - α_pt d) := by
              dsimp only [s]; field_simp [hden_ne]; ring
            rw [h1s]
            exact div_nonneg (by linarith) (le_of_lt hden_pos)
          have ht_comb : (1 - s) * α_pt d + s * β_pt d = t := by
            dsimp only [s]; field_simp [hden_ne]; ring
          rw [← ht_comb]
          exact hConvI d hα_mem hβ_mem h1s0 hs0 (by ring)

    let rawPts : List ℝ := domTris_eq.flatMap (fun d => [α_pt d, β_pt d])
    let S : Finset ℝ := rawPts.toFinset.filter (fun t => 0 < t ∧ t < 1)
    let cuts : List ℝ := S.sort (· ≤ ·)

    have hMemCuts : ∀ t : ℝ, t ∈ cuts ↔ t ∈ rawPts ∧ 0 < t ∧ t < 1 := by
      intro t
      rw [Finset.mem_sort, Finset.mem_filter, List.mem_toFinset]

    have hPairCuts : List.Pairwise (· < ·) cuts := by
      have hLe : List.Pairwise (· ≤ ·) cuts := Finset.pairwise_sort S (· ≤ ·)
      have hNe : List.Pairwise (· ≠ ·) cuts := Finset.sort_nodup S (· ≤ ·)
      exact (List.Pairwise.and hLe hNe).imp (fun h => lt_of_le_of_ne h.1 h.2)

    have hPairApp : List.Pairwise (· < ·) (cuts ++ [1]) := by
      rw [List.pairwise_append]
      refine ⟨hPairCuts, List.pairwise_singleton _ 1, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact ((hMemCuts a).mp ha).2.2

    have hPairFull : List.Pairwise (· < ·) ((0 : ℝ) :: (cuts ++ [1])) := by
      rw [List.pairwise_cons]
      refine ⟨?_, hPairApp⟩
      intro b hb
      rcases List.mem_append.mp hb with hbc | hb1
      · exact ((hMemCuts b).mp hbc).2.1
      · rw [List.mem_singleton] at hb1
        subst hb1
        norm_num

    refine ⟨cuts, List.Pairwise.isChain hPairFull, ?_⟩
    intro t_a t_b hta0 htab htb1 hGap α hα
    let t_mid : ℝ := (t_a + t_b) / 2
    have ht_mid_Icc : t_mid ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
    have hmid_car : γ t_mid ∈ surfCarrier domTris_eq := by
      rw [hCarEq]
      exact hSegBdry t_mid ht_mid_Icc
    simp only [surfCarrier, Set.mem_iUnion, exists_prop] at hmid_car
    rcases hmid_car with ⟨d_star, hd_star, hmid_hull⟩
    have hmid_I : t_mid ∈ I_of d_star := ⟨ht_mid_Icc, hmid_hull⟩
    obtain ⟨hα_in, hβ_in, hI_eq⟩ := hIntervalI d_star ⟨t_mid, hmid_I⟩
    have hmid_bounds : α_pt d_star ≤ t_mid ∧ t_mid ≤ β_pt d_star := by
      rwa [hI_eq] at hmid_I
    have hα_raw : α_pt d_star ∈ rawPts :=
      List.mem_flatMap.mpr ⟨d_star, hd_star, List.mem_cons_self⟩
    have hβ_raw : β_pt d_star ∈ rawPts :=
      List.mem_flatMap.mpr ⟨d_star, hd_star, List.Mem.tail _ List.mem_cons_self⟩

    have hα_le_ta : α_pt d_star ≤ t_a := by
      by_contra hlt
      have hta_lt : t_a < α_pt d_star := not_le.mp hlt
      have hα_lt_tb : α_pt d_star < t_b := by dsimp [t_mid] at hmid_bounds; linarith
      have hα_cuts : α_pt d_star ∈ cuts :=
        (hMemCuts _).mpr ⟨hα_raw, by linarith, by linarith⟩
      exact hGap (α_pt d_star) hα_cuts ⟨hta_lt, hα_lt_tb⟩

    have htb_le_β : t_b ≤ β_pt d_star := by
      by_contra hlt
      have hβ_lt_tb : β_pt d_star < t_b := not_le.mp hlt
      have hta_lt_β : t_a < β_pt d_star := by dsimp [t_mid] at hmid_bounds; linarith
      have hβ_cuts : β_pt d_star ∈ cuts :=
        (hMemCuts _).mpr ⟨hβ_raw, by linarith, by linarith⟩
      exact hGap (β_pt d_star) hβ_cuts ⟨hta_lt_β, hβ_lt_tb⟩

    have hta_in : t_a ∈ I_of d_star := by
      rw [hI_eq]
      exact ⟨hα_le_ta, by linarith⟩
    have htb_in : t_b ∈ I_of d_star := by
      rw [hI_eq]
      exact ⟨by linarith, htb_le_β⟩
    let x_a : R3 := (1 - t_a) • u₀ + t_a • u₁
    let x_b : R3 := (1 - t_b) • u₀ + t_b • u₁
    have hxa_hull : x_a ∈ surfTriHull d_star := hta_in.2
    have hxb_hull : x_b ∈ surfTriHull d_star := htb_in.2
    have hxab_hull : (1 - α) • x_a + α • x_b ∈ surfTriHull d_star :=
      (convex_convexHull ℝ (surfTriVerts d_star)) hxa_hull hxb_hull
        (by linarith [hα.2]) hα.1 (by ring)
    obtain ⟨A, hA⟩ := hAffEq d_star hd_star
    change f_eq ((1 - α) • x_a + α • x_b) = (1 - α) • f_eq x_a + α • f_eq x_b
    rw [hA hxab_hull, hA hxa_hull, hA hxb_hull,
        ← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap,
        AffineMap.lineMap_apply_module]

  
  
  
  have hQ₀_seg_bdry : ∀ m : Fin Q₀.length,
      let q₀ := Q₀[m.val]'m.isLt
      let q₁ := Q₀[(m.val + 1) % Q₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • mkCubePt q₀ 0 + t • mkCubePt q₁ 0 ∈ plCubeBdry 1 := by
    intro m q₀ q₁ t ht
    rw [← hLift2D q₀ q₁ t]
    have hp_seg : (1 - t) • q₀ + t • q₁ ∈ segment ℝ q₀ q₁ := by
      rw [segment_eq_image]
      exact ⟨t, ht, rfl⟩
    have hp_edge : (1 - t) • q₀ + t • q₁ ∈ polyEdgeSet2D Q₀ := by
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      exact ⟨m, hp_seg⟩
    rw [hEdgesQ₀] at hp_edge
    apply hEqSubBdry
    refine ⟨?_, hCube2 _ 0⟩
    change max (|(mkCubePt ((1 - t) • q₀ + t • q₁) 0) 0|)
      (|(mkCubePt ((1 - t) • q₀ + t • q₁) 0) 1|) = 1
    rw [hCube0, hCube1]
    exact hp_edge.2

  let cuts_of : Fin Q₀.length → List ℝ := fun m =>
    Classical.choose (hSubdivSeg _ _ (hQ₀_seg_bdry m))
  have hCuts_spec : ∀ m : Fin Q₀.length,
      let q₀ := Q₀[m.val]'m.isLt
      let q₁ := Q₀[(m.val + 1) % Q₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
      List.IsChain (· < ·) ((0 : ℝ) :: (cuts_of m ++ [1])) ∧
      ∀ t_a t_b : ℝ, 0 ≤ t_a → t_a < t_b → t_b ≤ 1 →
        (∀ s ∈ cuts_of m, ¬ (t_a < s ∧ s < t_b)) →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let x_a := (1 - t_a) • mkCubePt q₀ 0 + t_a • mkCubePt q₁ 0
          let x_b := (1 - t_b) • mkCubePt q₀ 0 + t_b • mkCubePt q₁ 0
          f_eq ((1 - α) • x_a + α • x_b) =
            (1 - α) • f_eq x_a + α • f_eq x_b :=
    fun m => Classical.choose_spec (hSubdivSeg _ _ (hQ₀_seg_bdry m))

  let subPts : ℕ → List ℝ := fun m =>
    if hm : m < Q₀.length then cuts_of ⟨m, hm⟩ else []

  have hChainSub : ∀ m : ℕ, m < Q₀.length →
      List.IsChain (· < ·) ((0 : ℝ) :: (subPts m ++ [1])) := by
    intro m hm
    dsimp only [subPts]
    rw [dif_pos hm]
    exact (hCuts_spec ⟨m, hm⟩).1

  let P₁ : List (ℝ × ℝ) := subdivPoly2D Q₀ subPts
  obtain ⟨hSimp₁_raw, hEdges₁_eq, hwRay₁_eq, hDisk₁_eq⟩ := hSubdiv Q₀ subPts hSimpQ₀ hChainSub
  have hSimp₁ : IsSimplePoly2D P₁ := hSimp₁_raw
  have hEdges₁ : polyEdgeSet2D P₁ =
      {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1} :=
    hEdges₁_eq.trans hEdgesQ₀
  have hwRay₁ : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P₁ → wRay P₁ x = 0 ∨ wRay P₁ x = 1 := by
    intro x hx
    rw [hwRay₁_eq x]
    exact hwRayQ₀_dichot x (hEdges₁_eq ▸ hx)
  have hDisk₁ : jordanDisk2D P₁ = closedSquare2 1 :=
    hDisk₁_eq.trans hDiskQ₀

  have hP₁_adj_params : ∀ k : Fin P₁.length,
      ∃ (m : Fin Q₀.length) (t_a t_b : ℝ),
        0 ≤ t_a ∧ t_a < t_b ∧ t_b ≤ 1 ∧
        (∀ s ∈ subPts m.val, ¬ (t_a < s ∧ s < t_b)) ∧
        P₁[k.val]'k.isLt =
          (1 - t_a) • (Q₀[m.val]'m.isLt) +
            t_a • (Q₀[(m.val + 1) % Q₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) ∧
        P₁[(k.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          (1 - t_b) • (Q₀[m.val]'m.isLt) +
            t_b • (Q₀[(m.val + 1) % Q₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) := by
    let L : ℕ := Q₀.length
    have hL_pos : 0 < L := by decide
    let d : ℕ → ℕ := fun j => (subPts j).length + 1
    let off : ℕ → ℕ := fun r => ((List.range r).map d).sum
    let Λ : ℕ → List ℝ := fun j => (0 : ℝ) :: (subPts j ++ [1])
    let lamPt : ℕ → ℕ → ℝ := fun j s => (Λ j).getD s 0
    let phiM : Fin L → ℝ → ℝ × ℝ := fun m α =>
      (1 - α) • (Q₀[m.val]'m.isLt) +
        α • (Q₀[(m.val + 1) % L]'(Nat.mod_lt _ hL_pos))
    let B : Fin L → List (ℝ × ℝ) := fun m =>
      ((0 : ℝ) :: subPts m.val).map (phiM m)

    have hd_pos : ∀ j : ℕ, 0 < d j := fun j => by dsimp [d]; omega
    have hoff_zero : off 0 = 0 := rfl
    have hoff_succ : ∀ r : ℕ, off (r + 1) = off r + d r := by
      intro r
      dsimp only [off]
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
    have hoff_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → off r₁ ≤ off r₂ := by
      intro r₁ r₂ hle
      induction hle with
      | refl => exact le_rfl
      | @step b _ ih => rw [hoff_succ]; omega

    have hP₁_eq : P₁ = (List.finRange L).flatMap B := rfl
    have hLen_P₁ : P₁.length = off L := by
      rw [hP₁_eq, List.length_flatMap]
      dsimp only [off]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [B, d]
    have hN_pos : 0 < P₁.length := by
      have h3 : 3 ≤ P₁.length := hSimp₁.1
      omega

    have hRangeOff : ∀ r : ℕ,
        List.range (off r) =
          (List.range r).flatMap (fun j => (List.range (d j)).map (fun s => off j + s)) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        calc List.range (off (r + 1))
            = List.range (off r + d r) := by rw [hoff_succ]
          _ = List.range (off r) ++ (List.range (d r)).map (fun s => off r + s) :=
              List.range_add
          _ = (List.range r).flatMap (fun j => (List.range (d j)).map (fun s => off j + s)) ++
              (List.range (d r)).map (fun s => off r + s) := by rw [ih]
          _ = (List.range (r + 1)).flatMap
              (fun j => (List.range (d j)).map (fun s => off j + s)) := by
              rw [List.range_succ (n := r), List.flatMap_append]
              simp

    have hLenCons : ∀ j : ℕ, ((0 : ℝ) :: subPts j).length = d j := fun _ => List.length_cons
    have hLamLen : ∀ j : ℕ, (Λ j).length = d j + 1 := by
      intro j; simp [Λ, d]
    have hLam0 : ∀ j : ℕ, lamPt j 0 = 0 := fun _ => rfl
    have hLamD : ∀ j : ℕ, lamPt j (d j) = 1 := by
      intro j
      dsimp only [lamPt]
      have hApp : Λ j = ((0 : ℝ) :: subPts j) ++ [1] := rfl
      have hlt : d j < (((0 : ℝ) :: subPts j) ++ [1]).length := by simp [d]
      have hle : ((0 : ℝ) :: subPts j).length ≤ d j := le_of_eq (hLenCons j)
      rw [hApp, List.getD_eq_getElem _ 0 hlt, List.getElem_append_right hle]
      simp [hLenCons j]
    have hLamLt : ∀ (j s : ℕ) (hs : s < d j),
        lamPt j s = ((0 : ℝ) :: subPts j)[s]'(by rw [hLenCons j]; exact hs) := by
      intro j s hs
      dsimp only [lamPt]
      have hApp : Λ j = ((0 : ℝ) :: subPts j) ++ [1] := rfl
      have hs_l : s < ((0 : ℝ) :: subPts j).length := by rw [hLenCons j]; exact hs
      have hs_tot : s < (((0 : ℝ) :: subPts j) ++ [1]).length := by
        simp [d] at hs ⊢; omega
      rw [hApp, List.getD_eq_getElem _ 0 hs_tot, List.getElem_append_left hs_l]

    have hLookup : ∀ (m : Fin L) (s : ℕ), s < d m.val →
        ∀ h_idx : off m.val + s < P₁.length,
        P₁[off m.val + s]'h_idx = phiM m (lamPt m.val s) := by
      intro m s hs h_idx
      let M₀ : List (Fin L) := List.finRange L
      have hm_len : m.val < M₀.length := by simp [M₀, m.isLt]
      have hM₀_get : M₀[m.val]'hm_len = m := by simp [M₀]
      have hSplit : M₀ = M₀.take m.val ++ (m :: M₀.drop (m.val + 1)) := by
        calc M₀ = M₀.take m.val ++ M₀.drop m.val := (List.take_append_drop m.val M₀).symm
          _ = M₀.take m.val ++ (M₀[m.val]'hm_len :: M₀.drop (m.val + 1)) := by
              rw [List.drop_eq_getElem_cons hm_len]
          _ = M₀.take m.val ++ (m :: M₀.drop (m.val + 1)) := by rw [hM₀_get]
      let L_pre : List (ℝ × ℝ) := (M₀.take m.val).flatMap B
      let L_rest : List (ℝ × ℝ) := (M₀.drop (m.val + 1)).flatMap B
      have hP₁_split : P₁ = L_pre ++ (B m ++ L_rest) := by
        calc P₁ = M₀.flatMap B := hP₁_eq
          _ = (M₀.take m.val ++ (m :: M₀.drop (m.val + 1))).flatMap B := by rw [← hSplit]
          _ = L_pre ++ (B m ++ L_rest) := by rw [List.flatMap_append, List.flatMap_cons]
      have hLen_pre : L_pre.length = off m.val := by
        dsimp only [L_pre, off]
        rw [List.length_flatMap]
        congr 1
        apply List.ext_getElem
        · simp [M₀, Nat.min_eq_left (le_of_lt m.isLt)]
        · intro i hi1 hi2
          simp [M₀, B, d]
      have hLen_Bm : (B m).length = d m.val := by simp [B, d]
      have h_idx' : off m.val + s < (L_pre ++ (B m ++ L_rest)).length := hP₁_split ▸ h_idx
      have hGet1 : P₁[off m.val + s]'h_idx = (L_pre ++ (B m ++ L_rest))[off m.val + s]'h_idx' := by
        congr 1
      rw [hGet1, List.getElem_append_right (by omega)]
      have hSub_eq : off m.val + s - L_pre.length = s := by omega
      have hs_Bm : off m.val + s - L_pre.length < (B m).length := by omega
      rw [List.getElem_append_left hs_Bm]
      have hs_Bm' : s < (B m).length := by omega
      rw [hGetCongr2D (B m) _ s hs_Bm hs_Bm' hSub_eq]
      dsimp only [B]
      rw [List.getElem_map, hLamLt m.val s hs]

    intro k
    have hk_range : k.val ∈ List.range (off L) := by
      rw [List.mem_range, ← hLen_P₁]
      exact k.isLt
    rw [hRangeOff L, List.mem_flatMap] at hk_range
    rcases hk_range with ⟨j, hj_mem, hk_map⟩
    have hj_lt : j < L := List.mem_range.mp hj_mem
    rw [List.mem_map] at hk_map
    rcases hk_map with ⟨s, hs_mem, hk_eq⟩
    have hs_lt : s < d j := List.mem_range.mp hs_mem
    let m : Fin L := ⟨j, hj_lt⟩
    have hs_lt_m : s < d m.val := hs_lt
    have hk_eq_m : off m.val + s = k.val := hk_eq
    have hd_eq_m : d m.val = (subPts m.val).length + 1 := rfl

    have hPairLam : List.Pairwise (· < ·) (Λ m.val) :=
      (List.isChain_iff_pairwise.mp (hChainSub m.val m.isLt))
    have hLamMonoStrict : ∀ {a b : ℕ}, a < b → b ≤ d m.val →
        lamPt m.val a < lamPt m.val b := by
      intro a b hab hbd
      have ha_lt : a < (Λ m.val).length := by rw [hLamLen]; omega
      have hb_lt : b < (Λ m.val).length := by rw [hLamLen]; omega
      dsimp only [lamPt]
      rw [List.getD_eq_getElem _ 0 ha_lt, List.getD_eq_getElem _ 0 hb_lt]
      exact (List.pairwise_iff_getElem.mp hPairLam) a b ha_lt hb_lt hab
    have hLamMonoLe : ∀ {a b : ℕ}, a ≤ b → b ≤ d m.val →
        lamPt m.val a ≤ lamPt m.val b := by
      intro a b hab hbd
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hLamMonoStrict hlt hbd)

    let t_a : ℝ := lamPt m.val s
    let t_b : ℝ := lamPt m.val (s + 1)
    have hta0 : 0 ≤ t_a := by
      rw [← hLam0 m.val]
      exact hLamMonoLe (Nat.zero_le s) (by omega)
    have htab : t_a < t_b := hLamMonoStrict (Nat.lt_succ_self s) (by omega)
    have htb1 : t_b ≤ 1 := by
      rw [← hLamD m.val]
      exact hLamMonoLe (by omega) le_rfl
    have hAvoidSub : ∀ u ∈ subPts m.val, ¬ (t_a < u ∧ u < t_b) := by
      intro u hu ⟨h1, h2⟩
      rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
      have hi1_lt : i + 1 < d m.val := by omega
      have hLam_i1 : lamPt m.val (i + 1) = (subPts m.val)[i]'hi := by
        rw [hLamLt m.val (i + 1) hi1_lt]
        rfl
      by_cases hle : i + 1 ≤ s
      · have hle_val : lamPt m.val (i + 1) ≤ t_a := hLamMonoLe hle (by omega)
        rw [hLam_i1] at hle_val
        linarith
      · have hge : s + 1 ≤ i + 1 := by omega
        have hge_val : t_b ≤ lamPt m.val (i + 1) := hLamMonoLe hge (by omega)
        rw [hLam_i1] at hge_val
        linarith

    have hk_get : P₁[k.val]'k.isLt = phiM m t_a := by
      have hidx : off m.val + s < P₁.length := hk_eq_m.symm ▸ k.isLt
      rw [hGetCongr2D P₁ k.val (off m.val + s) k.isLt hidx hk_eq_m.symm]
      exact hLookup m s hs_lt_m hidx

    have hkn_get : P₁[(k.val + 1) % P₁.length]'(Nat.mod_lt _ hN_pos) = phiM m t_b := by
      by_cases hs1 : s + 1 < d m.val
      · have hk1_lt : k.val + 1 < P₁.length := by
          have h1 : off m.val + (s + 1) < off (m.val + 1) := by rw [hoff_succ]; omega
          have h2 : off (m.val + 1) ≤ off L := hoff_mono m.isLt
          omega
        have hmod : (k.val + 1) % P₁.length = off m.val + (s + 1) := by
          rw [Nat.mod_eq_of_lt hk1_lt]
          omega
        have hidx : off m.val + (s + 1) < P₁.length := by omega
        rw [hGetCongr2D P₁ _ (off m.val + (s + 1)) (Nat.mod_lt _ hN_pos) hidx hmod]
        exact hLookup m (s + 1) hs1 hidx
      · have hs_eq : s + 1 = d m.val := by omega
        have htb_eq1 : t_b = 1 := by
          dsimp only [t_b]
          rw [hs_eq, hLamD m.val]
        have hk1_eq : k.val + 1 = off (m.val + 1) := by
          have hsucc_m := hoff_succ m.val
          omega
        let m' : Fin L := ⟨(m.val + 1) % L, Nat.mod_lt _ hL_pos⟩
        have hmod_m' : (k.val + 1) % P₁.length = off m'.val + 0 := by
          rw [hk1_eq, hLen_P₁]
          by_cases hm1 : m.val + 1 < L
          · have hm'_val : m'.val = m.val + 1 := Nat.mod_eq_of_lt hm1
            have hoff_lt : off (m.val + 1) < off L := by
              have h1 : off (m.val + 1) < off (m.val + 2) := by
                rw [hoff_succ (m.val + 1)]
                exact Nat.lt_add_of_pos_right (hd_pos (m.val + 1))
              exact lt_of_lt_of_le h1 (hoff_mono hm1)
            rw [hm'_val, Nat.mod_eq_of_lt hoff_lt]
            omega
          · have hm_eq : m.val + 1 = L := by have := m.isLt; omega
            have hm'_val : m'.val = 0 := by dsimp [m']; rw [hm_eq, Nat.mod_self]
            rw [hm_eq, hm'_val, hoff_zero, Nat.mod_self]
        have hidx : off m'.val + 0 < P₁.length := by
          have hmod_lt := Nat.mod_lt (k.val + 1) hN_pos
          omega
        rw [hGetCongr2D P₁ _ (off m'.val + 0) (Nat.mod_lt _ hN_pos) hidx hmod_m']
        rw [hLookup m' 0 (hd_pos m'.val) hidx, hLam0 m'.val]
        dsimp only [phiM, m']
        rw [htb_eq1]
        simp

    exact ⟨m, t_a, t_b, hta0, htab, htb1, hAvoidSub, hk_get, hkn_get⟩

  
  
  
  let β : ℝ × ℝ → ℝ × ℝ := fun p => projXY (f_eq (mkCubePt p 0))
  let P₂ : List (ℝ × ℝ) := P₁.map β
  have hLen₁₂ : P₁.length = P₂.length := (List.length_map β).symm

  have hAffBeta : ∀ k : Fin P₁.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let q₀ := P₁[k.val]'k.isLt
      let q₁ := P₁[(k.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      β ((1 - α) • q₀ + α • q₁) = (1 - α) • β q₀ + α • β q₁ := by
    intro k α hα
    obtain ⟨m, t_a, t_b, hta0, htab, htb1, hAvoid, hq0_eq, hq1_eq⟩ := hP₁_adj_params k
    have hAvoidCuts : ∀ s ∈ cuts_of m, ¬ (t_a < s ∧ s < t_b) := by
      intro s hs
      have hs_sub : s ∈ subPts m.val := by
        dsimp only [subPts]
        rwa [dif_pos m.isLt]
      exact hAvoid s hs_sub
    let qm0 := Q₀[m.val]'m.isLt
    let qm1 := Q₀[(m.val + 1) % Q₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
    let q₀ := P₁[k.val]'k.isLt
    let q₁ := P₁[(k.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have hmk_q0 : mkCubePt q₀ 0 = (1 - t_a) • mkCubePt qm0 0 + t_a • mkCubePt qm1 0 := by
      dsimp only [q₀]; rw [hq0_eq]; exact hLift2D qm0 qm1 t_a
    have hmk_q1 : mkCubePt q₁ 0 = (1 - t_b) • mkCubePt qm0 0 + t_b • mkCubePt qm1 0 := by
      dsimp only [q₁]; rw [hq1_eq]; exact hLift2D qm0 qm1 t_b
    have hfeq_lin := (hCuts_spec m).2 t_a t_b hta0 htab htb1 hAvoidCuts α hα
    dsimp only at hfeq_lin
    change projXY (f_eq (mkCubePt ((1 - α) • q₀ + α • q₁) 0)) =
      (1 - α) • projXY (f_eq (mkCubePt q₀ 0)) + α • projXY (f_eq (mkCubePt q₁ 0))
    rw [hLift2D q₀ q₁ α, hmk_q0, hmk_q1, hfeq_lin, hProjLin]

  have hBetaSeg : ∀ k : Fin P₁.length, ∀ hk₂ : k.val < P₂.length,
      ∀ hkn₂ : (k.val + 1) % P₁.length < P₂.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let q₀ := P₁[k.val]'k.isLt
      let q₁ := P₁[(k.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      β ((1 - α) • q₀ + α • q₁) =
        (1 - α) • (P₂[k.val]'hk₂) + α • (P₂[(k.val + 1) % P₁.length]'hkn₂) := by
    intro k hk₂ hkn₂ α hα
    dsimp only [P₂]
    rw [List.getElem_map, List.getElem_map]
    exact hAffBeta k α hα

  have hLcapId : ∀ y ∈ plEdgeUnion V_bdry, L_cap (projXY y) = y := by
    intro y hy
    simp only [plEdgeUnion, Set.mem_iUnion] at hy
    rcases hy with ⟨j, hy_seg⟩
    rw [segment_eq_image] at hy_seg
    rcases hy_seg with ⟨α, hα, rfl⟩
    dsimp only
    rw [hProjLin]
    exact hLcapBdry j α hα

  have hLcapBeta : ∀ x ∈ plCubeEquator, L_cap (β (x 0, x 1)) = f_eq x := by
    intro x hx
    have hmk : mkCubePt (x 0, x 1) 0 = x := hMkProj x hx.2
    have hfx_mem : f_eq x ∈ plEdgeUnion V_bdry := by
      rw [← hImgEq]
      exact Set.mem_image_of_mem f_eq hx
    dsimp only [β]
    rw [hmk]
    exact hLcapId (f_eq x) hfx_mem

  have hp_in_eq : ∀ p ∈ polyEdgeSet2D P₁, mkCubePt p 0 ∈ plCubeEquator := by
    intro p hp
    rw [hEdges₁] at hp
    refine ⟨?_, hCube2 p 0⟩
    change max (|(mkCubePt p 0) 0|) (|(mkCubePt p 0) 1|) = 1
    rw [hCube0, hCube1]
    exact hp.2

  have hInjBeta : Set.InjOn β (polyEdgeSet2D P₁) := by
    intro p₁ hp₁ p₂ hp₂ hEqB
    have hx₁_eq : mkCubePt p₁ 0 ∈ plCubeEquator := hp_in_eq p₁ hp₁
    have hx₂_eq : mkCubePt p₂ 0 ∈ plCubeEquator := hp_in_eq p₂ hp₂
    have hPair1 : ((mkCubePt p₁ 0) 0, (mkCubePt p₁ 0) 1) = p₁ := by
      ext; exact hCube0 p₁ 0; exact hCube1 p₁ 0
    have hPair2 : ((mkCubePt p₂ 0) 0, (mkCubePt p₂ 0) 1) = p₂ := by
      ext; exact hCube0 p₂ 0; exact hCube1 p₂ 0
    have hfeq : f_eq (mkCubePt p₁ 0) = f_eq (mkCubePt p₂ 0) := by
      calc f_eq (mkCubePt p₁ 0)
          = L_cap (β ((mkCubePt p₁ 0) 0, (mkCubePt p₁ 0) 1)) := (hLcapBeta _ hx₁_eq).symm
        _ = L_cap (β p₁) := by rw [hPair1]
        _ = L_cap (β p₂) := by rw [hEqB]
        _ = L_cap (β ((mkCubePt p₂ 0) 0, (mkCubePt p₂ 0) 1)) := by rw [hPair2]
        _ = f_eq (mkCubePt p₂ 0) := hLcapBeta _ hx₂_eq
    have hx_eq : mkCubePt p₁ 0 = mkCubePt p₂ 0 :=
      hInjEq (hEqSubBdry hx₁_eq) (hEqSubBdry hx₂_eq) hfeq
    ext
    · have h0 := congrArg (fun v : R3 => v 0) hx_eq
      rwa [hCube0, hCube0] at h0
    · have h1 := congrArg (fun v : R3 => v 1) hx_eq
      rwa [hCube1, hCube1] at h1

  
  
  
  have hSegBeta : ∀ j : Fin P₁.length,
      let j1 := (j.val + 1) % P₁.length
      have hj1 : j1 < P₁.length := Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
      β '' segment ℝ (P₁[j.val]'j.isLt) (P₁[j1]'hj1) =
        segment ℝ (β (P₁[j.val]'j.isLt)) (β (P₁[j1]'hj1)) := by
    intro j j1 hj1
    rw [segment_eq_image, segment_eq_image, ← Set.image_comp]
    refine Set.image_congr ?_
    intro α hα
    exact hAffBeta j α hα

  have hSegSubP₁ : ∀ j : Fin P₁.length,
      segment ℝ (P₁[j.val]'j.isLt)
        (P₁[(j.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ⊆
        polyEdgeSet2D P₁ := by
    intro j x hx
    simp only [polyEdgeSet2D, Set.mem_iUnion]
    exact ⟨j, hx⟩

  have hP₂_len : P₂.length = P₁.length := List.length_map β
  have hModLen : ∀ n : ℕ, n % P₂.length = n % P₁.length := fun n => by rw [hP₂_len]

  have hP₂_seg : ∀ i : Fin P₂.length,
      let i' : Fin P₁.length := ⟨i.val, by omega⟩
      segment ℝ (P₂[i.val]'i.isLt)
        (P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
      β '' segment ℝ (P₁[i'.val]'i'.isLt)
        (P₁[(i'.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) := by
    intro i i'
    rw [hSegBeta i']
    congr 1
    · simp [P₂, i']
    · have hmod_eq : (i.val + 1) % P₂.length = (i'.val + 1) % P₁.length := hModLen (i.val + 1)
      have h_lt₂ : (i'.val + 1) % P₁.length < P₂.length := by
        have := Nat.mod_lt (i'.val + 1) (Nat.zero_lt_of_lt i'.isLt)
        omega
      rw [hGetCongr2D P₂ _ _ _ h_lt₂ hmod_eq]
      simp [P₂]

  have hEdges₂_img : polyEdgeSet2D P₂ = β '' polyEdgeSet2D P₁ := by
    ext y
    simp only [polyEdgeSet2D, Set.image_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [hP₂_seg i] at hi
      exact ⟨⟨i.val, by omega⟩, hi⟩
    · rintro ⟨j, hj⟩
      let i : Fin P₂.length := ⟨j.val, by omega⟩
      refine ⟨i, ?_⟩
      rw [hP₂_seg i]
      exact hj

  have hSimp₂ : IsSimplePoly2D P₂ := by
    have h3₁ : 3 ≤ P₁.length := hSimp₁.1
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i hEq
      let i' : Fin P₁.length := ⟨i.val, by omega⟩
      have hmod_eq : (i.val + 1) % P₂.length = (i'.val + 1) % P₁.length := hModLen (i.val + 1)
      have h_lt₂ : (i'.val + 1) % P₁.length < P₂.length := by
        have := Nat.mod_lt (i'.val + 1) (Nat.zero_lt_of_lt i'.isLt)
        omega
      rw [hGetCongr2D P₂ _ _ _ h_lt₂ hmod_eq] at hEq
      have hEq' : β (P₁[i'.val]'i'.isLt) =
          β (P₁[(i'.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) := by
        simpa [P₂, i'] using hEq
      have h1 : P₁[i'.val]'i'.isLt ∈ polyEdgeSet2D P₁ :=
        hSegSubP₁ i' (left_mem_segment ℝ _ _)
      have h2 : P₁[(i'.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) ∈
          polyEdgeSet2D P₁ :=
        hSegSubP₁ i' (right_mem_segment ℝ _ _)
      exact hSimp₁.2.1 i' (hInjBeta h1 h2 hEq')
    · intro i y ⟨hy1, hy2⟩
      let i' : Fin P₁.length := ⟨i.val, by omega⟩
      let i_next : Fin P₂.length :=
        ⟨(i.val + 1) % P₂.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      let i1' : Fin P₁.length := ⟨i_next.val, by omega⟩
      have hi1'_val : i1'.val = (i'.val + 1) % P₁.length := hModLen (i.val + 1)
      have hMod2_P₂ : (i.val + 2) % P₂.length = (i_next.val + 1) % P₂.length := by
        dsimp only [i_next]
        rw [Nat.mod_add_mod]
      have hGet2_P₂ : P₂[(i.val + 2) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          P₂[(i_next.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_next.isLt)) :=
        hGetCongr2D P₂ _ _ _ _ hMod2_P₂
      rw [hP₂_seg i] at hy1
      rw [hGet2_P₂, hP₂_seg i_next] at hy2
      rcases hy1 with ⟨x₁, hx₁, rfl⟩
      rcases hy2 with ⟨x₂, hx₂, hEqB⟩
      have hx12 : x₁ = x₂ := hInjBeta (hSegSubP₁ i' hx₁) (hSegSubP₁ i1' hx₂) hEqB.symm
      have hMod2_P₁ : (i1'.val + 1) % P₁.length = (i'.val + 2) % P₁.length := by
        rw [hi1'_val, Nat.mod_add_mod]
      have hx₂_seg2 : x₂ ∈ segment ℝ
          (P₁[(i'.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)))
          (P₁[(i'.val + 2) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) := by
        have hGet1 : P₁[i1'.val]'i1'.isLt =
            P₁[(i'.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) :=
          hGetCongr2D P₁ _ _ _ _ hi1'_val
        have hGet2 : P₁[(i1'.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i1'.isLt)) =
            P₁[(i'.val + 2) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) :=
          hGetCongr2D P₁ _ _ _ _ hMod2_P₁
        rwa [hGet1, hGet2] at hx₂
      have hx₁_eq : x₁ =
          P₁[(i'.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) :=
        Set.mem_singleton_iff.mp (hSimp₁.2.2.1 i' ⟨hx₁, hx12 ▸ hx₂_seg2⟩)
      rw [Set.mem_singleton_iff, hx₁_eq]
      have hGet_mid : P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          P₂[(i'.val + 1) % P₁.length]'(by
            have := Nat.mod_lt (i'.val + 1) (Nat.zero_lt_of_lt i'.isLt); omega) :=
        hGetCongr2D P₂ _ _ _ _ (hModLen (i.val + 1))
      rw [hGet_mid]
      simp [P₂]
    · intro i j hij hij1 hji1
      rw [Set.disjoint_left]
      intro y hyi hyj
      let i' : Fin P₁.length := ⟨i.val, by omega⟩
      let j' : Fin P₁.length := ⟨j.val, by omega⟩
      rw [hP₂_seg i] at hyi
      rw [hP₂_seg j] at hyj
      rcases hyi with ⟨x₁, hx₁, rfl⟩
      rcases hyj with ⟨x₂, hx₂, hEqB⟩
      have hx12 : x₁ = x₂ := hInjBeta (hSegSubP₁ i' hx₁) (hSegSubP₁ j' hx₂) hEqB.symm
      have hij1' : (i'.val + 1) % P₁.length ≠ j'.val := by
        dsimp only [i', j']
        rwa [← hP₂_len]
      have hji1' : (j'.val + 1) % P₁.length ≠ i'.val := by
        dsimp only [i', j']
        rwa [← hP₂_len]
      have hDisj := hSimp₁.2.2.2 i' j' hij hij1' hji1'
      exact Set.disjoint_left.mp hDisj hx₁ (hx12 ▸ hx₂)

  have hMkImgEq : (fun p : ℝ × ℝ => mkCubePt p 0) '' polyEdgeSet2D P₁ = plCubeEquator := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hp_in_eq p hp
    · intro x hx
      refine ⟨(x 0, x 1), ?_, hMkProj x hx.2⟩
      rw [hEdges₁]
      refine ⟨⟨?_, ?_⟩, hx.1⟩
      · exact le_trans (le_max_left _ _) (le_of_eq hx.1)
      · exact le_trans (le_max_right _ _) (le_of_eq hx.1)

  have hProjEdgeUnion : projXY '' plEdgeUnion V_bdry = polyEdgeSet2D (V_bdry.map projXY) := by
    have hProjSeg : ∀ a b : R3, projXY '' segment ℝ a b = segment ℝ (projXY a) (projXY b) := by
      intro a b
      rw [segment_eq_image, segment_eq_image, ← Set.image_comp]
      refine Set.image_congr ?_
      intro α _
      exact hProjLin a b α
    ext p
    simp only [plEdgeUnion, polyEdgeSet2D, Set.image_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [hProjSeg] at hi
      let i' : Fin (V_bdry.map projXY).length := ⟨i.val, by simp [i.isLt]⟩
      refine ⟨i', ?_⟩
      simpa [i', List.length_map, List.getElem_map] using hi
    · rintro ⟨i', hi'⟩
      have hi_lt : i'.val < V_bdry.length := by simpa using i'.isLt
      let i : Fin V_bdry.length := ⟨i'.val, hi_lt⟩
      refine ⟨i, ?_⟩
      rw [hProjSeg]
      simpa [i, List.length_map, List.getElem_map] using hi'

  have hEdges₂ : polyEdgeSet2D P₂ = polyEdgeSet2D (V_bdry.map projXY) := by
    calc polyEdgeSet2D P₂
        = β '' polyEdgeSet2D P₁ := hEdges₂_img
      _ = projXY '' (f_eq '' ((fun p : ℝ × ℝ => mkCubePt p 0) '' polyEdgeSet2D P₁)) := by
          dsimp only [β]
          rw [Set.image_image, Set.image_image]
      _ = projXY '' (f_eq '' plCubeEquator) := by rw [hMkImgEq]
      _ = projXY '' plEdgeUnion V_bdry := by rw [hImgEq]
      _ = polyEdgeSet2D (V_bdry.map projXY) := hProjEdgeUnion

  exact ⟨P₁, P₂, hSimp₁, hSimp₂, hLen₁₂, hEdges₁, hwRay₁, hDisk₁, hEdges₂, hBetaSeg, hLcapBeta⟩


theorem same_edge_jordan_disk_and_square_cap_homeo (hWind : WindingEngineSpec)
    (hMeisters : MeistersParabolaProp)
    (hSchoen : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      (∀ q ∈ Q, |q.1| < 4 ∧ |q.2| < 4) →
      ∃ Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ,
        IsPAHomeoSq4 Φ₂ Φ₂_inv ∧
        Φ₂ '' polyEdgeSet2D Q = {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 2})
    (hPaired : PairedPolyHomeoProp)
    (P₁ P₂ P_bdry : List (ℝ × ℝ))
    (P_cap : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (hSimp₁ : IsSimplePoly2D P₁)
    (hSimp₂ : IsSimplePoly2D P₂)
    (hLen : P₁.length = P₂.length)
    (hwRay₁ : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P₁ → wRay P₁ x = 0 ∨ wRay P₁ x = 1)
    (hDisk₁ : jordanDisk2D P₁ = closedSquare2 1)
    (hSimpB : IsSimplePoly2D P_bdry)
    (hEdges : polyEdgeSet2D P₂ = polyEdgeSet2D P_bdry)
    (hTriCap : PolyTriangulationData P_bdry 1 P_cap) :
    ∃ (domTris_2d : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (φ : ℝ × ℝ → ℝ × ℝ),
      let D_cap_2D : Set (ℝ × ℝ) := ⋃ t ∈ P_cap, triHull2D t
      IsConforming2DTriList domTris_2d ∧
      (⋃ d ∈ domTris_2d, triHull2D d) = closedSquare2 1 ∧
      ContinuousOn φ (closedSquare2 1) ∧
      Set.BijOn φ (closedSquare2 1) D_cap_2D ∧
      (∀ d ∈ domTris_2d, ∃ B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn φ B (triHull2D d)) ∧
      (∀ k : Fin P₁.length, ∀ hk₂ : k.val < P₂.length,
        ∀ hkn₂ : (k.val + 1) % P₁.length < P₂.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let q₀ := P₁[k.val]'k.isLt
        let q₁ := P₁[(k.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        φ ((1 - α) • q₀ + α • q₁) =
          (1 - α) • (P₂[k.val]'hk₂) + α • (P₂[(k.val + 1) % P₁.length]'hkn₂)) :=
by
  classical
  
  have hTriDisk : ∀ (Q : List (ℝ × ℝ)) (ε : ℤ)
      (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      PolyTriangulationData Q ε tris →
      jordanDisk2D Q = ⋃ t ∈ tris, triHull2D t := by
    intro Q ε tris hTri
    rcases hTri with ⟨hε, _, _, hEdgeSub, hOff, _⟩
    have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> omega
    ext x
    by_cases hx : x ∈ polyEdgeSet2D Q
    · constructor
      · intro _; exact hEdgeSub hx
      · intro _; exact Or.inl hx
    · obtain ⟨hInIff, hCases⟩ := hOff x hx
      constructor
      · rintro (hxE | ⟨_, hw_ne⟩)
        · exact absurd hxE hx
        · rcases hCases with hw0 | hwε
          · exact absurd hw0 hw_ne
          · exact hInIff.mpr hwε
      · intro hxD
        refine Or.inr ⟨hx, ?_⟩
        rw [hInIff.mp hxD]
        exact hε_ne

  let D_cap_2D : Set (ℝ × ℝ) := ⋃ t ∈ P_cap, triHull2D t
  have hDiskB : jordanDisk2D P_bdry = D_cap_2D := hTriDisk P_bdry 1 P_cap hTriCap
  obtain ⟨ε₂, tris₂, hTri₂, _⟩ := hMeisters P₂ hSimp₂
  have hDisk₂_tri : jordanDisk2D P₂ = ⋃ t ∈ tris₂, triHull2D t :=
    hTriDisk P₂ ε₂ tris₂ hTri₂

  have hIntNonempty : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q → (jordanInt2D Q).Nonempty := by
    intro Q hSimpQ
    have h0 : 0 < Q.length := by have := hSimpQ.1; omega
    let i₀ : Fin Q.length := ⟨0, h0⟩
    let a := Q[i₀.val]'i₀.isLt
    let b := Q[(i₀.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
    let mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    let nL := (-(b.2 - a.2), b.1 - a.1)
    obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 Q hSimpQ i₀
    obtain ⟨hp_pos, hp_neg, hw_diff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
    change mid + (δ₀ / 2) • nL ∉ polyEdgeSet2D Q at hp_pos
    change mid - (δ₀ / 2) • nL ∉ polyEdgeSet2D Q at hp_neg
    change wRay Q (mid + (δ₀ / 2) • nL) - wRay Q (mid - (δ₀ / 2) • nL) = 1 at hw_diff
    by_cases hw0 : wRay Q (mid + (δ₀ / 2) • nL) = 0
    · exact ⟨mid - (δ₀ / 2) • nL, hp_neg, by omega⟩
    · exact ⟨mid + (δ₀ / 2) • nL, hp_pos, hw0⟩

  have hNe₂ : (jordanInt2D P₂).Nonempty := hIntNonempty P₂ hSimp₂
  have hNeB : (jordanInt2D P_bdry).Nonempty := hIntNonempty P_bdry hSimpB

  
  let allV : List (ℝ × ℝ) := P₂ ++ P_bdry
  let norm1 : ℝ × ℝ → ℝ := fun v => |v.1| + |v.2|
  let B : ℝ := 1 + (allV.map norm1).sum
  have hListNonneg : ∀ x ∈ allV.map norm1, (0 : ℝ) ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    dsimp only [norm1]
    linarith [abs_nonneg v.1, abs_nonneg v.2]
  have hSumNonneg : 0 ≤ (allV.map norm1).sum := List.sum_nonneg hListNonneg
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hB_ne : B ≠ 0 := ne_of_gt hB_pos
  have hAllV_lt : ∀ v ∈ allV, |v.1| < B ∧ |v.2| < B := by
    intro v hv
    have hle : norm1 v ≤ (allV.map norm1).sum :=
      List.single_le_sum hListNonneg (norm1 v) (List.mem_map.mpr ⟨v, hv, rfl⟩)
    dsimp only [norm1, B] at hle ⊢
    exact ⟨by linarith [abs_nonneg v.2], by linarith [abs_nonneg v.1]⟩

  let openSq : ℝ → Set (ℝ × ℝ) := fun R => {p : ℝ × ℝ | |p.1| < R ∧ |p.2| < R}
  have hOpenSqConv : ∀ R : ℝ, 0 < R → Convex ℝ (openSq R) := by
    intro R _ x hx y hy a b ha hb hab
    have hCoord : ∀ u v : ℝ, |u| < R → |v| < R → |a * u + b * v| < R := by
      intro u v hu hv
      have htri : |a * u + b * v| ≤ a * |u| + b * |v| := by
        calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
          _ = |a| * |u| + |b| * |v| := by rw [abs_mul, abs_mul]
          _ = a * |u| + b * |v| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have h1 : a * |u| < a * R := mul_lt_mul_of_pos_left hu ha_pos
        have h2 : b * |v| ≤ b * R := mul_le_mul_of_nonneg_left (le_of_lt hv) hb
        have hsumR : a * R + b * R = R := by
          calc a * R + b * R = (a + b) * R := by ring
            _ = 1 * R := by rw [hab]
            _ = R := one_mul R
        linarith
    exact ⟨hCoord x.1 y.1 hx.1 hy.1, hCoord x.2 y.2 hx.2 hy.2⟩

  have hClosedSqConv : ∀ R : ℝ, 0 ≤ R → Convex ℝ (closedSquare2 R) := by
    intro R _ x hx y hy a b ha hb hab
    have hCoord : ∀ u v : ℝ, |u| ≤ R → |v| ≤ R → |a * u + b * v| ≤ R := by
      intro u v hu hv
      calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
        _ = |a| * |u| + |b| * |v| := by rw [abs_mul, abs_mul]
        _ = a * |u| + b * |v| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R + b * R :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
        _ = (a + b) * R := by ring
        _ = R := by rw [hab, one_mul]
    exact ⟨hCoord x.1 y.1 hx.1 hy.1, hCoord x.2 y.2 hx.2 hy.2⟩

  have hDiskB_sub : jordanDisk2D P_bdry ⊆ openSq B := by
    rw [hDiskB]
    intro p hp
    simp only [D_cap_2D, Set.mem_iUnion] at hp
    rcases hp with ⟨t, ht, hpt⟩
    obtain ⟨hv1, hv2, hv3, _⟩ := hTriCap.2.1 t ht
    refine convexHull_min ?_ (hOpenSqConv B hB_pos) hpt
    rintro v (rfl | rfl | rfl)
    · exact hAllV_lt _ (List.mem_append_right _ hv1)
    · exact hAllV_lt _ (List.mem_append_right _ hv2)
    · exact hAllV_lt _ (List.mem_append_right _ hv3)

  have hDisk₂_sub : jordanDisk2D P₂ ⊆ openSq B := by
    rw [hDisk₂_tri]
    intro p hp
    simp only [Set.mem_iUnion] at hp
    rcases hp with ⟨t, ht, hpt⟩
    obtain ⟨hv1, hv2, hv3, _⟩ := hTri₂.2.1 t ht
    refine convexHull_min ?_ (hOpenSqConv B hB_pos) hpt
    rintro v (rfl | rfl | rfl)
    · exact hAllV_lt _ (List.mem_append_left _ hv1)
    · exact hAllV_lt _ (List.mem_append_left _ hv2)
    · exact hAllV_lt _ (List.mem_append_left _ hv3)

  let E : Set (ℝ × ℝ) := polyEdgeSet2D P₂
  have hOpenB_sub_Sq4B : openSq B ⊆ closedSquare2 (4 * B) := by
    intro p hp
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

  have hIntSub₂ : jordanInt2D P₂ ⊆ closedSquare2 (4 * B) \ E := by
    intro p hp
    exact ⟨hOpenB_sub_Sq4B (hDisk₂_sub (Or.inr hp)), hp.1⟩

  have hIntSubB : jordanInt2D P_bdry ⊆ closedSquare2 (4 * B) \ E := by
    intro p hp
    refine ⟨hOpenB_sub_Sq4B (hDiskB_sub (Or.inr hp)), ?_⟩
    dsimp only [E]
    rw [hEdges]
    exact hp.1

  let p_far : ℝ × ℝ := (4 * B, 4 * B)
  have hp_far_not_open : p_far ∉ openSq B := by
    intro hmem
    have h1 : |4 * B| < B := hmem.1
    linarith [le_abs_self (4 * B)]

  have hw_far₂ : wRay P₂ p_far = 0 := by
    by_contra hw
    have hp_not_E : p_far ∉ polyEdgeSet2D P₂ := fun he =>
      hp_far_not_open (hDisk₂_sub (Or.inl he))
    exact hp_far_not_open (hDisk₂_sub (Or.inr ⟨hp_not_E, hw⟩))

  have hw_farB : wRay P_bdry p_far = 0 := by
    by_contra hw
    have hp_not_EB : p_far ∉ polyEdgeSet2D P_bdry := fun he =>
      hp_far_not_open (hDiskB_sub (Or.inl he))
    exact hp_far_not_open (hDiskB_sub (Or.inr ⟨hp_not_EB, hw⟩))

  let S_fwd : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (B⁻¹ : ℝ) • LinearMap.id
  let S_inv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := B • LinearMap.id
  have hS_left : ∀ p : ℝ × ℝ, S_inv (S_fwd p) = p := by
    intro p
    change B • (B⁻¹ • p) = p
    rw [smul_smul, mul_inv_cancel₀ hB_ne, one_smul]
  have hS_right : ∀ u : ℝ × ℝ, S_fwd (S_inv u) = u := by
    intro u
    change B⁻¹ • (B • u) = u
    rw [smul_smul, inv_mul_cancel₀ hB_ne, one_smul]
  have hS_inj : Function.Injective S_fwd := Function.LeftInverse.injective hS_left
  have hS_inv_cont : Continuous S_inv := continuous_const.smul continuous_id

  have hSeg_fwd : ∀ a b : ℝ × ℝ,
      S_fwd '' segment ℝ a b = segment ℝ (S_fwd a) (S_fwd b) := by
    intro a b
    rw [← convexHull_pair, ← convexHull_pair]
    simpa [Set.image_pair] using LinearMap.image_convexHull S_fwd ({a, b} : Set (ℝ × ℝ))

  let P₂_sc : List (ℝ × ℝ) := P₂.map S_fwd
  have hLen_sc : P₂_sc.length = P₂.length := List.length_map _
  have hGet_sc : ∀ (k : ℕ) (hk_sc : k < P₂_sc.length) (hk : k < P₂.length),
      P₂_sc[k]'hk_sc = S_fwd (P₂[k]'hk) := fun k _ hk => by simp [P₂_sc]
  have hGetMod_sc : ∀ (k : ℕ) (hk_sc : k % P₂_sc.length < P₂_sc.length)
      (hk : k % P₂.length < P₂.length),
      P₂_sc[k % P₂_sc.length]'hk_sc = S_fwd (P₂[k % P₂.length]'hk) :=
    fun _ _ _ => by simp [P₂_sc]

  have hEdge_sc : polyEdgeSet2D P₂_sc = S_fwd '' E := by
    ext q
    simp only [polyEdgeSet2D, E, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, hq⟩
      have hi : i.val < P₂.length := hLen_sc ▸ i.isLt
      have hi1 : (i.val + 1) % P₂.length < P₂.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
      have hseg : segment ℝ (P₂_sc[i.val]'i.isLt)
          (P₂_sc[(i.val + 1) % P₂_sc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          S_fwd '' segment ℝ (P₂[i.val]'hi) (P₂[(i.val + 1) % P₂.length]'hi1) := by
        rw [hSeg_fwd, hGet_sc i.val i.isLt hi, hGetMod_sc (i.val + 1) _ hi1]
      rw [hseg] at hq
      rcases hq with ⟨p, hp, rfl⟩
      exact ⟨p, ⟨⟨i.val, hi⟩, hp⟩, rfl⟩
    · rintro ⟨p, ⟨i, hp⟩, rfl⟩
      have hi_sc : i.val < P₂_sc.length := hLen_sc.symm ▸ i.isLt
      have hi1 : (i.val + 1) % P₂.length < P₂.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      refine ⟨⟨i.val, hi_sc⟩, ?_⟩
      have hseg : segment ℝ (P₂_sc[i.val]'hi_sc)
          (P₂_sc[(i.val + 1) % P₂_sc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi_sc))) =
          S_fwd '' segment ℝ (P₂[i.val]'i.isLt) (P₂[(i.val + 1) % P₂.length]'hi1) := by
        rw [hSeg_fwd, hGet_sc i.val hi_sc i.isLt, hGetMod_sc (i.val + 1) _ hi1]
      rw [hseg]
      exact Set.mem_image_of_mem S_fwd hp

  have hSimp_sc : IsSimplePoly2D P₂_sc := by
    rcases hSimp₂ with ⟨hL3, hNeAdj, hIntAdj, hDisjNonAdj⟩
    refine ⟨by rw [hLen_sc]; exact hL3, ?_, ?_, ?_⟩
    · intro i
      have hi : i.val < P₂.length := hLen_sc ▸ i.isLt
      have hi1 : (i.val + 1) % P₂.length < P₂.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
      rw [hGet_sc i.val i.isLt hi, hGetMod_sc (i.val + 1) _ hi1]
      exact hS_inj.ne (hNeAdj ⟨i.val, hi⟩)
    · intro i
      have hi : i.val < P₂.length := hLen_sc ▸ i.isLt
      have hi1 : (i.val + 1) % P₂.length < P₂.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
      have hi2 : (i.val + 2) % P₂.length < P₂.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
      rw [hGet_sc i.val i.isLt hi, hGetMod_sc (i.val + 1) _ hi1, hGetMod_sc (i.val + 2) _ hi2,
          ← hSeg_fwd, ← hSeg_fwd, ← Set.image_inter hS_inj, ← Set.image_singleton]
      exact Set.image_mono (hIntAdj ⟨i.val, hi⟩)
    · intro i j hij hij1 hji1
      have hi : i.val < P₂.length := hLen_sc ▸ i.isLt
      have hj : j.val < P₂.length := hLen_sc ▸ j.isLt
      have hi1 : (i.val + 1) % P₂.length < P₂.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
      have hj1 : (j.val + 1) % P₂.length < P₂.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hj)
      have hmodi : (i.val + 1) % P₂_sc.length = (i.val + 1) % P₂.length :=
        congrArg (fun n => (i.val + 1) % n) hLen_sc
      have hmodj : (j.val + 1) % P₂_sc.length = (j.val + 1) % P₂.length :=
        congrArg (fun n => (j.val + 1) % n) hLen_sc
      rw [hGet_sc i.val i.isLt hi, hGetMod_sc (i.val + 1) _ hi1,
          hGet_sc j.val j.isLt hj, hGetMod_sc (j.val + 1) _ hj1,
          ← hSeg_fwd, ← hSeg_fwd, Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      have hDisj0 := hDisjNonAdj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij (hmodi ▸ hij1) (hmodj ▸ hji1)
      exact Set.disjoint_left.mp hDisj0 hx₁ (hS_inj hEq ▸ hx₂)

  have hInSq4 : ∀ q ∈ P₂_sc, |q.1| < 4 ∧ |q.2| < 4 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
    obtain ⟨hv1, hv2⟩ := hAllV_lt v (List.mem_append_left _ hv)
    have hBinv_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
    have hCoord : ∀ c : ℝ, |c| < B → |B⁻¹ * c| < 4 := by
      intro c hc
      rw [abs_mul, abs_of_pos hBinv_pos]
      have hlt1 : B⁻¹ * |c| < B⁻¹ * B := mul_lt_mul_of_pos_left hc hBinv_pos
      rw [inv_mul_cancel₀ hB_ne] at hlt1
      linarith
    exact ⟨hCoord v.1 hv1, hCoord v.2 hv2⟩

  have hEdgeSc_sub_Sq4 : polyEdgeSet2D P₂_sc ⊆ closedSquare2 4 := by
    intro q hq
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hq
    rcases hq with ⟨i, hqi⟩
    rw [← convexHull_pair] at hqi
    refine convexHull_min ?_ (hClosedSqConv 4 (by norm_num)) hqi
    rintro w (rfl | rfl)
    · obtain ⟨h1, h2⟩ := hInSq4 _ (List.getElem_mem _)
      exact ⟨le_of_lt h1, le_of_lt h2⟩
    · obtain ⟨h1, h2⟩ := hInSq4 _ (List.getElem_mem _)
      exact ⟨le_of_lt h1, le_of_lt h2⟩

  
  obtain ⟨Φ₂, Φ₂_inv, hPA₂, hImgS₂⟩ := hSchoen P₂_sc hSimp_sc hInSq4
  obtain ⟨hContΦ₂, hContΦ₂_inv, hMapsΦ₂, hMapsΦ₂_inv, hLeftΦ₂, hRightΦ₂, hBdryΦ₂, _, _⟩ := hPA₂
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 2}
  change Φ₂ '' polyEdgeSet2D P₂_sc = S₂ at hImgS₂

  let In₄ : Set (ℝ × ℝ) := openSq 2
  let Out₄ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ 2 < max (|p.1|) (|p.2|)}
  have hPre_In₄ : IsPreconnected In₄ := (hOpenSqConv 2 (by norm_num)).isPreconnected

  have hPre_Out₄ : IsPreconnected Out₄ := by
    let R_E : Set (ℝ × ℝ) := {p | 2 < p.1 ∧ p.1 ≤ 4 ∧ -4 ≤ p.2 ∧ p.2 ≤ 4}
    let R_N : Set (ℝ × ℝ) := {p | -4 ≤ p.1 ∧ p.1 ≤ 4 ∧ 2 < p.2 ∧ p.2 ≤ 4}
    let R_W : Set (ℝ × ℝ) := {p | -4 ≤ p.1 ∧ p.1 < -2 ∧ -4 ≤ p.2 ∧ p.2 ≤ 4}
    let R_S : Set (ℝ × ℝ) := {p | -4 ≤ p.1 ∧ p.1 ≤ 4 ∧ -4 ≤ p.2 ∧ p.2 < -2}
    have hLo : ∀ {a b lo u v : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → lo ≤ u → lo ≤ v →
        lo ≤ a * u + b * v := by
      intro a b lo u v ha hb hab hu hv
      calc lo = (a + b) * lo := by rw [hab, one_mul]
        _ = a * lo + b * lo := by ring
        _ ≤ a * u + b * v :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    have hHi : ∀ {a b hi u v : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → u ≤ hi → v ≤ hi →
        a * u + b * v ≤ hi := by
      intro a b hi u v ha hb hab hu hv
      calc a * u + b * v ≤ a * hi + b * hi :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
        _ = (a + b) * hi := by ring
        _ = hi := by rw [hab, one_mul]
    have hLtLo : ∀ {a b lo u v : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → lo < u → lo < v →
        lo < a * u + b * v := by
      intro a b lo u v ha hb hab hu hv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have h1 : a * lo < a * u := mul_lt_mul_of_pos_left hu ha_pos
        have h2 : b * lo ≤ b * v := mul_le_mul_of_nonneg_left (le_of_lt hv) hb
        have hsum : a * lo + b * lo = lo := by
          calc a * lo + b * lo = (a + b) * lo := by ring
            _ = lo := by rw [hab, one_mul]
        linarith
    have hLtHi : ∀ {a b hi u v : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → u < hi → v < hi →
        a * u + b * v < hi := by
      intro a b hi u v ha hb hab hu hv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have h1 : a * u < a * hi := mul_lt_mul_of_pos_left hu ha_pos
        have h2 : b * v ≤ b * hi := mul_le_mul_of_nonneg_left (le_of_lt hv) hb
        have hsum : a * hi + b * hi = hi := by
          calc a * hi + b * hi = (a + b) * hi := by ring
            _ = hi := by rw [hab, one_mul]
        linarith
    have hConvE : Convex ℝ R_E := fun x hx y hy a b ha hb hab =>
      ⟨hLtLo ha hb hab hx.1 hy.1, hHi ha hb hab hx.2.1 hy.2.1,
        hLo ha hb hab hx.2.2.1 hy.2.2.1, hHi ha hb hab hx.2.2.2 hy.2.2.2⟩
    have hConvN : Convex ℝ R_N := fun x hx y hy a b ha hb hab =>
      ⟨hLo ha hb hab hx.1 hy.1, hHi ha hb hab hx.2.1 hy.2.1,
        hLtLo ha hb hab hx.2.2.1 hy.2.2.1, hHi ha hb hab hx.2.2.2 hy.2.2.2⟩
    have hConvW : Convex ℝ R_W := fun x hx y hy a b ha hb hab =>
      ⟨hLo ha hb hab hx.1 hy.1, hLtHi ha hb hab hx.2.1 hy.2.1,
        hLo ha hb hab hx.2.2.1 hy.2.2.1, hHi ha hb hab hx.2.2.2 hy.2.2.2⟩
    have hConvS : Convex ℝ R_S := fun x hx y hy a b ha hb hab =>
      ⟨hLo ha hb hab hx.1 hy.1, hHi ha hb hab hx.2.1 hy.2.1,
        hLo ha hb hab hx.2.2.1 hy.2.2.1, hLtHi ha hb hab hx.2.2.2 hy.2.2.2⟩
    have hEN : IsPreconnected (R_E ∪ R_N) :=
      hConvE.isPreconnected.union ((4 : ℝ), (4 : ℝ))
        (by dsimp [R_E]; norm_num) (by dsimp [R_N]; norm_num) hConvN.isPreconnected
    have hENW : IsPreconnected ((R_E ∪ R_N) ∪ R_W) :=
      hEN.union ((-4 : ℝ), (4 : ℝ))
        (Or.inr (by dsimp [R_N]; norm_num)) (by dsimp [R_W]; norm_num) hConvW.isPreconnected
    have hENWS : IsPreconnected (((R_E ∪ R_N) ∪ R_W) ∪ R_S) :=
      hENW.union ((-4 : ℝ), (-4 : ℝ))
        (Or.inr (by dsimp [R_W]; norm_num)) (by dsimp [R_S]; norm_num) hConvS.isPreconnected
    have hOutEq : Out₄ = (((R_E ∪ R_N) ∪ R_W) ∪ R_S) := by
      ext p
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hmax⟩
        rcases abs_le.mp hp1 with ⟨h1lo, h1hi⟩
        rcases abs_le.mp hp2 with ⟨h2lo, h2hi⟩
        rcases lt_max_iff.mp hmax with h1gt | h2gt
        · rcases lt_abs.mp h1gt with h1p | h1n
          · exact Or.inl (Or.inl (Or.inl ⟨h1p, h1hi, h2lo, h2hi⟩))
          · exact Or.inl (Or.inr ⟨h1lo, by linarith, h2lo, h2hi⟩)
        · rcases lt_abs.mp h2gt with h2p | h2n
          · exact Or.inl (Or.inl (Or.inr ⟨h1lo, h1hi, h2p, h2hi⟩))
          · exact Or.inr ⟨h1lo, h1hi, h2lo, by linarith⟩
      · rintro (((hE | hN) | hW) | hS)
        · rcases hE with ⟨h1a, h1b, h2a, h2b⟩
          exact ⟨⟨abs_le.mpr ⟨by linarith, h1b⟩, abs_le.mpr ⟨h2a, h2b⟩⟩,
            lt_of_lt_of_le (lt_of_lt_of_le h1a (le_abs_self _)) (le_max_left _ _)⟩
        · rcases hN with ⟨h1a, h1b, h2a, h2b⟩
          exact ⟨⟨abs_le.mpr ⟨h1a, h1b⟩, abs_le.mpr ⟨by linarith, h2b⟩⟩,
            lt_of_lt_of_le (lt_of_lt_of_le h2a (le_abs_self _)) (le_max_right _ _)⟩
        · rcases hW with ⟨h1a, h1b, h2a, h2b⟩
          exact ⟨⟨abs_le.mpr ⟨h1a, by linarith⟩, abs_le.mpr ⟨h2a, h2b⟩⟩,
            lt_of_lt_of_le (lt_of_lt_of_le (show (2 : ℝ) < -p.1 by linarith) (neg_le_abs _))
              (le_max_left _ _)⟩
        · rcases hS with ⟨h1a, h1b, h2a, h2b⟩
          exact ⟨⟨abs_le.mpr ⟨h1a, h1b⟩, abs_le.mpr ⟨h2a, by linarith⟩⟩,
            lt_of_lt_of_le (lt_of_lt_of_le (show (2 : ℝ) < -p.2 by linarith) (neg_le_abs _))
              (le_max_right _ _)⟩
    rwa [hOutEq]

  have hIn₄_sub : In₄ ⊆ closedSquare2 4 := fun _ hp =>
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hOut₄_sub : Out₄ ⊆ closedSquare2 4 := fun _ hp => hp.1

  have hPart4 : closedSquare2 4 \ S₂ = In₄ ∪ Out₄ := by
    ext u
    constructor
    · rintro ⟨hu_sq, hu_notS⟩
      have hne2 : max (|u.1|) (|u.2|) ≠ 2 := fun heq => hu_notS ⟨hu_sq, heq⟩
      rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · exact Or.inl ⟨lt_of_le_of_lt (le_max_left _ _) hlt,
          lt_of_le_of_lt (le_max_right _ _) hlt⟩
      · exact Or.inr ⟨hu_sq, hgt⟩
    · rintro (hu_in | hu_out)
      · refine ⟨hIn₄_sub hu_in, fun ⟨_, heq⟩ => ?_⟩
        have hlt : max (|u.1|) (|u.2|) < 2 := max_lt hu_in.1 hu_in.2
        linarith
      · refine ⟨hu_out.1, fun ⟨_, heq⟩ => ?_⟩
        have hgt : 2 < max (|u.1|) (|u.2|) := hu_out.2
        linarith

  let ψ : ℝ × ℝ → ℝ × ℝ := fun u => S_inv (Φ₂_inv u)
  let ψ_inv : ℝ × ℝ → ℝ × ℝ := fun x => Φ₂ (S_fwd x)
  have hCont_ψ : ContinuousOn ψ (closedSquare2 4) :=
    hS_inv_cont.comp_continuousOn hContΦ₂_inv

  have hMaps_Sinv : ∀ z ∈ closedSquare2 4, S_inv z ∈ closedSquare2 (4 * B) := by
    intro z hz
    have hC : ∀ c : ℝ, |c| ≤ 4 → |B * c| ≤ 4 * B := by
      intro c hc
      rw [abs_mul, abs_of_pos hB_pos]
      have hle : B * |c| ≤ B * 4 := mul_le_mul_of_nonneg_left hc (le_of_lt hB_pos)
      linarith
    exact ⟨hC z.1 hz.1, hC z.2 hz.2⟩

  have hMaps_Sfwd : ∀ x ∈ closedSquare2 (4 * B), S_fwd x ∈ closedSquare2 4 := by
    intro x hx
    have hBinv_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
    have hC : ∀ c : ℝ, |c| ≤ 4 * B → |B⁻¹ * c| ≤ 4 := by
      intro c hc
      rw [abs_mul, abs_of_pos hBinv_pos]
      have hle : B⁻¹ * |c| ≤ B⁻¹ * (4 * B) := mul_le_mul_of_nonneg_left hc (le_of_lt hBinv_pos)
      have heq : B⁻¹ * (4 * B) = 4 := by field_simp [hB_ne]
      linarith
    exact ⟨hC x.1 hx.1, hC x.2 hx.2⟩

  have hMaps_ψ : ∀ u ∈ closedSquare2 4, ψ u ∈ closedSquare2 (4 * B) :=
    fun u hu => hMaps_Sinv _ (hMapsΦ₂_inv hu)
  have hMaps_ψinv : ∀ x ∈ closedSquare2 (4 * B), ψ_inv x ∈ closedSquare2 4 :=
    fun x hx => hMapsΦ₂ (hMaps_Sfwd x hx)

  have hLeft_ψ : ∀ u ∈ closedSquare2 4, ψ_inv (ψ u) = u := by
    intro u hu
    dsimp only [ψ, ψ_inv]
    rw [hS_right, hRightΦ₂ u hu]

  have hRight_ψ : ∀ x ∈ closedSquare2 (4 * B), ψ (ψ_inv x) = x := by
    intro x hx
    dsimp only [ψ, ψ_inv]
    rw [hLeftΦ₂ (S_fwd x) (hMaps_Sfwd x hx), hS_left]

  have hEdge_ψ : ∀ x ∈ closedSquare2 (4 * B), x ∈ E ↔ ψ_inv x ∈ S₂ := by
    intro x hx
    constructor
    · intro hxE
      have h1 : S_fwd x ∈ polyEdgeSet2D P₂_sc := by
        rw [hEdge_sc]
        exact Set.mem_image_of_mem S_fwd hxE
      rw [← hImgS₂]
      exact Set.mem_image_of_mem Φ₂ h1
    · intro hψS
      rw [← hImgS₂] at hψS
      rcases hψS with ⟨q, hq_sc, hΦq⟩
      have hq_sq : q ∈ closedSquare2 4 := hEdgeSc_sub_Sq4 hq_sc
      have hSx_sq : S_fwd x ∈ closedSquare2 4 := hMaps_Sfwd x hx
      have hq_eq : q = S_fwd x := by
        calc q = Φ₂_inv (Φ₂ q) := (hLeftΦ₂ q hq_sq).symm
          _ = Φ₂_inv (Φ₂ (S_fwd x)) := by rw [hΦq]
          _ = S_fwd x := hLeftΦ₂ (S_fwd x) hSx_sq
      rw [hq_eq, hEdge_sc] at hq_sc
      rcases hq_sc with ⟨x', hx'E, hSx'⟩
      rwa [← hS_inj hSx']

  let U_in : Set (ℝ × ℝ) := ψ '' In₄
  let U_out : Set (ℝ × ℝ) := ψ '' Out₄
  have hPre_Uin : IsPreconnected U_in := hPre_In₄.image ψ (hCont_ψ.mono hIn₄_sub)
  have hPre_Uout : IsPreconnected U_out := hPre_Out₄.image ψ (hCont_ψ.mono hOut₄_sub)

  have hPartB : closedSquare2 (4 * B) \ E = U_in ∪ U_out := by
    ext x
    constructor
    · rintro ⟨hx_sq, hx_notE⟩
      have hu_sq : ψ_inv x ∈ closedSquare2 4 := hMaps_ψinv x hx_sq
      have hu_notS : ψ_inv x ∉ S₂ := fun hS => hx_notE ((hEdge_ψ x hx_sq).mpr hS)
      have hu_union : ψ_inv x ∈ In₄ ∪ Out₄ := by
        rw [← hPart4]
        exact ⟨hu_sq, hu_notS⟩
      rcases hu_union with hu_in | hu_out
      · exact Or.inl ⟨ψ_inv x, hu_in, hRight_ψ x hx_sq⟩
      · exact Or.inr ⟨ψ_inv x, hu_out, hRight_ψ x hx_sq⟩
    · rintro (⟨u, hu_in, rfl⟩ | ⟨u, hu_out, rfl⟩)
      · have hu_sq : u ∈ closedSquare2 4 := hIn₄_sub hu_in
        have hψ_sq : ψ u ∈ closedSquare2 (4 * B) := hMaps_ψ u hu_sq
        refine ⟨hψ_sq, fun hE => ?_⟩
        have hu_S : u ∈ S₂ := by
          have := (hEdge_ψ (ψ u) hψ_sq).mp hE
          rwa [hLeft_ψ u hu_sq] at this
        have hlt : max (|u.1|) (|u.2|) < 2 := max_lt hu_in.1 hu_in.2
        linarith [hu_S.2]
      · have hu_sq : u ∈ closedSquare2 4 := hOut₄_sub hu_out
        have hψ_sq : ψ u ∈ closedSquare2 (4 * B) := hMaps_ψ u hu_sq
        refine ⟨hψ_sq, fun hE => ?_⟩
        have hu_S : u ∈ S₂ := by
          have := (hEdge_ψ (ψ u) hψ_sq).mp hE
          rwa [hLeft_ψ u hu_sq] at this
        have hgt : 2 < max (|u.1|) (|u.2|) := hu_out.2
        linarith [hu_S.2]

  have hDisj_Uin_E : Disjoint U_in E := by
    rw [Set.disjoint_left]
    intro x hx_in
    have hx_diff : x ∈ closedSquare2 (4 * B) \ E := by
      rw [hPartB]; exact Or.inl hx_in
    exact hx_diff.2

  have hDisj_Uout_E : Disjoint U_out E := by
    rw [Set.disjoint_left]
    intro x hx_out
    have hx_diff : x ∈ closedSquare2 (4 * B) \ E := by
      rw [hPartB]; exact Or.inr hx_out
    exact hx_diff.2

  have hp_far_out : p_far ∈ U_out := by
    let u₄ : ℝ × ℝ := (4, 4)
    have hu₄_sq : u₄ ∈ closedSquare2 4 := ⟨by dsimp [u₄]; norm_num, by dsimp [u₄]; norm_num⟩
    have hu₄_max : max (|u₄.1|) (|u₄.2|) = 4 := by dsimp [u₄]; norm_num
    have hu₄_out : u₄ ∈ Out₄ := ⟨hu₄_sq, by rw [hu₄_max]; norm_num⟩
    have hΦ_u₄ : Φ₂ u₄ = u₄ := hBdryΦ₂ u₄ hu₄_sq hu₄_max
    have hΦinv_u₄ : Φ₂_inv u₄ = u₄ := by
      calc Φ₂_inv u₄ = Φ₂_inv (Φ₂ u₄) := by rw [hΦ_u₄]
        _ = u₄ := hLeftΦ₂ u₄ hu₄_sq
    refine ⟨u₄, hu₄_out, ?_⟩
    dsimp only [ψ, p_far]
    rw [hΦinv_u₄]
    change B • ((4 : ℝ), (4 : ℝ)) = (4 * B, 4 * B)
    ext <;> simp <;> ring

  have hPinInt : ∀ (Q : List (ℝ × ℝ)),
      3 ≤ Q.length →
      polyEdgeSet2D Q = E →
      (jordanInt2D Q).Nonempty →
      jordanInt2D Q ⊆ closedSquare2 (4 * B) \ E →
      wRay Q p_far = 0 →
      jordanInt2D Q = U_in := by
    intro Q hL3 hQE hNeQ hSubQ hw_far
    have hDisjOut : Disjoint U_out (polyEdgeSet2D Q) := hQE.symm ▸ hDisj_Uout_E
    have hDisjIn : Disjoint U_in (polyEdgeSet2D Q) := hQE.symm ▸ hDisj_Uin_E
    have hw_out_zero : ∀ x ∈ U_out, wRay Q x = 0 := by
      intro x hx
      rw [hWind.2.2.1 Q hL3 U_out hPre_Uout hDisjOut x hx p_far hp_far_out]
      exact hw_far
    have hSub_in : jordanInt2D Q ⊆ U_in := by
      intro x hx
      have hx_union : x ∈ U_in ∪ U_out := hPartB ▸ hSubQ hx
      rcases hx_union with hx_in | hx_out
      · exact hx_in
      · exact absurd (hw_out_zero x hx_out) hx.2
    refine Set.Subset.antisymm hSub_in ?_
    obtain ⟨x₀, hx₀⟩ := hNeQ
    have hx₀_in : x₀ ∈ U_in := hSub_in hx₀
    intro x hx
    refine ⟨Set.disjoint_left.mp hDisjIn hx, ?_⟩
    rw [hWind.2.2.1 Q hL3 U_in hPre_Uin hDisjIn x hx x₀ hx₀_in]
    exact hx₀.2

  have hInt₂_eq : jordanInt2D P₂ = U_in :=
    hPinInt P₂ hSimp₂.1 rfl hNe₂ hIntSub₂ hw_far₂
  have hIntB_eq : jordanInt2D P_bdry = U_in :=
    hPinInt P_bdry hSimpB.1 hEdges.symm hNeB hIntSubB hw_farB
  have hDisk₂_cap : jordanDisk2D P₂ = D_cap_2D := by
    rw [← hDiskB]
    unfold jordanDisk2D
    rw [hEdges, hInt₂_eq, hIntB_eq]

  
  obtain ⟨σ₂, centStart, intDom, intTgt, idxTris, φ, φ_inv,
      _, _, _, _, _, _, hConfDom, _, _, _, _, _, hCovDom, _, _, _, _, _,
      hContPhi, _, hMapsPhi, hMapsPhiInv, hLeftPhi, hRightPhi, hBaryPhi, hEdgePhi⟩ :=
    hPaired P₁ P₂ hSimp₁ hSimp₂ hLen hwRay₁

  let domTris_2d : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    idxTris.map (evalIdxTri2D intDom P₁)

  have hBaryHull : ∀ d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      triHull2D d ⊆ {p : ℝ × ℝ | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        p = α • d.1 + β • d.2.1 + γ • d.2.2} := by
    intro d
    let S_bary : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ α β γ : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      p = α • d.1 + β • d.2.1 + γ • d.2.2}
    have hConvBary : Convex ℝ S_bary := by
      rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩
        y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩ a b ha hb hab
      refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
        add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂),
        add_nonneg (mul_nonneg ha hβ₁) (mul_nonneg hb hβ₂),
        add_nonneg (mul_nonneg ha hγ₁) (mul_nonneg hb hγ₂), ?_, ?_⟩
      · calc (a * α₁ + b * α₂) + (a * β₁ + b * β₂) + (a * γ₁ + b * γ₂)
            = a * (α₁ + β₁ + γ₁) + b * (α₂ + β₂ + γ₂) := by ring
          _ = a * 1 + b * 1 := by rw [hs₁, hs₂]
          _ = 1 := by linarith
      · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] <;> ring
    refine convexHull_min ?_ hConvBary
    rintro p (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩

  refine ⟨domTris_2d, φ, hConfDom, hCovDom.trans hDisk₁, hDisk₁ ▸ hContPhi, ?_, ?_, ?_⟩
  · 
    change Set.BijOn φ (closedSquare2 1) D_cap_2D
    rw [← hDisk₁, ← hDisk₂_cap]
    refine ⟨hMapsPhi, ?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      calc p₁ = φ_inv (φ p₁) := (hLeftPhi p₁ hp₁).symm
        _ = φ_inv (φ p₂) := by rw [hEq]
        _ = p₂ := hLeftPhi p₂ hp₂
    · intro q hq
      exact ⟨φ_inv q, hMapsPhiInv hq, hRightPhi q hq⟩
  · 
    intro d hd
    rcases List.mem_map.mp hd with ⟨t, ht, rfl⟩
    let d₀ := evalIdxTri2D intDom P₁ t
    let u₀ := evalIdxTri2D intTgt P₂ t
    have hD_pos : 0 < det2D (d₀.2.1 - d₀.1) (d₀.2.2 - d₀.1) := hConfDom.2.1 d₀ hd
    let D := det2D (d₀.2.1 - d₀.1) (d₀.2.2 - d₀.1)
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let v₁ := d₀.2.1 - d₀.1
    let v₂ := d₀.2.2 - d₀.1
    let w₁ := u₀.2.1 - u₀.1
    let w₂ := u₀.2.2 - u₀.1
    let m00 := (w₁.1 * v₂.2 - w₂.1 * v₁.2) / D
    let m01 := (-w₁.1 * v₂.1 + w₂.1 * v₁.1) / D
    let m10 := (w₁.2 * v₂.2 - w₂.2 * v₁.2) / D
    let m11 := (-w₁.2 * v₂.1 + w₂.2 * v₁.1) / D
    let b0 := u₀.1.1 - m00 * d₀.1.1 - m01 * d₀.1.2
    let b1 := u₀.1.2 - m10 * d₀.1.1 - m11 * d₀.1.2
    let B_aff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := pcr_mkAff2D m00 m01 m10 m11 b0 b1
    have hLv1_0 : m00 * v₁.1 + m01 * v₁.2 = w₁.1 := by
      dsimp only [m00, m01]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD_ne]
      dsimp only [D, v₁, v₂, det2D]
      ring
    have hLv2_0 : m00 * v₂.1 + m01 * v₂.2 = w₂.1 := by
      dsimp only [m00, m01]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD_ne]
      dsimp only [D, v₁, v₂, det2D]
      ring
    have hLv1_1 : m10 * v₁.1 + m11 * v₁.2 = w₁.2 := by
      dsimp only [m10, m11]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD_ne]
      dsimp only [D, v₁, v₂, det2D]
      ring
    have hLv2_1 : m10 * v₂.1 + m11 * v₂.2 = w₂.2 := by
      dsimp only [m10, m11]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD_ne]
      dsimp only [D, v₁, v₂, det2D]
      ring
    refine ⟨B_aff, ?_⟩
    intro p hp
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hBaryHull d₀ hp
    rw [hBaryPhi t ht α β γ hα hβ hγ hsum]
    have hB_eval : ∀ q : ℝ × ℝ, B_aff q = (m00 * q.1 + m01 * q.2 + b0, m10 * q.1 + m11 * q.2 + b1) := by
      intro q
      simp [B_aff, pcr_mkAff2D, pcr_mkLin2D]
    rw [hB_eval]
    have hα_eq : α = 1 - β - γ := by linarith
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
      calc α * u₀.1.1 + β * u₀.2.1.1 + γ * u₀.2.2.1
          = (1 - β - γ) * u₀.1.1 + β * u₀.2.1.1 + γ * u₀.2.2.1 := by rw [hα_eq]
        _ = u₀.1.1 + β * w₁.1 + γ * w₂.1 := by dsimp only [w₁, w₂, Prod.fst_sub]; ring
        _ = u₀.1.1 + β * (m00 * v₁.1 + m01 * v₁.2) + γ * (m00 * v₂.1 + m01 * v₂.2) := by
            rw [← hLv1_0, ← hLv2_0]
        _ = m00 * ((1 - β - γ) * d₀.1.1 + β * d₀.2.1.1 + γ * d₀.2.2.1) +
            m01 * ((1 - β - γ) * d₀.1.2 + β * d₀.2.1.2 + γ * d₀.2.2.2) + b0 := by
            dsimp only [b0, v₁, v₂, Prod.fst_sub, Prod.snd_sub]; ring
        _ = m00 * (α * d₀.1.1 + β * d₀.2.1.1 + γ * d₀.2.2.1) +
            m01 * (α * d₀.1.2 + β * d₀.2.1.2 + γ * d₀.2.2.2) + b0 := by rw [← hα_eq]
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
      calc α * u₀.1.2 + β * u₀.2.1.2 + γ * u₀.2.2.2
          = (1 - β - γ) * u₀.1.2 + β * u₀.2.1.2 + γ * u₀.2.2.2 := by rw [hα_eq]
        _ = u₀.1.2 + β * w₁.2 + γ * w₂.2 := by dsimp only [w₁, w₂, Prod.snd_sub]; ring
        _ = u₀.1.2 + β * (m10 * v₁.1 + m11 * v₁.2) + γ * (m10 * v₂.1 + m11 * v₂.2) := by
            rw [← hLv1_1, ← hLv2_1]
        _ = m10 * ((1 - β - γ) * d₀.1.1 + β * d₀.2.1.1 + γ * d₀.2.2.1) +
            m11 * ((1 - β - γ) * d₀.1.2 + β * d₀.2.1.2 + γ * d₀.2.2.2) + b1 := by
            dsimp only [b1, v₁, v₂, Prod.fst_sub, Prod.snd_sub]; ring
        _ = m10 * (α * d₀.1.1 + β * d₀.2.1.1 + γ * d₀.2.2.1) +
            m11 * (α * d₀.1.2 + β * d₀.2.1.2 + γ * d₀.2.2.2) + b1 := by rw [← hα_eq]
  · 
    intro k hk₂ hkn₂ α hα
    dsimp only
    rw [hEdgePhi k α hα, List.getD_eq_getElem P₂ (0, 0) hk₂, List.getD_eq_getElem P₂ (0, 0) hkn₂]


theorem sign_definite_hemisphere_pasting_triangulation (hCubeTri : ∀ (planes : List (R3 × ℝ)),
      ∃ tris : List (R3 × R3 × R3),
        IsConformingTriList tris ∧
        surfCarrier tris = plCubeBdry 1 ∧
        (∀ d ∈ tris, ∃ k : Fin 3, ∃ σ : ℝ,
          (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ) ∧
        (∀ d ∈ tris, ∀ p ∈ planes,
          (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x)))
    (domTris_eq : List (R3 × R3 × R3))
    (f_eq F_pyr f : R3 → R3)
    (domTris_2d P_cap : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (φ : ℝ × ℝ → ℝ × ℝ) (L_cap : ℝ × ℝ → R3)
    (hConfEq : IsConformingTriList domTris_eq)
    (hCarEq : surfCarrier domTris_eq = plCubeBdry 1)
    (hAffEq : ∀ d ∈ domTris_eq, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f_eq A (surfTriHull d))
    (hPA_pyr : IsPiecewiseAffineMapOn (closedCube3 1) F_pyr)
    (hMapsPyr : ∀ x ∈ plCubeUpper, projXY (F_pyr x) ∈ closedSquare2 1)
    (hDetDom2D : ∀ d ∈ domTris_2d, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1))
    (hCovDom2D : (⋃ d ∈ domTris_2d, triHull2D d) = closedSquare2 1)
    (hAffPhi : ∀ d ∈ domTris_2d, ∃ B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn φ B (triHull2D d))
    (hMapsPhi : ∀ p ∈ closedSquare2 1, φ p ∈ ⋃ t ∈ P_cap, triHull2D t)
    (hDetCap : ∀ t ∈ P_cap, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1))
    (hAffCap : ∀ t ∈ P_cap, ∃ C : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn L_cap C (triHull2D t))
    (hEqLow : Set.EqOn f f_eq plCubeLower)
    (hEqUp : Set.EqOn f (fun x => L_cap (φ (projXY (F_pyr x)))) plCubeUpper) :
    ∃ domTris : List (R3 × R3 × R3),
      IsConformingTriList domTris ∧
      surfCarrier domTris = plCubeBdry 1 ∧
      (∀ Δ ∈ domTris, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (surfTriHull Δ)) :=
by
  classical
  
  have hFin3 : ∀ (P : Fin 3 → Prop), P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hAddApp : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have hSubApp : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
  have hSmulApp : ∀ (c : ℝ) (a : R3) (i : Fin 3), (c • a) i = c * a i := fun _ _ _ => rfl
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hInnerVert : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    rw [hInnerEq]
    dsimp only [eVertical]
    rw [hMk0, hMk1, hMk2]
    ring
  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {C : Set E},
      Convex ℝ C → ∀ {u₁ u₂ u₃ : E}, u₁ ∈ C → u₂ ∈ C → u₃ ∈ C →
      ∀ (μ₁ μ₂ μ₃ : ℝ), 0 ≤ μ₁ → 0 ≤ μ₂ → 0 ≤ μ₃ → μ₁ + μ₂ + μ₃ = 1 →
      μ₁ • u₁ + μ₂ • u₂ + μ₃ • u₃ ∈ C := by
    intro E _ _ C hC u₁ u₂ u₃ hu₁ hu₂ hu₃ μ₁ μ₂ μ₃ hμ₁ hμ₂ hμ₃ hsum
    by_cases h12 : μ₁ + μ₂ = 0
    · have hz₁ : μ₁ = 0 := by linarith
      have hz₂ : μ₂ = 0 := by linarith
      have h1₃ : μ₃ = 1 := by linarith
      rw [hz₁, hz₂, h1₃, zero_smul, zero_smul, one_smul, add_zero, zero_add]
      exact hu₃
    · let s : ℝ := μ₁ + μ₂
      have hs_nn : 0 ≤ s := by dsimp only [s]; linarith
      have hs_ne : s ≠ 0 := h12
      have hw : (μ₁ / s) • u₁ + (μ₂ / s) • u₂ ∈ C :=
        hC hu₁ hu₂ (div_nonneg hμ₁ hs_nn) (div_nonneg hμ₂ hs_nn)
          (by rw [← add_div]; exact div_self hs_ne)
      have hcomb : s • ((μ₁ / s) • u₁ + (μ₂ / s) • u₂) + μ₃ • u₃ ∈ C :=
        hC hw hu₃ hs_nn hμ₃ (by dsimp only [s]; linarith)
      have heq : s • ((μ₁ / s) • u₁ + (μ₂ / s) • u₂) + μ₃ • u₃ =
          μ₁ • u₁ + μ₂ • u₂ + μ₃ • u₃ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne]
      rwa [heq] at hcomb
  let triBarycenter : R3 × R3 × R3 → R3 :=
    fun Δ => (1 / 3 : ℝ) • Δ.1 + (1 / 3 : ℝ) • Δ.2.1 + (1 / 3 : ℝ) • Δ.2.2
  have hBaryMemHull : ∀ Δ : R3 × R3 × R3, triBarycenter Δ ∈ surfTriHull Δ := by
    intro Δ
    exact hConv3 (convex_convexHull ℝ (surfTriVerts Δ))
      (subset_convexHull ℝ (surfTriVerts Δ) (Or.inl rfl))
      (subset_convexHull ℝ (surfTriVerts Δ) (Or.inr (Or.inl rfl)))
      (subset_convexHull ℝ (surfTriVerts Δ) (Or.inr (Or.inr rfl)))
      (1 / 3 : ℝ) (1 / 3 : ℝ) (1 / 3 : ℝ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBarySelect : ∀ (Δ : R3 × R3 × R3) (H : PolyCell3),
      triBarycenter Δ ∈ polyCellSet H →
      (∀ p ∈ H, (∀ x ∈ surfTriHull Δ, inner ℝ p.1 x ≤ p.2) ∨
                (∀ x ∈ surfTriHull Δ, p.2 ≤ inner ℝ p.1 x)) →
      surfTriHull Δ ⊆ polyCellSet H := by
    intro Δ H hb hSign x hx p hp
    rcases hSign p hp with hLe | hGe
    · exact hLe x hx
    · have hv₁ : p.2 ≤ inner ℝ p.1 Δ.1 :=
        hGe Δ.1 (subset_convexHull ℝ (surfTriVerts Δ) (Or.inl rfl))
      have hv₂ : p.2 ≤ inner ℝ p.1 Δ.2.1 :=
        hGe Δ.2.1 (subset_convexHull ℝ (surfTriVerts Δ) (Or.inr (Or.inl rfl)))
      have hv₃ : p.2 ≤ inner ℝ p.1 Δ.2.2 :=
        hGe Δ.2.2 (subset_convexHull ℝ (surfTriVerts Δ) (Or.inr (Or.inr rfl)))
      have hb_p : inner ℝ p.1 (triBarycenter Δ) ≤ p.2 := hb p hp
      dsimp only [triBarycenter] at hb_p
      rw [inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right] at hb_p
      have hSubV : surfTriVerts Δ ⊆ polyCellSet [p] := by
        intro v hv q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        rcases hv with rfl | rfl | rfl <;> linarith
      exact convexHull_min hSubV (hConvCell [p]) hx p List.mem_cons_self

  
  have hEqTriFace : ∀ d ∈ domTris_eq, ∃ k : Fin 3, ∃ σ : ℝ,
      (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ := by
    intro d hd
    have hHullSub : surfTriHull d ⊆ plCubeBdry 1 := by
      intro y hy
      rw [← hCarEq]
      exact Set.mem_biUnion hd hy
    have hv1_cube : d.1 ∈ closedCube3 1 :=
      (hHullSub (subset_convexHull ℝ (surfTriVerts d) (Or.inl rfl))).1
    have hv2_cube : d.2.1 ∈ closedCube3 1 :=
      (hHullSub (subset_convexHull ℝ (surfTriVerts d) (Or.inr (Or.inl rfl)))).1
    have hv3_cube : d.2.2 ∈ closedCube3 1 :=
      (hHullSub (subset_convexHull ℝ (surfTriVerts d) (Or.inr (Or.inr rfl)))).1
    have hb_bdry : triBarycenter d ∈ plCubeBdry 1 := hHullSub (hBaryMemHull d)
    have hb_not_open : ¬ (∀ i : Fin 3, |triBarycenter d i| < 1) := hb_bdry.2
    obtain ⟨k, hk_not_lt⟩ := not_forall.mp hb_not_open
    have hk_ge : 1 ≤ |triBarycenter d k| := not_lt.mp hk_not_lt
    have hb_coord : triBarycenter d k =
        (1 / 3 : ℝ) * d.1 k + (1 / 3 : ℝ) * d.2.1 k + (1 / 3 : ℝ) * d.2.2 k := by
      dsimp only [triBarycenter]
      rw [hAddApp, hAddApp, hSmulApp, hSmulApp, hSmulApp]
    rcases abs_le.mp (hv1_cube k) with ⟨h1_lo, h1_hi⟩
    rcases abs_le.mp (hv2_cube k) with ⟨h2_lo, h2_hi⟩
    rcases abs_le.mp (hv3_cube k) with ⟨h3_lo, h3_hi⟩
    rcases le_abs.mp hk_ge with hk_pos | hk_neg
    · refine ⟨k, 1, Or.inl rfl, ?_⟩
      rintro v (rfl | rfl | rfl)
      · exact ⟨hv1_cube, by linarith⟩
      · exact ⟨hv2_cube, by linarith⟩
      · exact ⟨hv3_cube, by linarith⟩
    · refine ⟨k, -1, Or.inr rfl, ?_⟩
      rintro v (rfl | rfl | rfl)
      · exact ⟨hv1_cube, by linarith⟩
      · exact ⟨hv2_cube, by linarith⟩
      · exact ⟨hv3_cube, by linarith⟩

  have hEqDetNe : ∀ d ∈ domTris_eq, det3Vec d.1 d.2.1 d.2.2 ≠ 0 := by
    intro d hd hDet0
    obtain ⟨k, σ, hσ, hFV⟩ := hEqTriFace d hd
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    let a : R3 := d.2.1 - d.1
    let b : R3 := d.2.2 - d.1
    have ha_app : ∀ i : Fin 3, a i = d.2.1 i - d.1 i := fun _ => rfl
    have hb_app : ∀ i : Fin 3, b i = d.2.2 i - d.1 i := fun _ => rfl
    have hPropFromK : ∀ k₀ : Fin 3,
        (∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k₀ = σ) →
        ∀ i j : Fin 3, a i * b j = a j * b i := by
      refine hFin3 (fun k₀ => (∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k₀ = σ) →
        ∀ i j : Fin 3, a i * b j = a j * b i) ?_ ?_ ?_
      · intro hFV0
        have hu0 : d.1 0 = σ := (hFV0 d.1 (Or.inl rfl)).2
        have hv0 : d.2.1 0 = σ := (hFV0 d.2.1 (Or.inr (Or.inl rfl))).2
        have hw0 : d.2.2 0 = σ := (hFV0 d.2.2 (Or.inr (Or.inr rfl))).2
        have hFactor : det3Vec d.1 d.2.1 d.2.2 = σ * (a 1 * b 2 - a 2 * b 1) := by
          unfold det3Vec
          rw [ha_app 1, ha_app 2, hb_app 1, hb_app 2, hu0, hv0, hw0]
          ring
        have hCross0 : a 1 * b 2 - a 2 * b 1 = 0 :=
          (mul_eq_zero.mp (hFactor.symm.trans hDet0)).resolve_left hσ_ne
        have ha0 : a 0 = 0 := by rw [ha_app 0, hu0, hv0, sub_self]
        have hb0 : b 0 = 0 := by rw [hb_app 0, hu0, hw0, sub_self]
        refine hFin3 (fun i => ∀ j : Fin 3, a i * b j = a j * b i) ?_ ?_ ?_
        · exact hFin3 _ (by linarith) (by simp [ha0, hb0]) (by simp [ha0, hb0])
        · exact hFin3 _ (by simp [ha0, hb0]) (by linarith) (by linarith)
        · exact hFin3 _ (by simp [ha0, hb0]) (by linarith) (by linarith)
      · intro hFV1
        have hu1 : d.1 1 = σ := (hFV1 d.1 (Or.inl rfl)).2
        have hv1 : d.2.1 1 = σ := (hFV1 d.2.1 (Or.inr (Or.inl rfl))).2
        have hw1 : d.2.2 1 = σ := (hFV1 d.2.2 (Or.inr (Or.inr rfl))).2
        have hFactor : det3Vec d.1 d.2.1 d.2.2 = (-σ) * (a 0 * b 2 - a 2 * b 0) := by
          unfold det3Vec
          rw [ha_app 0, ha_app 2, hb_app 0, hb_app 2, hu1, hv1, hw1]
          ring
        have hCross1 : a 0 * b 2 - a 2 * b 0 = 0 :=
          (mul_eq_zero.mp (hFactor.symm.trans hDet0)).resolve_left (neg_ne_zero.mpr hσ_ne)
        have ha1 : a 1 = 0 := by rw [ha_app 1, hu1, hv1, sub_self]
        have hb1 : b 1 = 0 := by rw [hb_app 1, hu1, hw1, sub_self]
        refine hFin3 (fun i => ∀ j : Fin 3, a i * b j = a j * b i) ?_ ?_ ?_
        · exact hFin3 _ (by linarith) (by simp [ha1, hb1]) (by linarith)
        · exact hFin3 _ (by simp [ha1, hb1]) (by linarith) (by simp [ha1, hb1])
        · exact hFin3 _ (by linarith) (by simp [ha1, hb1]) (by linarith)
      · intro hFV2
        have hu2 : d.1 2 = σ := (hFV2 d.1 (Or.inl rfl)).2
        have hv2 : d.2.1 2 = σ := (hFV2 d.2.1 (Or.inr (Or.inl rfl))).2
        have hw2 : d.2.2 2 = σ := (hFV2 d.2.2 (Or.inr (Or.inr rfl))).2
        have hFactor : det3Vec d.1 d.2.1 d.2.2 = σ * (a 0 * b 1 - a 1 * b 0) := by
          unfold det3Vec
          rw [ha_app 0, ha_app 1, hb_app 0, hb_app 1, hu2, hv2, hw2]
          ring
        have hCross2 : a 0 * b 1 - a 1 * b 0 = 0 :=
          (mul_eq_zero.mp (hFactor.symm.trans hDet0)).resolve_left hσ_ne
        have ha2 : a 2 = 0 := by rw [ha_app 2, hu2, hv2, sub_self]
        have hb2 : b 2 = 0 := by rw [hb_app 2, hu2, hw2, sub_self]
        refine hFin3 (fun i => ∀ j : Fin 3, a i * b j = a j * b i) ?_ ?_ ?_
        · exact hFin3 _ (by linarith) (by linarith) (by simp [ha2, hb2])
        · exact hFin3 _ (by linarith) (by linarith) (by simp [ha2, hb2])
        · exact hFin3 _ (by simp [ha2, hb2]) (by simp [ha2, hb2]) (by linarith)
    have hProp : ∀ i j : Fin 3, a i * b j = a j * b i := hPropFromK k hFV
    apply hConfEq.2.1 d hd
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases ha_all0 : ∀ i : Fin 3, a i = 0
    · refine ⟨d.1, b, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · refine ⟨0, ?_⟩
        rw [zero_smul, zero_vadd]
        ext i
        have hi := ha_all0 i
        rw [ha_app i] at hi
        linarith
      · refine ⟨1, ?_⟩
        rw [one_smul, vadd_eq_add]
        dsimp only [b]
        abel
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp ha_all0
      refine ⟨d.1, a, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · refine ⟨1, ?_⟩
        rw [one_smul, vadd_eq_add]
        dsimp only [a]
        abel
      · refine ⟨b i₀ / a i₀, ?_⟩
        rw [vadd_eq_add]
        ext j
        change d.2.2 j = (b i₀ / a i₀) * a j + d.1 j
        have hrel : (b i₀ / a i₀) * a j = b j := by
          rw [div_mul_eq_mul_div, mul_comm (b i₀) (a j), ← hProp i₀ j, mul_div_cancel_left₀ _ hi₀]
        rw [hrel, hb_app j]
        ring

  let coneCell : R3 × R3 × R3 → PolyCell3 := fun d =>
    let D := det3Vec d.1 d.2.1 d.2.2
    [((-D) • crossR3 d.2.1 d.2.2, 0),
     ((-D) • crossR3 d.2.2 d.1, 0),
     ((-D) • crossR3 d.1 d.2.1, 0)]
  have hInnerCross : ∀ u v x : R3, inner ℝ (crossR3 u v) x = det3Vec x u v := by
    intro u v x
    rw [hInnerEq]
    unfold crossR3 det3Vec
    rw [hMk0, hMk1, hMk2]
    ring
  have hConeCellIff : ∀ d ∈ domTris_eq, ∀ x ∈ plCubeBdry 1,
      x ∈ polyCellSet (coneCell d) ↔ x ∈ surfTriHull d := by
    intro d hd x hx
    let D : ℝ := det3Vec d.1 d.2.1 d.2.2
    have hD : D ≠ 0 := hEqDetNe d hd
    have hD2_pos : 0 < D * D := mul_self_pos.mpr hD
    have hD2_nn : 0 ≤ D * D := le_of_lt hD2_pos
    constructor
    · intro hx_cone
      let n₁ : R3 := crossR3 d.2.1 d.2.2
      let n₂ : R3 := crossR3 d.2.2 d.1
      let n₃ : R3 := crossR3 d.1 d.2.1
      let c₁ : ℝ := inner ℝ n₁ x / D
      let c₂ : ℝ := inner ℝ n₂ x / D
      let c₃ : ℝ := inner ℝ n₃ x / D
      have hp₁ : (-D) * inner ℝ n₁ x ≤ 0 := by
        simpa only [real_inner_smul_left] using
          hx_cone ((-D) • n₁, 0) List.mem_cons_self
      have hp₂ : (-D) * inner ℝ n₂ x ≤ 0 := by
        simpa only [real_inner_smul_left] using
          hx_cone ((-D) • n₂, 0) (List.Mem.tail _ List.mem_cons_self)
      have hp₃ : (-D) * inner ℝ n₃ x ≤ 0 := by
        simpa only [real_inner_smul_left] using
          hx_cone ((-D) • n₃, 0) (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      have hc₁ : 0 ≤ c₁ := by
        have hrew : c₁ = (D * inner ℝ n₁ x) / (D * D) := by dsimp only [c₁]; field_simp [hD]
        rw [hrew]; exact div_nonneg (by linarith) hD2_nn
      have hc₂ : 0 ≤ c₂ := by
        have hrew : c₂ = (D * inner ℝ n₂ x) / (D * D) := by dsimp only [c₂]; field_simp [hD]
        rw [hrew]; exact div_nonneg (by linarith) hD2_nn
      have hc₃ : 0 ≤ c₃ := by
        have hrew : c₃ = (D * inner ℝ n₃ x) / (D * D) := by dsimp only [c₃]; field_simp [hD]
        rw [hrew]; exact div_nonneg (by linarith) hD2_nn
      have hCramer : (inner ℝ n₁ x) • d.1 + (inner ℝ n₂ x) • d.2.1 + (inner ℝ n₃ x) • d.2.2 =
          D • x := by
        apply PiLp.ext
        refine hFin3 (fun i =>
          ((inner ℝ n₁ x) • d.1 + (inner ℝ n₂ x) • d.2.1 + (inner ℝ n₃ x) • d.2.2) i =
            (D • x) i) ?_ ?_ ?_
        · simp only [hAddApp, hSmulApp, n₁, n₂, n₃, D, hInnerCross, det3Vec]; ring
        · simp only [hAddApp, hSmulApp, n₁, n₂, n₃, D, hInnerCross, det3Vec]; ring
        · simp only [hAddApp, hSmulApp, n₁, n₂, n₃, D, hInnerCross, det3Vec]; ring
      have hComb : c₁ • d.1 + c₂ • d.2.1 + c₃ • d.2.2 = x := by
        apply PiLp.ext
        intro i
        change c₁ * d.1 i + c₂ * d.2.1 i + c₃ * d.2.2 i = x i
        have hi := congrArg (fun v : R3 => v i) hCramer
        simp only [hAddApp, hSmulApp] at hi
        dsimp only [c₁, c₂, c₃]
        field_simp [hD]
        linarith
      obtain ⟨k, σ, hσ, hFV⟩ := hEqTriFace d hd
      have hu_k : d.1 k = σ := (hFV d.1 (Or.inl rfl)).2
      have hv_k : d.2.1 k = σ := (hFV d.2.1 (Or.inr (Or.inl rfl))).2
      have hw_k : d.2.2 k = σ := (hFV d.2.2 (Or.inr (Or.inr rfl))).2
      have hx_k_comb : (c₁ + c₂ + c₃) * σ = x k := by
        have hk := congrArg (fun v : R3 => v k) hComb
        simp only [hAddApp, hSmulApp, hu_k, hv_k, hw_k] at hk
        linarith
      rcases abs_le.mp (hx.1 k) with ⟨hxk_lo, hxk_hi⟩
      have hSum_le : c₁ + c₂ + c₃ ≤ 1 := by
        rcases hσ with rfl | rfl <;> linarith
      rcases lt_or_eq_of_le hSum_le with hSum_lt | hSum_eq
      · exfalso
        apply hx.2
        intro i
        have hxi : x i = c₁ * d.1 i + c₂ * d.2.1 i + c₃ * d.2.2 i := by
          simpa only [hAddApp, hSmulApp] using (congrArg (fun v : R3 => v i) hComb).symm
        rcases abs_le.mp ((hFV d.1 (Or.inl rfl)).1 i) with ⟨h1_lo, h1_hi⟩
        rcases abs_le.mp ((hFV d.2.1 (Or.inr (Or.inl rfl))).1 i) with ⟨h2_lo, h2_hi⟩
        rcases abs_le.mp ((hFV d.2.2 (Or.inr (Or.inr rfl))).1 i) with ⟨h3_lo, h3_hi⟩
        have hbound_lo : -(c₁ + c₂ + c₃) ≤ x i := by
          rw [hxi]
          nlinarith
        have hbound_hi : x i ≤ c₁ + c₂ + c₃ := by
          rw [hxi]
          nlinarith
        exact lt_of_le_of_lt (abs_le.mpr ⟨hbound_lo, hbound_hi⟩) hSum_lt
      · rw [← hComb]
        exact hConv3 (convex_convexHull ℝ (surfTriVerts d))
          (subset_convexHull ℝ (surfTriVerts d) (Or.inl rfl))
          (subset_convexHull ℝ (surfTriVerts d) (Or.inr (Or.inl rfl)))
          (subset_convexHull ℝ (surfTriVerts d) (Or.inr (Or.inr rfl)))
          c₁ c₂ c₃ hc₁ hc₂ hc₃ hSum_eq
    · intro hx_hull
      refine convexHull_min ?_ (hConvCell (coneCell d)) hx_hull
      rintro y (rfl | rfl | rfl) p hp
      · simp only [coneCell, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
        · rw [real_inner_smul_left, hInnerCross]
          first
          | (have heq : det3Vec d.1 d.2.1 d.2.2 = D := rfl; rw [heq]; linarith)
          | (have heq : det3Vec d.1 d.2.2 d.1 = 0 := by unfold det3Vec; ring
             rw [heq]; norm_num)
          | (have heq : det3Vec d.1 d.1 d.2.1 = 0 := by unfold det3Vec; ring
             rw [heq]; norm_num)
      · simp only [coneCell, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
        · rw [real_inner_smul_left, hInnerCross]
          first
          | (have heq : det3Vec d.2.1 d.2.1 d.2.2 = 0 := by unfold det3Vec; ring
             rw [heq]; norm_num)
          | (have heq : det3Vec d.2.1 d.2.2 d.1 = D := by dsimp only [D]; unfold det3Vec; ring
             rw [heq]; linarith)
          | (have heq : det3Vec d.2.1 d.1 d.2.1 = 0 := by unfold det3Vec; ring
             rw [heq]; norm_num)
      · simp only [coneCell, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
        · rw [real_inner_smul_left, hInnerCross]
          first
          | (have heq : det3Vec d.2.2 d.2.1 d.2.2 = 0 := by unfold det3Vec; ring
             rw [heq]; norm_num)
          | (have heq : det3Vec d.2.2 d.2.2 d.1 = 0 := by unfold det3Vec; ring
             rw [heq]; norm_num)
          | (have heq : det3Vec d.2.2 d.1 d.2.1 = D := by dsimp only [D]; unfold det3Vec; ring
             rw [heq]; linarith)

  
  let projXYLin : R3 →ₗ[ℝ] (ℝ × ℝ) := {
    toFun := projXY
    map_add' := fun x y => by ext <;> rfl
    map_smul' := fun c x => by ext <;> rfl
  }
  let projXYAff : R3 →ᵃ[ℝ] (ℝ × ℝ) := projXYLin.toAffineMap
  have hProjAff : ∀ x : R3, projXYAff x = projXY x := fun _ => rfl
  let liftXYLin : (ℝ × ℝ) →ₗ[ℝ] R3 := {
    toFun := fun p => BraidClosure.mkR3 p.1 p.2 0
    map_add' := fun p q => by
      apply PiLp.ext
      exact hFin3 _ (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
        (by simp [BraidClosure.mkR3])
    map_smul' := fun c p => by
      apply PiLp.ext
      exact hFin3 _ (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
        (by simp [BraidClosure.mkR3])
  }
  let liftXYAff : (ℝ × ℝ) →ᵃ[ℝ] R3 := liftXYLin.toAffineMap
  have hProjLift : ∀ p : ℝ × ℝ, projXY (liftXYAff p) = p := by
    intro p
    ext <;> simp [liftXYAff, liftXYLin, projXY, BraidClosure.mkR3]

  let tri2DToCell3 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → PolyCell3 := fun T =>
    let a := T.1
    let b := T.2.1
    let c := T.2.2
    [(BraidClosure.mkR3 (b.2 - a.2) (-(b.1 - a.1)) 0, (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2),
     (BraidClosure.mkR3 (c.2 - b.2) (-(c.1 - b.1)) 0, (c.2 - b.2) * b.1 - (c.1 - b.1) * b.2),
     (BraidClosure.mkR3 (a.2 - c.2) (-(a.1 - c.1)) 0, (a.2 - c.2) * c.1 - (a.1 - c.1) * c.2)]

  have hTri2DCellIff : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ y : R3, y ∈ polyCellSet (tri2DToCell3 T) ↔ projXY y ∈ triHull2D T := by
    intro T hDet y
    let a := T.1
    let b := T.2.1
    let c := T.2.2
    let D₂ : ℝ := det2D (b - a) (c - a)
    have hD₂_pos : 0 < D₂ := hDet
    have hD₂_nn : 0 ≤ D₂ := le_of_lt hD₂_pos
    have hD₂_ne : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := ne_of_gt hDet
    let S_T : Set (ℝ × ℝ) := {p : ℝ × ℝ |
      0 ≤ det2D (b - a) (p - a) ∧
      0 ≤ D₂ - det2D (p - a) (c - a) - det2D (b - a) (p - a) ∧
      0 ≤ det2D (p - a) (c - a)}
    have hCellIffS : y ∈ polyCellSet (tri2DToCell3 T) ↔ projXY y ∈ S_T := by
      let p := projXY y
      have hp0 : y 0 = p.1 := rfl
      have hp1 : y 1 = p.2 := rfl
      have hId1 : (b.2 - a.2) * p.1 + -(b.1 - a.1) * p.2 + 0 * y 2 -
          ((b.2 - a.2) * a.1 - (b.1 - a.1) * a.2) = -det2D (b - a) (p - a) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hId2 : (c.2 - b.2) * p.1 + -(c.1 - b.1) * p.2 + 0 * y 2 -
          ((c.2 - b.2) * b.1 - (c.1 - b.1) * b.2) =
          -(D₂ - det2D (p - a) (c - a) - det2D (b - a) (p - a)) := by
        dsimp only [D₂, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hId3 : (a.2 - c.2) * p.1 + -(a.1 - c.1) * p.2 + 0 * y 2 -
          ((a.2 - c.2) * c.1 - (a.1 - c.1) * c.2) = -det2D (p - a) (c - a) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      constructor
      · intro hy
        have h1 := hy (BraidClosure.mkR3 (b.2 - a.2) (-(b.1 - a.1)) 0,
            (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2) List.mem_cons_self
        have h2 := hy (BraidClosure.mkR3 (c.2 - b.2) (-(c.1 - b.1)) 0,
            (c.2 - b.2) * b.1 - (c.1 - b.1) * b.2) (List.Mem.tail _ List.mem_cons_self)
        have h3 := hy (BraidClosure.mkR3 (a.2 - c.2) (-(a.1 - c.1)) 0,
            (a.2 - c.2) * c.1 - (a.1 - c.1) * c.2)
            (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        dsimp only at h1 h2 h3
        rw [hInnerEq, hMk0, hMk1, hMk2, hp0, hp1] at h1 h2 h3
        refine ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨hs1, hs2, hs3⟩ h hh
        simp only [tri2DToCell3, List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl
        · dsimp only
          rw [hInnerEq, hMk0, hMk1, hMk2, hp0, hp1]
          change (b.2 - a.2) * p.1 + -(b.1 - a.1) * p.2 + 0 * y 2 ≤
            (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2
          linarith
        · dsimp only
          rw [hInnerEq, hMk0, hMk1, hMk2, hp0, hp1]
          change (c.2 - b.2) * p.1 + -(c.1 - b.1) * p.2 + 0 * y 2 ≤
            (c.2 - b.2) * b.1 - (c.1 - b.1) * b.2
          linarith
        · dsimp only
          rw [hInnerEq, hMk0, hMk1, hMk2, hp0, hp1]
          change (a.2 - c.2) * p.1 + -(a.1 - c.1) * p.2 + 0 * y 2 ≤
            (a.2 - c.2) * c.1 - (a.1 - c.1) * c.2
          linarith
    rw [hCellIffS]
    constructor
    · rintro ⟨hs1, hs2, hs3⟩
      let p := projXY y
      let lam₁ : ℝ := det2D (p - a) (c - a) / D₂
      let lam₂ : ℝ := det2D (b - a) (p - a) / D₂
      let lam₀ : ℝ := (D₂ - det2D (p - a) (c - a) - det2D (b - a) (p - a)) / D₂
      have hlam₁ : 0 ≤ lam₁ := div_nonneg hs3 hD₂_nn
      have hlam₂ : 0 ≤ lam₂ := div_nonneg hs1 hD₂_nn
      have hlam₀ : 0 ≤ lam₀ := div_nonneg hs2 hD₂_nn
      have hlam_sum : lam₀ + lam₁ + lam₂ = 1 := by
        dsimp only [lam₀, lam₁, lam₂]
        have hD₂_ne' : D₂ ≠ 0 := ne_of_gt hD₂_pos
        field_simp [hD₂_ne']
        ring
      have hlam_comb : lam₀ • a + lam₁ • b + lam₂ • c = p := by
        ext
        · dsimp only [lam₀, lam₁, lam₂, D₂, det2D, Prod.fst_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, smul_eq_mul]
          field_simp [hD₂_ne]
          ring
        · dsimp only [lam₀, lam₁, lam₂, D₂, det2D, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_snd, smul_eq_mul]
          field_simp [hD₂_ne]
          ring
      change p ∈ triHull2D T
      rw [← hlam_comb]
      exact hConv3 (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)))
        (subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (Or.inl rfl))
        (subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (Or.inr (Or.inl rfl)))
        (subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (Or.inr (Or.inr rfl)))
        lam₀ lam₁ lam₂ hlam₀ hlam₁ hlam₂ hlam_sum
    · intro hp_hull
      have hConvST : Convex ℝ S_T := by
        intro p hp q hq α β hα hβ hαβ
        have hβ_eq : β = 1 - α := by linarith
        have hd1 : det2D (b - a) ((α • p + β • q) - a) =
            α * det2D (b - a) (p - a) + β * det2D (b - a) (q - a) := by
          dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [hβ_eq]; ring
        have hd3 : det2D ((α • p + β • q) - a) (c - a) =
            α * det2D (p - a) (c - a) + β * det2D (q - a) (c - a) := by
          dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [hβ_eq]; ring
        have hd2 : D₂ - det2D ((α • p + β • q) - a) (c - a) -
              det2D (b - a) ((α • p + β • q) - a) =
            α * (D₂ - det2D (p - a) (c - a) - det2D (b - a) (p - a)) +
            β * (D₂ - det2D (q - a) (c - a) - det2D (b - a) (q - a)) := by
          rw [hd1, hd3, hβ_eq]; ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hd1]; exact add_nonneg (mul_nonneg hα hp.1) (mul_nonneg hβ hq.1)
        · rw [hd2]; exact add_nonneg (mul_nonneg hα hp.2.1) (mul_nonneg hβ hq.2.1)
        · rw [hd3]; exact add_nonneg (mul_nonneg hα hp.2.2) (mul_nonneg hβ hq.2.2)
      refine convexHull_min ?_ hConvST hp_hull
      rintro q (rfl | rfl | rfl)
      · have ha1 : det2D (b - a) (T.1 - a) = 0 := by dsimp [a, det2D]; ring
        have ha3 : det2D (T.1 - a) (c - a) = 0 := by dsimp [a, det2D]; ring
        exact ⟨by linarith, by linarith, by linarith⟩
      · have hb1 : det2D (b - a) (T.2.1 - a) = 0 := by dsimp [b, det2D]; ring
        have hb3 : det2D (T.2.1 - a) (c - a) = D₂ := rfl
        exact ⟨by linarith, by linarith, by linarith⟩
      · have hc1 : det2D (b - a) (T.2.2 - a) = D₂ := rfl
        have hc3 : det2D (T.2.2 - a) (c - a) = 0 := by dsimp [c, det2D]; ring
        exact ⟨by linarith, by linarith, by linarith⟩

  have hPullbackCellIff : ∀ (M : R3 →ᵃ[ℝ] R3) (C : PolyCell3) (x : R3),
      x ∈ polyCellSet (C.map (pullbackPlane3 M)) ↔ M x ∈ polyCellSet C := by
    intro M C x
    have hPlane : ∀ h : R3 × ℝ,
        inner ℝ (pullbackPlane3 M h).1 x ≤ (pullbackPlane3 M h).2 ↔ inner ℝ h.1 (M x) ≤ h.2 := by
      intro h
      have hMx : M x = M.linear x + M 0 := by
        simpa only [vadd_eq_add, add_zero] using M.map_vadd 0 x
      have hInM : inner ℝ h.1 (M x) = inner ℝ h.1 (M.linear x) + inner ℝ h.1 (M 0) := by
        rw [hMx, inner_add_right]
      have hAdj : inner ℝ (LinearMap.adjoint M.linear h.1) x = inner ℝ h.1 (M.linear x) :=
        LinearMap.adjoint_inner_left M.linear x h.1
      dsimp only [pullbackPlane3]
      constructor <;> intro hle <;> linarith
    simp only [polyCellSet, List.mem_map, Set.mem_ofPred_eq, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, hPlane]

  
  obtain ⟨_, cells_pyr, hPart_pyr, hAff_pyr⟩ := hPA_pyr
  let A_eq : R3 × R3 × R3 → (R3 →ᵃ[ℝ] R3) := fun d =>
    if h : d ∈ domTris_eq then Classical.choose (hAffEq d h) else AffineMap.id ℝ R3
  have hA_eq : ∀ d ∈ domTris_eq, Set.EqOn f_eq (A_eq d) (surfTriHull d) := by
    intro d hd
    dsimp only [A_eq]
    rw [dite_eq_left hd]
    exact Classical.choose_spec (hAffEq d hd)
  let A_pyr : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
    if h : H ∈ cells_pyr then Classical.choose (hAff_pyr H h) else AffineMap.id ℝ R3
  have hA_pyr : ∀ H ∈ cells_pyr, Set.EqOn F_pyr (A_pyr H) (polyCellSet H) := by
    intro H hH
    dsimp only [A_pyr]
    rw [dite_eq_left hH]
    exact Classical.choose_spec (hAff_pyr H hH)
  let B_phi : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) := fun d2 =>
    if h : d2 ∈ domTris_2d then Classical.choose (hAffPhi d2 h) else AffineMap.id ℝ (ℝ × ℝ)
  have hB_phi : ∀ d2 ∈ domTris_2d, Set.EqOn φ (B_phi d2) (triHull2D d2) := by
    intro d2 hd2
    dsimp only [B_phi]
    rw [dite_eq_left hd2]
    exact Classical.choose_spec (hAffPhi d2 hd2)
  let C_cap : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) →ᵃ[ℝ] R3) := fun tc =>
    if h : tc ∈ P_cap then Classical.choose (hAffCap tc h) else liftXYAff
  have hC_cap : ∀ tc ∈ P_cap, Set.EqOn L_cap (C_cap tc) (triHull2D tc) := by
    intro tc htc
    dsimp only [C_cap]
    rw [dite_eq_left htc]
    exact Classical.choose_spec (hAffCap tc htc)
  let M_phi : PolyCell3 → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (R3 →ᵃ[ℝ] R3) :=
    fun H d2 => liftXYAff.comp ((B_phi d2).comp (projXYAff.comp (A_pyr H)))
  have hProjM : ∀ H d2 x, projXY (M_phi H d2 x) = B_phi d2 (projXY (A_pyr H x)) := by
    intro H d2 x
    dsimp only [M_phi]
    simp only [AffineMap.comp_apply, hProjLift, hProjAff]

  let planes_eq_split : List (R3 × ℝ) := [(eVertical, 0)]
  let planes_low : List (R3 × ℝ) := domTris_eq.flatMap coneCell
  let planes_pyr : List (R3 × ℝ) := cells_pyr.flatten
  let planes_dom2d : List (R3 × ℝ) :=
    cells_pyr.flatMap (fun H =>
      domTris_2d.flatMap (fun d2 =>
        (tri2DToCell3 d2).map (pullbackPlane3 (A_pyr H))))
  let planes_cap : List (R3 × ℝ) :=
    cells_pyr.flatMap (fun H =>
      domTris_2d.flatMap (fun d2 =>
        P_cap.flatMap (fun tc =>
          (tri2DToCell3 tc).map (pullbackPlane3 (M_phi H d2)))))
  let planes_all : List (R3 × ℝ) :=
    planes_eq_split ++ planes_low ++ planes_pyr ++ planes_dom2d ++ planes_cap

  obtain ⟨domTris, hConfDom, hCarDom, _, hSignDom⟩ := hCubeTri planes_all
  refine ⟨domTris, hConfDom, hCarDom, ?_⟩
  intro Δ hΔ
  have hHullBdry : surfTriHull Δ ⊆ plCubeBdry 1 := by
    intro x hx
    rw [← hCarDom]
    exact Set.mem_biUnion hΔ hx
  let b_Δ : R3 := triBarycenter Δ
  have hb_hull : b_Δ ∈ surfTriHull Δ := hBaryMemHull Δ
  have hb_bdry : b_Δ ∈ plCubeBdry 1 := hHullBdry hb_hull
  have hb_cube : b_Δ ∈ closedCube3 1 := hb_bdry.1

  have hMemSplit : (eVertical, (0 : ℝ)) ∈ planes_all := by
    dsimp only [planes_all, planes_eq_split]
    simp only [List.mem_append, List.mem_cons, true_or]
  rcases hSignDom Δ hΔ (eVertical, 0) hMemSplit with hLe0 | hGe0
  · 
    have hSubLow : surfTriHull Δ ⊆ plCubeLower := by
      intro x hx
      refine ⟨hHullBdry hx, ?_⟩
      have hx_le := hLe0 x hx
      rwa [hInnerVert x] at hx_le
    have hb_carEq : b_Δ ∈ surfCarrier domTris_eq := by rwa [hCarEq]
    obtain ⟨d_star, hd_star, hb_d⟩ := Set.mem_iUnion₂.mp hb_carEq
    have hb_cone : b_Δ ∈ polyCellSet (coneCell d_star) :=
      (hConeCellIff d_star hd_star b_Δ hb_bdry).mpr hb_d
    have hSubCone : surfTriHull Δ ⊆ polyCellSet (coneCell d_star) := by
      refine hBarySelect Δ (coneCell d_star) hb_cone ?_
      intro p hp
      apply hSignDom Δ hΔ p
      dsimp only [planes_all, planes_low]
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨d_star, hd_star, hp⟩))))
    refine ⟨A_eq d_star, ?_⟩
    intro x hx
    have hx_d : x ∈ surfTriHull d_star :=
      (hConeCellIff d_star hd_star x (hHullBdry hx)).mp (hSubCone hx)
    rw [hEqLow (hSubLow hx), hA_eq d_star hd_star hx_d]
  · 
    have hSubUp : surfTriHull Δ ⊆ plCubeUpper := by
      intro x hx
      refine ⟨hHullBdry hx, ?_⟩
      have hx_ge := hGe0 x hx
      rwa [hInnerVert x] at hx_ge
    have hb_up : b_Δ ∈ plCubeUpper := hSubUp hb_hull

    
    have hb_pyr_ex : b_Δ ∈ {x : R3 | ∃ H ∈ cells_pyr, x ∈ polyCellSet H} := by
      rwa [← hPart_pyr.2.2]
    obtain ⟨H_star, hH_star, hb_H⟩ := hb_pyr_ex
    have hSubH : surfTriHull Δ ⊆ polyCellSet H_star := by
      refine hBarySelect Δ H_star hb_H ?_
      intro p hp
      apply hSignDom Δ hΔ p
      dsimp only [planes_all, planes_pyr]
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_flatten.mpr ⟨H_star, hH_star, hp⟩)))
    have hEqFpyr : ∀ x ∈ surfTriHull Δ, F_pyr x = A_pyr H_star x :=
      fun x hx => hA_pyr H_star hH_star (hSubH hx)

    
    have hb_sq : projXY (F_pyr b_Δ) ∈ closedSquare2 1 := hMapsPyr b_Δ hb_up
    have hb_dom2d_union : projXY (A_pyr H_star b_Δ) ∈ ⋃ d ∈ domTris_2d, triHull2D d := by
      rw [← hEqFpyr b_Δ hb_hull, hCovDom2D]
      exact hb_sq
    obtain ⟨d2_star, hd2_star, hb_d2⟩ := Set.mem_iUnion₂.mp hb_dom2d_union
    let C₂ : PolyCell3 := (tri2DToCell3 d2_star).map (pullbackPlane3 (A_pyr H_star))
    have hC₂_iff : ∀ x : R3, x ∈ polyCellSet C₂ ↔ projXY (A_pyr H_star x) ∈ triHull2D d2_star := by
      intro x
      exact (hPullbackCellIff (A_pyr H_star) (tri2DToCell3 d2_star) x).trans
        (hTri2DCellIff d2_star (hDetDom2D d2_star hd2_star) (A_pyr H_star x))
    have hSubC₂ : surfTriHull Δ ⊆ polyCellSet C₂ := by
      refine hBarySelect Δ C₂ ((hC₂_iff b_Δ).mpr hb_d2) ?_
      intro p hp
      apply hSignDom Δ hΔ p
      dsimp only [planes_all, planes_dom2d]
      simp only [List.mem_append]
      exact Or.inl (Or.inr (List.mem_flatMap.mpr
        ⟨H_star, hH_star, List.mem_flatMap.mpr ⟨d2_star, hd2_star, hp⟩⟩))

    
    have hb_cap_union : projXY (M_phi H_star d2_star b_Δ) ∈ ⋃ t ∈ P_cap, triHull2D t := by
      rw [hProjM, ← hB_phi d2_star hd2_star hb_d2, ← hEqFpyr b_Δ hb_hull]
      exact hMapsPhi (projXY (F_pyr b_Δ)) hb_sq
    obtain ⟨tc_star, htc_star, hb_tc⟩ := Set.mem_iUnion₂.mp hb_cap_union
    let C₃ : PolyCell3 := (tri2DToCell3 tc_star).map (pullbackPlane3 (M_phi H_star d2_star))
    have hC₃_iff : ∀ x : R3,
        x ∈ polyCellSet C₃ ↔ B_phi d2_star (projXY (A_pyr H_star x)) ∈ triHull2D tc_star := by
      intro x
      rw [← hProjM H_star d2_star x]
      exact (hPullbackCellIff (M_phi H_star d2_star) (tri2DToCell3 tc_star) x).trans
        (hTri2DCellIff tc_star (hDetCap tc_star htc_star) (M_phi H_star d2_star x))
    have hSubC₃ : surfTriHull Δ ⊆ polyCellSet C₃ := by
      refine hBarySelect Δ C₃ ((hC₃_iff b_Δ).mpr hb_tc) ?_
      intro p hp
      apply hSignDom Δ hΔ p
      dsimp only [planes_all, planes_cap]
      simp only [List.mem_append]
      exact Or.inr (List.mem_flatMap.mpr ⟨H_star, hH_star,
        List.mem_flatMap.mpr ⟨d2_star, hd2_star,
          List.mem_flatMap.mpr ⟨tc_star, htc_star, hp⟩⟩⟩)

    
    refine ⟨(C_cap tc_star).comp ((B_phi d2_star).comp (projXYAff.comp (A_pyr H_star))), ?_⟩
    intro x hx
    have hx_d2 : projXY (A_pyr H_star x) ∈ triHull2D d2_star := (hC₂_iff x).mp (hSubC₂ hx)
    have hx_tc : B_phi d2_star (projXY (A_pyr H_star x)) ∈ triHull2D tc_star :=
      (hC₃_iff x).mp (hSubC₃ hx)
    rw [hEqUp (hSubUp hx)]
    dsimp only
    rw [hEqFpyr x hx, hB_phi d2_star hd2_star hx_d2, hC_cap tc_star htc_star hx_tc]
    simp only [AffineMap.comp_apply, hProjAff]


theorem equator_upper_cap_pasting_to_poly_sphere (K U_side D_cap : List (R3 × R3 × R3)) (V_bdry : List R3)
    (domTris_eq : List (R3 × R3 × R3)) (f_eq : R3 → R3)
    (hWind : WindingEngineSpec)
    (hConfUD : IsConformingTriList (U_side ++ D_cap))
    (hSimp : SegmentSimple V_bdry)
    (hInterUD : surfCarrier U_side ∩ surfCarrier D_cap = plEdgeUnion V_bdry)
    (hCap : Has2DCapParam V_bdry D_cap)
    (hEq : IsEquatorAlignedSphere K V_bdry domTris_eq f_eq)
    (hLower : f_eq '' plCubeLower = surfCarrier U_side) :
    IsPoly2Sphere (U_side ++ D_cap) :=
by
  classical
  have _ := hSimp
  obtain ⟨hSimpP, P_cap, L_cap, hConfCap, hTriCap, hContL, hInjL, hAffCap, hLcapBdry, hImgL⟩ := hCap
  obtain ⟨hConfEq, hCarEq, hContEq, hInjEq, hSignAffEq, _, hImgEq⟩ := hEq

  
  obtain ⟨F_pyr, F_pyr_inv, hPL_pyr, _, hPyr_up, _, hPyr_eq⟩ :=
    (bipyramid_conjugation_and_lens_shear global_pl_comp_arrangement_and_hull_push.2.1).1

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  let π_up : R3 → ℝ × ℝ := fun x => projXY (F_pyr x)
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_pi : Continuous π_up :=
    ((hCont_coord 0).prodMk (hCont_coord 1)).comp hPL_pyr.1

  have hMaps_pi : ∀ x ∈ plCubeUpper, π_up x ∈ closedSquare2 1 := by
    intro x hx
    have hy : F_pyr x ∈ plBipyramidUpper := by
      rw [← hPyr_up]
      exact Set.mem_image_of_mem F_pyr hx
    rcases hy with ⟨hsum, hz0⟩
    have hmax_le : max (|(F_pyr x) 0|) (|(F_pyr x) 1|) ≤ 1 := by linarith
    exact ⟨le_trans (le_max_left _ _) hmax_le, le_trans (le_max_right _ _) hmax_le⟩

  have hImg_pi : π_up '' plCubeUpper = closedSquare2 1 := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hMaps_pi x hx
    · intro p hp
      let y : R3 := BraidClosure.mkR3 p.1 p.2 (1 - max (|p.1|) (|p.2|))
      have hmax_le : max (|p.1|) (|p.2|) ≤ 1 := max_le hp.1 hp.2
      have hy_bip : y ∈ plBipyramidUpper := by
        refine ⟨?_, ?_⟩
        · change max (|y 0|) (|y 1|) + y 2 = 1
          rw [hMkR3_0, hMkR3_1, hMkR3_2]
          ring
        · change 0 ≤ y 2
          rw [hMkR3_2]
          linarith
      rw [← hPyr_up] at hy_bip
      rcases hy_bip with ⟨x, hx, hFx⟩
      refine ⟨x, hx, ?_⟩
      dsimp only [π_up, projXY]
      rw [hFx, hMkR3_0, hMkR3_1]

  have hInj_pi : Set.InjOn π_up plCubeUpper := by
    intro x₁ hx₁ x₂ hx₂ hEqP
    have hy₁ : F_pyr x₁ ∈ plBipyramidUpper := hPyr_up ▸ Set.mem_image_of_mem F_pyr hx₁
    have hy₂ : F_pyr x₂ ∈ plBipyramidUpper := hPyr_up ▸ Set.mem_image_of_mem F_pyr hx₂
    have h0 : (F_pyr x₁) 0 = (F_pyr x₂) 0 := congrArg Prod.fst hEqP
    have h1 : (F_pyr x₁) 1 = (F_pyr x₂) 1 := congrArg Prod.snd hEqP
    have h2 : (F_pyr x₁) 2 = (F_pyr x₂) 2 := by
      have hs₁ : max (|(F_pyr x₁) 0|) (|(F_pyr x₁) 1|) + (F_pyr x₁) 2 = 1 := hy₁.1
      have hs₂ : max (|(F_pyr x₂) 0|) (|(F_pyr x₂) 1|) + (F_pyr x₂) 2 = 1 := hy₂.1
      rw [h0, h1] at hs₁
      linarith
    have hFeq : F_pyr x₁ = F_pyr x₂ := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    calc x₁ = F_pyr_inv (F_pyr x₁) := (hPL_pyr.2.2.1 x₁).symm
      _ = F_pyr_inv (F_pyr x₂) := by rw [hFeq]
      _ = x₂ := hPL_pyr.2.2.1 x₂

  
  have hAffEqOnly : ∀ d ∈ domTris_eq, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f_eq A (surfTriHull d) :=
    fun d hd => (hSignAffEq d hd).2
  obtain ⟨P₁, P₂, hSimp₁, hSimp₂, hLen, hEdges₁, hwRay₁, hDisk₁, hEdges₂, hBetaSeg, hLcapBeta⟩ :=
    square_equator_subdiv_and_bdry_poly hWind
      (subdiv_poly2d_simple_and_winding_invariance hWind)
      V_bdry domTris_eq f_eq L_cap hSimpP hCarEq hInjEq hAffEqOnly hImgEq hLcapBdry

  obtain ⟨domTris_2d, φ, hConfDom2D, hCovDom2D, hContPhi, hBijPhi, hAffPhi, hPhiSeg⟩ :=
    same_edge_jordan_disk_and_square_cap_homeo hWind
      (meisters_polygon_triangulation_and_parabola_homeo hWind)
      ambient_pl_schoenflies_square4 paired_polygon_common_triangulation
      P₁ P₂ (V_bdry.map projXY) P_cap
      hSimp₁ hSimp₂ hLen hwRay₁ hDisk₁ hSimpP hEdges₂ hTriCap

  
  have hPhiEqBeta : ∀ p ∈ polyEdgeSet2D P₁, φ p = projXY (f_eq (mkCubePt p 0)) := by
    intro p hp
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hp
    rcases hp with ⟨k, hp_seg⟩
    rw [segment_eq_image] at hp_seg
    rcases hp_seg with ⟨α, hα, rfl⟩
    dsimp only
    have hk₂ : k.val < P₂.length := hLen ▸ k.isLt
    have hkn₂ : (k.val + 1) % P₁.length < P₂.length :=
      hLen ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
    exact (hPhiSeg k hk₂ hkn₂ α hα).trans (hBetaSeg k hk₂ hkn₂ α hα).symm

  have hPasteEq : ∀ x ∈ plCubeEquator, L_cap (φ (π_up x)) = f_eq x := by
    intro x hx
    have hpi_eq : π_up x = (x 0, x 1) := by
      dsimp only [π_up, projXY]
      rw [hPyr_eq x hx]
    have hp_edge : (x 0, x 1) ∈ polyEdgeSet2D P₁ := by
      rw [hEdges₁]
      refine ⟨⟨?_, ?_⟩, hx.1⟩
      · exact le_trans (le_max_left _ _) (le_of_eq hx.1)
      · exact le_trans (le_max_right _ _) (le_of_eq hx.1)
    rw [hpi_eq, hPhiEqBeta (x 0, x 1) hp_edge]
    exact hLcapBeta x hx

  
  have hEquator_in_bdry : plCubeEquator ⊆ plCubeBdry 1 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change |x 0| ≤ 1; exact le_trans (le_max_left _ _) (le_of_eq hx.1)
      · change |x 1| ≤ 1; exact le_trans (le_max_right _ _) (le_of_eq hx.1)
      · change |x 2| ≤ 1; rw [hx.2, abs_zero]; norm_num
    · intro ho
      have hlt : max (|x 0|) (|x 1|) < 1 := max_lt (ho 0) (ho 1)
      linarith [hx.1]

  have hBdryUnion : plCubeBdry 1 = plCubeLower ∪ plCubeUpper := by
    ext x
    constructor
    · intro hx
      rcases le_total (x 2) 0 with hle | hge
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, hge⟩
    · rintro (hx | hx) <;> exact hx.1

  have hLowInterUp : plCubeLower ∩ plCubeUpper = plCubeEquator := by
    ext x
    constructor
    · rintro ⟨⟨hx_bdry, hle⟩, ⟨_, hge⟩⟩
      have hx2 : x 2 = 0 := le_antisymm hle hge
      refine ⟨?_, hx2⟩
      have hmax_le : max (|x 0|) (|x 1|) ≤ 1 := max_le (hx_bdry.1 0) (hx_bdry.1 1)
      rcases lt_or_eq_of_le hmax_le with hlt | heq
      · exfalso
        apply hx_bdry.2
        intro i
        fin_cases i
        · change |x 0| < 1; exact lt_of_le_of_lt (le_max_left _ _) hlt
        · change |x 1| < 1; exact lt_of_le_of_lt (le_max_right _ _) hlt
        · change |x 2| < 1; rw [hx2, abs_zero]; norm_num
      · exact heq
    · intro hx
      exact ⟨⟨hEquator_in_bdry hx, le_of_eq hx.2⟩, ⟨hEquator_in_bdry hx, ge_of_eq hx.2⟩⟩

  let f_up : R3 → R3 := fun x => L_cap (φ (π_up x))
  let f : R3 → R3 := fun x => if x 2 ≤ 0 then f_eq x else f_up x

  have hEqLow : Set.EqOn f f_eq plCubeLower := by
    intro x hx
    dsimp only [f]
    simp only [hx.2, ↓reduceIte]

  have hEqUp : Set.EqOn f f_up plCubeUpper := by
    intro x hx
    dsimp only [f]
    by_cases hle : x 2 ≤ 0
    · simp only [hle, ↓reduceIte]
      have hx_eq : x ∈ plCubeEquator := by
        rw [← hLowInterUp]
        exact ⟨⟨hx.1, hle⟩, hx⟩
      exact (hPasteEq x hx_eq).symm
    · simp only [hle, ↓reduceIte]

  
  have hClosedCube : IsClosed (closedCube3 1) := by
    have hEqC : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEqC]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hOpenCube : IsOpen (openCube3 1) := by
    have hEqO : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x; simp [openCube3]
    rw [hEqO]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have hClosedBdry : IsClosed (plCubeBdry 1) := hClosedCube.sdiff hOpenCube
  have hClosedLow : IsClosed plCubeLower :=
    hClosedBdry.inter (isClosed_le (hCont_coord 2) continuous_const)
  have hClosedUp : IsClosed plCubeUpper :=
    hClosedBdry.inter (isClosed_le continuous_const (hCont_coord 2))

  have hCont_f_low : ContinuousOn f plCubeLower :=
    (hContEq.mono (fun _ hx => hx.1)).congr hEqLow

  have hCont_fup : ContinuousOn f_up plCubeUpper :=
    hContL.comp (hContPhi.comp hCont_pi.continuousOn hMaps_pi)
      (fun x hx => hBijPhi.mapsTo (hMaps_pi x hx))

  have hCont_f_up : ContinuousOn f plCubeUpper := hCont_fup.congr hEqUp

  have hCont_f : ContinuousOn f (plCubeBdry 1) := by
    rw [hBdryUnion]
    exact hCont_f_low.union_of_isClosed hCont_f_up hClosedLow hClosedUp

  
  have hImg_low : f '' plCubeLower = surfCarrier U_side :=
    hEqLow.image_eq.trans hLower

  have hImg_up : f '' plCubeUpper = surfCarrier D_cap := by
    rw [hEqUp.image_eq]
    have hCompImg : f_up '' plCubeUpper = L_cap '' (φ '' (π_up '' plCubeUpper)) := by
      dsimp only [f_up]
      rw [Set.image_image, Set.image_image]
    rw [hCompImg, hImg_pi, hBijPhi.image_eq, hImgL]

  have hCarrierAppend : surfCarrier (U_side ++ D_cap) = surfCarrier U_side ∪ surfCarrier D_cap := by
    ext y
    simp only [surfCarrier, List.mem_append, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨t, ht | ht, hy⟩
      · exact Or.inl ⟨t, ht, hy⟩
      · exact Or.inr ⟨t, ht, hy⟩
    · rintro (⟨t, ht, hy⟩ | ⟨t, ht, hy⟩)
      · exact ⟨t, Or.inl ht, hy⟩
      · exact ⟨t, Or.inr ht, hy⟩

  have hImg_f : f '' plCubeBdry 1 = surfCarrier (U_side ++ D_cap) := by
    rw [hBdryUnion, Set.image_union, hImg_low, hImg_up, hCarrierAppend]

  
  have hInj_f_low : Set.InjOn f plCubeLower := by
    intro x₁ hx₁ x₂ hx₂ hEqF
    rw [hEqLow hx₁, hEqLow hx₂] at hEqF
    exact hInjEq hx₁.1 hx₂.1 hEqF

  have hInj_f_up : Set.InjOn f plCubeUpper := by
    intro x₁ hx₁ x₂ hx₂ hEqF
    rw [hEqUp hx₁, hEqUp hx₂] at hEqF
    have hp₁ : π_up x₁ ∈ closedSquare2 1 := hMaps_pi x₁ hx₁
    have hp₂ : π_up x₂ ∈ closedSquare2 1 := hMaps_pi x₂ hx₂
    have hq₁ : φ (π_up x₁) ∈ ⋃ t ∈ P_cap, triHull2D t := hBijPhi.mapsTo hp₁
    have hq₂ : φ (π_up x₂) ∈ ⋃ t ∈ P_cap, triHull2D t := hBijPhi.mapsTo hp₂
    exact hInj_pi hx₁ hx₂ (hBijPhi.injOn hp₁ hp₂ (hInjL hq₁ hq₂ hEqF))

  have hCross : ∀ x₁ ∈ plCubeLower, ∀ x₂ ∈ plCubeUpper, f x₁ = f x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hEqF
    have hyU : f x₁ ∈ surfCarrier U_side := by
      rw [← hImg_low]
      exact Set.mem_image_of_mem f hx₁
    have hyD : f x₁ ∈ surfCarrier D_cap := by
      rw [hEqF, ← hImg_up]
      exact Set.mem_image_of_mem f hx₂
    have hyInter : f x₁ ∈ f_eq '' plCubeEquator := by
      rw [hImgEq, ← hInterUD]
      exact ⟨hyU, hyD⟩
    rcases hyInter with ⟨z, hz_eq, hfz⟩
    have hx₁_eq_z : x₁ = z := by
      apply hInjEq hx₁.1 (hEquator_in_bdry hz_eq)
      rw [← hEqLow hx₁, hfz]
    have hx₁_up : x₁ ∈ plCubeUpper := by
      rw [hx₁_eq_z]
      exact ⟨hEquator_in_bdry hz_eq, ge_of_eq hz_eq.2⟩
    exact hInj_f_up hx₁_up hx₂ hEqF

  have hInj_f : Set.InjOn f (plCubeBdry 1) := by
    intro x₁ hx₁ x₂ hx₂ hEqF
    rw [hBdryUnion] at hx₁ hx₂
    rcases hx₁ with hx₁_low | hx₁_up <;> rcases hx₂ with hx₂_low | hx₂_up
    · exact hInj_f_low hx₁_low hx₂_low hEqF
    · exact hCross x₁ hx₁_low x₂ hx₂_up hEqF
    · exact (hCross x₂ hx₂_low x₁ hx₁_up hEqF.symm).symm
    · exact hInj_f_up hx₁_up hx₂_up hEqF

  
  obtain ⟨domTris, hConfDom, hCarDom, hAffDom⟩ :=
    sign_definite_hemisphere_pasting_triangulation
      cube_bdry_sign_definite_conforming_triangulation
      domTris_eq f_eq F_pyr f domTris_2d P_cap φ L_cap
      hConfEq hCarEq hAffEqOnly (hPL_pyr.2.2.2.2 1 one_pos).1
      hMaps_pi hConfDom2D.2.1 hCovDom2D hAffPhi
      (fun p hp => hBijPhi.mapsTo hp) hConfCap.2.1 hAffCap hEqLow hEqUp

  exact ⟨hConfUD, domTris, f, hConfDom, hCarDom, hCont_f, hInj_f, hAffDom, hImg_f⟩

