import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem square_conforming_mesh_around_simple_polygon (hWind : WindingEngineSpec)
    (hPoly2D : RelPolyHomeo2DSpec)
    (R₀ : ℝ) (Q : List (ℝ × ℝ))
    (hR₀ : 2 < R₀)
    (hSimple : IsSimplePoly2D Q)
    (hBound : ∀ p ∈ Q, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) :
    ∃ (y_L y_R : ℝ) (idxTris : List (ℕ × ℕ × ℕ × ℤ)),
      IsIndexedSquareMesh2D R₀ y_L y_R Q idxTris :=
by
  
  have hPillar1 :
      (∀ (M : List (ℝ × ℝ)), IsSimplePoly2D M → M.Nodup) ∧
      (∀ (M : List (ℝ × ℝ)) (u : ℕ) (hM : IsSimplePoly2D M), u < M.length →
        let R := rotList2D M u
        R.length = M.length ∧
        (∀ (r : ℕ) (hr : r < R.length),
          R[r]'hr = M[(r + u) % M.length]'(Nat.mod_lt _ (by linarith [hM.1]))) ∧
        R.Nodup ∧
        (∀ v : ℝ × ℝ, v ∈ R ↔ v ∈ M) ∧
        IsSimplePoly2D R ∧
        polyEdgeSet2D R = polyEdgeSet2D M ∧
        (∀ x : ℝ × ℝ, wRay R x = wRay M x) ∧
        (∀ m : Fin M.length, ∃ r : Fin R.length,
          ({M[m.val]'m.isLt, M[(m.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} : Set (ℝ × ℝ)) =
          ({R[r.val]'r.isLt, R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Set (ℝ × ℝ)))) ∧
      (∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
        Q.Nodup ∧
        ∃ (Q'' : List (ℝ × ℝ)) (k_max : ℕ),
          Q''.length = Q.length ∧
          Q''.Nodup ∧
          IsSimplePoly2D Q'' ∧
          (∀ v : ℝ × ℝ, v ∈ Q'' ↔ v ∈ Q) ∧
          polyEdgeSet2D Q'' = polyEdgeSet2D Q ∧
          (∀ m : Fin Q.length, ∃ r : Fin Q''.length,
            ({Q[m.val]'m.isLt, Q[(m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} : Set (ℝ × ℝ)) =
            ({Q''[r.val]'r.isLt, Q''[(r.val + 1) % Q''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Set (ℝ × ℝ))) ∧
          (∃ x₀ : ℝ × ℝ, x₀ ∉ polyEdgeSet2D Q'' ∧ wRay Q'' x₀ = 1) ∧
          1 ≤ k_max ∧ k_max < Q''.length ∧
          ∀ (h0 : 0 < Q''.length) (hk : k_max < Q''.length),
            (Q''[0]'h0).1 < (Q''[k_max]'hk).1 ∧
            ∀ v ∈ Q'', (Q''[0]'h0).1 ≤ v.1 ∧ v.1 ≤ (Q''[k_max]'hk).1) := by
    clear R₀ Q hR₀ hSimple hBound
    have hModSub : ∀ (a u n : ℕ), a < n → u < n → ((a + u) % n + n - u) % n = a := by
      intro a u n ha hu
      by_cases hlt : a + u < n
      · have h1 : (a + u) % n = a + u := Nat.mod_eq_of_lt hlt
        rw [h1, show a + u + n - u = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      · have h1 : (a + u) % n = a + u - n := by
          conv_lhs => rw [show a + u = (a + u - n) + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show (a + u - n) + n - u = a by omega, Nat.mod_eq_of_lt ha]
    have hSubMod : ∀ (m u n : ℕ), m < n → u < n → ((m + n - u) % n + u) % n = m := by
      intro m u n hm hu
      by_cases hlt : m + n - u < n
      · have h1 : (m + n - u) % n = m + n - u := Nat.mod_eq_of_lt hlt
        rw [h1, show m + n - u + u = m + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      · have h1 : (m + n - u) % n = m - u := by
          conv_lhs => rw [show m + n - u = (m - u) + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show (m - u) + u = m by omega, Nat.mod_eq_of_lt hm]
    have hPolyNodup : ∀ (M : List (ℝ × ℝ)), IsSimplePoly2D M → M.Nodup := by
      intro M hM
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      by_cases h1 : (i.val + 1) % M.length = j.val
      · apply hM.2.1 i
        calc M[i.val]'i.isLt = M[j.val]'j.isLt := hij
          _ = M[(i.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by congr 1; exact h1.symm
      · by_cases h2 : (j.val + 1) % M.length = i.val
        · apply hM.2.1 j
          calc M[j.val]'j.isLt = M[i.val]'i.isLt := hij.symm
            _ = M[(j.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) := by congr 1; exact h2.symm
        · have hmem_i : M[i.val]'i.isLt ∈ segment ℝ (M[i.val]'i.isLt)
              (M[(i.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
            left_mem_segment ℝ _ _
          have hmem_j : M[i.val]'i.isLt ∈ segment ℝ (M[j.val]'j.isLt)
              (M[(j.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
            have hij' : M[i.val]'i.isLt = M[j.val]'j.isLt := hij
            rw [hij']
            exact left_mem_segment ℝ _ _
          exact Set.disjoint_left.mp (hM.2.2.2 i j hval_ne h1 h2) hmem_i hmem_j
    have hRotProps : ∀ (M : List (ℝ × ℝ)) (u : ℕ) (hM : IsSimplePoly2D M), u < M.length →
        let R := rotList2D M u
        R.length = M.length ∧
        (∀ (r : ℕ) (hr : r < R.length),
          R[r]'hr = M[(r + u) % M.length]'(Nat.mod_lt _ (by linarith [hM.1]))) ∧
        R.Nodup ∧
        (∀ v : ℝ × ℝ, v ∈ R ↔ v ∈ M) ∧
        IsSimplePoly2D R ∧
        polyEdgeSet2D R = polyEdgeSet2D M ∧
        (∀ x : ℝ × ℝ, wRay R x = wRay M x) ∧
        (∀ m : Fin M.length, ∃ r : Fin R.length,
          ({M[m.val]'m.isLt, M[(m.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} : Set (ℝ × ℝ)) =
          ({R[r.val]'r.isLt, R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Set (ℝ × ℝ))) := by
      intro M u hM hu
      dsimp only
      set n := M.length
      have hn3 : 3 ≤ n := hM.1
      have hn_pos : 0 < n := by omega
      have hLenR : (rotList2D M u).length = n := by
        simp only [rotList2D, List.length_append, List.length_drop, List.length_take]
        omega
      have hGetR : ∀ (r : ℕ) (hr : r < (rotList2D M u).length),
          (rotList2D M u)[r]'hr = M[(r + u) % n]'(Nat.mod_lt _ hn_pos) := by
        intro r hr
        have hr_n : r < n := by omega
        have hdrop_len : (M.drop u).length = n - u := List.length_drop
        unfold rotList2D at hr ⊢
        by_cases hlt : r < (M.drop u).length
        · rw [List.getElem_append_left hlt, List.getElem_drop]
          have hmod : (r + u) % n = u + r := by
            rw [show r + u = u + r by omega]
            exact Nat.mod_eq_of_lt (by omega)
          congr 1
          exact hmod.symm
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_take]
          have hmod : (r + u) % n = r - (M.drop u).length := by
            conv_lhs => rw [show r + u = (r - (n - u)) + n by omega, Nat.add_mod_right]
            rw [hdrop_len]
            exact Nat.mod_eq_of_lt (by omega)
          congr 1
          exact hmod.symm
      set R := rotList2D M u
      have hPermR : R.Perm M := by
        dsimp only [R, rotList2D]
        exact List.perm_append_comm.trans (by rw [List.take_append_drop])
      have hNodupR : R.Nodup := hPermR.nodup_iff.mpr (hPolyNodup M hM)
      have hMemR : ∀ v : ℝ × ℝ, v ∈ R ↔ v ∈ M := fun v => hPermR.mem_iff
      let ψ : Fin n ≃ Fin n := {
        toFun := fun r => ⟨(r.val + u) % n, Nat.mod_lt _ hn_pos⟩
        invFun := fun m => ⟨(m.val + n - u) % n, Nat.mod_lt _ hn_pos⟩
        left_inv := fun r => Fin.ext (hModSub r.val u n r.isLt hu)
        right_inv := fun m => Fin.ext (hSubMod m.val u n m.isLt hu)
      }
      have hShiftNext : ∀ (a k : ℕ), ((a + k) % n + u) % n = ((a + u) % n + k) % n := by
        intro a k
        rw [Nat.mod_add_mod, Nat.mod_add_mod, show a + k + u = a + u + k by omega]
      have hEdgeR : ∀ (r : Fin R.length),
          let m : Fin n := ψ ⟨r.val, hLenR ▸ r.isLt⟩
          R[r.val]'r.isLt = M[m.val]'m.isLt ∧
          R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            M[(m.val + 1) % n]'(Nat.mod_lt _ hn_pos) ∧
          R[(r.val + 2) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            M[(m.val + 2) % n]'(Nat.mod_lt _ hn_pos) := by
        intro r
        dsimp only [ψ]
        refine ⟨hGetR r.val r.isLt, ?_, ?_⟩
        · rw [hGetR]
          congr 1
          simp only [hLenR]
          exact hShiftNext r.val 1
        · rw [hGetR]
          congr 1
          simp only [hLenR]
          exact hShiftNext r.val 2
      have hSimpR : IsSimplePoly2D R := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro r
          obtain ⟨he0, he1, _⟩ := hEdgeR r
          rw [he0, he1]
          exact hM.2.1 (ψ ⟨r.val, hLenR ▸ r.isLt⟩)
        · intro r
          obtain ⟨he0, he1, he2⟩ := hEdgeR r
          rw [he0, he1, he2]
          exact hM.2.2.1 (ψ ⟨r.val, hLenR ▸ r.isLt⟩)
        · intro r s hrs hrs1 hsr1
          obtain ⟨hr0, hr1, _⟩ := hEdgeR r
          obtain ⟨hs0, hs1, _⟩ := hEdgeR s
          rw [hr0, hr1, hs0, hs1]
          let mr := ψ ⟨r.val, hLenR ▸ r.isLt⟩
          let ms := ψ ⟨s.val, hLenR ▸ s.isLt⟩
          refine hM.2.2.2 mr ms ?_ ?_ ?_
          · intro hEq
            have hfin : (⟨r.val, hLenR ▸ r.isLt⟩ : Fin n) = ⟨s.val, hLenR ▸ s.isLt⟩ :=
              ψ.injective (Fin.ext hEq)
            exact hrs (Fin.mk.inj hfin)
          · intro hEq
            have h1 : ((r.val + 1) % n + u) % n = (s.val + u) % n := by
              rw [hShiftNext r.val 1]
              exact hEq
            have hfin : (⟨(r.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
                ⟨s.val, hLenR ▸ s.isLt⟩ := ψ.injective (Fin.ext h1)
            have hval : (r.val + 1) % n = s.val := Fin.mk.inj hfin
            rw [← hLenR] at hval
            exact hrs1 hval
          · intro hEq
            have h1 : ((s.val + 1) % n + u) % n = (r.val + u) % n := by
              rw [hShiftNext s.val 1]
              exact hEq
            have hfin : (⟨(s.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
                ⟨r.val, hLenR ▸ r.isLt⟩ := ψ.injective (Fin.ext h1)
            have hval : (s.val + 1) % n = r.val := Fin.mk.inj hfin
            rw [← hLenR] at hval
            exact hsr1 hval
      have hEdgeSetR : polyEdgeSet2D R = polyEdgeSet2D M := by
        ext p
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        constructor
        · rintro ⟨r, hp⟩
          obtain ⟨he0, he1, _⟩ := hEdgeR r
          rw [he0, he1] at hp
          exact ⟨ψ ⟨r.val, hLenR ▸ r.isLt⟩, hp⟩
        · rintro ⟨m, hp⟩
          let r0 : Fin n := ψ.symm m
          let r : Fin R.length := ⟨r0.val, hLenR.symm ▸ r0.isLt⟩
          obtain ⟨he0, he1, _⟩ := hEdgeR r
          have hm_eq : ψ ⟨r.val, hLenR ▸ r.isLt⟩ = m := ψ.apply_symm_apply m
          refine ⟨r, ?_⟩
          rw [he0, he1]
          simpa only [hm_eq] using hp
      have hwRayR : ∀ x : ℝ × ℝ, wRay R x = wRay M x := by
        intro x
        unfold wRay
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        let eAll : Fin R.length ≃ Fin n := {
          toFun := fun r => ψ ⟨r.val, hLenR ▸ r.isLt⟩
          invFun := fun m => ⟨(ψ.symm m).val, hLenR.symm ▸ (ψ.symm m).isLt⟩
          left_inv := fun r => by
            apply Fin.ext
            change (ψ.symm (ψ ⟨r.val, hLenR ▸ r.isLt⟩)).val = r.val
            rw [ψ.symm_apply_apply]
          right_inv := fun m => by
            apply Fin.ext
            change (ψ ⟨(ψ.symm m).val, _⟩).val = m.val
            rw [Fin.eta, ψ.apply_symm_apply]
        }
        rw [← Equiv.sum_comp eAll]
        refine Finset.sum_congr rfl fun r _ => ?_
        obtain ⟨he0, he1, _⟩ := hEdgeR r
        change edgeCrossInt (R[r.val]'r.isLt)
            (R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) x =
          edgeCrossInt (M[(ψ ⟨r.val, hLenR ▸ r.isLt⟩).val]'_)
            (M[((ψ ⟨r.val, hLenR ▸ r.isLt⟩).val + 1) % n]'_) x
        rw [he0, he1]
      have hPairR : ∀ m : Fin n, ∃ r : Fin R.length,
          ({M[m.val]'m.isLt, M[(m.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} : Set (ℝ × ℝ)) =
          ({R[r.val]'r.isLt, R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Set (ℝ × ℝ)) := by
        intro m
        let r0 : Fin n := ψ.symm m
        let r : Fin R.length := ⟨r0.val, hLenR.symm ▸ r0.isLt⟩
        obtain ⟨he0, he1, _⟩ := hEdgeR r
        have hm_eq : ψ ⟨r.val, hLenR ▸ r.isLt⟩ = m := ψ.apply_symm_apply m
        refine ⟨r, ?_⟩
        rw [he0, he1]
        simp only [hm_eq]
      exact ⟨hLenR, hGetR, hNodupR, hMemR, hSimpR, hEdgeSetR, hwRayR, hPairR⟩
    refine ⟨hPolyNodup, hRotProps, ?_⟩
    intro Q hSimple
    have hQNodup : Q.Nodup := hPolyNodup Q hSimple
    refine ⟨hQNodup, ?_⟩
    set n := Q.length
    have hn3 : 3 ≤ n := hSimple.1
    have hn_pos : 0 < n := by omega
    let φ_fun : Fin n → Fin n := fun r => ⟨n - 1 - (r.val + 1) % n, by omega⟩
    have hφ_next : ∀ r : Fin n, ((φ_fun r).val + 1) % n = n - 1 - r.val := by
      intro r
      dsimp only [φ_fun]
      by_cases hlt : r.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt, show n - 1 - (r.val + 1) + 1 = n - 1 - r.val by omega,
          Nat.mod_eq_of_lt (by omega)]
      · have hr_last : r.val + 1 = n := by omega
        rw [hr_last, Nat.mod_self, Nat.sub_zero, show n - 1 + 1 = n by omega, Nat.mod_self]
        omega
    have hφ_inv : ∀ r : Fin n, φ_fun (φ_fun r) = r := by
      intro r
      apply Fin.ext
      change n - 1 - ((φ_fun r).val + 1) % n = r.val
      rw [hφ_next r]
      omega
    let φ : Fin n ≃ Fin n := {
      toFun := φ_fun
      invFun := φ_fun
      left_inv := hφ_inv
      right_inv := hφ_inv
    }
    let Q_rev := Q.reverse
    have hLenRev : Q_rev.length = n := List.length_reverse
    have hEdgeRev : ∀ r : Fin Q_rev.length,
        let m : Fin n := φ ⟨r.val, hLenRev ▸ r.isLt⟩
        Q_rev[r.val]'r.isLt = Q[(m.val + 1) % n]'(Nat.mod_lt _ hn_pos) ∧
        Q_rev[(r.val + 1) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
          Q[m.val]'m.isLt := by
      intro r
      dsimp only [Q_rev]
      rw [List.getElem_reverse, List.getElem_reverse]
      refine ⟨?_, ?_⟩
      · congr 1
        change n - 1 - r.val = ((φ_fun ⟨r.val, hLenRev ▸ r.isLt⟩).val + 1) % n
        exact (hφ_next ⟨r.val, hLenRev ▸ r.isLt⟩).symm
      · congr 1
        change n - 1 - (r.val + 1) % Q_rev.length = (φ_fun ⟨r.val, hLenRev ▸ r.isLt⟩).val
        dsimp only [φ_fun]
        simp only [hLenRev]
    have hSimpRev : IsSimplePoly2D Q_rev := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro r
        obtain ⟨he0, he1⟩ := hEdgeRev r
        rw [he0, he1]
        exact (hSimple.2.1 (φ ⟨r.val, hLenRev ▸ r.isLt⟩)).symm
      · intro r
        let r1 : Fin Q_rev.length := ⟨(r.val + 1) % Q_rev.length, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
        have hr2_eq : (r.val + 2) % Q_rev.length = (r1.val + 1) % Q_rev.length := by
          dsimp only [r1]
          rw [Nat.mod_add_mod]
        obtain ⟨he0, he1⟩ := hEdgeRev r
        obtain ⟨hf0, hf1⟩ := hEdgeRev r1
        let mr := φ ⟨r.val, hLenRev ▸ r.isLt⟩
        let mr1 := φ ⟨r1.val, hLenRev ▸ r1.isLt⟩
        have hmr1_next : (mr1.val + 1) % n = mr.val := by
          change ((φ_fun ⟨r1.val, hLenRev ▸ r1.isLt⟩).val + 1) % n =
            (φ_fun ⟨r.val, hLenRev ▸ r.isLt⟩).val
          rw [hφ_next]
          dsimp only [φ_fun, r1]
          simp only [hLenRev]
        have hmr1_next2 : (mr1.val + 2) % n = (mr.val + 1) % n := by
          rw [← hmr1_next, Nat.mod_add_mod]
        have hseg1 : segment ℝ (Q_rev[r.val]'r.isLt)
            (Q_rev[(r.val + 1) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) =
            segment ℝ (Q[(mr1.val + 1) % n]'(Nat.mod_lt _ hn_pos))
              (Q[(mr1.val + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
          rw [he0, he1, segment_symm]
          congr 1 <;> congr 1 <;> [exact hmr1_next.symm; exact hmr1_next2.symm]
        have hseg2 : segment ℝ
            (Q_rev[(r.val + 1) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
            (Q_rev[(r.val + 2) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) =
            segment ℝ (Q[mr1.val]'mr1.isLt)
              (Q[(mr1.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
          have h_eq_v2 : Q_rev[(r.val + 2) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
              Q_rev[(r1.val + 1) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r1.isLt)) := by
            congr 1
          rw [h_eq_v2, hf1]
          have h_eq_v1 : Q_rev[(r.val + 1) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
              Q_rev[r1.val]'r1.isLt := rfl
          rw [h_eq_v1, hf0, segment_symm]
        rw [hseg1, hseg2, Set.inter_comm, he1]
        have hsub := hSimple.2.2.1 mr1
        refine Set.Subset.trans hsub ?_
        rw [Set.singleton_subset_iff, Set.mem_singleton_iff]
        congr 1
      · intro r s hrs hrs1 hsr1
        obtain ⟨hr0, hr1⟩ := hEdgeRev r
        obtain ⟨hs0, hs1⟩ := hEdgeRev s
        let mr := φ ⟨r.val, hLenRev ▸ r.isLt⟩
        let ms := φ ⟨s.val, hLenRev ▸ s.isLt⟩
        change Disjoint
          (segment ℝ (Q_rev[r.val]'r.isLt)
            (Q_rev[(r.val + 1) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))
          (segment ℝ (Q_rev[s.val]'s.isLt)
            (Q_rev[(s.val + 1) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))))
        rw [hr0, hr1, hs0, hs1,
          segment_symm ℝ (Q[(mr.val + 1) % n]'(Nat.mod_lt _ hn_pos)) (Q[mr.val]'mr.isLt),
          segment_symm ℝ (Q[(ms.val + 1) % n]'(Nat.mod_lt _ hn_pos)) (Q[ms.val]'ms.isLt)]
        refine hSimple.2.2.2 mr ms ?_ ?_ ?_
        · intro hEq
          have hfin := φ.injective (Fin.ext hEq)
          exact hrs (Fin.mk.inj hfin)
        · intro hEq
          have hEq' : ((φ_fun ⟨r.val, hLenRev ▸ r.isLt⟩).val + 1) % n =
              (φ_fun ⟨s.val, hLenRev ▸ s.isLt⟩).val := hEq
          rw [hφ_next] at hEq'
          dsimp only [φ_fun] at hEq'
          have h2 : (s.val + 1) % n < n := Nat.mod_lt _ hn_pos
          have hr_lt : r.val < n := hLenRev ▸ r.isLt
          have hval : (s.val + 1) % n = r.val := by omega
          rw [← hLenRev] at hval
          exact hsr1 hval
        · intro hEq
          have hEq' : ((φ_fun ⟨s.val, hLenRev ▸ s.isLt⟩).val + 1) % n =
              (φ_fun ⟨r.val, hLenRev ▸ r.isLt⟩).val := hEq
          rw [hφ_next] at hEq'
          dsimp only [φ_fun] at hEq'
          have h2 : (r.val + 1) % n < n := Nat.mod_lt _ hn_pos
          have hs_lt : s.val < n := hLenRev ▸ s.isLt
          have hval : (r.val + 1) % n = s.val := by omega
          rw [← hLenRev] at hval
          exact hrs1 hval
    have hEdgeSetRev : polyEdgeSet2D Q_rev = polyEdgeSet2D Q := by
      ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨r, hp⟩
        obtain ⟨he0, he1⟩ := hEdgeRev r
        rw [he0, he1, segment_symm] at hp
        exact ⟨φ ⟨r.val, hLenRev ▸ r.isLt⟩, hp⟩
      · rintro ⟨m, hp⟩
        let r0 : Fin n := φ m
        let r : Fin Q_rev.length := ⟨r0.val, hLenRev.symm ▸ r0.isLt⟩
        obtain ⟨he0, he1⟩ := hEdgeRev r
        have hm_eq : φ ⟨r.val, hLenRev ▸ r.isLt⟩ = m := hφ_inv m
        refine ⟨r, ?_⟩
        rw [he0, he1, segment_symm]
        simpa only [hm_eq] using hp
    have hwRayRev : ∀ x : ℝ × ℝ, wRay Q_rev x = -wRay Q x := by
      intro x
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      let eRev : Fin Q_rev.length ≃ Fin n := {
        toFun := fun r => φ ⟨r.val, hLenRev ▸ r.isLt⟩
        invFun := fun m => ⟨(φ m).val, hLenRev.symm ▸ (φ m).isLt⟩
        left_inv := fun r => by
          apply Fin.ext
          change (φ_fun (φ_fun ⟨r.val, hLenRev ▸ r.isLt⟩)).val = r.val
          rw [hφ_inv]
        right_inv := fun m => by
          apply Fin.ext
          change (φ_fun ⟨(φ_fun m).val, _⟩).val = m.val
          rw [Fin.eta, hφ_inv]
      }
      rw [← Equiv.sum_comp eRev, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      obtain ⟨he0, he1⟩ := hEdgeRev r
      change edgeCrossInt (Q_rev[r.val]'r.isLt)
          (Q_rev[(r.val + 1) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) x =
        -edgeCrossInt (Q[(φ ⟨r.val, hLenRev ▸ r.isLt⟩).val]'_)
          (Q[((φ ⟨r.val, hLenRev ▸ r.isLt⟩).val + 1) % n]'_) x
      rw [he0, he1, hWind.1]
    have hPairRev : ∀ m : Fin n, ∃ r : Fin Q_rev.length,
        ({Q[m.val]'m.isLt, Q[(m.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} : Set (ℝ × ℝ)) =
        ({Q_rev[r.val]'r.isLt, Q_rev[(r.val + 1) % Q_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Set (ℝ × ℝ)) := by
      intro m
      let r0 : Fin n := φ m
      let r : Fin Q_rev.length := ⟨r0.val, hLenRev.symm ▸ r0.isLt⟩
      obtain ⟨he0, he1⟩ := hEdgeRev r
      have hm_eq : φ ⟨r.val, hLenRev ▸ r.isLt⟩ = m := hφ_inv m
      refine ⟨r, ?_⟩
      rw [he0, he1, Set.pair_comm]
      simp only [hm_eq]
    obtain ⟨ε₀, tris₀, hPT₀, _⟩ := hPoly2D.1 Q hSimple
    obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 Q hSimple ⟨0, hn_pos⟩
    let a0 := Q[0]'hn_pos
    let b0 := Q[(0 + 1) % Q.length]'(Nat.mod_lt _ hn_pos)
    let mid0 := (1 / 2 : ℝ) • a0 + (1 / 2 : ℝ) • b0
    let nL0 := (-(b0.2 - a0.2), b0.1 - a0.1)
    let x_pos : ℝ × ℝ := mid0 + (δ₀ / 2) • nL0
    let x_neg : ℝ × ℝ := mid0 - (δ₀ / 2) • nL0
    obtain ⟨hx_pos_out, hx_neg_out, hw_jump⟩ :
        x_pos ∉ polyEdgeSet2D Q ∧ x_neg ∉ polyEdgeSet2D Q ∧ wRay Q x_pos - wRay Q x_neg = 1 :=
      hJump (δ₀ / 2) (by linarith) (by linarith)
    have hw_pos_cases := (hPT₀.2.2.2.2.1 x_pos hx_pos_out).2
    have hw_neg_cases := (hPT₀.2.2.2.2.1 x_neg hx_neg_out).2
    have hExistsCCW : ∃ (Q_ccw : List (ℝ × ℝ)),
        Q_ccw.length = n ∧
        IsSimplePoly2D Q_ccw ∧
        (∀ v : ℝ × ℝ, v ∈ Q_ccw ↔ v ∈ Q) ∧
        polyEdgeSet2D Q_ccw = polyEdgeSet2D Q ∧
        (∀ m : Fin n, ∃ r : Fin Q_ccw.length,
          ({Q[m.val]'m.isLt, Q[(m.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} : Set (ℝ × ℝ)) =
          ({Q_ccw[r.val]'r.isLt, Q_ccw[(r.val + 1) % Q_ccw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Set (ℝ × ℝ))) ∧
        (∃ x₀ : ℝ × ℝ, x₀ ∉ polyEdgeSet2D Q_ccw ∧ wRay Q_ccw x₀ = 1) := by
      rcases hPT₀.1 with rfl | rfl
      · refine ⟨Q, rfl, hSimple, fun _ => Iff.rfl, rfl, fun m => ⟨m, rfl⟩,
          ⟨x_pos, hx_pos_out, by omega⟩⟩
      · refine ⟨Q_rev, hLenRev, hSimpRev, fun v => List.mem_reverse, hEdgeSetRev, hPairRev,
          ⟨x_neg, ?_, ?_⟩⟩
        · rw [hEdgeSetRev]
          exact hx_neg_out
        · rw [hwRayRev]
          omega
    obtain ⟨Q_ccw, hLenC, hSimpC, hMemC, hEdgeSetC, hPairC, x₀, hx₀_out, hx₀_w⟩ := hExistsCCW
    have hPosC : 0 < Q_ccw.length := by omega
    have hUnivNe : (Finset.univ : Finset (Fin Q_ccw.length)).Nonempty :=
      ⟨⟨0, hPosC⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin Q_ccw.length)) (fun i => (Q_ccw[i.val]'i.isLt).1) hUnivNe
    let S_tie : Finset (Fin Q_ccw.length) :=
      Finset.univ.filter (fun i => (Q_ccw[i.val]'i.isLt).1 = (Q_ccw[i₀.val]'i₀.isLt).1)
    have hTieNe : S_tie.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨i_min, hi_min_mem, hi_min_y⟩ := Finset.exists_min_image
      S_tie (fun i => (Q_ccw[i.val]'i.isLt).2) hTieNe
    have hi_min_x_eq : (Q_ccw[i_min.val]'i_min.isLt).1 = (Q_ccw[i₀.val]'i₀.isLt).1 :=
      (Finset.mem_filter.mp hi_min_mem).2
    have hi_min_lex : ∀ j : Fin Q_ccw.length,
        (Q_ccw[i_min.val]'i_min.isLt).1 ≤ (Q_ccw[j.val]'j.isLt).1 ∧
        ((Q_ccw[j.val]'j.isLt).1 = (Q_ccw[i_min.val]'i_min.isLt).1 →
          (Q_ccw[i_min.val]'i_min.isLt).2 ≤ (Q_ccw[j.val]'j.isLt).2) := by
      intro j
      refine ⟨?_, ?_⟩
      · rw [hi_min_x_eq]
        exact hi₀_min j (Finset.mem_univ j)
      · intro hjx
        refine hi_min_y j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩)
        rw [hjx, hi_min_x_eq]
    obtain ⟨hLen'', hGet'', hNodup'', hMem'', hSimp'', hEdgeSet'', hwRay'', hPair''⟩ :=
      hRotProps Q_ccw i_min.val hSimpC i_min.isLt
    set Q'' := rotList2D Q_ccw i_min.val
    have hLen3'' : 3 ≤ Q''.length := hSimp''.1
    have hPos'' : 0 < Q''.length := by omega
    have hQ0_eq : Q''[0]'hPos'' = Q_ccw[i_min.val]'i_min.isLt := by
      rw [hGet'' 0 hPos'']
      congr 1
      simp only [Nat.zero_add, Nat.mod_eq_of_lt i_min.isLt]
    have hAllGe0 : ∀ v ∈ Q'',
        (Q''[0]'hPos'').1 ≤ v.1 ∧ (v.1 = (Q''[0]'hPos'').1 → (Q''[0]'hPos'').2 ≤ v.2) := by
      intro v hv
      have hvC : v ∈ Q_ccw := (hMem'' v).mp hv
      obtain ⟨j_idx, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hvC
      rw [hQ0_eq]
      exact hi_min_lex ⟨j_idx, hj_lt⟩
    have hUnivNe'' : (Finset.univ : Finset (Fin Q''.length)).Nonempty :=
      ⟨⟨0, hPos''⟩, Finset.mem_univ _⟩
    obtain ⟨k_max_fin, _, hk_max_le⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin Q''.length)) (fun r => (Q''[r.val]'r.isLt).1) hUnivNe''
    let k_max := k_max_fin.val
    have hk_max_lt : k_max < Q''.length := k_max_fin.isLt
    have hAllLeMax : ∀ v ∈ Q'', v.1 ≤ (Q''[k_max]'hk_max_lt).1 := by
      intro v hv
      obtain ⟨r_idx, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hv
      exact hk_max_le ⟨r_idx, hr_lt⟩ (Finset.mem_univ _)
    have hSpread : (Q''[0]'hPos'').1 < (Q''[k_max]'hk_max_lt).1 := by
      have hle : (Q''[0]'hPos'').1 ≤ (Q''[k_max]'hk_max_lt).1 :=
        hAllLeMax (Q''[0]'hPos'') (List.getElem_mem hPos'')
      rcases lt_or_eq_of_le hle with hlt | hEqX
      · exact hlt
      · exfalso
        let q₀ := Q''[0]'hPos''
        let q₁ := Q''[1]'(by omega)
        let q_last := Q''[Q''.length - 1]'(by omega)
        have hSameX : ∀ v ∈ Q'', v.1 = q₀.1 ∧ q₀.2 ≤ v.2 := by
          intro v hv
          have hlo := (hAllGe0 v hv).1
          have hhi := hAllLeMax v hv
          have hx : v.1 = q₀.1 := by dsimp only [q₀]; linarith
          exact ⟨hx, (hAllGe0 v hv).2 hx⟩
        obtain ⟨hq1_x, hq1_yle⟩ := hSameX q₁ (List.getElem_mem _)
        obtain ⟨hql_x, hql_yle⟩ := hSameX q_last (List.getElem_mem _)
        have hne01 : q₀ ≠ q₁ := by
          have h := hSimp''.2.1 ⟨0, hPos''⟩
          have hmod : (0 + 1) % Q''.length = 1 := Nat.mod_eq_of_lt (by omega)
          intro heq
          apply h
          calc Q''[0]'hPos'' = q₁ := heq
            _ = Q''[(0 + 1) % Q''.length]'(Nat.mod_lt _ hPos'') := by dsimp only [q₁]; congr 1; exact hmod.symm
        have hne_last0 : q_last ≠ q₀ := by
          have h := hSimp''.2.1 ⟨Q''.length - 1, by omega⟩
          have hmod : (Q''.length - 1 + 1) % Q''.length = 0 := by
            rw [show Q''.length - 1 + 1 = Q''.length by omega, Nat.mod_self]
          intro heq
          apply h
          calc Q''[Q''.length - 1]'(by omega) = q₀ := heq
            _ = Q''[(Q''.length - 1 + 1) % Q''.length]'(Nat.mod_lt _ hPos'') := by dsimp only [q₀]; congr 1; exact hmod.symm
        have hq1_ygt : q₀.2 < q₁.2 := by
          rcases lt_or_eq_of_le hq1_yle with hlt | heq
          · exact hlt
          · exact absurd (Prod.ext hq1_x.symm heq) hne01
        have hql_ygt : q₀.2 < q_last.2 := by
          rcases lt_or_eq_of_le hql_yle with hlt | heq
          · exact hlt
          · exact absurd (Prod.ext hql_x heq.symm) hne_last0
        let y_m : ℝ := min q₁.2 q_last.2
        have hy_gt : q₀.2 < y_m := lt_min hq1_ygt hql_ygt
        have hy_le1 : y_m ≤ q₁.2 := min_le_left _ _
        have hy_lel : y_m ≤ q_last.2 := min_le_right _ _
        let p_m : ℝ × ℝ := (q₀.1, y_m)
        have hp_mem_last : p_m ∈ segment ℝ q_last q₀ := by
          rw [segment_eq_image]
          refine ⟨(q_last.2 - y_m) / (q_last.2 - q₀.2), ⟨?_, ?_⟩, ?_⟩
          · exact div_nonneg (by linarith) (by linarith)
          · rw [div_le_one (by linarith)]
            linarith
          · ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, p_m, hql_x]
              field_simp [show q_last.2 - q₀.2 ≠ 0 by linarith]
              ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, p_m]
              field_simp [show q_last.2 - q₀.2 ≠ 0 by linarith]
              ring
        have hp_mem_01 : p_m ∈ segment ℝ q₀ q₁ := by
          rw [segment_eq_image]
          refine ⟨(y_m - q₀.2) / (q₁.2 - q₀.2), ⟨?_, ?_⟩, ?_⟩
          · exact div_nonneg (by linarith) (by linarith)
          · rw [div_le_one (by linarith)]
            linarith
          · ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, p_m, hq1_x]
              field_simp [show q₁.2 - q₀.2 ≠ 0 by linarith]
              ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, p_m]
              field_simp [show q₁.2 - q₀.2 ≠ 0 by linarith]
              ring
        have hadj := hSimp''.2.2.1 ⟨Q''.length - 1, by omega⟩
        have hmod1 : (Q''.length - 1 + 1) % Q''.length = 0 := by
          rw [show Q''.length - 1 + 1 = Q''.length by omega, Nat.mod_self]
        have hmod2 : (Q''.length - 1 + 2) % Q''.length = 1 := by
          rw [show Q''.length - 1 + 2 = 1 + Q''.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hp_in_inter : p_m ∈
            segment ℝ (Q''[Q''.length - 1]'(by omega))
              (Q''[(Q''.length - 1 + 1) % Q''.length]'(Nat.mod_lt _ hPos'')) ∩
            segment ℝ (Q''[(Q''.length - 1 + 1) % Q''.length]'(Nat.mod_lt _ hPos''))
              (Q''[(Q''.length - 1 + 2) % Q''.length]'(Nat.mod_lt _ hPos'')) := by
          refine ⟨?_, ?_⟩
          · convert hp_mem_last using 2
            congr 1
          · convert hp_mem_01 using 2 <;> congr 1
        have hp_eq : p_m = Q''[(Q''.length - 1 + 1) % Q''.length]'(Nat.mod_lt _ hPos'') :=
          hadj hp_in_inter
        have hp_eq0 : p_m = q₀ := by
          rw [hp_eq]
          congr 1
        have hy_eq : y_m = q₀.2 := congrArg Prod.snd hp_eq0
        linarith
    have hk_max_pos : 1 ≤ k_max := by
      by_contra hk0
      have h0eq : k_max = 0 := by omega
      have hsame : Q''[k_max]'hk_max_lt = Q''[0]'hPos'' := by congr 1
      rw [hsame] at hSpread
      exact lt_irrefl _ hSpread
    refine ⟨Q'', k_max, hLen''.trans hLenC, hNodup'', hSimp'',
      fun v => (hMem'' v).trans (hMemC v),
      hEdgeSet''.trans hEdgeSetC, ?_,
      ⟨x₀, by rwa [hEdgeSet''], by rw [hwRay'']; exact hx₀_w⟩,
      hk_max_pos, hk_max_lt, fun h0 hk => ⟨hSpread, fun v hv => ⟨(hAllGe0 v hv).1, hAllLeMax v hv⟩⟩⟩
    intro m
    obtain ⟨rC, hrC⟩ := hPairC m
    obtain ⟨r'', hr''⟩ := hPair'' rC
    exact ⟨r'', hrC.trans hr''⟩
  
  have hPillar2 :
      ∀ (hRotProps : ∀ (M : List (ℝ × ℝ)) (u : ℕ) (hM : IsSimplePoly2D M), u < M.length →
        let R := rotList2D M u
        R.length = M.length ∧
        (∀ (r : ℕ) (hr : r < R.length),
          R[r]'hr = M[(r + u) % M.length]'(Nat.mod_lt _ (by linarith [hM.1]))) ∧
        R.Nodup ∧
        (∀ v : ℝ × ℝ, v ∈ R ↔ v ∈ M) ∧
        IsSimplePoly2D R ∧
        polyEdgeSet2D R = polyEdgeSet2D M ∧
        (∀ x : ℝ × ℝ, wRay R x = wRay M x))
      (Q'' : List (ℝ × ℝ)) (k_max : ℕ)
      (hSimp'' : IsSimplePoly2D Q'')
      (hBound'' : ∀ p ∈ Q'', |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2)
      (hk_lo : 1 ≤ k_max)
      (hk_hi : k_max < Q''.length)
      (h0 : 0 < Q''.length)
      (hSpread : (Q''[0]'h0).1 < (Q''[k_max]'hk_hi).1)
      (hXBound : ∀ v ∈ Q'', (Q''[0]'h0).1 ≤ v.1 ∧ v.1 ≤ (Q''[k_max]'hk_hi).1),
      let y_L := (Q''[0]'h0).2
      let y_R := (Q''[k_max]'hk_hi).2
      let B_verts : List (ℝ × ℝ) :=
        [(-R₀, -R₀), (R₀, -R₀), (R₀, R₀), (-R₀, R₀), (-R₀, y_L), (R₀, y_R)]
      ∃ (P_bot P_top : List (ℝ × ℝ)),
        IsSimplePoly2D P_bot ∧
        IsSimplePoly2D P_top ∧
        (∀ v ∈ P_bot, v ∈ Q'' ∨ v ∈ B_verts) ∧
        (∀ v ∈ P_top, v ∈ Q'' ∨ v ∈ B_verts) ∧
        (∃ x₁ : ℝ × ℝ, x₁ ∉ polyEdgeSet2D P_bot ∧ wRay P_bot x₁ = 1) ∧
        (∃ x₂ : ℝ × ℝ, x₂ ∉ polyEdgeSet2D P_top ∧ wRay P_top x₂ = 1) ∧
        (∀ x : ℝ × ℝ, wRay Q'' x + wRay P_bot x + wRay P_top x = wRay (squareLoop2D R₀) x) ∧
        (let P : Fin 3 → List (ℝ × ℝ) := ![Q'', P_bot, P_top]
         ∀ a b : Fin 3, a ≠ b → ∀ z ∈ polyEdgeSet2D (P a) ∩ polyEdgeSet2D (P b),
           (z ∈ P a ∧ z ∈ P b) ∨
           ∃ (i : Fin (P a).length) (j : Fin (P b).length),
             z ∈ segment ℝ ((P a)[i.val]'i.isLt)
                   ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
             segment ℝ ((P a)[i.val]'i.isLt)
                 ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
               segment ℝ ((P b)[j.val]'j.isLt)
                 ((P b)[(j.val + 1) % (P b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
    clear hPillar1 hPoly2D Q hSimple hBound
    have hCvx1D :
        (∀ (a b m θ : ℝ), m ≤ a → m ≤ b → 0 ≤ θ → θ ≤ 1 → m ≤ (1 - θ) * a + θ * b) ∧
        (∀ (a b M θ : ℝ), a ≤ M → b ≤ M → 0 ≤ θ → θ ≤ 1 → (1 - θ) * a + θ * b ≤ M) ∧
        (∀ (a b M θ : ℝ), |a| < M → |b| < M → 0 ≤ θ → θ ≤ 1 → |(1 - θ) * a + θ * b| < M) ∧
        (∀ (a b θ : ℝ), a < b → 0 ≤ θ → θ ≤ 1 → b ≤ (1 - θ) * a + θ * b → θ = 1) ∧
        (∀ (a b θ : ℝ), a < b → 0 ≤ θ → θ ≤ 1 → (1 - θ) * a + θ * b ≤ a → θ = 0) := by
      clear hWind R₀ hR₀
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a b m θ ha hb hθ0 hθ1
        have h1 : 0 ≤ (1 - θ) * (a - m) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ θ * (b - m) := mul_nonneg hθ0 (by linarith)
        linarith
      · intro a b M θ ha hb hθ0 hθ1
        have h1 : 0 ≤ (1 - θ) * (M - a) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ θ * (M - b) := mul_nonneg hθ0 (by linarith)
        linarith
      · intro a b M θ ha hb hθ0 hθ1
        rcases abs_lt.mp ha with ⟨ha1, ha2⟩
        rcases abs_lt.mp hb with ⟨hb1, hb2⟩
        refine abs_lt.mpr ⟨?_, ?_⟩
        · have h1 : 0 ≤ (1 - θ) * (a + M) := mul_nonneg (by linarith) (by linarith)
          have h2 : 0 ≤ θ * (b + M) := mul_nonneg hθ0 (by linarith)
          rcases eq_or_lt_of_le hθ0 with rfl | hpos
          · linarith
          · have h3 : 0 < θ * (b + M) := mul_pos hpos (by linarith)
            linarith
        · have h1 : 0 ≤ (1 - θ) * (M - a) := mul_nonneg (by linarith) (by linarith)
          have h2 : 0 ≤ θ * (M - b) := mul_nonneg hθ0 (by linarith)
          rcases eq_or_lt_of_le hθ0 with rfl | hpos
          · linarith
          · have h3 : 0 < θ * (M - b) := mul_pos hpos (by linarith)
            linarith
      · intro a b θ hab hθ0 hθ1 hge
        have h1 : (1 - θ) * (b - a) ≤ 0 := by linarith
        have h2 : 0 ≤ (1 - θ) * (b - a) := mul_nonneg (by linarith) (by linarith)
        have h3 : (1 - θ) * (b - a) = 0 := le_antisymm h1 h2
        have h4 : 1 - θ = 0 := (mul_eq_zero.mp h3).resolve_right (by linarith)
        linarith
      · intro a b θ hab hθ0 hθ1 hle
        have h1 : θ * (b - a) ≤ 0 := by linarith
        have h2 : 0 ≤ θ * (b - a) := mul_nonneg hθ0 (by linarith)
        have h3 : θ * (b - a) = 0 := le_antisymm h1 h2
        exact (mul_eq_zero.mp h3).resolve_right (by linarith)
    intro hRotProps Q'' k_max hSimp'' hBound'' hk_lo hk_hi h0 hSpread hXBound
    dsimp only
    have hSegNeg : ∀ a b p : ℝ × ℝ, p ∈ segment ℝ (-a) (-b) ↔ -p ∈ segment ℝ a b := by
      intro a b p
      rw [segment_eq_image, segment_eq_image]
      constructor
      · rintro ⟨θ, hθ, hp⟩
        refine ⟨θ, hθ, ?_⟩
        dsimp only at hp ⊢
        ext
        · have h1 := congrArg Prod.fst hp
          simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg, smul_eq_mul] at h1 ⊢
          linarith
        · have h2 := congrArg Prod.snd hp
          simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_eq_mul] at h2 ⊢
          linarith
      · rintro ⟨θ, hθ, hp⟩
        refine ⟨θ, hθ, ?_⟩
        dsimp only at hp ⊢
        ext
        · have h1 := congrArg Prod.fst hp
          simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg, smul_eq_mul] at h1 ⊢
          linarith
        · have h2 := congrArg Prod.snd hp
          simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_eq_mul] at h2 ⊢
          linarith
    have hNegSimple : ∀ L : List (ℝ × ℝ), IsSimplePoly2D L → IsSimplePoly2D (L.map (fun p => -p)) := by
      intro L hL
      have hL3 : 3 ≤ L.length := hL.1
      have hlen : (L.map (fun p => -p)).length = L.length := List.length_map _
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i
        let i' : Fin L.length := ⟨i.val, hlen ▸ i.isLt⟩
        simp only [List.getElem_map, hlen]
        intro heq
        exact hL.2.1 i' (neg_inj.mp heq)
      · intro i p hp
        let i' : Fin L.length := ⟨i.val, hlen ▸ i.isLt⟩
        simp only [List.getElem_map, hlen, Set.mem_inter_iff, Set.mem_singleton_iff] at hp ⊢
        rw [hSegNeg, hSegNeg] at hp
        have hnp : -p = L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) :=
          hL.2.2.1 i' hp
        exact neg_inj.mp (by rw [hnp, neg_neg])
      · intro i j hij hij1 hji1
        let i' : Fin L.length := ⟨i.val, hlen ▸ i.isLt⟩
        let j' : Fin L.length := ⟨j.val, hlen ▸ j.isLt⟩
        rw [Set.disjoint_left]
        intro p hpi hpj
        simp only [List.getElem_map, hlen] at hpi hpj
        rw [hSegNeg] at hpi hpj
        have hij1' : (i'.val + 1) % L.length ≠ j'.val := by simpa only [hlen] using hij1
        have hji1' : (j'.val + 1) % L.length ≠ i'.val := by simpa only [hlen] using hji1
        exact Set.disjoint_left.mp (hL.2.2.2 i' j' hij hij1' hji1') hpi hpj
    have hVertEdgeFaith : ∀ (M : List (ℝ × ℝ)), IsSimplePoly2D M →
        ∀ (i j : Fin M.length),
          M[i.val]'i.isLt ∈
            segment ℝ (M[j.val]'j.isLt)
              (M[(j.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
          i.val = j.val ∨ i.val = (j.val + 1) % M.length := by
      intro M hM i j hmem
      by_contra hnot
      rcases not_or.mp hnot with ⟨hij, hij_nxt⟩
      by_cases hi_nxt : (i.val + 1) % M.length = j.val
      · have hmod2 : ((i.val + 1) % M.length + 1) % M.length = (i.val + 2) % M.length :=
          Nat.mod_add_mod _ _ _
        have hmem2 : M[i.val]'i.isLt ∈
            segment ℝ (M[(i.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (M[(i.val + 2) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
          convert hmem using 2
          · congr 1
          · congr 1
            rw [← hmod2, hi_nxt]
        have heq := hM.2.2.1 i ⟨left_mem_segment ℝ _ _, hmem2⟩
        exact hM.2.1 i heq
      · exact Set.disjoint_left.mp (hM.2.2.2 i j hij hi_nxt (Ne.symm hij_nxt))
          (left_mem_segment ℝ _ _) hmem
    have hQuadChainSpec : ∀ (a₀ a₁ a₂ a₃ : ℝ × ℝ) (M : List (ℝ × ℝ)) (k : ℕ)
        (hk_lo_M : 1 ≤ k) (hk_M : k < M.length) (h0_M : 0 < M.length),
        let B := [a₀, a₁, a₂, a₃] ++ (M.take (k + 1)).reverse
        B.length = k + 5 ∧
        (∀ (r : ℕ) (hr : r < B.length),
          (r = 0 → B[r]'hr = a₀) ∧
          (r = 1 → B[r]'hr = a₁) ∧
          (r = 2 → B[r]'hr = a₂) ∧
          (r = 3 → B[r]'hr = a₃) ∧
          (∀ hge : 4 ≤ r, B[r]'hr = M[k + 4 - r]'(by omega))) ∧
        (∀ (r : Fin B.length),
          let cur := B[r.val]'r.isLt
          let nxt := B[(r.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
          (r.val = 0 → cur = a₀ ∧ nxt = a₁) ∧
          (r.val = 1 → cur = a₁ ∧ nxt = a₂) ∧
          (r.val = 2 → cur = a₂ ∧ nxt = a₃) ∧
          (r.val = 3 → cur = a₃ ∧ nxt = M[k]'hk_M) ∧
          (∀ (hge : 4 ≤ r.val) (hlt : r.val < k + 4),
            cur = M[k + 4 - r.val]'(by omega) ∧ nxt = M[k + 3 - r.val]'(by omega)) ∧
          (r.val = k + 4 → cur = M[0]'h0_M ∧ nxt = a₀)) ∧
        (∀ v ∈ B, v = a₀ ∨ v = a₁ ∨ v = a₂ ∨ v = a₃ ∨ v ∈ M) ∧
        (a₀ ∈ B ∧ a₁ ∈ B ∧ a₂ ∈ B ∧ a₃ ∈ B ∧ M[0]'h0_M ∈ B ∧ M[k]'hk_M ∈ B) ∧
        (∀ x : ℝ × ℝ,
          wRay B x =
            edgeCrossInt a₀ a₁ x + edgeCrossInt a₁ a₂ x + edgeCrossInt a₂ a₃ x +
            edgeCrossInt a₃ (M[k]'hk_M) x + edgeCrossInt (M[0]'h0_M) a₀ x -
            ∑ m : Fin k,
              edgeCrossInt (M[m.val]'(by omega)) (M[m.val + 1]'(by omega)) x) := by
      intro a₀ a₁ a₂ a₃ M k hk_lo_M hk_M h0_M
      dsimp only
      have htake_len : (M.take (k + 1)).length = k + 1 := by
        rw [List.length_take]
        omega
      have hrev_len : (M.take (k + 1)).reverse.length = k + 1 := by
        rw [List.length_reverse, htake_len]
      have hLenB : ([a₀, a₁, a₂, a₃] ++ (M.take (k + 1)).reverse).length = k + 5 := by
        rw [List.length_append, hrev_len]
        simp only [List.length_cons, List.length_nil]
        omega
      have hGetB : ∀ (r : ℕ) (hr : r < ([a₀, a₁, a₂, a₃] ++ (M.take (k + 1)).reverse).length),
          (r = 0 → ([a₀, a₁, a₂, a₃] ++ (M.take (k + 1)).reverse)[r]'hr = a₀) ∧
          (r = 1 → ([a₀, a₁, a₂, a₃] ++ (M.take (k + 1)).reverse)[r]'hr = a₁) ∧
          (r = 2 → ([a₀, a₁, a₂, a₃] ++ (M.take (k + 1)).reverse)[r]'hr = a₂) ∧
          (r = 3 → ([a₀, a₁, a₂, a₃] ++ (M.take (k + 1)).reverse)[r]'hr = a₃) ∧
          (∀ hge : 4 ≤ r,
            ([a₀, a₁, a₂, a₃] ++ (M.take (k + 1)).reverse)[r]'hr = M[k + 4 - r]'(by omega)) := by
        intro r hr
        have hr_lt : r < k + 5 := by omega
        have hpre_len : ([a₀, a₁, a₂, a₃] : List (ℝ × ℝ)).length = 4 := rfl
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl; rw [List.getElem_append_left (by rw [hpre_len]; omega)]; rfl
        · rintro rfl; rw [List.getElem_append_left (by rw [hpre_len]; omega)]; rfl
        · rintro rfl; rw [List.getElem_append_left (by rw [hpre_len]; omega)]; rfl
        · rintro rfl; rw [List.getElem_append_left (by rw [hpre_len]; omega)]; rfl
        · intro hge
          rw [List.getElem_append_right (by rw [hpre_len]; omega),
            List.getElem_reverse, List.getElem_take]
          congr 1
          rw [hpre_len, htake_len]
          omega
      set B := [a₀, a₁, a₂, a₃] ++ (M.take (k + 1)).reverse
      have hEdgeB : ∀ (r : Fin B.length),
          let cur := B[r.val]'r.isLt
          let nxt := B[(r.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
          (r.val = 0 → cur = a₀ ∧ nxt = a₁) ∧
          (r.val = 1 → cur = a₁ ∧ nxt = a₂) ∧
          (r.val = 2 → cur = a₂ ∧ nxt = a₃) ∧
          (r.val = 3 → cur = a₃ ∧ nxt = M[k]'hk_M) ∧
          (∀ (hge : 4 ≤ r.val) (hlt : r.val < k + 4),
            cur = M[k + 4 - r.val]'(by omega) ∧ nxt = M[k + 3 - r.val]'(by omega)) ∧
          (r.val = k + 4 → cur = M[0]'h0_M ∧ nxt = a₀) := by
        intro r
        have hr_lt : r.val < k + 5 := hLenB ▸ r.isLt
        have hposB : 0 < B.length := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hr0
          have hm1 : (r.val + 1) % B.length = 1 := by rw [hr0, hLenB]; exact Nat.mod_eq_of_lt (by omega)
          exact ⟨(hGetB r.val r.isLt).1 hr0,
            (hGetB ((r.val + 1) % B.length) (Nat.mod_lt _ hposB)).2.1 hm1⟩
        · intro hr1
          have hm2 : (r.val + 1) % B.length = 2 := by rw [hr1, hLenB]; exact Nat.mod_eq_of_lt (by omega)
          exact ⟨(hGetB r.val r.isLt).2.1 hr1,
            (hGetB ((r.val + 1) % B.length) (Nat.mod_lt _ hposB)).2.2.1 hm2⟩
        · intro hr2
          have hm3 : (r.val + 1) % B.length = 3 := by rw [hr2, hLenB]; exact Nat.mod_eq_of_lt (by omega)
          exact ⟨(hGetB r.val r.isLt).2.2.1 hr2,
            (hGetB ((r.val + 1) % B.length) (Nat.mod_lt _ hposB)).2.2.2.1 hm3⟩
        · intro hr3
          have hm4 : (r.val + 1) % B.length = 4 := by rw [hr3, hLenB]; exact Nat.mod_eq_of_lt (by omega)
          refine ⟨(hGetB r.val r.isLt).2.2.2.1 hr3, ?_⟩
          rw [(hGetB ((r.val + 1) % B.length) (Nat.mod_lt _ hposB)).2.2.2.2 (by omega)]
          congr 1; omega
        · intro hge hlt
          have hmn : (r.val + 1) % B.length = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          refine ⟨(hGetB r.val r.isLt).2.2.2.2 hge, ?_⟩
          rw [(hGetB ((r.val + 1) % B.length) (Nat.mod_lt _ hposB)).2.2.2.2 (by omega)]
          congr 1; omega
        · intro hr_last
          have hm0 : (r.val + 1) % B.length = 0 := by
            rw [hr_last, hLenB, show k + 4 + 1 = k + 5 by omega, Nat.mod_self]
          refine ⟨?_, (hGetB ((r.val + 1) % B.length) (Nat.mod_lt _ hposB)).1 hm0⟩
          rw [(hGetB r.val r.isLt).2.2.2.2 (by omega)]
          congr 1; omega
      have hMemB : ∀ v ∈ B, v = a₀ ∨ v = a₁ ∨ v = a₂ ∨ v = a₃ ∨ v ∈ M := by
        intro v hv
        dsimp only [B] at hv
        rcases List.mem_append.mp hv with hpre | hsuf
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
          rcases hpre with rfl | rfl | rfl | rfl <;> tauto
        · rw [List.mem_reverse] at hsuf
          exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take hsuf))))
      have hInB : a₀ ∈ B ∧ a₁ ∈ B ∧ a₂ ∈ B ∧ a₃ ∈ B ∧ M[0]'h0_M ∈ B ∧ M[k]'hk_M ∈ B := by
        have h0_in : M[0]'h0_M ∈ B := by
          have h := (hGetB (k + 4) (by omega)).2.2.2.2 (by omega)
          have hidx : M[k + 4 - (k + 4)]'(by omega) = M[0]'h0_M := by congr 1; omega
          rw [hidx] at h
          exact h ▸ List.getElem_mem _
        have hk_in : M[k]'hk_M ∈ B := by
          have h := (hGetB 4 (by omega)).2.2.2.2 (by omega)
          have hidx : M[k + 4 - 4]'(by omega) = M[k]'hk_M := by congr 1
          rw [hidx] at h
          exact h ▸ List.getElem_mem _
        refine ⟨?_, ?_, ?_, ?_, h0_in, hk_in⟩
        · exact (hGetB 0 (by omega)).1 rfl ▸ List.getElem_mem _
        · exact (hGetB 1 (by omega)).2.1 rfl ▸ List.getElem_mem _
        · exact (hGetB 2 (by omega)).2.2.1 rfl ▸ List.getElem_mem _
        · exact (hGetB 3 (by omega)).2.2.2.1 rfl ▸ List.getElem_mem _
      have hwRayB : ∀ x : ℝ × ℝ,
          wRay B x =
            edgeCrossInt a₀ a₁ x + edgeCrossInt a₁ a₂ x + edgeCrossInt a₂ a₃ x +
            edgeCrossInt a₃ (M[k]'hk_M) x + edgeCrossInt (M[0]'h0_M) a₀ x -
            ∑ m : Fin k,
              edgeCrossInt (M[m.val]'(by omega)) (M[m.val + 1]'(by omega)) x := by
        intro x
        unfold wRay
        rw [← Fin.sum_univ_def]
        let g : Fin (k + 5) → ℤ := fun r =>
          let rB : Fin B.length := ⟨r.val, hLenB.symm ▸ r.isLt⟩
          edgeCrossInt (B[rB.val]'rB.isLt)
            (B[(rB.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt rB.isLt))) x
        let eB : Fin B.length ≃ Fin (k + 5) := {
          toFun := fun r => ⟨r.val, hLenB ▸ r.isLt⟩
          invFun := fun r => ⟨r.val, hLenB.symm ▸ r.isLt⟩
          left_inv := fun r => Fin.ext rfl
          right_inv := fun r => Fin.ext rfl
        }
        have hsum_eq : (∑ r : Fin B.length,
            edgeCrossInt (B[r.val]'r.isLt)
              (B[(r.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) x) =
            ∑ r : Fin (k + 5), g r := by
          rw [← Equiv.sum_comp eB]
          refine Finset.sum_congr rfl fun r _ => ?_
          rfl
        rw [hsum_eq]
        let g' : Fin ((4 + k) + 1) → ℤ := fun r => g ⟨r.val, by omega⟩
        have hsum_eq2 : (∑ r : Fin (k + 5), g r) = ∑ r : Fin ((4 + k) + 1), g' r := by
          let e5 : Fin (k + 5) ≃ Fin ((4 + k) + 1) := {
            toFun := fun r => ⟨r.val, by omega⟩
            invFun := fun r => ⟨r.val, by omega⟩
            left_inv := fun r => Fin.ext rfl
            right_inv := fun r => Fin.ext rfl
          }
          rw [← Equiv.sum_comp e5]
          exact Finset.sum_congr rfl fun _ _ => rfl
        rw [hsum_eq2, Fin.sum_univ_castSucc, Fin.sum_univ_add]
        have hlast : g' (Fin.last (4 + k)) = edgeCrossInt (M[0]'h0_M) a₀ x := by
          let rL : Fin B.length := ⟨4 + k, by omega⟩
          have hrL_val : rL.val = k + 4 := by dsimp [rL]; omega
          obtain ⟨he0, he1⟩ := (hEdgeB rL).2.2.2.2.2 hrL_val
          change edgeCrossInt (B[rL.val]'rL.isLt)
            (B[(rL.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt rL.isLt))) x = _
          rw [he0, he1]
        have hfirst4 : (∑ i : Fin 4, g' (Fin.castSucc (Fin.castAdd k i))) =
            edgeCrossInt a₀ a₁ x + edgeCrossInt a₁ a₂ x +
            edgeCrossInt a₂ a₃ x + edgeCrossInt a₃ (M[k]'hk_M) x := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_three]
          let r0 : Fin B.length := ⟨0, by omega⟩
          let r1 : Fin B.length := ⟨1, by omega⟩
          let r2 : Fin B.length := ⟨2, by omega⟩
          let r3 : Fin B.length := ⟨3, by omega⟩
          obtain ⟨h0a, h0b⟩ := (hEdgeB r0).1 rfl
          obtain ⟨h1a, h1b⟩ := (hEdgeB r1).2.1 rfl
          obtain ⟨h2a, h2b⟩ := (hEdgeB r2).2.2.1 rfl
          obtain ⟨h3a, h3b⟩ := (hEdgeB r3).2.2.2.1 rfl
          change edgeCrossInt (B[r0.val]'r0.isLt) (B[(r0.val + 1) % B.length]'_) x +
            (edgeCrossInt (B[r1.val]'r1.isLt) (B[(r1.val + 1) % B.length]'_) x +
             edgeCrossInt (B[r2.val]'r2.isLt) (B[(r2.val + 1) % B.length]'_) x +
             edgeCrossInt (B[r3.val]'r3.isLt) (B[(r3.val + 1) % B.length]'_) x) = _
          rw [h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b]
          ring
        have hchain : (∑ j : Fin k, g' (Fin.castSucc (Fin.natAdd 4 j))) =
            -∑ m : Fin k, edgeCrossInt (M[m.val]'(by omega)) (M[m.val + 1]'(by omega)) x := by
          let revK : Fin k ≃ Fin k := {
            toFun := fun j => ⟨k - 1 - j.val, by omega⟩
            invFun := fun m => ⟨k - 1 - m.val, by omega⟩
            left_inv := fun j => Fin.ext (by dsimp only; omega)
            right_inv := fun m => Fin.ext (by dsimp only; omega)
          }
          rw [← Equiv.sum_comp revK, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          let rj : Fin B.length := ⟨4 + (revK j).val, by
            have : (revK j).val < k := (revK j).isLt
            omega⟩
          have hrj_ge : 4 ≤ rj.val := by dsimp [rj]; omega
          have hrj_lt : rj.val < k + 4 := by
            have : (revK j).val < k := (revK j).isLt
            dsimp [rj]; omega
          obtain ⟨hca, hcb⟩ := (hEdgeB rj).2.2.2.2.1 hrj_ge hrj_lt
          change edgeCrossInt (B[rj.val]'rj.isLt) (B[(rj.val + 1) % B.length]'_) x = _
          rw [hca, hcb, hWind.1]
          have hrev_val : (revK j).val = k - 1 - j.val := rfl
          have hm1 : M[k + 3 - rj.val]'(by omega) = M[j.val]'(by omega) := by
            congr 1; dsimp only [rj]; rw [hrev_val]; omega
          have hm2 : M[k + 4 - rj.val]'(by omega) = M[j.val + 1]'(by omega) := by
            congr 1; dsimp only [rj]; rw [hrev_val]; omega
          rw [hm1, hm2]
        rw [hfirst4, hchain, hlast]
        ring
      exact ⟨hLenB, hGetB, hEdgeB, hMemB, hInB, hwRayB⟩
    have hBotBridgeSimple : ∀ (M : List (ℝ × ℝ)) (k : ℕ)
        (hM : IsSimplePoly2D M)
        (hBM : ∀ p ∈ M, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2)
        (hk_lo_M : 1 ≤ k) (hk_M : k < M.length) (h0_M : 0 < M.length)
        (hSp_M : (M[0]'h0_M).1 < (M[k]'hk_M).1)
        (hXB_M : ∀ v ∈ M, (M[0]'h0_M).1 ≤ v.1 ∧ v.1 ≤ (M[k]'hk_M).1),
        let w_L' : ℝ × ℝ := (-R₀, (M[0]'h0_M).2)
        let w_R' : ℝ × ℝ := (R₀, (M[k]'hk_M).2)
        let SW : ℝ × ℝ := (-R₀, -R₀)
        let SE : ℝ × ℝ := (R₀, -R₀)
        IsSimplePoly2D ([w_L', SW, SE, w_R'] ++ (M.take (k + 1)).reverse) := by
      intro M k hM hBM hk_lo_M hk_M h0_M hSp_M hXB_M
      dsimp only
      let yL := (M[0]'h0_M).2
      let yR := (M[k]'hk_M).2
      let w_L' : ℝ × ℝ := (-R₀, yL)
      let w_R' : ℝ × ℝ := (R₀, yR)
      let SW : ℝ × ℝ := (-R₀, -R₀)
      let SE : ℝ × ℝ := (R₀, -R₀)
      obtain ⟨hLenB, hGetB, hEdgeB, _, _, _⟩ :=
        hQuadChainSpec w_L' SW SE w_R' M k hk_lo_M hk_M h0_M
      set B := [w_L', SW, SE, w_R'] ++ (M.take (k + 1)).reverse
      obtain ⟨hq0_x_abs, hq0_y_abs⟩ := hBM (M[0]'h0_M) (List.getElem_mem _)
      obtain ⟨hqk_x_abs, hqk_y_abs⟩ := hBM (M[k]'hk_M) (List.getElem_mem _)
      rcases abs_lt.mp hq0_x_abs with ⟨hq0_x1, hq0_x2⟩
      rcases abs_lt.mp hq0_y_abs with ⟨hq0_y1, hq0_y2⟩
      rcases abs_lt.mp hqk_x_abs with ⟨hqk_x1, hqk_x2⟩
      rcases abs_lt.mp hqk_y_abs with ⟨hqk_y1, hqk_y2⟩
      have hSegPoly : ∀ p ∈ polyEdgeSet2D M,
          |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ (M[0]'h0_M).1 ≤ p.1 ∧ p.1 ≤ (M[k]'hk_M).1 := by
        intro p hp
        simp only [polyEdgeSet2D, Set.mem_iUnion] at hp
        rcases hp with ⟨i, hp_seg⟩
        rw [segment_eq_image] at hp_seg
        rcases hp_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have h1θ : 0 ≤ 1 - θ := by linarith
        let u := M[i.val]'i.isLt
        let v := M[(i.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        obtain ⟨hu1, hu2⟩ := hBM u (List.getElem_mem _)
        obtain ⟨hv1, hv2⟩ := hBM v (List.getElem_mem _)
        obtain ⟨hux_lo, hux_hi⟩ := hXB_M u (List.getElem_mem _)
        obtain ⟨hvx_lo, hvx_hi⟩ := hXB_M v (List.getElem_mem _)
        dsimp only
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        exact ⟨hCvx1D.2.2.1 u.1 v.1 (R₀ / 2) θ hu1 hv1 hθ0 hθ1,
               hCvx1D.2.2.1 u.2 v.2 (R₀ / 2) θ hu2 hv2 hθ0 hθ1,
               hCvx1D.1 u.1 v.1 (M[0]'h0_M).1 θ hux_lo hvx_lo hθ0 hθ1,
               hCvx1D.2.1 u.1 v.1 (M[k]'hk_M).1 θ hux_hi hvx_hi hθ0 hθ1⟩
      have hSeg0 : ∀ p ∈ segment ℝ w_L' SW, p.1 = -R₀ ∧ -R₀ ≤ p.2 ∧ p.2 ≤ yL := by
        intro p hp
        rw [segment_eq_image] at hp
        rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only [w_L', SW, yL]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        exact ⟨by ring,
          hCvx1D.1 (M[0]'h0_M).2 (-R₀) (-R₀) θ (by linarith) le_rfl hθ0 hθ1,
          hCvx1D.2.1 (M[0]'h0_M).2 (-R₀) (M[0]'h0_M).2 θ le_rfl (by linarith) hθ0 hθ1⟩
      have hSeg1 : ∀ p ∈ segment ℝ SW SE, p.2 = -R₀ ∧ -R₀ ≤ p.1 ∧ p.1 ≤ R₀ := by
        intro p hp
        rw [segment_eq_image] at hp
        rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only [SW, SE]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        exact ⟨by ring,
          hCvx1D.1 (-R₀) R₀ (-R₀) θ le_rfl (by linarith) hθ0 hθ1,
          hCvx1D.2.1 (-R₀) R₀ R₀ θ (by linarith) le_rfl hθ0 hθ1⟩
      have hSeg2 : ∀ p ∈ segment ℝ SE w_R', p.1 = R₀ ∧ -R₀ ≤ p.2 ∧ p.2 ≤ yR := by
        intro p hp
        rw [segment_eq_image] at hp
        rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only [SE, w_R', yR]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        exact ⟨by ring,
          hCvx1D.1 (-R₀) (M[k]'hk_M).2 (-R₀) θ le_rfl (by linarith) hθ0 hθ1,
          hCvx1D.2.1 (-R₀) (M[k]'hk_M).2 (M[k]'hk_M).2 θ (by linarith) le_rfl hθ0 hθ1⟩
      have hSeg3 : ∀ p ∈ segment ℝ w_R' (M[k]'hk_M),
          p.2 = yR ∧ (M[k]'hk_M).1 ≤ p.1 ∧ p.1 ≤ R₀ ∧
          (p.1 ≤ (M[k]'hk_M).1 → p = M[k]'hk_M) ∧
          (R₀ ≤ p.1 → p = w_R') := by
        intro p hp
        rw [segment_eq_image] at hp
        rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only [w_R', yR]
        have hx_eq : ((1 - θ) • (R₀, (M[k]'hk_M).2) + θ • (M[k]'hk_M)).1 =
            (1 - θ) * R₀ + θ * (M[k]'hk_M).1 := by
          simp [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hy_eq : ((1 - θ) • (R₀, (M[k]'hk_M).2) + θ • (M[k]'hk_M)).2 = (M[k]'hk_M).2 := by
          simp [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        refine ⟨hy_eq, ?_, ?_, ?_, ?_⟩
        · rw [hx_eq]; exact hCvx1D.1 R₀ (M[k]'hk_M).1 (M[k]'hk_M).1 θ (by linarith) le_rfl hθ0 hθ1
        · rw [hx_eq]; exact hCvx1D.2.1 R₀ (M[k]'hk_M).1 R₀ θ le_rfl (by linarith) hθ0 hθ1
        · intro hle
          rw [hx_eq] at hle
          have h1 : (1 - θ) * (R₀ - (M[k]'hk_M).1) = 0 :=
            le_antisymm (by linarith) (mul_nonneg (by linarith) (by linarith))
          have hθ_one : θ = 1 := by
            have := (mul_eq_zero.mp h1).resolve_right (by linarith)
            linarith
          rw [hθ_one]; simp
        · intro hge
          rw [hx_eq] at hge
          have h1 : θ * (R₀ - (M[k]'hk_M).1) = 0 :=
            le_antisymm (by linarith) (mul_nonneg hθ0 (by linarith))
          have hθ_zero : θ = 0 := (mul_eq_zero.mp h1).resolve_right (by linarith)
          rw [hθ_zero]; simp
      have hSegLast : ∀ p ∈ segment ℝ (M[0]'h0_M) w_L',
          p.2 = yL ∧ -R₀ ≤ p.1 ∧ p.1 ≤ (M[0]'h0_M).1 ∧
          ((M[0]'h0_M).1 ≤ p.1 → p = M[0]'h0_M) ∧
          (p.1 ≤ -R₀ → p = w_L') := by
        intro p hp
        rw [segment_eq_image] at hp
        rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only [w_L', yL]
        have hx_eq : (((1 : ℝ) - θ) • (M[0]'h0_M) + θ • (-R₀, (M[0]'h0_M).2)).1 =
            ((1 : ℝ) - θ) * (M[0]'h0_M).1 + θ * (-R₀) := by
          simp [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hy_eq : (((1 : ℝ) - θ) • (M[0]'h0_M) + θ • (-R₀, (M[0]'h0_M).2)).2 = (M[0]'h0_M).2 := by
          simp [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        refine ⟨hy_eq, ?_, ?_, ?_, ?_⟩
        · rw [hx_eq]; exact hCvx1D.1 (M[0]'h0_M).1 (-R₀) (-R₀) θ (by linarith) le_rfl hθ0 hθ1
        · rw [hx_eq]; exact hCvx1D.2.1 (M[0]'h0_M).1 (-R₀) (M[0]'h0_M).1 θ le_rfl (by linarith) hθ0 hθ1
        · intro hge
          rw [hx_eq] at hge
          have h1 : θ * ((M[0]'h0_M).1 + R₀) = 0 :=
            le_antisymm (by linarith) (mul_nonneg hθ0 (by linarith))
          have hθ_zero : θ = 0 := (mul_eq_zero.mp h1).resolve_right (by linarith)
          rw [hθ_zero]; simp
        · intro hle
          rw [hx_eq] at hle
          have h1 : ((1 : ℝ) - θ) * ((M[0]'h0_M).1 + R₀) = 0 :=
            le_antisymm (by linarith) (mul_nonneg (by linarith) (by linarith))
          have hθ_one : θ = 1 := by
            have := (mul_eq_zero.mp h1).resolve_right (by linarith)
            linarith
          rw [hθ_one]; simp
      have hChainSegEq : ∀ (r : Fin B.length) (hge : 4 ≤ r.val) (hlt : r.val < k + 4),
          let m : Fin M.length := ⟨k + 3 - r.val, by omega⟩
          segment ℝ (B[r.val]'r.isLt)
            (B[(r.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) =
            segment ℝ (M[m.val]'m.isLt)
              (M[(m.val + 1) % M.length]'(Nat.mod_lt _ h0_M)) := by
        intro r hge hlt m
        obtain ⟨hca, hcb⟩ := (hEdgeB r).2.2.2.2.1 hge hlt
        rw [hca, hcb, segment_symm]
        have hm_nxt : (m.val + 1) % M.length = k + 4 - r.val := by
          dsimp only [m]
          rw [show k + 3 - r.val + 1 = k + 4 - r.val by omega]
          exact Nat.mod_eq_of_lt (by omega)
        congr 1
        congr 1
        exact hm_nxt.symm
      have hChainInPoly : ∀ (r : Fin B.length), 4 ≤ r.val → r.val < k + 4 →
          segment ℝ (B[r.val]'r.isLt)
            (B[(r.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) ⊆
            polyEdgeSet2D M := by
        intro r hge hlt p hp
        rw [hChainSegEq r hge hlt] at hp
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        exact ⟨⟨k + 3 - r.val, by omega⟩, hp⟩
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro r
        have hr_lt : r.val < k + 5 := hLenB ▸ r.isLt
        rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
            (4 ≤ r.val ∧ r.val < k + 4) ∨ r.val = k + 4) with
          hr0 | hr1 | hr2 | hr3 | ⟨hge, hlt⟩ | hrl
        · obtain ⟨ha, hb⟩ := (hEdgeB r).1 hr0
          rw [ha, hb]; intro heq; have h := congrArg Prod.snd heq; dsimp [w_L', SW, yL] at h; linarith
        · obtain ⟨ha, hb⟩ := (hEdgeB r).2.1 hr1
          rw [ha, hb]; intro heq; have h := congrArg Prod.fst heq; dsimp [SW, SE] at h; linarith
        · obtain ⟨ha, hb⟩ := (hEdgeB r).2.2.1 hr2
          rw [ha, hb]; intro heq; have h := congrArg Prod.snd heq; dsimp [SE, w_R', yR] at h; linarith
        · obtain ⟨ha, hb⟩ := (hEdgeB r).2.2.2.1 hr3
          rw [ha, hb]; intro heq; have h := congrArg Prod.fst heq; dsimp [w_R'] at h; linarith
        · obtain ⟨ha, hb⟩ := (hEdgeB r).2.2.2.2.1 hge hlt
          rw [ha, hb]
          let m : Fin M.length := ⟨k + 3 - r.val, by omega⟩
          have hm1 : (m.val + 1) % M.length = k + 4 - r.val := by
            dsimp only [m]
            rw [show k + 3 - r.val + 1 = k + 4 - r.val by omega]
            exact Nat.mod_eq_of_lt (by omega)
          intro heq
          apply hM.2.1 m
          calc M[m.val]'m.isLt = M[k + 4 - r.val]'(by omega) := heq.symm
            _ = M[(m.val + 1) % M.length]'(Nat.mod_lt _ h0_M) := by congr 1; exact hm1.symm
        · obtain ⟨ha, hb⟩ := (hEdgeB r).2.2.2.2.2 hrl
          rw [ha, hb]; intro heq; have h := congrArg Prod.fst heq; dsimp [w_L'] at h; linarith
      · intro r p ⟨hp1, hp2⟩
        have hr_lt : r.val < k + 5 := hLenB ▸ r.isLt
        have hposB : 0 < B.length := by omega
        let r1 : Fin B.length := ⟨(r.val + 1) % B.length, Nat.mod_lt _ hposB⟩
        have hr2_eq : B[(r.val + 2) % B.length]'(Nat.mod_lt _ hposB) =
            B[(r1.val + 1) % B.length]'(Nat.mod_lt _ hposB) := by
          congr 1
          dsimp only [r1]
          exact (Nat.mod_add_mod (r.val + 1) B.length 1).symm
        rw [hr2_eq] at hp2
        change p ∈ segment ℝ (B[r1.val]'r1.isLt)
          (B[(r1.val + 1) % B.length]'(Nat.mod_lt _ hposB)) at hp2
        rw [Set.mem_singleton_iff]
        rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
            (4 ≤ r.val ∧ r.val < k + 3) ∨ r.val = k + 3 ∨ r.val = k + 4) with
          hr0 | hr1 | hr2 | hr3 | ⟨hge, hlt⟩ | hrk3 | hrk4
        · have hr1_val : r1.val = 1 := by dsimp [r1]; rw [hr0, hLenB]; exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨ha0, hb0⟩ := (hEdgeB r).1 hr0
          obtain ⟨ha1, hb1⟩ := (hEdgeB r1).2.1 hr1_val
          rw [ha0, hb0] at hp1; rw [ha1, hb1] at hp2
          have hx := (hSeg0 p hp1).1
          have hy := (hSeg1 p hp2).1
          rw [hb0]; exact Prod.ext hx hy
        · have hr1_val : r1.val = 2 := by dsimp [r1]; rw [hr1, hLenB]; exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨ha1, hb1⟩ := (hEdgeB r).2.1 hr1
          obtain ⟨ha2, hb2⟩ := (hEdgeB r1).2.2.1 hr1_val
          rw [ha1, hb1] at hp1; rw [ha2, hb2] at hp2
          have hy := (hSeg1 p hp1).1
          have hx := (hSeg2 p hp2).1
          rw [hb1]; exact Prod.ext hx hy
        · have hr1_val : r1.val = 3 := by dsimp [r1]; rw [hr2, hLenB]; exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨ha2, hb2⟩ := (hEdgeB r).2.2.1 hr2
          obtain ⟨ha3, hb3⟩ := (hEdgeB r1).2.2.2.1 hr1_val
          rw [ha2, hb2] at hp1; rw [ha3, hb3] at hp2
          have hx := (hSeg2 p hp1).1
          rw [hb2]
          exact (hSeg3 p hp2).2.2.2.2 (by linarith)
        · have hr1_val : r1.val = 4 := by dsimp [r1]; rw [hr3, hLenB]; exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨ha3, hb3⟩ := (hEdgeB r).2.2.2.1 hr3
          rw [ha3, hb3] at hp1
          have hp_poly := hChainInPoly r1 (by omega) (by omega) hp2
          have hx_le := (hSegPoly p hp_poly).2.2.2
          rw [hb3]
          exact (hSeg3 p hp1).2.2.2.1 hx_le
        · have hr1_val : r1.val = r.val + 1 := by
            dsimp [r1]; exact Nat.mod_eq_of_lt (by omega)
          have hp1' := hp1
          have hp2' := hp2
          rw [hChainSegEq r hge (by omega)] at hp1'
          rw [hChainSegEq r1 (by omega) (by omega)] at hp2'
          let m0 : Fin M.length := ⟨k + 3 - (r.val + 1), by omega⟩
          have hm0_r1 : m0.val = k + 3 - r1.val := by dsimp only [m0]; omega
          have hm0_1 : (m0.val + 1) % M.length = k + 3 - r.val := by
            dsimp only [m0]
            rw [show k + 3 - (r.val + 1) + 1 = k + 3 - r.val by omega]
            exact Nat.mod_eq_of_lt (by omega)
          have hm0_2 : (m0.val + 2) % M.length = (k + 3 - r.val + 1) % M.length := by
            rw [← hm0_1, Nat.mod_add_mod]
          have hp_in_M : p ∈
              segment ℝ (M[m0.val]'m0.isLt) (M[(m0.val + 1) % M.length]'(Nat.mod_lt _ h0_M)) ∩
              segment ℝ (M[(m0.val + 1) % M.length]'(Nat.mod_lt _ h0_M))
                (M[(m0.val + 2) % M.length]'(Nat.mod_lt _ h0_M)) := by
            refine ⟨?_, ?_⟩
            · have hv1 : M[m0.val]'m0.isLt = M[k + 3 - r1.val]'(by omega) := by
                congr 1
              have hv2 : M[(m0.val + 1) % M.length]'(Nat.mod_lt _ h0_M) =
                  M[(k + 3 - r1.val + 1) % M.length]'(Nat.mod_lt _ h0_M) := by
                congr 1; dsimp only [m0]; rw [hr1_val]
              rw [hv1, hv2]
              exact hp2'
            · have hv1 : M[(m0.val + 1) % M.length]'(Nat.mod_lt _ h0_M) =
                  M[k + 3 - r.val]'(by omega) := by
                congr 1
              have hv2 : M[(m0.val + 2) % M.length]'(Nat.mod_lt _ h0_M) =
                  M[(k + 3 - r.val + 1) % M.length]'(Nat.mod_lt _ h0_M) := by
                congr 1
              rw [hv1, hv2]
              exact hp1'
          have hp_eq := hM.2.2.1 m0 hp_in_M
          rw [Set.mem_singleton_iff] at hp_eq
          obtain ⟨_, hb⟩ := (hEdgeB r).2.2.2.2.1 hge (by omega)
          rw [hb, hp_eq]
          congr 1
        · have hr1_val : r1.val = k + 4 := by
            dsimp [r1]; rw [hrk3, hLenB]; exact Nat.mod_eq_of_lt (by omega)
          have hp_poly := hChainInPoly r (by omega) (by omega) hp1
          obtain ⟨ha_l, hb_l⟩ := (hEdgeB r1).2.2.2.2.2 hr1_val
          rw [ha_l, hb_l] at hp2
          have hx_ge := (hSegPoly p hp_poly).2.2.1
          change p = B[r1.val]'r1.isLt
          rw [ha_l]
          exact (hSegLast p hp2).2.2.2.1 hx_ge
        · have hr1_val : r1.val = 0 := by
            dsimp [r1]; rw [hrk4, hLenB, show k + 4 + 1 = k + 5 by omega, Nat.mod_self]
          obtain ⟨ha_l, hb_l⟩ := (hEdgeB r).2.2.2.2.2 hrk4
          obtain ⟨ha0, hb0⟩ := (hEdgeB r1).1 hr1_val
          rw [ha_l, hb_l] at hp1; rw [ha0, hb0] at hp2
          have hx := (hSeg0 p hp2).1
          rw [hb_l]
          exact (hSegLast p hp1).2.2.2.2 (by linarith)
      · suffices hLtDisj : ∀ (r s : Fin B.length),
            r.val + 1 < s.val → ¬ (r.val = 0 ∧ s.val = k + 4) →
            Disjoint
              (segment ℝ (B[r.val]'r.isLt)
                (B[(r.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))
              (segment ℝ (B[s.val]'s.isLt)
                (B[(s.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)))) by
          intro i j hij hij1 hji1
          have hi_lt : i.val < k + 5 := hLenB ▸ i.isLt
          have hj_lt : j.val < k + 5 := hLenB ▸ j.isLt
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hi1 : i.val + 1 < j.val := by
              have hm : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              omega
            have hnot0 : ¬ (i.val = 0 ∧ j.val = k + 4) := by
              rintro ⟨hi0, hjk⟩
              apply hji1
              rw [hjk, hi0, hLenB, show k + 4 + 1 = k + 5 by omega, Nat.mod_self]
            exact hLtDisj i j hi1 hnot0
          · refine (hLtDisj j i ?_ ?_).symm
            · have hm : (j.val + 1) % B.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
              omega
            · rintro ⟨hj0, hik⟩
              apply hij1
              rw [hik, hj0, hLenB, show k + 4 + 1 = k + 5 by omega, Nat.mod_self]
        intro r s hrs_gap hnot_wrap
        rw [Set.disjoint_left]
        intro p hpr hps
        have hr_lt : r.val < k + 5 := hLenB ▸ r.isLt
        have hs_lt : s.val < k + 5 := hLenB ▸ s.isLt
        rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
            (4 ≤ r.val ∧ r.val < k + 4)) with hr0 | hr1 | hr2 | hr3 | ⟨hr_ge, hr_lt4⟩
        · obtain ⟨ha0, hb0⟩ := (hEdgeB r).1 hr0
          rw [ha0, hb0] at hpr
          have hpx : p.1 = -R₀ := (hSeg0 p hpr).1
          rcases (by omega : s.val = 2 ∨ s.val = 3 ∨ (4 ≤ s.val ∧ s.val < k + 4)) with
            hs2 | hs3 | ⟨hs_ge, hs_lt4⟩
          · obtain ⟨ha2, hb2⟩ := (hEdgeB s).2.2.1 hs2
            rw [ha2, hb2] at hps
            linarith [(hSeg2 p hps).1]
          · obtain ⟨ha3, hb3⟩ := (hEdgeB s).2.2.2.1 hs3
            rw [ha3, hb3] at hps
            linarith [(hSeg3 p hps).2.1]
          · have hp_poly := hChainInPoly s hs_ge hs_lt4 hps
            linarith [(abs_lt.mp (hSegPoly p hp_poly).1).1]
        · obtain ⟨ha1, hb1⟩ := (hEdgeB r).2.1 hr1
          rw [ha1, hb1] at hpr
          have hpy : p.2 = -R₀ := (hSeg1 p hpr).1
          rcases (by omega : s.val = 3 ∨ (4 ≤ s.val ∧ s.val < k + 4) ∨ s.val = k + 4) with
            hs3 | ⟨hs_ge, hs_lt4⟩ | hsl
          · obtain ⟨ha3, hb3⟩ := (hEdgeB s).2.2.2.1 hs3
            rw [ha3, hb3] at hps
            have hy := (hSeg3 p hps).1
            dsimp [yR] at hy
            linarith
          · have hp_poly := hChainInPoly s hs_ge hs_lt4 hps
            linarith [(abs_lt.mp (hSegPoly p hp_poly).2.1).1]
          · obtain ⟨hal, hbl⟩ := (hEdgeB s).2.2.2.2.2 hsl
            rw [hal, hbl] at hps
            have hy := (hSegLast p hps).1
            dsimp [yL] at hy
            linarith
        · obtain ⟨ha2, hb2⟩ := (hEdgeB r).2.2.1 hr2
          rw [ha2, hb2] at hpr
          have hpx : p.1 = R₀ := (hSeg2 p hpr).1
          rcases (by omega : (4 ≤ s.val ∧ s.val < k + 4) ∨ s.val = k + 4) with
            ⟨hs_ge, hs_lt4⟩ | hsl
          · have hp_poly := hChainInPoly s hs_ge hs_lt4 hps
            linarith [(abs_lt.mp (hSegPoly p hp_poly).1).2]
          · obtain ⟨hal, hbl⟩ := (hEdgeB s).2.2.2.2.2 hsl
            rw [hal, hbl] at hps
            linarith [(hSegLast p hps).2.2.1]
        · obtain ⟨ha3, hb3⟩ := (hEdgeB r).2.2.2.1 hr3
          rw [ha3, hb3] at hpr
          rcases (by omega : (5 ≤ s.val ∧ s.val < k + 4) ∨ s.val = k + 4) with
            ⟨hs_ge5, hs_lt4⟩ | hsl
          · have hp_poly := hChainInPoly s (by omega) hs_lt4 hps
            have hpk : p = M[k]'hk_M := (hSeg3 p hpr).2.2.2.1 (hSegPoly p hp_poly).2.2.2
            rw [hChainSegEq s (by omega) hs_lt4, hpk] at hps
            let ms : Fin M.length := ⟨k + 3 - s.val, by omega⟩
            have hfaith := hVertEdgeFaith M hM ⟨k, hk_M⟩ ms hps
            have hms1 : (ms.val + 1) % M.length = k + 4 - s.val := by
              dsimp only [ms]
              rw [show k + 3 - s.val + 1 = k + 4 - s.val by omega]
              exact Nat.mod_eq_of_lt (by omega)
            dsimp only [ms] at hfaith
            rw [hms1] at hfaith
            omega
          · obtain ⟨hal, hbl⟩ := (hEdgeB s).2.2.2.2.2 hsl
            rw [hal, hbl] at hps
            have hx1 := (hSeg3 p hpr).2.1
            have hx2 := (hSegLast p hps).2.2.1
            linarith
        · rcases (by omega : (4 ≤ s.val ∧ s.val < k + 4) ∨ s.val = k + 4) with
            ⟨hs_ge, hs_lt4⟩ | hsl
          · rw [hChainSegEq r hr_ge hr_lt4] at hpr
            rw [hChainSegEq s hs_ge hs_lt4] at hps
            let mr : Fin M.length := ⟨k + 3 - r.val, by omega⟩
            let ms : Fin M.length := ⟨k + 3 - s.val, by omega⟩
            have hmr1 : (mr.val + 1) % M.length = k + 4 - r.val := by
              dsimp only [mr]
              rw [show k + 3 - r.val + 1 = k + 4 - r.val by omega]
              exact Nat.mod_eq_of_lt (by omega)
            have hms1 : (ms.val + 1) % M.length = k + 4 - s.val := by
              dsimp only [ms]
              rw [show k + 3 - s.val + 1 = k + 4 - s.val by omega]
              exact Nat.mod_eq_of_lt (by omega)
            refine Set.disjoint_left.mp (hM.2.2.2 mr ms ?_ ?_ ?_) hpr hps
            · dsimp only [mr, ms]; omega
            · rw [hmr1]; dsimp only [ms]; omega
            · rw [hms1]; dsimp only [mr]; omega
          · have hp_poly := hChainInPoly r hr_ge hr_lt4 hpr
            obtain ⟨hal, hbl⟩ := (hEdgeB s).2.2.2.2.2 hsl
            rw [hal, hbl] at hps
            have hp0 : p = M[0]'h0_M := (hSegLast p hps).2.2.2.1 (hSegPoly p hp_poly).2.2.1
            rw [hChainSegEq r hr_ge hr_lt4, hp0] at hpr
            let mr : Fin M.length := ⟨k + 3 - r.val, by omega⟩
            have hfaith := hVertEdgeFaith M hM ⟨0, h0_M⟩ mr hpr
            have hmr1 : (mr.val + 1) % M.length = k + 4 - r.val := by
              dsimp only [mr]
              rw [show k + 3 - r.val + 1 = k + 4 - r.val by omega]
              exact Nat.mod_eq_of_lt (by omega)
            dsimp only [mr] at hfaith
            rw [hmr1] at hfaith
            omega
    set n := Q''.length
    have hn3 : 3 ≤ n := hSimp''.1
    let q_min := Q''[0]'h0
    let q_max := Q''[k_max]'hk_hi
    let y_L := q_min.2
    let y_R := q_max.2
    let w_L : ℝ × ℝ := (-R₀, y_L)
    let w_R : ℝ × ℝ := (R₀, y_R)
    let SW : ℝ × ℝ := (-R₀, -R₀)
    let SE : ℝ × ℝ := (R₀, -R₀)
    let NE : ℝ × ℝ := (R₀, R₀)
    let NW : ℝ × ℝ := (-R₀, R₀)
    let B_verts : List (ℝ × ℝ) := [SW, SE, NE, NW, w_L, w_R]
    obtain ⟨hLenRk, hGetRk, _, hMemRk, hSimpRk, hEdgeSetRk, _⟩ :=
      hRotProps Q'' k_max hSimp'' hk_hi
    set R_k := rotList2D Q'' k_max
    have h0_Rk : 0 < R_k.length := by omega
    have hk_top_lo : 1 ≤ n - k_max := by omega
    have hk_top_hi : n - k_max < R_k.length := by omega
    have hRk0 : R_k[0]'h0_Rk = q_max := by
      rw [hGetRk 0 h0_Rk]
      dsimp only [q_max]
      congr 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt hk_hi]
    have hRktop : R_k[n - k_max]'hk_top_hi = q_min := by
      rw [hGetRk (n - k_max) hk_top_hi]
      dsimp only [q_min]
      congr 1
      rw [show n - k_max + k_max = n by omega, Nat.mod_self]
    set P_bot := [w_L, SW, SE, w_R] ++ (Q''.take (k_max + 1)).reverse
    set P_top := [w_R, NE, NW, w_L] ++ (R_k.take (n - k_max + 1)).reverse
    have hSimpBot : IsSimplePoly2D P_bot :=
      hBotBridgeSimple Q'' k_max hSimp'' hBound'' hk_lo hk_hi h0 hSpread hXBound
    have hSimpTop : IsSimplePoly2D P_top := by
      let M_neg := R_k.map (fun p => -p)
      have hLenNeg : M_neg.length = R_k.length := List.length_map _
      have h0_neg : 0 < M_neg.length := by omega
      have hk_neg : n - k_max < M_neg.length := by omega
      have hSimpNeg : IsSimplePoly2D M_neg := hNegSimple R_k hSimpRk
      have hMneg0 : M_neg[0]'h0_neg = -q_max := by
        simp only [M_neg, List.getElem_map, hRk0]
      have hMnegk : M_neg[n - k_max]'hk_neg = -q_min := by
        simp only [M_neg, List.getElem_map, hRktop]
      have hBM_neg : ∀ p ∈ M_neg, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
        have hvQ : v ∈ Q'' := (hMemRk v).mp hv
        obtain ⟨h1, h2⟩ := hBound'' v hvQ
        simpa only [Prod.fst_neg, Prod.snd_neg, abs_neg] using And.intro h1 h2
      have hSp_neg : (M_neg[0]'h0_neg).1 < (M_neg[n - k_max]'hk_neg).1 := by
        rw [hMneg0, hMnegk]
        simp only [Prod.fst_neg]
        linarith
      have hXB_neg : ∀ v ∈ M_neg,
          (M_neg[0]'h0_neg).1 ≤ v.1 ∧ v.1 ≤ (M_neg[n - k_max]'hk_neg).1 := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        have huQ : u ∈ Q'' := (hMemRk u).mp hu
        obtain ⟨h1, h2⟩ := hXBound u huQ
        rw [hMneg0, hMnegk]
        simp only [Prod.fst_neg]
        exact ⟨by linarith, by linarith⟩
      have hSimpBneg := hBotBridgeSimple M_neg (n - k_max) hSimpNeg hBM_neg
        hk_top_lo hk_neg h0_neg hSp_neg hXB_neg
      have hMapEq : P_top =
          (([(-R₀, (M_neg[0]'h0_neg).2), (-R₀, -R₀), (R₀, -R₀),
             (R₀, (M_neg[n - k_max]'hk_neg).2)] ++
            (M_neg.take (n - k_max + 1)).reverse).map (fun p => -p)) := by
        rw [hMneg0, hMnegk, List.map_append, List.map_reverse, ← List.map_take, List.map_map]
        have hid : ((fun p : ℝ × ℝ => -p) ∘ fun p : ℝ × ℝ => -p) = id := by
          funext p; exact neg_neg p
        rw [hid, List.map_id]
        dsimp only [P_top, w_R, NE, NW, w_L, y_R, y_L]
        congr 1
        simp only [List.map_cons, List.map_nil, Prod.neg_mk, neg_neg, Prod.snd_neg]
      rw [hMapEq]
      exact hNegSimple _ hSimpBneg
    obtain ⟨hLenBot, hGetBot, hEdgeBot, hMemBot, hInBot, hwRayBot⟩ :=
      hQuadChainSpec w_L SW SE w_R Q'' k_max hk_lo hk_hi h0
    obtain ⟨hLenTop, hGetTop, hEdgeTop, hMemTop, hInTop, hwRayTop⟩ :=
      hQuadChainSpec w_R NE NW w_L R_k (n - k_max) hk_top_lo hk_top_hi h0_Rk
    have hLenBot' : P_bot.length = k_max + 5 := hLenBot
    have hLenTop' : P_top.length = n - k_max + 5 := hLenTop
    have hVertsBot : ∀ v ∈ P_bot, v ∈ Q'' ∨ v ∈ B_verts := by
      intro v hv
      rcases hMemBot v hv with rfl | rfl | rfl | rfl | hvQ
      · exact Or.inr (by simp [B_verts])
      · exact Or.inr (by simp [B_verts])
      · exact Or.inr (by simp [B_verts])
      · exact Or.inr (by simp [B_verts])
      · exact Or.inl hvQ
    have hVertsTop : ∀ v ∈ P_top, v ∈ Q'' ∨ v ∈ B_verts := by
      intro v hv
      rcases hMemTop v hv with rfl | rfl | rfl | rfl | hvR
      · exact Or.inr (by simp [B_verts])
      · exact Or.inr (by simp [B_verts])
      · exact Or.inr (by simp [B_verts])
      · exact Or.inr (by simp [B_verts])
      · exact Or.inl ((hMemRk v).mp hvR)
    obtain ⟨_, hyL_abs⟩ := hBound'' q_min (List.getElem_mem _)
    obtain ⟨_, hyR_abs⟩ := hBound'' q_max (List.getElem_mem _)
    rcases abs_lt.mp hyL_abs with ⟨hyL_lo, hyL_hi⟩
    rcases abs_lt.mp hyR_abs with ⟨hyR_lo, hyR_hi⟩
    have hwR_on_East : w_R ∈ segment ℝ SE NE := by
      rw [segment_eq_image]
      refine ⟨(y_R + R₀) / (2 * R₀), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_le_one (by linarith)]; linarith
      · dsimp only [SE, NE, w_R]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [show 2 * R₀ ≠ 0 by linarith]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [show 2 * R₀ ≠ 0 by linarith]; ring
    have hwL_on_West : w_L ∈ segment ℝ NW SW := by
      rw [segment_eq_image]
      refine ⟨(R₀ - y_L) / (2 * R₀), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_le_one (by linarith)]; linarith
      · dsimp only [NW, SW, w_L]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [show 2 * R₀ ≠ 0 by linarith]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [show 2 * R₀ ≠ 0 by linarith]; ring
    have hwRaySum : ∀ x : ℝ × ℝ,
        wRay Q'' x + wRay P_bot x + wRay P_top x = wRay (squareLoop2D R₀) x := by
      intro x
      have hQ_split : wRay Q'' x =
          (∑ m : Fin k_max, edgeCrossInt (Q''[m.val]'(by omega)) (Q''[m.val + 1]'(by omega)) x) +
          (∑ m : Fin (n - k_max),
            edgeCrossInt (R_k[m.val]'(by omega)) (R_k[m.val + 1]'(by omega)) x) := by
        unfold wRay
        rw [← Fin.sum_univ_def]
        let fQ : Fin (k_max + (n - k_max)) → ℤ := fun i =>
          edgeCrossInt (Q''[i.val]'(by omega)) (Q''[(i.val + 1) % n]'(Nat.mod_lt _ h0)) x
        let eQ : Fin Q''.length ≃ Fin (k_max + (n - k_max)) := {
          toFun := fun i => ⟨i.val, by omega⟩
          invFun := fun i => ⟨i.val, by omega⟩
          left_inv := fun i => Fin.ext rfl
          right_inv := fun i => Fin.ext rfl
        }
        have h1 : (∑ i : Fin Q''.length,
            edgeCrossInt (Q''[i.val]'i.isLt)
              (Q''[(i.val + 1) % Q''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x) =
            ∑ i : Fin (k_max + (n - k_max)), fQ i := by
          rw [← Equiv.sum_comp eQ]
          exact Finset.sum_congr rfl fun _ _ => rfl
        rw [h1, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [fQ, Fin.castAdd_mk]
          have hm_mod : (m.val + 1) % n = m.val + 1 := Nat.mod_eq_of_lt (by omega)
          congr 2
        · refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [fQ, Fin.natAdd_mk]
          rw [hGetRk m.val (by omega), hGetRk (m.val + 1) (by omega)]
          have hm0 : (m.val + k_max) % n = k_max + m.val := by
            rw [show m.val + k_max = k_max + m.val by omega]
            exact Nat.mod_eq_of_lt (by omega)
          have hm1 : (m.val + 1 + k_max) % n = (k_max + m.val + 1) % n := by
            congr 1; omega
          congr 1 <;> congr 1 <;> [exact hm0.symm; exact hm1.symm]
      have hSq_exp : wRay (squareLoop2D R₀) x =
          edgeCrossInt SE NE x + edgeCrossInt NE NW x +
          edgeCrossInt NW SW x + edgeCrossInt SW SE x := by
        have hl4 : List.finRange 4 =
            [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
        have hlen4 : ([SE, NE, NW, SW] : List (ℝ × ℝ)).length = 4 := rfl
        unfold wRay squareLoop2D
        change ((List.finRange 4).map (fun i =>
          edgeCrossInt (([SE, NE, NW, SW])[i.val]'(by rw [hlen4]; exact i.isLt))
            (([SE, NE, NW, SW])[(i.val + 1) % 4]'(by rw [hlen4]; exact Nat.mod_lt _ (by decide))) x)).sum = _
        rw [hl4]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hg0 : ∀ h, ([SE, NE, NW, SW])[0]'h = SE := fun _ => rfl
        have hg1 : ∀ h, ([SE, NE, NW, SW])[1]'h = NE := fun _ => rfl
        have hg2 : ∀ h, ([SE, NE, NW, SW])[2]'h = NW := fun _ => rfl
        have hg3 : ∀ h, ([SE, NE, NW, SW])[3]'h = SW := fun _ => rfl
        have hm0 : (0 + 1) % 4 = 1 := rfl
        have hm1 : (1 + 1) % 4 = 2 := rfl
        have hm2 : (2 + 1) % 4 = 3 := rfl
        have hm3 : (3 + 1) % 4 = 0 := rfl
        simp only [hm0, hm1, hm2, hm3, hg0, hg1, hg2, hg3]
        ring
      have hb_exp := hwRayBot x
      have ht_exp := hwRayTop x
      rw [hRk0, hRktop] at ht_exp
      have hCancR : edgeCrossInt w_R q_max x + edgeCrossInt q_max w_R x = 0 := by
        rw [hWind.1 w_R q_max x]; ring
      have hCancL : edgeCrossInt q_min w_L x + edgeCrossInt w_L q_min x = 0 := by
        rw [hWind.1 q_min w_L x]; ring
      have hEast : edgeCrossInt SE w_R x + edgeCrossInt w_R NE x = edgeCrossInt SE NE x :=
        hWind.2.1 SE NE w_R x hwR_on_East
      have hWest : edgeCrossInt NW w_L x + edgeCrossInt w_L SW x = edgeCrossInt NW SW x :=
        hWind.2.1 NW SW w_L x hwL_on_West
      change wRay Q'' x + wRay P_bot x + wRay P_top x = wRay (squareLoop2D R₀) x
      rw [hQ_split, hb_exp, ht_exp, hSq_exp]
      dsimp only [q_min, q_max] at hCancR hCancL ⊢
      linarith
    have hWRayZeroAbove : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
        (∀ v ∈ L, x.2 < v.2) → wRay L x = 0 := by
      intro L x hall
      unfold wRay
      rw [← Fin.sum_univ_def]
      refine Finset.sum_eq_zero fun i _ => ?_
      have ha : x.2 < (L[i.val]'i.isLt).2 := hall _ (List.getElem_mem _)
      have hb : x.2 < (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 :=
        hall _ (List.getElem_mem _)
      unfold edgeCrossInt
      have h1 : ¬ ((L[i.val]'i.isLt).2 ≤ x.2 ∧
          x.2 < (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2) := by
        rintro ⟨h, _⟩; linarith
      have h2 : ¬ ((L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 ≤ x.2 ∧
          x.2 < (L[i.val]'i.isLt).2) := by
        rintro ⟨h, _⟩; linarith
      rw [ite_eq_right h1, ite_eq_right h2]
    have hWRayZeroBelow : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
        (∀ v ∈ L, v.2 ≤ x.2) → wRay L x = 0 := by
      intro L x hall
      unfold wRay
      rw [← Fin.sum_univ_def]
      refine Finset.sum_eq_zero fun i _ => ?_
      have ha : (L[i.val]'i.isLt).2 ≤ x.2 := hall _ (List.getElem_mem _)
      have hb : (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 ≤ x.2 :=
        hall _ (List.getElem_mem _)
      unfold edgeCrossInt
      have h1 : ¬ ((L[i.val]'i.isLt).2 ≤ x.2 ∧
          x.2 < (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2) := by
        rintro ⟨_, h⟩; linarith
      have h2 : ¬ ((L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 ≤ x.2 ∧
          x.2 < (L[i.val]'i.isLt).2) := by
        rintro ⟨_, h⟩; linarith
      rw [ite_eq_right h1, ite_eq_right h2]
    let x₁ : ℝ × ℝ := (0, -(3 * R₀ / 4))
    have hx₁_witness : x₁ ∉ polyEdgeSet2D P_bot ∧ wRay P_bot x₁ = 1 := by
      refine ⟨?_, ?_⟩
      · simp only [polyEdgeSet2D, Set.mem_iUnion, not_exists]
        intro r hx₁_seg
        have hr_lt : r.val < k_max + 5 := hLenBot ▸ r.isLt
        rw [segment_eq_image] at hx₁_seg
        rcases hx₁_seg with ⟨θ, ⟨hθ0, hθ1⟩, hpt⟩
        dsimp only [x₁] at hpt
        have hx_pt := congrArg Prod.fst hpt
        have hy_pt := congrArg Prod.snd hpt
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx_pt hy_pt
        rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
            (4 ≤ r.val ∧ r.val < k_max + 4) ∨ r.val = k_max + 4) with
          hr0 | hr1 | hr2 | hr3 | ⟨hge, hlt⟩ | hrl
        · obtain ⟨ha, hb⟩ := (hEdgeBot r).1 hr0
          rw [ha, hb] at hx_pt; dsimp only [w_L, SW] at hx_pt
          have hconst : (1 - θ) * (-R₀) + θ * (-R₀) = -R₀ := by ring
          linarith
        · obtain ⟨ha, hb⟩ := (hEdgeBot r).2.1 hr1
          rw [ha, hb] at hy_pt; dsimp only [SW, SE] at hy_pt
          have hconst : (1 - θ) * (-R₀) + θ * (-R₀) = -R₀ := by ring
          linarith
        · obtain ⟨ha, hb⟩ := (hEdgeBot r).2.2.1 hr2
          rw [ha, hb] at hx_pt; dsimp only [SE, w_R] at hx_pt
          have hconst : (1 - θ) * R₀ + θ * R₀ = R₀ := by ring
          linarith
        · obtain ⟨ha, hb⟩ := (hEdgeBot r).2.2.2.1 hr3
          rw [ha, hb] at hy_pt; dsimp only [w_R, y_R, q_max] at hy_pt hyR_lo
          have hconst : (1 - θ) * (Q''[k_max]'hk_hi).2 + θ * (Q''[k_max]'hk_hi).2 = (Q''[k_max]'hk_hi).2 := by ring
          linarith
        · obtain ⟨ha, hb⟩ := (hEdgeBot r).2.2.2.2.1 hge hlt
          rw [ha, hb] at hy_pt
          have hu_y := (abs_lt.mp (hBound'' (Q''[k_max + 4 - r.val]'(by omega)) (List.getElem_mem _)).2).1
          have hv_y := (abs_lt.mp (hBound'' (Q''[k_max + 3 - r.val]'(by omega)) (List.getElem_mem _)).2).1
          linarith [hCvx1D.1 _ _ (-(R₀ / 2)) θ (le_of_lt hu_y) (le_of_lt hv_y) hθ0 hθ1]
        · obtain ⟨ha, hb⟩ := (hEdgeBot r).2.2.2.2.2 hrl
          rw [ha, hb] at hy_pt; dsimp only [w_L, y_L, q_min] at hy_pt hyL_lo
          have hconst : (1 - θ) * (Q''[0]'h0).2 + θ * (Q''[0]'h0).2 = (Q''[0]'h0).2 := by ring
          linarith
      · have hwQ : wRay Q'' x₁ = 0 := hWRayZeroAbove Q'' x₁ fun v hv => by
          have hvy := (abs_lt.mp (hBound'' v hv).2).1
          dsimp [x₁]; linarith
        have hwT : wRay P_top x₁ = 0 := hWRayZeroAbove P_top x₁ fun v hv => by
          rcases hMemTop v hv with rfl | rfl | rfl | rfl | hvR
          · dsimp [x₁, w_R, y_R]; linarith
          · dsimp [x₁, NE]; linarith
          · dsimp [x₁, NW]; linarith
          · dsimp [x₁, w_L, y_L]; linarith
          · have hvQ := (hMemRk v).mp hvR
            have hvy := (abs_lt.mp (hBound'' v hvQ).2).1
            dsimp [x₁]; linarith
        have hwSq : wRay (squareLoop2D R₀) x₁ = 1 := by
          refine hWind.2.2.2.2.2 R₀ (by linarith) x₁ ?_ ?_
          · dsimp [x₁]; rw [abs_zero]; linarith
          · dsimp [x₁]; rw [abs_neg, abs_of_pos (by linarith)]; linarith
        have hsum := hwRaySum x₁
        omega
    let x₂ : ℝ × ℝ := (0, 3 * R₀ / 4)
    have hx₂_witness : x₂ ∉ polyEdgeSet2D P_top ∧ wRay P_top x₂ = 1 := by
      refine ⟨?_, ?_⟩
      · simp only [polyEdgeSet2D, Set.mem_iUnion, not_exists]
        intro r hx₂_seg
        have hr_lt : r.val < n - k_max + 5 := hLenTop ▸ r.isLt
        rw [segment_eq_image] at hx₂_seg
        rcases hx₂_seg with ⟨θ, ⟨hθ0, hθ1⟩, hpt⟩
        dsimp only [x₂] at hpt
        have hx_pt := congrArg Prod.fst hpt
        have hy_pt := congrArg Prod.snd hpt
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx_pt hy_pt
        rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
            (4 ≤ r.val ∧ r.val < n - k_max + 4) ∨ r.val = n - k_max + 4) with
          hr0 | hr1 | hr2 | hr3 | ⟨hge, hlt⟩ | hrl
        · obtain ⟨ha, hb⟩ := (hEdgeTop r).1 hr0
          rw [ha, hb] at hx_pt; dsimp only [w_R, NE] at hx_pt
          have hconst : (1 - θ) * R₀ + θ * R₀ = R₀ := by ring
          linarith
        · obtain ⟨ha, hb⟩ := (hEdgeTop r).2.1 hr1
          rw [ha, hb] at hy_pt; dsimp only [NE, NW] at hy_pt
          have hconst : (1 - θ) * R₀ + θ * R₀ = R₀ := by ring
          linarith
        · obtain ⟨ha, hb⟩ := (hEdgeTop r).2.2.1 hr2
          rw [ha, hb] at hx_pt; dsimp only [NW, w_L] at hx_pt
          have hconst : (1 - θ) * (-R₀) + θ * (-R₀) = -R₀ := by ring
          linarith
        · obtain ⟨ha, hb⟩ := (hEdgeTop r).2.2.2.1 hr3
          rw [ha, hb, hRktop] at hy_pt; dsimp only [w_L, y_L, q_min] at hy_pt hyL_hi
          have hconst : (1 - θ) * (Q''[0]'h0).2 + θ * (Q''[0]'h0).2 = (Q''[0]'h0).2 := by ring
          linarith
        · obtain ⟨ha, hb⟩ := (hEdgeTop r).2.2.2.2.1 hge hlt
          rw [ha, hb] at hy_pt
          have hu_y := (abs_lt.mp (hBound'' (R_k[n - k_max + 4 - r.val]'(by omega)) ((hMemRk _).mp (List.getElem_mem _))).2).2
          have hv_y := (abs_lt.mp (hBound'' (R_k[n - k_max + 3 - r.val]'(by omega)) ((hMemRk _).mp (List.getElem_mem _))).2).2
          linarith [hCvx1D.2.1 _ _ (R₀ / 2) θ (le_of_lt hu_y) (le_of_lt hv_y) hθ0 hθ1]
        · obtain ⟨ha, hb⟩ := (hEdgeTop r).2.2.2.2.2 hrl
          rw [ha, hb, hRk0] at hy_pt; dsimp only [w_R, y_R, q_max] at hy_pt hyR_hi
          have hconst : (1 - θ) * (Q''[k_max]'hk_hi).2 + θ * (Q''[k_max]'hk_hi).2 = (Q''[k_max]'hk_hi).2 := by ring
          linarith
      · have hwQ : wRay Q'' x₂ = 0 := hWRayZeroBelow Q'' x₂ fun v hv => by
          have hvy := (abs_lt.mp (hBound'' v hv).2).2
          dsimp [x₂]; linarith
        have hwB : wRay P_bot x₂ = 0 := hWRayZeroBelow P_bot x₂ fun v hv => by
          rcases hMemBot v hv with rfl | rfl | rfl | rfl | hvQ
          · dsimp [x₂, w_L, y_L]; linarith
          · dsimp [x₂, SW]; linarith
          · dsimp [x₂, SE]; linarith
          · dsimp [x₂, w_R, y_R]; linarith
          · have hvy := (abs_lt.mp (hBound'' v hvQ).2).2
            dsimp [x₂]; linarith
        have hwSq : wRay (squareLoop2D R₀) x₂ = 1 := by
          refine hWind.2.2.2.2.2 R₀ (by linarith) x₂ ?_ ?_
          · dsimp [x₂]; rw [abs_zero]; linarith
          · dsimp [x₂]; rw [abs_of_pos (by linarith)]; linarith
        have hsum := hwRaySum x₂
        omega
    have hSegPolyQ : ∀ p ∈ polyEdgeSet2D Q'',
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ q_min.1 ≤ p.1 ∧ p.1 ≤ q_max.1 := by
      intro p hp
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hp
      rcases hp with ⟨i, hp_seg⟩
      rw [segment_eq_image] at hp_seg
      rcases hp_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      let u := Q''[i.val]'i.isLt
      let v := Q''[(i.val + 1) % Q''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      obtain ⟨hu1, hu2⟩ := hBound'' u (List.getElem_mem _)
      obtain ⟨hv1, hv2⟩ := hBound'' v (List.getElem_mem _)
      obtain ⟨hux_lo, hux_hi⟩ := hXBound u (List.getElem_mem _)
      obtain ⟨hvx_lo, hvx_hi⟩ := hXBound v (List.getElem_mem _)
      dsimp only [q_min, q_max]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨hCvx1D.2.2.1 u.1 v.1 (R₀ / 2) θ hu1 hv1 hθ0 hθ1,
             hCvx1D.2.2.1 u.2 v.2 (R₀ / 2) θ hu2 hv2 hθ0 hθ1,
             hCvx1D.1 u.1 v.1 (Q''[0]'h0).1 θ hux_lo hvx_lo hθ0 hθ1,
             hCvx1D.2.1 u.1 v.1 (Q''[k_max]'hk_hi).1 θ hux_hi hvx_hi hθ0 hθ1⟩
    have hBridgeL_Q : ∀ z ∈ segment ℝ q_min w_L, q_min.1 ≤ z.1 → z = q_min := by
      intro z hz hge
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      dsimp only [w_L] at hge ⊢
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hge
      have hqmin_x := (abs_lt.mp (hBound'' q_min (List.getElem_mem _)).1).1
      have h1 : θ * (q_min.1 + R₀) = 0 :=
        le_antisymm (by linarith) (mul_nonneg hθ0 (by linarith))
      have hθ0_eq : θ = 0 := (mul_eq_zero.mp h1).resolve_right (by linarith)
      rw [hθ0_eq]; simp
    have hBridgeR_Q : ∀ z ∈ segment ℝ w_R q_max, z.1 ≤ q_max.1 → z = q_max := by
      intro z hz hle
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      dsimp only [w_R] at hle ⊢
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hle
      have hqmax_x := (abs_lt.mp (hBound'' q_max (List.getElem_mem _)).1).2
      have h1 : (1 - θ) * (R₀ - q_max.1) = 0 :=
        le_antisymm (by linarith) (mul_nonneg (by linarith) (by linarith))
      have hθ1_eq : θ = 1 := by
        have := (mul_eq_zero.mp h1).resolve_right (by linarith)
        linarith
      rw [hθ1_eq]; simp
    have hOv_01 : ∀ z ∈ polyEdgeSet2D Q'' ∩ polyEdgeSet2D P_bot,
        (z ∈ Q'' ∧ z ∈ P_bot) ∨
        ∃ (i : Fin Q''.length) (j : Fin P_bot.length),
          z ∈ segment ℝ (Q''[i.val]'i.isLt)
                (Q''[(i.val + 1) % Q''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
          segment ℝ (Q''[i.val]'i.isLt)
              (Q''[(i.val + 1) % Q''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (P_bot[j.val]'j.isLt)
              (P_bot[(j.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
      rintro z ⟨hzQ, hzB⟩
      obtain ⟨hzx_abs, hzy_abs, hzx_lo, hzx_hi⟩ := hSegPolyQ z hzQ
      rcases abs_lt.mp hzx_abs with ⟨hzx1, hzx2⟩
      rcases abs_lt.mp hzy_abs with ⟨hzy1, hzy2⟩
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hzB
      rcases hzB with ⟨r, hzr⟩
      have hr_lt : r.val < k_max + 5 := hLenBot ▸ r.isLt
      rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
          (4 ≤ r.val ∧ r.val < k_max + 4) ∨ r.val = k_max + 4) with
        hr0 | hr1 | hr2 | hr3 | ⟨hge, hlt⟩ | hrl
      · exfalso
        obtain ⟨ha, hb⟩ := (hEdgeBot r).1 hr0
        rw [ha, hb, segment_eq_image] at hzr
        rcases hzr with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, w_L, SW] at hzx1
        have hconst : (1 - θ) * (-R₀) + θ * (-R₀) = -R₀ := by ring
        linarith
      · exfalso
        obtain ⟨ha, hb⟩ := (hEdgeBot r).2.1 hr1
        rw [ha, hb, segment_eq_image] at hzr
        rcases hzr with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, SW, SE] at hzy1
        have hconst : (1 - θ) * (-R₀) + θ * (-R₀) = -R₀ := by ring
        linarith
      · exfalso
        obtain ⟨ha, hb⟩ := (hEdgeBot r).2.2.1 hr2
        rw [ha, hb, segment_eq_image] at hzr
        rcases hzr with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, SE, w_R] at hzx2
        have hconst : (1 - θ) * R₀ + θ * R₀ = R₀ := by ring
        linarith
      · obtain ⟨ha, hb⟩ := (hEdgeBot r).2.2.2.1 hr3
        rw [ha, hb] at hzr
        have hzq := hBridgeR_Q z hzr hzx_hi
        rw [hzq]
        exact Or.inl ⟨List.getElem_mem _, hInBot.2.2.2.2.2⟩
      · right
        obtain ⟨ha, hb⟩ := (hEdgeBot r).2.2.2.2.1 hge hlt
        let m : Fin Q''.length := ⟨k_max + 3 - r.val, by omega⟩
        have hm1 : (m.val + 1) % Q''.length = k_max + 4 - r.val := by
          dsimp only [m]
          rw [show k_max + 3 - r.val + 1 = k_max + 4 - r.val by omega]
          exact Nat.mod_eq_of_lt (by omega)
        have hseg_eq : segment ℝ (Q''[m.val]'m.isLt)
            (Q''[(m.val + 1) % Q''.length]'(Nat.mod_lt _ h0)) =
            segment ℝ (P_bot[r.val]'r.isLt)
              (P_bot[(r.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
          rw [ha, hb, segment_symm]
          congr 1
          congr 1
        exact ⟨m, r, hseg_eq.symm ▸ hzr, hseg_eq⟩
      · obtain ⟨ha, hb⟩ := (hEdgeBot r).2.2.2.2.2 hrl
        rw [ha, hb] at hzr
        have hzq := hBridgeL_Q z hzr hzx_lo
        rw [hzq]
        exact Or.inl ⟨List.getElem_mem _, hInBot.2.2.2.2.1⟩
    have hOv_02 : ∀ z ∈ polyEdgeSet2D Q'' ∩ polyEdgeSet2D P_top,
        (z ∈ Q'' ∧ z ∈ P_top) ∨
        ∃ (i : Fin Q''.length) (j : Fin P_top.length),
          z ∈ segment ℝ (Q''[i.val]'i.isLt)
                (Q''[(i.val + 1) % Q''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
          segment ℝ (Q''[i.val]'i.isLt)
              (Q''[(i.val + 1) % Q''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (P_top[j.val]'j.isLt)
              (P_top[(j.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
      rintro z ⟨hzQ, hzT⟩
      obtain ⟨hzx_abs, hzy_abs, hzx_lo, hzx_hi⟩ := hSegPolyQ z hzQ
      rcases abs_lt.mp hzx_abs with ⟨hzx1, hzx2⟩
      rcases abs_lt.mp hzy_abs with ⟨hzy1, hzy2⟩
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hzT
      rcases hzT with ⟨r, hzr⟩
      have hr_lt : r.val < n - k_max + 5 := hLenTop ▸ r.isLt
      rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
          (4 ≤ r.val ∧ r.val < n - k_max + 4) ∨ r.val = n - k_max + 4) with
        hr0 | hr1 | hr2 | hr3 | ⟨hge, hlt⟩ | hrl
      · exfalso
        obtain ⟨ha, hb⟩ := (hEdgeTop r).1 hr0
        rw [ha, hb, segment_eq_image] at hzr
        rcases hzr with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, w_R, NE] at hzx2
        have hconst : (1 - θ) * R₀ + θ * R₀ = R₀ := by ring
        linarith
      · exfalso
        obtain ⟨ha, hb⟩ := (hEdgeTop r).2.1 hr1
        rw [ha, hb, segment_eq_image] at hzr
        rcases hzr with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, NE, NW] at hzy2
        have hconst : (1 - θ) * R₀ + θ * R₀ = R₀ := by ring
        linarith
      · exfalso
        obtain ⟨ha, hb⟩ := (hEdgeTop r).2.2.1 hr2
        rw [ha, hb, segment_eq_image] at hzr
        rcases hzr with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, NW, w_L] at hzx1
        have hconst : (1 - θ) * (-R₀) + θ * (-R₀) = -R₀ := by ring
        linarith
      · obtain ⟨ha, hb⟩ := (hEdgeTop r).2.2.2.1 hr3
        rw [ha, hb, hRktop, segment_symm] at hzr
        have hzq := hBridgeL_Q z hzr hzx_lo
        rw [hzq]
        exact Or.inl ⟨List.getElem_mem _, hRktop ▸ hInTop.2.2.2.2.2⟩
      · right
        obtain ⟨ha, hb⟩ := (hEdgeTop r).2.2.2.2.1 hge hlt
        let m : Fin Q''.length := ⟨n + 3 - r.val, by omega⟩
        have h_rk_cur : R_k[n - k_max + 4 - r.val]'(by omega) =
            Q''[(m.val + 1) % Q''.length]'(Nat.mod_lt _ h0) := by
          rw [hGetRk]
          congr 1
          dsimp only [m]
          rw [show n - k_max + 4 - r.val + k_max = n + 3 - r.val + 1 by omega]
        have h_rk_nxt : R_k[n - k_max + 3 - r.val]'(by omega) = Q''[m.val]'m.isLt := by
          rw [hGetRk]
          congr 1
          dsimp only [m]
          rw [show n - k_max + 3 - r.val + k_max = n + 3 - r.val by omega]
          exact Nat.mod_eq_of_lt (by omega)
        have hseg_eq : segment ℝ (Q''[m.val]'m.isLt)
            (Q''[(m.val + 1) % Q''.length]'(Nat.mod_lt _ h0)) =
            segment ℝ (P_top[r.val]'r.isLt)
              (P_top[(r.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
          rw [ha, hb, h_rk_cur, h_rk_nxt, segment_symm]
        exact ⟨m, r, hseg_eq.symm ▸ hzr, hseg_eq⟩
      · obtain ⟨ha, hb⟩ := (hEdgeTop r).2.2.2.2.2 hrl
        rw [ha, hb, hRk0, segment_symm] at hzr
        have hzq := hBridgeR_Q z hzr hzx_hi
        rw [hzq]
        exact Or.inl ⟨List.getElem_mem _, hRk0 ▸ hInTop.2.2.2.2.1⟩
    let i3_bot : Fin P_bot.length := ⟨3, by omega⟩
    let jl_top : Fin P_top.length := ⟨n - k_max + 4, by omega⟩
    let il_bot : Fin P_bot.length := ⟨k_max + 4, by omega⟩
    let j3_top : Fin P_top.length := ⟨3, by omega⟩
    have hBridgeSegEqR :
        segment ℝ (P_bot[i3_bot.val]'i3_bot.isLt)
            (P_bot[(i3_bot.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i3_bot.isLt))) =
          segment ℝ (P_top[jl_top.val]'jl_top.isLt)
            (P_top[(jl_top.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jl_top.isLt))) := by
      obtain ⟨ha1, hb1⟩ := (hEdgeBot i3_bot).2.2.2.1 rfl
      obtain ⟨ha2, hb2⟩ := (hEdgeTop jl_top).2.2.2.2.2 rfl
      rw [ha1, hb1, ha2, hb2, hRk0, segment_symm]
    have hBridgeSegEqL :
        segment ℝ (P_bot[il_bot.val]'il_bot.isLt)
            (P_bot[(il_bot.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt il_bot.isLt))) =
          segment ℝ (P_top[j3_top.val]'j3_top.isLt)
            (P_top[(j3_top.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j3_top.isLt))) := by
      obtain ⟨ha1, hb1⟩ := (hEdgeBot il_bot).2.2.2.2.2 rfl
      obtain ⟨ha2, hb2⟩ := (hEdgeTop j3_top).2.2.2.1 rfl
      rw [ha1, hb1, ha2, hb2, hRktop, segment_symm]
    have hOv_12 : ∀ z ∈ polyEdgeSet2D P_bot ∩ polyEdgeSet2D P_top,
        (z ∈ P_bot ∧ z ∈ P_top) ∨
        ∃ (i : Fin P_bot.length) (j : Fin P_top.length),
          z ∈ segment ℝ (P_bot[i.val]'i.isLt)
                (P_bot[(i.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
          segment ℝ (P_bot[i.val]'i.isLt)
              (P_bot[(i.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (P_top[j.val]'j.isLt)
              (P_top[(j.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
      rintro z ⟨hzB, hzT⟩
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hzB hzT
      rcases hzB with ⟨r₁, hzr₁⟩
      rcases hzT with ⟨r₂, hzr₂⟩
      have hr₁_lt : r₁.val < k_max + 5 := hLenBot ▸ r₁.isLt
      have hr₂_lt : r₂.val < n - k_max + 5 := hLenTop ▸ r₂.isLt
      by_cases hb1R : r₁.val = 3
      · right
        have hr₁_eq : r₁ = i3_bot := Fin.ext hb1R
        rw [hr₁_eq] at hzr₁
        exact ⟨i3_bot, jl_top, hzr₁, hBridgeSegEqR⟩
      · by_cases hb1L : r₁.val = k_max + 4
        · right
          have hr₁_eq : r₁ = il_bot := Fin.ext hb1L
          rw [hr₁_eq] at hzr₁
          exact ⟨il_bot, j3_top, hzr₁, hBridgeSegEqL⟩
        · by_cases hb2L : r₂.val = 3
          · right
            have hr₂_eq : r₂ = j3_top := Fin.ext hb2L
            rw [hr₂_eq] at hzr₂
            exact ⟨il_bot, j3_top, hBridgeSegEqL.symm ▸ hzr₂, hBridgeSegEqL⟩
          · by_cases hb2R : r₂.val = n - k_max + 4
            · right
              have hr₂_eq : r₂ = jl_top := Fin.ext hb2R
              rw [hr₂_eq] at hzr₂
              exact ⟨i3_bot, jl_top, hBridgeSegEqR.symm ▸ hzr₂, hBridgeSegEqR⟩
            · have hBotOuterOrInner :
                  ((r₁.val = 0 ∧ z.1 = -R₀ ∧ z.2 ≤ y_L) ∨
                   (r₁.val = 1 ∧ z.2 = -R₀) ∨
                   (r₁.val = 2 ∧ z.1 = R₀ ∧ z.2 ≤ y_R)) ∨
                  (∃ (hge1 : 4 ≤ r₁.val) (hlt1 : r₁.val < k_max + 4),
                    |z.1| < R₀ / 2 ∧ |z.2| < R₀ / 2 ∧
                    let m₁ : Fin Q''.length := ⟨k_max + 3 - r₁.val, by omega⟩
                    z ∈ segment ℝ (Q''[m₁.val]'m₁.isLt)
                      (Q''[(m₁.val + 1) % Q''.length]'(Nat.mod_lt _ h0))) := by
                rcases (by omega : r₁.val = 0 ∨ r₁.val = 1 ∨ r₁.val = 2 ∨
                    (4 ≤ r₁.val ∧ r₁.val < k_max + 4)) with h0_1 | h1_1 | h2_1 | ⟨hge1, hlt1⟩
                · left; left
                  obtain ⟨ha, hb⟩ := (hEdgeBot r₁).1 h0_1
                  rw [ha, hb, segment_eq_image] at hzr₁
                  rcases hzr₁ with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
                  dsimp only [w_L, SW]
                  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  exact ⟨h0_1, by ring, hCvx1D.2.1 y_L (-R₀) y_L θ le_rfl (by dsimp [y_L]; linarith) hθ0 hθ1⟩
                · left; right; left
                  obtain ⟨ha, hb⟩ := (hEdgeBot r₁).2.1 h1_1
                  rw [ha, hb, segment_eq_image] at hzr₁
                  rcases hzr₁ with ⟨θ, _, rfl⟩
                  dsimp only [SW, SE]
                  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                  exact ⟨h1_1, by ring⟩
                · left; right; right
                  obtain ⟨ha, hb⟩ := (hEdgeBot r₁).2.2.1 h2_1
                  rw [ha, hb, segment_eq_image] at hzr₁
                  rcases hzr₁ with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
                  dsimp only [SE, w_R]
                  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  exact ⟨h2_1, by ring, hCvx1D.2.1 (-R₀) y_R y_R θ (by dsimp [y_R]; linarith) le_rfl hθ0 hθ1⟩
                · right
                  obtain ⟨ha, hb⟩ := (hEdgeBot r₁).2.2.2.2.1 hge1 hlt1
                  let m₁ : Fin Q''.length := ⟨k_max + 3 - r₁.val, by omega⟩
                  have hm₁_1 : (m₁.val + 1) % Q''.length = k_max + 4 - r₁.val := by
                    dsimp only [m₁]
                    rw [show k_max + 3 - r₁.val + 1 = k_max + 4 - r₁.val by omega]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hseg₁ : z ∈ segment ℝ (Q''[m₁.val]'m₁.isLt)
                      (Q''[(m₁.val + 1) % Q''.length]'(Nat.mod_lt _ h0)) := by
                    rw [ha, hb, segment_symm] at hzr₁
                    have h_eq : segment ℝ (Q''[m₁.val]'m₁.isLt)
                        (Q''[(m₁.val + 1) % Q''.length]'(Nat.mod_lt _ h0)) =
                        segment ℝ (Q''[k_max + 3 - r₁.val]'(by omega))
                          (Q''[k_max + 4 - r₁.val]'(by omega)) := by
                      congr 1; congr 1
                    exact h_eq.symm ▸ hzr₁
                  have hzQ_mem : z ∈ polyEdgeSet2D Q'' := by
                    simp only [polyEdgeSet2D, Set.mem_iUnion]; exact ⟨m₁, hseg₁⟩
                  obtain ⟨hx_a, hy_a, _, _⟩ := hSegPolyQ z hzQ_mem
                  exact ⟨hge1, hlt1, hx_a, hy_a, hseg₁⟩
              have hTopOuterOrInner :
                  ((r₂.val = 0 ∧ z.1 = R₀ ∧ y_R ≤ z.2) ∨
                   (r₂.val = 1 ∧ z.2 = R₀) ∨
                   (r₂.val = 2 ∧ z.1 = -R₀ ∧ y_L ≤ z.2)) ∨
                  (∃ (hge2 : 4 ≤ r₂.val) (hlt2 : r₂.val < n - k_max + 4),
                    |z.1| < R₀ / 2 ∧ |z.2| < R₀ / 2 ∧
                    let m₂ : Fin Q''.length := ⟨n + 3 - r₂.val, by omega⟩
                    z ∈ segment ℝ (Q''[m₂.val]'m₂.isLt)
                      (Q''[(m₂.val + 1) % Q''.length]'(Nat.mod_lt _ h0))) := by
                rcases (by omega : r₂.val = 0 ∨ r₂.val = 1 ∨ r₂.val = 2 ∨
                    (4 ≤ r₂.val ∧ r₂.val < n - k_max + 4)) with h0_2 | h1_2 | h2_2 | ⟨hge2, hlt2⟩
                · left; left
                  obtain ⟨ha, hb⟩ := (hEdgeTop r₂).1 h0_2
                  rw [ha, hb, segment_eq_image] at hzr₂
                  rcases hzr₂ with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
                  dsimp only [w_R, NE]
                  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  exact ⟨h0_2, by ring, hCvx1D.1 y_R R₀ y_R θ le_rfl (by dsimp [y_R]; linarith) hθ0 hθ1⟩
                · left; right; left
                  obtain ⟨ha, hb⟩ := (hEdgeTop r₂).2.1 h1_2
                  rw [ha, hb, segment_eq_image] at hzr₂
                  rcases hzr₂ with ⟨θ, _, rfl⟩
                  dsimp only [NE, NW]
                  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                  exact ⟨h1_2, by ring⟩
                · left; right; right
                  obtain ⟨ha, hb⟩ := (hEdgeTop r₂).2.2.1 h2_2
                  rw [ha, hb, segment_eq_image] at hzr₂
                  rcases hzr₂ with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
                  dsimp only [NW, w_L]
                  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  exact ⟨h2_2, by ring, hCvx1D.1 R₀ y_L y_L θ (by dsimp [y_L]; linarith) le_rfl hθ0 hθ1⟩
                · right
                  obtain ⟨ha, hb⟩ := (hEdgeTop r₂).2.2.2.2.1 hge2 hlt2
                  let m₂ : Fin Q''.length := ⟨n + 3 - r₂.val, by omega⟩
                  have h_rk_cur : R_k[n - k_max + 4 - r₂.val]'(by omega) =
                      Q''[(m₂.val + 1) % Q''.length]'(Nat.mod_lt _ h0) := by
                    rw [hGetRk]
                    congr 1
                    dsimp only [m₂]
                    rw [show n - k_max + 4 - r₂.val + k_max = n + 3 - r₂.val + 1 by omega]
                  have h_rk_nxt : R_k[n - k_max + 3 - r₂.val]'(by omega) = Q''[m₂.val]'m₂.isLt := by
                    rw [hGetRk]
                    congr 1
                    dsimp only [m₂]
                    rw [show n - k_max + 3 - r₂.val + k_max = n + 3 - r₂.val by omega]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hseg₂ : z ∈ segment ℝ (Q''[m₂.val]'m₂.isLt)
                      (Q''[(m₂.val + 1) % Q''.length]'(Nat.mod_lt _ h0)) := by
                    rw [ha, hb, h_rk_cur, h_rk_nxt, segment_symm] at hzr₂
                    exact hzr₂
                  have hzQ_mem : z ∈ polyEdgeSet2D Q'' := by
                    simp only [polyEdgeSet2D, Set.mem_iUnion]; exact ⟨m₂, hseg₂⟩
                  obtain ⟨hx_a, hy_a, _, _⟩ := hSegPolyQ z hzQ_mem
                  exact ⟨hge2, hlt2, hx_a, hy_a, hseg₂⟩
              rcases hBotOuterOrInner with hOut1 | ⟨hge1, hlt1, hzx_lt1, hzy_lt1, hseg₁⟩ <;>
                rcases hTopOuterOrInner with hOut2 | ⟨hge2, hlt2, hzx_lt2, hzy_lt2, hseg₂⟩
              · rcases hOut1 with ⟨_, hzx1, hzy1⟩ | ⟨_, hzy1⟩ | ⟨_, hzx1, hzy1⟩ <;>
                  rcases hOut2 with ⟨_, hzx2, hzy2⟩ | ⟨_, hzy2⟩ | ⟨_, hzx2, hzy2⟩
                · exfalso; linarith
                · exfalso; linarith
                · left
                  have hzw : z = w_L := Prod.ext hzx1 (by linarith)
                  rw [hzw]; exact ⟨hInBot.1, hInTop.2.2.2.1⟩
                · exfalso; linarith
                · exfalso; linarith
                · exfalso; linarith
                · left
                  have hzw : z = w_R := Prod.ext hzx1 (by linarith)
                  rw [hzw]; exact ⟨hInBot.2.2.2.1, hInTop.1⟩
                · exfalso; linarith
                · exfalso; linarith
              · exfalso
                rcases abs_lt.mp hzx_lt2 with ⟨hx1, hx2⟩
                rcases abs_lt.mp hzy_lt2 with ⟨hy1, hy2⟩
                rcases hOut1 with ⟨_, hzx, _⟩ | ⟨_, hzy⟩ | ⟨_, hzx, _⟩ <;> linarith
              · exfalso
                rcases abs_lt.mp hzx_lt1 with ⟨hx1, hx2⟩
                rcases abs_lt.mp hzy_lt1 with ⟨hy1, hy2⟩
                rcases hOut2 with ⟨_, hzx, _⟩ | ⟨_, hzy⟩ | ⟨_, hzx, _⟩ <;> linarith
              · let m₁ : Fin Q''.length := ⟨k_max + 3 - r₁.val, by omega⟩
                let m₂ : Fin Q''.length := ⟨n + 3 - r₂.val, by omega⟩
                have hm1_lt_m2 : m₁.val < m₂.val := by dsimp [m₁, m₂]; omega
                have hm1_nxt : (m₁.val + 1) % Q''.length = m₁.val + 1 :=
                  Nat.mod_eq_of_lt (by dsimp [m₁]; omega)
                by_cases hadj12 : (m₁.val + 1) % Q''.length = m₂.val
                · left
                  have hm1_val : m₁.val = k_max - 1 := by rw [hm1_nxt] at hadj12; dsimp [m₁, m₂] at hadj12 ⊢; omega
                  have hm2_val : m₂.val = k_max := by rw [hm1_nxt] at hadj12; dsimp [m₁, m₂] at hadj12 ⊢; omega
                  have hm1_2 : (m₁.val + 2) % Q''.length = (m₂.val + 1) % Q''.length := by
                    rw [← hadj12, Nat.mod_add_mod]
                  have hz_inter : z ∈
                      segment ℝ (Q''[m₁.val]'m₁.isLt) (Q''[(m₁.val + 1) % Q''.length]'(Nat.mod_lt _ h0)) ∩
                      segment ℝ (Q''[(m₁.val + 1) % Q''.length]'(Nat.mod_lt _ h0))
                        (Q''[(m₁.val + 2) % Q''.length]'(Nat.mod_lt _ h0)) := by
                    refine ⟨hseg₁, ?_⟩
                    have hv1 : Q''[(m₁.val + 1) % Q''.length]'(Nat.mod_lt _ h0) = Q''[m₂.val]'m₂.isLt := by
                      congr 1
                    have hv2 : Q''[(m₁.val + 2) % Q''.length]'(Nat.mod_lt _ h0) =
                        Q''[(m₂.val + 1) % Q''.length]'(Nat.mod_lt _ h0) := by
                      congr 1
                    rw [hv1, hv2]
                    exact hseg₂
                  have hzq : z = Q''[(m₁.val + 1) % Q''.length]'(Nat.mod_lt _ h0) :=
                    hSimp''.2.2.1 m₁ hz_inter
                  have hzq_max : z = q_max := by
                    rw [hzq]; dsimp only [q_max]; congr 1; rw [hadj12, hm2_val]
                  rw [hzq_max]
                  exact ⟨hInBot.2.2.2.2.2, hRk0 ▸ hInTop.2.2.2.2.1⟩
                · by_cases hadj21 : (m₂.val + 1) % Q''.length = m₁.val
                  · left
                    have hm2_2 : (m₂.val + 2) % Q''.length = (m₁.val + 1) % Q''.length := by
                      rw [← hadj21, Nat.mod_add_mod]
                    have hz_inter : z ∈
                        segment ℝ (Q''[m₂.val]'m₂.isLt) (Q''[(m₂.val + 1) % Q''.length]'(Nat.mod_lt _ h0)) ∩
                        segment ℝ (Q''[(m₂.val + 1) % Q''.length]'(Nat.mod_lt _ h0))
                          (Q''[(m₂.val + 2) % Q''.length]'(Nat.mod_lt _ h0)) := by
                      refine ⟨hseg₂, ?_⟩
                      have hv1 : Q''[(m₂.val + 1) % Q''.length]'(Nat.mod_lt _ h0) = Q''[m₁.val]'m₁.isLt := by
                        congr 1
                      have hv2 : Q''[(m₂.val + 2) % Q''.length]'(Nat.mod_lt _ h0) =
                          Q''[(m₁.val + 1) % Q''.length]'(Nat.mod_lt _ h0) := by
                        congr 1
                      rw [hv1, hv2]
                      exact hseg₁
                    have hzq : z = Q''[(m₂.val + 1) % Q''.length]'(Nat.mod_lt _ h0) :=
                      hSimp''.2.2.1 m₂ hz_inter
                    have hm1_zero : m₁.val = 0 := by
                      by_contra hm1_nz
                      have hm2_lt_last : m₂.val + 1 < Q''.length ∨ m₂.val + 1 = Q''.length := by
                        have := m₂.isLt; omega
                      rcases hm2_lt_last with hlt_m2 | heq_m2
                      · rw [Nat.mod_eq_of_lt hlt_m2] at hadj21; omega
                      · rw [heq_m2, Nat.mod_self] at hadj21; exact hm1_nz hadj21.symm
                    have hzq_min : z = q_min := by
                      rw [hzq]; dsimp only [q_min]; congr 1; rw [hadj21, hm1_zero]
                    rw [hzq_min]
                    exact ⟨hInBot.2.2.2.2.1, hRktop ▸ hInTop.2.2.2.2.2⟩
                  · exfalso
                    exact Set.disjoint_left.mp
                      (hSimp''.2.2.2 m₁ m₂ (ne_of_lt hm1_lt_m2) hadj12 hadj21) hseg₁ hseg₂
    have hSymmOv : ∀ (A B : List (ℝ × ℝ)),
        (∀ z ∈ polyEdgeSet2D A ∩ polyEdgeSet2D B,
          (z ∈ A ∧ z ∈ B) ∨
          ∃ (i : Fin A.length) (j : Fin B.length),
            z ∈ segment ℝ (A[i.val]'i.isLt)
                  (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
            segment ℝ (A[i.val]'i.isLt)
                (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ (B[j.val]'j.isLt)
                (B[(j.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) →
        ∀ z ∈ polyEdgeSet2D B ∩ polyEdgeSet2D A,
          (z ∈ B ∧ z ∈ A) ∨
          ∃ (j : Fin B.length) (i : Fin A.length),
            z ∈ segment ℝ (B[j.val]'j.isLt)
                  (B[(j.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∧
            segment ℝ (B[j.val]'j.isLt)
                (B[(j.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) =
              segment ℝ (A[i.val]'i.isLt)
                (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      intro A B hAB z ⟨hzB, hzA⟩
      rcases hAB z ⟨hzA, hzB⟩ with ⟨hA, hB⟩ | ⟨i, j, hz_seg, hseg_eq⟩
      · exact Or.inl ⟨hB, hA⟩
      · exact Or.inr ⟨j, i, hseg_eq ▸ hz_seg, hseg_eq.symm⟩
    refine ⟨P_bot, P_top, hSimpBot, hSimpTop, hVertsBot, hVertsTop,
      ⟨x₁, hx₁_witness⟩, ⟨x₂, hx₂_witness⟩, hwRaySum, ?_⟩
    intro a b hab z hz
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hOv_01 z hz
    · exact hOv_02 z hz
    · exact hSymmOv Q'' P_bot hOv_01 z hz
    · exact absurd rfl hab
    · exact hOv_12 z hz
    · exact hSymmOv Q'' P_top hOv_02 z hz
    · exact hSymmOv P_bot P_top hOv_12 z hz
    · exact absurd rfl hab
  
  have hPillar3 :
      ∀ (P : Fin 3 → List (ℝ × ℝ))
        (hR₀_pos : 0 < R₀)
        (hSimp : ∀ a : Fin 3, IsSimplePoly2D (P a))
        (hInSq : ∀ a : Fin 3, ∀ v ∈ P a, v ∈ closedSquare2 R₀)
        (hPosWind : ∀ a : Fin 3, ∃ x : ℝ × ℝ, x ∉ polyEdgeSet2D (P a) ∧ wRay (P a) x = 1)
        (hSumWind : ∀ x : ℝ × ℝ, wRay (P 0) x + wRay (P 1) x + wRay (P 2) x = wRay (squareLoop2D R₀) x)
        (hOverlap : ∀ a b : Fin 3, a ≠ b → ∀ z ∈ polyEdgeSet2D (P a) ∩ polyEdgeSet2D (P b),
          (z ∈ P a ∧ z ∈ P b) ∨
          ∃ (i : Fin (P a).length) (j : Fin (P b).length),
            z ∈ segment ℝ ((P a)[i.val]'i.isLt)
                  ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
            segment ℝ ((P a)[i.val]'i.isLt)
                ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ ((P b)[j.val]'j.isLt)
                ((P b)[(j.val + 1) % (P b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))),
      ∃ allTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        allTris ≠ [] ∧
        (∀ t ∈ allTris,
          (∃ a : Fin 3, t.1 ∈ P a ∧ t.2.1 ∈ P a ∧ t.2.2 ∈ P a) ∧
          0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
        List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) allTris ∧
        (⋃ t ∈ allTris, triHull2D t) = closedSquare2 R₀ ∧
        (∀ t₁ ∈ allTris, ∀ t₂ ∈ allTris,
          triHull2D t₁ ∩ triHull2D t₂ =
            convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2})) ∧
        (∀ r : Fin (P 0).length, ∃ t ∈ allTris,
          ({(P 0)[r.val]'r.isLt,
            (P 0)[(r.val + 1) % (P 0).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} :
              Set (ℝ × ℝ)) ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ))) := by
    clear hPillar1 hPillar2 Q hR₀ hSimple hBound
    have hStrictCvx3 : ∀ (α β γ c₁ c₂ c₃ M : ℝ),
        0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
        |c₁| ≤ M → |c₂| ≤ M → |c₃| ≤ M →
        |α * c₁ + β * c₂ + γ * c₃| = M →
        c₂ = c₁ ∧ c₃ = c₁ := by
      clear hWind hPoly2D R₀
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
      clear hStrictCvx3 hWind hPoly2D R₀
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
    intro P hR₀_pos hSimp hInSq hPosWind hSumWind hOverlap
    classical
    
    have hSegEnd : ∀ (u v x y : ℝ × ℝ), u ≠ v → segment ℝ u v = segment ℝ x y →
        ({u, v} : Set (ℝ × ℝ)) = {x, y} := by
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
    let D : Fin 3 → Set (ℝ × ℝ) := fun a => ⋃ t ∈ tris a, triHull2D t
    let allTris := tris 0 ++ tris 1 ++ tris 2
    have hMemAllTris : ∀ t, t ∈ allTris ↔ ∃ a : Fin 3, t ∈ tris a := by
      intro t
      simp only [allTris, List.mem_append]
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
    let U : Set (ℝ × ℝ) := ⋃ t ∈ allTris, triHull2D t
    have hUEq : U = D 0 ∪ D 1 ∪ D 2 := by
      ext x
      simp only [U, D, Set.mem_iUnion, Set.mem_union, hMemAllTris]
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
    have hClosedU : IsClosed U := by
      refine (List.finite_toSet allTris).isClosed_biUnion fun t _ => ?_
      exact Set.Finite.isClosed_convexHull (𝕜 := ℝ) (Set.toFinite ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)))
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
    have hUSubSq : U ⊆ closedSquare2 R₀ := by
      intro x hx
      simp only [U, Set.mem_iUnion, hMemAllTris] at hx
      rcases hx with ⟨t, ⟨a, ht⟩, hx_hull⟩
      obtain ⟨h1, h2, h3, _⟩ := (hPT a).2.1 t ht
      refine convexHull_min ?_ hConvSq hx_hull
      rintro w (rfl | rfl | rfl)
      · exact hInSq a t.1 h1
      · exact hInSq a t.2.1 h2
      · exact hInSq a t.2.2 h3
    have hOpenSqSubU : {x : ℝ × ℝ | |x.1| < R₀ ∧ |x.2| < R₀} ⊆ U := by
      rintro x ⟨hx1, hx2⟩
      rw [hUEq]
      by_cases he0 : x ∈ polyEdgeSet2D (P 0)
      · exact Or.inl (Or.inl ((hPT 0).2.2.2.1 he0))
      · by_cases he1 : x ∈ polyEdgeSet2D (P 1)
        · exact Or.inl (Or.inr ((hPT 1).2.2.2.1 he1))
        · by_cases he2 : x ∈ polyEdgeSet2D (P 2)
          · exact Or.inr ((hPT 2).2.2.2.1 he2)
          · have hwSq : wRay (squareLoop2D R₀) x = 1 := hWind.2.2.2.2.2 R₀ hR₀_pos x hx1 hx2
            have hsum := hSumWind x
            rw [hwSq] at hsum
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
    have hSqSubU : closedSquare2 R₀ ⊆ U := by
      refine Set.Subset.trans ?_ (closure_minimal hOpenSqSubU hClosedU)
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
    have hUEqSq : U = closedSquare2 R₀ := Set.Subset.antisymm hUSubSq hSqSubU
    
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
      rcases t₀ with ⟨p₁, p₂, p₃⟩
      have hdet₀ : 0 < det2D (p₂ - p₁) (p₃ - p₁) := hDetPos b (p₁, p₂, p₃) ht₀
      obtain ⟨hp1_in, hp2_in, hp3_in, _⟩ := (hPT b).2.1 (p₁, p₂, p₃) ht₀
      obtain ⟨hp1_sq1, hp1_sq2⟩ := hInSq b p₁ hp1_in
      obtain ⟨hp2_sq1, hp2_sq2⟩ := hInSq b p₂ hp2_in
      obtain ⟨hp3_sq1, hp3_sq2⟩ := hInSq b p₃ hp3_in
      obtain ⟨α_z, β_z, γ_z, hαz, hβz, hγz, hsum_z, hz_comb⟩ :=
        (hMemTriHull p₁ p₂ p₃ z).mp hz_t₀
      let m₀ : ℝ × ℝ := (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂ + (1 / 3 : ℝ) • p₃
      let lam : ℝ := min (1 / 2) (r₀ / (2 * (‖m₀ - z‖ + 1)))
      have hnorm_den_pos : 0 < 2 * (‖m₀ - z‖ + 1) := by linarith [norm_nonneg (m₀ - z)]
      have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr₀_pos hnorm_den_pos)
      have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
      have hlam_le_r : lam ≤ r₀ / (2 * (‖m₀ - z‖ + 1)) := min_le_right _ _
      have h1lam_nn : 0 ≤ 1 - lam := by linarith
      let y₀ : ℝ × ℝ := (1 - lam) • z + lam • m₀
      
      have hy₀_in_ball : y₀ ∈ Metric.ball z r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : y₀ - z = lam • (m₀ - z) := by
          dsimp only [y₀]
          ext <;> simp [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hlam_pos)]
        have hmul := mul_le_mul_of_nonneg_right hlam_le_r (le_of_lt hnorm_den_pos)
        have hne_den : 2 * (‖m₀ - z‖ + 1) ≠ 0 := ne_of_gt hnorm_den_pos
        have h2lam : lam * (2 * (‖m₀ - z‖ + 1)) ≤ r₀ := by
          calc lam * (2 * (‖m₀ - z‖ + 1))
              ≤ (r₀ / (2 * (‖m₀ - z‖ + 1))) * (2 * (‖m₀ - z‖ + 1)) := hmul
            _ = r₀ := div_mul_cancel₀ r₀ hne_den
        have hnn_norm : 0 ≤ ‖m₀ - z‖ := norm_nonneg _
        have hextra : 0 < lam * (‖m₀ - z‖ + 2) := mul_pos hlam_pos (by linarith)
        have hsplit : lam * ‖m₀ - z‖ + lam * (‖m₀ - z‖ + 2) = lam * (2 * (‖m₀ - z‖ + 1)) := by ring
        linarith
      have hw_ya : wRay (P a) y₀ = 1 := hw_ball y₀ hy₀_in_ball
      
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
      have hy₀_int : y₀ ∈ triInt2D (p₁, p₂, p₃) := by
        rw [← hy₀_comb]
        exact hPosBaryInInt p₁ p₂ p₃ hdet₀ α₀ β₀ γ₀ hα₀ hβ₀ hγ₀ hsum₀
      have hy₀_not_edge_b : y₀ ∉ polyEdgeSet2D (P b) :=
        Set.disjoint_left.mp (hDisjIntEdge b (p₁, p₂, p₃) ht₀) hy₀_int
      have hy₀_Db : y₀ ∈ D b := by
        simp only [D, Set.mem_iUnion]
        exact ⟨(p₁, p₂, p₃), ht₀, hy₀_int.1⟩
      have hw_yb : wRay (P b) y₀ = 1 := ((hPT b).2.2.2.2.1 y₀ hy₀_not_edge_b).1.mp hy₀_Db
      
      have hy₀_sq : y₀ ∈ closedSquare2 R₀ := hUSubSq (by
        rw [hUEq]
        fin_cases b
        · exact Or.inl (Or.inl hy₀_Db)
        · exact Or.inl (Or.inr hy₀_Db)
        · exact Or.inr hy₀_Db)
      have hy₀_x_lt : |y₀.1| < R₀ := by
        rcases lt_or_eq_of_le hy₀_sq.1 with hlt | heq_abs
        · exact hlt
        · exfalso
          have hy1_comb : α₀ * p₁.1 + β₀ * p₂.1 + γ₀ * p₃.1 = y₀.1 := by
            simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hy₀_comb
          rw [← hy1_comb] at heq_abs
          obtain ⟨he21, he31⟩ := hStrictCvx3 α₀ β₀ γ₀ p₁.1 p₂.1 p₃.1 R₀ hα₀ hβ₀ hγ₀ hsum₀
            hp1_sq1 hp2_sq1 hp3_sq1 heq_abs
          simp only [det2D, Prod.fst_sub, Prod.snd_sub, he21, he31, sub_self, zero_mul, mul_zero] at hdet₀
          linarith
      have hy₀_y_lt : |y₀.2| < R₀ := by
        rcases lt_or_eq_of_le hy₀_sq.2 with hlt | heq_abs
        · exact hlt
        · exfalso
          have hy2_comb : α₀ * p₁.2 + β₀ * p₂.2 + γ₀ * p₃.2 = y₀.2 := by
            simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hy₀_comb
          rw [← hy2_comb] at heq_abs
          obtain ⟨he21, he31⟩ := hStrictCvx3 α₀ β₀ γ₀ p₁.2 p₂.2 p₃.2 R₀ hα₀ hβ₀ hγ₀ hsum₀
            hp1_sq2 hp2_sq2 hp3_sq2 heq_abs
          simp only [det2D, Prod.fst_sub, Prod.snd_sub, he21, he31, sub_self, zero_mul, mul_zero] at hdet₀
          linarith
      have hw_sq_y0 : wRay (squareLoop2D R₀) y₀ = 1 :=
        hWind.2.2.2.2.2 R₀ hR₀_pos y₀ hy₀_x_lt hy₀_y_lt
      have hsum_y0 := hSumWind y₀
      rw [hw_sq_y0] at hsum_y0
      have hw0_nn : 0 ≤ wRay (P 0) y₀ := by rcases hWRay01 0 y₀ with h | h <;> omega
      have hw1_nn : 0 ≤ wRay (P 1) y₀ := by rcases hWRay01 1 y₀ with h | h <;> omega
      have hw2_nn : 0 ≤ wRay (P 2) y₀ := by rcases hWRay01 2 y₀ with h | h <;> omega
      fin_cases a <;> fin_cases b
      all_goals try exact hab rfl
      all_goals
        dsimp at hw_ya hw_yb
        omega
    have hCrossDisjInt : ∀ a b : Fin 3, a ≠ b → ∀ t₁ ∈ tris a, ∀ t₂ ∈ tris b,
        Disjoint (triInt2D t₁) (triInt2D t₂) := by
      intro a b hab t₁ ht₁ t₂ ht₂
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have hza : z ∈ D a := by simp only [D, Set.mem_iUnion]; exact ⟨t₁, ht₁, hz1.1⟩
      have hzb : z ∈ D b := by simp only [D, Set.mem_iUnion]; exact ⟨t₂, ht₂, hz2.1⟩
      have hz_edge_a := hOverlapOneSide a b hab z hza hzb
      exact Set.disjoint_left.mp (hDisjIntEdge a t₁ ht₁) hz1 hz_edge_a
    have hPairAll : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) allTris := by
      dsimp only [allTris]
      rw [List.pairwise_append]
      refine ⟨?_, (hPT 2).2.2.1, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨(hPT 0).2.2.1, (hPT 1).2.2.1, fun t₁ ht₁ t₂ ht₂ =>
          hCrossDisjInt 0 1 (by decide) t₁ ht₁ t₂ ht₂⟩
      · intro t₁ ht₁ t₂ ht₂
        rw [List.mem_append] at ht₁
        rcases ht₁ with h0 | h1
        · exact hCrossDisjInt 0 2 (by decide) t₁ h0 t₂ ht₂
        · exact hCrossDisjInt 1 2 (by decide) t₁ h1 t₂ ht₂
    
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
    have hConfAll : ∀ t₁ ∈ allTris, ∀ t₂ ∈ allTris,
        triHull2D t₁ ∩ triHull2D t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      intro t₁ ht₁ t₂ ht₂
      obtain ⟨a, hta⟩ := (hMemAllTris t₁).mp ht₁
      obtain ⟨b, htb⟩ := (hMemAllTris t₂).mp ht₂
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
    
    refine ⟨allTris, ?_, ?_, hPairAll, hUEqSq, hConfAll, ?_⟩
    · dsimp only [allTris]
      intro hnil
      have h01 := (List.append_eq_nil_iff.mp hnil).1
      exact hTrisNe 0 (List.append_eq_nil_iff.mp h01).1
    · intro t ht
      obtain ⟨a, hta⟩ := (hMemAllTris t).mp ht
      obtain ⟨h1, h2, h3, _⟩ := (hPT a).2.1 t hta
      exact ⟨⟨a, h1, h2, h3⟩, hDetPos a t hta⟩
    · intro r
      obtain ⟨t, ht, hseg_t⟩ := hEdges 0 r
      have ht_all : t ∈ allTris := (hMemAllTris t).mpr ⟨0, ht⟩
      have huv : (P 0)[r.val]'r.isLt ≠
          (P 0)[(r.val + 1) % (P 0).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) :=
        (hSimp 0).2.1 r
      refine ⟨t, ht_all, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hseg_t
      rcases hseg_t with h | h | h
      · rw [hSegEnd _ _ t.1 t.2.1 huv h]
        intro w hw; simp at hw ⊢; tauto
      · rw [hSegEnd _ _ t.2.1 t.2.2 huv h]
        intro w hw; simp at hw ⊢; tauto
      · rw [hSegEnd _ _ t.2.2 t.1 huv h]
        intro w hw; simp at hw ⊢; tauto
  
  have hPillar4 :
      ∀ (y_L y_R : ℝ) (Q'' : List (ℝ × ℝ))
        (allTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (hy_L : |y_L| < R₀ / 2)
        (hy_R : |y_R| < R₀ / 2)
        (hQNodup : Q.Nodup)
        (hPairMap : ∀ m : Fin Q.length, ∃ r : Fin Q''.length,
          ({Q[m.val]'m.isLt, Q[(m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} : Set (ℝ × ℝ)) =
          ({Q''[r.val]'r.isLt, Q''[(r.val + 1) % Q''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Set (ℝ × ℝ)))
        (hAllNe : allTris ≠ [])
        (hAllVertsDet : ∀ t ∈ allTris,
          t.1 ∈ slabMeshVerts2D R₀ y_L y_R Q ∧
          t.2.1 ∈ slabMeshVerts2D R₀ y_L y_R Q ∧
          t.2.2 ∈ slabMeshVerts2D R₀ y_L y_R Q ∧
          0 < det2D (t.2.1 - t.1) (t.2.2 - t.1))
        (hPairAll : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) allTris)
        (hCovAll : (⋃ t ∈ allTris, triHull2D t) = closedSquare2 R₀)
        (hConfAll : ∀ t₁ ∈ allTris, ∀ t₂ ∈ allTris,
          triHull2D t₁ ∩ triHull2D t₂ =
            convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}))
        (hEdgesQ'' : ∀ r : Fin Q''.length, ∃ t ∈ allTris,
          ({Q''[r.val]'r.isLt, Q''[(r.val + 1) % Q''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Set (ℝ × ℝ)) ⊆
            ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ))),
      ∃ idxTris : List (ℕ × ℕ × ℕ × ℤ),
        IsIndexedSquareMesh2D R₀ y_L y_R Q idxTris := by
    clear hPillar1 hPillar2 hPillar3 hWind hPoly2D hSimple
    intro y_L y_R Q'' allTris hy_L hy_R hQNodup hPairMap hAllNe hAllVertsDet hPairAll hCovAll hConfAll hEdgesQ''
    classical
    set B_verts : List (ℝ × ℝ) :=
      [(-R₀, -R₀), (R₀, -R₀), (R₀, R₀), (-R₀, R₀), (-R₀, y_L), (R₀, y_R)]
    set V := slabMeshVerts2D R₀ y_L y_R Q
    have hVEq : V = Q ++ B_verts := rfl
    
    have hBNodup : B_verts.Nodup := by
      rcases abs_lt.mp hy_L with ⟨hyL1, hyL2⟩
      rcases abs_lt.mp hy_R with ⟨hyR1, hyR2⟩
      dsimp only [B_verts]
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> linarith
      · rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> linarith
        · rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
            rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> linarith
          · rw [List.nodup_cons]
            refine ⟨?_, ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
              rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
            · rw [List.nodup_cons]
              refine ⟨?_, List.nodup_singleton _⟩
              simp only [List.mem_singleton, Prod.mk.injEq]
              rintro ⟨h, _⟩; linarith
    have hDisjQB : ∀ a ∈ Q, ∀ b ∈ B_verts, a ≠ b := by
      intro a ha b hb heq
      have ha1 := (hBound a ha).1
      subst heq
      dsimp only [B_verts] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        { simp only [abs_neg, abs_of_pos (by linarith : 0 < R₀)] at ha1; linarith }
    have hVNodup : V.Nodup := by
      rw [hVEq]
      exact List.nodup_append.mpr ⟨hQNodup, hBNodup, hDisjQB⟩
    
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
    let sort3Nat : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ := fun a b c =>
      if a ≤ b then
        if b ≤ c then (a, b, c)
        else if a ≤ c then (a, c, b)
        else (c, a, b)
      else
        if a ≤ c then (b, a, c)
        else if b ≤ c then (b, c, a)
        else (c, b, a)
    have hSort3Props : ∀ (a b c L : ℕ),
        a < L → b < L → c < L → a ≠ b → b ≠ c → a ≠ c →
        let s := sort3Nat a b c
        (s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧ s.2.2 < L) ∧
        (s = (a, b, c) ∨ s = (a, c, b) ∨ s = (b, a, c) ∨
         s = (b, c, a) ∨ s = (c, a, b) ∨ s = (c, b, a)) := by
      intro a b c L ha hb hc hab hbc hac
      dsimp only [sort3Nat]
      split_ifs <;> dsimp only <;> refine ⟨by omega, by simp⟩
    
    have hEdgesPerm6 : ∀ (u v w p₁ p₂ p₃ : ℝ × ℝ),
        ((p₁, p₂, p₃) = (u, v, w) ∨ (p₁, p₂, p₃) = (u, w, v) ∨
         (p₁, p₂, p₃) = (v, u, w) ∨ (p₁, p₂, p₃) = (v, w, u) ∨
         (p₁, p₂, p₃) = (w, u, v) ∨ (p₁, p₂, p₃) = (w, v, u)) →
        triEdges2D (p₁, p₂, p₃) = triEdges2D (u, v, w) := by
      intro u v w p₁ p₂ p₃ hperm
      have hsym_uv : segment ℝ v u = segment ℝ u v := segment_symm ℝ v u
      have hsym_vw : segment ℝ w v = segment ℝ v w := segment_symm ℝ w v
      have hsym_wu : segment ℝ u w = segment ℝ w u := segment_symm ℝ u w
      rcases hperm with h | h | h | h | h | h <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      · rfl
      · ext z; simp only [triEdges2D, Set.mem_union, hsym_wu, hsym_vw, hsym_uv]; tauto
      · ext z; simp only [triEdges2D, Set.mem_union, hsym_wu, hsym_vw, hsym_uv]; tauto
      · ext z; simp only [triEdges2D, Set.mem_union]; tauto
      · ext z; simp only [triEdges2D, Set.mem_union]; tauto
      · ext z; simp only [triEdges2D, Set.mem_union, hsym_wu, hsym_vw, hsym_uv]; tauto
    have hPerm3Tri : ∀ (u v w A B C : ℝ × ℝ),
        0 < det2D (v - u) (w - u) →
        ((A, B, C) = (u, v, w) ∨ (A, B, C) = (u, w, v) ∨
         (A, B, C) = (v, u, w) ∨ (A, B, C) = (v, w, u) ∨
         (A, B, C) = (w, u, v) ∨ (A, B, C) = (w, v, u)) →
        let σ : ℤ := if 0 < det2D (B - A) (C - A) then 1 else -1
        let T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := if 0 < σ then (A, B, C) else (A, C, B)
        (σ = 1 ∨ σ = -1) ∧
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) ∧
        ({A, B, C} : Set (ℝ × ℝ)) = {u, v, w} ∧
        triHull2D T = triHull2D (u, v, w) ∧
        triInt2D T = triInt2D (u, v, w) := by
      intro u v w A B C hdet hperm
      dsimp only
      have hdet_pm : det2D (B - A) (C - A) = det2D (v - u) (w - u) ∨
          det2D (B - A) (C - A) = -det2D (v - u) (w - u) := by
        rcases hperm with h | h | h | h | h | h <;>
          rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
          rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        · left; rfl
        · right; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        · right; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        · left; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        · left; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        · right; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hSetABC : ({A, B, C} : Set (ℝ × ℝ)) = {u, v, w} := by
        rcases hperm with h | h | h | h | h | h <;>
          rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
          rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        · rfl
        · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hSetACB : ({A, C, B} : Set (ℝ × ℝ)) = {u, v, w} := by
        rw [← hSetABC]
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hpermACB : (A, C, B) = (u, v, w) ∨ (A, C, B) = (u, w, v) ∨
          (A, C, B) = (v, u, w) ∨ (A, C, B) = (v, w, u) ∨
          (A, C, B) = (w, u, v) ∨ (A, C, B) = (w, v, u) := by
        rcases hperm with h | h | h | h | h | h <;>
          rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
          rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;> simp
      by_cases hpos : 0 < det2D (B - A) (C - A)
      · rw [ite_eq_left hpos]
        simp only [show (0 : ℤ) < 1 by decide, ↓reduceIte]
        have hHull : triHull2D (A, B, C) = triHull2D (u, v, w) := by
          unfold triHull2D; rw [hSetABC]
        have hEdges := hEdgesPerm6 u v w A B C hperm
        exact ⟨by simp, hpos, hSetABC, hHull, by unfold triInt2D; rw [hHull, hEdges]⟩
      · rw [ite_eq_right hpos]
        simp only [show ¬ ((0 : ℤ) < -1) by decide, ↓reduceIte]
        have hdet_neg : det2D (B - A) (C - A) = -det2D (v - u) (w - u) :=
          hdet_pm.resolve_left (fun h => hpos (h ▸ hdet))
        have hdet_flip : 0 < det2D (C - A) (B - A) := by
          have hrel : det2D (C - A) (B - A) = -det2D (B - A) (C - A) := by
            simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        have hHull : triHull2D (A, C, B) = triHull2D (u, v, w) := by
          unfold triHull2D; rw [hSetACB]
        have hEdges := hEdgesPerm6 u v w A C B hpermACB
        exact ⟨by simp, hdet_flip, hSetABC, hHull, by unfold triInt2D; rw [hHull, hEdges]⟩
    
    let encodeTri : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℕ × ℕ × ℕ × ℤ := fun t =>
      let s := sort3Nat (idxInV t.1) (idxInV t.2.1) (idxInV t.2.2)
      let A := V.getD s.1 (0, 0)
      let B := V.getD s.2.1 (0, 0)
      let C := V.getD s.2.2 (0, 0)
      let σ : ℤ := if 0 < det2D (B - A) (C - A) then 1 else -1
      (s.1, s.2.1, s.2.2, σ)
    have hEncodeSpec : ∀ t ∈ allTris,
        let e := encodeTri t
        e.1 < e.2.1 ∧ e.2.1 < e.2.2.1 ∧ e.2.2.1 < V.length ∧
        (e.2.2.2 = 1 ∨ e.2.2.2 = -1) ∧
        0 < det2D ((idxTri2D V e).2.1 - (idxTri2D V e).1)
                  ((idxTri2D V e).2.2 - (idxTri2D V e).1) ∧
        ({V.getD e.1 (0, 0), V.getD e.2.1 (0, 0), V.getD e.2.2.1 (0, 0)} : Set (ℝ × ℝ)) =
          {t.1, t.2.1, t.2.2} ∧
        triHull2D (idxTri2D V e) = triHull2D t ∧
        triInt2D (idxTri2D V e) = triInt2D t := by
      intro t ht
      rcases t with ⟨u, v, w⟩
      obtain ⟨huV, hvV, hwV, hdet⟩ := hAllVertsDet (u, v, w) ht
      obtain ⟨hu_lt, hu_get⟩ := hIdxProps u huV
      obtain ⟨hv_lt, hv_get⟩ := hIdxProps v hvV
      obtain ⟨hw_lt, hw_get⟩ := hIdxProps w hwV
      have huv_ne : idxInV u ≠ idxInV v := by
        intro heq
        have hpt : u = v := by rw [← hu_get, ← hv_get, heq]
        subst hpt
        have hz : det2D (u - u) (w - u) = 0 := by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      have hvw_ne : idxInV v ≠ idxInV w := by
        intro heq
        have hpt : v = w := by rw [← hv_get, ← hw_get, heq]
        subst hpt
        have hz : det2D (v - u) (v - u) = 0 := by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      have huw_ne : idxInV u ≠ idxInV w := by
        intro heq
        have hpt : u = w := by rw [← hu_get, ← hw_get, heq]
        subst hpt
        have hz : det2D (v - u) (u - u) = 0 := by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      obtain ⟨⟨hs12, hs23, hs3L⟩, hs_perm⟩ :=
        hSort3Props (idxInV u) (idxInV v) (idxInV w) V.length hu_lt hv_lt hw_lt huv_ne hvw_ne huw_ne
      set s := sort3Nat (idxInV u) (idxInV v) (idxInV w)
      have hperm_pts :
          (V.getD s.1 (0, 0), V.getD s.2.1 (0, 0), V.getD s.2.2 (0, 0)) = (u, v, w) ∨
          (V.getD s.1 (0, 0), V.getD s.2.1 (0, 0), V.getD s.2.2 (0, 0)) = (u, w, v) ∨
          (V.getD s.1 (0, 0), V.getD s.2.1 (0, 0), V.getD s.2.2 (0, 0)) = (v, u, w) ∨
          (V.getD s.1 (0, 0), V.getD s.2.1 (0, 0), V.getD s.2.2 (0, 0)) = (v, w, u) ∨
          (V.getD s.1 (0, 0), V.getD s.2.1 (0, 0), V.getD s.2.2 (0, 0)) = (w, u, v) ∨
          (V.getD s.1 (0, 0), V.getD s.2.1 (0, 0), V.getD s.2.2 (0, 0)) = (w, v, u) := by
        rcases hs_perm with h | h | h | h | h | h <;> rw [h]
        · exact Or.inl (by dsimp only; rw [hu_get, hv_get, hw_get])
        · exact Or.inr (Or.inl (by dsimp only; rw [hu_get, hv_get, hw_get]))
        · exact Or.inr (Or.inr (Or.inl (by dsimp only; rw [hu_get, hv_get, hw_get])))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only; rw [hu_get, hv_get, hw_get]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only; rw [hu_get, hv_get, hw_get])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by dsimp only; rw [hu_get, hv_get, hw_get])))))
      obtain ⟨hσ, hdetT, hSetT, hHullT, hIntT⟩ :=
        hPerm3Tri u v w (V.getD s.1 (0, 0)) (V.getD s.2.1 (0, 0)) (V.getD s.2.2 (0, 0)) hdet hperm_pts
      dsimp only [encodeTri, idxTri2D]
      exact ⟨hs12, hs23, hs3L, hσ, hdetT, hSetT, hHullT, hIntT⟩
    let idxTris := allTris.map encodeTri
    refine ⟨idxTris, hy_L, hy_R, hVNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hnil
      exact hAllNe (List.map_eq_nil_iff.mp hnil)
    · intro e he
      rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
      obtain ⟨h1, h2, h3, h4, h5, _, _, _⟩ := hEncodeSpec t ht
      exact ⟨h1, h2, h3, h4, h5⟩
    · dsimp only [idxTris]
      rw [List.pairwise_map]
      refine hPairAll.imp_of_mem ?_
      intro t₁ t₂ ht₁ ht₂ hdisj
      rw [(hEncodeSpec t₁ ht₁).2.2.2.2.2.2.2, (hEncodeSpec t₂ ht₂).2.2.2.2.2.2.2]
      exact hdisj
    · rw [← hCovAll]
      ext z
      simp only [idxTris, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hz⟩
        rw [(hEncodeSpec t ht).2.2.2.2.2.2.1] at hz
        exact ⟨t, ht, hz⟩
      · rintro ⟨t, ht, hz⟩
        refine ⟨encodeTri t, ⟨t, ht, rfl⟩, ?_⟩
        rwa [(hEncodeSpec t ht).2.2.2.2.2.2.1]
    · intro e₁ he₁ e₂ he₂
      rcases List.mem_map.mp he₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp he₂ with ⟨t₂, ht₂, rfl⟩
      obtain ⟨_, _, _, _, _, hSet1, hHull1, _⟩ := hEncodeSpec t₁ ht₁
      obtain ⟨_, _, _, _, _, hSet2, hHull2, _⟩ := hEncodeSpec t₂ ht₂
      rw [hHull1, hHull2, hSet1, hSet2, hConfAll t₁ ht₁ t₂ ht₂]
    · intro m
      obtain ⟨r, hr_eq⟩ := hPairMap m
      obtain ⟨t, ht, hsub_t⟩ := hEdgesQ'' r
      have hsub_Q :
          ({Q[m.val]'m.isLt, Q[(m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} : Set (ℝ × ℝ)) ⊆
            {t.1, t.2.1, t.2.2} := hr_eq.trans_subset hsub_t
      obtain ⟨he12, he23, he3L, _, _, hSet_e, _, _⟩ := hEncodeSpec t ht
      set e := encodeTri t
      have he_mem : e ∈ idxTris := List.mem_map.mpr ⟨t, ht, rfl⟩
      refine ⟨e, he_mem, ?_⟩
      have hLookupInj : ∀ (idx : ℕ) (hidx : idx < Q.length),
          Q[idx]'hidx ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
          idx ∈ ({e.1, e.2.1, e.2.2.1} : Set ℕ) := by
        intro idx hidx hmem_t
        rw [← hSet_e] at hmem_t
        have hidxV : idx < V.length := by rw [hVEq, List.length_append]; omega
        have hVQ : V[idx]'hidxV = Q[idx]'hidx := by
          simp only [hVEq]
          exact List.getElem_append_left hidx
        have he1_lt : e.1 < V.length := by omega
        have he2_lt : e.2.1 < V.length := by omega
        have he3_lt : e.2.2.1 < V.length := he3L
        rw [List.getD_eq_getElem _ _ he1_lt, List.getD_eq_getElem _ _ he2_lt,
          List.getD_eq_getElem _ _ he3_lt, ← hVQ] at hmem_t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_t ⊢
        rcases hmem_t with h | h | h
        · exact Or.inl ((hVNodup.getElem_inj_iff).mp h)
        · exact Or.inr (Or.inl ((hVNodup.getElem_inj_iff).mp h))
        · exact Or.inr (Or.inr ((hVNodup.getElem_inj_iff).mp h))
      rintro idx (rfl | rfl)
      · exact hLookupInj m.val m.isLt (hsub_Q (by simp))
      · exact hLookupInj ((m.val + 1) % Q.length)
          (Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)) (hsub_Q (by simp))
  
  obtain ⟨_, hRotPropsFull, hs1⟩ := hPillar1
  obtain ⟨hQNodup, Q'', k_max, _, _, hSimp'', hMem'', _, hPairMap, hPos0, hk_lo, hk_hi, hExt⟩ :=
    hs1 Q hSimple
  have h0 : 0 < Q''.length := by linarith [hSimp''.1]
  obtain ⟨hSpread, hXBound⟩ := hExt h0 hk_hi
  have hBound'' : ∀ p ∈ Q'', |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 :=
    fun p hp => hBound p ((hMem'' p).mp hp)
  let y_L : ℝ := (Q''[0]'h0).2
  let y_R : ℝ := (Q''[k_max]'hk_hi).2
  have hy_L : |y_L| < R₀ / 2 := (hBound'' (Q''[0]'h0) (List.getElem_mem _)).2
  have hy_R : |y_R| < R₀ / 2 := (hBound'' (Q''[k_max]'hk_hi) (List.getElem_mem _)).2
  have hRotProps7 : ∀ (M : List (ℝ × ℝ)) (u : ℕ) (hM : IsSimplePoly2D M), u < M.length →
      let R := rotList2D M u
      R.length = M.length ∧
      (∀ (r : ℕ) (hr : r < R.length),
        R[r]'hr = M[(r + u) % M.length]'(Nat.mod_lt _ (by linarith [hM.1]))) ∧
      R.Nodup ∧
      (∀ v : ℝ × ℝ, v ∈ R ↔ v ∈ M) ∧
      IsSimplePoly2D R ∧
      polyEdgeSet2D R = polyEdgeSet2D M ∧
      (∀ x : ℝ × ℝ, wRay R x = wRay M x) := by
    intro M u hM hu
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, _⟩ := hRotPropsFull M u hM hu
    exact ⟨c1, c2, c3, c4, c5, c6, c7⟩
  obtain ⟨P_bot, P_top, hSimpBot, hSimpTop, hVertsBot, hVertsTop,
      hPos1, hPos2, hSumWind, hOverlap⟩ :=
    hPillar2 hRotProps7 Q'' k_max hSimp'' hBound'' hk_lo hk_hi h0 hSpread hXBound
  let P : Fin 3 → List (ℝ × ℝ) := ![Q'', P_bot, P_top]
  have hSimpP : ∀ a : Fin 3, IsSimplePoly2D (P a) := by
    intro a
    fin_cases a
    · exact hSimp''
    · exact hSimpBot
    · exact hSimpTop
  let B_verts : List (ℝ × ℝ) :=
    [(-R₀, -R₀), (R₀, -R₀), (R₀, R₀), (-R₀, R₀), (-R₀, y_L), (R₀, y_R)]
  have hQ''InSq : ∀ v ∈ Q'', v ∈ closedSquare2 R₀ := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := hBound'' v hv
    exact ⟨by linarith, by linarith⟩
  have hBInSq : ∀ v ∈ B_verts, v ∈ closedSquare2 R₀ := by
    intro v hv
    dsimp only [B_verts] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have hR0_pos : 0 < R₀ := by linarith
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only; rw [abs_neg, abs_of_pos hR0_pos],
             by dsimp only; rw [abs_neg, abs_of_pos hR0_pos]⟩
    · exact ⟨by dsimp only; rw [abs_of_pos hR0_pos],
             by dsimp only; rw [abs_neg, abs_of_pos hR0_pos]⟩
    · exact ⟨by dsimp only; rw [abs_of_pos hR0_pos],
             by dsimp only; rw [abs_of_pos hR0_pos]⟩
    · exact ⟨by dsimp only; rw [abs_neg, abs_of_pos hR0_pos],
             by dsimp only; rw [abs_of_pos hR0_pos]⟩
    · exact ⟨by dsimp only; rw [abs_neg, abs_of_pos hR0_pos], by dsimp only; linarith⟩
    · exact ⟨by dsimp only; rw [abs_of_pos hR0_pos], by dsimp only; linarith⟩
  have hInSqP : ∀ a : Fin 3, ∀ v ∈ P a, v ∈ closedSquare2 R₀ := by
    intro a v hv
    fin_cases a
    · exact hQ''InSq v hv
    · rcases hVertsBot v hv with hvQ | hvB
      · exact hQ''InSq v hvQ
      · exact hBInSq v hvB
    · rcases hVertsTop v hv with hvQ | hvB
      · exact hQ''InSq v hvQ
      · exact hBInSq v hvB
  have hPosWindP : ∀ a : Fin 3, ∃ x : ℝ × ℝ, x ∉ polyEdgeSet2D (P a) ∧ wRay (P a) x = 1 := by
    intro a
    fin_cases a
    · exact hPos0
    · exact hPos1
    · exact hPos2
  obtain ⟨allTris, hAllNe, hAllVertsDet0, hPairAll, hCovAll, hConfAll, hEdgesQ''⟩ :=
    hPillar3 P (by linarith) hSimpP hInSqP hPosWindP hSumWind hOverlap
  have hPaInSlab : ∀ a : Fin 3, ∀ v ∈ P a, v ∈ slabMeshVerts2D R₀ y_L y_R Q := by
    intro a v hv
    change v ∈ Q ++ B_verts
    rw [List.mem_append]
    fin_cases a
    · exact Or.inl ((hMem'' v).mp hv)
    · rcases hVertsBot v hv with hvQ | hvB
      · exact Or.inl ((hMem'' v).mp hvQ)
      · exact Or.inr hvB
    · rcases hVertsTop v hv with hvQ | hvB
      · exact Or.inl ((hMem'' v).mp hvQ)
      · exact Or.inr hvB
  have hAllVertsDet : ∀ t ∈ allTris,
      t.1 ∈ slabMeshVerts2D R₀ y_L y_R Q ∧
      t.2.1 ∈ slabMeshVerts2D R₀ y_L y_R Q ∧
      t.2.2 ∈ slabMeshVerts2D R₀ y_L y_R Q ∧
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
    intro t ht
    obtain ⟨⟨a, h1, h2, h3⟩, hdet⟩ := hAllVertsDet0 t ht
    exact ⟨hPaInSlab a t.1 h1, hPaInSlab a t.2.1 h2, hPaInSlab a t.2.2 h3, hdet⟩
  obtain ⟨idxTris, hMesh⟩ :=
    hPillar4 y_L y_R Q'' allTris hy_L hy_R hQNodup hPairMap
      hAllNe hAllVertsDet hPairAll hCovAll hConfAll hEdgesQ''
  exact ⟨y_L, y_R, idxTris, hMesh⟩


theorem static_box_kf_and_cone_tet_partition : (∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      (interior (polyCellSet (tetCell T))).Nonempty ∧
      Set.MapsTo (tetAffineMap T S) (polyCellSet (tetCell T)) (polyCellSet (tetCell S)) ∧
      (tetAffineMap T S T.1 = S.1 ∧ tetAffineMap T S T.2.1 = S.2.1 ∧
       tetAffineMap T S T.2.2.1 = S.2.2.1 ∧ tetAffineMap T S T.2.2.2 = S.2.2.2) ∧
      ∀ x : R3, tetAffineMap S T (tetAffineMap T S x) = x) ∧
    ∀ (R₀ y_L y_R t₁ t₂ z_hi : ℝ) (Q : List (ℝ × ℝ))
      (idxTris : List (ℕ × ℕ × ℕ × ℤ)) (v_top : R3),
      2 < R₀ → t₁ < t₂ → t₂ ≤ z_hi → z_hi < v_top 2 →
      |v_top 0| < R₀ / 2 → |v_top 1| < R₀ / 2 →
      IsIndexedSquareMesh2D R₀ y_L y_R Q idxTris →
      let V := slabMeshVerts2D R₀ y_L y_R Q
      let L := subslabFullPairList R₀ y_L y_R V V idxTris t₁ t₂ z_hi v_top
      L ≠ [] ∧
      (∀ p ∈ L, 0 < tetDet p.2) ∧
      IsPolyCellPartition (box3D R₀ t₁ (v_top 2 + 1)) (L.map (fun p => tetCell p.2)) :=
by
  have mkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have mkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have mkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have lift_0 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 0 = p.1 := fun _ _ => rfl
  have lift_1 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 1 = p.2 := fun _ _ => rfl
  have lift_2 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 2 = z := fun _ _ => rfl
  have hExtR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i <;> assumption
  have hBoxConvAll : ∀ R₀ z_a z_b : ℝ, Convex ℝ (box3D R₀ z_a z_b) := by
    intro R₀ z_a z_b x hx y hy u v hu hv huv
    refine ⟨?_, ?_, ?_, ?_⟩
    · change |u * x 0 + v * y 0| ≤ R₀
      calc |u * x 0 + v * y 0|
          ≤ |u * x 0| + |v * y 0| := abs_add_le _ _
        _ = u * |x 0| + v * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * R₀ + v * R₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1 hu) (mul_le_mul_of_nonneg_left hy.1 hv)
        _ = R₀ := by linear_combination R₀ * huv
    · change |u * x 1 + v * y 1| ≤ R₀
      calc |u * x 1 + v * y 1|
          ≤ |u * x 1| + |v * y 1| := abs_add_le _ _
        _ = u * |x 1| + v * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * R₀ + v * R₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.1 hu) (mul_le_mul_of_nonneg_left hy.2.1 hv)
        _ = R₀ := by linear_combination R₀ * huv
    · change z_a ≤ u * x 2 + v * y 2
      calc z_a = u * z_a + v * z_a := by linear_combination -z_a * huv
        _ ≤ u * x 2 + v * y 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 hu) (mul_le_mul_of_nonneg_left hy.2.2.1 hv)
    · change u * x 2 + v * y 2 ≤ z_b
      calc u * x 2 + v * y 2
          ≤ u * z_b + v * z_b :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 hu) (mul_le_mul_of_nonneg_left hy.2.2.2 hv)
        _ = z_b := by linear_combination z_b * huv
  have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hInnerCross : ∀ a b c : R3, inner ℝ (crossR3 a b) c = det3Vec c a b := by
    intro a b c
    rw [hInner]
    dsimp only [crossR3, det3Vec]
    rw [mkR3_0, mkR3_1, mkR3_2]
    ring
  have hCramerVec : ∀ e₁ e₂ e₃ u : R3,
      inner ℝ (crossR3 e₂ e₃) u • e₁ +
      inner ℝ (crossR3 e₃ e₁) u • e₂ +
      inner ℝ (crossR3 e₁ e₂) u • e₃ =
        det3Vec e₁ e₂ e₃ • u := by
    intro e₁ e₂ e₃ u
    simp only [hInner]
    dsimp only [crossR3, det3Vec]
    simp only [mkR3_0, mkR3_1, mkR3_2]
    apply hExtR3
    · change _ * e₁ 0 + _ * e₂ 0 + _ * e₃ 0 = _ * u 0; ring
    · change _ * e₁ 1 + _ * e₂ 1 + _ * e₃ 1 = _ * u 1; ring
    · change _ * e₁ 2 + _ * e₂ 2 + _ * e₃ 2 = _ * u 2; ring
  have hTetRecon : ∀ (T : Tet3), tetDet T ≠ 0 → ∀ x : R3,
      tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
      tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
    intro T hD x
    have hCr := hCramerVec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (x - T.1)
    have hDiv : (tetDet T)⁻¹ • (inner ℝ (tetNormal1 T) (x - T.1) • (T.2.1 - T.1) +
        inner ℝ (tetNormal2 T) (x - T.1) • (T.2.2.1 - T.1) +
        inner ℝ (tetNormal3 T) (x - T.1) • (T.2.2.2 - T.1)) = x - T.1 := by
      have hD' : det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) ≠ 0 := hD
      dsimp only [tetNormal1, tetNormal2, tetNormal3, tetDet]
      rw [hCr, smul_smul, inv_mul_cancel₀ hD', one_smul]
    simp only [smul_add, smul_smul, inv_mul_eq_div] at hDiv
    change tetBary1 T x • (T.2.1 - T.1) + tetBary2 T x • (T.2.2.1 - T.1) +
      tetBary3 T x • (T.2.2.2 - T.1) = x - T.1 at hDiv
    have hComb : tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 =
        T.1 + (tetBary1 T x • (T.2.1 - T.1) + tetBary2 T x • (T.2.2.1 - T.1) +
          tetBary3 T x • (T.2.2.2 - T.1)) := by
      dsimp only [tetBary0]
      apply hExtR3 <;> { simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring }
    rw [hComb, hDiv, add_sub_cancel]
  have hTetBaryOfComb : ∀ (T : Tet3), tetDet T ≠ 0 →
      ∀ (w₀ w₁ w₂ w₃ : ℝ) (x : R3),
        w₀ + w₁ + w₂ + w₃ = 1 →
        x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2 →
        tetBary0 T x = w₀ ∧ tetBary1 T x = w₁ ∧ tetBary2 T x = w₂ ∧ tetBary3 T x = w₃ := by
    intro T hD w₀ w₁ w₂ w₃ x hsum hx
    have hdiff : x - T.1 =
        w₁ • (T.2.1 - T.1) + w₂ • (T.2.2.1 - T.1) + w₃ • (T.2.2.2 - T.1) := by
      rw [hx]
      have hw0 : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
      rw [hw0]
      apply hExtR3 <;> { simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring }
    have hb1 : tetBary1 T x = w₁ := by
      dsimp only [tetBary1, tetNormal1, tetDet]
      rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          hInnerCross, hInnerCross, hInnerCross]
      have hd : det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) ≠ 0 := hD
      have h12 : det3Vec (T.2.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) = 0 := by
        dsimp only [det3Vec]; ring
      have h13 : det3Vec (T.2.2.2 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) = 0 := by
        dsimp only [det3Vec]; ring
      rw [h12, h13, mul_zero, mul_zero, add_zero, add_zero, mul_div_cancel_right₀ _ hd]
    have hb2 : tetBary2 T x = w₂ := by
      dsimp only [tetBary2, tetNormal2, tetDet]
      rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          hInnerCross, hInnerCross, hInnerCross]
      have hd : det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) ≠ 0 := hD
      have h21 : det3Vec (T.2.1 - T.1) (T.2.2.2 - T.1) (T.2.1 - T.1) = 0 := by
        dsimp only [det3Vec]; ring
      have h22 : det3Vec (T.2.2.1 - T.1) (T.2.2.2 - T.1) (T.2.1 - T.1) =
          det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) := by
        dsimp only [det3Vec]; ring
      have h23 : det3Vec (T.2.2.2 - T.1) (T.2.2.2 - T.1) (T.2.1 - T.1) = 0 := by
        dsimp only [det3Vec]; ring
      rw [h21, h22, h23, mul_zero, mul_zero, zero_add, add_zero, mul_div_cancel_right₀ _ hd]
    have hb3 : tetBary3 T x = w₃ := by
      dsimp only [tetBary3, tetNormal3, tetDet]
      rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          hInnerCross, hInnerCross, hInnerCross]
      have hd : det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) ≠ 0 := hD
      have h31 : det3Vec (T.2.1 - T.1) (T.2.1 - T.1) (T.2.2.1 - T.1) = 0 := by
        dsimp only [det3Vec]; ring
      have h32 : det3Vec (T.2.2.1 - T.1) (T.2.1 - T.1) (T.2.2.1 - T.1) = 0 := by
        dsimp only [det3Vec]; ring
      have h33 : det3Vec (T.2.2.2 - T.1) (T.2.1 - T.1) (T.2.2.1 - T.1) =
          det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) := by
        dsimp only [det3Vec]; ring
      rw [h31, h32, h33, mul_zero, mul_zero, zero_add, zero_add, mul_div_cancel_right₀ _ hd]
    have hb0 : tetBary0 T x = w₀ := by
      dsimp only [tetBary0]
      rw [hb1, hb2, hb3]
      linarith
    exact ⟨hb0, hb1, hb2, hb3⟩
  have hTetCellIff : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x := by
    intro T hDT x
    change (∀ p ∈ tetCell T, inner ℝ p.1 x ≤ p.2) ↔ _
    simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      inner_neg_left]
    have hq : ∀ (n : R3), -inner ℝ n x ≤ -inner ℝ n T.1 ↔ 0 ≤ inner ℝ n (x - T.1) / tetDet T := by
      intro n
      rw [le_div_iff₀ hDT, zero_mul, inner_sub_right]
      constructor <;> intro h <;> linarith
    rw [hq (tetNormal1 T), hq (tetNormal2 T), hq (tetNormal3 T)]
    change (0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x ∧
      inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔ _
    have h0 : inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T ↔
        0 ≤ tetBary0 T x := by
      have hexp : (inner ℝ (tetNormal0 T) (x - T.1)) / tetDet T =
          tetBary1 T x + tetBary2 T x + tetBary3 T x := by
        dsimp only [tetNormal0, tetBary1, tetBary2, tetBary3]
        rw [inner_add_left, inner_add_left, add_div, add_div]
      have hle : inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T ↔
          (inner ℝ (tetNormal0 T) (x - T.1)) / tetDet T ≤ 1 := by
        rw [div_le_iff₀ hDT, one_mul, inner_sub_right]
        constructor <;> intro h <;> linarith
      rw [hle, hexp]
      dsimp only [tetBary0]
      constructor <;> intro h <;> linarith
    rw [h0]
    tauto
  have hPolyConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hxp : inner ℝ p.1 x ≤ p.2 := hx p hp
    have hyp : inner ℝ p.1 y ≤ p.2 := hy p hp
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hxp ha) (mul_le_mul_of_nonneg_left hyp hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hBarySpec : ∀ T : Tet3, 0 < tetDet T →
      (∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2) ∧
      (∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2) := by
    intro T hDT
    have hDne : tetDet T ≠ 0 := ne_of_gt hDT
    have hPartA : ∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2 := by
      intro x
      rw [hTetCellIff T hDT x]
      constructor
      · rintro ⟨h0, h1, h2, h3⟩
        exact ⟨tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x, h0, h1, h2, h3,
          by dsimp only [tetBary0]; ring, (hTetRecon T hDne x).symm⟩
      · rintro ⟨w₀, w₁, w₂, w₃, h0, h1, h2, h3, hsum, hx⟩
        obtain ⟨e0, e1, e2, e3⟩ := hTetBaryOfComb T hDne w₀ w₁ w₂ w₃ x hsum hx
        rw [e0, e1, e2, e3]
        exact ⟨h0, h1, h2, h3⟩
    refine ⟨hPartA, ?_⟩
    let O_T : Set R3 :=
      (({x : R3 | 0 < tetBary0 T x} ∩ {x : R3 | 0 < tetBary1 T x}) ∩
        {x : R3 | 0 < tetBary2 T x}) ∩ {x : R3 | 0 < tetBary3 T x}
    have hCont1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont0 : Continuous (tetBary0 T) :=
      (((continuous_const.sub hCont1).sub hCont2).sub hCont3)
    have hOpenO : IsOpen O_T :=
      (((isOpen_lt continuous_const hCont0).inter (isOpen_lt continuous_const hCont1)).inter
        (isOpen_lt continuous_const hCont2)).inter (isOpen_lt continuous_const hCont3)
    have hSubO : O_T ⊆ polyCellSet (tetCell T) := by
      intro x hx
      rw [hTetCellIff T hDT x]
      exact ⟨le_of_lt hx.1.1.1, le_of_lt hx.1.1.2, le_of_lt hx.1.2, le_of_lt hx.2⟩
    have hO_sub_int : O_T ⊆ interior (polyCellSet (tetCell T)) :=
      interior_maximal hSubO hOpenO
    let c_T : R3 :=
      (1 / 4 : ℝ) • T.1 + (1 / 4 : ℝ) • T.2.1 + (1 / 4 : ℝ) • T.2.2.1 + (1 / 4 : ℝ) • T.2.2.2
    have hInt_eq_O : interior (polyCellSet (tetCell T)) = O_T := by
      apply Set.Subset.antisymm _ hO_sub_int
      intro x hx
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hPertIn : ∀ v : R3,
          let δ : ℝ := (ε / 2) / (‖c_T - v‖ + 1)
          0 < δ ∧ x + δ • (c_T - v) ∈ polyCellSet (tetCell T) := by
        intro v
        let δ : ℝ := (ε / 2) / (‖c_T - v‖ + 1)
        have hden : 0 < ‖c_T - v‖ + 1 := by linarith [norm_nonneg (c_T - v)]
        have hδ : 0 < δ := div_pos (half_pos hε) hden
        refine ⟨hδ, interior_subset (hBall ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hδ)]
        have hlt1 : δ * ‖c_T - v‖ < ε / 2 := by
          dsimp only [δ]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          nlinarith [norm_nonneg (c_T - v)]
        linarith
      let b₀ := tetBary0 T x; let b₁ := tetBary1 T x
      let b₂ := tetBary2 T x; let b₃ := tetBary3 T x
      have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, tetBary0]; ring
      have hbx : x = b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2 :=
        (hTetRecon T hDne x).symm
      obtain ⟨hδ0, hp0⟩ := hPertIn T.1
      obtain ⟨hδ1, hp1⟩ := hPertIn T.2.1
      obtain ⟨hδ2, hp2⟩ := hPertIn T.2.2.1
      obtain ⟨hδ3, hp3⟩ := hPertIn T.2.2.2
      let δ0 := (ε / 2) / (‖c_T - T.1‖ + 1)
      let δ1 := (ε / 2) / (‖c_T - T.2.1‖ + 1)
      let δ2 := (ε / 2) / (‖c_T - T.2.2.1‖ + 1)
      let δ3 := (ε / 2) / (‖c_T - T.2.2.2‖ + 1)
      have heq0 := (hTetBaryOfComb T hDne (b₀ - 3 / 4 * δ0) (b₁ + 1 / 4 * δ0)
          (b₂ + 1 / 4 * δ0) (b₃ + 1 / 4 * δ0) (x + δ0 • (c_T - T.1))
          (by linarith) (by
            rw [hbx]; dsimp only [c_T]
            apply hExtR3 <;> { simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring })).1
      have heq1 := (hTetBaryOfComb T hDne (b₀ + 1 / 4 * δ1) (b₁ - 3 / 4 * δ1)
          (b₂ + 1 / 4 * δ1) (b₃ + 1 / 4 * δ1) (x + δ1 • (c_T - T.2.1))
          (by linarith) (by
            rw [hbx]; dsimp only [c_T]
            apply hExtR3 <;> { simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring })).2.1
      have heq2 := (hTetBaryOfComb T hDne (b₀ + 1 / 4 * δ2) (b₁ + 1 / 4 * δ2)
          (b₂ - 3 / 4 * δ2) (b₃ + 1 / 4 * δ2) (x + δ2 • (c_T - T.2.2.1))
          (by linarith) (by
            rw [hbx]; dsimp only [c_T]
            apply hExtR3 <;> { simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring })).2.2.1
      have heq3 := (hTetBaryOfComb T hDne (b₀ + 1 / 4 * δ3) (b₁ + 1 / 4 * δ3)
          (b₂ + 1 / 4 * δ3) (b₃ - 3 / 4 * δ3) (x + δ3 • (c_T - T.2.2.2))
          (by linarith) (by
            rw [hbx]; dsimp only [c_T]
            apply hExtR3 <;> { simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring })).2.2.2
      have hge0 := ((hTetCellIff T hDT _).mp hp0).1
      have hge1 := ((hTetCellIff T hDT _).mp hp1).2.1
      have hge2 := ((hTetCellIff T hDT _).mp hp2).2.2.1
      have hge3 := ((hTetCellIff T hDT _).mp hp3).2.2.2
      rw [heq0] at hge0; rw [heq1] at hge1; rw [heq2] at hge2; rw [heq3] at hge3
      change ((0 < b₀ ∧ 0 < b₁) ∧ 0 < b₂) ∧ 0 < b₃
      dsimp only [δ0, δ1, δ2, δ3] at hge0 hge1 hge2 hge3
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
    intro x
    rw [hInt_eq_O]
    constructor
    · intro hx
      exact ⟨tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x,
        hx.1.1.1, hx.1.1.2, hx.1.2, hx.2, by dsimp only [tetBary0]; ring, (hTetRecon T hDne x).symm⟩
    · rintro ⟨w₀, w₁, w₂, w₃, h0, h1, h2, h3, hsum, hx⟩
      obtain ⟨e0, e1, e2, e3⟩ := hTetBaryOfComb T hDne w₀ w₁ w₂ w₃ x hsum hx
      change ((0 < tetBary0 T x ∧ 0 < tetBary1 T x) ∧ 0 < tetBary2 T x) ∧ 0 < tetBary3 T x
      rw [e0, e1, e2, e3]
      exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have hAffEval : ∀ (T S : Tet3) (x : R3),
      tetAffineMap T S x =
        tetBary0 T x • S.1 + tetBary1 T x • S.2.1 +
        tetBary2 T x • S.2.2.1 + tetBary3 T x • S.2.2.2 := by
    intro T S x
    have h1 : tetAffineMap T S x = tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) := rfl
    have h2 : tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) =
        S.1 + tetLinearPart T S (x - T.1) := by
      rw [map_sub]
      abel
    rw [h1, h2]
    dsimp only [tetLinearPart, LinearMap.coe_mk, AddHom.coe_mk, tetBary0, tetBary1, tetBary2, tetBary3]
    apply hExtR3 <;> { simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring }
  have hConj1 : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      (interior (polyCellSet (tetCell T))).Nonempty ∧
      Set.MapsTo (tetAffineMap T S) (polyCellSet (tetCell T)) (polyCellSet (tetCell S)) ∧
      (tetAffineMap T S T.1 = S.1 ∧ tetAffineMap T S T.2.1 = S.2.1 ∧
       tetAffineMap T S T.2.2.1 = S.2.2.1 ∧ tetAffineMap T S T.2.2.2 = S.2.2.2) ∧
      ∀ x : R3, tetAffineMap S T (tetAffineMap T S x) = x := by
    intro T S hDT hDS
    have hDneT : tetDet T ≠ 0 := ne_of_gt hDT
    have hDneS : tetDet S ≠ 0 := ne_of_gt hDS
    obtain ⟨hBaryT, hIntT⟩ := hBarySpec T hDT
    obtain ⟨hBaryS, _⟩ := hBarySpec S hDS
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, rfl⟩ := (hBaryT x).mp hx
        let w : Fin 4 → ℝ := fun i =>
          if i.val = 0 then w₀ else if i.val = 1 then w₁ else if i.val = 2 then w₂ else w₃
        let z : Fin 4 → R3 := fun i =>
          if i.val = 0 then T.1 else if i.val = 1 then T.2.1 else if i.val = 2 then T.2.2.1 else T.2.2.2
        have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
          intro i _; fin_cases i <;> assumption
        have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
          rw [Fin.sum_univ_four]; exact hsum
        have hz_mem : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
            z i ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) := by
          intro i _
          apply subset_convexHull ℝ
          fin_cases i <;> simp [z]
        have hmem := (convex_convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)).sum_mem
          hw_nn hw_sum hz_mem
        rw [Fin.sum_univ_four] at hmem
        exact hmem
      · refine convexHull_min ?_ (hPolyConvex (tetCell T))
        rintro v (rfl | rfl | rfl | rfl)
        · exact (hBaryT T.1).mpr ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by ring, by simp⟩
        · exact (hBaryT T.2.1).mpr ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact (hBaryT T.2.2.1).mpr ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact (hBaryT T.2.2.2).mpr ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    · refine ⟨(1 / 4 : ℝ) • T.1 + (1 / 4 : ℝ) • T.2.1 + (1 / 4 : ℝ) • T.2.2.1 + (1 / 4 : ℝ) • T.2.2.2, ?_⟩
      exact (hIntT _).mpr ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num,
        by norm_num, by ring, rfl⟩
    · intro x hx
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hxeq⟩ := (hBaryT x).mp hx
      obtain ⟨e0, e1, e2, e3⟩ := hTetBaryOfComb T hDneT w₀ w₁ w₂ w₃ x hsum hxeq
      refine (hBaryS (tetAffineMap T S x)).mpr ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, ?_⟩
      rw [hAffEval T S x, e0, e1, e2, e3]
    · obtain ⟨a0, a1, a2, a3⟩ := hTetBaryOfComb T hDneT 1 0 0 0 T.1 (by ring) (by simp)
      obtain ⟨b0, b1, b2, b3⟩ := hTetBaryOfComb T hDneT 0 1 0 0 T.2.1 (by ring) (by simp)
      obtain ⟨c0, c1, c2, c3⟩ := hTetBaryOfComb T hDneT 0 0 1 0 T.2.2.1 (by ring) (by simp)
      obtain ⟨d0, d1, d2, d3⟩ := hTetBaryOfComb T hDneT 0 0 0 1 T.2.2.2 (by ring) (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hAffEval, a0, a1, a2, a3]; simp
      · rw [hAffEval, b0, b1, b2, b3]; simp
      · rw [hAffEval, c0, c1, c2, c3]; simp
      · rw [hAffEval, d0, d1, d2, d3]; simp
    · intro x
      obtain ⟨e0, e1, e2, e3⟩ := hTetBaryOfComb S hDneS
        (tetBary0 T x) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x) (tetAffineMap T S x)
        (by dsimp only [tetBary0]; ring) (hAffEval T S x)
      rw [hAffEval S T (tetAffineMap T S x), e0, e1, e2, e3]
      exact hTetRecon T hDneT x
  have hTetHull : ∀ T : Tet3, 0 < tetDet T →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      (interior (polyCellSet (tetCell T))).Nonempty :=
    fun T hT => ⟨(hConj1 T T hT hT).1, (hConj1 T T hT hT).2.1⟩
  have hTriHullDecomp : ∀ (p₀ p₁ p₂ p : ℝ × ℝ),
      p ∈ triHull2D (p₀, p₁, p₂) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          p = α₀ • p₀ + α₁ • p₁ + α₂ • p₂ := by
    intro p₀ p₁ p₂ p
    constructor
    · intro hp
      let S_t : Set (ℝ × ℝ) := {q | ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ q = α₀ • p₀ + α₁ • p₁ + α₂ • p₂}
      have hConvS : Convex ℝ S_t := by
        rintro x ⟨a₀, a₁, a₂, ha0, ha1, ha2, hasum, rfl⟩
               y ⟨b₀, b₁, b₂, hb0, hb1, hb2, hbsum, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring }
      have hSubS : ({p₀, p₁, p₂} : Set (ℝ × ℝ)) ⊆ S_t := by
        rintro q (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      exact convexHull_min hSubS hConvS hp
    · rintro ⟨α₀, α₁, α₂, h0, h1, h2, hsum, rfl⟩
      let w : Fin 3 → ℝ := fun i => if i.val = 0 then α₀ else if i.val = 1 then α₁ else α₂
      let z : Fin 3 → ℝ × ℝ := fun i => if i.val = 0 then p₀ else if i.val = 1 then p₁ else p₂
      have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
        intro i _; fin_cases i <;> assumption
      have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
        rw [Fin.sum_univ_three]; exact hsum
      have hz_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ triHull2D (p₀, p₁, p₂) := by
        intro i _; apply subset_convexHull ℝ; fin_cases i <;> simp [z]
      have hmem := (convex_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ))).sum_mem hw_nn hw_sum hz_mem
      rw [Fin.sum_univ_three] at hmem
      exact hmem
  have hBary2DUnique : ∀ (p₀ p₁ p₂ : ℝ × ℝ), det2D (p₁ - p₀) (p₂ - p₀) ≠ 0 →
      ∀ α₀ α₁ α₂ β₀ β₁ β₂ : ℝ,
        α₀ + α₁ + α₂ = 1 → β₀ + β₁ + β₂ = 1 →
        α₀ • p₀ + α₁ • p₁ + α₂ • p₂ = β₀ • p₀ + β₁ • p₁ + β₂ • p₂ →
        α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
    intro p₀ p₁ p₂ hdet α₀ α₁ α₂ β₀ β₁ β₂ hα hβ heq
    obtain ⟨heq1, heq2⟩ := Prod.ext_iff.mp heq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at heq1 heq2
    let d₁ := α₁ - β₁
    let d₂ := α₂ - β₂
    have hd1_eq : d₁ * (p₁.1 - p₀.1) + d₂ * (p₂.1 - p₀.1) = 0 := by
      dsimp only [d₁, d₂]; linear_combination heq1 - p₀.1 * hα + p₀.1 * hβ
    have hd2_eq : d₁ * (p₁.2 - p₀.2) + d₂ * (p₂.2 - p₀.2) = 0 := by
      dsimp only [d₁, d₂]; linear_combination heq2 - p₀.2 * hα + p₀.2 * hβ
    have hc1 : d₁ * det2D (p₁ - p₀) (p₂ - p₀) =
        (d₁ * (p₁.1 - p₀.1) + d₂ * (p₂.1 - p₀.1)) * (p₂.2 - p₀.2) -
        (d₁ * (p₁.2 - p₀.2) + d₂ * (p₂.2 - p₀.2)) * (p₂.1 - p₀.1) := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hc2 : d₂ * det2D (p₁ - p₀) (p₂ - p₀) =
        (p₁.1 - p₀.1) * (d₁ * (p₁.2 - p₀.2) + d₂ * (p₂.2 - p₀.2)) -
        (p₁.2 - p₀.2) * (d₁ * (p₁.1 - p₀.1) + d₂ * (p₂.1 - p₀.1)) := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    rw [hd1_eq, hd2_eq, zero_mul, zero_mul, sub_zero] at hc1
    rw [hd1_eq, hd2_eq, mul_zero, mul_zero, sub_zero] at hc2
    have hd1z : d₁ = 0 := (mul_eq_zero.mp hc1).resolve_right hdet
    have hd2z : d₂ = 0 := (mul_eq_zero.mp hc2).resolve_right hdet
    dsimp only [d₁, d₂] at hd1z hd2z
    exact ⟨by linarith, by linarith, by linarith⟩
  have hTriIntOfPos : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      ∀ γ₀ γ₁ γ₂ : ℝ, 0 < γ₀ → 0 < γ₁ → 0 < γ₂ → γ₀ + γ₁ + γ₂ = 1 →
        γ₀ • t.1 + γ₁ • t.2.1 + γ₂ • t.2.2 ∈ triInt2D t := by
    intro t hdet γ₀ γ₁ γ₂ h0 h1 h2 hsum
    refine ⟨(hTriHullDecomp t.1 t.2.1 t.2.2 _).mpr
      ⟨γ₀, γ₁, γ₂, le_of_lt h0, le_of_lt h1, le_of_lt h2, hsum, rfl⟩, ?_⟩
    rintro ((⟨a, b, ha, hb, hab, hseg⟩ | ⟨a, b, ha, hb, hab, hseg⟩) | ⟨a, b, ha, hb, hab, hseg⟩)
    · have huniq := hBary2DUnique t.1 t.2.1 t.2.2 hdet γ₀ γ₁ γ₂ a b 0 hsum (by linarith)
        (by rw [zero_smul, add_zero, hseg])
      linarith [huniq.2.2]
    · have huniq := hBary2DUnique t.1 t.2.1 t.2.2 hdet γ₀ γ₁ γ₂ 0 a b hsum (by linarith)
        (by rw [zero_smul, zero_add, hseg])
      linarith [huniq.1]
    · have huniq := hBary2DUnique t.1 t.2.1 t.2.2 hdet γ₀ γ₁ γ₂ b 0 a hsum (by linarith)
        (by rw [zero_smul, add_zero, add_comm (b • t.1), hseg])
      linarith [huniq.2.1]

  
  have hKF : ∀ (R₀ y_L y_R z_lo z_hi' : ℝ) (Q : List (ℝ × ℝ)) (idxTris : List (ℕ × ℕ × ℕ × ℤ)),
      2 < R₀ → z_lo < z_hi' → IsIndexedSquareMesh2D R₀ y_L y_R Q idxTris →
      let V := slabMeshVerts2D R₀ y_L y_R Q
      let L_kf := kfLayerPairList V V V V idxTris z_lo z_hi'
      (∀ p ∈ L_kf, 0 < tetDet p.2) ∧
      IsPolyCellPartition (box3D R₀ z_lo z_hi') (L_kf.map (fun p => tetCell p.2)) := by
    intro R₀ y_L y_R z_lo z_hi' Q idxTris hR₀ hz hMesh V L_kf
    have hBoxConv := hBoxConvAll R₀
    have hMeshTris := hMesh.2.2.2.2.1
    have hMeshPair := hMesh.2.2.2.2.2.1
    have hMeshCov := hMesh.2.2.2.2.2.2.1
    have hVertInSq : ∀ e ∈ idxTris,
        V.getD e.1 (0, 0) ∈ closedSquare2 R₀ ∧
        V.getD e.2.1 (0, 0) ∈ closedSquare2 R₀ ∧
        V.getD e.2.2.1 (0, 0) ∈ closedSquare2 R₀ := by
      intro e he
      have hSub : triHull2D (idxTri2D V e) ⊆ closedSquare2 R₀ := by
        intro q hq
        rw [← hMeshCov]
        exact Set.mem_biUnion he hq
      have ht1 : (idxTri2D V e).1 ∈ closedSquare2 R₀ := hSub (subset_convexHull ℝ _ (by simp))
      have ht2 : (idxTri2D V e).2.1 ∈ closedSquare2 R₀ := hSub (subset_convexHull ℝ _ (by simp))
      have ht3 : (idxTri2D V e).2.2 ∈ closedSquare2 R₀ := hSub (subset_convexHull ℝ _ (by simp))
      dsimp only [idxTri2D] at ht1 ht2 ht3
      split_ifs at ht1 ht2 ht3
      · exact ⟨ht1, ht2, ht3⟩
      · exact ⟨ht1, ht3, ht2⟩
    let kfTri3 : (ℕ × ℕ × ℕ × ℤ) → Tet3 × Tet3 × Tet3 := fun e =>
      let a := V.getD e.1 (0, 0)
      let b := V.getD e.2.1 (0, 0)
      let c := V.getD e.2.2.1 (0, 0)
      let A₀ := liftPt2D z_lo a; let B₀ := liftPt2D z_lo b; let C₀ := liftPt2D z_lo c
      let A₁ := liftPt2D z_hi' a; let B₁ := liftPt2D z_hi' b; let C₁ := liftPt2D z_hi' c
      if 0 < e.2.2.2 then
        ((A₀, B₀, C₀, C₁), (A₀, B₀, C₁, B₁), (A₀, A₁, B₁, C₁))
      else
        ((A₀, B₀, C₁, C₀), (A₀, B₀, B₁, C₁), (A₀, A₁, C₁, B₁))
    have hKFDet : ∀ e ∈ idxTris,
        0 < tetDet (kfTri3 e).1 ∧ 0 < tetDet (kfTri3 e).2.1 ∧ 0 < tetDet (kfTri3 e).2.2 := by
      intro e he
      have hpos2D : 0 < det2D ((idxTri2D V e).2.1 - (idxTri2D V e).1)
          ((idxTri2D V e).2.2 - (idxTri2D V e).1) := (hMeshTris e he).2.2.2.2
      have hdz : 0 < z_hi' - z_lo := sub_pos.mpr hz
      dsimp only [kfTri3, idxTri2D] at hpos2D ⊢
      split_ifs at hpos2D ⊢ with hσ
      · dsimp only at hpos2D
        have h1 : tetDet (liftPt2D z_lo (V.getD e.1 (0, 0)), liftPt2D z_lo (V.getD e.2.1 (0, 0)),
            liftPt2D z_lo (V.getD e.2.2.1 (0, 0)), liftPt2D z_hi' (V.getD e.2.2.1 (0, 0))) =
            (z_hi' - z_lo) * det2D (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0))
              (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0)) := by
          dsimp only [tetDet, det3Vec, det2D, Prod.fst_sub, Prod.snd_sub]
          simp only [PiLp.sub_apply, lift_0, lift_1, lift_2]; ring
        have h2 : tetDet (liftPt2D z_lo (V.getD e.1 (0, 0)), liftPt2D z_lo (V.getD e.2.1 (0, 0)),
            liftPt2D z_hi' (V.getD e.2.2.1 (0, 0)), liftPt2D z_hi' (V.getD e.2.1 (0, 0))) =
            (z_hi' - z_lo) * det2D (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0))
              (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0)) := by
          dsimp only [tetDet, det3Vec, det2D, Prod.fst_sub, Prod.snd_sub]
          simp only [PiLp.sub_apply, lift_0, lift_1, lift_2]; ring
        have h3 : tetDet (liftPt2D z_lo (V.getD e.1 (0, 0)), liftPt2D z_hi' (V.getD e.1 (0, 0)),
            liftPt2D z_hi' (V.getD e.2.1 (0, 0)), liftPt2D z_hi' (V.getD e.2.2.1 (0, 0))) =
            (z_hi' - z_lo) * det2D (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0))
              (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0)) := by
          dsimp only [tetDet, det3Vec, det2D, Prod.fst_sub, Prod.snd_sub]
          simp only [PiLp.sub_apply, lift_0, lift_1, lift_2]; ring
        rw [h1, h2, h3]
        exact ⟨mul_pos hdz hpos2D, mul_pos hdz hpos2D, mul_pos hdz hpos2D⟩
      · dsimp only at hpos2D
        have h1 : tetDet (liftPt2D z_lo (V.getD e.1 (0, 0)), liftPt2D z_lo (V.getD e.2.1 (0, 0)),
            liftPt2D z_hi' (V.getD e.2.2.1 (0, 0)), liftPt2D z_lo (V.getD e.2.2.1 (0, 0))) =
            (z_hi' - z_lo) * det2D (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0))
              (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0)) := by
          dsimp only [tetDet, det3Vec, det2D, Prod.fst_sub, Prod.snd_sub]
          simp only [PiLp.sub_apply, lift_0, lift_1, lift_2]; ring
        have h2 : tetDet (liftPt2D z_lo (V.getD e.1 (0, 0)), liftPt2D z_lo (V.getD e.2.1 (0, 0)),
            liftPt2D z_hi' (V.getD e.2.1 (0, 0)), liftPt2D z_hi' (V.getD e.2.2.1 (0, 0))) =
            (z_hi' - z_lo) * det2D (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0))
              (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0)) := by
          dsimp only [tetDet, det3Vec, det2D, Prod.fst_sub, Prod.snd_sub]
          simp only [PiLp.sub_apply, lift_0, lift_1, lift_2]; ring
        have h3 : tetDet (liftPt2D z_lo (V.getD e.1 (0, 0)), liftPt2D z_hi' (V.getD e.1 (0, 0)),
            liftPt2D z_hi' (V.getD e.2.2.1 (0, 0)), liftPt2D z_hi' (V.getD e.2.1 (0, 0))) =
            (z_hi' - z_lo) * det2D (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0))
              (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0)) := by
          dsimp only [tetDet, det3Vec, det2D, Prod.fst_sub, Prod.snd_sub]
          simp only [PiLp.sub_apply, lift_0, lift_1, lift_2]; ring
        rw [h1, h2, h3]
        exact ⟨mul_pos hdz hpos2D, mul_pos hdz hpos2D, mul_pos hdz hpos2D⟩
    have hDetAll : ∀ p ∈ L_kf, 0 < tetDet p.2 := by
      intro p hp
      dsimp only [L_kf, kfLayerPairList] at hp
      rcases List.mem_flatMap.mp hp with ⟨e, he, hp_e⟩
      obtain ⟨hd0, hd1, hd2⟩ := hKFDet e he
      dsimp only [kfTri3] at hd0 hd1 hd2
      split_ifs at hp_e hd0 hd1 hd2
      · rcases List.mem_cons.mp hp_e with rfl | hp1
        · exact hd0
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact hd1
          · rcases List.mem_singleton.mp hp2 with rfl
            exact hd2
      · rcases List.mem_cons.mp hp_e with rfl | hp1
        · exact hd0
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact hd1
          · rcases List.mem_singleton.mp hp2 with rfl
            exact hd2
    let gCell : (ℕ × ℕ × ℕ × ℤ) → PolyCell3 × PolyCell3 × PolyCell3 := fun e =>
      (tetCell (kfTri3 e).1, tetCell (kfTri3 e).2.1, tetCell (kfTri3 e).2.2)
    have hMapEq : L_kf.map (fun p => tetCell p.2) =
        idxTris.flatMap (fun e => [(gCell e).1, (gCell e).2.1, (gCell e).2.2]) := by
      dsimp only [L_kf, kfLayerPairList, gCell]
      rw [List.map_flatMap]
      refine List.flatMap_congr fun e _ => ?_
      dsimp only [kfTri3]
      split_ifs <;> rfl
    refine ⟨hDetAll, ?_⟩
    rw [hMapEq]
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rw [← hMapEq] at hH
      rcases List.mem_map.mp hH with ⟨p, hp, rfl⟩
      exact (hTetHull p.2 (hDetAll p hp)).2
    · have hFlat3 : ∀ {α β : Type} (g : α → β × β × β) (l : List α),
          (l.flatMap (fun a => [(g a).1, (g a).2.1, (g a).2.2])).length = 3 * l.length ∧
          ∀ (r : ℕ) (hr : r < (l.flatMap (fun a => [(g a).1, (g a).2.1, (g a).2.2])).length),
            ∃ hu : r / 3 < l.length,
              (l.flatMap (fun a => [(g a).1, (g a).2.1, (g a).2.2]))[r]'hr =
                if r % 3 = 0 then (g (l[r / 3]'hu)).1
                else if r % 3 = 1 then (g (l[r / 3]'hu)).2.1
                else (g (l[r / 3]'hu)).2.2 := by
        intro α β g l
        induction l with
        | nil =>
          refine ⟨by simp, fun r hr => by simp at hr⟩
        | cons a ls ih =>
          have hlen : ((a :: ls).flatMap (fun x => [(g x).1, (g x).2.1, (g x).2.2])).length =
              3 * (a :: ls).length := by
            simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
              ih.1]
            ring
          refine ⟨hlen, fun r hr => ?_⟩
          have hu : r / 3 < (a :: ls).length := by simp only [List.length_cons] at hlen ⊢; omega
          refine ⟨hu, ?_⟩
          change ([(g a).1, (g a).2.1, (g a).2.2] ++
            ls.flatMap (fun x => [(g x).1, (g x).2.1, (g x).2.2]))[r]'hr = _
          by_cases hr3 : r < 3
          · have hr_lt : r < [(g a).1, (g a).2.1, (g a).2.2].length := hr3
            rw [List.getElem_append_left hr_lt]
            have hdiv : r / 3 = 0 := by omega
            rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp [hdiv]
          · have hle : [(g a).1, (g a).2.1, (g a).2.2].length ≤ r := by simp; omega
            rw [List.getElem_append_right hle]
            have hr' : r - 3 < (ls.flatMap (fun x => [(g x).1, (g x).2.1, (g x).2.2])).length := by
              rw [ih.1]; simp only [List.length_cons] at hlen; omega
            obtain ⟨hu', heq'⟩ := ih.2 (r - 3) hr'
            have hsub_eq : ([(g a).1, (g a).2.1, (g a).2.2].length) = 3 := rfl
            simp only [hsub_eq]
            rw [heq']
            have hmod : (r - 3) % 3 = r % 3 := by omega
            have hidx : (a :: ls)[r / 3]'hu = ls[(r - 3) / 3]'hu' := by
              have hd : r / 3 = (r - 3) / 3 + 1 := by omega
              simp [hd]
            rw [hmod, hidx]
      have hIntProj : ∀ (e : ℕ × ℕ × ℕ × ℤ), e ∈ idxTris →
          ∀ (m : ℕ) (x : R3),
            (if m = 0 then x ∈ interior (polyCellSet (tetCell (kfTri3 e).1))
             else if m = 1 then x ∈ interior (polyCellSet (tetCell (kfTri3 e).2.1))
             else x ∈ interior (polyCellSet (tetCell (kfTri3 e).2.2))) →
            let a := V.getD e.1 (0, 0)
            let b := V.getD e.2.1 (0, 0)
            let c := V.getD e.2.2.1 (0, 0)
            let lam := (x 2 - z_lo) / (z_hi' - z_lo)
            (x 0, x 1) ∈ triInt2D (idxTri2D V e) ∧
            ∃ α_a α_b α_c : ℝ,
              0 < α_a ∧ 0 < α_b ∧ 0 < α_c ∧ α_a + α_b + α_c = 1 ∧
              (x 0, x 1) = α_a • a + α_b • b + α_c • c ∧
              (if m = 0 then lam < α_c
               else if m = 1 then α_c < lam ∧ lam < α_b + α_c
               else α_b + α_c < lam) := by
        intro e he m x hx
        obtain ⟨hd0, hd1, hd2⟩ := hKFDet e he
        have hpos2D : 0 < det2D ((idxTri2D V e).2.1 - (idxTri2D V e).1)
            ((idxTri2D V e).2.2 - (idxTri2D V e).1) := (hMeshTris e he).2.2.2.2
        have hdz : 0 < z_hi' - z_lo := sub_pos.mpr hz
        have hdz_ne : z_hi' - z_lo ≠ 0 := ne_of_gt hdz
        let a := V.getD e.1 (0, 0)
        let b := V.getD e.2.1 (0, 0)
        let c := V.getD e.2.2.1 (0, 0)
        have hIntIn : ∀ {α_a α_b α_c : ℝ}, 0 < α_a → 0 < α_b → 0 < α_c →
            α_a + α_b + α_c = 1 → (x 0, x 1) = α_a • a + α_b • b + α_c • c →
            (x 0, x 1) ∈ triInt2D (idxTri2D V e) := by
          intro α_a α_b α_c ha hb hc hsum hxy
          rw [hxy]
          dsimp only [idxTri2D, a, b, c] at hpos2D ⊢
          split_ifs at hpos2D ⊢ with hσ
          · exact hTriIntOfPos _ (ne_of_gt hpos2D) α_a α_b α_c ha hb hc hsum
          · have hswap : α_a • V.getD e.1 (0, 0) + α_b • V.getD e.2.1 (0, 0) + α_c • V.getD e.2.2.1 (0, 0) =
                α_a • V.getD e.1 (0, 0) + α_c • V.getD e.2.2.1 (0, 0) + α_b • V.getD e.2.1 (0, 0) := by
              abel
            rw [hswap]
            exact hTriIntOfPos _ (ne_of_gt hpos2D) α_a α_c α_b ha hc hb (by linarith)
        dsimp only
        by_cases hm0 : m = 0
        · subst hm0
          simp only [↓reduceIte] at hx ⊢
          obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hxeq⟩ := ((hBarySpec _ hd0).2 x).mp hx
          have hw0_eq : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
          dsimp only [kfTri3] at hxeq
          split_ifs at hxeq with hσ
          · have hx0 := congr_arg (fun v : R3 => v 0) hxeq
            have hx1 := congr_arg (fun v : R3 => v 1) hxeq
            have hx2 := congr_arg (fun v : R3 => v 2) hxeq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2] at hx0 hx1 hx2
            have hxy : (x 0, x 1) = w₀ • a + w₁ • b + (w₂ + w₃) • c := by
              ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a, b, c]; linarith }
            have hlam : (x 2 - z_lo) / (z_hi' - z_lo) = w₃ := by
              rw [div_eq_iff hdz_ne, hx2, hw0_eq]; ring
            refine ⟨hIntIn hw0 hw1 (by linarith) (by linarith) hxy, w₀, w₁, w₂ + w₃,
              hw0, hw1, by linarith, by linarith, hxy, by linarith⟩
          · have hx0 := congr_arg (fun v : R3 => v 0) hxeq
            have hx1 := congr_arg (fun v : R3 => v 1) hxeq
            have hx2 := congr_arg (fun v : R3 => v 2) hxeq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2] at hx0 hx1 hx2
            have hxy : (x 0, x 1) = w₀ • a + w₁ • b + (w₂ + w₃) • c := by
              ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a, b, c]; linarith }
            have hlam : (x 2 - z_lo) / (z_hi' - z_lo) = w₂ := by
              rw [div_eq_iff hdz_ne, hx2, hw0_eq]; ring
            refine ⟨hIntIn hw0 hw1 (by linarith) (by linarith) hxy, w₀, w₁, w₂ + w₃,
              hw0, hw1, by linarith, by linarith, hxy, by linarith⟩
        · by_cases hm1 : m = 1
          · subst hm1
            simp only [show ¬((1 : ℕ) = 0) by decide, ↓reduceIte] at hx ⊢
            obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hxeq⟩ := ((hBarySpec _ hd1).2 x).mp hx
            have hw0_eq : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
            dsimp only [kfTri3] at hxeq
            split_ifs at hxeq with hσ
            · have hx0 := congr_arg (fun v : R3 => v 0) hxeq
              have hx1 := congr_arg (fun v : R3 => v 1) hxeq
              have hx2 := congr_arg (fun v : R3 => v 2) hxeq
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2] at hx0 hx1 hx2
              have hxy : (x 0, x 1) = w₀ • a + (w₁ + w₃) • b + w₂ • c := by
                ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a, b, c]; linarith }
              have hlam : (x 2 - z_lo) / (z_hi' - z_lo) = w₂ + w₃ := by
                rw [div_eq_iff hdz_ne, hx2, hw0_eq]; ring
              refine ⟨hIntIn hw0 (by linarith) hw2 (by linarith) hxy, w₀, w₁ + w₃, w₂,
                hw0, by linarith, hw2, by linarith, hxy, by linarith, by linarith⟩
            · have hx0 := congr_arg (fun v : R3 => v 0) hxeq
              have hx1 := congr_arg (fun v : R3 => v 1) hxeq
              have hx2 := congr_arg (fun v : R3 => v 2) hxeq
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2] at hx0 hx1 hx2
              have hxy : (x 0, x 1) = w₀ • a + (w₁ + w₂) • b + w₃ • c := by
                ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a, b, c]; linarith }
              have hlam : (x 2 - z_lo) / (z_hi' - z_lo) = w₂ + w₃ := by
                rw [div_eq_iff hdz_ne, hx2, hw0_eq]; ring
              refine ⟨hIntIn hw0 (by linarith) hw3 (by linarith) hxy, w₀, w₁ + w₂, w₃,
                hw0, by linarith, hw3, by linarith, hxy, by linarith, by linarith⟩
          · simp only [hm0, hm1, ↓reduceIte] at hx ⊢
            obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hxeq⟩ := ((hBarySpec _ hd2).2 x).mp hx
            have hw0_eq : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
            dsimp only [kfTri3] at hxeq
            split_ifs at hxeq with hσ
            · have hx0 := congr_arg (fun v : R3 => v 0) hxeq
              have hx1 := congr_arg (fun v : R3 => v 1) hxeq
              have hx2 := congr_arg (fun v : R3 => v 2) hxeq
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2] at hx0 hx1 hx2
              have hxy : (x 0, x 1) = (w₀ + w₁) • a + w₂ • b + w₃ • c := by
                ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a, b, c]; linarith }
              have hlam : (x 2 - z_lo) / (z_hi' - z_lo) = w₁ + w₂ + w₃ := by
                rw [div_eq_iff hdz_ne, hx2, hw0_eq]; ring
              refine ⟨hIntIn (by linarith) hw2 hw3 (by linarith) hxy, w₀ + w₁, w₂, w₃,
                by linarith, hw2, hw3, by linarith, hxy, by linarith⟩
            · have hx0 := congr_arg (fun v : R3 => v 0) hxeq
              have hx1 := congr_arg (fun v : R3 => v 1) hxeq
              have hx2 := congr_arg (fun v : R3 => v 2) hxeq
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2] at hx0 hx1 hx2
              have hxy : (x 0, x 1) = (w₀ + w₁) • a + w₃ • b + w₂ • c := by
                ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a, b, c]; linarith }
              have hlam : (x 2 - z_lo) / (z_hi' - z_lo) = w₁ + w₂ + w₃ := by
                rw [div_eq_iff hdz_ne, hx2, hw0_eq]; ring
              refine ⟨hIntIn (by linarith) hw3 hw2 (by linarith) hxy, w₀ + w₁, w₃, w₂,
                by linarith, hw3, hw2, by linarith, hxy, by linarith⟩
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      obtain ⟨hui, heqi⟩ := (hFlat3 gCell idxTris).2 i.val i.isLt
      obtain ⟨huj, heqj⟩ := (hFlat3 gCell idxTris).2 j.val j.isLt
      change x ∈ interior (polyCellSet ((idxTris.flatMap (fun e => [(gCell e).1, (gCell e).2.1, (gCell e).2.2]))[i.val]'i.isLt)) at hxi
      change x ∈ interior (polyCellSet ((idxTris.flatMap (fun e => [(gCell e).1, (gCell e).2.1, (gCell e).2.2]))[j.val]'j.isLt)) at hxj
      rw [heqi] at hxi; rw [heqj] at hxj
      have hxi_m : if i.val % 3 = 0 then x ∈ interior (polyCellSet (tetCell (kfTri3 (idxTris[i.val / 3]'hui)).1))
          else if i.val % 3 = 1 then x ∈ interior (polyCellSet (tetCell (kfTri3 (idxTris[i.val / 3]'hui)).2.1))
          else x ∈ interior (polyCellSet (tetCell (kfTri3 (idxTris[i.val / 3]'hui)).2.2)) := by
        dsimp only [gCell] at hxi; split_ifs at hxi ⊢ <;> exact hxi
      have hxj_m : if j.val % 3 = 0 then x ∈ interior (polyCellSet (tetCell (kfTri3 (idxTris[j.val / 3]'huj)).1))
          else if j.val % 3 = 1 then x ∈ interior (polyCellSet (tetCell (kfTri3 (idxTris[j.val / 3]'huj)).2.1))
          else x ∈ interior (polyCellSet (tetCell (kfTri3 (idxTris[j.val / 3]'huj)).2.2)) := by
        dsimp only [gCell] at hxj; split_ifs at hxj ⊢ <;> exact hxj
      obtain ⟨hInt_i, αa1, αb1, αc1, _, _, _, hsum1, hxy1, hlam1⟩ :=
        hIntProj (idxTris[i.val / 3]'hui) (List.getElem_mem _) (i.val % 3) x hxi_m
      obtain ⟨hInt_j, αa2, αb2, αc2, _, _, _, hsum2, hxy2, hlam2⟩ :=
        hIntProj (idxTris[j.val / 3]'huj) (List.getElem_mem _) (j.val % 3) x hxj_m
      by_cases hu_eq : i.val / 3 = j.val / 3
      · have hm_ne : i.val % 3 ≠ j.val % 3 := by
          intro hm_eq
          exact hij (Fin.ext (by omega))
        have he_eq : idxTris[i.val / 3]'hui = idxTris[j.val / 3]'huj := by congr 1
        rw [← he_eq] at hxy2
        let e := idxTris[i.val / 3]'hui
        have he_mem : e ∈ idxTris := List.getElem_mem _
        have hpos2D := (hMeshTris e he_mem).2.2.2.2
        have hdet_abc : det2D (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0))
            (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0)) ≠ 0 := by
          dsimp only [idxTri2D] at hpos2D
          split_ifs at hpos2D
          · exact ne_of_gt hpos2D
          · have hneg : det2D (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0))
                (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0)) =
                -det2D (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0))
                  (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0)) := by
              dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
        obtain ⟨_, hb_eq, hc_eq⟩ := hBary2DUnique (V.getD e.1 (0, 0)) (V.getD e.2.1 (0, 0))
          (V.getD e.2.2.1 (0, 0)) hdet_abc αa1 αb1 αc1 αa2 αb2 αc2 hsum1 hsum2
          (hxy1.symm.trans hxy2)
        rw [← hb_eq, ← hc_eq] at hlam2
        rcases (show i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 by omega) with hi0 | hi1 | hi2 <;>
        rcases (show j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 by omega) with hj0 | hj1 | hj2
        · exact hm_ne (hi0.trans hj0.symm)
        · rw [hi0] at hlam1; rw [hj1] at hlam2; norm_num at hlam1 hlam2; linarith
        · rw [hi0] at hlam1; rw [hj2] at hlam2; norm_num at hlam1 hlam2; linarith
        · rw [hi1] at hlam1; rw [hj0] at hlam2; norm_num at hlam1 hlam2; linarith
        · exact hm_ne (hi1.trans hj1.symm)
        · rw [hi1] at hlam1; rw [hj2] at hlam2; norm_num at hlam1 hlam2; linarith
        · rw [hi2] at hlam1; rw [hj0] at hlam2; norm_num at hlam1 hlam2; linarith
        · rw [hi2] at hlam1; rw [hj1] at hlam2; norm_num at hlam1 hlam2; linarith
        · exact hm_ne (hi2.trans hj2.symm)
      · have hPairGet := List.pairwise_iff_getElem.mp hMeshPair
        rcases lt_or_gt_of_ne hu_eq with hlt | hgt
        · exact Set.disjoint_left.mp (hPairGet (i.val / 3) (j.val / 3) hui huj hlt) hInt_i hInt_j
        · exact Set.disjoint_left.mp (hPairGet (j.val / 3) (i.val / 3) huj hui hgt) hInt_j hInt_i
    · rw [← hMapEq]
      apply Set.Subset.antisymm
      · intro x hx
        have hxy_sq : (x 0, x 1) ∈ closedSquare2 R₀ := ⟨hx.1, hx.2.1⟩
        rw [← hMeshCov, Set.mem_iUnion₂] at hxy_sq
        rcases hxy_sq with ⟨e, he, hxy_tri⟩
        let a := V.getD e.1 (0, 0)
        let b := V.getD e.2.1 (0, 0)
        let c := V.getD e.2.2.1 (0, 0)
        have hAbc : ∃ α_a α_b α_c : ℝ,
            0 ≤ α_a ∧ 0 ≤ α_b ∧ 0 ≤ α_c ∧ α_a + α_b + α_c = 1 ∧
            (x 0, x 1) = α_a • a + α_b • b + α_c • c := by
          dsimp only [idxTri2D] at hxy_tri
          split_ifs at hxy_tri with hσ
          · exact (hTriHullDecomp a b c (x 0, x 1)).mp hxy_tri
          · obtain ⟨γ₀, γ₁, γ₂, hγ0, hγ1, hγ2, hγsum, hxy_eq⟩ :=
              (hTriHullDecomp a c b (x 0, x 1)).mp hxy_tri
            exact ⟨γ₀, γ₂, γ₁, hγ0, hγ2, hγ1, by linarith, by rw [hxy_eq]; abel⟩
        have hdz : 0 < z_hi' - z_lo := sub_pos.mpr hz
        have hdz_ne : z_hi' - z_lo ≠ 0 := ne_of_gt hdz
        let lam : ℝ := (x 2 - z_lo) / (z_hi' - z_lo)
        have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hx.2.2.1) (le_of_lt hdz)
        have hlam1 : lam ≤ 1 := (div_le_one hdz).mpr (sub_le_sub_right hx.2.2.2 z_lo)
        have hz_recon : (1 - lam) * z_lo + lam * z_hi' = x 2 := by
          dsimp only [lam]
          have hmul : (x 2 - z_lo) / (z_hi' - z_lo) * (z_hi' - z_lo) = x 2 - z_lo :=
            div_mul_cancel₀ _ hdz_ne
          linarith
        obtain ⟨hd0, hd1, hd2⟩ := hKFDet e he
        have hMem0 : tetCell (kfTri3 e).1 ∈ L_kf.map (fun p => tetCell p.2) := by
          rw [hMapEq]; exact List.mem_flatMap.mpr ⟨e, he, by simp [gCell]⟩
        have hMem1 : tetCell (kfTri3 e).2.1 ∈ L_kf.map (fun p => tetCell p.2) := by
          rw [hMapEq]; exact List.mem_flatMap.mpr ⟨e, he, by simp [gCell]⟩
        have hMem2 : tetCell (kfTri3 e).2.2 ∈ L_kf.map (fun p => tetCell p.2) := by
          rw [hMapEq]; exact List.mem_flatMap.mpr ⟨e, he, by simp [gCell]⟩
        obtain ⟨α_a, α_b, α_c, hαa, hαb, hαc, hαsum, hxy_abc⟩ := hAbc
        have hx0_eq : x 0 = α_a * a.1 + α_b * b.1 + α_c * c.1 := by
          have h := congr_arg Prod.fst hxy_abc
          simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using h
        have hx1_eq : x 1 = α_a * a.2 + α_b * b.2 + α_c * c.2 := by
          have h := congr_arg Prod.snd hxy_abc
          simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using h
        rcases le_total lam α_c with hle_c | hge_c
        · refine ⟨tetCell (kfTri3 e).1, hMem0, ?_⟩
          rw [(hBarySpec (kfTri3 e).1 hd0).1 x]
          dsimp only [kfTri3]
          split_ifs with hσ
          · refine ⟨α_a, α_b, α_c - lam, lam, hαa, hαb, by linarith, hlam0, by linarith, ?_⟩
            apply hExtR3 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2]
            · change x 0 = α_a * a.1 + α_b * b.1 + (α_c - lam) * c.1 + lam * c.1; linarith
            · change x 1 = α_a * a.2 + α_b * b.2 + (α_c - lam) * c.2 + lam * c.2; linarith
            · linear_combination -hz_recon - z_lo * hαsum
          · refine ⟨α_a, α_b, lam, α_c - lam, hαa, hαb, hlam0, by linarith, by linarith, ?_⟩
            apply hExtR3 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2]
            · change x 0 = α_a * a.1 + α_b * b.1 + lam * c.1 + (α_c - lam) * c.1; linarith
            · change x 1 = α_a * a.2 + α_b * b.2 + lam * c.2 + (α_c - lam) * c.2; linarith
            · linear_combination -hz_recon - z_lo * hαsum
        · rcases le_total lam (α_b + α_c) with hle_bc | hge_bc
          · refine ⟨tetCell (kfTri3 e).2.1, hMem1, ?_⟩
            rw [(hBarySpec (kfTri3 e).2.1 hd1).1 x]
            dsimp only [kfTri3]
            split_ifs with hσ
            · refine ⟨α_a, α_b + α_c - lam, α_c, lam - α_c, hαa, by linarith, hαc, by linarith, by linarith, ?_⟩
              apply hExtR3 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2]
              · change x 0 = α_a * a.1 + (α_b + α_c - lam) * b.1 + α_c * c.1 + (lam - α_c) * b.1; linarith
              · change x 1 = α_a * a.2 + (α_b + α_c - lam) * b.2 + α_c * c.2 + (lam - α_c) * b.2; linarith
              · linear_combination -hz_recon - z_lo * hαsum
            · refine ⟨α_a, α_b + α_c - lam, lam - α_c, α_c, hαa, by linarith, by linarith, hαc, by linarith, ?_⟩
              apply hExtR3 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2]
              · change x 0 = α_a * a.1 + (α_b + α_c - lam) * b.1 + (lam - α_c) * b.1 + α_c * c.1; linarith
              · change x 1 = α_a * a.2 + (α_b + α_c - lam) * b.2 + (lam - α_c) * b.2 + α_c * c.2; linarith
              · linear_combination -hz_recon - z_lo * hαsum
          · refine ⟨tetCell (kfTri3 e).2.2, hMem2, ?_⟩
            rw [(hBarySpec (kfTri3 e).2.2 hd2).1 x]
            dsimp only [kfTri3]
            split_ifs with hσ
            · refine ⟨1 - lam, lam - α_b - α_c, α_b, α_c, by linarith, by linarith, hαb, hαc, by linarith, ?_⟩
              apply hExtR3 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2]
              · change x 0 = (1 - lam) * a.1 + (lam - α_b - α_c) * a.1 + α_b * b.1 + α_c * c.1
                linear_combination hx0_eq + a.1 * hαsum
              · change x 1 = (1 - lam) * a.2 + (lam - α_b - α_c) * a.2 + α_b * b.2 + α_c * c.2
                linear_combination hx1_eq + a.2 * hαsum
              · linear_combination -hz_recon
            · refine ⟨1 - lam, lam - α_b - α_c, α_c, α_b, by linarith, by linarith, hαc, hαb, by linarith, ?_⟩
              apply hExtR3 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1, lift_2]
              · change x 0 = (1 - lam) * a.1 + (lam - α_b - α_c) * a.1 + α_c * c.1 + α_b * b.1
                linear_combination hx0_eq + a.1 * hαsum
              · change x 1 = (1 - lam) * a.2 + (lam - α_b - α_c) * a.2 + α_c * c.2 + α_b * b.2
                linear_combination hx1_eq + a.2 * hαsum
              · linear_combination -hz_recon
      · rintro x ⟨H, hH, hxH⟩
        rcases List.mem_map.mp hH with ⟨p, hp, rfl⟩
        have hd : 0 < tetDet p.2 := hDetAll p hp
        have hHullEq := (hTetHull p.2 hd).1
        rw [hHullEq] at hxH
        refine convexHull_min ?_ (hBoxConv z_lo z_hi') hxH
        dsimp only [L_kf, kfLayerPairList] at hp
        rcases List.mem_flatMap.mp hp with ⟨e, he, hp_e⟩
        obtain ⟨ha, hb, hc⟩ := hVertInSq e he
        have hLiftLo : ∀ q ∈ closedSquare2 R₀, liftPt2D z_lo q ∈ box3D R₀ z_lo z_hi' :=
          fun q hq => ⟨hq.1, hq.2, le_rfl, le_of_lt hz⟩
        have hLiftHi : ∀ q ∈ closedSquare2 R₀, liftPt2D z_hi' q ∈ box3D R₀ z_lo z_hi' :=
          fun q hq => ⟨hq.1, hq.2, le_of_lt hz, le_rfl⟩
        have hA0 := hLiftLo _ ha; have hB0 := hLiftLo _ hb; have hC0 := hLiftLo _ hc
        have hA1 := hLiftHi _ ha; have hB1 := hLiftHi _ hb; have hC1 := hLiftHi _ hc
        split_ifs at hp_e
        · rcases List.mem_cons.mp hp_e with rfl | hp1
          · rintro v (rfl | rfl | rfl | rfl) <;> assumption
          · rcases List.mem_cons.mp hp1 with rfl | hp2
            · rintro v (rfl | rfl | rfl | rfl) <;> assumption
            · rcases List.mem_singleton.mp hp2 with rfl
              rintro v (rfl | rfl | rfl | rfl) <;> assumption
        · rcases List.mem_cons.mp hp_e with rfl | hp1
          · rintro v (rfl | rfl | rfl | rfl) <;> assumption
          · rcases List.mem_cons.mp hp1 with rfl | hp2
            · rintro v (rfl | rfl | rfl | rfl) <;> assumption
            · rcases List.mem_singleton.mp hp2 with rfl
              rintro v (rfl | rfl | rfl | rfl) <;> assumption

  
  have hConj2 : ∀ (R₀ y_L y_R t₁ t₂ z_hi : ℝ) (Q : List (ℝ × ℝ))
      (idxTris : List (ℕ × ℕ × ℕ × ℤ)) (v_top : R3),
      2 < R₀ → t₁ < t₂ → t₂ ≤ z_hi → z_hi < v_top 2 →
      |v_top 0| < R₀ / 2 → |v_top 1| < R₀ / 2 →
      IsIndexedSquareMesh2D R₀ y_L y_R Q idxTris →
      let V := slabMeshVerts2D R₀ y_L y_R Q
      let L := subslabFullPairList R₀ y_L y_R V V idxTris t₁ t₂ z_hi v_top
      L ≠ [] ∧
      (∀ p ∈ L, 0 < tetDet p.2) ∧
      IsPolyCellPartition (box3D R₀ t₁ (v_top 2 + 1)) (L.map (fun p => tetCell p.2)) := by
    classical
    intro R₀ y_L y_R t₁ t₂ z_hi Q idxTris v_top hR₀ ht₁₂ ht₂_hi hz_top hv_x hv_y hMesh V L
    have hBoxConv := hBoxConvAll R₀
    have hConeDetEq : ∀ v u₁ u₂ u₃ : R3,
        tetDet (v, u₁, u₂, u₃) = det3Vec (u₁ - v) (u₂ - u₁) (u₃ - u₁) := by
      intro v u₁ u₂ u₃
      dsimp only [tetDet, det3Vec]
      simp only [PiLp.sub_apply]; ring
    let z_top : ℝ := v_top 2 + 1
    let dzc : ℝ := z_top - z_hi
    have hy_L_abs : |y_L| < R₀ / 2 := hMesh.1
    have hy_R_abs : |y_R| < R₀ / 2 := hMesh.2.1
    have hMeshTris := hMesh.2.2.2.2.1
    have hMeshPair := hMesh.2.2.2.2.2.1
    have hMeshCov := hMesh.2.2.2.2.2.2.1
    obtain ⟨hv0_lo, hv0_hi⟩ := abs_lt.mp hv_x
    obtain ⟨hv1_lo, hv1_hi⟩ := abs_lt.mp hv_y
    obtain ⟨hyL_lo, hyL_hi⟩ := abs_lt.mp hy_L_abs
    obtain ⟨hyR_lo, hyR_hi⟩ := abs_lt.mp hy_R_abs
    have hR0_pos : 0 < R₀ := by linarith
    have h2R0_pos : 0 < 2 * R₀ := by linarith
    have h2R0_ne : 2 * R₀ ≠ 0 := ne_of_gt h2R0_pos
    have hd0p : 0 < R₀ - v_top 0 := by linarith
    have hd0m : 0 < R₀ + v_top 0 := by linarith
    have hd1p : 0 < R₀ - v_top 1 := by linarith
    have hd1m : 0 < R₀ + v_top 1 := by linarith
    have hd2p : 0 < z_top - v_top 2 := by dsimp only [z_top]; linarith
    have hd2m : 0 < v_top 2 - z_hi := sub_pos.mpr hz_top
    have hdzc_pos : 0 < dzc := by dsimp only [dzc, z_top]; linarith
    have hdzc_ne : dzc ≠ 0 := ne_of_gt hdzc_pos
    have hz_hi_top : z_hi < z_top := by dsimp only [z_top]; linarith
    have hyLp : 0 < R₀ - y_L := by linarith
    have hyLm : 0 < y_L + R₀ := by linarith
    have hyRp : 0 < R₀ - y_R := by linarith
    have hyRm : 0 < y_R + R₀ := by linarith
    have hyLp_ne : R₀ - y_L ≠ 0 := ne_of_gt hyLp
    have hyLm_ne : y_L + R₀ ≠ 0 := ne_of_gt hyLm
    have hyRp_ne : R₀ - y_R ≠ 0 := ne_of_gt hyRp
    have hyRm_ne : y_R + R₀ ≠ 0 := ne_of_gt hyRm

    let botCone : (ℕ × ℕ × ℕ × ℤ) → Tet3 := fun e =>
      let t := idxTri2D V e
      (v_top, liftPt2D z_hi t.1, liftPt2D z_hi t.2.2, liftPt2D z_hi t.2.1)
    let Bdry : List Tet3 := coneBdryTets3D R₀ y_L y_R z_hi v_top
    let L_cone := coneLayerPairList R₀ y_L y_R V V idxTris z_hi v_top

    have hBotDet : ∀ e ∈ idxTris, 0 < tetDet (botCone e) := by
      intro e he
      have hpos2D : 0 < det2D ((idxTri2D V e).2.1 - (idxTri2D V e).1)
          ((idxTri2D V e).2.2 - (idxTri2D V e).1) := (hMeshTris e he).2.2.2.2
      dsimp only [botCone]
      rw [hConeDetEq]
      have hEq : det3Vec (liftPt2D z_hi (idxTri2D V e).1 - v_top)
          (liftPt2D z_hi (idxTri2D V e).2.2 - liftPt2D z_hi (idxTri2D V e).1)
          (liftPt2D z_hi (idxTri2D V e).2.1 - liftPt2D z_hi (idxTri2D V e).1) =
          (v_top 2 - z_hi) * det2D ((idxTri2D V e).2.1 - (idxTri2D V e).1)
            ((idxTri2D V e).2.2 - (idxTri2D V e).1) := by
        dsimp only [det3Vec, det2D, Prod.fst_sub, Prod.snd_sub]
        simp only [PiLp.sub_apply, lift_0, lift_1, lift_2]; ring
      rw [hEq]
      exact mul_pos hd2m hpos2D

    let bdryTet : Fin 12 → Tet3 := fun k =>
      let W_mid : R3 := BraidClosure.mkR3 (-R₀) y_L z_hi
      let E_mid : R3 := BraidClosure.mkR3 R₀ y_R z_hi
      match k.val with
      | 0 => (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_top, BraidClosure.mkR3 R₀ (-R₀) z_top,
                BraidClosure.mkR3 R₀ R₀ z_top)
      | 1 => (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_top, BraidClosure.mkR3 R₀ R₀ z_top,
                BraidClosure.mkR3 (-R₀) R₀ z_top)
      | 2 => (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_hi, BraidClosure.mkR3 R₀ (-R₀) z_hi,
                BraidClosure.mkR3 R₀ (-R₀) z_top)
      | 3 => (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_hi, BraidClosure.mkR3 R₀ (-R₀) z_top,
                BraidClosure.mkR3 (-R₀) (-R₀) z_top)
      | 4 => (v_top, BraidClosure.mkR3 R₀ R₀ z_hi, BraidClosure.mkR3 (-R₀) R₀ z_hi,
                BraidClosure.mkR3 (-R₀) R₀ z_top)
      | 5 => (v_top, BraidClosure.mkR3 R₀ R₀ z_hi, BraidClosure.mkR3 (-R₀) R₀ z_top,
                BraidClosure.mkR3 R₀ R₀ z_top)
      | 6 => (v_top, BraidClosure.mkR3 (-R₀) R₀ z_hi, W_mid, BraidClosure.mkR3 (-R₀) R₀ z_top)
      | 7 => (v_top, W_mid, BraidClosure.mkR3 (-R₀) (-R₀) z_hi, BraidClosure.mkR3 (-R₀) (-R₀) z_top)
      | 8 => (v_top, W_mid, BraidClosure.mkR3 (-R₀) (-R₀) z_top, BraidClosure.mkR3 (-R₀) R₀ z_top)
      | 9 => (v_top, BraidClosure.mkR3 R₀ (-R₀) z_hi, E_mid, BraidClosure.mkR3 R₀ (-R₀) z_top)
      | 10 => (v_top, E_mid, BraidClosure.mkR3 R₀ R₀ z_hi, BraidClosure.mkR3 R₀ R₀ z_top)
      | _ => (v_top, E_mid, BraidClosure.mkR3 R₀ R₀ z_top, BraidClosure.mkR3 R₀ (-R₀) z_top)
    have hBdryEq : Bdry = (List.finRange 12).map bdryTet := rfl
    have hz_top_eq : z_top = z_hi + dzc := by dsimp only [dzc]; ring
    have hBT0 : ∀ h, bdryTet ⟨0, h⟩ = (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_top,
        BraidClosure.mkR3 R₀ (-R₀) z_top, BraidClosure.mkR3 R₀ R₀ z_top) := fun _ => rfl
    have hBT1 : ∀ h, bdryTet ⟨1, h⟩ = (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_top,
        BraidClosure.mkR3 R₀ R₀ z_top, BraidClosure.mkR3 (-R₀) R₀ z_top) := fun _ => rfl
    have hBT2 : ∀ h, bdryTet ⟨2, h⟩ = (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_hi,
        BraidClosure.mkR3 R₀ (-R₀) z_hi, BraidClosure.mkR3 R₀ (-R₀) z_top) := fun _ => rfl
    have hBT3 : ∀ h, bdryTet ⟨3, h⟩ = (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_hi,
        BraidClosure.mkR3 R₀ (-R₀) z_top, BraidClosure.mkR3 (-R₀) (-R₀) z_top) := fun _ => rfl
    have hBT4 : ∀ h, bdryTet ⟨4, h⟩ = (v_top, BraidClosure.mkR3 R₀ R₀ z_hi,
        BraidClosure.mkR3 (-R₀) R₀ z_hi, BraidClosure.mkR3 (-R₀) R₀ z_top) := fun _ => rfl
    have hBT5 : ∀ h, bdryTet ⟨5, h⟩ = (v_top, BraidClosure.mkR3 R₀ R₀ z_hi,
        BraidClosure.mkR3 (-R₀) R₀ z_top, BraidClosure.mkR3 R₀ R₀ z_top) := fun _ => rfl
    have hBT6 : ∀ h, bdryTet ⟨6, h⟩ = (v_top, BraidClosure.mkR3 (-R₀) R₀ z_hi,
        BraidClosure.mkR3 (-R₀) y_L z_hi, BraidClosure.mkR3 (-R₀) R₀ z_top) := fun _ => rfl
    have hBT7 : ∀ h, bdryTet ⟨7, h⟩ = (v_top, BraidClosure.mkR3 (-R₀) y_L z_hi,
        BraidClosure.mkR3 (-R₀) (-R₀) z_hi, BraidClosure.mkR3 (-R₀) (-R₀) z_top) := fun _ => rfl
    have hBT8 : ∀ h, bdryTet ⟨8, h⟩ = (v_top, BraidClosure.mkR3 (-R₀) y_L z_hi,
        BraidClosure.mkR3 (-R₀) (-R₀) z_top, BraidClosure.mkR3 (-R₀) R₀ z_top) := fun _ => rfl
    have hBT9 : ∀ h, bdryTet ⟨9, h⟩ = (v_top, BraidClosure.mkR3 R₀ (-R₀) z_hi,
        BraidClosure.mkR3 R₀ y_R z_hi, BraidClosure.mkR3 R₀ (-R₀) z_top) := fun _ => rfl
    have hBT10 : ∀ h, bdryTet ⟨10, h⟩ = (v_top, BraidClosure.mkR3 R₀ y_R z_hi,
        BraidClosure.mkR3 R₀ R₀ z_hi, BraidClosure.mkR3 R₀ R₀ z_top) := fun _ => rfl
    have hBT11 : ∀ h, bdryTet ⟨11, h⟩ = (v_top, BraidClosure.mkR3 R₀ y_R z_hi,
        BraidClosure.mkR3 R₀ R₀ z_top, BraidClosure.mkR3 R₀ (-R₀) z_top) := fun _ => rfl

    have hBdryDet : ∀ k : Fin 12, 0 < tetDet (bdryTet k) := by
      intro k
      rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩
      · rw [hBT0, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < 4 * R₀ ^ 2) ?_
        dsimp only [det3Vec, z_top]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT1, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < 4 * R₀ ^ 2) ?_
        dsimp only [det3Vec, z_top]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT2, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < 2 * R₀ * (R₀ + v_top 1) * dzc) ?_
        dsimp only [det3Vec, dzc]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT3, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < 2 * R₀ * (R₀ + v_top 1) * dzc) ?_
        dsimp only [det3Vec, dzc]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT4, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < 2 * R₀ * (R₀ - v_top 1) * dzc) ?_
        dsimp only [det3Vec, dzc]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT5, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < 2 * R₀ * (R₀ - v_top 1) * dzc) ?_
        dsimp only [det3Vec, dzc]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT6, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < (R₀ + v_top 0) * (R₀ - y_L) * dzc) ?_
        dsimp only [det3Vec, dzc]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT7, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < (R₀ + v_top 0) * (y_L + R₀) * dzc) ?_
        dsimp only [det3Vec, dzc]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT8, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < 2 * R₀ * (R₀ + v_top 0) * dzc) ?_
        dsimp only [det3Vec, dzc]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT9, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < (R₀ - v_top 0) * (y_R + R₀) * dzc) ?_
        dsimp only [det3Vec, dzc]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT10, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < (R₀ - v_top 0) * (R₀ - y_R) * dzc) ?_
        dsimp only [det3Vec, dzc]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · rw [hBT11, hConeDetEq]
        refine lt_of_lt_of_eq (by positivity : 0 < 2 * R₀ * (R₀ - v_top 0) * dzc) ?_
        dsimp only [det3Vec, dzc]; simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2]; ring
      · omega

    have hConeDetAll : ∀ p ∈ L_cone, 0 < tetDet p.2 := by
      intro p hp
      dsimp only [L_cone, coneLayerPairList] at hp
      rcases List.mem_append.mp hp with hbot | hbdry
      · rcases List.mem_map.mp hbot with ⟨e, he, rfl⟩
        exact hBotDet e he
      · rcases List.mem_map.mp hbdry with ⟨cT, hcT, rfl⟩
        change cT ∈ Bdry at hcT
        rw [hBdryEq] at hcT
        rcases List.mem_map.mp hcT with ⟨k, _, rfl⟩
        exact hBdryDet k

    let g1D : ℝ → ℝ → ℝ → ℝ → ℝ := fun lo v hi t =>
      max ((t - v) / (hi - v)) ((v - t) / (v - lo))
    have hG1D : ∀ {lo v hi : ℝ}, lo < v → v < hi →
        (∀ t : ℝ, 0 ≤ g1D lo v hi t) ∧
        (∀ t : ℝ, g1D lo v hi t ≤ 0 ↔ t = v) ∧
        (∀ t : ℝ, g1D lo v hi t ≤ 1 ↔ lo ≤ t ∧ t ≤ hi) ∧
        (∀ t : ℝ, 1 ≤ g1D lo v hi t ↔ t ≤ lo ∨ hi ≤ t) ∧
        (∀ (s d : ℝ), 0 ≤ s → g1D lo v hi (v + s * d) = s * g1D lo v hi (v + d)) := by
      intro lo v hi hlv hvh
      have hd1 : 0 < hi - v := sub_pos.mpr hvh
      have hd2 : 0 < v - lo := sub_pos.mpr hlv
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t
        dsimp only [g1D]
        rcases le_total v t with hvt | htv
        · exact le_trans (div_nonneg (sub_nonneg.mpr hvt) (le_of_lt hd1)) (le_max_left _ _)
        · exact le_trans (div_nonneg (sub_nonneg.mpr htv) (le_of_lt hd2)) (le_max_right _ _)
      · intro t
        dsimp only [g1D]
        rw [max_le_iff, div_le_iff₀ hd1, div_le_iff₀ hd2, zero_mul, zero_mul]
        constructor
        · rintro ⟨h1, h2⟩; linarith
        · rintro rfl; simp
      · intro t
        dsimp only [g1D]
        rw [max_le_iff, div_le_one hd1, div_le_one hd2]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · intro t
        dsimp only [g1D]
        rw [le_max_iff, one_le_div hd1, one_le_div hd2]
        constructor
        · rintro (h1 | h2)
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        · rintro (h1 | h2)
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
      · intro s d hs
        dsimp only [g1D]
        have e1 : (v + s * d - v) / (hi - v) = s * ((v + d - v) / (hi - v)) := by
          rw [← mul_div_assoc]; congr 1; ring
        have e2 : (v - (v + s * d)) / (v - lo) = s * ((v - (v + d)) / (v - lo)) := by
          rw [← mul_div_assoc]; congr 1; ring
        rw [e1, e2, ← mul_max_of_nonneg _ _ hs]

    let mu : R3 → ℝ := fun x =>
      max (max (g1D (-R₀) (v_top 0) R₀ (x 0)) (g1D (-R₀) (v_top 1) R₀ (x 1)))
          (g1D z_hi (v_top 2) z_top (x 2))
    obtain ⟨hg0_nn, hg0_z, hg0_le1, hg0_ge1, hg0_hom⟩ :=
      hG1D (show -R₀ < v_top 0 by linarith) (show v_top 0 < R₀ by linarith)
    obtain ⟨hg1_nn, hg1_z, hg1_le1, hg1_ge1, hg1_hom⟩ :=
      hG1D (show -R₀ < v_top 1 by linarith) (show v_top 1 < R₀ by linarith)
    obtain ⟨hg2_nn, hg2_z, hg2_le1, hg2_ge1, hg2_hom⟩ :=
      hG1D hz_top (show v_top 2 < z_top by dsimp only [z_top]; linarith)

    have hMuNonneg : ∀ x : R3, 0 ≤ mu x :=
      fun x => le_trans (hg2_nn (x 2)) (le_max_right _ _)
    have hMuZeroIff : ∀ x : R3, mu x = 0 ↔ x = v_top := by
      intro x
      have hle : mu x = 0 ↔ mu x ≤ 0 :=
        ⟨le_of_eq, fun h => le_antisymm h (hMuNonneg x)⟩
      rw [hle]
      dsimp only [mu]
      rw [max_le_iff, max_le_iff, hg0_z, hg1_z, hg2_z]
      exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ => hExtR3 h0 h1 h2, fun h => by subst h; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    have hMuLeOneIff : ∀ x : R3, mu x ≤ 1 ↔ x ∈ box3D R₀ z_hi z_top := by
      intro x
      dsimp only [mu, box3D]
      simp only [Set.mem_ofPred_eq]
      rw [max_le_iff, max_le_iff, hg0_le1, hg1_le1, hg2_le1, abs_le, abs_le]
      tauto
    have hMuEqOneIff : ∀ b : R3, mu b = 1 ↔
        b ∈ box3D R₀ z_hi z_top ∧
        (b 0 = -R₀ ∨ b 0 = R₀ ∨ b 1 = -R₀ ∨ b 1 = R₀ ∨ b 2 = z_hi ∨ b 2 = z_top) := by
      intro b
      have hsplit : mu b = 1 ↔ mu b ≤ 1 ∧ 1 ≤ mu b :=
        ⟨fun h => ⟨le_of_eq h, le_of_eq h.symm⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
      rw [hsplit, hMuLeOneIff]
      dsimp only [mu]
      rw [le_max_iff, le_max_iff, hg0_ge1, hg1_ge1, hg2_ge1]
      constructor
      · rintro ⟨hbox, ((h0l | h0r) | (h1l | h1r)) | (h2l | h2r)⟩
        · obtain ⟨h0a, _⟩ := abs_le.mp hbox.1; exact ⟨hbox, Or.inl (by linarith)⟩
        · obtain ⟨_, h0b⟩ := abs_le.mp hbox.1; exact ⟨hbox, Or.inr (Or.inl (by linarith))⟩
        · obtain ⟨h1a, _⟩ := abs_le.mp hbox.2.1; exact ⟨hbox, Or.inr (Or.inr (Or.inl (by linarith)))⟩
        · obtain ⟨_, h1b⟩ := abs_le.mp hbox.2.1; exact ⟨hbox, Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))⟩
        · exact ⟨hbox, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (le_antisymm h2l hbox.2.2.1)))))⟩
        · exact ⟨hbox, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm hbox.2.2.2 h2r)))))⟩
      · rintro ⟨hbox, h0l | h0r | h1l | h1r | h2l | h2r⟩
        · exact ⟨hbox, Or.inl (Or.inl (Or.inl (le_of_eq h0l)))⟩
        · exact ⟨hbox, Or.inl (Or.inl (Or.inr (le_of_eq h0r.symm)))⟩
        · exact ⟨hbox, Or.inl (Or.inr (Or.inl (le_of_eq h1l)))⟩
        · exact ⟨hbox, Or.inl (Or.inr (Or.inr (le_of_eq h1r.symm)))⟩
        · exact ⟨hbox, Or.inr (Or.inl (le_of_eq h2l))⟩
        · exact ⟨hbox, Or.inr (Or.inr (le_of_eq h2r.symm))⟩
    have hMuHom : ∀ (s : ℝ) (d : R3), 0 ≤ s → mu (v_top + s • d) = s * mu (v_top + d) := by
      intro s d hs
      dsimp only [mu]
      have c0 : (v_top + s • d) 0 = v_top 0 + s * d 0 := rfl
      have c1 : (v_top + s • d) 1 = v_top 1 + s * d 1 := rfl
      have c2 : (v_top + s • d) 2 = v_top 2 + s * d 2 := rfl
      have d0 : (v_top + d) 0 = v_top 0 + d 0 := rfl
      have d1 : (v_top + d) 1 = v_top 1 + d 1 := rfl
      have d2 : (v_top + d) 2 = v_top 2 + d 2 := rfl
      rw [c0, c1, c2, d0, d1, d2, hg0_hom s (d 0) hs, hg1_hom s (d 1) hs, hg2_hom s (d 2) hs,
          ← mul_max_of_nonneg _ _ hs, ← mul_max_of_nonneg _ _ hs]

    have hBdryVertsInBox : ∀ k : Fin 12,
        let T := bdryTet k
        T.2.1 ∈ box3D R₀ z_hi z_top ∧ T.2.2.1 ∈ box3D R₀ z_hi z_top ∧
        T.2.2.2 ∈ box3D R₀ z_hi z_top := by
      have hR0_abs : |R₀| ≤ R₀ := le_of_eq (abs_of_pos hR0_pos)
      have hnR0_abs : |-R₀| ≤ R₀ := by rw [abs_neg]; exact hR0_abs
      have hyL_le : |y_L| ≤ R₀ := by linarith [hy_L_abs]
      have hyR_le : |y_R| ≤ R₀ := by linarith [hy_R_abs]
      have hz_le : z_hi ≤ z_top := le_of_lt hz_hi_top
      intro k
      fin_cases k <;> dsimp only [bdryTet, box3D] <;>
        simp only [mkR3_0, mkR3_1, mkR3_2, Set.mem_ofPred_eq] <;>
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
        first | exact hR0_abs | exact hnR0_abs | exact hyL_le | exact hyR_le |
          exact le_rfl | exact hz_le

    have hBotVertsInBox : ∀ e ∈ idxTris,
        (botCone e).2.1 ∈ box3D R₀ z_hi z_top ∧
        (botCone e).2.2.1 ∈ box3D R₀ z_hi z_top ∧
        (botCone e).2.2.2 ∈ box3D R₀ z_hi z_top := by
      intro e he
      have hSub : triHull2D (idxTri2D V e) ⊆ closedSquare2 R₀ := by
        intro q hq; rw [← hMeshCov]; exact Set.mem_biUnion he hq
      have ht1 : (idxTri2D V e).1 ∈ closedSquare2 R₀ := hSub (subset_convexHull ℝ _ (by simp))
      have ht2 : (idxTri2D V e).2.1 ∈ closedSquare2 R₀ := hSub (subset_convexHull ℝ _ (by simp))
      have ht3 : (idxTri2D V e).2.2 ∈ closedSquare2 R₀ := hSub (subset_convexHull ℝ _ (by simp))
      exact ⟨⟨ht1.1, ht1.2, le_rfl, le_of_lt hz_hi_top⟩,
             ⟨ht3.1, ht3.2, le_rfl, le_of_lt hz_hi_top⟩,
             ⟨ht2.1, ht2.2, le_rfl, le_of_lt hz_hi_top⟩⟩

    have hVtopInBox : v_top ∈ box3D R₀ z_hi z_top :=
      ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
       le_of_lt hz_top, by dsimp only [z_top]; linarith⟩

    have hConvGt : ∀ {lo u₁ u₂ u₃ α₁ α₂ α₃ : ℝ},
        0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
        lo ≤ u₁ → lo ≤ u₂ → lo ≤ u₃ → (lo < u₁ ∨ lo < u₂ ∨ lo < u₃) →
        lo < α₁ * u₁ + α₂ * u₂ + α₃ * u₃ := by
      intro lo u₁ u₂ u₃ α₁ α₂ α₃ h1 h2 h3 hsum hu1 hu2 hu3 hstrict
      have hbase : lo = α₁ * lo + α₂ * lo + α₃ * lo := by linear_combination -lo * hsum
      rw [hbase]
      have m1 : α₁ * lo ≤ α₁ * u₁ := mul_le_mul_of_nonneg_left hu1 (le_of_lt h1)
      have m2 : α₂ * lo ≤ α₂ * u₂ := mul_le_mul_of_nonneg_left hu2 (le_of_lt h2)
      have m3 : α₃ * lo ≤ α₃ * u₃ := mul_le_mul_of_nonneg_left hu3 (le_of_lt h3)
      rcases hstrict with hs1 | hs2 | hs3
      · have s1 : α₁ * lo < α₁ * u₁ := mul_lt_mul_of_pos_left hs1 h1; linarith
      · have s2 : α₂ * lo < α₂ * u₂ := mul_lt_mul_of_pos_left hs2 h2; linarith
      · have s3 : α₃ * lo < α₃ * u₃ := mul_lt_mul_of_pos_left hs3 h3; linarith

    have hConvLt : ∀ {hi u₁ u₂ u₃ α₁ α₂ α₃ : ℝ},
        0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
        u₁ ≤ hi → u₂ ≤ hi → u₃ ≤ hi → (u₁ < hi ∨ u₂ < hi ∨ u₃ < hi) →
        α₁ * u₁ + α₂ * u₂ + α₃ * u₃ < hi := by
      intro hi u₁ u₂ u₃ α₁ α₂ α₃ h1 h2 h3 hsum hu1 hu2 hu3 hstrict
      have hbase : hi = α₁ * hi + α₂ * hi + α₃ * hi := by linear_combination -hi * hsum
      rw [hbase]
      have m1 : α₁ * u₁ ≤ α₁ * hi := mul_le_mul_of_nonneg_left hu1 (le_of_lt h1)
      have m2 : α₂ * u₂ ≤ α₂ * hi := mul_le_mul_of_nonneg_left hu2 (le_of_lt h2)
      have m3 : α₃ * u₃ ≤ α₃ * hi := mul_le_mul_of_nonneg_left hu3 (le_of_lt h3)
      rcases hstrict with hs1 | hs2 | hs3
      · have s1 : α₁ * u₁ < α₁ * hi := mul_lt_mul_of_pos_left hs1 h1; linarith
      · have s2 : α₂ * u₂ < α₂ * hi := mul_lt_mul_of_pos_left hs2 h2; linarith
      · have s3 : α₃ * u₃ < α₃ * hi := mul_lt_mul_of_pos_left hs3 h3; linarith

    let bdryTag : R3 → ℕ := fun b =>
      if b 2 = z_top then
        if b 1 < b 0 then 0 else 1
      else if b 1 = -R₀ then
        if 2 * R₀ * (b 2 - z_hi) < dzc * (b 0 + R₀) then 2 else 3
      else if b 1 = R₀ then
        if 2 * R₀ * (b 2 - z_hi) < dzc * (R₀ - b 0) then 4 else 5
      else if b 0 = -R₀ then
        if 0 < dzc * (b 1 - y_L) - (b 2 - z_hi) * (R₀ - y_L) then 6
        else if dzc * (b 1 - y_L) + (b 2 - z_hi) * (R₀ + y_L) < 0 then 7
        else 8
      else
        if dzc * (b 1 - y_R) + (b 2 - z_hi) * (R₀ + y_R) < 0 then 9
        else if 0 < dzc * (b 1 - y_R) - (b 2 - z_hi) * (R₀ - y_R) then 10
        else 11

    have hBdryTriChar : ∀ (k : Fin 12) (α₁ α₂ α₃ : ℝ),
        0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
        let T := bdryTet k
        let b := α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2
        (b 0 = -R₀ ∨ b 0 = R₀ ∨ b 1 = -R₀ ∨ b 1 = R₀ ∨ b 2 = z_hi ∨ b 2 = z_top) ∧
        z_hi < b 2 ∧ bdryTag b = k.val := by
      intro k α₁ α₂ α₃ h1 h2 h3 hsum
      have hα1 : α₁ = 1 - α₂ - α₃ := by linarith
      have hα2 : α₂ = 1 - α₁ - α₃ := by linarith
      dsimp only
      rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩
      · rw [hBT0]; dsimp only
        set b := α₁ • BraidClosure.mkR3 (-R₀) (-R₀) z_top +
          α₂ • BraidClosure.mkR3 R₀ (-R₀) z_top +
          α₃ • BraidClosure.mkR3 R₀ R₀ z_top
        have hb2 : b 2 = z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          rw [hα1]; ring
        have hlt : b 1 < b 0 := by
          have hd : b 0 - b 1 = 2 * R₀ * α₂ := by
            dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0, mkR3_1]
            rw [hα1]; ring
          linarith [mul_pos h2R0_pos h2]
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb2)))), by linarith, ?_⟩
        dsimp only [bdryTag]; rw [if_pos hb2, if_pos hlt]
      · rw [hBT1]; dsimp only
        set b := α₁ • BraidClosure.mkR3 (-R₀) (-R₀) z_top +
          α₂ • BraidClosure.mkR3 R₀ R₀ z_top +
          α₃ • BraidClosure.mkR3 (-R₀) R₀ z_top
        have hb2 : b 2 = z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          rw [hα1]; ring
        have hnlt : ¬ (b 1 < b 0) := by
          have hd : b 1 - b 0 = 2 * R₀ * α₃ := by
            dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0, mkR3_1]
            rw [hα1]; ring
          linarith [mul_pos h2R0_pos h3]
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb2)))), by linarith, ?_⟩
        dsimp only [bdryTag]; rw [if_pos hb2, if_neg hnlt]
      · rw [hBT2]; dsimp only
        set b := α₁ • BraidClosure.mkR3 (-R₀) (-R₀) z_hi +
          α₂ • BraidClosure.mkR3 R₀ (-R₀) z_hi +
          α₃ • BraidClosure.mkR3 R₀ (-R₀) z_top
        have hb1 : b 1 = -R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]; rw [hα1]; ring
        have hb2_gt : z_hi < b 2 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvGt h1 h2 h3 hsum le_rfl le_rfl (le_of_lt hz_hi_top) (Or.inr (Or.inr hz_hi_top))
        have hb2_lt : b 2 < z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvLt h1 h2 h3 hsum (le_of_lt hz_hi_top) (le_of_lt hz_hi_top) le_rfl (Or.inl hz_hi_top)
        have hlf : 2 * R₀ * (b 2 - z_hi) < dzc * (b 0 + R₀) := by
          have hd : dzc * (b 0 + R₀) - 2 * R₀ * (b 2 - z_hi) = 2 * R₀ * dzc * α₂ := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0, mkR3_2]
            rw [hα1]; ring
          have hp : 0 < 2 * R₀ * dzc * α₂ := by positivity
          linarith
        refine ⟨Or.inr (Or.inr (Or.inl hb1)), hb2_gt, ?_⟩
        dsimp only [bdryTag]; rw [if_neg (ne_of_lt hb2_lt), if_pos hb1, if_pos hlf]
      · rw [hBT3]; dsimp only
        set b := α₁ • BraidClosure.mkR3 (-R₀) (-R₀) z_hi +
          α₂ • BraidClosure.mkR3 R₀ (-R₀) z_top +
          α₃ • BraidClosure.mkR3 (-R₀) (-R₀) z_top
        have hb1 : b 1 = -R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]; rw [hα1]; ring
        have hb2_gt : z_hi < b 2 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvGt h1 h2 h3 hsum le_rfl (le_of_lt hz_hi_top) (le_of_lt hz_hi_top) (Or.inr (Or.inl hz_hi_top))
        have hb2_lt : b 2 < z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvLt h1 h2 h3 hsum (le_of_lt hz_hi_top) le_rfl le_rfl (Or.inl hz_hi_top)
        have hnlf : ¬ (2 * R₀ * (b 2 - z_hi) < dzc * (b 0 + R₀)) := by
          have hd : 2 * R₀ * (b 2 - z_hi) - dzc * (b 0 + R₀) = 2 * R₀ * dzc * α₃ := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0, mkR3_2]
            rw [hα1]; ring
          have hp : 0 < 2 * R₀ * dzc * α₃ := by positivity
          linarith
        refine ⟨Or.inr (Or.inr (Or.inl hb1)), hb2_gt, ?_⟩
        dsimp only [bdryTag]; rw [if_neg (ne_of_lt hb2_lt), if_pos hb1, if_neg hnlf]
      · rw [hBT4]; dsimp only
        set b := α₁ • BraidClosure.mkR3 R₀ R₀ z_hi +
          α₂ • BraidClosure.mkR3 (-R₀) R₀ z_hi +
          α₃ • BraidClosure.mkR3 (-R₀) R₀ z_top
        have hb1 : b 1 = R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]; rw [hα1]; ring
        have hb2_gt : z_hi < b 2 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvGt h1 h2 h3 hsum le_rfl le_rfl (le_of_lt hz_hi_top) (Or.inr (Or.inr hz_hi_top))
        have hb2_lt : b 2 < z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvLt h1 h2 h3 hsum (le_of_lt hz_hi_top) (le_of_lt hz_hi_top) le_rfl (Or.inl hz_hi_top)
        have hlf : 2 * R₀ * (b 2 - z_hi) < dzc * (R₀ - b 0) := by
          have hd : dzc * (R₀ - b 0) - 2 * R₀ * (b 2 - z_hi) = 2 * R₀ * dzc * α₂ := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0, mkR3_2]
            rw [hα1]; ring
          have hp : 0 < 2 * R₀ * dzc * α₂ := by positivity
          linarith
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inl hb1))), hb2_gt, ?_⟩
        dsimp only [bdryTag]
        rw [if_neg (ne_of_lt hb2_lt), if_neg (by linarith), if_pos hb1, if_pos hlf]
      · rw [hBT5]; dsimp only
        set b := α₁ • BraidClosure.mkR3 R₀ R₀ z_hi +
          α₂ • BraidClosure.mkR3 (-R₀) R₀ z_top +
          α₃ • BraidClosure.mkR3 R₀ R₀ z_top
        have hb1 : b 1 = R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]; rw [hα1]; ring
        have hb2_gt : z_hi < b 2 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvGt h1 h2 h3 hsum le_rfl (le_of_lt hz_hi_top) (le_of_lt hz_hi_top) (Or.inr (Or.inl hz_hi_top))
        have hb2_lt : b 2 < z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvLt h1 h2 h3 hsum (le_of_lt hz_hi_top) le_rfl le_rfl (Or.inl hz_hi_top)
        have hnlf : ¬ (2 * R₀ * (b 2 - z_hi) < dzc * (R₀ - b 0)) := by
          have hd : 2 * R₀ * (b 2 - z_hi) - dzc * (R₀ - b 0) = 2 * R₀ * dzc * α₃ := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0, mkR3_2]
            rw [hα1]; ring
          have hp : 0 < 2 * R₀ * dzc * α₃ := by positivity
          linarith
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inl hb1))), hb2_gt, ?_⟩
        dsimp only [bdryTag]
        rw [if_neg (ne_of_lt hb2_lt), if_neg (by linarith), if_pos hb1, if_neg hnlf]
      · rw [hBT6]; dsimp only
        set b := α₁ • BraidClosure.mkR3 (-R₀) R₀ z_hi +
          α₂ • BraidClosure.mkR3 (-R₀) y_L z_hi +
          α₃ • BraidClosure.mkR3 (-R₀) R₀ z_top
        have hb0 : b 0 = -R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]; rw [hα1]; ring
        have hb1_gt : -R₀ < b 1 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvGt h1 h2 h3 hsum (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
        have hb1_lt : b 1 < R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvLt h1 h2 h3 hsum le_rfl (by linarith) le_rfl (Or.inr (Or.inl (by linarith)))
        have hb2_gt : z_hi < b 2 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvGt h1 h2 h3 hsum le_rfl le_rfl (le_of_lt hz_hi_top) (Or.inr (Or.inr hz_hi_top))
        have hb2_lt : b 2 < z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvLt h1 h2 h3 hsum (le_of_lt hz_hi_top) (le_of_lt hz_hi_top) le_rfl (Or.inl hz_hi_top)
        have hlf1 : 0 < dzc * (b 1 - y_L) - (b 2 - z_hi) * (R₀ - y_L) := by
          have hd : dzc * (b 1 - y_L) - (b 2 - z_hi) * (R₀ - y_L) = dzc * α₁ * (R₀ - y_L) := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1, mkR3_2]
            rw [hα2]; ring
          rw [hd]; positivity
        refine ⟨Or.inl hb0, hb2_gt, ?_⟩
        dsimp only [bdryTag]
        rw [if_neg (ne_of_lt hb2_lt), if_neg (ne_of_gt hb1_gt), if_neg (ne_of_lt hb1_lt),
            if_pos hb0, if_pos hlf1]
      · rw [hBT7]; dsimp only
        set b := α₁ • BraidClosure.mkR3 (-R₀) y_L z_hi +
          α₂ • BraidClosure.mkR3 (-R₀) (-R₀) z_hi +
          α₃ • BraidClosure.mkR3 (-R₀) (-R₀) z_top
        have hb0 : b 0 = -R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]; rw [hα1]; ring
        have hb1_gt : -R₀ < b 1 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvGt h1 h2 h3 hsum (by linarith) le_rfl le_rfl (Or.inl (by linarith))
        have hb1_lt : b 1 < R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvLt h1 h2 h3 hsum (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
        have hb2_gt : z_hi < b 2 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvGt h1 h2 h3 hsum le_rfl le_rfl (le_of_lt hz_hi_top) (Or.inr (Or.inr hz_hi_top))
        have hb2_lt : b 2 < z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvLt h1 h2 h3 hsum (le_of_lt hz_hi_top) (le_of_lt hz_hi_top) le_rfl (Or.inl hz_hi_top)
        have hnlf1 : ¬ (0 < dzc * (b 1 - y_L) - (b 2 - z_hi) * (R₀ - y_L)) := by
          have hd : dzc * (b 1 - y_L) - (b 2 - z_hi) * (R₀ - y_L) =
              -(dzc * (α₂ + α₃) * (y_L + R₀) + dzc * α₃ * (R₀ - y_L)) := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1, mkR3_2]
            rw [hα1]; ring
          have hp : 0 < dzc * (α₂ + α₃) * (y_L + R₀) + dzc * α₃ * (R₀ - y_L) := by positivity
          linarith
        have hlf2 : dzc * (b 1 - y_L) + (b 2 - z_hi) * (R₀ + y_L) < 0 := by
          have hd : dzc * (b 1 - y_L) + (b 2 - z_hi) * (R₀ + y_L) = -(dzc * α₂ * (y_L + R₀)) := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1, mkR3_2]
            rw [hα1]; ring
          rw [hd]; linarith [show 0 < dzc * α₂ * (y_L + R₀) by positivity]
        refine ⟨Or.inl hb0, hb2_gt, ?_⟩
        dsimp only [bdryTag]
        rw [if_neg (ne_of_lt hb2_lt), if_neg (ne_of_gt hb1_gt), if_neg (ne_of_lt hb1_lt),
            if_pos hb0, if_neg hnlf1, if_pos hlf2]
      · rw [hBT8]; dsimp only
        set b := α₁ • BraidClosure.mkR3 (-R₀) y_L z_hi +
          α₂ • BraidClosure.mkR3 (-R₀) (-R₀) z_top +
          α₃ • BraidClosure.mkR3 (-R₀) R₀ z_top
        have hb0 : b 0 = -R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]; rw [hα1]; ring
        have hb1_gt : -R₀ < b 1 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvGt h1 h2 h3 hsum (by linarith) le_rfl (by linarith) (Or.inl (by linarith))
        have hb1_lt : b 1 < R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvLt h1 h2 h3 hsum (by linarith) (by linarith) le_rfl (Or.inl (by linarith))
        have hb2_gt : z_hi < b 2 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvGt h1 h2 h3 hsum le_rfl (le_of_lt hz_hi_top) (le_of_lt hz_hi_top) (Or.inr (Or.inl hz_hi_top))
        have hb2_lt : b 2 < z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvLt h1 h2 h3 hsum (le_of_lt hz_hi_top) le_rfl le_rfl (Or.inl hz_hi_top)
        have hnlf1 : ¬ (0 < dzc * (b 1 - y_L) - (b 2 - z_hi) * (R₀ - y_L)) := by
          have hd : dzc * (b 1 - y_L) - (b 2 - z_hi) * (R₀ - y_L) = -(2 * R₀ * dzc * α₂) := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1, mkR3_2]
            rw [hα1]; ring
          linarith [show 0 < 2 * R₀ * dzc * α₂ by positivity]
        have hnlf2 : ¬ (dzc * (b 1 - y_L) + (b 2 - z_hi) * (R₀ + y_L) < 0) := by
          have hd : dzc * (b 1 - y_L) + (b 2 - z_hi) * (R₀ + y_L) = 2 * R₀ * dzc * α₃ := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1, mkR3_2]
            rw [hα1]; ring
          linarith [show 0 < 2 * R₀ * dzc * α₃ by positivity]
        refine ⟨Or.inl hb0, hb2_gt, ?_⟩
        dsimp only [bdryTag]
        rw [if_neg (ne_of_lt hb2_lt), if_neg (ne_of_gt hb1_gt), if_neg (ne_of_lt hb1_lt),
            if_pos hb0, if_neg hnlf1, if_neg hnlf2]
      · rw [hBT9]; dsimp only
        set b := α₁ • BraidClosure.mkR3 R₀ (-R₀) z_hi +
          α₂ • BraidClosure.mkR3 R₀ y_R z_hi +
          α₃ • BraidClosure.mkR3 R₀ (-R₀) z_top
        have hb0 : b 0 = R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]; rw [hα1]; ring
        have hb1_gt : -R₀ < b 1 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvGt h1 h2 h3 hsum le_rfl (by linarith) le_rfl (Or.inr (Or.inl (by linarith)))
        have hb1_lt : b 1 < R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvLt h1 h2 h3 hsum (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
        have hb2_gt : z_hi < b 2 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvGt h1 h2 h3 hsum le_rfl le_rfl (le_of_lt hz_hi_top) (Or.inr (Or.inr hz_hi_top))
        have hb2_lt : b 2 < z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvLt h1 h2 h3 hsum (le_of_lt hz_hi_top) (le_of_lt hz_hi_top) le_rfl (Or.inl hz_hi_top)
        have hlf1 : dzc * (b 1 - y_R) + (b 2 - z_hi) * (R₀ + y_R) < 0 := by
          have hd : dzc * (b 1 - y_R) + (b 2 - z_hi) * (R₀ + y_R) = -(dzc * α₁ * (y_R + R₀)) := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1, mkR3_2]
            rw [hα2]; ring
          rw [hd]; linarith [show 0 < dzc * α₁ * (y_R + R₀) by positivity]
        refine ⟨Or.inr (Or.inl hb0), hb2_gt, ?_⟩
        dsimp only [bdryTag]
        rw [if_neg (ne_of_lt hb2_lt), if_neg (ne_of_gt hb1_gt), if_neg (ne_of_lt hb1_lt),
            if_neg (by linarith), if_pos hlf1]
      · rw [hBT10]; dsimp only
        set b := α₁ • BraidClosure.mkR3 R₀ y_R z_hi +
          α₂ • BraidClosure.mkR3 R₀ R₀ z_hi +
          α₃ • BraidClosure.mkR3 R₀ R₀ z_top
        have hb0 : b 0 = R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]; rw [hα1]; ring
        have hb1_gt : -R₀ < b 1 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvGt h1 h2 h3 hsum (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
        have hb1_lt : b 1 < R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvLt h1 h2 h3 hsum (by linarith) le_rfl le_rfl (Or.inl (by linarith))
        have hb2_gt : z_hi < b 2 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvGt h1 h2 h3 hsum le_rfl le_rfl (le_of_lt hz_hi_top) (Or.inr (Or.inr hz_hi_top))
        have hb2_lt : b 2 < z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvLt h1 h2 h3 hsum (le_of_lt hz_hi_top) (le_of_lt hz_hi_top) le_rfl (Or.inl hz_hi_top)
        have hnlf1 : ¬ (dzc * (b 1 - y_R) + (b 2 - z_hi) * (R₀ + y_R) < 0) := by
          have hd : dzc * (b 1 - y_R) + (b 2 - z_hi) * (R₀ + y_R) =
              dzc * (α₂ + α₃) * (R₀ - y_R) + dzc * α₃ * (y_R + R₀) := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1, mkR3_2]
            rw [hα1]; ring
          linarith [show 0 < dzc * (α₂ + α₃) * (R₀ - y_R) + dzc * α₃ * (y_R + R₀) by positivity]
        have hlf2 : 0 < dzc * (b 1 - y_R) - (b 2 - z_hi) * (R₀ - y_R) := by
          have hd : dzc * (b 1 - y_R) - (b 2 - z_hi) * (R₀ - y_R) = dzc * α₂ * (R₀ - y_R) := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1, mkR3_2]
            rw [hα1]; ring
          rw [hd]; positivity
        refine ⟨Or.inr (Or.inl hb0), hb2_gt, ?_⟩
        dsimp only [bdryTag]
        rw [if_neg (ne_of_lt hb2_lt), if_neg (ne_of_gt hb1_gt), if_neg (ne_of_lt hb1_lt),
            if_neg (by linarith), if_neg hnlf1, if_pos hlf2]
      · rw [hBT11]; dsimp only
        set b := α₁ • BraidClosure.mkR3 R₀ y_R z_hi +
          α₂ • BraidClosure.mkR3 R₀ R₀ z_top +
          α₃ • BraidClosure.mkR3 R₀ (-R₀) z_top
        have hb0 : b 0 = R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]; rw [hα1]; ring
        have hb1_gt : -R₀ < b 1 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvGt h1 h2 h3 hsum (by linarith) (by linarith) le_rfl (Or.inl (by linarith))
        have hb1_lt : b 1 < R₀ := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
          exact hConvLt h1 h2 h3 hsum (by linarith) le_rfl (by linarith) (Or.inl (by linarith))
        have hb2_gt : z_hi < b 2 := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvGt h1 h2 h3 hsum le_rfl (le_of_lt hz_hi_top) (le_of_lt hz_hi_top) (Or.inr (Or.inl hz_hi_top))
        have hb2_lt : b 2 < z_top := by
          dsimp only [b]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
          exact hConvLt h1 h2 h3 hsum (le_of_lt hz_hi_top) le_rfl le_rfl (Or.inl hz_hi_top)
        have hnlf1 : ¬ (dzc * (b 1 - y_R) + (b 2 - z_hi) * (R₀ + y_R) < 0) := by
          have hd : dzc * (b 1 - y_R) + (b 2 - z_hi) * (R₀ + y_R) = 2 * R₀ * dzc * α₂ := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1, mkR3_2]
            rw [hα1]; ring
          linarith [show 0 < 2 * R₀ * dzc * α₂ by positivity]
        have hnlf2 : ¬ (0 < dzc * (b 1 - y_R) - (b 2 - z_hi) * (R₀ - y_R)) := by
          have hd : dzc * (b 1 - y_R) - (b 2 - z_hi) * (R₀ - y_R) = -(2 * R₀ * dzc * α₃) := by
            dsimp only [b, dzc]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1, mkR3_2]
            rw [hα1]; ring
          linarith [show 0 < 2 * R₀ * dzc * α₃ by positivity]
        refine ⟨Or.inr (Or.inl hb0), hb2_gt, ?_⟩
        dsimp only [bdryTag]
        rw [if_neg (ne_of_lt hb2_lt), if_neg (ne_of_gt hb1_gt), if_neg (ne_of_lt hb1_lt),
            if_neg (by linarith), if_neg hnlf1, if_neg hnlf2]
      · omega

    have hConeIntRay : ∀ (T : Tet3) (x : R3),
        T.1 = v_top → 0 < tetDet T →
        T.2.1 ∈ box3D R₀ z_hi z_top → T.2.2.1 ∈ box3D R₀ z_hi z_top → T.2.2.2 ∈ box3D R₀ z_hi z_top →
        x ∈ interior (polyCellSet (tetCell T)) →
        (∀ α₁ α₂ α₃ : ℝ, 0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
          let b := α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2
          b 0 = -R₀ ∨ b 0 = R₀ ∨ b 1 = -R₀ ∨ b 1 = R₀ ∨ b 2 = z_hi ∨ b 2 = z_top) →
        ∃ α₁ α₂ α₃ : ℝ,
          0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
          v_top + (mu x)⁻¹ • (x - v_top) = α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2 := by
      intro T x hT1 hDT hU1 hU2 hU3 hx hBdryHit
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hxeq⟩ := ((hBarySpec T hDT).2 x).mp hx
      rw [hT1] at hxeq
      let s : ℝ := w₁ + w₂ + w₃
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let α₁ : ℝ := w₁ / s; let α₂ : ℝ := w₂ / s; let α₃ : ℝ := w₃ / s
      have hα1 : 0 < α₁ := div_pos hw1 hs_pos
      have hα2 : 0 < α₂ := div_pos hw2 hs_pos
      have hα3 : 0 < α₃ := div_pos hw3 hs_pos
      have hαsum : α₁ + α₂ + α₃ = 1 := by
        dsimp only [α₁, α₂, α₃, s]; rw [← add_div, ← add_div, div_self hs_ne]
      let b : R3 := α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2
      have hb_in_box : b ∈ box3D R₀ z_hi z_top := by
        let w : Fin 3 → ℝ := fun i => if i.val = 0 then α₁ else if i.val = 1 then α₂ else α₃
        let z : Fin 3 → R3 := fun i => if i.val = 0 then T.2.1 else if i.val = 1 then T.2.2.1 else T.2.2.2
        have hmem := (hBoxConv z_hi z_top).sum_mem (t := Finset.univ)
          (w := w) (z := z)
          (by intro i _; fin_cases i <;> exact le_of_lt ‹_›)
          (by rw [Fin.sum_univ_three]; exact hαsum)
          (by intro i _; fin_cases i <;> assumption)
        rw [Fin.sum_univ_three] at hmem
        exact hmem
      have hmu_b : mu b = 1 :=
        (hMuEqOneIff b).mpr ⟨hb_in_box, hBdryHit α₁ α₂ α₃ hα1 hα2 hα3 hαsum⟩
      have hx_ray : x = v_top + s • (b - v_top) := by
        rw [hxeq]; dsimp only [b, α₁, α₂, α₃]
        have hw0_eq : w₀ = 1 - s := by dsimp only [s]; linarith
        rw [hw0_eq]
        apply hExtR3 <;> {
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hs_ne]; ring }
      have hmu_x : mu x = s := by
        rw [hx_ray, hMuHom s (b - v_top) (le_of_lt hs_pos), add_sub_cancel, hmu_b, mul_one]
      refine ⟨α₁, α₂, α₃, hα1, hα2, hα3, hαsum, ?_⟩
      rw [hmu_x, show x - v_top = s • (b - v_top) by rw [hx_ray, add_sub_cancel_left],
          smul_smul, inv_mul_cancel₀ hs_ne, one_smul, add_sub_cancel]

    have hConePart : IsPolyCellPartition (box3D R₀ z_hi z_top) (L_cone.map (fun p => tetCell p.2)) := by
      let cells_bot : List PolyCell3 := idxTris.map (fun e => tetCell (botCone e))
      let cells_bdry : List PolyCell3 := (List.finRange 12).map (fun k => tetCell (bdryTet k))
      have hConeMapEq : L_cone.map (fun p => tetCell p.2) = cells_bot ++ cells_bdry := by
        dsimp only [L_cone, coneLayerPairList, cells_bot, botCone]
        rw [List.map_append, List.map_map, List.map_map]
        change _ ++ Bdry.map tetCell = _
        rw [hBdryEq, List.map_map]
        rfl
      rw [hConeMapEq]
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rw [← hConeMapEq] at hH
        rcases List.mem_map.mp hH with ⟨p, hp, rfl⟩
        exact (hTetHull p.2 (hConeDetAll p hp)).2
      · intro i j hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        let bx : R3 := v_top + (mu x)⁻¹ • (x - v_top)
        have hBotCase : ∀ (u : ℕ) (hu : u < idxTris.length),
            x ∈ interior (polyCellSet (tetCell (botCone (idxTris[u]'hu)))) →
            bx 2 = z_hi ∧ (bx 0, bx 1) ∈ triInt2D (idxTri2D V (idxTris[u]'hu)) := by
          intro u hu hxu
          let e := idxTris[u]'hu
          have he : e ∈ idxTris := List.getElem_mem _
          obtain ⟨hV1, hV2, hV3⟩ := hBotVertsInBox e he
          obtain ⟨α₁, α₂, α₃, h1, h2, h3, hsum, hbx_eq⟩ :=
            hConeIntRay (botCone e) x rfl (hBotDet e he) hV1 hV2 hV3 hxu (by
              intro a1 a2 a3 _ _ _ ha_sum
              right; right; right; right; left
              dsimp only [botCone]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_2]
              linear_combination z_hi * ha_sum)
          change bx = _ at hbx_eq
          have hbx2 : bx 2 = z_hi := by
            rw [hbx_eq]; dsimp only [botCone]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_2]
            linear_combination z_hi * hsum
          have hbx_xy : (bx 0, bx 1) =
              α₁ • (idxTri2D V e).1 + α₃ • (idxTri2D V e).2.1 + α₂ • (idxTri2D V e).2.2 := by
            rw [hbx_eq]; dsimp only [botCone]
            ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0, lift_1]; ring }
          have hpos2D := (hMeshTris e he).2.2.2.2
          refine ⟨hbx2, ?_⟩
          rw [hbx_xy]
          exact hTriIntOfPos _ (ne_of_gt hpos2D) α₁ α₃ α₂ h1 h3 h2 (by linarith)
        have hBdryCase : ∀ (k : Fin 12),
            x ∈ interior (polyCellSet (tetCell (bdryTet k))) →
            z_hi < bx 2 ∧ bdryTag bx = k.val := by
          intro k hxk
          have hT1 : (bdryTet k).1 = v_top := by
            fin_cases k <;> rfl
          obtain ⟨hV1, hV2, hV3⟩ := hBdryVertsInBox k
          obtain ⟨α₁, α₂, α₃, h1, h2, h3, hsum, hbx_eq⟩ :=
            hConeIntRay (bdryTet k) x hT1 (hBdryDet k) hV1 hV2 hV3 hxk
              (fun a1 a2 a3 ha1 ha2 ha3 hasum => (hBdryTriChar k a1 a2 a3 ha1 ha2 ha3 hasum).1)
          change bx = _ at hbx_eq
          obtain ⟨_, hgt, htag⟩ := hBdryTriChar k α₁ α₂ α₃ h1 h2 h3 hsum
          rw [← hbx_eq] at hgt htag
          exact ⟨hgt, htag⟩
        have hlen_bot : cells_bot.length = idxTris.length := List.length_map _
        have hlen_bdry : cells_bdry.length = 12 := by simp [cells_bdry]
        change x ∈ interior (polyCellSet ((cells_bot ++ cells_bdry)[i.val]'i.isLt)) at hxi
        change x ∈ interior (polyCellSet ((cells_bot ++ cells_bdry)[j.val]'j.isLt)) at hxj
        by_cases hi : i.val < cells_bot.length <;> by_cases hj : j.val < cells_bot.length
        · rw [List.getElem_append_left hi, List.getElem_map] at hxi
          rw [List.getElem_append_left hj, List.getElem_map] at hxj
          obtain ⟨_, hInt_i⟩ := hBotCase i.val (hlen_bot ▸ hi) hxi
          obtain ⟨_, hInt_j⟩ := hBotCase j.val (hlen_bot ▸ hj) hxj
          have hij_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hPairGet := List.pairwise_iff_getElem.mp hMeshPair
          rcases lt_or_gt_of_ne hij_ne with hlt | hgt
          · exact Set.disjoint_left.mp (hPairGet i.val j.val (hlen_bot ▸ hi) (hlen_bot ▸ hj) hlt) hInt_i hInt_j
          · exact Set.disjoint_left.mp (hPairGet j.val i.val (hlen_bot ▸ hj) (hlen_bot ▸ hi) hgt) hInt_j hInt_i
        · rw [List.getElem_append_left hi, List.getElem_map] at hxi
          rw [List.getElem_append_right (Nat.le_of_not_lt hj)] at hxj
          simp only [cells_bdry, List.getElem_map, List.getElem_finRange] at hxj
          have hk : j.val - cells_bot.length < 12 := by
            have := j.isLt; simp only [List.length_append, hlen_bdry] at this; omega
          obtain ⟨hbx_eq, _⟩ := hBotCase i.val (hlen_bot ▸ hi) hxi
          obtain ⟨hbx_gt, _⟩ := hBdryCase ⟨j.val - cells_bot.length, hk⟩ hxj
          linarith
        · rw [List.getElem_append_right (Nat.le_of_not_lt hi)] at hxi
          simp only [cells_bdry, List.getElem_map, List.getElem_finRange] at hxi
          rw [List.getElem_append_left hj, List.getElem_map] at hxj
          have hk : i.val - cells_bot.length < 12 := by
            have := i.isLt; simp only [List.length_append, hlen_bdry] at this; omega
          obtain ⟨hbx_gt, _⟩ := hBdryCase ⟨i.val - cells_bot.length, hk⟩ hxi
          obtain ⟨hbx_eq, _⟩ := hBotCase j.val (hlen_bot ▸ hj) hxj
          linarith
        · rw [List.getElem_append_right (Nat.le_of_not_lt hi)] at hxi
          rw [List.getElem_append_right (Nat.le_of_not_lt hj)] at hxj
          simp only [cells_bdry, List.getElem_map, List.getElem_finRange] at hxi hxj
          have hki : i.val - cells_bot.length < 12 := by
            have := i.isLt; simp only [List.length_append, hlen_bdry] at this; omega
          have hkj : j.val - cells_bot.length < 12 := by
            have := j.isLt; simp only [List.length_append, hlen_bdry] at this; omega
          obtain ⟨_, htag_i⟩ := hBdryCase ⟨i.val - cells_bot.length, hki⟩ hxi
          obtain ⟨_, htag_j⟩ := hBdryCase ⟨j.val - cells_bot.length, hkj⟩ hxj
          have heq_sub : i.val - cells_bot.length = j.val - cells_bot.length :=
            htag_i.symm.trans htag_j
          exact hij (Fin.ext (by omega))
      · apply Set.Subset.antisymm
        · intro x hx
          let s : ℝ := mu x
          have hs0 : 0 ≤ s := hMuNonneg x
          have hs1 : s ≤ 1 := (hMuLeOneIff x).mpr hx
          have hConeCover : ∀ (T : Tet3) (α₁ α₂ α₃ : ℝ) (b : R3),
              T.1 = v_top → 0 < tetDet T →
              0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ → α₁ + α₂ + α₃ = 1 →
              b = α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2 →
              (1 - s) • v_top + s • b ∈ polyCellSet (tetCell T) := by
            intro T α₁ α₂ α₃ b hT1 hDT h1 h2 h3 hsum hb_eq
            refine ((hBarySpec T hDT).1 _).mpr
              ⟨1 - s, s * α₁, s * α₂, s * α₃, by linarith, mul_nonneg hs0 h1, mul_nonneg hs0 h2,
                mul_nonneg hs0 h3, by linear_combination s * hsum, ?_⟩
            rw [hb_eq, hT1]
            apply hExtR3 <;> { simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring }
          have hMemBdry : ∀ k : Fin 12, tetCell (bdryTet k) ∈ cells_bot ++ cells_bdry := by
            intro k
            exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k))
          rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
          · have hxeq : x = v_top := (hMuZeroIff x).mp hs_zero.symm
            rw [hxeq]
            let k0 : Fin 12 := ⟨0, by decide⟩
            refine ⟨tetCell (bdryTet k0), hMemBdry k0, ?_⟩
            exact ((hBarySpec _ (hBdryDet k0)).1 v_top).mpr
              ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by ring,
                by dsimp only [k0]; rw [hBT0]; simp⟩
          · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
            let b : R3 := v_top + s⁻¹ • (x - v_top)
            have hxb : (1 - s) • v_top + s • b = x := by
              dsimp only [b]
              apply hExtR3 <;> {
                simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                field_simp [hs_ne]; ring }
            have hmu_b : mu b = 1 := by
              have hhom := hMuHom s⁻¹ (x - v_top) (inv_nonneg.mpr (le_of_lt hs_pos))
              rw [add_sub_cancel] at hhom
              change mu b = s⁻¹ * s at hhom
              rw [inv_mul_cancel₀ hs_ne] at hhom
              exact hhom
            obtain ⟨hb_box, hb_faces⟩ := (hMuEqOneIff b).mp hmu_b
            obtain ⟨hb0_lo, hb0_hi⟩ := abs_le.mp hb_box.1
            obtain ⟨hb1_lo, hb1_hi⟩ := abs_le.mp hb_box.2.1
            have hb2_lo : z_hi ≤ b 2 := hb_box.2.2.1
            have hb2_hi : b 2 ≤ z_top := hb_box.2.2.2
            let ζ : ℝ := (b 2 - z_hi) / dzc
            have hζ0 : 0 ≤ ζ := div_nonneg (sub_nonneg.mpr hb2_lo) (le_of_lt hdzc_pos)
            have hζ1 : ζ ≤ 1 := (div_le_one hdzc_pos).mpr (sub_le_sub_right hb2_hi z_hi)
            rw [← hxb]
            rcases hb_faces with hb0_neg | hb0_pos | hb1_neg | hb1_pos | hb2_bot | hb2_top
            · by_cases hw_hi : (1 - ζ) * y_L + ζ * R₀ ≤ b 1
              · let k6 : Fin 12 := ⟨6, by decide⟩
                refine ⟨_, hMemBdry k6, hConeCover (bdryTet k6) (1 - ζ - (R₀ - b 1) / (R₀ - y_L))
                  ((R₀ - b 1) / (R₀ - y_L)) ζ b rfl (hBdryDet k6) ?_ ?_ hζ0 (by ring) ?_⟩
                · have hnum : 0 ≤ (1 - ζ) * (R₀ - y_L) - (R₀ - b 1) := by linarith
                  have hdiv := div_nonneg hnum (le_of_lt hyLp)
                  rwa [sub_div, mul_div_cancel_right₀ _ hyLp_ne] at hdiv
                · exact div_nonneg (by linarith) (le_of_lt hyLp)
                · dsimp only [k6]; rw [hBT6]; dsimp only [ζ]; rw [hz_top_eq]
                  apply hExtR3
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                    rw [hb0_neg]; field_simp [hdzc_ne, hyLp_ne]; ring
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                    field_simp [hdzc_ne, hyLp_ne]; ring
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                    field_simp [hdzc_ne, hyLp_ne]; ring
              · by_cases hw_lo : b 1 ≤ (1 - ζ) * y_L - ζ * R₀
                · let k7 : Fin 12 := ⟨7, by decide⟩
                  refine ⟨_, hMemBdry k7, hConeCover (bdryTet k7) ((b 1 + R₀) / (y_L + R₀))
                    (1 - ζ - (b 1 + R₀) / (y_L + R₀)) ζ b rfl (hBdryDet k7) ?_ ?_ hζ0 (by ring) ?_⟩
                  · exact div_nonneg (by linarith) (le_of_lt hyLm)
                  · have hnum : 0 ≤ (1 - ζ) * (y_L + R₀) - (b 1 + R₀) := by linarith
                    have hdiv := div_nonneg hnum (le_of_lt hyLm)
                    rwa [sub_div, mul_div_cancel_right₀ _ hyLm_ne] at hdiv
                  · dsimp only [k7]; rw [hBT7]; dsimp only [ζ]; rw [hz_top_eq]
                    apply hExtR3
                    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                      rw [hb0_neg]; field_simp [hdzc_ne, hyLm_ne]; ring
                    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                      field_simp [hdzc_ne, hyLm_ne]; ring
                    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                      field_simp [hdzc_ne, hyLm_ne]; ring
                · let k8 : Fin 12 := ⟨8, by decide⟩
                  refine ⟨_, hMemBdry k8, hConeCover (bdryTet k8) (1 - ζ)
                    ((ζ * R₀ + (1 - ζ) * y_L - b 1) / (2 * R₀))
                    ((ζ * R₀ - (1 - ζ) * y_L + b 1) / (2 * R₀)) b rfl (hBdryDet k8)
                    (by linarith) (div_nonneg (by linarith) (le_of_lt h2R0_pos))
                    (div_nonneg (by linarith) (le_of_lt h2R0_pos))
                    (by field_simp [h2R0_ne]; ring) ?_⟩
                  dsimp only [k8]; rw [hBT8]; dsimp only [ζ]; rw [hz_top_eq]
                  apply hExtR3
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                    rw [hb0_neg]; field_simp [hdzc_ne, h2R0_ne]; ring
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                    field_simp [hdzc_ne, h2R0_ne]; ring
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                    field_simp [hdzc_ne, h2R0_ne]; ring
            · by_cases he_lo : b 1 ≤ (1 - ζ) * y_R - ζ * R₀
              · let k9 : Fin 12 := ⟨9, by decide⟩
                refine ⟨_, hMemBdry k9, hConeCover (bdryTet k9) (1 - ζ - (b 1 + R₀) / (y_R + R₀))
                  ((b 1 + R₀) / (y_R + R₀)) ζ b rfl (hBdryDet k9) ?_ ?_ hζ0 (by ring) ?_⟩
                · have hnum : 0 ≤ (1 - ζ) * (y_R + R₀) - (b 1 + R₀) := by linarith
                  have hdiv := div_nonneg hnum (le_of_lt hyRm)
                  rwa [sub_div, mul_div_cancel_right₀ _ hyRm_ne] at hdiv
                · exact div_nonneg (by linarith) (le_of_lt hyRm)
                · dsimp only [k9]; rw [hBT9]; dsimp only [ζ]; rw [hz_top_eq]
                  apply hExtR3
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                    rw [hb0_pos]; field_simp [hdzc_ne, hyRm_ne]; ring
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                    field_simp [hdzc_ne, hyRm_ne]; ring
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                    field_simp [hdzc_ne, hyRm_ne]; ring
              · by_cases he_hi : (1 - ζ) * y_R + ζ * R₀ ≤ b 1
                · let k10 : Fin 12 := ⟨10, by decide⟩
                  refine ⟨_, hMemBdry k10, hConeCover (bdryTet k10) ((R₀ - b 1) / (R₀ - y_R))
                    (1 - ζ - (R₀ - b 1) / (R₀ - y_R)) ζ b rfl (hBdryDet k10) ?_ ?_ hζ0 (by ring) ?_⟩
                  · exact div_nonneg (by linarith) (le_of_lt hyRp)
                  · have hnum : 0 ≤ (1 - ζ) * (R₀ - y_R) - (R₀ - b 1) := by linarith
                    have hdiv := div_nonneg hnum (le_of_lt hyRp)
                    rwa [sub_div, mul_div_cancel_right₀ _ hyRp_ne] at hdiv
                  · dsimp only [k10]; rw [hBT10]; dsimp only [ζ]; rw [hz_top_eq]
                    apply hExtR3
                    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                      rw [hb0_pos]; field_simp [hdzc_ne, hyRp_ne]; ring
                    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                      field_simp [hdzc_ne, hyRp_ne]; ring
                    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                      field_simp [hdzc_ne, hyRp_ne]; ring
                · let k11 : Fin 12 := ⟨11, by decide⟩
                  refine ⟨_, hMemBdry k11, hConeCover (bdryTet k11) (1 - ζ)
                    ((ζ * R₀ - (1 - ζ) * y_R + b 1) / (2 * R₀))
                    ((ζ * R₀ + (1 - ζ) * y_R - b 1) / (2 * R₀)) b rfl (hBdryDet k11)
                    (by linarith) (div_nonneg (by linarith) (le_of_lt h2R0_pos))
                    (div_nonneg (by linarith) (le_of_lt h2R0_pos))
                    (by field_simp [h2R0_ne]; ring) ?_⟩
                  dsimp only [k11]; rw [hBT11]; dsimp only [ζ]; rw [hz_top_eq]
                  apply hExtR3
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                    rw [hb0_pos]; field_simp [hdzc_ne, h2R0_ne]; ring
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                    field_simp [hdzc_ne, h2R0_ne]; ring
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                    field_simp [hdzc_ne, h2R0_ne]; ring
            · let ξ : ℝ := (b 0 + R₀) / (2 * R₀)
              have hξ0 : 0 ≤ ξ := div_nonneg (by linarith) (le_of_lt h2R0_pos)
              have hξ1 : ξ ≤ 1 := (div_le_one h2R0_pos).mpr (by linarith)
              rcases le_total ζ ξ with hle | hge
              · let k2 : Fin 12 := ⟨2, by decide⟩
                refine ⟨_, hMemBdry k2, hConeCover (bdryTet k2) (1 - ξ) (ξ - ζ) ζ b rfl (hBdryDet k2)
                  (by linarith) (by linarith) hζ0 (by ring) ?_⟩
                dsimp only [k2]; rw [hBT2]; dsimp only [ξ, ζ]; rw [hz_top_eq]
                apply hExtR3
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                  field_simp [hdzc_ne, h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                  rw [hb1_neg]; field_simp [hdzc_ne, h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                  field_simp [hdzc_ne, h2R0_ne]; ring
              · let k3 : Fin 12 := ⟨3, by decide⟩
                refine ⟨_, hMemBdry k3, hConeCover (bdryTet k3) (1 - ζ) ξ (ζ - ξ) b rfl (hBdryDet k3)
                  (by linarith) hξ0 (by linarith) (by ring) ?_⟩
                dsimp only [k3]; rw [hBT3]; dsimp only [ξ, ζ]; rw [hz_top_eq]
                apply hExtR3
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                  field_simp [hdzc_ne, h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                  rw [hb1_neg]; field_simp [hdzc_ne, h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                  field_simp [hdzc_ne, h2R0_ne]; ring
            · let ξ' : ℝ := (R₀ - b 0) / (2 * R₀)
              have hξ0 : 0 ≤ ξ' := div_nonneg (by linarith) (le_of_lt h2R0_pos)
              have hξ1 : ξ' ≤ 1 := (div_le_one h2R0_pos).mpr (by linarith)
              rcases le_total ζ ξ' with hle | hge
              · let k4 : Fin 12 := ⟨4, by decide⟩
                refine ⟨_, hMemBdry k4, hConeCover (bdryTet k4) (1 - ξ') (ξ' - ζ) ζ b rfl (hBdryDet k4)
                  (by linarith) (by linarith) hζ0 (by ring) ?_⟩
                dsimp only [k4]; rw [hBT4]; dsimp only [ξ', ζ]; rw [hz_top_eq]
                apply hExtR3
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                  field_simp [hdzc_ne, h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                  rw [hb1_pos]; field_simp [hdzc_ne, h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                  field_simp [hdzc_ne, h2R0_ne]; ring
              · let k5 : Fin 12 := ⟨5, by decide⟩
                refine ⟨_, hMemBdry k5, hConeCover (bdryTet k5) (1 - ζ) ξ' (ζ - ξ') b rfl (hBdryDet k5)
                  (by linarith) hξ0 (by linarith) (by ring) ?_⟩
                dsimp only [k5]; rw [hBT5]; dsimp only [ξ', ζ]; rw [hz_top_eq]
                apply hExtR3
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                  field_simp [hdzc_ne, h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                  rw [hb1_pos]; field_simp [hdzc_ne, h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                  field_simp [hdzc_ne, h2R0_ne]; ring
            · have hb_sq : (b 0, b 1) ∈ closedSquare2 R₀ := ⟨hb_box.1, hb_box.2.1⟩
              rw [← hMeshCov, Set.mem_iUnion₂] at hb_sq
              rcases hb_sq with ⟨e, he, hb_tri⟩
              obtain ⟨γ₀, γ₁, γ₂, hγ0, hγ1, hγ2, hγsum, hb_xy⟩ :=
                (hTriHullDecomp (idxTri2D V e).1 (idxTri2D V e).2.1 (idxTri2D V e).2.2 (b 0, b 1)).mp hb_tri
              have hb0_eq := congr_arg Prod.fst hb_xy
              have hb1_eq := congr_arg Prod.snd hb_xy
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hb0_eq hb1_eq
              refine ⟨tetCell (botCone e), List.mem_append_left _ (List.mem_map_of_mem he),
                hConeCover (botCone e) γ₀ γ₂ γ₁ b rfl (hBotDet e he) hγ0 hγ2 hγ1 (by linarith) ?_⟩
              dsimp only [botCone]
              apply hExtR3
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_0]; linarith
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_1]; linarith
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_2]
                rw [hb2_bot]; linear_combination -z_hi * hγsum
            · rcases le_total (b 1) (b 0) with hle | hge
              · let k0 : Fin 12 := ⟨0, by decide⟩
                refine ⟨_, hMemBdry k0, hConeCover (bdryTet k0) ((R₀ - b 0) / (2 * R₀))
                  ((b 0 - b 1) / (2 * R₀)) ((R₀ + b 1) / (2 * R₀)) b rfl (hBdryDet k0)
                  (div_nonneg (by linarith) (le_of_lt h2R0_pos))
                  (div_nonneg (by linarith) (le_of_lt h2R0_pos))
                  (div_nonneg (by linarith) (le_of_lt h2R0_pos))
                  (by field_simp [h2R0_ne]; ring) ?_⟩
                dsimp only [k0]; rw [hBT0]; dsimp only
                apply hExtR3
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                  field_simp [h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                  field_simp [h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                  rw [hb2_top]; field_simp [h2R0_ne]; ring
              · let k1 : Fin 12 := ⟨1, by decide⟩
                refine ⟨_, hMemBdry k1, hConeCover (bdryTet k1) ((R₀ - b 1) / (2 * R₀))
                  ((R₀ + b 0) / (2 * R₀)) ((b 1 - b 0) / (2 * R₀)) b rfl (hBdryDet k1)
                  (div_nonneg (by linarith) (le_of_lt h2R0_pos))
                  (div_nonneg (by linarith) (le_of_lt h2R0_pos))
                  (div_nonneg (by linarith) (le_of_lt h2R0_pos))
                  (by field_simp [h2R0_ne]; ring) ?_⟩
                dsimp only [k1]; rw [hBT1]; dsimp only
                apply hExtR3
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_0]
                  field_simp [h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_1]
                  field_simp [h2R0_ne]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR3_2]
                  rw [hb2_top]; field_simp [h2R0_ne]; ring
        · rintro x ⟨H, hH, hxH⟩
          rcases List.mem_append.mp hH with hbot | hbdry
          · rcases List.mem_map.mp hbot with ⟨e, he, rfl⟩
            rw [(hTetHull (botCone e) (hBotDet e he)).1] at hxH
            obtain ⟨hU1, hU2, hU3⟩ := hBotVertsInBox e he
            refine convexHull_min ?_ (hBoxConv z_hi z_top) hxH
            rintro v (rfl | rfl | rfl | rfl)
            · exact hVtopInBox
            · exact hU1
            · exact hU2
            · exact hU3
          · rcases List.mem_map.mp hbdry with ⟨kf, _, rfl⟩
            have hT1 : (bdryTet kf).1 = v_top := by fin_cases kf <;> rfl
            rw [(hTetHull (bdryTet kf) (hBdryDet kf)).1] at hxH
            obtain ⟨hU1, hU2, hU3⟩ := hBdryVertsInBox kf
            refine convexHull_min ?_ (hBoxConv z_hi z_top) hxH
            rintro v (rfl | rfl | rfl | rfl)
            · rw [hT1]; exact hVtopInBox
            · exact hU1
            · exact hU2
            · exact hU3

    have hNormMkR3Z : ∀ δ : ℝ, 0 ≤ δ → ‖BraidClosure.mkR3 0 0 δ‖ = δ := by
      intro δ hδ
      have hsq : ‖BraidClosure.mkR3 0 0 δ‖ ^ 2 = δ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [mkR3_0, mkR3_1, mkR3_2, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (BraidClosure.mkR3 0 0 δ)]

    have hBoxDisj : ∀ z_a z_b z_c : ℝ,
        Disjoint (interior (box3D R₀ z_a z_b)) (interior (box3D R₀ z_b z_c)) := by
      intro z_a z_b z_c
      rw [Set.disjoint_left]
      intro x hx1 hx2
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx1
      have hmem : x + BraidClosure.mkR3 0 0 (ε / 2) ∈ box3D R₀ z_a z_b := by
        apply interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
            hNormMkR3Z (ε / 2) (le_of_lt (half_pos hε))]
        linarith
      have hhi : (x + BraidClosure.mkR3 0 0 (ε / 2)) 2 ≤ z_b := hmem.2.2.2
      have hlo : z_b ≤ x 2 := (interior_subset hx2).2.2.1
      change x 2 + ε / 2 ≤ z_b at hhi
      linarith

    have hBoxUnion : ∀ {z_a z_b z_c : ℝ}, z_a ≤ z_b → z_b ≤ z_c →
        box3D R₀ z_a z_b ∪ box3D R₀ z_b z_c = box3D R₀ z_a z_c := by
      intro z_a z_b z_c hab hbc
      ext x
      simp only [Set.mem_union, box3D, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h0, h1, ha, hb⟩ | ⟨h0, h1, hb, hc⟩)
        · exact ⟨h0, h1, ha, le_trans hb hbc⟩
        · exact ⟨h0, h1, le_trans hab hb, hc⟩
      · rintro ⟨h0, h1, ha, hc⟩
        rcases le_total (x 2) z_b with hle | hge
        · exact Or.inl ⟨h0, h1, ha, hle⟩
        · exact Or.inr ⟨h0, h1, hge, hc⟩

    have hAppendPart : ∀ {X₁ X₂ : Set R3} {C₁ C₂ : List PolyCell3},
        IsPolyCellPartition X₁ C₁ →
        IsPolyCellPartition X₂ C₂ →
        Disjoint (interior X₁) (interior X₂) →
        IsPolyCellPartition (X₁ ∪ X₂) (C₁ ++ C₂) := by
      intro X₁ X₂ C₁ C₂ hP₁ hP₂ hDisjInt
      have hSub₁ : ∀ H ∈ C₁, polyCellSet H ⊆ X₁ := by
        intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
      have hSub₂ : ∀ H ∈ C₂, polyCellSet H ⊆ X₂ := by
        intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hP₁.1 H h1
        · exact hP₂.1 H h2
      · intro i j hij
        by_cases hi : i.val < C₁.length <;> by_cases hj : j.val < C₁.length
        · change Disjoint (interior (polyCellSet ((C₁ ++ C₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((C₁ ++ C₂)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        · change Disjoint (interior (polyCellSet ((C₁ ++ C₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((C₁ ++ C₂)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
          exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
            (interior_mono (hSub₂ _ (List.getElem_mem _)))
        · change Disjoint (interior (polyCellSet ((C₁ ++ C₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((C₁ ++ C₂)[j.val]'j.isLt)))
          rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
            (interior_mono (hSub₁ _ (List.getElem_mem _)))
        · change Disjoint (interior (polyCellSet ((C₁ ++ C₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((C₁ ++ C₂)[j.val]'j.isLt)))
          have hi2 : i.val - C₁.length < C₂.length := by
            have := i.isLt; simp only [List.length_append] at this; omega
          have hj2 : j.val - C₁.length < C₂.length := by
            have := j.isLt; simp only [List.length_append] at this; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hi),
              List.getElem_append_right (Nat.le_of_not_lt hj)]
          refine hP₂.2.1 ⟨i.val - C₁.length, hi2⟩ ⟨j.val - C₁.length, hj2⟩ ?_
          intro h
          have hval : i.val - C₁.length = j.val - C₁.length := Fin.mk.inj h
          exact hij (Fin.ext (by omega))
      · ext x
        simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
        exact ⟨fun h => h.elim (fun ⟨H, hH, hx⟩ => ⟨H, Or.inl hH, hx⟩)
                              (fun ⟨H, hH, hx⟩ => ⟨H, Or.inr hH, hx⟩),
               fun ⟨H, hH, hx⟩ => hH.elim (fun h1 => Or.inl ⟨H, h1, hx⟩)
                                          (fun h2 => Or.inr ⟨H, h2, hx⟩)⟩

    obtain ⟨hDet₁, hPart₁⟩ := hKF R₀ y_L y_R t₁ t₂ Q idxTris hR₀ ht₁₂ hMesh
    have hConeNe : L_cone ≠ [] := by
      intro hnil
      dsimp only [L_cone, coneLayerPairList] at hnil
      have hbdry_nil := (List.append_eq_nil_iff.mp hnil).2
      simp [coneBdryTets3D] at hbdry_nil
    have hL_ne : L ≠ [] := by
      intro hnil
      dsimp only [L, subslabFullPairList] at hnil
      exact hConeNe (List.append_eq_nil_iff.mp hnil).2
    by_cases hlt : t₂ < z_hi
    · have hdec : @decide (t₂ < z_hi) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hlt
      have hL_eq : L = kfLayerPairList V V V V idxTris t₁ t₂ ++
          kfLayerPairList V V V V idxTris t₂ z_hi ++ L_cone := by
        dsimp only [L, subslabFullPairList, L_cone]
        rw [hdec]
        simp
      obtain ⟨hDet₂, hPart₂⟩ := hKF R₀ y_L y_R t₂ z_hi Q idxTris hR₀ hlt hMesh
      refine ⟨hL_ne, ?_, ?_⟩
      · intro p hp
        rw [hL_eq] at hp
        rcases List.mem_append.mp hp with hp12 | hp3
        · rcases List.mem_append.mp hp12 with hp1 | hp2
          · exact hDet₁ p hp1
          · exact hDet₂ p hp2
        · exact hConeDetAll p hp3
      · rw [hL_eq, List.map_append, List.map_append]
        have hPart12 := hAppendPart hPart₁ hPart₂ (hBoxDisj t₁ t₂ z_hi)
        rw [hBoxUnion (le_of_lt ht₁₂) (le_of_lt hlt)] at hPart12
        have hPart123 := hAppendPart hPart12 hConePart (hBoxDisj t₁ z_hi z_top)
        rwa [hBoxUnion (le_trans (le_of_lt ht₁₂) (le_of_lt hlt)) (le_of_lt hz_hi_top)] at hPart123
    · have heq : t₂ = z_hi := le_antisymm ht₂_hi (not_lt.mp hlt)
      have hdec : @decide (t₂ < z_hi) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hlt
      have hL_eq : L = kfLayerPairList V V V V idxTris t₁ t₂ ++ L_cone := by
        dsimp only [L, subslabFullPairList, L_cone]
        rw [hdec]
        simp
      refine ⟨hL_ne, ?_, ?_⟩
      · intro p hp
        rw [hL_eq] at hp
        rcases List.mem_append.mp hp with hp1 | hp3
        · exact hDet₁ p hp1
        · exact hConeDetAll p hp3
      · rw [hL_eq, List.map_append, heq]
        rw [heq] at hPart₁
        have hPart13 := hAppendPart hPart₁ hConePart (hBoxDisj t₁ z_hi z_top)
        rwa [hBoxUnion (heq ▸ le_of_lt ht₁₂) (le_of_lt hz_hi_top)] at hPart13
  exact ⟨hConj1, hConj2⟩

