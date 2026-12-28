import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part35

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem w0_r3_isolation_and_contraction_to_raw1 (hZ3Step : ∀ (V₁ V₂ : List (ℤ × ℤ × ℤ)) (moves : List Z3DeltaMove),
      checkSimpleZ3 V₁ = true →
      runZ3DeltaSteps V₁ moves = some V₂ →
      IsSimplePoly (V₂.map z3ToR3) ∧
        Relation.EqvGen PLDeltaStep (V₁.map z3ToR3) (V₂.map z3ToR3)) :
    ∃ P_raw₁ : PLKnot,
      P_raw₁.vertices = raw1PicZ3.map z3ToR3 ∧
      P_raw₁.IsSimple ∧
      Relation.EqvGen PLDeltaStep (w0PicZ3.map z3ToR3) P_raw₁.vertices :=
by
  have hEngineSound : ∀ (V₁ V₂ : List (ℤ × ℤ × ℤ)) (moves : List Z3DeltaMove),
      z3RunBVH V₁ moves = some V₂ →
      runZ3DeltaSteps V₁ moves = some V₂ := by
    intro V₁ V₂ moves hRun
    have hForceNat : ∀ n : ℕ, z3ForceNat n = some n := fun n => by cases n <;> rfl
    have hCloneZ : ∀ z : ℤ, fle_cloneZ z = some z := fun z => by cases z <;> rfl
    have hCloneZ3List : ∀ L : List (ℤ × ℤ × ℤ), fle_cloneZ3List L = some L := by
      intro L
      induction L with
      | nil => rfl
      | cons p rest ih =>
          rcases p with ⟨x, y, z⟩
          simp only [fle_cloneZ3List, hCloneZ, ih]
    have hForceBvh : ∀ t : Z3EdgeBVH, z3ForceBvh t = some t := fun t => by cases t <;> rfl
    have hLtZ : ∀ a b : ℤ, (fle_ltZ a b = true) ↔ a < b := by
      intro a b
      cases a with
      | ofNat m =>
          cases b with
          | ofNat n =>
              simp only [fle_ltZ, Bool.not_eq_true', Mathlib.Meta.NormNum.ble_eq_false,
                Int.ofNat_eq_natCast]
              omega
          | negSucc n =>
              simp only [fle_ltZ, Bool.false_eq_true, false_iff, Int.ofNat_eq_natCast, Int.negSucc_eq]
              omega
      | negSucc m =>
          cases b with
          | ofNat n =>
              simp only [fle_ltZ, true_iff, Int.ofNat_eq_natCast, Int.negSucc_eq]
              omega
          | negSucc n =>
              simp only [fle_ltZ, Bool.not_eq_true', Mathlib.Meta.NormNum.ble_eq_false,
                Int.negSucc_eq]
              omega
    have hMinZ_le : ∀ a b : ℤ, fle_minZ a b ≤ a ∧ fle_minZ a b ≤ b := by
      intro a b
      unfold fle_minZ
      by_cases h : fle_ltZ a b = true
      · simp only [h, ↓reduceIte]
        rw [hLtZ] at h
        omega
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [hLtZ] at h
        omega
    have hMaxZ_ge : ∀ a b : ℤ, a ≤ fle_maxZ a b ∧ b ≤ fle_maxZ a b := by
      intro a b
      unfold fle_maxZ
      by_cases h : fle_ltZ b a = true
      · simp only [h, ↓reduceIte]
        rw [hLtZ] at h
        omega
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [hLtZ] at h
        omega
    have hMkLeaf : ∀ P Q : ℤ × ℤ × ℤ,
        z3MkLeaf P Q = Z3EdgeBVH.leaf
          (fle_minZ P.1 Q.1) (fle_maxZ P.1 Q.1)
          (fle_minZ P.2.1 Q.2.1) (fle_maxZ P.2.1 Q.2.1)
          (fle_minZ P.2.2 Q.2.2) (fle_maxZ P.2.2 Q.2.2) P Q := by
      intro P Q
      rcases P with ⟨px, py, pz⟩
      rcases Q with ⟨qx, qy, qz⟩
      simp only [z3MkLeaf, hCloneZ]
    have hMkNode : ∀ L R : Z3EdgeBVH,
        z3MkBvhNode L R = Z3EdgeBVH.node
          (z3BvhSz L + z3BvhSz R)
          (fle_minZ (z3BvhBox L).xlo (z3BvhBox R).xlo)
          (fle_maxZ (z3BvhBox L).xhi (z3BvhBox R).xhi)
          (fle_minZ (z3BvhBox L).ylo (z3BvhBox R).ylo)
          (fle_maxZ (z3BvhBox L).yhi (z3BvhBox R).yhi)
          (fle_minZ (z3BvhBox L).zlo (z3BvhBox R).zlo)
          (fle_maxZ (z3BvhBox L).zhi (z3BvhBox R).zhi)
          L R := by
      intro L R
      simp only [z3MkBvhNode, hForceBvh, hForceNat, hCloneZ]
    have hEdgesPos : ∀ t : Z3EdgeBVH, 1 ≤ (z3BvhEdges t).length := by
      intro t
      induction t with
      | leaf => simp [z3BvhEdges]
      | node _ _ _ _ _ _ _ L R ihL ihR =>
          simp only [z3BvhEdges, List.length_append]
          omega
    have hValidSz : ∀ t : Z3EdgeBVH, z3BvhValid t → z3BvhSz t = (z3BvhEdges t).length := by
      intro t ht
      cases t with
      | leaf => rfl
      | node sz x0 x1 y0 y1 z0 z1 L R =>
          simp only [z3BvhValid] at ht
          simp only [z3BvhSz, z3BvhEdges, List.length_append]
          exact ht.2.2.1
    have hValidBox : ∀ t : Z3EdgeBVH, z3BvhValid t →
        ∀ e ∈ z3BvhEdges t,
          z3BvhInBox (z3BvhBox t).xlo (z3BvhBox t).xhi
            (z3BvhBox t).ylo (z3BvhBox t).yhi
            (z3BvhBox t).zlo (z3BvhBox t).zhi e := by
      intro t ht e he
      cases t with
      | leaf x0 x1 y0 y1 z0 z1 P Q =>
          simp only [z3BvhEdges, List.mem_singleton] at he
          subst he
          exact ht
      | node sz x0 x1 y0 y1 z0 z1 L R =>
          simp only [z3BvhValid] at ht
          exact ht.2.2.2 e he
    have hValidMkLeaf : ∀ P Q : ℤ × ℤ × ℤ,
        z3BvhValid (z3MkLeaf P Q) ∧ z3BvhEdges (z3MkLeaf P Q) = [(P, Q)] := by
      intro P Q
      rw [hMkLeaf P Q]
      refine ⟨?_, rfl⟩
      simp only [z3BvhValid, z3BvhInBox]
      have hx1 := hMinZ_le P.1 Q.1; have hx2 := hMaxZ_ge P.1 Q.1
      have hy1 := hMinZ_le P.2.1 Q.2.1; have hy2 := hMaxZ_ge P.2.1 Q.2.1
      have hz1 := hMinZ_le P.2.2 Q.2.2; have hz2 := hMaxZ_ge P.2.2 Q.2.2
      omega
    have hValidMkNode : ∀ L R : Z3EdgeBVH, z3BvhValid L → z3BvhValid R →
        z3BvhValid (z3MkBvhNode L R) ∧ z3BvhEdges (z3MkBvhNode L R) = z3BvhEdges L ++ z3BvhEdges R := by
      intro L R hL hR
      rw [hMkNode L R]
      refine ⟨?_, rfl⟩
      simp only [z3BvhValid]
      refine ⟨hL, hR, by rw [hValidSz L hL, hValidSz R hR], ?_⟩
      intro e he
      have hx1 := hMinZ_le (z3BvhBox L).xlo (z3BvhBox R).xlo
      have hx2 := hMaxZ_ge (z3BvhBox L).xhi (z3BvhBox R).xhi
      have hy1 := hMinZ_le (z3BvhBox L).ylo (z3BvhBox R).ylo
      have hy2 := hMaxZ_ge (z3BvhBox L).yhi (z3BvhBox R).yhi
      have hz1 := hMinZ_le (z3BvhBox L).zlo (z3BvhBox R).zlo
      have hz2 := hMaxZ_ge (z3BvhBox L).zhi (z3BvhBox R).zhi
      rcases List.mem_append.mp he with heL | heR
      · have hb := hValidBox L hL e heL
        simp only [z3BvhInBox] at hb ⊢
        omega
      · have hb := hValidBox R hR e heR
        simp only [z3BvhInBox] at hb ⊢
        omega
    have hAabbClear : ∀ (A B C P Q : ℤ × ℤ × ℤ) (tx0 tx1 ty0 ty1 tz0 tz1 x0 x1 y0 y1 z0 z1 : ℤ),
        z3BvhInBox tx0 tx1 ty0 ty1 tz0 tz1 (A, B) →
        z3BvhInBox tx0 tx1 ty0 ty1 tz0 tz1 (A, C) →
        z3BvhInBox x0 x1 y0 y1 z0 z1 (P, Q) →
        (fle_ltZ tx1 x0 || fle_ltZ x1 tx0 ||
         fle_ltZ ty1 y0 || fle_ltZ y1 ty0 ||
         fle_ltZ tz1 z0 || fle_ltZ z1 tz0) = true →
        z3EdgeClearOfTri A B C (P, Q) = true := by
      intro A B C P Q tx0 tx1 ty0 ty1 tz0 tz1 x0 x1 y0 y1 z0 z1 hAB hAC hPQ hDisj
      simp only [z3BvhInBox] at hAB hAC hPQ
      simp only [Bool.or_eq_true, hLtZ] at hDisj
      have hPA : (P == A) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        omega
      have hQA : (Q == A) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        omega
      have hPC : (P == C) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        omega
      have hQC : (Q == C) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        omega
      have hBbox : z3BboxDisjointSegTri P Q A B C = true := by
        unfold z3BboxDisjointSegTri
        rw [decide_eq_true_eq]
        omega
      unfold z3EdgeClearOfTri z3SegIntersectsTri
      simp [hPA, hQA, hPC, hQC, hBbox]
    have hBvhClearSound : ∀ (A B C : ℤ × ℤ × ℤ) (tx0 tx1 ty0 ty1 tz0 tz1 : ℤ) (t : Z3EdgeBVH),
        z3BvhValid t →
        z3BvhInBox tx0 tx1 ty0 ty1 tz0 tz1 (A, B) →
        z3BvhInBox tx0 tx1 ty0 ty1 tz0 tz1 (A, C) →
        z3BvhClear A B C tx0 tx1 ty0 ty1 tz0 tz1 t = true →
        ∀ e ∈ z3BvhEdges t, z3EdgeClearOfTri A B C e = true := by
      intro A B C tx0 tx1 ty0 ty1 tz0 tz1 t hVal hAB hAC hClr
      induction t with
      | leaf x0 x1 y0 y1 z0 z1 P Q =>
          intro e he
          simp only [z3BvhEdges, List.mem_singleton] at he
          subst he
          simp only [z3BvhValid] at hVal
          unfold z3BvhClear at hClr
          by_cases hPrune : (fle_ltZ tx1 x0 || fle_ltZ x1 tx0 ||
              fle_ltZ ty1 y0 || fle_ltZ y1 ty0 ||
              fle_ltZ tz1 z0 || fle_ltZ z1 tz0) = true
          · exact hAabbClear A B C P Q tx0 tx1 ty0 ty1 tz0 tz1 x0 x1 y0 y1 z0 z1 hAB hAC hVal hPrune
          · simp only [hPrune, Bool.false_eq_true, ↓reduceIte] at hClr
            exact hClr
      | node sz x0 x1 y0 y1 z0 z1 L R ihL ihR =>
          intro e he
          simp only [z3BvhValid] at hVal
          unfold z3BvhClear at hClr
          by_cases hPrune : (fle_ltZ tx1 x0 || fle_ltZ x1 tx0 ||
              fle_ltZ ty1 y0 || fle_ltZ y1 ty0 ||
              fle_ltZ tz1 z0 || fle_ltZ z1 tz0) = true
          · rcases e with ⟨P, Q⟩
            exact hAabbClear A B C P Q tx0 tx1 ty0 ty1 tz0 tz1 x0 x1 y0 y1 z0 z1
              hAB hAC (hVal.2.2.2 (P, Q) he) hPrune
          · simp only [hPrune, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hClr
            rcases List.mem_append.mp he with heL | heR
            · exact ihL hVal.1 hClr.1 e heL
            · exact ihR hVal.2.1 hClr.2 e heR
    have hAllClearIff : ∀ (A B C : ℤ × ℤ × ℤ) (eds : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
        (∀ e ∈ eds, z3EdgeClearOfTri A B C e = true) →
        z3AllEdgesClearOfTri A B C eds = true := by
      intro A B C eds hAll
      induction eds with
      | nil => rfl
      | cons e rest ih =>
          simp only [z3AllEdgesClearOfTri, Bool.and_eq_true]
          exact ⟨hAll e (List.mem_cons_self), ih (fun e' he' => hAll e' (List.mem_cons_of_mem e he'))⟩
    have hTriBox : ∀ A B C : ℤ × ℤ × ℤ,
        let tx0 := fle_minZ A.1 (fle_minZ B.1 C.1)
        let tx1 := fle_maxZ A.1 (fle_maxZ B.1 C.1)
        let ty0 := fle_minZ A.2.1 (fle_minZ B.2.1 C.2.1)
        let ty1 := fle_maxZ A.2.1 (fle_maxZ B.2.1 C.2.1)
        let tz0 := fle_minZ A.2.2 (fle_minZ B.2.2 C.2.2)
        let tz1 := fle_maxZ A.2.2 (fle_maxZ B.2.2 C.2.2)
        z3BvhInBox tx0 tx1 ty0 ty1 tz0 tz1 (A, B) ∧
        z3BvhInBox tx0 tx1 ty0 ty1 tz0 tz1 (A, C) := by
      intro A B C
      have hx1 := hMinZ_le B.1 C.1; have hx2 := hMinZ_le A.1 (fle_minZ B.1 C.1)
      have hx3 := hMaxZ_ge B.1 C.1; have hx4 := hMaxZ_ge A.1 (fle_maxZ B.1 C.1)
      have hy1 := hMinZ_le B.2.1 C.2.1; have hy2 := hMinZ_le A.2.1 (fle_minZ B.2.1 C.2.1)
      have hy3 := hMaxZ_ge B.2.1 C.2.1; have hy4 := hMaxZ_ge A.2.1 (fle_maxZ B.2.1 C.2.1)
      have hz1 := hMinZ_le B.2.2 C.2.2; have hz2 := hMinZ_le A.2.2 (fle_minZ B.2.2 C.2.2)
      have hz3 := hMaxZ_ge B.2.2 C.2.2; have hz4 := hMaxZ_ge A.2.2 (fle_maxZ B.2.2 C.2.2)
      simp only [z3BvhInBox]
      omega
    have hHalfNat : ∀ n : ℕ, 2 * z3HalfNat n ≤ n ∧ n ≤ 2 * z3HalfNat n + 1 := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
          match n with
          | 0 => simp [z3HalfNat]
          | 1 => simp [z3HalfNat]
          | m + 2 =>
              have hm := ih m (by omega)
              simp only [z3HalfNat]
              omega
    have hBuild0 : ∀ eds : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)), eds ≠ [] →
        z3BvhValid (z3BvhBuildChain eds) ∧ z3BvhEdges (z3BvhBuildChain eds) = eds := by
      intro eds heds
      induction eds with
      | nil => contradiction
      | cons e₁ rest ih =>
          cases rest with
          | nil =>
              rcases e₁ with ⟨P, Q⟩
              simpa [z3BvhBuildChain] using hValidMkLeaf P Q
          | cons e₂ rest' =>
              have ⟨hValR, hEdR⟩ := ih (List.cons_ne_nil e₂ rest')
              rcases e₁ with ⟨P, Q⟩
              have ⟨hValL, hEdL⟩ := hValidMkLeaf P Q
              have ⟨hValN, hEdN⟩ := hValidMkNode (z3MkLeaf P Q) (z3BvhBuildChain (e₂ :: rest')) hValL hValR
              simp only [z3BvhBuildChain]
              refine ⟨hValN, ?_⟩
              change z3BvhEdges (z3MkBvhNode (z3MkLeaf P Q) (z3BvhBuildChain (e₂ :: rest'))) = (P, Q) :: e₂ :: rest'
              rw [hEdN, hEdL, hEdR]
              rfl
    have hBuild : ∀ (fuel : ℕ) (eds : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))), eds ≠ [] →
        z3BvhValid (z3BvhBuild fuel eds) ∧ z3BvhEdges (z3BvhBuild fuel eds) = eds := by
      intro fuel
      induction fuel with
      | zero => exact hBuild0
      | succ f ih =>
          intro eds heds
          cases eds with
          | nil => contradiction
          | cons e₁ rest =>
              cases rest with
              | nil =>
                  rcases e₁ with ⟨P, Q⟩
                  simpa [z3BvhBuild] using hValidMkLeaf P Q
              | cons e₂ rest' =>
                  let eds := e₁ :: e₂ :: rest'
                  let mid := z3HalfNat eds.length
                  have hLen : 2 ≤ eds.length := by simp [eds]
                  have hHalf := hHalfNat eds.length
                  have hMidPos : 1 ≤ mid := by dsimp [mid]; omega
                  have hMidLt : mid < eds.length := by dsimp [mid]; omega
                  have hTakeNe : eds.take mid ≠ [] := by
                    intro hNil
                    have hL := congrArg List.length hNil
                    simp only [List.length_take, List.length_nil] at hL
                    omega
                  have hDropNe : eds.drop mid ≠ [] := by
                    intro hNil
                    have hL := congrArg List.length hNil
                    simp only [List.length_drop, List.length_nil] at hL
                    omega
                  have ⟨hValL, hEdL⟩ := ih (eds.take mid) hTakeNe
                  have ⟨hValR, hEdR⟩ := ih (eds.drop mid) hDropNe
                  have ⟨hValN, hEdN⟩ :=
                    hValidMkNode (z3BvhBuild f (eds.take mid)) (z3BvhBuild f (eds.drop mid)) hValL hValR
                  simp only [z3BvhBuild]
                  refine ⟨hValN, ?_⟩
                  change z3BvhEdges (z3MkBvhNode (z3BvhBuild f (eds.take mid)) (z3BvhBuild f (eds.drop mid))) = eds
                  rw [hEdN, hEdL, hEdR, List.take_append_drop]
    have hGet : ∀ (t : Z3EdgeBVH) (idx : ℕ), z3BvhValid t →
        z3BvhGet t idx = (z3BvhEdges t)[idx]? := by
      intro t
      induction t with
      | leaf x0 x1 y0 y1 z0 z1 P Q =>
          intro idx _
          cases idx <;> rfl
      | node sz x0 x1 y0 y1 z0 z1 L R ihL ihR =>
          intro idx hVal
          simp only [z3BvhValid] at hVal
          unfold z3BvhGet z3BvhEdges
          have hSzL : z3BvhSz L = (z3BvhEdges L).length := hValidSz L hVal.1
          by_cases hLt : idx < (z3BvhEdges L).length
          · have hBlt : Nat.blt idx (z3BvhSz L) = true := by rw [Nat.blt_eq, hSzL]; exact hLt
            rw [hBlt]
            simp only [↓reduceIte, ihL idx hVal.1, List.getElem?_append_left hLt]
          · have hBlt : Nat.blt idx (z3BvhSz L) = false := by
              rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq, hSzL]; exact hLt
            have hGe : (z3BvhEdges L).length ≤ idx := Nat.le_of_not_lt hLt
            rw [hBlt]
            simp only [Bool.false_eq_true, ↓reduceIte, hSzL, ihR _ hVal.2.1,
              List.getElem?_append_right hGe]
    have hExpandAt : ∀ (B : ℤ × ℤ × ℤ) (t : Z3EdgeBVH) (idx : ℕ) (A C : ℤ × ℤ × ℤ),
        z3BvhValid t →
        (z3BvhEdges t)[idx]? = some (A, C) →
        z3BvhValid (z3BvhExpandAt B t idx) ∧
          z3BvhEdges (z3BvhExpandAt B t idx) =
            (z3BvhEdges t).take idx ++ [(A, B), (B, C)] ++ (z3BvhEdges t).drop (idx + 1) := by
      intro B t
      induction t with
      | leaf x0 x1 y0 y1 z0 z1 P Q =>
          intro idx A C _ hAt
          cases idx with
          | zero =>
              simp only [z3BvhEdges, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hAt
              rcases hAt with ⟨rfl, rfl⟩
              have ⟨hVL, hEL⟩ := hValidMkLeaf P B
              have ⟨hVR, hER⟩ := hValidMkLeaf B Q
              have ⟨hVN, hEN⟩ := hValidMkNode (z3MkLeaf P B) (z3MkLeaf B Q) hVL hVR
              simp only [z3BvhExpandAt, z3BvhEdges]
              refine ⟨hVN, ?_⟩
              rw [hEN, hEL, hER]
              rfl
          | succ k =>
              simp [z3BvhEdges] at hAt
      | node sz x0 x1 y0 y1 z0 z1 L R ihL ihR =>
          intro idx A C hVal hAt
          simp only [z3BvhValid] at hVal
          simp only [z3BvhEdges] at hAt ⊢
          have hSzL : z3BvhSz L = (z3BvhEdges L).length := hValidSz L hVal.1
          by_cases hLt : idx < (z3BvhEdges L).length
          · rw [List.getElem?_append_left hLt] at hAt
            have ⟨hVE, hEE⟩ := ihL idx A C hVal.1 hAt
            have ⟨hVN, hEN⟩ := hValidMkNode (z3BvhExpandAt B L idx) R hVE hVal.2.1
            have hBlt : Nat.blt idx (z3BvhSz L) = true := by rw [Nat.blt_eq, hSzL]; exact hLt
            unfold z3BvhExpandAt
            rw [hBlt]
            simp only [↓reduceIte]
            refine ⟨hVN, ?_⟩
            rw [hEN, hEE, List.take_append_of_le_length (Nat.le_of_lt hLt),
              List.drop_append_of_le_length (Nat.succ_le_of_lt hLt)]
            simp only [List.append_assoc]
          · have hGe : (z3BvhEdges L).length ≤ idx := Nat.le_of_not_lt hLt
            rw [List.getElem?_append_right hGe] at hAt
            have ⟨hVE, hEE⟩ := ihR (idx - (z3BvhEdges L).length) A C hVal.2.1 hAt
            have ⟨hVN, hEN⟩ := hValidMkNode L (z3BvhExpandAt B R (idx - (z3BvhEdges L).length)) hVal.1 hVE
            have hBlt : Nat.blt idx (z3BvhSz L) = false := by
              rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq, hSzL]; exact hLt
            unfold z3BvhExpandAt
            rw [hBlt, hSzL]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨hVN, ?_⟩
            have hSub : idx + 1 - (z3BvhEdges L).length = idx - (z3BvhEdges L).length + 1 := by omega
            have hDropNil : (z3BvhEdges L).drop (idx + 1) = [] :=
              List.drop_eq_nil_of_le (by omega)
            rw [hEN, hEE, List.take_append, List.take_of_length_le hGe,
              List.drop_append, hDropNil, List.nil_append, hSub]
            simp only [List.append_assoc]
    have hEraseAt : ∀ (t : Z3EdgeBVH) (idx : ℕ),
        z3BvhValid t →
        2 ≤ (z3BvhEdges t).length →
        idx < (z3BvhEdges t).length →
        z3BvhValid (z3BvhEraseAt t idx) ∧
          z3BvhEdges (z3BvhEraseAt t idx) = (z3BvhEdges t).take idx ++ (z3BvhEdges t).drop (idx + 1) := by
      intro t
      induction t with
      | leaf =>
          intro idx _ h2 _
          simp [z3BvhEdges] at h2
      | node sz x0 x1 y0 y1 z0 z1 L R ihL ihR =>
          intro idx hVal _ hIdxLt
          simp only [z3BvhValid] at hVal
          simp only [z3BvhEdges, List.length_append] at hIdxLt ⊢
          have hSzL : z3BvhSz L = (z3BvhEdges L).length := hValidSz L hVal.1
          have hSzR : z3BvhSz R = (z3BvhEdges R).length := hValidSz R hVal.2.1
          have hPosL : 1 ≤ (z3BvhEdges L).length := hEdgesPos L
          have hPosR : 1 ≤ (z3BvhEdges R).length := hEdgesPos R
          by_cases hLt : idx < (z3BvhEdges L).length
          · have hBlt : Nat.blt idx (z3BvhSz L) = true := by rw [Nat.blt_eq, hSzL]; exact hLt
            by_cases hLe1 : (z3BvhEdges L).length ≤ 1
            · have hBle : Nat.ble (z3BvhSz L) 1 = true := by rw [Nat.ble_eq, hSzL]; exact hLe1
              have hIdx0 : idx = 0 := by omega
              have hLen1 : (z3BvhEdges L).length = 1 := by omega
              subst hIdx0
              unfold z3BvhEraseAt
              rw [hBlt, hBle]
              simp only [↓reduceIte]
              refine ⟨hVal.2.1, ?_⟩
              cases hLList : z3BvhEdges L with
              | nil => simp [hLList] at hLen1
              | cons e rest =>
                  cases rest with
                  | nil => simp
                  | cons _ _ => simp [hLList] at hLen1
            · have hBle : Nat.ble (z3BvhSz L) 1 = false := by
                rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq, hSzL]; exact hLe1
              have h2L : 2 ≤ (z3BvhEdges L).length := by omega
              have ⟨hVE, hEE⟩ := ihL idx hVal.1 h2L hLt
              have ⟨hVN, hEN⟩ := hValidMkNode (z3BvhEraseAt L idx) R hVE hVal.2.1
              unfold z3BvhEraseAt
              rw [hBlt, hBle]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hVN, ?_⟩
              rw [hEN, hEE, List.take_append_of_le_length (Nat.le_of_lt hLt),
                List.drop_append_of_le_length (Nat.succ_le_of_lt hLt), List.append_assoc]
          · have hBlt : Nat.blt idx (z3BvhSz L) = false := by
              rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq, hSzL]; exact hLt
            have hGe : (z3BvhEdges L).length ≤ idx := Nat.le_of_not_lt hLt
            by_cases hLe1 : (z3BvhEdges R).length ≤ 1
            · have hBle : Nat.ble (z3BvhSz R) 1 = true := by rw [Nat.ble_eq, hSzR]; exact hLe1
              have hLenR1 : (z3BvhEdges R).length = 1 := by omega
              have hIdxEq : idx = (z3BvhEdges L).length := by omega
              subst hIdxEq
              unfold z3BvhEraseAt
              rw [hBlt, hBle]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hVal.1, ?_⟩
              have hTake : ((z3BvhEdges L) ++ (z3BvhEdges R)).take (z3BvhEdges L).length = z3BvhEdges L := by
                rw [List.take_append_of_le_length (le_refl _), List.take_length]
              have hDrop : ((z3BvhEdges L) ++ (z3BvhEdges R)).drop ((z3BvhEdges L).length + 1) = [] := by
                rw [List.drop_eq_nil_of_le]
                simp [hLenR1]
              rw [hTake, hDrop, List.append_nil]
            · have hBle : Nat.ble (z3BvhSz R) 1 = false := by
                rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq, hSzR]; exact hLe1
              have h2R : 2 ≤ (z3BvhEdges R).length := by omega
              have hSubLt : idx - (z3BvhEdges L).length < (z3BvhEdges R).length := by omega
              have ⟨hVE, hEE⟩ := ihR (idx - (z3BvhEdges L).length) hVal.2.1 h2R hSubLt
              have ⟨hVN, hEN⟩ := hValidMkNode L (z3BvhEraseAt R (idx - (z3BvhEdges L).length)) hVal.1 hVE
              unfold z3BvhEraseAt
              rw [hBlt, hBle, hSzL]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hVN, ?_⟩
              have hSub : idx + 1 - (z3BvhEdges L).length = idx - (z3BvhEdges L).length + 1 := by omega
              have hDropNil : (z3BvhEdges L).drop (idx + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hEN, hEE, List.take_append, List.take_of_length_le hGe,
                List.drop_append, hDropNil, List.nil_append, hSub, List.append_assoc]
    have hSetAt : ∀ (P' Q' : ℤ × ℤ × ℤ) (t : Z3EdgeBVH) (idx : ℕ),
        z3BvhValid t →
        idx < (z3BvhEdges t).length →
        z3BvhValid (z3BvhSetAt P' Q' t idx) ∧
          z3BvhEdges (z3BvhSetAt P' Q' t idx) =
            (z3BvhEdges t).take idx ++ [(P', Q')] ++ (z3BvhEdges t).drop (idx + 1) := by
      intro P' Q' t
      induction t with
      | leaf =>
          intro idx _ hIdx
          simp only [z3BvhEdges, List.length_singleton] at hIdx
          have hIdx0 : idx = 0 := by omega
          subst hIdx0
          have ⟨hVL, hEL⟩ := hValidMkLeaf P' Q'
          simp only [z3BvhSetAt, z3BvhEdges]
          exact ⟨hVL, hEL⟩
      | node sz x0 x1 y0 y1 z0 z1 L R ihL ihR =>
          intro idx hVal hIdx
          simp only [z3BvhValid] at hVal
          simp only [z3BvhEdges, List.length_append] at hIdx ⊢
          have hSzL : z3BvhSz L = (z3BvhEdges L).length := hValidSz L hVal.1
          by_cases hLt : idx < (z3BvhEdges L).length
          · have ⟨hVS, hES⟩ := ihL idx hVal.1 hLt
            have ⟨hVN, hEN⟩ := hValidMkNode (z3BvhSetAt P' Q' L idx) R hVS hVal.2.1
            have hBlt : Nat.blt idx (z3BvhSz L) = true := by rw [Nat.blt_eq, hSzL]; exact hLt
            unfold z3BvhSetAt
            rw [hBlt]
            simp only [↓reduceIte]
            refine ⟨hVN, ?_⟩
            rw [hEN, hES, List.take_append_of_le_length (Nat.le_of_lt hLt),
              List.drop_append_of_le_length (Nat.succ_le_of_lt hLt)]
            simp only [List.append_assoc]
          · have hGe : (z3BvhEdges L).length ≤ idx := Nat.le_of_not_lt hLt
            have hSubLt : idx - (z3BvhEdges L).length < (z3BvhEdges R).length := by omega
            have ⟨hVS, hES⟩ := ihR (idx - (z3BvhEdges L).length) hVal.2.1 hSubLt
            have ⟨hVN, hEN⟩ := hValidMkNode L (z3BvhSetAt P' Q' R (idx - (z3BvhEdges L).length)) hVal.1 hVS
            have hBlt : Nat.blt idx (z3BvhSz L) = false := by
              rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq, hSzL]; exact hLt
            unfold z3BvhSetAt
            rw [hBlt, hSzL]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨hVN, ?_⟩
            have hSub : idx + 1 - (z3BvhEdges L).length = idx - (z3BvhEdges L).length + 1 := by omega
            have hDropNil : (z3BvhEdges L).drop (idx + 1) = [] :=
              List.drop_eq_nil_of_le (by omega)
            rw [hEN, hES, List.take_append, List.take_of_length_le hGe,
              List.drop_append, hDropNil, List.nil_append, hSub]
            simp only [List.append_assoc]
    have hAuxMapFst : ∀ (v₀ : ℤ × ℤ × ℤ) (L : List (ℤ × ℤ × ℤ)),
        (z3CycleEdgesAux v₀ L).map Prod.fst = L := by
      intro v₀ L
      induction L with
      | nil => rfl
      | cons x rest ih =>
          cases rest with
          | nil => rfl
          | cons y rest' =>
              simp only [z3CycleEdgesAux, List.map_cons, ih]
    have hCycleMapFst : ∀ V : List (ℤ × ℤ × ℤ), (z3CycleEdges V).map Prod.fst = V := by
      intro V
      cases V with
      | nil => rfl
      | cons v₀ rest => exact hAuxMapFst v₀ (v₀ :: rest)
    have hCycleLen : ∀ V : List (ℤ × ℤ × ℤ), (z3CycleEdges V).length = V.length := by
      intro V
      have h := congrArg List.length (hCycleMapFst V)
      simpa [List.length_map] using h
    have hAuxExpand : ∀ (v₀ : ℤ × ℤ × ℤ) (L : List (ℤ × ℤ × ℤ)) (idx : ℕ) (A B C : ℤ × ℤ × ℤ),
        (z3CycleEdgesAux v₀ L)[idx]? = some (A, C) →
        z3CycleEdgesAux v₀ (L.take (idx + 1) ++ [B] ++ L.drop (idx + 1)) =
          (z3CycleEdgesAux v₀ L).take idx ++ [(A, B), (B, C)] ++ (z3CycleEdgesAux v₀ L).drop (idx + 1) := by
      intro v₀ L
      induction L with
      | nil =>
          intro idx A B C hAt
          simp [z3CycleEdgesAux] at hAt
      | cons x rest ih =>
          cases rest with
          | nil =>
              intro idx A B C hAt
              cases idx with
              | zero =>
                  simp only [z3CycleEdgesAux, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hAt
                  rcases hAt with ⟨rfl, rfl⟩
                  rfl
              | succ k =>
                  simp [z3CycleEdgesAux] at hAt
          | cons y rest' =>
              intro idx A B C hAt
              cases idx with
              | zero =>
                  simp only [z3CycleEdgesAux, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hAt
                  rcases hAt with ⟨rfl, rfl⟩
                  rfl
              | succ k =>
                  simp only [z3CycleEdgesAux, List.getElem?_cons_succ] at hAt
                  have hTail :
                      (x :: y :: rest').take (k + 2) ++ [B] ++ (x :: y :: rest').drop (k + 2) =
                        x :: ((y :: rest').take (k + 1) ++ [B] ++ (y :: rest').drop (k + 1)) := rfl
                  rw [hTail]
                  have hNonNil :
                      (y :: rest').take (k + 1) ++ [B] ++ (y :: rest').drop (k + 1) =
                        y :: (rest'.take k ++ [B] ++ rest'.drop k) := rfl
                  have hStep :
                      z3CycleEdgesAux v₀ (x :: ((y :: rest').take (k + 1) ++ [B] ++ (y :: rest').drop (k + 1))) =
                        (x, y) :: z3CycleEdgesAux v₀ ((y :: rest').take (k + 1) ++ [B] ++ (y :: rest').drop (k + 1)) := by
                    rw [hNonNil]
                    rfl
                  rw [hStep, ih k A B C hAt]
                  rfl
    have hAuxContract : ∀ (v₀ : ℤ × ℤ × ℤ) (k : ℕ) (L : List (ℤ × ℤ × ℤ)),
        k + 2 < L.length →
        let L_red := L.take (k + 1) ++ L.drop (k + 2)
        ∃ A B C : ℤ × ℤ × ℤ,
          L[k + 1]? = some B ∧
          (z3CycleEdgesAux v₀ L)[k]? = some (A, B) ∧
          (z3CycleEdgesAux v₀ L)[k + 1]? = some (B, C) ∧
          (z3CycleEdgesAux v₀ L_red)[k]? = some (A, C) ∧
          z3CycleEdgesAux v₀ L_red =
            (z3CycleEdgesAux v₀ L).take k ++ [(A, C)] ++ (z3CycleEdgesAux v₀ L).drop (k + 2) := by
      intro v₀ k
      induction k with
      | zero =>
          intro L hLen
          rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
          · simp at hLen
          · simp at hLen
          · simp at hLen
          · refine ⟨a, b, c, rfl, rfl, rfl, rfl, rfl⟩
      | succ k' ih =>
          intro L hLen
          rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
          · simp at hLen
          · simp at hLen
          · simp at hLen
          · have hLen' : k' + 2 < (y :: z :: rest).length := by
              simp at hLen ⊢; omega
            obtain ⟨A, B, C, h1, h2, h3, h4, h5⟩ := ih (y :: z :: rest) hLen'
            refine ⟨A, B, C, ?_, ?_, ?_, ?_, ?_⟩
            · simpa using h1
            · simpa [z3CycleEdgesAux] using h2
            · simpa [z3CycleEdgesAux] using h3
            · change (z3CycleEdgesAux v₀ (x :: y :: (z :: rest).take k' ++ (z :: rest).drop (k' + 1)))[k' + 1]? = some (A, C)
              simpa [z3CycleEdgesAux] using h4
            · change z3CycleEdgesAux v₀ (x :: y :: ((z :: rest).take k' ++ (z :: rest).drop (k' + 1))) =
                (x, y) :: ((z3CycleEdgesAux v₀ (y :: z :: rest)).take k' ++ [(A, C)] ++
                  (z3CycleEdgesAux v₀ (y :: z :: rest)).drop (k' + 2))
              change (x, y) :: z3CycleEdgesAux v₀ ((y :: z :: rest).take (k' + 1) ++ (y :: z :: rest).drop (k' + 2)) = _
              rw [h5]
    let StateInv (V : List (ℤ × ℤ × ℤ)) (t : Z3EdgeBVH) : Prop :=
      3 ≤ V.length ∧ z3BvhValid t ∧ z3BvhEdges t = z3CycleEdges V
    have hStepSound : ∀ (V : List (ℤ × ℤ × ℤ)) (t₀ t' : Z3EdgeBVH) (stepMod₀ stepMod' : ℕ) (m : Z3DeltaMove),
        StateInv V t₀ →
        z3StepBVH t₀ stepMod₀ m = some (t', stepMod') →
        ∃ V' : List (ℤ × ℤ × ℤ), stepZ3DeltaMove V m = some V' ∧ StateInv V' t' := by
      intro V t₀ t' stepMod₀ stepMod' m hInv hStep
      unfold z3StepBVH at hStep
      dsimp only at hStep
      have hPreInv : StateInv V (if Nat.beq stepMod₀ 64 then z3BvhBuild 10 (z3BvhEdges t₀) else t₀) := by
        by_cases h64 : Nat.beq stepMod₀ 64 = true
        · simp only [h64, ↓reduceIte]
          have hNe : z3BvhEdges t₀ ≠ [] := by
            intro hNil
            have hL := congrArg List.length hNil
            rw [hInv.2.2, hCycleLen] at hL
            simp only [List.length_nil] at hL
            have h3 := hInv.1
            omega
          have ⟨hVB, hEB⟩ := hBuild 10 (z3BvhEdges t₀) hNe
          exact ⟨hInv.1, hVB, hEB.trans hInv.2.2⟩
        · simp only [h64, Bool.false_eq_true, ↓reduceIte]
          exact hInv
      set t := if Nat.beq stepMod₀ 64 then z3BvhBuild 10 (z3BvhEdges t₀) else t₀
      set stepMod := if Nat.beq stepMod₀ 64 then 0 else stepMod₀
      rw [hForceBvh t, hForceNat (stepMod + 1)] at hStep
      dsimp only at hStep
      have hSzEq : z3BvhSz t = V.length := by
        rw [hValidSz t hPreInv.2.1, hPreInv.2.2, hCycleLen]
      cases m with
      | expand idx pt =>
          by_cases hGuard : (Nat.ble 3 (z3BvhSz t) && Nat.blt idx (z3BvhSz t)) = true
          · simp only [hGuard, ↓reduceIte] at hStep
            simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, hSzEq] at hGuard
            cases hGetEq : z3BvhGet t idx with
            | none => simp [hGetEq] at hStep
            | some pr =>
                rcases pr with ⟨A, C⟩
                rw [hGetEq] at hStep
                dsimp only at hStep
                by_cases hOk : (!z3IsCollinear A pt C &&
                    z3BvhClear A pt C
                      (fle_minZ A.1 (fle_minZ pt.1 C.1))
                      (fle_maxZ A.1 (fle_maxZ pt.1 C.1))
                      (fle_minZ A.2.1 (fle_minZ pt.2.1 C.2.1))
                      (fle_maxZ A.2.1 (fle_maxZ pt.2.1 C.2.1))
                      (fle_minZ A.2.2 (fle_minZ pt.2.2 C.2.2))
                      (fle_maxZ A.2.2 (fle_maxZ pt.2.2 C.2.2)) t) = true
                · simp only [hOk, ↓reduceIte, hForceBvh] at hStep
                  injection hStep with hPair
                  injection hPair with ht' _
                  subst ht'
                  simp only [Bool.and_eq_true] at hOk
                  have hEdAt : (z3CycleEdges V)[idx]? = some (A, C) := by
                    rw [← hPreInv.2.2, ← hGet t idx hPreInv.2.1]
                    exact hGetEq
                  have ⟨hTB1, hTB2⟩ := hTriBox A pt C
                  have hAllClr : z3AllEdgesClearOfTri A pt C (z3CycleEdges V) = true := by
                    rw [← hPreInv.2.2]
                    exact hAllClearIff A pt C (z3BvhEdges t)
                      (hBvhClearSound A pt C _ _ _ _ _ _ t hPreInv.2.1 hTB1 hTB2 hOk.2)
                  rcases V with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩⟩
                  · simp [StateInv] at hPreInv
                  · simp [StateInv] at hPreInv
                  · simp [StateInv] at hPreInv
                  · have hCanExp : z3CanExpand (v₀ :: v₁ :: v₂ :: rest) idx pt = true := by
                      unfold z3CanExpand
                      simp [hEdAt, hOk.1, hAllClr]
                    let V' := (v₀ :: v₁ :: v₂ :: rest).take (idx + 1) ++ [pt] ++
                      (v₀ :: v₁ :: v₂ :: rest).drop (idx + 1)
                    refine ⟨V', ?_, ?_⟩
                    · simp [stepZ3DeltaMove, hCanExp, V']
                    · have hAtBvh : (z3BvhEdges t)[idx]? = some (A, C) := by
                        rw [hPreInv.2.2]; exact hEdAt
                      have ⟨hVE, hEE⟩ := hExpandAt pt t idx A C hPreInv.2.1 hAtBvh
                      refine ⟨?_, hVE, ?_⟩
                      · dsimp [V']
                        rw [List.length_append, List.length_append, List.length_take, List.length_drop]
                        simp
                        omega
                      · rw [hEE, hPreInv.2.2]
                        have hV'Head : z3CycleEdges V' = z3CycleEdgesAux v₀ V' := rfl
                        rw [hV'Head]
                        exact (hAuxExpand v₀ (v₀ :: v₁ :: v₂ :: rest) idx A pt C hEdAt).symm
                · simp [hOk] at hStep
          · simp [hGuard] at hStep
      | contract idx =>
          by_cases hGuard : (Nat.ble 4 (z3BvhSz t) && Nat.ble 1 idx && Nat.blt (idx + 1) (z3BvhSz t)) = true
          · simp only [hGuard, ↓reduceIte] at hStep
            simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, hSzEq] at hGuard
            rcases hGuard with ⟨⟨h4, h1⟩, hIdxLt⟩
            rcases V with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, rest⟩⟩⟩⟩
            · simp at h4
            · simp at h4
            · simp at h4
            · simp at h4
            · let V_full := v₀ :: v₁ :: v₂ :: v₃ :: rest
              have hk : ∃ k : ℕ, idx = k + 1 := ⟨idx - 1, by omega⟩
              rcases hk with ⟨k, rfl⟩
              have hkLen : k + 2 < V_full.length := hIdxLt
              obtain ⟨A₀, B₀, C₀, hVAt, hEd0, hEd1, hEdRedAt, hEdRedEq⟩ :=
                hAuxContract v₀ k V_full hkLen
              have hGet0 : z3BvhGet t k = some (A₀, B₀) := by
                rw [hGet t k hPreInv.2.1, hPreInv.2.2]
                exact hEd0
              have hGet1 : z3BvhGet t (k + 1) = some (B₀, C₀) := by
                rw [hGet t (k + 1) hPreInv.2.1, hPreInv.2.2]
                exact hEd1
              have hkSub : k + 1 - 1 = k := rfl
              rw [hkSub, hGet0, hGet1] at hStep
              dsimp only at hStep
              let t_red := z3BvhSetAt A₀ C₀ (z3BvhEraseAt t (k + 1)) k
              rw [hForceBvh t_red] at hStep
              dsimp only at hStep
              by_cases hOk : (!z3IsCollinear A₀ B₀ C₀ &&
                  z3BvhClear A₀ B₀ C₀
                    (fle_minZ A₀.1 (fle_minZ B₀.1 C₀.1))
                    (fle_maxZ A₀.1 (fle_maxZ B₀.1 C₀.1))
                    (fle_minZ A₀.2.1 (fle_minZ B₀.2.1 C₀.2.1))
                    (fle_maxZ A₀.2.1 (fle_maxZ B₀.2.1 C₀.2.1))
                    (fle_minZ A₀.2.2 (fle_minZ B₀.2.2 C₀.2.2))
                    (fle_maxZ A₀.2.2 (fle_maxZ B₀.2.2 C₀.2.2)) t_red) = true
              · simp only [hOk, ↓reduceIte] at hStep
                injection hStep with hPair
                injection hPair with ht' _
                subst ht'
                simp only [Bool.and_eq_true] at hOk
                have hEdLen : (z3BvhEdges t).length = V_full.length := by
                  rw [hPreInv.2.2, hCycleLen]
                have ⟨hVEr, hEEr⟩ := hEraseAt t (k + 1) hPreInv.2.1 (by omega) (by omega)
                have hErLen : k < (z3BvhEdges (z3BvhEraseAt t (k + 1))).length := by
                  rw [hEEr, List.length_append, List.length_take, List.length_drop]
                  omega
                have ⟨hVRed, hERed⟩ := hSetAt A₀ C₀ (z3BvhEraseAt t (k + 1)) k hVEr hErLen
                let V_red := V_full.take (k + 1) ++ V_full.drop (k + 2)
                have hVRedHead : z3CycleEdges V_red = z3CycleEdgesAux v₀ V_red := rfl
                have hTakeLen : ((z3BvhEdges t).take (k + 1)).length = k + 1 := by
                  rw [List.length_take]
                  omega
                have hERedSimp : z3BvhEdges t_red = z3CycleEdges V_red := by
                  dsimp [t_red]
                  rw [hERed, hEEr]
                  have hT : ((z3BvhEdges t).take (k + 1) ++ (z3BvhEdges t).drop (k + 2)).take k =
                      (z3BvhEdges t).take k := by
                    rw [List.take_append_of_le_length (by omega), List.take_take]
                    simp
                  have hD : ((z3BvhEdges t).take (k + 1) ++ (z3BvhEdges t).drop (k + 2)).drop (k + 1) =
                      (z3BvhEdges t).drop (k + 2) := by
                    rw [List.drop_append_of_le_length (by omega)]
                    have hNil : ((z3BvhEdges t).take (k + 1)).drop (k + 1) = [] := by
                      rw [List.drop_eq_nil_of_le (by omega)]
                    rw [hNil, List.nil_append]
                  rw [hT, hD, hPreInv.2.2, hVRedHead]
                  exact hEdRedEq.symm
                have ⟨hTB1, hTB2⟩ := hTriBox A₀ B₀ C₀
                have hAllClr : z3AllEdgesClearOfTri A₀ B₀ C₀ (z3CycleEdges V_red) = true := by
                  rw [← hERedSimp]
                  exact hAllClearIff A₀ B₀ C₀ (z3BvhEdges t_red)
                    (hBvhClearSound A₀ B₀ C₀ _ _ _ _ _ _ t_red hVRed hTB1 hTB2 hOk.2)
                have hCanCon : z3CanContract V_full (k + 1) = true := by
                  unfold z3CanContract
                  change (match V_full[k + 1]? with
                    | none => false
                    | some B =>
                        let eds_red := z3CycleEdges V_red
                        let iPrev := if (k + 1 == 0) then V_red.length - 1 else k
                        match eds_red[iPrev]? with
                        | none => false
                        | some (A, C) => !z3IsCollinear A B C && z3AllEdgesClearOfTri A B C eds_red) = true
                  rw [hVAt]
                  have hNe0 : (k + 1 == 0) = false := rfl
                  rw [hNe0]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hEdRedAt' : (z3CycleEdges V_red)[k]? = some (A₀, C₀) := by
                    rw [hVRedHead]
                    exact hEdRedAt
                  rw [hEdRedAt']
                  simp [hOk.1, hAllClr]
                refine ⟨V_red, ?_, ?_⟩
                · simp [stepZ3DeltaMove, hCanCon, V_red, V_full]
                · refine ⟨?_, hVRed, hERedSimp⟩
                  dsimp [V_red, V_full] at hkLen ⊢
                  rw [List.length_append, List.length_take, List.length_drop]
                  simp only [List.length_cons] at hkLen ⊢
                  omega
              · simp [hOk] at hStep
          · simp [hGuard] at hStep
    have hLoopSound : ∀ (ms : List Z3DeltaMove) (V : List (ℤ × ℤ × ℤ)) (t : Z3EdgeBVH) (stepMod : ℕ),
        StateInv V t →
        z3RunBVHLoop t stepMod ms = some V₂ →
        runZ3DeltaSteps V ms = some V₂ := by
      intro ms
      induction ms with
      | nil =>
          intro V t stepMod hInv hLoop
          simp only [z3RunBVHLoop, hCloneZ3List, hInv.2.2, hCycleMapFst, Option.some.injEq] at hLoop
          subst hLoop
          rfl
      | cons m rest ih =>
          intro V t stepMod hInv hLoop
          unfold z3RunBVHLoop at hLoop
          cases hStep : z3StepBVH t stepMod m with
          | none => simp [hStep] at hLoop
          | some pr =>
              rcases pr with ⟨t', stepMod'⟩
              rw [hStep] at hLoop
              obtain ⟨V', hStepRef, hInv'⟩ := hStepSound V t t' stepMod stepMod' m hInv hStep
              unfold runZ3DeltaSteps
              rw [hStepRef]
              exact ih V' t' stepMod' hInv' hLoop
    unfold z3RunBVH at hRun
    rcases V₁ with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩⟩
    · simp at hRun
    · simp at hRun
    · simp at hRun
    · let V_init := v₀ :: v₁ :: v₂ :: rest
      have hNe : z3CycleEdges V_init ≠ [] := by
        intro hNil
        have hL := congrArg List.length hNil
        rw [hCycleLen] at hL
        simp [V_init] at hL
      have ⟨hVB, hEB⟩ := hBuild 10 (z3CycleEdges V_init) hNe
      have hInitInv : StateInv V_init (z3BvhBuild 10 (z3CycleEdges V_init)) :=
        ⟨by simp [V_init], hVB, hEB⟩
      exact hLoopSound moves V_init (z3BvhBuild 10 (z3CycleEdges V_init)) 0 hInitInv hRun
  have hRunAppend : ∀ (m₁ m₂ : List Z3DeltaMove) (U₁ U₂ U₃ : List (ℤ × ℤ × ℤ)),
      runZ3DeltaSteps U₁ m₁ = some U₂ →
      runZ3DeltaSteps U₂ m₂ = some U₃ →
      runZ3DeltaSteps U₁ (m₁ ++ m₂) = some U₃ := by
    intro m₁ m₂ U₁ U₂ U₃ h₁ h₂
    induction m₁ generalizing U₁ with
    | nil =>
        simp only [runZ3DeltaSteps, Option.some.injEq] at h₁
        subst h₁
        exact h₂
    | cons m ms ih =>
        unfold runZ3DeltaSteps at h₁
        simp only [List.cons_append, runZ3DeltaSteps]
        cases hStep : stepZ3DeltaMove U₁ m with
        | none => simp [hStep] at h₁
        | some U' =>
            rw [hStep] at h₁
            exact ih U' h₁
  obtain ⟨moves₁, hB₁⟩ := w0_r3_stage1_bvh_cert
  obtain ⟨moves₂, hB₂⟩ := w_stage1_r3_stage2_bvh_cert
  obtain ⟨moves₃, hB₃⟩ := w_stage2_isolation_contraction_to_w157_bvh_cert
  have hR₁ : runZ3DeltaSteps w0PicZ3 moves₁ = some wR3Stage1Z3 :=
    hEngineSound w0PicZ3 wR3Stage1Z3 moves₁ hB₁
  have hR₂ : runZ3DeltaSteps wR3Stage1Z3 moves₂ = some wR3Stage2Z3 :=
    hEngineSound wR3Stage1Z3 wR3Stage2Z3 moves₂ hB₂
  have hR₃ : runZ3DeltaSteps wR3Stage2Z3 moves₃ = some w157PicZ3 :=
    hEngineSound wR3Stage2Z3 w157PicZ3 moves₃ hB₃
  have hR₂₃ : runZ3DeltaSteps wR3Stage1Z3 (moves₂ ++ moves₃) = some w157PicZ3 :=
    hRunAppend moves₂ moves₃ wR3Stage1Z3 wR3Stage2Z3 w157PicZ3 hR₂ hR₃
  have hRunAll : runZ3DeltaSteps w0PicZ3 (moves₁ ++ (moves₂ ++ moves₃)) = some w157PicZ3 :=
    hRunAppend moves₁ (moves₂ ++ moves₃) w0PicZ3 wR3Stage1Z3 w157PicZ3 hR₁ hR₂₃
  have hSimpW0 : checkSimpleZ3 w0PicZ3 = true := by decide +kernel
  obtain ⟨hSimp157, hEqv157⟩ :=
    hZ3Step w0PicZ3 w157PicZ3 (moves₁ ++ (moves₂ ++ moves₃)) hSimpW0 hRunAll
  have hLe41 : 41 ≤ (w157PicZ3.map z3ToR3).length := by
    rw [List.length_map]
    decide +kernel
  have hCyc := (pl_cyclic_and_reverse_delta_equiv (w157PicZ3.map z3ToR3) hSimp157).2 41 hLe41
  have hSimpRot : IsSimplePoly ((w157PicZ3.map z3ToR3).drop 41 ++ (w157PicZ3.map z3ToR3).take 41) :=
    hCyc.2.2.1
  have hEqvRot : Relation.EqvGen PLDeltaStep (w157PicZ3.map z3ToR3)
      ((w157PicZ3.map z3ToR3).drop 41 ++ (w157PicZ3.map z3ToR3).take 41) :=
    hCyc.2.2.2.2
  have hRotZ3 : w157PicZ3.drop 41 ++ w157PicZ3.take 41 = raw1PicZ3 :=
    beq_iff_eq.mp (by decide +kernel)
  have hRotR3 :
      (w157PicZ3.map z3ToR3).drop 41 ++ (w157PicZ3.map z3ToR3).take 41 = raw1PicZ3.map z3ToR3 := by
    rw [← hRotZ3]
    simp
  rw [hRotR3] at hSimpRot hEqvRot
  let P_raw₁ : PLKnot := ⟨raw1PicZ3.map z3ToR3, hSimpRot.1⟩
  refine ⟨P_raw₁, rfl, ?_, Relation.EqvGen.trans _ _ _ hEqv157 hEqvRot⟩
  intro s t hs ht heq
  exact hSimpRot.2 s hs t ht heq


theorem z3_isolated_crossing_raw_east_sound (V_z3 : List (ℤ × ℤ × ℤ)) (passPairs : List (ℕ × ℕ)) (k₀ : ℕ) (P : PLKnot)
    (hSimp : P.IsSimple)
    (hVerts : P.vertices = V_z3.map z3ToR3)
    (hCheck : checkZ3RawEastPic V_z3 passPairs k₀ = true) :
    IsRawEastAlignedPiccirillo P :=
by
  let N : ℕ := V_z3.length
  let V : List R3 := V_z3.map z3ToR3
  have hV_len : V.length = N := List.length_map z3ToR3
  
  have hConv : ∀ (a b γ : ℝ), 0 ≤ γ → γ ≤ 1 →
      min a b ≤ (1 - γ) * a + γ * b ∧ (1 - γ) * a + γ * b ≤ max a b := by
    intro a b γ hγ0 hγ1
    have h1γ : 0 ≤ 1 - γ := by linarith
    constructor
    · calc min a b = (1 - γ) * min a b + γ * min a b := by ring
        _ ≤ (1 - γ) * a + γ * b :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) h1γ)
            (mul_le_mul_of_nonneg_left (min_le_right a b) hγ0)
    · calc (1 - γ) * a + γ * b
          ≤ (1 - γ) * max a b + γ * max a b :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) h1γ)
            (mul_le_mul_of_nonneg_left (le_max_right a b) hγ0)
        _ = max a b := by ring
  have hSegDisjSound : ∀ (P₁ P₂ Q₁ Q₂ : ℤ × ℤ) (α β : ℝ),
      z2SegsDisjointInt P₁ P₂ Q₁ Q₂ = true →
      0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      (1 - α) * (P₁.1 : ℝ) + α * (P₂.1 : ℝ) = (1 - β) * (Q₁.1 : ℝ) + β * (Q₂.1 : ℝ) →
      (1 - α) * (P₁.2 : ℝ) + α * (P₂.2 : ℝ) = (1 - β) * (Q₁.2 : ℝ) + β * (Q₂.2 : ℝ) →
      False := by
    intro P₁ P₂ Q₁ Q₂ α β hDisj hα0 hα1 hβ0 hβ1 hx hy
    have hux : α * ((P₂.1 : ℝ) - (P₁.1 : ℝ)) - β * ((Q₂.1 : ℝ) - (Q₁.1 : ℝ)) = (Q₁.1 : ℝ) - (P₁.1 : ℝ) := by
      linarith
    have huy : α * ((P₂.2 : ℝ) - (P₁.2 : ℝ)) - β * ((Q₂.2 : ℝ) - (Q₁.2 : ℝ)) = (Q₁.2 : ℝ) - (P₁.2 : ℝ) := by
      linarith
    unfold z2SegsDisjointInt at hDisj
    dsimp only at hDisj
    split_ifs at hDisj with hBbox hDet0 hRcross hDetPos
    · rcases hBbox with h1 | h2 | h3 | h4
      · have h1' : (max (P₁.1 : ℝ) (P₂.1 : ℝ)) < min (Q₁.1 : ℝ) (Q₂.1 : ℝ) := by exact_mod_cast h1
        have hp := (hConv P₁.1 P₂.1 α hα0 hα1).2
        have hq := (hConv Q₁.1 Q₂.1 β hβ0 hβ1).1
        linarith
      · have h2' : (max (Q₁.1 : ℝ) (Q₂.1 : ℝ)) < min (P₁.1 : ℝ) (P₂.1 : ℝ) := by exact_mod_cast h2
        have hp := (hConv P₁.1 P₂.1 α hα0 hα1).1
        have hq := (hConv Q₁.1 Q₂.1 β hβ0 hβ1).2
        linarith
      · have h3' : (max (P₁.2 : ℝ) (P₂.2 : ℝ)) < min (Q₁.2 : ℝ) (Q₂.2 : ℝ) := by exact_mod_cast h3
        have hp := (hConv P₁.2 P₂.2 α hα0 hα1).2
        have hq := (hConv Q₁.2 Q₂.2 β hβ0 hβ1).1
        linarith
      · have h4' : (max (Q₁.2 : ℝ) (Q₂.2 : ℝ)) < min (P₁.2 : ℝ) (P₂.2 : ℝ) := by exact_mod_cast h4
        have hp := (hConv P₁.2 P₂.2 α hα0 hα1).1
        have hq := (hConv Q₁.2 Q₂.2 β hβ0 hβ1).2
        linarith
    · 
      have hDetZ : z2CrossInt (z2SubInt P₂ P₁) (z2SubInt Q₂ Q₁) = 0 := beq_iff_eq.mp hDet0
      have hDetR : ((z2CrossInt (z2SubInt P₂ P₁) (z2SubInt Q₂ Q₁) : ℤ) : ℝ) = 0 := by exact_mod_cast hDetZ
      have hRcZ : z2CrossInt (z2SubInt Q₁ P₁) (z2SubInt P₂ P₁) ≠ 0 := bne_iff_ne.mp hRcross
      have hRcR : ((z2CrossInt (z2SubInt Q₁ P₁) (z2SubInt P₂ P₁) : ℤ) : ℝ) = 0 := by
        push_cast [z2CrossInt, z2SubInt] at hDetR ⊢
        rw [← hux, ← huy]
        calc (α * ((P₂.1 : ℝ) - (P₁.1 : ℝ)) - β * ((Q₂.1 : ℝ) - (Q₁.1 : ℝ))) * ((P₂.2 : ℝ) - (P₁.2 : ℝ)) -
              (α * ((P₂.2 : ℝ) - (P₁.2 : ℝ)) - β * ((Q₂.2 : ℝ) - (Q₁.2 : ℝ))) * ((P₂.1 : ℝ) - (P₁.1 : ℝ))
            = β * (((P₂.1 : ℝ) - (P₁.1 : ℝ)) * ((Q₂.2 : ℝ) - (Q₁.2 : ℝ)) -
                ((P₂.2 : ℝ) - (P₁.2 : ℝ)) * ((Q₂.1 : ℝ) - (Q₁.1 : ℝ))) := by ring
          _ = 0 := by rw [hDetR, mul_zero]
      exact hRcZ (by exact_mod_cast hRcR)
    · 
      have hCol : 0 < z2DotInt (z2SubInt P₂ P₁) (z2SubInt P₂ P₁) ∧
          (max (z2DotInt (z2SubInt Q₁ P₁) (z2SubInt P₂ P₁))
               (z2DotInt (z2SubInt Q₂ P₁) (z2SubInt P₂ P₁)) < 0 ∨
           z2DotInt (z2SubInt P₂ P₁) (z2SubInt P₂ P₁) <
             min (z2DotInt (z2SubInt Q₁ P₁) (z2SubInt P₂ P₁))
                 (z2DotInt (z2SubInt Q₂ P₁) (z2SubInt P₂ P₁))) := decide_eq_true_eq.mp hDisj
      let uu : ℝ := ((z2DotInt (z2SubInt P₂ P₁) (z2SubInt P₂ P₁) : ℤ) : ℝ)
      let d0 : ℝ := ((z2DotInt (z2SubInt Q₁ P₁) (z2SubInt P₂ P₁) : ℤ) : ℝ)
      let d1 : ℝ := ((z2DotInt (z2SubInt Q₂ P₁) (z2SubInt P₂ P₁) : ℤ) : ℝ)
      have huu_pos : 0 < uu := by dsimp only [uu]; exact_mod_cast hCol.1
      have hDotEq : α * uu = (1 - β) * d0 + β * d1 := by
        dsimp only [uu, d0, d1]
        push_cast [z2DotInt, z2SubInt]
        linear_combination
          ((P₂.1 : ℝ) - (P₁.1 : ℝ)) * hx + ((P₂.2 : ℝ) - (P₁.2 : ℝ)) * hy
      have hαuu0 : 0 ≤ α * uu := mul_nonneg hα0 (le_of_lt huu_pos)
      have hαuu1 : α * uu ≤ uu := by nlinarith
      have hd_bd := hConv d0 d1 β hβ0 hβ1
      rcases hCol.2 with hlt | hgt
      · have hlt' : max d0 d1 < 0 := by dsimp only [d0, d1]; exact_mod_cast hlt
        linarith [hd_bd.2]
      · have hgt' : uu < min d0 d1 := by dsimp only [uu, d0, d1]; exact_mod_cast hgt
        linarith [hd_bd.1]
    · 
      have hNot := decide_eq_true_eq.mp hDisj
      let detZ := z2CrossInt (z2SubInt P₂ P₁) (z2SubInt Q₂ Q₁)
      let nsZ := z2CrossInt (z2SubInt Q₁ P₁) (z2SubInt Q₂ Q₁)
      let ntZ := z2CrossInt (z2SubInt Q₁ P₁) (z2SubInt P₂ P₁)
      have hDetR_pos : (0 : ℝ) < (detZ : ℝ) := by dsimp only [detZ]; exact_mod_cast hDetPos
      have hnsR : (nsZ : ℝ) = α * (detZ : ℝ) := by
        dsimp only [nsZ, detZ]
        push_cast [z2CrossInt, z2SubInt]
        rw [← hux, ← huy]
        ring
      have hntR : (ntZ : ℝ) = β * (detZ : ℝ) := by
        dsimp only [ntZ, detZ]
        push_cast [z2CrossInt, z2SubInt]
        rw [← hux, ← huy]
        ring
      apply hNot
      have hc1 : (0 : ℝ) ≤ (nsZ : ℝ) := by rw [hnsR]; nlinarith
      have hc2 : (nsZ : ℝ) ≤ (detZ : ℝ) := by rw [hnsR]; nlinarith
      have hc3 : (0 : ℝ) ≤ (ntZ : ℝ) := by rw [hntR]; nlinarith
      have hc4 : (ntZ : ℝ) ≤ (detZ : ℝ) := by rw [hntR]; nlinarith
      dsimp only [nsZ, ntZ, detZ] at hc1 hc2 hc3 hc4
      exact ⟨by exact_mod_cast hc1, by exact_mod_cast hc2, by exact_mod_cast hc3, by exact_mod_cast hc4⟩
    · 
      have hDetNe : z2CrossInt (z2SubInt P₂ P₁) (z2SubInt Q₂ Q₁) ≠ 0 := by
        intro h0
        exact hDet0 (beq_iff_eq.mpr h0)
      have hNot := decide_eq_true_eq.mp hDisj
      let detZ := z2CrossInt (z2SubInt P₂ P₁) (z2SubInt Q₂ Q₁)
      let nsZ := z2CrossInt (z2SubInt Q₁ P₁) (z2SubInt Q₂ Q₁)
      let ntZ := z2CrossInt (z2SubInt Q₁ P₁) (z2SubInt P₂ P₁)
      have hDetNeg : detZ < 0 := by dsimp only [detZ]; omega
      have hDetR_neg : (detZ : ℝ) < 0 := by exact_mod_cast hDetNeg
      have hnsR : (nsZ : ℝ) = α * (detZ : ℝ) := by
        dsimp only [nsZ, detZ]
        push_cast [z2CrossInt, z2SubInt]
        rw [← hux, ← huy]
        ring
      have hntR : (ntZ : ℝ) = β * (detZ : ℝ) := by
        dsimp only [ntZ, detZ]
        push_cast [z2CrossInt, z2SubInt]
        rw [← hux, ← huy]
        ring
      apply hNot
      have hc1 : (detZ : ℝ) ≤ (nsZ : ℝ) := by rw [hnsR]; nlinarith
      have hc2 : (nsZ : ℝ) ≤ (0 : ℝ) := by rw [hnsR]; nlinarith
      have hc3 : (detZ : ℝ) ≤ (ntZ : ℝ) := by rw [hntR]; nlinarith
      have hc4 : (ntZ : ℝ) ≤ (0 : ℝ) := by rw [hntR]; nlinarith
      dsimp only [nsZ, ntZ, detZ] at hc1 hc2 hc3 hc4
      exact ⟨by exact_mod_cast hc1, by exact_mod_cast hc2, by exact_mod_cast hc3, by exact_mod_cast hc4⟩
  
  have hSpine : ∀ L : List (ℕ × (ℤ × ℤ) × (ℤ × ℤ) × Option ℕ), z2ForceEdgeSpine L = some L := by
    intro L
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨i, ⟨x1, y1⟩, ⟨x2, y2⟩, pOpt⟩
      cases pOpt <;> simp [z2ForceEdgeSpine, ih]
  unfold checkZ3RawEastPic at hCheck
  dsimp only at hCheck
  rw [hSpine] at hCheck
  dsimp only at hCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hCheck
  rcases hCheck with ⟨hN3, hPLen, hSingle, hP0, hP109, hPMonoBool, hPBoundsBool,
    hTurnsBool, hPassCramerBool, hDisjAllBool, hDiagAllBool,
    hk0_lt, hk0_lo, hk0_hi, hy_lt, hEastAllBool⟩
  change 3 ≤ N at hN3
  have hN_pos : 0 < N := by omega
  have hN_ne : N ≠ 0 := by omega
  have hV_ne : V.length ≠ 0 := by rw [hV_len]; exact hN_ne
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hNR_ne : (N : ℝ) ≠ 0 := ne_of_gt hNR_pos
  have hPMonoStep : ∀ m : ℕ, m < 109 →
      (passPairs.getD m (0, 0)).1 < (passPairs.getD (m + 1) (0, 0)).1 := by
    intro m hm
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp hPMonoBool) m (List.mem_range.mpr hm))
  have hPBounds : ∀ pr ∈ passPairs, pr.1 < N ∧ pr.2 < N := by
    intro pr hpr
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp hPBoundsBool) pr hpr)
  have hTurns : ∀ i : ℕ, i < N →
      let a := V_z3.getD i (0, 0, 0)
      let b := V_z3.getD ((i + 1) % N) (0, 0, 0)
      let c := V_z3.getD ((i + 2) % N) (0, 0, 0)
      let u := z2SubInt (b.1, b.2.1) (a.1, a.2.1)
      let v := z2SubInt (c.1, c.2.1) (b.1, b.2.1)
      u ≠ (0, 0) ∧ (z2CrossInt u v ≠ 0 ∨ 0 < z2DotInt u v) := by
    intro i hi
    have h := (List.all_eq_true.mp hTurnsBool) i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      decide_eq_true_eq] at h
    exact h
  have hPassCramer : ∀ pr ∈ passPairs,
      let i := pr.1
      let j := pr.2
      let p₁ := V_z3.getD i (0, 0, 0)
      let p₂ := V_z3.getD ((i + 1) % N) (0, 0, 0)
      let q₁ := V_z3.getD j (0, 0, 0)
      let q₂ := V_z3.getD ((j + 1) % N) (0, 0, 0)
      let u := z2SubInt (p₂.1, p₂.2.1) (p₁.1, p₁.2.1)
      let v := z2SubInt (q₂.1, q₂.2.1) (q₁.1, q₁.2.1)
      let det := z2CrossInt u v
      let r := z2SubInt (q₁.1, q₁.2.1) (p₁.1, p₁.2.1)
      let ns := z2CrossInt r v
      let nt := z2CrossInt r u
      (0 < det ∧ 0 < ns ∧ ns < det ∧ 0 < nt ∧ nt < det) ∨
      (det < 0 ∧ det < ns ∧ ns < 0 ∧ det < nt ∧ nt < 0) := by
    intro pr hpr
    have h := (List.all_eq_true.mp hPassCramerBool) pr hpr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hEastAll : ∀ i : ℕ, i < N → i ≠ k₀ →
      let a := V_z3.getD i (0, 0, 0)
      let b := V_z3.getD ((i + 1) % N) (0, 0, 0)
      let v_bot := V_z3.getD k₀ (0, 0, 0)
      let v_top := V_z3.getD (k₀ + 1) (0, 0, 0)
      4 * max a.2.1 b.2.1 < 3 * v_bot.2.1 + v_top.2.1 ∨
      4 * min a.2.1 b.2.1 > v_bot.2.1 + 3 * v_top.2.1 ∨
      max a.1 b.1 < min v_bot.1 v_top.1 := by
    intro i hi hik0
    let mkEd := fun j : ℕ =>
      let p := V_z3.getD j (0, 0, 0)
      let q := V_z3.getD ((j + 1) % N) (0, 0, 0)
      let partner := (passPairs.find? (fun pr => pr.1 == j)).map Prod.snd
      (j, (p.1, p.2.1), (q.1, q.2.1), partner)
    have he_mem : mkEd i ∈ (List.range N).map mkEd :=
      List.mem_map_of_mem (List.mem_range.mpr hi)
    have hEast_i := (List.all_eq_true.mp hEastAllBool) (mkEd i) he_mem
    dsimp only [mkEd] at hEast_i
    simp only [hik0, ↓reduceIte, decide_eq_true_eq] at hEast_i
    exact hEast_i
  clear hPMonoBool hPBoundsBool hTurnsBool hPassCramerBool hEastAllBool
  
  have hV_getElem : ∀ (idx : ℕ) (hidx : idx < V.length),
      V[idx]'hidx = z3ToR3 (V_z3.getD idx (0, 0, 0)) := by
    intro idx hidx
    have hidx' : idx < V_z3.length := by simpa [V] using hidx
    have hgd : V_z3.getD idx (0, 0, 0) = V_z3[idx]'hidx' := by simp [List.getD, hidx']
    rw [hgd]
    exact List.getElem_map z3ToR3
  have h_s_per : ∀ (t : ℝ) (m : ℤ),
      (t + (m : ℝ) * (V.length : ℝ)) -
        (V.length : ℝ) * (Int.floor ((t + (m : ℝ) * (V.length : ℝ)) / (V.length : ℝ)) : ℝ) =
      t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) := by
    intro t m
    have hVl_ne : (V.length : ℝ) ≠ 0 := by rw [hV_len]; exact hNR_ne
    have hdiv : (t + (m : ℝ) * (V.length : ℝ)) / (V.length : ℝ) = t / (V.length : ℝ) + (m : ℝ) := by
      field_simp [hVl_ne]
    rw [hdiv, Int.floor_add_intCast]
    push_cast
    ring
  have hPer : ∀ (s : ℝ) (m : ℤ), plCurve V (s + (m : ℝ) * (N : ℝ)) = plCurve V s := by
    intro s m
    rw [← hV_len]
    unfold plCurve
    simp only [hV_ne, ↓reduceDIte, h_s_per s m]
  have hDecomp : ∀ s : ℝ, ∃ (m : ℤ) (i : ℕ) (α : ℝ),
      i < N ∧ 0 ≤ α ∧ α < 1 ∧ s = (i : ℝ) + α + (m : ℝ) * (N : ℝ) := by
    intro s
    let m : ℤ := Int.floor (s / (N : ℝ))
    let s₀ : ℝ := s - (m : ℝ) * (N : ℝ)
    have hm_le : (m : ℝ) ≤ s / (N : ℝ) := Int.floor_le _
    have hm_lt : s / (N : ℝ) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hs₀_nonneg : 0 ≤ s₀ := by
      have := (le_div_iff₀ hNR_pos).mp hm_le
      dsimp only [s₀]
      linarith
    have hs₀_lt : s₀ < (N : ℝ) := by
      have := (div_lt_iff₀ hNR_pos).mp hm_lt
      dsimp only [s₀]
      linarith
    let i_z : ℤ := Int.floor s₀
    let i : ℕ := i_z.toNat
    let α : ℝ := s₀ - (i : ℝ)
    have hi_z_nonneg : 0 ≤ i_z := Int.floor_nonneg.mpr hs₀_nonneg
    have hi_z_lt : i_z < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hs₀_lt)
    have hi_eq : (i : ℤ) = i_z := Int.toNat_of_nonneg hi_z_nonneg
    have hi_lt : i < N := by omega
    have hi_cast : (i : ℝ) = (i_z : ℝ) := by exact_mod_cast hi_eq
    have hα0 : 0 ≤ α := by
      dsimp only [α]
      rw [hi_cast]
      linarith [Int.floor_le s₀]
    have hα1 : α < 1 := by
      dsimp only [α]
      rw [hi_cast]
      linarith [Int.lt_floor_add_one s₀]
    exact ⟨m, i, α, hi_lt, hα0, hα1, by dsimp only [α, s₀]; ring⟩
  have hEval : ∀ (i : ℕ) (α : ℝ), i < N → 0 ≤ α → α < 1 →
      let p := V_z3.getD i (0, 0, 0)
      let q := V_z3.getD ((i + 1) % N) (0, 0, 0)
      projXY (plCurve V ((i : ℝ) + α)) =
        ((1 - α) * (p.1 : ℝ) + α * (q.1 : ℝ), (1 - α) * (p.2.1 : ℝ) + α * (q.2.1 : ℝ)) ∧
      projZ (plCurve V ((i : ℝ) + α)) = (1 - α) * (p.2.2 : ℝ) + α * (q.2.2 : ℝ) := by
    intro i α hi hα0 hα1 p q
    let t : ℝ := (i : ℝ) + α
    have hi_le_N : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
    have ht0 : 0 ≤ t := by positivity
    have htN : t < (N : ℝ) := by dsimp only [t]; linarith
    have hfl_div : Int.floor (t / (N : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨div_nonneg ht0 (le_of_lt hNR_pos), by rw [zero_add]; exact (div_lt_one hNR_pos).mpr htN⟩
    have hs_eq : t - (N : ℝ) * (Int.floor (t / (N : ℝ)) : ℝ) = t := by
      rw [hfl_div, Int.cast_zero, mul_zero, sub_zero]
    have hfl_t : Int.floor t = (i : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      dsimp only [t]
      constructor <;> linarith
    have htoNat : (Int.floor t).toNat = i := by
      rw [hfl_t]
      exact Int.toNat_natCast i
    have hCurve : plCurve V t = (1 - α) • z3ToR3 p + α • z3ToR3 q := by
      unfold plCurve
      simp only [hV_ne, ↓reduceDIte]
      rw [hV_getElem, hV_getElem]
      simp only [hV_len]
      rw [hs_eq, htoNat, Nat.mod_eq_of_lt hi]
      have hsub : t - (i : ℝ) = α := by dsimp only [t]; ring
      rw [hsub]
    change projXY (plCurve V t) = _ ∧ projZ (plCurve V t) = _
    rw [hCurve]
    simp [projXY, projZ, z3ToR3, BraidClosure.mkR3]
  have hDeriv : ∀ (i : ℕ) (α : ℝ), i < N → 0 < α → α < 1 →
      let p := V_z3.getD i (0, 0, 0)
      let q := V_z3.getD ((i + 1) % N) (0, 0, 0)
      deriv (projXY ∘ plCurve V) ((i : ℝ) + α) =
        ((q.1 : ℝ) - (p.1 : ℝ), (q.2.1 : ℝ) - (p.2.1 : ℝ)) := by
    intro i α hi hα0 hα1 p q
    let t₀ : ℝ := (i : ℝ) + α
    let dx : ℝ := (q.1 : ℝ) - (p.1 : ℝ)
    let dy : ℝ := (q.2.1 : ℝ) - (p.2.1 : ℝ)
    let g : ℝ → ℝ × ℝ := fun x =>
      ((p.1 : ℝ) + (x - (i : ℝ)) * dx, (p.2.1 : ℝ) + (x - (i : ℝ)) * dy)
    have hg1 : HasDerivAt (fun x : ℝ => (p.1 : ℝ) + (x - (i : ℝ)) * dx) dx t₀ := by
      simpa [one_mul] using (((hasDerivAt_id t₀).sub_const (i : ℝ)).mul_const dx).const_add (p.1 : ℝ)
    have hg2 : HasDerivAt (fun x : ℝ => (p.2.1 : ℝ) + (x - (i : ℝ)) * dy) dy t₀ := by
      simpa [one_mul] using (((hasDerivAt_id t₀).sub_const (i : ℝ)).mul_const dy).const_add (p.2.1 : ℝ)
    have hg : HasDerivAt g (dx, dy) t₀ := hg1.prodMk hg2
    have hU : Set.Ioo (i : ℝ) ((i : ℝ) + 1) ∈ nhds t₀ :=
      Ioo_mem_nhds (by dsimp only [t₀]; linarith) (by dsimp only [t₀]; linarith)
    have hEv : (projXY ∘ plCurve V) =ᶠ[nhds t₀] g := by
      apply Filter.eventuallyEq_of_mem hU
      intro x hx
      have hx_eq : x = (i : ℝ) + (x - (i : ℝ)) := by ring
      dsimp only [Function.comp_apply, g, dx, dy]
      rw [hx_eq, (hEval i (x - (i : ℝ)) hi (by linarith [hx.1]) (by linarith [hx.2])).1]
      ext <;> dsimp only <;> ring
    exact (hg.congr_of_eventuallyEq hEv).deriv
  
  let tauBase : ℕ → ℝ := fun m =>
    let pr := passPairs.getD m (0, 0)
    let i := pr.1
    let j := pr.2
    let p₁ := V_z3.getD i (0, 0, 0)
    let p₂ := V_z3.getD ((i + 1) % N) (0, 0, 0)
    let q₁ := V_z3.getD j (0, 0, 0)
    let q₂ := V_z3.getD ((j + 1) % N) (0, 0, 0)
    let u := z2SubInt (p₂.1, p₂.2.1) (p₁.1, p₁.2.1)
    let v := z2SubInt (q₂.1, q₂.2.1) (q₁.1, q₁.2.1)
    let det := z2CrossInt u v
    let r := z2SubInt (q₁.1, q₁.2.1) (p₁.1, p₁.2.1)
    let ns := z2CrossInt r v
    (i : ℝ) + (ns : ℝ) / (det : ℝ)
  let τ : ℤ → ℝ := fun k =>
    let q : ℤ := (k - 1) / 110
    let r : ℕ := ((k - 1) % 110).toNat
    tauBase r + (q : ℝ) * (N : ℝ)
  have hPassMem : ∀ m : ℕ, m < 110 → passPairs.getD m (0, 0) ∈ passPairs := by
    intro m hm
    have hm' : m < passPairs.length := by omega
    have hEq : passPairs.getD m (0, 0) = passPairs[m]'hm' := by simp [List.getD, hm']
    rw [hEq]
    exact List.getElem_mem hm'
  have hAdjNoHit : ∀ (i : ℕ) (α β : ℝ), i < N → 0 ≤ α → α < 1 → 0 ≤ β →
      let a := V_z3.getD i (0, 0, 0)
      let b := V_z3.getD ((i + 1) % N) (0, 0, 0)
      let c := V_z3.getD (((i + 1) % N + 1) % N) (0, 0, 0)
      (1 - α) * (a.1 : ℝ) + α * (b.1 : ℝ) = (1 - β) * (b.1 : ℝ) + β * (c.1 : ℝ) →
      (1 - α) * (a.2.1 : ℝ) + α * (b.2.1 : ℝ) = (1 - β) * (b.2.1 : ℝ) + β * (c.2.1 : ℝ) →
      False := by
    intro i α β hi hα0 hα1 hβ0 a b c hx hy
    have hmod2 : ((i + 1) % N + 1) % N = (i + 2) % N := Nat.mod_add_mod (i + 1) N 1
    have hc_eq : c = V_z3.getD ((i + 2) % N) (0, 0, 0) := by dsimp only [c]; rw [hmod2]
    rw [hc_eq] at hx hy
    obtain ⟨hu_ne, hTurn⟩ := hTurns i hi
    let c' := V_z3.getD ((i + 2) % N) (0, 0, 0)
    let ux : ℝ := (b.1 : ℝ) - (a.1 : ℝ)
    let uy : ℝ := (b.2.1 : ℝ) - (a.2.1 : ℝ)
    let vx : ℝ := (c'.1 : ℝ) - (b.1 : ℝ)
    let vy : ℝ := (c'.2.1 : ℝ) - (b.2.1 : ℝ)
    have hux : (1 - α) * ux + β * vx = 0 := by dsimp only [ux, vx]; linarith
    have huy : (1 - α) * uy + β * vy = 0 := by dsimp only [uy, vy]; linarith
    have hu_sq : 0 < ux ^ 2 + uy ^ 2 := by
      by_cases hux0 : ux = 0
      · have huy0 : uy ≠ 0 := by
          intro huy0
          apply hu_ne
          ext
          · exact sub_eq_zero.mpr (Int.cast_injective (sub_eq_zero.mp hux0))
          · exact sub_eq_zero.mpr (Int.cast_injective (sub_eq_zero.mp huy0))
        have hpos : 0 < uy ^ 2 := sq_pos_of_ne_zero huy0
        linarith [sq_nonneg ux]
      · have hpos : 0 < ux ^ 2 := sq_pos_of_ne_zero hux0
        linarith [sq_nonneg uy]
    rcases hTurn with hCr | hDt
    · have hCrR : ux * vy - uy * vx ≠ 0 := by
        intro h0
        apply hCr
        apply Int.cast_injective (α := ℝ)
        push_cast [z2CrossInt, z2SubInt]
        exact h0
      have hId : (1 - α) * (ux * vy - uy * vx) = 0 := by
        linear_combination vy * hux - vx * huy
      have h1α : 1 - α ≠ 0 := by linarith
      exact hCrR ((mul_eq_zero.mp hId).resolve_left h1α)
    · have hDtR : 0 < ux * vx + uy * vy := by
        have h' : (0 : ℝ) < ((z2DotInt (z2SubInt (b.1, b.2.1) (a.1, a.2.1))
            (z2SubInt (c'.1, c'.2.1) (b.1, b.2.1)) : ℤ) : ℝ) := by exact_mod_cast hDt
        simpa [z2DotInt, z2SubInt, ux, uy, vx, vy] using h'
      have hId : (1 - α) * (ux ^ 2 + uy ^ 2) + β * (ux * vx + uy * vy) = 0 := by
        linear_combination ux * hux + uy * huy
      have hpos1 : 0 < (1 - α) * (ux ^ 2 + uy ^ 2) := mul_pos (by linarith) hu_sq
      have hnonneg2 : 0 ≤ β * (ux * vx + uy * vy) := mul_nonneg hβ0 (le_of_lt hDtR)
      linarith
  have hDoubleClass : ∀ (i₁ i₂ : ℕ) (α₁ α₂ : ℝ),
      i₁ < N → i₂ < N → 0 ≤ α₁ → α₁ < 1 → 0 ≤ α₂ → α₂ < 1 →
      let p₁ := V_z3.getD i₁ (0, 0, 0)
      let p₂ := V_z3.getD ((i₁ + 1) % N) (0, 0, 0)
      let q₁ := V_z3.getD i₂ (0, 0, 0)
      let q₂ := V_z3.getD ((i₂ + 1) % N) (0, 0, 0)
      (1 - α₁) * (p₁.1 : ℝ) + α₁ * (p₂.1 : ℝ) = (1 - α₂) * (q₁.1 : ℝ) + α₂ * (q₂.1 : ℝ) →
      (1 - α₁) * (p₁.2.1 : ℝ) + α₁ * (p₂.2.1 : ℝ) = (1 - α₂) * (q₁.2.1 : ℝ) + α₂ * (q₂.2.1 : ℝ) →
      (i₁ = i₂ ∧ α₁ = α₂) ∨
      (∃ m : ℕ, m < 110 ∧ passPairs.getD m (0, 0) = (i₁, i₂) ∧ 0 < α₁ ∧ (i₁ : ℝ) + α₁ = tauBase m) := by
    intro i₁ i₂ α₁ α₂ hi₁ hi₂ hα₁0 hα₁1 hα₂0 hα₂1 p₁ p₂ q₁ q₂ hx hy
    by_cases hij : i₁ = i₂
    · subst hij
      left
      refine ⟨rfl, ?_⟩
      dsimp only [p₁, p₂, q₁, q₂] at hx hy
      obtain ⟨hu_ne, _⟩ := hTurns i₁ hi₁
      let ux : ℝ := (p₂.1 : ℝ) - (p₁.1 : ℝ)
      let uy : ℝ := (p₂.2.1 : ℝ) - (p₁.2.1 : ℝ)
      have hdx : (α₁ - α₂) * ux = 0 := by dsimp only [ux]; linarith
      have hdy : (α₁ - α₂) * uy = 0 := by dsimp only [uy]; linarith
      by_contra hne
      have hd_ne : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
      have hux0 : ux = 0 := (mul_eq_zero.mp hdx).resolve_left hd_ne
      have huy0 : uy = 0 := (mul_eq_zero.mp hdy).resolve_left hd_ne
      apply hu_ne
      ext
      · exact sub_eq_zero.mpr (Int.cast_injective (sub_eq_zero.mp hux0))
      · exact sub_eq_zero.mpr (Int.cast_injective (sub_eq_zero.mp huy0))
    · by_cases hadj1 : (i₁ + 1) % N = i₂
      · exfalso
        subst hadj1
        exact hAdjNoHit i₁ α₁ α₂ hi₁ hα₁0 hα₁1 hα₂0 hx hy
      · by_cases hadj2 : (i₂ + 1) % N = i₁
        · exfalso
          subst hadj2
          exact hAdjNoHit i₂ α₂ α₁ hi₂ hα₂0 hα₂1 hα₁0 hx.symm hy.symm
        · right
          let mkEd := fun i : ℕ =>
            let p := V_z3.getD i (0, 0, 0)
            let q := V_z3.getD ((i + 1) % N) (0, 0, 0)
            let partner := (passPairs.find? (fun pr => pr.1 == i)).map Prod.snd
            (i, (p.1, p.2.1), (q.1, q.2.1), partner)
          have he₁_mem : mkEd i₁ ∈ (List.range N).map mkEd :=
            List.mem_map_of_mem (List.mem_range.mpr hi₁)
          have he₂_mem : mkEd i₂ ∈ (List.range N).map mkEd :=
            List.mem_map_of_mem (List.mem_range.mpr hi₂)
          have hPair := (List.all_eq_true.mp ((List.all_eq_true.mp hDisjAllBool) (mkEd i₁) he₁_mem))
            (mkEd i₂) he₂_mem
          dsimp only [mkEd] at hPair
          have hPartner : (passPairs.find? (fun pr => pr.1 == i₁)).map Prod.snd = some i₂ := by
            split_ifs at hPair with hCond
            · simp only [Bool.or_eq_true, beq_iff_eq] at hCond
              rcases hCond with ((h | h) | h) | h
              · exact absurd h hij
              · exact absurd h hadj1
              · exact absurd h hadj2
              · exact h
            · exfalso
              exact hSegDisjSound (p₁.1, p₁.2.1) (p₂.1, p₂.2.1) (q₁.1, q₁.2.1) (q₂.1, q₂.2.1)
                α₁ α₂ hPair hα₁0 (le_of_lt hα₁1) hα₂0 (le_of_lt hα₂1) hx hy
          obtain ⟨pr, hfind, hpr2⟩ := Option.map_eq_some_iff.mp hPartner
          have hpr_mem : pr ∈ passPairs := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          have hpr1 : pr.1 = i₁ := beq_iff_eq.mp hpred
          have hpr_eq : pr = (i₁, i₂) := Prod.ext hpr1 hpr2
          rw [hpr_eq] at hpr_mem
          obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hpr_mem
          have hm110 : m < 110 := by omega
          have hgetD_m : passPairs.getD m (0, 0) = (i₁, i₂) := by
            simp [List.getD, hm_lt, hm_eq]
          have hCr := hPassCramer (i₁, i₂) hpr_mem
          dsimp only at hCr
          let u := z2SubInt (p₂.1, p₂.2.1) (p₁.1, p₁.2.1)
          let v := z2SubInt (q₂.1, q₂.2.1) (q₁.1, q₁.2.1)
          let det := z2CrossInt u v
          let r := z2SubInt (q₁.1, q₁.2.1) (p₁.1, p₁.2.1)
          let ns := z2CrossInt r v
          have hnsR : (ns : ℝ) = α₁ * (det : ℝ) := by
            have hux : α₁ * ((p₂.1 : ℝ) - (p₁.1 : ℝ)) - α₂ * ((q₂.1 : ℝ) - (q₁.1 : ℝ)) =
                (q₁.1 : ℝ) - (p₁.1 : ℝ) := by linarith
            have huy : α₁ * ((p₂.2.1 : ℝ) - (p₁.2.1 : ℝ)) - α₂ * ((q₂.2.1 : ℝ) - (q₁.2.1 : ℝ)) =
                (q₁.2.1 : ℝ) - (p₁.2.1 : ℝ) := by linarith
            dsimp only [ns, det, u, v, r]
            push_cast [z2CrossInt, z2SubInt]
            rw [← hux, ← huy]
            ring
          have hdet_ne : (det : ℝ) ≠ 0 := by
            rcases hCr with ⟨hpos, _⟩ | ⟨hneg, _⟩
            · exact ne_of_gt (by dsimp only [det]; exact_mod_cast hpos)
            · exact ne_of_lt (by dsimp only [det]; exact_mod_cast hneg)
          have hα₁_eq : α₁ = (ns : ℝ) / (det : ℝ) := by
            rw [hnsR, mul_div_cancel_right₀ α₁ hdet_ne]
          have hα₁_pos : 0 < α₁ := by
            rw [hα₁_eq]
            rcases hCr with ⟨hpos, hns_pos, _⟩ | ⟨hneg, _, hns_neg, _⟩
            · have hdR : (0 : ℝ) < (det : ℝ) := by dsimp only [det]; exact_mod_cast hpos
              have hnR : (0 : ℝ) < (ns : ℝ) := by dsimp only [ns]; exact_mod_cast hns_pos
              exact div_pos hnR hdR
            · have hdR : (det : ℝ) < 0 := by dsimp only [det]; exact_mod_cast hneg
              have hnR : (ns : ℝ) < 0 := by dsimp only [ns]; exact_mod_cast hns_neg
              exact div_pos_of_neg_of_neg hnR hdR
          refine ⟨m, hm110, hgetD_m, hα₁_pos, ?_⟩
          dsimp only [tauBase]
          rw [hgetD_m, hα₁_eq]
  clear hDisjAllBool
  
  have hPInj : ∀ m₁ m₂ : ℕ, m₁ < 110 → m₂ < 110 →
      (passPairs.getD m₁ (0, 0)).1 = (passPairs.getD m₂ (0, 0)).1 → m₁ = m₂ := by
    have hSM : StrictMono (fun x : Fin 110 => (passPairs.getD x.val (0, 0)).1) :=
      Fin.strictMono_iff_lt_succ.mpr (fun x => hPMonoStep x.val x.isLt)
    intro m₁ m₂ hm₁ hm₂ heq
    exact congrArg Fin.val (hSM.injective (a₁ := ⟨m₁, hm₁⟩) (a₂ := ⟨m₂, hm₂⟩) heq)
  have hTauBaseBounds : ∀ m : ℕ, m < 110 →
      let i := (passPairs.getD m (0, 0)).1
      i < N ∧ (i : ℝ) < tauBase m ∧ tauBase m < (i : ℝ) + 1 := by
    intro m hm i
    have hmem := hPassMem m hm
    have hiN : i < N := (hPBounds _ hmem).1
    have hCr := hPassCramer _ hmem
    dsimp only [tauBase]
    let pr := passPairs.getD m (0, 0)
    let p₁ := V_z3.getD pr.1 (0, 0, 0)
    let p₂ := V_z3.getD ((pr.1 + 1) % N) (0, 0, 0)
    let q₁ := V_z3.getD pr.2 (0, 0, 0)
    let q₂ := V_z3.getD ((pr.2 + 1) % N) (0, 0, 0)
    let u := z2SubInt (p₂.1, p₂.2.1) (p₁.1, p₁.2.1)
    let v := z2SubInt (q₂.1, q₂.2.1) (q₁.1, q₁.2.1)
    let det := z2CrossInt u v
    let r := z2SubInt (q₁.1, q₁.2.1) (p₁.1, p₁.2.1)
    let ns := z2CrossInt r v
    change i < N ∧ (i : ℝ) < (i : ℝ) + (ns : ℝ) / (det : ℝ) ∧
      (i : ℝ) + (ns : ℝ) / (det : ℝ) < (i : ℝ) + 1
    refine ⟨hiN, ?_, ?_⟩
    · rcases hCr with ⟨hd, hns0, _⟩ | ⟨hd, _, hns0, _⟩
      · have hdR : (0 : ℝ) < (det : ℝ) := by exact_mod_cast hd
        have hnR : (0 : ℝ) < (ns : ℝ) := by exact_mod_cast hns0
        linarith [div_pos hnR hdR]
      · have hdR : (det : ℝ) < 0 := by exact_mod_cast hd
        have hnR : (ns : ℝ) < 0 := by exact_mod_cast hns0
        linarith [div_pos_of_neg_of_neg hnR hdR]
    · rcases hCr with ⟨hd, _, hns1, _⟩ | ⟨hd, hns1, _⟩
      · have hdR : (0 : ℝ) < (det : ℝ) := by exact_mod_cast hd
        have hnR : (ns : ℝ) < (det : ℝ) := by exact_mod_cast hns1
        linarith [(div_lt_one hdR).mpr hnR]
      · have hdR : (det : ℝ) < 0 := by exact_mod_cast hd
        have hnR : (det : ℝ) < (ns : ℝ) := by exact_mod_cast hns1
        have h1 : (ns : ℝ) / (det : ℝ) < 1 := by
          rw [div_lt_iff_of_neg hdR, one_mul]
          exact hnR
        linarith
  have hTauPer : ∀ (k m : ℤ), τ (k + 110 * m) = τ k + (m : ℝ) * (N : ℝ) := by
    intro k m
    dsimp only [τ]
    have hq_eq : (k + 110 * m - 1) / 110 = (k - 1) / 110 + m := by omega
    have hr_eq : (k + 110 * m - 1) % 110 = (k - 1) % 110 := by omega
    rw [hq_eq, hr_eq]
    push_cast
    ring
  have hTauLookup : ∀ (q : ℤ) (m : ℕ), m < 110 →
      tauBase m + (q : ℝ) * (N : ℝ) = τ (110 * q + (m : ℤ) + 1) := by
    intro q m hm
    dsimp only [τ]
    have hq_eq : (110 * q + (m : ℤ) + 1 - 1) / 110 = q := by omega
    have hr_eq : ((110 * q + (m : ℤ) + 1 - 1) % 110).toNat = m := by omega
    rw [hq_eq, hr_eq]
  have hTauBaseAt : ∀ a : ℕ, 1 ≤ a → a ≤ 110 → τ (a : ℤ) = tauBase (a - 1) := by
    intro a ha1 ha110
    have h := (hTauLookup 0 (a - 1) (by omega)).symm
    have ha_eq : (110 * (0 : ℤ) + ((a - 1 : ℕ) : ℤ) + 1) = (a : ℤ) := by omega
    rw [ha_eq] at h
    simpa using h
  have hTauMono : StrictMono τ := by
    apply strictMono_int_of_lt_succ
    intro k
    dsimp only [τ]
    let q : ℤ := (k - 1) / 110
    let rem : ℤ := (k - 1) % 110
    have hrem0 : 0 ≤ rem := by dsimp only [rem]; omega
    have hrem110 : rem < 110 := by dsimp only [rem]; omega
    by_cases h109 : rem < 109
    · have hq_next : (k + 1 - 1) / 110 = q := by dsimp only [q, rem] at *; omega
      have hr_next : ((k + 1 - 1) % 110).toNat = rem.toNat + 1 := by dsimp only [rem] at *; omega
      rw [hq_next, hr_next]
      have hr_lt : rem.toNat < 109 := by omega
      have hStepNat := hPMonoStep rem.toNat hr_lt
      have hStepR : ((passPairs.getD rem.toNat (0, 0)).1 : ℝ) + 1 ≤
          ((passPairs.getD (rem.toNat + 1) (0, 0)).1 : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hStepNat)
      have hb1 := (hTauBaseBounds rem.toNat (by omega)).2.2
      have hb2 := (hTauBaseBounds (rem.toNat + 1) (by omega)).2.1
      linarith
    · have hq_next : (k + 1 - 1) / 110 = q + 1 := by dsimp only [q, rem] at *; omega
      have hr_next : ((k + 1 - 1) % 110).toNat = 0 := by dsimp only [rem] at *; omega
      have hr_cur : rem.toNat = 109 := by omega
      change tauBase rem.toNat + (q : ℝ) * (N : ℝ) <
        tauBase ((k + 1 - 1) % 110).toNat + (((k + 1 - 1) / 110 : ℤ) : ℝ) * (N : ℝ)
      rw [hr_cur, hq_next, hr_next]
      have hi109_le : ((passPairs.getD 109 (0, 0)).1 : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hP109)
      have hi0_pos : (1 : ℝ) ≤ ((passPairs.getD 0 (0, 0)).1 : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hP0)
      have hb109 := (hTauBaseBounds 109 (by omega)).2.2
      have hb0 := (hTauBaseBounds 0 (by omega)).2.1
      push_cast
      linarith
  have hTauNonInt : ∀ k j : ℤ, τ k ≠ (j : ℝ) := by
    intro k j hEq
    dsimp only [τ] at hEq
    let q : ℤ := (k - 1) / 110
    let r : ℕ := ((k - 1) % 110).toNat
    have hr110 : r < 110 := by dsimp only [r]; omega
    obtain ⟨_, hlo, hhi⟩ := hTauBaseBounds r hr110
    let i_r : ℕ := (passPairs.getD r (0, 0)).1
    let M : ℤ := (i_r : ℤ) + q * (N : ℤ)
    have hM_lo : (M : ℝ) < (j : ℝ) := by
      dsimp only [M]
      push_cast
      linarith
    have hM_hi : (j : ℝ) < ((M + 1 : ℤ) : ℝ) := by
      dsimp only [M]
      push_cast
      linarith
    have hZ_lo : M < j := Int.cast_lt.mp hM_lo
    have hZ_hi : j < M + 1 := Int.cast_lt.mp hM_hi
    omega
  
  have hMaster2D : ∀ s t : ℝ,
      projXY (plCurve V s) = projXY (plCurve V t) →
      (∃ d : ℤ, s - t = (d : ℝ) * (N : ℝ)) ∨ (∃ ℓ : ℤ, s = τ ℓ) := by
    intro s t hxy
    obtain ⟨q₁, i₁, α₁, hi₁, hα₁0, hα₁1, rfl⟩ := hDecomp s
    obtain ⟨q₂, i₂, α₂, hi₂, hα₂0, hα₂1, rfl⟩ := hDecomp t
    rw [hPer ((i₁ : ℝ) + α₁) q₁, hPer ((i₂ : ℝ) + α₂) q₂] at hxy
    rw [(hEval i₁ α₁ hi₁ hα₁0 hα₁1).1, (hEval i₂ α₂ hi₂ hα₂0 hα₂1).1] at hxy
    have hx : _ = _ := congrArg Prod.fst hxy
    have hy : _ = _ := congrArg Prod.snd hxy
    dsimp only at hx hy
    rcases hDoubleClass i₁ i₂ α₁ α₂ hi₁ hi₂ hα₁0 hα₁1 hα₂0 hα₂1 hx hy with
      ⟨rfl, rfl⟩ | ⟨m, hm110, _, _, htb⟩
    · left
      refine ⟨q₁ - q₂, ?_⟩
      push_cast
      ring
    · right
      refine ⟨110 * q₁ + (m : ℤ) + 1, ?_⟩
      rw [htb, hTauLookup q₁ m hm110]
  have hNotRangeTau : ∀ (j ℓ : ℤ) (s : ℝ), s ∈ Set.Ioo (τ j) (τ (j + 1)) → s ≠ τ ℓ := by
    intro j ℓ s hs hEq
    rw [hEq] at hs
    have h1 : j < ℓ := by
      by_contra hle
      exact not_lt_of_ge (hTauMono.monotone (not_lt.mp hle)) hs.1
    have h2 : ℓ < j + 1 := by
      by_contra hge
      exact not_lt_of_ge (hTauMono.monotone (not_lt.mp hge)) hs.2
    omega
  
  have hProj : ProjectsPolygonalWith P.vertices piccirilloDiagram τ := by
    rw [hVerts]
    change ProjectsPolygonalWith V piccirilloDiagram τ
    refine ⟨by rw [hV_len]; exact hN3, hSingle, ?_, ?_, hTauMono, ?_, hTauNonInt, ?_, ?_, ?_⟩
    · 
      intro k
      have hkN : k.val < N := by rw [← hV_len]; exact k.isLt
      rw [hV_getElem, hV_getElem]
      simp only [hV_len]
      intro hEqXY
      obtain ⟨hu_ne, _⟩ := hTurns k.val hkN
      apply hu_ne
      have hx : ((V_z3.getD ((k.val + 1) % N) (0, 0, 0)).1 : ℝ) =
          ((V_z3.getD k.val (0, 0, 0)).1 : ℝ) := by
        simpa [projXY, z3ToR3, BraidClosure.mkR3] using congrArg Prod.fst hEqXY
      have hy : ((V_z3.getD ((k.val + 1) % N) (0, 0, 0)).2.1 : ℝ) =
          ((V_z3.getD k.val (0, 0, 0)).2.1 : ℝ) := by
        simpa [projXY, z3ToR3, BraidClosure.mkR3] using congrArg Prod.snd hEqXY
      ext
      · dsimp only [z2SubInt]
        exact sub_eq_zero.mpr (Int.cast_injective hx)
      · dsimp only [z2SubInt]
        exact sub_eq_zero.mpr (Int.cast_injective hy)
    · 
      intro j t hxy
      rcases hMaster2D (j : ℝ) t hxy with ⟨d, hd⟩ | ⟨ℓ, hℓ⟩
      · exact ⟨d, by rw [hV_len]; exact hd⟩
      · exact absurd hℓ.symm (hTauNonInt ℓ j)
    · 
      intro k
      have hPicLen : piccirilloDiagram.length = 55 := rfl
      rw [hPicLen, hV_len]
      simpa using hTauPer k 1
    · 
      intro j k s hs t ht hxy
      rcases hMaster2D s t hxy with ⟨d, hd⟩ | ⟨ℓ, hℓ⟩
      · exact ⟨d, by rw [hV_len]; exact hd⟩
      · exact absurd hℓ (hNotRangeTau j ℓ s hs)
    · 
      intro j k s hs hxy
      rcases hMaster2D s (τ k) hxy with ⟨d, hd⟩ | ⟨ℓ, hℓ⟩
      · have hs_eq : s = τ (k + 110 * d) := by
          rw [hTauPer k d]
          linarith
        exact hNotRangeTau j (k + 110 * d) s hs hs_eq
      · exact hNotRangeTau j ℓ s hs hℓ
    · 
      intro r
      let c := piccirilloDiagram[r.val]'r.isLt
      have hc_getD : piccirilloDiagram.getD r.val (0, 0, 0, 0, false) = c := by
        simp [List.getD, r.isLt, c]
      have hDiag_r := (List.all_eq_true.mp hDiagAllBool) r.val (List.mem_range.mpr r.isLt)
      rw [hc_getD] at hDiag_r
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hDiag_r
      rcases hDiag_r with ⟨hu1, hu110, ho1, ho110, hu_ne_o, hDistInner,
        hpr_u2, hpr_o2, hZ_int, hSignBool⟩
      let u_in := c.1
      let o_in := crossingOverIn c
      let pr_u := passPairs.getD (u_in - 1) (0, 0)
      let pr_o := passPairs.getD (o_in - 1) (0, 0)
      let i_u := pr_u.1
      let i_o := pr_o.1
      have hpr_u_eq : pr_u = (i_u, i_o) := Prod.ext rfl hpr_u2
      have hpr_o_eq : pr_o = (i_o, i_u) := Prod.ext rfl hpr_o2
      let p₁ := V_z3.getD i_u (0, 0, 0)
      let p₂ := V_z3.getD ((i_u + 1) % N) (0, 0, 0)
      let q₁ := V_z3.getD i_o (0, 0, 0)
      let q₂ := V_z3.getD ((i_o + 1) % N) (0, 0, 0)
      let u_vec := z2SubInt (p₂.1, p₂.2.1) (p₁.1, p₁.2.1)
      let v_vec := z2SubInt (q₂.1, q₂.2.1) (q₁.1, q₁.2.1)
      let det_u := z2CrossInt u_vec v_vec
      let r_vec := z2SubInt (q₁.1, q₁.2.1) (p₁.1, p₁.2.1)
      let ns_u := z2CrossInt r_vec v_vec
      let nt_u := z2CrossInt r_vec u_vec
      let α_u : ℝ := (ns_u : ℝ) / (det_u : ℝ)
      let u_o_vec := z2SubInt (q₂.1, q₂.2.1) (q₁.1, q₁.2.1)
      let v_o_vec := z2SubInt (p₂.1, p₂.2.1) (p₁.1, p₁.2.1)
      let det_o := z2CrossInt u_o_vec v_o_vec
      let r_o_vec := z2SubInt (p₁.1, p₁.2.1) (q₁.1, q₁.2.1)
      let ns_o := z2CrossInt r_o_vec v_o_vec
      let α_o : ℝ := (ns_o : ℝ) / (det_o : ℝ)
      have hTau_u : τ (u_in : ℤ) = (i_u : ℝ) + α_u := by
        rw [hTauBaseAt u_in hu1 hu110]
        dsimp only [tauBase, pr_u, i_u, i_o, p₁, p₂, q₁, q₂, u_vec, v_vec, det_u, r_vec, ns_u, α_u]
        rw [hpr_u2]
      have hTau_o : τ (o_in : ℤ) = (i_o : ℝ) + α_o := by
        rw [hTauBaseAt o_in ho1 ho110]
        dsimp only [tauBase, pr_o, i_u, i_o, p₁, p₂, q₁, q₂, u_o_vec, v_o_vec, det_o, r_o_vec, ns_o, α_o]
        rw [hpr_o2]
      obtain ⟨hi_uN, hbu_lo, hbu_hi⟩ := hTauBaseBounds (u_in - 1) (by omega)
      obtain ⟨hi_oN, hbo_lo, hbo_hi⟩ := hTauBaseBounds (o_in - 1) (by omega)
      have hα_u0 : 0 < α_u := by
        have hEq := hTauBaseAt u_in hu1 hu110
        linarith [hTau_u]
      have hα_u1 : α_u < 1 := by
        have hEq := hTauBaseAt u_in hu1 hu110
        linarith [hTau_u]
      have hα_o0 : 0 < α_o := by
        have hEq := hTauBaseAt o_in ho1 ho110
        linarith [hTau_o]
      have hα_o1 : α_o < 1 := by
        have hEq := hTauBaseAt o_in ho1 ho110
        linarith [hTau_o]
      have hCr_u := hPassCramer pr_u (hPassMem (u_in - 1) (by omega))
      have hdet_u_neZ : det_u ≠ 0 := by
        dsimp only at hCr_u
        rw [hpr_u2] at hCr_u
        rcases hCr_u with ⟨hd, _⟩ | ⟨hd, _⟩
        · exact ne_of_gt hd
        · exact ne_of_lt hd
      have hdet_u_ne : (det_u : ℝ) ≠ 0 := by exact_mod_cast hdet_u_neZ
      have hdet_o_eq : det_o = -det_u := by
        dsimp only [det_o, det_u, u_o_vec, v_o_vec, u_vec, v_vec, z2CrossInt, z2SubInt]
        ring
      have hns_o_eq : ns_o = -nt_u := by
        dsimp only [ns_o, nt_u, r_o_vec, v_o_vec, r_vec, u_vec, z2CrossInt, z2SubInt]
        ring
      have hαu_mul : α_u * (det_u : ℝ) = (ns_u : ℝ) := div_mul_cancel₀ (ns_u : ℝ) hdet_u_ne
      have hαo_mul : α_o * (det_u : ℝ) = (nt_u : ℝ) := by
        have hdet_o_ne : (det_o : ℝ) ≠ 0 := by rw [hdet_o_eq]; push_cast; exact neg_ne_zero.mpr hdet_u_ne
        have h1 : α_o * (det_o : ℝ) = (ns_o : ℝ) := div_mul_cancel₀ (ns_o : ℝ) hdet_o_ne
        rw [hdet_o_eq, hns_o_eq] at h1
        push_cast at h1
        linarith
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · 
        change projXY (plCurve V (τ (u_in : ℤ))) = projXY (plCurve V (τ (o_in : ℤ)))
        rw [hTau_u, hTau_o,
          (hEval i_u α_u hi_uN (le_of_lt hα_u0) hα_u1).1,
          (hEval i_o α_o hi_oN (le_of_lt hα_o0) hα_o1).1]
        ext
        · dsimp only
          apply mul_right_cancel₀ hdet_u_ne
          have hId : (((1 - α_u) * (p₁.1 : ℝ) + α_u * (p₂.1 : ℝ)) -
              ((1 - α_o) * (q₁.1 : ℝ) + α_o * (q₂.1 : ℝ))) * (det_u : ℝ) =
              ((p₁.1 : ℝ) - (q₁.1 : ℝ)) * (det_u : ℝ) +
              (α_u * (det_u : ℝ)) * ((p₂.1 : ℝ) - (p₁.1 : ℝ)) -
              (α_o * (det_u : ℝ)) * ((q₂.1 : ℝ) - (q₁.1 : ℝ)) := by ring
          have hZero : ((p₁.1 : ℝ) - (q₁.1 : ℝ)) * (det_u : ℝ) +
              (ns_u : ℝ) * ((p₂.1 : ℝ) - (p₁.1 : ℝ)) -
              (nt_u : ℝ) * ((q₂.1 : ℝ) - (q₁.1 : ℝ)) = 0 := by
            dsimp only [det_u, ns_u, nt_u, u_vec, v_vec, r_vec]
            push_cast [z2CrossInt, z2SubInt]
            ring
          rw [hαu_mul, hαo_mul] at hId
          linarith
        · dsimp only
          apply mul_right_cancel₀ hdet_u_ne
          have hId : (((1 - α_u) * (p₁.2.1 : ℝ) + α_u * (p₂.2.1 : ℝ)) -
              ((1 - α_o) * (q₁.2.1 : ℝ) + α_o * (q₂.2.1 : ℝ))) * (det_u : ℝ) =
              ((p₁.2.1 : ℝ) - (q₁.2.1 : ℝ)) * (det_u : ℝ) +
              (α_u * (det_u : ℝ)) * ((p₂.2.1 : ℝ) - (p₁.2.1 : ℝ)) -
              (α_o * (det_u : ℝ)) * ((q₂.2.1 : ℝ) - (q₁.2.1 : ℝ)) := by ring
          have hZero : ((p₁.2.1 : ℝ) - (q₁.2.1 : ℝ)) * (det_u : ℝ) +
              (ns_u : ℝ) * ((p₂.2.1 : ℝ) - (p₁.2.1 : ℝ)) -
              (nt_u : ℝ) * ((q₂.2.1 : ℝ) - (q₁.2.1 : ℝ)) = 0 := by
            dsimp only [det_u, ns_u, nt_u, u_vec, v_vec, r_vec]
            push_cast [z2CrossInt, z2SubInt]
            ring
          rw [hαu_mul, hαo_mul] at hId
          linarith
      · 
        change projZ (plCurve V (τ (u_in : ℤ))) < projZ (plCurve V (τ (o_in : ℤ)))
        rw [hTau_u, hTau_o,
          (hEval i_u α_u hi_uN (le_of_lt hα_u0) hα_u1).2,
          (hEval i_o α_o hi_oN (le_of_lt hα_o0) hα_o1).2]
        let sgn : ℤ := if 0 < det_u then 1 else -1
        have hsgn_pos : 0 < (sgn : ℝ) * (det_u : ℝ) := by
          dsimp only [sgn]
          split_ifs with hd
          · have hdR : (0 : ℝ) < (det_u : ℝ) := by exact_mod_cast hd
            push_cast
            linarith
          · have hd_neg : det_u < 0 := lt_of_le_of_ne (not_lt.mp hd) hdet_u_neZ
            have hdR : (det_u : ℝ) < 0 := by exact_mod_cast hd_neg
            push_cast
            linarith
        have hZ_real : ((sgn : ℝ) * ((p₁.2.2 : ℝ) * (det_u : ℝ) + (ns_u : ℝ) * ((p₂.2.2 : ℝ) - (p₁.2.2 : ℝ)))) <
            ((sgn : ℝ) * ((q₁.2.2 : ℝ) * (det_u : ℝ) + (nt_u : ℝ) * ((q₂.2.2 : ℝ) - (q₁.2.2 : ℝ)))) := by
          dsimp only [sgn, p₁, p₂, q₁, q₂, det_u, ns_u, nt_u, u_vec, v_vec, r_vec, i_u, i_o, pr_u, pr_o, u_in, o_in]
          exact_mod_cast hZ_int
        have hZu_eq : ((1 - α_u) * (p₁.2.2 : ℝ) + α_u * (p₂.2.2 : ℝ)) * (det_u : ℝ) =
            (p₁.2.2 : ℝ) * (det_u : ℝ) + (ns_u : ℝ) * ((p₂.2.2 : ℝ) - (p₁.2.2 : ℝ)) := by
          calc ((1 - α_u) * (p₁.2.2 : ℝ) + α_u * (p₂.2.2 : ℝ)) * (det_u : ℝ)
              = (p₁.2.2 : ℝ) * (det_u : ℝ) + (α_u * (det_u : ℝ)) * ((p₂.2.2 : ℝ) - (p₁.2.2 : ℝ)) := by ring
            _ = _ := by rw [hαu_mul]
        have hZo_eq : ((1 - α_o) * (q₁.2.2 : ℝ) + α_o * (q₂.2.2 : ℝ)) * (det_u : ℝ) =
            (q₁.2.2 : ℝ) * (det_u : ℝ) + (nt_u : ℝ) * ((q₂.2.2 : ℝ) - (q₁.2.2 : ℝ)) := by
          calc ((1 - α_o) * (q₁.2.2 : ℝ) + α_o * (q₂.2.2 : ℝ)) * (det_u : ℝ)
              = (q₁.2.2 : ℝ) * (det_u : ℝ) + (α_o * (det_u : ℝ)) * ((q₂.2.2 : ℝ) - (q₁.2.2 : ℝ)) := by ring
            _ = _ := by rw [hαo_mul]
        have hProdPos : 0 < (((1 - α_o) * (q₁.2.2 : ℝ) + α_o * (q₂.2.2 : ℝ)) -
            ((1 - α_u) * (p₁.2.2 : ℝ) + α_u * (p₂.2.2 : ℝ))) * ((sgn : ℝ) * (det_u : ℝ)) := by
          calc (((1 - α_o) * (q₁.2.2 : ℝ) + α_o * (q₂.2.2 : ℝ)) -
              ((1 - α_u) * (p₁.2.2 : ℝ) + α_u * (p₂.2.2 : ℝ))) * ((sgn : ℝ) * (det_u : ℝ))
              = (sgn : ℝ) * (((1 - α_o) * (q₁.2.2 : ℝ) + α_o * (q₂.2.2 : ℝ)) * (det_u : ℝ)) -
                (sgn : ℝ) * (((1 - α_u) * (p₁.2.2 : ℝ) + α_u * (p₂.2.2 : ℝ)) * (det_u : ℝ)) := by ring
            _ = _ := by rw [hZo_eq, hZu_eq]
            _ > 0 := by linarith [hZ_real]
        by_contra hle
        have hnonpos : (((1 - α_o) * (q₁.2.2 : ℝ) + α_o * (q₂.2.2 : ℝ)) -
            ((1 - α_u) * (p₁.2.2 : ℝ) + α_u * (p₂.2.2 : ℝ))) * ((sgn : ℝ) * (det_u : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hsgn_pos)
        linarith
      · 
        intro r' hr'_ne hEqXY
        let c' := piccirilloDiagram[r'.val]'r'.isLt
        have hc'_getD : piccirilloDiagram.getD r'.val (0, 0, 0, 0, false) = c' := by
          simp [List.getD, r'.isLt, c']
        have hDiag_r' := (List.all_eq_true.mp hDiagAllBool) r'.val (List.mem_range.mpr r'.isLt)
        rw [hc'_getD] at hDiag_r'
        simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hDiag_r'
        rcases hDiag_r' with ⟨hu'1, hu'110, _, _, _, hDistOuter, _⟩
        have hr_ne_val : r.val ≠ r'.val := fun hv => hr'_ne (Fin.ext hv.symm)
        have hDistPair := (List.all_eq_true.mp hDistOuter) r.val (List.mem_range.mpr r.isLt)
        simp only [hr_ne_val, ↓reduceIte, hc_getD, decide_eq_true_eq] at hDistPair
        obtain ⟨hu'_ne_u, hu'_ne_o⟩ := hDistPair
        let u'_in := c'.1
        let i_u' := (passPairs.getD (u'_in - 1) (0, 0)).1
        obtain ⟨hi_u'N, hbu'_lo, hbu'_hi⟩ := hTauBaseBounds (u'_in - 1) (by omega)
        let α_u' : ℝ := tauBase (u'_in - 1) - (i_u' : ℝ)
        have hα_u'0 : 0 ≤ α_u' := by dsimp only [α_u']; linarith
        have hα_u'1 : α_u' < 1 := by dsimp only [α_u']; linarith
        have hTau_u' : τ (u'_in : ℤ) = (i_u' : ℝ) + α_u' := by
          rw [hTauBaseAt u'_in hu'1 hu'110]
          dsimp only [α_u']
          ring
        change projXY (plCurve V (τ (u_in : ℤ))) = projXY (plCurve V (τ (u'_in : ℤ))) at hEqXY
        rw [hTau_u, hTau_u',
          (hEval i_u α_u hi_uN (le_of_lt hα_u0) hα_u1).1,
          (hEval i_u' α_u' hi_u'N hα_u'0 hα_u'1).1] at hEqXY
        have hx' : _ = _ := congrArg Prod.fst hEqXY
        have hy' : _ = _ := congrArg Prod.snd hEqXY
        dsimp only at hx' hy'
        rcases hDoubleClass i_u i_u' α_u α_u' hi_uN hi_u'N (le_of_lt hα_u0) hα_u1 hα_u'0 hα_u'1 hx' hy' with
          ⟨hi_eq, _⟩ | ⟨m, hm110, hm_getD, _, _⟩
        · have hidx_eq := hPInj (u_in - 1) (u'_in - 1) (by omega) (by omega) hi_eq
          exact hu'_ne_u (by omega)
        · have hm_fst : (passPairs.getD m (0, 0)).1 = (passPairs.getD (u_in - 1) (0, 0)).1 := by
            rw [hm_getD]
          have hm_eq : m = u_in - 1 := hPInj m (u_in - 1) hm110 (by omega) hm_fst
          rw [hm_eq] at hm_getD
          have hi_u'_eq_io : i_u' = i_o := by
            have := congrArg Prod.snd (hm_getD.symm.trans hpr_u_eq)
            exact this
          have hidx_o := hPInj (u'_in - 1) (o_in - 1) (by omega) (by omega) hi_u'_eq_io
          exact hu'_ne_o (by omega)
      · 
        change if crossingIsPos c then
            0 < (deriv (projXY ∘ plCurve V) (τ (o_in : ℤ))).1 * (deriv (projXY ∘ plCurve V) (τ (u_in : ℤ))).2 -
                (deriv (projXY ∘ plCurve V) (τ (o_in : ℤ))).2 * (deriv (projXY ∘ plCurve V) (τ (u_in : ℤ))).1
          else
            (deriv (projXY ∘ plCurve V) (τ (o_in : ℤ))).1 * (deriv (projXY ∘ plCurve V) (τ (u_in : ℤ))).2 -
                (deriv (projXY ∘ plCurve V) (τ (o_in : ℤ))).2 * (deriv (projXY ∘ plCurve V) (τ (u_in : ℤ))).1 < 0
        rw [hTau_u, hTau_o,
          hDeriv i_u α_u hi_uN hα_u0 hα_u1,
          hDeriv i_o α_o hi_oN hα_o0 hα_o1]
        have hDetEq : (((q₂.1 : ℝ) - (q₁.1 : ℝ)) * ((p₂.2.1 : ℝ) - (p₁.2.1 : ℝ)) -
            ((q₂.2.1 : ℝ) - (q₁.2.1 : ℝ)) * ((p₂.1 : ℝ) - (p₁.1 : ℝ))) = -(det_u : ℝ) := by
          dsimp only [det_u, u_vec, v_vec]
          push_cast [z2CrossInt, z2SubInt]
          ring
        dsimp only
        rw [hDetEq]
        cases hPos : crossingIsPos c
        · rw [hPos] at hSignBool
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hSignBool ⊢
          have hZ : -det_u < 0 := hSignBool
          dsimp only [det_u]
          exact_mod_cast hZ
        · rw [hPos] at hSignBool
          simp only [↓reduceIte, decide_eq_true_eq] at hSignBool ⊢
          have hZ : 0 < -det_u := hSignBool
          dsimp only [det_u]
          exact_mod_cast hZ
  clear hDiagAllBool
  
  let v_bot := V_z3.getD k₀ (0, 0, 0)
  let v_top := V_z3.getD (k₀ + 1) (0, 0, 0)
  let y_mid : ℝ := ((v_bot.2.1 : ℝ) + (v_top.2.1 : ℝ)) / 2
  let η₀ : ℝ := ((v_top.2.1 : ℝ) - (v_bot.2.1 : ℝ)) / 4
  have hTau1_pos : 0 < τ 1 := by
    change 0 < τ ((1 : ℕ) : ℤ)
    rw [hTauBaseAt 1 (by omega) (by omega)]
    have hb0 := (hTauBaseBounds 0 (by omega)).2.1
    have hi0 : (1 : ℝ) ≤ ((passPairs.getD 0 (0, 0)).1 : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hP0)
    linarith
  have hTau110_lt : τ 110 < (P.vertices.length : ℝ) := by
    rw [hVerts, hV_len]
    change τ ((110 : ℕ) : ℤ) < (N : ℝ)
    rw [hTauBaseAt 110 (by omega) (by omega)]
    have hb109 := (hTauBaseBounds 109 (by omega)).2.2
    have hi109 : ((passPairs.getD 109 (0, 0)).1 : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hP109)
    linarith
  have hTau72_lt : τ 72 < (k₀ : ℝ) := by
    change τ ((72 : ℕ) : ℤ) < (k₀ : ℝ)
    rw [hTauBaseAt 72 (by omega) (by omega)]
    have hb71 := (hTauBaseBounds 71 (by omega)).2.2
    have hi71 : ((passPairs.getD 71 (0, 0)).1 : ℝ) + 1 ≤ (k₀ : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hk0_lo)
    linarith
  have hTau73_gt : (k₀ : ℝ) + 1 < τ 73 := by
    change (k₀ : ℝ) + 1 < τ ((73 : ℕ) : ℤ)
    rw [hTauBaseAt 73 (by omega) (by omega)]
    have hb72 := (hTauBaseBounds 72 (by omega)).2.1
    have hi72 : (k₀ : ℝ) + 1 ≤ ((passPairs.getD 72 (0, 0)).1 : ℝ) := by
      exact_mod_cast hk0_hi
    linarith
  have hy_ltR : (v_bot.2.1 : ℝ) < (v_top.2.1 : ℝ) := by exact_mod_cast hy_lt
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith
  have hp_bot_eval : projXY (plCurve P.vertices (k₀ : ℝ)) = ((v_bot.1 : ℝ), (v_bot.2.1 : ℝ)) := by
    rw [hVerts]
    have h0 := (hEval k₀ 0 (by omega) (le_refl 0) zero_lt_one).1
    simpa [v_bot] using h0
  have hp_top_eval : projXY (plCurve P.vertices ((k₀ : ℝ) + 1)) = ((v_top.1 : ℝ), (v_top.2.1 : ℝ)) := by
    rw [hVerts]
    have hcast : (k₀ : ℝ) + 1 = ((k₀ + 1 : ℕ) : ℝ) + 0 := by push_cast; ring
    rw [hcast]
    have h0 := (hEval (k₀ + 1) 0 hk0_lt (le_refl 0) zero_lt_one).1
    simpa [v_top] using h0
  refine ⟨hSimp, τ, k₀, y_mid, η₀, hProj, hTau1_pos, hTau110_lt, hTau72_lt, hTau73_gt, hη₀_pos, ?_⟩
  dsimp only
  rw [hp_bot_eval, hp_top_eval]
  refine ⟨by dsimp only [y_mid, η₀]; linarith, by dsimp only [y_mid, η₀]; linarith, ?_⟩
  intro α₀ hα₀ hq_strip x hx_gt hmem_img
  rcases hmem_img with ⟨w, hw_img, hw_xy⟩
  unfold PLKnot.image at hw_img
  rw [hVerts, hV_len] at hw_img
  rcases hw_img with ⟨s, hs_Ico, rfl⟩
  obtain ⟨m, i, β, hiN, hβ0, hβ1, rfl⟩ := hDecomp s
  have hm0 : m = 0 := by
    have hs0 : 0 ≤ (i : ℝ) + β + (m : ℝ) * (N : ℝ) := hs_Ico.1
    have hsN : (i : ℝ) + β + (m : ℝ) * (N : ℝ) < (N : ℝ) := hs_Ico.2
    have hi_le : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hiN)
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hm_lt1 : ¬(1 ≤ m) := by
      intro hm1
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hmul : (N : ℝ) ≤ (m : ℝ) * (N : ℝ) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hmR (le_of_lt hNR_pos)
      linarith
    have hm_gt_neg1 : ¬(m ≤ -1) := by
      intro hm1
      have hmR : (m : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hm1
      have hmul : (m : ℝ) * (N : ℝ) ≤ -(N : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hmR (le_of_lt hNR_pos)
      linarith
    omega
  subst hm0
  simp only [Int.cast_zero, zero_mul, add_zero] at hw_xy
  rw [(hEval i β hiN hβ0 hβ1).1] at hw_xy
  let a := V_z3.getD i (0, 0, 0)
  let b := V_z3.getD ((i + 1) % N) (0, 0, 0)
  let q_pt : ℝ × ℝ := (1 - α₀) • ((v_bot.1 : ℝ), (v_bot.2.1 : ℝ)) + α₀ • ((v_top.1 : ℝ), (v_top.2.1 : ℝ))
  have hqx_def : q_pt.1 = (1 - α₀) * (v_bot.1 : ℝ) + α₀ * (v_top.1 : ℝ) := by
    simp [q_pt]
  have hqy_def : q_pt.2 = (1 - α₀) * (v_bot.2.1 : ℝ) + α₀ * (v_top.2.1 : ℝ) := by
    simp [q_pt]
  have hx_eq : (1 - β) * (a.1 : ℝ) + β * (b.1 : ℝ) = x := congrArg Prod.fst hw_xy
  have hy_eq : (1 - β) * (a.2.1 : ℝ) + β * (b.2.1 : ℝ) = q_pt.2 := congrArg Prod.snd hw_xy
  by_cases hik0 : i = k₀
  · subst i
    have hmod_k0 : (k₀ + 1) % N = k₀ + 1 := Nat.mod_eq_of_lt hk0_lt
    have ha_eq : a = v_bot := rfl
    have hb_eq : b = v_top := by dsimp only [b, v_top]; rw [hmod_k0]
    rw [ha_eq, hb_eq, hqy_def] at hy_eq
    have hdiff : (β - α₀) * ((v_top.2.1 : ℝ) - (v_bot.2.1 : ℝ)) = 0 := by linarith
    have hdy_ne : (v_top.2.1 : ℝ) - (v_bot.2.1 : ℝ) ≠ 0 := by linarith
    have hβ_eq : β = α₀ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hdy_ne)
    rw [ha_eq, hb_eq, hβ_eq, ← hqx_def] at hx_eq
    linarith [hx_gt]
  · have hEast_i := hEastAll i hiN hik0
    have hβ_bd_y := hConv a.2.1 b.2.1 β hβ0 (le_of_lt hβ1)
    have hβ_bd_x := hConv a.1 b.1 β hβ0 (le_of_lt hβ1)
    have hα_bd_x := hConv v_bot.1 v_top.1 α₀ hα₀.1 hα₀.2
    have hstrip_lo : y_mid - η₀ ≤ q_pt.2 := hq_strip.1
    have hstrip_hi : q_pt.2 ≤ y_mid + η₀ := hq_strip.2
    dsimp only [y_mid, η₀] at hstrip_lo hstrip_hi
    rcases hEast_i with hBelow | hAbove | hWest
    · have hBelowR : 4 * max (a.2.1 : ℝ) (b.2.1 : ℝ) < 3 * (v_bot.2.1 : ℝ) + (v_top.2.1 : ℝ) := by
        exact_mod_cast hBelow
      linarith [hβ_bd_y.2, hy_eq, hstrip_lo]
    · have hAboveR : (v_bot.2.1 : ℝ) + 3 * (v_top.2.1 : ℝ) < 4 * min (a.2.1 : ℝ) (b.2.1 : ℝ) := by
        exact_mod_cast hAbove
      linarith [hβ_bd_y.1, hy_eq, hstrip_hi]
    · have hWestR : max (a.1 : ℝ) (b.1 : ℝ) < min (v_bot.1 : ℝ) (v_top.1 : ℝ) := by
        exact_mod_cast hWest
      linarith [hβ_bd_x.2, hx_eq, hα_bd_x.1, hqx_def, hx_gt]


theorem g12_to_raw_face21_piccirillo (hEngine : Z3DeltaAndCurtainEngineSpec)
    (hRev : ∀ V : List R3, IsSimplePoly V →
      IsSimplePoly V.reverse ∧ Relation.EqvGen PLDeltaStep V V.reverse)
    (P_g12 : PLKnot)
    (hSimp_g12 : P_g12.IsSimple)
    (hVerts_g12 : P_g12.vertices = g12CleanVerts) :
    ∃ P_raw₁ : PLKnot,
      PLDeltaEquiv P_g12 P_raw₁ ∧
      IsRawEastAlignedPiccirillo P_raw₁ :=
by
  have hZ3Step : ∀ (V₁ V₂ : List (ℤ × ℤ × ℤ)) (moves : List Z3DeltaMove),
      checkSimpleZ3 V₁ = true →
      runZ3DeltaSteps V₁ moves = some V₂ →
      IsSimplePoly (V₂.map z3ToR3) ∧
        Relation.EqvGen PLDeltaStep (V₁.map z3ToR3) (V₂.map z3ToR3) :=
    hEngine.1
  obtain ⟨_, hEqv₁⟩ :=
    g12_scale_retract_and_shear_to_w0 hZ3Step hRev P_g12 hSimp_g12 hVerts_g12
  obtain ⟨P_raw₁, hVerts_raw₁, hSimp_raw₁, hEqv₂⟩ :=
    w0_r3_isolation_and_contraction_to_raw1 hZ3Step
  have hCert : checkZ3RawEastPic raw1PicZ3 raw1PassPairs 99 = true := by
    set_option maxRecDepth 200000 in decide
  have hRaw₁ : IsRawEastAlignedPiccirillo P_raw₁ :=
    z3_isolated_crossing_raw_east_sound raw1PicZ3 raw1PassPairs 99 P_raw₁
      hSimp_raw₁ hVerts_raw₁ hCert
  exact ⟨P_raw₁, ⟨hSimp_g12, hSimp_raw₁, Relation.EqvGen.trans _ _ _ hEqv₁ hEqv₂⟩, hRaw₁⟩


theorem ortho_piccirillo_face21_and_bridge_normalizer (hEngine : Z3DeltaAndCurtainEngineSpec) :
    (∀ P_pic : PLKnot,
      P_pic.IsSimple →
      P_pic.vertices = piccirilloOrthoVerts →
      ∃ P_raw₂ : PLKnot,
        PLDeltaEquiv P_pic P_raw₂ ∧
        IsRawEastAlignedPiccirillo P_raw₂) ∧
    (∀ P_raw : PLKnot,
      IsRawEastAlignedPiccirillo P_raw →
      ∃ P_norm : PLKnot,
        IsNormalizedPiccirilloPolygon P_norm ∧
        PLDeltaEquiv P_raw P_norm) :=
by
  have hMkR3_0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hR3_ext : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hMkR3_basis : ∀ x y z : ℝ,
      BraidClosure.mkR3 x y z =
        x • BraidClosure.mkR3 1 0 0 +
        y • BraidClosure.mkR3 0 1 0 +
        z • BraidClosure.mkR3 0 0 1 := by
    intro x y z
    apply hR3_ext <;> simp [BraidClosure.mkR3]
  have hGetElem0 : ∀ (V : List R3) (i : ℕ) (hi : i < V.length),
      V[i]'hi = V.getD i 0 :=
    fun V i hi => (List.getD_eq_getElem V 0 hi).symm
  have hCurveIco : ∀ (V : List R3) (k : ℕ) (α : ℝ),
      0 < V.length → k < V.length → α ∈ Set.Ico (0 : ℝ) 1 →
      plCurve V ((k : ℝ) + α) =
        (1 - α) • V.getD k 0 + α • V.getD ((k + 1) % V.length) 0 := by
    intro V k α hn hk hα
    have hn0 : V.length ≠ 0 := Nat.ne_of_gt hn
    have hnR : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hn
    have hk1 : (k : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast hk
    have ht0 : 0 ≤ (k : ℝ) + α := by linarith [hα.1, Nat.cast_nonneg (α := ℝ) k]
    have ht1 : (k : ℝ) + α < (V.length : ℝ) := by linarith [hα.2]
    have hfl1 : Int.floor (((k : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg ht0 (le_of_lt hnR),
        by simpa using (div_lt_one hnR).mpr ht1⟩
    have hfl2 : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith [hα.1], by push_cast; linarith [hα.2]⟩
    unfold plCurve
    simp only [hn0, ↓reduceDIte, hGetElem0]
    rw [hfl1]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [hfl2, Int.toNat_natCast, add_sub_cancel_left, Nat.mod_eq_of_lt hk]
  have hCurveNat : ∀ (V : List R3) (k : ℕ),
      0 < V.length → k < V.length → plCurve V (k : ℝ) = V.getD k 0 := by
    intro V k hn hk
    simpa using hCurveIco V k 0 hn hk ⟨le_rfl, zero_lt_one⟩
  have hCurvePer : ∀ (V : List R3) (t : ℝ) (m : ℤ),
      0 < V.length → plCurve V (t + (m : ℝ) * (V.length : ℝ)) = plCurve V t := by
    intro V t m hn
    have hn0 : V.length ≠ 0 := Nat.ne_of_gt hn
    have hnR : (V.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hdiv : (t + (m : ℝ) * (V.length : ℝ)) / (V.length : ℝ) =
        t / (V.length : ℝ) + (m : ℝ) := by
      field_simp
    have hfl : Int.floor ((t + (m : ℝ) * (V.length : ℝ)) / (V.length : ℝ)) =
        Int.floor (t / (V.length : ℝ)) + m := by
      rw [hdiv, Int.floor_add_intCast]
    have hs : (t + (m : ℝ) * (V.length : ℝ)) -
        (V.length : ℝ) * (Int.floor ((t + (m : ℝ) * (V.length : ℝ)) / (V.length : ℝ)) : ℝ) =
        t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) := by
      rw [hfl]
      push_cast
      ring
    unfold plCurve
    simp only [hn0, ↓reduceDIte, hs]
  have hCurveLen : ∀ (V : List R3),
      0 < V.length → plCurve V (V.length : ℝ) = V.getD 0 0 := by
    intro V hn
    have h1 : plCurve V (V.length : ℝ) = plCurve V 0 := by
      simpa using hCurvePer V 0 1 hn
    have h0 : plCurve V 0 = V.getD 0 0 := by
      simpa using hCurveNat V 0 hn hn
    exact h1.trans h0
  have hCurveSucc : ∀ (V : List R3) (k : ℕ),
      0 < V.length → k < V.length →
      plCurve V ((k : ℝ) + 1) = V.getD ((k + 1) % V.length) 0 := by
    intro V k hn hk
    by_cases hk1 : k + 1 < V.length
    · have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, hCurveNat V (k + 1) hn hk1, Nat.mod_eq_of_lt hk1]
    · have heq : k + 1 = V.length := by omega
      have hcast : (k : ℝ) + 1 = (V.length : ℝ) := by exact_mod_cast heq
      rw [hcast, hCurveLen V hn, heq, Nat.mod_self]
  have hCurveDecomp : ∀ (V : List R3) (t : ℝ),
      0 < V.length →
      ∃ (k : ℕ) (α : ℝ) (m : ℤ),
        k < V.length ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
        t = ((k : ℝ) + α) + (m : ℝ) * (V.length : ℝ) ∧
        plCurve V t = (1 - α) • V.getD k 0 + α • V.getD ((k + 1) % V.length) 0 := by
    intro V t hn
    have hnR : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hn
    let m : ℤ := Int.floor (t / (V.length : ℝ))
    let s₀ : ℝ := t - (m : ℝ) * (V.length : ℝ)
    have hs₀_lo : 0 ≤ s₀ := by
      have hle : (m : ℝ) ≤ t / (V.length : ℝ) := Int.floor_le _
      have hmul : (m : ℝ) * (V.length : ℝ) ≤ t := (le_div_iff₀ hnR).mp hle
      dsimp [s₀]; linarith
    have hs₀_hi : s₀ < (V.length : ℝ) := by
      have hlt : t / (V.length : ℝ) < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul : t < ((m : ℝ) + 1) * (V.length : ℝ) := (div_lt_iff₀ hnR).mp hlt
      dsimp [s₀]; linarith
    let k : ℕ := (Int.floor s₀).toNat
    let α : ℝ := s₀ - (k : ℝ)
    have hfl_nonneg : 0 ≤ Int.floor s₀ := Int.floor_nonneg.mpr hs₀_lo
    have hk_int : (k : ℤ) = Int.floor s₀ := Int.toNat_of_nonneg hfl_nonneg
    have hk_real : (k : ℝ) = (Int.floor s₀ : ℝ) := by exact_mod_cast hk_int
    have hk_lt : k < V.length := by
      have hfl_lt : Int.floor s₀ < (V.length : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hs₀_hi)
      omega
    have hα_mem : α ∈ Set.Ico (0 : ℝ) 1 := by
      constructor
      · dsimp [α]; rw [hk_real]; linarith [Int.floor_le s₀]
      · dsimp [α]; rw [hk_real]; linarith [Int.lt_floor_add_one s₀]
    have ht_eq : t = ((k : ℝ) + α) + (m : ℝ) * (V.length : ℝ) := by
      dsimp [α, s₀]; ring
    refine ⟨k, α, m, hk_lt, hα_mem, ht_eq, ?_⟩
    conv_lhs => rw [ht_eq]
    rw [hCurvePer V ((k : ℝ) + α) m hn, hCurveIco V k α hn hk_lt hα_mem]
  have hCurveDeriv : ∀ (V : List R3) (j : ℤ) (t : ℝ),
      0 < V.length → t ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1) →
      let k := (j % (V.length : ℤ)).toNat
      let p := projXY (V.getD k 0)
      let q := projXY (V.getD ((k + 1) % V.length) 0)
      HasDerivAt (projXY ∘ plCurve V) (q.1 - p.1, q.2 - p.2) t := by
    intro V j t hn ht
    dsimp only
    let n : ℕ := V.length
    let m : ℤ := j / (n : ℤ)
    let r_int : ℤ := j % (n : ℤ)
    let k : ℕ := r_int.toNat
    have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    have hr0 : 0 ≤ r_int := Int.emod_nonneg j (ne_of_gt hnZ)
    have hr_lt : r_int < (n : ℤ) := Int.emod_lt_of_pos j hnZ
    have hk_int : (k : ℤ) = r_int := Int.toNat_of_nonneg hr0
    have hk_lt : k < n := by omega
    have hj_decomp : j = (n : ℤ) * m + (k : ℤ) := by
      rw [hk_int]
      exact (Int.mul_ediv_add_emod j (n : ℤ)).symm
    let p := projXY (V.getD k 0)
    let q := projXY (V.getD ((k + 1) % n) 0)
    let g : ℝ → ℝ × ℝ := fun s =>
      (p.1 + (s - (j : ℝ)) * (q.1 - p.1), p.2 + (s - (j : ℝ)) * (q.2 - p.2))
    have hEv : (projXY ∘ plCurve V) =ᶠ[nhds t] g := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      let α : ℝ := s - (j : ℝ)
      have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [α]; linarith [hs.1], by dsimp [α]; linarith [hs.2]⟩
      have hs_eq : s = ((k : ℝ) + α) + (m : ℝ) * (n : ℝ) := by
        have hjR : (j : ℝ) = (n : ℝ) * (m : ℝ) + (k : ℝ) := by exact_mod_cast hj_decomp
        dsimp [α]; linarith
      have hcurv : plCurve V s = (1 - α) • V.getD k 0 + α • V.getD ((k + 1) % n) 0 := by
        conv_lhs => rw [hs_eq]
        rw [hCurvePer V ((k : ℝ) + α) m hn, hCurveIco V k α hn hk_lt hα]
      simp only [Function.comp_apply, hcurv, g, p, q, projXY, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Prod.mk.injEq]
      dsimp [α]
      constructor <;> ring
    have hd1 : HasDerivAt (fun s : ℝ => p.1 + (s - (j : ℝ)) * (q.1 - p.1)) (q.1 - p.1) t := by
      simpa using (((hasDerivAt_id t).sub_const (j : ℝ)).mul_const (q.1 - p.1)).const_add p.1
    have hd2 : HasDerivAt (fun s : ℝ => p.2 + (s - (j : ℝ)) * (q.2 - p.2)) (q.2 - p.2) t := by
      simpa using (((hasDerivAt_id t).sub_const (j : ℝ)).mul_const (q.2 - p.2)).const_add p.2
    exact (hd1.prodMk hd2).congr_of_eventuallyEq hEv
  
  let S_map4 : ℝ → R3 → R3 := fun t v =>
    BraidClosure.mkR3 ((1 + 3 * t) * v 0) ((1 + 3 * t) * v 1) (v 2)
  have hScaleEngine : ∀ (W : List R3),
      4 ≤ W.length → IsSimplePoly W →
      Relation.EqvGen PLDeltaStep W (W.map (S_map4 1)) := by
    intro W h4W hSimpW
    let γ_sc : ℝ → List R3 := fun t => W.map (S_map4 t)
    have hS0 : ∀ v : R3, S_map4 0 v = v := by
      intro v; apply hR3_ext <;> simp [S_map4, hMkR3_0, hMkR3_1, hMkR3_2]
    have hSc0 : γ_sc 0 = W := by
      have hid : S_map4 0 = id := funext hS0
      simp [γ_sc, hid]
    have hS_aff : ∀ (t α : ℝ) (u w : R3),
        S_map4 t ((1 - α) • u + α • w) = (1 - α) • S_map4 t u + α • S_map4 t w := by
      intro t α u w
      apply hR3_ext
      · simp only [S_map4, hMkR3_0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [S_map4, hMkR3_1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [S_map4, hMkR3_2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hScCurve : ∀ t s : ℝ, plCurve (γ_sc t) s = S_map4 t (plCurve W s) := by
      intro t s
      have hn0 : W.length ≠ 0 := by omega
      unfold plCurve
      simp only [γ_sc, List.length_map, hn0, ↓reduceDIte, List.getElem_map]
      exact (hS_aff t _ _ _).symm
    have hS_inj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (S_map4 t) := by
      intro t ht u w huw
      have hc : 1 + 3 * t ≠ 0 := by linarith [ht.1]
      have h0 : (1 + 3 * t) * u 0 = (1 + 3 * t) * w 0 := by
        simpa [S_map4, hMkR3_0] using congrArg (fun x : R3 => x 0) huw
      have h1 : (1 + 3 * t) * u 1 = (1 + 3 * t) * w 1 := by
        simpa [S_map4, hMkR3_1] using congrArg (fun x : R3 => x 1) huw
      have h2 : u 2 = w 2 := by
        simpa [S_map4, hMkR3_2] using congrArg (fun x : R3 => x 2) huw
      exact hR3_ext u w (mul_left_cancel₀ hc h0) (mul_left_cancel₀ hc h1) h2
    have hScLen : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ_sc t).length = W.length := by
      intro t _; simp [γ_sc]
    have hScCont : ∀ i : Fin W.length,
        ContinuousOn (fun t : ℝ => (γ_sc t).getD i.val 0) (Set.Icc (0 : ℝ) 1) := by
      intro i
      let w := W[i.val]'i.isLt
      have hget : ∀ t : ℝ, (γ_sc t).getD i.val 0 =
          (((1 + 3 * t) * w 0) • BraidClosure.mkR3 1 0 0 +
           ((1 + 3 * t) * w 1) • BraidClosure.mkR3 0 1 0) +
          (w 2) • BraidClosure.mkR3 0 0 1 := by
        intro t
        have him : i.val < (γ_sc t).length := by simp [γ_sc]
        rw [List.getD_eq_getElem _ 0 him, List.getElem_map]
        exact hMkR3_basis ((1 + 3 * t) * w 0) ((1 + 3 * t) * w 1) (w 2)
      simp only [hget]
      have hc0 : Continuous (fun t : ℝ => (1 + 3 * t) * w 0) :=
        (continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const
      have hc1 : Continuous (fun t : ℝ => (1 + 3 * t) * w 1) :=
        (continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const
      exact (((hc0.smul continuous_const).add (hc1.smul continuous_const)).add
        continuous_const).continuousOn
    have hScSimp : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSimplePoly (γ_sc t) := by
      intro t ht
      refine ⟨by simp [γ_sc]; omega, ?_⟩
      intro s₁ hs₁ s₂ hs₂ heq
      rw [List.length_map] at hs₁ hs₂
      rw [hScCurve, hScCurve] at heq
      exact hSimpW.2 s₁ hs₁ s₂ hs₂ (hS_inj t ht heq)
    have h := hEngine.2.1 W.length γ_sc h4W hScLen hScCont hScSimp
    rw [hSc0] at h
    exact h
  have h1DDisjSound : ∀ (a₁ b₁ a₂ b₂ : ℤ) (α₁ α₂ : ℝ),
      0 ≤ α₁ → α₁ ≤ 1 → 0 ≤ α₂ → α₂ ≤ 1 →
      opfb_z3Seg1DDisj a₁ b₁ a₂ b₂ = true →
      (1 - α₁) * (a₁ : ℝ) + α₁ * (b₁ : ℝ) ≠ (1 - α₂) * (a₂ : ℝ) + α₂ * (b₂ : ℝ) := by
    intro a₁ b₁ a₂ b₂ α₁ α₂ hα₁0 hα₁1 hα₂0 hα₂1 hdisj heq
    unfold opfb_z3Seg1DDisj at hdisj
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdisj
    let w₀₀ := (1 - α₁) * (1 - α₂)
    let w₀₁ := (1 - α₁) * α₂
    let w₁₀ := α₁ * (1 - α₂)
    let w₁₁ := α₁ * α₂
    have hw00 : 0 ≤ w₀₀ := mul_nonneg (by linarith) (by linarith)
    have hw01 : 0 ≤ w₀₁ := mul_nonneg (by linarith) hα₂0
    have hw10 : 0 ≤ w₁₀ := mul_nonneg hα₁0 (by linarith)
    have hw11 : 0 ≤ w₁₁ := mul_nonneg hα₁0 hα₂0
    have hwsum : w₀₀ + w₀₁ + w₁₀ + w₁₁ = 1 := by dsimp [w₀₀, w₀₁, w₁₀, w₁₁]; ring
    have hdiff : ((1 - α₁) * (a₁ : ℝ) + α₁ * (b₁ : ℝ)) -
        ((1 - α₂) * (a₂ : ℝ) + α₂ * (b₂ : ℝ)) =
        w₀₀ * ((a₁ : ℝ) - a₂) + w₀₁ * ((a₁ : ℝ) - b₂) +
        w₁₀ * ((b₁ : ℝ) - a₂) + w₁₁ * ((b₁ : ℝ) - b₂) := by
      dsimp [w₀₀, w₀₁, w₁₀, w₁₁]; ring
    rcases hdisj with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · have d1 : (a₁ : ℝ) - a₂ ≤ -1 := by exact_mod_cast (by omega : a₁ - a₂ ≤ -1)
      have d2 : (a₁ : ℝ) - b₂ ≤ -1 := by exact_mod_cast (by omega : a₁ - b₂ ≤ -1)
      have d3 : (b₁ : ℝ) - a₂ ≤ -1 := by exact_mod_cast (by omega : b₁ - a₂ ≤ -1)
      have d4 : (b₁ : ℝ) - b₂ ≤ -1 := by exact_mod_cast (by omega : b₁ - b₂ ≤ -1)
      nlinarith
    · have d1 : (1 : ℝ) ≤ (a₁ : ℝ) - a₂ := by exact_mod_cast (by omega : 1 ≤ a₁ - a₂)
      have d2 : (1 : ℝ) ≤ (b₁ : ℝ) - a₂ := by exact_mod_cast (by omega : 1 ≤ b₁ - a₂)
      have d3 : (1 : ℝ) ≤ (a₁ : ℝ) - b₂ := by exact_mod_cast (by omega : 1 ≤ a₁ - b₂)
      have d4 : (1 : ℝ) ≤ (b₁ : ℝ) - b₂ := by exact_mod_cast (by omega : 1 ≤ b₁ - b₂)
      nlinarith
  have hZ3AdjAlg : ∀ (p q r : ℤ × ℤ × ℤ) (α₁ α₂ : ℝ),
      α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
      ((p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1) ∧
        0 ≤ (q.1 - p.1) * (r.1 - q.1) + (q.2.1 - p.2.1) * (r.2.1 - q.2.1)) →
      ((1 - α₁) * (p.1 : ℝ) + α₁ * (q.1 : ℝ), (1 - α₁) * (p.2.1 : ℝ) + α₁ * (q.2.1 : ℝ)) ≠
        ((1 - α₂) * (q.1 : ℝ) + α₂ * (r.1 : ℝ), (1 - α₂) * (q.2.1 : ℝ) + α₂ * (r.2.1 : ℝ)) := by
    intro p q r α₁ α₂ hα₁ hα₂ hturn heq
    have hx : (1 - α₁) * (p.1 : ℝ) + α₁ * (q.1 : ℝ) =
        (1 - α₂) * (q.1 : ℝ) + α₂ * (r.1 : ℝ) := congrArg Prod.fst heq
    have hy : (1 - α₁) * (p.2.1 : ℝ) + α₁ * (q.2.1 : ℝ) =
        (1 - α₂) * (q.2.1 : ℝ) + α₂ * (r.2.1 : ℝ) := congrArg Prod.snd heq
    let dx₁ : ℝ := (q.1 : ℝ) - p.1
    let dy₁ : ℝ := (q.2.1 : ℝ) - p.2.1
    let dx₂ : ℝ := (r.1 : ℝ) - q.1
    let dy₂ : ℝ := (r.2.1 : ℝ) - q.2.1
    have hlen_pos : 0 < dx₁ ^ 2 + dy₁ ^ 2 := by
      rcases hturn.1 with hne | hne
      · have hneR : dx₁ ≠ 0 := by
          dsimp [dx₁]; intro h0; exact hne (Int.cast_inj.mp (sub_eq_zero.mp h0)).symm
        positivity
      · have hneR : dy₁ ≠ 0 := by
          dsimp [dy₁]; intro h0; exact hne (Int.cast_inj.mp (sub_eq_zero.mp h0)).symm
        positivity
    have hdot_nonneg : 0 ≤ dx₁ * dx₂ + dy₁ * dy₂ := by
      have hR : (0 : ℝ) ≤ (((q.1 - p.1) * (r.1 - q.1) + (q.2.1 - p.2.1) * (r.2.1 - q.2.1) : ℤ) : ℝ) :=
        by exact_mod_cast hturn.2
      dsimp [dx₁, dy₁, dx₂, dy₂]
      push_cast at hR
      linarith
    have hcomb : (1 - α₁) * (dx₁ ^ 2 + dy₁ ^ 2) + α₂ * (dx₁ * dx₂ + dy₁ * dy₂) = 0 := by
      dsimp [dx₁, dy₁, dx₂, dy₂]
      linear_combination (-(q.1 : ℝ) + p.1) * hx + (-(q.2.1 : ℝ) + p.2.1) * hy
    have h1m : 0 < 1 - α₁ := by linarith [hα₁.2]
    have hα2_0 : 0 ≤ α₂ := hα₂.1
    nlinarith
  have hZ3SameEdgeAlg : ∀ (p₁ q₁ : ℤ × ℤ × ℤ) (α₁ α₂ : ℝ),
      (p₁.1 ≠ q₁.1 ∨ p₁.2.1 ≠ q₁.2.1) →
      ((1 - α₁) * (p₁.1 : ℝ) + α₁ * (q₁.1 : ℝ), (1 - α₁) * (p₁.2.1 : ℝ) + α₁ * (q₁.2.1 : ℝ)) =
        ((1 - α₂) * (p₁.1 : ℝ) + α₂ * (q₁.1 : ℝ), (1 - α₂) * (p₁.2.1 : ℝ) + α₂ * (q₁.2.1 : ℝ)) →
      α₁ = α₂ := by
    intro p₁ q₁ α₁ α₂ hne_or heq
    have hx : (α₁ - α₂) * ((q₁.1 : ℝ) - p₁.1) = 0 := by
      have := congrArg Prod.fst heq; dsimp at this; linarith
    have hy : (α₁ - α₂) * ((q₁.2.1 : ℝ) - p₁.2.1) = 0 := by
      have := congrArg Prod.snd heq; dsimp at this; linarith
    rcases hne_or with hne | hne
    · have hneR : (q₁.1 : ℝ) - p₁.1 ≠ 0 :=
        fun h0 => hne (Int.cast_inj.mp (sub_eq_zero.mp h0)).symm
      rcases mul_eq_zero.mp hx with h | h
      · linarith
      · exact absurd h hneR
    · have hneR : (q₁.2.1 : ℝ) - p₁.2.1 ≠ 0 :=
        fun h0 => hne (Int.cast_inj.mp (sub_eq_zero.mp h0)).symm
      rcases mul_eq_zero.mp hy with h | h
      · linarith
      · exact absurd h hneR
  have hZ3MidCrossAlg : ∀ (p₁ q₁ p₂ q₂ : ℤ × ℤ × ℤ) (α₁ α₂ : ℝ),
      p₁.1 + q₁.1 = p₂.1 + q₂.1 →
      p₁.2.1 + q₁.2.1 = p₂.2.1 + q₂.2.1 →
      (q₁.1 - p₁.1) * (q₂.2.1 - p₂.2.1) - (q₁.2.1 - p₁.2.1) * (q₂.1 - p₂.1) ≠ 0 →
      ((1 - α₁) * (p₁.1 : ℝ) + α₁ * (q₁.1 : ℝ), (1 - α₁) * (p₁.2.1 : ℝ) + α₁ * (q₁.2.1 : ℝ)) =
        ((1 - α₂) * (p₂.1 : ℝ) + α₂ * (q₂.1 : ℝ), (1 - α₂) * (p₂.2.1 : ℝ) + α₂ * (q₂.2.1 : ℝ)) →
      α₁ = 1 / 2 ∧ α₂ = 1 / 2 := by
    intro p₁ q₁ p₂ q₂ α₁ α₂ hmidX hmidY hdetZ heq
    have hmX : (p₁.1 : ℝ) + q₁.1 = (p₂.1 : ℝ) + q₂.1 := by exact_mod_cast hmidX
    have hmY : (p₁.2.1 : ℝ) + q₁.2.1 = (p₂.2.1 : ℝ) + q₂.2.1 := by exact_mod_cast hmidY
    have hxR : (1 - α₁) * (p₁.1 : ℝ) + α₁ * (q₁.1 : ℝ) =
        (1 - α₂) * (p₂.1 : ℝ) + α₂ * (q₂.1 : ℝ) := congrArg Prod.fst heq
    have hyR : (1 - α₁) * (p₁.2.1 : ℝ) + α₁ * (q₁.2.1 : ℝ) =
        (1 - α₂) * (p₂.2.1 : ℝ) + α₂ * (q₂.2.1 : ℝ) := congrArg Prod.snd heq
    have hlinX : (α₁ - 1 / 2) * ((q₁.1 : ℝ) - p₁.1) = (α₂ - 1 / 2) * ((q₂.1 : ℝ) - p₂.1) := by
      linarith
    have hlinY : (α₁ - 1 / 2) * ((q₁.2.1 : ℝ) - p₁.2.1) =
        (α₂ - 1 / 2) * ((q₂.2.1 : ℝ) - p₂.2.1) := by
      linarith
    let detR : ℝ := ((q₁.1 : ℝ) - p₁.1) * ((q₂.2.1 : ℝ) - p₂.2.1) -
      ((q₁.2.1 : ℝ) - p₁.2.1) * ((q₂.1 : ℝ) - p₂.1)
    have hdetR_ne : detR ≠ 0 := by
      intro h0
      apply hdetZ
      have hcast : (((q₁.1 - p₁.1) * (q₂.2.1 - p₂.2.1) -
          (q₁.2.1 - p₁.2.1) * (q₂.1 - p₂.1) : ℤ) : ℝ) = (0 : ℤ) := by
        dsimp [detR] at h0; push_cast; linarith
      exact Int.cast_inj.mp hcast
    have hcram1 : (α₁ - 1 / 2) * detR = 0 := by
      dsimp [detR]
      linear_combination ((q₂.2.1 : ℝ) - p₂.2.1) * hlinX - ((q₂.1 : ℝ) - p₂.1) * hlinY
    have hcram2 : (α₂ - 1 / 2) * detR = 0 := by
      dsimp [detR]
      linear_combination ((q₁.2.1 : ℝ) - p₁.2.1) * hlinX - ((q₁.1 : ℝ) - p₁.1) * hlinY
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.mp hcram1 with h | h <;> [linarith; exact absurd h hdetR_ne]
    · rcases mul_eq_zero.mp hcram2 with h | h <;> [linarith; exact absurd h hdetR_ne]
  have hZ3HalfSumNe : ∀ (a b c d : ℤ),
      a + b ≠ c + d →
      (1 - (1 / 2 : ℝ)) * (a : ℝ) + (1 / 2 : ℝ) * (b : ℝ) ≠
        (1 - (1 / 2 : ℝ)) * (c : ℝ) + (1 / 2 : ℝ) * (d : ℝ) := by
    intro a b c d hne heq
    apply hne
    have hcast : ((a + b : ℤ) : ℝ) = ((c + d : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_inj.mp hcast
  have hModSep8 : ∀ (N n₁ m₂ : ℕ),
      880 ≤ N → n₁ < N → m₂ < N →
      ((n₁ + 8 ≤ m₂ ∧ m₂ + 8 ≤ n₁ + N) ∨ (m₂ + 8 ≤ n₁ ∧ n₁ + 8 ≤ m₂ + N)) →
      n₁ ≠ m₂ ∧ n₁ ≠ (m₂ + 1) % N ∧
      (n₁ + 1) % N ≠ m₂ ∧ (n₁ + 1) % N ≠ (m₂ + 1) % N := by
    intro N n₁ m₂ h880 hn1 hm2 hsep
    have hmn1 : (n₁ + 1) % N = if n₁ + 1 = N then 0 else n₁ + 1 := by
      split_ifs with h <;> [rw [h, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]
    have hmm2 : (m₂ + 1) % N = if m₂ + 1 = N then 0 else m₂ + 1 := by
      split_ifs with h <;> [rw [h, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]
    rw [hmn1, hmm2]
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · split_ifs <;> refine ⟨by omega, by omega, by omega, by omega⟩
    · split_ifs <;> refine ⟨by omega, by omega, by omega, by omega⟩
  constructor
  · 
    intro P_pic hSimp_pic hVerts_pic
    have hLenOrthoZ3 : piccirilloOrthoZ3.length = 258 := by
      set_option maxRecDepth 200000 in decide
    have hLenOrtho : piccirilloOrthoVerts.length = 258 := by
      rw [piccirilloOrthoVerts, List.length_map, hLenOrthoZ3]
    have hSimpOrtho : IsSimplePoly piccirilloOrthoVerts := by
      refine ⟨by omega, ?_⟩
      intro s hs t ht heq
      have h0 : PLKnot.IsSimple P_pic := hSimp_pic
      unfold PLKnot.IsSimple at h0
      rw [hVerts_pic] at h0
      exact h0 s t hs ht heq
    have hS1_z3 : ∀ q : ℤ × ℤ × ℤ, S_map4 1 (z3ToR3 q) = z3ToR3 (4 * q.1, 4 * q.2.1, q.2.2) := by
      intro q
      apply hR3_ext
      · simp only [S_map4, z3ToR3, hMkR3_0]; push_cast; ring
      · simp only [S_map4, z3ToR3, hMkR3_1]; push_cast; ring
      · simp only [S_map4, z3ToR3, hMkR3_2]
    have hScaleMapEq : piccirilloOrthoVerts.map (S_map4 1) = opfb_picV0VertsZ3.map z3ToR3 := by
      simp only [piccirilloOrthoVerts, opfb_picV0VertsZ3, List.map_map]
      congr 1
      funext q
      exact hS1_z3 q
    have hEqvScale : Relation.EqvGen PLDeltaStep P_pic.vertices (opfb_picV0VertsZ3.map z3ToR3) := by
      have h := hScaleEngine piccirilloOrthoVerts (by omega) hSimpOrtho
      rw [hScaleMapEq, ← hVerts_pic] at h
      exact h
    have hSimpZ3 : checkSimpleZ3 opfb_picV0VertsZ3 = true := by
      set_option maxRecDepth 200000 in decide
    have hStepsZ3 : runZ3DeltaSteps opfb_picV0VertsZ3 opfb_picV0ToV4Moves = some opfb_picV4VertsZ3 := by
      set_option maxRecDepth 200000 in decide
    obtain ⟨hSimpV4, hEqvMoves⟩ :=
      hEngine.1 opfb_picV0VertsZ3 opfb_picV4VertsZ3 opfb_picV0ToV4Moves hSimpZ3 hStepsZ3
    obtain ⟨V₄, hV4_eq⟩ : ∃ V₄ : List R3, V₄ = opfb_picV4VertsZ3.map z3ToR3 := ⟨_, rfl⟩
    let P_raw₂ : PLKnot := ⟨V₄, hV4_eq ▸ hSimpV4.1⟩
    have hSimp_raw₂ : P_raw₂.IsSimple := by
      intro s t hs ht heq
      change s ∈ Set.Ico 0 (V₄.length : ℝ) at hs
      change t ∈ Set.Ico 0 (V₄.length : ℝ) at ht
      change plCurve V₄ s = plCurve V₄ t at heq
      rw [hV4_eq] at hs ht heq
      exact hSimpV4.2 s hs t ht heq
    have hDelta_pic_raw₂ : PLDeltaEquiv P_pic P_raw₂ :=
      ⟨hSimp_pic, hSimp_raw₂,
        Relation.EqvGen.trans _ _ _ hEqvScale (show Relation.EqvGen PLDeltaStep _ V₄ from hV4_eq ▸ hEqvMoves)⟩
    
    have hLenV4Z3 : opfb_picV4VertsZ3.length = 286 := by
      set_option maxRecDepth 200000 in decide
    have hLenV4 : V₄.length = 286 := by rw [hV4_eq, List.length_map, hLenV4Z3]
    have hPosV4 : 0 < V₄.length := by omega
    have hLenDiag : piccirilloDiagram.length = 55 := by decide
    have hSingleDiag : isSingleKnotDiagramBool piccirilloDiagram = true := by
      set_option maxRecDepth 200000 in decide
    have hV4GetD : ∀ k < 286, V₄.getD k 0 = z3ToR3 (opfb_picV4VertsZ3.getD k (0, 0, 0)) := by
      intro k hk
      have hk1 : k < V₄.length := by omega
      have hk2 : k < opfb_picV4VertsZ3.length := by omega
      rw [List.getD_eq_getElem V₄ 0 hk1, List.getD_eq_getElem opfb_picV4VertsZ3 (0, 0, 0) hk2]
      simp only [hV4_eq, List.getElem_map]
    have hV4CurveCoord : ∀ (k : ℕ) (α : ℝ), k < 286 → α ∈ Set.Ico (0 : ℝ) 1 →
        let p := opfb_picV4VertsZ3.getD k (0, 0, 0)
        let q := opfb_picV4VertsZ3.getD ((k + 1) % 286) (0, 0, 0)
        projXY (plCurve V₄ ((k : ℝ) + α)) =
          ((1 - α) * (p.1 : ℝ) + α * (q.1 : ℝ), (1 - α) * (p.2.1 : ℝ) + α * (q.2.1 : ℝ)) ∧
        projZ (plCurve V₄ ((k : ℝ) + α)) = (1 - α) * (p.2.2 : ℝ) + α * (q.2.2 : ℝ) := by
      intro k α hk hα
      have hk_v4 : k < V₄.length := by omega
      have hk1_286 : (k + 1) % 286 < 286 := Nat.mod_lt _ (by decide)
      rw [hCurveIco V₄ k α hPosV4 hk_v4 hα, hLenV4, hV4GetD k hk, hV4GetD _ hk1_286]
      simp [z3ToR3, projXY, projZ, hMkR3_0, hMkR3_1, hMkR3_2]
    have hTurnCert : opfb_v4EdgesNonDegTurnCert = true := by
      set_option maxRecDepth 200000 in decide
    have hTurnAt : ∀ k < 286,
        let p := opfb_picV4VertsZ3.getD k (0, 0, 0)
        let q := opfb_picV4VertsZ3.getD ((k + 1) % 286) (0, 0, 0)
        let r := opfb_picV4VertsZ3.getD ((k + 2) % 286) (0, 0, 0)
        (p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1) ∧
        0 ≤ (q.1 - p.1) * (r.1 - q.1) + (q.2.1 - p.2.1) * (r.2.1 - q.2.1) := by
      intro k hk
      have h1 := List.all_eq_true.mp hTurnCert k (List.mem_range.mpr hk)
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h1
      exact h1
    have hNonDegV4 : ∀ k : Fin V₄.length,
        projXY (V₄[(k.val + 1) % V₄.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
          projXY (V₄[k.val]'k.isLt) := by
      intro k
      have hk : k.val < 286 := by omega
      have hk1 : (k.val + 1) % 286 < 286 := Nat.mod_lt _ (by decide)
      have heq1 : V₄[k.val]'k.isLt = V₄.getD k.val 0 := (List.getD_eq_getElem V₄ 0 k.isLt).symm
      have heq2 : V₄[(k.val + 1) % V₄.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          V₄.getD ((k.val + 1) % 286) 0 := by
        rw [← List.getD_eq_getElem V₄ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
        exact congrArg (fun m => V₄.getD ((k.val + 1) % m) 0) hLenV4
      rw [heq1, heq2, hV4GetD k.val hk, hV4GetD _ hk1]
      rcases (hTurnAt k.val hk).1 with hneX | hneY
      · intro hxy
        have hx : (opfb_picV4VertsZ3.getD ((k.val + 1) % 286) (0, 0, 0)).1 =
            (opfb_picV4VertsZ3.getD k.val (0, 0, 0)).1 := by
          have := congrArg Prod.fst hxy
          simp only [z3ToR3, projXY, hMkR3_0, Int.cast_inj] at this
          exact this
        exact hneX hx.symm
      · intro hxy
        have hy : (opfb_picV4VertsZ3.getD ((k.val + 1) % 286) (0, 0, 0)).2.1 =
            (opfb_picV4VertsZ3.getD k.val (0, 0, 0)).2.1 := by
          have := congrArg Prod.snd hxy
          simp only [z3ToR3, projXY, hMkR3_1, Int.cast_inj] at this
          exact this
        exact hneY hy.symm
    have hV4TauShift : ∀ k m : ℤ, opfb_v4Tau (k + 110 * m) = opfb_v4Tau k + (m : ℝ) * 286 := by
      intro k m
      have hrew : k + 110 * m - 1 = (k - 1) + m * 110 := by ring
      have hq : ((k - 1) + m * 110) / 110 = (k - 1) / 110 + m :=
        Int.add_mul_ediv_right (k - 1) m (by decide)
      have hr : ((k - 1) + m * 110) % 110 = (k - 1) % 110 :=
        Int.add_mul_emod_self_right (k - 1) m 110
      unfold opfb_v4Tau
      dsimp only
      rw [hrew, hq, hr]
      push_cast
      ring
    have hV4TauPeriod : ∀ k : ℤ,
        opfb_v4Tau (k + (2 * piccirilloDiagram.length : ℕ)) = opfb_v4Tau k + (V₄.length : ℝ) := by
      intro k
      rw [hLenDiag, hLenV4]
      simpa using hV4TauShift k 1
    have hV4TauNonInt : ∀ k j : ℤ, opfb_v4Tau k ≠ (j : ℝ) := by
      intro k j heq
      unfold opfb_v4Tau at heq
      dsimp only at heq
      let q : ℤ := (k - 1) / 110
      let r : ℕ := ((k - 1) % 110).toNat
      let f : ℕ := opfb_v4TauFloor.getD r 0
      have h2 : ((2 * (f : ℤ) + 1 + 572 * q : ℤ) : ℝ) = ((2 * j : ℤ) : ℝ) := by
        push_cast
        linarith
      have hZ : 2 * (f : ℤ) + 1 + 572 * q = 2 * j := Int.cast_inj.mp h2
      omega
    have hFloorMonoCert : (List.range 109).all (fun i =>
        decide (opfb_v4TauFloor.getD i 0 < opfb_v4TauFloor.getD (i + 1) 0)) = true := by
      set_option maxRecDepth 200000 in decide
    have hV4TauMono : StrictMono opfb_v4Tau := by
      apply strictMono_int_of_lt_succ
      intro k
      let n : ℤ := k - 1
      let q : ℤ := n / 110
      let rem : ℤ := n % 110
      have hrem0 : 0 ≤ rem := Int.emod_nonneg n (by decide)
      have hrem110 : rem < 110 := Int.emod_lt_of_pos n (by decide)
      have hn_eq : k - 1 = 110 * q + rem := (Int.mul_ediv_add_emod n 110).symm
      have hk1_sub : k + 1 - 1 = (rem + 1) + q * 110 := by omega
      by_cases h109 : rem < 109
      · have hdiv1 : ((rem + 1) + q * 110) / 110 = q := by omega
        have hmod1 : ((rem + 1) + q * 110) % 110 = rem + 1 := by omega
        have hr_nat : rem.toNat < 109 := by omega
        have hr1_nat : (rem + 1).toNat = rem.toNat + 1 := by omega
        have hlt_fl : opfb_v4TauFloor.getD rem.toNat 0 < opfb_v4TauFloor.getD (rem.toNat + 1) 0 := by
          have := List.all_eq_true.mp hFloorMonoCert rem.toNat (List.mem_range.mpr hr_nat)
          exact decide_eq_true_eq.mp this
        have hlt_R : (opfb_v4TauFloor.getD rem.toNat 0 : ℝ) <
            (opfb_v4TauFloor.getD (rem.toNat + 1) 0 : ℝ) := Nat.cast_lt.mpr hlt_fl
        unfold opfb_v4Tau
        dsimp only
        rw [hk1_sub, hdiv1, hmod1, hr1_nat]
        change (opfb_v4TauFloor.getD rem.toNat 0 : ℝ) + 1 / 2 + (q : ℝ) * 286 <
          (opfb_v4TauFloor.getD (rem.toNat + 1) 0 : ℝ) + 1 / 2 + (q : ℝ) * 286
        linarith
      · have hrem_eq : rem = 109 := by omega
        have hk1_wrap : (rem + 1) + q * 110 = 0 + (q + 1) * 110 := by rw [hrem_eq]; ring
        have hdiv2 : (0 + (q + 1) * 110) / 110 = q + 1 := by omega
        have hmod2 : (0 + (q + 1) * 110) % 110 = 0 := by omega
        have hr_eq109 : rem.toNat = 109 := by omega
        have hf109 : opfb_v4TauFloor.getD 109 0 = 285 := by decide
        have hf0 : opfb_v4TauFloor.getD 0 0 = 7 := by decide
        unfold opfb_v4Tau
        dsimp only
        rw [hk1_sub, hk1_wrap, hdiv2, hmod2]
        change (opfb_v4TauFloor.getD rem.toNat 0 : ℝ) + 1 / 2 + (q : ℝ) * 286 <
          (opfb_v4TauFloor.getD 0 0 : ℝ) + 1 / 2 + ((q + 1 : ℤ) : ℝ) * 286
        rw [hr_eq109, hf109, hf0]
        push_cast
        linarith
    have hAdjNoMeet : ∀ (k₁ : ℕ) (α₁ α₂ : ℝ),
        k₁ < 286 → α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
        projXY (plCurve V₄ ((k₁ : ℝ) + α₁)) ≠
          projXY (plCurve V₄ ((((k₁ + 1) % 286 : ℕ) : ℝ) + α₂)) := by
      intro k₁ α₁ α₂ hk₁ hα₁ hα₂ heq
      have hk₂ : (k₁ + 1) % 286 < 286 := Nat.mod_lt _ (by decide)
      have hmod2 : ((k₁ + 1) % 286 + 1) % 286 = (k₁ + 2) % 286 := by omega
      have hc1 := (hV4CurveCoord k₁ α₁ hk₁ hα₁).1
      have hc2 := (hV4CurveCoord ((k₁ + 1) % 286) α₂ hk₂ hα₂).1
      rw [hmod2] at hc2
      rw [hc1, hc2] at heq
      exact hZ3AdjAlg _ _ _ α₁ α₂ hα₁ hα₂ (hTurnAt k₁ hk₁) heq
    have hAllPairsCert : opfb_v4AllPairsCert = true := by
      set_option maxRecDepth 200000 in decide
    have hMaster2D : ∀ s t : ℝ,
        projXY (plCurve V₄ s) = projXY (plCurve V₄ t) →
        (∃ m : ℤ, s - t = (m : ℝ) * 286) ∨
        ((∃ ℓ₁ : ℤ, s = opfb_v4Tau ℓ₁) ∧ (∃ ℓ₂ : ℤ, t = opfb_v4Tau ℓ₂)) := by
      intro s t hxy
      obtain ⟨k₁, α₁, m₁, hk₁_V, hα₁, hs_eq, _⟩ := hCurveDecomp V₄ s hPosV4
      obtain ⟨k₂, α₂, m₂, hk₂_V, hα₂, ht_eq, _⟩ := hCurveDecomp V₄ t hPosV4
      rw [hLenV4] at hk₁_V hk₂_V hs_eq ht_eq
      have hs_per : plCurve V₄ s = plCurve V₄ ((k₁ : ℝ) + α₁) := by
        conv_lhs => rw [hs_eq]
        simpa [hLenV4] using hCurvePer V₄ ((k₁ : ℝ) + α₁) m₁ hPosV4
      have ht_per : plCurve V₄ t = plCurve V₄ ((k₂ : ℝ) + α₂) := by
        conv_lhs => rw [ht_eq]
        simpa [hLenV4] using hCurvePer V₄ ((k₂ : ℝ) + α₂) m₂ hPosV4
      rw [hs_per, ht_per] at hxy
      let fEdge := fun k : ℕ =>
        (k,
         opfb_picV4VertsZ3.getD k (0, 0, 0),
         opfb_picV4VertsZ3.getD ((k + 1) % 286) (0, 0, 0),
         ((List.range 110).find? (fun i => opfb_v4TauFloor.getD i 0 == k)).getD 999)
      have he1_mem : fEdge k₁ ∈ opfb_edgesV4 :=
        List.mem_map_of_mem (List.mem_range.mpr hk₁_V)
      have he2_mem : fEdge k₂ ∈ opfb_edgesV4 :=
        List.mem_map_of_mem (List.mem_range.mpr hk₂_V)
      have hpair : opfb_v4PairOk (fEdge k₁) (fEdge k₂) = true :=
        List.all_eq_true.mp (List.all_eq_true.mp hAllPairsCert (fEdge k₁) he1_mem) (fEdge k₂) he2_mem
      unfold opfb_v4PairOk at hpair
      dsimp only [fEdge] at hpair
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
        decide_eq_true_eq] at hpair
      rcases hpair with (((hk_eq | hadj1) | hadj2) | hbbox) | hcross
      · 
        subst hk_eq
        have hc1 := (hV4CurveCoord k₁ α₁ hk₁_V hα₁).1
        have hc2 := (hV4CurveCoord k₁ α₂ hk₁_V hα₂).1
        rw [hc1, hc2] at hxy
        have hα_eq : α₁ = α₂ := hZ3SameEdgeAlg _ _ α₁ α₂ (hTurnAt k₁ hk₁_V).1 hxy
        left
        refine ⟨m₁ - m₂, ?_⟩
        rw [hs_eq, ht_eq, hα_eq]
        push_cast
        ring
      · 
        subst hadj1
        exact absurd hxy (hAdjNoMeet k₁ α₁ α₂ hk₁_V hα₁ hα₂)
      · 
        subst hadj2
        exact absurd hxy.symm (hAdjNoMeet k₂ α₂ α₁ hk₂_V hα₂ hα₁)
      · 
        have hc1 := (hV4CurveCoord k₁ α₁ hk₁_V hα₁).1
        have hc2 := (hV4CurveCoord k₂ α₂ hk₂_V hα₂).1
        rw [hc1, hc2] at hxy
        unfold opfb_z3Seg2DBboxDisj at hbbox
        simp only [Bool.or_eq_true] at hbbox
        rcases hbbox with hbx | hby
        · exact absurd (congrArg Prod.fst hxy)
            (h1DDisjSound _ _ _ _ α₁ α₂ hα₁.1 (le_of_lt hα₁.2) hα₂.1 (le_of_lt hα₂.2) hbx)
        · exact absurd (congrArg Prod.snd hxy)
            (h1DDisjSound _ _ _ _ α₁ α₂ hα₁.1 (le_of_lt hα₁.2) hα₂.1 (le_of_lt hα₂.2) hby)
      · 
        rcases hcross with ⟨⟨⟨⟨⟨⟨hmidX, hmidY⟩, hdetZ⟩, hidx₁_lt⟩, hfl₁⟩, hidx₂_lt⟩, hfl₂⟩
        let idx₁ := ((List.range 110).find? (fun i => opfb_v4TauFloor.getD i 0 == k₁)).getD 999
        let idx₂ := ((List.range 110).find? (fun i => opfb_v4TauFloor.getD i 0 == k₂)).getD 999
        have hc1 := (hV4CurveCoord k₁ α₁ hk₁_V hα₁).1
        have hc2 := (hV4CurveCoord k₂ α₂ hk₂_V hα₂).1
        rw [hc1, hc2] at hxy
        obtain ⟨hα₁_half, hα₂_half⟩ := hZ3MidCrossAlg _ _ _ _ α₁ α₂ hmidX hmidY hdetZ hxy
        right
        constructor
        · refine ⟨((idx₁ + 1 : ℕ) : ℤ) + 110 * m₁, ?_⟩
          rw [hV4TauShift ((idx₁ + 1 : ℕ) : ℤ) m₁]
          unfold opfb_v4Tau
          have hsub : ((idx₁ + 1 : ℕ) : ℤ) - 1 = (idx₁ : ℤ) := by omega
          have hdiv0 : (idx₁ : ℤ) / 110 = 0 := by omega
          have hmod0 : ((idx₁ : ℤ) % 110).toNat = idx₁ := by omega
          dsimp only
          rw [hsub, hdiv0, hmod0, hfl₁, hs_eq, hα₁_half]
          simp
        · refine ⟨((idx₂ + 1 : ℕ) : ℤ) + 110 * m₂, ?_⟩
          rw [hV4TauShift ((idx₂ + 1 : ℕ) : ℤ) m₂]
          unfold opfb_v4Tau
          have hsub : ((idx₂ + 1 : ℕ) : ℤ) - 1 = (idx₂ : ℤ) := by omega
          have hdiv0 : (idx₂ : ℤ) / 110 = 0 := by omega
          have hmod0 : ((idx₂ : ℤ) % 110).toNat = idx₂ := by omega
          dsimp only
          rw [hsub, hdiv0, hmod0, hfl₂, ht_eq, hα₂_half]
          simp
    have hTauNotInOpen : ∀ (j ℓ : ℤ) (s : ℝ),
        s ∈ Set.Ioo (opfb_v4Tau j) (opfb_v4Tau (j + 1)) → s ≠ opfb_v4Tau ℓ := by
      intro j ℓ s hs heq
      by_cases hle : ℓ ≤ j
      · have := hV4TauMono.monotone hle
        linarith [hs.1]
      · have hge : j + 1 ≤ ℓ := by omega
        have := hV4TauMono.monotone hge
        linarith [hs.2]
    have hV4CrossCert : opfb_v4CrossingsCert = true := by
      set_option maxRecDepth 200000 in decide
    have hTau1_110 : ∀ a : ℕ, 1 ≤ a → a ≤ 110 →
        opfb_v4Tau (a : ℤ) = (opfb_v4TauFloor.getD (a - 1) 0 : ℝ) + 1 / 2 := by
      intro a ha1 ha110
      unfold opfb_v4Tau
      have hsub : (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) := by omega
      have hdiv : ((a - 1 : ℕ) : ℤ) / 110 = 0 := by omega
      have hmod : (((a - 1 : ℕ) : ℤ) % 110).toNat = a - 1 := by omega
      dsimp only
      rw [hsub, hdiv, hmod]
      simp
    have hProjV4 : ProjectsPolygonalWith V₄ piccirilloDiagram opfb_v4Tau := by
      refine ⟨by omega, hSingleDiag, hNonDegV4, ?_, hV4TauMono, hV4TauPeriod,
        hV4TauNonInt, ?_, ?_, ?_⟩
      · 
        intro j t hxy
        rcases hMaster2D (j : ℝ) t hxy with ⟨m, hm⟩ | ⟨⟨ℓ₁, hℓ₁⟩, _⟩
        · exact ⟨m, by simpa [hLenV4] using hm⟩
        · exact absurd hℓ₁.symm (hV4TauNonInt ℓ₁ j)
      · 
        intro j k s hs t ht hxy
        rcases hMaster2D s t hxy with ⟨m, hm⟩ | ⟨⟨ℓ₁, hℓ₁⟩, _⟩
        · exact ⟨m, by simpa [hLenV4] using hm⟩
        · exact absurd hℓ₁ (hTauNotInOpen j ℓ₁ s hs)
      · 
        intro j k s hs hxy
        rcases hMaster2D s (opfb_v4Tau k) hxy with ⟨m, hm⟩ | ⟨⟨ℓ₁, hℓ₁⟩, _⟩
        · have hs_tau : s = opfb_v4Tau (k + 110 * m) := by
            rw [hV4TauShift k m]; linarith
          exact hTauNotInOpen j (k + 110 * m) s hs hs_tau
        · exact hTauNotInOpen j ℓ₁ s hs hℓ₁
      · 
        intro r
        have hr55 : r.val < 55 := by omega
        have hok := List.all_eq_true.mp hV4CrossCert r.val (List.mem_range.mpr hr55)
        unfold opfb_v4CrossingOk at hok
        have hc_eq : piccirilloDiagram[r.val]'r.isLt =
            piccirilloDiagram.getD r.val (0, 0, 0, 0, false) :=
          (List.getD_eq_getElem piccirilloDiagram (0, 0, 0, 0, false) r.isLt).symm
        let c := piccirilloDiagram.getD r.val (0, 0, 0, 0, false)
        let o_arc := crossingOverIn c
        let ku := opfb_v4TauFloor.getD (c.1 - 1) 0
        let ko := opfb_v4TauFloor.getD (o_arc - 1) 0
        let pu := opfb_picV4VertsZ3.getD ku (0, 0, 0)
        let qu := opfb_picV4VertsZ3.getD ((ku + 1) % 286) (0, 0, 0)
        let po := opfb_picV4VertsZ3.getD ko (0, 0, 0)
        let qo := opfb_picV4VertsZ3.getD ((ko + 1) % 286) (0, 0, 0)
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1_lo, hc1_hi⟩, ho_lo⟩, ho_hi⟩, hku_lt⟩, hko_lt⟩,
          hmidX⟩, hmidY⟩, hz_lt⟩, hdet_sgn⟩, hdist_all⟩
        have hu_eq : opfb_v4Tau (c.1 : ℤ) = (ku : ℝ) + 1 / 2 := hTau1_110 c.1 hc1_lo hc1_hi
        have ho_eq : opfb_v4Tau (o_arc : ℤ) = (ko : ℝ) + 1 / 2 := hTau1_110 o_arc ho_lo ho_hi
        have hhalf : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        have hcu := hV4CurveCoord ku (1 / 2) hku_lt hhalf
        have hco := hV4CurveCoord ko (1 / 2) hko_lt hhalf
        have hdu : deriv (projXY ∘ plCurve V₄) ((ku : ℝ) + 1 / 2) =
            ((qu.1 : ℝ) - pu.1, (qu.2.1 : ℝ) - pu.2.1) := by
          have hd := (hCurveDeriv V₄ (ku : ℤ) ((ku : ℝ) + 1 / 2) hPosV4
            ⟨by push_cast; linarith, by push_cast; linarith⟩).deriv
          have hkmod : ((ku : ℤ) % (V₄.length : ℤ)).toNat = ku := by
            have hku' : ku < 286 := hku_lt
            rw [hLenV4]; omega
          rw [hkmod, hLenV4, hV4GetD ku hku_lt, hV4GetD _ (Nat.mod_lt _ (by decide))] at hd
          simpa [z3ToR3, projXY, hMkR3_0, hMkR3_1, pu, qu] using hd
        have hdo : deriv (projXY ∘ plCurve V₄) ((ko : ℝ) + 1 / 2) =
            ((qo.1 : ℝ) - po.1, (qo.2.1 : ℝ) - po.2.1) := by
          have hd := (hCurveDeriv V₄ (ko : ℤ) ((ko : ℝ) + 1 / 2) hPosV4
            ⟨by push_cast; linarith, by push_cast; linarith⟩).deriv
          have hkmod : ((ko : ℤ) % (V₄.length : ℤ)).toNat = ko := by
            have hko' : ko < 286 := hko_lt
            rw [hLenV4]; omega
          rw [hkmod, hLenV4, hV4GetD ko hko_lt, hV4GetD _ (Nat.mod_lt _ (by decide))] at hd
          simpa [z3ToR3, projXY, hMkR3_0, hMkR3_1, po, qo] using hd
        dsimp only
        rw [hc_eq]
        change (let u := opfb_v4Tau (c.1 : ℤ)
          let o := opfb_v4Tau (o_arc : ℤ)
          let vo := deriv (projXY ∘ plCurve V₄) o
          let vu := deriv (projXY ∘ plCurve V₄) u
          let det := vo.1 * vu.2 - vo.2 * vu.1
          projXY (plCurve V₄ u) = projXY (plCurve V₄ o) ∧
          projZ (plCurve V₄ u) < projZ (plCurve V₄ o) ∧
          (∀ r' : Fin piccirilloDiagram.length, r' ≠ r →
            projXY (plCurve V₄ u) ≠
              projXY (plCurve V₄ (opfb_v4Tau ((piccirilloDiagram[r'.val]'r'.isLt).1 : ℤ)))) ∧
          (if crossingIsPos c then 0 < det else det < 0))
        dsimp only
        rw [hu_eq, ho_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hcu.1, hco.1]
          have hx : (pu.1 : ℝ) + qu.1 = (po.1 : ℝ) + qo.1 := by exact_mod_cast hmidX
          have hy : (pu.2.1 : ℝ) + qu.2.1 = (po.2.1 : ℝ) + qo.2.1 := by exact_mod_cast hmidY
          ext <;> dsimp <;> linarith
        · rw [hcu.2, hco.2]
          have hz : (pu.2.2 : ℝ) + qu.2.2 < (po.2.2 : ℝ) + qo.2.2 := by exact_mod_cast hz_lt
          linarith
        · intro r' hr'
          have hr'55 : r'.val < 55 := by omega
          have hr'_ne : r'.val ≠ r.val := fun h => hr' (Fin.ext h)
          have hok' := List.all_eq_true.mp hV4CrossCert r'.val (List.mem_range.mpr hr'55)
          unfold opfb_v4CrossingOk at hok'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
          have hc'1_lo : 1 ≤ (piccirilloDiagram.getD r'.val (0, 0, 0, 0, false)).1 :=
            hok'.1.1.1.1.1.1.1.1.1.1
          have hc'1_hi : (piccirilloDiagram.getD r'.val (0, 0, 0, 0, false)).1 ≤ 110 :=
            hok'.1.1.1.1.1.1.1.1.1.2
          have hku'_lt : opfb_v4TauFloor.getD ((piccirilloDiagram.getD r'.val (0, 0, 0, 0, false)).1 - 1) 0 < 286 :=
            hok'.1.1.1.1.1.1.2
          have hc'_eq : piccirilloDiagram[r'.val]'r'.isLt =
              piccirilloDiagram.getD r'.val (0, 0, 0, 0, false) :=
            (List.getD_eq_getElem piccirilloDiagram (0, 0, 0, 0, false) r'.isLt).symm
          rw [hc'_eq, hTau1_110 _ hc'1_lo hc'1_hi]
          have hcu' := (hV4CurveCoord _ (1 / 2) hku'_lt hhalf).1
          rw [hcu.1, hcu']
          have hpair_r' := List.all_eq_true.mp hdist_all r'.val (List.mem_range.mpr hr'55)
          simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hpair_r'
          rcases hpair_r' with heq_idx | (hneX | hneY)
          · exact absurd heq_idx hr'_ne
          · intro hxy'
            exact hZ3HalfSumNe _ _ _ _ hneX (congrArg Prod.fst hxy')
          · intro hxy'
            exact hZ3HalfSumNe _ _ _ _ hneY (congrArg Prod.snd hxy')
        · rw [hdo, hdu]
          dsimp only
          have hdet_sgn' : (if crossingIsPos c then
              decide ((0 : ℤ) < (qo.1 - po.1) * (qu.2.1 - pu.2.1) - (qo.2.1 - po.2.1) * (qu.1 - pu.1))
            else
              decide ((qo.1 - po.1) * (qu.2.1 - pu.2.1) - (qo.2.1 - po.2.1) * (qu.1 - pu.1) < 0)) = true :=
            hdet_sgn
          rcases Bool.eq_false_or_eq_true (crossingIsPos c) with hpos | hpos
          · rw [hpos] at hdet_sgn' ⊢
            simp only [↓reduceIte, decide_eq_true_eq] at hdet_sgn' ⊢
            have hZ : (0 : ℝ) < (((qo.1 - po.1) * (qu.2.1 - pu.2.1) -
                (qo.2.1 - po.2.1) * (qu.1 - pu.1) : ℤ) : ℝ) := by exact_mod_cast hdet_sgn'
            push_cast at hZ; linarith
          · rw [hpos] at hdet_sgn' ⊢
            simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hdet_sgn' ⊢
            have hZ : (((qo.1 - po.1) * (qu.2.1 - pu.2.1) -
                (qo.2.1 - po.2.1) * (qu.1 - pu.1) : ℤ) : ℝ) < 0 := by exact_mod_cast hdet_sgn'
            push_cast at hZ; linarith
    
    have hV4MaxXCert : opfb_picV4VertsZ3.all (fun v => decide (v.1 ≤ 328)) = true := by
      set_option maxRecDepth 200000 in decide
    have hV4VertX : ∀ k < 286, (opfb_picV4VertsZ3.getD k (0, 0, 0)).1 ≤ 328 := by
      intro k hk
      have hmem : opfb_picV4VertsZ3.getD k (0, 0, 0) ∈ opfb_picV4VertsZ3 := by
        rw [List.getD_eq_getElem _ _ (by omega : k < opfb_picV4VertsZ3.length)]
        exact List.getElem_mem _
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hV4MaxXCert _ hmem)
    have hTau1_pos : 0 < opfb_v4Tau 1 := by
      rw [show (1 : ℤ) = (1 : ℕ) from rfl, hTau1_110 1 (by decide) (by decide)]
      have : opfb_v4TauFloor.getD 0 0 = 7 := by decide
      rw [this]; norm_num
    have hTau110_lt : opfb_v4Tau 110 < (P_raw₂.vertices.length : ℝ) := by
      change opfb_v4Tau ((110 : ℕ) : ℤ) < (V₄.length : ℝ)
      rw [hTau1_110 110 (by decide) (by decide), hLenV4]
      have : opfb_v4TauFloor.getD 109 0 = 285 := by decide
      rw [this]; norm_num
    have hTau72_lt : opfb_v4Tau 72 < ((197 : ℕ) : ℝ) := by
      change opfb_v4Tau ((72 : ℕ) : ℤ) < ((197 : ℕ) : ℝ)
      rw [hTau1_110 72 (by decide) (by decide)]
      have : opfb_v4TauFloor.getD 71 0 = 191 := by decide
      rw [this]; norm_num
    have hTau73_gt : ((197 : ℕ) : ℝ) + 1 < opfb_v4Tau 73 := by
      change ((197 : ℕ) : ℝ) + 1 < opfb_v4Tau ((73 : ℕ) : ℤ)
      rw [hTau1_110 73 (by decide) (by decide)]
      have : opfb_v4TauFloor.getD 72 0 = 202 := by decide
      rw [this]; norm_num
    have hv197 : opfb_picV4VertsZ3.getD 197 (0, 0, 0) = (328, -16, 0) := by decide
    have hv198 : opfb_picV4VertsZ3.getD 198 (0, 0, 0) = (328, 280, 0) := by decide
    have hp_bot_v4 : projXY (plCurve V₄ ((197 : ℕ) : ℝ)) = (328, -16) := by
      have h := (hV4CurveCoord 197 0 (by decide) ⟨le_rfl, zero_lt_one⟩).1
      rw [hv197] at h
      norm_num at h
      exact h
    have hp_top_v4 : projXY (plCurve V₄ (((197 : ℕ) : ℝ) + 1)) = (328, 280) := by
      have hcast : ((197 : ℕ) : ℝ) + 1 = ((198 : ℕ) : ℝ) + 0 := by norm_num
      rw [hcast]
      have h := (hV4CurveCoord 198 0 (by decide) ⟨le_rfl, zero_lt_one⟩).1
      rw [hv198] at h
      norm_num at h ⊢
      exact h
    refine ⟨P_raw₂, hDelta_pic_raw₂, hSimp_raw₂, opfb_v4Tau, 197, 132, 60, hProjV4,
      hTau1_pos, hTau110_lt, hTau72_lt, hTau73_gt, by norm_num, ?_, ?_, ?_⟩
    · change (projXY (plCurve V₄ ((197 : ℕ) : ℝ))).2 < 132 - 60
      rw [hp_bot_v4]; norm_num
    · change 132 + 60 < (projXY (plCurve V₄ (((197 : ℕ) : ℝ) + 1))).2
      rw [hp_top_v4]; norm_num
    · dsimp only
      intro α hα _ x hx hmem
      change (x, _) ∈ projXY '' P_raw₂.image at hmem
      rcases hmem with ⟨y, ⟨s, _, rfl⟩, hy_xy⟩
      obtain ⟨k, β, m, hk_V, hβ, hs_eq, _⟩ := hCurveDecomp V₄ s hPosV4
      rw [hLenV4] at hk_V hs_eq
      have hs_per : plCurve V₄ s = plCurve V₄ ((k : ℝ) + β) := by
        conv_lhs => rw [hs_eq]
        simpa [hLenV4] using hCurvePer V₄ ((k : ℝ) + β) m hPosV4
      rw [hs_per] at hy_xy
      have hsc := (hV4CurveCoord k β hk_V hβ).1
      rw [hsc] at hy_xy
      have hx_eq : (1 - β) * ((opfb_picV4VertsZ3.getD k (0, 0, 0)).1 : ℝ) +
          β * ((opfb_picV4VertsZ3.getD ((k + 1) % 286) (0, 0, 0)).1 : ℝ) = x :=
        congrArg Prod.fst hy_xy
      have hv0 : ((opfb_picV4VertsZ3.getD k (0, 0, 0)).1 : ℝ) ≤ 328 :=
        by exact_mod_cast hV4VertX k hk_V
      have hv1 : ((opfb_picV4VertsZ3.getD ((k + 1) % 286) (0, 0, 0)).1 : ℝ) ≤ 328 :=
        by exact_mod_cast hV4VertX ((k + 1) % 286) (Nat.mod_lt _ (by decide))
      have hx_le : x ≤ 328 := by
        have h1m : 0 ≤ 1 - β := by linarith [hβ.2]
        have hβ0 : 0 ≤ β := hβ.1
        have h1 : (1 - β) * ((opfb_picV4VertsZ3.getD k (0, 0, 0)).1 : ℝ) ≤ (1 - β) * 328 :=
          mul_le_mul_of_nonneg_left hv0 h1m
        have h2 : β * ((opfb_picV4VertsZ3.getD ((k + 1) % 286) (0, 0, 0)).1 : ℝ) ≤ β * 328 :=
          mul_le_mul_of_nonneg_left hv1 hβ0
        linarith
      have hq1 : ((1 - α) • projXY (plCurve P_raw₂.vertices ((197 : ℕ) : ℝ)) +
          α • projXY (plCurve P_raw₂.vertices (((197 : ℕ) : ℝ) + 1))).1 = 328 := by
        change ((1 - α) • projXY (plCurve V₄ ((197 : ℕ) : ℝ)) +
          α • projXY (plCurve V₄ (((197 : ℕ) : ℝ) + 1))).1 = 328
        rw [hp_bot_v4, hp_top_v4]
        simp; ring
      rw [hq1] at hx
      linarith
  · 
    intro P_raw hRaw
    rcases hRaw with ⟨hSimp_raw, τ, k₀, y_mid, η₀,
      hProj_raw, hTau1, hTau110, hK0_lo, hK0_hi, hEta0, hBot0, hTop0, hRay0⟩
    let N₀ : ℕ := P_raw.vertices.length
    have h3_N₀ : 3 ≤ N₀ := P_raw.three_le
    have hPos_N₀ : 0 < N₀ := by omega
    have hLenDiag : piccirilloDiagram.length = 55 := by decide
    
    let v_ymid : R3 := BraidClosure.mkR3 0 (-y_mid) 0
    let T_shift : R3 →ᵃ[ℝ] R3 := {
      toFun := fun x => x + v_ymid
      linear := LinearMap.id
      map_vadd' := fun p v => by simp [vadd_eq_add, add_assoc, add_left_comm]
    }
    have hT_apply : ∀ x : R3, T_shift x = x + v_ymid := fun _ => rfl
    have hDet_shift : 0 < LinearMap.det T_shift.linear := by
      change 0 < LinearMap.det (LinearMap.id : R3 →ₗ[ℝ] R3)
      rw [LinearMap.det_id]
      exact zero_lt_one
    obtain ⟨P_cen, hCen_verts, hSimp_cen, hDelta_raw_cen⟩ :=
      pl_gl3_pos_affine_delta_equiv P_raw hSimp_raw T_shift hDet_shift
    let V : List R3 := P_cen.vertices
    have hLenV : V.length = N₀ := by simp [V, hCen_verts, N₀]
    have hPosV : 0 < V.length := by omega
    have hVGetD : ∀ k < N₀, V.getD k 0 = P_raw.vertices.getD k 0 + v_ymid := by
      intro k hk
      have hkV : k < V.length := by omega
      have hkR : k < P_raw.vertices.length := hk
      rw [List.getD_eq_getElem V 0 hkV, List.getD_eq_getElem P_raw.vertices 0 hkR]
      simp only [V, hCen_verts, List.getElem_map, hT_apply]
    have hCurveCen : ∀ t : ℝ, plCurve V t = plCurve P_raw.vertices t + v_ymid := by
      intro t
      obtain ⟨k, α, m, hk_V, hα, ht_eq, hcurvV⟩ := hCurveDecomp V t hPosV
      rw [hLenV] at hk_V ht_eq
      have hcurvR : plCurve P_raw.vertices t =
          (1 - α) • P_raw.vertices.getD k 0 + α • P_raw.vertices.getD ((k + 1) % N₀) 0 := by
        conv_lhs => rw [ht_eq]
        rw [show (N₀ : ℝ) = (P_raw.vertices.length : ℝ) from rfl,
          hCurvePer P_raw.vertices ((k : ℝ) + α) m hPos_N₀,
          hCurveIco P_raw.vertices k α hPos_N₀ hk_V hα]
      rw [hcurvV, hLenV, hcurvR, hVGetD k hk_V, hVGetD ((k + 1) % N₀) (Nat.mod_lt _ hPos_N₀)]
      apply hR3_ext <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have hXY_cen : ∀ t : ℝ, projXY (plCurve V t) =
        ((projXY (plCurve P_raw.vertices t)).1, (projXY (plCurve P_raw.vertices t)).2 - y_mid) := by
      intro t
      rw [hCurveCen t]
      ext
      · simp [projXY, v_ymid, hMkR3_0]
      · simp [projXY, v_ymid, hMkR3_1]; ring
    have hZ_cen : ∀ t : ℝ, projZ (plCurve V t) = projZ (plCurve P_raw.vertices t) := by
      intro t
      rw [hCurveCen t]
      simp [projZ, v_ymid, hMkR3_2]
    have hXY_cen_iff : ∀ s t : ℝ,
        projXY (plCurve V s) = projXY (plCurve V t) ↔
          projXY (plCurve P_raw.vertices s) = projXY (plCurve P_raw.vertices t) := by
      intro s t
      rw [hXY_cen s, hXY_cen t, Prod.mk.injEq]
      refine ⟨fun ⟨h1, h2⟩ => Prod.ext h1 (by linarith),
        fun h => ⟨congrArg Prod.fst h, by rw [h]⟩⟩
    have hDeriv_cen : ∀ t : ℝ, (∀ z : ℤ, t ≠ (z : ℝ)) →
        deriv (projXY ∘ plCurve V) t = deriv (projXY ∘ plCurve P_raw.vertices) t := by
      intro t hNonInt
      let j : ℤ := Int.floor t
      have ht_oo : t ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1) := by
        refine ⟨lt_of_le_of_ne (Int.floor_le t) (hNonInt j).symm, Int.lt_floor_add_one t⟩
      have hdV := (hCurveDeriv V j t hPosV ht_oo).deriv
      have hdR := (hCurveDeriv P_raw.vertices j t hPos_N₀ ht_oo).deriv
      rw [hdV, hdR, hLenV]
      have hk_lt : (j % (N₀ : ℤ)).toNat < N₀ := by
        have hposZ : (0 : ℤ) < (N₀ : ℤ) := by exact_mod_cast hPos_N₀
        have := Int.emod_nonneg j (ne_of_gt hposZ)
        have := Int.emod_lt_of_pos j hposZ
        omega
      change (let k := (j % (N₀ : ℤ)).toNat
        let p := projXY (V.getD k 0)
        let q := projXY (V.getD ((k + 1) % N₀) 0)
        (q.1 - p.1, q.2 - p.2)) = _
      dsimp only
      rw [hVGetD _ hk_lt, hVGetD _ (Nat.mod_lt _ hPos_N₀)]
      ext <;> simp [projXY, v_ymid, hMkR3_0, hMkR3_1] <;> ring
    have hProj_cen : ProjectsPolygonalWith V piccirilloDiagram τ := by
      rcases hProj_raw with ⟨_, hSingle, hNonDeg0, hVtx0, hMono0, hPer0, hNonInt0, hOpen0, hVs0, hCr0⟩
      refine ⟨by omega, hSingle, ?_, ?_, hMono0, ?_, hNonInt0, ?_, ?_, ?_⟩
      · intro k
        have hkR : k.val < N₀ := by omega
        have hk1R : (k.val + 1) % N₀ < N₀ := Nat.mod_lt _ hPos_N₀
        have heq1 : V[k.val]'k.isLt = V.getD k.val 0 := (List.getD_eq_getElem V 0 k.isLt).symm
        have heq2 : V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            V.getD ((k.val + 1) % N₀) 0 := by
          rw [← List.getD_eq_getElem V 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
          exact congrArg (fun m => V.getD ((k.val + 1) % m) 0) hLenV
        rw [heq1, heq2, ← hCurveNat V k.val hPosV (by omega),
          ← hCurveNat V ((k.val + 1) % N₀) hPosV (by omega),
          ne_eq, hXY_cen_iff, ← ne_eq, hCurveNat P_raw.vertices _ hPos_N₀ hk1R,
          hCurveNat P_raw.vertices _ hPos_N₀ hkR,
          List.getD_eq_getElem _ 0 hk1R, List.getD_eq_getElem _ 0 hkR]
        exact hNonDeg0 ⟨k.val, hkR⟩
      · intro j t hxy
        rw [hXY_cen_iff] at hxy
        rw [hLenV]
        exact hVtx0 j t hxy
      · intro k
        rw [hLenV]
        exact hPer0 k
      · intro j k s hs t ht hxy
        rw [hXY_cen_iff] at hxy
        rw [hLenV]
        exact hOpen0 j k s hs t ht hxy
      · intro j k s hs
        rw [ne_eq, hXY_cen_iff]
        exact hVs0 j k s hs
      · intro r
        have hc0 := hCr0 r
        dsimp only at hc0 ⊢
        let c := piccirilloDiagram[r.val]'r.isLt
        rw [hDeriv_cen (τ (crossingOverIn c : ℤ)) (hNonInt0 (crossingOverIn c : ℤ)),
          hDeriv_cen (τ (c.1 : ℤ)) (hNonInt0 (c.1 : ℤ)),
          hXY_cen_iff, hZ_cen, hZ_cen]
        refine ⟨hc0.1, hc0.2.1, ?_, hc0.2.2.2⟩
        intro r' hr'
        rw [ne_eq, hXY_cen_iff]
        exact hc0.2.2.1 r' hr'
    let p_bot_cen := projXY (plCurve V (k₀ : ℝ))
    let p_top_cen := projXY (plCurve V ((k₀ : ℝ) + 1))
    have hBot_cen : p_bot_cen.2 < -η₀ := by
      dsimp [p_bot_cen]; rw [hXY_cen]; dsimp; linarith [hBot0]
    have hTop_cen : η₀ < p_top_cen.2 := by
      dsimp [p_top_cen]; rw [hXY_cen]; dsimp; linarith [hTop0]
    have hRay_cen : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let q := (1 - α) • p_bot_cen + α • p_top_cen
        q.2 ∈ Set.Icc (-η₀) η₀ →
        ∀ x : ℝ, q.1 < x → (x, q.2) ∉ projXY '' P_cen.image := by
      dsimp only
      intro α hα hq2 x hx hmem
      let p_bot₀ := projXY (plCurve P_raw.vertices (k₀ : ℝ))
      let p_top₀ := projXY (plCurve P_raw.vertices ((k₀ : ℝ) + 1))
      let q₀ := (1 - α) • p_bot₀ + α • p_top₀
      have hq_rel1 : ((1 - α) • p_bot_cen + α • p_top_cen).1 = q₀.1 := by
        dsimp [p_bot_cen, p_top_cen, q₀, p_bot₀, p_top₀]
        rw [hXY_cen, hXY_cen]
      have hq_rel2 : ((1 - α) • p_bot_cen + α • p_top_cen).2 = q₀.2 - y_mid := by
        dsimp [p_bot_cen, p_top_cen, q₀, p_bot₀, p_top₀]
        rw [hXY_cen, hXY_cen]; dsimp; ring
      have hq0_band : q₀.2 ∈ Set.Icc (y_mid - η₀) (y_mid + η₀) := by
        rcases hq2 with ⟨hlo, hhi⟩
        rw [hq_rel2] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      rw [hq_rel1] at hx
      apply hRay0 α hα hq0_band x hx
      rcases hmem with ⟨y, ⟨s, hs, rfl⟩, hy_xy⟩
      change s ∈ Set.Ico 0 (V.length : ℝ) at hs
      rw [hLenV] at hs
      refine ⟨plCurve P_raw.vertices s, ⟨s, hs, rfl⟩, ?_⟩
      change projXY (plCurve V s) = (x, _) at hy_xy
      rw [hXY_cen s, hq_rel2] at hy_xy
      obtain ⟨hx_s, hy_s⟩ := Prod.mk.inj hy_xy
      exact Prod.ext hx_s (by dsimp [q₀, p_bot₀, p_top₀] at hy_s ⊢; linarith)
    
    have hUnifLen : ∀ M : ℕ, (opfb_unifSubdivVerts V M).length = M * N₀ := by
      intro M; simp [opfb_unifSubdivVerts, hLenV]
    have hUnifGetD : ∀ (M m : ℕ), m < M * N₀ →
        (opfb_unifSubdivVerts V M).getD m 0 = plCurve V ((m : ℝ) / (M : ℝ)) := by
      intro M m hm
      have hm' : m < (opfb_unifSubdivVerts V M).length := by rw [hUnifLen]; exact hm
      rw [List.getD_eq_getElem _ 0 hm']
      simp [opfb_unifSubdivVerts]
    have hGridFrac : ∀ (M i j : ℕ), 1 ≤ M → i < N₀ → j ≤ M →
        plCurve V (((M * i + j : ℕ) : ℝ) / (M : ℝ)) =
          (1 - (j : ℝ) / (M : ℝ)) • V.getD i 0 +
            ((j : ℝ) / (M : ℝ)) • V.getD ((i + 1) % N₀) 0 := by
      intro M i j hM hi hj
      have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hMR_ne : (M : ℝ) ≠ 0 := ne_of_gt hMR_pos
      by_cases hj_lt : j < M
      · have hdiv : (((M * i + j : ℕ) : ℝ) / (M : ℝ)) = (i : ℝ) + (j : ℝ) / (M : ℝ) := by
          push_cast; field_simp
        have hmem : (j : ℝ) / (M : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨div_nonneg (Nat.cast_nonneg j) (le_of_lt hMR_pos),
            (div_lt_one hMR_pos).mpr (Nat.cast_lt.mpr hj_lt)⟩
        rw [hdiv, hCurveIco V i ((j : ℝ) / (M : ℝ)) hPosV (by omega) hmem, hLenV]
      · have hj_eq : j = M := by omega
        rw [hj_eq]
        have hdiv : (((M * i + M : ℕ) : ℝ) / (M : ℝ)) = (i : ℝ) + 1 := by
          push_cast; field_simp
        rw [hdiv, hCurveSucc V i hPosV (by omega), hLenV, div_self hMR_ne]
        simp
    have hUnifCurve : ∀ (M : ℕ) (u : ℝ), 1 ≤ M →
        plCurve (opfb_unifSubdivVerts V M) u = plCurve V (u / (M : ℝ)) := by
      intro M u hM
      have hMN_pos : 0 < (opfb_unifSubdivVerts V M).length := by
        rw [hUnifLen]; exact Nat.mul_pos hM hPos_N₀
      have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hMR_ne : (M : ℝ) ≠ 0 := ne_of_gt hMR_pos
      obtain ⟨m, α₁, q_per, hm_lt, hα₁, hu_eq, hcurvM⟩ :=
        hCurveDecomp (opfb_unifSubdivVerts V M) u hMN_pos
      rw [hUnifLen] at hm_lt hu_eq hcurvM
      let i : ℕ := m / M
      let j : ℕ := m % M
      have hi_lt : i < N₀ := Nat.div_lt_of_lt_mul hm_lt
      have hj_lt : j < M := Nat.mod_lt m hM
      have hm_decomp : M * i + j = m := Nat.div_add_mod m M
      have hget_m : (opfb_unifSubdivVerts V M).getD m 0 =
          (1 - (j : ℝ) / (M : ℝ)) • V.getD i 0 +
            ((j : ℝ) / (M : ℝ)) • V.getD ((i + 1) % N₀) 0 := by
        rw [hUnifGetD M m hm_lt, ← hm_decomp]
        exact hGridFrac M i j hM hi_lt (le_of_lt hj_lt)
      have hget_m1 : (opfb_unifSubdivVerts V M).getD ((m + 1) % (M * N₀)) 0 =
          (1 - ((j + 1 : ℕ) : ℝ) / (M : ℝ)) • V.getD i 0 +
            (((j + 1 : ℕ) : ℝ) / (M : ℝ)) • V.getD ((i + 1) % N₀) 0 := by
        by_cases hm1 : m + 1 < M * N₀
        · rw [Nat.mod_eq_of_lt hm1, hUnifGetD M (m + 1) hm1]
          have hm1_eq : m + 1 = M * i + (j + 1) := by omega
          rw [hm1_eq]
          exact hGridFrac M i (j + 1) hM hi_lt (by omega)
        · have hm1_eq : m + 1 = M * N₀ := by omega
          have hj1_eq : j + 1 = M := by nlinarith
          have hi1_eq : i + 1 = N₀ := by nlinarith
          rw [hm1_eq, Nat.mod_self, hUnifGetD M 0 (Nat.mul_pos hM hPos_N₀)]
          have h0 : plCurve V ((0 : ℕ) / (M : ℝ)) = V.getD 0 0 := by
            simpa using hCurveNat V 0 hPosV hPosV
          rw [h0, hi1_eq, Nat.mod_self, hj1_eq, div_self hMR_ne]
          simp
      let β : ℝ := ((j : ℝ) + α₁) / (M : ℝ)
      have hβ_mem : β ∈ Set.Ico (0 : ℝ) 1 := by
        dsimp [β]
        refine ⟨div_nonneg (by linarith [hα₁.1, Nat.cast_nonneg (α := ℝ) j]) (le_of_lt hMR_pos), ?_⟩
        rw [div_lt_one hMR_pos]
        have hj1_le : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hj_lt
        linarith [hα₁.2]
      have hu_div : u / (M : ℝ) = ((i : ℝ) + β) + (q_per : ℝ) * (V.length : ℝ) := by
        rw [hu_eq, hLenV]
        have hmR : (m : ℝ) = (M : ℝ) * (i : ℝ) + (j : ℝ) := by exact_mod_cast hm_decomp.symm
        rw [hmR]
        dsimp [β]
        push_cast
        field_simp
        ring
      have hcurvV : plCurve V (u / (M : ℝ)) =
          (1 - β) • V.getD i 0 + β • V.getD ((i + 1) % N₀) 0 := by
        rw [hu_div, hCurvePer V ((i : ℝ) + β) q_per hPosV,
          hCurveIco V i β hPosV (by omega) hβ_mem, hLenV]
      rw [hcurvM, hget_m, hget_m1, hcurvV]
      dsimp [β]
      apply hR3_ext <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
         push_cast; field_simp; ring)
    
    have hPrimeSel : ∀ (M_min K : ℕ) (r : Fin K → ℝ),
        (∀ i : Fin K, ∀ z : ℤ, r i ≠ (z : ℝ)) →
        ∃ M : ℕ, Nat.Prime M ∧ M_min ≤ M ∧ ∀ i : Fin K, ∀ z : ℤ, (M : ℝ) * r i ≠ (z : ℝ) := by
      intro M_min K r hNonInt
      let nextP : ℕ → ℕ := fun b => Classical.choose (Nat.exists_infinite_primes b)
      have hNextP : ∀ b : ℕ, b ≤ nextP b ∧ Nat.Prime (nextP b) :=
        fun b => Classical.choose_spec (Nat.exists_infinite_primes b)
      let pSeq : ℕ → ℕ := fun s => Nat.rec (nextP M_min) (fun _ prev => nextP (prev + 1)) s
      have hpSeq_ge : ∀ s : ℕ, M_min ≤ pSeq s := by
        intro s
        induction s with
        | zero => exact (hNextP M_min).1
        | succ s ih => exact le_trans ih (le_trans (Nat.le_succ _) (hNextP (pSeq s + 1)).1)
      have hpSeq_prime : ∀ s : ℕ, Nat.Prime (pSeq s) := by
        intro s
        cases s with
        | zero => exact (hNextP M_min).2
        | succ s => exact (hNextP (pSeq s + 1)).2
      have hpSeq_mono : StrictMono pSeq :=
        strictMono_nat_of_lt_succ (fun s => (hNextP (pSeq s + 1)).1)
      let P_cand : Finset ℕ := (Finset.range (K + 1)).image pSeq
      have hCardP : P_cand.card = K + 1 := by
        rw [Finset.card_image_of_injective _ hpSeq_mono.injective, Finset.card_range]
      classical
      let Bad : Fin K → Finset ℕ := fun i =>
        P_cand.filter (fun p => ∃ z : ℤ, (p : ℝ) * r i = (z : ℝ))
      have hBadLe1 : ∀ i : Fin K, (Bad i).card ≤ 1 := by
        intro i
        rw [Finset.card_le_one]
        intro p hp q hq
        by_contra hpq
        rcases Finset.mem_filter.mp hp with ⟨hp_in, a, ha⟩
        rcases Finset.mem_filter.mp hq with ⟨hq_in, b, hb⟩
        rcases Finset.mem_image.mp hp_in with ⟨sp, _, hp_eq⟩
        rcases Finset.mem_image.mp hq_in with ⟨sq, _, hq_eq⟩
        have hp_prime : Nat.Prime p := hp_eq ▸ hpSeq_prime sp
        have hq_prime : Nat.Prime q := hq_eq ▸ hpSeq_prime sq
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
        obtain ⟨u, v, huv⟩ := hcop.isCoprime
        have hbezR : (1 : ℝ) = (p : ℝ) * (u : ℝ) + (q : ℝ) * (v : ℝ) := by
          have hbez : (1 : ℤ) = (p : ℤ) * u + (q : ℤ) * v := by linarith
          exact_mod_cast hbez
        let z₀ : ℤ := u * a + v * b
        have hr_int : r i = (z₀ : ℝ) := by
          calc r i = 1 * r i := (one_mul _).symm
            _ = ((p : ℝ) * (u : ℝ) + (q : ℝ) * (v : ℝ)) * r i := by rw [← hbezR]
            _ = (u : ℝ) * ((p : ℝ) * r i) + (v : ℝ) * ((q : ℝ) * r i) := by ring
            _ = (u : ℝ) * (a : ℝ) + (v : ℝ) * (b : ℝ) := by rw [ha, hb]
            _ = (z₀ : ℝ) := by dsimp [z₀]; push_cast; ring
        exact hNonInt i z₀ hr_int
      have hCardLt : (Finset.univ.biUnion Bad).card < P_cand.card := by
        calc (Finset.univ.biUnion Bad).card
            ≤ ∑ i : Fin K, (Bad i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin K, 1 := Finset.sum_le_sum (fun i _ => hBadLe1 i)
          _ = K := by simp
          _ < K + 1 := Nat.lt_succ_self K
          _ = P_cand.card := hCardP.symm
      obtain ⟨M, hM_in, hM_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hCardLt
      rcases Finset.mem_image.mp hM_in with ⟨sM, _, rfl⟩
      refine ⟨pSeq sM, hpSeq_prime sM, hpSeq_ge sM, ?_⟩
      intro i z hz
      apply hM_not
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hM_in, z, hz⟩⟩
    
    have hTauMono : StrictMono τ := hProj_cen.2.2.2.2.1
    have hTauNonInt : ∀ k j : ℤ, τ k ≠ (j : ℝ) := hProj_cen.2.2.2.2.2.2.1
    have hTauStep110 : ∀ k : ℤ, τ (k + 110) = τ k + (N₀ : ℝ) := by
      intro k
      have h := hProj_cen.2.2.2.2.2.1 k
      rw [hLenDiag, hLenV] at h
      simpa using h
    have hTauShiftNat : ∀ (k : ℤ) (d : ℕ), τ (k + 110 * (d : ℤ)) = τ k + (d : ℝ) * (N₀ : ℝ) := by
      intro k d
      induction d with
      | zero => simp
      | succ d ih =>
          have hrew : k + 110 * ((d + 1 : ℕ) : ℤ) = (k + 110 * (d : ℤ)) + 110 := by
            push_cast; ring
          rw [hrew, hTauStep110, ih]
          push_cast; ring
    have hTauShiftZ : ∀ (k q : ℤ), τ (k + 110 * q) = τ k + (q : ℝ) * (N₀ : ℝ) := by
      intro k q
      cases q with
      | ofNat d => exact hTauShiftNat k d
      | negSucc d =>
          have h1 := hTauShiftNat (k + 110 * Int.negSucc d) (d + 1)
          have hrew : (k + 110 * Int.negSucc d) + 110 * ((d + 1 : ℕ) : ℤ) = k := by omega
          rw [hrew] at h1
          have hcast : (Int.negSucc d : ℝ) = -(((d + 1 : ℕ) : ℝ)) := by push_cast; ring
          rw [hcast]
          linarith
    obtain ⟨m_gap, _, hGapMin⟩ :=
      Finset.exists_min_image (Finset.range 110) (fun m : ℕ => τ ((m : ℤ) + 1) - τ (m : ℤ))
        ⟨0, Finset.mem_range.mpr (by decide)⟩
    let Δτ_min : ℝ := τ ((m_gap : ℤ) + 1) - τ (m_gap : ℤ)
    have hΔτ_pos : 0 < Δτ_min := by
      dsimp [Δτ_min]
      linarith [hTauMono (by omega : (m_gap : ℤ) < (m_gap : ℤ) + 1)]
    have hΔτ_le : ∀ k : ℤ, Δτ_min ≤ τ (k + 1) - τ k := by
      intro k
      let q : ℤ := k / 110
      let rem : ℕ := (k % 110).toNat
      have hr0 : 0 ≤ k % 110 := Int.emod_nonneg k (by decide)
      have hr110 : k % 110 < 110 := Int.emod_lt_of_pos k (by decide)
      have hrem_lt : rem < 110 := by omega
      have hk_eq : k = (rem : ℤ) + 110 * q := by
        have hremZ : (rem : ℤ) = k % 110 := Int.toNat_of_nonneg hr0
        have := (Int.mul_ediv_add_emod k 110).symm
        omega
      have hk1_eq : k + 1 = ((rem : ℤ) + 1) + 110 * q := by linarith
      have hdiff_eq : τ (k + 1) - τ k = τ ((rem : ℤ) + 1) - τ (rem : ℤ) := by
        conv_lhs => rw [hk1_eq, hk_eq]
        rw [hTauShiftZ ((rem : ℤ) + 1) q, hTauShiftZ (rem : ℤ) q]
        ring
      rw [hdiff_eq]
      exact hGapMin rem (List.mem_toFinset.mp (by simpa using hrem_lt))
    have hTau73_le_110 : τ 73 ≤ τ 110 := hTauMono.monotone (by decide)
    have hk0_succ_lt : k₀ + 1 < N₀ := by
      have hR : ((k₀ + 1 : ℕ) : ℝ) < (N₀ : ℝ) := by push_cast; linarith
      exact Nat.cast_lt.mp hR
    have hk0_lt : k₀ < N₀ := by omega
    have hEdgeK0 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        projXY (plCurve V ((k₀ : ℝ) + α)) = (1 - α) • p_bot_cen + α • p_top_cen := by
      intro α hα
      by_cases hα1 : α < 1
      · have hc := hCurveIco V k₀ α hPosV (by omega) ⟨hα.1, hα1⟩
        have hb : plCurve V (k₀ : ℝ) = V.getD k₀ 0 := hCurveNat V k₀ hPosV (by omega)
        have ht : plCurve V ((k₀ : ℝ) + 1) = V.getD ((k₀ + 1) % V.length) 0 :=
          hCurveSucc V k₀ hPosV (by omega)
        dsimp [p_bot_cen, p_top_cen]
        rw [hc, hb, ht]
        ext <;> simp [projXY]
      · have hα_eq : α = 1 := by linarith [hα.2]
        subst hα_eq
        dsimp [p_bot_cen, p_top_cen]; simp
    have hSpanY_pos : 0 < p_top_cen.2 - p_bot_cen.2 := by linarith [hEta0, hBot_cen, hTop_cen]
    let α_star : ℝ := (-p_bot_cen.2) / (p_top_cen.2 - p_bot_cen.2)
    have hα_star_oo : α_star ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [α_star]
      refine ⟨div_pos (by linarith [hEta0, hBot_cen]) hSpanY_pos,
        (div_lt_one hSpanY_pos).mpr (by linarith [hEta0, hTop_cen])⟩
    let t_star : ℝ := (k₀ : ℝ) + α_star
    have ht_star_nonint : ∀ z : ℤ, t_star ≠ (z : ℝ) := by
      intro z hz
      have hlo : ((k₀ : ℤ) : ℝ) < (z : ℝ) := by dsimp [t_star] at hz; push_cast; linarith [hα_star_oo.1]
      have hhi : (z : ℝ) < ((k₀ + 1 : ℤ) : ℝ) := by dsimp [t_star] at hz; push_cast; linarith [hα_star_oo.2]
      have hz1 : (k₀ : ℤ) < z := Int.cast_lt.mp hlo
      have hz2 : z < (k₀ : ℤ) + 1 := Int.cast_lt.mp hhi
      omega
    have ht_star_y0 : (projXY (plCurve V t_star)).2 = 0 := by
      dsimp [t_star]
      rw [hEdgeK0 α_star ⟨le_of_lt hα_star_oo.1, le_of_lt hα_star_oo.2⟩]
      dsimp [α_star]
      have hne : p_top_cen.2 - p_bot_cen.2 ≠ 0 := ne_of_gt hSpanY_pos
      field_simp; ring
    have hk0_gap_lo : 0 < (k₀ : ℝ) - τ 72 := by linarith [hK0_lo]
    have hk0_gap_hi : 0 < τ 73 - ((k₀ : ℝ) + 1) := by linarith [hK0_hi]
    let B_min : ℝ := max 880 (max (10 / Δτ_min)
      (max (4 / ((k₀ : ℝ) - τ 72)) (4 / (τ 73 - ((k₀ : ℝ) + 1)))))
    obtain ⟨M_min, hM_min_gt⟩ := exists_nat_gt B_min
    have hB1 : (880 : ℝ) < (M_min : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_min_gt
    have hB234 := lt_of_le_of_lt (le_max_right _ _) hM_min_gt
    have hB2 : 10 / Δτ_min < (M_min : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB234
    have hB34 := lt_of_le_of_lt (le_max_right _ _) hB234
    have hB3 : 4 / ((k₀ : ℝ) - τ 72) < (M_min : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB34
    have hB4 : 4 / (τ 73 - ((k₀ : ℝ) + 1)) < (M_min : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB34
    have hM_min_880 : 880 ≤ M_min := by
      have : 880 < M_min := Nat.cast_lt.mp hB1; omega
    let r_targets : Fin 111 → ℝ := fun i => if i.val = 0 then t_star else τ (i.val : ℤ)
    have hr_nonint : ∀ i : Fin 111, ∀ z : ℤ, r_targets i ≠ (z : ℝ) := by
      intro i z
      dsimp [r_targets]
      split_ifs with hi0
      · exact ht_star_nonint z
      · exact hTauNonInt (i.val : ℤ) z
    obtain ⟨M, _, hM_ge_min, hM_avoid⟩ := hPrimeSel M_min 111 r_targets hr_nonint
    have hM_880 : 880 ≤ M := le_trans hM_min_880 hM_ge_min
    have hM_1 : 1 ≤ M := by omega
    have hMR_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hMR_ne : (M : ℝ) ≠ 0 := ne_of_gt hMR_pos
    have hMR_ge : (M_min : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM_ge_min
    let V_sub : List R3 := opfb_unifSubdivVerts V M
    let N : ℕ := V_sub.length
    have hLenSub : N = M * N₀ := hUnifLen M
    have h880_N : 880 ≤ N := by nlinarith
    have h3_N : 3 ≤ N := by omega
    let P_sub : PLKnot := ⟨V_sub, h3_N⟩
    have hSimp_sub : P_sub.IsSimple := by
      intro s t hs ht heq
      change s ∈ Set.Ico 0 (N : ℝ) at hs
      change t ∈ Set.Ico 0 (N : ℝ) at ht
      change plCurve V_sub s = plCurve V_sub t at heq
      rw [hUnifCurve M s hM_1, hUnifCurve M t hM_1] at heq
      have hs_div : s / (M : ℝ) ∈ Set.Ico (0 : ℝ) (P_cen.vertices.length : ℝ) := by
        refine ⟨div_nonneg hs.1 (le_of_lt hMR_pos), ?_⟩
        rw [div_lt_iff₀ hMR_pos]
        have : (N : ℝ) = (P_cen.vertices.length : ℝ) * (M : ℝ) := by
          rw [hLenSub, hLenV]; push_cast; ring
        linarith [hs.2]
      have ht_div : t / (M : ℝ) ∈ Set.Ico (0 : ℝ) (P_cen.vertices.length : ℝ) := by
        refine ⟨div_nonneg ht.1 (le_of_lt hMR_pos), ?_⟩
        rw [div_lt_iff₀ hMR_pos]
        have : (N : ℝ) = (P_cen.vertices.length : ℝ) * (M : ℝ) := by
          rw [hLenSub, hLenV]; push_cast; ring
        linarith [ht.2]
      have hdiv_eq := hSimp_cen (s / (M : ℝ)) (t / (M : ℝ)) hs_div ht_div heq
      exact (div_left_inj' hMR_ne).mp hdiv_eq
    have hImg_sub : P_sub.image = P_cen.image := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        change u ∈ Set.Ico 0 (N : ℝ) at hu
        refine ⟨u / (M : ℝ), ?_, (hUnifCurve M u hM_1).symm⟩
        refine ⟨div_nonneg hu.1 (le_of_lt hMR_pos), ?_⟩
        rw [div_lt_iff₀ hMR_pos]
        have : (N : ℝ) = (P_cen.vertices.length : ℝ) * (M : ℝ) := by
          rw [hLenSub, hLenV]; push_cast; ring
        linarith [hu.2]
      · rintro ⟨s, hs, rfl⟩
        refine ⟨(M : ℝ) * s, ?_, ?_⟩
        · change (M : ℝ) * s ∈ Set.Ico 0 (N : ℝ)
          refine ⟨mul_nonneg (le_of_lt hMR_pos) hs.1, ?_⟩
          have : (N : ℝ) = (M : ℝ) * (P_cen.vertices.length : ℝ) := by
            rw [hLenSub, hLenV]; push_cast; ring
          nlinarith [hs.2]
        · rw [hUnifCurve M ((M : ℝ) * s) hM_1, mul_div_cancel_left₀ s hMR_ne]
    have hDelta_cen_sub : PLDeltaEquiv P_cen P_sub :=
      pl_same_image_delta_equiv P_cen P_sub hSimp_cen hSimp_sub hImg_sub.symm
    let τ' : ℤ → ℝ := fun k => (M : ℝ) * τ k
    have hTau'_mono : StrictMono τ' := fun a b hab => mul_lt_mul_of_pos_left (hTauMono hab) hMR_pos
    have hTau'_step110 : ∀ k : ℤ, τ' (k + 110) = τ' k + (N : ℝ) := by
      intro k
      dsimp [τ']
      rw [hTauStep110 k, hLenSub]
      push_cast; ring
    have hTau'_nonint : ∀ k j : ℤ, τ' k ≠ (j : ℝ) := by
      intro k j heq
      let q : ℤ := (k - 1) / 110
      let rem : ℕ := ((k - 1) % 110).toNat
      have hr0 : 0 ≤ (k - 1) % 110 := Int.emod_nonneg (k - 1) (by decide)
      have hr110 : (k - 1) % 110 < 110 := Int.emod_lt_of_pos (k - 1) (by decide)
      have hrem_lt : rem < 110 := by omega
      have hk_eq : k = ((rem : ℤ) + 1) + 110 * q := by
        have hremZ : (rem : ℤ) = (k - 1) % 110 := Int.toNat_of_nonneg hr0
        have := (Int.mul_ediv_add_emod (k - 1) 110).symm
        omega
      rw [hk_eq] at heq
      dsimp [τ'] at heq
      rw [hTauShiftZ ((rem : ℤ) + 1) q] at heq
      let idx : Fin 111 := ⟨rem + 1, by omega⟩
      have hr_idx : r_targets idx = τ ((rem : ℤ) + 1) := by
        dsimp [r_targets, idx]
      have hbad : (M : ℝ) * r_targets idx = ((j - (M : ℤ) * q * (N₀ : ℤ) : ℤ) : ℝ) := by
        rw [hr_idx]; push_cast; linarith
      exact hM_avoid idx (j - (M : ℤ) * q * (N₀ : ℤ)) hbad
    
    have hLocateFin : ∀ (m : ℕ) (x : ℝ), τ 0 ≤ x → x < τ (m : ℤ) →
        ∃ j : ℤ, τ j ≤ x ∧ x < τ (j + 1) := by
      intro m
      induction m with
      | zero => intro x h0 hlt; simp at hlt; linarith
      | succ m ih =>
          intro x h0 hlt
          by_cases hx : x < τ (m : ℤ)
          · exact ih x h0 hx
          · exact ⟨(m : ℤ), le_of_not_gt hx, by simpa using hlt⟩
    have hLocateTau : ∀ x : ℝ, ∃ j : ℤ, τ j ≤ x ∧ x < τ (j + 1) := by
      intro x
      have hN₀R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hPos_N₀
      let q : ℤ := Int.floor ((x - τ 0) / (N₀ : ℝ))
      let x₀ : ℝ := x - (q : ℝ) * (N₀ : ℝ)
      have hx₀_lo : τ 0 ≤ x₀ := by
        have hle := (le_div_iff₀ hN₀R).mp (Int.floor_le ((x - τ 0) / (N₀ : ℝ)))
        dsimp [x₀]; linarith
      have hx₀_hi : x₀ < τ ((110 : ℕ) : ℤ) := by
        have hlt := (div_lt_iff₀ hN₀R).mp (Int.lt_floor_add_one ((x - τ 0) / (N₀ : ℝ)))
        have h110 : τ (110 : ℤ) = τ 0 + (N₀ : ℝ) := by simpa using hTauStep110 0
        norm_num at h110 ⊢
        dsimp [x₀]; linarith
      obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ := hLocateFin 110 x₀ hx₀_lo hx₀_hi
      refine ⟨j₀ + 110 * q, ?_, ?_⟩
      · rw [hTauShiftZ j₀ q]; dsimp [x₀] at hj₀_lo; linarith
      · have hrew : j₀ + 110 * q + 1 = (j₀ + 1) + 110 * q := by ring
        rw [hrew, hTauShiftZ (j₀ + 1) q]; dsimp [x₀] at hj₀_hi; linarith
    have hProj_sub : ProjectsPolygonalWith V_sub piccirilloDiagram τ' := by
      refine ⟨h3_N, hProj_cen.2.1, ?_, ?_, hTau'_mono, ?_, hTau'_nonint, ?_, ?_, ?_⟩
      · 
        intro k
        have hk_sub : k.val < M * N₀ := by rw [← hLenSub]; exact k.isLt
        let i : ℕ := k.val / M
        let j : ℕ := k.val % M
        have hi_lt : i < N₀ := Nat.div_lt_of_lt_mul hk_sub
        have hj_lt : j < M := Nat.mod_lt k.val hM_1
        have hk_decomp : M * i + j = k.val := Nat.div_add_mod k.val M
        have heq1 : V_sub[k.val]'k.isLt = plCurve V_sub (k.val : ℝ) := by
          rw [← List.getD_eq_getElem V_sub 0 k.isLt, hCurveNat V_sub k.val (by omega) k.isLt]
        have heq2 : V_sub[(k.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            plCurve V_sub ((k.val : ℝ) + 1) := by
          rw [← List.getD_eq_getElem V_sub 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)),
            hCurveSucc V_sub k.val (by omega) k.isLt]
        rw [heq1, heq2, hUnifCurve M (k.val : ℝ) hM_1, hUnifCurve M ((k.val : ℝ) + 1) hM_1]
        have hc1 : plCurve V ((k.val : ℝ) / (M : ℝ)) =
            (1 - (j : ℝ) / (M : ℝ)) • V.getD i 0 + ((j : ℝ) / (M : ℝ)) • V.getD ((i + 1) % N₀) 0 := by
          rw [← hk_decomp]; exact hGridFrac M i j hM_1 hi_lt (le_of_lt hj_lt)
        have hc2 : plCurve V (((k.val : ℝ) + 1) / (M : ℝ)) =
            (1 - ((j + 1 : ℕ) : ℝ) / (M : ℝ)) • V.getD i 0 +
              (((j + 1 : ℕ) : ℝ) / (M : ℝ)) • V.getD ((i + 1) % N₀) 0 := by
          have hk1_cast : (k.val : ℝ) + 1 = ((M * i + (j + 1) : ℕ) : ℝ) := by
            have : k.val + 1 = M * i + (j + 1) := by omega
            exact_mod_cast this
          rw [hk1_cast]
          exact hGridFrac M i (j + 1) hM_1 hi_lt (by omega)
        rw [hc1, hc2]
        intro hxy
        have hV_nondeg := hProj_cen.2.2.1 ⟨i, by omega⟩
        have hv1 : V[i]'(by omega) = V.getD i 0 := (List.getD_eq_getElem V 0 (by omega)).symm
        have hv2 : V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)) = V.getD ((i + 1) % N₀) 0 := by
          rw [← List.getD_eq_getElem V 0 (Nat.mod_lt _ (by omega))]
          exact congrArg (fun m => V.getD ((i + 1) % m) 0) hLenV
        apply hV_nondeg
        dsimp only
        rw [hv1, hv2]
        have hx := congrArg Prod.fst hxy
        have hy := congrArg Prod.snd hxy
        simp only [projXY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy
        push_cast at hx hy
        have hx' := congrArg ((M : ℝ) * ·) hx
        have hy' := congrArg ((M : ℝ) * ·) hy
        field_simp at hx' hy'
        ext <;> dsimp [projXY] <;> linarith
      · 
        intro j t hxy
        rw [hUnifCurve M (j : ℝ) hM_1, hUnifCurve M t hM_1] at hxy
        let s₀ : ℝ := (j : ℝ) / (M : ℝ)
        let t₀ : ℝ := t / (M : ℝ)
        change projXY (plCurve V s₀) = projXY (plCurve V t₀) at hxy
        obtain ⟨k₁, hk₁_lo, hk₁_hi⟩ := hLocateTau s₀
        have hs₀_ne : s₀ ≠ τ k₁ := by
          intro heq
          have : τ' k₁ = (j : ℝ) := by dsimp [τ', s₀] at *; field_simp at heq; linarith
          exact hTau'_nonint k₁ j this
        have hs₀_oo : s₀ ∈ Set.Ioo (τ k₁) (τ (k₁ + 1)) := ⟨lt_of_le_of_ne hk₁_lo hs₀_ne.symm, hk₁_hi⟩
        obtain ⟨k₂, hk₂_lo, hk₂_hi⟩ := hLocateTau t₀
        have ht₀_ne : t₀ ≠ τ k₂ := by
          intro heq
          rw [heq] at hxy
          exact hProj_cen.2.2.2.2.2.2.2.2.1 k₁ k₂ s₀ hs₀_oo hxy
        have ht₀_oo : t₀ ∈ Set.Ioo (τ k₂) (τ (k₂ + 1)) := ⟨lt_of_le_of_ne hk₂_lo ht₀_ne.symm, hk₂_hi⟩
        obtain ⟨m, hm⟩ := hProj_cen.2.2.2.2.2.2.2.1 k₁ k₂ s₀ hs₀_oo t₀ ht₀_oo hxy
        refine ⟨m, ?_⟩
        change (j : ℝ) - t = (m : ℝ) * (N : ℝ)
        rw [hLenV] at hm
        rw [hLenSub]
        dsimp [s₀, t₀] at hm
        have hm' := congrArg ((M : ℝ) * ·) hm
        field_simp at hm'
        push_cast
        linarith
      · 
        intro k
        rw [hLenDiag]
        exact hTau'_step110 k
      · 
        intro j k s hs t ht hxy
        rw [hUnifCurve M s hM_1, hUnifCurve M t hM_1] at hxy
        have hs' : s / (M : ℝ) ∈ Set.Ioo (τ j) (τ (j + 1)) := by
          refine ⟨(lt_div_iff₀ hMR_pos).mpr (by dsimp [τ'] at hs; linarith [hs.1]),
            (div_lt_iff₀ hMR_pos).mpr (by dsimp [τ'] at hs; linarith [hs.2])⟩
        have ht' : t / (M : ℝ) ∈ Set.Ioo (τ k) (τ (k + 1)) := by
          refine ⟨(lt_div_iff₀ hMR_pos).mpr (by dsimp [τ'] at ht; linarith [ht.1]),
            (div_lt_iff₀ hMR_pos).mpr (by dsimp [τ'] at ht; linarith [ht.2])⟩
        obtain ⟨m, hm⟩ := hProj_cen.2.2.2.2.2.2.2.1 j k _ hs' _ ht' hxy
        refine ⟨m, ?_⟩
        change s - t = (m : ℝ) * (N : ℝ)
        rw [hLenV] at hm
        rw [hLenSub]
        have hm' := congrArg ((M : ℝ) * ·) hm
        field_simp at hm'
        push_cast
        linarith
      · 
        intro j k s hs hxy
        rw [hUnifCurve M s hM_1, hUnifCurve M (τ' k) hM_1] at hxy
        have htk : τ' k / (M : ℝ) = τ k := mul_div_cancel_left₀ (τ k) hMR_ne
        rw [htk] at hxy
        have hs' : s / (M : ℝ) ∈ Set.Ioo (τ j) (τ (j + 1)) := by
          refine ⟨(lt_div_iff₀ hMR_pos).mpr (by dsimp [τ'] at hs; linarith [hs.1]),
            (div_lt_iff₀ hMR_pos).mpr (by dsimp [τ'] at hs; linarith [hs.2])⟩
        exact hProj_cen.2.2.2.2.2.2.2.2.1 j k _ hs' hxy
      · 
        intro r
        have hc_cen := hProj_cen.2.2.2.2.2.2.2.2.2 r
        dsimp only at hc_cen ⊢
        let c := piccirilloDiagram[r.val]'r.isLt
        let u := τ (c.1 : ℤ)
        let o := τ (crossingOverIn c : ℤ)
        have hu_div : τ' (c.1 : ℤ) / (M : ℝ) = u := mul_div_cancel_left₀ u hMR_ne
        have ho_div : τ' (crossingOverIn c : ℤ) / (M : ℝ) = o := mul_div_cancel_left₀ o hMR_ne
        have hcomp_eq : projXY ∘ plCurve V_sub = (projXY ∘ plCurve V) ∘ (fun x : ℝ => x * (M : ℝ)⁻¹) := by
          funext x
          dsimp only [Function.comp_apply, V_sub]
          rw [← div_eq_mul_inv, hUnifCurve M x hM_1]
        have hderiv_scale : ∀ s : ℝ, (∀ z : ℤ, s ≠ (z : ℝ)) →
            deriv (projXY ∘ plCurve V_sub) ((M : ℝ) * s) =
              (M : ℝ)⁻¹ • deriv (projXY ∘ plCurve V) s := by
          intro s hs_ni
          let j := Int.floor s
          have hs_oo : s ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1) :=
            ⟨lt_of_le_of_ne (Int.floor_le s) (hs_ni j).symm, Int.lt_floor_add_one s⟩
          have hf0 := hCurveDeriv V j s hPosV hs_oo
          have hf : HasDerivAt (projXY ∘ plCurve V) (deriv (projXY ∘ plCurve V) s) s := by
            rw [hf0.deriv]; exact hf0
          have hg : HasDerivAt (fun x : ℝ => x * (M : ℝ)⁻¹) ((M : ℝ)⁻¹) ((M : ℝ) * s) := by
            simpa using (hasDerivAt_id ((M : ℝ) * s)).mul_const ((M : ℝ)⁻¹)
          have hgs : ((M : ℝ) * s) * (M : ℝ)⁻¹ = s := by field_simp
          rw [← hgs] at hf
          have hsc := (hf.scomp ((M : ℝ) * s) hg).deriv
          rw [hcomp_eq]
          simpa [hgs] using hsc
        have hvo' : deriv (projXY ∘ plCurve V_sub) (τ' (crossingOverIn c : ℤ)) =
            (M : ℝ)⁻¹ • deriv (projXY ∘ plCurve V) o :=
          hderiv_scale o (hTauNonInt (crossingOverIn c : ℤ))
        have hvu' : deriv (projXY ∘ plCurve V_sub) (τ' (c.1 : ℤ)) =
            (M : ℝ)⁻¹ • deriv (projXY ∘ plCurve V) u :=
          hderiv_scale u (hTauNonInt (c.1 : ℤ))
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hUnifCurve M _ hM_1, hUnifCurve M _ hM_1, hu_div, ho_div]
          exact hc_cen.1
        · rw [hUnifCurve M _ hM_1, hUnifCurve M _ hM_1, hu_div, ho_div]
          exact hc_cen.2.1
        · intro r' hr'
          rw [hUnifCurve M _ hM_1, hUnifCurve M _ hM_1, hu_div,
            mul_div_cancel_left₀ _ hMR_ne]
          exact hc_cen.2.2.1 r' hr'
        · rw [hvo', hvu']
          let vo := deriv (projXY ∘ plCurve V) o
          let vu := deriv (projXY ∘ plCurve V) u
          have hdet_eq : ((M : ℝ)⁻¹ • vo).1 * ((M : ℝ)⁻¹ • vu).2 -
              ((M : ℝ)⁻¹ • vo).2 * ((M : ℝ)⁻¹ • vu).1 =
              ((M : ℝ)⁻¹) ^ 2 * (vo.1 * vu.2 - vo.2 * vu.1) := by
            simp [Prod.smul_fst, Prod.smul_snd]; ring
          rw [hdet_eq]
          have hsq_pos : 0 < ((M : ℝ)⁻¹) ^ 2 := by positivity
          have hdet0 : if crossingIsPos c then 0 < vo.1 * vu.2 - vo.2 * vu.1
              else vo.1 * vu.2 - vo.2 * vu.1 < 0 := hc_cen.2.2.2
          rcases Bool.eq_false_or_eq_true (crossingIsPos c) with hpos | hpos
          · rw [hpos] at hdet0 ⊢
            simp only [↓reduceIte] at hdet0 ⊢
            exact mul_pos hsq_pos hdet0
          · rw [hpos] at hdet0 ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hdet0 ⊢
            exact mul_neg_of_pos_of_neg hsq_pos hdet0
    
    have hTau1' : 0 < τ' 1 := mul_pos hMR_pos hTau1
    have hTau110' : τ' 110 < (N : ℝ) := by
      dsimp [τ']; rw [hLenSub]; push_cast; nlinarith [hTau110]
    have hGap8 : ∀ k : ℤ, Int.floor (τ' k) + 8 ≤ Int.floor (τ' (k + 1)) := by
      intro k
      have h10 : 10 < τ' (k + 1) - τ' k := by
        have h1 : 10 < (M_min : ℝ) * Δτ_min := (div_lt_iff₀ hΔτ_pos).mp hB2
        have h2 : (M_min : ℝ) * Δτ_min ≤ (M : ℝ) * (τ (k + 1) - τ k) :=
          mul_le_mul hMR_ge (hΔτ_le k) (le_of_lt hΔτ_pos) (le_of_lt hMR_pos)
        dsimp [τ']; linarith
      have hfl_k : (Int.floor (τ' k) : ℝ) ≤ τ' k := Int.floor_le _
      have hfl_k1 : τ' (k + 1) < (Int.floor (τ' (k + 1)) : ℝ) + 1 := Int.lt_floor_add_one _
      have hR : ((Int.floor (τ' k) + 9 : ℤ) : ℝ) < (Int.floor (τ' (k + 1)) : ℝ) := by
        push_cast; linarith
      have hZ : Int.floor (τ' k) + 9 < Int.floor (τ' (k + 1)) := Int.cast_lt.mp hR
      omega
    let k_ray : ℕ := (Int.floor ((M : ℝ) * t_star)).toNat
    have hMt_lo : ((M * k₀ : ℕ) : ℝ) < (M : ℝ) * t_star := by
      dsimp [t_star]; push_cast; nlinarith [hα_star_oo.1]
    have hMt_hi : (M : ℝ) * t_star < ((M * (k₀ + 1) : ℕ) : ℝ) := by
      dsimp [t_star]; push_cast; nlinarith [hα_star_oo.2]
    have hfl_Mt_lo : ((M * k₀ : ℕ) : ℤ) ≤ Int.floor ((M : ℝ) * t_star) :=
      Int.le_floor.mpr (le_of_lt (by exact_mod_cast hMt_lo))
    have hfl_Mt_hi : Int.floor ((M : ℝ) * t_star) < ((M * (k₀ + 1) : ℕ) : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast hMt_hi)
    have hk_ray_int : (k_ray : ℤ) = Int.floor ((M : ℝ) * t_star) :=
      Int.toNat_of_nonneg (by omega)
    have hk_ray_real : (k_ray : ℝ) = (Int.floor ((M : ℝ) * t_star) : ℝ) :=
      by exact_mod_cast hk_ray_int
    have hk_ray_ge : M * k₀ ≤ k_ray := by omega
    have hk_ray_succ_le : k_ray + 1 ≤ M * (k₀ + 1) := by omega
    have hMt_nonint : ∀ z : ℤ, (M : ℝ) * t_star ≠ (z : ℝ) :=
      hM_avoid ⟨0, by decide⟩
    have hMt_oo : (M : ℝ) * t_star ∈ Set.Ioo (k_ray : ℝ) ((k_ray : ℝ) + 1) := by
      rw [hk_ray_real]
      exact ⟨lt_of_le_of_ne (Int.floor_le _) (hMt_nonint _).symm, Int.lt_floor_add_one _⟩
    have hKray_lo : τ' 72 + 3 < (k_ray : ℝ) := by
      have h4 : 4 < (M_min : ℝ) * ((k₀ : ℝ) - τ 72) := (div_lt_iff₀ hk0_gap_lo).mp hB3
      have hM4 : 4 < (M : ℝ) * ((k₀ : ℝ) - τ 72) :=
        lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_right hMR_ge (le_of_lt hk0_gap_lo))
      have hk_geR : (M : ℝ) * (k₀ : ℝ) ≤ (k_ray : ℝ) := by exact_mod_cast hk_ray_ge
      dsimp [τ']; linarith
    have hKray_hi : (k_ray : ℝ) + 3 < τ' 73 := by
      have h4 : 4 < (M_min : ℝ) * (τ 73 - ((k₀ : ℝ) + 1)) := (div_lt_iff₀ hk0_gap_hi).mp hB4
      have hM4 : 4 < (M : ℝ) * (τ 73 - ((k₀ : ℝ) + 1)) :=
        lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_right hMR_ge (le_of_lt hk0_gap_hi))
      have hk_leR : (k_ray : ℝ) + 1 ≤ (M : ℝ) * ((k₀ : ℝ) + 1) := by
        exact_mod_cast hk_ray_succ_le
      dsimp [τ']; linarith
    let α_lo : ℝ := (k_ray : ℝ) / (M : ℝ) - (k₀ : ℝ)
    let α_hi : ℝ := ((k_ray : ℝ) + 1) / (M : ℝ) - (k₀ : ℝ)
    have hα_lo_ge : 0 ≤ α_lo := by
      dsimp [α_lo]
      have : (M : ℝ) * (k₀ : ℝ) ≤ (k_ray : ℝ) := by exact_mod_cast hk_ray_ge
      rw [sub_nonneg, le_div_iff₀ hMR_pos]; linarith
    have hα_lo_lt_star : α_lo < α_star := by
      dsimp [α_lo]
      have : (k_ray : ℝ) / (M : ℝ) < t_star := (div_lt_iff₀ hMR_pos).mpr (by linarith [hMt_oo.1])
      dsimp [t_star] at this; linarith
    have hα_hi_gt_star : α_star < α_hi := by
      dsimp [α_hi]
      have : t_star < ((k_ray : ℝ) + 1) / (M : ℝ) := (lt_div_iff₀ hMR_pos).mpr (by linarith [hMt_oo.2])
      dsimp [t_star] at this; linarith
    have hα_hi_le : α_hi ≤ 1 := by
      dsimp [α_hi]
      have : (k_ray : ℝ) + 1 ≤ (M : ℝ) * ((k₀ : ℝ) + 1) := by exact_mod_cast hk_ray_succ_le
      have hdiv : ((k_ray : ℝ) + 1) / (M : ℝ) ≤ (k₀ : ℝ) + 1 := (div_le_iff₀ hMR_pos).mpr (by linarith)
      linarith
    let p_bot_sub := projXY (plCurve V_sub (k_ray : ℝ))
    let p_top_sub := projXY (plCurve V_sub ((k_ray : ℝ) + 1))
    have hp_bot_sub_eq : p_bot_sub = (1 - α_lo) • p_bot_cen + α_lo • p_top_cen := by
      dsimp [p_bot_sub]
      rw [hUnifCurve M (k_ray : ℝ) hM_1]
      have harg : (k_ray : ℝ) / (M : ℝ) = (k₀ : ℝ) + α_lo := by dsimp [α_lo]; ring
      rw [harg, hEdgeK0 α_lo ⟨hα_lo_ge, le_of_lt (lt_trans hα_lo_lt_star hα_star_oo.2)⟩]
    have hp_top_sub_eq : p_top_sub = (1 - α_hi) • p_bot_cen + α_hi • p_top_cen := by
      dsimp [p_top_sub]
      rw [hUnifCurve M ((k_ray : ℝ) + 1) hM_1]
      have harg : ((k_ray : ℝ) + 1) / (M : ℝ) = (k₀ : ℝ) + α_hi := by dsimp [α_hi]; ring
      rw [harg, hEdgeK0 α_hi ⟨le_of_lt (lt_trans hα_star_oo.1 hα_hi_gt_star), hα_hi_le⟩]
    have hy0_star : (1 - α_star) * p_bot_cen.2 + α_star * p_top_cen.2 = 0 := by
      have h := ht_star_y0
      dsimp [t_star] at h
      rw [hEdgeK0 α_star ⟨le_of_lt hα_star_oo.1, le_of_lt hα_star_oo.2⟩] at h
      simpa using h
    have hp_bot_sub_neg : p_bot_sub.2 < 0 := by
      rw [hp_bot_sub_eq]; dsimp
      have : (1 - α_lo) * p_bot_cen.2 + α_lo * p_top_cen.2 =
          (α_lo - α_star) * (p_top_cen.2 - p_bot_cen.2) := by linarith
      rw [this]
      exact mul_neg_of_neg_of_pos (by linarith) hSpanY_pos
    have hp_top_sub_pos : 0 < p_top_sub.2 := by
      rw [hp_top_sub_eq]; dsimp
      have : (1 - α_hi) * p_bot_cen.2 + α_hi * p_top_cen.2 =
          (α_hi - α_star) * (p_top_cen.2 - p_bot_cen.2) := by linarith
      rw [this]
      exact mul_pos (by linarith) hSpanY_pos
    let η_ray : ℝ := (1 / 2) * min η₀ (min (-p_bot_sub.2) p_top_sub.2)
    have hEta_ray_pos : 0 < η_ray := by
      dsimp [η_ray]
      have hmin1 : 0 < min (-p_bot_sub.2) p_top_sub.2 := lt_min (by linarith) hp_top_sub_pos
      have hmin0 : 0 < min η₀ (min (-p_bot_sub.2) p_top_sub.2) := lt_min hEta0 hmin1
      linarith
    have hEta_ray_le : η_ray ≤ η₀ := by
      dsimp [η_ray]
      have := min_le_left η₀ (min (-p_bot_sub.2) p_top_sub.2)
      linarith
    have hBot_sub : p_bot_sub.2 < -η_ray := by
      dsimp [η_ray]
      have h1 := le_trans (min_le_right η₀ (min (-p_bot_sub.2) p_top_sub.2))
        (min_le_left (-p_bot_sub.2) p_top_sub.2)
      linarith
    have hTop_sub : η_ray < p_top_sub.2 := by
      dsimp [η_ray]
      have h1 := le_trans (min_le_right η₀ (min (-p_bot_sub.2) p_top_sub.2))
        (min_le_right (-p_bot_sub.2) p_top_sub.2)
      linarith
    have hRay_sub : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let q := (1 - α) • p_bot_sub + α • p_top_sub
        q.2 ∈ Set.Icc (-η_ray) η_ray →
        ∀ x : ℝ, q.1 < x → (x, q.2) ∉ projXY '' P_sub.image := by
      dsimp only
      intro α hα hq2 x hx
      let α_tilde : ℝ := (1 - α) * α_lo + α * α_hi
      have hα_tilde_mem : α_tilde ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [α_tilde]
        refine ⟨by nlinarith [hα.1, hα.2, hα_lo_ge, hα_lo_lt_star, hα_hi_gt_star],
          by nlinarith [hα.1, hα.2, hα_hi_le, hα_lo_lt_star, hα_hi_gt_star]⟩
      have hq_eq : (1 - α) • p_bot_sub + α • p_top_sub =
          (1 - α_tilde) • p_bot_cen + α_tilde • p_top_cen := by
        rw [hp_bot_sub_eq, hp_top_sub_eq]
        dsimp [α_tilde]
        ext <;> simp <;> ring
      rw [hq_eq] at hx hq2 ⊢
      rw [hImg_sub]
      have hq2_cen : ((1 - α_tilde) • p_bot_cen + α_tilde • p_top_cen).2 ∈ Set.Icc (-η₀) η₀ :=
        ⟨by linarith [hq2.1], by linarith [hq2.2]⟩
      exact hRay_cen α_tilde hα_tilde_mem hq2_cen x hx
    
    classical
    let isBridge : ℕ → Prop := fun i =>
      ∃ r : Fin 55,
        let c := piccirilloDiagram[r.val]'r.isLt
        let m_r := ((Int.floor (τ' (crossingOverIn c : ℤ))) % (N : ℤ)).toNat
        i = m_r ∨ i = (m_r + 1) % N
    let V_norm : List R3 := List.ofFn (fun i : Fin N =>
      BraidClosure.mkR3 ((V_sub.getD i.val 0) 0) ((V_sub.getD i.val 0) 1)
        (if isBridge i.val then 1 else 0))
    have hLenNorm : V_norm.length = N := by simp [V_norm]
    have hNormGetD : ∀ i < N, V_norm.getD i 0 =
        BraidClosure.mkR3 ((V_sub.getD i 0) 0) ((V_sub.getD i 0) 1)
          (if isBridge i then 1 else 0) := by
      intro i hi
      have hi' : i < V_norm.length := by rw [hLenNorm]; exact hi
      rw [List.getD_eq_getElem _ 0 hi']
      simp [V_norm]
    let γ : ℝ → List R3 := fun t => List.ofFn (fun i : Fin N =>
      (1 - t) • V_sub.getD i.val 0 + t • V_norm.getD i.val 0)
    have hγ_len : ∀ t : ℝ, (γ t).length = N := fun _ => by simp [γ]
    have hγ_getD : ∀ (t : ℝ) (i : ℕ), i < N →
        (γ t).getD i 0 = (1 - t) • V_sub.getD i 0 + t • V_norm.getD i 0 := by
      intro t i hi
      have hi' : i < (γ t).length := by rw [hγ_len]; exact hi
      rw [List.getD_eq_getElem _ 0 hi']
      simp [γ]
    have hγ0 : γ 0 = V_sub := by
      apply List.ext_getElem (by rw [hγ_len])
      intro i hi₁ hi₂
      rw [← List.getD_eq_getElem _ 0 hi₁, hγ_getD 0 i hi₂,
        ← List.getD_eq_getElem V_sub 0 hi₂]
      simp
    have hγ1 : γ 1 = V_norm := by
      apply List.ext_getElem (by rw [hγ_len, hLenNorm])
      intro i hi₁ hi₂
      have hiN : i < N := by rw [← hLenNorm]; exact hi₂
      rw [← List.getD_eq_getElem _ 0 hi₁, hγ_getD 1 i hiN,
        ← List.getD_eq_getElem V_norm 0 hi₂]
      simp
    have hγ_cont : ∀ i : Fin N,
        ContinuousOn (fun t : ℝ => (γ t).getD i.val 0) (Set.Icc (0 : ℝ) 1) := by
      intro i
      have hget : ∀ t : ℝ, (γ t).getD i.val 0 =
          (1 - t) • V_sub.getD i.val 0 + t • V_norm.getD i.val 0 :=
        fun t => hγ_getD t i.val i.isLt
      simp only [hget]
      exact (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
    have hγ_curve : ∀ t s : ℝ,
        plCurve (γ t) s = (1 - t) • plCurve V_sub s + t • plCurve V_norm s := by
      intro t s
      have hposN : 0 < N := by omega
      obtain ⟨k, α, m, hk_N, hα, hs_eq, hcurvS⟩ := hCurveDecomp V_sub s hposN
      have hcurvG : plCurve (γ t) s =
          (1 - α) • (γ t).getD k 0 + α • (γ t).getD ((k + 1) % N) 0 := by
        conv_lhs => rw [hs_eq]
        rw [show (N : ℝ) = ((γ t).length : ℝ) by exact_mod_cast (hγ_len t).symm,
          hCurvePer (γ t) ((k : ℝ) + α) m (by rw [hγ_len]; exact hposN),
          hCurveIco (γ t) k α (by rw [hγ_len]; exact hposN) (by rw [hγ_len]; exact hk_N) hα,
          hγ_len]
      have hcurvN : plCurve V_norm s =
          (1 - α) • V_norm.getD k 0 + α • V_norm.getD ((k + 1) % N) 0 := by
        conv_lhs => rw [hs_eq]
        rw [show (N : ℝ) = (V_norm.length : ℝ) by exact_mod_cast hLenNorm.symm,
          hCurvePer V_norm ((k : ℝ) + α) m (by rw [hLenNorm]; exact hposN),
          hCurveIco V_norm k α (by rw [hLenNorm]; exact hposN) (by rw [hLenNorm]; exact hk_N) hα,
          hLenNorm]
      dsimp only [N] at hcurvG hcurvN ⊢
      rw [hcurvG, hcurvS, hcurvN, hγ_getD t k hk_N, hγ_getD t ((k + 1) % V_sub.length) (Nat.mod_lt _ hposN)]
      apply hR3_ext <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have hNormXY_eq : ∀ s : ℝ, projXY (plCurve V_norm s) = projXY (plCurve V_sub s) := by
      intro s
      have hposN : 0 < N := by omega
      obtain ⟨k, α, m, hk_N, hα, hs_eq, hcurvS⟩ := hCurveDecomp V_sub s hposN
      have hcurvN : plCurve V_norm s =
          (1 - α) • V_norm.getD k 0 + α • V_norm.getD ((k + 1) % N) 0 := by
        conv_lhs => rw [hs_eq]
        rw [show (N : ℝ) = (V_norm.length : ℝ) by exact_mod_cast hLenNorm.symm,
          hCurvePer V_norm ((k : ℝ) + α) m (by rw [hLenNorm]; exact hposN),
          hCurveIco V_norm k α (by rw [hLenNorm]; exact hposN) (by rw [hLenNorm]; exact hk_N) hα,
          hLenNorm]
      dsimp only [N] at hcurvN ⊢
      rw [hcurvN, hcurvS, hNormGetD k hk_N, hNormGetD ((k + 1) % V_sub.length) (Nat.mod_lt _ hposN)]
      ext <;> simp only [projXY, PiLp.add_apply, PiLp.smul_apply, hMkR3_0, hMkR3_1]
    have hγXY_eq : ∀ t s : ℝ, projXY (plCurve (γ t) s) = projXY (plCurve V_sub s) := by
      intro t s
      rw [hγ_curve t s]
      have hxyN := hNormXY_eq s
      have hx : (plCurve V_norm s) 0 = (plCurve V_sub s) 0 := congrArg Prod.fst hxyN
      have hy : (plCurve V_norm s) 1 = (plCurve V_sub s) 1 := congrArg Prod.snd hxyN
      ext <;> simp [projXY, hx, hy] <;> ring
    
    have hPicDiagCert : opfb_picDiagCert = true := by
      set_option maxRecDepth 200000 in decide
    have hPicBoth :
        ((List.range 55).all (fun r =>
          let c := piccirilloDiagram.getD r (0, 0, 0, 0, false)
          let o_arc := crossingOverIn c
          decide (1 ≤ c.1) && decide (c.1 ≤ 110) &&
          decide (1 ≤ o_arc) && decide (o_arc ≤ 110) &&
          (List.range 55).all (fun r₂ =>
            c.1 != crossingOverIn (piccirilloDiagram.getD r₂ (0, 0, 0, 0, false))))) = true ∧
        ((List.range 110).all (fun idx =>
          let a := idx + 1
          (List.range 55).any (fun r =>
            let c := piccirilloDiagram.getD r (0, 0, 0, 0, false)
            (a == c.1) || (a == crossingOverIn c)))) = true := by
      unfold opfb_picDiagCert at hPicDiagCert
      simpa only [Bool.and_eq_true] using hPicDiagCert
    let diagAt : ℕ → Crossing := fun r => piccirilloDiagram.getD r (0, 0, 0, 0, false)
    have hPicArcBounds : ∀ r < 55,
        let c := diagAt r
        1 ≤ c.1 ∧ c.1 ≤ 110 ∧ 1 ≤ crossingOverIn c ∧ crossingOverIn c ≤ 110 ∧
        ∀ r₂ < 55, c.1 ≠ crossingOverIn (diagAt r₂) := by
      intro r hr
      have h1 := List.all_eq_true.mp hPicBoth.1 r (List.mem_range.mpr hr)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      dsimp only [diagAt]
      refine ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, ?_⟩
      intro r₂ hr₂
      have h2 := List.all_eq_true.mp h1.2 r₂ (List.mem_range.mpr hr₂)
      exact bne_iff_ne.mp h2
    have hPicArcCover : ∀ a : ℕ, 1 ≤ a → a ≤ 110 →
        ∃ r < 55, a = (diagAt r).1 ∨ a = crossingOverIn (diagAt r) := by
      intro a ha1 ha110
      have hmem : a - 1 ∈ List.range 110 := List.mem_range.mpr (by omega)
      have hany := List.all_eq_true.mp hPicBoth.2 (a - 1) hmem
      rcases List.any_eq_true.mp hany with ⟨r_idx, hr_mem, hr_eq⟩
      have hr_lt : r_idx < 55 := List.mem_range.mp hr_mem
      have ha_sub : a - 1 + 1 = a := by omega
      rw [ha_sub] at hr_eq
      simp only [Bool.or_eq_true, beq_iff_eq] at hr_eq
      exact ⟨r_idx, hr_lt, hr_eq⟩
    have hGapAdd : ∀ (k : ℤ) (d : ℕ), 1 ≤ d →
        Int.floor (τ' k) + 8 ≤ Int.floor (τ' (k + (d : ℤ))) := by
      intro k d hd
      induction d with
      | zero => omega
      | succ d ih =>
          by_cases hd0 : d = 0
          · subst hd0; simpa using hGap8 k
          · have hprev := ih (by omega)
            have hstep := hGap8 (k + (d : ℤ))
            have hrew : k + ((d + 1 : ℕ) : ℤ) = k + (d : ℤ) + 1 := by push_cast; ring
            rw [hrew]; omega
    have hFloor1_110 : ∀ a : ℕ, 1 ≤ a → a ≤ 110 →
        0 ≤ Int.floor (τ' (a : ℤ)) ∧ Int.floor (τ' (a : ℤ)) < (N : ℤ) ∧
        ((Int.floor (τ' (a : ℤ))) % (N : ℤ)).toNat = (Int.floor (τ' (a : ℤ))).toNat ∧
        (((Int.floor (τ' (a : ℤ))) % (N : ℤ)).toNat : ℤ) = Int.floor (τ' (a : ℤ)) := by
      intro a ha1 ha110
      have hloR : 0 < τ' (a : ℤ) := lt_of_lt_of_le hTau1' (hTau'_mono.monotone (by omega))
      have hhiR : τ' (a : ℤ) < (N : ℝ) :=
        lt_of_le_of_lt (hTau'_mono.monotone (by omega)) hTau110'
      have hfl0 : 0 ≤ Int.floor (τ' (a : ℤ)) := Int.floor_nonneg.mpr (le_of_lt hloR)
      have hflN : Int.floor (τ' (a : ℤ)) < (N : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hhiR)
      have hmod : (Int.floor (τ' (a : ℤ))) % (N : ℤ) = Int.floor (τ' (a : ℤ)) :=
        Int.emod_eq_of_lt hfl0 hflN
      exact ⟨hfl0, hflN, by rw [hmod], by rw [hmod, Int.toNat_of_nonneg hfl0]⟩
    have hUnderNotBridge : ∀ r < 55,
        let n_r := ((Int.floor (τ' ((diagAt r).1 : ℤ))) % (N : ℤ)).toNat
        ¬ isBridge n_r ∧ ¬ isBridge ((n_r + 1) % N) := by
      intro r hr
      dsimp only
      obtain ⟨ha1, ha110, _, _, ha_ne_over⟩ := hPicArcBounds r hr
      let a : ℕ := (diagAt r).1
      have ha1' : 1 ≤ a := ha1
      have ha110' : a ≤ 110 := ha110
      obtain ⟨_, hflaN, _, hn_int⟩ := hFloor1_110 a ha1' ha110'
      let n_r : ℕ := ((Int.floor (τ' (a : ℤ))) % (N : ℤ)).toNat
      have hn_int' : (n_r : ℤ) = Int.floor (τ' (a : ℤ)) := hn_int
      have hnr_lt : n_r < N := by omega
      have hdisj : ∀ r₂ : Fin 55,
          let c₂ := piccirilloDiagram[r₂.val]'r₂.isLt
          let m₂ := ((Int.floor (τ' (crossingOverIn c₂ : ℤ))) % (N : ℤ)).toNat
          n_r ≠ m₂ ∧ n_r ≠ (m₂ + 1) % N ∧
          (n_r + 1) % N ≠ m₂ ∧ (n_r + 1) % N ≠ (m₂ + 1) % N := by
        intro r₂
        have hc2 : piccirilloDiagram[r₂.val]'r₂.isLt = diagAt r₂.val :=
          (List.getD_eq_getElem piccirilloDiagram (0, 0, 0, 0, false) r₂.isLt).symm
        dsimp only
        rw [hc2]
        obtain ⟨_, _, hb1, hb110, _⟩ := hPicArcBounds r₂.val r₂.isLt
        let b : ℕ := crossingOverIn (diagAt r₂.val)
        have hb1' : 1 ≤ b := hb1
        have hb110' : b ≤ 110 := hb110
        obtain ⟨_, hflbN, _, hm_int⟩ := hFloor1_110 b hb1' hb110'
        let m₂ : ℕ := ((Int.floor (τ' (b : ℤ))) % (N : ℤ)).toNat
        have hm_int' : (m₂ : ℤ) = Int.floor (τ' (b : ℤ)) := hm_int
        have hm2_lt : m₂ < N := by omega
        have hab_ne : a ≠ b := ha_ne_over r₂.val r₂.isLt
        have hfl_a110 : Int.floor (τ' ((a : ℤ) + 110)) = Int.floor (τ' (a : ℤ)) + (N : ℤ) := by
          rw [hTau'_step110 (a : ℤ), show (N : ℝ) = ((N : ℤ) : ℝ) by simp, Int.floor_add_intCast]
        have hfl_b110 : Int.floor (τ' ((b : ℤ) + 110)) = Int.floor (τ' (b : ℤ)) + (N : ℤ) := by
          rw [hTau'_step110 (b : ℤ), show (N : ℝ) = ((N : ℤ) : ℝ) by simp, Int.floor_add_intCast]
        apply hModSep8 N n_r m₂ h880_N hnr_lt hm2_lt
        by_cases hab : a < b
        · left
          have hd1 : 1 ≤ b - a := by omega
          have hd2 : 1 ≤ a + 110 - b := by omega
          have hg1 := hGapAdd (a : ℤ) (b - a) hd1
          have hrew1 : (a : ℤ) + ((b - a : ℕ) : ℤ) = (b : ℤ) := by omega
          rw [hrew1, ← hn_int', ← hm_int'] at hg1
          have hg2 := hGapAdd (b : ℤ) (a + 110 - b) hd2
          have hrew2 : (b : ℤ) + ((a + 110 - b : ℕ) : ℤ) = (a : ℤ) + 110 := by omega
          rw [hrew2, hfl_a110, ← hn_int', ← hm_int'] at hg2
          exact ⟨by omega, by omega⟩
        · right
          have hba : b < a := by omega
          have hd1 : 1 ≤ a - b := by omega
          have hd2 : 1 ≤ b + 110 - a := by omega
          have hg1 := hGapAdd (b : ℤ) (a - b) hd1
          have hrew1 : (b : ℤ) + ((a - b : ℕ) : ℤ) = (a : ℤ) := by omega
          rw [hrew1, ← hn_int', ← hm_int'] at hg1
          have hg2 := hGapAdd (a : ℤ) (b + 110 - a) hd2
          have hrew2 : (a : ℤ) + ((b + 110 - a : ℕ) : ℤ) = (b : ℤ) + 110 := by omega
          rw [hrew2, hfl_b110, ← hn_int', ← hm_int'] at hg2
          exact ⟨by omega, by omega⟩
      constructor
      · rintro ⟨r₂, hbr⟩
        rcases hbr with h | h
        · exact (hdisj r₂).1 h
        · exact (hdisj r₂).2.1 h
      · rintro ⟨r₂, hbr⟩
        rcases hbr with h | h
        · exact (hdisj r₂).2.2.1 h
        · exact (hdisj r₂).2.2.2 h
    have hNormCrossZ : ∀ r < 55,
        projZ (plCurve V_norm (τ' ((diagAt r).1 : ℤ))) = 0 ∧
        projZ (plCurve V_norm (τ' (crossingOverIn (diagAt r) : ℤ))) = 1 := by
      intro r hr
      let c := diagAt r
      obtain ⟨ha1, ha110, hb1, hb110, _⟩ := hPicArcBounds r hr
      obtain ⟨_, hflaN, _, hn_int⟩ := hFloor1_110 c.1 ha1 ha110
      obtain ⟨_, hflbN, _, hm_int⟩ := hFloor1_110 (crossingOverIn c) hb1 hb110
      let n_r := ((Int.floor (τ' (c.1 : ℤ))) % (N : ℤ)).toNat
      let m_r := ((Int.floor (τ' (crossingOverIn c : ℤ))) % (N : ℤ)).toNat
      have hnr_lt : n_r < N := by omega
      have hmr_lt : m_r < N := by omega
      have hposN : 0 < N := by omega
      let α_u : ℝ := τ' (c.1 : ℤ) - (n_r : ℝ)
      have hnr_real : (n_r : ℝ) = (Int.floor (τ' (c.1 : ℤ)) : ℝ) := by exact_mod_cast hn_int
      have hα_u : α_u ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by dsimp [α_u]; rw [hnr_real]; linarith [Int.floor_le (τ' (c.1 : ℤ))],
         by dsimp [α_u]; rw [hnr_real]; linarith [Int.lt_floor_add_one (τ' (c.1 : ℤ))]⟩
      have hu_eq : τ' (c.1 : ℤ) = (n_r : ℝ) + α_u := by dsimp [α_u]; ring
      let α_o : ℝ := τ' (crossingOverIn c : ℤ) - (m_r : ℝ)
      have hmr_real : (m_r : ℝ) = (Int.floor (τ' (crossingOverIn c : ℤ)) : ℝ) :=
        by exact_mod_cast hm_int
      have hα_o : α_o ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by dsimp [α_o]; rw [hmr_real]; linarith [Int.floor_le (τ' (crossingOverIn c : ℤ))],
         by dsimp [α_o]; rw [hmr_real]; linarith [Int.lt_floor_add_one (τ' (crossingOverIn c : ℤ))]⟩
      have ho_eq : τ' (crossingOverIn c : ℤ) = (m_r : ℝ) + α_o := by dsimp [α_o]; ring
      obtain ⟨hnot0, hnot1⟩ := hUnderNotBridge r hr
      have hnot0' : ¬ isBridge n_r := hnot0
      have hnot1' : ¬ isBridge ((n_r + 1) % N) := hnot1
      let rf : Fin 55 := ⟨r, hr⟩
      have hget_rf : piccirilloDiagram[rf.val]'rf.isLt = c :=
        (List.getD_eq_getElem piccirilloDiagram (0, 0, 0, 0, false) rf.isLt).symm
      have hbr0 : isBridge m_r := by
        refine ⟨rf, ?_⟩
        dsimp only
        rw [hget_rf]
        exact Or.inl rfl
      have hbr1 : isBridge ((m_r + 1) % N) := by
        refine ⟨rf, ?_⟩
        dsimp only
        rw [hget_rf]
        exact Or.inr rfl
      constructor
      · rw [hu_eq, hCurveIco V_norm n_r α_u (by rw [hLenNorm]; exact hposN)
            (by rw [hLenNorm]; exact hnr_lt) hα_u,
          hLenNorm, hNormGetD n_r hnr_lt, hNormGetD _ (Nat.mod_lt _ hposN)]
        simp [hnot0', hnot1', projZ, hMkR3_2]
      · rw [ho_eq, hCurveIco V_norm m_r α_o (by rw [hLenNorm]; exact hposN)
            (by rw [hLenNorm]; exact hmr_lt) hα_o,
          hLenNorm, hNormGetD m_r hmr_lt, hNormGetD _ (Nat.mod_lt _ hposN)]
        simp [hbr0, hbr1, projZ, hMkR3_2]
    have hγCrossZ_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r < 55,
        projZ (plCurve (γ t) (τ' ((diagAt r).1 : ℤ))) <
          projZ (plCurve (γ t) (τ' (crossingOverIn (diagAt r) : ℤ))) := by
      intro t ht r hr
      let rf : Fin piccirilloDiagram.length := ⟨r, by rw [hLenDiag]; exact hr⟩
      have hget_rf : piccirilloDiagram[rf.val]'rf.isLt = diagAt r :=
        (List.getD_eq_getElem piccirilloDiagram (0, 0, 0, 0, false) rf.isLt).symm
      have hz0_lt : projZ (plCurve V_sub (τ' ((diagAt r).1 : ℤ))) <
          projZ (plCurve V_sub (τ' (crossingOverIn (diagAt r) : ℤ))) := by
        have h := (hProj_sub.2.2.2.2.2.2.2.2.2 rf).2.1
        rw [hget_rf] at h
        exact h
      obtain ⟨hzn_u, hzn_o⟩ := hNormCrossZ r hr
      rw [hγ_curve t (τ' ((diagAt r).1 : ℤ)),
          hγ_curve t (τ' (crossingOverIn (diagAt r) : ℤ))]
      change (1 - t) * projZ (plCurve V_sub (τ' ((diagAt r).1 : ℤ))) +
          t * projZ (plCurve V_norm (τ' ((diagAt r).1 : ℤ))) <
        (1 - t) * projZ (plCurve V_sub (τ' (crossingOverIn (diagAt r) : ℤ))) +
          t * projZ (plCurve V_norm (τ' (crossingOverIn (diagAt r) : ℤ)))
      rw [hzn_u, hzn_o]
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
      · norm_num
      · have hprod : 0 < (1 - t) * (projZ (plCurve V_sub (τ' (crossingOverIn (diagAt r) : ℤ))) -
            projZ (plCurve V_sub (τ' ((diagAt r).1 : ℤ)))) :=
          mul_pos (by linarith) (by linarith [hz0_lt])
        linarith [ht.1]
    have hProj_norm : ProjectsPolygonalWith V_norm piccirilloDiagram τ' := by
      have hfunXY : projXY ∘ plCurve V_norm = projXY ∘ plCurve V_sub := funext hNormXY_eq
      rcases hProj_sub with ⟨_, hSingle, hNonDegS, hVtxS, hMonoS, hPerS, hNonIntS, hOpenS, hVsS, hCrS⟩
      refine ⟨by rw [hLenNorm]; exact h3_N, hSingle, ?_, ?_, hMonoS, ?_, hNonIntS, ?_, ?_, ?_⟩
      · intro k
        have hkN : k.val < N := by rw [← hLenNorm]; exact k.isLt
        have heq1 : V_norm[k.val]'k.isLt = V_norm.getD k.val 0 := (List.getD_eq_getElem _ 0 k.isLt).symm
        have heq2 : V_norm[(k.val + 1) % V_norm.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            V_norm.getD ((k.val + 1) % N) 0 := by
          rw [← List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
          exact congrArg (fun m => V_norm.getD ((k.val + 1) % m) 0) hLenNorm
        rw [heq1, heq2, hNormGetD k.val hkN, hNormGetD _ (Nat.mod_lt _ (by omega))]
        have hs1 : V_sub[k.val]'hkN = V_sub.getD k.val 0 := (List.getD_eq_getElem _ 0 hkN).symm
        have hs2 : V_sub[(k.val + 1) % V_sub.length]'(Nat.mod_lt _ (by omega)) =
            V_sub.getD ((k.val + 1) % N) 0 := (List.getD_eq_getElem _ 0 (Nat.mod_lt _ (by omega))).symm
        have hnd := hNonDegS ⟨k.val, hkN⟩
        dsimp only at hnd
        rw [hs1, hs2] at hnd
        simpa [projXY, hMkR3_0, hMkR3_1] using hnd
      · intro j t hxy
        rw [hNormXY_eq, hNormXY_eq] at hxy
        rw [hLenNorm]
        exact hVtxS j t hxy
      · intro k
        rw [hLenNorm]
        exact hPerS k
      · intro j k s hs t ht hxy
        rw [hNormXY_eq, hNormXY_eq] at hxy
        rw [hLenNorm]
        exact hOpenS j k s hs t ht hxy
      · intro j k s hs
        rw [hNormXY_eq, hNormXY_eq]
        exact hVsS j k s hs
      · intro r
        have hcS := hCrS r
        dsimp only at hcS ⊢
        rw [hfunXY, hNormXY_eq, hNormXY_eq]
        have hr55 : r.val < 55 := by rw [← hLenDiag]; exact r.isLt
        have hget_r : piccirilloDiagram[r.val]'r.isLt = diagAt r.val :=
          (List.getD_eq_getElem piccirilloDiagram (0, 0, 0, 0, false) r.isLt).symm
        obtain ⟨hzu, hzo⟩ := hNormCrossZ r.val hr55
        refine ⟨hcS.1, ?_, ?_, hcS.2.2.2⟩
        · rw [hget_r, hzu, hzo]; norm_num
        · intro r' hr'
          rw [hNormXY_eq]
          exact hcS.2.2.1 r' hr'
    
    have hLocateTau'Ico : ∀ s ∈ Set.Ico (0 : ℝ) (N : ℝ),
        ∃ j : ℤ, 0 ≤ j ∧ j ≤ 110 ∧ τ' j ≤ s ∧ s < τ' (j + 1) := by
      have hTau'0_lt : τ' 0 < 0 := by
        have h := hTau'_step110 0
        norm_num at h
        linarith [hTau110']
      have hTau'111_gt : (N : ℝ) < τ' 111 := by
        have h := hTau'_step110 1
        norm_num at h
        linarith [hTau1']
      have hRec : ∀ (m : ℕ) (s : ℝ), τ' 0 ≤ s → s < τ' (m : ℤ) →
          ∃ j : ℤ, 0 ≤ j ∧ j < (m : ℤ) ∧ τ' j ≤ s ∧ s < τ' (j + 1) := by
        intro m
        induction m with
        | zero => intro s h0 hlt; simp at hlt; linarith
        | succ m ih =>
            intro s h0 hlt
            by_cases hs : s < τ' (m : ℤ)
            · obtain ⟨j, hj0, hjm, hlo, hhi⟩ := ih s h0 hs
              exact ⟨j, hj0, by omega, hlo, hhi⟩
            · exact ⟨(m : ℤ), by omega, by omega, le_of_not_gt hs, by simpa using hlt⟩
      intro s hs
      obtain ⟨j, hj0, hj111, hlo, hhi⟩ :=
        hRec 111 s (by linarith [hs.1]) (by simpa using lt_trans hs.2 hTau'111_gt)
      exact ⟨j, hj0, by omega, hlo, hhi⟩
    have hγ_simp : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSimplePoly (γ t) := by
      intro t ht
      refine ⟨by rw [hγ_len]; exact h3_N, ?_⟩
      intro s₁ hs₁ s₂ hs₂ heq
      rw [hγ_len] at hs₁ hs₂
      have hxy : projXY (plCurve V_sub s₁) = projXY (plCurve V_sub s₂) := by
        rw [← hγXY_eq t s₁, ← hγXY_eq t s₂, heq]
      obtain ⟨j₁, hj₁0, hj₁110, hs₁_lo, hs₁_hi⟩ := hLocateTau'Ico s₁ hs₁
      obtain ⟨j₂, hj₂0, hj₂110, hs₂_lo, hs₂_hi⟩ := hLocateTau'Ico s₂ hs₂
      by_cases hs₁_gt : τ' j₁ < s₁
      · by_cases hs₂_gt : τ' j₂ < s₂
        · obtain ⟨m, hm⟩ := hProj_sub.2.2.2.2.2.2.2.1 j₁ j₂ s₁ ⟨hs₁_gt, hs₁_hi⟩
            s₂ ⟨hs₂_gt, hs₂_hi⟩ hxy
          change s₁ - s₂ = (m : ℝ) * (N : ℝ) at hm
          have hposNR : (0 : ℝ) < (N : ℝ) := by positivity
          have hm0 : m = 0 := by
            by_cases hm_pos : 1 ≤ m
            · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
              nlinarith [hs₁.2, hs₂.1]
            · by_cases hm_neg : m ≤ -1
              · have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast hm_neg
                nlinarith [hs₁.1, hs₂.2]
              · omega
          rw [hm0] at hm; simp at hm; linarith
        · have hs₂_eq : s₂ = τ' j₂ := by linarith
          rw [hs₂_eq] at hxy
          exact absurd hxy (hProj_sub.2.2.2.2.2.2.2.2.1 j₁ j₂ s₁ ⟨hs₁_gt, hs₁_hi⟩)
      · have hs₁_eq : s₁ = τ' j₁ := by linarith
        by_cases hs₂_gt : τ' j₂ < s₂
        · rw [hs₁_eq] at hxy
          exact absurd hxy.symm (hProj_sub.2.2.2.2.2.2.2.2.1 j₂ j₁ s₂ ⟨hs₂_gt, hs₂_hi⟩)
        · have hs₂_eq : s₂ = τ' j₂ := by linarith
          have hTau'0_lt : τ' 0 < 0 := by
            have h := hTau'_step110 0
            norm_num at h
            linarith [hTau110']
          have hj₁_pos : 1 ≤ j₁ := by
            by_contra h; have hj0 : j₁ = 0 := by omega
            rw [hs₁_eq, hj0] at hs₁; linarith [hs₁.1]
          have hj₂_pos : 1 ≤ j₂ := by
            by_contra h; have hj0 : j₂ = 0 := by omega
            rw [hs₂_eq, hj0] at hs₂; linarith [hs₂.1]
          let a₁ : ℕ := j₁.toNat
          let a₂ : ℕ := j₂.toNat
          have ha₁_cast : (a₁ : ℤ) = j₁ := Int.toNat_of_nonneg (by omega)
          have ha₂_cast : (a₂ : ℤ) = j₂ := Int.toNat_of_nonneg (by omega)
          obtain ⟨r₁, hr₁_lt, hr₁⟩ := hPicArcCover a₁ (by omega) (by omega)
          obtain ⟨r₂, hr₂_lt, hr₂⟩ := hPicArcCover a₂ (by omega) (by omega)
          let rf₁ : Fin piccirilloDiagram.length := ⟨r₁, by rw [hLenDiag]; exact hr₁_lt⟩
          let rf₂ : Fin piccirilloDiagram.length := ⟨r₂, by rw [hLenDiag]; exact hr₂_lt⟩
          have hget₁ : piccirilloDiagram[rf₁.val]'rf₁.isLt = diagAt r₁ :=
            (List.getD_eq_getElem piccirilloDiagram (0, 0, 0, 0, false) rf₁.isLt).symm
          have hget₂ : piccirilloDiagram[rf₂.val]'rf₂.isLt = diagAt r₂ :=
            (List.getD_eq_getElem piccirilloDiagram (0, 0, 0, 0, false) rf₂.isLt).symm
          have hcr₁ := hProj_sub.2.2.2.2.2.2.2.2.2 rf₁
          have hcr₂ := hProj_sub.2.2.2.2.2.2.2.2.2 rf₂
          have hcr₁_xy : projXY (plCurve V_sub (τ' ((diagAt r₁).1 : ℤ))) =
              projXY (plCurve V_sub (τ' (crossingOverIn (diagAt r₁) : ℤ))) := by
            have h := hcr₁.1
            rw [hget₁] at h
            exact h
          have hcr₂_xy : projXY (plCurve V_sub (τ' ((diagAt r₂).1 : ℤ))) =
              projXY (plCurve V_sub (τ' (crossingOverIn (diagAt r₂) : ℤ))) := by
            have h := hcr₂.1
            rw [hget₂] at h
            exact h
          have hxy_u1 : projXY (plCurve V_sub s₁) = projXY (plCurve V_sub (τ' ((diagAt r₁).1 : ℤ))) := by
            rw [hs₁_eq, ← ha₁_cast]
            rcases hr₁ with h | h
            · rw [h]
            · rw [h]; exact hcr₁_xy.symm
          have hxy_u2 : projXY (plCurve V_sub s₂) = projXY (plCurve V_sub (τ' ((diagAt r₂).1 : ℤ))) := by
            rw [hs₂_eq, ← ha₂_cast]
            rcases hr₂ with h | h
            · rw [h]
            · rw [h]; exact hcr₂_xy.symm
          have hr_eq : r₁ = r₂ := by
            by_contra hr_ne
            have hfin_ne : rf₂ ≠ rf₁ := fun h => hr_ne (Fin.mk.inj h).symm
            have hdist := hcr₁.2.2.1 rf₂ hfin_ne
            rw [hget₁, hget₂] at hdist
            apply hdist
            rw [← hxy_u1, hxy, hxy_u2]
          subst hr_eq
          by_cases hj_eq : j₁ = j₂
          · rw [hs₁_eq, hs₂_eq, hj_eq]
          · have ha_ne : a₁ ≠ a₂ := by omega
            have hz_eq : projZ (plCurve (γ t) s₁) = projZ (plCurve (γ t) s₂) :=
              congrArg projZ heq
            have hz_lt := hγCrossZ_lt t ht r₁ hr₁_lt
            rw [hs₁_eq, hs₂_eq, ← ha₁_cast, ← ha₂_cast] at hz_eq
            rcases hr₁ with h1 | h1 <;> rcases hr₂ with h2 | h2
            · exact absurd (h1.trans h2.symm) ha_ne
            · rw [h1, h2] at hz_eq; linarith
            · rw [h1, h2] at hz_eq; linarith
            · exact absurd (h1.trans h2.symm) ha_ne
    have hEqvFlat : Relation.EqvGen PLDeltaStep V_sub V_norm := by
      have h := hEngine.2.1 N γ (by omega) (fun t _ => hγ_len t) hγ_cont hγ_simp
      rw [hγ0, hγ1] at h
      exact h
    let P_norm : PLKnot := ⟨V_norm, by rw [hLenNorm]; exact h3_N⟩
    have hSimp_norm : P_norm.IsSimple := by
      intro s t hs ht heq
      have h1 := (hγ_simp 1 ⟨zero_le_one, le_rfl⟩).2
      rw [hγ1] at h1
      exact h1 s hs t ht heq
    have hImgXY_norm : projXY '' P_norm.image = projXY '' P_sub.image := by
      unfold PLKnot.image
      change projXY '' (plCurve V_norm '' Set.Ico 0 (V_norm.length : ℝ)) =
        projXY '' (plCurve V_sub '' Set.Ico 0 (N : ℝ))
      rw [← Set.image_comp, ← Set.image_comp, hLenNorm]
      congr 1
      exact funext hNormXY_eq
    have hNorm : IsNormalizedPiccirilloPolygon P_norm := by
      refine ⟨hSimp_norm, ?_, τ', k_ray, η_ray, hProj_norm, hTau1', ?_, hGap8, ?_,
        hKray_lo, hKray_hi, hEta_ray_pos, ?_, ?_, ?_⟩
      · change 880 ≤ V_norm.length; rw [hLenNorm]; exact h880_N
      · change τ' 110 < (V_norm.length : ℝ); rw [hLenNorm]; exact hTau110'
      · intro i
        have hiN : i.val < N := Nat.lt_of_lt_of_eq i.isLt hLenNorm
        have hget : P_norm.vertices[i.val]'i.isLt = V_norm.getD i.val 0 :=
          (List.getD_eq_getElem V_norm 0 i.isLt).symm
        rw [hget, hNormGetD i.val hiN]
        change projZ (BraidClosure.mkR3 _ _ _) = _
        rw [projZ, hMkR3_2]
        have hlenP : P_norm.vertices.length = N := hLenNorm
        simp only [hlenP]
        rfl
      · change (projXY (plCurve V_norm (k_ray : ℝ))).2 < -η_ray
        rw [hNormXY_eq]; exact hBot_sub
      · change η_ray < (projXY (plCurve V_norm ((k_ray : ℝ) + 1))).2
        rw [hNormXY_eq]; exact hTop_sub
      · intro α hα
        change (let p_bot := projXY (plCurve V_norm (k_ray : ℝ))
          let p_top := projXY (plCurve V_norm ((k_ray : ℝ) + 1))
          let q := (1 - α) • p_bot + α • p_top
          q.2 ∈ Set.Icc (-η_ray) η_ray → ∀ x : ℝ, q.1 < x → (x, q.2) ∉ projXY '' P_norm.image)
        rw [hNormXY_eq (k_ray : ℝ), hNormXY_eq ((k_ray : ℝ) + 1), hImgXY_norm]
        exact hRay_sub α hα
    have hDelta_raw_norm : PLDeltaEquiv P_raw P_norm :=
      ⟨hSimp_raw, hSimp_norm,
        Relation.EqvGen.trans _ _ _ hDelta_raw_cen.2.2
          (Relation.EqvGen.trans _ _ _ hDelta_cen_sub.2.2 hEqvFlat)⟩
    exact ⟨P_norm, hNorm, hDelta_raw_norm⟩


theorem combinatorial_58_cell_incidence (tc : PicTargetCounts)
    (hPos : PicValidPosTarget tc) :
    PicCombinatorialCellSpec tc ∧
    ∀ (eval : PicSkelVert → ℝ × ℝ) (x : ℝ × ℝ),
      (∀ a b : ℝ × ℝ, edgeCrossInt b a x = -edgeCrossInt a b x) →
      ((List.finRange 58).map (fun f => wRay ((picPolyVertIDs tc f).map eval) x)).sum =
        edgeCrossInt (eval (PicSkelVert.box ⟨4, by decide⟩)) (eval (PicSkelVert.box ⟨5, by decide⟩)) x +
        edgeCrossInt (eval (PicSkelVert.box ⟨5, by decide⟩)) (eval (PicSkelVert.box ⟨0, by decide⟩)) x +
        edgeCrossInt (eval (PicSkelVert.box ⟨0, by decide⟩)) (eval (PicSkelVert.box ⟨1, by decide⟩)) x +
        edgeCrossInt (eval (PicSkelVert.box ⟨1, by decide⟩)) (eval (PicSkelVert.box ⟨2, by decide⟩)) x +
        edgeCrossInt (eval (PicSkelVert.box ⟨2, by decide⟩)) (eval (PicSkelVert.box ⟨3, by decide⟩)) x +
        edgeCrossInt (eval (PicSkelVert.box ⟨3, by decide⟩)) (eval (PicSkelVert.box ⟨4, by decide⟩)) x :=
by
  let cycAdjPairs : ∀ {α : Type}, List α → List (α × α) := fun L =>
    (List.finRange L.length).map (fun i =>
      (L[i.val]'i.isLt,
       L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
  have hGetCongr : ∀ {α : Type} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro _ _ _ _ _ _ rfl
    rfl
  
  have hChainNil : ∀ {α : Type}, chainAdjPairs ([] : List α) = [] := fun {_} => rfl
  have hChainSing : ∀ {α : Type} (a : α), chainAdjPairs [a] = [] := fun _ => rfl
  have hChainCons2 : ∀ {α : Type} (a b : α) (xs : List α),
      chainAdjPairs (a :: b :: xs) = (a, b) :: chainAdjPairs (b :: xs) := by
    intro α a b xs
    unfold chainAdjPairs
    have hlen1 : (a :: b :: xs).length - 1 = xs.length + 1 := rfl
    have hlen2 : (b :: xs).length - 1 = xs.length := rfl
    rw [hlen1, hlen2, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hChainMem : ∀ {α : Type} (V : List α) (e : α × α),
      e ∈ chainAdjPairs V → e.1 ∈ V ∧ e.2 ∈ V := by
    intro α V
    induction V with
    | nil => intro e he; simp [hChainNil] at he
    | cons a tl ih =>
      cases tl with
      | nil => intro e he; simp [hChainSing] at he
      | cons b xs =>
        intro e he
        rw [hChainCons2, List.mem_cons] at he
        rcases he with rfl | he
        · simp
        · obtain ⟨h1, h2⟩ := ih e he
          exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
  have hChainFst : ∀ {α : Type} (L : List α) (z : α) (e : α × α),
      e ∈ chainAdjPairs (L ++ [z]) → e.1 ∈ L := by
    intro α L z
    induction L with
    | nil => intro e he; simp [hChainSing] at he
    | cons y tl ih =>
      cases tl with
      | nil =>
        intro e he
        change e ∈ chainAdjPairs [y, z] at he
        rw [hChainCons2, hChainSing, List.mem_singleton] at he
        subst he
        simp
      | cons y₂ ys =>
        intro e he
        change e ∈ chainAdjPairs (y :: y₂ :: (ys ++ [z])) at he
        rw [hChainCons2, List.mem_cons] at he
        rcases he with rfl | he
        · simp
        · exact List.mem_cons_of_mem y (ih e he)
  have hChainNodupProps : ∀ {α : Type} (V : List α), V.Nodup →
      (∀ e ∈ chainAdjPairs V, e.1 ≠ e.2) ∧
      (chainAdjPairs V).Nodup ∧
      (∀ e ∈ chainAdjPairs V, (e.2, e.1) ∉ chainAdjPairs V) := by
    intro α V
    induction V with
    | nil => intro _; simp [hChainNil]
    | cons a tl ih =>
      cases tl with
      | nil => intro _; simp [hChainSing]
      | cons b xs =>
        intro hnd
        rw [List.nodup_cons] at hnd
        obtain ⟨ha_not, hnd_tl⟩ := hnd
        obtain ⟨hNe, hNd, hNoRev⟩ := ih hnd_tl
        rw [hChainCons2]
        have hab_ne : a ≠ b := fun h => ha_not (by simp [h])
        have ha_not_1 : ∀ e ∈ chainAdjPairs (b :: xs), e.1 ≠ a := by
          intro e he h; exact ha_not (h ▸ (hChainMem _ e he).1)
        have ha_not_2 : ∀ e ∈ chainAdjPairs (b :: xs), e.2 ≠ a := by
          intro e he h; exact ha_not (h ▸ (hChainMem _ e he).2)
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          rw [List.mem_cons] at he
          rcases he with rfl | he
          · exact hab_ne
          · exact hNe e he
        · rw [List.nodup_cons]
          exact ⟨fun hmem => ha_not_1 (a, b) hmem rfl, hNd⟩
        · intro e he hrev
          rw [List.mem_cons] at he hrev
          rcases he with rfl | he <;> rcases hrev with hrev | hrev
          · exact hab_ne (Prod.ext_iff.mp hrev).2
          · exact ha_not_2 (b, a) hrev rfl
          · exact ha_not_2 e he (Prod.ext_iff.mp hrev).1
          · exact hNoRev e he hrev
  have hChainSplice : ∀ {α : Type} (L₁ L₂ : List α) (x : α),
      chainAdjPairs (L₁ ++ x :: L₂) = chainAdjPairs (L₁ ++ [x]) ++ chainAdjPairs (x :: L₂) := by
    intro α L₁ L₂ x
    induction L₁ with
    | nil => simp [hChainSing]
    | cons a tl ih =>
      cases tl with
      | nil =>
        change chainAdjPairs (a :: x :: L₂) = chainAdjPairs [a, x] ++ chainAdjPairs (x :: L₂)
        rw [hChainCons2, hChainCons2, hChainSing, List.singleton_append]
      | cons b rest =>
        simp only [List.cons_append] at ih ⊢
        rw [hChainCons2, hChainCons2, ih, List.cons_append]
  have hChainRev : ∀ {α : Type} (L : List α),
      chainAdjPairs L.reverse = ((chainAdjPairs L).reverse).map Prod.swap := by
    intro α L
    induction L with
    | nil => simp [hChainNil]
    | cons a tl ih =>
      cases tl with
      | nil => simp [hChainSing]
      | cons b rest =>
        have hrev_eq : (a :: b :: rest).reverse = rest.reverse ++ b :: [a] := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hrev_eq, hChainSplice, show rest.reverse ++ [b] = (b :: rest).reverse by simp [List.reverse_cons]]
        rw [ih, hChainCons2, hChainCons2, hChainSing]
        simp [List.reverse_cons, List.map_append]
  have hChainLen : ∀ {α : Type} (W : List α), (chainAdjPairs W).length = W.length - 1 := by
    intro α W
    induction W with
    | nil => rfl
    | cons a tl ih =>
      cases tl with
      | nil => rfl
      | cons b rest =>
        rw [hChainCons2, List.length_cons, ih]
        rfl
  have hChainGet : ∀ {α : Type} (W : List α) (i : ℕ) (hi : i < (chainAdjPairs W).length),
      (chainAdjPairs W)[i]'hi =
        (W[i]'(by have := hChainLen W; omega), W[i + 1]'(by have := hChainLen W; omega)) := by
    intro α W
    induction W with
    | nil => intro i hi; simp [hChainNil] at hi
    | cons a tl ih =>
      cases tl with
      | nil => intro i hi; simp [hChainSing] at hi
      | cons b rest =>
        intro i hi
        cases i with
        | zero => simp [hChainCons2]
        | succ k =>
          have hk : k < (chainAdjPairs (b :: rest)).length := by
            rw [hChainCons2, List.length_cons] at hi; omega
          simp only [hChainCons2, List.getElem_cons_succ]
          exact ih k hk
  have hFinRangeVal : ∀ (n k : ℕ) (hk : k < (List.finRange n).length),
      ((List.finRange n)[k]'hk).val = k := by
    intro n k hk
    simp
  have hCycCons : ∀ {α : Type} (x : α) (xs : List α),
      cycAdjPairs (x :: xs) = chainAdjPairs ((x :: xs) ++ [x]) := by
    intro α x xs
    apply List.ext_getElem
    · simp [cycAdjPairs, hChainLen]
    · intro i hi₁ hi₂
      have hi : i < xs.length + 1 := by simpa [cycAdjPairs] using hi₁
      simp only [cycAdjPairs, List.getElem_map, hFinRangeVal]
      rw [hChainGet _ i hi₂]
      apply Prod.ext
      · dsimp only
        rw [List.getElem_append_left (by simp; omega)]
      · dsimp only
        by_cases hlt : i + 1 < xs.length + 1
        · have hlt' : i + 1 < (x :: xs).length := by simpa using hlt
          have hmod : (i + 1) % (x :: xs).length = i + 1 := Nat.mod_eq_of_lt hlt'
          rw [hGetCongr (x :: xs) _ hlt' hmod, List.getElem_append_left hlt']
        · have hi_eq : i = xs.length := by omega
          subst hi_eq
          have hmod : (xs.length + 1) % (x :: xs).length = 0 := Nat.mod_self (xs.length + 1)
          rw [hGetCongr (x :: xs) _ (Nat.zero_lt_succ xs.length) hmod]
          rw [List.getElem_append_right (by simp)]
          simp

  
  rcases hPos with ⟨hPos1, hPos2, hPosStd⟩
  let portArc : ℕ → ℕ := fun p => (diagramAllArcsFlat piccirilloDiagram).getD p 0
  let portEndCr : ℕ → Fin 55 := fun p =>
    let a := portArc p
    if refPortIn piccirilloDiagram p then picArcStartCrossing a else picArcEndCrossing a
  have hArcAudit :
      ((List.range 110).map (· + 1)).all (fun a =>
        decide (picArcStartCrossing a ≠ picArcEndCrossing a)) = true := by
    decide
  have hPortAudit :
      (List.range 55).all (fun r =>
        (List.range 4).all (fun j =>
          let p := 4 * r + j
          let a := portArc p
          decide (1 ≤ a ∧ a ≤ 110) &&
          decide ((if refPortIn piccirilloDiagram p then (picArcEndCrossing a).val else (picArcStartCrossing a).val) = r))) = true := by
    decide
  have hFaceAudit :
      (List.finRange 57).all (fun h =>
        let ps := picFacePorts h
        decide (2 ≤ ps.length) &&
        ps.all (· < 220) &&
        decide ((ps.map (· / 4)).Nodup) &&
        decide ((ps.map portArc).Nodup) &&
        (chainAdjPairs (ps ++ [ps.headD 0])).all
          (fun pq => decide ((portEndCr pq.1).val = pq.2 / 4))) = true := by
    decide
  let picFwdRevPairs : List (ℕ × ℕ) :=
    [(6, 175), (173, 17), (19, 116), (118, 52), (54, 155), (153, 65), (67, 188), (190, 164), (166, 179), (177, 57),
     (59, 129), (131, 107), (105, 40), (42, 68), (70, 15), (13, 181), (183, 123), (121, 8), (10, 20), (22, 140),
     (142, 16), (18, 36), (38, 53), (55, 115), (113, 64), (66, 184), (186, 165), (167, 147), (145, 91), (89, 205),
     (207, 192), (194, 96), (98, 77), (79, 3), (1, 75), (73, 101), (103, 144), (146, 191), (189, 187), (185, 152),
     (154, 112), (114, 119), (117, 39), (37, 172), (174, 132), (134, 124), (126, 32), (34, 85), (87, 199), (197, 29),
     (31, 48), (50, 156), (158, 104), (106, 76), (78, 97), (99, 168), (170, 11), (9, 33), (35, 203), (201, 45),
     (47, 215), (213, 80), (82, 28), (30, 12), (14, 160), (162, 43), (41, 157), (159, 63), (61, 219), (217, 176),
     (178, 100), (102, 88), (90, 143), (141, 133), (135, 7), (5, 148), (150, 44), (46, 24), (26, 84), (86, 120),
     (122, 169), (171, 211), (209, 204), (206, 72), (74, 56), (58, 216), (218, 93), (95, 51), (49, 69), (71, 163),
     (161, 180), (182, 196), (198, 108), (110, 212), (214, 151), (149, 137), (139, 127), (125, 21), (23, 208), (210, 195),
     (193, 0), (2, 128), (130, 60), (62, 92), (94, 83), (81, 109), (111, 27), (25, 200), (202, 136), (138, 4)]
  have hPairsAsMap :
      picFwdRevPairs = (List.range 110).map (fun k => picFwdRevPairs.getD k (0, 0)) := by
    decide
  have hPortPerm :
      List.Perm
        ((List.finRange 57).flatMap picFacePorts)
        (picFwdRevPairs.flatMap (fun pq => [pq.1, pq.2])) := by
    decide
  have hPairsSpec :
      (List.range 110).all (fun k =>
        let pq := picFwdRevPairs.getD k (0, 0)
        decide (portArc pq.1 = k + 1) &&
        decide (refPortIn piccirilloDiagram pq.1 = false) &&
        decide (portArc pq.2 = k + 1) &&
        decide (refPortIn piccirilloDiagram pq.2 = true)) = true := by
    decide
  have hArc73Segs : picArcTotalSegs tc 73 = tc.1.1 + tc.1.2 + 3 := by
    have hSO73 : picArcStartIsOver 73 = false := by decide
    have hEO73 : picArcEndIsOver 73 = true := by decide
    unfold picArcTotalSegs
    simp [hSO73, hEO73]
    omega
  have hSegsGe2 : ∀ a : ℕ, 1 ≤ a → a ≤ 110 → 2 ≤ picArcTotalSegs tc a := by
    intro a ha1 ha110
    by_cases ha73 : a = 73
    · subst ha73; rw [hArc73Segs]; omega
    · have hbeq : (a == 73) = false := beq_false_of_ne ha73
      have hlt : a - 1 < 110 := by omega
      have hstd := hPosStd ⟨a - 1, hlt⟩
      unfold picArcTotalSegs
      simp [hbeq, hlt]
      omega
  have hArcMemRange : ∀ a : ℕ, 1 ≤ a → a ≤ 110 → a ∈ (List.range 110).map (· + 1) := by
    intro a ha1 ha110
    exact List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), by omega⟩
  have hArcStartNeEnd : ∀ a : ℕ, 1 ≤ a → a ≤ 110 → picArcStartCrossing a ≠ picArcEndCrossing a := by
    intro a ha1 ha110
    have hall := List.all_eq_true.mp hArcAudit a (hArcMemRange a ha1 ha110)
    exact of_decide_eq_true hall
  have hPortFacts : ∀ p : ℕ, p < 220 →
      1 ≤ portArc p ∧ portArc p ≤ 110 ∧
      (if refPortIn piccirilloDiagram p then (picArcEndCrossing (portArc p)).val
       else (picArcStartCrossing (portArc p)).val) = p / 4 := by
    intro p hp
    have hr : p / 4 < 55 := by omega
    have hj : p % 4 < 4 := by omega
    have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
    have hall_r := List.all_eq_true.mp hPortAudit (p / 4) (List.mem_range.mpr hr)
    have hall_j := List.all_eq_true.mp hall_r (p % 4) (List.mem_range.mpr hj)
    simp only [hp_eq, Bool.and_eq_true, decide_eq_true_eq] at hall_j
    exact ⟨hall_j.1.1, hall_j.1.2, hall_j.2⟩

  
  let qa : PicSkelVert := PicSkelVert.arcInt 73 (picArc73QaIdx tc)
  let qb : PicSkelVert := PicSkelVert.arcInt 73 (picArc73QbIdx tc)
  have hQaValid : PicValidSkelVert tc qa := by
    dsimp [PicValidSkelVert, qa, picArc73QaIdx]
    rw [hArc73Segs]
    omega
  have hQbValid : PicValidSkelVert tc qb := by
    dsimp [PicValidSkelVert, qb, picArc73QbIdx]
    rw [hArc73Segs]
    omega
  have hQaNeQb : qa ≠ qb := by
    intro h
    injection h with _ hk
    dsimp [picArc73QaIdx, picArc73QbIdx] at hk
    omega
  have hArcVertProps : ∀ a : ℕ, 1 ≤ a → a ≤ 110 →
      (picArcVertIDs tc a).Nodup ∧
      ∀ v ∈ picArcVertIDs tc a,
        PicValidSkelVert tc v ∧
        (∀ b, v ≠ PicSkelVert.box b) ∧
        ((∃ r, v = PicSkelVert.crossing r) ∨ (∃ k, v = PicSkelVert.arcInt a k)) := by
    intro a ha1 ha110
    let mid := (List.range (picArcTotalSegs tc a - 1)).map (fun j => PicSkelVert.arcInt a (j + 1))
    have hMidNd : mid.Nodup := by
      refine List.Nodup.map (fun j₁ j₂ h => ?_) List.nodup_range
      injection h with _ hk
      omega
    have hMidNotCr : ∀ v ∈ mid, ∀ r, v ≠ PicSkelVert.crossing r := by
      intro v hv r h
      rcases List.mem_map.mp hv with ⟨j, _, hjeq⟩
      rw [← hjeq] at h
      injection h
    have hSneE : PicSkelVert.crossing (picArcStartCrossing a) ≠ PicSkelVert.crossing (picArcEndCrossing a) := by
      intro h
      injection h with hr
      exact hArcStartNeEnd a ha1 ha110 hr
    refine ⟨?_, ?_⟩
    · change ([PicSkelVert.crossing (picArcStartCrossing a)] ++ mid ++ [PicSkelVert.crossing (picArcEndCrossing a)]).Nodup
      rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · rw [List.nodup_append]
        refine ⟨List.nodup_singleton _, hMidNd, ?_⟩
        intro u hu v hv huv
        rw [List.mem_singleton] at hu
        exact hMidNotCr v hv _ (huv.symm.trans hu)
      · intro u hu v hv huv
        rw [List.mem_singleton] at hv
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with rfl | hu
        · exact hSneE (huv.trans hv)
        · exact hMidNotCr u hu _ (huv.trans hv)
    · intro v hv
      unfold picArcVertIDs at hv
      rw [List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hv
      rcases hv with (rfl | hv) | rfl
      · exact ⟨trivial, fun b h => by injection h, Or.inl ⟨_, rfl⟩⟩
      · rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        have hM := hSegsGe2 a ha1 ha110
        exact ⟨⟨ha1, ha110, by omega, by omega⟩, fun b h => by injection h, Or.inr ⟨j + 1, rfl⟩⟩
      · exact ⟨trivial, fun b h => by injection h, Or.inl ⟨_, rfl⟩⟩
  have hArcEdgeHasInt : ∀ a : ℕ, 1 ≤ a → a ≤ 110 →
      ∀ e ∈ chainAdjPairs (picArcVertIDs tc a),
        ∃ k, e.1 = PicSkelVert.arcInt a k ∨ e.2 = PicSkelVert.arcInt a k := by
    intro a ha1 ha110 e he
    have hM2 := hSegsGe2 a ha1 ha110
    let mid := (List.range (picArcTotalSegs tc a - 1)).map (fun j => PicSkelVert.arcInt a (j + 1))
    have hMidLen : 1 ≤ mid.length := by
      simp only [mid, List.length_map, List.length_range]
      omega
    cases hMid : mid with
    | nil => simp [hMid] at hMidLen
    | cons d ds =>
      have hV : picArcVertIDs tc a =
          PicSkelVert.crossing (picArcStartCrossing a) :: d :: (ds ++ [PicSkelVert.crossing (picArcEndCrossing a)]) := by
        unfold picArcVertIDs
        change ([PicSkelVert.crossing (picArcStartCrossing a)] ++ mid ++ [PicSkelVert.crossing (picArcEndCrossing a)]) = _
        rw [hMid]
        simp
      rw [hV, hChainCons2, List.mem_cons] at he
      have hd_mem : d ∈ mid := by simp [hMid]
      rcases he with rfl | he
      · rcases List.mem_map.mp hd_mem with ⟨j, _, rfl⟩
        exact ⟨j + 1, Or.inr rfl⟩
      · have he1 : e.1 ∈ d :: ds := hChainFst (d :: ds) _ e he
        rw [← hMid] at he1
        rcases List.mem_map.mp he1 with ⟨j, _, hjeq⟩
        exact ⟨j + 1, Or.inl hjeq.symm⟩
  have hInterArcDisj : ∀ a₁ a₂ : ℕ, 1 ≤ a₁ → a₁ ≤ 110 → 1 ≤ a₂ → a₂ ≤ 110 → a₁ ≠ a₂ →
      ∀ e₁ ∈ chainAdjPairs (picArcVertIDs tc a₁),
      ∀ e₂ ∈ chainAdjPairs (picArcVertIDs tc a₂),
        e₁ ≠ e₂ ∧ e₁ ≠ (e₂.2, e₂.1) := by
    intro a₁ a₂ ha₁1 ha₁110 ha₂1 ha₂110 hne e₁ he₁ e₂ he₂
    have hNotInt1In2 : ∀ k, PicSkelVert.arcInt a₁ k ∉ picArcVertIDs tc a₂ := by
      intro k hmem
      rcases (hArcVertProps a₂ ha₂1 ha₂110).2 _ hmem with ⟨_, _, ⟨r, hr⟩ | ⟨k₂, hk₂⟩⟩
      · injection hr
      · injection hk₂ with ha_eq _; exact hne ha_eq
    have hBoth : ¬ (e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1)) := by
      intro hor
      rcases e₁ with ⟨u₁, v₁⟩
      rcases e₂ with ⟨u₂, v₂⟩
      obtain ⟨k, hk | hk⟩ := hArcEdgeHasInt a₁ ha₁1 ha₁110 (u₁, v₁) he₁
      · dsimp only at hk
        rcases hor with h | h <;> injection h with hu hv
        · have hm := (hChainMem _ (u₂, v₂) he₂).1
          rw [← hu, hk] at hm
          exact hNotInt1In2 k hm
        · have hm := (hChainMem _ (u₂, v₂) he₂).2
          rw [← hu, hk] at hm
          exact hNotInt1In2 k hm
      · dsimp only at hk
        rcases hor with h | h <;> injection h with hu hv
        · have hm := (hChainMem _ (u₂, v₂) he₂).2
          rw [← hv, hk] at hm
          exact hNotInt1In2 k hm
        · have hm := (hChainMem _ (u₂, v₂) he₂).1
          rw [← hv, hk] at hm
          exact hNotInt1In2 k hm
    exact ⟨fun h => hBoth (Or.inl h), fun h => hBoth (Or.inr h)⟩
  have hKnotEdgesProps :
      (∀ e ∈ picSkelKnotEdgeIDs tc,
        PicValidSkelVert tc e.1 ∧ PicValidSkelVert tc e.2 ∧ e.1 ≠ e.2 ∧
        (∀ b, e.1 ≠ PicSkelVert.box b) ∧ (∀ b, e.2 ≠ PicSkelVert.box b)) ∧
      (picSkelKnotEdgeIDs tc).Nodup ∧
      (∀ e ∈ picSkelKnotEdgeIDs tc, (e.2, e.1) ∉ picSkelKnotEdgeIDs tc) := by
    have hFlatProps : ∀ (as : List ℕ), as.Nodup → (∀ a ∈ as, 1 ≤ a ∧ a ≤ 110) →
        (as.flatMap (fun a => chainAdjPairs (picArcVertIDs tc a))).Nodup ∧
        ∀ e ∈ as.flatMap (fun a => chainAdjPairs (picArcVertIDs tc a)),
          (e.2, e.1) ∉ as.flatMap (fun a => chainAdjPairs (picArcVertIDs tc a)) := by
      intro as
      induction as with
      | nil => intros; simp
      | cons a tl ih =>
        intro hnd hbounds
        rw [List.nodup_cons] at hnd
        obtain ⟨ha_not, hnd_tl⟩ := hnd
        obtain ⟨ha1, ha110⟩ := hbounds a (by simp)
        obtain ⟨hTlNd, hTlNoRev⟩ := ih hnd_tl (fun x hx => hbounds x (List.mem_cons_of_mem a hx))
        obtain ⟨_, hChNd, hChNoRev⟩ := hChainNodupProps _ (hArcVertProps a ha1 ha110).1
        simp only [List.flatMap_cons]
        refine ⟨List.nodup_append.mpr ⟨hChNd, hTlNd, ?_⟩, ?_⟩
        · intro e₁ he₁ e₂ he₂ heq
          rcases List.mem_flatMap.mp he₂ with ⟨a₂, ha₂, he₂'⟩
          obtain ⟨ha₂1, ha₂110⟩ := hbounds a₂ (List.mem_cons_of_mem a ha₂)
          exact (hInterArcDisj a a₂ ha1 ha110 ha₂1 ha₂110 (fun h => ha_not (h ▸ ha₂)) e₁ he₁ e₂ he₂').1 heq
        · intro e he hrev
          rw [List.mem_append] at he hrev
          rcases he with he | he <;> rcases hrev with hrev | hrev
          · exact hChNoRev e he hrev
          · rcases List.mem_flatMap.mp hrev with ⟨a₂, ha₂, hrev'⟩
            obtain ⟨ha₂1, ha₂110⟩ := hbounds a₂ (List.mem_cons_of_mem a ha₂)
            exact (hInterArcDisj a a₂ ha1 ha110 ha₂1 ha₂110 (fun h => ha_not (h ▸ ha₂)) e he (e.2, e.1) hrev').2 rfl
          · rcases List.mem_flatMap.mp he with ⟨a₂, ha₂, he'⟩
            obtain ⟨ha₂1, ha₂110⟩ := hbounds a₂ (List.mem_cons_of_mem a ha₂)
            exact (hInterArcDisj a a₂ ha1 ha110 ha₂1 ha₂110 (fun h => ha_not (h ▸ ha₂)) (e.2, e.1) hrev e he').2 rfl
          · exact hTlNoRev e he hrev
    have hRangeNd : ((List.range 110).map (· + 1)).Nodup :=
      List.Nodup.map (fun x y h => by omega) List.nodup_range
    have hRangeBounds : ∀ a ∈ (List.range 110).map (· + 1), 1 ≤ a ∧ a ≤ 110 := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      omega
    obtain ⟨hKNd, hKNoRev⟩ := hFlatProps _ hRangeNd hRangeBounds
    refine ⟨?_, hKNd, hKNoRev⟩
    intro e he
    unfold picSkelKnotEdgeIDs at he
    rcases List.mem_flatMap.mp he with ⟨a, ha, he_ch⟩
    obtain ⟨ha1, ha110⟩ := hRangeBounds a ha
    obtain ⟨hVNd, hVValid⟩ := hArcVertProps a ha1 ha110
    obtain ⟨h1_mem, h2_mem⟩ := hChainMem _ e he_ch
    exact ⟨(hVValid e.1 h1_mem).1, (hVValid e.2 h2_mem).1,
           (hChainNodupProps _ hVNd).1 e he_ch,
           (hVValid e.1 h1_mem).2.1, (hVValid e.2 h2_mem).2.1⟩
  have hCollarEdgesProps :
      (∀ e ∈ picSkelCollarEdgeIDs tc,
        PicValidSkelVert tc e.1 ∧ PicValidSkelVert tc e.2 ∧ e.1 ≠ e.2 ∧
        ∃ b, e.2 = PicSkelVert.box b) ∧
      (picSkelCollarEdgeIDs tc).Nodup ∧
      (∀ e ∈ picSkelCollarEdgeIDs tc, (e.2, e.1) ∉ picSkelCollarEdgeIDs tc) := by
    let box6 : List (PicSkelVert × PicSkelVert) :=
      [(PicSkelVert.box ⟨5, by decide⟩, PicSkelVert.box ⟨0, by decide⟩),
       (PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩),
       (PicSkelVert.box ⟨1, by decide⟩, PicSkelVert.box ⟨2, by decide⟩),
       (PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩),
       (PicSkelVert.box ⟨3, by decide⟩, PicSkelVert.box ⟨4, by decide⟩),
       (PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩)]
    have hBox6 :
        box6.Nodup ∧
        (∀ e ∈ box6, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ box6 ∧
          ∃ b₁ b₂, e.1 = PicSkelVert.box b₁ ∧ e.2 = PicSkelVert.box b₂) := by
      decide
    have hColEq : picSkelCollarEdgeIDs tc =
        (qa, PicSkelVert.box ⟨0, by decide⟩) :: (qb, PicSkelVert.box ⟨5, by decide⟩) :: box6 := rfl
    have hSndBox : ∀ e ∈ picSkelCollarEdgeIDs tc, ∃ b, e.2 = PicSkelVert.box b := by
      intro e he
      rw [hColEq, List.mem_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · obtain ⟨_, _, _, b₂, _, hb2⟩ := hBox6.2 e he
        exact ⟨b₂, hb2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have hb2 := hSndBox e he
      rw [hColEq, List.mem_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨hQaValid, trivial, fun h => by injection h, hb2⟩
      · exact ⟨hQbValid, trivial, fun h => by injection h, hb2⟩
      · obtain ⟨hne, _, b₁, b₂, hb1, hb2'⟩ := hBox6.2 e he
        exact ⟨hb1 ▸ trivial, hb2' ▸ trivial, hne, hb2⟩
    · rw [hColEq, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hBox6.1⟩
      · intro hmem
        rw [List.mem_cons] at hmem
        rcases hmem with h | hmem
        · exact hQaNeQb (Prod.ext_iff.mp h).1
        · obtain ⟨_, _, b₁, _, hb1, _⟩ := hBox6.2 _ hmem
          dsimp [qa] at hb1
          injection hb1
      · intro hmem
        obtain ⟨_, _, b₁, _, hb1, _⟩ := hBox6.2 _ hmem
        dsimp [qb] at hb1
        injection hb1
    · intro e he hrev
      rw [hColEq, List.mem_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · obtain ⟨b, hb⟩ := hSndBox _ hrev
        dsimp [qa] at hb
        injection hb
      · obtain ⟨b, hb⟩ := hSndBox _ hrev
        dsimp [qb] at hb
        injection hb
      · rw [hColEq, List.mem_cons, List.mem_cons] at hrev
        obtain ⟨_, hnot6, b₁, b₂, _, hb2⟩ := hBox6.2 e he
        rcases hrev with h | h | hrev
        · have h1 := (Prod.ext_iff.mp h).1
          rw [hb2] at h1
          dsimp [qa] at h1
          injection h1
        · have h1 := (Prod.ext_iff.mp h).1
          rw [hb2] at h1
          dsimp [qb] at h1
          injection h1
        · exact hnot6 hrev
  have hSkelValid : ∀ e ∈ picSkelEdgeIDs tc, PicValidSkelVert tc e.1 ∧ PicValidSkelVert tc e.2 ∧ e.1 ≠ e.2 := by
    intro e he
    rw [picSkelEdgeIDs, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨h1, h2, hne, _, _⟩ := hKnotEdgesProps.1 e he
      exact ⟨h1, h2, hne⟩
    · obtain ⟨h1, h2, hne, _⟩ := hCollarEdgesProps.1 e he
      exact ⟨h1, h2, hne⟩
  have hSkelNodupAndNoRev :
      (picSkelEdgeIDs tc).Nodup ∧ ∀ e ∈ picSkelEdgeIDs tc, (e.2, e.1) ∉ picSkelEdgeIDs tc := by
    refine ⟨List.nodup_append.mpr ⟨hKnotEdgesProps.2.1, hCollarEdgesProps.2.1, ?_⟩, ?_⟩
    · intro e₁ he₁ e₂ he₂ heq
      obtain ⟨_, _, _, _, hnotbox⟩ := hKnotEdgesProps.1 e₁ he₁
      obtain ⟨_, _, _, b, hb⟩ := hCollarEdgesProps.1 e₂ he₂
      exact hnotbox b ((Prod.ext_iff.mp heq).2.trans hb)
    · intro e he hrev
      rw [picSkelEdgeIDs, List.mem_append] at he hrev
      rcases he with he | he <;> rcases hrev with hrev | hrev
      · exact hKnotEdgesProps.2.2 e he hrev
      · obtain ⟨_, _, _, hnotbox1, _⟩ := hKnotEdgesProps.1 e he
        obtain ⟨_, _, _, b, hb⟩ := hCollarEdgesProps.1 (e.2, e.1) hrev
        exact hnotbox1 b hb
      · obtain ⟨_, _, _, hnotbox1, _⟩ := hKnotEdgesProps.1 (e.2, e.1) hrev
        obtain ⟨_, _, _, b, hb⟩ := hCollarEdgesProps.1 e he
        exact hnotbox1 b hb
      · exact hCollarEdgesProps.2.2 e he hrev
  have hSkelUniq : ∀ i₁ i₂ : Fin (picSkelEdgeIDs tc).length,
      let e₁ := (picSkelEdgeIDs tc)[i₁.val]'i₁.isLt
      let e₂ := (picSkelEdgeIDs tc)[i₂.val]'i₂.isLt
      (e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1)) → i₁ = i₂ := by
    intro i₁ i₂
    dsimp only
    intro hor
    rcases hor with heq | hswap
    · exact Fin.ext ((hSkelNodupAndNoRev.1.getElem_inj_iff).mp heq)
    · exfalso
      have he₁_mem : (picSkelEdgeIDs tc)[i₁.val]'i₁.isLt ∈ picSkelEdgeIDs tc := List.getElem_mem _
      have he₂_mem : (picSkelEdgeIDs tc)[i₂.val]'i₂.isLt ∈ picSkelEdgeIDs tc := List.getElem_mem _
      rw [hswap] at he₁_mem
      exact hSkelNodupAndNoRev.2 _ he₂_mem he₁_mem

  
  let dirCh : ℕ → List PicSkelVert := fun p =>
    let ch := picArcVertIDs tc (portArc p)
    if refPortIn piccirilloDiagram p then ch.reverse else ch
  have hDirChProps : ∀ p : ℕ, ∀ hp : p < 220,
      (∃ m : List PicSkelVert,
        (dirCh p).dropLast = PicSkelVert.crossing ⟨p / 4, by omega⟩ :: m ∧
        (dirCh p).dropLast ++ [PicSkelVert.crossing (portEndCr p)] = dirCh p) ∧
      ((dirCh p).dropLast).length = picArcTotalSegs tc (portArc p) ∧
      ((dirCh p).dropLast).Nodup ∧
      ∀ v ∈ (dirCh p).dropLast,
        PicValidSkelVert tc v ∧
        (∀ b, v ≠ PicSkelVert.box b) ∧
        ((∃ r : Fin 55, v = PicSkelVert.crossing r ∧ r.val = p / 4) ∨
         (∃ k, v = PicSkelVert.arcInt (portArc p) k)) := by
    intro p hp
    obtain ⟨ha1, ha110, hStartEq⟩ := hPortFacts p hp
    have hp4 : p / 4 < 55 := by omega
    have hM := hSegsGe2 (portArc p) ha1 ha110
    obtain ⟨hChNd, _⟩ := hArcVertProps (portArc p) ha1 ha110
    let mid := (List.range (picArcTotalSegs tc (portArc p) - 1)).map
      (fun j => PicSkelVert.arcInt (portArc p) (j + 1))
    by_cases href : refPortIn piccirilloDiagram p = true
    · simp only [href, ↓reduceIte] at hStartEq
      have hs : picArcEndCrossing (portArc p) = ⟨p / 4, hp4⟩ := Fin.ext hStartEq
      have hpe : portEndCr p = picArcStartCrossing (portArc p) := by
        dsimp [portEndCr]; simp only [href, ↓reduceIte]
      have hdir : dirCh p =
          (PicSkelVert.crossing ⟨p / 4, hp4⟩ :: mid.reverse) ++
            [PicSkelVert.crossing (portEndCr p)] := by
        dsimp [dirCh]
        simp only [href, ↓reduceIte, hpe]
        unfold picArcVertIDs
        rw [hs]
        simp [mid, List.reverse_append]
      have hdrop : (dirCh p).dropLast = PicSkelVert.crossing ⟨p / 4, hp4⟩ :: mid.reverse := by
        rw [hdir, List.dropLast_concat]
      refine ⟨⟨mid.reverse, hdrop, by rw [hdrop, ← hdir]⟩, ?_, ?_, ?_⟩
      · rw [hdrop, List.length_cons, List.length_reverse]
        simp only [mid, List.length_map, List.length_range]
        omega
      · have hDirNd : (dirCh p).Nodup := by
          dsimp [dirCh]; simp only [href, ↓reduceIte]; exact List.nodup_reverse.mpr hChNd
        exact hDirNd.sublist (List.dropLast_sublist _)
      · intro v hv
        rw [hdrop, List.mem_cons, List.mem_reverse] at hv
        rcases hv with rfl | hv
        · exact ⟨trivial, fun b h => by injection h, Or.inl ⟨_, rfl, rfl⟩⟩
        · rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj
          exact ⟨⟨ha1, ha110, by omega, by omega⟩, fun b h => by injection h, Or.inr ⟨j + 1, rfl⟩⟩
    · have href_f : refPortIn piccirilloDiagram p = false := Bool.eq_false_iff.mpr href
      simp only [href_f, Bool.false_eq_true, ↓reduceIte] at hStartEq
      have hs : picArcStartCrossing (portArc p) = ⟨p / 4, hp4⟩ := Fin.ext hStartEq
      have hpe : portEndCr p = picArcEndCrossing (portArc p) := by
        dsimp [portEndCr]; simp only [href_f, Bool.false_eq_true, ↓reduceIte]
      have hdir : dirCh p =
          (PicSkelVert.crossing ⟨p / 4, hp4⟩ :: mid) ++
            [PicSkelVert.crossing (portEndCr p)] := by
        dsimp [dirCh]
        simp only [href_f, Bool.false_eq_true, ↓reduceIte, hpe]
        unfold picArcVertIDs
        rw [hs]
        rfl
      have hdrop : (dirCh p).dropLast = PicSkelVert.crossing ⟨p / 4, hp4⟩ :: mid := by
        rw [hdir, List.dropLast_concat]
      refine ⟨⟨mid, hdrop, by rw [hdrop, ← hdir]⟩, ?_, ?_, ?_⟩
      · rw [hdrop, List.length_cons]
        simp only [mid, List.length_map, List.length_range]
        omega
      · have hDirNd : (dirCh p).Nodup := by
          dsimp [dirCh]; simp only [href_f, Bool.false_eq_true, ↓reduceIte]; exact hChNd
        exact hDirNd.sublist (List.dropLast_sublist _)
      · intro v hv
        rw [hdrop, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ⟨trivial, fun b h => by injection h, Or.inl ⟨_, rfl, rfl⟩⟩
        · rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj
          exact ⟨⟨ha1, ha110, by omega, by omega⟩, fun b h => by injection h, Or.inr ⟨j + 1, rfl⟩⟩
  have hRawFaceProps : ∀ h : Fin 57,
      3 ≤ (picRawFaceVertIDs tc h).length ∧
      (picRawFaceVertIDs tc h).Nodup ∧
      ∀ v ∈ picRawFaceVertIDs tc h, PicValidSkelVert tc v ∧ (∀ b, v ≠ PicSkelVert.box b) := by
    intro h
    have hall := List.all_eq_true.mp hFaceAudit h (List.mem_finRange h)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hall
    obtain ⟨⟨⟨⟨hps_ge2, hps_lt220⟩, hDivNd⟩, hArcNd⟩, _⟩ := hall
    have hRawEq : picRawFaceVertIDs tc h = (picFacePorts h).flatMap (fun p => (dirCh p).dropLast) := rfl
    have hFlatNdAndLen : ∀ qs : List ℕ,
        (∀ q ∈ qs, q < 220) →
        (qs.map (· / 4)).Nodup →
        (qs.map portArc).Nodup →
        2 * qs.length ≤ (qs.flatMap (fun q => (dirCh q).dropLast)).length ∧
        (qs.flatMap (fun q => (dirCh q).dropLast)).Nodup := by
      intro qs
      induction qs with
      | nil => intros; simp
      | cons q tl ih =>
        intro hlt hnd1 hnd2
        have hq : q < 220 := hlt q (by simp)
        rw [List.map_cons, List.nodup_cons] at hnd1 hnd2
        obtain ⟨hTlLen, hTlNd⟩ := ih (fun x hx => hlt x (List.mem_cons_of_mem q hx)) hnd1.2 hnd2.2
        obtain ⟨_, hDLen, hDNd, hDMem⟩ := hDirChProps q hq
        have hM := hSegsGe2 (portArc q) (hPortFacts q hq).1 (hPortFacts q hq).2.1
        simp only [List.flatMap_cons, List.length_cons, List.length_append]
        refine ⟨by omega, List.nodup_append.mpr ⟨hDNd, hTlNd, ?_⟩⟩
        intro u hu v hv huv
        rcases List.mem_flatMap.mp hv with ⟨q₂, hq₂, hv'⟩
        have hq₂_lt : q₂ < 220 := hlt q₂ (List.mem_cons_of_mem q hq₂)
        obtain ⟨_, _, htag₁⟩ := hDMem u hu
        obtain ⟨_, _, htag₂⟩ := (hDirChProps q₂ hq₂_lt).2.2.2 v hv'
        rw [huv] at htag₁
        rcases htag₁ with ⟨r₁, rfl, hr₁⟩ | ⟨k₁, rfl⟩ <;>
          rcases htag₂ with ⟨r₂, hr₂_eq, hr₂⟩ | ⟨k₂, hk₂_eq⟩
        · injection hr₂_eq with hreq
          have hdiv_eq : q / 4 = q₂ / 4 := by rw [← hr₁, ← hr₂, hreq]
          exact hnd1.1 (List.mem_map.mpr ⟨q₂, hq₂, hdiv_eq.symm⟩)
        · injection hk₂_eq
        · injection hr₂_eq
        · injection hk₂_eq with ha_eq _
          exact hnd2.1 (List.mem_map.mpr ⟨q₂, hq₂, ha_eq.symm⟩)
    obtain ⟨hGe2PsLen, hRawNd⟩ := hFlatNdAndLen (picFacePorts h) hps_lt220 hDivNd hArcNd
    refine ⟨by rw [hRawEq]; omega, by rwa [hRawEq], ?_⟩
    intro v hv
    rw [hRawEq] at hv
    rcases List.mem_flatMap.mp hv with ⟨p, hp_mem, hv_d⟩
    obtain ⟨hval, hnb, _⟩ := (hDirChProps p (hps_lt220 p hp_mem)).2.2.2 v hv_d
    exact ⟨hval, hnb⟩
  have hPolyVertsProps : ∀ f : Fin 58,
      3 ≤ (picPolyVertIDs tc f).length ∧
      (picPolyVertIDs tc f).Nodup ∧
      ∀ v ∈ picPolyVertIDs tc f, PicValidSkelVert tc v := by
    intro f
    unfold picPolyVertIDs
    split_ifs with h0 h55 h56
    · obtain ⟨hL, hN, hV⟩ := hRawFaceProps ⟨0, by decide⟩
      exact ⟨hL, hN, fun v hv => (hV v hv).1⟩
    · obtain ⟨hL, hN, hV⟩ := hRawFaceProps ⟨f.val + 1, by omega⟩
      exact ⟨hL, hN, fun v hv => (hV v hv).1⟩
    · refine ⟨by simp, ?_, ?_⟩
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, by decide⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h | h)
          · exact hQaNeQb h
          · dsimp [qa] at h; injection h
          · dsimp [qa] at h; injection h
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h) <;> (dsimp [qb] at h; injection h)
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hQaValid
        · exact hQbValid
        · trivial
        · trivial
    · 
      let f21 := picRawFaceVertIDs tc ⟨1, by decide⟩
      obtain ⟨hf21Len, hf21Nd, hf21Val⟩ := hRawFaceProps ⟨1, by decide⟩
      have hQbEq : picF21QbIdx tc = picF21QaIdx tc + 1 := rfl
      have hPart : f21.take (picF21QaIdx tc + 1) ++ f21.drop (picF21QbIdx tc) = f21 := by
        rw [hQbEq]; exact List.take_append_drop _ f21
      let rotF21 := f21.drop (picF21QbIdx tc) ++ f21.take (picF21QaIdx tc + 1)
      have hRotPerm : rotF21.Perm f21 := by
        dsimp [rotF21]
        exact List.perm_append_comm.trans (by rw [hPart])
      have hRotNd : rotF21.Nodup := by
        dsimp [rotF21]
        exact List.nodup_append_comm.mp (hPart.symm ▸ hf21Nd)
      let boxList : List PicSkelVert :=
        [PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩,
         PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩,
         PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩]
      have hBoxNd : boxList.Nodup := by decide
      refine ⟨?_, List.nodup_append.mpr ⟨hRotNd, hBoxNd, ?_⟩, ?_⟩
      · have hRotLen : rotF21.length = f21.length := hRotPerm.length_eq
        change 3 ≤ (rotF21 ++ boxList).length
        rw [List.length_append, hRotLen]
        have : boxList.length = 6 := rfl
        omega
      · intro u hu v hv huv
        have hu_f21 : u ∈ f21 := hRotPerm.mem_iff.mp hu
        dsimp [boxList] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (hf21Val u hu_f21).2 _ huv
      · intro v hv
        change v ∈ rotF21 ++ boxList at hv
        rw [List.mem_append] at hv
        rcases hv with hv | hv
        · exact (hf21Val v (hRotPerm.mem_iff.mp hv)).1
        · dsimp [boxList] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

  
  have hLinkedFlatten : ∀ (ps : List ℕ) (q : ℕ) (hne : ps ≠ []) (hq : q < 220)
      (hlt : ∀ p ∈ ps, p < 220)
      (hlink : ∀ pq ∈ chainAdjPairs (ps ++ [q]), (portEndCr pq.1).val = pq.2 / 4),
      (∃ tail : List PicSkelVert,
        ps.flatMap (fun p => (dirCh p).dropLast) =
          PicSkelVert.crossing ⟨(ps.headD 0) / 4, by
            cases hps : ps with
            | nil => exact False.elim (hne hps)
            | cons p₀ _ => simp only [List.headD_cons]; have := hlt p₀ (by simp [hps]); omega⟩ :: tail) ∧
      chainAdjPairs
        ((ps.flatMap (fun p => (dirCh p).dropLast)) ++
          [PicSkelVert.crossing ⟨q / 4, by omega⟩]) =
        ps.flatMap (fun p => chainAdjPairs (dirCh p)) := by
    intro ps q
    induction ps with
    | nil => intro hne; exact False.elim (hne rfl)
    | cons p₁ tl ih =>
      cases tl with
      | nil =>
        intro _ hq hlt hlink
        have hp₁ : p₁ < 220 := hlt p₁ (by simp)
        obtain ⟨⟨m₁, hdrop₁, hcat₁⟩, _, _, _⟩ := hDirChProps p₁ hp₁
        have hsig_eq : (portEndCr p₁).val = q / 4 := by
          apply hlink (p₁, q)
          change (p₁, q) ∈ chainAdjPairs [p₁, q]
          rw [hChainCons2, hChainSing, List.mem_singleton]
        have hfin_eq : portEndCr p₁ = ⟨q / 4, by omega⟩ := Fin.ext hsig_eq
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.headD_cons]
        refine ⟨⟨m₁, hdrop₁⟩, ?_⟩
        rw [← hfin_eq, hcat₁]
      | cons p₂ rest =>
        intro _ hq hlt hlink
        have hp₁ : p₁ < 220 := hlt p₁ (by simp)
        have hp₂ : p₂ < 220 := hlt p₂ (by simp)
        have hlink12 : (portEndCr p₁).val = p₂ / 4 := by
          apply hlink (p₁, p₂)
          change (p₁, p₂) ∈ chainAdjPairs (p₁ :: p₂ :: (rest ++ [q]))
          rw [hChainCons2]
          simp
        have hlink_rest : ∀ pq ∈ chainAdjPairs ((p₂ :: rest) ++ [q]),
            (portEndCr pq.1).val = pq.2 / 4 := by
          intro pq hpq
          apply hlink pq
          change pq ∈ chainAdjPairs (p₁ :: p₂ :: (rest ++ [q]))
          rw [hChainCons2]
          exact List.mem_cons_of_mem _ hpq
        obtain ⟨⟨tail₂, hhead₂⟩, hih⟩ :=
          ih (List.cons_ne_nil _ _) hq (fun x hx => hlt x (List.mem_cons_of_mem p₁ hx)) hlink_rest
        obtain ⟨⟨m₁, hdrop₁, hcat₁⟩, _, _, _⟩ := hDirChProps p₁ hp₁
        have hfin12 : portEndCr p₁ = ⟨p₂ / 4, by omega⟩ := Fin.ext hlink12
        simp only [List.headD_cons] at hhead₂
        refine ⟨⟨m₁ ++ ((p₂ :: rest).flatMap (fun p => (dirCh p).dropLast)), ?_⟩, ?_⟩
        · simp only [List.flatMap_cons, List.headD_cons, hdrop₁, List.cons_append]
        · change chainAdjPairs
              (((dirCh p₁).dropLast ++ (p₂ :: rest).flatMap (fun p => (dirCh p).dropLast)) ++
                [PicSkelVert.crossing ⟨q / 4, by omega⟩]) =
            chainAdjPairs (dirCh p₁) ++ (p₂ :: rest).flatMap (fun p => chainAdjPairs (dirCh p))
          rw [List.append_assoc, hhead₂, List.cons_append, hChainSplice]
          rw [← hfin12, hcat₁, hfin12, ← List.cons_append, ← hhead₂, hih]
  have hRawCyc : ∀ h : Fin 57,
      cycAdjPairs (picRawFaceVertIDs tc h) =
        (picFacePorts h).flatMap (fun p => chainAdjPairs (dirCh p)) := by
    intro h
    have hall := List.all_eq_true.mp hFaceAudit h (List.mem_finRange h)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hall
    obtain ⟨⟨⟨⟨hps_ge2, hps_lt220⟩, _⟩, _⟩, hlink⟩ := hall
    have hps_ne : picFacePorts h ≠ [] := by
      intro hemp; rw [hemp] at hps_ge2; simp at hps_ge2
    have hq_mem : (picFacePorts h).headD 0 ∈ picFacePorts h := by
      cases hps : picFacePorts h with
      | nil => exact False.elim (hps_ne hps)
      | cons p₀ _ => simp
    have hq_lt : (picFacePorts h).headD 0 < 220 := hps_lt220 _ hq_mem
    obtain ⟨⟨tail, hhead⟩, hflat⟩ :=
      hLinkedFlatten (picFacePorts h) ((picFacePorts h).headD 0) hps_ne hq_lt hps_lt220 hlink
    change cycAdjPairs ((picFacePorts h).flatMap (fun p => (dirCh p).dropLast)) = _
    rw [hhead, hCycCons, ← hhead, hflat]
  let C_cancel : List (PicSkelVert × PicSkelVert) :=
    [(qa, PicSkelVert.box ⟨0, by decide⟩),
     (PicSkelVert.box ⟨0, by decide⟩, qa),
     (qb, PicSkelVert.box ⟨5, by decide⟩),
     (PicSkelVert.box ⟨5, by decide⟩, qb)]
  let B_6 : List (PicSkelVert × PicSkelVert) :=
    [(PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩),
     (PicSkelVert.box ⟨5, by decide⟩, PicSkelVert.box ⟨0, by decide⟩),
     (PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩),
     (PicSkelVert.box ⟨1, by decide⟩, PicSkelVert.box ⟨2, by decide⟩),
     (PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩),
     (PicSkelVert.box ⟨3, by decide⟩, PicSkelVert.box ⟨4, by decide⟩)]
  have hCollarSplicePerm :
      (cycAdjPairs (picPolyVertIDs tc ⟨56, by decide⟩) ++
       cycAdjPairs (picPolyVertIDs tc ⟨57, by decide⟩)).Perm
        (cycAdjPairs (picRawFaceVertIDs tc ⟨1, by decide⟩) ++ C_cancel ++ B_6) := by
    let f21 := picRawFaceVertIDs tc ⟨1, by decide⟩
    have hf21_eq : f21 = (dirCh 143).dropLast ++ ([89, 204, 208, 22].flatMap (fun p => (dirCh p).dropLast)) := rfl
    have hp143A : portArc 143 = 73 := by decide
    have hp143Ref : refPortIn piccirilloDiagram 143 = true := by decide
    let mid73 := (List.range (picArcTotalSegs tc 73 - 1)).map (fun j => PicSkelVert.arcInt 73 (j + 1))
    have hd143_eq : (dirCh 143).dropLast =
        PicSkelVert.crossing (picArcEndCrossing 73) :: mid73.reverse := by
      have hch143 : dirCh 143 = (picArcVertIDs tc 73).reverse := by
        dsimp [dirCh]; simp only [hp143Ref, ↓reduceIte, hp143A]
      have hrev73 : (picArcVertIDs tc 73).reverse =
          (PicSkelVert.crossing (picArcEndCrossing 73) :: mid73.reverse) ++
            [PicSkelVert.crossing (picArcStartCrossing 73)] := by
        unfold picArcVertIDs
        simp [mid73, List.reverse_append]
      rw [hch143, hrev73, List.dropLast_concat]
    have hd143_len : ((dirCh 143).dropLast).length = picArcTotalSegs tc 73 := by
      rw [hd143_eq, List.length_cons, List.length_reverse]
      simp only [mid73, List.length_map, List.length_range]
      rw [hArc73Segs]
      omega
    have hd143_get : ∀ m : ℕ, 1 ≤ m → ∀ hm : m < ((dirCh 143).dropLast).length,
        f21[m]'(by rw [hf21_eq, List.length_append]; omega) =
          PicSkelVert.arcInt 73 (picArcTotalSegs tc 73 - m) := by
      intro m hm1 hm
      have hf21_left : f21[m]'(by rw [hf21_eq, List.length_append]; omega) = ((dirCh 143).dropLast)[m]'hm := by
        simp only [hf21_eq]
        exact List.getElem_append_left hm
      rw [hf21_left]
      cases m with
      | zero => omega
      | succ j =>
        have hj_rev : j < mid73.reverse.length := by
          rw [hd143_eq, List.length_cons] at hm; omega
        have hcons : ((dirCh 143).dropLast)[j + 1]'hm = (mid73.reverse)[j]'hj_rev := by
          simp only [hd143_eq, List.getElem_cons_succ]
        rw [hcons, List.getElem_reverse hj_rev]
        simp only [mid73, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
        congr 1
        rw [hd143_len] at hm
        omega
    let idx := picF21QaIdx tc
    have hidx_pos : 1 ≤ idx := by dsimp [idx, picF21QaIdx]; omega
    have hQbEq : picF21QbIdx tc = idx + 1 := rfl
    have hidx1_lt_d143 : idx + 1 < ((dirCh 143).dropLast).length := by
      rw [hd143_len, hArc73Segs]; dsimp [idx, picF21QaIdx]; omega
    have hidx1_lt_f21 : idx + 1 < f21.length := by
      rw [hf21_eq, List.length_append]; omega
    have hidx_lt_f21 : idx < f21.length := by omega
    have hf21_qa : f21[idx]'hidx_lt_f21 = qa := by
      rw [hd143_get idx hidx_pos (by omega)]
      dsimp [qa, idx, picF21QaIdx, picArc73QaIdx]
      rw [hArc73Segs]
      congr 1
      omega
    have hf21_qb : f21[idx + 1]'hidx1_lt_f21 = qb := by
      rw [hd143_get (idx + 1) (by omega) hidx1_lt_d143]
      dsimp [qb, idx, picF21QaIdx, picArc73QbIdx]
      rw [hArc73Segs]
      congr 1
      omega
    let A_pre := f21.take idx
    let B_suf := f21.drop (idx + 2)
    have hApre_len : A_pre.length = idx := List.length_take_of_le (by omega)
    cases hA : A_pre with
    | nil => simp [hA] at hApre_len; omega
    | cons u₀ A_mid =>
      have hTakeIdx1 : f21.take (idx + 1) = (u₀ :: A_mid) ++ [qa] := by
        rw [← List.take_concat_get' f21 idx hidx_lt_f21, hf21_qa, ← hA]
      have hDropIdx1 : f21.drop (idx + 1) = qb :: B_suf := by
        rw [List.drop_eq_getElem_cons hidx1_lt_f21, hf21_qb]
      have hf21_split : f21 = ((u₀ :: A_mid) ++ [qa]) ++ (qb :: B_suf) := by
        rw [← hTakeIdx1, ← hDropIdx1, List.take_append_drop]
      let X₁ := chainAdjPairs ((u₀ :: A_mid) ++ [qa])
      let X₂ := chainAdjPairs (qb :: B_suf ++ [u₀])
      have hCycF21 : cycAdjPairs f21 = X₁ ++ [(qa, qb)] ++ X₂ := by
        have hf21_cons : f21 = u₀ :: (A_mid ++ [qa] ++ (qb :: B_suf)) := by
          rw [hf21_split]; simp [List.append_assoc]
        have harg : (u₀ :: (A_mid ++ [qa] ++ (qb :: B_suf))) ++ [u₀] =
            ((u₀ :: A_mid) ++ [qa]) ++ qb :: (B_suf ++ [u₀]) := by
          simp [List.append_assoc]
        have harg2 : ((u₀ :: A_mid) ++ [qa]) ++ [qb] = (u₀ :: A_mid) ++ qa :: [qb] := by
          simp [List.append_assoc]
        rw [hf21_cons, hCycCons, harg, hChainSplice, harg2, hChainSplice, hChainCons2, hChainSing]
        simp only [X₁, X₂, List.cons_append]
      have hQ56_eq : picPolyVertIDs tc ⟨56, by decide⟩ =
          [qa, qb, PicSkelVert.box ⟨5, by decide⟩, PicSkelVert.box ⟨0, by decide⟩] := rfl
      have hCycQ56 : cycAdjPairs (picPolyVertIDs tc ⟨56, by decide⟩) =
          [(qa, qb),
           (qb, PicSkelVert.box ⟨5, by decide⟩),
           (PicSkelVert.box ⟨5, by decide⟩, PicSkelVert.box ⟨0, by decide⟩),
           (PicSkelVert.box ⟨0, by decide⟩, qa)] := by
        rw [hQ56_eq, hCycCons]
        simp only [List.cons_append, List.nil_append, hChainCons2, hChainSing]
      have hQ57_eq : picPolyVertIDs tc ⟨57, by decide⟩ =
          (qb :: B_suf) ++ ((u₀ :: A_mid) ++ [qa]) ++
            [PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩,
             PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩,
             PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩] := by
        change f21.drop (picF21QbIdx tc) ++ f21.take (idx + 1) ++ _ = _
        rw [hQbEq, hDropIdx1, hTakeIdx1]
      have hCycQ57 : cycAdjPairs (picPolyVertIDs tc ⟨57, by decide⟩) =
          X₂ ++ X₁ ++
            [(qa, PicSkelVert.box ⟨0, by decide⟩),
             (PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩),
             (PicSkelVert.box ⟨1, by decide⟩, PicSkelVert.box ⟨2, by decide⟩),
             (PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩),
             (PicSkelVert.box ⟨3, by decide⟩, PicSkelVert.box ⟨4, by decide⟩),
             (PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩),
             (PicSkelVert.box ⟨5, by decide⟩, qb)] := by
        have hQ57_cons : picPolyVertIDs tc ⟨57, by decide⟩ =
            qb :: (B_suf ++ (u₀ :: A_mid) ++ [qa] ++
              [PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩,
               PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩,
               PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩]) := by
          rw [hQ57_eq]; simp [List.append_assoc]
        have harg : (qb :: (B_suf ++ (u₀ :: A_mid) ++ [qa] ++
              [PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩,
               PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩,
               PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩])) ++ [qb] =
            (qb :: B_suf) ++ u₀ :: (A_mid ++ qa ::
              [PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩,
               PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩,
               PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩, qb]) := by
          simp [List.append_assoc]
        have harg2 : u₀ :: (A_mid ++ qa ::
              [PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩,
               PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩,
               PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩, qb]) =
            (u₀ :: A_mid) ++ qa ::
              [PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩,
               PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩,
               PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩, qb] := by
          simp
        rw [hQ57_cons, hCycCons, harg, hChainSplice]
        change X₂ ++ chainAdjPairs (u₀ :: (A_mid ++ qa ::
            [PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩,
             PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩,
             PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩, qb])) = _
        rw [harg2, hChainSplice, List.append_assoc]
        simp only [hChainCons2, hChainSing]
        rfl
      change (cycAdjPairs (picPolyVertIDs tc ⟨56, by decide⟩) ++
              cycAdjPairs (picPolyVertIDs tc ⟨57, by decide⟩)).Perm
             (cycAdjPairs f21 ++ C_cancel ++ B_6)
      rw [hCycQ56, hCycQ57, hCycF21, List.perm_iff_count]
      intro e
      simp only [C_cancel, B_6, List.count_append, List.count_cons, List.count_nil]
      omega
  have hPermFlatMap : ∀ {α β : Type} (l₁ l₂ : List α) (g : α → List β),
      l₁.Perm l₂ → (l₁.flatMap g).Perm (l₂.flatMap g) := by
    intro α β l₁ l₂ g hp
    induction hp with
    | nil => exact List.Perm.refl _
    | cons x _ ih => exact ih.append_left (g x)
    | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hMasterPerm :
      ((List.finRange 58).flatMap (fun f => cycAdjPairs (picPolyVertIDs tc f))).Perm
        (picSkelKnotEdgeIDs tc ++ (picSkelKnotEdgeIDs tc).map Prod.swap ++ C_cancel ++ B_6) := by
    let shift1 : Fin 55 → Fin 58 := fun k =>
      ⟨k.val + 1, Nat.lt_trans (Nat.add_lt_add_right k.isLt 1) (by decide)⟩
    let shift2 : Fin 55 → Fin 57 := fun k =>
      ⟨k.val + 2, Nat.add_lt_add_right k.isLt 2⟩
    let raw57Reord : List (Fin 57) :=
      [⟨0, by decide⟩] ++ (List.finRange 55).map shift2 ++ [⟨1, by decide⟩]
    have hFin58 : List.finRange 58 =
        [⟨0, by decide⟩] ++ (List.finRange 55).map shift1 ++ [⟨56, by decide⟩, ⟨57, by decide⟩] := by
      decide
    have hFin57Perm : raw57Reord.Perm (List.finRange 57) := by
      decide
    have hShiftPoly : ∀ k : Fin 55,
        picPolyVertIDs tc (shift1 k) = picRawFaceVertIDs tc (shift2 k) := by
      intro k
      unfold picPolyVertIDs
      have hne0 : ¬ (shift1 k).val = 0 := by dsimp [shift1]; omega
      have hle55 : (shift1 k).val ≤ 55 := by dsimp [shift1]; have := k.isLt; omega
      simp only [hne0, ↓reduceIte, hle55, ↓reduceDIte]
      rfl
    have hMidEq :
        ((List.finRange 55).map shift1).flatMap (fun f => cycAdjPairs (picPolyVertIDs tc f)) =
          ((List.finRange 55).map shift2).flatMap (fun h => cycAdjPairs (picRawFaceVertIDs tc h)) := by
      rw [List.flatMap_map, List.flatMap_map]
      congr 1
      funext k
      rw [hShiftPoly k]
    have hStep1 :
        ((List.finRange 58).flatMap (fun f => cycAdjPairs (picPolyVertIDs tc f))).Perm
          (((List.finRange 57).flatMap (fun h => cycAdjPairs (picRawFaceVertIDs tc h))) ++ C_cancel ++ B_6) := by
      let pre56 := cycAdjPairs (picRawFaceVertIDs tc ⟨0, by decide⟩) ++
        ((List.finRange 55).map shift2).flatMap (fun h => cycAdjPairs (picRawFaceVertIDs tc h))
      have hPoly0 : picPolyVertIDs tc ⟨0, by decide⟩ = picRawFaceVertIDs tc ⟨0, by decide⟩ := rfl
      have hLHS :
          (List.finRange 58).flatMap (fun f => cycAdjPairs (picPolyVertIDs tc f)) =
            pre56 ++
            (cycAdjPairs (picPolyVertIDs tc ⟨56, by decide⟩) ++
              cycAdjPairs (picPolyVertIDs tc ⟨57, by decide⟩)) := by
        rw [hFin58, List.flatMap_append, List.flatMap_append, hMidEq]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hPoly0, pre56]
      have hRHS_reord :
          pre56 ++ (cycAdjPairs (picRawFaceVertIDs tc ⟨1, by decide⟩) ++ C_cancel ++ B_6) =
            (raw57Reord.flatMap (fun h => cycAdjPairs (picRawFaceVertIDs tc h))) ++ C_cancel ++ B_6 := by
        simp only [pre56, raw57Reord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc]
      rw [hLHS]
      refine (hCollarSplicePerm.append_left pre56).trans ?_
      rw [hRHS_reord]
      exact (hPermFlatMap _ _ (fun h => cycAdjPairs (picRawFaceVertIDs tc h)) hFin57Perm).append_right C_cancel |>.append_right B_6
    have hRawFlat :
        (List.finRange 57).flatMap (fun h => cycAdjPairs (picRawFaceVertIDs tc h)) =
          ((List.finRange 57).flatMap picFacePorts).flatMap (fun p => chainAdjPairs (dirCh p)) := by
      rw [List.flatMap_assoc]
      congr 1
      funext h
      exact hRawCyc h
    have hPairsExpand :
        (picFwdRevPairs.flatMap (fun pq => [pq.1, pq.2])).flatMap (fun p => chainAdjPairs (dirCh p)) =
          (List.range 110).flatMap (fun k =>
            let pq := picFwdRevPairs.getD k (0, 0)
            chainAdjPairs (dirCh pq.1) ++ chainAdjPairs (dirCh pq.2)) := by
      conv_lhs => rw [hPairsAsMap]
      rw [List.flatMap_map, List.flatMap_assoc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hStep2 :
        (((List.finRange 57).flatMap picFacePorts).flatMap (fun p => chainAdjPairs (dirCh p))).Perm
          ((List.range 110).flatMap (fun k =>
            let pq := picFwdRevPairs.getD k (0, 0)
            chainAdjPairs (dirCh pq.1) ++ chainAdjPairs (dirCh pq.2))) := by
      rw [← hPairsExpand]
      exact hPermFlatMap _ _ (fun p => chainAdjPairs (dirCh p)) hPortPerm
    have hStep3 :
        ((List.range 110).flatMap (fun k =>
          let pq := picFwdRevPairs.getD k (0, 0)
          chainAdjPairs (dirCh pq.1) ++ chainAdjPairs (dirCh pq.2))).Perm
          (picSkelKnotEdgeIDs tc ++ (picSkelKnotEdgeIDs tc).map Prod.swap) := by
      have hSplitPerm : ∀ (ks : List ℕ),
          (∀ k ∈ ks, k ∈ List.range 110) →
          (ks.flatMap (fun k =>
            let pq := picFwdRevPairs.getD k (0, 0)
            chainAdjPairs (dirCh pq.1) ++ chainAdjPairs (dirCh pq.2))).Perm
            (ks.flatMap (fun k => chainAdjPairs (picArcVertIDs tc (k + 1))) ++
             ks.flatMap (fun k => (chainAdjPairs (picArcVertIDs tc (k + 1))).map Prod.swap)) := by
        intro ks
        induction ks with
        | nil => intros; exact List.Perm.refl _
        | cons k tl ih =>
          intro hmem
          have hk := List.all_eq_true.mp hPairsSpec k (hmem k (by simp))
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          obtain ⟨⟨⟨hfA, hfRef⟩, hrA⟩, hrRef⟩ := hk
          let pq := picFwdRevPairs.getD k (0, 0)
          have hFwdEq : dirCh pq.1 = picArcVertIDs tc (k + 1) := by
            dsimp [dirCh, pq]; simp only [hfRef, Bool.false_eq_true, ↓reduceIte, hfA]
          have hRevEq : dirCh pq.2 = (picArcVertIDs tc (k + 1)).reverse := by
            dsimp [dirCh, pq]; simp only [hrRef, ↓reduceIte, hrA]
          have hRevPerm :
              (chainAdjPairs (dirCh pq.2)).Perm
                ((chainAdjPairs (picArcVertIDs tc (k + 1))).map Prod.swap) := by
            rw [hRevEq, hChainRev]
            exact (List.reverse_perm _).map Prod.swap
          have hih := ih (fun x hx => hmem x (List.mem_cons_of_mem k hx))
          simp only [List.flatMap_cons]
          change (chainAdjPairs (dirCh pq.1) ++ chainAdjPairs (dirCh pq.2) ++ _).Perm _
          rw [hFwdEq, List.perm_iff_count]
          intro e
          have hc1 := hRevPerm.count_eq e
          have hc2 := hih.count_eq e
          simp only [List.count_append] at hc1 hc2 ⊢
          omega
      have hMain := hSplitPerm (List.range 110) (fun _ h => h)
      have hK1 : picSkelKnotEdgeIDs tc =
          (List.range 110).flatMap (fun k => chainAdjPairs (picArcVertIDs tc (k + 1))) := by
        unfold picSkelKnotEdgeIDs
        rw [List.flatMap_map]
      rw [hK1, List.map_flatMap]
      exact hMain
    exact hStep1.trans
      (((hRawFlat ▸ hStep2).trans hStep3).append_right C_cancel |>.append_right B_6)

  
  refine ⟨⟨hSkelValid, hSkelUniq, ?_, ?_⟩, ?_⟩
  · 
    intro f
    obtain ⟨hL, hN, hV⟩ := hPolyVertsProps f
    refine ⟨hL, hN, hV, ?_⟩
    intro i
    dsimp only
    let u := (picPolyVertIDs tc f)[i.val]'i.isLt
    let v := (picPolyVertIDs tc f)[(i.val + 1) % (picPolyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    change (u, v) ∈ picSkelEdgeIDs tc ∨ (v, u) ∈ picSkelEdgeIDs tc
    have huv_cyc : (u, v) ∈ cycAdjPairs (picPolyVertIDs tc f) :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have huv_all : (u, v) ∈ (List.finRange 58).flatMap (fun g => cycAdjPairs (picPolyVertIDs tc g)) :=
      List.mem_flatMap.mpr ⟨f, List.mem_finRange f, huv_cyc⟩
    have huv_rhs := hMasterPerm.mem_iff.mp huv_all
    rw [List.mem_append, List.mem_append, List.mem_append] at huv_rhs
    rcases huv_rhs with ((hK | hKS) | hC) | hB
    · exact Or.inl (List.mem_append_left _ hK)
    · rcases List.mem_map.mp hKS with ⟨⟨a', b'⟩, hab', heq⟩
      dsimp [Prod.swap] at heq
      injection heq with hu_eq hv_eq
      rw [← hu_eq, ← hv_eq]
      exact Or.inr (List.mem_append_left _ hab')
    · simp only [C_cancel, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with h | h | h | h <;> injection h with hu_eq hv_eq <;> rw [hu_eq, hv_eq]
      · exact Or.inl (List.mem_append_right _ (by simp [picSkelCollarEdgeIDs, qa]))
      · exact Or.inr (List.mem_append_right _ (by simp [picSkelCollarEdgeIDs, qa]))
      · exact Or.inl (List.mem_append_right _ (by simp [picSkelCollarEdgeIDs, qb]))
      · exact Or.inr (List.mem_append_right _ (by simp [picSkelCollarEdgeIDs, qb]))
    · simp only [B_6, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with h | h | h | h | h | h <;> injection h with hu_eq hv_eq <;> rw [hu_eq, hv_eq] <;>
        exact Or.inl (List.mem_append_right _ (by simp [picSkelCollarEdgeIDs]))
  · 
    intro e he
    have he_rhs : e ∈ picSkelKnotEdgeIDs tc ++ (picSkelKnotEdgeIDs tc).map Prod.swap ++ C_cancel ++ B_6 := by
      rw [picSkelEdgeIDs, List.mem_append] at he
      rw [List.mem_append, List.mem_append, List.mem_append]
      rcases he with he | he
      · exact Or.inl (Or.inl (Or.inl he))
      · simp only [picSkelCollarEdgeIDs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inr (by simp [C_cancel, qa]))
        · exact Or.inl (Or.inr (by simp [C_cancel, qb]))
        · exact Or.inr (by simp [B_6])
        · exact Or.inr (by simp [B_6])
        · exact Or.inr (by simp [B_6])
        · exact Or.inr (by simp [B_6])
        · exact Or.inr (by simp [B_6])
        · exact Or.inr (by simp [B_6])
    have he_all := hMasterPerm.symm.mem_iff.mp he_rhs
    rcases List.mem_flatMap.mp he_all with ⟨f, _, he_cyc⟩
    rcases List.mem_map.mp he_cyc with ⟨i, _, he_eq⟩
    exact ⟨f, i, Or.inl he_eq.symm⟩
  · 
    intro eval x hAnti
    let g : PicSkelVert × PicSkelVert → ℤ := fun uv => edgeCrossInt (eval uv.1) (eval uv.2) x
    have hwRayEq : ∀ L : List PicSkelVert, wRay (L.map eval) x = ((cycAdjPairs L).map g).sum := by
      intro L
      unfold wRay
      congr 1
      apply List.ext_getElem
      · simp [cycAdjPairs]
      · intro k hk₁ hk₂
        have hk : k < L.length := by simpa [cycAdjPairs] using hk₂
        have hk1_mod : (k + 1) % L.length < L.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
        simp only [cycAdjPairs, g, List.getElem_map, hFinRangeVal]
        have hmod_eq : (k + 1) % (L.map eval).length = (k + 1) % L.length := by
          rw [List.length_map]
        rw [hGetCongr L _ hk1_mod hmod_eq]
    have hFlatSum : ∀ fs : List (Fin 58),
        (fs.map (fun f => wRay ((picPolyVertIDs tc f).map eval) x)).sum =
          (((fs.flatMap (fun f => cycAdjPairs (picPolyVertIDs tc f))).map g)).sum := by
      intro fs
      induction fs with
      | nil => rfl
      | cons f tl ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
        rw [hwRayEq, ih]
    have hCancelKnot : ∀ L : List (PicSkelVert × PicSkelVert),
        (L.map g).sum + ((L.map Prod.swap).map g).sum = 0 := by
      intro L
      induction L with
      | nil => simp
      | cons uv tl ih =>
        simp only [List.map_cons, List.sum_cons, Prod.swap]
        have hswap : g (uv.2, uv.1) = -g uv := hAnti (eval uv.1) (eval uv.2)
        omega
    rw [hFlatSum, (hMasterPerm.map g).sum_eq]
    simp only [List.map_append, List.sum_append]
    have hKnotZero := hCancelKnot (picSkelKnotEdgeIDs tc)
    have hCancelCollar : (C_cancel.map g).sum = 0 := by
      simp only [C_cancel, g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have h1 := hAnti (eval qa) (eval (PicSkelVert.box ⟨0, by decide⟩))
      have h2 := hAnti (eval qb) (eval (PicSkelVert.box ⟨5, by decide⟩))
      omega
    have hB6Sum :
        (B_6.map g).sum =
          edgeCrossInt (eval (PicSkelVert.box ⟨4, by decide⟩)) (eval (PicSkelVert.box ⟨5, by decide⟩)) x +
          edgeCrossInt (eval (PicSkelVert.box ⟨5, by decide⟩)) (eval (PicSkelVert.box ⟨0, by decide⟩)) x +
          edgeCrossInt (eval (PicSkelVert.box ⟨0, by decide⟩)) (eval (PicSkelVert.box ⟨1, by decide⟩)) x +
          edgeCrossInt (eval (PicSkelVert.box ⟨1, by decide⟩)) (eval (PicSkelVert.box ⟨2, by decide⟩)) x +
          edgeCrossInt (eval (PicSkelVert.box ⟨2, by decide⟩)) (eval (PicSkelVert.box ⟨3, by decide⟩)) x +
          edgeCrossInt (eval (PicSkelVert.box ⟨3, by decide⟩)) (eval (PicSkelVert.box ⟨4, by decide⟩)) x := by
      simp only [B_6, g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    omega

