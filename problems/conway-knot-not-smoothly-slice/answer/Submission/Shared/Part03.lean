import ChallengeDeps
import Mathlib
import Submission.Shared.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pl_same_image_delta_equiv (P₁ P₂ : PLKnot)
    (hSimple₁ : P₁.IsSimple)
    (hSimple₂ : P₂.IsSimple)
    (hImg : P₁.image = P₂.image) :
    PLDeltaEquiv P₁ P₂ :=
by
  have hGetEq : ∀ {L : List R3} {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab
    subst hab
    rfl
  have hReduce : ∀ n : ℕ, ∀ V : List R3, V.length = n → IsSimplePoly V →
      ∃ U : List R3, IsSimplePoly U ∧ IsReducedSegmentSimple U ∧
        plPolyImage U = plPolyImage V ∧ Relation.EqvGen PLDeltaStep V U := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V hVn hSimp
      have h3 : 3 ≤ V.length := hSimp.1
      have hn_pos : 0 < V.length := by omega
      obtain ⟨_, hIffV, hColImp⟩ := pl_curve_iff_segment_simple V h3
      have hSegV : SegmentSimple V := hIffV.mp hSimp
      by_cases hAllNonCol : ∀ k : Fin V.length,
          ¬ Collinear ℝ ({
            V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)),
            V[k.val]'k.isLt,
            V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Set R3)
      · exact ⟨V, hSimp, ⟨hSegV, hAllNonCol⟩, rfl, Relation.EqvGen.refl V⟩
      · simp only [not_forall, not_not] at hAllNonCol
        obtain ⟨k, hCol⟩ := hAllNonCol
        obtain ⟨hLen4, hOpen⟩ := hColImp hSegV k hCol
        let s : ℕ := (k.val + V.length - 1) % V.length
        have hs_lt : s < V.length := Nat.mod_lt _ hn_pos
        have hs_le : s ≤ V.length := Nat.le_of_lt hs_lt
        obtain ⟨hLen_rot, hIdx_rot, hSimp_rot, hImg_rot, hEqv_rot⟩ :=
          (pl_cyclic_and_reverse_delta_equiv V hSimp).2 s hs_le
        have hs0 : (s + 0) % V.length = (k.val + V.length - 1) % V.length := by
          simp only [Nat.add_zero]
          exact Nat.mod_eq_of_lt hs_lt
        have hk_sub_add : k.val + V.length - 1 + 1 = k.val + V.length := by
          have := k.isLt
          omega
        have hs1 : (s + 1) % V.length = k.val := by
          dsimp only [s]
          rw [Nat.mod_add_mod, hk_sub_add, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt k.isLt
        have hk_sub_add2 : k.val + V.length - 1 + 2 = (k.val + 1) + V.length := by
          have := k.isLt
          omega
        have hs2 : (s + 2) % V.length = (k.val + 1) % V.length := by
          dsimp only [s]
          rw [Nat.mod_add_mod, hk_sub_add2, Nat.add_mod_right]
        have h0_lt : 0 < (V.drop s ++ V.take s).length := by omega
        have h1_lt : 1 < (V.drop s ++ V.take s).length := by omega
        have h2_lt : 2 < (V.drop s ++ V.take s).length := by omega
        have hGet0 := hIdx_rot ⟨0, h0_lt⟩
        have hGet1 := hIdx_rot ⟨1, h1_lt⟩
        have hGet2 := hIdx_rot ⟨2, h2_lt⟩
        have hDecomp : ∃ A M C : R3, ∃ R : List R3, V.drop s ++ V.take s = A :: M :: C :: R := by
          rcases hEq : V.drop s ++ V.take s with _ | ⟨A, _ | ⟨M, _ | ⟨C, R⟩⟩⟩
          · simp [hEq] at hLen_rot; omega
          · simp [hEq] at hLen_rot; omega
          · simp [hEq] at hLen_rot; omega
          · exact ⟨A, M, C, R, rfl⟩
        obtain ⟨A, M, C, R, hRotEq⟩ := hDecomp
        have hRLen : 1 ≤ R.length := by
          have hLen_AMC : (A :: M :: C :: R).length = V.length := by rw [← hRotEq, hLen_rot]
          simp only [List.length_cons] at hLen_AMC
          omega
        have hA_lhs : (V.drop s ++ V.take s)[0]'h0_lt = A :=
          Option.some.inj ((List.getElem?_eq_getElem h0_lt).symm.trans
            (congrArg (fun L : List R3 => L[0]?) hRotEq))
        have hM_lhs : (V.drop s ++ V.take s)[1]'h1_lt = M :=
          Option.some.inj ((List.getElem?_eq_getElem h1_lt).symm.trans
            (congrArg (fun L : List R3 => L[1]?) hRotEq))
        have hC_lhs : (V.drop s ++ V.take s)[2]'h2_lt = C :=
          Option.some.inj ((List.getElem?_eq_getElem h2_lt).symm.trans
            (congrArg (fun L : List R3 => L[2]?) hRotEq))
        have hA_eq : A = V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
          rw [← hA_lhs, hGet0]
          exact hGetEq _ _ hs0
        have hM_eq : M = V[k.val]'k.isLt := by
          rw [← hM_lhs, hGet1]
          exact hGetEq _ _ hs1
        have hC_eq : C = V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
          rw [← hC_lhs, hGet2]
          exact hGetEq _ _ hs2
        have hMid : M ∈ openSegment ℝ A C := by
          rw [hA_eq, hM_eq, hC_eq]
          exact hOpen
        have hSimp_AMC : IsSimplePoly (A :: M :: C :: R) := hRotEq ▸ hSimp_rot
        have hImg_AMC : plPolyImage (A :: M :: C :: R) = plPolyImage V := hRotEq ▸ hImg_rot
        have hEqv_AMC : Relation.EqvGen PLDeltaStep V (A :: M :: C :: R) := hRotEq ▸ hEqv_rot
        have hLen_ACR : 3 ≤ (A :: C :: R).length := by simp only [List.length_cons]; omega
        have hLen_AMC : 3 ≤ (A :: M :: C :: R).length := by simp only [List.length_cons]; omega
        obtain ⟨hPoly_AMC, hIff_AMC, _⟩ := pl_curve_iff_segment_simple (A :: M :: C :: R) hLen_AMC
        have hSeg_AMC : SegmentSimple (A :: M :: C :: R) := hIff_AMC.mp hSimp_AMC
        obtain ⟨B, ⟨hSeg_ACR, hEdge_ACR⟩, ⟨hSeg_ABC, hNonCol_ABC, hHull_ABC⟩,
          ⟨hSeg_AMBC, hNonCol_AMB, hHull_AMB⟩, ⟨hNonCol_MBC, hHull_MBC⟩⟩ :=
          head_collinear_waypoint_triangles A M C R hRLen hSeg_AMC hMid
        have hLen_ABC : 3 ≤ (A :: B :: C :: R).length := by simp only [List.length_cons]; omega
        have hLen_AMBC : 3 ≤ (A :: M :: B :: C :: R).length := by simp only [List.length_cons]; omega
        obtain ⟨hPoly_ACR, hIff_ACR, _⟩ := pl_curve_iff_segment_simple (A :: C :: R) hLen_ACR
        obtain ⟨hPoly_ABC, hIff_ABC, _⟩ := pl_curve_iff_segment_simple (A :: B :: C :: R) hLen_ABC
        obtain ⟨_, hIff_AMBC, _⟩ := pl_curve_iff_segment_simple (A :: M :: B :: C :: R) hLen_AMBC
        have hSimp_ACR : IsSimplePoly (A :: C :: R) := hIff_ACR.mpr hSeg_ACR
        have hSimp_ABC : IsSimplePoly (A :: B :: C :: R) := hIff_ABC.mpr hSeg_ABC
        have hSimp_AMBC : IsSimplePoly (A :: M :: B :: C :: R) := hIff_AMBC.mpr hSeg_AMBC
        have hStep1 : PLDeltaStep (A :: C :: R) (A :: B :: C :: R) :=
          ⟨hSimp_ACR, hSimp_ABC, Or.inr (Or.inr (Or.inl
            ⟨[], A, B, C, R, rfl, rfl, hNonCol_ABC, by rw [hPoly_ACR]; exact hHull_ABC⟩))⟩
        have hStep2 : PLDeltaStep (A :: B :: C :: R) (A :: M :: B :: C :: R) :=
          ⟨hSimp_ABC, hSimp_AMBC, Or.inr (Or.inr (Or.inl
            ⟨[], A, M, B, C :: R, rfl, rfl, hNonCol_AMB, by rw [hPoly_ABC]; exact hHull_AMB⟩))⟩
        have hStep3 : PLDeltaStep (A :: M :: B :: C :: R) (A :: M :: C :: R) :=
          ⟨hSimp_AMBC, hSimp_AMC, Or.inr (Or.inr (Or.inr
            ⟨[A], M, B, C, R, rfl, rfl, hNonCol_MBC, by rw [hPoly_AMC]; exact hHull_MBC⟩))⟩
        have hEqv_ACR_AMC : Relation.EqvGen PLDeltaStep (A :: C :: R) (A :: M :: C :: R) :=
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hStep1)
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hStep2)
              (Relation.EqvGen.rel _ _ hStep3))
        have hEqv_AMC_ACR : Relation.EqvGen PLDeltaStep (A :: M :: C :: R) (A :: C :: R) :=
          Relation.EqvGen.symm _ _ hEqv_ACR_AMC
        have hImg_ACR : plPolyImage (A :: C :: R) = plPolyImage V := by
          rw [hPoly_ACR, hEdge_ACR, ← hPoly_AMC, hImg_AMC]
        have hLt_ACR : (A :: C :: R).length < n := by
          have hLen_AMC_eq : (A :: M :: C :: R).length = V.length := by rw [← hRotEq, hLen_rot]
          simp only [List.length_cons] at hLen_AMC_eq ⊢
          omega
        obtain ⟨U, hSimpU, hRedU, hImgU, hEqv_ACR_U⟩ :=
          ih (A :: C :: R).length hLt_ACR (A :: C :: R) rfl hSimp_ACR
        refine ⟨U, hSimpU, hRedU, hImgU.trans hImg_ACR, ?_⟩
        exact Relation.EqvGen.trans _ _ _ hEqv_AMC
          (Relation.EqvGen.trans _ _ _ hEqv_AMC_ACR hEqv_ACR_U)
  have hSimp₁ : IsSimplePoly P₁.vertices :=
    ⟨P₁.three_le, fun s hs t ht heq => hSimple₁ s t hs ht heq⟩
  have hSimp₂ : IsSimplePoly P₂.vertices :=
    ⟨P₂.three_le, fun s hs t ht heq => hSimple₂ s t hs ht heq⟩
  have hPolyImg : plPolyImage P₁.vertices = plPolyImage P₂.vertices := hImg
  obtain ⟨U₁, hSimpU₁, hRed₁, hImgU₁, hEqv₁⟩ := hReduce P₁.vertices.length P₁.vertices rfl hSimp₁
  obtain ⟨U₂, hSimpU₂, hRed₂, hImgU₂, hEqv₂⟩ := hReduce P₂.vertices.length P₂.vertices rfl hSimp₂
  obtain ⟨hPolyU₁, _, _⟩ := pl_curve_iff_segment_simple U₁ hSimpU₁.1
  obtain ⟨hPolyU₂, _, _⟩ := pl_curve_iff_segment_simple U₂ hSimpU₂.1
  have hEdgeEq : plEdgeUnion U₁ = plEdgeUnion U₂ := by
    rw [← hPolyU₁, hImgU₁, hPolyImg, ← hImgU₂, hPolyU₂]
  obtain ⟨k, hk, hMatch⟩ := reduced_segment_simple_dihedral_match U₁ U₂ hRed₁ hRed₂ hEdgeEq
  have hEqv_U1_U2 : Relation.EqvGen PLDeltaStep U₁ U₂ := by
    rcases hMatch with hShift | hRevShift
    · have hEqv_U2_U1 : Relation.EqvGen PLDeltaStep U₂ U₁ := by
        rw [hShift]
        exact ((pl_cyclic_and_reverse_delta_equiv U₂ hSimpU₂).2 k hk).2.2.2.2
      exact Relation.EqvGen.symm _ _ hEqv_U2_U1
    · obtain ⟨hSimpRev, _, hEqvRev⟩ := (pl_cyclic_and_reverse_delta_equiv U₂ hSimpU₂).1
      have hk_rev : k ≤ U₂.reverse.length := by
        rw [List.length_reverse]
        exact hk
      have hEqv_Rev_U1 : Relation.EqvGen PLDeltaStep U₂.reverse U₁ := by
        rw [hRevShift]
        exact ((pl_cyclic_and_reverse_delta_equiv U₂.reverse hSimpRev).2 k hk_rev).2.2.2.2
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hEqvRev hEqv_Rev_U1)
  exact ⟨hSimple₁, hSimple₂,
    Relation.EqvGen.trans _ _ _ hEqv₁
      (Relation.EqvGen.trans _ _ _ hEqv_U1_U2 (Relation.EqvGen.symm _ _ hEqv₂))⟩


theorem pl_affine_and_cyclic_invariance : (∀ (V : List R3) (G : R3 →ᵃ[ℝ] R3),
      Function.Injective G → IsSimplePoly V → IsSimplePoly (V.map G)) ∧
    (∀ (V : List R3), IsSimplePoly V → ∀ r : ℕ, r ≤ V.length →
      IsSimplePoly (V.drop r ++ V.take r) ∧
      Relation.EqvGen PLDeltaStep V (V.drop r ++ V.take r) ∧
      (r < V.length → ∀ m : ℕ,
        ∀ hm : m < (V.drop r ++ V.take r).length,
        ∀ hmod : (r + m) % V.length < V.length,
        (V.drop r ++ V.take r)[m]'hm = V[(r + m) % V.length]'hmod)) :=
by
  have hGetEq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha hb rfl
    rfl
  have hAffComb : ∀ (G : R3 →ᵃ[ℝ] R3) (u v : R3) (α : ℝ),
      G ((1 - α) • u + α • v) = (1 - α) • G u + α • G v := by
    intro G u v α
    rw [← AffineMap.lineMap_apply_module u v α,
      AffineMap.apply_lineMap G u v α,
      AffineMap.lineMap_apply_module (G u) (G v) α]
  have hConj1 : ∀ (V : List R3) (G : R3 →ᵃ[ℝ] R3),
      Function.Injective G → IsSimplePoly V → IsSimplePoly (V.map G) := by
    intro V G hInj hV
    rcases hV with ⟨hLen3, hSimpleV⟩
    have hMapLen : (V.map G).length = V.length := List.length_map G
    have hn_ne : V.length ≠ 0 := by omega
    have hMap_ne : (V.map G).length ≠ 0 := by omega
    have hCurveMap : ∀ t : ℝ, plCurve (V.map G) t = G (plCurve V t) := by
      intro t
      let s' : ℝ := t - ((V.map G).length : ℝ) * (Int.floor (t / ((V.map G).length : ℝ)) : ℝ)
      let k' : ℕ := (Int.floor s').toNat
      let s : ℝ := t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ)
      let k : ℕ := (Int.floor s).toNat
      have hs_eq : s' = s := by
        dsimp only [s', s]
        rw [hMapLen]
      have hk_eq : k' = k := by
        dsimp only [k', k]
        rw [hs_eq]
      have hcurve1 : plCurve (V.map G) t =
          (1 - (s' - (k' : ℝ))) • (V.map G)[k' % (V.map G).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hMap_ne)) +
            (s' - (k' : ℝ)) • (V.map G)[(k' + 1) % (V.map G).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hMap_ne)) := by
        simp only [plCurve, hMap_ne, ↓reduceDIte]
        rfl
      have hcurve2 : plCurve V t =
          (1 - (s - (k : ℝ))) • V[k % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) +
            (s - (k : ℝ)) • V[(k + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) := by
        simp only [plCurve, hn_ne, ↓reduceDIte]
        rfl
      rw [hcurve1, hcurve2, List.getElem_map, List.getElem_map]
      have hv0 : V[k' % (V.map G).length]'(by rw [← hMapLen]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hMap_ne)) =
          V[k % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) :=
        hGetEq V _ _ _ _ (by rw [hk_eq, hMapLen])
      have hv1 : V[(k' + 1) % (V.map G).length]'(by rw [← hMapLen]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hMap_ne)) =
          V[(k + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) :=
        hGetEq V _ _ _ _ (by rw [hk_eq, hMapLen])
      rw [hv0, hv1, hs_eq, hk_eq, hAffComb]
    refine ⟨by omega, ?_⟩
    intro s hs t ht heq
    rw [hMapLen] at hs ht
    rw [hCurveMap s, hCurveMap t] at heq
    exact hSimpleV s hs t ht (hInj heq)
  have hCurveIco : ∀ (L : List R3) (hL_pos : 0 < L.length) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (L.length : ℝ) →
      plCurve L t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) • L[(Int.floor t).toNat % L.length]'(Nat.mod_lt _ hL_pos) +
          (t - ((Int.floor t).toNat : ℝ)) • L[((Int.floor t).toNat + 1) % L.length]'(Nat.mod_lt _ hL_pos) := by
    intro L hL_pos t ht
    have hL_ne : L.length ≠ 0 := Nat.ne_of_gt hL_pos
    have hL_rpos : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr hL_pos
    have hfloor_div : Int.floor (t / (L.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 (le_of_lt hL_rpos), (div_lt_one hL_rpos).mpr ht.2⟩
    let s : ℝ := t - (L.length : ℝ) * (Int.floor (t / (L.length : ℝ)) : ℝ)
    let k : ℕ := (Int.floor s).toNat
    have hs_eq : s = t := by
      dsimp only [s]
      rw [hfloor_div]
      ring
    have hk_eq : k = (Int.floor t).toNat := by
      dsimp only [k]
      rw [hs_eq]
    have hcurve : plCurve L t =
        (1 - (s - (k : ℝ))) • L[k % L.length]'(Nat.mod_lt _ hL_pos) +
          (s - (k : ℝ)) • L[(k + 1) % L.length]'(Nat.mod_lt _ hL_pos) := by
      simp only [plCurve, hL_ne, ↓reduceDIte]
      rfl
    rw [hcurve]
    have hv0 : L[k % L.length]'(Nat.mod_lt _ hL_pos) =
        L[(Int.floor t).toNat % L.length]'(Nat.mod_lt _ hL_pos) :=
      hGetEq L _ _ _ _ (by rw [hk_eq])
    have hv1 : L[(k + 1) % L.length]'(Nat.mod_lt _ hL_pos) =
        L[((Int.floor t).toNat + 1) % L.length]'(Nat.mod_lt _ hL_pos) :=
      hGetEq L _ _ _ _ (by rw [hk_eq])
    rw [hv0, hv1, hs_eq, hk_eq]
  have hSingleShift : ∀ (v : R3) (vs : List R3),
      IsSimplePoly (v :: vs) →
      IsSimplePoly (vs ++ [v]) ∧ PLDeltaStep (v :: vs) (vs ++ [v]) := by
    intro v vs hV
    let V : List R3 := v :: vs
    let V' : List R3 := vs ++ [v]
    let m : ℕ := vs.length
    let n : ℕ := m + 1
    have hV_len : V.length = n := rfl
    have hV'_len : V'.length = n := by simp [V', m, n]
    have hn3 : 3 ≤ n := hV.1
    have hn_pos : 0 < n := by omega
    have hV_pos : 0 < V.length := by omega
    have hV'_pos : 0 < V'.length := by omega
    have hn_cast : (n : ℝ) = (m : ℝ) + 1 := by
      dsimp only [n]
      push_cast
      ring
    have hVertIdx : ∀ (idx : ℕ) (h1 : idx < V'.length) (h2 : (idx + 1) % V.length < V.length),
        V'[idx]'h1 = V[(idx + 1) % V.length]'h2 := by
      intro idx h1 h2
      by_cases hlt : idx < m
      · have hlt_vs : idx < vs.length := hlt
        have h_lhs : V'[idx]'h1 = vs[idx]'hlt_vs := by
          dsimp only [V']
          rw [List.getElem_append_left hlt_vs]
        have h_mod : (idx + 1) % V.length = idx + 1 := by
          rw [hV_len]
          exact Nat.mod_eq_of_lt (by omega)
        have h_rhs : V[(idx + 1) % V.length]'h2 = vs[idx]'hlt_vs := by
          calc V[(idx + 1) % V.length]'h2
              = V[idx + 1]'(by omega) := hGetEq V _ _ h2 _ h_mod
            _ = vs[idx]'hlt_vs := rfl
        rw [h_lhs, h_rhs]
      · have hidx_eq : idx = m := by omega
        have hge_vs : vs.length ≤ idx := by omega
        have h_lhs : V'[idx]'h1 = v := by
          dsimp only [V']
          rw [List.getElem_append_right hge_vs]
          have h0 : ([v] : List R3)[idx - vs.length]'(by simp; omega) = ([v] : List R3)[0]'(by simp) :=
            hGetEq [v] _ _ _ _ (by dsimp only [m] at hidx_eq; omega)
          rw [h0]
          rfl
        have h_mod : (idx + 1) % V.length = 0 := by
          rw [hV_len, hidx_eq]
          exact Nat.mod_self n
        have h_rhs : V[(idx + 1) % V.length]'h2 = v := by
          calc V[(idx + 1) % V.length]'h2
              = V[0]'(by omega) := hGetEq V _ _ h2 _ h_mod
            _ = v := rfl
        rw [h_lhs, h_rhs]
    have hVertMod : ∀ (a : ℕ) (h1 : a % V'.length < V'.length) (h2 : (a + 1) % V.length < V.length),
        V'[a % V'.length]'h1 = V[(a + 1) % V.length]'h2 := by
      intro a h1 h2
      have hmid : (a % V'.length + 1) % V.length < V.length := Nat.mod_lt _ hV_pos
      calc V'[a % V'.length]'h1
          = V[(a % V'.length + 1) % V.length]'hmid := hVertIdx (a % V'.length) h1 hmid
        _ = V[(a + 1) % V.length]'h2 := by
            apply hGetEq
            rw [hV'_len, hV_len]
            simp only [Nat.mod_add_mod]
    let Φ : ℝ → ℝ := fun t => if t < (m : ℝ) then t + 1 else t - (m : ℝ)
    have hPhi : ∀ t ∈ Set.Ico (0 : ℝ) (n : ℝ),
        Φ t ∈ Set.Ico (0 : ℝ) (n : ℝ) ∧ plCurve V' t = plCurve V (Φ t) := by
      intro t ht
      rcases ht with ⟨ht0, htn⟩
      by_cases hlt : t < (m : ℝ)
      · have hPhi_eq : Φ t = t + 1 := by simp [Φ, hlt]
        have hPhi_mem : Φ t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          rw [hPhi_eq]
          exact ⟨by linarith, by linarith⟩
        refine ⟨hPhi_mem, ?_⟩
        have ht_V' : t ∈ Set.Ico (0 : ℝ) (V'.length : ℝ) := by
          rw [hV'_len]
          exact ⟨ht0, htn⟩
        have hPhi_V : Φ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by
          rw [hV_len]
          exact hPhi_mem
        rw [hCurveIco V' hV'_pos t ht_V', hCurveIco V hV_pos (Φ t) hPhi_V]
        have hfl_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
        have hfl_phi : Int.floor (Φ t) = Int.floor t + 1 := by
          rw [hPhi_eq, Int.floor_add_one]
        have hk_phi : (Int.floor (Φ t)).toNat = (Int.floor t).toNat + 1 := by
          rw [hfl_phi]
          omega
        have hα_eq : Φ t - ((Int.floor (Φ t)).toNat : ℝ) = t - ((Int.floor t).toNat : ℝ) := by
          rw [hk_phi, hPhi_eq]
          push_cast
          ring
        have hv0 : V'[(Int.floor t).toNat % V'.length]'(Nat.mod_lt _ hV'_pos) =
            V[(Int.floor (Φ t)).toNat % V.length]'(Nat.mod_lt _ hV_pos) := by
          calc V'[(Int.floor t).toNat % V'.length]'(Nat.mod_lt _ hV'_pos)
              = V[((Int.floor t).toNat + 1) % V.length]'(Nat.mod_lt _ hV_pos) :=
                hVertMod (Int.floor t).toNat _ _
            _ = V[(Int.floor (Φ t)).toNat % V.length]'(Nat.mod_lt _ hV_pos) :=
                hGetEq V _ _ _ _ (by rw [hk_phi])
        have hv1 : V'[((Int.floor t).toNat + 1) % V'.length]'(Nat.mod_lt _ hV'_pos) =
            V[((Int.floor (Φ t)).toNat + 1) % V.length]'(Nat.mod_lt _ hV_pos) := by
          calc V'[((Int.floor t).toNat + 1) % V'.length]'(Nat.mod_lt _ hV'_pos)
              = V[((Int.floor t).toNat + 1 + 1) % V.length]'(Nat.mod_lt _ hV_pos) :=
                hVertMod ((Int.floor t).toNat + 1) _ _
            _ = V[((Int.floor (Φ t)).toNat + 1) % V.length]'(Nat.mod_lt _ hV_pos) :=
                hGetEq V _ _ _ _ (by rw [hk_phi])
        rw [hα_eq, hv0, hv1]
      · have hge : (m : ℝ) ≤ t := not_lt.mp hlt
        have hPhi_eq : Φ t = t - (m : ℝ) := by simp [Φ, hlt]
        have hn_pos_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hPhi_0 : 0 ≤ Φ t := by rw [hPhi_eq]; linarith
        have hPhi_1 : Φ t < 1 := by rw [hPhi_eq]; linarith
        have hPhi_mem : Φ t ∈ Set.Ico (0 : ℝ) (n : ℝ) := ⟨hPhi_0, by linarith⟩
        refine ⟨hPhi_mem, ?_⟩
        have ht_V' : t ∈ Set.Ico (0 : ℝ) (V'.length : ℝ) := by
          rw [hV'_len]
          exact ⟨ht0, htn⟩
        have hPhi_V : Φ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by
          rw [hV_len]
          exact hPhi_mem
        rw [hCurveIco V' hV'_pos t ht_V', hCurveIco V hV_pos (Φ t) hPhi_V]
        have hfl_t : Int.floor t = (m : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨hge, by linarith⟩
        have hk_t : (Int.floor t).toNat = m := by
          rw [hfl_t]
          exact Int.toNat_natCast m
        have hfl_phi : Int.floor (Φ t) = 0 := by
          rw [Int.floor_eq_zero_iff]
          exact ⟨hPhi_0, hPhi_1⟩
        have hk_phi : (Int.floor (Φ t)).toNat = 0 := by
          rw [hfl_phi]
          rfl
        have hα_eq : Φ t - ((Int.floor (Φ t)).toNat : ℝ) = t - ((Int.floor t).toNat : ℝ) := by
          rw [hk_phi, hPhi_eq, hk_t]
          simp
        have hv0 : V'[(Int.floor t).toNat % V'.length]'(Nat.mod_lt _ hV'_pos) =
            V[(Int.floor (Φ t)).toNat % V.length]'(Nat.mod_lt _ hV_pos) := by
          calc V'[(Int.floor t).toNat % V'.length]'(Nat.mod_lt _ hV'_pos)
              = V[((Int.floor t).toNat + 1) % V.length]'(Nat.mod_lt _ hV_pos) :=
                hVertMod (Int.floor t).toNat _ _
            _ = V[(Int.floor (Φ t)).toNat % V.length]'(Nat.mod_lt _ hV_pos) := by
                apply hGetEq
                rw [hk_t, hk_phi, hV_len]
                dsimp only [n]
                rw [Nat.mod_self, Nat.zero_mod]
        have hv1 : V'[((Int.floor t).toNat + 1) % V'.length]'(Nat.mod_lt _ hV'_pos) =
            V[((Int.floor (Φ t)).toNat + 1) % V.length]'(Nat.mod_lt _ hV_pos) := by
          calc V'[((Int.floor t).toNat + 1) % V'.length]'(Nat.mod_lt _ hV'_pos)
              = V[((Int.floor t).toNat + 1 + 1) % V.length]'(Nat.mod_lt _ hV_pos) :=
                hVertMod ((Int.floor t).toNat + 1) _ _
            _ = V[((Int.floor (Φ t)).toNat + 1) % V.length]'(Nat.mod_lt _ hV_pos) := by
                apply hGetEq
                rw [hk_t, hk_phi, hV_len]
                have hadd : m + 1 + 1 = 1 + n := by dsimp only [n]; omega
                rw [hadd, Nat.add_mod_right, zero_add]
        rw [hα_eq, hv0, hv1]
    have hSimpleV' : IsSimplePoly V' := by
      refine ⟨by omega, ?_⟩
      intro s hs t ht heq
      have hs_n : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by simpa only [hV'_len] using hs
      have ht_n : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by simpa only [hV'_len] using ht
      obtain ⟨hPs_mem, hPs_eq⟩ := hPhi s hs_n
      obtain ⟨hPt_mem, hPt_eq⟩ := hPhi t ht_n
      rw [hPs_eq, hPt_eq] at heq
      have hPs_V : Φ s ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by simpa only [hV_len] using hPs_mem
      have hPt_V : Φ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by simpa only [hV_len] using hPt_mem
      have hPhi_st : Φ s = Φ t := hV.2 (Φ s) hPs_V (Φ t) hPt_V heq
      dsimp only [Φ] at hPhi_st
      rcases hs_n with ⟨hs0, hsn⟩
      rcases ht_n with ⟨ht0, htn⟩
      split_ifs at hPhi_st <;> linarith
    exact ⟨hSimpleV', ⟨hV, hSimpleV', Or.inl ⟨v, vs, rfl, rfl⟩⟩⟩
  have hRotInd : ∀ (V : List R3), IsSimplePoly V → ∀ r : ℕ, r ≤ V.length →
      IsSimplePoly (V.drop r ++ V.take r) ∧
      Relation.EqvGen PLDeltaStep V (V.drop r ++ V.take r) := by
    intro V hV r
    induction r with
    | zero =>
      intro _
      simp only [List.drop_zero, List.take_zero, List.append_nil]
      exact ⟨hV, Relation.EqvGen.refl V⟩
    | succ r ih =>
      intro hr1
      have hr_lt : r < V.length := by omega
      have hr_le : r ≤ V.length := by omega
      obtain ⟨hSimp_r, hEqv_r⟩ := ih hr_le
      let v : R3 := V[r]'hr_lt
      let ws : List R3 := V.drop (r + 1) ++ V.take r
      have h_drop : V.drop r = v :: V.drop (r + 1) :=
        (@List.cons_getElem_drop_succ _ V r hr_lt).symm
      have h_take : V.take (r + 1) = V.take r ++ [v] :=
        (List.take_concat_get' V r hr_lt).symm
      have h_eq_r : V.drop r ++ V.take r = v :: ws := by
        rw [h_drop, List.cons_append]
      have h_eq_r1 : V.drop (r + 1) ++ V.take (r + 1) = ws ++ [v] := by
        rw [h_take, ← List.append_assoc]
      have hSimp_vws : IsSimplePoly (v :: ws) := h_eq_r ▸ hSimp_r
      obtain ⟨hSimp_next, hStep_vws⟩ := hSingleShift v ws hSimp_vws
      rw [← h_eq_r1] at hSimp_next
      rw [← h_eq_r, ← h_eq_r1] at hStep_vws
      exact ⟨hSimp_next,
        Relation.EqvGen.trans _ _ _ hEqv_r (Relation.EqvGen.rel _ _ hStep_vws)⟩
  refine ⟨hConj1, ?_⟩
  intro V hV r hr
  obtain ⟨hSimp_rot, hEqv_rot⟩ := hRotInd V hV r hr
  refine ⟨hSimp_rot, hEqv_rot, ?_⟩
  intro hr_lt m hm hmod
  have hdrop_len : (V.drop r).length = V.length - r := by simp [List.length_drop]
  have htake_len : (V.take r).length = r := by
    rw [List.length_take]
    omega
  have hrot_len : (V.drop r ++ V.take r).length = V.length := by
    rw [List.length_append, hdrop_len, htake_len]
    omega
  have hm_lt : m < V.length := by omega
  by_cases h_lt : m < (V.drop r).length
  · rw [List.getElem_append_left h_lt, List.getElem_drop]
    apply hGetEq
    have hrm_lt : r + m < V.length := by omega
    have hmod_eq : (r + m) % V.length = r + m := Nat.mod_eq_of_lt hrm_lt
    omega
  · have h_ge : (V.drop r).length ≤ m := Nat.le_of_not_lt h_lt
    rw [List.getElem_append_right h_ge, List.getElem_take]
    apply hGetEq
    have hsub_lt : r + m - V.length < V.length := by omega
    have hrm_split : r + m = (r + m - V.length) + V.length := by omega
    have hmod_eq : (r + m) % V.length = r + m - V.length := by
      conv_lhs => rw [hrm_split]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    omega


theorem head_gp_vertex_move_delta_step (u₀ b b' u₂ : R3) (rest : List R3) :
    let W := u₀ :: b :: u₂ :: rest
    IsSimplePoly W →
    b' ∉ affineSpan ℝ ({u₀, b, u₂} : Set R3) →
    (∀ hn1 : W.length - 1 < W.length,
      b' ∉ affineSpan ℝ ({W[W.length - 1]'hn1, u₀, b} : Set R3)) →
    (∀ h3 : 3 % W.length < W.length,
      b' ∉ affineSpan ℝ ({b, u₂, W[3 % W.length]'h3} : Set R3)) →
    (∀ j : ℕ, 2 ≤ j → ∀ hj1 : j + 1 < W.length, ∀ hj : j < W.length,
      ∀ x ∈ segment ℝ u₀ b, ∀ y ∈ segment ℝ (W[j]'hj) (W[j + 1]'hj1),
        ‖b' - b‖ < ‖x - y‖) →
    (∀ j : ℕ, 3 ≤ j → ∀ hj : j < W.length, ∀ hj1 : (j + 1) % W.length < W.length,
      ∀ x ∈ segment ℝ b u₂, ∀ y ∈ segment ℝ (W[j]'hj) (W[(j + 1) % W.length]'hj1),
        ‖b' - b‖ < ‖x - y‖) →
    IsSimplePoly (u₀ :: b' :: u₂ :: rest) ∧
      Relation.EqvGen PLDeltaStep (u₀ :: b :: u₂ :: rest) (u₀ :: b' :: u₂ :: rest) :=
by
  intro W hSimpleW hAv1 hAv2 hAv3 hSep1 hSep2
  have hGetEq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha hb rfl
    rfl
  have hEdgeEq : ∀ (L₁ L₂ : List R3) (a₁ b₁ a₂ b₂ : ℕ)
      (ha₁ : a₁ < L₁.length) (hb₁ : b₁ < L₁.length)
      (ha₂ : a₂ < L₂.length) (hb₂ : b₂ < L₂.length),
      L₁[a₁]'ha₁ = L₂[a₂]'ha₂ → L₁[b₁]'hb₁ = L₂[b₂]'hb₂ →
      segment ℝ (L₁[a₁]'ha₁) (L₁[b₁]'hb₁) = segment ℝ (L₂[a₂]'ha₂) (L₂[b₂]'hb₂) := by
    intro L₁ L₂ a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h1 h2
    rw [h1, h2]
  have hMod2 : ∀ (m x : ℕ), 0 < m → x < 2 * m → x % m = if x < m then x else x - m := by
    intro m x hm hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : x - m < m := by omega
      conv_lhs => rw [show x = (x - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]

  
  have hCurveEval : ∀ (V : List R3), 3 ≤ V.length → ∀ (i : ℕ) (hi : i < V.length)
      (α : ℝ), 0 ≤ α → α < 1 →
      plCurve V ((i : ℝ) + α) =
        (1 - α) • V[i]'hi + α • V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
    intro V hLen i hi α hα0 hα1
    have hn_ne : V.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (by omega)
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hi1_le : (i : ℝ) + 1 ≤ (V.length : ℝ) := by
      exact_mod_cast (show i + 1 ≤ V.length by omega)
    have ht0 : 0 ≤ (i : ℝ) + α := by linarith
    have htn : (i : ℝ) + α < (V.length : ℝ) := by linarith
    have hfloor_div : Int.floor (((i : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨div_nonneg ht0 (le_of_lt hn_pos), (div_lt_one hn_pos).mpr htn⟩
    let s : ℝ :=
      ((i : ℝ) + α) - (V.length : ℝ) * (Int.floor (((i : ℝ) + α) / (V.length : ℝ)) : ℝ)
    have hs_eq : s = (i : ℝ) + α := by
      dsimp only [s]
      rw [hfloor_div]
      ring
    have hfloor_s : Int.floor s = (i : ℤ) := by
      rw [hs_eq, Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hk_eq : (Int.floor s).toNat = i := by
      rw [hfloor_s, Int.toNat_natCast]
    have hα_eq : s - (((Int.floor s).toNat : ℕ) : ℝ) = α := by
      rw [hk_eq, hs_eq]
      ring
    simp only [plCurve, hn_ne, ↓reduceDIte]
    change (1 - (s - (((Int.floor s).toNat : ℕ) : ℝ))) •
        V[(Int.floor s).toNat % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) +
      (s - (((Int.floor s).toNat : ℕ) : ℝ)) •
        V[((Int.floor s).toNat + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) = _
    rw [hα_eq]
    have hv0 :
        V[(Int.floor s).toNat % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) = V[i]'hi := by
      apply hGetEq
      rw [hk_eq, Nat.mod_eq_of_lt hi]
    have hv1 :
        V[((Int.floor s).toNat + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) =
          V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
      apply hGetEq
      rw [hk_eq]
    rw [hv0, hv1]

  have hCurveNat : ∀ (V : List R3), 3 ≤ V.length → ∀ (i : ℕ) (hi : i < V.length),
      (i : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧ plCurve V (i : ℝ) = V[i]'hi := by
    intro V hLen i hi
    refine ⟨⟨Nat.cast_nonneg i, Nat.cast_lt.mpr hi⟩, ?_⟩
    have h0 := hCurveEval V hLen i hi 0 (le_refl 0) zero_lt_one
    simpa using h0

  have hDecomp : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ico (0 : ℝ) (n : ℝ) →
      ∃ (i : ℕ), i < n ∧ ∃ (α : ℝ), 0 ≤ α ∧ α < 1 ∧ t = (i : ℝ) + α := by
    intro n t ⟨ht0, htn⟩
    let i : ℕ := (Int.floor t).toNat
    have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
    have hi_int : (i : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
    have hi_lt_z : Int.floor t < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast htn)
    have hi_lt : i < n := by omega
    have hi_real : (i : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hi_int
    refine ⟨i, hi_lt, t - (i : ℝ), ?_, ?_, by ring⟩
    · rw [hi_real]; linarith [Int.floor_le t]
    · rw [hi_real]; linarith [Int.lt_floor_add_one t]

  have hImgEq : ∀ (V : List R3), 3 ≤ V.length → plPolyImage V = plEdgeUnion V := by
    intro V hLen
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, hi, α, hα0, hα1, rfl⟩ := hDecomp V.length t ht
      rw [hCurveEval V hLen i hi α hα0 hα1]
      refine Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
      rw [segment_eq_image]
      exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨idx, hmem⟩
      rw [segment_eq_image] at hmem
      rcases hmem with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      by_cases hlt : θ < 1
      · refine ⟨(idx.val : ℝ) + θ, ⟨?_, ?_⟩, hCurveEval V hLen idx.val idx.isLt θ hθ0 hlt⟩
        · have : (0 : ℝ) ≤ (idx.val : ℝ) := Nat.cast_nonneg _
          linarith
        · have : (idx.val : ℝ) + 1 ≤ (V.length : ℝ) := by
            exact_mod_cast (show idx.val + 1 ≤ V.length by omega)
          linarith
      · have hθ_eq : θ = 1 := by linarith
        subst hθ_eq
        let j : ℕ := (idx.val + 1) % V.length
        have hj : j < V.length := Nat.mod_lt _ (by omega)
        obtain ⟨hj_mem, hj_eq⟩ := hCurveNat V hLen j hj
        refine ⟨(j : ℝ), hj_mem, ?_⟩
        simp [hj_eq, j]

  have hSimpleIff : ∀ (V : List R3), 3 ≤ V.length → (IsSimplePoly V ↔ SegmentSimple V) := by
    intro V hLen
    let n := V.length
    have hn3 : 3 ≤ n := hLen
    constructor
    · intro hSimp
      have hNatFracEq : ∀ (a b : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 →
          (a : ℝ) + γ = (b : ℝ) → a = b ∧ γ = 0 := by
        intro a b γ hγ0 hγ1 heq
        have hab1 : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hba1 : (b : ℝ) < ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hlt1 : a < b + 1 := Nat.cast_lt.mp hab1
        have hlt2 : b < a + 1 := Nat.cast_lt.mp hba1
        have hab : a = b := by omega
        subst hab
        exact ⟨rfl, by linarith⟩
      have hEdgeInter : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), i ≠ j →
          ∀ p,
            p ∈ segment ℝ (V[i]'hi) (V[(i + 1) % n]'(Nat.mod_lt _ (by omega))) →
            p ∈ segment ℝ (V[j]'hj) (V[(j + 1) % n]'(Nat.mod_lt _ (by omega))) →
            ((i + 1) % n = j ∧ p = V[j]'hj) ∨ ((j + 1) % n = i ∧ p = V[i]'hi) := by
        intro i j hi hj hij p hpi hpj
        rw [segment_eq_image] at hpi hpj
        rcases hpi with ⟨α, ⟨hα0, hα1⟩, hp_eq_i⟩
        rcases hpj with ⟨β, ⟨hβ0, hβ1⟩, hp_eq_j⟩
        by_cases hαlt : α < 1
        · have hs_mem : (i : ℝ) + α ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
            refine ⟨by positivity, ?_⟩
            have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show i + 1 ≤ n by omega)
            linarith
          have hs_val : plCurve V ((i : ℝ) + α) = p := by
            rw [hCurveEval V hLen i hi α hα0 hαlt]
            exact hp_eq_i
          by_cases hβlt : β < 1
          · have ht_mem : (j : ℝ) + β ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
              refine ⟨by positivity, ?_⟩
              have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n by omega)
              linarith
            have ht_val : plCurve V ((j : ℝ) + β) = p := by
              rw [hCurveEval V hLen j hj β hβ0 hβlt]
              exact hp_eq_j
            have hst := hSimp.2 _ hs_mem _ ht_mem (hs_val.trans ht_val.symm)
            have hab1 : (i : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
            have hba1 : (j : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
            have : i = j := by
              have := Nat.cast_lt.mp hab1
              have := Nat.cast_lt.mp hba1
              omega
            exact absurd this hij
          · have hβeq : β = 1 := by linarith
            subst hβeq
            let j1 := (j + 1) % n
            have hj1 : j1 < n := Nat.mod_lt _ (by omega)
            obtain ⟨ht_mem, ht_val0⟩ := hCurveNat V hLen j1 hj1
            have hp_v : p = V[j1]'hj1 := by
              rw [← hp_eq_j]
              simp [j1]
            have hst := hSimp.2 _ hs_mem _ ht_mem (hs_val.trans (hp_v.trans ht_val0.symm))
            obtain ⟨hij1, hα0_eq⟩ := hNatFracEq i j1 α hα0 hαlt hst
            subst hα0_eq
            refine Or.inr ⟨hij1.symm, ?_⟩
            rw [← hp_eq_i]
            simp
        · have hαeq : α = 1 := by linarith
          subst hαeq
          let i1 := (i + 1) % n
          have hi1 : i1 < n := Nat.mod_lt _ (by omega)
          obtain ⟨hs_mem, hs_val0⟩ := hCurveNat V hLen i1 hi1
          have hp_v : p = V[i1]'hi1 := by
            rw [← hp_eq_i]
            simp [i1]
          by_cases hβlt : β < 1
          · have ht_mem : (j : ℝ) + β ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
              refine ⟨by positivity, ?_⟩
              have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n by omega)
              linarith
            have ht_val : plCurve V ((j : ℝ) + β) = p := by
              rw [hCurveEval V hLen j hj β hβ0 hβlt]
              exact hp_eq_j
            have hst := hSimp.2 _ ht_mem _ hs_mem (ht_val.trans (hp_v.trans hs_val0.symm))
            obtain ⟨hji1, hβ0_eq⟩ := hNatFracEq j i1 β hβ0 hβlt hst
            subst hβ0_eq
            refine Or.inl ⟨hji1.symm, ?_⟩
            rw [← hp_eq_j]
            simp
          · have hβeq : β = 1 := by linarith
            subst hβeq
            let j1 := (j + 1) % n
            have hj1 : j1 < n := Nat.mod_lt _ (by omega)
            obtain ⟨ht_mem, ht_val0⟩ := hCurveNat V hLen j1 hj1
            have hp_vj : p = V[j1]'hj1 := by
              rw [← hp_eq_j]
              simp [j1]
            have hst := hSimp.2 _ hs_mem _ ht_mem ((hs_val0.trans hp_v.symm).trans (hp_vj.trans ht_val0.symm))
            have hij1 : (i + 1) % n = (j + 1) % n := Nat.cast_injective hst
            rw [hMod2 n (i + 1) (by omega) (by omega), hMod2 n (j + 1) (by omega) (by omega)] at hij1
            exfalso
            split_ifs at hij1 <;> omega
      refine ⟨hLen, ?_, ?_, ?_⟩
      · intro idx heq
        let i1 := (idx.val + 1) % n
        have hi1 : i1 < n := Nat.mod_lt _ (by omega)
        obtain ⟨h1_mem, h1_val⟩ := hCurveNat V hLen idx.val idx.isLt
        obtain ⟨h2_mem, h2_val⟩ := hCurveNat V hLen i1 hi1
        have hst := hSimp.2 _ h1_mem _ h2_mem (h1_val.trans (heq.trans h2_val.symm))
        have hidx_eq : idx.val = (idx.val + 1) % n := Nat.cast_injective hst
        rw [hMod2 n (idx.val + 1) (by omega) (by omega)] at hidx_eq
        split_ifs at hidx_eq <;> omega
      · intro idx p ⟨hp1, hp2⟩
        let j := (idx.val + 1) % n
        have hj : j < n := Nat.mod_lt _ (by omega)
        have hj1_mod : (j + 1) % n = (idx.val + 2) % n := by
          dsimp only [j]
          rw [Nat.mod_add_mod]
        have hp2' : p ∈ segment ℝ (V[j]'hj) (V[(j + 1) % n]'(Nat.mod_lt _ (by omega))) := by
          rwa [hEdgeEq V V j ((j + 1) % n) j ((idx.val + 2) % n) hj _ hj _ rfl
            (hGetEq V _ _ _ _ hj1_mod)]
        have hij : idx.val ≠ j := by
          dsimp only [j]
          rw [hMod2 n (idx.val + 1) (by omega) (by omega)]
          split_ifs <;> omega
        have hj1_ne : (j + 1) % n ≠ idx.val := by
          rw [hj1_mod, hMod2 n (idx.val + 2) (by omega) (by omega)]
          split_ifs <;> omega
        rcases hEdgeInter idx.val j idx.isLt hj hij p hp1 hp2' with ⟨_, hp_eq⟩ | ⟨hbad, _⟩
        · exact hp_eq
        · exact absurd hbad hj1_ne
      · intro idx₁ idx₂ hne h12 h21
        rw [Set.disjoint_left]
        intro p hp1 hp2
        rcases hEdgeInter idx₁.val idx₂.val idx₁.isLt idx₂.isLt hne p hp1 hp2 with
            ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact h12 hbad
        · exact h21 hbad
    · rintro ⟨_, hVertNe, hAdj, hDisj⟩
      refine ⟨hLen, ?_⟩
      intro s hs t ht hst
      obtain ⟨i, hi, α, hα0, hα1, rfl⟩ := hDecomp n s hs
      obtain ⟨j, hj, β, hβ0, hβ1, rfl⟩ := hDecomp n t ht
      rw [hCurveEval V hLen i hi α hα0 hα1, hCurveEval V hLen j hj β hβ0 hβ1] at hst
      let p : R3 := (1 - α) • V[i]'hi + α • V[(i + 1) % n]'(Nat.mod_lt _ (by omega))
      have hpi : p ∈ segment ℝ (V[i]'hi) (V[(i + 1) % n]'(Nat.mod_lt _ (by omega))) := by
        rw [segment_eq_image]
        exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
      have hpj : p ∈ segment ℝ (V[j]'hj) (V[(j + 1) % n]'(Nat.mod_lt _ (by omega))) := by
        rw [segment_eq_image]
        exact ⟨β, ⟨hβ0, le_of_lt hβ1⟩, hst.symm⟩
      by_cases hij : i = j
      · subst hij
        have hdiff :
            (α - β) • (V[(i + 1) % n]'(Nat.mod_lt _ (by omega)) - V[i]'hi) = 0 := by
          have hlin :
              (α - β) • (V[(i + 1) % n]'(Nat.mod_lt _ (by omega)) - V[i]'hi) =
                ((1 - α) • V[i]'hi + α • V[(i + 1) % n]'(Nat.mod_lt _ (by omega))) -
                ((1 - β) • V[i]'hi + β • V[(i + 1) % n]'(Nat.mod_lt _ (by omega))) := by
            module
          rw [hlin, hst, sub_self]
        have hv_ne : V[(i + 1) % n]'(Nat.mod_lt _ (by omega)) - V[i]'hi ≠ 0 :=
          sub_ne_zero.mpr (hVertNe ⟨i, hi⟩).symm
        rcases smul_eq_zero.mp hdiff with hαβ | hbad
        · have : α = β := sub_eq_zero.mp hαβ
          rw [this]
        · exact absurd hbad hv_ne
      · by_cases hi1j : (i + 1) % n = j
        · have hj1_mod : (j + 1) % n = (i + 2) % n := by
            rw [← hi1j, Nat.mod_add_mod]
          have hpj' :
              p ∈ segment ℝ (V[(i + 1) % n]'(Nat.mod_lt _ (by omega)))
                (V[(i + 2) % n]'(Nat.mod_lt _ (by omega))) := by
            rwa [hEdgeEq V V ((i + 1) % n) ((i + 2) % n) j ((j + 1) % n) _ _ hj _
              (hGetEq V _ _ _ _ hi1j) (hGetEq V _ _ _ _ hj1_mod.symm)]
          have hp_eq : p = V[(i + 1) % n]'(Nat.mod_lt _ (by omega)) :=
            hAdj ⟨i, hi⟩ ⟨hpi, hpj'⟩
          have hdiff :
              (1 - α) • (V[i]'hi - V[(i + 1) % n]'(Nat.mod_lt _ (by omega))) = 0 := by
            have hlin :
                (1 - α) • (V[i]'hi - V[(i + 1) % n]'(Nat.mod_lt _ (by omega))) =
                  p - V[(i + 1) % n]'(Nat.mod_lt _ (by omega)) := by
              dsimp only [p]
              module
            rw [hlin, hp_eq, sub_self]
          rcases smul_eq_zero.mp hdiff with h1α | hbad
          · exfalso; linarith
          · exact absurd (sub_eq_zero.mp hbad) (hVertNe ⟨i, hi⟩)
        · by_cases hj1i : (j + 1) % n = i
          · have hi1_mod : (i + 1) % n = (j + 2) % n := by
              rw [← hj1i, Nat.mod_add_mod]
            have hpi' :
                p ∈ segment ℝ (V[(j + 1) % n]'(Nat.mod_lt _ (by omega)))
                  (V[(j + 2) % n]'(Nat.mod_lt _ (by omega))) := by
              rwa [hEdgeEq V V ((j + 1) % n) ((j + 2) % n) i ((i + 1) % n) _ _ hi _
                (hGetEq V _ _ _ _ hj1i) (hGetEq V _ _ _ _ hi1_mod.symm)]
            have hp_eq : p = V[(j + 1) % n]'(Nat.mod_lt _ (by omega)) :=
              hAdj ⟨j, hj⟩ ⟨hpj, hpi'⟩
            have hdiff :
                (1 - β) • (V[j]'hj - V[(j + 1) % n]'(Nat.mod_lt _ (by omega))) = 0 := by
              have hlin :
                  (1 - β) • (V[j]'hj - V[(j + 1) % n]'(Nat.mod_lt _ (by omega))) =
                    ((1 - β) • V[j]'hj + β • V[(j + 1) % n]'(Nat.mod_lt _ (by omega))) -
                      V[(j + 1) % n]'(Nat.mod_lt _ (by omega)) := by
                module
              rw [hlin, ← hst, show (1 - α) • V[i]'hi + α • V[(i + 1) % n]'(Nat.mod_lt _ (by omega)) = p from rfl,
                hp_eq, sub_self]
            rcases smul_eq_zero.mp hdiff with h1β | hbad
            · exfalso; linarith
            · exact absurd (sub_eq_zero.mp hbad) (hVertNe ⟨j, hj⟩)
          · exfalso
            exact Set.disjoint_left.mp (hDisj ⟨i, hi⟩ ⟨j, hj⟩ hij hi1j hj1i) hpi hpj

  
  have hSegSubSpan : ∀ (S : Set R3) (x y : R3),
      x ∈ affineSpan ℝ S → y ∈ affineSpan ℝ S →
      segment ℝ x y ⊆ (affineSpan ℝ S : Set R3) := by
    intro S x y hx hy p hp
    rw [segment_eq_image_lineMap] at hp
    rcases hp with ⟨c, _, rfl⟩
    exact AffineMap.lineMap_mem c hx hy

  have hNonColOfNotSpan : ∀ (X Y Z p : R3),
      X ≠ Y → p ∉ affineSpan ℝ ({X, Y, Z} : Set R3) →
      ¬ Collinear ℝ ({X, p, Y} : Set R3) := by
    intro X Y Z p hXY hp hCol
    apply hp
    have hp_pair : p ∈ affineSpan ℝ ({X, Y} : Set R3) :=
      hCol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXY
    exact affineSpan_mono ℝ (by intro z hz; simp at hz ⊢; tauto) hp_pair

  have hHullDist : ∀ (X p₀ p₁ p : R3),
      p ∈ convexHull ℝ ({X, p₀, p₁} : Set R3) →
      ∃ q ∈ segment ℝ X p₁, ‖p - q‖ ≤ ‖p₀ - p₁‖ := by
    intro X p₀ p₁ p hp
    rw [← convexJoin_singleton_segment (𝕜 := ℝ) X p₀ p₁, mem_convexJoin] at hp
    rcases hp with ⟨x, hx, y, hy, hp_seg⟩
    rw [Set.mem_singleton_iff] at hx
    subst x
    rw [segment_eq_image] at hy hp_seg
    rcases hy with ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩
    rcases hp_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨(1 - s) • X + s • p₁, ?_, ?_⟩
    · rw [segment_eq_image]
      exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
    · have hdiff :
          ((1 - s) • X + s • ((1 - μ) • p₀ + μ • p₁)) - ((1 - s) • X + s • p₁) =
            (s * (1 - μ)) • (p₀ - p₁) := by
        module
      have hc0 : 0 ≤ s * (1 - μ) := mul_nonneg hs0 (by linarith)
      have hc1 : s * (1 - μ) ≤ 1 := by
        calc s * (1 - μ) ≤ 1 * 1 := mul_le_mul hs1 (by linarith) (by linarith) zero_le_one
          _ = 1 := one_mul 1
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      calc (s * (1 - μ)) * ‖p₀ - p₁‖ ≤ 1 * ‖p₀ - p₁‖ :=
            mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
        _ = ‖p₀ - p₁‖ := one_mul _

  have hHullInterSpan : ∀ (X Y Z q₀ p : R3),
      q₀ ∉ affineSpan ℝ ({X, Y, Z} : Set R3) →
      p ∈ convexHull ℝ ({X, q₀, Y} : Set R3) →
      p ∈ affineSpan ℝ ({X, Y, Z} : Set R3) →
      p ∈ segment ℝ X Y := by
    intro X Y Z q₀ p hq₀ hp_hull hp_span
    rw [show ({X, q₀, Y} : Set R3) = {q₀, X, Y} by ext z; simp; tauto,
      ← convexJoin_singleton_segment (𝕜 := ℝ) q₀ X Y, mem_convexJoin] at hp_hull
    rcases hp_hull with ⟨a, ha, q, hq_seg, hp_aq⟩
    rw [Set.mem_singleton_iff] at ha
    subst a
    rw [segment_symm, segment_eq_image] at hp_aq
    rcases hp_aq with ⟨lam, ⟨_, _⟩, hp_eq⟩
    let H := affineSpan ℝ ({X, Y, Z} : Set R3)
    have hq_span : q ∈ H :=
      hSegSubSpan ({X, Y, Z} : Set R3) X Y
        (subset_affineSpan ℝ _ (by simp))
        (subset_affineSpan ℝ _ (by simp)) hq_seg
    by_cases hlam : lam = 0
    · subst lam
      have : p = q := by rw [← hp_eq]; simp
      rwa [this]
    · exfalso
      apply hq₀
      have hmem := H.smul_vsub_vadd_mem lam⁻¹ hp_span hq_span hq_span
      have heq : lam⁻¹ • (p -ᵥ q) +ᵥ q = q₀ := by
        rw [vsub_eq_sub, vadd_eq_add, ← hp_eq]
        have hlin : lam⁻¹ • (((1 - lam) • q + lam • q₀) - q) + q =
            (lam⁻¹ * lam) • (q₀ - q) + q := by
          module
        rw [hlin, inv_mul_cancel₀ hlam, one_smul, sub_add_cancel]
      rwa [heq] at hmem

  have hApexIsolate : ∀ (X Y apex Z : R3),
      X ∉ segment ℝ Y Z →
      apex ∉ affineSpan ℝ ({X, Y, Z} : Set R3) →
      segment ℝ X apex ∩ convexHull ℝ ({apex, Y, Z} : Set R3) ⊆ {apex} := by
    intro X Y apex Z hX_not hApex_not p ⟨hp_seg, hp_hull⟩
    rw [segment_eq_image] at hp_seg
    rcases hp_seg with ⟨τ, ⟨_, _⟩, hp_τ⟩
    rw [← convexJoin_singleton_segment (𝕜 := ℝ) apex Y Z, mem_convexJoin] at hp_hull
    rcases hp_hull with ⟨a, ha, q, hq_seg, hp_aq⟩
    rw [Set.mem_singleton_iff] at ha
    subst a
    rw [segment_symm, segment_eq_image] at hp_aq
    rcases hp_aq with ⟨lam, ⟨_, _⟩, hp_lam⟩
    dsimp only at hp_τ hp_lam
    let H := affineSpan ℝ ({X, Y, Z} : Set R3)
    have hX_H : X ∈ H := subset_affineSpan ℝ _ (by simp)
    have hq_H : q ∈ H :=
      hSegSubSpan ({X, Y, Z} : Set R3) Y Z
        (subset_affineSpan ℝ _ (by simp))
        (subset_affineSpan ℝ _ (by simp)) hq_seg
    have hvec : (lam - τ) • (apex - X) = (1 - lam) • (X - q) := by
      have hlin : (lam - τ) • (apex - X) - (1 - lam) • (X - q) =
          ((1 - lam) • q + lam • apex) - ((1 - τ) • X + τ • apex) := by
        module
      exact sub_eq_zero.mp (by rw [hlin, hp_lam, hp_τ, sub_self])
    by_cases hlt : lam = τ
    · subst lam
      simp only [sub_self, zero_smul] at hvec
      have hXq_ne : X - q ≠ 0 := by
        apply sub_ne_zero.mpr
        rintro rfl
        exact hX_not hq_seg
      rcases smul_eq_zero.mp hvec.symm with h1τ | hbad
      · have hτ1 : τ = 1 := by linarith
        subst τ
        rw [Set.mem_singleton_iff, ← hp_τ]
        simp
      · exact absurd hbad hXq_ne
    · exfalso
      apply hApex_not
      have hδ : lam - τ ≠ 0 := sub_ne_zero.mpr hlt
      have hmem := H.smul_vsub_vadd_mem ((1 - lam) / (lam - τ)) hX_H hq_H hX_H
      have heq : ((1 - lam) / (lam - τ)) • (X -ᵥ q) +ᵥ X = apex := by
        rw [vsub_eq_sub, vadd_eq_add, div_eq_inv_mul, mul_smul, ← hvec, ← mul_smul,
          inv_mul_cancel₀ hδ, one_smul, sub_add_cancel]
      rwa [heq] at hmem

  
  have hHeadExpand : ∀ (A B C : R3) (R : List R3),
      1 ≤ R.length →
      SegmentSimple (A :: C :: R) →
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      plEdgeUnion (A :: C :: R) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      SegmentSimple (A :: B :: C :: R) := by
    intro A B C R hRLen hSimp1 hNonCol hEmpty
    let V₁ : List R3 := A :: C :: R
    let V₂ : List R3 := A :: B :: C :: R
    change SegmentSimple V₁ at hSimp1
    change SegmentSimple V₂
    let m := V₁.length
    let Δ := convexHull ℝ ({A, B, C} : Set R3)
    have hV₁_len : V₁.length = m := rfl
    have hm_eq : m = R.length + 2 := by simp [m, V₁]
    have hm3 : 3 ≤ m := by omega
    have hV₂_len : V₂.length = m + 1 := by simp [V₂, m, V₁]
    have hAB : A ≠ B := by
      rintro rfl
      apply hNonCol
      rw [show ({A, A, C} : Set R3) = {A, C} by ext x; simp]
      exact collinear_pair ℝ A C
    have hBC : B ≠ C := by
      rintro rfl
      apply hNonCol
      rw [show ({A, B, B} : Set R3) = {A, B} by ext x; simp]
      exact collinear_pair ℝ A B
    have hAC : A ≠ C := by
      rintro rfl
      apply hNonCol
      rw [show ({A, B, A} : Set R3) = {A, B} by ext x; simp; tauto]
      exact collinear_pair ℝ A B
    have hAB_sub : segment ℝ A B ⊆ Δ :=
      segment_subset_convexHull (by simp) (by simp)
    have hBC_sub : segment ℝ B C ⊆ Δ :=
      segment_subset_convexHull (by simp) (by simp)
    have hC_not_AB : C ∉ segment ℝ A B := by
      intro hmem
      apply hNonCol
      have hspan : C ∈ affineSpan ℝ ({A, B} : Set R3) :=
        hSegSubSpan ({A, B} : Set R3) A B
          (subset_affineSpan ℝ _ (by simp))
          (subset_affineSpan ℝ _ (by simp)) hmem
      have hcol := collinear_insert_of_mem_affineSpan_pair hspan
      rwa [show ({C, A, B} : Set R3) = {A, B, C} by ext x; simp; tauto] at hcol
    have hA_not_BC : A ∉ segment ℝ B C := by
      intro hmem
      apply hNonCol
      have hspan : A ∈ affineSpan ℝ ({B, C} : Set R3) :=
        hSegSubSpan ({B, C} : Set R3) B C
          (subset_affineSpan ℝ _ (by simp))
          (subset_affineSpan ℝ _ (by simp)) hmem
      exact collinear_insert_of_mem_affineSpan_pair hspan
    have hAB_BC : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
      have hA_not_CC : A ∉ segment ℝ C C := by
        rw [segment_same]
        exact hAC
      have hB_not_AC : B ∉ affineSpan ℝ ({A, C, C} : Set R3) := by
        rw [show ({A, C, C} : Set R3) = {A, C} by ext x; simp]
        intro hspan
        apply hNonCol
        have hcol := collinear_insert_of_mem_affineSpan_pair hspan
        rwa [show ({B, A, C} : Set R3) = {A, B, C} by ext x; simp; tauto] at hcol
      have hIso := hApexIsolate A C B C hA_not_CC hB_not_AC
      intro p ⟨hp1, hp2⟩
      exact hIso ⟨hp1, segment_subset_convexHull (by simp) (by simp) hp2⟩
    have hV₂_shift : ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k < V₁.length) (hk2 : k + 1 < V₂.length),
        V₂[k + 1]'hk2 = V₁[k]'hk := by
      intro k hk1 hk hk2
      rcases k with _ | k'
      · omega
      · rfl
    have hEdge_shift : ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k < V₁.length) (hk2 : k + 1 < V₂.length),
        segment ℝ (V₂[k + 1]'hk2) (V₂[(k + 1 + 1) % V₂.length]'(Nat.mod_lt _ (by omega))) =
          segment ℝ (V₁[k]'hk) (V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) := by
      intro k hk1 hk hk2
      apply hEdgeEq
      · exact hV₂_shift k hk1 hk hk2
      · by_cases hlt : k + 1 < m
        · have hm2 : (k + 1 + 1) % V₂.length = (k + 1) + 1 := by
            rw [hV₂_len, Nat.mod_eq_of_lt (by omega)]
          have hm1 : (k + 1) % V₁.length = k + 1 :=
            Nat.mod_eq_of_lt hlt
          calc V₂[(k + 1 + 1) % V₂.length]'(Nat.mod_lt _ (by omega))
              = V₂[(k + 1) + 1]'(by omega) := hGetEq V₂ _ _ _ _ hm2
            _ = V₁[k + 1]'hlt := hV₂_shift (k + 1) (by omega) hlt (by omega)
            _ = V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega)) :=
                (hGetEq V₁ _ _ _ _ hm1).symm
        · have hk_eq : k + 1 = m := by omega
          have hm2 : (k + 1 + 1) % V₂.length = 0 := by
            rw [hV₂_len, show k + 1 + 1 = m + 1 by omega, Nat.mod_self]
          have hm1 : (k + 1) % V₁.length = 0 := by
            change (k + 1) % m = 0
            rw [hk_eq, Nat.mod_self]
          calc V₂[(k + 1 + 1) % V₂.length]'(Nat.mod_lt _ (by omega))
              = V₂[0]'(by omega) := hGetEq V₂ _ _ _ _ hm2
            _ = V₁[0]'(by omega) := rfl
            _ = V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega)) :=
                (hGetEq V₁ _ _ _ _ hm1).symm
    have hV₂_e0 :
        segment ℝ (V₂[0]'(by omega)) (V₂[(0 + 1) % V₂.length]'(Nat.mod_lt _ (by omega))) =
          segment ℝ A B := by
      have hm01 : (0 + 1) % V₂.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hGetEq V₂ _ 1 _ (by omega) hm01]
      rfl
    have hV₂_e1 :
        segment ℝ (V₂[1]'(by omega)) (V₂[(1 + 1) % V₂.length]'(Nat.mod_lt _ (by omega))) =
          segment ℝ B C := by
      have hm12 : (1 + 1) % V₂.length = 2 := Nat.mod_eq_of_lt (by omega)
      rw [hGetEq V₂ _ 2 _ (by omega) hm12]
      rfl
    have hV₁_e0 :
        segment ℝ (V₁[0]'(by omega)) (V₁[(0 + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) =
          segment ℝ A C := by
      have hm01 : (0 + 1) % V₁.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hGetEq V₁ _ 1 _ (by omega) hm01]
      rfl
    have hOldInterΔ : ∀ (k : ℕ) (hk : k < V₁.length),
        segment ℝ (V₁[k]'hk) (V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) ∩ Δ ⊆
          segment ℝ (V₁[0]'(by omega)) (V₁[(0 + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) ∩
            segment ℝ (V₁[k]'hk) (V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) := by
      intro k hk p ⟨hpk, hpΔ⟩
      have hp_u : p ∈ plEdgeUnion V₁ := Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hpk⟩
      have hp_AC : p ∈ segment ℝ A C := by
        rw [← hEmpty]
        exact ⟨hp_u, hpΔ⟩
      rw [← hV₁_e0] at hp_AC
      exact ⟨hp_AC, hpk⟩
    have hOld1_Δ :
        segment ℝ (V₁[1]'(by omega)) (V₁[(1 + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) ∩ Δ ⊆
          {C} := by
      intro p hp
      have hp' := hOldInterΔ 1 (by omega) hp
      have hm01 : (0 + 1) % V₁.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hm02 : (1 + 1) % V₁.length = (0 + 2) % V₁.length := rfl
      have hp_adj :
          p ∈ segment ℝ (V₁[0]'(by omega)) (V₁[(0 + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) ∩
            segment ℝ (V₁[(0 + 1) % V₁.length]'(Nat.mod_lt _ (by omega)))
              (V₁[(0 + 2) % V₁.length]'(Nat.mod_lt _ (by omega))) := by
        refine ⟨hp'.1, ?_⟩
        rw [hEdgeEq V₁ V₁ ((0 + 1) % V₁.length) ((0 + 2) % V₁.length) 1 ((1 + 1) % V₁.length)
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
          (hGetEq V₁ _ _ _ _ hm01) (hGetEq V₁ _ _ _ _ hm02.symm)]
        exact hp'.2
      have hres := hSimp1.2.2.1 ⟨0, by omega⟩ hp_adj
      rw [Set.mem_singleton_iff] at hres ⊢
      calc p = V₁[(0 + 1) % V₁.length]'(Nat.mod_lt _ (by omega)) := hres
        _ = V₁[1]'(by omega) := hGetEq V₁ _ _ _ _ hm01
        _ = C := rfl
    have hOldLast_Δ :
        segment ℝ (V₁[m - 1]'(by omega))
            (V₁[(m - 1 + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) ∩ Δ ⊆
          {A} := by
      intro p hp
      have hp' := hOldInterΔ (m - 1) (by omega) hp
      have hm_last1 : (m - 1 + 1) % V₁.length = 0 := by
        change (m - 1 + 1) % m = 0
        rw [show m - 1 + 1 = m by omega, Nat.mod_self]
      have hm_last2 : (m - 1 + 2) % V₁.length = (0 + 1) % V₁.length := by
        change (m - 1 + 2) % m = (0 + 1) % m
        rw [show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right]
      have hp_adj :
          p ∈ segment ℝ (V₁[m - 1]'(by omega))
              (V₁[(m - 1 + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) ∩
            segment ℝ (V₁[(m - 1 + 1) % V₁.length]'(Nat.mod_lt _ (by omega)))
              (V₁[(m - 1 + 2) % V₁.length]'(Nat.mod_lt _ (by omega))) := by
        refine ⟨hp'.2, ?_⟩
        rw [hEdgeEq V₁ V₁ ((m - 1 + 1) % V₁.length) ((m - 1 + 2) % V₁.length)
          0 ((0 + 1) % V₁.length)
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
          (hGetEq V₁ _ _ _ _ hm_last1) (hGetEq V₁ _ _ _ _ hm_last2)]
        exact hp'.1
      have hres := hSimp1.2.2.1 ⟨m - 1, by omega⟩ hp_adj
      rw [Set.mem_singleton_iff] at hres ⊢
      calc p = V₁[(m - 1 + 1) % V₁.length]'(Nat.mod_lt _ (by omega)) := hres
        _ = V₁[0]'(by omega) := hGetEq V₁ _ _ _ _ hm_last1
        _ = A := rfl
    have hOldMid_Δ : ∀ (k : ℕ), 2 ≤ k → k + 1 < m → ∀ (hk : k < V₁.length),
        Disjoint
          (segment ℝ (V₁[k]'hk) (V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega)))) Δ := by
      intro k hk2 hkm hk
      rw [Set.disjoint_left]
      intro p hpk hpΔ
      have hp' := hOldInterΔ k hk ⟨hpk, hpΔ⟩
      have h0k : (0 : ℕ) ≠ k := by omega
      have h01k : (0 + 1) % V₁.length ≠ k := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hk10 : (k + 1) % V₁.length ≠ 0 := by
        rw [Nat.mod_eq_of_lt hkm]
        omega
      exact Set.disjoint_left.mp
        (hSimp1.2.2.2 ⟨0, by omega⟩ ⟨k, hk⟩ h0k h01k hk10) hp'.1 hp'.2
    have hDisj0 : ∀ (j : ℕ) (hj : j < V₂.length),
        j ≠ 0 → (0 + 1) % V₂.length ≠ j → (j + 1) % V₂.length ≠ 0 →
        Disjoint
          (segment ℝ (V₂[0]'(by omega)) (V₂[(0 + 1) % V₂.length]'(Nat.mod_lt _ (by omega))))
          (segment ℝ (V₂[j]'hj) (V₂[(j + 1) % V₂.length]'(Nat.mod_lt _ (by omega)))) := by
      intro j hj hj0 h01j hj10
      rw [Nat.mod_eq_of_lt (by omega)] at h01j
      have hj_lt_m : j < m := by
        rw [hV₂_len, hMod2 (m + 1) (j + 1) (by omega) (by omega)] at hj10
        split_ifs at hj10 <;> omega
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hkm : k + 1 < m := by omega
      have hk_V₁ : k < V₁.length := by omega
      rw [hV₂_e0, hEdge_shift k hk1 hk_V₁ hj, Set.disjoint_left]
      intro p hpAB hpk
      by_cases hk_one : k = 1
      · subst k
        have hpC : p = C := hOld1_Δ ⟨hpk, hAB_sub hpAB⟩
        rw [hpC] at hpAB
        exact hC_not_AB hpAB
      · exact Set.disjoint_left.mp (hOldMid_Δ k (by omega) hkm hk_V₁) hpk (hAB_sub hpAB)
    have hDisj1 : ∀ (j : ℕ) (hj : j < V₂.length),
        j ≠ 0 → j ≠ 1 → (1 + 1) % V₂.length ≠ j →
        Disjoint
          (segment ℝ (V₂[1]'(by omega)) (V₂[(1 + 1) % V₂.length]'(Nat.mod_lt _ (by omega))))
          (segment ℝ (V₂[j]'hj) (V₂[(j + 1) % V₂.length]'(Nat.mod_lt _ (by omega)))) := by
      intro j hj hj0 hj1 h12j
      rw [Nat.mod_eq_of_lt (by omega)] at h12j
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hk2 : 2 ≤ k := by omega
      have hk_V₁ : k < V₁.length := by omega
      rw [hV₂_e1, hEdge_shift k (by omega) hk_V₁ hj, Set.disjoint_left]
      intro p hpBC hpk
      by_cases hkm : k + 1 < m
      · exact Set.disjoint_left.mp (hOldMid_Δ k hk2 hkm hk_V₁) hpk (hBC_sub hpBC)
      · have hk_last : k = m - 1 := by omega
        subst k
        have hpA : p = A := hOldLast_Δ ⟨hpk, hBC_sub hpBC⟩
        rw [hpA] at hpBC
        exact hA_not_BC hpBC
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro idx
      by_cases h0 : idx.val = 0
      · have hm01 : (idx.val + 1) % V₂.length = 1 := by
          rw [h0, Nat.mod_eq_of_lt (by omega)]
        rw [hGetEq V₂ idx.val 0 idx.isLt (by omega) h0,
          hGetEq V₂ ((idx.val + 1) % V₂.length) 1 _ (by omega) hm01]
        exact hAB
      · by_cases h1 : idx.val = 1
        · have hm12 : (idx.val + 1) % V₂.length = 2 := by
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          rw [hGetEq V₂ idx.val 1 idx.isLt (by omega) h1,
            hGetEq V₂ ((idx.val + 1) % V₂.length) 2 _ (by omega) hm12]
          exact hBC
        · let k := idx.val - 1
          have hk_eq : idx.val = k + 1 := by omega
          have hk_V₁ : k < V₁.length := by omega
          intro heq
          have hseg_eq :
              segment ℝ (V₁[k]'hk_V₁) (V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) =
                {V₂[idx.val]'idx.isLt} := by
            calc segment ℝ (V₁[k]'hk_V₁) (V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega)))
                = segment ℝ (V₂[k + 1]'(by omega))
                    (V₂[(k + 1 + 1) % V₂.length]'(Nat.mod_lt _ (by omega))) :=
                  (hEdge_shift k (by omega) hk_V₁ (by omega)).symm
              _ = segment ℝ (V₂[idx.val]'idx.isLt)
                    (V₂[(idx.val + 1) % V₂.length]'(Nat.mod_lt _ (by omega))) :=
                  hEdgeEq V₂ V₂ (k + 1) ((k + 1 + 1) % V₂.length) idx.val ((idx.val + 1) % V₂.length)
                    (by omega) (Nat.mod_lt _ (by omega)) idx.isLt (Nat.mod_lt _ (by omega))
                    (hGetEq V₂ _ _ _ _ hk_eq.symm)
                    (hGetEq V₂ _ _ _ _ (by rw [hk_eq]))
              _ = segment ℝ (V₂[idx.val]'idx.isLt) (V₂[idx.val]'idx.isLt) := by rw [heq]
              _ = {V₂[idx.val]'idx.isLt} := segment_same ℝ _
          have hv1_in : V₁[k]'hk_V₁ ∈ ({V₂[idx.val]'idx.isLt} : Set R3) := by
            rw [← hseg_eq]
            exact left_mem_segment ℝ _ _
          have hv2_in :
              V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega)) ∈
                ({V₂[idx.val]'idx.isLt} : Set R3) := by
            rw [← hseg_eq]
            exact right_mem_segment ℝ _ _
          rw [Set.mem_singleton_iff] at hv1_in hv2_in
          exact hSimp1.2.1 ⟨k, hk_V₁⟩ (hv1_in.trans hv2_in.symm)
    · intro idx p ⟨hp1, hp2⟩
      by_cases h0 : idx.val = 0
      · have hm01 : (idx.val + 1) % V₂.length = 1 := by
          rw [h0, Nat.mod_eq_of_lt (by omega)]
        have hm02 : (idx.val + 2) % V₂.length = 2 := by
          rw [h0, Nat.mod_eq_of_lt (by omega)]
        have hpAB : p ∈ segment ℝ A B := by
          rwa [← hV₂_e0, hEdgeEq V₂ V₂ 0 ((0 + 1) % V₂.length) idx.val ((idx.val + 1) % V₂.length)
            (by omega) (Nat.mod_lt _ (by omega)) idx.isLt (Nat.mod_lt _ (by omega))
            (hGetEq V₂ _ _ _ _ h0.symm) (hGetEq V₂ _ _ _ _ (by rw [h0]))]
        have hpBC : p ∈ segment ℝ B C := by
          rwa [← hV₂_e1, hEdgeEq V₂ V₂ 1 ((1 + 1) % V₂.length)
            ((idx.val + 1) % V₂.length) ((idx.val + 2) % V₂.length)
            (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
            (hGetEq V₂ _ _ _ _ hm01.symm)
            (hGetEq V₂ _ _ _ _ (by rw [Nat.mod_eq_of_lt (by omega), hm02]))]
        have hpB : p = B := hAB_BC ⟨hpAB, hpBC⟩
        rw [Set.mem_singleton_iff, hpB, hGetEq V₂ _ 1 _ (by omega) hm01]
        rfl
      · by_cases h1 : idx.val = 1
        · have hm12 : (idx.val + 1) % V₂.length = 2 := by
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          have hpBC : p ∈ segment ℝ B C := by
            rwa [← hV₂_e1, hEdgeEq V₂ V₂ 1 ((1 + 1) % V₂.length) idx.val ((idx.val + 1) % V₂.length)
              (by omega) (Nat.mod_lt _ (by omega)) idx.isLt (Nat.mod_lt _ (by omega))
              (hGetEq V₂ _ _ _ _ h1.symm)
              (hGetEq V₂ _ _ _ _ (by rw [h1]))]
          have hp_old1 :
              p ∈ segment ℝ (V₁[1]'(by omega))
                (V₁[(1 + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) := by
            rw [← hEdge_shift 1 (le_refl 1) (by omega) (by omega)]
            have hm23 : (1 + 1 + 1) % V₂.length = (idx.val + 2) % V₂.length := by rw [h1]
            rwa [hEdgeEq V₂ V₂ (1 + 1) ((1 + 1 + 1) % V₂.length)
              ((idx.val + 1) % V₂.length) ((idx.val + 2) % V₂.length)
              (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
              (hGetEq V₂ _ _ _ _ hm12.symm) (hGetEq V₂ _ _ _ _ hm23)]
          have hpC : p = C := hOld1_Δ ⟨hp_old1, hBC_sub hpBC⟩
          rw [Set.mem_singleton_iff, hpC, hGetEq V₂ _ 2 _ (by omega) hm12]
          rfl
        · by_cases hlast : idx.val = m
          · have hml1 : (idx.val + 1) % V₂.length = 0 := by
              rw [hlast, hV₂_len, Nat.mod_self]
            have hml2 : (idx.val + 2) % V₂.length = 1 := by
              rw [hlast, hV₂_len, show m + 2 = 1 + (m + 1) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            have hpAB : p ∈ segment ℝ A B := by
              rwa [← hV₂_e0, hEdgeEq V₂ V₂ 0 ((0 + 1) % V₂.length)
                ((idx.val + 1) % V₂.length) ((idx.val + 2) % V₂.length)
                (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                (hGetEq V₂ _ _ _ _ hml1.symm)
                (hGetEq V₂ _ _ _ _ (by rw [Nat.mod_eq_of_lt (by omega), hml2]))]
            have hp_old_last :
                p ∈ segment ℝ (V₁[m - 1]'(by omega))
                  (V₁[(m - 1 + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) := by
              rw [← hEdge_shift (m - 1) (by omega) (by omega) (by omega)]
              have hk_eq : m - 1 + 1 = idx.val := by omega
              rwa [hEdgeEq V₂ V₂ (m - 1 + 1) ((m - 1 + 1 + 1) % V₂.length)
                idx.val ((idx.val + 1) % V₂.length)
                (by omega) (Nat.mod_lt _ (by omega)) idx.isLt (Nat.mod_lt _ (by omega))
                (hGetEq V₂ _ _ _ _ hk_eq)
                (hGetEq V₂ _ _ _ _ (by rw [hk_eq]))]
            have hpA : p = A := hOldLast_Δ ⟨hp_old_last, hAB_sub hpAB⟩
            rw [Set.mem_singleton_iff, hpA, hGetEq V₂ _ 0 _ (by omega) hml1]
            rfl
          · let k := idx.val - 1
            have hk_eq : idx.val = k + 1 := by omega
            have hk1 : 1 ≤ k := by omega
            have hkm : k + 1 < m := by omega
            have hk_V₁ : k < V₁.length := by omega
            have hm_idx1 : (idx.val + 1) % V₂.length = k + 2 := by
              rw [hk_eq, hV₂_len, Nat.mod_eq_of_lt (by omega)]
            have hp_k :
                p ∈ segment ℝ (V₁[k]'hk_V₁)
                  (V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) := by
              rw [← hEdge_shift k hk1 hk_V₁ (by omega)]
              rwa [hEdgeEq V₂ V₂ (k + 1) ((k + 1 + 1) % V₂.length)
                idx.val ((idx.val + 1) % V₂.length)
                (by omega) (Nat.mod_lt _ (by omega)) idx.isLt (Nat.mod_lt _ (by omega))
                (hGetEq V₂ _ _ _ _ hk_eq.symm)
                (hGetEq V₂ _ _ _ _ (by rw [hk_eq]))]
            have hp_k1 :
                p ∈ segment ℝ (V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega)))
                  (V₁[(k + 2) % V₁.length]'(Nat.mod_lt _ (by omega))) := by
              have hk1_mod : (k + 1) % V₁.length = k + 1 := Nat.mod_eq_of_lt hkm
              have hk2_eq : ((k + 1) + 1) % V₁.length = (k + 2) % V₁.length := rfl
              rw [hEdgeEq V₁ V₁ ((k + 1) % V₁.length) ((k + 2) % V₁.length)
                (k + 1) (((k + 1) + 1) % V₁.length)
                (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hkm (Nat.mod_lt _ (by omega))
                (hGetEq V₁ _ _ _ _ hk1_mod) (hGetEq V₁ _ _ _ _ hk2_eq.symm),
                ← hEdge_shift (k + 1) (by omega) hkm (by omega)]
              have hm_idx2 : ((k + 1) + 1 + 1) % V₂.length = (idx.val + 2) % V₂.length := by
                rw [hk_eq]
              rwa [hEdgeEq V₂ V₂ ((k + 1) + 1) (((k + 1) + 1 + 1) % V₂.length)
                ((idx.val + 1) % V₂.length) ((idx.val + 2) % V₂.length)
                (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                (hGetEq V₂ _ _ _ _ hm_idx1.symm)
                (hGetEq V₂ _ _ _ _ hm_idx2)]
            have hres := hSimp1.2.2.1 ⟨k, hk_V₁⟩ ⟨hp_k, hp_k1⟩
            rw [Set.mem_singleton_iff] at hres ⊢
            have hk1_mod : (k + 1) % V₁.length = k + 1 := Nat.mod_eq_of_lt hkm
            calc p = V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ (by omega)) := hres
              _ = V₁[k + 1]'hkm := hGetEq V₁ _ _ _ _ hk1_mod
              _ = V₂[k + 2]'(by omega) := (hV₂_shift (k + 1) (by omega) hkm (by omega)).symm
              _ = V₂[(idx.val + 1) % V₂.length]'(Nat.mod_lt _ (by omega)) :=
                  hGetEq V₂ _ _ _ _ hm_idx1.symm
    · intro idx₁ idx₂ hne h12 h21
      by_cases hi0 : idx₁.val = 0
      · have h01j : (0 + 1) % V₂.length ≠ idx₂.val := by simpa [hi0] using h12
        have hj10 : (idx₂.val + 1) % V₂.length ≠ 0 := by simpa [hi0] using h21
        rw [hEdgeEq V₂ V₂ idx₁.val ((idx₁.val + 1) % V₂.length) 0 ((0 + 1) % V₂.length)
          idx₁.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
          (hGetEq V₂ _ _ _ _ hi0) (hGetEq V₂ _ _ _ _ (by rw [hi0]))]
        exact hDisj0 idx₂.val idx₂.isLt (by omega) h01j hj10
      · by_cases hj0 : idx₂.val = 0
        · have h01i : (0 + 1) % V₂.length ≠ idx₁.val := by simpa [hj0] using h21
          have hi10 : (idx₁.val + 1) % V₂.length ≠ 0 := by simpa [hj0] using h12
          rw [hEdgeEq V₂ V₂ idx₂.val ((idx₂.val + 1) % V₂.length) 0 ((0 + 1) % V₂.length)
            idx₂.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
            (hGetEq V₂ _ _ _ _ hj0) (hGetEq V₂ _ _ _ _ (by rw [hj0]))]
          exact (hDisj0 idx₁.val idx₁.isLt hi0 h01i hi10).symm
        · by_cases hi1 : idx₁.val = 1
          · have h12j : (1 + 1) % V₂.length ≠ idx₂.val := by simpa [hi1] using h12
            rw [hEdgeEq V₂ V₂ idx₁.val ((idx₁.val + 1) % V₂.length) 1 ((1 + 1) % V₂.length)
              idx₁.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
              (hGetEq V₂ _ _ _ _ hi1) (hGetEq V₂ _ _ _ _ (by rw [hi1]))]
            exact hDisj1 idx₂.val idx₂.isLt hj0 (by omega) h12j
          · by_cases hj1 : idx₂.val = 1
            · have h12i : (1 + 1) % V₂.length ≠ idx₁.val := by simpa [hj1] using h21
              rw [hEdgeEq V₂ V₂ idx₂.val ((idx₂.val + 1) % V₂.length) 1 ((1 + 1) % V₂.length)
                idx₂.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
                (hGetEq V₂ _ _ _ _ hj1) (hGetEq V₂ _ _ _ _ (by rw [hj1]))]
              exact (hDisj1 idx₁.val idx₁.isLt hi0 hi1 h12i).symm
            · let k₁ := idx₁.val - 1
              let k₂ := idx₂.val - 1
              have hk₁_eq : idx₁.val = k₁ + 1 := by omega
              have hk₂_eq : idx₂.val = k₂ + 1 := by omega
              have hk₁_V₁ : k₁ < V₁.length := by omega
              have hk₂_V₁ : k₂ < V₁.length := by omega
              have hsh1 :
                  segment ℝ (V₂[idx₁.val]'idx₁.isLt)
                      (V₂[(idx₁.val + 1) % V₂.length]'(Nat.mod_lt _ (by omega))) =
                    segment ℝ (V₁[k₁]'hk₁_V₁)
                      (V₁[(k₁ + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) := by
                rw [hEdgeEq V₂ V₂ idx₁.val ((idx₁.val + 1) % V₂.length)
                  (k₁ + 1) ((k₁ + 1 + 1) % V₂.length)
                  idx₁.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
                  (hGetEq V₂ _ _ _ _ hk₁_eq) (hGetEq V₂ _ _ _ _ (by rw [hk₁_eq]))]
                exact hEdge_shift k₁ (by omega) hk₁_V₁ (by omega)
              have hsh2 :
                  segment ℝ (V₂[idx₂.val]'idx₂.isLt)
                      (V₂[(idx₂.val + 1) % V₂.length]'(Nat.mod_lt _ (by omega))) =
                    segment ℝ (V₁[k₂]'hk₂_V₁)
                      (V₁[(k₂ + 1) % V₁.length]'(Nat.mod_lt _ (by omega))) := by
                rw [hEdgeEq V₂ V₂ idx₂.val ((idx₂.val + 1) % V₂.length)
                  (k₂ + 1) ((k₂ + 1 + 1) % V₂.length)
                  idx₂.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
                  (hGetEq V₂ _ _ _ _ hk₂_eq) (hGetEq V₂ _ _ _ _ (by rw [hk₂_eq]))]
                exact hEdge_shift k₂ (by omega) hk₂_V₁ (by omega)
              rw [hsh1, hsh2]
              have hk_ne : k₁ ≠ k₂ := by omega
              have hk12 : (k₁ + 1) % V₁.length ≠ k₂ := by
                change (k₁ + 1) % m ≠ k₂
                rw [hMod2 m (k₁ + 1) (by omega) (by omega)]
                rw [hk₁_eq, hk₂_eq, hV₂_len, hMod2 (m + 1) (k₁ + 1 + 1) (by omega) (by omega)] at h12
                split_ifs at h12 ⊢ <;> omega
              have hk21 : (k₂ + 1) % V₁.length ≠ k₁ := by
                change (k₂ + 1) % m ≠ k₁
                rw [hMod2 m (k₂ + 1) (by omega) (by omega)]
                rw [hk₁_eq, hk₂_eq, hV₂_len, hMod2 (m + 1) (k₂ + 1 + 1) (by omega) (by omega)] at h21
                split_ifs at h21 ⊢ <;> omega
              exact hSimp1.2.2.2 ⟨k₁, hk₁_V₁⟩ ⟨k₂, hk₂_V₁⟩ hk_ne hk12 hk21

  
  let W_mid : List R3 := u₀ :: b' :: b :: u₂ :: rest
  let W' : List R3 := u₀ :: b' :: u₂ :: rest
  let n := W.length
  let Δ₁ := convexHull ℝ ({u₀, b', b} : Set R3)
  let Δ₂ := convexHull ℝ ({b', b, u₂} : Set R3)
  have hn_eq : n = rest.length + 3 := by simp [n, W]
  have hn3 : 3 ≤ n := by omega
  have hW'_len : W'.length = n := by simp [W', n, W]
  have hWmid_len : W_mid.length = n + 1 := by simp [W_mid, n, W]
  have hImgW : plPolyImage W = plEdgeUnion W := hImgEq W hn3
  have hSegW : SegmentSimple W := (hSimpleIff W hn3).mp hSimpleW

  have hW01 : (0 + 1) % W.length = 1 := Nat.mod_eq_of_lt (by omega)
  have hW02 : (0 + 2) % W.length = 2 := Nat.mod_eq_of_lt (by omega)
  have hW12 : (1 + 1) % W.length = 2 := Nat.mod_eq_of_lt (by omega)
  have hu₀_ne_b : u₀ ≠ b := by
    have hne := hSegW.2.1 ⟨0, by omega⟩
    rwa [hGetEq W _ 1 _ (by omega) hW01] at hne
  have hb_ne_u₂ : b ≠ u₂ := by
    have hne := hSegW.2.1 ⟨1, by omega⟩
    rwa [hGetEq W _ 2 _ (by omega) hW12] at hne
  have hAdjW01 : segment ℝ u₀ b ∩ segment ℝ b u₂ ⊆ {b} := by
    intro p ⟨hp1, hp2⟩
    have hp_adj :
        p ∈ segment ℝ (W[0]'(by omega)) (W[(0 + 1) % W.length]'(Nat.mod_lt _ (by omega))) ∩
          segment ℝ (W[(0 + 1) % W.length]'(Nat.mod_lt _ (by omega)))
            (W[(0 + 2) % W.length]'(Nat.mod_lt _ (by omega))) := by
      refine ⟨?_, ?_⟩
      · rwa [hGetEq W _ 1 _ (by omega) hW01]
      · rwa [hGetEq W _ 1 _ (by omega) hW01, hGetEq W _ 2 _ (by omega) hW02]
    have hres := hSegW.2.2.1 ⟨0, by omega⟩ hp_adj
    rw [Set.mem_singleton_iff] at hres ⊢
    calc p = W[(0 + 1) % W.length]'(Nat.mod_lt _ (by omega)) := hres
      _ = W[1]'(by omega) := hGetEq W _ 1 _ (by omega) hW01
      _ = b := rfl
  have hu₀_not_bu₂ : u₀ ∉ segment ℝ b u₂ := by
    intro hmem
    have h_eq : u₀ = b := hAdjW01 ⟨left_mem_segment ℝ u₀ b, hmem⟩
    exact hu₀_ne_b h_eq
  have hAdjW12 :
      segment ℝ b u₂ ∩ segment ℝ u₂ (W[3 % W.length]'(Nat.mod_lt _ (by omega))) ⊆ {u₂} := by
    intro p ⟨hp1, hp2⟩
    have hp_adj :
        p ∈ segment ℝ (W[1]'(by omega)) (W[(1 + 1) % W.length]'(Nat.mod_lt _ (by omega))) ∩
          segment ℝ (W[(1 + 1) % W.length]'(Nat.mod_lt _ (by omega)))
            (W[(1 + 2) % W.length]'(Nat.mod_lt _ (by omega))) := by
      refine ⟨?_, ?_⟩
      · rwa [hGetEq W _ 2 _ (by omega) hW12]
      · rwa [hGetEq W _ 2 _ (by omega) hW12]
    have hres := hSegW.2.2.1 ⟨1, by omega⟩ hp_adj
    rw [Set.mem_singleton_iff] at hres ⊢
    calc p = W[(1 + 1) % W.length]'(Nat.mod_lt _ (by omega)) := hres
      _ = W[2]'(by omega) := hGetEq W _ 2 _ (by omega) hW12
      _ = u₂ := rfl
  have hAdjWLast :
      segment ℝ (W[W.length - 1]'(by omega)) u₀ ∩ segment ℝ u₀ b ⊆ {u₀} := by
    intro p ⟨hp1, hp2⟩
    have hm_last1 : (W.length - 1 + 1) % W.length = 0 := by
      change (n - 1 + 1) % n = 0
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    have hm_last2 : (W.length - 1 + 2) % W.length = 1 := by
      change (n - 1 + 2) % n = 1
      rw [show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hp_adj :
        p ∈ segment ℝ (W[W.length - 1]'(by omega))
            (W[(W.length - 1 + 1) % W.length]'(Nat.mod_lt _ (by omega))) ∩
          segment ℝ (W[(W.length - 1 + 1) % W.length]'(Nat.mod_lt _ (by omega)))
            (W[(W.length - 1 + 2) % W.length]'(Nat.mod_lt _ (by omega))) := by
      refine ⟨?_, ?_⟩
      · rwa [hGetEq W _ 0 _ (by omega) hm_last1]
      · rwa [hGetEq W _ 0 _ (by omega) hm_last1, hGetEq W _ 1 _ (by omega) hm_last2]
    have hres := hSegW.2.2.1 ⟨W.length - 1, by omega⟩ hp_adj
    rw [Set.mem_singleton_iff] at hres ⊢
    calc p = W[(W.length - 1 + 1) % W.length]'(Nat.mod_lt _ (by omega)) := hres
      _ = W[0]'(by omega) := hGetEq W _ 0 _ (by omega) hm_last1
      _ = u₀ := rfl

  have hNonCol1 : ¬ Collinear ℝ ({u₀, b', b} : Set R3) :=
    hNonColOfNotSpan u₀ b u₂ b' hu₀_ne_b hAv1
  have hNonCol2 : ¬ Collinear ℝ ({b', b, u₂} : Set R3) := by
    have hAv1_perm : b' ∉ affineSpan ℝ ({b, u₂, u₀} : Set R3) := by
      rwa [show ({b, u₂, u₀} : Set R3) = {u₀, b, u₂} by ext x; simp; tauto]
    have hnc := hNonColOfNotSpan b u₂ u₀ b' hb_ne_u₂ hAv1_perm
    rwa [show ({b, b', u₂} : Set R3) = {b', b, u₂} by ext x; simp; tauto] at hnc
  have hu₀_ne_b' : u₀ ≠ b' := by
    rintro rfl
    apply hNonCol1
    rw [show ({u₀, u₀, b} : Set R3) = {u₀, b} by ext x; simp]
    exact collinear_pair ℝ u₀ b
  have hb'_ne_u₂ : b' ≠ u₂ := by
    rintro rfl
    apply hNonCol2
    rw [show ({b', b, b'} : Set R3) = {b', b} by ext x; simp; tauto]
    exact collinear_pair ℝ b' b

  have hApex : segment ℝ u₀ b' ∩ Δ₂ ⊆ {b'} :=
    hApexIsolate u₀ b b' u₂ hu₀_not_bu₂ hAv1
  have hSeg_u₀b'_Δ₁ : segment ℝ u₀ b' ⊆ Δ₁ :=
    segment_subset_convexHull (by simp) (by simp)
  have hSeg_b'u₂_Δ₂ : segment ℝ b' u₂ ⊆ Δ₂ :=
    segment_subset_convexHull (by simp) (by simp)
  have hSeg01' : segment ℝ u₀ b' ∩ segment ℝ b' u₂ ⊆ {b'} :=
    fun p ⟨hp1, hp2⟩ => hApex ⟨hp1, hSeg_b'u₂_Δ₂ hp2⟩

  
  have hLast_Δ₁ : segment ℝ (W[W.length - 1]'(by omega)) u₀ ∩ Δ₁ ⊆ {u₀} := by
    intro p ⟨hp_seg, hp_hull⟩
    have hAv2_perm : b' ∉ affineSpan ℝ ({u₀, b, W[W.length - 1]'(by omega)} : Set R3) := by
      rw [show ({u₀, b, W[W.length - 1]'(by omega)} : Set R3) =
        {W[W.length - 1]'(by omega), u₀, b} by ext x; simp; tauto]
      exact hAv2 (by omega)
    have hp_span : p ∈ affineSpan ℝ ({u₀, b, W[W.length - 1]'(by omega)} : Set R3) :=
      hSegSubSpan _ _ _ (subset_affineSpan ℝ _ (by simp))
        (subset_affineSpan ℝ _ (by simp)) hp_seg
    have hp_u₀b : p ∈ segment ℝ u₀ b :=
      hHullInterSpan u₀ b (W[W.length - 1]'(by omega)) b' p hAv2_perm hp_hull hp_span
    exact hAdjWLast ⟨hp_seg, hp_u₀b⟩

  have hDisj_Δ₁ : ∀ (j : ℕ), 2 ≤ j → ∀ (hj1 : j + 1 < W.length) (hj : j < W.length),
      Disjoint Δ₁ (segment ℝ (W[j]'hj) (W[j + 1]'hj1)) := by
    intro j hj2 hj1 hj
    rw [Set.disjoint_left]
    intro p hp_hull hp_seg
    obtain ⟨q, hq_u₀b, hpq_le⟩ := hHullDist u₀ b' b p hp_hull
    have hlt := hSep1 j hj2 hj1 hj q hq_u₀b p hp_seg
    rw [norm_sub_rev q p] at hlt
    linarith

  have hEmpty1 : plEdgeUnion W ∩ Δ₁ = segment ℝ u₀ b := by
    ext p
    constructor
    · rintro ⟨hp_u, hp_hull⟩
      rcases Set.mem_iUnion.mp hp_u with ⟨idx, hp_edge⟩
      by_cases hi0 : idx.val = 0
      · have hm01 : (idx.val + 1) % W.length = 1 := by rw [hi0]; exact hW01
        rwa [hEdgeEq W W idx.val ((idx.val + 1) % W.length) 0 1
          idx.isLt (Nat.mod_lt _ (by omega)) (by omega) (by omega)
          (hGetEq W _ _ _ _ hi0) (hGetEq W _ _ _ _ hm01)] at hp_edge
      · by_cases hi1 : idx.val = 1
        · have hm12 : (idx.val + 1) % W.length = 2 := by rw [hi1]; exact hW12
          have hp_bu₂ : p ∈ segment ℝ b u₂ := by
            rwa [hEdgeEq W W idx.val ((idx.val + 1) % W.length) 1 2
              idx.isLt (Nat.mod_lt _ (by omega)) (by omega) (by omega)
              (hGetEq W _ _ _ _ hi1) (hGetEq W _ _ _ _ hm12)] at hp_edge
          have hp_span : p ∈ affineSpan ℝ ({u₀, b, u₂} : Set R3) :=
            hSegSubSpan _ _ _ (subset_affineSpan ℝ _ (by simp))
              (subset_affineSpan ℝ _ (by simp)) hp_bu₂
          have hp_u₀b : p ∈ segment ℝ u₀ b :=
            hHullInterSpan u₀ b u₂ b' p hAv1 hp_hull hp_span
          exact hp_u₀b
        · by_cases hilast : idx.val = W.length - 1
          · have hm_last1 : (idx.val + 1) % W.length = 0 := by
              rw [hilast]
              change (n - 1 + 1) % n = 0
              rw [show n - 1 + 1 = n by omega, Nat.mod_self]
            have hp_last : p ∈ segment ℝ (W[W.length - 1]'(by omega)) u₀ := by
              rwa [hEdgeEq W W idx.val ((idx.val + 1) % W.length) (W.length - 1) 0
                idx.isLt (Nat.mod_lt _ (by omega)) (by omega) (by omega)
                (hGetEq W _ _ _ _ hilast) (hGetEq W _ _ _ _ hm_last1)] at hp_edge
            have hp_eq : p = u₀ := hLast_Δ₁ ⟨hp_last, hp_hull⟩
            rw [hp_eq]
            exact left_mem_segment ℝ u₀ b
          · exfalso
            have hj2 : 2 ≤ idx.val := by omega
            have hj1 : idx.val + 1 < W.length := by omega
            have hm_j1 : (idx.val + 1) % W.length = idx.val + 1 := Nat.mod_eq_of_lt hj1
            rw [hGetEq W ((idx.val + 1) % W.length) (idx.val + 1) _ hj1 hm_j1] at hp_edge
            exact Set.disjoint_left.mp (hDisj_Δ₁ idx.val hj2 hj1 idx.isLt) hp_hull hp_edge
    · intro hp_seg
      refine ⟨Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩,
        segment_subset_convexHull (by simp) (by simp) hp_seg⟩
      rwa [hGetEq W ((0 + 1) % W.length) 1 _ (by omega) hW01]

  have hSegMid : SegmentSimple W_mid :=
    hHeadExpand u₀ b' b (u₂ :: rest) (by simp) hSegW hNonCol1 hEmpty1
  have hSimpleMid : IsSimplePoly W_mid :=
    (hSimpleIff W_mid (by omega)).mpr hSegMid
  have hExp1 : ElementaryTriangleExpand W W_mid :=
    ⟨[], u₀, b', b, u₂ :: rest, rfl, rfl, hNonCol1, hImgW.symm ▸ hEmpty1⟩
  have hStep1 : PLDeltaStep W W_mid :=
    ⟨hSimpleW, hSimpleMid, Or.inr (Or.inr (Or.inl hExp1))⟩

  
  have hW'_agree : ∀ (k : ℕ), k ≠ 1 → ∀ (hk' : k < W'.length) (hk : k < W.length),
      W'[k]'hk' = W[k]'hk := by
    intro k hne hk' hk
    rcases k with _ | _ | _
    · rfl
    · exact absurd rfl hne
    · rfl

  have h3_ne_1 : 3 % W.length ≠ 1 := by
    change 3 % n ≠ 1
    rw [hMod2 n 3 (by omega) (by omega)]
    split_ifs <;> omega

  have hEdge2_Δ₂ :
      segment ℝ u₂ (W[3 % W.length]'(Nat.mod_lt _ (by omega))) ∩ Δ₂ ⊆ {u₂} := by
    intro p ⟨hp_seg, hp_hull⟩
    have hp_hull' : p ∈ convexHull ℝ ({b, b', u₂} : Set R3) := by
      rwa [show ({b, b', u₂} : Set R3) = {b', b, u₂} by ext x; simp; tauto]
    have hp_span :
        p ∈ affineSpan ℝ ({b, u₂, W[3 % W.length]'(Nat.mod_lt _ (by omega))} : Set R3) :=
      hSegSubSpan _ _ _ (subset_affineSpan ℝ _ (by simp))
        (subset_affineSpan ℝ _ (by simp)) hp_seg
    have hp_bu₂ : p ∈ segment ℝ b u₂ :=
      hHullInterSpan b u₂ (W[3 % W.length]'(Nat.mod_lt _ (by omega))) b' p
        (hAv3 (Nat.mod_lt _ (by omega))) hp_hull' hp_span
    exact hAdjW12 ⟨hp_bu₂, hp_seg⟩

  have hDisj_Δ₂ : ∀ (j : ℕ), 3 ≤ j → ∀ (hj : j < W.length)
      (hj1 : (j + 1) % W.length < W.length),
      Disjoint Δ₂ (segment ℝ (W[j]'hj) (W[(j + 1) % W.length]'hj1)) := by
    intro j hj3 hj hj1
    rw [Set.disjoint_left]
    intro p hp_hull hp_seg
    have hp_hull' : p ∈ convexHull ℝ ({u₂, b', b} : Set R3) := by
      rwa [show ({u₂, b', b} : Set R3) = {b', b, u₂} by ext x; simp; tauto]
    obtain ⟨q, hq_u₂b, hpq_le⟩ := hHullDist u₂ b' b p hp_hull'
    rw [segment_symm] at hq_u₂b
    have hlt := hSep2 j hj3 hj hj1 q hq_u₂b p hp_seg
    rw [norm_sub_rev q p] at hlt
    linarith

  have hW'01 : (0 + 1) % W'.length = 1 := Nat.mod_eq_of_lt (by omega)
  have hW'02 : (0 + 2) % W'.length = 2 := Nat.mod_eq_of_lt (by omega)
  have hW'12 : (1 + 1) % W'.length = 2 := Nat.mod_eq_of_lt (by omega)

  have hW'_edge_ge2 : ∀ (k : ℕ), 2 ≤ k → ∀ (hk' : k < W'.length) (hk : k < W.length),
      segment ℝ (W'[k]'hk') (W'[(k + 1) % W'.length]'(Nat.mod_lt _ (by omega))) =
        segment ℝ (W[k]'hk) (W[(k + 1) % W.length]'(Nat.mod_lt _ (by omega))) := by
    intro k hk2 hk' hk
    have hk1_ne : (k + 1) % W.length ≠ 1 := by
      change (k + 1) % n ≠ 1
      rw [hMod2 n (k + 1) (by omega) (by omega)]
      split_ifs <;> omega
    apply hEdgeEq
    · exact hW'_agree k (by omega) hk' hk
    · calc W'[(k + 1) % W'.length]'(Nat.mod_lt _ (by omega))
          = W'[(k + 1) % W.length]'(by rw [hW'_len]; exact Nat.mod_lt _ (by omega)) :=
            hGetEq W' _ _ _ _ (by rw [hW'_len])
        _ = W[(k + 1) % W.length]'(Nat.mod_lt _ (by omega)) :=
            hW'_agree ((k + 1) % W.length) hk1_ne _ _

  have hEmpty2 : plEdgeUnion W' ∩ Δ₂ = segment ℝ b' u₂ := by
    ext p
    constructor
    · rintro ⟨hp_u, hp_hull⟩
      rcases Set.mem_iUnion.mp hp_u with ⟨idx, hp_edge⟩
      by_cases h0 : idx.val = 0
      · have hm01 : (idx.val + 1) % W'.length = 1 := by rw [h0]; exact hW'01
        have hp_0 : p ∈ segment ℝ u₀ b' := by
          rwa [hEdgeEq W' W' idx.val ((idx.val + 1) % W'.length) 0 1
            idx.isLt (Nat.mod_lt _ (by omega)) (by omega) (by omega)
            (hGetEq W' _ _ _ _ h0) (hGetEq W' _ _ _ _ hm01)] at hp_edge
        have hp_eq : p = b' := hApex ⟨hp_0, hp_hull⟩
        rw [hp_eq]
        exact left_mem_segment ℝ b' u₂
      · by_cases h1 : idx.val = 1
        · have hm12 : (idx.val + 1) % W'.length = 2 := by rw [h1]; exact hW'12
          rwa [hEdgeEq W' W' idx.val ((idx.val + 1) % W'.length) 1 2
            idx.isLt (Nat.mod_lt _ (by omega)) (by omega) (by omega)
            (hGetEq W' _ _ _ _ h1) (hGetEq W' _ _ _ _ hm12)] at hp_edge
        · by_cases h2 : idx.val = 2
          · have hp_2 : p ∈ segment ℝ u₂ (W[3 % W.length]'(Nat.mod_lt _ (by omega))) := by
              have heq := hW'_edge_ge2 2 (le_refl 2) (by omega) (by omega)
              rw [hEdgeEq W' W' idx.val ((idx.val + 1) % W'.length) 2 ((2 + 1) % W'.length)
                idx.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
                (hGetEq W' _ _ _ _ h2) (hGetEq W' _ _ _ _ (by rw [h2])),
                heq] at hp_edge
              exact hp_edge
            have hp_eq : p = u₂ := hEdge2_Δ₂ ⟨hp_2, hp_hull⟩
            rw [hp_eq]
            exact right_mem_segment ℝ b' u₂
          · exfalso
            have hj3 : 3 ≤ idx.val := by omega
            have hj_W : idx.val < W.length := by omega
            rw [hW'_edge_ge2 idx.val (by omega) idx.isLt hj_W] at hp_edge
            exact Set.disjoint_left.mp
              (hDisj_Δ₂ idx.val hj3 hj_W (Nat.mod_lt _ (by omega))) hp_hull hp_edge
    · intro hp_seg
      refine ⟨Set.mem_iUnion.mpr ⟨⟨1, by omega⟩, ?_⟩, hSeg_b'u₂_Δ₂ hp_seg⟩
      rwa [hGetEq W' ((1 + 1) % W'.length) 2 _ (by omega) hW'12]

  have hDisjW'0 : ∀ (j : ℕ) (hj : j < W'.length),
      j ≠ 0 → (0 + 1) % W'.length ≠ j → (j + 1) % W'.length ≠ 0 →
      Disjoint
        (segment ℝ (W'[0]'(by omega)) (W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega))))
        (segment ℝ (W'[j]'hj) (W'[(j + 1) % W'.length]'(Nat.mod_lt _ (by omega)))) := by
    intro j hj hj0 h01j hj10
    rw [hW'01] at h01j
    have hj_W : j < W.length := by omega
    have hj1_lt : j + 1 < W.length := by
      rw [hW'_len, hMod2 n (j + 1) (by omega) (by omega)] at hj10
      split_ifs at hj10 <;> omega
    have hm_j1 : (j + 1) % W.length = j + 1 := Nat.mod_eq_of_lt hj1_lt
    rw [hGetEq W' ((0 + 1) % W'.length) 1 _ (by omega) hW'01,
      hW'_edge_ge2 j (by omega) hj hj_W,
      hGetEq W ((j + 1) % W.length) (j + 1) _ hj1_lt hm_j1, Set.disjoint_left]
    intro p hp1 hp2
    exact Set.disjoint_left.mp (hDisj_Δ₁ j (by omega) hj1_lt hj_W) (hSeg_u₀b'_Δ₁ hp1) hp2

  have hDisjW'1 : ∀ (j : ℕ) (hj : j < W'.length),
      j ≠ 0 → j ≠ 1 → (1 + 1) % W'.length ≠ j →
      Disjoint
        (segment ℝ (W'[1]'(by omega)) (W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega))))
        (segment ℝ (W'[j]'hj) (W'[(j + 1) % W'.length]'(Nat.mod_lt _ (by omega)))) := by
    intro j hj hj0 hj1 h12j
    rw [hW'12] at h12j
    have hj_W : j < W.length := by omega
    rw [hGetEq W' ((1 + 1) % W'.length) 2 _ (by omega) hW'12,
      hW'_edge_ge2 j (by omega) hj hj_W, Set.disjoint_left]
    intro p hp1 hp2
    exact Set.disjoint_left.mp
      (hDisj_Δ₂ j (by omega) hj_W (Nat.mod_lt _ (by omega))) (hSeg_b'u₂_Δ₂ hp1) hp2

  have hSegW' : SegmentSimple W' := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro idx
      by_cases h0 : idx.val = 0
      · have hm01 : (idx.val + 1) % W'.length = 1 := by rw [h0]; exact hW'01
        rw [hGetEq W' idx.val 0 idx.isLt (by omega) h0,
          hGetEq W' ((idx.val + 1) % W'.length) 1 _ (by omega) hm01]
        exact hu₀_ne_b'
      · by_cases h1 : idx.val = 1
        · have hm12 : (idx.val + 1) % W'.length = 2 := by rw [h1]; exact hW'12
          rw [hGetEq W' idx.val 1 idx.isLt (by omega) h1,
            hGetEq W' ((idx.val + 1) % W'.length) 2 _ (by omega) hm12]
          exact hb'_ne_u₂
        · have hj_W : idx.val < W.length := by omega
          have hj1_ne : (idx.val + 1) % W.length ≠ 1 := by
            change (idx.val + 1) % n ≠ 1
            rw [hMod2 n (idx.val + 1) (by omega) (by omega)]
            split_ifs <;> omega
          have hm_lt_W : (idx.val + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
          have hm_lt_W' : (idx.val + 1) % W.length < W'.length := by omega
          have hm_mod_eq : (idx.val + 1) % W'.length = (idx.val + 1) % W.length :=
            congrArg (fun d => (idx.val + 1) % d) hW'_len
          rw [hW'_agree idx.val (by omega) idx.isLt hj_W,
            hGetEq W' ((idx.val + 1) % W'.length) ((idx.val + 1) % W.length) _ hm_lt_W' hm_mod_eq,
            hW'_agree ((idx.val + 1) % W.length) hj1_ne hm_lt_W' hm_lt_W]
          exact hSegW.2.1 ⟨idx.val, hj_W⟩
    · intro idx p ⟨hp1, hp2⟩
      by_cases h0 : idx.val = 0
      · have hm01 : (idx.val + 1) % W'.length = 1 := by rw [h0]; exact hW'01
        have hm02 : (idx.val + 2) % W'.length = 2 := by rw [h0]; exact hW'02
        have hp_0 : p ∈ segment ℝ u₀ b' := by
          rwa [hEdgeEq W' W' idx.val ((idx.val + 1) % W'.length) 0 1
            idx.isLt (Nat.mod_lt _ (by omega)) (by omega) (by omega)
            (hGetEq W' _ _ _ _ h0) (hGetEq W' _ _ _ _ hm01)] at hp1
        have hp_1 : p ∈ segment ℝ b' u₂ := by
          rwa [hEdgeEq W' W' ((idx.val + 1) % W'.length) ((idx.val + 2) % W'.length) 1 2
            (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega) (by omega)
            (hGetEq W' _ _ _ _ hm01) (hGetEq W' _ _ _ _ hm02)] at hp2
        have hp_eq : p = b' := hSeg01' ⟨hp_0, hp_1⟩
        rw [Set.mem_singleton_iff, hp_eq, hGetEq W' _ 1 _ (by omega) hm01]
        rfl
      · by_cases h1 : idx.val = 1
        · have hm12 : (idx.val + 1) % W'.length = 2 := by rw [h1]; exact hW'12
          have hp_1 : p ∈ segment ℝ b' u₂ := by
            rwa [hEdgeEq W' W' idx.val ((idx.val + 1) % W'.length) 1 2
              idx.isLt (Nat.mod_lt _ (by omega)) (by omega) (by omega)
              (hGetEq W' _ _ _ _ h1) (hGetEq W' _ _ _ _ hm12)] at hp1
          have hp_2 : p ∈ segment ℝ u₂ (W[3 % W.length]'(Nat.mod_lt _ (by omega))) := by
            have hm23 : (idx.val + 2) % W'.length = (2 + 1) % W'.length := by rw [h1]
            rw [hEdgeEq W' W' ((idx.val + 1) % W'.length) ((idx.val + 2) % W'.length)
              2 ((2 + 1) % W'.length)
              (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
              (by omega) (Nat.mod_lt _ (by omega))
              (hGetEq W' _ _ _ _ hm12) (hGetEq W' _ _ _ _ hm23),
              hW'_edge_ge2 2 (le_refl 2) (by omega) (by omega)] at hp2
            exact hp2
          have hp_eq : p = u₂ := hEdge2_Δ₂ ⟨hp_2, hSeg_b'u₂_Δ₂ hp_1⟩
          rw [Set.mem_singleton_iff, hp_eq, hGetEq W' _ 2 _ (by omega) hm12]
          rfl
        · by_cases hlast : idx.val = W'.length - 1
          · have hml1 : (idx.val + 1) % W'.length = 0 := by
              rw [hlast, hW'_len, show n - 1 + 1 = n by omega, Nat.mod_self]
            have hml2 : (idx.val + 2) % W'.length = 1 := by
              rw [hlast, hW'_len, show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            have hp_last : p ∈ segment ℝ (W[W.length - 1]'(by omega)) u₀ := by
              have hlast_val : W'[idx.val]'idx.isLt = W[W.length - 1]'(by omega) := by
                calc W'[idx.val]'idx.isLt
                    = W'[W'.length - 1]'(by omega) := hGetEq W' _ _ _ _ hlast
                  _ = W[W'.length - 1]'(by omega) :=
                      hW'_agree (W'.length - 1) (by omega) (by omega) (by omega)
                  _ = W[W.length - 1]'(by omega) := hGetEq W _ _ _ _ (by rw [hW'_len])
              have h0_val : W'[(idx.val + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = u₀ := by
                calc W'[(idx.val + 1) % W'.length]'(Nat.mod_lt _ (by omega))
                    = W'[0]'(by omega) := hGetEq W' _ _ _ _ hml1
                  _ = u₀ := rfl
              rwa [hlast_val, h0_val] at hp1
            have hp_0 : p ∈ segment ℝ u₀ b' := by
              rwa [hEdgeEq W' W' ((idx.val + 1) % W'.length) ((idx.val + 2) % W'.length) 0 1
                (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega) (by omega)
                (hGetEq W' _ _ _ _ hml1) (hGetEq W' _ _ _ _ hml2)] at hp2
            have hp_eq : p = u₀ := hLast_Δ₁ ⟨hp_last, hSeg_u₀b'_Δ₁ hp_0⟩
            rw [Set.mem_singleton_iff, hp_eq, hGetEq W' _ 0 _ (by omega) hml1]
            rfl
          · have hj2 : 2 ≤ idx.val := by omega
            have hj1_lt : idx.val + 1 < W.length := by omega
            have hj_W : idx.val < W.length := by omega
            have hm_j1_W' : (idx.val + 1) % W'.length = idx.val + 1 :=
              Nat.mod_eq_of_lt (by omega)
            have hm_j1_W : (idx.val + 1) % W.length = idx.val + 1 :=
              Nat.mod_eq_of_lt hj1_lt
            have hp1_W :
                p ∈ segment ℝ (W[idx.val]'hj_W)
                  (W[(idx.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) := by
              rwa [hW'_edge_ge2 idx.val hj2 idx.isLt hj_W] at hp1
            have hp2_W :
                p ∈ segment ℝ (W[(idx.val + 1) % W.length]'(Nat.mod_lt _ (by omega)))
                  (W[(idx.val + 2) % W.length]'(Nat.mod_lt _ (by omega))) := by
              have hm_j2 : ((idx.val + 1) + 1) % W'.length = (idx.val + 2) % W'.length := rfl
              rw [hEdgeEq W' W' ((idx.val + 1) % W'.length) ((idx.val + 2) % W'.length)
                (idx.val + 1) (((idx.val + 1) + 1) % W'.length)
                (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                (by omega) (Nat.mod_lt _ (by omega))
                (hGetEq W' _ _ _ _ hm_j1_W') (hGetEq W' _ _ _ _ hm_j2.symm),
                hW'_edge_ge2 (idx.val + 1) (by omega) (by omega) hj1_lt] at hp2
              rwa [hEdgeEq W W ((idx.val + 1) % W.length) ((idx.val + 2) % W.length)
                (idx.val + 1) (((idx.val + 1) + 1) % W.length)
                (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                hj1_lt (Nat.mod_lt _ (by omega))
                (hGetEq W _ _ _ _ hm_j1_W) rfl]
            have hres := hSegW.2.2.1 ⟨idx.val, hj_W⟩ ⟨hp1_W, hp2_W⟩
            rw [Set.mem_singleton_iff] at hres ⊢
            calc p = W[(idx.val + 1) % W.length]'(Nat.mod_lt _ (by omega)) := hres
              _ = W[idx.val + 1]'hj1_lt := hGetEq W _ _ _ _ hm_j1_W
              _ = W'[idx.val + 1]'(by omega) :=
                  (hW'_agree (idx.val + 1) (by omega) (by omega) hj1_lt).symm
              _ = W'[(idx.val + 1) % W'.length]'(Nat.mod_lt _ (by omega)) :=
                  hGetEq W' _ _ _ _ hm_j1_W'.symm
    · intro idx₁ idx₂ hne h12 h21
      by_cases hi0 : idx₁.val = 0
      · rw [hEdgeEq W' W' idx₁.val ((idx₁.val + 1) % W'.length) 0 ((0 + 1) % W'.length)
          idx₁.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
          (hGetEq W' _ _ _ _ hi0) (hGetEq W' _ _ _ _ (by rw [hi0]))]
        exact hDisjW'0 idx₂.val idx₂.isLt (by omega)
          (by simpa [hi0] using h12) (by simpa [hi0] using h21)
      · by_cases hj0 : idx₂.val = 0
        · rw [hEdgeEq W' W' idx₂.val ((idx₂.val + 1) % W'.length) 0 ((0 + 1) % W'.length)
            idx₂.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
            (hGetEq W' _ _ _ _ hj0) (hGetEq W' _ _ _ _ (by rw [hj0]))]
          exact (hDisjW'0 idx₁.val idx₁.isLt hi0
            (by simpa [hj0] using h21) (by simpa [hj0] using h12)).symm
        · by_cases hi1 : idx₁.val = 1
          · rw [hEdgeEq W' W' idx₁.val ((idx₁.val + 1) % W'.length) 1 ((1 + 1) % W'.length)
              idx₁.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
              (hGetEq W' _ _ _ _ hi1) (hGetEq W' _ _ _ _ (by rw [hi1]))]
            exact hDisjW'1 idx₂.val idx₂.isLt hj0 (by omega) (by simpa [hi1] using h12)
          · by_cases hj1 : idx₂.val = 1
            · rw [hEdgeEq W' W' idx₂.val ((idx₂.val + 1) % W'.length) 1 ((1 + 1) % W'.length)
                idx₂.isLt (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega))
                (hGetEq W' _ _ _ _ hj1) (hGetEq W' _ _ _ _ (by rw [hj1]))]
              exact (hDisjW'1 idx₁.val idx₁.isLt hi0 hi1 (by simpa [hj1] using h21)).symm
            · have hi_W : idx₁.val < W.length := by omega
              have hj_W : idx₂.val < W.length := by omega
              rw [hW'_edge_ge2 idx₁.val (by omega) idx₁.isLt hi_W,
                hW'_edge_ge2 idx₂.val (by omega) idx₂.isLt hj_W]
              exact hSegW.2.2.2 ⟨idx₁.val, hi_W⟩ ⟨idx₂.val, hj_W⟩ hne
                (by simpa only [hW'_len] using h12) (by simpa only [hW'_len] using h21)

  have hSimpleW' : IsSimplePoly W' := (hSimpleIff W' (by omega)).mpr hSegW'
  have hImgW' : plPolyImage W' = plEdgeUnion W' := hImgEq W' (by omega)
  have hExp2 : ElementaryTriangleExpand W' W_mid :=
    ⟨[u₀], b', b, u₂, rest, rfl, rfl, hNonCol2, hImgW'.symm ▸ hEmpty2⟩
  have hStep2 : PLDeltaStep W_mid W' :=
    ⟨hSimpleMid, hSimpleW', Or.inr (Or.inr (Or.inr hExp2))⟩
  exact ⟨hSimpleW',
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hStep1) (Relation.EqvGen.rel _ _ hStep2)⟩


theorem simple_poly_ball_clearance_and_gp_point : (∀ U : List R3, IsSimplePoly U →
      ∃ ρ δ_clear : ℝ, 0 < ρ ∧ 2 * ρ < δ_clear ∧
        ∀ Z : List R3, Z.length = U.length →
          (∀ i : ℕ, ∀ hiZ : i < Z.length, ∀ hiU : i < U.length,
            ‖Z[i]'hiZ - U[i]'hiU‖ < ρ) →
          IsSimplePoly Z ∧
          (∀ i j : ℕ, ∀ hi : i < Z.length, ∀ hj : j < Z.length,
            ∀ hi1 : (i + 1) % Z.length < Z.length,
            ∀ hj1 : (j + 1) % Z.length < Z.length,
            i ≠ j → (i + 1) % Z.length ≠ j → (j + 1) % Z.length ≠ i →
            ∀ x ∈ segment ℝ (Z[i]'hi) (Z[(i + 1) % Z.length]'hi1),
            ∀ y ∈ segment ℝ (Z[j]'hj) (Z[(j + 1) % Z.length]'hj1),
              δ_clear ≤ ‖x - y‖)) ∧
    (∀ (c : R3) (r : ℝ), 0 < r → ∀ triples : List (R3 × R3 × R3),
      ∃ p ∈ Metric.ball c r,
        ∀ t ∈ triples, p ∉ affineSpan ℝ ({t.1, t.2.1, t.2.2} : Set R3)) :=
by
  have hGetEq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha hb rfl
    rfl

  
  have hSimpIff : ∀ V : List R3, IsSimplePoly V ↔ SegmentSimple V := by
    intro V
    by_cases hn3 : 3 ≤ V.length
    · set n := V.length
      have hn_ne : V.length ≠ 0 := by omega
      have hn_pos : 0 < n := by omega
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hMod2n : ∀ x : ℕ, x < 2 * n → x % n = if x < n then x else x - n := by
        intro x hx
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have hsub : x - n < n := by omega
          conv_lhs => rw [show x = (x - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      have hEval : ∀ (k : ℕ) (hk : k < n) (α : ℝ), 0 ≤ α → α < 1 →
          (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (n : ℝ) ∧
          (Int.floor ((k : ℝ) + α)).toNat = k ∧
          plCurve V ((k : ℝ) + α) =
            (1 - α) • (V[k]'hk) + α • (V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
        intro k hk α hα0 hα1
        have hk_le : k + 1 ≤ n := by omega
        have hk_rle : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_le
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have ht0 : 0 ≤ (k : ℝ) + α := by linarith
        have htn : (k : ℝ) + α < (n : ℝ) := by linarith
        have hdiv0 : 0 ≤ ((k : ℝ) + α) / (n : ℝ) := div_nonneg ht0 (le_of_lt hn_rpos)
        have hdiv1 : ((k : ℝ) + α) / (n : ℝ) < 1 := (div_lt_one hn_rpos).mpr htn
        have hfl_div : Int.floor (((k : ℝ) + α) / (n : ℝ)) = 0 := by
          rw [Int.floor_eq_iff]
          norm_num
          exact ⟨hdiv0, hdiv1⟩
        let s0 : ℝ := ((k : ℝ) + α) - (n : ℝ) * (Int.floor (((k : ℝ) + α) / (n : ℝ)) : ℝ)
        have hs0 : s0 = (k : ℝ) + α := by
          dsimp only [s0]
          rw [hfl_div]
          ring
        have hfl_t : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by linarith, by linarith⟩
        have htoNat : (Int.floor ((k : ℝ) + α)).toNat = k := by
          rw [hfl_t, Int.toNat_natCast]
        let k0 : ℕ := (Int.floor s0).toNat
        have hk0 : k0 = k := by
          dsimp only [k0]
          rw [hs0, htoNat]
        have hα_eq : s0 - (k0 : ℝ) = α := by
          rw [hs0, hk0]
          ring
        have hv0 : V[k0 % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) = V[k]'hk := by
          apply hGetEq
          rw [hk0, Nat.mod_eq_of_lt hk]
        have hv1 : V[(k0 + 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) =
            V[(k + 1) % n]'(Nat.mod_lt _ hn_pos) := by
          apply hGetEq
          rw [hk0]
        refine ⟨⟨ht0, htn⟩, htoNat, ?_⟩
        simp only [plCurve, hn_ne, ↓reduceDIte]
        change (1 - (s0 - (k0 : ℝ))) • V[k0 % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) +
          (s0 - (k0 : ℝ)) • V[(k0 + 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) = _
        rw [hα_eq, hv0, hv1]
      have hDecomp : ∀ t ∈ Set.Ico (0 : ℝ) (n : ℝ),
          ∃ (k : ℕ) (hk : k < n) (α : ℝ),
            0 ≤ α ∧ α < 1 ∧ t = (k : ℝ) + α := by
        rintro t ⟨ht0, htn⟩
        let k : ℕ := (Int.floor t).toNat
        have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
        have hfln : Int.floor t < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast htn)
        have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
        have hk_lt : k < n := by omega
        have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
        refine ⟨k, hk_lt, t - (k : ℝ), ?_, ?_, by ring⟩
        · rw [hk_real]; linarith [Int.floor_le t]
        · rw [hk_real]; linarith [Int.lt_floor_add_one t]
      have hLift : ∀ (k : ℕ) (hk : k < n) (x : R3),
          x ∈ segment ℝ (V[k]'hk) (V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) →
          ∃ t ∈ Set.Ico (0 : ℝ) (n : ℝ),
            plCurve V t = x ∧
            ((Int.floor t).toNat = k ∨
              ((Int.floor t).toNat = (k + 1) % n ∧
                x = V[(k + 1) % n]'(Nat.mod_lt _ hn_pos))) := by
        intro k hk x hx
        rw [segment_eq_image] at hx
        rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        rcases lt_or_eq_of_le hθ1 with hlt | rfl
        · obtain ⟨ht_mem, hfl_t, hpl_t⟩ := hEval k hk θ hθ0 hlt
          exact ⟨(k : ℝ) + θ, ht_mem, hpl_t, Or.inl hfl_t⟩
        · let k1 : ℕ := (k + 1) % n
          have hk1 : k1 < n := Nat.mod_lt _ hn_pos
          obtain ⟨ht_mem, hfl_t, hpl_t⟩ := hEval k1 hk1 0 (le_refl 0) zero_lt_one
          refine ⟨(k1 : ℝ) + 0, ht_mem, ?_, Or.inr ⟨hfl_t, ?_⟩⟩
          · rw [hpl_t]; simp [k1]
          · simp
      constructor
      · intro hSimp
        have hInj := hSimp.2
        refine ⟨hn3, ?_, ?_, ?_⟩
        · intro i hEqV
          obtain ⟨hs_mem, _, hpl_s⟩ := hEval i.val i.isLt 0 (le_refl 0) zero_lt_one
          obtain ⟨ht_mem, _, hpl_t⟩ := hEval i.val i.isLt (1 / 2) (by norm_num) (by norm_num)
          have hst_eq : plCurve V ((i.val : ℝ) + 0) = plCurve V ((i.val : ℝ) + 1 / 2) := by
            rw [hpl_s, hpl_t, ← hEqV]
            simp only [sub_zero, one_smul, zero_smul, add_zero]
            rw [← add_smul]
            norm_num
          have hpar := hInj _ hs_mem _ ht_mem hst_eq
          linarith
        · intro i x hx
          rw [Set.mem_singleton_iff]
          by_contra hx_ne
          rcases hx with ⟨hx1, hx2⟩
          obtain ⟨s, hs_mem, hpl_s, hfl_s⟩ := hLift i.val i.isLt x hx1
          have hfl_s_eq : (Int.floor s).toNat = i.val := by
            rcases hfl_s with h | ⟨_, hx_eq⟩
            · exact h
            · exact absurd hx_eq hx_ne
          let k1 : ℕ := (i.val + 1) % n
          have hk1 : k1 < n := Nat.mod_lt _ hn_pos
          have hk2_eq : V[(k1 + 1) % n]'(Nat.mod_lt _ hn_pos) =
              V[(i.val + 2) % n]'(Nat.mod_lt _ hn_pos) := by
            apply hGetEq
            dsimp only [k1]
            rw [Nat.mod_add_mod]
          have hx2' : x ∈ segment ℝ (V[k1]'hk1) (V[(k1 + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
            rw [hk2_eq]
            exact hx2
          obtain ⟨t, ht_mem, hpl_t, hfl_t⟩ := hLift k1 hk1 x hx2'
          have hst : s = t := hInj _ hs_mem _ ht_mem (hpl_s.trans hpl_t.symm)
          rw [hst] at hfl_s_eq
          have hi_lt : i.val < n := i.isLt
          rcases hfl_t with h1 | ⟨h2, _⟩
          · have heq : i.val = (i.val + 1) % n := hfl_s_eq.symm.trans h1
            rw [hMod2n (i.val + 1) (by omega)] at heq
            split_ifs at heq <;> omega
          · have heq : i.val = (i.val + 2) % n := by
              calc i.val = (k1 + 1) % n := hfl_s_eq.symm.trans h2
                _ = (i.val + 2) % n := by dsimp only [k1]; rw [Nat.mod_add_mod]
            rw [hMod2n (i.val + 2) (by omega)] at heq
            split_ifs at heq <;> omega
        · intro i j hij hi1j hj1i
          rw [Set.disjoint_left]
          intro x hx1 hx2
          obtain ⟨s, hs_mem, hpl_s, hfl_s⟩ := hLift i.val i.isLt x hx1
          obtain ⟨t, ht_mem, hpl_t, hfl_t⟩ := hLift j.val j.isLt x hx2
          have hst : s = t := hInj _ hs_mem _ ht_mem (hpl_s.trans hpl_t.symm)
          have hfl_eq : (Int.floor s).toNat = (Int.floor t).toNat := by rw [hst]
          have hi_lt : i.val < n := i.isLt
          have hj_lt : j.val < n := j.isLt
          rcases hfl_s with hs1 | ⟨hs2, _⟩ <;> rcases hfl_t with ht1 | ⟨ht2, _⟩
          · exact hij (hs1.symm.trans (hfl_eq.trans ht1))
          · exact hj1i (hs1.symm.trans (hfl_eq.trans ht2)).symm
          · exact hi1j (hs2.symm.trans (hfl_eq.trans ht1))
          · have heq : (i.val + 1) % n = (j.val + 1) % n := hs2.symm.trans (hfl_eq.trans ht2)
            rw [hMod2n (i.val + 1) (by omega), hMod2n (j.val + 1) (by omega)] at heq
            have hij_eq : i.val = j.val := by split_ifs at heq <;> omega
            exact hij hij_eq
      · rintro ⟨_, hS1, hS2, hS3⟩
        refine ⟨hn3, ?_⟩
        intro s hs t ht hpl_eq
        obtain ⟨i, hi, α, hα0, hα1, rfl⟩ := hDecomp s hs
        obtain ⟨j, hj, β, hβ0, hβ1, rfl⟩ := hDecomp t ht
        obtain ⟨_, _, hpl_s⟩ := hEval i hi α hα0 hα1
        obtain ⟨_, _, hpl_t⟩ := hEval j hj β hβ0 hβ1
        let x : R3 := plCurve V ((i : ℝ) + α)
        have hx_i : x ∈ segment ℝ (V[i]'hi) (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
          rw [segment_eq_image]
          exact ⟨α, ⟨hα0, le_of_lt hα1⟩, hpl_s.symm⟩
        have hx_j : x ∈ segment ℝ (V[j]'hj) (V[(j + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
          rw [segment_eq_image]
          exact ⟨β, ⟨hβ0, le_of_lt hβ1⟩, (hpl_eq.trans hpl_t).symm⟩
        by_cases hij : i = j
        · subst hij
          have hcomb : (1 - α) • (V[i]'hi) + α • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) =
              (1 - β) • (V[i]'hi) + β • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) :=
            hpl_s.symm.trans (hpl_eq.trans hpl_t)
          have hdiff : (α - β) • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) - V[i]'hi) = 0 := by
            rw [smul_sub, sub_smul, sub_smul]
            have h1 : (1 - α) • (V[i]'hi) = V[i]'hi - α • (V[i]'hi) := by
              rw [sub_smul, one_smul]
            have h2 : (1 - β) • (V[i]'hi) = V[i]'hi - β • (V[i]'hi) := by
              rw [sub_smul, one_smul]
            rw [h1, h2] at hcomb
            exact sub_eq_zero.mpr (by
              calc α • V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) - β • V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)
                  = (V[i]'hi - β • V[i]'hi + β • V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) -
                    (V[i]'hi - α • V[i]'hi + β • V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) +
                    ((V[i]'hi - α • V[i]'hi + α • V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) -
                    (V[i]'hi - β • V[i]'hi + β • V[(i + 1) % n]'(Nat.mod_lt _ hn_pos))) := by abel
                _ = (V[i]'hi - β • V[i]'hi + β • V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) -
                    (V[i]'hi - α • V[i]'hi + β • V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) + 0 := by
                      rw [hcomb, sub_self]
                _ = α • V[i]'hi - β • V[i]'hi := by abel)
          rcases smul_eq_zero.mp hdiff with hαβ | hv_eq
          · linarith
          · exfalso
            exact hS1 ⟨i, hi⟩ (sub_eq_zero.mp hv_eq).symm
        · by_cases hi1j : (i + 1) % n = j
          · exfalso
            have hj2_eq : V[(j + 1) % n]'(Nat.mod_lt _ hn_pos) =
                V[(i + 2) % n]'(Nat.mod_lt _ hn_pos) := by
              apply hGetEq
              rw [← hi1j, Nat.mod_add_mod]
            have hx_j' : x ∈ segment ℝ (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos))
                (V[(i + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
              have hv_j : V[j]'hj = V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) :=
                hGetEq V j ((i + 1) % n) hj _ hi1j.symm
              rw [← hv_j, ← hj2_eq]
              exact hx_j
            have hx_eq : x = V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) :=
              Set.mem_singleton_iff.mp (hS2 ⟨i, hi⟩ ⟨hx_i, hx_j'⟩)
            have hsmul : (1 - α) • (V[i]'hi - V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) = 0 := by
              have h1 : (1 - α) • (V[i]'hi) + α • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) =
                  V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) := hpl_s.symm.trans hx_eq
              calc (1 - α) • (V[i]'hi - V[(i + 1) % n]'(Nat.mod_lt _ hn_pos))
                  = ((1 - α) • (V[i]'hi) + α • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos))) -
                    ((1 - α) • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) +
                      α • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos))) := by
                      rw [smul_sub]; abel
                _ = V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) -
                    V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) := by
                      rw [h1, ← add_smul, sub_add_cancel, one_smul]
                _ = 0 := sub_self _
            rcases smul_eq_zero.mp hsmul with h1α | hv_eq
            · linarith
            · exact hS1 ⟨i, hi⟩ (sub_eq_zero.mp hv_eq)
          · by_cases hj1i : (j + 1) % n = i
            · exfalso
              have hi2_eq : V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) =
                  V[(j + 2) % n]'(Nat.mod_lt _ hn_pos) := by
                apply hGetEq
                rw [← hj1i, Nat.mod_add_mod]
              have hx_i' : x ∈ segment ℝ (V[(j + 1) % n]'(Nat.mod_lt _ hn_pos))
                  (V[(j + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
                have hv_i : V[i]'hi = V[(j + 1) % n]'(Nat.mod_lt _ hn_pos) :=
                  hGetEq V i ((j + 1) % n) hi _ hj1i.symm
                rw [← hv_i, ← hi2_eq]
                exact hx_i
              have hx_eq : x = V[(j + 1) % n]'(Nat.mod_lt _ hn_pos) :=
                Set.mem_singleton_iff.mp (hS2 ⟨j, hj⟩ ⟨hx_j, hx_i'⟩)
              have hsmul : (1 - β) • (V[j]'hj - V[(j + 1) % n]'(Nat.mod_lt _ hn_pos)) = 0 := by
                have h1 : (1 - β) • (V[j]'hj) + β • (V[(j + 1) % n]'(Nat.mod_lt _ hn_pos)) =
                    V[(j + 1) % n]'(Nat.mod_lt _ hn_pos) :=
                  (hpl_eq.trans hpl_t).symm.trans hx_eq
                calc (1 - β) • (V[j]'hj - V[(j + 1) % n]'(Nat.mod_lt _ hn_pos))
                    = ((1 - β) • (V[j]'hj) + β • (V[(j + 1) % n]'(Nat.mod_lt _ hn_pos))) -
                      ((1 - β) • (V[(j + 1) % n]'(Nat.mod_lt _ hn_pos)) +
                        β • (V[(j + 1) % n]'(Nat.mod_lt _ hn_pos))) := by
                        rw [smul_sub]; abel
                  _ = V[(j + 1) % n]'(Nat.mod_lt _ hn_pos) -
                      V[(j + 1) % n]'(Nat.mod_lt _ hn_pos) := by
                        rw [h1, ← add_smul, sub_add_cancel, one_smul]
                  _ = 0 := sub_self _
              rcases smul_eq_zero.mp hsmul with h1β | hv_eq
              · linarith
              · exact hS1 ⟨j, hj⟩ (sub_eq_zero.mp hv_eq)
            · exfalso
              exact Set.disjoint_left.mp (hS3 ⟨i, hi⟩ ⟨j, hj⟩ hij hi1j hj1i) hx_i hx_j
    · constructor
      · intro h; exact absurd h.1 hn3
      · intro h; exact absurd h.1 hn3

  
  have hRayPos : ∀ (a b c : R3), a ≠ b → b ≠ c →
      segment ℝ a b ∩ segment ℝ b c ⊆ {b} →
      0 < ‖‖a - b‖⁻¹ • (a - b) - ‖c - b‖⁻¹ • (c - b)‖ := by
    intro a b c hab hbc hSub
    let d₁ : R3 := a - b
    let d₂ : R3 := c - b
    have hd₁_ne : d₁ ≠ 0 := sub_ne_zero.mpr hab
    have hd₂_ne : d₂ ≠ 0 := sub_ne_zero.mpr hbc.symm
    have hd₁_pos : 0 < ‖d₁‖ := norm_pos_iff.mpr hd₁_ne
    have hd₂_pos : 0 < ‖d₂‖ := norm_pos_iff.mpr hd₂_ne
    rw [norm_sub_pos_iff]
    intro heq
    let m : ℝ := min ‖d₁‖ ‖d₂‖
    have hm_pos : 0 < m := lt_min hd₁_pos hd₂_pos
    let x : R3 := b + m • (‖d₁‖⁻¹ • d₁)
    have hx1 : x ∈ segment ℝ a b := by
      rw [segment_symm, segment_eq_image']
      refine ⟨m * ‖d₁‖⁻¹, ⟨mul_nonneg (le_of_lt hm_pos) (inv_nonneg.mpr (le_of_lt hd₁_pos)), ?_⟩, ?_⟩
      · calc m * ‖d₁‖⁻¹ ≤ ‖d₁‖ * ‖d₁‖⁻¹ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr (le_of_lt hd₁_pos))
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hd₁_pos)
      · dsimp only [x, d₁]
        rw [mul_smul]
    have hx2 : x ∈ segment ℝ b c := by
      rw [segment_eq_image']
      refine ⟨m * ‖d₂‖⁻¹, ⟨mul_nonneg (le_of_lt hm_pos) (inv_nonneg.mpr (le_of_lt hd₂_pos)), ?_⟩, ?_⟩
      · calc m * ‖d₂‖⁻¹ ≤ ‖d₂‖ * ‖d₂‖⁻¹ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr (le_of_lt hd₂_pos))
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hd₂_pos)
      · dsimp only [x, d₂]
        rw [heq, mul_smul]
    have hxb : x = b := Set.mem_singleton_iff.mp (hSub ⟨hx1, hx2⟩)
    have hsmul0 : (m * ‖d₁‖⁻¹) • d₁ = 0 := by
      calc (m * ‖d₁‖⁻¹) • d₁ = x - b := by
            dsimp only [x]; rw [mul_smul, add_sub_cancel_left]
        _ = 0 := by rw [hxb, sub_self]
    rcases smul_eq_zero.mp hsmul0 with hm0 | hd0
    · exact (ne_of_gt (mul_pos hm_pos (inv_pos.mpr hd₁_pos))) hm0
    · exact hd₁_ne hd0

  have hUnitDiff : ∀ (v w : R3), 0 < ‖v‖ → 0 < ‖w‖ →
      ‖v‖ * ‖‖w‖⁻¹ • w - ‖v‖⁻¹ • v‖ ≤ 2 * ‖w - v‖ := by
    intro v w hv hw
    have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv
    have hw_ne : ‖w‖ ≠ 0 := ne_of_gt hw
    have hid : ‖v‖ • (‖w‖⁻¹ • w - ‖v‖⁻¹ • v) =
        (w - v) + (‖v‖ - ‖w‖) • (‖w‖⁻¹ • w) := by
      rw [smul_sub, sub_smul, ← mul_smul, ← mul_smul, ← mul_smul,
        mul_inv_cancel₀ hv_ne, mul_inv_cancel₀ hw_ne, one_smul, one_smul]
      abel
    have huw_norm : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw)), inv_mul_cancel₀ hw_ne]
    calc ‖v‖ * ‖‖w‖⁻¹ • w - ‖v‖⁻¹ • v‖
        = ‖‖v‖ • (‖w‖⁻¹ • w - ‖v‖⁻¹ • v)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hv)]
      _ = ‖(w - v) + (‖v‖ - ‖w‖) • (‖w‖⁻¹ • w)‖ := by rw [hid]
      _ ≤ ‖w - v‖ + ‖(‖v‖ - ‖w‖) • (‖w‖⁻¹ • w)‖ := norm_add_le _ _
      _ = ‖w - v‖ + |‖v‖ - ‖w‖| := by
          rw [norm_smul, Real.norm_eq_abs, huw_norm, mul_one]
      _ ≤ ‖w - v‖ + ‖w - v‖ := by
          gcongr
          rw [norm_sub_rev w v]
          exact abs_norm_sub_norm_le v w
      _ = 2 * ‖w - v‖ := by ring

  have hRayPerturb : ∀ (a b c a' b' c' : R3) (L θ ρ : ℝ),
      0 < L → 0 < θ →
      L ≤ ‖a - b‖ → L ≤ ‖c - b‖ →
      θ ≤ ‖‖a - b‖⁻¹ • (a - b) - ‖c - b‖⁻¹ • (c - b)‖ →
      4 * ρ ≤ L → 10 * ρ ≤ L * θ →
      ‖a' - a‖ < ρ → ‖b' - b‖ < ρ → ‖c' - c‖ < ρ →
      a' ≠ b' ∧ segment ℝ a' b' ∩ segment ℝ b' c' ⊆ {b'} := by
    intro a b c a' b' c' L θ ρ hL hθ hLab hLcb hθ_le h4ρ h10ρ ha' hb' hc'
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) ha'
    let v₁ : R3 := a - b
    let w₁ : R3 := a' - b'
    let v₂ : R3 := c - b
    let w₂ : R3 := c' - b'
    have hwv₁ : ‖w₁ - v₁‖ < 2 * ρ := by
      have hsub : w₁ - v₁ = (a' - a) - (b' - b) := by dsimp only [w₁, v₁]; abel
      have htri : ‖w₁ - v₁‖ ≤ ‖a' - a‖ + ‖b' - b‖ := by rw [hsub]; exact norm_sub_le _ _
      linarith
    have hwv₂ : ‖w₂ - v₂‖ < 2 * ρ := by
      have hsub : w₂ - v₂ = (c' - c) - (b' - b) := by dsimp only [w₂, v₂]; abel
      have htri : ‖w₂ - v₂‖ ≤ ‖c' - c‖ + ‖b' - b‖ := by rw [hsub]; exact norm_sub_le _ _
      linarith
    have hw₁_pos : 0 < ‖w₁‖ := by
      have htri : ‖v₁‖ ≤ ‖w₁‖ + ‖w₁ - v₁‖ := by
        calc ‖v₁‖ = ‖w₁ - (w₁ - v₁)‖ := by abel_nf
          _ ≤ ‖w₁‖ + ‖w₁ - v₁‖ := norm_sub_le _ _
      linarith
    have hw₂_pos : 0 < ‖w₂‖ := by
      have htri : ‖v₂‖ ≤ ‖w₂‖ + ‖w₂ - v₂‖ := by
        calc ‖v₂‖ = ‖w₂ - (w₂ - v₂)‖ := by abel_nf
          _ ≤ ‖w₂‖ + ‖w₂ - v₂‖ := norm_sub_le _ _
      linarith
    have hv₁_pos : 0 < ‖v₁‖ := lt_of_lt_of_le hL hLab
    have hv₂_pos : 0 < ‖v₂‖ := lt_of_lt_of_le hL hLcb
    have ha'b' : a' ≠ b' := sub_ne_zero.mp (norm_pos_iff.mp hw₁_pos)
    have hu₁ : ‖‖w₁‖⁻¹ • w₁ - ‖v₁‖⁻¹ • v₁‖ < (2 / 5) * θ := by
      have h1 : L * ‖‖w₁‖⁻¹ • w₁ - ‖v₁‖⁻¹ • v₁‖ ≤ ‖v₁‖ * ‖‖w₁‖⁻¹ • w₁ - ‖v₁‖⁻¹ • v₁‖ :=
        mul_le_mul_of_nonneg_right hLab (norm_nonneg _)
      have h2 := hUnitDiff v₁ w₁ hv₁_pos hw₁_pos
      nlinarith
    have hu₂ : ‖‖w₂‖⁻¹ • w₂ - ‖v₂‖⁻¹ • v₂‖ < (2 / 5) * θ := by
      have h1 : L * ‖‖w₂‖⁻¹ • w₂ - ‖v₂‖⁻¹ • v₂‖ ≤ ‖v₂‖ * ‖‖w₂‖⁻¹ • w₂ - ‖v₂‖⁻¹ • v₂‖ :=
        mul_le_mul_of_nonneg_right hLcb (norm_nonneg _)
      have h2 := hUnitDiff v₂ w₂ hv₂_pos hw₂_pos
      nlinarith
    have hu_ne : ‖w₁‖⁻¹ • w₁ ≠ ‖w₂‖⁻¹ • w₂ := by
      intro heq
      have htri : ‖‖v₁‖⁻¹ • v₁ - ‖v₂‖⁻¹ • v₂‖ ≤
          ‖‖w₁‖⁻¹ • w₁ - ‖v₁‖⁻¹ • v₁‖ + ‖‖w₂‖⁻¹ • w₂ - ‖v₂‖⁻¹ • v₂‖ := by
        calc ‖‖v₁‖⁻¹ • v₁ - ‖v₂‖⁻¹ • v₂‖
            = ‖(‖v₁‖⁻¹ • v₁ - ‖w₁‖⁻¹ • w₁) + (‖w₂‖⁻¹ • w₂ - ‖v₂‖⁻¹ • v₂)‖ := by
              rw [heq]; abel_nf
          _ ≤ ‖‖v₁‖⁻¹ • v₁ - ‖w₁‖⁻¹ • w₁‖ + ‖‖w₂‖⁻¹ • w₂ - ‖v₂‖⁻¹ • v₂‖ := norm_add_le _ _
          _ = ‖‖w₁‖⁻¹ • w₁ - ‖v₁‖⁻¹ • v₁‖ + ‖‖w₂‖⁻¹ • w₂ - ‖v₂‖⁻¹ • v₂‖ := by
              rw [norm_sub_rev]
      linarith
    refine ⟨ha'b', ?_⟩
    rintro x ⟨hx1, hx2⟩
    rw [Set.mem_singleton_iff]
    by_contra hxb
    rw [segment_symm, segment_eq_image'] at hx1
    rw [segment_eq_image'] at hx2
    rcases hx1 with ⟨α, ⟨hα0, _⟩, hα_eq⟩
    rcases hx2 with ⟨β, ⟨hβ0, _⟩, hβ_eq⟩
    have hα_ne : α ≠ 0 := by
      rintro rfl
      simp only [zero_smul, add_zero] at hα_eq
      exact hxb hα_eq.symm
    have hβ_ne : β ≠ 0 := by
      rintro rfl
      simp only [zero_smul, add_zero] at hβ_eq
      exact hxb hβ_eq.symm
    have hα_pos : 0 < α := lt_of_le_of_ne hα0 hα_ne.symm
    have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 hβ_ne.symm
    have hαβ_vec : α • w₁ = β • w₂ := add_left_cancel (hα_eq.trans hβ_eq.symm)
    have hαβ_norm : α * ‖w₁‖ = β * ‖w₂‖ := by
      have h := congrArg norm hαβ_vec
      simpa only [norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos),
        Real.norm_of_nonneg (le_of_lt hβ_pos)] using h
    have hw₁_ne : ‖w₁‖ ≠ 0 := ne_of_gt hw₁_pos
    have hw₂_ne : ‖w₂‖ ≠ 0 := ne_of_gt hw₂_pos
    have hu_eq : ‖w₁‖⁻¹ • w₁ = ‖w₂‖⁻¹ • w₂ := by
      calc ‖w₁‖⁻¹ • w₁
          = ((α * ‖w₁‖)⁻¹ * α) • w₁ := by
              congr 1; field_simp
        _ = (α * ‖w₁‖)⁻¹ • (α • w₁) := by rw [mul_smul]
        _ = (β * ‖w₂‖)⁻¹ • (β • w₂) := by rw [hαβ_norm, hαβ_vec]
        _ = ((β * ‖w₂‖)⁻¹ * β) • w₂ := by rw [← mul_smul]
        _ = ‖w₂‖⁻¹ • w₂ := by
              congr 1; field_simp
    exact hu_ne hu_eq

  
  have hSegCompact : ∀ a b : R3, IsCompact (segment ℝ a b) := by
    intro a b
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  have hDisjClear : ∀ (a b c d : R3),
      Disjoint (segment ℝ a b) (segment ℝ c d) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ c d, δ ≤ ‖x - y‖ := by
    intro a b c d hDisj
    let K : Set (R3 × R3) := (segment ℝ a b) ×ˢ (segment ℝ c d)
    have hK_comp : IsCompact K := (hSegCompact a b).prod (hSegCompact c d)
    have hK_ne : K.Nonempty := ⟨(a, c), left_mem_segment ℝ a b, left_mem_segment ℝ c d⟩
    have hg_cont : ContinuousOn (fun p : R3 × R3 => ‖p.1 - p.2‖) K :=
      (continuous_fst.sub continuous_snd).norm.continuousOn
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hMin⟩ := hK_comp.exists_isMinOn hK_ne hg_cont
    have hne : x₀ ≠ y₀ := by
      rintro rfl
      exact Set.disjoint_left.mp hDisj hx₀ hy₀
    refine ⟨‖x₀ - y₀‖, norm_sub_pos_iff.mpr hne, ?_⟩
    intro x hx y hy
    exact isMinOn_iff.mp hMin (x, y) ⟨hx, hy⟩

  have hSegPerturb : ∀ (a b c d a' b' c' d' : R3) (δ ρ : ℝ),
      (∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ c d, δ ≤ ‖x - y‖) →
      ‖a' - a‖ < ρ → ‖b' - b‖ < ρ → ‖c' - c‖ < ρ → ‖d' - d‖ < ρ →
      ∀ x' ∈ segment ℝ a' b', ∀ y' ∈ segment ℝ c' d', δ - 2 * ρ ≤ ‖x' - y'‖ := by
    intro a b c d a' b' c' d' δ ρ hClear ha' hb' hc' hd' x' hx' y' hy'
    rw [segment_eq_image] at hx' hy'
    rcases hx' with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    rcases hy' with ⟨β, ⟨hβ0, hβ1⟩, rfl⟩
    have h1α0 : 0 ≤ 1 - α := by linarith
    have h1β0 : 0 ≤ 1 - β := by linarith
    let x : R3 := (1 - α) • a + α • b
    let y : R3 := (1 - β) • c + β • d
    have hx : x ∈ segment ℝ a b := by
      rw [segment_eq_image]
      exact ⟨α, ⟨hα0, hα1⟩, rfl⟩
    have hy : y ∈ segment ℝ c d := by
      rw [segment_eq_image]
      exact ⟨β, ⟨hβ0, hβ1⟩, rfl⟩
    have hxx' : ‖((1 - α) • a' + α • b') - x‖ < ρ := by
      let M₁ : ℝ := max ‖a' - a‖ ‖b' - b‖
      have hM₁ : M₁ < ρ := max_lt ha' hb'
      have hdiff : ((1 - α) • a' + α • b') - x = (1 - α) • (a' - a) + α • (b' - b) := by
        dsimp only [x]; rw [smul_sub, smul_sub]; abel
      have hle : ‖((1 - α) • a' + α • b') - x‖ ≤ M₁ := by
        calc ‖((1 - α) • a' + α • b') - x‖
            = ‖(1 - α) • (a' - a) + α • (b' - b)‖ := by rw [hdiff]
          _ ≤ ‖(1 - α) • (a' - a)‖ + ‖α • (b' - b)‖ := norm_add_le _ _
          _ = (1 - α) * ‖a' - a‖ + α * ‖b' - b‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1α0, Real.norm_of_nonneg hα0]
          _ ≤ (1 - α) * M₁ + α * M₁ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1α0)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hα0)
          _ = M₁ := by ring
      exact lt_of_le_of_lt hle hM₁
    have hyy' : ‖((1 - β) • c' + β • d') - y‖ < ρ := by
      let M₂ : ℝ := max ‖c' - c‖ ‖d' - d‖
      have hM₂ : M₂ < ρ := max_lt hc' hd'
      have hdiff : ((1 - β) • c' + β • d') - y = (1 - β) • (c' - c) + β • (d' - d) := by
        dsimp only [y]; rw [smul_sub, smul_sub]; abel
      have hle : ‖((1 - β) • c' + β • d') - y‖ ≤ M₂ := by
        calc ‖((1 - β) • c' + β • d') - y‖
            = ‖(1 - β) • (c' - c) + β • (d' - d)‖ := by rw [hdiff]
          _ ≤ ‖(1 - β) • (c' - c)‖ + ‖β • (d' - d)‖ := norm_add_le _ _
          _ = (1 - β) * ‖c' - c‖ + β * ‖d' - d‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1β0, Real.norm_of_nonneg hβ0]
          _ ≤ (1 - β) * M₂ + β * M₂ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1β0)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ0)
          _ = M₂ := by ring
      exact lt_of_le_of_lt hle hM₂
    have hxy_ge : δ ≤ ‖x - y‖ := hClear x hx y hy
    let x' : R3 := (1 - α) • a' + α • b'
    let y' : R3 := (1 - β) • c' + β • d'
    have htri : ‖x - y‖ ≤ ‖x' - x‖ + ‖x' - y'‖ + ‖y' - y‖ := by
      have h1 : ‖x - y‖ ≤ ‖x - x'‖ + ‖(x' - y') + (y' - y)‖ := by
        calc ‖x - y‖ = ‖(x - x') + ((x' - y') + (y' - y))‖ := by abel_nf
          _ ≤ ‖x - x'‖ + ‖(x' - y') + (y' - y)‖ := norm_add_le _ _
      have h2 : ‖(x' - y') + (y' - y)‖ ≤ ‖x' - y'‖ + ‖y' - y‖ := norm_add_le _ _
      have h3 : ‖x - x'‖ = ‖x' - x‖ := norm_sub_rev x x'
      linarith
    linarith

  constructor
  · 
    intro U hU
    set n := U.length
    obtain ⟨hn3, hU_S1, hU_S2, hU_S3⟩ := (hSimpIff U).mp hU
    have hn_pos : 0 < n := by omega
    have hUniv1 : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    have hUniv2 : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(⟨0, hn_pos⟩, ⟨0, hn_pos⟩), Finset.mem_univ _⟩
    let edgeLen : Fin n → ℝ := fun i =>
      ‖U[i.val]'i.isLt - U[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)‖
    obtain ⟨i_L, _, hi_L_min⟩ := Finset.exists_min_image Finset.univ edgeLen hUniv1
    let L_min : ℝ := edgeLen i_L
    have hL_pos : 0 < L_min := norm_sub_pos_iff.mpr (hU_S1 i_L)
    have hL_le : ∀ i : Fin n, L_min ≤ edgeLen i := fun i => hi_L_min i (Finset.mem_univ i)

    let cornerGap : Fin n → ℝ := fun i =>
      let a := U[i.val]'i.isLt
      let b := U[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)
      let c := U[(i.val + 2) % n]'(Nat.mod_lt _ hn_pos)
      ‖‖a - b‖⁻¹ • (a - b) - ‖c - b‖⁻¹ • (c - b)‖
    obtain ⟨i_θ, _, hi_θ_min⟩ := Finset.exists_min_image Finset.univ cornerGap hUniv1
    let θ_min : ℝ := cornerGap i_θ
    have hθ_each : ∀ i : Fin n, 0 < cornerGap i := by
      intro i
      let i1 : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩
      have hc_eq : U[(i.val + 2) % n]'(Nat.mod_lt _ hn_pos) =
          U[(i1.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        apply hGetEq
        dsimp only [i1]
        rw [Nat.mod_add_mod]
      have hbc : U[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos) ≠
          U[(i.val + 2) % n]'(Nat.mod_lt _ hn_pos) := by
        rw [hc_eq]
        exact hU_S1 i1
      exact hRayPos _ _ _ (hU_S1 i) hbc (hU_S2 i)
    have hθ_pos : 0 < θ_min := hθ_each i_θ
    have hθ_le : ∀ i : Fin n, θ_min ≤ cornerGap i := fun i => hi_θ_min i (Finset.mem_univ i)

    let isNonAdj : Fin n × Fin n → Prop := fun p =>
      p.1.val ≠ p.2.val ∧ (p.1.val + 1) % n ≠ p.2.val ∧ (p.2.val + 1) % n ≠ p.1.val
    let pairDist : Fin n × Fin n → ℝ := fun p =>
      if hp : isNonAdj p then
        Classical.choose (hDisjClear
          (U[p.1.val]'p.1.isLt) (U[(p.1.val + 1) % n]'(Nat.mod_lt _ hn_pos))
          (U[p.2.val]'p.2.isLt) (U[(p.2.val + 1) % n]'(Nat.mod_lt _ hn_pos))
          (hU_S3 p.1 p.2 hp.1 hp.2.1 hp.2.2))
      else 1
    obtain ⟨p_δ, _, hp_δ_min⟩ := Finset.exists_min_image Finset.univ pairDist hUniv2
    let δ₀ : ℝ := pairDist p_δ
    have hδ₀_pos : 0 < δ₀ := by
      dsimp only [δ₀, pairDist]
      split_ifs with hp
      · exact (Classical.choose_spec (hDisjClear _ _ _ _ (hU_S3 p_δ.1 p_δ.2 hp.1 hp.2.1 hp.2.2))).1
      · norm_num
    have hδ₀_clear : ∀ p : Fin n × Fin n, isNonAdj p →
        ∀ x ∈ segment ℝ (U[p.1.val]'p.1.isLt) (U[(p.1.val + 1) % n]'(Nat.mod_lt _ hn_pos)),
        ∀ y ∈ segment ℝ (U[p.2.val]'p.2.isLt) (U[(p.2.val + 1) % n]'(Nat.mod_lt _ hn_pos)),
          δ₀ ≤ ‖x - y‖ := by
      intro p hp x hx y hy
      have hmin : δ₀ ≤ pairDist p := hp_δ_min p (Finset.mem_univ p)
      have hspec : pairDist p ≤ ‖x - y‖ := by
        simp only [pairDist, hp, ↓reduceDIte]
        exact (Classical.choose_spec
          (hDisjClear _ _ _ _ (hU_S3 p.1 p.2 hp.1 hp.2.1 hp.2.2))).2 x hx y hy
      exact le_trans hmin hspec

    let ρ : ℝ := min (min ((1 / 4) * L_min) ((1 / 10) * (L_min * θ_min))) ((1 / 6) * δ₀)
    let δ_clear : ℝ := (2 / 3) * δ₀
    have hρ_pos : 0 < ρ := by
      refine lt_min (lt_min ?_ ?_) ?_
      · linarith
      · positivity
      · linarith
    have hρ_L : 4 * ρ ≤ L_min := by
      have h : ρ ≤ (1 / 4) * L_min := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hρ_Lθ : 10 * ρ ≤ L_min * θ_min := by
      have h : ρ ≤ (1 / 10) * (L_min * θ_min) := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hρ_δ₀ : ρ ≤ (1 / 6) * δ₀ := min_le_right _ _
    have h2ρ_lt : 2 * ρ < δ_clear := by
      dsimp only [δ_clear]
      linarith
    have hδ_le_sub : δ_clear ≤ δ₀ - 2 * ρ := by
      dsimp only [δ_clear]
      linarith

    refine ⟨ρ, δ_clear, hρ_pos, h2ρ_lt, ?_⟩
    intro Z hLen hDist
    have hZ_clear : ∀ i j : ℕ, ∀ hi : i < Z.length, ∀ hj : j < Z.length,
        ∀ hi1 : (i + 1) % Z.length < Z.length,
        ∀ hj1 : (j + 1) % Z.length < Z.length,
        i ≠ j → (i + 1) % Z.length ≠ j → (j + 1) % Z.length ≠ i →
        ∀ x ∈ segment ℝ (Z[i]'hi) (Z[(i + 1) % Z.length]'hi1),
        ∀ y ∈ segment ℝ (Z[j]'hj) (Z[(j + 1) % Z.length]'hj1),
          δ_clear ≤ ‖x - y‖ := by
      intro i j hi hj hi1 hj1 hij hi1j hj1i x hx y hy
      have hiU : i < n := by omega
      have hjU : j < n := by omega
      let p : Fin n × Fin n := (⟨i, hiU⟩, ⟨j, hjU⟩)
      have hp_na : isNonAdj p := by
        refine ⟨hij, ?_, ?_⟩
        · simpa only [p, hLen] using hi1j
        · simpa only [p, hLen] using hj1i
      have hi1_eq : Z[(i + 1) % Z.length]'hi1 =
          Z[(i + 1) % n]'(by rw [hLen]; exact Nat.mod_lt _ hn_pos) := by
        apply hGetEq; rw [hLen]
      have hj1_eq : Z[(j + 1) % Z.length]'hj1 =
          Z[(j + 1) % n]'(by rw [hLen]; exact Nat.mod_lt _ hn_pos) := by
        apply hGetEq; rw [hLen]
      rw [hi1_eq] at hx
      rw [hj1_eq] at hy
      have hsub_le := hSegPerturb
        (U[i]'hiU) (U[(i + 1) % n]'(Nat.mod_lt _ hn_pos))
        (U[j]'hjU) (U[(j + 1) % n]'(Nat.mod_lt _ hn_pos))
        (Z[i]'hi) (Z[(i + 1) % n]'(by rw [hLen]; exact Nat.mod_lt _ hn_pos))
        (Z[j]'hj) (Z[(j + 1) % n]'(by rw [hLen]; exact Nat.mod_lt _ hn_pos))
        δ₀ ρ
        (hδ₀_clear p hp_na)
        (hDist i hi hiU)
        (hDist ((i + 1) % n) (by rw [hLen]; exact Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos))
        (hDist j hj hjU)
        (hDist ((j + 1) % n) (by rw [hLen]; exact Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos))
        x hx y hy
      linarith

    refine ⟨(hSimpIff Z).mpr ⟨by omega, ?_, ?_, ?_⟩, hZ_clear⟩
    · intro k
      have hkU : k.val < n := by omega
      have hk1U : (k.val + 1) % n < n := Nat.mod_lt _ hn_pos
      have hk2U : (k.val + 2) % n < n := Nat.mod_lt _ hn_pos
      have hk1Z : (k.val + 1) % n < Z.length := by omega
      have hk2Z : (k.val + 2) % n < Z.length := by omega
      let ku : Fin n := ⟨k.val, hkU⟩
      let ku1 : Fin n := ⟨(k.val + 1) % n, hk1U⟩
      have hcU_eq : U[(k.val + 2) % n]'hk2U =
          U[(ku1.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        apply hGetEq; dsimp only [ku1]; rw [Nat.mod_add_mod]
      have hL_cb : L_min ≤ ‖U[(k.val + 2) % n]'hk2U - U[(k.val + 1) % n]'hk1U‖ := by
        rw [hcU_eq, norm_sub_rev]
        exact hL_le ku1
      have hk1_eq : Z[(k.val + 1) % Z.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Z[(k.val + 1) % n]'hk1Z :=
        hGetEq Z _ _ _ _ (congrArg ((k.val + 1) % ·) hLen)
      rw [hk1_eq]
      exact (hRayPerturb
        (U[k.val]'hkU) (U[(k.val + 1) % n]'hk1U) (U[(k.val + 2) % n]'hk2U)
        (Z[k.val]'k.isLt) (Z[(k.val + 1) % n]'hk1Z) (Z[(k.val + 2) % n]'hk2Z)
        L_min θ_min ρ hL_pos hθ_pos (hL_le ku) hL_cb (hθ_le ku) hρ_L hρ_Lθ
        (hDist k.val k.isLt hkU)
        (hDist ((k.val + 1) % n) hk1Z hk1U)
        (hDist ((k.val + 2) % n) hk2Z hk2U)).1
    · intro k
      have hkU : k.val < n := by omega
      have hk1U : (k.val + 1) % n < n := Nat.mod_lt _ hn_pos
      have hk2U : (k.val + 2) % n < n := Nat.mod_lt _ hn_pos
      have hk1Z : (k.val + 1) % n < Z.length := by omega
      have hk2Z : (k.val + 2) % n < Z.length := by omega
      let ku : Fin n := ⟨k.val, hkU⟩
      let ku1 : Fin n := ⟨(k.val + 1) % n, hk1U⟩
      have hcU_eq : U[(k.val + 2) % n]'hk2U =
          U[(ku1.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        apply hGetEq; dsimp only [ku1]; rw [Nat.mod_add_mod]
      have hL_cb : L_min ≤ ‖U[(k.val + 2) % n]'hk2U - U[(k.val + 1) % n]'hk1U‖ := by
        rw [hcU_eq, norm_sub_rev]
        exact hL_le ku1
      have hk1_eq : Z[(k.val + 1) % Z.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Z[(k.val + 1) % n]'hk1Z :=
        hGetEq Z _ _ _ _ (congrArg ((k.val + 1) % ·) hLen)
      have hk2_eq : Z[(k.val + 2) % Z.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Z[(k.val + 2) % n]'hk2Z :=
        hGetEq Z _ _ _ _ (congrArg ((k.val + 2) % ·) hLen)
      rw [hk1_eq, hk2_eq]
      exact (hRayPerturb
        (U[k.val]'hkU) (U[(k.val + 1) % n]'hk1U) (U[(k.val + 2) % n]'hk2U)
        (Z[k.val]'k.isLt) (Z[(k.val + 1) % n]'hk1Z) (Z[(k.val + 2) % n]'hk2Z)
        L_min θ_min ρ hL_pos hθ_pos (hL_le ku) hL_cb (hθ_le ku) hρ_L hρ_Lθ
        (hDist k.val k.isLt hkU)
        (hDist ((k.val + 1) % n) hk1Z hk1U)
        (hDist ((k.val + 2) % n) hk2Z hk2U)).2
    · intro i j hij hi1j hj1i
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hge := hZ_clear i.val j.val i.isLt j.isLt
        (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        hij hi1j hj1i x hx1 x hx2
      rw [sub_self, norm_zero] at hge
      linarith

  · 
    have hMkCoord : ∀ x y z : ℝ,
        (BraidClosure.mkR3 x y z) 0 = x ∧
        (BraidClosure.mkR3 x y z) 1 = y ∧
        (BraidClosure.mkR3 x y z) 2 = z := by
      intro x y z
      simp [BraidClosure.mkR3]
    have hMkInner : ∀ (x y z : ℝ) (u : R3),
        inner ℝ (BraidClosure.mkR3 x y z) u = u 0 * x + u 1 * y + u 2 * z := by
      intro x y z u
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
    have hNormal : ∀ u v : R3, ∃ n : R3, n ≠ 0 ∧ inner ℝ n u = 0 ∧ inner ℝ n v = 0 := by
      intro u v
      let w : R3 := BraidClosure.mkR3
        (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)
      by_cases hw : w = 0
      · have hw0 : u 1 * v 2 - u 2 * v 1 = 0 := by
          have h := congrArg (fun p : R3 => p 0) hw
          simpa only [w, (hMkCoord _ _ _).1, PiLp.zero_apply] using h
        have hw1 : u 2 * v 0 - u 0 * v 2 = 0 := by
          have h := congrArg (fun p : R3 => p 1) hw
          simpa only [w, (hMkCoord _ _ _).2.1, PiLp.zero_apply] using h
        have hw2 : u 0 * v 1 - u 1 * v 0 = 0 := by
          have h := congrArg (fun p : R3 => p 2) hw
          simpa only [w, (hMkCoord _ _ _).2.2, PiLp.zero_apply] using h
        by_cases hu0 : u 0 = 0
        · by_cases hu1 : u 1 = 0
          · by_cases hu2 : u 2 = 0
            · by_cases hv0 : v 0 = 0
              · by_cases hv1 : v 1 = 0
                · refine ⟨BraidClosure.mkR3 1 0 0, ?_, ?_, ?_⟩
                  · intro h0
                    have hc0 : (1 : ℝ) = 0 := by
                      have h := congrArg (fun p : R3 => p 0) h0
                      simpa only [(hMkCoord _ _ _).1, PiLp.zero_apply] using h
                    norm_num at hc0
                  · rw [hMkInner, hu0, hu1, hu2]; ring
                  · rw [hMkInner, hv0]; ring
                · refine ⟨BraidClosure.mkR3 (-v 1) (v 0) 0, ?_, ?_, ?_⟩
                  · intro h0
                    have hc0 : -v 1 = 0 := by
                      have h := congrArg (fun p : R3 => p 0) h0
                      simpa only [(hMkCoord _ _ _).1, PiLp.zero_apply] using h
                    exact hv1 (neg_eq_zero.mp hc0)
                  · rw [hMkInner, hu0, hu1, hu2]; ring
                  · rw [hMkInner]; ring
              · refine ⟨BraidClosure.mkR3 (-v 1) (v 0) 0, ?_, ?_, ?_⟩
                · intro h0
                  have hc1 : v 0 = 0 := by
                    have h := congrArg (fun p : R3 => p 1) h0
                    simpa only [(hMkCoord _ _ _).2.1, PiLp.zero_apply] using h
                  exact hv0 hc1
                · rw [hMkInner, hu0, hu1, hu2]; ring
                · rw [hMkInner]; ring
            · refine ⟨BraidClosure.mkR3 (u 2) 0 (-u 0), ?_, ?_, ?_⟩
              · intro h0
                have hc0 : u 2 = 0 := by
                  have h := congrArg (fun p : R3 => p 0) h0
                  simpa only [(hMkCoord _ _ _).1, PiLp.zero_apply] using h
                exact hu2 hc0
              · rw [hMkInner]; ring
              · rw [hMkInner]; linarith
          · refine ⟨BraidClosure.mkR3 (-u 1) (u 0) 0, ?_, ?_, ?_⟩
            · intro h0
              have hc0 : -u 1 = 0 := by
                have h := congrArg (fun p : R3 => p 0) h0
                simpa only [(hMkCoord _ _ _).1, PiLp.zero_apply] using h
              exact hu1 (neg_eq_zero.mp hc0)
            · rw [hMkInner]; ring
            · rw [hMkInner]; linarith
        · refine ⟨BraidClosure.mkR3 (-u 1) (u 0) 0, ?_, ?_, ?_⟩
          · intro h0
            have hc1 : u 0 = 0 := by
              have h := congrArg (fun p : R3 => p 1) h0
              simpa only [(hMkCoord _ _ _).2.1, PiLp.zero_apply] using h
            exact hu0 hc1
          · rw [hMkInner]; ring
          · rw [hMkInner]; linarith
      · refine ⟨w, hw, ?_, ?_⟩
        · dsimp only [w]; rw [hMkInner]; ring
        · dsimp only [w]; rw [hMkInner]; ring

    have hSpanHyperplane : ∀ (a b d : R3),
        ∃ n : R3, n ≠ 0 ∧
          ∀ p ∈ affineSpan ℝ ({a, b, d} : Set R3), inner ℝ n (p - a) = 0 := by
      intro a b d
      obtain ⟨n, hn_ne, hnb, hnd⟩ := hNormal (b - a) (d - a)
      refine ⟨n, hn_ne, ?_⟩
      intro p hp
      have hS : ∀ x ∈ ({a, b, d} : Set R3), inner ℝ n (x - a) = 0 := by
        rintro x (rfl | rfl | rfl)
        · simp
        · exact hnb
        · exact hnd
      let K : Submodule ℝ R3 := LinearMap.ker (innerₛₗ ℝ n)
      have hSpanLe : vectorSpan ℝ ({a, b, d} : Set R3) ≤ K := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro z hz
        rcases Set.mem_vsub.mp hz with ⟨x, hx, y, hy, rfl⟩
        change inner ℝ n (x - y) = 0
        rw [show x - y = (x - a) - (y - a) by abel, inner_sub_right, hS x hx, hS y hy, sub_self]
      have ha : a ∈ affineSpan ℝ ({a, b, d} : Set R3) := subset_affineSpan ℝ _ (by simp)
      have hpv : p -ᵥ a ∈ vectorSpan ℝ ({a, b, d} : Set R3) :=
        vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hp ha
      exact hSpanLe hpv

    have hInd : ∀ (triples : List (R3 × R3 × R3)) (c : R3) (r : ℝ), 0 < r →
        ∃ p ∈ Metric.ball c r,
          ∀ t ∈ triples, p ∉ affineSpan ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro triples
      induction triples with
      | nil =>
        intro c r hr
        exact ⟨c, Metric.mem_ball_self hr, by simp⟩
      | cons t ts ih =>
        intro c r hr
        rcases t with ⟨a, b, d⟩
        obtain ⟨n, hn_ne, hSpan⟩ := hSpanHyperplane a b d
        have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
        have hn_norm_ne : ‖n‖ ≠ 0 := ne_of_gt hn_pos
        let c' : R3 := if inner ℝ n (c - a) = 0 then c + (r / (4 * ‖n‖)) • n else c
        have hc'_dist : ‖c' - c‖ < r / 2 := by
          dsimp only [c']
          split_ifs with h0
          · rw [add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (div_nonneg (le_of_lt hr) (by positivity))]
            have h1 : (r / (4 * ‖n‖)) * ‖n‖ = r / 4 := by field_simp
            linarith
          · rw [sub_self, norm_zero]; linarith
        have hc'_inner_ne : inner ℝ n (c' - a) ≠ 0 := by
          dsimp only [c']
          split_ifs with h0
          · rw [show c + (r / (4 * ‖n‖)) • n - a = (c - a) + (r / (4 * ‖n‖)) • n by abel,
              inner_add_right, h0, zero_add, inner_smul_right, real_inner_self_eq_norm_sq]
            have hpos : 0 < (r / (4 * ‖n‖)) * ‖n‖ ^ 2 := by positivity
            exact ne_of_gt hpos
          · exact h0
        let M : ℝ := |inner ℝ n (c' - a)|
        have hM_pos : 0 < M := abs_pos.mpr hc'_inner_ne
        let r' : ℝ := min (r / 2) (M / (2 * ‖n‖))
        have hr'_pos : 0 < r' := lt_min (by linarith) (div_pos hM_pos (by positivity))
        obtain ⟨p, hp_ball', hp_ts⟩ := ih c' r' hr'_pos
        have hp_c' : ‖p - c'‖ < r' := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hp_ball'
        have hp_ball : p ∈ Metric.ball c r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have htri : ‖p - c‖ ≤ ‖p - c'‖ + ‖c' - c‖ := by
            calc ‖p - c‖ = ‖(p - c') + (c' - c)‖ := by abel_nf
              _ ≤ ‖p - c'‖ + ‖c' - c‖ := norm_add_le _ _
          have hr'_le : r' ≤ r / 2 := min_le_left _ _
          linarith
        refine ⟨p, hp_ball, ?_⟩
        intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | hmem
        · intro hp_span
          have hp0 : inner ℝ n (p - a) = 0 := hSpan p hp_span
          have hca_eq : inner ℝ n (c' - a) = -inner ℝ n (p - c') := by
            calc inner ℝ n (c' - a)
                = inner ℝ n ((p - a) - (p - c')) := by congr 1; abel
              _ = inner ℝ n (p - a) - inner ℝ n (p - c') := inner_sub_right _ _ _
              _ = -inner ℝ n (p - c') := by rw [hp0, zero_sub]
          have hM_le : M ≤ ‖n‖ * ‖p - c'‖ := by
            dsimp only [M]
            rw [hca_eq, abs_neg]
            exact abs_real_inner_le_norm n (p - c')
          have hr'_M : r' ≤ M / (2 * ‖n‖) := min_le_right _ _
          have hstrict : ‖n‖ * ‖p - c'‖ < M / 2 := by
            calc ‖n‖ * ‖p - c'‖
                < ‖n‖ * r' := mul_lt_mul_of_pos_left hp_c' hn_pos
              _ ≤ ‖n‖ * (M / (2 * ‖n‖)) := mul_le_mul_of_nonneg_left hr'_M (le_of_lt hn_pos)
              _ = M / 2 := by field_simp
          linarith
        · exact hp_ts t' hmem
    intro c r hr triples
    exact hInd triples c r hr


theorem exists_continuous_pos_det_affine_path (A : R3 →ᵃ[ℝ] R3) (hDet : 0 < LinearMap.det A.linear) :
    ∃ G : ℝ → (R3 →ᵃ[ℝ] R3),
      G 0 = AffineMap.id ℝ R3 ∧
      G 1 = A ∧
      (∀ v : R3, Continuous (fun t : ℝ => G t v)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (G t)) :=
by
  let MatPath (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
    ∃ Γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      Γ 0 = 1 ∧
      Γ 1 = M ∧
      (∀ i j : Fin 3, Continuous (fun t : ℝ => Γ t i j)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (Γ t).det)
  have hMatOne : MatPath 1 := by
    refine ⟨fun _ => 1, rfl, rfl, fun _ _ => continuous_const, fun _ _ => ?_⟩
    rw [Matrix.det_one]
    exact zero_lt_one
  have hMatMul : ∀ {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ},
      MatPath M₁ → MatPath M₂ → MatPath (M₁ * M₂) := by
    rintro M₁ M₂ ⟨Γ₁, h0₁, h1₁, hC₁, hD₁⟩ ⟨Γ₂, h0₂, h1₂, hC₂, hD₂⟩
    refine ⟨fun t => Γ₁ t * Γ₂ t, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [h0₁, h0₂, mul_one]
    · dsimp only
      rw [h1₁, h1₂]
    · intro i j
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ (fun k _ => (hC₁ i k).mul (hC₂ k j))
    · intro t ht
      dsimp only
      rw [Matrix.det_mul]
      exact mul_pos (hD₁ t ht) (hD₂ t ht)
  have hMatProd : ∀ (L : List (Matrix (Fin 3) (Fin 3) ℝ)),
      (∀ M ∈ L, MatPath M) → MatPath L.prod := by
    intro L
    induction L with
    | nil =>
      intro _
      rw [List.prod_nil]
      exact hMatOne
    | cons M ms ih =>
      intro hL
      rw [List.prod_cons]
      exact hMatMul (hL M (by simp)) (ih (fun N hN => hL N (by simp [hN])))
  have hTransvec : ∀ (i₀ j₀ : Fin 3), i₀ ≠ j₀ → ∀ (c : ℝ),
      MatPath (Matrix.transvection i₀ j₀ c) := by
    intro i₀ j₀ hij c
    refine ⟨fun t => Matrix.transvection i₀ j₀ (t * c), ?_, ?_, ?_, ?_⟩
    · simp only [zero_mul, Matrix.transvection_zero]
    · simp only [one_mul]
    · intro a b
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases h : i₀ = a ∧ j₀ = b
      · simp only [h]
        exact continuous_const.add (continuous_id.mul continuous_const)
      · simp only [h, ↓reduceIte, add_zero]
        exact continuous_const
    · intro t _
      rw [Matrix.det_transvection_of_ne i₀ j₀ hij (t * c)]
      exact zero_lt_one
  have hTransvecStruct : ∀ (τ : Matrix.TransvectionStruct (Fin 3) ℝ),
      MatPath τ.toMatrix := by
    rintro ⟨i₀, j₀, hij, c⟩
    rw [Matrix.TransvectionStruct.toMatrix_mk]
    exact hTransvec i₀ j₀ hij c
  have hPosDiag : ∀ (D : Fin 3 → ℝ), (∀ i : Fin 3, 0 < D i) →
      MatPath (Matrix.diagonal D) := by
    intro D hD
    refine ⟨fun t => Matrix.diagonal (fun i => (1 - t) + t * D i), ?_, ?_, ?_, ?_⟩
    · dsimp only
      have h0 : (fun i : Fin 3 => (1 - (0 : ℝ)) + (0 : ℝ) * D i) = fun _ => 1 := by
        ext i
        simp
      rw [h0, Matrix.diagonal_one]
    · dsimp only
      congr 1
      ext i
      ring
    · intro a b
      simp only [Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        exact (continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)
      · simp only [hab, ↓reduceIte]
        exact continuous_const
    · intro t ht
      rcases ht with ⟨ht0, ht1⟩
      rw [Matrix.det_diagonal]
      apply Finset.prod_pos
      intro i _
      have hDi : 0 < D i := hD i
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · have hmul : 0 ≤ t * D i := mul_nonneg ht0 (le_of_lt hDi)
        linarith
      · linarith
  let negPair (i₀ j₀ : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal (fun k => if k = i₀ ∨ k = j₀ then (-1 : ℝ) else 1)
  have hNegPair : ∀ (i₀ j₀ : Fin 3), i₀ ≠ j₀ → MatPath (negPair i₀ j₀) := by
    intro i₀ j₀ hij
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.transvection i₀ j₀ (-1) *
        Matrix.transvection j₀ i₀ 1 *
        Matrix.transvection i₀ j₀ (-1)
    have hS : MatPath S :=
      hMatMul (hMatMul (hTransvec i₀ j₀ hij (-1)) (hTransvec j₀ i₀ hij.symm 1))
        (hTransvec i₀ j₀ hij (-1))
    have hEq : negPair i₀ j₀ = S * S := by
      fin_cases i₀ <;> fin_cases j₀
      all_goals
        try exact absurd rfl hij
      all_goals
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [negPair, S, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three,
            Matrix.single_apply, Matrix.one_apply]
    rw [hEq]
    exact hMatMul hS hS
  have hTransvecListDet : ∀ (T : List (Matrix.TransvectionStruct (Fin 3) ℝ)),
      ((T.map Matrix.TransvectionStruct.toMatrix).prod).det = 1 := by
    intro T
    induction T with
    | nil =>
      simp
    | cons τ ts ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.det_mul,
        Matrix.TransvectionStruct.det, one_mul, ih]
  have hMatPosDet : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), 0 < M.det → MatPath M := by
    intro M hM
    obtain ⟨L, L', D, hFact⟩ :=
      Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
    have hDetD : 0 < D 0 * D 1 * D 2 := by
      have h1 : M.det = D 0 * D 1 * D 2 := by
        rw [hFact, Matrix.det_mul, Matrix.det_mul, hTransvecListDet L, hTransvecListDet L',
          one_mul, mul_one, Matrix.det_diagonal, Fin.prod_univ_three]
      linarith
    have hD0_ne : D 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at hDetD
      exact lt_irrefl 0 hDetD
    have hD1_ne : D 1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hDetD
      exact lt_irrefl 0 hDetD
    have hD2_ne : D 2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDetD
      exact lt_irrefl 0 hDetD
    let D_abs : Fin 3 → ℝ := fun k => |D k|
    have hPathAbs : MatPath (Matrix.diagonal D_abs) := by
      apply hPosDiag
      intro k
      fin_cases k
      · exact abs_pos.mpr hD0_ne
      · exact abs_pos.mpr hD1_ne
      · exact abs_pos.mpr hD2_ne
    have hDiagD : MatPath (Matrix.diagonal D) := by
      rcases lt_or_gt_of_ne hD0_ne with h0 | h0 <;>
      rcases lt_or_gt_of_ne hD1_ne with h1 | h1 <;>
      rcases lt_or_gt_of_ne hD2_ne with h2 | h2
      · exfalso
        have h01 : 0 < D 0 * D 1 := mul_pos_of_neg_of_neg h0 h1
        have h012 : D 0 * D 1 * D 2 < 0 := mul_neg_of_pos_of_neg h01 h2
        linarith
      · have hEqD : Matrix.diagonal D = negPair 0 1 * Matrix.diagonal D_abs := by
          dsimp only [negPair, D_abs]
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext k
          fin_cases k
          · simp [abs_of_neg h0]
          · simp [abs_of_neg h1]
          · simp [abs_of_pos h2]
        rw [hEqD]
        exact hMatMul (hNegPair 0 1 (by decide)) hPathAbs
      · have hEqD : Matrix.diagonal D = negPair 0 2 * Matrix.diagonal D_abs := by
          dsimp only [negPair, D_abs]
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext k
          fin_cases k
          · simp [abs_of_neg h0]
          · simp [abs_of_pos h1]
          · simp [abs_of_neg h2]
        rw [hEqD]
        exact hMatMul (hNegPair 0 2 (by decide)) hPathAbs
      · exfalso
        have h01 : D 0 * D 1 < 0 := mul_neg_of_neg_of_pos h0 h1
        have h012 : D 0 * D 1 * D 2 < 0 := mul_neg_of_neg_of_pos h01 h2
        linarith
      · have hEqD : Matrix.diagonal D = negPair 1 2 * Matrix.diagonal D_abs := by
          dsimp only [negPair, D_abs]
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext k
          fin_cases k
          · simp [abs_of_pos h0]
          · simp [abs_of_neg h1]
          · simp [abs_of_neg h2]
        rw [hEqD]
        exact hMatMul (hNegPair 1 2 (by decide)) hPathAbs
      · exfalso
        have h01 : D 0 * D 1 < 0 := mul_neg_of_pos_of_neg h0 h1
        have h012 : D 0 * D 1 * D 2 < 0 := mul_neg_of_neg_of_pos h01 h2
        linarith
      · exfalso
        have h01 : 0 < D 0 * D 1 := mul_pos h0 h1
        have h012 : D 0 * D 1 * D 2 < 0 := mul_neg_of_pos_of_neg h01 h2
        linarith
      · apply hPosDiag
        intro k
        fin_cases k
        · exact h0
        · exact h1
        · exact h2
    have hPathL : MatPath (L.map Matrix.TransvectionStruct.toMatrix).prod := by
      apply hMatProd
      intro N hN
      rcases List.mem_map.mp hN with ⟨τ, _, rfl⟩
      exact hTransvecStruct τ
    have hPathL' : MatPath (L'.map Matrix.TransvectionStruct.toMatrix).prod := by
      apply hMatProd
      intro N hN
      rcases List.mem_map.mp hN with ⟨τ, _, rfl⟩
      exact hTransvecStruct τ
    rw [hFact]
    exact hMatMul (hMatMul hPathL hDiagD) hPathL'
  let b : Module.Basis (Fin 3) ℝ R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b A.linear
  have hM_det : 0 < M.det := by
    dsimp only [M]
    rw [LinearMap.det_toMatrix b A.linear]
    exact hDet
  obtain ⟨Γ, hΓ0, hΓ1, hΓC, hΓD⟩ := hMatPosDet M hM_det
  let G : ℝ → (R3 →ᵃ[ℝ] R3) := fun t =>
    (Matrix.toLin b b (Γ t)).toAffineMap + AffineMap.const ℝ R3 (t • A 0)
  have hG_apply : ∀ (t : ℝ) (v : R3), G t v = Matrix.toLin b b (Γ t) v + t • A 0 := by
    intro t v
    dsimp only [G]
    rw [AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.coe_const]
    rfl
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · apply AffineMap.ext
    intro v
    rw [hG_apply, hΓ0, Matrix.toLin_one, LinearMap.id_apply, zero_smul, add_zero,
      AffineMap.id_apply]
  · apply AffineMap.ext
    intro v
    rw [hG_apply, hΓ1]
    dsimp only [M]
    rw [Matrix.toLin_toMatrix b b A.linear, one_smul]
    exact (congr_fun (AffineMap.decomp A) v).symm
  · intro v
    have hEq : (fun t : ℝ => G t v) =
        fun t : ℝ =>
          (∑ i : Fin 3, (∑ j : Fin 3, Γ t i j * b.repr v j) • b i) + t • A 0 := by
      ext t
      rw [hG_apply, Matrix.toLin_apply]
      rfl
    rw [hEq]
    refine (continuous_finsetSum _ (fun i _ => ?_)).add (continuous_id.smul continuous_const)
    exact (continuous_finsetSum _ (fun j _ => (hΓC i j).mul continuous_const)).smul
      continuous_const
  · intro t ht x y hxy
    rw [hG_apply, hG_apply] at hxy
    have hLinEq : Matrix.toLin b b (Γ t) x = Matrix.toLin b b (Γ t) y :=
      add_right_cancel hxy
    have hDetNe : LinearMap.det (Matrix.toLin b b (Γ t)) ≠ 0 := by
      rw [LinearMap.det_toLin b (Γ t)]
      exact ne_of_gt (hΓD t ht)
    have hUnitDet : IsUnit (LinearMap.det (Matrix.toLin b b (Γ t))) :=
      isUnit_iff_ne_zero.mpr hDetNe
    have hUnitLin : IsUnit (Matrix.toLin b b (Γ t)) :=
      (LinearMap.isUnit_iff_isUnit_det (Matrix.toLin b b (Γ t))).mpr hUnitDet
    have hKer : LinearMap.ker (Matrix.toLin b b (Γ t)) = ⊥ :=
      (LinearMap.isUnit_iff_ker_eq_bot (Matrix.toLin b b (Γ t))).mp hUnitLin
    have hInj : Function.Injective (Matrix.toLin b b (Γ t)) :=
      LinearMap.ker_eq_bot.mp hKer
    exact hInj hLinEq


theorem pl_gl3_pos_affine_delta_equiv (P : PLKnot)
    (hSimple : P.IsSimple)
    (A : R3 →ᵃ[ℝ] R3)
    (hDet : 0 < LinearMap.det A.linear) :
    ∃ Q : PLKnot, Q.vertices = P.vertices.map A ∧ Q.IsSimple ∧ PLDeltaEquiv P Q :=
by
  have hGetEq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha hb rfl
    rfl
  have hAffInv := pl_affine_and_cyclic_invariance.1
  have hCycInv := pl_affine_and_cyclic_invariance.2
  have hBallClearAll := simple_poly_ball_clearance_and_gp_point.1
  have hAvoidTriples := simple_poly_ball_clearance_and_gp_point.2
  
  have hLocalPerturb : ∀ (U : List R3), IsSimplePoly U →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (U' : List R3), U'.length = U.length →
        (∀ i : ℕ, ∀ hi' : i < U'.length, ∀ hi : i < U.length,
          ‖U'[i]'hi' - U[i]'hi‖ < ρ) →
        Relation.EqvGen PLDeltaStep U U' := by
    intro U hU
    set n := U.length
    have hn3 : 3 ≤ n := hU.1
    have hn_pos : 0 < n := by omega
    have hMod2n : ∀ x : ℕ, x < 2 * n → x % n = if x < n then x else x - n := by
      intro x hx
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hsub : x - n < n := by omega
        conv_lhs => rw [show x = (x - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    obtain ⟨ρ, δ_clear, hρ_pos, h2ρ_lt, hBallClear⟩ := hBallClearAll U hU
    refine ⟨ρ, hρ_pos, ?_⟩
    intro U' hLen hDist
    let W : ℕ → List R3 := fun k => U'.take k ++ U.drop k
    have hW_len : ∀ k : ℕ, k ≤ n → (W k).length = n := by
      intro k hk
      simp [W, List.length_append, List.length_take, List.length_drop, hLen]
      omega
    have hW_get_lt : ∀ k i : ℕ, k ≤ n → i < k →
        ∀ hiW : i < (W k).length, ∀ hi' : i < U'.length,
        (W k)[i]'hiW = U'[i]'hi' := by
      intro k i hk hik hiW hi'
      have htake_len : (U'.take k).length = k := by
        simp [List.length_take, hLen]
        omega
      have hi_take : i < (U'.take k).length := by omega
      dsimp only [W]
      rw [List.getElem_append_left hi_take, List.getElem_take]
    have hW_get_ge : ∀ k i : ℕ, k ≤ n → k ≤ i →
        ∀ hiW : i < (W k).length, ∀ hi : i < U.length,
        (W k)[i]'hiW = U[i]'hi := by
      intro k i hk hki hiW hi
      have htake_len : (U'.take k).length = k := by
        simp [List.length_take, hLen]
        omega
      have hge_take : (U'.take k).length ≤ i := by omega
      dsimp only [W]
      rw [List.getElem_append_right hge_take, List.getElem_drop]
      apply hGetEq
      omega
    have hW_props : ∀ k : ℕ, k ≤ n →
        IsSimplePoly (W k) ∧
        (∀ i j : ℕ, ∀ hi : i < (W k).length, ∀ hj : j < (W k).length,
          ∀ hi1 : (i + 1) % (W k).length < (W k).length,
          ∀ hj1 : (j + 1) % (W k).length < (W k).length,
          i ≠ j → (i + 1) % (W k).length ≠ j → (j + 1) % (W k).length ≠ i →
          ∀ x ∈ segment ℝ ((W k)[i]'hi) ((W k)[(i + 1) % (W k).length]'hi1),
          ∀ y ∈ segment ℝ ((W k)[j]'hj) ((W k)[(j + 1) % (W k).length]'hj1),
            δ_clear ≤ ‖x - y‖) := by
      intro k hk
      apply hBallClear (W k) (hW_len k hk)
      intro i hiW hiU
      by_cases hik : i < k
      · have hi' : i < U'.length := by omega
        rw [hW_get_lt k i hk hik hiW hi']
        exact hDist i hi' hiU
      · rw [hW_get_ge k i hk (by omega) hiW hiU, sub_self, norm_zero]
        exact hρ_pos
    have hStepChain : ∀ k : ℕ, k ≤ n → Relation.EqvGen PLDeltaStep U (W k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hW0 : W 0 = U := by simp [W]
        rw [hW0]
        exact Relation.EqvGen.refl U
      | succ k ih =>
        intro hk1
        have hk : k ≤ n := by omega
        have hk_lt : k < n := by omega
        have hEqv_prev : Relation.EqvGen PLDeltaStep U (W k) := ih hk
        let r : ℕ := if k = 0 then n - 1 else k - 1
        have hr_lt : r < n := by
          dsimp only [r]
          split_ifs <;> omega
        have hr1_mod : (r + 1) % n = k := by
          rw [hMod2n (r + 1) (by omega)]
          dsimp only [r]
          split_ifs <;> omega
        have hShiftInj : ∀ a b : ℕ, a < n → b < n → (r + a) % n = (r + b) % n → a = b := by
          intro a b ha hb heq
          rw [hMod2n (r + a) (by omega), hMod2n (r + b) (by omega)] at heq
          split_ifs at heq <;> omega
        have hShiftSucc : ∀ i : ℕ, i < n →
            ((r + i) % n + 1) % n = (r + (i + 1) % n) % n := by
          intro i hi
          have hri : (r + i) % n < n := Nat.mod_lt _ hn_pos
          have hi1 : (i + 1) % n < n := Nat.mod_lt _ hn_pos
          rw [hMod2n ((r + i) % n + 1) (by omega), hMod2n (r + (i + 1) % n) (by omega),
            hMod2n (r + i) (by omega), hMod2n (i + 1) (by omega)]
          split_ifs <;> omega
        have hWk_len : (W k).length = n := hW_len k hk
        have hWk1_len : (W (k + 1)).length = n := hW_len (k + 1) hk1
        have hWk_simple : IsSimplePoly (W k) := (hW_props k hk).1
        have hWk1_simple : IsSimplePoly (W (k + 1)) := (hW_props (k + 1) hk1).1
        let Z₁ : List R3 := (W k).drop r ++ (W k).take r
        let Z₂ : List R3 := (W (k + 1)).drop r ++ (W (k + 1)).take r
        obtain ⟨hZ₁_simple, hEqv_Wk_Z₁, hZ₁_idx_imp⟩ :=
          hCycInv (W k) hWk_simple r (by omega)
        obtain ⟨hZ₂_simple, hEqv_Wk1_Z₂, hZ₂_idx_imp⟩ :=
          hCycInv (W (k + 1)) hWk1_simple r (by omega)
        have hZ₁_idx := hZ₁_idx_imp (by omega)
        have hZ₂_idx := hZ₂_idx_imp (by omega)
        have hZ₁_len : Z₁.length = n := by
          simp [Z₁, List.length_append, List.length_drop, List.length_take, hWk_len]
          omega
        have hZ₂_len : Z₂.length = n := by
          simp [Z₂, List.length_append, List.length_drop, List.length_take, hWk1_len]
          omega
        have hRotClear : ∀ (M : List R3), M.length = n → IsSimplePoly M →
            (∀ i j : ℕ, ∀ hi : i < M.length, ∀ hj : j < M.length,
              ∀ hi1 : (i + 1) % M.length < M.length,
              ∀ hj1 : (j + 1) % M.length < M.length,
              i ≠ j → (i + 1) % M.length ≠ j → (j + 1) % M.length ≠ i →
              ∀ x ∈ segment ℝ (M[i]'hi) (M[(i + 1) % M.length]'hi1),
              ∀ y ∈ segment ℝ (M[j]'hj) (M[(j + 1) % M.length]'hj1),
                δ_clear ≤ ‖x - y‖) →
            let Z := M.drop r ++ M.take r
            ∀ i j : ℕ, ∀ hi : i < Z.length, ∀ hj : j < Z.length,
              ∀ hi1 : (i + 1) % Z.length < Z.length,
              ∀ hj1 : (j + 1) % Z.length < Z.length,
              i ≠ j → (i + 1) % Z.length ≠ j → (j + 1) % Z.length ≠ i →
              ∀ x ∈ segment ℝ (Z[i]'hi) (Z[(i + 1) % Z.length]'hi1),
              ∀ y ∈ segment ℝ (Z[j]'hj) (Z[(j + 1) % Z.length]'hj1),
                δ_clear ≤ ‖x - y‖ := by
          intro M hM_len hM_simple hM_clear
          dsimp only
          set Z := M.drop r ++ M.take r
          have hZ_len : Z.length = n := by
            simp [Z, List.length_append, List.length_drop, List.length_take, hM_len]
            omega
          have hZ_get := (hCycInv M hM_simple r (by omega)).2.2 (by omega)
          intro i j hi hj hi1 hj1 hij hi1j hj1i x hx y hy
          have hi_n : i < n := by omega
          have hj_n : j < n := by omega
          have hi1_mod_eq : (i + 1) % Z.length = (i + 1) % n := by rw [hZ_len]
          have hj1_mod_eq : (j + 1) % Z.length = (j + 1) % n := by rw [hZ_len]
          let i' : ℕ := (r + i) % n
          let j' : ℕ := (r + j) % n
          have hi'_M : i' < M.length := by
            rw [hM_len]
            exact Nat.mod_lt _ hn_pos
          have hj'_M : j' < M.length := by
            rw [hM_len]
            exact Nat.mod_lt _ hn_pos
          have hi'1_M : (i' + 1) % M.length < M.length := by
            rw [hM_len]
            exact Nat.mod_lt _ hn_pos
          have hj'1_M : (j' + 1) % M.length < M.length := by
            rw [hM_len]
            exact Nat.mod_lt _ hn_pos
          have hZi : Z[i]'hi = M[i']'hi'_M := by
            have hmod_M : (r + i) % M.length < M.length := by
              rw [hM_len]
              exact Nat.mod_lt _ hn_pos
            rw [hZ_get i hi hmod_M]
            apply hGetEq
            rw [hM_len]
          have hZj : Z[j]'hj = M[j']'hj'_M := by
            have hmod_M : (r + j) % M.length < M.length := by
              rw [hM_len]
              exact Nat.mod_lt _ hn_pos
            rw [hZ_get j hj hmod_M]
            apply hGetEq
            rw [hM_len]
          have hZi1 : Z[(i + 1) % Z.length]'hi1 = M[(i' + 1) % M.length]'hi'1_M := by
            have hmod_M : (r + (i + 1) % Z.length) % M.length < M.length := by
              rw [hM_len]
              exact Nat.mod_lt _ hn_pos
            rw [hZ_get ((i + 1) % Z.length) hi1 hmod_M]
            apply hGetEq
            rw [hi1_mod_eq, hM_len]
            exact (hShiftSucc i hi_n).symm
          have hZj1 : Z[(j + 1) % Z.length]'hj1 = M[(j' + 1) % M.length]'hj'1_M := by
            have hmod_M : (r + (j + 1) % Z.length) % M.length < M.length := by
              rw [hM_len]
              exact Nat.mod_lt _ hn_pos
            rw [hZ_get ((j + 1) % Z.length) hj1 hmod_M]
            apply hGetEq
            rw [hj1_mod_eq, hM_len]
            exact (hShiftSucc j hj_n).symm
          rw [hZi, hZi1] at hx
          rw [hZj, hZj1] at hy
          have hi'j' : i' ≠ j' := fun heq => hij (hShiftInj i j hi_n hj_n heq)
          have hi'1j' : (i' + 1) % M.length ≠ j' := by
            rw [hM_len]
            dsimp only [i', j']
            rw [hShiftSucc i hi_n]
            intro heq
            apply hi1j
            rw [hi1_mod_eq]
            exact hShiftInj ((i + 1) % n) j (Nat.mod_lt _ hn_pos) hj_n heq
          have hj'1i' : (j' + 1) % M.length ≠ i' := by
            rw [hM_len]
            dsimp only [i', j']
            rw [hShiftSucc j hj_n]
            intro heq
            apply hj1i
            rw [hj1_mod_eq]
            exact hShiftInj ((j + 1) % n) i (Nat.mod_lt _ hn_pos) hi_n heq
          exact hM_clear i' j' hi'_M hj'_M hi'1_M hj'1_M hi'j' hi'1j' hj'1i' x hx y hy
        have hZ₁_clear := hRotClear (W k) hWk_len hWk_simple (hW_props k hk).2
        have hZ₂_clear := hRotClear (W (k + 1)) hWk1_len hWk1_simple (hW_props (k + 1) hk1).2
        obtain ⟨u₀, b, u₂, rest, hZ₁_eq⟩ : ∃ u₀ b u₂ rest, Z₁ = u₀ :: b :: u₂ :: rest := by
          rcases h : Z₁ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, xs⟩⟩⟩
          · exfalso; rw [h] at hZ₁_len; simp at hZ₁_len; omega
          · exfalso; rw [h] at hZ₁_len; simp at hZ₁_len; omega
          · exfalso; rw [h] at hZ₁_len; simp at hZ₁_len; omega
          · exact ⟨x0, x1, x2, xs, rfl⟩
        let b'' : R3 := Z₂[1]'(by omega)
        have hWW_agree : ∀ idx : ℕ, idx < n → idx ≠ k →
            ∀ h1 : idx < (W k).length, ∀ h2 : idx < (W (k + 1)).length,
            (W k)[idx]'h1 = (W (k + 1))[idx]'h2 := by
          intro idx hidx hne h1 h2
          by_cases hlt : idx < k
          · have hi' : idx < U'.length := by omega
            rw [hW_get_lt k idx hk hlt h1 hi',
              hW_get_lt (k + 1) idx hk1 (by omega) h2 hi']
          · have hiU : idx < U.length := hidx
            rw [hW_get_ge k idx hk (by omega) h1 hiU,
              hW_get_ge (k + 1) idx hk1 (by omega) h2 hiU]
        have hZ_agree_ne1 : ∀ m : ℕ, m ≠ 1 →
            ∀ hm1 : m < Z₁.length, ∀ hm2 : m < Z₂.length,
            Z₁[m]'hm1 = Z₂[m]'hm2 := by
          intro m hm_ne hm1 hm2
          have hm_n : m < n := by omega
          have hmod1 : (r + m) % (W k).length < (W k).length := by
            rw [hWk_len]
            exact Nat.mod_lt _ hn_pos
          have hmod2 : (r + m) % (W (k + 1)).length < (W (k + 1)).length := by
            rw [hWk1_len]
            exact Nat.mod_lt _ hn_pos
          rw [hZ₁_idx m hm1 hmod1, hZ₂_idx m hm2 hmod2]
          have hidx_lt : (r + m) % n < n := Nat.mod_lt _ hn_pos
          have hidx_ne_k : (r + m) % n ≠ k := by
            rw [← hr1_mod]
            intro heq
            exact hm_ne (hShiftInj m 1 hm_n (by omega) heq)
          have h1' : (r + m) % n < (W k).length := by omega
          have h2' : (r + m) % n < (W (k + 1)).length := by omega
          calc (W k)[(r + m) % (W k).length]'hmod1
              = (W k)[(r + m) % n]'h1' := by apply hGetEq; rw [hWk_len]
            _ = (W (k + 1))[(r + m) % n]'h2' := hWW_agree ((r + m) % n) hidx_lt hidx_ne_k h1' h2'
            _ = (W (k + 1))[(r + m) % (W (k + 1)).length]'hmod2 := by apply hGetEq; rw [hWk1_len]
        have hZ₂_eq : Z₂ = u₀ :: b'' :: u₂ :: rest := by
          have hLen_eq : Z₂.length = (u₀ :: b'' :: u₂ :: rest).length := by
            have h1_len : (u₀ :: b :: u₂ :: rest).length = n := hZ₁_eq ▸ hZ₁_len
            simp only [List.length_cons] at h1_len ⊢
            omega
          apply List.ext_getElem hLen_eq
          intro m hmZ₂ hmRhs
          rcases m with _ | _ | m2
          · have hmZ₁ : 0 < Z₁.length := by omega
            have hZ₁_0 : Z₁[0]'hmZ₁ = u₀ := by simp [hZ₁_eq]
            calc Z₂[0]'hmZ₂ = Z₁[0]'hmZ₁ := (hZ_agree_ne1 0 (by omega) hmZ₁ hmZ₂).symm
              _ = u₀ := hZ₁_0
          · rfl
          · have hmZ₁ : m2 + 2 < Z₁.length := by omega
            have hZ₁_m : Z₁[m2 + 2]'hmZ₁ = (u₀ :: b'' :: u₂ :: rest)[m2 + 2]'hmRhs := by
              simp [hZ₁_eq]
            calc Z₂[m2 + 2]'hmZ₂
                = Z₁[m2 + 2]'hmZ₁ := (hZ_agree_ne1 (m2 + 2) (by omega) hmZ₁ hmZ₂).symm
              _ = (u₀ :: b'' :: u₂ :: rest)[m2 + 2]'hmRhs := hZ₁_m
        have hb_eq : b = U[k]'hk_lt := by
          have hm1 : 1 < Z₁.length := by omega
          have hZ₁_1 : Z₁[1]'hm1 = b := by simp [hZ₁_eq]
          have hmod1 : (r + 1) % (W k).length < (W k).length := by
            rw [hWk_len]
            exact Nat.mod_lt _ hn_pos
          have hk_Wk : k < (W k).length := by omega
          calc b = Z₁[1]'hm1 := hZ₁_1.symm
            _ = (W k)[(r + 1) % (W k).length]'hmod1 := hZ₁_idx 1 hm1 hmod1
            _ = (W k)[k]'hk_Wk := by apply hGetEq; rw [hWk_len, hr1_mod]
            _ = U[k]'hk_lt := hW_get_ge k k hk (le_refl k) hk_Wk hk_lt
        have hb''_eq : b'' = U'[k]'(by omega) := by
          have hm2 : 1 < Z₂.length := by omega
          have hmod2 : (r + 1) % (W (k + 1)).length < (W (k + 1)).length := by
            rw [hWk1_len]
            exact Nat.mod_lt _ hn_pos
          have hk_Wk1 : k < (W (k + 1)).length := by omega
          calc b'' = Z₂[1]'hm2 := rfl
            _ = (W (k + 1))[(r + 1) % (W (k + 1)).length]'hmod2 := hZ₂_idx 1 hm2 hmod2
            _ = (W (k + 1))[k]'hk_Wk1 := by apply hGetEq; rw [hWk1_len, hr1_mod]
            _ = U'[k]'(by omega) := hW_get_lt (k + 1) k hk1 (by omega) hk_Wk1 (by omega)
        have hb''_dist : ‖b'' - b‖ < ρ := by
          rw [hb''_eq, hb_eq]
          exact hDist k (by omega) hk_lt
        let W₁ : List R3 := u₀ :: b :: u₂ :: rest
        let W₂ : List R3 := u₀ :: b'' :: u₂ :: rest
        have hW₁_n1 : W₁.length - 1 < W₁.length := by simp [W₁]
        have hW₁_3 : 3 % W₁.length < W₁.length := Nat.mod_lt _ (by simp [W₁])
        have hW₂_n1 : W₂.length - 1 < W₂.length := by simp [W₂]
        have hW₂_3 : 3 % W₂.length < W₂.length := Nat.mod_lt _ (by simp [W₂])
        let triples : List (R3 × R3 × R3) :=
          [(u₀, b, u₂),
           (W₁[W₁.length - 1]'hW₁_n1, u₀, b),
           (b, u₂, W₁[3 % W₁.length]'hW₁_3),
           (u₀, b'', u₂),
           (W₂[W₂.length - 1]'hW₂_n1, u₀, b''),
           (b'', u₂, W₂[3 % W₂.length]'hW₂_3)]
        obtain ⟨b_gp, hb_gp_ball, hb_gp_avoid⟩ := hAvoidTriples b ρ hρ_pos triples
        have hb_gp_b : ‖b_gp - b‖ < ρ := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hb_gp_ball
        have hb_gp_b_clear : ‖b_gp - b‖ < δ_clear := by linarith
        have hb_gp_b''_clear : ‖b_gp - b''‖ < δ_clear := by
          have hsub : b_gp - b'' = (b_gp - b) - (b'' - b) := by abel
          have htri : ‖b_gp - b''‖ ≤ ‖b_gp - b‖ + ‖b'' - b‖ := by
            rw [hsub]
            exact norm_sub_le _ _
          linarith
        have hApplyHeadMove : ∀ (b_cur : R3),
            let W_cur := u₀ :: b_cur :: u₂ :: rest
            W_cur.length = n →
            IsSimplePoly W_cur →
            (∀ i j : ℕ, ∀ hi : i < W_cur.length, ∀ hj : j < W_cur.length,
              ∀ hi1 : (i + 1) % W_cur.length < W_cur.length,
              ∀ hj1 : (j + 1) % W_cur.length < W_cur.length,
              i ≠ j → (i + 1) % W_cur.length ≠ j → (j + 1) % W_cur.length ≠ i →
              ∀ x ∈ segment ℝ (W_cur[i]'hi) (W_cur[(i + 1) % W_cur.length]'hi1),
              ∀ y ∈ segment ℝ (W_cur[j]'hj) (W_cur[(j + 1) % W_cur.length]'hj1),
                δ_clear ≤ ‖x - y‖) →
            ‖b_gp - b_cur‖ < δ_clear →
            b_gp ∉ affineSpan ℝ ({u₀, b_cur, u₂} : Set R3) →
            (∀ hn1 : W_cur.length - 1 < W_cur.length,
              b_gp ∉ affineSpan ℝ ({W_cur[W_cur.length - 1]'hn1, u₀, b_cur} : Set R3)) →
            (∀ h3 : 3 % W_cur.length < W_cur.length,
              b_gp ∉ affineSpan ℝ ({b_cur, u₂, W_cur[3 % W_cur.length]'h3} : Set R3)) →
            Relation.EqvGen PLDeltaStep (u₀ :: b_cur :: u₂ :: rest) (u₀ :: b_gp :: u₂ :: rest) := by
          intro b_cur
          dsimp only
          intro hWcur_len hWcur_simple hWcur_clear hbcur_dist hAv1 hAv2 hAv3
          refine (head_gp_vertex_move_delta_step u₀ b_cur b_gp u₂ rest hWcur_simple
            hAv1 hAv2 hAv3 ?_ ?_).2
          · intro j hj2 hj1 hj x hx y hy
            let W_cur := u₀ :: b_cur :: u₂ :: rest
            have hi0 : 0 < W_cur.length := by simp [W_cur]
            have hi01 : (0 + 1) % W_cur.length < W_cur.length :=
              Nat.mod_lt _ (by simp [W_cur])
            have hj1_mod : (j + 1) % W_cur.length < W_cur.length :=
              Nat.mod_lt _ (by simp [W_cur])
            have h0_eq : W_cur[0]'hi0 = u₀ := rfl
            have h01_eq : W_cur[(0 + 1) % W_cur.length]'hi01 = b_cur := by
              have hmod1 : (0 + 1) % W_cur.length = 1 :=
                Nat.mod_eq_of_lt (by simp [W_cur])
              calc W_cur[(0 + 1) % W_cur.length]'hi01
                  = W_cur[1]'(by simp [W_cur]) := hGetEq W_cur _ _ hi01 _ hmod1
                _ = b_cur := rfl
            have hj1_eq : W_cur[j + 1]'hj1 = W_cur[(j + 1) % W_cur.length]'hj1_mod :=
              hGetEq W_cur _ _ hj1 hj1_mod (Nat.mod_eq_of_lt hj1).symm
            rw [← h0_eq, ← h01_eq] at hx
            rw [hj1_eq] at hy
            have h0j : (0 : ℕ) ≠ j := by omega
            have h01j : (0 + 1) % W_cur.length ≠ j := by
              rw [Nat.mod_eq_of_lt (by simp [W_cur])]
              omega
            have hj10 : (j + 1) % W_cur.length ≠ 0 := by
              rw [Nat.mod_eq_of_lt hj1]
              omega
            have hge := hWcur_clear 0 j hi0 hj hi01 hj1_mod h0j h01j hj10 x hx y hy
            linarith
          · intro j hj3 hj hj1 x hx y hy
            let W_cur := u₀ :: b_cur :: u₂ :: rest
            have hi1 : 1 < W_cur.length := by simp [W_cur]
            have hi12 : (1 + 1) % W_cur.length < W_cur.length :=
              Nat.mod_lt _ (by simp [W_cur])
            have h1_eq : W_cur[1]'hi1 = b_cur := rfl
            have h12_eq : W_cur[(1 + 1) % W_cur.length]'hi12 = u₂ := by
              have hmod2 : (1 + 1) % W_cur.length = 2 :=
                Nat.mod_eq_of_lt (by simp [W_cur])
              calc W_cur[(1 + 1) % W_cur.length]'hi12
                  = W_cur[2]'(by simp [W_cur]) := hGetEq W_cur _ _ hi12 _ hmod2
                _ = u₂ := rfl
            rw [← h1_eq, ← h12_eq] at hx
            have h1j : (1 : ℕ) ≠ j := by omega
            have h12j : (1 + 1) % W_cur.length ≠ j := by
              rw [Nat.mod_eq_of_lt (by simp [W_cur])]
              omega
            have hj11 : (j + 1) % W_cur.length ≠ 1 := by
              rw [hWcur_len, hMod2n (j + 1) (by omega)]
              split_ifs <;> omega
            have hge := hWcur_clear 1 j hi1 hj hi12 hj1 h1j h12j hj11 x hx y hy
            linarith
        have hMove1 : Relation.EqvGen PLDeltaStep Z₁ (u₀ :: b_gp :: u₂ :: rest) := by
          rw [hZ₁_eq]
          apply hApplyHeadMove b (hZ₁_eq ▸ hZ₁_len) (hZ₁_eq ▸ hZ₁_simple)
            (hZ₁_eq ▸ hZ₁_clear) hb_gp_b_clear
          · exact hb_gp_avoid (u₀, b, u₂) (by simp [triples])
          · intro _
            exact hb_gp_avoid (W₁[W₁.length - 1]'hW₁_n1, u₀, b) (by simp [triples])
          · intro _
            exact hb_gp_avoid (b, u₂, W₁[3 % W₁.length]'hW₁_3) (by simp [triples])
        have hMove2 : Relation.EqvGen PLDeltaStep Z₂ (u₀ :: b_gp :: u₂ :: rest) := by
          rw [hZ₂_eq]
          apply hApplyHeadMove b'' (hZ₂_eq ▸ hZ₂_len) (hZ₂_eq ▸ hZ₂_simple)
            (hZ₂_eq ▸ hZ₂_clear) hb_gp_b''_clear
          · exact hb_gp_avoid (u₀, b'', u₂) (by simp [triples])
          · intro _
            exact hb_gp_avoid (W₂[W₂.length - 1]'hW₂_n1, u₀, b'') (by simp [triples])
          · intro _
            exact hb_gp_avoid (b'', u₂, W₂[3 % W₂.length]'hW₂_3) (by simp [triples])
        have hStep_k : Relation.EqvGen PLDeltaStep (W k) (W (k + 1)) :=
          Relation.EqvGen.trans _ _ _ hEqv_Wk_Z₁
            (Relation.EqvGen.trans _ _ _ hMove1
              (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hMove2)
                (Relation.EqvGen.symm _ _ hEqv_Wk1_Z₂)))
        exact Relation.EqvGen.trans _ _ _ hEqv_prev hStep_k
    have hWn : W n = U' := by
      dsimp only [W, n]
      rw [← hLen, List.take_length, hLen, List.drop_length, List.append_nil]
    rw [← hWn]
    exact hStepChain n (le_refl n)
  
  let Q : PLKnot := ⟨P.vertices.map A, by simp only [List.length_map]; exact P.three_le⟩
  have hSimpleP : IsSimplePoly P.vertices :=
    ⟨P.three_le, fun s hs t ht heq => hSimple s t hs ht heq⟩
  obtain ⟨G, hG0, hG1, hG_cont, hG_inj⟩ := exists_continuous_pos_det_affine_path A hDet
  let V : ℝ → List R3 := fun t => P.vertices.map (G t)
  have hSimpleV : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSimplePoly (V t) :=
    fun t ht => hAffInv P.vertices (G t) (hG_inj t ht) hSimpleP
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hSimpleQ : Q.IsSimple := by
    have hV1 : IsSimplePoly (V 1) := hSimpleV 1 h1_mem
    have hVQ : V 1 = Q.vertices := by simp [V, Q, hG1]
    rw [hVQ] at hV1
    exact fun s t hs ht heq => hV1.2 s hs t ht heq
  let ρOf : Set.Icc (0 : ℝ) 1 → ℝ :=
    fun x => Classical.choose (hLocalPerturb (V x.1) (hSimpleV x.1 x.2))
  have hρ_spec : ∀ x : Set.Icc (0 : ℝ) 1,
      0 < ρOf x ∧ ∀ (U' : List R3), U'.length = (V x.1).length →
        (∀ i : ℕ, ∀ hi' : i < U'.length, ∀ hi : i < (V x.1).length,
          ‖U'[i]'hi' - (V x.1)[i]'hi‖ < ρOf x) →
        Relation.EqvGen PLDeltaStep (V x.1) U' :=
    fun x => Classical.choose_spec (hLocalPerturb (V x.1) (hSimpleV x.1 x.2))
  let O : Set.Icc (0 : ℝ) 1 → Set ℝ := fun x =>
    ⋂ i : Fin P.vertices.length,
      {t : ℝ | ‖G t (P.vertices[i.val]'i.isLt) - G x.1 (P.vertices[i.val]'i.isLt)‖ < ρOf x}
  have hO_open : ∀ x : Set.Icc (0 : ℝ) 1, IsOpen (O x) := by
    intro x
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((hG_cont _).sub continuous_const).norm continuous_const
  have hO_self : ∀ x : Set.Icc (0 : ℝ) 1, x.1 ∈ O x := by
    intro x
    rw [Set.mem_iInter]
    intro i
    change ‖G x.1 (P.vertices[i.val]'i.isLt) - G x.1 (P.vertices[i.val]'i.isLt)‖ < ρOf x
    rw [sub_self, norm_zero]
    exact (hρ_spec x).1
  have hO_eqv : ∀ (x : Set.Icc (0 : ℝ) 1) {t : ℝ},
      t ∈ O x → Relation.EqvGen PLDeltaStep (V x.1) (V t) := by
    intro x t ht
    apply (hρ_spec x).2 (V t)
    · simp [V]
    · intro i hi' hi
      have hiP : i < P.vertices.length := by simpa [V] using hi
      have hVt_i : (V t)[i]'hi' = G t (P.vertices[i]'hiP) := by simp [V]
      have hVx_i : (V x.1)[i]'hi = G x.1 (P.vertices[i]'hiP) := by simp [V]
      rw [hVt_i, hVx_i]
      exact Set.mem_iInter.mp ht ⟨i, hiP⟩
  let U_yes : Set ℝ :=
    ⋃ (x : Set.Icc (0 : ℝ) 1) (_ : Relation.EqvGen PLDeltaStep (V 0) (V x.1)), O x
  let U_no : Set ℝ :=
    ⋃ (x : Set.Icc (0 : ℝ) 1) (_ : ¬ Relation.EqvGen PLDeltaStep (V 0) (V x.1)), O x
  have hU_yes_open : IsOpen U_yes :=
    isOpen_iUnion (fun x => isOpen_iUnion (fun _ => hO_open x))
  have hU_no_open : IsOpen U_no :=
    isOpen_iUnion (fun x => isOpen_iUnion (fun _ => hO_open x))
  have hDisj : Disjoint U_yes U_no := by
    rw [Set.disjoint_left]
    intro t ht_yes ht_no
    rcases Set.mem_iUnion.mp ht_yes with ⟨x₁, hx₁⟩
    rcases Set.mem_iUnion.mp hx₁ with ⟨hEqv₁, htO₁⟩
    rcases Set.mem_iUnion.mp ht_no with ⟨x₂, hx₂⟩
    rcases Set.mem_iUnion.mp hx₂ with ⟨hNotEqv₂, htO₂⟩
    have h1t : Relation.EqvGen PLDeltaStep (V x₁.1) (V t) := hO_eqv x₁ htO₁
    have h2t : Relation.EqvGen PLDeltaStep (V x₂.1) (V t) := hO_eqv x₂ htO₂
    exact hNotEqv₂ (Relation.EqvGen.trans _ _ _ hEqv₁
      (Relation.EqvGen.trans _ _ _ h1t (Relation.EqvGen.symm _ _ h2t)))
  have hCover : Set.Icc (0 : ℝ) 1 ⊆ U_yes ∪ U_no := by
    intro t ht
    by_cases h : Relation.EqvGen PLDeltaStep (V 0) (V t)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Set.mem_iUnion.mpr ⟨h, hO_self ⟨t, ht⟩⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Set.mem_iUnion.mpr ⟨h, hO_self ⟨t, ht⟩⟩⟩)
  have hNonempty : (Set.Icc (0 : ℝ) 1 ∩ U_yes).Nonempty :=
    ⟨0, h0_mem,
      Set.mem_iUnion.mpr ⟨⟨0, h0_mem⟩,
        Set.mem_iUnion.mpr ⟨Relation.EqvGen.refl (V 0), hO_self ⟨0, h0_mem⟩⟩⟩⟩
  have hSub_yes : Set.Icc (0 : ℝ) 1 ⊆ U_yes :=
    IsPreconnected.subset_left_of_subset_union hU_yes_open hU_no_open hDisj hCover hNonempty
      isPreconnected_Icc
  have h1_yes : (1 : ℝ) ∈ U_yes := hSub_yes h1_mem
  rcases Set.mem_iUnion.mp h1_yes with ⟨x₁, hx₁⟩
  rcases Set.mem_iUnion.mp hx₁ with ⟨hEqv₀₁, h1_O⟩
  have hEqv_V0_V1 : Relation.EqvGen PLDeltaStep (V 0) (V 1) :=
    Relation.EqvGen.trans _ _ _ hEqv₀₁ (hO_eqv x₁ h1_O)
  have hV0_eq : V 0 = P.vertices := by
    simp [V, hG0]
  have hV1_eq : V 1 = Q.vertices := by
    simp [V, Q, hG1]
  rw [hV0_eq, hV1_eq] at hEqv_V0_V1
  exact ⟨Q, rfl, hSimpleQ, hSimple, hSimpleQ, hEqv_V0_V1⟩


theorem head_gp_vertex_move_cube_step (R : ℝ) (u₀ b b' u₂ : R3) (rest : List R3) :
    let W := u₀ :: b :: u₂ :: rest
    IsSimplePoly W →
    plPolyImage W ⊆ closedCube3 R →
    b' ∈ closedCube3 R →
    b' ∉ affineSpan ℝ ({u₀, b, u₂} : Set R3) →
    (∀ hn1 : W.length - 1 < W.length,
      b' ∉ affineSpan ℝ ({W[W.length - 1]'hn1, u₀, b} : Set R3)) →
    (∀ h3 : 3 % W.length < W.length,
      b' ∉ affineSpan ℝ ({b, u₂, W[3 % W.length]'h3} : Set R3)) →
    (∀ j : ℕ, 2 ≤ j → ∀ hj1 : j + 1 < W.length, ∀ hj : j < W.length,
      ∀ x ∈ segment ℝ u₀ b, ∀ y ∈ segment ℝ (W[j]'hj) (W[j + 1]'hj1),
        ‖b' - b‖ < ‖x - y‖) →
    (∀ j : ℕ, 3 ≤ j → ∀ hj : j < W.length, ∀ hj1 : (j + 1) % W.length < W.length,
      ∀ x ∈ segment ℝ b u₂, ∀ y ∈ segment ℝ (W[j]'hj) (W[(j + 1) % W.length]'hj1),
        ‖b' - b‖ < ‖x - y‖) →
    IsSimplePoly (u₀ :: b' :: u₂ :: rest) ∧
      plPolyImage (u₀ :: b' :: u₂ :: rest) ⊆ closedCube3 R ∧
      Relation.ReflTransGen (CubePLStep R) (u₀ :: b :: u₂ :: rest) (u₀ :: b' :: u₂ :: rest) :=
by
  dsimp only
  intro hSimpleW hInCubeW hb'Cube hAv1 hAv2 hAv3 hSep1 hSep2
  have hGetEq : ∀ (L : List R3) (a c : ℕ) (ha : a < L.length) (hc : c < L.length),
      a = c → L[a]'ha = L[c]'hc := by
    rintro L a _ ha hc rfl
    rfl
  have hMod2 : ∀ (m x : ℕ), 0 < m → x < 2 * m → x % m = if x < m then x else x - m := by
    intro m x _ hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : x - m < m := by omega
      conv_lhs => rw [show x = (x - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
  
  have hPlCurveUnit : ∀ (U : List R3) (hn : U.length ≠ 0) (k : ℕ) (hk : k < U.length) (t : ℝ),
      (k : ℝ) ≤ t → t < (k : ℝ) + 1 →
      plCurve U t =
        (1 - (t - (k : ℝ))) • (U[k]'hk) +
        (t - (k : ℝ)) • (U[(k + 1) % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn))) := by
    intro U hn k hk t hlo hhi
    have hn_pos : 0 < U.length := Nat.pos_of_ne_zero hn
    have hn_rpos : (0 : ℝ) < (U.length : ℝ) := Nat.cast_pos.mpr hn_pos
    have hk_succ_le : (k : ℝ) + 1 ≤ (U.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) hlo
    have htn : t < (U.length : ℝ) := lt_of_lt_of_le hhi hk_succ_le
    have hfloor_div : Int.floor (t / (U.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨div_nonneg ht0 (le_of_lt hn_rpos), (div_lt_one hn_rpos).mpr htn⟩
    have hs_eq : t - (U.length : ℝ) * (Int.floor (t / (U.length : ℝ)) : ℝ) = t := by
      rw [hfloor_div]
      ring
    have hfloor_t : Int.floor t = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hlo, hhi⟩
    have htoNat_t : (Int.floor t).toNat = k := by
      rw [hfloor_t, Int.toNat_natCast]
    have hmod_k : k % U.length = k := Nat.mod_eq_of_lt hk
    simp only [plCurve, hn, ↓reduceDIte, hs_eq, htoNat_t, hmod_k]
  have hPolyBridge : ∀ (V : List R3), 3 ≤ V.length →
      plPolyImage V = plEdgeUnion V ∧ (IsSimplePoly V ↔ SegmentSimple V) := by
    intro V hLenV
    set m := V.length
    have hm_pos : 0 < m := by omega
    have hm_ne : V.length ≠ 0 := by omega
    let paramT : Fin V.length → ℝ → ℝ := fun i u =>
      if u < 1 then (i.val : ℝ) + u else (((i.val + 1) % V.length : ℕ) : ℝ)
    have hParamSpec : ∀ (i : Fin V.length) (u : ℝ), 0 ≤ u → u ≤ 1 →
        paramT i u ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
        plCurve V (paramT i u) =
          (1 - u) • (V[i.val]'i.isLt) +
          u • (V[(i.val + 1) % V.length]'(Nat.mod_lt _ hm_pos)) ∧
        Int.floor (paramT i u) =
          if u < 1 then (i.val : ℤ) else (((i.val + 1) % V.length : ℕ) : ℤ) := by
      intro i u hu0 hu1
      dsimp only [paramT]
      split_ifs with hlt
      · have hi_succ : (i.val : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
        have hlo : (i.val : ℝ) ≤ (i.val : ℝ) + u := by linarith
        have hhi : (i.val : ℝ) + u < (i.val : ℝ) + 1 := by linarith
        refine ⟨⟨le_trans (Nat.cast_nonneg i.val) hlo, lt_of_lt_of_le hhi hi_succ⟩, ?_, ?_⟩
        · rw [hPlCurveUnit V hm_ne i.val i.isLt ((i.val : ℝ) + u) hlo hhi]
          have hsub : (i.val : ℝ) + u - (i.val : ℝ) = u := by ring
          rw [hsub]
        · rw [Int.floor_eq_iff]
          push_cast
          exact ⟨hlo, hhi⟩
      · have hu_eq : u = 1 := by linarith
        subst hu_eq
        let j : ℕ := (i.val + 1) % V.length
        have hj : j < V.length := Nat.mod_lt _ hm_pos
        refine ⟨⟨Nat.cast_nonneg j, Nat.cast_lt.mpr hj⟩, ?_, Int.floor_natCast j⟩
        rw [hPlCurveUnit V hm_ne j hj (j : ℝ) (le_refl _) (by linarith)]
        simp [j]
    have hDecomp : ∀ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ),
        ∃ (k : ℕ) (hk : k < V.length) (α : ℝ),
          0 ≤ α ∧ α < 1 ∧ t = (k : ℝ) + α ∧
          plCurve V t =
            (1 - α) • (V[k]'hk) + α • (V[(k + 1) % V.length]'(Nat.mod_lt _ hm_pos)) := by
      intro t ⟨ht0, htn⟩
      let k : ℕ := (Int.floor t).toNat
      have hfl_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
      have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl_nonneg
      have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
      have hfl_lt : Int.floor t < (V.length : ℤ) := Int.floor_lt.mpr htn
      have hk : k < V.length := by omega
      let α : ℝ := t - (k : ℝ)
      have hα0 : 0 ≤ α := by dsimp only [α]; rw [hk_real]; linarith [Int.floor_le t]
      have hα1 : α < 1 := by dsimp only [α]; rw [hk_real]; linarith [Int.lt_floor_add_one t]
      have hlo : (k : ℝ) ≤ t := by linarith
      have hhi : t < (k : ℝ) + 1 := by linarith
      refine ⟨k, hk, α, hα0, hα1, by dsimp only [α]; ring, ?_⟩
      exact hPlCurveUnit V hm_ne k hk t hlo hhi
    have hSuccMod2 : ∀ x : ℕ, x < m → ((x + 1) % m + 1) % m = (x + 2) % m := by
      intro x hx
      have hx1 : (x + 1) % m < m := Nat.mod_lt _ hm_pos
      rw [hMod2 m ((x + 1) % m + 1) hm_pos (by omega),
          hMod2 m (x + 2) hm_pos (by omega),
          hMod2 m (x + 1) hm_pos (by omega)]
      split_ifs <;> omega
    have hImgEq : plPolyImage V = plEdgeUnion V := by
      apply Set.Subset.antisymm
      · rintro p ⟨t, ht, rfl⟩
        obtain ⟨k, hk, α, hα0, hα1, _, hEq⟩ := hDecomp t ht
        refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
        rw [hEq, segment_eq_image]
        exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
      · apply Set.iUnion_subset
        intro i p hp
        rw [segment_eq_image] at hp
        rcases hp with ⟨u, ⟨hu0, hu1⟩, rfl⟩
        dsimp only
        obtain ⟨hmem, heval, _⟩ := hParamSpec i u hu0 hu1
        exact ⟨paramT i u, hmem, heval⟩
    refine ⟨hImgEq, ?_⟩
    constructor
    · intro hSimp
      rcases hSimp with ⟨_, hInj⟩
      refine ⟨hLenV, ?_, ?_, ?_⟩
      · intro i hEqV
        obtain ⟨hm0, he0, hf0⟩ := hParamSpec i 0 (le_refl 0) zero_le_one
        obtain ⟨hm1, he1, hf1⟩ := hParamSpec i 1 zero_le_one (le_refl 1)
        have hCurveEq : plCurve V (paramT i 0) = plCurve V (paramT i 1) := by
          rw [he0, he1]
          simp [hEqV]
        have hTEq := hInj (paramT i 0) hm0 (paramT i 1) hm1 hCurveEq
        have hFlEq : Int.floor (paramT i 0) = Int.floor (paramT i 1) := congrArg Int.floor hTEq
        rw [hf0, hf1] at hFlEq
        norm_num at hFlEq
        have hIdxEq : i.val = (i.val + 1) % m := by exact_mod_cast hFlEq
        rw [hMod2 m (i.val + 1) hm_pos (by omega)] at hIdxEq
        split_ifs at hIdxEq <;> omega
      · intro i p ⟨hp1, hp2⟩
        let j : Fin V.length := ⟨(i.val + 1) % V.length, Nat.mod_lt _ hm_pos⟩
        have hj1_eq : (j.val + 1) % V.length = (i.val + 2) % V.length := hSuccMod2 i.val i.isLt
        have hVj1 : V[(i.val + 2) % V.length]'(Nat.mod_lt _ hm_pos) =
            V[(j.val + 1) % V.length]'(Nat.mod_lt _ hm_pos) :=
          hGetEq V _ _ _ _ hj1_eq.symm
        rw [hVj1] at hp2
        rw [segment_eq_image] at hp1 hp2
        rcases hp1 with ⟨u, ⟨hu0, hu1⟩, hpu⟩
        rcases hp2 with ⟨v, ⟨hv0, hv1⟩, hpv⟩
        dsimp only at hpu hpv
        obtain ⟨hmu, heu, hfu⟩ := hParamSpec i u hu0 hu1
        obtain ⟨hmv, hev, hfv⟩ := hParamSpec j v hv0 hv1
        have hCurveEq : plCurve V (paramT i u) = plCurve V (paramT j v) := by
          rw [heu, hev]
          exact hpu.trans hpv.symm
        have hTEq := hInj (paramT i u) hmu (paramT j v) hmv hCurveEq
        by_cases hu_lt : u < 1
        · exfalso
          have hFlEq : Int.floor (paramT i u) = Int.floor (paramT j v) := congrArg Int.floor hTEq
          rw [hfu, hfv] at hFlEq
          split_ifs at hFlEq with hv_lt
          · have hIdxEq : i.val = (i.val + 1) % m := by exact_mod_cast hFlEq
            rw [hMod2 m (i.val + 1) hm_pos (by omega)] at hIdxEq
            split_ifs at hIdxEq <;> omega
          · have hIdxEq : i.val = (j.val + 1) % m := by exact_mod_cast hFlEq
            rw [hj1_eq, hMod2 m (i.val + 2) hm_pos (by omega)] at hIdxEq
            split_ifs at hIdxEq <;> omega
        · have hu_eq : u = 1 := by linarith
          subst hu_eq
          rw [Set.mem_singleton_iff, ← hpu]
          simp
      · intro i j hij hi1j hj1i
        rw [Set.disjoint_left]
        intro p hp1 hp2
        rw [segment_eq_image] at hp1 hp2
        rcases hp1 with ⟨u, ⟨hu0, hu1⟩, hpu⟩
        rcases hp2 with ⟨v, ⟨hv0, hv1⟩, hpv⟩
        dsimp only at hpu hpv
        obtain ⟨hmu, heu, hfu⟩ := hParamSpec i u hu0 hu1
        obtain ⟨hmv, hev, hfv⟩ := hParamSpec j v hv0 hv1
        have hCurveEq : plCurve V (paramT i u) = plCurve V (paramT j v) := by
          rw [heu, hev]
          exact hpu.trans hpv.symm
        have hTEq := hInj (paramT i u) hmu (paramT j v) hmv hCurveEq
        have hFlEq : Int.floor (paramT i u) = Int.floor (paramT j v) := congrArg Int.floor hTEq
        rw [hfu, hfv] at hFlEq
        split_ifs at hFlEq with hu_lt hv_lt hv_lt
        · exact hij (by exact_mod_cast hFlEq)
        · exact hj1i (by exact_mod_cast hFlEq.symm)
        · exact hi1j (by exact_mod_cast hFlEq)
        · have hModEq : (i.val + 1) % m = (j.val + 1) % m := by exact_mod_cast hFlEq
          rw [hMod2 m (i.val + 1) hm_pos (by omega),
              hMod2 m (j.val + 1) hm_pos (by omega)] at hModEq
          have hi_eq_j : i.val = j.val := by split_ifs at hModEq <;> omega
          exact hij hi_eq_j
    · intro hSeg
      rcases hSeg with ⟨_, hNeV, hAdjV, hDisjV⟩
      refine ⟨hLenV, ?_⟩
      intro s hs t ht hEq
      obtain ⟨i, hi, α, hα0, hα1, hs_eq, hps⟩ := hDecomp s hs
      obtain ⟨j, hj, β, hβ0, hβ1, ht_eq, hpt⟩ := hDecomp t ht
      let p : R3 := plCurve V s
      have hp_i : p ∈ segment ℝ (V[i]'hi) (V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos)) := by
        rw [segment_eq_image]
        exact ⟨α, ⟨hα0, le_of_lt hα1⟩, hps.symm⟩
      have hp_j : p ∈ segment ℝ (V[j]'hj) (V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos)) := by
        rw [segment_eq_image]
        exact ⟨β, ⟨hβ0, le_of_lt hβ1⟩, (hEq.trans hpt).symm⟩
      by_cases hij : i = j
      · subst hij
        have hComb : (1 - α) • (V[i]'hi) + α • (V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos)) =
            (1 - β) • (V[i]'hi) + β • (V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos)) :=
          hps.symm.trans (hEq.trans hpt)
        have hZero : (α - β) • (V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos) - V[i]'hi) = 0 := by
          calc (α - β) • (V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos) - V[i]'hi)
              = ((1 - α) • (V[i]'hi) + α • (V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos))) -
                ((1 - β) • (V[i]'hi) + β • (V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos))) := by
                module
            _ = 0 := sub_eq_zero.mpr hComb
        have hVecNe : V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos) - V[i]'hi ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm (hNeV ⟨i, hi⟩))
        rcases smul_eq_zero.mp hZero with hαβ | hFalse
        · rw [hs_eq, ht_eq]
          linarith
        · exact False.elim (hVecNe hFalse)
      · by_cases hi1j : (i + 1) % V.length = j
        · exfalso
          have hj1_eq : (j + 1) % V.length = (i + 2) % V.length := by
            rw [← hi1j]
            exact hSuccMod2 i hi
          have hp_j' : p ∈ segment ℝ (V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos))
              (V[(i + 2) % V.length]'(Nat.mod_lt _ hm_pos)) := by
            have hv0 : V[j]'hj = V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos) :=
              hGetEq V _ _ _ _ hi1j.symm
            have hv1 : V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos) =
                V[(i + 2) % V.length]'(Nat.mod_lt _ hm_pos) :=
              hGetEq V _ _ _ _ hj1_eq
            simpa only [hv0, hv1] using hp_j
          have hp_eq : p = V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos) :=
            Set.mem_singleton_iff.mp (hAdjV ⟨i, hi⟩ ⟨hp_i, hp_j'⟩)
          have hZero : (1 - α) • (V[i]'hi - V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos)) = 0 := by
            calc (1 - α) • (V[i]'hi - V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos))
                = ((1 - α) • (V[i]'hi) + α • (V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos))) -
                  V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos) := by module
              _ = p - V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos) := by rw [← hps]
              _ = 0 := sub_eq_zero.mpr hp_eq
          have hVecNe : V[i]'hi - V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos) ≠ 0 :=
            sub_ne_zero.mpr (hNeV ⟨i, hi⟩)
          rcases smul_eq_zero.mp hZero with h1α | hFalse
          · linarith
          · exact hVecNe hFalse
        · by_cases hj1i : (j + 1) % V.length = i
          · exfalso
            have hi1_eq : (i + 1) % V.length = (j + 2) % V.length := by
              rw [← hj1i]
              exact hSuccMod2 j hj
            have hp_i' : p ∈ segment ℝ (V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos))
                (V[(j + 2) % V.length]'(Nat.mod_lt _ hm_pos)) := by
              have hv0 : V[i]'hi = V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos) :=
                hGetEq V _ _ _ _ hj1i.symm
              have hv1 : V[(i + 1) % V.length]'(Nat.mod_lt _ hm_pos) =
                  V[(j + 2) % V.length]'(Nat.mod_lt _ hm_pos) :=
                hGetEq V _ _ _ _ hi1_eq
              simpa only [hv0, hv1] using hp_i
            have hp_eq : p = V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos) :=
              Set.mem_singleton_iff.mp (hAdjV ⟨j, hj⟩ ⟨hp_j, hp_i'⟩)
            have hZero : (1 - β) • (V[j]'hj - V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos)) = 0 := by
              calc (1 - β) • (V[j]'hj - V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos))
                  = ((1 - β) • (V[j]'hj) + β • (V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos))) -
                    V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos) := by module
                _ = p - V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos) := by rw [← hpt, ← hEq]
                _ = 0 := sub_eq_zero.mpr hp_eq
            have hVecNe : V[j]'hj - V[(j + 1) % V.length]'(Nat.mod_lt _ hm_pos) ≠ 0 :=
              sub_ne_zero.mpr (hNeV ⟨j, hj⟩)
            rcases smul_eq_zero.mp hZero with h1β | hFalse
            · linarith
            · exact hVecNe hFalse
          · exfalso
            exact Set.disjoint_left.mp (hDisjV ⟨i, hi⟩ ⟨j, hj⟩ hij hi1j hj1i) hp_i hp_j
  
  have hCubeEdgeIff : ∀ (U : List R3),
      plEdgeUnion U ⊆ closedCube3 R ↔ ∀ v ∈ U, v ∈ closedCube3 R := by
    intro U
    constructor
    · intro hSub v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      apply hSub
      exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, left_mem_segment ℝ _ _⟩
    · intro hVerts
      apply Set.iUnion_subset
      intro idx z hz
      let x : R3 := U[idx.val]'idx.isLt
      let y : R3 := U[(idx.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
      have hx : x ∈ closedCube3 R := hVerts x (List.getElem_mem _)
      have hy : y ∈ closedCube3 R := hVerts y (List.getElem_mem _)
      change z ∈ segment ℝ x y at hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      dsimp only
      have h1θ0 : 0 ≤ 1 - θ := by linarith
      intro c
      have hcoord : ((1 - θ) • x + θ • y) c = (1 - θ) * x c + θ * y c := by simp
      rw [hcoord]
      have htri : |(1 - θ) * x c + θ * y c| ≤ (1 - θ) * |x c| + θ * |y c| := by
        calc |(1 - θ) * x c + θ * y c|
            ≤ |(1 - θ) * x c| + |θ * y c| := abs_add_le _ _
          _ = |1 - θ| * |x c| + |θ| * |y c| := by rw [abs_mul, abs_mul]
          _ = (1 - θ) * |x c| + θ * |y c| := by rw [abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
      have hxc : |x c| ≤ R := hx c
      have hyc : |y c| ≤ R := hy c
      calc |(1 - θ) * x c + θ * y c|
          ≤ (1 - θ) * |x c| + θ * |y c| := htri
        _ ≤ (1 - θ) * R + θ * R :=
            add_le_add (mul_le_mul_of_nonneg_left hxc h1θ0) (mul_le_mul_of_nonneg_left hyc hθ0)
        _ = R := by ring
  
  have hSegSubSpan : ∀ (S : Set R3) {x y : R3},
      x ∈ affineSpan ℝ S → y ∈ affineSpan ℝ S →
      segment ℝ x y ⊆ (affineSpan ℝ S : Set R3) := by
    intro S x y hx hy
    rw [segment_eq_image_lineMap]
    rintro z ⟨t, _, rfl⟩
    exact AffineMap.lineMap_mem t hx hy
  have hNonCol : ∀ (X Y Z p : R3),
      X ≠ Y → p ∉ affineSpan ℝ ({X, Y, Z} : Set R3) →
      ¬ Collinear ℝ ({X, p, Y} : Set R3) := by
    intro X Y Z p hXY hpNot hCol
    have hpXY : p ∈ affineSpan ℝ ({X, Y} : Set R3) :=
      hCol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXY
    have hSub : ({X, Y} : Set R3) ⊆ {X, Y, Z} := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
      rcases hw with rfl | rfl <;> tauto
    exact hpNot (affineSpan_mono ℝ hSub hpXY)
  have hHullDist : ∀ (X p₀ p₁ p : R3),
      p ∈ convexHull ℝ ({X, p₀, p₁} : Set R3) →
      ∃ q ∈ segment ℝ X p₁, ‖p - q‖ ≤ ‖p₀ - p₁‖ := by
    intro X p₀ p₁ p hp
    rw [← convexJoin_singleton_segment, mem_convexJoin] at hp
    rcases hp with ⟨a, ha, y, hy, hp_ay⟩
    rw [Set.mem_singleton_iff] at ha
    rw [ha] at hp_ay
    rw [segment_eq_image] at hy hp_ay
    rcases hy with ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩
    rcases hp_ay with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    dsimp only
    let q : R3 := (1 - s) • X + s • p₁
    have hq_mem : q ∈ segment ℝ X p₁ := by
      rw [segment_eq_image]
      exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨q, hq_mem, ?_⟩
    have hdiff : ((1 - s) • X + s • ((1 - μ) • p₀ + μ • p₁)) - q =
        (s * (1 - μ)) • (p₀ - p₁) := by
      dsimp only [q]
      module
    have hc0 : 0 ≤ s * (1 - μ) := mul_nonneg hs0 (by linarith)
    have hc1 : s * (1 - μ) ≤ 1 := by nlinarith
    rw [hdiff, norm_smul, Real.norm_of_nonneg hc0]
    calc (s * (1 - μ)) * ‖p₀ - p₁‖
        ≤ 1 * ‖p₀ - p₁‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
      _ = ‖p₀ - p₁‖ := one_mul _
  have hHullInterSpan : ∀ (X Y Z p₀ p : R3),
      p₀ ∉ affineSpan ℝ ({X, Y, Z} : Set R3) →
      p ∈ convexHull ℝ ({X, p₀, Y} : Set R3) →
      p ∈ affineSpan ℝ ({X, Y, Z} : Set R3) →
      p ∈ segment ℝ X Y := by
    intro X Y Z p₀ p hp₀Not hpHull hpSpan
    let H : AffineSubspace ℝ R3 := affineSpan ℝ ({X, Y, Z} : Set R3)
    have hSet : ({X, p₀, Y} : Set R3) = {p₀, X, Y} := by
      ext w; simp; tauto
    rw [hSet, ← convexJoin_singleton_segment, mem_convexJoin] at hpHull
    rcases hpHull with ⟨a, ha, q, hqXY, hp_aq⟩
    rw [Set.mem_singleton_iff] at ha
    rw [ha] at hp_aq
    rw [segment_symm] at hp_aq
    have hX_H : X ∈ H := subset_affineSpan ℝ _ (by simp)
    have hY_H : Y ∈ H := subset_affineSpan ℝ _ (by simp)
    have hq_H : q ∈ H := hSegSubSpan ({X, Y, Z} : Set R3) hX_H hY_H hqXY
    rw [segment_eq_image] at hp_aq
    rcases hp_aq with ⟨lam, ⟨hlam0, hlam1⟩, hplam⟩
    dsimp only at hplam
    by_cases hlam : lam = 0
    · subst hlam
      have hpq : p = q := by
        rw [← hplam]
        module
      rw [hpq]
      exact hqXY
    · exfalso
      have hp₀_eq : lam⁻¹ • (p -ᵥ q) +ᵥ q = p₀ := by
        change lam⁻¹ • (p - q) + q = p₀
        have hp_sub : p - q = lam • (p₀ - q) := by
          rw [← hplam]
          module
        rw [hp_sub, smul_smul, inv_mul_cancel₀ hlam, one_smul]
        abel
      have hp₀_H : p₀ ∈ H := by
        rw [← hp₀_eq]
        exact H.smul_vsub_vadd_mem lam⁻¹ hpSpan hq_H hq_H
      exact hp₀Not hp₀_H
  have hApexIsolate : ∀ (x₀ y₀ p₀ z₀ : R3),
      x₀ ∉ segment ℝ y₀ z₀ →
      p₀ ∉ affineSpan ℝ ({x₀, y₀, z₀} : Set R3) →
      segment ℝ x₀ p₀ ∩ convexHull ℝ ({p₀, y₀, z₀} : Set R3) ⊆ {p₀} := by
    rintro x₀ y₀ p₀ z₀ hx₀Not hp₀Not p ⟨hpSeg, hpHull⟩
    let H : AffineSubspace ℝ R3 := affineSpan ℝ ({x₀, y₀, z₀} : Set R3)
    rw [← convexJoin_singleton_segment, mem_convexJoin] at hpHull
    rcases hpHull with ⟨a, ha, q, hqSeg, hp_aq⟩
    rw [Set.mem_singleton_iff] at ha
    rw [ha] at hp_aq
    rw [segment_symm] at hp_aq
    rw [segment_eq_image] at hpSeg hp_aq
    rcases hpSeg with ⟨τ, ⟨hτ0, hτ1⟩, hpτ⟩
    rcases hp_aq with ⟨lam, ⟨hlam0, hlam1⟩, hplam⟩
    dsimp only at hpτ hplam
    have hx₀_H : x₀ ∈ H := subset_affineSpan ℝ _ (by simp)
    have hy₀_H : y₀ ∈ H := subset_affineSpan ℝ _ (by simp)
    have hz₀_H : z₀ ∈ H := subset_affineSpan ℝ _ (by simp)
    have hq_H : q ∈ H := hSegSubSpan ({x₀, y₀, z₀} : Set R3) hy₀_H hz₀_H hqSeg
    have hVecEq : (lam - τ) • (p₀ - x₀) = (1 - lam) • (x₀ - q) := by
      calc (lam - τ) • (p₀ - x₀)
          = ((1 - lam) • q + lam • p₀) - ((1 - τ) • x₀ + τ • p₀) + (1 - lam) • (x₀ - q) := by
            module
        _ = p - p + (1 - lam) • (x₀ - q) := by rw [hpτ, hplam]
        _ = (1 - lam) • (x₀ - q) := by abel
    have hlam_eq : lam = τ := by
      by_contra hneq
      let d : ℝ := lam - τ
      have hd : d ≠ 0 := sub_ne_zero.mpr hneq
      have hp₀_eq : (d⁻¹ * (1 - lam)) • (x₀ -ᵥ q) +ᵥ x₀ = p₀ := by
        change (d⁻¹ * (1 - lam)) • (x₀ - q) + x₀ = p₀
        rw [mul_smul, ← hVecEq]
        dsimp only [d]
        rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
        abel
      have hp₀_H : p₀ ∈ H := by
        rw [← hp₀_eq]
        exact H.smul_vsub_vadd_mem (d⁻¹ * (1 - lam)) hx₀_H hq_H hx₀_H
      exact hp₀Not hp₀_H
    subst hlam_eq
    have hZero : (1 - lam) • (x₀ - q) = 0 := by
      rw [← hVecEq, sub_self, zero_smul]
    have hx₀_ne_q : x₀ ≠ q := fun heq => hx₀Not (heq ▸ hqSeg)
    rcases smul_eq_zero.mp hZero with h1lam | hFalse
    · have hlam1_eq : lam = 1 := by linarith
      subst hlam1_eq
      rw [Set.mem_singleton_iff, ← hpτ]
      simp
    · exact False.elim (sub_ne_zero.mpr hx₀_ne_q hFalse)
  
  have hHeadExpand : ∀ (A B C : R3) (L : List R3),
      SegmentSimple (A :: C :: L) →
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      plEdgeUnion (A :: C :: L) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      SegmentSimple (A :: B :: C :: L) := by
    intro A B C L hSegU hNonColABC hEmptyU
    let U : List R3 := A :: C :: L
    let M : List R3 := A :: B :: C :: L
    change SegmentSimple U at hSegU
    change plEdgeUnion U ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C at hEmptyU
    change SegmentSimple M
    let m := U.length
    have hU_len : U.length = m := rfl
    have hm3 : 3 ≤ m := hSegU.1
    have hm_pos : 0 < m := by omega
    have hM_len : M.length = m + 1 := by simp [M, U, m]
    have hM_pos : 0 < M.length := by omega
    have hAB : A ≠ B := by
      intro hEq
      apply hNonColABC
      have hS : ({A, B, C} : Set R3) = {B, C} := by rw [hEq]; ext x; simp
      rw [hS]
      exact collinear_pair ℝ B C
    have hBC : B ≠ C := by
      intro hEq
      apply hNonColABC
      have hS : ({A, B, C} : Set R3) = {A, C} := by rw [← hEq]; ext x; simp
      rw [hS]
      exact collinear_pair ℝ A C
    have hC_not_AB : C ∉ segment ℝ A B := by
      intro hC
      rw [segment_eq_image] at hC
      rcases hC with ⟨s, _, hCs⟩
      dsimp only at hCs
      apply hNonColABC
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨A, B - A, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp
      · rw [hp]; exact ⟨0, by simp⟩
      · rw [hp]; exact ⟨1, by change B = (1 : ℝ) • (B - A) + A; module⟩
      · rw [hp]; refine ⟨s, ?_⟩; change C = s • (B - A) + A; rw [← hCs]; module
    have hA_not_BC : A ∉ segment ℝ B C := by
      intro hA
      rw [segment_eq_image] at hA
      rcases hA with ⟨t, _, hAt⟩
      dsimp only at hAt
      apply hNonColABC
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨B, C - B, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp
      · rw [hp]; refine ⟨t, ?_⟩; change A = t • (C - B) + B; rw [← hAt]; module
      · rw [hp]; exact ⟨0, by simp⟩
      · rw [hp]; exact ⟨1, by change C = (1 : ℝ) • (C - B) + B; module⟩
    have hAB_BC_inter : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
      rintro p ⟨hp1, hp2⟩
      rw [segment_eq_image] at hp1 hp2
      rcases hp1 with ⟨s, ⟨_, _⟩, hps⟩
      rcases hp2 with ⟨t, _, hpt⟩
      dsimp only at hps hpt
      by_cases hs : s = 1
      · subst hs
        rw [Set.mem_singleton_iff, ← hps]
        simp
      · exfalso
        have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
        apply hNonColABC
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨B, C - B, ?_⟩
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with hq | hq | hq
        · rw [hq]
          refine ⟨(1 - s)⁻¹ * t, ?_⟩
          change A = ((1 - s)⁻¹ * t) • (C - B) + B
          have hEqA : (1 - s) • A = (1 - t - s) • B + t • C := by
            calc (1 - s) • A = ((1 - s) • A + s • B) - s • B := by module
              _ = ((1 - t) • B + t • C) - s • B := by rw [hps, hpt]
              _ = (1 - t - s) • B + t • C := by module
          calc A = ((1 - s)⁻¹ * (1 - s)) • A := by rw [inv_mul_cancel₀ h1s, one_smul]
            _ = (1 - s)⁻¹ • ((1 - s) • A) := by rw [mul_smul]
            _ = (1 - s)⁻¹ • ((1 - t - s) • B + t • C) := by rw [hEqA]
            _ = ((1 - s)⁻¹ * (1 - s)) • B + ((1 - s)⁻¹ * t) • (C - B) := by module
            _ = ((1 - s)⁻¹ * t) • (C - B) + B := by rw [inv_mul_cancel₀ h1s, one_smul]; abel
        · rw [hq]; exact ⟨0, by simp⟩
        · rw [hq]; exact ⟨1, by change C = (1 : ℝ) • (C - B) + B; module⟩
    have hM_get_shift : ∀ (r : ℕ), 1 ≤ r → ∀ (hrM : r + 1 < M.length) (hrU : r < U.length),
        M[r + 1]'hrM = U[r]'hrU := by
      intro r hr1 hrM hrU
      rcases r with _ | r0
      · omega
      · rfl
    have hM_next_shift : ∀ (r : ℕ), 1 ≤ r → r < m →
        ∀ (hM1 : (r + 1 + 1) % M.length < M.length) (hU1 : (r + 1) % U.length < U.length),
        M[(r + 1 + 1) % M.length]'hM1 = U[(r + 1) % U.length]'hU1 := by
      intro r hr1 hrm hM1 hU1
      by_cases hlt : r + 1 < m
      · have hltU : r + 1 < U.length := by omega
        have hmodM : (r + 1 + 1) % M.length = r + 1 + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hmodU : (r + 1) % U.length = r + 1 :=
          Nat.mod_eq_of_lt hltU
        calc M[(r + 1 + 1) % M.length]'hM1
            = M[r + 1 + 1]'(by omega) := hGetEq M _ _ _ _ hmodM
          _ = U[r + 1]'hltU := hM_get_shift (r + 1) (by omega) (by omega) hltU
          _ = U[(r + 1) % U.length]'hU1 := hGetEq U _ _ _ _ hmodU.symm
      · have heq : r + 1 = m := by omega
        have hmodM : (r + 1 + 1) % M.length = 0 := by
          rw [hM_len, show r + 1 + 1 = m + 1 by omega, Nat.mod_self]
        have hmodU : (r + 1) % U.length = 0 := by
          rw [hU_len, heq, Nat.mod_self]
        calc M[(r + 1 + 1) % M.length]'hM1
            = M[0]'(by omega) := hGetEq M _ _ _ _ hmodM
          _ = A := rfl
          _ = U[0]'(by omega) := rfl
          _ = U[(r + 1) % U.length]'hU1 := hGetEq U _ _ _ _ hmodU.symm
    have hAB_sub : segment ℝ A B ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp)
    have hBC_sub : segment ℝ B C ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp)
    rcases hSegU with ⟨_, hNeU, hAdjU, hDisjU⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rintro ⟨k_val, hk_lt⟩
      dsimp only
      rcases k_val with _ | _ | r0
      · have h0 : M[0]'hk_lt = A := rfl
        have hm1 : (0 + 1) % M.length = 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : M[(0 + 1) % M.length]'(Nat.mod_lt _ hM_pos) = B := by
          calc M[(0 + 1) % M.length]'(Nat.mod_lt _ hM_pos)
              = M[1]'(by omega) := hGetEq M _ _ _ _ hm1
            _ = B := rfl
        rw [h0, h1]
        exact hAB
      · have h1 : M[1]'hk_lt = B := rfl
        have hm2 : (1 + 1) % M.length = 2 := Nat.mod_eq_of_lt (by omega)
        have h2 : M[(1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) = C := by
          calc M[(1 + 1) % M.length]'(Nat.mod_lt _ hM_pos)
              = M[2]'(by omega) := hGetEq M _ _ _ _ hm2
            _ = C := rfl
        rw [h1, h2]
        exact hBC
      · let r : ℕ := r0 + 1
        have hr_lt : r < m := by omega
        have hr_ltU : r < U.length := by omega
        have hv0 : M[r0 + 1 + 1]'hk_lt = U[r]'hr_ltU :=
          hM_get_shift r (by omega) hk_lt hr_ltU
        have hv1 : M[(r0 + 1 + 1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) =
            U[(r + 1) % U.length]'(Nat.mod_lt _ (by omega)) :=
          hM_next_shift r (by omega) hr_lt _ _
        rw [hv0, hv1]
        exact hNeU ⟨r, hr_ltU⟩
    · rintro ⟨k_val, hk_lt⟩
      dsimp only
      rcases k_val with _ | _ | r0
      · have hv0 : M[0]'hk_lt = A := rfl
        have hm1 : (0 + 1) % M.length = 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (0 + 2) % M.length = 2 := Nat.mod_eq_of_lt (by omega)
        have hv1 : M[(0 + 1) % M.length]'(Nat.mod_lt _ hM_pos) = B := by
          calc M[(0 + 1) % M.length]'(Nat.mod_lt _ hM_pos)
              = M[1]'(by omega) := hGetEq M _ _ _ _ hm1
            _ = B := rfl
        have hv2 : M[(0 + 2) % M.length]'(Nat.mod_lt _ hM_pos) = C := by
          calc M[(0 + 2) % M.length]'(Nat.mod_lt _ hM_pos)
              = M[2]'(by omega) := hGetEq M _ _ _ _ hm2
            _ = C := rfl
        rw [hv0, hv1, hv2]
        exact hAB_BC_inter
      · have hv1 : M[1]'hk_lt = B := rfl
        have hm2 : (1 + 1) % M.length = 2 := Nat.mod_eq_of_lt (by omega)
        have hv2 : M[(1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) = C := by
          calc M[(1 + 1) % M.length]'(Nat.mod_lt _ hM_pos)
              = M[2]'(by omega) := hGetEq M _ _ _ _ hm2
            _ = C := rfl
        have hv3 : M[(1 + 2) % M.length]'(Nat.mod_lt _ hM_pos) =
            U[(1 + 1) % U.length]'(Nat.mod_lt _ (by omega)) :=
          hM_next_shift 1 (le_refl 1) (by omega) _ _
        rw [hv1, hv2, hv3]
        rintro p ⟨hpBC, hpE1⟩
        have hpInHull : p ∈ convexHull ℝ ({A, B, C} : Set R3) := hBC_sub hpBC
        have hpE1' : p ∈ segment ℝ (U[1]'(by omega))
            (U[(1 + 1) % U.length]'(Nat.mod_lt _ (by omega))) := hpE1
        have hpInEdge : p ∈ plEdgeUnion U :=
          Set.mem_iUnion.mpr ⟨⟨1, by omega⟩, hpE1'⟩
        have hpAC : p ∈ segment ℝ A C := by
          rw [← hEmptyU]
          exact ⟨hpInEdge, hpInHull⟩
        have hU0 : U[0]'(by omega) = A := rfl
        have hU1 : U[(0 + 1) % U.length]'(Nat.mod_lt _ (by omega)) = C := by
          have hm1 : (0 + 1) % U.length = 1 := Nat.mod_eq_of_lt (by omega)
          calc U[(0 + 1) % U.length]'(Nat.mod_lt _ (by omega))
              = U[1]'(by omega) := hGetEq U _ _ _ _ hm1
            _ = C := rfl
        have hU2 : U[(0 + 2) % U.length]'(Nat.mod_lt _ (by omega)) =
            U[(1 + 1) % U.length]'(Nat.mod_lt _ (by omega)) := rfl
        have hSub0 := hAdjU ⟨0, by omega⟩
        dsimp only at hSub0
        rw [hU0, hU1, hU2] at hSub0
        exact hSub0 ⟨hpAC, hpE1⟩
      · let r : ℕ := r0 + 1
        have hr_lt : r < m := by omega
        have hr_ltU : r < U.length := by omega
        by_cases hr_last : r + 1 < m
        · have hv0 : M[r0 + 1 + 1]'hk_lt = U[r]'hr_ltU :=
            hM_get_shift r (by omega) hk_lt hr_ltU
          have hv1 : M[(r0 + 1 + 1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) =
              U[(r + 1) % U.length]'(Nat.mod_lt _ (by omega)) :=
            hM_next_shift r (by omega) hr_lt _ _
          have hv2 : M[(r0 + 1 + 1 + 2) % M.length]'(Nat.mod_lt _ hM_pos) =
              U[(r + 2) % U.length]'(Nat.mod_lt _ (by omega)) := by
            have hk2 : (r0 + 1 + 1 + 2) % M.length = ((r + 1) + 1 + 1) % M.length := rfl
            have hr2_eq : ((r + 1) + 1) % U.length = (r + 2) % U.length := rfl
            calc M[(r0 + 1 + 1 + 2) % M.length]'(Nat.mod_lt _ hM_pos)
                = M[((r + 1) + 1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) := hGetEq M _ _ _ _ hk2
              _ = U[((r + 1) + 1) % U.length]'(Nat.mod_lt _ (by omega)) :=
                  hM_next_shift (r + 1) (by omega) hr_last _ _
              _ = U[(r + 2) % U.length]'(Nat.mod_lt _ (by omega)) := hGetEq U _ _ _ _ hr2_eq
          rw [hv0, hv1, hv2]
          exact hAdjU ⟨r, hr_ltU⟩
        · have hr_eq : r = m - 1 := by omega
          have hk_eq : r0 + 1 + 1 = m := by omega
          have hm1U : m - 1 < U.length := by omega
          have hv0 : M[r0 + 1 + 1]'hk_lt = U[m - 1]'hm1U := by
            calc M[r0 + 1 + 1]'hk_lt = M[(m - 1) + 1]'(by omega) :=
                  hGetEq M _ _ _ _ (by omega)
              _ = U[m - 1]'hm1U := hM_get_shift (m - 1) (by omega) (by omega) hm1U
          have hv1 : M[(r0 + 1 + 1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) = A := by
            have hm0 : (r0 + 1 + 1 + 1) % M.length = 0 := by
              rw [hM_len, show r0 + 1 + 1 + 1 = m + 1 by omega, Nat.mod_self]
            calc M[(r0 + 1 + 1 + 1) % M.length]'(Nat.mod_lt _ hM_pos)
                = M[0]'hM_pos := hGetEq M _ _ _ _ hm0
              _ = A := rfl
          have hv2 : M[(r0 + 1 + 1 + 2) % M.length]'(Nat.mod_lt _ hM_pos) = B := by
            have hm1 : (r0 + 1 + 1 + 2) % M.length = 1 := by
              rw [hM_len, show r0 + 1 + 1 + 2 = 1 + (m + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            calc M[(r0 + 1 + 1 + 2) % M.length]'(Nat.mod_lt _ hM_pos)
                = M[1]'(by omega) := hGetEq M _ _ _ _ hm1
              _ = B := rfl
          rw [hv0, hv1, hv2]
          rintro p ⟨hpLast, hpAB⟩
          have hpInHull : p ∈ convexHull ℝ ({A, B, C} : Set R3) := hAB_sub hpAB
          have hLastNext : U[(m - 1 + 1) % U.length]'(Nat.mod_lt _ (by omega)) = A := by
            have hmod0 : (m - 1 + 1) % U.length = 0 := by
              rw [hU_len, show m - 1 + 1 = m by omega, Nat.mod_self]
            calc U[(m - 1 + 1) % U.length]'(Nat.mod_lt _ (by omega))
                = U[0]'(by omega) := hGetEq U _ _ _ _ hmod0
              _ = A := rfl
          have hpLastU : p ∈ segment ℝ (U[m - 1]'hm1U)
              (U[(m - 1 + 1) % U.length]'(Nat.mod_lt _ (by omega))) := by
            simpa only [hLastNext] using hpLast
          have hpInEdge : p ∈ plEdgeUnion U :=
            Set.mem_iUnion.mpr ⟨⟨m - 1, hm1U⟩, hpLastU⟩
          have hpAC : p ∈ segment ℝ A C := by
            rw [← hEmptyU]
            exact ⟨hpInEdge, hpInHull⟩
          have hLastNext2 : U[(m - 1 + 2) % U.length]'(Nat.mod_lt _ (by omega)) = C := by
            have hmod1 : (m - 1 + 2) % U.length = 1 := by
              rw [hU_len, show m - 1 + 2 = 1 + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            calc U[(m - 1 + 2) % U.length]'(Nat.mod_lt _ (by omega))
                = U[1]'(by omega) := hGetEq U _ _ _ _ hmod1
              _ = C := rfl
          have hSubLast := hAdjU ⟨m - 1, hm1U⟩
          dsimp only at hSubLast
          rw [hLastNext, hLastNext2] at hSubLast
          exact hSubLast ⟨hpLast, hpAC⟩
    · have hCase0 : ∀ (j : Fin M.length),
          (0 : ℕ) ≠ j.val → (0 + 1) % M.length ≠ j.val → (j.val + 1) % M.length ≠ 0 →
          Disjoint
            (segment ℝ (M[0]'hM_pos) (M[(0 + 1) % M.length]'(Nat.mod_lt _ hM_pos)))
            (segment ℝ (M[j.val]'j.isLt) (M[(j.val + 1) % M.length]'(Nat.mod_lt _ hM_pos))) := by
        intro j h0j h01j hj10
        have hm01 : (0 + 1) % M.length = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm01] at h01j
        have hj_not_m : j.val ≠ m := by
          intro hjm
          apply hj10
          rw [show j.val + 1 = M.length by omega, Nat.mod_self]
        have hj_ge2 : 2 ≤ j.val := by omega
        have hj_lt_m : j.val < m := by have := j.isLt; omega
        let r : ℕ := j.val - 1
        have hr1 : 1 ≤ r := by omega
        have hr_lt : r < m - 1 := by omega
        have hr_ltU : r < U.length := by omega
        have hj_eq : j.val = r + 1 := by omega
        have hM0 : M[0]'hM_pos = A := rfl
        have hM1 : M[(0 + 1) % M.length]'(Nat.mod_lt _ hM_pos) = B := by
          calc M[(0 + 1) % M.length]'(Nat.mod_lt _ hM_pos)
              = M[1]'(by omega) := hGetEq M _ _ _ _ hm01
            _ = B := rfl
        have hMj0 : M[j.val]'j.isLt = U[r]'hr_ltU := by
          calc M[j.val]'j.isLt = M[r + 1]'(by omega) := hGetEq M _ _ _ _ hj_eq
            _ = U[r]'hr_ltU := hM_get_shift r hr1 (by omega) hr_ltU
        have hMj1 : M[(j.val + 1) % M.length]'(Nat.mod_lt _ hM_pos) =
            U[(r + 1) % U.length]'(Nat.mod_lt _ (by omega)) := by
          have hj1_eq : (j.val + 1) % M.length = (r + 1 + 1) % M.length := by rw [hj_eq]
          calc M[(j.val + 1) % M.length]'(Nat.mod_lt _ hM_pos)
              = M[(r + 1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) := hGetEq M _ _ _ _ hj1_eq
            _ = U[(r + 1) % U.length]'(Nat.mod_lt _ (by omega)) :=
                hM_next_shift r hr1 (by omega) _ _
        rw [hM0, hM1, hMj0, hMj1, Set.disjoint_left]
        intro p hpAB hpEr
        have hpAC : p ∈ segment ℝ A C := by
          rw [← hEmptyU]
          exact ⟨Set.mem_iUnion.mpr ⟨⟨r, hr_ltU⟩, hpEr⟩, hAB_sub hpAB⟩
        have hU0 : U[0]'(by omega) = A := rfl
        have hU1 : U[(0 + 1) % U.length]'(Nat.mod_lt _ (by omega)) = C := by
          have hm1 : (0 + 1) % U.length = 1 := Nat.mod_eq_of_lt (by omega)
          calc U[(0 + 1) % U.length]'(Nat.mod_lt _ (by omega))
              = U[1]'(by omega) := hGetEq U _ _ _ _ hm1
            _ = C := rfl
        have hpE0 : p ∈ segment ℝ (U[0]'(by omega))
            (U[(0 + 1) % U.length]'(Nat.mod_lt _ (by omega))) := by
          simpa only [hU0, hU1] using hpAC
        by_cases hr_eq1 : r = 1
        · have hSub0 := hAdjU ⟨0, by omega⟩
          dsimp only at hSub0
          have h01_eq1 : (0 + 1) % U.length = 1 := Nat.mod_eq_of_lt (by omega)
          have hpEr' : p ∈ segment ℝ (U[(0 + 1) % U.length]'(Nat.mod_lt _ (by omega)))
              (U[(0 + 2) % U.length]'(Nat.mod_lt _ (by omega))) := by
            have hv0 : U[r]'hr_ltU = U[(0 + 1) % U.length]'(Nat.mod_lt _ (by omega)) :=
              hGetEq U _ _ _ _ (hr_eq1.trans h01_eq1.symm)
            have hv1 : U[(r + 1) % U.length]'(Nat.mod_lt _ (by omega)) =
                U[(0 + 2) % U.length]'(Nat.mod_lt _ (by omega)) :=
              hGetEq U _ _ _ _ (by rw [hr_eq1])
            simpa only [hv0, hv1] using hpEr
          have hpC : p = C := by
            have hpMem := hSub0 ⟨hpE0, hpEr'⟩
            rw [hU1, Set.mem_singleton_iff] at hpMem
            exact hpMem
          exact hC_not_AB (hpC ▸ hpAB)
        · have h0r : (0 : ℕ) ≠ r := by omega
          have h01r : (0 + 1) % U.length ≠ r := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have hr10 : (r + 1) % U.length ≠ 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          exact Set.disjoint_left.mp (hDisjU ⟨0, by omega⟩ ⟨r, hr_ltU⟩ h0r h01r hr10) hpE0 hpEr
      have hCase1 : ∀ (j : Fin M.length),
          j.val ≠ 0 → (1 : ℕ) ≠ j.val → (1 + 1) % M.length ≠ j.val → (j.val + 1) % M.length ≠ 1 →
          Disjoint
            (segment ℝ (M[1]'(by omega)) (M[(1 + 1) % M.length]'(Nat.mod_lt _ hM_pos)))
            (segment ℝ (M[j.val]'j.isLt) (M[(j.val + 1) % M.length]'(Nat.mod_lt _ hM_pos))) := by
        intro j hj0 h1j h12j _
        have hm12 : (1 + 1) % M.length = 2 := Nat.mod_eq_of_lt (by omega)
        rw [hm12] at h12j
        have hj_ge3 : 3 ≤ j.val := by omega
        let r : ℕ := j.val - 1
        have hr2 : 2 ≤ r := by omega
        have hr_lt : r < m := by have := j.isLt; omega
        have hr_ltU : r < U.length := by omega
        have hj_eq : j.val = r + 1 := by omega
        have hM1 : M[1]'(by omega) = B := rfl
        have hM2 : M[(1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) = C := by
          calc M[(1 + 1) % M.length]'(Nat.mod_lt _ hM_pos)
              = M[2]'(by omega) := hGetEq M _ _ _ _ hm12
            _ = C := rfl
        have hMj0 : M[j.val]'j.isLt = U[r]'hr_ltU := by
          calc M[j.val]'j.isLt = M[r + 1]'(by omega) := hGetEq M _ _ _ _ hj_eq
            _ = U[r]'hr_ltU := hM_get_shift r (by omega) (by omega) hr_ltU
        have hMj1 : M[(j.val + 1) % M.length]'(Nat.mod_lt _ hM_pos) =
            U[(r + 1) % U.length]'(Nat.mod_lt _ (by omega)) := by
          have hj1_eq : (j.val + 1) % M.length = (r + 1 + 1) % M.length := by rw [hj_eq]
          calc M[(j.val + 1) % M.length]'(Nat.mod_lt _ hM_pos)
              = M[(r + 1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) := hGetEq M _ _ _ _ hj1_eq
            _ = U[(r + 1) % U.length]'(Nat.mod_lt _ (by omega)) :=
                hM_next_shift r (by omega) hr_lt _ _
        rw [hM1, hM2, hMj0, hMj1, Set.disjoint_left]
        intro p hpBC hpEr
        have hpAC : p ∈ segment ℝ A C := by
          rw [← hEmptyU]
          exact ⟨Set.mem_iUnion.mpr ⟨⟨r, hr_ltU⟩, hpEr⟩, hBC_sub hpBC⟩
        have hU0 : U[0]'(by omega) = A := rfl
        have hU1 : U[(0 + 1) % U.length]'(Nat.mod_lt _ (by omega)) = C := by
          have hm1 : (0 + 1) % U.length = 1 := Nat.mod_eq_of_lt (by omega)
          calc U[(0 + 1) % U.length]'(Nat.mod_lt _ (by omega))
              = U[1]'(by omega) := hGetEq U _ _ _ _ hm1
            _ = C := rfl
        have hpE0 : p ∈ segment ℝ (U[0]'(by omega))
            (U[(0 + 1) % U.length]'(Nat.mod_lt _ (by omega))) := by
          simpa only [hU0, hU1] using hpAC
        by_cases hr_last : r = m - 1
        · have hm1U : m - 1 < U.length := by omega
          have hModLast1 : (m - 1 + 1) % U.length = 0 := by
            rw [hU_len, show m - 1 + 1 = m by omega, Nat.mod_self]
          have hModLast2 : (m - 1 + 2) % U.length = 1 := by
            rw [hU_len, show m - 1 + 2 = 1 + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hpErLast : p ∈ segment ℝ (U[m - 1]'hm1U)
              (U[(m - 1 + 1) % U.length]'(Nat.mod_lt _ (by omega))) := by
            have hv0 : U[r]'hr_ltU = U[m - 1]'hm1U := hGetEq U _ _ _ _ hr_last
            have hv1 : U[(r + 1) % U.length]'(Nat.mod_lt _ (by omega)) =
                U[(m - 1 + 1) % U.length]'(Nat.mod_lt _ (by omega)) :=
              hGetEq U _ _ _ _ (by rw [hr_last])
            simpa only [hv0, hv1] using hpEr
          have hpE0' : p ∈ segment ℝ (U[(m - 1 + 1) % U.length]'(Nat.mod_lt _ (by omega)))
              (U[(m - 1 + 2) % U.length]'(Nat.mod_lt _ (by omega))) := by
            have hv0 : U[(m - 1 + 1) % U.length]'(Nat.mod_lt _ (by omega)) = U[0]'(by omega) :=
              hGetEq U _ _ _ _ hModLast1
            have hv1 : U[(m - 1 + 2) % U.length]'(Nat.mod_lt _ (by omega)) = C := by
              calc U[(m - 1 + 2) % U.length]'(Nat.mod_lt _ (by omega))
                  = U[1]'(by omega) := hGetEq U _ _ _ _ hModLast2
                _ = C := rfl
            simpa only [hv0, hv1, hU0] using hpAC
          have hpMem := hAdjU ⟨m - 1, hm1U⟩ ⟨hpErLast, hpE0'⟩
          have hUA : U[(m - 1 + 1) % U.length]'(Nat.mod_lt _ (by omega)) = A := by
            calc U[(m - 1 + 1) % U.length]'(Nat.mod_lt _ (by omega))
                = U[0]'(by omega) := hGetEq U _ _ _ _ hModLast1
              _ = A := rfl
          rw [hUA, Set.mem_singleton_iff] at hpMem
          exact hA_not_BC (hpMem ▸ hpBC)
        · have h0r : (0 : ℕ) ≠ r := by omega
          have h01r : (0 + 1) % U.length ≠ r := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have hr10 : (r + 1) % U.length ≠ 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          exact Set.disjoint_left.mp (hDisjU ⟨0, by omega⟩ ⟨r, hr_ltU⟩ h0r h01r hr10) hpE0 hpEr
      intro i j hij hi1j hj1i
      by_cases hi0 : i.val = 0
      · have hdi := hCase0 j (by omega) (by simpa only [hi0] using hi1j) (by simpa only [hi0] using hj1i)
        have hv0 : M[i.val]'i.isLt = M[0]'hM_pos := hGetEq M _ _ _ _ hi0
        have hv1 : M[(i.val + 1) % M.length]'(Nat.mod_lt _ hM_pos) =
            M[(0 + 1) % M.length]'(Nat.mod_lt _ hM_pos) := hGetEq M _ _ _ _ (by rw [hi0])
        simpa only [hv0, hv1] using hdi
      · by_cases hj0 : j.val = 0
        · have hdj := hCase0 i (by omega) (by simpa only [hj0] using hj1i) (by simpa only [hj0] using hi1j)
          have hv0 : M[j.val]'j.isLt = M[0]'hM_pos := hGetEq M _ _ _ _ hj0
          have hv1 : M[(j.val + 1) % M.length]'(Nat.mod_lt _ hM_pos) =
              M[(0 + 1) % M.length]'(Nat.mod_lt _ hM_pos) := hGetEq M _ _ _ _ (by rw [hj0])
          simpa only [hv0, hv1] using hdj.symm
        · by_cases hi1 : i.val = 1
          · have hdi := hCase1 j hj0 (by omega) (by simpa only [hi1] using hi1j) (by simpa only [hi1] using hj1i)
            have hv0 : M[i.val]'i.isLt = M[1]'(by omega) := hGetEq M _ _ _ _ hi1
            have hv1 : M[(i.val + 1) % M.length]'(Nat.mod_lt _ hM_pos) =
                M[(1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) := hGetEq M _ _ _ _ (by rw [hi1])
            simpa only [hv0, hv1] using hdi
          · by_cases hj1 : j.val = 1
            · have hdj := hCase1 i hi0 (by omega) (by simpa only [hj1] using hj1i) (by simpa only [hj1] using hi1j)
              have hv0 : M[j.val]'j.isLt = M[1]'(by omega) := hGetEq M _ _ _ _ hj1
              have hv1 : M[(j.val + 1) % M.length]'(Nat.mod_lt _ hM_pos) =
                  M[(1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) := hGetEq M _ _ _ _ (by rw [hj1])
              simpa only [hv0, hv1] using hdj.symm
            · let r₁ : ℕ := i.val - 1
              let r₂ : ℕ := j.val - 1
              have hr₁_ge1 : 1 ≤ r₁ := by omega
              have hr₂_ge1 : 1 ≤ r₂ := by omega
              have hr₁_lt : r₁ < m := by have := i.isLt; omega
              have hr₂_lt : r₂ < m := by have := j.isLt; omega
              have hr₁_ltU : r₁ < U.length := by omega
              have hr₂_ltU : r₂ < U.length := by omega
              have hi_eq : i.val = r₁ + 1 := by omega
              have hj_eq : j.val = r₂ + 1 := by omega
              have hMi0 : M[i.val]'i.isLt = U[r₁]'hr₁_ltU := by
                calc M[i.val]'i.isLt = M[r₁ + 1]'(by omega) := hGetEq M _ _ _ _ hi_eq
                  _ = U[r₁]'hr₁_ltU := hM_get_shift r₁ hr₁_ge1 (by omega) hr₁_ltU
              have hMi1 : M[(i.val + 1) % M.length]'(Nat.mod_lt _ hM_pos) =
                  U[(r₁ + 1) % U.length]'(Nat.mod_lt _ (by omega)) := by
                have hk1 : (i.val + 1) % M.length = (r₁ + 1 + 1) % M.length := by rw [hi_eq]
                calc M[(i.val + 1) % M.length]'(Nat.mod_lt _ hM_pos)
                    = M[(r₁ + 1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) := hGetEq M _ _ _ _ hk1
                  _ = U[(r₁ + 1) % U.length]'(Nat.mod_lt _ (by omega)) :=
                      hM_next_shift r₁ hr₁_ge1 hr₁_lt _ _
              have hMj0 : M[j.val]'j.isLt = U[r₂]'hr₂_ltU := by
                calc M[j.val]'j.isLt = M[r₂ + 1]'(by omega) := hGetEq M _ _ _ _ hj_eq
                  _ = U[r₂]'hr₂_ltU := hM_get_shift r₂ hr₂_ge1 (by omega) hr₂_ltU
              have hMj1 : M[(j.val + 1) % M.length]'(Nat.mod_lt _ hM_pos) =
                  U[(r₂ + 1) % U.length]'(Nat.mod_lt _ (by omega)) := by
                have hk1 : (j.val + 1) % M.length = (r₂ + 1 + 1) % M.length := by rw [hj_eq]
                calc M[(j.val + 1) % M.length]'(Nat.mod_lt _ hM_pos)
                    = M[(r₂ + 1 + 1) % M.length]'(Nat.mod_lt _ hM_pos) := hGetEq M _ _ _ _ hk1
                  _ = U[(r₂ + 1) % U.length]'(Nat.mod_lt _ (by omega)) :=
                      hM_next_shift r₂ hr₂_ge1 hr₂_lt _ _
              rw [hMi0, hMi1, hMj0, hMj1]
              have hr12_ne : r₁ ≠ r₂ := by omega
              have hr1_next_ne : (r₁ + 1) % U.length ≠ r₂ := by
                rw [hU_len, hMod2 m (r₁ + 1) hm_pos (by omega)]
                split_ifs with hlt
                · intro heq
                  apply hi1j
                  rw [hi_eq, hj_eq, Nat.mod_eq_of_lt (by omega)]
                  omega
                · omega
              have hr2_next_ne : (r₂ + 1) % U.length ≠ r₁ := by
                rw [hU_len, hMod2 m (r₂ + 1) hm_pos (by omega)]
                split_ifs with hlt
                · intro heq
                  apply hj1i
                  rw [hi_eq, hj_eq, Nat.mod_eq_of_lt (by omega)]
                  omega
                · omega
              exact hDisjU ⟨r₁, hr₁_ltU⟩ ⟨r₂, hr₂_ltU⟩ hr12_ne hr1_next_ne hr2_next_ne
  
  let W : List R3 := u₀ :: b :: u₂ :: rest
  let W_mid : List R3 := u₀ :: b' :: b :: u₂ :: rest
  let W' : List R3 := u₀ :: b' :: u₂ :: rest
  let n : ℕ := W.length
  have hW_len : W.length = n := rfl
  have hn3 : 3 ≤ n := by simp [W, n]
  have hn_pos : 0 < n := by omega
  have hW'_len : W'.length = n := by simp [W', W, n]
  have hLenW' : 3 ≤ W'.length := by omega
  have hLenMid : 3 ≤ W_mid.length := by simp [W_mid]
  obtain ⟨hImgW, hSimpIffW⟩ := hPolyBridge W hn3
  obtain ⟨hImgMid, hSimpIffMid⟩ := hPolyBridge W_mid hLenMid
  obtain ⟨hImgW', hSimpIffW'⟩ := hPolyBridge W' hLenW'
  
  have hVertsW : ∀ v ∈ W, v ∈ closedCube3 R := by
    rw [← hCubeEdgeIff W, ← hImgW]
    exact hInCubeW
  have hu₀Cube : u₀ ∈ closedCube3 R := hVertsW u₀ (by simp [W])
  have hbCube : b ∈ closedCube3 R := hVertsW b (by simp [W])
  have hu₂Cube : u₂ ∈ closedCube3 R := hVertsW u₂ (by simp [W])
  have hRestCube : ∀ v ∈ rest, v ∈ closedCube3 R :=
    fun v hv => hVertsW v (by simp [W, hv])
  have hInCubeMid : plPolyImage W_mid ⊆ closedCube3 R := by
    rw [hImgMid, hCubeEdgeIff W_mid]
    intro v hv
    simp only [W_mid, List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | rfl | hv_rest
    · exact hu₀Cube
    · exact hb'Cube
    · exact hbCube
    · exact hu₂Cube
    · exact hRestCube v hv_rest
  have hInCubeW' : plPolyImage W' ⊆ closedCube3 R := by
    rw [hImgW', hCubeEdgeIff W']
    intro v hv
    simp only [W', List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv_rest
    · exact hu₀Cube
    · exact hb'Cube
    · exact hu₂Cube
    · exact hRestCube v hv_rest
  
  have hW'_agree : ∀ (k : ℕ), k ≠ 1 → ∀ (hk' : k < W'.length) (hk : k < W.length),
      W'[k]'hk' = W[k]'hk := by
    intro k hne hk' hk
    rcases k with _ | _ | k2
    · rfl
    · exact False.elim (hne rfl)
    · rfl
  
  have hSegW : SegmentSimple W := hSimpIffW.mp hSimpleW
  rcases hSegW with ⟨_, hNeW, hAdjW, hDisjW⟩
  have hMod01W : (0 + 1) % W.length = 1 := Nat.mod_eq_of_lt (by omega)
  have hMod02W : (0 + 2) % W.length = 2 := Nat.mod_eq_of_lt (by omega)
  have hMod11W : (1 + 1) % W.length = 2 := Nat.mod_eq_of_lt (by omega)
  have hu₀_ne_b : u₀ ≠ b := by
    have h0 := hNeW ⟨0, hn_pos⟩
    dsimp only at h0
    have hv1 : W[(0 + 1) % W.length]'(Nat.mod_lt _ hn_pos) = b := by
      calc W[(0 + 1) % W.length]'(Nat.mod_lt _ hn_pos)
          = W[1]'(by omega) := hGetEq W _ _ _ _ hMod01W
        _ = b := rfl
    rw [hv1] at h0
    exact h0
  have hb_ne_u₂ : b ≠ u₂ := by
    have h1 := hNeW ⟨1, by omega⟩
    dsimp only at h1
    have hv2 : W[(1 + 1) % W.length]'(Nat.mod_lt _ hn_pos) = u₂ := by
      calc W[(1 + 1) % W.length]'(Nat.mod_lt _ hn_pos)
          = W[2]'(by omega) := hGetEq W _ _ _ _ hMod11W
        _ = u₂ := rfl
    rw [hv2] at h1
    exact h1
  have hAdj01W : segment ℝ u₀ b ∩ segment ℝ b u₂ ⊆ {b} := by
    have h0 := hAdjW ⟨0, hn_pos⟩
    dsimp only at h0
    have hv0 : W[0]'hn_pos = u₀ := rfl
    have hv1 : W[(0 + 1) % W.length]'(Nat.mod_lt _ hn_pos) = b := by
      calc W[(0 + 1) % W.length]'(Nat.mod_lt _ hn_pos)
          = W[1]'(by omega) := hGetEq W _ _ _ _ hMod01W
        _ = b := rfl
    have hv2 : W[(0 + 2) % W.length]'(Nat.mod_lt _ hn_pos) = u₂ := by
      calc W[(0 + 2) % W.length]'(Nat.mod_lt _ hn_pos)
          = W[2]'(by omega) := hGetEq W _ _ _ _ hMod02W
        _ = u₂ := rfl
    simpa only [hv0, hv1, hv2] using h0
  have hu₀_not_bu₂ : u₀ ∉ segment ℝ b u₂ := by
    intro hu₀_in
    have hMem := hAdj01W ⟨left_mem_segment ℝ u₀ b, hu₀_in⟩
    rw [Set.mem_singleton_iff] at hMem
    exact hu₀_ne_b hMem
  have h3_lt_W : 3 % W.length < W.length := Nat.mod_lt _ hn_pos
  have hn1_lt_W : W.length - 1 < W.length := by omega
  have hAdj12W : segment ℝ b u₂ ∩ segment ℝ u₂ (W[3 % W.length]'h3_lt_W) ⊆ {u₂} := by
    have h1 := hAdjW ⟨1, by omega⟩
    dsimp only at h1
    have hv1 : W[1]'(by omega) = b := rfl
    have hv2 : W[(1 + 1) % W.length]'(Nat.mod_lt _ hn_pos) = u₂ := by
      calc W[(1 + 1) % W.length]'(Nat.mod_lt _ hn_pos)
          = W[2]'(by omega) := hGetEq W _ _ _ _ hMod11W
        _ = u₂ := rfl
    have hv3 : W[(1 + 2) % W.length]'(Nat.mod_lt _ hn_pos) = W[3 % W.length]'h3_lt_W := rfl
    simpa only [hv1, hv2, hv3] using h1
  have hAdjLastW : segment ℝ (W[W.length - 1]'hn1_lt_W) u₀ ∩ segment ℝ u₀ b ⊆ {u₀} := by
    have hLast := hAdjW ⟨W.length - 1, hn1_lt_W⟩
    dsimp only at hLast
    have hm0 : (W.length - 1 + 1) % W.length = 0 := by
      rw [hW_len, show n - 1 + 1 = n by omega, Nat.mod_self]
    have hm1 : (W.length - 1 + 2) % W.length = 1 := by
      rw [hW_len, show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hv0 : W[(W.length - 1 + 1) % W.length]'(Nat.mod_lt _ hn_pos) = u₀ := by
      calc W[(W.length - 1 + 1) % W.length]'(Nat.mod_lt _ hn_pos)
          = W[0]'hn_pos := hGetEq W _ _ _ _ hm0
        _ = u₀ := rfl
    have hv1 : W[(W.length - 1 + 2) % W.length]'(Nat.mod_lt _ hn_pos) = b := by
      calc W[(W.length - 1 + 2) % W.length]'(Nat.mod_lt _ hn_pos)
          = W[1]'(by omega) := hGetEq W _ _ _ _ hm1
        _ = b := rfl
    simpa only [hv0, hv1] using hLast
  
  have hNonCol1 : ¬ Collinear ℝ ({u₀, b', b} : Set R3) :=
    hNonCol u₀ b u₂ b' hu₀_ne_b hAv1
  have hu₀_ne_b' : u₀ ≠ b' := by
    intro hEq
    apply hNonCol1
    have hS : ({u₀, b', b} : Set R3) = {b', b} := by rw [hEq]; ext x; simp
    rw [hS]
    exact collinear_pair ℝ b' b
  have hAv1_perm : b' ∉ affineSpan ℝ ({b, u₂, u₀} : Set R3) := by
    have hS : ({b, u₂, u₀} : Set R3) = {u₀, b, u₂} := by ext x; simp; tauto
    rw [hS]
    exact hAv1
  have hNonCol2 : ¬ Collinear ℝ ({b', b, u₂} : Set R3) := by
    have hNC := hNonCol b u₂ u₀ b' hb_ne_u₂ hAv1_perm
    have hS : ({b', b, u₂} : Set R3) = {b, b', u₂} := by ext x; simp; tauto
    rw [hS]
    exact hNC
  have hb'_ne_u₂ : b' ≠ u₂ := by
    intro hEq
    apply hNonCol2
    have hS : ({b', b, u₂} : Set R3) = {b, u₂} := by rw [hEq]; ext x; simp
    rw [hS]
    exact collinear_pair ℝ b u₂
  let Δ₁ : Set R3 := convexHull ℝ ({u₀, b', b} : Set R3)
  let Δ₂ : Set R3 := convexHull ℝ ({b', b, u₂} : Set R3)
  have hApex : segment ℝ u₀ b' ∩ Δ₂ ⊆ {b'} :=
    hApexIsolate u₀ b b' u₂ hu₀_not_bu₂ hAv1
  have hb'u₂_sub_Δ₂ : segment ℝ b' u₂ ⊆ Δ₂ :=
    segment_subset_convexHull (by simp) (by simp)
  have hu₀b'_sub_Δ₁ : segment ℝ u₀ b' ⊆ Δ₁ :=
    segment_subset_convexHull (by simp) (by simp)
  have hu₀b_sub_Δ₁ : segment ℝ u₀ b ⊆ Δ₁ :=
    segment_subset_convexHull (by simp) (by simp)
  have hSeg01' : segment ℝ u₀ b' ∩ segment ℝ b' u₂ ⊆ {b'} :=
    fun p ⟨hp1, hp2⟩ => hApex ⟨hp1, hb'u₂_sub_Δ₂ hp2⟩
  
  have hLast_inter_Δ₁ : segment ℝ (W[W.length - 1]'hn1_lt_W) u₀ ∩ Δ₁ ⊆ segment ℝ u₀ b := by
    rintro p ⟨hpSeg, hpHull⟩
    have hAv2_perm : b' ∉ affineSpan ℝ ({u₀, b, W[W.length - 1]'hn1_lt_W} : Set R3) := by
      have hS : ({u₀, b, W[W.length - 1]'hn1_lt_W} : Set R3) =
          {W[W.length - 1]'hn1_lt_W, u₀, b} := by ext x; simp; tauto
      rw [hS]
      exact hAv2 hn1_lt_W
    have hpSpan : p ∈ affineSpan ℝ ({u₀, b, W[W.length - 1]'hn1_lt_W} : Set R3) :=
      hSegSubSpan _ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)) hpSeg
    exact hHullInterSpan u₀ b (W[W.length - 1]'hn1_lt_W) b' p hAv2_perm hpHull hpSpan
  have hSegLast' : segment ℝ (W[W.length - 1]'hn1_lt_W) u₀ ∩ segment ℝ u₀ b' ⊆ {u₀} :=
    fun p ⟨hp1, hp2⟩ => hAdjLastW ⟨hp1, hLast_inter_Δ₁ ⟨hp1, hu₀b'_sub_Δ₁ hp2⟩⟩
  have hNonAdj1_Δ₁ : ∀ (j : ℕ), 2 ≤ j → ∀ (hj1 : j + 1 < W.length) (hj : j < W.length),
      Disjoint Δ₁ (segment ℝ (W[j]'hj) (W[j + 1]'hj1)) := by
    intro j hj2 hj1 hj
    rw [Set.disjoint_left]
    intro p hpHull hpSeg
    obtain ⟨q, hqSeg, hdist⟩ := hHullDist u₀ b' b p hpHull
    have hlt := hSep1 j hj2 hj1 hj q hqSeg p hpSeg
    rw [norm_sub_rev] at hdist
    linarith
  have hEmpty1Edge : plEdgeUnion W ∩ Δ₁ = segment ℝ u₀ b := by
    apply Set.Subset.antisymm
    · rintro p ⟨hpUnion, hpHull⟩
      rcases Set.mem_iUnion.mp hpUnion with ⟨idx, hpSeg⟩
      rcases hidx : idx.val with _ | _ | r0
      · have hv0 : W[idx.val]'idx.isLt = u₀ := by
          calc W[idx.val]'idx.isLt = W[0]'hn_pos := hGetEq W _ _ _ _ hidx
            _ = u₀ := rfl
        have hv1 : W[(idx.val + 1) % W.length]'(Nat.mod_lt _ hn_pos) = b := by
          have hm1 : (idx.val + 1) % W.length = 1 := by rw [hidx]; exact hMod01W
          calc W[(idx.val + 1) % W.length]'(Nat.mod_lt _ hn_pos)
              = W[1]'(by omega) := hGetEq W _ _ _ _ hm1
            _ = b := rfl
        simpa only [hv0, hv1] using hpSeg
      · have hv1 : W[idx.val]'idx.isLt = b := by
          calc W[idx.val]'idx.isLt = W[1]'(by omega) := hGetEq W _ _ _ _ hidx
            _ = b := rfl
        have hv2 : W[(idx.val + 1) % W.length]'(Nat.mod_lt _ hn_pos) = u₂ := by
          have hm2 : (idx.val + 1) % W.length = 2 := by rw [hidx]; exact hMod11W
          calc W[(idx.val + 1) % W.length]'(Nat.mod_lt _ hn_pos)
              = W[2]'(by omega) := hGetEq W _ _ _ _ hm2
            _ = u₂ := rfl
        rw [hv1, hv2] at hpSeg
        have hpSpan : p ∈ affineSpan ℝ ({u₀, b, u₂} : Set R3) :=
          hSegSubSpan _ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)) hpSeg
        exact hHullInterSpan u₀ b u₂ b' p hAv1 hpHull hpSpan
      · by_cases hlt : idx.val + 1 < W.length
        · have hv1 : W[(idx.val + 1) % W.length]'(Nat.mod_lt _ hn_pos) = W[idx.val + 1]'hlt :=
            hGetEq W _ _ _ _ (Nat.mod_eq_of_lt hlt)
          rw [hv1] at hpSeg
          exact False.elim
            (Set.disjoint_left.mp (hNonAdj1_Δ₁ idx.val (by omega) hlt idx.isLt) hpHull hpSeg)
        · have hidx_last : idx.val = W.length - 1 := by have := idx.isLt; omega
          have hm0 : (idx.val + 1) % W.length = 0 := by
            rw [hidx_last]
            change (n - 1 + 1) % n = 0
            rw [show n - 1 + 1 = n by omega, Nat.mod_self]
          have hv0 : W[idx.val]'idx.isLt = W[W.length - 1]'hn1_lt_W :=
            hGetEq W _ _ _ _ hidx_last
          have hv1 : W[(idx.val + 1) % W.length]'(Nat.mod_lt _ hn_pos) = u₀ := by
            calc W[(idx.val + 1) % W.length]'(Nat.mod_lt _ hn_pos)
                = W[0]'hn_pos := hGetEq W _ _ _ _ hm0
              _ = u₀ := rfl
          rw [hv0, hv1] at hpSeg
          exact hLast_inter_Δ₁ ⟨hpSeg, hpHull⟩
    · intro p hp
      refine ⟨Set.mem_iUnion.mpr ⟨⟨0, hn_pos⟩, ?_⟩, hu₀b_sub_Δ₁ hp⟩
      have hv0 : W[0]'hn_pos = u₀ := rfl
      have hv1 : W[(0 + 1) % W.length]'(Nat.mod_lt _ hn_pos) = b := by
        calc W[(0 + 1) % W.length]'(Nat.mod_lt _ hn_pos)
            = W[1]'(by omega) := hGetEq W _ _ _ _ hMod01W
          _ = b := rfl
      simpa only [hv0, hv1] using hp
  have hEmpty1Poly : plPolyImage W ∩ Δ₁ = segment ℝ u₀ b := by
    rw [hImgW]
    exact hEmpty1Edge
  have hSimpleMid : IsSimplePoly W_mid :=
    hSimpIffMid.mpr (hHeadExpand u₀ b' b (u₂ :: rest) ⟨hn3, hNeW, hAdjW, hDisjW⟩ hNonCol1 hEmpty1Edge)
  have hExp1 : ElementaryTriangleExpand W W_mid :=
    ⟨[], u₀, b', b, u₂ :: rest, rfl, rfl, hNonCol1, hEmpty1Poly⟩
  have hStep1 : CubePLStep R W W_mid :=
    ⟨hSimpleW, hSimpleMid, hInCubeW, hInCubeMid, Or.inr (Or.inl hExp1)⟩
  
  have hEdge2_inter_Δ₂ : segment ℝ u₂ (W[3 % W.length]'h3_lt_W) ∩ Δ₂ ⊆ {u₂} := by
    rintro p ⟨hpSeg, hpHull⟩
    have hΔ₂_perm : p ∈ convexHull ℝ ({b, b', u₂} : Set R3) := by
      have hS : ({b, b', u₂} : Set R3) = {b', b, u₂} := by ext x; simp; tauto
      rw [hS]
      exact hpHull
    have hpSpan : p ∈ affineSpan ℝ ({b, u₂, W[3 % W.length]'h3_lt_W} : Set R3) :=
      hSegSubSpan _ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)) hpSeg
    have hp_bu₂ : p ∈ segment ℝ b u₂ :=
      hHullInterSpan b u₂ (W[3 % W.length]'h3_lt_W) b' p (hAv3 h3_lt_W) hΔ₂_perm hpSpan
    exact hAdj12W ⟨hp_bu₂, hpSeg⟩
  have hSeg12' : segment ℝ b' u₂ ∩ segment ℝ u₂ (W[3 % W.length]'h3_lt_W) ⊆ {u₂} :=
    fun p ⟨hp1, hp2⟩ => hEdge2_inter_Δ₂ ⟨hp2, hb'u₂_sub_Δ₂ hp1⟩
  have hNonAdj2_Δ₂ : ∀ (j : ℕ), 3 ≤ j → ∀ (hj : j < W.length)
      (hj1 : (j + 1) % W.length < W.length),
      Disjoint Δ₂ (segment ℝ (W[j]'hj) (W[(j + 1) % W.length]'hj1)) := by
    intro j hj3 hj hj1
    rw [Set.disjoint_left]
    intro p hpHull hpSeg
    have hpHull_perm : p ∈ convexHull ℝ ({u₂, b', b} : Set R3) := by
      have hS : ({u₂, b', b} : Set R3) = {b', b, u₂} := by ext x; simp; tauto
      rw [hS]
      exact hpHull
    obtain ⟨q, hqSeg, hdist⟩ := hHullDist u₂ b' b p hpHull_perm
    rw [segment_symm] at hqSeg
    have hlt := hSep2 j hj3 hj hj1 q hqSeg p hpSeg
    rw [norm_sub_rev] at hdist
    linarith
  have h3_ne1 : 3 % n ≠ 1 := by
    rw [hMod2 n 3 hn_pos (by omega)]
    split_ifs <;> omega
  have hModGe2_ne1 : ∀ (k : ℕ), 2 ≤ k → k < n → (k + 1) % n ≠ 1 := by
    intro k hk2 hkn
    rw [hMod2 n (k + 1) hn_pos (by omega)]
    split_ifs <;> omega
  have hW'_edge_ge2 : ∀ (k : ℕ), 2 ≤ k → ∀ (hk' : k < W'.length) (hk : k < W.length),
      segment ℝ (W'[k]'hk') (W'[(k + 1) % W'.length]'(Nat.mod_lt _ (by omega))) =
      segment ℝ (W[k]'hk) (W[(k + 1) % W.length]'(Nat.mod_lt _ hn_pos)) := by
    intro k hk2 hk' hk
    have hv0 : W'[k]'hk' = W[k]'hk := hW'_agree k (by omega) hk' hk
    have hk1_ne1 : (k + 1) % W'.length ≠ 1 := by
      rw [hW'_len]
      exact hModGe2_ne1 k hk2 (by omega)
    have hv1 : W'[(k + 1) % W'.length]'(Nat.mod_lt _ (by omega)) =
        W[(k + 1) % W.length]'(Nat.mod_lt _ hn_pos) := by
      calc W'[(k + 1) % W'.length]'(Nat.mod_lt _ (by omega))
          = W[(k + 1) % W'.length]'(by rw [hW'_len]; exact Nat.mod_lt _ (by omega)) :=
            hW'_agree ((k + 1) % W'.length) hk1_ne1 _ _
        _ = W[(k + 1) % W.length]'(Nat.mod_lt _ hn_pos) := hGetEq W _ _ _ _ (by rw [hW'_len, hW_len])
    rw [hv0, hv1]
  have hEmpty2Edge : plEdgeUnion W' ∩ Δ₂ = segment ℝ b' u₂ := by
    apply Set.Subset.antisymm
    · rintro p ⟨hpUnion, hpHull⟩
      rcases Set.mem_iUnion.mp hpUnion with ⟨⟨idx_val, hidx_lt⟩, hpSeg⟩
      dsimp only at hpSeg
      rcases idx_val with _ | _ | _ | r0
      · have hv0 : W'[0]'hidx_lt = u₀ := rfl
        have hv1 : W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = b' := by
          have hm1 : (0 + 1) % W'.length = 1 := Nat.mod_eq_of_lt (by omega)
          calc W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
              = W'[1]'(by omega) := hGetEq W' _ _ _ _ hm1
            _ = b' := rfl
        rw [hv0, hv1] at hpSeg
        have hp_b' : p = b' := Set.mem_singleton_iff.mp (hApex ⟨hpSeg, hpHull⟩)
        exact hp_b' ▸ left_mem_segment ℝ b' u₂
      · have hv1 : W'[1]'hidx_lt = b' := rfl
        have hv2 : W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = u₂ := by
          have hm2 : (1 + 1) % W'.length = 2 := Nat.mod_eq_of_lt (by omega)
          calc W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
              = W'[2]'(by omega) := hGetEq W' _ _ _ _ hm2
            _ = u₂ := rfl
        simpa only [hv1, hv2] using hpSeg
      · have hkW : 2 < W.length := by omega
        rw [hW'_edge_ge2 2 (le_refl 2) hidx_lt hkW] at hpSeg
        have hv0 : W[2]'hkW = u₂ := rfl
        have hv1 : W[(2 + 1) % W.length]'(Nat.mod_lt _ hn_pos) = W[3 % W.length]'h3_lt_W := rfl
        rw [hv0, hv1] at hpSeg
        have hp_u₂ : p = u₂ := Set.mem_singleton_iff.mp (hEdge2_inter_Δ₂ ⟨hpSeg, hpHull⟩)
        exact hp_u₂ ▸ right_mem_segment ℝ b' u₂
      · have hkW : r0 + 1 + 1 + 1 < W.length := by omega
        rw [hW'_edge_ge2 (r0 + 1 + 1 + 1) (by omega) hidx_lt hkW] at hpSeg
        exact False.elim
          (Set.disjoint_left.mp (hNonAdj2_Δ₂ (r0 + 1 + 1 + 1) (by omega) hkW _) hpHull hpSeg)
    · intro p hp
      refine ⟨Set.mem_iUnion.mpr ⟨⟨1, by omega⟩, ?_⟩, hb'u₂_sub_Δ₂ hp⟩
      have hv1 : W'[1]'(by omega) = b' := rfl
      have hv2 : W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = u₂ := by
        have hm2 : (1 + 1) % W'.length = 2 := Nat.mod_eq_of_lt (by omega)
        calc W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
            = W'[2]'(by omega) := hGetEq W' _ _ _ _ hm2
          _ = u₂ := rfl
      simpa only [hv1, hv2] using hp
  have hEmpty2Poly : plPolyImage W' ∩ Δ₂ = segment ℝ b' u₂ := by
    rw [hImgW']
    exact hEmpty2Edge
  
  have hSegW' : SegmentSimple W' := by
    refine ⟨hLenW', ?_, ?_, ?_⟩
    · rintro ⟨i_val, hi_lt⟩
      dsimp only
      rcases i_val with _ | _ | r0
      · have hv0 : W'[0]'hi_lt = u₀ := rfl
        have hv1 : W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = b' := by
          have hm1 : (0 + 1) % W'.length = 1 := Nat.mod_eq_of_lt (by omega)
          calc W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
              = W'[1]'(by omega) := hGetEq W' _ _ _ _ hm1
            _ = b' := rfl
        rw [hv0, hv1]
        exact hu₀_ne_b'
      · have hv1 : W'[1]'hi_lt = b' := rfl
        have hv2 : W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = u₂ := by
          have hm2 : (1 + 1) % W'.length = 2 := Nat.mod_eq_of_lt (by omega)
          calc W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
              = W'[2]'(by omega) := hGetEq W' _ _ _ _ hm2
            _ = u₂ := rfl
        rw [hv1, hv2]
        exact hb'_ne_u₂
      · have hiW : r0 + 1 + 1 < W.length := by omega
        have hv0 : W'[r0 + 1 + 1]'hi_lt = W[r0 + 1 + 1]'hiW :=
          hW'_agree (r0 + 1 + 1) (by omega) hi_lt hiW
        have hk1_ne1 : (r0 + 1 + 1 + 1) % W'.length ≠ 1 := by
          rw [hW'_len]; exact hModGe2_ne1 (r0 + 1 + 1) (by omega) (by omega)
        have hv1 : W'[(r0 + 1 + 1 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) =
            W[(r0 + 1 + 1 + 1) % W.length]'(Nat.mod_lt _ hn_pos) := by
          calc W'[(r0 + 1 + 1 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
              = W[(r0 + 1 + 1 + 1) % W'.length]'(by rw [hW'_len]; exact Nat.mod_lt _ (by omega)) :=
                hW'_agree _ hk1_ne1 _ _
            _ = W[(r0 + 1 + 1 + 1) % W.length]'(Nat.mod_lt _ hn_pos) :=
                hGetEq W _ _ _ _ (by rw [hW'_len, hW_len])
        rw [hv0, hv1]
        exact hNeW ⟨r0 + 1 + 1, hiW⟩
    · rintro ⟨i_val, hi_lt⟩
      dsimp only
      rcases i_val with _ | _ | r0
      · have hv0 : W'[0]'hi_lt = u₀ := rfl
        have hv1 : W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = b' := by
          have hm1 : (0 + 1) % W'.length = 1 := Nat.mod_eq_of_lt (by omega)
          calc W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
              = W'[1]'(by omega) := hGetEq W' _ _ _ _ hm1
            _ = b' := rfl
        have hv2 : W'[(0 + 2) % W'.length]'(Nat.mod_lt _ (by omega)) = u₂ := by
          have hm2 : (0 + 2) % W'.length = 2 := Nat.mod_eq_of_lt (by omega)
          calc W'[(0 + 2) % W'.length]'(Nat.mod_lt _ (by omega))
              = W'[2]'(by omega) := hGetEq W' _ _ _ _ hm2
            _ = u₂ := rfl
        rw [hv0, hv1, hv2]
        exact hSeg01'
      · have hv1 : W'[1]'hi_lt = b' := rfl
        have hv2 : W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = u₂ := by
          have hm2 : (1 + 1) % W'.length = 2 := Nat.mod_eq_of_lt (by omega)
          calc W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
              = W'[2]'(by omega) := hGetEq W' _ _ _ _ hm2
            _ = u₂ := rfl
        have hv3 : W'[(1 + 2) % W'.length]'(Nat.mod_lt _ (by omega)) =
            W[3 % W.length]'h3_lt_W := by
          have hm3 : (1 + 2) % W'.length = 3 % n := by rw [hW'_len]
          calc W'[(1 + 2) % W'.length]'(Nat.mod_lt _ (by omega))
              = W'[3 % n]'(by rw [hW'_len]; exact Nat.mod_lt _ hn_pos) := hGetEq W' _ _ _ _ hm3
            _ = W[3 % W.length]'h3_lt_W := hW'_agree (3 % n) h3_ne1 _ h3_lt_W
        rw [hv1, hv2, hv3]
        exact hSeg12'
      · have hiW : r0 + 1 + 1 < W.length := by omega
        by_cases hlt : (r0 + 1 + 1) + 1 < n
        · have hv0 : W'[r0 + 1 + 1]'hi_lt = W[r0 + 1 + 1]'hiW :=
            hW'_agree (r0 + 1 + 1) (by omega) hi_lt hiW
          have hk1_ne1 : (r0 + 1 + 1 + 1) % W'.length ≠ 1 := by
            rw [hW'_len]; exact hModGe2_ne1 (r0 + 1 + 1) (by omega) (by omega)
          have hv1 : W'[(r0 + 1 + 1 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) =
              W[(r0 + 1 + 1 + 1) % W.length]'(Nat.mod_lt _ hn_pos) := by
            calc W'[(r0 + 1 + 1 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
                = W[(r0 + 1 + 1 + 1) % W'.length]'(by rw [hW'_len]; exact Nat.mod_lt _ (by omega)) :=
                  hW'_agree _ hk1_ne1 _ _
              _ = W[(r0 + 1 + 1 + 1) % W.length]'(Nat.mod_lt _ hn_pos) :=
                  hGetEq W _ _ _ _ (by rw [hW'_len, hW_len])
          have hk2_ne1 : (r0 + 1 + 1 + 2) % W'.length ≠ 1 := by
            rw [hW'_len, hMod2 n (r0 + 1 + 1 + 2) hn_pos (by omega)]
            split_ifs <;> omega
          have hv2 : W'[(r0 + 1 + 1 + 2) % W'.length]'(Nat.mod_lt _ (by omega)) =
              W[(r0 + 1 + 1 + 2) % W.length]'(Nat.mod_lt _ hn_pos) := by
            calc W'[(r0 + 1 + 1 + 2) % W'.length]'(Nat.mod_lt _ (by omega))
                = W[(r0 + 1 + 1 + 2) % W'.length]'(by rw [hW'_len]; exact Nat.mod_lt _ (by omega)) :=
                  hW'_agree _ hk2_ne1 _ _
              _ = W[(r0 + 1 + 1 + 2) % W.length]'(Nat.mod_lt _ hn_pos) :=
                  hGetEq W _ _ _ _ (by rw [hW'_len, hW_len])
          rw [hv0, hv1, hv2]
          exact hAdjW ⟨r0 + 1 + 1, hiW⟩
        · have hi_last : r0 + 1 + 1 = W.length - 1 := by omega
          have hv0 : W'[r0 + 1 + 1]'hi_lt = W[W.length - 1]'hn1_lt_W := by
            calc W'[r0 + 1 + 1]'hi_lt = W[r0 + 1 + 1]'hiW :=
                  hW'_agree (r0 + 1 + 1) (by omega) hi_lt hiW
              _ = W[W.length - 1]'hn1_lt_W := hGetEq W _ _ _ _ hi_last
          have hm0 : (r0 + 1 + 1 + 1) % W'.length = 0 := by
            rw [hW'_len, show r0 + 1 + 1 + 1 = n by omega, Nat.mod_self]
          have hv1 : W'[(r0 + 1 + 1 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = u₀ := by
            calc W'[(r0 + 1 + 1 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
                = W'[0]'(by omega) := hGetEq W' _ _ _ _ hm0
              _ = u₀ := rfl
          have hm1 : (r0 + 1 + 1 + 2) % W'.length = 1 := by
            rw [hW'_len, show r0 + 1 + 1 + 2 = 1 + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hv2 : W'[(r0 + 1 + 1 + 2) % W'.length]'(Nat.mod_lt _ (by omega)) = b' := by
            calc W'[(r0 + 1 + 1 + 2) % W'.length]'(Nat.mod_lt _ (by omega))
                = W'[1]'(by omega) := hGetEq W' _ _ _ _ hm1
              _ = b' := rfl
          rw [hv0, hv1, hv2]
          exact hSegLast'
    · have hDisj0 : ∀ (j : Fin W'.length),
          (0 : ℕ) ≠ j.val → (0 + 1) % W'.length ≠ j.val → (j.val + 1) % W'.length ≠ 0 →
          Disjoint
            (segment ℝ (W'[0]'(by omega)) (W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega))))
            (segment ℝ (W'[j.val]'j.isLt) (W'[(j.val + 1) % W'.length]'(Nat.mod_lt _ (by omega)))) := by
        intro j h0j h01j hj10
        have hm01 : (0 + 1) % W'.length = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm01] at h01j
        have hjW : j.val < W.length := by have := j.isLt; omega
        have hj1_lt : j.val + 1 < W.length := by
          by_contra hge
          apply hj10
          rw [show j.val + 1 = W'.length by have := j.isLt; omega, Nat.mod_self]
        have hv0 : W'[0]'(by omega) = u₀ := rfl
        have hv1 : W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = b' := by
          calc W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
              = W'[1]'(by omega) := hGetEq W' _ _ _ _ hm01
            _ = b' := rfl
        rw [hW'_edge_ge2 j.val (by omega) j.isLt hjW, hv0, hv1]
        have hvj1 : W[(j.val + 1) % W.length]'(Nat.mod_lt _ hn_pos) = W[j.val + 1]'hj1_lt :=
          hGetEq W _ _ _ _ (Nat.mod_eq_of_lt hj1_lt)
        rw [hvj1]
        exact Disjoint.mono_left hu₀b'_sub_Δ₁ (hNonAdj1_Δ₁ j.val (by omega) hj1_lt hjW)
      have hDisj1 : ∀ (j : Fin W'.length),
          j.val ≠ 0 → (1 : ℕ) ≠ j.val → (1 + 1) % W'.length ≠ j.val → (j.val + 1) % W'.length ≠ 1 →
          Disjoint
            (segment ℝ (W'[1]'(by omega)) (W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega))))
            (segment ℝ (W'[j.val]'j.isLt) (W'[(j.val + 1) % W'.length]'(Nat.mod_lt _ (by omega)))) := by
        intro j hj0 h1j h12j _
        have hm12 : (1 + 1) % W'.length = 2 := Nat.mod_eq_of_lt (by omega)
        rw [hm12] at h12j
        have hjW : j.val < W.length := by have := j.isLt; omega
        have hv1 : W'[1]'(by omega) = b' := rfl
        have hv2 : W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) = u₂ := by
          calc W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega))
              = W'[2]'(by omega) := hGetEq W' _ _ _ _ hm12
            _ = u₂ := rfl
        rw [hW'_edge_ge2 j.val (by omega) j.isLt hjW, hv1, hv2]
        exact Disjoint.mono_left hb'u₂_sub_Δ₂ (hNonAdj2_Δ₂ j.val (by omega) hjW _)
      intro i j hij hi1j hj1i
      by_cases hi0 : i.val = 0
      · have hdi := hDisj0 j (by omega) (by simpa only [hi0] using hi1j) (by simpa only [hi0] using hj1i)
        have hv0 : W'[i.val]'i.isLt = W'[0]'(by omega) := hGetEq W' _ _ _ _ hi0
        have hv1 : W'[(i.val + 1) % W'.length]'(Nat.mod_lt _ (by omega)) =
            W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) := hGetEq W' _ _ _ _ (by rw [hi0])
        simpa only [hv0, hv1] using hdi
      · by_cases hj0 : j.val = 0
        · have hdj := hDisj0 i (by omega) (by simpa only [hj0] using hj1i) (by simpa only [hj0] using hi1j)
          have hv0 : W'[j.val]'j.isLt = W'[0]'(by omega) := hGetEq W' _ _ _ _ hj0
          have hv1 : W'[(j.val + 1) % W'.length]'(Nat.mod_lt _ (by omega)) =
              W'[(0 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) := hGetEq W' _ _ _ _ (by rw [hj0])
          simpa only [hv0, hv1] using hdj.symm
        · by_cases hi1 : i.val = 1
          · have hdi := hDisj1 j hj0 (by omega) (by simpa only [hi1] using hi1j) (by simpa only [hi1] using hj1i)
            have hv0 : W'[i.val]'i.isLt = W'[1]'(by omega) := hGetEq W' _ _ _ _ hi1
            have hv1 : W'[(i.val + 1) % W'.length]'(Nat.mod_lt _ (by omega)) =
                W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) := hGetEq W' _ _ _ _ (by rw [hi1])
            simpa only [hv0, hv1] using hdi
          · by_cases hj1 : j.val = 1
            · have hdj := hDisj1 i hi0 (by omega) (by simpa only [hj1] using hj1i) (by simpa only [hj1] using hi1j)
              have hv0 : W'[j.val]'j.isLt = W'[1]'(by omega) := hGetEq W' _ _ _ _ hj1
              have hv1 : W'[(j.val + 1) % W'.length]'(Nat.mod_lt _ (by omega)) =
                  W'[(1 + 1) % W'.length]'(Nat.mod_lt _ (by omega)) := hGetEq W' _ _ _ _ (by rw [hj1])
              simpa only [hv0, hv1] using hdj.symm
            · have hiW : i.val < W.length := by have := i.isLt; omega
              have hjW : j.val < W.length := by have := j.isLt; omega
              rw [hW'_edge_ge2 i.val (by omega) i.isLt hiW,
                  hW'_edge_ge2 j.val (by omega) j.isLt hjW]
              have hi1jW : (i.val + 1) % W.length ≠ j.val := by
                simpa only [hW'_len, hW_len] using hi1j
              have hj1iW : (j.val + 1) % W.length ≠ i.val := by
                simpa only [hW'_len, hW_len] using hj1i
              exact hDisjW ⟨i.val, hiW⟩ ⟨j.val, hjW⟩ hij hi1jW hj1iW
  have hSimpleW' : IsSimplePoly W' := hSimpIffW'.mpr hSegW'
  have hExp2 : ElementaryTriangleExpand W' W_mid :=
    ⟨[u₀], b', b, u₂, rest, rfl, rfl, hNonCol2, hEmpty2Poly⟩
  have hStep2 : CubePLStep R W_mid W' :=
    ⟨hSimpleMid, hSimpleW', hInCubeMid, hInCubeW', Or.inr (Or.inr hExp2)⟩
  exact ⟨hSimpleW', hInCubeW',
    Relation.ReflTransGen.head hStep1 (Relation.ReflTransGen.single hStep2)⟩


theorem homothety_contraction_in_cube (P₁ : PLKnot)
    (hSimple₁ : P₁.IsSimple)
    (R : ℝ) (hR : 0 < R)
    (hInCube : P₁.image ⊆ openCube3 R)
    (c₀ : R3) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hBallInOpen : Metric.closedBall c₀ r₀ ⊆ openCube3 R) :
    ∃ P_small : PLKnot,
      P_small.IsSimple ∧
      P_small.image ⊆ Metric.closedBall c₀ r₀ ∧
      Relation.ReflTransGen (CubePLStep R) P₁.vertices P_small.vertices :=
by
  have hGetEq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha hb rfl
    rfl
  have hOpenSubClosed : openCube3 R ⊆ closedCube3 R := by
    intro x hx i
    exact le_of_lt (hx i)
  
  have hPlCurveHomothety : ∀ (V : List R3), V.length ≠ 0 → ∀ (c : R3) (α t : ℝ),
      plCurve (V.map (fun v => c + α • (v - c))) t = c + α • (plCurve V t - c) := by
    intro V hn c α t
    let f : R3 → R3 := fun v => c + α • (v - c)
    change plCurve (V.map f) t = c + α • (plCurve V t - c)
    have hn_map : (V.map f).length ≠ 0 := by
      simpa only [List.length_map] using hn
    have hn_pos : 0 < V.length := Nat.pos_of_ne_zero hn
    simp only [plCurve, hn_map, hn, ↓reduceDIte]
    rw [List.getElem_map, List.getElem_map]
    let s₁ : ℝ := t - ((V.map f).length : ℝ) * (Int.floor (t / ((V.map f).length : ℝ)) : ℝ)
    let s₂ : ℝ := t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ)
    have hs : s₁ = s₂ := by simp only [s₁, s₂, List.length_map]
    let k₁ : ℕ := (Int.floor s₁).toNat
    let k₂ : ℕ := (Int.floor s₂).toNat
    have hk : k₁ = k₂ := by simp only [k₁, k₂, hs]
    have hv₀ : V[k₁ % (V.map f).length]'(by simpa only [List.length_map] using Nat.mod_lt k₁ (Nat.pos_of_ne_zero hn_map)) =
        V[k₂ % V.length]'(Nat.mod_lt k₂ hn_pos) :=
      hGetEq V _ _ _ _ (by simp only [hk, List.length_map])
    have hv₁ : V[(k₁ + 1) % (V.map f).length]'(by simpa only [List.length_map] using Nat.mod_lt (k₁ + 1) (Nat.pos_of_ne_zero hn_map)) =
        V[(k₂ + 1) % V.length]'(Nat.mod_lt (k₂ + 1) hn_pos) :=
      hGetEq V _ _ _ _ (by simp only [hk, List.length_map])
    change (1 - (s₁ - (k₁ : ℝ))) • f (V[k₁ % (V.map f).length]'(by simpa only [List.length_map] using Nat.mod_lt k₁ (Nat.pos_of_ne_zero hn_map))) +
        (s₁ - (k₁ : ℝ)) • f (V[(k₁ + 1) % (V.map f).length]'(by simpa only [List.length_map] using Nat.mod_lt (k₁ + 1) (Nat.pos_of_ne_zero hn_map))) =
      c + α • (((1 - (s₂ - (k₂ : ℝ))) • V[k₂ % V.length]'(Nat.mod_lt k₂ hn_pos) +
        (s₂ - (k₂ : ℝ)) • V[(k₂ + 1) % V.length]'(Nat.mod_lt (k₂ + 1) hn_pos)) - c)
    rw [hv₀, hv₁, hs, hk]
    dsimp only [f]
    module
  
  have hPlCurveUnit : ∀ (U : List R3) (hn : U.length ≠ 0) (k : ℕ) (hk : k < U.length) (t : ℝ),
      (k : ℝ) ≤ t → t < (k : ℝ) + 1 →
      plCurve U t =
        (1 - (t - (k : ℝ))) • (U[k]'hk) +
        (t - (k : ℝ)) • (U[(k + 1) % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn))) := by
    intro U hn k hk t hlo hhi
    have hn_pos : 0 < U.length := Nat.pos_of_ne_zero hn
    have hn_rpos : (0 : ℝ) < (U.length : ℝ) := Nat.cast_pos.mpr hn_pos
    have hk_succ_le : (k : ℝ) + 1 ≤ (U.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) hlo
    have htn : t < (U.length : ℝ) := lt_of_lt_of_le hhi hk_succ_le
    have hfloor_div : Int.floor (t / (U.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨div_nonneg ht0 (le_of_lt hn_rpos), (div_lt_one hn_rpos).mpr htn⟩
    have hs_eq : t - (U.length : ℝ) * (Int.floor (t / (U.length : ℝ)) : ℝ) = t := by
      rw [hfloor_div]
      ring
    have hfloor_t : Int.floor t = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hlo, hhi⟩
    have htoNat_t : (Int.floor t).toNat = k := by
      rw [hfloor_t, Int.toNat_natCast]
    have hmod_k : k % U.length = k := Nat.mod_eq_of_lt hk
    simp only [plCurve, hn, ↓reduceDIte, hs_eq, htoNat_t, hmod_k]
  have hVertMemImage : ∀ (U : List R3) (v : R3), v ∈ U → v ∈ plPolyImage U := by
    intro U v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hn : U.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
    refine ⟨(k : ℝ), ⟨Nat.cast_nonneg k, Nat.cast_lt.mpr hk⟩, ?_⟩
    rw [hPlCurveUnit U hn k hk (k : ℝ) (le_refl _) (by linarith)]
    simp
  have hCubeTrace : ∀ (U : List R3),
      (∀ v ∈ U, v ∈ closedCube3 R) → plPolyImage U ⊆ closedCube3 R := by
    intro U hVerts y hy
    rcases hy with ⟨t, ⟨ht0, htn⟩, rfl⟩
    have hn_rpos : (0 : ℝ) < (U.length : ℝ) := lt_of_le_of_lt ht0 htn
    have hn_pos : 0 < U.length := Nat.cast_pos.mp hn_rpos
    have hn : U.length ≠ 0 := Nat.ne_of_gt hn_pos
    have hfloor_div : Int.floor (t / (U.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨div_nonneg ht0 (le_of_lt hn_rpos), (div_lt_one hn_rpos).mpr htn⟩
    let s : ℝ := t - (U.length : ℝ) * (Int.floor (t / (U.length : ℝ)) : ℝ)
    have hs_eq : s = t := by
      dsimp only [s]
      rw [hfloor_div]
      ring
    have hs0 : 0 ≤ s := by linarith
    let k : ℕ := (Int.floor s).toNat
    have hk_int : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hs0)
    have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk_int
    let θ : ℝ := s - (k : ℝ)
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]
      rw [hk_real]
      linarith [Int.floor_le s]
    have hθ1 : θ < 1 := by
      dsimp only [θ]
      rw [hk_real]
      linarith [Int.lt_floor_add_one s]
    have h1θ0 : 0 ≤ 1 - θ := by linarith
    let v₀ : R3 := U[k % U.length]'(Nat.mod_lt _ hn_pos)
    let v₁ : R3 := U[(k + 1) % U.length]'(Nat.mod_lt _ hn_pos)
    have hv₀_cube : v₀ ∈ closedCube3 R := hVerts v₀ (List.getElem_mem _)
    have hv₁_cube : v₁ ∈ closedCube3 R := hVerts v₁ (List.getElem_mem _)
    have hcurve_eq : plCurve U t = (1 - θ) • v₀ + θ • v₁ := by
      simp only [plCurve, hn, ↓reduceDIte]
      rfl
    rw [hcurve_eq]
    intro i
    have hcoord_eq : ((1 - θ) • v₀ + θ • v₁) i = (1 - θ) * v₀ i + θ * v₁ i := by simp
    rw [hcoord_eq]
    have htri : |(1 - θ) * v₀ i + θ * v₁ i| ≤ (1 - θ) * |v₀ i| + θ * |v₁ i| := by
      calc |(1 - θ) * v₀ i + θ * v₁ i|
          ≤ |(1 - θ) * v₀ i| + |θ * v₁ i| := abs_add_le _ _
        _ = |1 - θ| * |v₀ i| + |θ| * |v₁ i| := by rw [abs_mul, abs_mul]
        _ = (1 - θ) * |v₀ i| + θ * |v₁ i| := by rw [abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
    have hv₀_le : |v₀ i| ≤ R := hv₀_cube i
    have hv₁_le : |v₁ i| ≤ R := hv₁_cube i
    calc |(1 - θ) * v₀ i + θ * v₁ i|
        ≤ (1 - θ) * |v₀ i| + θ * |v₁ i| := htri
      _ ≤ (1 - θ) * R + θ * R :=
          add_le_add (mul_le_mul_of_nonneg_left hv₀_le h1θ0) (mul_le_mul_of_nonneg_left hv₁_le hθ0)
      _ = R := by ring
  
  have hShiftCubeStep : ∀ (x : R3) (xs : List R3),
      IsSimplePoly (x :: xs) →
      plPolyImage (x :: xs) ⊆ closedCube3 R →
      IsSimplePoly (xs ++ [x]) ∧
        plPolyImage (xs ++ [x]) = plPolyImage (x :: xs) ∧
        CubePLStep R (x :: xs) (xs ++ [x]) := by
    intro x xs hS₁ hC₁
    rcases hS₁ with ⟨hLen, hInjU⟩
    let m : ℕ := xs.length
    have hm2 : 2 ≤ m := by
      simp only [List.length_cons] at hLen
      omega
    have hLen₂ : (xs ++ [x]).length = m + 1 := by simp [m]
    have hLen₁ : (x :: xs).length = m + 1 := rfl
    have hn_ne₂ : (xs ++ [x]).length ≠ 0 := by omega
    have hn_ne₁ : (x :: xs).length ≠ 0 := by omega
    let φ : ℝ → ℝ := fun t => if t < (m : ℝ) then t + 1 else t - (m : ℝ)
    let ψ : ℝ → ℝ := fun u => if u < 1 then u + (m : ℝ) else u - 1
    have hφ_mem : ∀ t ∈ Set.Ico (0 : ℝ) ((xs ++ [x]).length : ℝ),
        φ t ∈ Set.Ico (0 : ℝ) ((x :: xs).length : ℝ) := by
      intro t ⟨ht0, htn⟩
      rw [hLen₂] at htn
      rw [hLen₁]
      push_cast at htn ⊢
      dsimp only [φ]
      split_ifs with htm
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hψ_mem : ∀ u ∈ Set.Ico (0 : ℝ) ((x :: xs).length : ℝ),
        ψ u ∈ Set.Ico (0 : ℝ) ((xs ++ [x]).length : ℝ) := by
      intro u ⟨hu0, hun⟩
      rw [hLen₁] at hun
      rw [hLen₂]
      push_cast at hun ⊢
      dsimp only [ψ]
      split_ifs with hu1
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hφψ : ∀ u ∈ Set.Ico (0 : ℝ) ((x :: xs).length : ℝ), φ (ψ u) = u := by
      intro u ⟨hu0, hun⟩
      rw [hLen₁] at hun
      push_cast at hun
      dsimp only [φ, ψ]
      split_ifs <;> linarith
    have hφ_eq : ∀ t ∈ Set.Ico (0 : ℝ) ((xs ++ [x]).length : ℝ),
        plCurve (xs ++ [x]) t = plCurve (x :: xs) (φ t) := by
      intro t ⟨ht0, htn⟩
      rw [hLen₂] at htn
      push_cast at htn
      dsimp only [φ]
      split_ifs with htm
      · let k : ℕ := (Int.floor t).toNat
        have hfloor_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
        have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfloor_nonneg
        have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
        have hfloor_lt : Int.floor t < (m : ℤ) := (Int.floor_lt).mpr htm
        have hk_lt_m : k < m := by omega
        have hk_lt_len₂ : k < (xs ++ [x]).length := by omega
        have hk1_lt_len₁ : k + 1 < (x :: xs).length := by omega
        have hlo : (k : ℝ) ≤ t := by
          rw [hk_real]
          exact Int.floor_le t
        have hhi : t < (k : ℝ) + 1 := by
          rw [hk_real]
          exact Int.lt_floor_add_one t
        have hlo1 : ((k + 1 : ℕ) : ℝ) ≤ t + 1 := by push_cast; linarith
        have hhi1 : t + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        rw [hPlCurveUnit (xs ++ [x]) hn_ne₂ k hk_lt_len₂ t hlo hhi,
            hPlCurveUnit (x :: xs) hn_ne₁ (k + 1) hk1_lt_len₁ (t + 1) hlo1 hhi1]
        have hα : t + 1 - ((k + 1 : ℕ) : ℝ) = t - (k : ℝ) := by push_cast; ring
        rw [hα]
        have hv₀ : (xs ++ [x])[k]'hk_lt_len₂ = (x :: xs)[k + 1]'hk1_lt_len₁ := by
          rw [List.getElem_append_left hk_lt_m, List.getElem_cons_succ]
        have hv₁ : (xs ++ [x])[(k + 1) % (xs ++ [x]).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₂)) =
            (x :: xs)[(k + 1 + 1) % (x :: xs).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₁)) := by
          by_cases hk1_m : k + 1 < m
          · have hmod₂ : (k + 1) % (xs ++ [x]).length = k + 1 := Nat.mod_eq_of_lt (by omega)
            have hmod₁ : (k + 1 + 1) % (x :: xs).length = k + 1 + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod₂, hmod₁]
            rw [List.getElem_append_left hk1_m, List.getElem_cons_succ]
          · have hk1_eq : k + 1 = m := by omega
            have hmod₂ : (k + 1) % (xs ++ [x]).length = m := by
              rw [hk1_eq, hLen₂]
              exact Nat.mod_eq_of_lt (Nat.lt_succ_self m)
            have hmod₁ : (k + 1 + 1) % (x :: xs).length = 0 := by
              rw [hk1_eq, hLen₁, Nat.mod_self]
            simp only [hmod₂, hmod₁]
            rw [List.getElem_append_right (le_refl m)]
            simp [m]
        rw [hv₀, hv₁]
      · have hmt : (m : ℝ) ≤ t := le_of_not_gt htm
        have hm_lt_len₂ : m < (xs ++ [x]).length := by omega
        have h0_lt_len₁ : 0 < (x :: xs).length := by omega
        rw [hPlCurveUnit (xs ++ [x]) hn_ne₂ m hm_lt_len₂ t hmt htn,
            hPlCurveUnit (x :: xs) hn_ne₁ 0 h0_lt_len₁ (t - (m : ℝ)) (by simp; linarith) (by simp; linarith)]
        simp only [Nat.cast_zero, sub_zero]
        have hv₀ : (xs ++ [x])[m]'hm_lt_len₂ = (x :: xs)[0]'h0_lt_len₁ := by
          rw [List.getElem_append_right (le_refl m)]
          simp [m]
        have hv₁ : (xs ++ [x])[(m + 1) % (xs ++ [x]).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₂)) =
            (x :: xs)[(0 + 1) % (x :: xs).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₁)) := by
          have hmod₂ : (m + 1) % (xs ++ [x]).length = 0 := by
            rw [hLen₂, Nat.mod_self]
          have hmod₁ : (0 + 1) % (x :: xs).length = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod₂, hmod₁]
          have h0_lt_m : 0 < xs.length := by omega
          rw [List.getElem_append_left h0_lt_m]
          rfl
        rw [hv₀, hv₁]
    have hS₂ : IsSimplePoly (xs ++ [x]) := by
      refine ⟨by omega, ?_⟩
      intro s hs t ht hEq
      have hφs := hφ_mem s hs
      have hφt := hφ_mem t ht
      rw [hφ_eq s hs, hφ_eq t ht] at hEq
      have hφ_inj := hInjU (φ s) hφs (φ t) hφt hEq
      rcases hs with ⟨hs0, hsn⟩
      rcases ht with ⟨ht0, htn⟩
      rw [hLen₂] at hsn htn
      push_cast at hsn htn
      dsimp only [φ] at hφ_inj
      split_ifs at hφ_inj <;> linarith
    have hImgEq : plPolyImage (xs ++ [x]) = plPolyImage (x :: xs) := by
      apply Set.Subset.antisymm
      · rintro y ⟨t, ht, rfl⟩
        exact ⟨φ t, hφ_mem t ht, (hφ_eq t ht).symm⟩
      · rintro y ⟨u, hu, rfl⟩
        refine ⟨ψ u, hψ_mem u hu, ?_⟩
        rw [hφ_eq (ψ u) (hψ_mem u hu), hφψ u hu]
    have hC₂ : plPolyImage (xs ++ [x]) ⊆ closedCube3 R := by
      rw [hImgEq]
      exact hC₁
    exact ⟨hS₂, hImgEq, ⟨⟨hLen, hInjU⟩, hS₂, hC₁, hC₂, Or.inl ⟨x, xs, rfl, rfl⟩⟩⟩
  have hDropTakeCubeStep : ∀ (U : List R3),
      IsSimplePoly U →
      plPolyImage U ⊆ closedCube3 R →
      ∀ r : ℕ, r ≤ U.length →
      IsSimplePoly (U.drop r ++ U.take r) ∧
        plPolyImage (U.drop r ++ U.take r) = plPolyImage U ∧
        Relation.ReflTransGen (CubePLStep R) U (U.drop r ++ U.take r) ∧
        (r < U.length → ∀ m : ℕ,
          ∀ hm : m < (U.drop r ++ U.take r).length,
          ∀ hmod : (r + m) % U.length < U.length,
          (U.drop r ++ U.take r)[m]'hm = U[(r + m) % U.length]'hmod) := by
    intro U hSU hCU r hr_le
    have hChain : ∀ j : ℕ, j ≤ U.length →
        IsSimplePoly (U.drop j ++ U.take j) ∧
          plPolyImage (U.drop j ++ U.take j) = plPolyImage U ∧
          Relation.ReflTransGen (CubePLStep R) U (U.drop j ++ U.take j) := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [List.drop_zero, List.take_zero, List.append_nil]
        exact ⟨hSU, rfl, Relation.ReflTransGen.refl⟩
      | succ j ih =>
        intro hj1
        have hj_lt : j < U.length := by omega
        obtain ⟨hSj, hImgj, hRTj⟩ := ih (by omega)
        have hdrop_eq : U.drop j = U[j]'hj_lt :: U.drop (j + 1) :=
          List.drop_eq_getElem_cons hj_lt
        have htake_eq : U.take (j + 1) = U.take j ++ [U[j]'hj_lt] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj_lt]
          rfl
        have hSrc : U.drop j ++ U.take j = U[j]'hj_lt :: (U.drop (j + 1) ++ U.take j) := by
          rw [hdrop_eq, List.cons_append]
        have hDst : U.drop (j + 1) ++ U.take (j + 1) = (U.drop (j + 1) ++ U.take j) ++ [U[j]'hj_lt] := by
          rw [htake_eq, List.append_assoc]
        have hSj' : IsSimplePoly (U[j]'hj_lt :: (U.drop (j + 1) ++ U.take j)) := by
          rw [← hSrc]
          exact hSj
        have hCj' : plPolyImage (U[j]'hj_lt :: (U.drop (j + 1) ++ U.take j)) ⊆ closedCube3 R := by
          rw [← hSrc, hImgj]
          exact hCU
        obtain ⟨hS_next, hImg_next, hStep_next⟩ :=
          hShiftCubeStep (U[j]'hj_lt) (U.drop (j + 1) ++ U.take j) hSj' hCj'
        rw [← hDst] at hS_next hImg_next hStep_next
        rw [← hSrc] at hImg_next hStep_next
        exact ⟨hS_next, hImg_next.trans hImgj, Relation.ReflTransGen.tail hRTj hStep_next⟩
    obtain ⟨hSr, hImgr, hRTr⟩ := hChain r hr_le
    refine ⟨hSr, hImgr, hRTr, ?_⟩
    intro hr_lt m hm hmod
    have hrot_len : (U.drop r ++ U.take r).length = U.length := by
      simp [List.length_append, List.length_drop, List.length_take]
      omega
    have hm_lt_n : m < U.length := by omega
    have hdrop_len : (U.drop r).length = U.length - r := List.length_drop
    by_cases hm_drop : m < (U.drop r).length
    · rw [List.getElem_append_left hm_drop, List.getElem_drop]
      have hrm_lt : r + m < U.length := by omega
      apply hGetEq
      exact (Nat.mod_eq_of_lt hrm_lt).symm
    · have hm_ge : (U.drop r).length ≤ m := by omega
      rw [List.getElem_append_right hm_ge, List.getElem_take]
      have hsub_lt : r + m - U.length < U.length := by omega
      have hrm_mod : (r + m) % U.length = r + m - U.length := by
        conv_lhs => rw [show r + m = (r + m - U.length) + U.length by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      apply hGetEq
      omega
  
  have hCubePLStepSymm : ∀ {U W : List R3},
      Relation.ReflTransGen (CubePLStep R) U W →
      Relation.ReflTransGen (CubePLStep R) W U := by
    intro U W hRT
    induction hRT using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head U₁ U₂ hStep _ ih =>
      have hInv₁ : Relation.ReflTransGen (CubePLStep R) U₂ U₁ := by
        rcases hStep with ⟨hS₁, hS₂, hC₁, hC₂, hMove⟩
        rcases hMove with ⟨v, vs, rfl, rfl⟩ | hExp | hCon
        · have hr_le : vs.length ≤ (vs ++ [v]).length := by simp
          have hRot := (hDropTakeCubeStep (vs ++ [v]) hS₂ hC₂ vs.length hr_le).2.2.1
          have hDropTakeEq : (vs ++ [v]).drop vs.length ++ (vs ++ [v]).take vs.length = v :: vs := by
            rw [List.drop_left, List.take_left]
            rfl
          rw [hDropTakeEq] at hRot
          exact hRot
        · exact Relation.ReflTransGen.single ⟨hS₂, hS₁, hC₂, hC₁, Or.inr (Or.inr hExp)⟩
        · exact Relation.ReflTransGen.single ⟨hS₂, hS₁, hC₂, hC₁, Or.inr (Or.inl hCon)⟩
      exact Relation.ReflTransGen.trans ih hInv₁
  
  have hListCubeMargin : ∀ (L : List R3),
      (∀ v ∈ L, v ∈ openCube3 R) →
      ∃ δ_cube : ℝ, 0 < δ_cube ∧ ∀ v ∈ L, ∀ z : R3, ‖z - v‖ < δ_cube → z ∈ openCube3 R := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨1, zero_lt_one, fun _ hv => False.elim (List.not_mem_nil hv)⟩
    | cons v vs ih =>
      intro hMem
      have hv_open : v ∈ openCube3 R := hMem v List.mem_cons_self
      obtain ⟨δ_vs, hδ_vs_pos, hδ_vs⟩ := ih (fun w hw => hMem w (List.mem_cons_of_mem v hw))
      let d_v : ℝ := min (R - |v 0|) (min (R - |v 1|) (R - |v 2|))
      have hd0 : 0 < R - |v 0| := sub_pos.mpr (hv_open 0)
      have hd1 : 0 < R - |v 1| := sub_pos.mpr (hv_open 1)
      have hd2 : 0 < R - |v 2| := sub_pos.mpr (hv_open 2)
      have hdv_pos : 0 < d_v := lt_min hd0 (lt_min hd1 hd2)
      let δ_cube : ℝ := min d_v δ_vs
      refine ⟨δ_cube, lt_min hdv_pos hδ_vs_pos, ?_⟩
      intro w hw z hz
      rcases List.mem_cons.mp hw with rfl | hw_vs
      · intro i
        have hz_dv : ‖z - w‖ < d_v := lt_of_lt_of_le hz (min_le_left _ _)
        have hcoord : |z i - w i| ≤ ‖z - w‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (z - w) i
        have htri : |z i| ≤ |w i| + |z i - w i| := by
          calc |z i| = |w i + (z i - w i)| := by ring_nf
            _ ≤ |w i| + |z i - w i| := abs_add_le _ _
        have hdv_le : d_v ≤ R - |w i| := by
          fin_cases i
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      · exact hδ_vs w hw_vs z (lt_of_lt_of_le hz (min_le_right _ _))
  have hBallClearAll := simple_poly_ball_clearance_and_gp_point.1
  have hAvoidTriples := simple_poly_ball_clearance_and_gp_point.2
  have hLocalCubePerturb : ∀ (U : List R3),
      IsSimplePoly U →
      plPolyImage U ⊆ openCube3 R →
      ∃ ρ_eff : ℝ, 0 < ρ_eff ∧ ∀ (U' : List R3), U'.length = U.length →
        (∀ i : ℕ, ∀ hi' : i < U'.length, ∀ hi : i < U.length,
          ‖U'[i]'hi' - U[i]'hi‖ < ρ_eff) →
        Relation.ReflTransGen (CubePLStep R) U U' := by
    intro U hU hU_open
    set n := U.length
    have hn3 : 3 ≤ n := hU.1
    have hn_pos : 0 < n := by omega
    have hMod2n : ∀ x : ℕ, x < 2 * n → x % n = if x < n then x else x - n := by
      intro x hx
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hsub : x - n < n := by omega
        conv_lhs => rw [show x = (x - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    have hU_verts_open : ∀ v ∈ U, v ∈ openCube3 R :=
      fun v hv => hU_open (hVertMemImage U v hv)
    obtain ⟨δ_cube, hδ_cube_pos, hδ_cube_spec⟩ := hListCubeMargin U hU_verts_open
    obtain ⟨ρ, δ_clear, hρ_pos, h2ρ_lt, hBallClear⟩ := hBallClearAll U hU
    let ρ_eff : ℝ := min ρ (δ_cube / 2)
    have hρ_eff_pos : 0 < ρ_eff := lt_min hρ_pos (half_pos hδ_cube_pos)
    have hρ_eff_le_ρ : ρ_eff ≤ ρ := min_le_left _ _
    have hρ_eff_lt_cube : ρ_eff < δ_cube :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨ρ_eff, hρ_eff_pos, ?_⟩
    intro U' hLen hDist
    let W : ℕ → List R3 := fun k => U'.take k ++ U.drop k
    have hW_len : ∀ k : ℕ, k ≤ n → (W k).length = n := by
      intro k hk
      simp [W, List.length_append, List.length_take, List.length_drop, hLen]
      omega
    have hW_get_lt : ∀ k i : ℕ, k ≤ n → i < k →
        ∀ hiW : i < (W k).length, ∀ hi' : i < U'.length,
        (W k)[i]'hiW = U'[i]'hi' := by
      intro k i hk hik hiW hi'
      have htake_len : (U'.take k).length = k := by
        simp [List.length_take, hLen]
        omega
      have hi_take : i < (U'.take k).length := by omega
      dsimp only [W]
      rw [List.getElem_append_left hi_take, List.getElem_take]
    have hW_get_ge : ∀ k i : ℕ, k ≤ n → k ≤ i →
        ∀ hiW : i < (W k).length, ∀ hi : i < U.length,
        (W k)[i]'hiW = U[i]'hi := by
      intro k i hk hki hiW hi
      have htake_len : (U'.take k).length = k := by
        simp [List.length_take, hLen]
        omega
      have hge_take : (U'.take k).length ≤ i := by omega
      dsimp only [W]
      rw [List.getElem_append_right hge_take, List.getElem_drop]
      apply hGetEq
      omega
    have hW_dist : ∀ k : ℕ, k ≤ n →
        ∀ i : ℕ, ∀ hiW : i < (W k).length, ∀ hiU : i < U.length,
        ‖(W k)[i]'hiW - U[i]'hiU‖ < ρ_eff := by
      intro k hk i hiW hiU
      by_cases hik : i < k
      · have hi' : i < U'.length := by omega
        rw [hW_get_lt k i hk hik hiW hi']
        exact hDist i hi' hiU
      · rw [hW_get_ge k i hk (by omega) hiW hiU, sub_self, norm_zero]
        exact hρ_eff_pos
    have hW_props : ∀ k : ℕ, k ≤ n →
        IsSimplePoly (W k) ∧
        (∀ i j : ℕ, ∀ hi : i < (W k).length, ∀ hj : j < (W k).length,
          ∀ hi1 : (i + 1) % (W k).length < (W k).length,
          ∀ hj1 : (j + 1) % (W k).length < (W k).length,
          i ≠ j → (i + 1) % (W k).length ≠ j → (j + 1) % (W k).length ≠ i →
          ∀ x ∈ segment ℝ ((W k)[i]'hi) ((W k)[(i + 1) % (W k).length]'hi1),
          ∀ y ∈ segment ℝ ((W k)[j]'hj) ((W k)[(j + 1) % (W k).length]'hj1),
            δ_clear ≤ ‖x - y‖) := by
      intro k hk
      apply hBallClear (W k) (hW_len k hk)
      intro i hiW hiU
      exact lt_of_lt_of_le (hW_dist k hk i hiW hiU) hρ_eff_le_ρ
    have hW_cube : ∀ k : ℕ, k ≤ n → plPolyImage (W k) ⊆ closedCube3 R := by
      intro k hk
      apply hCubeTrace (W k)
      intro w hw
      obtain ⟨i, hiW, rfl⟩ := List.mem_iff_getElem.mp hw
      have hiU : i < U.length := by rw [hW_len k hk] at hiW; exact hiW
      have hw_dist : ‖(W k)[i]'hiW - U[i]'hiU‖ < δ_cube :=
        lt_trans (hW_dist k hk i hiW hiU) hρ_eff_lt_cube
      exact hOpenSubClosed (hδ_cube_spec (U[i]'hiU) (List.getElem_mem _) ((W k)[i]'hiW) hw_dist)
    have hStepChain : ∀ k : ℕ, k ≤ n → Relation.ReflTransGen (CubePLStep R) U (W k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hW0 : W 0 = U := by simp [W]
        simpa only [hW0] using Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk1
        have hk : k ≤ n := by omega
        have hk_lt : k < n := by omega
        have hRT_prev : Relation.ReflTransGen (CubePLStep R) U (W k) := ih hk
        let r : ℕ := if k = 0 then n - 1 else k - 1
        have hr_lt : r < n := by
          dsimp only [r]
          split_ifs <;> omega
        have hr1_mod : (r + 1) % n = k := by
          rw [hMod2n (r + 1) (by omega)]
          dsimp only [r]
          split_ifs <;> omega
        have hShiftInj : ∀ a b : ℕ, a < n → b < n → (r + a) % n = (r + b) % n → a = b := by
          intro a b ha hb heq
          rw [hMod2n (r + a) (by omega), hMod2n (r + b) (by omega)] at heq
          split_ifs at heq <;> omega
        have hShiftSucc : ∀ i : ℕ, i < n →
            ((r + i) % n + 1) % n = (r + (i + 1) % n) % n := by
          intro i hi
          have hri : (r + i) % n < n := Nat.mod_lt _ hn_pos
          have hi1 : (i + 1) % n < n := Nat.mod_lt _ hn_pos
          rw [hMod2n ((r + i) % n + 1) (by omega), hMod2n (r + (i + 1) % n) (by omega),
            hMod2n (r + i) (by omega), hMod2n (i + 1) (by omega)]
          split_ifs <;> omega
        have hWk_len : (W k).length = n := hW_len k hk
        have hWk1_len : (W (k + 1)).length = n := hW_len (k + 1) hk1
        have hWk_simple : IsSimplePoly (W k) := (hW_props k hk).1
        have hWk1_simple : IsSimplePoly (W (k + 1)) := (hW_props (k + 1) hk1).1
        have hWk_cube : plPolyImage (W k) ⊆ closedCube3 R := hW_cube k hk
        have hWk1_cube : plPolyImage (W (k + 1)) ⊆ closedCube3 R := hW_cube (k + 1) hk1
        let Z₁ : List R3 := (W k).drop r ++ (W k).take r
        let Z₂ : List R3 := (W (k + 1)).drop r ++ (W (k + 1)).take r
        obtain ⟨hZ₁_simple, hZ₁_img, hRT_Wk_Z₁, hZ₁_idx_imp⟩ :=
          hDropTakeCubeStep (W k) hWk_simple hWk_cube r (by omega)
        obtain ⟨hZ₂_simple, hZ₂_img, hRT_Wk1_Z₂, hZ₂_idx_imp⟩ :=
          hDropTakeCubeStep (W (k + 1)) hWk1_simple hWk1_cube r (by omega)
        have hZ₁_cube : plPolyImage Z₁ ⊆ closedCube3 R := by rw [hZ₁_img]; exact hWk_cube
        have hZ₂_cube : plPolyImage Z₂ ⊆ closedCube3 R := by rw [hZ₂_img]; exact hWk1_cube
        have hZ₁_idx := hZ₁_idx_imp (by omega)
        have hZ₂_idx := hZ₂_idx_imp (by omega)
        have hZ₁_len : Z₁.length = n := by
          simp [Z₁, List.length_append, List.length_drop, List.length_take, hWk_len]
          omega
        have hZ₂_len : Z₂.length = n := by
          simp [Z₂, List.length_append, List.length_drop, List.length_take, hWk1_len]
          omega
        have hRotClear : ∀ (M : List R3), M.length = n → IsSimplePoly M →
            plPolyImage M ⊆ closedCube3 R →
            (∀ i j : ℕ, ∀ hi : i < M.length, ∀ hj : j < M.length,
              ∀ hi1 : (i + 1) % M.length < M.length,
              ∀ hj1 : (j + 1) % M.length < M.length,
              i ≠ j → (i + 1) % M.length ≠ j → (j + 1) % M.length ≠ i →
              ∀ x ∈ segment ℝ (M[i]'hi) (M[(i + 1) % M.length]'hi1),
              ∀ y ∈ segment ℝ (M[j]'hj) (M[(j + 1) % M.length]'hj1),
                δ_clear ≤ ‖x - y‖) →
            let Z := M.drop r ++ M.take r
            ∀ i j : ℕ, ∀ hi : i < Z.length, ∀ hj : j < Z.length,
              ∀ hi1 : (i + 1) % Z.length < Z.length,
              ∀ hj1 : (j + 1) % Z.length < Z.length,
              i ≠ j → (i + 1) % Z.length ≠ j → (j + 1) % Z.length ≠ i →
              ∀ x ∈ segment ℝ (Z[i]'hi) (Z[(i + 1) % Z.length]'hi1),
              ∀ y ∈ segment ℝ (Z[j]'hj) (Z[(j + 1) % Z.length]'hj1),
                δ_clear ≤ ‖x - y‖ := by
          intro M hM_len hM_simple hM_cube hM_clear
          dsimp only
          set Z := M.drop r ++ M.take r
          have hZ_len : Z.length = n := by
            simp [Z, List.length_append, List.length_drop, List.length_take, hM_len]
            omega
          have hZ_get := (hDropTakeCubeStep M hM_simple hM_cube r (by omega)).2.2.2 (by omega)
          intro i j hi hj hi1 hj1 hij hi1j hj1i x hx y hy
          have hi_n : i < n := by omega
          have hj_n : j < n := by omega
          have hi1_mod_eq : (i + 1) % Z.length = (i + 1) % n := by rw [hZ_len]
          have hj1_mod_eq : (j + 1) % Z.length = (j + 1) % n := by rw [hZ_len]
          let i' : ℕ := (r + i) % n
          let j' : ℕ := (r + j) % n
          have hi'_M : i' < M.length := by rw [hM_len]; exact Nat.mod_lt _ hn_pos
          have hj'_M : j' < M.length := by rw [hM_len]; exact Nat.mod_lt _ hn_pos
          have hi'1_M : (i' + 1) % M.length < M.length := by rw [hM_len]; exact Nat.mod_lt _ hn_pos
          have hj'1_M : (j' + 1) % M.length < M.length := by rw [hM_len]; exact Nat.mod_lt _ hn_pos
          have hZi : Z[i]'hi = M[i']'hi'_M := by
            have hmod_M : (r + i) % M.length < M.length := by rw [hM_len]; exact Nat.mod_lt _ hn_pos
            rw [hZ_get i hi hmod_M]
            apply hGetEq
            rw [hM_len]
          have hZj : Z[j]'hj = M[j']'hj'_M := by
            have hmod_M : (r + j) % M.length < M.length := by rw [hM_len]; exact Nat.mod_lt _ hn_pos
            rw [hZ_get j hj hmod_M]
            apply hGetEq
            rw [hM_len]
          have hZi1 : Z[(i + 1) % Z.length]'hi1 = M[(i' + 1) % M.length]'hi'1_M := by
            have hmod_M : (r + (i + 1) % Z.length) % M.length < M.length := by
              rw [hM_len]; exact Nat.mod_lt _ hn_pos
            rw [hZ_get ((i + 1) % Z.length) hi1 hmod_M]
            apply hGetEq
            rw [hi1_mod_eq, hM_len]
            exact (hShiftSucc i hi_n).symm
          have hZj1 : Z[(j + 1) % Z.length]'hj1 = M[(j' + 1) % M.length]'hj'1_M := by
            have hmod_M : (r + (j + 1) % Z.length) % M.length < M.length := by
              rw [hM_len]; exact Nat.mod_lt _ hn_pos
            rw [hZ_get ((j + 1) % Z.length) hj1 hmod_M]
            apply hGetEq
            rw [hj1_mod_eq, hM_len]
            exact (hShiftSucc j hj_n).symm
          rw [hZi, hZi1] at hx
          rw [hZj, hZj1] at hy
          have hi'j' : i' ≠ j' := fun heq => hij (hShiftInj i j hi_n hj_n heq)
          have hi'1j' : (i' + 1) % M.length ≠ j' := by
            rw [hM_len]
            dsimp only [i', j']
            rw [hShiftSucc i hi_n]
            intro heq
            apply hi1j
            rw [hi1_mod_eq]
            exact hShiftInj ((i + 1) % n) j (Nat.mod_lt _ hn_pos) hj_n heq
          have hj'1i' : (j' + 1) % M.length ≠ i' := by
            rw [hM_len]
            dsimp only [i', j']
            rw [hShiftSucc j hj_n]
            intro heq
            apply hj1i
            rw [hj1_mod_eq]
            exact hShiftInj ((j + 1) % n) i (Nat.mod_lt _ hn_pos) hi_n heq
          exact hM_clear i' j' hi'_M hj'_M hi'1_M hj'1_M hi'j' hi'1j' hj'1i' x hx y hy
        have hZ₁_clear := hRotClear (W k) hWk_len hWk_simple hWk_cube (hW_props k hk).2
        have hZ₂_clear := hRotClear (W (k + 1)) hWk1_len hWk1_simple hWk1_cube (hW_props (k + 1) hk1).2
        obtain ⟨u₀, b, u₂, rest, hZ₁_eq⟩ : ∃ u₀ b u₂ rest, Z₁ = u₀ :: b :: u₂ :: rest := by
          rcases h : Z₁ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, xs⟩⟩⟩
          · exfalso; rw [h] at hZ₁_len; simp at hZ₁_len; omega
          · exfalso; rw [h] at hZ₁_len; simp at hZ₁_len; omega
          · exfalso; rw [h] at hZ₁_len; simp at hZ₁_len; omega
          · exact ⟨x0, x1, x2, xs, rfl⟩
        let b'' : R3 := Z₂[1]'(by omega)
        have hWW_agree : ∀ idx : ℕ, idx < n → idx ≠ k →
            ∀ h1 : idx < (W k).length, ∀ h2 : idx < (W (k + 1)).length,
            (W k)[idx]'h1 = (W (k + 1))[idx]'h2 := by
          intro idx hidx hne h1 h2
          by_cases hlt : idx < k
          · have hi' : idx < U'.length := by omega
            rw [hW_get_lt k idx hk hlt h1 hi',
              hW_get_lt (k + 1) idx hk1 (by omega) h2 hi']
          · have hiU : idx < U.length := hidx
            rw [hW_get_ge k idx hk (by omega) h1 hiU,
              hW_get_ge (k + 1) idx hk1 (by omega) h2 hiU]
        have hZ_agree_ne1 : ∀ m : ℕ, m ≠ 1 →
            ∀ hm1 : m < Z₁.length, ∀ hm2 : m < Z₂.length,
            Z₁[m]'hm1 = Z₂[m]'hm2 := by
          intro m hm_ne hm1 hm2
          have hm_n : m < n := by omega
          have hmod1 : (r + m) % (W k).length < (W k).length := by
            rw [hWk_len]; exact Nat.mod_lt _ hn_pos
          have hmod2 : (r + m) % (W (k + 1)).length < (W (k + 1)).length := by
            rw [hWk1_len]; exact Nat.mod_lt _ hn_pos
          rw [hZ₁_idx m hm1 hmod1, hZ₂_idx m hm2 hmod2]
          have hidx_lt : (r + m) % n < n := Nat.mod_lt _ hn_pos
          have hidx_ne_k : (r + m) % n ≠ k := by
            rw [← hr1_mod]
            intro heq
            exact hm_ne (hShiftInj m 1 hm_n (by omega) heq)
          have h1' : (r + m) % n < (W k).length := by omega
          have h2' : (r + m) % n < (W (k + 1)).length := by omega
          calc (W k)[(r + m) % (W k).length]'hmod1
              = (W k)[(r + m) % n]'h1' := by apply hGetEq; rw [hWk_len]
            _ = (W (k + 1))[(r + m) % n]'h2' := hWW_agree ((r + m) % n) hidx_lt hidx_ne_k h1' h2'
            _ = (W (k + 1))[(r + m) % (W (k + 1)).length]'hmod2 := by apply hGetEq; rw [hWk1_len]
        have hZ₂_eq : Z₂ = u₀ :: b'' :: u₂ :: rest := by
          have hLen_eq : Z₂.length = (u₀ :: b'' :: u₂ :: rest).length := by
            have h1_len : (u₀ :: b :: u₂ :: rest).length = n := hZ₁_eq ▸ hZ₁_len
            simp only [List.length_cons] at h1_len ⊢
            omega
          apply List.ext_getElem hLen_eq
          intro m hmZ₂ hmRhs
          rcases m with _ | _ | m2
          · have hmZ₁ : 0 < Z₁.length := by omega
            have hZ₁_0 : Z₁[0]'hmZ₁ = u₀ := by simp [hZ₁_eq]
            calc Z₂[0]'hmZ₂ = Z₁[0]'hmZ₁ := (hZ_agree_ne1 0 (by omega) hmZ₁ hmZ₂).symm
              _ = u₀ := hZ₁_0
          · rfl
          · have hmZ₁ : m2 + 2 < Z₁.length := by omega
            have hZ₁_m : Z₁[m2 + 2]'hmZ₁ = (u₀ :: b'' :: u₂ :: rest)[m2 + 2]'hmRhs := by
              simp [hZ₁_eq]
            calc Z₂[m2 + 2]'hmZ₂
                = Z₁[m2 + 2]'hmZ₁ := (hZ_agree_ne1 (m2 + 2) (by omega) hmZ₁ hmZ₂).symm
              _ = (u₀ :: b'' :: u₂ :: rest)[m2 + 2]'hmRhs := hZ₁_m
        have hb_eq : b = U[k]'hk_lt := by
          have hm1 : 1 < Z₁.length := by omega
          have hZ₁_1 : Z₁[1]'hm1 = b := by simp [hZ₁_eq]
          have hmod1 : (r + 1) % (W k).length < (W k).length := by
            rw [hWk_len]; exact Nat.mod_lt _ hn_pos
          have hk_Wk : k < (W k).length := by omega
          calc b = Z₁[1]'hm1 := hZ₁_1.symm
            _ = (W k)[(r + 1) % (W k).length]'hmod1 := hZ₁_idx 1 hm1 hmod1
            _ = (W k)[k]'hk_Wk := by apply hGetEq; rw [hWk_len, hr1_mod]
            _ = U[k]'hk_lt := hW_get_ge k k hk (le_refl k) hk_Wk hk_lt
        have hb''_eq : b'' = U'[k]'(by omega) := by
          have hm2 : 1 < Z₂.length := by omega
          have hmod2 : (r + 1) % (W (k + 1)).length < (W (k + 1)).length := by
            rw [hWk1_len]; exact Nat.mod_lt _ hn_pos
          have hk_Wk1 : k < (W (k + 1)).length := by omega
          calc b'' = Z₂[1]'hm2 := rfl
            _ = (W (k + 1))[(r + 1) % (W (k + 1)).length]'hmod2 := hZ₂_idx 1 hm2 hmod2
            _ = (W (k + 1))[k]'hk_Wk1 := by apply hGetEq; rw [hWk1_len, hr1_mod]
            _ = U'[k]'(by omega) := hW_get_lt (k + 1) k hk1 (by omega) hk_Wk1 (by omega)
        have hb''_dist : ‖b'' - b‖ < ρ_eff := by
          rw [hb''_eq, hb_eq]
          exact hDist k (by omega) hk_lt
        let W₁ : List R3 := u₀ :: b :: u₂ :: rest
        let W₂ : List R3 := u₀ :: b'' :: u₂ :: rest
        have hW₁_n1 : W₁.length - 1 < W₁.length := by simp [W₁]
        have hW₁_3 : 3 % W₁.length < W₁.length := Nat.mod_lt _ (by simp [W₁])
        have hW₂_n1 : W₂.length - 1 < W₂.length := by simp [W₂]
        have hW₂_3 : 3 % W₂.length < W₂.length := Nat.mod_lt _ (by simp [W₂])
        let triples : List (R3 × R3 × R3) :=
          [(u₀, b, u₂),
           (W₁[W₁.length - 1]'hW₁_n1, u₀, b),
           (b, u₂, W₁[3 % W₁.length]'hW₁_3),
           (u₀, b'', u₂),
           (W₂[W₂.length - 1]'hW₂_n1, u₀, b''),
           (b'', u₂, W₂[3 % W₂.length]'hW₂_3)]
        obtain ⟨b_gp, hb_gp_ball, hb_gp_avoid⟩ := hAvoidTriples b ρ_eff hρ_eff_pos triples
        have hb_gp_b : ‖b_gp - b‖ < ρ_eff := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hb_gp_ball
        have hb_gp_cube : b_gp ∈ closedCube3 R := by
          apply hOpenSubClosed
          apply hδ_cube_spec b
          · rw [hb_eq]
            exact List.getElem_mem _
          · exact lt_trans hb_gp_b hρ_eff_lt_cube
        have hb_gp_b_clear : ‖b_gp - b‖ < δ_clear := by linarith
        have hb_gp_b''_clear : ‖b_gp - b''‖ < δ_clear := by
          have hsub : b_gp - b'' = (b_gp - b) - (b'' - b) := by abel
          have htri : ‖b_gp - b''‖ ≤ ‖b_gp - b‖ + ‖b'' - b‖ := by
            rw [hsub]
            exact norm_sub_le _ _
          linarith
        have hApplyHeadMove : ∀ (b_cur : R3),
            let W_cur := u₀ :: b_cur :: u₂ :: rest
            W_cur.length = n →
            IsSimplePoly W_cur →
            plPolyImage W_cur ⊆ closedCube3 R →
            (∀ i j : ℕ, ∀ hi : i < W_cur.length, ∀ hj : j < W_cur.length,
              ∀ hi1 : (i + 1) % W_cur.length < W_cur.length,
              ∀ hj1 : (j + 1) % W_cur.length < W_cur.length,
              i ≠ j → (i + 1) % W_cur.length ≠ j → (j + 1) % W_cur.length ≠ i →
              ∀ x ∈ segment ℝ (W_cur[i]'hi) (W_cur[(i + 1) % W_cur.length]'hi1),
              ∀ y ∈ segment ℝ (W_cur[j]'hj) (W_cur[(j + 1) % W_cur.length]'hj1),
                δ_clear ≤ ‖x - y‖) →
            ‖b_gp - b_cur‖ < δ_clear →
            b_gp ∉ affineSpan ℝ ({u₀, b_cur, u₂} : Set R3) →
            (∀ hn1 : W_cur.length - 1 < W_cur.length,
              b_gp ∉ affineSpan ℝ ({W_cur[W_cur.length - 1]'hn1, u₀, b_cur} : Set R3)) →
            (∀ h3 : 3 % W_cur.length < W_cur.length,
              b_gp ∉ affineSpan ℝ ({b_cur, u₂, W_cur[3 % W_cur.length]'h3} : Set R3)) →
            Relation.ReflTransGen (CubePLStep R) (u₀ :: b_cur :: u₂ :: rest) (u₀ :: b_gp :: u₂ :: rest) := by
          intro b_cur
          dsimp only
          intro hWcur_len hWcur_simple hWcur_cube hWcur_clear hbcur_dist hAv1 hAv2 hAv3
          refine (head_gp_vertex_move_cube_step R u₀ b_cur b_gp u₂ rest hWcur_simple
            hWcur_cube hb_gp_cube hAv1 hAv2 hAv3 ?_ ?_).2.2
          · intro j hj2 hj1 hj x hx y hy
            let W_cur := u₀ :: b_cur :: u₂ :: rest
            have hi0 : 0 < W_cur.length := by simp [W_cur]
            have hi01 : (0 + 1) % W_cur.length < W_cur.length :=
              Nat.mod_lt _ (by simp [W_cur])
            have hj1_mod : (j + 1) % W_cur.length < W_cur.length :=
              Nat.mod_lt _ (by simp [W_cur])
            have h0_eq : W_cur[0]'hi0 = u₀ := rfl
            have h01_eq : W_cur[(0 + 1) % W_cur.length]'hi01 = b_cur := by
              have hmod1 : (0 + 1) % W_cur.length = 1 :=
                Nat.mod_eq_of_lt (by simp [W_cur])
              calc W_cur[(0 + 1) % W_cur.length]'hi01
                  = W_cur[1]'(by simp [W_cur]) := hGetEq W_cur _ _ hi01 _ hmod1
                _ = b_cur := rfl
            have hj1_eq : W_cur[j + 1]'hj1 = W_cur[(j + 1) % W_cur.length]'hj1_mod :=
              hGetEq W_cur _ _ hj1 hj1_mod (Nat.mod_eq_of_lt hj1).symm
            rw [← h0_eq, ← h01_eq] at hx
            rw [hj1_eq] at hy
            have h0j : (0 : ℕ) ≠ j := by omega
            have h01j : (0 + 1) % W_cur.length ≠ j := by
              rw [Nat.mod_eq_of_lt (by simp [W_cur])]
              omega
            have hj10 : (j + 1) % W_cur.length ≠ 0 := by
              rw [Nat.mod_eq_of_lt hj1]
              omega
            have hge := hWcur_clear 0 j hi0 hj hi01 hj1_mod h0j h01j hj10 x hx y hy
            linarith
          · intro j hj3 hj hj1 x hx y hy
            let W_cur := u₀ :: b_cur :: u₂ :: rest
            have hi1 : 1 < W_cur.length := by simp [W_cur]
            have hi12 : (1 + 1) % W_cur.length < W_cur.length :=
              Nat.mod_lt _ (by simp [W_cur])
            have h1_eq : W_cur[1]'hi1 = b_cur := rfl
            have h12_eq : W_cur[(1 + 1) % W_cur.length]'hi12 = u₂ := by
              have hmod2 : (1 + 1) % W_cur.length = 2 :=
                Nat.mod_eq_of_lt (by simp [W_cur])
              calc W_cur[(1 + 1) % W_cur.length]'hi12
                  = W_cur[2]'(by simp [W_cur]) := hGetEq W_cur _ _ hi12 _ hmod2
                _ = u₂ := rfl
            rw [← h1_eq, ← h12_eq] at hx
            have h1j : (1 : ℕ) ≠ j := by omega
            have h12j : (1 + 1) % W_cur.length ≠ j := by
              rw [Nat.mod_eq_of_lt (by simp [W_cur])]
              omega
            have hj11 : (j + 1) % W_cur.length ≠ 1 := by
              rw [hWcur_len, hMod2n (j + 1) (by omega)]
              split_ifs <;> omega
            have hge := hWcur_clear 1 j hi1 hj hi12 hj1 h1j h12j hj11 x hx y hy
            linarith
        have hMove1 : Relation.ReflTransGen (CubePLStep R) Z₁ (u₀ :: b_gp :: u₂ :: rest) := by
          rw [hZ₁_eq]
          apply hApplyHeadMove b (hZ₁_eq ▸ hZ₁_len) (hZ₁_eq ▸ hZ₁_simple)
            (hZ₁_eq ▸ hZ₁_cube) (hZ₁_eq ▸ hZ₁_clear) hb_gp_b_clear
          · exact hb_gp_avoid (u₀, b, u₂) (by simp [triples])
          · intro _
            exact hb_gp_avoid (W₁[W₁.length - 1]'hW₁_n1, u₀, b) (by simp [triples])
          · intro _
            exact hb_gp_avoid (b, u₂, W₁[3 % W₁.length]'hW₁_3) (by simp [triples])
        have hMove2 : Relation.ReflTransGen (CubePLStep R) Z₂ (u₀ :: b_gp :: u₂ :: rest) := by
          rw [hZ₂_eq]
          apply hApplyHeadMove b'' (hZ₂_eq ▸ hZ₂_len) (hZ₂_eq ▸ hZ₂_simple)
            (hZ₂_eq ▸ hZ₂_cube) (hZ₂_eq ▸ hZ₂_clear) hb_gp_b''_clear
          · exact hb_gp_avoid (u₀, b'', u₂) (by simp [triples])
          · intro _
            exact hb_gp_avoid (W₂[W₂.length - 1]'hW₂_n1, u₀, b'') (by simp [triples])
          · intro _
            exact hb_gp_avoid (b'', u₂, W₂[3 % W₂.length]'hW₂_3) (by simp [triples])
        have hStep_k : Relation.ReflTransGen (CubePLStep R) (W k) (W (k + 1)) :=
          Relation.ReflTransGen.trans hRT_Wk_Z₁
            (Relation.ReflTransGen.trans hMove1
              (Relation.ReflTransGen.trans (hCubePLStepSymm hMove2)
                (hCubePLStepSymm hRT_Wk1_Z₂)))
        exact Relation.ReflTransGen.trans hRT_prev hStep_k
    have hWn : W n = U' := by
      dsimp only [W, n]
      rw [← hLen, List.take_length, hLen, List.drop_length, List.append_nil]
    rw [← hWn]
    exact hStepChain n (le_refl n)
  
  have hc₀_open : c₀ ∈ openCube3 R :=
    hBallInOpen (Metric.mem_closedBall_self (le_of_lt hr₀))
  have hn_ne : P₁.vertices.length ≠ 0 := by
    have := P₁.three_le
    omega
  let ε : ℝ := min (1 / 2) (r₀ / (4 * R))
  have h4R_pos : 0 < 4 * R := by linarith
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hr₀ h4R_pos)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_ratio : ε ≤ r₀ / (4 * R) := min_le_right _ _
  let α : ℝ → ℝ := fun t => (1 - t) + t * ε
  let V : ℝ → List R3 := fun t => P₁.vertices.map (fun v => c₀ + α t • (v - c₀))
  let P_small : PLKnot := ⟨V 1, by simp only [V, List.length_map]; exact P₁.three_le⟩
  have hα_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, ε ≤ α t ∧ α t ≤ 1 := by
    intro t ⟨ht0, ht1⟩
    dsimp only [α]
    constructor
    · nlinarith
    · nlinarith
  have hSimpleV : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSimplePoly (V t) := by
    intro t ht
    have hαt_pos : 0 < α t := lt_of_lt_of_le hε_pos (hα_bounds t ht).1
    have hαt_ne : α t ≠ 0 := ne_of_gt hαt_pos
    refine ⟨by simp only [V, List.length_map]; exact P₁.three_le, ?_⟩
    intro s₁ hs₁ s₂ hs₂ hEq
    simp only [V, List.length_map] at hs₁ hs₂
    dsimp only [V] at hEq
    rw [hPlCurveHomothety P₁.vertices hn_ne c₀ (α t) s₁,
        hPlCurveHomothety P₁.vertices hn_ne c₀ (α t) s₂] at hEq
    have hSmulEq : α t • (plCurve P₁.vertices s₁ - c₀) = α t • (plCurve P₁.vertices s₂ - c₀) :=
      add_left_cancel hEq
    have hSubEq : plCurve P₁.vertices s₁ - c₀ = plCurve P₁.vertices s₂ - c₀ :=
      (smul_right_inj hαt_ne).mp hSmulEq
    have hCurveEq : plCurve P₁.vertices s₁ = plCurve P₁.vertices s₂ :=
      sub_left_inj.mp hSubEq
    exact hSimple₁ s₁ s₂ hs₁ hs₂ hCurveEq
  have hOpenV : ∀ t ∈ Set.Icc (0 : ℝ) 1, plPolyImage (V t) ⊆ openCube3 R := by
    intro t ht y hy
    rcases hy with ⟨s, hs, rfl⟩
    simp only [V, List.length_map] at hs
    have hx_open : plCurve P₁.vertices s ∈ openCube3 R := hInCube ⟨s, hs, rfl⟩
    have hαt_pos : 0 < α t := lt_of_lt_of_le hε_pos (hα_bounds t ht).1
    have h1αt_nonneg : 0 ≤ 1 - α t := by linarith [(hα_bounds t ht).2]
    dsimp only [V]
    rw [hPlCurveHomothety P₁.vertices hn_ne c₀ (α t) s]
    intro i
    have hcoord_eq : (c₀ + α t • (plCurve P₁.vertices s - c₀)) i =
        (1 - α t) * c₀ i + α t * plCurve P₁.vertices s i := by
      simp
      ring
    rw [hcoord_eq]
    have htri : |(1 - α t) * c₀ i + α t * plCurve P₁.vertices s i| ≤
        (1 - α t) * |c₀ i| + α t * |plCurve P₁.vertices s i| := by
      calc |(1 - α t) * c₀ i + α t * plCurve P₁.vertices s i|
          ≤ |(1 - α t) * c₀ i| + |α t * plCurve P₁.vertices s i| := abs_add_le _ _
        _ = |1 - α t| * |c₀ i| + |α t| * |plCurve P₁.vertices s i| := by rw [abs_mul, abs_mul]
        _ = (1 - α t) * |c₀ i| + α t * |plCurve P₁.vertices s i| := by
            rw [abs_of_nonneg h1αt_nonneg, abs_of_nonneg (le_of_lt hαt_pos)]
    have hc_lt : |c₀ i| < R := hc₀_open i
    have hx_lt : |plCurve P₁.vertices s i| < R := hx_open i
    nlinarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hSimple_small : P_small.IsSimple := by
    have hV1 : IsSimplePoly (V 1) := hSimpleV 1 h1_mem
    exact fun s₁ s₂ hs₁ hs₂ hEq => hV1.2 s₁ hs₁ s₂ hs₂ hEq
  have hSmallInBall : P_small.image ⊆ Metric.closedBall c₀ r₀ := by
    rintro y ⟨s, hs, rfl⟩
    have hs_P1 : s ∈ Set.Ico (0 : ℝ) (P₁.vertices.length : ℝ) := by
      simpa only [P_small, V, List.length_map] using hs
    let x : R3 := plCurve P₁.vertices s
    have hx_open : x ∈ openCube3 R := hInCube ⟨s, hs_P1, rfl⟩
    have hy_eq : plCurve P_small.vertices s = c₀ + ε • (x - c₀) := by
      change plCurve (V 1) s = c₀ + ε • (x - c₀)
      dsimp only [V]
      rw [hPlCurveHomothety P₁.vertices hn_ne c₀ (α 1) s]
      have hα1 : α 1 = ε := by dsimp only [α]; ring
      rw [hα1]
    rw [hy_eq, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt hε_pos)]
    have hCoordSq : ∀ i : Fin 3, ((x - c₀) i) ^ 2 < 4 * R ^ 2 := by
      intro i
      have hxi : |x i| < R := hx_open i
      have hci : |c₀ i| < R := hc₀_open i
      have hdiff_abs : |(x - c₀) i| < 2 * R := by
        have hsub : (x - c₀) i = x i - c₀ i := by simp
        rw [hsub]
        have htri : |x i - c₀ i| ≤ |x i| + |c₀ i| := abs_sub _ _
        linarith
      have hsq_abs : |(x - c₀) i| ^ 2 < (2 * R) ^ 2 := by nlinarith [abs_nonneg ((x - c₀) i)]
      simpa only [sq_abs] using (by linarith [hsq_abs] : |(x - c₀) i| ^ 2 < 4 * R ^ 2)
    have hNormSq : ‖x - c₀‖ ^ 2 < (4 * R) ^ 2 := by
      have hEqSq : ‖x - c₀‖ ^ 2 = ((x - c₀) 0) ^ 2 + ((x - c₀) 1) ^ 2 + ((x - c₀) 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      have h0 := hCoordSq 0
      have h1 := hCoordSq 1
      have h2 := hCoordSq 2
      nlinarith
    have hNormLt : ‖x - c₀‖ < 4 * R := by
      nlinarith [norm_nonneg (x - c₀)]
    have hR_ne : R ≠ 0 := ne_of_gt hR
    calc ε * ‖x - c₀‖
        ≤ (r₀ / (4 * R)) * (4 * R) :=
          mul_le_mul hε_le_ratio (le_of_lt hNormLt) (norm_nonneg _) (le_of_lt (div_pos hr₀ h4R_pos))
      _ = r₀ := by field_simp [hR_ne]
  let ρOf : Set.Icc (0 : ℝ) 1 → ℝ :=
    fun x => Classical.choose (hLocalCubePerturb (V x.1) (hSimpleV x.1 x.2) (hOpenV x.1 x.2))
  have hρ_spec : ∀ x : Set.Icc (0 : ℝ) 1,
      0 < ρOf x ∧ ∀ (U' : List R3), U'.length = (V x.1).length →
        (∀ i : ℕ, ∀ hi' : i < U'.length, ∀ hi : i < (V x.1).length,
          ‖U'[i]'hi' - (V x.1)[i]'hi‖ < ρOf x) →
        Relation.ReflTransGen (CubePLStep R) (V x.1) U' :=
    fun x => Classical.choose_spec (hLocalCubePerturb (V x.1) (hSimpleV x.1 x.2) (hOpenV x.1 x.2))
  let O : Set.Icc (0 : ℝ) 1 → Set ℝ := fun x =>
    ⋂ i : Fin P₁.vertices.length,
      {t : ℝ | ‖(c₀ + α t • (P₁.vertices[i.val]'i.isLt - c₀)) -
                (c₀ + α x.1 • (P₁.vertices[i.val]'i.isLt - c₀))‖ < ρOf x}
  have hα_cont : Continuous α :=
    (continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)
  have hO_open : ∀ x : Set.Icc (0 : ℝ) 1, IsOpen (O x) := by
    intro x
    apply isOpen_iInter_of_finite
    intro i
    have hpt_cont : Continuous (fun t : ℝ => c₀ + α t • (P₁.vertices[i.val]'i.isLt - c₀)) :=
      continuous_const.add (hα_cont.smul continuous_const)
    exact isOpen_lt (hpt_cont.sub continuous_const).norm continuous_const
  have hO_self : ∀ x : Set.Icc (0 : ℝ) 1, x.1 ∈ O x := by
    intro x
    rw [Set.mem_iInter]
    intro i
    change ‖(c₀ + α x.1 • (P₁.vertices[i.val]'i.isLt - c₀)) -
            (c₀ + α x.1 • (P₁.vertices[i.val]'i.isLt - c₀))‖ < ρOf x
    rw [sub_self, norm_zero]
    exact (hρ_spec x).1
  have hO_step : ∀ (x : Set.Icc (0 : ℝ) 1) {t : ℝ},
      t ∈ O x → Relation.ReflTransGen (CubePLStep R) (V x.1) (V t) := by
    intro x t ht
    apply (hρ_spec x).2 (V t)
    · simp [V]
    · intro i hi' hi
      have hiP : i < P₁.vertices.length := by simpa [V] using hi
      have hVt_i : (V t)[i]'hi' = c₀ + α t • (P₁.vertices[i]'hiP - c₀) := by simp [V]
      have hVx_i : (V x.1)[i]'hi = c₀ + α x.1 • (P₁.vertices[i]'hiP - c₀) := by simp [V]
      rw [hVt_i, hVx_i]
      exact Set.mem_iInter.mp ht ⟨i, hiP⟩
  let U_yes : Set ℝ :=
    ⋃ (x : Set.Icc (0 : ℝ) 1) (_ : Relation.ReflTransGen (CubePLStep R) (V 0) (V x.1)), O x
  let U_no : Set ℝ :=
    ⋃ (x : Set.Icc (0 : ℝ) 1) (_ : ¬ Relation.ReflTransGen (CubePLStep R) (V 0) (V x.1)), O x
  have hU_yes_open : IsOpen U_yes :=
    isOpen_iUnion (fun x => isOpen_iUnion (fun _ => hO_open x))
  have hU_no_open : IsOpen U_no :=
    isOpen_iUnion (fun x => isOpen_iUnion (fun _ => hO_open x))
  have hDisj : Disjoint U_yes U_no := by
    rw [Set.disjoint_left]
    intro t ht_yes ht_no
    rcases Set.mem_iUnion.mp ht_yes with ⟨x₁, hx₁⟩
    rcases Set.mem_iUnion.mp hx₁ with ⟨hRT₁, htO₁⟩
    rcases Set.mem_iUnion.mp ht_no with ⟨x₂, hx₂⟩
    rcases Set.mem_iUnion.mp hx₂ with ⟨hNotRT₂, htO₂⟩
    have h1t : Relation.ReflTransGen (CubePLStep R) (V x₁.1) (V t) := hO_step x₁ htO₁
    have h2t : Relation.ReflTransGen (CubePLStep R) (V x₂.1) (V t) := hO_step x₂ htO₂
    exact hNotRT₂ (Relation.ReflTransGen.trans hRT₁
      (Relation.ReflTransGen.trans h1t (hCubePLStepSymm h2t)))
  have hCover : Set.Icc (0 : ℝ) 1 ⊆ U_yes ∪ U_no := by
    intro t ht
    by_cases h : Relation.ReflTransGen (CubePLStep R) (V 0) (V t)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Set.mem_iUnion.mpr ⟨h, hO_self ⟨t, ht⟩⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Set.mem_iUnion.mpr ⟨h, hO_self ⟨t, ht⟩⟩⟩)
  have hNonempty : (Set.Icc (0 : ℝ) 1 ∩ U_yes).Nonempty :=
    ⟨0, h0_mem,
      Set.mem_iUnion.mpr ⟨⟨0, h0_mem⟩,
        Set.mem_iUnion.mpr ⟨Relation.ReflTransGen.refl, hO_self ⟨0, h0_mem⟩⟩⟩⟩
  have hSub_yes : Set.Icc (0 : ℝ) 1 ⊆ U_yes :=
    IsPreconnected.subset_left_of_subset_union hU_yes_open hU_no_open hDisj hCover hNonempty
      isPreconnected_Icc
  have h1_yes : (1 : ℝ) ∈ U_yes := hSub_yes h1_mem
  rcases Set.mem_iUnion.mp h1_yes with ⟨x₁, hx₁⟩
  rcases Set.mem_iUnion.mp hx₁ with ⟨hRT₀₁, h1_O⟩
  have hRT_V0_V1 : Relation.ReflTransGen (CubePLStep R) (V 0) (V 1) :=
    Relation.ReflTransGen.trans hRT₀₁ (hO_step x₁ h1_O)
  have hV0_eq : V 0 = P₁.vertices := by
    have hα0 : α 0 = 1 := by dsimp only [α]; ring
    simp [V, hα0]
  have hV1_eq : V 1 = P_small.vertices := rfl
  rw [hV0_eq, hV1_eq] at hRT_V0_V1
  exact ⟨P_small, hSimple_small, hSmallInBall, hRT_V0_V1⟩

