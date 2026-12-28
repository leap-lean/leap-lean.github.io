import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem two_sided_collar_neighborhood_and_ceilings (hTK : PAOrientedToolkitProp)
    (V_out O_sub : Set R3)
    (σ_ori c : ℝ)
    (β_out β_in Φ_col f_ann : R3 → R3)
    (domTris : List AnnTri3)
    (charts : List AlignedCollarChart)
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (hChartSys : IsAlignedCollarChartSystem V_out O_sub σ_ori c β_out β_in Φ_col f_ann domTris charts) :
    ∃ (δ_sep : ℝ) (M_plus M_minus : Set R3) (Φ_hat : ℕ → R3 → ℝ),
      M_plus ∩ M_minus = f_ann '' annModelMid ∧
      IsOneSidedPushSystem V_out O_sub Φ_col f_ann δ_sep M_plus charts Φ_hat ∧
      IsOneSidedPushSystem V_out O_sub Φ_col f_ann δ_sep M_minus (charts.map flipCollarChart) Φ_hat :=
by
  classical
  
  have hSelfPA :
      (∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
        IsPolyCellPartition X cells_X →
        X ⊆ Y →
        IsPiecewiseAffineMapOn Y F →
        IsPiecewiseAffineMapOn X F) ∧
      ((∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) ∧
       (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) ∧
       (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
         IsGlobalPA (fun x => f x + g x) ∧
         IsGlobalPA (fun x => f x - g x) ∧
         IsGlobalPA (fun x => max (f x) (g x)) ∧
         IsGlobalPA (fun x => min (f x) (g x))) ∧
       (∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
         IsPolyCellPartition X cells_X →
         IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
         IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)))) ∧
      (∀ (M : Set R3) (f g : R3 → ℝ),
        IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (f y) 0 0) →
        IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (g y) 0 0) →
        IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (max (f y) (g y)) 0 0)) := by
    have hCompPA := hTK.1
    clear hTK hPA_Φcol hPA_f hInj_f hChartSys
    have hRestr : ∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
        IsPolyCellPartition X cells_X →
        X ⊆ Y →
        IsPiecewiseAffineMapOn Y F →
        IsPiecewiseAffineMapOn X F := by
      intro X Y cells_X F hPart_X hXY hPA_F
      have hPA_id : IsPiecewiseAffineMapOn X (fun x => x) :=
        ⟨continuousOn_id, cells_X, hPart_X, fun H _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩
      exact hCompPA X Y (fun x => x) F hPA_id (fun _ hx => hXY hx) hPA_F
    have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_biInter fun p _ =>
        isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hPolyConv : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hAppendSet : ∀ H₁ H₂ : PolyCell3,
        polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
      intro H₁ H₂
      ext x
      simp only [polyCellSet, List.mem_append, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
        fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
    have hCommonRef : ∀ (X : Set R3) (cells₁ cells₂ : List PolyCell3),
        IsPolyCellPartition X cells₁ →
        IsPolyCellPartition X cells₂ →
        ∃ cells₁₂ : List PolyCell3,
          IsPolyCellPartition X cells₁₂ ∧
          ∀ Q ∈ cells₁₂,
            (∃ H₁ ∈ cells₁, polyCellSet Q ⊆ polyCellSet H₁) ∧
            (∃ H₂ ∈ cells₂, polyCellSet Q ⊆ polyCellSet H₂) := by
      intro X cells₁ cells₂ hP₁ hP₂
      let allPairs : List (Fin cells₁.length × Fin cells₂.length) :=
        (List.finRange cells₁.length).flatMap (fun i₁ =>
          (List.finRange cells₂.length).map (fun i₂ => (i₁, i₂)))
      have hNodupProd : ∀ (L : List (Fin cells₁.length)), L.Nodup →
          (L.flatMap (fun i₁ => (List.finRange cells₂.length).map (fun i₂ => (i₁, i₂)))).Nodup := by
        intro L hNL
        induction L with
        | nil => simp
        | cons a as ih =>
          rw [List.flatMap_cons, List.nodup_append]
          rcases List.nodup_cons.mp hNL with ⟨ha_not, hNas⟩
          refine ⟨(List.nodup_finRange _).map (fun x y h => (Prod.mk.inj h).2), ih hNas, ?_⟩
          intro p hp₁ q hp₂ hEq
          rcases List.mem_map.mp hp₁ with ⟨i₂, _, rfl⟩
          rcases List.mem_flatMap.mp hp₂ with ⟨b, hb, hp_b⟩
          rcases List.mem_map.mp hp_b with ⟨j₂, _, rfl⟩
          exact ha_not ((Prod.mk.inj hEq).1 ▸ hb)
      have hNodupAll : allPairs.Nodup := hNodupProd _ (List.nodup_finRange _)
      let pairs := allPairs.filter (fun ij =>
        @decide ((interior (polyCellSet (cells₁[ij.1] ++ cells₂[ij.2]))).Nonempty)
          (Classical.propDecidable _))
      have hNodupPairs : pairs.Nodup := hNodupAll.filter _
      let cells₁₂ : List PolyCell3 := pairs.map (fun ij => cells₁[ij.1] ++ cells₂[ij.2])
      refine ⟨cells₁₂, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro Q hQ
        rcases List.mem_map.mp hQ with ⟨ij, hij, rfl⟩
        exact of_decide_eq_true (List.mem_filter.mp hij).2
      · intro k₁ k₂ hk
        have hk₁_lt : k₁.val < pairs.length := by simpa [cells₁₂] using k₁.isLt
        have hk₂_lt : k₂.val < pairs.length := by simpa [cells₁₂] using k₂.isLt
        have hne_idx : k₁.val ≠ k₂.val := fun h => hk (Fin.ext h)
        have hne_pair : pairs[k₁.val]'hk₁_lt ≠ pairs[k₂.val]'hk₂_lt :=
          fun hEq => hne_idx ((hNodupPairs.getElem_inj_iff).mp hEq)
        let p₁ := pairs[k₁.val]'hk₁_lt
        let p₂ := pairs[k₂.val]'hk₂_lt
        have hGet₁ : cells₁₂[k₁] = cells₁[p₁.1] ++ cells₂[p₁.2] := by simp [cells₁₂, p₁]
        have hGet₂ : cells₁₂[k₂] = cells₁[p₂.1] ++ cells₂[p₂.2] := by simp [cells₁₂, p₂]
        rw [hGet₁, hGet₂, hAppendSet, hAppendSet, interior_inter, interior_inter]
        by_cases h1 : p₁.1 = p₂.1
        · have h2 : p₁.2 ≠ p₂.2 := fun h => hne_pair (Prod.ext h1 h)
          exact (hP₂.2.1 p₁.2 p₂.2 h2).mono Set.inter_subset_right Set.inter_subset_right
        · exact (hP₁.2.1 p₁.1 p₂.1 h1).mono Set.inter_subset_left Set.inter_subset_left
      · let S : Set R3 := {x : R3 | ∃ Q ∈ cells₁₂, x ∈ polyCellSet Q}
        have hS_closed : IsClosed S := by
          have hEqS : S = ⋃ Q ∈ cells₁₂, polyCellSet Q := by ext x; simp [S]
          rw [hEqS]
          exact cells₁₂.finite_toSet.isClosed_biUnion fun Q _ => hPolyClosed Q
        have hS_sub : S ⊆ X := by
          rintro x ⟨Q, hQ, hxQ⟩
          rcases List.mem_map.mp hQ with ⟨ij, _, rfl⟩
          rw [hAppendSet] at hxQ
          rw [hP₁.2.2]
          exact ⟨cells₁[ij.1], List.getElem_mem ij.1.isLt, hxQ.1⟩
        refine Set.Subset.antisymm ?_ hS_sub
        let U₁ : Set R3 := ⋃ i₁ : Fin cells₁.length, interior (polyCellSet cells₁[i₁])
        let U₂ : Set R3 := ⋃ i₂ : Fin cells₂.length, interior (polyCellSet cells₂[i₂])
        have hOpenU₁ : IsOpen U₁ := isOpen_iUnion fun _ => isOpen_interior
        have hU₁_sub : U₁ ⊆ X := by
          intro x hx
          rcases Set.mem_iUnion.mp hx with ⟨i₁, hx₁⟩
          rw [hP₁.2.2]
          exact ⟨cells₁[i₁], List.getElem_mem i₁.isLt, interior_subset hx₁⟩
        have hX_cl₁ : X ⊆ closure U₁ := by
          intro x hx
          rw [hP₁.2.2] at hx
          rcases hx with ⟨H, hH, hxH⟩
          rcases List.mem_iff_getElem.mp hH with ⟨n, hn, rfl⟩
          let i₁ : Fin cells₁.length := ⟨n, hn⟩
          have hClEq : closure (interior (polyCellSet cells₁[i₁])) = polyCellSet cells₁[i₁] :=
            ((hPolyConv _).closure_interior_eq_closure_of_nonempty_interior
              (hP₁.1 _ (List.getElem_mem hn))).trans (hPolyClosed _).closure_eq
          exact closure_mono (Set.subset_iUnion (fun i : Fin cells₁.length =>
            interior (polyCellSet cells₁[i])) i₁) (hClEq.symm ▸ hxH)
        have hX_cl₂ : X ⊆ closure U₂ := by
          intro x hx
          rw [hP₂.2.2] at hx
          rcases hx with ⟨H, hH, hxH⟩
          rcases List.mem_iff_getElem.mp hH with ⟨n, hn, rfl⟩
          let i₂ : Fin cells₂.length := ⟨n, hn⟩
          have hClEq : closure (interior (polyCellSet cells₂[i₂])) = polyCellSet cells₂[i₂] :=
            ((hPolyConv _).closure_interior_eq_closure_of_nonempty_interior
              (hP₂.1 _ (List.getElem_mem hn))).trans (hPolyClosed _).closure_eq
          exact closure_mono (Set.subset_iUnion (fun i : Fin cells₂.length =>
            interior (polyCellSet cells₂[i])) i₂) (hClEq.symm ▸ hxH)
        intro x hx
        change x ∈ S
        rw [← hS_closed.closure_eq, mem_closure_iff]
        intro V hOpenV hxV
        obtain ⟨y, hyV, hyU₁⟩ := mem_closure_iff.mp (hX_cl₁ hx) V hOpenV hxV
        obtain ⟨w, ⟨hwV, hwU₁⟩, hwU₂⟩ :=
          mem_closure_iff.mp (hX_cl₂ (hU₁_sub hyU₁)) (V ∩ U₁) (hOpenV.inter hOpenU₁) ⟨hyV, hyU₁⟩
        rcases Set.mem_iUnion.mp hwU₁ with ⟨i₁, hw₁⟩
        rcases Set.mem_iUnion.mp hwU₂ with ⟨i₂, hw₂⟩
        have hw_int : w ∈ interior (polyCellSet (cells₁[i₁] ++ cells₂[i₂])) := by
          rw [hAppendSet, interior_inter]
          exact ⟨hw₁, hw₂⟩
        have hMemAll : (i₁, i₂) ∈ allPairs :=
          List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁,
            List.mem_map.mpr ⟨i₂, List.mem_finRange i₂, rfl⟩⟩
        have hMemPairs : (i₁, i₂) ∈ pairs :=
          List.mem_filter.mpr ⟨hMemAll, decide_eq_true ⟨w, hw_int⟩⟩
        have hQ_mem : cells₁[i₁] ++ cells₂[i₂] ∈ cells₁₂ :=
          List.mem_map.mpr ⟨(i₁, i₂), hMemPairs, rfl⟩
        exact ⟨w, hwV, cells₁[i₁] ++ cells₂[i₂], hQ_mem, interior_subset hw_int⟩
      · intro Q hQ
        rcases List.mem_map.mp hQ with ⟨ij, _, rfl⟩
        refine ⟨⟨cells₁[ij.1], List.getElem_mem ij.1.isLt, fun x hx => ((hAppendSet _ _) ▸ hx).1⟩,
          ⟨cells₂[ij.2], List.getElem_mem ij.2.isLt, fun x hx => ((hAppendSet _ _) ▸ hx).2⟩⟩
    have hUnivPart : IsPolyCellPartition Set.univ [[]] := by
      have hSet : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_singleton] at hH; subst hH
        rw [hSet, interior_univ]; exact ⟨0, trivial⟩
      · intro i j hij
        exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; dsimp at *; omega)) hij
      · ext x; simp [hSet]
    have hHalfspacePart : ∀ (w : R3) (d : ℝ), w ≠ 0 →
        IsPolyCellPartition Set.univ [[(w, d)], [(-w, -d)]] := by
      intro w d hw
      let P₀ : PolyCell3 := [(w, d)]
      let P₁ : PolyCell3 := [(-w, -d)]
      have hSet₀ : polyCellSet P₀ = {x : R3 | inner ℝ w x ≤ d} := by
        ext x; simp [polyCellSet, P₀]
      have hSet₁ : polyCellSet P₁ = {x : R3 | d ≤ inner ℝ w x} := by
        ext x; simp [polyCellSet, P₁, inner_neg_left]
      have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hnw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hnw_pos
      have hnw2_ne : ‖w‖ ^ 2 ≠ 0 := ne_of_gt hnw2_pos
      have hOpen₀ : IsOpen {x : R3 | inner ℝ w x < d} :=
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
      have hOpen₁ : IsOpen {x : R3 | d < inner ℝ w x} :=
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl
        · refine ⟨((d - 1) / (‖w‖ ^ 2)) • w, hOpen₀.subset_interior_iff.mpr ?_ ?_⟩
          · rw [hSet₀]; intro x hx; have hx' : inner ℝ w x < d := hx; exact le_of_lt hx'
          · change inner ℝ w (((d - 1) / (‖w‖ ^ 2)) • w) < d
            rw [inner_smul_right, real_inner_self_eq_norm_sq]
            have hEq : (d - 1) / (‖w‖ ^ 2) * ‖w‖ ^ 2 = d - 1 := div_mul_cancel₀ _ hnw2_ne
            linarith
        · refine ⟨((d + 1) / (‖w‖ ^ 2)) • w, hOpen₁.subset_interior_iff.mpr ?_ ?_⟩
          · rw [hSet₁]; intro x hx; have hx' : d < inner ℝ w x := hx; exact le_of_lt hx'
          · change d < inner ℝ w (((d + 1) / (‖w‖ ^ 2)) • w)
            rw [inner_smul_right, real_inner_self_eq_norm_sq]
            have hEq : (d + 1) / (‖w‖ ^ 2) * ‖w‖ ^ 2 = d + 1 := div_mul_cancel₀ _ hnw2_ne
            linarith
      · intro i j hij
        have hDisj₀₁ : Disjoint (interior (polyCellSet P₀)) (interior (polyCellSet P₁)) := by
          rw [Set.disjoint_left]
          intro z hz₀ hz₁
          obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz₀
          let y : R3 := z + (r / (2 * ‖w‖)) • w
          have hy_ball : y ∈ Metric.ball z r := by
            rw [Metric.mem_ball, dist_eq_norm, show y - z = (r / (2 * ‖w‖)) • w by dsimp [y]; abel,
                norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hr) (by positivity))]
            have hmul : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp [ne_of_gt hnw_pos]
            linarith
          have hy₀ : inner ℝ w y ≤ d := by
            have := interior_subset (hBall hy_ball); rwa [hSet₀] at this
          have hz₁' : d ≤ inner ℝ w z := by
            have := interior_subset hz₁; rwa [hSet₁] at this
          have hy_expand : inner ℝ w y = inner ℝ w z + (r / 2) * ‖w‖ := by
            dsimp [y]
            rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [ne_of_gt hnw_pos]
          have hpos_prod : 0 < (r / 2) * ‖w‖ := mul_pos (half_pos hr) hnw_pos
          linarith
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simpa [P₀, P₁] using hDisj₀₁
        · simpa [P₀, P₁] using hDisj₀₁.symm
        · exact absurd rfl hij
      · ext x
        change True ↔ ∃ H ∈ [P₀, P₁], x ∈ polyCellSet H
        simp only [true_iff, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, hSet₀, hSet₁, Set.mem_ofPred_eq]
        exact le_total (inner ℝ w x) d
    have hPlanesPart : ∀ planes : List (R3 × ℝ),
        ∃ cells_p : List PolyCell3,
          IsPolyCellPartition Set.univ cells_p ∧
          ∀ Q ∈ cells_p, ∀ p ∈ planes,
            (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x) := by
      intro planes
      induction planes with
      | nil => exact ⟨[[]], hUnivPart, by simp⟩
      | cons p ps ih =>
        obtain ⟨cells_ps, hPart_ps, hSign_ps⟩ := ih
        by_cases hw : p.1 = 0
        · refine ⟨cells_ps, hPart_ps, ?_⟩
          intro Q hQ q hq
          rcases List.mem_cons.mp hq with rfl | hq_ps
          · rw [hw]
            rcases le_total (0 : ℝ) q.2 with hle | hge
            · left; intro x _; simpa using hle
            · right; intro x _; simpa using hge
          · exact hSign_ps Q hQ q hq_ps
        · obtain ⟨cells_ref, hPart_ref, hSub_ref⟩ :=
            hCommonRef Set.univ cells_ps [[(p.1, p.2)], [(-p.1, -p.2)]]
              hPart_ps (hHalfspacePart p.1 p.2 hw)
          refine ⟨cells_ref, hPart_ref, ?_⟩
          intro Q hQ q hq
          obtain ⟨⟨H₁, hH₁, hSub₁⟩, ⟨H₂, hH₂, hSub₂⟩⟩ := hSub_ref Q hQ
          rcases List.mem_cons.mp hq with rfl | hq_ps
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH₂
            rcases hH₂ with rfl | rfl
            · left; intro x hx; exact hSub₂ hx (q.1, q.2) (List.mem_singleton.mpr rfl)
            · right; intro x hx
              have h1 := hSub₂ hx (-q.1, -q.2) (List.mem_singleton.mpr rfl)
              dsimp only at h1; rw [inner_neg_left] at h1; linarith
          · rcases hSign_ps H₁ hH₁ q hq_ps with hle | hge
            · left; intro x hx; exact hle x (hSub₁ hx)
            · right; intro x hx; exact hge x (hSub₁ hx)
    have hMkAff3 : ∀ (w₀ w₁ w₂ : R3) (c₀ c₁ c₂ : ℝ),
        ∃ A : R3 →ᵃ[ℝ] R3, ∀ x : R3,
          A x = BraidClosure.mkR3 (inner ℝ w₀ x + c₀) (inner ℝ w₁ x + c₁) (inner ℝ w₂ x + c₂) := by
      intro w₀ w₁ w₂ c₀ c₁ c₂
      let L : R3 →ₗ[ℝ] R3 := {
        toFun := fun v => BraidClosure.mkR3 (inner ℝ w₀ v) (inner ℝ w₁ v) (inner ℝ w₂ v)
        map_add' := fun u v => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
        map_smul' := fun r v => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right]
      }
      refine ⟨{
        toFun := fun x => BraidClosure.mkR3 (inner ℝ w₀ x + c₀) (inner ℝ w₁ x + c₁) (inner ℝ w₂ x + c₂)
        linear := L
        map_vadd' := fun p v => by
          ext i; fin_cases i <;> simp [L, BraidClosure.mkR3, vadd_eq_add, inner_add_right] <;> ring
      }, fun _ => rfl⟩
    have hGPA_aff : ∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c) := by
      intro w c
      refine ⟨(continuous_const.inner continuous_id).add continuous_const, [[]], hUnivPart, ?_⟩
      intro H _; exact ⟨w, c, fun _ _ => rfl⟩
    have hGPA_smul : ∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x) := by
      intro a f ⟨hCont, cells, hPart, hAff⟩
      refine ⟨continuous_const.mul hCont, cells, hPart, ?_⟩
      intro H hH
      obtain ⟨w, c, hEq⟩ := hAff H hH
      refine ⟨a • w, a * c, fun x hx => ?_⟩
      dsimp only
      rw [hEq x hx, inner_smul_left]
      simp; ring
    have hGPA_posPart : ∀ h : R3 → ℝ, IsGlobalPA h → IsGlobalPA (fun x => max 0 (h x)) := by
      intro h ⟨hCont, cells, hPart, hAff⟩
      let planes : List (R3 × ℝ) :=
        cells.attach.map (fun q =>
          (Classical.choose (hAff q.1 q.2), -(Classical.choose (Classical.choose_spec (hAff q.1 q.2)))))
      obtain ⟨cells_pl, hPart_pl, hSign_pl⟩ := hPlanesPart planes
      obtain ⟨cells_f, hPart_f, hSub_f⟩ := hCommonRef Set.univ cells cells_pl hPart hPart_pl
      refine ⟨continuous_const.max hCont, cells_f, hPart_f, ?_⟩
      intro Q hQ
      obtain ⟨⟨H₁, hH₁, hSub₁⟩, ⟨H₂, hH₂, hSub₂⟩⟩ := hSub_f Q hQ
      let w := Classical.choose (hAff H₁ hH₁)
      let c := Classical.choose (Classical.choose_spec (hAff H₁ hH₁))
      have hEq_H₁ : ∀ x ∈ polyCellSet H₁, h x = inner ℝ w x + c :=
        Classical.choose_spec (Classical.choose_spec (hAff H₁ hH₁))
      have hp_mem : (w, -c) ∈ planes :=
        List.mem_map.mpr ⟨⟨H₁, hH₁⟩, List.mem_attach _ _, rfl⟩
      rcases hSign_pl H₂ hH₂ (w, -c) hp_mem with hle | hge
      · refine ⟨0, 0, fun x hx => ?_⟩
        dsimp only
        have hx1 : inner ℝ w x ≤ -c := hle x (hSub₂ hx)
        rw [hEq_H₁ x (hSub₁ hx), inner_zero_left, add_zero]
        exact max_eq_left (by linarith)
      · refine ⟨w, c, fun x hx => ?_⟩
        dsimp only
        have hx1 : -c ≤ inner ℝ w x := hge x (hSub₂ hx)
        rw [hEq_H₁ x (hSub₁ hx)]
        exact max_eq_right (by linarith)
    have hGPA_bin : ∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
        IsGlobalPA (fun x => f x + g x) ∧
        IsGlobalPA (fun x => f x - g x) ∧
        IsGlobalPA (fun x => max (f x) (g x)) ∧
        IsGlobalPA (fun x => min (f x) (g x)) := by
      intro f g hf hg
      have hAdd : ∀ f₁ g₁ : R3 → ℝ, IsGlobalPA f₁ → IsGlobalPA g₁ →
          IsGlobalPA (fun x => f₁ x + g₁ x) := by
        intro f₁ g₁ ⟨hCf, cf, hPf, hAf⟩ ⟨hCg, cg, hPg, hAg⟩
        obtain ⟨cfg, hPfg, hSub⟩ := hCommonRef Set.univ cf cg hPf hPg
        refine ⟨hCf.add hCg, cfg, hPfg, ?_⟩
        intro Q hQ
        obtain ⟨⟨H₁, hH₁, hS₁⟩, ⟨H₂, hH₂, hS₂⟩⟩ := hSub Q hQ
        obtain ⟨w₁, c₁, hE₁⟩ := hAf H₁ hH₁
        obtain ⟨w₂, c₂, hE₂⟩ := hAg H₂ hH₂
        refine ⟨w₁ + w₂, c₁ + c₂, fun x hx => ?_⟩
        dsimp only
        rw [hE₁ x (hS₁ hx), hE₂ x (hS₂ hx), inner_add_left]; ring
      have hSubFn : ∀ f₁ g₁ : R3 → ℝ, IsGlobalPA f₁ → IsGlobalPA g₁ →
          IsGlobalPA (fun x => f₁ x - g₁ x) := by
        intro f₁ g₁ hf₁ hg₁
        have h := hAdd f₁ (fun x => (-1 : ℝ) * g₁ x) hf₁ (hGPA_smul (-1) g₁ hg₁)
        convert h using 1; ext x; ring
      have hMaxFn : ∀ f₁ g₁ : R3 → ℝ, IsGlobalPA f₁ → IsGlobalPA g₁ →
          IsGlobalPA (fun x => max (f₁ x) (g₁ x)) := by
        intro f₁ g₁ hf₁ hg₁
        have h := hAdd g₁ (fun x => max 0 (f₁ x - g₁ x)) hg₁ (hGPA_posPart _ (hSubFn f₁ g₁ hf₁ hg₁))
        convert h using 1; ext x
        rcases le_total (f₁ x) (g₁ x) with hle | hge
        · rw [max_eq_right hle, max_eq_left (by linarith), add_zero]
        · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
      have hMinFn : ∀ f₁ g₁ : R3 → ℝ, IsGlobalPA f₁ → IsGlobalPA g₁ →
          IsGlobalPA (fun x => min (f₁ x) (g₁ x)) := by
        intro f₁ g₁ hf₁ hg₁
        have h := hGPA_smul (-1) _ (hMaxFn _ _ (hGPA_smul (-1) f₁ hf₁) (hGPA_smul (-1) g₁ hg₁))
        convert h using 1; ext x
        rcases le_total (f₁ x) (g₁ x) with hle | hge
        · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
        · rw [min_eq_right hge, max_eq_right (by linarith)]; ring
      exact ⟨hAdd f g hf hg, hSubFn f g hf hg, hMaxFn f g hf hg, hMinFn f g hf hg⟩
    have hGPA_mk3 : ∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
        IsPolyCellPartition X cells_X →
        IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
        IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
      intro X cells_X f₀ f₁ f₂ hPart_X ⟨hC₀, c₀, hP₀, hA₀⟩ ⟨hC₁, c₁, hP₁, hA₁⟩ ⟨hC₂, c₂, hP₂, hA₂⟩
      obtain ⟨c₀₁, hP₀₁, hS₀₁⟩ := hCommonRef Set.univ c₀ c₁ hP₀ hP₁
      obtain ⟨c₀₁₂, hP₀₁₂, hS₀₁₂⟩ := hCommonRef Set.univ c₀₁ c₂ hP₀₁ hP₂
      have hContF : Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp <;> assumption
      have hPA_univ : IsPiecewiseAffineMapOn Set.univ (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
        refine ⟨hContF.continuousOn, c₀₁₂, hP₀₁₂, ?_⟩
        intro Q hQ
        obtain ⟨⟨H₀₁, hH₀₁, hSub₀₁⟩, ⟨H₂, hH₂, hSub₂⟩⟩ := hS₀₁₂ Q hQ
        obtain ⟨⟨H₀, hH₀, hSub₀⟩, ⟨H₁, hH₁, hSub₁⟩⟩ := hS₀₁ H₀₁ hH₀₁
        obtain ⟨w₀, d₀, hE₀⟩ := hA₀ H₀ hH₀
        obtain ⟨w₁, d₁, hE₁⟩ := hA₁ H₁ hH₁
        obtain ⟨w₂, d₂, hE₂⟩ := hA₂ H₂ hH₂
        obtain ⟨A, hA⟩ := hMkAff3 w₀ w₁ w₂ d₀ d₁ d₂
        refine ⟨A, fun x hx => ?_⟩
        dsimp only
        rw [hA x, hE₀ x (hSub₀ (hSub₀₁ hx)), hE₁ x (hSub₁ (hSub₀₁ hx)), hE₂ x (hSub₂ hx)]
      exact hRestr X Set.univ cells_X _ hPart_X (fun _ _ => Set.mem_univ _) hPA_univ
    have hMaxPAOn : ∀ (M : Set R3) (f g : R3 → ℝ),
        IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (f y) 0 0) →
        IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (g y) 0 0) →
        IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (max (f y) (g y)) 0 0) := by
      intro M f g ⟨hCf, cf, hPf, hAf⟩ ⟨hCg, cg, hPg, hAg⟩
      obtain ⟨cfg, hPfg, hSub⟩ := hCommonRef M cf cg hPf hPg
      have hCont_f : ContinuousOn f M :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp_continuousOn hCf).congr
          (fun _ _ => rfl)
      have hCont_g : ContinuousOn g M :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp_continuousOn hCg).congr
          (fun _ _ => rfl)
      have hCont_FG : ContinuousOn (fun y => BraidClosure.mkR3 (f y) (g y) 0) M := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
          (continuousOn_pi.mpr fun i => ?_)
        fin_cases i <;> dsimp
        · exact hCont_f
        · exact hCont_g
        · exact continuousOn_const
      have hPA_FG : IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (f y) (g y) 0) := by
        refine ⟨hCont_FG, cfg, hPfg, ?_⟩
        intro Q hQ
        obtain ⟨⟨H₁, hH₁, hS₁⟩, ⟨H₂, hH₂, hS₂⟩⟩ := hSub Q hQ
        obtain ⟨A₁, hE₁⟩ := hAf H₁ hH₁
        obtain ⟨A₂, hE₂⟩ := hAg H₂ hH₂
        let L_FG : R3 →ₗ[ℝ] R3 := {
          toFun := fun v => BraidClosure.mkR3 ((A₁.linear v) 0) ((A₂.linear v) 0) 0
          map_add' := fun u v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
          map_smul' := fun r v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
        }
        let A_FG : R3 →ᵃ[ℝ] R3 := {
          toFun := fun x => BraidClosure.mkR3 ((A₁ x) 0) ((A₂ x) 0) 0
          linear := L_FG
          map_vadd' := fun p v => by
            have h1 := A₁.map_vadd p v
            have h2 := A₂.map_vadd p v
            dsimp only [vadd_eq_add] at h1 h2 ⊢
            ext i; fin_cases i <;> simp [L_FG, BraidClosure.mkR3, h1, h2]
        }
        refine ⟨A_FG, fun y hy => ?_⟩
        have hy1 := congrArg (fun z : R3 => z 0) (hE₁ (hS₁ hy))
        have hy2 := congrArg (fun z : R3 => z 0) (hE₂ (hS₂ hy))
        dsimp [BraidClosure.mkR3] at hy1 hy2
        ext i; fin_cases i <;> simp [A_FG, BraidClosure.mkR3, hy1, hy2]
      have hGPA_c0 : IsGlobalPA (fun z => z 0) := by
        have h : ∀ z : R3, z 0 = inner ℝ (BraidClosure.mkR3 1 0 0) z + 0 := by
          intro z; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
        simpa only [← h] using hGPA_aff (BraidClosure.mkR3 1 0 0) 0
      have hGPA_c1 : IsGlobalPA (fun z => z 1) := by
        have h : ∀ z : R3, z 1 = inner ℝ (BraidClosure.mkR3 0 1 0) z + 0 := by
          intro z; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
        simpa only [← h] using hGPA_aff (BraidClosure.mkR3 0 1 0) 0
      have hGPA_zero : IsGlobalPA (fun _ => 0) := by
        simpa using hGPA_aff 0 0
      have hPA_maxUniv : IsPiecewiseAffineMapOn Set.univ
          (fun z => BraidClosure.mkR3 (max (z 0) (z 1)) 0 0) :=
        hGPA_mk3 Set.univ [[]] _ _ _ hUnivPart
          ((hGPA_bin _ _ hGPA_c0 hGPA_c1).2.2.1) hGPA_zero hGPA_zero
      exact hCompPA M Set.univ (fun y => BraidClosure.mkR3 (f y) (g y) 0)
        (fun z => BraidClosure.mkR3 (max (z 0) (z 1)) 0 0) hPA_FG (fun _ _ => Set.mem_univ _) hPA_maxUniv
    exact ⟨hRestr, ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_mk3⟩, hMaxPAOn⟩
  obtain ⟨hRestr, hGPA_lat, hMaxPAOn⟩ := hSelfPA

  
  have hCentroid : ∀ d ∈ domTris, ∀ u₀ ∈ annTriSet d, ∀ lam : ℝ, 0 < lam → lam < 1 →
      let c_d : R3 := (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2
      let u_lam : R3 := (1 - lam) • u₀ + lam • c_d
      u_lam ∈ surfTriOpen d ∧ ‖u_lam - u₀‖ = lam * ‖c_d - u₀‖ := by
    have hNonColAll := hPA_f.1.2.2.1
    clear hTK hPA_Φcol hPA_f hInj_f hChartSys hRestr hMaxPAOn hGPA_lat
    intro d hd u₀ hu₀ lam hlam0 hlam1 c_d u_lam
    have hNonCol : ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) := hNonColAll d hd
    let a := d.1
    let b := d.2.1
    let c_v := d.2.2
    have hBarySub : annTriSet d ⊆
        {x : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          x = w₀ • a + w₁ • b + w₂ • c_v} := by
      refine convexHull_min ?_ ?_
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [a]⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [b]⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp [c_v]⟩
      · rintro x ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ y ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, rfl⟩
          α β hα hβ hαβ
        refine ⟨α * w₀ + β * v₀, α * w₁ + β * v₁, α * w₂ + β * v₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        module
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hu₀_eq⟩ := hBarySub hu₀
    have hc_mem : c_d ∈ surfTriHull d := by
      have hConv := convex_convexHull ℝ (surfTriVerts d)
      have ha : a ∈ surfTriHull d := subset_convexHull ℝ _ (by simp [surfTriVerts, a])
      have hb : b ∈ surfTriHull d := subset_convexHull ℝ _ (by simp [surfTriVerts, b])
      have hc : c_v ∈ surfTriHull d := subset_convexHull ℝ _ (by simp [surfTriVerts, c_v])
      have hab : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ surfTriHull d :=
        hConv ha hb (by norm_num) (by norm_num) (by norm_num)
      have hEq : c_d = (2 / 3 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + (1 / 3 : ℝ) • c_v := by
        dsimp [c_d, a, b, c_v]; module
      rw [hEq]
      exact hConv hab hc (by norm_num) (by norm_num) (by norm_num)
    have hu₀_hull : u₀ ∈ surfTriHull d := hu₀
    have hHull : u_lam ∈ surfTriHull d :=
      (convex_convexHull ℝ (surfTriVerts d)) hu₀_hull hc_mem (by linarith) (by linarith) (by ring)
    have hNotSeg : ∀ (p q r : R3), ¬ Collinear ℝ ({p, q, r} : Set R3) →
        ∀ (β₀ β₁ β₂ : ℝ), β₀ + β₁ + β₂ = 1 → β₂ ≠ 0 →
        β₀ • p + β₁ • q + β₂ • r ∉ segment ℝ p q := by
      intro p q r hNC β₀ β₁ β₂ hβsum hβ₂ hmem
      rw [segment_eq_image] at hmem
      rcases hmem with ⟨θ, _, hθ⟩
      dsimp only at hθ
      have hsub : β₂ • (r - p) = (θ - β₁) • (q - p) := by
        have hβ₀ : β₀ = 1 - β₁ - β₂ := by linarith
        calc β₂ • (r - p)
            = (β₀ • p + β₁ • q + β₂ • r) - ((1 - β₁) • p + β₁ • q) := by
                rw [hβ₀]; module
          _ = ((1 - θ) • p + θ • q) - ((1 - β₁) • p + β₁ • q) := by rw [← hθ]
          _ = (θ - β₁) • (q - p) := by module
      have hr_sub : r - p = (β₂⁻¹ * (θ - β₁)) • (q - p) := by
        calc r - p = β₂⁻¹ • (β₂ • (r - p)) := by rw [inv_smul_smul₀ hβ₂]
          _ = β₂⁻¹ • ((θ - β₁) • (q - p)) := by rw [hsub]
          _ = (β₂⁻¹ * (θ - β₁)) • (q - p) := by rw [smul_smul]
      have hCol : Collinear ℝ ({p, q, r} : Set R3) := by
        rw [collinear_iff_of_mem (Set.mem_insert p _)]
        refine ⟨q - p, ?_⟩
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨β₂⁻¹ * (θ - β₁), eq_add_of_sub_eq hr_sub⟩
      exact hNC hCol
    let α₀ := (1 - lam) * w₀ + lam / 3
    let α₁ := (1 - lam) * w₁ + lam / 3
    let α₂ := (1 - lam) * w₂ + lam / 3
    have hα_sum : α₀ + α₁ + α₂ = 1 := by
      calc α₀ + α₁ + α₂ = (1 - lam) * (w₀ + w₁ + w₂) + lam := by dsimp [α₀, α₁, α₂]; ring
        _ = (1 - lam) * 1 + lam := by rw [hsum]
        _ = 1 := by ring
    have hα₀_pos : 0 < α₀ := by dsimp [α₀]; nlinarith
    have hα₁_pos : 0 < α₁ := by dsimp [α₁]; nlinarith
    have hα₂_pos : 0 < α₂ := by dsimp [α₂]; nlinarith
    have hu_eq : u_lam = α₀ • a + α₁ • b + α₂ • c_v := by
      dsimp [u_lam, c_d, α₀, α₁, α₂]
      rw [hu₀_eq]
      module
    refine ⟨⟨hHull, ?_⟩, ?_⟩
    · rintro ((h_ab | h_bc) | h_ca)
      · rw [hu_eq] at h_ab
        exact hNotSeg a b c_v hNonCol α₀ α₁ α₂ hα_sum (ne_of_gt hα₂_pos) h_ab
      · have hNC_bca : ¬ Collinear ℝ ({b, c_v, a} : Set R3) := by
          have hSet : ({b, c_v, a} : Set R3) = {a, b, c_v} := by ext x; simp; tauto
          rwa [hSet]
        have hu_bca : u_lam = α₁ • b + α₂ • c_v + α₀ • a := by rw [hu_eq]; abel
        rw [hu_bca] at h_bc
        exact hNotSeg b c_v a hNC_bca α₁ α₂ α₀ (by linarith) (ne_of_gt hα₀_pos) h_bc
      · have hNC_cab : ¬ Collinear ℝ ({c_v, a, b} : Set R3) := by
          have hSet : ({c_v, a, b} : Set R3) = {a, b, c_v} := by ext x; simp; tauto
          rwa [hSet]
        have hu_cab : u_lam = α₂ • c_v + α₀ • a + α₁ • b := by rw [hu_eq]; abel
        rw [hu_cab] at h_ca
        exact hNotSeg c_v a b hNC_cab α₂ α₀ α₁ (by linarith) (ne_of_gt hα₁_pos) h_ca
    · have hdiff : u_lam - u₀ = lam • (c_d - u₀) := by dsimp [u_lam]; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hlam0)]

  
  have hPolyPush :
      (∀ (E K : Set R3) (cells_K : List PolyCell3) (Ψ Ψ_inv : R3 → R3),
        IsPLHomeoOn E (Ψ '' E) Ψ Ψ_inv →
        K ⊆ E →
        IsPolyCellPartition K cells_K →
        ∃ cells_img : List PolyCell3, IsPolyCellPartition (Ψ '' K) cells_img) ∧
      (∀ (pieces : List (Set R3)),
        (∀ P ∈ pieces, IsCompact P ∧ ∃ cells_P : List PolyCell3, IsPolyCellPartition P cells_P) →
        let U : Set R3 := {y : R3 | ∃ P ∈ pieces, y ∈ P}
        IsCompact U ∧ closure (interior U) = U ∧
        ∃ cells_U : List PolyCell3, IsPolyCellPartition U cells_U) ∧
      (∀ (M : Set R3) (cells_M : List PolyCell3),
        IsCompact M →
        IsPolyCellPartition M cells_M →
        (∀ (P O_full : Set R3) (cells_P : List PolyCell3) (φ : R3 → ℝ),
          P ⊆ M →
          IsPolyCellPartition P cells_P →
          IsOpen O_full →
          O_full ∩ M ⊆ P →
          IsPiecewiseAffineMapOn P (fun y => BraidClosure.mkR3 (φ y) 0 0) →
          (∀ y ∈ P \ O_full, φ y = 0) →
          (∀ y : R3, y ∉ P → φ y = 0) →
          IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (φ y) 0 0)) ∧
        (∀ f g : R3 → ℝ,
          IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (f y) 0 0) →
          IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (g y) 0 0) →
          IsPiecewiseAffineMapOn M (fun y => BraidClosure.mkR3 (max (f y) (g y)) 0 0))) := by
    clear hPA_Φcol hPA_f hInj_f hChartSys hCentroid
    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      have hEq : polyCellSet H = ⋂ p ∈ {p | p ∈ H}, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_biInter fun p _ =>
        isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy α β hα hβ hαβ p hp
      have hx' := hx p hp
      have hy' := hy p hp
      calc inner ℝ p.1 (α • x + β • y)
          = α * inner ℝ p.1 x + β * inner ℝ p.1 y := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ ≤ α * p.2 + β * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left hx' hα) (mul_le_mul_of_nonneg_left hy' hβ)
        _ = (α + β) * p.2 := by ring
        _ = p.2 := by rw [hαβ, one_mul]
    have hPartProps : ∀ {X : Set R3} {cells : List PolyCell3},
        IsPolyCellPartition X cells → IsClosed X ∧ closure (interior X) = X := by
      intro X cells hP
      have hX_bi : X = ⋃ H ∈ {H | H ∈ cells}, polyCellSet H := by
        ext x; simp [hP.2.2]
      have hCl : IsClosed X := by
        rw [hX_bi]
        exact (List.finite_toSet cells).isClosed_biUnion fun H _ => hClosedCell H
      refine ⟨hCl, Set.Subset.antisymm ?_ ?_⟩
      · exact (closure_mono interior_subset).trans hCl.closure_eq.le
      · intro x hx
        rw [hP.2.2] at hx
        rcases hx with ⟨H, hH, hxH⟩
        have hSubH : polyCellSet H ⊆ X := by
          intro z hz; rw [hP.2.2]; exact ⟨H, hH, hz⟩
        have hClIntH : closure (interior (polyCellSet H)) = polyCellSet H := by
          rw [(hConvCell H).closure_interior_eq_closure_of_nonempty_interior (hP.1 H hH),
              (hClosedCell H).closure_eq]
        exact closure_mono (interior_mono hSubH) (hClIntH.symm ▸ hxH)
    have hSignSub : ∀ {Q H : PolyCell3} {x₀ : R3},
        x₀ ∈ interior (polyCellSet Q) →
        x₀ ∈ polyCellSet H →
        (∀ p ∈ H, p.1 ≠ 0 →
          (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) →
        polyCellSet Q ⊆ polyCellSet H := by
      intro Q H x₀ hx₀Q hx₀H hSign x hxQ p hp
      by_cases hp0 : p.1 = 0
      · have h0 := hx₀H p hp
        simpa [hp0] using h0
      · rcases hSign p hp hp0 with hLe | hGe
        · exact hLe x hxQ
        · exfalso
          obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀Q
          have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          have hnorm_ne : ‖p.1‖ ≠ 0 := ne_of_gt hnorm_pos
          let s : ℝ := r / (2 * ‖p.1‖)
          have hs_pos : 0 < s := div_pos hr (by positivity)
          let z : R3 := x₀ - s • p.1
          have hz_ball : z ∈ Metric.ball x₀ r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hdiff : z - x₀ = -(s • p.1) := by dsimp [z]; abel
            rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
            have hs_mul : s * ‖p.1‖ = r / 2 := by
              dsimp [s]; field_simp [hnorm_ne]
            linarith
          have hzQ : z ∈ polyCellSet Q := interior_subset (hBall hz_ball)
          have h1 : p.2 ≤ inner ℝ p.1 z := hGe z hzQ
          have h2 : inner ℝ p.1 x₀ ≤ p.2 := hx₀H p hp
          have hinner_z : inner ℝ p.1 z = inner ℝ p.1 x₀ - s * (‖p.1‖ ^ 2) := by
            dsimp [z]
            rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          have hprod_pos : 0 < s * (‖p.1‖ ^ 2) := mul_pos hs_pos (sq_pos_of_pos hnorm_pos)
          linarith
    have hBoundCube : ∀ {K : Set R3}, IsCompact K → K.Nonempty →
        ∃ R_box : ℝ, 0 < R_box ∧ K ⊆ closedCube3 R_box := by
      intro K hComp hNe
      obtain ⟨y_m, _, hy_m⟩ := hComp.exists_isMaxOn hNe continuous_norm.continuousOn
      have hy_max : ∀ y ∈ K, ‖y‖ ≤ ‖y_m‖ := isMaxOn_iff.mp hy_m
      refine ⟨‖y_m‖ + 1, by linarith [norm_nonneg y_m], ?_⟩
      intro y hy i
      have hcoord : |y i| ≤ ‖y‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      linarith [hy_max y hy]
    refine ⟨?_, ?_, ?_⟩
    · intro E K cells_K Ψ Ψ_inv hPL hKE hPart_K
      have hPA_K : IsPiecewiseAffineMapOn K Ψ := hRestr K E cells_K Ψ hPart_K hKE hPL.1
      obtain ⟨cells_ref, hPart_ref, hAff_ref⟩ := hPA_K.2
      have hInj_Ψ : Set.InjOn Ψ E := by
        intro x₁ hx₁ x₂ hx₂ hEq
        calc x₁ = Ψ_inv (Ψ x₁) := (hPL.2.2.2.2.1 x₁ hx₁).symm
          _ = Ψ_inv (Ψ x₂) := by rw [hEq]
          _ = x₂ := hPL.2.2.2.2.1 x₂ hx₂
      have hSubRef : ∀ Q ∈ cells_ref, polyCellSet Q ⊆ E := by
        intro Q hQ x hx
        apply hKE
        rw [hPart_ref.2.2]
        exact ⟨Q, hQ, hx⟩
      have hCellPush : ∀ Q ∈ cells_ref,
          ∃ P_Q : PolyCell3,
            polyCellSet P_Q = Ψ '' polyCellSet Q ∧
            interior (polyCellSet P_Q) = Ψ '' interior (polyCellSet Q) := by
        intro Q hQ
        obtain ⟨A_Q, hEq_Q⟩ := hAff_ref Q hQ
        obtain ⟨x₀, hx₀⟩ := hPart_ref.1 Q hQ
        obtain ⟨r₀, hr₀, hBall₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
        have hInj_lin : Function.Injective A_Q.linear := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro v hv
          by_contra hv0
          have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          have hn_ne : ‖v‖ ≠ 0 := ne_of_gt hn_pos
          let s : ℝ := r₀ / (2 * ‖v‖)
          have hs_pos : 0 < s := div_pos hr₀ (by positivity)
          let x₁ : R3 := s • v + x₀
          have hx₁_ball : x₁ ∈ Metric.ball x₀ r₀ := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : x₁ - x₀ = s • v := by dsimp [x₁]; abel
            rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
            have hmul : s * ‖v‖ = r₀ / 2 := by dsimp [s]; field_simp [hn_ne]
            linarith
          have hx₀_Q : x₀ ∈ polyCellSet Q := interior_subset hx₀
          have hx₁_Q : x₁ ∈ polyCellSet Q := interior_subset (hBall₀ hx₁_ball)
          have hA_eq : A_Q x₁ = A_Q x₀ := by
            have hv_zero : A_Q.linear v = 0 := hv
            have hmap := A_Q.map_vadd x₀ (s • v)
            dsimp only [vadd_eq_add] at hmap
            rw [hmap, map_smul, hv_zero, smul_zero, zero_add]
          have hΨ_eq : Ψ x₁ = Ψ x₀ := by rw [hEq_Q hx₁_Q, hEq_Q hx₀_Q, hA_eq]
          have hx_eq : x₁ = x₀ := hInj_Ψ (hSubRef Q hQ hx₁_Q) (hSubRef Q hQ hx₀_Q) hΨ_eq
          have hsv : s • v = 0 := by
            calc s • v = x₁ - x₀ := by dsimp [x₁]; abel
              _ = 0 := sub_eq_zero.mpr hx_eq
          rcases smul_eq_zero.mp hsv with hs0 | hv_z
          · linarith
          · exact hv0 hv_z
        let L_Q : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A_Q.linear hInj_lin
        have hA_decomp : ∀ x : R3, A_Q x = L_Q x + A_Q 0 := by
          intro x
          simpa [L_Q] using A_Q.map_vadd (0 : R3) x
        let homeo_Q : R3 ≃ₜ R3 := {
          toFun := A_Q
          invFun := fun y => L_Q.symm (y - A_Q 0)
          left_inv := fun x => by
            dsimp only; rw [hA_decomp x, add_sub_cancel_right, L_Q.symm_apply_apply]
          right_inv := fun y => by
            dsimp only; rw [hA_decomp, L_Q.apply_symm_apply, sub_add_cancel]
          continuous_toFun := A_Q.continuous_of_finiteDimensional
          continuous_invFun :=
            L_Q.symm.toLinearMap.continuous_of_finiteDimensional.comp
              (continuous_id.sub continuous_const)
        }
        let P_Q : PolyCell3 := Q.map (fun p =>
          (LinearMap.adjoint L_Q.symm.toLinearMap p.1,
           p.2 + inner ℝ p.1 (L_Q.symm (A_Q 0))))
        have hPQ_set : polyCellSet P_Q = homeo_Q '' polyCellSet Q := by
          ext y
          simp only [polyCellSet, P_Q, List.mem_map, Set.mem_ofPred_eq, forall_exists_index,
            and_imp, forall_apply_eq_imp_iff₂]
          constructor
          · intro hy
            refine ⟨homeo_Q.symm y, ?_, homeo_Q.apply_symm_apply y⟩
            intro p hp
            have h1 := hy p hp
            have hadj : inner ℝ (LinearMap.adjoint L_Q.symm.toLinearMap p.1) y =
                inner ℝ p.1 (L_Q.symm y) :=
              LinearMap.adjoint_inner_left L_Q.symm.toLinearMap y p.1
            have hsymm : homeo_Q.symm y = L_Q.symm y - L_Q.symm (A_Q 0) :=
              map_sub L_Q.symm y (A_Q 0)
            rw [hsymm, inner_sub_right]
            linarith
          · rintro ⟨x, hx, rfl⟩ p hp
            have hadj : inner ℝ (LinearMap.adjoint L_Q.symm.toLinearMap p.1) (homeo_Q x) =
                inner ℝ p.1 (L_Q.symm (homeo_Q x)) :=
              LinearMap.adjoint_inner_left L_Q.symm.toLinearMap (homeo_Q x) p.1
            have hsymm : L_Q.symm (homeo_Q x) = x + L_Q.symm (A_Q 0) := by
              change L_Q.symm (A_Q x) = x + L_Q.symm (A_Q 0)
              rw [hA_decomp x, map_add, L_Q.symm_apply_apply]
            rw [hadj, hsymm, inner_add_right]
            linarith [hx p hp]
        have hEq_img : homeo_Q '' polyCellSet Q = Ψ '' polyCellSet Q :=
          (hEq_Q.symm).image_eq
        have hEq_int : homeo_Q '' interior (polyCellSet Q) = Ψ '' interior (polyCellSet Q) :=
          ((hEq_Q.mono interior_subset).symm).image_eq
        refine ⟨P_Q, hPQ_set.trans hEq_img, ?_⟩
        rw [hPQ_set, ← homeo_Q.image_interior (polyCellSet Q), hEq_int]
      let cells_img : List PolyCell3 :=
        cells_ref.attach.map (fun q => Classical.choose (hCellPush q.1 q.2))
      refine ⟨cells_img, ?_, ?_, ?_⟩
      · intro P hP
        rcases List.mem_map.mp hP with ⟨⟨Q, hQ⟩, _, rfl⟩
        rw [(Classical.choose_spec (hCellPush Q hQ)).2]
        exact (hPart_ref.1 Q hQ).image Ψ
      · intro i j hij
        have hi_len : i.val < cells_ref.length := by simpa [cells_img] using i.isLt
        have hj_len : j.val < cells_ref.length := by simpa [cells_img] using j.isLt
        have hij_ref : (⟨i.val, hi_len⟩ : Fin cells_ref.length) ≠ ⟨j.val, hj_len⟩ := by
          intro h; exact hij (Fin.ext (Fin.mk.inj h))
        have hDisj := hPart_ref.2.1 ⟨i.val, hi_len⟩ ⟨j.val, hj_len⟩ hij_ref
        have hGet_i : cells_img[i] =
            Classical.choose (hCellPush (cells_ref[i.val]'hi_len) (List.getElem_mem hi_len)) := by
          simp [cells_img]
        have hGet_j : cells_img[j] =
            Classical.choose (hCellPush (cells_ref[j.val]'hj_len) (List.getElem_mem hj_len)) := by
          simp [cells_img]
        rw [hGet_i, hGet_j,
            (Classical.choose_spec (hCellPush _ (List.getElem_mem hi_len))).2,
            (Classical.choose_spec (hCellPush _ (List.getElem_mem hj_len))).2]
        rw [Set.disjoint_left] at hDisj ⊢
        rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        have hx₁E : x₁ ∈ E := hSubRef _ (List.getElem_mem hi_len) (interior_subset hx₁)
        have hx₂E : x₂ ∈ E := hSubRef _ (List.getElem_mem hj_len) (interior_subset hx₂)
        have hx_eq : x₁ = x₂ := hInj_Ψ hx₁E hx₂E hEq.symm
        exact hDisj hx₁ (hx_eq ▸ hx₂)
      · ext y
        simp only [cells_img, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨x, hxK, rfl⟩
          rw [hPart_ref.2.2] at hxK
          rcases hxK with ⟨Q, hQ, hxQ⟩
          refine ⟨Classical.choose (hCellPush Q hQ), ⟨Q, hQ, rfl⟩, ?_⟩
          rw [(Classical.choose_spec (hCellPush Q hQ)).1]
          exact Set.mem_image_of_mem Ψ hxQ
        · rintro ⟨P, ⟨Q, hQ, rfl⟩, hyP⟩
          rw [(Classical.choose_spec (hCellPush Q hQ)).1] at hyP
          rcases hyP with ⟨x, hxQ, rfl⟩
          refine Set.mem_image_of_mem Ψ ?_
          rw [hPart_ref.2.2]
          exact ⟨Q, hQ, hxQ⟩
    · intro pieces hPieces
      let U : Set R3 := {y : R3 | ∃ P ∈ pieces, y ∈ P}
      have hU_bi : U = ⋃ P ∈ {P | P ∈ pieces}, P := by ext y; simp [U]
      have hComp_U : IsCompact U := by
        rw [hU_bi]
        exact (List.finite_toSet pieces).isCompact_biUnion fun P hP => (hPieces P hP).1
      have hCl_U : IsClosed U := hComp_U.isClosed
      have hReg_U : closure (interior U) = U := by
        refine Set.Subset.antisymm ((closure_mono interior_subset).trans hCl_U.closure_eq.le) ?_
        rintro y ⟨P, hP, hyP⟩
        obtain ⟨cells_P, hPart_P⟩ := (hPieces P hP).2
        have hReg_P := (hPartProps hPart_P).2
        have hSub_P : P ⊆ U := fun z hz => ⟨P, hP, hz⟩
        exact closure_mono (interior_mono hSub_P) (hReg_P.symm ▸ hyP)
      refine ⟨hComp_U, hReg_U, ?_⟩
      by_cases hNe : U.Nonempty
      · obtain ⟨R_box, hR_pos, hU_sub⟩ := hBoundCube hComp_U hNe
        let seedCells : List PolyCell3 :=
          pieces.attach.flatMap (fun p => Classical.choose (hPieces p.1 p.2).2)
        refine hTK.2.2.2.2 U R_box seedCells hR_pos hCl_U hU_sub hReg_U ?_
        intro Q _ _ hSign hMeet
        rcases hMeet with ⟨x₀, hx₀Q, hx₀U⟩
        rcases interior_subset hx₀U with ⟨P, hP, hx₀P⟩
        let cells_P := Classical.choose (hPieces P hP).2
        have hPart_P : IsPolyCellPartition P cells_P := Classical.choose_spec (hPieces P hP).2
        rw [hPart_P.2.2] at hx₀P
        rcases hx₀P with ⟨H₀, hH₀, hx₀H₀⟩
        have hH₀_seed : H₀ ∈ seedCells := by
          simp only [seedCells, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
          exact ⟨P, hP, hH₀⟩
        have hQ_sub_H₀ : polyCellSet Q ⊆ polyCellSet H₀ :=
          hSignSub hx₀Q hx₀H₀ (fun p hp hp0 => hSign H₀ hH₀_seed p hp hp0)
        have hH₀_sub_U : polyCellSet H₀ ⊆ U := by
          intro z hz
          refine ⟨P, hP, ?_⟩
          rw [hPart_P.2.2]
          exact ⟨H₀, hH₀, hz⟩
        exact interior_mono (hQ_sub_H₀.trans hH₀_sub_U)
      · rw [Set.not_nonempty_iff_eq_empty] at hNe
        refine ⟨[], ?_, ?_, ?_⟩
        · intro H hH; simp at hH
        · intro i; exact Fin.elim0 i
        · change U = _; rw [hNe]; ext x; simp
    · intro M cells_M hComp_M hPart_M
      obtain ⟨hCl_M, hReg_M⟩ := hPartProps hPart_M
      have hGPA_zero : IsGlobalPA (fun _ => (0 : ℝ)) := by
        simpa using hGPA_lat.1 0 0
      refine ⟨?_, ?_⟩
      · intro P O_full cells_P φ hPM hPart_P hOpen_O hTrap hPA_P hZeroBdry hZeroOut
        obtain ⟨hCl_P, _⟩ := hPartProps hPart_P
        let U_rem : Set R3 := interior M \ P
        have hOpen_Urem : IsOpen U_rem := isOpen_interior.sdiff hCl_P
        let M_rest : Set R3 := closure U_rem
        have hCl_Mrest : IsClosed M_rest := isClosed_closure
        have hMrest_sub : M_rest ⊆ M :=
          closure_minimal (Set.sdiff_subset.trans interior_subset) hCl_M
        have hUrem_sub_int : U_rem ⊆ interior M_rest :=
          hOpen_Urem.subset_interior_iff.mpr subset_closure
        have hReg_Mrest : closure (interior M_rest) = M_rest :=
          Set.Subset.antisymm
            ((closure_mono interior_subset).trans hCl_Mrest.closure_eq.le)
            (closure_mono hUrem_sub_int)
        have hUnion_PM : P ∪ M_rest = M := by
          refine Set.Subset.antisymm (Set.union_subset hPM hMrest_sub) ?_
          intro y hyM
          by_cases hyP : y ∈ P
          · exact Or.inl hyP
          · right
            rw [mem_closure_iff]
            intro V hOpen_V hyV
            have hOpen_VP : IsOpen (V ∩ Pᶜ) := hOpen_V.inter hCl_P.isOpen_compl
            have hy_cl : y ∈ closure (interior M) := hReg_M.symm ▸ hyM
            obtain ⟨z, ⟨hzV, hzNotP⟩, hzIntM⟩ :=
              mem_closure_iff.mp hy_cl (V ∩ Pᶜ) hOpen_VP ⟨hyV, hyP⟩
            exact ⟨z, hzV, ⟨hzIntM, hzNotP⟩⟩
        have hDisj_intP_Urem : Disjoint (interior P) U_rem := by
          rw [Set.disjoint_left]
          intro z hzIntP hzU
          exact hzU.2 (interior_subset hzIntP)
        have hDisj_intPM : Disjoint (interior P) (interior M_rest) :=
          (hDisj_intP_Urem.closure_right isOpen_interior).mono_right interior_subset
        have hDisj_O_Urem : Disjoint O_full U_rem := by
          rw [Set.disjoint_left]
          intro z hzO hzU
          exact hzU.2 (hTrap ⟨hzO, interior_subset hzU.1⟩)
        have hDisj_O_Mrest : Disjoint O_full M_rest :=
          hDisj_O_Urem.closure_right hOpen_O
        have hZero_Mrest : Set.EqOn (fun y => BraidClosure.mkR3 (φ y) 0 0)
            (fun _ => BraidClosure.mkR3 0 0 0) M_rest := by
          intro y hyR
          dsimp only
          by_cases hyP : y ∈ P
          · have hyNotO : y ∉ O_full := Set.disjoint_right.mp hDisj_O_Mrest hyR
            rw [hZeroBdry y ⟨hyP, hyNotO⟩]
          · rw [hZeroOut y hyP]
        by_cases hNeR : M_rest.Nonempty
        · have hNeM : M.Nonempty := hNeR.mono hMrest_sub
          obtain ⟨R_box, hR_pos, hM_sub⟩ := hBoundCube hComp_M hNeM
          obtain ⟨cells_rest, hPart_rest⟩ :=
            hTK.2.2.2.2 M_rest R_box (cells_M ++ cells_P) hR_pos hCl_Mrest
              (hMrest_sub.trans hM_sub) hReg_Mrest (by
                intro Q _ _ hSign hMeet
                rcases hMeet with ⟨x_int, hx_intQ, hx_intR⟩
                have hx_cl : x_int ∈ closure U_rem := interior_subset hx_intR
                obtain ⟨x₀, hx₀Q, hx₀U⟩ :=
                  mem_closure_iff.mp hx_cl (interior (polyCellSet Q)) isOpen_interior hx_intQ
                have hx₀M : x₀ ∈ M := interior_subset hx₀U.1
                rw [hPart_M.2.2] at hx₀M
                rcases hx₀M with ⟨H_M, hHM, hx₀HM⟩
                have hHM_seed : H_M ∈ cells_M ++ cells_P := List.mem_append_left _ hHM
                have hQ_sub_M : polyCellSet Q ⊆ M := by
                  refine (hSignSub hx₀Q hx₀HM (fun p hp hp0 => hSign H_M hHM_seed p hp hp0)).trans ?_
                  intro z hz; rw [hPart_M.2.2]; exact ⟨H_M, hHM, hz⟩
                have hIntQ_sub_intM : interior (polyCellSet Q) ⊆ interior M :=
                  interior_mono hQ_sub_M
                have hIntQ_disj_P : ∀ z ∈ interior (polyCellSet Q), z ∉ P := by
                  intro z hzQ hzP
                  rw [hPart_P.2.2] at hzP
                  rcases hzP with ⟨H_P, hHP, hzHP⟩
                  have hHP_seed : H_P ∈ cells_M ++ cells_P := List.mem_append_right _ hHP
                  have hQ_sub_P : polyCellSet Q ⊆ P := by
                    refine (hSignSub hzQ hzHP (fun p hp hp0 => hSign H_P hHP_seed p hp hp0)).trans ?_
                    intro w hw; rw [hPart_P.2.2]; exact ⟨H_P, hHP, hw⟩
                  exact hx₀U.2 (hQ_sub_P (interior_subset hx₀Q))
                intro z hzQ
                exact hUrem_sub_int ⟨hIntQ_sub_intM hzQ, hIntQ_disj_P z hzQ⟩)
          have hPA_zero : IsPiecewiseAffineMapOn M_rest (fun _ => BraidClosure.mkR3 0 0 0) :=
            hGPA_lat.2.2.2 M_rest cells_rest _ _ _ hPart_rest hGPA_zero hGPA_zero hGPA_zero
          rw [← hUnion_PM]
          exact hTK.2.1 P M_rest (fun y => BraidClosure.mkR3 (φ y) 0 0)
            (fun y => BraidClosure.mkR3 (φ y) 0 0)
            (fun _ => BraidClosure.mkR3 0 0 0) hCl_P hCl_Mrest hDisj_intPM hPA_P hPA_zero
            (Set.eqOn_refl _ _) hZero_Mrest
        · rw [Set.not_nonempty_iff_eq_empty] at hNeR
          have hPM_eq : P = M := by simpa [hNeR] using hUnion_PM
          rwa [← hPM_eq]
      · intro f g hPA_f hPA_g
        exact hMaxPAOn M f g hPA_f hPA_g

  
  have hSeamSep :
      ∃ δ_sep : ℝ, 0 < δ_sep ∧ δ_sep ≤ 1 / 2 ∧
        let M_p := {y : R3 | ∃ C ∈ charts, y ∈ C.Ψ '' chartSlice C.S_trim 0 δ_sep}
        let M_m := {y : R3 | ∃ C ∈ charts, y ∈ C.Ψ '' chartSlice C.S_trim (-δ_sep) 0}
        M_p ∩ M_m = f_ann '' annModelMid ∧
        ∀ C ∈ charts,
          let O_full := C.Ψ '' chartOpenSlice C.S_fullOpen δ_sep
          O_full ∩ M_p ⊆ C.Ψ '' chartSlice C.S_trim 0 δ_sep ∧
          O_full ∩ M_m ⊆ C.Ψ '' chartSlice C.S_trim (-δ_sep) 0 := by
    clear hRestr hMaxPAOn hGPA_lat hPolyPush hInj_f
    let S_surf : Set R3 := f_ann '' annModelMid
    let W_mid : Set R3 := annSubShell V_out O_sub Φ_col
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_proj02 : Continuous (fun x : R3 => BraidClosure.mkR3 (x 0) 0 (x 2)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hCont_coord 0
      · exact continuous_const
      · exact hCont_coord 2
    have hCont_dist : Continuous plTorusDist := by
      unfold plTorusDist
      exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
        (hCont_coord 2).abs)
    have hMk02_eq : ∀ x : R3, x 1 = 0 → BraidClosure.mkR3 (x 0) 0 (x 2) = x := by
      intro x hx1
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3, hx1]
    have hCompSlice : ∀ C ∈ charts, ∀ a b : ℝ, -1 ≤ a → b ≤ 1 →
        IsCompact (chartSlice C.S_trim a b) := by
      intro C hC a b ha hb
      obtain ⟨_, _, _, _, _, _, hTrimExt, hCompExt, hClTrim, _⟩ := hChartSys.2.2.1 C hC
      have hCl : IsClosed (chartSlice C.S_trim a b) := by
        have hEq : chartSlice C.S_trim a b =
            ((fun x : R3 => BraidClosure.mkR3 (x 0) 0 (x 2)) ⁻¹' C.S_trim) ∩
              ({x : R3 | a ≤ x 1} ∩ {x : R3 | x 1 ≤ b}) := by
          ext x; simp [chartSlice]
        rw [hEq]
        exact (hClTrim.preimage hCont_proj02).inter
          ((isClosed_le continuous_const (hCont_coord 1)).inter
            (isClosed_le (hCont_coord 1) continuous_const))
      refine IsCompact.of_isClosed_subset hCompExt hCl ?_
      rintro x ⟨hxS, hxa, hxb⟩
      exact ⟨hTrimExt hxS, le_trans ha hxa, le_trans hxb hb⟩

    let B_pos : Fin charts.length → Set R3 :=
      fun i => chartSlice (charts[i.val]'i.isLt).S_trim 0 (1 / 2)
    let B_neg : Fin charts.length → Set R3 :=
      fun j => chartSlice (charts[j.val]'j.isLt).S_trim (-(1 / 2)) 0
    let K_bad : Fin charts.length → Fin charts.length → Set (R3 × R3) :=
      fun i j => {p : R3 × R3 | p ∈ B_pos i ×ˢ B_neg j ∧
        (charts[i.val]'i.isLt).Ψ p.1 = (charts[j.val]'j.isLt).Ψ p.2}
    let Δ_seam : Fin charts.length → Fin charts.length → Set (R3 × R3) :=
      fun i j => {p : R3 × R3 | p ∈ K_bad i j ∧ p.1 1 = 0 ∧ p.2 1 = 0}

    have hSubB_pos : ∀ i : Fin charts.length,
        B_pos i ⊆ chartSlice (charts[i.val]'i.isLt).S_ext (-1) 1 := by
      intro i x hx
      have hTrimExt := (hChartSys.2.2.1 _ (List.getElem_mem i.isLt)).2.2.2.2.2.2.1
      exact ⟨hTrimExt hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hSubB_neg : ∀ j : Fin charts.length,
        B_neg j ⊆ chartSlice (charts[j.val]'j.isLt).S_ext (-1) 1 := by
      intro j z hz
      have hTrimExt := (hChartSys.2.2.1 _ (List.getElem_mem j.isLt)).2.2.2.2.2.2.1
      exact ⟨hTrimExt hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩

    have hComp_Kbad : ∀ i j : Fin charts.length, IsCompact (K_bad i j) := by
      intro i j
      have hCompProd : IsCompact (B_pos i ×ˢ B_neg j) :=
        (hCompSlice _ (List.getElem_mem i.isLt) 0 (1 / 2) (by norm_num) (by norm_num)).prod
          (hCompSlice _ (List.getElem_mem j.isLt) (-(1 / 2)) 0 (by norm_num) (by norm_num))
      have hPL_i := (hChartSys.2.2.1 _ (List.getElem_mem i.isLt)).2.2.2.2.2.2.2.2.2.2.1
      have hPL_j := (hChartSys.2.2.1 _ (List.getElem_mem j.isLt)).2.2.2.2.2.2.2.2.2.2.1
      have hContDiff : ContinuousOn
          (fun p : R3 × R3 => (charts[i.val]'i.isLt).Ψ p.1 - (charts[j.val]'j.isLt).Ψ p.2)
          (B_pos i ×ˢ B_neg j) :=
        (hPL_i.1.1.comp continuous_fst.continuousOn (fun p hp => hSubB_pos i hp.1)).sub
          (hPL_j.1.1.comp continuous_snd.continuousOn (fun p hp => hSubB_neg j hp.2))
      have hEqSet : K_bad i j = (B_pos i ×ˢ B_neg j) ∩
          (fun p : R3 × R3 => (charts[i.val]'i.isLt).Ψ p.1 - (charts[j.val]'j.isLt).Ψ p.2) ⁻¹' {(0 : R3)} := by
        ext p
        simp [K_bad, sub_eq_zero]
      rw [hEqSet]
      exact IsCompact.of_isClosed_subset hCompProd
        (hContDiff.preimage_isClosed_of_isClosed hCompProd.isClosed isClosed_singleton)
        Set.inter_subset_left

    have hSeamIff : ∀ i j : Fin charts.length, ∀ p ∈ K_bad i j,
        (p.1 1 = 0 ↔ (charts[i.val]'i.isLt).Ψ p.1 ∈ S_surf) ∧
        (p.1 1 = 0 ↔ p.2 1 = 0) := by
      intro i j p hp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hTrimSurf_i, _, hExtSurfZero_i, _⟩ := hChartSys.2.2.1 _ (List.getElem_mem i.isLt)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hTrimSurf_j, _, hExtSurfZero_j, _⟩ := hChartSys.2.2.1 _ (List.getElem_mem j.isLt)
      have hp1_iff : p.1 1 = 0 ↔ (charts[i.val]'i.isLt).Ψ p.1 ∈ S_surf := by
        constructor
        · intro h0
          have hp1_trim : p.1 ∈ (charts[i.val]'i.isLt).S_trim := by
            rw [← hMk02_eq p.1 h0]; exact hp.1.1.1
          exact hTrimSurf_i p.1 hp1_trim
        · intro hSurf
          exact hExtSurfZero_i p.1 (hSubB_pos i hp.1.1) hSurf
      have hp2_iff : p.2 1 = 0 ↔ (charts[j.val]'j.isLt).Ψ p.2 ∈ S_surf := by
        constructor
        · intro h0
          have hp2_trim : p.2 ∈ (charts[j.val]'j.isLt).S_trim := by
            rw [← hMk02_eq p.2 h0]; exact hp.1.2.1
          exact hTrimSurf_j p.2 hp2_trim
        · intro hSurf
          exact hExtSurfZero_j p.2 (hSubB_neg j hp.1.2) hSurf
      refine ⟨hp1_iff, ?_⟩
      rw [hp1_iff, hp2_iff, hp.2]

    have hIsolate : ∀ i j : Fin charts.length, ∀ q ∈ Δ_seam i j,
        ∃ W_q : Set (R3 × R3), IsOpen W_q ∧ q ∈ W_q ∧ K_bad i j ∩ W_q ⊆ Δ_seam i j := by
      intro i j ⟨x_s, z_s⟩ hq
      rcases hq with ⟨hq_bad, hx_s1, hz_s1⟩
      by_cases hij : i = j
      · subst hij
        refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
        rintro ⟨x, z⟩ ⟨hxz_bad, _⟩
        have hPL_i := (hChartSys.2.2.1 _ (List.getElem_mem i.isLt)).2.2.2.2.2.2.2.2.2.2.1
        have hxz_eq : x = z := by
          calc x = (charts[i.val]'i.isLt).Ψ_inv ((charts[i.val]'i.isLt).Ψ x) :=
                (hPL_i.2.2.2.2.1 x (hSubB_pos i hxz_bad.1.1)).symm
            _ = (charts[i.val]'i.isLt).Ψ_inv ((charts[i.val]'i.isLt).Ψ z) := by rw [hxz_bad.2]
            _ = z := hPL_i.2.2.2.2.1 z (hSubB_neg i hxz_bad.1.2)
        have hx0 : x 1 = 0 := by
          have h1 : 0 ≤ x 1 := hxz_bad.1.1.2.1
          have h2 : z 1 ≤ 0 := hxz_bad.1.2.2.2
          rw [← hxz_eq] at h2
          linarith
        exact ⟨hxz_bad, hx0, (hSeamIff i i (x, z) hxz_bad).2.mp hx0⟩
      · let C_i := charts[i.val]'i.isLt
        let C_j := charts[j.val]'j.isLt
        let E_i := chartSlice C_i.S_ext (-1) 1
        let E_j := chartSlice C_j.S_ext (-1) 1
        obtain ⟨_, _, _, _, _, _, _, hCompE_i, _, _, hPL_i, hSubW_i, hSlices_i,
          _, _, _, _, hTrimSurf_i, _, hExtSurfZero_i, _, _, _, _, _, hNorm_i⟩ :=
          hChartSys.2.2.1 C_i (List.getElem_mem i.isLt)
        obtain ⟨_, _, _, _, _, _, _, hCompE_j, _, _, hPL_j, hSubW_j, hSlices_j,
          _, _, _, _, _, hExtIntRadSurf_j, _, _, _, _, _, _, hNorm_j⟩ :=
          hChartSys.2.2.1 C_j (List.getElem_mem j.isLt)
        let y_s : R3 := C_i.Ψ x_s
        have hy_eq : C_j.Ψ z_s = y_s := hq_bad.2.symm
        have hx_s_Ei : x_s ∈ E_i := hSubB_pos i hq_bad.1.1
        have hz_s_Ej : z_s ∈ E_j := hSubB_neg j hq_bad.1.2
        have hy_surf : y_s ∈ S_surf := (hSeamIff i j (x_s, z_s) hq_bad).1.mp hx_s1
        have hlen2 : 2 ≤ charts.length := hChartSys.1
        have h0_len : 0 < charts.length := by omega
        have h1_len : 1 < charts.length := by omega
        have hGe2 : 2 ≤ i.val ∨ 2 ≤ j.val := by
          by_contra hBothLt
          have hBothLt' : i.val < 2 ∧ j.val < 2 := by
            rcases not_or.mp hBothLt with ⟨h1, h2⟩
            exact ⟨Nat.lt_of_not_le h1, Nat.lt_of_not_le h2⟩
          have hDisj01 := (hChartSys.2.2.2.2.2 h0_len h1_len).1
          have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hCases : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by omega
          rcases hCases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
          · have hy0 : y_s ∈ (charts[0]'h0_len).Ψ '' chartSlice (charts[0]'h0_len).S_ext (-1) 1 := by
              have hEq_i : C_i = charts[0]'h0_len := by dsimp [C_i]; congr 1
              rw [← hEq_i]; exact Set.mem_image_of_mem _ hx_s_Ei
            have hy1 : y_s ∈ (charts[1]'h1_len).Ψ '' chartSlice (charts[1]'h1_len).S_ext (-1) 1 := by
              have hEq_j : C_j = charts[1]'h1_len := by dsimp [C_j]; congr 1
              rw [← hy_eq, ← hEq_j]; exact Set.mem_image_of_mem _ hz_s_Ej
            exact Set.disjoint_left.mp hDisj01 hy0 hy1
          · have hy0 : y_s ∈ (charts[0]'h0_len).Ψ '' chartSlice (charts[0]'h0_len).S_ext (-1) 1 := by
              have hEq_j : C_j = charts[0]'h0_len := by dsimp [C_j]; congr 1
              rw [← hy_eq, ← hEq_j]; exact Set.mem_image_of_mem _ hz_s_Ej
            have hy1 : y_s ∈ (charts[1]'h1_len).Ψ '' chartSlice (charts[1]'h1_len).S_ext (-1) 1 := by
              have hEq_i : C_i = charts[1]'h1_len := by dsimp [C_i]; congr 1
              rw [← hEq_i]; exact Set.mem_image_of_mem _ hx_s_Ei
            exact Set.disjoint_left.mp hDisj01 hy0 hy1
        have hy_rad : 19 / 64 < plTorusDist (Φ_col y_s) ∧ plTorusDist (Φ_col y_s) < 29 / 64 := by
          rcases hGe2 with hi2 | hj2
          · have hMemCore := hChartSys.2.2.2.2.1 i hi2 (Set.mem_image_of_mem C_i.Ψ hx_s_Ei)
            exact ⟨by linarith [hMemCore.2.1], by linarith [hMemCore.2.2]⟩
          · have hMemCore := hChartSys.2.2.2.2.1 j hj2
              (hy_eq ▸ Set.mem_image_of_mem C_j.Ψ hz_s_Ej)
            exact ⟨by linarith [hMemCore.2.1], by linarith [hMemCore.2.2]⟩
        have hInj_i : Set.InjOn C_i.Ψ E_i := by
          intro a ha b hb hEq
          calc a = C_i.Ψ_inv (C_i.Ψ a) := (hPL_i.2.2.2.2.1 a ha).symm
            _ = C_i.Ψ_inv (C_i.Ψ b) := by rw [hEq]
            _ = b := hPL_i.2.2.2.2.1 b hb
        have hInj_j : Set.InjOn C_j.Ψ E_j := by
          intro a ha b hb hEq
          calc a = C_j.Ψ_inv (C_j.Ψ a) := (hPL_j.2.2.2.2.1 a ha).symm
            _ = C_j.Ψ_inv (C_j.Ψ b) := by rw [hEq]
            _ = b := hPL_j.2.2.2.2.1 b hb
        let U_i : Set R3 := C_i.Ψ '' interior E_i
        let U_j : Set R3 := C_j.Ψ '' interior E_j
        have hOpen_Ui : IsOpen U_i :=
          hTK.2.2.1 E_i (interior E_i) C_i.Ψ hCompE_i hPL_i.1 hInj_i isOpen_interior Set.Subset.rfl
        have hOpen_Uj : IsOpen U_j :=
          hTK.2.2.1 E_j (interior E_j) C_j.Ψ hCompE_j hPL_j.1 hInj_j isOpen_interior Set.Subset.rfl
        have hx_s_int : x_s ∈ interior E_i :=
          (hSlices_i (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.1
            ⟨hq_bad.1.1.1, by linarith [hx_s1], by linarith [hx_s1]⟩
        have hz_s_int : z_s ∈ interior E_j :=
          (hSlices_j (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.1
            ⟨hq_bad.1.2.1, by linarith [hz_s1], by linarith [hz_s1]⟩
        have hy_Ui : y_s ∈ U_i := Set.mem_image_of_mem _ hx_s_int
        have hy_Uj : y_s ∈ U_j := hy_eq ▸ Set.mem_image_of_mem _ hz_s_int
        have hCont_rad_i : ContinuousOn (fun x : R3 => plTorusDist (Φ_col (C_i.Ψ x)))
            (interior E_i) :=
          hCont_dist.comp_continuousOn
            (hPA_Φcol.1.comp (hPL_i.1.1.mono interior_subset)
              (fun x hx => hSubW_i (Set.mem_image_of_mem _ (interior_subset hx))))
        let G_x : Set R3 :=
          (interior E_i ∩ C_i.Ψ ⁻¹' U_j) ∩
          (fun x : R3 => plTorusDist (Φ_col (C_i.Ψ x))) ⁻¹' Set.Ioo (19 / 64 : ℝ) (29 / 64)
        have hOpen_Gx1 : IsOpen (interior E_i ∩ C_i.Ψ ⁻¹' U_j) :=
          (hPL_i.1.1.mono interior_subset).isOpen_inter_preimage isOpen_interior hOpen_Uj
        have hOpen_Gx : IsOpen G_x :=
          (hCont_rad_i.mono Set.inter_subset_left).isOpen_inter_preimage hOpen_Gx1 isOpen_Ioo
        have hx_s_Gx : x_s ∈ G_x := ⟨⟨hx_s_int, hy_Uj⟩, hy_rad⟩
        obtain ⟨r_s, hr_s, hBall_Gx⟩ := Metric.isOpen_iff.mp hOpen_Gx x_s hx_s_Gx
        let H_plus : Set R3 := Metric.ball x_s r_s ∩ {x : R3 | 0 < x 1}
        have hConv_H : Convex ℝ H_plus := by
          refine (convex_ball x_s r_s).inter ?_
          intro a ha b hb α β hα hβ hαβ
          change 0 < α * a 1 + β * b 1
          have ha1 : 0 < a 1 := ha
          have hb1 : 0 < b 1 := hb
          rcases lt_or_eq_of_le hα with hα_pos | rfl
          · have h1 : 0 < α * a 1 := mul_pos hα_pos ha1
            have h2 : 0 ≤ β * b 1 := mul_nonneg hβ (le_of_lt hb1)
            linarith
          · simp only [zero_add] at hαβ
            subst hαβ
            simpa using hb1
        have hPreconn_H : IsPreconnected H_plus := hConv_H.isPreconnected
        let g_fn : R3 → ℝ := fun x => (C_j.Ψ_inv (C_i.Ψ x)) 1
        have hMaps_ball_Ej : Set.MapsTo C_i.Ψ (Metric.ball x_s r_s) (C_j.Ψ '' E_j) := by
          intro x hx
          have hxU : C_i.Ψ x ∈ U_j := (hBall_Gx hx).1.2
          exact Set.image_mono interior_subset hxU
        have hCont_g : ContinuousOn g_fn H_plus := by
          refine (hCont_coord 1).comp_continuousOn ?_
          exact hPL_j.2.1.1.comp
            (hPL_i.1.1.mono (fun x hx => interior_subset (hBall_Gx hx.1).1.1))
            (fun x hx => hMaps_ball_Ej hx.1)
        have hg_nz : ∀ x ∈ H_plus, g_fn x ≠ 0 := by
          intro x ⟨hx_ball, hx1_pos⟩ hg0
          have hx_Gx := hBall_Gx hx_ball
          have hx_Ei : x ∈ E_i := interior_subset hx_Gx.1.1
          have hy_img : C_i.Ψ x ∈ C_j.Ψ '' E_j := hMaps_ball_Ej hx_ball
          let w : R3 := C_j.Ψ_inv (C_i.Ψ x)
          have hw_Ej : w ∈ E_j := hPL_j.2.2.2.1 hy_img
          have hw_Ψ : C_j.Ψ w = C_i.Ψ x := hPL_j.2.2.2.2.2 (C_i.Ψ x) hy_img
          have hw1 : w 1 = 0 := hg0
          have hw_Sext : w ∈ C_j.S_ext := by
            rw [← hMk02_eq w hw1]; exact hw_Ej.1
          have hw_rad : 19 / 64 < plTorusDist (Φ_col (C_j.Ψ w)) ∧
              plTorusDist (Φ_col (C_j.Ψ w)) < 29 / 64 := by
            rw [hw_Ψ]; exact hx_Gx.2
          have hSurf_w : C_i.Ψ x ∈ S_surf := hw_Ψ ▸ hExtIntRadSurf_j w hw_Sext hw_rad.1 hw_rad.2
          have hx1_zero : x 1 = 0 := hExtSurfZero_i x hx_Ei hSurf_w
          have hx1_pos' : 0 < x 1 := hx1_pos
          linarith
        rcases hy_surf with ⟨u₀, hu₀_mid, hu₀_eq⟩
        have hu₀_car : u₀ ∈ annSurfCarrier domTris := by rwa [hPA_f.2.1]
        rcases hu₀_car with ⟨d, hd_mem, hu₀_d⟩
        let V_star : Set R3 := (U_i ∩ U_j) ∩ C_i.Ψ_inv ⁻¹' Metric.ball x_s r_s
        have hSub_Ui_img : U_i ∩ U_j ⊆ C_i.Ψ '' E_i :=
          Set.inter_subset_left.trans (Set.image_mono interior_subset)
        have hOpen_Vstar : IsOpen V_star :=
          (hPL_i.2.1.1.mono hSub_Ui_img).isOpen_inter_preimage
            (hOpen_Ui.inter hOpen_Uj) Metric.isOpen_ball
        have hy_Vstar : y_s ∈ V_star := by
          refine ⟨⟨hy_Ui, hy_Uj⟩, ?_⟩
          change C_i.Ψ_inv (C_i.Ψ x_s) ∈ Metric.ball x_s r_s
          rw [hPL_i.2.2.2.2.1 x_s hx_s_Ei]
          exact Metric.mem_ball_self hr_s
        obtain ⟨ε_v, hε_v, hBall_Vstar⟩ := Metric.isOpen_iff.mp hOpen_Vstar y_s hy_Vstar
        obtain ⟨η_u, hη_u, hCont_fu⟩ :=
          Metric.continuousOn_iff.mp hPA_f.2.2.1 u₀ hu₀_mid ε_v hε_v
        let c_d : R3 := (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2
        let lam₀ : ℝ := min (1 / 2) (η_u / (2 * (‖c_d - u₀‖ + 1)))
        have hlam₀_pos : 0 < lam₀ :=
          lt_min (by norm_num) (div_pos hη_u (by linarith [norm_nonneg (c_d - u₀)]))
        have hlam₀_lt1 : lam₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        obtain ⟨hu_star_open, hu_star_dist⟩ := hCentroid d hd_mem u₀ hu₀_d lam₀ hlam₀_pos hlam₀_lt1
        let u_star : R3 := (1 - lam₀) • u₀ + lam₀ • c_d
        have hu_star_d : u_star ∈ annTriSet d := hu_star_open.1
        have hu_star_mid : u_star ∈ annModelMid := by
          rw [← hPA_f.2.1]; exact ⟨d, hd_mem, hu_star_d⟩
        have hdist_ustar : dist u_star u₀ < η_u := by
          rw [dist_eq_norm, hu_star_dist]
          have hle : lam₀ ≤ η_u / (2 * (‖c_d - u₀‖ + 1)) := min_le_right _ _
          have hden_pos : 0 < 2 * (‖c_d - u₀‖ + 1) := by linarith [norm_nonneg (c_d - u₀)]
          have h1 : lam₀ * (2 * (‖c_d - u₀‖ + 1)) ≤ η_u := (le_div_iff₀ hden_pos).mp hle
          nlinarith [norm_nonneg (c_d - u₀)]
        have hfu_Vstar : f_ann u_star ∈ V_star := by
          apply hBall_Vstar
          rw [← hu₀_eq]
          exact hCont_fu u_star hu_star_mid hdist_ustar
        obtain ⟨A_d, hEq_Ad⟩ := hPA_f.2.2.2 d hd_mem
        obtain ⟨δ_ni, hδ_ni, hStep_i⟩ := hNorm_i d hd_mem u_star hu_star_open hfu_Vstar.1.1 A_d hEq_Ad
        obtain ⟨δ_nj, hδ_nj, hStep_j⟩ := hNorm_j d hd_mem u_star hu_star_open hfu_Vstar.1.2 A_d hEq_Ad
        obtain ⟨ε_p, hε_p, hBall_p⟩ := Metric.isOpen_iff.mp hOpen_Vstar (f_ann u_star) hfu_Vstar
        let ν : R3 := σ_ori • crossR3 (A_d.linear (BraidClosure.mkR3 0 0 1)) (A_d.linear (BraidClosure.mkR3 1 0 0))
        let δ_V : ℝ := ε_p / (‖ν‖ + 1)
        have hδ_V_pos : 0 < δ_V := div_pos hε_p (by linarith [norm_nonneg ν])
        let s₀ : ℝ := min δ_ni (min δ_nj δ_V) / 2
        have hs₀_pos : 0 < s₀ :=
          half_pos (lt_min hδ_ni (lt_min hδ_nj hδ_V_pos))
        have hs₀_ni : s₀ < δ_ni :=
          lt_of_lt_of_le (half_lt_self (lt_min hδ_ni (lt_min hδ_nj hδ_V_pos))) (min_le_left _ _)
        have hs₀_nj : s₀ < δ_nj :=
          lt_of_lt_of_le (half_lt_self (lt_min hδ_ni (lt_min hδ_nj hδ_V_pos)))
            (le_trans (min_le_right _ _) (min_le_left _ _))
        have hs₀_V : s₀ < δ_V :=
          lt_of_lt_of_le (half_lt_self (lt_min hδ_ni (lt_min hδ_nj hδ_V_pos)))
            (le_trans (min_le_right _ _) (min_le_right _ _))
        let p₀ : R3 := f_ann u_star + s₀ • ν
        have hp₀_Vstar : p₀ ∈ V_star := by
          apply hBall_p
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : p₀ - f_ann u_star = s₀ • ν := by dsimp [p₀]; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hs₀_pos)]
          have hden : 0 < ‖ν‖ + 1 := by linarith [norm_nonneg ν]
          have h1 : s₀ * (‖ν‖ + 1) < ε_p := (lt_div_iff₀ hden).mp hs₀_V
          nlinarith [norm_nonneg ν]
        rcases (hStep_i s₀ ⟨hs₀_pos, hs₀_ni⟩).1 with ⟨x_w, ⟨hx_w_int, hx_w_pos⟩, hx_w_eq⟩
        rcases (hStep_j s₀ ⟨hs₀_pos, hs₀_nj⟩).1 with ⟨z_w, ⟨hz_w_int, hz_w_pos⟩, hz_w_eq⟩
        have hx_w_inv : C_i.Ψ_inv p₀ = x_w := by
          dsimp only [p₀, ν]
          rw [← hx_w_eq]
          exact hPL_i.2.2.2.2.1 x_w (interior_subset hx_w_int)
        have hz_w_inv : C_j.Ψ_inv p₀ = z_w := by
          dsimp only [p₀, ν]
          rw [← hz_w_eq]
          exact hPL_j.2.2.2.2.1 z_w (interior_subset hz_w_int)
        have hx_w_ball : x_w ∈ Metric.ball x_s r_s := hx_w_inv ▸ hp₀_Vstar.2
        have hx_w_H : x_w ∈ H_plus := ⟨hx_w_ball, hx_w_pos⟩
        have hg_xw_pos : 0 < g_fn x_w := by
          dsimp [g_fn]
          rw [hx_w_eq, hz_w_inv]
          exact hz_w_pos
        have hg_sub_union : g_fn '' H_plus ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
          rintro t ⟨x, hxH, rfl⟩
          rcases lt_trichotomy (g_fn x) 0 with hlt | heq | hgt
          · exact Or.inr hlt
          · exact absurd heq (hg_nz x hxH)
          · exact Or.inl hgt
        have hDisj_Ioi_Iio : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) := by
          rw [Set.disjoint_left]
          intro t ht1 ht2
          have h1 : 0 < t := ht1
          have h2 : t < 0 := ht2
          linarith
        have hg_pos_all : g_fn '' H_plus ⊆ Set.Ioi (0 : ℝ) :=
          (hPreconn_H.image g_fn hCont_g).subset_left_of_subset_union
            isOpen_Ioi isOpen_Iio hDisj_Ioi_Iio hg_sub_union
            ⟨g_fn x_w, Set.mem_image_of_mem _ hx_w_H, hg_xw_pos⟩
        refine ⟨Metric.ball x_s r_s ×ˢ Set.univ, Metric.isOpen_ball.prod isOpen_univ,
          ⟨Metric.mem_ball_self hr_s, trivial⟩, ?_⟩
        rintro ⟨x, z⟩ ⟨hxz_bad, hx_ball, _⟩
        have hx1_nonneg : 0 ≤ x 1 := hxz_bad.1.1.2.1
        rcases lt_or_eq_of_le hx1_nonneg with hx1_pos | hx1_zero
        · exfalso
          have hg_pos : 0 < g_fn x := hg_pos_all (Set.mem_image_of_mem g_fn ⟨hx_ball, hx1_pos⟩)
          have hgx_eq_z1 : g_fn x = z 1 := by
            dsimp [g_fn]
            rw [hxz_bad.2, hPL_j.2.2.2.2.1 z (hSubB_neg j hxz_bad.1.2)]
          have hz1_le : z 1 ≤ 0 := hxz_bad.1.2.2.2
          linarith
        · exact ⟨hxz_bad, hx1_zero.symm, (hSeamIff i j (x, z) hxz_bad).2.mp hx1_zero.symm⟩

    let U_Δ : Fin charts.length → Fin charts.length → Set (R3 × R3) :=
      fun i j => ⋃ q : Δ_seam i j, Classical.choose (hIsolate i j q.1 q.2)
    have hOpen_UΔ : ∀ i j : Fin charts.length, IsOpen (U_Δ i j) := by
      intro i j
      dsimp only [U_Δ]
      exact isOpen_iUnion fun q => (Classical.choose_spec (hIsolate i j q.1 q.2)).1
    let K_rem : Fin charts.length → Fin charts.length → Set (R3 × R3) :=
      fun i j => K_bad i j \ U_Δ i j
    let K_all : Set (R3 × R3) := ⋃ i : Fin charts.length, ⋃ j : Fin charts.length, K_rem i j
    have hComp_Kall : IsCompact K_all :=
      isCompact_iUnion fun i => isCompact_iUnion fun j => (hComp_Kbad i j).diff (hOpen_UΔ i j)
    let μ_fn : R3 × R3 → ℝ := fun p => max (p.1 1) (-p.2 1)
    have hCont_μ : Continuous μ_fn :=
      ((hCont_coord 1).comp continuous_fst).max (((hCont_coord 1).comp continuous_snd).neg)
    have hμ_pos_on_all : ∀ p ∈ K_all, 0 < μ_fn p := by
      intro p hp
      simp only [K_all, Set.mem_iUnion] at hp
      rcases hp with ⟨i, j, hp_bad, hp_notU⟩
      have h1 : 0 ≤ p.1 1 := hp_bad.1.1.2.1
      have h2 : 0 ≤ -p.2 1 := by linarith [hp_bad.1.2.2.2]
      have h0_le : 0 ≤ μ_fn p := le_trans h1 (le_max_left _ _)
      rcases lt_or_eq_of_le h0_le with hpos | hzero
      · exact hpos
      · exfalso
        have hp1_0 : p.1 1 = 0 := le_antisymm (hzero ▸ le_max_left _ _) h1
        have hp2_0 : p.2 1 = 0 := by
          have h_neg0 : -p.2 1 ≤ 0 := hzero ▸ le_max_right _ _
          linarith
        have hp_Δ : p ∈ Δ_seam i j := ⟨hp_bad, hp1_0, hp2_0⟩
        exact hp_notU (Set.mem_iUnion.mpr ⟨⟨p, hp_Δ⟩,
          (Classical.choose_spec (hIsolate i j p hp_Δ)).2.1⟩)

    have hExists_δ : ∃ δ_sep : ℝ, 0 < δ_sep ∧ δ_sep ≤ 1 / 2 ∧
        ∀ p ∈ K_all, δ_sep < μ_fn p := by
      by_cases hNe : K_all.Nonempty
      · obtain ⟨p₀, hp₀_mem, hMin⟩ := hComp_Kall.exists_isMinOn hNe hCont_μ.continuousOn
        have hMin' : ∀ p ∈ K_all, μ_fn p₀ ≤ μ_fn p := isMinOn_iff.mp hMin
        have hμ0_pos : 0 < μ_fn p₀ := hμ_pos_on_all p₀ hp₀_mem
        refine ⟨min (1 / 2) (μ_fn p₀ / 2), lt_min (by norm_num) (by linarith),
          min_le_left _ _, ?_⟩
        intro p hp
        have hle1 : min (1 / 2) (μ_fn p₀ / 2) ≤ μ_fn p₀ / 2 := min_le_right _ _
        linarith [hMin' p hp]
      · rw [Set.not_nonempty_iff_eq_empty] at hNe
        refine ⟨1 / 2, by norm_num, le_rfl, ?_⟩
        intro p hp; rw [hNe] at hp; exact False.elim hp

    obtain ⟨δ_sep, hδ_pos, hδ_le, hδ_lt_μ⟩ := hExists_δ
    let M_p : Set R3 := {y : R3 | ∃ C ∈ charts, y ∈ C.Ψ '' chartSlice C.S_trim 0 δ_sep}
    let M_m : Set R3 := {y : R3 | ∃ C ∈ charts, y ∈ C.Ψ '' chartSlice C.S_trim (-δ_sep) 0}
    have hMp_Wmid : M_p ⊆ W_mid := by
      rintro y ⟨C, hC, x, hx, rfl⟩
      have hTrimWmid := (hChartSys.2.2.1 C hC).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact hTrimWmid (Set.mem_image_of_mem _ ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩)
    have hMm_Wmid : M_m ⊆ W_mid := by
      rintro y ⟨C, hC, x, hx, rfl⟩
      have hTrimWmid := (hChartSys.2.2.1 C hC).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact hTrimWmid (Set.mem_image_of_mem _ ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩)
    have hInter_eq : M_p ∩ M_m = S_surf := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨⟨C_a, hCa, x, hx, rfl⟩, ⟨C_b, hCb, z, hz, hz_eq⟩⟩
        obtain ⟨i_idx, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hCa
        obtain ⟨j_idx, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hCb
        let i : Fin charts.length := ⟨i_idx, hi_lt⟩
        let j : Fin charts.length := ⟨j_idx, hj_lt⟩
        have hx_B : x ∈ B_pos i := ⟨hx.1, hx.2.1, le_trans hx.2.2 hδ_le⟩
        have hz_B : z ∈ B_neg j := ⟨hz.1, le_trans (neg_le_neg hδ_le) hz.2.1, hz.2.2⟩
        have hxz_bad : (x, z) ∈ K_bad i j := ⟨⟨hx_B, hz_B⟩, hz_eq.symm⟩
        have hμ_le : μ_fn (x, z) ≤ δ_sep := max_le hx.2.2 (by linarith [hz.2.1])
        have hNotRem : (x, z) ∉ K_rem i j := by
          intro hRem
          have hInAll : (x, z) ∈ K_all := Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hRem⟩⟩
          linarith [hδ_lt_μ (x, z) hInAll]
        have hInU : (x, z) ∈ U_Δ i j := by
          by_contra hnu; exact hNotRem ⟨hxz_bad, hnu⟩
        simp only [U_Δ, Set.mem_iUnion] at hInU
        rcases hInU with ⟨⟨q, hq_Δ⟩, hxz_Wq⟩
        have hxz_Δ : (x, z) ∈ Δ_seam i j :=
          (Classical.choose_spec (hIsolate i j q hq_Δ)).2.2 ⟨hxz_bad, hxz_Wq⟩
        exact (hSeamIff i j (x, z) hxz_bad).1.mp hxz_Δ.2.1
      · rintro y ⟨u, hu, rfl⟩
        obtain ⟨C, hC, ⟨x, hx_supp, hx_eq⟩, _⟩ := hChartSys.2.2.2.1 u hu
        obtain ⟨hExt0, _, hSuppTrim, _, _, _, hTrimExt, _⟩ := hChartSys.2.2.1 C hC
        have hx_trim : x ∈ C.S_trim := hSuppTrim hx_supp
        have hx1 : x 1 = 0 := hExt0 x (hTrimExt hx_trim)
        have hx_mk : BraidClosure.mkR3 (x 0) 0 (x 2) ∈ C.S_trim := by rwa [hMk02_eq x hx1]
        refine ⟨⟨C, hC, x, ⟨hx_mk, le_of_eq hx1.symm, by linarith⟩, hx_eq⟩,
                ⟨C, hC, x, ⟨hx_mk, by linarith, le_of_eq hx1⟩, hx_eq⟩⟩
    refine ⟨δ_sep, hδ_pos, hδ_le, hInter_eq, ?_⟩
    intro C hC
    obtain ⟨_, _, _, _, _, hFullExt, _, _, _, _, _, _, _, _, _,
      hFullOpenToTrim, _, _, _, hExtSurfZero, _⟩ := hChartSys.2.2.1 C hC
    refine ⟨?_, ?_⟩
    · rintro y ⟨⟨x, hx_open, rfl⟩, hy_Mp⟩
      have hx_open1 : x ∈ chartOpenSlice C.S_fullOpen 1 :=
        ⟨hx_open.1, lt_of_lt_of_le hx_open.2 (by linarith)⟩
      have hx_trim : BraidClosure.mkR3 (x 0) 0 (x 2) ∈ C.S_trim :=
        hFullOpenToTrim x hx_open1 (hMp_Wmid hy_Mp)
      have hx_le : x 1 ≤ δ_sep := le_of_lt (abs_lt.mp hx_open.2).2
      have hx_lo : -δ_sep ≤ x 1 := le_of_lt (abs_lt.mp hx_open.2).1
      have hx_nonneg : 0 ≤ x 1 := by
        by_contra hneg
        have hx_lt0 : x 1 < 0 := not_le.mp hneg
        have hy_Mm : C.Ψ x ∈ M_m := ⟨C, hC, x, ⟨hx_trim, hx_lo, le_of_lt hx_lt0⟩, rfl⟩
        have hy_surf : C.Ψ x ∈ S_surf := by
          rw [← hInter_eq]; exact ⟨hy_Mp, hy_Mm⟩
        have hx_ext : x ∈ chartSlice C.S_ext (-1) 1 :=
          ⟨hFullExt hx_open.1, by linarith, by linarith⟩
        have hx0 : x 1 = 0 := hExtSurfZero x hx_ext hy_surf
        linarith
      exact Set.mem_image_of_mem _ ⟨hx_trim, hx_nonneg, hx_le⟩
    · rintro y ⟨⟨x, hx_open, rfl⟩, hy_Mm⟩
      have hx_open1 : x ∈ chartOpenSlice C.S_fullOpen 1 :=
        ⟨hx_open.1, lt_of_lt_of_le hx_open.2 (by linarith)⟩
      have hx_trim : BraidClosure.mkR3 (x 0) 0 (x 2) ∈ C.S_trim :=
        hFullOpenToTrim x hx_open1 (hMm_Wmid hy_Mm)
      have hx_le : x 1 ≤ δ_sep := le_of_lt (abs_lt.mp hx_open.2).2
      have hx_lo : -δ_sep ≤ x 1 := le_of_lt (abs_lt.mp hx_open.2).1
      have hx_nonpos : x 1 ≤ 0 := by
        by_contra hpos
        have hx_gt0 : 0 < x 1 := not_le.mp hpos
        have hy_Mp : C.Ψ x ∈ M_p := ⟨C, hC, x, ⟨hx_trim, le_of_lt hx_gt0, hx_le⟩, rfl⟩
        have hy_surf : C.Ψ x ∈ S_surf := by
          rw [← hInter_eq]; exact ⟨hy_Mp, hy_Mm⟩
        have hx_ext : x ∈ chartSlice C.S_ext (-1) 1 :=
          ⟨hFullExt hx_open.1, by linarith, by linarith⟩
        have hx0 : x 1 = 0 := hExtSurfZero x hx_ext hy_surf
        linarith
      exact Set.mem_image_of_mem _ ⟨hx_trim, hx_lo, hx_nonpos⟩

  
  obtain ⟨δ_sep, hδ_pos, hδ_le, hInter_M, hTrap⟩ := hSeamSep
  clear hCentroid hMaxPAOn hPA_Φcol
  let M_plus : Set R3 := {y : R3 | ∃ C ∈ charts, y ∈ C.Ψ '' chartSlice C.S_trim 0 δ_sep}
  let M_minus : Set R3 := {y : R3 | ∃ C ∈ charts, y ∈ C.Ψ '' chartSlice C.S_trim (-δ_sep) 0}
  let Φ_hat : ℕ → R3 → ℝ := tcncCumulCeil charts δ_sep
  refine ⟨δ_sep, M_plus, M_minus, Φ_hat, ?_⟩
  let S_surf : Set R3 := f_ann '' annModelMid
  let W_mid : Set R3 := annSubShell V_out O_sub Φ_col
  let M_both : Set R3 := {y : R3 | ∃ C ∈ charts, y ∈ C.Ψ '' chartSlice C.S_trim (-δ_sep) δ_sep}

  have hδ_Ioo : δ_sep ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ_pos, by linarith⟩
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_proj02 : Continuous (fun x : R3 => BraidClosure.mkR3 (x 0) 0 (x 2)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hCont_coord 0
    · exact continuous_const
    · exact hCont_coord 2
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hMk02_eq : ∀ x : R3, x 1 = 0 → BraidClosure.mkR3 (x 0) 0 (x 2) = x := by
    intro x hx1; ext i; fin_cases i <;> simp [BraidClosure.mkR3, hx1]
  have hInnerBasis : ∀ x : R3,
      inner ℝ (BraidClosure.mkR3 1 0 0) x = x 0 ∧
      inner ℝ (BraidClosure.mkR3 0 1 0) x = x 1 ∧
      inner ℝ (BraidClosure.mkR3 0 0 1) x = x 2 := by
    intro x
    exact ⟨by simp [PiLp.inner_apply, BraidClosure.mkR3],
           by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3],
           by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]⟩
  have hUnivPart : IsPolyCellPartition Set.univ [[]] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH; subst hH
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq, interior_univ]; exact ⟨0, Set.mem_univ 0⟩
    · intro i j hij
      exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; dsimp at *; omega)) hij
    · ext x; simp [polyCellSet]
  have hGPA_zero : IsGlobalPA (fun _ => (0 : ℝ)) := by simpa using hGPA_lat.1 0 0
  have hGPA_c0 : IsGlobalPA (fun x => x 0) := by
    simpa [fun x => (hInnerBasis x).1] using hGPA_lat.1 (BraidClosure.mkR3 1 0 0) 0
  have hGPA_c1 : IsGlobalPA (fun x => x 1) := by
    simpa [fun x => (hInnerBasis x).2.1] using hGPA_lat.1 (BraidClosure.mkR3 0 1 0) 0
  have hGPA_c2 : IsGlobalPA (fun x => x 2) := by
    simpa [fun x => (hInnerBasis x).2.2] using hGPA_lat.1 (BraidClosure.mkR3 0 0 1) 0
  have hGPA_neg_c1 : IsGlobalPA (fun x => -x 1) := by
    simpa using hGPA_lat.2.1 (-1) _ hGPA_c1
  have hPA_flip_univ : IsPiecewiseAffineMapOn Set.univ flipMidCoord :=
    hGPA_lat.2.2.2 Set.univ [[]] _ _ _ hUnivPart hGPA_c0 hGPA_neg_c1 hGPA_c2
  have hFlip_invol : ∀ x : R3, flipMidCoord (flipMidCoord x) = x := by
    intro x; ext i; fin_cases i <;> simp [flipMidCoord, BraidClosure.mkR3]
  have hFlip_zero : ∀ x : R3, x 1 = 0 → flipMidCoord x = x := by
    intro x hx1; ext i; fin_cases i <;> simp [flipMidCoord, BraidClosure.mkR3, hx1]
  have hFlip_mk02 : ∀ x : R3,
      BraidClosure.mkR3 ((flipMidCoord x) 0) 0 ((flipMidCoord x) 2) = BraidClosure.mkR3 (x 0) 0 (x 2) := by
    intro x; ext i; fin_cases i <;> simp [flipMidCoord, BraidClosure.mkR3]

  have hComp_annMid : IsCompact annModelMid := by
    have hClCube3 : IsClosed (closedCube3 3) := by
      have hEq : closedCube3 3 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 3} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompCube3 : IsCompact (closedCube3 3) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 6) hClCube3 ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq0 : |x 0| ^ 2 ≤ 9 := by nlinarith [hx 0, abs_nonneg (x 0)]
      have hsq1 : |x 1| ^ 2 ≤ 9 := by nlinarith [hx 1, abs_nonneg (x 1)]
      have hsq2 : |x 2| ^ 2 ≤ 9 := by nlinarith [hx 2, abs_nonneg (x 2)]
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg x]
    have hClAnn : IsClosed annModelMid := by
      unfold annModelMid shellPieceAnn plTorusShell
      exact (((isClosed_le continuous_const hCont_dist).inter
          (isClosed_le hCont_dist continuous_const)).inter
        ((isClosed_le continuous_const (hCont_coord 0)).inter
          (isClosed_le (hCont_coord 1).abs continuous_const))).inter
        ((isClosed_le continuous_const hCont_dist).inter
          ((isClosed_le hCont_dist continuous_const).inter
            (isClosed_eq (hCont_coord 1) continuous_const)))
    refine IsCompact.of_isClosed_subset hCompCube3 hClAnn ?_
    intro u hu i
    have hr_le : plTorusDist u ≤ 29 / 64 := hu.2.2.1
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 29 / 64 := le_trans (le_max_left _ _) hr_le
    have h2 : |u 2| ≤ 29 / 64 := le_trans (le_max_right _ _) hr_le
    have hm : max (|u 0|) (|u 1|) ≤ 2 + 29 / 64 := by linarith [(abs_le.mp h1).2]
    fin_cases i
    · change |u 0| ≤ 3; exact le_trans (le_max_left _ _) (by linarith)
    · change |u 1| ≤ 3; exact le_trans (le_max_right _ _) (by linarith)
    · change |u 2| ≤ 3; linarith

  have hSurf_Wmid : S_surf ⊆ W_mid := by
    rintro y ⟨u, hu, rfl⟩
    obtain ⟨C, hC, ⟨x, hx_supp, hx_eq⟩, _⟩ := hChartSys.2.2.2.1 u hu
    obtain ⟨hExt0, _, hSuppTrim, _, _, _, hTrimExt, _, _, _, _, _, _, hTrimWmid, _⟩ :=
      hChartSys.2.2.1 C hC
    have hx_trim : x ∈ C.S_trim := hSuppTrim hx_supp
    have hx1 : x 1 = 0 := hExt0 x (hTrimExt hx_trim)
    have hx_sl : x ∈ chartSlice C.S_trim (-1) 1 :=
      ⟨by rwa [hMk02_eq x hx1], by linarith, by linarith⟩
    rw [← hx_eq]
    exact hTrimWmid (Set.mem_image_of_mem _ hx_sl)

  have hChartPieces : ∀ C ∈ charts,
      IsCompact (C.Ψ '' chartSlice C.S_trim 0 δ_sep) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (C.Ψ '' chartSlice C.S_trim 0 δ_sep) cells) ∧
      IsCompact (C.Ψ '' chartSlice C.S_trim (-δ_sep) 0) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (C.Ψ '' chartSlice C.S_trim (-δ_sep) 0) cells) ∧
      IsCompact (C.Ψ '' chartSlice C.S_trim (-δ_sep) δ_sep) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (C.Ψ '' chartSlice C.S_trim (-δ_sep) δ_sep) cells) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (C.Ψ '' chartSlice C.S_midAmb (-δ_sep) δ_sep) cells) := by
    intro C hC
    obtain ⟨_, _, _, _, hMidAmbFull, hFullExt, hTrimExt, hCompExt, hClTrim, _,
      hPL, _, hSlices, _⟩ := hChartSys.2.2.1 C hC
    obtain ⟨_, _, _, _, ⟨cells_0p, hP_0p⟩, ⟨cells_m0, hP_m0⟩,
      ⟨cells_mp, hP_mp⟩, ⟨cells_mid, hP_mid⟩⟩ := hSlices δ_sep hδ_Ioo
    have hCompSub : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 →
        chartSlice C.S_trim a b ⊆ chartSlice C.S_ext (-1) 1 ∧
        IsCompact (C.Ψ '' chartSlice C.S_trim a b) := by
      intro a b ha hb
      have hSub : chartSlice C.S_trim a b ⊆ chartSlice C.S_ext (-1) 1 :=
        fun x hx => ⟨hTrimExt hx.1, le_trans ha hx.2.1, le_trans hx.2.2 hb⟩
      have hCl : IsClosed (chartSlice C.S_trim a b) := by
        have hEq : chartSlice C.S_trim a b =
            ((fun x : R3 => BraidClosure.mkR3 (x 0) 0 (x 2)) ⁻¹' C.S_trim) ∩
              ({x : R3 | a ≤ x 1} ∩ {x : R3 | x 1 ≤ b}) := by
          ext x; simp [chartSlice]
        rw [hEq]
        exact (hClTrim.preimage hCont_proj02).inter
          ((isClosed_le continuous_const (hCont_coord 1)).inter
            (isClosed_le (hCont_coord 1) continuous_const))
      exact ⟨hSub, (IsCompact.of_isClosed_subset hCompExt hCl hSub).image_of_continuousOn
        (hPL.1.1.mono hSub)⟩
    have hSub_0p := hCompSub 0 δ_sep (by norm_num) (by linarith)
    have hSub_m0 := hCompSub (-δ_sep) 0 (by linarith) (by norm_num)
    have hSub_mp := hCompSub (-δ_sep) δ_sep (by linarith) (by linarith)
    have hSub_mid : chartSlice C.S_midAmb (-δ_sep) δ_sep ⊆ chartSlice C.S_ext (-1) 1 :=
      fun x hx => ⟨hFullExt (hMidAmbFull hx.1), by linarith [hx.2.1], by linarith [hx.2.2]⟩
    exact ⟨hSub_0p.2,
      hPolyPush.1 _ _ cells_0p C.Ψ C.Ψ_inv hPL hSub_0p.1 hP_0p,
      hSub_m0.2,
      hPolyPush.1 _ _ cells_m0 C.Ψ C.Ψ_inv hPL hSub_m0.1 hP_m0,
      hSub_mp.2,
      hPolyPush.1 _ _ cells_mp C.Ψ C.Ψ_inv hPL hSub_mp.1 hP_mp,
      hPolyPush.1 _ _ cells_mid C.Ψ C.Ψ_inv hPL hSub_mid hP_mid⟩

  have hMp_union : M_plus = {y : R3 | ∃ P ∈ charts.map (fun C => C.Ψ '' chartSlice C.S_trim 0 δ_sep), y ∈ P} := by
    ext y; simp [M_plus]
  have hMm_union : M_minus = {y : R3 | ∃ P ∈ charts.map (fun C => C.Ψ '' chartSlice C.S_trim (-δ_sep) 0), y ∈ P} := by
    ext y; simp [M_minus]
  have hMb_union : M_both = {y : R3 | ∃ P ∈ charts.map (fun C => C.Ψ '' chartSlice C.S_trim (-δ_sep) δ_sep), y ∈ P} := by
    ext y; simp [M_both]

  obtain ⟨hComp_Mp, hReg_Mp, cells_Mp, hPart_Mp⟩ :
      IsCompact M_plus ∧ closure (interior M_plus) = M_plus ∧
      ∃ cells_Mp : List PolyCell3, IsPolyCellPartition M_plus cells_Mp := by
    rw [hMp_union]
    refine hPolyPush.2.1 _ ?_
    intro P hP
    rcases List.mem_map.mp hP with ⟨C, hC, rfl⟩
    exact ⟨(hChartPieces C hC).1, (hChartPieces C hC).2.1⟩

  obtain ⟨hComp_Mm, hReg_Mm, cells_Mm, hPart_Mm⟩ :
      IsCompact M_minus ∧ closure (interior M_minus) = M_minus ∧
      ∃ cells_Mm : List PolyCell3, IsPolyCellPartition M_minus cells_Mm := by
    rw [hMm_union]
    refine hPolyPush.2.1 _ ?_
    intro P hP
    rcases List.mem_map.mp hP with ⟨C, hC, rfl⟩
    exact ⟨(hChartPieces C hC).2.2.1, (hChartPieces C hC).2.2.2.1⟩

  obtain ⟨hComp_Mb, _, cells_Mb, hPart_Mb⟩ :
      IsCompact M_both ∧ closure (interior M_both) = M_both ∧
      ∃ cells_Mb : List PolyCell3, IsPolyCellPartition M_both cells_Mb := by
    rw [hMb_union]
    refine hPolyPush.2.1 _ ?_
    intro P hP
    rcases List.mem_map.mp hP with ⟨C, hC, rfl⟩
    exact ⟨(hChartPieces C hC).2.2.2.2.1, (hChartPieces C hC).2.2.2.2.2.1⟩

  have hMb_eq_union : M_both = M_plus ∪ M_minus := by
    ext y
    simp only [M_both, M_plus, M_minus, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨C, hC, x, ⟨hxS, hlo, hhi⟩, rfl⟩
      rcases le_total 0 (x 1) with h0 | h0
      · exact Or.inl ⟨C, hC, x, ⟨hxS, h0, hhi⟩, rfl⟩
      · exact Or.inr ⟨C, hC, x, ⟨hxS, hlo, h0⟩, rfl⟩
    · rintro (⟨C, hC, x, ⟨hxS, h0, hhi⟩, rfl⟩ | ⟨C, hC, x, ⟨hxS, hlo, h0⟩, rfl⟩)
      · exact ⟨C, hC, x, ⟨hxS, by linarith, hhi⟩, rfl⟩
      · exact ⟨C, hC, x, ⟨hxS, hlo, by linarith⟩, rfl⟩

  have hTaperProps : ∀ C ∈ charts,
      let P_C := C.Ψ '' chartSlice C.S_trim (-δ_sep) δ_sep
      let O_full := C.Ψ '' chartOpenSlice C.S_fullOpen δ_sep
      IsPiecewiseAffineMapOn M_both (fun y => BraidClosure.mkR3 (tcncChartTaperHat C δ_sep y) 0 0) ∧
      (∀ y : R3, 0 ≤ tcncChartTaperHat C δ_sep y ∧ tcncChartTaperHat C δ_sep y ≤ 1 / 2) ∧
      (∀ y ∈ S_surf, y ∈ P_C → tcncChartTaperHat C δ_sep y = C.baseHat (C.Ψ_inv y)) ∧
      (∀ y ∈ P_C \ O_full, tcncChartTaperHat C δ_sep y = 0) := by
    intro C hC P_C O_full
    obtain ⟨_, _, _, _, _, _, hTrimExt, _, _, _, hPL, _, hSlices,
      _, _, _, _, _, _, hExtSurfZero, hGPA_hat, hHatBounds, _, hHatZeroNotFullOpen, _⟩ :=
      hChartSys.2.2.1 C hC
    obtain ⟨cells_PC, hPart_PC⟩ := (hChartPieces C hC).2.2.2.2.2.1
    have hSub_sl_E : chartSlice C.S_trim (-δ_sep) δ_sep ⊆ chartSlice C.S_ext (-1) 1 :=
      fun x hx => ⟨hTrimExt hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hSub_PC_img : P_C ⊆ C.Ψ '' chartSlice C.S_ext (-1) 1 := Set.image_mono hSub_sl_E
    have hPA_inv_PC : IsPiecewiseAffineMapOn P_C C.Ψ_inv :=
      hRestr P_C _ cells_PC C.Ψ_inv hPart_PC hSub_PC_img hPL.2.1
    let h_raw : R3 → ℝ := fun x =>
      min (C.baseHat x) (max 0 ((2 / δ_sep) * ((3 / 4 : ℝ) * δ_sep - max (x 1) (-x 1))))
    have hGPA_abs1 : IsGlobalPA (fun x => max (x 1) (-x 1)) :=
      (hGPA_lat.2.2.1 _ _ hGPA_c1 hGPA_neg_c1).2.2.1
    have hGPA_const34 : IsGlobalPA (fun _ => (3 / 4 : ℝ) * δ_sep) := by
      simpa using hGPA_lat.1 0 ((3 / 4 : ℝ) * δ_sep)
    have hGPA_lin : IsGlobalPA (fun x => (2 / δ_sep) * ((3 / 4 : ℝ) * δ_sep - max (x 1) (-x 1))) :=
      hGPA_lat.2.1 (2 / δ_sep) _ (hGPA_lat.2.2.1 _ _ hGPA_const34 hGPA_abs1).2.1
    have hGPA_raw : IsGlobalPA h_raw :=
      (hGPA_lat.2.2.1 _ _ hGPA_hat ((hGPA_lat.2.2.1 _ _ hGPA_zero hGPA_lin).2.2.1)).2.2.2
    have hPA_raw_univ : IsPiecewiseAffineMapOn Set.univ (fun x => BraidClosure.mkR3 (h_raw x) 0 0) :=
      hGPA_lat.2.2.2 Set.univ [[]] _ _ _ hUnivPart hGPA_raw hGPA_zero hGPA_zero
    have hPA_comp_PC : IsPiecewiseAffineMapOn P_C (fun y => BraidClosure.mkR3 (h_raw (C.Ψ_inv y)) 0 0) :=
      hTK.1 P_C Set.univ C.Ψ_inv (fun x => BraidClosure.mkR3 (h_raw x) 0 0)
        hPA_inv_PC (fun _ _ => Set.mem_univ _) hPA_raw_univ
    have hEq_PC : Set.EqOn (fun y => BraidClosure.mkR3 (tcncChartTaperHat C δ_sep y) 0 0)
        (fun y => BraidClosure.mkR3 (h_raw (C.Ψ_inv y)) 0 0) P_C := by
      intro y hy
      dsimp only [tcncChartTaperHat, h_raw]
      rw [ite_eq_left_iff.mpr (fun h => absurd hy h), abs_eq_max_neg]
    have hPA_taper_PC : IsPiecewiseAffineMapOn P_C
        (fun y => BraidClosure.mkR3 (tcncChartTaperHat C δ_sep y) 0 0) := by
      obtain ⟨cells_c, hPart_c, hAff_c⟩ := hPA_comp_PC.2
      refine ⟨hPA_comp_PC.1.congr hEq_PC, cells_c, hPart_c, ?_⟩
      intro H hH
      obtain ⟨A, hA⟩ := hAff_c H hH
      refine ⟨A, (hEq_PC.mono ?_).trans hA⟩
      intro z hz; rw [hPart_c.2.2]; exact ⟨H, hH, hz⟩
    have hZeroBdry : ∀ y ∈ P_C \ O_full, tcncChartTaperHat C δ_sep y = 0 := by
      rintro y ⟨hy_PC, hy_notO⟩
      dsimp only [tcncChartTaperHat]
      rw [ite_eq_left_iff.mpr (fun h => absurd hy_PC h)]
      rcases hy_PC with ⟨x, hx_sl, rfl⟩
      have hx_E : x ∈ chartSlice C.S_ext (-1) 1 := hSub_sl_E hx_sl
      rw [hPL.2.2.2.2.1 x hx_E]
      by_cases hx_fo : BraidClosure.mkR3 (x 0) 0 (x 2) ∈ C.S_fullOpen
      · have hx_ge : δ_sep ≤ |x 1| := by
          by_contra hlt
          exact hy_notO (Set.mem_image_of_mem _ ⟨hx_fo, not_le.mp hlt⟩)
        have hx_le : |x 1| ≤ δ_sep := abs_le.mpr hx_sl.2
        have hx_abs : |x 1| = δ_sep := le_antisymm hx_le hx_ge
        rw [hx_abs]
        have hneg : (2 / δ_sep) * ((3 / 4 : ℝ) * δ_sep - δ_sep) ≤ 0 := by
          have h1 : 0 ≤ 2 / δ_sep := div_nonneg (by norm_num) (le_of_lt hδ_pos)
          have h2 : (3 / 4 : ℝ) * δ_sep - δ_sep ≤ 0 := by linarith
          exact mul_nonpos_of_nonneg_of_nonpos h1 h2
        rw [max_eq_left hneg, min_eq_right (hHatBounds x).2.1]
      · have hx_diff : BraidClosure.mkR3 (x 0) 0 (x 2) ∈ C.S_trim \ C.S_fullOpen := ⟨hx_sl.1, hx_fo⟩
        have h0 : C.baseHat x = 0 := by
          rw [← (hHatBounds x).1, hHatZeroNotFullOpen _ hx_diff]
        rw [h0, min_eq_left (le_max_left 0 _)]
    have hZeroOut : ∀ y : R3, y ∉ P_C → tcncChartTaperHat C δ_sep y = 0 := by
      intro y hy; dsimp [tcncChartTaperHat]; exact ite_eq_right_iff.mpr (fun h => absurd h hy)
    have hPC_sub_Mb : P_C ⊆ M_both := fun y hy => ⟨C, hC, hy⟩
    have hOpen_Ofull : IsOpen O_full := (hSlices δ_sep hδ_Ioo).1
    have hTrap_Mb : O_full ∩ M_both ⊆ P_C := by
      intro y ⟨hyO, hyMb⟩
      rw [hMb_eq_union] at hyMb
      rcases hyMb with hyMp | hyMm
      · rcases (hTrap C hC).1 ⟨hyO, hyMp⟩ with ⟨x, hx, rfl⟩
        exact Set.mem_image_of_mem _ ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
      · rcases (hTrap C hC).2 ⟨hyO, hyMm⟩ with ⟨x, hx, rfl⟩
        exact Set.mem_image_of_mem _ ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
    have hPA_Mb : IsPiecewiseAffineMapOn M_both
        (fun y => BraidClosure.mkR3 (tcncChartTaperHat C δ_sep y) 0 0) :=
      (hPolyPush.2.2 M_both cells_Mb hComp_Mb hPart_Mb).1 P_C O_full cells_PC
        (tcncChartTaperHat C δ_sep) hPC_sub_Mb hPart_PC hOpen_Ofull hTrap_Mb
        hPA_taper_PC hZeroBdry hZeroOut
    refine ⟨hPA_Mb, ?_, ?_, hZeroBdry⟩
    · intro y
      by_cases hy : y ∈ P_C
      · dsimp only [tcncChartTaperHat]
        rw [ite_eq_left_iff.mpr (fun h => absurd hy h)]
        exact ⟨le_min (hHatBounds _).2.1 (le_max_left _ _),
          le_trans (min_le_left _ _) (hHatBounds _).2.2⟩
      · rw [hZeroOut y hy]; exact ⟨le_rfl, by norm_num⟩
    · intro y hy_surf hy_PC
      dsimp only [tcncChartTaperHat]
      rw [ite_eq_left_iff.mpr (fun h => absurd hy_PC h)]
      rcases hy_PC with ⟨x, hx_sl, rfl⟩
      have hx_E : x ∈ chartSlice C.S_ext (-1) 1 := hSub_sl_E hx_sl
      have hx1 : x 1 = 0 := hExtSurfZero x hx_E hy_surf
      rw [hPL.2.2.2.2.1 x hx_E, hx1, abs_zero, sub_zero]
      have h32 : (2 / δ_sep) * ((3 / 4 : ℝ) * δ_sep) = 3 / 2 := by
        field_simp [ne_of_gt hδ_pos]; ring
      rw [h32, max_eq_right (by norm_num)]
      exact min_eq_left (le_trans (hHatBounds x).2.2 (by norm_num))

  have hPA_cumul_Mb : ∀ j : ℕ, IsPiecewiseAffineMapOn M_both
      (fun y => BraidClosure.mkR3 (Φ_hat j y) 0 0) := by
    intro j
    induction j with
    | zero =>
      change IsPiecewiseAffineMapOn M_both (fun _ => BraidClosure.mkR3 0 0 0)
      exact hGPA_lat.2.2.2 M_both cells_Mb _ _ _ hPart_Mb hGPA_zero hGPA_zero hGPA_zero
    | succ j ih =>
      by_cases hj : j < charts.length
      · have hEqStep : (fun y => BraidClosure.mkR3 (Φ_hat (j + 1) y) 0 0) =
            (fun y => BraidClosure.mkR3 (max (Φ_hat j y) (tcncChartTaperHat (charts[j]'hj) δ_sep y)) 0 0) := by
          ext y i; simp [Φ_hat, tcncCumulCeil, hj]
        rw [hEqStep]
        exact (hPolyPush.2.2 M_both cells_Mb hComp_Mb hPart_Mb).2
          (Φ_hat j) (tcncChartTaperHat (charts[j]'hj) δ_sep)
          ih (hTaperProps _ (List.getElem_mem hj)).1
      · have hEqStep : (fun y => BraidClosure.mkR3 (Φ_hat (j + 1) y) 0 0) =
            (fun y => BraidClosure.mkR3 (Φ_hat j y) 0 0) := by
          ext y i; simp [Φ_hat, tcncCumulCeil, hj]
        rw [hEqStep]; exact ih

  have hBounds_cumul : ∀ j : ℕ, ∀ y : R3, 0 ≤ Φ_hat j y ∧ Φ_hat j y ≤ 1 / 2 := by
    intro j
    induction j with
    | zero => intro y; simp [Φ_hat, tcncCumulCeil]
    | succ j ih =>
      intro y
      by_cases hj : j < charts.length
      · simp only [Φ_hat, tcncCumulCeil, hj, ↓reduceDIte]
        have hT := (hTaperProps _ (List.getElem_mem hj)).2.1 y
        exact ⟨le_trans (ih y).1 (le_max_left _ _), max_le (ih y).2 hT.2⟩
      · simp only [Φ_hat, tcncCumulCeil, hj, ↓reduceDIte]
        exact ih y

  have hMono_cumul : ∀ j : ℕ, ∀ y : R3, Φ_hat j y ≤ Φ_hat (j + 1) y := by
    intro j y
    by_cases hj : j < charts.length
    · simp only [Φ_hat, tcncCumulCeil, hj, ↓reduceDIte]
      exact le_max_left _ _
    · simp only [Φ_hat, tcncCumulCeil, hj, ↓reduceDIte]
      exact le_rfl

  have hMono_le : ∀ {a b : ℕ}, a ≤ b → ∀ y : R3, Φ_hat a y ≤ Φ_hat b y := by
    intro a b hab y
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hMono_cumul _ y)

  have hTop_surf : ∀ y ∈ S_surf, Φ_hat charts.length y = 1 / 2 := by
    rintro y ⟨u, hu, rfl⟩
    obtain ⟨C, hC, ⟨x, hx_supp, hx_eq⟩, hHat_half⟩ := hChartSys.2.2.2.1 u hu
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hC
    obtain ⟨hExt0, _, hSuppTrim, _, _, _, hTrimExt, _⟩ := hChartSys.2.2.1 _ (List.getElem_mem hk)
    have hx_trim : x ∈ (charts[k]'hk).S_trim := hSuppTrim hx_supp
    have hx1 : x 1 = 0 := hExt0 x (hTrimExt hx_trim)
    have hy_PC : f_ann u ∈ (charts[k]'hk).Ψ '' chartSlice (charts[k]'hk).S_trim (-δ_sep) δ_sep := by
      rw [← hx_eq]
      exact Set.mem_image_of_mem _ ⟨by rwa [hMk02_eq x hx1], by linarith, by linarith⟩
    have hTaper_val : tcncChartTaperHat (charts[k]'hk) δ_sep (f_ann u) = 1 / 2 := by
      rw [(hTaperProps _ (List.getElem_mem hk)).2.2.1 (f_ann u) (Set.mem_image_of_mem _ hu) hy_PC,
          hHat_half]
    have hStep_ge : 1 / 2 ≤ Φ_hat (k + 1) (f_ann u) := by
      simp only [Φ_hat, tcncCumulCeil, hk, ↓reduceDIte]
      rw [hTaper_val]
      exact le_max_right _ _
    have hLen_ge : Φ_hat (k + 1) (f_ann u) ≤ Φ_hat charts.length (f_ann u) :=
      hMono_le (Nat.succ_le_of_lt hk) (f_ann u)
    exact le_antisymm (hBounds_cumul charts.length (f_ann u)).2 (le_trans hStep_ge hLen_ge)

  have hPerChartShared : ∀ (k : Fin charts.length),
      let C := charts[k.val]'k.isLt
      let C' := flipCollarChart C
      let O_full := C.Ψ '' chartOpenSlice C.S_fullOpen δ_sep
      let O_mid := C.Ψ '' chartOpenSlice C.S_midOpen δ_sep
      let P_mid := C.Ψ '' chartSlice C.S_midAmb (-δ_sep) δ_sep
      O_mid ⊆ P_mid ∧
      P_mid ∩ S_surf ⊆ C.Ψ '' C.S_trim ∧
      (∀ U_2d : Set R3,
        (∀ u ∈ U_2d, u 1 = 0) →
        (∀ u ∈ U_2d, ∃ r > 0, ∀ v : R3, v 1 = 0 → ‖v - u‖ < r → v ∈ U_2d) →
        U_2d ⊆ {u : R3 | u ∈ annModelMid ∧ 19 / 64 < plTorusDist u ∧ plTorusDist u < 29 / 64} →
        f_ann '' U_2d ⊆ P_mid →
        f_ann '' U_2d ⊆ O_mid) ∧
      (∀ y ∈ S_surf \ O_mid, Φ_hat (k.val + 1) y = Φ_hat k.val y) ∧
      (∀ x₀ ∈ C.S_trim \ C.S_fullOpen, Φ_hat (k.val + 1) (C.Ψ x₀) = Φ_hat k.val (C.Ψ x₀)) ∧
      C'.Ψ '' chartSlice C'.S_ext (-1) 1 = C.Ψ '' chartSlice C.S_ext (-1) 1 ∧
      IsPLHomeoOn (chartSlice C'.S_ext (-1) 1) (C'.Ψ '' chartSlice C'.S_ext (-1) 1) C'.Ψ C'.Ψ_inv ∧
      C'.Ψ '' chartSlice C'.S_trim 0 δ_sep = C.Ψ '' chartSlice C.S_trim (-δ_sep) 0 ∧
      C'.Ψ '' chartOpenSlice C'.S_fullOpen δ_sep = O_full ∧
      C'.Ψ '' chartOpenSlice C'.S_midOpen δ_sep = O_mid ∧
      C'.Ψ '' C'.S_trim = C.Ψ '' C.S_trim := by
    intro k C C' O_full O_mid P_mid
    have hC : C ∈ charts := List.getElem_mem k.isLt
    obtain ⟨hExt0, _, _, hMidOpenAmb, hMidAmbFull, hFullExt, hTrimExt, _, _, _,
      hPL, _, _, _, hMidAmbToTrim, _, hMidAmbEscape, _, hExtIntRadSurf,
      hExtSurfZero, _, hHatBounds, hHatZeroNotMidOpen, hHatZeroNotFullOpen, _⟩ :=
      hChartSys.2.2.1 C hC
    have hInj_C : Set.InjOn C.Ψ (chartSlice C.S_ext (-1) 1) := by
      intro a ha b hb hEq
      calc a = C.Ψ_inv (C.Ψ a) := (hPL.2.2.2.2.1 a ha).symm
        _ = C.Ψ_inv (C.Ψ b) := by rw [hEq]
        _ = b := hPL.2.2.2.2.1 b hb
    have hOmid_sub_Pmid : O_mid ⊆ P_mid := by
      rintro y ⟨x, ⟨hxS, hx_lt⟩, rfl⟩
      exact Set.mem_image_of_mem _
        ⟨hMidOpenAmb hxS, le_of_lt (abs_lt.mp hx_lt).1, le_of_lt (abs_lt.mp hx_lt).2⟩
    have hPmid_surf_trim : P_mid ∩ S_surf ⊆ C.Ψ '' C.S_trim := by
      rintro y ⟨⟨x, hx_sl, rfl⟩, hy_surf⟩
      have hx_sl1 : x ∈ chartSlice C.S_midAmb (-1) 1 :=
        ⟨hx_sl.1, by linarith [hx_sl.2.1], by linarith [hx_sl.2.2]⟩
      have hx_E : x ∈ chartSlice C.S_ext (-1) 1 :=
        ⟨hFullExt (hMidAmbFull hx_sl.1), hx_sl1.2.1, hx_sl1.2.2⟩
      have hx1 : x 1 = 0 := hExtSurfZero x hx_E hy_surf
      have hx_mk_trim : BraidClosure.mkR3 (x 0) 0 (x 2) ∈ C.S_trim :=
        hMidAmbToTrim x hx_sl1 (hSurf_Wmid hy_surf)
      have hx_trim : x ∈ C.S_trim := by rwa [← hMk02_eq x hx1]
      exact Set.mem_image_of_mem _ hx_trim
    have hEscape2D : ∀ U_2d : Set R3,
        (∀ u ∈ U_2d, u 1 = 0) →
        (∀ u ∈ U_2d, ∃ r > 0, ∀ v : R3, v 1 = 0 → ‖v - u‖ < r → v ∈ U_2d) →
        U_2d ⊆ {u : R3 | u ∈ annModelMid ∧ 19 / 64 < plTorusDist u ∧ plTorusDist u < 29 / 64} →
        f_ann '' U_2d ⊆ P_mid →
        f_ann '' U_2d ⊆ O_mid := by
      intro U_2d _ hOpen2D hU_sub hImg_Pmid y hy_U
      rcases hy_U with ⟨u, hu_U, rfl⟩
      obtain ⟨hu_mid, hu_gt, hu_lt⟩ := hU_sub hu_U
      have hfu_Pmid : f_ann u ∈ P_mid := hImg_Pmid (Set.mem_image_of_mem _ hu_U)
      rcases hfu_Pmid with ⟨x₀, hx₀_sl, hx₀_eq⟩
      have hx₀_E : x₀ ∈ chartSlice C.S_ext (-1) 1 :=
        ⟨hFullExt (hMidAmbFull hx₀_sl.1), by linarith [hx₀_sl.2.1], by linarith [hx₀_sl.2.2]⟩
      have hx₀_1 : x₀ 1 = 0 :=
        hExtSurfZero x₀ hx₀_E (hx₀_eq.symm ▸ Set.mem_image_of_mem _ hu_mid)
      have hx₀_amb : x₀ ∈ C.S_midAmb := by
        rw [← hMk02_eq x₀ hx₀_1]; exact hx₀_sl.1
      have hx₀_open : x₀ ∈ C.S_midOpen := by
        by_contra hx₀_notOpen
        obtain ⟨r_u, hr_u, hBall_u⟩ := hOpen2D u hu_U
        let K_far : Set R3 := {v : R3 | v ∈ annModelMid ∧ r_u ≤ ‖v - u‖}
        have hCl_far : IsClosed {v : R3 | r_u ≤ ‖v - u‖} :=
          isClosed_le continuous_const (continuous_id.sub continuous_const).norm
        have hComp_Kfar : IsCompact K_far :=
          IsCompact.of_isClosed_subset hComp_annMid
            (hComp_annMid.isClosed.inter hCl_far) Set.inter_subset_left
        let F_far : Set R3 := f_ann '' K_far
        have hCl_Ffar : IsClosed F_far :=
          (hComp_Kfar.image_of_continuousOn (hPA_f.2.2.1.mono Set.inter_subset_left)).isClosed
        have hfu_not_Ffar : f_ann u ∉ F_far := by
          rintro ⟨v, ⟨hv_mid, hv_far⟩, hv_eq⟩
          have huv : v = u := hInj_f hv_mid hu_mid hv_eq
          subst huv
          simp only [sub_self, norm_zero] at hv_far
          linarith
        obtain ⟨ε_y, hε_y, hBall_y⟩ :=
          Metric.isOpen_iff.mp hCl_Ffar.isOpen_compl (C.Ψ x₀) (hx₀_eq.symm ▸ hfu_not_Ffar)
        obtain ⟨r_x, hr_x, hCont_Ψ⟩ :=
          Metric.continuousOn_iff.mp hPL.1.1 x₀ hx₀_E ε_y hε_y
        have hRad_x₀ : 19 / 64 < plTorusDist (Φ_col (C.Ψ x₀)) ∧
            plTorusDist (Φ_col (C.Ψ x₀)) < 29 / 64 := by
          rw [hx₀_eq]
          exact hChartSys.2.1 u hu_mid hu_gt hu_lt
        obtain ⟨x', ⟨hx'_ext, hx'_notAmb⟩, hx'_norm, hx'_r1, hx'_r2⟩ :=
          hMidAmbEscape x₀ ⟨hx₀_amb, hx₀_notOpen⟩ hRad_x₀.1 hRad_x₀.2 r_x hr_x
        have hx'_1 : x' 1 = 0 := hExt0 x' hx'_ext
        have hx'_E : x' ∈ chartSlice C.S_ext (-1) 1 :=
          ⟨by rwa [hMk02_eq x' hx'_1], by linarith, by linarith⟩
        have hΨx'_not_Ffar : C.Ψ x' ∉ F_far :=
          hBall_y (hCont_Ψ x' hx'_E (by rwa [dist_eq_norm]))
        have hΨx'_surf : C.Ψ x' ∈ S_surf := hExtIntRadSurf x' hx'_ext hx'_r1 hx'_r2
        rcases hΨx'_surf with ⟨v', hv'_mid, hv'_eq⟩
        have hv'_lt : ‖v' - u‖ < r_u := by
          by_contra hge
          exact hΨx'_not_Ffar (hv'_eq ▸ Set.mem_image_of_mem f_ann ⟨hv'_mid, not_lt.mp hge⟩)
        have hv'_U : v' ∈ U_2d := hBall_u v' hv'_mid.2.2.2 hv'_lt
        have hΨx'_Pmid : C.Ψ x' ∈ P_mid := hv'_eq ▸ hImg_Pmid (Set.mem_image_of_mem f_ann hv'_U)
        rcases hΨx'_Pmid with ⟨x'', hx''_sl, hx''_eq⟩
        have hx''_E : x'' ∈ chartSlice C.S_ext (-1) 1 :=
          ⟨hFullExt (hMidAmbFull hx''_sl.1), by linarith [hx''_sl.2.1], by linarith [hx''_sl.2.2]⟩
        have hx'_eq_x'' : x' = x'' := hInj_C hx'_E hx''_E hx''_eq.symm
        have hx'_in_amb : x' ∈ C.S_midAmb := by
          rw [← hMk02_eq x' hx'_1, hx'_eq_x'']
          exact hx''_sl.1
        exact hx'_notAmb hx'_in_amb
      rw [← hx₀_eq]
      exact Set.mem_image_of_mem _ ⟨by rwa [hMk02_eq x₀ hx₀_1], by rw [hx₀_1, abs_zero]; exact hδ_pos⟩
    have hOff_Omid : ∀ y ∈ S_surf \ O_mid, Φ_hat (k.val + 1) y = Φ_hat k.val y := by
      rintro y ⟨hy_surf, hy_notOmid⟩
      simp only [Φ_hat, tcncCumulCeil, k.isLt, ↓reduceDIte]
      have hZeroTaper : tcncChartTaperHat C δ_sep y = 0 := by
        by_cases hy_PC : y ∈ C.Ψ '' chartSlice C.S_trim (-δ_sep) δ_sep
        · rw [(hTaperProps C hC).2.2.1 y hy_surf hy_PC]
          rcases hy_PC with ⟨x, hx_sl, rfl⟩
          have hx_E : x ∈ chartSlice C.S_ext (-1) 1 :=
            ⟨hTrimExt hx_sl.1, by linarith [hx_sl.2.1], by linarith [hx_sl.2.2]⟩
          have hx1 : x 1 = 0 := hExtSurfZero x hx_E hy_surf
          rw [hPL.2.2.2.2.1 x hx_E]
          have hx_ext : x ∈ C.S_ext := by
            rw [← hMk02_eq x hx1]; exact hTrimExt hx_sl.1
          have hx_notMid : x ∉ C.S_midOpen := by
            intro hx_mid
            exact hy_notOmid (Set.mem_image_of_mem _
              ⟨by rwa [hMk02_eq x hx1], by rw [hx1, abs_zero]; exact hδ_pos⟩)
          exact hHatZeroNotMidOpen x hx_ext (hSurf_Wmid hy_surf) hx_notMid
        · dsimp [tcncChartTaperHat]; exact ite_eq_right_iff.mpr (fun h => absurd h hy_PC)
      rw [hZeroTaper]
      exact max_eq_left (hBounds_cumul k.val y).1
    have hOff_FullOpen : ∀ x₀ ∈ C.S_trim \ C.S_fullOpen,
        Φ_hat (k.val + 1) (C.Ψ x₀) = Φ_hat k.val (C.Ψ x₀) := by
      intro x₀ hx₀_diff
      simp only [Φ_hat, tcncCumulCeil, k.isLt, ↓reduceDIte]
      have hx₀_1 : x₀ 1 = 0 := hExt0 x₀ (hTrimExt hx₀_diff.1)
      have hx₀_E : x₀ ∈ chartSlice C.S_ext (-1) 1 :=
        ⟨by rw [hMk02_eq x₀ hx₀_1]; exact hTrimExt hx₀_diff.1, by linarith, by linarith⟩
      have hZeroTaper : tcncChartTaperHat C δ_sep (C.Ψ x₀) = 0 := by
        by_cases hIn : C.Ψ x₀ ∈ C.Ψ '' chartSlice C.S_trim (-δ_sep) δ_sep
        · dsimp only [tcncChartTaperHat]
          rw [ite_eq_left_iff.mpr (fun h => absurd hIn h),
              hPL.2.2.2.2.1 x₀ hx₀_E, hHatZeroNotFullOpen x₀ hx₀_diff,
              min_eq_left (le_max_left 0 _)]
        · dsimp [tcncChartTaperHat]; exact ite_eq_right_iff.mpr (fun h => absurd h hIn)
      rw [hZeroTaper]
      exact max_eq_left (hBounds_cumul k.val (C.Ψ x₀)).1
    have hFlipSliceEq : ∀ (S : Set R3) (a b : ℝ),
        flipMidCoord '' chartSlice S a b = chartSlice S (-b) (-a) := by
      intro S a b
      ext x
      constructor
      · rintro ⟨w, ⟨hwS, hwa, hwb⟩, rfl⟩
        dsimp only [chartSlice, Set.mem_ofPred_eq]
        rw [hFlip_mk02]
        exact ⟨hwS, by dsimp [flipMidCoord, BraidClosure.mkR3]; linarith,
          by dsimp [flipMidCoord, BraidClosure.mkR3]; linarith⟩
      · intro ⟨hxS, hxa, hxb⟩
        refine ⟨flipMidCoord x, ?_, hFlip_invol x⟩
        dsimp only [chartSlice, Set.mem_ofPred_eq]
        rw [hFlip_mk02]
        exact ⟨hxS, by dsimp [flipMidCoord, BraidClosure.mkR3]; linarith,
          by dsimp [flipMidCoord, BraidClosure.mkR3]; linarith⟩
    have hFlipOpenEq : ∀ (S : Set R3) (δ : ℝ),
        flipMidCoord '' chartOpenSlice S δ = chartOpenSlice S δ := by
      intro S δ
      ext x
      constructor
      · rintro ⟨w, ⟨hwS, hwδ⟩, rfl⟩
        dsimp only [chartOpenSlice, Set.mem_ofPred_eq]
        rw [hFlip_mk02]
        exact ⟨hwS, by dsimp [flipMidCoord, BraidClosure.mkR3]; rwa [abs_neg]⟩
      · intro ⟨hxS, hxδ⟩
        refine ⟨flipMidCoord x, ?_, hFlip_invol x⟩
        dsimp only [chartOpenSlice, Set.mem_ofPred_eq]
        rw [hFlip_mk02]
        exact ⟨hxS, by dsimp [flipMidCoord, BraidClosure.mkR3]; rwa [abs_neg]⟩
    have hC'_E_img : C'.Ψ '' chartSlice C'.S_ext (-1) 1 = C.Ψ '' chartSlice C.S_ext (-1) 1 := by
      change (fun x => C.Ψ (flipMidCoord x)) '' chartSlice C.S_ext (-1) 1 = _
      rw [← Set.image_image, hFlipSliceEq, neg_neg]
    have hPL_C' : IsPLHomeoOn (chartSlice C'.S_ext (-1) 1)
        (C'.Ψ '' chartSlice C'.S_ext (-1) 1) C'.Ψ C'.Ψ_inv := by
      let E_C := chartSlice C.S_ext (-1) 1
      obtain ⟨cells_E, hPart_E, _⟩ := hPL.1.2
      have hPA_flip_E : IsPiecewiseAffineMapOn E_C flipMidCoord :=
        hRestr E_C Set.univ cells_E flipMidCoord hPart_E (fun _ _ => Set.mem_univ _) hPA_flip_univ
      have hMaps_flip_E : Set.MapsTo flipMidCoord E_C E_C := by
        intro x hx
        have hEqE : flipMidCoord '' E_C = E_C := by
          dsimp only [E_C]
          rw [hFlipSliceEq, neg_neg]
        rw [← hEqE]
        exact Set.mem_image_of_mem _ hx
      have hPA_C'Ψ : IsPiecewiseAffineMapOn E_C C'.Ψ :=
        hTK.1 E_C E_C flipMidCoord C.Ψ hPA_flip_E hMaps_flip_E hPL.1
      have hPA_C'inv : IsPiecewiseAffineMapOn (C'.Ψ '' E_C) C'.Ψ_inv := by
        change IsPiecewiseAffineMapOn (C'.Ψ '' chartSlice C'.S_ext (-1) 1) C'.Ψ_inv
        rw [hC'_E_img]
        exact hTK.1 (C.Ψ '' E_C) Set.univ C.Ψ_inv flipMidCoord
          hPL.2.1 (fun _ _ => Set.mem_univ _) hPA_flip_univ
      refine ⟨hPA_C'Ψ, hPA_C'inv, ?_, ?_, ?_, ?_⟩
      · intro x hx; exact Set.mem_image_of_mem C'.Ψ hx
      · intro y hy
        rw [hC'_E_img] at hy
        exact hMaps_flip_E (hPL.2.2.2.1 hy)
      · intro x hx
        change flipMidCoord (C.Ψ_inv (C.Ψ (flipMidCoord x))) = x
        rw [hPL.2.2.2.2.1 (flipMidCoord x) (hMaps_flip_E hx), hFlip_invol]
      · intro y hy
        rw [hC'_E_img] at hy
        change C.Ψ (flipMidCoord (flipMidCoord (C.Ψ_inv y))) = y
        rw [hFlip_invol, hPL.2.2.2.2.2 y hy]
    have hC'_slice0 : C'.Ψ '' chartSlice C'.S_trim 0 δ_sep =
        C.Ψ '' chartSlice C.S_trim (-δ_sep) 0 := by
      change (fun x => C.Ψ (flipMidCoord x)) '' chartSlice C.S_trim 0 δ_sep = _
      rw [← Set.image_image, hFlipSliceEq, neg_zero]
    have hC'_Ofull : C'.Ψ '' chartOpenSlice C'.S_fullOpen δ_sep = O_full := by
      change (fun x => C.Ψ (flipMidCoord x)) '' chartOpenSlice C.S_fullOpen δ_sep = _
      rw [← Set.image_image, hFlipOpenEq]
    have hC'_Omid : C'.Ψ '' chartOpenSlice C'.S_midOpen δ_sep = O_mid := by
      change (fun x => C.Ψ (flipMidCoord x)) '' chartOpenSlice C.S_midOpen δ_sep = _
      rw [← Set.image_image, hFlipOpenEq]
    have hC'_Strim : C'.Ψ '' C'.S_trim = C.Ψ '' C.S_trim := by
      refine Set.image_congr ?_
      intro x hx
      change C.Ψ (flipMidCoord x) = C.Ψ x
      rw [hFlip_zero x (hExt0 x (hTrimExt hx))]
    exact ⟨hOmid_sub_Pmid, hPmid_surf_trim, hEscape2D, hOff_Omid, hOff_FullOpen,
      hC'_E_img, hPL_C', hC'_slice0, hC'_Ofull, hC'_Omid, hC'_Strim⟩

  have hMp_Wmid : M_plus ⊆ W_mid := by
    rintro y ⟨C, hC, x, hx, rfl⟩
    exact (hChartSys.2.2.1 C hC).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Set.mem_image_of_mem _ ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩)
  have hMm_Wmid : M_minus ⊆ W_mid := by
    rintro y ⟨C, hC, x, hx, rfl⟩
    exact (hChartSys.2.2.1 C hC).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Set.mem_image_of_mem _ ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩)
  have hSurf_Mp : S_surf ⊆ M_plus := by
    dsimp only [S_surf, M_plus]
    rw [← hInter_M]; exact Set.inter_subset_left
  have hSurf_Mm : S_surf ⊆ M_minus := by
    dsimp only [S_surf, M_minus]
    rw [← hInter_M]; exact Set.inter_subset_right

  have hPA_cumul_Mp : ∀ j ≤ charts.length,
      IsPiecewiseAffineMapOn M_plus (fun y => BraidClosure.mkR3 (Φ_hat j y) 0 0) :=
    fun j _ => hRestr M_plus M_both cells_Mp _ hPart_Mp
      (by rw [hMb_eq_union]; exact Set.subset_union_left) (hPA_cumul_Mb j)
  have hPA_cumul_Mm : ∀ j ≤ (charts.map flipCollarChart).length,
      IsPiecewiseAffineMapOn M_minus (fun y => BraidClosure.mkR3 (Φ_hat j y) 0 0) :=
    fun j _ => hRestr M_minus M_both cells_Mm _ hPart_Mm
      (by rw [hMb_eq_union]; exact Set.subset_union_right) (hPA_cumul_Mb j)

  have hEndFacts : ∀ (h0 : 0 < charts.length) (h1 : 1 < charts.length),
      let C_out := charts[0]'h0
      let C_in := charts[1]'h1
      (∀ u₀ ∈ annModelMid, 231 / 512 ≤ plTorusDist u₀ →
        C_out.Ψ_inv (f_ann u₀) = u₀ ∧
        (flipCollarChart C_out).Ψ_inv (f_ann u₀) = u₀ ∧
        f_ann u₀ ∈ C_out.Ψ '' chartOpenSlice C_out.S_midOpen δ_sep ∧
        Φ_hat 1 (f_ann u₀) = 1 / 2) ∧
      (∀ v₀ ∈ annModelMid, plTorusDist v₀ ≤ 153 / 512 →
        f_ann v₀ ∉ C_out.Ψ '' chartSlice C_out.S_ext (-1) 1 ∧
        C_in.Ψ_inv (f_ann v₀) = v₀ ∧
        (flipCollarChart C_in).Ψ_inv (f_ann v₀) = v₀ ∧
        f_ann v₀ ∈ C_in.Ψ '' chartOpenSlice C_in.S_midOpen δ_sep ∧
        Φ_hat 1 (f_ann v₀) = 0 ∧
        Φ_hat 2 (f_ann v₀) = 1 / 2 ∧
        ∀ z ∈ Set.Icc (-δ_sep) δ_sep,
          C_in.Ψ (BraidClosure.mkR3 (v₀ 0) z (v₀ 2)) ∉ C_out.Ψ '' chartSlice C_out.S_ext (-1) 1) := by
    intro h0 h1 C_out C_in
    obtain ⟨hDisj01, hEndOut, hEndIn⟩ := hChartSys.2.2.2.2.2 h0 h1
    obtain ⟨_, hSuppMid_out, hSuppTrim_out, _, _, _, hTrimExt_out, _⟩ :=
      hChartSys.2.2.1 C_out (List.getElem_mem h0)
    obtain ⟨_, hSuppMid_in, hSuppTrim_in, _, _, _, hTrimExt_in, _⟩ :=
      hChartSys.2.2.1 C_in (List.getElem_mem h1)
    refine ⟨?_, ?_⟩
    · intro u₀ hu₀ h231
      obtain ⟨hΨ_u, hInv_u, hu_supp, hHat_u, _⟩ := hEndOut u₀ hu₀ h231
      have hu1 : u₀ 1 = 0 := hu₀.2.2.2
      have hFlipInv_u : (flipCollarChart C_out).Ψ_inv (f_ann u₀) = u₀ := by
        change flipMidCoord (C_out.Ψ_inv (f_ann u₀)) = u₀
        rw [hInv_u, hFlip_zero u₀ hu1]
      have hfu_Omid : f_ann u₀ ∈ C_out.Ψ '' chartOpenSlice C_out.S_midOpen δ_sep := by
        rw [← hΨ_u]
        exact Set.mem_image_of_mem _
          ⟨by rw [hMk02_eq u₀ hu1]; exact hSuppMid_out hu_supp,
           by rw [hu1, abs_zero]; exact hδ_pos⟩
      have hfu_PC : f_ann u₀ ∈ C_out.Ψ '' chartSlice C_out.S_trim (-δ_sep) δ_sep := by
        rw [← hΨ_u]
        exact Set.mem_image_of_mem _
          ⟨by rw [hMk02_eq u₀ hu1]; exact hSuppTrim_out hu_supp, by linarith, by linarith⟩
      have hΦ1 : Φ_hat 1 (f_ann u₀) = 1 / 2 := by
        simp only [Φ_hat, tcncCumulCeil, h0, ↓reduceDIte]
        rw [(hTaperProps C_out (List.getElem_mem h0)).2.2.1 (f_ann u₀)
              (Set.mem_image_of_mem _ hu₀) hfu_PC,
            hInv_u, hHat_u]
        norm_num
      exact ⟨hInv_u, hFlipInv_u, hfu_Omid, hΦ1⟩
    · intro v₀ hv₀ h153
      obtain ⟨hNotOut, hΨ_v, hInv_v, hv_supp, hHat_v, _⟩ := hEndIn v₀ hv₀ h153
      have hv1 : v₀ 1 = 0 := hv₀.2.2.2
      have hFlipInv_v : (flipCollarChart C_in).Ψ_inv (f_ann v₀) = v₀ := by
        change flipMidCoord (C_in.Ψ_inv (f_ann v₀)) = v₀
        rw [hInv_v, hFlip_zero v₀ hv1]
      have hfv_Omid : f_ann v₀ ∈ C_in.Ψ '' chartOpenSlice C_in.S_midOpen δ_sep := by
        rw [← hΨ_v]
        exact Set.mem_image_of_mem _
          ⟨by rw [hMk02_eq v₀ hv1]; exact hSuppMid_in hv_supp,
           by rw [hv1, abs_zero]; exact hδ_pos⟩
      have hfv_notPC0 : f_ann v₀ ∉ C_out.Ψ '' chartSlice C_out.S_trim (-δ_sep) δ_sep := by
        intro hIn0
        apply hNotOut
        refine Set.image_mono ?_ hIn0
        intro x hx; exact ⟨hTrimExt_out hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
      have hΦ1_0 : Φ_hat 1 (f_ann v₀) = 0 := by
        simp only [Φ_hat, tcncCumulCeil, h0, ↓reduceDIte]
        have hT0 : tcncChartTaperHat C_out δ_sep (f_ann v₀) = 0 := by
          dsimp [tcncChartTaperHat]; exact ite_eq_right_iff.mpr (fun h => absurd h hfv_notPC0)
        rw [hT0]; norm_num
      have hfv_PC1 : f_ann v₀ ∈ C_in.Ψ '' chartSlice C_in.S_trim (-δ_sep) δ_sep := by
        rw [← hΨ_v]
        exact Set.mem_image_of_mem _
          ⟨by rw [hMk02_eq v₀ hv1]; exact hSuppTrim_in hv_supp, by linarith, by linarith⟩
      have hΦ2 : Φ_hat 2 (f_ann v₀) = 1 / 2 := by
        have hEq2 : Φ_hat 2 (f_ann v₀) =
            max (Φ_hat 1 (f_ann v₀)) (tcncChartTaperHat C_in δ_sep (f_ann v₀)) := by
          simp [Φ_hat, tcncCumulCeil, h1, C_in]
        rw [hEq2, hΦ1_0,
            (hTaperProps C_in (List.getElem_mem h1)).2.2.1 (f_ann v₀)
              (Set.mem_image_of_mem _ hv₀) hfv_PC1,
            hInv_v, hHat_v]
        norm_num
      have hAvoidOut : ∀ z ∈ Set.Icc (-δ_sep) δ_sep,
          C_in.Ψ (BraidClosure.mkR3 (v₀ 0) z (v₀ 2)) ∉ C_out.Ψ '' chartSlice C_out.S_ext (-1) 1 := by
        intro z hz hInOut
        have hv_in_E : BraidClosure.mkR3 (v₀ 0) z (v₀ 2) ∈ chartSlice C_in.S_ext (-1) 1 := by
          refine ⟨?_, by dsimp [BraidClosure.mkR3]; linarith [hz.1],
            by dsimp [BraidClosure.mkR3]; linarith [hz.2]⟩
          have hmk_eq : BraidClosure.mkR3 ((BraidClosure.mkR3 (v₀ 0) z (v₀ 2)) 0) 0
              ((BraidClosure.mkR3 (v₀ 0) z (v₀ 2)) 2) = v₀ := by
            ext i; fin_cases i <;> simp [BraidClosure.mkR3, hv1]
          rw [hmk_eq]
          exact hTrimExt_in (hSuppTrim_in hv_supp)
        exact Set.disjoint_left.mp hDisj01 hInOut (Set.mem_image_of_mem _ hv_in_E)
      exact ⟨hNotOut, hInv_v, hFlipInv_v, hfv_Omid, hΦ1_0, hΦ2, hAvoidOut⟩

  refine ⟨hInter_M, ?_, ?_⟩
  · refine ⟨hδ_pos, hδ_le, hChartSys.1, hComp_Mp, hReg_Mp, ⟨cells_Mp, hPart_Mp⟩,
      hMp_Wmid, hSurf_Mp, hChartSys.2.1, fun _ => rfl, hPA_cumul_Mp, ?_, hTop_surf, ?_, ?_⟩
    · intro j _ y _
      exact ⟨(hBounds_cumul j y).1, hMono_cumul j y, (hBounds_cumul (j + 1) y).2⟩
    · intro k
      let C := charts[k.val]'k.isLt
      have hC : C ∈ charts := List.getElem_mem k.isLt
      obtain ⟨hExt0, _, _, hMidOpenAmb, hMidAmbFull, hFullExt, hTrimExt, hCompExt, hClTrim, _,
        hPL, _, hSlices, _, _, _, _, hTrimSurf, _, hExtSurfZero, _, _, _, _, hRadSlice, _⟩ :=
        hChartSys.2.2.1 C hC
      obtain ⟨hOpen_Ofull, hOpen_Omid, _, _, hCells_0p, _, _, _⟩ := hSlices δ_sep hδ_Ioo
      obtain ⟨hOmid_Pmid, hPmid_trim, hEsc2D, hOff_Omid, hOff_FO, _⟩ := hPerChartShared k
      obtain ⟨cells_Pmid, hPart_Pmid⟩ := (hChartPieces C hC).2.2.2.2.2.2
      refine ⟨hExt0, hTrimExt, hMidOpenAmb.trans hMidAmbFull, hFullExt,
        hCompExt, hClTrim, hPL,
        fun x hx => ⟨hTrimExt hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩,
        hCells_0p,
        (hChartPieces C hC).2.1,
        fun y hy => ⟨C, hC, hy⟩,
        hOpen_Ofull, (hTrap C hC).1,
        hOpen_Omid,
        Set.image_mono (fun x hx =>
          ⟨hFullExt (hMidAmbFull (hMidOpenAmb hx.1)),
           by linarith [(abs_lt.mp hx.2).1], by linarith [(abs_lt.mp hx.2).2]⟩),
        ⟨C.Ψ '' chartSlice C.S_midAmb (-δ_sep) δ_sep, cells_Pmid,
          hPart_Pmid, hOmid_Pmid, hPmid_trim, hEsc2D⟩,
        hTrimSurf, hExtSurfZero, hOff_Omid, hOff_FO,
        fun x hx => hRadSlice x ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
    · intro h0 h1
      obtain ⟨hOutF, hInF⟩ := hEndFacts h0 h1
      refine ⟨fun u₀ hu₀ h231 => ⟨(hOutF u₀ hu₀ h231).1, (hOutF u₀ hu₀ h231).2.2.1,
          (hOutF u₀ hu₀ h231).2.2.2⟩,
        fun v₀ hv₀ h153 => ?_⟩
      obtain ⟨h1', h2', _, h4', h5', h6', h7'⟩ := hInF v₀ hv₀ h153
      refine ⟨h1', h2', h4', h5', h6', fun z hz => ?_⟩
      intro hInTrim
      apply h7' z ⟨by linarith [hz.1], hz.2⟩
      refine Set.image_mono ?_ hInTrim
      have hTrimExt0 := (hChartSys.2.2.1 _ (List.getElem_mem h0)).2.2.2.2.2.2.1
      intro x hx; exact ⟨hTrimExt0 hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  · have hLenMap : (charts.map flipCollarChart).length = charts.length := List.length_map _
    refine ⟨hδ_pos, hδ_le, by simpa using hChartSys.1, hComp_Mm, hReg_Mm, ⟨cells_Mm, hPart_Mm⟩,
      hMm_Wmid, hSurf_Mm, hChartSys.2.1, fun _ => rfl, hPA_cumul_Mm, ?_,
      by rw [hLenMap]; exact hTop_surf, ?_, ?_⟩
    · intro j _ y _
      exact ⟨(hBounds_cumul j y).1, hMono_cumul j y, (hBounds_cumul (j + 1) y).2⟩
    · intro k_m
      have hk_lt : k_m.val < charts.length := by simpa using k_m.isLt
      let k : Fin charts.length := ⟨k_m.val, hk_lt⟩
      let C := charts[k.val]'hk_lt
      have hC : C ∈ charts := List.getElem_mem hk_lt
      have hGetMap : (charts.map flipCollarChart)[k_m.val]'k_m.isLt = flipCollarChart C := by
        simp [C, k]
      obtain ⟨hExt0, _, _, hMidOpenAmb, hMidAmbFull, hFullExt, hTrimExt, hCompExt, hClTrim, _,
        hPL, _, hSlices, _, _, _, _, hTrimSurf, _, hExtSurfZero, _, _, _, _, hRadSlice, _⟩ :=
        hChartSys.2.2.1 C hC
      obtain ⟨hOpen_Ofull, hOpen_Omid, _, _, hCells_0p, _, _, _⟩ := hSlices δ_sep hδ_Ioo
      obtain ⟨hOmid_Pmid, hPmid_trim, hEsc2D, hOff_Omid, hOff_FO,
        hC'_E_img, hPL_C', hC'_slice0, hC'_Ofull, hC'_Omid, hC'_Strim⟩ := hPerChartShared k
      obtain ⟨cells_Pmid, hPart_Pmid⟩ := (hChartPieces C hC).2.2.2.2.2.2
      simp only [hGetMap]
      refine ⟨hExt0, hTrimExt, hMidOpenAmb.trans hMidAmbFull, hFullExt,
        hCompExt, hClTrim, hPL_C',
        fun x hx => ⟨hTrimExt hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩,
        hCells_0p,
        by rw [hC'_slice0]; exact (hChartPieces C hC).2.2.2.1,
        by rw [hC'_slice0]; exact fun y hy => ⟨C, hC, hy⟩,
        by rw [hC'_Ofull]; exact hOpen_Ofull,
        by rw [hC'_Ofull, hC'_slice0]; exact (hTrap C hC).2,
        by rw [hC'_Omid]; exact hOpen_Omid,
        by rw [hC'_Omid, hC'_E_img]; exact Set.image_mono (fun x hx =>
          ⟨hFullExt (hMidAmbFull (hMidOpenAmb hx.1)),
           by linarith [(abs_lt.mp hx.2).1], by linarith [(abs_lt.mp hx.2).2]⟩),
        ⟨C.Ψ '' chartSlice C.S_midAmb (-δ_sep) δ_sep, cells_Pmid,
          hPart_Pmid, by rwa [hC'_Omid], by rwa [hC'_Strim],
          by rw [hC'_Omid]; exact hEsc2D⟩,
        by intro x hx; change C.Ψ (flipMidCoord x) ∈ S_surf
           rw [hFlip_zero x (hExt0 x (hTrimExt hx))]; exact hTrimSurf x hx,
        by intro x hx hSurf
           have hx_flip : flipMidCoord x ∈ chartSlice C.S_ext (-1) 1 := by
             rw [chartSlice, Set.mem_ofPred_eq, hFlip_mk02]
             exact ⟨hx.1, by dsimp [flipMidCoord, BraidClosure.mkR3]; linarith [hx.2.2],
               by dsimp [flipMidCoord, BraidClosure.mkR3]; linarith [hx.2.1]⟩
           have h0 : (flipMidCoord x) 1 = 0 := hExtSurfZero (flipMidCoord x) hx_flip hSurf
           dsimp [flipMidCoord, BraidClosure.mkR3] at h0; linarith,
        by rw [hC'_Omid]; exact hOff_Omid,
        by intro x₀ hx₀
           change Φ_hat (k.val + 1) (C.Ψ (flipMidCoord x₀)) = Φ_hat k.val (C.Ψ (flipMidCoord x₀))
           rw [hFlip_zero x₀ (hExt0 x₀ (hTrimExt hx₀.1))]
           exact hOff_FO x₀ hx₀,
        by intro x hx hr1 hr2
           have hmk_same : (flipCollarChart C).Ψ (BraidClosure.mkR3 (x 0) 0 (x 2)) =
               C.Ψ (BraidClosure.mkR3 ((flipMidCoord x) 0) 0 ((flipMidCoord x) 2)) := by
             change C.Ψ (flipMidCoord (BraidClosure.mkR3 (x 0) 0 (x 2))) = _
             rw [hFlip_mk02, hFlip_zero (BraidClosure.mkR3 (x 0) 0 (x 2)) rfl]
           rw [hmk_same] at hr1 hr2
           have hx_flip_sl : flipMidCoord x ∈ chartSlice C.S_trim (-1) 1 := by
             refine ⟨?_, by dsimp [flipMidCoord, BraidClosure.mkR3]; linarith [hx.2.2],
               by dsimp [flipMidCoord, BraidClosure.mkR3]; linarith [hx.2.1]⟩
             rw [hFlip_mk02]; exact hx.1
           exact hRadSlice (flipMidCoord x) hx_flip_sl hr1 hr2⟩
    · intro h0_m h1_m
      have h0 : 0 < charts.length := by simpa using h0_m
      have h1 : 1 < charts.length := by simpa using h1_m
      obtain ⟨hOutF, hInF⟩ := hEndFacts h0 h1
      have hGet0 : (charts.map flipCollarChart)[0]'h0_m = flipCollarChart (charts[0]'h0) := by
        simp
      have hGet1 : (charts.map flipCollarChart)[1]'h1_m = flipCollarChart (charts[1]'h1) := by
        simp
      obtain ⟨_, _, _, _, _, hC0_E_img, _, hC0_slice0, _, hC0_Omid, _⟩ := hPerChartShared ⟨0, h0⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, hC1_Omid, _⟩ := hPerChartShared ⟨1, h1⟩
      simp only [hGet0, hGet1]
      refine ⟨?_, ?_⟩
      · intro u₀ hu₀ h231
        obtain ⟨_, hFlipInv_u, hfu_Omid, hΦ1⟩ := hOutF u₀ hu₀ h231
        rw [hC0_Omid]
        exact ⟨hFlipInv_u, hfu_Omid, hΦ1⟩
      · intro v₀ hv₀ h153
        obtain ⟨hNotOut, _, hFlipInv_v, hfv_Omid, hΦ1_0, hΦ2, hAvoidOut⟩ := hInF v₀ hv₀ h153
        rw [hC0_E_img, hC1_Omid, hC0_slice0]
        refine ⟨hNotOut, hFlipInv_v, hfv_Omid, hΦ1_0, hΦ2, ?_⟩
        intro z hz hInNeg0
        have hFlip_mk : (flipCollarChart (charts[1]'h1)).Ψ (BraidClosure.mkR3 (v₀ 0) z (v₀ 2)) =
            (charts[1]'h1).Ψ (BraidClosure.mkR3 (v₀ 0) (-z) (v₀ 2)) := by
          have hArg : flipMidCoord (BraidClosure.mkR3 (v₀ 0) z (v₀ 2)) =
              BraidClosure.mkR3 (v₀ 0) (-z) (v₀ 2) := by
            ext i; fin_cases i <;> simp [flipMidCoord, BraidClosure.mkR3]
          exact congrArg (charts[1]'h1).Ψ hArg
        rw [hFlip_mk] at hInNeg0
        apply hAvoidOut (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
        refine Set.image_mono ?_ hInNeg0
        have hTrimExt0 := (hChartSys.2.2.1 _ (List.getElem_mem h0)).2.2.2.2.2.2.1
        intro x hx; exact ⟨hTrimExt0 hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩


theorem connelly_one_sided_prism_push (hTK : PAOrientedToolkitProp)
    (V_out O_sub : Set R3)
    (Φ_col f_ann : R3 → R3)
    (domTris : List AnnTri3)
    (δ_sep : ℝ)
    (M_side : Set R3)
    (charts : List AlignedCollarChart)
    (Φ_hat : ℕ → R3 → ℝ)
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (hSys : IsOneSidedPushSystem V_out O_sub Φ_col f_ann δ_sep M_side charts Φ_hat) :
    ∃ α_end : R3 → R3,
      IsPiecewiseAffineMapOn annPrismMax α_end ∧
      Set.MapsTo α_end annPrismMax M_side ∧
      Set.InjOn α_end annPrismMax ∧
      (∀ u ∈ annPrismMax, u 1 = 1 / 2 → α_end u = f_ann (BraidClosure.mkR3 (u 0) 0 (u 2))) ∧
      (∀ u ∈ annPrismMax, u 1 < 1 / 2 → α_end u ∉ f_ann '' annModelMid) ∧
      (∀ (h0 : 0 < charts.length), ∀ u ∈ annPrismMax,
        231 / 512 ≤ plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
        α_end u = (charts[0]'h0).Ψ (BraidClosure.mkR3 (u 0) (δ_sep * ((1 / 2 - u 1) / 2)) (u 2))) ∧
      (∀ (h1 : 1 < charts.length), ∀ v ∈ annPrismMax,
        plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) ≤ 153 / 512 →
        α_end v = (charts[1]'h1).Ψ (BraidClosure.mkR3 (v 0) (δ_sep * ((1 / 2 - v 1) / 2)) (v 2))) ∧
      (∀ u ∈ annPrismMax,
        19 / 64 < plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
        plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) < 29 / 64 →
        19 / 64 < plTorusDist (Φ_col (α_end u)) ∧ plTorusDist (Φ_col (α_end u)) < 29 / 64) :=
by
  classical
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ} {X : Set R3},
      ContinuousOn f₀ X → ContinuousOn f₁ X → ContinuousOn f₂ X →
      ContinuousOn (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) X := by
    intro f₀ f₁ f₂ X h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    fin_cases i <;> simpa [BraidClosure.mkR3]

  have hInner_mkR3 : ∀ (a b c : ℝ) (y : R3),
      inner ℝ (BraidClosure.mkR3 a b c) y = a * y 0 + b * y 1 + c * y 2 := by
    intro a b c y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hR3_decomp : ∀ x : R3, x = (x 0) • e₀ + (x 1) • e₁ + (x 2) • e₂ := by
    intro x
    ext j
    fin_cases j <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]

  have hAff_decomp : ∀ (A : R3 →ᵃ[ℝ] R3) (x : R3), A x = A.linear x + A 0 := by
    intro A x
    simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : R3) x

  have hAff_coord0 : ∀ (A : R3 →ᵃ[ℝ] R3),
      ∃ (w : R3) (d : ℝ), ∀ x : R3, A x 0 = inner ℝ w x + d := by
    intro A
    refine ⟨BraidClosure.mkR3 (A.linear e₀ 0) (A.linear e₁ 0) (A.linear e₂ 0), A 0 0, fun x => ?_⟩
    have hLin : A.linear x = (x 0) • A.linear e₀ + (x 1) • A.linear e₁ + (x 2) • A.linear e₂ := by
      conv_lhs => rw [hR3_decomp x]
      simp only [map_add, map_smul]
    rw [hAff_decomp A x, hLin]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hInner_mkR3]
    ring

  let proj02 : R3 →ᵃ[ℝ] R3 := {
    toFun := fun u => BraidClosure.mkR3 (u 0) 0 (u 2)
    linear := {
      toFun := fun u => BraidClosure.mkR3 (u 0) 0 (u 2)
      map_add' := fun u v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      map_smul' := fun r u => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] }
    map_vadd' := fun p v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  }
  have hCont_proj02 : Continuous proj02 := proj02.continuous_of_finiteDimensional

  let piSigma : R3 → R3 := fun u => f_ann (BraidClosure.mkR3 (u 0) 0 (u 2))
  let IsPA1 : Set R3 → (R3 → ℝ) → Prop :=
    fun X f => IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f x) 0 0)

  
  
  
  have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hUnionClosed : ∀ L : List PolyCell3, IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by ext x; simp
      rw [hEq]; exact isClosed_empty
    | cons H Hs ih =>
      have hEq : {x : R3 | ∃ H' ∈ (H :: Hs), x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by ext x; simp
      rw [hEq]; exact (hCellClosed H).union ih

  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab q hq
    dsimp only [polyCellSet] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ q.1 x + b * inner ℝ q.1 y
        ≤ a * q.2 + b * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx q hq) ha)
            (mul_le_mul_of_nonneg_left (hy q hq) hb)
      _ = (a + b) * q.2 := by ring
      _ = q.2 := by rw [hab, one_mul]

  have hCellAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂; ext x
    simp only [polyCellSet, List.mem_append, Set.mem_setOf_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩

  have hEmptyCellsUnion : ∀ L : List PolyCell3,
      (∀ H ∈ L, interior (polyCellSet H) = ∅) →
      interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by ext x; simp
      rw [hEq, interior_empty]
    | cons H Hs ih =>
      intro hEmp
      have hH0 := hEmp H List.mem_cons_self
      have hHs0 := ih (fun H' hH' => hEmp H' (List.mem_cons_of_mem _ hH'))
      have hEq : {x : R3 | ∃ H' ∈ (H :: Hs), x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by ext x; simp
      rw [hEq]
      let U := interior (polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'})
      have hSubH : U ⊆ polyCellSet H := by
        intro z hz
        by_contra hz_not
        have hSubHs : U \ polyCellSet H ⊆ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by
          intro w ⟨hwU, hw_not⟩
          rcases interior_subset hwU with hwH | hwHs
          · exact absurd hwH hw_not
          · exact hwHs
        have hz_Hs : z ∈ interior {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} :=
          interior_maximal hSubHs (isOpen_interior.sdiff (hCellClosed H)) ⟨hz, hz_not⟩
        rw [hHs0] at hz_Hs; exact hz_Hs
      exact Set.Subset.antisymm (hH0 ▸ interior_maximal hSubH isOpen_interior) (Set.empty_subset _)

  have hCellRegClosed : ∀ {H : PolyCell3},
      (interior (polyCellSet H)).Nonempty →
      polyCellSet H ⊆ closure (interior (polyCellSet H)) := by
    intro H hne
    rw [(hCellConvex H).closure_interior_eq_closure_of_nonempty_interior hne,
        (hCellClosed H).closure_eq]

  have hPartClosedAndReg : ∀ {X : Set R3} {cells : List PolyCell3},
      IsPolyCellPartition X cells → IsClosed X ∧ closure (interior X) = X := by
    intro X cells hPart
    have hCl : IsClosed X := hPart.2.2 ▸ hUnionClosed cells
    refine ⟨hCl, Set.Subset.antisymm (closure_minimal interior_subset hCl) ?_⟩
    intro x hx
    have hx' : x ∈ {y : R3 | ∃ H ∈ cells, y ∈ polyCellSet H} := hPart.2.2 ▸ hx
    rcases hx' with ⟨H, hH, hxH⟩
    have hSubX : polyCellSet H ⊆ X := fun y hy => hPart.2.2 ▸ ⟨H, hH, hy⟩
    exact closure_mono (interior_mono hSubX) (hCellRegClosed (hPart.1 H hH) hxH)

  let keepCellPred : PolyCell3 → Bool := fun H => decide (interior (polyCellSet H)).Nonempty

  have hFilterNonemptyEq : ∀ {S : Set R3} (L : List PolyCell3),
      S ⊆ closure (interior S) →
      S = {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} →
      S = {x : R3 | ∃ H ∈ L.filter keepCellPred, x ∈ polyCellSet H} := by
    intro S L hReg hSEq
    let L_pos := L.filter keepCellPred
    let L_zero := L.filter (fun H => !keepCellPred H)
    let U_pos : Set R3 := {x : R3 | ∃ H ∈ L_pos, x ∈ polyCellSet H}
    let U_zero : Set R3 := {x : R3 | ∃ H ∈ L_zero, x ∈ polyCellSet H}
    have hClosedPos : IsClosed U_pos := hUnionClosed L_pos
    have hZeroInt : interior U_zero = ∅ := by
      refine hEmptyCellsUnion L_zero fun H hH => ?_
      have hNot : ¬ (interior (polyCellSet H)).Nonempty := by
        simpa [L_zero, keepCellPred] using (List.mem_filter.mp hH).2
      exact Set.not_nonempty_iff_eq_empty.mp hNot
    have hPosSubS : U_pos ⊆ S := by
      rintro x ⟨H, hH, hxH⟩; rw [hSEq]; exact ⟨H, List.mem_of_mem_filter hH, hxH⟩
    have hIntSubPos : interior S ⊆ U_pos := by
      intro z hz; by_contra hz_not
      have hG_sub : interior S \ U_pos ⊆ U_zero := by
        intro u ⟨hu_int, hu_not⟩
        have huS : u ∈ {y : R3 | ∃ H ∈ L, y ∈ polyCellSet H} := hSEq ▸ interior_subset hu_int
        rcases huS with ⟨H, hH, huH⟩
        by_cases hne : (interior (polyCellSet H)).Nonempty
        · exact False.elim (hu_not ⟨H, List.mem_filter.mpr ⟨hH, decide_eq_true hne⟩, huH⟩)
        · exact ⟨H, List.mem_filter.mpr ⟨hH, by simp [keepCellPred, hne]⟩, huH⟩
      have hz_zero : z ∈ interior U_zero :=
        interior_maximal hG_sub (isOpen_interior.sdiff hClosedPos) ⟨hz, hz_not⟩
      rw [hZeroInt] at hz_zero; exact hz_zero
    exact Set.Subset.antisymm (hReg.trans (closure_minimal hIntSubPos hClosedPos)) hPosSubS

  have hPairwiseToFin : ∀ {L : List PolyCell3},
      L.Pairwise (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
      ∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
    intro L hPW i j hij
    have hGet := List.pairwise_iff_getElem.mp hPW
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hGet i.val j.val i.isLt j.isLt hlt
    · exact (hGet j.val i.val j.isLt i.isLt hgt).symm

  have hSepDisj : ∀ (n : R3) (c : ℝ) (S₁ S₂ : Set R3),
      n ≠ 0 →
      (∀ x ∈ S₁, inner ℝ n x ≤ c) →
      (∀ x ∈ S₂, c ≤ inner ℝ n x) →
      Disjoint (interior S₁) (interior S₂) := by
    intro n c S₁ S₂ hn hS₁ hS₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
    obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₂
    have hnorm : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hnorm_ne : ‖n‖ ≠ 0 := ne_of_gt hnorm
    let ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    let t : ℝ := ε / (2 * ‖n‖)
    have ht : 0 < t := div_pos hε (by linarith)
    have htn : t * ‖n‖ = ε / 2 := by dsimp only [t]; field_simp [hnorm_ne]
    have hIn₁ : x + t • n ∈ Metric.ball x ε₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht), htn]
      linarith [min_le_left ε₁ ε₂]
    have hIn₂ : x - t • n ∈ Metric.ball x ε₂ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht), htn]
      linarith [min_le_right ε₁ ε₂]
    have h1 : inner ℝ n (x + t • n) ≤ c := hS₁ _ (interior_subset (hB₁ hIn₁))
    have h2 : c ≤ inner ℝ n (x - t • n) := hS₂ _ (interior_subset (hB₂ hIn₂))
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h2
    have hpos : 0 < t * ‖n‖ ^ 2 := mul_pos ht (sq_pos_of_pos hnorm)
    linarith

  have hProdPW : ∀ {α β : Type} (L₁ : List α) (L₂ : List β),
      L₁.Nodup → L₂.Nodup →
      (L₁.flatMap (fun a => L₂.map (fun b => (a, b)))).Pairwise (· ≠ ·) := by
    intro α β L₁ L₂ hN₁ hN₂
    induction L₁ with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      rcases List.nodup_cons.mp hN₁ with ⟨ha_nmem, has_nodup⟩
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨(List.nodup_iff_pairwise_ne.mp hN₂).map _
        (fun _ _ hne hEq => hne (Prod.mk.inj hEq).2), ih has_nodup, ?_⟩
      intro x hx y hy hEq
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨a', ha', hy_map⟩
      rcases List.mem_map.mp hy_map with ⟨_, _, rfl⟩
      exact ha_nmem ((Prod.mk.inj hEq).1 ▸ ha')

  have hRefine2 : ∀ {X : Set R3} {cells₁ cells₂ : List PolyCell3},
      IsPolyCellPartition X cells₁ → IsPolyCellPartition X cells₂ →
      ∃ cells₁₂ : List PolyCell3,
        IsPolyCellPartition X cells₁₂ ∧
        ∀ H ∈ cells₁₂,
          (∃ H₁ ∈ cells₁, polyCellSet H ⊆ polyCellSet H₁) ∧
          (∃ H₂ ∈ cells₂, polyCellSet H ⊆ polyCellSet H₂) := by
    intro X cells₁ cells₂ hP₁ hP₂
    let pairs := (List.finRange cells₁.length).flatMap (fun i =>
      (List.finRange cells₂.length).map (fun j => (i, j)))
    let rawCell : Fin cells₁.length × Fin cells₂.length → PolyCell3 :=
      fun p => cells₁[p.1] ++ cells₂[p.2]
    let rawCells := pairs.map rawCell
    have hRawPW : rawCells.Pairwise
        (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) := by
      refine (hProdPW _ _ (List.nodup_finRange _) (List.nodup_finRange _)).map rawCell ?_
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
      dsimp only [rawCell]; rw [hCellAppend, hCellAppend]
      by_cases hi : i₁ = i₂
      · subst hi
        exact (hP₂.2.1 j₁ j₂ (fun h => hne (congrArg _ h))).mono
          (interior_mono Set.inter_subset_right) (interior_mono Set.inter_subset_right)
      · exact (hP₁.2.1 i₁ i₂ hi).mono
          (interior_mono Set.inter_subset_left) (interior_mono Set.inter_subset_left)
    have hUnfilt : X = {x : R3 | ∃ H ∈ rawCells, x ∈ polyCellSet H} := by
      ext x; constructor
      · intro hx
        have hx1_set : x ∈ {y : R3 | ∃ H ∈ cells₁, y ∈ polyCellSet H} := hP₁.2.2 ▸ hx
        rcases hx1_set with ⟨H₁, hH₁, hx₁⟩
        obtain ⟨i_v, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hH₁
        have hx2_set : x ∈ {y : R3 | ∃ H ∈ cells₂, y ∈ polyCellSet H} := hP₂.2.2 ▸ hx
        rcases hx2_set with ⟨H₂, hH₂, hx₂⟩
        obtain ⟨j_v, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hH₂
        have hmem : (⟨i_v, hi_lt⟩, ⟨j_v, hj_lt⟩) ∈ pairs := by
          simp [pairs]
        exact ⟨rawCell (⟨i_v, hi_lt⟩, ⟨j_v, hj_lt⟩), List.mem_map_of_mem hmem,
          (hCellAppend _ _).symm ▸ ⟨hx₁, hx₂⟩⟩
      · rintro ⟨H, hH, hxH⟩
        rcases List.mem_map.mp hH with ⟨⟨i, j⟩, _, rfl⟩
        dsimp only [rawCell] at hxH; rw [hCellAppend] at hxH
        rw [hP₁.2.2]; exact ⟨cells₁[i], List.getElem_mem _, hxH.1⟩
    let cells₁₂ := rawCells.filter keepCellPred
    refine ⟨cells₁₂, ⟨?_, hPairwiseToFin (hRawPW.filter keepCellPred),
      hFilterNonemptyEq rawCells (le_of_eq (hPartClosedAndReg hP₁).2.symm) hUnfilt⟩, ?_⟩
    · intro H hH; exact of_decide_eq_true (List.mem_filter.mp hH).2
    · intro H hH
      rcases List.mem_map.mp (List.mem_filter.mp hH).1 with ⟨⟨i, j⟩, _, rfl⟩
      dsimp only [rawCell]; rw [hCellAppend]
      exact ⟨⟨cells₁[i], List.getElem_mem _, Set.inter_subset_left⟩,
             ⟨cells₂[j], List.getElem_mem _, Set.inter_subset_right⟩⟩

  have hPA_id : ∀ {X : Set R3} {cells_X : List PolyCell3},
      IsPolyCellPartition X cells_X → IsPiecewiseAffineMapOn X (fun x => x) :=
    fun hPart => ⟨continuousOn_id, _, hPart, fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩

  have hPA_restrict : ∀ {X Y : Set R3} {cells_X : List PolyCell3} {F : R3 → R3},
      IsPolyCellPartition X cells_X → X ⊆ Y → IsPiecewiseAffineMapOn Y F →
      IsPiecewiseAffineMapOn X F :=
    fun hPart hSub hPA => hTK.1 _ _ (fun x => x) _ (hPA_id hPart) hSub hPA

  have hPA1_to_cont : ∀ {X : Set R3} {f : R3 → ℝ}, IsPA1 X f → ContinuousOn f X := by
    intro X f hPA
    refine ((hCont_coord 0).comp_continuousOn hPA.1).congr fun x _ => ?_
    simp [BraidClosure.mkR3]

  have hPA_coord : ∀ {X : Set R3} {F : R3 → R3},
      IsPiecewiseAffineMapOn X F → ∀ i : Fin 3, IsPA1 X (fun x => F x i) := by
    intro X F ⟨hContF, cells, hPart, hAff⟩ i
    let P_i : R3 →ₗ[ℝ] R3 := {
      toFun := fun v => BraidClosure.mkR3 (v i) 0 0
      map_add' := fun u v => by ext j; fin_cases j <;> simp [BraidClosure.mkR3]
      map_smul' := fun r v => by ext j; fin_cases j <;> simp [BraidClosure.mkR3] }
    refine ⟨hCont_mkR3 ((hCont_coord i).comp_continuousOn hContF) continuousOn_const
      continuousOn_const, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hEqA⟩ := hAff H hH
    exact ⟨P_i.toAffineMap.comp A, fun x hx => by
      change BraidClosure.mkR3 (F x i) 0 0 = P_i (A x)
      rw [hEqA hx]; rfl⟩

  have hPA1_aff : ∀ {X : Set R3} {cells_X : List PolyCell3},
      IsPolyCellPartition X cells_X → ∀ (w : R3) (c : ℝ),
      IsPA1 X (fun x => inner ℝ w x + c) := by
    intro X cells_X hPart w c
    let L : R3 →ₗ[ℝ] R3 := {
      toFun := fun x => BraidClosure.mkR3 (inner ℝ w x) 0 0
      map_add' := fun x y => by ext j; fin_cases j <;> simp [BraidClosure.mkR3, inner_add_right]
      map_smul' := fun r x => by ext j; fin_cases j <;> simp [BraidClosure.mkR3, inner_smul_right] }
    let A : R3 →ᵃ[ℝ] R3 := L.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 c 0 0)
    refine ⟨A.continuous_of_finiteDimensional.continuousOn.congr (fun x _ => ?_),
      cells_X, hPart, fun H _ => ⟨A, fun x _ => ?_⟩⟩ <;>
    · ext j; fin_cases j <;> simp [A, L, BraidClosure.mkR3]

  have hPA1_const : ∀ {X : Set R3} {cells_X : List PolyCell3},
      IsPolyCellPartition X cells_X → ∀ c : ℝ, IsPA1 X (fun _ => c) := by
    intro X cells_X hPart c
    have h := hPA1_aff hPart 0 c
    simpa only [inner_zero_left, zero_add] using h

  have hPA1_coord : ∀ {X : Set R3} {cells_X : List PolyCell3},
      IsPolyCellPartition X cells_X → ∀ i : Fin 3, IsPA1 X (fun x => x i) :=
    fun hPart i => hPA_coord (hPA_id hPart) i

  have hPA1_smul : ∀ {X : Set R3} {f : R3 → ℝ} (a : ℝ),
      IsPA1 X f → IsPA1 X (fun x => a * f x) := by
    intro X f a ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont_mkR3 (continuousOn_const.mul (hPA1_to_cont ⟨hCont, cells, hPart, hAff⟩))
      continuousOn_const continuousOn_const, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hEq⟩ := hAff H hH
    let S_a : R3 →ₗ[ℝ] R3 := {
      toFun := fun v => BraidClosure.mkR3 (a * v 0) 0 0
      map_add' := fun u v => by ext j; fin_cases j <;> (simp [BraidClosure.mkR3]; try ring)
      map_smul' := fun r v => by ext j; fin_cases j <;> (simp [BraidClosure.mkR3]; try ring) }
    refine ⟨S_a.toAffineMap.comp A, fun x hx => ?_⟩
    have hx0 : f x = A x 0 := by
      have := congrArg (fun v : R3 => v 0) (hEq hx)
      simpa [BraidClosure.mkR3] using this
    change BraidClosure.mkR3 (a * f x) 0 0 = BraidClosure.mkR3 (a * (A x 0)) 0 0
    rw [hx0]

  have hPA1_add : ∀ {X : Set R3} {f g : R3 → ℝ},
      IsPA1 X f → IsPA1 X g → IsPA1 X (fun x => f x + g x) := by
    intro X f g hf hg
    have hcf := hPA1_to_cont hf; have hcg := hPA1_to_cont hg
    obtain ⟨_, cells_f, hPf, hAf⟩ := hf
    obtain ⟨_, cells_g, hPg, hAg⟩ := hg
    obtain ⟨cells₁₂, hP₁₂, hSub⟩ := hRefine2 hPf hPg
    refine ⟨hCont_mkR3 (hcf.add hcg) continuousOn_const continuousOn_const,
      cells₁₂, hP₁₂, fun H hH => ?_⟩
    obtain ⟨⟨H₁, hH₁, hS₁⟩, ⟨H₂, hH₂, hS₂⟩⟩ := hSub H hH
    obtain ⟨A₁, hEq₁⟩ := hAf H₁ hH₁
    obtain ⟨A₂, hEq₂⟩ := hAg H₂ hH₂
    let P₀ : R3 →ₗ[ℝ] R3 := {
      toFun := fun v => BraidClosure.mkR3 (v 0) 0 0
      map_add' := fun u v => by ext j; fin_cases j <;> simp [BraidClosure.mkR3]
      map_smul' := fun r v => by ext j; fin_cases j <;> simp [BraidClosure.mkR3] }
    refine ⟨P₀.toAffineMap.comp A₁ + P₀.toAffineMap.comp A₂, fun x hx => ?_⟩
    have hx1 : f x = A₁ x 0 := by
      simpa [BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) (hEq₁ (hS₁ hx))
    have hx2 : g x = A₂ x 0 := by
      simpa [BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) (hEq₂ (hS₂ hx))
    ext j; fin_cases j <;> simp [P₀, BraidClosure.mkR3, hx1, hx2]

  have hPA1_neg : ∀ {X : Set R3} {f : R3 → ℝ},
      IsPA1 X f → IsPA1 X (fun x => -f x) := by
    intro X f hf
    have h := hPA1_smul (-1) hf
    simpa only [neg_one_mul] using h

  have hPA1_sub : ∀ {X : Set R3} {f g : R3 → ℝ},
      IsPA1 X f → IsPA1 X g → IsPA1 X (fun x => f x - g x) := by
    intro X f g hf hg
    have h := hPA1_add hf (hPA1_smul (-1) hg)
    simpa only [sub_eq_add_neg, neg_one_mul] using h

  have hPA1_max : ∀ {X : Set R3} {f g : R3 → ℝ},
      IsPA1 X f → IsPA1 X g → IsPA1 X (fun x => max (f x) (g x)) := by
    intro X f g hf hg
    have hcf := hPA1_to_cont hf; have hcg := hPA1_to_cont hg
    obtain ⟨_, cells_f, hPf, hAf⟩ := hf
    obtain ⟨_, cells_g, hPg, hAg⟩ := hg
    obtain ⟨cells₁₂, hP₁₂, hSub⟩ := hRefine2 hPf hPg
    let P₀ : R3 →ₗ[ℝ] R3 := {
      toFun := fun v => BraidClosure.mkR3 (v 0) 0 0
      map_add' := fun u v => by ext j; fin_cases j <;> simp [BraidClosure.mkR3]
      map_smul' := fun r v => by ext j; fin_cases j <;> simp [BraidClosure.mkR3] }
    have hCellData : ∀ i : Fin cells₁₂.length,
        ∃ (A₁ A₂ : R3 →ᵃ[ℝ] R3) (w₁ w₂ : R3) (d₁ d₂ : ℝ),
          (∀ x ∈ polyCellSet cells₁₂[i],
            f x = A₁ x 0 ∧ g x = A₂ x 0 ∧
            A₁ x 0 = inner ℝ w₁ x + d₁ ∧ A₂ x 0 = inner ℝ w₂ x + d₂) := by
      intro i
      obtain ⟨⟨H₁, hH₁, hS₁⟩, ⟨H₂, hH₂, hS₂⟩⟩ := hSub cells₁₂[i] (List.getElem_mem _)
      obtain ⟨A₁, hEq₁⟩ := hAf H₁ hH₁
      obtain ⟨A₂, hEq₂⟩ := hAg H₂ hH₂
      obtain ⟨w₁, d₁, hw₁⟩ := hAff_coord0 A₁
      obtain ⟨w₂, d₂, hw₂⟩ := hAff_coord0 A₂
      refine ⟨A₁, A₂, w₁, w₂, d₁, d₂, fun x hx => ⟨?_, ?_, hw₁ x, hw₂ x⟩⟩
      · simpa [BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) (hEq₁ (hS₁ hx))
      · simpa [BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) (hEq₂ (hS₂ hx))
    let A₁_of : Fin cells₁₂.length → (R3 →ᵃ[ℝ] R3) := fun i => Classical.choose (hCellData i)
    let A₂_of : Fin cells₁₂.length → (R3 →ᵃ[ℝ] R3) := fun i =>
      Classical.choose (Classical.choose_spec (hCellData i))
    let w₁_of : Fin cells₁₂.length → R3 := fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hCellData i)))
    let w₂_of : Fin cells₁₂.length → R3 := fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hCellData i))))
    let d₁_of : Fin cells₁₂.length → ℝ := fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hCellData i)))))
    let d₂_of : Fin cells₁₂.length → ℝ := fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hCellData i))))))
    have hCellSpec : ∀ (i : Fin cells₁₂.length) (x : R3), x ∈ polyCellSet cells₁₂[i] →
        f x = A₁_of i x 0 ∧ g x = A₂_of i x 0 ∧
        A₁_of i x 0 = inner ℝ (w₁_of i) x + d₁_of i ∧
        A₂_of i x 0 = inner ℝ (w₂_of i) x + d₂_of i := fun i =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hCellData i))))))
    let splitAt : Fin cells₁₂.length → List PolyCell3 := fun i =>
      let w := w₁_of i - w₂_of i
      let c := d₂_of i - d₁_of i
      if w = 0 then [cells₁₂[i]]
      else [(w, c) :: cells₁₂[i], (-w, -c) :: cells₁₂[i]]
    have hSplitSub : ∀ (i : Fin cells₁₂.length) (Q : PolyCell3),
        Q ∈ splitAt i → polyCellSet Q ⊆ polyCellSet cells₁₂[i] := by
      intro i Q hQ
      dsimp only [splitAt] at hQ
      split_ifs at hQ with hw0
      · rcases List.mem_singleton.mp hQ with rfl; exact Set.Subset.rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl <;> exact fun x hx p hp => hx p (List.mem_cons_of_mem _ hp)
    have hSplitPW : ∀ i : Fin cells₁₂.length,
        (splitAt i).Pairwise
          (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) := by
      intro i
      dsimp only [splitAt]
      split_ifs with hw0
      · simp
      · simp only [List.pairwise_cons, List.mem_singleton, List.Pairwise.nil, and_true, forall_eq]
        refine ⟨?_, fun _ h => nomatch h⟩
        apply hSepDisj (w₁_of i - w₂_of i) (d₂_of i - d₁_of i) _ _ hw0
        · intro x hx
          exact hx _ List.mem_cons_self
        · intro x hx
          have hneg := hx _ List.mem_cons_self
          dsimp only at hneg
          rw [inner_neg_left] at hneg; linarith
    let rawMax := (List.finRange cells₁₂.length).flatMap splitAt
    have hRawPW : rawMax.Pairwise
        (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) := by
      have hInd : ∀ L : List (Fin cells₁₂.length), L.Nodup →
          (L.flatMap splitAt).Pairwise
            (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) := by
        intro L hNL
        induction L with
        | nil => exact List.Pairwise.nil
        | cons i is ih =>
          rcases List.nodup_cons.mp hNL with ⟨hi_nmem, his_nod⟩
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨hSplitPW i, ih his_nod, fun Q₁ hQ₁ Q₂ hQ₂ => ?_⟩
          rcases List.mem_flatMap.mp hQ₂ with ⟨j, hj_is, hQ₂j⟩
          have hij : i ≠ j := fun h => hi_nmem (h ▸ hj_is)
          exact (hP₁₂.2.1 i j hij).mono
            (interior_mono (hSplitSub i Q₁ hQ₁)) (interior_mono (hSplitSub j Q₂ hQ₂j))
      exact hInd _ (List.nodup_finRange _)
    have hRawCov : X = {x : R3 | ∃ Q ∈ rawMax, x ∈ polyCellSet Q} := by
      ext x; constructor
      · intro hx
        have hx_set : x ∈ {y : R3 | ∃ H ∈ cells₁₂, y ∈ polyCellSet H} := hP₁₂.2.2 ▸ hx
        rcases hx_set with ⟨H, hH, hxH⟩
        obtain ⟨i_v, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hH
        let i : Fin cells₁₂.length := ⟨i_v, hi_lt⟩
        have hi_mem : i ∈ List.finRange cells₁₂.length := List.mem_finRange i
        dsimp only [rawMax]
        by_cases hw0 : w₁_of i - w₂_of i = 0
        · refine ⟨cells₁₂[i], List.mem_flatMap.mpr ⟨i, hi_mem, ?_⟩, hxH⟩
          dsimp only [splitAt]; rw [ite_cond_eq_true _ _ (eq_true hw0)]; simp
        · rcases le_total (inner ℝ (w₁_of i - w₂_of i) x) (d₂_of i - d₁_of i) with hle | hge
          · refine ⟨(w₁_of i - w₂_of i, d₂_of i - d₁_of i) :: cells₁₂[i],
              List.mem_flatMap.mpr ⟨i, hi_mem, ?_⟩, ?_⟩
            · dsimp only [splitAt]; rw [ite_cond_eq_false _ _ (eq_false hw0)]; simp
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'; exact hle; exact hxH p hp'
          · refine ⟨(-(w₁_of i - w₂_of i), -(d₂_of i - d₁_of i)) :: cells₁₂[i],
              List.mem_flatMap.mpr ⟨i, hi_mem, ?_⟩, ?_⟩
            · dsimp only [splitAt]; rw [ite_cond_eq_false _ _ (eq_false hw0)]; simp
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · rw [inner_neg_left]; linarith
              · exact hxH p hp'
      · rintro ⟨Q, hQ, hxQ⟩
        rcases List.mem_flatMap.mp hQ with ⟨i, _, hQi⟩
        rw [hP₁₂.2.2]
        exact ⟨cells₁₂[i], List.getElem_mem _, hSplitSub i Q hQi hxQ⟩
    let cells_max := rawMax.filter keepCellPred
    refine ⟨hCont_mkR3 (hcf.sup hcg) continuousOn_const continuousOn_const, cells_max,
      ⟨fun Q hQ => of_decide_eq_true (List.mem_filter.mp hQ).2,
       hPairwiseToFin (hRawPW.filter keepCellPred),
       hFilterNonemptyEq rawMax (le_of_eq (hPartClosedAndReg hP₁₂).2.symm) hRawCov⟩, ?_⟩
    intro Q hQ
    rcases List.mem_flatMap.mp (List.mem_filter.mp hQ).1 with ⟨i, _, hQi⟩
    dsimp only [splitAt] at hQi
    split_ifs at hQi with hw0
    · rcases List.mem_singleton.mp hQi with rfl
      rcases le_total (d₁_of i) (d₂_of i) with hd | hd
      · refine ⟨P₀.toAffineMap.comp (A₂_of i), fun x hx => ?_⟩
        obtain ⟨hf_x, hg_x, hA₁_x, hA₂_x⟩ := hCellSpec i x hx
        have hfg : f x ≤ g x := by
          have hw_eq : inner ℝ (w₁_of i) x - inner ℝ (w₂_of i) x = 0 := by
            rw [← inner_sub_left, hw0, inner_zero_left]
          linarith
        change BraidClosure.mkR3 (max (f x) (g x)) 0 0 = BraidClosure.mkR3 (A₂_of i x 0) 0 0
        rw [max_eq_right hfg, hg_x]
      · refine ⟨P₀.toAffineMap.comp (A₁_of i), fun x hx => ?_⟩
        obtain ⟨hf_x, hg_x, hA₁_x, hA₂_x⟩ := hCellSpec i x hx
        have hgf : g x ≤ f x := by
          have hw_eq : inner ℝ (w₁_of i) x - inner ℝ (w₂_of i) x = 0 := by
            rw [← inner_sub_left, hw0, inner_zero_left]
          linarith
        change BraidClosure.mkR3 (max (f x) (g x)) 0 0 = BraidClosure.mkR3 (A₁_of i x 0) 0 0
        rw [max_eq_left hgf, hf_x]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQi
      rcases hQi with rfl | rfl
      · refine ⟨P₀.toAffineMap.comp (A₂_of i), fun x hx => ?_⟩
        have hx_base : x ∈ polyCellSet cells₁₂[i] := fun p hp => hx p (List.mem_cons_of_mem _ hp)
        have hle : inner ℝ (w₁_of i - w₂_of i) x ≤ d₂_of i - d₁_of i := hx _ List.mem_cons_self
        rw [inner_sub_left] at hle
        obtain ⟨hf_x, hg_x, hA₁_x, hA₂_x⟩ := hCellSpec i x hx_base
        have hfg : f x ≤ g x := by linarith
        change BraidClosure.mkR3 (max (f x) (g x)) 0 0 = BraidClosure.mkR3 (A₂_of i x 0) 0 0
        rw [max_eq_right hfg, hg_x]
      · refine ⟨P₀.toAffineMap.comp (A₁_of i), fun x hx => ?_⟩
        have hx_base : x ∈ polyCellSet cells₁₂[i] := fun p hp => hx p (List.mem_cons_of_mem _ hp)
        have hle : inner ℝ (-(w₁_of i - w₂_of i)) x ≤ -(d₂_of i - d₁_of i) := hx _ List.mem_cons_self
        rw [inner_neg_left, inner_sub_left] at hle
        obtain ⟨hf_x, hg_x, hA₁_x, hA₂_x⟩ := hCellSpec i x hx_base
        have hgf : g x ≤ f x := by linarith
        change BraidClosure.mkR3 (max (f x) (g x)) 0 0 = BraidClosure.mkR3 (A₁_of i x 0) 0 0
        rw [max_eq_left hgf, hf_x]

  have hPA1_min : ∀ {X : Set R3} {f g : R3 → ℝ},
      IsPA1 X f → IsPA1 X g → IsPA1 X (fun x => min (f x) (g x)) := by
    intro X f g hf hg
    have h := hPA1_smul (-1) (hPA1_max (hPA1_smul (-1) hf) (hPA1_smul (-1) hg))
    have hEq : (fun x : R3 => (-1 : ℝ) * max ((-1 : ℝ) * f x) ((-1 : ℝ) * g x)) =
        fun x => min (f x) (g x) := by
      funext x
      rcases le_total (f x) (g x) with hle | hle
      · rw [max_eq_left (by linarith), min_eq_left hle]; ring
      · rw [max_eq_right (by linarith), min_eq_right hle]; ring
    rwa [hEq] at h

  have hPA1_abs : ∀ {X : Set R3} {f : R3 → ℝ},
      IsPA1 X f → IsPA1 X (fun x => |f x|) := by
    intro X f hf
    have h := hPA1_max hf (hPA1_smul (-1) hf)
    have hEq : (fun x : R3 => max (f x) ((-1 : ℝ) * f x)) = fun x => |f x| := by
      funext x; simp [abs_eq_max_neg]
    rwa [hEq] at h

  have hPA_mkR3 : ∀ {X : Set R3} {f₀ f₁ f₂ : R3 → ℝ},
      IsPA1 X f₀ → IsPA1 X f₁ → IsPA1 X f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro X f₀ f₁ f₂ h0 h1 h2
    have hc0 := hPA1_to_cont h0; have hc1 := hPA1_to_cont h1; have hc2 := hPA1_to_cont h2
    obtain ⟨_, cells0, hP0, hA0⟩ := h0
    obtain ⟨_, cells1, hP1, hA1⟩ := h1
    obtain ⟨_, cells2, hP2, hA2⟩ := h2
    obtain ⟨cells01, hP01, hSub01⟩ := hRefine2 hP0 hP1
    obtain ⟨cells012, hP012, hSub012⟩ := hRefine2 hP01 hP2
    refine ⟨hCont_mkR3 hc0 hc1 hc2, cells012, hP012, fun H hH => ?_⟩
    obtain ⟨⟨H01, hH01, hS01⟩, ⟨H2, hH2, hS2⟩⟩ := hSub012 H hH
    obtain ⟨⟨H0, hH0, hS0⟩, ⟨H1, hH1, hS1⟩⟩ := hSub01 H01 hH01
    obtain ⟨A₀, hEq₀⟩ := hA0 H0 hH0
    obtain ⟨A₁, hEq₁⟩ := hA1 H1 hH1
    obtain ⟨A₂, hEq₂⟩ := hA2 H2 hH2
    let L : R3 →ₗ[ℝ] R3 := {
      toFun := fun v => BraidClosure.mkR3 (A₀.linear v 0) (A₁.linear v 0) (A₂.linear v 0)
      map_add' := fun u v => by ext j; fin_cases j <;> simp [BraidClosure.mkR3]
      map_smul' := fun r v => by ext j; fin_cases j <;> simp [BraidClosure.mkR3] }
    let A : R3 →ᵃ[ℝ] R3 := L.toAffineMap +
      AffineMap.const ℝ R3 (BraidClosure.mkR3 (A₀ 0 0) (A₁ 0 0) (A₂ 0 0))
    refine ⟨A, fun x hx => ?_⟩
    have hx0 : f₀ x = A₀.linear x 0 + A₀ 0 0 := by
      have := congrArg (fun v : R3 => v 0) (hEq₀ (hS0 (hS01 hx)))
      rw [hAff_decomp A₀ x] at this
      simpa [BraidClosure.mkR3] using this
    have hx1 : f₁ x = A₁.linear x 0 + A₁ 0 0 := by
      have := congrArg (fun v : R3 => v 0) (hEq₁ (hS1 (hS01 hx)))
      rw [hAff_decomp A₁ x] at this
      simpa [BraidClosure.mkR3] using this
    have hx2 : f₂ x = A₂.linear x 0 + A₂ 0 0 := by
      have := congrArg (fun v : R3 => v 0) (hEq₂ (hS2 hx))
      rw [hAff_decomp A₂ x] at this
      simpa [BraidClosure.mkR3] using this
    ext j; fin_cases j <;> simp [A, L, BraidClosure.mkR3, hx0, hx1, hx2]

  have hPA1_comp : ∀ {X Y : Set R3} {F : R3 → R3} {g : R3 → ℝ},
      IsPiecewiseAffineMapOn X F → Set.MapsTo F X Y → IsPA1 Y g → IsPA1 X (fun x => g (F x)) :=
    fun hF hM hg => hTK.1 _ _ _ _ hF hM hg

  have hPA1_gTildeInv : ∀ {X : Set R3} {f c₁ c₂ : R3 → ℝ},
      IsPA1 X f → IsPA1 X c₁ → IsPA1 X c₂ →
      IsPA1 X (fun x => gTildeInv (f x) (c₁ x) (c₂ x)) := by
    intro X f c₁ c₂ hf hc₁ hc₂
    have h1 := hPA1_add (hPA1_sub hf hc₂) hc₁
    have h2 := hPA1_smul (1 / 2 : ℝ) (hPA1_add (hPA1_sub hf hc₂) (hPA1_smul 2 hc₁))
    have h3 := hPA1_max h1 (hPA1_min hf h2)
    have hEq : (fun x : R3 =>
        max (f x - c₂ x + c₁ x) (min (f x) ((1 / 2 : ℝ) * (f x - c₂ x + 2 * c₁ x)))) =
        fun x => gTildeInv (f x) (c₁ x) (c₂ x) := by
      funext x; unfold gTildeInv; ring_nf
    rwa [hEq] at h3

  
  
  
  have hGTilde_props : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 / 2 →
      (∀ s : ℝ, gTildeInv (gTilde s c₁ c₂) c₁ c₂ = s) ∧
      (∀ w : ℝ, gTilde (gTildeInv w c₁ c₂) c₁ c₂ = w) ∧
      (∀ w₁ w₂ : ℝ, w₁ ≤ w₂ →
        (1 / 2 : ℝ) * (w₂ - w₁) ≤ gTildeInv w₂ c₁ c₂ - gTildeInv w₁ c₁ c₂ ∧
        gTildeInv w₂ c₁ c₂ - gTildeInv w₁ c₁ c₂ ≤ w₂ - w₁) ∧
      (c₁ = c₂ → ∀ w : ℝ, gTildeInv w c₁ c₂ = w) ∧
      (∀ w : ℝ, w ≤ -(1 / 2) → gTildeInv w c₁ c₂ = w) ∧
      (∀ w : ℝ, c₂ ≤ w → c₁ ≤ gTildeInv w c₁ c₂) ∧
      (∀ w : ℝ, w ≤ c₂ → gTildeInv w c₁ c₂ ≤ c₁) ∧
      (∀ w ∈ Set.Icc (-1 : ℝ) 0, gTildeInv w c₁ c₂ ∈ Set.Icc (-1 : ℝ) 0) ∧
      (∀ w ∈ Set.Icc (0 : ℝ) (1 / 2), gTildeInv w c₁ c₂ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 2)) ∧
      gTildeInv 0 c₁ c₂ ≤ 0 ∧
      0 ≤ gTilde 0 c₁ c₂ := by
    intro c₁ c₂ hc₁₀ hc₁₂ hc₂h
    have hLeft : ∀ s : ℝ, gTildeInv (gTilde s c₁ c₂) c₁ c₂ = s := by
      intro s
      rcases le_total s (2 * c₁ - c₂) with hs1 | hs1
      · have hg : gTilde s c₁ c₂ = s := by
          unfold gTilde; rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        rw [hg]; unfold gTildeInv
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      · rcases le_total s c₁ with hs2 | hs2
        · have hg : gTilde s c₁ c₂ = 2 * s + c₂ - 2 * c₁ := by
            unfold gTilde; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
          rw [hg]; unfold gTildeInv
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · have hg : gTilde s c₁ c₂ = s + c₂ - c₁ := by
            unfold gTilde; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
          rw [hg]; unfold gTildeInv
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hRight : ∀ w : ℝ, gTilde (gTildeInv w c₁ c₂) c₁ c₂ = w := by
      intro w
      rcases le_total w (2 * c₁ - c₂) with hw1 | hw1
      · have hg : gTildeInv w c₁ c₂ = w := by
          unfold gTildeInv; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        rw [hg]; unfold gTilde
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      · rcases le_total w c₂ with hw2 | hw2
        · have hg : gTildeInv w c₁ c₂ = (w - c₂ + 2 * c₁) / 2 := by
            unfold gTildeInv; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [hg]; unfold gTilde
          rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
        · have hg : gTildeInv w c₁ c₂ = w - c₂ + c₁ := by
            unfold gTildeInv; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          rw [hg]; unfold gTilde
          rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    have hLip : ∀ w₁ w₂ : ℝ, w₁ ≤ w₂ →
        (1 / 2 : ℝ) * (w₂ - w₁) ≤ gTildeInv w₂ c₁ c₂ - gTildeInv w₁ c₁ c₂ ∧
        gTildeInv w₂ c₁ c₂ - gTildeInv w₁ c₁ c₂ ≤ w₂ - w₁ := by
      intro w₁ w₂ hw
      unfold gTildeInv
      set m₁ := min w₁ ((w₁ - c₂ + 2 * c₁) / 2)
      set m₂ := min w₂ ((w₂ - c₂ + 2 * c₁) / 2)
      have hm_lo : (1 / 2 : ℝ) * (w₂ - w₁) ≤ m₂ - m₁ := by
        have h1 : m₁ + (1 / 2 : ℝ) * (w₂ - w₁) ≤ w₂ := by
          linarith [min_le_left w₁ ((w₁ - c₂ + 2 * c₁) / 2)]
        have h2 : m₁ + (1 / 2 : ℝ) * (w₂ - w₁) ≤ (w₂ - c₂ + 2 * c₁) / 2 := by
          linarith [min_le_right w₁ ((w₁ - c₂ + 2 * c₁) / 2)]
        linarith [le_min h1 h2]
      have hm_hi : m₂ - m₁ ≤ w₂ - w₁ := by
        rcases le_total w₁ ((w₁ - c₂ + 2 * c₁) / 2) with h | h
        · have hm₁_eq : m₁ = w₁ := min_eq_left h
          linarith [min_le_left w₂ ((w₂ - c₂ + 2 * c₁) / 2)]
        · have hm₁_eq : m₁ = (w₁ - c₂ + 2 * c₁) / 2 := min_eq_right h
          linarith [min_le_right w₂ ((w₂ - c₂ + 2 * c₁) / 2)]
      set g₁ := max (w₁ - c₂ + c₁) m₁
      set g₂ := max (w₂ - c₂ + c₁) m₂
      refine ⟨?_, ?_⟩
      · rcases le_total (w₁ - c₂ + c₁) m₁ with h | h
        · have hg₁_eq : g₁ = m₁ := max_eq_right h
          linarith [le_max_right (w₂ - c₂ + c₁) m₂]
        · have hg₁_eq : g₁ = w₁ - c₂ + c₁ := max_eq_left h
          linarith [le_max_left (w₂ - c₂ + c₁) m₂]
      · have h1 : w₂ - c₂ + c₁ ≤ g₁ + (w₂ - w₁) := by
          linarith [le_max_left (w₁ - c₂ + c₁) m₁]
        have h2 : m₂ ≤ g₁ + (w₂ - w₁) := by
          linarith [le_max_right (w₁ - c₂ + c₁) m₁]
        linarith [max_le h1 h2]
    have hEq_c : c₁ = c₂ → ∀ w : ℝ, gTildeInv w c₁ c₂ = w := by
      rintro rfl w; unfold gTildeInv
      rcases le_total w c₁ with h | h
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hLe_neg : ∀ w : ℝ, w ≤ -(1 / 2) → gTildeInv w c₁ c₂ = w := by
      intro w hw; unfold gTildeInv
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    have hAt_c₂ : gTildeInv c₂ c₁ c₂ = c₁ := by
      unfold gTildeInv
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hGe_c₂ : ∀ w : ℝ, c₂ ≤ w → c₁ ≤ gTildeInv w c₁ c₂ := by
      intro w hw
      have := (hLip c₂ w hw).1
      rw [hAt_c₂] at this; linarith
    have hLe_c₂ : ∀ w : ℝ, w ≤ c₂ → gTildeInv w c₁ c₂ ≤ c₁ := by
      intro w hw
      have := (hLip w c₂ hw).1
      rw [hAt_c₂] at this; linarith
    have hAt_0_le : gTildeInv 0 c₁ c₂ ≤ 0 := by
      unfold gTildeInv
      exact max_le (by linarith) (min_le_left _ _)
    have hAt_0_ge : -(1 / 4 : ℝ) ≤ gTildeInv 0 c₁ c₂ := by
      unfold gTildeInv
      refine le_trans ?_ (le_max_right _ _)
      exact le_min (by norm_num) (by linarith)
    have hAt_m1 : gTildeInv (-1) c₁ c₂ = -1 := hLe_neg (-1) (by norm_num)
    have hAt_half : gTildeInv (1 / 2) c₁ c₂ = 1 / 2 - c₂ + c₁ := by
      unfold gTildeInv
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    refine ⟨hLeft, hRight, hLip, hEq_c, hLe_neg, hGe_c₂, hLe_c₂, ?_, ?_, hAt_0_le, ?_⟩
    · rintro w ⟨hw_lo, hw_hi⟩
      refine ⟨?_, ?_⟩
      · have := (hLip (-1) w hw_lo).1; rw [hAt_m1] at this; linarith
      · have := (hLip w 0 hw_hi).1; linarith
    · rintro w ⟨hw_lo, hw_hi⟩
      refine ⟨?_, ?_⟩
      · have := (hLip 0 w hw_lo).1; linarith
      · have := (hLip w (1 / 2) hw_hi).1; rw [hAt_half] at this; linarith
    · unfold gTilde
      exact le_min (by linarith) (le_max_left 0 _)

  have hGTilde_jump0 : ∀ w ∈ Set.Icc (0 : ℝ) (1 / 2),
      gTildeInv w 0 (1 / 2) = (w - 1 / 2) / 2 := by
    rintro w ⟨hw0, hwh⟩
    unfold gTildeInv
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

  
  
  
  let rho02 : R3 → ℝ := fun u => max (|u 0 - 2|) (|u 2|)

  have hCont_rho02 : Continuous rho02 :=
    (((hCont_coord 0).sub continuous_const).abs).max ((hCont_coord 2).abs)

  have hAnnMid_iff : ∀ u : R3,
      u ∈ annModelMid ↔ u 1 = 0 ∧ 19 / 64 ≤ rho02 u ∧ rho02 u ≤ 29 / 64 := by
    intro u; constructor
    · rintro ⟨⟨_, hu0_nn, _⟩, hlo, hhi, hu1⟩
      have hmax01 : max (|u 0|) (|u 1|) = u 0 := by
        rw [hu1, abs_zero, abs_of_nonneg hu0_nn, max_eq_left hu0_nn]
      have hdist : plTorusDist u = rho02 u := by
        dsimp only [plTorusDist, rho02]; rw [hmax01]
      exact ⟨hu1, hdist ▸ hlo, hdist ▸ hhi⟩
    · rintro ⟨hu1, hlo, hhi⟩
      have hu0_sub : |u 0 - 2| ≤ 29 / 64 := le_trans (le_max_left _ _) hhi
      have hu0_pos : 0 ≤ u 0 := by linarith [(abs_le.mp hu0_sub).1]
      have hmax01 : max (|u 0|) (|u 1|) = u 0 := by
        rw [hu1, abs_zero, abs_of_nonneg hu0_pos, max_eq_left hu0_pos]
      have hdist : plTorusDist u = rho02 u := by
        dsimp only [plTorusDist, rho02]; rw [hmax01]
      refine ⟨⟨⟨by linarith, by linarith⟩, hu0_pos, ?_⟩,
        by linarith, by linarith, hu1⟩
      rw [hu1, abs_zero]; norm_num

  have hToruseq_rho_on_mid : ∀ u ∈ annModelMid, plTorusDist u = rho02 u := by
    intro u hu
    have hu1 : u 1 = 0 := hu.2.2.2
    have hu0 : 0 ≤ u 0 := hu.1.2.1
    dsimp only [plTorusDist, rho02]
    rw [hu1, abs_zero, abs_of_nonneg hu0, max_eq_left hu0]

  have hPrism_iff : ∀ u : R3,
      u ∈ annPrismMax ↔ 19 / 64 ≤ rho02 u ∧ rho02 u ≤ 29 / 64 ∧ 0 ≤ u 1 ∧ u 1 ≤ 1 / 2 := by
    intro u
    simp only [annPrismMax, Set.mem_setOf_eq, hAnnMid_iff]
    have h0 : (BraidClosure.mkR3 (u 0) 0 (u 2)) 0 = u 0 := by simp [BraidClosure.mkR3]
    have h1 : (BraidClosure.mkR3 (u 0) 0 (u 2)) 1 = 0 := by simp [BraidClosure.mkR3]
    have h2 : (BraidClosure.mkR3 (u 0) 0 (u 2)) 2 = u 2 := by simp [BraidClosure.mkR3]
    have hrho : rho02 (BraidClosure.mkR3 (u 0) 0 (u 2)) = rho02 u := by
      dsimp only [rho02]; rw [h0, h2]
    rw [h1, hrho]
    tauto

  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i; have hi := le_trans (hx i) hBM; nlinarith [abs_nonneg (x i)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg x]

  have hClosed_prism : IsClosed annPrismMax := by
    have hEq : annPrismMax =
        {u : R3 | 19 / 64 ≤ rho02 u} ∩
        ({u : R3 | rho02 u ≤ 29 / 64} ∩
         ({u : R3 | 0 ≤ u 1} ∩ {u : R3 | u 1 ≤ 1 / 2})) := by
      ext u; simp [hPrism_iff]
    rw [hEq]
    exact (isClosed_le continuous_const hCont_rho02).inter
      ((isClosed_le hCont_rho02 continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          (isClosed_le (hCont_coord 1) continuous_const)))

  have hPrism_sub_cube3 : annPrismMax ⊆ closedCube3 3 := by
    intro u hu i
    obtain ⟨_, hhi, hu1_lo, hu1_hi⟩ := (hPrism_iff u).mp hu
    have h0 : |u 0 - 2| ≤ 29 / 64 := le_trans (le_max_left _ _) hhi
    have h2 : |u 2| ≤ 29 / 64 := le_trans (le_max_right _ _) hhi
    fin_cases i
    · change |u 0| ≤ 3
      exact abs_le.mpr ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2]⟩
    · change |u 1| ≤ 3
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |u 2| ≤ 3; linarith

  have hComp_prism : IsCompact annPrismMax :=
    IsCompact.of_isClosed_subset (hCompactCube 3) hClosed_prism hPrism_sub_cube3

  have hNe_prism : annPrismMax.Nonempty := by
    refine ⟨BraidClosure.mkR3 (19 / 8) (1 / 4) 0, ?_⟩
    rw [hPrism_iff]
    dsimp only [rho02]
    simp [BraidClosure.mkR3]
    norm_num

  have hIntPrism_rad : ∀ u ∈ interior annPrismMax,
      19 / 64 < plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) ∧
      plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) < 29 / 64 := by
    intro u hu_int
    have hu : u ∈ annPrismMax := interior_subset hu_int
    have hdist_eq : plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) = rho02 u := by
      rw [hToruseq_rho_on_mid _ hu.1]
      dsimp only [rho02]; simp [BraidClosure.mkR3]
    rw [hdist_eq]
    obtain ⟨hlo, hhi, hu1_0, hu1_h⟩ := (hPrism_iff u).mp hu
    obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u hu_int
    refine ⟨lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_⟩
    · intro hEq19
      let t : ℝ := min (1 / 2) (r / 4)
      have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
      have ht_le : t ≤ 1 / 2 := min_le_left _ _
      have ht_r : t ≤ r / 4 := min_le_right _ _
      let u' : R3 := BraidClosure.mkR3 (2 + (1 - t) * (u 0 - 2)) (u 1) ((1 - t) * u 2)
      have hu'_ball : u' ∈ Metric.ball u r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hnsq : ‖u' - u‖ ^ 2 = ∑ i : Fin 3, ‖(u' - u).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (u' - u)
        rw [Fin.sum_univ_three] at hnsq
        have hd0 : ‖(u' - u).ofLp 0‖ ^ 2 = (t * (u 0 - 2)) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs]
          simp [u', BraidClosure.mkR3]; ring
        have hd1 : ‖(u' - u).ofLp 1‖ ^ 2 = 0 := by simp [u', BraidClosure.mkR3]
        have hd2 : ‖(u' - u).ofLp 2‖ ^ 2 = (t * u 2) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs]
          simp [u', BraidClosure.mkR3]; ring
        have hb0 : |u 0 - 2| ≤ 19 / 64 := hEq19 ▸ le_max_left _ _
        have hb2 : |u 2| ≤ 19 / 64 := hEq19 ▸ le_max_right _ _
        have hprod0 : (t * (u 0 - 2)) ^ 2 ≤ t ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg t)
            (by nlinarith [(abs_le.mp hb0).1, (abs_le.mp hb0).2])
        have hprod2 : (t * u 2) ^ 2 ≤ t ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg t)
            (by nlinarith [(abs_le.mp hb2).1, (abs_le.mp hb2).2])
        have hlt_sq : ‖u' - u‖ ^ 2 < r ^ 2 := by nlinarith
        nlinarith [norm_nonneg (u' - u)]
      have hu'_mem := (hPrism_iff u').mp (interior_subset (hBall hu'_ball))
      have hrho_u' : rho02 u' = (1 - t) * rho02 u := by
        dsimp only [rho02, u']
        simp only [BraidClosure.mkR3]
        have h0' : |(2 + (1 - t) * (u 0 - 2)) - 2| = (1 - t) * |u 0 - 2| := by
          rw [show (2 + (1 - t) * (u 0 - 2)) - 2 = (1 - t) * (u 0 - 2) by ring,
              abs_mul, abs_of_nonneg (by linarith)]
        have h2' : |(1 - t) * u 2| = (1 - t) * |u 2| := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
        change max (|(2 + (1 - t) * (u 0 - 2)) - 2|) (|(1 - t) * u 2|) = _
        rw [h0', h2', ← mul_max_of_nonneg _ _ (by linarith)]
      rw [hrho_u', ← hEq19] at hu'_mem
      linarith [hu'_mem.1]
    · intro hEq29
      let δ : ℝ := r / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      rcases le_total (|u 2|) (|u 0 - 2|) with hdom | hdom
      · have hu0_eq : |u 0 - 2| = 29 / 64 := by rw [← hEq29]; exact (max_eq_left hdom).symm
        let s : ℝ := if 2 ≤ u 0 then 1 else -1
        have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
        let u' : R3 := u + (δ * s) • e₀
        have hu'_ball : u' ∈ Metric.ball u r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
          have he0 : ‖e₀‖ = 1 := by
            have hsq : ‖e₀‖ ^ 2 = 1 := by
              rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
              simp [e₀, BraidClosure.mkR3]
            nlinarith [norm_nonneg e₀]
          rw [he0, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos, hs_abs, mul_one]
          dsimp [δ]; linarith
        have hu'_mem := (hPrism_iff u').mp (interior_subset (hBall hu'_ball))
        have hbig : 29 / 64 + δ ≤ |u' 0 - 2| := by
          have hu'0 : u' 0 = u 0 + δ * s := by simp [u', e₀, BraidClosure.mkR3]
          rw [hu'0]; dsimp only [s]; split_ifs with hge2
          · rw [abs_of_nonneg (by linarith)] at hu0_eq
            rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)] at hu0_eq
            rw [abs_of_neg (by linarith)]; linarith
        linarith [le_trans hbig (le_trans (le_max_left _ _) hu'_mem.2.1)]
      · have hu2_eq : |u 2| = 29 / 64 := by rw [← hEq29]; exact (max_eq_right hdom).symm
        let s : ℝ := if 0 ≤ u 2 then 1 else -1
        have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
        let u' : R3 := u + (δ * s) • e₂
        have hu'_ball : u' ∈ Metric.ball u r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
          have he2 : ‖e₂‖ = 1 := by
            have hsq : ‖e₂‖ ^ 2 = 1 := by
              rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
              simp [e₂, BraidClosure.mkR3]
            nlinarith [norm_nonneg e₂]
          rw [he2, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos, hs_abs, mul_one]
          dsimp [δ]; linarith
        have hu'_mem := (hPrism_iff u').mp (interior_subset (hBall hu'_ball))
        have hbig : 29 / 64 + δ ≤ |u' 2| := by
          have hu'2 : u' 2 = u 2 + δ * s := by simp [u', e₂, BraidClosure.mkR3]
          rw [hu'2]; dsimp only [s]; split_ifs with hge0
          · rw [abs_of_nonneg hge0] at hu2_eq
            rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)] at hu2_eq
            rw [abs_of_neg (by linarith)]; linarith
        linarith [le_trans hbig (le_trans (le_max_right _ _) hu'_mem.2.1)]

  
  let triDet02 : AnnTri3 → ℝ := fun d =>
    (d.2.1 0 - d.1 0) * (d.2.2 2 - d.1 2) - (d.2.1 2 - d.1 2) * (d.2.2 0 - d.1 0)

  let prismCell : AnnTri3 → PolyCell3 := fun d =>
    let a := d.1; let b := d.2.1; let c := d.2.2
    let D := triDet02 d
    let s : ℝ := if 0 < D then 1 else -1
    let n₁ : R3 := s • BraidClosure.mkR3 (-(c 2 - a 2)) 0 (c 0 - a 0)
    let r₁ : ℝ := inner ℝ n₁ a
    let n₂ : R3 := s • BraidClosure.mkR3 (b 2 - a 2) 0 (-(b 0 - a 0))
    let r₂ : ℝ := inner ℝ n₂ a
    let n₃ : R3 := -n₁ - n₂
    let r₃ : ℝ := s * D - r₁ - r₂
    [(n₁, r₁), (n₂, r₂), (n₃, r₃), (-e₁, 0), (e₁, 1 / 2)]

  have hTriVertsInMid : ∀ d ∈ domTris,
      d.1 ∈ annModelMid ∧ d.2.1 ∈ annModelMid ∧ d.2.2 ∈ annModelMid := by
    intro d hd
    have hSub : annTriSet d ⊆ annModelMid := by
      intro x hx; rw [← hPA_f.2.1]; exact ⟨d, hd, hx⟩
    exact ⟨hSub (subset_convexHull ℝ _ (by simp)),
           hSub (subset_convexHull ℝ _ (by simp)),
           hSub (subset_convexHull ℝ _ (by simp))⟩

  have hCollinearPair : ∀ p q : R3, Collinear ℝ ({p, q} : Set R3) := by
    intro p q
    rw [collinear_iff_of_mem (show p ∈ ({p, q} : Set R3) by simp)]
    refine ⟨q - p, fun x hx => ?_⟩
    rcases hx with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

  have hTriDetNeZero : ∀ d ∈ domTris, triDet02 d ≠ 0 := by
    intro d hd hDet0
    obtain ⟨ha_mid, hb_mid, hc_mid⟩ := hTriVertsInMid d hd
    have ha1 : d.1 1 = 0 := ha_mid.2.2.2
    have hb1 : d.2.1 1 = 0 := hb_mid.2.2.2
    have hc1 : d.2.2 1 = 0 := hc_mid.2.2.2
    apply hPA_f.1.2.2.1 d hd
    rw [collinear_iff_of_mem (show d.1 ∈ ({d.1, d.2.1, d.2.2} : Set R3) by simp)]
    by_cases hba : d.2.1 = d.1
    · refine ⟨d.2.2 - d.1, fun p hp => ?_⟩
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by rw [hba]; simp⟩
      · exact ⟨1, by simp⟩
    · have hba02 : d.2.1 0 - d.1 0 ≠ 0 ∨ d.2.1 2 - d.1 2 ≠ 0 := by
        by_contra hboth; push_neg at hboth
        apply hba; ext i; fin_cases i
        · change d.2.1 0 = d.1 0; linarith [hboth.1]
        · change d.2.1 1 = d.1 1; linarith
        · change d.2.1 2 = d.1 2; linarith [hboth.2]
      refine ⟨d.2.1 - d.1, fun p hp => ?_⟩
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · dsimp only [triDet02] at hDet0
        rcases hba02 with h0ne | h2ne
        · refine ⟨(d.2.2 0 - d.1 0) / (d.2.1 0 - d.1 0), ?_⟩
          ext i; fin_cases i
          · change d.2.2 0 = ((d.2.2 0 - d.1 0) / (d.2.1 0 - d.1 0)) * (d.2.1 0 - d.1 0) + d.1 0
            rw [div_mul_cancel₀ _ h0ne]; ring
          · change d.2.2 1 = ((d.2.2 0 - d.1 0) / (d.2.1 0 - d.1 0)) * (d.2.1 1 - d.1 1) + d.1 1
            rw [ha1, hb1, hc1]; ring
          · change d.2.2 2 = ((d.2.2 0 - d.1 0) / (d.2.1 0 - d.1 0)) * (d.2.1 2 - d.1 2) + d.1 2
            have hmul : (d.2.2 0 - d.1 0) * (d.2.1 2 - d.1 2) =
                (d.2.2 2 - d.1 2) * (d.2.1 0 - d.1 0) := by linarith
            rw [div_mul_eq_mul_div, hmul, mul_div_cancel_right₀ _ h0ne]; ring
        · refine ⟨(d.2.2 2 - d.1 2) / (d.2.1 2 - d.1 2), ?_⟩
          ext i; fin_cases i
          · change d.2.2 0 = ((d.2.2 2 - d.1 2) / (d.2.1 2 - d.1 2)) * (d.2.1 0 - d.1 0) + d.1 0
            have hmul : (d.2.2 2 - d.1 2) * (d.2.1 0 - d.1 0) =
                (d.2.2 0 - d.1 0) * (d.2.1 2 - d.1 2) := by linarith
            rw [div_mul_eq_mul_div, hmul, mul_div_cancel_right₀ _ h2ne]; ring
          · change d.2.2 1 = ((d.2.2 2 - d.1 2) / (d.2.1 2 - d.1 2)) * (d.2.1 1 - d.1 1) + d.1 1
            rw [ha1, hb1, hc1]; ring
          · change d.2.2 2 = ((d.2.2 2 - d.1 2) / (d.2.1 2 - d.1 2)) * (d.2.1 2 - d.1 2) + d.1 2
            rw [div_mul_cancel₀ _ h2ne]; ring

  have hPrismCellSetAndInt : ∀ d ∈ domTris,
      polyCellSet (prismCell d) =
        {u : R3 | BraidClosure.mkR3 (u 0) 0 (u 2) ∈ annTriSet d ∧ 0 ≤ u 1 ∧ u 1 ≤ 1 / 2} ∧
      (interior (polyCellSet (prismCell d))).Nonempty := by
    intro d hd
    set a := d.1; set b := d.2.1; set c := d.2.2
    obtain ⟨ha_mid, hb_mid, hc_mid⟩ := hTriVertsInMid d hd
    have ha1 : a 1 = 0 := ha_mid.2.2.2
    have hb1 : b 1 = 0 := hb_mid.2.2.2
    have hc1 : c 1 = 0 := hc_mid.2.2.2
    set D := triDet02 d
    have hD_ne : D ≠ 0 := hTriDetNeZero d hd
    let s : ℝ := if 0 < D then 1 else -1
    have hsD_pos : 0 < s * D := by
      dsimp only [s]; split_ifs with hpos
      · linarith
      · have hneg : D < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD_ne
        linarith
    have hs_sq : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
    let n₁ : R3 := s • BraidClosure.mkR3 (-(c 2 - a 2)) 0 (c 0 - a 0)
    let r₁ : ℝ := inner ℝ n₁ a
    let n₂ : R3 := s • BraidClosure.mkR3 (b 2 - a 2) 0 (-(b 0 - a 0))
    let r₂ : ℝ := inner ℝ n₂ a
    let n₃ : R3 := -n₁ - n₂
    let r₃ : ℝ := s * D - r₁ - r₂
    let lam_b : R3 → ℝ := fun u =>
      ((u 0 - a 0) * (c 2 - a 2) - (u 2 - a 2) * (c 0 - a 0)) / D
    let lam_c : R3 → ℝ := fun u =>
      ((b 0 - a 0) * (u 2 - a 2) - (b 2 - a 2) * (u 0 - a 0)) / D
    let lam_a : R3 → ℝ := fun u => 1 - lam_b u - lam_c u
    have hIn1 : ∀ u : R3, r₁ - inner ℝ n₁ u = (s * D) * lam_b u := by
      intro u
      dsimp only [r₁, n₁, lam_b]
      rw [real_inner_smul_left, real_inner_smul_left, hInner_mkR3, hInner_mkR3]
      field_simp [hD_ne]; ring
    have hIn2 : ∀ u : R3, r₂ - inner ℝ n₂ u = (s * D) * lam_c u := by
      intro u
      dsimp only [r₂, n₂, lam_c]
      rw [real_inner_smul_left, real_inner_smul_left, hInner_mkR3, hInner_mkR3]
      field_simp [hD_ne]; ring
    have hIn3 : ∀ u : R3, r₃ - inner ℝ n₃ u = (s * D) * lam_a u := by
      intro u
      have h3 : r₃ - inner ℝ n₃ u = s * D - (r₁ - inner ℝ n₁ u) - (r₂ - inner ℝ n₂ u) := by
        dsimp only [r₃, n₃]
        rw [inner_sub_left, inner_neg_left]; ring
      rw [h3, hIn1 u, hIn2 u]; dsimp only [lam_a]; ring
    have hIn4 : ∀ u : R3, inner ℝ (-e₁) u = -u 1 := by
      intro u; rw [inner_neg_left]; dsimp [e₁]; rw [hInner_mkR3]; ring
    have hIn5 : ∀ u : R3, inner ℝ e₁ u = u 1 := by
      intro u; dsimp [e₁]; rw [hInner_mkR3]; ring
    have hBaryEq : ∀ u : R3,
        BraidClosure.mkR3 (u 0) 0 (u 2) = lam_a u • a + lam_b u • b + lam_c u • c := by
      intro u
      ext i; fin_cases i
      · change u 0 = lam_a u * a 0 + lam_b u * b 0 + lam_c u * c 0
        dsimp only [lam_a, lam_b, lam_c]
        field_simp [hD_ne]
        dsimp only [D, triDet02, a, b, c]; ring
      · change (0 : ℝ) = lam_a u * a 1 + lam_b u * b 1 + lam_c u * c 1
        rw [ha1, hb1, hc1]; ring
      · change u 2 = lam_a u * a 2 + lam_b u * b 2 + lam_c u * c 2
        dsimp only [lam_a, lam_b, lam_c]
        field_simp [hD_ne]
        dsimp only [D, triDet02, a, b, c]; ring
    have hSetEq : polyCellSet (prismCell d) =
        {u : R3 | BraidClosure.mkR3 (u 0) 0 (u 2) ∈ annTriSet d ∧ 0 ≤ u 1 ∧ u 1 ≤ 1 / 2} := by
      ext u
      change (∀ p ∈ [(n₁, r₁), (n₂, r₂), (n₃, r₃), (-e₁, 0), (e₁, (1 / 2 : ℝ))],
          inner ℝ p.1 u ≤ p.2) ↔
        BraidClosure.mkR3 (u 0) 0 (u 2) ∈ annTriSet d ∧ 0 ≤ u 1 ∧ u 1 ≤ 1 / 2
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hIn4 u, hIn5 u]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        have hlb : 0 ≤ lam_b u :=
          nonneg_of_mul_nonneg_right (by linarith [hIn1 u]) hsD_pos
        have hlc : 0 ≤ lam_c u :=
          nonneg_of_mul_nonneg_right (by linarith [hIn2 u]) hsD_pos
        have hla : 0 ≤ lam_a u :=
          nonneg_of_mul_nonneg_right (by linarith [hIn3 u]) hsD_pos
        refine ⟨?_, by linarith, h5⟩
        rw [hBaryEq u]
        have hConv : Convex ℝ (annTriSet d) := convex_convexHull ℝ _
        have ha_in : a ∈ annTriSet d := subset_convexHull ℝ _ (by simp [a])
        have hb_in : b ∈ annTriSet d := subset_convexHull ℝ _ (by simp [b])
        have hc_in : c ∈ annTriSet d := subset_convexHull ℝ _ (by simp [c])
        by_cases hbc0 : lam_b u + lam_c u = 0
        · have hb0 : lam_b u = 0 := by linarith
          have hc0 : lam_c u = 0 := by linarith
          have ha0 : lam_a u = 1 := by dsimp [lam_a]; linarith
          simpa [ha0, hb0, hc0] using ha_in
        · have hbc_pos : 0 < lam_b u + lam_c u := lt_of_le_of_ne (by linarith) (Ne.symm hbc0)
          have hbc_ne : lam_b u + lam_c u ≠ 0 := ne_of_gt hbc_pos
          let q := (lam_b u / (lam_b u + lam_c u)) • b + (lam_c u / (lam_b u + lam_c u)) • c
          have hq_in : q ∈ annTriSet d := hConv hb_in hc_in
            (div_nonneg hlb (le_of_lt hbc_pos)) (div_nonneg hlc (le_of_lt hbc_pos))
            (by rw [← add_div, div_self hbc_ne])
          have hsum_in := hConv ha_in hq_in hla (le_of_lt hbc_pos) (by dsimp [lam_a]; ring)
          have hcomb : lam_a u • a + (lam_b u + lam_c u) • q =
              lam_a u • a + lam_b u • b + lam_c u • c := by
            dsimp only [q]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_ne,
                mul_div_cancel₀ _ hbc_ne, add_assoc]
          rwa [← hcomb]
      · rintro ⟨hu_tri, hu1_0, hu1_h⟩
        let H_sub : Set R3 :=
          {v : R3 | inner ℝ n₁ v ≤ r₁ ∧ inner ℝ n₂ v ≤ r₂ ∧ inner ℝ n₃ v ≤ r₃}
        have hConvH : Convex ℝ H_sub := by
          rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ α β hα hβ hαβ
          refine ⟨?_, ?_, ?_⟩
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            linarith [mul_le_mul_of_nonneg_left hx1 hα, mul_le_mul_of_nonneg_left hy1 hβ,
              show α * r₁ + β * r₁ = (α + β) * r₁ by ring,
              show (α + β) * r₁ = r₁ by rw [hαβ, one_mul]]
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            linarith [mul_le_mul_of_nonneg_left hx2 hα, mul_le_mul_of_nonneg_left hy2 hβ,
              show α * r₂ + β * r₂ = (α + β) * r₂ by ring,
              show (α + β) * r₂ = r₂ by rw [hαβ, one_mul]]
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            linarith [mul_le_mul_of_nonneg_left hx3 hα, mul_le_mul_of_nonneg_left hy3 hβ,
              show α * r₃ + β * r₃ = (α + β) * r₃ by ring,
              show (α + β) * r₃ = r₃ by rw [hαβ, one_mul]]
        have hVertsH : ({a, b, c} : Set R3) ⊆ H_sub := by
          intro v hv
          rcases hv with rfl | rfl | rfl
          · have hlb_a : lam_b a = 0 := by dsimp [lam_b]; simp
            have hlc_a : lam_c a = 0 := by dsimp [lam_c]; simp
            have hla_a : lam_a a = 1 := by dsimp [lam_a]; rw [hlb_a, hlc_a]; ring
            have h1 := hIn1 a; rw [hlb_a, mul_zero] at h1
            have h2 := hIn2 a; rw [hlc_a, mul_zero] at h2
            have h3 := hIn3 a; rw [hla_a, mul_one] at h3
            exact ⟨by linarith, by linarith, by linarith⟩
          · have hlb_b : lam_b b = 1 := by dsimp [lam_b, D, triDet02]; exact div_self hD_ne
            have hlc_b : lam_c b = 0 := by dsimp [lam_c]; ring
            have hla_b : lam_a b = 0 := by dsimp [lam_a]; rw [hlb_b, hlc_b]; ring
            have h1 := hIn1 b; rw [hlb_b, mul_one] at h1
            have h2 := hIn2 b; rw [hlc_b, mul_zero] at h2
            have h3 := hIn3 b; rw [hla_b, mul_zero] at h3
            exact ⟨by linarith, by linarith, by linarith⟩
          · have hlb_c : lam_b c = 0 := by dsimp [lam_b]; ring
            have hlc_c : lam_c c = 1 := by dsimp [lam_c, D, triDet02]; exact div_self hD_ne
            have hla_c : lam_a c = 0 := by dsimp [lam_a]; rw [hlb_c, hlc_c]; ring
            have h1 := hIn1 c; rw [hlb_c, mul_zero] at h1
            have h2 := hIn2 c; rw [hlc_c, mul_one] at h2
            have h3 := hIn3 c; rw [hla_c, mul_zero] at h3
            exact ⟨by linarith, by linarith, by linarith⟩
        have hv_H : BraidClosure.mkR3 (u 0) 0 (u 2) ∈ H_sub :=
          convexHull_min hVertsH hConvH hu_tri
        have hn1_eq : inner ℝ n₁ u = inner ℝ n₁ (BraidClosure.mkR3 (u 0) 0 (u 2)) := by
          dsimp only [n₁]; rw [real_inner_smul_left, real_inner_smul_left, hInner_mkR3, hInner_mkR3]
          simp [BraidClosure.mkR3]
        have hn2_eq : inner ℝ n₂ u = inner ℝ n₂ (BraidClosure.mkR3 (u 0) 0 (u 2)) := by
          dsimp only [n₂]; rw [real_inner_smul_left, real_inner_smul_left, hInner_mkR3, hInner_mkR3]
          simp [BraidClosure.mkR3]
        have hn3_eq : inner ℝ n₃ u = inner ℝ n₃ (BraidClosure.mkR3 (u 0) 0 (u 2)) := by
          dsimp only [n₃]; rw [inner_sub_left, inner_neg_left, inner_sub_left, inner_neg_left,
            hn1_eq, hn2_eq]
        exact ⟨hn1_eq ▸ hv_H.1, hn2_eq ▸ hv_H.2.1, hn3_eq ▸ hv_H.2.2, by linarith, hu1_h⟩
    refine ⟨hSetEq, ?_⟩
    let u_cen : R3 := (1 / 3 : ℝ) • (a + b + c) + (1 / 4 : ℝ) • e₁
    let U_open : Set R3 :=
      {x : R3 | inner ℝ n₁ x < r₁} ∩
      ({x : R3 | inner ℝ n₂ x < r₂} ∩
       ({x : R3 | inner ℝ n₃ x < r₃} ∩
        ({x : R3 | inner ℝ (-e₁) x < 0} ∩ {x : R3 | inner ℝ e₁ x < 1 / 2})))
    have hOpenU : IsOpen U_open :=
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter
        ((isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter
          ((isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter
            ((isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter
              (isOpen_lt (continuous_const.inner continuous_id) continuous_const))))
    have hSubU : U_open ⊆ polyCellSet (prismCell d) := by
      rintro x ⟨h1, h2, h3, h4, h5⟩ p hp
      change p ∈ [(n₁, r₁), (n₂, r₂), (n₃, r₃), (-e₁, 0), (e₁, (1 / 2 : ℝ))] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact le_of_lt h1
      · exact le_of_lt h2
      · exact le_of_lt h3
      · exact le_of_lt h4
      · exact le_of_lt h5
    refine ⟨u_cen, interior_maximal hSubU hOpenU ?_⟩
    have hcen0 : u_cen 0 = (a 0 + b 0 + c 0) / 3 := by
      simp [u_cen, e₁, BraidClosure.mkR3]; ring
    have hcen1 : u_cen 1 = 1 / 4 := by
      simp [u_cen, e₁, BraidClosure.mkR3, ha1, hb1, hc1]
    have hcen2 : u_cen 2 = (a 2 + b 2 + c 2) / 3 := by
      simp [u_cen, e₁, BraidClosure.mkR3]; ring
    have hlb_cen : lam_b u_cen = 1 / 3 := by
      dsimp only [lam_b]; rw [hcen0, hcen2]
      have : ((a 0 + b 0 + c 0) / 3 - a 0) * (c 2 - a 2) -
          ((a 2 + b 2 + c 2) / 3 - a 2) * (c 0 - a 0) = (1 / 3 : ℝ) * D := by
        dsimp only [D, triDet02]; ring
      rw [this, mul_div_cancel_right₀ _ hD_ne]
    have hlc_cen : lam_c u_cen = 1 / 3 := by
      dsimp only [lam_c]; rw [hcen0, hcen2]
      have : (b 0 - a 0) * ((a 2 + b 2 + c 2) / 3 - a 2) -
          (b 2 - a 2) * ((a 0 + b 0 + c 0) / 3 - a 0) = (1 / 3 : ℝ) * D := by
        dsimp only [D, triDet02]; ring
      rw [this, mul_div_cancel_right₀ _ hD_ne]
    have hla_cen : lam_a u_cen = 1 / 3 := by dsimp [lam_a]; rw [hlb_cen, hlc_cen]; ring
    have hc1_lt : inner ℝ n₁ u_cen < r₁ := by
      have h := hIn1 u_cen; rw [hlb_cen] at h; linarith
    have hc2_lt : inner ℝ n₂ u_cen < r₂ := by
      have h := hIn2 u_cen; rw [hlc_cen] at h; linarith
    have hc3_lt : inner ℝ n₃ u_cen < r₃ := by
      have h := hIn3 u_cen; rw [hla_cen] at h; linarith
    have hc4_lt : inner ℝ (-e₁) u_cen < 0 := by rw [hIn4, hcen1]; norm_num
    have hc5_lt : inner ℝ e₁ u_cen < 1 / 2 := by rw [hIn5, hcen1]; norm_num
    exact ⟨hc1_lt, hc2_lt, hc3_lt, hc4_lt, hc5_lt⟩

  have hFlatMapDisj : ∀ {α β : Type} {f : α → List β} {L : List α},
      (L.flatMap f).Nodup →
      ∀ {p q : ℕ} (hp : p < L.length) (hq : q < L.length), p < q →
      ∀ x ∈ f L[p], x ∉ f L[q] := by
    intro α β f L
    induction L with
    | nil => intro _ _ _ hp; nomatch hp
    | cons t ts ih =>
      intro hNod p q hp hq hpq x hx hxq
      rw [List.flatMap_cons, List.nodup_append] at hNod
      rcases p with _ | p'
      · rcases q with _ | q'
        · omega
        · have hq' : q' < ts.length := Nat.lt_of_succ_lt_succ hq
          have hmem : x ∈ ts.flatMap f :=
            List.mem_flatMap.mpr ⟨ts[q']'hq', by simp, hxq⟩
          exact hNod.2.2 x hx x hmem rfl
      · rcases q with _ | q'
        · omega
        · exact ih hNod.2.1 (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq)
            (Nat.lt_of_succ_lt_succ hpq) x hx hxq

  have hFanNoOpp : ∀ {v b c : R3} {arrows : List (R3 × R3)},
      IsValidVertexFan arrows v → (b, c) ∈ arrows → (c, b) ∈ arrows → False := by
    rintro v b c arrows ⟨us, hus_nod, _, hFan⟩ hbc hcb
    rcases hFan with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
    · obtain ⟨i₁, _, hEq₁⟩ := List.mem_map.mp ((hPerm.mem_iff).mp hbc)
      obtain ⟨i₂, _, hEq₂⟩ := List.mem_map.mp ((hPerm.mem_iff).mp hcb)
      obtain ⟨hb1, hc1⟩ := Prod.mk.inj hEq₁
      obtain ⟨hc2, hb2⟩ := Prod.mk.inj hEq₂
      have hk1 : (i₁.val + 1) % us.length = i₂.val :=
        (hus_nod.getElem_inj_iff).mp (hc1.trans hc2.symm)
      have hk2 : (i₂.val + 1) % us.length = i₁.val :=
        (hus_nod.getElem_inj_iff).mp (hb2.trans hb1.symm)
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      by_cases hlt1 : i₁.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hlt1] at hk1
        by_cases hlt2 : i₂.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hlt2] at hk2; omega
        · have heq2 : i₂.val + 1 = us.length := by omega
          rw [heq2, Nat.mod_self] at hk2; omega
      · have heq1 : i₁.val + 1 = us.length := by omega
        rw [heq1, Nat.mod_self] at hk1
        have hlt2 : i₂.val + 1 < us.length := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hk2; omega
    · obtain ⟨i₁, _, hEq₁⟩ := List.mem_map.mp ((hPerm.mem_iff).mp hbc)
      obtain ⟨i₂, _, hEq₂⟩ := List.mem_map.mp ((hPerm.mem_iff).mp hcb)
      obtain ⟨hb1, hc1⟩ := Prod.mk.inj hEq₁
      obtain ⟨hc2, hb2⟩ := Prod.mk.inj hEq₂
      have hk1 : i₁.val + 1 = i₂.val := (hus_nod.getElem_inj_iff).mp (hc1.trans hc2.symm)
      have hk2 : i₂.val + 1 = i₁.val := (hus_nod.getElem_inj_iff).mp (hb2.trans hb1.symm)
      omega

  let cells_prism : List PolyCell3 := domTris.map prismCell

  have hPart_prism : IsPolyCellPartition annPrismMax cells_prism := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
      exact (hPrismCellSetAndInt d hd).2
    · intro i j hij
      have hi : i.val < domTris.length := by simpa [cells_prism] using i.isLt
      have hj : j.val < domTris.length := by simpa [cells_prism] using j.isLt
      change Disjoint (interior (polyCellSet ((domTris.map prismCell)[i.val]'i.isLt)))
        (interior (polyCellSet ((domTris.map prismCell)[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      set d₁ := domTris[i.val]'hi
      set d₂ := domTris[j.val]'hj
      have hd₁_mem : d₁ ∈ domTris := List.getElem_mem hi
      have hd₂_mem : d₂ ∈ domTris := List.getElem_mem hj
      have hd_ne : d₁ ≠ d₂ :=
        fun h => Fin.val_ne_of_ne hij ((hPA_f.1.1.getElem_inj_iff).mp h)
      set a := d₁.1; set b := d₁.2.1; set c := d₁.2.2
      have hnc₁ := hPA_f.1.2.2.1 d₁ hd₁_mem
      have hab : a ≠ b := fun h => hnc₁ (by
        have hEq : ({a, b, c} : Set R3) = {a, c} := by ext x; simp [h]
        rw [hEq]; exact hCollinearPair a c)
      have hbc : b ≠ c := fun h => hnc₁ (by
        have hEq : ({a, b, c} : Set R3) = {a, b} := by ext x; simp [h]
        rw [hEq]; exact hCollinearPair a b)
      have hca : c ≠ a := fun h => hnc₁ (by
        have hEq : ({a, b, c} : Set R3) = {a, b} := by ext x; simp [h]; tauto
        rw [hEq]; exact hCollinearPair a b)
      have hnc₂ := hPA_f.1.2.2.1 d₂ hd₂_mem
      have hd2_12 : d₂.1 ≠ d₂.2.1 := fun h => hnc₂ (by
        have hEq : ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) = {d₂.1, d₂.2.2} := by ext x; simp [h]
        rw [hEq]; exact hCollinearPair _ _)
      have hd2_23 : d₂.2.1 ≠ d₂.2.2 := fun h => hnc₂ (by
        have hEq : ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) = {d₂.1, d₂.2.1} := by ext x; simp [h]
        rw [hEq]; exact hCollinearPair _ _)
      have hd2_31 : d₂.2.2 ≠ d₂.1 := fun h => hnc₂ (by
        have hEq : ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) = {d₂.1, d₂.2.1} := by
          ext x; simp [h]; tauto
        rw [hEq]; exact hCollinearPair _ _)
      have hNotAll3 : ¬ (a ∈ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) ∧
          b ∈ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) ∧
          c ∈ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3)) := by
        rintro ⟨ha2, hb2, hc2⟩
        have hEdgeDisj : ∀ e,
            e ∈ [(a, b), (b, c), (c, a)] → e ∉ [(d₂.1, d₂.2.1), (d₂.2.1, d₂.2.2), (d₂.2.2, d₂.1)] := by
          intro e he₁ he₂
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact hFlatMapDisj hPA_f.1.2.1 hi hj hlt e he₁ he₂
          · exact hFlatMapDisj hPA_f.1.2.1 hj hi hgt e he₂ he₁
        have ha_vert : a ∈ annSurfVerts domTris := by
          unfold annSurfVerts
          exact (@List.mem_dedup R3 (Classical.decEq R3) _ _).mpr
            (List.mem_flatMap.mpr ⟨d₁, hd₁_mem, by simp [a]⟩)
        have hFan_a := hPA_f.1.2.2.2.2 a ha_vert
        have hbc_lk : (b, c) ∈ annLinkArrows domTris a := by
          unfold annLinkArrows
          refine List.mem_filterMap.mpr ⟨d₁, hd₁_mem, ?_⟩
          rw [@decide_eq_true _ (Classical.propDecidable _) (rfl : a = d₁.1)]
          rfl
        have hcb_from_d2 : (a = d₂.1 ∧ d₂.2.1 = c ∧ d₂.2.2 = b) ∨
            (a = d₂.2.1 ∧ d₂.2.2 = c ∧ d₂.1 = b) ∨
            (a = d₂.2.2 ∧ d₂.1 = c ∧ d₂.2.1 = b) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha2 hb2 hc2
          rcases ha2 with ha' | ha' | ha' <;>
            rcases hb2 with hb' | hb' | hb' <;>
            rcases hc2 with hc' | hc' | hc'
          all_goals try exact absurd (ha'.trans hb'.symm) hab
          all_goals try exact absurd (hb'.trans hc'.symm) hbc
          all_goals try exact absurd (hc'.trans ha'.symm) hca
          · exfalso; apply hd_ne; exact Prod.ext ha' (Prod.ext hb' hc')
          · left; exact ⟨ha', hc'.symm, hb'.symm⟩
          · right; left; exact ⟨ha', hc'.symm, hb'.symm⟩
          · exfalso; exact hEdgeDisj (a, b) (by simp) (by rw [ha', hb']; simp)
          · exfalso; exact hEdgeDisj (a, b) (by simp) (by rw [ha', hb']; simp)
          · right; right; exact ⟨ha', hc'.symm, hb'.symm⟩
        have hcb_lk : (c, b) ∈ annLinkArrows domTris a := by
          unfold annLinkArrows
          refine List.mem_filterMap.mpr ⟨d₂, hd₂_mem, ?_⟩
          rcases hcb_from_d2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · rw [@decide_eq_true _ (Classical.propDecidable _) h1, h2, h3]; rfl
          · have hn1 : a ≠ d₂.1 := by rw [h3]; exact hab
            rw [@decide_eq_false _ (Classical.propDecidable _) hn1,
                @decide_eq_true _ (Classical.propDecidable _) h1, h2, h3]; rfl
          · have hn1 : a ≠ d₂.1 := by rw [h2]; exact hca.symm
            have hn2 : a ≠ d₂.2.1 := by rw [h3]; exact hab
            rw [@decide_eq_false _ (Classical.propDecidable _) hn1,
                @decide_eq_false _ (Classical.propDecidable _) hn2,
                @decide_eq_true _ (Classical.propDecidable _) h1, h2, h3]; rfl
        exact hFanNoOpp hFan_a hbc_lk hcb_lk
      obtain ⟨ha_mid, hb_mid, hc_mid⟩ := hTriVertsInMid d₁ hd₁_mem
      have hex_pq : ∃ p q : R3, p 1 = 0 ∧ q 1 = 0 ∧
          ({a, b, c} : Set R3) ∩ {d₂.1, d₂.2.1, d₂.2.2} ⊆ {p, q} := by
        by_cases ha_in : a ∈ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3)
        · by_cases hb_in : b ∈ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3)
          · have hc_out : c ∉ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) :=
              fun hc_in => hNotAll3 ⟨ha_in, hb_in, hc_in⟩
            refine ⟨a, b, ha_mid.2.2.2, hb_mid.2.2.2, fun x ⟨hx1, hx2⟩ => ?_⟩
            rcases hx1 with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd hx2 hc_out
          · refine ⟨a, c, ha_mid.2.2.2, hc_mid.2.2.2, fun x ⟨hx1, hx2⟩ => ?_⟩
            rcases hx1 with rfl | rfl | rfl
            · simp
            · exact absurd hx2 hb_in
            · simp
        · refine ⟨b, c, hb_mid.2.2.2, hc_mid.2.2.2, fun x ⟨hx1, hx2⟩ => ?_⟩
          rcases hx1 with rfl | rfl | rfl
          · exact absurd hx2 ha_in
          · simp
          · simp
      obtain ⟨p, q, hp1, hq1, hSub_pq⟩ := hex_pq
      let m : R3 := if p = q then e₀ else BraidClosure.mkR3 (-(q 2 - p 2)) 0 (q 0 - p 0)
      have hm_ne : m ≠ 0 := by
        dsimp only [m]; split_ifs with hpq
        · intro h0
          have : (e₀ : R3) 0 = 0 := by rw [h0]; simp
          simp [e₀, BraidClosure.mkR3] at this
        · intro h0
          apply hpq; ext k; fin_cases k
          · change p 0 = q 0
            have := congrArg (fun v : R3 => v 2) h0
            simp [BraidClosure.mkR3] at this; linarith
          · change p 1 = q 1; rw [hp1, hq1]
          · change p 2 = q 2
            have := congrArg (fun v : R3 => v 0) h0
            simp [BraidClosure.mkR3] at this; linarith
      have hm1 : m 1 = 0 := by
        dsimp only [m]; split_ifs <;> simp [e₀, BraidClosure.mkR3]
      have hLine_pq : convexHull ℝ ({p, q} : Set R3) ⊆ {z : R3 | inner ℝ m z = inner ℝ m p} := by
        refine convexHull_min ?_ ?_
        · intro z hz
          rcases hz with hzp | hzq
          · rw [hzp]; rfl
          · rw [hzq]; change inner ℝ m q = inner ℝ m p
            dsimp only [m]; split_ifs with hpq
            · rw [hpq]
            · rw [hInner_mkR3, hInner_mkR3]; ring
        · intro x hx y hy α β _ _ hαβ
          change inner ℝ m (α • x + β • y) = inner ℝ m p
          rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy]
          calc α * inner ℝ m p + β * inner ℝ m p = (α + β) * inner ℝ m p := by ring
            _ = inner ℝ m p := by rw [hαβ, one_mul]
      rw [Set.disjoint_left]
      intro u₀ hu₁ hu₂
      obtain ⟨r, hr_pos, hB₁⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ hu₁
      obtain ⟨r', hr'_pos, hB₂⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ hu₂
      let ρ := min r r'
      have hρ_pos : 0 < ρ := lt_min hr_pos hr'_pos
      have hm_norm : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
      let t := ρ / (2 * ‖m‖)
      have ht_pos : 0 < t := div_pos hρ_pos (by linarith)
      have hOnLine : ∀ u ∈ polyCellSet (prismCell d₁) ∩ polyCellSet (prismCell d₂),
          inner ℝ m u = inner ℝ m p := by
        rintro u ⟨h_u1, h_u2⟩
        rw [(hPrismCellSetAndInt d₁ hd₁_mem).1] at h_u1
        rw [(hPrismCellSetAndInt d₂ hd₂_mem).1] at h_u2
        have hv_inter : BraidClosure.mkR3 (u 0) 0 (u 2) ∈ annTriSet d₁ ∩ annTriSet d₂ :=
          ⟨h_u1.1, h_u2.1⟩
        rw [hPA_f.1.2.2.2.1 d₁ hd₁_mem d₂ hd₂_mem] at hv_inter
        have hv_pq : BraidClosure.mkR3 (u 0) 0 (u 2) ∈ convexHull ℝ ({p, q} : Set R3) :=
          convexHull_mono hSub_pq hv_inter
        have hv_eq := hLine_pq hv_pq
        have hm_proj : inner ℝ m u = inner ℝ m (BraidClosure.mkR3 (u 0) 0 (u 2)) := by
          rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
          simp [BraidClosure.mkR3, hm1]
        exact hm_proj.trans hv_eq
      have hu₀_in : u₀ ∈ polyCellSet (prismCell d₁) ∩ polyCellSet (prismCell d₂) :=
        ⟨interior_subset hu₁, interior_subset hu₂⟩
      have hut_in : u₀ + t • m ∈ polyCellSet (prismCell d₁) ∩ polyCellSet (prismCell d₂) := by
        have hdist : ‖t • m‖ = ρ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          dsimp [t]; field_simp [ne_of_gt hm_norm]
        refine ⟨interior_subset (hB₁ ?_), interior_subset (hB₂ ?_)⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hdist]
          linarith [min_le_left r r']
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hdist]
          linarith [min_le_right r r']
      have heq0 := hOnLine u₀ hu₀_in
      have heqt := hOnLine (u₀ + t • m) hut_in
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, heq0] at heqt
      have : 0 < t * ‖m‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hm_norm)
      linarith
    · ext u
      simp only [annPrismMax, cells_prism, List.mem_map, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hu_mid, hu1_0, hu1_h⟩
        rw [← hPA_f.2.1] at hu_mid
        rcases hu_mid with ⟨d, hd, hu_d⟩
        exact ⟨prismCell d, ⟨d, hd, rfl⟩,
          (hPrismCellSetAndInt d hd).1.symm ▸ ⟨hu_d, hu1_0, hu1_h⟩⟩
      · rintro ⟨_, ⟨d, hd, rfl⟩, hu_cell⟩
        rw [(hPrismCellSetAndInt d hd).1] at hu_cell
        refine ⟨?_, hu_cell.2.1, hu_cell.2.2⟩
        rw [← hPA_f.2.1]; exact ⟨d, hd, hu_cell.1⟩

  have hReg_prism : closure (interior annPrismMax) = annPrismMax :=
    (hPartClosedAndReg hPart_prism).2

  have hPA_piSigma : IsPiecewiseAffineMapOn annPrismMax piSigma := by
    have hMaps_proj02 : Set.MapsTo proj02 annPrismMax annModelMid :=
      fun u hu => hu.1
    refine ⟨hPA_f.2.2.1.comp hCont_proj02.continuousOn hMaps_proj02,
      cells_prism, hPart_prism, ?_⟩
    intro H hH
    rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
    obtain ⟨A_d, hEq_d⟩ := hPA_f.2.2.2 d hd
    refine ⟨A_d.comp proj02, fun u hu => ?_⟩
    rw [(hPrismCellSetAndInt d hd).1] at hu
    exact hEq_d hu.1

  
  have hPostTaper : ∀ α_raw : R3 → R3,
      IsPiecewiseAffineMapOn annPrismMax α_raw →
      Set.MapsTo α_raw annPrismMax M_side →
      Set.InjOn α_raw annPrismMax →
      (∀ u ∈ annPrismMax, u 1 = 1 / 2 → α_raw u = piSigma u) →
      (∀ u ∈ annPrismMax, u 1 < 1 / 2 → α_raw u ∉ f_ann '' annModelMid) →
      (∀ (h0 : 0 < charts.length), ∀ u ∈ annPrismMax,
        231 / 512 ≤ plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
        α_raw u = (charts[0]'h0).Ψ (BraidClosure.mkR3 (u 0) (δ_sep * ((1 / 2 - u 1) / 2)) (u 2))) →
      (∀ (h1 : 1 < charts.length), ∀ v ∈ annPrismMax,
        plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) ≤ 153 / 512 →
        α_raw v = (charts[1]'h1).Ψ (BraidClosure.mkR3 (v 0) (δ_sep * ((1 / 2 - v 1) / 2)) (v 2))) →
      ∃ α_end : R3 → R3,
        IsPiecewiseAffineMapOn annPrismMax α_end ∧
        Set.MapsTo α_end annPrismMax M_side ∧
        Set.InjOn α_end annPrismMax ∧
        (∀ u ∈ annPrismMax, u 1 = 1 / 2 → α_end u = f_ann (BraidClosure.mkR3 (u 0) 0 (u 2))) ∧
        (∀ u ∈ annPrismMax, u 1 < 1 / 2 → α_end u ∉ f_ann '' annModelMid) ∧
        (∀ (h0 : 0 < charts.length), ∀ u ∈ annPrismMax,
          231 / 512 ≤ plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
          α_end u = (charts[0]'h0).Ψ (BraidClosure.mkR3 (u 0) (δ_sep * ((1 / 2 - u 1) / 2)) (u 2))) ∧
        (∀ (h1 : 1 < charts.length), ∀ v ∈ annPrismMax,
          plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) ≤ 153 / 512 →
          α_end v = (charts[1]'h1).Ψ (BraidClosure.mkR3 (v 0) (δ_sep * ((1 / 2 - v 1) / 2)) (v 2))) ∧
        (∀ u ∈ annPrismMax,
          19 / 64 < plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
          plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) < 29 / 64 →
          19 / 64 < plTorusDist (Φ_col (α_end u)) ∧ plTorusDist (Φ_col (α_end u)) < 29 / 64) := by
    intro α_raw hPA_raw hMaps_raw hInj_raw hSeam_raw hOff_raw hOut_raw hIn_raw
    let hδ_pos : 0 < δ_sep := hSys.1
    let hδ_le : δ_sep ≤ 1 / 2 := hSys.2.1
    let hlen2 : 2 ≤ charts.length := hSys.2.2.1
    have h0_ch : 0 < charts.length := by omega
    have h1_ch : 1 < charts.length := by omega
    let B_bdry : Set R3 :=
      {b : R3 | b ∈ annModelMid ∧ (plTorusDist b = 19 / 64 ∨ plTorusDist b = 29 / 64)}
    have hClosed_mid : IsClosed annModelMid := by
      have hEq : annModelMid =
          {u : R3 | u 1 = 0} ∩ ({u : R3 | 19 / 64 ≤ rho02 u} ∩ {u : R3 | rho02 u ≤ 29 / 64}) := by
        ext u; simp [hAnnMid_iff]
      rw [hEq]
      exact (isClosed_eq (hCont_coord 1) continuous_const).inter
        ((isClosed_le continuous_const hCont_rho02).inter
          (isClosed_le hCont_rho02 continuous_const))
    have hComp_mid : IsCompact annModelMid := by
      refine IsCompact.of_isClosed_subset (hCompactCube 3) hClosed_mid fun u hu => ?_
      have hu_pr : u ∈ annPrismMax := by
        refine ⟨?_, by rw [hu.2.2.2], by rw [hu.2.2.2]; norm_num⟩
        have hEq : BraidClosure.mkR3 (u 0) 0 (u 2) = u := by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, hu.2.2.2]
        rwa [hEq]
      exact hPrism_sub_cube3 hu_pr
    have hCont_dist : Continuous plTorusDist := by
      unfold plTorusDist
      exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
        (hCont_coord 2).abs)
    have hClosed_Bbdry : IsClosed B_bdry :=
      hClosed_mid.inter
        ((isClosed_eq hCont_dist continuous_const).union
          (isClosed_eq hCont_dist continuous_const))
    have hComp_fBbdry : IsCompact (f_ann '' B_bdry) :=
      (IsCompact.of_isClosed_subset hComp_mid hClosed_Bbdry (fun _ h => h.1)).image_of_continuousOn
        (hPA_f.2.2.1.mono fun _ h => h.1)
    have hClosed_fBbdry : IsClosed (f_ann '' B_bdry) := hComp_fBbdry.isClosed
    let O_full_of : Fin charts.length → Set R3 := fun k =>
      let C := charts[k.val]'k.isLt
      C.Ψ '' chartOpenSlice C.S_fullOpen δ_sep
    let K_bdry_of : Fin charts.length → Set R3 := fun k =>
      let C := charts[k.val]'k.isLt
      C.Ψ '' {x : R3 | x ∈ chartSlice C.S_trim 0 δ_sep ∧
        C.Ψ (BraidClosure.mkR3 (x 0) 0 (x 2)) ∈ f_ann '' B_bdry}
    have hOpen_Ofull : ∀ k : Fin charts.length, IsOpen (O_full_of k) :=
      fun k => (hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).2.2.2.2.2.2.2.2.2.2.2.1
    have hClosed_Kbdry : ∀ k : Fin charts.length, IsClosed (K_bdry_of k) := by
      intro k
      have hk := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
      set C := charts[k.val]'k.isLt
      have hSext0 : ∀ x ∈ C.S_ext, x 1 = 0 := hk.1
      have hSub_trim_ext : C.S_trim ⊆ C.S_ext := hk.2.1
      have hComp_ext : IsCompact (chartSlice C.S_ext (-1) 1) := hk.2.2.2.2.1
      have hClosed_Strim : IsClosed C.S_trim := hk.2.2.2.2.2.1
      have hPL_C := hk.2.2.2.2.2.2.1
      have hSub_sl : chartSlice C.S_trim 0 δ_sep ⊆ chartSlice C.S_ext (-1) 1 :=
        hk.2.2.2.2.2.2.2.1
      let sl := chartSlice C.S_trim 0 δ_sep
      have hClosed_sl : IsClosed sl := by
        have hEq : sl = proj02 ⁻¹' C.S_trim ∩ ({x : R3 | 0 ≤ x 1} ∩ {x : R3 | x 1 ≤ δ_sep}) := by
          ext x; simp [sl, chartSlice, proj02]
        rw [hEq]
        exact (hClosed_Strim.preimage hCont_proj02).inter
          ((isClosed_le continuous_const (hCont_coord 1)).inter
            (isClosed_le (hCont_coord 1) continuous_const))
      have hMaps_foot : Set.MapsTo proj02 sl (chartSlice C.S_ext (-1) 1) := by
        intro x hx
        refine ⟨?_, ?_, ?_⟩
        · have hx0 : proj02 x ∈ C.S_ext := hSub_trim_ext hx.1
          have hEq : BraidClosure.mkR3 ((proj02 x) 0) 0 ((proj02 x) 2) = proj02 x := by
            ext i; fin_cases i <;> simp [proj02, BraidClosure.mkR3]
          rwa [hEq]
        · simp [proj02, BraidClosure.mkR3]
        · simp [proj02, BraidClosure.mkR3]
      have hCont_footΨ : ContinuousOn (fun x => C.Ψ (BraidClosure.mkR3 (x 0) 0 (x 2))) sl :=
        hPL_C.1.1.comp hCont_proj02.continuousOn hMaps_foot
      let Z_k := sl ∩ (fun x => C.Ψ (BraidClosure.mkR3 (x 0) 0 (x 2))) ⁻¹' (f_ann '' B_bdry)
      have hClosed_Zk : IsClosed Z_k :=
        hCont_footΨ.preimage_isClosed_of_isClosed hClosed_sl hClosed_fBbdry
      have hComp_Zk : IsCompact Z_k :=
        IsCompact.of_isClosed_subset hComp_ext hClosed_Zk
          (fun _ hx => hSub_sl hx.1)
      exact (hComp_Zk.image_of_continuousOn
        (hPL_C.1.1.mono fun _ hx => hSub_sl hx.1)).isClosed
    let U_good : Set R3 := ⋃ k : Fin charts.length, (O_full_of k \ K_bdry_of k)
    have hOpen_Ugood : IsOpen U_good :=
      isOpen_iUnion fun k => (hOpen_Ofull k).sdiff (hClosed_Kbdry k)
    
    have hG1 : ∀ y ∈ U_good, y ∈ M_side →
        19 / 64 < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < 29 / 64 := by
      intro y hyU hyM
      rcases Set.mem_iUnion.mp hyU with ⟨k, hy_full, hy_nK⟩
      have hk := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
      set C := charts[k.val]'k.isLt
      have hOfull_sub : O_full_of k ∩ M_side ⊆ C.Ψ '' chartSlice C.S_trim 0 δ_sep :=
        hk.2.2.2.2.2.2.2.2.2.2.2.2.1
      rcases hOfull_sub ⟨hy_full, hyM⟩ with ⟨x, hx_sl, rfl⟩
      let x₀ := BraidClosure.mkR3 (x 0) 0 (x 2)
      have hx₀_trim : x₀ ∈ C.S_trim := hx_sl.1
      have hx₀_nB : C.Ψ x₀ ∉ f_ann '' B_bdry :=
        fun hInB => hy_nK ⟨x, ⟨hx_sl, hInB⟩, rfl⟩
      have hx₀_surf : C.Ψ x₀ ∈ f_ann '' annModelMid :=
        hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x₀ hx₀_trim
      rcases hx₀_surf with ⟨b, hb_mid, hfb⟩
      have hb_nB : b ∉ B_bdry := fun hbB => hx₀_nB ⟨b, hbB, hfb⟩
      have hb_lo : 19 / 64 < plTorusDist b :=
        lt_of_le_of_ne hb_mid.2.1 (fun h => hb_nB ⟨hb_mid, Or.inl h.symm⟩)
      have hb_hi : plTorusDist b < 29 / 64 :=
        lt_of_le_of_ne hb_mid.2.2.1 (fun h => hb_nB ⟨hb_mid, Or.inr h⟩)
      have hRad_b := hSys.2.2.2.2.2.2.2.2.1 b hb_mid hb_lo hb_hi
      rw [hfb] at hRad_b
      exact hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx_sl hRad_b.1 hRad_b.2
    
    have hG2_top : ∀ u ∈ annPrismMax, u 1 = 1 / 2 →
        19 / 64 < rho02 u → rho02 u < 29 / 64 → α_raw u ∈ U_good := by
      intro u hu hu12 hlo hhi
      rw [hSeam_raw u hu hu12]
      let u₀ := BraidClosure.mkR3 (u 0) 0 (u 2)
      have hu₀_mid : u₀ ∈ annModelMid := hu.1
      have hr_u₀ : plTorusDist u₀ = rho02 u := by
        rw [hToruseq_rho_on_mid u₀ hu₀_mid]; dsimp [rho02, u₀]; simp [BraidClosure.mkR3]
      have hy_surf : f_ann u₀ ∈ f_ann '' annModelMid := ⟨u₀, hu₀_mid, rfl⟩
      have hEx_k : ∃ k : Fin charts.length,
          Φ_hat (k.val + 1) (f_ann u₀) ≠ Φ_hat k.val (f_ann u₀) := by
        by_contra hAll; push_neg at hAll
        have hConst : ∀ j ≤ charts.length, Φ_hat j (f_ann u₀) = 0 := by
          intro j; induction j with
          | zero => intro _; exact hSys.2.2.2.2.2.2.2.2.2.1 _
          | succ j' ih =>
            intro hj'
            rw [hAll ⟨j', hj'⟩, ih (Nat.le_of_succ_le hj')]
        have hm := hSys.2.2.2.2.2.2.2.2.2.2.2.2.1 (f_ann u₀) hy_surf
        linarith [hConst charts.length le_rfl]
      obtain ⟨k, hk_ne⟩ := hEx_k
      have hk := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
      set C := charts[k.val]'k.isLt
      have hy_Omid : f_ann u₀ ∈ C.Ψ '' chartOpenSlice C.S_midOpen δ_sep := by
        by_contra hnot
        exact hk_ne (hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (f_ann u₀) ⟨hy_surf, hnot⟩)
      have hy_Ofull : f_ann u₀ ∈ O_full_of k := by
        rcases hy_Omid with ⟨x, ⟨hx_mid, hx1⟩, hΨx⟩
        exact ⟨x, ⟨hk.2.2.1 hx_mid, hx1⟩, hΨx⟩
      refine Set.mem_iUnion.mpr ⟨k, hy_Ofull, ?_⟩
      rintro ⟨x, ⟨hx_sl, hx_fB⟩, hΨx⟩
      have hx_ext : x ∈ chartSlice C.S_ext (-1) 1 := hk.2.2.2.2.2.2.2.1 hx_sl
      have hx1_0 : x 1 = 0 :=
        hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx_ext (hΨx.symm ▸ hy_surf)
      have hproj_x : BraidClosure.mkR3 (x 0) 0 (x 2) = x := by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, hx1_0]
      rw [hproj_x, hΨx] at hx_fB
      rcases hx_fB with ⟨b, ⟨hb_mid, hb_eq⟩, hfb⟩
      have hub : u₀ = b := hInj_f hu₀_mid hb_mid hfb.symm
      rw [← hub, hr_u₀] at hb_eq
      rcases hb_eq with h19 | h29 <;> linarith
    obtain ⟨hEnd_out, hEnd_in⟩ := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h0_ch h1_ch
    have hG2_out : ∀ u ∈ annPrismMax, 231 / 512 ≤ rho02 u → rho02 u < 29 / 64 →
        α_raw u ∈ U_good := by
      intro u hu h231 h29
      let u₀ := BraidClosure.mkR3 (u 0) 0 (u 2)
      have hu₀_mid : u₀ ∈ annModelMid := hu.1
      have hr_u₀ : plTorusDist u₀ = rho02 u := by
        rw [hToruseq_rho_on_mid u₀ hu₀_mid]; dsimp [rho02, u₀]; simp [BraidClosure.mkR3]
      rw [hOut_raw h0_ch u hu (hr_u₀ ▸ h231)]
      let k0 : Fin charts.length := ⟨0, h0_ch⟩
      have hk0 := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k0
      set C₀ := charts[0]'h0_ch
      obtain ⟨hInv_u₀, hIn_mid, _⟩ := hEnd_out u₀ hu₀_mid (hr_u₀ ▸ h231)
      have hPL₀ := hk0.2.2.2.2.2.2.1
      rcases hIn_mid with ⟨w, hw_mid, hΨw⟩
      have hw_ext : w ∈ chartSlice C₀.S_ext (-1) 1 := by
        refine ⟨hk0.2.2.2.1 (hk0.2.2.1 hw_mid.1), ?_, ?_⟩
        · linarith [(abs_lt.mp hw_mid.2).1]
        · linarith [(abs_lt.mp hw_mid.2).2]
      have hwu₀ : w = u₀ := by
        calc w = C₀.Ψ_inv (C₀.Ψ w) := (hPL₀.2.2.2.2.1 w hw_ext).symm
          _ = C₀.Ψ_inv (f_ann u₀) := by rw [hΨw]
          _ = u₀ := hInv_u₀
      have hu₀_full : u₀ ∈ C₀.S_fullOpen := by
        have hproj_w : BraidClosure.mkR3 (w 0) 0 (w 2) = u₀ := by
          rw [hwu₀]; ext i; fin_cases i <;> simp [u₀, BraidClosure.mkR3]
        exact hk0.2.2.1 (hproj_w ▸ hw_mid.1)
      have hΨu₀ : C₀.Ψ u₀ = f_ann u₀ := hwu₀ ▸ hΨw
      let z_u := δ_sep * ((1 / 2 - u 1) / 2)
      have hz_lt : |z_u| < δ_sep := by
        have hz0 : 0 ≤ z_u := by dsimp [z_u]; nlinarith [hu.2.1, hu.2.2]
        have hzh : z_u ≤ δ_sep / 4 := by dsimp [z_u]; nlinarith [hu.2.1, hu.2.2]
        rw [abs_of_nonneg hz0]; linarith
      let x_u := BraidClosure.mkR3 (u 0) z_u (u 2)
      have hproj_xu : BraidClosure.mkR3 (x_u 0) 0 (x_u 2) = u₀ := by
        ext i; fin_cases i <;> simp [x_u, u₀, BraidClosure.mkR3]
      have hxu_open : x_u ∈ chartOpenSlice C₀.S_fullOpen δ_sep := by
        refine ⟨hproj_xu ▸ hu₀_full, ?_⟩
        simpa [x_u, BraidClosure.mkR3] using hz_lt
      refine Set.mem_iUnion.mpr ⟨k0, ⟨x_u, hxu_open, rfl⟩, ?_⟩
      rintro ⟨x', ⟨hx'_sl, hx'_fB⟩, hΨ_eq⟩
      have hxu_ext : x_u ∈ chartSlice C₀.S_ext (-1) 1 := by
        refine ⟨hk0.2.2.2.1 (hproj_xu ▸ hu₀_full), ?_, ?_⟩ <;>
        · simp [x_u, BraidClosure.mkR3]
          linarith [(abs_lt.mp hz_lt).1, (abs_lt.mp hz_lt).2]
      have hx'_ext : x' ∈ chartSlice C₀.S_ext (-1) 1 := hk0.2.2.2.2.2.2.2.1 hx'_sl
      have hxx' : x' = x_u := by
        calc x' = C₀.Ψ_inv (C₀.Ψ x') := (hPL₀.2.2.2.2.1 x' hx'_ext).symm
          _ = C₀.Ψ_inv (C₀.Ψ x_u) := by rw [hΨ_eq]
          _ = x_u := hPL₀.2.2.2.2.1 x_u hxu_ext
      rw [hxx', hproj_xu, hΨu₀] at hx'_fB
      rcases hx'_fB with ⟨b, ⟨hb_mid, hb_eq⟩, hfb⟩
      have hub : u₀ = b := hInj_f hu₀_mid hb_mid hfb.symm
      rw [← hub, hr_u₀] at hb_eq
      rcases hb_eq with h19 | h29' <;> linarith
    have hG2_in : ∀ v ∈ annPrismMax, 19 / 64 < rho02 v → rho02 v ≤ 153 / 512 →
        α_raw v ∈ U_good := by
      intro v hv h19 h153
      let v₀ := BraidClosure.mkR3 (v 0) 0 (v 2)
      have hv₀_mid : v₀ ∈ annModelMid := hv.1
      have hr_v₀ : plTorusDist v₀ = rho02 v := by
        rw [hToruseq_rho_on_mid v₀ hv₀_mid]; dsimp [rho02, v₀]; simp [BraidClosure.mkR3]
      rw [hIn_raw h1_ch v hv (hr_v₀ ▸ h153)]
      let k1 : Fin charts.length := ⟨1, h1_ch⟩
      have hk1 := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k1
      set C₁ := charts[1]'h1_ch
      obtain ⟨_, hInv_v₀, hIn_mid, _⟩ := hEnd_in v₀ hv₀_mid (hr_v₀ ▸ h153)
      have hPL₁ := hk1.2.2.2.2.2.2.1
      rcases hIn_mid with ⟨w, hw_mid, hΨw⟩
      have hw_ext : w ∈ chartSlice C₁.S_ext (-1) 1 := by
        refine ⟨hk1.2.2.2.1 (hk1.2.2.1 hw_mid.1), ?_, ?_⟩
        · linarith [(abs_lt.mp hw_mid.2).1]
        · linarith [(abs_lt.mp hw_mid.2).2]
      have hwv₀ : w = v₀ := by
        calc w = C₁.Ψ_inv (C₁.Ψ w) := (hPL₁.2.2.2.2.1 w hw_ext).symm
          _ = C₁.Ψ_inv (f_ann v₀) := by rw [hΨw]
          _ = v₀ := hInv_v₀
      have hv₀_full : v₀ ∈ C₁.S_fullOpen := by
        have hproj_w : BraidClosure.mkR3 (w 0) 0 (w 2) = v₀ := by
          rw [hwv₀]; ext i; fin_cases i <;> simp [v₀, BraidClosure.mkR3]
        exact hk1.2.2.1 (hproj_w ▸ hw_mid.1)
      have hΨv₀ : C₁.Ψ v₀ = f_ann v₀ := hwv₀ ▸ hΨw
      let z_v := δ_sep * ((1 / 2 - v 1) / 2)
      have hz_lt : |z_v| < δ_sep := by
        have hz0 : 0 ≤ z_v := by dsimp [z_v]; nlinarith [hv.2.1, hv.2.2]
        have hzh : z_v ≤ δ_sep / 4 := by dsimp [z_v]; nlinarith [hv.2.1, hv.2.2]
        rw [abs_of_nonneg hz0]; linarith
      let x_v := BraidClosure.mkR3 (v 0) z_v (v 2)
      have hproj_xv : BraidClosure.mkR3 (x_v 0) 0 (x_v 2) = v₀ := by
        ext i; fin_cases i <;> simp [x_v, v₀, BraidClosure.mkR3]
      have hxv_open : x_v ∈ chartOpenSlice C₁.S_fullOpen δ_sep := by
        refine ⟨hproj_xv ▸ hv₀_full, ?_⟩
        simpa [x_v, BraidClosure.mkR3] using hz_lt
      refine Set.mem_iUnion.mpr ⟨k1, ⟨x_v, hxv_open, rfl⟩, ?_⟩
      rintro ⟨x', ⟨hx'_sl, hx'_fB⟩, hΨ_eq⟩
      have hxv_ext : x_v ∈ chartSlice C₁.S_ext (-1) 1 := by
        refine ⟨hk1.2.2.2.1 (hproj_xv ▸ hv₀_full), ?_, ?_⟩ <;>
        · simp [x_v, BraidClosure.mkR3]
          linarith [(abs_lt.mp hz_lt).1, (abs_lt.mp hz_lt).2]
      have hx'_ext : x' ∈ chartSlice C₁.S_ext (-1) 1 := hk1.2.2.2.2.2.2.2.1 hx'_sl
      have hxx' : x' = x_v := by
        calc x' = C₁.Ψ_inv (C₁.Ψ x') := (hPL₁.2.2.2.2.1 x' hx'_ext).symm
          _ = C₁.Ψ_inv (C₁.Ψ x_v) := by rw [hΨ_eq]
          _ = x_v := hPL₁.2.2.2.2.1 x_v hxv_ext
      rw [hxx', hproj_xv, hΨv₀] at hx'_fB
      rcases hx'_fB with ⟨b, ⟨hb_mid, hb_eq⟩, hfb⟩
      have hvb : v₀ = b := hInj_f hv₀_mid hb_mid hfb.symm
      rw [← hvb, hr_v₀] at hb_eq
      rcases hb_eq with h19' | h29 <;> linarith
    
    let P_core : Set R3 := {u : R3 | u ∈ annPrismMax ∧ 153 / 512 ≤ rho02 u ∧ rho02 u ≤ 231 / 512}
    let K_bad : Set R3 := P_core ∩ (annPrismMax ∩ α_raw ⁻¹' U_goodᶜ)
    have hClosed_Pcore : IsClosed P_core :=
      hClosed_prism.inter
        ((isClosed_le continuous_const hCont_rho02).inter
          (isClosed_le hCont_rho02 continuous_const))
    have hClosed_Kbad : IsClosed K_bad :=
      hClosed_Pcore.inter
        (hPA_raw.1.preimage_isClosed_of_isClosed hClosed_prism hOpen_Ugood.isClosed_compl)
    have hComp_Kbad : IsCompact K_bad :=
      IsCompact.of_isClosed_subset hComp_prism hClosed_Kbad (fun _ h => h.1.1)
    by_cases hNe_bad : K_bad.Nonempty
    · let h_core : R3 → ℝ := fun u => max 0 (min (rho02 u - 153 / 512) (231 / 512 - rho02 u))
      have hCont_hcore : Continuous h_core :=
        continuous_const.max
          ((hCont_rho02.sub continuous_const).min (continuous_const.sub hCont_rho02))
      obtain ⟨u_h, hu_h, hMin_h⟩ :=
        hComp_Kbad.exists_isMinOn hNe_bad hCont_hcore.continuousOn
      obtain ⟨u_w, hu_w, hMin_w⟩ :=
        hComp_Kbad.exists_isMinOn hNe_bad (continuous_const.sub (hCont_coord 1)).continuousOn
      let m_h : ℝ := h_core u_h
      let m_w : ℝ := 1 / 2 - u_w 1
      have hm_h_pos : 0 < m_h := by
        rcases hu_h with ⟨⟨hu_pr, h153, h231⟩, _, hu_nU⟩
        have hgt153 : 153 / 512 < rho02 u_h :=
          lt_of_le_of_ne h153 (fun h => hu_nU (hG2_in u_h hu_pr (by linarith) (le_of_eq h.symm)))
        have hlt231 : rho02 u_h < 231 / 512 :=
          lt_of_le_of_ne h231 (fun h => hu_nU (hG2_out u_h hu_pr (le_of_eq h.symm) (by linarith)))
        dsimp only [m_h, h_core]
        exact lt_of_lt_of_le (lt_min (by linarith) (by linarith)) (le_max_right _ _)
      have hm_w_pos : 0 < m_w := by
        rcases hu_w with ⟨⟨hu_pr, h153, h231⟩, _, hu_nU⟩
        have hne12 : u_w 1 ≠ 1 / 2 :=
          fun h12 => hu_nU (hG2_top u_w hu_pr h12 (by linarith) (by linarith))
        dsimp only [m_w]; linarith [lt_of_le_of_ne hu_pr.2.2 hne12]
      let N : ℝ := 1 / (2 * m_h)
      let η : ℝ := min (1 / 4) (m_w / 2)
      have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
      have hη_le4 : η ≤ 1 / 4 := min_le_left _ _
      have hη_lt_mw : η < m_w := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      let θ_fn : R3 → ℝ := fun u => min (1 / 2 - η) (N * h_core u)
      let ψ_fn : R3 → ℝ := fun u => max (u 1) (θ_fn u + (2 * η) * u 1)
      let T_η : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) (ψ_fn u) (u 2)
      have hPA_T : IsPiecewiseAffineMapOn annPrismMax T_η := by
        have hPA_u0 := hPA1_coord hPart_prism 0
        have hPA_u1 := hPA1_coord hPart_prism 1
        have hPA_u2 := hPA1_coord hPart_prism 2
        have hPA_rho : IsPA1 annPrismMax rho02 :=
          hPA1_max (hPA1_abs (hPA1_sub hPA_u0 (hPA1_const hPart_prism 2)))
            (hPA1_abs hPA_u2)
        have hPA_hc : IsPA1 annPrismMax h_core :=
          hPA1_max (hPA1_const hPart_prism 0)
            (hPA1_min (hPA1_sub hPA_rho (hPA1_const hPart_prism (153 / 512)))
              (hPA1_sub (hPA1_const hPart_prism (231 / 512)) hPA_rho))
        have hPA_th : IsPA1 annPrismMax θ_fn :=
          hPA1_min (hPA1_const hPart_prism (1 / 2 - η)) (hPA1_smul N hPA_hc)
        have hPA_psi : IsPA1 annPrismMax ψ_fn :=
          hPA1_max hPA_u1 (hPA1_add hPA_th (hPA1_smul (2 * η) hPA_u1))
        exact hPA_mkR3 hPA_u0 hPA_psi hPA_u2
      have hT_maps : Set.MapsTo T_η annPrismMax annPrismMax := by
        intro u hu
        have hθ_le : θ_fn u ≤ 1 / 2 - η := min_le_left _ _
        have hψ0 : 0 ≤ ψ_fn u := le_trans hu.2.1 (le_max_left _ _)
        have hψh : ψ_fn u ≤ 1 / 2 :=
          max_le hu.2.2 (by nlinarith [hu.2.2, hη_pos, hθ_le])
        refine ⟨?_, ?_, ?_⟩
        · have hproj : BraidClosure.mkR3 ((T_η u) 0) 0 ((T_η u) 2) =
              BraidClosure.mkR3 (u 0) 0 (u 2) := by
            ext i; fin_cases i <;> simp [T_η, BraidClosure.mkR3]
          rw [hproj]; exact hu.1
        · simpa [T_η, BraidClosure.mkR3] using hψ0
        · simpa [T_η, BraidClosure.mkR3] using hψh
      have hT_inj : Set.InjOn T_η annPrismMax := by
        intro u₁ _ u₂ _ hEq
        have h0_eq : u₁ 0 = u₂ 0 := by
          simpa [T_η, BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) hEq
        have h2_eq : u₁ 2 = u₂ 2 := by
          simpa [T_η, BraidClosure.mkR3] using congrArg (fun v : R3 => v 2) hEq
        have hψ_eq : ψ_fn u₁ = ψ_fn u₂ := by
          simpa [T_η, BraidClosure.mkR3] using congrArg (fun v : R3 => v 1) hEq
        have hθ_eq : θ_fn u₁ = θ_fn u₂ := by
          dsimp only [θ_fn, h_core, rho02]; rw [h0_eq, h2_eq]
        have h1_eq : u₁ 1 = u₂ 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt_ψ : ψ_fn u₁ < ψ_fn u₂ := by
              dsimp only [ψ_fn]; rw [hθ_eq]
              exact max_lt (lt_of_lt_of_le hlt (le_max_left _ _))
                (lt_of_lt_of_le (by nlinarith) (le_max_right _ _))
            linarith
          · have hgt_ψ : ψ_fn u₂ < ψ_fn u₁ := by
              dsimp only [ψ_fn]; rw [hθ_eq]
              exact max_lt (lt_of_lt_of_le hgt (le_max_left _ _))
                (lt_of_lt_of_le (by nlinarith) (le_max_right _ _))
            linarith
        ext i; fin_cases i
        · exact h0_eq
        · exact h1_eq
        · exact h2_eq
      have hT_ends : ∀ u ∈ annPrismMax,
          (rho02 u ≤ 153 / 512 ∨ 231 / 512 ≤ rho02 u) → T_η u = u := by
        intro u hu hend
        have hhc0 : h_core u = 0 := by
          dsimp only [h_core]
          rcases hend with hle | hge
          · exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
          · exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
        have hθ0 : θ_fn u = 0 := by
          dsimp only [θ_fn]; rw [hhc0, mul_zero]; exact min_eq_right (by linarith)
        have hψ_id : ψ_fn u = u 1 := by
          dsimp only [ψ_fn]; rw [hθ0, zero_add]
          exact max_eq_left (by nlinarith [hu.2.1, hη_le4])
        ext i; fin_cases i <;> simp [T_η, BraidClosure.mkR3, hψ_id]
      let α_end : R3 → R3 := fun u => α_raw (T_η u)
      refine ⟨α_end, hTK.1 _ _ _ _ hPA_T hT_maps hPA_raw, hMaps_raw.comp hT_maps,
        hInj_raw.comp hT_inj hT_maps, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu hu12
        have hψ12 : ψ_fn u = 1 / 2 := by
          have hge : 1 / 2 ≤ ψ_fn u := hu12 ▸ le_max_left _ _
          have hle : ψ_fn u ≤ 1 / 2 := (hT_maps hu).2.2
          exact le_antisymm hle hge
        have hTu : T_η u = u := by
          ext i; fin_cases i <;> simp [T_η, BraidClosure.mkR3, hψ12, hu12]
        dsimp only [α_end]; rw [hTu, hSeam_raw u hu hu12]
      · intro u hu hlt12
        have hTu_lt : (T_η u) 1 < 1 / 2 := by
          change ψ_fn u < 1 / 2
          have hθ_le : θ_fn u ≤ 1 / 2 - η := min_le_left _ _
          exact max_lt hlt12 (by nlinarith [hη_pos, hθ_le])
        exact hOff_raw (T_η u) (hT_maps hu) hTu_lt
      · intro h0 u hu h231
        have hr_eq : plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) = rho02 u := by
          rw [hToruseq_rho_on_mid _ hu.1]; dsimp [rho02]; simp [BraidClosure.mkR3]
        dsimp only [α_end]
        rw [hT_ends u hu (Or.inr (hr_eq ▸ h231)), hOut_raw h0 u hu h231]
      · intro h1 v hv h153
        have hr_eq : plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) = rho02 v := by
          rw [hToruseq_rho_on_mid _ hv.1]; dsimp [rho02]; simp [BraidClosure.mkR3]
        dsimp only [α_end]
        rw [hT_ends v hv (Or.inl (hr_eq ▸ h153)), hIn_raw h1 v hv h153]
      · intro u hu hlo hhi
        have hr_eq : plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) = rho02 u := by
          rw [hToruseq_rho_on_mid _ hu.1]; dsimp [rho02]; simp [BraidClosure.mkR3]
        rw [hr_eq] at hlo hhi
        apply hG1 (α_end u) _ (hMaps_raw (hT_maps hu))
        by_cases hle153 : rho02 u ≤ 153 / 512
        · dsimp only [α_end]; rw [hT_ends u hu (Or.inl hle153)]
          exact hG2_in u hu hlo hle153
        · by_cases hge231 : 231 / 512 ≤ rho02 u
          · dsimp only [α_end]; rw [hT_ends u hu (Or.inr hge231)]
            exact hG2_out u hu hge231 hhi
          · have hu_core : u ∈ P_core := ⟨hu, by linarith, by linarith⟩
            have hTu_core : T_η u ∈ P_core := by
              have hrho_T : rho02 (T_η u) = rho02 u := by
                dsimp [rho02, T_η]; simp [BraidClosure.mkR3]
              exact ⟨hT_maps hu, hrho_T ▸ hu_core.2.1, hrho_T ▸ hu_core.2.2⟩
            by_contra hnU
            have hTu_bad : T_η u ∈ K_bad := ⟨hTu_core, hT_maps hu, hnU⟩
            have hhc_T : h_core (T_η u) = h_core u := by
              dsimp [h_core, rho02, T_η]; simp [BraidClosure.mkR3]
            have hge_mh : m_h ≤ h_core u := hhc_T ▸ isMinOn_iff.mp hMin_h (T_η u) hTu_bad
            have hge_mw : m_w ≤ 1 / 2 - (T_η u) 1 := isMinOn_iff.mp hMin_w (T_η u) hTu_bad
            have hN_ge : 1 / 2 ≤ N * h_core u := by
              dsimp only [N]
              have h1 : 1 / (2 * m_h) * m_h = 1 / 2 := by field_simp [ne_of_gt hm_h_pos]
              have hN_nn : 0 ≤ 1 / (2 * m_h) := le_of_lt (div_pos one_pos (by linarith))
              nlinarith [mul_le_mul_of_nonneg_left hge_mh hN_nn]
            have hθ_val : θ_fn u = 1 / 2 - η := min_eq_left (by linarith)
            have hTu1_ge : 1 / 2 - η ≤ (T_η u) 1 := by
              have hT1 : (T_η u) 1 = ψ_fn u := by simp [T_η, BraidClosure.mkR3]
              rw [hT1]; dsimp only [ψ_fn]; rw [hθ_val]
              exact le_trans (by nlinarith [hu.2.1, hη_pos]) (le_max_right _ _)
            linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hNe_bad
      refine ⟨α_raw, hPA_raw, hMaps_raw, hInj_raw, hSeam_raw, hOff_raw, hOut_raw, hIn_raw, ?_⟩
      intro u hu hlo hhi
      have hr_eq : plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) = rho02 u := by
        rw [hToruseq_rho_on_mid _ hu.1]; dsimp [rho02]; simp [BraidClosure.mkR3]
      rw [hr_eq] at hlo hhi
      apply hG1 (α_raw u) _ (hMaps_raw hu)
      by_cases hle153 : rho02 u ≤ 153 / 512
      · exact hG2_in u hu hlo hle153
      · by_cases hge231 : 231 / 512 ≤ rho02 u
        · exact hG2_out u hu hge231 hhi
        · by_contra hnU
          have hbad : u ∈ K_bad := ⟨⟨hu, by linarith, by linarith⟩, hu, hnU⟩
          rw [hNe_bad] at hbad; exact hbad

  
  
  
  have hOpenHitsCellInt : ∀ (L : List PolyCell3) (W : Set R3),
      (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
      IsOpen W → W.Nonempty →
      W ⊆ {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} →
      ∃ H₀ ∈ L, (W ∩ interior (polyCellSet H₀)).Nonempty := by
    intro L
    induction L with
    | nil =>
      intro W _ _ ⟨z, hz⟩ hSub
      rcases hSub hz with ⟨_, hmem, _⟩; nomatch hmem
    | cons H Hs ih =>
      intro W hIntNe hOpenW hNeW hSub
      by_cases hHit : (W ∩ interior (polyCellSet H)).Nonempty
      · exact ⟨H, List.mem_cons_self, hHit⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hHit
        have hW_not_sub_H : ¬ (W ⊆ polyCellSet H) := by
          intro hWH
          rcases hNeW with ⟨z, hz⟩
          have hz_int : z ∈ interior (polyCellSet H) := interior_maximal hWH hOpenW hz
          have : z ∈ W ∩ interior (polyCellSet H) := ⟨hz, hz_int⟩
          rw [hHit] at this; exact this
        have hNe_diff : (W \ polyCellSet H).Nonempty := Set.nonempty_iff_ne_empty.mpr
          (fun hEmp => hW_not_sub_H (Set.sdiff_eq_empty.mp hEmp))
        have hSub_Hs : W \ polyCellSet H ⊆ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by
          intro x ⟨hxW, hx_notH⟩
          rcases hSub hxW with ⟨H', hH', hxH'⟩
          rcases List.mem_cons.mp hH' with rfl | hmem'
          · exact absurd hxH' hx_notH
          · exact ⟨H', hmem', hxH'⟩
        obtain ⟨H₀, hH₀, ⟨z, ⟨hzW, _⟩, hzInt⟩⟩ :=
          ih (W \ polyCellSet H) (fun H' hH' => hIntNe H' (List.mem_cons_of_mem _ hH'))
            (hOpenW.sdiff (hCellClosed H)) hNe_diff hSub_Hs
        exact ⟨H₀, List.mem_cons_of_mem _ hH₀, z, hzW, hzInt⟩

  have hSignDefSub : ∀ (Q H : PolyCell3) (u₁ : R3),
      u₁ ∈ interior (polyCellSet Q) →
      u₁ ∈ polyCellSet H →
      (∀ p ∈ H, p.1 ≠ 0 →
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) →
      polyCellSet Q ⊆ polyCellSet H := by
    intro Q H u₁ hu₁_Q hu₁_H hSign x hxQ p hp
    by_cases hp0 : p.1 = 0
    · have h0 := hu₁_H p hp; rw [hp0, inner_zero_left] at h0 ⊢; exact h0
    · rcases hSign p hp hp0 with hle | hge
      · exact hle x hxQ
      · exfalso
        obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u₁ hu₁_Q
        have hn_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
        let t := r / (2 * ‖p.1‖)
        have ht_pos : 0 < t := div_pos hr (by linarith)
        have h_in_Q : u₁ - t • p.1 ∈ polyCellSet Q := by
          refine interior_subset (hBall ?_)
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
          have : t * ‖p.1‖ = r / 2 := by dsimp [t]; field_simp [ne_of_gt hn_pos]
          linarith
        have h1 : inner ℝ p.1 u₁ ≤ p.2 := hu₁_H p hp
        have h2 : p.2 ≤ inner ℝ p.1 (u₁ - t • p.1) := hge _ h_in_Q
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h2
        have : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hn_pos)
        linarith

  have hBuildMrest : ∀ (P_k : Set R3) (cells_Pk : List PolyCell3),
      P_k ⊆ M_side → IsPolyCellPartition P_k cells_Pk →
      ∃ (M_rest : Set R3) (cells_Mrest : List PolyCell3),
        IsClosed M_rest ∧
        M_side = P_k ∪ M_rest ∧
        Disjoint (interior P_k) (interior M_rest) ∧
        IsPolyCellPartition M_rest cells_Mrest ∧
        ∀ O_full : Set R3, IsOpen O_full → O_full ∩ M_side ⊆ P_k → Disjoint O_full M_rest := by
    intro P_k cells_Pk hSub_Pk hPart_Pk
    have hComp_M : IsCompact M_side := hSys.2.2.2.1
    have hReg_M : closure (interior M_side) = M_side := hSys.2.2.2.2.1
    obtain ⟨cells_M, hPart_M⟩ := hSys.2.2.2.2.2.1
    obtain ⟨hClosed_Pk, hReg_Pk⟩ := hPartClosedAndReg hPart_Pk
    let W_m := interior M_side \ P_k
    have hOpen_Wm : IsOpen W_m := isOpen_interior.sdiff hClosed_Pk
    let M_rest := closure W_m
    have hClosed_Mrest : IsClosed M_rest := isClosed_closure
    have hSub_Mrest : M_rest ⊆ M_side :=
      closure_minimal (fun _ hx => interior_subset hx.1) hComp_M.isClosed
    have hReg_Mrest : closure (interior M_rest) = M_rest :=
      Set.Subset.antisymm (closure_minimal interior_subset isClosed_closure)
        (closure_mono (interior_maximal subset_closure hOpen_Wm))
    have hUnion_M : M_side = P_k ∪ M_rest := by
      refine Set.Subset.antisymm ?_ (Set.union_subset hSub_Pk hSub_Mrest)
      have hInt_sub : interior M_side ⊆ P_k ∪ M_rest := by
        intro x hx
        by_cases hxP : x ∈ P_k
        · exact Or.inl hxP
        · exact Or.inr (subset_closure ⟨hx, hxP⟩)
      exact hReg_M ▸ closure_minimal hInt_sub (hClosed_Pk.union hClosed_Mrest)
    have hDisj_PM : Disjoint (interior P_k) (interior M_rest) := by
      rw [Set.disjoint_left]
      intro x hxP hxR
      have hx_cl : x ∈ closure W_m := interior_subset hxR
      obtain ⟨y, hyP, hyW⟩ := (mem_closure_iff.mp hx_cl) (interior P_k) isOpen_interior hxP
      exact hyW.2 (interior_subset hyP)
    obtain ⟨B_M, hB_M⟩ := hComp_M.isBounded.exists_norm_le
    let R_box : ℝ := max B_M 0 + 1
    have hR_pos : 0 < R_box := by dsimp [R_box]; linarith [le_max_right B_M 0]
    have hMrest_box : M_rest ⊆ closedCube3 R_box := by
      intro y hy i
      have hle : ‖y‖ ≤ B_M := hB_M y (hSub_Mrest hy)
      have hc : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      dsimp [R_box]; linarith [le_max_left B_M 0]
    obtain ⟨cells_Mrest, hPart_Mrest⟩ :=
      hTK.2.2.2.2 M_rest R_box (cells_M ++ cells_Pk) hR_pos hClosed_Mrest hMrest_box hReg_Mrest
        (fun Q _ _ hSign ⟨z₀, hz₀_Q, hz₀_R⟩ => by
          obtain ⟨z₁, hz₁_Q, hz₁_W⟩ :=
            (mem_closure_iff.mp (interior_subset hz₀_R)) (interior (polyCellSet Q))
              isOpen_interior hz₀_Q
          obtain ⟨H_m, hH_m, ⟨u₁, ⟨hu₁_Q, _⟩, hu₁_Hm⟩⟩ :=
            hOpenHitsCellInt cells_M (interior (polyCellSet Q) ∩ W_m) hPart_M.1
              (isOpen_interior.inter hOpen_Wm) ⟨z₁, hz₁_Q, hz₁_W⟩
              (fun x hx => hPart_M.2.2 ▸ interior_subset hx.2.1)
          have hQ_sub_M : polyCellSet Q ⊆ M_side :=
            (hSignDefSub Q H_m u₁ hu₁_Q (interior_subset hu₁_Hm)
              (fun p hp => hSign H_m (List.mem_append_left _ hH_m) p hp)).trans
              (fun x hx => by rw [hPart_M.2.2]; exact ⟨H_m, hH_m, hx⟩)
          have hDisj_Q_Pk : Disjoint (interior (polyCellSet Q)) P_k := by
            rw [Set.disjoint_left]
            intro w hwQ hwP
            rw [← hReg_Pk] at hwP
            obtain ⟨w₁, hw₁Q, hw₁P⟩ :=
              (mem_closure_iff.mp hwP) (interior (polyCellSet Q)) isOpen_interior hwQ
            obtain ⟨H_p, hH_p, ⟨u₂, ⟨hu₂_Q, _⟩, hu₂_Hp⟩⟩ :=
              hOpenHitsCellInt cells_Pk (interior (polyCellSet Q) ∩ interior P_k) hPart_Pk.1
                (isOpen_interior.inter isOpen_interior) ⟨w₁, hw₁Q, hw₁P⟩
                (fun x hx => hPart_Pk.2.2 ▸ interior_subset hx.2)
            have hQ_sub_Pk : polyCellSet Q ⊆ P_k :=
              (hSignDefSub Q H_p u₂ hu₂_Q (interior_subset hu₂_Hp)
                (fun p hp => hSign H_p (List.mem_append_right _ hH_p) p hp)).trans
                (fun x hx => by rw [hPart_Pk.2.2]; exact ⟨H_p, hH_p, hx⟩)
            exact hz₁_W.2 (hQ_sub_Pk (interior_subset hz₁_Q))
          exact fun x hxQ =>
            interior_maximal subset_closure hOpen_Wm
              ⟨interior_mono hQ_sub_M hxQ, Set.disjoint_left.mp hDisj_Q_Pk hxQ⟩)
    refine ⟨M_rest, cells_Mrest, hClosed_Mrest, hUnion_M, hDisj_PM, hPart_Mrest, ?_⟩
    intro O_full hOpen_O hSub_O
    rw [Set.disjoint_left]
    intro y hyO hyR
    obtain ⟨z, hzO, hzW⟩ := (mem_closure_iff.mp hyR) O_full hOpen_O hyO
    exact hzW.2 (hSub_O ⟨hzO, interior_subset hzW.1⟩)

  have hBuildDact : ∀ k : Fin charts.length,
      let C := charts[k.val]'k.isLt
      let O_mid := C.Ψ '' chartOpenSlice C.S_midOpen δ_sep
      ∃ (D_act D_rest : Set R3) (cells_act cells_rest : List PolyCell3),
        IsClosed D_act ∧ IsClosed D_rest ∧
        annPrismMax = D_act ∪ D_rest ∧
        Disjoint (interior D_act) (interior D_rest) ∧
        IsPolyCellPartition D_act cells_act ∧
        IsPolyCellPartition D_rest cells_rest ∧
        (∀ u ∈ D_act, piSigma u ∈ C.Ψ '' C.S_trim) ∧
        (∀ u ∈ D_rest, piSigma u ∉ O_mid) := by
    intro k
    have hk := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
    set C := charts[k.val]'k.isLt
    set O_mid := C.Ψ '' chartOpenSlice C.S_midOpen δ_sep
    have hOpen_Omid : IsOpen O_mid := hk.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨P_mid, cells_Pmid, hPart_Pmid, hSub_OP, hInter_PS, hOpen2D_P⟩ :=
      hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hClosed_Pmid, _⟩ := hPartClosedAndReg hPart_Pmid
    let V_k : Set R3 := interior annPrismMax ∩ piSigma ⁻¹' O_mid
    have hOpen_Vk : IsOpen V_k :=
      (hPA_piSigma.1.mono interior_subset).isOpen_inter_preimage isOpen_interior hOpen_Omid
    let D_act : Set R3 := closure V_k
    let W_rest : Set R3 := interior annPrismMax \ D_act
    have hOpen_Wrest : IsOpen W_rest := isOpen_interior.sdiff isClosed_closure
    let D_rest : Set R3 := closure W_rest
    have hClosed_Dact : IsClosed D_act := isClosed_closure
    have hClosed_Drest : IsClosed D_rest := isClosed_closure
    have hSub_Dact : D_act ⊆ annPrismMax :=
      closure_minimal (fun _ hx => interior_subset hx.1) hClosed_prism
    have hSub_Drest : D_rest ⊆ annPrismMax :=
      closure_minimal (fun _ hx => interior_subset hx.1) hClosed_prism
    have hReg_Dact : closure (interior D_act) = D_act :=
      Set.Subset.antisymm (closure_minimal interior_subset isClosed_closure)
        (closure_mono (interior_maximal subset_closure hOpen_Vk))
    have hReg_Drest : closure (interior D_rest) = D_rest :=
      Set.Subset.antisymm (closure_minimal interior_subset isClosed_closure)
        (closure_mono (interior_maximal subset_closure hOpen_Wrest))
    have hUnion_D : annPrismMax = D_act ∪ D_rest := by
      refine Set.Subset.antisymm ?_ (Set.union_subset hSub_Dact hSub_Drest)
      have hInt_sub : interior annPrismMax ⊆ D_act ∪ D_rest := by
        intro u hu
        by_cases huA : u ∈ D_act
        · exact Or.inl huA
        · exact Or.inr (subset_closure ⟨hu, huA⟩)
      exact hReg_prism ▸ closure_minimal hInt_sub (hClosed_Dact.union hClosed_Drest)
    have hDisj_D : Disjoint (interior D_act) (interior D_rest) := by
      rw [Set.disjoint_left]
      intro u huA huR
      obtain ⟨w, hwA, hwW⟩ :=
        (mem_closure_iff.mp (interior_subset huR)) (interior D_act) isOpen_interior huA
      exact hwW.2 (interior_subset hwA)
    have hDact_trim : ∀ u ∈ D_act, piSigma u ∈ C.Ψ '' C.S_trim := by
      have hClosed_pre : IsClosed (annPrismMax ∩ piSigma ⁻¹' P_mid) :=
        hPA_piSigma.1.preimage_isClosed_of_isClosed hClosed_prism hClosed_Pmid
      have hSub_pre : D_act ⊆ annPrismMax ∩ piSigma ⁻¹' P_mid :=
        closure_minimal (fun u ⟨hu_int, hu_O⟩ => ⟨interior_subset hu_int, hSub_OP hu_O⟩) hClosed_pre
      intro u hu
      obtain ⟨hu_pr, hu_P⟩ := hSub_pre hu
      exact hInter_PS ⟨hu_P, BraidClosure.mkR3 (u 0) 0 (u 2), hu_pr.1, rfl⟩
    have hDrest_nO : ∀ u ∈ D_rest, piSigma u ∉ O_mid := by
      intro u huR huO
      have hu_pr : u ∈ annPrismMax := hSub_Drest huR
      obtain ⟨ε, hε, hB_O⟩ := Metric.isOpen_iff.mp hOpen_Omid (piSigma u) huO
      obtain ⟨δ, hδ, hCont_δ⟩ := Metric.continuousOn_iff.mp hPA_piSigma.1 u hu_pr ε hε
      obtain ⟨z, hzW, hdist_z⟩ := (Metric.mem_closure_iff.mp huR) δ hδ
      have hz_pr : z ∈ annPrismMax := interior_subset hzW.1
      rw [dist_comm] at hdist_z
      have hz_O : piSigma z ∈ O_mid := hB_O (hCont_δ z hz_pr hdist_z)
      exact hzW.2 (subset_closure ⟨hzW.1, hz_O⟩)
    let A_of : AnnTri3 → (R3 →ᵃ[ℝ] R3) := fun d =>
      if hd : d ∈ domTris then Classical.choose (hPA_f.2.2.2 d hd) else AffineMap.id ℝ R3
    let L_of : AnnTri3 → (R3 →ᵃ[ℝ] R3) := fun d => (A_of d).comp proj02
    let pullCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 := fun B H =>
      H.map fun p => (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0))
    have hPullIff : ∀ (B : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (u : R3),
        inner ℝ (LinearMap.adjoint B.linear p.1) u = inner ℝ p.1 (B u) - inner ℝ p.1 (B 0) := by
      intro B p u
      rw [LinearMap.adjoint_inner_left, hAff_decomp B u, inner_add_right]
      ring
    let seedCells : List PolyCell3 :=
      cells_prism ++ domTris.flatMap (fun d => cells_Pmid.map (pullCell (L_of d)))
    have hChamberInDact : ∀ Q : PolyCell3,
        (∀ H ∈ seedCells, ∀ p ∈ H, p.1 ≠ 0 →
          (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) →
        (interior (polyCellSet Q) ∩ V_k).Nonempty →
        interior (polyCellSet Q) ⊆ interior D_act := by
      intro Q hSign ⟨z₀, hz₀_Q, hz₀_V⟩
      obtain ⟨H_p, hH_p, ⟨u₁, ⟨hu₁_Q, hu₁_V⟩, hu₁_Hp⟩⟩ :=
        hOpenHitsCellInt cells_prism (interior (polyCellSet Q) ∩ V_k) hPart_prism.1
          (isOpen_interior.inter hOpen_Vk) ⟨z₀, hz₀_Q, hz₀_V⟩
          (fun x hx => hPart_prism.2.2 ▸ interior_subset hx.2.1)
      have hQ_sub_Hp : polyCellSet Q ⊆ polyCellSet H_p :=
        hSignDefSub Q H_p u₁ hu₁_Q (interior_subset hu₁_Hp)
          (fun p hp => hSign H_p (List.mem_append_left _ hH_p) p hp)
      rcases List.mem_map.mp hH_p with ⟨d₀, hd₀, rfl⟩
      have hEq_Ad0 : Set.EqOn f_ann (A_of d₀) (annTriSet d₀) := by
        dsimp only [A_of]; rw [dif_pos hd₀]; exact Classical.choose_spec (hPA_f.2.2.2 d₀ hd₀)
      have hPi_eq_L : ∀ x ∈ polyCellSet Q, piSigma x = L_of d₀ x := by
        intro x hxQ
        have hx_cell := hQ_sub_Hp hxQ
        rw [(hPrismCellSetAndInt d₀ hd₀).1] at hx_cell
        exact hEq_Ad0 hx_cell.1
      have hu₁_Pmid : L_of d₀ u₁ ∈ P_mid := by
        rw [← hPi_eq_L u₁ (interior_subset hu₁_Q)]
        exact hSub_OP hu₁_V.2
      have hu₁_Pset : L_of d₀ u₁ ∈ {y : R3 | ∃ H ∈ cells_Pmid, y ∈ polyCellSet H} :=
        hPart_Pmid.2.2 ▸ hu₁_Pmid
      rcases hu₁_Pset with ⟨H₀, hH₀, hu₁_H0⟩
      have hp_seed : pullCell (L_of d₀) H₀ ∈ seedCells :=
        List.mem_append_right _
          (List.mem_flatMap.mpr ⟨d₀, hd₀, List.mem_map.mpr ⟨H₀, hH₀, rfl⟩⟩)
      have hu₁_pull : u₁ ∈ polyCellSet (pullCell (L_of d₀) H₀) := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        dsimp only
        rw [hPullIff]
        linarith [hu₁_H0 p hp]
      have hQ_sub_pull : polyCellSet Q ⊆ polyCellSet (pullCell (L_of d₀) H₀) :=
        hSignDefSub Q _ u₁ hu₁_Q hu₁_pull (fun q hq => hSign _ hp_seed q hq)
      have hQ_in_Pmid : ∀ x ∈ polyCellSet Q, piSigma x ∈ P_mid := by
        intro x hxQ
        rw [hPi_eq_L x hxQ, hPart_Pmid.2.2]
        refine ⟨H₀, hH₀, fun p hp => ?_⟩
        have hq := hQ_sub_pull hxQ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        dsimp only at hq
        rw [hPullIff] at hq
        linarith
      let U_2d : Set R3 := proj02 '' interior (polyCellSet Q)
      have hIntQ_sub_prism : interior (polyCellSet Q) ⊆ interior annPrismMax :=
        (interior_mono hQ_sub_Hp).trans
          (interior_mono (fun x hx => hPart_prism.2.2 ▸ ⟨prismCell d₀, hH_p, hx⟩))
      have hU2d_Omid : f_ann '' U_2d ⊆ O_mid := by
        refine hOpen2D_P U_2d ?_ ?_ ?_ ?_
        · rintro _ ⟨u, _, rfl⟩; simp [proj02, BraidClosure.mkR3]
        · rintro _ ⟨u, huQ, rfl⟩
          obtain ⟨r, hr, hBQ⟩ := Metric.isOpen_iff.mp isOpen_interior u huQ
          refine ⟨r, hr, fun v hv1 hnorm => ?_⟩
          let u' := BraidClosure.mkR3 (v 0) (u 1) (v 2)
          have hdiff : u' - u = v - proj02 u := by
            ext i; fin_cases i <;> simp [u', proj02, BraidClosure.mkR3, hv1]
          have hu'_Q : u' ∈ interior (polyCellSet Q) := by
            apply hBQ
            rw [Metric.mem_ball, dist_eq_norm, hdiff]
            exact hnorm
          refine ⟨u', hu'_Q, ?_⟩
          ext i; fin_cases i <;> simp [u', proj02, BraidClosure.mkR3, hv1]
        · rintro _ ⟨u, huQ, rfl⟩
          have hu_int := hIntQ_sub_prism huQ
          exact ⟨(interior_subset hu_int).1, (hIntPrism_rad u hu_int).1,
            (hIntPrism_rad u hu_int).2⟩
        · rintro _ ⟨_, ⟨u, huQ, rfl⟩, rfl⟩
          exact hQ_in_Pmid u (interior_subset huQ)
      intro u huQ
      refine interior_maximal subset_closure hOpen_Vk ⟨hIntQ_sub_prism huQ, ?_⟩
      exact hU2d_Omid ⟨proj02 u, ⟨u, huQ, rfl⟩, rfl⟩
    obtain ⟨cells_act, hPart_act⟩ :=
      hTK.2.2.2.2 D_act 3 seedCells (by norm_num) hClosed_Dact
        (hSub_Dact.trans hPrism_sub_cube3) hReg_Dact (fun Q _ _ hSign ⟨z₀, hz₀Q, hz₀A⟩ => by
          obtain ⟨z₁, hz₁Q, hz₁V⟩ :=
            (mem_closure_iff.mp (interior_subset hz₀A)) (interior (polyCellSet Q))
              isOpen_interior hz₀Q
          exact hChamberInDact Q hSign ⟨z₁, hz₁Q, hz₁V⟩)
    obtain ⟨cells_rest, hPart_rest⟩ :=
      hTK.2.2.2.2 D_rest 3 seedCells (by norm_num) hClosed_Drest
        (hSub_Drest.trans hPrism_sub_cube3) hReg_Drest (fun Q _ _ hSign ⟨z₀, hz₀Q, hz₀R⟩ => by
          obtain ⟨z₁, hz₁Q, hz₁W⟩ :=
            (mem_closure_iff.mp (interior_subset hz₀R)) (interior (polyCellSet Q))
              isOpen_interior hz₀Q
          obtain ⟨H_p, hH_p, ⟨u₁, ⟨hu₁_Q, _⟩, hu₁_Hp⟩⟩ :=
            hOpenHitsCellInt cells_prism (interior (polyCellSet Q) ∩ W_rest) hPart_prism.1
              (isOpen_interior.inter hOpen_Wrest) ⟨z₁, hz₁Q, hz₁W⟩
              (fun x hx => hPart_prism.2.2 ▸ interior_subset hx.2.1)
          have hQ_sub_prism : polyCellSet Q ⊆ annPrismMax :=
            (hSignDefSub Q H_p u₁ hu₁_Q (interior_subset hu₁_Hp)
              (fun p hp => hSign H_p (List.mem_append_left _ hH_p) p hp)).trans
              (fun x hx => by rw [hPart_prism.2.2]; exact ⟨H_p, hH_p, hx⟩)
          have hDisj_Q_Dact : Disjoint (interior (polyCellSet Q)) D_act := by
            rw [Set.disjoint_left]
            intro w hwQ hwA
            obtain ⟨w₁, hw₁Q, hw₁V⟩ :=
              (mem_closure_iff.mp hwA) (interior (polyCellSet Q)) isOpen_interior hwQ
            have hSubA := hChamberInDact Q hSign ⟨w₁, hw₁Q, hw₁V⟩
            exact hz₁W.2 (interior_subset (hSubA hz₁Q))
          exact fun x hxQ =>
            interior_maximal subset_closure hOpen_Wrest
              ⟨interior_mono hQ_sub_prism hxQ, Set.disjoint_left.mp hDisj_Q_Dact hxQ⟩)
    exact ⟨D_act, D_rest, cells_act, cells_rest, hClosed_Dact, hClosed_Drest,
      hUnion_D, hDisj_D, hPart_act, hPart_rest, hDact_trim, hDrest_nO⟩

  have hSignSplit : ∀ (D_act : Set R3) (σ : R3 → ℝ),
      IsPA1 D_act σ →
      (∀ u₁ ∈ D_act, ∀ u₂ ∈ D_act, u₁ 0 = u₂ 0 → u₁ 2 = u₂ 2 → u₁ 1 < u₂ 1 → σ u₁ < σ u₂) →
      ∃ (E_pos E_neg : Set R3) (cells_pos cells_neg : List PolyCell3),
        IsClosed E_pos ∧ IsClosed E_neg ∧
        D_act = E_pos ∪ E_neg ∧
        Disjoint (interior E_pos) (interior E_neg) ∧
        IsPolyCellPartition E_pos cells_pos ∧
        IsPolyCellPartition E_neg cells_neg ∧
        (∀ u ∈ E_pos, 0 ≤ σ u) ∧
        (∀ u ∈ E_neg, σ u ≤ 0) := by
    intro D_act σ ⟨_, cells_σ, hPart_σ, hAff_σ⟩ hMono1
    have hCellLin : ∀ i : Fin cells_σ.length,
        ∃ (w : R3) (d : ℝ), w ≠ 0 ∧ ∀ u ∈ polyCellSet cells_σ[i], σ u = inner ℝ w u + d := by
      intro i
      obtain ⟨A, hEqA⟩ := hAff_σ cells_σ[i] (List.getElem_mem _)
      obtain ⟨w, d, hwd⟩ := hAff_coord0 A
      have hEq_σ : ∀ u ∈ polyCellSet cells_σ[i], σ u = inner ℝ w u + d := by
        intro u hu
        have := congrArg (fun v : R3 => v 0) (hEqA hu)
        simpa [BraidClosure.mkR3, hwd u] using this
      refine ⟨w, d, ?_, hEq_σ⟩
      intro hw0
      obtain ⟨u_s, hu_s⟩ := hPart_σ.1 cells_σ[i] (List.getElem_mem _)
      obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u_s hu_s
      let ε := r / 2
      have hε_pos : 0 < ε := by dsimp [ε]; linarith
      let u' := u_s + ε • e₁
      have hu'_cell : u' ∈ polyCellSet cells_σ[i] := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hε_pos)]
        have he1 : ‖e₁‖ = 1 := by
          have hsq : ‖e₁‖ ^ 2 = 1 := by
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [e₁, BraidClosure.mkR3]
          nlinarith [norm_nonneg e₁]
        rw [he1, mul_one]; dsimp [ε]; linarith
      have hu_s_D : u_s ∈ D_act :=
        hPart_σ.2.2 ▸ ⟨cells_σ[i], List.getElem_mem _, interior_subset hu_s⟩
      have hu'_D : u' ∈ D_act :=
        hPart_σ.2.2 ▸ ⟨cells_σ[i], List.getElem_mem _, hu'_cell⟩
      have hlt : σ u_s < σ u' := hMono1 u_s hu_s_D u' hu'_D
        (by simp [u', e₁, BraidClosure.mkR3])
        (by simp [u', e₁, BraidClosure.mkR3])
        (by simp [u', e₁, BraidClosure.mkR3]; linarith)
      rw [hEq_σ u_s (interior_subset hu_s), hEq_σ u' hu'_cell, hw0,
          inner_zero_left, inner_zero_left] at hlt
      exact lt_irrefl _ hlt
    let w_of : Fin cells_σ.length → R3 := fun i => Classical.choose (hCellLin i)
    let d_of : Fin cells_σ.length → ℝ :=
      fun i => Classical.choose (Classical.choose_spec (hCellLin i))
    let H_pos : Fin cells_σ.length → PolyCell3 := fun i => (-w_of i, d_of i) :: cells_σ[i]
    let H_neg : Fin cells_σ.length → PolyCell3 := fun i => (w_of i, -d_of i) :: cells_σ[i]
    let rawPos := (List.finRange cells_σ.length).map H_pos
    let rawNeg := (List.finRange cells_σ.length).map H_neg
    let cells_pos := rawPos.filter keepCellPred
    let cells_neg := rawNeg.filter keepCellPred
    let E_pos : Set R3 := {u : R3 | ∃ Q ∈ cells_pos, u ∈ polyCellSet Q}
    let E_neg : Set R3 := {u : R3 | ∃ Q ∈ cells_neg, u ∈ polyCellSet Q}
    have hPW_pos : rawPos.Pairwise
        (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) := by
      refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).map H_pos ?_
      intro i j hij
      exact (hPart_σ.2.1 i j hij).mono
        (interior_mono fun _ hx p hp => hx p (List.mem_cons_of_mem _ hp))
        (interior_mono fun _ hx p hp => hx p (List.mem_cons_of_mem _ hp))
    have hPW_neg : rawNeg.Pairwise
        (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) := by
      refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).map H_neg ?_
      intro i j hij
      exact (hPart_σ.2.1 i j hij).mono
        (interior_mono fun _ hx p hp => hx p (List.mem_cons_of_mem _ hp))
        (interior_mono fun _ hx p hp => hx p (List.mem_cons_of_mem _ hp))
    have hPart_pos : IsPolyCellPartition E_pos cells_pos :=
      ⟨fun Q hQ => of_decide_eq_true (List.mem_filter.mp hQ).2,
       hPairwiseToFin (hPW_pos.filter keepCellPred), rfl⟩
    have hPart_neg : IsPolyCellPartition E_neg cells_neg :=
      ⟨fun Q hQ => of_decide_eq_true (List.mem_filter.mp hQ).2,
       hPairwiseToFin (hPW_neg.filter keepCellPred), rfl⟩
    have hPos_sign : ∀ u ∈ E_pos, 0 ≤ σ u := by
      rintro u ⟨Q, hQ, huQ⟩
      rcases List.mem_map.mp (List.mem_filter.mp hQ).1 with ⟨i, _, rfl⟩
      have hSpec := (Classical.choose_spec (Classical.choose_spec (hCellLin i))).2
      have hu_base : u ∈ polyCellSet cells_σ[i] :=
        fun p hp => huQ p (List.mem_cons_of_mem _ hp)
      have hle : inner ℝ (-w_of i) u ≤ d_of i := huQ _ List.mem_cons_self
      rw [inner_neg_left] at hle
      rw [hSpec u hu_base]; linarith
    have hNeg_sign : ∀ u ∈ E_neg, σ u ≤ 0 := by
      rintro u ⟨Q, hQ, huQ⟩
      rcases List.mem_map.mp (List.mem_filter.mp hQ).1 with ⟨i, _, rfl⟩
      have hSpec := (Classical.choose_spec (Classical.choose_spec (hCellLin i))).2
      have hu_base : u ∈ polyCellSet cells_σ[i] :=
        fun p hp => huQ p (List.mem_cons_of_mem _ hp)
      have hle : inner ℝ (w_of i) u ≤ -d_of i := huQ _ List.mem_cons_self
      rw [hSpec u hu_base]; linarith
    have hUnion_E : D_act = E_pos ∪ E_neg := by
      have hRawCov : D_act = {u : R3 | ∃ Q ∈ rawPos ++ rawNeg, u ∈ polyCellSet Q} := by
        ext u; constructor
        · intro hu
          have hu_set : u ∈ {y : R3 | ∃ H ∈ cells_σ, y ∈ polyCellSet H} := hPart_σ.2.2 ▸ hu
          rcases hu_set with ⟨H, hH, huH⟩
          obtain ⟨i_v, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hH
          let i : Fin cells_σ.length := ⟨i_v, hi_lt⟩
          rcases le_total 0 (inner ℝ (w_of i) u + d_of i) with h0 | h0
          · refine ⟨H_pos i, List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)), ?_⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · rw [inner_neg_left]; linarith
            · exact huH p hp'
          · refine ⟨H_neg i, List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)), ?_⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · linarith
            · exact huH p hp'
        · rintro ⟨Q, hQ, huQ⟩
          rcases List.mem_append.mp hQ with hP | hN
          · rcases List.mem_map.mp hP with ⟨i, _, rfl⟩
            rw [hPart_σ.2.2]
            exact ⟨cells_σ[i], List.getElem_mem _, fun p hp => huQ p (List.mem_cons_of_mem _ hp)⟩
          · rcases List.mem_map.mp hN with ⟨i, _, rfl⟩
            rw [hPart_σ.2.2]
            exact ⟨cells_σ[i], List.getElem_mem _, fun p hp => huQ p (List.mem_cons_of_mem _ hp)⟩
      have hFilt := hFilterNonemptyEq (rawPos ++ rawNeg)
        (le_of_eq (hPartClosedAndReg hPart_σ).2.symm) hRawCov
      rw [List.filter_append] at hFilt
      ext u
      rw [hFilt]
      simp only [E_pos, E_neg, cells_pos, cells_neg, List.mem_append, Set.mem_union,
        Set.mem_setOf_eq]
      exact ⟨fun ⟨Q, hQ, huQ⟩ => hQ.elim (fun h => Or.inl ⟨Q, h, huQ⟩) (fun h => Or.inr ⟨Q, h, huQ⟩),
        fun h => h.elim (fun ⟨Q, hQ, huQ⟩ => ⟨Q, Or.inl hQ, huQ⟩)
          (fun ⟨Q, hQ, huQ⟩ => ⟨Q, Or.inr hQ, huQ⟩)⟩
    have hDisj_E : Disjoint (interior E_pos) (interior E_neg) := by
      rw [Set.disjoint_left]
      intro u₀ huP huN
      obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ huP
      obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ huN
      let ε := min r₁ r₂ / 2
      have hε_pos : 0 < ε := by dsimp [ε]; linarith [lt_min hr₁ hr₂]
      let u' := u₀ + ε • e₁
      have he1 : ‖e₁‖ = 1 := by
        have hsq : ‖e₁‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [e₁, BraidClosure.mkR3]
        nlinarith [norm_nonneg e₁]
      have hu'_P : u' ∈ E_pos := interior_subset (hB₁ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hε_pos), he1, mul_one]
        dsimp [ε]; linarith [min_le_left r₁ r₂]))
      have hu'_N : u' ∈ E_neg := interior_subset (hB₂ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hε_pos), he1, mul_one]
        dsimp [ε]; linarith [min_le_right r₁ r₂]))
      have hσ0 : σ u₀ = 0 := le_antisymm (hNeg_sign u₀ (interior_subset huN))
        (hPos_sign u₀ (interior_subset huP))
      have hσ' : σ u' = 0 := le_antisymm (hNeg_sign u' hu'_N) (hPos_sign u' hu'_P)
      have hu₀_D : u₀ ∈ D_act := hUnion_E.symm ▸ Or.inl (interior_subset huP)
      have hu'_D : u' ∈ D_act := hUnion_E.symm ▸ Or.inl hu'_P
      have hlt : σ u₀ < σ u' := hMono1 u₀ hu₀_D u' hu'_D
        (by simp [u', e₁, BraidClosure.mkR3])
        (by simp [u', e₁, BraidClosure.mkR3])
        (by simp [u', e₁, BraidClosure.mkR3]; linarith)
      linarith
    exact ⟨E_pos, E_neg, cells_pos, cells_neg,
      (hPartClosedAndReg hPart_pos).1, (hPartClosedAndReg hPart_neg).1,
      hUnion_E, hDisj_E, hPart_pos, hPart_neg, hPos_sign, hNeg_sign⟩

  
  
  
  let prismSubDom : (R3 → ℝ) → Set R3 :=
    fun Φ_cur => {u : R3 | u ∈ annPrismMax ∧ u 1 ≤ Φ_cur (piSigma u)}

  let IsStepState : (R3 → ℝ) → (R3 → R3) → (R3 → R3) → Prop :=
    fun Φ_cur α β =>
      IsPiecewiseAffineMapOn annPrismMax α ∧
      Set.MapsTo α annPrismMax M_side ∧
      IsPiecewiseAffineMapOn M_side β ∧
      Set.MapsTo β M_side M_side ∧
      Set.InjOn β M_side ∧
      Set.InjOn α (prismSubDom Φ_cur) ∧
      (∀ u ∈ annPrismMax, Φ_cur (piSigma u) ≤ u 1 → α u = piSigma u) ∧
      (∀ u ∈ annPrismMax, u 1 = 0 → α u = β (piSigma u)) ∧
      (∀ u ∈ prismSubDom Φ_cur, ∀ y ∈ M_side, α u = β y → u 1 = 0 ∧ y = piSigma u)

  have hPiSigma_in_surf : ∀ u ∈ annPrismMax, piSigma u ∈ f_ann '' annModelMid :=
    fun u hu => ⟨BraidClosure.mkR3 (u 0) 0 (u 2), hu.1, rfl⟩

  have hPiSigma_in_M : Set.MapsTo piSigma annPrismMax M_side :=
    fun u hu => hSys.2.2.2.2.2.2.2.1 (hPiSigma_in_surf u hu)

  have hSingleStep : ∀ (k : Fin charts.length) (α_k β_k : R3 → R3),
      IsStepState (Φ_hat k.val) α_k β_k →
      ∃ α_next β_next : R3 → R3,
        IsStepState (Φ_hat (k.val + 1)) α_next β_next ∧
        (∀ u ∈ annPrismMax,
          Φ_hat (k.val + 1) (piSigma u) = Φ_hat k.val (piSigma u) → α_next u = α_k u) ∧
        (∀ u ∈ annPrismMax,
          piSigma u ∈ (charts[k.val]'k.isLt).Ψ '' chartOpenSlice (charts[k.val]'k.isLt).S_midOpen δ_sep →
          (charts[k.val]'k.isLt).Ψ_inv (piSigma u) = BraidClosure.mkR3 (u 0) 0 (u 2) →
          Φ_hat k.val (piSigma u) = 0 →
          Φ_hat (k.val + 1) (piSigma u) = 1 / 2 →
          α_next u = β_k ((charts[k.val]'k.isLt).Ψ
            (BraidClosure.mkR3 (u 0) (δ_sep * ((1 / 2 - u 1) / 2)) (u 2)))) ∧
        (∀ y ∈ M_side,
          y ∉ (charts[k.val]'k.isLt).Ψ '' chartSlice (charts[k.val]'k.isLt).S_trim 0 δ_sep →
          β_next y = β_k y) := by
    intro k α_k β_k ⟨hPA_αk, hMaps_αk, hPA_βk, hMaps_βk, hInj_βk, hInj_αk,
      hCeil_αk, hBot_αk, hCross_k⟩
    have hδ_pos : 0 < δ_sep := hSys.1
    have hδ_ne : δ_sep ≠ 0 := ne_of_gt hδ_pos
    have hδ_le : δ_sep ≤ 1 / 2 := hSys.2.1
    have hk := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
    set C := charts[k.val]'k.isLt
    let P_k : Set R3 := C.Ψ '' chartSlice C.S_trim 0 δ_sep
    let O_full : Set R3 := C.Ψ '' chartOpenSlice C.S_fullOpen δ_sep
    let O_mid : Set R3 := C.Ψ '' chartOpenSlice C.S_midOpen δ_sep
    have hSext0 : ∀ x ∈ C.S_ext, x 1 = 0 := hk.1
    have hSub_trim_ext : C.S_trim ⊆ C.S_ext := hk.2.1
    have hSub_mid_full : C.S_midOpen ⊆ C.S_fullOpen := hk.2.2.1
    have hPL_C := hk.2.2.2.2.2.2.1
    have hSub_sl_ext : chartSlice C.S_trim 0 δ_sep ⊆ chartSlice C.S_ext (-1) 1 :=
      hk.2.2.2.2.2.2.2.1
    obtain ⟨cells_Pk, hPart_Pk⟩ := hk.2.2.2.2.2.2.2.2.2.1
    have hSub_Pk_M : P_k ⊆ M_side := hk.2.2.2.2.2.2.2.2.2.2.1
    have hOpen_Ofull : IsOpen O_full := hk.2.2.2.2.2.2.2.2.2.2.2.1
    have hSub_Ofull_Pk : O_full ∩ M_side ⊆ P_k := hk.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSub_Omid_ext : O_mid ⊆ C.Ψ '' chartSlice C.S_ext (-1) 1 :=
      hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTrim_surf : ∀ x ∈ C.S_trim, C.Ψ x ∈ f_ann '' annModelMid :=
      hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSurf_x1_0 : ∀ x ∈ chartSlice C.S_ext (-1) 1, C.Ψ x ∈ f_ann '' annModelMid → x 1 = 0 :=
      hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCeil_out_Omid : ∀ y ∈ (f_ann '' annModelMid) \ O_mid,
        Φ_hat (k.val + 1) y = Φ_hat k.val y :=
      hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCeil_collar_rim : ∀ x₀ ∈ C.S_trim \ C.S_fullOpen,
        Φ_hat (k.val + 1) (C.Ψ x₀) = Φ_hat k.val (C.Ψ x₀) :=
      hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

    have hPA1_Φk : IsPA1 M_side (Φ_hat k.val) :=
      hSys.2.2.2.2.2.2.2.2.2.2.1 k.val (Nat.le_of_lt k.isLt)
    have hPA1_Φk1 : IsPA1 M_side (Φ_hat (k.val + 1)) :=
      hSys.2.2.2.2.2.2.2.2.2.2.1 (k.val + 1) k.isLt
    have hΦ_ord : ∀ y ∈ M_side,
        0 ≤ Φ_hat k.val y ∧ Φ_hat k.val y ≤ Φ_hat (k.val + 1) y ∧ Φ_hat (k.val + 1) y ≤ 1 / 2 :=
      hSys.2.2.2.2.2.2.2.2.2.2.2.1 k.val k.isLt

    obtain ⟨M_rest, cells_Mrest, hClosed_Mrest, hUnion_M, hDisj_PM, hPart_Mrest, hDisj_fn⟩ :=
      hBuildMrest P_k cells_Pk hSub_Pk_M hPart_Pk
    have hDisj_Ofull_Mrest : Disjoint O_full M_rest := hDisj_fn O_full hOpen_Ofull hSub_Ofull_Pk
    obtain ⟨hClosed_Pk, _⟩ := hPartClosedAndReg hPart_Pk

    obtain ⟨D_act, D_rest, cells_act, cells_rest, hClosed_Dact, hClosed_Drest,
      hUnion_D, hDisj_D, hPart_act, hPart_rest, hDact_trim, hDrest_nO⟩ := hBuildDact k

    have hSext_in_sl : C.S_ext ⊆ chartSlice C.S_ext (-1) 1 := by
      intro x hx
      have hx1 : x 1 = 0 := hSext0 x hx
      have hproj : BraidClosure.mkR3 (x 0) 0 (x 2) = x := by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, hx1]
      exact ⟨hproj ▸ hx, by rw [hx1]; norm_num, by rw [hx1]; norm_num⟩

    have hPk_inv_props : ∀ y ∈ P_k,
        C.Ψ_inv y ∈ chartSlice C.S_trim 0 δ_sep ∧ C.Ψ (C.Ψ_inv y) = y := by
      rintro _ ⟨x, hx_sl, rfl⟩
      have hx_ext := hSub_sl_ext hx_sl
      have hinv : C.Ψ_inv (C.Ψ x) = x := hPL_C.2.2.2.2.1 x hx_ext
      exact ⟨by rw [hinv]; exact hx_sl, congrArg C.Ψ hinv⟩

    
    have hSub_Pk_extImg : P_k ⊆ C.Ψ '' chartSlice C.S_ext (-1) 1 :=
      Set.image_mono hSub_sl_ext
    have hPA_Ψinv_Pk : IsPiecewiseAffineMapOn P_k C.Ψ_inv :=
      hPA_restrict hPart_Pk hSub_Pk_extImg hPL_C.2.1
    let x0_M : R3 → ℝ := fun y => (C.Ψ_inv y) 0
    let x1_M : R3 → ℝ := fun y => (C.Ψ_inv y) 1
    let x2_M : R3 → ℝ := fun y => (C.Ψ_inv y) 2
    let x_foot : R3 → R3 := fun y => BraidClosure.mkR3 (x0_M y) 0 (x2_M y)
    let y_foot : R3 → R3 := fun y => C.Ψ (x_foot y)
    let c1_M : R3 → ℝ := fun y => Φ_hat k.val (y_foot y)
    let c2_M : R3 → ℝ := fun y => Φ_hat (k.val + 1) (y_foot y)
    let s'_M : R3 → ℝ := fun y => gTildeInv (-(1 / δ_sep) * x1_M y) (c1_M y) (c2_M y)
    let X_tau : R3 → R3 := fun y => BraidClosure.mkR3 (x0_M y) (δ_sep * (-s'_M y)) (x2_M y)
    let τ_k : R3 → R3 := fun y => if y ∈ P_k then C.Ψ (X_tau y) else y
    let β_next : R3 → R3 := fun y => β_k (τ_k y)

    have hMaps_xfoot : Set.MapsTo x_foot P_k C.S_trim :=
      fun y hy => (hPk_inv_props y hy).1.1
    have hMaps_xfoot_ext : Set.MapsTo x_foot P_k (chartSlice C.S_ext (-1) 1) :=
      fun _ hy => hSext_in_sl (hSub_trim_ext (hMaps_xfoot hy))
    have hMaps_yfoot : Set.MapsTo y_foot P_k M_side :=
      fun _ hy => hSys.2.2.2.2.2.2.2.1 (hTrim_surf _ (hMaps_xfoot hy))
    have hPA_xfoot : IsPiecewiseAffineMapOn P_k x_foot :=
      hPA_mkR3 (hPA_coord hPA_Ψinv_Pk 0) (hPA1_const hPart_Pk 0) (hPA_coord hPA_Ψinv_Pk 2)
    have hPA_yfoot : IsPiecewiseAffineMapOn P_k y_foot :=
      hTK.1 _ _ _ _ hPA_xfoot hMaps_xfoot_ext hPL_C.1
    have hPA1_s'M : IsPA1 P_k s'_M :=
      hPA1_gTildeInv (hPA1_smul (-(1 / δ_sep)) (hPA_coord hPA_Ψinv_Pk 1))
        (hPA1_comp hPA_yfoot hMaps_yfoot hPA1_Φk)
        (hPA1_comp hPA_yfoot hMaps_yfoot hPA1_Φk1)
    have hPA_Xtau : IsPiecewiseAffineMapOn P_k X_tau :=
      hPA_mkR3 (hPA_coord hPA_Ψinv_Pk 0)
        (hPA1_smul δ_sep (hPA1_neg hPA1_s'M))
        (hPA_coord hPA_Ψinv_Pk 2)

    have hMaps_Xtau_sl : Set.MapsTo X_tau P_k (chartSlice C.S_trim 0 δ_sep) := by
      intro y hy
      have hx_sl := (hPk_inv_props y hy).1
      obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord (y_foot y) (hMaps_yfoot hy)
      have hw_Icc : -(1 / δ_sep) * x1_M y ∈ Set.Icc (-1 : ℝ) 0 := by
        refine ⟨?_, ?_⟩
        · have : x1_M y ≤ δ_sep := hx_sl.2.2
          have hdiv : x1_M y / δ_sep ≤ 1 := (div_le_one hδ_pos).mpr this
          linarith [show -(1 / δ_sep) * x1_M y = -(x1_M y / δ_sep) by ring]
        · have : 0 ≤ x1_M y := hx_sl.2.1
          have hinv_nn : 0 ≤ 1 / δ_sep := le_of_lt (one_div_pos.mpr hδ_pos)
          nlinarith
      have hs_Icc := (hGTilde_props (c1_M y) (c2_M y) hc10 hc12 hc2h).2.2.2.2.2.2.2.1 _ hw_Icc
      refine ⟨?_, ?_, ?_⟩
      · have hproj : BraidClosure.mkR3 ((X_tau y) 0) 0 ((X_tau y) 2) = x_foot y := by
          ext i; fin_cases i <;> simp [X_tau, x_foot, BraidClosure.mkR3]
        rw [hproj]; exact hx_sl.1
      · simp [X_tau, BraidClosure.mkR3]; nlinarith [hs_Icc.2]
      · simp [X_tau, BraidClosure.mkR3]; nlinarith [hs_Icc.1]

    have hPA_ΨXtau : IsPiecewiseAffineMapOn P_k (fun y => C.Ψ (X_tau y)) :=
      hTK.1 _ _ _ _ hPA_Xtau (hMaps_Xtau_sl.mono_right hSub_sl_ext) hPL_C.1

    have hEqOn_tau_Pk : Set.EqOn τ_k (fun y => C.Ψ (X_tau y)) P_k := by
      intro y hy; dsimp only [τ_k]; exact if_pos hy

    have hTau_eq_Pk : ∀ y ∈ P_k, τ_k y = C.Ψ (X_tau y) :=
      fun y hy => hEqOn_tau_Pk hy

    have hEqOn_tau_Mrest : Set.EqOn τ_k (fun y => y) M_rest := by
      intro y hyR
      dsimp only [τ_k]
      split_ifs with hyP
      · obtain ⟨hx_sl, hΨx⟩ := hPk_inv_props y hyP
        have hy_nOfull : y ∉ O_full := Set.disjoint_right.mp hDisj_Ofull_Mrest hyR
        have hx_nOpen : C.Ψ_inv y ∉ chartOpenSlice C.S_fullOpen δ_sep :=
          fun hOpen => hy_nOfull ⟨C.Ψ_inv y, hOpen, hΨx⟩
        obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord (y_foot y) (hMaps_yfoot hyP)
        have hs_eq : s'_M y = -(1 / δ_sep) * x1_M y := by
          by_cases hx_full : x_foot y ∈ C.S_fullOpen
          · have hx1_ge : δ_sep ≤ x1_M y := by
              by_contra hlt; push_neg at hlt
              exact hx_nOpen ⟨hx_full, abs_lt.mpr ⟨by linarith [hx_sl.2.1], hlt⟩⟩
            have hx1_eq : x1_M y = δ_sep := le_antisymm hx_sl.2.2 hx1_ge
            have hw_eq : -(1 / δ_sep) * x1_M y = -1 := by
              dsimp [x1_M] at hx1_eq ⊢; rw [hx1_eq]; field_simp [hδ_ne]
            dsimp only [s'_M]; rw [hw_eq]
            exact (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.2.1 (-1) (by norm_num)
          · have hc_eq : c2_M y = c1_M y :=
              hCeil_collar_rim (x_foot y) ⟨hx_sl.1, hx_full⟩
            exact (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.1 hc_eq.symm _
        have hX_eq : X_tau y = C.Ψ_inv y := by
          ext i; fin_cases i
          · simp [X_tau, x0_M, BraidClosure.mkR3]
          · simp only [X_tau, BraidClosure.mkR3]
            change δ_sep * (-s'_M y) = (C.Ψ_inv y) 1
            rw [hs_eq]; dsimp only [x1_M]; field_simp [hδ_ne]
          · simp [X_tau, x2_M, BraidClosure.mkR3]
        rw [hX_eq, hΨx]
      · rfl

    have hPA_tau : IsPiecewiseAffineMapOn M_side τ_k := by
      rw [hUnion_M]
      exact hTK.2.1 P_k M_rest τ_k (fun y => C.Ψ (X_tau y)) (fun y => y)
        hClosed_Pk hClosed_Mrest hDisj_PM hPA_ΨXtau (hPA_id hPart_Mrest)
        hEqOn_tau_Pk hEqOn_tau_Mrest

    have hTau_Pk_iff : ∀ y ∈ M_side, τ_k y ∈ P_k ↔ y ∈ P_k := by
      intro y _
      dsimp only [τ_k]
      split_ifs with hyP
      · exact ⟨fun _ => hyP, fun _ => ⟨X_tau y, hMaps_Xtau_sl hyP, rfl⟩⟩
      · exact ⟨fun h => absurd h hyP, fun h => absurd h hyP⟩

    have hMaps_tau : Set.MapsTo τ_k M_side M_side := by
      intro y hyM
      dsimp only [τ_k]
      split_ifs with hyP
      · exact hSub_Pk_M ⟨X_tau y, hMaps_Xtau_sl hyP, rfl⟩
      · exact hyM

    have hInj_tau : Set.InjOn τ_k M_side := by
      intro y₁ hy₁ y₂ hy₂ hEq
      by_cases hy₁P : y₁ ∈ P_k
      · have hy₂P : y₂ ∈ P_k := (hTau_Pk_iff y₂ hy₂).mp (hEq ▸ (hTau_Pk_iff y₁ hy₁).mpr hy₁P)
        rw [hTau_eq_Pk y₁ hy₁P, hTau_eq_Pk y₂ hy₂P] at hEq
        have hX₁_ext := hSub_sl_ext (hMaps_Xtau_sl hy₁P)
        have hX₂_ext := hSub_sl_ext (hMaps_Xtau_sl hy₂P)
        have hX_eq : X_tau y₁ = X_tau y₂ := by
          calc X_tau y₁ = C.Ψ_inv (C.Ψ (X_tau y₁)) := (hPL_C.2.2.2.2.1 _ hX₁_ext).symm
            _ = C.Ψ_inv (C.Ψ (X_tau y₂)) := by rw [hEq]
            _ = X_tau y₂ := hPL_C.2.2.2.2.1 _ hX₂_ext
        have hx0_eq : x0_M y₁ = x0_M y₂ := by
          simpa [X_tau, BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) hX_eq
        have hx2_eq : x2_M y₁ = x2_M y₂ := by
          simpa [X_tau, BraidClosure.mkR3] using congrArg (fun v : R3 => v 2) hX_eq
        have hyf_eq : y_foot y₁ = y_foot y₂ := by
          dsimp only [y_foot, x_foot]; rw [hx0_eq, hx2_eq]
        have hc1_eq : c1_M y₁ = c1_M y₂ := by dsimp [c1_M]; rw [hyf_eq]
        have hc2_eq : c2_M y₁ = c2_M y₂ := by dsimp [c2_M]; rw [hyf_eq]
        have hs'_eq : s'_M y₁ = s'_M y₂ := by
          have h1 := congrArg (fun v : R3 => v 1) hX_eq
          simp only [X_tau, BraidClosure.mkR3] at h1
          have : -s'_M y₁ = -s'_M y₂ := mul_left_cancel₀ hδ_ne h1
          linarith
        obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord (y_foot y₁) (hMaps_yfoot hy₁P)
        have hgT := (hGTilde_props (c1_M y₁) (c2_M y₁) hc10 hc12 hc2h).2.1
        have hw_eq : -(1 / δ_sep) * x1_M y₁ = -(1 / δ_sep) * x1_M y₂ := by
          calc -(1 / δ_sep) * x1_M y₁ = gTilde (s'_M y₁) (c1_M y₁) (c2_M y₁) := (hgT _).symm
            _ = gTilde (s'_M y₂) (c1_M y₂) (c2_M y₂) := by rw [hs'_eq, hc1_eq, hc2_eq]
            _ = -(1 / δ_sep) * x1_M y₂ :=
                (hGTilde_props (c1_M y₂) (c2_M y₂) (hc1_eq ▸ hc10)
                  (hc1_eq ▸ hc2_eq ▸ hc12) (hc2_eq ▸ hc2h)).2.1 _
        have hx1_eq : x1_M y₁ = x1_M y₂ :=
          mul_left_cancel₀ (neg_ne_zero.mpr (one_div_ne_zero hδ_ne)) hw_eq
        have hinv_eq : C.Ψ_inv y₁ = C.Ψ_inv y₂ := by
          ext i; fin_cases i
          · exact hx0_eq
          · exact hx1_eq
          · exact hx2_eq
        calc y₁ = C.Ψ (C.Ψ_inv y₁) := (hPk_inv_props y₁ hy₁P).2.symm
          _ = C.Ψ (C.Ψ_inv y₂) := by rw [hinv_eq]
          _ = y₂ := (hPk_inv_props y₂ hy₂P).2
      · have hy₂nP : y₂ ∉ P_k := fun hy₂P =>
          hy₁P ((hTau_Pk_iff y₁ hy₁).mp (hEq.symm ▸ (hTau_Pk_iff y₂ hy₂).mpr hy₂P))
        dsimp only [τ_k] at hEq
        rwa [if_neg hy₁P, if_neg hy₂nP] at hEq

    have hPA_βnext : IsPiecewiseAffineMapOn M_side β_next :=
      hTK.1 _ _ _ _ hPA_tau hMaps_tau hPA_βk
    have hMaps_βnext : Set.MapsTo β_next M_side M_side := hMaps_βk.comp hMaps_tau
    have hInj_βnext : Set.InjOn β_next M_side := hInj_βk.comp hInj_tau hMaps_tau

    
    let c1_P : R3 → ℝ := fun u => Φ_hat k.val (piSigma u)
    let c2_P : R3 → ℝ := fun u => Φ_hat (k.val + 1) (piSigma u)
    let σ_k : R3 → ℝ := fun u => gTildeInv (u 1) (c1_P u) (c2_P u)

    have hPA1_σ : IsPA1 annPrismMax σ_k :=
      hPA1_gTildeInv (hPA1_coord hPart_prism 1)
        (hPA1_comp hPA_piSigma hPiSigma_in_M hPA1_Φk)
        (hPA1_comp hPA_piSigma hPiSigma_in_M hPA1_Φk1)

    have hSub_Dact : D_act ⊆ annPrismMax := fun u hu => hUnion_D ▸ Or.inl hu
    have hSub_Drest : D_rest ⊆ annPrismMax := fun u hu => hUnion_D ▸ Or.inr hu

    have hPA1_σ_act : IsPA1 D_act σ_k := hPA_restrict hPart_act hSub_Dact hPA1_σ
    have hMono_σ_act : ∀ u₁ ∈ D_act, ∀ u₂ ∈ D_act,
        u₁ 0 = u₂ 0 → u₁ 2 = u₂ 2 → u₁ 1 < u₂ 1 → σ_k u₁ < σ_k u₂ := by
      intro u₁ hu₁ u₂ _ h0 h2 h1lt
      have hpi_eq : piSigma u₁ = piSigma u₂ := by dsimp [piSigma]; rw [h0, h2]
      obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord (piSigma u₁) (hPiSigma_in_M (hSub_Dact hu₁))
      have hLip := (hGTilde_props (c1_P u₁) (c2_P u₁) hc10 hc12 hc2h).2.2.1
        (u₁ 1) (u₂ 1) (le_of_lt h1lt)
      dsimp only [σ_k, c1_P, c2_P]
      rw [← hpi_eq]
      linarith [hLip.1]

    obtain ⟨E_pos, E_neg, cells_pos, cells_neg, hClosed_Epos, hClosed_Eneg,
      hUnion_E, hDisj_E, hPart_pos, hPart_neg, hPos_sign, hNeg_sign⟩ :=
      hSignSplit D_act σ_k hPA1_σ_act hMono_σ_act

    have hSub_Epos_act : E_pos ⊆ D_act := fun _ hu => hUnion_E ▸ Or.inl hu
    have hSub_Eneg_act : E_neg ⊆ D_act := fun _ hu => hUnion_E ▸ Or.inr hu
    have hSub_Epos_pr : E_pos ⊆ annPrismMax := hSub_Epos_act.trans hSub_Dact
    have hSub_Eneg_pr : E_neg ⊆ annPrismMax := hSub_Eneg_act.trans hSub_Dact

    have hσ_bounds : ∀ u ∈ annPrismMax, σ_k u ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 2) := by
      intro u hu
      obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord (piSigma u) (hPiSigma_in_M hu)
      exact (hGTilde_props (c1_P u) (c2_P u) hc10 hc12 hc2h).2.2.2.2.2.2.2.2.1
        (u 1) ⟨hu.2.1, hu.2.2⟩

    let u_pos_pt : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) (σ_k u) (u 2)
    let α_pos : R3 → R3 := fun u => α_k (u_pos_pt u)
    let x_inv_pi : R3 → R3 := fun u => C.Ψ_inv (piSigma u)
    let X_neg : R3 → R3 := fun u =>
      BraidClosure.mkR3 ((x_inv_pi u) 0) (δ_sep * (-σ_k u)) ((x_inv_pi u) 2)
    let α_neg : R3 → R3 := fun u => β_k (C.Ψ (X_neg u))
    let α_next : R3 → R3 := fun u => if u ∈ D_act ∧ σ_k u < 0 then α_neg u else α_pos u

    have hDact_inv_props : ∀ u ∈ D_act,
        x_inv_pi u ∈ C.S_trim ∧ (x_inv_pi u) 1 = 0 ∧ C.Ψ (x_inv_pi u) = piSigma u := by
      intro u huA
      rcases hDact_trim u huA with ⟨x₀, hx₀_trim, hΨx₀⟩
      have hx₀_ext : x₀ ∈ chartSlice C.S_ext (-1) 1 :=
        hSext_in_sl (hSub_trim_ext hx₀_trim)
      have hinv : x_inv_pi u = x₀ := by
        dsimp only [x_inv_pi]; rw [← hΨx₀]
        exact hPL_C.2.2.2.2.1 x₀ hx₀_ext
      exact ⟨hinv ▸ hx₀_trim, hinv ▸ hSext0 x₀ (hSub_trim_ext hx₀_trim), hinv ▸ hΨx₀⟩

    have hMaps_Xneg_sl : ∀ u ∈ D_act, σ_k u ≤ 0 → X_neg u ∈ chartSlice C.S_trim 0 δ_sep := by
      intro u huA hσ_le
      obtain ⟨hx_trim, hx_1_0, _⟩ := hDact_inv_props u huA
      have hσ_ge := (hσ_bounds u (hSub_Dact huA)).1
      refine ⟨?_, ?_, ?_⟩
      · have hproj : BraidClosure.mkR3 ((X_neg u) 0) 0 ((X_neg u) 2) = x_inv_pi u := by
          ext i; fin_cases i <;> simp [X_neg, BraidClosure.mkR3, hx_1_0]
        rwa [hproj]
      · simp [X_neg, BraidClosure.mkR3]; nlinarith
      · simp [X_neg, BraidClosure.mkR3]; nlinarith

    have hMaps_upos : ∀ u ∈ annPrismMax, 0 ≤ σ_k u → u_pos_pt u ∈ annPrismMax := by
      intro u hu hσ0
      have hσh := (hσ_bounds u hu).2
      refine ⟨?_, ?_, ?_⟩
      · have hproj : BraidClosure.mkR3 ((u_pos_pt u) 0) 0 ((u_pos_pt u) 2) =
            BraidClosure.mkR3 (u 0) 0 (u 2) := by
          ext i; fin_cases i <;> simp [u_pos_pt, BraidClosure.mkR3]
        rw [hproj]; exact hu.1
      · simpa [u_pos_pt, BraidClosure.mkR3] using hσ0
      · simpa [u_pos_pt, BraidClosure.mkR3] using hσh

    have hPA_αpos_Epos : IsPiecewiseAffineMapOn E_pos α_pos := by
      have hPA_upt : IsPiecewiseAffineMapOn E_pos u_pos_pt :=
        hPA_mkR3 (hPA1_coord hPart_pos 0)
          (hPA_restrict hPart_pos hSub_Epos_pr hPA1_σ)
          (hPA1_coord hPart_pos 2)
      exact hTK.1 _ _ _ _ hPA_upt (fun u hu => hMaps_upos u (hSub_Epos_pr hu) (hPos_sign u hu)) hPA_αk
    have hPA_αneg_Eneg : IsPiecewiseAffineMapOn E_neg α_neg := by
      have hPA_pi_neg : IsPiecewiseAffineMapOn E_neg piSigma :=
        hPA_restrict hPart_neg hSub_Eneg_pr hPA_piSigma
      have hMaps_pi_neg : Set.MapsTo piSigma E_neg (C.Ψ '' chartSlice C.S_ext (-1) 1) := by
        intro u hu
        rcases hDact_trim u (hSub_Eneg_act hu) with ⟨x₀, hx₀, hΨ⟩
        exact ⟨x₀, hSext_in_sl (hSub_trim_ext hx₀), hΨ⟩
      have hPA_xinv_neg : IsPiecewiseAffineMapOn E_neg x_inv_pi :=
        hTK.1 _ _ _ _ hPA_pi_neg hMaps_pi_neg hPL_C.2.1
      have hPA_Xneg : IsPiecewiseAffineMapOn E_neg X_neg :=
        hPA_mkR3 (hPA_coord hPA_xinv_neg 0)
          (hPA1_smul δ_sep (hPA1_neg (hPA_restrict hPart_neg hSub_Eneg_pr hPA1_σ)))
          (hPA_coord hPA_xinv_neg 2)
      have hMaps_Xneg_ext : Set.MapsTo X_neg E_neg (chartSlice C.S_ext (-1) 1) :=
        fun u hu => hSub_sl_ext (hMaps_Xneg_sl u (hSub_Eneg_act hu) (hNeg_sign u hu))
      have hPA_ΨXneg : IsPiecewiseAffineMapOn E_neg (fun u => C.Ψ (X_neg u)) :=
        hTK.1 _ _ _ _ hPA_Xneg hMaps_Xneg_ext hPL_C.1
      have hMaps_ΨXneg_M : Set.MapsTo (fun u => C.Ψ (X_neg u)) E_neg M_side :=
        fun u hu => hSub_Pk_M ⟨X_neg u, hMaps_Xneg_sl u (hSub_Eneg_act hu) (hNeg_sign u hu), rfl⟩
      exact hTK.1 _ _ _ _ hPA_ΨXneg hMaps_ΨXneg_M hPA_βk

    have hDrest_σ_id : ∀ u ∈ D_rest, c2_P u = c1_P u ∧ σ_k u = u 1 := by
      intro u huR
      have hu_pr := hSub_Drest huR
      have hc_eq : c2_P u = c1_P u :=
        hCeil_out_Omid (piSigma u) ⟨hPiSigma_in_surf u hu_pr, hDrest_nO u huR⟩
      obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord (piSigma u) (hPiSigma_in_M hu_pr)
      exact ⟨hc_eq, (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.1 hc_eq.symm (u 1)⟩

    have hNeg_implies_Dact : ∀ u ∈ annPrismMax, σ_k u < 0 → u ∈ D_act := by
      intro u hu hlt
      rcases (hUnion_D ▸ hu : u ∈ D_act ∪ D_rest) with huA | huR
      · exact huA
      · exfalso
        have hσ_eq := (hDrest_σ_id u huR).2
        linarith [hu.2.1]

    have hαnext_branch : ∀ u ∈ annPrismMax,
        α_next u = if σ_k u < 0 then α_neg u else α_pos u := by
      intro u hu
      dsimp only [α_next]
      by_cases hlt : σ_k u < 0
      · rw [if_pos ⟨hNeg_implies_Dact u hu hlt, hlt⟩, if_pos hlt]
      · rw [if_neg (fun h => hlt h.2), if_neg hlt]

    have hEqOn_Epos : Set.EqOn α_next α_pos E_pos := by
      intro u huP
      rw [hαnext_branch u (hSub_Epos_pr huP), if_neg (not_lt.mpr (hPos_sign u huP))]

    have hEqOn_Eneg : Set.EqOn α_next α_neg E_neg := by
      intro u huN
      have huA := hSub_Eneg_act huN
      have hu_pr := hSub_Dact huA
      rw [hαnext_branch u hu_pr]
      rcases lt_or_eq_of_le (hNeg_sign u huN) with hlt | hzero
      · exact if_pos hlt
      · rw [if_neg (by linarith)]
        obtain ⟨_, hx1_0, hΨx⟩ := hDact_inv_props u huA
        have hX0 : X_neg u = x_inv_pi u := by
          ext i; fin_cases i <;> simp [X_neg, BraidClosure.mkR3, hzero, hx1_0]
        have hu_pt0 : u_pos_pt u ∈ annPrismMax ∧ (u_pos_pt u) 1 = 0 := by
          refine ⟨hMaps_upos u hu_pr (le_of_eq hzero.symm), ?_⟩
          simp [u_pos_pt, BraidClosure.mkR3, hzero]
        have hpi_upt : piSigma (u_pos_pt u) = piSigma u := by
          dsimp [piSigma, u_pos_pt]; simp [BraidClosure.mkR3]
        dsimp only [α_pos, α_neg]
        rw [hBot_αk (u_pos_pt u) hu_pt0.1 hu_pt0.2, hpi_upt, hX0, hΨx]

    have hEqOn_Drest : Set.EqOn α_next α_k D_rest := by
      intro u huR
      have hu_pr := hSub_Drest huR
      have hσ_eq := (hDrest_σ_id u huR).2
      rw [hαnext_branch u hu_pr, if_neg (by linarith [hu_pr.2.1])]
      have hupt_id : u_pos_pt u = u := by
        ext i; fin_cases i <;> simp [u_pos_pt, BraidClosure.mkR3, hσ_eq]
      dsimp only [α_pos]; rw [hupt_id]

    have hPA_αnext_Dact : IsPiecewiseAffineMapOn D_act α_next := by
      rw [hUnion_E]
      exact hTK.2.1 E_pos E_neg α_next α_pos α_neg
        hClosed_Epos hClosed_Eneg hDisj_E hPA_αpos_Epos hPA_αneg_Eneg
        hEqOn_Epos hEqOn_Eneg

    have hPA_αnext : IsPiecewiseAffineMapOn annPrismMax α_next := by
      rw [hUnion_D]
      exact hTK.2.1 D_act D_rest α_next α_next α_k
        hClosed_Dact hClosed_Drest hDisj_D hPA_αnext_Dact
        (hPA_restrict hPart_rest hSub_Drest hPA_αk)
        (Set.eqOn_refl _ _) hEqOn_Drest

    have hMaps_αnext : Set.MapsTo α_next annPrismMax M_side := by
      intro u hu
      rw [hαnext_branch u hu]
      split_ifs with hlt
      · have huA := hNeg_implies_Dact u hu hlt
        exact hMaps_βk (hSub_Pk_M ⟨X_neg u, hMaps_Xneg_sl u huA (le_of_lt hlt), rfl⟩)
      · exact hMaps_αk (hMaps_upos u hu (not_lt.mp hlt))

    
    have hCeil_next : ∀ u ∈ annPrismMax, c2_P u ≤ u 1 → α_next u = piSigma u := by
      intro u hu hge_c2
      obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord (piSigma u) (hPiSigma_in_M hu)
      have hc1_le_σ : c1_P u ≤ σ_k u :=
        (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.2.2.1 (u 1) hge_c2
      have hσ_nn : 0 ≤ σ_k u := le_trans hc10 hc1_le_σ
      rw [hαnext_branch u hu, if_neg (not_lt.mpr hσ_nn)]
      have hpi_upt : piSigma (u_pos_pt u) = piSigma u := by
        dsimp [piSigma, u_pos_pt]; simp [BraidClosure.mkR3]
      have h_upt_1 : (u_pos_pt u) 1 = σ_k u := by simp [u_pos_pt, BraidClosure.mkR3]
      dsimp only [α_pos]
      rw [hCeil_αk (u_pos_pt u) (hMaps_upos u hu hσ_nn) (by rw [hpi_upt, h_upt_1]; exact hc1_le_σ),
          hpi_upt]

    have hBot_next : ∀ u ∈ annPrismMax, u 1 = 0 → α_next u = β_next (piSigma u) := by
      intro u hu hu1_0
      let y₀ := piSigma u
      have hy₀_surf : y₀ ∈ f_ann '' annModelMid := hPiSigma_in_surf u hu
      have hy₀_M : y₀ ∈ M_side := hPiSigma_in_M hu
      obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord y₀ hy₀_M
      have hσ_le0 : σ_k u ≤ 0 := by
        dsimp only [σ_k]; rw [hu1_0]
        exact (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.2.2.2.2.2.2.1
      by_cases hy₀P : y₀ ∈ P_k
      · obtain ⟨hx_sl, hΨx⟩ := hPk_inv_props y₀ hy₀P
        have hx1_0 : (C.Ψ_inv y₀) 1 = 0 :=
          hSurf_x1_0 (C.Ψ_inv y₀) (hSub_sl_ext hx_sl) (hΨx.symm ▸ hy₀_surf)
        have hxfoot_eq : x_foot y₀ = C.Ψ_inv y₀ := by
          ext i; fin_cases i <;> simp [x_foot, x0_M, x2_M, BraidClosure.mkR3, hx1_0]
        have hyfoot_eq : y_foot y₀ = y₀ := by dsimp [y_foot]; rw [hxfoot_eq, hΨx]
        have hs'_eq : s'_M y₀ = σ_k u := by
          dsimp only [s'_M, x1_M, c1_M, c2_M, σ_k, c1_P, c2_P]
          rw [hx1_0, mul_zero, hu1_0, hyfoot_eq]
        have hXtau_eq : X_tau y₀ = X_neg u := by
          ext i; fin_cases i <;> simp [X_tau, X_neg, x0_M, x2_M, x_inv_pi, y₀,
            BraidClosure.mkR3, hs'_eq]
        have hβ_eq : β_next y₀ = α_neg u := by
          dsimp only [β_next, α_neg]; rw [hTau_eq_Pk y₀ hy₀P, hXtau_eq]
        rw [hβ_eq, hαnext_branch u hu]
        rcases lt_or_eq_of_le hσ_le0 with hlt | hzero
        · exact if_pos hlt
        · rw [if_neg (by linarith)]
          have hX0 : X_neg u = C.Ψ_inv y₀ := by
            ext i; fin_cases i <;> simp [X_neg, x_inv_pi, y₀, BraidClosure.mkR3, hzero, hx1_0]
          have hupt_u : u_pos_pt u = u := by
            ext i; fin_cases i <;> simp [u_pos_pt, BraidClosure.mkR3, hzero, hu1_0]
          dsimp only [α_pos, α_neg]
          rw [hupt_u, hBot_αk u hu hu1_0, hX0, hΨx]
      · have hy₀_nOmid : y₀ ∉ O_mid := by
          intro hyO
          rcases hyO with ⟨x, ⟨hx_m, hx1⟩, hΨ⟩
          exact hy₀P (hSub_Ofull_Pk ⟨⟨x, ⟨hSub_mid_full hx_m, hx1⟩, hΨ⟩, hy₀_M⟩)
        have hc_eq : c2_P u = c1_P u := hCeil_out_Omid y₀ ⟨hy₀_surf, hy₀_nOmid⟩
        have hσ0 : σ_k u = 0 := by
          dsimp only [σ_k]; rw [hu1_0]
          exact (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.1 hc_eq.symm 0
        rw [hαnext_branch u hu, if_neg (by linarith)]
        have hupt_u : u_pos_pt u = u := by
          ext i; fin_cases i <;> simp [u_pos_pt, BraidClosure.mkR3, hσ0, hu1_0]
        dsimp only [α_pos, β_next, τ_k]
        rw [hupt_u, if_neg hy₀P, hBot_αk u hu hu1_0]

    have hCross_next : ∀ u ∈ prismSubDom (Φ_hat (k.val + 1)), ∀ y ∈ M_side,
        α_next u = β_next y → u 1 = 0 ∧ y = piSigma u := by
      rintro u ⟨hu, hu1_le_c2⟩ y hyM hEq
      let y₀ := piSigma u
      have hy₀_surf : y₀ ∈ f_ann '' annModelMid := hPiSigma_in_surf u hu
      have hy₀_M : y₀ ∈ M_side := hPiSigma_in_M hu
      obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord y₀ hy₀_M
      rw [hαnext_branch u hu] at hEq
      rcases lt_or_ge (σ_k u) 0 with hlt | hnn
      · rw [if_pos hlt] at hEq
        have huA := hNeg_implies_Dact u hu hlt
        obtain ⟨hx0_trim, hx0_1, hΨx0⟩ := hDact_inv_props u huA
        have hXneg_sl := hMaps_Xneg_sl u huA (le_of_lt hlt)
        have hΨX_M : C.Ψ (X_neg u) ∈ M_side := hSub_Pk_M ⟨X_neg u, hXneg_sl, rfl⟩
        have hτ_eq : C.Ψ (X_neg u) = τ_k y := hInj_βk hΨX_M (hMaps_tau hyM) hEq
        have hyP : y ∈ P_k :=
          (hTau_Pk_iff y hyM).mp (hτ_eq ▸ ⟨X_neg u, hXneg_sl, rfl⟩)
        rw [hTau_eq_Pk y hyP] at hτ_eq
        have hX_eq : X_neg u = X_tau y := by
          calc X_neg u = C.Ψ_inv (C.Ψ (X_neg u)) :=
                (hPL_C.2.2.2.2.1 _ (hSub_sl_ext hXneg_sl)).symm
            _ = C.Ψ_inv (C.Ψ (X_tau y)) := by rw [hτ_eq]
            _ = X_tau y := hPL_C.2.2.2.2.1 _ (hSub_sl_ext (hMaps_Xtau_sl hyP))
        have hx0_eq : (x_inv_pi u) 0 = x0_M y := by
          simpa [X_neg, X_tau, BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) hX_eq
        have hx2_eq : (x_inv_pi u) 2 = x2_M y := by
          simpa [X_neg, X_tau, BraidClosure.mkR3] using congrArg (fun v : R3 => v 2) hX_eq
        have hxfoot_eq : x_foot y = x_inv_pi u := by
          ext i; fin_cases i <;> simp [x_foot, BraidClosure.mkR3, hx0_eq, hx2_eq, hx0_1]
        have hyfoot_eq : y_foot y = y₀ := by dsimp [y_foot]; rw [hxfoot_eq, hΨx0]
        have hs_eq : σ_k u = s'_M y := by
          have h1 := congrArg (fun v : R3 => v 1) hX_eq
          simp only [X_neg, X_tau, BraidClosure.mkR3] at h1
          have : -σ_k u = -s'_M y := mul_left_cancel₀ hδ_ne h1
          linarith
        dsimp only [s'_M, c1_M, c2_M] at hs_eq
        rw [hyfoot_eq] at hs_eq
        have hgT := (hGTilde_props (c1_P u) (c2_P u) hc10 hc12 hc2h).2.1
        have hu1_eq : u 1 = -(1 / δ_sep) * x1_M y := by
          calc u 1 = gTilde (σ_k u) (c1_P u) (c2_P u) := (hgT _).symm
            _ = gTilde (gTildeInv (-(1 / δ_sep) * x1_M y) (c1_P u) (c2_P u))
                  (c1_P u) (c2_P u) := by rw [hs_eq]
            _ = -(1 / δ_sep) * x1_M y := hgT _
        have hx1_nn : 0 ≤ x1_M y := (hPk_inv_props y hyP).1.2.1
        have hw_np : -(1 / δ_sep) * x1_M y ≤ 0 := by
          have : 0 ≤ 1 / δ_sep := le_of_lt (one_div_pos.mpr hδ_pos)
          nlinarith
        have hu1_0 : u 1 = 0 := le_antisymm (hu1_eq ▸ hw_np) hu.2.1
        have hx1_0 : x1_M y = 0 :=
          mul_eq_zero.mp (hu1_eq.symm.trans hu1_0) |>.resolve_left
            (neg_ne_zero.mpr (one_div_ne_zero hδ_ne))
        have hinv_eq : C.Ψ_inv y = x_inv_pi u := by
          ext i; fin_cases i
          · exact hx0_eq.symm
          · change x1_M y = (x_inv_pi u) 1; rw [hx1_0, hx0_1]
          · exact hx2_eq.symm
        refine ⟨hu1_0, ?_⟩
        calc y = C.Ψ (C.Ψ_inv y) := (hPk_inv_props y hyP).2.symm
          _ = C.Ψ (x_inv_pi u) := by rw [hinv_eq]
          _ = y₀ := hΨx0
      · rw [if_neg (not_lt.mpr hnn)] at hEq
        have hσ_le_c1 : σ_k u ≤ c1_P u :=
          (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.2.2.2.1 (u 1) hu1_le_c2
        have hpi_upt : piSigma (u_pos_pt u) = y₀ := by
          dsimp [piSigma, u_pos_pt, y₀]; simp [BraidClosure.mkR3]
        have hupt_dom : u_pos_pt u ∈ prismSubDom (Φ_hat k.val) := by
          refine ⟨hMaps_upos u hu hnn, ?_⟩
          rw [hpi_upt]; simpa [u_pos_pt, BraidClosure.mkR3] using hσ_le_c1
        obtain ⟨hupt1_0, hτy_eq⟩ := hCross_k (u_pos_pt u) hupt_dom (τ_k y) (hMaps_tau hyM) hEq
        have hσ0 : σ_k u = 0 := by simpa [u_pos_pt, BraidClosure.mkR3] using hupt1_0
        rw [hpi_upt] at hτy_eq
        by_cases hc_eq : c2_P u = c1_P u
        · have hu1_0 : u 1 = 0 := by
            have := (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.1 hc_eq.symm (u 1)
            linarith
          have hτ_y₀ : τ_k y₀ = y₀ := by
            by_cases hy₀P : y₀ ∈ P_k
            · obtain ⟨hx_sl, hΨx⟩ := hPk_inv_props y₀ hy₀P
              have hx1_0 : (C.Ψ_inv y₀) 1 = 0 :=
                hSurf_x1_0 _ (hSub_sl_ext hx_sl) (hΨx.symm ▸ hy₀_surf)
              have hxfoot_eq : x_foot y₀ = C.Ψ_inv y₀ := by
                ext i; fin_cases i <;> simp [x_foot, x0_M, x2_M, BraidClosure.mkR3, hx1_0]
              have hyfoot_eq : y_foot y₀ = y₀ := by dsimp [y_foot]; rw [hxfoot_eq, hΨx]
              have hs'_0 : s'_M y₀ = 0 := by
                dsimp only [s'_M, x1_M, c1_M, c2_M]
                rw [hx1_0, mul_zero, hyfoot_eq]
                exact (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.1 hc_eq.symm 0
              have hX_id : X_tau y₀ = C.Ψ_inv y₀ := by
                ext i; fin_cases i <;> simp [X_tau, x0_M, x2_M, BraidClosure.mkR3, hs'_0, hx1_0]
              rw [hTau_eq_Pk y₀ hy₀P, hX_id, hΨx]
            · dsimp only [τ_k]; exact if_neg hy₀P
          exact ⟨hu1_0, hInj_tau hyM hy₀_M (hτy_eq.trans hτ_y₀.symm)⟩
        · have hy₀_Omid : y₀ ∈ O_mid := by
            by_contra hnO; exact hc_eq (hCeil_out_Omid y₀ ⟨hy₀_surf, hnO⟩)
          have hy₀_Ofull : y₀ ∈ O_full := by
            rcases hy₀_Omid with ⟨x, ⟨hx_m, hx1⟩, hΨ⟩
            exact ⟨x, ⟨hSub_mid_full hx_m, hx1⟩, hΨ⟩
          have hy₀P : y₀ ∈ P_k := hSub_Ofull_Pk ⟨hy₀_Ofull, hy₀_M⟩
          have hyP : y ∈ P_k := (hTau_Pk_iff y hyM).mp (hτy_eq ▸ hy₀P)
          obtain ⟨hx0_sl, hΨx0⟩ := hPk_inv_props y₀ hy₀P
          have hx0_1 : (C.Ψ_inv y₀) 1 = 0 :=
            hSurf_x1_0 _ (hSub_sl_ext hx0_sl) (hΨx0.symm ▸ hy₀_surf)
          rw [hTau_eq_Pk y hyP, ← hΨx0] at hτy_eq
          have hX_eq : X_tau y = C.Ψ_inv y₀ := by
            calc X_tau y = C.Ψ_inv (C.Ψ (X_tau y)) :=
                  (hPL_C.2.2.2.2.1 _ (hSub_sl_ext (hMaps_Xtau_sl hyP))).symm
              _ = C.Ψ_inv (C.Ψ (C.Ψ_inv y₀)) := by rw [hτy_eq]
              _ = C.Ψ_inv y₀ := hPL_C.2.2.2.2.1 _ (hSub_sl_ext hx0_sl)
          have hx0_eq : x0_M y = (C.Ψ_inv y₀) 0 := by
            simpa [X_tau, BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) hX_eq
          have hx2_eq : x2_M y = (C.Ψ_inv y₀) 2 := by
            simpa [X_tau, BraidClosure.mkR3] using congrArg (fun v : R3 => v 2) hX_eq
          have hxfoot_eq : x_foot y = C.Ψ_inv y₀ := by
            ext i; fin_cases i <;> simp [x_foot, BraidClosure.mkR3, hx0_eq, hx2_eq, hx0_1]
          have hyfoot_eq : y_foot y = y₀ := by dsimp [y_foot]; rw [hxfoot_eq, hΨx0]
          have hs'_0 : s'_M y = 0 := by
            have h1 := congrArg (fun v : R3 => v 1) hX_eq
            simp only [X_tau, BraidClosure.mkR3, hx0_1] at h1
            have : -s'_M y = 0 := mul_eq_zero.mp h1 |>.resolve_left hδ_ne
            linarith
          dsimp only [s'_M, c1_M, c2_M] at hs'_0
          rw [hyfoot_eq] at hs'_0
          have hgT := (hGTilde_props (c1_P u) (c2_P u) hc10 hc12 hc2h)
          have hw_eq : -(1 / δ_sep) * x1_M y = gTilde 0 (c1_P u) (c2_P u) := by
            calc -(1 / δ_sep) * x1_M y =
                  gTilde (gTildeInv (-(1 / δ_sep) * x1_M y) (c1_P u) (c2_P u))
                    (c1_P u) (c2_P u) := (hgT.2.1 _).symm
              _ = gTilde 0 (c1_P u) (c2_P u) := by rw [hs'_0]
          have hx1_nn : 0 ≤ x1_M y := (hPk_inv_props y hyP).1.2.1
          have hw_np : -(1 / δ_sep) * x1_M y ≤ 0 := by
            have : 0 ≤ 1 / δ_sep := le_of_lt (one_div_pos.mpr hδ_pos)
            nlinarith
          have hg0_nn : 0 ≤ gTilde 0 (c1_P u) (c2_P u) := hgT.2.2.2.2.2.2.2.2.2.2
          have hg0_eq0 : gTilde 0 (c1_P u) (c2_P u) = 0 := le_antisymm (hw_eq ▸ hw_np) hg0_nn
          have hw_eq0 : -(1 / δ_sep) * x1_M y = 0 := hw_eq.trans hg0_eq0
          have hx1_0 : x1_M y = 0 :=
            mul_eq_zero.mp hw_eq0 |>.resolve_left (neg_ne_zero.mpr (one_div_ne_zero hδ_ne))
          have hu1_0 : u 1 = 0 := by
            calc u 1 = gTilde (σ_k u) (c1_P u) (c2_P u) := (hgT.2.1 _).symm
              _ = gTilde 0 (c1_P u) (c2_P u) := by rw [hσ0]
              _ = 0 := hg0_eq0
          have hinv_eq : C.Ψ_inv y = C.Ψ_inv y₀ := by
            ext i; fin_cases i
            · exact hx0_eq
            · change x1_M y = (C.Ψ_inv y₀) 1; rw [hx1_0, hx0_1]
            · exact hx2_eq
          refine ⟨hu1_0, ?_⟩
          calc y = C.Ψ (C.Ψ_inv y) := (hPk_inv_props y hyP).2.symm
            _ = C.Ψ (C.Ψ_inv y₀) := by rw [hinv_eq]
            _ = y₀ := hΨx0

    have hNoPosNeg : ∀ u₁ ∈ prismSubDom (Φ_hat (k.val + 1)), ∀ u₂ ∈ annPrismMax,
        0 ≤ σ_k u₁ → σ_k u₂ < 0 → α_pos u₁ ≠ α_neg u₂ := by
      rintro u₁ ⟨hu₁, hu₁_le⟩ u₂ hu₂ hnn₁ hlt₂ hEq_pn
      obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord (piSigma u₁) (hPiSigma_in_M hu₁)
      have hσ_le_c1 : σ_k u₁ ≤ c1_P u₁ :=
        (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.2.2.2.1 (u₁ 1) hu₁_le
      have hpi_upt : piSigma (u_pos_pt u₁) = piSigma u₁ := by
        dsimp [piSigma, u_pos_pt]; simp [BraidClosure.mkR3]
      have hupt_dom : u_pos_pt u₁ ∈ prismSubDom (Φ_hat k.val) := by
        refine ⟨hMaps_upos u₁ hu₁ hnn₁, ?_⟩
        rw [hpi_upt]; simpa [u_pos_pt, BraidClosure.mkR3] using hσ_le_c1
      have hu₂A := hNeg_implies_Dact u₂ hu₂ hlt₂
      have hX₂_sl := hMaps_Xneg_sl u₂ hu₂A (le_of_lt hlt₂)
      have hΨX₂_M : C.Ψ (X_neg u₂) ∈ M_side := hSub_Pk_M ⟨X_neg u₂, hX₂_sl, rfl⟩
      obtain ⟨_, hΨ_eq⟩ := hCross_k (u_pos_pt u₁) hupt_dom (C.Ψ (X_neg u₂)) hΨX₂_M hEq_pn
      have hΨ_surf : C.Ψ (X_neg u₂) ∈ f_ann '' annModelMid :=
        hΨ_eq ▸ hPiSigma_in_surf (u_pos_pt u₁) hupt_dom.1
      have hX₂_1_0 : (X_neg u₂) 1 = 0 := hSurf_x1_0 _ (hSub_sl_ext hX₂_sl) hΨ_surf
      simp only [X_neg, BraidClosure.mkR3] at hX₂_1_0
      have : -σ_k u₂ = 0 := mul_eq_zero.mp hX₂_1_0 |>.resolve_left hδ_ne
      linarith

    have hInj_next : Set.InjOn α_next (prismSubDom (Φ_hat (k.val + 1))) := by
      rintro u₁ hu₁_dom u₂ hu₂_dom hEq
      have hu₁ := hu₁_dom.1; have hu₂ := hu₂_dom.1
      rw [hαnext_branch u₁ hu₁, hαnext_branch u₂ hu₂] at hEq
      rcases lt_or_ge (σ_k u₁) 0 with hlt₁ | hnn₁ <;>
        rcases lt_or_ge (σ_k u₂) 0 with hlt₂ | hnn₂
      · rw [if_pos hlt₁, if_pos hlt₂] at hEq
        have hu₁A := hNeg_implies_Dact u₁ hu₁ hlt₁
        have hu₂A := hNeg_implies_Dact u₂ hu₂ hlt₂
        have hX₁_sl := hMaps_Xneg_sl u₁ hu₁A (le_of_lt hlt₁)
        have hX₂_sl := hMaps_Xneg_sl u₂ hu₂A (le_of_lt hlt₂)
        have hΨ_eq : C.Ψ (X_neg u₁) = C.Ψ (X_neg u₂) :=
          hInj_βk (hSub_Pk_M ⟨_, hX₁_sl, rfl⟩) (hSub_Pk_M ⟨_, hX₂_sl, rfl⟩) hEq
        have hX_eq : X_neg u₁ = X_neg u₂ := by
          calc X_neg u₁ = C.Ψ_inv (C.Ψ (X_neg u₁)) :=
                (hPL_C.2.2.2.2.1 _ (hSub_sl_ext hX₁_sl)).symm
            _ = C.Ψ_inv (C.Ψ (X_neg u₂)) := by rw [hΨ_eq]
            _ = X_neg u₂ := hPL_C.2.2.2.2.1 _ (hSub_sl_ext hX₂_sl)
        obtain ⟨_, hx1_1, hΨx1⟩ := hDact_inv_props u₁ hu₁A
        obtain ⟨_, hx2_1, hΨx2⟩ := hDact_inv_props u₂ hu₂A
        have hxinv_eq : x_inv_pi u₁ = x_inv_pi u₂ := by
          ext i; fin_cases i
          · simpa [X_neg, BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) hX_eq
          · change (x_inv_pi u₁) 1 = (x_inv_pi u₂) 1; rw [hx1_1, hx2_1]
          · simpa [X_neg, BraidClosure.mkR3] using congrArg (fun v : R3 => v 2) hX_eq
        have hpi_eq : piSigma u₁ = piSigma u₂ := by
          rw [← hΨx1, ← hΨx2, hxinv_eq]
        have hproj_eq : BraidClosure.mkR3 (u₁ 0) 0 (u₁ 2) = BraidClosure.mkR3 (u₂ 0) 0 (u₂ 2) :=
          hInj_f hu₁.1 hu₂.1 hpi_eq
        have h0_eq : u₁ 0 = u₂ 0 := by
          simpa [BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) hproj_eq
        have h2_eq : u₁ 2 = u₂ 2 := by
          simpa [BraidClosure.mkR3] using congrArg (fun v : R3 => v 2) hproj_eq
        have hσ_eq : σ_k u₁ = σ_k u₂ := by
          have h1 := congrArg (fun v : R3 => v 1) hX_eq
          simp only [X_neg, BraidClosure.mkR3] at h1
          have : -σ_k u₁ = -σ_k u₂ := mul_left_cancel₀ hδ_ne h1
          linarith
        obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord (piSigma u₁) (hPiSigma_in_M hu₁)
        have hgT := (hGTilde_props (c1_P u₁) (c2_P u₁) hc10 hc12 hc2h).2.1
        have h1_eq : u₁ 1 = u₂ 1 := by
          calc u₁ 1 = gTilde (σ_k u₁) (c1_P u₁) (c2_P u₁) := (hgT _).symm
            _ = gTilde (σ_k u₂) (c1_P u₂) (c2_P u₂) := by
                  dsimp only [c1_P, c2_P]; rw [hσ_eq, hpi_eq]
            _ = u₂ 1 := by
                  dsimp only [σ_k, c1_P, c2_P]; rw [← hpi_eq]; exact hgT _
        ext i; fin_cases i
        · exact h0_eq
        · exact h1_eq
        · exact h2_eq
      · rw [if_pos hlt₁, if_neg (not_lt.mpr hnn₂)] at hEq
        exact False.elim (hNoPosNeg u₂ hu₂_dom u₁ hu₁ hnn₂ hlt₁ hEq.symm)
      · rw [if_neg (not_lt.mpr hnn₁), if_pos hlt₂] at hEq
        exact False.elim (hNoPosNeg u₁ hu₁_dom u₂ hu₂ hnn₁ hlt₂ hEq)
      · rw [if_neg (not_lt.mpr hnn₁), if_neg (not_lt.mpr hnn₂)] at hEq
        obtain ⟨hc10_1, hc12_1, hc2h_1⟩ := hΦ_ord (piSigma u₁) (hPiSigma_in_M hu₁)
        obtain ⟨hc10_2, hc12_2, hc2h_2⟩ := hΦ_ord (piSigma u₂) (hPiSigma_in_M hu₂)
        have hupt1_dom : u_pos_pt u₁ ∈ prismSubDom (Φ_hat k.val) := by
          refine ⟨hMaps_upos u₁ hu₁ hnn₁, ?_⟩
          have hpi : piSigma (u_pos_pt u₁) = piSigma u₁ := by
            dsimp [piSigma, u_pos_pt]; simp [BraidClosure.mkR3]
          rw [hpi]
          simpa [u_pos_pt, BraidClosure.mkR3] using
            (hGTilde_props _ _ hc10_1 hc12_1 hc2h_1).2.2.2.2.2.2.1 (u₁ 1) hu₁_dom.2
        have hupt2_dom : u_pos_pt u₂ ∈ prismSubDom (Φ_hat k.val) := by
          refine ⟨hMaps_upos u₂ hu₂ hnn₂, ?_⟩
          have hpi : piSigma (u_pos_pt u₂) = piSigma u₂ := by
            dsimp [piSigma, u_pos_pt]; simp [BraidClosure.mkR3]
          rw [hpi]
          simpa [u_pos_pt, BraidClosure.mkR3] using
            (hGTilde_props _ _ hc10_2 hc12_2 hc2h_2).2.2.2.2.2.2.1 (u₂ 1) hu₂_dom.2
        have hupt_eq : u_pos_pt u₁ = u_pos_pt u₂ := hInj_αk hupt1_dom hupt2_dom hEq
        have h0_eq : u₁ 0 = u₂ 0 := by
          simpa [u_pos_pt, BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) hupt_eq
        have hσ_eq : σ_k u₁ = σ_k u₂ := by
          simpa [u_pos_pt, BraidClosure.mkR3] using congrArg (fun v : R3 => v 1) hupt_eq
        have h2_eq : u₁ 2 = u₂ 2 := by
          simpa [u_pos_pt, BraidClosure.mkR3] using congrArg (fun v : R3 => v 2) hupt_eq
        have hpi_eq : piSigma u₁ = piSigma u₂ := by dsimp [piSigma]; rw [h0_eq, h2_eq]
        have hgT := (hGTilde_props (c1_P u₁) (c2_P u₁) hc10_1 hc12_1 hc2h_1).2.1
        have h1_eq : u₁ 1 = u₂ 1 := by
          calc u₁ 1 = gTilde (σ_k u₁) (c1_P u₁) (c2_P u₁) := (hgT _).symm
            _ = gTilde (σ_k u₂) (c1_P u₂) (c2_P u₂) := by
                  dsimp only [c1_P, c2_P]; rw [hσ_eq, hpi_eq]
            _ = u₂ 1 := by
                  dsimp only [σ_k, c1_P, c2_P]; rw [← hpi_eq]; exact hgT _
        ext i; fin_cases i
        · exact h0_eq
        · exact h1_eq
        · exact h2_eq

    refine ⟨α_next, β_next,
      ⟨hPA_αnext, hMaps_αnext, hPA_βnext, hMaps_βnext, hInj_βnext,
       hInj_next, hCeil_next, hBot_next, hCross_next⟩,
      ?_, ?_, ?_⟩
    · intro u hu hc_eq
      obtain ⟨hc10, hc12, hc2h⟩ := hΦ_ord (piSigma u) (hPiSigma_in_M hu)
      have hσ_id : σ_k u = u 1 :=
        (hGTilde_props _ _ hc10 hc12 hc2h).2.2.2.1 hc_eq.symm (u 1)
      rw [hαnext_branch u hu, if_neg (by linarith [hu.2.1])]
      have hupt_id : u_pos_pt u = u := by
        ext i; fin_cases i <;> simp [u_pos_pt, BraidClosure.mkR3, hσ_id]
      dsimp only [α_pos]; rw [hupt_id]
    · intro u hu hu_Omid hΨinv_u hc1_0 hc2_h
      have hσ_val : σ_k u = (u 1 - 1 / 2) / 2 := by
        dsimp only [σ_k, c1_P, c2_P]; rw [hc1_0, hc2_h]
        exact hGTilde_jump0 (u 1) ⟨hu.2.1, hu.2.2⟩
      rw [hαnext_branch u hu]
      rcases lt_or_eq_of_le hu.2.2 with hlt12 | heq12
      · rw [if_pos (by rw [hσ_val]; linarith)]
        dsimp only [α_neg, X_neg, x_inv_pi]
        rw [hΨinv_u, hσ_val]
        have hpt_eq : BraidClosure.mkR3 ((BraidClosure.mkR3 (u 0) 0 (u 2)) 0)
            (δ_sep * -((u 1 - 1 / 2) / 2))
            ((BraidClosure.mkR3 (u 0) 0 (u 2)) 2) =
            BraidClosure.mkR3 (u 0) (δ_sep * ((1 / 2 - u 1) / 2)) (u 2) := by
          ext i; fin_cases i <;> (simp [BraidClosure.mkR3]; try ring)
        rw [hpt_eq]
      · have hσ0 : σ_k u = 0 := by rw [hσ_val, heq12]; ring
        rw [if_neg (by linarith)]
        have hupt_0 : u_pos_pt u ∈ annPrismMax ∧ (u_pos_pt u) 1 = 0 := by
          refine ⟨hMaps_upos u hu (le_of_eq hσ0.symm), ?_⟩
          simp [u_pos_pt, BraidClosure.mkR3, hσ0]
        have hpi_upt : piSigma (u_pos_pt u) = piSigma u := by
          dsimp [piSigma, u_pos_pt]; simp [BraidClosure.mkR3]
        dsimp only [α_pos]
        rw [hBot_αk (u_pos_pt u) hupt_0.1 hupt_0.2, hpi_upt]
        have hz0 : δ_sep * ((1 / 2 - u 1) / 2) = 0 := by rw [heq12]; ring
        rw [hz0, ← hΨinv_u, hPL_C.2.2.2.2.2 (piSigma u) (hSub_Omid_ext hu_Omid)]
    · intro y _ hy_nP
      dsimp only [β_next, τ_k]
      rw [if_neg hy_nP]

  
  
  
  have hlen2 : 2 ≤ charts.length := hSys.2.2.1
  have h0_ch : 0 < charts.length := by omega
  have h1_ch : 1 < charts.length := by omega
  obtain ⟨hEnd_out, hEnd_in⟩ := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h0_ch h1_ch

  have hΦ_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ charts.length →
      ∀ y ∈ M_side, Φ_hat a y ≤ Φ_hat b y ∧ Φ_hat b y ≤ 1 / 2 := by
    intro a b hab hb y hy
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0
      rw [hSys.2.2.2.2.2.2.2.2.2.1 y]
      exact ⟨le_rfl, by norm_num⟩
    | succ b' ih =>
      have hstep := hSys.2.2.2.2.2.2.2.2.2.2.2.1 b' hb y hy
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact ⟨le_rfl, hstep.2.2⟩
      · have prev := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb)
        exact ⟨le_trans prev.1 hstep.2.1, hstep.2.2⟩

  have hBaseState : IsStepState (Φ_hat 0) piSigma (fun y => y) := by
    obtain ⟨cells_M, hPart_M⟩ := hSys.2.2.2.2.2.1
    have hΦ0 : ∀ y : R3, Φ_hat 0 y = 0 := hSys.2.2.2.2.2.2.2.2.2.1
    refine ⟨hPA_piSigma, hPiSigma_in_M, hPA_id hPart_M, Set.mapsTo_id _, Set.injOn_id _,
      ?_, ?_, fun _ _ _ => rfl, ?_⟩
    · rintro u₁ ⟨hu₁, hle₁⟩ u₂ ⟨hu₂, hle₂⟩ hEq
      rw [hΦ0] at hle₁ hle₂
      have hu₁_1 : u₁ 1 = 0 := le_antisymm hle₁ hu₁.2.1
      have hu₂_1 : u₂ 1 = 0 := le_antisymm hle₂ hu₂.2.1
      have hproj := hInj_f hu₁.1 hu₂.1 hEq
      ext i; fin_cases i
      · simpa [BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) hproj
      · change u₁ 1 = u₂ 1; rw [hu₁_1, hu₂_1]
      · simpa [BraidClosure.mkR3] using congrArg (fun v : R3 => v 2) hproj
    · intro _ _ _; rfl
    · rintro u ⟨hu, hle⟩ _ _ hEq
      rw [hΦ0] at hle
      exact ⟨le_antisymm hle hu.2.1, hEq.symm⟩

  have hOut_pt_in_M : ∀ u ∈ annPrismMax,
      231 / 512 ≤ plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
      (charts[0]'h0_ch).Ψ
        (BraidClosure.mkR3 (u 0) (δ_sep * ((1 / 2 - u 1) / 2)) (u 2)) ∈ M_side := by
    intro u hu h231
    let u₀ := BraidClosure.mkR3 (u 0) 0 (u 2)
    obtain ⟨hInv_u₀, hIn_Omid0, _⟩ := hEnd_out u₀ hu.1 h231
    let k0 : Fin charts.length := ⟨0, h0_ch⟩
    have hk0 := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k0
    set C₀ := charts[0]'h0_ch
    have hIn_Ofull0 : f_ann u₀ ∈ C₀.Ψ '' chartOpenSlice C₀.S_fullOpen δ_sep := by
      rcases hIn_Omid0 with ⟨w, ⟨hw_mid, hw1⟩, hΨw⟩
      exact ⟨w, ⟨hk0.2.2.1 hw_mid, hw1⟩, hΨw⟩
    have hIn_P0 : f_ann u₀ ∈ C₀.Ψ '' chartSlice C₀.S_trim 0 δ_sep :=
      hk0.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hIn_Ofull0, hPiSigma_in_M hu⟩
    rcases hIn_P0 with ⟨x', hx'_sl, hΨx'⟩
    have hx'_eq : x' = u₀ := by
      calc x' = C₀.Ψ_inv (C₀.Ψ x') :=
            (hk0.2.2.2.2.2.2.1.2.2.2.2.1 x' (hk0.2.2.2.2.2.2.2.1 hx'_sl)).symm
        _ = C₀.Ψ_inv (f_ann u₀) := by rw [hΨx']
        _ = u₀ := hInv_u₀
    have hu₀_trim : u₀ ∈ C₀.S_trim := by
      have hproj : BraidClosure.mkR3 (x' 0) 0 (x' 2) = u₀ := by
        rw [hx'_eq]; ext i; fin_cases i <;> simp [u₀, BraidClosure.mkR3]
      exact hproj ▸ hx'_sl.1
    let z_u := δ_sep * ((1 / 2 - u 1) / 2)
    have hx_u_sl : BraidClosure.mkR3 (u 0) z_u (u 2) ∈ chartSlice C₀.S_trim 0 δ_sep := by
      refine ⟨?_, ?_, ?_⟩
      · have hproj : BraidClosure.mkR3 ((BraidClosure.mkR3 (u 0) z_u (u 2)) 0) 0
            ((BraidClosure.mkR3 (u 0) z_u (u 2)) 2) = u₀ := by
          ext i; fin_cases i <;> simp [u₀, BraidClosure.mkR3]
        rwa [hproj]
      · simp [z_u, BraidClosure.mkR3]; nlinarith [hSys.1, hu.2.1, hu.2.2]
      · simp [z_u, BraidClosure.mkR3]; nlinarith [hSys.1, hu.2.1, hu.2.2]
    exact hk0.2.2.2.2.2.2.2.2.2.2.1 ⟨_, hx_u_sl, rfl⟩

  have hIn_pt_in_M : ∀ v ∈ annPrismMax,
      plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) ≤ 153 / 512 →
      (charts[1]'h1_ch).Ψ
        (BraidClosure.mkR3 (v 0) (δ_sep * ((1 / 2 - v 1) / 2)) (v 2)) ∈ M_side ∧
      (charts[1]'h1_ch).Ψ
        (BraidClosure.mkR3 (v 0) (δ_sep * ((1 / 2 - v 1) / 2)) (v 2)) ∉
        (charts[0]'h0_ch).Ψ '' chartSlice (charts[0]'h0_ch).S_trim 0 δ_sep := by
    intro v hv h153
    let v₀ := BraidClosure.mkR3 (v 0) 0 (v 2)
    obtain ⟨_, hInv_v₀, hIn_Omid1, _, _, hNotP0⟩ := hEnd_in v₀ hv.1 h153
    let k1 : Fin charts.length := ⟨1, h1_ch⟩
    have hk1 := hSys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k1
    set C₁ := charts[1]'h1_ch
    have hIn_Ofull1 : f_ann v₀ ∈ C₁.Ψ '' chartOpenSlice C₁.S_fullOpen δ_sep := by
      rcases hIn_Omid1 with ⟨w, ⟨hw_mid, hw1⟩, hΨw⟩
      exact ⟨w, ⟨hk1.2.2.1 hw_mid, hw1⟩, hΨw⟩
    have hIn_P1 : f_ann v₀ ∈ C₁.Ψ '' chartSlice C₁.S_trim 0 δ_sep :=
      hk1.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hIn_Ofull1, hPiSigma_in_M hv⟩
    rcases hIn_P1 with ⟨x', hx'_sl, hΨx'⟩
    have hx'_eq : x' = v₀ := by
      calc x' = C₁.Ψ_inv (C₁.Ψ x') :=
            (hk1.2.2.2.2.2.2.1.2.2.2.2.1 x' (hk1.2.2.2.2.2.2.2.1 hx'_sl)).symm
        _ = C₁.Ψ_inv (f_ann v₀) := by rw [hΨx']
        _ = v₀ := hInv_v₀
    have hv₀_trim : v₀ ∈ C₁.S_trim := by
      have hproj : BraidClosure.mkR3 (x' 0) 0 (x' 2) = v₀ := by
        rw [hx'_eq]; ext i; fin_cases i <;> simp [v₀, BraidClosure.mkR3]
      exact hproj ▸ hx'_sl.1
    let z_v := δ_sep * ((1 / 2 - v 1) / 2)
    have hz_Icc : z_v ∈ Set.Icc (0 : ℝ) δ_sep :=
      ⟨by dsimp [z_v]; nlinarith [hSys.1, hv.2.1, hv.2.2],
       by dsimp [z_v]; nlinarith [hSys.1, hv.2.1, hv.2.2]⟩
    have hx_v_sl : BraidClosure.mkR3 (v 0) z_v (v 2) ∈ chartSlice C₁.S_trim 0 δ_sep := by
      refine ⟨?_, ?_, ?_⟩
      · have hproj : BraidClosure.mkR3 ((BraidClosure.mkR3 (v 0) z_v (v 2)) 0) 0
            ((BraidClosure.mkR3 (v 0) z_v (v 2)) 2) = v₀ := by
          ext i; fin_cases i <;> simp [v₀, BraidClosure.mkR3]
        rwa [hproj]
      · simpa [BraidClosure.mkR3] using hz_Icc.1
      · simpa [BraidClosure.mkR3] using hz_Icc.2
    have hpt_eq : BraidClosure.mkR3 (v₀ 0) z_v (v₀ 2) = BraidClosure.mkR3 (v 0) z_v (v 2) := by
      ext i; fin_cases i <;> simp [v₀, BraidClosure.mkR3]
    exact ⟨hk1.2.2.2.2.2.2.2.2.2.2.1 ⟨_, hx_v_sl, rfl⟩, hpt_eq ▸ hNotP0 z_v hz_Icc⟩

  have hInd : ∀ j : ℕ, j ≤ charts.length →
      ∃ α_j β_j : R3 → R3,
        IsStepState (Φ_hat j) α_j β_j ∧
        (j = 0 → ∀ y ∈ M_side, β_j y = y) ∧
        (1 ≤ j → ∀ u ∈ annPrismMax,
          231 / 512 ≤ plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
          α_j u = (charts[0]'h0_ch).Ψ
            (BraidClosure.mkR3 (u 0) (δ_sep * ((1 / 2 - u 1) / 2)) (u 2))) ∧
        (j = 1 → ∀ y ∈ M_side,
          y ∉ (charts[0]'h0_ch).Ψ '' chartSlice (charts[0]'h0_ch).S_trim 0 δ_sep →
          β_j y = y) ∧
        (2 ≤ j → ∀ v ∈ annPrismMax,
          plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) ≤ 153 / 512 →
          α_j v = (charts[1]'h1_ch).Ψ
            (BraidClosure.mkR3 (v 0) (δ_sep * ((1 / 2 - v 1) / 2)) (v 2))) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨piSigma, fun y => y, hBaseState, fun _ _ _ => rfl,
        fun h => by omega, fun h => by omega, fun h => by omega⟩
    | succ j ih =>
      intro hj_lt
      obtain ⟨α_j, β_j, hSt_j, hβ0_j, hOut_j, hβ1_j, hIn_j⟩ := ih (Nat.le_of_succ_le hj_lt)
      let k : Fin charts.length := ⟨j, hj_lt⟩
      obtain ⟨α_next, β_next, hSt_next, hStat, hJump, hβ_out⟩ :=
        hSingleStep k α_j β_j hSt_j
      refine ⟨α_next, β_next, hSt_next, fun h => by omega, ?_, ?_, ?_⟩
      · intro _ u hu h231
        let u₀ := BraidClosure.mkR3 (u 0) 0 (u 2)
        obtain ⟨hInv_u₀, hIn_Omid0, hΦ1_u₀⟩ := hEnd_out u₀ hu.1 h231
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · have hΦ0_u₀ : Φ_hat 0 (piSigma u) = 0 := hSys.2.2.2.2.2.2.2.2.2.1 _
          rw [hJump u hu hIn_Omid0 hInv_u₀ hΦ0_u₀ hΦ1_u₀,
              hβ0_j rfl _ (hOut_pt_in_M u hu h231)]
        · have h1_to_j := hΦ_mono hj_pos (Nat.le_of_succ_le hj_lt) (piSigma u) (hPiSigma_in_M hu)
          have hj_to_j1 := hΦ_mono (Nat.le_succ j) hj_lt (piSigma u) (hPiSigma_in_M hu)
          have hΦ_eq : Φ_hat (j + 1) (piSigma u) = Φ_hat j (piSigma u) := by
            linarith [hΦ1_u₀, h1_to_j.1, hj_to_j1.1, hj_to_j1.2]
          rw [hStat u hu hΦ_eq, hOut_j hj_pos u hu h231]
      · intro hj1 y hyM hy_nP0
        have hj0 : j = 0 := by omega
        subst hj0
        rw [hβ_out y hyM hy_nP0, hβ0_j rfl y hyM]
      · intro hj2 v hv h153
        let v₀ := BraidClosure.mkR3 (v 0) 0 (v 2)
        obtain ⟨_, hInv_v₀, hIn_Omid1, hΦ1_v₀, hΦ2_v₀, _⟩ := hEnd_in v₀ hv.1 h153
        have hj1_or_2 : j = 1 ∨ 2 ≤ j := by omega
        rcases hj1_or_2 with rfl | hj_ge2
        · obtain ⟨hv_M, hv_nP0⟩ := hIn_pt_in_M v hv h153
          rw [hJump v hv hIn_Omid1 hInv_v₀ hΦ1_v₀ hΦ2_v₀, hβ1_j rfl _ hv_M hv_nP0]
        · have h2_to_j := hΦ_mono hj_ge2 (Nat.le_of_succ_le hj_lt) (piSigma v) (hPiSigma_in_M hv)
          have hj_to_j1 := hΦ_mono (Nat.le_succ j) hj_lt (piSigma v) (hPiSigma_in_M hv)
          have hΦ_eq : Φ_hat (j + 1) (piSigma v) = Φ_hat j (piSigma v) := by
            linarith [hΦ2_v₀, h2_to_j.1, hj_to_j1.1, hj_to_j1.2]
          rw [hStat v hv hΦ_eq, hIn_j hj_ge2 v hv h153]

  obtain ⟨α_raw, _, hSt_raw, _, hOut_raw0, _, hIn_raw0⟩ := hInd charts.length le_rfl
  rcases hSt_raw with ⟨hPA_raw, hMaps_raw, _, _, _, hInj_sub, hCeil_raw, _, _⟩
  have hSubDom_full : prismSubDom (Φ_hat charts.length) = annPrismMax := by
    ext u
    refine ⟨fun h => h.1, fun hu => ⟨hu, ?_⟩⟩
    rw [hSys.2.2.2.2.2.2.2.2.2.2.2.2.1 (piSigma u) (hPiSigma_in_surf u hu)]
    exact hu.2.2
  have hInj_raw : Set.InjOn α_raw annPrismMax := hSubDom_full ▸ hInj_sub
  have hSeam_raw : ∀ u ∈ annPrismMax, u 1 = 1 / 2 → α_raw u = piSigma u := by
    intro u hu hu12
    apply hCeil_raw u hu
    rw [hSys.2.2.2.2.2.2.2.2.2.2.2.2.1 (piSigma u) (hPiSigma_in_surf u hu), hu12]
  have hOff_raw : ∀ u ∈ annPrismMax, u 1 < 1 / 2 → α_raw u ∉ f_ann '' annModelMid := by
    rintro u hu hlt ⟨b, hb_mid, hfb⟩
    let u_top : R3 := BraidClosure.mkR3 (b 0) (1 / 2) (b 2)
    have hproj_top : BraidClosure.mkR3 (u_top 0) 0 (u_top 2) = b := by
      ext i; fin_cases i <;> simp [u_top, BraidClosure.mkR3, hb_mid.2.2.2]
    have hutop_pr : u_top ∈ annPrismMax :=
      ⟨hproj_top.symm ▸ hb_mid,
       by simp [u_top, BraidClosure.mkR3],
       by simp [u_top, BraidClosure.mkR3]⟩
    have hα_utop : α_raw u_top = f_ann b := by
      rw [hSeam_raw u_top hutop_pr (by simp [u_top, BraidClosure.mkR3])]
      dsimp [piSigma]; rw [hproj_top]
    have hu_eq : u = u_top := hInj_raw hu hutop_pr (hfb.symm.trans hα_utop.symm)
    have h1_eq : u 1 = (1 / 2 : ℝ) := by
      simpa [u_top, BraidClosure.mkR3] using congrArg (fun v : R3 => v 1) hu_eq
    linarith
  exact hPostTaper α_raw hPA_raw hMaps_raw hInj_raw hSeam_raw hOff_raw
    (fun _ u hu h231 => hOut_raw0 (by omega) u hu h231)
    (fun _ v hv h153 => hIn_raw0 hlen2 v hv h153)

