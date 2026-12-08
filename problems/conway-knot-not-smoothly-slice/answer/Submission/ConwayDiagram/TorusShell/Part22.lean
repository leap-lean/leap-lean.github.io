import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_ccb_cramer_bary_and_poly_split : ∀ (W_core F_core : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)),
      let K₁ := sdCombMan K₀
      let V_S₁ := csus_VS1 K₀ V_S₀
      K₁.tets ≠ [] →
      (K₁.tets.map tetFinset).Nodup →
      (∀ t₁ ∈ K₁.tets,
        0 < det3Vec (K₁.pos t₁.2.1 - K₁.pos t₁.1)
          (K₁.pos t₁.2.2.1 - K₁.pos t₁.1) (K₁.pos t₁.2.2.2 - K₁.pos t₁.1)) →
      Set.InjOn K₁.geomMap K₁.carrier →
      K₁.geomMap '' K₁.carrier = W_core →
      (∀ w ∈ K₁.carrier, K₁.geomMap w ∈ F_core ↔ ∀ u : Fin K₁.n, 0 < w u → u ∈ V_S₁) →
      csus_ccb_IsCramerBase W_core F_core K₀ V_S₀ ∧ csus_ccb_PolySplitSpec :=
by
  intro W_core F_core K₀ V_S₀ K₁ V_S₁ _hK1_ne hK1_nodup hK1_det hK1_inj hK1_img hK1_full
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext y; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {y : R3 | inner ℝ p.1 y ≤ p.2} ∩ polyCellSet ps := by
        ext y; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hAppendCell : ∀ H₁ H₂ : PolyCell3, polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext y
    simp only [polyCellSet, Set.mem_ofPred_eq, Set.mem_inter_iff, List.mem_append, or_imp, forall_and]
  have hConvexCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hPolySplit : csus_ccb_PolySplitSpec := by
    have hStrictOfInt : ∀ (H : PolyCell3) (q : R3 × ℝ), q.1 ≠ 0 →
        ∀ y ∈ interior (polyCellSet (H ++ [q])), inner ℝ q.1 y < q.2 := by
      intro H q hq y hy
      obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have hnorm_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq
      let t : ℝ := ε / (2 * ‖q.1‖)
      have ht_pos : 0 < t := div_pos hε_pos (by linarith)
      let z : R3 := y + t • q.1
      have hz_ball : z ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have ht_mul : t * ‖q.1‖ = ε / 2 := by
          dsimp [t]
          field_simp [ne_of_gt hnorm_pos]
        linarith
      have hz_mem : z ∈ polyCellSet (H ++ [q]) := interior_subset (hBall hz_ball)
      have hz_le : inner ℝ q.1 z ≤ q.2 :=
        hz_mem q (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      have hz_inner : inner ℝ q.1 z = inner ℝ q.1 y + t * ‖q.1‖ ^ 2 := by
        dsimp [z]
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hpos_sq : 0 < t * ‖q.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hnorm_pos)
      linarith
    have hSplitOne : ∀ (p : R3 × ℝ) (H : PolyCell3),
        (interior (polyCellSet H)).Nonempty →
        IsPolyCellPartition (polyCellSet H) (ocSplitPolyCellByPlane p H) ∧
        ∀ H' ∈ ocSplitPolyCellByPlane p H,
          polyCellSet H' ⊆ polyCellSet H ∧
          ((∀ y ∈ polyCellSet H', inner ℝ p.1 y ≤ p.2) ∨
           (∀ y ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 y)) := by
      intro p H hInt
      by_cases hp0 : p.1 = 0
      · have hDec : @decide (p.1 = 0) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hp0
        have hEqSplit : ocSplitPolyCellByPlane p H = [H] := by
          unfold ocSplitPolyCellByPlane
          rw [hDec]
          simp
        rw [hEqSplit]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro H' hH'
          rcases List.mem_singleton.mp hH' with rfl
          exact hInt
        · intro i j hij
          fin_cases i; fin_cases j
          exact absurd rfl hij
        · ext y
          simp
        · intro H' hH'
          rcases List.mem_singleton.mp hH' with rfl
          refine ⟨Set.Subset.rfl, ?_⟩
          rcases le_total (0 : ℝ) p.2 with hle | hge
          · left
            intro y _
            rw [hp0, inner_zero_left]
            exact hle
          · right
            intro y _
            rw [hp0, inner_zero_left]
            exact hge
      · have hDec : @decide (p.1 = 0) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hp0
        let H_lo : PolyCell3 := H ++ [p]
        let H_hi : PolyCell3 := H ++ [(-p.1, -p.2)]
        have hMem_lo : ∀ y : R3, y ∈ polyCellSet H_lo ↔ y ∈ polyCellSet H ∧ inner ℝ p.1 y ≤ p.2 := by
          intro y
          rw [hAppendCell]
          simp [polyCellSet]
        have hMem_hi : ∀ y : R3, y ∈ polyCellSet H_hi ↔ y ∈ polyCellSet H ∧ p.2 ≤ inner ℝ p.1 y := by
          intro y
          rw [hAppendCell]
          simp only [polyCellSet, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_singleton,
            forall_eq, inner_neg_left]
          exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
        have hSub_lo : polyCellSet H_lo ⊆ polyCellSet H := fun y hy => ((hMem_lo y).mp hy).1
        have hSub_hi : polyCellSet H_hi ⊆ polyCellSet H := fun y hy => ((hMem_hi y).mp hy).1
        have hSign_lo : (∀ y ∈ polyCellSet H_lo, inner ℝ p.1 y ≤ p.2) ∨
            (∀ y ∈ polyCellSet H_lo, p.2 ≤ inner ℝ p.1 y) :=
          Or.inl fun y hy => ((hMem_lo y).mp hy).2
        have hSign_hi : (∀ y ∈ polyCellSet H_hi, inner ℝ p.1 y ≤ p.2) ∨
            (∀ y ∈ polyCellSet H_hi, p.2 ≤ inner ℝ p.1 y) :=
          Or.inr fun y hy => ((hMem_hi y).mp hy).2
        have hDisj_lohi : Disjoint (interior (polyCellSet H_lo)) (interior (polyCellSet H_hi)) := by
          rw [Set.disjoint_left]
          intro y hylo hyhi
          have h1 : inner ℝ p.1 y < p.2 := hStrictOfInt H p hp0 y hylo
          have h2 : inner ℝ (-p.1) y < -p.2 :=
            hStrictOfInt H (-p.1, -p.2) (neg_ne_zero.mpr hp0) y hyhi
          rw [inner_neg_left] at h2
          linarith
        have hNotLoImp : ¬ (interior (polyCellSet H_lo)).Nonempty →
            (interior (polyCellSet H_hi)).Nonempty ∧ polyCellSet H ⊆ polyCellSet H_hi := by
          intro hnlo
          have hIntSub : interior (polyCellSet H) ⊆ polyCellSet H_hi := by
            intro z hz
            rw [hMem_hi]
            refine ⟨interior_subset hz, ?_⟩
            by_contra hlt
            have hlt' : inner ℝ p.1 z < p.2 := lt_of_not_ge hlt
            let U : Set R3 := interior (polyCellSet H) ∩ {w : R3 | inner ℝ p.1 w < p.2}
            have hOpenU : IsOpen U :=
              isOpen_interior.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
            have hSubU : U ⊆ polyCellSet H_lo := fun w hw =>
              (hMem_lo w).mpr ⟨interior_subset hw.1, le_of_lt hw.2⟩
            have hz_int_lo : z ∈ interior (polyCellSet H_lo) :=
              interior_maximal hSubU hOpenU ⟨hz, hlt'⟩
            exact hnlo ⟨z, hz_int_lo⟩
          have hHiNonempty : (interior (polyCellSet H_hi)).Nonempty := by
            rcases hInt with ⟨z₀, hz₀⟩
            have hz₀' : z₀ ∈ interior (interior (polyCellSet H)) := by
              rwa [interior_interior]
            exact ⟨z₀, interior_mono hIntSub hz₀'⟩
          have hClEq : closure (interior (polyCellSet H)) = polyCellSet H := by
            rw [Convex.closure_interior_eq_closure_of_nonempty_interior (hConvexCell H) hInt,
              (hClosedCell H).closure_eq]
          have hSubFull : polyCellSet H ⊆ polyCellSet H_hi := by
            rw [← hClEq, ← (hClosedCell H_hi).closure_eq]
            exact closure_mono hIntSub
          exact ⟨hHiNonempty, hSubFull⟩
        have hNotHiImp : ¬ (interior (polyCellSet H_hi)).Nonempty →
            polyCellSet H ⊆ polyCellSet H_lo := by
          intro hnhi
          have hIntSub : interior (polyCellSet H) ⊆ polyCellSet H_lo := by
            intro z hz
            rw [hMem_lo]
            refine ⟨interior_subset hz, ?_⟩
            by_contra hgt
            have hgt' : p.2 < inner ℝ p.1 z := lt_of_not_ge hgt
            let U : Set R3 := interior (polyCellSet H) ∩ {w : R3 | p.2 < inner ℝ p.1 w}
            have hOpenU : IsOpen U :=
              isOpen_interior.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
            have hSubU : U ⊆ polyCellSet H_hi := fun w hw =>
              (hMem_hi w).mpr ⟨interior_subset hw.1, le_of_lt hw.2⟩
            have hz_int_hi : z ∈ interior (polyCellSet H_hi) :=
              interior_maximal hSubU hOpenU ⟨hz, hgt'⟩
            exact hnhi ⟨z, hz_int_hi⟩
          have hClEq : closure (interior (polyCellSet H)) = polyCellSet H := by
            rw [Convex.closure_interior_eq_closure_of_nonempty_interior (hConvexCell H) hInt,
              (hClosedCell H).closure_eq]
          rw [← hClEq, ← (hClosedCell H_lo).closure_eq]
          exact closure_mono hIntSub
        by_cases hlo : (interior (polyCellSet H_lo)).Nonempty
        · have hDecLo : @decide (interior (polyCellSet H_lo)).Nonempty (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) hlo
          by_cases hhi : (interior (polyCellSet H_hi)).Nonempty
          · have hDecHi : @decide (interior (polyCellSet H_hi)).Nonempty (Classical.propDecidable _) = true :=
              @decide_eq_true _ (Classical.propDecidable _) hhi
            have hEqSplit : ocSplitPolyCellByPlane p H = [H_lo, H_hi] := by
              unfold ocSplitPolyCellByPlane
              change (if @decide (p.1 = 0) (Classical.propDecidable _) then [H]
                else ([H_lo, H_hi]).filter (fun H' =>
                  @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _))) = [H_lo, H_hi]
              rw [hDec]
              simp [List.filter, hDecLo, hDecHi]
            rw [hEqSplit]
            refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
            · intro H' hH'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hH'
              rcases hH' with rfl | rfl
              · exact hlo
              · exact hhi
            · intro i j hij
              fin_cases i <;> fin_cases j
              · exact absurd rfl hij
              · exact hDisj_lohi
              · exact hDisj_lohi.symm
              · exact absurd rfl hij
            · ext y
              simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
                exists_eq_or_imp, exists_eq_left]
              rw [hMem_lo, hMem_hi]
              constructor
              · intro hy
                rcases le_total (inner ℝ p.1 y) p.2 with hle | hge
                · exact Or.inl ⟨hy, hle⟩
                · exact Or.inr ⟨hy, hge⟩
              · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
            · intro H' hH'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hH'
              rcases hH' with rfl | rfl
              · exact ⟨hSub_lo, hSign_lo⟩
              · exact ⟨hSub_hi, hSign_hi⟩
          · have hDecHi : @decide (interior (polyCellSet H_hi)).Nonempty (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) hhi
            have hEqSplit : ocSplitPolyCellByPlane p H = [H_lo] := by
              unfold ocSplitPolyCellByPlane
              change (if @decide (p.1 = 0) (Classical.propDecidable _) then [H]
                else ([H_lo, H_hi]).filter (fun H' =>
                  @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _))) = [H_lo]
              rw [hDec]
              simp [List.filter, hDecLo, hDecHi]
            rw [hEqSplit]
            have hSubFull : polyCellSet H ⊆ polyCellSet H_lo := hNotHiImp hhi
            refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
            · intro H' hH'
              rcases List.mem_singleton.mp hH' with rfl
              exact hlo
            · intro i j hij
              fin_cases i; fin_cases j
              exact absurd rfl hij
            · ext y
              simp only [Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left]
              exact ⟨fun hy => hSubFull hy, fun hy => hSub_lo hy⟩
            · intro H' hH'
              rcases List.mem_singleton.mp hH' with rfl
              exact ⟨hSub_lo, hSign_lo⟩
        · obtain ⟨hhi, hSubFull⟩ := hNotLoImp hlo
          have hDecLo : @decide (interior (polyCellSet H_lo)).Nonempty (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) hlo
          have hDecHi : @decide (interior (polyCellSet H_hi)).Nonempty (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) hhi
          have hEqSplit : ocSplitPolyCellByPlane p H = [H_hi] := by
            unfold ocSplitPolyCellByPlane
            change (if @decide (p.1 = 0) (Classical.propDecidable _) then [H]
              else ([H_lo, H_hi]).filter (fun H' =>
                @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _))) = [H_hi]
            rw [hDec]
            simp [List.filter, hDecLo, hDecHi]
          rw [hEqSplit]
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · intro H' hH'
            rcases List.mem_singleton.mp hH' with rfl
            exact hhi
          · intro i j hij
            fin_cases i; fin_cases j
            exact absurd rfl hij
          · ext y
            simp only [Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left]
            exact ⟨fun hy => hSubFull hy, fun hy => hSub_hi hy⟩
          · intro H' hH'
            rcases List.mem_singleton.mp hH' with rfl
            exact ⟨hSub_hi, hSign_hi⟩
    have hSplitList : ∀ (p : R3 × ℝ) (L : List PolyCell3) (X : Set R3),
        IsPolyCellPartition X L →
        IsPolyCellPartition X (ocSplitPolyCellsList p L) ∧
        ∀ H' ∈ ocSplitPolyCellsList p L,
          (∃ H₀ ∈ L, polyCellSet H' ⊆ polyCellSet H₀) ∧
          ((∀ y ∈ polyCellSet H', inner ℝ p.1 y ≤ p.2) ∨
           (∀ y ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 y)) := by
      intro p L
      induction L with
      | nil =>
        intro X hPart
        have hX : X = ∅ := by
          rw [hPart.2.2]
          ext y
          simp
        rw [hX]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro H' hH'
          simp [ocSplitPolyCellsList] at hH'
        · intro i
          exact Fin.elim0 i
        · ext y
          simp [ocSplitPolyCellsList]
        · intro H' hH'
          simp [ocSplitPolyCellsList] at hH'
      | cons H rest ih =>
        intro X hPart
        have hIntH : (interior (polyCellSet H)).Nonempty :=
          hPart.1 H List.mem_cons_self
        obtain ⟨hPartA, hPropsA⟩ := hSplitOne p H hIntH
        let X_rest : Set R3 := {x : R3 | ∃ C ∈ rest, x ∈ polyCellSet C}
        have hPartRest : IsPolyCellPartition X_rest rest := by
          refine ⟨?_, ?_, rfl⟩
          · intro C hC
            exact hPart.1 C (List.mem_cons_of_mem H hC)
          · intro i j hij
            have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (H :: rest).length) ≠
                ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
              intro hEq
              exact hij (Fin.ext (Nat.succ.inj (congrArg Fin.val hEq)))
            simpa using hPart.2.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
              ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ hne
        obtain ⟨hPartB, hPropsB⟩ := ih X_rest hPartRest
        let A := ocSplitPolyCellByPlane p H
        let B := ocSplitPolyCellsList p rest
        change IsPolyCellPartition X (A ++ B) ∧
          ∀ H' ∈ A ++ B,
            (∃ H₀ ∈ H :: rest, polyCellSet H' ⊆ polyCellSet H₀) ∧
            ((∀ y ∈ polyCellSet H', inner ℝ p.1 y ≤ p.2) ∨
             (∀ y ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 y))
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro H' hH'
          rcases List.mem_append.mp hH' with hA | hB
          · exact hPartA.1 H' hA
          · exact hPartB.1 H' hB
        · intro i j hij
          have hCross : ∀ (ia : ℕ) (hia : ia < A.length) (jb : ℕ) (hjb : jb < B.length),
              Disjoint (interior (polyCellSet (A[ia]'hia)))
                (interior (polyCellSet (B[jb]'hjb))) := by
            intro ia hia jb hjb
            have hSubA : polyCellSet (A[ia]'hia) ⊆ polyCellSet H :=
              (hPropsA (A[ia]'hia) (List.getElem_mem hia)).1
            obtain ⟨H₀, hH₀_mem, hSubB⟩ :=
              (hPropsB (B[jb]'hjb) (List.getElem_mem hjb)).1
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hH₀_mem
            have hne0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (H :: rest).length) ≠
                ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
              intro hEq
              exact Nat.succ_ne_zero k (congrArg Fin.val hEq).symm
            have hDisj0 := hPart.2.1 ⟨0, Nat.zero_lt_succ _⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ hne0
            exact Disjoint.mono (interior_mono hSubA) (interior_mono hSubB) hDisj0
          change Disjoint (interior (polyCellSet ((A ++ B)[i.val]'i.isLt)))
            (interior (polyCellSet ((A ++ B)[j.val]'j.isLt)))
          by_cases hi : i.val < A.length
          · by_cases hj : j.val < A.length
            · rw [List.getElem_append_left hi, List.getElem_append_left hj]
              have hneA : (⟨i.val, hi⟩ : Fin A.length) ≠ ⟨j.val, hj⟩ := by
                intro hEq
                exact hij (Fin.ext (Fin.mk.inj hEq))
              exact hPartA.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hneA
            · have hjb : j.val - A.length < B.length := by
                have hlen : (A ++ B).length = A.length + B.length := List.length_append
                have hjlt := j.isLt
                omega
              rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
              exact hCross i.val hi (j.val - A.length) hjb
          · by_cases hj : j.val < A.length
            · have hia : i.val - A.length < B.length := by
                have hlen : (A ++ B).length = A.length + B.length := List.length_append
                have hilt := i.isLt
                omega
              rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
              exact (hCross j.val hj (i.val - A.length) hia).symm
            · have hia : i.val - A.length < B.length := by
                have hlen : (A ++ B).length = A.length + B.length := List.length_append
                have hilt := i.isLt
                omega
              have hjb : j.val - A.length < B.length := by
                have hlen : (A ++ B).length = A.length + B.length := List.length_append
                have hjlt := j.isLt
                omega
              rw [List.getElem_append_right (Nat.le_of_not_lt hi),
                  List.getElem_append_right (Nat.le_of_not_lt hj)]
              have hneB : (⟨i.val - A.length, hia⟩ : Fin B.length) ≠ ⟨j.val - A.length, hjb⟩ := by
                intro hEq
                have hsub : i.val - A.length = j.val - A.length := congrArg Fin.val hEq
                exact hij (Fin.ext (by omega))
              exact hPartB.2.1 ⟨i.val - A.length, hia⟩ ⟨j.val - A.length, hjb⟩ hneB
        · rw [hPart.2.2]
          ext y
          simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append]
          constructor
          · rintro ⟨C, rfl | hCrest, hyC⟩
            · have hyA : y ∈ {x : R3 | ∃ H' ∈ A, x ∈ polyCellSet H'} := by
                rwa [← hPartA.2.2]
              rcases hyA with ⟨H', hH'A, hyH'⟩
              exact ⟨H', Or.inl hH'A, hyH'⟩
            · have hyB : y ∈ {x : R3 | ∃ H' ∈ B, x ∈ polyCellSet H'} := by
                rw [← hPartB.2.2]
                exact ⟨C, hCrest, hyC⟩
              rcases hyB with ⟨H', hH'B, hyH'⟩
              exact ⟨H', Or.inr hH'B, hyH'⟩
          · rintro ⟨H', hH'A | hH'B, hyH'⟩
            · exact ⟨H, Or.inl rfl, (hPropsA H' hH'A).1 hyH'⟩
            · obtain ⟨C, hCrest, hSubC⟩ := (hPropsB H' hH'B).1
              exact ⟨C, Or.inr hCrest, hSubC hyH'⟩
        · intro H' hH'
          rcases List.mem_append.mp hH' with hA | hB
          · obtain ⟨hSubH, hSignP⟩ := hPropsA H' hA
            exact ⟨⟨H, List.mem_cons_self, hSubH⟩, hSignP⟩
          · obtain ⟨⟨H₀, hH₀, hSubH₀⟩, hSignP⟩ := hPropsB H' hB
            exact ⟨⟨H₀, List.mem_cons_of_mem H hH₀, hSubH₀⟩, hSignP⟩
    have hSplitMany : ∀ (ps : List (R3 × ℝ)) (X : Set R3) (L : List PolyCell3) (seen : List (R3 × ℝ)),
        IsPolyCellPartition X L →
        (∀ H₀ ∈ L, ∀ q ∈ seen,
          (∀ y ∈ polyCellSet H₀, inner ℝ q.1 y ≤ q.2) ∨
          (∀ y ∈ polyCellSet H₀, q.2 ≤ inner ℝ q.1 y)) →
        IsPolyCellPartition X (ocSplitPolyCellsMany ps L) ∧
        ∀ H' ∈ ocSplitPolyCellsMany ps L, ∀ q ∈ seen ++ ps,
          (∀ y ∈ polyCellSet H', inner ℝ q.1 y ≤ q.2) ∨
          (∀ y ∈ polyCellSet H', q.2 ≤ inner ℝ q.1 y) := by
      intro ps
      induction ps with
      | nil =>
        intro X L seen hPart hSeen
        rw [List.append_nil]
        exact ⟨hPart, hSeen⟩
      | cons p ps' ih =>
        intro X L seen hPart hSeen
        obtain ⟨hPart1, hProps1⟩ := hSplitList p L X hPart
        have hSeen1 : ∀ H₁ ∈ ocSplitPolyCellsList p L, ∀ q ∈ seen ++ [p],
            (∀ y ∈ polyCellSet H₁, inner ℝ q.1 y ≤ q.2) ∨
            (∀ y ∈ polyCellSet H₁, q.2 ≤ inner ℝ q.1 y) := by
          intro H₁ hH₁ q hq
          obtain ⟨⟨H₀, hH₀, hSub⟩, hSignP⟩ := hProps1 H₁ hH₁
          rcases List.mem_append.mp hq with hqSeen | hqP
          · rcases hSeen H₀ hH₀ q hqSeen with hle | hge
            · exact Or.inl fun y hy => hle y (hSub hy)
            · exact Or.inr fun y hy => hge y (hSub hy)
          · rcases List.mem_singleton.mp hqP with rfl
            exact hSignP
        obtain ⟨hPartEnd, hSeenEnd⟩ := ih X (ocSplitPolyCellsList p L) (seen ++ [p]) hPart1 hSeen1
        rw [List.append_assoc, List.singleton_append] at hSeenEnd
        exact ⟨hPartEnd, hSeenEnd⟩
    intro H ps hInt
    have hPartInit : IsPolyCellPartition (polyCellSet H) [H] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H' hH'
        rcases List.mem_singleton.mp hH' with rfl
        exact hInt
      · intro i j hij
        fin_cases i; fin_cases j
        exact absurd rfl hij
      · ext y
        simp
    have hSeenInit : ∀ H₀ ∈ ([H] : List PolyCell3), ∀ q ∈ ([] : List (R3 × ℝ)),
        (∀ y ∈ polyCellSet H₀, inner ℝ q.1 y ≤ q.2) ∨
        (∀ y ∈ polyCellSet H₀, q.2 ≤ inner ℝ q.1 y) := by
      intro _ _ _ hq
      cases hq
    exact hSplitMany ps (polyCellSet H) [H] [] hPartInit hSeenInit

  have hInnerCross : ∀ a b c : R3, inner ℝ (crossR3 a b) c = det3Vec c a b := by
    intro a b c
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring
  have hCramerVec : ∀ e₁ e₂ e₃ w : R3,
      (det3Vec w e₂ e₃) • e₁ + (det3Vec e₁ w e₃) • e₂ + (det3Vec e₁ e₂ w) • e₃ =
        (det3Vec e₁ e₂ e₃) • w := by
    intro e₁ e₂ e₃ w
    ext i
    fin_cases i <;> simp [det3Vec] <;> ring
  have hTetLocal : ∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      (∃ (w_f2 : R3) (d_f2 : ℝ),
        ∀ y ∈ polyCellSet (tetCell T),
          csus_f2 K₀ V_S₀ y = inner ℝ w_f2 y + d_f2) ∧
      (∀ y : R3,
        y ∈ polyCellSet (tetCell T) ↔
          ∃ w ∈ simplexCarrier K₁.n (tetFinset t₁), K₁.geomMap w = y) ∧
      (∀ y ∈ polyCellSet (tetCell T),
        csus_baryCoords K₀ y ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
        K₁.geomMap (csus_baryCoords K₀ y) = y) ∧
      ContinuousOn (csus_baryCoords K₀) (polyCellSet (tetCell T)) ∧
      (interior (polyCellSet (tetCell T))).Nonempty ∧
      (∀ y ∈ interior (polyCellSet (tetCell T)), ∀ u : Fin K₁.n,
        0 < csus_baryCoords K₀ y u ↔ u ∈ tetFinset t₁) := by
    intro t₁ ht₁
    let u₀ : Fin K₁.n := t₁.1
    let u₁ : Fin K₁.n := t₁.2.1
    let u₂ : Fin K₁.n := t₁.2.2.1
    let u₃ : Fin K₁.n := t₁.2.2.2
    let v₀ : R3 := K₁.pos u₀
    let v₁ : R3 := K₁.pos u₁
    let v₂ : R3 := K₁.pos u₂
    let v₃ : R3 := K₁.pos u₃
    let T : Tet3 := (v₀, v₁, v₂, v₃)
    have hD : 0 < tetDet T := hK1_det t₁ ht₁
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    have hN1 : ∀ w : R3, inner ℝ (tetNormal1 T) w = det3Vec w (v₂ - v₀) (v₃ - v₀) :=
      fun w => hInnerCross (v₂ - v₀) (v₃ - v₀) w
    have hN2 : ∀ w : R3, inner ℝ (tetNormal2 T) w = det3Vec (v₁ - v₀) w (v₃ - v₀) := by
      intro w
      rw [tetNormal2, hInnerCross]
      dsimp [T]
      simp [det3Vec]
      ring
    have hN3 : ∀ w : R3, inner ℝ (tetNormal3 T) w = det3Vec (v₁ - v₀) (v₂ - v₀) w := by
      intro w
      rw [tetNormal3, hInnerCross]
      dsimp [T]
      simp [det3Vec]
      ring
    have hBarySum : ∀ y : R3, tetBary0 T y + tetBary1 T y + tetBary2 T y + tetBary3 T y = 1 := by
      intro y
      dsimp [tetBary0]
      ring
    have hBaryRecon : ∀ y : R3,
        tetBary0 T y • v₀ + tetBary1 T y • v₁ + tetBary2 T y • v₂ + tetBary3 T y • v₃ = y := by
      intro y
      have hShift : tetBary0 T y • v₀ + tetBary1 T y • v₁ + tetBary2 T y • v₂ + tetBary3 T y • v₃ =
          v₀ + ((tetDet T)⁻¹ •
            ((det3Vec (y - v₀) (v₂ - v₀) (v₃ - v₀)) • (v₁ - v₀) +
             (det3Vec (v₁ - v₀) (y - v₀) (v₃ - v₀)) • (v₂ - v₀) +
             (det3Vec (v₁ - v₀) (v₂ - v₀) (y - v₀)) • (v₃ - v₀))) := by
        dsimp [tetBary0, tetBary1, tetBary2, tetBary3, T]
        rw [hN1, hN2, hN3]
        ext i
        simp [div_eq_inv_mul]
        ring
      rw [hShift, hCramerVec (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) (y - v₀)]
      change v₀ + (tetDet T)⁻¹ • (tetDet T • (y - v₀)) = y
      rw [inv_smul_smul₀ hD_ne, add_sub_cancel]
    have hBaryOfComb : ∀ (c₀ c₁ c₂ c₃ : ℝ), c₀ + c₁ + c₂ + c₃ = 1 →
        let y := c₀ • v₀ + c₁ • v₁ + c₂ • v₂ + c₃ • v₃
        tetBary0 T y = c₀ ∧ tetBary1 T y = c₁ ∧ tetBary2 T y = c₂ ∧ tetBary3 T y = c₃ := by
      intro c₀ c₁ c₂ c₃ hc
      dsimp only
      set y : R3 := c₀ • v₀ + c₁ • v₁ + c₂ • v₂ + c₃ • v₃
      have hy_sub : y - v₀ = c₁ • (v₁ - v₀) + c₂ • (v₂ - v₀) + c₃ • (v₃ - v₀) := by
        have hc₀ : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
        dsimp [y]
        rw [hc₀]
        ext i
        simp
        ring
      have hb1 : tetBary1 T y = c₁ := by
        dsimp [tetBary1, T]
        rw [hN1, hy_sub]
        have hdet1 : det3Vec (c₁ • (v₁ - v₀) + c₂ • (v₂ - v₀) + c₃ • (v₃ - v₀))
            (v₂ - v₀) (v₃ - v₀) = c₁ * tetDet T := by
          dsimp [tetDet, T]
          simp [det3Vec]
          ring
        rw [hdet1, mul_div_cancel_right₀ _ hD_ne]
      have hb2 : tetBary2 T y = c₂ := by
        dsimp [tetBary2, T]
        rw [hN2, hy_sub]
        have hdet2 : det3Vec (v₁ - v₀)
            (c₁ • (v₁ - v₀) + c₂ • (v₂ - v₀) + c₃ • (v₃ - v₀)) (v₃ - v₀) = c₂ * tetDet T := by
          dsimp [tetDet, T]
          simp [det3Vec]
          ring
        rw [hdet2, mul_div_cancel_right₀ _ hD_ne]
      have hb3 : tetBary3 T y = c₃ := by
        dsimp [tetBary3, T]
        rw [hN3, hy_sub]
        have hdet3 : det3Vec (v₁ - v₀) (v₂ - v₀)
            (c₁ • (v₁ - v₀) + c₂ • (v₂ - v₀) + c₃ • (v₃ - v₀)) = c₃ * tetDet T := by
          dsimp [tetDet, T]
          simp [det3Vec]
          ring
        rw [hdet3, mul_div_cancel_right₀ _ hD_ne]
      have hb0 : tetBary0 T y = c₀ := by
        dsimp [tetBary0]
        rw [hb1, hb2, hb3]
        linarith
      exact ⟨hb0, hb1, hb2, hb3⟩
    have hv0_bary : tetBary0 T v₀ = 1 ∧ tetBary1 T v₀ = 0 ∧ tetBary2 T v₀ = 0 ∧ tetBary3 T v₀ = 0 := by
      simpa using hBaryOfComb 1 0 0 0 (by ring)
    have hv1_bary : tetBary0 T v₁ = 0 ∧ tetBary1 T v₁ = 1 ∧ tetBary2 T v₁ = 0 ∧ tetBary3 T v₁ = 0 := by
      simpa using hBaryOfComb 0 1 0 0 (by ring)
    have hv2_bary : tetBary0 T v₂ = 0 ∧ tetBary1 T v₂ = 0 ∧ tetBary2 T v₂ = 1 ∧ tetBary3 T v₂ = 0 := by
      simpa using hBaryOfComb 0 0 1 0 (by ring)
    have hv3_bary : tetBary0 T v₃ = 0 ∧ tetBary1 T v₃ = 0 ∧ tetBary2 T v₃ = 0 ∧ tetBary3 T v₃ = 1 := by
      simpa using hBaryOfComb 0 0 0 1 (by ring)
    have hu01 : u₀ ≠ u₁ := fun h => by
      have hv : v₀ = v₁ := congrArg K₁.pos h
      have h1 := hv0_bary.1; rw [hv, hv1_bary.1] at h1; norm_num at h1
    have hu02 : u₀ ≠ u₂ := fun h => by
      have hv : v₀ = v₂ := congrArg K₁.pos h
      have h1 := hv0_bary.1; rw [hv, hv2_bary.1] at h1; norm_num at h1
    have hu03 : u₀ ≠ u₃ := fun h => by
      have hv : v₀ = v₃ := congrArg K₁.pos h
      have h1 := hv0_bary.1; rw [hv, hv3_bary.1] at h1; norm_num at h1
    have hu12 : u₁ ≠ u₂ := fun h => by
      have hv : v₁ = v₂ := congrArg K₁.pos h
      have h1 := hv1_bary.2.1; rw [hv, hv2_bary.2.1] at h1; norm_num at h1
    have hu13 : u₁ ≠ u₃ := fun h => by
      have hv : v₁ = v₃ := congrArg K₁.pos h
      have h1 := hv1_bary.2.1; rw [hv, hv3_bary.2.1] at h1; norm_num at h1
    have hu23 : u₂ ≠ u₃ := fun h => by
      have hv : v₂ = v₃ := congrArg K₁.pos h
      have h1 := hv2_bary.2.2.1; rw [hv, hv3_bary.2.2.1] at h1; norm_num at h1
    have hCellIff : ∀ y : R3, y ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T y ∧ 0 ≤ tetBary1 T y ∧ 0 ≤ tetBary2 T y ∧ 0 ≤ tetBary3 T y := by
      intro y
      simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      have hc1 : (inner ℝ (-tetNormal1 T) y ≤ inner ℝ (-tetNormal1 T) T.1) ↔ 0 ≤ tetBary1 T y := by
        rw [inner_neg_left, inner_neg_left, tetBary1]
        have hsub : inner ℝ (tetNormal1 T) (y - T.1) =
            inner ℝ (tetNormal1 T) y - inner ℝ (tetNormal1 T) T.1 := inner_sub_right _ _ _
        constructor
        · intro h
          exact div_nonneg (by linarith) (le_of_lt hD)
        · intro h
          have hnum : 0 ≤ inner ℝ (tetNormal1 T) (y - T.1) := by
            have := mul_nonneg h (le_of_lt hD)
            rwa [div_mul_cancel₀ _ hD_ne] at this
          linarith
      have hc2 : (inner ℝ (-tetNormal2 T) y ≤ inner ℝ (-tetNormal2 T) T.1) ↔ 0 ≤ tetBary2 T y := by
        rw [inner_neg_left, inner_neg_left, tetBary2]
        have hsub : inner ℝ (tetNormal2 T) (y - T.1) =
            inner ℝ (tetNormal2 T) y - inner ℝ (tetNormal2 T) T.1 := inner_sub_right _ _ _
        constructor
        · intro h
          exact div_nonneg (by linarith) (le_of_lt hD)
        · intro h
          have hnum : 0 ≤ inner ℝ (tetNormal2 T) (y - T.1) := by
            have := mul_nonneg h (le_of_lt hD)
            rwa [div_mul_cancel₀ _ hD_ne] at this
          linarith
      have hc3 : (inner ℝ (-tetNormal3 T) y ≤ inner ℝ (-tetNormal3 T) T.1) ↔ 0 ≤ tetBary3 T y := by
        rw [inner_neg_left, inner_neg_left, tetBary3]
        have hsub : inner ℝ (tetNormal3 T) (y - T.1) =
            inner ℝ (tetNormal3 T) y - inner ℝ (tetNormal3 T) T.1 := inner_sub_right _ _ _
        constructor
        · intro h
          exact div_nonneg (by linarith) (le_of_lt hD)
        · intro h
          have hnum : 0 ≤ inner ℝ (tetNormal3 T) (y - T.1) := by
            have := mul_nonneg h (le_of_lt hD)
            rwa [div_mul_cancel₀ _ hD_ne] at this
          linarith
      have hc0 : (inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
          0 ≤ tetBary0 T y := by
        have hsum_in : inner ℝ (tetNormal0 T) y - inner ℝ (tetNormal0 T) T.1 =
            inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
              inner ℝ (tetNormal3 T) (y - T.1) := by
          rw [← inner_sub_right]
          dsimp [tetNormal0]
          rw [inner_add_left, inner_add_left]
        have hsum_b : tetBary1 T y + tetBary2 T y + tetBary3 T y =
            (inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
              inner ℝ (tetNormal3 T) (y - T.1)) / tetDet T := by
          dsimp [tetBary1, tetBary2, tetBary3]
          ring
        dsimp [tetBary0]
        constructor
        · intro h
          have hle1 : tetBary1 T y + tetBary2 T y + tetBary3 T y ≤ 1 := by
            rw [hsum_b, div_le_one hD]
            linarith
          linarith
        · intro h
          have hle1 : (inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
              inner ℝ (tetNormal3 T) (y - T.1)) / tetDet T ≤ 1 := by
            rw [← hsum_b]
            linarith
          have hnum : inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
              inner ℝ (tetNormal3 T) (y - T.1) ≤ tetDet T := (div_le_one hD).mp hle1
          linarith
      rw [hc1, hc2, hc3, hc0]
      tauto
    have hContB1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hContB2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hContB3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hContB0 : Continuous (tetBary0 T) :=
      ((continuous_const.sub hContB1).sub hContB2).sub hContB3
    let O_T : Set R3 :=
      {y : R3 | 0 < tetBary0 T y ∧ 0 < tetBary1 T y ∧ 0 < tetBary2 T y ∧ 0 < tetBary3 T y}
    have hOpen_OT : IsOpen O_T :=
      (isOpen_lt continuous_const hContB0).inter
        ((isOpen_lt continuous_const hContB1).inter
          ((isOpen_lt continuous_const hContB2).inter (isOpen_lt continuous_const hContB3)))
    have hOT_sub_int : O_T ⊆ interior (polyCellSet (tetCell T)) := by
      refine interior_maximal (fun y hy => ?_) hOpen_OT
      rw [hCellIff]
      exact ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2.1, le_of_lt hy.2.2.2⟩
    have hIntNonempty : (interior (polyCellSet (tetCell T))).Nonempty := by
      let y_c : R3 := (1 / 4 : ℝ) • v₀ + (1 / 4 : ℝ) • v₁ + (1 / 4 : ℝ) • v₂ + (1 / 4 : ℝ) • v₃
      have hbc := hBaryOfComb (1 / 4) (1 / 4) (1 / 4) (1 / 4) (by norm_num)
      refine ⟨y_c, hOT_sub_int ?_⟩
      dsimp [O_T, y_c]
      rw [hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2]
      norm_num
    have hIntSub_OT : interior (polyCellSet (tetCell T)) ⊆ O_T := by
      intro y hy
      obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      let M : ℝ := ‖v₁ - v₀‖ + ‖v₂ - v₀‖ + ‖v₃ - v₀‖ + 1
      have hn1 : 0 ≤ ‖v₁ - v₀‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖v₂ - v₀‖ := norm_nonneg _
      have hn3 : 0 ≤ ‖v₃ - v₀‖ := norm_nonneg _
      have hM_pos : 0 < M := by dsimp [M]; linarith
      let δ : ℝ := r / (2 * M)
      have hδ_pos : 0 < δ := div_pos hr_pos (by linarith)
      have hδM : δ * M = r / 2 := by
        dsimp [δ]
        field_simp [ne_of_gt hM_pos]
      let b₀ := tetBary0 T y
      let b₁ := tetBary1 T y
      let b₂ := tetBary2 T y
      let b₃ := tetBary3 T y
      have hsum_y : b₀ + b₁ + b₂ + b₃ = 1 := hBarySum y
      have hy_eq : y = b₀ • v₀ + b₁ • v₁ + b₂ • v₂ + b₃ • v₃ := (hBaryRecon y).symm
      have hBallStep : ∀ w : R3, ‖w‖ < M → y + δ • w ∈ polyCellSet (tetCell T) := by
        intro w hw
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have hlt : δ * ‖w‖ < δ * M := mul_lt_mul_of_pos_left hw hδ_pos
        linarith
      have hb0_pos : 0 < b₀ := by
        have hz_mem : y + δ • (v₁ - v₀) ∈ polyCellSet (tetCell T) :=
          hBallStep (v₁ - v₀) (by dsimp [M]; linarith)
        have hz_eq : y + δ • (v₁ - v₀) =
            (b₀ - δ) • v₀ + (b₁ + δ) • v₁ + b₂ • v₂ + b₃ • v₃ := by
          rw [hy_eq]; ext i; simp; ring
        have hz_b0 : tetBary0 T (y + δ • (v₁ - v₀)) = b₀ - δ := by
          rw [hz_eq]
          exact (hBaryOfComb (b₀ - δ) (b₁ + δ) b₂ b₃ (by linarith)).1
        have hge : 0 ≤ tetBary0 T (y + δ • (v₁ - v₀)) := ((hCellIff _).mp hz_mem).1
        linarith
      have hb1_pos : 0 < b₁ := by
        have hz_mem : y + δ • (v₀ - v₁) ∈ polyCellSet (tetCell T) := by
          refine hBallStep (v₀ - v₁) ?_
          rw [norm_sub_rev]; dsimp [M]; linarith
        have hz_eq : y + δ • (v₀ - v₁) =
            (b₀ + δ) • v₀ + (b₁ - δ) • v₁ + b₂ • v₂ + b₃ • v₃ := by
          rw [hy_eq]; ext i; simp; ring
        have hz_b1 : tetBary1 T (y + δ • (v₀ - v₁)) = b₁ - δ := by
          rw [hz_eq]
          exact (hBaryOfComb (b₀ + δ) (b₁ - δ) b₂ b₃ (by linarith)).2.1
        have hge : 0 ≤ tetBary1 T (y + δ • (v₀ - v₁)) := ((hCellIff _).mp hz_mem).2.1
        linarith
      have hb2_pos : 0 < b₂ := by
        have hz_mem : y + δ • (v₀ - v₂) ∈ polyCellSet (tetCell T) := by
          refine hBallStep (v₀ - v₂) ?_
          rw [norm_sub_rev]; dsimp [M]; linarith
        have hz_eq : y + δ • (v₀ - v₂) =
            (b₀ + δ) • v₀ + b₁ • v₁ + (b₂ - δ) • v₂ + b₃ • v₃ := by
          rw [hy_eq]; ext i; simp; ring
        have hz_b2 : tetBary2 T (y + δ • (v₀ - v₂)) = b₂ - δ := by
          rw [hz_eq]
          exact (hBaryOfComb (b₀ + δ) b₁ (b₂ - δ) b₃ (by linarith)).2.2.1
        have hge : 0 ≤ tetBary2 T (y + δ • (v₀ - v₂)) := ((hCellIff _).mp hz_mem).2.2.1
        linarith
      have hb3_pos : 0 < b₃ := by
        have hz_mem : y + δ • (v₀ - v₃) ∈ polyCellSet (tetCell T) := by
          refine hBallStep (v₀ - v₃) ?_
          rw [norm_sub_rev]; dsimp [M]; linarith
        have hz_eq : y + δ • (v₀ - v₃) =
            (b₀ + δ) • v₀ + b₁ • v₁ + b₂ • v₂ + (b₃ - δ) • v₃ := by
          rw [hy_eq]; ext i; simp; ring
        have hz_b3 : tetBary3 T (y + δ • (v₀ - v₃)) = b₃ - δ := by
          rw [hz_eq]
          exact (hBaryOfComb (b₀ + δ) b₁ b₂ (b₃ - δ) (by linarith)).2.2.2
        have hge : 0 ≤ tetBary3 T (y + δ • (v₀ - v₃)) := ((hCellIff _).mp hz_mem).2.2.2
        linarith
      exact ⟨hb0_pos, hb1_pos, hb2_pos, hb3_pos⟩
    have hSum4 : ∀ {M : Type} [AddCommMonoid M] (g : Fin K₁.n → M),
        (∀ u : Fin K₁.n, u ∉ tetFinset t₁ → g u = 0) →
        ∑ u : Fin K₁.n, g u = g u₀ + g u₁ + g u₂ + g u₃ := by
      intro M _ g hg
      rw [← Finset.sum_subset (Finset.subset_univ (tetFinset t₁)) (fun u _ hu => hg u hu)]
      change ∑ u ∈ ({u₀, u₁, u₂, u₃} : Finset (Fin K₁.n)), g u = g u₀ + g u₁ + g u₂ + g u₃
      have hn0 : u₀ ∉ ({u₁, u₂, u₃} : Finset (Fin K₁.n)) := by simp [hu01, hu02, hu03]
      have hn1 : u₁ ∉ ({u₂, u₃} : Finset (Fin K₁.n)) := by simp [hu12, hu13]
      rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert (by simp [hu23]),
        Finset.sum_singleton]
      abel
    let w_T : R3 → (Fin K₁.n → ℝ) := fun y u =>
      if u = u₀ then tetBary0 T y
      else if u = u₁ then tetBary1 T y
      else if u = u₂ then tetBary2 T y
      else if u = u₃ then tetBary3 T y
      else 0
    have hwT_0 : ∀ y : R3, w_T y u₀ = tetBary0 T y := fun y => by simp [w_T]
    have hwT_1 : ∀ y : R3, w_T y u₁ = tetBary1 T y := fun y => by simp [w_T, hu01.symm]
    have hwT_2 : ∀ y : R3, w_T y u₂ = tetBary2 T y := fun y => by simp [w_T, hu02.symm, hu12.symm]
    have hwT_3 : ∀ y : R3, w_T y u₃ = tetBary3 T y := fun y => by
      simp [w_T, hu03.symm, hu13.symm, hu23.symm]
    have hwT_out : ∀ (y : R3) (u : Fin K₁.n), u ∉ tetFinset t₁ → w_T y u = 0 := by
      intro y u hu
      have hnu : u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂ ∧ u ≠ u₃ := by
        simpa [tetFinset, u₀, u₁, u₂, u₃] using hu
      simp [w_T, hnu.1, hnu.2.1, hnu.2.2.1, hnu.2.2.2]
    have hCont_wT : Continuous w_T := by
      refine continuous_pi fun u => ?_
      dsimp only [w_T]
      by_cases h0 : u = u₀
      · subst h0; simp only [↓reduceIte]; exact hContB0
      · simp only [h0, ↓reduceIte]
        by_cases h1 : u = u₁
        · subst h1; simp only [↓reduceIte]; exact hContB1
        · simp only [h1, ↓reduceIte]
          by_cases h2 : u = u₂
          · subst h2; simp only [↓reduceIte]; exact hContB2
          · simp only [h2, ↓reduceIte]
            by_cases h3 : u = u₃
            · subst h3; simp only [↓reduceIte]; exact hContB3
            · simp only [h3, ↓reduceIte]; exact continuous_const
    have hwT_simp_geom : ∀ y ∈ polyCellSet (tetCell T),
        w_T y ∈ simplexCarrier K₁.n (tetFinset t₁) ∧ K₁.geomMap (w_T y) = y := by
      intro y hy
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (hCellIff y).mp hy
      refine ⟨⟨?_, ?_, hwT_out y⟩, ?_⟩
      · intro u
        dsimp [w_T]
        split_ifs <;> linarith
      · have hs := hSum4 (w_T y) (hwT_out y)
        rw [hs, hwT_0, hwT_1, hwT_2, hwT_3]
        exact hBarySum y
      · unfold CombMan3.geomMap
        have hs := hSum4 (fun u : Fin K₁.n => (w_T y u) • K₁.pos u)
          (fun u hu => by rw [hwT_out y u hu, zero_smul])
        rw [hs, hwT_0, hwT_1, hwT_2, hwT_3]
        exact hBaryRecon y
    have hCellSimpIff : ∀ y : R3,
        y ∈ polyCellSet (tetCell T) ↔
          ∃ w ∈ simplexCarrier K₁.n (tetFinset t₁), K₁.geomMap w = y := by
      intro y
      constructor
      · intro hy
        exact ⟨w_T y, (hwT_simp_geom y hy).1, (hwT_simp_geom y hy).2⟩
      · rintro ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
        have hsum4_w : w u₀ + w u₁ + w u₂ + w u₃ = 1 := by
          rw [← hw_sum]
          exact (hSum4 w hw_supp).symm
        have hgeom_w : K₁.geomMap w = w u₀ • v₀ + w u₁ • v₁ + w u₂ • v₂ + w u₃ • v₃ := by
          unfold CombMan3.geomMap
          exact hSum4 (fun u : Fin K₁.n => (w u) • K₁.pos u)
            (fun u hu => by rw [hw_supp u hu, zero_smul])
        rw [hCellIff, hgeom_w]
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hBaryOfComb (w u₀) (w u₁) (w u₂) (w u₃) hsum4_w
        rw [hb0, hb1, hb2, hb3]
        exact ⟨hw_nn u₀, hw_nn u₁, hw_nn u₂, hw_nn u₃⟩
    have hBaryEq_wT : ∀ y ∈ polyCellSet (tetCell T),
        csus_baryCoords K₀ y = w_T y := by
      intro y hy
      obtain ⟨hw_simp, hw_geom⟩ := hwT_simp_geom y hy
      have hw_carr : w_T y ∈ K₁.carrier := ⟨t₁, ht₁, hw_simp⟩
      have hex : ∃ w ∈ (sdCombMan K₀).carrier, (sdCombMan K₀).geomMap w = y :=
        ⟨w_T y, hw_carr, hw_geom⟩
      have hdef : csus_baryCoords K₀ y = Classical.choose hex := by
        simp only [csus_baryCoords, hex, ↓reduceDIte]
      rw [hdef]
      obtain ⟨hch_carr, hch_geom⟩ := Classical.choose_spec hex
      exact hK1_inj hch_carr hw_carr (hch_geom.trans hw_geom.symm)
    have hBaryLocal : ∀ y ∈ polyCellSet (tetCell T),
        csus_baryCoords K₀ y ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
        K₁.geomMap (csus_baryCoords K₀ y) = y := by
      intro y hy
      rw [hBaryEq_wT y hy]
      exact hwT_simp_geom y hy
    have hContOnLocal : ContinuousOn (csus_baryCoords K₀) (polyCellSet (tetCell T)) :=
      hCont_wT.continuousOn.congr (fun y hy => hBaryEq_wT y hy)
    have hIntSupp : ∀ y ∈ interior (polyCellSet (tetCell T)), ∀ u : Fin K₁.n,
        0 < csus_baryCoords K₀ y u ↔ u ∈ tetFinset t₁ := by
      intro y hy u
      rw [hBaryEq_wT y (interior_subset hy)]
      obtain ⟨hb0, hb1, hb2, hb3⟩ := hIntSub_OT hy
      change 0 < w_T y u ↔ u ∈ ({u₀, u₁, u₂, u₃} : Finset (Fin K₁.n))
      by_cases h0 : u = u₀
      · subst h0; rw [hwT_0]; simp [hb0]
      · by_cases h1 : u = u₁
        · subst h1; rw [hwT_1]; simp [hb1]
        · by_cases h2 : u = u₂
          · subst h2; rw [hwT_2]; simp [hb2]
          · by_cases h3 : u = u₃
            · subst h3; rw [hwT_3]; simp [hb3]
            · simp [w_T, h0, h1, h2, h3]
    have hAffF2 : ∃ (w_f2 : R3) (d_f2 : ℝ),
        ∀ y ∈ polyCellSet (tetCell T),
          csus_f2 K₀ V_S₀ y = inner ℝ w_f2 y + d_f2 := by
      let c₀ : ℝ := if u₀ ∈ V_S₁ then 0 else 1
      let c₁ : ℝ := if u₁ ∈ V_S₁ then 0 else 1
      let c₂ : ℝ := if u₂ ∈ V_S₁ then 0 else 1
      let c₃ : ℝ := if u₃ ∈ V_S₁ then 0 else 1
      let w_f2 : R3 :=
        ((c₁ - c₀) / tetDet T) • tetNormal1 T +
        ((c₂ - c₀) / tetDet T) • tetNormal2 T +
        ((c₃ - c₀) / tetDet T) • tetNormal3 T
      let d_f2 : ℝ := c₀ - inner ℝ w_f2 v₀
      refine ⟨w_f2, d_f2, fun y hy => ?_⟩
      unfold csus_f2
      change ∑ u ∈ Finset.univ \ V_S₁, csus_baryCoords K₀ y u = inner ℝ w_f2 y + d_f2
      rw [hBaryEq_wT y hy]
      let g : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then 0 else w_T y u
      have hSumSdiff : ∑ u ∈ Finset.univ \ V_S₁, w_T y u = ∑ u : Fin K₁.n, g u := by
        have h1 : ∑ u ∈ Finset.univ \ V_S₁, w_T y u = ∑ u ∈ Finset.univ \ V_S₁, g u := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hnu : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
          simp [g, hnu]
        rw [h1]
        exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
          have hmem : u ∈ V_S₁ := by
            by_contra hnu
            exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnu⟩)
          simp [g, hmem]
      have hs4 := hSum4 g (fun u hu => by dsimp [g]; rw [hwT_out y u hu, ite_self])
      rw [hSumSdiff, hs4]
      have hg0 : g u₀ = c₀ * tetBary0 T y := by
        dsimp [g, c₀]; rw [hwT_0]; split_ifs <;> ring
      have hg1 : g u₁ = c₁ * tetBary1 T y := by
        dsimp [g, c₁]; rw [hwT_1]; split_ifs <;> ring
      have hg2 : g u₂ = c₂ * tetBary2 T y := by
        dsimp [g, c₂]; rw [hwT_2]; split_ifs <;> ring
      have hg3 : g u₃ = c₃ * tetBary3 T y := by
        dsimp [g, c₃]; rw [hwT_3]; split_ifs <;> ring
      rw [hg0, hg1, hg2, hg3]
      have hInnerExpand : inner ℝ w_f2 y + d_f2 =
          c₀ + ((c₁ - c₀) / tetDet T) * inner ℝ (tetNormal1 T) (y - v₀) +
               ((c₂ - c₀) / tetDet T) * inner ℝ (tetNormal2 T) (y - v₀) +
               ((c₃ - c₀) / tetDet T) * inner ℝ (tetNormal3 T) (y - v₀) := by
        have hsub : inner ℝ w_f2 y + d_f2 = c₀ + inner ℝ w_f2 (y - v₀) := by
          dsimp [d_f2]
          rw [inner_sub_right]
          ring
        rw [hsub]
        dsimp [w_f2]
        rw [inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
        ring
      rw [hInnerExpand]
      dsimp [tetBary0, tetBary1, tetBary2, tetBary3, T]
      ring
    exact ⟨hAffF2, hCellSimpIff, hBaryLocal, hContOnLocal, hIntNonempty, hIntSupp⟩

  let cellOf : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n → PolyCell3 :=
    fun t₁ => tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
  let cells : List PolyCell3 := K₁.tets.map cellOf
  have hUnionEq : W_core = {y : R3 | ∃ t₁ ∈ K₁.tets, y ∈ polyCellSet (cellOf t₁)} := by
    rw [← hK1_img]
    ext y
    simp only [Set.mem_image, CombMan3.carrier, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨t₁, ht₁, hw_simp⟩, rfl⟩
      exact ⟨t₁, ht₁, ((hTetLocal t₁ ht₁).2.1 (K₁.geomMap w)).mpr ⟨w, hw_simp, rfl⟩⟩
    · rintro ⟨t₁, ht₁, hy_cell⟩
      obtain ⟨w, hw_simp, hw_eq⟩ := ((hTetLocal t₁ ht₁).2.1 y).mp hy_cell
      exact ⟨w, ⟨t₁, ht₁, hw_simp⟩, hw_eq⟩
  have hPartW : IsPolyCellPartition W_core cells := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨t₁, ht₁, rfl⟩
      exact (hTetLocal t₁ ht₁).2.2.2.2.1
    · intro i j hij
      have hCellsLen : cells.length = K₁.tets.length := List.length_map _
      have hi : i.val < K₁.tets.length := hCellsLen ▸ i.isLt
      have hj : j.val < K₁.tets.length := hCellsLen ▸ j.isLt
      rw [Set.disjoint_left]
      intro y hyi hyj
      have hyi' : y ∈ interior (polyCellSet (cellOf (K₁.tets[i.val]'hi))) := by
        have hgi : cells[i] = cellOf (K₁.tets[i.val]'hi) := List.getElem_map _
        rwa [← hgi]
      have hyj' : y ∈ interior (polyCellSet (cellOf (K₁.tets[j.val]'hj))) := by
        have hgj : cells[j] = cellOf (K₁.tets[j.val]'hj) := List.getElem_map _
        rwa [← hgj]
      have hSupp_i := (hTetLocal (K₁.tets[i.val]'hi) (List.getElem_mem hi)).2.2.2.2.2 y hyi'
      have hSupp_j := (hTetLocal (K₁.tets[j.val]'hj) (List.getElem_mem hj)).2.2.2.2.2 y hyj'
      have hFinEq : tetFinset (K₁.tets[i.val]'hi) = tetFinset (K₁.tets[j.val]'hj) := by
        ext u
        rw [← hSupp_i u, hSupp_j u]
      have hMapLen : (K₁.tets.map tetFinset).length = K₁.tets.length := List.length_map _
      have hi_m : i.val < (K₁.tets.map tetFinset).length := hMapLen.symm ▸ hi
      have hj_m : j.val < (K₁.tets.map tetFinset).length := hMapLen.symm ▸ hj
      have hGetEq : (K₁.tets.map tetFinset)[i.val]'hi_m = (K₁.tets.map tetFinset)[j.val]'hj_m := by
        rw [List.getElem_map, List.getElem_map]
        exact hFinEq
      have hIdxEq : i.val = j.val := (hK1_nodup.getElem_inj_iff).mp hGetEq
      exact hij (Fin.ext hIdxEq)
    · rw [hUnionEq]
      ext y
      simp only [cells, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨t₁, ht₁, hy⟩
        exact ⟨cellOf t₁, ⟨t₁, ht₁, rfl⟩, hy⟩
      · rintro ⟨_, ⟨t₁, ht₁, rfl⟩, hy⟩
        exact ⟨t₁, ht₁, hy⟩
  have hCoverCont : ∀ L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      (∀ t₁ ∈ L, t₁ ∈ K₁.tets) →
      IsClosed {y : R3 | ∃ t₁ ∈ L, y ∈ polyCellSet (cellOf t₁)} ∧
      ContinuousOn (csus_baryCoords K₀)
        {y : R3 | ∃ t₁ ∈ L, y ∈ polyCellSet (cellOf t₁)} := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEmpty : {y : R3 | ∃ t₁ ∈ ([] : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
          y ∈ polyCellSet (cellOf t₁)} = ∅ := by
        ext y; simp
      rw [hEmpty]
      exact ⟨isClosed_empty, continuousOn_empty _⟩
    | cons t₁ ts ih =>
      intro hSub
      obtain ⟨hCl_ts, hCont_ts⟩ := ih (fun t ht => hSub t (List.mem_cons_of_mem t₁ ht))
      have ht₁_mem : t₁ ∈ K₁.tets := hSub t₁ List.mem_cons_self
      have hSetEq : {y : R3 | ∃ t ∈ t₁ :: ts, y ∈ polyCellSet (cellOf t)} =
          polyCellSet (cellOf t₁) ∪ {y : R3 | ∃ t ∈ ts, y ∈ polyCellSet (cellOf t)} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_union, List.mem_cons, exists_eq_or_imp]
      rw [hSetEq]
      exact ⟨(hClosedCell (cellOf t₁)).union hCl_ts,
        ((hTetLocal t₁ ht₁_mem).2.2.2.1).union_of_isClosed hCont_ts
          (hClosedCell (cellOf t₁)) hCl_ts⟩
  have hContBary : ContinuousOn (csus_baryCoords K₀) W_core := by
    rw [hUnionEq]
    exact (hCoverCont K₁.tets (fun _ ht => ht)).2
  have hContF2 : ContinuousOn (csus_f2 K₀ V_S₀) W_core := by
    change ContinuousOn (fun y => ∑ u ∈ Finset.univ \ V_S₁, csus_baryCoords K₀ y u) W_core
    exact continuousOn_finsetSum (Finset.univ \ V_S₁) fun u _ =>
      (continuous_apply u).comp_continuousOn hContBary
  have hGlobalProps : ∀ y ∈ W_core,
      csus_baryCoords K₀ y ∈ K₁.carrier ∧
      K₁.geomMap (csus_baryCoords K₀ y) = y ∧
      0 ≤ csus_f2 K₀ V_S₀ y ∧
      csus_f2 K₀ V_S₀ y ≤ 1 ∧
      (csus_f2 K₀ V_S₀ y = 0 ↔ y ∈ F_core) := by
    intro y hyW
    have hyUnion : ∃ t₁ ∈ K₁.tets, y ∈ polyCellSet (cellOf t₁) := by
      rwa [hUnionEq] at hyW
    obtain ⟨t₁, ht₁, hyCell⟩ := hyUnion
    obtain ⟨hw_simp, hw_geom⟩ := (hTetLocal t₁ ht₁).2.2.1 y hyCell
    let w := csus_baryCoords K₀ y
    have hw_carr : w ∈ K₁.carrier := ⟨t₁, ht₁, hw_simp⟩
    have hf2_nn : 0 ≤ csus_f2 K₀ V_S₀ y :=
      Finset.sum_nonneg fun u _ => hw_simp.1 u
    have hf2_le : csus_f2 K₀ V_S₀ y ≤ 1 := by
      unfold csus_f2
      calc ∑ u ∈ Finset.univ \ V_S₁, w u
          ≤ ∑ u ∈ (Finset.univ : Finset (Fin K₁.n)), w u :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun u _ _ => hw_simp.1 u
        _ = 1 := hw_simp.2.1
    have hf2_zero : csus_f2 K₀ V_S₀ y = 0 ↔ y ∈ F_core := by
      unfold csus_f2
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw_simp.1 u)]
      have hSuppIff : (∀ u ∈ Finset.univ \ V_S₁, w u = 0) ↔
          (∀ u : Fin K₁.n, 0 < w u → u ∈ V_S₁) := by
        constructor
        · intro h0 u hpos
          by_contra hnu
          have hz : w u = 0 := h0 u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnu⟩)
          linarith
        · intro hfull u hu
          have hnu : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
          rcases lt_or_eq_of_le (hw_simp.1 u) with hpos | heq
          · exact absurd (hfull u hpos) hnu
          · exact heq.symm
      rw [hSuppIff, ← hK1_full w hw_carr, hw_geom]
    exact ⟨hw_carr, hw_geom, hf2_nn, hf2_le, hf2_zero⟩
  refine ⟨⟨hPartW, hContBary, hContF2, hGlobalProps, ?_⟩, hPolySplit⟩
  intro t₁ ht₁
  obtain ⟨hAff, hIff, hBary, _, _, _⟩ := hTetLocal t₁ ht₁
  exact ⟨hAff, hIff, hBary⟩


theorem csus_ccb_psi_bic_flat_collar_and_core_cells : csus_ccb_PolySplitSpec →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ),
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      ContinuousOn Φ_col (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      IsCompact V_out →
      IsOpen O_sub →
      annSurfCarrier K ⊆ V_out \ O_sub →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_ccb_IsCramerBase (compCoreShell V_out O_sub Φ_col r₁ r₂)
        {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
        K₀ V_S₀ →
      ∃ cells_core : List PolyCell3,
        csus_ccb_IsCoreScalarSpec V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
          K₀ V_S₀ sideOfSimp cells_core :=
by
  intro hPolySplit V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
    cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp
    hδ_pos hδ_le hr₁_lo hr₁_lt hr₁'_hi hr₂'_lo hr₂'_lt hr₂_hi
    hCont_Φcol hMaps_Φcol hComp_V hOpen_Osub hSub_K hBase hCramer
  classical
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₁ : CombMan3 := sdCombMan K₀
  let V_S₁ : Finset (Fin K₁.n) := csus_VS1 K₀ V_S₀
  let Ψ_K : R3 → ℝ := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic : R3 → ℝ := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let r_a : ℝ := csus_rA r₁' δ_col
  let r_b : ℝ := csus_rB r₁' δ_col
  let r_c : ℝ := csus_rC r₂' δ_col
  let r_d : ℝ := csus_rD r₂' δ_col
  let tetOf : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → PolyCell3 :=
    fun t₁ => tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)

  
  rcases hBase with ⟨_, _, hη₀_pos, hη₀_le, hc_eta,
    _, _, _, _, _, _, _, _,
    _, _, _, _, _,
    _, _, _, _, _,
    _, _, _, hK1_full_raw,
    _, _, _, hStar_block_raw, hVS1_col_raw, hNonVS1_col_raw, hTet_base_raw, _⟩
  rcases hCramer with ⟨hPart_K1_raw, _, _, hCramer_pt_raw, hCramer_tet_raw⟩

  have hPart_K1 : IsPolyCellPartition W_core (K₁.tets.map tetOf) := hPart_K1_raw
  have hCramer_pt : ∀ y ∈ W_core,
      csus_baryCoords K₀ y ∈ K₁.carrier ∧
      K₁.geomMap (csus_baryCoords K₀ y) = y ∧
      0 ≤ csus_f2 K₀ V_S₀ y ∧
      csus_f2 K₀ V_S₀ y ≤ 1 ∧
      (csus_f2 K₀ V_S₀ y = 0 ↔ y ∈ F_core) := hCramer_pt_raw
  have hCramer_tet : ∀ t₁ ∈ K₁.tets,
      (∃ (w_f2 : R3) (d_f2 : ℝ),
        ∀ y ∈ polyCellSet (tetOf t₁), csus_f2 K₀ V_S₀ y = inner ℝ w_f2 y + d_f2) ∧
      (∀ y : R3,
        y ∈ polyCellSet (tetOf t₁) ↔
          ∃ w ∈ simplexCarrier K₁.n (tetFinset t₁), K₁.geomMap w = y) ∧
      (∀ y ∈ polyCellSet (tetOf t₁),
        csus_baryCoords K₀ y ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
        K₁.geomMap (csus_baryCoords K₀ y) = y) := hCramer_tet_raw
  have hK1_full : ∀ w ∈ K₁.carrier, K₁.geomMap w ∈ F_core ↔
      ∀ u : Fin K₁.n, 0 < w u → u ∈ V_S₁ := hK1_full_raw
  have hStar_block : ∀ t₁ ∈ K₁.tets,
      (tetFinset t₁ ∩ V_S₁).Nonempty → ¬ (tetFinset t₁ ⊆ V_S₁) →
      ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
        ∀ u ∈ tetFinset t₁ \ V_S₁, u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅ := hStar_block_raw
  have hVS1_col : ∀ u ∈ V_S₁,
      (plTorusDist (Φ_col (K₁.pos u)) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col (K₁.pos u))) →
      3 / 2 ≤ (Φ_col (K₁.pos u)) 0 ∧ (Φ_col (K₁.pos u)) 1 = c := hVS1_col_raw
  have hNonVS1_col : ∀ u ∈ Finset.univ \ V_S₁,
      0 ≤ (Φ_col (K₁.pos u)) 0 →
      (plTorusDist (Φ_col (K₁.pos u)) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col (K₁.pos u))) →
      4 * η₀ ≤ |(Φ_col (K₁.pos u)) 1 - c| ∧
        ((sdSimplexDef K₀ u ∩ V_S₀).Nonempty →
          0 < sideOfSimp (sdSimplexDef K₀ u) * ((Φ_col (K₁.pos u)) 1 - c)) := hNonVS1_col_raw
  have hTet_base := hTet_base_raw

  
  have hra_gt : r₁' < r_a := by dsimp only [r_a, csus_rA]; linarith
  have hrb_gt : r_a < r_b := by dsimp only [r_a, r_b, csus_rA, csus_rB]; linarith
  have hrb_hi : r_b < 39 / 128 + δ_col := by dsimp only [r_b, csus_rB]; linarith
  have hrc_lo : 57 / 128 - δ_col < r_c := by dsimp only [r_c, csus_rC]; linarith
  have hrd_gt : r_c < r_d := by dsimp only [r_c, r_d, csus_rC, csus_rD]; linarith
  have hrd_lt : r_d < r₂' := by dsimp only [r_d, csus_rD]; linarith
  have hrb_lt_rc : r_b < r_c := by linarith

  have hTheta_nonneg : ∀ y : R3, 0 ≤ csus_theta Φ_col r₁' r₂' δ_col y := by
    intro y
    dsimp only [csus_theta]
    exact le_min zero_le_one (le_min (le_max_left _ _) (le_max_left _ _))

  have hTheta_one : ∀ y : R3,
      r_b ≤ plTorusDist (Φ_col y) → plTorusDist (Φ_col y) ≤ r_c →
      csus_theta Φ_col r₁' r₂' δ_col y = 1 := by
    intro y hlo hhi
    dsimp only [csus_theta]
    change min 1 (min (max 0 ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)))
      (max 0 ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c)))) = 1
    have hba : 0 < r_b - r_a := by linarith
    have hdc : 0 < r_d - r_c := by linarith
    have h1 : 1 ≤ (plTorusDist (Φ_col y) - r_a) / (r_b - r_a) :=
      (one_le_div hba).mpr (by linarith)
    have h2 : 1 ≤ (r_d - plTorusDist (Φ_col y)) / (r_d - r_c) :=
      (one_le_div hdc).mpr (by linarith)
    exact min_eq_left (le_min (le_trans h1 (le_max_right _ _)) (le_trans h2 (le_max_right _ _)))

  have hTheta_zero : ∀ y : R3,
      (plTorusDist (Φ_col y) ≤ r_a ∨ r_d ≤ plTorusDist (Φ_col y)) →
      csus_theta Φ_col r₁' r₂' δ_col y = 0 := by
    intro y hflat
    dsimp only [csus_theta]
    change min 1 (min (max 0 ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)))
      (max 0 ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c)))) = 0
    have hba : 0 ≤ r_b - r_a := by linarith
    have hdc : 0 ≤ r_d - r_c := by linarith
    rcases hflat with hle | hge
    · have hq : (plTorusDist (Φ_col y) - r_a) / (r_b - r_a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hba
      rw [max_eq_left hq, min_eq_left (le_max_left 0 _), min_eq_right zero_le_one]
    · have hq : (r_d - plTorusDist (Φ_col y)) / (r_d - r_c) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hdc
      rw [max_eq_left hq, min_eq_right (le_max_left 0 _), min_eq_right zero_le_one]

  
  have hPsi_in : ∀ y : R3, csus_inCollarZone Φ_col r₁' r₂' δ_col y →
      Ψ_K y = min 1 (max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y)
        (|(Φ_col y) 1 - c| / (2 * η₀)) - csus_theta Φ_col r₁' r₂' δ_col y)
        (csus_f2 K₀ V_S₀ y)) := by
    intro y hz
    dsimp only [Ψ_K, csus_psiFn]
    exact if_pos hz

  have hPsi_out : ∀ y : R3, ¬ csus_inCollarZone Φ_col r₁' r₂' δ_col y →
      Ψ_K y = csus_f2 K₀ V_S₀ y := by
    intro y hnz
    dsimp only [Ψ_K, csus_psiFn]
    exact if_neg hnz

  have hMemW_tet : ∀ y ∈ W_core, ∃ t₁ ∈ K₁.tets, y ∈ polyCellSet (tetOf t₁) := by
    intro y hy
    have hy' : y ∈ {x : R3 | ∃ H ∈ K₁.tets.map tetOf, x ∈ polyCellSet H} := by
      rwa [← hPart_K1.2.2]
    rcases hy' with ⟨_, hH_mem, hy_tet⟩
    rcases List.mem_map.mp hH_mem with ⟨t₁, ht₁, rfl⟩
    exact ⟨t₁, ht₁, hy_tet⟩

  have hBic_neg : ∀ y : R3,
      ¬ (∃ u ∈ Finset.univ \ V_S₁, 0 < csus_baryCoords K₀ y u) →
      Φ_bic y = 0 := by
    intro y hne
    dsimp only [Φ_bic, csus_bicFn]
    split_ifs with h
    · rcases h with ⟨u, hu, hpos⟩
      have hu' := (@Finset.mem_sdiff (Fin (sdCombMan K₀).n)
        (fun a b => Classical.propDecidable (a = b)) Finset.univ (csus_VS1 K₀ V_S₀) u).mp hu
      exact False.elim (hne ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu'.2⟩, hpos⟩)
    · rfl

  have hBic_pos : ∀ (y : R3) (s : ℝ),
      (∀ u ∈ Finset.univ \ V_S₁, 0 < csus_baryCoords K₀ y u →
        sideOfSimp (sdSimplexDef K₀ u) = s) →
      (∃ u ∈ Finset.univ \ V_S₁, 0 < csus_baryCoords K₀ y u) →
      Φ_bic y = s * Ψ_K y := by
    intro y s hall hex
    dsimp only [Φ_bic, csus_bicFn, Ψ_K]
    split_ifs with h
    · have hspec := Classical.choose_spec h
      have hu' := (@Finset.mem_sdiff (Fin (sdCombMan K₀).n)
        (fun a b => Classical.propDecidable (a = b)) Finset.univ (csus_VS1 K₀ V_S₀)
        (Classical.choose h)).mp hspec.1
      have hu_mem : Classical.choose h ∈ Finset.univ \ V_S₁ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu'.2⟩
      have h_eq : sideOfSimp (sdSimplexDef K₀ (Classical.choose h)) = s :=
        hall (Classical.choose h) hu_mem hspec.2
      rw [h_eq]
    · rcases hex with ⟨u, hu, hpos⟩
      have hu_cls := (@Finset.mem_sdiff (Fin (sdCombMan K₀).n)
        (fun a b => Classical.propDecidable (a = b)) Finset.univ (csus_VS1 K₀ V_S₀) u).mpr
        ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩
      exact False.elim (h ⟨u, hu_cls, hpos⟩)

  have hBlockVert_unpack : ∀ {u : Fin K₁.n} {sgn : ℝ},
      u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅ →
      (sdSimplexDef K₀ u ∩ V_S₀).Nonempty ∧ sideOfSimp (sdSimplexDef K₀ u) = sgn := by
    intro u sgn hbu
    dsimp only [csus_blockVerts] at hbu
    have hprop := (@Finset.mem_filter (Fin (sdCombMan K₀).n) _
      (fun a => Classical.propDecidable _) Finset.univ u).mp hbu
    rcases hprop.2.2.1 with ⟨v, hv⟩
    have hv' := (@Finset.mem_inter (Fin K₀.n)
      (fun a b => Classical.propDecidable (a = b)) v (sdSimplexDef K₀ u) V_S₀).mp hv
    exact ⟨⟨v, Finset.mem_inter.mpr hv'⟩, hprop.2.2.2.2⟩

  have hf2_sum_eq : ∀ y : R3,
      csus_f2 K₀ V_S₀ y = ∑ u ∈ Finset.univ \ V_S₁, csus_baryCoords K₀ y u :=
    fun _ => rfl

  have hf2_zero_of_all : ∀ y : R3,
      (∀ u ∈ Finset.univ \ V_S₁, csus_baryCoords K₀ y u = 0) →
      csus_f2 K₀ V_S₀ y = 0 := by
    intro y hall
    rw [hf2_sum_eq y]
    exact Finset.sum_eq_zero hall

  have hf2_one_of_disj : ∀ y : R3,
      (∑ u : Fin K₁.n, csus_baryCoords K₀ y u = 1) →
      (∀ u ∈ V_S₁, csus_baryCoords K₀ y u = 0) →
      csus_f2 K₀ V_S₀ y = 1 := by
    intro y hsum1 hall
    rw [hf2_sum_eq y]
    have hsdiff := Finset.sum_sdiff (s₁ := V_S₁) (s₂ := Finset.univ)
      (f := csus_baryCoords K₀ y) (Finset.subset_univ V_S₁)
    have hzero : ∑ u ∈ V_S₁, csus_baryCoords K₀ y u = 0 := Finset.sum_eq_zero hall
    linarith

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hComp_W : IsCompact (V_out \ O_sub) := hComp_V.diff hOpen_Osub
  have hClosed_W : IsClosed (V_out \ O_sub) := hComp_W.isClosed
  have hCont_r : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) (V_out \ O_sub) :=
    hCont_dist.comp_continuousOn hCont_Φcol
  have hWcore_eq : W_core =
      (V_out \ O_sub) ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r₁ r₂ := by
    ext y
    dsimp only [W_core, compCoreShell]
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
  have hClosed_Wcore : IsClosed W_core := by
    rw [hWcore_eq]
    exact ContinuousOn.preimage_isClosed_of_isClosed hCont_r hClosed_W isClosed_Icc
  have hComp_Wcore : IsCompact W_core :=
    IsCompact.of_isClosed_subset hComp_W hClosed_Wcore (fun y hy => hy.1)

  have hBounds_Ψ : ∀ y ∈ W_core,
      0 ≤ csus_f2 K₀ V_S₀ y ∧ csus_f2 K₀ V_S₀ y ≤ Ψ_K y ∧ Ψ_K y ≤ 1 := by
    intro y hy
    have hf2_0 : 0 ≤ csus_f2 K₀ V_S₀ y := (hCramer_pt y hy).2.2.1
    have hf2_1 : csus_f2 K₀ V_S₀ y ≤ 1 := (hCramer_pt y hy).2.2.2.1
    refine ⟨hf2_0, ?_⟩
    by_cases hz : csus_inCollarZone Φ_col r₁' r₂' δ_col y
    · rw [hPsi_in y hz]
      exact ⟨le_min hf2_1 (le_max_right _ _), min_le_left _ _⟩
    · rw [hPsi_out y hz]
      exact ⟨le_rfl, hf2_1⟩

  
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hBasisR3 : ∀ y : R3, y = (y 0) • e₀ + (y 1) • e₁ + (y 2) • e₂ := by
    intro y; ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]

  have hAffR : ∀ L : R3 →ᵃ[ℝ] ℝ, ∃ (w : R3) (d : ℝ), ∀ y : R3, L y = inner ℝ w y + d := by
    intro L
    refine ⟨BraidClosure.mkR3 (L.linear e₀) (L.linear e₁) (L.linear e₂), L 0, ?_⟩
    intro y
    have hy_vadd : L y = L.linear y + L 0 := by
      simpa [vsub_eq_sub, vadd_eq_add] using L.map_vadd 0 y
    rw [hy_vadd]
    conv_lhs => rw [hBasisR3 y]
    simp only [map_add, map_smul, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
      BraidClosure.mkR3, e₀, e₁, e₂]
    simp

  have hAffR3 : ∀ (A : R3 →ᵃ[ℝ] R3) (k : Fin 3),
      ∃ (w : R3) (d : ℝ), ∀ y : R3, (A y) k = inner ℝ w y + d := by
    intro A k
    refine ⟨BraidClosure.mkR3 ((A.linear e₀) k) ((A.linear e₁) k) ((A.linear e₂) k),
      (A 0) k, ?_⟩
    intro y
    have hy_vadd : A y = A.linear y + A 0 := by
      simpa [vsub_eq_sub, vadd_eq_add] using A.map_vadd 0 y
    rw [hy_vadd]
    conv_lhs => rw [hBasisR3 y]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_three, BraidClosure.mkR3, e₀, e₁, e₂]
    simp

  have hTetSubW : ∀ t₁ ∈ K₁.tets, polyCellSet (tetOf t₁) ⊆ W_core := by
    intro t₁ ht₁ y hy
    rw [hPart_K1.2.2]
    exact ⟨tetOf t₁, List.mem_map_of_mem ht₁, hy⟩

  have hVertInTet : ∀ t₁ ∈ K₁.tets, ∀ u ∈ tetFinset t₁, K₁.pos u ∈ polyCellSet (tetOf t₁) := by
    intro t₁ ht₁ u hu
    rw [(hCramer_tet t₁ ht₁).2.1]
    refine ⟨fun v => if v = u then 1 else 0, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v; dsimp only; split_ifs <;> norm_num
    · simp
    · intro v hv; dsimp only; exact if_neg (fun hvu : v = u => hv (hvu ▸ hu))
    · simp [CombMan3.geomMap]

  have hTetConv : ∀ t₁ ∈ K₁.tets, ∀ (f : R3 → ℝ),
      (∃ (w₀ : R3) (d₀ : ℝ), ∀ z ∈ polyCellSet (tetOf t₁), f z = inner ℝ w₀ z + d₀) →
      ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
        f (K₁.geomMap w) = ∑ u : Fin K₁.n, w u * f (K₁.pos u) := by
    intro t₁ ht₁ f ⟨w₀, d₀, hf⟩ w hw
    have hgeom_mem : K₁.geomMap w ∈ polyCellSet (tetOf t₁) :=
      ((hCramer_tet t₁ ht₁).2.1 _).mpr ⟨w, hw, rfl⟩
    rw [hf _ hgeom_mem]
    have h1 : d₀ = (∑ u : Fin K₁.n, w u) * d₀ := by rw [hw.2.1, one_mul]
    have h2 : inner ℝ w₀ (K₁.geomMap w) = ∑ u : Fin K₁.n, w u * inner ℝ w₀ (K₁.pos u) := by
      dsimp only [CombMan3.geomMap]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [inner_smul_right]
    rw [h2, h1, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ tetFinset t₁
    · rw [← mul_add, hf (K₁.pos u) (hVertInTet t₁ ht₁ u hu)]
    · rw [hw.2.2 u hu]; ring

  have hTetRcuts : ∀ t₁ ∈ K₁.tets,
      ((∀ y ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col y) ≤ r_b) ∨
       (∀ y ∈ polyCellSet (tetOf t₁), r_b ≤ plTorusDist (Φ_col y))) ∧
      ((∀ y ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col y) ≤ r_c) ∨
       (∀ y ∈ polyCellSet (tetOf t₁), r_c ≤ plTorusDist (Φ_col y))) := by
    intro t₁ ht₁
    have hrc := (hTet_base t₁ ht₁).2.2.2.2.2.1
    exact ⟨hrc r_b (by simp [r_b]), hrc r_c (by simp [r_c])⟩

  
  have hClosedPoly : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p Hs ih =>
      have hEq : polyCellSet (p :: Hs) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet Hs := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hOpenCover : ∀ (Cs : List (Set R3)) (U : Set R3),
      (∀ C ∈ Cs, IsClosed C) → IsOpen U → U.Nonempty → U ⊆ {x : R3 | ∃ C ∈ Cs, x ∈ C} →
      ∃ C ∈ Cs, (U ∩ interior C).Nonempty := by
    intro Cs
    induction Cs with
    | nil =>
      intro U _ _ ⟨x, hx⟩ hSub
      rcases hSub hx with ⟨_, hmem, _⟩
      cases hmem
    | cons C Cs' ih =>
      intro U hClosed hOpenU hNonemptyU hSub
      by_cases hDiff : (U \ C).Nonempty
      · have hOpenDiff : IsOpen (U \ C) := hOpenU.sdiff (hClosed C List.mem_cons_self)
        have hSubDiff : U \ C ⊆ {x : R3 | ∃ C' ∈ Cs', x ∈ C'} := by
          intro x ⟨hxU, hxC⟩
          rcases hSub hxU with ⟨C₀, hC₀_mem, hxC₀⟩
          rcases List.mem_cons.mp hC₀_mem with rfl | hmem'
          · exact False.elim (hxC hxC₀)
          · exact ⟨C₀, hmem', hxC₀⟩
        obtain ⟨C', hC'_mem, x, hxDiff, hxInt⟩ :=
          ih (U \ C) (fun C' hC' => hClosed C' (List.mem_cons_of_mem C hC'))
            hOpenDiff hDiff hSubDiff
        exact ⟨C', List.mem_cons_of_mem C hC'_mem, ⟨x, hxDiff.1, hxInt⟩⟩
      · have hUC : U ⊆ C := by
          intro x hxU
          by_contra hxC
          exact hDiff ⟨x, hxU, hxC⟩
        obtain ⟨x, hxU⟩ := hNonemptyU
        exact ⟨C, List.mem_cons_self, ⟨x, hxU, interior_maximal hUC hOpenU hxU⟩⟩

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ → IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisj
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      simp only [Fin.getElem_fin]
      by_cases hi : i.val < L₁.length
      · by_cases hj : j.val < L₁.length
        · rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by
            intro heq
            exact hij (Fin.ext (congrArg (Fin.val : Fin L₁.length → ℕ) heq)))
        · have hj' : L₁.length ≤ j.val := Nat.le_of_not_lt hj
          have hj_lt : j.val - L₁.length < L₂.length := by
            have hlt : j.val < L₁.length + L₂.length := by
              simpa only [List.length_append] using j.isLt
            omega
          rw [List.getElem_append_left hi, List.getElem_append_right hj']
          have hSub₁ : polyCellSet (L₁[i.val]'hi) ⊆ X₁ := by
            intro x hx; rw [hP₁.2.2]; exact ⟨L₁[i.val]'hi, List.getElem_mem hi, hx⟩
          have hSub₂ : polyCellSet (L₂[j.val - L₁.length]'hj_lt) ⊆ X₂ := by
            intro x hx; rw [hP₂.2.2]
            exact ⟨L₂[j.val - L₁.length]'hj_lt, List.getElem_mem hj_lt, hx⟩
          exact Disjoint.mono (interior_mono hSub₁) (interior_mono hSub₂) hDisj
      · have hi' : L₁.length ≤ i.val := Nat.le_of_not_lt hi
        have hi_lt : i.val - L₁.length < L₂.length := by
          have hlt : i.val < L₁.length + L₂.length := by
            simpa only [List.length_append] using i.isLt
          omega
        by_cases hj : j.val < L₁.length
        · rw [List.getElem_append_right hi', List.getElem_append_left hj]
          have hSub₁ : polyCellSet (L₁[j.val]'hj) ⊆ X₁ := by
            intro x hx; rw [hP₁.2.2]; exact ⟨L₁[j.val]'hj, List.getElem_mem hj, hx⟩
          have hSub₂ : polyCellSet (L₂[i.val - L₁.length]'hi_lt) ⊆ X₂ := by
            intro x hx; rw [hP₂.2.2]
            exact ⟨L₂[i.val - L₁.length]'hi_lt, List.getElem_mem hi_lt, hx⟩
          exact (Disjoint.mono (interior_mono hSub₁) (interior_mono hSub₂) hDisj).symm
        · have hj' : L₁.length ≤ j.val := Nat.le_of_not_lt hj
          have hj_lt : j.val - L₁.length < L₂.length := by
            have hlt : j.val < L₁.length + L₂.length := by
              simpa only [List.length_append] using j.isLt
            omega
          rw [List.getElem_append_right hi', List.getElem_append_right hj']
          refine hP₂.2.1 ⟨i.val - L₁.length, hi_lt⟩ ⟨j.val - L₁.length, hj_lt⟩ ?_
          intro heq
          have hval : i.val - L₁.length = j.val - L₁.length := congrArg Fin.val heq
          exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, hP₁.2.2, hP₂.2.2, Set.mem_setOf_eq, List.mem_append]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hFlatMapPart : ∀ {α : Type} (L : List α) (B : α → PolyCell3)
      (sub : α → List PolyCell3) (X : Set R3),
      IsPolyCellPartition X (L.map B) →
      (∀ a ∈ L, IsPolyCellPartition (polyCellSet (B a)) (sub a)) →
      IsPolyCellPartition X (L.flatMap sub) := by
    intro α L B sub
    induction L with
    | nil =>
      intro X hPart _
      simpa using hPart
    | cons a rest ih =>
      intro X hPart hSub
      let X₁ : Set R3 := polyCellSet (B a)
      let X₂ : Set R3 := {x : R3 | ∃ H ∈ rest.map B, x ∈ polyCellSet H}
      have hX_eq : X = X₁ ∪ X₂ := by
        ext x
        rw [hPart.2.2]
        simp [X₁, X₂]
      have hPart_rest : IsPolyCellPartition X₂ (rest.map B) := by
        refine ⟨?_, ?_, rfl⟩
        · intro H hH
          exact hPart.1 H (List.mem_cons_of_mem (B a) hH)
        · intro i j hij
          have hi' : i.val + 1 < ((a :: rest).map B).length := by
            simp only [List.map_cons, List.length_cons]
            exact Nat.succ_lt_succ i.isLt
          have hj' : j.val + 1 < ((a :: rest).map B).length := by
            simp only [List.map_cons, List.length_cons]
            exact Nat.succ_lt_succ j.isLt
          have hne : (⟨i.val + 1, hi'⟩ : Fin ((a :: rest).map B).length) ≠ ⟨j.val + 1, hj'⟩ := by
            intro heq
            have hval : i.val + 1 = j.val + 1 := congrArg Fin.val heq
            exact hij (Fin.ext (by omega))
          simpa using hPart.2.1 ⟨i.val + 1, hi'⟩ ⟨j.val + 1, hj'⟩ hne
      have hSub_rest : IsPolyCellPartition X₂ (rest.flatMap sub) :=
        ih X₂ hPart_rest (fun b hb => hSub b (List.mem_cons_of_mem a hb))
      have hSub_a : IsPolyCellPartition X₁ (sub a) := hSub a List.mem_cons_self
      have hDisj12 : Disjoint (interior X₁) (interior X₂) := by
        rw [Set.disjoint_left]
        intro x₀ hx₁ hx₂
        let U : Set R3 := interior X₁ ∩ interior X₂
        have hOpenU : IsOpen U := isOpen_interior.inter isOpen_interior
        have hNonemptyU : U.Nonempty := ⟨x₀, hx₁, hx₂⟩
        let Cs : List (Set R3) := (rest.map B).map polyCellSet
        have hClosedCs : ∀ C ∈ Cs, IsClosed C := by
          intro C hC
          rcases List.mem_map.mp hC with ⟨H, _, rfl⟩
          exact hClosedPoly H
        have hSubCs : U ⊆ {x : R3 | ∃ C ∈ Cs, x ∈ C} := by
          intro x hxU
          have hxX₂ : x ∈ X₂ := interior_subset hxU.2
          rcases hxX₂ with ⟨H, hH, hxH⟩
          exact ⟨polyCellSet H, List.mem_map_of_mem hH, hxH⟩
        obtain ⟨C, hC_mem, y, hyU, hyIntC⟩ :=
          hOpenCover Cs U hClosedCs hOpenU hNonemptyU hSubCs
        rcases List.mem_iff_getElem.mp hC_mem with ⟨k, hk, hC_eq⟩
        have hk_rest : k < (rest.map B).length := by simpa [Cs] using hk
        have h0_lt : 0 < ((a :: rest).map B).length := by simp
        have hk1_lt : k + 1 < ((a :: rest).map B).length := by
          simp only [List.map_cons, List.length_cons]
          exact Nat.succ_lt_succ hk_rest
        have hDisj_k := hPart.2.1 ⟨0, h0_lt⟩ ⟨k + 1, hk1_lt⟩ (by
          intro heq
          have : (0 : ℕ) = k + 1 := congrArg Fin.val heq
          omega)
        have hyInt0 : y ∈ interior (polyCellSet (((a :: rest).map B)[0]'h0_lt)) := by
          simpa [X₁] using hyU.1
        have hyIntk : y ∈ interior (polyCellSet (((a :: rest).map B)[k + 1]'hk1_lt)) := by
          have hEqCell : polyCellSet (((a :: rest).map B)[k + 1]'hk1_lt) = C := by
            simpa [Cs] using hC_eq
          rwa [hEqCell]
        exact Set.disjoint_left.mp hDisj_k hyInt0 hyIntk
      rw [hX_eq, List.flatMap_cons]
      exact hAppendPart hSub_a hSub_rest hDisj12

  have hPasteCont : ∀ (Cs : List (Set R3)) (f : R3 → ℝ),
      (∀ C ∈ Cs, IsClosed C ∧ ContinuousOn f C) →
      IsClosed {x : R3 | ∃ C ∈ Cs, x ∈ C} ∧ ContinuousOn f {x : R3 | ∃ C ∈ Cs, x ∈ C} := by
    intro Cs f
    induction Cs with
    | nil =>
      intro _
      have hEq : {x : R3 | ∃ C ∈ ([] : List (Set R3)), x ∈ C} = ∅ := by ext x; simp
      rw [hEq]
      exact ⟨isClosed_empty, continuousOn_empty f⟩
    | cons C rest ih =>
      intro hAll
      have hC := hAll C List.mem_cons_self
      have hRest := ih (fun C' hC' => hAll C' (List.mem_cons_of_mem C hC'))
      have hEq : {x : R3 | ∃ C' ∈ C :: rest, x ∈ C'} =
          C ∪ {x : R3 | ∃ C' ∈ rest, x ∈ C'} := by
        ext x; simp
      rw [hEq]
      exact ⟨hC.1.union hRest.1, ContinuousOn.union_of_isClosed hC.2 hRest.2 hC.1 hRest.1⟩

  
  let P_III : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Prop :=
    fun t₁ =>
      (∀ y ∈ polyCellSet (tetOf t₁), 1 ≤ (Φ_col y) 0) ∧
      ((∀ y ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col y) ≤ r_b) ∨
       (∀ y ∈ polyCellSet (tetOf t₁), r_c ≤ plTorusDist (Φ_col y)))

  have hTetCells : ∀ t₁ ∈ K₁.tets,
      ∃ sub_T : List PolyCell3,
        IsPolyCellPartition (polyCellSet (tetOf t₁)) sub_T ∧
        ∀ H' ∈ sub_T, ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H', Ψ_K y = inner ℝ w y + d := by
    intro t₁ ht₁
    have hIntNonempty : (interior (polyCellSet (tetOf t₁))).Nonempty :=
      hPart_K1.1 (tetOf t₁) (List.mem_map_of_mem ht₁)
    obtain ⟨w_f2, d_f2, hf2_aff⟩ := (hCramer_tet t₁ ht₁).1
    obtain ⟨A, hA⟩ := (hTet_base t₁ ht₁).1
    obtain ⟨g_th, hg_th, _⟩ := (hTet_base t₁ ht₁).2.2.1
    have h0_tri := (hTet_base t₁ ht₁).2.2.2.1
    have h1_sign := (hTet_base t₁ ht₁).2.2.2.2.1
    obtain ⟨hrc_b, hrc_c⟩ := hTetRcuts t₁ ht₁
    by_cases hIII : P_III t₁
    · 
      obtain ⟨w_th, d_th, hth_all⟩ := hAffR g_th
      obtain ⟨w_A1, d_A1, hA1_all⟩ := hAffR3 A 1
      have hth_tet : ∀ y ∈ polyCellSet (tetOf t₁),
          csus_theta Φ_col r₁' r₂' δ_col y = inner ℝ w_th y + d_th :=
        fun y hy => (hg_th hy).trans (hth_all y)
      have hΦ1_tet : ∀ y ∈ polyCellSet (tetOf t₁), (Φ_col y) 1 = inner ℝ w_A1 y + d_A1 :=
        fun y hy => (congrArg (fun v : R3 => v 1) (hA hy)).trans (hA1_all y)
      have hg1_aff : ∃ (w_g1 : R3) (d_g1 : ℝ), ∀ y ∈ polyCellSet (tetOf t₁),
          |(Φ_col y) 1 - c| / (2 * η₀) = inner ℝ w_g1 y + d_g1 := by
        rcases h1_sign with hle_c | hge_c
        · refine ⟨-((2 * η₀)⁻¹ • w_A1), (c - d_A1) / (2 * η₀), ?_⟩
          intro y hy
          have hneg : (Φ_col y) 1 - c ≤ 0 := by linarith [hle_c y hy]
          rw [abs_of_nonpos hneg, hΦ1_tet y hy, inner_neg_left, inner_smul_left]
          simp only [conj_trivial]
          ring
        · refine ⟨(2 * η₀)⁻¹ • w_A1, (d_A1 - c) / (2 * η₀), ?_⟩
          intro y hy
          have hpos : 0 ≤ (Φ_col y) 1 - c := by linarith [hge_c y hy]
          rw [abs_of_nonneg hpos, hΦ1_tet y hy, inner_smul_left]
          simp only [conj_trivial]
          ring
      obtain ⟨w_g1, d_g1, hg1_tet⟩ := hg1_aff
      let w_A : R3 := (1 / 2 : ℝ) • w_f2 - w_th
      let d_A : ℝ := 3 / 4 + (1 / 2 : ℝ) * d_f2 - d_th
      let w_B : R3 := w_g1 - w_th
      let d_B : ℝ := d_g1 - d_th
      let w_C : R3 := w_f2
      let d_C : ℝ := d_f2
      let ps : List (R3 × ℝ) :=
        [(w_A - w_B, d_B - d_A),
         (w_A - w_C, d_C - d_A),
         (w_B - w_C, d_C - d_B),
         (w_A, 1 - d_A),
         (w_B, 1 - d_B)]
      obtain ⟨hPart_sub, hSplit_sub⟩ := hPolySplit (tetOf t₁) ps hIntNonempty
      refine ⟨ocSplitPolyCellsMany ps [tetOf t₁], hPart_sub, ?_⟩
      intro H' hH'
      have hSub_tet : polyCellSet H' ⊆ polyCellSet (tetOf t₁) := by
        intro y hy
        rw [hPart_sub.2.2]
        exact ⟨H', hH', hy⟩
      have hPsi_formula : ∀ y ∈ polyCellSet H',
          Ψ_K y = min 1 (max (min (inner ℝ w_A y + d_A) (inner ℝ w_B y + d_B))
            (inner ℝ w_C y + d_C)) ∧
          inner ℝ w_C y + d_C ≤ 1 := by
        intro y hy
        have hy_tet : y ∈ polyCellSet (tetOf t₁) := hSub_tet hy
        have hz : csus_inCollarZone Φ_col r₁' r₂' δ_col y := by
          refine ⟨by linarith [hIII.1 y hy_tet], ?_⟩
          rcases hIII.2 with hb | hc
          · exact Or.inl (hb y hy_tet)
          · exact Or.inr (hc y hy_tet)
        rw [hPsi_in y hz, hf2_aff y hy_tet, hg1_tet y hy_tet, hth_tet y hy_tet]
        have hLA_eq : (3 / 4 : ℝ) + (1 / 2 : ℝ) * (inner ℝ w_f2 y + d_f2) -
            (inner ℝ w_th y + d_th) = inner ℝ w_A y + d_A := by
          dsimp only [w_A, d_A]
          rw [inner_sub_left, inner_smul_left]
          simp only [conj_trivial]
          ring
        have hLB_eq : (inner ℝ w_g1 y + d_g1) - (inner ℝ w_th y + d_th) =
            inner ℝ w_B y + d_B := by
          dsimp only [w_B, d_B]
          rw [inner_sub_left]
          ring
        have hMinSub : ∀ a b t : ℝ, min a b - t = min (a - t) (b - t) := by
          intro a b t
          rcases le_total a b with hab | hba
          · rw [min_eq_left hab, min_eq_left (by linarith)]
          · rw [min_eq_right hba, min_eq_right (by linarith)]
        rw [hMinSub, hLA_eq, hLB_eq]
        refine ⟨rfl, ?_⟩
        dsimp only [w_C, d_C]
        rw [← hf2_aff y hy_tet]
        exact (hCramer_pt y (hTetSubW t₁ ht₁ hy_tet)).2.2.2.1
      have hpAB := hSplit_sub H' hH' (w_A - w_B, d_B - d_A) (by simp [ps])
      have hpAC := hSplit_sub H' hH' (w_A - w_C, d_C - d_A) (by simp [ps])
      have hpBC := hSplit_sub H' hH' (w_B - w_C, d_C - d_B) (by simp [ps])
      have hpA1 := hSplit_sub H' hH' (w_A, 1 - d_A) (by simp [ps])
      have hpB1 := hSplit_sub H' hH' (w_B, 1 - d_B) (by simp [ps])
      rcases hpAB with hAB | hBA
      · rcases hpAC with hAC | hCA
        · refine ⟨w_C, d_C, fun y hy => ?_⟩
          obtain ⟨hEq, hC1⟩ := hPsi_formula y hy
          have h1 : inner ℝ w_A y + d_A ≤ inner ℝ w_B y + d_B := by
            have := hAB y hy; rw [inner_sub_left] at this; linarith
          have h2 : inner ℝ w_A y + d_A ≤ inner ℝ w_C y + d_C := by
            have := hAC y hy; rw [inner_sub_left] at this; linarith
          rw [hEq, min_eq_left h1, max_eq_right h2, min_eq_right hC1]
        · rcases hpA1 with hA1 | h1A
          · refine ⟨w_A, d_A, fun y hy => ?_⟩
            obtain ⟨hEq, _⟩ := hPsi_formula y hy
            have h1 : inner ℝ w_A y + d_A ≤ inner ℝ w_B y + d_B := by
              have := hAB y hy; rw [inner_sub_left] at this; linarith
            have h2 : inner ℝ w_C y + d_C ≤ inner ℝ w_A y + d_A := by
              have := hCA y hy; rw [inner_sub_left] at this; linarith
            have h3 : inner ℝ w_A y + d_A ≤ 1 := by
              have := hA1 y hy; linarith
            rw [hEq, min_eq_left h1, max_eq_left h2, min_eq_right h3]
          · refine ⟨0, 1, fun y hy => ?_⟩
            obtain ⟨hEq, _⟩ := hPsi_formula y hy
            have h1 : inner ℝ w_A y + d_A ≤ inner ℝ w_B y + d_B := by
              have := hAB y hy; rw [inner_sub_left] at this; linarith
            have h2 : inner ℝ w_C y + d_C ≤ inner ℝ w_A y + d_A := by
              have := hCA y hy; rw [inner_sub_left] at this; linarith
            have h3 : 1 ≤ inner ℝ w_A y + d_A := by
              have := h1A y hy; linarith
            rw [hEq, min_eq_left h1, max_eq_left h2, min_eq_left h3, inner_zero_left, zero_add]
      · rcases hpBC with hBC | hCB
        · refine ⟨w_C, d_C, fun y hy => ?_⟩
          obtain ⟨hEq, hC1⟩ := hPsi_formula y hy
          have h1 : inner ℝ w_B y + d_B ≤ inner ℝ w_A y + d_A := by
            have := hBA y hy; rw [inner_sub_left] at this; linarith
          have h2 : inner ℝ w_B y + d_B ≤ inner ℝ w_C y + d_C := by
            have := hBC y hy; rw [inner_sub_left] at this; linarith
          rw [hEq, min_eq_right h1, max_eq_right h2, min_eq_right hC1]
        · rcases hpB1 with hB1 | h1B
          · refine ⟨w_B, d_B, fun y hy => ?_⟩
            obtain ⟨hEq, _⟩ := hPsi_formula y hy
            have h1 : inner ℝ w_B y + d_B ≤ inner ℝ w_A y + d_A := by
              have := hBA y hy; rw [inner_sub_left] at this; linarith
            have h2 : inner ℝ w_C y + d_C ≤ inner ℝ w_B y + d_B := by
              have := hCB y hy; rw [inner_sub_left] at this; linarith
            have h3 : inner ℝ w_B y + d_B ≤ 1 := by
              have := hB1 y hy; linarith
            rw [hEq, min_eq_right h1, max_eq_left h2, min_eq_right h3]
          · refine ⟨0, 1, fun y hy => ?_⟩
            obtain ⟨hEq, _⟩ := hPsi_formula y hy
            have h1 : inner ℝ w_B y + d_B ≤ inner ℝ w_A y + d_A := by
              have := hBA y hy; rw [inner_sub_left] at this; linarith
            have h2 : inner ℝ w_C y + d_C ≤ inner ℝ w_B y + d_B := by
              have := hCB y hy; rw [inner_sub_left] at this; linarith
            have h3 : 1 ≤ inner ℝ w_B y + d_B := by
              have := h1B y hy; linarith
            rw [hEq, min_eq_right h1, max_eq_left h2, min_eq_left h3, inner_zero_left, zero_add]
    · 
      have hPart_single : IsPolyCellPartition (polyCellSet (tetOf t₁)) [tetOf t₁] := by
        refine ⟨?_, ?_, ?_⟩
        · intro H hH
          rcases List.mem_singleton.mp hH with rfl
          exact hIntNonempty
        · intro i j hij
          have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
          have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
          exact False.elim (hij (Fin.ext (hi0.trans hj0.symm)))
        · ext x; simp
      refine ⟨[tetOf t₁], hPart_single, ?_⟩
      intro H' hH'
      rcases List.mem_singleton.mp hH' with rfl
      refine ⟨w_f2, d_f2, fun y hy => ?_⟩
      rw [← hf2_aff y hy]
      by_cases hz : csus_inCollarZone Φ_col r₁' r₂' δ_col y
      · rw [hPsi_in y hz]
        have hy_W : y ∈ W_core := hTetSubW t₁ ht₁ hy
        have hf2_0 : 0 ≤ csus_f2 K₀ V_S₀ y := (hCramer_pt y hy_W).2.2.1
        have hf2_1 : csus_f2 K₀ V_S₀ y ≤ 1 := (hCramer_pt y hy_W).2.2.2.1
        by_cases hRad :
            (∀ z ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col z) ≤ r_b) ∨
            (∀ z ∈ polyCellSet (tetOf t₁), r_c ≤ plTorusDist (Φ_col z))
        · have hn1 : ¬ (∀ z ∈ polyCellSet (tetOf t₁), 1 ≤ (Φ_col z) 0) :=
            fun h1 => hIII ⟨h1, hRad⟩
          obtain ⟨hw_simp, hw_geom⟩ := (hCramer_tet t₁ ht₁).2.2 y hy
          obtain ⟨w_A0, d_A0, hA0_all⟩ := hAffR3 A 0
          have hΦ0_aff : ∃ (w₀ : R3) (d₀ : ℝ), ∀ z ∈ polyCellSet (tetOf t₁),
              (Φ_col z) 0 = inner ℝ w₀ z + d₀ :=
            ⟨w_A0, d_A0, fun z hz_tet => (congrArg (fun v : R3 => v 0) (hA hz_tet)).trans (hA0_all z)⟩
          have hu_le1 : ∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ y u →
              (Φ_col (K₁.pos u)) 0 ≤ 1 := by
            intro u hwu_pos
            have hu_mem : u ∈ tetFinset t₁ := by
              by_contra hnu
              have := hw_simp.2.2 u hnu
              linarith
            rcases h0_tri with h0_neg | h0_mid | h0_ge1
            · have hy0_eq : (Φ_col y) 0 = 0 := le_antisymm (h0_neg y hy) hz.1
              have hsum0 := hTetConv t₁ ht₁ (fun z => (Φ_col z) 0) hΦ0_aff _ hw_simp
              rw [hw_geom, hy0_eq] at hsum0
              have hneg_sum : ∑ v : Fin K₁.n,
                  csus_baryCoords K₀ y v * (-(Φ_col (K₁.pos v)) 0) = 0 := by
                have : ∑ v : Fin K₁.n, csus_baryCoords K₀ y v * (-(Φ_col (K₁.pos v)) 0) =
                    -(∑ v : Fin K₁.n, csus_baryCoords K₀ y v * (Φ_col (K₁.pos v)) 0) := by
                  rw [← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun v _ => by ring
                linarith
              have hnonneg : ∀ v ∈ (Finset.univ : Finset (Fin K₁.n)),
                  0 ≤ csus_baryCoords K₀ y v * (-(Φ_col (K₁.pos v)) 0) := by
                intro v _
                by_cases hv : v ∈ tetFinset t₁
                · exact mul_nonneg (hw_simp.1 v)
                    (neg_nonneg.mpr (h0_neg (K₁.pos v) (hVertInTet t₁ ht₁ v hv)))
                · rw [hw_simp.2.2 v hv, zero_mul]
              have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hneg_sum u (Finset.mem_univ u)
              have hu0 : (Φ_col (K₁.pos u)) 0 = 0 := by
                rcases mul_eq_zero.mp hterm0 with h1 | h2
                · linarith
                · linarith
              linarith
            · exact (h0_mid (K₁.pos u) (hVertInTet t₁ ht₁ u hu_mem)).2
            · exact False.elim (hn1 h0_ge1)
          have hVS1_zero : ∀ u ∈ V_S₁, csus_baryCoords K₀ y u = 0 := by
            intro u hu_VS1
            rcases lt_or_eq_of_le (hw_simp.1 u) with hpos | hzero
            · exfalso
              have hu_mem : u ∈ tetFinset t₁ := by
                by_contra hnu; linarith [hw_simp.2.2 u hnu]
              have hpos_in : K₁.pos u ∈ polyCellSet (tetOf t₁) := hVertInTet t₁ ht₁ u hu_mem
              have hrad_u : plTorusDist (Φ_col (K₁.pos u)) ≤ r_b ∨
                  r_c ≤ plTorusDist (Φ_col (K₁.pos u)) := by
                rcases hRad with hb | hc
                · exact Or.inl (hb _ hpos_in)
                · exact Or.inr (hc _ hpos_in)
              have h32 : 3 / 2 ≤ (Φ_col (K₁.pos u)) 0 := (hVS1_col u hu_VS1 hrad_u).1
              linarith [hu_le1 u hpos]
            · exact hzero.symm
          have hf2_eq1 : csus_f2 K₀ V_S₀ y = 1 := hf2_one_of_disj y hw_simp.2.1 hVS1_zero
          rw [hf2_eq1]
          exact min_eq_left (le_max_right _ _)
        · have hrb_all : ∀ z ∈ polyCellSet (tetOf t₁), r_b ≤ plTorusDist (Φ_col z) := by
            rcases hrc_b with hb | hb
            · exact False.elim ((not_or.mp hRad).1 hb)
            · exact hb
          have hrc_all : ∀ z ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col z) ≤ r_c := by
            rcases hrc_c with hc | hc
            · exact hc
            · exact False.elim ((not_or.mp hRad).2 hc)
          have hth1 : csus_theta Φ_col r₁' r₂' δ_col y = 1 :=
            hTheta_one y (hrb_all y hy) (hrc_all y hy)
          rw [hth1]
          have hle_f2 : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y)
              (|(Φ_col y) 1 - c| / (2 * η₀)) - 1 ≤ csus_f2 K₀ V_S₀ y := by
            have hmin : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y)
                (|(Φ_col y) 1 - c| / (2 * η₀)) ≤ (3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y :=
              min_le_left _ _
            linarith
          rw [max_eq_right hle_f2, min_eq_right hf2_1]
      · exact hPsi_out y hz

  let sub : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3 :=
    fun t₁ => if ht₁ : t₁ ∈ K₁.tets then Classical.choose (hTetCells t₁ ht₁) else []
  let cells_core : List PolyCell3 := K₁.tets.flatMap sub

  have hPart_core : IsPolyCellPartition W_core cells_core := by
    refine hFlatMapPart K₁.tets tetOf sub W_core hPart_K1 ?_
    intro t₁ ht₁
    dsimp only [sub]
    rw [dif_pos ht₁]
    exact (Classical.choose_spec (hTetCells t₁ ht₁)).1

  have hAff_Ψ : ∀ H ∈ cells_core, ∃ (w : R3) (d : ℝ),
      ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d := by
    intro H hH
    rcases List.mem_flatMap.mp hH with ⟨t₁, ht₁, hH_sub⟩
    dsimp only [sub] at hH_sub
    rw [dif_pos ht₁] at hH_sub
    exact (Classical.choose_spec (hTetCells t₁ ht₁)).2 H hH_sub

  have hCont_Ψ : ContinuousOn Ψ_K W_core := by
    have hW_eq : W_core = {x : R3 | ∃ C ∈ cells_core.map polyCellSet, x ∈ C} := by
      ext x
      rw [hPart_core.2.2]
      simp
    rw [hW_eq]
    refine (hPasteCont (cells_core.map polyCellSet) Ψ_K ?_).2
    intro C hC
    rcases List.mem_map.mp hC with ⟨H, hH, rfl⟩
    refine ⟨hClosedPoly H, ?_⟩
    obtain ⟨w, d, hwd⟩ := hAff_Ψ H hH
    exact ((continuous_const.inner continuous_id).add continuous_const).continuousOn.congr hwd

  
  have hZero_Ψ : ∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core := by
    intro y hy
    constructor
    · intro h0
      have hf2_0 : csus_f2 K₀ V_S₀ y = 0 :=
        le_antisymm (by linarith [(hBounds_Ψ y hy).2.1, h0]) (hBounds_Ψ y hy).1
      exact ((hCramer_pt y hy).2.2.2.2).mp hf2_0
    · intro hyF
      have hf2_0 : csus_f2 K₀ V_S₀ y = 0 := ((hCramer_pt y hy).2.2.2.2).mpr hyF
      obtain ⟨t₁, ht₁, hy_tet⟩ := hMemW_tet y hy
      obtain ⟨hw_simp, hw_geom⟩ := (hCramer_tet t₁ ht₁).2.2 y hy_tet
      have hw_carr : csus_baryCoords K₀ y ∈ K₁.carrier := ⟨t₁, ht₁, hw_simp⟩
      have hw_VS1 : ∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ y u → u ∈ V_S₁ :=
        (hK1_full _ hw_carr).mp (hw_geom.symm ▸ hyF)
      by_cases hz : csus_inCollarZone Φ_col r₁' r₂' δ_col y
      · rw [hPsi_in y hz, hf2_0]
        obtain ⟨hrc_b, hrc_c⟩ := hTetRcuts t₁ ht₁
        by_cases hRad :
            (∀ z ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col z) ≤ r_b) ∨
            (∀ z ∈ polyCellSet (tetOf t₁), r_c ≤ plTorusDist (Φ_col z))
        · obtain ⟨A, hA⟩ := (hTet_base t₁ ht₁).1
          obtain ⟨w_A1, d_A1, hA1_all⟩ := hAffR3 A 1
          have hΦ1_aff : ∃ (w₀ : R3) (d₀ : ℝ), ∀ z ∈ polyCellSet (tetOf t₁),
              (Φ_col z) 1 - c = inner ℝ w₀ z + d₀ :=
            ⟨w_A1, d_A1 - c, fun z hz_tet => by
              have := (congrArg (fun v : R3 => v 1) (hA hz_tet)).trans (hA1_all z)
              linarith⟩
          have hy1_c : (Φ_col y) 1 - c = 0 := by
            have hconv := hTetConv t₁ ht₁ (fun z => (Φ_col z) 1 - c) hΦ1_aff _ hw_simp
            rw [hw_geom] at hconv
            rw [hconv]
            refine Finset.sum_eq_zero fun u _ => ?_
            rcases lt_or_eq_of_le (hw_simp.1 u) with hpos | hzero
            · have hu_mem : u ∈ tetFinset t₁ := by
                by_contra hnu; linarith [hw_simp.2.2 u hnu]
              have hpos_in : K₁.pos u ∈ polyCellSet (tetOf t₁) := hVertInTet t₁ ht₁ u hu_mem
              have hrad_u : plTorusDist (Φ_col (K₁.pos u)) ≤ r_b ∨
                  r_c ≤ plTorusDist (Φ_col (K₁.pos u)) := by
                rcases hRad with hb | hc
                · exact Or.inl (hb _ hpos_in)
                · exact Or.inr (hc _ hpos_in)
              have hu1 := (hVS1_col u (hw_VS1 u hpos) hrad_u).2
              rw [hu1, sub_self, mul_zero]
            · rw [← hzero, zero_mul]
          rw [hy1_c, abs_zero, zero_div]
          have hmin0 : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * 0) 0 = 0 := min_eq_right (by norm_num)
          rw [hmin0, zero_sub, max_eq_right (neg_nonpos.mpr (hTheta_nonneg y)),
            min_eq_right zero_le_one]
        · have hrb_all : ∀ z ∈ polyCellSet (tetOf t₁), r_b ≤ plTorusDist (Φ_col z) := by
            rcases hrc_b with hb | hb
            · exact False.elim ((not_or.mp hRad).1 hb)
            · exact hb
          have hrc_all : ∀ z ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col z) ≤ r_c := by
            rcases hrc_c with hc | hc
            · exact hc
            · exact False.elim ((not_or.mp hRad).2 hc)
          rw [hTheta_one y (hrb_all y hy_tet) (hrc_all y hy_tet)]
          have hle0 : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * 0)
              (|(Φ_col y) 1 - c| / (2 * η₀)) - 1 ≤ 0 := by
            have := min_le_left ((3 / 4 : ℝ) + (1 / 2 : ℝ) * 0) (|(Φ_col y) 1 - c| / (2 * η₀))
            linarith
          rw [max_eq_right hle0, min_eq_right zero_le_one]
      · rw [hPsi_out y hz, hf2_0]

  have hPureTet : ∀ t₁ ∈ K₁.tets, tetFinset t₁ ⊆ V_S₁ →
      ∀ y ∈ polyCellSet (tetOf t₁),
        Ψ_K y = 0 ∧ Φ_bic y = 0 ∧
        (((∀ z ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col z) ≤ r_b) ∨
          (∀ z ∈ polyCellSet (tetOf t₁), r_c ≤ plTorusDist (Φ_col z))) →
          (Φ_col y) 1 = c) := by
    intro t₁ ht₁ hSub y hy
    have hy_W : y ∈ W_core := hTetSubW t₁ ht₁ hy
    obtain ⟨hw_simp, hw_geom⟩ := (hCramer_tet t₁ ht₁).2.2 y hy
    have hno_out : ∀ u ∈ Finset.univ \ V_S₁, csus_baryCoords K₀ y u = 0 := by
      intro u hu
      have hnu : u ∉ tetFinset t₁ := fun hmem => (Finset.mem_sdiff.mp hu).2 (hSub hmem)
      exact hw_simp.2.2 u hnu
    have hne_pos : ¬ (∃ u ∈ Finset.univ \ V_S₁, 0 < csus_baryCoords K₀ y u) := by
      rintro ⟨u, hu, hpos⟩
      linarith [hno_out u hu]
    have hf2_0 : csus_f2 K₀ V_S₀ y = 0 := hf2_zero_of_all y hno_out
    have hyF : y ∈ F_core := ((hCramer_pt y hy_W).2.2.2.2).mp hf2_0
    refine ⟨(hZero_Ψ y hy_W).mpr hyF, hBic_neg y hne_pos, ?_⟩
    intro hRad
    obtain ⟨A, hA⟩ := (hTet_base t₁ ht₁).1
    obtain ⟨w_A1, d_A1, hA1_all⟩ := hAffR3 A 1
    have hΦ1_aff : ∃ (w₀ : R3) (d₀ : ℝ), ∀ z ∈ polyCellSet (tetOf t₁),
        (Φ_col z) 1 - c = inner ℝ w₀ z + d₀ :=
      ⟨w_A1, d_A1 - c, fun z hz_tet => by
        have := (congrArg (fun v : R3 => v 1) (hA hz_tet)).trans (hA1_all z)
        linarith⟩
    have hconv := hTetConv t₁ ht₁ (fun z => (Φ_col z) 1 - c) hΦ1_aff _ hw_simp
    rw [hw_geom] at hconv
    have hzero : (Φ_col y) 1 - c = 0 := by
      rw [hconv]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ∈ tetFinset t₁
      · have hpos_in : K₁.pos u ∈ polyCellSet (tetOf t₁) := hVertInTet t₁ ht₁ u hu
        have hrad_u : plTorusDist (Φ_col (K₁.pos u)) ≤ r_b ∨
            r_c ≤ plTorusDist (Φ_col (K₁.pos u)) := by
          rcases hRad with hb | hc
          · exact Or.inl (hb _ hpos_in)
          · exact Or.inr (hc _ hpos_in)
        rw [(hVS1_col u (hSub hu) hrad_u).2, sub_self, mul_zero]
      · rw [hw_simp.2.2 u hu, zero_mul]
    linarith

  have hNonStarTet : ∀ t₁ ∈ K₁.tets, ¬ (tetFinset t₁ ∩ V_S₁).Nonempty →
      ∀ y ∈ polyCellSet (tetOf t₁),
        Ψ_K y = 1 ∧
        ((∀ z ∈ polyCellSet (tetOf t₁), 1 ≤ (Φ_col z) 0) →
         ((∀ z ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col z) ≤ r_b) ∨
          (∀ z ∈ polyCellSet (tetOf t₁), r_c ≤ plTorusDist (Φ_col z))) →
          4 * η₀ ≤ |(Φ_col y) 1 - c|) := by
    intro t₁ ht₁ hDisj y hy
    have hy_W : y ∈ W_core := hTetSubW t₁ ht₁ hy
    obtain ⟨hw_simp, hw_geom⟩ := (hCramer_tet t₁ ht₁).2.2 y hy
    have hVS1_zero : ∀ u ∈ V_S₁, csus_baryCoords K₀ y u = 0 := by
      intro u hu
      have hnu : u ∉ tetFinset t₁ :=
        fun hmem => hDisj ⟨u, Finset.mem_inter.mpr ⟨hmem, hu⟩⟩
      exact hw_simp.2.2 u hnu
    have hf2_1 : csus_f2 K₀ V_S₀ y = 1 := hf2_one_of_disj y hw_simp.2.1 hVS1_zero
    have hPsi_1 : Ψ_K y = 1 :=
      le_antisymm (hBounds_Ψ y hy_W).2.2 (hf2_1 ▸ (hBounds_Ψ y hy_W).2.1)
    refine ⟨hPsi_1, ?_⟩
    intro hEast hRad
    obtain ⟨A, hA⟩ := (hTet_base t₁ ht₁).1
    obtain ⟨w_A1, d_A1, hA1_all⟩ := hAffR3 A 1
    have h1_sign := (hTet_base t₁ ht₁).2.2.2.2.1
    have hVertMargin : ∀ u ∈ tetFinset t₁, 4 * η₀ ≤ |(Φ_col (K₁.pos u)) 1 - c| := by
      intro u hu
      have hu_not_VS1 : u ∈ Finset.univ \ V_S₁ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
          fun huV => hDisj ⟨u, Finset.mem_inter.mpr ⟨hu, huV⟩⟩⟩
      have hpos_in : K₁.pos u ∈ polyCellSet (tetOf t₁) := hVertInTet t₁ ht₁ u hu
      have h0_u : 0 ≤ (Φ_col (K₁.pos u)) 0 := by linarith [hEast _ hpos_in]
      have hrad_u : plTorusDist (Φ_col (K₁.pos u)) ≤ r_b ∨
          r_c ≤ plTorusDist (Φ_col (K₁.pos u)) := by
        rcases hRad with hb | hc
        · exact Or.inl (hb _ hpos_in)
        · exact Or.inr (hc _ hpos_in)
      exact (hNonVS1_col u hu_not_VS1 h0_u hrad_u).1
    have habs_aff : ∃ (w₀ : R3) (d₀ : ℝ), ∀ z ∈ polyCellSet (tetOf t₁),
        |(Φ_col z) 1 - c| = inner ℝ w₀ z + d₀ := by
      rcases h1_sign with hle_c | hge_c
      · refine ⟨-w_A1, c - d_A1, fun z hz_tet => ?_⟩
        have hneg : (Φ_col z) 1 - c ≤ 0 := by linarith [hle_c z hz_tet]
        have hz1 := (congrArg (fun v : R3 => v 1) (hA hz_tet)).trans (hA1_all z)
        rw [abs_of_nonpos hneg, hz1, inner_neg_left]
        ring
      · refine ⟨w_A1, d_A1 - c, fun z hz_tet => ?_⟩
        have hpos : 0 ≤ (Φ_col z) 1 - c := by linarith [hge_c z hz_tet]
        have hz1 := (congrArg (fun v : R3 => v 1) (hA hz_tet)).trans (hA1_all z)
        rw [abs_of_nonneg hpos, hz1]
        ring
    have hconv := hTetConv t₁ ht₁ (fun z => |(Φ_col z) 1 - c|) habs_aff _ hw_simp
    rw [hw_geom] at hconv
    rw [hconv]
    calc 4 * η₀
        = (∑ u : Fin K₁.n, csus_baryCoords K₀ y u) * (4 * η₀) := by rw [hw_simp.2.1, one_mul]
      _ = ∑ u : Fin K₁.n, csus_baryCoords K₀ y u * (4 * η₀) := Finset.sum_mul _ _ _
      _ ≤ ∑ u : Fin K₁.n, csus_baryCoords K₀ y u * |(Φ_col (K₁.pos u)) 1 - c| := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hu : u ∈ tetFinset t₁
          · exact mul_le_mul_of_nonneg_left (hVertMargin u hu) (hw_simp.1 u)
          · rw [hw_simp.2.2 u hu, zero_mul, zero_mul]

  have hMixedAll : ∀ t₁ ∈ K₁.tets,
      (tetFinset t₁ ∩ V_S₁).Nonempty → ¬ (tetFinset t₁ ⊆ V_S₁) →
      ∃ sgn_T : ℝ, (sgn_T = 1 ∨ sgn_T = -1) ∧
        (∀ y ∈ polyCellSet (tetOf t₁), Φ_bic y = sgn_T * Ψ_K y) ∧
        (((∀ z ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col z) ≤ r_b) ∨
          (∀ z ∈ polyCellSet (tetOf t₁), r_c ≤ plTorusDist (Φ_col z))) →
          (∀ z ∈ polyCellSet (tetOf t₁), 1 ≤ (Φ_col z) 0) ∧
          ∀ y ∈ polyCellSet (tetOf t₁),
            sgn_T * ((Φ_col y) 1 - c) = |(Φ_col y) 1 - c| ∧
            4 * η₀ * csus_f2 K₀ V_S₀ y ≤ |(Φ_col y) 1 - c|) := by
    intro t₁ ht₁ hInter hNotSub
    obtain ⟨sgn_T, hsgn_T, hblk⟩ := hStar_block t₁ ht₁ hInter hNotSub
    refine ⟨sgn_T, hsgn_T, ?_, ?_⟩
    · intro y hy
      have hy_W : y ∈ W_core := hTetSubW t₁ ht₁ hy
      obtain ⟨hw_simp, _⟩ := (hCramer_tet t₁ ht₁).2.2 y hy
      by_cases hex : ∃ u ∈ Finset.univ \ V_S₁, 0 < csus_baryCoords K₀ y u
      · refine hBic_pos y sgn_T ?_ hex
        intro u hu hpos
        have hu_mem : u ∈ tetFinset t₁ := by
          by_contra hnu; linarith [hw_simp.2.2 u hnu]
        have hu_sdiff : u ∈ tetFinset t₁ \ V_S₁ :=
          Finset.mem_sdiff.mpr ⟨hu_mem, (Finset.mem_sdiff.mp hu).2⟩
        exact (hBlockVert_unpack (hblk u hu_sdiff)).2
      · rw [hBic_neg y hex]
        have hno_out : ∀ u ∈ Finset.univ \ V_S₁, csus_baryCoords K₀ y u = 0 := by
          intro u hu
          rcases lt_or_eq_of_le (hw_simp.1 u) with hpos | hzero
          · exact False.elim (hex ⟨u, hu, hpos⟩)
          · exact hzero.symm
        have hf2_0 : csus_f2 K₀ V_S₀ y = 0 := hf2_zero_of_all y hno_out
        have hyF : y ∈ F_core := ((hCramer_pt y hy_W).2.2.2.2).mp hf2_0
        rw [(hZero_Ψ y hy_W).mpr hyF, mul_zero]
    · intro hRad
      have hEast : ∀ z ∈ polyCellSet (tetOf t₁), 1 ≤ (Φ_col z) 0 := by
        obtain ⟨v_star, hv_inter⟩ := hInter
        obtain ⟨hv_tet, hv_VS1⟩ := Finset.mem_inter.mp hv_inter
        have hv_in : K₁.pos v_star ∈ polyCellSet (tetOf t₁) := hVertInTet t₁ ht₁ v_star hv_tet
        have hrad_v : plTorusDist (Φ_col (K₁.pos v_star)) ≤ r_b ∨
            r_c ≤ plTorusDist (Φ_col (K₁.pos v_star)) := by
          rcases hRad with hb | hc
          · exact Or.inl (hb _ hv_in)
          · exact Or.inr (hc _ hv_in)
        have hv0 : 3 / 2 ≤ (Φ_col (K₁.pos v_star)) 0 := (hVS1_col v_star hv_VS1 hrad_v).1
        rcases (hTet_base t₁ ht₁).2.2.2.1 with h0_neg | h0_mid | h0_ge1
        · linarith [h0_neg _ hv_in]
        · linarith [(h0_mid _ hv_in).2]
        · exact h0_ge1
      refine ⟨hEast, ?_⟩
      intro y hy
      obtain ⟨hw_simp, hw_geom⟩ := (hCramer_tet t₁ ht₁).2.2 y hy
      obtain ⟨A, hA⟩ := (hTet_base t₁ ht₁).1
      obtain ⟨w_A1, d_A1, hA1_all⟩ := hAffR3 A 1
      have hsgn_aff : ∃ (w₀ : R3) (d₀ : ℝ), ∀ z ∈ polyCellSet (tetOf t₁),
          sgn_T * ((Φ_col z) 1 - c) = inner ℝ w₀ z + d₀ :=
        ⟨sgn_T • w_A1, sgn_T * (d_A1 - c), fun z hz_tet => by
          have hz1 := (congrArg (fun v : R3 => v 1) (hA hz_tet)).trans (hA1_all z)
          rw [hz1, inner_smul_left]
          simp only [conj_trivial]
          ring⟩
      have hconv := hTetConv t₁ ht₁ (fun z => sgn_T * ((Φ_col z) 1 - c)) hsgn_aff _ hw_simp
      rw [hw_geom] at hconv
      have hBound : 4 * η₀ * csus_f2 K₀ V_S₀ y ≤ sgn_T * ((Φ_col y) 1 - c) := by
        rw [hconv]
        have hf2_eq : 4 * η₀ * csus_f2 K₀ V_S₀ y =
            ∑ u : Fin K₁.n,
              if u ∈ Finset.univ \ V_S₁ then csus_baryCoords K₀ y u * (4 * η₀) else 0 := by
          dsimp only [csus_f2]
          have hSdiff : Finset.univ \ csus_VS1 K₀ V_S₀ = Finset.univ \ V_S₁ := by
            ext u; simp [V_S₁]
          rw [hSdiff, Finset.mul_sum, ← Finset.sum_filter]
          have hFilt : (Finset.univ : Finset (Fin K₁.n)).filter (fun u => u ∈ Finset.univ \ V_S₁) =
              Finset.univ \ V_S₁ := by
            ext u; simp
          rw [hFilt]
          exact Finset.sum_congr rfl fun u _ => by ring
        rw [hf2_eq]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu_out : u ∈ Finset.univ \ V_S₁
        · rw [if_pos hu_out]
          by_cases hu_tet : u ∈ tetFinset t₁
          · have hu_sdiff : u ∈ tetFinset t₁ \ V_S₁ :=
              Finset.mem_sdiff.mpr ⟨hu_tet, (Finset.mem_sdiff.mp hu_out).2⟩
            obtain ⟨hsd_ne, hsd_sgn⟩ := hBlockVert_unpack (hblk u hu_sdiff)
            have hpos_in : K₁.pos u ∈ polyCellSet (tetOf t₁) := hVertInTet t₁ ht₁ u hu_tet
            have h0_u : 0 ≤ (Φ_col (K₁.pos u)) 0 := by linarith [hEast _ hpos_in]
            have hrad_u : plTorusDist (Φ_col (K₁.pos u)) ≤ r_b ∨
                r_c ≤ plTorusDist (Φ_col (K₁.pos u)) := by
              rcases hRad with hb | hc
              · exact Or.inl (hb _ hpos_in)
              · exact Or.inr (hc _ hpos_in)
            obtain ⟨h4eta, hpos_prod⟩ := hNonVS1_col u hu_out h0_u hrad_u
            have hprod : 0 < sgn_T * ((Φ_col (K₁.pos u)) 1 - c) := by
              rw [← hsd_sgn]; exact hpos_prod hsd_ne
            have heq_abs : sgn_T * ((Φ_col (K₁.pos u)) 1 - c) =
                |(Φ_col (K₁.pos u)) 1 - c| := by
              rcases hsgn_T with rfl | rfl
              · rw [one_mul] at hprod ⊢; exact (abs_of_pos hprod).symm
              · have hneg : (Φ_col (K₁.pos u)) 1 - c < 0 := by linarith
                rw [abs_of_neg hneg]; ring
            rw [heq_abs]
            exact mul_le_mul_of_nonneg_left h4eta (hw_simp.1 u)
          · rw [hw_simp.2.2 u hu_tet, zero_mul, zero_mul]
        · rw [if_neg hu_out]
          have hu_VS1 : u ∈ V_S₁ := by
            by_contra hnV
            exact hu_out (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnV⟩)
          by_cases hu_tet : u ∈ tetFinset t₁
          · have hpos_in : K₁.pos u ∈ polyCellSet (tetOf t₁) := hVertInTet t₁ ht₁ u hu_tet
            have hrad_u : plTorusDist (Φ_col (K₁.pos u)) ≤ r_b ∨
                r_c ≤ plTorusDist (Φ_col (K₁.pos u)) := by
              rcases hRad with hb | hc
              · exact Or.inl (hb _ hpos_in)
              · exact Or.inr (hc _ hpos_in)
            rw [(hVS1_col u hu_VS1 hrad_u).2, sub_self, mul_zero, mul_zero]
          · rw [hw_simp.2.2 u hu_tet, zero_mul]
      have hy_W : y ∈ W_core := hTetSubW t₁ ht₁ hy
      have hf2_0 : 0 ≤ csus_f2 K₀ V_S₀ y := (hCramer_pt y hy_W).2.2.1
      have hnonneg_prod : 0 ≤ sgn_T * ((Φ_col y) 1 - c) :=
        le_trans (mul_nonneg (by linarith) hf2_0) hBound
      have heq_abs_y : sgn_T * ((Φ_col y) 1 - c) = |(Φ_col y) 1 - c| := by
        rcases hsgn_T with rfl | rfl
        · rw [one_mul] at hnonneg_prod ⊢; exact (abs_of_nonneg hnonneg_prod).symm
        · have hnonpos : (Φ_col y) 1 - c ≤ 0 := by linarith
          rw [abs_of_nonpos hnonpos]; ring
      exact ⟨heq_abs_y, heq_abs_y ▸ hBound⟩

  have hStar_sgn : ∀ t₁ ∈ K₁.tets,
      (tetFinset t₁ ∩ V_S₁).Nonempty → ¬ (tetFinset t₁ ⊆ V_S₁) →
      ∃ sgn_T : ℝ, (sgn_T = 1 ∨ sgn_T = -1) ∧
        ∀ y ∈ polyCellSet (tetOf t₁), Φ_bic y = sgn_T * Ψ_K y := by
    intro t₁ ht₁ hInter hNotSub
    obtain ⟨sgn_T, hsgn_T, hBic_T, _⟩ := hMixedAll t₁ ht₁ hInter hNotSub
    exact ⟨sgn_T, hsgn_T, hBic_T⟩

  let D_34 : Set R3 := {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4}
  have hClosed_D34 : IsClosed D_34 := by
    have hEq : D_34 = W_core ∩ Ψ_K ⁻¹' Set.Iic (3 / 4) := by ext y; simp [D_34]
    rw [hEq]
    exact ContinuousOn.preimage_isClosed_of_isClosed hCont_Ψ hClosed_Wcore isClosed_Iic

  have hCont_Φbic : ContinuousOn Φ_bic D_34 := by
    let pieceOf : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Set R3 :=
      fun t₁ => polyCellSet (tetOf t₁) ∩ D_34
    have hD34_eq : D_34 = {x : R3 | ∃ C ∈ K₁.tets.map pieceOf, x ∈ C} := by
      ext y
      simp only [Set.mem_setOf_eq, List.mem_map, pieceOf, Set.mem_inter_iff]
      constructor
      · intro hyD
        obtain ⟨t₁, ht₁, hy_tet⟩ := hMemW_tet y hyD.1
        exact ⟨polyCellSet (tetOf t₁) ∩ D_34, ⟨t₁, ht₁, rfl⟩, hy_tet, hyD⟩
      · rintro ⟨_, ⟨t₁, _, rfl⟩, _, hyD⟩
        exact hyD
    rw [hD34_eq]
    refine (hPasteCont (K₁.tets.map pieceOf) Φ_bic ?_).2
    intro C hC
    rcases List.mem_map.mp hC with ⟨t₁, ht₁, rfl⟩
    refine ⟨(hClosedPoly (tetOf t₁)).inter hClosed_D34, ?_⟩
    by_cases hSub : tetFinset t₁ ⊆ V_S₁
    · exact continuousOn_const.congr fun y hy => (hPureTet t₁ ht₁ hSub y hy.1).2.1
    · by_cases hInter : (tetFinset t₁ ∩ V_S₁).Nonempty
      · obtain ⟨sgn_T, _, hBic_T⟩ := hStar_sgn t₁ ht₁ hInter hSub
        have hCont_mul : ContinuousOn (fun y => sgn_T * Ψ_K y) (pieceOf t₁) :=
          continuousOn_const.mul (hCont_Ψ.mono fun y hy => hy.2.1)
        exact hCont_mul.congr fun y hy => hBic_T y hy.1
      · have hEmpty : pieceOf t₁ = ∅ := by
          ext y
          simp only [pieceOf, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hy_tet hyD
          have h1 := (hNonStarTet t₁ ht₁ hInter y hy_tet).1
          linarith [hyD.2]
        rw [hEmpty]
        exact continuousOn_empty Φ_bic

  have hAbs_Φbic : ∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y := by
    intro y hy hle34
    have hPsi_nonneg : 0 ≤ Ψ_K y := le_trans (hBounds_Ψ y hy).1 (hBounds_Ψ y hy).2.1
    obtain ⟨t₁, ht₁, hy_tet⟩ := hMemW_tet y hy
    by_cases hSub : tetFinset t₁ ⊆ V_S₁
    · obtain ⟨hP0, hB0, _⟩ := hPureTet t₁ ht₁ hSub y hy_tet
      rw [hB0, hP0, abs_zero]
    · by_cases hInter : (tetFinset t₁ ∩ V_S₁).Nonempty
      · obtain ⟨sgn_T, hsgn_T, hBic_T⟩ := hStar_sgn t₁ ht₁ hInter hSub
        rw [hBic_T y hy_tet, abs_mul, abs_of_nonneg hPsi_nonneg]
        rcases hsgn_T with rfl | rfl <;> simp
      · linarith [(hNonStarTet t₁ ht₁ hInter y hy_tet).1]

  
  have hc_abs : |c| < 1 / 64 := by
    have hp := hc_eta 1 (Or.inl rfl)
    have hm := hc_eta (-1) (Or.inr rfl)
    rw [Set.mem_Ioo] at hp hm
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

  have hFlat_col : ∀ y ∈ W_core,
      (plTorusDist (Φ_col y) ≤ r_a ∨ r_d ≤ plTorusDist (Φ_col y)) →
      ((1 / 2 ≤ Ψ_K y ↔ (Φ_col y) 0 ≤ 0 ∨ η₀ ≤ |(Φ_col y) 1 - c|) ∧
       (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
         (Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2) ↔
           0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c + sgn * η₀))) := by
    intro y hy hflat
    have hth0 : csus_theta Φ_col r₁' r₂' δ_col y = 0 := hTheta_zero y hflat
    obtain ⟨t₁, ht₁, hy_tet⟩ := hMemW_tet y hy
    obtain ⟨hrc_b, hrc_c⟩ := hTetRcuts t₁ ht₁
    have hRad_T :
        (∀ z ∈ polyCellSet (tetOf t₁), plTorusDist (Φ_col z) ≤ r_b) ∨
        (∀ z ∈ polyCellSet (tetOf t₁), r_c ≤ plTorusDist (Φ_col z)) := by
      rcases hflat with hla | hrd
      · rcases hrc_b with hb | hb
        · exact Or.inl hb
        · exfalso; linarith [hb y hy_tet]
      · rcases hrc_c with hc | hc
        · exfalso; linarith [hc y hy_tet]
        · exact Or.inr hc
    have hrad_y : plTorusDist (Φ_col y) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col y) := by
      rcases hRad_T with hb | hc
      · exact Or.inl (hb y hy_tet)
      · exact Or.inr (hc y hy_tet)
    
    have hEastForce : 0 ≤ (Φ_col y) 0 → |(Φ_col y) 1 - c| < 1 →
        ∀ z ∈ polyCellSet (tetOf t₁), 1 ≤ (Φ_col z) 0 := by
      intro hu0_nonneg hu1_lt1
      have hr_le : plTorusDist (Φ_col y) ≤ r₂ := hy.2.2
      have hdist_lt : plTorusDist (Φ_col y) < 1 / 2 := by linarith
      have hm_lt : |max (|(Φ_col y) 0|) (|(Φ_col y) 1|) - 2| < 1 / 2 :=
        lt_of_le_of_lt (le_max_left _ _) hdist_lt
      have hm_gt : 3 / 2 < max (|(Φ_col y) 0|) (|(Φ_col y) 1|) := by
        linarith [(abs_lt.mp hm_lt).1]
      have hu1_abs : |(Φ_col y) 1| < 3 / 2 := by
        have htri : |(Φ_col y) 1| ≤ |(Φ_col y) 1 - c| + |c| := by
          have : (Φ_col y) 1 = ((Φ_col y) 1 - c) + c := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        linarith
      have hu0_abs : 3 / 2 < |(Φ_col y) 0| := by
        rcases lt_max_iff.mp hm_gt with h0 | h1
        · exact h0
        · linarith
      have hu0_gt : 3 / 2 < (Φ_col y) 0 := by
        rwa [abs_of_nonneg hu0_nonneg] at hu0_abs
      rcases (hTet_base t₁ ht₁).2.2.2.1 with h0_neg | h0_mid | h0_ge1
      · linarith [h0_neg y hy_tet]
      · linarith [(h0_mid y hy_tet).2]
      · exact h0_ge1
    have hf2_0 : 0 ≤ csus_f2 K₀ V_S₀ y := (hBounds_Ψ y hy).1
    constructor
    · 
      constructor
      · intro hPsi_ge
        by_contra hnot
        push_neg at hnot
        obtain ⟨hu0_pos, hu1_lt⟩ := hnot
        have hEast : ∀ z ∈ polyCellSet (tetOf t₁), 1 ≤ (Φ_col z) 0 :=
          hEastForce (le_of_lt hu0_pos) (by linarith)
        have hz : csus_inCollarZone Φ_col r₁' r₂' δ_col y := ⟨le_of_lt hu0_pos, hrad_y⟩
        have hg1_lt : |(Φ_col y) 1 - c| / (2 * η₀) < 1 / 2 := by
          have h2eta : 0 < 2 * η₀ := by linarith
          rw [div_lt_iff₀ h2eta]
          linarith
        by_cases hSub : tetFinset t₁ ⊆ V_S₁
        · linarith [(hPureTet t₁ ht₁ hSub y hy_tet).1]
        · by_cases hInter : (tetFinset t₁ ∩ V_S₁).Nonempty
          · obtain ⟨_, _, _, hColMix⟩ := hMixedAll t₁ ht₁ hInter hSub
            have h4f2 : 4 * η₀ * csus_f2 K₀ V_S₀ y ≤ |(Φ_col y) 1 - c| :=
              (hColMix hRad_T).2 y hy_tet |>.2
            have hf2_lt : csus_f2 K₀ V_S₀ y < 1 / 4 := by
              nlinarith
            rw [hPsi_in y hz, hth0, sub_zero] at hPsi_ge
            have hmin_lt : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y)
                (|(Φ_col y) 1 - c| / (2 * η₀)) < 1 / 2 :=
              lt_of_le_of_lt (min_le_right _ _) hg1_lt
            have hmax_lt : max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y)
                (|(Φ_col y) 1 - c| / (2 * η₀))) (csus_f2 K₀ V_S₀ y) < 1 / 2 :=
              max_lt hmin_lt (by linarith)
            have hPsi_lt : min 1 (max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y)
                (|(Φ_col y) 1 - c| / (2 * η₀))) (csus_f2 K₀ V_S₀ y)) < 1 / 2 :=
              lt_of_le_of_lt (min_le_right _ _) hmax_lt
            linarith
          · have h4eta := (hNonStarTet t₁ ht₁ hInter y hy_tet).2 hEast hRad_T
            linarith
      · rintro (hu0_le | heta_le)
        · have hNotInter : ¬ (tetFinset t₁ ∩ V_S₁).Nonempty := by
            rintro ⟨v_star, hv_inter⟩
            obtain ⟨hv_tet, hv_VS1⟩ := Finset.mem_inter.mp hv_inter
            have hv_in : K₁.pos v_star ∈ polyCellSet (tetOf t₁) :=
              hVertInTet t₁ ht₁ v_star hv_tet
            have hrad_v : plTorusDist (Φ_col (K₁.pos v_star)) ≤ r_b ∨
                r_c ≤ plTorusDist (Φ_col (K₁.pos v_star)) := by
              rcases hRad_T with hb | hc
              · exact Or.inl (hb _ hv_in)
              · exact Or.inr (hc _ hv_in)
            have hv0 : 3 / 2 ≤ (Φ_col (K₁.pos v_star)) 0 := (hVS1_col v_star hv_VS1 hrad_v).1
            rcases (hTet_base t₁ ht₁).2.2.2.1 with h0_neg | h0_mid | h0_ge1
            · linarith [h0_neg _ hv_in]
            · linarith [(h0_mid _ hv_in).2]
            · linarith [h0_ge1 y hy_tet]
          rw [(hNonStarTet t₁ ht₁ hNotInter y hy_tet).1]
          norm_num
        · by_cases hu0_nonneg : 0 ≤ (Φ_col y) 0
          · have hz : csus_inCollarZone Φ_col r₁' r₂' δ_col y := ⟨hu0_nonneg, hrad_y⟩
            rw [hPsi_in y hz, hth0, sub_zero]
            have hg1_ge : 1 / 2 ≤ |(Φ_col y) 1 - c| / (2 * η₀) := by
              have h2eta : 0 < 2 * η₀ := by linarith
              rw [le_div_iff₀ h2eta]
              linarith
            have hf1_ge : 1 / 2 ≤ min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y)
                (|(Φ_col y) 1 - c| / (2 * η₀)) :=
              le_min (by linarith) hg1_ge
            exact le_min (by norm_num) (le_trans hf1_ge (le_max_left _ _))
          · have hu0_le : (Φ_col y) 0 ≤ 0 := by linarith
            have hNotInter : ¬ (tetFinset t₁ ∩ V_S₁).Nonempty := by
              rintro ⟨v_star, hv_inter⟩
              obtain ⟨hv_tet, hv_VS1⟩ := Finset.mem_inter.mp hv_inter
              have hv_in : K₁.pos v_star ∈ polyCellSet (tetOf t₁) :=
                hVertInTet t₁ ht₁ v_star hv_tet
              have hrad_v : plTorusDist (Φ_col (K₁.pos v_star)) ≤ r_b ∨
                  r_c ≤ plTorusDist (Φ_col (K₁.pos v_star)) := by
                rcases hRad_T with hb | hc
                · exact Or.inl (hb _ hv_in)
                · exact Or.inr (hc _ hv_in)
              have hv0 : 3 / 2 ≤ (Φ_col (K₁.pos v_star)) 0 := (hVS1_col v_star hv_VS1 hrad_v).1
              rcases (hTet_base t₁ ht₁).2.2.2.1 with h0_neg | h0_mid | h0_ge1
              · linarith [h0_neg _ hv_in]
              · linarith [(h0_mid _ hv_in).2]
              · linarith [h0_ge1 y hy_tet]
            rw [(hNonStarTet t₁ ht₁ hNotInter y hy_tet).1]
            norm_num
    · 
      intro sgn hsgn
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
      have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      constructor
      · rintro ⟨hPsi_le34, hBic_eq⟩
        have hPsi_half : Ψ_K y = 1 / 2 := by
          rw [← hAbs_Φbic y hy hPsi_le34, hBic_eq, abs_mul, hsgn_abs]
          norm_num
        have hNotSub : ¬ (tetFinset t₁ ⊆ V_S₁) := by
          intro hSub
          linarith [(hPureTet t₁ ht₁ hSub y hy_tet).1]
        have hInter : (tetFinset t₁ ∩ V_S₁).Nonempty := by
          by_contra hNotInter
          linarith [(hNonStarTet t₁ ht₁ hNotInter y hy_tet).1]
        obtain ⟨sgn_T, hsgn_T, hBic_T, hColMix⟩ := hMixedAll t₁ ht₁ hInter hNotSub
        obtain ⟨hEast, hMixPt⟩ := hColMix hRad_T
        obtain ⟨hsgn_abs_y, h4f2⟩ := hMixPt y hy_tet
        have hu0_nonneg : 0 ≤ (Φ_col y) 0 := by linarith [hEast y hy_tet]
        have hsgn_eq : sgn_T = sgn := by
          have := hBic_T y hy_tet
          rw [hBic_eq, hPsi_half] at this
          linarith
        have hz : csus_inCollarZone Φ_col r₁' r₂' δ_col y := ⟨hu0_nonneg, hrad_y⟩
        have hPsi_exp := hPsi_in y hz
        rw [hPsi_half, hth0, sub_zero] at hPsi_exp
        let g₁ : ℝ := |(Φ_col y) 1 - c| / (2 * η₀)
        have h2f2_le : 2 * csus_f2 K₀ V_S₀ y ≤ g₁ := by
          dsimp only [g₁]
          have h2eta : 0 < 2 * η₀ := by linarith
          rw [le_div_iff₀ h2eta]
          linarith
        have hg1_half : g₁ = 1 / 2 := by
          rcases lt_trichotomy g₁ (1 / 2) with hlt | heq | hgt
          · exfalso
            have hf2_lt : csus_f2 K₀ V_S₀ y < 1 / 4 := by linarith
            have hmin_lt : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y) g₁ < 1 / 2 :=
              lt_of_le_of_lt (min_le_right _ _) hlt
            have hmax_lt : max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y) g₁)
                (csus_f2 K₀ V_S₀ y) < 1 / 2 :=
              max_lt hmin_lt (by linarith)
            have h_lt : min 1 (max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y) g₁)
                (csus_f2 K₀ V_S₀ y)) < 1 / 2 :=
              lt_of_le_of_lt (min_le_right _ _) hmax_lt
            linarith [hPsi_exp]
          · exact heq
          · exfalso
            have hmin_gt : 1 / 2 < min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y) g₁ :=
              lt_min (by linarith) hgt
            have hmax_gt : 1 / 2 < max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y) g₁)
                (csus_f2 K₀ V_S₀ y) :=
              lt_of_lt_of_le hmin_gt (le_max_left _ _)
            have h_gt : 1 / 2 < min 1 (max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y) g₁)
                (csus_f2 K₀ V_S₀ y)) :=
              lt_min (by norm_num) hmax_gt
            linarith [hPsi_exp]
        have habs_eta : |(Φ_col y) 1 - c| = η₀ := by
          dsimp only [g₁] at hg1_half
          have h2eta : (2 * η₀ : ℝ) ≠ 0 := by linarith
          have := (div_eq_iff h2eta).mp hg1_half
          linarith
        have hsgn_diff : sgn * ((Φ_col y) 1 - c) = η₀ := by
          rw [← hsgn_eq, hsgn_abs_y, habs_eta]
        have hdiff_eq : (Φ_col y) 1 - c = sgn * η₀ := by
          calc (Φ_col y) 1 - c
              = (sgn * sgn) * ((Φ_col y) 1 - c) := by rw [hsgn_sq, one_mul]
            _ = sgn * (sgn * ((Φ_col y) 1 - c)) := by ring
            _ = sgn * η₀ := by rw [hsgn_diff]
        exact ⟨hu0_nonneg, by linarith⟩
      · rintro ⟨hu0_nonneg, hu1_eq⟩
        have hdiff_eq : (Φ_col y) 1 - c = sgn * η₀ := by linarith
        have habs_eta : |(Φ_col y) 1 - c| = η₀ := by
          rw [hdiff_eq, abs_mul, hsgn_abs, one_mul, abs_of_pos hη₀_pos]
        have hEast : ∀ z ∈ polyCellSet (tetOf t₁), 1 ≤ (Φ_col z) 0 :=
          hEastForce hu0_nonneg (by linarith)
        have hNotSub : ¬ (tetFinset t₁ ⊆ V_S₁) := by
          intro hSub
          have hy1_c := (hPureTet t₁ ht₁ hSub y hy_tet).2.2 hRad_T
          rw [hy1_c, sub_self, abs_zero] at habs_eta
          linarith
        have hInter : (tetFinset t₁ ∩ V_S₁).Nonempty := by
          by_contra hNotInter
          have h4eta := (hNonStarTet t₁ ht₁ hNotInter y hy_tet).2 hEast hRad_T
          linarith
        obtain ⟨sgn_T, hsgn_T, hBic_T, hColMix⟩ := hMixedAll t₁ ht₁ hInter hNotSub
        obtain ⟨_, hMixPt⟩ := hColMix hRad_T
        obtain ⟨hsgn_abs_y, h4f2⟩ := hMixPt y hy_tet
        have hsgn_eq : sgn_T = sgn := by
          rw [habs_eta, hdiff_eq] at hsgn_abs_y
          have hprod1 : (sgn_T * sgn) * η₀ = 1 * η₀ := by linarith
          have hss : sgn_T * sgn = 1 := mul_right_cancel₀ (ne_of_gt hη₀_pos) hprod1
          rcases hsgn_T with rfl | rfl <;> rcases hsgn with rfl | rfl <;> linarith
        have hf2_le14 : csus_f2 K₀ V_S₀ y ≤ 1 / 4 := by
          rw [habs_eta] at h4f2
          nlinarith
        have hg1_half : |(Φ_col y) 1 - c| / (2 * η₀) = 1 / 2 := by
          rw [habs_eta]
          have hne : η₀ ≠ 0 := ne_of_gt hη₀_pos
          field_simp
        have hz : csus_inCollarZone Φ_col r₁' r₂' δ_col y := ⟨hu0_nonneg, hrad_y⟩
        have hPsi_half : Ψ_K y = 1 / 2 := by
          rw [hPsi_in y hz, hth0, sub_zero, hg1_half]
          have hmin : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y) (1 / 2) = 1 / 2 :=
            min_eq_right (by linarith)
          rw [hmin, max_eq_left (by linarith), min_eq_right (by norm_num)]
        refine ⟨by linarith, ?_⟩
        rw [hBic_T y hy_tet, hsgn_eq, hPsi_half]

  exact ⟨cells_core, hPart_core, hCont_Ψ, hBounds_Ψ, hAff_Ψ, hZero_Ψ,
    hCont_Φbic, hAbs_Φbic, hFlat_col, hComp_Wcore, hStar_sgn⟩


theorem csus_ccb_star_retractions_and_mk_partition : ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core : List PolyCell3),
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      ContinuousOn Φ_col (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      IsCompact V_out →
      IsOpen O_sub →
      annSurfCarrier K ⊆ V_out \ O_sub →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_ccb_IsCramerBase (compCoreShell V_out O_sub Φ_col r₁ r₂)
        {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
        K₀ V_S₀ →
      csus_ccb_IsCoreScalarSpec V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core →
      ∃ cells_MK : List PolyCell3,
        let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
        let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
        let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
        let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
        let π₀ := csus_pi0Fn K₀ V_S₀
        let ρ_out := csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
        let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
        IsCompact M_K ∧
        IsPolyCellPartition M_K cells_MK ∧
        ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 1 / 2} ∧
        Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 1 / 2} F_core ∧
        (∀ p ∈ F_core, π₀ p = p) ∧
        ContinuousOn ρ_out (W_core \ F_core) ∧
        Set.MapsTo ρ_out (W_core \ F_core) M_K ∧
        (∀ y ∈ M_K, ρ_out y = y) ∧
        (∀ y ∈ W_core, Ψ_K y ≤ 1 / 2 → 0 < Φ_bic y →
          Ψ_K (ρ_out y) = 1 / 2 ∧ Φ_bic (ρ_out y) = 1 / 2 ∧ π₀ (ρ_out y) = π₀ y) ∧
        (∀ y ∈ W_core, Ψ_K y ≤ 1 / 2 → Φ_bic y < 0 →
          Ψ_K (ρ_out y) = 1 / 2 ∧ Φ_bic (ρ_out y) = -(1 / 2) ∧ π₀ (ρ_out y) = π₀ y) ∧
        (∀ y ∈ W_core, r₁' < plTorusDist (Φ_col y) → plTorusDist (Φ_col y) < r₂' →
          0 < Ψ_K y → Ψ_K y ≤ 1 / 2 →
          r₁' < plTorusDist (Φ_col (ρ_out y)) ∧ plTorusDist (Φ_col (ρ_out y)) < r₂') :=
by
  classical
  intro V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
    cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core
    hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hCont_Φcol hMaps_Φcol hComp_V hOpen_Osub hSub_K hBase hCramer hScalar

  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₁ : CombMan3 := sdCombMan K₀
  let V_S₁ : Finset (Fin K₁.n) := csus_VS1 K₀ V_S₀
  let Ψ_K : R3 → ℝ := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic : R3 → ℝ := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let π₀ : R3 → R3 := csus_pi0Fn K₀ V_S₀
  let ρ_out : R3 → R3 := csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let M_K : Set R3 := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
  let D_half : Set R3 := {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 1 / 2}
  let r_a : ℝ := csus_rA r₁' δ_col
  let r_b : ℝ := csus_rB r₁' δ_col
  let r_c : ℝ := csus_rC r₂' δ_col
  let r_d : ℝ := csus_rD r₂' δ_col

  have hSub_F : F_core ⊆ W_core := fun y hy => ⟨hSub_K hy.1, hy.2.1, hy.2.2⟩

  rcases id hBase with
    ⟨_, _, hη₀_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, hK1_inj, _,
     _, _, _, hK1_full, _, _, _, _, hSurfCol, hLinkCol, hTetCol, _⟩
  rcases id hCramer with ⟨hPart_tets, hCont_bary, hCont_f2, hBaryW, hTetBary⟩
  rcases id hScalar with
    ⟨hPart_core, hCont_Ψ, hBounds_Ψ, hAff_Ψ, hZero_Ψ, _, hAbs_Φbic, _, hComp_Wcore, hTetSign⟩

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hAffValR3 : ∀ (L : R3 →ᵃ[ℝ] R3) (x : R3), L x = L.linear x + L 0 := by
    intro L x
    simpa only [vadd_eq_add, add_zero] using L.map_vadd (0 : R3) x
  have hAffValR : ∀ (L : R3 →ᵃ[ℝ] ℝ) (x : R3), L x = L.linear x + L 0 := by
    intro L x
    simpa only [vadd_eq_add, add_zero] using L.map_vadd (0 : R3) x
  have hAffSegR3 : ∀ (L : R3 →ᵃ[ℝ] R3) (a b : R3) (t : ℝ),
      L ((1 - t) • a + t • b) = (1 - t) • L a + t • L b := by
    intro L a b t
    rw [hAffValR3 L ((1 - t) • a + t • b), hAffValR3 L a, hAffValR3 L b,
      map_add, map_smul, map_smul]
    module
  have hAffSegR : ∀ (g : R3 →ᵃ[ℝ] ℝ) (a b : R3) (t : ℝ),
      g ((1 - t) • a + t • b) = (1 - t) * g a + t * g b := by
    intro g a b t
    rw [hAffValR g ((1 - t) • a + t • b), hAffValR g a, hAffValR g b,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hGeomSumSub : ∀ (s : Finset (Fin K₁.n)) (w' : Fin K₁.n → ℝ),
      (∀ u : Fin K₁.n, u ∉ s → w' u = 0) →
      K₁.geomMap w' = ∑ u ∈ s, w' u • K₁.pos u := by
    intro s w' hw'
    dsimp only [CombMan3.geomMap]
    exact (Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => by
      rw [hw' u hu, zero_smul])).symm
  have hAffCombR3 : ∀ (L : R3 →ᵃ[ℝ] R3) (s : Finset (Fin K₁.n)) (w' : Fin K₁.n → ℝ),
      ∑ u ∈ s, w' u = 1 → (∀ u : Fin K₁.n, u ∉ s → w' u = 0) →
      L (K₁.geomMap w') = ∑ u ∈ s, w' u • L (K₁.pos u) := by
    intro L s w' hsum hw'
    rw [hGeomSumSub s w' hw', hAffValR3 L, map_sum]
    have hL0 : L 0 = ∑ u ∈ s, w' u • L 0 := by
      rw [← Finset.sum_smul, hsum, one_smul]
    conv_lhs => rhs; rw [hL0]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, ← smul_add, ← hAffValR3 L (K₁.pos u)]
  have hAffCombR : ∀ (g : R3 →ᵃ[ℝ] ℝ) (s : Finset (Fin K₁.n)) (w' : Fin K₁.n → ℝ),
      ∑ u ∈ s, w' u = 1 → (∀ u : Fin K₁.n, u ∉ s → w' u = 0) →
      g (K₁.geomMap w') = ∑ u ∈ s, w' u * g (K₁.pos u) := by
    intro g s w' hsum hw'
    rw [hGeomSumSub s w' hw', hAffValR g, map_sum]
    have hg0 : g 0 = ∑ u ∈ s, w' u * g 0 := by
      rw [← Finset.sum_mul, hsum, one_mul]
    conv_lhs => rhs; rw [hg0]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, smul_eq_mul, ← mul_add, ← hAffValR g (K₁.pos u)]
  have hCoordSum : ∀ (s : Finset (Fin K₁.n)) (w' : Fin K₁.n → ℝ) (f : Fin K₁.n → R3) (i : Fin 3),
      (∑ u ∈ s, w' u • f u) i = ∑ u ∈ s, w' u * (f u i) := by
    intro s w' f i
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change w' a * f a i + (∑ u ∈ s', w' u • f u) i = _
      rw [ih]

  
  
  
  have hSumVS1 : ∀ (w : Fin K₁.n → ℝ),
      ∑ u : Fin K₁.n, w u = 1 →
      ∑ u ∈ V_S₁, w u = 1 - ∑ u ∈ Finset.univ \ V_S₁, w u := by
    intro w hsum
    have hsplit := Finset.sum_sdiff (Finset.subset_univ V_S₁) (f := w)
    linarith

  have hCont_π₀ : ContinuousOn π₀ D_half := by
    have hSubD : D_half ⊆ W_core := fun _ hy => hy.1
    have hCont_bD : ContinuousOn (csus_baryCoords K₀) D_half := hCont_bary.mono hSubD
    have hCont_f2D : ContinuousOn (csus_f2 K₀ V_S₀) D_half := hCont_f2.mono hSubD
    have hDenomNe : ∀ y ∈ D_half, 1 - csus_f2 K₀ V_S₀ y ≠ 0 := by
      intro y hy
      have hf2_le : csus_f2 K₀ V_S₀ y ≤ Ψ_K y := (hBounds_Ψ y hy.1).2.1
      have hψ_le : Ψ_K y ≤ 1 / 2 := hy.2
      linarith
    have hCont_den : ContinuousOn (fun y => 1 - csus_f2 K₀ V_S₀ y) D_half :=
      continuousOn_const.sub hCont_f2D
    change ContinuousOn
      (fun y => ∑ u : Fin K₁.n,
        (if u ∈ csus_VS1 K₀ V_S₀ then csus_baryCoords K₀ y u / (1 - csus_f2 K₀ V_S₀ y) else (0 : ℝ)) •
          K₁.pos u) D_half
    refine continuousOn_finsetSum Finset.univ fun u _ => ?_
    by_cases hu : u ∈ csus_VS1 K₀ V_S₀
    · simp only [hu, ↓reduceIte]
      exact (((continuous_apply u).comp_continuousOn hCont_bD).div hCont_den hDenomNe).smul
        continuousOn_const
    · simp only [hu, ↓reduceIte]
      exact (continuousOn_const : ContinuousOn (fun _ : R3 => (0 : ℝ)) D_half).smul
        continuousOn_const

  have hPi0_in_Fcore : ∀ y ∈ W_core, csus_f2 K₀ V_S₀ y < 1 → π₀ y ∈ F_core := by
    intro y hy hf2_lt
    have h1mf2_pos : 0 < 1 - csus_f2 K₀ V_S₀ y := by linarith
    have hw_carr : csus_baryCoords K₀ y ∈ K₁.carrier := (hBaryW y hy).1
    rcases hw_carr with ⟨t₁, ht₁, hw_nonneg, hw_sum, hw_supp⟩
    let w_p : Fin K₁.n → ℝ := fun u =>
      if u ∈ csus_VS1 K₀ V_S₀ then csus_baryCoords K₀ y u / (1 - csus_f2 K₀ V_S₀ y) else 0
    have hwp_carr : w_p ∈ K₁.carrier := by
      refine ⟨t₁, ht₁, ?_, ?_, ?_⟩
      · intro u
        dsimp only [w_p]
        split_ifs
        · exact div_nonneg (hw_nonneg u) (le_of_lt h1mf2_pos)
        · exact le_rfl
      · dsimp only [w_p]
        rw [Finset.sum_ite_mem_eq, ← Finset.sum_div]
        have hsum_vs1 : ∑ u ∈ csus_VS1 K₀ V_S₀, csus_baryCoords K₀ y u =
            1 - csus_f2 K₀ V_S₀ y := hSumVS1 _ hw_sum
        rw [hsum_vs1, div_self (ne_of_gt h1mf2_pos)]
      · intro u hu_not
        dsimp only [w_p]
        rw [hw_supp u hu_not, zero_div, ite_self]
    refine (hK1_full w_p hwp_carr).mpr ?_
    intro u hu_pos
    by_contra hu_not
    have hzero : w_p u = 0 := by simp only [w_p, hu_not, ↓reduceIte]
    linarith

  have hMaps_π₀ : Set.MapsTo π₀ D_half F_core := by
    intro y hy
    have hf2_le : csus_f2 K₀ V_S₀ y ≤ Ψ_K y := (hBounds_Ψ y hy.1).2.1
    have hψ_le : Ψ_K y ≤ 1 / 2 := hy.2
    exact hPi0_in_Fcore y hy.1 (by linarith)

  have hId_π₀ : ∀ p ∈ F_core, π₀ p = p := by
    intro p hp
    have hpW : p ∈ W_core := hSub_F hp
    obtain ⟨hw_carr, hw_geom, _, _, hf2_iff⟩ := hBaryW p hpW
    have hf2_zero : csus_f2 K₀ V_S₀ p = 0 := hf2_iff.mpr hp
    rcases hw_carr with ⟨_, _, hw_nonneg, _, _⟩
    have hw_zero_out : ∀ u ∈ Finset.univ \ csus_VS1 K₀ V_S₀, csus_baryCoords K₀ p u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw_nonneg u)).mp hf2_zero
    have hfun_eq : (fun u =>
        if u ∈ csus_VS1 K₀ V_S₀ then
          csus_baryCoords K₀ p u / (1 - csus_f2 K₀ V_S₀ p)
        else 0) = csus_baryCoords K₀ p := by
      funext u
      by_cases hu : u ∈ csus_VS1 K₀ V_S₀
      · simp only [hu, ↓reduceIte, hf2_zero, sub_zero, div_one]
      · simp only [hu, ↓reduceIte]
        exact (hw_zero_out u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)).symm
    change K₁.geomMap _ = p
    rw [hfun_eq]
    exact hw_geom

  
  have hJoinRay : ∀ y ∈ W_core \ F_core, csus_f2 K₀ V_S₀ y < 1 →
      ∃ (q : R3) (s_T : ℝ),
        let p := π₀ y
        let f₂ := csus_f2 K₀ V_S₀ y
        let z : ℝ → R3 := fun t => (1 - t) • p + t • q
        0 < f₂ ∧
        (s_T = 1 ∨ s_T = -1) ∧
        p ∈ F_core ∧
        q ∈ W_core ∧
        y - p = f₂ • (q - p) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          z t ∈ W_core ∧
          csus_f2 K₀ V_S₀ (z t) = t ∧
          Φ_bic (z t) = s_T * Ψ_K (z t) ∧
          plTorusDist (Φ_col (z t)) =
            (1 - t) * plTorusDist (Φ_col p) + t * plTorusDist (Φ_col q) ∧
          csus_theta Φ_col r₁' r₂' δ_col (z t) =
            (1 - t) * csus_theta Φ_col r₁' r₂' δ_col p +
              t * csus_theta Φ_col r₁' r₂' δ_col q) ∧
        |csus_theta Φ_col r₁' r₂' δ_col q - csus_theta Φ_col r₁' r₂' δ_col p| ≤ 1 / 5 ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, π₀ (z t) = p) ∧
        ((plTorusDist (Φ_col p) ≤ r₁' ∧ plTorusDist (Φ_col q) ≤ r₁') ∨
         (r₁' ≤ plTorusDist (Φ_col p) ∧ r₁' ≤ plTorusDist (Φ_col q))) ∧
        ((plTorusDist (Φ_col p) ≤ r₂' ∧ plTorusDist (Φ_col q) ≤ r₂') ∨
         (r₂' ≤ plTorusDist (Φ_col p) ∧ r₂' ≤ plTorusDist (Φ_col q))) ∧
        ((plTorusDist (Φ_col y) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col y)) →
          4 * η₀ ≤ |(Φ_col q) 1 - c| ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            csus_inCollarZone Φ_col r₁' r₂' δ_col (z t) ∧
            |(Φ_col (z t)) 1 - c| = t * |(Φ_col q) 1 - c|) ∧
        ((r_b ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_c) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            r_b ≤ plTorusDist (Φ_col (z t)) ∧ plTorusDist (Φ_col (z t)) ≤ r_c) := by
    rintro y ⟨hyW, hyNotF⟩ hf2_lt
    let f₂ : ℝ := csus_f2 K₀ V_S₀ y
    have hf2_nonneg : 0 ≤ f₂ := (hBaryW y hyW).2.2.1
    have hf2_ne : f₂ ≠ 0 := fun h0 => hyNotF ((hBaryW y hyW).2.2.2.2.mp h0)
    have hf2_pos : 0 < f₂ := lt_of_le_of_ne hf2_nonneg hf2_ne.symm
    have h1mf2_pos : 0 < 1 - f₂ := by linarith
    have h1mf2_ne : 1 - f₂ ≠ 0 := ne_of_gt h1mf2_pos

    
    have hy_union : y ∈ {x : R3 | ∃ H ∈ K₁.tets.map
        (fun t₁ => tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)),
        x ∈ polyCellSet H} := by
      rwa [← hPart_tets.2.2]
    rcases hy_union with ⟨_, ht_map, hy_cell⟩
    rcases List.mem_map.mp ht_map with ⟨t₁, ht₁, rfl⟩
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    let Δ_T : Set R3 := polyCellSet (tetCell T)
    have hy_Δ : y ∈ Δ_T := hy_cell
    have hΔ_sub_W : Δ_T ⊆ W_core := by
      intro x hx
      dsimp only [W_core]
      rw [hPart_tets.2.2]
      exact ⟨tetCell T, List.mem_map_of_mem ht₁, hx⟩

    obtain ⟨_, hCellIff, hCellBary⟩ := hTetBary t₁ ht₁
    have hVertInΔ : ∀ u ∈ tetFinset t₁, K₁.pos u ∈ Δ_T := by
      intro u hu
      refine (hCellIff (K₁.pos u)).mpr ⟨fun v => if v = u then 1 else 0, ?_, ?_⟩
      · refine ⟨fun v => by by_cases hvu : v = u <;> simp [hvu], by simp, ?_⟩
        intro v hv
        have hne : v ≠ u := fun h => hv (h ▸ hu)
        simp [hne]
      · simp [CombMan3.geomMap]
        rfl

    let w : Fin K₁.n → ℝ := csus_baryCoords K₀ y
    obtain ⟨⟨hw_nonneg, hw_sum, hw_supp⟩, hw_geom⟩ := hCellBary y hy_Δ
    have hw_sum_tet : ∑ u ∈ tetFinset t₁, w u = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (tetFinset t₁))
        (fun u _ hu => hw_supp u hu)]
      exact hw_sum
    have hw_sum_vs1 : ∑ u ∈ V_S₁, w u = 1 - f₂ := hSumVS1 w hw_sum

    
    have hEx_up : ∃ u_p ∈ V_S₁, 0 < w u_p := by
      by_contra! hle
      have hnp : ∑ u ∈ V_S₁, w u ≤ 0 := Finset.sum_nonpos hle
      linarith
    obtain ⟨u_p, hup_VS1, hup_pos⟩ := hEx_up
    have hup_tet : u_p ∈ tetFinset t₁ := by
      by_contra hnot
      linarith [hw_supp u_p hnot]
    have hEx_uq : ∃ u_q ∈ Finset.univ \ V_S₁, 0 < w u_q := by
      by_contra! hle
      have hnp : f₂ ≤ 0 := Finset.sum_nonpos hle
      linarith
    obtain ⟨u_q, huq_comp, huq_pos⟩ := hEx_uq
    have huq_tet : u_q ∈ tetFinset t₁ := by
      by_contra hnot
      linarith [hw_supp u_q hnot]
    have huq_not_VS1 : u_q ∉ V_S₁ := (Finset.mem_sdiff.mp huq_comp).2
    have hMix_ne : (tetFinset t₁ ∩ V_S₁).Nonempty := ⟨u_p, Finset.mem_inter.mpr ⟨hup_tet, hup_VS1⟩⟩
    have hMix_not_sub : ¬ (tetFinset t₁ ⊆ V_S₁) := fun hsub => huq_not_VS1 (hsub huq_tet)
    obtain ⟨s_T, hs_T, hBicΔ⟩ := hTetSign t₁ ht₁ hMix_ne hMix_not_sub

    
    let w_p : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then w u / (1 - f₂) else 0
    let w_q : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then 0 else w u / f₂
    have hwp_nonneg : ∀ u, 0 ≤ w_p u := by
      intro u; dsimp only [w_p]; split_ifs
      · exact div_nonneg (hw_nonneg u) (le_of_lt h1mf2_pos)
      · exact le_rfl
    have hwp_sum : ∑ u : Fin K₁.n, w_p u = 1 := by
      dsimp only [w_p]
      rw [Finset.sum_ite_mem_eq, ← Finset.sum_div, hw_sum_vs1, div_self h1mf2_ne]
    have hwp_supp : ∀ u, u ∉ tetFinset t₁ → w_p u = 0 := by
      intro u hu; dsimp only [w_p, w]; rw [hw_supp u hu, zero_div, ite_self]
    have hwq_nonneg : ∀ u, 0 ≤ w_q u := by
      intro u; dsimp only [w_q]; split_ifs
      · exact le_rfl
      · exact div_nonneg (hw_nonneg u) (le_of_lt hf2_pos)
    have hwq_sum : ∑ u : Fin K₁.n, w_q u = 1 := by
      have hrewrite : (fun u : Fin K₁.n => if u ∈ V_S₁ then 0 else w u / f₂) =
          (fun u : Fin K₁.n => if u ∈ Finset.univ \ V_S₁ then w u / f₂ else 0) := by
        funext u
        by_cases hu : u ∈ V_S₁ <;> simp [hu]
      dsimp only [w_q]
      rw [hrewrite, Finset.sum_ite_mem_eq, ← Finset.sum_div]
      exact div_self hf2_ne
    have hwq_supp : ∀ u, u ∉ tetFinset t₁ → w_q u = 0 := by
      intro u hu; dsimp only [w_q, w]; rw [hw_supp u hu, zero_div, ite_self]
    have hwp_sum_tet : ∑ u ∈ tetFinset t₁, w_p u = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (tetFinset t₁)) (fun u _ hu => hwp_supp u hu)]
      exact hwp_sum
    have hwq_sum_tet : ∑ u ∈ tetFinset t₁, w_q u = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (tetFinset t₁)) (fun u _ hu => hwq_supp u hu)]
      exact hwq_sum

    let p : R3 := π₀ y
    let q : R3 := K₁.geomMap w_q
    have hp_eq : p = K₁.geomMap w_p := rfl
    have hp_Δ : p ∈ Δ_T := (hCellIff p).mpr ⟨w_p, ⟨hwp_nonneg, hwp_sum, hwp_supp⟩, rfl⟩
    have hq_Δ : q ∈ Δ_T := (hCellIff q).mpr ⟨w_q, ⟨hwq_nonneg, hwq_sum, hwq_supp⟩, rfl⟩
    have hp_F : p ∈ F_core := hPi0_in_Fcore y hyW hf2_lt
    have hq_W : q ∈ W_core := hΔ_sub_W hq_Δ

    let w_t : ℝ → Fin K₁.n → ℝ := fun t u => (1 - t) * w_p u + t * w_q u
    let z : ℝ → R3 := fun t => (1 - t) • p + t • q
    have hGeom_wt : ∀ t : ℝ, K₁.geomMap (w_t t) = z t := by
      intro t
      dsimp only [CombMan3.geomMap, w_t, z, p, q]
      change (∑ i : Fin K₁.n, ((1 - t) * w_p i + t * w_q i) • K₁.pos i) =
        (1 - t) • (∑ i : Fin K₁.n, w_p i • K₁.pos i) +
          t • (∑ i : Fin K₁.n, w_q i • K₁.pos i)
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_smul, mul_smul, mul_smul]
    have hwf2_eq : w_t f₂ = w := by
      funext u
      dsimp only [w_t, w_p, w_q]
      by_cases hu : u ∈ V_S₁
      · simp only [hu, ↓reduceIte, mul_zero, add_zero]
        exact mul_div_cancel₀ _ h1mf2_ne
      · simp only [hu, ↓reduceIte, mul_zero, zero_add]
        exact mul_div_cancel₀ _ hf2_ne
    have hzf2_eq : z f₂ = y := by
      rw [← hGeom_wt f₂, hwf2_eq, hw_geom]
    have hyp_vec : y - p = f₂ • (q - p) := by
      rw [← hzf2_eq]
      dsimp only [z]
      module

    have hwt_simp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        w_t t ∈ simplexCarrier K₁.n (tetFinset t₁) := by
      rintro t ⟨ht0, ht1⟩
      have h1t : 0 ≤ 1 - t := by linarith
      refine ⟨?_, ?_, ?_⟩
      · intro u
        exact add_nonneg (mul_nonneg h1t (hwp_nonneg u)) (mul_nonneg ht0 (hwq_nonneg u))
      · dsimp only [w_t]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwp_sum, hwq_sum]
        ring
      · intro u hu
        dsimp only [w_t]
        rw [hwp_supp u hu, hwq_supp u hu]
        ring
    have hz_Δ : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ Δ_T := by
      intro t ht
      exact (hCellIff (z t)).mpr ⟨w_t t, hwt_simp t ht, hGeom_wt t⟩
    have hBary_zt : ∀ t ∈ Set.Icc (0 : ℝ) 1, csus_baryCoords K₀ (z t) = w_t t := by
      intro t ht
      have hzW : z t ∈ W_core := hΔ_sub_W (hz_Δ t ht)
      obtain ⟨hb_carr, hb_geom, _⟩ := hBaryW (z t) hzW
      have hwt_carr : w_t t ∈ K₁.carrier := ⟨t₁, ht₁, hwt_simp t ht⟩
      exact hK1_inj hb_carr hwt_carr (hb_geom.trans (hGeom_wt t).symm)
    have hf2_zt : ∀ t ∈ Set.Icc (0 : ℝ) 1, csus_f2 K₀ V_S₀ (z t) = t := by
      intro t ht
      change ∑ u ∈ Finset.univ \ V_S₁, csus_baryCoords K₀ (z t) u = t
      rw [hBary_zt t ht]
      have hcongr : ∑ u ∈ Finset.univ \ V_S₁, w_t t u =
          ∑ u ∈ Finset.univ \ V_S₁, t * (w u / f₂) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_not : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
        simp only [w_t, w_p, w_q, hu_not, ↓reduceIte, mul_zero, zero_add]
      rw [hcongr, ← Finset.mul_sum, ← Finset.sum_div]
      change t * (f₂ / f₂) = t
      rw [div_self hf2_ne, mul_one]
    have hpi0_zt : ∀ t ∈ Set.Ico (0 : ℝ) 1, π₀ (z t) = p := by
      rintro t ⟨ht0, ht1⟩
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, le_of_lt ht1⟩
      have h1t_ne : 1 - t ≠ 0 := by linarith
      have hfun_eq : (fun u =>
          if u ∈ csus_VS1 K₀ V_S₀ then
            csus_baryCoords K₀ (z t) u / (1 - csus_f2 K₀ V_S₀ (z t))
          else 0) = w_p := by
        funext u
        rw [hBary_zt t ht_Icc, hf2_zt t ht_Icc]
        by_cases hu : u ∈ V_S₁
        · have hu' : u ∈ csus_VS1 K₀ V_S₀ := hu
          simp only [w_t, w_p, w_q, hu, hu', ↓reduceIte, mul_zero, add_zero]
          exact mul_div_cancel_left₀ _ h1t_ne
        · have hu' : u ∉ csus_VS1 K₀ V_S₀ := hu
          simp only [w_p, hu, hu', ↓reduceIte]
      change K₁.geomMap _ = K₁.geomMap w_p
      rw [hfun_eq]

    
    obtain ⟨⟨A_col, hEq_A⟩, ⟨g_r, hEq_gr⟩, ⟨g_th, hEq_gth, hLip_gth⟩,
      hTri_u0, hSign_u1, hSign_r, _⟩ := hTetCol t₁ ht₁
    have hGr : ∀ x ∈ Δ_T, plTorusDist (Φ_col x) = g_r x := fun x hx => hEq_gr hx

    have hr_zt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        plTorusDist (Φ_col (z t)) =
          (1 - t) * plTorusDist (Φ_col p) + t * plTorusDist (Φ_col q) := by
      intro t ht
      rw [hGr _ (hz_Δ t ht), hGr _ hp_Δ, hGr _ hq_Δ]
      exact hAffSegR g_r p q t
    have hth_zt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        csus_theta Φ_col r₁' r₂' δ_col (z t) =
          (1 - t) * csus_theta Φ_col r₁' r₂' δ_col p +
            t * csus_theta Φ_col r₁' r₂' δ_col q := by
      intro t ht
      rw [hEq_gth (hz_Δ t ht), hEq_gth hp_Δ, hEq_gth hq_Δ]
      exact hAffSegR g_th p q t
    have hLip_pq : |csus_theta Φ_col r₁' r₂' δ_col q - csus_theta Φ_col r₁' r₂' δ_col p| ≤ 1 / 5 := by
      rw [hEq_gth hq_Δ, hEq_gth hp_Δ]
      exact hLip_gth q hq_Δ p hp_Δ
    have hr1'_pq : (plTorusDist (Φ_col p) ≤ r₁' ∧ plTorusDist (Φ_col q) ≤ r₁') ∨
        (r₁' ≤ plTorusDist (Φ_col p) ∧ r₁' ≤ plTorusDist (Φ_col q)) := by
      rcases hSign_r r₁' (by simp) with hle | hge
      · exact Or.inl ⟨hle p hp_Δ, hle q hq_Δ⟩
      · exact Or.inr ⟨hge p hp_Δ, hge q hq_Δ⟩
    have hr2'_pq : (plTorusDist (Φ_col p) ≤ r₂' ∧ plTorusDist (Φ_col q) ≤ r₂') ∨
        (r₂' ≤ plTorusDist (Φ_col p) ∧ r₂' ≤ plTorusDist (Φ_col q)) := by
      rcases hSign_r r₂' (by simp) with hle | hge
      · exact Or.inl ⟨hle p hp_Δ, hle q hq_Δ⟩
      · exact Or.inr ⟨hge p hp_Δ, hge q hq_Δ⟩

    
    have hActRadLe : ∀ (r_cut : ℝ),
        ((∀ x ∈ Δ_T, plTorusDist (Φ_col x) ≤ r_cut) ∨
         (∀ x ∈ Δ_T, r_cut ≤ plTorusDist (Φ_col x))) →
        plTorusDist (Φ_col y) ≤ r_cut →
        (∀ u : Fin K₁.n, 0 < w u → plTorusDist (Φ_col (K₁.pos u)) ≤ r_cut) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, plTorusDist (Φ_col (z t)) ≤ r_cut) := by
      intro r_cut hDich hry
      have hAct : ∀ u : Fin K₁.n, 0 < w u → plTorusDist (Φ_col (K₁.pos u)) ≤ r_cut := by
        intro u hu_pos
        have hu_tet : u ∈ tetFinset t₁ := by
          by_contra hnot; linarith [hw_supp u hnot]
        rcases hDich with hle | hge
        · exact hle (K₁.pos u) (hVertInΔ u hu_tet)
        · have hry_ge : r_cut ≤ plTorusDist (Φ_col y) := hge y hy_Δ
          have hry_eq : g_r y = r_cut := by
            rw [← hEq_gr hy_Δ]; linarith
          have hg_comb : g_r y = ∑ v ∈ tetFinset t₁, w v * g_r (K₁.pos v) := by
            rw [← hw_geom]; exact hAffCombR g_r (tetFinset t₁) w hw_sum_tet hw_supp
          have hsum_diff : ∑ v ∈ tetFinset t₁, w v * (g_r (K₁.pos v) - r_cut) = 0 := by
            have h1 : ∑ v ∈ tetFinset t₁, w v * (g_r (K₁.pos v) - r_cut) =
                (∑ v ∈ tetFinset t₁, w v * g_r (K₁.pos v)) -
                  (∑ v ∈ tetFinset t₁, w v) * r_cut := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
            rw [h1, ← hg_comb, hry_eq, hw_sum_tet, one_mul, sub_self]
          have hterm_nonneg : ∀ v ∈ tetFinset t₁, 0 ≤ w v * (g_r (K₁.pos v) - r_cut) := by
            intro v hv
            have hgv : r_cut ≤ g_r (K₁.pos v) := by
              rw [← hEq_gr (hVertInΔ v hv)]
              exact hge (K₁.pos v) (hVertInΔ v hv)
            exact mul_nonneg (hw_nonneg v) (by linarith)
          have hzero_u : w u * (g_r (K₁.pos u) - r_cut) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_diff u hu_tet
          have hgu_eq : g_r (K₁.pos u) = r_cut := by
            rcases mul_eq_zero.mp hzero_u with hw0 | hd0
            · linarith
            · linarith
          rw [hGr _ (hVertInΔ u hu_tet), hgu_eq]
      have hp_le : plTorusDist (Φ_col p) ≤ r_cut := by
        rw [hGr _ hp_Δ, hp_eq, hAffCombR g_r (tetFinset t₁) w_p hwp_sum_tet hwp_supp]
        calc ∑ u ∈ tetFinset t₁, w_p u * g_r (K₁.pos u)
            ≤ ∑ u ∈ tetFinset t₁, w_p u * r_cut := by
              refine Finset.sum_le_sum fun u hu => ?_
              rcases lt_or_eq_of_le (hwp_nonneg u) with hpos | hzero
              · have hwu_pos : 0 < w u := by
                  by_contra hle0
                  have hw0 : w u = 0 := le_antisymm (not_lt.mp hle0) (hw_nonneg u)
                  have hwp0 : w_p u = 0 := by simp [w_p, hw0]
                  linarith
                have hle_u : g_r (K₁.pos u) ≤ r_cut := by
                  rw [← hGr _ (hVertInΔ u hu)]; exact hAct u hwu_pos
                exact mul_le_mul_of_nonneg_left hle_u (le_of_lt hpos)
              · rw [← hzero, zero_mul, zero_mul]
          _ = r_cut := by rw [← Finset.sum_mul, hwp_sum_tet, one_mul]
      have hq_le : plTorusDist (Φ_col q) ≤ r_cut := by
        rw [hGr _ hq_Δ, hAffCombR g_r (tetFinset t₁) w_q hwq_sum_tet hwq_supp]
        calc ∑ u ∈ tetFinset t₁, w_q u * g_r (K₁.pos u)
            ≤ ∑ u ∈ tetFinset t₁, w_q u * r_cut := by
              refine Finset.sum_le_sum fun u hu => ?_
              rcases lt_or_eq_of_le (hwq_nonneg u) with hpos | hzero
              · have hwu_pos : 0 < w u := by
                  by_contra hle0
                  have hw0 : w u = 0 := le_antisymm (not_lt.mp hle0) (hw_nonneg u)
                  have hwq0 : w_q u = 0 := by simp [w_q, hw0]
                  linarith
                have hle_u : g_r (K₁.pos u) ≤ r_cut := by
                  rw [← hGr _ (hVertInΔ u hu)]; exact hAct u hwu_pos
                exact mul_le_mul_of_nonneg_left hle_u (le_of_lt hpos)
              · rw [← hzero, zero_mul, zero_mul]
          _ = r_cut := by rw [← Finset.sum_mul, hwq_sum_tet, one_mul]
      refine ⟨hAct, fun t ht => ?_⟩
      rw [hr_zt t ht]
      nlinarith [ht.1, ht.2]

    have hActRadGe : ∀ (r_cut : ℝ),
        ((∀ x ∈ Δ_T, plTorusDist (Φ_col x) ≤ r_cut) ∨
         (∀ x ∈ Δ_T, r_cut ≤ plTorusDist (Φ_col x))) →
        r_cut ≤ plTorusDist (Φ_col y) →
        (∀ u : Fin K₁.n, 0 < w u → r_cut ≤ plTorusDist (Φ_col (K₁.pos u))) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, r_cut ≤ plTorusDist (Φ_col (z t))) := by
      intro r_cut hDich hry
      have hAct : ∀ u : Fin K₁.n, 0 < w u → r_cut ≤ plTorusDist (Φ_col (K₁.pos u)) := by
        intro u hu_pos
        have hu_tet : u ∈ tetFinset t₁ := by
          by_contra hnot; linarith [hw_supp u hnot]
        rcases hDich with hle | hge
        · have hry_le : plTorusDist (Φ_col y) ≤ r_cut := hle y hy_Δ
          have hry_eq : g_r y = r_cut := by
            rw [← hGr _ hy_Δ]; linarith
          have hg_comb : g_r y = ∑ v ∈ tetFinset t₁, w v * g_r (K₁.pos v) := by
            rw [← hw_geom]; exact hAffCombR g_r (tetFinset t₁) w hw_sum_tet hw_supp
          have hsum_diff : ∑ v ∈ tetFinset t₁, w v * (r_cut - g_r (K₁.pos v)) = 0 := by
            have h1 : ∑ v ∈ tetFinset t₁, w v * (r_cut - g_r (K₁.pos v)) =
                (∑ v ∈ tetFinset t₁, w v) * r_cut -
                  (∑ v ∈ tetFinset t₁, w v * g_r (K₁.pos v)) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
            rw [h1, ← hg_comb, hry_eq, hw_sum_tet, one_mul, sub_self]
          have hterm_nonneg : ∀ v ∈ tetFinset t₁, 0 ≤ w v * (r_cut - g_r (K₁.pos v)) := by
            intro v hv
            have hgv : g_r (K₁.pos v) ≤ r_cut := by
              rw [← hGr _ (hVertInΔ v hv)]
              exact hle (K₁.pos v) (hVertInΔ v hv)
            exact mul_nonneg (hw_nonneg v) (by linarith)
          have hzero_u : w u * (r_cut - g_r (K₁.pos u)) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_diff u hu_tet
          have hgu_eq : g_r (K₁.pos u) = r_cut := by
            rcases mul_eq_zero.mp hzero_u with hw0 | hd0
            · linarith
            · linarith
          rw [hGr _ (hVertInΔ u hu_tet), hgu_eq]
        · exact hge (K₁.pos u) (hVertInΔ u hu_tet)
      have hp_ge : r_cut ≤ plTorusDist (Φ_col p) := by
        rw [hGr _ hp_Δ, hp_eq, hAffCombR g_r (tetFinset t₁) w_p hwp_sum_tet hwp_supp]
        calc r_cut = ∑ u ∈ tetFinset t₁, w_p u * r_cut := by
              rw [← Finset.sum_mul, hwp_sum_tet, one_mul]
          _ ≤ ∑ u ∈ tetFinset t₁, w_p u * g_r (K₁.pos u) := by
              refine Finset.sum_le_sum fun u hu => ?_
              rcases lt_or_eq_of_le (hwp_nonneg u) with hpos | hzero
              · have hwu_pos : 0 < w u := by
                  by_contra hle0
                  have hw0 : w u = 0 := le_antisymm (not_lt.mp hle0) (hw_nonneg u)
                  have hwp0 : w_p u = 0 := by simp [w_p, hw0]
                  linarith
                have hge_u : r_cut ≤ g_r (K₁.pos u) := by
                  rw [← hGr _ (hVertInΔ u hu)]; exact hAct u hwu_pos
                exact mul_le_mul_of_nonneg_left hge_u (le_of_lt hpos)
              · rw [← hzero, zero_mul, zero_mul]
      have hq_ge : r_cut ≤ plTorusDist (Φ_col q) := by
        rw [hGr _ hq_Δ, hAffCombR g_r (tetFinset t₁) w_q hwq_sum_tet hwq_supp]
        calc r_cut = ∑ u ∈ tetFinset t₁, w_q u * r_cut := by
              rw [← Finset.sum_mul, hwq_sum_tet, one_mul]
          _ ≤ ∑ u ∈ tetFinset t₁, w_q u * g_r (K₁.pos u) := by
              refine Finset.sum_le_sum fun u hu => ?_
              rcases lt_or_eq_of_le (hwq_nonneg u) with hpos | hzero
              · have hwu_pos : 0 < w u := by
                  by_contra hle0
                  have hw0 : w u = 0 := le_antisymm (not_lt.mp hle0) (hw_nonneg u)
                  have hwq0 : w_q u = 0 := by simp [w_q, hw0]
                  linarith
                have hge_u : r_cut ≤ g_r (K₁.pos u) := by
                  rw [← hGr _ (hVertInΔ u hu)]; exact hAct u hwu_pos
                exact mul_le_mul_of_nonneg_left hge_u (le_of_lt hpos)
              · rw [← hzero, zero_mul, zero_mul]
      refine ⟨hAct, fun t ht => ?_⟩
      rw [hr_zt t ht]
      nlinarith [ht.1, ht.2]

    have hCollarRay : (plTorusDist (Φ_col y) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col y)) →
        4 * η₀ ≤ |(Φ_col q) 1 - c| ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          csus_inCollarZone Φ_col r₁' r₂' δ_col (z t) ∧
          |(Φ_col (z t)) 1 - c| = t * |(Φ_col q) 1 - c| := by
      intro hColY
      have hDich_rb := hSign_r r_b (by simp [r_b])
      have hDich_rc := hSign_r r_c (by simp [r_c])
      have hActCol : (∀ u : Fin K₁.n, 0 < w u →
            plTorusDist (Φ_col (K₁.pos u)) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col (K₁.pos u))) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            plTorusDist (Φ_col (z t)) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col (z t))) := by
        rcases hColY with hrb | hrc
        · obtain ⟨ha, hz_le⟩ := hActRadLe r_b hDich_rb hrb
          exact ⟨fun u hu => Or.inl (ha u hu), fun t ht => Or.inl (hz_le t ht)⟩
        · obtain ⟨ha, hz_ge⟩ := hActRadGe r_c hDich_rc hrc
          exact ⟨fun u hu => Or.inr (ha u hu), fun t ht => Or.inr (hz_ge t ht)⟩
      
      have hup_u0 : 3 / 2 ≤ (Φ_col (K₁.pos u_p)) 0 :=
        (hSurfCol u_p hup_VS1 (hActCol.1 u_p hup_pos)).1
      have hup_Δ : K₁.pos u_p ∈ Δ_T := hVertInΔ u_p hup_tet
      have hEast_Δ : ∀ x ∈ Δ_T, 1 ≤ (Φ_col x) 0 := by
        rcases hTri_u0 with hu0_le0 | hu0_mid | hu0_ge1
        · exfalso; linarith [hu0_le0 (K₁.pos u_p) hup_Δ]
        · exfalso; linarith [(hu0_mid (K₁.pos u_p) hup_Δ).2]
        · exact hu0_ge1
      
      have hp_u1 : (Φ_col p) 1 = c := by
        have hAp := hAffCombR3 A_col (tetFinset t₁) w_p hwp_sum_tet hwp_supp
        rw [hEq_A hp_Δ, hp_eq, hAp, hCoordSum]
        have hcongr : ∑ u ∈ tetFinset t₁, w_p u * (A_col (K₁.pos u) 1) =
            ∑ u ∈ tetFinset t₁, w_p u * c := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [← hEq_A (hVertInΔ u hu)]
          rcases lt_or_eq_of_le (hwp_nonneg u) with hpos | hzero
          · have hu_VS1 : u ∈ V_S₁ := by
              by_contra hnot
              have h0 : w_p u = 0 := by simp [w_p, hnot]
              linarith
            have hwu_pos : 0 < w u := by
              by_contra hle0
              have hw0 : w u = 0 := le_antisymm (not_lt.mp hle0) (hw_nonneg u)
              have h0 : w_p u = 0 := by simp [w_p, hw0]
              linarith
            rw [(hSurfCol u hu_VS1 (hActCol.1 u hwu_pos)).2]
          · rw [← hzero, zero_mul, zero_mul]
        rw [hcongr, ← Finset.sum_mul, hwp_sum_tet, one_mul]
      
      have hq_vert_gap : ∀ u ∈ tetFinset t₁, 0 < w_q u →
          4 * η₀ ≤ |(Φ_col (K₁.pos u)) 1 - c| := by
        intro u hu hpos
        have hu_not_VS1 : u ∉ V_S₁ := by
          intro hmem
          have h0 : w_q u = 0 := by simp [w_q, hmem]
          linarith
        have hwu_pos : 0 < w u := by
          by_contra hle0
          have hw0 : w u = 0 := le_antisymm (not_lt.mp hle0) (hw_nonneg u)
          have h0 : w_q u = 0 := by simp [w_q, hw0]
          linarith
        have hu_u0 : 0 ≤ (Φ_col (K₁.pos u)) 0 :=
          le_trans zero_le_one (hEast_Δ (K₁.pos u) (hVertInΔ u hu))
        exact (hLinkCol u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not_VS1⟩)
          hu_u0 (hActCol.1 u hwu_pos)).1
      have hq_Aq : (Φ_col q) 1 = ∑ u ∈ tetFinset t₁, w_q u * ((Φ_col (K₁.pos u)) 1) := by
        have hAq := hAffCombR3 A_col (tetFinset t₁) w_q hwq_sum_tet hwq_supp
        rw [hEq_A hq_Δ, hAq, hCoordSum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← hEq_A (hVertInΔ u hu)]
      have hq_gap : 4 * η₀ ≤ |(Φ_col q) 1 - c| := by
        rcases hSign_u1 with hu1_le | hu1_ge
        · have hle_c : c - (Φ_col q) 1 =
              ∑ u ∈ tetFinset t₁, w_q u * (c - (Φ_col (K₁.pos u)) 1) := by
            rw [hq_Aq]
            have hc_sum : c = ∑ u ∈ tetFinset t₁, w_q u * c := by
              rw [← Finset.sum_mul, hwq_sum_tet, one_mul]
            conv_lhs => lhs; rw [hc_sum]
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
          have hge_4 : 4 * η₀ ≤ c - (Φ_col q) 1 := by
            rw [hle_c]
            calc 4 * η₀ = ∑ u ∈ tetFinset t₁, w_q u * (4 * η₀) := by
                  rw [← Finset.sum_mul, hwq_sum_tet, one_mul]
              _ ≤ ∑ u ∈ tetFinset t₁, w_q u * (c - (Φ_col (K₁.pos u)) 1) := by
                  refine Finset.sum_le_sum fun u hu => ?_
                  rcases lt_or_eq_of_le (hwq_nonneg u) with hpos | hzero
                  · have hgap_u := hq_vert_gap u hu hpos
                    have hle_u : (Φ_col (K₁.pos u)) 1 ≤ c := hu1_le _ (hVertInΔ u hu)
                    rw [abs_of_nonpos (by linarith)] at hgap_u
                    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hpos)
                  · rw [← hzero, zero_mul, zero_mul]
          have hq_le_c : (Φ_col q) 1 ≤ c := hu1_le q hq_Δ
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hge_c : (Φ_col q) 1 - c =
              ∑ u ∈ tetFinset t₁, w_q u * ((Φ_col (K₁.pos u)) 1 - c) := by
            rw [hq_Aq]
            have hc_sum : c = ∑ u ∈ tetFinset t₁, w_q u * c := by
              rw [← Finset.sum_mul, hwq_sum_tet, one_mul]
            conv_lhs => rhs; rw [hc_sum]
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
          have hge_4 : 4 * η₀ ≤ (Φ_col q) 1 - c := by
            rw [hge_c]
            calc 4 * η₀ = ∑ u ∈ tetFinset t₁, w_q u * (4 * η₀) := by
                  rw [← Finset.sum_mul, hwq_sum_tet, one_mul]
              _ ≤ ∑ u ∈ tetFinset t₁, w_q u * ((Φ_col (K₁.pos u)) 1 - c) := by
                  refine Finset.sum_le_sum fun u hu => ?_
                  rcases lt_or_eq_of_le (hwq_nonneg u) with hpos | hzero
                  · have hgap_u := hq_vert_gap u hu hpos
                    have hge_u : c ≤ (Φ_col (K₁.pos u)) 1 := hu1_ge _ (hVertInΔ u hu)
                    rw [abs_of_nonneg (by linarith)] at hgap_u
                    exact mul_le_mul_of_nonneg_left hgap_u (le_of_lt hpos)
                  · rw [← hzero, zero_mul, zero_mul]
          have hq_ge_c : c ≤ (Φ_col q) 1 := hu1_ge q hq_Δ
          rw [abs_of_nonneg (by linarith)]
          exact hge_4
      refine ⟨hq_gap, fun t ht => ⟨?_, ?_⟩⟩
      · exact ⟨le_trans zero_le_one (hEast_Δ (z t) (hz_Δ t ht)), hActCol.2 t ht⟩
      · have hA_zt : Φ_col (z t) = (1 - t) • Φ_col p + t • Φ_col q := by
          rw [hEq_A (hz_Δ t ht), hEq_A hp_Δ, hEq_A hq_Δ]
          exact hAffSegR3 A_col p q t
        have h1_zt : (Φ_col (z t)) 1 = (1 - t) * (Φ_col p) 1 + t * (Φ_col q) 1 := by
          rw [hA_zt]; rfl
        rw [h1_zt, hp_u1, show (1 - t) * c + t * (Φ_col q) 1 - c = t * ((Φ_col q) 1 - c) by ring,
          abs_mul, abs_of_nonneg ht.1]

    have hMidRay : (r_b ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_c) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          r_b ≤ plTorusDist (Φ_col (z t)) ∧ plTorusDist (Φ_col (z t)) ≤ r_c := by
      rintro ⟨hge_b, hle_c⟩ t ht
      exact ⟨(hActRadGe r_b (hSign_r r_b (by simp [r_b])) hge_b).2 t ht,
             (hActRadLe r_c (hSign_r r_c (by simp [r_c])) hle_c).2 t ht⟩

    exact ⟨q, s_T, hf2_pos, hs_T, hp_F, hq_W, hyp_vec,
      fun t ht => ⟨hΔ_sub_W (hz_Δ t ht), hf2_zt t ht, hBicΔ (z t) (hz_Δ t ht),
        hr_zt t ht, hth_zt t ht⟩,
      hLip_pq, hpi0_zt, hr1'_pq, hr2'_pq, hCollarRay, hMidRay⟩

  
  
  
  have hrb_sub_ra : 0 < r_b - r_a := by
    dsimp only [r_a, r_b, csus_rA, csus_rB]; linarith
  have hrd_sub_rc : 0 < r_d - r_c := by
    dsimp only [r_c, r_d, csus_rC, csus_rD]; linarith
  have hrb_lt_rc : r_b < r_c := by
    dsimp only [r_b, r_c, csus_rB, csus_rC]; linarith

  have hTheta_bounds : ∀ x : R3,
      0 ≤ csus_theta Φ_col r₁' r₂' δ_col x ∧ csus_theta Φ_col r₁' r₂' δ_col x ≤ 1 := by
    intro x
    unfold csus_theta
    exact ⟨le_min zero_le_one (le_min (le_max_left 0 _) (le_max_left 0 _)), min_le_left 1 _⟩

  have hTheta_mid : ∀ x : R3,
      r_b ≤ plTorusDist (Φ_col x) → plTorusDist (Φ_col x) ≤ r_c →
      csus_theta Φ_col r₁' r₂' δ_col x = 1 := by
    intro x hge_b hle_c
    unfold csus_theta
    change min 1 (min (max 0 ((plTorusDist (Φ_col x) - r_a) / (r_b - r_a)))
      (max 0 ((r_d - plTorusDist (Φ_col x)) / (r_d - r_c)))) = 1
    have hq1 : 1 ≤ (plTorusDist (Φ_col x) - r_a) / (r_b - r_a) :=
      (one_le_div hrb_sub_ra).mpr (by linarith)
    have hq2 : 1 ≤ (r_d - plTorusDist (Φ_col x)) / (r_d - r_c) :=
      (one_le_div hrd_sub_rc).mpr (by linarith)
    exact min_eq_left (le_min (le_trans hq1 (le_max_right 0 _)) (le_trans hq2 (le_max_right 0 _)))

  have hPsi_mid : ∀ x ∈ W_core,
      r_b ≤ plTorusDist (Φ_col x) → plTorusDist (Φ_col x) ≤ r_c →
      Ψ_K x = csus_f2 K₀ V_S₀ x := by
    intro x hxW hge_b hle_c
    obtain ⟨hf2_0, _, _⟩ := hBounds_Ψ x hxW
    have hf2_1 : csus_f2 K₀ V_S₀ x ≤ 1 := (hBaryW x hxW).2.2.2.1
    dsimp only [Ψ_K, csus_psiFn]
    split_ifs with hcz
    · rw [hTheta_mid x hge_b hle_c]
      have hf1_le : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ x)
          (|(Φ_col x) 1 - c| / (2 * η₀)) - 1 ≤ csus_f2 K₀ V_S₀ x := by
        have hm := min_le_left ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ x)
          (|(Φ_col x) 1 - c| / (2 * η₀))
        linarith
      rw [max_eq_right hf1_le, min_eq_right hf2_1]
    · rfl

  have hId_ρ_ge : ∀ y : R3, 1 / 2 ≤ Ψ_K y → ρ_out y = y := by
    intro y hge
    dsimp only [ρ_out, csus_rhoOutFn]
    change (if 1 / 2 ≤ Ψ_K y then y else _) = y
    simp only [hge, ↓reduceIte]

  have hId_ρ : ∀ y ∈ M_K, ρ_out y = y := fun y hy => hId_ρ_ge y hy.2

  
  have hMasterRay : ∀ y ∈ W_core \ F_core, Ψ_K y ≤ 1 / 2 →
      (r_b ≤ plTorusDist (Φ_col y) → plTorusDist (Φ_col y) ≤ r_c →
        0 < csus_f2 K₀ V_S₀ y ∧
        ρ_out y = π₀ y + (1 / (2 * csus_f2 K₀ V_S₀ y)) • (y - π₀ y)) ∧
      ((plTorusDist (Φ_col y) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col y)) →
        let f₂ := csus_f2 K₀ V_S₀ y
        let th_p := csus_theta Φ_col r₁' r₂' δ_col (π₀ y)
        let dth := csus_theta Φ_col r₁' r₂' δ_col y - th_p
        let g₁ := |(Φ_col y) 1 - c| / (2 * η₀)
        let sc := min (1 / (2 * f₂))
          (max ((th_p - 1 / 4) / ((1 / 2) * f₂ - dth)) ((1 / 2 + th_p) / (g₁ - dth)))
        0 < f₂ ∧ 0 < (1 / 2) * f₂ - dth ∧ 0 < g₁ - dth ∧
        ρ_out y = π₀ y + sc • (y - π₀ y)) ∧
      ∃ (q : R3) (s_T t_star : ℝ),
        let p := π₀ y
        let f₂ := csus_f2 K₀ V_S₀ y
        let z : ℝ → R3 := fun t => (1 - t) • p + t • q
        0 < f₂ ∧ f₂ ≤ 1 / 2 ∧
        0 < t_star ∧ t_star ≤ 1 / 2 ∧
        (s_T = 1 ∨ s_T = -1) ∧
        z f₂ = y ∧
        ρ_out y = z t_star ∧
        z t_star ∈ W_core ∧
        Ψ_K (z t_star) = 1 / 2 ∧
        Φ_bic (z t_star) = s_T * (1 / 2) ∧
        π₀ (z t_star) = p ∧
        Φ_bic y = s_T * Ψ_K y ∧
        plTorusDist (Φ_col y) =
          (1 - f₂) * plTorusDist (Φ_col p) + f₂ * plTorusDist (Φ_col q) ∧
        plTorusDist (Φ_col (z t_star)) =
          (1 - t_star) * plTorusDist (Φ_col p) + t_star * plTorusDist (Φ_col q) ∧
        ((plTorusDist (Φ_col p) ≤ r₁' ∧ plTorusDist (Φ_col q) ≤ r₁') ∨
         (r₁' ≤ plTorusDist (Φ_col p) ∧ r₁' ≤ plTorusDist (Φ_col q))) ∧
        ((plTorusDist (Φ_col p) ≤ r₂' ∧ plTorusDist (Φ_col q) ≤ r₂') ∨
         (r₂' ≤ plTorusDist (Φ_col p) ∧ r₂' ≤ plTorusDist (Φ_col q))) ∧
        (Ψ_K y = 1 / 2 →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, f₂ < t → z t ∈ W_core ∧ 1 / 2 < Ψ_K (z t)) := by
    intro y hyDiff hΨ_le
    have hyW : y ∈ W_core := hyDiff.1
    let f₂ : ℝ := csus_f2 K₀ V_S₀ y
    have hf2_le_Ψ : f₂ ≤ Ψ_K y := (hBounds_Ψ y hyW).2.1
    have hf2_le_half : f₂ ≤ 1 / 2 := le_trans hf2_le_Ψ hΨ_le
    obtain ⟨q, s_T, hf2_pos, hs_T, hp_F, hq_W, hyp_vec, hz_props, hLip_pq,
      hpi0_zt, hr1'_pq, hr2'_pq, hColRay, hMidRay⟩ := hJoinRay y hyDiff (by linarith)
    let p : R3 := π₀ y
    let z : ℝ → R3 := fun t => (1 - t) • p + t • q
    have hf2_Icc : f₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hf2_pos, by linarith⟩
    have hzf2_eq : z f₂ = y := by
      dsimp only [z]
      have h1 : (1 - f₂) • p + f₂ • q = p + f₂ • (q - p) := by module
      rw [h1, ← hyp_vec, add_sub_cancel]
    have hScaleZ : ∀ s : ℝ, p + s • (y - p) = z (s * f₂) := by
      intro s
      rw [hyp_vec]
      dsimp only [z]
      module
    have hf2_ne : f₂ ≠ 0 := ne_of_gt hf2_pos

    
    have hRegA : r_b ≤ plTorusDist (Φ_col y) → plTorusDist (Φ_col y) ≤ r_c →
        ρ_out y = p + (1 / (2 * f₂)) • (y - p) ∧
        ρ_out y = z (1 / 2) ∧
        Ψ_K (z (1 / 2)) = 1 / 2 ∧
        (Ψ_K y = 1 / 2 → ∀ t ∈ Set.Icc (0 : ℝ) 1, f₂ < t → z t ∈ W_core ∧ 1 / 2 < Ψ_K (z t)) := by
      intro hge_b hle_c
      have hz_psi : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ_K (z t) = t := by
        intro t ht
        obtain ⟨hzW, hzf2, _, _, _⟩ := hz_props t ht
        obtain ⟨hb_t, hc_t⟩ := hMidRay ⟨hge_b, hle_c⟩ t ht
        rw [hPsi_mid (z t) hzW hb_t hc_t, hzf2]
      have hth_p1 : csus_theta Φ_col r₁' r₂' δ_col p = 1 := by
        obtain ⟨hb_0, hc_0⟩ := hMidRay ⟨hge_b, hle_c⟩ 0 ⟨le_rfl, zero_le_one⟩
        dsimp only at hb_0 hc_0
        rw [sub_zero, one_smul, zero_smul, add_zero] at hb_0 hc_0
        exact hTheta_mid p hb_0 hc_0
      have hth_y1 : csus_theta Φ_col r₁' r₂' δ_col y = 1 := hTheta_mid y hge_b hle_c
      have hΨy_eq : Ψ_K y = f₂ := hPsi_mid y hyW hge_b hle_c
      have hρ_formula : ρ_out y = p + (1 / (2 * f₂)) • (y - p) := by
        by_cases hge_half : 1 / 2 ≤ Ψ_K y
        · have hf2_half : f₂ = 1 / 2 := by linarith
          rw [hId_ρ_ge y hge_half, hf2_half]
          norm_num
        · dsimp only [ρ_out, csus_rhoOutFn]
          change (if 1 / 2 ≤ Ψ_K y then y else _) = _
          simp only [hge_half, ↓reduceIte]
          split_ifs with hcz
          · change p + (min (1 / (2 * f₂))
              (max ((csus_theta Φ_col r₁' r₂' δ_col p - 1 / 4) /
                    ((1 / 2) * f₂ - (csus_theta Φ_col r₁' r₂' δ_col y -
                      csus_theta Φ_col r₁' r₂' δ_col p)))
                   ((1 / 2 + csus_theta Φ_col r₁' r₂' δ_col p) /
                    (|(Φ_col y) 1 - c| / (2 * η₀) -
                      (csus_theta Φ_col r₁' r₂' δ_col y -
                        csus_theta Φ_col r₁' r₂' δ_col p))))) • (y - p) = _
            rw [hth_p1, hth_y1, sub_self, sub_zero]
            have hle_t1 : 1 / (2 * f₂) ≤ (1 - 1 / 4) / ((1 / 2) * f₂) := by
              have h1 : (1 - (1 / 4 : ℝ)) / ((1 / 2) * f₂) = 3 * (1 / (2 * f₂)) := by
                field_simp [hf2_ne]; ring
              rw [h1]
              have hpos_inv : 0 < 1 / (2 * f₂) := div_pos one_pos (by linarith)
              linarith
            rw [min_eq_left (le_trans hle_t1 (le_max_left _ _))]
          · rfl
      have hscale_half : (1 / (2 * f₂)) * f₂ = 1 / 2 := by field_simp [hf2_ne]
      have hρ_z : ρ_out y = z (1 / 2) := by rw [hρ_formula, hScaleZ, hscale_half]
      refine ⟨hρ_formula, hρ_z, hz_psi (1 / 2) ⟨by norm_num, by norm_num⟩, ?_⟩
      intro hΨ_half t ht hlt
      have hf2_half : f₂ = 1 / 2 := by linarith
      exact ⟨(hz_props t ht).1, by rw [hz_psi t ht]; linarith⟩

    
    have hRegB : (plTorusDist (Φ_col y) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col y)) →
        let th_p := csus_theta Φ_col r₁' r₂' δ_col p
        let dth := csus_theta Φ_col r₁' r₂' δ_col y - th_p
        let g₁ := |(Φ_col y) 1 - c| / (2 * η₀)
        let sc := min (1 / (2 * f₂))
          (max ((th_p - 1 / 4) / ((1 / 2) * f₂ - dth)) ((1 / 2 + th_p) / (g₁ - dth)))
        0 < (1 / 2) * f₂ - dth ∧
        0 < g₁ - dth ∧
        0 < sc * f₂ ∧ sc * f₂ ≤ 1 / 2 ∧
        ρ_out y = p + sc • (y - p) ∧
        ρ_out y = z (sc * f₂) ∧
        Ψ_K (z (sc * f₂)) = 1 / 2 ∧
        (Ψ_K y = 1 / 2 → ∀ t ∈ Set.Icc (0 : ℝ) 1, f₂ < t → z t ∈ W_core ∧ 1 / 2 < Ψ_K (z t)) := by
      intro hColY
      dsimp only
      obtain ⟨hq_gap, hz_col⟩ := hColRay hColY
      let th_p : ℝ := csus_theta Φ_col r₁' r₂' δ_col p
      let δ_th : ℝ := csus_theta Φ_col r₁' r₂' δ_col q - th_p
      let G_q : ℝ := |(Φ_col q) 1 - c| / (2 * η₀)
      have hth_p_bounds : 0 ≤ th_p ∧ th_p ≤ 1 := hTheta_bounds p
      have hδ_th_abs : |δ_th| ≤ 1 / 5 := hLip_pq
      have hδ_th_lo : -(1 / 5 : ℝ) ≤ δ_th := (abs_le.mp hδ_th_abs).1
      have hδ_th_hi : δ_th ≤ 1 / 5 := (abs_le.mp hδ_th_abs).2
      have h2η₀_pos : 0 < 2 * η₀ := by linarith
      have h2η₀_ne : 2 * η₀ ≠ 0 := ne_of_gt h2η₀_pos
      have hGq_ge2 : 2 ≤ G_q := by
        dsimp only [G_q]
        rw [le_div_iff₀ h2η₀_pos]
        linarith
      let α₁ : ℝ := 1 / 2 - δ_th
      let α₂ : ℝ := G_q - δ_th
      have hα₁_pos : 0 < α₁ := by dsimp [α₁]; linarith
      have hα₂_pos : 0 < α₂ := by dsimp [α₂]; linarith
      have hα₁_ne : α₁ ≠ 0 := ne_of_gt hα₁_pos
      have hα₂_ne : α₂ ≠ 0 := ne_of_gt hα₂_pos

      have hth_z_lin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          csus_theta Φ_col r₁' r₂' δ_col (z t) = th_p + t * δ_th := by
        intro t ht
        rw [(hz_props t ht).2.2.2.2]
        dsimp only [th_p, δ_th]
        ring
      have hg1_z_lin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |(Φ_col (z t)) 1 - c| / (2 * η₀) = t * G_q := by
        intro t ht
        rw [(hz_col t ht).2]
        dsimp only [G_q]
        exact mul_div_assoc _ _ _

      let dth : ℝ := csus_theta Φ_col r₁' r₂' δ_col y - th_p
      let g₁ : ℝ := |(Φ_col y) 1 - c| / (2 * η₀)
      have hdth_eq : dth = f₂ * δ_th := by
        dsimp only [dth]
        rw [← hzf2_eq, hth_z_lin f₂ hf2_Icc]
        ring
      have hg1_eq : g₁ = f₂ * G_q := by
        dsimp only [g₁]
        rw [← hzf2_eq, hg1_z_lin f₂ hf2_Icc]
      have hden1_eq : (1 / 2) * f₂ - dth = f₂ * α₁ := by
        rw [hdth_eq]; dsimp only [α₁]; ring
      have hden2_eq : g₁ - dth = f₂ * α₂ := by
        rw [hg1_eq, hdth_eq]; dsimp only [α₂]; ring
      have hden1_pos : 0 < (1 / 2) * f₂ - dth := by
        rw [hden1_eq]; exact mul_pos hf2_pos hα₁_pos
      have hden2_pos : 0 < g₁ - dth := by
        rw [hden2_eq]; exact mul_pos hf2_pos hα₂_pos

      
      let A₁ : ℝ → ℝ := fun t => 3 / 4 - th_p + α₁ * t
      let A₂ : ℝ → ℝ := fun t => -th_p + α₂ * t
      let M_fn : ℝ → ℝ := fun t => max (min (A₁ t) (A₂ t)) t
      have hPsi_z_M : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ_K (z t) = min 1 (M_fn t) := by
        intro t ht
        have hcz_t : csus_inCollarZone Φ_col r₁' r₂' δ_col (z t) := (hz_col t ht).1
        have hf2_t : csus_f2 K₀ V_S₀ (z t) = t := (hz_props t ht).2.1
        dsimp only [Ψ_K, csus_psiFn]
        rw [if_pos hcz_t, hf2_t, hg1_z_lin t ht, hth_z_lin t ht]
        have hmin_shift : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * t) (t * G_q) - (th_p + t * δ_th) =
            min (A₁ t) (A₂ t) := by
          rw [sub_eq_add_neg, min_add, show (3 / 4 : ℝ) + (1 / 2 : ℝ) * t + -(th_p + t * δ_th) =
              A₁ t by dsimp [A₁, α₁]; ring,
            show t * G_q + -(th_p + t * δ_th) = A₂ t by dsimp [A₂, α₂]; ring]
        rw [hmin_shift]
      have hStrict_M : StrictMono M_fn := by
        intro a b hab
        have h1 : A₁ a < A₁ b := by dsimp [A₁]; nlinarith
        have h2 : A₂ a < A₂ b := by dsimp [A₂]; nlinarith
        have hmin : min (A₁ a) (A₂ a) < min (A₁ b) (A₂ b) :=
          lt_min (lt_of_le_of_lt (min_le_left _ _) h1) (lt_of_le_of_lt (min_le_right _ _) h2)
        exact max_lt_max hmin hab

      
      let t₁_r : ℝ := (th_p - 1 / 4) / α₁
      let t₂_r : ℝ := (1 / 2 + th_p) / α₂
      let sc : ℝ := min (1 / (2 * f₂))
        (max ((th_p - 1 / 4) / ((1 / 2) * f₂ - dth)) ((1 / 2 + th_p) / (g₁ - dth)))
      have ht2_pos : 0 < t₂_r := div_pos (by linarith [hth_p_bounds.1]) hα₂_pos
      have hterm0 : (1 / (2 * f₂)) * f₂ = 1 / 2 := by field_simp [hf2_ne]
      have hterm1 : ((th_p - 1 / 4) / ((1 / 2) * f₂ - dth)) * f₂ = t₁_r := by
        rw [hden1_eq]; dsimp only [t₁_r]; field_simp [hf2_ne, hα₁_ne]
      have hterm2 : ((1 / 2 + th_p) / (g₁ - dth)) * f₂ = t₂_r := by
        rw [hden2_eq]; dsimp only [t₂_r]; field_simp [hf2_ne, hα₂_ne]
      have ht_star_eq : sc * f₂ = min (1 / 2) (max t₁_r t₂_r) := by
        dsimp only [sc]
        rw [min_mul_of_nonneg _ _ (le_of_lt hf2_pos),
          max_mul_of_nonneg _ _ (le_of_lt hf2_pos), hterm0, hterm1, hterm2]
      have ht_star_pos : 0 < sc * f₂ := by
        rw [ht_star_eq]
        exact lt_min (by norm_num) (lt_of_lt_of_le ht2_pos (le_max_right _ _))
      have ht_star_le : sc * f₂ ≤ 1 / 2 := by
        rw [ht_star_eq]; exact min_le_left _ _
      have ht_star_Icc : sc * f₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt ht_star_pos, by linarith⟩

      have hA1_diff : ∀ t : ℝ, A₁ t - 1 / 2 = α₁ * (t - t₁_r) := by
        intro t
        have hmul : α₁ * t₁_r = th_p - 1 / 4 := mul_div_cancel₀ _ hα₁_ne
        dsimp only [A₁]
        linarith
      have hA2_diff : ∀ t : ℝ, A₂ t - 1 / 2 = α₂ * (t - t₂_r) := by
        intro t
        have hmul : α₂ * t₂_r = 1 / 2 + th_p := mul_div_cancel₀ _ hα₂_ne
        dsimp only [A₂]
        linarith
      have hM_root : M_fn (sc * f₂) = 1 / 2 := by
        let ts := sc * f₂
        change M_fn ts = 1 / 2
        rcases le_or_gt (max t₁_r t₂_r) (1 / 2) with hmax_le | hmax_gt
        · have hts_eq : ts = max t₁_r t₂_r := by
            dsimp only [ts]; rw [ht_star_eq, min_eq_right hmax_le]
          have h1_le : t₁_r ≤ ts := hts_eq ▸ le_max_left _ _
          have h2_le : t₂_r ≤ ts := hts_eq ▸ le_max_right _ _
          have hA1_ge : 1 / 2 ≤ A₁ ts := by nlinarith [hA1_diff ts]
          have hA2_ge : 1 / 2 ≤ A₂ ts := by nlinarith [hA2_diff ts]
          have hmin_eq : min (A₁ ts) (A₂ ts) = 1 / 2 := by
            refine le_antisymm ?_ (le_min hA1_ge hA2_ge)
            rcases max_choice t₁_r t₂_r with hm1 | hm2
            · have hts1 : ts = t₁_r := hts_eq.trans hm1
              have hA1_eq : A₁ ts = 1 / 2 := by
                rw [hts1]
                have hd := hA1_diff t₁_r
                rw [sub_self, mul_zero] at hd
                exact sub_eq_zero.mp hd
              exact le_trans (min_le_left _ _) (le_of_eq hA1_eq)
            · have hts2 : ts = t₂_r := hts_eq.trans hm2
              have hA2_eq : A₂ ts = 1 / 2 := by
                rw [hts2]
                have hd := hA2_diff t₂_r
                rw [sub_self, mul_zero] at hd
                exact sub_eq_zero.mp hd
              exact le_trans (min_le_right _ _) (le_of_eq hA2_eq)
          dsimp only [M_fn]
          rw [hmin_eq, max_eq_left ht_star_le]
        · have hts_eq : ts = 1 / 2 := by
            dsimp only [ts]; rw [ht_star_eq, min_eq_left (le_of_lt hmax_gt)]
          have hmin_lt : min (A₁ ts) (A₂ ts) ≤ 1 / 2 := by
            rcases lt_max_iff.mp hmax_gt with hlt1 | hlt2
            · have hA1_lt : A₁ ts < 1 / 2 := by
                have hneg : ts - t₁_r < 0 := by linarith
                nlinarith [hA1_diff ts]
              exact le_trans (min_le_left _ _) (le_of_lt hA1_lt)
            · have hA2_lt : A₂ ts < 1 / 2 := by
                have hneg : ts - t₂_r < 0 := by linarith
                nlinarith [hA2_diff ts]
              exact le_trans (min_le_right _ _) (le_of_lt hA2_lt)
          dsimp only [M_fn]
          rw [hts_eq] at hmin_lt ⊢
          exact max_eq_right hmin_lt

      have hPsi_root : Ψ_K (z (sc * f₂)) = 1 / 2 := by
        rw [hPsi_z_M (sc * f₂) ht_star_Icc, hM_root]
        norm_num
      have hcz_y : csus_inCollarZone Φ_col r₁' r₂' δ_col y := by
        rw [← hzf2_eq]; exact (hz_col f₂ hf2_Icc).1
      have hρ_formula : ρ_out y = p + sc • (y - p) := by
        by_cases hge_half : 1 / 2 ≤ Ψ_K y
        · have hΨ_half : Ψ_K y = 1 / 2 := le_antisymm hΨ_le hge_half
          have hmin_f2 : min 1 (M_fn f₂) = 1 / 2 := by
            rw [← hPsi_z_M f₂ hf2_Icc, hzf2_eq, hΨ_half]
          have hMf2 : M_fn f₂ = 1 / 2 := by
            rcases min_choice 1 (M_fn f₂) with h1 | h2
            · linarith
            · linarith
          have hts_eq_f2 : sc * f₂ = f₂ := hStrict_M.injective (hM_root.trans hMf2.symm)
          have hsc_one : sc = 1 := mul_right_cancel₀ hf2_ne (hts_eq_f2.trans (one_mul f₂).symm)
          rw [hId_ρ_ge y hge_half, hsc_one, one_smul, add_sub_cancel]
        · dsimp only [ρ_out, csus_rhoOutFn]
          change (if 1 / 2 ≤ Ψ_K y then y else _) = _
          simp only [hge_half, ↓reduceIte, hcz_y]
          rfl
      have hρ_z : ρ_out y = z (sc * f₂) := by rw [hρ_formula, hScaleZ]
      refine ⟨hden1_pos, hden2_pos, ht_star_pos, ht_star_le, hρ_formula, hρ_z, hPsi_root, ?_⟩
      intro hΨ_half t ht hlt
      have hmin_f2 : min 1 (M_fn f₂) = 1 / 2 := by
        rw [← hPsi_z_M f₂ hf2_Icc, hzf2_eq, hΨ_half]
      have hMf2 : M_fn f₂ = 1 / 2 := by
        rcases min_choice 1 (M_fn f₂) with h1 | h2
        · linarith
        · linarith
      have hMt_gt : 1 / 2 < M_fn t := by rw [← hMf2]; exact hStrict_M hlt
      refine ⟨(hz_props t ht).1, ?_⟩
      rw [hPsi_z_M t ht]
      exact lt_min (by norm_num) hMt_gt

    refine ⟨fun hgb hlc => ⟨hf2_pos, (hRegA hgb hlc).1⟩,
      fun hcol => ⟨hf2_pos, (hRegB hcol).1, (hRegB hcol).2.1, (hRegB hcol).2.2.2.2.1⟩, ?_⟩

    
    have hExTstar : ∃ t_star : ℝ,
        0 < t_star ∧ t_star ≤ 1 / 2 ∧
        ρ_out y = z t_star ∧
        Ψ_K (z t_star) = 1 / 2 ∧
        (Ψ_K y = 1 / 2 → ∀ t ∈ Set.Icc (0 : ℝ) 1, f₂ < t → z t ∈ W_core ∧ 1 / 2 < Ψ_K (z t)) := by
      rcases le_total (plTorusDist (Φ_col y)) r_b with hle_b | hge_b
      · obtain ⟨_, _, ht_pos, ht_le, _, hρ_z, hψ_z, hd_z⟩ := hRegB (Or.inl hle_b)
        exact ⟨_, ht_pos, ht_le, hρ_z, hψ_z, hd_z⟩
      · rcases le_total r_c (plTorusDist (Φ_col y)) with hge_c | hle_c
        · obtain ⟨_, _, ht_pos, ht_le, _, hρ_z, hψ_z, hd_z⟩ := hRegB (Or.inr hge_c)
          exact ⟨_, ht_pos, ht_le, hρ_z, hψ_z, hd_z⟩
        · obtain ⟨_, hρ_z, hψ_z, hd_z⟩ := hRegA hge_b hle_c
          exact ⟨1 / 2, by norm_num, le_rfl, hρ_z, hψ_z, hd_z⟩
    obtain ⟨t_star, ht_pos, ht_le, hρ_z, hψ_z, hd_z⟩ := hExTstar
    have ht_Icc : t_star ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht_pos, by linarith⟩
    have ht_Ico : t_star ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt ht_pos, by linarith⟩
    obtain ⟨hzt_W, _, hzt_bic, hzt_r, _⟩ := hz_props t_star ht_Icc
    obtain ⟨_, _, hy_bic_raw, hy_r_raw, _⟩ := hz_props f₂ hf2_Icc
    change Φ_bic (z t_star) = s_T * Ψ_K (z t_star) at hzt_bic
    change Φ_bic (z f₂) = s_T * Ψ_K (z f₂) at hy_bic_raw
    change plTorusDist (Φ_col (z f₂)) = _ at hy_r_raw
    rw [hzf2_eq] at hy_bic_raw hy_r_raw
    rw [hψ_z] at hzt_bic
    exact ⟨q, s_T, t_star, hf2_pos, hf2_le_half, ht_pos, ht_le, hs_T, hzf2_eq,
      hρ_z, hzt_W, hψ_z, hzt_bic, hpi0_zt t_star ht_Ico, hy_bic_raw,
      hy_r_raw, hzt_r, hr1'_pq, hr2'_pq, hd_z⟩

  
  have hMaps_ρ : Set.MapsTo ρ_out (W_core \ F_core) M_K := by
    intro y hyDiff
    rcases le_total (1 / 2) (Ψ_K y) with hge | hle
    · rw [hId_ρ_ge y hge]
      exact ⟨hyDiff.1, hge⟩
    · obtain ⟨_, _, ⟨q, s_T, t_star, _, _, _, _, _, _, hρ_z, hzt_W, hψ_z, _⟩⟩ :=
        hMasterRay y hyDiff hle
      rw [hρ_z]
      exact ⟨hzt_W, le_of_eq hψ_z.symm⟩

  have hRay_pos : ∀ y ∈ W_core, Ψ_K y ≤ 1 / 2 → 0 < Φ_bic y →
      Ψ_K (ρ_out y) = 1 / 2 ∧ Φ_bic (ρ_out y) = 1 / 2 ∧ π₀ (ρ_out y) = π₀ y := by
    intro y hyW hΨ_le hΦ_pos
    have hAbs : |Φ_bic y| = Ψ_K y := hAbs_Φbic y hyW (by linarith)
    have hΨ_pos : 0 < Ψ_K y := by rw [← hAbs]; exact abs_pos.mpr (ne_of_gt hΦ_pos)
    have hyNotF : y ∉ F_core := fun hyF => ne_of_gt hΨ_pos ((hZero_Ψ y hyW).mpr hyF)
    obtain ⟨_, _, ⟨q, s_T, t_star, _, _, _, _, hs_T, _, hρ_z, _, hψ_z, hbic_z, hpi_z, hy_bic, _⟩⟩ :=
      hMasterRay y ⟨hyW, hyNotF⟩ hΨ_le
    have hs_one : s_T = 1 := by
      rcases hs_T with rfl | rfl
      · rfl
      · exfalso; linarith
    rw [hρ_z]
    rw [hs_one, one_mul] at hbic_z
    exact ⟨hψ_z, hbic_z, hpi_z⟩

  have hRay_neg : ∀ y ∈ W_core, Ψ_K y ≤ 1 / 2 → Φ_bic y < 0 →
      Ψ_K (ρ_out y) = 1 / 2 ∧ Φ_bic (ρ_out y) = -(1 / 2) ∧ π₀ (ρ_out y) = π₀ y := by
    intro y hyW hΨ_le hΦ_neg
    have hAbs : |Φ_bic y| = Ψ_K y := hAbs_Φbic y hyW (by linarith)
    have hΨ_pos : 0 < Ψ_K y := by rw [← hAbs]; exact abs_pos.mpr (ne_of_lt hΦ_neg)
    have hyNotF : y ∉ F_core := fun hyF => ne_of_gt hΨ_pos ((hZero_Ψ y hyW).mpr hyF)
    obtain ⟨_, _, ⟨q, s_T, t_star, _, _, _, _, hs_T, _, hρ_z, _, hψ_z, hbic_z, hpi_z, hy_bic, _⟩⟩ :=
      hMasterRay y ⟨hyW, hyNotF⟩ hΨ_le
    have hs_neg1 : s_T = -1 := by
      rcases hs_T with rfl | rfl
      · exfalso; linarith
      · rfl
    rw [hρ_z]
    rw [hs_neg1, neg_one_mul] at hbic_z
    exact ⟨hψ_z, hbic_z, hpi_z⟩

  have hRay_win : ∀ y ∈ W_core,
      r₁' < plTorusDist (Φ_col y) → plTorusDist (Φ_col y) < r₂' →
      0 < Ψ_K y → Ψ_K y ≤ 1 / 2 →
      r₁' < plTorusDist (Φ_col (ρ_out y)) ∧ plTorusDist (Φ_col (ρ_out y)) < r₂' := by
    intro y hyW hr1'_lt hr2'_gt hΨ_pos hΨ_le
    have hyNotF : y ∉ F_core := fun hyF => ne_of_gt hΨ_pos ((hZero_Ψ y hyW).mpr hyF)
    obtain ⟨_, _, ⟨q, s_T, t_star, hf2_pos, hf2_le, ht_pos, ht_le, _, _, hρ_z, _, _, _, _, _,
      hy_r, hzt_r, hr1'_pq, hr2'_pq, _⟩⟩ := hMasterRay y ⟨hyW, hyNotF⟩ hΨ_le
    rw [hρ_z, hzt_r]
    have h1mf2_pos : 0 < 1 - csus_f2 K₀ V_S₀ y := by linarith
    have h1mt_pos : 0 < 1 - t_star := by linarith
    refine ⟨?_, ?_⟩
    · rcases hr1'_pq with ⟨hp_le, hq_le⟩ | ⟨hp_ge, hq_ge⟩
      · exfalso; nlinarith
      · rcases lt_or_eq_of_le hp_ge with hp_gt | hp_eq
        · nlinarith
        · have hq_gt : r₁' < plTorusDist (Φ_col q) := by
            rcases lt_or_eq_of_le hq_ge with hgt | heq
            · exact hgt
            · exfalso; rw [← hp_eq, ← heq] at hy_r; linarith
          nlinarith
    · rcases hr2'_pq with ⟨hp_le, hq_le⟩ | ⟨hp_ge, hq_ge⟩
      · rcases lt_or_eq_of_le hp_le with hp_lt | hp_eq
        · nlinarith
        · have hq_lt : plTorusDist (Φ_col q) < r₂' := by
            rcases lt_or_eq_of_le hq_le with hlt | heq
            · exact hlt
            · exfalso; rw [hp_eq, heq] at hy_r; linarith
          nlinarith
      · exfalso; nlinarith

  have hClosure_MK : ∀ y ∈ W_core, Ψ_K y = 1 / 2 →
      y ∈ closure {z_pt : R3 | z_pt ∈ W_core ∧ 1 / 2 < Ψ_K z_pt} := by
    intro y hyW hΨ_half
    have hΨ_pos : 0 < Ψ_K y := by linarith
    have hyNotF : y ∉ F_core := fun hyF => ne_of_gt hΨ_pos ((hZero_Ψ y hyW).mpr hyF)
    obtain ⟨_, _, ⟨q, s_T, t_star, hf2_pos, hf2_le, _, _, _, hzf2_eq, _, _, _, _, _, _, _, _, _, _, hd_z⟩⟩ :=
      hMasterRay y ⟨hyW, hyNotF⟩ (le_of_eq hΨ_half)
    let p : R3 := π₀ y
    let f₂ : ℝ := csus_f2 K₀ V_S₀ y
    let z : ℝ → R3 := fun t => (1 - t) • p + t • q
    rw [Metric.mem_closure_iff]
    intro ε hε
    let D_pq : ℝ := ‖q - p‖ + 1
    have hnorm_nn : 0 ≤ ‖q - p‖ := norm_nonneg _
    have h2D_pos : 0 < 2 * D_pq := by dsimp [D_pq]; linarith
    let δ_step : ℝ := min (1 - f₂) (ε / (2 * D_pq))
    have hδ_pos : 0 < δ_step := lt_min (by linarith) (div_pos hε h2D_pos)
    have hδ_le1 : δ_step ≤ 1 - f₂ := min_le_left _ _
    have hδ_le2 : δ_step ≤ ε / (2 * D_pq) := min_le_right _ _
    let t_pert : ℝ := f₂ + δ_step
    have ht_Icc : t_pert ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp [t_pert]; linarith, by dsimp [t_pert]; linarith⟩
    have hf2_lt_t : f₂ < t_pert := by dsimp [t_pert]; linarith
    obtain ⟨hzt_W, hzt_gt⟩ := hd_z hΨ_half t_pert ht_Icc hf2_lt_t
    refine ⟨z t_pert, ⟨hzt_W, hzt_gt⟩, ?_⟩
    rw [dist_eq_norm, ← hzf2_eq]
    have hdiff : z f₂ - z t_pert = (-δ_step) • (q - p) := by
      dsimp only [z, t_pert]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
    have hmul_le : δ_step * (2 * D_pq) ≤ ε := (le_div_iff₀ h2D_pos).mp hδ_le2
    dsimp only [D_pq] at hmul_le
    nlinarith

  
  
  
  have hPasteRelClosed : ∀ {S₁ S₂ U : Set R3} {f : R3 → R3},
      IsClosed S₁ → IsClosed S₂ →
      ContinuousOn f (S₁ ∩ U) → ContinuousOn f (S₂ ∩ U) →
      ContinuousOn f ((S₁ ∪ S₂) ∩ U) := by
    intro S₁ S₂ U f hCl₁ hCl₂ hC₁ hC₂
    let X : Set R3 := (S₁ ∪ S₂) ∩ U
    rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
    let T₁ : Set ↥X := Subtype.val ⁻¹' S₁
    let T₂ : Set ↥X := Subtype.val ⁻¹' S₂
    have hT_union : T₁ ∪ T₂ = Set.univ := by
      ext x
      exact ⟨fun _ => trivial, fun _ => x.2.1⟩
    have hClT₁ : IsClosed T₁ := hCl₁.preimage continuous_subtype_val
    have hClT₂ : IsClosed T₂ := hCl₂.preimage continuous_subtype_val
    have hCT₁ : ContinuousOn (X.domRestrict f) T₁ :=
      hC₁.comp continuous_subtype_val.continuousOn (fun x hx => ⟨hx, x.2.2⟩)
    have hCT₂ : ContinuousOn (X.domRestrict f) T₂ :=
      hC₂.comp continuous_subtype_val.continuousOn (fun x hx => ⟨hx, x.2.2⟩)
    rw [← hT_union]
    exact hCT₁.union_of_isClosed hCT₂ hClT₁ hClT₂

  have hContMax : ∀ {f g : R3 → ℝ} {S : Set R3},
      ContinuousOn f S → ContinuousOn g S → ContinuousOn (fun y => max (f y) (g y)) S :=
    fun hf hg => continuous_max.comp_continuousOn (hf.prodMk hg)
  have hContMin : ∀ {f g : R3 → ℝ} {S : Set R3},
      ContinuousOn f S → ContinuousOn g S → ContinuousOn (fun y => min (f y) (g y)) S :=
    fun hf hg => continuous_min.comp_continuousOn (hf.prodMk hg)

  have hCl_W : IsClosed W_core := hComp_Wcore.isClosed
  have hCont_Φcol_W : ContinuousOn Φ_col W_core := hCont_Φcol.mono (fun _ hy => hy.1)
  have hCont_r : ContinuousOn (fun y => plTorusDist (Φ_col y)) W_core :=
    hCont_dist.comp_continuousOn hCont_Φcol_W
  have hCont_θ : ContinuousOn (csus_theta Φ_col r₁' r₂' δ_col) W_core := by
    let thetaU : R3 → ℝ := fun u =>
      min 1 (min (max 0 ((plTorusDist u - r_a) / (r_b - r_a)))
                 (max 0 ((r_d - plTorusDist u) / (r_d - r_c))))
    have hCont_thetaU : Continuous thetaU :=
      continuous_const.min
        ((continuous_const.max ((hCont_dist.sub continuous_const).div_const _)).min
         (continuous_const.max ((continuous_const.sub hCont_dist).div_const _)))
    exact hCont_thetaU.comp_continuousOn hCont_Φcol_W

  have hCl_MK : IsClosed M_K := by
    change IsClosed (W_core ∩ Ψ_K ⁻¹' Set.Ici (1 / 2))
    exact hCont_Ψ.preimage_isClosed_of_isClosed hCl_W isClosed_Ici
  have hCl_D : IsClosed D_half := by
    change IsClosed (W_core ∩ Ψ_K ⁻¹' Set.Iic (1 / 2))
    exact hCont_Ψ.preimage_isClosed_of_isClosed hCl_W isClosed_Iic

  let Z_mid : Set R3 :=
    {y : R3 | y ∈ D_half ∧ r_b ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_c}
  let Z_col : Set R3 :=
    {y : R3 | y ∈ D_half ∧ (plTorusDist (Φ_col y) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col y))}
  have hCl_Zmid : IsClosed Z_mid := by
    change IsClosed (D_half ∩ (fun y => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r_b r_c)
    exact (hCont_r.mono (fun _ hy => hy.1)).preimage_isClosed_of_isClosed hCl_D isClosed_Icc
  have hCl_Zcol : IsClosed Z_col := by
    change IsClosed (D_half ∩ (fun y => plTorusDist (Φ_col y)) ⁻¹' (Set.Iic r_b ∪ Set.Ici r_c))
    exact (hCont_r.mono (fun _ hy => hy.1)).preimage_isClosed_of_isClosed hCl_D
      (isClosed_Iic.union isClosed_Ici)

  have hW_diff_eq : W_core \ F_core = ((M_K ∪ Z_mid) ∪ Z_col) ∩ F_coreᶜ := by
    ext y
    constructor
    · rintro ⟨hyW, hyNotF⟩
      refine ⟨?_, hyNotF⟩
      rcases le_total (1 / 2) (Ψ_K y) with hge | hle
      · exact Or.inl (Or.inl ⟨hyW, hge⟩)
      · have hyD : y ∈ D_half := ⟨hyW, hle⟩
        rcases le_total (plTorusDist (Φ_col y)) r_b with hle_b | hge_b
        · exact Or.inr ⟨hyD, Or.inl hle_b⟩
        · rcases le_total r_c (plTorusDist (Φ_col y)) with hge_c | hle_c
          · exact Or.inr ⟨hyD, Or.inr hge_c⟩
          · exact Or.inl (Or.inr ⟨hyD, hge_b, hle_c⟩)
    · rintro ⟨((hM | hMid) | hCol), hyNotF⟩
      · exact ⟨hM.1, hyNotF⟩
      · exact ⟨hMid.1.1, hyNotF⟩
      · exact ⟨hCol.1.1, hyNotF⟩

  have hCont_ρ : ContinuousOn ρ_out (W_core \ F_core) := by
    have hB1 : ContinuousOn ρ_out (M_K ∩ F_coreᶜ) :=
      continuousOn_id.congr (fun y hy => hId_ρ y hy.1)
    have hB2 : ContinuousOn ρ_out (Z_mid ∩ F_coreᶜ) := by
      let S_mid : Set R3 := Z_mid ∩ F_coreᶜ
      have hSubD : S_mid ⊆ D_half := fun _ hy => hy.1.1
      have hSubW : S_mid ⊆ W_core := fun _ hy => hy.1.1.1
      have hDenNe : ∀ y ∈ S_mid, 2 * csus_f2 K₀ V_S₀ y ≠ 0 := by
        intro y hy
        have hf2_pos := ((hMasterRay y ⟨hy.1.1.1, hy.2⟩ hy.1.1.2).1 hy.1.2.1 hy.1.2.2).1
        linarith
      have hEqMid : Set.EqOn ρ_out
          (fun y => π₀ y + (1 / (2 * csus_f2 K₀ V_S₀ y)) • (y - π₀ y)) S_mid :=
        fun y hy => ((hMasterRay y ⟨hy.1.1.1, hy.2⟩ hy.1.1.2).1 hy.1.2.1 hy.1.2.2).2
      have hContExpr : ContinuousOn
          (fun y => π₀ y + (1 / (2 * csus_f2 K₀ V_S₀ y)) • (y - π₀ y)) S_mid :=
        (hCont_π₀.mono hSubD).add
          ((continuousOn_const.div (continuousOn_const.mul (hCont_f2.mono hSubW)) hDenNe).smul
            (continuousOn_id.sub (hCont_π₀.mono hSubD)))
      exact hContExpr.congr hEqMid
    have hB3 : ContinuousOn ρ_out (Z_col ∩ F_coreᶜ) := by
      let S_col : Set R3 := Z_col ∩ F_coreᶜ
      have hSubD : S_col ⊆ D_half := fun _ hy => hy.1.1
      have hSubW : S_col ⊆ W_core := fun _ hy => hy.1.1.1
      let th_p_fn : R3 → ℝ := fun y => csus_theta Φ_col r₁' r₂' δ_col (π₀ y)
      let dth_fn : R3 → ℝ := fun y => csus_theta Φ_col r₁' r₂' δ_col y - th_p_fn y
      let g₁_fn : R3 → ℝ := fun y => |(Φ_col y) 1 - c| / (2 * η₀)
      let sc_fn : R3 → ℝ := fun y =>
        min (1 / (2 * csus_f2 K₀ V_S₀ y))
          (max ((th_p_fn y - 1 / 4) / ((1 / 2) * csus_f2 K₀ V_S₀ y - dth_fn y))
               ((1 / 2 + th_p_fn y) / (g₁_fn y - dth_fn y)))
      have hCont_thp : ContinuousOn th_p_fn S_col :=
        (hCont_θ.comp hCont_π₀ (hMaps_π₀.mono_right hSub_F)).mono hSubD
      have hCont_dth : ContinuousOn dth_fn S_col :=
        (hCont_θ.mono hSubW).sub hCont_thp
      have hCont_g1 : ContinuousOn g₁_fn S_col :=
        (((((hCont_coord 1).comp_continuousOn hCont_Φcol_W).sub
          continuousOn_const).abs).div_const (2 * η₀)).mono hSubW
      have hCont_f2S : ContinuousOn (csus_f2 K₀ V_S₀) S_col := hCont_f2.mono hSubW
      have hDen0 : ∀ y ∈ S_col, 2 * csus_f2 K₀ V_S₀ y ≠ 0 := by
        intro y hy
        have hf2_pos := ((hMasterRay y ⟨hy.1.1.1, hy.2⟩ hy.1.1.2).2.1 hy.1.2).1
        linarith
      have hDen1 : ∀ y ∈ S_col, (1 / 2) * csus_f2 K₀ V_S₀ y - dth_fn y ≠ 0 := by
        intro y hy
        exact ne_of_gt ((hMasterRay y ⟨hy.1.1.1, hy.2⟩ hy.1.1.2).2.1 hy.1.2).2.1
      have hDen2 : ∀ y ∈ S_col, g₁_fn y - dth_fn y ≠ 0 := by
        intro y hy
        exact ne_of_gt ((hMasterRay y ⟨hy.1.1.1, hy.2⟩ hy.1.1.2).2.1 hy.1.2).2.2.1
      have hCont_sc : ContinuousOn sc_fn S_col :=
        hContMin
          (continuousOn_const.div (continuousOn_const.mul hCont_f2S) hDen0)
          (hContMax
            ((hCont_thp.sub continuousOn_const).div
              ((continuousOn_const.mul hCont_f2S).sub hCont_dth) hDen1)
            ((continuousOn_const.add hCont_thp).div
              (hCont_g1.sub hCont_dth) hDen2))
      have hEqCol : Set.EqOn ρ_out (fun y => π₀ y + sc_fn y • (y - π₀ y)) S_col :=
        fun y hy => ((hMasterRay y ⟨hy.1.1.1, hy.2⟩ hy.1.1.2).2.1 hy.1.2).2.2.2
      have hContExpr : ContinuousOn (fun y => π₀ y + sc_fn y • (y - π₀ y)) S_col :=
        (hCont_π₀.mono hSubD).add
          (hCont_sc.smul (continuousOn_id.sub (hCont_π₀.mono hSubD)))
      exact hContExpr.congr hEqCol
    rw [hW_diff_eq]
    exact hPasteRelClosed (hCl_MK.union hCl_Zmid) hCl_Zcol
      (hPasteRelClosed hCl_MK hCl_Zmid hB1 hB2) hB3

  
  
  
  have hComp_MK : IsCompact M_K :=
    hComp_Wcore.of_isClosed_subset hCl_MK (fun _ hy => hy.1)

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x
      simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ => isClosed_le (continuous_const.inner continuous_id) continuous_const

  have hConvexCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx z hz a b ha hb hab p hp
    have hpx : inner ℝ p.1 x ≤ p.2 := hx p hp
    have hpz : inner ℝ p.1 z ≤ p.2 := hz p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 z
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hpx ha) (mul_le_mul_of_nonneg_left hpz hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hClosedCellList : ∀ L : List PolyCell3,
      IsClosed {y : R3 | ∃ C ∈ L, y ∈ polyCellSet C} := by
    intro L
    induction L with
    | nil =>
      have hEq : {y : R3 | ∃ C ∈ ([] : List PolyCell3), y ∈ polyCellSet C} = ∅ := by
        ext y; simp
      rw [hEq]
      exact isClosed_empty
    | cons C rest ih =>
      have hEq : {y : R3 | ∃ C' ∈ C :: rest, y ∈ polyCellSet C'} =
          polyCellSet C ∪ {y : R3 | ∃ C' ∈ rest, y ∈ polyCellSet C'} := by
        ext y; simp [List.mem_cons]
      rw [hEq]
      exact (hClosedCell C).union ih

  let wOf : Fin cells_core.length → R3 := fun k =>
    Classical.choose (hAff_Ψ (cells_core[k.val]'k.isLt) (List.getElem_mem k.isLt))
  let dOf : Fin cells_core.length → ℝ := fun k =>
    Classical.choose (Classical.choose_spec
      (hAff_Ψ (cells_core[k.val]'k.isLt) (List.getElem_mem k.isLt)))
  have hAffOf : ∀ (k : Fin cells_core.length),
      ∀ y ∈ polyCellSet (cells_core[k.val]'k.isLt), Ψ_K y = inner ℝ (wOf k) y + dOf k :=
    fun k => Classical.choose_spec (Classical.choose_spec
      (hAff_Ψ (cells_core[k.val]'k.isLt) (List.getElem_mem k.isLt)))

  let sliceCell : Fin cells_core.length → PolyCell3 := fun k =>
    (cells_core[k.val]'k.isLt) ++ [(-wOf k, dOf k - 1 / 2)]

  have hMemSlice : ∀ (k : Fin cells_core.length) (y : R3),
      y ∈ polyCellSet (sliceCell k) ↔
        y ∈ polyCellSet (cells_core[k.val]'k.isLt) ∧ 1 / 2 ≤ inner ℝ (wOf k) y + dOf k := by
    intro k y
    dsimp only [sliceCell, polyCellSet, Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨fun p hp => h p (List.mem_append_left _ hp), ?_⟩
      have hlast := h (-wOf k, dOf k - 1 / 2) (by simp)
      dsimp only at hlast
      rw [inner_neg_left] at hlast
      linarith
    · rintro ⟨hcell, hge⟩ p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hcell p hp1
      · rcases List.mem_singleton.mp hp2 with rfl
        dsimp only
        rw [inner_neg_left]
        linarith

  have hSliceSub : ∀ (k : Fin cells_core.length),
      polyCellSet (sliceCell k) ⊆ polyCellSet (cells_core[k.val]'k.isLt) :=
    fun k y hy => ((hMemSlice k y).mp hy).1

  let ks : List (Fin cells_core.length) :=
    (List.finRange cells_core.length).filter
      (fun k => decide (interior (polyCellSet (sliceCell k))).Nonempty)
  let cells_MK : List PolyCell3 := ks.map sliceCell

  have hPart_MK : IsPolyCellPartition M_K cells_MK := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases List.mem_map.mp hC with ⟨k, hk, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp hk).2
    · intro i j hij
      have hi_ks : i.val < ks.length := by
        simpa only [cells_MK, List.length_map] using i.isLt
      have hj_ks : j.val < ks.length := by
        simpa only [cells_MK, List.length_map] using j.isLt
      have hNodup_ks : ks.Nodup := (List.nodup_finRange cells_core.length).filter _
      have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hne_k : ks[i.val]'hi_ks ≠ ks[j.val]'hj_ks := by
        intro heq
        exact hne_val ((hNodup_ks.getElem_inj_iff (hi := hi_ks) (hj := hj_ks)).mp heq)
      have hDisj0 := hPart_core.2.1 (ks[i.val]'hi_ks) (ks[j.val]'hj_ks) hne_k
      change Disjoint (interior (polyCellSet ((ks.map sliceCell)[i.val]'i.isLt)))
        (interior (polyCellSet ((ks.map sliceCell)[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      exact hDisj0.mono (interior_mono (hSliceSub _)) (interior_mono (hSliceSub _))
    · let U_MK : Set R3 := {y : R3 | ∃ C ∈ cells_MK, y ∈ polyCellSet C}
      change M_K = U_MK
      have hCl_UMK : IsClosed U_MK := hClosedCellList cells_MK
      have hUMK_sub_MK : U_MK ⊆ M_K := by
        rintro y ⟨C, hC, hyC⟩
        rcases List.mem_map.mp hC with ⟨k, _, rfl⟩
        obtain ⟨hy_cell, hy_ge⟩ := (hMemSlice k y).mp hyC
        have hyW : y ∈ W_core := by
          dsimp only [W_core]
          rw [hPart_core.2.2]
          exact ⟨cells_core[k.val]'k.isLt, List.getElem_mem k.isLt, hy_cell⟩
        have hΨ_eq : Ψ_K y = inner ℝ (wOf k) y + dOf k := hAffOf k y hy_cell
        exact ⟨hyW, by linarith⟩
      have hStrictSub : {z : R3 | z ∈ W_core ∧ 1 / 2 < Ψ_K z} ⊆ U_MK := by
        rintro z ⟨hzW, hz_gt⟩
        have hz_union : z ∈ {y : R3 | ∃ H ∈ cells_core, y ∈ polyCellSet H} := by
          dsimp only [W_core] at hzW
          rwa [← hPart_core.2.2]
        rcases hz_union with ⟨H, hH_mem, hzH⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hH_mem
        let k : Fin cells_core.length := ⟨idx, hidx⟩
        have hz_cell : z ∈ polyCellSet (cells_core[k.val]'k.isLt) := hzH
        have hz_aff : 1 / 2 < inner ℝ (wOf k) z + dOf k := by
          rw [← hAffOf k z hz_cell]; exact hz_gt
        let O_k : Set R3 := {y : R3 | 1 / 2 < inner ℝ (wOf k) y + dOf k}
        have hOpen_Ok : IsOpen O_k :=
          isOpen_lt continuous_const ((continuous_const.inner continuous_id).add continuous_const)
        have hInt_ne : (interior (polyCellSet (cells_core[k.val]'k.isLt))).Nonempty :=
          hPart_core.1 _ (List.getElem_mem k.isLt)
        have hRegCl : closure (interior (polyCellSet (cells_core[k.val]'k.isLt))) =
            polyCellSet (cells_core[k.val]'k.isLt) := by
          rw [(hConvexCell _).closure_interior_eq_closure_of_nonempty_interior hInt_ne,
            (hClosedCell _).closure_eq]
        have hz_cl : z ∈ closure (interior (polyCellSet (cells_core[k.val]'k.isLt))) := by
          rwa [hRegCl]
        obtain ⟨y₀, hy₀_Ok, hy₀_int⟩ := mem_closure_iff.mp hz_cl O_k hOpen_Ok hz_aff
        have hy₀_slice_int : y₀ ∈ interior (polyCellSet (sliceCell k)) := by
          refine interior_maximal ?_ (hOpen_Ok.inter isOpen_interior) ⟨hy₀_Ok, hy₀_int⟩
          rintro y ⟨hy_Ok, hy_int⟩
          exact (hMemSlice k y).mpr ⟨interior_subset hy_int, le_of_lt hy_Ok⟩
        have hk_ks : k ∈ ks := by
          dsimp only [ks]
          rw [List.mem_filter]
          exact ⟨List.mem_finRange k, decide_eq_true ⟨y₀, hy₀_slice_int⟩⟩
        exact ⟨sliceCell k, List.mem_map_of_mem hk_ks, (hMemSlice k z).mpr ⟨hz_cell, le_of_lt hz_aff⟩⟩
      refine Set.Subset.antisymm ?_ hUMK_sub_MK
      rintro y ⟨hyW, hy_ge⟩
      rcases lt_or_eq_of_le hy_ge with hy_gt | hy_eq
      · exact hStrictSub ⟨hyW, hy_gt⟩
      · have hy_cl := hClosure_MK y hyW hy_eq.symm
        have hcl_sub : closure {z : R3 | z ∈ W_core ∧ 1 / 2 < Ψ_K z} ⊆ U_MK := by
          rw [← hCl_UMK.closure_eq]
          exact closure_mono hStrictSub
        exact hcl_sub hy_cl

  exact ⟨cells_MK, hComp_MK, hPart_MK, hCont_π₀, hMaps_π₀, hId_π₀,
    hCont_ρ, hMaps_ρ, hId_ρ, hRay_pos, hRay_neg, hRay_win⟩


theorem csus_core_collar_blend_retractions_and_cells : ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ),
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      ContinuousOn Φ_col (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      IsCompact V_out →
      IsOpen O_sub →
      annSurfCarrier K ⊆ V_out \ O_sub →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      ∃ (cells_core cells_MK : List PolyCell3),
        csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
          K₀ V_S₀ sideOfSimp cells_core cells_MK :=
by
  intro V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
    cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp
    hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hCont_Φcol hMaps_Φcol hComp_V hOpen_Osub hSub_K hBase
  rcases id hBase with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     hK1_ne, hK1_nodup, hK1_det, hK1_inj, hK1_img,
     _, _, _, hK1_full, _⟩
  obtain ⟨hCramer, hPolySplit⟩ :=
    csus_ccb_cramer_bary_and_poly_split
      (compCoreShell V_out O_sub Φ_col r₁ r₂)
      {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
      K₀ V_S₀
      hK1_ne hK1_nodup hK1_det hK1_inj hK1_img hK1_full
  obtain ⟨cells_core, hScalar⟩ :=
    csus_ccb_psi_bic_flat_collar_and_core_cells
      hPolySplit V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp
      hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hCont_Φcol hMaps_Φcol hComp_V hOpen_Osub hSub_K hBase hCramer
  obtain ⟨cells_MK, hRet⟩ :=
    csus_ccb_star_retractions_and_mk_partition
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core
      hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hCont_Φcol hMaps_Φcol hComp_V hOpen_Osub hSub_K hBase hCramer hScalar
  rcases hCramer with ⟨_, _, hCont_f2, _⟩
  rcases hScalar with
    ⟨hPart_core, hCont_Ψ, hBounds_Ψ, hAff_Ψ, hZero_Ψ, hCont_Φbic, hAbs_Φbic, hFlat_col, _⟩
  exact ⟨cells_core, cells_MK,
    hPart_core, hCont_f2, hCont_Ψ, hBounds_Ψ, hAff_Ψ, hZero_Ψ,
    hCont_Φbic, hAbs_Φbic, hFlat_col, hRet⟩


theorem csus_interior_windows_and_graphical_shear_chart : PAOpenAndSubPartitionProp →
    ∀ (V_out O_in N_in O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core cells_MK : List PolyCell3),
      IsCompact V_out →
      IsOpen O_in →
      O_in ⊆ V_out →
      IsOpen O_sub →
      O_sub ⊆ N_in →
      N_in ⊆ O_in →
      interior (V_out \ O_sub) = O_in \ N_in →
      annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in →
      ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      ContinuousOn Φ_col (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core cells_MK →
      (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
       let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
       let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
       interior W_core = {y : R3 | y ∈ W_core ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂} ∧
       (∀ y ∈ W_core, Ψ_K y = 1 / 2 → y ∈ M_K \ interior M_K) ∧
       (∃ O_Bp O_Bm : Set R3,
         IsOpen O_Bp ∧
         IsOpen O_Bm ∧
         O_Bp ∩ (M_K \ interior M_K) =
           {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = 1 / 2 ∧
             r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} ∧
         O_Bm ∩ (M_K \ interior M_K) =
           {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -(1 / 2) ∧
             r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'}) ∧
       (∀ y₀ ∈ M_K \ interior M_K,
         r₁ < plTorusDist (Φ_col y₀) →
         plTorusDist (Φ_col y₀) < r₂ →
         ∃ (U : Set R3) (φ φ_inv : R3 → R3),
           y₀ ∈ interior U ∧
           IsPLHomeoOn (closedCube3 1) U φ φ_inv ∧
           U ∩ M_K = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2})) :=
by
  classical
  intro hPAOpen V_out O_in N_in O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ cells_βin cells_βout
    K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
    _hComp_V _hOpen_Oin _hSub_Oin _hOpen_Osub _hSub_Osub _hSub_Nin
    hInt_W hSub_mid
    hCont_βout _hMaps_βout hCont_βin _hMaps_βin hCont_Φcol hMaps_Φcol
    hInv_βout hInv_βin _hc_Ioo
    _hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hBase hBlend
  dsimp only

  let W : Set R3 := V_out \ O_sub
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₁ : CombMan3 := sdCombMan K₀
  let V_S₁ : Finset (Fin K₁.n) := csus_VS1 K₀ V_S₀
  let Ψ_K : R3 → ℝ := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic : R3 → ℝ := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let M_K : Set R3 := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}

  obtain ⟨_, _, hη₀_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hDet_K₁, hInj_K₁, hImg_K₁, _, _, _, hFcore_K₁, _, _, _, _,
    hVS1_col, hNonVS1_col, hTet_all, hCol_id, _, _⟩ := id hBase

  obtain ⟨hPart_core, _, hCont_Ψ, hBounds_Ψ, hAff_Ψ, hZero_Ψ, hCont_bic, hAbs_bic, _⟩ := id hBlend

  change K₁.geomMap '' K₁.carrier = W_core at hImg_K₁
  change ∀ H ∈ cells_core, ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d at hAff_Ψ
  change ∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y at hAbs_bic

  have hr_a_lt_b : csus_rA r₁' δ_col < csus_rB r₁' δ_col := by
    dsimp [csus_rA, csus_rB]; linarith
  have hr_b_lt_c : csus_rB r₁' δ_col < csus_rC r₂' δ_col := by
    dsimp [csus_rB, csus_rC]; linarith
  have hr_c_lt_d : csus_rC r₂' δ_col < csus_rD r₂' δ_col := by
    dsimp [csus_rC, csus_rD]; linarith
  have hr₁_le_rb : r₁ ≤ csus_rB r₁' δ_col := by
    dsimp [csus_rB]; linarith
  have hrc_le_r₂ : csus_rC r₂' δ_col ≤ r₂ := by
    dsimp [csus_rC]; linarith

  
  
  
  let T_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Tet3 :=
    fun t₁ => (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)

  have hCross : ∀ a b d : R3, inner ℝ (crossR3 a b) d = det3Vec d a b := by
    intro a b d
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hCramer : ∀ T : Tet3, 0 < tetDet T →
      (∀ y : R3,
        tetBary0 T y • T.1 + tetBary1 T y • T.2.1 +
          tetBary2 T y • T.2.2.1 + tetBary3 T y • T.2.2.2 = y) ∧
      (∀ y : R3,
        y ∈ polyCellSet (tetCell T) ↔
          0 ≤ tetBary0 T y ∧ 0 ≤ tetBary1 T y ∧ 0 ≤ tetBary2 T y ∧ 0 ≤ tetBary3 T y) ∧
      T.1 ∈ polyCellSet (tetCell T) ∧
      T.2.1 ∈ polyCellSet (tetCell T) ∧
      T.2.2.1 ∈ polyCellSet (tetCell T) ∧
      T.2.2.2 ∈ polyCellSet (tetCell T) := by
    intro T hD
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    have hRecon : ∀ y : R3,
        tetBary0 T y • T.1 + tetBary1 T y • T.2.1 +
          tetBary2 T y • T.2.2.1 + tetBary3 T y • T.2.2.2 = y := by
      intro y
      have hVec : ∀ i : Fin 3,
          inner ℝ (tetNormal1 T) (y - T.1) * (T.2.1 i - T.1 i) +
          inner ℝ (tetNormal2 T) (y - T.1) * (T.2.2.1 i - T.1 i) +
          inner ℝ (tetNormal3 T) (y - T.1) * (T.2.2.2 i - T.1 i) =
          tetDet T * (y i - T.1 i) := by
        intro i
        rw [tetNormal1, tetNormal2, tetNormal3, hCross, hCross, hCross, tetDet]
        fin_cases i <;> simp [det3Vec, PiLp.sub_apply] <;> ring
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        tetBary0, tetBary1, tetBary2, tetBary3]
      have hi := hVec i
      field_simp [hD_ne]
      linarith
    have hMem : ∀ y : R3,
        y ∈ polyCellSet (tetCell T) ↔
          0 ≤ tetBary0 T y ∧ 0 ≤ tetBary1 T y ∧ 0 ≤ tetBary2 T y ∧ 0 ≤ tetBary3 T y := by
      intro y
      simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      have hHalf : ∀ n : R3,
          (inner ℝ (-n) y ≤ inner ℝ (-n) T.1) ↔ 0 ≤ inner ℝ n (y - T.1) / tetDet T := by
        intro n
        rw [inner_neg_left, inner_neg_left, div_nonneg_iff]
        have hsub : inner ℝ n (y - T.1) = inner ℝ n y - inner ℝ n T.1 := inner_sub_right _ _ _
        constructor
        · intro h; left; exact ⟨by linarith, le_of_lt hD⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      have h0 : (inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
          0 ≤ tetBary0 T y := by
        have hsum : inner ℝ (tetNormal0 T) y - inner ℝ (tetNormal0 T) T.1 =
            (tetBary1 T y + tetBary2 T y + tetBary3 T y) * tetDet T := by
          rw [← inner_sub_right, tetNormal0, inner_add_left, inner_add_left,
            tetBary1, tetBary2, tetBary3]
          field_simp [hD_ne]
        rw [tetBary0]
        constructor
        · intro h
          have hle : (tetBary1 T y + tetBary2 T y + tetBary3 T y) * tetDet T ≤ 1 * tetDet T := by
            linarith
          linarith [le_of_mul_le_mul_right hle hD]
        · intro h
          have hle : tetBary1 T y + tetBary2 T y + tetBary3 T y ≤ 1 := by linarith
          linarith [mul_le_mul_of_nonneg_right hle (le_of_lt hD)]
      rw [hHalf (tetNormal1 T), hHalf (tetNormal2 T), hHalf (tetNormal3 T), h0]
      change (0 ≤ tetBary1 T y ∧ 0 ≤ tetBary2 T y ∧ 0 ≤ tetBary3 T y ∧ 0 ≤ tetBary0 T y) ↔ _
      tauto
    refine ⟨hRecon, hMem, ?_, ?_, ?_, ?_⟩
    · rw [hMem]; simp [tetBary0, tetBary1, tetBary2, tetBary3]
    · rw [hMem]
      have h11 : inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T := by rw [tetNormal1, hCross, tetDet]
      have h21 : inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 := by rw [tetNormal2, hCross]; simp [det3Vec]; ring
      have h31 : inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 := by rw [tetNormal3, hCross]; simp [det3Vec]; ring
      simp [tetBary0, tetBary1, tetBary2, tetBary3, h11, h21, h31, div_self hD_ne]
    · rw [hMem]
      have h12 : inner ℝ (tetNormal1 T) (T.2.2.1 - T.1) = 0 := by rw [tetNormal1, hCross]; simp [det3Vec]; ring
      have h22 : inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T := by rw [tetNormal2, hCross, tetDet]; simp [det3Vec]; ring
      have h32 : inner ℝ (tetNormal3 T) (T.2.2.1 - T.1) = 0 := by rw [tetNormal3, hCross]; simp [det3Vec]; ring
      simp [tetBary0, tetBary1, tetBary2, tetBary3, h12, h22, h32, div_self hD_ne]
    · rw [hMem]
      have h13 : inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 := by rw [tetNormal1, hCross]; simp [det3Vec]; ring
      have h23 : inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 := by rw [tetNormal2, hCross]; simp [det3Vec]; ring
      have h33 : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T := by rw [tetNormal3, hCross, tetDet]; simp [det3Vec]; ring
      simp [tetBary0, tetBary1, tetBary2, tetBary3, h13, h23, h33, div_self hD_ne]

  have hBaryChoose : ∀ w ∈ K₁.carrier, csus_baryCoords K₀ (K₁.geomMap w) = w := by
    intro w hw
    have hex : ∃ w' ∈ K₁.carrier, K₁.geomMap w' = K₁.geomMap w := ⟨w, hw, rfl⟩
    have hval : csus_baryCoords K₀ (K₁.geomMap w) = Classical.choose hex := dif_pos hex
    rw [hval]
    exact hInj_K₁ (Classical.choose_spec hex).1 hw (Classical.choose_spec hex).2

  let w_tet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → R3 → (Fin K₁.n → ℝ) :=
    fun t₁ y u =>
      let T := T_of t₁
      (if u = t₁.1 then tetBary0 T y else 0) +
      (if u = t₁.2.1 then tetBary1 T y else 0) +
      (if u = t₁.2.2.1 then tetBary2 T y else 0) +
      (if u = t₁.2.2.2 then tetBary3 T y else 0)

  let F2_tet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → R3 → ℝ :=
    fun t₁ y =>
      let T := T_of t₁
      (if t₁.1 ∈ Finset.univ \ V_S₁ then (1 : ℝ) else 0) * tetBary0 T y +
      (if t₁.2.1 ∈ Finset.univ \ V_S₁ then (1 : ℝ) else 0) * tetBary1 T y +
      (if t₁.2.2.1 ∈ Finset.univ \ V_S₁ then (1 : ℝ) else 0) * tetBary2 T y +
      (if t₁.2.2.2 ∈ Finset.univ \ V_S₁ then (1 : ℝ) else 0) * tetBary3 T y

  have hTetVert_mem : ∀ t₁ ∈ K₁.tets, ∀ u ∈ tetFinset t₁, K₁.pos u ∈ polyCellSet (tetCell (T_of t₁)) := by
    intro t₁ ht₁ u hu
    obtain ⟨_, _, hv0, hv1, hv2, hv3⟩ := hCramer (T_of t₁) (hDet_K₁ t₁ ht₁)
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3

  have hSimp_to_Cell : ∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      K₁.geomMap w ∈ polyCellSet (tetCell (T_of t₁)) := by
    intro t₁ ht₁ w ⟨hw_nn, hw_sum, hw_supp⟩ p hp
    dsimp [CombMan3.geomMap]
    rw [inner_sum]
    have hle : ∑ i : Fin K₁.n, inner ℝ p.1 (w i • K₁.pos i) ≤ ∑ i : Fin K₁.n, w i * p.2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [inner_smul_right]
      by_cases hi : i ∈ tetFinset t₁
      · exact mul_le_mul_of_nonneg_left (hTetVert_mem t₁ ht₁ i hi p hp) (hw_nn i)
      · rw [hw_supp i hi, zero_mul, zero_mul]
    calc ∑ i : Fin K₁.n, inner ℝ p.1 (w i • K₁.pos i)
        ≤ ∑ i : Fin K₁.n, w i * p.2 := hle
      _ = (∑ i : Fin K₁.n, w i) * p.2 := (Finset.sum_mul _ _ _).symm
      _ = p.2 := by rw [hw_sum, one_mul]

  have hCell_to_Simp : ∀ t₁ ∈ K₁.tets, ∀ y ∈ polyCellSet (tetCell (T_of t₁)),
      w_tet t₁ y ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
      K₁.geomMap (w_tet t₁ y) = y ∧
      csus_baryCoords K₀ y = w_tet t₁ y ∧
      csus_f2 K₀ V_S₀ y = F2_tet t₁ y := by
    intro t₁ ht₁ y hy
    obtain ⟨hRecon, hMem, _⟩ := hCramer (T_of t₁) (hDet_K₁ t₁ ht₁)
    rcases (hMem y).mp hy with ⟨hb0, hb1, hb2, hb3⟩
    have hw_simp : w_tet t₁ y ∈ simplexCarrier K₁.n (tetFinset t₁) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u
        dsimp only [w_tet]
        have h0 : 0 ≤ if u = t₁.1 then tetBary0 (T_of t₁) y else 0 := by split_ifs <;> linarith
        have h1 : 0 ≤ if u = t₁.2.1 then tetBary1 (T_of t₁) y else 0 := by split_ifs <;> linarith
        have h2 : 0 ≤ if u = t₁.2.2.1 then tetBary2 (T_of t₁) y else 0 := by split_ifs <;> linarith
        have h3 : 0 ≤ if u = t₁.2.2.2 then tetBary3 (T_of t₁) y else 0 := by split_ifs <;> linarith
        linarith
      · dsimp only [w_tet]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp [tetBary0]; ring
      · intro u hu
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rcases hu with ⟨h0, h1, h2, h3⟩
        simp [w_tet, h0, h1, h2, h3]
    have hw_geom : K₁.geomMap (w_tet t₁ y) = y := by
      dsimp only [CombMan3.geomMap, w_tet]
      simp only [add_smul, Finset.sum_add_distrib]
      have hs : ∀ (a : Fin K₁.n) (b : ℝ),
          (∑ i : Fin K₁.n, (if i = a then b else 0) • K₁.pos i) = b • K₁.pos a := by
        intro a b
        have hcongr : ∀ i : Fin K₁.n,
            (if i = a then b else 0) • K₁.pos i = if i = a then b • K₁.pos i else 0 :=
          fun i => by split_ifs <;> simp
        simp only [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hs, hs, hs, hs]
      exact hRecon y
    have hw_carr : w_tet t₁ y ∈ K₁.carrier := ⟨t₁, ht₁, hw_simp⟩
    have hw_bary : csus_baryCoords K₀ y = w_tet t₁ y := by
      conv_lhs => rw [← hw_geom]
      exact hBaryChoose (w_tet t₁ y) hw_carr
    have hw_f2 : csus_f2 K₀ V_S₀ y = F2_tet t₁ y := by
      dsimp only [csus_f2]
      rw [hw_bary]
      change ∑ u ∈ Finset.univ \ V_S₁, w_tet t₁ y u = F2_tet t₁ y
      dsimp only [w_tet, F2_tet]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
      congr 1; congr 1; congr 1
      · split_ifs <;> ring
      · split_ifs <;> ring
      · split_ifs <;> ring
      · split_ifs <;> ring
    exact ⟨hw_simp, hw_geom, hw_bary, hw_f2⟩

  have hWcore_cover : ∀ y ∈ W_core, ∃ t₁ ∈ K₁.tets, y ∈ polyCellSet (tetCell (T_of t₁)) := by
    intro y hy
    rw [← hImg_K₁] at hy
    rcases hy with ⟨w, ⟨t₁, ht₁, hw⟩, rfl⟩
    exact ⟨t₁, ht₁, hSimp_to_Cell t₁ ht₁ w hw⟩

  have hCell_sub_Wcore : ∀ t₁ ∈ K₁.tets, polyCellSet (tetCell (T_of t₁)) ⊆ W_core := by
    intro t₁ ht₁ y hy
    obtain ⟨hw_simp, hw_geom, _⟩ := hCell_to_Simp t₁ ht₁ y hy
    rw [← hImg_K₁, ← hw_geom]
    exact ⟨w_tet t₁ y, ⟨t₁, ht₁, hw_simp⟩, rfl⟩

  have hF2_step : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (z p q : R3) (τ : ℝ),
      F2_tet t₁ (z + τ • (q - p)) - F2_tet t₁ z = τ * (F2_tet t₁ q - F2_tet t₁ p) := by
    intro t₁ z p q τ
    have hb : ∀ n : R3,
        inner ℝ n (z + τ • (q - p) - (T_of t₁).1) / tetDet (T_of t₁) -
          inner ℝ n (z - (T_of t₁).1) / tetDet (T_of t₁) =
        τ * (inner ℝ n (q - (T_of t₁).1) / tetDet (T_of t₁) -
          inner ℝ n (p - (T_of t₁).1) / tetDet (T_of t₁)) := by
      intro n
      have h1 : z + τ • (q - p) - (T_of t₁).1 =
          (z - (T_of t₁).1) + τ • ((q - (T_of t₁).1) - (p - (T_of t₁).1)) := by abel
      rw [h1, inner_add_right, inner_smul_right, inner_sub_right n (q - (T_of t₁).1) (p - (T_of t₁).1)]
      ring
    have hb1 : tetBary1 (T_of t₁) (z + τ • (q - p)) - tetBary1 (T_of t₁) z =
        τ * (tetBary1 (T_of t₁) q - tetBary1 (T_of t₁) p) := hb _
    have hb2 : tetBary2 (T_of t₁) (z + τ • (q - p)) - tetBary2 (T_of t₁) z =
        τ * (tetBary2 (T_of t₁) q - tetBary2 (T_of t₁) p) := hb _
    have hb3 : tetBary3 (T_of t₁) (z + τ • (q - p)) - tetBary3 (T_of t₁) z =
        τ * (tetBary3 (T_of t₁) q - tetBary3 (T_of t₁) p) := hb _
    have hb0 : tetBary0 (T_of t₁) (z + τ • (q - p)) - tetBary0 (T_of t₁) z =
        τ * (tetBary0 (T_of t₁) q - tetBary0 (T_of t₁) p) := by
      dsimp only [tetBary0]; linear_combination -hb1 - hb2 - hb3
    dsimp only [F2_tet]
    linear_combination
      (if t₁.1 ∈ Finset.univ \ V_S₁ then (1 : ℝ) else 0) * hb0 +
      (if t₁.2.1 ∈ Finset.univ \ V_S₁ then (1 : ℝ) else 0) * hb1 +
      (if t₁.2.2.1 ∈ Finset.univ \ V_S₁ then (1 : ℝ) else 0) * hb2 +
      (if t₁.2.2.2 ∈ Finset.univ \ V_S₁ then (1 : ℝ) else 0) * hb3

  have hJoinRay : ∀ y₀ ∈ W_core, Ψ_K y₀ = 1 / 2 →
      ∃ (p₀ q₀ : R3) (c₀ : ℝ),
        0 < c₀ ∧ c₀ < 1 ∧
        (1 - c₀) • p₀ + c₀ • q₀ = y₀ ∧
        q₀ - p₀ ≠ 0 ∧
        (∀ t₁ ∈ K₁.tets, y₀ ∈ polyCellSet (tetCell (T_of t₁)) →
          p₀ ∈ polyCellSet (tetCell (T_of t₁)) ∧
          q₀ ∈ polyCellSet (tetCell (T_of t₁)) ∧
          ∀ z₁ ∈ polyCellSet (tetCell (T_of t₁)), ∀ τ : ℝ, 0 ≤ τ →
            z₁ + τ • (q₀ - p₀) ∈ polyCellSet (tetCell (T_of t₁)) →
            Ψ_K (z₁ + τ • (q₀ - p₀)) < 1 →
            (3 / 10 : ℝ) * τ ≤ Ψ_K (z₁ + τ • (q₀ - p₀)) - Ψ_K z₁) := by
    intro y₀ hy₀_core hy₀_psi
    obtain ⟨t_wit, ht_wit, hy₀_wit⟩ := hWcore_cover y₀ hy₀_core
    let w₀ : Fin K₁.n → ℝ := csus_baryCoords K₀ y₀
    have hw₀_eq : w₀ = w_tet t_wit y₀ := (hCell_to_Simp t_wit ht_wit y₀ hy₀_wit).2.2.1
    have hw₀_simp_wit : w₀ ∈ simplexCarrier K₁.n (tetFinset t_wit) := by
      rw [hw₀_eq]; exact (hCell_to_Simp t_wit ht_wit y₀ hy₀_wit).1
    have hw₀_carr : w₀ ∈ K₁.carrier := ⟨t_wit, ht_wit, hw₀_simp_wit⟩
    have hw₀_geom : K₁.geomMap w₀ = y₀ := by
      rw [hw₀_eq]; exact (hCell_to_Simp t_wit ht_wit y₀ hy₀_wit).2.1

    let c₀ : ℝ := csus_f2 K₀ V_S₀ y₀
    have hc₀_nonneg : 0 ≤ c₀ := (hBounds_Ψ y₀ hy₀_core).1
    have hc₀_le_half : c₀ ≤ 1 / 2 := by
      have h := (hBounds_Ψ y₀ hy₀_core).2.1
      linarith
    have hc₀_lt_one : c₀ < 1 := by linarith
    have hc₀_pos : 0 < c₀ := by
      rcases lt_or_eq_of_le hc₀_nonneg with hpos | hzero
      · exact hpos
      · exfalso
        have hsum_zero : ∑ u ∈ Finset.univ \ V_S₁, w₀ u = 0 := hzero.symm
        have hzero_non : ∀ u ∈ Finset.univ \ V_S₁, w₀ u = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw₀_simp_wit.1 u)).mp hsum_zero
        have hy₀_Fcore : y₀ ∈ F_core := by
          rw [← hw₀_geom, hFcore_K₁ w₀ hw₀_carr]
          intro u hu_pos
          by_contra hu_not
          have hmem : u ∈ Finset.univ \ V_S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩
          linarith [hzero_non u hmem]
        have hpsi_zero : Ψ_K y₀ = 0 := (hZero_Ψ y₀ hy₀_core).mpr hy₀_Fcore
        linarith
    have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀_pos
    have h1mc₀_pos : 0 < 1 - c₀ := by linarith
    have h1mc₀_ne : 1 - c₀ ≠ 0 := ne_of_gt h1mc₀_pos

    have hsum_VS1 : ∑ u ∈ V_S₁, w₀ u = 1 - c₀ := by
      have hsdiff := Finset.sum_sdiff (Finset.subset_univ V_S₁) (f := w₀)
      have hall : ∑ u ∈ Finset.univ, w₀ u = 1 := hw₀_simp_wit.2.1
      change c₀ + ∑ u ∈ V_S₁, w₀ u = ∑ u ∈ Finset.univ, w₀ u at hsdiff
      linarith

    let w_p : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then w₀ u / (1 - c₀) else 0
    let w_q : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then 0 else w₀ u / c₀
    let p₀ : R3 := K₁.geomMap w_p
    let q₀ : R3 := K₁.geomMap w_q

    have hcomb_y₀ : (1 - c₀) • p₀ + c₀ • q₀ = y₀ := by
      dsimp only [p₀, q₀, CombMan3.geomMap]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← hw₀_geom]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      dsimp only [w_p, w_q]
      by_cases hu : u ∈ V_S₁
      · simp [hu, mul_div_cancel₀ _ h1mc₀_ne]
      · simp [hu, mul_div_cancel₀ _ hc₀_ne]

    have hsum_wp : ∑ u : Fin K₁.n, w_p u = 1 := by
      calc (∑ u : Fin K₁.n, w_p u)
          = ∑ u ∈ V_S₁, w_p u := by
              refine (Finset.sum_subset (Finset.subset_univ V_S₁) ?_).symm
              intro u _ hu; simp [w_p, hu]
        _ = ∑ u ∈ V_S₁, w₀ u / (1 - c₀) :=
              Finset.sum_congr rfl fun u hu => by simp [w_p, hu]
        _ = (∑ u ∈ V_S₁, w₀ u) / (1 - c₀) := (Finset.sum_div _ _ _).symm
        _ = 1 := by rw [hsum_VS1, div_self h1mc₀_ne]

    have hsum_wq : ∑ u : Fin K₁.n, w_q u = 1 := by
      calc (∑ u : Fin K₁.n, w_q u)
          = ∑ u ∈ Finset.univ \ V_S₁, w_q u := by
              refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
              intro u _ hu
              have hu' : u ∈ V_S₁ := by simpa using hu
              simp [w_q, hu']
        _ = ∑ u ∈ Finset.univ \ V_S₁, w₀ u / c₀ :=
              Finset.sum_congr rfl fun u hu => by
                have hu' : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
                simp [w_q, hu']
        _ = c₀ / c₀ := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hc₀_ne

    have hpq_in_inc : ∀ t₁ ∈ K₁.tets, y₀ ∈ polyCellSet (tetCell (T_of t₁)) →
        w_p ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
        w_q ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
        p₀ ∈ polyCellSet (tetCell (T_of t₁)) ∧
        q₀ ∈ polyCellSet (tetCell (T_of t₁)) ∧
        F2_tet t₁ p₀ = 0 ∧
        F2_tet t₁ q₀ = 1 ∧
        (tetFinset t₁ ∩ V_S₁).Nonempty := by
      intro t₁ ht₁ hy₀_t₁
      have hw₀_t₁ : w₀ = w_tet t₁ y₀ := (hCell_to_Simp t₁ ht₁ y₀ hy₀_t₁).2.2.1
      have hw₀_s : w₀ ∈ simplexCarrier K₁.n (tetFinset t₁) := by
        rw [hw₀_t₁]; exact (hCell_to_Simp t₁ ht₁ y₀ hy₀_t₁).1
      have hwp_s : w_p ∈ simplexCarrier K₁.n (tetFinset t₁) := by
        refine ⟨fun u => ?_, hsum_wp, fun u hu => ?_⟩
        · dsimp [w_p]; split_ifs with h
          · exact div_nonneg (hw₀_s.1 u) (le_of_lt h1mc₀_pos)
          · exact le_rfl
        · dsimp [w_p]; rw [hw₀_s.2.2 u hu, zero_div, ite_self]
      have hwq_s : w_q ∈ simplexCarrier K₁.n (tetFinset t₁) := by
        refine ⟨fun u => ?_, hsum_wq, fun u hu => ?_⟩
        · dsimp [w_q]; split_ifs with h
          · exact le_rfl
          · exact div_nonneg (hw₀_s.1 u) (le_of_lt hc₀_pos)
        · dsimp [w_q]; rw [hw₀_s.2.2 u hu, zero_div, ite_self]
      have hp₀_cell : p₀ ∈ polyCellSet (tetCell (T_of t₁)) := hSimp_to_Cell t₁ ht₁ w_p hwp_s
      have hq₀_cell : q₀ ∈ polyCellSet (tetCell (T_of t₁)) := hSimp_to_Cell t₁ ht₁ w_q hwq_s
      have hp₀_f2 : F2_tet t₁ p₀ = 0 := by
        rw [← (hCell_to_Simp t₁ ht₁ p₀ hp₀_cell).2.2.2]
        dsimp only [csus_f2, p₀]
        rw [hBaryChoose w_p ⟨t₁, ht₁, hwp_s⟩]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu' : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
        simp [w_p, hu']
      have hq₀_f2 : F2_tet t₁ q₀ = 1 := by
        rw [← (hCell_to_Simp t₁ ht₁ q₀ hq₀_cell).2.2.2]
        dsimp only [csus_f2, q₀]
        rw [hBaryChoose w_q ⟨t₁, ht₁, hwq_s⟩]
        rw [← hsum_wq]
        refine (Finset.sum_subset (Finset.subset_univ _) ?_)
        intro u _ hu
        have hu' : u ∈ V_S₁ := by simpa using hu
        simp [w_q, hu']
      have hne_VS1 : (tetFinset t₁ ∩ V_S₁).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : ∑ u : Fin K₁.n, w_p u = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases hu_t : u ∈ tetFinset t₁
          · have hu_not : u ∉ V_S₁ := by
              intro hu_v
              have hmem : u ∈ (∅ : Finset (Fin K₁.n)) := hemp ▸ Finset.mem_inter.mpr ⟨hu_t, hu_v⟩
              simp at hmem
            simp [w_p, hu_not]
          · exact hwp_s.2.2 u hu_t
        linarith [hsum_wp]
      exact ⟨hwp_s, hwq_s, hp₀_cell, hq₀_cell, hp₀_f2, hq₀_f2, hne_VS1⟩

    have hξ_ne : q₀ - p₀ ≠ 0 := by
      intro hzero
      have heq : q₀ = p₀ := sub_eq_zero.mp hzero
      obtain ⟨_, _, _, _, hp_f2, hq_f2, _⟩ := hpq_in_inc t_wit ht_wit hy₀_wit
      rw [heq, hp_f2] at hq_f2
      norm_num at hq_f2

    refine ⟨p₀, q₀, c₀, hc₀_pos, hc₀_lt_one, hcomb_y₀, hξ_ne, ?_⟩
    intro t₁ ht₁ hy₀_t₁
    obtain ⟨hwp_s, hwq_s, hp₀_cell, hq₀_cell, hp₀_f2, hq₀_f2, ⟨u_star, hu_star⟩⟩ :=
      hpq_in_inc t₁ ht₁ hy₀_t₁
    refine ⟨hp₀_cell, hq₀_cell, ?_⟩
    intro z₁ hz₁ τ hτ hz₂ hΨ_lt1
    set z₂ := z₁ + τ • (q₀ - p₀)
    obtain ⟨⟨A, hEq_A⟩, _, ⟨g_th, hEq_th, hLip_th⟩, hPhi0_tri, hPhi1_dic, hRcut, _, _⟩ :=
      hTet_all t₁ ht₁
    have hrb_dic := hRcut (csus_rB r₁' δ_col) (by simp)
    have hrc_dic := hRcut (csus_rC r₂' δ_col) (by simp)

    by_cases hColR : (∀ y ∈ polyCellSet (tetCell (T_of t₁)), plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col) ∨
        (∀ y ∈ polyCellSet (tetCell (T_of t₁)), csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y))
    · 
      have hu_t : u_star ∈ tetFinset t₁ := (Finset.mem_inter.mp hu_star).1
      have hu_v : u_star ∈ V_S₁ := (Finset.mem_inter.mp hu_star).2
      have hz_star_cell : K₁.pos u_star ∈ polyCellSet (tetCell (T_of t₁)) :=
        hTetVert_mem t₁ ht₁ u_star hu_t
      have hz_star_r : plTorusDist (Φ_col (K₁.pos u_star)) ≤ csus_rB r₁' δ_col ∨
          csus_rC r₂' δ_col ≤ plTorusDist (Φ_col (K₁.pos u_star)) :=
        hColR.imp (fun h => h _ hz_star_cell) (fun h => h _ hz_star_cell)
      have hz_star_phi0 : 3 / 2 ≤ (Φ_col (K₁.pos u_star)) 0 :=
        (hVS1_col u_star hu_v hz_star_r).1
      have hPhi0_ge1 : ∀ y ∈ polyCellSet (tetCell (T_of t₁)), 1 ≤ (Φ_col y) 0 := by
        rcases hPhi0_tri with hle0 | hle1 | hge1
        · exfalso; linarith [hle0 _ hz_star_cell]
        · exfalso; linarith [(hle1 _ hz_star_cell).2]
        · exact hge1
      have hInCol : ∀ y ∈ polyCellSet (tetCell (T_of t₁)), csus_inCollarZone Φ_col r₁' r₂' δ_col y := by
        intro y hy
        refine ⟨by linarith [hPhi0_ge1 y hy], ?_⟩
        exact hColR.imp (fun h => h y hy) (fun h => h y hy)

      have hSign1 : ∃ σ₁ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) ∧
          ∀ y ∈ polyCellSet (tetCell (T_of t₁)), |(Φ_col y) 1 - c| = σ₁ * ((A y) 1 - c) := by
        rcases hPhi1_dic with hle | hge
        · refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
          rw [← hEq_A hy, abs_of_nonpos (by linarith [hle y hy])]; ring
        · refine ⟨1, Or.inl rfl, fun y hy => ?_⟩
          rw [← hEq_A hy, abs_of_nonneg (by linarith [hge y hy])]; ring
      obtain ⟨σ₁, _, hAbs1⟩ := hSign1

      have hA_lin : ∀ x : R3, A x = A.linear x + A 0 :=
        fun x => by simpa only [vadd_eq_add, add_zero] using A.map_vadd 0 x
      have hth_lin : ∀ x : R3, g_th x = g_th.linear x + g_th 0 :=
        fun x => by simpa only [vadd_eq_add, add_zero] using g_th.map_vadd 0 x

      let L_A1 : R3 →ₗ[ℝ] ℝ := {
        toFun := fun x => (A.linear x) 1
        map_add' := fun x y => by simp [PiLp.add_apply]
        map_smul' := fun r x => by simp [PiLp.smul_apply]
      }
      let G₁ : R3 → ℝ := fun y => σ₁ * ((A y) 1 - c) / (2 * η₀)
      have hG1_lin : ∀ x : R3,
          G₁ x = (σ₁ / (2 * η₀)) * L_A1 x + σ₁ * ((A 0) 1 - c) / (2 * η₀) := by
        intro x
        dsimp only [G₁, L_A1]
        rw [hA_lin x]
        simp only [PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        ring
      have hG1_geom : ∀ w : Fin K₁.n → ℝ, ∑ u : Fin K₁.n, w u = 1 →
          G₁ (K₁.geomMap w) = ∑ u : Fin K₁.n, w u * G₁ (K₁.pos u) := by
        intro w hw1
        rw [hG1_lin (K₁.geomMap w)]
        dsimp only [CombMan3.geomMap]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
        rw [Finset.mul_sum, ← mul_one (σ₁ * ((A 0) 1 - c) / (2 * η₀)), ← hw1,
          mul_comm _ (∑ u : Fin K₁.n, w u), Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hG1_lin (K₁.pos u)]
        ring

      have hG1_p₀ : G₁ p₀ = 0 := by
        dsimp only [p₀]
        rw [hG1_geom w_p hsum_wp]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu_t' : u ∈ tetFinset t₁
        · by_cases hu_v' : u ∈ V_S₁
          · have hv_cell := hTetVert_mem t₁ ht₁ u hu_t'
            have hv_r : plTorusDist (Φ_col (K₁.pos u)) ≤ csus_rB r₁' δ_col ∨
                csus_rC r₂' δ_col ≤ plTorusDist (Φ_col (K₁.pos u)) :=
              hColR.imp (fun h => h _ hv_cell) (fun h => h _ hv_cell)
            have hv_c : (Φ_col (K₁.pos u)) 1 = c := (hVS1_col u hu_v' hv_r).2
            have hG1_v : G₁ (K₁.pos u) = 0 := by
              dsimp only [G₁]
              rw [← hAbs1 _ hv_cell, hv_c, sub_self, abs_zero, zero_div]
            rw [hG1_v, mul_zero]
          · simp [w_p, hu_v']
        · rw [hwp_s.2.2 u hu_t', zero_mul]

      have hG1_q₀ : 2 ≤ G₁ q₀ := by
        dsimp only [q₀]
        rw [hG1_geom w_q hsum_wq]
        have hle : ∑ u : Fin K₁.n, 2 * w_q u ≤ ∑ u : Fin K₁.n, w_q u * G₁ (K₁.pos u) := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hu_t' : u ∈ tetFinset t₁
          · by_cases hu_v' : u ∈ V_S₁
            · simp [w_q, hu_v']
            · have hv_cell := hTetVert_mem t₁ ht₁ u hu_t'
              have hv_r : plTorusDist (Φ_col (K₁.pos u)) ≤ csus_rB r₁' δ_col ∨
                  csus_rC r₂' δ_col ≤ plTorusDist (Φ_col (K₁.pos u)) :=
                hColR.imp (fun h => h _ hv_cell) (fun h => h _ hv_cell)
              have hv_0 : 0 ≤ (Φ_col (K₁.pos u)) 0 := by linarith [hPhi0_ge1 _ hv_cell]
              have hv_4 : 4 * η₀ ≤ |(Φ_col (K₁.pos u)) 1 - c| :=
                (hNonVS1_col u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_v'⟩) hv_0 hv_r).1
              have hG1_v : 2 ≤ G₁ (K₁.pos u) := by
                dsimp only [G₁]
                rw [← hAbs1 _ hv_cell, le_div_iff₀ (by positivity : 0 < 2 * η₀)]
                linarith
              have hwq_nn : 0 ≤ w_q u := hwq_s.1 u
              nlinarith
          · rw [hwq_s.2.2 u hu_t', mul_zero, zero_mul]
        calc (2 : ℝ) = 2 * ∑ u : Fin K₁.n, w_q u := by rw [hsum_wq, mul_one]
          _ = ∑ u : Fin K₁.n, 2 * w_q u := Finset.mul_sum _ _ _
          _ ≤ ∑ u : Fin K₁.n, w_q u * G₁ (K₁.pos u) := hle

      have hth_diff : g_th q₀ - g_th p₀ ≤ 1 / 5 :=
        (abs_le.mp (hLip_th q₀ hq₀_cell p₀ hp₀_cell)).2
      have hth_step : g_th z₂ - g_th z₁ = τ * (g_th q₀ - g_th p₀) := by
        rw [hth_lin z₂, hth_lin z₁, hth_lin q₀, hth_lin p₀]
        dsimp only [z₂]
        rw [map_add, map_smul, map_sub]
        simp only [smul_eq_mul]; ring
      have hG1_step : G₁ z₂ - G₁ z₁ = τ * (G₁ q₀ - G₁ p₀) := by
        rw [hG1_lin z₂, hG1_lin z₁, hG1_lin q₀, hG1_lin p₀]
        dsimp only [z₂]
        rw [map_add, map_smul, map_sub]
        simp only [smul_eq_mul]; ring
      have hF2_z_step : F2_tet t₁ z₂ - F2_tet t₁ z₁ = τ := by
        dsimp only [z₂]
        rw [hF2_step t₁ z₁ p₀ q₀ τ, hq₀_f2, hp₀_f2]; ring

      let L₁ : R3 → ℝ := fun y => (3 / 4 : ℝ) + (1 / 2 : ℝ) * F2_tet t₁ y - g_th y
      let L₂ : R3 → ℝ := fun y => G₁ y - g_th y
      let L₃ : R3 → ℝ := fun y => F2_tet t₁ y
      let M_raw : R3 → ℝ := fun y => max (min (L₁ y) (L₂ y)) (L₃ y)

      have hL1_inc : (3 / 10 : ℝ) * τ ≤ L₁ z₂ - L₁ z₁ := by
        have hlin : L₁ z₂ - L₁ z₁ = (1 / 2 : ℝ) * (F2_tet t₁ z₂ - F2_tet t₁ z₁) - (g_th z₂ - g_th z₁) := by
          dsimp [L₁]; ring
        rw [hlin, hF2_z_step, hth_step]
        nlinarith
      have hL2_inc : (3 / 10 : ℝ) * τ ≤ L₂ z₂ - L₂ z₁ := by
        have hlin : L₂ z₂ - L₂ z₁ = (G₁ z₂ - G₁ z₁) - (g_th z₂ - g_th z₁) := by
          dsimp [L₂]; ring
        rw [hlin, hG1_step, hth_step]
        have hGq : 2 ≤ G₁ q₀ - G₁ p₀ := by linarith [hG1_p₀, hG1_q₀]
        nlinarith
      have hL3_inc : (3 / 10 : ℝ) * τ ≤ L₃ z₂ - L₃ z₁ := by
        dsimp only [L₃]; rw [hF2_z_step]; linarith

      have hMin_inc : min (L₁ z₁) (L₂ z₁) + (3 / 10 : ℝ) * τ ≤ min (L₁ z₂) (L₂ z₂) :=
        le_min (by linarith [min_le_left (L₁ z₁) (L₂ z₁)])
               (by linarith [min_le_right (L₁ z₁) (L₂ z₁)])
      have hPsi_eq : ∀ y ∈ polyCellSet (tetCell (T_of t₁)), Ψ_K y = min 1 (M_raw y) := by
        intro y hy
        dsimp only [Ψ_K, csus_psiFn]
        rw [if_pos (hInCol y hy), (hCell_to_Simp t₁ ht₁ y hy).2.2.2, hEq_th hy, hAbs1 y hy]
        congr 1; congr 1
        dsimp only [L₁, L₂, G₁]
        cases le_total ((3 / 4 : ℝ) + (1 / 2 : ℝ) * F2_tet t₁ y) (σ₁ * ((A y) 1 - c) / (2 * η₀)) with
        | inl h =>
            rw [min_eq_left h, min_eq_left (by linarith)]
        | inr h =>
            rw [min_eq_right h, min_eq_right (by linarith)]
      have hPsi_z₂ : min 1 (M_raw z₂) < 1 := by rwa [← hPsi_eq z₂ hz₂]
      have hRaw_z₂_lt1 : M_raw z₂ < 1 := by
        by_contra hge1
        push_neg at hge1
        rw [min_eq_left hge1] at hPsi_z₂
        exact lt_irrefl 1 hPsi_z₂
      have hRaw_inc' : M_raw z₁ + (3 / 10 : ℝ) * τ ≤ M_raw z₂ := by
        dsimp only [M_raw]
        rcases le_total (min (L₁ z₁) (L₂ z₁)) (L₃ z₁) with h | h
        · rw [max_eq_right h]
          exact le_trans (by linarith) (le_max_right _ _)
        · rw [max_eq_left h]
          exact le_trans hMin_inc (le_max_left _ _)
      have hRaw_z₁_lt1 : M_raw z₁ < 1 := by linarith
      rw [hPsi_eq z₂ hz₂, hPsi_eq z₁ hz₁, min_eq_right (le_of_lt hRaw_z₂_lt1),
        min_eq_right (le_of_lt hRaw_z₁_lt1)]
      linarith

    · 
      push_neg at hColR
      have hrb_ge : ∀ y ∈ polyCellSet (tetCell (T_of t₁)), csus_rB r₁' δ_col ≤ plTorusDist (Φ_col y) := by
        rcases hrb_dic with hle | hge
        · exfalso; obtain ⟨y, hy, hgt⟩ := hColR.1; linarith [hle y hy]
        · exact hge
      have hrc_le : ∀ y ∈ polyCellSet (tetCell (T_of t₁)), plTorusDist (Φ_col y) ≤ csus_rC r₂' δ_col := by
        rcases hrc_dic with hle | hge
        · exact hle
        · exfalso; obtain ⟨y, hy, hlt⟩ := hColR.2; linarith [hge y hy]
      have hPsi_eq_f2 : ∀ y ∈ polyCellSet (tetCell (T_of t₁)), Ψ_K y = F2_tet t₁ y := by
        intro y hy
        have hy_core : y ∈ W_core := hCell_sub_Wcore t₁ ht₁ hy
        have hf2_bounds := hBounds_Ψ y hy_core
        have hf2_eq := (hCell_to_Simp t₁ ht₁ y hy).2.2.2
        dsimp only [Ψ_K, csus_psiFn]
        by_cases hCol : csus_inCollarZone Φ_col r₁' r₂' δ_col y
        · rw [if_pos hCol, hf2_eq]
          have hth1 : csus_theta Φ_col r₁' r₂' δ_col y = 1 := by
            dsimp only [csus_theta]
            have hba_pos : 0 < csus_rB r₁' δ_col - csus_rA r₁' δ_col := by linarith
            have hdc_pos : 0 < csus_rD r₂' δ_col - csus_rC r₂' δ_col := by linarith
            rcases hCol.2 with hle_b | hge_c
            · have hr_eq : plTorusDist (Φ_col y) = csus_rB r₁' δ_col :=
                le_antisymm hle_b (hrb_ge y hy)
              rw [hr_eq, div_self (ne_of_gt hba_pos), max_eq_right zero_le_one]
              have hgt1 : 1 ≤ (csus_rD r₂' δ_col - csus_rB r₁' δ_col) /
                  (csus_rD r₂' δ_col - csus_rC r₂' δ_col) :=
                (one_le_div hdc_pos).mpr (by linarith)
              rw [max_eq_right (le_trans zero_le_one hgt1), min_eq_left hgt1, min_self]
            · have hr_eq : plTorusDist (Φ_col y) = csus_rC r₂' δ_col :=
                le_antisymm (hrc_le y hy) hge_c
              rw [hr_eq, div_self (ne_of_gt hdc_pos), max_eq_right zero_le_one]
              have hgt1 : 1 ≤ (csus_rC r₂' δ_col - csus_rA r₁' δ_col) /
                  (csus_rB r₁' δ_col - csus_rA r₁' δ_col) :=
                (one_le_div hba_pos).mpr (by linarith)
              rw [max_eq_right (le_trans zero_le_one hgt1), min_eq_right hgt1, min_self]
          rw [hth1]
          have hf2_nn : 0 ≤ F2_tet t₁ y := by linarith [hf2_bounds.1]
          have hf2_le1 : F2_tet t₁ y ≤ 1 := by linarith [hf2_bounds.2.1, hf2_bounds.2.2]
          have hsub_le : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * F2_tet t₁ y)
              (|(Φ_col y) 1 - c| / (2 * η₀)) - 1 ≤ F2_tet t₁ y := by
            have hm := min_le_left ((3 / 4 : ℝ) + (1 / 2 : ℝ) * F2_tet t₁ y)
              (|(Φ_col y) 1 - c| / (2 * η₀))
            linarith
          rw [max_eq_right hsub_le, min_eq_right hf2_le1]
        · rw [if_neg hCol, hf2_eq]
      rw [hPsi_eq_f2 z₂ hz₂, hPsi_eq_f2 z₁ hz₁]
      dsimp only [z₂]
      rw [hF2_step t₁ z₁ p₀ q₀ τ, hq₀_f2, hp₀_f2]
      linarith

  
  have hSheet_bdry : ∀ y₀ ∈ W_core, Ψ_K y₀ = 1 / 2 → y₀ ∈ M_K \ interior M_K := by
    intro y₀ hy₀_core hy₀_psi
    refine ⟨⟨hy₀_core, by linarith⟩, ?_⟩
    intro hy₀_int
    obtain ⟨r_ball, hr_ball_pos, hBall_MK⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀_int
    obtain ⟨t₁, ht₁, hy₀_t₁⟩ := hWcore_cover y₀ hy₀_core
    obtain ⟨p₀, q₀, c₀, hc₀_pos, hc₀_lt1, hcomb_y₀, hξ_ne, hMono⟩ :=
      hJoinRay y₀ hy₀_core hy₀_psi
    obtain ⟨hp₀_cell, hq₀_cell, hStep_t₁⟩ := hMono t₁ ht₁ hy₀_t₁
    let ξ₀ := q₀ - p₀
    have hNorm_ξ : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ_ne
    let ε : ℝ := (1 / 2 : ℝ) * min c₀ (r_ball / ‖ξ₀‖)
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      have hm : 0 < min c₀ (r_ball / ‖ξ₀‖) := lt_min hc₀_pos (div_pos hr_ball_pos hNorm_ξ)
      linarith
    have hε_lt_c₀ : ε < c₀ := by
      dsimp only [ε]
      linarith [min_le_left c₀ (r_ball / ‖ξ₀‖)]
    have hε_norm : ε * ‖ξ₀‖ < r_ball := by
      have hle : ε ≤ (1 / 2 : ℝ) * (r_ball / ‖ξ₀‖) := by
        dsimp only [ε]
        linarith [min_le_right c₀ (r_ball / ‖ξ₀‖)]
      calc ε * ‖ξ₀‖ ≤ ((1 / 2 : ℝ) * (r_ball / ‖ξ₀‖)) * ‖ξ₀‖ :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hNorm_ξ)
        _ = r_ball / 2 := by field_simp [ne_of_gt hNorm_ξ]
        _ < r_ball := by linarith
    let z_ε : R3 := y₀ - ε • ξ₀
    have hz_comb : z_ε = (1 - (c₀ - ε)) • p₀ + (c₀ - ε) • q₀ := by
      dsimp only [z_ε, ξ₀]
      rw [← hcomb_y₀]
      ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hz_cell : z_ε ∈ polyCellSet (tetCell (T_of t₁)) := by
      rw [hz_comb]
      intro p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hp1 := hp₀_cell p hp
      have hq1 := hq₀_cell p hp
      have ha : 0 ≤ 1 - (c₀ - ε) := by linarith
      have hb : 0 ≤ c₀ - ε := by linarith
      calc (1 - (c₀ - ε)) * inner ℝ p.1 p₀ + (c₀ - ε) * inner ℝ p.1 q₀
          ≤ (1 - (c₀ - ε)) * p.2 + (c₀ - ε) * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hb)
        _ = p.2 := by ring
    have hz_ball : z_ε ∈ Metric.ball y₀ r_ball := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z_ε - y₀ = -(ε • ξ₀) := by dsimp [z_ε]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
      exact hε_norm
    have hz_MK : z_ε ∈ M_K := interior_subset (hBall_MK hz_ball)
    have hge_half : 1 / 2 ≤ Ψ_K z_ε := hz_MK.2
    have hstep_eq : z_ε + ε • ξ₀ = y₀ := by dsimp [z_ε]; abel
    have hmon := hStep_t₁ z_ε hz_cell ε (le_of_lt hε_pos)
      (by rw [hstep_eq]; exact hy₀_t₁)
      (by rw [hstep_eq, hy₀_psi]; norm_num)
    rw [hstep_eq, hy₀_psi] at hmon
    linarith

  
  have hRay_local : ∀ y₀ ∈ interior W_core, Ψ_K y₀ = 1 / 2 →
      ∃ (ξ₀ : R3) (ρ : ℝ),
        ξ₀ ≠ 0 ∧ 0 < ρ ∧ Metric.ball y₀ ρ ⊆ interior W_core ∧
        (∀ z ∈ Metric.ball y₀ ρ, ∀ τ : ℝ, 0 ≤ τ → z + τ • ξ₀ ∈ Metric.ball y₀ ρ →
          (3 / 10 : ℝ) * τ ≤ Ψ_K (z + τ • ξ₀) - Ψ_K z) := by
    intro y₀ hy₀_int hy₀_psi
    have hy₀_core : y₀ ∈ W_core := interior_subset hy₀_int
    obtain ⟨p₀, q₀, _, _, _, _, hξ_ne, hMono⟩ := hJoinRay y₀ hy₀_core hy₀_psi
    let ξ₀ : R3 := q₀ - p₀
    have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      have hEq : polyCellSet H = ⋂ p : {p // p ∈ H}, {x : R3 | inner ℝ p.1.1 x ≤ p.1.2} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_iInter fun p => isClosed_le (continuous_const.inner continuous_id) continuous_const
    let C_nonInc : Set R3 :=
      ⋃ t : {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n //
          t ∈ K₁.tets ∧ y₀ ∉ polyCellSet (tetCell (T_of t))},
        polyCellSet (tetCell (T_of t.1))
    have hClosed_nonInc : IsClosed C_nonInc :=
      isClosed_iUnion_of_finite fun t => hClosed_cell (tetCell (T_of t.1))
    have hy₀_not_nonInc : y₀ ∉ C_nonInc := by
      rintro ⟨_, ⟨t, rfl⟩, hy⟩
      exact t.2.2 hy
    let U_34_loc : Set R3 := (interior W_core) ∩ Ψ_K ⁻¹' Set.Iio (3 / 4 : ℝ)
    have hOpen_U34_loc : IsOpen U_34_loc :=
      (hCont_Ψ.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Iio
    let V_good : Set R3 := U_34_loc ∩ C_nonIncᶜ
    have hOpen_Vgood : IsOpen V_good := hOpen_U34_loc.inter hClosed_nonInc.isOpen_compl
    have hy₀_Vgood : y₀ ∈ V_good :=
      ⟨⟨hy₀_int, show Ψ_K y₀ < 3 / 4 by dsimp only [Ψ_K]; linarith⟩, hy₀_not_nonInc⟩
    obtain ⟨ρ, hρ_pos, hBall_Vgood⟩ := Metric.isOpen_iff.mp hOpen_Vgood y₀ hy₀_Vgood
    have hBall_int : Metric.ball y₀ ρ ⊆ interior W_core :=
      fun _ hw => (hBall_Vgood hw).1.1
    refine ⟨ξ₀, ρ, hξ_ne, hρ_pos, hBall_int, ?_⟩
    intro z hz τ hτ hzτ
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · simp
    · let γ : ℝ → R3 := fun s => z + s • ξ₀
      have hCont_γ : Continuous γ :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hγ_ball : ∀ s ∈ Set.Icc (0 : ℝ) τ, γ s ∈ Metric.ball y₀ ρ := by
        intro s ⟨hs0, hsτ⟩
        have h0 : 0 ≤ s / τ := div_nonneg hs0 (le_of_lt hτ_pos)
        have h1 : s / τ ≤ 1 := (div_le_one hτ_pos).mpr hsτ
        have hmem := (convex_ball y₀ ρ).add_smul_sub_mem hz hzτ ⟨h0, h1⟩
        have heq : z + (s / τ) • (z + τ • ξ₀ - z) = γ s := by
          dsimp [γ]
          rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (ne_of_gt hτ_pos)]
        rwa [heq] at hmem
      have hMaps_γ_core : Set.MapsTo γ (Set.Icc (0 : ℝ) τ) W_core :=
        fun s hs => interior_subset (hBall_int (hγ_ball s hs))
      let g : ℝ → ℝ := fun s => Ψ_K (γ s) - (3 / 10 : ℝ) * s
      have hCont_g : ContinuousOn g (Set.Icc (0 : ℝ) τ) :=
        (hCont_Ψ.comp hCont_γ.continuousOn hMaps_γ_core).sub
          (continuousOn_const.mul continuousOn_id)
      let S : Set ℝ := Set.Icc (0 : ℝ) τ ∩ g ⁻¹' Set.Ici (g 0)
      have hClosed_S : IsClosed S :=
        hCont_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have h0_mem_S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, le_of_lt hτ_pos⟩, show g 0 ≤ g 0 from le_rfl⟩
      have hBdd_S : BddAbove S := ⟨τ, fun s hs => hs.1.2⟩
      let s_star : ℝ := sSup S
      have hs_star_mem : s_star ∈ S := hClosed_S.csSup_mem ⟨0, h0_mem_S⟩ hBdd_S
      have hs_star_eq : s_star = τ := by
        rcases lt_or_eq_of_le hs_star_mem.1.2 with hlt | heq
        · exfalso
          let F_miss : Set ℝ :=
            ⋃ t : {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n //
                t ∈ K₁.tets ∧ y₀ ∈ polyCellSet (tetCell (T_of t)) ∧
                γ s_star ∉ polyCellSet (tetCell (T_of t))},
              γ ⁻¹' polyCellSet (tetCell (T_of t.1))
          have hClosed_Fmiss : IsClosed F_miss :=
            isClosed_iUnion_of_finite fun t => (hClosed_cell (tetCell (T_of t.1))).preimage hCont_γ
          have hs_not_Fmiss : s_star ∉ F_miss := by
            rintro ⟨_, ⟨t, rfl⟩, hs⟩
            exact t.2.2.2 hs
          obtain ⟨ε_s, hε_s_pos, hBall_s⟩ :=
            Metric.isOpen_iff.mp hClosed_Fmiss.isOpen_compl s_star hs_not_Fmiss
          let s₁ : ℝ := min τ (s_star + ε_s / 2)
          have hs₁_gt : s_star < s₁ := lt_min hlt (by linarith)
          have hs₁_le : s₁ ≤ τ := min_le_left _ _
          have hs₁_Icc : s₁ ∈ Set.Icc (0 : ℝ) τ := ⟨le_trans hs_star_mem.1.1 (le_of_lt hs₁_gt), hs₁_le⟩
          have hs₁_ball : s₁ ∈ Metric.ball s_star ε_s := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            have hle : s₁ ≤ s_star + ε_s / 2 := min_le_right _ _
            linarith
          have hs₁_not_Fmiss : s₁ ∉ F_miss := hBall_s hs₁_ball
          have hγs₁_good : γ s₁ ∈ V_good := hBall_Vgood (hγ_ball s₁ hs₁_Icc)
          obtain ⟨t₁, ht₁, hγs₁_t₁⟩ := hWcore_cover (γ s₁) (interior_subset hγs₁_good.1.1)
          have hy₀_t₁ : y₀ ∈ polyCellSet (tetCell (T_of t₁)) := by
            by_contra hy₀_not
            apply hγs₁_good.2
            exact Set.mem_iUnion.mpr ⟨⟨t₁, ht₁, hy₀_not⟩, hγs₁_t₁⟩
          have hγs_star_t₁ : γ s_star ∈ polyCellSet (tetCell (T_of t₁)) := by
            by_contra hγ_not
            apply hs₁_not_Fmiss
            exact Set.mem_iUnion.mpr ⟨⟨t₁, ht₁, hy₀_t₁, hγ_not⟩, hγs₁_t₁⟩
          have hΨ_s₁_lt1 : Ψ_K (γ s₁) < 1 := by
            have hlt34 : Ψ_K (γ s₁) < 3 / 4 := hγs₁_good.1.2
            linarith
          have hstep_γ' : γ s_star + (s₁ - s_star) • ξ₀ = γ s₁ := by
            dsimp only [γ]
            ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hmon := (hMono t₁ ht₁ hy₀_t₁).2.2 (γ s_star) hγs_star_t₁ (s₁ - s_star)
            (by linarith) (by rw [hstep_γ']; exact hγs₁_t₁) (by rw [hstep_γ']; exact hΨ_s₁_lt1)
          rw [hstep_γ'] at hmon
          have hg_le : g s_star ≤ g s₁ := by dsimp only [g]; linarith
          have hs₁_S : s₁ ∈ S := ⟨hs₁_Icc, le_trans hs_star_mem.2 hg_le⟩
          have hle_sup : s₁ ≤ s_star := le_csSup hBdd_S hs₁_S
          linarith
        · exact heq
      have hg_τ : g 0 ≤ g τ := by
        have h := hs_star_mem.2
        rwa [hs_star_eq] at h
      dsimp only [g, γ] at hg_τ
      simp only [zero_smul, add_zero, mul_zero, sub_zero] at hg_τ
      linarith

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hCont_rΦ : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) W :=
    hCont_dist.comp_continuousOn hCont_Φcol

  have hWcore_sub_Wmid : W_core ⊆ annSubShell V_out O_sub Φ_col := by
    rintro y ⟨hyW, hr1, hr2⟩
    exact ⟨hyW, by linarith, by linarith⟩
  have hWcore_sub_OinNin : W_core ⊆ O_in \ N_in :=
    Set.Subset.trans hWcore_sub_Wmid hSub_mid
  have hOinNin_sub_W : O_in \ N_in ⊆ W := by
    rw [← hInt_W]; exact interior_subset
  have hOpen_OinNin : IsOpen (O_in \ N_in) := by
    rw [← hInt_W]; exact isOpen_interior

  let radialClamp : ℝ → R3 → R3 := fun r_tgt u =>
    let r_safe : ℝ := max (plTorusDist u) (1 / 4)
    let M_safe : ℝ := max (max (|u 0|) (|u 1|)) (3 / 2)
    let lam : ℝ := r_tgt / r_safe
    let c_sc : ℝ := (2 + lam * (M_safe - 2)) / M_safe
    BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2)

  have hCont_clamp_s : ∀ u : R3, Continuous (fun s : ℝ => radialClamp s u) := by
    intro u
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [radialClamp, BraidClosure.mkR3]
    · exact (((continuous_const.add ((continuous_id.div_const _).mul continuous_const)).div_const _).mul continuous_const)
    · exact (((continuous_const.add ((continuous_id.div_const _).mul continuous_const)).div_const _).mul continuous_const)
    · exact (continuous_id.div_const _).mul continuous_const

  have hClamp_props : ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
      ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
        plTorusDist (radialClamp r_tgt u) = r_tgt ∧
        (plTorusDist u = r_tgt → radialClamp r_tgt u = u) := by
    intro r_tgt ⟨hr_lo, hr_hi⟩ u ⟨hu_lo, hu_hi⟩
    let M : ℝ := max (|u 0|) (|u 1|)
    have hM_sub : |M - 2| ≤ plTorusDist u := le_max_left _ _
    have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_sub).1]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hr_pos : 0 < plTorusDist u := by linarith
    have hr_ne : plTorusDist u ≠ 0 := ne_of_gt hr_pos
    have hr_safe : max (plTorusDist u) (1 / 4) = plTorusDist u := max_eq_left hu_lo
    have hM_safe : max M (3 / 2) = M := max_eq_left hM_lo
    let lam : ℝ := r_tgt / plTorusDist u
    have hlam_pos : 0 < lam := div_pos (by linarith) hr_pos
    have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
    have hprod_lo : -r_tgt ≤ lam * (M - 2) := by
      have h1 : -(plTorusDist u) ≤ M - 2 := (abs_le.mp hM_sub).1
      have h2 : lam * -(plTorusDist u) ≤ lam * (M - 2) := mul_le_mul_of_nonneg_left h1 hlam_nonneg
      have h3 : lam * -(plTorusDist u) = -r_tgt := by dsimp only [lam]; field_simp [hr_ne]
      linarith
    have hnum_pos : 0 < 2 + lam * (M - 2) := by linarith
    let c_sc : ℝ := (2 + lam * (M - 2)) / M
    have hc_pos : 0 < c_sc := div_pos hnum_pos hM_pos
    have hc_nonneg : 0 ≤ c_sc := le_of_lt hc_pos
    have hrc0 : (radialClamp r_tgt u) 0 = c_sc * u 0 := by
      dsimp only [radialClamp, c_sc, lam, M]; rw [hr_safe, hM_safe]; dsimp [BraidClosure.mkR3, M]
    have hrc1 : (radialClamp r_tgt u) 1 = c_sc * u 1 := by
      dsimp only [radialClamp, c_sc, lam, M]; rw [hr_safe, hM_safe]; dsimp [BraidClosure.mkR3, M]
    have hrc2 : (radialClamp r_tgt u) 2 = lam * u 2 := by
      dsimp only [radialClamp, lam]; rw [hr_safe]; simp [BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · have hmax_c : max (|c_sc * u 0|) (|c_sc * u 1|) = 2 + lam * (M - 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
        dsimp only [c_sc, M]
        exact div_mul_cancel₀ _ hM_ne
      dsimp only [plTorusDist]
      rw [hrc0, hrc1, hrc2, hmax_c,
        show 2 + lam * (M - 2) - 2 = lam * (M - 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
        ← mul_max_of_nonneg _ _ hlam_nonneg]
      change lam * plTorusDist u = r_tgt
      dsimp only [lam]
      exact div_mul_cancel₀ _ hr_ne
    · intro hEq_r
      have hlam_one : lam = 1 := by dsimp only [lam]; rw [← hEq_r, div_self hr_ne]
      have hc_one : c_sc = 1 := by
        dsimp only [c_sc]; rw [hlam_one, show 2 + 1 * (M - 2) = M by ring, div_self hM_ne]
      ext i
      fin_cases i
      · change (radialClamp r_tgt u) 0 = u 0; rw [hrc0, hc_one, one_mul]
      · change (radialClamp r_tgt u) 1 = u 1; rw [hrc1, hc_one, one_mul]
      · change (radialClamp r_tgt u) 2 = u 2; rw [hrc2, hlam_one, one_mul]

  have hInt_Wcore_eq :
      interior W_core = {y : R3 | y ∈ W_core ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂} := by
    ext y
    constructor
    · intro hy_int
      have hy_core : y ∈ W_core := interior_subset hy_int
      rcases hy_core with ⟨hyW, hr1_le, hr2_le⟩
      have hu_sh : Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) := hMaps_Φcol hyW
      refine ⟨⟨hyW, hr1_le, hr2_le⟩, ?_, ?_⟩
      · rcases lt_or_eq_of_le hr1_le with hlt | heq
        · exact hlt
        · exfalso
          have hr1_lt_516 : r₁ < 5 / 16 := by linarith
          have hr1_gt_14 : (1 / 4 : ℝ) < r₁ := by linarith
          have hβ_eq : β_in (Φ_col y) = y :=
            (hCol_id y ⟨hyW, hr1_le, hr2_le⟩).1 (by linarith)
          have hcl_eq : radialClamp r₁ (Φ_col y) = Φ_col y :=
            (hClamp_props r₁ ⟨by linarith, by linarith⟩ (Φ_col y) hu_sh).2 heq.symm
          let g_in : ℝ → R3 := fun s => β_in (radialClamp s (Φ_col y))
          have hMaps_gin : Set.MapsTo (fun s => radialClamp s (Φ_col y))
              (Set.Icc (1 / 4 : ℝ) (5 / 16)) (plTorusShell (1 / 4) (5 / 16)) := by
            intro s ⟨hs1, hs2⟩
            have hd := (hClamp_props s ⟨hs1, by linarith⟩ (Φ_col y) hu_sh).1
            exact ⟨by linarith, by linarith⟩
          have hContOn_gin : ContinuousOn g_in (Set.Icc (1 / 4 : ℝ) (5 / 16)) :=
            hCont_βin.comp (hCont_clamp_s (Φ_col y)).continuousOn hMaps_gin
          have hContAt_gin : ContinuousAt g_in r₁ :=
            hContOn_gin.continuousAt (Icc_mem_nhds hr1_gt_14 hr1_lt_516)
          have hNhds : g_in ⁻¹' (interior W_core) ∈ nhds r₁ := by
            refine hContAt_gin.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
            dsimp [g_in]; rw [hcl_eq, hβ_eq]; exact hy_int
          obtain ⟨ε_s, hε_pos, hBall_s⟩ := Metric.mem_nhds_iff.mp hNhds
          let s₀ : ℝ := max (1 / 4) (r₁ - ε_s / 2)
          have hs₀_lo : 1 / 4 ≤ s₀ := le_max_left _ _
          have hs₀_lt : s₀ < r₁ := max_lt hr1_gt_14 (by linarith)
          have hs₀_ball : s₀ ∈ Metric.ball r₁ ε_s := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
            linarith [le_max_right (1 / 4) (r₁ - ε_s / 2)]
          have hgs₀_core : g_in s₀ ∈ W_core := interior_subset (hBall_s hs₀_ball)
          have hs₀_Icc : s₀ ∈ Set.Icc (1 / 4 : ℝ) (5 / 16) := ⟨hs₀_lo, by linarith⟩
          have hv₀_sh : radialClamp s₀ (Φ_col y) ∈ plTorusShell (1 / 4) (5 / 16) := hMaps_gin hs₀_Icc
          have hd_s₀ : plTorusDist (Φ_col (g_in s₀)) = s₀ := by
            dsimp [g_in]
            rw [hInv_βin _ hv₀_sh, (hClamp_props s₀ ⟨hs₀_lo, by linarith⟩ (Φ_col y) hu_sh).1]
          linarith [hgs₀_core.2.1]
      · rcases lt_or_eq_of_le hr2_le with hlt | heq
        · exact hlt
        · exfalso
          have hr2_gt_716 : (7 / 16 : ℝ) < r₂ := by linarith
          have hr2_lt_12 : r₂ < 1 / 2 := by linarith
          have hβ_eq : β_out (Φ_col y) = y :=
            (hCol_id y ⟨hyW, hr1_le, hr2_le⟩).2 (by linarith)
          have hcl_eq : radialClamp r₂ (Φ_col y) = Φ_col y :=
            (hClamp_props r₂ ⟨by linarith, by linarith⟩ (Φ_col y) hu_sh).2 heq
          let g_out : ℝ → R3 := fun s => β_out (radialClamp s (Φ_col y))
          have hMaps_gout : Set.MapsTo (fun s => radialClamp s (Φ_col y))
              (Set.Icc (7 / 16 : ℝ) (1 / 2)) (plTorusShell (7 / 16) (1 / 2)) := by
            intro s ⟨hs1, hs2⟩
            have hd := (hClamp_props s ⟨by linarith, hs2⟩ (Φ_col y) hu_sh).1
            exact ⟨by linarith, by linarith⟩
          have hContOn_gout : ContinuousOn g_out (Set.Icc (7 / 16 : ℝ) (1 / 2)) :=
            hCont_βout.comp (hCont_clamp_s (Φ_col y)).continuousOn hMaps_gout
          have hContAt_gout : ContinuousAt g_out r₂ :=
            hContOn_gout.continuousAt (Icc_mem_nhds hr2_gt_716 hr2_lt_12)
          have hNhds : g_out ⁻¹' (interior W_core) ∈ nhds r₂ := by
            refine hContAt_gout.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
            dsimp [g_out]; rw [hcl_eq, hβ_eq]; exact hy_int
          obtain ⟨ε_s, hε_pos, hBall_s⟩ := Metric.mem_nhds_iff.mp hNhds
          let s₀ : ℝ := min (1 / 2) (r₂ + ε_s / 2)
          have hs₀_hi : s₀ ≤ 1 / 2 := min_le_left _ _
          have hs₀_gt : r₂ < s₀ := lt_min hr2_lt_12 (by linarith)
          have hs₀_ball : s₀ ∈ Metric.ball r₂ ε_s := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            linarith [min_le_right (1 / 2) (r₂ + ε_s / 2)]
          have hgs₀_core : g_out s₀ ∈ W_core := interior_subset (hBall_s hs₀_ball)
          have hs₀_Icc : s₀ ∈ Set.Icc (7 / 16 : ℝ) (1 / 2) := ⟨by linarith, hs₀_hi⟩
          have hu₀_sh : radialClamp s₀ (Φ_col y) ∈ plTorusShell (7 / 16) (1 / 2) := hMaps_gout hs₀_Icc
          have hd_s₀ : plTorusDist (Φ_col (g_out s₀)) = s₀ := by
            dsimp [g_out]
            rw [hInv_βout _ hu₀_sh, (hClamp_props s₀ ⟨by linarith, hs₀_hi⟩ (Φ_col y) hu_sh).1]
          linarith [hgs₀_core.2.2]
    · rintro ⟨hy_core, hr1_lt, hr2_lt⟩
      let U_core : Set R3 := (O_in \ N_in) ∩ (fun z : R3 => plTorusDist (Φ_col z)) ⁻¹' Set.Ioo r₁ r₂
      have hOpen_Ucore : IsOpen U_core :=
        (hCont_rΦ.mono hOinNin_sub_W).isOpen_inter_preimage hOpen_OinNin isOpen_Ioo
      have hSub_Ucore : U_core ⊆ W_core := by
        rintro z ⟨hzO, hz1, hz2⟩
        exact ⟨hOinNin_sub_W hzO, le_of_lt hz1, le_of_lt hz2⟩
      exact interior_maximal hSub_Ucore hOpen_Ucore ⟨hWcore_sub_OinNin hy_core, hr1_lt, hr2_lt⟩

  have hSlit_eq : ∀ y ∈ M_K \ interior M_K,
      r₁ < plTorusDist (Φ_col y) → plTorusDist (Φ_col y) < r₂ →
      y ∈ interior W_core ∧ Ψ_K y = 1 / 2 := by
    intro y ⟨⟨hy_core, hΨ_ge⟩, hy_not_int⟩ hr1_lt hr2_lt
    have hy_int_core : y ∈ interior W_core := by
      rw [hInt_Wcore_eq]; exact ⟨hy_core, hr1_lt, hr2_lt⟩
    refine ⟨hy_int_core, ?_⟩
    rcases lt_or_eq_of_le hΨ_ge with hgt | heq
    · exfalso
      let V_gt : Set R3 := (interior W_core) ∩ Ψ_K ⁻¹' Set.Ioi (1 / 2 : ℝ)
      have hOpen_Vgt : IsOpen V_gt :=
        (hCont_Ψ.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Ioi
      have hSub_Vgt : V_gt ⊆ M_K := fun z ⟨hz_int, hz_gt⟩ => ⟨interior_subset hz_int, le_of_lt hz_gt⟩
      exact hy_not_int (interior_maximal hSub_Vgt hOpen_Vgt ⟨hy_int_core, hgt⟩)
    · exact heq.symm

  let U_win : Set R3 := (O_in \ N_in) ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Ioo r₁' r₂'
  have hOpen_Uwin : IsOpen U_win :=
    (hCont_rΦ.mono hOinNin_sub_W).isOpen_inter_preimage hOpen_OinNin isOpen_Ioo
  have hUwin_sub_Wcore : U_win ⊆ W_core := by
    rintro y ⟨hyO, hr1', hr2'⟩
    exact ⟨hOinNin_sub_W hyO, le_of_lt (lt_trans hr₁_r₁' hr1'), le_of_lt (lt_trans hr2' hr₂'_r₂)⟩

  let U_34 : Set R3 := U_win ∩ Ψ_K ⁻¹' Set.Iio (3 / 4 : ℝ)
  have hOpen_U34 : IsOpen U_34 :=
    (hCont_Ψ.mono hUwin_sub_Wcore).isOpen_inter_preimage hOpen_Uwin isOpen_Iio
  have hU34_sub_dom : U_34 ⊆ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} :=
    fun y ⟨hy_win, hlt⟩ => ⟨hUwin_sub_Wcore hy_win, le_of_lt hlt⟩

  let O_Bp : Set R3 := U_34 ∩ Φ_bic ⁻¹' Set.Ioi (0 : ℝ)
  let O_Bm : Set R3 := U_34 ∩ Φ_bic ⁻¹' Set.Iio (0 : ℝ)
  have hOpen_Bp : IsOpen O_Bp :=
    (hCont_bic.mono hU34_sub_dom).isOpen_inter_preimage hOpen_U34 isOpen_Ioi
  have hOpen_Bm : IsOpen O_Bm :=
    (hCont_bic.mono hU34_sub_dom).isOpen_inter_preimage hOpen_U34 isOpen_Iio

  have hWin_Bp : O_Bp ∩ (M_K \ interior M_K) =
      {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = 1 / 2 ∧
        r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} := by
    ext y
    constructor
    · rintro ⟨⟨⟨hy_win, hΨ_lt⟩, hΦ_pos⟩, hy_bdry⟩
      have hy_core : y ∈ W_core := hUwin_sub_Wcore hy_win
      have hΨ_eq : Ψ_K y = 1 / 2 :=
        (hSlit_eq y hy_bdry (lt_trans hr₁_r₁' hy_win.2.1) (lt_trans hy_win.2.2 hr₂'_r₂)).2
      have hAbs : |Φ_bic y| = 1 / 2 := by
        rw [hAbs_bic y hy_core (le_of_lt hΨ_lt), hΨ_eq]
      have hΦ_eq : Φ_bic y = 1 / 2 := by
        rwa [abs_of_pos (show 0 < Φ_bic y from hΦ_pos)] at hAbs
      exact ⟨hy_core, le_of_lt hΨ_lt, hΦ_eq, hy_win.2.1, hy_win.2.2⟩
    · rintro ⟨hy_core, hΨ_le, hΦ_eq, hr1', hr2'⟩
      have hΨ_eq : Ψ_K y = 1 / 2 := by
        rw [← hAbs_bic y hy_core hΨ_le, hΦ_eq]; norm_num
      refine ⟨⟨⟨⟨hWcore_sub_OinNin hy_core, hr1', hr2'⟩,
        show Ψ_K y < 3 / 4 by linarith⟩,
        show 0 < Φ_bic y by linarith⟩,
        hSheet_bdry y hy_core hΨ_eq⟩

  have hWin_Bm : O_Bm ∩ (M_K \ interior M_K) =
      {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -(1 / 2) ∧
        r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} := by
    ext y
    constructor
    · rintro ⟨⟨⟨hy_win, hΨ_lt⟩, hΦ_neg⟩, hy_bdry⟩
      have hy_core : y ∈ W_core := hUwin_sub_Wcore hy_win
      have hΨ_eq : Ψ_K y = 1 / 2 :=
        (hSlit_eq y hy_bdry (lt_trans hr₁_r₁' hy_win.2.1) (lt_trans hy_win.2.2 hr₂'_r₂)).2
      have hAbs : |Φ_bic y| = 1 / 2 := by
        rw [hAbs_bic y hy_core (le_of_lt hΨ_lt), hΨ_eq]
      have hΦ_eq : Φ_bic y = -(1 / 2) := by
        rw [abs_of_neg (show Φ_bic y < 0 from hΦ_neg)] at hAbs
        linarith
      exact ⟨hy_core, le_of_lt hΨ_lt, hΦ_eq, hy_win.2.1, hy_win.2.2⟩
    · rintro ⟨hy_core, hΨ_le, hΦ_eq, hr1', hr2'⟩
      have hΨ_eq : Ψ_K y = 1 / 2 := by
        rw [← hAbs_bic y hy_core hΨ_le, hΦ_eq]; norm_num
      refine ⟨⟨⟨⟨hWcore_sub_OinNin hy_core, hr1', hr2'⟩,
        show Ψ_K y < 3 / 4 by linarith⟩,
        show Φ_bic y < 0 by linarith⟩,
        hSheet_bdry y hy_core hΨ_eq⟩

  
  
  
  refine ⟨hInt_Wcore_eq, hSheet_bdry, ⟨O_Bp, O_Bm, hOpen_Bp, hOpen_Bm, hWin_Bp, hWin_Bm⟩, ?_⟩
  intro y₀ hy₀_bdry hr₁_lt_y₀ hr₂_gt_y₀
  obtain ⟨hy₀_int, hy₀_psi⟩ := hSlit_eq y₀ hy₀_bdry hr₁_lt_y₀ hr₂_gt_y₀
  obtain ⟨ξ₀, ρ, hξ₀_ne, hρ_pos, hBall_int, hSlope⟩ := hRay_local y₀ hy₀_int hy₀_psi
  have hBall_W : Metric.ball y₀ ρ ⊆ W_core := Set.Subset.trans hBall_int interior_subset

  have hFrame : ∃ i_star j₁ j₂ : Fin 3,
      ξ₀ i_star ≠ 0 ∧ i_star ≠ j₁ ∧ i_star ≠ j₂ ∧ j₁ ≠ j₂ ∧
      ∀ k : Fin 3, k = i_star ∨ k = j₁ ∨ k = j₂ := by
    by_cases h0 : ξ₀ 0 ≠ 0
    · refine ⟨0, 1, 2, h0, by decide, by decide, by decide, fun k => by fin_cases k <;> simp⟩
    · by_cases h1 : ξ₀ 1 ≠ 0
      · refine ⟨1, 0, 2, h1, by decide, by decide, by decide, fun k => by fin_cases k <;> simp⟩
      · have h2 : ξ₀ 2 ≠ 0 := by
          intro h2_eq
          push_neg at h0 h1
          apply hξ₀_ne
          ext k
          fin_cases k
          · exact h0
          · exact h1
          · exact h2_eq
        refine ⟨2, 0, 1, h2, by decide, by decide, by decide, fun k => by fin_cases k <;> simp⟩
  obtain ⟨i_star, j₁, j₂, hξ_is, his_j1, his_j2, hj1_j2, hCover3⟩ := hFrame

  let unitVec : Fin 3 → R3 := fun j => WithLp.toLp 2 (fun k : Fin 3 => if k = j then (1 : ℝ) else 0)
  have hNorm_unit : ∀ j : Fin 3, ‖unitVec j‖ = 1 := by
    intro j
    have hsq : ‖unitVec j‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (unitVec j), Fin.sum_univ_three]
      fin_cases j <;> simp [unitVec]
    have hnn : 0 ≤ ‖unitVec j‖ := norm_nonneg _
    nlinarith
  let e₁ : R3 := unitVec j₁
  let e₂ : R3 := unitVec j₂
  have hNorm_e₁ : ‖e₁‖ = 1 := hNorm_unit j₁
  have hNorm_e₂ : ‖e₂‖ = 1 := hNorm_unit j₂

  have hNorm_ξ : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ₀_ne
  have hNorm_ξ_ne : ‖ξ₀‖ ≠ 0 := ne_of_gt hNorm_ξ
  let η : ℝ := ρ / (4 * ‖ξ₀‖)
  have hη_pos : 0 < η := div_pos hρ_pos (by positivity)
  have hη_ne : η ≠ 0 := ne_of_gt hη_pos
  have hη_mul : η * ‖ξ₀‖ = ρ / 4 := by
    dsimp only [η]
    field_simp [hNorm_ξ_ne]
  let κ : ℝ := η / 10
  have hκ_pos : 0 < κ := div_pos hη_pos (by norm_num)
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ_pos

  let y_minus : R3 := y₀ - η • ξ₀
  let y_plus : R3 := y₀ + η • ξ₀
  have hy₀_ball : y₀ ∈ Metric.ball y₀ ρ := Metric.mem_ball_self hρ_pos
  have hy_minus_ball : y_minus ∈ Metric.ball y₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y_minus - y₀ = -(η • ξ₀) := by dsimp [y_minus]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos), hη_mul]
    linarith
  have hy_plus_ball : y_plus ∈ Metric.ball y₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y_plus - y₀ = η • ξ₀ := by dsimp [y_plus]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos), hη_mul]
    linarith

  have hΨ_minus : Ψ_K y_minus ≤ 1 / 2 - (3 / 10 : ℝ) * η := by
    have heq : y_minus + η • ξ₀ = y₀ := by dsimp [y_minus]; abel
    have h := hSlope y_minus hy_minus_ball η (le_of_lt hη_pos) (by rw [heq]; exact hy₀_ball)
    rw [heq, hy₀_psi] at h
    linarith
  have hΨ_plus : 1 / 2 + (3 / 10 : ℝ) * η ≤ Ψ_K y_plus := by
    have h := hSlope y₀ hy₀_ball η (le_of_lt hη_pos) hy_plus_ball
    rw [hy₀_psi] at h
    linarith

  have hContAt_minus : ContinuousAt Ψ_K y_minus :=
    hCont_Ψ.continuousAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy_minus_ball) hBall_W)
  have hContAt_plus : ContinuousAt Ψ_K y_plus :=
    hCont_Ψ.continuousAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy_plus_ball) hBall_W)

  obtain ⟨r_m, hr_m_pos, hr_m_spec⟩ := Metric.continuousAt_iff.mp hContAt_minus κ hκ_pos
  obtain ⟨r_p, hr_p_pos, hr_p_spec⟩ := Metric.continuousAt_iff.mp hContAt_plus κ hκ_pos

  let δ : ℝ := (1 / 4 : ℝ) * min ρ (min r_m r_p)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hm1 : 0 < min r_m r_p := lt_min hr_m_pos hr_p_pos
    have hm2 : 0 < min ρ (min r_m r_p) := lt_min hρ_pos hm1
    linarith
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
  have hδ_le_ρ : δ ≤ ρ / 4 := by
    dsimp only [δ]
    linarith [min_le_left ρ (min r_m r_p)]
  have hδ_le_rm : 2 * δ < r_m := by
    have h1 : min ρ (min r_m r_p) ≤ r_m := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp only [δ]
    linarith
  have hδ_le_rp : 2 * δ < r_p := by
    have h1 : min ρ (min r_m r_p) ≤ r_p := le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp only [δ]
    linarith

  let L_prism : R3 →ₗ[ℝ] R3 := {
    toFun := fun x => (δ * x 0) • e₁ + (δ * x 1) • e₂ + (η * x 2) • ξ₀
    map_add' := fun x y => by
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    map_smul' := fun r x => by
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  }
  let L_prism_inv : R3 →ₗ[ℝ] R3 := {
    toFun := fun v => BraidClosure.mkR3
      ((v j₁ - (v i_star / ξ₀ i_star) * ξ₀ j₁) / δ)
      ((v j₂ - (v i_star / ξ₀ i_star) * ξ₀ j₂) / δ)
      ((v i_star / ξ₀ i_star) / η)
    map_add' := fun u v => by
      ext k; fin_cases k <;> simp [BraidClosure.mkR3, PiLp.add_apply] <;> ring
    map_smul' := fun r v => by
      ext k; fin_cases k <;> simp [BraidClosure.mkR3, PiLp.smul_apply] <;> ring
  }

  have hLin_left : ∀ x : R3, L_prism_inv (L_prism x) = x := by
    intro x
    have his : (L_prism x) i_star = η * x 2 * ξ₀ i_star := by
      change ((δ * x 0) • e₁ + (δ * x 1) • e₂ + (η * x 2) • ξ₀) i_star = _
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₁, e₂, unitVec]
      simp [his_j1, his_j2]
    have hj1 : (L_prism x) j₁ = δ * x 0 + η * x 2 * ξ₀ j₁ := by
      change ((δ * x 0) • e₁ + (δ * x 1) • e₂ + (η * x 2) • ξ₀) j₁ = _
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₁, e₂, unitVec]
      simp [hj1_j2]
    have hj2 : (L_prism x) j₂ = δ * x 1 + η * x 2 * ξ₀ j₂ := by
      change ((δ * x 0) • e₁ + (δ * x 1) • e₂ + (η * x 2) • ξ₀) j₂ = _
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₁, e₂, unitVec]
      simp [Ne.symm hj1_j2]
    ext k
    fin_cases k
    · change (L_prism_inv (L_prism x)) 0 = x 0
      simp [L_prism_inv, BraidClosure.mkR3]
      rw [his, hj1]
      field_simp [hξ_is, hδ_ne]
      ring
    · change (L_prism_inv (L_prism x)) 1 = x 1
      simp [L_prism_inv, BraidClosure.mkR3]
      rw [his, hj2]
      field_simp [hξ_is, hδ_ne]
      ring
    · change (L_prism_inv (L_prism x)) 2 = x 2
      simp [L_prism_inv, BraidClosure.mkR3]
      rw [his]
      field_simp [hξ_is, hη_ne]

  have hLin_right : ∀ v : R3, L_prism (L_prism_inv v) = v := by
    intro v
    have hc0 : (L_prism_inv v) 0 = (v j₁ - (v i_star / ξ₀ i_star) * ξ₀ j₁) / δ := by
      simp [L_prism_inv, BraidClosure.mkR3]
    have hc1 : (L_prism_inv v) 1 = (v j₂ - (v i_star / ξ₀ i_star) * ξ₀ j₂) / δ := by
      simp [L_prism_inv, BraidClosure.mkR3]
    have hc2 : (L_prism_inv v) 2 = (v i_star / ξ₀ i_star) / η := by
      simp [L_prism_inv, BraidClosure.mkR3]
    ext k
    change ((δ * (L_prism_inv v) 0) • e₁ + (δ * (L_prism_inv v) 1) • e₂ +
      (η * (L_prism_inv v) 2) • ξ₀) k = v k
    rw [hc0, hc1, hc2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₁, e₂, unitVec]
    rcases hCover3 k with rfl | rfl | rfl
    · simp [his_j1, his_j2]
      field_simp [hξ_is, hη_ne]
    · simp [hj1_j2]
      field_simp [hξ_is, hδ_ne, hη_ne]
      ring
    · simp [Ne.symm hj1_j2]
      field_simp [hξ_is, hδ_ne, hη_ne]
      ring

  let A_prism : R3 →ᵃ[ℝ] R3 := L_prism.toAffineMap + AffineMap.const ℝ R3 y₀
  let A_prism_inv : R3 →ᵃ[ℝ] R3 := L_prism_inv.toAffineMap - AffineMap.const ℝ R3 (L_prism_inv y₀)
  have hAprism_apply : ∀ x : R3, A_prism x = L_prism x + y₀ := fun _ => rfl
  have hAprism_inv_apply : ∀ y : R3, A_prism_inv y = L_prism_inv (y - y₀) := by
    intro y
    change L_prism_inv y - L_prism_inv y₀ = L_prism_inv (y - y₀)
    exact (L_prism_inv.map_sub y y₀).symm
  have hAff_left : ∀ x : R3, A_prism_inv (A_prism x) = x := by
    intro x
    rw [hAprism_apply, hAprism_inv_apply, add_sub_cancel_right, hLin_left]
  have hAff_right : ∀ y : R3, A_prism (A_prism_inv y) = y := by
    intro y
    rw [hAprism_inv_apply, hAprism_apply, hLin_right, sub_add_cancel]

  have hPrism_ball : ∀ x ∈ closedCube3 1, A_prism x ∈ Metric.ball y₀ ρ := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm, hAprism_apply, add_sub_cancel_right]
    change ‖(δ * x 0) • e₁ + (δ * x 1) • e₂ + (η * x 2) • ξ₀‖ < ρ
    have h0 : ‖(δ * x 0) • e₁‖ ≤ δ := by
      rw [norm_smul, hNorm_e₁, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
      exact mul_le_of_le_one_right (le_of_lt hδ_pos) (hx 0)
    have h1 : ‖(δ * x 1) • e₂‖ ≤ δ := by
      rw [norm_smul, hNorm_e₂, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
      exact mul_le_of_le_one_right (le_of_lt hδ_pos) (hx 1)
    have h2 : ‖(η * x 2) • ξ₀‖ ≤ ρ / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hη_pos, mul_right_comm, hη_mul]
      exact mul_le_of_le_one_right (by linarith) (hx 2)
    have htri : ‖(δ * x 0) • e₁ + (δ * x 1) • e₂ + (η * x 2) • ξ₀‖ ≤
        ‖(δ * x 0) • e₁‖ + ‖(δ * x 1) • e₂‖ + ‖(η * x 2) • ξ₀‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    linarith

  have hPrism_bot : ∀ x ∈ closedCube3 1, x 2 = -1 → Ψ_K (A_prism x) < 1 / 2 - κ := by
    intro x hx hx2
    have hdist : dist (A_prism x) y_minus < r_m := by
      rw [dist_eq_norm]
      have hdiff : A_prism x - y_minus = (δ * x 0) • e₁ + (δ * x 1) • e₂ := by
        rw [hAprism_apply]
        dsimp [L_prism, y_minus]
        rw [hx2]
        ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdiff]
      have h0 : ‖(δ * x 0) • e₁‖ ≤ δ := by
        rw [norm_smul, hNorm_e₁, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
        exact mul_le_of_le_one_right (le_of_lt hδ_pos) (hx 0)
      have h1 : ‖(δ * x 1) • e₂‖ ≤ δ := by
        rw [norm_smul, hNorm_e₂, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
        exact mul_le_of_le_one_right (le_of_lt hδ_pos) (hx 1)
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    have hclose : |Ψ_K (A_prism x) - Ψ_K y_minus| < κ := by
      simpa only [Real.dist_eq] using hr_m_spec hdist
    have hhi := (abs_lt.mp hclose).2
    dsimp only [κ] at hhi ⊢
    linarith

  have hPrism_top : ∀ x ∈ closedCube3 1, x 2 = 1 → 1 / 2 + κ < Ψ_K (A_prism x) := by
    intro x hx hx2
    have hdist : dist (A_prism x) y_plus < r_p := by
      rw [dist_eq_norm]
      have hdiff : A_prism x - y_plus = (δ * x 0) • e₁ + (δ * x 1) • e₂ := by
        rw [hAprism_apply]
        dsimp [L_prism, y_plus]
        rw [hx2]
        ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdiff]
      have h0 : ‖(δ * x 0) • e₁‖ ≤ δ := by
        rw [norm_smul, hNorm_e₁, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
        exact mul_le_of_le_one_right (le_of_lt hδ_pos) (hx 0)
      have h1 : ‖(δ * x 1) • e₂‖ ≤ δ := by
        rw [norm_smul, hNorm_e₂, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
        exact mul_le_of_le_one_right (le_of_lt hδ_pos) (hx 1)
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    have hclose : |Ψ_K (A_prism x) - Ψ_K y_plus| < κ := by
      simpa only [Real.dist_eq] using hr_p_spec hdist
    have hlo := (abs_lt.mp hclose).1
    dsimp only [κ] at hlo ⊢
    linarith

  let b₀ : R3 := BraidClosure.mkR3 1 0 0
  let b₁ : R3 := BraidClosure.mkR3 0 1 0
  let b₂ : R3 := BraidClosure.mkR3 0 0 1
  let cube1Cell : PolyCell3 := [(b₀, 1), (-b₀, 1), (b₁, 1), (-b₁, 1), (b₂, 1), (-b₂, 1)]

  have hCube1Cell_set : polyCellSet cube1Cell = closedCube3 1 := by
    ext x
    simp only [polyCellSet, cube1Cell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, closedCube3]
    have hb0 : inner ℝ b₀ x = x 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [b₀, BraidClosure.mkR3]
    have hb1 : inner ℝ b₁ x = x 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [b₁, BraidClosure.mkR3]
    have hb2 : inner ℝ b₂ x = x 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [b₂, BraidClosure.mkR3]
    rw [inner_neg_left, inner_neg_left, inner_neg_left, hb0, hb1, hb2]
    constructor
    · rintro ⟨h0p, h0m, h1p, h1m, h2p, h2m⟩ i
      fin_cases i
      · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, h0p⟩
      · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith, h1p⟩
      · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, h2p⟩
    · intro hx
      have h0 := abs_le.mp (hx 0)
      have h1 := abs_le.mp (hx 1)
      have h2 := abs_le.mp (hx 2)
      exact ⟨h0.2, by linarith, h1.2, by linarith, h2.2, by linarith⟩

  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have h0_int_cube1 : (0 : R3) ∈ interior (closedCube3 1) := by
    have hSub1 : openCube3 1 ⊆ closedCube3 1 := fun _ hx i => le_of_lt (hx i)
    refine interior_maximal hSub1 hOpenCube1 ?_
    intro i; simp

  have hPart_cube1 : IsPolyCellPartition (closedCube3 1) [cube1Cell] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hCube1Cell_set]
      exact ⟨0, h0_int_cube1⟩
    · intro i j hne
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact False.elim (hne (Fin.ext (by omega)))
    · ext x
      simp [hCube1Cell_set]

  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi := hx i
      have h0 := abs_nonneg (x i)
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hs0 := hsq 0; have hs1 := hsq 1; have hs2 := hsq 2
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  let P : Set R3 := A_prism '' closedCube3 1
  have hCont_Aprism : Continuous A_prism :=
    AffineMap.continuous_of_finiteDimensional A_prism
  have hCont_Aprism_inv : Continuous A_prism_inv :=
    AffineMap.continuous_of_finiteDimensional A_prism_inv
  have hComp_P : IsCompact P := hComp_cube1.image hCont_Aprism
  have hP_eq_pre : P = A_prism_inv ⁻¹' closedCube3 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_preimage, hAff_left]
      exact hx
    · intro hy
      exact ⟨A_prism_inv y, hy, hAff_right y⟩

  let pullbackPlane : R3 × ℝ → R3 × ℝ := fun p =>
    (LinearMap.adjoint L_prism_inv p.1, p.2 + inner ℝ p.1 (L_prism_inv y₀))
  let prismCell : PolyCell3 := cube1Cell.map pullbackPlane

  have hPrismCell_set : polyCellSet prismCell = P := by
    rw [hP_eq_pre, ← hCube1Cell_set]
    ext y
    simp only [polyCellSet, prismCell, List.mem_map, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h p hp
      have hp' := h (pullbackPlane p) ⟨p, hp, rfl⟩
      dsimp only [pullbackPlane] at hp'
      rw [LinearMap.adjoint_inner_left L_prism_inv y p.1] at hp'
      rw [hAprism_inv_apply, L_prism_inv.map_sub, inner_sub_right]
      linarith
    · rintro h _ ⟨p, hp, rfl⟩
      dsimp only [pullbackPlane]
      rw [LinearMap.adjoint_inner_left L_prism_inv y p.1]
      have hp' := h p hp
      rw [hAprism_inv_apply, L_prism_inv.map_sub, inner_sub_right] at hp'
      linarith

  have hy₀_int_P : y₀ ∈ interior P := by
    have hOpen_pre : IsOpen (A_prism_inv ⁻¹' openCube3 1) :=
      hOpenCube1.preimage hCont_Aprism_inv
    have hSub_pre : A_prism_inv ⁻¹' openCube3 1 ⊆ P := by
      rw [hP_eq_pre]
      exact fun y hy i => le_of_lt (hy i)
    refine interior_maximal hSub_pre hOpen_pre ?_
    rw [Set.mem_preimage, hAprism_inv_apply, sub_self, L_prism_inv.map_zero]
    intro i; simp

  have hPart_P : IsPolyCellPartition P [prismCell] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hPrismCell_set]
      exact ⟨y₀, hy₀_int_P⟩
    · intro i j hne
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact False.elim (hne (Fin.ext (by omega)))
    · ext y
      simp [hPrismCell_set]

  have hP_sub_ball : P ⊆ Metric.ball y₀ ρ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hPrism_ball x hx
  have hP_sub_Wcore : P ⊆ W_core := Set.Subset.trans hP_sub_ball hBall_W

  let G : R3 → R3 := fun y =>
    BraidClosure.mkR3 ((A_prism_inv y) 0) ((A_prism_inv y) 1) ((Ψ_K y - 1 / 2) / κ)

  have hCont_G_Wcore : ContinuousOn G W_core := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    fin_cases i <;> dsimp [G, BraidClosure.mkR3]
    · exact ((hCont_coord 0).comp hCont_Aprism_inv).continuousOn
    · exact ((hCont_coord 1).comp hCont_Aprism_inv).continuousOn
    · exact (hCont_Ψ.sub continuousOn_const).div_const κ

  have hPA_G_Wcore : IsPiecewiseAffineMapOn W_core G := by
    refine ⟨hCont_G_Wcore, cells_core, hPart_core, ?_⟩
    intro H hH
    obtain ⟨w_H, d_H, hΨ_H⟩ := hAff_Ψ H hH
    let L_G : R3 →ₗ[ℝ] R3 := {
      toFun := fun y => BraidClosure.mkR3 ((L_prism_inv y) 0) ((L_prism_inv y) 1) (inner ℝ w_H y / κ)
      map_add' := fun u v => by
        ext k; fin_cases k
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3, inner_add_right]; ring
      map_smul' := fun r v => by
        ext k; fin_cases k
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3, inner_smul_right]; ring
    }
    let c_G : R3 := BraidClosure.mkR3 (-((L_prism_inv y₀) 0)) (-((L_prism_inv y₀) 1)) ((d_H - 1 / 2) / κ)
    refine ⟨L_G.toAffineMap + AffineMap.const ℝ R3 c_G, ?_⟩
    intro y hy
    ext k
    change (G y) k = (L_G y + c_G) k
    have hApr : A_prism_inv y = L_prism_inv y - L_prism_inv y₀ := by
      rw [hAprism_inv_apply, L_prism_inv.map_sub]
    fin_cases k
    · simp [G, L_G, c_G, BraidClosure.mkR3, hApr]
      ring
    · simp [G, L_G, c_G, BraidClosure.mkR3, hApr]
      ring
    · simp [G, L_G, c_G, BraidClosure.mkR3, hΨ_H y hy]
      ring

  have hPA_G_P : IsPiecewiseAffineMapOn P G :=
    hPAOpen.2.2.1 W_core P [prismCell] G hPA_G_Wcore hP_sub_Wcore hPart_P

  have hInj_G_P : Set.InjOn G P := by
    rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩ hEq
    have h0 : x₁ 0 = x₂ 0 := by
      have h := congr_arg (fun z : R3 => z 0) hEq
      simpa [G, BraidClosure.mkR3, hAff_left] using h
    have h1 : x₁ 1 = x₂ 1 := by
      have h := congr_arg (fun z : R3 => z 1) hEq
      simpa [G, BraidClosure.mkR3, hAff_left] using h
    have hΨ_eq : Ψ_K (A_prism x₁) = Ψ_K (A_prism x₂) := by
      have h := congr_arg (fun z : R3 => z 2) hEq
      dsimp [G, BraidClosure.mkR3] at h
      have h' := (div_left_inj' hκ_ne).mp h
      linarith
    have hdiff : ∀ a b : R3, a 0 = b 0 → a 1 = b 1 →
        A_prism a + (η * (b 2 - a 2)) • ξ₀ = A_prism b := by
      intro a b ha0 ha1
      rw [hAprism_apply, hAprism_apply]
      dsimp [L_prism]
      rw [ha0, ha1]
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : x₁ 2 = x₂ 2 := by
      rcases le_total (x₁ 2) (x₂ 2) with hle | hle
      · have hτ : 0 ≤ η * (x₂ 2 - x₁ 2) := mul_nonneg (le_of_lt hη_pos) (sub_nonneg.mpr hle)
        have hstep := hdiff x₁ x₂ h0 h1
        have hmon := hSlope (A_prism x₁) (hPrism_ball x₁ hx₁) (η * (x₂ 2 - x₁ 2)) hτ
          (by rw [hstep]; exact hPrism_ball x₂ hx₂)
        rw [hstep, hΨ_eq, sub_self] at hmon
        have hle0 : η * (x₂ 2 - x₁ 2) ≤ 0 := by linarith
        have hsub0 : x₂ 2 - x₁ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle0 hη_pos
        linarith
      · have hτ : 0 ≤ η * (x₁ 2 - x₂ 2) := mul_nonneg (le_of_lt hη_pos) (sub_nonneg.mpr hle)
        have hstep := hdiff x₂ x₁ h0.symm h1.symm
        have hmon := hSlope (A_prism x₂) (hPrism_ball x₂ hx₂) (η * (x₁ 2 - x₂ 2)) hτ
          (by rw [hstep]; exact hPrism_ball x₁ hx₁)
        rw [hstep, ← hΨ_eq, sub_self] at hmon
        have hle0 : η * (x₁ 2 - x₂ 2) ≤ 0 := by linarith
        have hsub0 : x₁ 2 - x₂ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle0 hη_pos
        linarith
    have hx_eq : x₁ = x₂ := by
      ext k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    rw [hx_eq]

  have hCube_sub_GP : closedCube3 1 ⊆ G '' P := by
    intro x hx
    let γ_x : ℝ → R3 := fun t => A_prism (BraidClosure.mkR3 (x 0) (x 1) t)
    have hCont_γx : Continuous γ_x :=
      hCont_Aprism.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun i => by fin_cases i <;> dsimp [BraidClosure.mkR3] <;> fun_prop))
    have hMk_cube : ∀ t ∈ Set.Icc (-1 : ℝ) 1, BraidClosure.mkR3 (x 0) (x 1) t ∈ closedCube3 1 := by
      intro t ht i
      fin_cases i <;> simp [BraidClosure.mkR3]
      · exact hx 0
      · exact hx 1
      · exact abs_le.mpr ht
    have hMaps_γx : Set.MapsTo γ_x (Set.Icc (-1 : ℝ) 1) W_core :=
      fun t ht => hP_sub_Wcore ⟨BraidClosure.mkR3 (x 0) (x 1) t, hMk_cube t ht, rfl⟩
    let h_x : ℝ → ℝ := fun t => (Ψ_K (γ_x t) - 1 / 2) / κ
    have hCont_hx : ContinuousOn h_x (Set.Icc (-1 : ℝ) 1) :=
      ((hCont_Ψ.comp hCont_γx.continuousOn hMaps_γx).sub continuousOn_const).div_const κ
    have h_bot : h_x (-1) < -1 := by
      have hlt := hPrism_bot (BraidClosure.mkR3 (x 0) (x 1) (-1))
        (hMk_cube (-1) ⟨le_rfl, by norm_num⟩) (by simp [BraidClosure.mkR3])
      dsimp only [h_x, γ_x]
      rw [div_lt_iff₀ hκ_pos]
      linarith
    have h_top : 1 < h_x 1 := by
      have hgt := hPrism_top (BraidClosure.mkR3 (x 0) (x 1) 1)
        (hMk_cube 1 ⟨by norm_num, le_rfl⟩) (by simp [BraidClosure.mkR3])
      dsimp only [h_x, γ_x]
      rw [lt_div_iff₀ hκ_pos]
      linarith
    have hx2_Icc : x 2 ∈ Set.Icc (h_x (-1)) (h_x 1) := by
      rcases abs_le.mp (hx 2) with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t_star, ht_star, ht_eq⟩ :=
      intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hCont_hx hx2_Icc
    refine ⟨γ_x t_star, ⟨BraidClosure.mkR3 (x 0) (x 1) t_star, hMk_cube t_star ht_star, rfl⟩, ?_⟩
    ext k
    fin_cases k
    · change (G (γ_x t_star)) 0 = x 0
      simp [G, γ_x, BraidClosure.mkR3, hAff_left]
    · change (G (γ_x t_star)) 1 = x 1
      simp [G, γ_x, BraidClosure.mkR3, hAff_left]
    · change (G (γ_x t_star)) 2 = x 2
      exact ht_eq

  obtain ⟨_, G_inv, hPL_GP⟩ := hPAOpen.1 P G hComp_P hPA_G_P hInj_G_P
  have hPA_Ginv : IsPiecewiseAffineMapOn (G '' P) G_inv := hPL_GP.2.1
  have hMaps_Ginv : Set.MapsTo G_inv (G '' P) P := hPL_GP.2.2.2.1
  have hLeft_G : ∀ y ∈ P, G_inv (G y) = y := hPL_GP.2.2.2.2.1
  have hRight_G : ∀ z ∈ G '' P, G (G_inv z) = z := hPL_GP.2.2.2.2.2

  let φ : R3 → R3 := G_inv
  let U : Set R3 := φ '' closedCube3 1
  have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
    hPAOpen.2.2.1 (G '' P) (closedCube3 1) [cube1Cell] φ hPA_Ginv hCube_sub_GP hPart_cube1
  have hInj_φ : Set.InjOn φ (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = G (φ x₁) := (hRight_G x₁ (hCube_sub_GP hx₁)).symm
      _ = G (φ x₂) := by rw [hEq]
      _ = x₂ := hRight_G x₂ (hCube_sub_GP hx₂)

  obtain ⟨hOpen_φ_int, φ_inv, hPLHomeo_U⟩ :=
    hPAOpen.1 (closedCube3 1) φ hComp_cube1 hPA_φ hInj_φ

  have hy₀_P : y₀ ∈ P := by
    refine ⟨0, fun i => by simp, ?_⟩
    rw [hAprism_apply, L_prism.map_zero, zero_add]
  have hG_y₀ : G y₀ = 0 := by
    have h0 : A_prism_inv y₀ = 0 := by
      rw [hAprism_inv_apply, sub_self, L_prism_inv.map_zero]
    ext k
    fin_cases k <;> simp [G, BraidClosure.mkR3, h0, hy₀_psi]
  have hφ_0 : φ 0 = y₀ := by
    calc φ 0 = G_inv (G y₀) := by rw [hG_y₀]
      _ = y₀ := hLeft_G y₀ hy₀_P

  have hy₀_int_U : y₀ ∈ interior U := by
    have hSub : φ '' interior (closedCube3 1) ⊆ interior U :=
      interior_maximal (Set.image_mono interior_subset) hOpen_φ_int
    exact hSub ⟨0, h0_int_cube1, hφ_0⟩

  refine ⟨U, φ, φ_inv, hy₀_int_U, hPLHomeo_U, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨x, hx_cube, rfl⟩, ⟨_, hΨ_ge⟩⟩
    refine ⟨x, ⟨hx_cube, ?_⟩, rfl⟩
    have hx_eq : G (φ x) = x := hRight_G x (hCube_sub_GP hx_cube)
    have hx2 : x 2 = (Ψ_K (φ x) - 1 / 2) / κ := by
      have h := congr_arg (fun z : R3 => z 2) hx_eq
      simpa [G, BraidClosure.mkR3] using h.symm
    rw [hx2]
    exact div_nonneg (by linarith) (le_of_lt hκ_pos)
  · rintro ⟨x, ⟨hx_cube, hx2_nonneg⟩, rfl⟩
    refine ⟨⟨x, hx_cube, rfl⟩, hP_sub_Wcore (hMaps_Ginv (hCube_sub_GP hx_cube)), ?_⟩
    have hx_eq : G (φ x) = x := hRight_G x (hCube_sub_GP hx_cube)
    have hx2 : (Ψ_K (φ x) - 1 / 2) / κ = x 2 := by
      have h := congr_arg (fun z : R3 => z 2) hx_eq
      simpa [G, BraidClosure.mkR3] using h
    have hdiv_nn : 0 ≤ (Ψ_K (φ x) - 1 / 2) / κ := by linarith
    have hnum_nn : 0 ≤ Ψ_K (φ x) - 1 / 2 := by
      have hmul := mul_nonneg hdiv_nn (le_of_lt hκ_pos)
      rwa [div_mul_cancel₀ _ hκ_ne] at hmul
    linarith

