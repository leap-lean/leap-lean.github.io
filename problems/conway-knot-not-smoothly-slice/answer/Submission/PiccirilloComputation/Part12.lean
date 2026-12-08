import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Part02
import Submission.PiccirilloComputation.Part10
import Submission.PiccirilloComputation.Part11

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cpuc_ust_shf_horiz_attach_step : TrieAndFracSpec → UfForestSpec → BipartiteCobordismSpec → MatchingGenusSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool),
      IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
      CpucUstOrbitSpec crs cs →
      CpucUstOrbitSpec (crs ++ [c]) (cs ++ [s]) →
      CpucUstSurgerySpec crs →
      CpucUstSurgerySpec (crs ++ [c]) →
      CpucUstSmoothBridgeSpec crs c →
      CpucUstExtEvalSpec crs c →
      CpucUstDotLawSpec crs →
      CpucUstDotLawSpec (crs ++ [c]) →
      ∀ (v0 f0_prev v1 f1_prev : List Bool) (res : Bool) (b0 b1 outM : ℕ),
        IsCpucSubLabeling crs v0 f0_prev →
        IsCpucSubLabeling crs v1 f1_prev →
        leeHomGrading crs v1 = leeHomGrading crs v0 + 1 →
        let bPrev := subFrontier crs
        let crs' := crs ++ [c]
        let m := crs.length
        let M0 := cpucSubMatching crs v0
        let M1 := cpucSubMatching crs v1
        let sm0 := khSmoothCrossing bPrev M0 c res
        let sm1 := khSmoothCrossing bPrev M1 c res
        b0 < (1 <<< sm0.loops.length) →
        b1 < (1 <<< sm1.loops.length) →
        outM < (1 <<< (khCyclesOfMatchings (cpucSubMatching crs' (v0 ++ [res]))
          (cpucSubMatching crs' (v1 ++ [res]))).length) →
        let f0' := cpucUstExtLabel crs c v0 f0_prev res b0
        let f1' := cpucUstExtLabel crs c v1 f1_prev res b1
        cpucSubEdgeCoeff crs' (v0 ++ [res]) f0' (v1 ++ [res]) f1' m outM = 0 ∧
        ∀ r < m,
          horizAttachMap bPrev c res M0 M1
            (fun mF => if mF < (1 <<< (khCyclesOfMatchings M0 M1).length) then
              (cpucSubEdgeCoeff crs v0 f0_prev v1 f1_prev r mF : ℚ) else 0)
            b0 b1 outM =
          (cpucSubEdgeCoeff crs' (v0 ++ [res]) f0' (v1 ++ [res]) f1' r outM : ℚ) :=
by
  
  have h_headD_mem : ∀ (l : List ℕ), l ≠ [] → l.headD 0 ∈ l := by
    intro l hl
    cases l with
    | nil => exact absurd rfl hl
    | cons _ _ => exact List.mem_cons_self

  have h_hi4_facts : ∀ (f : ℕ → ℕ) (N : ℕ) (rB : Bool),
      (∀ j, f j = if rB then (if j = 0 ∨ j = 3 then N else N + 1) else (if j < 2 then N else N + 1)) →
      f 0 = N ∧ f 2 = N + 1 ∧
      (∀ j < 4, f j = N ∨ f j = N + 1) ∧
      (∀ j < 4, f (if rB then match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
                   else match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) = f j) ∧
      ((List.range 4).filter (fun j => Nat.beq (f j) N)).length = 2 ∧
      ((List.range 4).filter (fun j => Nat.beq (f j) (N + 1))).length = 2 := by
    intro f N rB hf
    have h4 : List.range 4 = [0, 1, 2, 3] := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf 0]; cases rB <;> simp
    · rw [hf 2]; cases rB <;> simp
    · intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        (rw [hf]; cases rB <;> simp)
    · intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        cases rB <;> simp [hf]
    · rw [h4]; cases rB <;> simp [List.filter_cons, hf, Nat.beq_eq]
    · rw [h4]; cases rB <;> simp [List.filter_cons, hf, Nat.beq_eq]

  have h_strict_sorted_eq : ∀ (l₁ l₂ : List ℕ),
      List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
      (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
    intro l₁ l₂ hpw1 hpw2 hmem
    induction l₁ generalizing l₂ with
    | nil =>
        cases l₂ with
        | nil => rfl
        | cons b bs => cases (hmem b).mpr List.mem_cons_self
    | cons a as ih =>
        cases l₂ with
        | nil => cases (hmem a).mp List.mem_cons_self
        | cons b bs =>
            rw [List.pairwise_cons] at hpw1 hpw2
            have hab : a = b := by
              have ha := (hmem a).mp List.mem_cons_self
              have hb := (hmem b).mpr List.mem_cons_self
              rcases List.mem_cons.mp ha with rfl | habs
              · rfl
              · rcases List.mem_cons.mp hb with rfl | hbas
                · rfl
                · have := hpw2.1 a habs; have := hpw1.1 b hbas; omega
            subst hab
            congr 1
            apply ih bs hpw1.2 hpw2.2
            intro x
            constructor
            · intro hx
              have hxa := hpw1.1 x hx
              rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxbs
              · omega
              · exact hxbs
            · intro hx
              have hxa := hpw2.1 x hx
              rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxas
              · omega
              · exact hxas

  have h_nodup_filter_len : ∀ {α : Type} [DecidableEq α] (L S : List α) (P : α → Bool),
      L.Nodup → S.Nodup → (∀ x, (x ∈ L ∧ P x = true) ↔ x ∈ S) →
      (L.filter P).length = S.length := by
    intro α _ L S P hL hS hmem
    have h1 : (L.filter P).Nodup := hL.filter P
    rw [← List.toFinset_card_of_nodup h1, ← List.toFinset_card_of_nodup hS]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, hmem]

  have h_range_single_sum : ∀ (N k : ℕ), k < N → ∀ (cVal : ℚ) (F : ℕ → ℚ),
      ((List.range N).map (fun x => (if x = k then cVal else 0) * F x)).sum = cVal * F k := by
    intro N
    induction N with
    | zero => intro _ hk; omega
    | succ n ih =>
        intro k hk cVal F
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | hEq
        · have hne : n ≠ k := by omega
          rw [ih k hkn, if_neg hne, zero_mul, add_zero]
        · rw [hEq]
          have hzero : ((List.range n).map (fun x => (if x = n then cVal else 0) * F x)).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hxn : x ≠ n := Nat.ne_of_lt (List.mem_range.mp hx)
            rw [if_neg hxn, zero_mul]
          rw [hzero, zero_add, if_pos rfl]

  have h_range_filter_add : ∀ (A B : ℕ) (P : ℕ → Bool),
      ((List.range (A + B)).filter P).length =
        ((List.range A).filter P).length + ((List.range B).filter (fun i => P (A + i))).length := by
    intro A B P
    rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
    rfl

  have h_card_filter_sum : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (P : α ⊕ β → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun a : α => P (Sum.inl a))).card +
        (Finset.univ.filter (fun b : β => P (Sum.inr b))).card := by
    intro α β _ _ _ _ P _
    have h_eq : (Finset.univ.filter P) =
        (Finset.univ.filter (fun a : α => P (Sum.inl a))).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter (fun b : β => P (Sum.inr b))).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      cases x <;> simp
    rw [h_eq, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp at hx1 hx2
    obtain ⟨a, _, rfl⟩ := hx1
    obtain ⟨b, _, hEq⟩ := hx2
    cases hEq

  have h_fin_filter_card : ∀ (N : ℕ) (P : ℕ → Bool),
      (Finset.univ.filter (fun i : Fin N => P i.val = true)).card =
        ((List.range N).filter P).length := by
    intro N P
    have h1 : ((List.range N).filter P).Nodup := List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup h1]
    apply Finset.card_nbij (fun i : Fin N => i.val)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨i.isLt, hi⟩
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro x hx
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hx
      exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩

  have h_khTestBit_zero : ∀ i : ℕ, khTestBit 0 i = false := by
    intro i
    unfold khTestBit
    rw [Nat.shiftRight_eq_div_pow, Nat.zero_div, Nat.and_one_is_mod]
    rfl

  have h_khTestBit_single : ∀ k i : ℕ, khTestBit (1 <<< k) i = decide (i = k) := by
    intro k i
    unfold khTestBit
    rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    rcases lt_trichotomy i k with hik | rfl | hki
    · have h_eq : (2 : ℕ) ^ k = 2 ^ (k - i) * 2 ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hik)]
      have h_even : 2 ^ (k - i) % 2 = 0 := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - i ≠ 0)
        rw [ht, pow_succ]
        omega
      rw [h_eq, Nat.mul_div_cancel _ (by positivity), h_even, decide_eq_false (by omega)]
      rfl
    · rw [Nat.div_self (by positivity)]
      simp
    · have hlt : (2 : ℕ) ^ k < 2 ^ i := Nat.pow_lt_pow_right (by omega) hki
      rw [Nat.div_eq_zero_iff.mpr (Or.inr hlt), decide_eq_false (by omega)]
      rfl

  have h_khTestBit_eq_testBit : ∀ m i : ℕ, khTestBit m i = m.testBit i := by
    intro m i
    unfold khTestBit Nat.testBit
    rw [Nat.and_comm 1 (m >>> i), Nat.and_one_is_mod]
    have hlt : (m >>> i) % 2 < 2 := Nat.mod_lt _ (by omega)
    rcases (by omega : (m >>> i) % 2 = 0 ∨ (m >>> i) % 2 = 1) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl

  have h_mask_ext : ∀ (k bA bB : ℕ),
      bA < (1 <<< k) → bB < (1 <<< k) →
      (∀ i < k, khTestBit bA i = khTestBit bB i) → bA = bB := by
    intro k bA bB hbA hbB hEq
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hik : i < k
    · rw [← h_khTestBit_eq_testBit, ← h_khTestBit_eq_testBit]
      exact hEq i hik
    · have hk2 : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
      have hge : k ≤ i := by omega
      have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by rw [← hk2]; exact hbA) hle),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by rw [← hk2]; exact hbB) hle)]

  
  let bitSum (S : List ℕ) : ℕ := khSumNatList (S.map (fun i => 1 <<< i))

  have h_khSum_append : ∀ xs ys : List ℕ,
      khSumNatList (xs ++ ys) = khSumNatList xs + khSumNatList ys := by
    intro xs ys
    induction xs with
    | nil => simp [khSumNatList]
    | cons x xs ih => simp [khSumNatList, ih, Nat.add_assoc]

  have h_bitSum_append : ∀ S1 S2 : List ℕ,
      bitSum (S1 ++ S2) = bitSum S1 + bitSum S2 := by
    intro S1 S2
    dsimp [bitSum]
    rw [List.map_append, h_khSum_append]

  have h_bitSum_erase : ∀ (S : List ℕ) (i : ℕ), S.Nodup → i ∈ S →
      bitSum S - (1 <<< i) = bitSum (S.erase i) ∧ (S.erase i).Nodup := by
    intro S i hnd hi
    refine ⟨?_, hnd.erase i⟩
    induction S with
    | nil => cases hi
    | cons a as ih =>
        rw [List.nodup_cons] at hnd
        by_cases hai : a = i
        · subst hai
          simp only [List.erase_cons_head, bitSum, List.map_cons, khSumNatList,
            Nat.add_sub_cancel_left]
        · have hias : i ∈ as := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
          have h_er : (a :: as).erase i = a :: as.erase i :=
            List.erase_cons_tail (fun h => hai (beq_iff_eq.mp h))
          rw [h_er]
          have h_ih := ih hnd.2 hias
          have h_le : (1 <<< i) ≤ bitSum as := by
            obtain ⟨l1, l2, hl⟩ := List.append_of_mem hias
            rw [hl, h_bitSum_append]
            dsimp [bitSum]
            simp only [List.map_cons, khSumNatList]
            omega
          change (1 <<< a + bitSum as) - (1 <<< i) = 1 <<< a + bitSum (as.erase i)
          rw [Nat.add_sub_assoc h_le, h_ih]

  have h_bitSum_testBit : ∀ (t : ℕ) (S : List ℕ), S.Nodup →
      khTestBit (bitSum S) t = decide (t ∈ S) := by
    intro t
    induction t with
    | zero =>
        intro S hnd
        unfold khTestBit
        simp only [Nat.shiftRight_zero, Nat.and_one_is_mod]
        induction S with
        | nil => rfl
        | cons a as ih =>
            rw [List.nodup_cons] at hnd
            have ihas := ih hnd.2
            dsimp only [bitSum] at ihas ⊢
            simp only [List.map_cons, khSumNatList]
            by_cases ha0 : a = 0
            · subst ha0
              have h0not : 0 ∉ as := hnd.1
              rw [decide_eq_false h0not] at ihas
              have heven : khSumNatList (as.map (fun i => 1 <<< i)) % 2 = 0 := by
                have hne : khSumNatList (as.map (fun i => 1 <<< i)) % 2 ≠ 1 :=
                  beq_eq_false_iff_ne.mp ihas
                omega
              have h1 : (1 <<< 0) = 1 := rfl
              rw [h1, decide_eq_true List.mem_cons_self]
              have hmod : (1 + khSumNatList (as.map (fun i => 1 <<< i))) % 2 = 1 := by omega
              rw [hmod]; rfl
            · have ha_even : (1 <<< a) % 2 = 0 := by
                rw [Nat.shiftLeft_eq, one_mul]
                obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
                rw [pow_succ]; omega
              have hmem_eq : decide (0 ∈ a :: as) = decide (0 ∈ as) := by
                simp [Ne.symm ha0]
              rw [hmem_eq, ← ihas, Nat.add_mod, ha_even, Nat.zero_add, Nat.mod_mod]
    | succ t ih =>
        intro S hnd
        have h_step : ∀ val : ℕ, khTestBit val (t + 1) = khTestBit (val / 2) t := by
          intro val
          unfold khTestBit
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul]
        rw [h_step]
        have h_decomp : ∀ L : List ℕ, L.Nodup →
            bitSum L = (if 0 ∈ L then 1 else 0) +
              2 * bitSum ((L.filter (fun x => x != 0)).map (fun x => x - 1)) := by
          intro L hL
          induction L with
          | nil => simp [bitSum, khSumNatList]
          | cons a as ihas =>
              rw [List.nodup_cons] at hL
              have ih1 := ihas hL.2
              by_cases ha0 : a = 0
              · subst ha0
                have h0not : 0 ∉ as := hL.1
                have hf : (0 :: as).filter (fun x => x != 0) = as.filter (fun x => x != 0) := rfl
                rw [hf, if_pos List.mem_cons_self]
                rw [if_neg h0not, zero_add] at ih1
                dsimp only [bitSum] at ih1 ⊢
                simp only [List.map_cons, khSumNatList]
                have h1 : (1 <<< 0) = 1 := rfl
                rw [h1, ih1]
              · have hf : (a :: as).filter (fun x => x != 0) = a :: as.filter (fun x => x != 0) := by
                  simp [ha0]
                have h_if : (if 0 ∈ a :: as then 1 else 0) = (if 0 ∈ as then 1 else 0) := by
                  simp [List.mem_cons, Ne.symm ha0]
                rw [hf, h_if]
                have h_sh : 1 <<< a = 2 * (1 <<< (a - 1)) := by
                  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
                  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
                  simp [pow_succ']
                dsimp only [bitSum] at ih1 ⊢
                simp only [List.map_cons, khSumNatList]
                rw [h_sh, ih1]
                ring
        let S' := (S.filter (fun x => x != 0)).map (fun x => x - 1)
        have hS'_nd : S'.Nodup := by
          apply List.Nodup.map_on _ (hnd.filter _)
          intro x hx y hy hxy
          simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx hy
          omega
        have h_div2 : bitSum S / 2 = bitSum S' := by
          have heq := h_decomp S hnd
          dsimp only [S']
          rw [heq]
          split_ifs <;> omega
        rw [h_div2, ih S' hS'_nd]
        congr 1
        ext
        simp only [S', List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
        constructor
        · rintro ⟨x, ⟨hxS, hx0⟩, hxt⟩
          have hxeq : x = t + 1 := by omega
          subst hxeq; exact hxS
        · intro htS
          exact ⟨t + 1, ⟨htS, by omega⟩, by omega⟩

  have h_bitSum_lt : ∀ (N : ℕ) (S : List ℕ), S.Nodup → (∀ x ∈ S, x < N) →
      bitSum S < (1 <<< N) := by
    intro N S hnd hsub
    by_contra hge
    have hge' : 2 ^ N ≤ bitSum S := by
      rw [Nat.shiftLeft_eq, one_mul] at hge; omega
    have hpos : 0 < bitSum S := lt_of_lt_of_le (by positivity) hge'
    let k := Nat.log2 (bitSum S)
    have hk_bit : (bitSum S).testBit k = true := Nat.testBit_log2 (by omega)
    have hk_mem : k ∈ S := by
      have htb := h_bitSum_testBit k S hnd
      rw [h_khTestBit_eq_testBit, hk_bit] at htb
      exact of_decide_eq_true htb.symm
    have hk_lt : k < N := hsub k hk_mem
    have hlt2 : bitSum S < 2 ^ (k + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self k)
    have hle2 : 2 ^ (k + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    omega

  have h_bitSum_eq_iff_mem : ∀ (S1 S2 : List ℕ), S1.Nodup → S2.Nodup →
      (bitSum S1 = bitSum S2 ↔ ∀ x, x ∈ S1 ↔ x ∈ S2) := by
    intro S1 S2 h1 h2
    constructor
    · intro hEq x
      have htb := congrArg (fun val => khTestBit val x) hEq
      rw [h_bitSum_testBit x S1 h1, h_bitSum_testBit x S2 h2] at htb
      exact decide_eq_decide.mp htb
    · intro hMem
      let K := khSumNatList (S1 ++ S2) + 1
      have h_ub : ∀ x ∈ S1 ++ S2, x < K := by
        intro x hx
        obtain ⟨l1, l2, hl⟩ := List.append_of_mem hx
        dsimp only [K]; rw [hl, h_khSum_append]; simp only [khSumNatList]; omega
      apply h_mask_ext K _ _
        (h_bitSum_lt K S1 h1 (fun x hx => h_ub x (List.mem_append_left S2 hx)))
        (h_bitSum_lt K S2 h2 (fun x hx => h_ub x (List.mem_append_right S1 hx)))
      intro t _
      rw [h_bitSum_testBit t S1 h1, h_bitSum_testBit t S2 h2]
      exact decide_eq_decide.mpr (hMem t)

  have h_bitSum_split_eq : ∀ (M : ℕ) (U C SA SC : List ℕ),
      (U ++ C).Nodup →
      SA.Nodup → (∀ x ∈ SA, x ∈ U) →
      SC.Nodup → (∀ x ∈ SC, x ∈ C) →
      ((bitSum SA + bitSum SC = bitSum ((U ++ C).filter (khTestBit M))) ↔
        (bitSum SA = bitSum (U.filter (khTestBit M)) ∧
         bitSum SC = bitSum (C.filter (khTestBit M)))) := by
    intro M U C SA SC hUC hSA_nd hSA_sub hSC_nd hSC_sub
    obtain ⟨hU_nd, hC_nd, hDisj⟩ := List.nodup_append.mp hUC
    constructor
    · intro hSumEq
      rw [← h_bitSum_append] at hSumEq
      have hSASC_nd : (SA ++ SC).Nodup :=
        List.nodup_append.mpr ⟨hSA_nd, hSC_nd, fun x hxA y hyC hxy =>
          hDisj x (hSA_sub x hxA) y (hSC_sub y hyC) hxy⟩
      have hUCF_nd : ((U ++ C).filter (khTestBit M)).Nodup := hUC.filter _
      have hMemEq := (h_bitSum_eq_iff_mem _ _ hSASC_nd hUCF_nd).mp hSumEq
      constructor
      · rw [h_bitSum_eq_iff_mem _ _ hSA_nd (hU_nd.filter _)]
        intro t
        by_cases htU : t ∈ U
        · have htnotC : t ∉ C := fun hC => hDisj t htU t hC rfl
          have htnotSC : t ∉ SC := fun h => htnotC (hSC_sub t h)
          have hm := hMemEq t
          simp only [List.mem_append, List.mem_filter, htU, htnotC, htnotSC, or_false, true_and] at hm ⊢
          exact hm
        · simp [htU, show t ∉ SA from fun h => htU (hSA_sub t h)]
      · rw [h_bitSum_eq_iff_mem _ _ hSC_nd (hC_nd.filter _)]
        intro t
        by_cases htC : t ∈ C
        · have htnotU : t ∉ U := fun hU => hDisj t hU t htC rfl
          have htnotSA : t ∉ SA := fun h => htnotU (hSA_sub t h)
          have hm := hMemEq t
          simp only [List.mem_append, List.mem_filter, htC, htnotU, htnotSA, false_or, or_true, true_and] at hm ⊢
          exact hm
        · simp [htC, show t ∉ SC from fun h => htC (hSC_sub t h)]
    · rintro ⟨hA, hC⟩
      rw [hA, hC, ← h_bitSum_append, ← List.filter_append]

  have h_deloop_fold_eval :
      ∀ (nF nL0 nL1 nOut : ℕ) (vRoot edges outRoots : List ℕ)
        (k_prev d_old b0_in b1_in outM_in : ℕ),
        k_prev < nF → d_old ≤ 1 →
        b0_in < (1 <<< nL0) → b1_in < (1 <<< nL1) → outM_in < (1 <<< nOut) →
        outRoots.length = nOut →
        (∀ v < nF + 2 + nL0 + nL1,
          vRoot.getD v 0 ∈ (List.range (nF + 2 + nL0 + nL1)).filter (fun rt => Nat.beq (vRoot.getD rt rt) rt)) →
        (∀ idx < nOut, outRoots.getD idx 0 < nF + 2 + nL0 + nL1) →
        let nVerts := nF + 2 + nL0 + nL1
        let roots := (List.range nVerts).filter (fun rt => Nat.beq (vRoot.getD rt rt) rt)
        let r_act := vRoot.getD k_prev 0
        let maskF := if d_old = 1 then (1 <<< k_prev) else 0
        let capsOf (rt : ℕ) := (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + 2 + i) 0) rt)
        let cupsOf (rt : ℕ) := (List.range nL1).filter (fun i => Nat.beq (vRoot.getD (nF + 2 + nL0 + i) 0) rt)
        let outsOf (rt : ℕ) := (List.range outRoots.length).filter (fun idx =>
          Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) rt)
        (∀ rt ∈ roots,
          2 + (edges.filter (fun e => Nat.beq (vRoot.getD e 0) rt)).length =
            (outsOf rt).length + ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) rt)).length) →
        (∀ rt ∈ roots, rt ≠ r_act →
          (∃ i0 < nL0, ∃ i1 < nL1, capsOf rt = [i0] ∧ cupsOf rt = [i1] ∧ outsOf rt = []) ∨
          (∃ idx < nOut, capsOf rt = [] ∧ cupsOf rt = [] ∧ outsOf rt = [idx])) →
        (outsOf r_act = [] ∨ ∃ k_out < nOut, outsOf r_act = [k_out]) →
        let passOk : Prop := ∀ rt ∈ roots, rt ≠ r_act →
          ∀ i0 ∈ capsOf rt, ∀ i1 ∈ cupsOf rt, khTestBit b0_in i0 = khTestBit b1_in i1
        let eNew : ℕ := ((capsOf r_act).filter (fun i => !khTestBit b0_in i)).length +
          ((cupsOf r_act).filter (fun j => khTestBit b1_in j)).length
        let actOk : Prop :=
          (outsOf r_act = [] → d_old + eNew = 1 ∧ outM_in = 0) ∧
          (∀ k_out, outsOf r_act = [k_out] →
            d_old + eNew ≤ 1 ∧ outM_in = (if d_old + eNew = 1 then 1 <<< k_out else 0))
        let wSum : ℚ := (((chdPsHorizFold nF 2 nL0 nL1 vRoot roots edges outRoots maskF).filter
          (fun qd => Nat.beq qd.1 b0_in && Nat.beq qd.2.1 b1_in && Nat.beq qd.2.2.1 outM_in)).map
          (fun qd => (qd.2.2.2 : ℚ))).sum
        (passOk ∧ actOk → wSum = 1) ∧ (¬(passOk ∧ actOk) → wSum = 0) := by
    intro nF nL0 nL1 nOut vRoot edges outRoots k_prev d_old b0_in b1_in outM_in
      hk_prev hd_old hb0_in hb1_in houtM_in houtLen hvRoot_in hout_lt
      nVerts roots r_act maskF capsOf cupsOf outsOf hEuler hPassShape hActOutShape
      passOk eNew actOk wSum
    have hroots_nd : roots.Nodup := List.nodup_range.filter _
    have hr_act_mem : r_act ∈ roots := hvRoot_in k_prev (by omega)
    have h_baseDots : ∀ rt : ℕ,
        khSumNatList ((List.range nF).filterMap (fun i =>
          if Nat.beq (vRoot.getD i 0) rt && khTestBit maskF i then some 1 else none)) =
          if rt = r_act then d_old else 0 := by
      intro rt
      have h_zero_fm : ∀ (L : List ℕ) (f : ℕ → Option ℕ),
          (∀ x ∈ L, f x = none) → L.filterMap f = [] := by
        intro L f hf
        induction L with
        | nil => rfl
        | cons a as ih => simp [hf a List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
      rcases (by omega : d_old = 0 ∨ d_old = 1) with hd0 | hd1
      · have hm0 : maskF = 0 := by simp [maskF, hd0]
        rw [hm0, hd0, ite_self, h_zero_fm]
        · rfl
        · intro i _; rw [h_khTestBit_zero, Bool.and_false, if_neg Bool.false_ne_true]
      · have hm1 : maskF = 1 <<< k_prev := by simp [maskF, hd1]
        rw [hm1, hd1]
        by_cases hrr : rt = r_act
        · subst hrr
          rw [if_pos rfl]
          obtain ⟨l1, l2, hl⟩ := List.append_of_mem (List.mem_range.mpr hk_prev)
          have hnd : (l1 ++ k_prev :: l2).Nodup := hl ▸ List.nodup_range
          obtain ⟨_, hcons_nd, hdisj⟩ := List.nodup_append.mp hnd
          rw [List.nodup_cons] at hcons_nd
          rw [hl, List.filterMap_append, List.filterMap_cons]
          have hf1 : l1.filterMap (fun i =>
              if Nat.beq (vRoot.getD i 0) r_act && khTestBit (1 <<< k_prev) i then some 1 else none) = [] := by
            apply h_zero_fm
            intro i hi
            have hne : i ≠ k_prev := fun h => hdisj i hi k_prev List.mem_cons_self h
            rw [h_khTestBit_single, decide_eq_false hne, Bool.and_false, if_neg Bool.false_ne_true]
          have hf2 : l2.filterMap (fun i =>
              if Nat.beq (vRoot.getD i 0) r_act && khTestBit (1 <<< k_prev) i then some 1 else none) = [] := by
            apply h_zero_fm
            intro i hi
            have hne : i ≠ k_prev := fun h => hcons_nd.1 (h ▸ hi)
            rw [h_khTestBit_single, decide_eq_false hne, Bool.and_false, if_neg Bool.false_ne_true]
          have hfk : (Nat.beq (vRoot.getD k_prev 0) r_act && khTestBit (1 <<< k_prev) k_prev) = true := by
            dsimp [r_act]
            have hb1' : Nat.beq (vRoot.getD k_prev 0) (vRoot.getD k_prev 0) = true := Eq.mpr Nat.beq_eq rfl
            rw [hb1', h_khTestBit_single, decide_eq_true rfl]; rfl
          rw [hf1, hf2, hfk]
          rfl
        · rw [if_neg hrr, h_zero_fm]
          · rfl
          · intro i _
            by_cases hik : i = k_prev
            · rw [hik]
              have hbeqF : Nat.beq (vRoot.getD k_prev 0) rt = false :=
                Bool.eq_false_iff.mpr (fun h => hrr (Nat.beq_eq.mp h).symm)
              rw [hbeqF]; rfl
            · rw [h_khTestBit_single, decide_eq_false hik, Bool.and_false]; rfl

    let compChoicesOf (rt : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
      let d0 := if rt = r_act then d_old else 0
      let caps := capsOf rt
      let cups := cupsOf rt
      let outIdxs := outsOf rt
      let kOut := outIdxs.length
      let allCaps1 := bitSum caps
      let extraOpts : List (ℕ × ℕ × ℕ) :=
        [(0, allCaps1, 0)] ++
        caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
        cups.map (fun j => (1, allCaps1, 1 <<< j))
      extraOpts.flatMap (fun (exD, b0M, b1M) =>
        let totD := d0 + exD
        if Nat.beq kOut 0 then
          if Nat.beq totD 1 then [(b0M, b1M, 0, 1)] else []
        else if Nat.ble 2 totD then []
        else
          let allOut1 := bitSum outIdxs
          if Nat.beq totD 1 then [(b0M, b1M, allOut1, 1)]
          else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), 1)))

    let stepFn (acc : List (ℕ × ℕ × ℕ × ℕ)) (rt : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
      if acc.isEmpty then []
      else
        let cc := compChoicesOf rt
        if cc.isEmpty then []
        else acc.flatMap (fun (b0A, b1A, mA, wA) =>
          cc.map (fun (b0C, b1C, mC, wC) => (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))

    have h_fold_eq : chdPsHorizFold nF 2 nL0 nL1 vRoot roots edges outRoots maskF =
        roots.foldl stepFn [(0, 0, 0, 1)] := by
      unfold chdPsHorizFold
      dsimp only
      have h_fold_congr : ∀ (L : List ℕ) (_ : ∀ rt ∈ L, rt ∈ roots) (acc : List (ℕ × ℕ × ℕ × ℕ)),
          L.foldl (fun acc rt =>
            if acc.isEmpty then []
            else
              let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) rt)
              let vCnt := vVerts.length
              let baseDots := khSumNatList ((List.range nF).filterMap (fun i =>
                if Nat.beq (vRoot.getD i 0) rt && khTestBit maskF i then some 1 else none))
              let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) rt)).length
              let outIdxs := outsOf rt
              let kOut := outIdxs.length
              if Nat.blt (2 + eCnt) (kOut + vCnt) then []
              else
                let twoG := (2 + eCnt) - (kOut + vCnt)
                if !Nat.beq (twoG &&& 1) 0 then []
                else
                  let g := twoG >>> 1
                  let d0 := baseDots + g
                  let wt := 1 <<< g
                  let caps := capsOf rt
                  let cups := cupsOf rt
                  let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
                  let extraOpts : List (ℕ × ℕ × ℕ) :=
                    [(0, allCaps1, 0)] ++
                    caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
                    cups.map (fun j => (1, allCaps1, 1 <<< j))
                  let compChoices : List (ℕ × ℕ × ℕ × ℕ) :=
                    extraOpts.flatMap (fun (exD, b0M, b1M) =>
                      let totD := d0 + exD
                      if Nat.beq kOut 0 then
                        if Nat.beq totD 1 then [(b0M, b1M, 0, wt)] else []
                      else if Nat.ble 2 totD then []
                      else
                        let allOut1 := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
                        if Nat.beq totD 1 then [(b0M, b1M, allOut1, wt)]
                        else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), wt)))
                  if compChoices.isEmpty then []
                  else
                    acc.flatMap (fun (b0A, b1A, mA, wA) =>
                      compChoices.map (fun (b0C, b1C, mC, wC) =>
                        (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))) acc =
          L.foldl stepFn acc := by
        intro L
        induction L with
        | nil => intros; rfl
        | cons rt rs ih =>
            intro hsub acc
            simp only [List.foldl_cons]
            rw [ih (fun x hx => hsub x (List.mem_cons_of_mem rt hx))]
            congr 1
            have hrt_mem : rt ∈ roots := hsub rt List.mem_cons_self
            have heul := hEuler rt hrt_mem
            have hblt : Nat.blt (2 + (edges.filter (fun e => Nat.beq (vRoot.getD e 0) rt)).length)
                ((outsOf rt).length + ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) rt)).length) = false := by
              rw [heul]
              exact Bool.eq_false_iff.mpr (fun h => Nat.lt_irrefl _ (Nat.blt_eq.mp h))
            have hsub0 : (2 + (edges.filter (fun e => Nat.beq (vRoot.getD e 0) rt)).length) -
                ((outsOf rt).length + ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) rt)).length) = 0 := by
              omega
            dsimp only [stepFn, compChoicesOf, bitSum]
            by_cases hemp : acc.isEmpty = true
            · simp [hemp]
            · simp only [hemp, Bool.false_eq_true, ↓reduceIte, hblt, hsub0, h_baseDots rt]
              rfl
      exact h_fold_congr roots (fun _ h => h) [(0, 0, 0, 1)]

    have h_cc_invar : ∀ rt : ℕ, ∀ q ∈ compChoicesOf rt,
        q.2.2.2 = 1 ∧
        (∃ s0, s0.Nodup ∧ (∀ x ∈ s0, x ∈ capsOf rt) ∧ q.1 = bitSum s0) ∧
        (∃ s1, s1.Nodup ∧ (∀ x ∈ s1, x ∈ cupsOf rt) ∧ q.2.1 = bitSum s1) ∧
        (∃ sm, sm.Nodup ∧ (∀ x ∈ sm, x ∈ outsOf rt) ∧ q.2.2.1 = bitSum sm) := by
      intro rt q hq
      have hcaps_nd : (capsOf rt).Nodup := List.nodup_range.filter _
      have hcups_nd : (cupsOf rt).Nodup := List.nodup_range.filter _
      have houts_nd : (outsOf rt).Nodup := List.nodup_range.filter _
      dsimp only [compChoicesOf] at hq
      rw [List.mem_flatMap] at hq
      obtain ⟨⟨exD, b0M, b1M⟩, hex, hq_in⟩ := hq
      have hex_inv : (∃ s0, s0.Nodup ∧ (∀ x ∈ s0, x ∈ capsOf rt) ∧ b0M = bitSum s0) ∧
          (∃ s1, s1.Nodup ∧ (∀ x ∈ s1, x ∈ cupsOf rt) ∧ b1M = bitSum s1) := by
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at hex
        rcases hex with (⟨_, rfl, rfl⟩ | ⟨i, hi, _, rfl, rfl⟩) | ⟨j, hj, _, rfl, rfl⟩
        · exact ⟨⟨capsOf rt, hcaps_nd, fun _ h => h, rfl⟩, ⟨[], List.nodup_nil, (fun _ h => by cases h), rfl⟩⟩
        · obtain ⟨her_eq, her_nd⟩ := h_bitSum_erase (capsOf rt) i hcaps_nd hi
          exact ⟨⟨(capsOf rt).erase i, her_nd, fun x hx => List.mem_of_mem_erase hx, her_eq⟩,
                 ⟨[], List.nodup_nil, (fun _ h => by cases h), rfl⟩⟩
        · have hj1 : bitSum [j] = 1 <<< j := by simp [bitSum, khSumNatList]
          exact ⟨⟨capsOf rt, hcaps_nd, fun _ h => h, rfl⟩,
                 ⟨[j], List.nodup_singleton j, (fun x hx => by simp at hx; subst hx; exact hj), hj1.symm⟩⟩
      dsimp only at hq_in
      let totD := (if rt = r_act then d_old else 0) + exD
      change q ∈ (if Nat.beq (outsOf rt).length 0 then
          if Nat.beq totD 1 then [(b0M, b1M, 0, 1)] else []
        else if Nat.ble 2 totD then []
        else
          let allOut1 := bitSum (outsOf rt)
          if Nat.beq totD 1 then [(b0M, b1M, allOut1, 1)]
          else (outsOf rt).map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), 1))) at hq_in
      by_cases hk0 : Nat.beq (outsOf rt).length 0 = true
      · rw [if_pos hk0] at hq_in
        by_cases ht1 : Nat.beq totD 1 = true
        · rw [if_pos ht1, List.mem_singleton] at hq_in; subst hq_in
          exact ⟨rfl, hex_inv.1, hex_inv.2, ⟨[], List.nodup_nil, (fun _ h => by cases h), rfl⟩⟩
        · rw [if_neg ht1] at hq_in; cases hq_in
      · rw [if_neg hk0] at hq_in
        by_cases hle2 : Nat.ble 2 totD = true
        · rw [if_pos hle2] at hq_in; cases hq_in
        · rw [if_neg hle2] at hq_in
          dsimp only at hq_in
          by_cases ht1' : Nat.beq totD 1 = true
          · rw [if_pos ht1', List.mem_singleton] at hq_in; subst hq_in
            exact ⟨rfl, hex_inv.1, hex_inv.2, ⟨outsOf rt, houts_nd, fun _ h => h, rfl⟩⟩
          · rw [if_neg ht1', List.mem_map] at hq_in
            obtain ⟨idx, hidx, rfl⟩ := hq_in
            obtain ⟨her_eq, her_nd⟩ := h_bitSum_erase (outsOf rt) idx houts_nd hidx
            exact ⟨rfl, hex_inv.1, hex_inv.2, ⟨(outsOf rt).erase idx, her_nd, fun x hx => List.mem_of_mem_erase hx, her_eq⟩⟩

    let t0 (U : List ℕ) := bitSum (U.filter (khTestBit b0_in))
    let t1 (U : List ℕ) := bitSum (U.filter (khTestBit b1_in))
    let tm (U : List ℕ) := bitSum (U.filter (khTestBit outM_in))
    let compCnt (rt : ℕ) : ℕ :=
      ((compChoicesOf rt).filter (fun q =>
        Nat.beq q.1 (t0 (capsOf rt)) && Nat.beq q.2.1 (t1 (cupsOf rt)) && Nat.beq q.2.2.1 (tm (outsOf rt)))).length

    have h_disj_fib : ∀ (N : ℕ) (f : ℕ → ℕ) (pref : List ℕ), pref.Nodup →
        (pref.flatMap (fun rt => (List.range N).filter (fun i => Nat.beq (f i) rt))).Nodup := by
      intro N f pref hnd
      induction pref with
      | nil => simp
      | cons rt rs ih =>
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨List.nodup_range.filter _, ih hnd.2, ?_⟩
          intro x hx y hy hxy
          subst hxy
          rw [List.mem_filter] at hx
          rw [List.mem_flatMap] at hy
          obtain ⟨rt', hrt', hy'⟩ := hy
          rw [List.mem_filter] at hy'
          have hr1 : f x = rt := Nat.eq_of_beq_eq_true hx.2
          have hr2 : f x = rt' := Nat.eq_of_beq_eq_true hy'.2
          exact hnd.1 (hr1.symm.trans hr2 ▸ hrt')

    have h_pref_fold : ∀ (pref : List ℕ), pref.Nodup →
        let acc := pref.foldl stepFn [(0, 0, 0, 1)]
        let U0 := pref.flatMap capsOf
        let U1 := pref.flatMap cupsOf
        let Um := pref.flatMap outsOf
        (∀ q ∈ acc, q.2.2.2 = 1 ∧
          (∃ s0, s0.Nodup ∧ (∀ x ∈ s0, x ∈ U0) ∧ q.1 = bitSum s0) ∧
          (∃ s1, s1.Nodup ∧ (∀ x ∈ s1, x ∈ U1) ∧ q.2.1 = bitSum s1) ∧
          (∃ sm, sm.Nodup ∧ (∀ x ∈ sm, x ∈ Um) ∧ q.2.2.1 = bitSum sm)) ∧
        (acc.filter (fun q =>
          Nat.beq q.1 (t0 U0) && Nat.beq q.2.1 (t1 U1) && Nat.beq q.2.2.1 (tm Um))).length =
          (pref.map compCnt).prod := by
      intro pref
      induction pref using List.reverseRecOn with
      | nil =>
          intro _
          refine ⟨?_, ?_⟩
          · intro q hq
            simp only [List.foldl_nil, List.mem_singleton] at hq
            subst hq
            exact ⟨rfl, ⟨[], List.nodup_nil, (fun _ h => by cases h), rfl⟩,
              ⟨[], List.nodup_nil, (fun _ h => by cases h), rfl⟩,
              ⟨[], List.nodup_nil, (fun _ h => by cases h), rfl⟩⟩
          · simp [t0, t1, tm, bitSum, khSumNatList]
      | append_singleton ps rt ih =>
          intro hnd_psr
          have hps_nd : ps.Nodup := (List.nodup_append.mp hnd_psr).1
          obtain ⟨h_acc_inv, h_acc_cnt⟩ := ih hps_nd
          let acc := ps.foldl stepFn [(0, 0, 0, 1)]
          let U0 := ps.flatMap capsOf
          let U1 := ps.flatMap cupsOf
          let Um := ps.flatMap outsOf
          have hU0_nd : (U0 ++ capsOf rt).Nodup := by
            have := h_disj_fib nL0 (fun i => vRoot.getD (nF + 2 + i) 0) (ps ++ [rt]) hnd_psr
            simpa [U0, capsOf, List.flatMap_append] using this
          have hU1_nd : (U1 ++ cupsOf rt).Nodup := by
            have := h_disj_fib nL1 (fun i => vRoot.getD (nF + 2 + nL0 + i) 0) (ps ++ [rt]) hnd_psr
            simpa [U1, cupsOf, List.flatMap_append] using this
          have hUm_nd : (Um ++ outsOf rt).Nodup := by
            have := h_disj_fib outRoots.length (fun idx => vRoot.getD (outRoots.getD idx 0) 0) (ps ++ [rt]) hnd_psr
            simpa [Um, outsOf, List.flatMap_append] using this
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
          change (∀ q ∈ stepFn acc rt, _) ∧
            ((stepFn acc rt).filter _).length = (ps.map compCnt).prod * compCnt rt
          have h_acc_cnt' : (acc.filter (fun q =>
              Nat.beq q.1 (t0 U0) && Nat.beq q.2.1 (t1 U1) && Nat.beq q.2.2.1 (tm Um))).length =
              (ps.map compCnt).prod := h_acc_cnt
          rw [← h_acc_cnt']
          dsimp only [stepFn]
          by_cases hempA : acc.isEmpty = true
          · have hacc_nil : acc = [] := List.isEmpty_iff.mp hempA
            rw [if_pos hempA]
            refine ⟨(fun _ h => by cases h), ?_⟩
            rw [hacc_nil]; simp
          · rw [if_neg hempA]
            by_cases hempC : (compChoicesOf rt).isEmpty = true
            · have hcc_nil : compChoicesOf rt = [] := List.isEmpty_iff.mp hempC
              rw [if_pos hempC]
              refine ⟨(fun _ h => by cases h), ?_⟩
              dsimp only [compCnt]; rw [hcc_nil]; simp
            · rw [if_neg hempC]
              refine ⟨?_, ?_⟩
              · intro q hq
                rw [List.mem_flatMap] at hq
                obtain ⟨⟨b0A, b1A, mA, wA⟩, ha_in, hq_in⟩ := hq
                rw [List.mem_map] at hq_in
                obtain ⟨⟨b0C, b1C, mC, wC⟩, hc_in, rfl⟩ := hq_in
                obtain ⟨hwA, ⟨sA0, hsA0_nd, hsA0_sub, hb0A⟩, ⟨sA1, hsA1_nd, hsA1_sub, hb1A⟩, ⟨sAm, hsAm_nd, hsAm_sub, hmA⟩⟩ :=
                  h_acc_inv _ ha_in
                obtain ⟨hwC, ⟨sC0, hsC0_nd, hsC0_sub, hb0C⟩, ⟨sC1, hsC1_nd, hsC1_sub, hb1C⟩, ⟨sCm, hsCm_nd, hsCm_sub, hmC⟩⟩ :=
                  h_cc_invar rt _ hc_in
                obtain ⟨_, _, hd0⟩ := List.nodup_append.mp hU0_nd
                obtain ⟨_, _, hd1⟩ := List.nodup_append.mp hU1_nd
                obtain ⟨_, _, hdm⟩ := List.nodup_append.mp hUm_nd
                refine ⟨by dsimp only at hwA hwC ⊢; rw [hwA, hwC], ?_, ?_, ?_⟩
                · refine ⟨sA0 ++ sC0, List.nodup_append.mpr ⟨hsA0_nd, hsC0_nd, fun x hx y hy hxy => hd0 x (hsA0_sub x hx) y (hsC0_sub y hy) hxy⟩, ?_, ?_⟩
                  · intro x hx; rcases List.mem_append.mp hx with h1 | h2
                    · exact List.mem_append_left _ (hsA0_sub x h1)
                    · exact List.mem_append_right _ (hsC0_sub x h2)
                  · dsimp only at hb0A hb0C ⊢; rw [hb0A, hb0C, ← h_bitSum_append]
                · refine ⟨sA1 ++ sC1, List.nodup_append.mpr ⟨hsA1_nd, hsC1_nd, fun x hx y hy hxy => hd1 x (hsA1_sub x hx) y (hsC1_sub y hy) hxy⟩, ?_, ?_⟩
                  · intro x hx; rcases List.mem_append.mp hx with h1 | h2
                    · exact List.mem_append_left _ (hsA1_sub x h1)
                    · exact List.mem_append_right _ (hsC1_sub x h2)
                  · dsimp only at hb1A hb1C ⊢; rw [hb1A, hb1C, ← h_bitSum_append]
                · refine ⟨sAm ++ sCm, List.nodup_append.mpr ⟨hsAm_nd, hsCm_nd, fun x hx y hy hxy => hdm x (hsAm_sub x hx) y (hsCm_sub y hy) hxy⟩, ?_, ?_⟩
                  · intro x hx; rcases List.mem_append.mp hx with h1 | h2
                    · exact List.mem_append_left _ (hsAm_sub x h1)
                    · exact List.mem_append_right _ (hsCm_sub x h2)
                  · dsimp only at hmA hmC ⊢; rw [hmA, hmC, ← h_bitSum_append]
              · let PA (a : ℕ × ℕ × ℕ × ℕ) : Bool :=
                  Nat.beq a.1 (t0 U0) && Nat.beq a.2.1 (t1 U1) && Nat.beq a.2.2.1 (tm Um)
                let PC (cc_el : ℕ × ℕ × ℕ × ℕ) : Bool :=
                  Nat.beq cc_el.1 (t0 (capsOf rt)) && Nat.beq cc_el.2.1 (t1 (cupsOf rt)) && Nat.beq cc_el.2.2.1 (tm (outsOf rt))
                let PComb (q : ℕ × ℕ × ℕ × ℕ) : Bool :=
                  Nat.beq q.1 (t0 (U0 ++ capsOf rt)) && Nat.beq q.2.1 (t1 (U1 ++ cupsOf rt)) && Nat.beq q.2.2.1 (tm (Um ++ outsOf rt))
                have h_iff : ∀ a ∈ acc, ∀ cc_el ∈ compChoicesOf rt,
                    PComb (a.1 + cc_el.1, a.2.1 + cc_el.2.1, a.2.2.1 + cc_el.2.2.1, a.2.2.2 * cc_el.2.2.2) = (PA a && PC cc_el) := by
                  intro a ha cc_el hc
                  obtain ⟨_, ⟨sA0, hsA0_nd, hsA0_sub, hb0A⟩, ⟨sA1, hsA1_nd, hsA1_sub, hb1A⟩, ⟨sAm, hsAm_nd, hsAm_sub, hmA⟩⟩ :=
                    h_acc_inv a ha
                  obtain ⟨_, ⟨sC0, hsC0_nd, hsC0_sub, hb0C⟩, ⟨sC1, hsC1_nd, hsC1_sub, hb1C⟩, ⟨sCm, hsCm_nd, hsCm_sub, hmC⟩⟩ :=
                    h_cc_invar rt cc_el hc
                  have h0_sp := h_bitSum_split_eq b0_in U0 (capsOf rt) sA0 sC0 hU0_nd hsA0_nd hsA0_sub hsC0_nd hsC0_sub
                  have h1_sp := h_bitSum_split_eq b1_in U1 (cupsOf rt) sA1 sC1 hU1_nd hsA1_nd hsA1_sub hsC1_nd hsC1_sub
                  have hm_sp := h_bitSum_split_eq outM_in Um (outsOf rt) sAm sCm hUm_nd hsAm_nd hsAm_sub hsCm_nd hsCm_sub
                  rw [← hb0A, ← hb0C] at h0_sp
                  rw [← hb1A, ← hb1C] at h1_sp
                  rw [← hmA, ← hmC] at hm_sp
                  dsimp only [PComb, PA, PC, t0, t1, tm]
                  apply Bool.eq_iff_iff.mpr
                  simp only [Bool.and_eq_true, Nat.beq_eq]
                  rw [h0_sp, h1_sp, hm_sp]
                  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨⟨h1.1, h2.1⟩, h3.1⟩, ⟨⟨h1.2, h2.2⟩, h3.2⟩⟩,
                         fun ⟨⟨⟨h1a, h2a⟩, h3a⟩, ⟨⟨h1c, h2c⟩, h3c⟩⟩ => ⟨⟨⟨h1a, h1c⟩, ⟨h2a, h2c⟩⟩, ⟨h3a, h3c⟩⟩⟩
                have h_prod_gen : ∀ (L1 L2 : List (ℕ × ℕ × ℕ × ℕ)),
                    (∀ a ∈ L1, ∀ cc_el ∈ L2,
                      PComb (a.1 + cc_el.1, a.2.1 + cc_el.2.1, a.2.2.1 + cc_el.2.2.1, a.2.2.2 * cc_el.2.2.2) = (PA a && PC cc_el)) →
                    ((L1.flatMap (fun (b0A, b1A, mA, wA) =>
                      L2.map (fun (b0C, b1C, mC, wC) => (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))).filter PComb).length =
                    (L1.filter PA).length * (L2.filter PC).length := by
                  intro L1
                  induction L1 with
                  | nil => intros; simp
                  | cons a as ihas =>
                      intro L2 hiff
                      rw [List.flatMap_cons, List.filter_append, List.length_append,
                          ihas L2 (fun x hx cc_el hc => hiff x (List.mem_cons_of_mem a hx) cc_el hc),
                          List.filter_map]
                      have h_congr_f : L2.filter (PComb ∘ fun (b0C, b1C, mC, wC) =>
                          (a.1 + b0C, a.2.1 + b1C, a.2.2.1 + mC, a.2.2.2 * wC)) =
                          L2.filter (fun cc_el => PA a && PC cc_el) := by
                        apply List.filter_congr
                        intro cc_el hc
                        exact hiff a List.mem_cons_self cc_el hc
                      rw [List.length_map, h_congr_f]
                      cases hPA : PA a
                      · simp [hPA]
                      · simp only [List.filter_cons, hPA, ↓reduceIte, List.length_cons, Bool.true_and]
                        ring
                exact h_prod_gen acc (compChoicesOf rt) h_iff

    obtain ⟨h_all_inv, h_all_cnt⟩ := h_pref_fold roots hroots_nd

    have ht0_all : t0 (roots.flatMap capsOf) = b0_in := by
      have hnd : ((roots.flatMap capsOf).filter (khTestBit b0_in)).Nodup :=
        (h_disj_fib nL0 (fun i => vRoot.getD (nF + 2 + i) 0) roots hroots_nd).filter _
      apply h_mask_ext nL0 _ b0_in
        (h_bitSum_lt nL0 _ hnd (fun x hx => by
          obtain ⟨rt, _, hxr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hx).1
          exact List.mem_range.mp (List.mem_filter.mp hxr).1)) hb0_in
      intro i hi
      rw [h_bitSum_testBit i _ hnd]
      have hi_mem : i ∈ roots.flatMap capsOf :=
        List.mem_flatMap.mpr ⟨vRoot.getD (nF + 2 + i) 0, hvRoot_in _ (by omega),
          List.mem_filter.mpr ⟨List.mem_range.mpr hi, Eq.mpr Nat.beq_eq rfl⟩⟩
      simp [hi_mem]

    have ht1_all : t1 (roots.flatMap cupsOf) = b1_in := by
      have hnd : ((roots.flatMap cupsOf).filter (khTestBit b1_in)).Nodup :=
        (h_disj_fib nL1 (fun i => vRoot.getD (nF + 2 + nL0 + i) 0) roots hroots_nd).filter _
      apply h_mask_ext nL1 _ b1_in
        (h_bitSum_lt nL1 _ hnd (fun x hx => by
          obtain ⟨rt, _, hxr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hx).1
          exact List.mem_range.mp (List.mem_filter.mp hxr).1)) hb1_in
      intro i hi
      rw [h_bitSum_testBit i _ hnd]
      have hi_mem : i ∈ roots.flatMap cupsOf :=
        List.mem_flatMap.mpr ⟨vRoot.getD (nF + 2 + nL0 + i) 0, hvRoot_in _ (by omega),
          List.mem_filter.mpr ⟨List.mem_range.mpr hi, Eq.mpr Nat.beq_eq rfl⟩⟩
      simp [hi_mem]

    have htm_all : tm (roots.flatMap outsOf) = outM_in := by
      have hnd : ((roots.flatMap outsOf).filter (khTestBit outM_in)).Nodup :=
        (h_disj_fib outRoots.length (fun idx => vRoot.getD (outRoots.getD idx 0) 0) roots hroots_nd).filter _
      apply h_mask_ext nOut _ outM_in
        (h_bitSum_lt nOut _ hnd (fun x hx => by
          obtain ⟨rt, _, hxr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hx).1
          have hlt := List.mem_range.mp (List.mem_filter.mp hxr).1
          omega)) houtM_in
      intro idx hidx
      rw [h_bitSum_testBit idx _ hnd]
      have hidx_mem : idx ∈ roots.flatMap outsOf :=
        List.mem_flatMap.mpr ⟨vRoot.getD (outRoots.getD idx 0) 0, hvRoot_in _ (hout_lt idx hidx),
          List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), Eq.mpr Nat.beq_eq rfl⟩⟩
      simp [hidx_mem]

    have hwSum_eq_prod : wSum = (((roots.map compCnt).prod : ℕ) : ℚ) := by
      dsimp only [wSum]
      rw [h_fold_eq, ← ht0_all, ← ht1_all, ← htm_all, ← h_all_cnt]
      let filt := (roots.foldl stepFn [(0, 0, 0, 1)]).filter (fun q =>
        Nat.beq q.1 (t0 (roots.flatMap capsOf)) &&
        Nat.beq q.2.1 (t1 (roots.flatMap cupsOf)) &&
        Nat.beq q.2.2.1 (tm (roots.flatMap outsOf)))
      have h_w1 : filt.map (fun qd => (qd.2.2.2 : ℚ)) = List.replicate filt.length (1 : ℚ) := by
        rw [← @List.map_const' _ _ filt (1 : ℚ)]
        apply List.map_congr_left
        intro q hq
        rw [(h_all_inv q (List.mem_of_mem_filter hq)).1]
        rfl
      change (filt.map (fun qd => (qd.2.2.2 : ℚ))).sum = (filt.length : ℚ)
      rw [h_w1, List.sum_replicate, nsmul_one]

    have h_pass_cnt : ∀ rt ∈ roots, rt ≠ r_act →
        (∀ i0 < nL0, ∀ i1 < nL1, capsOf rt = [i0] → cupsOf rt = [i1] → outsOf rt = [] →
          compCnt rt = if khTestBit b0_in i0 = khTestBit b1_in i1 then 1 else 0) ∧
        (∀ idx < nOut, capsOf rt = [] → cupsOf rt = [] → outsOf rt = [idx] →
          compCnt rt = if khTestBit outM_in idx = false then 1 else 0) := by
      intro rt _ hr_ne
      constructor
      · intro i0 _ i1 _ hcap hcup hout
        have hcc : compChoicesOf rt = [(0, 0, 0, 1), (1 <<< i0, 1 <<< i1, 0, 1)] := by
          dsimp only [compChoicesOf]
          rw [if_neg hr_ne, hcap, hcup, hout]
          have h1 : bitSum [i0] = 1 <<< i0 := by simp [bitSum, khSumNatList]
          rw [h1]
          simp only [List.map_singleton, Nat.sub_self]
          rfl
        have ht0_r : t0 (capsOf rt) = if khTestBit b0_in i0 then 1 <<< i0 else 0 := by
          dsimp only [t0]; rw [hcap]
          cases h : khTestBit b0_in i0 <;> simp [h, bitSum, khSumNatList]
        have ht1_r : t1 (cupsOf rt) = if khTestBit b1_in i1 then 1 <<< i1 else 0 := by
          dsimp only [t1]; rw [hcup]
          cases h : khTestBit b1_in i1 <;> simp [h, bitSum, khSumNatList]
        have htm_r : tm (outsOf rt) = 0 := by dsimp [tm]; rw [hout]; rfl
        have hnz0 : (1 <<< i0) ≠ 0 := by rw [Nat.shiftLeft_eq, one_mul]; positivity
        have hnz1 : (1 <<< i1) ≠ 0 := by rw [Nat.shiftLeft_eq, one_mul]; positivity
        dsimp only [compCnt]
        rw [hcc, ht0_r, ht1_r, htm_r]
        cases khTestBit b0_in i0 <;> cases khTestBit b1_in i1 <;>
          simp [Nat.beq_eq, hnz0, hnz1, Ne.symm hnz0, Ne.symm hnz1]
      · intro idx _ hcap hcup hout
        have hcc : compChoicesOf rt = [(0, 0, 0, 1)] := by
          dsimp only [compChoicesOf]
          rw [if_neg hr_ne, hcap, hcup, hout]
          have h1 : bitSum [idx] = 1 <<< idx := by simp [bitSum, khSumNatList]
          rw [h1]
          simp only [List.map_singleton, Nat.sub_self]
          rfl
        have ht0_r : t0 (capsOf rt) = 0 := by dsimp [t0]; rw [hcap]; rfl
        have ht1_r : t1 (cupsOf rt) = 0 := by dsimp [t1]; rw [hcup]; rfl
        have htm_r : tm (outsOf rt) = if khTestBit outM_in idx then 1 <<< idx else 0 := by
          dsimp only [tm]; rw [hout]
          cases h : khTestBit outM_in idx <;> simp [h, bitSum, khSumNatList]
        have hnz : (1 <<< idx) ≠ 0 := by rw [Nat.shiftLeft_eq, one_mul]; positivity
        dsimp only [compCnt]
        rw [hcc, ht0_r, ht1_r, htm_r]
        cases khTestBit outM_in idx <;> simp [Nat.beq_eq, Ne.symm hnz]

    have h_act_cnt :
        (outsOf r_act = [] → compCnt r_act = if d_old + eNew = 1 then 1 else 0) ∧
        (∀ k_out < nOut, outsOf r_act = [k_out] →
          compCnt r_act = if d_old + eNew ≤ 1 ∧ khTestBit outM_in k_out = decide (d_old + eNew = 1) then 1 else 0) := by
      let capsA := capsOf r_act
      let cupsA := cupsOf r_act
      have hcapsA_nd : capsA.Nodup := List.nodup_range.filter _
      have hcupsA_nd : cupsA.Nodup := List.nodup_range.filter _
      let fCap := capsA.filter (fun i => !khTestBit b0_in i)
      let fCup := cupsA.filter (khTestBit b1_in)
      have hfCap_nd : fCap.Nodup := hcapsA_nd.filter _
      have hfCup_nd : fCup.Nodup := hcupsA_nd.filter _
      have h_len1_iff : ∀ (L : List ℕ), L.length = 1 ↔ ∃ x, L = [x] := fun _ => List.length_eq_one_iff

      have h_opt0 : (bitSum capsA = t0 capsA ∧ 0 = t1 cupsA) ↔ (fCap.length = 0 ∧ fCup.length = 0) := by
        have h0_bs : 0 = bitSum [] := rfl
        conv_lhs => rw [h0_bs]
        dsimp only [t0, t1, fCap, fCup]
        rw [h_bitSum_eq_iff_mem _ _ hcapsA_nd (hcapsA_nd.filter _),
            h_bitSum_eq_iff_mem _ _ List.nodup_nil (hcupsA_nd.filter _)]
        simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_filter, List.not_mem_nil, false_iff, not_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun x hx => by simpa using ((h1 x).mp hx).2,
                 fun x hx => Bool.eq_false_iff.mpr (h2 x hx) ▸ Bool.false_ne_true⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun x => ⟨fun hx => ⟨hx, by simpa using h1 x hx⟩, fun hx => hx.1⟩,
                  fun x hx htx => h2 x hx htx⟩

      have h_opt1 : ∀ i ∈ capsA,
          ((bitSum capsA - (1 <<< i)) = t0 capsA ∧ 0 = t1 cupsA) ↔ (fCap = [i] ∧ fCup.length = 0) := by
        intro i hi
        obtain ⟨her_eq, her_nd⟩ := h_bitSum_erase capsA i hcapsA_nd hi
        have h0_bs : 0 = bitSum [] := rfl
        conv_lhs => rw [her_eq, h0_bs]
        dsimp only [t0, t1]
        rw [h_bitSum_eq_iff_mem _ _ her_nd (hcapsA_nd.filter _),
            h_bitSum_eq_iff_mem _ _ List.nodup_nil (hcupsA_nd.filter _)]
        have h_cup0 : (∀ x, x ∈ ([] : List ℕ) ↔ x ∈ cupsA.filter (khTestBit b1_in)) ↔ fCup.length = 0 := by
          dsimp only [fCup]
          simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_filter, List.not_mem_nil, false_iff, not_and]
        rw [h_cup0]
        apply and_congr_left'
        simp only [hcapsA_nd.mem_erase_iff]
        constructor
        · intro h
          have hi_fCap : i ∈ fCap := by
            dsimp [fCap]; rw [List.mem_filter]
            refine ⟨hi, ?_⟩
            cases htb : khTestBit b0_in i
            · rfl
            · exfalso; exact ((h i).mpr (List.mem_filter.mpr ⟨hi, htb⟩)).1 rfl
          have h_uniq : ∀ x ∈ fCap, x = i := by
            intro x hx
            dsimp [fCap] at hx; rw [List.mem_filter] at hx
            by_contra hne
            have hxin := (h x).mp ⟨hne, hx.1⟩
            rw [List.mem_filter] at hxin
            rw [hxin.2] at hx
            cases hx.2
          rcases fCap with _ | ⟨a, _ | ⟨b, _⟩⟩
          · cases hi_fCap
          · rw [h_uniq a List.mem_cons_self]
          · exfalso
            have ha := h_uniq a List.mem_cons_self
            have hb := h_uniq b (List.mem_cons_of_mem a List.mem_cons_self)
            rw [List.nodup_cons] at hfCap_nd
            exact hfCap_nd.1 (ha.trans hb.symm ▸ List.mem_cons_self)
        · intro hfEq x
          have hmem_fCap : ∀ y, y ∈ fCap ↔ y = i := fun y => by rw [hfEq, List.mem_singleton]
          constructor
          · rintro ⟨hne, hx⟩
            apply List.mem_filter.mpr
            refine ⟨hx, ?_⟩
            cases htb : khTestBit b0_in x
            · exfalso; exact hne ((hmem_fCap x).mp (List.mem_filter.mpr ⟨hx, by simp [htb]⟩))
            · rfl
          · intro hxin
            obtain ⟨hx, htb⟩ := List.mem_filter.mp hxin
            refine ⟨fun hxi => ?_, hx⟩
            have hi_in : x ∈ fCap := (hmem_fCap x).mpr hxi
            dsimp [fCap] at hi_in; rw [List.mem_filter, htb] at hi_in
            cases hi_in.2

      have h_opt2 : ∀ j ∈ cupsA,
          (bitSum capsA = t0 capsA ∧ (1 <<< j) = t1 cupsA) ↔ (fCap.length = 0 ∧ fCup = [j]) := by
        intro j hj
        have hj1 : (1 <<< j) = bitSum [j] := by simp [bitSum, khSumNatList]
        rw [hj1]
        dsimp only [t0, t1]
        rw [h_bitSum_eq_iff_mem _ _ hcapsA_nd (hcapsA_nd.filter _),
            h_bitSum_eq_iff_mem _ _ (List.nodup_singleton j) (hcupsA_nd.filter _)]
        have h_cap0 : (∀ x, x ∈ capsA ↔ x ∈ capsA.filter (khTestBit b0_in)) ↔ fCap.length = 0 := by
          dsimp only [fCap]
          simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_filter]
          constructor
          · intro h x hx; simpa using ((h x).mp hx).2
          · intro h x; exact ⟨fun hx => ⟨hx, by simpa using h x hx⟩, fun hx => hx.1⟩
        rw [h_cap0]
        apply and_congr_right'
        constructor
        · intro h
          have hj_in : j ∈ fCup := (h j).mp List.mem_cons_self
          have h_uniq : ∀ x ∈ fCup, x = j := fun x hx => List.mem_singleton.mp ((h x).mpr hx)
          rcases fCup with _ | ⟨a, _ | ⟨b, _⟩⟩
          · cases hj_in
          · rw [h_uniq a List.mem_cons_self]
          · exfalso
            have ha := h_uniq a List.mem_cons_self
            have hb := h_uniq b (List.mem_cons_of_mem a List.mem_cons_self)
            rw [List.nodup_cons] at hfCup_nd
            exact hfCup_nd.1 (ha.trans hb.symm ▸ List.mem_cons_self)
        · intro hfEq x
          change x ∈ [j] ↔ x ∈ fCup
          rw [hfEq]

      let emitCnt (hout : List ℕ) (exD : ℕ) : ℕ :=
        let totD := d_old + exD
        let kOut := hout.length
        ((if Nat.beq kOut 0 then
            if Nat.beq totD 1 then [(0 : ℕ)] else []
          else if Nat.ble 2 totD then []
          else
            let allOut1 := bitSum hout
            if Nat.beq totD 1 then [allOut1]
            else hout.map (fun idx => allOut1 - (1 <<< idx))).filter (fun mC => Nat.beq mC (tm hout))).length

      have h_flatMap_cnt : compCnt r_act =
          ((if fCap.length = 0 ∧ fCup.length = 0 then emitCnt (outsOf r_act) 0 else 0) +
           (if fCap.length = 1 ∧ fCup.length = 0 then emitCnt (outsOf r_act) 1 else 0)) +
          (if fCap.length = 0 ∧ fCup.length = 1 then emitCnt (outsOf r_act) 1 else 0) := by
        dsimp only [compCnt, compChoicesOf]
        rw [if_pos rfl]
        let P3 (q : ℕ × ℕ × ℕ × ℕ) : Bool :=
          Nat.beq q.1 (t0 capsA) && Nat.beq q.2.1 (t1 cupsA) && Nat.beq q.2.2.1 (tm (outsOf r_act))
        have h_single_opt : ∀ (exD b0M b1M : ℕ),
            ((let totD := d_old + exD
              if Nat.beq (outsOf r_act).length 0 then
                if Nat.beq totD 1 then [(b0M, b1M, 0, 1)] else []
              else if Nat.ble 2 totD then []
              else
                let allOut1 := bitSum (outsOf r_act)
                if Nat.beq totD 1 then [(b0M, b1M, allOut1, 1)]
                else (outsOf r_act).map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), 1))).filter P3).length =
            if b0M = t0 capsA ∧ b1M = t1 cupsA then emitCnt (outsOf r_act) exD else 0 := by
          intro exD b0M b1M
          have h_mList : (let totD := d_old + exD
              if Nat.beq (outsOf r_act).length 0 then
                if Nat.beq totD 1 then [(b0M, b1M, 0, 1)] else []
              else if Nat.ble 2 totD then []
              else
                let allOut1 := bitSum (outsOf r_act)
                if Nat.beq totD 1 then [(b0M, b1M, allOut1, 1)]
                else (outsOf r_act).map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), 1))) =
              (let totD := d_old + exD
               if Nat.beq (outsOf r_act).length 0 then
                 if Nat.beq totD 1 then [0] else []
               else if Nat.ble 2 totD then []
               else
                 let allOut1 := bitSum (outsOf r_act)
                 if Nat.beq totD 1 then [allOut1]
                 else (outsOf r_act).map (fun idx => allOut1 - (1 <<< idx))).map (fun mC => (b0M, b1M, mC, 1)) := by
            dsimp only
            split_ifs <;> simp [List.map_map]
          rw [h_mList, List.filter_map, List.length_map]
          by_cases h01 : b0M = t0 capsA ∧ b1M = t1 cupsA
          · rw [if_pos h01]
            congr 1
            apply List.filter_congr
            intro mC _
            simp [P3, h01.1, h01.2]
          · rw [if_neg h01]
            apply List.length_eq_zero_iff.mpr
            apply List.filter_eq_nil_iff.mpr
            intro mC _
            simp only [Function.comp_apply, P3, Bool.and_eq_true, Nat.beq_eq]
            rintro ⟨⟨h1, h2⟩, _⟩
            exact h01 ⟨h1, h2⟩
        have h_sum_map_if : ∀ (L : List ℕ) (x0 : ℕ) (_ : x0 ∈ L) (_ : L.Nodup)
            (Q : ℕ → Prop) [DecidablePred Q] (val : ℕ),
            (∀ x ∈ L, Q x ↔ x = x0) →
            (L.map (fun x => if Q x then val else 0)).sum = val := by
          intro L x0 hx0 hL_nd Q _ val hQ
          induction L with
          | nil => cases hx0
          | cons a as ih =>
              rw [List.nodup_cons] at hL_nd
              simp only [List.map_cons, List.sum_cons]
              by_cases hax0 : a = x0
              · subst hax0
                rw [if_pos ((hQ a List.mem_cons_self).mpr rfl)]
                have hz : (as.map (fun x => if Q x then val else 0)).sum = 0 := by
                  apply List.sum_eq_zero
                  intro y hy; rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
                  have hne : x ≠ a := fun h => hL_nd.1 (h ▸ hx)
                  rw [if_neg (fun h => hne ((hQ x (List.mem_cons_of_mem a hx)).mp h))]
                rw [hz, add_zero]
              · rw [if_neg (fun h => hax0 ((hQ a List.mem_cons_self).mp h)), zero_add]
                exact ih (List.mem_cons.mp hx0 |>.resolve_left (Ne.symm hax0)) hL_nd.2
                  (fun x hx => hQ x (List.mem_cons_of_mem a hx))
        have h_len_flatMap : ∀ (opts : List (ℕ × ℕ × ℕ)) (f : (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)),
            ((opts.flatMap f).filter P3).length = (opts.map (fun o => ((f o).filter P3).length)).sum := by
          intro opts f
          induction opts with
          | nil => simp
          | cons o os ih => simp [List.flatMap_cons, List.filter_append, ih]
        rw [h_len_flatMap]
        simp only [List.map_append, List.map_singleton, List.map_map, List.sum_append, List.sum_singleton]
        have h_t0 : ((let totD := d_old + 0
            if Nat.beq (outsOf r_act).length 0 then if Nat.beq totD 1 then [(bitSum capsA, 0, 0, 1)] else []
            else if Nat.ble 2 totD then []
            else
              let allOut1 := bitSum (outsOf r_act)
              if Nat.beq totD 1 then [(bitSum capsA, 0, allOut1, 1)]
              else (outsOf r_act).map (fun idx => (bitSum capsA, 0, allOut1 - (1 <<< idx), 1))).filter P3).length =
            if fCap.length = 0 ∧ fCup.length = 0 then emitCnt (outsOf r_act) 0 else 0 := by
          rw [h_single_opt 0 (bitSum capsA) 0]
          by_cases h : fCap.length = 0 ∧ fCup.length = 0
          · rw [if_pos (h_opt0.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (h_opt0.mp h')), if_neg h]
        have h_t1 : (capsA.map (fun i =>
            ((let totD := d_old + 1
              if Nat.beq (outsOf r_act).length 0 then
                if Nat.beq totD 1 then [(bitSum capsA - (1 <<< i), 0, 0, 1)] else []
              else if Nat.ble 2 totD then []
              else
                let allOut1 := bitSum (outsOf r_act)
                if Nat.beq totD 1 then [(bitSum capsA - (1 <<< i), 0, allOut1, 1)]
                else (outsOf r_act).map (fun idx => (bitSum capsA - (1 <<< i), 0, allOut1 - (1 <<< idx), 1))).filter P3).length)).sum =
            if fCap.length = 1 ∧ fCup.length = 0 then emitCnt (outsOf r_act) 1 else 0 := by
          have h_congr1 : capsA.map (fun i =>
              ((let totD := d_old + 1
                if Nat.beq (outsOf r_act).length 0 then
                  if Nat.beq totD 1 then [(bitSum capsA - (1 <<< i), 0, 0, 1)] else []
                else if Nat.ble 2 totD then []
                else
                  let allOut1 := bitSum (outsOf r_act)
                  if Nat.beq totD 1 then [(bitSum capsA - (1 <<< i), 0, allOut1, 1)]
                  else (outsOf r_act).map (fun idx => (bitSum capsA - (1 <<< i), 0, allOut1 - (1 <<< idx), 1))).filter P3).length) =
              capsA.map (fun i => if fCap = [i] ∧ fCup.length = 0 then emitCnt (outsOf r_act) 1 else 0) := by
            apply List.map_congr_left
            intro i hi
            rw [h_single_opt 1 (bitSum capsA - (1 <<< i)) 0]
            by_cases h : fCap = [i] ∧ fCup.length = 0
            · rw [if_pos ((h_opt1 i hi).mpr h), if_pos h]
            · rw [if_neg (fun h' => h ((h_opt1 i hi).mp h')), if_neg h]
          rw [h_congr1]
          by_cases h10 : fCap.length = 1 ∧ fCup.length = 0
          · rw [if_pos h10]
            obtain ⟨i0, hi0_eq⟩ := (h_len1_iff fCap).mp h10.1
            have hi0_in : i0 ∈ capsA := by
              have : i0 ∈ fCap := by rw [hi0_eq]; exact List.mem_cons_self
              exact (List.mem_filter.mp this).1
            exact h_sum_map_if capsA i0 hi0_in hcapsA_nd (fun i => fCap = [i] ∧ fCup.length = 0) _
              (fun i _ => ⟨fun h => by rw [hi0_eq] at h; exact (List.singleton_inj.mp h.1).symm,
                           fun h => ⟨by rw [hi0_eq, h], h10.2⟩⟩)
          · rw [if_neg h10]
            apply List.sum_eq_zero
            intro y hy; rw [List.mem_map] at hy; obtain ⟨i, _, rfl⟩ := hy
            rw [if_neg]
            rintro ⟨hf1, hf2⟩
            exact h10 ⟨by rw [hf1]; rfl, hf2⟩
        have h_t2 : (cupsA.map (fun j =>
            ((let totD := d_old + 1
              if Nat.beq (outsOf r_act).length 0 then
                if Nat.beq totD 1 then [(bitSum capsA, 1 <<< j, 0, 1)] else []
              else if Nat.ble 2 totD then []
              else
                let allOut1 := bitSum (outsOf r_act)
                if Nat.beq totD 1 then [(bitSum capsA, 1 <<< j, allOut1, 1)]
                else (outsOf r_act).map (fun idx => (bitSum capsA, 1 <<< j, allOut1 - (1 <<< idx), 1))).filter P3).length)).sum =
            if fCap.length = 0 ∧ fCup.length = 1 then emitCnt (outsOf r_act) 1 else 0 := by
          have h_congr2 : cupsA.map (fun j =>
              ((let totD := d_old + 1
                if Nat.beq (outsOf r_act).length 0 then
                  if Nat.beq totD 1 then [(bitSum capsA, 1 <<< j, 0, 1)] else []
                else if Nat.ble 2 totD then []
                else
                  let allOut1 := bitSum (outsOf r_act)
                  if Nat.beq totD 1 then [(bitSum capsA, 1 <<< j, allOut1, 1)]
                  else (outsOf r_act).map (fun idx => (bitSum capsA, 1 <<< j, allOut1 - (1 <<< idx), 1))).filter P3).length) =
              cupsA.map (fun j => if fCap.length = 0 ∧ fCup = [j] then emitCnt (outsOf r_act) 1 else 0) := by
            apply List.map_congr_left
            intro j hj
            rw [h_single_opt 1 (bitSum capsA) (1 <<< j)]
            by_cases h : fCap.length = 0 ∧ fCup = [j]
            · rw [if_pos ((h_opt2 j hj).mpr h), if_pos h]
            · rw [if_neg (fun h' => h ((h_opt2 j hj).mp h')), if_neg h]
          rw [h_congr2]
          by_cases h01 : fCap.length = 0 ∧ fCup.length = 1
          · rw [if_pos h01]
            obtain ⟨j0, hj0_eq⟩ := (h_len1_iff fCup).mp h01.2
            have hj0_in : j0 ∈ cupsA := by
              have : j0 ∈ fCup := by rw [hj0_eq]; exact List.mem_cons_self
              exact (List.mem_filter.mp this).1
            exact h_sum_map_if cupsA j0 hj0_in hcupsA_nd (fun j => fCap.length = 0 ∧ fCup = [j]) _
              (fun j _ => ⟨fun h => by rw [hj0_eq] at h; exact (List.singleton_inj.mp h.2).symm,
                           fun h => ⟨h01.1, by rw [hj0_eq, h]⟩⟩)
          · rw [if_neg h01]
            apply List.sum_eq_zero
            intro y hy; rw [List.mem_map] at hy; obtain ⟨j, _, rfl⟩ := hy
            rw [if_neg]
            rintro ⟨hf1, hf2⟩
            exact h01 ⟨hf1, by rw [hf2]; rfl⟩
        simp only [Function.comp_def, capsA, cupsA] at h_t0 h_t1 h_t2 ⊢
        rw [h_t0, h_t1, h_t2]

      have heNew_eq : eNew = fCap.length + fCup.length := rfl
      rw [h_flatMap_cnt, heNew_eq]
      constructor
      · intro hout0
        have he0 : emitCnt [] 0 = if d_old = 1 then 1 else 0 := by
          dsimp [emitCnt, tm, bitSum, khSumNatList]
          rcases (by omega : d_old = 0 ∨ d_old = 1) with rfl | rfl <;> rfl
        have he1 : emitCnt [] 1 = if d_old = 0 then 1 else 0 := by
          dsimp [emitCnt, tm, bitSum, khSumNatList]
          rcases (by omega : d_old = 0 ∨ d_old = 1) with rfl | rfl <;> rfl
        rw [hout0, he0, he1]
        split_ifs <;> omega
      · intro k_out _ hout1
        have hnz : (1 <<< k_out) ≠ 0 := by rw [Nat.shiftLeft_eq, one_mul]; positivity
        have htm_k : tm [k_out] = if khTestBit outM_in k_out then 1 <<< k_out else 0 := by
          dsimp [tm]
          cases h : khTestBit outM_in k_out <;> simp [h, bitSum, khSumNatList]
        have he0 : emitCnt [k_out] 0 = if khTestBit outM_in k_out = decide (d_old = 1) then 1 else 0 := by
          dsimp only [emitCnt]
          have h1 : bitSum [k_out] = 1 <<< k_out := by simp [bitSum, khSumNatList]
          rw [htm_k, h1]
          simp only [List.map_singleton, Nat.sub_self]
          rcases (by omega : d_old = 0 ∨ d_old = 1) with rfl | rfl <;>
            cases khTestBit outM_in k_out <;> simp [Nat.beq_eq, hnz, Ne.symm hnz]
        have he1 : emitCnt [k_out] 1 = if d_old = 0 ∧ khTestBit outM_in k_out = true then 1 else 0 := by
          dsimp only [emitCnt]
          have h1 : bitSum [k_out] = 1 <<< k_out := by simp [bitSum, khSumNatList]
          rw [htm_k, h1]
          simp only [List.map_singleton, Nat.sub_self]
          rcases (by omega : d_old = 0 ∨ d_old = 1) with rfl | rfl <;>
            cases khTestBit outM_in k_out <;> simp [Nat.beq_eq, hnz]
        rw [hout1, he0, he1]
        have h_arith : ∀ (d c0 c1 : ℕ) (b : Bool), d ≤ 1 →
            ((if c0 = 0 ∧ c1 = 0 then (if b = decide (d = 1) then 1 else 0) else 0) +
             (if c0 = 1 ∧ c1 = 0 then (if d = 0 ∧ b = true then 1 else 0) else 0)) +
            (if c0 = 0 ∧ c1 = 1 then (if d = 0 ∧ b = true then 1 else 0) else 0) =
            if d + (c0 + c1) ≤ 1 ∧ b = decide (d + (c0 + c1) = 1) then 1 else 0 := by
          intro d c0 c1 b hd
          rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
            cases b <;>
            rcases c0 with _ | _ | c0 <;>
            rcases c1 with _ | _ | c1 <;>
            simp <;> omega
        exact h_arith d_old fCap.length fCup.length (khTestBit outM_in k_out) hd_old

    have h_cnt_01 : ∀ rt ∈ roots, compCnt rt = 0 ∨ compCnt rt = 1 := by
      intro rt hrt
      by_cases hrr : rt = r_act
      · subst hrr
        rcases hActOutShape with h0 | ⟨k_out, hk, h1⟩
        · rw [h_act_cnt.1 h0]; split_ifs <;> omega
        · rw [h_act_cnt.2 k_out hk h1]; split_ifs <;> omega
      · rcases hPassShape rt hrt hrr with ⟨i0, hi0, i1, hi1, hc, hu, ho⟩ | ⟨idx, hidx, hc, hu, ho⟩
        · rw [(h_pass_cnt rt hrt hrr).1 i0 hi0 i1 hi1 hc hu ho]; split_ifs <;> omega
        · rw [(h_pass_cnt rt hrt hrr).2 idx hidx hc hu ho]; split_ifs <;> omega

    have h_prod_01 : ∀ (L : List ℕ), (∀ rt ∈ L, compCnt rt = 0 ∨ compCnt rt = 1) →
        ((L.map compCnt).prod = 1 ↔ ∀ rt ∈ L, compCnt rt = 1) ∧
        ((¬ ∀ rt ∈ L, compCnt rt = 1) → (L.map compCnt).prod = 0) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
          obtain ⟨ih1, ih0⟩ := ih (fun rt hrt => hL rt (List.mem_cons_of_mem a hrt))
          have ha_mem : a ∈ a :: as := List.mem_cons_self
          simp only [List.map_cons, List.prod_cons, List.mem_cons]
          rcases hL a ha_mem with ha0 | ha1
          · rw [ha0, zero_mul]
            refine ⟨⟨(fun h => by cases h), (fun h => by have := h a (Or.inl rfl); omega)⟩, fun _ => rfl⟩
          · rw [ha1, one_mul]
            refine ⟨⟨fun hp rt hrt => hrt.elim (fun h => h ▸ ha1) (ih1.mp hp rt),
                     fun hall => ih1.mpr (fun rt hrt => hall rt (Or.inr hrt))⟩,
                    fun hnot => ih0 (fun hall => hnot (fun rt hrt => hrt.elim (fun h => h ▸ ha1) (hall rt)))⟩

    obtain ⟨h_prod_one, h_prod_zero⟩ := h_prod_01 roots h_cnt_01

    have h_all1_iff : (∀ rt ∈ roots, compCnt rt = 1) ↔ (passOk ∧ actOk) := by
      constructor
      · intro hall
        have hpass : passOk := by
          intro rt hrt hrr i0 hi0 i1 hi1
          rcases hPassShape rt hrt hrr with ⟨i0', hi0', i1', hi1', hc, hu, ho⟩ | ⟨_, _, hc, _, _⟩
          · rw [hc, List.mem_singleton] at hi0; subst hi0
            rw [hu, List.mem_singleton] at hi1; subst hi1
            have h1 := hall rt hrt
            rw [(h_pass_cnt rt hrt hrr).1 i0 hi0' i1 hi1' hc hu ho] at h1
            by_contra hne; rw [if_neg hne] at h1; omega
          · rw [hc] at hi0; cases hi0
        refine ⟨hpass, ?_⟩
        have h_out_pass : ∀ idx < nOut, idx ∉ outsOf r_act → khTestBit outM_in idx = false := by
          intro idx hidx hnot
          let r_idx := vRoot.getD (outRoots.getD idx 0) 0
          have hr_mem : r_idx ∈ roots := hvRoot_in _ (hout_lt idx hidx)
          have hidx_in : idx ∈ outsOf r_idx :=
            List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), Eq.mpr Nat.beq_eq rfl⟩
          have hr_ne : r_idx ≠ r_act := fun hEq => hnot (hEq ▸ hidx_in)
          rcases hPassShape r_idx hr_mem hr_ne with ⟨_, _, _, _, _, _, ho⟩ | ⟨idx', hidx', hc, hu, ho⟩
          · rw [ho] at hidx_in; cases hidx_in
          · rw [ho, List.mem_singleton] at hidx_in
            have h1 := hall r_idx hr_mem
            rw [(h_pass_cnt r_idx hr_mem hr_ne).2 idx' hidx' hc hu ho, ← hidx_in] at h1
            by_contra hne; rw [if_neg hne] at h1; omega
        have h1_act := hall r_act hr_act_mem
        rcases hActOutShape with h0 | ⟨k_out, hk, h1⟩
        · refine ⟨?_, ?_⟩
          · intro _
            rw [h_act_cnt.1 h0] at h1_act
            have hd_eq : d_old + eNew = 1 := by by_contra hne; rw [if_neg hne] at h1_act; omega
            refine ⟨hd_eq, ?_⟩
            apply h_mask_ext nOut outM_in 0 houtM_in (by rw [Nat.shiftLeft_eq, one_mul]; positivity)
            intro idx hidx
            rw [h_khTestBit_zero]
            exact h_out_pass idx hidx (by rw [h0]; simp)
          · intro _ hk1; rw [h0] at hk1; cases hk1
        · refine ⟨?_, ?_⟩
          · intro hnil; rw [h1] at hnil; cases hnil
          · intro k' hk'
            have hk_eq : k' = k_out := List.singleton_inj.mp (hk'.symm.trans h1)
            rw [hk_eq]
            rw [h_act_cnt.2 k_out hk h1] at h1_act
            have hcond : d_old + eNew ≤ 1 ∧ khTestBit outM_in k_out = decide (d_old + eNew = 1) := by
              by_contra hne; rw [if_neg hne] at h1_act; omega
            refine ⟨hcond.1, ?_⟩
            have hreq_lt : (if d_old + eNew = 1 then 1 <<< k_out else 0) < (1 <<< nOut) := by
              split_ifs
              · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
                exact Nat.pow_lt_pow_right (by omega) hk
              · rw [Nat.shiftLeft_eq, one_mul]; positivity
            apply h_mask_ext nOut outM_in _ houtM_in hreq_lt
            intro idx hidx
            by_cases hidx_eq : idx = k_out
            · subst hidx_eq
              rw [hcond.2]
              by_cases hd1 : d_old + eNew = 1
              · rw [if_pos hd1, h_khTestBit_single, decide_eq_true rfl, decide_eq_true hd1]
              · rw [if_neg hd1, h_khTestBit_zero, decide_eq_false hd1]
            · have hnot : idx ∉ outsOf r_act := by rw [h1, List.mem_singleton]; exact hidx_eq
              rw [h_out_pass idx hidx hnot]
              split_ifs
              · rw [h_khTestBit_single, decide_eq_false hidx_eq]
              · rw [h_khTestBit_zero]
      · rintro ⟨hpass, hact⟩ rt hrt
        by_cases hrr : rt = r_act
        · subst hrr
          rcases hActOutShape with h0 | ⟨k_out, hk, h1⟩
          · rw [h_act_cnt.1 h0, if_pos (hact.1 h0).1]
          · have ha := hact.2 k_out h1
            rw [h_act_cnt.2 k_out hk h1, if_pos]
            refine ⟨ha.1, ?_⟩
            rw [ha.2]
            by_cases hd1 : d_old + eNew = 1
            · rw [if_pos hd1, h_khTestBit_single, decide_eq_true rfl, decide_eq_true hd1]
            · rw [if_neg hd1, h_khTestBit_zero, decide_eq_false hd1]
        · rcases hPassShape rt hrt hrr with ⟨i0, hi0, i1, hi1, hc, hu, ho⟩ | ⟨idx, hidx, hc, hu, ho⟩
          · rw [(h_pass_cnt rt hrt hrr).1 i0 hi0 i1 hi1 hc hu ho, if_pos]
            exact hpass rt hrt hrr i0 (by rw [hc]; exact List.mem_cons_self) i1 (by rw [hu]; exact List.mem_cons_self)
          · rw [(h_pass_cnt rt hrt hrr).2 idx hidx hc hu ho, if_pos]
            rcases hActOutShape with h0 | ⟨k_out, hk, h1⟩
            · rw [(hact.1 h0).2, h_khTestBit_zero]
            · have ha := hact.2 k_out h1
              have hne : idx ≠ k_out := by
                intro hEq
                have hin1 : idx ∈ outsOf r_act := by rw [h1, hEq]; exact List.mem_cons_self
                have hin2 : idx ∈ outsOf rt := by rw [ho]; exact List.mem_cons_self
                rw [List.mem_filter] at hin1 hin2
                exact hrr ((Nat.eq_of_beq_eq_true hin2.2).symm.trans (Nat.eq_of_beq_eq_true hin1.2))
              rw [ha.2]
              split_ifs
              · rw [h_khTestBit_single, decide_eq_false hne]
              · rw [h_khTestBit_zero]

    rw [hwSum_eq_prod]
    constructor
    · intro hok
      rw [h_prod_one.mpr (h_all1_iff.mpr hok)]
      norm_num
    · intro hnok
      rw [h_prod_zero (fun hall => hnok (h_all1_iff.mp hall))]
      norm_num

  
  intro hTF hUF hCob hMG crs cs c s hSub hOrbPrev hOrbNew hSurgPrev hSurgNew
    hBridge hExt hDotPrev hDotNew v0 f0_prev v1 f1_prev res b0 b1 outM
    hLbl0 hLbl1 _hHom bPrev crs' m M0 M1 sm0 sm1 hb0 hb1 houtM f0' f1'

  
  let col := subFrontierCol crs cs
  let bNew := subFrontier crs'
  let col' := subFrontierCol crs' (cs ++ [s])
  let v0' := v0 ++ [res]
  let v1' := v1 ++ [res]
  let kB := bPrev.length
  let nNodes := kB + 4
  let ι := cpucUstNodePort crs
  obtain ⟨hSubPrev, hAllArcs, hMNew_bip, _, _, hCobId, _, _⟩ := hCob.2.2.2 crs cs c s hSub
  have hBipPrev : IsBipartiteFrontier bPrev col := hCob.2.1 crs cs hSubPrev
  have hBipNew : IsBipartiteFrontier bNew col' := hCob.2.1 crs' (cs ++ [s]) hSub
  have hv0_len : v0.length = m := hLbl0.1
  have hv1_len : v1.length = m := hLbl1.1
  have hm_succ : crs'.length = m + 1 := by simp [crs', m]
  have hv0'_len : v0'.length = crs'.length := by simp [v0', crs', hv0_len, m]
  have hv1'_len : v1'.length = crs'.length := by simp [v1', crs', hv1_len, m]

  have hOrbPrevV0 := hOrbPrev.2.2.2.2.2.2.2 v0 hv0_len
  have hOrbPrevV1 := hOrbPrev.2.2.2.2.2.2.2 v1 hv1_len
  have hOrbNewV0 := hOrbNew.2.2.2.2.2.2.2 v0' hv0'_len
  have hOrbNewV1 := hOrbNew.2.2.2.2.2.2.2 v1' hv1'_len
  have hM0_bip : IsBipartiteMatching bPrev col M0 := hOrbPrevV0.2.2.2.2.2.2.2.1
  have hM1_bip : IsBipartiteMatching bPrev col M1 := hOrbPrevV1.2.2.2.2.2.2.2.1

  obtain ⟨hLbl0', _, hmNew0, _, _, _, hExtA0, hExtL0⟩ := hExt.1 v0 f0_prev res b0 hLbl0 hb0
  obtain ⟨hLbl1', _, hmNew1, _, _, _, hExtA1, hExtL1⟩ := hExt.1 v1 f1_prev res b1 hLbl1 hb1
  have houtM' : outM < (1 <<< (khCyclesOfMatchings sm0.mNew sm1.mNew).length) := by
    rw [hmNew0, hmNew1]
    exact houtM

  
  have h_same_iff : ∀ (D_s : PlanarDiagram) (w : List Bool) (p q : ℕ),
      sameCircleFlat D_s w p q = true ↔ q ∈ circleOfFlat D_s w p :=
    fun D_s w p q => List.contains_iff_mem

  have h_same_false_iff : ∀ (D_s : PlanarDiagram) (w : List Bool) (p q : ℕ),
      sameCircleFlat D_s w p q = false ↔ q ∉ circleOfFlat D_s w p := by
    intro D_s w p q
    rw [Bool.eq_false_iff, Ne, h_same_iff]

  have h_open_false_iff : ∀ (D_s : PlanarDiagram) (w : List Bool) (p : ℕ),
      cpucIsOpenOrbit D_s w p = false ↔ ∀ x ∈ circleOfFlat D_s w p, sigmaArcFlat D_s x ≠ x := by
    intro D_s w p
    unfold cpucIsOpenOrbit
    rw [Bool.not_eq_false', List.all_eq_true]
    constructor
    · intro h x hx hEq
      have hx' := h x hx
      have hbeq_t : Nat.beq x x = true := Eq.mpr Nat.beq_eq rfl
      rw [hEq, hbeq_t] at hx'
      cases hx'
    · intro h x hx
      cases hbeq : Nat.beq (sigmaArcFlat D_s x) x
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hbeq) (h x hx)

  have h_open_true_iff : ∀ (D_s : PlanarDiagram) (w : List Bool) (p : ℕ),
      cpucIsOpenOrbit D_s w p = true ↔ ∃ x ∈ circleOfFlat D_s w p, sigmaArcFlat D_s x = x := by
    intro D_s w p
    constructor
    · intro h
      by_contra hnone
      push_neg at hnone
      rw [(h_open_false_iff D_s w p).mpr hnone] at h
      cases h
    · rintro ⟨x, hx, hEq⟩
      cases h : cpucIsOpenOrbit D_s w p
      · exact absurd hEq ((h_open_false_iff D_s w p).mp h x hx)
      · rfl

  have h_open_congr : ∀ (D_s : PlanarDiagram) (w1 w2 : List Bool) (p1 p2 : ℕ),
      (∀ x, x ∈ circleOfFlat D_s w1 p1 ↔ x ∈ circleOfFlat D_s w2 p2) →
      cpucIsOpenOrbit D_s w1 p1 = cpucIsOpenOrbit D_s w2 p2 := by
    intro D_s w1 w2 p1 p2 hEq
    cases h2 : cpucIsOpenOrbit D_s w2 p2
    · rw [h_open_false_iff] at h2 ⊢
      exact fun x hx => h2 x ((hEq x).mp hx)
    · rw [h_open_true_iff] at h2 ⊢
      obtain ⟨x, hx, hsx⟩ := h2
      exact ⟨x, (hEq x).mpr hx, hsx⟩

  have h_orb_symm_prev : ∀ (w : List Bool), w.length = m →
      ∀ p q : ℕ, p < 4 * m → q < 4 * m →
      (q ∈ circleOfFlat crs w p ↔ p ∈ circleOfFlat crs w q) := by
    intro w hw p q hp hq
    rw [← h_same_iff, ← h_same_iff, (hOrbPrev.2.2.2.2.2.2.2 w hw).2.1 p q hp hq]

  have h_orb_eq_prev : ∀ (w : List Bool), w.length = m →
      ∀ p q : ℕ, p < 4 * m → q ∈ circleOfFlat crs w p →
      ∀ x : ℕ, x ∈ circleOfFlat crs w q ↔ x ∈ circleOfFlat crs w p := by
    intro w hw p q hp hqp x
    have hO := hOrbPrev.2.2.2.2.2.2.2 w hw
    have hq : q < 4 * m := ((hO.1 p hp).2.2.2.2.2.1 q hqp).1
    have hpq : p ∈ circleOfFlat crs w q := (h_orb_symm_prev w hw p q hp hq).mp hqp
    constructor
    · intro hxq
      exact (h_same_iff _ _ _ _).mp
        (hO.2.2.1 p q x hp ((h_same_iff _ _ _ _).mpr hqp) ((h_same_iff _ _ _ _).mpr hxq))
    · intro hxp
      exact (h_same_iff _ _ _ _).mp
        (hO.2.2.1 q p x hq ((h_same_iff _ _ _ _).mpr hpq) ((h_same_iff _ _ _ _).mpr hxp))

  have h_orb_symm_new : ∀ (w : List Bool), w.length = crs'.length →
      ∀ p q : ℕ, p < 4 * crs'.length → q < 4 * crs'.length →
      (q ∈ circleOfFlat crs' w p ↔ p ∈ circleOfFlat crs' w q) := by
    intro w hw p q hp hq
    rw [← h_same_iff, ← h_same_iff, (hOrbNew.2.2.2.2.2.2.2 w hw).2.1 p q hp hq]

  have h_orb_eq_new : ∀ (w : List Bool), w.length = crs'.length →
      ∀ p q : ℕ, p < 4 * crs'.length → q ∈ circleOfFlat crs' w p →
      ∀ x : ℕ, x ∈ circleOfFlat crs' w q ↔ x ∈ circleOfFlat crs' w p := by
    intro w hw p q hp hqp x
    have hO := hOrbNew.2.2.2.2.2.2.2 w hw
    have hq : q < 4 * crs'.length := ((hO.1 p hp).2.2.2.2.2.1 q hqp).1
    have hpq : p ∈ circleOfFlat crs' w q := (h_orb_symm_new w hw p q hp hq).mp hqp
    constructor
    · intro hxq
      exact (h_same_iff _ _ _ _).mp
        (hO.2.2.1 p q x hp ((h_same_iff _ _ _ _).mpr hqp) ((h_same_iff _ _ _ _).mpr hxq))
    · intro hxp
      exact (h_same_iff _ _ _ _).mp
        (hO.2.2.1 q p x hq ((h_same_iff _ _ _ _).mpr hpq) ((h_same_iff _ _ _ _).mpr hxp))

  
  have h_port_meets_node : ∀ (w : List Bool) (res_w : Bool), w.length = m →
      ∀ q < 4 * (m + 1), (4 * m ≤ q ∨ cpucIsOpenOrbit crs w q = true) →
      ∃ nd0 < nNodes, q ∈ circleOfFlat crs' (w ++ [res_w]) (ι nd0) := by
    intro w res_w hw q hq hcond
    have hw'_len : (w ++ [res_w]).length = crs'.length := by simp [crs', hw, m]
    by_cases hge : 4 * m ≤ q
    · obtain ⟨nd0, hnd0, hι_eq⟩ := (hBridge.2.2.2.2.1 q hq).mpr (Or.inl hge)
      refine ⟨nd0, hnd0, ?_⟩
      dsimp only [ι]
      rw [hι_eq]
      have hq' : q < 4 * crs'.length := by rw [hm_succ]; exact hq
      exact ((hOrbNew.2.2.2.2.2.2.2 (w ++ [res_w]) hw'_len).1 q hq').2.2.2.2.1
    · have hqm : q < 4 * m := by omega
      have hopen : cpucIsOpenOrbit crs w q = true := hcond.resolve_left hge
      have hOw := hOrbPrev.2.2.2.2.2.2.2 w hw
      obtain ⟨ha_mem, hpa_in⟩ := hOw.2.2.2.2.2.2.2.2.2 q hqm hopen
      obtain ⟨nd0, hnd0_lt, hnd0_eq⟩ := List.mem_iff_getElem.mp ha_mem
      have hnd0_kB : nd0 < kB := hnd0_lt
      have hnd0_nodes : nd0 < nNodes := by dsimp [nNodes]; omega
      have hgetD : bPrev.getD nd0 0 = cpucOrbitBdryArc crs w q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnd0_lt]
        exact hnd0_eq
      have hι_nd0 : ι nd0 = cpucSubPortOfArc crs (cpucOrbitBdryArc crs w q) := by
        unfold ι cpucUstNodePort
        rw [if_pos hnd0_lt, hgetD]
      have hpa_lt : ι nd0 < 4 * m := by
        rw [hι_nd0]
        exact (hOrbPrev.2.2.2.2.1 _ ha_mem).1
      rw [← hι_nd0] at hpa_in
      have hq_in_prev : q ∈ circleOfFlat crs w (ι nd0) :=
        (h_orb_symm_prev w hw q (ι nd0) hqm hpa_lt).mp hpa_in
      exact ⟨nd0, hnd0_nodes, (hBridge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w res_w hw).2.2.2.2.1 nd0 hnd0_kB q hq_in_prev⟩

  
  have hClause1 : cpucSubEdgeCoeff crs' v0' f0' v1' f1' m outM = 0 := by
    unfold cpucSubEdgeCoeff
    dsimp only
    by_cases hcond : (!(m < crs'.length) || v0'.getD m false || !(v1' == v0'.set m true)) = true
    · rw [if_pos hcond]
    · exfalso
      have hcondF : (!(m < crs'.length) || v0'.getD m false || !(v1' == v0'.set m true)) = false :=
        Bool.eq_false_iff.mpr hcond
      obtain ⟨h12, hnotBeq⟩ := Bool.or_eq_false_iff.mp hcondF
      obtain ⟨_, hv0'm⟩ := Bool.or_eq_false_iff.mp h12
      have hBeq : (v1' == v0'.set m true) = true := by simpa using hnotBeq
      have hEq : v1' = v0'.set m true := beq_iff_eq.mp hBeq
      have hv0'm_eq : v0'.getD m false = res := by
        dsimp [v0']
        rw [List.getD_append_right v0 [res] false m (le_of_eq hv0_len), hv0_len, Nat.sub_self]
        rfl
      have hresF : res = false := by rw [← hv0'm_eq]; exact hv0'm
      have hGetEq := congrArg (fun l : List Bool => l.getD m false) hEq
      have hLHS : v1'.getD m false = false := by
        dsimp [v1']
        rw [List.getD_append_right v1 [res] false m (le_of_eq hv1_len), hv1_len, Nat.sub_self, hresF]
        rfl
      have hRHS : (v0'.set m true).getD m false = true := by
        have hmLt : m < v0'.length := by simp [v0', hv0_len]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set, if_pos rfl, if_pos hmLt]
        rfl
      rw [hLHS, hRHS] at hGetEq
      exact Bool.false_ne_true hGetEq

  refine ⟨hClause1, ?_⟩

  
  intro r hr
  have hr' : r < crs'.length := by rw [hm_succ]; omega
  let g_r : ℕ → ℚ := fun mF =>
    if mF < (1 <<< (khCyclesOfMatchings M0 M1).length) then
      (cpucSubEdgeCoeff crs v0 f0_prev v1 f1_prev r mF : ℚ)
    else 0
  change horizAttachMap bPrev c res M0 M1 g_r b0 b1 outM =
    (cpucSubEdgeCoeff crs' v0' f0' v1' f1' r outM : ℚ)

  have h_horiz_zero : (∀ mF, cpucSubEdgeCoeff crs v0 f0_prev v1 f1_prev r mF = 0) →
      horizAttachMap bPrev c res M0 M1 g_r b0 b1 outM = 0 := by
    intro hAll0
    unfold horizAttachMap
    dsimp only
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨mF, _, rfl⟩ := hx
    have hg0 : g_r mF = 0 := by
      dsimp [g_r]
      split_ifs
      · rw [hAll0 mF, Int.cast_zero]
      · rfl
    rw [hg0, zero_mul]

  have hv0'_r : v0'.getD r false = v0.getD r false := by
    dsimp [v0']
    exact List.getD_append v0 [res] false r (by rw [hv0_len]; exact hr)

  have hv0'_set : v0'.set r true = v0.set r true ++ [res] := by
    dsimp [v0']
    rw [List.set_append, if_pos (by rw [hv0_len]; exact hr)]

  by_cases hv0_r_true : v0.getD r false = true
  · have hOld0 : ∀ mF, cpucSubEdgeCoeff crs v0 f0_prev v1 f1_prev r mF = 0 := by
      intro mF
      unfold cpucSubEdgeCoeff
      dsimp only
      have hcond : (!(r < crs.length) || v0.getD r false || !(v1 == v0.set r true)) = true := by
        rw [hv0_r_true]; simp
      rw [if_pos hcond]
    have hNew0 : cpucSubEdgeCoeff crs' v0' f0' v1' f1' r outM = 0 := by
      unfold cpucSubEdgeCoeff
      dsimp only
      have hcond : (!(r < crs'.length) || v0'.getD r false || !(v1' == v0'.set r true)) = true := by
        rw [hv0'_r, hv0_r_true]; simp
      rw [if_pos hcond]
    rw [h_horiz_zero hOld0, hNew0, Int.cast_zero]

  have hv0_r : v0.getD r false = false := Bool.eq_false_iff.mpr hv0_r_true
  have hv0'_r_false : v0'.getD r false = false := by rw [hv0'_r, hv0_r]

  by_cases hv1_eq : v1 = v0.set r true
  swap
  · have hOld0 : ∀ mF, cpucSubEdgeCoeff crs v0 f0_prev v1 f1_prev r mF = 0 := by
      intro mF
      unfold cpucSubEdgeCoeff
      dsimp only
      have hbeqF : (v1 == v0.set r true) = false := beq_eq_false_iff_ne.mpr hv1_eq
      have hcond : (!(r < crs.length) || v0.getD r false || !(v1 == v0.set r true)) = true := by
        rw [hbeqF]; simp
      rw [if_pos hcond]
    have hv1'_ne : v1' ≠ v0'.set r true := by
      rw [hv0'_set]
      intro hEq
      exact hv1_eq (List.append_cancel_right hEq)
    have hNew0 : cpucSubEdgeCoeff crs' v0' f0' v1' f1' r outM = 0 := by
      unfold cpucSubEdgeCoeff
      dsimp only
      have hbeqF : (v1' == v0'.set r true) = false := beq_eq_false_iff_ne.mpr hv1'_ne
      have hcond : (!(r < crs'.length) || v0'.getD r false || !(v1' == v0'.set r true)) = true := by
        rw [hbeqF]; simp
      rw [if_pos hcond]
    rw [h_horiz_zero hOld0, hNew0, Int.cast_zero]

  have hv1'_eq : v1' = v0'.set r true := by dsimp [v1']; rw [hv0'_set, hv1_eq]

  
  let negBefore := ((crs.take r).filter (fun x => !crossingIsPos x)).length
  let onesBefore := ((v0.take r).filter (fun b => b)).length
  let sgn : ℤ := if (onesBefore + negBefore) % 2 == 0 then 1 else -1
  have h_take_crs : crs'.take r = crs.take r :=
    List.take_append_of_le_length (le_of_lt hr)
  have h_take_v0 : v0'.take r = v0.take r :=
    List.take_append_of_le_length (by rw [hv0_len]; exact le_of_lt hr)

  let p0 := 4 * r
  let p1 := 4 * r + 1
  let p2 := 4 * r + 2
  have hp0_m : p0 < 4 * m := by dsimp [p0]; omega
  have hp1_m : p1 < 4 * m := by dsimp [p1]; omega
  have hp2_m : p2 < 4 * m := by dsimp [p2]; omega
  have hp0_m' : p0 < 4 * crs'.length := by rw [hm_succ]; dsimp [p0]; omega
  have hp1_m' : p1 < 4 * crs'.length := by rw [hm_succ]; dsimp [p1]; omega
  have hp2_m' : p2 < 4 * crs'.length := by rw [hm_succ]; dsimp [p2]; omega

  have hBrV0 := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 v0 res hv0_len
  have hBrV1 := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 v1 res hv1_len
  have hSgPrev := hSurgPrev v0 r hv0_len hr hv0_r
  have hSgNew := hSurgNew v0' r hv0'_len hr' hv0'_r_false

  
  have h_typeA_passive : ∀ q < 4 * m,
      cpucIsOpenOrbit crs v0 q = false →
      (q ∉ circleOfFlat crs' v0' p0 → q ∉ circleOfFlat crs' v0' p2 →
        q ∉ circleOfFlat crs v0 p0 ∧ q ∉ circleOfFlat crs v0 p2 ∧
        cpucIsOpenOrbit crs v1 q = false ∧
        f0'.getD q false = f0_prev.getD q false ∧
        f1'.getD q false = f1_prev.getD q false) ∧
      (q ∉ circleOfFlat crs v0 p0 → q ∉ circleOfFlat crs v0 p2 →
        q ∉ circleOfFlat crs' v0' p0 ∧ q ∉ circleOfFlat crs' v0' p2 ∧
        cpucIsOpenOrbit crs' v0' q = false ∧
        cpucIsOpenOrbit crs v1 q = false ∧
        f0'.getD q false = f0_prev.getD q false ∧
        f1'.getD q false = f1_prev.getD q false) := by
    intro q hqm hq_cl
    obtain ⟨hq_eq_v0', hq_cl'⟩ := hBrV0.2.2.2.1 q hqm hq_cl
    have hq_m' : q < 4 * crs'.length := by rw [hm_succ]; omega
    have h_p0_iff : q ∈ circleOfFlat crs' v0' p0 ↔ q ∈ circleOfFlat crs v0 p0 := by
      rw [h_orb_symm_new v0' hv0'_len p0 q hp0_m' hq_m', hq_eq_v0' p0,
          h_orb_symm_prev v0 hv0_len q p0 hqm hp0_m]
    have h_p2_iff : q ∈ circleOfFlat crs' v0' p2 ↔ q ∈ circleOfFlat crs v0 p2 := by
      rw [h_orb_symm_new v0' hv0'_len p2 q hp2_m' hq_m', hq_eq_v0' p2,
          h_orb_symm_prev v0 hv0_len q p2 hqm hp2_m]
    constructor
    · intro hnp0' hnp2'
      have hnp0 : q ∉ circleOfFlat crs v0 p0 := fun h => hnp0' (h_p0_iff.mpr h)
      have hnp2 : q ∉ circleOfFlat crs v0 p2 := fun h => hnp2' (h_p2_iff.mpr h)
      have h_v1_eq : ∀ x, x ∈ circleOfFlat crs v1 q ↔ x ∈ circleOfFlat crs v0 q := by
        rw [hv1_eq]; exact hSgPrev.1 q hqm hnp0 hnp2
      have hq_cl_v1 : cpucIsOpenOrbit crs v1 q = false := by
        rw [h_open_congr crs v1 v0 q q h_v1_eq, hq_cl]
      exact ⟨hnp0, hnp2, hq_cl_v1, hExtA0 q hqm hq_cl, hExtA1 q hqm hq_cl_v1⟩
    · intro hnp0 hnp2
      have hnp0' : q ∉ circleOfFlat crs' v0' p0 := fun h => hnp0 (h_p0_iff.mp h)
      have hnp2' : q ∉ circleOfFlat crs' v0' p2 := fun h => hnp2 (h_p2_iff.mp h)
      have h_v1_eq : ∀ x, x ∈ circleOfFlat crs v1 q ↔ x ∈ circleOfFlat crs v0 q := by
        rw [hv1_eq]; exact hSgPrev.1 q hqm hnp0 hnp2
      have hq_cl_v1 : cpucIsOpenOrbit crs v1 q = false := by
        rw [h_open_congr crs v1 v0 q q h_v1_eq, hq_cl]
      exact ⟨hnp0', hnp2', hq_cl', hq_cl_v1, hExtA0 q hqm hq_cl, hExtA1 q hqm hq_cl_v1⟩

  by_cases hAgreeOld : CpucUstPassiveAgree crs v0 f0_prev f1_prev r
  swap
  · have hOld0 : ∀ mF, cpucSubEdgeCoeff crs v0 f0_prev v1 f1_prev r mF = 0 :=
      fun mF => (hDotPrev v0 f0_prev v1 f1_prev r mF hLbl0 hLbl1 hr hv0_r hv1_eq).1 hAgreeOld
    have hNotAgreeNew : ¬CpucUstPassiveAgree crs' v0' f0' f1' r := by
      intro hAgreeNew
      apply hAgreeOld
      intro q hqm hq_cl hnp0 hnp2
      obtain ⟨hnp0', hnp2', hq_cl', _, hf0q, hf1q⟩ := (h_typeA_passive q hqm hq_cl).2 hnp0 hnp2
      have hqm' : q < 4 * crs'.length := by rw [hm_succ]; omega
      have hEq' := hAgreeNew q hqm' hq_cl' hnp0' hnp2'
      rw [hf0q, hf1q] at hEq'
      exact hEq'
    have hNew0 : cpucSubEdgeCoeff crs' v0' f0' v1' f1' r outM = 0 :=
      (hDotNew v0' f0' v1' f1' r outM hLbl0' hLbl1' hr' hv0'_r_false hv1'_eq).1 hNotAgreeNew
    rw [h_horiz_zero hOld0, hNew0, Int.cast_zero]

  
  by_cases hOpen : cpucIsOpenOrbit crs v0 p0 = true ∨ cpucIsOpenOrbit crs v0 p2 = true
  swap
  · 
    have ho0 : cpucIsOpenOrbit crs v0 p0 = false :=
      Bool.eq_false_iff.mpr (fun h => hOpen (Or.inl h))
    have ho2 : cpucIsOpenOrbit crs v0 p2 = false :=
      Bool.eq_false_iff.mpr (fun h => hOpen (Or.inr h))
    have hM1_eq_M0 : M1 = M0 ∧ cpucIsOpenOrbit crs v1 p0 = false ∧
        (sameCircleFlat crs v0 p0 p2 = true → cpucIsOpenOrbit crs v1 p1 = false) := by
      dsimp [M0, M1]
      rw [hv1_eq]
      cases hsc : sameCircleFlat crs v0 p0 p2
      · have hand : (cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2) = false := by
          rw [ho0]; rfl
        obtain ⟨hMeq, hCeq⟩ := (hSgPrev.2.1 hsc).1 hand
        refine ⟨hMeq, ?_, fun h => by cases h⟩
        rw [h_open_false_iff]
        intro x hx
        rcases (hCeq x).mp hx with hx0 | hx2
        · exact (h_open_false_iff crs v0 p0).mp ho0 x hx0
        · exact (h_open_false_iff crs v0 p2).mp ho2 x hx2
      · obtain ⟨hMeq, _, _, hCl, _⟩ := hSgPrev.2.2 hsc
        obtain ⟨hCl0, hCl1⟩ := hCl ho0
        exact ⟨hMeq, hCl0, fun _ => hCl1⟩
    obtain ⟨hM_eq, ho0_v1, ho1_v1⟩ := hM1_eq_M0
    have hsm_eq : sm1 = sm0 := by dsimp [sm0, sm1]; rw [hM_eq]

    
    let dOld := cpucUstActDots crs v0 f0_prev v1 f1_prev r
    have hDotOldCl := (hDotPrev v0 f0_prev v1 f1_prev r · hLbl0 hLbl1 hr hv0_r hv1_eq)
    have hc0_pos : 0 < 1 <<< (khCyclesOfMatchings M0 M0).length := by
      rw [Nat.shiftLeft_eq, one_mul]; positivity
    let c0 : ℚ := if dOld = 1 then (sgn : ℚ) else 0
    have hg_eq : g_r = fun mF => c0 * cobIdQ mF := by
      funext mF
      dsimp [g_r, c0, cobIdQ]
      rw [hM_eq]
      have hCoeff := (hDotOldCl mF).2.1 hAgreeOld ho0 ho2
      by_cases hmF0 : mF = 0
      · subst hmF0
        rw [if_pos hc0_pos, if_pos rfl, mul_one, hCoeff]
        by_cases hd1 : dOld = 1
        · rw [if_pos ⟨hd1, rfl⟩, if_pos hd1]
        · rw [if_neg (fun h => hd1 h.1), if_neg hd1, Int.cast_zero]
      · rw [if_neg hmF0, mul_zero]
        split_ifs with hlt
        · rw [hCoeff, if_neg (fun h => hmF0 h.2), Int.cast_zero]
        · rfl
    have hLHS_eval : horizAttachMap bPrev c res M0 M1 g_r b0 b1 outM =
        if dOld = 1 ∧ b0 = b1 ∧ outM = 0 then (sgn : ℚ) else 0 := by
      have h_map_scale : ∀ (f : ℕ → ℚ),
          horizAttachMap bPrev c res M0 M0 (fun mF => c0 * f mF) b0 b1 outM =
            c0 * horizAttachMap bPrev c res M0 M0 f b0 b1 outM := by
        intro f
        unfold horizAttachMap
        dsimp only
        have h_assoc : ∀ mF w : ℚ, (c0 * mF) * w = c0 * (mF * w) := fun _ _ => mul_assoc _ _ _
        simp only [h_assoc]
        exact List.sum_map_mul_left _ _ c0
      have hb1' : b1 < 1 <<< sm0.loops.length := by rw [← hsm_eq]; exact hb1
      have hId := congrFun (hCobId M0 res b0 b1 hM0_bip hb0 hb1') outM
      have h1 : horizAttachMap bPrev c res M0 M1 g_r b0 b1 outM =
          horizAttachMap bPrev c res M0 M0 (fun mF => c0 * cobIdQ mF) b0 b1 outM := by
        rw [hg_eq, hM_eq]
      rw [h1, h_map_scale cobIdQ, hId]
      by_cases hd1 : dOld = 1 <;> by_cases hb_eq : b0 = b1 <;> by_cases ho_eq : outM = 0 <;>
        simp [c0, cobIdQ, hd1, hb_eq, ho_eq]

    
    obtain ⟨hp0_eq', ho0'⟩ := hBrV0.2.2.2.1 p0 hp0_m ho0
    obtain ⟨hp2_eq', ho2'⟩ := hBrV0.2.2.2.1 p2 hp2_m ho2
    have hsc_eq : sameCircleFlat crs' v0' p0 p2 = sameCircleFlat crs v0 p0 p2 := by
      cases hsc : sameCircleFlat crs v0 p0 p2
      · rw [h_same_false_iff] at hsc ⊢
        exact fun h => hsc ((hp0_eq' p2).mp h)
      · rw [h_same_iff] at hsc ⊢
        exact (hp0_eq' p2).mpr hsc
    have ho0_v1' : cpucIsOpenOrbit crs' v1' p0 = false := (hBrV1.2.2.2.1 p0 hp0_m ho0_v1).2
    have hdAct_eq : cpucUstActDots crs' v0' f0' v1' f1' r = dOld := by
      dsimp only [dOld, cpucUstActDots]
      have hf0_p0 := hExtA0 p0 hp0_m ho0
      have hf0_p2 := hExtA0 p2 hp2_m ho2
      have hf1_p0 := hExtA1 p0 hp0_m ho0_v1
      change (let dIn0 := if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0
        let dIn2 := if !sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0
        let dOut0 := if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0
        let dOut1 := if sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0
        dIn0 + dIn2 + dOut0 + dOut1) =
        (let dIn0 := if !cpucIsOpenOrbit crs v0 p0 && !f0_prev.getD p0 false then 1 else 0
        let dIn2 := if !sameCircleFlat crs v0 p0 p2 && !cpucIsOpenOrbit crs v0 p2 && !f0_prev.getD p2 false then 1 else 0
        let dOut0 := if !cpucIsOpenOrbit crs v1 p0 && f1_prev.getD p0 false then 1 else 0
        let dOut1 := if sameCircleFlat crs v0 p0 p2 && !cpucIsOpenOrbit crs v1 p1 && f1_prev.getD p1 false then 1 else 0
        dIn0 + dIn2 + dOut0 + dOut1)
      dsimp only
      rw [ho0', ho2', ho0, ho2, hsc_eq, ho0_v1', ho0_v1, hf0_p0, hf0_p2, hf1_p0]
      cases hsc : sameCircleFlat crs v0 p0 p2
      · simp
      · have ho1 := ho1_v1 hsc
        have ho1' := (hBrV1.2.2.2.1 p1 hp1_m ho1).2
        have hf1_p1 := hExtA1 p1 hp1_m ho1
        rw [ho1', ho1, hf1_p1]

    
    have h_nd_v1_eq_v0 : ∀ nd < kB, ∀ x, x ∈ circleOfFlat crs v1 (ι nd) ↔ x ∈ circleOfFlat crs v0 (ι nd) := by
      intro nd hnd x
      have ha_mem : bPrev.getD nd 0 ∈ bPrev := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnd]
        exact List.getElem_mem hnd
      have hι_eq : ι nd = cpucSubPortOfArc crs (bPrev.getD nd 0) := by
        unfold ι cpucUstNodePort; rw [if_pos hnd]
      have hι_lt : ι nd < 4 * m := by rw [hι_eq]; exact (hOrbPrev.2.2.2.2.1 _ ha_mem).1
      have hι_fix : sigmaArcFlat crs (ι nd) = ι nd := by
        rw [hOrbPrev.2.2.2.1 (ι nd) hι_lt |>.2.2.2.1, hι_eq,
            (hOrbPrev.2.2.2.2.1 _ ha_mem).2.1]
        exact ha_mem
      have hnp0 : ι nd ∉ circleOfFlat crs v0 p0 :=
        fun h => (h_open_false_iff crs v0 p0).mp ho0 (ι nd) h hι_fix
      have hnp2 : ι nd ∉ circleOfFlat crs v0 p2 :=
        fun h => (h_open_false_iff crs v0 p2).mp ho2 (ι nd) h hι_fix
      rw [hv1_eq]
      exact hSgPrev.1 (ι nd) hι_lt hnp0 hnp2 x

    have h_lift_v1_eq_v0 : ∀ nd0 < nNodes, ∀ x < 4 * (m + 1),
        x ∈ circleOfFlat crs' v1' (ι nd0) ↔ x ∈ circleOfFlat crs' v0' (ι nd0) := by
      intro nd0 hnd0 x hx
      rw [hBrV1.2.2.2.2.2.2.1 nd0 hnd0 x hx, hBrV0.2.2.2.2.2.2.1 nd0 hnd0 x hx]
      have hR_eq : (fun u w : ℕ => u < nNodes ∧ w < nNodes ∧
          (cpucUstMatchAdj bPrev M1 res u = w ∨ (u, w) ∈ (khSmoothCrossing bPrev [] c false).glues ∨
            (w, u) ∈ (khSmoothCrossing bPrev [] c false).glues)) =
          (fun u w : ℕ => u < nNodes ∧ w < nNodes ∧
          (cpucUstMatchAdj bPrev M0 res u = w ∨ (u, w) ∈ (khSmoothCrossing bPrev [] c false).glues ∨
            (w, u) ∈ (khSmoothCrossing bPrev [] c false).glues)) := by
        rw [hM_eq]
      rw [hR_eq]
      constructor
      · rintro (⟨nd, hnd, hR, hxin⟩ | h2)
        · exact Or.inl ⟨nd, hnd, hR, (h_nd_v1_eq_v0 nd hnd x).mp hxin⟩
        · exact Or.inr h2
      · rintro (⟨nd, hnd, hR, hxin⟩ | h2)
        · exact Or.inl ⟨nd, hnd, hR, (h_nd_v1_eq_v0 nd hnd x).mpr hxin⟩
        · exact Or.inr h2

    
    have hAgreeIff : CpucUstPassiveAgree crs' v0' f0' f1' r ↔ b0 = b1 := by
      have hBitsIff : CpucUstPassiveAgree crs' v0' f0' f1' r ↔
          ∀ i < sm0.loops.length, khTestBit b0 i = khTestBit b1 i := by
        constructor
        · intro hAg i hi
          let hd := (sm0.loops.getD i []).headD 0
          obtain ⟨hne, _, hmem_lt, _, _, hhd_cl⟩ := hBrV0.2.2.2.2.2.2.2.1 i hi
          have hhd_mem : hd ∈ sm0.loops.getD i [] := h_headD_mem _ hne
          have hhd_lt : hd < nNodes := (hmem_lt hd hhd_mem).1
          have hι_lt : ι hd < 4 * (m + 1) := (hBridge.2.2.1 hd hhd_lt).1
          have hι_lt' : ι hd < 4 * crs'.length := by rw [hm_succ]; exact hι_lt
          have hι_im : 4 * m ≤ ι hd ∨ sigmaArcFlat crs (ι hd) = ι hd :=
            (hBridge.2.2.2.2.1 (ι hd) hι_lt).mp ⟨hd, hhd_lt, rfl⟩
          have hnp0' : ι hd ∉ circleOfFlat crs' v0' p0 := by
            intro hin
            have hin0 := (hp0_eq' (ι hd)).mp hin
            have hlt4m : ι hd < 4 * m := ((hOrbPrevV0.1 p0 hp0_m).2.2.2.2.2.1 (ι hd) hin0).1
            have hfix : sigmaArcFlat crs (ι hd) = ι hd := hι_im.resolve_left (by omega)
            exact (h_open_false_iff crs v0 p0).mp ho0 (ι hd) hin0 hfix
          have hnp2' : ι hd ∉ circleOfFlat crs' v0' p2 := by
            intro hin
            have hin2 := (hp2_eq' (ι hd)).mp hin
            have hlt4m : ι hd < 4 * m := ((hOrbPrevV0.1 p2 hp2_m).2.2.2.2.2.1 (ι hd) hin2).1
            have hfix : sigmaArcFlat crs (ι hd) = ι hd := hι_im.resolve_left (by omega)
            exact (h_open_false_iff crs v0 p2).mp ho2 (ι hd) hin2 hfix
          have hhd_self0 : ι hd ∈ circleOfFlat crs' v0' (ι hd) :=
            (hOrbNewV0.1 (ι hd) hι_lt').2.2.2.2.1
          have hhd_self1 : ι hd ∈ circleOfFlat crs' v1' (ι hd) :=
            (hOrbNewV1.1 (ι hd) hι_lt').2.2.2.2.1
          have hf0_hd := hExtL0 i hi (ι hd) hhd_self0
          have hi1 : i < sm1.loops.length := by rw [hsm_eq]; exact hi
          have hf1_hd : f1'.getD (ι hd) false = khTestBit b1 i := by
            have h : ∀ x ∈ circleOfFlat crs' v1' (ι ((sm1.loops.getD i []).headD 0)),
                f1'.getD x false = khTestBit b1 i := hExtL1 i hi1
            rw [hsm_eq] at h
            exact h (ι hd) hhd_self1
          have hEq := hAg (ι hd) hι_lt' hhd_cl hnp0' hnp2'
          rw [hf0_hd, hf1_hd] at hEq
          exact hEq.symm
        · intro hBits q hqm' hq_cl' hnp0' hnp2'
          have hqm1 : q < 4 * (m + 1) := by rw [hm_succ] at hqm'; exact hqm'
          by_cases hTypeA : q < 4 * m ∧ cpucIsOpenOrbit crs v0 q = false
          · obtain ⟨hnp0, hnp2, _, hf0q, hf1q⟩ :=
              (h_typeA_passive q hTypeA.1 hTypeA.2).1 hnp0' hnp2'
            rw [hf0q, hf1q]
            exact hAgreeOld q hTypeA.1 hTypeA.2 hnp0 hnp2
          · have hNotA : 4 * m ≤ q ∨ cpucIsOpenOrbit crs v0 q = true := by
              by_cases hlt : q < 4 * m
              · cases hop : cpucIsOpenOrbit crs v0 q
                · exact absurd ⟨hlt, hop⟩ hTypeA
                · exact Or.inr rfl
              · exact Or.inl (by omega)
            obtain ⟨nd0, hnd0, hq_in_nd0⟩ := h_port_meets_node v0 res hv0_len q hqm1 hNotA
            have hι_nd0_lt : ι nd0 < 4 * crs'.length := by
              rw [hm_succ]; exact (hBridge.2.2.1 nd0 hnd0).1
            have hnd0_cl : cpucIsOpenOrbit crs' v0' (ι nd0) = false := by
              rw [← h_open_congr crs' v0' v0' q (ι nd0)
                (h_orb_eq_new v0' hv0'_len (ι nd0) q hι_nd0_lt hq_in_nd0)]
              exact hq_cl'
            obtain ⟨i, hi, hnd0_loop⟩ := (hBrV0.2.2.2.2.2.2.2.2.2.1 nd0 hnd0).1.mp hnd0_cl
            let hd := (sm0.loops.getD i []).headD 0
            obtain ⟨hne, _, hmem_lt, _, hloop_eqv, _⟩ := hBrV0.2.2.2.2.2.2.2.1 i hi
            have hhd_lt : hd < nNodes := (hmem_lt hd (h_headD_mem _ hne)).1
            have hEqv : Relation.EqvGen _ hd nd0 := (hloop_eqv nd0 hnd0).mp hnd0_loop
            have hnd0_in_hd : ι nd0 ∈ circleOfFlat crs' v0' (ι hd) :=
              (hBrV0.2.2.2.2.2.1 hd hhd_lt nd0 hnd0).mpr hEqv
            have hι_hd_lt : ι hd < 4 * crs'.length := by
              rw [hm_succ]; exact (hBridge.2.2.1 hd hhd_lt).1
            have hq_in_hd0 : q ∈ circleOfFlat crs' v0' (ι hd) :=
              (h_orb_eq_new v0' hv0'_len (ι hd) (ι nd0) hι_hd_lt hnd0_in_hd q).mp hq_in_nd0
            have hq_in_hd1 : q ∈ circleOfFlat crs' v1' (ι hd) :=
              (h_lift_v1_eq_v0 hd hhd_lt q hqm1).mpr hq_in_hd0
            have hf0q := hExtL0 i hi q hq_in_hd0
            have hi1 : i < sm1.loops.length := by rw [hsm_eq]; exact hi
            have hf1q : f1'.getD q false = khTestBit b1 i := by
              have h : ∀ x ∈ circleOfFlat crs' v1' (ι ((sm1.loops.getD i []).headD 0)),
                  f1'.getD x false = khTestBit b1 i := hExtL1 i hi1
              rw [hsm_eq] at h
              exact h q hq_in_hd1
            rw [hf0q, hf1q, hBits i hi]
      rw [hBitsIff]
      have hb1' : b1 < 1 <<< sm0.loops.length := by rw [← hsm_eq]; exact hb1
      exact ⟨h_mask_ext sm0.loops.length b0 b1 hb0 hb1', fun hEq _ _ => by rw [hEq]⟩

    rw [hLHS_eval]
    have hDotNewCl := hDotNew v0' f0' v1' f1' r outM hLbl0' hLbl1' hr' hv0'_r_false hv1'_eq
    by_cases hb_eq : b0 = b1
    · have hAgNew : CpucUstPassiveAgree crs' v0' f0' f1' r := hAgreeIff.mpr hb_eq
      have hRHS := hDotNewCl.2.1 hAgNew ho0' ho2'
      rw [h_take_crs, h_take_v0, hdAct_eq] at hRHS
      rw [hRHS]
      by_cases hd1 : dOld = 1 <;> by_cases ho_eq : outM = 0 <;>
        simp [hd1, hb_eq, ho_eq, sgn, negBefore, onesBefore]
    · have hNotAgNew : ¬CpucUstPassiveAgree crs' v0' f0' f1' r := fun h => hb_eq (hAgreeIff.mp h)
      have hRHS := hDotNewCl.1 hNotAgNew
      rw [hRHS, Int.cast_zero, if_neg (fun h => hb_eq h.2.1)]

  

  
  let dOld := cpucUstActDots crs v0 f0_prev v1 f1_prev r
  let c01 := khCyclesOfMatchings M0 M1
  let nF := c01.length
  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
  let nOut := cOut.length
  let nL0 := sm0.loops.length
  let nL1 := sm1.loops.length
  let a_prev := if cpucIsOpenOrbit crs v0 p0 then cpucOrbitBdryArc crs v0 p0
                else cpucOrbitBdryArc crs v0 p2
  let k_prev := khCycleIdxOfPt c01 a_prev
  let maskF := if dOld = 1 then (1 <<< k_prev) else 0

  have hdOld : dOld ≤ 1 := by
    dsimp only [dOld, cpucUstActDots]
    change (if !cpucIsOpenOrbit crs v0 p0 && !f0_prev.getD p0 false then 1 else 0) +
      (if !sameCircleFlat crs v0 p0 p2 && !cpucIsOpenOrbit crs v0 p2 && !f0_prev.getD p2 false then 1 else 0) +
      (if !cpucIsOpenOrbit crs v1 p0 && f1_prev.getD p0 false then 1 else 0) +
      (if sameCircleFlat crs v0 p0 p2 && !cpucIsOpenOrbit crs v1 p1 && f1_prev.getD p1 false then 1 else 0) ≤ 1
    cases hsc : sameCircleFlat crs v0 p0 p2
    · have ho0_v1_open : cpucIsOpenOrbit crs v1 p0 = true := by
        rw [hv1_eq]
        cases hand : cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2
        · have hCeq := ((hSgPrev.2.1 hsc).1 hand).2
          rw [h_open_true_iff]
          rcases hOpen with ho0 | ho2
          · obtain ⟨x, hx, hsx⟩ := (h_open_true_iff crs v0 p0).mp ho0
            exact ⟨x, (hCeq x).mpr (Or.inl hx), hsx⟩
          · obtain ⟨x, hx, hsx⟩ := (h_open_true_iff crs v0 p2).mp ho2
            exact ⟨x, (hCeq x).mpr (Or.inr hx), hsx⟩
        · exact ((hSgPrev.2.1 hsc).2 hand).2.1
      rw [ho0_v1_open]
      rcases hOpen with ho0 | ho2
      · rw [ho0]
        simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · rw [ho2]
        simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
    · have ho0_true : cpucIsOpenOrbit crs v0 p0 = true := by
        rcases hOpen with ho0 | ho2
        · exact ho0
        · have hp2_in : p2 ∈ circleOfFlat crs v0 p0 := (h_same_iff _ _ _ _).mp hsc
          rw [← h_open_congr crs v0 v0 p2 p0 (h_orb_eq_prev v0 hv0_len p0 p2 hp0_m hp2_in)]
          exact ho2
      have hne_v1 : cpucIsOpenOrbit crs v1 p0 ≠ cpucIsOpenOrbit crs v1 p1 := by
        rw [hv1_eq]
        exact (hSgPrev.2.2 hsc).2.2.2.2 ho0_true
      rw [ho0_true]
      cases h10 : cpucIsOpenOrbit crs v1 p0 <;> cases h11 : cpucIsOpenOrbit crs v1 p1
      · exact absurd rfl (by rw [h10, h11] at hne_v1; exact hne_v1)
      · simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · exact absurd rfl (by rw [h10, h11] at hne_v1; exact hne_v1)

  have hDotOldOpen := fun mF =>
    (hDotPrev v0 f0_prev v1 f1_prev r mF hLbl0 hLbl1 hr hv0_r hv1_eq).2.2 hAgreeOld hOpen
  obtain ⟨hk_prev_raw, hC01_act, hC01_pass, _⟩ := hDotOldOpen 0
  have hk_prev : k_prev < nF := hk_prev_raw
  have hmaskF_lt : maskF < (1 <<< nF) := by
    dsimp [maskF]
    split_ifs
    · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
      exact Nat.pow_lt_pow_right (by omega) hk_prev
    · rw [Nat.shiftLeft_eq, one_mul]; positivity

  let nVerts := nF + 2 + nL0 + nL1
  let nodeDisk := chdPsNodeDisk bPrev c01 res res
  let vRoot := chdPsUfVRoot bPrev c01 sm0 sm1 res res
  let roots := (List.range nVerts).filter (fun rt => Nat.beq (vRoot.getD rt rt) rt)
  let edges := sm0.glues.map (fun (n1, _) => nodeDisk n1)
  let ndOfLbl (lbl : ℕ) : ℕ :=
    ((sm0.openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
  let outRoots := cOut.map (fun cyc => nodeDisk (ndOfLbl (cyc.headD 0)))
  let wSum : ℚ := (((chdPsHorizFold nF 2 nL0 nL1 vRoot roots edges outRoots maskF).filter
    (fun qd => Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
    (fun qd => (qd.2.2.2 : ℚ))).sum

  have h_deloop_eq_fold :
      khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 maskF res res =
        chdPsHorizFold nF 2 nL0 nL1 vRoot roots edges outRoots maskF := by
    cases res <;> rfl

  have hLHS_open : horizAttachMap bPrev c res M0 M1 g_r b0 b1 outM = (sgn : ℚ) * wSum := by
    unfold horizAttachMap
    dsimp only
    let F_m : ℕ → ℚ := fun mF =>
      (((khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res).filter (fun qd =>
        Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
        (fun qd => (qd.2.2.2 : ℚ))).sum
    change ((List.range (1 <<< nF)).map (fun mF => g_r mF * F_m mF)).sum = (sgn : ℚ) * wSum
    have h_map_eq : (List.range (1 <<< nF)).map (fun mF => g_r mF * F_m mF) =
        (List.range (1 <<< nF)).map (fun mF => (if mF = maskF then (sgn : ℚ) else 0) * F_m mF) := by
      apply List.map_congr_left
      intro mF hmF
      have hmF_lt : mF < 1 <<< nF := List.mem_range.mp hmF
      have hCoeff := (hDotOldOpen mF).2.2.2
      dsimp only [g_r]
      rw [if_pos hmF_lt, hCoeff]
      by_cases hm_eq : mF = maskF
      · rw [if_pos ⟨hdOld, hm_eq⟩, if_pos hm_eq]
      · rw [if_neg (fun h => hm_eq h.2), if_neg hm_eq, Int.cast_zero]
    rw [h_map_eq, h_range_single_sum (1 <<< nF) maskF hmaskF_lt (sgn : ℚ) F_m]
    dsimp only [F_m, wSum]
    rw [h_deloop_eq_fold]

  
  have hsm0_glues : sm0.glues = (khSmoothCrossing bPrev [] c false).glues :=
    (hBridge.2.2.2.2.2.2.1 M0 res).1
  have hsm1_glues : sm1.glues = sm0.glues :=
    (hBridge.2.2.2.2.2.2.1 M1 res).1.trans hsm0_glues.symm
  have hsm0_openPairs : sm0.openPairs = (khSmoothCrossing bPrev [] c false).openPairs :=
    (hBridge.2.2.2.2.2.2.1 M0 res).2.1
  let openNds := sm0.openPairs.map Prod.snd

  have hMG_prev := hMG.2 bPrev col hBipPrev
  have hMG_new := hMG.2 bNew col' hBipNew
  have hsm0_mNew_bip : IsBipartiteMatching bNew col' sm0.mNew := (hMNew_bip M0 res hM0_bip).2
  have hsm1_mNew_bip : IsBipartiteMatching bNew col' sm1.mNew := (hMNew_bip M1 res hM1_bip).2
  have hc01_spec := hMG_prev.2.2.2.2.2.2 M0 M1 hM0_bip hM1_bip
  have hcOut_spec := hMG_new.2.2.2.2.2.2 sm0.mNew sm1.mNew hsm0_mNew_bip hsm1_mNew_bip
  have hbPrev_nd : bPrev.Nodup := hBridge.1.nodup
  have hbNew_nd : bNew.Nodup := hBridge.2.1.nodup

  have h_partner_invol : ∀ (B_s : List ℕ) (col_s : ℕ → Bool) (M_s : KhMatching),
      IsBipartiteFrontier B_s col_s → IsBipartiteMatching B_s col_s M_s →
      ∀ x : ℕ, khPartner M_s (khPartner M_s x) = x := by
    intro B_s col_s M_s hBf hBm x
    have hM_spec := (hMG.2 B_s col_s hBf).2.2.2.2.1 M_s hBm
    by_cases hxB : x ∈ B_s
    · exact (hM_spec.2.2.2.2 x hxB).2.2.1
    · have h_fix : khPartner M_s x = x := by
        unfold khPartner
        cases hfind : M_s.find? (fun p => Nat.beq p.1 x || Nat.beq p.2 x) with
        | none => rfl
        | some p =>
            exfalso
            have hp_mem := List.mem_of_find?_eq_some hfind
            have hp_pred := List.find?_some hfind
            have hpB := hM_spec.2.2.2.1 p hp_mem
            rcases Bool.or_eq_true_iff.mp hp_pred with h1 | h2
            · exact hxB (Nat.eq_of_beq_eq_true h1 ▸ hpB.1)
            · exact hxB (Nat.eq_of_beq_eq_true h2 ▸ hpB.2.1)
      rw [h_fix, h_fix]

  let bIdxOf (a : ℕ) : ℕ := ((List.range kB).find? (fun i => Nat.beq (bPrev.getD i 0) a)).getD 0
  have h_bIdxOf_spec :
      (∀ a ∈ bPrev, bIdxOf a < kB ∧ bPrev.getD (bIdxOf a) 0 = a) ∧
      (∀ nd < kB, bPrev.getD nd 0 ∈ bPrev ∧ bIdxOf (bPrev.getD nd 0) = nd) := by
    have h_getD_in : ∀ nd < kB, bPrev.getD nd 0 ∈ bPrev := by
      intro nd hnd
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnd]
      exact List.getElem_mem hnd
    have h_getD_inj : ∀ i < kB, ∀ j < kB, bPrev.getD i 0 = bPrev.getD j 0 → i = j := by
      intro i hi j hj heq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at heq
      exact (hbPrev_nd.getElem_inj_iff).mp heq
    have h_find_at : ∀ nd < kB, bIdxOf (bPrev.getD nd 0) = nd := by
      intro nd hnd
      dsimp only [bIdxOf]
      cases hfind : (List.range kB).find? (fun i => Nat.beq (bPrev.getD i 0) (bPrev.getD nd 0)) with
      | none =>
          exfalso
          have hnone := List.find?_eq_none.mp hfind nd (List.mem_range.mpr hnd)
          exact hnone (Eq.mpr Nat.beq_eq rfl)
      | some idx =>
          have hidx_lt : idx < kB := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hpred := List.find?_some hfind
          have heq := Nat.eq_of_beq_eq_true hpred
          exact h_getD_inj idx hidx_lt nd hnd heq
    refine ⟨?_, fun nd hnd => ⟨h_getD_in nd hnd, h_find_at nd hnd⟩⟩
    intro a ha
    obtain ⟨nd, hnd, hnd_eq⟩ := List.mem_iff_getElem.mp ha
    have ha_eq : bPrev.getD nd 0 = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnd]; exact hnd_eq
    rw [← ha_eq, h_find_at nd hnd]
    exact ⟨hnd, rfl⟩

  let μ₀ := cpucUstMatchAdj bPrev M0 res
  let μ₁ := cpucUstMatchAdj bPrev M1 res

  have h_nodeDisk_lo : ∀ nd < kB, nodeDisk nd = khCycleIdxOfPt c01 (bPrev.getD nd 0) := by
    intro nd hlt
    unfold nodeDisk chdPsNodeDisk
    dsimp only [kB] at hlt ⊢
    rw [if_pos (Nat.blt_eq.mpr hlt)]

  have h_nodeDisk_hi : ∀ j : ℕ,
      nodeDisk (kB + j) =
        if res then (if j = 0 ∨ j = 3 then nF else nF + 1)
        else (if j < 2 then nF else nF + 1) := by
    intro j
    unfold nodeDisk chdPsNodeDisk
    dsimp only [kB, nF]
    have hblt_f : Nat.blt (bPrev.length + j) bPrev.length = false :=
      Bool.eq_false_iff.mpr (fun h => by have := Nat.blt_eq.mp h; omega)
    rw [if_neg (by rw [hblt_f]; exact Bool.false_ne_true), Nat.add_sub_cancel_left]
    cases res <;> simp [Nat.blt_eq, Nat.beq_eq]

  have h_matchAdj_lo : ∀ (M_s : KhMatching) (nd : ℕ), nd < kB →
      cpucUstMatchAdj bPrev M_s res nd = bIdxOf (khPartner M_s (bPrev.getD nd 0)) := by
    intro M_s nd hlt
    unfold cpucUstMatchAdj bIdxOf
    dsimp only [kB] at hlt ⊢
    rw [if_pos (Nat.blt_eq.mpr hlt)]

  have h_matchAdj_hi : ∀ (M_s : KhMatching) (j : ℕ),
      cpucUstMatchAdj bPrev M_s res (kB + j) =
        kB + (if res then match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
              else match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) := by
    intro M_s j
    unfold cpucUstMatchAdj
    dsimp only [kB]
    have hblt_f : Nat.blt (bPrev.length + j) bPrev.length = false :=
      Bool.eq_false_iff.mpr (fun h => by have := Nat.blt_eq.mp h; omega)
    rw [if_neg (by rw [hblt_f]; exact Bool.false_ne_true), Nat.add_sub_cancel_left]
    rfl

  have h_nodeDisk_props : ∀ nd < nNodes,
      nodeDisk nd < nF + 2 ∧
      (nd < kB → nodeDisk nd < nF) ∧
      (kB ≤ nd → nodeDisk nd = nF ∨ nodeDisk nd = nF + 1) ∧
      nodeDisk (μ₀ nd) = nodeDisk nd ∧
      nodeDisk (μ₁ nd) = nodeDisk nd := by
    intro nd hnd
    by_cases hlt : nd < kB
    · have ha_mem : bPrev.getD nd 0 ∈ bPrev := (h_bIdxOf_spec.2 nd hlt).1
      have hnd_disk : nodeDisk nd = khCycleIdxOfPt c01 (bPrev.getD nd 0) := h_nodeDisk_lo nd hlt
      have hdisk_lt : nodeDisk nd < nF := by
        rw [hnd_disk]; exact (hc01_spec.2.2.2.1 _ ha_mem).1
      obtain ⟨hμ0_lt, hμ0_arc, _⟩ := hBrV0.2.2.1 nd hlt
      obtain ⟨hμ1_lt, hμ1_arc, _⟩ := hBrV1.2.2.1 nd hlt
      have h_in_cyc := hc01_spec.2.2.1 (khCycleIdxOfPt c01 (bPrev.getD nd 0))
        ((hc01_spec.2.2.2.1 _ ha_mem).1) |>.2.2 (bPrev.getD nd 0) ((hc01_spec.2.2.2.1 _ ha_mem).2.1)
      have hμ0_disk : nodeDisk (μ₀ nd) = nodeDisk nd := by
        rw [h_nodeDisk_lo (μ₀ nd) hμ0_lt, h_nodeDisk_lo nd hlt, hμ0_arc]
        have hp_in_B : khPartner M0 (bPrev.getD nd 0) ∈ bPrev :=
          (hMG_prev.2.2.2.2.1 M0 hM0_bip |>.2.2.2.2 _ ha_mem).1
        exact ((hc01_spec.2.2.2.1 _ hp_in_B).2.2 _ ((hc01_spec.2.2.2.1 _ ha_mem).1) |>.mp h_in_cyc.2.1).symm
      have hμ1_disk : nodeDisk (μ₁ nd) = nodeDisk nd := by
        rw [h_nodeDisk_lo (μ₁ nd) hμ1_lt, h_nodeDisk_lo nd hlt, hμ1_arc]
        have hp_in_B : khPartner M1 (bPrev.getD nd 0) ∈ bPrev :=
          (hMG_prev.2.2.2.2.1 M1 hM1_bip |>.2.2.2.2 _ ha_mem).1
        exact ((hc01_spec.2.2.2.1 _ hp_in_B).2.2 _ ((hc01_spec.2.2.2.1 _ ha_mem).1) |>.mp h_in_cyc.2.2).symm
      exact ⟨by omega, fun _ => hdisk_lt, fun hge => absurd hlt (not_lt_of_ge hge), hμ0_disk, hμ1_disk⟩
    · obtain ⟨j, rfl⟩ : ∃ j, nd = kB + j := ⟨nd - kB, by omega⟩
      have hj_lt : j < 4 := by dsimp [nNodes] at hnd; omega
      have h_facts := h_hi4_facts (fun t => nodeDisk (kB + t)) nF res h_nodeDisk_hi
      have h_hi : nodeDisk (kB + j) = nF ∨ nodeDisk (kB + j) = nF + 1 := h_facts.2.2.1 j hj_lt
      have h_μ0_hi : nodeDisk (μ₀ (kB + j)) = nodeDisk (kB + j) := by
        dsimp only [μ₀]; rw [h_matchAdj_hi M0 j]; exact h_facts.2.2.2.1 j hj_lt
      have h_μ1_hi : nodeDisk (μ₁ (kB + j)) = nodeDisk (kB + j) := by
        dsimp only [μ₁]; rw [h_matchAdj_hi M1 j]; exact h_facts.2.2.2.1 j hj_lt
      refine ⟨by rcases h_hi with h | h <;> omega, fun h => absurd h hlt, fun _ => h_hi, h_μ0_hi, h_μ1_hi⟩

  let repNd (v : ℕ) : ℕ :=
    if v < nF then bIdxOf ((c01.getD v []).headD 0)
    else if v = nF then kB
    else if v = nF + 1 then kB + 2
    else if v < nF + 2 + nL0 then (sm0.loops.getD (v - (nF + 2)) []).headD 0
    else (sm1.loops.getD (v - (nF + 2 + nL0)) []).headD 0

  let R_01 (u w : ℕ) : Prop :=
    u < nNodes ∧ w < nNodes ∧ (μ₀ u = w ∨ μ₁ u = w ∨ (u, w) ∈ sm0.glues ∨ (w, u) ∈ sm0.glues)

  have h_repNd_lt : ∀ v < nVerts, repNd v < nNodes := by
    intro v hv
    dsimp only [repNd]
    by_cases h1 : v < nF
    · rw [if_pos h1]
      have hne := (hc01_spec.2.2.1 v h1).1
      have hhd_in := h_headD_mem _ hne
      have hhd_B : (c01.getD v []).headD 0 ∈ bPrev := ((hc01_spec.2.2.1 v h1).2.2 _ hhd_in).1
      have hlt := (h_bIdxOf_spec.1 _ hhd_B).1
      dsimp [nNodes]; omega
    · rw [if_neg h1]
      by_cases h2 : v = nF
      · rw [if_pos h2]; dsimp [nNodes]; omega
      · rw [if_neg h2]
        by_cases h3 : v = nF + 1
        · rw [if_pos h3]; dsimp [nNodes]; omega
        · rw [if_neg h3]
          by_cases h4 : v < nF + 2 + nL0
          · rw [if_pos h4]
            have hi : v - (nF + 2) < nL0 := by omega
            obtain ⟨hne, _, hmem, _, _, _⟩ := hBrV0.2.2.2.2.2.2.2.1 (v - (nF + 2)) hi
            exact (hmem _ (h_headD_mem _ hne)).1
          · rw [if_neg h4]
            have hj : v - (nF + 2 + nL0) < nL1 := by dsimp [nVerts] at hv; omega
            obtain ⟨hne, _, hmem, _, _, _⟩ := hBrV1.2.2.2.2.2.2.2.1 (v - (nF + 2 + nL0)) hj
            exact (hmem _ (h_headD_mem _ hne)).1

  have h_nodeDisk_repNd : ∀ d < nF + 2, nodeDisk (repNd d) = d := by
    intro d hd
    dsimp only [repNd]
    by_cases h1 : d < nF
    · rw [if_pos h1]
      have hne := (hc01_spec.2.2.1 d h1).1
      have hhd_in := h_headD_mem _ hne
      have hhd_B : (c01.getD d []).headD 0 ∈ bPrev := ((hc01_spec.2.2.1 d h1).2.2 _ hhd_in).1
      obtain ⟨hidx_lt, hidx_eq⟩ := h_bIdxOf_spec.1 _ hhd_B
      rw [h_nodeDisk_lo _ hidx_lt, hidx_eq]
      exact ((hc01_spec.2.2.2.1 _ hhd_B).2.2 d h1 |>.mp hhd_in).symm
    · rw [if_neg h1]
      have h_facts := h_hi4_facts (fun t => nodeDisk (kB + t)) nF res h_nodeDisk_hi
      by_cases h2 : d = nF
      · rw [if_pos h2, h2]
        have hk0 : kB = kB + 0 := by omega
        conv_lhs => rw [hk0]
        exact h_facts.1
      · have h3 : d = nF + 1 := by omega
        rw [if_neg h2, h3, if_pos rfl]
        exact h_facts.2.1

  have h_repNd_nodeDisk_eqv : ∀ nd < nNodes, Relation.EqvGen R_01 (repNd (nodeDisk nd)) nd := by
    intro nd hnd
    by_cases hlt : nd < kB
    · have ha_mem : bPrev.getD nd 0 ∈ bPrev := (h_bIdxOf_spec.2 nd hlt).1
      have hnd_disk : nodeDisk nd = khCycleIdxOfPt c01 (bPrev.getD nd 0) := h_nodeDisk_lo nd hlt
      have hd_lt : nodeDisk nd < nF := (h_nodeDisk_props nd hnd).2.1 hlt
      have hrep_eq : repNd (nodeDisk nd) = bIdxOf ((c01.getD (nodeDisk nd) []).headD 0) := by
        dsimp only [repNd]; rw [if_pos hd_lt]
      rw [hrep_eq]
      let a_rep := (c01.getD (nodeDisk nd) []).headD 0
      have hne := (hc01_spec.2.2.1 (nodeDisk nd) hd_lt).1
      have harep_in : a_rep ∈ c01.getD (nodeDisk nd) [] := h_headD_mem _ hne
      have harep_B : a_rep ∈ bPrev := ((hc01_spec.2.2.1 (nodeDisk nd) hd_lt).2.2 _ harep_in).1
      have hidx_eq : khCycleIdxOfPt c01 a_rep = khCycleIdxOfPt c01 (bPrev.getD nd 0) := by
        rw [← hnd_disk]
        exact ((hc01_spec.2.2.2.1 _ harep_B).2.2 (nodeDisk nd) hd_lt |>.mp harep_in).symm
      have hEqvArc : Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) a_rep (bPrev.getD nd 0) :=
        (hc01_spec.2.2.2.2 a_rep harep_B (bPrev.getD nd 0) ha_mem).mp hidx_eq
      have h_lift_arc : ∀ (x y : ℕ),
          Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) x y →
          (x ∈ bPrev ↔ y ∈ bPrev) ∧ (x ∈ bPrev → Relation.EqvGen R_01 (bIdxOf x) (bIdxOf y)) := by
        intro x y hxy
        induction hxy with
        | rel u v huv =>
            rcases huv with h0 | h1
            · subst h0
              have hb_fwd : u ∈ bPrev → khPartner M0 u ∈ bPrev :=
                fun huB => (hMG_prev.2.2.2.2.1 M0 hM0_bip |>.2.2.2.2 u huB).1
              have hb_bwd : khPartner M0 u ∈ bPrev → u ∈ bPrev := fun hvB => by
                rw [← h_partner_invol bPrev col M0 hBipPrev hM0_bip u]
                exact (hMG_prev.2.2.2.2.1 M0 hM0_bip |>.2.2.2.2 _ hvB).1
              refine ⟨⟨hb_fwd, hb_bwd⟩, fun huB => ?_⟩
              obtain ⟨hiu_lt, hiu_eq⟩ := h_bIdxOf_spec.1 u huB
              have hμ0_eq : μ₀ (bIdxOf u) = bIdxOf (khPartner M0 u) := by
                dsimp only [μ₀]; rw [h_matchAdj_lo M0 _ hiu_lt, hiu_eq]
              have hiv_lt := (h_bIdxOf_spec.1 _ (hb_fwd huB)).1
              exact Relation.EqvGen.rel _ _ ⟨by dsimp [nNodes]; omega, by dsimp [nNodes]; omega, Or.inl hμ0_eq⟩
            · subst h1
              have hb_fwd : u ∈ bPrev → khPartner M1 u ∈ bPrev :=
                fun huB => (hMG_prev.2.2.2.2.1 M1 hM1_bip |>.2.2.2.2 u huB).1
              have hb_bwd : khPartner M1 u ∈ bPrev → u ∈ bPrev := fun hvB => by
                rw [← h_partner_invol bPrev col M1 hBipPrev hM1_bip u]
                exact (hMG_prev.2.2.2.2.1 M1 hM1_bip |>.2.2.2.2 _ hvB).1
              refine ⟨⟨hb_fwd, hb_bwd⟩, fun huB => ?_⟩
              obtain ⟨hiu_lt, hiu_eq⟩ := h_bIdxOf_spec.1 u huB
              have hμ1_eq : μ₁ (bIdxOf u) = bIdxOf (khPartner M1 u) := by
                dsimp only [μ₁]; rw [h_matchAdj_lo M1 _ hiu_lt, hiu_eq]
              have hiv_lt := (h_bIdxOf_spec.1 _ (hb_fwd huB)).1
              exact Relation.EqvGen.rel _ _ ⟨by dsimp [nNodes]; omega, by dsimp [nNodes]; omega, Or.inr (Or.inl hμ1_eq)⟩
        | refl _ => exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
        | symm _ _ _ ih =>
            exact ⟨ih.1.symm, fun hvB => Relation.EqvGen.symm _ _ (ih.2 (ih.1.mpr hvB))⟩
        | trans _ _ _ _ _ ih1 ih2 =>
            exact ⟨ih1.1.trans ih2.1,
              fun huB => Relation.EqvGen.trans _ _ _ (ih1.2 huB) (ih2.2 (ih1.1.mp huB))⟩
      have h_res := (h_lift_arc a_rep (bPrev.getD nd 0) hEqvArc).2 harep_B
      rw [(h_bIdxOf_spec.2 nd hlt).2] at h_res
      exact h_res
    · obtain ⟨j, rfl⟩ : ∃ j, nd = kB + j := ⟨nd - kB, by omega⟩
      have hj_lt : j < 4 := by dsimp [nNodes] at hnd; omega
      have h_rep_nF : repNd nF = kB := by dsimp [repNd]; rw [if_neg (by omega), if_pos rfl]
      have h_rep_nF1 : repNd (nF + 1) = kB + 2 := by
        dsimp [repNd]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      rw [h_nodeDisk_hi j]
      cases hres : res <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, h_rep_nF]
        exact Relation.EqvGen.refl _
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, h_rep_nF]
        apply Relation.EqvGen.rel
        refine ⟨by dsimp [nNodes]; omega, by dsimp [nNodes]; omega, Or.inl ?_⟩
        have hk0 : kB = kB + 0 := by omega
        conv_lhs => rw [hk0]
        dsimp only [μ₀]; rw [h_matchAdj_hi M0 0, hres]; rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, h_rep_nF1]
        exact Relation.EqvGen.refl _
      · have hnot3 : ¬(3 < 2) := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, hnot3, h_rep_nF1]
        apply Relation.EqvGen.rel
        refine ⟨by dsimp [nNodes]; omega, by dsimp [nNodes]; omega, Or.inl ?_⟩
        dsimp only [μ₀]; rw [h_matchAdj_hi M0 2, hres]; rfl
      · simp only [↓reduceIte, true_or, h_rep_nF]
        exact Relation.EqvGen.refl _
      · have hnot1 : ¬(1 = 0 ∨ 1 = 3) := by omega
        simp only [↓reduceIte, hnot1, h_rep_nF1]
        apply Relation.EqvGen.rel
        refine ⟨by dsimp [nNodes]; omega, by dsimp [nNodes]; omega, Or.inl ?_⟩
        dsimp only [μ₀]; rw [h_matchAdj_hi M0 2, hres]; rfl
      · have hnot2 : ¬(2 = 0 ∨ 2 = 3) := by omega
        simp only [↓reduceIte, hnot2, h_rep_nF1]
        exact Relation.EqvGen.refl _
      · simp only [↓reduceIte, or_true, h_rep_nF]
        apply Relation.EqvGen.rel
        refine ⟨by dsimp [nNodes]; omega, by dsimp [nNodes]; omega, Or.inl ?_⟩
        have hk0 : kB = kB + 0 := by omega
        conv_lhs => rw [hk0]
        dsimp only [μ₀]; rw [h_matchAdj_hi M0 0, hres]; rfl

  
  let pairs1 := sm0.glues.map (fun g => (nodeDisk g.1, nodeDisk g.2))
  let pairs2 := (List.range nL0).flatMap (fun i =>
    (sm0.loops.getD i []).map (fun nd => (nF + 2 + i, nodeDisk nd)))
  let pairs3 := (List.range nL1).flatMap (fun j =>
    (sm1.loops.getD j []).map (fun nd => (nF + 2 + nL0 + j, nodeDisk nd)))
  let pairs := pairs1 ++ pairs2 ++ pairs3

  have h_pairs_bound : ∀ p ∈ pairs, p.1 < nVerts ∧ p.2 < nVerts := by
    intro p hp
    simp only [pairs, pairs1, pairs2, pairs3, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hp
    rcases hp with (⟨g, hg, rfl⟩ | ⟨i, hi, nd, hnd_in, rfl⟩) | ⟨j, hj, nd, hnd_in, rfl⟩
    · rw [hsm0_glues] at hg
      have hg_lt := hBridge.2.2.2.2.2.2.2.2.2.2.2.1 g hg
      have h1 := (h_nodeDisk_props g.1 (Nat.lt_trans hg_lt.1 hg_lt.2.2.1)).1
      have h2 := (h_nodeDisk_props g.2 hg_lt.2.2.1).1
      dsimp [nVerts]; omega
    · have hnd_lt := ((hBrV0.2.2.2.2.2.2.2.1 i hi).2.2.1 nd hnd_in).1
      have h2 := (h_nodeDisk_props nd hnd_lt).1
      dsimp [nVerts]; omega
    · have hnd_lt := ((hBrV1.2.2.2.2.2.2.2.1 j hj).2.2.1 nd hnd_in).1
      have h2 := (h_nodeDisk_props nd hnd_lt).1
      dsimp [nVerts]; omega

  have hUF_app := hUF nVerts pairs h_pairs_bound
  have h_vRoot_eq_map : vRoot = (List.range nVerts).map
      (fun v => khUfFindAux (pairs.foldl (fun p e => khUfUnion p e.1 e.2) (List.range nVerts)) nVerts v) := by
    unfold vRoot chdPsUfVRoot
    have hxCnt : (if Bool.beq res res then 2 else 1) = 2 := by cases res <;> rfl
    simp only [hxCnt]
    dsimp only [pairs, pairs1, pairs2, pairs3]
    have h_fn2 : (fun (acc : List ℕ) (i : ℕ) =>
        ((sm0.loops.getD i []).map (fun nd => (nF + 2 + i, nodeDisk nd))).foldl
          (fun p e => khUfUnion p e.1 e.2) acc) =
        (fun p i => (sm0.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + 2 + i) (nodeDisk nd)) p) := by
      funext acc i; rw [List.foldl_map]
    have h_fn3 : (fun (acc : List ℕ) (j : ℕ) =>
        ((sm1.loops.getD j []).map (fun nd => (nF + 2 + nL0 + j, nodeDisk nd))).foldl
          (fun p e => khUfUnion p e.1 e.2) acc) =
        (fun p j => (sm1.loops.getD j []).foldl (fun p' nd => khUfUnion p' (nF + 2 + nL0 + j) (nodeDisk nd)) p) := by
      funext acc j; rw [List.foldl_map]
    rw [List.foldl_append, List.foldl_append, List.foldl_map, List.foldl_flatMap, List.foldl_flatMap,
        h_fn2, h_fn3]

  have hvRoot_len : vRoot.length = nVerts := by rw [h_vRoot_eq_map, List.length_map, List.length_range]

  have hvRoot_getD_eq : ∀ v < nVerts,
      vRoot.getD v 0 = khUfFindAux (pairs.foldl (fun p e => khUfUnion p e.1 e.2) (List.range nVerts)) nVerts v := by
    intro v hv
    rw [h_vRoot_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hv]
    rfl

  have hvRoot_in : ∀ v < nVerts, vRoot.getD v 0 ∈ roots := by
    intro v hv
    obtain ⟨hlt, hidem, _⟩ := hUF_app v hv
    rw [hvRoot_getD_eq v hv]
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hlt, ?_⟩
    rw [List.getD_eq_getElem?_getD, h_vRoot_eq_map, List.getElem?_map, List.getElem?_range hlt]
    dsimp only [Option.map, Option.getD]
    exact Eq.mpr Nat.beq_eq hidem

  have h_Rsm0_to_R01 : ∀ u w : ℕ,
      Relation.EqvGen (fun a b : ℕ => a < nNodes ∧ b < nNodes ∧
        (μ₀ a = b ∨ (a, b) ∈ (khSmoothCrossing bPrev [] c false).glues ∨
          (b, a) ∈ (khSmoothCrossing bPrev [] c false).glues)) u w →
      Relation.EqvGen R_01 u w := by
    intro u w hEqv
    induction hEqv with
    | rel a b hab =>
        rw [← hsm0_glues] at hab
        rcases hab with ⟨ha, hb, hstep⟩
        apply Relation.EqvGen.rel
        rcases hstep with h1 | h2 | h3
        · exact ⟨ha, hb, Or.inl h1⟩
        · exact ⟨ha, hb, Or.inr (Or.inr (Or.inl h2))⟩
        · exact ⟨ha, hb, Or.inr (Or.inr (Or.inr h3))⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

  have h_Rsm1_to_R01 : ∀ u w : ℕ,
      Relation.EqvGen (fun a b : ℕ => a < nNodes ∧ b < nNodes ∧
        (μ₁ a = b ∨ (a, b) ∈ (khSmoothCrossing bPrev [] c false).glues ∨
          (b, a) ∈ (khSmoothCrossing bPrev [] c false).glues)) u w →
      Relation.EqvGen R_01 u w := by
    intro u w hEqv
    induction hEqv with
    | rel a b hab =>
        rw [← hsm0_glues] at hab
        rcases hab with ⟨ha, hb, hstep⟩
        apply Relation.EqvGen.rel
        rcases hstep with h1 | h2 | h3
        · exact ⟨ha, hb, Or.inr (Or.inl h1)⟩
        · exact ⟨ha, hb, Or.inr (Or.inr (Or.inl h2))⟩
        · exact ⟨ha, hb, Or.inr (Or.inr (Or.inr h3))⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

  have h_uf_iff_R01 : ∀ x < nVerts, ∀ y < nVerts,
      (vRoot.getD x 0 = vRoot.getD y 0 ↔ Relation.EqvGen R_01 (repNd x) (repNd y)) := by
    have h_pair_to_R01 : ∀ a b : ℕ, (a, b) ∈ pairs → Relation.EqvGen R_01 (repNd a) (repNd b) := by
      intro a b hab
      simp only [pairs, pairs1, pairs2, pairs3, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hab
      rcases hab with (⟨g, hg, rfl, rfl⟩ | ⟨i, hi, nd, hnd_in, rfl, rfl⟩) | ⟨j, hj, nd, hnd_in, rfl, rfl⟩
      · have hg_b := hBridge.2.2.2.2.2.2.2.2.2.2.2.1 g (hsm0_glues ▸ hg)
        have h2_lt : g.2 < nNodes := hg_b.2.2.1
        have h1_lt : g.1 < nNodes := Nat.lt_trans hg_b.1 h2_lt
        exact Relation.EqvGen.trans _ g.1 _ (h_repNd_nodeDisk_eqv g.1 h1_lt)
          (Relation.EqvGen.trans _ g.2 _
            (Relation.EqvGen.rel _ _ ⟨h1_lt, h2_lt, Or.inr (Or.inr (Or.inl hg))⟩)
            (Relation.EqvGen.symm _ _ (h_repNd_nodeDisk_eqv g.2 h2_lt)))
      · obtain ⟨_, _, hmem, _, heqv, _⟩ := hBrV0.2.2.2.2.2.2.2.1 i hi
        have hnd_lt : nd < nNodes := (hmem nd hnd_in).1
        have hrep_i : repNd (nF + 2 + i) = (sm0.loops.getD i []).headD 0 := by
          dsimp [repNd]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
        rw [hrep_i]
        exact Relation.EqvGen.trans _ nd _
          (h_Rsm0_to_R01 _ _ ((heqv nd hnd_lt).mp hnd_in))
          (Relation.EqvGen.symm _ _ (h_repNd_nodeDisk_eqv nd hnd_lt))
      · obtain ⟨_, _, hmem, _, heqv, _⟩ := hBrV1.2.2.2.2.2.2.2.1 j hj
        have hnd_lt : nd < nNodes := (hmem nd hnd_in).1
        have hrep_j : repNd (nF + 2 + nL0 + j) = (sm1.loops.getD j []).headD 0 := by
          dsimp [repNd]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
        rw [hrep_j]
        exact Relation.EqvGen.trans _ nd _
          (h_Rsm1_to_R01 _ _ ((heqv nd hnd_lt).mp hnd_in))
          (Relation.EqvGen.symm _ _ (h_repNd_nodeDisk_eqv nd hnd_lt))
    have h_R01_to_pairs : ∀ u w : ℕ, Relation.EqvGen R_01 u w →
        Relation.EqvGen (fun a b => (a, b) ∈ pairs) (nodeDisk u) (nodeDisk w) := by
      intro u w huw
      induction huw with
      | rel a b hab =>
          rcases hab with ⟨ha, _, hstep⟩
          rcases hstep with h0 | h1 | hg1 | hg2
          · subst h0; rw [(h_nodeDisk_props a ha).2.2.2.1]; exact Relation.EqvGen.refl _
          · subst h1; rw [(h_nodeDisk_props a ha).2.2.2.2]; exact Relation.EqvGen.refl _
          · apply Relation.EqvGen.rel
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(a, b), hg1, rfl⟩))
          · apply Relation.EqvGen.symm
            apply Relation.EqvGen.rel
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, a), hg2, rfl⟩))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have h_v_to_rep : ∀ v < nVerts,
        Relation.EqvGen (fun a b => (a, b) ∈ pairs) v (nodeDisk (repNd v)) := by
      intro v hv
      by_cases hlt1 : v < nF + 2
      · rw [h_nodeDisk_repNd v hlt1]; exact Relation.EqvGen.refl _
      · by_cases hlt2 : v < nF + 2 + nL0
        · let i := v - (nF + 2)
          have hi : i < nL0 := by omega
          have hv_eq : v = nF + 2 + i := by omega
          have hrep_i : repNd v = (sm0.loops.getD i []).headD 0 := by
            dsimp [repNd]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hlt2]
          rw [hrep_i, hv_eq]
          have hhd_in := h_headD_mem _ (hBrV0.2.2.2.2.2.2.2.1 i hi).1
          apply Relation.EqvGen.rel
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨_, hhd_in, rfl⟩⟩))
        · let j := v - (nF + 2 + nL0)
          have hj : j < nL1 := by dsimp [nVerts] at hv; omega
          have hv_eq : v = nF + 2 + nL0 + j := by omega
          have hrep_j : repNd v = (sm1.loops.getD j []).headD 0 := by
            dsimp [repNd]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hlt2]
          rw [hrep_j, hv_eq]
          have hhd_in := h_headD_mem _ (hBrV1.2.2.2.2.2.2.2.1 j hj).1
          apply Relation.EqvGen.rel
          exact List.mem_append_right _
            (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨_, hhd_in, rfl⟩⟩)
    have h_eqv_pairs_to_R01 : ∀ u w : ℕ,
        Relation.EqvGen (fun a b => (a, b) ∈ pairs) u w → Relation.EqvGen R_01 (repNd u) (repNd w) := by
      intro u w hEqv
      induction hEqv with
      | rel a b hab => exact h_pair_to_R01 a b hab
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    intro x hx y hy
    rw [hvRoot_getD_eq x hx, hvRoot_getD_eq y hy, (hUF_app x hx).2.2 y hy]
    constructor
    · exact h_eqv_pairs_to_R01 x y
    · intro hR
      exact Relation.EqvGen.trans _ (nodeDisk (repNd x)) _ (h_v_to_rep x hx)
        (Relation.EqvGen.trans _ (nodeDisk (repNd y)) _
          (h_R01_to_pairs (repNd x) (repNd y) hR)
          (Relation.EqvGen.symm _ _ (h_v_to_rep y hy)))

  have h_root_self : ∀ rt ∈ roots, rt < nVerts ∧ vRoot.getD rt 0 = rt := by
    intro rt hrt
    rw [List.mem_filter, List.mem_range] at hrt
    have hlt := hrt.1
    have hbeq := Nat.eq_of_beq_eq_true hrt.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvRoot_len]; exact hlt)] at hbeq ⊢
    exact ⟨hlt, hbeq⟩

  have h_nd_root_iff : ∀ nd < nNodes, ∀ rt ∈ roots,
      (vRoot.getD (nodeDisk nd) 0 = rt ↔ Relation.EqvGen R_01 nd (repNd rt)) := by
    intro nd hnd rt hrt
    obtain ⟨hrt_lt, hrt_eq⟩ := h_root_self rt hrt
    have hnd_v : nodeDisk nd < nVerts := by have := (h_nodeDisk_props nd hnd).1; dsimp [nVerts]; omega
    conv_lhs => rw [← hrt_eq]
    rw [h_uf_iff_R01 (nodeDisk nd) hnd_v rt hrt_lt]
    constructor
    · intro h; exact Relation.EqvGen.trans _ (repNd (nodeDisk nd)) _
        (Relation.EqvGen.symm _ _ (h_repNd_nodeDisk_eqv nd hnd)) h
    · intro h; exact Relation.EqvGen.trans _ nd _ (h_repNd_nodeDisk_eqv nd hnd) h

  
  let r_act := vRoot.getD k_prev 0
  have hk_prev_v : k_prev < nVerts := by dsimp [nVerts]; omega
  have hr_act_mem : r_act ∈ roots := hvRoot_in k_prev hk_prev_v
  let ActPort0 (x : ℕ) : Prop := x ∈ circleOfFlat crs' v0' p0 ∨ x ∈ circleOfFlat crs' v0' p2

  have h_act_port_v1 : ∀ x < 4 * crs'.length,
      ActPort0 x ↔ (x ∈ circleOfFlat crs' v1' p0 ∨ x ∈ circleOfFlat crs' v1' p1) := by
    intro x hx
    dsimp only [ActPort0]
    rw [hv1'_eq]
    cases hsc' : sameCircleFlat crs' v0' p0 p2
    · cases hand' : cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2
      · have hCeq := ((hSgNew.2.1 hsc').1 hand').2
        rw [← hCeq x]
        have hp2_in_v1' : p2 ∈ circleOfFlat crs' (v0'.set r true) p0 :=
          (hCeq p2).mpr (Or.inr ((hOrbNewV0.1 p2 hp2_m').2.2.2.2.1))
        have hv1'_len_set : (v0'.set r true).length = crs'.length := by rw [← hv1'_eq]; exact hv1'_len
        have hres_p2 : sigmaResFlat (v0'.set r true) p2 = p1 := by
          unfold sigmaResFlat
          have hdiv : (4 * r + 2) / 4 = r := by omega
          have hmod : (4 * r + 2) % 4 = 2 := by omega
          have hget : (v0'.set r true).getD r false = true := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set, if_pos rfl,
                if_pos (by rw [hv0'_len]; exact hr')]
            rfl
          dsimp [p2, p1]
          rw [hdiv, hmod, hget]; rfl
        have hp1_in_v1' : p1 ∈ circleOfFlat crs' (v0'.set r true) p0 := by
          rw [← hres_p2]
          exact (((hOrbNew.2.2.2.2.2.2.2 (v0'.set r true) hv1'_len_set).1 p0 hp0_m').2.2.2.2.2.1 p2 hp2_in_v1').2.2
        have h_p1_eq_p0 := h_orb_eq_new (v0'.set r true) hv1'_len_set p0 p1 hp0_m' hp1_in_v1' x
        exact ⟨fun h => Or.inl h, fun h => h.elim id (h_p1_eq_p0.mp)⟩
      · exact ((hSgNew.2.1 hsc').2 hand').2.2.2.1 x |>.symm
    · have hp2_in : p2 ∈ circleOfFlat crs' v0' p0 := (h_same_iff _ _ _ _).mp hsc'
      have h_p2_eq := h_orb_eq_new v0' hv0'_len p0 p2 hp0_m' hp2_in x
      have h_split := (hSgNew.2.2 hsc').2.2.1 x
      exact ⟨fun h => h_split.mp (h.elim id h_p2_eq.mp), fun h => Or.inl (h_split.mpr h)⟩

  have h_open_pj_node : ∀ pj : ℕ, (pj = p0 ∨ pj = p2) →
      (cpucIsOpenOrbit crs v0 pj = false → ∀ nd < nNodes, ι nd ∉ circleOfFlat crs' v0' pj) ∧
      (cpucIsOpenOrbit crs v0 pj = true →
        let aj := cpucOrbitBdryArc crs v0 pj
        let nd_j := bIdxOf aj
        aj ∈ bPrev ∧ nd_j < kB ∧ ι nd_j = cpucSubPortOfArc crs aj ∧
        nodeDisk nd_j = k_prev ∧
        (∀ x, x ∈ circleOfFlat crs v0 pj ↔ x ∈ circleOfFlat crs v0 (ι nd_j)) ∧
        (∀ x, x ∈ circleOfFlat crs' v0' pj ↔ x ∈ circleOfFlat crs' v0' (ι nd_j))) := by
    intro pj hpj
    have hpj_m : pj < 4 * m := by rcases hpj with rfl | rfl <;> omega
    have hpj_m' : pj < 4 * crs'.length := by rcases hpj with rfl | rfl <;> omega
    refine ⟨?_, ?_⟩
    · intro hcl nd hnd hin
      obtain ⟨h_eq, _⟩ := hBrV0.2.2.2.1 pj hpj_m hcl
      have hin0 := (h_eq (ι nd)).mp hin
      have hlt4m : ι nd < 4 * m := ((hOrbPrevV0.1 pj hpj_m).2.2.2.2.2.1 (ι nd) hin0).1
      have hι_lt := (hBridge.2.2.1 nd hnd).1
      have hfix : sigmaArcFlat crs (ι nd) = ι nd :=
        ((hBridge.2.2.2.2.1 (ι nd) hι_lt).mp ⟨nd, hnd, rfl⟩).resolve_left (by omega)
      exact (h_open_false_iff crs v0 pj).mp hcl (ι nd) hin0 hfix
    · intro hopen
      let aj := cpucOrbitBdryArc crs v0 pj
      obtain ⟨haj_B, hpaj_in⟩ := hOrbPrevV0.2.2.2.2.2.2.2.2.2 pj hpj_m hopen
      obtain ⟨hndj_lt, hndj_eq⟩ := h_bIdxOf_spec.1 aj haj_B
      have hι_eq : ι (bIdxOf aj) = cpucSubPortOfArc crs aj := by
        unfold ι cpucUstNodePort; rw [if_pos hndj_lt, hndj_eq]
      have hpaj_m : ι (bIdxOf aj) < 4 * m := by
        rw [hι_eq]; exact (hOrbPrev.2.2.2.2.1 aj haj_B).1
      have hpaj_m' : ι (bIdxOf aj) < 4 * crs'.length := by rw [hm_succ]; omega
      rw [← hι_eq] at hpaj_in
      have h_eq_prev : ∀ x, x ∈ circleOfFlat crs v0 pj ↔ x ∈ circleOfFlat crs v0 (ι (bIdxOf aj)) :=
        fun x => (h_orb_eq_prev v0 hv0_len pj (ι (bIdxOf aj)) hpj_m hpaj_in x).symm
      have hpj_in_ndj : pj ∈ circleOfFlat crs v0 (ι (bIdxOf aj)) :=
        (h_eq_prev pj).mp ((hOrbPrevV0.1 pj hpj_m).2.2.2.2.1)
      have hpj_in_ndj' : pj ∈ circleOfFlat crs' v0' (ι (bIdxOf aj)) :=
        hBrV0.2.2.2.2.1 (bIdxOf aj) hndj_lt pj hpj_in_ndj
      have h_eq_new : ∀ x, x ∈ circleOfFlat crs' v0' pj ↔ x ∈ circleOfFlat crs' v0' (ι (bIdxOf aj)) :=
        fun x => h_orb_eq_new v0' hv0'_len (ι (bIdxOf aj)) pj hpaj_m' hpj_in_ndj' x
      have hdisk_eq : nodeDisk (bIdxOf aj) = k_prev := by
        unfold nodeDisk chdPsNodeDisk
        rw [if_pos (Nat.blt_eq.mpr hndj_lt), hndj_eq]
        apply hC01_act aj haj_B
        rw [← hι_eq]
        rcases hpj with rfl | rfl
        · exact Or.inl hpaj_in
        · exact Or.inr hpaj_in
      exact ⟨haj_B, hndj_lt, hι_eq, hdisk_eq, h_eq_prev, h_eq_new⟩

  have h_act_node_iff : ∀ nd < nNodes,
      (vRoot.getD (nodeDisk nd) 0 = r_act ↔ ActPort0 (ι nd)) := by
    have h_W_step : ∀ u w : ℕ, R_01 u w → ActPort0 (ι u) → ActPort0 (ι w) := by
      intro u w ⟨hu, hw, hstep⟩ hu_act
      have h_Rsm0_step : (μ₀ u = w ∨ (u, w) ∈ sm0.glues ∨ (w, u) ∈ sm0.glues) → ActPort0 (ι w) := by
        intro h0
        rw [hsm0_glues] at h0
        have hw_in_u : ι w ∈ circleOfFlat crs' v0' (ι u) :=
          (hBrV0.2.2.2.2.2.1 u hu w hw).mpr (Relation.EqvGen.rel _ _ ⟨hu, hw, h0⟩)
        have hιu_lt : ι u < 4 * crs'.length := by rw [hm_succ]; exact (hBridge.2.2.1 u hu).1
        have hιw_lt : ι w < 4 * crs'.length := by rw [hm_succ]; exact (hBridge.2.2.1 w hw).1
        rcases hu_act with h_p0 | h_p2
        · exact Or.inl ((h_orb_eq_new v0' hv0'_len p0 (ι u) hp0_m' h_p0 (ι w)).mp hw_in_u)
        · exact Or.inr ((h_orb_eq_new v0' hv0'_len p2 (ι u) hp2_m' h_p2 (ι w)).mp hw_in_u)
      rcases hstep with h0 | h1 | hg1 | hg2
      · exact h_Rsm0_step (Or.inl h0)
      · by_cases hu_kB : u < kB
        · let a := bPrev.getD u 0
          have ha_B : a ∈ bPrev := (h_bIdxOf_spec.2 u hu_kB).1
          have hιu_eq : ι u = cpucSubPortOfArc crs a := by
            unfold ι cpucUstNodePort; rw [if_pos hu_kB]
          by_cases ha_old_act : cpucSubPortOfArc crs a ∈ circleOfFlat crs v0 p0 ∨
              cpucSubPortOfArc crs a ∈ circleOfFlat crs v0 p2
          · by_cases hM_eq : M1 = M0
            · have hμ_eq : μ₁ u = μ₀ u := by dsimp [μ₁, μ₀]; rw [hM_eq]
              exact h_Rsm0_step (Or.inl (hμ_eq.symm.trans h1))
            · 
              have h_m4 : sameCircleFlat crs v0 p0 p2 = false ∧
                  (cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2) = true := by
                by_contra hnot
                apply hM_eq
                dsimp [M0, M1]; rw [hv1_eq]
                cases hsc : sameCircleFlat crs v0 p0 p2
                · cases hand : cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2
                  · exact ((hSgPrev.2.1 hsc).1 hand).1
                  · exfalso; exact hnot ⟨hsc, hand⟩
                · exact (hSgPrev.2.2 hsc).1
              have h_v1_iff := ((hSgPrev.2.1 h_m4.1).2 h_m4.2).2.2.2.1
              rw [← hv1_eq] at h_v1_iff
              have hu_v1 : ι u ∈ circleOfFlat crs v1 p0 ∨ ι u ∈ circleOfFlat crs v1 p1 := by
                rw [h_v1_iff, hιu_eq]; exact ha_old_act
              have hw_in_u1 : ι w ∈ circleOfFlat crs v1 (ι u) := by
                rw [← h1]; exact (hBrV1.2.2.1 u hu_kB).2.2
              have hw_v1 : ι w ∈ circleOfFlat crs v1 p0 ∨ ι w ∈ circleOfFlat crs v1 p1 := by
                rcases hu_v1 with h_0 | h_1
                · exact Or.inl ((h_orb_eq_prev v1 hv1_len p0 (ι u) hp0_m h_0 (ι w)).mp hw_in_u1)
                · exact Or.inr ((h_orb_eq_prev v1 hv1_len p1 (ι u) hp1_m h_1 (ι w)).mp hw_in_u1)
              have hw_v0 : ι w ∈ circleOfFlat crs v0 p0 ∨ ι w ∈ circleOfFlat crs v0 p2 :=
                (h_v1_iff (ι w)).mp hw_v1
              obtain ⟨ho0_t, ho2_t⟩ := Bool.and_eq_true_iff.mp h_m4.2
              rcases hw_v0 with hw0 | hw2
              · obtain ⟨_, hnd0_lt, _, _, heq_p, heq_n⟩ := (h_open_pj_node p0 (Or.inl rfl)).2 ho0_t
                exact Or.inl ((heq_n (ι w)).mpr (hBrV0.2.2.2.2.1 _ hnd0_lt (ι w) ((heq_p (ι w)).mp hw0)))
              · obtain ⟨_, hnd2_lt, _, _, heq_p, heq_n⟩ := (h_open_pj_node p2 (Or.inr rfl)).2 ho2_t
                exact Or.inr ((heq_n (ι w)).mpr (hBrV0.2.2.2.2.1 _ hnd2_lt (ι w) ((heq_p (ι w)).mp hw2)))
          · push_neg at ha_old_act
            have hp_eq := (hC01_pass a ha_B ha_old_act.1 ha_old_act.2).1
            have hμ_eq : μ₁ u = μ₀ u := by
              dsimp only [μ₁, μ₀]
              rw [h_matchAdj_lo M1 u hu_kB, h_matchAdj_lo M0 u hu_kB]
              dsimp only [M1, M0, a] at hp_eq ⊢
              rw [hp_eq]
            exact h_Rsm0_step (Or.inl (hμ_eq.symm.trans h1))
        · obtain ⟨j, rfl⟩ : ∃ j, u = kB + j := ⟨u - kB, by omega⟩
          have hμ_eq : μ₁ (kB + j) = μ₀ (kB + j) := by
            dsimp only [μ₁, μ₀]
            rw [h_matchAdj_hi M1 j, h_matchAdj_hi M0 j]
          exact h_Rsm0_step (Or.inl (hμ_eq.symm.trans h1))
      · exact h_Rsm0_step (Or.inr (Or.inl hg1))
      · exact h_Rsm0_step (Or.inr (Or.inr hg2))

    have h_R01_symm : ∀ u w : ℕ, R_01 u w → R_01 w u := by
      intro u w ⟨hu, hw, hstep⟩
      refine ⟨hw, hu, ?_⟩
      rcases hstep with h0 | h1 | hg1 | hg2
      · exact Or.inl (by rw [← h0]; exact (hBrV0.2.1 u hu).2.1)
      · exact Or.inr (Or.inl (by rw [← h1]; exact (hBrV1.2.1 u hu).2.1))
      · exact Or.inr (Or.inr (Or.inr hg1))
      · exact Or.inr (Or.inr (Or.inl hg2))

    have h_W_eqv : ∀ u w : ℕ, Relation.EqvGen R_01 u w → (ActPort0 (ι u) ↔ ActPort0 (ι w)) := by
      intro u w hEqv
      induction hEqv with
      | rel a b hab => exact ⟨h_W_step a b hab, h_W_step b a (h_R01_symm a b hab)⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

    have h_base_exists : ∃ u_base < nNodes,
        vRoot.getD (nodeDisk u_base) 0 = r_act ∧ ActPort0 (ι u_base) := by
      rcases hOpen with ho0 | ho2
      · obtain ⟨_, hnd0_lt, _, hdisk0, _, heq_n⟩ := (h_open_pj_node p0 (Or.inl rfl)).2 ho0
        have hnd0_nodes : bIdxOf (cpucOrbitBdryArc crs v0 p0) < nNodes := by dsimp [nNodes]; omega
        have hι_lt : ι (bIdxOf (cpucOrbitBdryArc crs v0 p0)) < 4 * crs'.length := by
          rw [hm_succ]; exact (hBridge.2.2.1 _ hnd0_nodes).1
        exact ⟨_, hnd0_nodes, by rw [hdisk0], Or.inl ((heq_n _).mpr ((hOrbNewV0.1 _ hι_lt).2.2.2.2.1))⟩
      · obtain ⟨_, hnd2_lt, _, hdisk2, _, heq_n⟩ := (h_open_pj_node p2 (Or.inr rfl)).2 ho2
        have hnd2_nodes : bIdxOf (cpucOrbitBdryArc crs v0 p2) < nNodes := by dsimp [nNodes]; omega
        have hι_lt : ι (bIdxOf (cpucOrbitBdryArc crs v0 p2)) < 4 * crs'.length := by
          rw [hm_succ]; exact (hBridge.2.2.1 _ hnd2_nodes).1
        exact ⟨_, hnd2_nodes, by rw [hdisk2], Or.inr ((heq_n _).mpr ((hOrbNewV0.1 _ hι_lt).2.2.2.2.1))⟩

    obtain ⟨u_base, hub_lt, hub_root, hub_act⟩ := h_base_exists
    intro nd hnd
    constructor
    · intro hroot
      have h1 := (h_nd_root_iff u_base hub_lt r_act hr_act_mem).mp hub_root
      have h2 := (h_nd_root_iff nd hnd r_act hr_act_mem).mp hroot
      exact (h_W_eqv u_base nd (Relation.EqvGen.trans _ (repNd r_act) _ h1 (Relation.EqvGen.symm _ _ h2))).mp hub_act
    · intro hact
      rcases hact with hp0_in | hp2_in
      · cases ho0 : cpucIsOpenOrbit crs v0 p0
        · exfalso; exact (h_open_pj_node p0 (Or.inl rfl)).1 ho0 nd hnd hp0_in
        · obtain ⟨_, hnd0_lt, _, hdisk0, _, heq_n⟩ := (h_open_pj_node p0 (Or.inl rfl)).2 ho0
          have hnd0_nodes : bIdxOf (cpucOrbitBdryArc crs v0 p0) < nNodes := by dsimp [nNodes]; omega
          have hEqv0 := (hBrV0.2.2.2.2.2.1 _ hnd0_nodes nd hnd).mp ((heq_n (ι nd)).mp hp0_in)
          have hR01 := h_Rsm0_to_R01 _ _ (Relation.EqvGen.symm _ _ hEqv0)
          have hnd0_rt : vRoot.getD (nodeDisk (bIdxOf (cpucOrbitBdryArc crs v0 p0))) 0 = r_act := by
            rw [hdisk0]
          exact (h_nd_root_iff nd hnd r_act hr_act_mem).mpr
            (Relation.EqvGen.trans _ _ _ hR01 ((h_nd_root_iff _ hnd0_nodes r_act hr_act_mem).mp hnd0_rt))
      · cases ho2 : cpucIsOpenOrbit crs v0 p2
        · exfalso; exact (h_open_pj_node p2 (Or.inr rfl)).1 ho2 nd hnd hp2_in
        · obtain ⟨_, hnd2_lt, _, hdisk2, _, heq_n⟩ := (h_open_pj_node p2 (Or.inr rfl)).2 ho2
          have hnd2_nodes : bIdxOf (cpucOrbitBdryArc crs v0 p2) < nNodes := by dsimp [nNodes]; omega
          have hEqv2 := (hBrV0.2.2.2.2.2.1 _ hnd2_nodes nd hnd).mp ((heq_n (ι nd)).mp hp2_in)
          have hR01 := h_Rsm0_to_R01 _ _ (Relation.EqvGen.symm _ _ hEqv2)
          have hnd2_rt : vRoot.getD (nodeDisk (bIdxOf (cpucOrbitBdryArc crs v0 p2))) 0 = r_act := by
            rw [hdisk2]
          exact (h_nd_root_iff nd hnd r_act hr_act_mem).mpr
            (Relation.EqvGen.trans _ _ _ hR01 ((h_nd_root_iff _ hnd2_nodes r_act hr_act_mem).mp hnd2_rt))

  
  have h_openNds_eq : openNds = bNew.map ndOfLbl := by
    dsimp only [openNds, bNew, crs']
    have hbNew_fst : (khSmoothCrossing bPrev [] c false).openPairs.map Prod.fst = subFrontier (crs ++ [c]) :=
      hBridge.2.2.2.2.2.2.2.1
    rw [hsm0_openPairs, ← hbNew_fst, List.map_map]
    apply List.map_congr_left
    intro p hp
    have hp_eq := (hBridge.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp).2
    dsimp only [Function.comp, ndOfLbl]
    rw [hsm0_openPairs]
    exact hp_eq

  have h_glue_node_eq : ∀ rt ∈ roots,
      2 * (edges.filter (fun e => Nat.beq (vRoot.getD e 0) rt)).length +
        (bNew.filter (fun lbl => Nat.beq (vRoot.getD (nodeDisk (ndOfLbl lbl)) 0) rt)).length =
      ((List.range nNodes).filter (fun nd => Nat.beq (vRoot.getD (nodeDisk nd) 0) rt)).length := by
    intro rt hrt
    let P_nd (nd : ℕ) : Bool := Nat.beq (vRoot.getD (nodeDisk nd) 0) rt
    have hPerm := hBridge.2.2.2.2.2.2.2.2.2.2.1
    rw [← hsm0_glues, ← hsm0_openPairs] at hPerm
    have hLen := (hPerm.filter P_nd).length_eq
    rw [List.filter_append, List.length_append] at hLen
    have h_gl_len : ∀ gs : List (ℕ × ℕ),
        (∀ g ∈ gs, g ∈ sm0.glues) →
        ((gs.flatMap (fun g => [g.1, g.2])).filter P_nd).length =
          2 * ((gs.map (fun g => nodeDisk g.1)).filter (fun e => Nat.beq (vRoot.getD e 0) rt)).length := by
      intro gs
      induction gs with
      | nil => intros; simp
      | cons g gs ih =>
          intro hgs
          have hg_in : g ∈ sm0.glues := hgs g List.mem_cons_self
          have hg_b := hBridge.2.2.2.2.2.2.2.2.2.2.2.1 g (hsm0_glues ▸ hg_in)
          have h2_lt : g.2 < nNodes := hg_b.2.2.1
          have h1_lt : g.1 < nNodes := Nat.lt_trans hg_b.1 h2_lt
          have h_same_rt : P_nd g.2 = P_nd g.1 := by
            apply Bool.eq_iff_iff.mpr
            simp only [P_nd, Nat.beq_eq]
            rw [h_nd_root_iff g.2 h2_lt rt hrt, h_nd_root_iff g.1 h1_lt rt hrt]
            have hstep : Relation.EqvGen R_01 g.1 g.2 :=
              Relation.EqvGen.rel _ _ ⟨h1_lt, h2_lt, Or.inr (Or.inr (Or.inl hg_in))⟩
            exact ⟨fun h => Relation.EqvGen.trans _ g.2 _ hstep h,
                   fun h => Relation.EqvGen.trans _ g.1 _ (Relation.EqvGen.symm _ _ hstep) h⟩
          let P_e (e : ℕ) : Bool := Nat.beq (vRoot.getD e 0) rt
          change ((g.1 :: g.2 :: (gs.flatMap (fun g => [g.1, g.2]))).filter P_nd).length =
            2 * ((nodeDisk g.1 :: gs.map (fun g => nodeDisk g.1)).filter P_e).length
          have ih_len : ((gs.flatMap (fun g => [g.1, g.2])).filter P_nd).length =
              2 * ((gs.map (fun g => nodeDisk g.1)).filter P_e).length :=
            ih (fun x hx => hgs x (List.mem_cons_of_mem g hx))
          by_cases hp1 : P_nd g.1 = true
          · have hp2 : P_nd g.2 = true := h_same_rt.trans hp1
            have hbeq1 : P_e (nodeDisk g.1) = true := hp1
            rw [List.filter_cons_of_pos hp1, List.filter_cons_of_pos hp2,
                List.filter_cons_of_pos hbeq1, List.length_cons, List.length_cons,
                List.length_cons, ih_len]
            omega
          · have hn2 : ¬P_nd g.2 = true := by rw [h_same_rt]; exact hp1
            have hnb : ¬P_e (nodeDisk g.1) = true := hp1
            rw [List.filter_cons_of_neg hp1, List.filter_cons_of_neg hn2,
                List.filter_cons_of_neg hnb, ih_len]
    have h_op_len : (openNds.filter P_nd).length = (bNew.filter (fun lbl => P_nd (ndOfLbl lbl))).length := by
      rw [h_openNds_eq, List.filter_map, List.length_map]; rfl
    have h1 := h_gl_len sm0.glues (fun _ h => h)
    dsimp only [edges] at h1 ⊢
    rw [h1, h_op_len] at hLen
    exact hLen

  
  have h_c01_len :
      (∀ d < nF, (d ≠ k_prev ∨ M1 = M0) → (c01.getD d []).length = 2) ∧
      (sameCircleFlat crs v0 p0 p2 = false →
        (cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2) = true →
        (c01.getD k_prev []).length = 4) := by
    constructor
    · intro d hd hcond
      have hne := (hc01_spec.2.2.1 d hd).1
      have hcyc_nd : (c01.getD d []).Nodup := (hc01_spec.2.2.1 d hd).2.1.nodup
      let a := (c01.getD d []).headD 0
      have ha_in : a ∈ c01.getD d [] := h_headD_mem _ hne
      have ha_B : a ∈ bPrev := ((hc01_spec.2.2.1 d hd).2.2 a ha_in).1
      let b := khPartner M0 a
      obtain ⟨hb_B, hb_ne_a, hb_inv, _⟩ := hMG_prev.2.2.2.2.1 M0 hM0_bip |>.2.2.2.2 a ha_B
      have h_pM1_eq_M0 : ∀ x ∈ c01.getD d [], khPartner M1 x = khPartner M0 x := by
        intro x hx
        rcases hcond with hd_ne | hM_eq
        · have hx_B : x ∈ bPrev := ((hc01_spec.2.2.1 d hd).2.2 x hx).1
          have hx_idx : khCycleIdxOfPt c01 x = d :=
            ((hc01_spec.2.2.2.1 x hx_B).2.2 d hd |>.mp hx).symm
          by_contra hne_p
          have h_act_x : cpucSubPortOfArc crs x ∈ circleOfFlat crs v0 p0 ∨
              cpucSubPortOfArc crs x ∈ circleOfFlat crs v0 p2 := by
            by_contra hnot
            push_neg at hnot
            exact hne_p (hC01_pass x hx_B hnot.1 hnot.2).1
          exact hd_ne (hx_idx.symm.trans (hC01_act x hx_B h_act_x))
        · rw [hM_eq]
      have hb_in : b ∈ c01.getD d [] := ((hc01_spec.2.2.1 d hd).2.2 a ha_in).2.1
      have h_pair_closed : ∀ u v : ℕ,
          (khPartner M0 u = v ∨ khPartner M1 u = v) → (u = a ∨ u = b) → (v = a ∨ v = b) := by
        intro u v huv hu
        rcases hu with rfl | rfl
        · rcases huv with h0 | h1
          · exact Or.inr h0.symm
          · rw [h_pM1_eq_M0 a ha_in] at h1; exact Or.inr h1.symm
        · rcases huv with h0 | h1
          · exact Or.inl (h0.symm.trans hb_inv)
          · rw [h_pM1_eq_M0 b hb_in] at h1; exact Or.inl (h1.symm.trans hb_inv)
      have h_eqv_ab : ∀ x y : ℕ,
          Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) x y →
          ((x = a ∨ x = b) ↔ (y = a ∨ y = b)) := by
        intro x y hxy
        induction hxy with
        | rel u v huv =>
            refine ⟨h_pair_closed u v huv, ?_⟩
            have hsym : khPartner M0 v = u ∨ khPartner M1 v = u := by
              rcases huv with h0 | h1
              · left; rw [← h0]; exact h_partner_invol bPrev col M0 hBipPrev hM0_bip u
              · right; rw [← h1]; exact h_partner_invol bPrev col M1 hBipPrev hM1_bip u
            exact h_pair_closed v u hsym
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have h_ab_nd : [a, b].Nodup :=
        List.nodup_cons.mpr ⟨fun h => hb_ne_a (List.mem_singleton.mp h).symm, List.nodup_singleton _⟩
      have h_eq := h_nodup_filter_len (c01.getD d []) [a, b] (fun _ => true) hcyc_nd h_ab_nd
        (fun x => by
          rw [eq_self, and_true, List.mem_cons, List.mem_singleton]
          constructor
          · intro hx
            have hx_B := ((hc01_spec.2.2.1 d hd).2.2 x hx).1
            have had : khCycleIdxOfPt c01 a = d := ((hc01_spec.2.2.2.1 a ha_B).2.2 d hd |>.mp ha_in).symm
            have hxd : khCycleIdxOfPt c01 x = d := ((hc01_spec.2.2.2.1 x hx_B).2.2 d hd |>.mp hx).symm
            exact (h_eqv_ab a x ((hc01_spec.2.2.2.2 a ha_B x hx_B).mp (had.trans hxd.symm))).mp (Or.inl rfl)
          · rintro (h | h) <;> rw [h]
            · exact ha_in
            · exact hb_in)
      rw [List.filter_true] at h_eq; exact h_eq
    · intro hsc hand
      obtain ⟨_, _, _, _, ⟨a0, a2, ha0_B, ha2_B, hpa0_0, hpa2_2, hpa0_v1, hpa2_v1, hpb0_v1, hpb2_v1⟩⟩ :=
        (hSgPrev.2.1 hsc).2 hand
      rw [← hv1_eq] at hpa0_v1 hpa2_v1 hpb0_v1 hpb2_v1
      let b0_arc := khPartner M0 a0
      let b2_arc := khPartner M0 a2
      obtain ⟨hb0_B, hb0_ne_a0, hb0_inv, _⟩ := hMG_prev.2.2.2.2.1 M0 hM0_bip |>.2.2.2.2 a0 ha0_B
      obtain ⟨hb2_B, hb2_ne_a2, hb2_inv, _⟩ := hMG_prev.2.2.2.2.1 M0 hM0_bip |>.2.2.2.2 a2 ha2_B
      have hpb0_0 : cpucSubPortOfArc crs b0_arc ∈ circleOfFlat crs v0 p0 := by
        have hin := (hOrbPrevV0.2.2.2.2.2.2.2.2.1 a0 ha0_B).2.2.2.1
        exact (h_orb_eq_prev v0 hv0_len p0 _ hp0_m hpa0_0 _).mp hin
      have hpb2_2 : cpucSubPortOfArc crs b2_arc ∈ circleOfFlat crs v0 p2 := by
        have hin := (hOrbPrevV0.2.2.2.2.2.2.2.2.1 a2 ha2_B).2.2.2.1
        exact (h_orb_eq_prev v0 hv0_len p2 _ hp2_m hpa2_2 _).mp hin
      have h_disj_02 : ∀ x y : ℕ,
          cpucSubPortOfArc crs x ∈ circleOfFlat crs v0 p0 →
          cpucSubPortOfArc crs y ∈ circleOfFlat crs v0 p2 → x ≠ y := by
        intro x y hx0 hy2 hxy
        subst hxy
        have hpx_m : cpucSubPortOfArc crs x < 4 * m :=
          ((hOrbPrevV0.1 p0 hp0_m).2.2.2.2.2.1 _ hx0).1
        have hp2_in_p0 : p2 ∈ circleOfFlat crs v0 p0 :=
          (h_orb_eq_prev v0 hv0_len p0 _ hp0_m hx0 p2).mp
            ((h_orb_symm_prev v0 hv0_len p2 _ hp2_m hpx_m).mp hy2)
        exact (h_same_false_iff _ _ _ _).mp hsc hp2_in_p0
      have h4_nd : [a0, b0_arc, a2, b2_arc].Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h1 | h
          · exact hb0_ne_a0 h1.symm
          · rcases List.mem_cons.mp h with h2 | h
            · exact h_disj_02 a0 a2 hpa0_0 hpa2_2 h2
            · exact h_disj_02 a0 b2_arc hpa0_0 hpb2_2 (List.mem_singleton.mp h),
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h1 | h
          · exact h_disj_02 b0_arc a2 hpb0_0 hpa2_2 h1
          · exact h_disj_02 b0_arc b2_arc hpb0_0 hpb2_2 (List.mem_singleton.mp h),
        List.nodup_cons.mpr ⟨fun h => hb2_ne_a2 (List.mem_singleton.mp h).symm,
        List.nodup_singleton _⟩⟩⟩
      
      have h_arc_inj : ∀ x ∈ bPrev, ∀ y ∈ bPrev,
          cpucSubPortOfArc crs x = cpucSubPortOfArc crs y → x = y := by
        intro x hx y hy heq
        have h1 := (hOrbPrev.2.2.2.2.1 x hx).2.1
        have h2 := (hOrbPrev.2.2.2.2.1 y hy).2.1
        rw [heq] at h1; exact h1.symm.trans h2
      have h_M1_a0 : khPartner M1 a0 = a2 := by
        have h_bdry := (hOrbPrevV1.2.2.2.2.2.2.2.2.1 a0 ha0_B).2.2.2.2
        have hpa2_in_pa0 : cpucSubPortOfArc crs a2 ∈ circleOfFlat crs v1 (cpucSubPortOfArc crs a0) :=
          (h_orb_eq_prev v1 hv1_len p0 _ hp0_m hpa0_v1 _).mpr hpa2_v1
        have hpa2_lt := (hOrbPrev.2.2.2.2.1 a2 ha2_B).1
        have hpa2_fix : sigmaArcFlat crs (cpucSubPortOfArc crs a2) = cpucSubPortOfArc crs a2 :=
          (hOrbPrev.2.2.2.1 _ hpa2_lt).2.2.2.1.mpr
            (by rw [(hOrbPrev.2.2.2.2.1 a2 ha2_B).2.1]; exact ha2_B)
        rcases (h_bdry _ hpa2_in_pa0).mp hpa2_fix with heq0 | heq_p
        · exfalso; exact h_disj_02 a0 a2 hpa0_0 hpa2_2 (h_arc_inj a2 ha2_B a0 ha0_B heq0).symm
        · exact (h_arc_inj a2 ha2_B _ ((hMG_prev.2.2.2.2.1 M1 hM1_bip |>.2.2.2.2 a0 ha0_B).1) heq_p).symm
      have h_M1_a2 : khPartner M1 a2 = a0 := by
        rw [← h_M1_a0]; exact h_partner_invol bPrev col M1 hBipPrev hM1_bip a0
      have h_M1_b0 : khPartner M1 b0_arc = b2_arc := by
        have h_bdry := (hOrbPrevV1.2.2.2.2.2.2.2.2.1 b0_arc hb0_B).2.2.2.2
        have hpb2_in_pb0 : cpucSubPortOfArc crs b2_arc ∈ circleOfFlat crs v1 (cpucSubPortOfArc crs b0_arc) :=
          (h_orb_eq_prev v1 hv1_len p1 _ hp1_m hpb0_v1 _).mpr hpb2_v1
        have hpb2_lt := (hOrbPrev.2.2.2.2.1 b2_arc hb2_B).1
        have hpb2_fix : sigmaArcFlat crs (cpucSubPortOfArc crs b2_arc) = cpucSubPortOfArc crs b2_arc :=
          (hOrbPrev.2.2.2.1 _ hpb2_lt).2.2.2.1.mpr
            (by rw [(hOrbPrev.2.2.2.2.1 b2_arc hb2_B).2.1]; exact hb2_B)
        rcases (h_bdry _ hpb2_in_pb0).mp hpb2_fix with heq0 | heq_p
        · exfalso; exact h_disj_02 b0_arc b2_arc hpb0_0 hpb2_2 (h_arc_inj b2_arc hb2_B b0_arc hb0_B heq0).symm
        · exact (h_arc_inj b2_arc hb2_B _ ((hMG_prev.2.2.2.2.1 M1 hM1_bip |>.2.2.2.2 b0_arc hb0_B).1) heq_p).symm
      have h_M1_b2 : khPartner M1 b2_arc = b0_arc := by
        rw [← h_M1_b0]; exact h_partner_invol bPrev col M1 hBipPrev hM1_bip b0_arc
      have ha0_idx : khCycleIdxOfPt c01 a0 = k_prev := hC01_act a0 ha0_B (Or.inl hpa0_0)
      have hcyc_nd : (c01.getD k_prev []).Nodup := (hc01_spec.2.2.1 k_prev hk_prev).2.1.nodup
      have h_4_closed : ∀ u v : ℕ,
          (khPartner M0 u = v ∨ khPartner M1 u = v) →
          u ∈ [a0, b0_arc, a2, b2_arc] → v ∈ [a0, b0_arc, a2, b2_arc] := by
        intro u v huv hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        rcases hu with hu_eq | hu_eq | hu_eq | hu_eq <;> rw [hu_eq] at huv <;> rcases huv with h0 | h1
        · exact Or.inr (Or.inl h0.symm)
        · rw [h_M1_a0] at h1; exact Or.inr (Or.inr (Or.inl h1.symm))
        · rw [hb0_inv] at h0; exact Or.inl h0.symm
        · rw [h_M1_b0] at h1; exact Or.inr (Or.inr (Or.inr h1.symm))
        · exact Or.inr (Or.inr (Or.inr h0.symm))
        · rw [h_M1_a2] at h1; exact Or.inl h1.symm
        · rw [hb2_inv] at h0; exact Or.inr (Or.inr (Or.inl h0.symm))
        · rw [h_M1_b2] at h1; exact Or.inr (Or.inl h1.symm)
      have h_eqv_4 : ∀ x y : ℕ,
          Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) x y →
          (x ∈ [a0, b0_arc, a2, b2_arc] ↔ y ∈ [a0, b0_arc, a2, b2_arc]) := by
        intro x y hxy
        induction hxy with
        | rel u v huv =>
            refine ⟨h_4_closed u v huv, ?_⟩
            have hsym : khPartner M0 v = u ∨ khPartner M1 v = u := by
              rcases huv with h0 | h1
              · left; rw [← h0]; exact h_partner_invol bPrev col M0 hBipPrev hM0_bip u
              · right; rw [← h1]; exact h_partner_invol bPrev col M1 hBipPrev hM1_bip u
            exact h_4_closed v u hsym
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have h_eq := h_nodup_filter_len (c01.getD k_prev []) [a0, b0_arc, a2, b2_arc] (fun _ => true) hcyc_nd h4_nd
        (fun x => by
          rw [eq_self, and_true]
          constructor
          · intro hx
            have hx_B := ((hc01_spec.2.2.1 k_prev hk_prev).2.2 x hx).1
            have hx_idx : khCycleIdxOfPt c01 x = k_prev :=
              ((hc01_spec.2.2.2.1 x hx_B).2.2 k_prev hk_prev |>.mp hx).symm
            exact (h_eqv_4 a0 x
              ((hc01_spec.2.2.2.2 a0 ha0_B x hx_B).mp (ha0_idx.trans hx_idx.symm))).mp List.mem_cons_self
          · intro hx
            have h_in_k : ∀ y : ℕ, y ∈ bPrev →
                Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) a0 y →
                y ∈ c01.getD k_prev [] := by
              intro y hyB heqv
              have hy_idx : khCycleIdxOfPt c01 y = k_prev :=
                ((hc01_spec.2.2.2.2 a0 ha0_B y hyB).mpr heqv).symm.trans ha0_idx
              rw [← hy_idx]
              exact (hc01_spec.2.2.2.1 y hyB).2.1
            rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hx
            rcases hx with hx_eq | hx_eq | hx_eq | hx_eq <;> rw [hx_eq]
            · exact h_in_k a0 ha0_B (Relation.EqvGen.refl _)
            · exact h_in_k b0_arc hb0_B (Relation.EqvGen.rel _ _ (Or.inl rfl))
            · exact h_in_k a2 ha2_B (Relation.EqvGen.rel _ _ (Or.inr h_M1_a0))
            · exact h_in_k b2_arc hb2_B (Relation.EqvGen.trans _ a2 _
                (Relation.EqvGen.rel _ _ (Or.inr h_M1_a0))
                (Relation.EqvGen.rel _ _ (Or.inl rfl))))
      rw [List.filter_true] at h_eq; exact h_eq

  have h_disk_fib_len : ∀ d < nF + 2,
      ((List.range nNodes).filter (fun nd => Nat.beq (nodeDisk nd) d)).length =
        if d < nF then (c01.getD d []).length else 2 := by
    intro d hd
    have h_split := h_range_filter_add kB 4 (fun nd => Nat.beq (nodeDisk nd) d)
    dsimp only [nNodes]
    rw [h_split]
    by_cases hd_nF : d < nF
    · rw [if_pos hd_nF]
      have h_hi0 : ((List.range 4).filter (fun j => Nat.beq (nodeDisk (kB + j)) d)).length = 0 := by
        apply List.length_eq_zero_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        have hj4 := List.mem_range.mp hj
        have hhi := (h_nodeDisk_props (kB + j) (by dsimp [nNodes]; omega)).2.2.1 (by omega)
        rw [Nat.beq_eq]
        rcases hhi with h | h <;> omega
      rw [h_hi0, add_zero]
      
      have hcyc_nd : (c01.getD d []).Nodup := (hc01_spec.2.2.1 d hd_nF).2.1.nodup
      have h_map_B : bPrev = (List.range kB).map (fun nd => bPrev.getD nd 0) := by
        apply List.ext_getElem
        · simp [kB]
        · intro i h1 _
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem h1, Option.getD_some]
      have h_filt_B : (bPrev.filter (fun a => Nat.beq (khCycleIdxOfPt c01 a) d)).length =
          ((List.range kB).filter (fun nd => Nat.beq (nodeDisk nd) d)).length := by
        conv_lhs => rw [h_map_B]
        rw [List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro nd hnd
        have hlt := List.mem_range.mp hnd
        dsimp only [Function.comp]
        rw [h_nodeDisk_lo nd hlt]
      rw [← h_filt_B]
      exact h_nodup_filter_len bPrev (c01.getD d []) _ hbPrev_nd hcyc_nd
        (fun a => by
          rw [Nat.beq_eq]
          constructor
          · rintro ⟨haB, hd_eq⟩; rw [← hd_eq]; exact (hc01_spec.2.2.2.1 a haB).2.1
          · intro ha_in
            have haB := ((hc01_spec.2.2.1 d hd_nF).2.2 a ha_in).1
            exact ⟨haB, ((hc01_spec.2.2.2.1 a haB).2.2 d hd_nF |>.mp ha_in).symm⟩)
    · rw [if_neg hd_nF]
      have h_lo0 : ((List.range kB).filter (fun nd => Nat.beq (nodeDisk nd) d)).length = 0 := by
        apply List.length_eq_zero_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro nd hnd
        have hlt := List.mem_range.mp hnd
        have hlo := (h_nodeDisk_props nd (by dsimp [nNodes]; omega)).2.1 hlt
        rw [Nat.beq_eq]; omega
      rw [h_lo0, zero_add]
      have h_facts := h_hi4_facts (fun t => nodeDisk (kB + t)) nF res h_nodeDisk_hi
      have hd_cases : d = nF ∨ d = nF + 1 := by omega
      rcases hd_cases with h_eq | h_eq <;> rw [h_eq]
      · exact h_facts.2.2.2.2.1
      · exact h_facts.2.2.2.2.2

  have h_nCnt_vs_dCnt : ∀ rt ∈ roots,
      let nCnt := ((List.range nNodes).filter (fun nd => Nat.beq (vRoot.getD (nodeDisk nd) 0) rt)).length
      let dCnt := ((List.range (nF + 2)).filter (fun d => Nat.beq (vRoot.getD d 0) rt)).length
      ((rt ≠ r_act ∨ M1 = M0) → nCnt = 2 * dCnt) ∧
      (rt = r_act → sameCircleFlat crs v0 p0 p2 = false →
        (cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2) = true →
        nCnt = 2 * dCnt + 2) := by
    have h_disj_or_len : ∀ (L : List ℕ) (q1 q2 : ℕ → Bool),
        (∀ x, ¬(q1 x = true ∧ q2 x = true)) →
        (L.filter (fun x => q1 x || q2 x)).length = (L.filter q1).length + (L.filter q2).length := by
      intro L q1 q2 hdisj
      induction L with
      | nil => simp
      | cons a as ih =>
          cases h1 : q1 a <;> cases h2 : q2 a
          · simp [List.filter_cons, h1, h2, ih]
          · simp [List.filter_cons, h1, h2, ih]; omega
          · simp [List.filter_cons, h1, h2, ih]; omega
          · exfalso; exact hdisj a ⟨h1, h2⟩
    have h_fib_sum : ∀ (N : ℕ) (f : ℕ → ℕ) (S : List ℕ), S.Nodup →
        ((List.range N).filter (fun nd => decide (f nd ∈ S))).length =
          (S.map (fun d => ((List.range N).filter (fun nd => Nat.beq (f nd) d)).length)).sum := by
      intro N f S hS
      induction S with
      | nil => simp
      | cons d ds ih =>
          rw [List.nodup_cons] at hS
          have h_congr : (List.range N).filter (fun nd => decide (f nd ∈ d :: ds)) =
              (List.range N).filter (fun nd => Nat.beq (f nd) d || decide (f nd ∈ ds)) := by
            apply List.filter_congr
            intro nd _
            by_cases h : f nd = d
            · subst h; simp [Nat.beq_eq]
            · simp [List.mem_cons, h, Nat.beq_eq]
          rw [h_congr, h_disj_or_len _ _ _ (fun x ⟨h1, h2⟩ => hS.1 (Nat.eq_of_beq_eq_true h1 ▸ of_decide_eq_true h2)),
              ih hS.2, List.map_cons, List.sum_cons]
    intro rt _ nCnt dCnt
    let S := (List.range (nF + 2)).filter (fun d => Nat.beq (vRoot.getD d 0) rt)
    have hS_nd : S.Nodup := List.nodup_range.filter _
    have hnCnt_eq : nCnt = (S.map (fun d => ((List.range nNodes).filter (fun nd => Nat.beq (nodeDisk nd) d)).length)).sum := by
      rw [← h_fib_sum nNodes nodeDisk S hS_nd]
      dsimp only [nCnt]
      congr 1
      apply List.filter_congr
      intro nd hnd
      have hd_lt := (h_nodeDisk_props nd (List.mem_range.mp hnd)).1
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      dsimp only [S]
      rw [List.mem_filter, List.mem_range]
      exact ⟨fun h => ⟨hd_lt, h⟩, fun h => h.2⟩
    have h_sum_2 : ∀ L : List ℕ, (L.map (fun _ => 2)).sum = 2 * L.length := by
      intro L; induction L with | nil => simp | cons _ _ ih => simp [ih]; omega
    constructor
    · intro hcond
      rw [hnCnt_eq]
      have h_all2 : S.map (fun d => ((List.range nNodes).filter (fun nd => Nat.beq (nodeDisk nd) d)).length) =
          S.map (fun _ => 2) := by
        apply List.map_congr_left
        intro d hdS
        rw [List.mem_filter, List.mem_range] at hdS
        rw [h_disk_fib_len d hdS.1]
        split_ifs with hd_nF
        · apply h_c01_len.1 d hd_nF
          rcases hcond with hrt_ne | hM_eq
          · left
            intro hdk
            subst hdk
            exact hrt_ne (Nat.eq_of_beq_eq_true hdS.2).symm
          · exact Or.inr hM_eq
        · rfl
      rw [h_all2, h_sum_2]
    · intro hrt_eq hsc hand
      subst hrt_eq
      rw [hnCnt_eq]
      have hk_in_S : k_prev ∈ S :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), Eq.mpr Nat.beq_eq rfl⟩
      obtain ⟨l1, l2, hl⟩ := List.append_of_mem hk_in_S
      have hnd_split : (l1 ++ k_prev :: l2).Nodup := hl ▸ hS_nd
      obtain ⟨_, hcons_nd, hdisj⟩ := List.nodup_append.mp hnd_split
      rw [List.nodup_cons] at hcons_nd
      have hS_len : dCnt = l1.length + 1 + l2.length := by
        change S.length = _
        rw [hl, List.length_append, List.length_cons]; omega
      rw [hl, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hl1_2 : l1.map (fun d => ((List.range nNodes).filter (fun nd => Nat.beq (nodeDisk nd) d)).length) =
          l1.map (fun _ => 2) := by
        apply List.map_congr_left
        intro d hd1
        have hdS : d ∈ S := hl ▸ List.mem_append_left _ hd1
        have hd_lt := List.mem_range.mp (List.mem_filter.mp hdS).1
        have hne : d ≠ k_prev := fun h => hdisj d hd1 k_prev List.mem_cons_self h
        rw [h_disk_fib_len d hd_lt]
        split_ifs with hlt
        · exact h_c01_len.1 d hlt (Or.inl hne)
        · rfl
      have hl2_2 : l2.map (fun d => ((List.range nNodes).filter (fun nd => Nat.beq (nodeDisk nd) d)).length) =
          l2.map (fun _ => 2) := by
        apply List.map_congr_left
        intro d hd2
        have hdS : d ∈ S := hl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd2)
        have hd_lt := List.mem_range.mp (List.mem_filter.mp hdS).1
        have hne : d ≠ k_prev := fun h => hcons_nd.1 (h ▸ hd2)
        rw [h_disk_fib_len d hd_lt]
        split_ifs with hlt
        · exact h_c01_len.1 d hlt (Or.inl hne)
        · rfl
      have hk4 : ((List.range nNodes).filter (fun nd => Nat.beq (nodeDisk nd) k_prev)).length = 4 := by
        rw [h_disk_fib_len k_prev (by omega), if_pos hk_prev]
        exact h_c01_len.2 hsc hand
      rw [hl1_2, hl2_2, hk4, h_sum_2, h_sum_2, hS_len]
      omega

  
  let capsOf (rt : ℕ) := (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + 2 + i) 0) rt)
  let cupsOf (rt : ℕ) := (List.range nL1).filter (fun i => Nat.beq (vRoot.getD (nF + 2 + nL0 + i) 0) rt)
  let outsOf (rt : ℕ) := (List.range outRoots.length).filter (fun idx =>
    Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) rt)

  have h_vCnt_split : ∀ rt : ℕ,
      ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) rt)).length =
        ((List.range (nF + 2)).filter (fun d => Nat.beq (vRoot.getD d 0) rt)).length +
        (capsOf rt).length + (cupsOf rt).length := by
    intro rt
    dsimp only [nVerts, capsOf, cupsOf]
    rw [h_range_filter_add (nF + 2 + nL0) nL1, h_range_filter_add (nF + 2) nL0]

  have h_cap_mem_iff : ∀ rt ∈ roots, ∀ i < nL0,
      i ∈ capsOf rt ↔ vRoot.getD (nodeDisk ((sm0.loops.getD i []).headD 0)) 0 = rt := by
    intro rt hrt i hi
    obtain ⟨hrt_lt, hrt_eq⟩ := h_root_self rt hrt
    dsimp only [capsOf]
    rw [List.mem_filter, List.mem_range]
    simp only [hi, true_and, Nat.beq_eq]
    have hi_v : nF + 2 + i < nVerts := by dsimp [nVerts]; omega
    obtain ⟨hne, _, hmem, _, _, _⟩ := hBrV0.2.2.2.2.2.2.2.1 i hi
    have hhd_lt : (sm0.loops.getD i []).headD 0 < nNodes := (hmem _ (h_headD_mem _ hne)).1
    have hrep_i : repNd (nF + 2 + i) = (sm0.loops.getD i []).headD 0 := by
      dsimp [repNd]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    rw [h_nd_root_iff _ hhd_lt rt hrt]
    conv_lhs => rw [← hrt_eq, h_uf_iff_R01 (nF + 2 + i) hi_v rt hrt_lt, hrep_i]

  have h_cup_mem_iff : ∀ rt ∈ roots, ∀ j < nL1,
      j ∈ cupsOf rt ↔ vRoot.getD (nodeDisk ((sm1.loops.getD j []).headD 0)) 0 = rt := by
    intro rt hrt j hj
    obtain ⟨hrt_lt, hrt_eq⟩ := h_root_self rt hrt
    dsimp only [cupsOf]
    rw [List.mem_filter, List.mem_range]
    simp only [hj, true_and, Nat.beq_eq]
    have hj_v : nF + 2 + nL0 + j < nVerts := by dsimp [nVerts]; omega
    obtain ⟨hne, _, hmem, _, _, _⟩ := hBrV1.2.2.2.2.2.2.2.1 j hj
    have hhd_lt : (sm1.loops.getD j []).headD 0 < nNodes := (hmem _ (h_headD_mem _ hne)).1
    have hrep_j : repNd (nF + 2 + nL0 + j) = (sm1.loops.getD j []).headD 0 := by
      dsimp [repNd]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    rw [h_nd_root_iff _ hhd_lt rt hrt]
    conv_lhs => rw [← hrt_eq, h_uf_iff_R01 (nF + 2 + nL0 + j) hj_v rt hrt_lt, hrep_j]

  have houtLen : outRoots.length = nOut := by simp [outRoots, nOut]
  have hout_lt : ∀ idx < nOut, outRoots.getD idx 0 < nVerts := by
    intro idx hidx
    have hne := (hcOut_spec.2.2.1 idx hidx).1
    have hhd_in := h_headD_mem _ hne
    have hhd_B := ((hcOut_spec.2.2.1 idx hidx).2.2 _ hhd_in).1
    have hnd_lt : ndOfLbl ((cOut.getD idx []).headD 0) < nNodes := by
      dsimp only [ndOfLbl]; rw [hsm0_openPairs]
      exact (hBridge.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hhd_B).2.1
    have hget : outRoots.getD idx 0 = nodeDisk (ndOfLbl ((cOut.getD idx []).headD 0)) := by
      dsimp [outRoots]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [hget]
    have h1 := (h_nodeDisk_props _ hnd_lt).1
    dsimp [nVerts]; omega

  have h_out_mem_iff : ∀ rt : ℕ, ∀ idx < nOut,
      idx ∈ outsOf rt ↔ vRoot.getD (nodeDisk (ndOfLbl ((cOut.getD idx []).headD 0))) 0 = rt := by
    intro rt idx hidx
    dsimp only [outsOf]
    rw [List.mem_filter, List.mem_range, houtLen]
    simp only [hidx, true_and, Nat.beq_eq]
    have hget : outRoots.getD idx 0 = nodeDisk (ndOfLbl ((cOut.getD idx []).headD 0)) := by
      dsimp [outRoots]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [hget]

  
  have h_passive_full : ∀ rt ∈ roots, rt ≠ r_act →
      ((∃ i0 < nL0, ∃ i1 < nL1,
          capsOf rt = [i0] ∧ cupsOf rt = [i1] ∧ outsOf rt = [] ∧
          sm0.loops.getD i0 [] = sm1.loops.getD i1 []) ∨
       (∃ idx < nOut, capsOf rt = [] ∧ cupsOf rt = [] ∧ outsOf rt = [idx])) ∧
      2 + (edges.filter (fun e => Nat.beq (vRoot.getD e 0) rt)).length =
        (outsOf rt).length + ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) rt)).length := by
    intro rt hrt hrt_ne
    obtain ⟨hrt_lt, _⟩ := h_root_self rt hrt
    let nd_rep := repNd rt
    have hrep_lt : nd_rep < nNodes := h_repNd_lt rt hrt_lt
    have hrep_rt : vRoot.getD (nodeDisk nd_rep) 0 = rt :=
      (h_nd_root_iff nd_rep hrep_lt rt hrt).mpr (Relation.EqvGen.refl _)
    
    have h_μ1_eq_μ0_on_rt : ∀ nd < nNodes, vRoot.getD (nodeDisk nd) 0 = rt → μ₁ nd = μ₀ nd := by
      intro nd hnd hnd_rt
      by_cases hlt : nd < kB
      · let a := bPrev.getD nd 0
        have ha_B : a ∈ bPrev := (h_bIdxOf_spec.2 nd hlt).1
        have hnot_act : ¬ActPort0 (ι nd) := fun h => hrt_ne (hnd_rt.symm.trans ((h_act_node_iff nd hnd).mpr h))
        have hι_eq : ι nd = cpucSubPortOfArc crs a := by unfold ι cpucUstNodePort; rw [if_pos hlt]
        have hnp0 : cpucSubPortOfArc crs a ∉ circleOfFlat crs v0 p0 := by
          intro h0
          have ho0 : cpucIsOpenOrbit crs v0 p0 = true :=
            (h_open_true_iff _ _ _).mpr ⟨_, h0,
              (hOrbPrev.2.2.2.1 _ ((hOrbPrev.2.2.2.2.1 a ha_B).1)).2.2.2.1.mpr
                (by rw [(hOrbPrev.2.2.2.2.1 a ha_B).2.1]; exact ha_B)⟩
          obtain ⟨_, hnd0_lt, _, _, heq_p, heq_n⟩ := (h_open_pj_node p0 (Or.inl rfl)).2 ho0
          exact hnot_act (Or.inl ((heq_n (ι nd)).mpr
            (hBrV0.2.2.2.2.1 _ hnd0_lt (ι nd) ((heq_p (ι nd)).mp (hι_eq ▸ h0)))))
        have hnp2 : cpucSubPortOfArc crs a ∉ circleOfFlat crs v0 p2 := by
          intro h2
          have ho2 : cpucIsOpenOrbit crs v0 p2 = true :=
            (h_open_true_iff _ _ _).mpr ⟨_, h2,
              (hOrbPrev.2.2.2.1 _ ((hOrbPrev.2.2.2.2.1 a ha_B).1)).2.2.2.1.mpr
                (by rw [(hOrbPrev.2.2.2.2.1 a ha_B).2.1]; exact ha_B)⟩
          obtain ⟨_, hnd2_lt, _, _, heq_p, heq_n⟩ := (h_open_pj_node p2 (Or.inr rfl)).2 ho2
          exact hnot_act (Or.inr ((heq_n (ι nd)).mpr
            (hBrV0.2.2.2.2.1 _ hnd2_lt (ι nd) ((heq_p (ι nd)).mp (hι_eq ▸ h2)))))
        have hp_eq := (hC01_pass a ha_B hnp0 hnp2).1
        dsimp only [μ₁, μ₀]
        rw [h_matchAdj_lo M1 nd hlt, h_matchAdj_lo M0 nd hlt]
        dsimp only [M1, M0, a] at hp_eq ⊢
        rw [hp_eq]
      · obtain ⟨j, rfl⟩ : ∃ j, nd = kB + j := ⟨nd - kB, by omega⟩
        dsimp only [μ₁, μ₀]
        rw [h_matchAdj_hi M1 j, h_matchAdj_hi M0 j]

    let R_sm0 (u w : ℕ) : Prop :=
      u < nNodes ∧ w < nNodes ∧ (μ₀ u = w ∨ (u, w) ∈ (khSmoothCrossing bPrev [] c false).glues ∨
        (w, u) ∈ (khSmoothCrossing bPrev [] c false).glues)
    let R_sm1 (u w : ℕ) : Prop :=
      u < nNodes ∧ w < nNodes ∧ (μ₁ u = w ∨ (u, w) ∈ (khSmoothCrossing bPrev [] c false).glues ∨
        (w, u) ∈ (khSmoothCrossing bPrev [] c false).glues)

    have h_R01_symm_local : ∀ u w : ℕ, R_01 u w → R_01 w u := by
      intro u w ⟨hu, hw, hstep⟩
      refine ⟨hw, hu, ?_⟩
      rcases hstep with h0 | h1 | hg1 | hg2
      · exact Or.inl (by rw [← h0]; exact (hBrV0.2.1 u hu).2.1)
      · exact Or.inr (Or.inl (by rw [← h1]; exact (hBrV1.2.1 u hu).2.1))
      · exact Or.inr (Or.inr (Or.inr hg1))
      · exact Or.inr (Or.inr (Or.inl hg2))

    have h_R01_pres : ∀ u w : ℕ, Relation.EqvGen R_01 u w →
        (u < nNodes ∧ vRoot.getD (nodeDisk u) 0 = rt ↔ w < nNodes ∧ vRoot.getD (nodeDisk w) 0 = rt) := by
      intro u w hEqv
      induction hEqv with
      | rel a b hab =>
          have ⟨ha, hb, _⟩ := hab
          constructor
          · rintro ⟨_, ha_rt⟩
            refine ⟨hb, (h_nd_root_iff b hb rt hrt).mpr ?_⟩
            exact Relation.EqvGen.trans _ a _ (Relation.EqvGen.rel _ _ (h_R01_symm_local a b hab))
              ((h_nd_root_iff a ha rt hrt).mp ha_rt)
          · rintro ⟨_, hb_rt⟩
            refine ⟨ha, (h_nd_root_iff a ha rt hrt).mpr ?_⟩
            exact Relation.EqvGen.trans _ b _ (Relation.EqvGen.rel _ _ hab)
              ((h_nd_root_iff b hb rt hrt).mp hb_rt)
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

    have h_R01_to_Rsm01 : ∀ u w : ℕ, Relation.EqvGen R_01 u w →
        u < nNodes → vRoot.getD (nodeDisk u) 0 = rt →
        Relation.EqvGen R_sm0 u w ∧ Relation.EqvGen R_sm1 u w := by
      intro u w hEqv
      induction hEqv with
      | rel a b hab =>
          intro _ ha_rt
          obtain ⟨ha, hb, hstep⟩ := hab
          have hμ_eq := h_μ1_eq_μ0_on_rt a ha ha_rt
          constructor
          · apply Relation.EqvGen.rel
            dsimp only [R_sm0]
            rw [← hsm0_glues]
            rcases hstep with h0 | h1 | hg1 | hg2
            · exact ⟨ha, hb, Or.inl h0⟩
            · exact ⟨ha, hb, Or.inl (hμ_eq ▸ h1)⟩
            · exact ⟨ha, hb, Or.inr (Or.inl hg1)⟩
            · exact ⟨ha, hb, Or.inr (Or.inr hg2)⟩
          · apply Relation.EqvGen.rel
            dsimp only [R_sm1]
            rw [← hsm0_glues]
            rcases hstep with h0 | h1 | hg1 | hg2
            · exact ⟨ha, hb, Or.inl (hμ_eq.symm ▸ h0)⟩
            · exact ⟨ha, hb, Or.inl h1⟩
            · exact ⟨ha, hb, Or.inr (Or.inl hg1)⟩
            · exact ⟨ha, hb, Or.inr (Or.inr hg2)⟩
      | refl _ => exact fun _ _ => ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩
      | symm a b hab ih =>
          intro hb hb_rt
          obtain ⟨ha, ha_rt⟩ := (h_R01_pres a b hab).mpr ⟨hb, hb_rt⟩
          obtain ⟨h0, h1⟩ := ih ha ha_rt
          exact ⟨Relation.EqvGen.symm _ _ h0, Relation.EqvGen.symm _ _ h1⟩
      | trans u v w huv _ ih1 ih2 =>
          intro hu hu_rt
          obtain ⟨hv, hv_rt⟩ := (h_R01_pres u v huv).mp ⟨hu, hu_rt⟩
          obtain ⟨h0_1, h1_1⟩ := ih1 hu hu_rt
          obtain ⟨h0_2, h1_2⟩ := ih2 hv hv_rt
          exact ⟨Relation.EqvGen.trans _ _ _ h0_1 h0_2, Relation.EqvGen.trans _ _ _ h1_1 h1_2⟩

    have h_rt_iff_Rsm : ∀ nd < nNodes,
        (vRoot.getD (nodeDisk nd) 0 = rt ↔ Relation.EqvGen R_sm0 nd_rep nd) ∧
        (vRoot.getD (nodeDisk nd) 0 = rt ↔ Relation.EqvGen R_sm1 nd_rep nd) := by
      intro nd hnd
      rw [h_nd_root_iff nd hnd rt hrt]
      constructor
      · exact ⟨fun h => (h_R01_to_Rsm01 nd_rep nd (Relation.EqvGen.symm _ _ h) hrep_lt hrep_rt).1,
               fun h => Relation.EqvGen.symm _ _ (h_Rsm0_to_R01 _ _ h)⟩
      · exact ⟨fun h => (h_R01_to_Rsm01 nd_rep nd (Relation.EqvGen.symm _ _ h) hrep_lt hrep_rt).2,
               fun h => Relation.EqvGen.symm _ _ (h_Rsm1_to_R01 _ _ h)⟩

    have h_glue_rt := h_glue_node_eq rt hrt
    have h_nCnt_rt := (h_nCnt_vs_dCnt rt hrt).1 (Or.inl hrt_ne)
    rw [h_nCnt_rt] at h_glue_rt

    cases hop0 : cpucIsOpenOrbit crs' v0' (ι nd_rep)
    · 
      have h_uopen0 : (bNew.filter (fun lbl => Nat.beq (vRoot.getD (nodeDisk (ndOfLbl lbl)) 0) rt)).length = 0 := by
        apply List.length_eq_zero_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro lbl hlbl hbeq
        have hnd_lt : ndOfLbl lbl < nNodes := by
          dsimp [ndOfLbl]; rw [hsm0_openPairs]
          exact (hBridge.2.2.2.2.2.2.2.2.2.2.2.2.1 lbl hlbl).2.1
        have heqv0 := (h_rt_iff_Rsm _ hnd_lt).1.mp (Nat.eq_of_beq_eq_true hbeq)
        have hop_t : cpucIsOpenOrbit crs' v0' (ι nd_rep) = true := by
          apply (hBrV0.2.2.2.2.2.2.2.2.2.1 nd_rep hrep_lt).2.mpr
          refine ⟨lbl, hlbl, ?_⟩
          dsimp [ndOfLbl] at heqv0
          rw [hsm0_openPairs] at heqv0
          exact heqv0
        rw [hop0] at hop_t; cases hop_t
      have hout_nil : outsOf rt = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro idx hidx
        have hidx_lt : idx < nOut := by
          have h := List.mem_range.mp (List.mem_filter.mp hidx).1
          rw [houtLen] at h; exact h
        have hrt_eq := (h_out_mem_iff rt idx hidx_lt).mp hidx
        have hhd_B := ((hcOut_spec.2.2.1 idx hidx_lt).2.2 _ (h_headD_mem _ (hcOut_spec.2.2.1 idx hidx_lt).1)).1
        have hmem_filt : (cOut.getD idx []).headD 0 ∈
            bNew.filter (fun lbl => Nat.beq (vRoot.getD (nodeDisk (ndOfLbl lbl)) 0) rt) :=
          List.mem_filter.mpr ⟨hhd_B, Eq.mpr Nat.beq_eq hrt_eq⟩
        have hnil := List.length_eq_zero_iff.mp h_uopen0
        rw [hnil] at hmem_filt; cases hmem_filt
      obtain ⟨i0, hi0, hrep_in_i0⟩ := (hBrV0.2.2.2.2.2.2.2.2.2.1 nd_rep hrep_lt).1.mp hop0
      have hop1 : cpucIsOpenOrbit crs' v1' (ι nd_rep) = false := by
        cases h1 : cpucIsOpenOrbit crs' v1' (ι nd_rep)
        · rfl
        · exfalso
          obtain ⟨lbl, hlbl, heqv1⟩ := (hBrV1.2.2.2.2.2.2.2.2.2.1 nd_rep hrep_lt).2.mp h1
          have hnd_lt : ndOfLbl lbl < nNodes := by
            dsimp [ndOfLbl]; rw [hsm0_openPairs]
            exact (hBridge.2.2.2.2.2.2.2.2.2.2.2.2.1 lbl hlbl).2.1
          have heqv1' : Relation.EqvGen R_sm1 nd_rep (ndOfLbl lbl) := by
            dsimp [ndOfLbl]; rw [hsm0_openPairs]; exact heqv1
          have hrt_lbl := (h_rt_iff_Rsm _ hnd_lt).2.mpr heqv1'
          have hmem_filt : lbl ∈ bNew.filter (fun l => Nat.beq (vRoot.getD (nodeDisk (ndOfLbl l)) 0) rt) :=
            List.mem_filter.mpr ⟨hlbl, Eq.mpr Nat.beq_eq hrt_lbl⟩
          rw [List.length_eq_zero_iff.mp h_uopen0] at hmem_filt; cases hmem_filt
      obtain ⟨i1, hi1, hrep_in_i1⟩ := (hBrV1.2.2.2.2.2.2.2.2.2.1 nd_rep hrep_lt).1.mp hop1

      
      obtain ⟨hne0, hpw0, hmem0, _, heqv_l0, _⟩ := hBrV0.2.2.2.2.2.2.2.1 i0 hi0
      obtain ⟨hne1, hpw1, hmem1, _, heqv_l1, _⟩ := hBrV1.2.2.2.2.2.2.2.1 i1 hi1
      have hhd0_lt : (sm0.loops.getD i0 []).headD 0 < nNodes := (hmem0 _ (h_headD_mem _ hne0)).1
      have hhd1_lt : (sm1.loops.getD i1 []).headD 0 < nNodes := (hmem1 _ (h_headD_mem _ hne1)).1
      have hhd0_rep : Relation.EqvGen R_sm0 ((sm0.loops.getD i0 []).headD 0) nd_rep :=
        (heqv_l0 nd_rep hrep_lt).mp hrep_in_i0
      have hhd1_rep : Relation.EqvGen R_sm1 ((sm1.loops.getD i1 []).headD 0) nd_rep :=
        (heqv_l1 nd_rep hrep_lt).mp hrep_in_i1
      have h_loop_eq : sm0.loops.getD i0 [] = sm1.loops.getD i1 [] := by
        apply h_strict_sorted_eq _ _ hpw0 hpw1
        intro nd
        constructor
        · intro hnd_in
          have hnd_lt := (hmem0 nd hnd_in).1
          have he0 := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hhd0_rep) ((heqv_l0 nd hnd_lt).mp hnd_in)
          have hrt_nd := (h_rt_iff_Rsm nd hnd_lt).1.mpr he0
          have he1 := (h_rt_iff_Rsm nd hnd_lt).2.mp hrt_nd
          exact (heqv_l1 nd hnd_lt).mpr (Relation.EqvGen.trans _ _ _ hhd1_rep he1)
        · intro hnd_in
          have hnd_lt := (hmem1 nd hnd_in).1
          have he1 := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hhd1_rep) ((heqv_l1 nd hnd_lt).mp hnd_in)
          have hrt_nd := (h_rt_iff_Rsm nd hnd_lt).2.mpr he1
          have he0 := (h_rt_iff_Rsm nd hnd_lt).1.mp hrt_nd
          exact (heqv_l0 nd hnd_lt).mpr (Relation.EqvGen.trans _ _ _ hhd0_rep he0)

      have hcaps_eq : capsOf rt = [i0] := by
        have hnd_caps : (capsOf rt).Nodup := List.nodup_range.filter _
        apply h_strict_sorted_eq _ _ ((List.pairwise_lt_range).filter _) (List.pairwise_singleton _ _)
        intro i
        rw [List.mem_singleton]
        constructor
        · intro hi_in
          have hi_lt : i < nL0 := List.mem_range.mp (List.mem_filter.mp hi_in).1
          have hrt_i := (h_cap_mem_iff rt hrt i hi_lt).mp hi_in
          obtain ⟨hnei, _, hmemi, _, _, _⟩ := hBrV0.2.2.2.2.2.2.2.1 i hi_lt
          have hhdi_lt := (hmemi _ (h_headD_mem _ hnei)).1
          have he0 := Relation.EqvGen.trans _ nd_rep _ hhd0_rep ((h_rt_iff_Rsm _ hhdi_lt).1.mp hrt_i)
          have h_same : sameCircleFlat crs' v0'
              (ι ((sm0.loops.getD i0 []).headD 0)) (ι ((sm0.loops.getD i []).headD 0)) = true :=
            (h_same_iff _ _ _ _).mpr ((hBrV0.2.2.2.2.2.1 _ hhd0_lt _ hhdi_lt).mpr he0)
          by_contra hne_idx
          rw [hBrV0.2.2.2.2.2.2.2.2.1 i0 hi0 i hi_lt (Ne.symm hne_idx)] at h_same
          cases h_same
        · intro hi_eq
          rw [hi_eq]
          apply (h_cap_mem_iff rt hrt i0 hi0).mpr
          exact (h_rt_iff_Rsm _ hhd0_lt).1.mpr (Relation.EqvGen.symm _ _ hhd0_rep)

      have hcups_eq : cupsOf rt = [i1] := by
        apply h_strict_sorted_eq _ _ ((List.pairwise_lt_range).filter _) (List.pairwise_singleton _ _)
        intro j
        rw [List.mem_singleton]
        constructor
        · intro hj_in
          have hj_lt : j < nL1 := List.mem_range.mp (List.mem_filter.mp hj_in).1
          have hrt_j := (h_cup_mem_iff rt hrt j hj_lt).mp hj_in
          obtain ⟨hnej, _, hmemj, _, _, _⟩ := hBrV1.2.2.2.2.2.2.2.1 j hj_lt
          have hhdj_lt := (hmemj _ (h_headD_mem _ hnej)).1
          have he1 := Relation.EqvGen.trans _ nd_rep _ hhd1_rep ((h_rt_iff_Rsm _ hhdj_lt).2.mp hrt_j)
          have h_same : sameCircleFlat crs' v1'
              (ι ((sm1.loops.getD i1 []).headD 0)) (ι ((sm1.loops.getD j []).headD 0)) = true :=
            (h_same_iff _ _ _ _).mpr ((hBrV1.2.2.2.2.2.1 _ hhd1_lt _ hhdj_lt).mpr he1)
          by_contra hne_idx
          rw [hBrV1.2.2.2.2.2.2.2.2.1 i1 hi1 j hj_lt (Ne.symm hne_idx)] at h_same
          cases h_same
        · intro hj_eq
          rw [hj_eq]
          apply (h_cup_mem_iff rt hrt i1 hi1).mpr
          exact (h_rt_iff_Rsm _ hhd1_lt).2.mpr (Relation.EqvGen.symm _ _ hhd1_rep)

      refine ⟨Or.inl ⟨i0, hi0, i1, hi1, hcaps_eq, hcups_eq, hout_nil, h_loop_eq⟩, ?_⟩
      rw [h_vCnt_split rt, hcaps_eq, hcups_eq, hout_nil,
          List.length_singleton, List.length_singleton, List.length_nil]
      omega
    · 
      have hcaps_nil : capsOf rt = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i hi_in
        have hi_lt : i < nL0 := List.mem_range.mp (List.mem_filter.mp hi_in).1
        have hrt_i := (h_cap_mem_iff rt hrt i hi_lt).mp hi_in
        obtain ⟨hnei, _, hmemi, _, _, hhdi_cl⟩ := hBrV0.2.2.2.2.2.2.2.1 i hi_lt
        have hhdi_lt := (hmemi _ (h_headD_mem _ hnei)).1
        have he0 := (h_rt_iff_Rsm _ hhdi_lt).1.mp hrt_i
        have hin := (hBrV0.2.2.2.2.2.1 nd_rep hrep_lt _ hhdi_lt).mpr he0
        have hrep_m' : ι nd_rep < 4 * crs'.length := by rw [hm_succ]; exact (hBridge.2.2.1 nd_rep hrep_lt).1
        rw [h_open_congr crs' v0' v0' _ (ι nd_rep)
          (h_orb_eq_new v0' hv0'_len (ι nd_rep) _ hrep_m' hin), hop0] at hhdi_cl
        cases hhdi_cl
      have hop1 : cpucIsOpenOrbit crs' v1' (ι nd_rep) = true := by
        obtain ⟨lbl, hlbl, heqv0⟩ := (hBrV0.2.2.2.2.2.2.2.2.2.1 nd_rep hrep_lt).2.mp hop0
        have hnd_lt := (hBridge.2.2.2.2.2.2.2.2.2.2.2.2.1 lbl hlbl).2.1
        have hrt_lbl := (h_rt_iff_Rsm _ hnd_lt).1.mpr heqv0
        have heqv1 := (h_rt_iff_Rsm _ hnd_lt).2.mp hrt_lbl
        exact (hBrV1.2.2.2.2.2.2.2.2.2.1 nd_rep hrep_lt).2.mpr ⟨lbl, hlbl, heqv1⟩
      have hcups_nil : cupsOf rt = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j hj_in
        have hj_lt : j < nL1 := List.mem_range.mp (List.mem_filter.mp hj_in).1
        have hrt_j := (h_cup_mem_iff rt hrt j hj_lt).mp hj_in
        obtain ⟨hnej, _, hmemj, _, _, hhdj_cl⟩ := hBrV1.2.2.2.2.2.2.2.1 j hj_lt
        have hhdj_lt := (hmemj _ (h_headD_mem _ hnej)).1
        have he1 := (h_rt_iff_Rsm _ hhdj_lt).2.mp hrt_j
        have hin := (hBrV1.2.2.2.2.2.1 nd_rep hrep_lt _ hhdj_lt).mpr he1
        have hrep_m' : ι nd_rep < 4 * crs'.length := by rw [hm_succ]; exact (hBridge.2.2.1 nd_rep hrep_lt).1
        rw [h_open_congr crs' v1' v1' _ (ι nd_rep)
          (h_orb_eq_new v1' hv1'_len (ι nd_rep) _ hrep_m' hin), hop1] at hhdj_cl
        cases hhdj_cl

      
      have hrep_m' : ι nd_rep < 4 * crs'.length := by rw [hm_succ]; exact (hBridge.2.2.1 nd_rep hrep_lt).1
      let lbl1 := cpucOrbitBdryArc crs' v0' (ι nd_rep)
      obtain ⟨hlbl1_B, hpl1_in⟩ := hOrbNewV0.2.2.2.2.2.2.2.2.2 (ι nd_rep) hrep_m' hop0
      let lbl2 := khPartner sm0.mNew lbl1
      let lbl2_v1 := khPartner sm1.mNew lbl1
      obtain ⟨hlbl2_B, hlbl2_ne, hlbl2_inv, _⟩ := hMG_new.2.2.2.2.1 sm0.mNew hsm0_mNew_bip |>.2.2.2.2 lbl1 hlbl1_B
      obtain ⟨hlbl2_v1_B, hlbl2_v1_ne, _, _⟩ := hMG_new.2.2.2.2.1 sm1.mNew hsm1_mNew_bip |>.2.2.2.2 lbl1 hlbl1_B

      have h_arc_inj' : ∀ x ∈ bNew, ∀ y ∈ bNew,
          cpucSubPortOfArc crs' x = cpucSubPortOfArc crs' y → x = y := by
        intro x hx y hy heq
        have h1 := (hOrbNew.2.2.2.2.1 x hx).2.1
        have h2 := (hOrbNew.2.2.2.2.1 y hy).2.1
        rw [heq] at h1; exact h1.symm.trans h2

      have h_lbl_iff0 : ∀ lbl ∈ bNew,
          vRoot.getD (nodeDisk (ndOfLbl lbl)) 0 = rt ↔ (lbl = lbl1 ∨ lbl = lbl2) := by
        intro lbl hlbl
        have h_br_lbl := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.1 lbl hlbl
        have h_br_lbl1 := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.1 lbl1 hlbl1_B
        have hnd_eq : ndOfLbl lbl = ((khSmoothCrossing bPrev [] c false).openPairs.find? (fun p => Nat.beq p.1 lbl) |>.map Prod.snd).getD 0 := by
          dsimp [ndOfLbl]; rw [hsm0_openPairs]
        rw [hnd_eq]
        rw [(h_rt_iff_Rsm _ h_br_lbl.2.1).1, ← hBrV0.2.2.2.2.2.1 nd_rep hrep_lt _ h_br_lbl.2.1,
            h_br_lbl.2.2.2.1, ← h_orb_eq_new v0' hv0'_len (ι nd_rep) _ hrep_m' hpl1_in]
        have h_bdry := hOrbNewV0.2.2.2.2.2.2.2.2.1 lbl1 hlbl1_B
        rw [← hmNew0] at h_bdry
        constructor
        · intro hin
          have hfix : sigmaArcFlat crs' (cpucSubPortOfArc crs' lbl) = cpucSubPortOfArc crs' lbl := by
            rw [← h_br_lbl.2.2.2.1]; exact h_br_lbl.2.2.2.2
          rcases (h_bdry.2.2.2.2 _ hin).mp hfix with h1 | h2
          · exact Or.inl (h_arc_inj' lbl hlbl lbl1 hlbl1_B h1)
          · exact Or.inr (h_arc_inj' lbl hlbl lbl2 hlbl2_B h2)
        · rintro (h | h) <;> rw [h]
          · exact (hOrbNewV0.1 _ (hOrbNew.2.2.2.2.1 lbl1 hlbl1_B).1).2.2.2.2.1
          · exact h_bdry.2.2.2.1

      have hlbl1_rt : vRoot.getD (nodeDisk (ndOfLbl lbl1)) 0 = rt :=
        (h_lbl_iff0 lbl1 hlbl1_B).mpr (Or.inl rfl)

      have h_lbl2_eq : lbl2_v1 = lbl2 := by
        have h_br_lbl1 := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.1 lbl1 hlbl1_B
        have h_br_lbl2v1 := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.1 lbl2_v1 hlbl2_v1_B
        have hnd1_eq : ndOfLbl lbl1 = ((khSmoothCrossing bPrev [] c false).openPairs.find? (fun p => Nat.beq p.1 lbl1) |>.map Prod.snd).getD 0 := by
          dsimp [ndOfLbl]; rw [hsm0_openPairs]
        have hnd2_eq : ndOfLbl lbl2_v1 = ((khSmoothCrossing bPrev [] c false).openPairs.find? (fun p => Nat.beq p.1 lbl2_v1) |>.map Prod.snd).getD 0 := by
          dsimp [ndOfLbl]; rw [hsm0_openPairs]
        have hnd1_lt : ndOfLbl lbl1 < nNodes := by rw [hnd1_eq]; exact h_br_lbl1.2.1
        have hnd2_lt : ndOfLbl lbl2_v1 < nNodes := by rw [hnd2_eq]; exact h_br_lbl2v1.2.1
        have heqv1_1 : Relation.EqvGen R_sm1 nd_rep (ndOfLbl lbl1) :=
          (h_rt_iff_Rsm _ hnd1_lt).2.mp hlbl1_rt
        have h_bdry1 := hOrbNewV1.2.2.2.2.2.2.2.2.1 lbl1 hlbl1_B
        rw [← hmNew1] at h_bdry1
        have h_in1 : ι (ndOfLbl lbl2_v1) ∈ circleOfFlat crs' v1' (ι (ndOfLbl lbl1)) := by
          rw [hnd1_eq, hnd2_eq]
          dsimp only [ι, bPrev]
          rw [h_br_lbl1.2.2.2.1, h_br_lbl2v1.2.2.2.1]
          exact h_bdry1.2.2.2.1
        have heqv1_12 : Relation.EqvGen R_sm1 (ndOfLbl lbl1) (ndOfLbl lbl2_v1) :=
          (hBrV1.2.2.2.2.2.1 _ hnd1_lt _ hnd2_lt).mp h_in1
        have hrt_2v1 : vRoot.getD (nodeDisk (ndOfLbl lbl2_v1)) 0 = rt :=
          (h_rt_iff_Rsm _ hnd2_lt).2.mpr (Relation.EqvGen.trans _ _ _ heqv1_1 heqv1_12)
        rcases (h_lbl_iff0 lbl2_v1 hlbl2_v1_B).mp hrt_2v1 with heq1 | heq2
        · exact absurd heq1 hlbl2_v1_ne
        · exact heq2

      have h_uopen2 : (bNew.filter (fun lbl => Nat.beq (vRoot.getD (nodeDisk (ndOfLbl lbl)) 0) rt)).length = 2 := by
        have h_two_gen : ∀ (a b : ℕ), a ∈ bNew → b ∈ bNew → b ≠ a →
            (∀ lbl ∈ bNew, vRoot.getD (nodeDisk (ndOfLbl lbl)) 0 = rt ↔ (lbl = a ∨ lbl = b)) →
            (bNew.filter (fun lbl => Nat.beq (vRoot.getD (nodeDisk (ndOfLbl lbl)) 0) rt)).length = 2 := by
          intro a b ha_B hb_B hne h_ab_iff
          exact h_nodup_filter_len bNew [a, b] _ hbNew_nd
            (List.nodup_cons.mpr ⟨fun h => hne (List.mem_singleton.mp h).symm, List.nodup_singleton _⟩)
            (fun lbl => by
              rw [Nat.beq_eq, List.mem_cons, List.mem_singleton]
              constructor
              · exact fun ⟨hlB, hrt_l⟩ => (h_ab_iff lbl hlB).mp hrt_l
              · rintro (h | h) <;> rw [h]
                · exact ⟨ha_B, (h_ab_iff a ha_B).mpr (Or.inl rfl)⟩
                · exact ⟨hb_B, (h_ab_iff b hb_B).mpr (Or.inr rfl)⟩)
        exact h_two_gen lbl1 lbl2 hlbl1_B hlbl2_B hlbl2_ne h_lbl_iff0

      let idx_c := khCycleIdxOfPt cOut lbl1
      have hidx_c_lt : idx_c < nOut := (hcOut_spec.2.2.2.1 lbl1 hlbl1_B).1
      have h_pair_cOut : ∀ x y : ℕ,
          Relation.EqvGen (fun u v => khPartner sm0.mNew u = v ∨ khPartner sm1.mNew u = v) x y →
          ((x = lbl1 ∨ x = lbl2) ↔ (y = lbl1 ∨ y = lbl2)) := by
        have h_step : ∀ u v : ℕ,
            (khPartner sm0.mNew u = v ∨ khPartner sm1.mNew u = v) →
            (u = lbl1 ∨ u = lbl2) → (v = lbl1 ∨ v = lbl2) := by
          intro u v huv hu
          rcases hu with hu_eq | hu_eq <;> rw [hu_eq] at huv
          · rcases huv with h0 | h1
            · exact Or.inr h0.symm
            · exact Or.inr (h1.symm.trans h_lbl2_eq)
          · rcases huv with h0 | h1
            · exact Or.inl (h0.symm.trans hlbl2_inv)
            · have hinv1 : khPartner sm1.mNew lbl2 = lbl1 := by
                rw [← h_lbl2_eq]
                exact h_partner_invol bNew col' sm1.mNew hBipNew hsm1_mNew_bip lbl1
              exact Or.inl (h1.symm.trans hinv1)
        intro x y hxy
        induction hxy with
        | rel u v huv =>
            refine ⟨h_step u v huv, ?_⟩
            have hsym : khPartner sm0.mNew v = u ∨ khPartner sm1.mNew v = u := by
              rcases huv with h0 | h1
              · left; rw [← h0]; exact h_partner_invol bNew col' sm0.mNew hBipNew hsm0_mNew_bip u
              · right; rw [← h1]; exact h_partner_invol bNew col' sm1.mNew hBipNew hsm1_mNew_bip u
            exact h_step v u hsym
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

      have hout_eq : outsOf rt = [idx_c] := by
        apply h_strict_sorted_eq _ _ ((List.pairwise_lt_range).filter _) (List.pairwise_singleton _ _)
        intro idx
        rw [List.mem_singleton]
        constructor
        · intro hidx_in
          have hidx_lt : idx < nOut := by
            have h := List.mem_range.mp (List.mem_filter.mp hidx_in).1
            rw [houtLen] at h; exact h
          have hrt_hd := (h_out_mem_iff rt idx hidx_lt).mp hidx_in
          let hd_lbl := (cOut.getD idx []).headD 0
          have hhd_in := h_headD_mem _ (hcOut_spec.2.2.1 idx hidx_lt).1
          have hhd_B := ((hcOut_spec.2.2.1 idx hidx_lt).2.2 _ hhd_in).1
          have hidx_hd : idx = khCycleIdxOfPt cOut hd_lbl :=
            (hcOut_spec.2.2.2.1 hd_lbl hhd_B).2.2 idx hidx_lt |>.mp hhd_in
          rw [hidx_hd]
          rcases (h_lbl_iff0 hd_lbl hhd_B).mp hrt_hd with h_eq | h_eq
          · rw [h_eq]
          · rw [h_eq]
            exact (hcOut_spec.2.2.2.2 lbl2 hlbl2_B lbl1 hlbl1_B).mpr
              (Relation.EqvGen.rel _ _ (Or.inl hlbl2_inv))
        · intro h_idx_eq
          rw [h_idx_eq]
          apply (h_out_mem_iff rt idx_c hidx_c_lt).mpr
          let hd_lbl := (cOut.getD idx_c []).headD 0
          have hhd_in := h_headD_mem _ (hcOut_spec.2.2.1 idx_c hidx_c_lt).1
          have hhd_B := ((hcOut_spec.2.2.1 idx_c hidx_c_lt).2.2 _ hhd_in).1
          have hidx_hd : idx_c = khCycleIdxOfPt cOut hd_lbl :=
            (hcOut_spec.2.2.2.1 hd_lbl hhd_B).2.2 idx_c hidx_c_lt |>.mp hhd_in
          have heqv := (hcOut_spec.2.2.2.2 lbl1 hlbl1_B hd_lbl hhd_B).mp hidx_hd
          exact (h_lbl_iff0 hd_lbl hhd_B).mpr ((h_pair_cOut lbl1 hd_lbl heqv).mp (Or.inl rfl))

      refine ⟨Or.inr ⟨idx_c, hidx_c_lt, hcaps_nil, hcups_nil, hout_eq⟩, ?_⟩
      rw [h_vCnt_split rt, hcaps_nil, hcups_nil, hout_eq, List.length_singleton, List.length_nil]
      rw [h_uopen2] at h_glue_rt
      omega

  
  have h_port_loop_law : ∀ (w g_prev : List Bool) (bits : ℕ),
      IsCpucSubLabeling crs w g_prev →
      let sm := khSmoothCrossing bPrev (cpucSubMatching crs w) c res
      bits < (1 <<< sm.loops.length) →
      let w' := w ++ [res]
      let g' := cpucUstExtLabel crs c w g_prev res bits
      ∀ q < 4 * m, ∀ want : Bool,
        let Lq := (List.range sm.loops.length).filter (fun i =>
          sameCircleFlat crs' w' q (ι ((sm.loops.getD i []).headD 0)))
        (cpucIsOpenOrbit crs w q = false → Lq = []) ∧
        (cpucIsOpenOrbit crs w q = true →
          2 * Lq.length + (if cpucIsOpenOrbit crs' w' q then 2 else 0) = 2) ∧
        (if !cpucIsOpenOrbit crs w q && Bool.beq (g_prev.getD q false) want then 1 else 0) +
          (Lq.filter (fun i => Bool.beq (khTestBit bits i) want)).length =
        (if !cpucIsOpenOrbit crs' w' q && Bool.beq (g'.getD q false) want then 1 else 0) := by
    intro w g_prev bits hLbl_w sm hbits w' g' q hqm want Lq
    have hw_len : w.length = m := hLbl_w.1
    have hw'_len : w'.length = crs'.length := by simp [w', crs', hw_len, m]
    have hqm' : q < 4 * crs'.length := by rw [hm_succ]; omega
    have hqm1 : q < 4 * (m + 1) := by omega
    have hBrW := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w res hw_len
    obtain ⟨_, _, _, _, _, _, hExtAw, hExtLw⟩ := hExt.1 w g_prev res bits hLbl_w hbits
    cases hop : cpucIsOpenOrbit crs w q
    · 
      obtain ⟨hq_eq', hq_cl'⟩ := hBrW.2.2.2.1 q hqm hop
      have hLq_nil : Lq = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i hi_in
        have hi_lt : i < sm.loops.length := List.mem_range.mp (List.mem_filter.mp hi_in).1
        have hsame : sameCircleFlat crs' w' q (ι ((sm.loops.getD i []).headD 0)) = true :=
          (List.mem_filter.mp hi_in).2
        obtain ⟨hne, _, hmem, _, _, _⟩ := hBrW.2.2.2.2.2.2.2.1 i hi_lt
        have hhd_lt := (hmem _ (h_headD_mem _ hne)).1
        have hin0 := (hq_eq' _).mp ((h_same_iff _ _ _ _).mp hsame)
        have hlt4m := (((hOrbPrev.2.2.2.2.2.2.2 w hw_len).1 q hqm).2.2.2.2.2.1 _ hin0).1
        have hι_lt := (hBridge.2.2.1 _ hhd_lt).1
        have hfix := ((hBridge.2.2.2.2.1 (ι ((sm.loops.getD i []).headD 0)) hι_lt).mp ⟨_, hhd_lt, rfl⟩).resolve_left
          (not_le_of_gt hlt4m)
        exact (h_open_false_iff crs w q).mp hop _ hin0 hfix
      have hg_eq : g'.getD q false = g_prev.getD q false := hExtAw q hqm hop
      refine ⟨fun _ => hLq_nil, fun h => Bool.noConfusion h, ?_⟩
      rw [hLq_nil, hq_cl', hg_eq]; simp
    · 
      cases hop' : cpucIsOpenOrbit crs' w' q
      · 
        obtain ⟨nd0, hnd0, hq_in_nd0⟩ := h_port_meets_node w res hw_len q hqm1 (Or.inr hop)
        have hι_nd0_lt : ι nd0 < 4 * crs'.length := by rw [hm_succ]; exact (hBridge.2.2.1 nd0 hnd0).1
        have hnd0_cl : cpucIsOpenOrbit crs' w' (ι nd0) = false := by
          rw [← h_open_congr crs' w' w' q (ι nd0)
            (h_orb_eq_new w' hw'_len (ι nd0) q hι_nd0_lt hq_in_nd0), hop']
        obtain ⟨i0, hi0, hnd0_loop⟩ := (hBrW.2.2.2.2.2.2.2.2.2.1 nd0 hnd0).1.mp hnd0_cl
        obtain ⟨hne0, _, hmem0, _, heqv0, _⟩ := hBrW.2.2.2.2.2.2.2.1 i0 hi0
        have hhd0_lt := (hmem0 _ (h_headD_mem _ hne0)).1
        have hnd0_in_hd0 : ι nd0 ∈ circleOfFlat crs' w' (ι ((sm.loops.getD i0 []).headD 0)) :=
          (hBrW.2.2.2.2.2.1 _ hhd0_lt nd0 hnd0).mpr ((heqv0 nd0 hnd0).mp hnd0_loop)
        have hι_hd0_lt : ι ((sm.loops.getD i0 []).headD 0) < 4 * crs'.length := by
          rw [hm_succ]; exact (hBridge.2.2.1 _ hhd0_lt).1
        have hq_in_hd0 : q ∈ circleOfFlat crs' w' (ι ((sm.loops.getD i0 []).headD 0)) :=
          (h_orb_eq_new w' hw'_len _ (ι nd0) hι_hd0_lt hnd0_in_hd0 q).mp hq_in_nd0
        have hhd0_in_q : ι ((sm.loops.getD i0 []).headD 0) ∈ circleOfFlat crs' w' q :=
          (h_orb_symm_new w' hw'_len q _ hqm' hι_hd0_lt).mpr hq_in_hd0
        have hLq_eq : Lq = [i0] := by
          apply h_strict_sorted_eq _ _ ((List.pairwise_lt_range).filter _) (List.pairwise_singleton _ _)
          intro i
          rw [List.mem_singleton]
          constructor
          · intro hi_in
            have hi_lt : i < sm.loops.length := List.mem_range.mp (List.mem_filter.mp hi_in).1
            have hsame : sameCircleFlat crs' w' q (ι ((sm.loops.getD i []).headD 0)) = true :=
              (List.mem_filter.mp hi_in).2
            obtain ⟨hnei, _, hmemi, _, _, _⟩ := hBrW.2.2.2.2.2.2.2.1 i hi_lt
            have hhdi_lt := (hmemi _ (h_headD_mem _ hnei)).1
            have hhdi_in_hd0 : ι ((sm.loops.getD i []).headD 0) ∈
                circleOfFlat crs' w' (ι ((sm.loops.getD i0 []).headD 0)) :=
              (h_orb_eq_new w' hw'_len _ q hι_hd0_lt hq_in_hd0 _).mp ((h_same_iff _ _ _ _).mp hsame)
            have hsame_i0_i : sameCircleFlat crs' w'
                (ι ((sm.loops.getD i0 []).headD 0)) (ι ((sm.loops.getD i []).headD 0)) = true :=
              (h_same_iff _ _ _ _).mpr hhdi_in_hd0
            by_contra hne_idx
            rw [hBrW.2.2.2.2.2.2.2.2.1 i0 hi0 i hi_lt (Ne.symm hne_idx)] at hsame_i0_i
            cases hsame_i0_i
          · rintro rfl
            exact List.mem_filter.mpr ⟨List.mem_range.mpr hi0, (h_same_iff _ _ _ _).mpr hhd0_in_q⟩
        have hg_eq : g'.getD q false = khTestBit bits i0 := hExtLw i0 hi0 q hq_in_hd0
        refine ⟨fun h => Bool.noConfusion h, fun _ => by rw [hLq_eq]; simp, ?_⟩
        rw [hLq_eq, hg_eq, List.filter_cons, List.filter_nil]
        cases Bool.beq (khTestBit bits i0) want <;> rfl
      · 
        have hLq_nil : Lq = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro i hi_in
          have hi_lt : i < sm.loops.length := List.mem_range.mp (List.mem_filter.mp hi_in).1
          have hsame : sameCircleFlat crs' w' q (ι ((sm.loops.getD i []).headD 0)) = true :=
            (List.mem_filter.mp hi_in).2
          obtain ⟨_, _, _, _, _, hhd_cl⟩ := hBrW.2.2.2.2.2.2.2.1 i hi_lt
          rw [← h_open_congr crs' w' w' q _
            (fun x => (h_orb_eq_new w' hw'_len q _ hqm' ((h_same_iff _ _ _ _).mp hsame) x).symm), hop'] at hhd_cl
          cases hhd_cl
        refine ⟨fun h => Bool.noConfusion h, fun _ => by rw [hLq_nil]; simp, ?_⟩
        rw [hLq_nil]; simp

  
  let L0_p0 := (List.range nL0).filter (fun i => sameCircleFlat crs' v0' p0 (ι ((sm0.loops.getD i []).headD 0)))
  let L0_p2 := (List.range nL0).filter (fun i => sameCircleFlat crs' v0' p2 (ι ((sm0.loops.getD i []).headD 0)))
  let L1_p0 := (List.range nL1).filter (fun j => sameCircleFlat crs' v1' p0 (ι ((sm1.loops.getD j []).headD 0)))
  let L1_p1 := (List.range nL1).filter (fun j => sameCircleFlat crs' v1' p1 (ι ((sm1.loops.getD j []).headD 0)))

  have h_caps_act_mem : ∀ i, i ∈ capsOf r_act ↔ (i ∈ L0_p0 ∨ i ∈ L0_p2) := by
    intro i
    by_cases hi : i < nL0
    · rw [h_cap_mem_iff r_act hr_act_mem i hi]
      obtain ⟨hne, _, hmem, _, _, _⟩ := hBrV0.2.2.2.2.2.2.2.1 i hi
      have hhd_lt : (sm0.loops.getD i []).headD 0 < nNodes := (hmem _ (h_headD_mem _ hne)).1
      rw [h_act_node_iff _ hhd_lt]
      dsimp only [ActPort0, L0_p0, L0_p2]
      rw [List.mem_filter, List.mem_filter, List.mem_range, ← h_same_iff, ← h_same_iff]
      exact ⟨fun h => h.elim (fun h0 => Or.inl ⟨hi, h0⟩) (fun h2 => Or.inr ⟨hi, h2⟩),
             fun h => h.elim (fun h0 => Or.inl h0.2) (fun h2 => Or.inr h2.2)⟩
    · exact ⟨fun h => absurd (List.mem_range.mp (List.mem_filter.mp h).1) hi,
             fun h => h.elim (fun h0 => absurd (List.mem_range.mp (List.mem_filter.mp h0).1) hi)
                             (fun h2 => absurd (List.mem_range.mp (List.mem_filter.mp h2).1) hi)⟩

  have h_cups_act_mem : ∀ j, j ∈ cupsOf r_act ↔ (j ∈ L1_p0 ∨ j ∈ L1_p1) := by
    intro j
    by_cases hj : j < nL1
    · rw [h_cup_mem_iff r_act hr_act_mem j hj]
      obtain ⟨hne, _, hmem, _, _, _⟩ := hBrV1.2.2.2.2.2.2.2.1 j hj
      have hhd_lt : (sm1.loops.getD j []).headD 0 < nNodes := (hmem _ (h_headD_mem _ hne)).1
      have hι_lt : ι ((sm1.loops.getD j []).headD 0) < 4 * crs'.length := by
        rw [hm_succ]; exact (hBridge.2.2.1 _ hhd_lt).1
      rw [h_act_node_iff _ hhd_lt, h_act_port_v1 _ hι_lt]
      dsimp only [L1_p0, L1_p1]
      rw [List.mem_filter, List.mem_filter, List.mem_range, ← h_same_iff, ← h_same_iff]
      exact ⟨fun h => h.elim (fun h0 => Or.inl ⟨hj, h0⟩) (fun h1 => Or.inr ⟨hj, h1⟩),
             fun h => h.elim (fun h0 => Or.inl h0.2) (fun h1 => Or.inr h1.2)⟩
    · exact ⟨fun h => absurd (List.mem_range.mp (List.mem_filter.mp h).1) hj,
             fun h => h.elim (fun h0 => absurd (List.mem_range.mp (List.mem_filter.mp h0).1) hj)
                             (fun h1 => absurd (List.mem_range.mp (List.mem_filter.mp h1).1) hj)⟩

  
  have h_sorted_union_filter : ∀ (A B U : List ℕ) (P : ℕ → Bool),
      List.Pairwise (· < ·) A → List.Pairwise (· < ·) B → List.Pairwise (· < ·) U →
      (∀ x, x ∈ U ↔ (x ∈ A ∨ x ∈ B)) →
      (∀ x ∈ A, x ∉ B) →
      U.length = A.length + B.length ∧
      (U.filter P).length = (A.filter P).length + (B.filter P).length := by
    intro A B U P hA hB hU hmem hdisj
    have hAB_nd : (A ++ B).Nodup := List.nodup_append.mpr
      ⟨hA.nodup, hB.nodup, fun x hxA y hyB hxy => hdisj x hxA (hxy ▸ hyB)⟩
    have hlen1 := h_nodup_filter_len U (A ++ B) (fun _ => true) hU.nodup hAB_nd
      (fun x => by simp [hmem x])
    have hlen2 := h_nodup_filter_len U ((A ++ B).filter P) P hU.nodup (hAB_nd.filter P)
      (fun x => by rw [List.mem_filter, List.mem_append, hmem x])
    simp only [List.filter_true, List.length_append, List.filter_append] at hlen1 hlen2
    exact ⟨hlen1, hlen2⟩

  
  let eNew_in := ((capsOf r_act).filter (fun i => !khTestBit b0 i)).length
  let eNew_out := ((cupsOf r_act).filter (fun j => khTestBit b1 j)).length
  let eNew := eNew_in + eNew_out
  have h_ite_t : ∀ {α : Type} (a b : α), (if true = true then a else b) = a := fun _ _ => rfl
  have h_ite_f : ∀ {α : Type} (a b : α), (if false = true then a else b) = b := fun _ _ => rfl

  have h_in_laws :
      ((if !cpucIsOpenOrbit crs v0 p0 && !f0_prev.getD p0 false then 1 else 0) +
       (if !sameCircleFlat crs v0 p0 p2 && !cpucIsOpenOrbit crs v0 p2 && !f0_prev.getD p2 false then 1 else 0)) +
        eNew_in =
      ((if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0) +
       (if !sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0)) ∧
      (sameCircleFlat crs' v0' p0 p2 = true →
        2 * (capsOf r_act).length + (if cpucIsOpenOrbit crs' v0' p0 then 2 else 0) = 2) ∧
      (sameCircleFlat crs' v0' p0 p2 = false →
        2 * (capsOf r_act).length +
          ((if cpucIsOpenOrbit crs v0 p0 then (if cpucIsOpenOrbit crs' v0' p0 then 2 else 0) else 0) +
           (if cpucIsOpenOrbit crs v0 p2 then (if cpucIsOpenOrbit crs' v0' p2 then 2 else 0) else 0)) =
        (if cpucIsOpenOrbit crs v0 p0 then 2 else 0) + (if cpucIsOpenOrbit crs v0 p2 then 2 else 0)) := by
    have h_beq_f : ∀ b : Bool, Bool.beq b false = !b := by intro b; cases b <;> rfl
    have h_beq_f_fn : (fun i => Bool.beq (khTestBit b0 i) false) = (fun i => !khTestBit b0 i) :=
      funext fun _ => h_beq_f _
    have h_law_p0_raw := h_port_loop_law v0 f0_prev b0 hLbl0 hb0 p0 hp0_m false
    have h_law_p2_raw := h_port_loop_law v0 f0_prev b0 hLbl0 hb0 p2 hp2_m false
    have h0_cl : cpucIsOpenOrbit crs v0 p0 = false → L0_p0 = [] := h_law_p0_raw.1
    have h0_cnt_fn : cpucIsOpenOrbit crs v0 p0 = true →
        2 * L0_p0.length + (if cpucIsOpenOrbit crs' v0' p0 then 2 else 0) = 2 := h_law_p0_raw.2.1
    have h0_dot : (if !cpucIsOpenOrbit crs v0 p0 && !f0_prev.getD p0 false then 1 else 0) +
        (L0_p0.filter (fun i => !khTestBit b0 i)).length =
        (if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0) := by
      have h := h_law_p0_raw.2.2; rw [h_beq_f, h_beq_f, h_beq_f_fn] at h; exact h
    have h2_cl : cpucIsOpenOrbit crs v0 p2 = false → L0_p2 = [] := h_law_p2_raw.1
    have h2_cnt_fn : cpucIsOpenOrbit crs v0 p2 = true →
        2 * L0_p2.length + (if cpucIsOpenOrbit crs' v0' p2 then 2 else 0) = 2 := h_law_p2_raw.2.1
    have h2_dot : (if !cpucIsOpenOrbit crs v0 p2 && !f0_prev.getD p2 false then 1 else 0) +
        (L0_p2.filter (fun i => !khTestBit b0 i)).length =
        (if !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0) := by
      have h := h_law_p2_raw.2.2; rw [h_beq_f, h_beq_f, h_beq_f_fn] at h; exact h
    cases hsc' : sameCircleFlat crs' v0' p0 p2
    · 
      have hsc : sameCircleFlat crs v0 p0 p2 = false := by
        cases h0 : sameCircleFlat crs v0 p0 p2
        · rfl
        · exfalso
          have hp2_in0 : p2 ∈ circleOfFlat crs v0 p0 := (h_same_iff _ _ _ _).mp h0
          have ho0_t : cpucIsOpenOrbit crs v0 p0 = true := by
            rcases hOpen with h | h
            · exact h
            · rw [← h_open_congr crs v0 v0 p2 p0 (h_orb_eq_prev v0 hv0_len p0 p2 hp0_m hp2_in0)]; exact h
          obtain ⟨_, hnd0_lt, _, _, heq_p, heq_n⟩ := (h_open_pj_node p0 (Or.inl rfl)).2 ho0_t
          have hp2_in' : p2 ∈ circleOfFlat crs' v0' p0 :=
            (heq_n p2).mpr (hBrV0.2.2.2.2.1 _ hnd0_lt p2 ((heq_p p2).mp hp2_in0))
          exact (h_same_false_iff _ _ _ _).mp hsc' hp2_in'
      have hdisj_L0 : ∀ i ∈ L0_p0, i ∉ L0_p2 := by
        intro i hi0 hi2
        have hi_lt : i < nL0 := List.mem_range.mp (List.mem_filter.mp hi0).1
        obtain ⟨hne, _, hmem, _, _, _⟩ := hBrV0.2.2.2.2.2.2.2.1 i hi_lt
        have hhd_lt := (hmem _ (h_headD_mem _ hne)).1
        have hι_lt : ι ((sm0.loops.getD i []).headD 0) < 4 * crs'.length := by
          rw [hm_succ]; exact (hBridge.2.2.1 _ hhd_lt).1
        have hin0 := (h_same_iff _ _ _ _).mp (List.mem_filter.mp hi0).2
        have hin2 := (h_same_iff _ _ _ _).mp (List.mem_filter.mp hi2).2
        have hp2_in_p0 := (h_orb_eq_new v0' hv0'_len p0 _ hp0_m' hin0 p2).mp
          ((h_orb_symm_new v0' hv0'_len p2 _ hp2_m' hι_lt).mp hin2)
        exact (h_same_false_iff _ _ _ _).mp hsc' hp2_in_p0
      obtain ⟨hcap_len, he_in_len⟩ := h_sorted_union_filter L0_p0 L0_p2 (capsOf r_act)
        (fun i => !khTestBit b0 i)
        ((List.pairwise_lt_range).filter _) ((List.pairwise_lt_range).filter _)
        ((List.pairwise_lt_range).filter _) h_caps_act_mem hdisj_L0
      refine ⟨?_, fun h => Bool.noConfusion h, ?_⟩
      · dsimp only [eNew_in]
        rw [hsc, he_in_len]
        repeat rw [Bool.not_false]
        repeat rw [Bool.true_and]
        omega
      · intro _
        rw [hcap_len]
        cases ho0 : cpucIsOpenOrbit crs v0 p0 <;> cases ho2 : cpucIsOpenOrbit crs v0 p2
        · exfalso; rcases hOpen with h | h <;> [rw [ho0] at h; rw [ho2] at h] <;> cases h
        · have h0_nil := h0_cl ho0; have h2_cnt := h2_cnt_fn ho2
          rw [h0_nil, List.length_nil]; repeat rw [h_ite_f]; repeat rw [h_ite_t]
          omega
        · have h0_cnt := h0_cnt_fn ho0; have h2_nil := h2_cl ho2
          rw [h2_nil, List.length_nil]; repeat rw [h_ite_t]; repeat rw [h_ite_f]
          omega
        · have h0_cnt := h0_cnt_fn ho0; have h2_cnt := h2_cnt_fn ho2
          repeat rw [h_ite_t]
          omega
    · 
      have hp2_in' : p2 ∈ circleOfFlat crs' v0' p0 := (h_same_iff _ _ _ _).mp hsc'
      have h_orb_p0_p2 := h_orb_eq_new v0' hv0'_len p0 p2 hp0_m' hp2_in'
      have hL0_eq : L0_p2 = L0_p0 := by
        apply List.filter_congr
        intro i _
        apply Bool.eq_iff_iff.mpr
        rw [h_same_iff, h_same_iff]
        exact h_orb_p0_p2 _
      have hcaps_eq_p0 : capsOf r_act = L0_p0 := by
        apply h_strict_sorted_eq _ _ ((List.pairwise_lt_range).filter _) ((List.pairwise_lt_range).filter _)
        intro i
        rw [h_caps_act_mem, hL0_eq, or_self]
      have ho0_t : cpucIsOpenOrbit crs v0 p0 = true := by
        cases ho0 : cpucIsOpenOrbit crs v0 p0
        · exfalso
          obtain ⟨hq_eq', _⟩ := hBrV0.2.2.2.1 p0 hp0_m ho0
          have hp2_in0 := (hq_eq' p2).mp hp2_in'
          have ho2_f : cpucIsOpenOrbit crs v0 p2 = false := by
            rw [h_open_congr crs v0 v0 p2 p0 (h_orb_eq_prev v0 hv0_len p0 p2 hp0_m hp2_in0), ho0]
          rcases hOpen with h | h <;> [rw [ho0] at h; rw [ho2_f] at h] <;> cases h
        · rfl
      have hdIn2_0 : (!sameCircleFlat crs v0 p0 p2 && !cpucIsOpenOrbit crs v0 p2 && !f0_prev.getD p2 false) = false := by
        cases hsc : sameCircleFlat crs v0 p0 p2
        · cases ho2 : cpucIsOpenOrbit crs v0 p2
          · exfalso
            obtain ⟨hp2_eq', _⟩ := hBrV0.2.2.2.1 p2 hp2_m ho2
            have hp0_in2 := (hp2_eq' p0).mp ((h_orb_symm_new v0' hv0'_len p0 p2 hp0_m' hp2_m').mp hp2_in')
            exact (h_same_false_iff _ _ _ _).mp hsc
              ((h_orb_symm_prev v0 hv0_len p2 p0 hp2_m hp0_m).mp hp0_in2)
          · simp
        · simp
      refine ⟨?_, ?_, fun h => Bool.noConfusion h⟩
      · dsimp only [eNew_in]
        rw [hcaps_eq_p0, hdIn2_0, ho0_t]
        rw [ho0_t, Bool.not_true, Bool.false_and, h_ite_f] at h0_dot
        repeat rw [Bool.not_true]
        repeat rw [Bool.false_and]
        repeat rw [h_ite_f]
        omega
      · intro _
        rw [hcaps_eq_p0]
        exact h0_cnt_fn ho0_t

  
  have h_out_laws :
      ((if !cpucIsOpenOrbit crs v1 p0 && f1_prev.getD p0 false then 1 else 0) +
       (if sameCircleFlat crs v0 p0 p2 && !cpucIsOpenOrbit crs v1 p1 && f1_prev.getD p1 false then 1 else 0)) +
        eNew_out =
      ((if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0) +
       (if sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0)) ∧
      (sameCircleFlat crs' v0' p0 p2 = false →
        ((cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2) = true → (cupsOf r_act).length = 0) ∧
        ((cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2) = false →
          2 * (cupsOf r_act).length + (if cpucIsOpenOrbit crs' v1' p0 then 2 else 0) = 2)) ∧
      (sameCircleFlat crs' v0' p0 p2 = true →
        (sameCircleFlat crs v0 p0 p2 = true →
          2 * (cupsOf r_act).length + 0 =
            (if cpucIsOpenOrbit crs' v0' p0 then 0 else 2)) ∧
        (sameCircleFlat crs v0 p0 p2 = false →
          2 * (cupsOf r_act).length +
            ((if cpucIsOpenOrbit crs' v1' p0 then 2 else 0) + (if cpucIsOpenOrbit crs' v1' p1 then 2 else 0)) = 4)) := by
    have h_beq_t : ∀ b : Bool, Bool.beq b true = b := by intro b; cases b <;> rfl
    have h_beq_t_fn : (fun j => Bool.beq (khTestBit b1 j) true) = (fun j => khTestBit b1 j) :=
      funext fun _ => h_beq_t _
    have h_law_p0_raw := h_port_loop_law v1 f1_prev b1 hLbl1 hb1 p0 hp0_m true
    have h_law_p1_raw := h_port_loop_law v1 f1_prev b1 hLbl1 hb1 p1 hp1_m true
    have h0_cl : cpucIsOpenOrbit crs v1 p0 = false → L1_p0 = [] := h_law_p0_raw.1
    have h0_cnt_fn : cpucIsOpenOrbit crs v1 p0 = true →
        2 * L1_p0.length + (if cpucIsOpenOrbit crs' v1' p0 then 2 else 0) = 2 := h_law_p0_raw.2.1
    have h0_dot : (if !cpucIsOpenOrbit crs v1 p0 && f1_prev.getD p0 false then 1 else 0) +
        (L1_p0.filter (fun j => khTestBit b1 j)).length =
        (if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0) := by
      have h := h_law_p0_raw.2.2; rw [h_beq_t, h_beq_t, h_beq_t_fn] at h; exact h
    have h1_cl : cpucIsOpenOrbit crs v1 p1 = false → L1_p1 = [] := h_law_p1_raw.1
    have h1_cnt_fn : cpucIsOpenOrbit crs v1 p1 = true →
        2 * L1_p1.length + (if cpucIsOpenOrbit crs' v1' p1 then 2 else 0) = 2 := h_law_p1_raw.2.1
    have h1_dot : (if !cpucIsOpenOrbit crs v1 p1 && f1_prev.getD p1 false then 1 else 0) +
        (L1_p1.filter (fun j => khTestBit b1 j)).length =
        (if !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0) := by
      have h := h_law_p1_raw.2.2; rw [h_beq_t, h_beq_t, h_beq_t_fn] at h; exact h
    cases hsc' : sameCircleFlat crs' v0' p0 p2
    · 
      have hsc : sameCircleFlat crs v0 p0 p2 = false := by
        cases h0 : sameCircleFlat crs v0 p0 p2
        · rfl
        · exfalso
          have hp2_in0 : p2 ∈ circleOfFlat crs v0 p0 := (h_same_iff _ _ _ _).mp h0
          have ho0_t : cpucIsOpenOrbit crs v0 p0 = true := by
            rcases hOpen with h | h
            · exact h
            · rw [← h_open_congr crs v0 v0 p2 p0 (h_orb_eq_prev v0 hv0_len p0 p2 hp0_m hp2_in0)]; exact h
          obtain ⟨_, hnd0_lt, _, _, heq_p, heq_n⟩ := (h_open_pj_node p0 (Or.inl rfl)).2 ho0_t
          exact (h_same_false_iff _ _ _ _).mp hsc'
            ((heq_n p2).mpr (hBrV0.2.2.2.2.1 _ hnd0_lt p2 ((heq_p p2).mp hp2_in0)))
      have ho0_v1_t : cpucIsOpenOrbit crs v1 p0 = true := by
        rw [hv1_eq]
        cases hand : cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2
        · have hCeq := ((hSgPrev.2.1 hsc).1 hand).2
          rw [h_open_true_iff]
          rcases hOpen with ho0 | ho2
          · obtain ⟨x, hx, hsx⟩ := (h_open_true_iff crs v0 p0).mp ho0
            exact ⟨x, (hCeq x).mpr (Or.inl hx), hsx⟩
          · obtain ⟨x, hx, hsx⟩ := (h_open_true_iff crs v0 p2).mp ho2
            exact ⟨x, (hCeq x).mpr (Or.inr hx), hsx⟩
        · exact ((hSgPrev.2.1 hsc).2 hand).2.1
      cases hand' : cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2
      · 
        have hp1_in_p0 : p1 ∈ circleOfFlat crs' v1' p0 := by
          have hCeq := ((hSgNew.2.1 hsc').1 hand').2
          rw [hv1'_eq]
          have hp2_in_v1' : p2 ∈ circleOfFlat crs' (v0'.set r true) p0 :=
            (hCeq p2).mpr (Or.inr ((hOrbNewV0.1 p2 hp2_m').2.2.2.2.1))
          have hv1'_len_set : (v0'.set r true).length = crs'.length := by rw [← hv1'_eq]; exact hv1'_len
          have hres_p2 : sigmaResFlat (v0'.set r true) p2 = p1 := by
            unfold sigmaResFlat
            have hdiv : (4 * r + 2) / 4 = r := by omega
            have hmod : (4 * r + 2) % 4 = 2 := by omega
            have hget : (v0'.set r true).getD r false = true := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set, if_pos rfl,
                  if_pos (by rw [hv0'_len]; exact hr')]; rfl
            dsimp [p2, p1]; rw [hdiv, hmod, hget]; rfl
          rw [← hres_p2]
          exact (((hOrbNew.2.2.2.2.2.2.2 (v0'.set r true) hv1'_len_set).1 p0 hp0_m').2.2.2.2.2.1 p2 hp2_in_v1').2.2
        have h_orb_p0_p1 := h_orb_eq_new v1' hv1'_len p0 p1 hp0_m' hp1_in_p0
        have hL1_eq : L1_p1 = L1_p0 := by
          apply List.filter_congr; intro j _; apply Bool.eq_iff_iff.mpr
          rw [h_same_iff, h_same_iff]; exact h_orb_p0_p1 _
        have hcups_eq : cupsOf r_act = L1_p0 := by
          apply h_strict_sorted_eq _ _ ((List.pairwise_lt_range).filter _) ((List.pairwise_lt_range).filter _)
          intro j; rw [h_cups_act_mem, hL1_eq, or_self]
        refine ⟨?_, fun _ => ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩, fun h => Bool.noConfusion h⟩
        · dsimp only [eNew_out]
          rw [hcups_eq, hsc, ho0_v1_t]
          rw [ho0_v1_t, Bool.not_true, Bool.false_and, h_ite_f] at h0_dot
          repeat rw [Bool.not_true]
          repeat rw [Bool.false_and]
          repeat rw [h_ite_f]
          omega
        · rw [hcups_eq]; exact h0_cnt_fn ho0_v1_t
      · 
        have ho0_v1' : cpucIsOpenOrbit crs' v1' p0 = true := by
          rw [hv1'_eq]; exact ((hSgNew.2.1 hsc').2 hand').2.1
        have ho1_v1' : cpucIsOpenOrbit crs' v1' p1 = true := by
          rw [hv1'_eq]; exact ((hSgNew.2.1 hsc').2 hand').2.2.1
        have h0_nil : L1_p0 = [] := by
          have h := h0_cnt_fn ho0_v1_t; rw [ho0_v1', h_ite_t] at h
          exact List.length_eq_zero_iff.mp (by omega)
        have h1_nil : L1_p1 = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro j hj_in
          have hj_lt : j < nL1 := List.mem_range.mp (List.mem_filter.mp hj_in).1
          have hsame : sameCircleFlat crs' v1' p1 (ι ((sm1.loops.getD j []).headD 0)) = true :=
            (List.mem_filter.mp hj_in).2
          obtain ⟨_, _, _, _, _, hhd_cl⟩ := hBrV1.2.2.2.2.2.2.2.1 j hj_lt
          rw [← h_open_congr crs' v1' v1' p1 _
            (fun x => (h_orb_eq_new v1' hv1'_len p1 _ hp1_m' ((h_same_iff _ _ _ _).mp hsame) x).symm), ho1_v1'] at hhd_cl
          cases hhd_cl
        have hcups_nil : cupsOf r_act = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro j hj_in; rw [h_cups_act_mem, h0_nil, h1_nil] at hj_in; simp at hj_in
        refine ⟨?_, fun _ => ⟨fun _ => by rw [hcups_nil]; rfl, fun h => Bool.noConfusion h⟩, fun h => Bool.noConfusion h⟩
        dsimp only [eNew_out]
        rw [hcups_nil, List.filter_nil, List.length_nil, hsc, ho0_v1_t, ho0_v1']
        repeat rw [Bool.not_true]
        repeat rw [Bool.false_and]
        repeat rw [h_ite_f]
    · 
      have hsc_v1'_f : sameCircleFlat crs' v1' p0 p1 = false := by
        rw [hv1'_eq]; exact (hSgNew.2.2 hsc').2.1
      have h_cl_v1' : cpucIsOpenOrbit crs' v0' p0 = false →
          cpucIsOpenOrbit crs' v1' p0 = false ∧ cpucIsOpenOrbit crs' v1' p1 = false := by
        rw [hv1'_eq]; exact (hSgNew.2.2 hsc').2.2.2.1
      have h_op_v1' : cpucIsOpenOrbit crs' v0' p0 = true →
          cpucIsOpenOrbit crs' v1' p0 ≠ cpucIsOpenOrbit crs' v1' p1 := by
        rw [hv1'_eq]; exact (hSgNew.2.2 hsc').2.2.2.2
      have hdisj_L1 : ∀ j ∈ L1_p0, j ∉ L1_p1 := by
        intro j hj0 hj1
        have hj_lt : j < nL1 := List.mem_range.mp (List.mem_filter.mp hj0).1
        obtain ⟨hne, _, hmem, _, _, _⟩ := hBrV1.2.2.2.2.2.2.2.1 j hj_lt
        have hhd_lt := (hmem _ (h_headD_mem _ hne)).1
        have hι_lt : ι ((sm1.loops.getD j []).headD 0) < 4 * crs'.length := by
          rw [hm_succ]; exact (hBridge.2.2.1 _ hhd_lt).1
        have hin0 := (h_same_iff _ _ _ _).mp (List.mem_filter.mp hj0).2
        have hin1 := (h_same_iff _ _ _ _).mp (List.mem_filter.mp hj1).2
        have hp1_in_p0 := (h_orb_eq_new v1' hv1'_len p0 _ hp0_m' hin0 p1).mp
          ((h_orb_symm_new v1' hv1'_len p1 _ hp1_m' hι_lt).mp hin1)
        exact (h_same_false_iff _ _ _ _).mp hsc_v1'_f hp1_in_p0
      obtain ⟨hcup_len, he_out_len⟩ := h_sorted_union_filter L1_p0 L1_p1 (cupsOf r_act)
        (fun j => khTestBit b1 j)
        ((List.pairwise_lt_range).filter _) ((List.pairwise_lt_range).filter _)
        ((List.pairwise_lt_range).filter _) h_cups_act_mem hdisj_L1
      cases hsc : sameCircleFlat crs v0 p0 p2
      · 
        have hp2_in' : p2 ∈ circleOfFlat crs' v0' p0 := (h_same_iff _ _ _ _).mp hsc'
        have ho0_t : cpucIsOpenOrbit crs v0 p0 = true := by
          cases ho0 : cpucIsOpenOrbit crs v0 p0
          · exfalso
            obtain ⟨hq_eq', _⟩ := hBrV0.2.2.2.1 p0 hp0_m ho0
            exact (h_same_false_iff _ _ _ _).mp hsc ((hq_eq' p2).mp hp2_in')
          · rfl
        have ho2_t : cpucIsOpenOrbit crs v0 p2 = true := by
          cases ho2 : cpucIsOpenOrbit crs v0 p2
          · exfalso
            obtain ⟨hp2_eq', _⟩ := hBrV0.2.2.2.1 p2 hp2_m ho2
            have hp0_in2 := (hp2_eq' p0).mp ((h_orb_symm_new v0' hv0'_len p0 p2 hp0_m' hp2_m').mp hp2_in')
            exact (h_same_false_iff _ _ _ _).mp hsc
              ((h_orb_symm_prev v0 hv0_len p2 p0 hp2_m hp0_m).mp hp0_in2)
          · rfl
        have hand : (cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2) = true := by
          rw [ho0_t, ho2_t]; rfl
        have ho0_v1 : cpucIsOpenOrbit crs v1 p0 = true := by
          rw [hv1_eq]; exact ((hSgPrev.2.1 hsc).2 hand).2.1
        have ho1_v1 : cpucIsOpenOrbit crs v1 p1 = true := by
          rw [hv1_eq]; exact ((hSgPrev.2.1 hsc).2 hand).2.2.1
        refine ⟨?_, fun h => Bool.noConfusion h, fun _ => ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩⟩
        · dsimp only [eNew_out]
          rw [he_out_len, ho0_v1]
          rw [ho0_v1, Bool.not_true, Bool.false_and, h_ite_f] at h0_dot
          rw [ho1_v1, Bool.not_true, Bool.false_and, h_ite_f] at h1_dot
          repeat rw [Bool.not_true]
          repeat rw [Bool.false_and]
          repeat rw [Bool.true_and]
          repeat rw [h_ite_f]
          omega
        · rw [hcup_len]
          have h1 := h0_cnt_fn ho0_v1; have h2 := h1_cnt_fn ho1_v1
          omega
      · 
        have ho0_t : cpucIsOpenOrbit crs v0 p0 = true := by
          rcases hOpen with h | h
          · exact h
          · have hp2_in0 := (h_same_iff _ _ _ _).mp hsc
            rw [← h_open_congr crs v0 v0 p2 p0 (h_orb_eq_prev v0 hv0_len p0 p2 hp0_m hp2_in0)]; exact h
        have hne_v1 : cpucIsOpenOrbit crs v1 p0 ≠ cpucIsOpenOrbit crs v1 p1 := by
          rw [hv1_eq]; exact (hSgPrev.2.2 hsc).2.2.2.2 ho0_t
        refine ⟨?_, fun h => Bool.noConfusion h, fun _ => ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩⟩
        · dsimp only [eNew_out]
          rw [he_out_len]
          repeat rw [Bool.true_and]
          omega
        · rw [hcup_len]
          cases ho0_v1 : cpucIsOpenOrbit crs v1 p0 <;> cases ho1_v1 : cpucIsOpenOrbit crs v1 p1
          · exact absurd rfl (by rw [ho0_v1, ho1_v1] at hne_v1; exact hne_v1)
          · have h0_nil := h0_cl ho0_v1
            have h0'_cl := (hBrV1.2.2.2.1 p0 hp0_m ho0_v1).2
            have h1_cnt := h1_cnt_fn ho1_v1
            rw [h0_nil, List.length_nil]
            cases ho0' : cpucIsOpenOrbit crs' v0' p0
            · obtain ⟨_, h1'_cl⟩ := h_cl_v1' ho0'
              rw [h1'_cl, h_ite_f] at h1_cnt; rw [h_ite_f]; omega
            · have hne' := h_op_v1' ho0'
              rw [h0'_cl] at hne'
              have h1'_op : cpucIsOpenOrbit crs' v1' p1 = true := by
                cases h : cpucIsOpenOrbit crs' v1' p1
                · exact absurd h.symm hne'
                · rfl
              rw [h1'_op, h_ite_t] at h1_cnt; rw [h_ite_t]; omega
          · have h1_nil := h1_cl ho1_v1
            have h1'_cl := (hBrV1.2.2.2.1 p1 hp1_m ho1_v1).2
            have h0_cnt := h0_cnt_fn ho0_v1
            rw [h1_nil, List.length_nil]
            cases ho0' : cpucIsOpenOrbit crs' v0' p0
            · obtain ⟨h0'_cl, _⟩ := h_cl_v1' ho0'
              rw [h0'_cl, h_ite_f] at h0_cnt; rw [h_ite_f]; omega
            · have hne' := h_op_v1' ho0'
              rw [h1'_cl] at hne'
              have h0'_op : cpucIsOpenOrbit crs' v1' p0 = true := by
                cases h : cpucIsOpenOrbit crs' v1' p0
                · exact absurd h hne'
                · rfl
              rw [h0'_op, h_ite_t] at h0_cnt; rw [h_ite_t]; omega
          · exact absurd rfl (by rw [ho0_v1, ho1_v1] at hne_v1; exact hne_v1)

  
  let dNew := cpucUstActDots crs' v0' f0' v1' f1' r
  have h_dot_add : dOld + eNew = dNew := by
    dsimp only [dOld, dNew, cpucUstActDots, eNew]
    change ((if !cpucIsOpenOrbit crs v0 p0 && !f0_prev.getD p0 false then 1 else 0) +
      (if !sameCircleFlat crs v0 p0 p2 && !cpucIsOpenOrbit crs v0 p2 && !f0_prev.getD p2 false then 1 else 0) +
      (if !cpucIsOpenOrbit crs v1 p0 && f1_prev.getD p0 false then 1 else 0) +
      (if sameCircleFlat crs v0 p0 p2 && !cpucIsOpenOrbit crs v1 p1 && f1_prev.getD p1 false then 1 else 0)) +
      (eNew_in + eNew_out) =
      (if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0) +
      (if !sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0) +
      (if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0) +
      (if sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0)
    have h_in := h_in_laws.1
    have h_out := h_out_laws.1
    omega

  
  have h_lbl_act_iff : ∀ lbl ∈ bNew,
      vRoot.getD (nodeDisk (ndOfLbl lbl)) 0 = r_act ↔
        (cpucSubPortOfArc crs' lbl ∈ circleOfFlat crs' v0' p0 ∨
         cpucSubPortOfArc crs' lbl ∈ circleOfFlat crs' v0' p2) := by
    intro lbl hlbl
    have h_br := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.1 lbl hlbl
    have hnd_eq : ndOfLbl lbl = ((khSmoothCrossing bPrev [] c false).openPairs.find? (fun p => Nat.beq p.1 lbl) |>.map Prod.snd).getD 0 := by
      dsimp [ndOfLbl]; rw [hsm0_openPairs]
    have hnd_lt : ndOfLbl lbl < nNodes := by rw [hnd_eq]; exact h_br.2.1
    rw [h_act_node_iff _ hnd_lt, hnd_eq]
    dsimp only [ι, bPrev]
    rw [h_br.2.2.2.1]

  have h_uopen_open_pj' : ∀ pj : ℕ, pj < 4 * crs'.length →
      (cpucIsOpenOrbit crs' v0' pj = false →
        ∀ lbl ∈ bNew, cpucSubPortOfArc crs' lbl ∉ circleOfFlat crs' v0' pj) ∧
      (cpucIsOpenOrbit crs' v0' pj = true →
        let a_j := cpucOrbitBdryArc crs' v0' pj
        let b_j := khPartner sm0.mNew a_j
        a_j ∈ bNew ∧ b_j ∈ bNew ∧ b_j ≠ a_j ∧
        cpucSubPortOfArc crs' a_j ∈ circleOfFlat crs' v0' pj ∧
        cpucSubPortOfArc crs' b_j ∈ circleOfFlat crs' v0' pj ∧
        ∀ lbl ∈ bNew, cpucSubPortOfArc crs' lbl ∈ circleOfFlat crs' v0' pj ↔ (lbl = a_j ∨ lbl = b_j)) := by
    intro pj hpj'
    have h_arc_inj' : ∀ x ∈ bNew, ∀ y ∈ bNew,
        cpucSubPortOfArc crs' x = cpucSubPortOfArc crs' y → x = y := by
      intro x hx y hy heq
      have h1 := (hOrbNew.2.2.2.2.1 x hx).2.1
      have h2 := (hOrbNew.2.2.2.2.1 y hy).2.1
      rw [heq] at h1; exact h1.symm.trans h2
    refine ⟨?_, ?_⟩
    · intro hcl lbl hlbl hin
      have hpl_lt := (hOrbNew.2.2.2.2.1 lbl hlbl).1
      have hfix := (hOrbNew.2.2.2.1 _ hpl_lt).2.2.2.1.mpr
        (by rw [(hOrbNew.2.2.2.2.1 lbl hlbl).2.1]; exact hlbl)
      exact (h_open_false_iff crs' v0' pj).mp hcl _ hin hfix
    · intro hop
      let a_j := cpucOrbitBdryArc crs' v0' pj
      obtain ⟨haj_B, hpaj_in⟩ := hOrbNewV0.2.2.2.2.2.2.2.2.2 pj hpj' hop
      let b_j := khPartner sm0.mNew a_j
      have h_bdry := hOrbNewV0.2.2.2.2.2.2.2.2.1 a_j haj_B
      rw [← hmNew0] at h_bdry
      have hpbj_in : cpucSubPortOfArc crs' b_j ∈ circleOfFlat crs' v0' pj :=
        (h_orb_eq_new v0' hv0'_len pj _ hpj' hpaj_in _).mp h_bdry.2.2.2.1
      refine ⟨haj_B, h_bdry.1, h_bdry.2.1, hpaj_in, hpbj_in, ?_⟩
      intro lbl hlbl
      constructor
      · intro hin
        have hpl_lt := (hOrbNew.2.2.2.2.1 lbl hlbl).1
        have hfix := (hOrbNew.2.2.2.1 _ hpl_lt).2.2.2.1.mpr
          (by rw [(hOrbNew.2.2.2.2.1 lbl hlbl).2.1]; exact hlbl)
        have hin_aj := (h_orb_eq_new v0' hv0'_len pj _ hpj' hpaj_in _).mpr hin
        rcases (h_bdry.2.2.2.2 _ hin_aj).mp hfix with h1 | h2
        · exact Or.inl (h_arc_inj' lbl hlbl a_j haj_B h1)
        · exact Or.inr (h_arc_inj' lbl hlbl b_j h_bdry.1 h2)
      · rintro (h | h) <;> rw [h]
        · exact hpaj_in
        · exact hpbj_in

  let o0' := cpucIsOpenOrbit crs' v0' p0
  let o2' := cpucIsOpenOrbit crs' v0' p2

  have h_act_outs_and_euler :
      ((o0' = false ∧ o2' = false → outsOf r_act = []) ∧
       ((o0' = true ∨ o2' = true) →
         let a_new := if o0' then cpucOrbitBdryArc crs' v0' p0 else cpucOrbitBdryArc crs' v0' p2
         let k_out := khCycleIdxOfPt cOut a_new
         k_out < nOut ∧ outsOf r_act = [k_out])) ∧
      2 + (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r_act)).length =
        (outsOf r_act).length + ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r_act)).length := by
    have h_outs_part : (o0' = false ∧ o2' = false → outsOf r_act = []) ∧
        ((o0' = true ∨ o2' = true) →
          let a_new := if o0' then cpucOrbitBdryArc crs' v0' p0 else cpucOrbitBdryArc crs' v0' p2
          let k_out := khCycleIdxOfPt cOut a_new
          k_out < nOut ∧ outsOf r_act = [k_out]) := by
      constructor
      · rintro ⟨ho0_f, ho2_f⟩
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro idx hidx_in
        have hidx_lt : idx < nOut := by
          have h := List.mem_range.mp (List.mem_filter.mp hidx_in).1
          rw [houtLen] at h; exact h
        have hrt_hd := (h_out_mem_iff r_act idx hidx_lt).mp hidx_in
        have hhd_B := ((hcOut_spec.2.2.1 idx hidx_lt).2.2 _ (h_headD_mem _ (hcOut_spec.2.2.1 idx hidx_lt).1)).1
        rcases (h_lbl_act_iff _ hhd_B).mp hrt_hd with h0 | h2
        · exact (h_uopen_open_pj' p0 hp0_m').1 ho0_f _ hhd_B h0
        · exact (h_uopen_open_pj' p2 hp2_m').1 ho2_f _ hhd_B h2
      · intro hOpen'
        
        let z0' := List.replicate (4 * crs'.length) false
        have hz0'_get : ∀ x : ℕ, z0'.getD x false = false := by
          intro x; dsimp [z0']
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs <;> rfl
        have hz0'_lbl0 : IsCpucSubLabeling crs' v0' z0' :=
          ⟨hv0'_len, by simp [z0'],
           fun _ _ => ⟨by rw [hz0'_get, hz0'_get], by rw [hz0'_get, hz0'_get]⟩,
           fun _ _ _ => hz0'_get _⟩
        have hz0'_lbl1 : IsCpucSubLabeling crs' v1' z0' :=
          ⟨hv1'_len, by simp [z0'],
           fun _ _ => ⟨by rw [hz0'_get, hz0'_get], by rw [hz0'_get, hz0'_get]⟩,
           fun _ _ _ => hz0'_get _⟩
        have hz0'_ag : CpucUstPassiveAgree crs' v0' z0' z0' r :=
          fun _ _ _ _ _ => rfl
        obtain ⟨hk_out_raw, hCOut_act, hCOut_pass, _⟩ :=
          (hDotNew v0' z0' v1' z0' r 0 hz0'_lbl0 hz0'_lbl1 hr' hv0'_r_false hv1'_eq).2.2 hz0'_ag hOpen'
        rw [← hmNew0, ← hmNew1] at hk_out_raw hCOut_act hCOut_pass
        let a_new := if o0' then cpucOrbitBdryArc crs' v0' p0 else cpucOrbitBdryArc crs' v0' p2
        let k_out := khCycleIdxOfPt cOut a_new
        have hk_out : k_out < nOut := hk_out_raw
        refine ⟨hk_out, ?_⟩
        apply h_strict_sorted_eq _ _ ((List.pairwise_lt_range).filter _) (List.pairwise_singleton _ _)
        intro idx
        rw [List.mem_singleton]
        constructor
        · intro hidx_in
          have hidx_lt : idx < nOut := by
            have h := List.mem_range.mp (List.mem_filter.mp hidx_in).1
            rw [houtLen] at h; exact h
          have hrt_hd := (h_out_mem_iff r_act idx hidx_lt).mp hidx_in
          let hd_lbl := (cOut.getD idx []).headD 0
          have hhd_in := h_headD_mem _ (hcOut_spec.2.2.1 idx hidx_lt).1
          have hhd_B := ((hcOut_spec.2.2.1 idx hidx_lt).2.2 _ hhd_in).1
          have hidx_hd : idx = khCycleIdxOfPt cOut hd_lbl :=
            (hcOut_spec.2.2.2.1 hd_lbl hhd_B).2.2 idx hidx_lt |>.mp hhd_in
          rw [hidx_hd]
          exact hCOut_act hd_lbl hhd_B ((h_lbl_act_iff hd_lbl hhd_B).mp hrt_hd)
        · intro h_idx_eq
          rw [h_idx_eq]
          apply (h_out_mem_iff r_act k_out hk_out).mpr
          let hd_lbl := (cOut.getD k_out []).headD 0
          have hhd_in := h_headD_mem _ (hcOut_spec.2.2.1 k_out hk_out).1
          have hhd_B := ((hcOut_spec.2.2.1 k_out hk_out).2.2 _ hhd_in).1
          have hidx_hd : k_out = khCycleIdxOfPt cOut hd_lbl :=
            (hcOut_spec.2.2.2.1 hd_lbl hhd_B).2.2 k_out hk_out |>.mp hhd_in
          apply (h_lbl_act_iff hd_lbl hhd_B).mpr
          by_contra hnot
          exact (hCOut_pass hd_lbl hhd_B (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h))).2 hidx_hd.symm

    refine ⟨h_outs_part, ?_⟩
    
    let u_open_act := (bNew.filter (fun lbl => Nat.beq (vRoot.getD (nodeDisk (ndOfLbl lbl)) 0) r_act)).length
    have h_uopen_two : ∀ (a b : ℕ), a ∈ bNew → b ∈ bNew → b ≠ a →
        (∀ lbl ∈ bNew, vRoot.getD (nodeDisk (ndOfLbl lbl)) 0 = r_act ↔ (lbl = a ∨ lbl = b)) →
        u_open_act = 2 := by
      intro a b ha_B hb_B hne h_ab_iff
      exact h_nodup_filter_len bNew [a, b] _ hbNew_nd
        (List.nodup_cons.mpr ⟨fun h => hne (List.mem_singleton.mp h).symm, List.nodup_singleton _⟩)
        (fun lbl => by
          rw [Nat.beq_eq, List.mem_cons, List.mem_singleton]
          constructor
          · exact fun ⟨hlB, hrt⟩ => (h_ab_iff lbl hlB).mp hrt
          · rintro (h | h) <;> rw [h]
            · exact ⟨ha_B, (h_ab_iff a ha_B).mpr (Or.inl rfl)⟩
            · exact ⟨hb_B, (h_ab_iff b hb_B).mpr (Or.inr rfl)⟩)
    have h_uopen_four : ∀ (a0 x0 a2 x2 : ℕ),
        a0 ∈ bNew → x0 ∈ bNew → a2 ∈ bNew → x2 ∈ bNew →
        x0 ≠ a0 → x2 ≠ a2 → a0 ≠ a2 → a0 ≠ x2 → x0 ≠ a2 → x0 ≠ x2 →
        (∀ lbl ∈ bNew, vRoot.getD (nodeDisk (ndOfLbl lbl)) 0 = r_act ↔
          (lbl = a0 ∨ lbl = x0 ∨ lbl = a2 ∨ lbl = x2)) →
        u_open_act = 4 := by
      intro a0 x0 a2 x2 ha0 hx0 ha2 hx2 hne0 hne2 h02 h0x2 hx02 hx0x2 h_4_iff
      have h4_nd : [a0, x0, a2, x2].Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h1 | h
          · exact hne0 h1.symm
          · rcases List.mem_cons.mp h with h2 | h
            · exact h02 h2
            · exact h0x2 (List.mem_singleton.mp h),
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h1 | h
          · exact hx02 h1
          · exact hx0x2 (List.mem_singleton.mp h),
        List.nodup_cons.mpr ⟨fun h => hne2 (List.mem_singleton.mp h).symm,
        List.nodup_singleton _⟩⟩⟩
      exact h_nodup_filter_len bNew [a0, x0, a2, x2] _ hbNew_nd h4_nd
        (fun lbl => by
          rw [Nat.beq_eq, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton]
          constructor
          · exact fun ⟨hlB, hrt⟩ => (h_4_iff lbl hlB).mp hrt
          · rintro (h | h | h | h) <;> rw [h]
            · exact ⟨ha0, (h_4_iff a0 ha0).mpr (Or.inl rfl)⟩
            · exact ⟨hx0, (h_4_iff x0 hx0).mpr (Or.inr (Or.inl rfl))⟩
            · exact ⟨ha2, (h_4_iff a2 ha2).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
            · exact ⟨hx2, (h_4_iff x2 hx2).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩)
    have h_uopen_cases :
        (o0' = false ∧ o2' = false → u_open_act = 0 ∧ (outsOf r_act).length = 0) ∧
        (o0' = true ∧ o2' = false → u_open_act = 2 ∧ (outsOf r_act).length = 1) ∧
        (o0' = false ∧ o2' = true → u_open_act = 2 ∧ (outsOf r_act).length = 1) ∧
        (o0' = true ∧ o2' = true ∧ sameCircleFlat crs' v0' p0 p2 = true →
          u_open_act = 2 ∧ (outsOf r_act).length = 1) ∧
        (o0' = true ∧ o2' = true ∧ sameCircleFlat crs' v0' p0 p2 = false →
          u_open_act = 4 ∧ (outsOf r_act).length = 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨h0, h2⟩
        have ho_nil := h_outs_part.1 ⟨h0, h2⟩
        refine ⟨?_, by rw [ho_nil]; rfl⟩
        apply List.length_eq_zero_iff.mpr; apply List.filter_eq_nil_iff.mpr
        intro lbl hlbl hbeq
        rcases (h_lbl_act_iff lbl hlbl).mp (Nat.eq_of_beq_eq_true hbeq) with hp0 | hp2
        · exact (h_uopen_open_pj' p0 hp0_m').1 h0 lbl hlbl hp0
        · exact (h_uopen_open_pj' p2 hp2_m').1 h2 lbl hlbl hp2
      · rintro ⟨h0, h2⟩
        obtain ⟨_, ho_eq⟩ := h_outs_part.2 (Or.inl h0)
        obtain ⟨ha_B, hb_B, hne, _, _, hiff⟩ := (h_uopen_open_pj' p0 hp0_m').2 h0
        have hno2 := (h_uopen_open_pj' p2 hp2_m').1 h2
        have hu := h_uopen_two _ _ ha_B hb_B hne (fun lbl hlB =>
          ⟨fun hrt => (hiff lbl hlB).mp ((h_lbl_act_iff lbl hlB).mp hrt |>.resolve_right (hno2 lbl hlB)),
           fun h => (h_lbl_act_iff lbl hlB).mpr (Or.inl ((hiff lbl hlB).mpr h))⟩)
        exact ⟨hu, by rw [ho_eq]; rfl⟩
      · rintro ⟨h0, h2⟩
        obtain ⟨_, ho_eq⟩ := h_outs_part.2 (Or.inr h2)
        obtain ⟨ha_B, hb_B, hne, _, _, hiff⟩ := (h_uopen_open_pj' p2 hp2_m').2 h2
        have hno0 := (h_uopen_open_pj' p0 hp0_m').1 h0
        have hu := h_uopen_two _ _ ha_B hb_B hne (fun lbl hlB =>
          ⟨fun hrt => (hiff lbl hlB).mp ((h_lbl_act_iff lbl hlB).mp hrt |>.resolve_left (hno0 lbl hlB)),
           fun h => (h_lbl_act_iff lbl hlB).mpr (Or.inr ((hiff lbl hlB).mpr h))⟩)
        exact ⟨hu, by rw [ho_eq]; rfl⟩
      · rintro ⟨h0, _, hsc'⟩
        obtain ⟨_, ho_eq⟩ := h_outs_part.2 (Or.inl h0)
        obtain ⟨ha_B, hb_B, hne, _, _, hiff⟩ := (h_uopen_open_pj' p0 hp0_m').2 h0
        have hp2_in' := (h_same_iff _ _ _ _).mp hsc'
        have h_orb_02 := h_orb_eq_new v0' hv0'_len p0 p2 hp0_m' hp2_in'
        have hu := h_uopen_two _ _ ha_B hb_B hne (fun lbl hlB =>
          ⟨fun hrt => (hiff lbl hlB).mp (((h_lbl_act_iff lbl hlB).mp hrt).elim id (h_orb_02 _).mp),
           fun h => (h_lbl_act_iff lbl hlB).mpr (Or.inl ((hiff lbl hlB).mpr h))⟩)
        exact ⟨hu, by rw [ho_eq]; rfl⟩
      · rintro ⟨h0, h2, hsc'⟩
        obtain ⟨_, ho_eq⟩ := h_outs_part.2 (Or.inl h0)
        obtain ⟨ha0_B, hb0_B, hne0, hpa0, hpb0, hiff0⟩ := (h_uopen_open_pj' p0 hp0_m').2 h0
        obtain ⟨ha2_B, hb2_B, hne2, hpa2, hpb2, hiff2⟩ := (h_uopen_open_pj' p2 hp2_m').2 h2
        have h_disj' : ∀ x y : ℕ,
            cpucSubPortOfArc crs' x ∈ circleOfFlat crs' v0' p0 →
            cpucSubPortOfArc crs' y ∈ circleOfFlat crs' v0' p2 → x ≠ y := by
          intro x y hx0 hy2 hxy
          subst hxy
          have hpx_m' : cpucSubPortOfArc crs' x < 4 * crs'.length :=
            ((hOrbNewV0.1 p0 hp0_m').2.2.2.2.2.1 _ hx0).1
          have hp2_in_p0 := (h_orb_eq_new v0' hv0'_len p0 _ hp0_m' hx0 p2).mp
            ((h_orb_symm_new v0' hv0'_len p2 _ hp2_m' hpx_m').mp hy2)
          exact (h_same_false_iff _ _ _ _).mp hsc' hp2_in_p0
        have hu := h_uopen_four _ _ _ _ ha0_B hb0_B ha2_B hb2_B hne0 hne2
          (h_disj' _ _ hpa0 hpa2) (h_disj' _ _ hpa0 hpb2)
          (h_disj' _ _ hpb0 hpa2) (h_disj' _ _ hpb0 hpb2)
          (fun lbl hlB =>
            ⟨fun hrt => ((h_lbl_act_iff lbl hlB).mp hrt).elim
              (fun hp0 => ((hiff0 lbl hlB).mp hp0).elim Or.inl (fun h => Or.inr (Or.inl h)))
              (fun hp2 => ((hiff2 lbl hlB).mp hp2).elim (fun h => Or.inr (Or.inr (Or.inl h)))
                (fun h => Or.inr (Or.inr (Or.inr h)))),
             fun h => h.elim
              (fun h1 => (h_lbl_act_iff lbl hlB).mpr (Or.inl ((hiff0 lbl hlB).mpr (Or.inl h1))))
              (fun h => h.elim
                (fun h2 => (h_lbl_act_iff lbl hlB).mpr (Or.inl ((hiff0 lbl hlB).mpr (Or.inr h2))))
                (fun h => h.elim
                  (fun h3 => (h_lbl_act_iff lbl hlB).mpr (Or.inr ((hiff2 lbl hlB).mpr (Or.inl h3))))
                  (fun h4 => (h_lbl_act_iff lbl hlB).mpr (Or.inr ((hiff2 lbl hlB).mpr (Or.inr h4))))))⟩)
        exact ⟨hu, by rw [ho_eq]; rfl⟩

    
    have h_glue_act := h_glue_node_eq r_act hr_act_mem
    change 2 * (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r_act)).length + u_open_act = _ at h_glue_act
    rw [h_vCnt_split r_act]
    by_cases hM_eq : M1 = M0
    · 
      have h_nCnt_act := (h_nCnt_vs_dCnt r_act hr_act_mem).1 (Or.inr hM_eq)
      rw [h_nCnt_act] at h_glue_act
      have hsm_eq : sm1 = sm0 := by dsimp [sm0, sm1]; rw [hM_eq]
      have h_cups_eq_caps : cupsOf r_act = capsOf r_act := by
        apply h_strict_sorted_eq _ _ ((List.pairwise_lt_range).filter _) ((List.pairwise_lt_range).filter _)
        intro idx
        have hnL_eq : nL1 = nL0 := by dsimp [nL1, nL0]; rw [hsm_eq]
        by_cases hidx : idx < nL0
        · have hidx1 : idx < nL1 := by rw [hnL_eq]; exact hidx
          rw [h_cup_mem_iff r_act hr_act_mem idx hidx1, h_cap_mem_iff r_act hr_act_mem idx hidx, hsm_eq]
        · have hidx1 : ¬(idx < nL1) := by rw [hnL_eq]; exact hidx
          exact ⟨fun h => absurd (List.mem_range.mp (List.mem_filter.mp h).1) hidx1,
                 fun h => absurd (List.mem_range.mp (List.mem_filter.mp h).1) hidx⟩
      have h_not_m4 : ¬(sameCircleFlat crs v0 p0 p2 = false ∧
          (cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2) = true) := by
        rintro ⟨hsc, hand⟩
        have hlen4 := h_c01_len.2 hsc hand
        have hlen2 := h_c01_len.1 k_prev hk_prev (Or.inr hM_eq)
        omega
      cases hsc' : sameCircleFlat crs' v0' p0 p2
      · have h_in_c := h_in_laws.2.2 hsc'
        have hsc : sameCircleFlat crs v0 p0 p2 = false := by
          cases h0 : sameCircleFlat crs v0 p0 p2
          · rfl
          · exfalso
            have hp2_in0 := (h_same_iff _ _ _ _).mp h0
            have ho0_t : cpucIsOpenOrbit crs v0 p0 = true := by
              rcases hOpen with h | h
              · exact h
              · rw [← h_open_congr crs v0 v0 p2 p0 (h_orb_eq_prev v0 hv0_len p0 p2 hp0_m hp2_in0)]; exact h
            obtain ⟨_, hnd0_lt, _, _, heq_p, heq_n⟩ := (h_open_pj_node p0 (Or.inl rfl)).2 ho0_t
            exact (h_same_false_iff _ _ _ _).mp hsc'
              ((heq_n p2).mpr (hBrV0.2.2.2.2.1 _ hnd0_lt p2 ((heq_p p2).mp hp2_in0)))
        cases ho0 : cpucIsOpenOrbit crs v0 p0 <;> cases ho2 : cpucIsOpenOrbit crs v0 p2
        · exfalso; rcases hOpen with h | h <;> [rw [ho0] at h; rw [ho2] at h] <;> cases h
        · have ho0'_f : o0' = false := (hBrV0.2.2.2.1 p0 hp0_m ho0).2
          rw [ho0, ho2] at h_in_c
          cases ho2' : o2'
          · obtain ⟨hu, ho⟩ := h_uopen_cases.1 ⟨ho0'_f, ho2'⟩
            rw [hu] at h_glue_act; rw [ho, h_cups_eq_caps]
            dsimp only [o2'] at ho2'; rw [ho2'] at h_in_c
            repeat rw [h_ite_t] at h_in_c
            repeat rw [h_ite_f] at h_in_c
            omega
          · obtain ⟨hu, ho⟩ := h_uopen_cases.2.2.1 ⟨ho0'_f, ho2'⟩
            rw [hu] at h_glue_act; rw [ho, h_cups_eq_caps]
            dsimp only [o2'] at ho2'; rw [ho2'] at h_in_c
            repeat rw [h_ite_t] at h_in_c
            repeat rw [h_ite_f] at h_in_c
            omega
        · have ho2'_f : o2' = false := (hBrV0.2.2.2.1 p2 hp2_m ho2).2
          rw [ho0, ho2] at h_in_c
          cases ho0' : o0'
          · obtain ⟨hu, ho⟩ := h_uopen_cases.1 ⟨ho0', ho2'_f⟩
            rw [hu] at h_glue_act; rw [ho, h_cups_eq_caps]
            dsimp only [o0'] at ho0'; rw [ho0'] at h_in_c
            repeat rw [h_ite_t] at h_in_c
            repeat rw [h_ite_f] at h_in_c
            omega
          · obtain ⟨hu, ho⟩ := h_uopen_cases.2.1 ⟨ho0', ho2'_f⟩
            rw [hu] at h_glue_act; rw [ho, h_cups_eq_caps]
            dsimp only [o0'] at ho0'; rw [ho0'] at h_in_c
            repeat rw [h_ite_t] at h_in_c
            repeat rw [h_ite_f] at h_in_c
            omega
        · exfalso; exact h_not_m4 ⟨hsc, by rw [ho0, ho2]; rfl⟩
      · have h_in_c := h_in_laws.2.1 hsc'
        have hp2_in' := (h_same_iff _ _ _ _).mp hsc'
        have ho2'_eq_o0' : o2' = o0' :=
          h_open_congr crs' v0' v0' p2 p0 (h_orb_eq_new v0' hv0'_len p0 p2 hp0_m' hp2_in')
        cases ho0' : o0'
        · obtain ⟨hu, ho⟩ := h_uopen_cases.1 ⟨ho0', ho2'_eq_o0'.trans ho0'⟩
          rw [hu] at h_glue_act; rw [ho, h_cups_eq_caps]
          dsimp only [o0'] at ho0'; rw [ho0'] at h_in_c
          repeat rw [h_ite_f] at h_in_c
          omega
        · obtain ⟨hu, ho⟩ := h_uopen_cases.2.2.2.1 ⟨ho0', ho2'_eq_o0'.trans ho0', hsc'⟩
          rw [hu] at h_glue_act; rw [ho, h_cups_eq_caps]
          dsimp only [o0'] at ho0'; rw [ho0'] at h_in_c
          repeat rw [h_ite_t] at h_in_c
          omega
    · 
      have h_m4 : sameCircleFlat crs v0 p0 p2 = false ∧
          (cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2) = true := by
        by_contra hnot
        apply hM_eq
        dsimp [M0, M1]; rw [hv1_eq]
        cases hsc : sameCircleFlat crs v0 p0 p2
        · cases hand : cpucIsOpenOrbit crs v0 p0 && cpucIsOpenOrbit crs v0 p2
          · exact ((hSgPrev.2.1 hsc).1 hand).1
          · exfalso; exact hnot ⟨hsc, hand⟩
        · exact (hSgPrev.2.2 hsc).1
      obtain ⟨ho0_t, ho2_t⟩ := Bool.and_eq_true_iff.mp h_m4.2
      have h_nCnt_act := (h_nCnt_vs_dCnt r_act hr_act_mem).2 rfl h_m4.1 h_m4.2
      rw [h_nCnt_act] at h_glue_act
      cases hsc' : sameCircleFlat crs' v0' p0 p2
      · have h_in_c := h_in_laws.2.2 hsc'
        rw [ho0_t, ho2_t] at h_in_c
        cases ho0' : o0' <;> cases ho2' : o2'
        · 
          obtain ⟨hu, ho⟩ := h_uopen_cases.1 ⟨ho0', ho2'⟩
          have hand' : (cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2) = false := by
            dsimp only [o0'] at ho0'; rw [ho0']; rfl
          have hCeq' := ((hSgNew.2.1 hsc').1 hand').2
          have ho0_v1'_f : cpucIsOpenOrbit crs' v1' p0 = false := by
            rw [hv1'_eq, h_open_false_iff]
            intro x hx
            rcases (hCeq' x).mp hx with hx0 | hx2
            · exact (h_open_false_iff crs' v0' p0).mp ho0' x hx0
            · exact (h_open_false_iff crs' v0' p2).mp ho2' x hx2
          have h_out_c := (h_out_laws.2.1 hsc').2 hand'
          dsimp only [o0', o2'] at ho0' ho2'
          rw [ho0', ho2'] at h_in_c
          rw [ho0_v1'_f, h_ite_f] at h_out_c
          repeat rw [h_ite_t] at h_in_c
          repeat rw [h_ite_f] at h_in_c
          rw [hu] at h_glue_act; rw [ho]; omega
        · 
          obtain ⟨hu, ho⟩ := h_uopen_cases.2.2.1 ⟨ho0', ho2'⟩
          have hand' : (cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2) = false := by
            dsimp only [o0'] at ho0'; rw [ho0']; rfl
          have hCeq' := ((hSgNew.2.1 hsc').1 hand').2
          have ho0_v1'_t : cpucIsOpenOrbit crs' v1' p0 = true := by
            rw [hv1'_eq, h_open_true_iff]
            obtain ⟨x, hx, hsx⟩ := (h_open_true_iff crs' v0' p2).mp ho2'
            exact ⟨x, (hCeq' x).mpr (Or.inr hx), hsx⟩
          have h_out_c := (h_out_laws.2.1 hsc').2 hand'
          dsimp only [o0', o2'] at ho0' ho2'
          rw [ho0', ho2'] at h_in_c
          rw [ho0_v1'_t, h_ite_t] at h_out_c
          repeat rw [h_ite_t] at h_in_c
          repeat rw [h_ite_f] at h_in_c
          rw [hu] at h_glue_act; rw [ho]; omega
        · 
          obtain ⟨hu, ho⟩ := h_uopen_cases.2.1 ⟨ho0', ho2'⟩
          have hand' : (cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2) = false := by
            dsimp only [o0', o2'] at ho0' ho2'; rw [ho0', ho2']; rfl
          have hCeq' := ((hSgNew.2.1 hsc').1 hand').2
          have ho0_v1'_t : cpucIsOpenOrbit crs' v1' p0 = true := by
            rw [hv1'_eq, h_open_true_iff]
            obtain ⟨x, hx, hsx⟩ := (h_open_true_iff crs' v0' p0).mp ho0'
            exact ⟨x, (hCeq' x).mpr (Or.inl hx), hsx⟩
          have h_out_c := (h_out_laws.2.1 hsc').2 hand'
          dsimp only [o0', o2'] at ho0' ho2'
          rw [ho0', ho2'] at h_in_c
          rw [ho0_v1'_t, h_ite_t] at h_out_c
          repeat rw [h_ite_t] at h_in_c
          repeat rw [h_ite_f] at h_in_c
          rw [hu] at h_glue_act; rw [ho]; omega
        · 
          obtain ⟨hu, ho⟩ := h_uopen_cases.2.2.2.2 ⟨ho0', ho2', hsc'⟩
          have hand' : (cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2) = true := by
            dsimp only [o0', o2'] at ho0' ho2'; rw [ho0', ho2']; rfl
          have h_out_c := (h_out_laws.2.1 hsc').1 hand'
          dsimp only [o0', o2'] at ho0' ho2'
          rw [ho0', ho2'] at h_in_c
          repeat rw [h_ite_t] at h_in_c
          rw [hu] at h_glue_act; rw [ho, h_out_c]; omega
      · 
        have h_in_c := h_in_laws.2.1 hsc'
        have h_out_c := (h_out_laws.2.2 hsc').2 h_m4.1
        have hp2_in' := (h_same_iff _ _ _ _).mp hsc'
        have ho2'_eq_o0' : o2' = o0' :=
          h_open_congr crs' v0' v0' p2 p0 (h_orb_eq_new v0' hv0'_len p0 p2 hp0_m' hp2_in')
        have h_cl_v1' : cpucIsOpenOrbit crs' v0' p0 = false →
            cpucIsOpenOrbit crs' v1' p0 = false ∧ cpucIsOpenOrbit crs' v1' p1 = false := by
          rw [hv1'_eq]; exact (hSgNew.2.2 hsc').2.2.2.1
        have h_op_v1' : cpucIsOpenOrbit crs' v0' p0 = true →
            cpucIsOpenOrbit crs' v1' p0 ≠ cpucIsOpenOrbit crs' v1' p1 := by
          rw [hv1'_eq]; exact (hSgNew.2.2 hsc').2.2.2.2
        cases ho0' : o0'
        · 
          obtain ⟨hu, ho⟩ := h_uopen_cases.1 ⟨ho0', ho2'_eq_o0'.trans ho0'⟩
          obtain ⟨hc0', hc1'⟩ := h_cl_v1' ho0'
          dsimp only [o0'] at ho0'
          rw [ho0', h_ite_f] at h_in_c
          rw [hc0', hc1', h_ite_f] at h_out_c
          rw [hu] at h_glue_act; rw [ho]; omega
        · 
          obtain ⟨hu, ho⟩ := h_uopen_cases.2.2.2.1 ⟨ho0', ho2'_eq_o0'.trans ho0', hsc'⟩
          have hne' := h_op_v1' ho0'
          dsimp only [o0'] at ho0'
          rw [ho0', h_ite_t] at h_in_c
          rw [hu] at h_glue_act; rw [ho]
          cases h10 : cpucIsOpenOrbit crs' v1' p0 <;> cases h11 : cpucIsOpenOrbit crs' v1' p1
          · exact absurd rfl (by rw [h10, h11] at hne'; exact hne')
          · rw [h10, h11, h_ite_f, h_ite_t] at h_out_c; omega
          · rw [h10, h11, h_ite_t, h_ite_f] at h_out_c; omega
          · exact absurd rfl (by rw [h10, h11] at hne'; exact hne')

  
  let passOk : Prop := ∀ rt ∈ roots, rt ≠ r_act →
    ∀ i0 ∈ capsOf rt, ∀ i1 ∈ cupsOf rt, khTestBit b0 i0 = khTestBit b1 i1

  have h_passOk_iff : passOk ↔ CpucUstPassiveAgree crs' v0' f0' f1' r := by
    constructor
    · intro hpass q hqm' hq_cl' hnp0' hnp2'
      have hqm1 : q < 4 * (m + 1) := by rw [hm_succ] at hqm'; exact hqm'
      by_cases hTypeA : q < 4 * m ∧ cpucIsOpenOrbit crs v0 q = false
      · obtain ⟨hnp0, hnp2, _, hf0q, hf1q⟩ :=
          (h_typeA_passive q hTypeA.1 hTypeA.2).1 hnp0' hnp2'
        rw [hf0q, hf1q]
        exact hAgreeOld q hTypeA.1 hTypeA.2 hnp0 hnp2
      · have hNotA : 4 * m ≤ q ∨ cpucIsOpenOrbit crs v0 q = true := by
          by_cases hlt : q < 4 * m
          · cases hop : cpucIsOpenOrbit crs v0 q
            · exact absurd ⟨hlt, hop⟩ hTypeA
            · exact Or.inr rfl
          · exact Or.inl (by omega)
        obtain ⟨nd0, hnd0, hq_in_nd0⟩ := h_port_meets_node v0 res hv0_len q hqm1 hNotA
        have hι_nd0_lt : ι nd0 < 4 * crs'.length := by rw [hm_succ]; exact (hBridge.2.2.1 nd0 hnd0).1
        have hnd0_cl : cpucIsOpenOrbit crs' v0' (ι nd0) = false := by
          rw [← h_open_congr crs' v0' v0' q (ι nd0)
            (h_orb_eq_new v0' hv0'_len (ι nd0) q hι_nd0_lt hq_in_nd0), hq_cl']
        let rt := vRoot.getD (nodeDisk nd0) 0
        have hrt_mem : rt ∈ roots := hvRoot_in _ (by have := (h_nodeDisk_props nd0 hnd0).1; dsimp [nVerts]; omega)
        have hrt_ne : rt ≠ r_act := by
          intro hEq
          rcases (h_act_node_iff nd0 hnd0).mp hEq with hp0_in | hp2_in
          · exact hnp0' ((h_orb_eq_new v0' hv0'_len p0 (ι nd0) hp0_m' hp0_in q).mp hq_in_nd0)
          · exact hnp2' ((h_orb_eq_new v0' hv0'_len p2 (ι nd0) hp2_m' hp2_in q).mp hq_in_nd0)
        rcases (h_passive_full rt hrt_mem hrt_ne).1 with ⟨i0, hi0, i1, hi1, hc, hu, _, hloop_eq⟩ | ⟨idx, _, hc, _, _⟩
        · obtain ⟨i_nd0, hi_nd0, hnd0_in_loop⟩ := (hBrV0.2.2.2.2.2.2.2.2.2.1 nd0 hnd0).1.mp hnd0_cl
          obtain ⟨hne_i, _, hmem_i, _, heqv_i, _⟩ := hBrV0.2.2.2.2.2.2.2.1 i_nd0 hi_nd0
          have hhd_lt : (sm0.loops.getD i_nd0 []).headD 0 < nNodes := (hmem_i _ (h_headD_mem _ hne_i)).1
          have he0 := (heqv_i nd0 hnd0).mp hnd0_in_loop
          have hrt_hd : vRoot.getD (nodeDisk ((sm0.loops.getD i_nd0 []).headD 0)) 0 = rt :=
            (h_nd_root_iff _ hhd_lt rt hrt_mem).mpr
              (Relation.EqvGen.trans _ nd0 _ (h_Rsm0_to_R01 _ _ he0)
                ((h_nd_root_iff nd0 hnd0 rt hrt_mem).mp rfl))
          have hi_in_caps : i_nd0 ∈ capsOf rt := (h_cap_mem_iff rt hrt_mem i_nd0 hi_nd0).mpr hrt_hd
          rw [hc, List.mem_singleton] at hi_in_caps
          have hloop_eq' : sm0.loops.getD i_nd0 [] = sm1.loops.getD i1 [] := by
            rw [hi_in_caps]; exact hloop_eq
          let hd := (sm0.loops.getD i_nd0 []).headD 0
          have hnd0_in_hd : ι nd0 ∈ circleOfFlat crs' v0' (ι hd) :=
            (hBrV0.2.2.2.2.2.1 hd hhd_lt nd0 hnd0).mpr he0
          have hι_hd_lt : ι hd < 4 * crs'.length := by rw [hm_succ]; exact (hBridge.2.2.1 hd hhd_lt).1
          have hq_in_hd0 : q ∈ circleOfFlat crs' v0' (ι hd) :=
            (h_orb_eq_new v0' hv0'_len (ι hd) (ι nd0) hι_hd_lt hnd0_in_hd q).mp hq_in_nd0
          
          have hq_in_hd1 : q ∈ circleOfFlat crs' v1' (ι hd) := by
            rw [hBrV1.2.2.2.2.2.2.1 hd hhd_lt q hqm1]
            rcases (hBrV0.2.2.2.2.2.2.1 hd hhd_lt q hqm1).mp hq_in_hd0 with ⟨nd, hnd_kB, heqv_nd, hq_prev⟩ | ⟨nd, hge, hnd_lt, heqv_nd, hq_eq⟩
            · have hnd_lt : nd < nNodes := Nat.lt_add_right 4 hnd_kB
              have hrt_nd : vRoot.getD (nodeDisk nd) 0 = rt :=
                (h_nd_root_iff nd hnd_lt rt hrt_mem).mpr
                  (Relation.EqvGen.trans _ hd _ (Relation.EqvGen.symm _ _ (h_Rsm0_to_R01 _ _ heqv_nd))
                    ((h_nd_root_iff hd hhd_lt rt hrt_mem).mp hrt_hd))
              have hnot_act_nd : ¬ActPort0 (ι nd) := fun h => hrt_ne (hrt_nd.symm.trans ((h_act_node_iff nd hnd_lt).mpr h))
              have hι_eq : ι nd = cpucSubPortOfArc crs (bPrev.getD nd 0) := by
                unfold ι cpucUstNodePort; rw [if_pos hnd_kB]
              have hι_nd_m : ι nd < 4 * m := by
                rw [hι_eq]
                exact (hOrbPrev.2.2.2.2.1 _ ((h_bIdxOf_spec.2 nd hnd_kB).1)).1
              have hfix_nd : sigmaArcFlat crs (ι nd) = ι nd :=
                (hOrbPrev.2.2.2.1 (ι nd) hι_nd_m).2.2.2.1.mpr
                  (by rw [hι_eq, (hOrbPrev.2.2.2.2.1 _ ((h_bIdxOf_spec.2 nd hnd_kB).1)).2.1]
                      exact (h_bIdxOf_spec.2 nd hnd_kB).1)
              have hnp0_nd : ι nd ∉ circleOfFlat crs v0 p0 := by
                intro h0
                have ho0_nd : cpucIsOpenOrbit crs v0 p0 = true :=
                  (h_open_true_iff _ _ _).mpr ⟨ι nd, h0, hfix_nd⟩
                obtain ⟨_, hnd0_lt, _, _, heq_p, heq_n⟩ := (h_open_pj_node p0 (Or.inl rfl)).2 ho0_nd
                exact hnot_act_nd (Or.inl ((heq_n (ι nd)).mpr (hBrV0.2.2.2.2.1 _ hnd0_lt (ι nd) ((heq_p (ι nd)).mp h0))))
              have hnp2_nd : ι nd ∉ circleOfFlat crs v0 p2 := by
                intro h2
                have ho2_nd : cpucIsOpenOrbit crs v0 p2 = true :=
                  (h_open_true_iff _ _ _).mpr ⟨ι nd, h2, hfix_nd⟩
                obtain ⟨_, hnd2_lt, _, _, heq_p, heq_n⟩ := (h_open_pj_node p2 (Or.inr rfl)).2 ho2_nd
                exact hnot_act_nd (Or.inr ((heq_n (ι nd)).mpr (hBrV0.2.2.2.2.1 _ hnd2_lt (ι nd) ((heq_p (ι nd)).mp h2))))
              have hq_v1 : q ∈ circleOfFlat crs v1 (ι nd) := by
                rw [hv1_eq]; exact (hSgPrev.1 (ι nd) hι_nd_m hnp0_nd hnp2_nd q).mpr hq_prev
              have hnd_in_i0 : nd ∈ sm0.loops.getD i_nd0 [] := (heqv_i nd hnd_lt).mpr heqv_nd
              have hnd_in_i1 : nd ∈ sm1.loops.getD i1 [] := by rw [← hloop_eq']; exact hnd_in_i0
              have heqv_nd1 := ((hBrV1.2.2.2.2.2.2.2.1 i1 hi1).2.2.2.2.1 nd hnd_lt).mp hnd_in_i1
              dsimp only [hd]; rw [hloop_eq']
              exact Or.inl ⟨nd, hnd_kB, heqv_nd1, hq_v1⟩
            · have hnd_in_i0 : nd ∈ sm0.loops.getD i_nd0 [] := (heqv_i nd hnd_lt).mpr heqv_nd
              have hnd_in_i1 : nd ∈ sm1.loops.getD i1 [] := by rw [← hloop_eq']; exact hnd_in_i0
              have heqv_nd1 := ((hBrV1.2.2.2.2.2.2.2.1 i1 hi1).2.2.2.2.1 nd hnd_lt).mp hnd_in_i1
              dsimp only [hd]; rw [hloop_eq']
              exact Or.inr ⟨nd, hge, hnd_lt, heqv_nd1, hq_eq⟩
          have hf0q : f0'.getD q false = khTestBit b0 i0 := by
            rw [← hi_in_caps]; exact hExtL0 i_nd0 hi_nd0 q hq_in_hd0
          have hin1_q : q ∈ circleOfFlat crs' v1' (ι ((sm1.loops.getD i1 []).headD 0)) := by
            rw [← hloop_eq']; exact hq_in_hd1
          have hf1q : f1'.getD q false = khTestBit b1 i1 := hExtL1 i1 hi1 q hin1_q
          rw [hf0q, hf1q]
          exact (hpass rt hrt_mem hrt_ne i0 (by rw [hc]; exact List.mem_cons_self)
            i1 (by rw [hu]; exact List.mem_cons_self)).symm
        · exfalso
          obtain ⟨i_nd0, hi_nd0, hnd0_in_loop⟩ := (hBrV0.2.2.2.2.2.2.2.2.2.1 nd0 hnd0).1.mp hnd0_cl
          obtain ⟨hne_i, _, hmem_i, _, heqv_i, _⟩ := hBrV0.2.2.2.2.2.2.2.1 i_nd0 hi_nd0
          have hhd_lt : (sm0.loops.getD i_nd0 []).headD 0 < nNodes := (hmem_i _ (h_headD_mem _ hne_i)).1
          have he0 := (heqv_i nd0 hnd0).mp hnd0_in_loop
          have hrt_hd : vRoot.getD (nodeDisk ((sm0.loops.getD i_nd0 []).headD 0)) 0 = rt :=
            (h_nd_root_iff _ hhd_lt rt hrt_mem).mpr
              (Relation.EqvGen.trans _ nd0 _ (h_Rsm0_to_R01 _ _ he0)
                ((h_nd_root_iff nd0 hnd0 rt hrt_mem).mp rfl))
          have hi_in_caps : i_nd0 ∈ capsOf rt := (h_cap_mem_iff rt hrt_mem i_nd0 hi_nd0).mpr hrt_hd
          rw [hc] at hi_in_caps; cases hi_in_caps
    · intro hAg rt hrt hrt_ne i0 hi0_in i1 hi1_in
      rcases (h_passive_full rt hrt hrt_ne).1 with ⟨i0', hi0', i1', hi1', hc, hu, _, hloop_eq⟩ | ⟨_, _, hc, _, _⟩
      · rw [hc, List.mem_singleton] at hi0_in
        rw [hu, List.mem_singleton] at hi1_in
        let hd := (sm0.loops.getD i0' []).headD 0
        obtain ⟨hne0, _, hmem0, _, _, hhd_cl⟩ := hBrV0.2.2.2.2.2.2.2.1 i0' hi0'
        have hhd_lt : hd < nNodes := (hmem0 hd (h_headD_mem _ hne0)).1
        have hι_lt : ι hd < 4 * crs'.length := by rw [hm_succ]; exact (hBridge.2.2.1 hd hhd_lt).1
        have hrt_hd : vRoot.getD (nodeDisk hd) 0 = rt :=
          (h_cap_mem_iff rt hrt i0' hi0').mp (by rw [hc]; exact List.mem_cons_self)
        have hnot_act : ¬ActPort0 (ι hd) := fun h => hrt_ne (hrt_hd.symm.trans ((h_act_node_iff hd hhd_lt).mpr h))
        have hnp0' : ι hd ∉ circleOfFlat crs' v0' p0 := fun h => hnot_act (Or.inl h)
        have hnp2' : ι hd ∉ circleOfFlat crs' v0' p2 := fun h => hnot_act (Or.inr h)
        have hself0 : ι hd ∈ circleOfFlat crs' v0' (ι hd) := (hOrbNewV0.1 (ι hd) hι_lt).2.2.2.2.1
        have hself1 : ι hd ∈ circleOfFlat crs' v1' (ι hd) := (hOrbNewV1.1 (ι hd) hι_lt).2.2.2.2.1
        have hin1_hd : ι hd ∈ circleOfFlat crs' v1' (ι ((sm1.loops.getD i1' []).headD 0)) := by
          rw [← hloop_eq]; exact hself1
        have hf0_hd : f0'.getD (ι hd) false = khTestBit b0 i0' := hExtL0 i0' hi0' (ι hd) hself0
        have hf1_hd : f1'.getD (ι hd) false = khTestBit b1 i1' := hExtL1 i1' hi1' (ι hd) hin1_hd
        have hEq := hAg (ι hd) hι_lt hhd_cl hnp0' hnp2'
        rw [hf0_hd, hf1_hd] at hEq
        rw [hi0_in, hi1_in]
        exact hEq.symm
      · rw [hc] at hi0_in; cases hi0_in

  
  have hEuler_all : ∀ rt ∈ roots,
      2 + (edges.filter (fun e => Nat.beq (vRoot.getD e 0) rt)).length =
        (outsOf rt).length + ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) rt)).length := by
    intro rt hrt
    by_cases hrr : rt = r_act
    · rw [hrr]; exact h_act_outs_and_euler.2
    · exact (h_passive_full rt hrt hrr).2

  have hPassShape_all : ∀ rt ∈ roots, rt ≠ r_act →
      (∃ i0 < nL0, ∃ i1 < nL1, capsOf rt = [i0] ∧ cupsOf rt = [i1] ∧ outsOf rt = []) ∨
      (∃ idx < nOut, capsOf rt = [] ∧ cupsOf rt = [] ∧ outsOf rt = [idx]) := by
    intro rt hrt hrr
    rcases (h_passive_full rt hrt hrr).1 with ⟨i0, hi0, i1, hi1, hc, hu, ho, _⟩ | h2
    · exact Or.inl ⟨i0, hi0, i1, hi1, hc, hu, ho⟩
    · exact Or.inr h2

  have hActOutShape_all : outsOf r_act = [] ∨ ∃ k_out < nOut, outsOf r_act = [k_out] := by
    by_cases hOpen' : o0' = true ∨ o2' = true
    · obtain ⟨hk_out, ho_eq⟩ := h_act_outs_and_euler.1.2 hOpen'
      exact Or.inr ⟨_, hk_out, ho_eq⟩
    · have ho0_f : o0' = false := Bool.eq_false_iff.mpr (fun h => hOpen' (Or.inl h))
      have ho2_f : o2' = false := Bool.eq_false_iff.mpr (fun h => hOpen' (Or.inr h))
      exact Or.inl (h_act_outs_and_euler.1.1 ⟨ho0_f, ho2_f⟩)

  let actOk : Prop :=
    (outsOf r_act = [] → dOld + eNew = 1 ∧ outM = 0) ∧
    (∀ k_out, outsOf r_act = [k_out] →
      dOld + eNew ≤ 1 ∧ outM = (if dOld + eNew = 1 then 1 <<< k_out else 0))

  let wSum_raw : ℚ := (((chdPsHorizFold nF 2 nL0 nL1 vRoot
    ((List.range (nF + 2 + nL0 + nL1)).filter (fun rt => Nat.beq (vRoot.getD rt rt) rt))
    edges outRoots (if dOld = 1 then 1 <<< k_prev else 0)).filter
    (fun qd => Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
    (fun qd => (qd.2.2.2 : ℚ))).sum

  have hwSum_eval : (passOk ∧ actOk → wSum_raw = 1) ∧ (¬(passOk ∧ actOk) → wSum_raw = 0) :=
    h_deloop_fold_eval nF nL0 nL1 nOut vRoot edges outRoots
      k_prev dOld b0 b1 outM hk_prev hdOld hb0 hb1 houtM' houtLen hvRoot_in hout_lt
      hEuler_all hPassShape_all hActOutShape_all
  obtain ⟨hwSum_1, hwSum_0⟩ := hwSum_eval

  
  dsimp only [wSum, roots, nVerts, maskF] at hLHS_open
  change horizAttachMap bPrev c res M0 M1 g_r b0 b1 outM = (sgn : ℚ) * wSum_raw at hLHS_open
  rw [hLHS_open]
  have hDotNewFinal := hDotNew v0' f0' v1' f1' r outM hLbl0' hLbl1' hr' hv0'_r_false hv1'_eq
  by_cases hAgNew : CpucUstPassiveAgree crs' v0' f0' f1' r
  · have hpass : passOk := h_passOk_iff.mpr hAgNew
    by_cases hOpen' : o0' = true ∨ o2' = true
    · obtain ⟨hk_out, ho_act_eq⟩ := h_act_outs_and_euler.1.2 hOpen'
      let a_new := if o0' then cpucOrbitBdryArc crs' v0' p0 else cpucOrbitBdryArc crs' v0' p2
      let k_out := khCycleIdxOfPt cOut a_new
      have hRHS := (hDotNewFinal.2.2 hAgNew hOpen').2.2.2
      rw [h_take_crs, h_take_v0, ← hmNew0, ← hmNew1] at hRHS
      change cpucSubEdgeCoeff crs' v0' f0' v1' f1' r outM =
        if dNew ≤ 1 ∧ outM = (if dNew = 1 then 1 <<< k_out else 0) then sgn else 0 at hRHS
      rw [hRHS]
      by_cases hcond : dNew ≤ 1 ∧ outM = (if dNew = 1 then 1 <<< k_out else 0)
      · have hact : actOk := by
          refine ⟨?_, ?_⟩
          · intro hnil; rw [ho_act_eq] at hnil; cases hnil
          · intro k hk
            have hk_eq : k = k_out := List.singleton_inj.mp (hk.symm.trans ho_act_eq)
            rw [hk_eq, h_dot_add]
            exact hcond
        rw [hwSum_1 ⟨hpass, hact⟩, mul_one, if_pos hcond]
      · have hnact : ¬(passOk ∧ actOk) := by
          rintro ⟨_, hact⟩
          have h := hact.2 k_out ho_act_eq
          rw [h_dot_add] at h
          exact hcond h
        rw [hwSum_0 hnact, mul_zero, if_neg hcond, Int.cast_zero]
    · have ho0_f : o0' = false := Bool.eq_false_iff.mpr (fun h => hOpen' (Or.inl h))
      have ho2_f : o2' = false := Bool.eq_false_iff.mpr (fun h => hOpen' (Or.inr h))
      have ho_act_nil := h_act_outs_and_euler.1.1 ⟨ho0_f, ho2_f⟩
      have hRHS := hDotNewFinal.2.1 hAgNew ho0_f ho2_f
      rw [h_take_crs, h_take_v0] at hRHS
      change cpucSubEdgeCoeff crs' v0' f0' v1' f1' r outM =
        if dNew = 1 ∧ outM = 0 then sgn else 0 at hRHS
      rw [hRHS]
      by_cases hcond : dNew = 1 ∧ outM = 0
      · have hact : actOk := by
          refine ⟨?_, ?_⟩
          · intro _; rw [h_dot_add]; exact hcond
          · intro _ hk; rw [ho_act_nil] at hk; cases hk
        rw [hwSum_1 ⟨hpass, hact⟩, mul_one, if_pos hcond]
      · have hnact : ¬(passOk ∧ actOk) := by
          rintro ⟨_, hact⟩
          have h := hact.1 ho_act_nil
          rw [h_dot_add] at h
          exact hcond h
        rw [hwSum_0 hnact, mul_zero, if_neg hcond, Int.cast_zero]
  · have hnpass : ¬passOk := fun h => hAgNew (h_passOk_iff.mp h)
    have hRHS := hDotNewFinal.1 hAgNew
    rw [hwSum_0 (fun h => hnpass h.1), mul_zero, hRHS, Int.cast_zero]


theorem cpuc_ust_smoothing_and_horiz_frob_step : TrieAndFracSpec → UfForestSpec → BipartiteCobordismSpec →
      ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool),
        IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
        CpucUstOrbitSpec crs cs →
        CpucUstOrbitSpec (crs ++ [c]) (cs ++ [s]) →
        CpucUstSurgerySpec crs →
        CpucUstSurgerySpec (crs ++ [c]) →
        CpucUstHorizFrobStepSpec crs c :=
by
  intro hTF hUF hCob crs cs c s hSub hOrbPrev hOrbNew hSurgPrev hSurgNew
  have hSubPrev : IsSubCheckerboard crs cs :=
    (hCob.2.2.2 crs cs c s hSub).1
  have hMG : MatchingGenusSpec := jacques_perm_genus_and_matching_cycles
  have hBridge : CpucUstSmoothBridgeSpec crs c :=
    cpuc_ust_shf_port_and_smoothing_bridge hCob hMG crs cs c s hSub hOrbPrev hOrbNew
  obtain ⟨hExt, hDotAll⟩ :=
    cpuc_ust_shf_label_bijection_and_dot_law hTF hCob hMG crs cs c s hSub hOrbPrev hOrbNew hBridge
  have hDotPrev : CpucUstDotLawSpec crs :=
    hDotAll crs cs hSubPrev hOrbPrev hSurgPrev
  have hDotNew : CpucUstDotLawSpec (crs ++ [c]) :=
    hDotAll (crs ++ [c]) (cs ++ [s]) hSub hOrbNew hSurgNew
  refine ⟨cpucUstExtLabel crs c, cpucUstProjBits crs c, ?_, hExt.2, ?_, ?_, ?_⟩
  · intro v f_prev res bits hLbl _ hBits
    obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hExt.1 v f_prev res bits hLbl hBits
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · exact cpuc_ust_shf_horiz_attach_step hTF hUF hCob hMG crs cs c s
      hSub hOrbPrev hOrbNew hSurgPrev hSurgNew hBridge hExt hDotPrev hDotNew
  · exact cpuc_ust_shf_new_saddle_step hTF hUF hCob hMG crs cs c s
      hSub hOrbPrev hOrbNew hSurgNew hBridge hExt hDotNew
  · intro v0 f0_prev v1 f1_prev b0 b1 outM r _
    unfold cpucSubEdgeCoeff
    dsimp only
    by_cases hcond :
        (!(r < (crs ++ [c]).length) || (v0 ++ [true]).getD r false ||
          !(v1 ++ [false] == (v0 ++ [true]).set r true)) = true
    · rw [if_pos hcond]
    · exfalso
      have hcondF :
          (!(r < (crs ++ [c]).length) || (v0 ++ [true]).getD r false ||
            !(v1 ++ [false] == (v0 ++ [true]).set r true)) = false :=
        Bool.eq_false_iff.mpr hcond
      obtain ⟨_, hnotBeq⟩ := Bool.or_eq_false_iff.mp hcondF
      have hBeq : (v1 ++ [false] == (v0 ++ [true]).set r true) = true := by
        simpa using hnotBeq
      have hEq : v1 ++ [false] = (v0 ++ [true]).set r true := beq_iff_eq.mp hBeq
      have hLenEq : v1.length = v0.length := by
        have hL := congrArg List.length hEq
        simp only [List.length_append, List.length_singleton, List.length_set] at hL
        omega
      have hGetEq := congrArg (fun l : List Bool => l.getD v0.length false) hEq
      have hLHS : (v1 ++ [false]).getD v0.length false = false := by
        rw [List.getD_append_right v1 [false] false v0.length (le_of_eq hLenEq),
            hLenEq, Nat.sub_self]
        rfl
      have hRHS : ((v0 ++ [true]).set r true).getD v0.length false = true := by
        have huLen : v0.length < (v0 ++ [true]).length := by simp
        have huGet : (v0 ++ [true]).getD v0.length false = true := by
          rw [List.getD_append_right v0 [true] false v0.length (le_refl _), Nat.sub_self]
          rfl
        rw [List.getD_eq_getElem?_getD] at huGet ⊢
        rw [List.getElem?_set]
        by_cases hr : r = v0.length
        · subst hr
          rw [if_pos rfl, if_pos huLen]
          rfl
        · rw [if_neg hr]
          exact huGet
      rw [hLHS, hRHS] at hGetEq
      exact Bool.false_ne_true hGetEq


theorem cpuc_unreduced_subtangle_characterization : TrieAndFracSpec → UfForestSpec → BipartiteCobordismSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool),
      IsSubCheckerboard crs cs →
      CpucUnreducedSpec crs (subFrontierCol crs cs) :=
by
  intro hTF hUF hCob
  have hIntEq : ∀ a b : ℤ, khIntEq a b = true ↔ a = b :=
    hTF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h_int_sum_cast : ∀ zs : List ℤ, ((zs.sum : ℤ) : ℚ) = (zs.map (fun z : ℤ => (z : ℚ))).sum := by
    intro zs
    induction zs with
    | nil => simp
    | cons z zs ih => simp [ih]
  have h_horiz_sum : ∀ (B : List ℕ) (c : Crossing) (res : Bool) (M0 M1 : KhMatching)
      (f : ℕ → ℚ) (g : ℕ → ℕ → ℚ) (m b0 b1 outM : ℕ),
      (∀ mF < 1 <<< (khCyclesOfMatchings M0 M1).length,
        f mF = ((List.range m).map (fun r => g r mF)).sum) →
      horizAttachMap B c res M0 M1 f b0 b1 outM =
        ((List.range m).map (fun r => horizAttachMap B c res M0 M1 (g r) b0 b1 outM)).sum := by
    intro B c res M0 M1 f g m b0 b1 outM hfg
    have h_congr : horizAttachMap B c res M0 M1 f b0 b1 outM =
        horizAttachMap B c res M0 M1 (fun mF => ((List.range m).map (fun r => g r mF)).sum) b0 b1 outM := by
      unfold horizAttachMap
      dsimp only
      congr 1
      apply List.map_congr_left
      intro mF hmF
      rw [hfg mF (List.mem_range.mp hmF)]
    rw [h_congr]
    clear h_congr hfg
    induction m with
    | zero =>
        simp only [List.range_zero, List.map_nil, List.sum_nil, horizAttachMap, zero_mul]
        rw [List.map_const']
        simp
    | succ k ih =>
        simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        unfold horizAttachMap at ih ⊢
        dsimp only at ih ⊢
        have h_split : ∀ mF : ℕ, ∀ w : ℚ,
            (((List.range k).map (fun r => g r mF)).sum + g k mF) * w =
              ((List.range k).map (fun r => g r mF)).sum * w + g k mF * w :=
          fun _ _ => add_mul _ _ _
        simp only [h_split, List.sum_map_add]
        rw [ih]
  have h_empty_objs_len : ∀ h : ℤ,
      0 < (khGetObjs khEmptyTangle h).length → h = 0 := by
    intro h hpos
    unfold khGetObjs khEmptyTangle at hpos
    dsimp only [List.find?] at hpos
    cases hEq : khIntEq 0 h
    · simp [hEq] at hpos
    · exact ((hIntEq 0 h).mp hEq).symm
  have h_empty_diff : ∀ h : ℤ, khGetDiff khEmptyTangle h = [] := by
    intro h
    unfold khGetDiff khEmptyTangle
    dsimp only [List.find?]
    cases khIntEq 0 h <;> rfl
  have hMain : ∀ (crs : PlanarDiagram) (cs : List Bool),
      IsSubCheckerboard crs cs →
      let m := crs.length
      let B := subFrontier crs
      let col := subFrontierCol crs cs
      let U := khScanUnreduced crs
      ValidTangleComplex B col U ∧
      ∃ (objOf : ℤ → ℕ → List Bool × List Bool) (idxOf : List Bool × List Bool → ℕ),
        (∀ (h : ℤ) (idx : ℕ), idx < (khGetObjs U h).length →
          let vf := objOf h idx
          IsCpucSubLabeling crs vf.1 vf.2 ∧
          leeHomGrading crs vf.1 = h ∧
          idxOf vf = idx ∧
          (khGetObjs U h).getD idx ([], 0) = (cpucSubMatching crs vf.1, cpucSubQ crs vf.1 vf.2)) ∧
        (∀ v f : List Bool, IsCpucSubLabeling crs v f →
          let h := leeHomGrading crs v
          idxOf (v, f) < (khGetObjs U h).length ∧
          objOf h (idxOf (v, f)) = (v, f)) ∧
        (∀ (h : ℤ) (sIdx tIdx mMask : ℕ),
          sIdx < (khGetObjs U h).length →
          tIdx < (khGetObjs U (h + 1)).length →
          let vf0 := objOf h sIdx
          let vf1 := objOf (h + 1) tIdx
          let M0 := cpucSubMatching crs vf0.1
          let M1 := cpucSubMatching crs vf1.1
          tangleDiffEntry U h sIdx tIdx mMask =
            if mMask < (1 <<< (khCyclesOfMatchings M0 M1).length) then
              (((List.range m).map (fun r =>
                cpucSubEdgeCoeff crs vf0.1 vf0.2 vf1.1 vf1.2 r mMask)).sum : ℚ)
            else 0) := by
    intro crs
    induction crs using List.reverseRecOn with
    | nil =>
        intro cs hSub
        have hSubFr : subFrontier [] = [] := rfl
        have hScan0 : khScanUnreduced [] = khEmptyTangle := rfl
        have hBip0 : IsBipartiteFrontier (subFrontier []) (subFrontierCol [] cs) :=
          hCob.2.1 [] cs hSub
        have hVal0 : ValidTangleComplex (subFrontier []) (subFrontierCol [] cs) (khScanUnreduced []) := by
          rw [hScan0]
          refine ⟨rfl, hBip0, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
          · intro d hd
            simp only [khEmptyTangle, List.mem_singleton] at hd
            subst hd
            simp
          · intro h obj hobj
            unfold khGetObjs khEmptyTangle at hobj
            dsimp only [List.find?] at hobj
            cases hEq : khIntEq 0 h
            · simp [hEq] at hobj
            · simp only [hEq, List.mem_singleton] at hobj
              subst hobj
              refine ⟨rfl, rfl, ?_⟩
              intro p hp
              cases hp
          · intro h
            rw [h_empty_diff h]
            refine ⟨List.nodup_nil, ?_, ?_⟩
            · intro e he
              cases he
            · intro i hi k hk mMask
              have hh0 : h = 0 := h_empty_objs_len h (by omega)
              have hh2 : h + 2 = 0 := h_empty_objs_len (h + 2) (by omega)
              omega
        refine ⟨hVal0, fun _ _ => ([], []), fun _ => 0, ?_, ?_, ?_⟩
        · intro h idx hidx
          rw [hScan0] at hidx ⊢
          have hh0 : h = 0 := h_empty_objs_len h (by omega)
          subst hh0
          have hlen0 : (khGetObjs khEmptyTangle 0).length = 1 := rfl
          have hidx0 : idx = 0 := by omega
          subst hidx0
          refine ⟨⟨rfl, rfl, ?_, ?_⟩, rfl, rfl, rfl⟩
          · intro p hp; simp at hp
          · intro p hp; simp at hp
        · intro v f hLbl
          rcases hLbl with ⟨hv, hf, _, _⟩
          simp only [List.length_nil] at hv hf
          have hv0 : v = [] := List.eq_nil_of_length_eq_zero hv
          have hf0 : f = [] := List.eq_nil_of_length_eq_zero hf
          subst hv0; subst hf0
          exact ⟨by decide, rfl⟩
        · intro h sIdx tIdx mMask hsIdx htIdx
          rw [hScan0] at hsIdx htIdx
          have hh0 : h = 0 := h_empty_objs_len h (by omega)
          have hh1 : h + 1 = 0 := h_empty_objs_len (h + 1) (by omega)
          omega
    | append_singleton crs_prev c ih =>
        intro cs hSub
        let m := crs_prev.length
        let crs' := crs_prev ++ [c]
        have h_cs_split : ∃ (cs_prev : List Bool) (s : Bool),
            cs = cs_prev ++ [s] ∧ cs_prev.length = m := by
          rcases hrev : cs.reverse with _ | ⟨s, rev⟩
          · have hlen := congrArg List.length hrev
            simp [hSub.1] at hlen
          · refine ⟨rev.reverse, s, ?_, ?_⟩
            · have h1 := congrArg List.reverse hrev
              simpa using h1
            · have hlen := congrArg List.length hrev
              simp [hSub.1, m] at hlen
              simp only [List.length_reverse]
              omega
        obtain ⟨cs_prev, s, rfl, _⟩ := h_cs_split
        have hSubPrev : IsSubCheckerboard crs_prev cs_prev :=
          (hCob.2.2.2 crs_prev cs_prev c s hSub).1
        obtain ⟨hValPrev, objOf_prev, idxOf_prev, hIH1, hIH2, hIH3⟩ := ih cs_prev hSubPrev
        let U_prev := khScanUnreduced crs_prev
        let U' := khAttachUnreducedStep U_prev c none
        have hScanStep : khScanUnreduced (crs_prev ++ [c]) = U' := by
          unfold khScanUnreduced U' U_prev
          rw [List.foldl_append]
          rfl
        rw [hScanStep]
        have hMat := cpuc_ust_attach_matrix_step hTF hCob crs_prev cs_prev c s U_prev hSub hValPrev
        obtain ⟨hValNew, stepUnpack, stepPack, hMat1, hMat2, hMat3⟩ := hMat
        have hOrbPrev := cpuc_ust_orbit_and_matching_spec crs_prev cs_prev hSubPrev
        have hOrbNew := cpuc_ust_orbit_and_matching_spec (crs_prev ++ [c]) (cs_prev ++ [s]) hSub
        have hSurgPrev := cpuc_ust_saddle_surgery_spec crs_prev cs_prev hSubPrev hOrbPrev
        have hSurgNew := cpuc_ust_saddle_surgery_spec (crs_prev ++ [c]) (cs_prev ++ [s]) hSub hOrbNew
        obtain ⟨extLabel, projBits, hFrob1, hFrob2, hFrob3, hFrob4, hFrob5⟩ :=
          cpuc_ust_smoothing_and_horiz_frob_step hTF hUF hCob crs_prev cs_prev c s
            hSub hOrbPrev hOrbNew hSurgPrev hSurgNew
        let bPrev := subFrontier crs_prev
        let bNew := subFrontier (crs_prev ++ [c])
        let isPos := c.2.2.2.2
        let h0 : ℤ := if isPos then 0 else -1
        let q0 : ℤ := if isPos then 1 else -2
        let h1 : ℤ := if isPos then 1 else 0
        let q1 : ℤ := if isPos then 2 else -1
        let objOf' : ℤ → ℕ → List Bool × List Bool := fun nh nidx =>
          let rib := stepUnpack nh nidx
          let res := rib.1
          let idx := rib.2.1
          let bits := rib.2.2
          let h := if res then nh - h1 else nh - h0
          let vf := objOf_prev h idx
          (vf.1 ++ [res], extLabel vf.1 vf.2 res bits)
        let idxOf' : List Bool × List Bool → ℕ := fun vf' =>
          let v := vf'.1.take m
          let res := vf'.1.getD m false
          let f_prev := cpucUstProjSubLabel crs_prev v vf'.2
          let bits := projBits vf'.1 vf'.2
          stepPack (leeHomGrading crs_prev v) res (idxOf_prev (v, f_prev)) bits
        have hObjOf'_spec : ∀ (nh : ℤ) (nidx : ℕ), nidx < (khGetObjs U' nh).length →
            let vf := objOf' nh nidx
            IsCpucSubLabeling (crs_prev ++ [c]) vf.1 vf.2 ∧
            leeHomGrading (crs_prev ++ [c]) vf.1 = nh ∧
            idxOf' vf = nidx ∧
            (khGetObjs U' nh).getD nidx ([], 0) =
              (cpucSubMatching (crs_prev ++ [c]) vf.1, cpucSubQ (crs_prev ++ [c]) vf.1 vf.2) := by
          intro nh nidx hnidx
          obtain ⟨hIdxLt, hBitsLt, hPackEq, hGetDEq⟩ := hMat1 nh nidx hnidx
          let rib := stepUnpack nh nidx
          let res := rib.1
          let idx := rib.2.1
          let bits := rib.2.2
          let h := if res then nh - h1 else nh - h0
          let dq := if res then q1 else q0
          obtain ⟨hLblPrev, hHomPrev, hIdxPrev, hObjPrevEq⟩ := hIH1 h idx hIdxLt
          let vf_prev := objOf_prev h idx
          have hObj1 : ((khGetObjs U_prev h).getD idx ([], 0)).1 = cpucSubMatching crs_prev vf_prev.1 :=
            congrArg Prod.fst hObjPrevEq
          have hObj2 : ((khGetObjs U_prev h).getD idx ([], 0)).2 = cpucSubQ crs_prev vf_prev.1 vf_prev.2 :=
            congrArg Prod.snd hObjPrevEq
          have hBitsLt' : bits < 1 <<< (khSmoothCrossing bPrev (cpucSubMatching crs_prev vf_prev.1) c res).loops.length := by
            dsimp only [bPrev]
            rw [← hObj1]
            exact hBitsLt
          obtain ⟨hLblNew, hHomNew, hMNew, hQNew, hProjF, hProjB⟩ :=
            hFrob1 vf_prev.1 vf_prev.2 res bits hLblPrev hBitsLt'
          have hvLen : vf_prev.1.length = m := hLblPrev.1
          have hTake : (vf_prev.1 ++ [res]).take m = vf_prev.1 := by
            rw [List.take_append_of_le_length (le_of_eq hvLen.symm), ← hvLen, List.take_length]
          have hGetDm : (vf_prev.1 ++ [res]).getD m false = res := by
            rw [List.getD_append_right vf_prev.1 [res] false m (le_of_eq hvLen)]
            simp [hvLen]
          have hHomEq : leeHomGrading (crs_prev ++ [c]) (vf_prev.1 ++ [res]) = nh := by
            rw [hHomNew, hHomPrev]
            by_cases hres : res = true <;> by_cases hpos : c.2.2.2.2 = true <;>
              simp [h, h0, h1, isPos, hres, hpos] <;> omega
          refine ⟨hLblNew, hHomEq, ?_, ?_⟩
          · dsimp only [idxOf', objOf']
            change stepPack (leeHomGrading crs_prev ((vf_prev.1 ++ [res]).take m))
              ((vf_prev.1 ++ [res]).getD m false)
              (idxOf_prev ((vf_prev.1 ++ [res]).take m,
                cpucUstProjSubLabel crs_prev ((vf_prev.1 ++ [res]).take m)
                  (extLabel vf_prev.1 vf_prev.2 res bits)))
              (projBits (vf_prev.1 ++ [res]) (extLabel vf_prev.1 vf_prev.2 res bits)) = nidx
            rw [hTake, hGetDm, hProjF, hProjB, hHomPrev, hIdxPrev]
            exact hPackEq
          · rw [hGetDEq, hObj1, hObj2, hMNew, ← hQNew]
        refine ⟨hValNew, objOf', idxOf', hObjOf'_spec, ?_, ?_⟩
        · intro v' f' hLbl'
          obtain ⟨hv'Eq, hLblPrev, hBitsLt, hExtEq⟩ := hFrob2 v' f' hLbl'
          let v := v'.take m
          let res := v'.getD m false
          let f_prev := cpucUstProjSubLabel crs_prev v f'
          let bits := projBits v' f'
          let h := leeHomGrading crs_prev v
          let idx := idxOf_prev (v, f_prev)
          obtain ⟨hIdxLt, hObjInv⟩ := hIH2 v f_prev hLblPrev
          obtain ⟨_, _, _, hObjPrevEq⟩ := hIH1 h idx hIdxLt
          have hObj1 : ((khGetObjs U_prev h).getD idx ([], 0)).1 = cpucSubMatching crs_prev v := by
            have := congrArg Prod.fst hObjPrevEq
            rw [hObjInv] at this
            exact this
          have hBitsLt' : bits < 1 <<< (khSmoothCrossing bPrev ((khGetObjs U_prev h).getD idx ([], 0)).1 c res).loops.length := by
            rw [hObj1]
            exact hBitsLt
          obtain ⟨hPackLt, hUnpackEq⟩ := hMat2 h res idx bits hIdxLt hBitsLt'
          obtain ⟨_, hHomNew, _, _, _, _⟩ := hFrob1 v f_prev res bits hLblPrev hBitsLt
          have hNhEq : leeHomGrading (crs_prev ++ [c]) v' = h + (if res then h1 else h0) := by
            conv_lhs => rw [hv'Eq]
            exact hHomNew
          rw [hNhEq]
          refine ⟨hPackLt, ?_⟩
          dsimp only [objOf', idxOf']
          change (let rib := stepUnpack (h + if res then h1 else h0) (stepPack h res idx bits)
            let vf := objOf_prev (if rib.1 then (h + if res then h1 else h0) - h1
              else (h + if res then h1 else h0) - h0) rib.2.1
            (vf.1 ++ [rib.1], extLabel vf.1 vf.2 rib.1 rib.2.2)) = (v', f')
          rw [hUnpackEq]
          have hSubEq : (if res then (h + if res then h1 else h0) - h1
              else (h + if res then h1 else h0) - h0) = h := by
            by_cases hres : res = true <;> simp [hres]
          dsimp only
          rw [hSubEq, hObjInv, ← hv'Eq, hExtEq]
        · intro nh ns nt mMask hns hnt vf0' vf1' M0' M1'
          by_cases hmMask : mMask < 1 <<< (khCyclesOfMatchings M0' M1').length
          · rw [if_pos hmMask]
            have hEntry := hMat3 nh ns nt mMask hns hnt
            let rib0 := stepUnpack nh ns
            let rib1 := stepUnpack (nh + 1) nt
            let res0 := rib0.1
            let idx0 := rib0.2.1
            let b0 := rib0.2.2
            let res1 := rib1.1
            let idx1 := rib1.2.1
            let b1 := rib1.2.2
            let hs := if res0 then nh - h1 else nh - h0
            let ht := if res1 then (nh + 1) - h1 else (nh + 1) - h0
            obtain ⟨hIdx0Lt, hB0Lt, _, _⟩ := hMat1 nh ns hns
            obtain ⟨hIdx1Lt, hB1Lt, _, _⟩ := hMat1 (nh + 1) nt hnt
            obtain ⟨hLbl0, hHom0, hIdxOf0, hObj0Eq⟩ := hIH1 hs idx0 hIdx0Lt
            obtain ⟨hLbl1, hHom1, hIdxOf1, hObj1Eq⟩ := hIH1 ht idx1 hIdx1Lt
            let v0 := (objOf_prev hs idx0).1
            let f0_prev := (objOf_prev hs idx0).2
            let v1 := (objOf_prev ht idx1).1
            let f1_prev := (objOf_prev ht idx1).2
            have hM0Eq : ((khGetObjs U_prev hs).getD idx0 ([], 0)).1 = cpucSubMatching crs_prev v0 :=
              congrArg Prod.fst hObj0Eq
            have hM1Eq : ((khGetObjs U_prev ht).getD idx1 ([], 0)).1 = cpucSubMatching crs_prev v1 :=
              congrArg Prod.fst hObj1Eq
            have hB0Lt' : b0 < 1 <<< (khSmoothCrossing bPrev (cpucSubMatching crs_prev v0) c res0).loops.length := by
              dsimp only [bPrev]
              rw [← hM0Eq]
              exact hB0Lt
            have hB1Lt' : b1 < 1 <<< (khSmoothCrossing bPrev (cpucSubMatching crs_prev v1) c res1).loops.length := by
              dsimp only [bPrev]
              rw [← hM1Eq]
              exact hB1Lt
            have hLenSucc : (crs_prev ++ [c]).length = m + 1 := by simp [m]
            rw [hLenSucc, List.range_succ, List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton, Int.cast_add]
            change tangleDiffEntry U' nh ns nt mMask =
              (((List.range m).map (fun r =>
                cpucSubEdgeCoeff (crs_prev ++ [c]) (v0 ++ [res0]) (extLabel v0 f0_prev res0 b0)
                  (v1 ++ [res1]) (extLabel v1 f1_prev res1 b1) r mMask)).sum : ℚ) +
              (cpucSubEdgeCoeff (crs_prev ++ [c]) (v0 ++ [res0]) (extLabel v0 f0_prev res0 b0)
                (v1 ++ [res1]) (extLabel v1 f1_prev res1 b1) m mMask : ℚ)
            have hMatchEval : ∀ {α : Type} (x y : Bool) (ff tt ft tf : α),
                (match x, y with
                  | false, false => ff
                  | true, true => tt
                  | false, true => ft
                  | true, false => tf) =
                  if x = true then (if y = true then tt else tf) else (if y = true then ft else ff) := by
              intro α x y ff tt ft tf
              cases x <;> cases y <;> rfl
            rw [hEntry]
            rw [hM0Eq, hM1Eq]
            trans (if (stepUnpack nh ns).1 = true then
                if (stepUnpack (nh + 1) nt).1 = true then
                  horizAttachMap (subFrontier crs_prev) c true (cpucSubMatching crs_prev v0) (cpucSubMatching crs_prev v1)
                    (tangleDiffEntry U_prev
                      (if (stepUnpack nh ns).1 = true then nh - if c.2.2.2.2 = true then 1 else 0
                      else nh - if c.2.2.2.2 = true then 0 else -1)
                      (stepUnpack nh ns).2.1 (stepUnpack (nh + 1) nt).2.1)
                    (stepUnpack nh ns).2.2 (stepUnpack (nh + 1) nt).2.2 mMask
                else 0
              else
                if (stepUnpack (nh + 1) nt).1 = true then
                  if (stepUnpack nh ns).2.1 = (stepUnpack (nh + 1) nt).2.1 then
                    (if khIntEven
                        (if (stepUnpack nh ns).1 = true then nh - if c.2.2.2.2 = true then 1 else 0
                        else nh - if c.2.2.2.2 = true then 0 else -1) = true then 1 else -1) *
                      horizSaddleMap (subFrontier crs_prev) c (cpucSubMatching crs_prev v0)
                        (stepUnpack nh ns).2.2 (stepUnpack (nh + 1) nt).2.2 mMask
                  else 0
                else
                  horizAttachMap (subFrontier crs_prev) c false (cpucSubMatching crs_prev v0) (cpucSubMatching crs_prev v1)
                    (tangleDiffEntry U_prev
                      (if (stepUnpack nh ns).1 = true then nh - if c.2.2.2.2 = true then 1 else 0
                      else nh - if c.2.2.2.2 = true then 0 else -1)
                      (stepUnpack nh ns).2.1 (stepUnpack (nh + 1) nt).2.1)
                    (stepUnpack nh ns).2.2 (stepUnpack (nh + 1) nt).2.2 mMask)
            · generalize (stepUnpack nh ns).1 = bA
              generalize (stepUnpack (nh + 1) nt).1 = bB
              cases bA <;> cases bB <;> rfl
            cases hres0 : res0 <;> cases hres1 : res1
            · have hn0 : ¬((stepUnpack nh ns).1 = true) := by change ¬(res0 = true); simp [hres0]
              have hn1 : ¬((stepUnpack (nh + 1) nt).1 = true) := by change ¬(res1 = true); simp [hres1]
              rw [if_neg hn0, if_neg hn1]
              have hht : ht = hs + 1 := by
                simp [hs, ht, hres0, hres1]
                omega
              have hHomStep : leeHomGrading crs_prev v1 = leeHomGrading crs_prev v0 + 1 := by
                rw [hHom0, hHom1, hht]
              have hB0F : b0 < 1 <<< (khSmoothCrossing bPrev (cpucSubMatching crs_prev v0) c false).loops.length := by
                rw [← hres0]; exact hB0Lt'
              have hB1F : b1 < 1 <<< (khSmoothCrossing bPrev (cpucSubMatching crs_prev v1) c false).loops.length := by
                rw [← hres1]; exact hB1Lt'
              have hmMaskF : mMask < 1 <<< (khCyclesOfMatchings
                  (cpucSubMatching (crs_prev ++ [c]) (v0 ++ [false]))
                  (cpucSubMatching (crs_prev ++ [c]) (v1 ++ [false]))).length := by
                simpa [M0', M1', vf0', vf1', objOf', rib0, rib1, res0, res1, hres0, hres1, v0, v1, hs, ht] using hmMask
              obtain ⟨hZeroM, hStepR⟩ :=
                hFrob3 v0 f0_prev v1 f1_prev false b0 b1 mMask hLbl0 hLbl1 hHomStep hB0F hB1F hmMaskF
              have hIdx1Lt' : idx1 < (khGetObjs U_prev (hs + 1)).length := by
                rw [← hht]; exact hIdx1Lt
              let gF : ℕ → ℕ → ℚ := fun r mF =>
                if mF < 1 <<< (khCyclesOfMatchings (cpucSubMatching crs_prev v0) (cpucSubMatching crs_prev v1)).length then
                  (cpucSubEdgeCoeff crs_prev v0 f0_prev v1 f1_prev r mF : ℚ)
                else 0
              have hfg : ∀ mF < 1 <<< (khCyclesOfMatchings (cpucSubMatching crs_prev v0) (cpucSubMatching crs_prev v1)).length,
                  tangleDiffEntry U_prev hs idx0 idx1 mF = ((List.range m).map (fun r => gF r mF)).sum := by
                intro mF hmF
                have h3 := hIH3 hs idx0 idx1 mF hIdx0Lt hIdx1Lt'
                have hv1_eq : (objOf_prev (hs + 1) idx1) = (v1, f1_prev) := by
                  ext <;> simp [v1, f1_prev, hht]
                dsimp only at h3
                rw [hv1_eq] at h3
                rw [h3, if_pos hmF, h_int_sum_cast, List.map_map]
                congr 1
                apply List.map_congr_left
                intro r _
                simp [gF, hmF]
                rfl
              rw [h_horiz_sum bPrev c false (cpucSubMatching crs_prev v0) (cpucSubMatching crs_prev v1)
                (tangleDiffEntry U_prev hs idx0 idx1) gF m b0 b1 mMask hfg]
              rw [hZeroM, Int.cast_zero, add_zero, h_int_sum_cast, List.map_map]
              congr 1
              apply List.map_congr_left
              intro r hr
              exact hStepR r (List.mem_range.mp hr)
            · have hn0 : ¬((stepUnpack nh ns).1 = true) := by change ¬(res0 = true); simp [hres0]
              have hp1 : (stepUnpack (nh + 1) nt).1 = true := hres1
              rw [if_neg hn0, if_pos hp1]
              have hht : ht = hs := by
                by_cases hpos : isPos = true <;>
                  simp [hs, ht, h0, h1, hres0, hres1, hpos] <;> omega
              have hHomEq01 : leeHomGrading crs_prev v1 = leeHomGrading crs_prev v0 := by
                rw [hHom0, hHom1, hht]
              have hB0F : b0 < 1 <<< (khSmoothCrossing bPrev (cpucSubMatching crs_prev v0) c false).loops.length := by
                rw [← hres0]; exact hB0Lt'
              have hB1T : b1 < 1 <<< (khSmoothCrossing bPrev (cpucSubMatching crs_prev v1) c true).loops.length := by
                rw [← hres1]; exact hB1Lt'
              have hmMaskFT : mMask < 1 <<< (khCyclesOfMatchings
                  (cpucSubMatching (crs_prev ++ [c]) (v0 ++ [false]))
                  (cpucSubMatching (crs_prev ++ [c]) (v1 ++ [true]))).length := by
                simpa [M0', M1', vf0', vf1', objOf', rib0, rib1, res0, res1, hres0, hres1, v0, v1, hs, ht] using hmMask
              obtain ⟨hZeroBelow, hSadEq⟩ :=
                hFrob4 v0 f0_prev v1 f1_prev b0 b1 mMask hLbl0 hLbl1 hHomEq01 hB0F hB1T hmMaskFT
              have hSumZero : (((List.range m).map (fun r =>
                  cpucSubEdgeCoeff (crs_prev ++ [c]) (v0 ++ [false]) (extLabel v0 f0_prev false b0)
                    (v1 ++ [true]) (extLabel v1 f1_prev true b1) r mMask)).sum : ℚ) = 0 := by
                have hAll0 : (List.range m).map (fun r =>
                    cpucSubEdgeCoeff (crs_prev ++ [c]) (v0 ++ [false]) (extLabel v0 f0_prev false b0)
                      (v1 ++ [true]) (extLabel v1 f1_prev true b1) r mMask) =
                    (List.range m).map (fun _ => (0 : ℤ)) := by
                  apply List.map_congr_left
                  intro r hr
                  exact hZeroBelow r (List.mem_range.mp hr)
                rw [hAll0]
                simp
              rw [hSumZero, zero_add, ← hSadEq, hHom0]
              have hIdxIff : idx0 = idx1 ↔ (v0 = v1 ∧ f0_prev = f1_prev) := by
                constructor
                · intro hEqIdx
                  refine ⟨?_, ?_⟩
                  · dsimp [v0, v1]; rw [hht, hEqIdx]
                  · dsimp [f0_prev, f1_prev]; rw [hht, hEqIdx]
                · rintro ⟨hvEq, hfEq⟩
                  have hpEq : objOf_prev hs idx0 = objOf_prev ht idx1 :=
                    Prod.ext hvEq hfEq
                  rw [← hIdxOf0, ← hIdxOf1, hpEq]
              by_cases hEqIdx : idx0 = idx1
              · rw [if_pos hEqIdx, if_pos (hIdxIff.mp hEqIdx)]
              · rw [if_neg hEqIdx, if_neg (fun h => hEqIdx (hIdxIff.mpr h))]
            · have hp0 : (stepUnpack nh ns).1 = true := hres0
              have hn1 : ¬((stepUnpack (nh + 1) nt).1 = true) := by change ¬(res1 = true); simp [hres1]
              rw [if_pos hp0, if_neg hn1]
              have hZero1 : (((List.range m).map (fun r =>
                  cpucSubEdgeCoeff (crs_prev ++ [c]) (v0 ++ [true]) (extLabel v0 f0_prev true b0)
                    (v1 ++ [false]) (extLabel v1 f1_prev false b1) r mMask)).sum : ℚ) = 0 := by
                have hAll0 : (List.range m).map (fun r =>
                    cpucSubEdgeCoeff (crs_prev ++ [c]) (v0 ++ [true]) (extLabel v0 f0_prev true b0)
                      (v1 ++ [false]) (extLabel v1 f1_prev false b1) r mMask) =
                    (List.range m).map (fun _ => (0 : ℤ)) := by
                  apply List.map_congr_left
                  intro r hr
                  have hrm : r < m := List.mem_range.mp hr
                  exact hFrob5 v0 f0_prev v1 f1_prev b0 b1 mMask r (by omega)
                rw [hAll0]
                simp
              have hZero2 : cpucSubEdgeCoeff (crs_prev ++ [c]) (v0 ++ [true]) (extLabel v0 f0_prev true b0)
                  (v1 ++ [false]) (extLabel v1 f1_prev false b1) m mMask = 0 :=
                hFrob5 v0 f0_prev v1 f1_prev b0 b1 mMask m (by omega)
              rw [hZero1, hZero2, Int.cast_zero, add_zero]
            · have hp0 : (stepUnpack nh ns).1 = true := hres0
              have hp1 : (stepUnpack (nh + 1) nt).1 = true := hres1
              rw [if_pos hp0, if_pos hp1]
              have hht : ht = hs + 1 := by
                simp [hs, ht, hres0, hres1]
                omega
              have hHomStep : leeHomGrading crs_prev v1 = leeHomGrading crs_prev v0 + 1 := by
                rw [hHom0, hHom1, hht]
              have hB0T : b0 < 1 <<< (khSmoothCrossing bPrev (cpucSubMatching crs_prev v0) c true).loops.length := by
                rw [← hres0]; exact hB0Lt'
              have hB1T : b1 < 1 <<< (khSmoothCrossing bPrev (cpucSubMatching crs_prev v1) c true).loops.length := by
                rw [← hres1]; exact hB1Lt'
              have hmMaskT : mMask < 1 <<< (khCyclesOfMatchings
                  (cpucSubMatching (crs_prev ++ [c]) (v0 ++ [true]))
                  (cpucSubMatching (crs_prev ++ [c]) (v1 ++ [true]))).length := by
                simpa [M0', M1', vf0', vf1', objOf', rib0, rib1, res0, res1, hres0, hres1, v0, v1, hs, ht] using hmMask
              obtain ⟨hZeroM, hStepR⟩ :=
                hFrob3 v0 f0_prev v1 f1_prev true b0 b1 mMask hLbl0 hLbl1 hHomStep hB0T hB1T hmMaskT
              have hIdx1Lt' : idx1 < (khGetObjs U_prev (hs + 1)).length := by
                rw [← hht]; exact hIdx1Lt
              let gT : ℕ → ℕ → ℚ := fun r mF =>
                if mF < 1 <<< (khCyclesOfMatchings (cpucSubMatching crs_prev v0) (cpucSubMatching crs_prev v1)).length then
                  (cpucSubEdgeCoeff crs_prev v0 f0_prev v1 f1_prev r mF : ℚ)
                else 0
              have hfg : ∀ mF < 1 <<< (khCyclesOfMatchings (cpucSubMatching crs_prev v0) (cpucSubMatching crs_prev v1)).length,
                  tangleDiffEntry U_prev hs idx0 idx1 mF = ((List.range m).map (fun r => gT r mF)).sum := by
                intro mF hmF
                have h3 := hIH3 hs idx0 idx1 mF hIdx0Lt hIdx1Lt'
                have hv1_eq : (objOf_prev (hs + 1) idx1) = (v1, f1_prev) := by
                  ext <;> simp [v1, f1_prev, hht]
                dsimp only at h3
                rw [hv1_eq] at h3
                rw [h3, if_pos hmF, h_int_sum_cast, List.map_map]
                congr 1
                apply List.map_congr_left
                intro r _
                simp [gT, hmF]
                rfl
              rw [h_horiz_sum bPrev c true (cpucSubMatching crs_prev v0) (cpucSubMatching crs_prev v1)
                (tangleDiffEntry U_prev hs idx0 idx1) gT m b0 b1 mMask hfg]
              rw [hZeroM, Int.cast_zero, add_zero, h_int_sum_cast, List.map_map]
              congr 1
              apply List.map_congr_left
              intro r hr
              exact hStepR r (List.mem_range.mp hr)
          · rw [if_neg hmMask]
            unfold tangleDiffEntry
            cases hFind : (khGetDiff U' nh).find? (fun e => Nat.beq e.1.1 ns && Nat.beq e.1.2 nt) with
            | none => rfl
            | some e =>
                have heMem : e ∈ khGetDiff U' nh := List.mem_of_find?_eq_some hFind
                have hePred := List.find?_some hFind
                have hBeq := (Bool.and_eq_true _ _).mp hePred
                have he1 : e.1.1 = ns := Nat.eq_of_beq_eq_true hBeq.1
                have he2 : e.1.2 = nt := Nat.eq_of_beq_eq_true hBeq.2
                have hDegZero := (hValNew.2.2.2.2.2 nh).2.1 e heMem |>.2.2.2.2.2
                rw [he1, he2] at hDegZero
                have hObjNs := (hObjOf'_spec nh ns hns).2.2.2
                have hObjNt := (hObjOf'_spec (nh + 1) nt hnt).2.2.2
                have hM0'_eq : ((khGetObjs U' nh).getD ns ([], 0)).1 = M0' :=
                  congrArg Prod.fst hObjNs
                have hM1'_eq : ((khGetObjs U' (nh + 1)).getD nt ([], 0)).1 = M1' :=
                  congrArg Prod.fst hObjNt
                rw [hM0'_eq, hM1'_eq] at hDegZero
                rcases e with ⟨⟨s', t'⟩, lc⟩
                dsimp only at hDegZero ⊢
                by_contra hNe0
                exact hmMask (hDegZero mMask hNe0).1
  intro crs cs hSub
  have hOrb := cpuc_ust_orbit_and_matching_spec crs cs hSub
  have hSurg := cpuc_ust_saddle_surgery_spec crs cs hSub hOrb
  obtain ⟨hC1, hC2, hC3, hC4, hC5, _, _, hC6⟩ := hOrb
  obtain ⟨hC8, hC9⟩ := hMain crs cs hSub
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hSurg, hC8, hC9⟩

