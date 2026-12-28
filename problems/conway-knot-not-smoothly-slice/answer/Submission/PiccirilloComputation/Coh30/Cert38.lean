import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Assembly.Prep02
import Submission.PiccirilloComputation.Coh30.Cert23
import Submission.PiccirilloComputation.Coh30.Cert37

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact_m1_gf3_ranks : khCheckGf3SubmatFullRank 1666 1985 piccirilloM1_EvalInFast piccirilloPivM1InWords = some 1078 ∧
    khCheckGf3SubmatFullRank 1985 1179 piccirilloM1_LM1.evalOutRows piccirilloPivM1OutWords = some 907 :=
by
  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    intro b hb
    interval_cases b <;> rfl
  have h_ble16_false : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    omega
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_nibble_recon : ∀ n : ℕ,
      Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro k
    change (((n >>> 4) <<< 4) ||| (n &&& 15)).testBit k = n.testBit k
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
    by_cases hk : 4 ≤ k
    · have hk_ge : decide (k ≥ 4) = true := decide_eq_true hk
      have h15 : (15 : ℕ).testBit k = false := by
        apply Nat.testBit_lt_two_pow
        calc 15 < 2 ^ 4 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have h4k : 4 + (k - 4) = k := by omega
      rw [hk_ge, Bool.true_and, Nat.testBit_shiftRight, h4k, h15, Bool.and_false, Bool.or_false]
    · have hk_nge : decide (k ≥ 4) = false := decide_eq_false hk
      have h15 : (15 : ℕ).testBit k = true := by
        have hk_lt : k < 4 := by omega
        interval_cases k <;> decide
      rw [hk_nge, Bool.false_and, Bool.false_or, h15, Bool.and_true]
  have h_hex : ∀ (fuel n m : ℕ), khEvalNatHexFast fuel n = some m → m = n := by
    intro fuel
    induction fuel with
    | zero =>
        intro n m h
        exact (Option.some.inj h).symm
    | succ fuel ih =>
        intro n m h
        unfold khEvalNatHexFast at h
        cases h16 : Nat.ble 16 n
        · rw [h16] at h
          rw [← Option.some.inj h]
          exact h_nib n (h_ble16_false n h16)
        · rw [h16] at h
          dsimp only at h
          cases hh : khEvalNatHexFast fuel (Nat.shiftRight n 4) with
          | none => rw [hh] at h; cases h
          | some hi =>
              rw [hh] at h
              rw [← Option.some.inj h, ih (Nat.shiftRight n 4) hi hh,
                  h_nib (Nat.land n 15) (h_land15 n)]
              exact h_nibble_recon n
  have h_rNat : ∀ (n m : ℕ), khReifyNat n = some m → m = n := by
    intro n m h
    unfold khReifyNat at h
    cases h16 : Nat.ble 16 n
    · rw [h16] at h
      rw [← Option.some.inj h]
      exact h_nib n (h_ble16_false n h16)
    · rw [h16] at h
      exact h_hex 8 n m h
  have h_rangeOff_aux : ∀ (k lo : ℕ) (acc : List ℕ),
      khRangeOffsetAux k (Nat.add lo k) acc = (List.range k).map (lo + ·) ++ acc := by
    intro k
    induction k with
    | zero =>
        intro lo acc
        rfl
    | succ k ih =>
        intro lo acc
        unfold khRangeOffsetAux
        have hsub : Nat.sub (Nat.add lo (k + 1)) 1 = Nat.add lo k := by
          change (lo + (k + 1)) - 1 = lo + k
          omega
        dsimp only
        rw [hsub]
        cases hp : khReifyNat (Nat.add lo k) with
        | none =>
            change khRangeOffsetAux k (Nat.add lo k) ((lo + k) :: acc) = _
            rw [ih lo ((lo + k) :: acc), List.range_succ, List.map_append, List.map_singleton,
                List.append_assoc, List.singleton_append]
        | some p' =>
            have hp_eq : p' = Nat.add lo k := h_rNat (Nat.add lo k) p' hp
            rw [hp_eq]
            change khRangeOffsetAux k (Nat.add lo k) ((lo + k) :: acc) = _
            rw [ih lo ((lo + k) :: acc), List.range_succ, List.map_append, List.map_singleton,
                List.append_assoc, List.singleton_append]
  have h_rangeOff : ∀ lo len : ℕ, khRangeOffset lo len = (List.range len).map (lo + ·) := by
    intro lo len
    unfold khRangeOffset
    rw [h_rangeOff_aux len lo [], List.append_nil]
  have h_rangeOff_zero : ∀ len : ℕ, khRangeOffset 0 len = List.range len := by
    intro len
    rw [h_rangeOff]
    simp
  have h_rangeOff_add : ∀ lo a b : ℕ,
      khRangeOffset lo (a + b) = khRangeOffset lo a ++ khRangeOffset (lo + a) b := by
    intro lo a b
    rw [h_rangeOff, h_rangeOff, h_rangeOff, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega
  have h_rangeOff_mem : ∀ {lo len x : ℕ}, x ∈ khRangeOffset lo len → x < lo + len := by
    intro lo len x hx
    rw [h_rangeOff, List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi_lt : i < len := List.mem_range.mp hi
    omega
  have h_boolEq : ∀ b₁ b₂ : Bool, khBoolEq b₁ b₂ = true → b₁ = b₂ := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> cases h <;> rfl
  have h_fracEq : ∀ f₁ f₂ : KhFrac, khFracEqBool f₁ f₂ = true → f₁ = f₂ := by
    rintro ⟨p1, n1, d1⟩ ⟨p2, n2, d2⟩ h
    unfold khFracEqBool at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    rw [h_boolEq p1 p2 h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3]
  have h_lcEq : ∀ l₁ l₂ : KhCobLinComb, khLcEqBool l₁ l₂ = true → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ h
        cases l₂ with
        | nil => rfl
        | cons _ _ => cases h
    | cons p₁ xs ih =>
        intro l₂ h
        cases l₂ with
        | nil => cases h
        | cons p₂ ys =>
            rcases p₁ with ⟨m1, f1⟩
            rcases p₂ with ⟨m2, f2⟩
            unfold khLcEqBool at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨h1, h2⟩, h3⟩
            rw [Nat.beq_eq.mp h1, h_fracEq f1 f2 h2, ih ys h3]
  have h_matEq : ∀ xs ys : List (List (ℕ × KhFrac)), khMatRowsEqBool xs ys = true → xs = ys := by
    intro xs
    induction xs with
    | nil =>
        intro ys h
        cases ys with
        | nil => rfl
        | cons _ _ => cases h
    | cons r1 xs ih =>
        intro ys h
        cases ys with
        | nil => cases h
        | cons r2 ys =>
            unfold khMatRowsEqBool at h
            have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
            rw [h_lcEq r1 r2 h1, ih ys h2]
  have h_map_range_eq : ∀ {α : Type} {n : ℕ} {f g : ℕ → α},
      (List.range n).map f = (List.range n).map g → ∀ k < n, f k = g k := by
    intro α n f g h k hk
    have h_get : ((List.range n).map f)[k]? = ((List.range n).map g)[k]? :=
      congrArg (fun l => l[k]?) h
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hk] at h_get
    exact Option.some.inj h_get
  have h_master_gf3 :
      ∀ (LM1 : KhLazyThreeTerm) (EM1 : KhClosedThreeTerm)
        (evalInFast : List ℕ → List (List (ℕ × KhFrac)))
        (pIn pOut : List ℕ)
        (outVecM1 : KhVec65536 (List (ℕ × KhFrac))),
        LM1.n2 = 1179 →
        KhLazyMatches LM1 EM1 →
        khMatRowsEqBool (LM1.evalOutRows (khRangeOffset 0 400))
          ((khRangeOffset 0 400).map (khVec65536Get outVecM1)) = true →
        khMatRowsEqBool (LM1.evalOutRows (khRangeOffset 400 400))
          ((khRangeOffset 400 400).map (khVec65536Get outVecM1)) = true →
        khMatRowsEqBool (LM1.evalOutRows (khRangeOffset 800 379))
          ((khRangeOffset 800 379).map (khVec65536Get outVecM1)) = true →
        khCheckGf3SubmatFullRank 1666 1985 evalInFast pIn = some 1078 →
        khCheckGf3SubmatFullRank 1985 1179
          (piccirilloM1Gf3_EvalOutFastAux outVecM1 LM1.evalOutRows) pOut = some 907 →
        khCheckGf3SubmatFullRank 1666 1985 evalInFast pIn = some 1078 ∧
        khCheckGf3SubmatFullRank 1985 1179 LM1.evalOutRows pOut = some 907 := by
    intro LM1 EM1 evalInFast pIn pOut outVecM1 hm1_n2 hMatchM1 hs0 hs1 hs2 hRankIn hRankOutFast
    have hEM1_n2 : EM1.n2 = 1179 := hMatchM1.2.2.1.symm.trans hm1_n2
    have h_s0_eq : LM1.evalOutRows (khRangeOffset 0 400) =
        (khRangeOffset 0 400).map (khVec65536Get outVecM1) := h_matEq _ _ hs0
    have h_s1_eq : LM1.evalOutRows (khRangeOffset 400 400) =
        (khRangeOffset 400 400).map (khVec65536Get outVecM1) := h_matEq _ _ hs1
    have h_s2_eq : LM1.evalOutRows (khRangeOffset 800 379) =
        (khRangeOffset 800 379).map (khVec65536Get outVecM1) := h_matEq _ _ hs2
    have h_ro_all :
        khRangeOffset 0 1179 =
          (khRangeOffset 0 400 ++ khRangeOffset 400 400) ++ khRangeOffset 800 379 := by
      have h_ro_1179 : khRangeOffset 0 1179 = khRangeOffset 0 800 ++ khRangeOffset 800 379 := by
        have h1179 : (1179 : ℕ) = 800 + 379 := rfl
        have h0800 : (0 : ℕ) + 800 = 800 := rfl
        rw [h1179, h_rangeOff_add 0 800 379, h0800]
      have h_ro_800 : khRangeOffset 0 800 = khRangeOffset 0 400 ++ khRangeOffset 400 400 := by
        have h800 : (800 : ℕ) = 400 + 400 := rfl
        have h0400 : (0 : ℕ) + 400 = 400 := rfl
        rw [h800, h_rangeOff_add 0 400 400, h0400]
      exact h_ro_1179.trans (congrArg (· ++ khRangeOffset 800 379) h_ro_800)
    have h_out_full :
        LM1.evalOutRows (khRangeOffset 0 1179) =
          (khRangeOffset 0 1179).map (khVec65536Get outVecM1) := by
      have hlt_all : ∀ k ∈ khRangeOffset 0 1179, k < EM1.n2 := by
        intro k hk; rw [hEM1_n2]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) (by decide)
      have hlt_0 : ∀ k ∈ khRangeOffset 0 400, k < EM1.n2 := by
        intro k hk; rw [hEM1_n2]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) (by decide)
      have hlt_1 : ∀ k ∈ khRangeOffset 400 400, k < EM1.n2 := by
        intro k hk; rw [hEM1_n2]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) (by decide)
      have hlt_2 : ∀ k ∈ khRangeOffset 800 379, k < EM1.n2 := by
        intro k hk; rw [hEM1_n2]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) (by decide)
      have h_lhs :
          LM1.evalOutRows (khRangeOffset 0 1179) =
            (LM1.evalOutRows (khRangeOffset 0 400) ++ LM1.evalOutRows (khRangeOffset 400 400)) ++
              LM1.evalOutRows (khRangeOffset 800 379) := by
        rw [hMatchM1.2.2.2.2 (khRangeOffset 0 1179) hlt_all,
            hMatchM1.2.2.2.2 (khRangeOffset 0 400) hlt_0,
            hMatchM1.2.2.2.2 (khRangeOffset 400 400) hlt_1,
            hMatchM1.2.2.2.2 (khRangeOffset 800 379) hlt_2,
            h_ro_all, List.map_append, List.map_append]
      rw [h_lhs, h_s0_eq, h_s1_eq, h_s2_eq]
      rw [h_ro_all, List.map_append, List.map_append]
    have h_out_map_eq :
        (List.range 1179).map (fun k => (khTrieGet EM1.dOutByTgt k).getD []) =
          (List.range 1179).map (khVec65536Get outVecM1) := by
      have h_lhs : LM1.evalOutRows (List.range 1179) =
          (List.range 1179).map (fun k => (khTrieGet EM1.dOutByTgt k).getD []) := by
        apply hMatchM1.2.2.2.2
        intro k hk
        rw [hEM1_n2]
        exact List.mem_range.mp hk
      have h_rhs : LM1.evalOutRows (List.range 1179) =
          (List.range 1179).map (khVec65536Get outVecM1) := by
        have h_eq := h_out_full
        rw [h_rangeOff_zero 1179] at h_eq
        exact h_eq
      exact h_lhs.symm.trans h_rhs
    have h_out_pt : ∀ k < 1179, (khTrieGet EM1.dOutByTgt k).getD [] = khVec65536Get outVecM1 k :=
      h_map_range_eq h_out_map_eq
    have h_evalOut_eq :
        LM1.evalOutRows = piccirilloM1Gf3_EvalOutFastAux outVecM1 LM1.evalOutRows := by
      funext ks
      unfold piccirilloM1Gf3_EvalOutFastAux
      cases hAll : ks.all (fun k => Nat.ble (Nat.add k 1) 1179)
      · rfl
      · have h_lt : ∀ k ∈ ks, k < 1179 := by
          intro k hk
          have hb : Nat.ble (Nat.add k 1) 1179 = true := List.all_eq_true.mp hAll k hk
          rw [Nat.ble_eq] at hb
          exact Nat.lt_of_succ_le hb
        rw [hMatchM1.2.2.2.2 ks (fun k hk => hEM1_n2.symm ▸ h_lt k hk)]
        apply List.map_congr_left
        intro k hk
        exact h_out_pt k (h_lt k hk)
    rw [h_evalOut_eq]
    exact ⟨hRankIn, hRankOutFast⟩
  have h_unpack_meta_gf3 :
      ∀ (m1_2 : ℕ) (bVL bVR : Bool),
        (Nat.beq m1_2 1179 && (bVL && bVR)) = true →
        m1_2 = 1179 ∧ bVL = true ∧ bVR = true := by
    intro m1_2 bVL bVR hm
    simp only [Bool.and_eq_true, Nat.beq_eq] at hm
    exact hm
  have hm_unp := h_unpack_meta_gf3
    piccirilloM1_LM1.n2
    (khValidDiffSrcBool piccirilloDecodedTL5)
    (khValidDiffSrcBool piccirilloDecodedTR5)
    piccirillo_exact_m1_meta_gf3
  have hMatchM1 := kh_closed_pair_lazy_matches_valid
    piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 (-1) (-1)
    hm_unp.2.1 hm_unp.2.2
  exact h_master_gf3
    piccirilloM1_LM1
    (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 (-1) (-1))
    piccirilloM1_EvalInFast
    piccirilloPivM1InWords piccirilloPivM1OutWords
    piccirilloM1Gf3_OutVec
    hm_unp.1
    hMatchM1
    piccirillo_exact_m1_dout_slice0
    piccirillo_exact_m1_dout_slice1
    piccirillo_exact_m1_dout_slice2
    piccirillo_exact_m1_gf3_rank_in
    piccirillo_exact_m1_gf3_rank_out_fast

