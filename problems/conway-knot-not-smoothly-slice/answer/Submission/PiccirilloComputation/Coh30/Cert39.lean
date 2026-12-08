import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert31
import Submission.PiccirilloComputation.TL5Late.Cert103

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_coh30_and_exact_m1_certs : khCheckIntCohWitnessLazy (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 3 0)
      24 piccirilloX30Words 4695 5181 1480 = true ∧
    khCheckExactSubmatLazy (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 (-1) (-1))
      piccirilloPivM1InWords piccirilloPivM1OutWords = true :=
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
      (List.range n).map f = (List.range n).map g → ∀ j < n, f j = g j := by
    intro α n f g h j hj
    have h_get : ((List.range n).map f)[j]? = ((List.range n).map g)[j]? :=
      congrArg (fun l => l[j]?) h
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj] at h_get
    exact Option.some.inj h_get
  have h_d2_append : ∀ (n1 z32 : ℕ) (inVec : KhVec65536 ℕ)
      (s1 s2 : List (List (ℕ × KhFrac))),
      khCheckD2SimdSlice n1 z32 inVec s1 = true →
      khCheckD2SimdSlice n1 z32 inVec s2 = true →
      khCheckD2SimdSlice n1 z32 inVec (s1 ++ s2) = true := by
    intro n1 z32 inVec s1 s2 h1 h2
    unfold khCheckD2SimdSlice at *
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  have h_witness_assemble :
      ∀ (L : KhLazyThreeTerm) (xw : List ℕ) (xv : KhVec65536 ℤ),
        L.n1 = 9448 →
        L.n2 = 13069 →
        khDecodeXVecWords 9448 xw = xv →
        khCheckIntCohDualPart L 24 xv 4695 5181 1480 = true →
        khCheckIntCohOutSlice L xv 0 3300 = true →
        khCheckIntCohOutSlice L xv 3300 3300 = true →
        khCheckIntCohOutSlice L xv 6600 3300 = true →
        khCheckIntCohOutSlice L xv 9900 3169 = true →
        khCheckIntCohWitnessLazy L 24 xw 4695 5181 1480 = true := by
    intro L xw xv hn1 hn2 hxv hdual h0 h1 h2 h3
    unfold khCheckIntCohWitnessLazy
    simp only [hn1, hn2, hxv]
    have hr4 : List.range (Nat.div (Nat.add 13069 3299) 3300) = [0, 1, 2, 3] := rfl
    simp only [hr4, List.all_cons, List.all_nil, Bool.and_true]
    have hc0 : min 3300 (Nat.sub 13069 (Nat.mul 0 3300)) = 3300 := rfl
    have hc1 : min 3300 (Nat.sub 13069 (Nat.mul 1 3300)) = 3300 := rfl
    have hc2 : min 3300 (Nat.sub 13069 (Nat.mul 2 3300)) = 3300 := rfl
    have hc3 : min 3300 (Nat.sub 13069 (Nat.mul 3 3300)) = 3169 := rfl
    have hm0 : Nat.mul 0 3300 = 0 := rfl
    have hm1 : Nat.mul 1 3300 = 3300 := rfl
    have hm2 : Nat.mul 2 3300 = 6600 := rfl
    have hm3 : Nat.mul 3 3300 = 9900 := rfl
    rw [hc0, hc1, hc2, hc3, hm0, hm1, hm2, hm3, hdual, h0, h1, h2, h3]
    rfl
  have h_exact_assemble :
      ∀ (L : KhLazyThreeTerm) (pIn pOut : List ℕ)
        (inRows : List (List (ℕ × KhFrac)))
        (evalInFast : List ℕ → List (List (ℕ × KhFrac)))
        (z32 : ℕ) (inVec : KhVec65536 ℕ),
        L.n0 = 1666 →
        L.n1 = 1985 →
        L.n2 = 1179 →
        L.evalInRows (khRangeOffset 0 1985) = inRows →
        khPackInRowsSimd32 1666 1985 inRows = some (z32, inVec) →
        khCheckD2SimdSlice 1985 z32 inVec (L.evalOutRows (khRangeOffset 0 1179)) = true →
        L.evalInRows = evalInFast →
        khCheckGf3SubmatFullRank 1666 1985 evalInFast pIn = some 1078 →
        khCheckGf3SubmatFullRank 1985 1179 L.evalOutRows pOut = some 907 →
        khCheckExactSubmatLazy L pIn pOut = true := by
    intro L pIn pOut inRows evalInFast z32 inVec hn0 hn1 hn2 hIn hPack hD2 hEv hGIn hGOut
    unfold khCheckExactSubmatLazy
    simp only [hn0, hn1, hn2]
    have hb02 : (Nat.beq 1666 0 || Nat.beq 1179 0) = false := rfl
    rw [hb02]
    dsimp only
    rw [hIn, hPack, hEv, hGIn, hGOut]
    dsimp only
    have hr1 : List.range (Nat.div (Nat.add 1179 4999) 5000) = [0] := rfl
    have hm0 : Nat.mul 0 5000 = 0 := rfl
    have hc0 : min 5000 (Nat.sub 1179 0) = 1179 := rfl
    rw [hr1, List.all_cons, List.all_nil, Bool.and_true, hm0, hc0, hD2]
    rfl
  have h_unpack_meta :
      ∀ (n30_1 n30_2 m1_0 m1_1 m1_2 : ℕ) (bDual bVL bVR : Bool),
        (Nat.beq n30_1 9448 &&
         (Nat.beq n30_2 13069 &&
          (bDual &&
           (Nat.beq m1_0 1666 &&
            (Nat.beq m1_1 1985 &&
             (Nat.beq m1_2 1179 &&
              (bVL && bVR))))))) = true →
        n30_1 = 9448 ∧ n30_2 = 13069 ∧ bDual = true ∧
        m1_0 = 1666 ∧ m1_1 = 1985 ∧ m1_2 = 1179 ∧ bVL = true ∧ bVR = true := by
    intro n30_1 n30_2 m1_0 m1_1 m1_2 bDual bVL bVR hm
    simp only [Bool.and_eq_true, Nat.beq_eq] at hm
    rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h_master :
      ∀ (L30 LM1 : KhLazyThreeTerm) (E30 EM1 : KhClosedThreeTerm)
        (xw pIn pOut : List ℕ)
        (xv30 : KhVec65536 ℤ) (inVecM1 : KhVec65536 (List (ℕ × KhFrac)))
        (inRowsM1 : List (List (ℕ × KhFrac)))
        (packOpt : Option (ℕ × KhVec65536 ℕ))
        (h30_n1 : L30.n1 = 9448) (h30_n2 : L30.n2 = 13069)
        (hxv : khDecodeXVecWords 9448 xw = xv30)
        (h30_dual : khCheckIntCohDualPart L30 24 xv30 4695 5181 1480 = true)
        (hm1_n0 : LM1.n0 = 1666) (hm1_n1 : LM1.n1 = 1985) (hm1_n2 : LM1.n2 = 1179)
        (_hMatch30 : KhLazyMatches L30 E30)
        (hMatchM1 : KhLazyMatches LM1 EM1)
        (hSlicesLo : khCheckIntCohOutSlice L30 xv30 0 3300 = true ∧
                     khCheckIntCohOutSlice L30 xv30 3300 3300 = true)
        (hSlicesHi : khCheckIntCohOutSlice L30 xv30 6600 3300 = true ∧
                     khCheckIntCohOutSlice L30 xv30 9900 3169 = true)
        (hInRowsDef : (khRangeOffset 0 1985).map (khVec65536Get inVecM1) = inRowsM1)
        (hPackDef : khPackInRowsSimd32 1666 1985 inRowsM1 = packOpt)
        (hM1D2 : khMatRowsEqBool (LM1.evalInRows (khRangeOffset 0 1985)) inRowsM1 = true ∧
                 piccirilloM1_CheckD2Opt packOpt (LM1.evalOutRows (khRangeOffset 0 600)) = true ∧
                 piccirilloM1_CheckD2Opt packOpt (LM1.evalOutRows (khRangeOffset 600 579)) = true)
        (hGf3 : khCheckGf3SubmatFullRank 1666 1985
                  (piccirilloM1_EvalInFastAux inVecM1 LM1.evalInRows) pIn = some 1078 ∧
                khCheckGf3SubmatFullRank 1985 1179 LM1.evalOutRows pOut = some 907),
        khCheckIntCohWitnessLazy L30 24 xw 4695 5181 1480 = true ∧
        khCheckExactSubmatLazy LM1 pIn pOut = true := by
    intro L30 LM1 _E30 EM1 xw pIn pOut xv30 inVecM1 inRowsM1 packOpt
      h30_n1 h30_n2 hxv h30_dual hm1_n0 hm1_n1 hm1_n2 _hMatch30 hMatchM1
      ⟨hs0, hs1⟩ ⟨hs2, hs3⟩ hInRowsDef hPackDef ⟨h_in_bool, hd2_lo, hd2_hi⟩ ⟨h_gf3_in, h_gf3_out⟩
    refine ⟨h_witness_assemble L30 xw xv30 h30_n1 h30_n2 hxv h30_dual hs0 hs1 hs2 hs3, ?_⟩
    have hEM1_n1 : EM1.n1 = 1985 := hMatchM1.2.1.symm.trans hm1_n1
    have hEM1_n2 : EM1.n2 = 1179 := hMatchM1.2.2.1.symm.trans hm1_n2
    have h_in_full : LM1.evalInRows (khRangeOffset 0 1985) = inRowsM1 := h_matEq _ _ h_in_bool
    have h_in_map_eq :
        (List.range 1985).map (fun j => (khTrieGet EM1.dInByTgt j).getD []) =
          (List.range 1985).map (khVec65536Get inVecM1) := by
      have h_lhs : LM1.evalInRows (List.range 1985) =
          (List.range 1985).map (fun j => (khTrieGet EM1.dInByTgt j).getD []) := by
        apply hMatchM1.2.2.2.1
        intro j hj
        rw [hEM1_n1]
        exact List.mem_range.mp hj
      have h_rhs : LM1.evalInRows (List.range 1985) =
          (List.range 1985).map (khVec65536Get inVecM1) := by
        have h_eq := h_in_full
        rw [← hInRowsDef, h_rangeOff_zero 1985] at h_eq
        exact h_eq
      exact h_lhs.symm.trans h_rhs
    have h_in_pt : ∀ j < 1985, (khTrieGet EM1.dInByTgt j).getD [] = khVec65536Get inVecM1 j :=
      h_map_range_eq h_in_map_eq
    have h_evalIn_eq : LM1.evalInRows = piccirilloM1_EvalInFastAux inVecM1 LM1.evalInRows := by
      funext js
      unfold piccirilloM1_EvalInFastAux
      cases hAll : js.all (fun j => Nat.ble (Nat.add j 1) 1985)
      · rfl
      · have h_lt : ∀ j ∈ js, j < 1985 := by
          intro j hj
          have hb : Nat.ble (Nat.add j 1) 1985 = true := List.all_eq_true.mp hAll j hj
          rw [Nat.ble_eq] at hb
          exact Nat.lt_of_succ_le hb
        rw [hMatchM1.2.2.2.1 js (fun j hj => hEM1_n1.symm ▸ h_lt j hj)]
        apply List.map_congr_left
        intro j hj
        exact h_in_pt j (h_lt j hj)
    cases packOpt with
    | none =>
        unfold piccirilloM1_CheckD2Opt at hd2_lo
        cases hd2_lo
    | some zp =>
        rcases zp with ⟨z32, inVec⟩
        unfold piccirilloM1_CheckD2Opt at hd2_lo hd2_hi
        have h_out_split :
            LM1.evalOutRows (khRangeOffset 0 1179) =
              LM1.evalOutRows (khRangeOffset 0 600) ++ LM1.evalOutRows (khRangeOffset 600 579) := by
          have h1179 : (1179 : ℕ) = 600 + 579 := rfl
          have h0600 : (0 : ℕ) + 600 = 600 := rfl
          have h_ro : khRangeOffset 0 1179 = khRangeOffset 0 600 ++ khRangeOffset 600 579 := by
            rw [h1179, h_rangeOff_add 0 600 579, h0600]
          have hlt_all : ∀ k ∈ khRangeOffset 0 1179, k < EM1.n2 := by
            intro k hk; rw [hEM1_n2]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) (by decide)
          have hlt_lo : ∀ k ∈ khRangeOffset 0 600, k < EM1.n2 := by
            intro k hk; rw [hEM1_n2]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) (by decide)
          have hlt_hi : ∀ k ∈ khRangeOffset 600 579, k < EM1.n2 := by
            intro k hk; rw [hEM1_n2]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) (by decide)
          rw [hMatchM1.2.2.2.2 (khRangeOffset 0 1179) hlt_all,
              hMatchM1.2.2.2.2 (khRangeOffset 0 600) hlt_lo,
              hMatchM1.2.2.2.2 (khRangeOffset 600 579) hlt_hi,
              h_ro, List.map_append]
        have hd2_full : khCheckD2SimdSlice 1985 z32 inVec (LM1.evalOutRows (khRangeOffset 0 1179)) = true := by
          rw [h_out_split]
          exact h_d2_append 1985 z32 inVec _ _ hd2_lo hd2_hi
        have hPack : khPackInRowsSimd32 1666 1985 inRowsM1 = some (z32, inVec) := hPackDef
        exact h_exact_assemble LM1 pIn pOut inRowsM1
          (piccirilloM1_EvalInFastAux inVecM1 LM1.evalInRows) z32 inVec
          hm1_n0 hm1_n1 hm1_n2 h_in_full hPack hd2_full h_evalIn_eq h_gf3_in h_gf3_out
  have h_meta :
      (Nat.beq piccirilloCoh30_L30.n1 9448 &&
       (Nat.beq piccirilloCoh30_L30.n2 13069 &&
        (khCheckIntCohDualPart piccirilloCoh30_L30 24 piccirilloCoh30_XVec30 4695 5181 1480 &&
         (Nat.beq piccirilloM1_LM1.n0 1666 &&
          (Nat.beq piccirilloM1_LM1.n1 1985 &&
           (Nat.beq piccirilloM1_LM1.n2 1179 &&
            (khValidDiffSrcBool piccirilloDecodedTL5 &&
             khValidDiffSrcBool piccirilloDecodedTR5))))))) = true := by
    decide +kernel
  have hm_unp := h_unpack_meta
    piccirilloCoh30_L30.n1 piccirilloCoh30_L30.n2
    piccirilloM1_LM1.n0 piccirilloM1_LM1.n1 piccirilloM1_LM1.n2
    (khCheckIntCohDualPart piccirilloCoh30_L30 24 piccirilloCoh30_XVec30 4695 5181 1480)
    (khValidDiffSrcBool piccirilloDecodedTL5)
    (khValidDiffSrcBool piccirilloDecodedTR5)
    h_meta
  have hMatch30 := kh_closed_pair_lazy_matches_valid
    piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 3 0
    hm_unp.2.2.2.2.2.2.1 hm_unp.2.2.2.2.2.2.2
  have hMatchM1 := kh_closed_pair_lazy_matches_valid
    piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 (-1) (-1)
    hm_unp.2.2.2.2.2.2.1 hm_unp.2.2.2.2.2.2.2
  exact h_master
    piccirilloCoh30_L30 piccirilloM1_LM1
    (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 3 0)
    (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 (-1) (-1))
    piccirilloX30Words piccirilloPivM1InWords piccirilloPivM1OutWords
    piccirilloCoh30_XVec30 piccirilloM1_InVec piccirilloM1_InRows
    (khPackInRowsSimd32 1666 1985 piccirilloM1_InRows)
    hm_unp.1 hm_unp.2.1 rfl hm_unp.2.2.1
    hm_unp.2.2.2.1 hm_unp.2.2.2.2.1 hm_unp.2.2.2.2.2.1
    hMatch30 hMatchM1
    (piccirillo_coh30_out_slices_lo hMatch30)
    (piccirillo_coh30_out_slices_hi hMatch30)
    rfl rfl
    (piccirillo_exact_m1_din_and_d2 hMatchM1)
    piccirillo_exact_m1_gf3_ranks

