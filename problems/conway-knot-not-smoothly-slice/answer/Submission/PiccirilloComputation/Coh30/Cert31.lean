import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert10
import Submission.PiccirilloComputation.Coh30.Cert29

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact_m1_din_and_d2 (hMatch : KhLazyMatches piccirilloM1_LM1
      (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 (-1) (-1))) :
    khMatRowsEqBool (piccirilloM1_LM1.evalInRows (khRangeOffset 0 1985)) piccirilloM1_InRows = true ∧
    piccirilloM1_CheckD2Range 0 600 = true ∧
    piccirilloM1_CheckD2Range 600 579 = true :=
by
  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    clear hMatch
    intro b hb
    interval_cases b <;> rfl
  have h_ble16_false : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    clear hMatch
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    omega
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    clear hMatch
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_nibble_recon : ∀ n : ℕ,
      Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
    clear hMatch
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
    clear hMatch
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
    clear hMatch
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
    clear hMatch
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
    clear hMatch
    intro lo len
    unfold khRangeOffset
    rw [h_rangeOff_aux len lo [], List.append_nil]
  have h_rangeOff_add : ∀ lo a b : ℕ,
      khRangeOffset lo (a + b) = khRangeOffset lo a ++ khRangeOffset (lo + a) b := by
    clear hMatch
    intro lo a b
    rw [h_rangeOff, h_rangeOff, h_rangeOff, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega
  have h_rangeOff_mem : ∀ {lo len x : ℕ}, x ∈ khRangeOffset lo len → x < lo + len := by
    clear hMatch
    intro lo len x hx
    rw [h_rangeOff, List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi_lt : i < len := List.mem_range.mp hi
    omega
  have h_boolEq : ∀ b₁ b₂ : Bool, khBoolEq b₁ b₂ = true → b₁ = b₂ := by
    clear hMatch
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> cases h <;> rfl
  have h_fracEq : ∀ f₁ f₂ : KhFrac, khFracEqBool f₁ f₂ = true → f₁ = f₂ := by
    clear hMatch
    rintro ⟨p1, n1, d1⟩ ⟨p2, n2, d2⟩ h
    unfold khFracEqBool at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    rw [h_boolEq p1 p2 h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3]
  have h_lcEq : ∀ l₁ l₂ : KhCobLinComb, khLcEqBool l₁ l₂ = true → l₁ = l₂ := by
    clear hMatch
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
    clear hMatch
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
  have h_boolRefl : ∀ b : Bool, khBoolEq b b = true := by
    clear hMatch
    intro b
    cases b <;> rfl
  have h_fracRefl : ∀ f : KhFrac, khFracEqBool f f = true := by
    clear hMatch
    rintro ⟨p, n, d⟩
    unfold khFracEqBool
    simp only [Bool.and_eq_true]
    exact ⟨⟨h_boolRefl p, Nat.beq_eq.mpr rfl⟩, Nat.beq_eq.mpr rfl⟩
  have h_lcRefl : ∀ l : KhCobLinComb, khLcEqBool l l = true := by
    clear hMatch
    intro l
    induction l with
    | nil => rfl
    | cons p tl ih =>
        rcases p with ⟨m, f⟩
        unfold khLcEqBool
        simp only [Bool.and_eq_true]
        exact ⟨⟨Nat.beq_eq.mpr rfl, h_fracRefl f⟩, ih⟩
  have h_matRefl : ∀ xs : List (List (ℕ × KhFrac)), khMatRowsEqBool xs xs = true := by
    clear hMatch
    intro xs
    induction xs with
    | nil => rfl
    | cons r rs ih =>
        unfold khMatRowsEqBool
        simp only [Bool.and_eq_true]
        exact ⟨h_lcRefl r, ih⟩
  have h_din_concat :
      ∀ (L : KhLazyThreeTerm) (E : KhClosedThreeTerm)
        (iv : KhVec65536 (List (ℕ × KhFrac))) (lo a b : ℕ),
        KhLazyMatches L E →
        lo + a + b ≤ E.n1 →
        piccirilloM1_DInSliceOpt L.evalInRows iv lo a = true →
        piccirilloM1_DInSliceOpt L.evalInRows iv (lo + a) b = true →
        piccirilloM1_DInSliceOpt L.evalInRows iv lo (a + b) = true := by
    clear hMatch
    intro L E iv lo a b hM hB h1 h2
    unfold piccirilloM1_DInSliceOpt at h1 h2 ⊢
    have e1 := h_matEq _ _ h1
    have e2 := h_matEq _ _ h2
    have hlt_ab : ∀ j ∈ khRangeOffset lo (a + b), j < E.n1 := by
      intro j hj
      have := h_rangeOff_mem hj
      omega
    have hlt_a : ∀ j ∈ khRangeOffset lo a, j < E.n1 := by
      intro j hj
      have := h_rangeOff_mem hj
      omega
    have hlt_b : ∀ j ∈ khRangeOffset (lo + a) b, j < E.n1 := by
      intro j hj
      have := h_rangeOff_mem hj
      omega
    have h_ev_split :
        L.evalInRows (khRangeOffset lo (a + b)) =
          L.evalInRows (khRangeOffset lo a) ++ L.evalInRows (khRangeOffset (lo + a) b) := by
      rw [hM.2.2.2.1 _ hlt_ab, hM.2.2.2.1 _ hlt_a, hM.2.2.2.1 _ hlt_b,
          h_rangeOff_add lo a b, List.map_append]
    rw [h_ev_split, e1, e2, ← List.map_append, ← h_rangeOff_add lo a b]
    exact h_matRefl _
  have h_d2_concat :
      ∀ (L : KhLazyThreeTerm) (E : KhClosedThreeTerm)
        (pOpt : Option (ℕ × KhVec65536 ℕ)) (lo a b : ℕ),
        KhLazyMatches L E →
        lo + a + b ≤ E.n2 →
        piccirilloM1_CheckD2Opt pOpt (L.evalOutRows (khRangeOffset lo a)) = true →
        piccirilloM1_CheckD2Opt pOpt (L.evalOutRows (khRangeOffset (lo + a) b)) = true →
        piccirilloM1_CheckD2Opt pOpt (L.evalOutRows (khRangeOffset lo (a + b))) = true := by
    clear hMatch
    intro L E pOpt lo a b hM hB h1 h2
    cases pOpt with
    | none =>
        unfold piccirilloM1_CheckD2Opt at h1
        cases h1
    | some zp =>
        rcases zp with ⟨z32, iv⟩
        unfold piccirilloM1_CheckD2Opt at h1 h2 ⊢
        dsimp only at h1 h2 ⊢
        have hlt_ab : ∀ k ∈ khRangeOffset lo (a + b), k < E.n2 := by
          intro k hk
          have := h_rangeOff_mem hk
          omega
        have hlt_a : ∀ k ∈ khRangeOffset lo a, k < E.n2 := by
          intro k hk
          have := h_rangeOff_mem hk
          omega
        have hlt_b : ∀ k ∈ khRangeOffset (lo + a) b, k < E.n2 := by
          intro k hk
          have := h_rangeOff_mem hk
          omega
        have h_ev_split :
            L.evalOutRows (khRangeOffset lo (a + b)) =
              L.evalOutRows (khRangeOffset lo a) ++ L.evalOutRows (khRangeOffset (lo + a) b) := by
          rw [hM.2.2.2.2 _ hlt_ab, hM.2.2.2.2 _ hlt_a, hM.2.2.2.2 _ hlt_b,
              h_rangeOff_add lo a b, List.map_append]
        rw [h_ev_split]
        unfold khCheckD2SimdSlice at h1 h2 ⊢
        rw [List.all_append, Bool.and_eq_true]
        exact ⟨h1, h2⟩
  have h_master_m1 :
      ∀ (LM1 : KhLazyThreeTerm) (EM1 : KhClosedThreeTerm)
        (inVec : KhVec65536 (List (ℕ × KhFrac)))
        (inRows : List (List (ℕ × KhFrac)))
        (packOpt : Option (ℕ × KhVec65536 ℕ))
        (hM : KhLazyMatches LM1 EM1)
        (hm1_n1 : LM1.n1 = 1985)
        (hm1_n2 : LM1.n2 = 1179)
        (hInRowsDef : (khRangeOffset 0 1985).map (khVec65536Get inVec) = inRows)
        (hs_in0 : piccirilloM1_DInSliceOpt LM1.evalInRows inVec 0 660 = true)
        (hs_in1 : piccirilloM1_DInSliceOpt LM1.evalInRows inVec 660 660 = true)
        (hs_in2 : piccirilloM1_DInSliceOpt LM1.evalInRows inVec 1320 665 = true)
        (hs_d2_0 : piccirilloM1_CheckD2Opt packOpt (LM1.evalOutRows (khRangeOffset 0 300)) = true)
        (hs_d2_1 : piccirilloM1_CheckD2Opt packOpt (LM1.evalOutRows (khRangeOffset 300 300)) = true)
        (hs_d2_2 : piccirilloM1_CheckD2Opt packOpt (LM1.evalOutRows (khRangeOffset 600 290)) = true)
        (hs_d2_3 : piccirilloM1_CheckD2Opt packOpt (LM1.evalOutRows (khRangeOffset 890 289)) = true),
        khMatRowsEqBool (LM1.evalInRows (khRangeOffset 0 1985)) inRows = true ∧
        piccirilloM1_CheckD2Opt packOpt (LM1.evalOutRows (khRangeOffset 0 600)) = true ∧
        piccirilloM1_CheckD2Opt packOpt (LM1.evalOutRows (khRangeOffset 600 579)) = true := by
    clear hMatch
    intro LM1 EM1 inVec inRows packOpt hM hm1_n1 hm1_n2 hInRowsDef
      hs_in0 hs_in1 hs_in2 hs_d2_0 hs_d2_1 hs_d2_2 hs_d2_3
    have hEM1_n1 : EM1.n1 = 1985 := hM.2.1.symm.trans hm1_n1
    have hEM1_n2 : EM1.n2 = 1179 := hM.2.2.1.symm.trans hm1_n2
    have h_din_1320 : piccirilloM1_DInSliceOpt LM1.evalInRows inVec 0 1320 = true :=
      h_din_concat LM1 EM1 inVec 0 660 660 hM (by omega) hs_in0 hs_in1
    have h_din_1985 : piccirilloM1_DInSliceOpt LM1.evalInRows inVec 0 1985 = true :=
      h_din_concat LM1 EM1 inVec 0 1320 665 hM (by omega) h_din_1320 hs_in2
    rw [← hInRowsDef]
    have hd2_0_600 : piccirilloM1_CheckD2Opt packOpt (LM1.evalOutRows (khRangeOffset 0 600)) = true :=
      h_d2_concat LM1 EM1 packOpt 0 300 300 hM (by omega) hs_d2_0 hs_d2_1
    have hd2_600_579 : piccirilloM1_CheckD2Opt packOpt (LM1.evalOutRows (khRangeOffset 600 579)) = true :=
      h_d2_concat LM1 EM1 packOpt 600 290 289 hM (by omega) hs_d2_2 hs_d2_3
    exact ⟨h_din_1985, hd2_0_600, hd2_600_579⟩
  have h_unpack_dims :
      ∀ (m1_1 m1_2 : ℕ),
        (Nat.beq m1_1 1985 && Nat.beq m1_2 1179) = true →
        m1_1 = 1985 ∧ m1_2 = 1179 := by
    clear hMatch
    intro m1_1 m1_2 hm
    simp only [Bool.and_eq_true, Nat.beq_eq] at hm
    exact hm
  have h_dims_bool :
      (Nat.beq piccirilloM1_LM1.n1 1985 && Nat.beq piccirilloM1_LM1.n2 1179) = true := by
    clear hMatch
    decide +kernel
  have hm_dims := h_unpack_dims piccirilloM1_LM1.n1 piccirilloM1_LM1.n2 h_dims_bool
  exact h_master_m1
    piccirilloM1_LM1
    (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 (-1) (-1))
    piccirilloM1_InVec
    piccirilloM1_InRows
    (khPackInRowsSimd32 1666 1985 piccirilloM1_InRows)
    hMatch hm_dims.1 hm_dims.2 (Eq.refl piccirilloM1_InRows)
    piccirillo_m1_din_slice_0 piccirillo_m1_din_slice_1 piccirillo_m1_din_slice_2
    piccirillo_m1_d2_slice_0 piccirillo_m1_d2_slice_1
    piccirillo_m1_d2_slice_2 piccirillo_m1_d2_slice_3

