import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Assembly.Prep02
import Submission.PiccirilloComputation.Coh30.Cert31
import Submission.PiccirilloComputation.Exact71.Cert009

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact71_din_and_gf3_in : khMatRowsEqBool (piccirilloL71.evalInRows (khRangeOffset 0 4500))
      ((khRangeOffset 0 4500).map (khVec65536Get piccirilloE71InVec)) = true ∧
    khMatRowsEqBool (piccirilloL71.evalInRows (khRangeOffset 4500 3455))
      ((khRangeOffset 4500 3455).map (khVec65536Get piccirilloE71InVec)) = true ∧
    khCheckGf3SubmatFullRank 1393 7955 piccirilloE71EvalInFast piccirilloPiv71InWords = some 1302 :=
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
  have h_boolRefl : ∀ b : Bool, khBoolEq b b = true := by
    intro b
    cases b <;> rfl
  have h_fracRefl : ∀ f : KhFrac, khFracEqBool f f = true := by
    rintro ⟨p, n, d⟩
    unfold khFracEqBool
    simp [h_boolRefl, Nat.beq_refl]
  have h_lcRefl : ∀ l : KhCobLinComb, khLcEqBool l l = true := by
    intro l
    induction l with
    | nil => rfl
    | cons p ls ih =>
        rcases p with ⟨m, f⟩
        unfold khLcEqBool
        simp [Nat.beq_refl, h_fracRefl, ih]
  have h_matRefl : ∀ xs : List (List (ℕ × KhFrac)), khMatRowsEqBool xs xs = true := by
    intro xs
    induction xs with
    | nil => rfl
    | cons r rs ih =>
        unfold khMatRowsEqBool
        simp [h_lcRefl, ih]
  have h_evalIn_split3 :
      ∀ (L : KhLazyThreeTerm) (E : KhClosedThreeTerm) (lo a b c : ℕ),
        KhLazyMatches L E →
        E.n1 = 7955 →
        lo + (a + b + c) ≤ 7955 →
        L.evalInRows (khRangeOffset lo (a + b + c)) =
          (L.evalInRows (khRangeOffset lo a) ++ L.evalInRows (khRangeOffset (lo + a) b)) ++
            L.evalInRows (khRangeOffset (lo + a + b) c) := by
    intro L E lo a b c hM hEn1 hBound
    have hlt_all : ∀ j ∈ khRangeOffset lo (a + b + c), j < E.n1 := by
      intro j hj; have := h_rangeOff_mem hj; omega
    have hlt_a : ∀ j ∈ khRangeOffset lo a, j < E.n1 := by
      intro j hj; have := h_rangeOff_mem hj; omega
    have hlt_b : ∀ j ∈ khRangeOffset (lo + a) b, j < E.n1 := by
      intro j hj; have := h_rangeOff_mem hj; omega
    have hlt_c : ∀ j ∈ khRangeOffset (lo + a + b) c, j < E.n1 := by
      intro j hj; have := h_rangeOff_mem hj; omega
    have h_ro :
        khRangeOffset lo (a + b + c) =
          (khRangeOffset lo a ++ khRangeOffset (lo + a) b) ++ khRangeOffset (lo + a + b) c := by
      rw [h_rangeOff_add lo (a + b) c, h_rangeOff_add lo a b, ← Nat.add_assoc lo a b]
    rw [hM.2.2.2.1 _ hlt_all, hM.2.2.2.1 _ hlt_a, hM.2.2.2.1 _ hlt_b, hM.2.2.2.1 _ hlt_c,
        h_ro, List.map_append, List.map_append]
  have h_unpack_meta_in71 :
      ∀ (n1 : ℕ) (bVL bVR : Bool),
        (Nat.beq n1 7955 && (bVL && bVR)) = true →
        n1 = 7955 ∧ bVL = true ∧ bVR = true := by
    intro n1 bVL bVR hm
    simp only [Bool.and_eq_true, Nat.beq_eq] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2⟩
  have h_meta_in71 :
      (Nat.beq piccirilloL71.n1 7955 &&
       (khValidDiffSrcBool piccirilloDecodedTL5 &&
        khValidDiffSrcBool piccirilloDecodedTR5)) = true := by
    decide +kernel
  obtain ⟨hn1, hValidL, hValidR⟩ := h_unpack_meta_in71
    piccirilloL71.n1
    (khValidDiffSrcBool piccirilloDecodedTL5)
    (khValidDiffSrcBool piccirilloDecodedTR5)
    h_meta_in71
  have hMatch71 : KhLazyMatches piccirilloL71
      (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1) :=
    kh_closed_pair_lazy_matches_valid
      piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1 hValidL hValidR
  have hE71_n1 :
      (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1).n1 = 7955 :=
    hMatch71.2.1.symm.trans hn1
  have hb1_pair := (Bool.and_eq_true _ _).mp piccirillo_din71_bridge_1
  have hb1_lo := hb1_pair.1
  have hb1_hi := hb1_pair.2
  have h_eq_lo :
      piccirilloL71.evalInRows (khRangeOffset 0 4500) =
        (khRangeOffset 0 4500).map (khVec65536Get piccirilloE71InVec) := by
    have h_sp := h_evalIn_split3 piccirilloL71
      (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1)
      0 1800 1526 1174 hMatch71 hE71_n1 (by decide)
    have h4500 : (1800 : ℕ) + 1526 + 1174 = 4500 := rfl
    have h3326 : (0 : ℕ) + 1800 + 1526 = 3326 := rfl
    have h1800 : (0 : ℕ) + 1800 = 1800 := rfl
    rw [h4500, h3326, h1800] at h_sp
    rw [h_sp,
        h_matEq _ _ piccirillo_din71_eval_0,
        h_matEq _ _ piccirillo_din71_eval_1,
        h_matEq _ _ piccirillo_din71_eval_2,
        h_matEq _ _ piccirillo_din71_bridge_0,
        h_matEq _ _ hb1_lo,
        ← List.map_append]
    have h_ro2 : khRangeOffset 0 3326 ++ khRangeOffset 3326 1174 = khRangeOffset 0 4500 := by
      have ha : (3326 : ℕ) + 1174 = 4500 := rfl
      have hb : (0 : ℕ) + 3326 = 3326 := rfl
      rw [← ha, h_rangeOff_add 0 3326 1174, hb]
    rw [h_ro2]
  have hc1 :
      khMatRowsEqBool (piccirilloL71.evalInRows (khRangeOffset 0 4500))
        ((khRangeOffset 0 4500).map (khVec65536Get piccirilloE71InVec)) = true := by
    rw [h_eq_lo]
    exact h_matRefl _
  have h_eq_hi :
      piccirilloL71.evalInRows (khRangeOffset 4500 3455) =
        (khRangeOffset 4500 3455).map (khVec65536Get piccirilloE71InVec) := by
    have h_sp := h_evalIn_split3 piccirilloL71
      (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1)
      4500 1350 1250 855 hMatch71 hE71_n1 (by decide)
    have h3455 : (1350 : ℕ) + 1250 + 855 = 3455 := rfl
    have h7100 : (4500 : ℕ) + 1350 + 1250 = 7100 := rfl
    have h5850 : (4500 : ℕ) + 1350 = 5850 := rfl
    rw [h3455, h7100, h5850] at h_sp
    rw [h_sp,
        h_matEq _ _ piccirillo_din71_eval_3,
        h_matEq _ _ piccirillo_din71_eval_4,
        h_matEq _ _ piccirillo_din71_eval_5,
        List.append_assoc,
        h_matEq _ _ hb1_hi,
        h_matEq _ _ piccirillo_din71_bridge_2,
        ← List.map_append]
    have h_ro2 : khRangeOffset 4500 1350 ++ khRangeOffset 5850 2105 = khRangeOffset 4500 3455 := by
      have ha : (1350 : ℕ) + 2105 = 3455 := rfl
      have hb : (4500 : ℕ) + 1350 = 5850 := rfl
      rw [← ha, h_rangeOff_add 4500 1350 2105, hb]
    rw [h_ro2]
  have hc2 :
      khMatRowsEqBool (piccirilloL71.evalInRows (khRangeOffset 4500 3455))
        ((khRangeOffset 4500 3455).map (khVec65536Get piccirilloE71InVec)) = true := by
    rw [h_eq_hi]
    exact h_matRefl _
  exact ⟨hc1, hc2, piccirillo_din71_gf3_rank⟩

