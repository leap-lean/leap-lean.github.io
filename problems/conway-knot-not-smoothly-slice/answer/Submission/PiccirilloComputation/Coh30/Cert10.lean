import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert09
import Submission.PiccirilloComputation.TL5Late.Cert118

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_coh30_out_slices_lo (hMatch : KhLazyMatches piccirilloCoh30_L30
      (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 3 0)) :
    khCheckIntCohOutSlice piccirilloCoh30_L30 piccirilloCoh30_XVec30 0 3300 = true ∧
    khCheckIntCohOutSlice piccirilloCoh30_L30 piccirilloCoh30_XVec30 3300 3300 = true :=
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
  have h_slice_cat :
      ∀ (L : KhLazyThreeTerm) (E : KhClosedThreeTerm) (xv : KhVec65536 ℤ),
        KhLazyMatches L E →
        ∀ (lo a b lo' ab : ℕ),
          lo + a = lo' →
          a + b = ab →
          lo + ab ≤ E.n2 →
          khCheckIntCohOutSlice L xv lo a = true →
          khCheckIntCohOutSlice L xv lo' b = true →
          khCheckIntCohOutSlice L xv lo ab = true := by
    clear hMatch
    intro L E xv hM lo a b lo' ab hlo' hab hbnd ha hb
    subst hlo'
    subst hab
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
    have h_rows_eq :
        L.evalOutRows (khRangeOffset lo (a + b)) =
          L.evalOutRows (khRangeOffset lo a) ++ L.evalOutRows (khRangeOffset (lo + a) b) := by
      rw [hM.2.2.2.2 (khRangeOffset lo (a + b)) hlt_ab,
          hM.2.2.2.2 (khRangeOffset lo a) hlt_a,
          hM.2.2.2.2 (khRangeOffset (lo + a) b) hlt_b,
          h_rangeOff_add lo a b, List.map_append]
    unfold khCheckIntCohOutSlice at ha hb ⊢
    dsimp only at ha hb ⊢
    have ⟨ha_len, ha_all⟩ := (Bool.and_eq_true _ _).mp ha
    have ⟨hb_len, hb_all⟩ := (Bool.and_eq_true _ _).mp hb
    rw [h_rows_eq, List.length_append, List.all_append,
        Nat.beq_eq.mp ha_len, Nat.beq_eq.mp hb_len, ha_all, hb_all,
        Nat.beq_eq.mpr (rfl : a + b = a + b)]
    rfl
  have h_chain :
      ∀ (L : KhLazyThreeTerm) (E : KhClosedThreeTerm) (xv : KhVec65536 ℤ),
        KhLazyMatches L E →
        Nat.beq L.n2 13069 = true →
        khCheckIntCohOutSlice L xv 0 1077 = true →
        khCheckIntCohOutSlice L xv 1077 944 = true →
        khCheckIntCohOutSlice L xv 2021 607 = true →
        khCheckIntCohOutSlice L xv 2628 672 = true →
        khCheckIntCohOutSlice L xv 3300 758 = true →
        khCheckIntCohOutSlice L xv 4058 742 = true →
        khCheckIntCohOutSlice L xv 4800 610 = true →
        khCheckIntCohOutSlice L xv 5410 610 = true →
        khCheckIntCohOutSlice L xv 6020 580 = true →
        khCheckIntCohOutSlice L xv 0 3300 = true ∧
        khCheckIntCohOutSlice L xv 3300 3300 = true := by
    clear hMatch
    intro L E xv hM hn2 hs00 hs01 hs02 hs03 hs10 hs11 hs12 hs13 hs14
    have hE_n2 : E.n2 = 13069 := hM.2.2.1.symm.trans (Nat.beq_eq.mp hn2)
    have hb0_2021 := h_slice_cat L E xv hM 0 1077 944 1077 2021 rfl rfl (by omega) hs00 hs01
    have hb0_2628 := h_slice_cat L E xv hM 0 2021 607 2021 2628 rfl rfl (by omega) hb0_2021 hs02
    have hb0_3300 := h_slice_cat L E xv hM 0 2628 672 2628 3300 rfl rfl (by omega) hb0_2628 hs03
    have hb1_1500 := h_slice_cat L E xv hM 3300 758 742 4058 1500 rfl rfl (by omega) hs10 hs11
    have hb1_2110 := h_slice_cat L E xv hM 3300 1500 610 4800 2110 rfl rfl (by omega) hb1_1500 hs12
    have hb1_2720 := h_slice_cat L E xv hM 3300 2110 610 5410 2720 rfl rfl (by omega) hb1_2110 hs13
    have hb1_3300 := h_slice_cat L E xv hM 3300 2720 580 6020 3300 rfl rfl (by omega) hb1_2720 hs14
    exact ⟨hb0_3300, hb1_3300⟩
  have h_n2_bool : Nat.beq piccirilloCoh30_L30.n2 13069 = true := by
    clear hMatch h_nib h_ble16_false h_land15 h_nibble_recon h_hex h_rNat
      h_rangeOff_aux h_rangeOff h_rangeOff_add h_rangeOff_mem h_slice_cat h_chain
    decide +kernel
  exact h_chain piccirilloCoh30_L30
    (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 3 0)
    piccirilloCoh30_XVec30 hMatch h_n2_bool
    piccirillo_coh30_out_b0_s0 piccirillo_coh30_out_b0_s1
    piccirillo_coh30_out_b0_s2 piccirillo_coh30_out_b0_s3
    piccirillo_coh30_out_b1_s0 piccirillo_coh30_out_b1_s1
    piccirillo_coh30_out_b1_s2 piccirillo_coh30_out_b1_s3
    piccirillo_coh30_out_b1_s4

