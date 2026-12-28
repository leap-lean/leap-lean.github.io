import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert21
import Submission.PiccirilloComputation.TL5Late.Cert119

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_coh30_out_slices_hi (hMatch : KhLazyMatches piccirilloCoh30_L30
      (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 3 0)) :
    khCheckIntCohOutSlice piccirilloCoh30_L30 piccirilloCoh30_XVec30 6600 3300 = true ∧
    khCheckIntCohOutSlice piccirilloCoh30_L30 piccirilloCoh30_XVec30 9900 3169 = true :=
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
  have h_slice_cat : ∀ (L : KhLazyThreeTerm) (E : KhClosedThreeTerm) (xv : KhVec65536 ℤ),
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
    have hlt_ab : ∀ k ∈ khRangeOffset lo ab, k < E.n2 := by
      intro k hk
      have hk_lt := h_rangeOff_mem hk
      omega
    have hlt_a : ∀ k ∈ khRangeOffset lo a, k < E.n2 := by
      intro k hk
      have hk_lt := h_rangeOff_mem hk
      omega
    have hlt_b : ∀ k ∈ khRangeOffset lo' b, k < E.n2 := by
      intro k hk
      have hk_lt := h_rangeOff_mem hk
      omega
    have h_ro_eq : khRangeOffset lo ab = khRangeOffset lo a ++ khRangeOffset lo' b := by
      rw [← hab, ← hlo', h_rangeOff_add]
    have h_eval_eq :
        L.evalOutRows (khRangeOffset lo ab) =
          L.evalOutRows (khRangeOffset lo a) ++ L.evalOutRows (khRangeOffset lo' b) := by
      rw [hM.2.2.2.2 (khRangeOffset lo ab) hlt_ab,
          hM.2.2.2.2 (khRangeOffset lo a) hlt_a,
          hM.2.2.2.2 (khRangeOffset lo' b) hlt_b,
          h_ro_eq, List.map_append]
    unfold khCheckIntCohOutSlice at ha hb ⊢
    dsimp only at ha hb ⊢
    have ⟨hlen_a_beq, hall_a⟩ := (Bool.and_eq_true _ _).mp ha
    have ⟨hlen_b_beq, hall_b⟩ := (Bool.and_eq_true _ _).mp hb
    have hlen_a : (L.evalOutRows (khRangeOffset lo a)).length = a := Nat.beq_eq.mp hlen_a_beq
    have hlen_b : (L.evalOutRows (khRangeOffset lo' b)).length = b := Nat.beq_eq.mp hlen_b_beq
    rw [h_eval_eq, List.length_append, hlen_a, hlen_b, hab, List.all_append, hall_a, hall_b]
    simp only [Bool.and_true, Nat.beq_eq]
  have h_chain :
      ∀ (L : KhLazyThreeTerm) (E : KhClosedThreeTerm) (xv : KhVec65536 ℤ),
        KhLazyMatches L E →
        Nat.beq L.n2 13069 = true →
        khCheckIntCohOutSlice L xv 6600 661 = true →
        khCheckIntCohOutSlice L xv 7261 554 = true →
        khCheckIntCohOutSlice L xv 7815 691 = true →
        khCheckIntCohOutSlice L xv 8506 695 = true →
        khCheckIntCohOutSlice L xv 9201 699 = true →
        khCheckIntCohOutSlice L xv 9900 432 = true →
        khCheckIntCohOutSlice L xv 10332 441 = true →
        khCheckIntCohOutSlice L xv 10773 321 = true →
        khCheckIntCohOutSlice L xv 11094 610 = true →
        khCheckIntCohOutSlice L xv 11704 544 = true →
        khCheckIntCohOutSlice L xv 12248 513 = true →
        khCheckIntCohOutSlice L xv 12761 308 = true →
        khCheckIntCohOutSlice L xv 6600 3300 = true ∧
        khCheckIntCohOutSlice L xv 9900 3169 = true := by
    clear hMatch
    intro L E xv hM hn2 hb20 hb21 hb22 hb23 hb24 hb30 hb31 hb32 hb33 hb34 hb35 hb36
    have hE_n2 : E.n2 = 13069 := hM.2.2.1.symm.trans (Nat.beq_eq.mp hn2)
    have hb2_1215 := h_slice_cat L E xv hM 6600 661 554 7261 1215 rfl rfl (by omega) hb20 hb21
    have hb2_1906 := h_slice_cat L E xv hM 6600 1215 691 7815 1906 rfl rfl (by omega) hb2_1215 hb22
    have hb2_2601 := h_slice_cat L E xv hM 6600 1906 695 8506 2601 rfl rfl (by omega) hb2_1906 hb23
    have hb2_3300 := h_slice_cat L E xv hM 6600 2601 699 9201 3300 rfl rfl (by omega) hb2_2601 hb24
    have hb3_873 := h_slice_cat L E xv hM 9900 432 441 10332 873 rfl rfl (by omega) hb30 hb31
    have hb3_1194 := h_slice_cat L E xv hM 9900 873 321 10773 1194 rfl rfl (by omega) hb3_873 hb32
    have hb3_1804 := h_slice_cat L E xv hM 9900 1194 610 11094 1804 rfl rfl (by omega) hb3_1194 hb33
    have hb3_2348 := h_slice_cat L E xv hM 9900 1804 544 11704 2348 rfl rfl (by omega) hb3_1804 hb34
    have hb3_2861 := h_slice_cat L E xv hM 9900 2348 513 12248 2861 rfl rfl (by omega) hb3_2348 hb35
    have hb3_3169 := h_slice_cat L E xv hM 9900 2861 308 12761 3169 rfl rfl (by omega) hb3_2861 hb36
    exact ⟨hb2_3300, hb3_3169⟩
  have h_n2_bool : Nat.beq piccirilloCoh30_L30.n2 13069 = true := by
    clear hMatch h_nib h_ble16_false h_land15 h_nibble_recon h_hex h_rNat
      h_rangeOff_aux h_rangeOff h_rangeOff_add h_rangeOff_mem h_slice_cat h_chain
    decide +kernel
  exact h_chain piccirilloCoh30_L30
    (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 3 0)
    piccirilloCoh30_XVec30 hMatch h_n2_bool
    piccirillo_coh30_out_b2_s0 piccirillo_coh30_out_b2_s1
    piccirillo_coh30_out_b2_s2 piccirillo_coh30_out_b2_s3
    piccirillo_coh30_out_b2_s4
    piccirillo_coh30_out_b3_s0 piccirillo_coh30_out_b3_s1
    piccirillo_coh30_out_b3_s2 piccirillo_coh30_out_b3_s3
    piccirillo_coh30_out_b3_s4 piccirillo_coh30_out_b3_s5
    piccirillo_coh30_out_b3_s6

