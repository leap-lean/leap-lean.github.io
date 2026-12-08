import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert011
import Submission.PiccirilloComputation.Exact71.Cert023

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_band0 (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut) :
    piccirilloD2Lo_CheckFastRange 0 5000 = true :=
by
  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    clear hOutMap fOut
    intro b hb
    interval_cases b <;> rfl
  have h_ble16_false : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    clear hOutMap fOut
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    omega
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    clear hOutMap fOut
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_nibble_recon : ∀ n : ℕ,
      Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
    clear hOutMap fOut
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
    clear hOutMap fOut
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
    clear hOutMap fOut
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
    clear hOutMap fOut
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
    clear hOutMap fOut
    intro lo len
    unfold khRangeOffset
    rw [h_rangeOff_aux len lo [], List.append_nil]
  have h_rangeOff_add : ∀ lo a b : ℕ,
      khRangeOffset lo (a + b) = khRangeOffset lo a ++ khRangeOffset (lo + a) b := by
    clear hOutMap fOut
    intro lo a b
    rw [h_rangeOff, h_rangeOff, h_rangeOff, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega
  have h_rangeOff_mem : ∀ {lo len x : ℕ}, x ∈ khRangeOffset lo len → x < lo + len := by
    clear hOutMap fOut
    intro lo len x hx
    rw [h_rangeOff, List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi_lt : i < len := List.mem_range.mp hi
    omega
  have h_d2_append : ∀ (n1 z32 : ℕ) (inVec : KhVec65536 ℕ)
      (s1 s2 : List (List (ℕ × KhFrac))),
      khCheckD2SimdSlice n1 z32 inVec s1 = true →
      khCheckD2SimdSlice n1 z32 inVec s2 = true →
      khCheckD2SimdSlice n1 z32 inVec (s1 ++ s2) = true := by
    clear hOutMap fOut
    intro n1 z32 inVec s1 s2 h1 h2
    unfold khCheckD2SimdSlice at *
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  have h_opt_cat :
      ∀ (evalOut : List ℕ → List (List (ℕ × KhFrac)))
        (f : ℕ → List (ℕ × KhFrac))
        (pOpt : Option (ℕ × KhVec65536 ℕ)),
        (∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → evalOut ks = ks.map f) →
        ∀ (lo a b lo' ab : ℕ),
          lo + a = lo' →
          a + b = ab →
          lo + ab ≤ 27377 →
          piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset lo a)) = true →
          piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset lo' b)) = true →
          piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset lo ab)) = true := by
    clear hOutMap fOut
    intro evalOut f pOpt hMap lo a b lo' ab hlo' hab hbnd ha hb
    subst hlo'
    subst hab
    cases pOpt with
    | none =>
        unfold piccirilloCheck71D2Opt at ha
        cases ha
    | some zp =>
        rcases zp with ⟨z32, inVec⟩
        unfold piccirilloCheck71D2Opt at ha hb ⊢
        have hlt_ab : ∀ k ∈ khRangeOffset lo (a + b), k < 27377 := by
          intro k hk; have := h_rangeOff_mem hk; omega
        have hlt_a : ∀ k ∈ khRangeOffset lo a, k < 27377 := by
          intro k hk; have := h_rangeOff_mem hk; omega
        have hlt_b : ∀ k ∈ khRangeOffset (lo + a) b, k < 27377 := by
          intro k hk; have := h_rangeOff_mem hk; omega
        rw [hMap (khRangeOffset lo (a + b)) hlt_ab,
            h_rangeOff_add lo a b, List.map_append,
            ← hMap (khRangeOffset lo a) hlt_a,
            ← hMap (khRangeOffset (lo + a) b) hlt_b]
        exact h_d2_append 7955 z32 inVec _ _ ha hb
  have h_chain8 :
      ∀ (evalOut : List ℕ → List (List (ℕ × KhFrac)))
        (f : ℕ → List (ℕ × KhFrac))
        (pOpt : Option (ℕ × KhVec65536 ℕ)),
        (∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → evalOut ks = ks.map f) →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 0 652)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 652 553)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 1205 697)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 1902 708)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 2610 671)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 3281 629)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 3910 550)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 4460 540)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 0 5000)) = true := by
    clear hOutMap fOut
    intro evalOut f pOpt hMap h0 h1 h2 h3 h4 h5 h6 h7
    have h01 := h_opt_cat evalOut f pOpt hMap 0 652 553 652 1205 rfl rfl (by omega) h0 h1
    have h23 := h_opt_cat evalOut f pOpt hMap 1205 697 708 1902 1405 rfl rfl (by omega) h2 h3
    have h45 := h_opt_cat evalOut f pOpt hMap 2610 671 629 3281 1300 rfl rfl (by omega) h4 h5
    have h67 := h_opt_cat evalOut f pOpt hMap 3910 550 540 4460 1090 rfl rfl (by omega) h6 h7
    have h03 := h_opt_cat evalOut f pOpt hMap 0 1205 1405 1205 2610 rfl rfl (by omega) h01 h23
    have h47 := h_opt_cat evalOut f pOpt hMap 2610 1300 1090 3910 2390 rfl rfl (by omega) h45 h67
    exact h_opt_cat evalOut f pOpt hMap 0 2610 2390 2610 5000 rfl rfl (by omega) h03 h47
  exact h_chain8 piccirilloL71.evalOutRows fOut piccirilloD2Lo_FastPack71 hOutMap
    piccirillo_d2_lo_b0_s0 piccirillo_d2_lo_b0_s1
    piccirillo_d2_lo_b0_s2 piccirillo_d2_lo_b0_s3
    piccirillo_d2_lo_b0_s4 piccirillo_d2_lo_b0_s5
    piccirillo_d2_lo_b0_s6 piccirillo_d2_lo_b0_s7

