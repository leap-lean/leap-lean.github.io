import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert024
import Submission.PiccirilloComputation.Exact71.Cert051

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_band2 (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut) :
    piccirilloD2Lo_CheckFastRange 10000 5000 = true :=
by
  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    clear fOut hOutMap
    intro b hb
    interval_cases b <;> rfl
  have h_ble16_false : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    clear fOut hOutMap
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    omega
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    clear fOut hOutMap
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_nibble_recon : ∀ n : ℕ,
      Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
    clear fOut hOutMap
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
    clear fOut hOutMap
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
    clear fOut hOutMap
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
    clear fOut hOutMap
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
    clear fOut hOutMap
    intro lo len
    unfold khRangeOffset
    rw [h_rangeOff_aux len lo [], List.append_nil]
  have h_rangeOff_add : ∀ lo a b : ℕ,
      khRangeOffset lo (a + b) = khRangeOffset lo a ++ khRangeOffset (lo + a) b := by
    clear fOut hOutMap
    intro lo a b
    rw [h_rangeOff, h_rangeOff, h_rangeOff, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega
  have h_rangeOff_mem : ∀ {lo len x : ℕ}, x ∈ khRangeOffset lo len → x < lo + len := by
    clear fOut hOutMap
    intro lo len x hx
    rw [h_rangeOff, List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi_lt : i < len := List.mem_range.mp hi
    omega
  have h_fast_cat :
      ∀ (pOpt : Option (ℕ × KhVec65536 ℕ))
        (evalRows : List ℕ → List (List (ℕ × KhFrac)))
        (gOut : ℕ → List (ℕ × KhFrac)),
        (∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → evalRows ks = ks.map gOut) →
        ∀ (lo a lo' b ab : ℕ),
          lo + a = lo' →
          a + b = ab →
          lo + ab ≤ 27377 →
          piccirilloCheck71D2Opt pOpt (evalRows (khRangeOffset lo a)) = true →
          piccirilloCheck71D2Opt pOpt (evalRows (khRangeOffset lo' b)) = true →
          piccirilloCheck71D2Opt pOpt (evalRows (khRangeOffset lo ab)) = true := by
    clear fOut hOutMap
    intro pOpt evalRows gOut hMap lo a lo' b ab hlo hab hbnd h1 h2
    subst hlo; subst hab
    cases pOpt with
    | none =>
        unfold piccirilloCheck71D2Opt at h1
        cases h1
    | some zp =>
        rcases zp with ⟨z32, inVec⟩
        unfold piccirilloCheck71D2Opt at h1 h2 ⊢
        dsimp only at h1 h2 ⊢
        have h_mem_a : ∀ k ∈ khRangeOffset lo a, k < 27377 := by
          intro k hk; have := h_rangeOff_mem hk; omega
        have h_mem_b : ∀ k ∈ khRangeOffset (lo + a) b, k < 27377 := by
          intro k hk; have := h_rangeOff_mem hk; omega
        have h_mem_ab : ∀ k ∈ khRangeOffset lo (a + b), k < 27377 := by
          intro k hk; have := h_rangeOff_mem hk; omega
        rw [hMap _ h_mem_a] at h1
        rw [hMap _ h_mem_b] at h2
        rw [hMap _ h_mem_ab, h_rangeOff_add lo a b, List.map_append]
        unfold khCheckD2SimdSlice at h1 h2 ⊢
        rw [List.all_append, Bool.and_eq_true]
        exact ⟨h1, h2⟩
  have h_cat_range :
      ∀ (lo a lo' b ab : ℕ),
        lo + a = lo' →
        a + b = ab →
        lo + ab ≤ 27377 →
        piccirilloD2Lo_CheckFastRange lo a = true →
        piccirilloD2Lo_CheckFastRange lo' b = true →
        piccirilloD2Lo_CheckFastRange lo ab = true :=
    fun lo a lo' b ab =>
      h_fast_cat piccirilloD2Lo_FastPack71 piccirilloL71.evalOutRows fOut hOutMap lo a lo' b ab
  have hp0 : piccirilloD2Lo_CheckFastRange 10000 730 = true :=
    h_cat_range 10000 379 10379 351 730 rfl rfl (by decide) piccirillo_d2_lo_b2_s0 piccirillo_d2_lo_b2_s1
  have hp1 : piccirilloD2Lo_CheckFastRange 10730 651 = true :=
    h_cat_range 10730 319 11049 332 651 rfl rfl (by decide) piccirillo_d2_lo_b2_s2 piccirillo_d2_lo_b2_s3
  have hp2 : piccirilloD2Lo_CheckFastRange 11381 810 = true :=
    h_cat_range 11381 416 11797 394 810 rfl rfl (by decide) piccirillo_d2_lo_b2_s4 piccirillo_d2_lo_b2_s5
  have hp3 : piccirilloD2Lo_CheckFastRange 12191 754 = true :=
    h_cat_range 12191 311 12502 443 754 rfl rfl (by decide) piccirillo_d2_lo_b2_s6 piccirillo_d2_lo_b2_s7
  have hp4 : piccirilloD2Lo_CheckFastRange 12945 514 = true :=
    h_cat_range 12945 255 13200 259 514 rfl rfl (by decide) piccirillo_d2_lo_b2_s8 piccirillo_d2_lo_b2_s9
  have hp5 : piccirilloD2Lo_CheckFastRange 13459 610 = true :=
    h_cat_range 13459 335 13794 275 610 rfl rfl (by decide) piccirillo_d2_lo_b2_s10 piccirillo_d2_lo_b2_s11
  have hp6 : piccirilloD2Lo_CheckFastRange 14069 441 = true :=
    h_cat_range 14069 183 14252 258 441 rfl rfl (by decide) piccirillo_d2_lo_b2_s12 piccirillo_d2_lo_b2_s13
  have hp7 : piccirilloD2Lo_CheckFastRange 14510 490 = true :=
    h_cat_range 14510 224 14734 266 490 rfl rfl (by decide) piccirillo_d2_lo_b2_s14 piccirillo_d2_lo_b2_s15
  have hq0 : piccirilloD2Lo_CheckFastRange 10000 1381 = true :=
    h_cat_range 10000 730 10730 651 1381 rfl rfl (by decide) hp0 hp1
  have hq1 : piccirilloD2Lo_CheckFastRange 11381 1564 = true :=
    h_cat_range 11381 810 12191 754 1564 rfl rfl (by decide) hp2 hp3
  have hq2 : piccirilloD2Lo_CheckFastRange 12945 1124 = true :=
    h_cat_range 12945 514 13459 610 1124 rfl rfl (by decide) hp4 hp5
  have hq3 : piccirilloD2Lo_CheckFastRange 14069 931 = true :=
    h_cat_range 14069 441 14510 490 931 rfl rfl (by decide) hp6 hp7
  have ho0 : piccirilloD2Lo_CheckFastRange 10000 2945 = true :=
    h_cat_range 10000 1381 11381 1564 2945 rfl rfl (by decide) hq0 hq1
  have ho1 : piccirilloD2Lo_CheckFastRange 12945 2055 = true :=
    h_cat_range 12945 1124 14069 931 2055 rfl rfl (by decide) hq2 hq3
  exact h_cat_range 10000 2945 12945 2055 5000 rfl rfl (by decide) ho0 ho1

