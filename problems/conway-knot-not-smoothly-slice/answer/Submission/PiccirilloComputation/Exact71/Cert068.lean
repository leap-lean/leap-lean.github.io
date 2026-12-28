import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert035
import Submission.PiccirilloComputation.Exact71.Cert066

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_band0 (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut) :
    piccirilloD2Hi_CheckFastRange 15000 5000 = true :=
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
        piccirilloD2Hi_CheckFastRange lo a = true →
        piccirilloD2Hi_CheckFastRange lo' b = true →
        piccirilloD2Hi_CheckFastRange lo ab = true :=
    fun lo a lo' b ab =>
      h_fast_cat piccirilloD2Lo_FastPack71 piccirilloL71.evalOutRows fOut hOutMap lo a lo' b ab
  have hp0 : piccirilloD2Hi_CheckFastRange 15000 981 = true :=
    h_cat_range 15000 569 15569 412 981 rfl rfl (by decide)
      piccirillo_d2_hi_b0_s0 piccirillo_d2_hi_b0_s1
  have hp1 : piccirilloD2Hi_CheckFastRange 15981 823 = true :=
    h_cat_range 15981 436 16417 387 823 rfl rfl (by decide)
      piccirillo_d2_hi_b0_s2 piccirillo_d2_hi_b0_s3
  have hp2 : piccirilloD2Hi_CheckFastRange 16804 848 = true :=
    h_cat_range 16804 366 17170 482 848 rfl rfl (by decide)
      piccirillo_d2_hi_b0_s4 piccirillo_d2_hi_b0_s5
  have hp3 : piccirilloD2Hi_CheckFastRange 17652 968 = true :=
    h_cat_range 17652 526 18178 442 968 rfl rfl (by decide)
      piccirillo_d2_hi_b0_s6 piccirillo_d2_hi_b0_s7
  have hp4 : piccirilloD2Hi_CheckFastRange 18620 741 = true :=
    h_cat_range 18620 393 19013 348 741 rfl rfl (by decide)
      piccirillo_d2_hi_b0_s8 piccirillo_d2_hi_b0_s9
  have hp5 : piccirilloD2Hi_CheckFastRange 19361 639 = true :=
    h_cat_range 19361 273 19634 366 639 rfl rfl (by decide)
      piccirillo_d2_hi_b0_s10 piccirillo_d2_hi_b0_s11
  have hq0 : piccirilloD2Hi_CheckFastRange 15000 1804 = true :=
    h_cat_range 15000 981 15981 823 1804 rfl rfl (by decide) hp0 hp1
  have hq1 : piccirilloD2Hi_CheckFastRange 16804 1816 = true :=
    h_cat_range 16804 848 17652 968 1816 rfl rfl (by decide) hp2 hp3
  have hq2 : piccirilloD2Hi_CheckFastRange 18620 1380 = true :=
    h_cat_range 18620 741 19361 639 1380 rfl rfl (by decide) hp4 hp5
  have ho0 : piccirilloD2Hi_CheckFastRange 15000 3620 = true :=
    h_cat_range 15000 1804 16804 1816 3620 rfl rfl (by decide) hq0 hq1
  exact h_cat_range 15000 3620 18620 1380 5000 rfl rfl (by decide) ho0 hq2

