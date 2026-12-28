import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert015
import Submission.PiccirilloComputation.Exact71.Cert033

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_band1 (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut) :
    piccirilloD2Lo_CheckFastRange 5000 5000 = true :=
by
  have h_chain10 :
      ∀ (evalOut : List ℕ → List (List (ℕ × KhFrac)))
        (f : ℕ → List (ℕ × KhFrac))
        (pOpt : Option (ℕ × KhVec65536 ℕ)),
        (∀ ks : List ℕ, (∀ k ∈ ks, k < 27377) → evalOut ks = ks.map f) →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 5000 576)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 5576 558)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 6134 555)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 6689 520)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 7209 516)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 7725 557)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 8282 380)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 8662 307)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 8969 569)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 9538 462)) = true →
        piccirilloCheck71D2Opt pOpt (evalOut (khRangeOffset 5000 5000)) = true := by
    clear fOut hOutMap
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
    have h_step :
        ∀ (ev : List ℕ → List (List (ℕ × KhFrac)))
          (fn : ℕ → List (ℕ × KhFrac))
          (pk : Option (ℕ × KhVec65536 ℕ)),
          (∀ ks : List ℕ, (∀ k ∈ ks, k < 27377) → ev ks = ks.map fn) →
          ∀ (lo a b lo' ab : ℕ),
            lo + a = lo' →
            a + b = ab →
            lo + ab ≤ 27377 →
            piccirilloCheck71D2Opt pk (ev (khRangeOffset lo a)) = true →
            piccirilloCheck71D2Opt pk (ev (khRangeOffset lo' b)) = true →
            piccirilloCheck71D2Opt pk (ev (khRangeOffset lo ab)) = true := by
      intro ev fn pk hMap lo a b lo' ab hlo' hab hub h1 h2
      subst hlo'
      subst hab
      cases pk with
      | none =>
          unfold piccirilloCheck71D2Opt at h1
          cases h1
      | some zp =>
          rcases zp with ⟨z32, inVec⟩
          unfold piccirilloCheck71D2Opt khCheckD2SimdSlice at h1 h2 ⊢
          dsimp only at h1 h2 ⊢
          have h_a : ∀ k ∈ khRangeOffset lo a, k < 27377 := by
            intro k hk
            have hlt := h_rangeOff_mem hk
            omega
          have h_b : ∀ k ∈ khRangeOffset (lo + a) b, k < 27377 := by
            intro k hk
            have hlt := h_rangeOff_mem hk
            omega
          have h_ab : ∀ k ∈ khRangeOffset lo (a + b), k < 27377 := by
            intro k hk
            have hlt := h_rangeOff_mem hk
            omega
          rw [hMap _ h_a] at h1
          rw [hMap _ h_b] at h2
          rw [hMap _ h_ab, h_rangeOff_add lo a b, List.map_append, List.all_append, Bool.and_eq_true]
          exact ⟨h1, h2⟩
    intro evalOut f pOpt hMap hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9
    have hc1 := h_step evalOut f pOpt hMap 5000 576 558 5576 1134 rfl rfl (by omega) hs0 hs1
    have hc2 := h_step evalOut f pOpt hMap 5000 1134 555 6134 1689 rfl rfl (by omega) hc1 hs2
    have hc3 := h_step evalOut f pOpt hMap 5000 1689 520 6689 2209 rfl rfl (by omega) hc2 hs3
    have hc4 := h_step evalOut f pOpt hMap 5000 2209 516 7209 2725 rfl rfl (by omega) hc3 hs4
    have hc5 := h_step evalOut f pOpt hMap 5000 2725 557 7725 3282 rfl rfl (by omega) hc4 hs5
    have hc6 := h_step evalOut f pOpt hMap 5000 3282 380 8282 3662 rfl rfl (by omega) hc5 hs6
    have hc7 := h_step evalOut f pOpt hMap 5000 3662 307 8662 3969 rfl rfl (by omega) hc6 hs7
    have hc8 := h_step evalOut f pOpt hMap 5000 3969 569 8969 4538 rfl rfl (by omega) hc7 hs8
    exact h_step evalOut f pOpt hMap 5000 4538 462 9538 5000 rfl rfl (by omega) hc8 hs9
  exact h_chain10
    piccirilloL71.evalOutRows fOut piccirilloD2Lo_FastPack71 hOutMap
    piccirillo_d2_lo_b1_s0
    piccirillo_d2_lo_b1_s1
    piccirillo_d2_lo_b1_s2
    piccirillo_d2_lo_b1_s3
    piccirillo_d2_lo_b1_s4
    piccirillo_d2_lo_b1_s5
    piccirillo_d2_lo_b1_s6
    piccirillo_d2_lo_b1_s7
    piccirillo_d2_lo_b1_s8
    piccirillo_d2_lo_b1_s9

