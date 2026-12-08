import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert068
import Submission.PiccirilloComputation.Exact71.Cert092

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_band2 (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut)
    (hBandEval : ∀ (lo len jL_lo jL_hi : ℕ),
      (lo, len, jL_lo, jL_hi) ∈ piccirilloD2Hi_Band2Specs →
      (khClosedPairLazy (piccirilloD2Hi_FilterTargetBand piccirilloDecodedTL5 3 jL_lo jL_hi)
        (-12) 4 piccirilloDecodedTR5 7 1).evalOutRows (khRangeOffset lo len) =
        piccirilloL71.evalOutRows (khRangeOffset lo len)) :
    piccirilloD2Hi_CheckFastRange 22500 2500 = true :=
by
  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    clear fOut hOutMap hBandEval
    intro b hb
    interval_cases b <;> rfl
  have h_ble16_false : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    clear fOut hOutMap hBandEval
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    omega
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    clear fOut hOutMap hBandEval
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_nibble_recon : ∀ n : ℕ,
      Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
    clear fOut hOutMap hBandEval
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
    clear fOut hOutMap hBandEval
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
    clear fOut hOutMap hBandEval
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
    clear fOut hOutMap hBandEval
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
    clear fOut hOutMap hBandEval
    intro lo len
    unfold khRangeOffset
    rw [h_rangeOff_aux len lo [], List.append_nil]
  have h_rangeOff_add : ∀ (lo a b : ℕ),
      khRangeOffset lo (a + b) = khRangeOffset lo a ++ khRangeOffset (lo + a) b := by
    clear fOut hOutMap hBandEval
    intro lo a b
    rw [h_rangeOff, h_rangeOff, h_rangeOff, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp]
    omega
  have h_rangeOff_mem : ∀ {lo len x : ℕ}, x ∈ khRangeOffset lo len → x < lo + len := by
    clear fOut hOutMap hBandEval
    intro lo len x hx
    rw [h_rangeOff, List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi_lt : i < len := List.mem_range.mp hi
    omega
  have h_boolEq : ∀ (b1 b2 : Bool), khBoolEq b1 b2 = true → b1 = b2 := by
    clear fOut hOutMap hBandEval
    intro b1 b2 h
    cases b1 <;> cases b2 <;> first | rfl | cases h
  have h_fracEq : ∀ (f1 f2 : KhFrac), khFracEqBool f1 f2 = true → f1 = f2 := by
    clear fOut hOutMap hBandEval
    rintro ⟨p1, n1, d1⟩ ⟨p2, n2, d2⟩ h
    unfold khFracEqBool at h
    have ⟨h12, hd⟩ := (Bool.and_eq_true _ _).mp h
    have ⟨hp, hn⟩ := (Bool.and_eq_true _ _).mp h12
    rw [h_boolEq p1 p2 hp, Nat.beq_eq.mp hn, Nat.beq_eq.mp hd]
  have h_lcEq : ∀ (l1 l2 : KhCobLinComb), khLcEqBool l1 l2 = true → l1 = l2 := by
    clear fOut hOutMap hBandEval
    intro l1
    induction l1 with
    | nil =>
        intro l2 h
        cases l2 with
        | nil => rfl
        | cons _ _ => cases h
    | cons x xs ih =>
        rcases x with ⟨m1, f1⟩
        intro l2 h
        cases l2 with
        | nil => cases h
        | cons y ys =>
            rcases y with ⟨m2, f2⟩
            unfold khLcEqBool at h
            have ⟨h12, htl⟩ := (Bool.and_eq_true _ _).mp h
            have ⟨hm, hf⟩ := (Bool.and_eq_true _ _).mp h12
            rw [Nat.beq_eq.mp hm, h_fracEq f1 f2 hf, ih ys htl]
  have h_diffEq : ∀ (d1 d2 : List ((ℕ × ℕ) × KhCobLinComb)),
      khDiffEqBool d1 d2 = true → d1 = d2 := by
    clear fOut hOutMap hBandEval
    intro d1
    induction d1 with
    | nil =>
        intro d2 h
        cases d2 with
        | nil => rfl
        | cons _ _ => cases h
    | cons x xs ih =>
        rcases x with ⟨⟨s1, t1⟩, lc1⟩
        intro d2 h
        cases d2 with
        | nil => cases h
        | cons y ys =>
            rcases y with ⟨⟨s2, t2⟩, lc2⟩
            unfold khDiffEqBool at h
            have ⟨h123, htl⟩ := (Bool.and_eq_true _ _).mp h
            have ⟨h12, hlc⟩ := (Bool.and_eq_true _ _).mp h123
            have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h12
            rw [Nat.beq_eq.mp hs, Nat.beq_eq.mp ht, h_lcEq lc1 lc2 hlc, ih ys htl]
  have h_lazy_band_eq :
      ∀ (B dictWords o_m4 o_m3 o_m2 o_m1 o_p0 o_p1 o_p2 o_p3 o_p4
         d_m4 d_m3 d_m2 d_m1 d_p0 d_p1 d_p2 d_p3 d_p4 w : List ℕ)
        (jlo jhi : ℕ),
        piccirilloD2Hi_B2P3BandDiffEqBoolAux dictWords d_p3 w jlo jhi = true →
        khDecodeLazyComplex (B, dictWords, [
          (-4, o_m4, []), (-3, o_m3, []), (-2, o_m2, []), (-1, o_m1, []),
          (0, o_p0, []), (1, o_p1, []), (2, o_p2, []), (3, o_p3, w), (4, o_p4, [])]) =
        piccirilloD2Hi_FilterTargetBand
          (khDecodeLazyComplex (B, dictWords, [
            (-4, o_m4, d_m4), (-3, o_m3, d_m3), (-2, o_m2, d_m2), (-1, o_m1, d_m1),
            (0, o_p0, d_p0), (1, o_p1, d_p1), (2, o_p2, d_p2), (3, o_p3, d_p3), (4, o_p4, d_p4)]))
          3 jlo jhi := by
    clear fOut hOutMap hBandEval
    intro B dictWords o_m4 o_m3 o_m2 o_m1 o_p0 o_p1 o_p2 o_p3 o_p4
          d_m4 d_m3 d_m2 d_m1 d_p0 d_p1 d_p2 d_p3 d_p4 w jlo jhi hEq
    unfold piccirilloD2Hi_B2P3BandDiffEqBoolAux at hEq
    unfold khDecodeLazyComplex piccirilloD2Hi_FilterTargetBand
    dsimp only at hEq ⊢
    generalize khDecodeDictWords dictWords = dp at hEq ⊢
    rcases dp with ⟨msTbl, lcTbl⟩
    dsimp only [List.map] at hEq ⊢
    have hDiff := h_diffEq _ _ hEq
    have hEmpty : khDecodeDiffWords lcTbl [] = [] := rfl
    have hm4 : khIntEq (-4) 3 = false := rfl
    have hm3 : khIntEq (-3) 3 = false := rfl
    have hm2 : khIntEq (-2) 3 = false := rfl
    have hm1 : khIntEq (-1) 3 = false := rfl
    have hp0 : khIntEq 0 3 = false := rfl
    have hp1 : khIntEq 1 3 = false := rfl
    have hp2 : khIntEq 2 3 = false := rfl
    have hp3 : khIntEq 3 3 = true := rfl
    have hp4 : khIntEq 4 3 = false := rfl
    rw [hm4, hm3, hm2, hm1, hp0, hp1, hp2, hp3, hp4]
    dsimp only
    rw [hEmpty, hDiff]
  have h_make_eq :
      ∀ (w : List ℕ) (jlo jhi : ℕ),
        piccirilloD2Hi_B2P3BandDiffEqBool w jlo jhi = true →
        piccirilloD2Hi_MakeBandTL5 w =
          piccirilloD2Hi_FilterTargetBand piccirilloDecodedTL5 3 jlo jhi := by
    clear fOut hOutMap hBandEval
    intro w jlo jhi hEq
    unfold piccirilloD2Hi_B2P3BandDiffEqBool at hEq
    unfold piccirilloD2Hi_MakeBandTL5 piccirilloDecodedTL5 piccirilloTL5FullSpec
    exact h_lazy_band_eq
      [11, 17, 49, 54, 61, 70, 86, 95, 102, 107]
      piccirilloTL5FullDictWords
      piccirilloTL5FullObjs_m4 piccirilloTL5FullObjs_m3 piccirilloTL5FullObjs_m2
      piccirilloTL5FullObjs_m1 piccirilloTL5FullObjs_p0 piccirilloTL5FullObjs_p1
      piccirilloTL5FullObjs_p2 piccirilloTL5FullObjs_p3 piccirilloTL5FullObjs_p4
      piccirilloTL5FullDiff_m4 piccirilloTL5FullDiff_m3 piccirilloTL5FullDiff_m2
      piccirilloTL5FullDiff_m1 piccirilloTL5FullDiff_p0 piccirilloTL5FullDiff_p1
      piccirilloTL5FullDiff_p2 piccirilloTL5FullDiff_p3 piccirilloTL5FullDiff_p4
      w jlo jhi hEq
  have h_band_to_fast :
      ∀ (pOpt : Option (ℕ × KhVec65536 ℕ))
        (TR T_make T_filt : KhTangleComplex)
        (L71 : KhLazyThreeTerm) (lo len : ℕ),
        T_make = T_filt →
        (khClosedPairLazy T_filt (-12) 4 TR 7 1).evalOutRows (khRangeOffset lo len) =
          L71.evalOutRows (khRangeOffset lo len) →
        piccirilloCheck71D2Opt pOpt
          ((khClosedPairLazy T_make (-12) 4 TR 7 1).evalOutRows (khRangeOffset lo len)) = true →
        piccirilloCheck71D2Opt pOpt (L71.evalOutRows (khRangeOffset lo len)) = true := by
    clear fOut hOutMap hBandEval
    intro pOpt TR T_make T_filt L71 lo len hT hEv hChk
    rw [hT, hEv] at hChk
    exact hChk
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
    clear fOut hOutMap hBandEval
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
          intro k hk
          have hlt := h_rangeOff_mem hk
          omega
        have h_mem_b : ∀ k ∈ khRangeOffset (lo + a) b, k < 27377 := by
          intro k hk
          have hlt := h_rangeOff_mem hk
          omega
        have h_mem_ab : ∀ k ∈ khRangeOffset lo (a + b), k < 27377 := by
          intro k hk
          have hlt := h_rangeOff_mem hk
          omega
        rw [hMap _ h_mem_a] at h1
        rw [hMap _ h_mem_b] at h2
        rw [hMap _ h_mem_ab, h_rangeOff_add lo a b, List.map_append]
        unfold khCheckD2SimdSlice at h1 h2 ⊢
        rw [List.all_append, Bool.and_eq_true]
        exact ⟨h1, h2⟩
  have h_and3 : ∀ (b1 b2 b3 : Bool), (b1 && b2 && b3) = true → b1 = true ∧ b2 = true ∧ b3 = true := by
    clear fOut hOutMap hBandEval
    intro b1 b2 b3 h
    have ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
    exact ⟨h1, h2, h3⟩
  obtain ⟨hp3_1, hp3_2, hp3_3⟩ :=
    h_and3
      (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s1 0 118)
      (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s2 118 217)
      (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s3 217 333)
      piccirillo_d2_hi_b2_p3_eq_0
  obtain ⟨hp3_4, hp3_5, hp3_6⟩ :=
    h_and3
      (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s4 333 428)
      (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s5 428 498)
      (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s6 498 596)
      piccirillo_d2_hi_b2_p3_eq_1
  obtain ⟨hp3_7, hp3_8, hp3_9⟩ :=
    h_and3
      (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s7 596 729)
      (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s8 729 838)
      (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s9 838 934)
      piccirillo_d2_hi_b2_p3_eq_2
  have h_conv :
      ∀ (w : List ℕ) (lo len jlo jhi : ℕ),
        (lo, len, jlo, jhi) ∈ piccirilloD2Hi_Band2Specs →
        piccirilloD2Hi_B2P3BandDiffEqBool w jlo jhi = true →
        piccirilloD2Hi_CheckBandWordsRange w lo len = true →
        piccirilloD2Hi_CheckFastRange lo len = true :=
    fun w lo len jlo jhi hMem hDiff hChk =>
      h_band_to_fast
        piccirilloD2Lo_FastPack71
        piccirilloDecodedTR5
        (piccirilloD2Hi_MakeBandTL5 w)
        (piccirilloD2Hi_FilterTargetBand piccirilloDecodedTL5 3 jlo jhi)
        piccirilloL71
        lo len
        (h_make_eq w jlo jhi hDiff)
        (hBandEval lo len jlo jhi hMem)
        hChk
  have hm1 : (22505, 301, 0, 118) ∈ piccirilloD2Hi_Band2Specs := .head _
  have hm2 : (22806, 253, 118, 217) ∈ piccirilloD2Hi_Band2Specs := .tail _ (.head _)
  have hm3 : (23059, 273, 217, 333) ∈ piccirilloD2Hi_Band2Specs :=
    .tail _ (.tail _ (.head _))
  have hm4 : (23332, 246, 333, 428) ∈ piccirilloD2Hi_Band2Specs :=
    .tail _ (.tail _ (.tail _ (.head _)))
  have hm5 : (23578, 167, 428, 498) ∈ piccirilloD2Hi_Band2Specs :=
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hm6 : (23745, 260, 498, 596) ∈ piccirilloD2Hi_Band2Specs :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hm7 : (24005, 403, 596, 729) ∈ piccirilloD2Hi_Band2Specs :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have hm8 : (24408, 346, 729, 838) ∈ piccirilloD2Hi_Band2Specs :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have hm9 : (24754, 246, 838, 934) ∈ piccirilloD2Hi_Band2Specs :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have hf1 : piccirilloD2Hi_CheckFastRange 22505 301 = true :=
    h_conv piccirilloD2Hi_B2P3Words_s1 22505 301 0 118 hm1 hp3_1 piccirillo_d2_hi_b2_s1
  have hf2 : piccirilloD2Hi_CheckFastRange 22806 253 = true :=
    h_conv piccirilloD2Hi_B2P3Words_s2 22806 253 118 217 hm2 hp3_2 piccirillo_d2_hi_b2_s2
  have hf3 : piccirilloD2Hi_CheckFastRange 23059 273 = true :=
    h_conv piccirilloD2Hi_B2P3Words_s3 23059 273 217 333 hm3 hp3_3 piccirillo_d2_hi_b2_s3
  have hf4 : piccirilloD2Hi_CheckFastRange 23332 246 = true :=
    h_conv piccirilloD2Hi_B2P3Words_s4 23332 246 333 428 hm4 hp3_4 piccirillo_d2_hi_b2_s4
  have hf5 : piccirilloD2Hi_CheckFastRange 23578 167 = true :=
    h_conv piccirilloD2Hi_B2P3Words_s5 23578 167 428 498 hm5 hp3_5 piccirillo_d2_hi_b2_s5
  have hf6 : piccirilloD2Hi_CheckFastRange 23745 260 = true :=
    h_conv piccirilloD2Hi_B2P3Words_s6 23745 260 498 596 hm6 hp3_6 piccirillo_d2_hi_b2_s6
  have hf7 : piccirilloD2Hi_CheckFastRange 24005 403 = true :=
    h_conv piccirilloD2Hi_B2P3Words_s7 24005 403 596 729 hm7 hp3_7 piccirillo_d2_hi_b2_s7
  have hf8 : piccirilloD2Hi_CheckFastRange 24408 346 = true :=
    h_conv piccirilloD2Hi_B2P3Words_s8 24408 346 729 838 hm8 hp3_8 piccirillo_d2_hi_b2_s8
  have hf9 : piccirilloD2Hi_CheckFastRange 24754 246 = true :=
    h_conv piccirilloD2Hi_B2P3Words_s9 24754 246 838 934 hm9 hp3_9 piccirillo_d2_hi_b2_s9
  have h_cat :
      ∀ (lo a lo' b ab : ℕ),
        lo + a = lo' →
        a + b = ab →
        lo + ab ≤ 27377 →
        piccirilloD2Hi_CheckFastRange lo a = true →
        piccirilloD2Hi_CheckFastRange lo' b = true →
        piccirilloD2Hi_CheckFastRange lo ab = true :=
    fun lo a lo' b ab =>
      h_fast_cat piccirilloD2Lo_FastPack71 piccirilloL71.evalOutRows fOut hOutMap lo a lo' b ab
  have hp0 : piccirilloD2Hi_CheckFastRange 22500 306 = true :=
    h_cat 22500 5 22505 301 306 rfl rfl (Nat.ble_eq.mp rfl) piccirillo_d2_hi_b2_s0 hf1
  have hp1 : piccirilloD2Hi_CheckFastRange 22806 526 = true :=
    h_cat 22806 253 23059 273 526 rfl rfl (Nat.ble_eq.mp rfl) hf2 hf3
  have hp2 : piccirilloD2Hi_CheckFastRange 23332 413 = true :=
    h_cat 23332 246 23578 167 413 rfl rfl (Nat.ble_eq.mp rfl) hf4 hf5
  have hp3 : piccirilloD2Hi_CheckFastRange 23745 663 = true :=
    h_cat 23745 260 24005 403 663 rfl rfl (Nat.ble_eq.mp rfl) hf6 hf7
  have hp4 : piccirilloD2Hi_CheckFastRange 24408 592 = true :=
    h_cat 24408 346 24754 246 592 rfl rfl (Nat.ble_eq.mp rfl) hf8 hf9
  have hq0 : piccirilloD2Hi_CheckFastRange 22500 832 = true :=
    h_cat 22500 306 22806 526 832 rfl rfl (Nat.ble_eq.mp rfl) hp0 hp1
  have hq1 : piccirilloD2Hi_CheckFastRange 23332 1076 = true :=
    h_cat 23332 413 23745 663 1076 rfl rfl (Nat.ble_eq.mp rfl) hp2 hp3
  have ho0 : piccirilloD2Hi_CheckFastRange 22500 1908 = true :=
    h_cat 22500 832 23332 1076 1908 rfl rfl (Nat.ble_eq.mp rfl) hq0 hq1
  exact h_cat 22500 1908 24408 592 2500 rfl rfl (Nat.ble_eq.mp rfl) ho0 hp4

