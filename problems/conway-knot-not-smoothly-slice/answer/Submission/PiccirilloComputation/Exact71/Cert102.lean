import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert079
import Submission.PiccirilloComputation.Exact71.Cert100

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_band3 (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut)
    (hBandEval : ∀ (lo len jL_lo jL_hi : ℕ),
      (lo, len, jL_lo, jL_hi) ∈ piccirilloD2Hi_Band3Specs →
      (khClosedPairLazy (piccirilloD2Hi_FilterTargetBand piccirilloDecodedTL5 3 jL_lo jL_hi)
        (-12) 4 piccirilloDecodedTR5 7 1).evalOutRows (khRangeOffset lo len) =
        piccirilloL71.evalOutRows (khRangeOffset lo len)) :
    piccirilloD2Hi_CheckFastRange 25000 2377 = true :=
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
  have h_rangeOff_add : ∀ lo a b : ℕ,
      khRangeOffset lo (a + b) = khRangeOffset lo a ++ khRangeOffset (lo + a) b := by
    clear fOut hOutMap hBandEval
    intro lo a b
    rw [h_rangeOff, h_rangeOff, h_rangeOff, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega
  have h_rangeOff_mem : ∀ {lo len x : ℕ}, x ∈ khRangeOffset lo len → x < lo + len := by
    clear fOut hOutMap hBandEval
    intro lo len x hx
    rw [h_rangeOff, List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi_lt : i < len := List.mem_range.mp hi
    omega
  have h_boolEq : ∀ b₁ b₂ : Bool, khBoolEq b₁ b₂ = true → b₁ = b₂ := by
    clear fOut hOutMap hBandEval
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> cases h <;> rfl
  have h_fracEq : ∀ f₁ f₂ : KhFrac, khFracEqBool f₁ f₂ = true → f₁ = f₂ := by
    clear fOut hOutMap hBandEval
    rintro ⟨p1, n1, d1⟩ ⟨p2, n2, d2⟩ h
    unfold khFracEqBool at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    rw [h_boolEq p1 p2 h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3]
  have h_lcEq : ∀ l₁ l₂ : KhCobLinComb, khLcEqBool l₁ l₂ = true → l₁ = l₂ := by
    clear fOut hOutMap hBandEval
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
  have h_diffEq : ∀ d₁ d₂ : List ((ℕ × ℕ) × KhCobLinComb), khDiffEqBool d₁ d₂ = true → d₁ = d₂ := by
    clear fOut hOutMap hBandEval
    intro d₁
    induction d₁ with
    | nil =>
        intro d₂ h
        cases d₂ with
        | nil => rfl
        | cons _ _ => cases h
    | cons p₁ xs ih =>
        intro d₂ h
        cases d₂ with
        | nil => cases h
        | cons p₂ ys =>
            rcases p₁ with ⟨⟨s1, t1⟩, lc1⟩
            rcases p₂ with ⟨⟨s2, t2⟩, lc2⟩
            unfold khDiffEqBool at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
            rw [Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, h_lcEq lc1 lc2 h3, ih ys h4]
  have h_lazy_band_eq :
      ∀ (B dictW om4 dm4 om3 dm3 om2 dm2 om1 dm1 op0 dp0 op1 dp1 op2 dp2 op3 dp3 op4 dp4 p3W : List ℕ)
        (jlo jhi : ℕ),
        khDecodeDiffWords (khDecodeDictWords dictW).2 p3W =
          (khDecodeDiffWords (khDecodeDictWords dictW).2 dp3).filter (piccirilloD2Hi_B3JLPred jlo jhi) →
        khDecodeLazyComplex (B, dictW, [
          (-4, om4, []), (-3, om3, []), (-2, om2, []), (-1, om1, []),
          (0, op0, []), (1, op1, []), (2, op2, []), (3, op3, p3W), (4, op4, [])]) =
        piccirilloD2Hi_FilterTargetBand
          (khDecodeLazyComplex (B, dictW, [
            (-4, om4, dm4), (-3, om3, dm3), (-2, om2, dm2), (-1, om1, dm1),
            (0, op0, dp0), (1, op1, dp1), (2, op2, dp2), (3, op3, dp3), (4, op4, dp4)]))
          3 jlo jhi := by
    clear fOut hOutMap hBandEval
    intro B dictW om4 dm4 om3 dm3 om2 dm2 om1 dm1 op0 dp0 op1 dp1 op2 dp2 op3 dp3 op4 dp4 p3W jlo jhi hP3
    unfold khDecodeLazyComplex piccirilloD2Hi_FilterTargetBand
    dsimp only [List.map]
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
    have h_empty : khDecodeDiffWords (khDecodeDictWords dictW).2 [] = [] := rfl
    have h_pred :
        (fun e : (ℕ × ℕ) × KhCobLinComb => Nat.ble jlo e.1.2 && Nat.ble (Nat.add e.1.2 1) jhi) =
        piccirilloD2Hi_B3JLPred jlo jhi := by
      funext ⟨⟨_, _⟩, _⟩
      rfl
    rw [h_empty, h_pred, hP3]
  have h_make_band_eq :
      ∀ (w : List ℕ) (jlo jhi : ℕ),
        khDecodeDiffWords (khDecodeDictWords piccirilloTL5FullDictWords).2 w =
          (khDecodeDiffWords (khDecodeDictWords piccirilloTL5FullDictWords).2 piccirilloTL5FullDiff_p3).filter
            (piccirilloD2Hi_B3JLPred jlo jhi) →
        piccirilloD2Hi_MakeBandTL5 w = piccirilloD2Hi_FilterTargetBand piccirilloDecodedTL5 3 jlo jhi :=
    fun w jlo jhi hP3 =>
      h_lazy_band_eq
        [11, 17, 49, 54, 61, 70, 86, 95, 102, 107]
        piccirilloTL5FullDictWords
        piccirilloTL5FullObjs_m4 piccirilloTL5FullDiff_m4
        piccirilloTL5FullObjs_m3 piccirilloTL5FullDiff_m3
        piccirilloTL5FullObjs_m2 piccirilloTL5FullDiff_m2
        piccirilloTL5FullObjs_m1 piccirilloTL5FullDiff_m1
        piccirilloTL5FullObjs_p0 piccirilloTL5FullDiff_p0
        piccirilloTL5FullObjs_p1 piccirilloTL5FullDiff_p1
        piccirilloTL5FullObjs_p2 piccirilloTL5FullDiff_p2
        piccirilloTL5FullObjs_p3 piccirilloTL5FullDiff_p3
        piccirilloTL5FullObjs_p4 piccirilloTL5FullDiff_p4
        w jlo jhi hP3
  have h_unpack_p3 :
      ∀ (dictW dP3 w0 w1 w2 w3 w4 w5 w6 : List ℕ),
        piccirilloD2Hi_B3CheckP3BandsAux dictW dP3 w0 w1 w2 w3 w4 w5 w6 = true →
        khDecodeDiffWords (khDecodeDictWords dictW).2 w0 =
          (khDecodeDiffWords (khDecodeDictWords dictW).2 dP3).filter (piccirilloD2Hi_B3JLPred 933 1020) ∧
        khDecodeDiffWords (khDecodeDictWords dictW).2 w1 =
          (khDecodeDiffWords (khDecodeDictWords dictW).2 dP3).filter (piccirilloD2Hi_B3JLPred 1020 1064) ∧
        khDecodeDiffWords (khDecodeDictWords dictW).2 w2 =
          (khDecodeDiffWords (khDecodeDictWords dictW).2 dP3).filter (piccirilloD2Hi_B3JLPred 1064 1126) ∧
        khDecodeDiffWords (khDecodeDictWords dictW).2 w3 =
          (khDecodeDiffWords (khDecodeDictWords dictW).2 dP3).filter (piccirilloD2Hi_B3JLPred 1126 1180) ∧
        khDecodeDiffWords (khDecodeDictWords dictW).2 w4 =
          (khDecodeDiffWords (khDecodeDictWords dictW).2 dP3).filter (piccirilloD2Hi_B3JLPred 1180 1231) ∧
        khDecodeDiffWords (khDecodeDictWords dictW).2 w5 =
          (khDecodeDiffWords (khDecodeDictWords dictW).2 dP3).filter (piccirilloD2Hi_B3JLPred 1231 1314) ∧
        khDecodeDiffWords (khDecodeDictWords dictW).2 w6 =
          (khDecodeDiffWords (khDecodeDictWords dictW).2 dP3).filter (piccirilloD2Hi_B3JLPred 1314 1746) := by
    clear fOut hOutMap hBandEval
    intro dictW dP3 w0 w1 w2 w3 w4 w5 w6 h
    unfold piccirilloD2Hi_B3CheckP3BandsAux at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h_diffEq _ _ h0, h_diffEq _ _ h1, h_diffEq _ _ h2,
           h_diffEq _ _ h3, h_diffEq _ _ h4, h_diffEq _ _ h5, h_diffEq _ _ h6⟩
  have h_band_to_fast_gen :
      ∀ (TL_band TL_flt TR5 : KhTangleComplex) (L71 : KhLazyThreeTerm)
        (packOpt : Option (ℕ × KhVec65536 ℕ)) (lo len : ℕ),
        TL_band = TL_flt →
        (khClosedPairLazy TL_flt (-12) 4 TR5 7 1).evalOutRows (khRangeOffset lo len) =
          L71.evalOutRows (khRangeOffset lo len) →
        piccirilloCheck71D2Opt packOpt
          ((khClosedPairLazy TL_band (-12) 4 TR5 7 1).evalOutRows (khRangeOffset lo len)) = true →
        piccirilloCheck71D2Opt packOpt (L71.evalOutRows (khRangeOffset lo len)) = true := by
    clear fOut hOutMap hBandEval
    intro TL_band TL_flt TR5 L71 packOpt lo len hTL hEv hOk
    rw [hTL, hEv] at hOk
    exact hOk
  have h_band_to_fast :
      ∀ (w : List ℕ) (lo len jlo jhi : ℕ),
        piccirilloD2Hi_MakeBandTL5 w = piccirilloD2Hi_FilterTargetBand piccirilloDecodedTL5 3 jlo jhi →
        (lo, len, jlo, jhi) ∈ piccirilloD2Hi_Band3Specs →
        piccirilloD2Hi_CheckBandWordsRange w lo len = true →
        piccirilloD2Hi_CheckFastRange lo len = true :=
    fun w lo len jlo jhi hTL hMem hOk =>
      h_band_to_fast_gen
        (piccirilloD2Hi_MakeBandTL5 w)
        (piccirilloD2Hi_FilterTargetBand piccirilloDecodedTL5 3 jlo jhi)
        piccirilloDecodedTR5 piccirilloL71 piccirilloD2Lo_FastPack71 lo len
        hTL (hBandEval lo len jlo jhi hMem) hOk
  have h_d2Opt_append :
      ∀ (packOpt : Option (ℕ × KhVec65536 ℕ)) (s1 s2 : List (List (ℕ × KhFrac))),
        piccirilloCheck71D2Opt packOpt s1 = true →
        piccirilloCheck71D2Opt packOpt s2 = true →
        piccirilloCheck71D2Opt packOpt (s1 ++ s2) = true := by
    clear fOut hOutMap hBandEval
    intro packOpt s1 s2 h1 h2
    cases packOpt with
    | none =>
        unfold piccirilloCheck71D2Opt at h1
        cases h1
    | some zp =>
        rcases zp with ⟨z32, inVec⟩
        unfold piccirilloCheck71D2Opt at h1 h2 ⊢
        dsimp only at h1 h2 ⊢
        unfold khCheckD2SimdSlice at h1 h2 ⊢
        rw [List.all_append, Bool.and_eq_true]
        exact ⟨h1, h2⟩
  have h_fast_cat_gen :
      ∀ (L71 : KhLazyThreeTerm) (packOpt : Option (ℕ × KhVec65536 ℕ))
        (f : ℕ → List (ℕ × KhFrac))
        (hMap : ∀ ks : List ℕ, (∀ k ∈ ks, k < 27377) → L71.evalOutRows ks = ks.map f)
        (lo a b : ℕ),
        lo + (a + b) ≤ 27377 →
        piccirilloCheck71D2Opt packOpt (L71.evalOutRows (khRangeOffset lo a)) = true →
        piccirilloCheck71D2Opt packOpt (L71.evalOutRows (khRangeOffset (lo + a) b)) = true →
        piccirilloCheck71D2Opt packOpt (L71.evalOutRows (khRangeOffset lo (a + b))) = true := by
    clear fOut hOutMap hBandEval
    intro L71 packOpt f hMap lo a b hBound h1 h2
    have hlt_ab : ∀ k ∈ khRangeOffset lo (a + b), k < 27377 :=
      fun _ hk => Nat.lt_of_lt_of_le (h_rangeOff_mem hk) hBound
    have hlt_a : ∀ k ∈ khRangeOffset lo a, k < 27377 := by
      have hb1 : lo + a ≤ 27377 := by omega
      exact fun _ hk => Nat.lt_of_lt_of_le (h_rangeOff_mem hk) hb1
    have hlt_b : ∀ k ∈ khRangeOffset (lo + a) b, k < 27377 := by
      have hb2 : (lo + a) + b ≤ 27377 := by omega
      exact fun _ hk => Nat.lt_of_lt_of_le (h_rangeOff_mem hk) hb2
    have h_split :
        L71.evalOutRows (khRangeOffset lo (a + b)) =
          L71.evalOutRows (khRangeOffset lo a) ++ L71.evalOutRows (khRangeOffset (lo + a) b) := by
      rw [hMap _ hlt_ab, hMap _ hlt_a, hMap _ hlt_b, h_rangeOff_add lo a b, List.map_append]
    rw [h_split]
    exact h_d2Opt_append packOpt _ _ h1 h2
  have h_fast_cat :
      ∀ (lo a b lo2 ab : ℕ),
        lo + a = lo2 →
        a + b = ab →
        lo + ab ≤ 27377 →
        piccirilloD2Hi_CheckFastRange lo a = true →
        piccirilloD2Hi_CheckFastRange lo2 b = true →
        piccirilloD2Hi_CheckFastRange lo ab = true := by
    intro lo a b lo2 ab hlo hab hBound h1 h2
    subst hlo; subst hab
    exact h_fast_cat_gen piccirilloL71 piccirilloD2Lo_FastPack71 fOut hOutMap lo a b hBound h1 h2
  have hp3 := h_unpack_p3
    piccirilloTL5FullDictWords piccirilloTL5FullDiff_p3
    piccirilloD2Hi_B3P3Words_s0 piccirilloD2Hi_B3P3Words_s1
    piccirilloD2Hi_B3P3Words_s2 piccirilloD2Hi_B3P3Words_s3
    piccirilloD2Hi_B3P3Words_s4 piccirilloD2Hi_B3P3Words_s5
    piccirilloD2Hi_B3P3Words_s6
    piccirillo_d2_hi_b3_p3_eq
  have h_tl_0 := h_make_band_eq piccirilloD2Hi_B3P3Words_s0 933 1020 hp3.1
  have h_tl_1 := h_make_band_eq piccirilloD2Hi_B3P3Words_s1 1020 1064 hp3.2.1
  have h_tl_2 := h_make_band_eq piccirilloD2Hi_B3P3Words_s2 1064 1126 hp3.2.2.1
  have h_tl_3 := h_make_band_eq piccirilloD2Hi_B3P3Words_s3 1126 1180 hp3.2.2.2.1
  have h_tl_4 := h_make_band_eq piccirilloD2Hi_B3P3Words_s4 1180 1231 hp3.2.2.2.2.1
  have h_tl_5 := h_make_band_eq piccirilloD2Hi_B3P3Words_s5 1231 1314 hp3.2.2.2.2.2.1
  have h_tl_6 := h_make_band_eq piccirilloD2Hi_B3P3Words_s6 1314 1746 hp3.2.2.2.2.2.2
  have hm0 : (25000, 241, 933, 1020) ∈ piccirilloD2Hi_Band3Specs := .head _
  have hm1 : (25241, 155, 1020, 1064) ∈ piccirilloD2Hi_Band3Specs := .tail _ (.head _)
  have hm2 : (25396, 206, 1064, 1126) ∈ piccirilloD2Hi_Band3Specs := .tail _ (.tail _ (.head _))
  have hm3 : (25602, 164, 1126, 1180) ∈ piccirilloD2Hi_Band3Specs := .tail _ (.tail _ (.tail _ (.head _)))
  have hm4 : (25766, 182, 1180, 1231) ∈ piccirilloD2Hi_Band3Specs := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hm5 : (25948, 225, 1231, 1314) ∈ piccirilloD2Hi_Band3Specs := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hm6 : (26173, 1204, 1314, 1746) ∈ piccirilloD2Hi_Band3Specs := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have hf0 : piccirilloD2Hi_CheckFastRange 25000 241 = true :=
    h_band_to_fast piccirilloD2Hi_B3P3Words_s0 25000 241 933 1020 h_tl_0 hm0 piccirillo_d2_hi_b3_s0
  have hf1 : piccirilloD2Hi_CheckFastRange 25241 155 = true :=
    h_band_to_fast piccirilloD2Hi_B3P3Words_s1 25241 155 1020 1064 h_tl_1 hm1 piccirillo_d2_hi_b3_s1
  have hf2 : piccirilloD2Hi_CheckFastRange 25396 206 = true :=
    h_band_to_fast piccirilloD2Hi_B3P3Words_s2 25396 206 1064 1126 h_tl_2 hm2 piccirillo_d2_hi_b3_s2
  have hf3 : piccirilloD2Hi_CheckFastRange 25602 164 = true :=
    h_band_to_fast piccirilloD2Hi_B3P3Words_s3 25602 164 1126 1180 h_tl_3 hm3 piccirillo_d2_hi_b3_s3
  have hf4 : piccirilloD2Hi_CheckFastRange 25766 182 = true :=
    h_band_to_fast piccirilloD2Hi_B3P3Words_s4 25766 182 1180 1231 h_tl_4 hm4 piccirillo_d2_hi_b3_s4
  have hf5 : piccirilloD2Hi_CheckFastRange 25948 225 = true :=
    h_band_to_fast piccirilloD2Hi_B3P3Words_s5 25948 225 1231 1314 h_tl_5 hm5 piccirillo_d2_hi_b3_s5
  have hf6 : piccirilloD2Hi_CheckFastRange 26173 1204 = true :=
    h_band_to_fast piccirilloD2Hi_B3P3Words_s6 26173 1204 1314 1746 h_tl_6 hm6 piccirillo_d2_hi_b3_s6
  have hc01 : piccirilloD2Hi_CheckFastRange 25000 396 = true :=
    h_fast_cat 25000 241 155 25241 396 rfl rfl (by decide) hf0 hf1
  have hc02 : piccirilloD2Hi_CheckFastRange 25000 602 = true :=
    h_fast_cat 25000 396 206 25396 602 rfl rfl (by decide) hc01 hf2
  have hc03 : piccirilloD2Hi_CheckFastRange 25000 766 = true :=
    h_fast_cat 25000 602 164 25602 766 rfl rfl (by decide) hc02 hf3
  have hc04 : piccirilloD2Hi_CheckFastRange 25000 948 = true :=
    h_fast_cat 25000 766 182 25766 948 rfl rfl (by decide) hc03 hf4
  have hc05 : piccirilloD2Hi_CheckFastRange 25000 1173 = true :=
    h_fast_cat 25000 948 225 25948 1173 rfl rfl (by decide) hc04 hf5
  exact h_fast_cat 25000 1173 1204 26173 2377 rfl rfl (by decide) hc05 hf6

