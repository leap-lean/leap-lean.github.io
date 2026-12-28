import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert133
import Submission.PiccirilloComputation.TL5Early.Cert26

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact71_cert : khCheckExactSubmatLazy (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1)
      piccirilloPiv71InWords piccirilloPiv71OutWords = true :=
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
  have h_rangeOff_zero : ∀ len : ℕ, khRangeOffset 0 len = List.range len := by
    intro len
    rw [h_rangeOff]
    simp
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
  have h_map_range_eq : ∀ {α : Type} {n : ℕ} {f g : ℕ → α},
      (List.range n).map f = (List.range n).map g → ∀ j < n, f j = g j := by
    intro α n f g h j hj
    have h_get : ((List.range n).map f)[j]? = ((List.range n).map g)[j]? :=
      congrArg (fun l => l[j]?) h
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj] at h_get
    exact Option.some.inj h_get
  have h_d2_append : ∀ (n1 z32 : ℕ) (inVec : KhVec65536 ℕ)
      (s1 s2 : List (List (ℕ × KhFrac))),
      khCheckD2SimdSlice n1 z32 inVec s1 = true →
      khCheckD2SimdSlice n1 z32 inVec s2 = true →
      khCheckD2SimdSlice n1 z32 inVec (s1 ++ s2) = true := by
    intro n1 z32 inVec s1 s2 h1 h2
    unfold khCheckD2SimdSlice at *
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  have h_exact_assemble :
      ∀ (L : KhLazyThreeTerm) (pIn pOut : List ℕ)
        (inRows : List (List (ℕ × KhFrac)))
        (evalInFast : List ℕ → List (List (ℕ × KhFrac)))
        (z32 : ℕ) (inVec : KhVec65536 ℕ),
        L.n0 = 1393 →
        L.n1 = 7955 →
        L.n2 = 27377 →
        L.evalInRows (khRangeOffset 0 7955) = inRows →
        khPackInRowsSimd32 1393 7955 inRows = some (z32, inVec) →
        khCheckD2SimdSlice 7955 z32 inVec (L.evalOutRows (khRangeOffset 0 5000)) = true →
        khCheckD2SimdSlice 7955 z32 inVec (L.evalOutRows (khRangeOffset 5000 5000)) = true →
        khCheckD2SimdSlice 7955 z32 inVec (L.evalOutRows (khRangeOffset 10000 5000)) = true →
        khCheckD2SimdSlice 7955 z32 inVec (L.evalOutRows (khRangeOffset 15000 5000)) = true →
        khCheckD2SimdSlice 7955 z32 inVec (L.evalOutRows (khRangeOffset 20000 5000)) = true →
        khCheckD2SimdSlice 7955 z32 inVec (L.evalOutRows (khRangeOffset 25000 2377)) = true →
        L.evalInRows = evalInFast →
        khCheckGf3SubmatFullRank 1393 7955 evalInFast pIn = some 1302 →
        khCheckGf3SubmatFullRank 7955 27377 L.evalOutRows pOut = some 6653 →
        khCheckExactSubmatLazy L pIn pOut = true := by
    intro L pIn pOut inRows evalInFast z32 inVec hn0 hn1 hn2 hIn hPack
      hd0 hd1 hd2 hd3 hd4 hd5 hEv hGIn hGOut
    unfold khCheckExactSubmatLazy
    simp only [hn0, hn1, hn2]
    have hb02 : (Nat.beq 1393 0 || Nat.beq 27377 0) = false := rfl
    rw [hb02]
    dsimp only
    rw [hIn, hPack, hEv, hGIn, hGOut]
    dsimp only
    have hr6 : List.range (Nat.div (Nat.add 27377 4999) 5000) = [0, 1, 2, 3, 4, 5] := rfl
    have hm0 : Nat.mul 0 5000 = 0 := rfl
    have hm1 : Nat.mul 1 5000 = 5000 := rfl
    have hm2 : Nat.mul 2 5000 = 10000 := rfl
    have hm3 : Nat.mul 3 5000 = 15000 := rfl
    have hm4 : Nat.mul 4 5000 = 20000 := rfl
    have hm5 : Nat.mul 5 5000 = 25000 := rfl
    have hc0 : min 5000 (Nat.sub 27377 0) = 5000 := rfl
    have hc1 : min 5000 (Nat.sub 27377 5000) = 5000 := rfl
    have hc2 : min 5000 (Nat.sub 27377 10000) = 5000 := rfl
    have hc3 : min 5000 (Nat.sub 27377 15000) = 5000 := rfl
    have hc4 : min 5000 (Nat.sub 27377 20000) = 5000 := rfl
    have hc5 : min 5000 (Nat.sub 27377 25000) = 2377 := rfl
    rw [hr6, List.all_cons, List.all_cons, List.all_cons, List.all_cons, List.all_cons,
        List.all_cons, List.all_nil, Bool.and_true,
        hm0, hm1, hm2, hm3, hm4, hm5,
        hc0, hc1, hc2, hc3, hc4, hc5,
        hd0, hd1, hd2, hd3, hd4, hd5]
    rfl
  have h_unpack_meta71 :
      ∀ (n0 n1 n2 : ℕ) (bVL bVR : Bool),
        (Nat.beq n0 1393 &&
         (Nat.beq n1 7955 &&
          (Nat.beq n2 27377 &&
           (bVL && bVR)))) = true →
        n0 = 1393 ∧ n1 = 7955 ∧ n2 = 27377 ∧ bVL = true ∧ bVR = true := by
    intro n0 n1 n2 bVL bVR hm
    simp only [Bool.and_eq_true, Nat.beq_eq] at hm
    rcases hm with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  have h_master :
      ∀ (L : KhLazyThreeTerm) (E : KhClosedThreeTerm)
        (pIn pOut : List ℕ)
        (inVec71 : KhVec65536 (List (ℕ × KhFrac)))
        (inRows71 : List (List (ℕ × KhFrac)))
        (packOpt : Option (ℕ × KhVec65536 ℕ))
        (hn0 : L.n0 = 1393) (hn1 : L.n1 = 7955) (hn2 : L.n2 = 27377)
        (hMatch : KhLazyMatches L E)
        (hInRowsDef : (khRangeOffset 0 7955).map (khVec65536Get inVec71) = inRows71)
        (hPackDef : khPackInRowsSimd32 1393 7955 inRows71 = packOpt)
        (hInAndGf3 :
          khMatRowsEqBool (L.evalInRows (khRangeOffset 0 4500))
            ((khRangeOffset 0 4500).map (khVec65536Get inVec71)) = true ∧
          khMatRowsEqBool (L.evalInRows (khRangeOffset 4500 3455))
            ((khRangeOffset 4500 3455).map (khVec65536Get inVec71)) = true ∧
          khCheckGf3SubmatFullRank 1393 7955
            (piccirilloE71EvalInFastAux inVec71 L.evalInRows) pIn = some 1302)
        (hD2Lo :
          piccirilloCheck71D2Opt packOpt (L.evalOutRows (khRangeOffset 0 5000)) = true ∧
          piccirilloCheck71D2Opt packOpt (L.evalOutRows (khRangeOffset 5000 5000)) = true ∧
          piccirilloCheck71D2Opt packOpt (L.evalOutRows (khRangeOffset 10000 5000)) = true)
        (hD2Hi :
          piccirilloCheck71D2Opt packOpt (L.evalOutRows (khRangeOffset 15000 5000)) = true ∧
          piccirilloCheck71D2Opt packOpt (L.evalOutRows (khRangeOffset 20000 2500)) = true ∧
          piccirilloCheck71D2Opt packOpt (L.evalOutRows (khRangeOffset 22500 2500)) = true ∧
          piccirilloCheck71D2Opt packOpt (L.evalOutRows (khRangeOffset 25000 2377)) = true)
        (hGf3OutFn :
          ∀ (fOut : ℕ → List (ℕ × KhFrac)),
            (∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → L.evalOutRows ks = ks.map fOut) →
            khCheckGf3SubmatFullRank 7955 27377 L.evalOutRows pOut = some 6653),
        khCheckExactSubmatLazy L pIn pOut = true := by
    intro L E pIn pOut inVec71 inRows71 packOpt
      hn0 hn1 hn2 hMatch hInRowsDef hPackDef
      ⟨h_in_lo_b, h_in_hi_b, h_gf3_in⟩
      ⟨hd0, hd1, hd2⟩
      ⟨hd3, hd4a, hd4b, hd5⟩
      hGf3OutFn
    have hE_n1 : E.n1 = 7955 := hMatch.2.1.symm.trans hn1
    have hE_n2 : E.n2 = 27377 := hMatch.2.2.1.symm.trans hn2
    have h_in_lo :
        L.evalInRows (khRangeOffset 0 4500) =
          (khRangeOffset 0 4500).map (khVec65536Get inVec71) :=
      h_matEq _ _ h_in_lo_b
    have h_in_hi :
        L.evalInRows (khRangeOffset 4500 3455) =
          (khRangeOffset 4500 3455).map (khVec65536Get inVec71) :=
      h_matEq _ _ h_in_hi_b
    have h_ro_in : khRangeOffset 0 7955 = khRangeOffset 0 4500 ++ khRangeOffset 4500 3455 := by
      have h7955 : (7955 : ℕ) = 4500 + 3455 := rfl
      have h04500 : (0 : ℕ) + 4500 = 4500 := rfl
      rw [h7955, h_rangeOff_add 0 4500 3455, h04500]
    have h_in_split :
        L.evalInRows (khRangeOffset 0 7955) =
          L.evalInRows (khRangeOffset 0 4500) ++ L.evalInRows (khRangeOffset 4500 3455) := by
      have hlt_all : ∀ j ∈ khRangeOffset 0 7955, j < E.n1 := by
        intro j hj; rw [hE_n1]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hj) (by decide)
      have hlt_lo : ∀ j ∈ khRangeOffset 0 4500, j < E.n1 := by
        intro j hj; rw [hE_n1]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hj) (by decide)
      have hlt_hi : ∀ j ∈ khRangeOffset 4500 3455, j < E.n1 := by
        intro j hj; rw [hE_n1]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hj) (by decide)
      rw [hMatch.2.2.2.1 (khRangeOffset 0 7955) hlt_all,
          hMatch.2.2.2.1 (khRangeOffset 0 4500) hlt_lo,
          hMatch.2.2.2.1 (khRangeOffset 4500 3455) hlt_hi,
          h_ro_in, List.map_append]
    have h_in_vec_eq :
        L.evalInRows (khRangeOffset 0 7955) =
          (khRangeOffset 0 7955).map (khVec65536Get inVec71) := by
      rw [h_in_split, h_in_lo, h_in_hi, ← List.map_append, ← h_ro_in]
    have h_in_full : L.evalInRows (khRangeOffset 0 7955) = inRows71 :=
      h_in_vec_eq.trans hInRowsDef
    have h_in_map_eq :
        (List.range 7955).map (fun j => (khTrieGet E.dInByTgt j).getD []) =
          (List.range 7955).map (khVec65536Get inVec71) := by
      have h_lhs :
          L.evalInRows (List.range 7955) =
            (List.range 7955).map (fun j => (khTrieGet E.dInByTgt j).getD []) := by
        apply hMatch.2.2.2.1
        intro j hj
        rw [hE_n1]
        exact List.mem_range.mp hj
      have h_rhs :
          L.evalInRows (List.range 7955) =
            (List.range 7955).map (khVec65536Get inVec71) := by
        have h_eq := h_in_vec_eq
        rw [h_rangeOff_zero 7955] at h_eq
        exact h_eq
      exact h_lhs.symm.trans h_rhs
    have h_in_pt : ∀ j < 7955, (khTrieGet E.dInByTgt j).getD [] = khVec65536Get inVec71 j :=
      h_map_range_eq h_in_map_eq
    have h_evalIn_eq : L.evalInRows = piccirilloE71EvalInFastAux inVec71 L.evalInRows := by
      funext js
      unfold piccirilloE71EvalInFastAux
      cases hAll : js.all (fun j => Nat.ble (Nat.add j 1) 7955)
      · rfl
      · have h_lt : ∀ j ∈ js, j < 7955 := by
          intro j hj
          have hb : Nat.ble (Nat.add j 1) 7955 = true := List.all_eq_true.mp hAll j hj
          rw [Nat.ble_eq] at hb
          exact Nat.lt_of_succ_le hb
        rw [hMatch.2.2.2.1 js (fun j hj => hE_n1.symm ▸ h_lt j hj)]
        apply List.map_congr_left
        intro j hj
        exact h_in_pt j (h_lt j hj)
    have h_gf3_out : khCheckGf3SubmatFullRank 7955 27377 L.evalOutRows pOut = some 6653 := by
      apply hGf3OutFn (fun k => (khTrieGet E.dOutByTgt k).getD [])
      intro ks hks
      exact hMatch.2.2.2.2 ks (fun k hk => hE_n2.symm ▸ hks k hk)
    cases packOpt with
    | none =>
        unfold piccirilloCheck71D2Opt at hd0
        cases hd0
    | some zp =>
        rcases zp with ⟨z32, inVec⟩
        unfold piccirilloCheck71D2Opt at hd0 hd1 hd2 hd3 hd4a hd4b hd5
        have h_out4_split :
            L.evalOutRows (khRangeOffset 20000 5000) =
              L.evalOutRows (khRangeOffset 20000 2500) ++ L.evalOutRows (khRangeOffset 22500 2500) := by
          have h5000 : (5000 : ℕ) = 2500 + 2500 := rfl
          have h22500 : (20000 : ℕ) + 2500 = 22500 := rfl
          have h_ro : khRangeOffset 20000 5000 = khRangeOffset 20000 2500 ++ khRangeOffset 22500 2500 := by
            rw [h5000, h_rangeOff_add 20000 2500 2500, h22500]
          have hlt_all : ∀ k ∈ khRangeOffset 20000 5000, k < E.n2 := by
            intro k hk; rw [hE_n2]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) (by decide)
          have hlt_a : ∀ k ∈ khRangeOffset 20000 2500, k < E.n2 := by
            intro k hk; rw [hE_n2]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) (by decide)
          have hlt_b : ∀ k ∈ khRangeOffset 22500 2500, k < E.n2 := by
            intro k hk; rw [hE_n2]; exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) (by decide)
          rw [hMatch.2.2.2.2 (khRangeOffset 20000 5000) hlt_all,
              hMatch.2.2.2.2 (khRangeOffset 20000 2500) hlt_a,
              hMatch.2.2.2.2 (khRangeOffset 22500 2500) hlt_b,
              h_ro, List.map_append]
        have hd4 : khCheckD2SimdSlice 7955 z32 inVec (L.evalOutRows (khRangeOffset 20000 5000)) = true := by
          rw [h_out4_split]
          exact h_d2_append 7955 z32 inVec _ _ hd4a hd4b
        exact h_exact_assemble L pIn pOut inRows71
          (piccirilloE71EvalInFastAux inVec71 L.evalInRows) z32 inVec
          hn0 hn1 hn2 h_in_full hPackDef
          hd0 hd1 hd2 hd3 hd4 hd5
          h_evalIn_eq h_gf3_in h_gf3_out
  have h_meta71 :
      (Nat.beq piccirilloL71.n0 1393 &&
       (Nat.beq piccirilloL71.n1 7955 &&
        (Nat.beq piccirilloL71.n2 27377 &&
         (khValidDiffSrcBool piccirilloDecodedTL5 &&
          khValidDiffSrcBool piccirilloDecodedTR5)))) = true := by
    decide +kernel
  have hm_unp := h_unpack_meta71
    piccirilloL71.n0 piccirilloL71.n1 piccirilloL71.n2
    (khValidDiffSrcBool piccirilloDecodedTL5)
    (khValidDiffSrcBool piccirilloDecodedTR5)
    h_meta71
  have hMatch71 : KhLazyMatches piccirilloL71
      (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1) :=
    kh_closed_pair_lazy_matches_valid
      piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1
      hm_unp.2.2.2.1 hm_unp.2.2.2.2
  change khCheckExactSubmatLazy piccirilloL71 piccirilloPiv71InWords piccirilloPiv71OutWords = true
  exact h_master
    piccirilloL71
    (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1)
    piccirilloPiv71InWords piccirilloPiv71OutWords
    piccirilloE71InVec piccirilloE71InRows
    (khPackInRowsSimd32 1393 7955 piccirilloE71InRows)
    hm_unp.1 hm_unp.2.1 hm_unp.2.2.1
    hMatch71
    rfl rfl
    piccirillo_exact71_din_and_gf3_in
    piccirillo_exact71_d2_simd_lo
    piccirillo_exact71_d2_simd_hi
    piccirillo_exact71_gf3_out

