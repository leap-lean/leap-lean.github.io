import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Assembly.Final04
import Submission.PiccirilloComputation.Assembly.Final05
import Submission.PiccirilloComputation.Exact71.Cert134
import Submission.PiccirilloComputation.TL5Late.Cert121

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_cut38_cohomology_conditions : (∀ d ∈ piccirilloTR5.degs, -2 ≤ d.h ∧ d.h ≤ 10) ∧
    KhThreeTermNonzeroCoh (piccirilloThreeTerm5 3 0) ∧
    (∀ m : ℕ, 1 ≤ m → KhThreeTermExact (piccirilloThreeTerm5 (3 + 4 * (m : ℤ)) 1)) ∧
    (∀ m : ℕ, 1 ≤ m → KhThreeTermExact (piccirilloThreeTerm5 (3 - 4 * (m : ℤ)) (-1))) :=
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
  have h_rInt : ∀ (z z' : ℤ), khReifyInt z = some z' → z' = z := by
    intro z z' h
    cases z with
    | ofNat n =>
        dsimp only [khReifyInt] at h
        cases hn : khReifyNat n with
        | none => rw [hn] at h; cases h
        | some n' =>
            rw [hn] at h
            rw [← Option.some.inj h, h_rNat n n' hn]
    | negSucc n =>
        dsimp only [khReifyInt] at h
        cases hn : khReifyNat n with
        | none => rw [hn] at h; cases h
        | some n' =>
            rw [hn] at h
            rw [← Option.some.inj h, h_rNat n n' hn]
  have h_rRev : ∀ {α : Type} (ra : α → Option α),
      (∀ x y, ra x = some y → y = x) →
      ∀ (xs acc ys : List α), khReifyRevAux ra xs acc = some ys → ys = xs.reverse ++ acc := by
    intro α ra hra xs
    induction xs with
    | nil =>
        intro acc ys h
        unfold khReifyRevAux at h
        rw [← Option.some.inj h, List.reverse_nil, List.nil_append]
    | cons x xs ih =>
        intro acc ys h
        unfold khReifyRevAux at h
        cases hx : ra x with
        | none => rw [hx] at h; cases h
        | some x' =>
            rw [hx] at h
            rw [ih (x' :: acc) ys h, hra x x' hx, List.reverse_cons, List.append_assoc, List.singleton_append]
  have h_someId : ∀ {α : Type} (x y : α), (some x : Option α) = some y → y = x :=
    fun _ _ h => (Option.some.inj h).symm
  have h_rList : ∀ {α : Type} (ra : α → Option α),
      (∀ x y, ra x = some y → y = x) →
      ∀ (xs ys : List α), khReifyList ra xs = some ys → ys = xs := by
    intro α ra hra xs ys h
    unfold khReifyList at h
    cases hrev : khReifyRevAux ra xs [] with
    | none => rw [hrev] at h; cases h
    | some rev =>
        rw [hrev] at h
        have h1 : rev = xs.reverse := by
          rw [h_rRev ra hra xs [] rev hrev, List.append_nil]
        have h2 : ys = rev.reverse := by
          rw [h_rRev some h_someId rev [] ys h, List.append_nil]
        rw [h2, h1, List.reverse_reverse]
  have h_rDeg : ∀ (d d' : KhTangleDeg), khReifyDegShallow d = some d' → d' = d := by
    rintro ⟨dh, dobs, ddf⟩ d' h
    unfold khReifyDegShallow at h
    dsimp only at h
    cases hh : khReifyInt dh with
    | none => rw [hh] at h; cases h
    | some h' =>
        cases ho : khReifyList some dobs with
        | none => rw [hh, ho] at h; cases h
        | some o' =>
            cases hdf : khReifyList some ddf with
            | none => rw [hh, ho, hdf] at h; cases h
            | some df' =>
                rw [hh, ho, hdf] at h
                rw [← Option.some.inj h, h_rInt dh h' hh, h_rList some h_someId dobs o' ho,
                    h_rList some h_someId ddf df' hdf]
  have h_rComp : ∀ (T T' : KhTangleComplex), khReifyComplexShallow T = some T' → T' = T := by
    rintro ⟨fr, dg⟩ T' h
    unfold khReifyComplexShallow at h
    dsimp only at h
    cases hf : khReifyList khReifyNat fr with
    | none => rw [hf] at h; cases h
    | some f' =>
        cases hd : khReifyList khReifyDegShallow dg with
        | none => rw [hf, hd] at h; cases h
        | some d' =>
            rw [hf, hd] at h
            rw [← Option.some.inj h, h_rList khReifyNat h_rNat fr f' hf,
                h_rList khReifyDegShallow h_rDeg dg d' hd]
  have h_foldGo : ∀ {β : Type} (f : KhTangleComplex → β → KhTangleComplex)
      (xs : List β) (acc : KhTangleComplex),
      khFoldlOptGo khReifyComplexShallow f acc xs = xs.foldl f acc := by
    intro β f xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
        intro acc
        unfold khFoldlOptGo
        cases hr : khReifyComplexShallow (f acc x) with
        | none => rfl
        | some acc' =>
            dsimp only
            rw [h_rComp (f acc x) acc' hr]
            exact ih (f acc x)
  have h_foldlOpt : ∀ {β : Type} (f : KhTangleComplex → β → KhTangleComplex)
      (init : KhTangleComplex) (xs : List β),
      khFoldlOpt khReifyComplexShallow f init xs = xs.foldl f init := by
    intro β f init xs
    cases xs with
    | nil =>
        unfold khFoldlOpt
        cases hr : khReifyComplexShallow init with
        | none => rfl
        | some a => exact h_rComp init a hr
    | cons x xs =>
        unfold khFoldlOpt
        cases hr : khReifyComplexShallow init with
        | none => rfl
        | some init' =>
            dsimp only
            rw [h_rComp init init' hr]
            exact h_foldGo f (x :: xs) init

  have h_intLe_iff : ∀ a b : ℤ, khIntLe a b = true ↔ a ≤ b := by
    intro a b
    unfold khIntLe
    cases h : b - a with
    | ofNat n =>
        dsimp only [khIntNonneg]
        have hba : b - a = (n : ℤ) := h
        simp only [true_iff]
        omega
    | negSucc n =>
        dsimp only [khIntNonneg]
        have hba : b - a = -((n : ℤ) + 1) := h
        simp only [Bool.false_eq_true, false_iff]
        omega
  have h_intEq_iff : ∀ a b : ℤ, khIntEq a b = true ↔ a = b := by
    intro a b
    unfold khIntEq
    cases h : a - b with
    | ofNat n =>
        cases n with
        | zero =>
            have hab : a - b = 0 := h
            simp only [true_iff]
            omega
        | succ m =>
            have hab : a - b = ((m + 1 : ℕ) : ℤ) := h
            simp only [Bool.false_eq_true, false_iff]
            omega
    | negSucc n =>
        have hab : a - b = -((n : ℤ) + 1) := h
        simp only [Bool.false_eq_true, false_iff]
        omega

  have h_boolEq : ∀ b₁ b₂ : Bool, khBoolEq b₁ b₂ = true → b₁ = b₂ := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> cases h <;> rfl
  have h_natListEq : ∀ l₁ l₂ : List ℕ, khNatListEq l₁ l₂ = true → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ h
        cases l₂ with
        | nil => rfl
        | cons _ _ => cases h
    | cons x xs ih =>
        intro l₂ h
        cases l₂ with
        | nil => cases h
        | cons y ys =>
            unfold khNatListEq at h
            have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
            rw [Nat.beq_eq.mp h1, ih ys h2]
  have h_matchEq : ∀ m₁ m₂ : KhMatching, khMatchingEq m₁ m₂ = true → m₁ = m₂ := by
    intro m₁
    induction m₁ with
    | nil =>
        intro m₂ h
        cases m₂ with
        | nil => rfl
        | cons _ _ => cases h
    | cons p₁ as ih =>
        intro m₂ h
        cases m₂ with
        | nil => cases h
        | cons p₂ bs =>
            rcases p₁ with ⟨a1, a2⟩
            rcases p₂ with ⟨b1, b2⟩
            unfold khMatchingEq at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨h1, h2⟩, h3⟩
            rw [Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, ih bs h3]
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
  have h_objsEq : ∀ o₁ o₂ : List (KhMatching × ℤ), khObjsEqBool o₁ o₂ = true → o₁ = o₂ := by
    intro o₁
    induction o₁ with
    | nil =>
        intro o₂ h
        cases o₂ with
        | nil => rfl
        | cons _ _ => cases h
    | cons p₁ xs ih =>
        intro o₂ h
        cases o₂ with
        | nil => cases h
        | cons p₂ ys =>
            rcases p₁ with ⟨m1, q1⟩
            rcases p₂ with ⟨m2, q2⟩
            unfold khObjsEqBool at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨h1, h2⟩, h3⟩
            rw [h_matchEq m1 m2 h1, (h_intEq_iff q1 q2).mp h2, ih ys h3]
  have h_diffEq : ∀ d₁ d₂ : List ((ℕ × ℕ) × KhCobLinComb), khDiffEqBool d₁ d₂ = true → d₁ = d₂ := by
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
  have h_degsEq : ∀ ds₁ ds₂ : List KhTangleDeg, khDegsEqBool ds₁ ds₂ = true → ds₁ = ds₂ := by
    intro ds₁
    induction ds₁ with
    | nil =>
        intro ds₂ h
        cases ds₂ with
        | nil => rfl
        | cons _ _ => cases h
    | cons d₁ xs ih =>
        intro ds₂ h
        cases ds₂ with
        | nil => cases h
        | cons d₂ ys =>
            rcases d₁ with ⟨h1, o1, df1⟩
            rcases d₂ with ⟨h2, o2, df2⟩
            unfold khDegsEqBool at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨⟨hh, ho⟩, hdf⟩, hxs⟩
            rw [(h_intEq_iff h1 h2).mp hh, h_objsEq o1 o2 ho, h_diffEq df1 df2 hdf, ih ys hxs]
  have h_eq_of_bool : ∀ T₁ T₂ : KhTangleComplex, khComplexEqBool T₁ T₂ = true → T₁ = T₂ := by
    rintro ⟨fr1, dg1⟩ ⟨fr2, dg2⟩ h
    unfold khComplexEqBool at h
    have ⟨hf, hd⟩ := (Bool.and_eq_true _ _).mp h
    rw [h_natListEq fr1 fr2 hf, h_degsEq dg1 dg2 hd]

  have h_light :
      (piccirilloDecodedTR5.degs.all (fun d => khIntLe (-2) d.h && khIntLe d.h 10) &&
       (khCheckPairQBoundsBool piccirilloDecodedTL5 piccirilloDecodedTR5 (-12) 4 &&
        (khCheckExactSubmatLazy
           (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 11 1)
           [] piccirilloPiv11OutWords &&
         khCheckExactSubmatLazy
           (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 (-5) (-1))
           piccirilloPivM5InWords []))) = true := by
    decide +kernel
  have h_l1 := (Bool.and_eq_true _ _).mp h_light
  have h_tr_bds := h_l1.1
  have h_l2 := (Bool.and_eq_true _ _).mp h_l1.2
  have h_q_bds := h_l2.1
  have h_l3 := (Bool.and_eq_true _ _).mp h_l2.2
  have h_ex11 := h_l3.1
  have h_exm5 := h_l3.2

  obtain ⟨h_tr_bool, h_tl30_bool⟩ := piccirillo_tr5_and_tl5_early_decoded
  have h_tl_late_bool := piccirillo_tl5_late_decoded
  obtain ⟨h_coh30, h_exm1⟩ := piccirillo_coh30_and_exact_m1_certs
  have h_ex71 := piccirillo_exact71_cert
  obtain ⟨h_scanR_eq, h_validR_orig⟩ := kh_scan_fast5_eq_and_valid piccirilloCrsR none
  obtain ⟨h_scanL_eq, h_validL_orig⟩ := kh_scan_fast5_eq_and_valid piccirilloCrsL (some (-11, 3))

  have h_tr_eq : piccirilloDecodedTR5 = piccirilloTR5 := by
    unfold piccirilloTR5
    exact (h_eq_of_bool _ _ h_tr_bool).trans h_scanR_eq

  have h_tl30_eq :
      piccirilloTL5Step30 =
        ((khMakeScanPlan piccirilloCrsL (some (-11, 3))).take 31).foldl khFastStep5 khEmptyTangle := by
    rw [h_eq_of_bool _ _ h_tl30_bool, h_foldlOpt]

  have h_tl_eq : piccirilloDecodedTL5 = piccirilloTL5 := by
    have h1 :
        piccirilloDecodedTL5 =
          ((khMakeScanPlan piccirilloCrsL (some (-11, 3))).drop 31).foldl
            khFastStep5 piccirilloTL5Step30 := by
      rw [h_eq_of_bool _ _ h_tl_late_bool, h_foldlOpt]
    have h2 :
        piccirilloDecodedTL5 = khScanFast5 piccirilloCrsL (some (-11, 3)) := by
      rw [h1, h_tl30_eq, ← List.foldl_append, List.take_append_drop]
      unfold khScanFast5
      rw [h_foldlOpt]
    unfold piccirilloTL5
    exact h2.trans h_scanL_eq

  have h_valid_decL : khValidDiffSrcBool piccirilloDecodedTL5 = true := by
    rw [h_tl_eq]
    exact h_validL_orig

  have h_valid_decR : khValidDiffSrcBool piccirilloDecodedTR5 = true := by
    rw [h_tr_eq]
    exact h_validR_orig

  have h_lazy_match : ∀ (q hMid : ℤ),
      KhLazyMatches
        (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 q hMid)
        (piccirilloThreeTerm5 q hMid) := by
    intro q hMid
    unfold piccirilloThreeTerm5
    rw [← h_tl_eq, ← h_tr_eq]
    exact kh_closed_pair_lazy_matches_valid
      piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 q hMid h_valid_decL h_valid_decR

  have h_q_tail :
      (∀ q : ℤ, 12 ≤ q → KhThreeTermExact (piccirilloThreeTerm5 q 1)) ∧
      (∀ q : ℤ, q ≤ -6 → KhThreeTermExact (piccirilloThreeTerm5 q (-1))) := by
    have h_qb_orig : khCheckPairQBoundsBool piccirilloTL5 piccirilloTR5 (-12) 4 = true := by
      rw [← h_tl_eq, ← h_tr_eq]
      exact h_q_bds
    exact exact_of_pair_quantum_bounds piccirilloTL5 piccirilloTR5 (-12) 4 h_qb_orig

  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [← h_tr_eq] at hd
    have hd_ok := List.all_eq_true.mp h_tr_bds d hd
    have ⟨hlo, hhi⟩ := (Bool.and_eq_true _ _).mp hd_ok
    exact ⟨(h_intLe_iff (-2) d.h).mp hlo, (h_intLe_iff d.h 10).mp hhi⟩
  · exact nonzero_coh_of_int_witnessLazy
      (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 3 0)
      (piccirilloThreeTerm5 3 0)
      24 piccirilloX30Words 4695 5181 1480
      (h_lazy_match 3 0) h_coh30
  · intro m hm
    by_cases hm1 : m = 1
    · rw [hm1]
      have hq7 : (3 : ℤ) + 4 * ((1 : ℕ) : ℤ) = 7 := by norm_num
      rw [hq7]
      exact exact_of_submat_mod3Lazy
        (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1)
        (piccirilloThreeTerm5 7 1)
        piccirilloPiv71InWords piccirilloPiv71OutWords
        (h_lazy_match 7 1) h_ex71
    · by_cases hm2 : m = 2
      · rw [hm2]
        have hq11 : (3 : ℤ) + 4 * ((2 : ℕ) : ℤ) = 11 := by norm_num
        rw [hq11]
        exact exact_of_submat_mod3Lazy
          (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 11 1)
          (piccirilloThreeTerm5 11 1)
          [] piccirilloPiv11OutWords
          (h_lazy_match 11 1) h_ex11
      · exact h_q_tail.1 (3 + 4 * (m : ℤ)) (by omega)
  · intro m hm
    by_cases hm1 : m = 1
    · rw [hm1]
      have hqm1 : (3 : ℤ) - 4 * ((1 : ℕ) : ℤ) = -1 := by norm_num
      rw [hqm1]
      exact exact_of_submat_mod3Lazy
        (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 (-1) (-1))
        (piccirilloThreeTerm5 (-1) (-1))
        piccirilloPivM1InWords piccirilloPivM1OutWords
        (h_lazy_match (-1) (-1)) h_exm1
    · by_cases hm2 : m = 2
      · rw [hm2]
        have hqm5 : (3 : ℤ) - 4 * ((2 : ℕ) : ℤ) = -5 := by norm_num
        rw [hqm5]
        exact exact_of_submat_mod3Lazy
          (khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 (-5) (-1))
          (piccirilloThreeTerm5 (-5) (-1))
          piccirilloPivM5InWords []
          (h_lazy_match (-5) (-1)) h_exm5
      · exact h_q_tail.2 (3 - 4 * (m : ℤ)) (by omega)


theorem piccirillo_diagram_lee_class : HasNonzeroLeeClassAtLeast piccirilloDiagram 3 :=
by
  
  
  
  have h_cb : isCheckerboardColoredBool piccirilloDiagram piccirilloCrossingSigns = true := by
    rfl
  have h_cb_ord :
      isCheckerboardColoredBool (piccirilloCrsL ++ piccirilloCrsR) piccirilloOrdCrossingSigns = true := by
    rfl
  have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        unfold insertSortedNat
        cases Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons y).trans (List.Perm.swap x y ys)
        · simp only [↓reduceIte]
          exact List.Perm.refl _
  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)
  have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b
    rw [Bool.eq_false_iff, Ne, h_ble_t]
    omega
  have h_ins_comm : ∀ (x y : ℕ) (zs : List ℕ),
      insertSortedNat x (insertSortedNat y zs) = insertSortedNat y (insertSortedNat x zs) := by
    intro x y zs
    induction zs with
    | nil =>
        cases hxy : Nat.ble x y <;> cases hyx : Nat.ble y x
        · rw [h_ble_f] at hxy hyx; omega
        · simp only [insertSortedNat, hxy, hyx, Bool.false_eq_true, ↓reduceIte]
        · simp only [insertSortedNat, hxy, hyx, Bool.false_eq_true, ↓reduceIte]
        · rw [h_ble_t] at hxy hyx
          have heq : x = y := le_antisymm hxy hyx
          subst heq
          rfl
    | cons z zs ih =>
        simp only [insertSortedNat]
        cases hxz : Nat.ble x z <;> cases hyz : Nat.ble y z
        · simp only [Bool.false_eq_true, ↓reduceIte, insertSortedNat, hxz, hyz, ih]
        · have hxy : Nat.ble x y = false := by
            rw [h_ble_f] at hxz ⊢; rw [h_ble_t] at hyz; omega
          simp only [Bool.false_eq_true, ↓reduceIte, insertSortedNat, hxz, hyz, hxy]
        · have hyx : Nat.ble y x = false := by
            rw [h_ble_t] at hxz; rw [h_ble_f] at hyz ⊢; omega
          simp only [Bool.false_eq_true, ↓reduceIte, insertSortedNat, hxz, hyz, hyx]
        · simp only [↓reduceIte, insertSortedNat, hxz, hyz]
          cases hxy : Nat.ble x y <;> cases hyx : Nat.ble y x
          · rw [h_ble_f] at hxy hyx; omega
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [h_ble_t] at hxy hyx
            have heq : x = y := le_antisymm hxy hyx
            subst heq
            rfl
  have h_perm_sort_eq : ∀ {xs ys : List ℕ}, xs.Perm ys → sortNatList xs = sortNatList ys := by
    intro xs ys hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [sortNatList, ih]
    | swap x y zs => simp [sortNatList, h_ins_comm]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have h_zip_arcs_perm : ∀ (D : PlanarDiagram) (cs : List Bool),
      cs.length = D.length →
      (diagramAllArcsFlat D).Perm (khColoredPortArcs D cs true ++ khColoredPortArcs D cs false) := by
    intro D
    induction D with
    | nil =>
        intro cs _
        simp [diagramAllArcsFlat, khColoredPortArcs]
    | cons c ds ih =>
        intro cs hlen
        cases cs with
        | nil => simp at hlen
        | cons s ss =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have ih_s := ih ss hlen
            simp only [diagramAllArcsFlat, List.flatMap_cons, khColoredPortArcs, List.zip_cons_cons]
            let L1 := khColoredPortArcs ds ss true
            let L2 := khColoredPortArcs ds ss false
            have h4 : ∀ (a0 a1 a2 a3 : ℕ) (b : Bool),
                ([a0, a1, a2, a3] ++ (L1 ++ L2)).Perm
                  (((if b == true then [a0, a2] else [a1, a3]) ++ L1) ++
                   ((if b == false then [a0, a2] else [a1, a3]) ++ L2)) := by
              intro a0 a1 a2 a3 b
              cases b
              · change ([a0, a1, a2, a3] ++ (L1 ++ L2)).Perm (([a1, a3] ++ L1) ++ ([a0, a2] ++ L2))
                rw [List.perm_iff_count]
                intro x
                simp only [List.count_cons, List.count_append, List.count_nil]
                omega
              · change ([a0, a1, a2, a3] ++ (L1 ++ L2)).Perm (([a0, a2] ++ L1) ++ ([a1, a3] ++ L2))
                rw [List.perm_iff_count]
                intro x
                simp only [List.count_cons, List.count_append, List.count_nil]
                omega
            exact (ih_s.append_left [c.1, c.2.1, c.2.2.1, c.2.2.2.1]).trans
              (h4 c.1 c.2.1 c.2.2.1 c.2.2.2.1 s)
  have h_ins_gt : ∀ (k : ℕ) (xs : List ℕ),
      (∀ y ∈ xs, y < k) → insertSortedNat k xs = xs ++ [k] := by
    intro k xs hlt
    induction xs with
    | nil => rfl
    | cons y ys ihy =>
        have hyk : y < k := hlt y List.mem_cons_self
        have hble : Nat.ble k y = false := (h_ble_f k y).mpr hyk
        simp [insertSortedNat, hble, ihy (fun z hz => hlt z (List.mem_cons_of_mem y hz))]
  have h_ins_gt2 : ∀ (k : ℕ) (xs : List ℕ),
      (∀ y ∈ xs, y < k) → insertSortedNat k (xs ++ [k]) = xs ++ [k, k] := by
    intro k xs hlt
    induction xs with
    | nil =>
        have hble : Nat.ble k k = true := (h_ble_t k k).mpr (le_refl k)
        simp [insertSortedNat, hble]
    | cons y ys ihy =>
        have hyk : y < k := hlt y List.mem_cons_self
        have hble : Nat.ble k y = false := (h_ble_f k y).mpr hyk
        simp [insertSortedNat, hble, ihy (fun z hz => hlt z (List.mem_cons_of_mem y hz))]
  have h_sort_dup_range : ∀ m : ℕ,
      sortNatList ((List.range m).map (· + 1) ++ (List.range m).map (· + 1)) =
        (List.range m).flatMap (fun k => [k + 1, k + 1]) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        have h_perm_step :
            ((List.range (m + 1)).map (· + 1) ++ (List.range (m + 1)).map (· + 1)).Perm
              ((m + 1) :: (m + 1) :: ((List.range m).map (· + 1) ++ (List.range m).map (· + 1))) := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.perm_iff_count]
          intro x
          simp only [List.count_append, List.count_cons, List.count_nil]
          omega
        rw [h_perm_sort_eq h_perm_step]
        simp only [sortNatList, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlt_all : ∀ y ∈ (List.range m).flatMap (fun k => [k + 1, k + 1]), y < m + 1 := by
          intro y hy
          rw [List.mem_flatMap] at hy
          obtain ⟨a, ha, hay⟩ := hy
          have ham : a < m := List.mem_range.mp ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hay
          rcases hay with rfl | rfl <;> omega
        rw [h_ins_gt (m + 1) _ hlt_all, h_ins_gt2 (m + 1) _ hlt_all]
  have h_wf_of_cb : ∀ (D : PlanarDiagram) (cs : List Bool),
      isCheckerboardColoredBool D cs = true → IsWellFormedDiagram D := by
    intro D cs h_cb_in
    unfold isCheckerboardColoredBool at h_cb_in
    dsimp only at h_cb_in
    have h_cb123 := (Bool.and_eq_true _ _).mp h_cb_in
    have h_cb12 := (Bool.and_eq_true _ _).mp h_cb123.1
    have h_cb1 := (Bool.and_eq_true _ _).mp h_cb12.1
    have h_len_cs : cs.length = D.length := beq_iff_eq.mp h_cb1.2
    have h_s_true :
        sortNatList (khColoredPortArcs D cs true) =
          (List.range (2 * D.length)).map (· + 1) :=
      beq_iff_eq.mp h_cb12.2
    have h_s_false :
        sortNatList (khColoredPortArcs D cs false) =
          (List.range (2 * D.length)).map (· + 1) :=
      beq_iff_eq.mp h_cb123.2
    have hp1 := h_zip_arcs_perm D cs h_len_cs
    have hp2 :
        (khColoredPortArcs D cs true ++ khColoredPortArcs D cs false).Perm
          ((List.range (2 * D.length)).map (· + 1) ++
            (List.range (2 * D.length)).map (· + 1)) := by
      have pt := (h_sort_perm (khColoredPortArcs D cs true)).symm
      have pf := (h_sort_perm (khColoredPortArcs D cs false)).symm
      rw [h_s_true] at pt
      rw [h_s_false] at pf
      exact pt.append pf
    have h_sort_all :
        sortNatList (diagramAllArcsFlat D) =
          (List.range (2 * D.length)).flatMap (fun k => [k + 1, k + 1]) := by
      rw [h_perm_sort_eq (hp1.trans hp2), h_sort_dup_range]
    unfold IsWellFormedDiagram isWellFormedDiagramBool
    rw [Bool.and_eq_true]
    exact ⟨h_cb1.1, beq_iff_eq.mpr h_sort_all⟩
  have h_wf : IsWellFormedDiagram piccirilloDiagram :=
    h_wf_of_cb piccirilloDiagram piccirilloCrossingSigns h_cb
  have h_wf_ord : IsWellFormedDiagram (piccirilloCrsL ++ piccirilloCrsR) :=
    h_wf_of_cb (piccirilloCrsL ++ piccirilloCrsR) piccirilloOrdCrossingSigns h_cb_ord
  have h_sort_eq :
      sortNatList (piccirilloScanOrderL ++ piccirilloScanOrderR) =
        sortNatList (List.range piccirilloDiagram.length) := by
    rfl
  have h_perm_idx :
      (piccirilloScanOrderL ++ piccirilloScanOrderR).Perm
        (List.range piccirilloDiagram.length) := by
    have h1 := (h_sort_perm (piccirilloScanOrderL ++ piccirilloScanOrderR)).symm
    rw [h_sort_eq] at h1
    exact h1.trans (h_sort_perm (List.range piccirilloDiagram.length))
  have h_perm_diag : (piccirilloCrsL ++ piccirilloCrsR).Perm piccirilloDiagram := by
    let getCr := fun r : ℕ => piccirilloDiagram.getD r (0, 0, 0, 0, true)
    have h_mp := h_perm_idx.map getCr
    have h_lhs : (piccirilloScanOrderL ++ piccirilloScanOrderR).map getCr =
        piccirilloCrsL ++ piccirilloCrsR := List.map_append
    have h_rhs : (List.range piccirilloDiagram.length).map getCr = piccirilloDiagram := by
      rfl
    rw [h_lhs, h_rhs] at h_mp
    exact h_mp

  
  
  obtain ⟨h_suppR, h_coh3, h_ex_pos, h_ex_neg⟩ := piccirillo_cut38_cohomology_conditions
  have h_kh0_ord : HasNonzeroKhClass (piccirilloCrsL ++ piccirilloCrsR) 0 3 :=
    (ordered_tangle_split_soundness piccirilloCrsL piccirilloCrsR piccirilloOrdCrossingSigns
      (-11) 3 (-2) 10 3 0 h_cb_ord h_suppR (by omega) (by omega)).1 h_coh3
  have h_kh0 : HasNonzeroKhClass piccirilloDiagram 0 3 :=
    (khovanov_diagram_perm_invariance (piccirilloCrsL ++ piccirilloCrsR) piccirilloDiagram
      0 3 h_wf_ord h_perm_diag).1 h_kh0_ord
  have h_kh_pos : ∀ m : ℕ, 1 ≤ m → IsExactKhAt piccirilloDiagram 1 (3 + 4 * (m : ℤ)) := by
    intro m hm
    have h_ord : IsExactKhAt (piccirilloCrsL ++ piccirilloCrsR) 1 (3 + 4 * (m : ℤ)) :=
      (ordered_tangle_split_soundness piccirilloCrsL piccirilloCrsR piccirilloOrdCrossingSigns
        (-11) 3 (-2) 10 (3 + 4 * (m : ℤ)) 1 h_cb_ord h_suppR (by omega) (by omega)).2 (h_ex_pos m hm)
    exact (khovanov_diagram_perm_invariance (piccirilloCrsL ++ piccirilloCrsR) piccirilloDiagram
      1 (3 + 4 * (m : ℤ)) h_wf_ord h_perm_diag).2 h_ord
  have h_kh_neg : ∀ m : ℕ, 1 ≤ m → IsExactKhAt piccirilloDiagram (-1) (3 - 4 * (m : ℤ)) := by
    intro m hm
    have h_ord : IsExactKhAt (piccirilloCrsL ++ piccirilloCrsR) (-1) (3 - 4 * (m : ℤ)) :=
      (ordered_tangle_split_soundness piccirilloCrsL piccirilloCrsR piccirilloOrdCrossingSigns
        (-11) 3 (-2) 10 (3 - 4 * (m : ℤ)) (-1) h_cb_ord h_suppR (by omega) (by omega)).2 (h_ex_neg m hm)
    exact (khovanov_diagram_perm_invariance (piccirilloCrsL ++ piccirilloCrsR) piccirilloDiagram
      (-1) (3 - 4 * (m : ℤ)) h_wf_ord h_perm_diag).2 h_ord
  obtain ⟨h_split, h_bi⟩ :=
    planar_lee_khovanov_bicomplex piccirilloDiagram piccirilloCrossingSigns h_cb

  
  
  have h_survival : ∀ (D : PlanarDiagram),
      IsWellFormedDiagram D →
      (∀ z : LeeGen → ℚ, leeDiff D z = khDiff D z + leePerturb D z) →
      (∀ (i q : ℤ) (x : LeeGen → ℚ), IsKhChain D i q x →
        IsKhChain D (i + 1) q (khDiff D x) ∧
        IsKhChain D (i + 1) (q + 4) (leePerturb D x) ∧
        khDiff D (khDiff D x) = 0 ∧
        khDiff D (leePerturb D x) + leePerturb D (khDiff D x) = 0 ∧
        leePerturb D (leePerturb D x) = 0) →
      HasNonzeroKhClass D 0 3 →
      (∀ m : ℕ, 1 ≤ m → IsExactKhAt D 1 (3 + 4 * (m : ℤ))) →
      (∀ m : ℕ, 1 ≤ m → IsExactKhAt D (-1) (3 - 4 * (m : ℤ))) →
      HasNonzeroLeeClassAtLeast D 3 := by
    intro D hD_wf h_sp h_bic hD_kh0 hD_pos hD_neg
    let L := allValidLeeGens D
    let mkOp (c : LeeGen → LeeGen → ℤ) (z : LeeGen → ℚ) : LeeGen → ℚ :=
      fun g' =>
        if L.contains g' then (L.map (fun g => z g * (c g g' : ℚ))).sum else 0
    have h_mkOp_zero : ∀ c, mkOp c 0 = 0 := by
      intro c
      ext g'
      simp only [mkOp, Pi.zero_apply, zero_mul, List.map_const', List.sum_replicate,
        nsmul_zero, ite_self]
    have h_mkOp_add : ∀ c (u v : LeeGen → ℚ), mkOp c (u + v) = mkOp c u + mkOp c v := by
      intro c u v
      ext g'
      simp only [mkOp, Pi.add_apply]
      split_ifs
      · simp only [add_mul, List.sum_map_add]
      · ring
    have h_mkOp_neg : ∀ c (u : LeeGen → ℚ), mkOp c (-u) = -mkOp c u := by
      intro c u
      apply eq_neg_of_add_eq_zero_left
      rw [← h_mkOp_add, neg_add_cancel, h_mkOp_zero]
    have h_mkOp_sub : ∀ c (u v : LeeGen → ℚ), mkOp c (u - v) = mkOp c u - mkOp c v := by
      intro c u v
      rw [sub_eq_add_neg, h_mkOp_add, h_mkOp_neg, sub_eq_add_neg]
    have h_mkOp_sum : ∀ c (s : Finset ℕ) (f : ℕ → LeeGen → ℚ),
        mkOp c (∑ k ∈ s, f k) = ∑ k ∈ s, mkOp c (f k) := by
      intro c s f
      induction s using Finset.induction_on with
      | empty => simp [h_mkOp_zero]
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, h_mkOp_add, ih, Finset.sum_insert ha]
    have h_d0_zero : khDiff D 0 = 0 := h_mkOp_zero (khDiffCoeffInt D)
    have h_d0_neg : ∀ u, khDiff D (-u) = -khDiff D u :=
      h_mkOp_neg (khDiffCoeffInt D)
    have h_d0_sub : ∀ u v, khDiff D (u - v) = khDiff D u - khDiff D v :=
      h_mkOp_sub (khDiffCoeffInt D)
    have h_phi_zero : leePerturb D 0 = 0 := h_mkOp_zero (leePerturbCoeffInt D)
    have h_phi_neg : ∀ u, leePerturb D (-u) = -leePerturb D u :=
      h_mkOp_neg (leePerturbCoeffInt D)
    have h_phi_sub : ∀ u v, leePerturb D (u - v) = leePerturb D u - leePerturb D v :=
      h_mkOp_sub (leePerturbCoeffInt D)
    have h_lee_sum : ∀ (s : Finset ℕ) (f : ℕ → LeeGen → ℚ),
        leeDiff D (∑ k ∈ s, f k) = ∑ k ∈ s, leeDiff D (f k) :=
      h_mkOp_sum (leeDiffCoeffInt D)

    have h_bounds : ∃ (qMin qMax : ℤ),
        (∀ g : LeeGen, L.contains g = true → qMin ≤ leeQuantumGrading D g ∧ leeQuantumGrading D g ≤ qMax) := by
      refine ⟨(L.map (leeQuantumGrading D)).foldr min 3, (L.map (leeQuantumGrading D)).foldr max 3, ?_⟩
      have h_fmax : ∀ (zs : List ℤ) (z : ℤ), z ∈ zs → z ≤ zs.foldr max 3 := by
        intro zs
        induction zs with
        | nil => intro _ h; cases h
        | cons a as ih =>
            intro z hz
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact le_max_left _ _
            · exact le_trans (ih z hmem) (le_max_right _ _)
      have h_fmin : ∀ (zs : List ℤ) (z : ℤ), z ∈ zs → zs.foldr min 3 ≤ z := by
        intro zs
        induction zs with
        | nil => intro _ h; cases h
        | cons a as ih =>
            intro z hz
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (ih z hmem)
      intro g hg
      have hg_mem : g ∈ L := List.contains_iff_mem.mp hg
      exact ⟨h_fmin _ _ (List.mem_map_of_mem hg_mem), h_fmax _ _ (List.mem_map_of_mem hg_mem)⟩
    obtain ⟨qMin, qMax, h_qBounds⟩ := h_bounds

    have h_vanish_hi : ∀ (i q : ℤ) (w : LeeGen → ℚ), qMax < q → IsKhChain D i q w → w = 0 := by
      intro i q w hq hw
      ext g
      by_contra hwg
      obtain ⟨hgL, _, hgq⟩ := hw g hwg
      have hle := (h_qBounds g hgL).2
      omega
    have h_vanish_lo : ∀ (i q : ℤ) (w : LeeGen → ℚ), q < qMin → IsKhChain D i q w → w = 0 := by
      intro i q w hq hw
      ext g
      by_contra hwg
      obtain ⟨hgL, _, hgq⟩ := hw g hwg
      have hle := (h_qBounds g hgL).1
      omega
    have h_neg_khChain : ∀ (i q : ℤ) (w : LeeGen → ℚ), IsKhChain D i q w → IsKhChain D i q (-w) := by
      intro i q w hw g hg
      exact hw g (by simpa using hg)
    have h_sub_khChain : ∀ (i q : ℤ) (u v : LeeGen → ℚ),
        IsKhChain D i q u → IsKhChain D i q v → IsKhChain D i q (u - v) := by
      intro i q u v hu hv g hg
      by_cases hug : u g = 0
      · have hvg : v g ≠ 0 := by
          intro h0
          apply hg
          simp [Pi.sub_apply, hug, h0]
        exact hv g hvg
      · exact hu g hug

    obtain ⟨x₀, hx₀_ch, hx₀_coc, hx₀_not_cob⟩ := hD_kh0
    have hx₀_d0_phi : khDiff D (leePerturb D x₀) = 0 := by
      have h_ac := (h_bic 0 3 x₀ hx₀_ch).2.2.2.1
      rw [hx₀_coc, h_phi_zero, add_zero] at h_ac
      exact h_ac
    have h_step_up : ∀ (m : ℕ) (xm : LeeGen → ℚ),
        IsKhChain D 0 (3 + 4 * (m : ℤ)) xm →
        khDiff D (leePerturb D xm) = 0 →
        ∃ x_next : LeeGen → ℚ,
          IsKhChain D 0 (3 + 4 * ((m + 1 : ℕ) : ℤ)) x_next ∧
          khDiff D x_next = -leePerturb D xm ∧
          khDiff D (leePerturb D x_next) = 0 := by
      intro m xm hxm_ch hxm_dp
      have h_phi_ch : IsKhChain D 1 (3 + 4 * ((m + 1 : ℕ) : ℤ)) (-leePerturb D xm) := by
        have hp := (h_bic 0 (3 + 4 * (m : ℤ)) xm hxm_ch).2.1
        have hq_eq : 3 + 4 * (m : ℤ) + 4 = 3 + 4 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hq_eq] at hp
        exact h_neg_khChain _ _ _ hp
      have h_phi_coc : khDiff D (-leePerturb D xm) = 0 := by
        rw [h_d0_neg, hxm_dp, neg_zero]
      obtain ⟨x_next, hx_next_ch, hx_next_eq⟩ :=
        hD_pos (m + 1) (by omega) (-leePerturb D xm) h_phi_ch h_phi_coc
      have hx_next_dp : khDiff D (leePerturb D x_next) = 0 := by
        have h_ac := (h_bic 0 (3 + 4 * ((m + 1 : ℕ) : ℤ)) x_next hx_next_ch).2.2.2.1
        have h_p2 := (h_bic 0 (3 + 4 * (m : ℤ)) xm hxm_ch).2.2.2.2
        rw [hx_next_eq, h_phi_neg, h_p2, neg_zero, add_zero] at h_ac
        exact h_ac
      exact ⟨x_next, hx_next_ch, hx_next_eq, hx_next_dp⟩

    let upPack : (m : ℕ) →
        { f : LeeGen → ℚ // IsKhChain D 0 (3 + 4 * (m : ℤ)) f ∧ khDiff D (leePerturb D f) = 0 } :=
      Nat.rec ⟨x₀, hx₀_ch, hx₀_d0_phi⟩ (fun m prev =>
        let hEx := h_step_up m prev.1 prev.2.1 prev.2.2
        ⟨Classical.choose hEx,
         (Classical.choose_spec hEx).1,
         (Classical.choose_spec hEx).2.2⟩)
    let xSeq : ℕ → LeeGen → ℚ := fun m => (upPack m).1
    have hxSeq_zero : xSeq 0 = x₀ := rfl
    have hxSeq_ch : ∀ m : ℕ, IsKhChain D 0 (3 + 4 * (m : ℤ)) (xSeq m) :=
      fun m => (upPack m).2.1
    have hxSeq_step : ∀ m : ℕ, khDiff D (xSeq (m + 1)) = -leePerturb D (xSeq m) := by
      intro m
      exact (Classical.choose_spec (h_step_up m (upPack m).1 (upPack m).2.1 (upPack m).2.2)).2.1

    let M : ℕ := (qMax - 3).toNat + 1
    let z : LeeGen → ℚ := ∑ m ∈ Finset.range (M + 1), xSeq m

    have hz_chain : IsLeeChain D 0 z := by
      intro g hzg
      have h_exists : ∃ m ∈ Finset.range (M + 1), xSeq m g ≠ 0 := by
        by_contra h_none
        apply hzg
        simp only [z, Finset.sum_apply]
        exact Finset.sum_eq_zero (fun m hm => Classical.not_not.mp fun hne => h_none ⟨m, hm, hne⟩)
      obtain ⟨m, _, hmg⟩ := h_exists
      obtain ⟨hgL, hgh, _⟩ := hxSeq_ch m g hmg
      exact ⟨hgL, hgh⟩

    have hz_filt : ∀ g : LeeGen, z g ≠ 0 → 3 ≤ leeQuantumGrading D g := by
      intro g hzg
      have h_exists : ∃ m ∈ Finset.range (M + 1), xSeq m g ≠ 0 := by
        by_contra h_none
        apply hzg
        simp only [z, Finset.sum_apply]
        exact Finset.sum_eq_zero (fun m hm => Classical.not_not.mp fun hne => h_none ⟨m, hm, hne⟩)
      obtain ⟨m, _, hmg⟩ := h_exists
      obtain ⟨_, _, hgq⟩ := hxSeq_ch m g hmg
      omega

    have hz_cocycle : leeDiff D z = 0 := by
      have h_phiM : leePerturb D (xSeq M) = 0 := by
        have hp := (h_bic 0 (3 + 4 * (M : ℤ)) (xSeq M) (hxSeq_ch M)).2.1
        apply h_vanish_hi 1 (3 + 4 * (M : ℤ) + 4) _ _ hp
        omega
      calc
        leeDiff D z
          = ∑ m ∈ Finset.range (M + 1), leeDiff D (xSeq m) := h_lee_sum _ _
        _ = ∑ m ∈ Finset.range (M + 1), (khDiff D (xSeq m) + leePerturb D (xSeq m)) := by
              refine Finset.sum_congr rfl (fun m _ => h_sp (xSeq m))
        _ = (∑ m ∈ Finset.range (M + 1), khDiff D (xSeq m)) +
            (∑ m ∈ Finset.range (M + 1), leePerturb D (xSeq m)) := Finset.sum_add_distrib
        _ = (∑ m ∈ Finset.range M, khDiff D (xSeq (m + 1)) + khDiff D (xSeq 0)) +
            (∑ m ∈ Finset.range M, leePerturb D (xSeq m) + leePerturb D (xSeq M)) := by
              rw [Finset.sum_range_succ' (fun m => khDiff D (xSeq m)) M,
                  Finset.sum_range_succ (fun m => leePerturb D (xSeq m)) M]
        _ = ∑ m ∈ Finset.range M, (khDiff D (xSeq (m + 1)) + leePerturb D (xSeq m)) := by
              rw [hxSeq_zero, hx₀_coc, h_phiM, add_zero, add_zero, ← Finset.sum_add_distrib]
        _ = 0 := by
              apply Finset.sum_eq_zero
              intro m _
              rw [hxSeq_step m, neg_add_cancel]

    let qSlice (u : LeeGen → ℚ) (q : ℤ) : LeeGen → ℚ :=
      fun g => if leeQuantumGrading D g = q then u g else 0
    have h_qSlice_ch : ∀ (i q : ℤ) (u : LeeGen → ℚ),
        IsLeeChain D i u → IsKhChain D i q (qSlice u q) := by
      intro i q u hu g hg
      simp only [qSlice] at hg
      split_ifs at hg with hq
      · obtain ⟨hgL, hgh⟩ := hu g hg
        exact ⟨hgL, hgh, hq⟩
      · exact absurd rfl hg

    let QSet : Finset ℤ := (L.map (leeQuantumGrading D)).toFinset
    have h_sum_qSlice : ∀ (i : ℤ) (u : LeeGen → ℚ),
        IsLeeChain D i u → u = ∑ q ∈ QSet, qSlice u q := by
      intro i u hu
      ext g
      simp only [Finset.sum_apply, qSlice]
      by_cases hug : u g = 0
      · simp [hug]
      · obtain ⟨hgL, _⟩ := hu g hug
        have hq_mem : leeQuantumGrading D g ∈ QSet := by
          simp only [QSet, List.mem_toFinset]
          exact List.mem_map_of_mem (List.contains_iff_mem.mp hgL)
        rw [Finset.sum_ite_eq QSet (leeQuantumGrading D g) (fun _ => u g)]
        simp [hq_mem]

    have h_mkOp_sumZ : ∀ c (s : Finset ℤ) (f : ℤ → LeeGen → ℚ),
        mkOp c (∑ q ∈ s, f q) = ∑ q ∈ s, mkOp c (f q) := by
      intro c s f
      induction s using Finset.induction_on with
      | empty => simp [h_mkOp_zero]
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, h_mkOp_add, ih, Finset.sum_insert ha]

    have h_d0_slice_eval : ∀ (i : ℤ) (u : LeeGen → ℚ), IsLeeChain D i u →
        ∀ g' : LeeGen, khDiff D u g' = khDiff D (qSlice u (leeQuantumGrading D g')) g' := by
      intro i u hu g'
      conv_lhs => rw [h_sum_qSlice i u hu]
      change mkOp (khDiffCoeffInt D) (∑ q ∈ QSet, qSlice u q) g' = _
      rw [h_mkOp_sumZ, Finset.sum_apply]
      change (∑ q ∈ QSet, khDiff D (qSlice u q) g') = _
      by_cases hmem : leeQuantumGrading D g' ∈ QSet
      · rw [Finset.sum_eq_single (leeQuantumGrading D g')]
        · intro q _ hne
          by_contra hnz
          have hch := (h_bic i q (qSlice u q) (h_qSlice_ch i q u hu)).1
          exact hne (hch g' hnz).2.2.symm
        · intro h_not; exact absurd hmem h_not
      · have h_all0 : ∀ q ∈ QSet, khDiff D (qSlice u q) g' = 0 := by
          intro q _
          by_contra hnz
          have hch := (h_bic i q (qSlice u q) (h_qSlice_ch i q u hu)).1
          have hg'L := (hch g' hnz).1
          apply hmem
          simp only [QSet, List.mem_toFinset]
          exact List.mem_map_of_mem (List.contains_iff_mem.mp hg'L)
        rw [Finset.sum_eq_zero h_all0]
        symm
        by_contra hnz
        have hch := (h_bic i (leeQuantumGrading D g') _ (h_qSlice_ch i _ u hu)).1
        have hg'L := (hch g' hnz).1
        apply hmem
        simp only [QSet, List.mem_toFinset]
        exact List.mem_map_of_mem (List.contains_iff_mem.mp hg'L)

    have h_phi_slice_eval : ∀ (i : ℤ) (u : LeeGen → ℚ), IsLeeChain D i u →
        ∀ g' : LeeGen, leePerturb D u g' = leePerturb D (qSlice u (leeQuantumGrading D g' - 4)) g' := by
      intro i u hu g'
      conv_lhs => rw [h_sum_qSlice i u hu]
      change mkOp (leePerturbCoeffInt D) (∑ q ∈ QSet, qSlice u q) g' = _
      rw [h_mkOp_sumZ, Finset.sum_apply]
      change (∑ q ∈ QSet, leePerturb D (qSlice u q) g') = _
      by_cases hmem : leeQuantumGrading D g' - 4 ∈ QSet
      · rw [Finset.sum_eq_single (leeQuantumGrading D g' - 4)]
        · intro q _ hne
          by_contra hnz
          have hch := (h_bic i q (qSlice u q) (h_qSlice_ch i q u hu)).2.1
          have hq4 := (hch g' hnz).2.2
          apply hne
          omega
        · intro h_not; exact absurd hmem h_not
      · have h_all0 : ∀ q ∈ QSet, leePerturb D (qSlice u q) g' = 0 := by
          intro q hq_in
          by_contra hnz
          have hch := (h_bic i q (qSlice u q) (h_qSlice_ch i q u hu)).2.1
          have hq4 := (hch g' hnz).2.2
          have h_eq : q = leeQuantumGrading D g' - 4 := by omega
          exact hmem (h_eq ▸ hq_in)
        rw [Finset.sum_eq_zero h_all0]
        symm
        by_contra hnz
        have h_slice_zero : qSlice u (leeQuantumGrading D g' - 4) = 0 := by
          ext g
          simp only [qSlice, Pi.zero_apply]
          split_ifs with hqg
          · by_contra hug
            obtain ⟨hgL, _⟩ := hu g hug
            apply hmem
            rw [← hqg]
            simp only [QSet, List.mem_toFinset]
            exact List.mem_map_of_mem (List.contains_iff_mem.mp hgL)
          · rfl
        rw [h_slice_zero, h_phi_zero] at hnz
        exact hnz rfl

    have hz_not_cob : ¬ ∃ y : LeeGen → ℚ, IsLeeChain D (-1) y ∧ leeDiff D y = z := by
      rintro ⟨y, hy_ch, hy_eq⟩
      let yk : ℤ → LeeGen → ℚ := fun k => qSlice y (3 + 4 * k)
      have hyk_ch : ∀ k : ℤ, IsKhChain D (-1) (3 + 4 * k) (yk k) :=
        fun k => h_qSlice_ch (-1) (3 + 4 * k) y hy_ch

      have hyk_neg_eq : ∀ k : ℤ, k < 0 → khDiff D (yk k) + leePerturb D (yk (k - 1)) = 0 := by
        intro k hk
        ext g'
        simp only [Pi.add_apply, Pi.zero_apply]
        by_cases hqg' : leeQuantumGrading D g' = 3 + 4 * k
        · have hd0 : khDiff D (yk k) g' = khDiff D y g' := by
            have := h_d0_slice_eval (-1) y hy_ch g'
            rw [hqg'] at this
            exact this.symm
          have hph : leePerturb D (yk (k - 1)) g' = leePerturb D y g' := by
            have := h_phi_slice_eval (-1) y hy_ch g'
            have hsub : 3 + 4 * k - 4 = 3 + 4 * (k - 1) := by ring
            rw [hqg', hsub] at this
            exact this.symm
          rw [hd0, hph]
          have h_sum_eq : khDiff D y g' + leePerturb D y g' = z g' := by
            have := congr_fun (h_sp y) g'
            rw [hy_eq] at this
            exact this.symm
          rw [h_sum_eq]
          by_contra hzg'
          have hge3 := hz_filt g' hzg'
          omega
        · have hd0_0 : khDiff D (yk k) g' = 0 := by
            by_contra hnz
            exact hqg' ((h_bic (-1) (3 + 4 * k) (yk k) (hyk_ch k)).1 g' hnz).2.2
          have hph_0 : leePerturb D (yk (k - 1)) g' = 0 := by
            by_contra hnz
            have hq4 := ((h_bic (-1) (3 + 4 * (k - 1)) (yk (k - 1)) (hyk_ch (k - 1))).2.1 g' hnz).2.2
            apply hqg'
            omega
          rw [hd0_0, hph_0, add_zero]

      have hyk_zero_eq : khDiff D (yk 0) + leePerturb D (yk (-1)) = x₀ := by
        ext g'
        simp only [Pi.add_apply]
        by_cases hqg' : leeQuantumGrading D g' = 3
        · have hd0 : khDiff D (yk 0) g' = khDiff D y g' := by
            have := h_d0_slice_eval (-1) y hy_ch g'
            have h30 : (3 : ℤ) = 3 + 4 * 0 := by ring
            rw [hqg', h30] at this
            exact this.symm
          have hph : leePerturb D (yk (-1)) g' = leePerturb D y g' := by
            have := h_phi_slice_eval (-1) y hy_ch g'
            have hsub : (3 : ℤ) - 4 = 3 + 4 * (-1) := by ring
            rw [hqg', hsub] at this
            exact this.symm
          rw [hd0, hph]
          have h_sum_eq : khDiff D y g' + leePerturb D y g' = z g' := by
            have := congr_fun (h_sp y) g'
            rw [hy_eq] at this
            exact this.symm
          rw [h_sum_eq]
          simp only [z, Finset.sum_apply]
          rw [Finset.sum_eq_single 0]
          · rfl
          · intro m _ hm0
            by_contra hxm
            have hqm := (hxSeq_ch m g' hxm).2.2
            omega
          · simp
        · have hd0_0 : khDiff D (yk 0) g' = 0 := by
            by_contra hnz
            have hq := ((h_bic (-1) (3 + 4 * 0) (yk 0) (hyk_ch 0)).1 g' hnz).2.2
            apply hqg'; omega
          have hph_0 : leePerturb D (yk (-1)) g' = 0 := by
            by_contra hnz
            have hq := ((h_bic (-1) (3 + 4 * (-1)) (yk (-1)) (hyk_ch (-1))).2.1 g' hnz).2.2
            apply hqg'; omega
          have hx0_0 : x₀ g' = 0 := by
            by_contra hnz
            exact hqg' (hx₀_ch g' hnz).2.2
          rw [hd0_0, hph_0, hx0_0, add_zero]

      let K : ℕ := (3 - qMin).toNat + 1
      have h_descent : ∀ s : ℕ, s < K →
          ∃ (u_curr u_prev : LeeGen → ℚ),
            let ks : ℤ := -(K : ℤ) + (s : ℤ)
            IsKhChain D (-2) (3 + 4 * ks) u_curr ∧
            IsKhChain D (-2) (3 + 4 * (ks - 1)) u_prev ∧
            khDiff D u_curr = yk ks - leePerturb D u_prev := by
        intro s
        induction s with
        | zero =>
            intro _
            refine ⟨0, 0, ?_, ?_, ?_⟩
            · intro g hg; exact absurd rfl hg
            · intro g hg; exact absurd rfl hg
            · simp only [Nat.cast_zero, add_zero]
              have hyK : yk (-(K : ℤ)) = 0 := by
                apply h_vanish_lo (-1) (3 + 4 * (-(K : ℤ))) (yk (-(K : ℤ))) _ (hyk_ch (-(K : ℤ)))
                omega
              rw [h_d0_zero, hyK, h_phi_zero, sub_zero]
        | succ s ih =>
            intro hsK
            obtain ⟨u_s, u_sm1, hu_s_ch, hu_sm1_ch, hu_s_eq⟩ := ih (by omega)
            let ks : ℤ := -(K : ℤ) + (s : ℤ)
            let k1 : ℤ := -(K : ℤ) + ((s + 1 : ℕ) : ℤ)
            have hk1_eq : k1 = ks + 1 := by omega
            have hk1_neg : k1 < 0 := by omega
            have h_phi_us_ch : IsKhChain D (-1) (3 + 4 * k1) (leePerturb D u_s) := by
              have hp := (h_bic (-2) (3 + 4 * ks) u_s hu_s_ch).2.1
              have h1 : (-2 : ℤ) + 1 = -1 := by omega
              have h2 : 3 + 4 * ks + 4 = 3 + 4 * k1 := by rw [hk1_eq]; ring
              rw [h1, h2] at hp
              exact hp
            let w1 := yk k1 - leePerturb D u_s
            have hw1_ch : IsKhChain D (-1) (3 + 4 * k1) w1 :=
              h_sub_khChain (-1) (3 + 4 * k1) (yk k1) (leePerturb D u_s) (hyk_ch k1) h_phi_us_ch
            have hw1_coc : khDiff D w1 = 0 := by
              dsimp [w1]
              rw [h_d0_sub]
              have h_ac := (h_bic (-2) (3 + 4 * ks) u_s hu_s_ch).2.2.2.1
              have h_d0_phi_us : khDiff D (leePerturb D u_s) = -leePerturb D (khDiff D u_s) :=
                eq_neg_of_add_eq_zero_left h_ac
              have h_yk1 := hyk_neg_eq k1 hk1_neg
              have hk1_sub : k1 - 1 = ks := by rw [hk1_eq]; ring
              rw [hk1_sub] at h_yk1
              have h_d0_yk1 : khDiff D (yk k1) = -leePerturb D (yk ks) :=
                eq_neg_of_add_eq_zero_left h_yk1
              have h_p2 := (h_bic (-2) (3 + 4 * (ks - 1)) u_sm1 hu_sm1_ch).2.2.2.2
              rw [h_d0_yk1, h_d0_phi_us, hu_s_eq, h_phi_sub, h_p2, sub_zero]
              abel
            let m_pos : ℕ := (-k1).toNat
            have hm_pos : 1 ≤ m_pos := by omega
            have hq_m : 3 + 4 * k1 = 3 - 4 * (m_pos : ℤ) := by omega
            rw [hq_m] at hw1_ch
            obtain ⟨u_next, hu_next_ch, hu_next_eq⟩ := hD_neg m_pos hm_pos w1 hw1_ch hw1_coc
            rw [← hq_m] at hu_next_ch
            have h_prev_idx : 3 + 4 * (k1 - 1) = 3 + 4 * ks := by rw [hk1_eq]; ring
            refine ⟨u_next, u_s, hu_next_ch, ?_, hu_next_eq⟩
            rw [h_prev_idx]
            exact hu_s_ch

      have hK_pos : K - 1 < K := by omega
      obtain ⟨u_neg1, u_neg2, hu_neg1_ch, hu_neg2_ch, hu_neg1_eq⟩ := h_descent (K - 1) hK_pos
      have h_ks_last : -(K : ℤ) + ((K - 1 : ℕ) : ℤ) = -1 := by omega
      rw [h_ks_last] at hu_neg1_ch hu_neg2_ch hu_neg1_eq
      have h_phi_uneg1_ch : IsKhChain D (-1) 3 (leePerturb D u_neg1) := by
        have hp := (h_bic (-2) (3 + 4 * (-1 : ℤ)) u_neg1 hu_neg1_ch).2.1
        simpa using hp
      let y0_hat := yk 0 - leePerturb D u_neg1
      have hy0_hat_ch : IsKhChain D (-1) 3 y0_hat := by
        have hy0_ch : IsKhChain D (-1) 3 (yk 0) := by simpa using hyk_ch 0
        exact h_sub_khChain (-1) 3 (yk 0) (leePerturb D u_neg1) hy0_ch h_phi_uneg1_ch
      have hy0_hat_eq : khDiff D y0_hat = x₀ := by
        dsimp [y0_hat]
        rw [h_d0_sub]
        have h_ac := (h_bic (-2) (3 + 4 * (-1 : ℤ)) u_neg1 hu_neg1_ch).2.2.2.1
        have h_d0_phi : khDiff D (leePerturb D u_neg1) = -leePerturb D (khDiff D u_neg1) :=
          eq_neg_of_add_eq_zero_left h_ac
        have h_p2 := (h_bic (-2) (3 + 4 * ((-1 : ℤ) - 1)) u_neg2 hu_neg2_ch).2.2.2.2
        have h_d0_yk0 : khDiff D (yk 0) = x₀ - leePerturb D (yk (-1)) :=
          eq_sub_of_add_eq hyk_zero_eq
        rw [h_d0_yk0, h_d0_phi, hu_neg1_eq, h_phi_sub, h_p2, sub_zero]
        abel
      exact hx₀_not_cob ⟨y0_hat, by simpa using hy0_hat_ch, hy0_hat_eq⟩

    exact ⟨hD_wf, z, hz_chain, hz_filt, hz_cocycle, hz_not_cob⟩

  exact h_survival piccirilloDiagram h_wf h_split h_bi h_kh0 h_kh_pos h_kh_neg

