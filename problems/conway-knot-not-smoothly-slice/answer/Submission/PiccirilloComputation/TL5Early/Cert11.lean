import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert131
import Submission.PiccirilloComputation.TL5Early.Cert09

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_steps_22_to_24 : khComplexEqBool piccirilloTL5Step24
      (khFoldlOpt khReifyComplexShallow khFastStep5 piccirilloTL5Step21
        (((khMakeScanPlan piccirilloCrsL (some (-11, 3))).take 25).drop 22)) = true :=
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
  have h_rDegLazy : ∀ (d d' : KhTangleDeg), khReifyDegLazy d = some d' → d' = d := by
    rintro ⟨dh, dobs, ddf⟩ d' h
    unfold khReifyDegLazy at h
    dsimp only at h
    cases hh : khReifyInt dh with
    | none => rw [hh] at h; cases h
    | some h' =>
        rw [hh] at h
        rw [← Option.some.inj h, h_rInt dh h' hh]
  have h_rCompLazy : ∀ (T T' : KhTangleComplex), khReifyComplexLazy T = some T' → T' = T := by
    rintro ⟨fr, dg⟩ T' h
    unfold khReifyComplexLazy at h
    dsimp only at h
    cases hf : khReifyList khReifyNat fr with
    | none => rw [hf] at h; cases h
    | some f' =>
        cases hd : khReifyList khReifyDegLazy dg with
        | none => rw [hf, hd] at h; cases h
        | some d' =>
            rw [hf, hd] at h
            rw [← Option.some.inj h, h_rList khReifyNat h_rNat fr f' hf,
                h_rList khReifyDegLazy h_rDegLazy dg d' hd]
  have h_foldGo_gen : ∀ {α β : Type} (rf : α → Option α),
      (∀ x y, rf x = some y → y = x) →
      ∀ (f : α → β → α) (xs : List β) (acc : α),
        khFoldlOptGo rf f acc xs = xs.foldl f acc := by
    intro α β rf hrf f xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
        intro acc
        unfold khFoldlOptGo
        cases hr : rf (f acc x) with
        | none => rfl
        | some acc' =>
            dsimp only
            rw [hrf (f acc x) acc' hr]
            exact ih (f acc x)
  have h_foldlOpt_gen : ∀ {α β : Type} (rf : α → Option α),
      (∀ x y, rf x = some y → y = x) →
      ∀ (f : α → β → α) (init : α) (xs : List β),
        khFoldlOpt rf f init xs = xs.foldl f init := by
    intro α β rf hrf f init xs
    cases xs with
    | nil =>
        unfold khFoldlOpt
        cases hr : rf init with
        | none => rfl
        | some a => exact hrf init a hr
    | cons x xs =>
        unfold khFoldlOpt
        cases hr : rf init with
        | none => rfl
        | some init' =>
            dsimp only
            rw [hrf init init' hr]
            exact h_foldGo_gen rf hrf f (x :: xs) init
  have h_foldlOpt_shallow := @h_foldlOpt_gen KhTangleComplex (Crossing × Option (ℤ × ℤ)) khReifyComplexShallow h_rComp
  have h_foldlOpt_lazy := @h_foldlOpt_gen KhTangleComplex ℤ khReifyComplexLazy h_rCompLazy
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
  have h_boolEq_refl : ∀ b : Bool, khBoolEq b b = true := by
    intro b
    cases b <;> rfl
  have h_intEq_refl : ∀ a : ℤ, khIntEq a a = true := by
    intro a
    exact (h_intEq_iff a a).mpr rfl
  have h_natListEq_refl : ∀ l : List ℕ, khNatListEq l l = true := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        unfold khNatListEq
        rw [Bool.and_eq_true]
        exact ⟨Nat.beq_refl x, ih⟩
  have h_matchEq_refl : ∀ m : KhMatching, khMatchingEq m m = true := by
    intro m
    induction m with
    | nil => rfl
    | cons p as ih =>
        rcases p with ⟨a1, a2⟩
        unfold khMatchingEq
        simp only [Bool.and_eq_true]
        exact ⟨⟨Nat.beq_refl a1, Nat.beq_refl a2⟩, ih⟩
  have h_fracEq_refl : ∀ f : KhFrac, khFracEqBool f f = true := by
    rintro ⟨p, n, d⟩
    unfold khFracEqBool
    simp only [Bool.and_eq_true]
    exact ⟨⟨h_boolEq_refl p, Nat.beq_refl n⟩, Nat.beq_refl d⟩
  have h_lcEq_refl : ∀ l : KhCobLinComb, khLcEqBool l l = true := by
    intro l
    induction l with
    | nil => rfl
    | cons p xs ih =>
        rcases p with ⟨m, f⟩
        unfold khLcEqBool
        simp only [Bool.and_eq_true]
        exact ⟨⟨Nat.beq_refl m, h_fracEq_refl f⟩, ih⟩
  have h_objsEq_refl : ∀ o : List (KhMatching × ℤ), khObjsEqBool o o = true := by
    intro o
    induction o with
    | nil => rfl
    | cons p xs ih =>
        rcases p with ⟨m, q⟩
        unfold khObjsEqBool
        simp only [Bool.and_eq_true]
        exact ⟨⟨h_matchEq_refl m, h_intEq_refl q⟩, ih⟩
  have h_diffEq_refl : ∀ df : List ((ℕ × ℕ) × KhCobLinComb), khDiffEqBool df df = true := by
    intro df
    induction df with
    | nil => rfl
    | cons p xs ih =>
        rcases p with ⟨⟨s, t⟩, lc⟩
        unfold khDiffEqBool
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨Nat.beq_refl s, Nat.beq_refl t⟩, h_lcEq_refl lc⟩, ih⟩
  have h_degsEq_refl : ∀ ds : List KhTangleDeg, khDegsEqBool ds ds = true := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d xs ih =>
        rcases d with ⟨dh, o, df⟩
        unfold khDegsEqBool
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨h_intEq_refl dh, h_objsEq_refl o⟩, h_diffEq_refl df⟩, ih⟩
  have h_complexEq_refl : ∀ T : KhTangleComplex, khComplexEqBool T T = true := by
    rintro ⟨fr, dg⟩
    unfold khComplexEqBool
    rw [Bool.and_eq_true]
    exact ⟨h_natListEq_refl fr, h_degsEq_refl dg⟩
  have h_complexEq_iff : ∀ T₁ T₂ : KhTangleComplex, khComplexEqBool T₁ T₂ = true ↔ T₁ = T₂ := by
    intro T₁ T₂
    refine ⟨h_eq_of_bool T₁ T₂, ?_⟩
    rintro rfl
    exact h_complexEq_refl T₁
  have h_intListEq : ∀ l₁ l₂ : List ℤ, khIntListEq2224 l₁ l₂ = true → l₁ = l₂ := by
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
            unfold khIntListEq2224 at h
            have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
            rw [(h_intEq_iff x y).mp h1, ih ys h2]
  have h_crossingEq : ∀ c₁ c₂ : Crossing, khCrossingEq2224 c₁ c₂ = true → c₁ = c₂ := by
    rintro ⟨a1, b1, c1, d1, s1⟩ ⟨a2, b2, c2, d2, s2⟩ h
    unfold khCrossingEq2224 at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hs⟩
    rw [Nat.beq_eq.mp ha, Nat.beq_eq.mp hb, Nat.beq_eq.mp hc, Nat.beq_eq.mp hd, h_boolEq s1 s2 hs]
  have h_winOptEq : ∀ w₁ w₂ : Option (ℤ × ℤ), khWinOptEq2224 w₁ w₂ = true → w₁ = w₂ := by
    intro w₁ w₂ h
    cases w₁ with
    | none =>
        cases w₂ with
        | none => rfl
        | some _ => cases h
    | some p₁ =>
        cases w₂ with
        | none => cases h
        | some p₂ =>
            rcases p₁ with ⟨lo1, hi1⟩
            rcases p₂ with ⟨lo2, hi2⟩
            unfold khWinOptEq2224 at h
            have ⟨hlo, hhi⟩ := (Bool.and_eq_true _ _).mp h
            rw [(h_intEq_iff lo1 lo2).mp hlo, (h_intEq_iff hi1 hi2).mp hhi]
  have h_planListEq : ∀ p₁ p₂ : List (Crossing × Option (ℤ × ℤ)),
      khPlanListEq2224 p₁ p₂ = true → p₁ = p₂ := by
    intro p₁
    induction p₁ with
    | nil =>
        intro p₂ h
        cases p₂ with
        | nil => rfl
        | cons _ _ => cases h
    | cons s₁ xs ih =>
        intro p₂ h
        cases p₂ with
        | nil => cases h
        | cons s₂ ys =>
            rcases s₁ with ⟨c1, w1⟩
            rcases s₂ with ⟨c2, w2⟩
            unfold khPlanListEq2224 at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨hc, hw⟩, hxs⟩
            rw [h_crossingEq c1 c2 hc, h_winOptEq w1 w2 hw, ih ys hxs]
  have h_fastStep_split : ∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)),
      khFastStep5 T (c, win) =
        ((khFastAttachAll5 T c win).degs.map KhTangleDeg.h).foldl khFastElimDeg5
          (khFastAttachAll5 T c win) := by
    intro T c win
    unfold khFastStep5
    dsimp only
    cases hr1 : khReifyComplexShallow (khFastAttachAll5 T c win) with
    | none => rfl
    | some T_unred =>
        dsimp only
        rw [h_rComp (khFastAttachAll5 T c win) T_unred hr1]
        let Tu := khFastAttachAll5 T c win
        let T_red := khFoldlOpt khReifyComplexLazy khFastElimDeg5 Tu (Tu.degs.map KhTangleDeg.h)
        change (khReifyComplexShallow T_red).getD T_red = (Tu.degs.map KhTangleDeg.h).foldl khFastElimDeg5 Tu
        cases hr2 : khReifyComplexShallow T_red with
        | none =>
            dsimp only [Option.getD]
            exact h_foldlOpt_lazy khFastElimDeg5 Tu (Tu.degs.map KhTangleDeg.h)
        | some T_red' =>
            dsimp only [Option.getD]
            rw [h_rComp T_red T_red' hr2]
            exact h_foldlOpt_lazy khFastElimDeg5 Tu (Tu.degs.map KhTangleDeg.h)
  have h_half_ab_gluing : ∀ (T_in M T_out : KhTangleComplex)
      (step : Crossing × Option (ℤ × ℤ)) (hs1 hs2 : List ℤ),
      khCheckStepHalfA2224 T_in step hs1 hs2 M = true →
      khComplexEqBool T_out (khFoldlOpt khReifyComplexLazy khFastElimDeg5 M hs2) = true →
      T_out = khFastStep5 T_in step := by
    rintro T_in M T_out ⟨c, win⟩ hs1 hs2 hA hB
    let Tu := khFastAttachAll5 T_in c win
    have hA' : (khIntListEq2224 (Tu.degs.map KhTangleDeg.h) (hs1 ++ hs2) &&
        khComplexEqBool M (khFoldlOpt khReifyComplexLazy khFastElimDeg5 Tu hs1)) = true := by
      unfold khCheckStepHalfA2224 at hA
      dsimp only at hA
      cases hr : khReifyComplexShallow (khFastAttachAll5 T_in c win) with
      | none =>
          rw [hr] at hA
          exact hA
      | some Tu' =>
          rw [hr] at hA
          dsimp only at hA
          rw [h_rComp (khFastAttachAll5 T_in c win) Tu' hr] at hA
          exact hA
    obtain ⟨h_hs_bool, hM_bool⟩ := (Bool.and_eq_true _ _).mp hA'
    have h_hs : Tu.degs.map KhTangleDeg.h = hs1 ++ hs2 := h_intListEq _ _ h_hs_bool
    have hM : M = hs1.foldl khFastElimDeg5 Tu :=
      (h_eq_of_bool _ _ hM_bool).trans (h_foldlOpt_lazy khFastElimDeg5 Tu hs1)
    have hOut : T_out = hs2.foldl khFastElimDeg5 M :=
      (h_eq_of_bool _ _ hB).trans (h_foldlOpt_lazy khFastElimDeg5 M hs2)
    calc T_out
      _ = hs2.foldl khFastElimDeg5 M := hOut
      _ = hs2.foldl khFastElimDeg5 (hs1.foldl khFastElimDeg5 Tu) :=
            congrArg (fun X => hs2.foldl khFastElimDeg5 X) hM
      _ = (hs1 ++ hs2).foldl khFastElimDeg5 Tu := (List.foldl_append).symm
      _ = (Tu.degs.map KhTangleDeg.h).foldl khFastElimDeg5 Tu :=
            congrArg (fun L => L.foldl khFastElimDeg5 Tu) h_hs.symm
      _ = khFastStep5 T_in (c, win) := (h_fastStep_split T_in c win).symm
  have h_fold3 : ∀ {α β : Type} (f : α → β → α) (x0 x1 x2 x3 : α) (s1 s2 s3 : β),
      x1 = f x0 s1 → x2 = f x1 s2 → x3 = f x2 s3 →
      [s1, s2, s3].foldl f x0 = x3 := by
    intro α β f x0 x1 x2 x3 s1 s2 s3 h1 h2 h3
    dsimp only [List.foldl_cons, List.foldl_nil]
    exact (congrArg (fun z => f (f z s2) s3) h1.symm).trans
      ((congrArg (fun z => f z s3) h2.symm).trans h3.symm)
  have h_plan_bool :
      khPlanListEq2224
        (((khMakeScanPlan piccirilloCrsL (some (-11, 3))).take 25).drop 22)
        [piccirilloStep22, piccirilloStep23, piccirilloStep24] = true := by
    rfl
  have h_plan_slice :
      ((khMakeScanPlan piccirilloCrsL (some (-11, 3))).take 25).drop 22 =
        [piccirilloStep22, piccirilloStep23, piccirilloStep24] :=
    h_planListEq _ _ h_plan_bool
  have h22 : piccirilloTL5Step22 = khFastStep5 piccirilloTL5Step21 piccirilloStep22 :=
    h_eq_of_bool _ _ piccirillo_tl5_step22_cert
  have h23 : piccirilloTL5Step23 = khFastStep5 piccirilloTL5Step22 piccirilloStep23 :=
    h_eq_of_bool _ _ piccirillo_tl5_step23_cert
  have h24 : piccirilloTL5Step24 = khFastStep5 piccirilloTL5Step23 piccirilloStep24 :=
    h_half_ab_gluing piccirilloTL5Step23 piccirilloTL5Step24Mid piccirilloTL5Step24
      piccirilloStep24 [-1, 0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11]
      piccirillo_tl5_step24_half_a_cert piccirillo_tl5_step24_half_b_cert
  let P_slice := ((khMakeScanPlan piccirilloCrsL (some (-11, 3))).take 25).drop 22
  have h_rhs1 :
      khFoldlOpt khReifyComplexShallow khFastStep5 piccirilloTL5Step21 P_slice =
        P_slice.foldl khFastStep5 piccirilloTL5Step21 :=
    h_foldlOpt_shallow khFastStep5 piccirilloTL5Step21 P_slice
  have h_rhs2 :
      P_slice.foldl khFastStep5 piccirilloTL5Step21 =
        [piccirilloStep22, piccirilloStep23, piccirilloStep24].foldl khFastStep5 piccirilloTL5Step21 :=
    congrArg (fun L => L.foldl khFastStep5 piccirilloTL5Step21) h_plan_slice
  have h_rhs3 :
      [piccirilloStep22, piccirilloStep23, piccirilloStep24].foldl khFastStep5 piccirilloTL5Step21 =
        piccirilloTL5Step24 :=
    h_fold3 khFastStep5 piccirilloTL5Step21 piccirilloTL5Step22 piccirilloTL5Step23 piccirilloTL5Step24
      piccirilloStep22 piccirilloStep23 piccirilloStep24 h22 h23 h24
  exact (h_complexEq_iff piccirilloTL5Step24 _).mpr (h_rhs1.trans (h_rhs2.trans h_rhs3)).symm

