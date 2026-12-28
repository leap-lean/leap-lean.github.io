import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part10

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem kh_fast_reify_vec_q4_spec : TrieAndFracSpec → KhFastDataSpec :=
by
  intro hTF
  rcases hTF with ⟨hTF_can_empty, hTF_can_set, -, -, hTF_get_set, -, -, -, -,
    hTF_isEmpty_iff, hTF_toList, -, -, -, hTF_nonneg, -, -, -, -, -, -, -, -, -,
    hTF_zero_rat, -, -, -, -, -, -, -, hTF_eval_trie, -, -⟩
  have h_lt_two_pow_self : ∀ k : ℕ, k < 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have h_two_pow_pos : ∀ k : ℕ, 0 < 2 ^ k := by
    intro k
    have := h_lt_two_pow_self k
    omega
  
  have c1 : ∀ b : Bool, khReifyBool b = some b := by
    intro b; cases b <;> rfl
  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    intro b hb; interval_cases b <;> rfl
  have h_ble16_false : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne; omega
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
  have h_hex : ∀ (fuel n : ℕ), khEvalNatHexFast fuel n = some n := by
    intro fuel
    induction fuel with
    | zero => intro n; rfl
    | succ fuel ih =>
        intro n
        unfold khEvalNatHexFast
        cases h16 : Nat.ble 16 n
        · exact congrArg some (h_nib n (h_ble16_false n h16))
        · dsimp only
          rw [ih (Nat.shiftRight n 4), h_nib (Nat.land n 15) (h_land15 n)]
          exact congrArg some (h_nibble_recon n)
  have h_rNat : ∀ n : ℕ, khReifyNat n = some n := by
    intro n
    unfold khReifyNat
    cases h16 : Nat.ble 16 n
    · exact congrArg some (h_nib n (h_ble16_false n h16))
    · exact h_hex 8 n
  have h_pingNat : ∀ n : ℕ, khPingBigNat n = some n := by
    intro n
    unfold khPingBigNat
    have h0 : Nat.ble 0 n = true := Nat.ble_eq.mpr (Nat.zero_le n)
    rw [h0]
  have c2 : ∀ n : ℕ, khReifyNat n = some n ∧ khPingBigNat n = some n :=
    fun n => ⟨h_rNat n, h_pingNat n⟩
  have c3 : ∀ z : ℤ, khReifyInt z = some z ∧ khPingBigInt z = some z := by
    intro z
    cases z with
    | ofNat n =>
        dsimp only [khReifyInt, khPingBigInt]
        rw [h_rNat n, h_pingNat n]; exact ⟨rfl, rfl⟩
    | negSucc n =>
        dsimp only [khReifyInt, khPingBigInt]
        rw [h_rNat n, h_pingNat n]; exact ⟨rfl, rfl⟩
  have c4 : ∀ f : KhFrac, khReifyFrac f = some f := by
    rintro ⟨b, n, d⟩
    dsimp only [khReifyFrac]
    rw [c1 b, h_rNat n, h_rNat d]
  have c5 : ∀ {α : Type} (t : KhNatTrie α), khReifyTrie t = some t := by
    intro α t; cases t <;> rfl
  have c6 : ∀ xs : List ℕ, khForceListNatSpine xs = some xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih => unfold khForceListNatSpine; rw [ih]
  have c7 : ∀ ps : List (ℕ × ℕ), khForceListPairSpine ps = some ps := by
    intro ps
    induction ps with
    | nil => rfl
    | cons a as ih => unfold khForceListPairSpine; rw [ih]
  have h_rev : ∀ {α : Type} (ra : α → Option α), (∀ x, ra x = some x) →
      ∀ (xs acc : List α), khReifyRevAux ra xs acc = some (xs.reverse ++ acc) := by
    intro α ra hra xs
    induction xs with
    | nil => intro acc; simp [khReifyRevAux]
    | cons x xs ih =>
        intro acc
        dsimp only [khReifyRevAux]
        rw [hra x]
        dsimp only
        rw [ih (x :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]
  have c12 : ∀ {α : Type} (ra : α → Option α), (∀ x, ra x = some x) →
      (∀ x, khForceOpt ra x = some x) ∧
      (∀ o, khReifyOpt ra o = some o) ∧
      (∀ xs, khReifyHead ra xs = some xs) ∧
      (∀ xs, khReifyList ra xs = some xs) := by
    intro α ra hra
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x; unfold khForceOpt; rw [hra x]
    · intro o; cases o with | none => rfl | some x => dsimp only [khReifyOpt]; rw [hra x]
    · intro xs; cases xs with
      | nil => rfl
      | cons x rest => dsimp only [khReifyHead]; rw [hra x]; cases rest <;> rfl
    · intro xs
      unfold khReifyList
      rw [h_rev ra hra xs [], List.append_nil]
      dsimp only
      rw [h_rev some (fun _ => rfl) xs.reverse [], List.append_nil, List.reverse_reverse]
  have c13 : ∀ {α β : Type} (ra : α → Option α) (rb : β → Option β),
      (∀ x, ra x = some x) → (∀ y, rb y = some y) →
      ∀ p : α × β, khReifyPair ra rb p = some p := by
    rintro α β ra rb hra hrb ⟨a, b⟩
    dsimp only [khReifyPair]; rw [hra a, hrb b]
  have c8 : ∀ M : KhMatching, khReifyMatching M = some M :=
    fun M => (c12 _ (c13 _ _ h_rNat h_rNat)).2.2.2 M
  have c9 : ∀ sm : KhSmoothData, khReifySmooth sm = some sm := by
    rintro ⟨a, b, c, d, e⟩
    unfold khReifySmooth; dsimp only
    rw [(c12 _ h_rNat).2.2.2 a, c8 b, (c12 _ (c12 _ h_rNat).2.2.2).2.2.2 c,
        (c12 _ (c13 _ _ h_rNat h_rNat)).2.2.2 d, (c12 _ (c13 _ _ h_rNat h_rNat)).2.2.2 e]
  have c10 : ∀ d : KhTangleDeg, khReifyDegShallow d = some d ∧ khReifyDegLazy d = some d := by
    rintro ⟨h, o, df⟩
    refine ⟨?_, ?_⟩
    · unfold khReifyDegShallow; dsimp only
      rw [(c3 h).1, (c12 some (fun _ => rfl)).2.2.2 o, (c12 some (fun _ => rfl)).2.2.2 df]
    · dsimp only [khReifyDegLazy]; rw [(c3 h).1]
  have c11 : ∀ T : KhTangleComplex,
      khReifyComplexShallow T = some T ∧ khReifyComplexLazy T = some T := by
    rintro ⟨fr, dg⟩
    refine ⟨?_, ?_⟩
    · unfold khReifyComplexShallow; dsimp only
      rw [(c12 _ h_rNat).2.2.2 fr, (c12 _ (fun d => (c10 d).1)).2.2.2 dg]
    · unfold khReifyComplexLazy; dsimp only
      rw [(c12 _ h_rNat).2.2.2 fr, (c12 _ (fun d => (c10 d).2)).2.2.2 dg]
  have c14 : ∀ {α β : Type} (rf : α → Option α),
      (∀ x y : α, rf x = some y → y = x) →
      ∀ (f : α → β → α) (init : α) (xs : List β),
        khFoldlOpt rf f init xs = xs.foldl f init := by
    intro α β rf hrf f init xs
    have h_go : ∀ (ys : List β) (acc : α), khFoldlOptGo rf f acc ys = ys.foldl f acc := by
      intro ys
      induction ys with
      | nil => intro acc; rfl
      | cons y ys ih =>
          intro acc
          unfold khFoldlOptGo
          cases hr : rf (f acc y) with
          | none => rfl
          | some acc' =>
              dsimp only
              rw [hrf (f acc y) acc' hr]
              exact ih (f acc y)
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
            exact h_go (x :: xs) init

  
  have h_rv16 : ∀ {α : Type} (v : KhVec16 α), khReifyVec16 v = some v := by
    rintro α ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; rfl
  have c15 : ∀ {α : Type} (d : α) (i : ℕ), khVec16Get (khVec16Const d) i = d := by
    intro α d i
    unfold khVec16Const khVec16Get
    cases Nat.ble 8 i <;>
      [ (cases Nat.ble 4 i <;>
          [ (cases Nat.ble 2 i <;> [cases Nat.beq i 0; cases Nat.beq i 2]);
            (cases Nat.ble 6 i <;> [cases Nat.beq i 4; cases Nat.beq i 6]) ]);
        (cases Nat.ble 12 i <;>
          [ (cases Nat.ble 10 i <;> [cases Nat.beq i 8; cases Nat.beq i 10]);
            (cases Nat.ble 14 i <;> [cases Nat.beq i 12; cases Nat.beq i 14]) ]) ] <;> rfl
  have c17 : ∀ {α : Type} (d : α) (i : ℕ), khVec256Get (khVec256Const d) i = d := by
    intro α d i
    unfold khVec256Const khVec256Get
    rw [h_rv16]; simp only [c15]
  have c19 : ∀ {α : Type} (d : α) (i : ℕ), khVec4096Get (khVec4096Const d) i = d := by
    intro α d i
    unfold khVec4096Const khVec4096Get
    rw [h_rv16]; simp only [c15, c17]
  have h_mod16 : ∀ {α : Type} (g : α → α) (f : α → Option α),
      (∀ a, f a = some (g a)) →
      ∀ (v : KhVec16 α) (k : ℕ),
        let u := (khVec16ModifyOpt (fun a => some (g a)) v k).getD v
        khVec16ModifyOpt f v k = some u ∧
        (k < 16 → ∀ l < 16, khVec16Get u l = if l = k then g (khVec16Get v k) else khVec16Get v l) := by
    intro α g f hf v k
    have hfeq : f = (fun a => some (g a)) := funext hf
    refine ⟨?_, ?_⟩
    · rw [hfeq]
      rcases v with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
      dsimp only [khVec16ModifyOpt]
      cases Nat.ble 8 k <;>
        [ (cases Nat.ble 4 k <;>
            [ (cases Nat.ble 2 k <;> [cases Nat.beq k 0; cases Nat.beq k 2]);
              (cases Nat.ble 6 k <;> [cases Nat.beq k 4; cases Nat.beq k 6]) ]);
          (cases Nat.ble 12 k <;>
            [ (cases Nat.ble 10 k <;> [cases Nat.beq k 8; cases Nat.beq k 10]);
              (cases Nat.ble 14 k <;> [cases Nat.beq k 12; cases Nat.beq k 14]) ]) ] <;> rfl
    · intro hk l hl
      rcases v with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
      interval_cases k <;> interval_cases l <;> rfl
  have c16 : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
      ∀ (v : KhVec16 α) (i : ℕ) (x : α),
        khVec16SetOpt rf v i x = some (khVec16Set rf v i x) ∧
        (i < 16 → ∀ j < 16, khVec16Get (khVec16Set rf v i x) j = if j = i then x else khVec16Get v j) := by
    intro α rf hrf v i x
    have hf : ∀ (_ : α), khForceOpt rf x = some x := fun _ => (c12 rf hrf).1 x
    obtain ⟨h1, h2⟩ := h_mod16 (fun _ => x) (fun _ => khForceOpt rf x) hf v i
    change khVec16SetOpt rf v i x = _ at h1
    have hset : khVec16Set rf v i x = (khVec16ModifyOpt (fun _ => some x) v i).getD v := by
      unfold khVec16Set; rw [h1]; rfl
    rw [hset]
    exact ⟨h1, h2⟩
  have c18 : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
      ∀ (v : KhVec256 α) (i : ℕ) (x : α),
        khVec256SetOpt rf v i x = some (khVec256Set rf v i x) ∧
        (i < 256 → ∀ j < 256, khVec256Get (khVec256Set rf v i x) j = if j = i then x else khVec256Get v j) := by
    intro α rf hrf v i x
    have hf : ∀ sub : KhVec16 α, khVec16SetOpt rf sub (Nat.land i 15) x =
        some (khVec16Set rf sub (Nat.land i 15) x) :=
      fun sub => (c16 rf hrf sub (Nat.land i 15) x).1
    obtain ⟨h1, h2⟩ := h_mod16
      (fun sub => khVec16Set rf sub (Nat.land i 15) x)
      (fun sub => khVec16SetOpt rf sub (Nat.land i 15) x) hf v (Nat.shiftRight i 4)
    change khVec256SetOpt rf v i x = _ at h1
    have hset : khVec256Set rf v i x =
        (khVec16ModifyOpt (fun sub => some (khVec16Set rf sub (Nat.land i 15) x)) v (Nat.shiftRight i 4)).getD v := by
      unfold khVec256Set; rw [h1]; rfl
    refine ⟨by rw [hset]; exact h1, ?_⟩
    intro hi j hj
    unfold khVec256Get
    rw [hset]
    have hi_hi : Nat.shiftRight i 4 = i / 16 := Nat.shiftRight_eq_div_pow i 4
    have hj_hi : Nat.shiftRight j 4 = j / 16 := Nat.shiftRight_eq_div_pow j 4
    have hi_lo : Nat.land i 15 = i % 16 := by
      change i &&& (2 ^ 4 - 1) = i % 16; exact Nat.and_two_pow_sub_one_eq_mod i 4
    have hj_lo : Nat.land j 15 = j % 16 := by
      change j &&& (2 ^ 4 - 1) = j % 16; exact Nat.and_two_pow_sub_one_eq_mod j 4
    rw [h2 (by omega) (Nat.shiftRight j 4) (by omega)]
    by_cases hq : Nat.shiftRight j 4 = Nat.shiftRight i 4
    · rw [if_pos hq, (c16 rf hrf _ (Nat.land i 15) x).2 (by omega) (Nat.land j 15) (by omega),
          hi_lo, hj_lo]
      split_ifs with h1 h2
      · rfl
      · exfalso; rw [hi_hi, hj_hi] at hq; omega
      · exfalso; rw [hi_hi, hj_hi] at hq; omega
      · rw [hq]
    · rw [if_neg hq]
      split_ifs with hji
      · subst hji; exact absurd rfl hq
      · rfl
  have c20 : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
      ∀ (v : KhVec4096 α) (i : ℕ) (x : α),
        khVec4096SetOpt rf v i x = some (khVec4096Set rf v i x) ∧
        (i < 4096 → ∀ j < 4096, khVec4096Get (khVec4096Set rf v i x) j = if j = i then x else khVec4096Get v j) := by
    intro α rf hrf v i x
    have hf : ∀ sub : KhVec256 α, khVec256SetOpt rf sub (Nat.land i 255) x =
        some (khVec256Set rf sub (Nat.land i 255) x) :=
      fun sub => (c18 rf hrf sub (Nat.land i 255) x).1
    obtain ⟨h1, h2⟩ := h_mod16
      (fun sub => khVec256Set rf sub (Nat.land i 255) x)
      (fun sub => khVec256SetOpt rf sub (Nat.land i 255) x) hf v (Nat.shiftRight i 8)
    change khVec4096SetOpt rf v i x = _ at h1
    have hset : khVec4096Set rf v i x =
        (khVec16ModifyOpt (fun sub => some (khVec256Set rf sub (Nat.land i 255) x)) v (Nat.shiftRight i 8)).getD v := by
      unfold khVec4096Set; rw [h1]; rfl
    refine ⟨by rw [hset]; exact h1, ?_⟩
    intro hi j hj
    unfold khVec4096Get
    rw [hset]
    have hi_hi : Nat.shiftRight i 8 = i / 256 := Nat.shiftRight_eq_div_pow i 8
    have hj_hi : Nat.shiftRight j 8 = j / 256 := Nat.shiftRight_eq_div_pow j 8
    have hi_lo : Nat.land i 255 = i % 256 := by
      change i &&& (2 ^ 8 - 1) = i % 256; exact Nat.and_two_pow_sub_one_eq_mod i 8
    have hj_lo : Nat.land j 255 = j % 256 := by
      change j &&& (2 ^ 8 - 1) = j % 256; exact Nat.and_two_pow_sub_one_eq_mod j 8
    rw [h2 (by omega) (Nat.shiftRight j 8) (by omega)]
    by_cases hq : Nat.shiftRight j 8 = Nat.shiftRight i 8
    · rw [if_pos hq, (c18 rf hrf _ (Nat.land i 255) x).2 (by omega) (Nat.land j 255) (by omega),
          hi_lo, hj_lo]
      split_ifs with h1 h2
      · rfl
      · exfalso; rw [hi_hi, hj_hi] at hq; omega
      · exfalso; rw [hi_hi, hj_hi] at hq; omega
      · rw [hq]
    · rw [if_neg hq]
      split_ifs with hji
      · subst hji; exact absurd rfl hq
      · rfl

  
  have c21 : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ), khTrieGetFast t k = khTrieGet t k := by
    intro α t
    induction t with
    | empty => intro k; rfl
    | node v l r ihl ihr =>
        intro k
        unfold khTrieGetFast khTrieGet
        cases Nat.beq k 0
        · change (match Nat.beq (k &&& 1) 0 with | true => _ | false => _) =
            if Nat.beq (k &&& 1) 0 = true then _ else _
          cases Nat.beq (k &&& 1) 0
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihr (k >>> 1)
          · simp only [↓reduceIte]; exact ihl (k >>> 1)
        · rfl
  have c22 : ∀ {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ),
      khTrieGet2Fast t k1 k2 = khTrieGet2 t k1 k2 := by
    intro α t k1 k2
    unfold khTrieGet2Fast khTrieGet2
    rw [c21 t k1]
    cases khTrieGet t k1 with
    | none => rfl
    | some t2 => exact c21 t2 k2
  have c23 : ∀ {α : Type} (t : KhNatTrie α), IsCanonicalTrie t → khTrieIsNil t = khTrieIsEmpty t := by
    intro α t hcan
    rw [Bool.eq_iff_iff, hTF_isEmpty_iff t hcan]
    cases t <;> simp [khTrieIsNil]
  have h_forceMk : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α),
      khForceMkNode v l r = some (khTrieMkNode v l r) := by
    intro α v l r
    cases l <;> cases r <;> cases v <;> rfl
  have h_setAux_fuel : ∀ (m₁ m₂ : ℕ) {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α),
      k < 2 ^ m₁ → k < 2 ^ m₂ → khTrieSetAux (m₁ + 1) t k val = khTrieSetAux (m₂ + 1) t k val := by
    intro m₁
    induction m₁ with
    | zero =>
        intro m₂ α t k val hk1 _
        have hk0 : k = 0 := by simp at hk1; omega
        subst hk0
        cases t <;> cases val <;> rfl
    | succ m₁ ih =>
        intro m₂ α t k val hk1 hk2
        by_cases hk0 : k = 0
        · subst hk0; cases t <;> cases val <;> rfl
        · cases m₂ with
          | zero => simp at hk2; omega
          | succ m₂ =>
              obtain ⟨kp, rfl⟩ : ∃ kp, k = kp + 1 := ⟨k - 1, by omega⟩
              have hshr : (kp + 1) >>> 1 = (kp + 1) / 2 := Nat.shiftRight_eq_div_pow _ 1
              have hlt1 : (kp + 1) >>> 1 < 2 ^ m₁ := by rw [Nat.pow_succ] at hk1; omega
              have hlt2 : (kp + 1) >>> 1 < 2 ^ m₂ := by rw [Nat.pow_succ] at hk2; omega
              cases t with
              | empty =>
                  cases val with
                  | none => rfl
                  | some v =>
                      simp only [khTrieSetAux]
                      rw [ih m₂ .empty ((kp + 1) >>> 1) (some v) hlt1 hlt2]
              | node v l r =>
                  simp only [khTrieSetAux]
                  rw [ih m₂ l ((kp + 1) >>> 1) val hlt1 hlt2,
                      ih m₂ r ((kp + 1) >>> 1) val hlt1 hlt2]
  have h_strictAux : ∀ (m : ℕ) {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
      ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α),
        k < 2 ^ m → khStrictSetAux rf (m + 1) t k val = some (khTrieSetAux (m + 1) t k val) := by
    intro m
    induction m with
    | zero =>
        intro α rf hrf t k val hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        cases t with
        | empty =>
            cases val with
            | none => rfl
            | some v => simp [khStrictSetAux, khTrieSetAux, hrf v]
        | node v l r =>
            cases val with
            | none => simp [khStrictSetAux, khTrieSetAux, h_forceMk]
            | some x => simp [khStrictSetAux, khTrieSetAux, hrf x, h_forceMk]
    | succ m ih =>
        intro α rf hrf t k val hk
        by_cases hk0 : k = 0
        · subst hk0
          cases t with
          | empty =>
              cases val with
              | none => rfl
              | some v => simp [khStrictSetAux, khTrieSetAux, hrf v]
          | node v l r =>
              cases val with
              | none => simp [khStrictSetAux, khTrieSetAux, h_forceMk]
              | some x => simp [khStrictSetAux, khTrieSetAux, hrf x, h_forceMk]
        · obtain ⟨kp, rfl⟩ : ∃ kp, k = kp + 1 := ⟨k - 1, by omega⟩
          have hshr : (kp + 1) >>> 1 = (kp + 1) / 2 := Nat.shiftRight_eq_div_pow _ 1
          have hlt : (kp + 1) >>> 1 < 2 ^ m := by rw [Nat.pow_succ] at hk; omega
          have hbz : Nat.beq (kp + 1) 0 = false := rfl
          cases t with
          | empty =>
              cases val with
              | none => rfl
              | some v =>
                  dsimp only [khStrictSetAux, khTrieSetAux]
                  rw [hbz]
                  dsimp only
                  change (match Nat.beq ((kp + 1) &&& 1) 0 with
                    | true =>
                        match khStrictSetAux rf (m + 1) .empty ((kp + 1) >>> 1) (some v) with
                        | some l' => khForceMkNode none l' .empty
                        | none => none
                    | false =>
                        match khStrictSetAux rf (m + 1) .empty ((kp + 1) >>> 1) (some v) with
                        | some r' => khForceMkNode none .empty r'
                        | none => none) =
                    some (if Nat.beq ((kp + 1) &&& 1) 0 = true then
                      khTrieMkNode none (khTrieSetAux (m + 1) .empty ((kp + 1) >>> 1) (some v)) .empty
                    else
                      khTrieMkNode none .empty (khTrieSetAux (m + 1) .empty ((kp + 1) >>> 1) (some v)))
                  rw [ih rf hrf .empty ((kp + 1) >>> 1) (some v) hlt]
                  cases Nat.beq ((kp + 1) &&& 1) 0 <;> simp [h_forceMk]
          | node v l r =>
              dsimp only [khStrictSetAux, khTrieSetAux]
              rw [hbz]
              dsimp only
              change (match Nat.beq ((kp + 1) &&& 1) 0 with
                | true =>
                    match khStrictSetAux rf (m + 1) l ((kp + 1) >>> 1) val with
                    | some l' => khForceMkNode v l' r
                    | none => none
                | false =>
                    match khStrictSetAux rf (m + 1) r ((kp + 1) >>> 1) val with
                    | some r' => khForceMkNode v l r'
                    | none => none) =
                some (if Nat.beq ((kp + 1) &&& 1) 0 = true then
                  khTrieMkNode v (khTrieSetAux (m + 1) l ((kp + 1) >>> 1) val) r
                else
                  khTrieMkNode v l (khTrieSetAux (m + 1) r ((kp + 1) >>> 1) val))
              rw [ih rf hrf l ((kp + 1) >>> 1) val hlt, ih rf hrf r ((kp + 1) >>> 1) val hlt]
              cases Nat.beq ((kp + 1) &&& 1) 0 <;> simp [h_forceMk]
  have h_strictOpt : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
      ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α),
        khStrictSetOpt rf t k val = none ∨ khStrictSetOpt rf t k val = some (khTrieSet t k val) := by
    intro α rf hrf t k val
    unfold khStrictSetOpt
    cases hble : Nat.ble k 1073741823
    · exact Or.inl rfl
    · right
      have hk30 : k < 2 ^ 30 := by
        have := Nat.ble_eq.mp hble; norm_num at this ⊢; omega
      change khStrictSetAux rf (30 + 1) t k val = some (khTrieSetAux (k + 1) t k val)
      rw [h_strictAux 30 rf hrf t k val hk30, h_setAux_fuel 30 k t k val hk30 (h_lt_two_pow_self k)]
  have c24 : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
      ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α),
        khStrictSetForceOpt rf t k val = some (khTrieSet t k val) ∧
        khStrictSet rf t k val = khTrieSet t k val := by
    intro α rf hrf t k val
    rcases h_strictOpt rf hrf t k val with hnone | hsome
    · unfold khStrictSetForceOpt khStrictSet
      rw [hnone]; exact ⟨c5 _, rfl⟩
    · unfold khStrictSetForceOpt khStrictSet
      rw [hsome]; exact ⟨rfl, rfl⟩
  have c25 : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
      ∀ (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α),
        IsCanonicalTrie2 t →
        khStrictSet2ForceOpt rf t k1 k2 val = some (khTrieSet2 t k1 k2 val) := by
    intro α rf hrf t k1 k2 val hcan2
    unfold khStrictSet2ForceOpt khStrictSet2Opt
    dsimp only
    rw [c21 t k1]
    set sub := (khTrieGet t k1).getD .empty
    have hcan_sub : IsCanonicalTrie sub := by
      dsimp only [sub]
      cases hg : khTrieGet t k1 with
      | none => exact hTF_can_empty
      | some t2 => exact (hcan2.2 k1 t2 hg).1
    rcases h_strictOpt rf hrf sub k2 val with hnone2 | hsome2
    · rw [hnone2]; exact c5 _
    · rw [hsome2]
      dsimp only
      set t2 := khTrieSet sub k2 val
      have hcan_t2 : IsCanonicalTrie t2 := hTF_can_set sub k2 val hcan_sub
      rw [c23 t2 hcan_t2]
      cases hb_emp : khTrieIsEmpty t2
      · dsimp only
        have h_set2 : khTrieSet2 t k1 k2 val = khTrieSet t k1 (some t2) := by
          unfold khTrieSet2
          change khTrieSet t k1 (if khTrieIsEmpty t2 = true then none else some t2) = _
          rw [hb_emp, if_neg Bool.false_ne_true]
        rcases h_strictOpt khReifyTrie (fun a => c5 a) t k1 (some t2) with hnone1 | hsome1
        · rw [hnone1]; exact c5 _
        · rw [hsome1, h_set2]
      · dsimp only
        have h_set2 : khTrieSet2 t k1 k2 val = khTrieSet t k1 none := by
          unfold khTrieSet2
          change khTrieSet t k1 (if khTrieIsEmpty t2 = true then none else some t2) = _
          rw [hb_emp, if_pos rfl]
        rcases h_strictOpt khReifyTrie (fun a => c5 a) t k1 none with hnone1 | hsome1
        · rw [hnone1]; exact c5 _
        · rw [hsome1, h_set2]
  have h_get_even : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α) (m : ℕ),
      1 ≤ m → khTrieGet (.node v l r) (2 * m) = khTrieGet l m := by
    intro α v l r m hm
    conv_lhs => unfold khTrieGet
    have h0 : Nat.beq (2 * m) 0 = false := by
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega
    have hp : Nat.beq ((2 * m) &&& 1) 0 = true := by
      rw [Nat.and_one_is_mod, Nat.beq_eq]; omega
    have hs : (2 * m) >>> 1 = m := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [h0, hp, hs]; simp
  have h_get_odd : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α) (m : ℕ),
      khTrieGet (.node v l r) (1 + 2 * m) = khTrieGet r m := by
    intro α v l r m
    conv_lhs => unfold khTrieGet
    have h0 : Nat.beq (1 + 2 * m) 0 = false := by
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega
    have hp : Nat.beq ((1 + 2 * m) &&& 1) 0 = false := by
      rw [Nat.and_one_is_mod, Bool.eq_false_iff, Ne, Nat.beq_eq]; omega
    have hs : (1 + 2 * m) >>> 1 = m := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [h0, hp, hs]; simp
  have h_left_zero : ∀ {α : Type} (l : KhNatTrie α),
      (∀ vl ll rl, l = .node vl ll rl → vl = none) → khTrieGet l 0 = none := by
    intro α l hL
    cases l with
    | empty => rfl
    | node vl ll rl => simp [khTrieGet, hL vl ll rl rfl]
  have h_can_empty : ∀ {α : Type} (t : KhNatTrie α),
      IsCanonicalTrie t → (∀ k, khTrieGet t k = none) → t = .empty := by
    intro α t
    induction t with
    | empty => intro _ _; rfl
    | node v l r ihl ihr =>
        rintro ⟨hne, hL, hcl, hcr⟩ hget
        have hv : v = none := hget 0
        have hl : l = .empty := ihl hcl (fun m => by
          by_cases hm : m = 0
          · subst hm; exact h_left_zero l hL
          · rw [← h_get_even v l r m (by omega)]; exact hget (2 * m))
        have hr : r = .empty := ihr hcr (fun m => by
          rw [← h_get_odd v l r m]; exact hget (1 + 2 * m))
        exact absurd ⟨hv, hl, hr⟩ hne
  have c26 : ∀ {α : Type} (t₁ t₂ : KhNatTrie α),
      IsCanonicalTrie t₁ → IsCanonicalTrie t₂ →
      (∀ k, khTrieGet t₁ k = khTrieGet t₂ k) → t₁ = t₂ := by
    intro α t₁
    induction t₁ with
    | empty =>
        intro t₂ _ h₂ hget
        exact (h_can_empty t₂ h₂ (fun k => (hget k).symm)).symm
    | node v₁ l₁ r₁ ihl ihr =>
        intro t₂ h₁ h₂ hget
        cases t₂ with
        | empty => exact h_can_empty _ h₁ hget
        | node v₂ l₂ r₂ =>
            rcases h₁ with ⟨_, hL₁, hcl₁, hcr₁⟩
            rcases h₂ with ⟨_, hL₂, hcl₂, hcr₂⟩
            have hv : v₁ = v₂ := hget 0
            have hl : l₁ = l₂ := ihl l₂ hcl₁ hcl₂ (fun m => by
              by_cases hm : m = 0
              · subst hm; rw [h_left_zero l₁ hL₁, h_left_zero l₂ hL₂]
              · rw [← h_get_even v₁ l₁ r₁ m (by omega), ← h_get_even v₂ l₂ r₂ m (by omega)]
                exact hget (2 * m))
            have hr : r₁ = r₂ := ihr r₂ hcr₁ hcr₂ (fun m => by
              rw [← h_get_odd v₁ l₁ r₁ m, ← h_get_odd v₂ l₂ r₂ m]
              exact hget (1 + 2 * m))
            rw [hv, hl, hr]
  have h_toListAux_shift : ∀ {α : Type} (w : KhNatTrie α) (base mult : ℕ) (acc : List (ℕ × α)),
      khTrieToListAux w base mult acc =
        (khTrieToList w).map (fun p => (base + mult * p.1, p.2)) ++ acc := by
    intro α w
    induction w with
    | empty => intro base mult acc; rfl
    | node v l r ihl ihr =>
        intro base mult acc
        unfold khTrieToList
        simp only [khTrieToListAux]
        rw [ihr (base + mult) (mult <<< 1) acc, ihl base (mult <<< 1) _,
            ihr 1 (1 <<< 1) [], ihl 0 (1 <<< 1) _]
        have hsh : ∀ x : ℕ, (x <<< 1) = 2 * x := fun x => by rw [Nat.shiftLeft_eq]; ring
        simp only [hsh, List.append_nil]
        cases v <;> simp [List.map_append, List.map_map, List.append_assoc, Function.comp_def]
        · congr 1
          · congr 1; funext ⟨k, y⟩; simp; ring
          · congr 2; funext ⟨k, y⟩; simp; ring
        · congr 1
          · congr 1; funext ⟨k, y⟩; simp; ring
          · congr 2; funext ⟨k, y⟩; simp; ring
  let rootKey : ∀ {γ : Type}, Option γ → List ℕ :=
    fun o => match o with | some _ => [0] | none => []
  have h_rk_flt : ∀ {α β : Type} (vt : Option α) (vu : Option β),
      (vt.isSome = true → vu.isSome = true) →
      rootKey vt = List.filter (fun _ => vt.isSome) (rootKey vu) := by
    intro α β vt vu h0
    cases vt with
    | none => cases vu <;> simp [rootKey]
    | some x =>
        cases vu with
        | none => simp at h0
        | some y => simp [rootKey]
  have h_keys_node : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α),
      (khTrieToList (.node v l r)).map Prod.fst =
        rootKey v ++
          (((khTrieToList l).map Prod.fst).map (2 * ·)) ++
          (((khTrieToList r).map Prod.fst).map (fun m => 1 + 2 * m)) := by
    intro α v l r
    conv_lhs => unfold khTrieToList
    simp only [khTrieToListAux]
    rw [h_toListAux_shift r 1 (1 <<< 1) [], h_toListAux_shift l 0 (1 <<< 1) _]
    have hsh : (1 <<< 1) = 2 := by decide
    rw [hsh]
    cases v <;> simp [rootKey, List.map_append, List.map_map, List.append_assoc, Function.comp_def]
  have c27 : ∀ {α β : Type} (t : KhNatTrie α) (u : KhNatTrie β),
      IsCanonicalTrie t → IsCanonicalTrie u →
      (∀ k, (khTrieGet t k).isSome = true → (khTrieGet u k).isSome = true) →
      (khTrieToList t).map Prod.fst =
        ((khTrieToList u).map Prod.fst).filter (fun k => (khTrieGet t k).isSome) := by
    intro α β t u
    induction u generalizing t with
    | empty =>
        intro ht _ hsub
        have ht_emp : t = .empty := h_can_empty t ht (fun k => by
          cases hg : khTrieGet t k with
          | none => rfl
          | some x =>
              have := hsub k (by simp [hg])
              simp [khTrieGet] at this)
        subst ht_emp; rfl
    | node vu lu ru ihlu ihru =>
        intro ht hu hsub
        rcases hu with ⟨-, hLu, hclu, hcru⟩
        cases t with
        | empty =>
            simp only [khTrieToList, khTrieToListAux, List.map_nil]
            symm
            rw [List.filter_eq_nil_iff]
            intro k _; simp [khTrieGet]
        | node vt lt rt =>
            rcases ht with ⟨-, hLt, hclt, hcrt⟩
            rw [h_keys_node vt lt rt, h_keys_node vu lu ru]
            simp only [List.filter_append]
            have h_root : rootKey vt =
                List.filter (fun k => (khTrieGet (.node vt lt rt) k).isSome) (rootKey vu) := by
              have h0 : vt.isSome = true → vu.isSome = true := by
                simpa [khTrieGet] using hsub 0
              have hflt : ∀ L : List ℕ, (∀ x ∈ L, x = 0) →
                  List.filter (fun k => (khTrieGet (.node vt lt rt) k).isSome) L =
                    List.filter (fun _ => vt.isSome) L := by
                intro L hL
                apply List.filter_congr
                intro x hx
                rw [hL x hx]; rfl
              rw [hflt (rootKey vu) (by cases vu <;> simp [rootKey])]
              exact h_rk_flt vt vu h0
            have hsub_l : ∀ m, (khTrieGet lt m).isSome = true → (khTrieGet lu m).isSome = true := by
              intro m hm
              by_cases hm0 : m = 0
              · subst hm0; rw [h_left_zero lt hLt] at hm; simp at hm
              · rw [← h_get_even vt lt rt m (by omega)] at hm
                rw [← h_get_even vu lu ru m (by omega)]
                exact hsub (2 * m) hm
            have hsub_r : ∀ m, (khTrieGet rt m).isSome = true → (khTrieGet ru m).isSome = true := by
              intro m hm
              rw [← h_get_odd vt lt rt m] at hm
              rw [← h_get_odd vu lu ru m]
              exact hsub (1 + 2 * m) hm
            have h_left : List.map (2 * ·) ((khTrieToList lt).map Prod.fst) =
                List.filter (fun k => (khTrieGet (.node vt lt rt) k).isSome)
                  (List.map (2 * ·) ((khTrieToList lu).map Prod.fst)) := by
              rw [List.filter_map, ihlu lt hclt hclu hsub_l]
              congr 1
              apply List.filter_congr
              intro m hm
              rw [List.mem_map] at hm
              obtain ⟨⟨m', y⟩, hmem, rfl⟩ := hm
              have hget_lu : khTrieGet lu m' = some y := ((hTF_toList lu hclu).2 m' y).mp hmem
              have hm_pos : 1 ≤ m' := by
                by_contra h0
                have hm0 : m' = 0 := by omega
                subst hm0
                rw [h_left_zero lu hLu] at hget_lu
                cases hget_lu
              simp [Function.comp_def, h_get_even vt lt rt m' hm_pos]
            have h_right : List.map (fun m => 1 + 2 * m) ((khTrieToList rt).map Prod.fst) =
                List.filter (fun k => (khTrieGet (.node vt lt rt) k).isSome)
                  (List.map (fun m => 1 + 2 * m) ((khTrieToList ru).map Prod.fst)) := by
              rw [List.filter_map, ihru rt hcrt hcru hsub_r]
              congr 1
              apply List.filter_congr
              intro m _
              simp [Function.comp_def, h_get_odd vt lt rt m]
            rw [h_root, h_left, h_right]
  have c28 : ∀ (pos : Bool) (n d : ℕ), 1 ≤ n → 1 ≤ d →
      IsReducedPosFrac (khFracNormSigned pos n d) := by
    intro pos n d hn hd
    unfold khFracNormSigned IsReducedPosFrac
    have hnz : (Nat.beq n 0 || Nat.beq d 0) = false := by
      rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff, Ne, Ne, Nat.beq_eq, Nat.beq_eq]
      exact ⟨by omega, by omega⟩
    rw [hnz, if_neg Bool.false_ne_true]
    by_cases hd1 : Nat.beq d 1 = true
    · rw [if_pos hd1]
      dsimp only
      exact ⟨hn, by decide, Nat.gcd_one_right n⟩
    · rw [if_neg hd1]
      dsimp only
      by_cases hg1 : Nat.beq (Nat.gcd n d) 1 = true
      · rw [if_pos hg1]
        dsimp only
        exact ⟨hn, hd, Nat.beq_eq.mp hg1⟩
      · rw [if_neg hg1]
        dsimp only
        have hg_pos : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left d (by omega)
        have hdvd_n : Nat.gcd n d ∣ n := Nat.gcd_dvd_left n d
        have hdvd_d : Nat.gcd n d ∣ d := Nat.gcd_dvd_right n d
        refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_n) hg_pos,
                Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_d) hg_pos, ?_⟩
        rw [Nat.gcd_div hdvd_n hdvd_d, Nat.div_self hg_pos]
  have c29 : ∀ a b : KhFrac, IsReducedPosFrac a → IsReducedPosFrac b →
      khFracToRat a = khFracToRat b → a = b := by
    rintro ⟨pa, na, da⟩ ⟨pb, nb, db⟩ ⟨hna, hda, hga⟩ ⟨hnb, hdb, hgb⟩ hrat
    dsimp only at hna hda hga hnb hdb hgb
    have hqa_pos : (0 : ℚ) < (na : ℚ) / (da : ℚ) :=
      div_pos (by exact_mod_cast (by omega : 0 < na)) (by exact_mod_cast (by omega : 0 < da))
    have hqb_pos : (0 : ℚ) < (nb : ℚ) / (db : ℚ) :=
      div_pos (by exact_mod_cast (by omega : 0 < nb)) (by exact_mod_cast (by omega : 0 < db))
    have hsign : pa = pb ∧ (na : ℚ) / (da : ℚ) = (nb : ℚ) / (db : ℚ) := by
      unfold khFracToRat at hrat
      cases pa <;> cases pb <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrat
      · exact ⟨rfl, neg_inj.mp hrat⟩
      · linarith
      · linarith
      · exact ⟨rfl, hrat⟩
    rcases hsign with ⟨rfl, hdiv⟩
    have hda_ne : (da : ℚ) ≠ 0 := by exact_mod_cast (by omega : da ≠ 0)
    have hdb_ne : (db : ℚ) ≠ 0 := by exact_mod_cast (by omega : db ≠ 0)
    rw [div_eq_div_iff hda_ne hdb_ne] at hdiv
    have hmul : na * db = nb * da := by exact_mod_cast hdiv
    have hca : Nat.Coprime na da := hga
    have hcb : Nat.Coprime nb db := hgb
    have hdvd1 : na ∣ nb := hca.dvd_of_dvd_mul_right ⟨db, by linarith⟩
    have hdvd2 : nb ∣ na := hcb.dvd_of_dvd_mul_right ⟨da, by linarith⟩
    have hneq : na = nb := Nat.dvd_antisymm hdvd1 hdvd2
    subst hneq
    have hdeq : da = db := by nlinarith
    subst hdeq; rfl

  
  have c30 : ∀ mask i j : ℕ,
      (khBitSet mask i).testBit j = (if j = i then true else mask.testBit j) ∧
      (khBitClear mask i).testBit j = (if j = i then false else mask.testBit j) := by
    intro mask i j
    refine ⟨?_, ?_⟩
    · unfold khBitSet
      change (mask ||| (1 <<< i)).testBit j = _
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : ¬ (i = j) := fun h => hji h.symm
        simp [hji, hij]
    · unfold khBitClear
      have h_bit_eq : Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 = mask.testBit i := by
        change Nat.beq ((mask >>> i) &&& 1) 1 = mask.testBit i
        rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
        have hlt2 : (mask / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
        interval_cases (mask / 2 ^ i) % 2 <;> rfl
      rw [h_bit_eq]
      cases hbi : mask.testBit i
      · dsimp only
        split_ifs with hji
        · subst hji; exact hbi
        · rfl
      · dsimp only
        rw [Nat.testBit_eq_decide_div_mod_eq] at hbi
        have hmod1 : (mask / 2 ^ i) % 2 = 1 := of_decide_eq_true hbi
        let lo := mask % 2 ^ i
        let hi := (mask / 2 ^ i) / 2
        have hlo : lo < 2 ^ i := Nat.mod_lt mask (h_two_pow_pos i)
        have hmask_eq : mask = lo + (2 * 2 ^ i) * hi + 2 ^ i := by
          have h1 := Nat.div_add_mod mask (2 ^ i)
          have h2 := Nat.div_add_mod (mask / 2 ^ i) 2
          dsimp only [lo, hi]
          nlinarith
        have hsub_eq : Nat.sub mask (Nat.shiftLeft 1 i) = lo + (2 * 2 ^ i) * hi := by
          change mask - (1 <<< i) = _
          rw [Nat.one_shiftLeft]
          omega
        rw [hsub_eq]
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (lo + (2 * 2 ^ j) * hi) / 2 ^ j = lo / 2 ^ j + 2 * hi := by
            rw [show (2 * 2 ^ j) * hi = 2 ^ j * (2 * hi) by ring]
            exact Nat.add_mul_div_left lo (2 * hi) (h_two_pow_pos j)
          rw [hdiv, Nat.div_eq_of_lt hlo]
          simp
        · rw [if_neg hji]
          by_cases hlt : j < i
          · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hpow : 2 ^ i = 2 ^ j * (2 * 2 ^ (i - 1 - j)) := by
              conv_lhs => rw [show i = j + (1 + (i - 1 - j)) by omega]
              rw [Nat.pow_add, Nat.pow_add]
            let K := 2 ^ (i - 1 - j)
            have hd1 : (lo + (2 * 2 ^ i) * hi) / 2 ^ j = lo / 2 ^ j + 4 * K * hi := by
              rw [show (2 * 2 ^ i) * hi = 2 ^ j * (4 * K * hi) by dsimp only [K]; rw [hpow]; ring]
              exact Nat.add_mul_div_left lo (4 * K * hi) (h_two_pow_pos j)
            have hd2 : mask / 2 ^ j = lo / 2 ^ j + (4 * K * hi + 2 * K) := by
              rw [show mask = lo + 2 ^ j * (4 * K * hi + 2 * K) by
                dsimp only [K]; rw [hmask_eq, hpow]; ring]
              exact Nat.add_mul_div_left lo (4 * K * hi + 2 * K) (h_two_pow_pos j)
            rw [hd1, hd2]
            have hmod_eq : (lo / 2 ^ j + 4 * K * hi) % 2 =
                (lo / 2 ^ j + (4 * K * hi + 2 * K)) % 2 := by
              rw [show lo / 2 ^ j + 4 * K * hi = lo / 2 ^ j + 2 * (2 * K * hi) by ring,
                  show lo / 2 ^ j + (4 * K * hi + 2 * K) = lo / 2 ^ j + 2 * (2 * K * hi + K) by ring,
                  Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
            rw [hmod_eq]
          · have hij : i < j := by omega
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            let D := 2 ^ (j - 1 - i)
            have hD_pos : 0 < D := h_two_pow_pos (j - 1 - i)
            have hpow : 2 ^ j = (2 * 2 ^ i) * D := by
              dsimp only [D]
              conv_lhs => rw [show j = (i + 1) + (j - 1 - i) by omega]
              rw [Nat.pow_add, Nat.pow_succ]; ring
            let r := hi % D
            let q := hi / D
            have hr_lt : r < D := Nat.mod_lt hi hD_pos
            have hhi_eq : hi = r + D * q := by
              have := Nat.div_add_mod hi D; dsimp only [r, q]; linarith
            have hlt_a : lo + (2 * 2 ^ i) * r < 2 ^ j := by rw [hpow]; nlinarith
            have hlt_b : lo + 2 ^ i + (2 * 2 ^ i) * r < 2 ^ j := by rw [hpow]; nlinarith
            have hd1 : (lo + (2 * 2 ^ i) * hi) / 2 ^ j = q := by
              rw [show lo + (2 * 2 ^ i) * hi = (lo + (2 * 2 ^ i) * r) + 2 ^ j * q by
                rw [hhi_eq, hpow]; ring]
              rw [Nat.add_mul_div_left _ q (h_two_pow_pos j), Nat.div_eq_of_lt hlt_a, zero_add]
            have hd2 : mask / 2 ^ j = q := by
              rw [show mask = (lo + 2 ^ i + (2 * 2 ^ i) * r) + 2 ^ j * q by
                rw [hmask_eq, hhi_eq, hpow]; ring]
              rw [Nat.add_mul_div_left _ q (h_two_pow_pos j), Nat.div_eq_of_lt hlt_b, zero_add]
            rw [hd1, hd2]
  have h_low_zero : ∀ (n sh : ℕ),
      Nat.beq (Nat.shiftLeft (Nat.shiftRight n sh) sh) n = true ↔ ∀ j < sh, n.testBit j = false := by
    intro n sh
    rw [Nat.beq_eq]
    constructor
    · intro h j hj
      rw [← h]
      change ((n >>> sh) <<< sh).testBit j = false
      rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
    · intro h
      apply Nat.eq_of_testBit_eq
      intro j
      change ((n >>> sh) <<< sh).testBit j = n.testBit j
      rw [Nat.testBit_shiftLeft]
      by_cases hj : sh ≤ j
      · rw [decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight, show sh + (j - sh) = j by omega]
      · rw [decide_eq_false hj, Bool.false_and, h j (by omega)]
  have h_ctz_gen : ∀ (k n base : ℕ), (∃ m < 2 ^ k, n.testBit m = true) →
      ∃ i < 2 ^ k, khCtzBin k n base = base + i ∧ n.testBit i = true ∧
        ∀ j < i, n.testBit j = false := by
    intro k
    induction k with
    | zero =>
        rintro n base ⟨m, hm, hbit⟩
        have hm0 : m = 0 := by simp at hm; omega
        subst hm0
        exact ⟨0, by decide, by simp [khCtzBin], hbit, fun j hj => by omega⟩
    | succ k ih =>
        rintro n base ⟨m, hm, hbit⟩
        dsimp only [khCtzBin]
        have hsh : Nat.shiftLeft 1 k = 2 ^ k := Nat.one_shiftLeft k
        cases hb : Nat.beq (Nat.shiftLeft (Nat.shiftRight n (Nat.shiftLeft 1 k)) (Nat.shiftLeft 1 k)) n
        · dsimp only
          have hnot : ¬ (∀ j < 2 ^ k, n.testBit j = false) := by
            intro hall
            have hbt := (h_low_zero n (2 ^ k)).mpr hall
            rw [← hsh, hb] at hbt; cases hbt
          push_neg at hnot
          obtain ⟨m', hm', hne⟩ := hnot
          have hbm' : n.testBit m' = true := by
            cases h : n.testBit m'
            · exact absurd h hne
            · rfl
          obtain ⟨i, hi, heq, hti, hji⟩ := ih n base ⟨m', hm', hbm'⟩
          exact ⟨i, by rw [Nat.pow_succ]; omega, heq, hti, hji⟩
        · dsimp only
          have hb' : Nat.beq (Nat.shiftLeft (Nat.shiftRight n (2 ^ k)) (2 ^ k)) n = true := by
            rwa [← hsh]
          have hall := (h_low_zero n (2 ^ k)).mp hb'
          have hm_ge : 2 ^ k ≤ m := by
            by_contra hlt
            rw [hall m (by omega)] at hbit; cases hbit
          have hm_sub : m - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
          have hhi_bit : (Nat.shiftRight n (Nat.shiftLeft 1 k)).testBit (m - 2 ^ k) = true := by
            rw [hsh]
            change (n >>> 2 ^ k).testBit (m - 2 ^ k) = true
            rw [Nat.testBit_shiftRight, show 2 ^ k + (m - 2 ^ k) = m by omega]
            exact hbit
          obtain ⟨i₀, hi₀, heq₀, hti₀, hji₀⟩ :=
            ih (Nat.shiftRight n (Nat.shiftLeft 1 k)) (Nat.add base (Nat.shiftLeft 1 k))
              ⟨m - 2 ^ k, hm_sub, hhi_bit⟩
          refine ⟨2 ^ k + i₀, by rw [Nat.pow_succ]; omega, ?_, ?_, ?_⟩
          · rw [heq₀, hsh]; change base + 2 ^ k + i₀ = base + (2 ^ k + i₀); omega
          · rw [hsh] at hti₀
            change (n >>> 2 ^ k).testBit i₀ = true at hti₀
            rw [Nat.testBit_shiftRight] at hti₀; exact hti₀
          · intro j hj
            by_cases hj_lo : j < 2 ^ k
            · exact hall j hj_lo
            · have hsub := hji₀ (j - 2 ^ k) (by omega)
              rw [hsh] at hsub
              change (n >>> 2 ^ k).testBit (j - 2 ^ k) = false at hsub
              rw [Nat.testBit_shiftRight, show 2 ^ k + (j - 2 ^ k) = j by omega] at hsub
              exact hsub
  have c31 : ∀ (k mask : ℕ), (∃ m < 2 ^ k, mask.testBit m = true) →
      let i := khCtzBin k mask 0
      i < 2 ^ k ∧ mask.testBit i = true ∧ (∀ j < i, mask.testBit j = false) := by
    intro k mask hex
    obtain ⟨i, hi, heq, hti, hji⟩ := h_ctz_gen k mask 0 hex
    dsimp only
    rw [heq, zero_add]
    exact ⟨hi, hti, hji⟩

  
  have h_or_shift_add : ∀ (k a b : ℕ), a < 2 ^ k →
      Nat.lor a (Nat.shiftLeft b k) = a + Nat.shiftLeft b k := by
    intro k
    induction k with
    | zero =>
        intro a b ha
        have ha0 : a = 0 := by simp at ha; omega
        subst ha0
        change 0 ||| (b <<< 0) = 0 + (b <<< 0)
        simp
    | succ k ih =>
        intro a b ha
        let y := Nat.shiftLeft b (k + 1)
        have hy2 : y = 2 * Nat.shiftLeft b k := by
          dsimp only [y]
          change b <<< (k + 1) = 2 * (b <<< k)
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ]; ring
        have hdiv : (Nat.lor a y) / 2 = Nat.lor (a / 2) (Nat.shiftLeft b k) := by
          apply Nat.eq_of_testBit_eq
          intro j
          have hshr2 : ∀ n : ℕ, n / 2 = n >>> 1 := fun n => by
            rw [Nat.shiftRight_eq_div_pow, pow_one]
          have hy_shr : y >>> 1 = b <<< k := by
            rw [← hshr2 y]; change y / 2 = Nat.shiftLeft b k; omega
          rw [hshr2, hshr2 a]
          change (((a ||| y) >>> 1)).testBit j = ((a >>> 1) ||| (b <<< k)).testBit j
          rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or,
              Nat.testBit_shiftRight, ← hy_shr, Nat.testBit_shiftRight]
        have ha_div : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
        rw [ih (a / 2) b ha_div] at hdiv
        have hbit0 : (Nat.lor a y).testBit 0 = a.testBit 0 := by
          dsimp only [y]
          change (a ||| (b <<< (k + 1))).testBit 0 = a.testBit 0
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, decide_eq_false (by omega),
              Bool.false_and, Bool.or_false]
        have hmod : (Nat.lor a y) % 2 = a % 2 := by
          rw [Nat.testBit_zero, Nat.testBit_zero] at hbit0
          have h1 : (Nat.lor a y) % 2 < 2 := Nat.mod_lt _ (by decide)
          have h2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
          cases hm1 : (Nat.lor a y) % 2 with
          | zero =>
              cases hm2 : a % 2 with
              | zero => rfl
              | succ m2 =>
                  have hm2_1 : a % 2 = 1 := by omega
                  rw [hm1, hm2_1] at hbit0; cases hbit0
          | succ m1 =>
              have hm1_1 : (Nat.lor a y) % 2 = 1 := by omega
              cases hm2 : a % 2 with
              | zero => rw [hm1_1, hm2] at hbit0; cases hbit0
              | succ m2 => omega
        have hd1 := Nat.div_add_mod (Nat.lor a y) 2
        have hd2 := Nat.div_add_mod a 2
        change Nat.lor a y = a + y
        omega

  have h_wu_ex : ∃ wordU16Aux : ℕ → (ℕ → ℕ) → ℕ,
      (∀ u, wordU16Aux 0 u = 0) ∧
      (∀ n u, wordU16Aux (n + 1) u = wordU16Aux n u + (u n <<< (16 * n))) ∧
      (∀ u, wordU16Aux 64 u = khWord64OfU16 u) := by
    refine ⟨fun n u => (List.range n).foldl (fun acc m => acc + (u m <<< (16 * m))) 0,
      fun _ => rfl, ?_, fun _ => rfl⟩
    intro n u
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨wordU16Aux, h_wu0, h_wus, h_wu64⟩ := h_wu_ex

  have h_wu_ext : ∀ (n : ℕ) (u₁ u₂ : ℕ → ℕ),
      (∀ m < n, u₁ m = u₂ m) → wordU16Aux n u₁ = wordU16Aux n u₂ := by
    intro n
    induction n with
    | zero => intro u₁ u₂ _; rw [h_wu0, h_wu0]
    | succ n ih =>
        intro u₁ u₂ heq
        rw [h_wus, h_wus, ih u₁ u₂ (fun m hm => heq m (by omega)), heq n (by omega)]
  have h_wu64_ext : ∀ (u₁ u₂ : ℕ → ℕ),
      (∀ m < 64, u₁ m = u₂ m) → khWord64OfU16 u₁ = khWord64OfU16 u₂ := by
    intro u₁ u₂ heq
    rw [← h_wu64, ← h_wu64]
    exact h_wu_ext 64 u₁ u₂ heq

  have h_laneU16_div_mod : ∀ pk m : ℕ, khLaneU16 pk m = (pk / 2 ^ (16 * m)) % 65536 := by
    intro pk m
    unfold khLaneU16
    change ((pk >>> (m <<< 4)) &&& (2 ^ 16 - 1)) = (pk / 2 ^ (16 * m)) % 65536
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hm4 : m * 2 ^ 4 = 16 * m := by ring
    rw [hm4]

  have h_wu_props : ∀ (n : ℕ) (u : ℕ → ℕ), (∀ m < n, u m < 65536) →
      wordU16Aux n u < 2 ^ (16 * n) ∧
      (∀ m < n, khLaneU16 (wordU16Aux n u) m = u m) ∧
      ((wordU16Aux n u : ℤ) = ∑ m ∈ Finset.range n, (u m : ℤ) * (2 : ℤ) ^ (16 * m)) := by
    intro n
    induction n with
    | zero =>
        intro u _
        simp [h_wu0]
    | succ n ih =>
        intro u hu
        obtain ⟨hlt, hlane, hzsum⟩ := ih u (fun m hm => hu m (by omega))
        have hun : u n < 65536 := hu n (by omega)
        let P := 2 ^ (16 * n)
        have hP_pos : 0 < P := h_two_pow_pos (16 * n)
        have hlt_P : wordU16Aux n u < P := hlt
        have hpow_next : 2 ^ (16 * (n + 1)) = 65536 * P := by
          dsimp only [P]
          rw [show 16 * (n + 1) = 16 + 16 * n by omega, Nat.pow_add]
        have hw_step : wordU16Aux (n + 1) u = wordU16Aux n u + P * u n := by
          rw [h_wus, Nat.shiftLeft_eq]; dsimp only [P]; ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hw_step, hpow_next]; nlinarith
        · intro m hm
          by_cases hmn : m = n
          · subst hmn
            rw [h_laneU16_div_mod, hw_step]
            dsimp only [P]
            rw [Nat.add_mul_div_left _ _ (h_two_pow_pos (16 * m)),
                Nat.div_eq_of_lt hlt, zero_add, Nat.mod_eq_of_lt hun]
          · have hmlt : m < n := by omega
            rw [h_laneU16_div_mod, hw_step]
            have hP_split : P * u n = 2 ^ (16 * m) * (65536 * (2 ^ (16 * (n - 1 - m)) * u n)) := by
              dsimp only [P]
              rw [show 16 * n = 16 * m + 16 + 16 * (n - 1 - m) by omega,
                  Nat.pow_add, Nat.pow_add]
              ring
            rw [hP_split, Nat.add_mul_div_left _ _ (h_two_pow_pos (16 * m)),
                Nat.add_mul_mod_self_left, ← h_laneU16_div_mod]
            exact hlane m hmlt
        · rw [h_wus, Nat.shiftLeft_eq, Finset.sum_range_succ]
          push_cast
          rw [hzsum]

  have c36 : ∀ (u : ℕ → ℕ), (∀ m < 64, u m < 65536) →
      khWord64OfU16 u < 2 ^ 1024 ∧
      (∀ m < 64, khLaneU16 (khWord64OfU16 u) m = u m) ∧
      ((khWord64OfU16 u : ℤ) = ∑ m ∈ Finset.range 64, (u m : ℤ) * (2 : ℤ) ^ (16 * m)) := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := h_wu_props 64 u hu
    rw [h_wu64, show 16 * 64 = 1024 by norm_num] at h1
    rw [h_wu64] at h2 h3
    exact ⟨h1, h2, h3⟩

  have h_65535_bit : ∀ r < 16, (65535 : ℕ).testBit r = true := by
    intro r hr; interval_cases r <;> decide
  have h_u16_of_high_zero : ∀ x : ℕ, (∀ k, 16 ≤ k → x.testBit k = false) → x < 65536 := by
    intro x hx
    have heq : x = x &&& (2 ^ 16 - 1) := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      by_cases hk : 16 ≤ k
      · have hm : (2 ^ 16 - 1 : ℕ).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 2 ^ 16 - 1 < 2 ^ 16)
            (Nat.pow_le_pow_right (by decide) hk))
        rw [hx k hk, hm, Bool.false_and]
      · have hr : k < 16 := by omega
        change _ = (x.testBit k && (65535 : ℕ).testBit k)
        rw [h_65535_bit k hr, Bool.and_true]
    rw [heq, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt x (by decide)
  have h_and_lt65536 : ∀ a b : ℕ, a < 65536 → Nat.land a b < 65536 := by
    intro a b ha
    apply h_u16_of_high_zero
    intro k hk
    change (a &&& b).testBit k = false
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by omega : a < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hk)),
      Bool.false_and]
  have h_xor_lt65536 : ∀ a b : ℕ, a < 65536 → b < 65536 → Nat.xor a b < 65536 := by
    intro a b ha hb
    apply h_u16_of_high_zero
    intro k hk
    change (a ^^^ b).testBit k = false
    rw [Nat.testBit_xor,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : a < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hk)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : b < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hk))]
    rfl

  have h_wu_testBit : ∀ (u : ℕ → ℕ), (∀ m < 64, u m < 65536) →
      ∀ j : ℕ, (khWord64OfU16 u).testBit j =
        if j < 1024 then (u (j / 16)).testBit (j % 16) else false := by
    intro u hu j
    by_cases hj : j < 1024
    · rw [if_pos hj]
      have hm : j / 16 < 64 := by omega
      have hr : j % 16 < 16 := by omega
      have hlane := (c36 u hu).2.1 (j / 16) hm
      rw [← hlane]
      unfold khLaneU16
      change _ = (((khWord64OfU16 u) >>> ((j / 16) <<< 4)) &&& 65535).testBit (j % 16)
      rw [Nat.testBit_and, h_65535_bit (j % 16) hr, Bool.and_true,
          Nat.testBit_shiftRight, Nat.shiftLeft_eq]
      congr 1; omega
    · rw [if_neg hj]
      have hge : 1024 ≤ j := by omega
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (c36 u hu).1 (Nat.pow_le_pow_right (by decide) hge))

  have h_wu_and : ∀ (u v : ℕ → ℕ), (∀ m < 64, u m < 65536) → (∀ m < 64, v m < 65536) →
      Nat.land (khWord64OfU16 u) (khWord64OfU16 v) =
        khWord64OfU16 (fun m => Nat.land (u m) (v m)) := by
    intro u v hu hv
    have huv : ∀ m < 64, Nat.land (u m) (v m) < 65536 :=
      fun m hm => h_and_lt65536 (u m) (v m) (hu m hm)
    apply Nat.eq_of_testBit_eq
    intro j
    change ((khWord64OfU16 u) &&& (khWord64OfU16 v)).testBit j = _
    rw [Nat.testBit_and, h_wu_testBit u hu j, h_wu_testBit v hv j, h_wu_testBit _ huv j]
    by_cases hj : j < 1024
    · simp only [hj, ↓reduceIte]; exact (Nat.testBit_and (u (j / 16)) (v (j / 16)) (j % 16)).symm
    · simp only [hj, ↓reduceIte, Bool.false_and]

  have h_wu_xor : ∀ (u v : ℕ → ℕ), (∀ m < 64, u m < 65536) → (∀ m < 64, v m < 65536) →
      Nat.xor (khWord64OfU16 u) (khWord64OfU16 v) =
        khWord64OfU16 (fun m => Nat.xor (u m) (v m)) := by
    intro u v hu hv
    have huv : ∀ m < 64, Nat.xor (u m) (v m) < 65536 :=
      fun m hm => h_xor_lt65536 (u m) (v m) (hu m hm) (hv m hm)
    apply Nat.eq_of_testBit_eq
    intro j
    change ((khWord64OfU16 u) ^^^ (khWord64OfU16 v)).testBit j = _
    rw [Nat.testBit_xor, h_wu_testBit u hu j, h_wu_testBit v hv j, h_wu_testBit _ huv j]
    by_cases hj : j < 1024
    · simp only [hj, ↓reduceIte]; exact (Nat.testBit_xor (u (j / 16)) (v (j / 16)) (j % 16)).symm
    · simp only [hj, ↓reduceIte]; rfl

  have h_const_fold : ∀ C : ℕ, C < 65536 →
      khFoldlOpt khPingBigNat (fun acc m =>
        Nat.lor acc (Nat.shiftLeft C (Nat.shiftLeft m 4))) 0 (List.range 64) =
        khWord64OfU16 (fun _ => C) := by
    intro C hC
    have hping_inj : ∀ x y : ℕ, khPingBigNat x = some y → y = x := by
      intro x y h; rw [h_pingNat x] at h; exact (Option.some.inj h).symm
    rw [c14 khPingBigNat hping_inj, ← h_wu64]
    have h_aux : ∀ n : ℕ,
        (List.range n).foldl (fun acc m => Nat.lor acc (Nat.shiftLeft C (Nat.shiftLeft m 4))) 0 =
          wordU16Aux n (fun _ => C) := by
      intro n
      induction n with
      | zero => simp [h_wu0]
      | succ n ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, h_wus]
          have hsh : Nat.shiftLeft n 4 = 16 * n := by
            change n <<< 4 = 16 * n; rw [Nat.shiftLeft_eq]; ring
          rw [hsh]
          have hlt := (h_wu_props n (fun _ => C) (fun _ _ => hC)).1
          exact h_or_shift_add (16 * n) _ C hlt
    exact h_aux 64

  obtain ⟨ValQ4, h_valQ4_iff⟩ : ∃ V : ℕ → Prop, ∀ pk, V pk ↔ IsValidQ4Word pk :=
    ⟨IsValidQ4Word, fun _ => Iff.rfl⟩
  have h_valQ4_lanes : ∀ pk m, ValQ4 pk → m < 64 → -128 ≤ khLaneS16 pk m ∧ khLaneS16 pk m ≤ 127 :=
    fun pk m hv hm => ((h_valQ4_iff pk).mp hv).2 m hm
  have h_nadd1 : ∀ m : ℕ, Nat.add m 1 = m + 1 := fun _ => rfl
  have h_s16_eq_u16 : ∀ g : ℕ → ℤ,
      khWord64OfS16 g = khWord64OfU16 (fun m => (32768 + g m).toNat) :=
    fun g => congrArg (fun fn => (List.range 64).foldl fn 0) rfl
  let bm {α : Type} (b : Bool) (t f : α) : α :=
    match b with | true => t | false => f
  have h_bm_opt : ∀ {α : Type} (b : Bool) (t : Option α),
      (match b with | false => none | true => t) = if b = true then t else none :=
    fun b _ => by cases b <;> rfl
  have h_match_bool_nat : ∀ (b : Bool) (x y : ℕ),
      (match b with | true => x | false => y) = if b then x else y :=
    fun b _ _ => by cases b <;> rfl

  have h_const_lt : ∀ C < 65536, ∀ m < 64, (fun _ : ℕ => C) m < 65536 :=
    fun _ hC _ _ => hC
  have h_zero_u16 : ∀ _ : Unit, khZeroLc64 = khWord64OfU16 (fun _ => 32768) :=
    fun _ => h_const_fold 32768 (by decide)
  have h_c0080_u16 : ∀ _ : Unit, khConst0080_64 = khWord64OfU16 (fun _ => 128) :=
    fun _ => h_const_fold 128 (by decide)
  have h_mff00_u16 : ∀ _ : Unit, khMaskFF00_64 = khWord64OfU16 (fun _ => 65280) :=
    fun _ => h_const_fold 65280 (by decide)
  have h_c33 : ∀ _ : Unit, khZeroLc64 = khWord64OfS16 (fun _ => 0) :=
    fun _ => by rw [h_zero_u16 (), h_s16_eq_u16]; exact h_wu64_ext _ _ (fun _ _ => rfl)
  have c34 : ∀ m : ℕ, khLaneS16 khZeroLc64 m = 0 := by
    intro m
    unfold khLaneS16
    by_cases hm : m < 64
    · rw [if_pos hm, h_zero_u16 (), (c36 (fun _ => 32768) (h_const_lt 32768 (by decide))).2.1 m hm]
      norm_num
    · rw [if_neg hm]
  have c32' : ValQ4 khZeroLc64 := by
    rw [h_valQ4_iff]
    refine ⟨?_, fun m _ => by rw [c34 m]; omega⟩
    rw [h_zero_u16 ()]
    exact (c36 (fun _ => 32768) (h_const_lt 32768 (by decide))).1

  have c35 : ∀ pk : ℕ, IsValidQ4Word pk → pk = khWord64OfS16 (khLaneS16 pk) := by
    have h_mod_rec : ∀ (pk n : ℕ), wordU16Aux n (khLaneU16 pk) = pk % 2 ^ (16 * n) := by
      intro pk n
      induction n with
      | zero => simp [h_wu0, Nat.mod_one]
      | succ n ih =>
          rw [h_wus, ih, h_laneU16_div_mod, Nat.shiftLeft_eq]
          let P := 2 ^ (16 * n)
          have hP_pos : 0 < P := h_two_pow_pos (16 * n)
          have hpow : 2 ^ (16 * (n + 1)) = P * 65536 := by
            dsimp only [P]
            rw [show 16 * (n + 1) = 16 * n + 16 by omega, Nat.pow_add]
          rw [hpow]
          change pk % P + ((pk / P) % 65536) * P = pk % (P * 65536)
          have hr1 : pk % P < P := Nat.mod_lt pk hP_pos
          have hr2 : (pk / P) % 65536 < 65536 := Nat.mod_lt _ (by decide)
          have hdecomp : pk = (pk % P + ((pk / P) % 65536) * P) +
              (P * 65536) * ((pk / P) / 65536) := by
            have hd1 := Nat.div_add_mod pk P
            have hd2 := Nat.div_add_mod (pk / P) 65536
            nlinarith
          have hlt_tot : pk % P + ((pk / P) % 65536) * P < P * 65536 := by nlinarith
          conv_rhs => rw [hdecomp]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_tot]
    intro pk hpk_raw
    have h_u_eq : pk = khWord64OfU16 (khLaneU16 pk) := by
      have h64 := h_mod_rec pk 64
      rw [h_wu64, show 16 * 64 = 1024 by norm_num, Nat.mod_eq_of_lt hpk_raw.1] at h64
      exact h64.symm
    clear hpk_raw
    conv_lhs => rw [h_u_eq]
    clear h_u_eq
    rw [h_s16_eq_u16 (khLaneS16 pk)]
    exact h_wu64_ext (khLaneU16 pk) (fun m => (32768 + khLaneS16 pk m).toNat) (fun m hm => by
      change khLaneU16 pk m = (32768 + khLaneS16 pk m).toNat
      unfold khLaneS16
      rw [if_pos hm]
      omega)
  have h_c35_v : ∀ pk : ℕ, ValQ4 pk → pk = khWord64OfS16 (khLaneS16 pk) :=
    fun pk hv => c35 pk ((h_valQ4_iff pk).mp hv)

  have h_land_65280 : ∀ x < 65536, Nat.land x 65280 = (x / 256) * 256 := by
    intro x hx
    let r := x % 256
    let q := x / 256
    have hr : r < 256 := Nat.mod_lt x (by decide)
    have hq : q < 256 := by dsimp only [q]; omega
    have hx_eq : x = Nat.lor r (q <<< 8) := by
      have hor := h_or_shift_add 8 r q (by change r < 2 ^ 8; omega)
      change x = Nat.lor r (Nat.shiftLeft q 8)
      rw [hor]
      change x = r + (q <<< 8)
      rw [Nat.shiftLeft_eq]
      have hd := Nat.div_add_mod x 256
      dsimp only [r, q]; omega
    have hq_shift : q * 256 = q <<< 8 := by
      rw [Nat.shiftLeft_eq]
    rw [hq_shift, hx_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    change ((r ||| (q <<< 8)) &&& 65280).testBit k = (q <<< 8).testBit k
    rw [Nat.testBit_and, Nat.testBit_or]
    by_cases hk8 : k < 8
    · have hm : (65280 : ℕ).testBit k = false := by interval_cases k <;> decide
      rw [hm, Bool.and_false, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
    · by_cases hk16 : k < 16
      · have hm : (65280 : ℕ).testBit k = true := by
          have hk_ge : 8 ≤ k := by omega
          interval_cases k <;> decide
        have hr_bit : r.testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : r < 2 ^ 8)
            (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ k)))
        rw [hm, Bool.and_true, hr_bit, Bool.false_or]
      · have hk_ge : 16 ≤ k := by omega
        have hm : (65280 : ℕ).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 65280 < 2 ^ 16)
            (Nat.pow_le_pow_right (by decide) hk_ge))
        have hq_lt : q <<< 8 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
        have hq_bit : (q <<< 8).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by decide) hk_ge))
        rw [hm, Bool.and_false, hq_bit]

  have c37 : ∀ (f : ℕ → ℤ), (∀ m < 64, -30000 ≤ f m ∧ f m ≤ 30000) →
      khWord64OfS16 f < 2 ^ 1024 ∧
      (∀ m < 64, khLaneS16 (khWord64OfS16 f) m = f m) ∧
      ((khWord64OfS16 f : ℤ) = ∑ m ∈ Finset.range 64, (32768 + f m) * (2 : ℤ) ^ (16 * m)) ∧
      (khCheckLanesIn128 (khWord64OfS16 f) = true ↔ ∀ m < 64, -128 ≤ f m ∧ f m ≤ 127) := by
    intro f hf
    let u : ℕ → ℕ := fun m => (32768 + f m).toNat
    have hu_lt : ∀ m < 64, u m < 65536 := by
      intro m hm; have := hf m hm; dsimp only [u]; omega
    have hu_cast : ∀ m < 64, (u m : ℤ) = 32768 + f m := by
      intro m hm; have := hf m hm; dsimp only [u]; omega
    have hw_eq : khWord64OfS16 f = khWord64OfU16 u := h_s16_eq_u16 f
    have hc36_lane : ∀ m < 64, khLaneU16 (khWord64OfU16 u) m = u m := (c36 u hu_lt).2.1
    have hc36_sum : (khWord64OfU16 u : ℤ) =
        ∑ m ∈ Finset.range 64, (u m : ℤ) * (2 : ℤ) ^ (16 * m) := (c36 u hu_lt).2.2
    have h_s16 : ∀ m < 64, khLaneS16 (khWord64OfS16 f) m = f m := by
      intro m hm
      unfold khLaneS16
      rw [if_pos hm, hw_eq, hc36_lane m hm, hu_cast m hm]
      ring
    have h_zsum : (khWord64OfS16 f : ℤ) =
        ∑ m ∈ Finset.range 64, (32768 + f m) * (2 : ℤ) ^ (16 * m) := by
      rw [hw_eq, hc36_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [hu_cast m (Finset.mem_range.mp hm)]
    refine ⟨by rw [hw_eq]; exact (c36 u hu_lt).1, h_s16, h_zsum, ?_⟩
    let u128 : ℕ → ℕ := fun m => u m + 128
    have hu128_lt : ∀ m < 64, u128 m < 65536 := by
      intro m hm; have := hf m hm; dsimp only [u128, u]; omega
    have h_add_eq : Nat.add (khWord64OfS16 f) khConst0080_64 = khWord64OfU16 u128 := by
      change khWord64OfS16 f + khConst0080_64 = khWord64OfU16 u128
      apply (@Nat.cast_injective ℤ _ _)
      push_cast
      rw [hw_eq, hc36_sum, h_c0080_u16 (),
          (c36 (fun _ => 128) (h_const_lt 128 (by decide))).2.2,
          (c36 u128 hu128_lt).2.2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      dsimp only [u128]; push_cast; ring
    unfold khCheckLanesIn128
    rw [h_add_eq, h_mff00_u16 (),
        h_wu_and u128 (fun _ => 65280) hu128_lt (h_const_lt 65280 (by decide)),
        h_zero_u16 (), Nat.beq_eq]
    have hm_lt : ∀ m < 64, Nat.land (u128 m) 65280 < 65536 :=
      fun m hm => h_and_lt65536 (u128 m) 65280 (hu128_lt m hm)
    constructor
    · intro hword m hm
      have hlane_eq : Nat.land (u128 m) 65280 = 32768 := by
        have h1 := (c36 _ hm_lt).2.1 m hm
        have h2 := (c36 (fun _ => 32768) (h_const_lt 32768 (by decide))).2.1 m hm
        rw [hword, h2] at h1
        exact h1.symm
      rw [h_land_65280 (u128 m) (hu128_lt m hm)] at hlane_eq
      have hfb := hf m hm
      dsimp only [u128, u] at hlane_eq
      omega
    · intro hbounds
      apply h_wu64_ext
      intro m hm
      rw [h_land_65280 (u128 m) (hu128_lt m hm)]
      have hfb := hbounds m hm
      dsimp only [u128, u]
      omega

  
  have h_lane_split : ∀ (lane : ℕ) (z : ℤ),
      lane < 65536 → (lane : ℤ) - 32768 = z →
      (match Nat.ble 32768 lane with
       | true => (true, Nat.sub lane 32768)
       | false => (false, Nat.sub 32768 lane)) = (decide (0 ≤ z), z.natAbs) := by
    intro lane z hlt hz
    cases hble : Nat.ble 32768 lane
    · have hlt32 : lane < 32768 := by
        have hne : ¬ (Nat.ble 32768 lane = true) := by rw [hble]; decide
        rw [Nat.ble_eq] at hne; omega
      have hneg : ¬ (0 ≤ z) := by omega
      rw [decide_eq_false hneg]
      apply congrArg (Prod.mk false)
      exact Nat.sub_eq_of_eq_add (by omega)
    · have hge32 : 32768 ≤ lane := Nat.ble_eq.mp hble
      have hpos : 0 ≤ z := by omega
      rw [decide_eq_true hpos]
      apply congrArg (Prod.mk true)
      exact Nat.sub_eq_of_eq_add (by omega)

  have h_upd_lane : ∀ (acc m mag : ℕ) (pos : Bool),
      ValQ4 acc → m < 64 → khLaneS16 acc m = 0 →
      ((pos = true ∧ mag ≤ 127) ∨ (pos = false ∧ mag ≤ 128)) →
      let sh := Nat.shiftLeft m 4
      let acc' := match pos with
        | true => Nat.add acc (Nat.shiftLeft mag sh)
        | false => Nat.sub acc (Nat.shiftLeft mag sh)
      ValQ4 acc' ∧
      ∀ k : ℕ, khLaneS16 acc' k =
        if k = m then (if pos then (mag : ℤ) else -(mag : ℤ)) else khLaneS16 acc k := by
    intro acc m mag pos hacc hm hm0 hmag
    let f' : ℕ → ℤ := fun k =>
      if k = m then (if pos then (mag : ℤ) else -(mag : ℤ)) else khLaneS16 acc k
    have hf'_128 : ∀ k < 64, -128 ≤ f' k ∧ f' k ≤ 127 := by
      intro k hk
      dsimp only [f']
      by_cases hkm : k = m
      · rw [if_pos hkm]
        rcases hmag with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ <;> simp <;> omega
      · rw [if_neg hkm]; exact h_valQ4_lanes acc k hacc hk
    have hf'_30k : ∀ k < 64, -30000 ≤ f' k ∧ f' k ≤ 30000 := by
      intro k hk; have := hf'_128 k hk; omega
    have hc37_f'_lane := (c37 f' hf'_30k).2.1
    have hc37_f'_sum := (c37 f' hf'_30k).2.2.1
    have hc37_acc_sum :=
      (c37 (khLaneS16 acc) (fun k hk => by have := h_valQ4_lanes acc k hacc hk; omega)).2.2.1
    have hacc_eq : acc = khWord64OfS16 (khLaneS16 acc) := h_c35_v acc hacc
    have h_diff_z : (khWord64OfS16 f' : ℤ) - (acc : ℤ) =
        (if pos then (mag : ℤ) else -(mag : ℤ)) * (2 : ℤ) ^ (16 * m) := by
      rw [hacc_eq, hc37_f'_sum, hc37_acc_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single m]
      · dsimp only [f']; rw [if_pos rfl, hm0]; ring
      · intro k _ hkm
        dsimp only [f']; rw [if_neg hkm]; ring
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    have hsh_pow : (Nat.shiftLeft mag (Nat.shiftLeft m 4) : ℤ) =
        (mag : ℤ) * (2 : ℤ) ^ (16 * m) := by
      change ((mag <<< (m <<< 4) : ℕ) : ℤ) = _
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, show m * 2 ^ 4 = 16 * m by ring]
      push_cast; rfl
    have h_acc'_eq : (if pos then Nat.add acc (Nat.shiftLeft mag (Nat.shiftLeft m 4))
        else Nat.sub acc (Nat.shiftLeft mag (Nat.shiftLeft m 4))) =
        khWord64OfS16 f' := by
      cases pos
      · rw [if_neg Bool.false_ne_true]
        apply Nat.sub_eq_of_eq_add
        apply (@Nat.cast_injective ℤ _ _)
        push_cast
        rw [hsh_pow]
        simp only [Bool.false_eq_true, ↓reduceIte] at h_diff_z
        linarith
      · rw [if_pos rfl]
        change acc + Nat.shiftLeft mag (Nat.shiftLeft m 4) = khWord64OfS16 f'
        apply (@Nat.cast_injective ℤ _ _)
        push_cast
        rw [hsh_pow]
        simp only [↓reduceIte] at h_diff_z
        linarith
    dsimp only
    rw [h_match_bool_nat, h_acc'_eq]
    refine ⟨(h_valQ4_iff _).mpr ⟨(c37 f' hf'_30k).1,
      fun k hk => by rw [hc37_f'_lane k hk]; exact hf'_128 k hk⟩, ?_⟩
    intro k
    by_cases hk : k < 64
    · rw [hc37_f'_lane k hk]
    · have hkm : k ≠ m := by omega
      unfold khLaneS16
      rw [if_neg hk, if_neg hkm, if_neg hk]

  have h_ws_ex : ∃ wordSuffix : ℕ → ℕ → (ℕ → ℕ) → ℕ,
      (∀ m u, wordSuffix m 0 u = 0) ∧
      (∀ m k u, wordSuffix m (k + 1) u = u m + ((wordSuffix (m + 1) k u) <<< 16)) := by
    let wsAux : ℕ → (ℕ → (ℕ → ℕ) → ℕ) :=
      Nat.rec (fun _ _ => 0) (fun _ rec m u => u m + ((rec (m + 1) u) <<< 16))
    exact ⟨fun m k u => wsAux k m u, fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨wordSuffix, h_ws0, h_wss⟩ := h_ws_ex

  have h_ws_lo : ∀ (m k : ℕ) (u : ℕ → ℕ), u m < 65536 →
      Nat.land (wordSuffix m (k + 1) u) 65535 = u m := by
    intro m k u hum
    rw [h_wss]
    change (u m + ((wordSuffix (m + 1) k u) <<< 16)) &&& (2 ^ 16 - 1) = u m
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
        show wordSuffix (m + 1) k u * 2 ^ 16 = 2 ^ 16 * wordSuffix (m + 1) k u by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : u m < 2 ^ 16)]

  have h_ws_shr : ∀ (m k : ℕ) (u : ℕ → ℕ), u m < 65536 →
      Nat.shiftRight (wordSuffix m (k + 1) u) 16 = wordSuffix (m + 1) k u := by
    intro m k u hum
    rw [h_wss]
    change (u m + ((wordSuffix (m + 1) k u) <<< 16)) >>> 16 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
        show wordSuffix (m + 1) k u * 2 ^ 16 = 2 ^ 16 * wordSuffix (m + 1) k u by ring,
        Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega : u m < 2 ^ 16), zero_add]

  have h_ws_zero : ∀ (k m : ℕ) (v : ℕ → ℕ),
      wordSuffix m k v = 0 ↔ ∀ j < k, v (m + j) = 0 := by
    intro k
    induction k with
    | zero => intro m v; simp [h_ws0]
    | succ k ih =>
        intro m v
        rw [h_wss, Nat.shiftLeft_eq]
        constructor
        · intro h0 j hj
          have hv0 : v m = 0 := by omega
          have htail : wordSuffix (m + 1) k v = 0 := by omega
          by_cases hj0 : j = 0
          · subst hj0; simpa using hv0
          · have := (ih (m + 1) v).mp htail (j - 1) (by omega)
            rwa [show m + 1 + (j - 1) = m + j by omega] at this
        · intro hall
          have hv0 : v m = 0 := by simpa using hall 0 (by omega)
          have htail : wordSuffix (m + 1) k v = 0 :=
            (ih (m + 1) v).mpr (fun j hj => by
              simpa [show m + 1 + j = m + (j + 1) by omega] using hall (j + 1) (by omega))
          rw [hv0, htail]

  have h_ws_top : ∀ (u : ℕ → ℕ), wordSuffix 0 64 u = khWord64OfU16 u := by
    intro u
    have h_gen : ∀ (n m : ℕ),
        wordU16Aux m u + ((wordSuffix m n u) <<< (16 * m)) = wordU16Aux (m + n) u := by
      intro n
      induction n with
      | zero => intro m; simp [h_ws0]
      | succ n ih =>
          intro m
          have hstep : m + (n + 1) = (m + 1) + n := by omega
          rw [hstep, ← ih (m + 1), h_wus, h_wss]
          simp only [Nat.shiftLeft_eq]
          rw [show 16 * (m + 1) = 16 + 16 * m by omega, Nat.pow_add]
          ring
    have h64 := h_gen 64 0
    simp only [h_wu0, Nat.mul_zero, Nat.shiftLeft_zero, zero_add] at h64
    rwa [h_wu64] at h64

  have h_xor_32768_zero : ∀ x : ℕ, Nat.xor x 32768 = 0 ↔ x = 32768 := by
    intro x
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro k
      have hk := congrArg (fun n => n.testBit k) h
      change (x ^^^ 32768).testBit k = (0 : ℕ).testBit k at hk
      rw [Nat.testBit_xor, Nat.zero_testBit] at hk
      revert hk
      cases x.testBit k <;> cases (32768 : ℕ).testBit k <;> decide
    · rintro rfl
      apply Nat.eq_of_testBit_eq
      intro k
      change ((32768 : ℕ) ^^^ 32768).testBit k = (0 : ℕ).testBit k
      rw [Nat.testBit_xor, Nat.zero_testBit]
      cases (32768 : ℕ).testBit k <;> rfl

  have h_red_rat_nz : ∀ v : KhFrac, IsReducedPosFrac v → khFracToRat v ≠ 0 := by
    rintro ⟨pv, nv, dv⟩ ⟨hnv, hdv, -⟩
    dsimp only at hnv hdv
    have hpos : (0 : ℚ) < (nv : ℚ) / (dv : ℚ) :=
      div_pos (by exact_mod_cast (by omega : 0 < nv)) (by exact_mod_cast (by omega : 0 < dv))
    unfold khFracToRat
    intro h0
    cases pv <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 <;> linarith

  let mkQ4Frac (pos : Bool) (mag : ℕ) : KhFrac :=
    match Nat.beq (Nat.land mag 3) 0 with
    | true => (pos, Nat.shiftRight mag 2, 1)
    | false =>
        match Nat.beq (Nat.land mag 1) 0 with
        | true => (pos, Nat.shiftRight mag 1, 2)
        | false => (pos, mag, 4)

  have h_mkQ4 : ∀ (pos : Bool) (mag : ℕ), 1 ≤ mag →
      IsReducedPosFrac (mkQ4Frac pos mag) ∧
      khFracToRat (mkQ4Frac pos mag) = (if pos then (mag : ℚ) else -(mag : ℚ)) / 4 := by
    intro pos mag hmag
    have hm3 : Nat.land mag 3 = mag % 4 := by
      change mag &&& (2 ^ 2 - 1) = mag % 4; exact Nat.and_two_pow_sub_one_eq_mod mag 2
    have hm1 : Nat.land mag 1 = mag % 2 := Nat.and_one_is_mod mag
    dsimp only [mkQ4Frac]
    rw [hm3, hm1]
    cases hb4 : Nat.beq (mag % 4) 0
    · cases hb2 : Nat.beq (mag % 2) 0
      · dsimp only [IsReducedPosFrac]
        have hrem : mag % 4 = 1 ∨ mag % 4 = 3 := by
          have hne4 : mag % 4 ≠ 0 := by intro h; rw [h] at hb4; cases hb4
          have hne2 : mag % 2 ≠ 0 := by intro h; rw [h] at hb2; cases hb2
          omega
        refine ⟨⟨hmag, by decide, ?_⟩, ?_⟩
        · rw [Nat.gcd_comm, Nat.gcd_rec]
          rcases hrem with h | h <;> rw [h] <;> decide
        · unfold khFracToRat; cases pos <;> simp [neg_div]
      · dsimp only
        have hm2_0 : mag % 2 = 0 := Nat.beq_eq.mp hb2
        have hne4 : mag % 4 ≠ 0 := by intro h; rw [h] at hb4; cases hb4
        have hshr : Nat.shiftRight mag 1 = mag / 2 := Nat.shiftRight_eq_div_pow mag 1
        rw [hshr]
        dsimp only [IsReducedPosFrac]
        have hq_odd : (mag / 2) % 2 = 1 := by omega
        refine ⟨⟨by omega, by decide, ?_⟩, ?_⟩
        · rw [Nat.gcd_comm, Nat.gcd_rec, hq_odd]; decide
        · have hm_eq : (mag : ℚ) = 2 * ((mag / 2 : ℕ) : ℚ) := by
            exact_mod_cast (by omega : mag = 2 * (mag / 2))
          unfold khFracToRat; rw [hm_eq]; cases pos <;> simp <;> ring
    · dsimp only
      have hm4_0 : mag % 4 = 0 := Nat.beq_eq.mp hb4
      have hshr : Nat.shiftRight mag 2 = mag / 4 := Nat.shiftRight_eq_div_pow mag 2
      rw [hshr]
      dsimp only [IsReducedPosFrac]
      refine ⟨⟨by omega, by decide, Nat.gcd_one_right _⟩, ?_⟩
      have hm_eq : (mag : ℚ) = 4 * ((mag / 4 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : mag = 4 * (mag / 4))
      unfold khFracToRat; rw [hm_eq]; cases pos <;> simp <;> ring

  
  have h_c39_v : ∀ pk : ℕ, ValQ4 pk →
      (pk = khZeroLc64 ↔ khUnpackLcQ4 pk = []) ∧
      (pk = khZeroLc64 ↔ ∀ m : ℕ, khLaneS16 pk m = 0) ∧
      (∀ m : ℕ, evalCobLc (khUnpackLcQ4 pk) m = (khLaneS16 pk m : ℚ) / 4) ∧
      (pk ≠ khZeroLc64 → IsCanonicalCobLc (khUnpackLcQ4 pk)) ∧
      (∀ lc : KhCobLinComb, pk ≠ khZeroLc64 → IsCanonicalCobLc lc →
        (∀ m : ℕ, evalCobLc lc m = (khLaneS16 pk m : ℚ) / 4) → khUnpackLcQ4 pk = lc) := by
    intro pk hpk
    have h_iff_zero : pk = khZeroLc64 ↔ ∀ m : ℕ, khLaneS16 pk m = 0 := by
      constructor
      · rintro rfl; exact c34
      · intro hall
        rw [h_c35_v pk hpk, h_c33 ()]
        congr 1; ext m; exact hall m
    let u := khLaneU16 pk
    let du := fun k => Nat.xor (u k) 32768
    have hu_lt : ∀ k : ℕ, u k < 65536 := by
      intro k; dsimp only [u]; rw [h_laneU16_div_mod]; exact Nat.mod_lt _ (by decide)
    have hdu_lt : ∀ k : ℕ, du k < 65536 :=
      fun k => h_xor_lt65536 (u k) 32768 (hu_lt k) (by decide)
    have h_pk_u : pk = khWord64OfU16 u := by
      rw [h_c35_v pk hpk, h_s16_eq_u16 (khLaneS16 pk)]
      exact h_wu64_ext (fun m => (32768 + khLaneS16 pk m).toNat) u (fun m hm => by
        dsimp only [u]; unfold khLaneS16; rw [if_pos hm]; omega)
    have h_xor_du : Nat.xor pk khZeroLc64 = khWord64OfU16 du := by
      conv_lhs => rw [h_pk_u, h_zero_u16 ()]
      exact h_wu_xor u (fun _ => 32768) (fun m _ => hu_lt m) (h_const_lt 32768 (by decide))
    have h_du_zero_iff : ∀ k < 64, du k = 0 ↔ khLaneS16 pk k = 0 := by
      intro k hk
      dsimp only [du, u]
      rw [h_xor_32768_zero]
      unfold khLaneS16; rw [if_pos hk]
      have := hu_lt k; omega
    have h_bt_ex : ∃ buildTr : ℕ → ℕ → KhNatTrie KhFrac → KhNatTrie KhFrac,
        (∀ m acc, buildTr 0 m acc = acc) ∧
        (∀ fuel m acc, buildTr (fuel + 1) m acc =
          buildTr fuel (m + 1)
            (if khLaneS16 pk m = 0 then acc
             else khTrieSet acc m
               (some (mkQ4Frac (decide (0 ≤ khLaneS16 pk m)) (khLaneS16 pk m).natAbs)))) := by
      let bt : ℕ → ℕ → KhNatTrie KhFrac → KhNatTrie KhFrac :=
        Nat.rec (fun _ acc => acc) (fun _ rec m acc =>
          rec (m + 1)
            (if khLaneS16 pk m = 0 then acc
             else khTrieSet acc m
               (some (mkQ4Frac (decide (0 ≤ khLaneS16 pk m)) (khLaneS16 pk m).natAbs))))
      exact ⟨bt, fun _ _ => rfl, fun _ _ _ => rfl⟩
    obtain ⟨buildTr, h_bt0, h_bts⟩ := h_bt_ex
    have h_bt_noop : ∀ (fuel m : ℕ) (acc : KhNatTrie KhFrac),
        (∀ j < fuel, khLaneS16 pk (m + j) = 0) → buildTr fuel m acc = acc := by
      intro fuel
      induction fuel with
      | zero => intro m acc _; exact h_bt0 m acc
      | succ fuel ih =>
          intro m acc hall
          rw [h_bts, if_pos (by simpa using hall 0 (by omega))]
          exact ih (m + 1) acc (fun j hj => by
            simpa [show m + 1 + j = m + (j + 1) by omega] using hall (j + 1) (by omega))
    have h_unpack_loop : ∀ (fuel m : ℕ) (acc : KhNatTrie KhFrac),
        m + fuel = 64 →
        khUnpackLcQ4Aux fuel (wordSuffix m fuel du) (wordSuffix m fuel u) m acc =
          khTrieToList (buildTr fuel m acc) := by
      intro fuel
      induction fuel with
      | zero => intro m acc _; rw [h_bt0]; rfl
      | succ fuel ih =>
          intro m acc hmf
          have hm64 : m < 64 := by omega
          unfold khUnpackLcQ4Aux
          cases hdf0 : Nat.beq (wordSuffix m (fuel + 1) du) 0
          · dsimp only
            rw [h_ws_lo m fuel du (hdu_lt m), h_ws_shr m fuel du (hdu_lt m),
                h_ws_shr m fuel u (hu_lt m), h_nadd1 m, h_pingNat, h_pingNat, h_rNat (m + 1)]
            cases hdlo : Nat.beq (du m) 0
            · dsimp only
              have hdu_ne : du m ≠ 0 := by intro h; rw [h] at hdlo; cases hdlo
              have hs_ne : khLaneS16 pk m ≠ 0 := mt (h_du_zero_iff m hm64).mpr hdu_ne
              have h_cur_lo : Nat.land (wordSuffix m (fuel + 1) u) 65535 = u m :=
                h_ws_lo m fuel u (hu_lt m)
              rw [h_cur_lo]
              have hu_s16 : (u m : ℤ) - 32768 = khLaneS16 pk m := by
                unfold khLaneS16; rw [if_pos hm64]
              have hmag_nz : Nat.beq (khLaneS16 pk m).natAbs 0 = false := by
                rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega
              obtain ⟨K32, hK32⟩ : ∃ K : ℕ, K = 32768 := ⟨32768, rfl⟩
              rw [← hK32]
              cases hble : Nat.ble K32 (u m)
              · dsimp only
                have hlt_k : u m < K32 := by
                  have hne : ¬ (Nat.ble K32 (u m) = true) := by rw [hble]; decide
                  rw [Nat.ble_eq] at hne; omega
                have hneg : decide (0 ≤ khLaneS16 pk m) = false := by
                  rw [decide_eq_false]; omega
                have hmag_eq : Nat.sub K32 (u m) = (khLaneS16 pk m).natAbs :=
                  Nat.sub_eq_of_eq_add (by omega)
                rw [hmag_eq, hmag_nz]
                dsimp only
                rw [(c24 khReifyFrac c4 acc m _).1]
                dsimp only
                rw [ih (m + 1) _ (by omega), h_bts, if_neg hs_ne, hneg]
                refine congrArg khTrieToList (congrArg (buildTr fuel (m + 1)) (congrArg (khTrieSet acc m) (congrArg some ?_)))
                dsimp only [mkQ4Frac]
                cases Nat.beq (Nat.land (khLaneS16 pk m).natAbs 3) 0 <;>
                  cases Nat.beq (Nat.land (khLaneS16 pk m).natAbs 1) 0 <;> rfl
              · dsimp only
                have hge_k : K32 ≤ u m := Nat.ble_eq.mp hble
                have hpos : decide (0 ≤ khLaneS16 pk m) = true := by
                  rw [decide_eq_true]; omega
                have hmag_eq : Nat.sub (u m) K32 = (khLaneS16 pk m).natAbs :=
                  Nat.sub_eq_of_eq_add (by omega)
                rw [hmag_eq, hmag_nz]
                dsimp only
                rw [(c24 khReifyFrac c4 acc m _).1]
                dsimp only
                rw [ih (m + 1) _ (by omega), h_bts, if_neg hs_ne, hpos]
                refine congrArg khTrieToList (congrArg (buildTr fuel (m + 1)) (congrArg (khTrieSet acc m) (congrArg some ?_)))
                dsimp only [mkQ4Frac]
                cases Nat.beq (Nat.land (khLaneS16 pk m).natAbs 3) 0 <;>
                  cases Nat.beq (Nat.land (khLaneS16 pk m).natAbs 1) 0 <;> rfl
            · dsimp only
              have hs_eq : khLaneS16 pk m = 0 :=
                (h_du_zero_iff m hm64).mp (Nat.beq_eq.mp hdlo)
              rw [ih (m + 1) acc (by omega), h_bts, if_pos hs_eq]
          · dsimp only
            have hall_du := (h_ws_zero (fuel + 1) m du).mp (Nat.beq_eq.mp hdf0)
            rw [h_bt_noop (fuel + 1) m acc (fun j hj =>
              (h_du_zero_iff (m + j) (by omega)).mp (hall_du j hj))]
    have h_bt_props : ∀ (fuel m : ℕ) (acc : KhNatTrie KhFrac),
        m + fuel ≤ 64 →
        IsCanonicalTrie acc →
        (∀ k v, khTrieGet acc k = some v → IsReducedPosFrac v) →
        let tr := buildTr fuel m acc
        IsCanonicalTrie tr ∧
        (∀ k v, khTrieGet tr k = some v → IsReducedPosFrac v) ∧
        (∀ k : ℕ, khTrieGet tr k =
          if m ≤ k ∧ k < m + fuel then
            (if khLaneS16 pk k = 0 then khTrieGet acc k
             else some (mkQ4Frac (decide (0 ≤ khLaneS16 pk k)) (khLaneS16 pk k).natAbs))
          else khTrieGet acc k) := by
      intro fuel
      induction fuel with
      | zero =>
          intro m acc _ hcan hred
          dsimp only; rw [h_bt0]
          refine ⟨hcan, hred, fun k => ?_⟩
          rw [if_neg (by omega)]
      | succ fuel ih =>
          intro m acc hmf hcan hred
          dsimp only; rw [h_bts]
          set acc1 := if khLaneS16 pk m = 0 then acc
            else khTrieSet acc m
              (some (mkQ4Frac (decide (0 ≤ khLaneS16 pk m)) (khLaneS16 pk m).natAbs))
          have hcan1 : IsCanonicalTrie acc1 := by
            dsimp only [acc1]
            split_ifs
            · exact hcan
            · exact hTF_can_set acc m _ hcan
          have hred1 : ∀ k v, khTrieGet acc1 k = some v → IsReducedPosFrac v := by
            intro k v hg
            dsimp only [acc1] at hg
            split_ifs at hg with hz
            · exact hred k v hg
            · rw [hTF_get_set] at hg
              by_cases hkm : k = m
              · rw [if_pos hkm] at hg
                injection hg with hv; subst hv
                exact (h_mkQ4 _ _ (by omega)).1
              · rw [if_neg hkm] at hg; exact hred k v hg
          obtain ⟨hcan_tr, hred_tr, hget_tr⟩ := ih (m + 1) acc1 (by omega) hcan1 hred1
          refine ⟨hcan_tr, hred_tr, fun k => ?_⟩
          rw [hget_tr k]
          by_cases hkm : k = m
          · subst hkm
            have hr1 : ¬ (k + 1 ≤ k ∧ k < k + 1 + fuel) := by omega
            have hr2 : k ≤ k ∧ k < k + (fuel + 1) := by omega
            rw [if_neg hr1, if_pos hr2]
            dsimp only [acc1]
            split_ifs with hz
            · rfl
            · rw [hTF_get_set, if_pos rfl]
          · have h_acc1_other : khTrieGet acc1 k = khTrieGet acc k := by
              dsimp only [acc1]
              split_ifs with hz
              · rfl
              · rw [hTF_get_set, if_neg hkm]
            rw [h_acc1_other]
            by_cases hrange : m + 1 ≤ k ∧ k < m + 1 + fuel
            · have hr2 : m ≤ k ∧ k < m + (fuel + 1) := by omega
              rw [if_pos hrange, if_pos hr2]
            · have hr2 : ¬ (m ≤ k ∧ k < m + (fuel + 1)) := by omega
              rw [if_neg hrange, if_neg hr2]

    let tr := buildTr 64 0 .empty
    obtain ⟨hcan_tr, hred_tr, hget_tr⟩ :=
      h_bt_props 64 0 .empty (by omega) hTF_can_empty (fun _ _ h => by cases h)
    have hwf_tr : IsWfFracTrie tr := by
      refine ⟨hcan_tr, fun k v hg => ?_⟩
      obtain ⟨hn, hd, -⟩ := hred_tr k v hg
      refine ⟨hd, ?_⟩
      unfold khFracIsZero; rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega
    have h_unpack_ne : pk ≠ khZeroLc64 → khUnpackLcQ4 pk = khTrieToList tr := by
      intro hne
      unfold khUnpackLcQ4
      have hbz : Nat.beq pk khZeroLc64 = false := by
        rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact hne
      rw [hbz]
      dsimp only
      rw [(c12 some (fun _ => rfl)).2.2.2]
      dsimp only [Option.getD]
      have hdiff_ws : Nat.xor pk khZeroLc64 = wordSuffix 0 64 du := by
        rw [h_xor_du, h_ws_top du]
      have hcur_ws : pk = wordSuffix 0 64 u := by
        rw [h_pk_u, h_ws_top u]
      rw [hdiff_ws]
      exact Eq.trans (congrArg (fun cur => khUnpackLcQ4Aux 64 (wordSuffix 0 64 du) cur 0 .empty) hcur_ws)
        (h_unpack_loop 64 0 .empty rfl)
    have h_s16_q : ∀ k : ℕ, khLaneS16 pk k ≠ 0 →
        khFracToRat (mkQ4Frac (decide (0 ≤ khLaneS16 pk k)) (khLaneS16 pk k).natAbs) =
          (khLaneS16 pk k : ℚ) / 4 := by
      intro k hnz
      rw [(h_mkQ4 _ _ (by omega)).2]
      congr 1
      by_cases h0 : 0 ≤ khLaneS16 pk k
      · rw [decide_eq_true h0, if_pos rfl]
        have hz : ((khLaneS16 pk k).natAbs : ℤ) = khLaneS16 pk k := Int.natAbs_of_nonneg h0
        simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℚ)) hz
      · rw [decide_eq_false h0, if_neg Bool.false_ne_true]
        have hz : ((khLaneS16 pk k).natAbs : ℤ) = -khLaneS16 pk k := by omega
        have hq : (((khLaneS16 pk k).natAbs : ℕ) : ℚ) = -(khLaneS16 pk k : ℚ) := by
          simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun x : ℤ => (x : ℚ)) hz
        rw [hq, neg_neg]
    have h_eval_tr : ∀ m : ℕ, evalCobLc (khTrieToList tr) m = (khLaneS16 pk m : ℚ) / 4 := by
      intro m
      rw [hTF_eval_trie tr hwf_tr m, hget_tr m]
      by_cases hm : m < 64
      · have hr : 0 ≤ m ∧ m < 0 + 64 := by omega
        rw [if_pos hr]
        by_cases hz : khLaneS16 pk m = 0
        · rw [if_pos hz, hz]; simp [khTrieGet, hTF_zero_rat]
        · rw [if_neg hz]; exact h_s16_q m hz
      · have hr : ¬ (0 ≤ m ∧ m < 0 + 64) := by omega
        rw [if_neg hr]
        have hz : khLaneS16 pk m = 0 := by unfold khLaneS16; rw [if_neg hm]
        rw [hz]; simp [khTrieGet, hTF_zero_rat]
    have h_iff_nil : pk = khZeroLc64 ↔ khUnpackLcQ4 pk = [] := by
      constructor
      · rintro rfl; unfold khUnpackLcQ4; rw [Nat.beq_eq.mpr rfl]
      · intro hnil
        by_contra hne
        rw [h_unpack_ne hne] at hnil
        have hnot_all : ¬ (∀ m : ℕ, khLaneS16 pk m = 0) := mt h_iff_zero.mpr hne
        push_neg at hnot_all
        obtain ⟨m₀, hm₀_nz⟩ := hnot_all
        have hm₀_lt : m₀ < 64 := by
          by_contra hge; unfold khLaneS16 at hm₀_nz; rw [if_neg hge] at hm₀_nz; exact hm₀_nz rfl
        have hr0 : 0 ≤ m₀ ∧ m₀ < 0 + 64 := by omega
        have hget_m0 : khTrieGet tr m₀ =
            some (mkQ4Frac (decide (0 ≤ khLaneS16 pk m₀)) (khLaneS16 pk m₀).natAbs) := by
          rw [hget_tr m₀, if_pos hr0, if_neg hm₀_nz]
        have hmem := ((hTF_toList tr hcan_tr).2 m₀ _).mpr hget_m0
        rw [hnil] at hmem; cases hmem
    refine ⟨h_iff_nil, h_iff_zero, ?_, ?_, ?_⟩
    · intro m
      by_cases hne : pk = khZeroLc64
      · subst hne
        rw [h_iff_nil.mp rfl, c34 m]; simp [evalCobLc]
      · rw [h_unpack_ne hne, h_eval_tr m]
    · intro hne
      refine ⟨mt h_iff_nil.mpr hne, tr, hcan_tr, hred_tr, h_unpack_ne hne⟩
    · rintro lc hne ⟨-, tr₂, hcan₂, hred₂, hlc_eq⟩ heval
      rw [h_unpack_ne hne, hlc_eq]
      congr 1
      have hwf₂ : IsWfFracTrie tr₂ := by
        refine ⟨hcan₂, fun k v hg => ?_⟩
        obtain ⟨hn, hd, -⟩ := hred₂ k v hg
        refine ⟨hd, ?_⟩
        unfold khFracIsZero; rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega
      apply c26 tr tr₂ hcan_tr hcan₂
      intro k
      have hrat_eq : khFracToRat ((khTrieGet tr k).getD khFracZero) =
          khFracToRat ((khTrieGet tr₂ k).getD khFracZero) := by
        rw [← hTF_eval_trie tr hwf_tr k, ← hTF_eval_trie tr₂ hwf₂ k,
            ← hlc_eq, heval k, h_eval_tr k]
      cases hg1 : khTrieGet tr k with
      | none =>
          cases hg2 : khTrieGet tr₂ k with
          | none => rfl
          | some v2 =>
              rw [hg1, hg2, Option.getD_none, Option.getD_some, hTF_zero_rat] at hrat_eq
              exact absurd hrat_eq.symm (h_red_rat_nz v2 (hred₂ k v2 hg2))
      | some v1 =>
          cases hg2 : khTrieGet tr₂ k with
          | none =>
              rw [hg1, hg2, Option.getD_some, Option.getD_none, hTF_zero_rat] at hrat_eq
              exact absurd hrat_eq (h_red_rat_nz v1 (hred_tr k v1 hg1))
          | some v2 =>
              rw [hg1, hg2, Option.getD_some, Option.getD_some] at hrat_eq
              exact congrArg some (c29 v1 v2 (hred_tr k v1 hg1) (hred₂ k v2 hg2) hrat_eq)

  have c39 : ∀ pk : ℕ, IsValidQ4Word pk →
      (pk = khZeroLc64 ↔ khUnpackLcQ4 pk = []) ∧
      (pk = khZeroLc64 ↔ ∀ m : ℕ, khLaneS16 pk m = 0) ∧
      (∀ m : ℕ, evalCobLc (khUnpackLcQ4 pk) m = (khLaneS16 pk m : ℚ) / 4) ∧
      (pk ≠ khZeroLc64 → IsCanonicalCobLc (khUnpackLcQ4 pk)) ∧
      (∀ lc : KhCobLinComb, pk ≠ khZeroLc64 → IsCanonicalCobLc lc →
        (∀ m : ℕ, evalCobLc lc m = (khLaneS16 pk m : ℚ) / 4) → khUnpackLcQ4 pk = lc) :=
    fun pk hpk => h_c39_v pk ((h_valQ4_iff pk).mpr hpk)

  
  have c38 : ∀ (lc : KhCobLinComb) (pk : ℕ), khPackLcQ4 lc = some pk →
      IsValidQ4Word pk ∧
      (∀ m : ℕ, (khLaneS16 pk m : ℚ) / 4 = evalCobLc lc m) ∧
      (∀ mF pos cn cd, (mF, (pos, cn, cd)) ∈ lc →
        let sc := if cd = 1 then 4 else if cd = 2 then 2 else 1
        mF < 64 ∧ 1 ≤ cn * sc ∧ cn * sc ≤ 128 ∧
        khFracToRat (pos, cn, cd) = (if pos then ((cn * sc : ℕ) : ℚ) else -((cn * sc : ℕ) : ℚ)) / 4) ∧
      (IsCanonicalCobLc lc → khUnpackLcQ4 pk = lc) := by
    have h_pack_aux : ∀ (items : KhCobLinComb) (acc pk : ℕ),
        ValQ4 acc → khPackLcQ4Aux items acc = some pk →
        ValQ4 pk ∧
        (∀ m : ℕ, (khLaneS16 pk m : ℚ) / 4 = (khLaneS16 acc m : ℚ) / 4 + evalCobLc items m) ∧
        (∀ mF pos cn cd, (mF, (pos, cn, cd)) ∈ items →
          let sc := if cd = 1 then 4 else if cd = 2 then 2 else 1
          mF < 64 ∧ 1 ≤ cn * sc ∧ cn * sc ≤ 128 ∧
          khFracToRat (pos, cn, cd) =
            (if pos then ((cn * sc : ℕ) : ℚ) else -((cn * sc : ℕ) : ℚ)) / 4) := by
      intro items
      induction items with
      | nil =>
          intro acc pk hacc hp
          unfold khPackLcQ4Aux at hp
          rw [h_pingNat acc] at hp
          injection hp with h; subst h
          refine ⟨hacc, fun m => by simp [evalCobLc], fun _ _ _ _ h => by cases h⟩
      | cons hd rest ih =>
          rcases hd with ⟨m0, pos, cn, cd⟩
          intro acc pk hacc hp
          unfold khPackLcQ4Aux at hp
          cases hguard1 : (Nat.ble 64 m0 || Nat.beq cn 0)
          · rw [hguard1] at hp
            dsimp only at hp
            have ⟨hb1, hb2⟩ := Bool.or_eq_false_iff.mp hguard1
            have hm0_lt : m0 < 64 := by
              have hnot : ¬ (Nat.ble 64 m0 = true) := by rw [hb1]; decide
              rw [Nat.ble_eq] at hnot; omega
            have hcn_pos : 1 ≤ cn := by
              rw [Bool.eq_false_iff, Ne, Nat.beq_eq] at hb2; omega
            let sc := bm (Nat.beq cd 1) 4 (bm (Nat.beq cd 2) 2 1)
            let mag := Nat.mul cn sc
            have h_unpack_hp :
                (cd = 1 ∨ cd = 2 ∨ cd = 4) ∧
                ((pos = true ∧ mag ≤ 127) ∨ (pos = false ∧ mag ≤ 128)) ∧
                Nat.beq (khLaneU16 acc m0) 32768 = true ∧
                khPackLcQ4Aux rest
                  (bm pos
                    (Nat.add acc (Nat.shiftLeft mag (Nat.shiftLeft m0 4)))
                    (Nat.sub acc (Nat.shiftLeft mag (Nat.shiftLeft m0 4)))) = some pk := by
              have hcd_raw : cd = 1 ∨ (cd = 2 ∧ Nat.beq (Nat.land cn 1) 1 = true) ∨
                  (cd = 4 ∧ Nat.beq (Nat.land cn 1) 1 = true) := by
                cases hd1 : Nat.beq cd 1
                · rw [hd1] at hp; dsimp only at hp
                  cases hd2 : Nat.beq cd 2
                  · rw [hd2] at hp; dsimp only at hp
                    cases hd4 : Nat.beq cd 4
                    · rw [hd4] at hp; cases hp
                    · rw [hd4] at hp
                      cases hodd : Nat.beq (Nat.land cn 1) 1
                      · rw [hodd] at hp; cases hp
                      · exact Or.inr (Or.inr ⟨Nat.beq_eq.mp hd4, rfl⟩)
                  · rw [hd2] at hp; dsimp only at hp
                    cases hodd : Nat.beq (Nat.land cn 1) 1
                    · rw [hodd] at hp; cases hp
                    · exact Or.inr (Or.inl ⟨Nat.beq_eq.mp hd2, rfl⟩)
                · exact Or.inl (Nat.beq_eq.mp hd1)
              have hcd_out : cd = 1 ∨ cd = 2 ∨ cd = 4 := by
                rcases hcd_raw with h | ⟨h, _⟩ | ⟨h, _⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
              refine ⟨hcd_out, ?_⟩
              rcases hcd_raw with rfl | ⟨rfl, hodd⟩ | ⟨rfl, hodd⟩
              · dsimp only [sc, mag, bm] at hp ⊢
                cases pos
                · dsimp only at hp ⊢
                  cases hok : Nat.ble (Nat.mul cn 4) 128
                  · rw [hok] at hp; cases hp
                  · rw [hok] at hp; dsimp only at hp
                    cases hfr : Nat.beq (khLaneU16 acc m0) 32768
                    · unfold khLaneU16 at hfr; rw [hfr] at hp; cases hp
                    · have hfr' : Nat.beq (Nat.land (Nat.shiftRight acc (Nat.shiftLeft m0 4)) 65535) 32768 = true := hfr
                      rw [hfr'] at hp; dsimp only at hp; rw [h_pingNat] at hp; dsimp only at hp
                      exact ⟨Or.inr ⟨rfl, Nat.ble_eq.mp hok⟩, rfl, hp⟩
                · dsimp only at hp ⊢
                  cases hok : Nat.ble (Nat.mul cn 4) 127
                  · rw [hok] at hp; cases hp
                  · rw [hok] at hp; dsimp only at hp
                    cases hfr : Nat.beq (khLaneU16 acc m0) 32768
                    · unfold khLaneU16 at hfr; rw [hfr] at hp; cases hp
                    · have hfr' : Nat.beq (Nat.land (Nat.shiftRight acc (Nat.shiftLeft m0 4)) 65535) 32768 = true := hfr
                      rw [hfr'] at hp; dsimp only at hp; rw [h_pingNat] at hp; dsimp only at hp
                      exact ⟨Or.inl ⟨rfl, Nat.ble_eq.mp hok⟩, rfl, hp⟩
              · rw [hodd] at hp; dsimp only [sc, mag, bm] at hp ⊢
                cases pos
                · dsimp only at hp ⊢
                  cases hok : Nat.ble (Nat.mul cn 2) 128
                  · rw [hok] at hp; cases hp
                  · rw [hok] at hp; dsimp only at hp
                    cases hfr : Nat.beq (khLaneU16 acc m0) 32768
                    · unfold khLaneU16 at hfr; rw [hfr] at hp; cases hp
                    · have hfr' : Nat.beq (Nat.land (Nat.shiftRight acc (Nat.shiftLeft m0 4)) 65535) 32768 = true := hfr
                      rw [hfr'] at hp; dsimp only at hp; rw [h_pingNat] at hp; dsimp only at hp
                      exact ⟨Or.inr ⟨rfl, Nat.ble_eq.mp hok⟩, rfl, hp⟩
                · dsimp only at hp ⊢
                  cases hok : Nat.ble (Nat.mul cn 2) 127
                  · rw [hok] at hp; cases hp
                  · rw [hok] at hp; dsimp only at hp
                    cases hfr : Nat.beq (khLaneU16 acc m0) 32768
                    · unfold khLaneU16 at hfr; rw [hfr] at hp; cases hp
                    · have hfr' : Nat.beq (Nat.land (Nat.shiftRight acc (Nat.shiftLeft m0 4)) 65535) 32768 = true := hfr
                      rw [hfr'] at hp; dsimp only at hp; rw [h_pingNat] at hp; dsimp only at hp
                      exact ⟨Or.inl ⟨rfl, Nat.ble_eq.mp hok⟩, rfl, hp⟩
              · rw [hodd] at hp; dsimp only [sc, mag, bm] at hp ⊢
                cases pos
                · dsimp only at hp ⊢
                  cases hok : Nat.ble (Nat.mul cn 1) 128
                  · rw [hok] at hp; cases hp
                  · rw [hok] at hp; dsimp only at hp
                    cases hfr : Nat.beq (khLaneU16 acc m0) 32768
                    · unfold khLaneU16 at hfr; rw [hfr] at hp; cases hp
                    · have hfr' : Nat.beq (Nat.land (Nat.shiftRight acc (Nat.shiftLeft m0 4)) 65535) 32768 = true := hfr
                      rw [hfr'] at hp; dsimp only at hp; rw [h_pingNat] at hp; dsimp only at hp
                      exact ⟨Or.inr ⟨rfl, Nat.ble_eq.mp hok⟩, rfl, hp⟩
                · dsimp only at hp ⊢
                  cases hok : Nat.ble (Nat.mul cn 1) 127
                  · rw [hok] at hp; cases hp
                  · rw [hok] at hp; dsimp only at hp
                    cases hfr : Nat.beq (khLaneU16 acc m0) 32768
                    · unfold khLaneU16 at hfr; rw [hfr] at hp; cases hp
                    · have hfr' : Nat.beq (Nat.land (Nat.shiftRight acc (Nat.shiftLeft m0 4)) 65535) 32768 = true := hfr
                      rw [hfr'] at hp; dsimp only at hp; rw [h_pingNat] at hp; dsimp only at hp
                      exact ⟨Or.inl ⟨rfl, Nat.ble_eq.mp hok⟩, rfl, hp⟩
            obtain ⟨hcd_cases, hmag_bd, hfree, hp'⟩ := h_unpack_hp
            have hsc_eq : sc = (if cd = 1 then 4 else if cd = 2 then 2 else 1) := by
              dsimp only [sc, bm]
              rcases hcd_cases with rfl | rfl | rfl <;> rfl
            have hs0 : khLaneS16 acc m0 = 0 := by
              unfold khLaneS16
              rw [if_pos hm0_lt, Nat.beq_eq.mp hfree]; norm_num
            obtain ⟨hacc', hlanes'⟩ := h_upd_lane acc m0 mag pos hacc hm0_lt hs0 hmag_bd
            obtain ⟨hpk_v, hpk_ev, hrest_mem⟩ := ih _ pk hacc' hp'
            have hrat_hd : khFracToRat (pos, cn, cd) =
                (if pos then ((cn * sc : ℕ) : ℚ) else -((cn * sc : ℕ) : ℚ)) / 4 := by
              unfold khFracToRat
              rcases hcd_cases with rfl | rfl | rfl <;>
                (dsimp only [sc, bm]; cases pos <;>
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] <;>
                  ring)
            refine ⟨hpk_v, ?_, ?_⟩
            · intro m
              rw [hpk_ev m, hlanes' m]
              unfold evalCobLc
              simp only [List.filter_cons]
              by_cases hmm0 : m = m0
              · subst hmm0
                have hbt : Nat.beq m m = true := Nat.beq_eq.mpr rfl
                rw [if_pos rfl, hbt, if_pos rfl, List.map_cons, List.sum_cons, hrat_hd]
                have hmag_mul : mag = cn * sc := rfl
                rw [hmag_mul]
                cases pos <;>
                  simp only [hs0, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
                    Int.cast_natCast, Int.cast_neg, zero_div, zero_add] <;>
                  ring
              · have hbf : Nat.beq m0 m = false := by
                  rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact Ne.symm hmm0
                rw [if_neg hmm0, hbf, if_neg Bool.false_ne_true]
            · intro mF p' cn' cd' hmem
              rcases List.mem_cons.mp hmem with hhd | htl
              · cases hhd
                rw [← hsc_eq]
                have hsc_pos : 1 ≤ sc := by rw [hsc_eq]; split_ifs <;> decide
                have hle128 : cn * sc ≤ 128 := by
                  change mag ≤ 128
                  rcases hmag_bd with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
                exact ⟨hm0_lt, Nat.mul_le_mul hcn_pos hsc_pos, hle128, hrat_hd⟩
              · exact hrest_mem mF p' cn' cd' htl
          · rw [hguard1] at hp; cases hp
    intro lc pk hp
    obtain ⟨hpk_v, hpk_ev, hmem_bd⟩ := h_pack_aux lc khZeroLc64 pk c32' hp
    have hev : ∀ m : ℕ, (khLaneS16 pk m : ℚ) / 4 = evalCobLc lc m := by
      intro m; rw [hpk_ev m, c34 m]; simp
    refine ⟨(h_valQ4_iff pk).mp hpk_v, hev, hmem_bd, ?_⟩
    intro hcan_lc
    rcases hcan_lc with ⟨hlc_ne, tr, hcan_tr, hred_tr, hlc_eq⟩
    have hpk_ne : pk ≠ khZeroLc64 := by
      cases hlc_cases : lc with
      | nil => exact absurd hlc_cases hlc_ne
      | cons p0 rest =>
          rcases p0 with ⟨m0, v0⟩
          have hmem_tr : (m0, v0) ∈ khTrieToList tr := by
            rw [← hlc_eq, hlc_cases]; exact List.mem_cons_self
          have hget_m0 : khTrieGet tr m0 = some v0 :=
            ((hTF_toList tr hcan_tr).2 m0 v0).mp hmem_tr
          have hwf_tr : IsWfFracTrie tr := by
            refine ⟨hcan_tr, fun k v hg => ?_⟩
            obtain ⟨hn, hd, -⟩ := hred_tr k v hg
            refine ⟨hd, ?_⟩
            unfold khFracIsZero; rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega
          have hev_m0 : (khLaneS16 pk m0 : ℚ) / 4 = khFracToRat v0 := by
            rw [hev m0, hlc_eq, hTF_eval_trie tr hwf_tr m0, hget_m0, Option.getD_some]
          have hnz := h_red_rat_nz v0 (hred_tr m0 v0 hget_m0)
          intro hpz
          rw [hpz, c34 m0] at hev_m0
          simp at hev_m0
          exact hnz hev_m0.symm
    exact (h_c39_v pk hpk_v).2.2.2.2 lc hpk_ne ⟨hlc_ne, tr, hcan_tr, hred_tr, hlc_eq⟩
      (fun m => (hev m).symm)

  
  have c40 : ∀ pk : ℕ, IsValidQ4Word pk →
      List.Pairwise (fun p1 p2 => p1.1 < p2.1) (khExtractLanes pk) ∧
      ∀ m v4, (m, v4) ∈ khExtractLanes pk ↔ (m < 64 ∧ v4 ≠ 0 ∧ v4 = khLaneS16 pk m) := by
    have h_range_shift : ∀ (n m : ℕ),
        (List.range (n + 1)).map (m + ·) = m :: ((List.range n).map ((m + 1) + ·)) := by
      intro n
      induction n with
      | zero => intro m; rfl
      | succ n ih =>
          intro m
          rw [List.range_succ, List.map_append, ih m,
              List.range_succ, List.map_append]
          simp only [List.map_cons, List.map_nil, List.cons_append]
          rw [show m + (n + 1) = (m + 1) + n by omega]
    intro pk hpk_raw
    have hpk : ValQ4 pk := (h_valQ4_iff pk).mpr hpk_raw
    clear hpk_raw
    let u := khLaneU16 pk
    let du := fun k => Nat.xor (u k) 32768
    have hu_lt : ∀ k : ℕ, u k < 65536 := by
      intro k; dsimp only [u]; rw [h_laneU16_div_mod]; exact Nat.mod_lt _ (by decide)
    have hdu_lt : ∀ k : ℕ, du k < 65536 :=
      fun k => h_xor_lt65536 (u k) 32768 (hu_lt k) (by decide)
    have h_pk_u : pk = khWord64OfU16 u := by
      rw [h_c35_v pk hpk, h_s16_eq_u16 (khLaneS16 pk)]
      exact h_wu64_ext (fun m => (32768 + khLaneS16 pk m).toNat) u (fun m hm => by
        dsimp only [u]; unfold khLaneS16; rw [if_pos hm]; omega)
    have h_xor_du : Nat.xor pk khZeroLc64 = khWord64OfU16 du := by
      conv_lhs => rw [h_pk_u, h_zero_u16 ()]
      exact h_wu_xor u (fun _ => 32768) (fun m _ => hu_lt m) (h_const_lt 32768 (by decide))
    have h_du_zero_iff : ∀ k < 64, du k = 0 ↔ khLaneS16 pk k = 0 := by
      intro k hk
      dsimp only [du, u]; rw [h_xor_32768_zero]
      unfold khLaneS16; rw [if_pos hk]; have := hu_lt k; omega
    have h_ext_loop : ∀ (fuel m : ℕ) (acc : List (ℕ × ℤ)),
        m + fuel = 64 →
        khExtractLanesAux fuel (wordSuffix m fuel du) (wordSuffix m fuel u) m acc =
          acc.reverse ++
            (((List.range fuel).map (m + ·)).filter
              (fun k => decide (khLaneS16 pk k ≠ 0))).map (fun k => (k, khLaneS16 pk k)) := by
      intro fuel
      induction fuel with
      | zero => intro m acc _; simp [khExtractLanesAux]
      | succ fuel ih =>
          intro m acc hmf
          have hm64 : m < 64 := by omega
          unfold khExtractLanesAux
          cases hdf0 : Nat.beq (wordSuffix m (fuel + 1) du) 0
          · dsimp only
            rw [h_ws_lo m fuel du (hdu_lt m), h_ws_shr m fuel du (hdu_lt m),
                h_ws_shr m fuel u (hu_lt m), h_nadd1 m, h_pingNat, h_pingNat, h_rNat (m + 1)]
            dsimp only
            rw [h_range_shift fuel m]
            cases hdlo : Nat.beq (du m) 0
            · dsimp only
              have hdu_ne : du m ≠ 0 := by intro h; rw [h] at hdlo; cases hdlo
              have hs_ne : khLaneS16 pk m ≠ 0 := mt (h_du_zero_iff m hm64).mpr hdu_ne
              have hv4_eq : Int.sub (Int.ofNat (Nat.land (wordSuffix m (fuel + 1) u) 65535)) 32768 =
                  khLaneS16 pk m := by
                rw [h_ws_lo m fuel u (hu_lt m)]
                unfold khLaneS16; rw [if_pos hm64]
                dsimp only [u]; rfl
              rw [hv4_eq, (c3 (khLaneS16 pk m)).1]
              dsimp only
              rw [ih (m + 1) ((m, khLaneS16 pk m) :: acc) (by omega)]
              simp [hs_ne, List.reverse_cons, List.append_assoc]
            · dsimp only
              have hs_eq : khLaneS16 pk m = 0 :=
                (h_du_zero_iff m hm64).mp (Nat.beq_eq.mp hdlo)
              rw [ih (m + 1) acc (by omega)]
              simp [hs_eq]
          · dsimp only
            have hall_du := (h_ws_zero (fuel + 1) m du).mp (Nat.beq_eq.mp hdf0)
            have hnil : (((List.range (fuel + 1)).map (m + ·)).filter
                (fun k => decide (khLaneS16 pk k ≠ 0))) = [] := by
              rw [List.filter_eq_nil_iff]
              intro k hk
              rw [List.mem_map] at hk
              obtain ⟨j, hj, rfl⟩ := hk
              have hz := (h_du_zero_iff (m + j) (by have := List.mem_range.mp hj; omega)).mp
                (hall_du j (List.mem_range.mp hj))
              simp [hz]
            rw [hnil]; simp
    have h_eq : khExtractLanes pk =
        ((List.range 64).filter (fun k => decide (khLaneS16 pk k ≠ 0))).map
          (fun k => (k, khLaneS16 pk k)) := by
      unfold khExtractLanes
      have hdiff_ws : Nat.xor pk khZeroLc64 = wordSuffix 0 64 du := by
        rw [h_xor_du, h_ws_top du]
      have hcur_ws : pk = wordSuffix 0 64 u := by
        rw [h_pk_u, h_ws_top u]
      rw [hdiff_ws]
      have hcall := Eq.trans
        (congrArg (fun cur => khExtractLanesAux 64 (wordSuffix 0 64 du) cur 0 []) hcur_ws)
        (h_ext_loop 64 0 [] rfl)
      simpa using hcall
    rw [h_eq]
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_map]
      apply List.Pairwise.filter
      exact List.pairwise_lt_range
    · intro m v4
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨k, ⟨hk, hnz⟩, rfl, rfl⟩
        exact ⟨hk, hnz, rfl⟩
      · rintro ⟨hm, hnz, rfl⟩
        exact ⟨m, ⟨hm, hnz⟩, rfl, rfl⟩

  
  have c41 : ∀ (pf4 : ℤ) (f : ℕ → ℤ) (outPk : ℕ),
      pf4 ≠ 0 →
      (∀ m < 64, -30000 ≤ f m ∧ f m ≤ 30000) →
      let w := khWord64OfS16 f
      khDivNegPf4Aux (khIntNonneg pf4) pf4.natAbs 64 (Nat.xor w khZeroLc64) w 0 khZeroLc64 =
        some outPk →
      IsValidQ4Word outPk ∧
      ∀ m < 64, (khLaneS16 outPk m : ℚ) = -(f m : ℚ) / (pf4 : ℚ) := by
    intro pf4 f outPk hpf_nz hf
    dsimp only
    intro hdiv_call
    let pfPos := khIntNonneg pf4
    let magPf := pf4.natAbs
    have hmagPf_pos : 1 ≤ magPf := by dsimp only [magPf]; omega
    have hpf_rat : (pf4 : ℚ) = if pfPos then (magPf : ℚ) else -(magPf : ℚ) := by
      by_cases h0 : 0 ≤ pf4
      · have hb : pfPos = true := (hTF_nonneg pf4).mpr h0
        rw [hb, if_pos rfl]
        have hz : (magPf : ℤ) = pf4 := Int.natAbs_of_nonneg h0
        simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℚ)) hz.symm
      · have hb : pfPos = false := Bool.eq_false_iff.mpr (mt (hTF_nonneg pf4).mp h0)
        rw [hb, if_neg Bool.false_ne_true]
        have hz : (magPf : ℤ) = -pf4 := by dsimp only [magPf]; omega
        have hq : (magPf : ℚ) = -(pf4 : ℚ) := by
          simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun x : ℤ => (x : ℚ)) hz
        rw [hq, neg_neg]
    have hmagPf_ne : (magPf : ℚ) ≠ 0 := by
      intro h0
      have : magPf = 0 := Nat.cast_injective h0
      omega
    let u : ℕ → ℕ := fun m => (32768 + f m).toNat
    let du : ℕ → ℕ := fun m => Nat.xor (u m) 32768
    have hu_lt : ∀ m < 64, u m < 65536 := by
      intro m hm; have := hf m hm; dsimp only [u]; omega
    have hdu_lt : ∀ m < 64, du m < 65536 := by
      intro m hm; exact h_xor_lt65536 (u m) 32768 (hu_lt m hm) (by decide)
    have hdu_zero_iff : ∀ m < 64, du m = 0 ↔ f m = 0 := by
      intro m hm
      dsimp only [du, u]; rw [h_xor_32768_zero]
      have := hf m hm; omega
    have h_div_loop : ∀ (fuel m acc out : ℕ),
        m + fuel = 64 →
        ValQ4 acc →
        (∀ k, m ≤ k → k < 64 → khLaneS16 acc k = 0) →
        khDivNegPf4Aux pfPos magPf fuel (wordSuffix m fuel du) (wordSuffix m fuel u) m acc =
          some out →
        ValQ4 out ∧
        (∀ k < m, khLaneS16 out k = khLaneS16 acc k) ∧
        (∀ k, m ≤ k → k < 64 → (khLaneS16 out k : ℚ) = -(f k : ℚ) / (pf4 : ℚ)) := by
      intro fuel
      induction fuel with
      | zero =>
          intro m acc out hmf hacc _ hcall
          unfold khDivNegPf4Aux at hcall
          rw [h_pingNat acc] at hcall
          injection hcall with h; subst h
          exact ⟨hacc, fun _ _ => rfl, fun k hmk hk64 => by omega⟩
      | succ fuel ih =>
          intro m acc out hmf hacc hacc_z hcall
          have hm64 : m < 64 := by omega
          unfold khDivNegPf4Aux at hcall
          cases hdf0 : Nat.beq (wordSuffix m (fuel + 1) du) 0
          · rw [hdf0] at hcall
            dsimp only at hcall
            rw [h_ws_lo m fuel du (hdu_lt m hm64), h_ws_shr m fuel du (hdu_lt m hm64),
                h_ws_shr m fuel u (hu_lt m hm64),
                h_nadd1 m, h_pingNat, h_pingNat, h_rNat (m + 1)] at hcall
            cases hdlo : Nat.beq (du m) 0
            · rw [hdlo] at hcall
              dsimp only at hcall
              have hdu_ne : du m ≠ 0 := by intro h; rw [h] at hdlo; cases hdlo
              have hfm_ne : f m ≠ 0 := mt (hdu_zero_iff m hm64).mpr hdu_ne
              rw [h_ws_lo m fuel u (hu_lt m hm64)] at hcall
              let qMag := Nat.div (f m).natAbs magPf
              let valPos := decide (0 ≤ f m)
              let deltaPos := !khBoolEq valPos pfPos
              let acc1_div := bm deltaPos
                (Nat.add acc (Nat.shiftLeft qMag (Nat.shiftLeft m 4)))
                (Nat.sub acc (Nat.shiftLeft qMag (Nat.shiftLeft m 4)))
              have h_step_div :
                  (f m).natAbs % magPf = 0 ∧
                  ((deltaPos = true ∧ qMag ≤ 127) ∨ (deltaPos = false ∧ qMag ≤ 128)) ∧
                  khDivNegPf4Aux pfPos magPf fuel
                    (wordSuffix (m + 1) fuel du) (wordSuffix (m + 1) fuel u) (m + 1) acc1_div = some out := by
                have hu_z : (u m : ℤ) - 32768 = f m := by
                  have := hf m hm64; dsimp only [u]; omega
                have hmag16_nz : Nat.beq (f m).natAbs 0 = false := by
                  rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega
                obtain ⟨K32, hK32⟩ : ∃ K : ℕ, K = 32768 := ⟨32768, rfl⟩
                rw [← hK32] at hcall
                cases hble : Nat.ble K32 (u m)
                · rw [hble] at hcall; dsimp only at hcall
                  have hlt_k : u m < K32 := by
                    have hne : ¬ (Nat.ble K32 (u m) = true) := by rw [hble]; decide
                    rw [Nat.ble_eq] at hne; omega
                  have hvp : valPos = false := by
                    dsimp only [valPos]; rw [decide_eq_false]; omega
                  have hmag_eq : Nat.sub K32 (u m) = (f m).natAbs :=
                    Nat.sub_eq_of_eq_add (by omega)
                  rw [hmag_eq, hmag16_nz] at hcall; dsimp only at hcall
                  cases hmod0 : Nat.beq (Nat.mod (f m).natAbs magPf) 0
                  · rw [hmod0] at hcall; cases hcall
                  · rw [hmod0] at hcall; dsimp only at hcall
                    cases hdp_b : !khBoolEq false pfPos
                    · rw [hdp_b] at hcall; dsimp only at hcall
                      cases hok : Nat.ble qMag 128
                      · rw [hok] at hcall; cases hcall
                      · rw [hok] at hcall; dsimp only at hcall
                        rw [h_pingNat] at hcall; dsimp only at hcall
                        have hdp : deltaPos = false := by dsimp only [deltaPos]; rw [hvp, hdp_b]
                        dsimp only [acc1_div, bm]; rw [hdp]; dsimp only
                        exact ⟨Nat.beq_eq.mp hmod0, Or.inr ⟨rfl, Nat.ble_eq.mp hok⟩, hcall⟩
                    · rw [hdp_b] at hcall; dsimp only at hcall
                      cases hok : Nat.ble qMag 127
                      · rw [hok] at hcall; cases hcall
                      · rw [hok] at hcall; dsimp only at hcall
                        rw [h_pingNat] at hcall; dsimp only at hcall
                        have hdp : deltaPos = true := by dsimp only [deltaPos]; rw [hvp, hdp_b]
                        dsimp only [acc1_div, bm]; rw [hdp]; dsimp only
                        exact ⟨Nat.beq_eq.mp hmod0, Or.inl ⟨rfl, Nat.ble_eq.mp hok⟩, hcall⟩
                · rw [hble] at hcall; dsimp only at hcall
                  have hge_k : K32 ≤ u m := Nat.ble_eq.mp hble
                  have hvp : valPos = true := by
                    dsimp only [valPos]; rw [decide_eq_true]; omega
                  have hmag_eq : Nat.sub (u m) K32 = (f m).natAbs :=
                    Nat.sub_eq_of_eq_add (by omega)
                  rw [hmag_eq, hmag16_nz] at hcall; dsimp only at hcall
                  cases hmod0 : Nat.beq (Nat.mod (f m).natAbs magPf) 0
                  · rw [hmod0] at hcall; cases hcall
                  · rw [hmod0] at hcall; dsimp only at hcall
                    cases hdp_b : !khBoolEq true pfPos
                    · rw [hdp_b] at hcall; dsimp only at hcall
                      cases hok : Nat.ble qMag 128
                      · rw [hok] at hcall; cases hcall
                      · rw [hok] at hcall; dsimp only at hcall
                        rw [h_pingNat] at hcall; dsimp only at hcall
                        have hdp : deltaPos = false := by dsimp only [deltaPos]; rw [hvp, hdp_b]
                        dsimp only [acc1_div, bm]; rw [hdp]; dsimp only
                        exact ⟨Nat.beq_eq.mp hmod0, Or.inr ⟨rfl, Nat.ble_eq.mp hok⟩, hcall⟩
                    · rw [hdp_b] at hcall; dsimp only at hcall
                      cases hok : Nat.ble qMag 127
                      · rw [hok] at hcall; cases hcall
                      · rw [hok] at hcall; dsimp only at hcall
                        rw [h_pingNat] at hcall; dsimp only at hcall
                        have hdp : deltaPos = true := by dsimp only [deltaPos]; rw [hvp, hdp_b]
                        dsimp only [acc1_div, bm]; rw [hdp]; dsimp only
                        exact ⟨Nat.beq_eq.mp hmod0, Or.inl ⟨rfl, Nat.ble_eq.mp hok⟩, hcall⟩
              obtain ⟨hrem, hq_bd, hcall'⟩ := h_step_div
              obtain ⟨hacc', hlanes'⟩ :=
                h_upd_lane acc m qMag deltaPos hacc hm64 (hacc_z m (le_refl m) hm64) hq_bd
              have hacc'_z : ∀ k, m + 1 ≤ k → k < 64 → khLaneS16 acc1_div k = 0 := by
                intro k hmk hk64
                dsimp only [acc1_div, bm]
                rw [hlanes' k, if_neg (by omega)]
                exact hacc_z k (by omega) hk64
              obtain ⟨hout_v, hout_lo, hout_hi⟩ :=
                ih (m + 1) acc1_div out (by omega) hacc' hacc'_z hcall'
              have hmul_mag : (f m).natAbs = qMag * magPf := by
                have hd := Nat.div_add_mod (f m).natAbs magPf
                have hq_div : qMag = (f m).natAbs / magPf := rfl
                rw [hq_div]; nlinarith
              have hfm_rat : (f m : ℚ) =
                  if valPos then (((f m).natAbs : ℕ) : ℚ) else -(((f m).natAbs : ℕ) : ℚ) := by
                by_cases h0 : 0 ≤ f m
                · have hvp : valPos = true := decide_eq_true h0
                  rw [hvp, if_pos rfl]
                  have hz : ((f m).natAbs : ℤ) = f m := Int.natAbs_of_nonneg h0
                  simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℚ)) hz.symm
                · have hvp : valPos = false := decide_eq_false h0
                  rw [hvp, if_neg Bool.false_ne_true]
                  have hz : ((f m).natAbs : ℤ) = -f m := by omega
                  have hq : (((f m).natAbs : ℕ) : ℚ) = -(f m : ℚ) := by
                    simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun x : ℤ => (x : ℚ)) hz
                  rw [hq, neg_neg]
              have hmul_q : (((f m).natAbs : ℕ) : ℚ) = (qMag : ℚ) * (magPf : ℚ) := by
                simpa only [Nat.cast_mul] using congrArg (fun x : ℕ => (x : ℚ)) hmul_mag
              have hcancel : (qMag : ℚ) * (magPf : ℚ) / (magPf : ℚ) = (qMag : ℚ) := by
                field_simp [hmagPf_ne] <;> ring
              have h_sign_div : ∀ (vp pp : Bool),
                  ((if !khBoolEq vp pp then (qMag : ℤ) else -(qMag : ℤ)) : ℚ) =
                    -(if vp then (qMag : ℚ) * (magPf : ℚ) else -((qMag : ℚ) * (magPf : ℚ))) /
                      (if pp then (magPf : ℚ) else -(magPf : ℚ)) := by
                intro vp pp
                cases vp <;> cases pp <;>
                  simp only [khBoolEq, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                    ↓reduceIte, Int.cast_natCast, Int.cast_neg, div_neg, neg_div, neg_neg, hcancel]
              have hm_val : ((if deltaPos then (qMag : ℤ) else -(qMag : ℤ)) : ℚ) =
                  -(f m : ℚ) / (pf4 : ℚ) := by
                rw [hfm_rat, hmul_q, hpf_rat]
                exact h_sign_div valPos pfPos
              refine ⟨hout_v, ?_, ?_⟩
              · intro k hkm
                have h1 := hout_lo k (by omega)
                dsimp only [acc1_div, bm] at h1
                rw [h1, hlanes' k, if_neg (by omega)]
              · intro k hmk hk64
                by_cases hkm : k = m
                · subst hkm
                  have h1 := hout_lo k (by omega)
                  dsimp only [acc1_div, bm] at h1
                  rw [h1, hlanes' k, if_pos rfl, ← hm_val]
                  split_ifs
                  · rfl
                  · exact Int.cast_neg (qMag : ℤ)
                · exact hout_hi k (by omega) hk64
            · rw [hdlo] at hcall
              dsimp only at hcall
              have hfm0 : f m = 0 := (hdu_zero_iff m hm64).mp (Nat.beq_eq.mp hdlo)
              obtain ⟨hout_v, hout_lo, hout_hi⟩ :=
                ih (m + 1) acc out (by omega) hacc (fun k hmk hk64 => hacc_z k (by omega) hk64) hcall
              refine ⟨hout_v, fun k hkm => hout_lo k (by omega), ?_⟩
              intro k hmk hk64
              by_cases hkm : k = m
              · subst hkm
                rw [hout_lo k (by omega), hacc_z k (le_refl k) hk64, hfm0]
                simp
              · exact hout_hi k (by omega) hk64
          · rw [hdf0] at hcall
            dsimp only at hcall
            rw [h_pingNat acc] at hcall
            injection hcall with h; subst h
            have hall_du := (h_ws_zero (fuel + 1) m du).mp (Nat.beq_eq.mp hdf0)
            refine ⟨hacc, fun _ _ => rfl, ?_⟩
            intro k hmk hk64
            have hfk0 : f k = 0 := by
              have hj := hall_du (k - m) (by omega)
              rw [show m + (k - m) = k by omega] at hj
              exact (hdu_zero_iff k hk64).mp hj
            rw [hacc_z k hmk hk64, hfk0]; simp
    have hw_ws : khWord64OfS16 f = wordSuffix 0 64 u := (h_ws_top u).symm
    have hxor_ws : Nat.xor (khWord64OfS16 f) khZeroLc64 = wordSuffix 0 64 du := by
      have hw_u : khWord64OfS16 f = khWord64OfU16 u := h_s16_eq_u16 f
      rw [hw_u, h_zero_u16 (), h_wu_xor u (fun _ => 32768) hu_lt (h_const_lt 32768 (by decide)), h_ws_top]
    have hdiv_call' : khDivNegPf4Aux pfPos magPf 64 (wordSuffix 0 64 du) (wordSuffix 0 64 u) 0 khZeroLc64 =
        some outPk := by
      rw [← hxor_ws, ← hw_ws]
      exact hdiv_call
    obtain ⟨hout_v, -, hout_hi⟩ := h_div_loop 64 0 khZeroLc64 outPk rfl c32'
      (fun k _ _ => c34 k) hdiv_call'
    exact ⟨(h_valQ4_iff outPk).mp hout_v, fun m hm => hout_hi m (Nat.zero_le m) hm⟩

  have c32 : IsValidQ4Word khZeroLc64 := (h_valQ4_iff khZeroLc64).mp c32'
  have c33 : khZeroLc64 = khWord64OfS16 (fun _ => 0) := h_c33 ()

  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
         c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
         c21, c22, c23, c24, c25, c26, c27, c28, c29, c30,
         c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41⟩


theorem kh_elim_v3_delta_step_spec : TrieAndFracSpec → KhFastDataSpec → KhElimTrieAndSetupSpec → KhElimQ4SchurSpec →
    ∀ (oH oH1 : List (KhMatching × ℤ)) (nMs : ℕ) (sTrieOrder : List ℕ)
      (mVec : KhVec256 KhMatching) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
      (s0 : ℕ) (pf4 : ℤ) (phi : KhFrac)
      (gammas deltas : List (ℕ × ℕ)) (nextCands : List ℕ)
      (activeMsMask : ℕ) (activeM01ByMs : KhVec256 ℕ)
      (gOpVec : KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)))
      (aliveS1 aliveT1 rowNe2 hasPiv2 : ℕ)
      (rowDeg2 colDeg1 : KhVec4096 ℕ) (pivRow2 : KhVec4096 (KhNatTrie ℤ))
      (outPk2 : KhVec4096 (KhNatTrie ℕ)) (colMask1 : KhVec4096 ℕ)
      (aliveS' aliveT' : KhNatTrie Bool) (outF2 inT2 : KhNatTrie (KhNatTrie KhCobLinComb))
      (tCache' : KhFastTopoCache) (vCache' : KhFastValCache)
      (compCache : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
      (outPk3 : KhVec4096 (KhNatTrie ℕ)) (colMask3 rowDeg3 colDeg3 : KhVec4096 ℕ)
      (pivRow3 : KhVec4096 (KhNatTrie ℤ)) (rowNe3 hasPiv3 : ℕ) (touchedS : List ℕ),
      let nS := oH.length
      let nT := oH1.length
      let (ms, idL1, idL2) := khInternMatchings oH oH1
      let mTable := (List.range ms.length).foldl (fun tr i => khTrieSet tr i (ms[i]?)) .empty
      let idH := (List.range nS).foldl (fun tr s => khTrieSet tr s (idL1[s]?)) .empty
      let idH1 := (List.range nT).foldl (fun tr t => khTrieSet tr t (idL2[t]?)) .empty
      let midPiv := (khVec4096Get idHVec s0).1
      let midPiv_ref := ((khTrieGet idH s0).getD (0, 0)).1
      let mPiv_ref := (khTrieGet mTable midPiv_ref).getD []
      let gammas_ref := gammas.map (fun p => (p.1, khUnpackLcQ4 p.2))
      let deltas_ref := deltas.map (fun p => (p.1, khUnpackLcQ4 p.2))
      let dExtracted := deltas.map (fun p => (p.1, (khVec4096Get idHVec p.1).1, khExtractLanes p.2))
      KhElimHeaderInv oH oH1 nMs sTrieOrder mVec idHVec idH1Vec →
      s0 < nS →
      pf4 ≠ 0 →
      IsReducedPosFrac phi →
      (pf4 : ℚ) = 4 * khFracToRat phi →
      (gammas.map Prod.fst).Nodup →
      (∀ t gPk, (t, gPk) ∈ gammas →
        t < nT ∧ (khTrieGet aliveT' t).getD false = true ∧ IsValidQ4Word gPk ∧ gPk ≠ khZeroLc64) →
      (∀ s dPk, (s, dPk) ∈ deltas →
        s < nS ∧ (khTrieGet aliveS' s).getD false = true ∧ IsValidQ4Word dPk ∧ dPk ≠ khZeroLc64 ∧
        let msId := (khVec4096Get idHVec s).1
        activeMsMask.testBit msId = true ∧
        ∀ m01 v4, (m01, v4) ∈ khExtractLanes dPk →
          (khVec256Get activeM01ByMs msId).testBit m01 = true) →
      KhValidGOpVec nMs mVec idH1Vec midPiv gammas activeMsMask activeM01ByMs gOpVec →
      KhElimCoupled nS nT idHVec idH1Vec aliveS1 aliveT1 rowNe2 hasPiv2
        rowDeg2 colDeg1 pivRow2 outPk2 colMask1 aliveS' aliveT' outF2 inT2 →
      KhElimCachesValid nMs mVec tCache' vCache' compCache →
      khV3DeltaStep idHVec idH1Vec (khIntNonneg pf4) pf4.natAbs gOpVec dExtracted
        outPk2 colMask1 rowDeg2 colDeg1 pivRow2 rowNe2 hasPiv2 nextCands =
        some (outPk3, colMask3, rowDeg3, colDeg3, pivRow3, rowNe3, hasPiv3, touchedS) →
      let (outF3, inT3, compCache', touchedS_ref) :=
        khRefDeltaFold mTable idH idH1 midPiv_ref mPiv_ref (khFracNeg (khFracInv phi))
          gammas_ref deltas_ref outF2 inT2 compCache nextCands
      touchedS = touchedS_ref ∧
      KhElimCoupled nS nT idHVec idH1Vec aliveS1 aliveT1 rowNe3 hasPiv3
        rowDeg3 colDeg3 pivRow3 outPk3 colMask3 aliveS' aliveT' outF3 inT3 ∧
      KhElimCachesValid nMs mVec tCache' vCache' compCache' :=
by
  
  have hBrecConsEq : ∀ {T : Type}
      {F : (xs : List ℕ) → @List.below ℕ (fun _ => T) xs → T}
      {recFn : List ℕ → T}
      (hRec : ∀ xs, recFn xs = @List.brecOn ℕ (fun _ => T) xs F)
      (t : ℕ) (tsRest : List ℕ),
      ∃ restB : @List.below ℕ (fun _ => T) tsRest,
        recFn (t :: tsRest) = F (t :: tsRest) ⟨recFn tsRest, restB⟩ := by
    intro T F recFn hRec t tsRest
    rw [hRec (t :: tsRest), hRec tsRest]
    exact ⟨_, rfl⟩
  have hIntBoundOfNatAbs : ∀ (z : ℤ) (d : ℕ),
      z.natAbs ≤ d → d ≤ 30000 → -30000 ≤ z ∧ z ≤ 30000 := by
    intro z d h1 h2; omega
  have hMul16Zero : ∀ r : ℚ, (0 : ℚ) = 16 * r → r = 0 := by
    intro r hr; linarith
  have hIntZeroMul : ∀ x : ℚ, ((0 : ℤ) : ℚ) * x = 0 := by
    intro x; rw [Int.cast_zero, zero_mul]
  have hMul4Assoc : ∀ a b : ℚ, a * (4 * b) = 4 * (a * b) := by
    intro a b; ring
  have hFourMulFour : ∀ r : ℚ, 4 * (4 * r) = 16 * r := by
    intro r; ring
  have hSubOneOfAddOneEq : ∀ a b : ℕ, a + 1 = b → Nat.sub b 1 = a := by
    intro a b h
    change b - 1 = a
    omega
  have hL0EqLane0 : ∀ pk : ℕ,
      Int.sub (Int.ofNat (Nat.land pk 65535)) 32768 = khLaneS16 pk 0 := by
    intro pk
    unfold khLaneS16 khLaneU16
    rw [if_pos (by decide : 0 < 64)]
    have hSh : Nat.shiftRight pk (Nat.shiftLeft 0 4) = pk := rfl
    rw [hSh]
    rfl
  have hBeq32768Iff : ∀ x : ℕ,
      Nat.beq x 32768 = true ↔ Int.sub (Int.ofNat x) 32768 = 0 := by
    intro x
    rw [Nat.beq_eq]
    change x = 32768 ↔ (x : ℤ) - 32768 = 0
    omega
  have hNatBeqIff : ∀ a b : ℕ,
      (Nat.beq a b = true ↔ a = b) ∧ (Nat.beq a b = false ↔ a ≠ b) := by
    intro a b
    exact ⟨by rw [Nat.beq_eq], by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]⟩
  have hBitClearLt : ∀ {B mask i : ℕ}, mask < 2 ^ B → khBitClear mask i < 2 ^ B := by
    intro B mask i hm
    unfold khBitClear
    cases Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1
    · exact hm
    · change mask - Nat.shiftLeft 1 i < 2 ^ B
      omega
  have hFoldEq : ∀ {α β : Type} (f g : α → β → α) (init : α) (xs : List β),
      (∀ a x, f a x = g a x) → xs.foldl f init = xs.foldl g init := by
    intro α β f g init xs hfg
    congr 1
    funext a x
    exact hfg a x
  
  obtain ⟨z64, hz64⟩ : ∃ z : ℕ, khZeroLc64 = z := ⟨_, rfl⟩
  obtain ⟨chkFn, hChkFn⟩ : ∃ fn : ℕ → Bool, khCheckLanesIn128 = fn := ⟨_, rfl⟩
  have hTUNil : ∀ (idH1V : KhVec4096 (ℕ × ℤ)) (s : ℕ) (idS : ℕ × ℤ) (sdPk : ℕ)
      (rTr : KhNatTrie ℕ) (pTr : KhNatTrie ℤ) (rD : ℕ) (cmB cdB : KhVec4096 ℕ),
      khV3TUpdate idH1V s idS sdPk [] rTr pTr rD cmB cdB =
        some (rTr, pTr, rD, cmB, cdB) :=
    fun _ _ _ _ _ _ _ _ _ => rfl
  
  have hSafeF : ∀ (idH1V : KhVec4096 (ℕ × ℤ)) (s : ℕ) (idS : ℕ × ℤ) (signedDeltaPk : ℕ)
      (xs : List ℕ)
      (f : @List.below ℕ (fun _ =>
        KhNatTrie ℕ → KhNatTrie ℤ → ℕ → KhVec4096 ℕ → KhVec4096 ℕ →
          Option (KhNatTrie ℕ × KhNatTrie ℤ × ℕ × KhVec4096 ℕ × KhVec4096 ℕ)) xs)
      (rTr0 : KhNatTrie ℕ) (pTr0 : KhNatTrie ℤ) (rD0 : ℕ) (cmB0 cdB0 : KhVec4096 ℕ)
      (res0 : Option (KhNatTrie ℕ × KhNatTrie ℤ × ℕ × KhVec4096 ℕ × KhVec4096 ℕ)),
      khElimLoopFastV3.deltaStep.gOpStep.tUpdate._f idH1V s idS signedDeltaPk
        xs f rTr0 pTr0 rD0 cmB0 cdB0 = res0 →
      (match (motive :=
          (x : List ℕ) → KhNatTrie ℕ → KhNatTrie ℤ → ℕ → KhVec4096 ℕ → KhVec4096 ℕ →
            @List.below ℕ (fun _ =>
              KhNatTrie ℕ → KhNatTrie ℤ → ℕ → KhVec4096 ℕ → KhVec4096 ℕ →
                Option (KhNatTrie ℕ × KhNatTrie ℤ × ℕ × KhVec4096 ℕ × KhVec4096 ℕ)) x →
            Option (KhNatTrie ℕ × KhNatTrie ℤ × ℕ × KhVec4096 ℕ × KhVec4096 ℕ))
          xs, rTr0, pTr0, rD0, cmB0, cdB0 with
       | [], rTr, pTr, rD, cmB, cdB => fun _ => some (rTr, pTr, rD, cmB, cdB)
       | t :: _, rTr, pTr, rD, cmB, cdB => fun x =>
           let oldOpt := khTrieGetFast rTr t
           let hadPrev := oldOpt.isSome
           let curPk := oldOpt.getD z64
           let newPk := Nat.sub (Nat.add curPk signedDeltaPk) z64
           match chkFn newPk with
           | false => none
           | true =>
               match Nat.beq newPk z64 with
               | false =>
                   let idT := khVec4096Get idH1V t
                   let pTrOpt :=
                     match Nat.beq idS.1 idT.1 && khIntEq idS.2 idT.2 with
                     | false => some pTr
                     | true =>
                         let l0 := Nat.land newPk 65535
                         match Nat.beq l0 32768 with
                         | true => khStrictSetForceOpt khReifyInt pTr t none
                         | false => khStrictSetForceOpt khReifyInt pTr t (some (Int.sub (Int.ofNat l0) 32768))
                   let colStepOpt :=
                     match hadPrev with
                     | true => some (rD, cmB, cdB)
                     | false =>
                         let cmT := khBitSet (khVec4096Get cmB t) s
                         let cdT := Nat.add (khVec4096Get cdB t) 1
                         match khReifyNat (Nat.add rD 1),
                               khVec4096SetOpt khPingBigNat cmB t cmT,
                               khVec4096SetOpt khReifyNat cdB t cdT with
                         | some rD', some cmB', some cdB' => some (rD', cmB', cdB')
                         | _, _, _ => none
                   match khStrictSetForceOpt khPingBigNat rTr t (some newPk), pTrOpt, colStepOpt with
                   | some rTr', some pTr', some (rD', cmB', cdB') => x.1 rTr' pTr' rD' cmB' cdB'
                   | _, _, _ => none
               | true =>
                   match hadPrev with
                   | false => x.1 rTr pTr rD cmB cdB
                   | true =>
                       let cmT := khBitClear (khVec4096Get cmB t) s
                       let cdT := Nat.sub (khVec4096Get cdB t) 1
                       match khStrictSetForceOpt khPingBigNat rTr t none,
                             khStrictSetForceOpt khReifyInt pTr t none,
                             khReifyNat (Nat.sub rD 1),
                             khVec4096SetOpt khPingBigNat cmB t cmT,
                             khVec4096SetOpt khReifyNat cdB t cdT with
                       | some rTr', some pTr', some rD', some cmB', some cdB' => x.1 rTr' pTr' rD' cmB' cdB'
                       | _, _, _, _, _ => none) f = res0 := by
    intro idH1V s idS signedDeltaPk xs f rTr0 pTr0 rD0 cmB0 cdB0 res0 hEq
    delta khElimLoopFastV3.deltaStep.gOpStep.tUpdate._f at hEq
    rw [hz64, hChkFn] at hEq
    revert hEq
    cases xs with
    | nil => exact id
    | cons t0 ts0 =>
        dsimp only
        cases chkFn (Nat.sub (Nat.add ((khTrieGetFast rTr0 t0).getD z64) signedDeltaPk) z64) with
        | false => exact id
        | true =>
            dsimp only
            cases Nat.beq (Nat.sub (Nat.add ((khTrieGetFast rTr0 t0).getD z64) signedDeltaPk) z64) z64 with
            | false =>
                dsimp only
                cases khStrictSetForceOpt khPingBigNat rTr0 t0
                    (some (Nat.sub (Nat.add ((khTrieGetFast rTr0 t0).getD z64) signedDeltaPk) z64)) with
                | none => exact id
                | some rTr' =>
                    cases (Nat.beq idS.1 (khVec4096Get idH1V t0).1 && khIntEq idS.2 (khVec4096Get idH1V t0).2) with
                    | false =>
                        dsimp only
                        cases (khTrieGetFast rTr0 t0).isSome with
                        | true => exact id
                        | false =>
                            dsimp only
                            cases khReifyNat (Nat.add rD0 1) <;>
                              cases khVec4096SetOpt khPingBigNat cmB0 t0 (khBitSet (khVec4096Get cmB0 t0) s) <;>
                              cases khVec4096SetOpt khReifyNat cdB0 t0 (Nat.add (khVec4096Get cdB0 t0) 1) <;>
                              exact id
                    | true =>
                        dsimp only
                        cases Nat.beq
                            (Nat.land (Nat.sub (Nat.add ((khTrieGetFast rTr0 t0).getD z64) signedDeltaPk) z64) 65535)
                            32768 with
                        | true =>
                            dsimp only
                            cases khStrictSetForceOpt khReifyInt pTr0 t0 none with
                            | none => exact id
                            | some pTr' =>
                                cases (khTrieGetFast rTr0 t0).isSome with
                                | true => exact id
                                | false =>
                                    dsimp only
                                    cases khReifyNat (Nat.add rD0 1) <;>
                                      cases khVec4096SetOpt khPingBigNat cmB0 t0 (khBitSet (khVec4096Get cmB0 t0) s) <;>
                                      cases khVec4096SetOpt khReifyNat cdB0 t0 (Nat.add (khVec4096Get cdB0 t0) 1) <;>
                                      exact id
                        | false =>
                            dsimp only
                            cases khStrictSetForceOpt khReifyInt pTr0 t0
                                (some (Int.sub (Int.ofNat
                                  (Nat.land (Nat.sub (Nat.add ((khTrieGetFast rTr0 t0).getD z64) signedDeltaPk) z64) 65535))
                                  32768)) with
                            | none => exact id
                            | some pTr' =>
                                cases (khTrieGetFast rTr0 t0).isSome with
                                | true => exact id
                                | false =>
                                    dsimp only
                                    cases khReifyNat (Nat.add rD0 1) <;>
                                      cases khVec4096SetOpt khPingBigNat cmB0 t0 (khBitSet (khVec4096Get cmB0 t0) s) <;>
                                      cases khVec4096SetOpt khReifyNat cdB0 t0 (Nat.add (khVec4096Get cdB0 t0) 1) <;>
                                      exact id
            | true =>
                dsimp only
                cases (khTrieGetFast rTr0 t0).isSome with
                | false => exact id
                | true =>
                    dsimp only
                    cases khStrictSetForceOpt khPingBigNat rTr0 t0 none <;>
                      cases khStrictSetForceOpt khReifyInt pTr0 t0 none <;>
                      cases khReifyNat (Nat.sub rD0 1) <;>
                      cases khVec4096SetOpt khPingBigNat cmB0 t0 (khBitClear (khVec4096Get cmB0 t0) s) <;>
                      cases khVec4096SetOpt khReifyNat cdB0 t0 (Nat.sub (khVec4096Get cdB0 t0) 1) <;>
                      exact id
  
  intro hTF hData hTrie hSchur
    oH oH1 nMs sTrieOrder mVec idHVec idH1Vec
    s0 pf4 phi gammas deltas nextCands
    activeMsMask activeM01ByMs gOpVec
    aliveS1 aliveT1 rowNe2 hasPiv2
    rowDeg2 colDeg1 pivRow2 outPk2 colMask1
    aliveS' aliveT' outF2 inT2
    tCache' vCache' compCache
    outPk3 colMask3 rowDeg3 colDeg3 pivRow3 rowNe3 hasPiv3 touchedS
  dsimp only
  intro hHdr hs0 hPf4Ne hPhiRed hPf4Rat hGammasNd hGammas hDeltas
    hValidGOp hCoup2 hCaches1 hDS
  rcases hTF with ⟨hCanEmpty, hCanSet, _, hCan2Set, hGetSet, hGetSet2, _, _, _, _, hToListSpec, _, _, hIntEq, _⟩
  rcases hData with
    ⟨_, hRNat, hRInt, _, hRTrie, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, hV4096Set,
     hGetFast, hGet2Fast, _, hStrictSet, _, hTrieExt, _, _, _, hBitSetClear,
     _, _, hZeroEqWord, hZeroLane, _, _, hWordS16, _, hUnpackSpec, hExtractSpec,
     _⟩
  rcases hTrie with ⟨_, hTrieLen, _⟩
  rcases hSchur with ⟨hSchurUnpack, _, hSchurCache, _, hEvalStep, hSchur6⟩
  rcases hValidGOp with ⟨hSumUnpack4, hGOpByMs⟩
  rw [hz64] at hZeroEqWord hZeroLane hUnpackSpec hGammas hDeltas hEvalStep hSchur6 hGOpByMs
  rw [hChkFn] at hSchur6
  unfold KhElimHeaderInv at hHdr
  dsimp only at hHdr
  rcases hHdr with ⟨hnS_le, hnT_le, hnMs_le, _, _, hmVec, hHdrS, hHdrT⟩
  let nS := oH.length
  let nT := oH1.length
  let mTable :=
    (List.range (khInternMatchings oH oH1).1.length).foldl
      (fun tr i => khTrieSet tr i ((khInternMatchings oH oH1).1[i]?)) .empty
  let idH :=
    (List.range nS).foldl
      (fun tr s => khTrieSet tr s ((khInternMatchings oH oH1).2.1[s]?)) .empty
  let idH1 :=
    (List.range nT).foldl
      (fun tr t => khTrieSet tr t ((khInternMatchings oH oH1).2.2[t]?)) .empty
  let midPiv := (khVec4096Get idHVec s0).1
  let midPiv_ref := ((khTrieGet idH s0).getD (0, 0)).1
  let mPiv_ref := (khTrieGet mTable midPiv_ref).getD []
  let negInvPhi := khFracNeg (khFracInv phi)
  have hRNat1 : ∀ n : ℕ, khReifyNat n = some n := fun n => (hRNat n).1
  have hPingNat1 : ∀ n : ℕ, khPingBigNat n = some n := fun n => (hRNat n).2
  have hRInt1 : ∀ z : ℤ, khReifyInt z = some z := fun z => (hRInt z).1
  have hMidPivEq : midPiv = midPiv_ref := congrArg Prod.fst (hHdrS s0 hs0).1
  have hMidPivLt : midPiv < nMs := (hHdrS s0 hs0).2
  have hMidPivRefLt : midPiv_ref < nMs := hMidPivEq ▸ hMidPivLt
  have hmPivRefVec : khVec256Get mVec midPiv_ref = mPiv_ref := hmVec midPiv_ref hMidPivRefLt
  have hMPivEq : khVec256Get mVec midPiv = mPiv_ref := hMidPivEq ▸ hmPivRefVec
  
  have hBitSetLt : ∀ {B mask i : ℕ}, mask < 2 ^ B → i < B → khBitSet mask i < 2 ^ B := by
    intro B mask i hm hi
    let c := khBitSet mask i
    have hAnd : c &&& (2 ^ B - 1) = c := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < B
      · rw [decide_eq_true hj, Bool.and_true]
      · have hBge : B ≤ j := Nat.le_of_not_lt hj
        have hmLt : mask < 2 ^ j :=
          lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hBge)
        have hmBit : mask.testBit j = false := Nat.testBit_lt_two_pow hmLt
        have hji : j ≠ i := Nat.ne_of_gt (lt_of_lt_of_le hi hBge)
        have hcBit : c.testBit j = false := by
          dsimp only [c]
          rw [(hBitSetClear mask i j).1, if_neg hji, hmBit]
        rw [hcBit, Bool.false_and]
    rw [Nat.and_two_pow_sub_one_eq_mod] at hAnd
    change c < 2 ^ B
    rw [← hAnd]
    exact Nat.mod_lt c (Nat.two_pow_pos B)
  have h_get_empty : ∀ {α : Type} (k : ℕ), khTrieGet (.empty : KhNatTrie α) k = none := by
    intro α k
    rw [← hGetFast .empty k]
    rfl
  have h_toList_empty : ∀ {α : Type}, khTrieToList (.empty : KhNatTrie α) = [] := by
    intro α
    cases hL : khTrieToList (.empty : KhNatTrie α) with
    | nil => rfl
    | cons p ps =>
        rcases p with ⟨k, x⟩
        have hMem : (k, x) ∈ khTrieToList (.empty : KhNatTrie α) := by
          rw [hL]; exact List.mem_cons_self
        have hGet := ((hToListSpec (.empty : KhNatTrie α) hCanEmpty).2 k x).mp hMem
        rw [h_get_empty k] at hGet
        cases hGet
  have h_isNil_iff : ∀ {α : Type} (u : KhNatTrie α),
      (khTrieIsNil u = true ↔ u = .empty) ∧ (khTrieIsNil u = false ↔ u ≠ .empty) := by
    intro α u
    cases u <;> simp [khTrieIsNil]
  have h_empty_of_toList_len_zero : ∀ {α : Type} (u : KhNatTrie α),
      IsCanonicalTrie u → (khTrieToList u).length = 0 → u = .empty := by
    intro α u hu hLen
    have hNil : khTrieToList u = [] := by
      cases hL : khTrieToList u with
      | nil => rfl
      | cons _ _ => rw [hL] at hLen; cases hLen
    apply hTrieExt u .empty hu hCanEmpty
    intro x
    rw [h_get_empty x]
    cases hGx : khTrieGet u x with
    | none => rfl
    | some v =>
        have hMem : (x, v) ∈ khTrieToList u := ((hToListSpec u hu).2 x v).mpr hGx
        rw [hNil] at hMem
        cases hMem
  have hBeqLenEqIsNil : ∀ {α : Type} (u : KhNatTrie α),
      IsCanonicalTrie u → Nat.beq (khTrieToList u).length 0 = khTrieIsNil u := by
    intro α u hu
    cases hNil : khTrieIsNil u with
    | true =>
        have huEmp : u = .empty := (h_isNil_iff u).1.mp hNil
        rw [huEmp, h_toList_empty]
        rfl
    | false =>
        have huNe : u ≠ .empty := (h_isNil_iff u).2.mp hNil
        cases hB : Nat.beq (khTrieToList u).length 0 with
        | false => rfl
        | true =>
            exfalso
            exact huNe (h_empty_of_toList_len_zero u hu (Nat.beq_eq.mp hB))
  have h_get2_def : ∀ {α : Type} (u : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ),
      khTrieGet2 u k1 k2 =
        match khTrieGet u k1 with | none => none | some t2 => khTrieGet t2 k2 := by
    intro α u k1 k2
    rw [← hGet2Fast u k1 k2]
    unfold khTrieGet2Fast
    rw [hGetFast u k1]
    cases khTrieGet u k1 with
    | none => rfl
    | some t2 => exact hGetFast t2 k2
  have h_get2_eq_sub : ∀ {α : Type} (u : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ),
      khTrieGet ((khTrieGet u k1).getD .empty) k2 = khTrieGet2 u k1 k2 := by
    intro α u k1 k2
    rw [h_get2_def u k1 k2]
    cases khTrieGet u k1 with
    | none => exact h_get_empty k2
    | some _ => rfl
  have h_sub_can : ∀ {α : Type} (u : KhNatTrie (KhNatTrie α)) (k1 : ℕ),
      IsCanonicalTrie2 u → IsCanonicalTrie ((khTrieGet u k1).getD .empty) := by
    intro α u k1 hu
    cases hG : khTrieGet u k1 with
    | none => exact hCanEmpty
    | some sub => exact (hu.2 k1 sub hG).1
  
  let corrStep1 (midS : ℕ) (mS : KhMatching) (midT : ℕ) (mT : KhMatching) (m01 : ℕ) (v1 : KhFrac)
      (acc : KhNatTrie KhFrac × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
      (p2 : ℕ × KhFrac) :
      KhNatTrie KhFrac × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))) :=
    let step :=
      match khTrieGet5 acc.2 midS m01 midPiv_ref midT p2.1 with
      | some it => (it, acc.2)
      | none =>
          let it := khComposeBasis mS m01 mPiv_ref p2.1 mT
          (it, khTrieSet5 acc.2 midS m01 midPiv_ref midT p2.1 (some it))
    (khAddNatItemsTrie acc.1 step.1 (khFracMul v1 p2.2), step.2)
  let corrFold (midS : ℕ) (mS : KhMatching) (midT : ℕ) (mT : KhMatching)
      (dLc gLc : KhCobLinComb)
      (cC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))) :
      KhNatTrie KhFrac × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))) :=
    dLc.foldl (fun acc1 p1 => gLc.foldl (corrStep1 midS mS midT mT p1.1 p1.2) acc1) (.empty, cC)
  let refGammaStep (s midS : ℕ) (mS : KhMatching) (dLc : KhCobLinComb)
      (st : KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb) ×
            KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
      (gp : ℕ × KhCobLinComb) :
      KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))) :=
    let oA := st.1
    let iA := st.2.1
    let cC := st.2.2
    let t := gp.1
    let gLc := gp.2
    let midT := ((khTrieGet idH1 t).getD (0, 0)).1
    let mT := (khTrieGet mTable midT).getD []
    let ccRes := corrFold midS mS midT mT dLc gLc cC
    let corr := khTrieToList ccRes.1
    if corr.isEmpty then (oA, iA, ccRes.2)
    else
      let curLc := (khTrieGet2 oA s t).getD []
      let curTrie := khAddLinCombTrie .empty curLc khFracOne
      let newLc := khTrieToList (khAddLinCombTrie curTrie corr negInvPhi)
      let valOpt := if newLc.isEmpty then none else some newLc
      (khTrieSet2 oA s t valOpt, khTrieSet2 iA t s valOpt, ccRes.2)
  let refDeltaStepFn
      (st : KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb) ×
            KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))) × List ℕ)
      (dp : ℕ × KhCobLinComb) :
      KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))) × List ℕ :=
    let s := dp.1
    let dLc := dp.2
    let midS := ((khTrieGet idH s).getD (0, 0)).1
    let mS := (khTrieGet mTable midS).getD []
    let gRes :=
      (gammas.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
        (refGammaStep s midS mS dLc) (st.1, st.2.1, st.2.2.1)
    (gRes.1, gRes.2.1, gRes.2.2, s :: st.2.2.2)
  have hRefFoldEq :
      khRefDeltaFold mTable idH idH1 midPiv_ref mPiv_ref negInvPhi
        (gammas.map (fun p => (p.1, khUnpackLcQ4 p.2)))
        (deltas.map (fun p => (p.1, khUnpackLcQ4 p.2)))
        outF2 inT2 compCache nextCands =
      (deltas.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
        refDeltaStepFn (outF2, inT2, compCache, nextCands) := by
    unfold khRefDeltaFold
    refine hFoldEq _ _ _ _ ?_
    rintro ⟨oAcc, iAcc, cCache, tS⟩ ⟨s, dLc⟩
    have hGEq :
        (gammas.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
          (fun (oA, iA, cC) (t, gLc) =>
            let midT := ((khTrieGet idH1 t).getD (0, 0)).1
            let mT := (khTrieGet mTable midT).getD []
            let (corrTrie, cC') := dLc.foldl (fun (tr1, cc1) (m01, v1) =>
              gLc.foldl (fun (tr2, cc2) (m12, v2) =>
                let (items, cc3) := match khTrieGet5 cc2 ((khTrieGet idH s).getD (0, 0)).1 m01 midPiv_ref midT m12 with
                  | some it => (it, cc2)
                  | none =>
                      let it := khComposeBasis ((khTrieGet mTable ((khTrieGet idH s).getD (0, 0)).1).getD []) m01 mPiv_ref m12 mT
                      (it, khTrieSet5 cc2 ((khTrieGet idH s).getD (0, 0)).1 m01 midPiv_ref midT m12 (some it))
                (khAddNatItemsTrie tr2 items (khFracMul v1 v2), cc3)) (tr1, cc1)) (.empty, cC)
            let corr := khTrieToList corrTrie
            if corr.isEmpty then (oA, iA, cC')
            else
              let curLc := (khTrieGet2 oA s t).getD []
              let curTrie := khAddLinCombTrie .empty curLc khFracOne
              let newLc := khTrieToList (khAddLinCombTrie curTrie corr negInvPhi)
              let valOpt := if newLc.isEmpty then none else some newLc
              (khTrieSet2 oA s t valOpt, khTrieSet2 iA t s valOpt, cC'))
          (oAcc, iAcc, cCache) =
        (gammas.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
          (refGammaStep s ((khTrieGet idH s).getD (0, 0)).1
            ((khTrieGet mTable ((khTrieGet idH s).getD (0, 0)).1).getD []) dLc)
          (oAcc, iAcc, cCache) := by
      refine hFoldEq _ _ _ _ ?_
      rintro ⟨oA, iA, cC⟩ ⟨t, gLc⟩
      have hInnerFoldEq :
          dLc.foldl (fun (tr1, cc1) (m01, v1) =>
            gLc.foldl (fun (tr2, cc2) (m12, v2) =>
              let (items, cc3) := match khTrieGet5 cc2 ((khTrieGet idH s).getD (0, 0)).1 m01 midPiv_ref ((khTrieGet idH1 t).getD (0, 0)).1 m12 with
                | some it => (it, cc2)
                | none =>
                    let it := khComposeBasis ((khTrieGet mTable ((khTrieGet idH s).getD (0, 0)).1).getD []) m01 mPiv_ref m12 ((khTrieGet mTable ((khTrieGet idH1 t).getD (0, 0)).1).getD [])
                    (it, khTrieSet5 cc2 ((khTrieGet idH s).getD (0, 0)).1 m01 midPiv_ref ((khTrieGet idH1 t).getD (0, 0)).1 m12 (some it))
              (khAddNatItemsTrie tr2 items (khFracMul v1 v2), cc3)) (tr1, cc1)) (.empty, cC) =
          corrFold ((khTrieGet idH s).getD (0, 0)).1
            ((khTrieGet mTable ((khTrieGet idH s).getD (0, 0)).1).getD [])
            ((khTrieGet idH1 t).getD (0, 0)).1
            ((khTrieGet mTable ((khTrieGet idH1 t).getD (0, 0)).1).getD []) dLc gLc cC := by
        refine hFoldEq _ _ _ _ ?_
        rintro ⟨tr1, cc1⟩ ⟨m01, v1⟩
        refine hFoldEq _ _ _ _ ?_
        rintro ⟨tr2, cc2⟩ ⟨m12, v2⟩
        cases khTrieGet5 cc2 ((khTrieGet idH s).getD (0, 0)).1 m01 midPiv_ref ((khTrieGet idH1 t).getD (0, 0)).1 m12 <;> rfl
      change (let gInner := dLc.foldl (fun (tr1, cc1) (m01, v1) =>
                gLc.foldl (fun (tr2, cc2) (m12, v2) =>
                  let (items, cc3) := match khTrieGet5 cc2 ((khTrieGet idH s).getD (0, 0)).1 m01 midPiv_ref ((khTrieGet idH1 t).getD (0, 0)).1 m12 with
                    | some it => (it, cc2)
                    | none =>
                        let it := khComposeBasis ((khTrieGet mTable ((khTrieGet idH s).getD (0, 0)).1).getD []) m01 mPiv_ref m12 ((khTrieGet mTable ((khTrieGet idH1 t).getD (0, 0)).1).getD [])
                        (it, khTrieSet5 cc2 ((khTrieGet idH s).getD (0, 0)).1 m01 midPiv_ref ((khTrieGet idH1 t).getD (0, 0)).1 m12 (some it))
                  (khAddNatItemsTrie tr2 items (khFracMul v1 v2), cc3)) (tr1, cc1)) (.empty, cC)
              let corr := khTrieToList gInner.1
              if corr.isEmpty then (oA, iA, gInner.2)
              else
                let curLc := (khTrieGet2 oA s t).getD []
                let curTrie := khAddLinCombTrie .empty curLc khFracOne
                let newLc := khTrieToList (khAddLinCombTrie curTrie corr negInvPhi)
                let valOpt := if newLc.isEmpty then none else some newLc
                (khTrieSet2 oA s t valOpt, khTrieSet2 iA t s valOpt, gInner.2)) = _
      rw [hInnerFoldEq]
    change (let gRes := (gammas.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
              (fun (oA, iA, cC) (t, gLc) =>
                let midT := ((khTrieGet idH1 t).getD (0, 0)).1
                let mT := (khTrieGet mTable midT).getD []
                let (corrTrie, cC') := dLc.foldl (fun (tr1, cc1) (m01, v1) =>
                  gLc.foldl (fun (tr2, cc2) (m12, v2) =>
                    let (items, cc3) := match khTrieGet5 cc2 ((khTrieGet idH s).getD (0, 0)).1 m01 midPiv_ref midT m12 with
                      | some it => (it, cc2)
                      | none =>
                          let it := khComposeBasis ((khTrieGet mTable ((khTrieGet idH s).getD (0, 0)).1).getD []) m01 mPiv_ref m12 mT
                          (it, khTrieSet5 cc2 ((khTrieGet idH s).getD (0, 0)).1 m01 midPiv_ref midT m12 (some it))
                    (khAddNatItemsTrie tr2 items (khFracMul v1 v2), cc3)) (tr1, cc1)) (.empty, cC)
                let corr := khTrieToList corrTrie
                if corr.isEmpty then (oA, iA, cC')
                else
                  let curLc := (khTrieGet2 oA s t).getD []
                  let curTrie := khAddLinCombTrie .empty curLc khFracOne
                  let newLc := khTrieToList (khAddLinCombTrie curTrie corr negInvPhi)
                  let valOpt := if newLc.isEmpty then none else some newLc
                  (khTrieSet2 oA s t valOpt, khTrieSet2 iA t s valOpt, cC'))
              (oAcc, iAcc, cCache)
            (gRes.1, gRes.2.1, gRes.2.2, s :: tS)) = _
    rw [hGEq]
  have hCorrCacheFold :
      ∀ (midS : ℕ) (mS : KhMatching) (midT : ℕ) (mT : KhMatching)
        (dLc gLc : KhCobLinComb)
        (cC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))),
        midS < nMs →
        mS = khVec256Get mVec midS →
        midT < nMs →
        mT = khVec256Get mVec midT →
        KhElimCachesValid nMs mVec tCache' vCache' cC →
        (corrFold midS mS midT mT dLc gLc cC).1 = khRefCorrTrie mS mPiv_ref mT dLc gLc ∧
        KhElimCachesValid nMs mVec tCache' vCache' (corrFold midS mS midT mT dLc gLc cC).2 := by
    intro midS mS midT mT dLc gLc cC hMidS hmS hMidT hmT hCv0
    have hInner : ∀ (m01 : ℕ) (v1 : KhFrac) (gs : KhCobLinComb)
        (tr2 : KhNatTrie KhFrac)
        (cc2 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))),
        KhElimCachesValid nMs mVec tCache' vCache' cc2 →
        (gs.foldl (corrStep1 midS mS midT mT m01 v1) (tr2, cc2)).1 =
          gs.foldl (fun tr (m12, v2) =>
            khAddNatItemsTrie tr (khComposeBasis mS m01 mPiv_ref m12 mT) (khFracMul v1 v2)) tr2 ∧
        KhElimCachesValid nMs mVec tCache' vCache'
          (gs.foldl (corrStep1 midS mS midT mT m01 v1) (tr2, cc2)).2 := by
      intro m01 v1 gs
      induction gs with
      | nil =>
          intro tr2 cc2 hCv
          exact ⟨rfl, hCv⟩
      | cons gPair gsRest ih =>
          rcases gPair with ⟨m12, v2⟩
          intro tr2 cc2 hCv
          dsimp only [List.foldl, corrStep1]
          cases hHit : khTrieGet5 cc2 midS m01 midPiv_ref midT m12 with
          | some it =>
              dsimp only
              have hItEq := hCv.2.2.2.2 midS hMidS m01 midPiv_ref hMidPivRefLt midT hMidT m12 it hHit
              rw [← hmS, hmPivRefVec, ← hmT] at hItEq
              rw [hItEq]
              exact ih _ cc2 hCv
          | none =>
              dsimp only
              have hCvNext :=
                (hSchurCache nMs mVec tCache' vCache' cc2 hnMs_le hCv).2.2
                  midS hMidS m01 midPiv_ref hMidPivRefLt midT hMidT m12
              dsimp only at hCvNext
              rw [← hmS, hmPivRefVec, ← hmT] at hCvNext
              exact ih _ _ hCvNext
    have hOuter : ∀ (ds : KhCobLinComb)
        (tr1 : KhNatTrie KhFrac)
        (cc1 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))),
        KhElimCachesValid nMs mVec tCache' vCache' cc1 →
        (ds.foldl (fun acc1 p1 => gLc.foldl (corrStep1 midS mS midT mT p1.1 p1.2) acc1) (tr1, cc1)).1 =
          ds.foldl (fun tr (m01, v1) =>
            gLc.foldl (fun tr2 (m12, v2) =>
              khAddNatItemsTrie tr2 (khComposeBasis mS m01 mPiv_ref m12 mT) (khFracMul v1 v2)) tr) tr1 ∧
        KhElimCachesValid nMs mVec tCache' vCache'
          (ds.foldl (fun acc1 p1 => gLc.foldl (corrStep1 midS mS midT mT p1.1 p1.2) acc1) (tr1, cc1)).2 := by
      intro ds
      induction ds with
      | nil =>
          intro tr1 cc1 hCv
          exact ⟨rfl, hCv⟩
      | cons dPair dsRest ih =>
          rcases dPair with ⟨m01, v1⟩
          intro tr1 cc1 hCv
          rw [List.foldl_cons, List.foldl_cons]
          obtain ⟨hTrEq, hCvMid⟩ := hInner m01 v1 gLc tr1 cc1 hCv
          rcases hMidEq : gLc.foldl (corrStep1 midS mS midT mT m01 v1) (tr1, cc1) with ⟨trMid, ccMid⟩
          rw [hMidEq] at hTrEq hCvMid
          dsimp only at hTrEq hCvMid ⊢
          rw [← hTrEq]
          exact ih trMid ccMid hCvMid
    exact hOuter dLc .empty cC hCv0
  have hOneGammaStep :
      ∀ (s : ℕ) (dLc : KhCobLinComb)
        (oA iA : KhNatTrie (KhNatTrie KhCobLinComb))
        (cC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
        (t : ℕ) (gLc : KhCobLinComb),
        s < nS →
        t < nT →
        IsCanonicalTrie2 oA →
        IsCanonicalTrie2 iA →
        (∀ s' t', khTrieGet2 iA t' s' = khTrieGet2 oA s' t') →
        KhElimCachesValid nMs mVec tCache' vCache' cC →
        let midS := ((khTrieGet idH s).getD (0, 0)).1
        let mS := (khTrieGet mTable midS).getD []
        let midT := ((khTrieGet idH1 t).getD (0, 0)).1
        let mT := (khTrieGet mTable midT).getD []
        let res := refGammaStep s midS mS dLc (oA, iA, cC) (t, gLc)
        IsCanonicalTrie2 res.1 ∧
        IsCanonicalTrie2 res.2.1 ∧
        (∀ s' t', khTrieGet2 res.2.1 t' s' = khTrieGet2 res.1 s' t') ∧
        KhElimCachesValid nMs mVec tCache' vCache' res.2.2 ∧
        (∀ s' t', khTrieGet2 res.1 s' t' =
          if s' = s ∧ t' = t then khRefUpdatedEntry mS mPiv_ref mT phi dLc gLc (khTrieGet2 oA s t)
          else khTrieGet2 oA s' t') := by
    intro s dLc oA iA cC t gLc hs ht hCanO hCanI hSym hCv
    dsimp only [refGammaStep]
    let midS := ((khTrieGet idH s).getD (0, 0)).1
    let mS := (khTrieGet mTable midS).getD []
    let midT := ((khTrieGet idH1 t).getD (0, 0)).1
    let mT := (khTrieGet mTable midT).getD []
    have hMidSLt : midS < nMs := by
      have hEq : (khVec4096Get idHVec s).1 = midS := congrArg Prod.fst (hHdrS s hs).1
      exact hEq ▸ (hHdrS s hs).2
    have hmSVec : mS = khVec256Get mVec midS := (hmVec midS hMidSLt).symm
    have hMidTLt : midT < nMs := by
      have hEq : (khVec4096Get idH1Vec t).1 = midT := congrArg Prod.fst (hHdrT t ht).2.1
      exact hEq ▸ (hHdrT t ht).2.2
    have hmTVec : mT = khVec256Get mVec midT := (hmVec midT hMidTLt).symm
    obtain ⟨hCorrEq, hCv'⟩ :=
      hCorrCacheFold midS mS midT mT dLc gLc cC hMidSLt hmSVec hMidTLt hmTVec hCv
    rw [hCorrEq]
    cases hEmp : (khTrieToList (khRefCorrTrie mS mPiv_ref mT dLc gLc)).isEmpty with
    | true =>
        simp only [↓reduceIte]
        have hUpdSelf :
            khRefUpdatedEntry mS mPiv_ref mT phi dLc gLc (khTrieGet2 oA s t) = khTrieGet2 oA s t := by
          unfold khRefUpdatedEntry
          dsimp only
          rw [hEmp]
          simp only [↓reduceIte]
        refine ⟨hCanO, hCanI, hSym, hCv', ?_⟩
        intro s' t'
        rw [hUpdSelf]
        by_cases hst : s' = s ∧ t' = t
        · rcases hst with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩]
        · rw [if_neg hst]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let valOpt := khRefUpdatedEntry mS mPiv_ref mT phi dLc gLc (khTrieGet2 oA s t)
        have hValDef :
            (let curLc := (khTrieGet2 oA s t).getD []
             let curTrie := khAddLinCombTrie .empty curLc khFracOne
             let newLc := khTrieToList (khAddLinCombTrie curTrie
               (khTrieToList (khRefCorrTrie mS mPiv_ref mT dLc gLc)) negInvPhi)
             if newLc.isEmpty then none else some newLc) = valOpt := by
          dsimp only [valOpt, khRefUpdatedEntry, negInvPhi]
          rw [hEmp]
          simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hValDef]
        refine ⟨hCan2Set oA s t valOpt hCanO, hCan2Set iA t s valOpt hCanI, ?_, hCv', ?_⟩
        · intro s' t'
          rw [hGetSet2 iA t s valOpt t' s', hGetSet2 oA s t valOpt s' t', hSym s' t']
          by_cases hs' : s' = s <;> by_cases ht' : t' = t <;> simp [hs', ht']
        · intro s' t'
          exact hGetSet2 oA s t valOpt s' t'
  have hRefRowSpec :
      ∀ (s : ℕ) (dLc : KhCobLinComb)
        (oAcc iAcc : KhNatTrie (KhNatTrie KhCobLinComb))
        (cCache : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
        (gs : List (ℕ × ℕ)),
        s < nS →
        IsCanonicalTrie2 oAcc →
        IsCanonicalTrie2 iAcc →
        (∀ s' t', khTrieGet2 iAcc t' s' = khTrieGet2 oAcc s' t') →
        KhElimCachesValid nMs mVec tCache' vCache' cCache →
        (gs.map Prod.fst).Nodup →
        (∀ t gPk, (t, gPk) ∈ gs → t < nT) →
        let midS := ((khTrieGet idH s).getD (0, 0)).1
        let mS := (khTrieGet mTable midS).getD []
        let res :=
          (gs.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
            (refGammaStep s midS mS dLc) (oAcc, iAcc, cCache)
        IsCanonicalTrie2 res.1 ∧
        IsCanonicalTrie2 res.2.1 ∧
        (∀ s' t', khTrieGet2 res.2.1 t' s' = khTrieGet2 res.1 s' t') ∧
        KhElimCachesValid nMs mVec tCache' vCache' res.2.2 ∧
        (∀ s' t', s' ≠ s ∨ t' ∉ gs.map Prod.fst → khTrieGet2 res.1 s' t' = khTrieGet2 oAcc s' t') ∧
        (∀ t gPk, (t, gPk) ∈ gs →
          khTrieGet2 res.1 s t =
            khRefUpdatedEntry mS mPiv_ref ((khTrieGet mTable ((khTrieGet idH1 t).getD (0, 0)).1).getD [])
              phi dLc (khUnpackLcQ4 gPk) (khTrieGet2 oAcc s t)) := by
    intro s dLc oAcc iAcc cCache gs hs hCanO hCanI hSym hCv
    induction gs using List.reverseRecOn with
    | nil =>
        intro _ _
        dsimp only [List.map, List.foldl]
        exact ⟨hCanO, hCanI, hSym, hCv, fun _ _ _ => rfl, fun _ _ h => False.elim (List.not_mem_nil h)⟩
    | append_singleton init lastPair ih =>
        rcases lastPair with ⟨t1, gPk1⟩
        intro hNd hGsLt
        rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append] at hNd
        rcases hNd with ⟨hNdInit, _, hDisj⟩
        have ht1NotInit : t1 ∉ init.map Prod.fst :=
          fun hIn => hDisj t1 hIn t1 List.mem_cons_self rfl
        have hInitLt : ∀ t gPk, (t, gPk) ∈ init → t < nT :=
          fun t gPk hm => hGsLt t gPk (List.mem_append_left _ hm)
        have ht1Lt : t1 < nT :=
          hGsLt t1 gPk1 (List.mem_append_right _ List.mem_cons_self)
        obtain ⟨hCanOMid, hCanIMid, hSymMid, hCvMid, hUnchMid, hHitMid⟩ := ih hNdInit hInitLt
        dsimp only
        rw [List.map_append, List.map_cons, List.map_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
        let midS := ((khTrieGet idH s).getD (0, 0)).1
        let mS := (khTrieGet mTable midS).getD []
        let resMid :=
          (init.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
            (refGammaStep s midS mS dLc) (oAcc, iAcc, cCache)
        obtain ⟨hCanOFin, hCanIFin, hSymFin, hCvFin, hStepGet⟩ :=
          hOneGammaStep s dLc resMid.1 resMid.2.1 resMid.2.2 t1 (khUnpackLcQ4 gPk1)
            hs ht1Lt hCanOMid hCanIMid hSymMid hCvMid
        have hMidAtT1 : khTrieGet2 resMid.1 s t1 = khTrieGet2 oAcc s t1 :=
          hUnchMid s t1 (Or.inr ht1NotInit)
        refine ⟨hCanOFin, hCanIFin, hSymFin, hCvFin, ?_, ?_⟩
        · intro s' t' hOut
          rw [hStepGet s' t']
          have hNotEq : ¬(s' = s ∧ t' = t1) := by
            rintro ⟨rfl, rfl⟩
            rcases hOut with hNe | hNotMem
            · exact hNe rfl
            · apply hNotMem
              rw [List.map_append]
              exact List.mem_append_right _ List.mem_cons_self
          rw [if_neg hNotEq]
          apply hUnchMid s' t'
          rcases hOut with hNe | hNotMem
          · exact Or.inl hNe
          · right
            intro hInInit
            apply hNotMem
            rw [List.map_append]
            exact List.mem_append_left _ hInInit
        · intro t gPk hMem
          rw [hStepGet s t]
          rcases List.mem_append.mp hMem with hInInit | hInSing
          · have htInFst : t ∈ init.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hInInit
            have htNe1 : t ≠ t1 := fun hEq => ht1NotInit (hEq ▸ htInFst)
            rw [if_neg (fun h : s = s ∧ t = t1 => htNe1 h.2)]
            exact hHitMid t gPk hInInit
          · rcases List.mem_cons.mp hInSing with hEq | hNil
            · injection hEq with htEq hgEq
              subst htEq; subst hgEq
              rw [if_pos ⟨rfl, rfl⟩, hMidAtT1]
            · exact False.elim (List.not_mem_nil hNil)
  
  have hSingleRowSpec :
      ∀ (s dPk : ℕ)
        (oV : KhVec4096 (KhNatTrie ℕ)) (cmV rdV cdV : KhVec4096 ℕ)
        (prV : KhVec4096 (KhNatTrie ℤ)) (rneM hpM : ℕ)
        (oAcc iAcc : KhNatTrie (KhNatTrie KhCobLinComb))
        (cCache : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
        (sRowFinal : KhNatTrie ℕ) (sPivFinal : KhNatTrie ℤ) (sDegFinal : ℕ)
        (cmV' cdV' : KhVec4096 ℕ),
        (s, dPk) ∈ deltas →
        KhElimCoupled nS nT idHVec idH1Vec aliveS1 aliveT1 rneM hpM
          rdV cdV prV oV cmV aliveS' aliveT' oAcc iAcc →
        KhElimCachesValid nMs mVec tCache' vCache' cCache →
        let msId := (khVec4096Get idHVec s).1
        khV3GOpStep idH1Vec (khIntNonneg pf4) pf4.natAbs s (khVec4096Get idHVec s)
          (khExtractLanes dPk) (khVec256Get gOpVec msId)
          (khVec4096Get oV s) (khVec4096Get prV s) (khVec4096Get rdV s) cmV cdV =
          some (sRowFinal, sPivFinal, sDegFinal, cmV', cdV') →
        let rneNext := if Nat.beq sDegFinal 0 then khBitClear rneM s else khBitSet rneM s
        let hpNext := if khTrieIsNil sPivFinal then khBitClear hpM s else khBitSet hpM s
        let oV' := khVec4096Set khReifyTrie oV s sRowFinal
        let prV' := khVec4096Set khReifyTrie prV s sPivFinal
        let rdV' := khVec4096Set khReifyNat rdV s sDegFinal
        let midS := ((khTrieGet idH s).getD (0, 0)).1
        let mS_ref := (khTrieGet mTable midS).getD []
        let gRes :=
          (gammas.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
            (refGammaStep s midS mS_ref (khUnpackLcQ4 dPk)) (oAcc, iAcc, cCache)
        KhElimCoupled nS nT idHVec idH1Vec aliveS1 aliveT1 rneNext hpNext
          rdV' cdV' prV' oV' cmV' aliveS' aliveT' gRes.1 gRes.2.1 ∧
        KhElimCachesValid nMs mVec tCache' vCache' gRes.2.2 := by
    intro s dPk oV cmV rdV cdV prV rneM hpM oAcc iAcc cCache
      sRowFinal sPivFinal sDegFinal cmV' cdV'
      hMemD hCoup hCv
    dsimp only
    intro hGSFinal
    obtain ⟨hs, hAliveS_s, hValidD, _, hActMs, hActM01⟩ := hDeltas s dPk hMemD
    have hs4096 : s < 4096 := Nat.lt_of_lt_of_le hs hnS_le
    rcases hCoup with
      ⟨_, _, hCanAliveS, hCanAliveT, hCan2O, hCan2I,
       hASLt, hATLt, hRNeLt, hHpLt, hBitS, hBitT, hSym, hEdgeBounds, hRowCoup, hColCoup⟩
    let msId := (khVec4096Get idHVec s).1
    let midS := ((khTrieGet idH s).getD (0, 0)).1
    let mS_v3 := khVec256Get mVec msId
    let mS_ref := (khTrieGet mTable midS).getD []
    let mPiv_v3 := khVec256Get mVec midPiv
    let m01Mask := khVec256Get activeM01ByMs msId
    let msGOps := khVec256Get gOpVec msId
    let dLanes := khExtractLanes dPk
    let dLc := khUnpackLcQ4 dPk
    have hMsIdEq : msId = midS := congrArg Prod.fst (hHdrS s hs).1
    have hMsIdLt : msId < nMs := (hHdrS s hs).2
    have hmSEq : mS_v3 = mS_ref := by
      dsimp only [mS_v3, mS_ref]
      rw [hMsIdEq]
      exact hmVec midS (hMsIdEq ▸ hMsIdLt)
    have hmSEqRaw :
        (khTrieGet mTable ((khTrieGet idH s).getD (0, 0)).1).getD [] = mS_v3 :=
      hmSEq.symm
    have hMPivV3Eq : mPiv_ref = mPiv_v3 := hMPivEq.symm
    
    obtain ⟨hCan2O', hCan2I', hSym', hCv', hRefUnch, hRefHit⟩ :=
      hRefRowSpec s dLc oAcc iAcc cCache gammas hs hCan2O hCan2I hSym hCv
        hGammasNd (fun t gPk hm => (hGammas t gPk hm).1)
    let gRes :=
      (gammas.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
        (refGammaStep s midS mS_ref dLc) (oAcc, iAcc, cCache)
    let oAcc' := gRes.1
    let iAcc' := gRes.2.1
    
    have hDLcActive : ∀ m01 v1, (m01, v1) ∈ dLc →
        m01 < 64 ∧ m01Mask.testBit m01 = true := by
      intro m01 v1 hInD
      obtain ⟨hm01, hInLanes, _⟩ := hSchurUnpack dPk hValidD m01 v1 hInD
      exact ⟨hm01, hActM01 m01 (khLaneS16 dPk m01) hInLanes⟩
    have hGOpMs := hGOpByMs msId hActMs
    dsimp only at hGOpMs
    rcases hGOpMs with ⟨_, hFlatNd, hGroupSpec, hOmittedSpec⟩
    have hOmittedUnchanged : ∀ t gPk, (t, gPk) ∈ gammas → t ∉ msGOps.flatMap Prod.snd →
        ∀ oldOpt,
          khRefUpdatedEntry mS_ref mPiv_ref ((khTrieGet mTable ((khTrieGet idH1 t).getD (0, 0)).1).getD [])
            phi dLc (khUnpackLcQ4 gPk) oldOpt = oldOpt := by
      intro t gPk hInG htNotFlat oldOpt
      obtain ⟨htLt, _, hValidG, _⟩ := hGammas t gPk hInG
      let mtId := (khVec4096Get idH1Vec t).1
      let mT_v3 := khVec256Get mVec mtId
      let gLc := khUnpackLcQ4 gPk
      have hMtIdEq : mtId = ((khTrieGet idH1 t).getD (0, 0)).1 :=
        congrArg Prod.fst (hHdrT t htLt).2.1
      have hmTEq : mT_v3 = (khTrieGet mTable ((khTrieGet idH1 t).getD (0, 0)).1).getD [] := by
        dsimp only [mT_v3]
        rw [hMtIdEq]
        exact hmVec _ (hMtIdEq ▸ (hHdrT t htLt).2.2)
      have hOmT := hOmittedSpec t gPk hInG
      have hSuppOmit : ∀ m01 v1, (m01, v1) ∈ dLc → ∀ m12 v2, (m12, v2) ∈ gLc →
          ∀ m wt, (m, wt) ∈ khComposeBasis mS_v3 m01 mPiv_v3 m12 mT_v3 → wt ≠ 0 → m < 64 := by
        intro m01 v1 hInD
        obtain ⟨hm01, hBit⟩ := hDLcActive m01 v1 hInD
        exact hOmT.1 m01 hm01 hBit
      have hSchurOmit :=
        hSchur6 mS_v3 mPiv_v3 mT_v3 phi pf4 dPk gPk hPhiRed hPf4Ne hPf4Rat hValidD hValidG hSuppOmit
      have hEvalZero : ∀ m < 64,
          evalCobLc (khTrieToList (khRefCorrTrie mS_v3 mPiv_v3 mT_v3 dLc gLc)) m = 0 := by
        intro m hm
        rw [hSchurOmit.1 m hm]
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨⟨m01, v1⟩, hInD, rfl⟩
        obtain ⟨hm01, hBit⟩ := hDLcActive m01 v1 hInD
        have hRow0 : khGammaRowRat mS_v3 mPiv_v3 mT_v3 gLc m01 m = 0 :=
          hOmT.2 htNotFlat m01 hm01 hBit m hm
        dsimp only
        rw [hRow0, mul_zero]
      rw [← hmSEq, ← hMPivEq, ← hmTEq]
      exact hSchurOmit.2.1 hEvalZero oldOpt
    have hFindDLane : ∀ m01 < 64,
        (dLanes.find? (fun p => Nat.beq p.1 m01) = none → khLaneS16 dPk m01 = 0) ∧
        (∀ k v4_1, dLanes.find? (fun p => Nat.beq p.1 m01) = some (k, v4_1) →
          v4_1 = khLaneS16 dPk m01) := by
      intro m01 hm01
      obtain ⟨_, hMemDSpec⟩ := hExtractSpec dPk hValidD
      refine ⟨?_, ?_⟩
      · intro hNone
        by_contra hNe
        have hIn : (m01, khLaneS16 dPk m01) ∈ dLanes :=
          (hMemDSpec m01 (khLaneS16 dPk m01)).mpr ⟨hm01, hNe, rfl⟩
        have hFalse := List.find?_eq_none.mp hNone (m01, khLaneS16 dPk m01) hIn
        exact hFalse (Nat.beq_eq.mpr rfl)
      · intro k v4_1 hSome
        have hIn : (k, v4_1) ∈ dLanes := List.mem_of_find?_eq_some hSome
        have hkEq : k = m01 :=
          Nat.beq_eq.mp (List.find?_some (p := fun p : ℕ × ℤ => Nat.beq p.1 m01) hSome)
        rw [← hkEq]
        exact ((hMemDSpec k v4_1).mp hIn).2.2
    have hActiveGroupBridge :
        ∀ (m01List : List (ℕ × ℕ × ℕ)) (tList : List ℕ) (acc16 cDevOut : ℕ),
          (m01List, tList) ∈ msGOps →
          khV3EvalAcc16 dLanes m01List z64 0 = some (acc16, cDevOut) →
          (acc16 = z64 → ∀ t ∈ tList, khTrieGet2 oAcc' s t = khTrieGet2 oAcc s t) ∧
          (acc16 ≠ z64 →
            ∀ signedDeltaPk : ℕ,
              khDivNegPf4Aux (khIntNonneg pf4) pf4.natAbs 64 (Nat.xor acc16 z64) acc16 0 z64 =
                some signedDeltaPk →
              (signedDeltaPk = z64 → ∀ t ∈ tList, khTrieGet2 oAcc' s t = khTrieGet2 oAcc s t) ∧
              (signedDeltaPk ≠ z64 →
                ∃ mtId gPk,
                  mtId < nMs ∧ IsValidQ4Word gPk ∧
                  (∀ t ∈ tList, (t, gPk) ∈ gammas ∧ (khVec4096Get idH1Vec t).1 = mtId) ∧
                  let mT_v3 := khVec256Get mVec mtId
                  let gLc := khUnpackLcQ4 gPk
                  ∀ (oldPkOpt : Option ℕ) (oldOpt : Option KhCobLinComb),
                    (∀ pk0, oldPkOpt = some pk0 →
                      IsValidQ4Word pk0 ∧ pk0 ≠ z64 ∧ oldOpt = some (khUnpackLcQ4 pk0)) →
                    (oldPkOpt = none → oldOpt = none) →
                    let newPk := Nat.sub (Nat.add (oldPkOpt.getD z64) signedDeltaPk) z64
                    chkFn newPk = true →
                    IsValidQ4Word newPk ∧
                    (newPk = z64 → khRefUpdatedEntry mS_v3 mPiv_v3 mT_v3 phi dLc gLc oldOpt = none) ∧
                    (newPk ≠ z64 →
                      IsCanonicalCobLc (khUnpackLcQ4 newPk) ∧
                      khRefUpdatedEntry mS_v3 mPiv_v3 mT_v3 phi dLc gLc oldOpt =
                        some (khUnpackLcQ4 newPk)))) := by
      intro m01List tList acc16 cDevOut hMemGrp hEARun
      obtain ⟨mtId, gPk, hMtIdLt, hValidG, _, hTListMem, hM01Nd, hM01Items, hM01Cover⟩ :=
        hGroupSpec m01List tList hMemGrp
      let mT_v3 := khVec256Get mVec mtId
      let gLc := khUnpackLcQ4 gPk
      have hEvalAccInv :
          ∀ (mSub : List (ℕ × ℕ × ℕ)) (a16 cDev : ℕ) (aF0 : ℕ → ℤ) (accOut cDevFin : ℕ),
            (∀ m01 gw gDev, (m01, gw, gDev) ∈ mSub →
              m01 < 64 ∧ gDev ≤ 16000 ∧
              ∃ gF : ℕ → ℤ, gw = khWord64OfS16 gF ∧
                ∀ m < 64, (gF m).natAbs ≤ gDev ∧
                  (gF m : ℚ) = 4 * khGammaRowRat mS_v3 mPiv_v3 mT_v3 gLc m01 m) →
            a16 = khWord64OfS16 aF0 →
            cDev ≤ 30000 →
            (∀ m < 64, (aF0 m).natAbs ≤ cDev) →
            khV3EvalAcc16 dLanes mSub a16 cDev = some (accOut, cDevFin) →
            cDevFin ≤ 30000 ∧
            ∃ aF : ℕ → ℤ,
              accOut = khWord64OfS16 aF ∧
              ∀ m < 64,
                (aF m).natAbs ≤ cDevFin ∧
                (aF m : ℚ) = (aF0 m : ℚ) +
                  ((mSub.map Prod.fst).map (fun k =>
                    (khLaneS16 dPk k : ℚ) * (4 * khGammaRowRat mS_v3 mPiv_v3 mT_v3 gLc k m))).sum := by
        intro mSub
        induction mSub with
        | nil =>
            intro a16 cDev aF0 accOut cDevFin _ ha16 hcDev haF0 hRun
            unfold khV3EvalAcc16 at hRun
            cases hRun
            refine ⟨hcDev, aF0, ha16, ?_⟩
            intro m hm
            refine ⟨haF0 m hm, ?_⟩
            simp only [List.map_nil, List.sum_nil, add_zero]
        | cons entry mRest ih =>
            rcases entry with ⟨m01, gw, gDev⟩
            intro a16 cDev aF0 accOut cDevFin hSubItems ha16 hcDev haF0 hRun
            obtain ⟨hm01, _, gF, hgwEq, hgFSpec⟩ := hSubItems m01 gw gDev List.mem_cons_self
            have hRestItems := fun k w d hm => hSubItems k w d (List.mem_cons_of_mem _ hm)
            unfold khV3EvalAcc16 at hRun
            rw [hz64] at hRun
            dsimp only at hRun
            cases hFind : dLanes.find? (fun p => Nat.beq p.1 m01) with
            | none =>
                rw [hFind] at hRun
                dsimp only at hRun
                have hLane0 : khLaneS16 dPk m01 = 0 := (hFindDLane m01 hm01).1 hFind
                obtain ⟨hcFin, aF, hAccEq, haFSpec⟩ :=
                  ih a16 cDev aF0 accOut cDevFin hRestItems ha16 hcDev haF0 hRun
                refine ⟨hcFin, aF, hAccEq, ?_⟩
                intro m hm
                obtain ⟨hAbs, hSumEq⟩ := haFSpec m hm
                refine ⟨hAbs, ?_⟩
                simp only [List.map_cons, List.sum_cons]
                rw [hLane0, hIntZeroMul, zero_add]
                exact hSumEq
            | some kv =>
                rcases kv with ⟨kFound, v4_1⟩
                rw [hFind] at hRun
                dsimp only at hRun
                have hv4Eq : v4_1 = khLaneS16 dPk m01 := (hFindDLane m01 hm01).2 kFound v4_1 hFind
                obtain ⟨cDev', hcDev'Def⟩ : ∃ x : ℕ,
                    Nat.add cDev (Nat.mul v4_1.natAbs gDev) = x := ⟨_, rfl⟩
                rw [hcDev'Def] at hRun
                cases hBle : Nat.ble cDev' 30000 with
                | false =>
                    rw [hBle] at hRun
                    dsimp only at hRun
                    cases hRun
                | true =>
                    rw [hBle] at hRun
                    dsimp only at hRun
                    have hcDev'Le : cDev' ≤ 30000 := Nat.ble_eq.mp hBle
                    have hStepApp :=
                      hEvalStep aF0 gF cDev gDev v4_1 haF0
                        (fun m hm => (hgFSpec m hm).1) (hcDev'Def ▸ hcDev'Le)
                    dsimp only at hStepApp
                    rcases hStepApp with ⟨aF1, ha16'Word, haF1Spec⟩
                    have hContEA : ∀ a16' : ℕ,
                        a16' = khWord64OfS16 aF1 →
                        khV3EvalAcc16 dLanes mRest a16' cDev' = some (accOut, cDevFin) →
                        cDevFin ≤ 30000 ∧
                        ∃ aF : ℕ → ℤ,
                          accOut = khWord64OfS16 aF ∧
                          ∀ m < 64,
                            (aF m).natAbs ≤ cDevFin ∧
                            (aF m : ℚ) = (aF0 m : ℚ) +
                              ((((m01, gw, gDev) :: mRest).map Prod.fst).map (fun k =>
                                (khLaneS16 dPk k : ℚ) * (4 * khGammaRowRat mS_v3 mPiv_v3 mT_v3 gLc k m))).sum := by
                      intro a16' ha16'EqWord hRunNext
                      obtain ⟨hcFin, aF, hAccEq, haFSpec⟩ :=
                        ih a16' cDev' aF1 accOut cDevFin hRestItems ha16'EqWord hcDev'Le
                          (fun m hm => hcDev'Def ▸ (haF1Spec m hm).1) hRunNext
                      refine ⟨hcFin, aF, hAccEq, ?_⟩
                      intro m hm
                      obtain ⟨hAbs, hSumEq⟩ := haFSpec m hm
                      refine ⟨hAbs, ?_⟩
                      rw [hSumEq, (haF1Spec m hm).2, hv4Eq, (hgFSpec m hm).2]
                      simp only [List.map_cons, List.sum_cons, add_assoc]
                    cases hPos1 : khIntNonneg v4_1 with
                    | true =>
                        rw [hPos1] at hRun
                        dsimp only at hRun
                        obtain ⟨a16', ha16'Def⟩ : ∃ x : ℕ,
                            Nat.sub (Nat.add a16 (Nat.mul v4_1.natAbs gw)) (Nat.mul v4_1.natAbs z64) = x := ⟨_, rfl⟩
                        rw [ha16'Def, hPingNat1 a16', hRNat1 cDev'] at hRun
                        dsimp only at hRun
                        simp only [hPos1, ↓reduceIte, ← ha16, ← hgwEq, ha16'Def] at ha16'Word
                        exact hContEA a16' ha16'Word hRun
                    | false =>
                        rw [hPos1] at hRun
                        dsimp only at hRun
                        obtain ⟨a16', ha16'Def⟩ : ∃ x : ℕ,
                            Nat.sub (Nat.add a16 (Nat.mul v4_1.natAbs z64)) (Nat.mul v4_1.natAbs gw) = x := ⟨_, rfl⟩
                        rw [ha16'Def, hPingNat1 a16', hRNat1 cDev'] at hRun
                        dsimp only at hRun
                        simp only [hPos1, Bool.false_eq_true, ↓reduceIte, ← ha16, ← hgwEq, ha16'Def] at ha16'Word
                        exact hContEA a16' ha16'Word hRun
      obtain ⟨hcDevFinLe, aF, hAccWord, haFSpec⟩ :=
        hEvalAccInv m01List z64 0 (fun _ => 0) acc16 cDevOut
          hM01Items hZeroEqWord (Nat.zero_le _) (fun _ _ => Nat.le_refl 0) hEARun
      have haFBnd : ∀ m < 64, -30000 ≤ aF m ∧ aF m ≤ 30000 :=
        fun m hm => hIntBoundOfNatAbs (aF m) cDevOut (haFSpec m hm).1 hcDevFinLe
      have hSuppGrp : ∀ m01 v1, (m01, v1) ∈ dLc → ∀ m12 v2, (m12, v2) ∈ gLc →
          ∀ m wt, (m, wt) ∈ khComposeBasis mS_v3 m01 mPiv_v3 m12 mT_v3 → wt ≠ 0 → m < 64 := by
        intro m01 v1 hInD
        obtain ⟨hm01, hBit⟩ := hDLcActive m01 v1 hInD
        exact (hM01Cover m01 hm01 hBit).1
      have hSchurGrp :=
        hSchur6 mS_v3 mPiv_v3 mT_v3 phi pf4 dPk gPk hPhiRed hPf4Ne hPf4Rat hValidD hValidG hSuppGrp
      have haF16Corr : ∀ m < 64,
          (aF m : ℚ) = 16 * evalCobLc (khTrieToList (khRefCorrTrie mS_v3 mPiv_v3 mT_v3 dLc gLc)) m := by
        intro m hm
        let H : ℕ → ℚ := fun k => khGammaRowRat mS_v3 mPiv_v3 mT_v3 gLc k m
        have hSumFin :
            ((m01List.map Prod.fst).map (fun k => (khLaneS16 dPk k : ℚ) * (4 * H k))).sum =
              ∑ k ∈ Finset.range 64, (khLaneS16 dPk k : ℚ) * (4 * H k) := by
          rw [← List.sum_toFinset (fun k => (khLaneS16 dPk k : ℚ) * (4 * H k)) hM01Nd]
          apply Finset.sum_subset
          · intro k hk
            rw [List.mem_toFinset, List.mem_map] at hk
            rcases hk with ⟨⟨k', gw, gDev⟩, hIn, rfl⟩
            exact Finset.mem_range.mpr (hM01Items k' gw gDev hIn).1
          · intro k hk hNotIn
            have hk64 : k < 64 := Finset.mem_range.mp hk
            have hkNotList : k ∉ m01List.map Prod.fst :=
              fun hIn => hNotIn (List.mem_toFinset.mpr hIn)
            cases hBit : m01Mask.testBit k with
            | false =>
                have hLane0 : khLaneS16 dPk k = 0 := by
                  by_contra hNe
                  have hInLanes : (k, khLaneS16 dPk k) ∈ dLanes :=
                    ((hExtractSpec dPk hValidD).2 k (khLaneS16 dPk k)).mpr ⟨hk64, hNe, rfl⟩
                  have hBitTrue := hActM01 k (khLaneS16 dPk k) hInLanes
                  rw [hBit] at hBitTrue
                  cases hBitTrue
                rw [hLane0, hIntZeroMul]
            | true =>
                have hHk0 : H k = 0 := (hM01Cover k hk64 hBit).2 hkNotList m hm
                dsimp only [H] at hHk0 ⊢
                rw [hHk0, mul_zero, mul_zero]
        have hMapEq :
            dLc.map (fun (m01, v1) => khFracToRat v1 * H m01) =
              dLc.map (fun p => khFracToRat p.2 * H p.1) := by
          apply List.map_congr_left
          rintro ⟨m01, v1⟩ _
          rfl
        have hRangeEq :
            (∑ k ∈ Finset.range 64, (khLaneS16 dPk k : ℚ) * (4 * H k)) =
              16 * evalCobLc (khTrieToList (khRefCorrTrie mS_v3 mPiv_v3 mT_v3 dLc gLc)) m := by
          have hPull :
              (∑ k ∈ Finset.range 64, (khLaneS16 dPk k : ℚ) * (4 * H k)) =
                4 * ∑ k ∈ Finset.range 64, (khLaneS16 dPk k : ℚ) * H k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun k _ => hMul4Assoc _ _)
          rw [hPull, ← hSumUnpack4 dPk hValidD H, hFourMulFour, hSchurGrp.1 m hm, hMapEq]
        rw [(haFSpec m hm).2, Int.cast_zero, zero_add]
        exact hSumFin.trans hRangeEq
      have hTListAlign : ∀ t ∈ tList,
          khTrieGet2 oAcc' s t =
            khRefUpdatedEntry mS_v3 mPiv_v3 mT_v3 phi dLc gLc (khTrieGet2 oAcc s t) := by
        intro t htIn
        obtain ⟨htInG, htMtId⟩ := hTListMem t htIn
        have htLt : t < nT := (hGammas t gPk htInG).1
        have hMidTEq : ((khTrieGet idH1 t).getD (0, 0)).1 = mtId := by
          rw [← htMtId]
          exact (congrArg Prod.fst (hHdrT t htLt).2.1).symm
        have hmTRefEq :
            (khTrieGet mTable ((khTrieGet idH1 t).getD (0, 0)).1).getD [] = mT_v3 := by
          rw [hMidTEq]
          exact (hmVec mtId hMtIdLt).symm
        rw [hRefHit t gPk htInG, hmSEqRaw, hMPivV3Eq, hmTRefEq]
      refine ⟨?_, ?_⟩
      · intro hAccEqZ t htIn
        have hEvalZero : ∀ m < 64,
            evalCobLc (khTrieToList (khRefCorrTrie mS_v3 mPiv_v3 mT_v3 dLc gLc)) m = 0 := by
          intro m hm
          have hLaneEq : khLaneS16 (khWord64OfS16 aF) m = aF m := (hWordS16 aF haFBnd).2.1 m hm
          have haFm0 : aF m = 0 := by
            rw [← hLaneEq, ← hAccWord, hAccEqZ, hZeroLane m]
          have hQ := haF16Corr m hm
          rw [haFm0, Int.cast_zero] at hQ
          exact hMul16Zero _ hQ
        rw [hTListAlign t htIn, hSchurGrp.2.1 hEvalZero (khTrieGet2 oAcc s t)]
      · intro _ signedDeltaPk hDiv
        have hDivW :
            khDivNegPf4Aux (khIntNonneg pf4) pf4.natAbs 64
              (Nat.xor (khWord64OfS16 aF) z64) (khWord64OfS16 aF) 0 z64 = some signedDeltaPk := by
          rw [← hAccWord]
          exact hDiv
        have hSdBoth := hSchurGrp.2.2 aF signedDeltaPk haFBnd haF16Corr hDivW
        refine ⟨?_, ?_⟩
        · intro hSdEqZ t htIn
          rw [hTListAlign t htIn, hSdBoth.1 hSdEqZ (khTrieGet2 oAcc s t)]
        · intro hSdNeZ
          exact ⟨mtId, gPk, hMtIdLt, hValidG, hTListMem, hSdBoth.2 hSdNeZ⟩
    
    have hColSubSet : ∀ t : ℕ,
        (khTrieGet iAcc' t).getD .empty =
          khTrieSet ((khTrieGet iAcc t).getD .empty) s (khTrieGet2 oAcc' s t) := by
      intro t
      apply hTrieExt _ _ (h_sub_can iAcc' t hCan2I') (hCanSet _ s _ (h_sub_can iAcc t hCan2I))
      intro s'
      rw [h_get2_eq_sub iAcc' t s', hSym' s' t, hGetSet _ s _ s']
      by_cases hs' : s' = s
      · subst hs'
        rw [if_pos rfl]
      · rw [if_neg hs', h_get2_eq_sub iAcc t s', hSym s' t, hRefUnch s' t (Or.inl hs')]
    have hColSubUnch : ∀ t : ℕ,
        khTrieGet2 oAcc' s t = khTrieGet2 oAcc s t →
        (khTrieGet iAcc' t).getD .empty = (khTrieGet iAcc t).getD .empty := by
      intro t hEqST
      rw [hColSubSet t, hEqST]
      apply hTrieExt _ _ (hCanSet _ s _ (h_sub_can iAcc t hCan2I)) (h_sub_can iAcc t hCan2I)
      intro s'
      rw [hGetSet _ s _ s']
      by_cases hs' : s' = s
      · rw [hs', if_pos rfl, h_get2_eq_sub iAcc t s, hSym s t]
      · rw [if_neg hs']
    let targetOpt (remTs : List ℕ) (t : ℕ) : Option KhCobLinComb :=
      if t ∈ remTs then khTrieGet2 oAcc s t else khTrieGet2 oAcc' s t
    let cTr_mid (remTs : List ℕ) (t : ℕ) : KhNatTrie KhCobLinComb :=
      if t ∈ remTs then (khTrieGet iAcc t).getD .empty else (khTrieGet iAcc' t).getD .empty
    let MidRowInv (remTs : List ℕ)
        (rTr : KhNatTrie ℕ) (pTr : KhNatTrie ℤ) (rD : ℕ) (cmB cdB : KhVec4096 ℕ) : Prop :=
      remTs.Nodup ∧
      IsCanonicalTrie rTr ∧
      IsCanonicalTrie pTr ∧
      (∀ t : ℕ,
        (∀ pk : ℕ, khTrieGet rTr t = some pk →
          t < nT ∧ IsValidQ4Word pk ∧ pk ≠ z64 ∧
          targetOpt remTs t = some (khUnpackLcQ4 pk)) ∧
        (∀ lc : KhCobLinComb, targetOpt remTs t = some lc →
          ∃ pk : ℕ, khTrieGet rTr t = some pk ∧ khUnpackLcQ4 pk = lc)) ∧
      (∀ t : ℕ, ∀ pf : ℤ,
        khTrieGet pTr t = some pf ↔
          ∃ pk : ℕ, khTrieGet rTr t = some pk ∧
            khVec4096Get idHVec s = khVec4096Get idH1Vec t ∧
            pf = khLaneS16 pk 0 ∧ pf ≠ 0) ∧
      rD = (khTrieToList rTr).length ∧
      (∀ t < nT,
        khVec4096Get cmB t < 2 ^ nS ∧
        (∀ s' : ℕ, (khVec4096Get cmB t).testBit s' =
          (decide (s' < nS) &&
            (if s' = s then khTrieGet rTr t else khTrieGet (khVec4096Get oV s') t).isSome)) ∧
        khVec4096Get cdB t = (khTrieToList (cTr_mid remTs t)).length)
    have hMidShiftUnch :
        ∀ (ts remSuffix : List ℕ)
          (rTr : KhNatTrie ℕ) (pTr : KhNatTrie ℤ) (rD : ℕ) (cmB cdB : KhVec4096 ℕ),
          (∀ t ∈ ts, khTrieGet2 oAcc' s t = khTrieGet2 oAcc s t) →
          MidRowInv (ts ++ remSuffix) rTr pTr rD cmB cdB →
          MidRowInv remSuffix rTr pTr rD cmB cdB := by
      intro ts remSuffix rTr pTr rD cmB cdB hTsUnch hMid
      rcases hMid with ⟨hNd, hCanR, hCanP, hTarget, hPiv, hrD, hCols⟩
      have hNdSuf : remSuffix.Nodup := (List.nodup_append.mp hNd).2.1
      have hTargetEq : ∀ t : ℕ, targetOpt (ts ++ remSuffix) t = targetOpt remSuffix t := by
        intro t
        dsimp only [targetOpt]
        by_cases hRem : t ∈ remSuffix
        · rw [if_pos (List.mem_append_right _ hRem), if_pos hRem]
        · rw [if_neg hRem]
          by_cases hInTs : t ∈ ts
          · rw [if_pos (List.mem_append_left _ hInTs)]
            exact (hTsUnch t hInTs).symm
          · have hNotApp : t ∉ ts ++ remSuffix := by
              rw [List.mem_append]; exact not_or.mpr ⟨hInTs, hRem⟩
            rw [if_neg hNotApp]
      have hCTrEq : ∀ t : ℕ, cTr_mid (ts ++ remSuffix) t = cTr_mid remSuffix t := by
        intro t
        dsimp only [cTr_mid]
        by_cases hRem : t ∈ remSuffix
        · rw [if_pos (List.mem_append_right _ hRem), if_pos hRem]
        · rw [if_neg hRem]
          by_cases hInTs : t ∈ ts
          · rw [if_pos (List.mem_append_left _ hInTs)]
            exact (hColSubUnch t (hTsUnch t hInTs)).symm
          · have hNotApp : t ∉ ts ++ remSuffix := by
              rw [List.mem_append]; exact not_or.mpr ⟨hInTs, hRem⟩
            rw [if_neg hNotApp]
      refine ⟨hNdSuf, hCanR, hCanP, ?_, hPiv, hrD, ?_⟩
      · intro t
        rw [← hTargetEq t]
        exact hTarget t
      · intro t ht
        rw [← hCTrEq t]
        exact hCols t ht
    have hTUpdateSpec :
        ∀ (mtId gPk signedDeltaPk : ℕ) (remSuffix ts : List ℕ)
          (rTr : KhNatTrie ℕ) (pTr : KhNatTrie ℤ) (rD : ℕ) (cmB cdB : KhVec4096 ℕ)
          (rTrOut : KhNatTrie ℕ) (pTrOut : KhNatTrie ℤ) (rDOut : ℕ) (cmBOut cdBOut : KhVec4096 ℕ),
          mtId < nMs →
          (∀ t ∈ ts, (t, gPk) ∈ gammas ∧ (khVec4096Get idH1Vec t).1 = mtId) →
          (let mT_v3 := khVec256Get mVec mtId
           let gLc := khUnpackLcQ4 gPk
           ∀ (oldPkOpt : Option ℕ) (oldOpt : Option KhCobLinComb),
             (∀ pk0, oldPkOpt = some pk0 →
               IsValidQ4Word pk0 ∧ pk0 ≠ z64 ∧ oldOpt = some (khUnpackLcQ4 pk0)) →
             (oldPkOpt = none → oldOpt = none) →
             let newPk := Nat.sub (Nat.add (oldPkOpt.getD z64) signedDeltaPk) z64
             chkFn newPk = true →
             IsValidQ4Word newPk ∧
             (newPk = z64 → khRefUpdatedEntry mS_v3 mPiv_v3 mT_v3 phi dLc gLc oldOpt = none) ∧
             (newPk ≠ z64 →
               IsCanonicalCobLc (khUnpackLcQ4 newPk) ∧
               khRefUpdatedEntry mS_v3 mPiv_v3 mT_v3 phi dLc gLc oldOpt =
                 some (khUnpackLcQ4 newPk))) →
          MidRowInv (ts ++ remSuffix) rTr pTr rD cmB cdB →
          khV3TUpdate idH1Vec s (khVec4096Get idHVec s) signedDeltaPk ts rTr pTr rD cmB cdB =
            some (rTrOut, pTrOut, rDOut, cmBOut, cdBOut) →
          MidRowInv remSuffix rTrOut pTrOut rDOut cmBOut cdBOut := by
      intro mtId gPk signedDeltaPk remSuffix ts
      induction ts with
      | nil =>
          intro rTr pTr rD cmB cdB rTrOut pTrOut rDOut cmBOut cdBOut _ _ _ hMid hTURaw
          rw [hTUNil] at hTURaw
          cases hTURaw
          exact hMid
      | cons t tsRest ih =>
          intro rTr pTr rD cmB cdB rTrOut pTrOut rDOut cmBOut cdBOut
            hMtIdLt hTsMem hSdSpec hMid hTURaw
          let remCur := (t :: tsRest) ++ remSuffix
          let remNext := tsRest ++ remSuffix
          obtain ⟨htInG, htMtId⟩ := hTsMem t List.mem_cons_self
          have hTsRestMem := fun t' hm => hTsMem t' (List.mem_cons_of_mem _ hm)
          have htLt : t < nT := (hGammas t gPk htInG).1
          have ht4096 : t < 4096 := Nat.lt_of_lt_of_le htLt hnT_le
          have hMidCopy := hMid
          rcases hMid with ⟨hNdCur, hCanR, hCanP, hTargetR, hPivR, hrDEq, hCols⟩
          have hNdCons : (t :: remNext).Nodup := hNdCur
          rw [List.nodup_cons] at hNdCons
          obtain ⟨htNotNext, hNdNext⟩ := hNdCons
          have hTargetCurT : targetOpt remCur t = khTrieGet2 oAcc s t := by
            dsimp only [targetOpt, remCur]
            exact if_pos List.mem_cons_self
          have hTargetNextT : targetOpt remNext t = khTrieGet2 oAcc' s t := by
            dsimp only [targetOpt]
            exact if_neg htNotNext
          have hTargetOther : ∀ t', t' ≠ t → targetOpt remNext t' = targetOpt remCur t' := by
            intro t' ht'
            dsimp only [targetOpt, remCur, remNext]
            simp only [List.cons_append, List.mem_cons, ht', false_or]
          have hCTrCurT : cTr_mid remCur t = (khTrieGet iAcc t).getD .empty := by
            dsimp only [cTr_mid, remCur]
            exact if_pos List.mem_cons_self
          have hCTrNextT : cTr_mid remNext t =
              khTrieSet ((khTrieGet iAcc t).getD .empty) s (khTrieGet2 oAcc' s t) := by
            dsimp only [cTr_mid]
            rw [if_neg htNotNext]
            exact hColSubSet t
          have hCTrOther : ∀ t', t' ≠ t → cTr_mid remNext t' = cTr_mid remCur t' := by
            intro t' ht'
            dsimp only [cTr_mid, remCur, remNext]
            simp only [List.cons_append, List.mem_cons, ht', false_or]
          have hCurSubIsSome :
              (khTrieGet ((khTrieGet iAcc t).getD .empty) s).isSome = (khTrieGet rTr t).isSome := by
            rw [h_get2_eq_sub iAcc t s, hSym s t, ← hTargetCurT]
            cases hR : khTrieGet rTr t with
            | some pk0 =>
                rw [((hTargetR t).1 pk0 hR).2.2.2]
                rfl
            | none =>
                cases hT : targetOpt remCur t with
                | none => rfl
                | some lc =>
                    exfalso
                    obtain ⟨pk0, hPk0, _⟩ := (hTargetR t).2 lc hT
                    rw [hR] at hPk0
                    cases hPk0
          have hOAcc'ST :
              khTrieGet2 oAcc' s t =
                khRefUpdatedEntry mS_v3 mPiv_v3 (khVec256Get mVec mtId) phi dLc
                  (khUnpackLcQ4 gPk) (khTrieGet2 oAcc s t) := by
            have hMidTEq : ((khTrieGet idH1 t).getD (0, 0)).1 = mtId := by
              rw [← htMtId]
              exact (congrArg Prod.fst (hHdrT t htLt).2.1).symm
            rw [hRefHit t gPk htInG, hmSEqRaw, hMPivV3Eq, hMidTEq, ← hmVec mtId hMtIdLt]
          
          have hRecTU : ∀ xs,
              khV3TUpdate idH1Vec s (khVec4096Get idHVec s) signedDeltaPk xs =
                @List.brecOn ℕ (fun _ => _) xs
                  (khElimLoopFastV3.deltaStep.gOpStep.tUpdate._f
                    idH1Vec s (khVec4096Get idHVec s) signedDeltaPk) := by
            intro xs
            funext rTr0 pTr0 rD0 cmB0 cdB0
            delta khV3TUpdate khElimLoopFastV3.deltaStep.gOpStep.tUpdate
            rfl
          obtain ⟨restB, hStepTU⟩ := hBrecConsEq hRecTU t tsRest
          have hTU0 :
              khElimLoopFastV3.deltaStep.gOpStep.tUpdate._f
                idH1Vec s (khVec4096Get idHVec s) signedDeltaPk
                (t :: tsRest) ⟨khV3TUpdate idH1Vec s (khVec4096Get idHVec s) signedDeltaPk tsRest, restB⟩
                rTr pTr rD cmB cdB =
              some (rTrOut, pTrOut, rDOut, cmBOut, cdBOut) := by
            rw [← hStepTU]
            exact hTURaw
          have hTU :=
            hSafeF idH1Vec s (khVec4096Get idHVec s) signedDeltaPk (t :: tsRest)
              ⟨khV3TUpdate idH1Vec s (khVec4096Get idHVec s) signedDeltaPk tsRest, restB⟩
              rTr pTr rD cmB cdB _ hTU0
          clear hTURaw hStepTU hTU0
          dsimp only at hTU
          rw [hGetFast rTr t] at hTU
          obtain ⟨newPk, hNewPkDef⟩ : ∃ x : ℕ,
              Nat.sub (Nat.add ((khTrieGet rTr t).getD z64) signedDeltaPk) z64 = x := ⟨_, rfl⟩
          rw [hNewPkDef] at hTU
          cases hChk : chkFn newPk with
          | false =>
              rw [hChk] at hTU
              dsimp only at hTU
              cases hTU
          | true =>
              rw [hChk] at hTU
              dsimp only at hTU
              have hOldSome : ∀ pk0, khTrieGet rTr t = some pk0 →
                  IsValidQ4Word pk0 ∧ pk0 ≠ z64 ∧ khTrieGet2 oAcc s t = some (khUnpackLcQ4 pk0) := by
                intro pk0 hPk0
                obtain ⟨_, hV, hNe, hTgt⟩ := (hTargetR t).1 pk0 hPk0
                rw [hTargetCurT] at hTgt
                exact ⟨hV, hNe, hTgt⟩
              have hOldNone : khTrieGet rTr t = none → khTrieGet2 oAcc s t = none := by
                intro hNone
                cases hO : khTrieGet2 oAcc s t with
                | none => rfl
                | some lc =>
                    exfalso
                    have hTgt : targetOpt remCur t = some lc := hTargetCurT.trans hO
                    obtain ⟨pk0, hPk0, _⟩ := (hTargetR t).2 lc hTgt
                    rw [hNone] at hPk0
                    cases hPk0
              have hNewSpec :=
                hSdSpec (khTrieGet rTr t) (khTrieGet2 oAcc s t) hOldSome hOldNone (hNewPkDef ▸ hChk)
              rw [hNewPkDef] at hNewSpec
              rcases hNewSpec with ⟨hValidNew, hZeroUpd, hNonzeroUpd⟩
              cases hNewBeq : Nat.beq newPk z64 with
              | false =>
                  rw [hNewBeq] at hTU
                  dsimp only at hTU
                  have hNewNeZ : newPk ≠ z64 := (hNatBeqIff newPk z64).2.mp hNewBeq
                  obtain ⟨_, hUpdSome⟩ := hNonzeroUpd hNewNeZ
                  have hOAcc'Some : khTrieGet2 oAcc' s t = some (khUnpackLcQ4 newPk) :=
                    hOAcc'ST.trans hUpdSome
                  rw [(hStrictSet khPingBigNat hPingNat1 rTr t (some newPk)).1] at hTU
                  let rTr1 := khTrieSet rTr t (some newPk)
                  let cmTIns := khBitSet (khVec4096Get cmB t) s
                  let cdTIns := Nat.add (khVec4096Get cdB t) 1
                  have hAfterNonzeroStep :
                      ∀ (pTr1 : KhNatTrie ℤ) (rD1 : ℕ) (cmB1 cdB1 : KhVec4096 ℕ),
                        IsCanonicalTrie pTr1 →
                        (∀ t' pf,
                          khTrieGet pTr1 t' = some pf ↔
                            ∃ pk, khTrieGet rTr1 t' = some pk ∧
                              khVec4096Get idHVec s = khVec4096Get idH1Vec t' ∧
                              pf = khLaneS16 pk 0 ∧ pf ≠ 0) →
                        rD1 = (khTrieToList rTr1).length →
                        (∀ t' < nT,
                          khVec4096Get cmB1 t' < 2 ^ nS ∧
                          (∀ s' : ℕ, (khVec4096Get cmB1 t').testBit s' =
                            (decide (s' < nS) &&
                              (if s' = s then khTrieGet rTr1 t' else khTrieGet (khVec4096Get oV s') t').isSome)) ∧
                          khVec4096Get cdB1 t' = (khTrieToList (cTr_mid remNext t')).length) →
                        khV3TUpdate idH1Vec s (khVec4096Get idHVec s) signedDeltaPk tsRest
                          rTr1 pTr1 rD1 cmB1 cdB1 = some (rTrOut, pTrOut, rDOut, cmBOut, cdBOut) →
                        MidRowInv remSuffix rTrOut pTrOut rDOut cmBOut cdBOut := by
                    intro pTr1 rD1 cmB1 cdB1 hCanP1 hPiv1 hrD1Eq hCols1 hTUNext
                    have hMidNext : MidRowInv remNext rTr1 pTr1 rD1 cmB1 cdB1 := by
                      refine ⟨hNdNext, hCanSet rTr t (some newPk) hCanR, hCanP1, ?_, hPiv1, hrD1Eq, hCols1⟩
                      intro t'
                      dsimp only [rTr1]
                      rw [hGetSet rTr t (some newPk) t']
                      by_cases htt : t' = t
                      · subst htt
                        rw [if_pos rfl, hTargetNextT, hOAcc'Some]
                        refine ⟨?_, ?_⟩
                        · intro pk hPk
                          injection hPk with hPkEq
                          subst hPkEq
                          exact ⟨htLt, hValidNew, hNewNeZ, rfl⟩
                        · intro lc hLc
                          injection hLc with hLcEq
                          exact ⟨newPk, rfl, hLcEq⟩
                      · rw [if_neg htt, hTargetOther t' htt]
                        exact hTargetR t'
                    exact ih rTr1 pTr1 rD1 cmB1 cdB1 rTrOut pTrOut rDOut cmBOut cdBOut
                      hMtIdLt hTsRestMem hSdSpec hMidNext hTUNext
                  have hColKeep : (khTrieGet rTr t).isSome = true →
                      rD = (khTrieToList rTr1).length ∧
                      ∀ t' < nT,
                        khVec4096Get cmB t' < 2 ^ nS ∧
                        (∀ s' : ℕ, (khVec4096Get cmB t').testBit s' =
                          (decide (s' < nS) &&
                            (if s' = s then khTrieGet rTr1 t' else khTrieGet (khVec4096Get oV s') t').isSome)) ∧
                        khVec4096Get cdB t' = (khTrieToList (cTr_mid remNext t')).length := by
                    intro hHad
                    refine ⟨?_, ?_⟩
                    · rw [hrDEq]
                      exact ((hTrieLen rTr t hCanR).2.1 hHad newPk).symm
                    · intro t' ht'
                      obtain ⟨hCmLt, hCmBit, hCdLen⟩ := hCols t' ht'
                      refine ⟨hCmLt, ?_, ?_⟩
                      · intro s'
                        rw [hCmBit s']
                        by_cases hs' : s' = s
                        · subst hs'
                          simp only [↓reduceIte]
                          dsimp only [rTr1]
                          rw [hGetSet rTr t (some newPk) t']
                          by_cases htt : t' = t
                          · subst htt
                            rw [if_pos rfl, hHad]
                            rfl
                          · rw [if_neg htt]
                        · simp only [hs', ↓reduceIte]
                      · by_cases htt : t' = t
                        · subst htt
                          rw [hCdLen, hCTrCurT, hCTrNextT, hOAcc'Some]
                          have hSubSome : (khTrieGet ((khTrieGet iAcc t').getD .empty) s).isSome = true :=
                            hCurSubIsSome.trans hHad
                          exact ((hTrieLen _ s (h_sub_can iAcc t' hCan2I)).2.1 hSubSome _).symm
                        · rw [hCTrOther t' htt]
                          exact hCdLen
                  have hColIns : (khTrieGet rTr t).isSome = false →
                      Nat.add rD 1 = (khTrieToList rTr1).length ∧
                      ∀ t' < nT,
                        khVec4096Get (khVec4096Set khPingBigNat cmB t cmTIns) t' < 2 ^ nS ∧
                        (∀ s' : ℕ, (khVec4096Get (khVec4096Set khPingBigNat cmB t cmTIns) t').testBit s' =
                          (decide (s' < nS) &&
                            (if s' = s then khTrieGet rTr1 t' else khTrieGet (khVec4096Get oV s') t').isSome)) ∧
                        khVec4096Get (khVec4096Set khReifyNat cdB t cdTIns) t' =
                          (khTrieToList (cTr_mid remNext t')).length := by
                    intro hHad
                    have hRNone : khTrieGet rTr t = none := by
                      cases hG : khTrieGet rTr t with
                      | none => rfl
                      | some _ => rw [hG] at hHad; cases hHad
                    refine ⟨?_, ?_⟩
                    · change rD + 1 = (khTrieToList rTr1).length
                      rw [hrDEq]
                      exact ((hTrieLen rTr t hCanR).1 hRNone newPk).symm
                    · intro t' ht'
                      have ht'4096 : t' < 4096 := Nat.lt_of_lt_of_le ht' hnT_le
                      rw [(hV4096Set khPingBigNat hPingNat1 cmB t cmTIns).2 ht4096 t' ht'4096,
                          (hV4096Set khReifyNat hRNat1 cdB t cdTIns).2 ht4096 t' ht'4096]
                      by_cases htt : t' = t
                      · subst htt
                        rw [if_pos rfl, if_pos rfl]
                        obtain ⟨hCmLt, hCmBit, hCdLen⟩ := hCols t' ht'
                        refine ⟨hBitSetLt hCmLt hs, ?_, ?_⟩
                        · intro s'
                          dsimp only [cmTIns, rTr1]
                          rw [(hBitSetClear (khVec4096Get cmB t') s s').1]
                          by_cases hs' : s' = s
                          · subst hs'
                            rw [if_pos rfl, if_pos rfl, hGetSet rTr t' (some newPk) t',
                                if_pos rfl, decide_eq_true hs]
                            rfl
                          · rw [if_neg hs', if_neg hs', hCmBit s', if_neg hs']
                        · dsimp only [cdTIns]
                          change khVec4096Get cdB t' + 1 = _
                          rw [hCdLen, hCTrCurT, hCTrNextT, hOAcc'Some]
                          have hSubNone : khTrieGet ((khTrieGet iAcc t').getD .empty) s = none := by
                            rw [h_get2_eq_sub iAcc t' s, hSym s t']
                            exact hOldNone hRNone
                          exact ((hTrieLen _ s (h_sub_can iAcc t' hCan2I)).1 hSubNone _).symm
                      · rw [if_neg htt, if_neg htt, hCTrOther t' htt]
                        obtain ⟨hCmLt, hCmBit, hCdLen⟩ := hCols t' ht'
                        refine ⟨hCmLt, ?_, hCdLen⟩
                        intro s'
                        rw [hCmBit s']
                        by_cases hs' : s' = s
                        · subst hs'
                          simp only [↓reduceIte]
                          dsimp only [rTr1]
                          rw [hGetSet rTr t (some newPk) t', if_neg htt]
                        · simp only [hs', ↓reduceIte]
                  cases hIdB : (Nat.beq (khVec4096Get idHVec s).1 (khVec4096Get idH1Vec t).1 &&
                      khIntEq (khVec4096Get idHVec s).2 (khVec4096Get idH1Vec t).2) with
                  | false =>
                      rw [hIdB] at hTU
                      dsimp only at hTU
                      have hIdNe : khVec4096Get idHVec s ≠ khVec4096Get idH1Vec t := by
                        intro hEq
                        have hTrue :
                            (Nat.beq (khVec4096Get idHVec s).1 (khVec4096Get idH1Vec t).1 &&
                              khIntEq (khVec4096Get idHVec s).2 (khVec4096Get idH1Vec t).2) = true := by
                          rw [Bool.and_eq_true, Nat.beq_eq, hIntEq]
                          exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
                        rw [hIdB] at hTrue
                        cases hTrue
                      have hPivKeep : ∀ t' pf,
                          khTrieGet pTr t' = some pf ↔
                            ∃ pk, khTrieGet rTr1 t' = some pk ∧
                              khVec4096Get idHVec s = khVec4096Get idH1Vec t' ∧
                              pf = khLaneS16 pk 0 ∧ pf ≠ 0 := by
                        intro t' pf
                        dsimp only [rTr1]
                        rw [hGetSet rTr t (some newPk) t']
                        by_cases ht' : t' = t
                        · subst ht'
                          rw [if_pos rfl]
                          constructor
                          · intro hP
                            exfalso
                            obtain ⟨_, _, hEqId, _⟩ := (hPivR t' pf).mp hP
                            exact hIdNe hEqId
                          · rintro ⟨_, _, hEqId, _⟩
                            exact False.elim (hIdNe hEqId)
                        · rw [if_neg ht']
                          exact hPivR t' pf
                      cases hHad : (khTrieGet rTr t).isSome with
                      | true =>
                          rw [hHad] at hTU
                          dsimp only at hTU
                          obtain ⟨hrD1, hCols1⟩ := hColKeep hHad
                          exact hAfterNonzeroStep pTr rD cmB cdB hCanP hPivKeep hrD1 hCols1 hTU
                      | false =>
                          rw [hHad] at hTU
                          dsimp only at hTU
                          rw [hRNat1 (Nat.add rD 1),
                              (hV4096Set khPingBigNat hPingNat1 cmB t cmTIns).1,
                              (hV4096Set khReifyNat hRNat1 cdB t cdTIns).1] at hTU
                          dsimp only at hTU
                          obtain ⟨hrD1, hCols1⟩ := hColIns hHad
                          exact hAfterNonzeroStep pTr _ _ _ hCanP hPivKeep hrD1 hCols1 hTU
                  | true =>
                      rw [hIdB] at hTU
                      dsimp only at hTU
                      have ⟨hB1, hB2⟩ := (Bool.and_eq_true _ _).mp hIdB
                      have hIdEq : khVec4096Get idHVec s = khVec4096Get idH1Vec t :=
                        Prod.ext (Nat.beq_eq.mp hB1) ((hIntEq _ _).mp hB2)
                      cases hL0 : Nat.beq (Nat.land newPk 65535) 32768 with
                      | true =>
                          rw [hL0] at hTU
                          dsimp only at hTU
                          rw [(hStrictSet khReifyInt hRInt1 pTr t none).1] at hTU
                          have hLane0Zero : khLaneS16 newPk 0 = 0 := by
                            rw [← hL0EqLane0 newPk]
                            exact (hBeq32768Iff _).mp hL0
                          have hPivClear : ∀ t' pf,
                              khTrieGet (khTrieSet pTr t none) t' = some pf ↔
                                ∃ pk, khTrieGet rTr1 t' = some pk ∧
                                  khVec4096Get idHVec s = khVec4096Get idH1Vec t' ∧
                                  pf = khLaneS16 pk 0 ∧ pf ≠ 0 := by
                            intro t' pf
                            dsimp only [rTr1]
                            rw [hGetSet pTr t none t', hGetSet rTr t (some newPk) t']
                            by_cases ht' : t' = t
                            · subst ht'
                              rw [if_pos rfl, if_pos rfl]
                              constructor
                              · intro hNone; cases hNone
                              · rintro ⟨pk, hPk, _, rfl, hNe0⟩
                                injection hPk with hPkEq
                                subst hPkEq
                                exact False.elim (hNe0 hLane0Zero)
                            · rw [if_neg ht', if_neg ht']
                              exact hPivR t' pf
                          cases hHad : (khTrieGet rTr t).isSome with
                          | true =>
                              rw [hHad] at hTU
                              dsimp only at hTU
                              obtain ⟨hrD1, hCols1⟩ := hColKeep hHad
                              exact hAfterNonzeroStep _ rD cmB cdB
                                (hCanSet pTr t none hCanP) hPivClear hrD1 hCols1 hTU
                          | false =>
                              rw [hHad] at hTU
                              dsimp only at hTU
                              rw [hRNat1 (Nat.add rD 1),
                                  (hV4096Set khPingBigNat hPingNat1 cmB t cmTIns).1,
                                  (hV4096Set khReifyNat hRNat1 cdB t cdTIns).1] at hTU
                              dsimp only at hTU
                              obtain ⟨hrD1, hCols1⟩ := hColIns hHad
                              exact hAfterNonzeroStep _ _ _ _
                                (hCanSet pTr t none hCanP) hPivClear hrD1 hCols1 hTU
                      | false =>
                          rw [hL0] at hTU
                          dsimp only at hTU
                          rw [(hStrictSet khReifyInt hRInt1 pTr t _).1, hL0EqLane0 newPk] at hTU
                          have hLane0Ne : khLaneS16 newPk 0 ≠ 0 := by
                            intro hZ
                            rw [← hL0EqLane0 newPk] at hZ
                            have hT := (hBeq32768Iff _).mpr hZ
                            rw [hL0] at hT
                            cases hT
                          have hPivSet : ∀ t' pf,
                              khTrieGet (khTrieSet pTr t (some (khLaneS16 newPk 0))) t' = some pf ↔
                                ∃ pk, khTrieGet rTr1 t' = some pk ∧
                                  khVec4096Get idHVec s = khVec4096Get idH1Vec t' ∧
                                  pf = khLaneS16 pk 0 ∧ pf ≠ 0 := by
                            intro t' pf
                            dsimp only [rTr1]
                            rw [hGetSet pTr t _ t', hGetSet rTr t (some newPk) t']
                            by_cases ht' : t' = t
                            · subst ht'
                              rw [if_pos rfl, if_pos rfl]
                              constructor
                              · intro hSome
                                injection hSome with hPfEq
                                exact ⟨newPk, rfl, hIdEq, hPfEq.symm, hPfEq ▸ hLane0Ne⟩
                              · rintro ⟨pk, hPk, _, rfl, _⟩
                                injection hPk with hPkEq
                                rw [hPkEq]
                            · rw [if_neg ht', if_neg ht']
                              exact hPivR t' pf
                          cases hHad : (khTrieGet rTr t).isSome with
                          | true =>
                              rw [hHad] at hTU
                              dsimp only at hTU
                              obtain ⟨hrD1, hCols1⟩ := hColKeep hHad
                              exact hAfterNonzeroStep _ rD cmB cdB
                                (hCanSet pTr t _ hCanP) hPivSet hrD1 hCols1 hTU
                          | false =>
                              rw [hHad] at hTU
                              dsimp only at hTU
                              rw [hRNat1 (Nat.add rD 1),
                                  (hV4096Set khPingBigNat hPingNat1 cmB t cmTIns).1,
                                  (hV4096Set khReifyNat hRNat1 cdB t cdTIns).1] at hTU
                              dsimp only at hTU
                              obtain ⟨hrD1, hCols1⟩ := hColIns hHad
                              exact hAfterNonzeroStep _ _ _ _
                                (hCanSet pTr t _ hCanP) hPivSet hrD1 hCols1 hTU
              | true =>
                  rw [hNewBeq] at hTU
                  dsimp only at hTU
                  have hNewEqZ : newPk = z64 := (hNatBeqIff newPk z64).1.mp hNewBeq
                  have hOAcc'None : khTrieGet2 oAcc' s t = none :=
                    hOAcc'ST.trans (hZeroUpd hNewEqZ)
                  cases hHad : (khTrieGet rTr t).isSome with
                  | false =>
                      rw [hHad] at hTU
                      dsimp only at hTU
                      have hRNone : khTrieGet rTr t = none := by
                        cases hG : khTrieGet rTr t with
                        | none => rfl
                        | some _ => rw [hG] at hHad; cases hHad
                      have hOAccNone : khTrieGet2 oAcc s t = none := hOldNone hRNone
                      have hMidNext : MidRowInv remNext rTr pTr rD cmB cdB := by
                        apply hMidShiftUnch [t] remNext rTr pTr rD cmB cdB
                        · intro x hx
                          rcases List.mem_cons.mp hx with rfl | hNil
                          · exact hOAcc'None.trans hOAccNone.symm
                          · exact False.elim (List.not_mem_nil hNil)
                        · exact hMidCopy
                      exact ih rTr pTr rD cmB cdB rTrOut pTrOut rDOut cmBOut cdBOut
                        hMtIdLt hTsRestMem hSdSpec hMidNext hTU
                  | true =>
                      rw [hHad] at hTU
                      dsimp only at hTU
                      let cmT := khBitClear (khVec4096Get cmB t) s
                      let cdT := Nat.sub (khVec4096Get cdB t) 1
                      rw [(hStrictSet khPingBigNat hPingNat1 rTr t none).1,
                          (hStrictSet khReifyInt hRInt1 pTr t none).1,
                          hRNat1 (Nat.sub rD 1),
                          (hV4096Set khPingBigNat hPingNat1 cmB t cmT).1,
                          (hV4096Set khReifyNat hRNat1 cdB t cdT).1] at hTU
                      dsimp only at hTU
                      let rTr1 := khTrieSet rTr t none
                      let pTr1 := khTrieSet pTr t none
                      let rD1 := Nat.sub rD 1
                      let cmB1 := khVec4096Set khPingBigNat cmB t cmT
                      let cdB1 := khVec4096Set khReifyNat cdB t cdT
                      have hMidNext : MidRowInv remNext rTr1 pTr1 rD1 cmB1 cdB1 := by
                        refine ⟨hNdNext, hCanSet rTr t none hCanR, hCanSet pTr t none hCanP,
                          ?_, ?_, ?_, ?_⟩
                        · intro t'
                          dsimp only [rTr1]
                          rw [hGetSet rTr t none t']
                          by_cases htt : t' = t
                          · subst htt
                            rw [if_pos rfl, hTargetNextT, hOAcc'None]
                            constructor <;> (intro _ h; cases h)
                          · rw [if_neg htt, hTargetOther t' htt]
                            exact hTargetR t'
                        · intro t' pf
                          dsimp only [pTr1, rTr1]
                          rw [hGetSet pTr t none t', hGetSet rTr t none t']
                          by_cases htt : t' = t
                          · subst htt
                            rw [if_pos rfl, if_pos rfl]
                            constructor
                            · intro h; cases h
                            · rintro ⟨_, h, _⟩; cases h
                          · rw [if_neg htt, if_neg htt]
                            exact hPivR t' pf
                        · have hDelR := (hTrieLen rTr t hCanR).2.2 hHad
                          rw [← hrDEq] at hDelR
                          exact hSubOneOfAddOneEq _ rD hDelR
                        · intro t' ht'
                          have ht'4096 : t' < 4096 := Nat.lt_of_lt_of_le ht' hnT_le
                          dsimp only [cmB1, cdB1]
                          rw [(hV4096Set khPingBigNat hPingNat1 cmB t cmT).2 ht4096 t' ht'4096,
                              (hV4096Set khReifyNat hRNat1 cdB t cdT).2 ht4096 t' ht'4096]
                          by_cases htt : t' = t
                          · subst htt
                            rw [if_pos rfl, if_pos rfl]
                            obtain ⟨hCmLt, hCmBit, hCdLen⟩ := hCols t' ht'
                            refine ⟨hBitClearLt hCmLt, ?_, ?_⟩
                            · intro s'
                              dsimp only [cmT, rTr1]
                              rw [(hBitSetClear (khVec4096Get cmB t') s s').2]
                              by_cases hs' : s' = s
                              · subst hs'
                                rw [if_pos rfl, if_pos rfl, hGetSet rTr t' none t', if_pos rfl]
                                dsimp only [Option.isSome]
                                rw [Bool.and_false]
                              · rw [if_neg hs', if_neg hs', hCmBit s', if_neg hs']
                            · have hSubSome :
                                  (khTrieGet ((khTrieGet iAcc t').getD .empty) s).isSome = true :=
                                hCurSubIsSome.trans hHad
                              have hDelC := (hTrieLen _ s (h_sub_can iAcc t' hCan2I)).2.2 hSubSome
                              rw [hCTrCurT] at hCdLen
                              rw [← hCdLen] at hDelC
                              rw [hCTrNextT, hOAcc'None]
                              exact hSubOneOfAddOneEq _ (khVec4096Get cdB t') hDelC
                          · rw [if_neg htt, if_neg htt, hCTrOther t' htt]
                            obtain ⟨hCmLt, hCmBit, hCdLen⟩ := hCols t' ht'
                            refine ⟨hCmLt, ?_, hCdLen⟩
                            intro s'
                            rw [hCmBit s']
                            by_cases hs' : s' = s
                            · subst hs'
                              simp only [↓reduceIte]
                              dsimp only [rTr1]
                              rw [hGetSet rTr t none t', if_neg htt]
                            · simp only [hs', ↓reduceIte]
                      exact ih rTr1 pTr1 rD1 cmB1 cdB1 rTrOut pTrOut rDOut cmBOut cdBOut
                        hMtIdLt hTsRestMem hSdSpec hMidNext hTU
    
    have hUnchOutsideFlat : ∀ t : ℕ,
        t ∉ msGOps.flatMap Prod.snd → khTrieGet2 oAcc' s t = khTrieGet2 oAcc s t := by
      intro t htNotFlat
      by_cases htInG : t ∈ gammas.map Prod.fst
      · rcases List.mem_map.mp htInG with ⟨⟨t', gPk⟩, hInG, rfl⟩
        rw [hRefHit t' gPk hInG]
        exact hOmittedUnchanged t' gPk hInG htNotFlat (khTrieGet2 oAcc s t')
      · exact hRefUnch s t (Or.inr htInG)
    have hMidEntry :
        MidRowInv (msGOps.flatMap Prod.snd)
          (khVec4096Get oV s) (khVec4096Get prV s) (khVec4096Get rdV s) cmV cdV := by
      have hEntryTarget : ∀ t : ℕ,
          targetOpt (msGOps.flatMap Prod.snd) t = khTrieGet2 oAcc s t := by
        intro t
        dsimp only [targetOpt]
        by_cases ht : t ∈ msGOps.flatMap Prod.snd
        · rw [if_pos ht]
        · rw [if_neg ht]
          exact hUnchOutsideFlat t ht
      have hEntryCTr : ∀ t : ℕ,
          cTr_mid (msGOps.flatMap Prod.snd) t = (khTrieGet iAcc t).getD .empty := by
        intro t
        dsimp only [cTr_mid]
        by_cases ht : t ∈ msGOps.flatMap Prod.snd
        · rw [if_pos ht]
        · rw [if_neg ht]
          exact hColSubUnch t (hUnchOutsideFlat t ht)
      obtain ⟨hCanOutS, hCanPivS, hEntryRowS, hPivIffS, hDegS, _, _⟩ := hRowCoup s hs
      refine ⟨hFlatNd, hCanOutS, hCanPivS, ?_, hPivIffS, hDegS, ?_⟩
      · intro t
        rw [hEntryTarget t]
        obtain ⟨h1, h2⟩ := hEntryRowS t
        refine ⟨?_, h2⟩
        intro pk hPk
        obtain ⟨ht, hV, hNe, hO⟩ := h1 pk hPk
        rw [hz64] at hNe
        exact ⟨ht, hV, hNe, hO⟩
      · intro t ht
        rw [hEntryCTr t]
        obtain ⟨hCmLt, hCmBit, hCdLen⟩ := hColCoup t ht
        refine ⟨hCmLt, ?_, hCdLen⟩
        intro s'
        rw [hCmBit s']
        by_cases hs' : s' = s <;> simp [hs']
    have hGOpLoopSpec :
        ∀ (gOps : List (List (ℕ × ℕ × ℕ) × List ℕ))
          (sRow : KhNatTrie ℕ) (sPiv : KhNatTrie ℤ) (sDeg : ℕ) (cmA cdA : KhVec4096 ℕ)
          (sRowOut : KhNatTrie ℕ) (sPivOut : KhNatTrie ℤ) (sDegOut : ℕ) (cmAOut cdAOut : KhVec4096 ℕ),
          (∀ m01List tList, (m01List, tList) ∈ gOps → (m01List, tList) ∈ msGOps) →
          MidRowInv (gOps.flatMap Prod.snd) sRow sPiv sDeg cmA cdA →
          khV3GOpStep idH1Vec (khIntNonneg pf4) pf4.natAbs s (khVec4096Get idHVec s)
            dLanes gOps sRow sPiv sDeg cmA cdA =
            some (sRowOut, sPivOut, sDegOut, cmAOut, cdAOut) →
          MidRowInv [] sRowOut sPivOut sDegOut cmAOut cdAOut := by
      intro gOps
      induction gOps with
      | nil =>
          intro sRow sPiv sDeg cmA cdA sRowOut sPivOut sDegOut cmAOut cdAOut _ hMid hGS
          unfold khV3GOpStep at hGS
          cases hGS
          exact hMid
      | cons gOp gRest ih =>
          rcases gOp with ⟨m01List, tList⟩
          intro sRow sPiv sDeg cmA cdA sRowOut sPivOut sDegOut cmAOut cdAOut hSub hMid hGS
          have hMemHead := hSub m01List tList List.mem_cons_self
          have hSubRest := fun ml tl hm => hSub ml tl (List.mem_cons_of_mem _ hm)
          unfold khV3GOpStep at hGS
          rw [hz64] at hGS
          cases hEA : khV3EvalAcc16 dLanes m01List z64 0 with
          | none =>
              rw [hEA] at hGS
              dsimp only at hGS
              cases hGS
          | some accPair =>
              rcases accPair with ⟨acc16, cDevOut⟩
              rw [hEA] at hGS
              dsimp only at hGS
              obtain ⟨hZeroBranch, hActiveBranch⟩ :=
                hActiveGroupBridge m01List tList acc16 cDevOut hMemHead hEA
              cases hAccBeq : Nat.beq acc16 z64 with
              | true =>
                  rw [hAccBeq] at hGS
                  dsimp only at hGS
                  have hAccEqZ : acc16 = z64 := (hNatBeqIff acc16 z64).1.mp hAccBeq
                  have hMidRest :=
                    hMidShiftUnch tList (gRest.flatMap Prod.snd) sRow sPiv sDeg cmA cdA
                      (hZeroBranch hAccEqZ) hMid
                  exact ih sRow sPiv sDeg cmA cdA sRowOut sPivOut sDegOut cmAOut cdAOut
                    hSubRest hMidRest hGS
              | false =>
                  rw [hAccBeq] at hGS
                  dsimp only at hGS
                  have hAccNeZ : acc16 ≠ z64 := (hNatBeqIff acc16 z64).2.mp hAccBeq
                  cases hDiv :
                      khDivNegPf4Aux (khIntNonneg pf4) pf4.natAbs 64
                        (Nat.xor acc16 z64) acc16 0 z64 with
                  | none =>
                      rw [hDiv] at hGS
                      dsimp only at hGS
                      cases hGS
                  | some signedDeltaPk =>
                      rw [hDiv] at hGS
                      dsimp only at hGS
                      obtain ⟨hSdZeroBranch, hSdActiveBranch⟩ :=
                        hActiveBranch hAccNeZ signedDeltaPk hDiv
                      cases hSdBeq : Nat.beq signedDeltaPk z64 with
                      | true =>
                          rw [hSdBeq] at hGS
                          dsimp only at hGS
                          have hSdEqZ : signedDeltaPk = z64 :=
                            (hNatBeqIff signedDeltaPk z64).1.mp hSdBeq
                          have hMidRest :=
                            hMidShiftUnch tList (gRest.flatMap Prod.snd) sRow sPiv sDeg cmA cdA
                              (hSdZeroBranch hSdEqZ) hMid
                          exact ih sRow sPiv sDeg cmA cdA sRowOut sPivOut sDegOut cmAOut cdAOut
                            hSubRest hMidRest hGS
                      | false =>
                          rw [hSdBeq] at hGS
                          dsimp only at hGS
                          have hSdNeZ : signedDeltaPk ≠ z64 :=
                            (hNatBeqIff signedDeltaPk z64).2.mp hSdBeq
                          obtain ⟨mtId, gPk, hMtIdLt, _, hTListMem, hSdSpec⟩ :=
                            hSdActiveBranch hSdNeZ
                          cases hTU :
                              khV3TUpdate idH1Vec s (khVec4096Get idHVec s) signedDeltaPk
                                tList sRow sPiv sDeg cmA cdA with
                          | none =>
                              rw [hTU] at hGS
                              dsimp only at hGS
                              cases hGS
                          | some tuRes =>
                              rcases tuRes with ⟨sRow', sPiv', sDeg', cmA', cdA'⟩
                              rw [hTU] at hGS
                              dsimp only at hGS
                              have hMidRest :=
                                hTUpdateSpec mtId gPk signedDeltaPk (gRest.flatMap Prod.snd) tList
                                  sRow sPiv sDeg cmA cdA sRow' sPiv' sDeg' cmA' cdA'
                                  hMtIdLt hTListMem hSdSpec hMid hTU
                              exact ih sRow' sPiv' sDeg' cmA' cdA'
                                sRowOut sPivOut sDegOut cmAOut cdAOut hSubRest hMidRest hGS
    
    have hMidFin :=
      hGOpLoopSpec msGOps (khVec4096Get oV s) (khVec4096Get prV s) (khVec4096Get rdV s) cmV cdV
        sRowFinal sPivFinal sDegFinal cmV' cdV' (fun _ _ h => h) hMidEntry hGSFinal
    rcases hMidFin with ⟨_, hCanRF, hCanPF, hTargetF, hPivF, hDegF, hColsF⟩
    let rneNext := if Nat.beq sDegFinal 0 then khBitClear rneM s else khBitSet rneM s
    let hpNext := if khTrieIsNil sPivFinal then khBitClear hpM s else khBitSet hpM s
    let oV' := khVec4096Set khReifyTrie oV s sRowFinal
    let prV' := khVec4096Set khReifyTrie prV s sPivFinal
    let rdV' := khVec4096Set khReifyNat rdV s sDegFinal
    have hRneNextLt : rneNext < 2 ^ nS := by
      dsimp only [rneNext]
      cases hB : Nat.beq sDegFinal 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hBitSetLt hRNeLt hs
      · exact hBitClearLt hRNeLt
    have hHpNextLt : hpNext < 2 ^ nS := by
      dsimp only [hpNext]
      cases hB : khTrieIsNil sPivFinal <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hBitSetLt hHpLt hs
      · exact hBitClearLt hHpLt
    have hRneNextS : rneNext.testBit s = !(khTrieIsNil sRowFinal) := by
      dsimp only [rneNext]
      rw [hDegF, hBeqLenEqIsNil sRowFinal hCanRF]
      cases hB : khTrieIsNil sRowFinal <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [(hBitSetClear rneM s s).1, if_pos rfl]
        rfl
      · rw [(hBitSetClear rneM s s).2, if_pos rfl]
        rfl
    have hRneNextOther : ∀ s', s' ≠ s → rneNext.testBit s' = rneM.testBit s' := by
      intro s' hs'
      dsimp only [rneNext]
      cases hB : Nat.beq sDegFinal 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [(hBitSetClear rneM s s').1, if_neg hs']
      · rw [(hBitSetClear rneM s s').2, if_neg hs']
    have hHpNextS : hpNext.testBit s = !(khTrieIsNil sPivFinal) := by
      dsimp only [hpNext]
      cases hB : khTrieIsNil sPivFinal <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [(hBitSetClear hpM s s).1, if_pos rfl]
        rfl
      · rw [(hBitSetClear hpM s s).2, if_pos rfl]
        rfl
    have hHpNextOther : ∀ s', s' ≠ s → hpNext.testBit s' = hpM.testBit s' := by
      intro s' hs'
      dsimp only [hpNext]
      cases hB : khTrieIsNil sPivFinal <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [(hBitSetClear hpM s s').1, if_neg hs']
      · rw [(hBitSetClear hpM s s').2, if_neg hs']
    refine ⟨⟨hnS_le, hnT_le, hCanAliveS, hCanAliveT, hCan2O', hCan2I',
      hASLt, hATLt, hRneNextLt, hHpNextLt, hBitS, hBitT, hSym', ?_, ?_, ?_⟩, hCv'⟩
    · intro s' t' lc hG
      by_cases hs' : s' = s
      · subst hs'
        have hTgt : targetOpt [] t' = some lc := (if_neg List.not_mem_nil).trans hG
        obtain ⟨pk, hPk, hUnpEq⟩ := (hTargetF t').2 lc hTgt
        obtain ⟨ht', hValidPk, hPkNeZ, _⟩ := (hTargetF t').1 pk hPk
        have hCanLc : IsCanonicalCobLc lc :=
          hUnpEq ▸ (hUnpackSpec pk hValidPk).2.2.2.1 hPkNeZ
        have hAliveT_t' : (khTrieGet aliveT' t').getD false = true := by
          by_cases htInG : t' ∈ gammas.map Prod.fst
          · rcases List.mem_map.mp htInG with ⟨⟨t'', gPk⟩, hInG, rfl⟩
            exact (hGammas t'' gPk hInG).2.1
          · have hOldG : khTrieGet2 oAcc s' t' = some lc :=
              (hRefUnch s' t' (Or.inr htInG)).symm.trans hG
            exact (hEdgeBounds s' t' lc hOldG).2.2.2.1
        exact ⟨hs, ht', hAliveS_s, hAliveT_t', hCanLc⟩
      · rw [hRefUnch s' t' (Or.inl hs')] at hG
        exact hEdgeBounds s' t' lc hG
    · intro s' hs'
      have hs'4096 : s' < 4096 := Nat.lt_of_lt_of_le hs' hnS_le
      rw [(hV4096Set khReifyTrie (fun a => hRTrie a) oV s sRowFinal).2 hs4096 s' hs'4096,
          (hV4096Set khReifyTrie (fun a => hRTrie a) prV s sPivFinal).2 hs4096 s' hs'4096,
          (hV4096Set khReifyNat hRNat1 rdV s sDegFinal).2 hs4096 s' hs'4096]
      by_cases hss : s' = s
      · subst hss
        rw [if_pos rfl, if_pos rfl, if_pos rfl]
        refine ⟨hCanRF, hCanPF, ?_, hPivF, hDegF, hRneNextS, hHpNextS⟩
        intro t
        obtain ⟨hF1, hF2⟩ := hTargetF t
        have hTgtNil : targetOpt [] t = khTrieGet2 oAcc' s' t := if_neg List.not_mem_nil
        rw [hTgtNil] at hF1 hF2
        refine ⟨?_, hF2⟩
        intro pk hPk
        obtain ⟨ht, hV, hNe, hO⟩ := hF1 pk hPk
        rw [← hz64] at hNe
        exact ⟨ht, hV, hNe, hO⟩
      · rw [if_neg hss, if_neg hss, if_neg hss,
            hRneNextOther s' hss, hHpNextOther s' hss]
        obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩ := hRowCoup s' hs'
        refine ⟨hC1, hC2, ?_, hC4, hC5, hC6, hC7⟩
        intro t
        rw [hRefUnch s' t (Or.inl hss)]
        exact hC3 t
    · intro t ht
      obtain ⟨hCmLt, hCmBit, hCdLen⟩ := hColsF t ht
      refine ⟨hCmLt, ?_, ?_⟩
      · intro s'
        rw [hCmBit s']
        by_cases hs' : s' < nS
        · have hs'4096 : s' < 4096 := Nat.lt_of_lt_of_le hs' hnS_le
          rw [(hV4096Set khReifyTrie (fun a => hRTrie a) oV s sRowFinal).2 hs4096 s' hs'4096]
          by_cases hss : s' = s <;> simp [hss]
        · rw [decide_eq_false hs']
          rfl
      · rw [hCdLen]
        dsimp only [cTr_mid]
        rw [if_neg List.not_mem_nil]
  
  have hDeltaLoop :
      ∀ (ds : List (ℕ × ℕ))
        (oV : KhVec4096 (KhNatTrie ℕ)) (cmV rdV cdV : KhVec4096 ℕ)
        (prV : KhVec4096 (KhNatTrie ℤ)) (rneM hpM : ℕ) (tS : List ℕ)
        (oAcc iAcc : KhNatTrie (KhNatTrie KhCobLinComb))
        (cCache : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
        (oVOut : KhVec4096 (KhNatTrie ℕ)) (cmVOut rdVOut cdVOut : KhVec4096 ℕ)
        (prVOut : KhVec4096 (KhNatTrie ℤ)) (rneOut hpOut : ℕ) (tSOut : List ℕ),
        (∀ s dPk, (s, dPk) ∈ ds → (s, dPk) ∈ deltas) →
        KhElimCoupled nS nT idHVec idH1Vec aliveS1 aliveT1 rneM hpM
          rdV cdV prV oV cmV aliveS' aliveT' oAcc iAcc →
        KhElimCachesValid nMs mVec tCache' vCache' cCache →
        khV3DeltaStep idHVec idH1Vec (khIntNonneg pf4) pf4.natAbs gOpVec
          (ds.map (fun p => (p.1, (khVec4096Get idHVec p.1).1, khExtractLanes p.2)))
          oV cmV rdV cdV prV rneM hpM tS =
          some (oVOut, cmVOut, rdVOut, cdVOut, prVOut, rneOut, hpOut, tSOut) →
        let res :=
          (ds.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
            refDeltaStepFn (oAcc, iAcc, cCache, tS)
        tSOut = res.2.2.2 ∧
        KhElimCoupled nS nT idHVec idH1Vec aliveS1 aliveT1 rneOut hpOut
          rdVOut cdVOut prVOut oVOut cmVOut aliveS' aliveT' res.1 res.2.1 ∧
        KhElimCachesValid nMs mVec tCache' vCache' res.2.2.1 := by
    intro ds
    induction ds with
    | nil =>
        intro oV cmV rdV cdV prV rneM hpM tS oAcc iAcc cCache
          oVOut cmVOut rdVOut cdVOut prVOut rneOut hpOut tSOut
          _ hCoup hCv hRun
        dsimp only [List.map, List.foldl] at hRun ⊢
        unfold khV3DeltaStep at hRun
        cases hRun
        exact ⟨rfl, hCoup, hCv⟩
    | cons dPair dsRest ih =>
        rcases dPair with ⟨s, dPk⟩
        intro oV cmV rdV cdV prV rneM hpM tS oAcc iAcc cCache
          oVOut cmVOut rdVOut cdVOut prVOut rneOut hpOut tSOut
          hDsSub hCoup hCv hRun
        have hMemHead : (s, dPk) ∈ deltas := hDsSub s dPk List.mem_cons_self
        have hDsRestSub := fun s' pk' hm => hDsSub s' pk' (List.mem_cons_of_mem _ hm)
        dsimp only [List.map, List.foldl] at hRun ⊢
        unfold khV3DeltaStep at hRun
        dsimp only at hRun
        cases hGS :
            khV3GOpStep idH1Vec (khIntNonneg pf4) pf4.natAbs s (khVec4096Get idHVec s)
              (khExtractLanes dPk) (khVec256Get gOpVec (khVec4096Get idHVec s).1)
              (khVec4096Get oV s) (khVec4096Get prV s) (khVec4096Get rdV s) cmV cdV with
        | none =>
            rw [hGS] at hRun
            dsimp only at hRun
            cases hRun
        | some gsRes =>
            rcases gsRes with ⟨sRowFinal, sPivFinal, sDegFinal, cmV', cdV'⟩
            rw [hGS] at hRun
            dsimp only at hRun
            let rneNext := if Nat.beq sDegFinal 0 then khBitClear rneM s else khBitSet rneM s
            let hpNext := if khTrieIsNil sPivFinal then khBitClear hpM s else khBitSet hpM s
            obtain ⟨hCoupNext, hCvNext⟩ :=
              hSingleRowSpec s dPk oV cmV rdV cdV prV rneM hpM oAcc iAcc cCache
                sRowFinal sPivFinal sDegFinal cmV' cdV'
                hMemHead hCoup hCv hGS
            rw [(hV4096Set khReifyTrie (fun a => hRTrie a) oV s sRowFinal).1,
                (hV4096Set khReifyTrie (fun a => hRTrie a) prV s sPivFinal).1,
                (hV4096Set khReifyNat hRNat1 rdV s sDegFinal).1,
                hRNat1 s] at hRun
            have hContDS :
                khV3DeltaStep idHVec idH1Vec (khIntNonneg pf4) pf4.natAbs gOpVec
                  (dsRest.map (fun p => (p.1, (khVec4096Get idHVec p.1).1, khExtractLanes p.2)))
                  (khVec4096Set khReifyTrie oV s sRowFinal) cmV'
                  (khVec4096Set khReifyNat rdV s sDegFinal) cdV'
                  (khVec4096Set khReifyTrie prV s sPivFinal)
                  rneNext hpNext (s :: tS) =
                  some (oVOut, cmVOut, rdVOut, cdVOut, prVOut, rneOut, hpOut, tSOut) →
                let res :=
                  (dsRest.map (fun p => (p.1, khUnpackLcQ4 p.2))).foldl
                    refDeltaStepFn (refDeltaStepFn (oAcc, iAcc, cCache, tS) (s, khUnpackLcQ4 dPk))
                tSOut = res.2.2.2 ∧
                KhElimCoupled nS nT idHVec idH1Vec aliveS1 aliveT1 rneOut hpOut
                  rdVOut cdVOut prVOut oVOut cmVOut aliveS' aliveT' res.1 res.2.1 ∧
                KhElimCachesValid nMs mVec tCache' vCache' res.2.2.1 := by
              intro hRunNext
              dsimp only [refDeltaStepFn]
              exact ih
                (khVec4096Set khReifyTrie oV s sRowFinal) cmV'
                (khVec4096Set khReifyNat rdV s sDegFinal) cdV'
                (khVec4096Set khReifyTrie prV s sPivFinal)
                rneNext hpNext (s :: tS) _ _ _
                oVOut cmVOut rdVOut cdVOut prVOut rneOut hpOut tSOut
                hDsRestSub hCoupNext hCvNext hRunNext
            cases hDeg0 : Nat.beq sDegFinal 0 <;> cases hPiv0 : khTrieIsNil sPivFinal <;>
              (rw [hDeg0, hPiv0] at hRun
               dsimp only at hRun
               rw [hPingNat1, hPingNat1] at hRun
               dsimp only at hRun
               apply hContDS
               dsimp only [rneNext, hpNext]
               simp only [hDeg0, hPiv0, Bool.false_eq_true, ↓reduceIte]
               exact hRun)
  have hMain :=
    hDeltaLoop deltas outPk2 colMask1 rowDeg2 colDeg1 pivRow2 rowNe2 hasPiv2 nextCands
      outF2 inT2 compCache
      outPk3 colMask3 rowDeg3 colDeg3 pivRow3 rowNe3 hasPiv3 touchedS
      (fun _ _ h => h) hCoup2 hCaches1 hDS
  dsimp only at hMain
  rw [hRefFoldEq]
  exact hMain

