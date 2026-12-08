import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert23

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem kh_fast_step5_locality_spec : KhStepLocalitySpec :=
by
  have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b
    rw [Bool.eq_false_iff, Ne, h_ble_t]
    omega
  have h_beq_t : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := fun _ _ => of_eq Nat.beq_eq
  have h_beq_f : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b
    rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    intro b hb
    interval_cases b <;> rfl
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
  have h_hex_id : ∀ (fuel n : ℕ), khEvalNatHexFast fuel n = some n := by
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ fuel ih =>
        intro n
        unfold khEvalNatHexFast
        cases h16 : Nat.ble 16 n
        · simp only [h_nib n ((h_ble_f 16 n).mp h16)]
        · simp only [ih (Nat.shiftRight n 4), h_nib (Nat.land n 15) (h_land15 n), h_nibble_recon n]
  have h_rNat_id : ∀ n : ℕ, khReifyNat n = some n := by
    intro n
    unfold khReifyNat
    cases h16 : Nat.ble 16 n
    · simp only [h_nib n ((h_ble_f 16 n).mp h16)]
    · exact h_hex_id 8 n
  have h_pingNat_id : ∀ n : ℕ, khPingBigNat n = some n := by
    intro n
    unfold khPingBigNat
    rw [(h_ble_t 0 n).mpr (Nat.zero_le n)]
  have h_rBool_id : ∀ b : Bool, khReifyBool b = some b := by
    intro b; cases b <;> rfl
  have h_rInt_id : ∀ z : ℤ, khReifyInt z = some z := by
    intro z; cases z <;> simp [khReifyInt, h_rNat_id]
  have h_rFrac_id : ∀ f : KhFrac, khReifyFrac f = some f := by
    rintro ⟨b, n, d⟩
    simp [khReifyFrac, h_rBool_id, h_rNat_id]
  have h_rTrie_id : ∀ {α : Type} (t : KhNatTrie α), khReifyTrie t = some t := by
    intro α t; cases t <;> rfl
  have h_rVec16_id : ∀ {α : Type} (v : KhVec16 α), khReifyVec16 v = some v := by
    intro α v; cases v; rfl
  have h_forceSpine_id : ∀ xs : List ℕ, khForceListNatSpine xs = some xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih => simp [khForceListNatSpine, ih]
  have h_rOpt_id : ∀ {α : Type} {rf : α → Option α},
      (∀ x, rf x = some x) → ∀ o : Option α, khReifyOpt rf o = some o := by
    intro α rf hrf o
    cases o with
    | none => rfl
    | some x => simp [khReifyOpt, hrf x]
  have h_rPair_id : ∀ {α β : Type} {ra : α → Option α} {rb : β → Option β},
      (∀ a, ra a = some a) → (∀ b, rb b = some b) →
      ∀ p : α × β, khReifyPair ra rb p = some p := by
    rintro α β ra rb hra hrb ⟨a, b⟩
    simp [khReifyPair, hra a, hrb b]
  have h_rHead_id : ∀ {α : Type} {ra : α → Option α},
      (∀ x, ra x = some x) → ∀ xs : List α, khReifyHead ra xs = some xs := by
    intro α ra hra xs
    cases xs with
    | nil => rfl
    | cons x tl => cases tl <;> simp [khReifyHead, hra x]
  have h_rRev_id : ∀ {α : Type} {ra : α → Option α},
      (∀ x, ra x = some x) → ∀ (xs acc : List α),
        khReifyRevAux ra xs acc = some (xs.reverse ++ acc) := by
    intro α ra hra xs
    induction xs with
    | nil => intro acc; simp [khReifyRevAux]
    | cons x xs ih =>
        intro acc
        simp [khReifyRevAux, hra x, ih (x :: acc), List.reverse_cons, List.append_assoc]
  have h_rList_id : ∀ {α : Type} {ra : α → Option α},
      (∀ x, ra x = some x) → ∀ xs : List α, khReifyList ra xs = some xs := by
    intro α ra hra xs
    simp only [khReifyList, h_rRev_id hra xs [], List.append_nil,
               h_rRev_id (fun _ => rfl) xs.reverse [], List.reverse_reverse]
  have h_rMatching_id : ∀ m : KhMatching, khReifyMatching m = some m :=
    h_rList_id (h_rPair_id h_rNat_id h_rNat_id)
  have h_rDegShallow_id : ∀ d : KhTangleDeg, khReifyDegShallow d = some d := by
    rintro ⟨h, o, df⟩
    simp [khReifyDegShallow, h_rInt_id, h_rList_id (fun _ => rfl)]
  have h_rDegLazy_id : ∀ d : KhTangleDeg, khReifyDegLazy d = some d := by
    rintro ⟨h, o, df⟩
    simp [khReifyDegLazy, h_rInt_id]
  have h_rCompShallow_id : ∀ T : KhTangleComplex, khReifyComplexShallow T = some T := by
    rintro ⟨fr, dg⟩
    simp [khReifyComplexShallow, h_rList_id h_rNat_id, h_rList_id h_rDegShallow_id]
  have h_rCompLazy_id : ∀ T : KhTangleComplex, khReifyComplexLazy T = some T := by
    rintro ⟨fr, dg⟩
    simp [khReifyComplexLazy, h_rList_id h_rNat_id, h_rList_id h_rDegLazy_id]
  have h_forceOpt_id : ∀ {α : Type} {rf : α → Option α},
      (∀ x, rf x = some x) → ∀ x : α, khForceOpt rf x = some x := by
    intro α rf hrf x
    simp [khForceOpt, hrf x]
  have h_foldlOpt_eq : ∀ {α β : Type} {rf : α → Option α},
      (∀ x, rf x = some x) → ∀ (f : α → β → α) (init : α) (xs : List β),
        khFoldlOpt rf f init xs = xs.foldl f init := by
    intro α β rf hrf f init xs
    have h_go : ∀ (ys : List β) (acc : α), khFoldlOptGo rf f acc ys = ys.foldl f acc := by
      intro ys
      induction ys with
      | nil => intro acc; rfl
      | cons y ys ih => intro acc; simp [khFoldlOptGo, hrf (f acc y), ih]
    cases xs with
    | nil => simp [khFoldlOpt, hrf init]
    | cons x xs => simp [khFoldlOpt, hrf init, h_go]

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
  have h_intEq_refl : ∀ a : ℤ, khIntEq a a = true := fun a => (h_intEq_iff a a).mpr rfl
  have h_boolEq : ∀ b₁ b₂ : Bool, khBoolEq b₁ b₂ = true ↔ b₁ = b₂ := by
    intro b₁ b₂; cases b₁ <;> cases b₂ <;> decide
  have h_optEq : ∀ {α : Type} {eqV : α → α → Bool},
      (∀ x y, eqV x y = true → x = y) →
      ∀ o₁ o₂ : Option α, khOptEqBool eqV o₁ o₂ = true → o₁ = o₂ := by
    intro α eqV heq o₁ o₂ h
    cases o₁ <;> cases o₂ <;> simp [khOptEqBool] at h
    · rfl
    · exact congrArg some (heq _ _ h)
  have h_natListEq : ∀ l₁ l₂ : List ℕ, khNatListEq l₁ l₂ = true ↔ l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂; cases l₂ <;> simp [khNatListEq]
    | cons x xs ih =>
        intro l₂; cases l₂ with
        | nil => simp [khNatListEq]
        | cons y ys =>
            simp only [khNatListEq, Bool.and_eq_true, Nat.beq_eq, ih]
            constructor
            · rintro ⟨rfl, rfl⟩; rfl
            · intro h; injection h with h1 h2; exact ⟨h1, h2⟩
  have h_intListEq : ∀ l₁ l₂ : List ℤ, khIntListEq l₁ l₂ = true → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ h; cases l₂ with | nil => rfl | cons _ _ => cases h
    | cons x xs ih =>
        intro l₂ h; cases l₂ with
        | nil => cases h
        | cons y ys =>
            unfold khIntListEq at h
            have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
            rw [(h_intEq_iff x y).mp h1, ih ys h2]
  have h_matchEq : ∀ m₁ m₂ : KhMatching, khMatchingEq m₁ m₂ = true ↔ m₁ = m₂ := by
    intro m₁
    induction m₁ with
    | nil => intro m₂; cases m₂ <;> simp [khMatchingEq]
    | cons p₁ as ih =>
        intro m₂; cases m₂ with
        | nil => simp [khMatchingEq]
        | cons p₂ bs =>
            rcases p₁ with ⟨a1, a2⟩; rcases p₂ with ⟨b1, b2⟩
            simp only [khMatchingEq, Bool.and_eq_true, Nat.beq_eq, ih]
            constructor
            · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
            · intro h; injection h with hp hbs; injection hp with ha1 ha2; exact ⟨⟨ha1, ha2⟩, hbs⟩
  have h_fracEq : ∀ f₁ f₂ : KhFrac, khFracEqBool f₁ f₂ = true ↔ f₁ = f₂ := by
    rintro ⟨p1, n1, d1⟩ ⟨p2, n2, d2⟩
    simp only [khFracEqBool, Bool.and_eq_true, h_boolEq, Nat.beq_eq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
    · intro h; injection h with hp hnd; injection hnd with hn hd; exact ⟨⟨hp, hn⟩, hd⟩
  have h_lcEq : ∀ l₁ l₂ : KhCobLinComb, khLcEqBool l₁ l₂ = true ↔ l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂; cases l₂ <;> simp [khLcEqBool]
    | cons p₁ xs ih =>
        intro l₂; cases l₂ with
        | nil => simp [khLcEqBool]
        | cons p₂ ys =>
            rcases p₁ with ⟨m1, f1⟩; rcases p₂ with ⟨m2, f2⟩
            simp only [khLcEqBool, Bool.and_eq_true, Nat.beq_eq, h_fracEq, ih]
            constructor
            · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
            · intro h; injection h with hp hys; injection hp with hm hf; exact ⟨⟨hm, hf⟩, hys⟩
  have h_objsEq : ∀ o₁ o₂ : List (KhMatching × ℤ), khObjsEqBool o₁ o₂ = true ↔ o₁ = o₂ := by
    intro o₁
    induction o₁ with
    | nil => intro o₂; cases o₂ <;> simp [khObjsEqBool]
    | cons p₁ xs ih =>
        intro o₂; cases o₂ with
        | nil => simp [khObjsEqBool]
        | cons p₂ ys =>
            rcases p₁ with ⟨m1, q1⟩; rcases p₂ with ⟨m2, q2⟩
            simp only [khObjsEqBool, Bool.and_eq_true, h_matchEq, h_intEq_iff, ih]
            constructor
            · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
            · intro h; injection h with hp hys; injection hp with hm hq; exact ⟨⟨hm, hq⟩, hys⟩
  have h_diffEq : ∀ d₁ d₂ : List ((ℕ × ℕ) × KhCobLinComb), khDiffEqBool d₁ d₂ = true ↔ d₁ = d₂ := by
    intro d₁
    induction d₁ with
    | nil => intro d₂; cases d₂ <;> simp [khDiffEqBool]
    | cons p₁ xs ih =>
        intro d₂; cases d₂ with
        | nil => simp [khDiffEqBool]
        | cons p₂ ys =>
            rcases p₁ with ⟨⟨s1, t1⟩, lc1⟩; rcases p₂ with ⟨⟨s2, t2⟩, lc2⟩
            simp only [khDiffEqBool, Bool.and_eq_true, Nat.beq_eq, h_lcEq, ih]
            constructor
            · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
            · intro h; injection h with hp hys; injection hp with hst hlc; injection hst with hs ht
              exact ⟨⟨⟨hs, ht⟩, hlc⟩, hys⟩
  have h_degsEq : ∀ ds₁ ds₂ : List KhTangleDeg, khDegsEqBool ds₁ ds₂ = true ↔ ds₁ = ds₂ := by
    intro ds₁
    induction ds₁ with
    | nil => intro ds₂; cases ds₂ <;> simp [khDegsEqBool]
    | cons d₁ xs ih =>
        intro ds₂; cases ds₂ with
        | nil => simp [khDegsEqBool]
        | cons d₂ ys =>
            rcases d₁ with ⟨h1, o1, df1⟩; rcases d₂ with ⟨h2, o2, df2⟩
            simp only [khDegsEqBool, Bool.and_eq_true, h_intEq_iff, h_objsEq, h_diffEq, ih]
            constructor
            · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
            · intro h; injection h with hd hys; cases hd; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, hys⟩
  have h_complexEq : ∀ T₁ T₂ : KhTangleComplex, khComplexEqBool T₁ T₂ = true ↔ T₁ = T₂ := by
    rintro ⟨fr1, dg1⟩ ⟨fr2, dg2⟩
    simp only [khComplexEqBool, Bool.and_eq_true, h_natListEq, h_degsEq]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; cases h; exact ⟨rfl, rfl⟩
  have h_wfStateEq : ∀ w₁ w₂ : KhWfState, khWfStateEqBool w₁ w₂ = true → w₁ = w₂ := by
    rintro ⟨p1, c1, a1⟩ ⟨p2, c2, a2⟩ h
    unfold khWfStateEqBool at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hp, hc⟩, ha⟩
    rw [(h_diffEq p1 p2).mp hp, (h_objsEq c1 c2).mp hc,
        h_optEq (fun _ _ h => Nat.beq_eq.mp h) a1 a2 ha]
  have h_trieEq : ∀ {α : Type} {eqV : α → α → Bool},
      (∀ x y, eqV x y = true → x = y) →
      ∀ t₁ t₂ : KhNatTrie α, khNatTrieEqBool eqV t₁ t₂ = true → t₁ = t₂ := by
    intro α eqV heq t₁
    induction t₁ with
    | empty => intro t₂ h; cases t₂ with | empty => rfl | node _ _ _ => cases h
    | node v1 l1 r1 ihl ihr =>
        intro t₂ h; cases t₂ with
        | empty => cases h
        | node v2 l2 r2 =>
            unfold khNatTrieEqBool at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨hv, hl⟩, hr⟩
            rw [h_optEq heq v1 v2 hv, ihl l2 hl, ihr r2 hr]
  have h_vec16Eq : ∀ {α : Type} {eqV : α → α → Bool},
      (∀ x y, eqV x y = true → x = y) →
      ∀ v₁ v₂ : KhVec16 α, khVec16EqBool eqV v₁ v₂ = true → v₁ = v₂ := by
    intro α eqV heq v₁ v₂ h
    rcases v₁ with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
    rcases v₂ with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    unfold khVec16EqBool at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    rw [heq _ _ h0, heq _ _ h1, heq _ _ h2, heq _ _ h3,
        heq _ _ h4, heq _ _ h5, heq _ _ h6, heq _ _ h7,
        heq _ _ h8, heq _ _ h9, heq _ _ h10, heq _ _ h11,
        heq _ _ h12, heq _ _ h13, heq _ _ h14, heq _ _ h15]
  have h_vec4096Eq : ∀ {α : Type} {eqV : α → α → Bool},
      (∀ x y, eqV x y = true → x = y) →
      ∀ v₁ v₂ : KhVec4096 α, khVec4096EqBool eqV v₁ v₂ = true → v₁ = v₂ :=
    fun heq => h_vec16Eq (h_vec16Eq (h_vec16Eq heq))

  have h_trieGetFast : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ),
      khTrieGetFast t k = khTrieGet t k := by
    intro α t
    induction t with
    | empty => intro _; rfl
    | node v l r ihl ihr =>
        intro k
        unfold khTrieGetFast khTrieGet
        cases Nat.beq k 0
        · change (match Nat.beq (k &&& 1) 0 with
                  | true => khTrieGetFast l (k >>> 1)
                  | false => khTrieGetFast r (k >>> 1)) = _
          cases Nat.beq (k &&& 1) 0 <;> simp [ihl, ihr]
        · rfl
  have h_trieMem : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (x : α),
      khTrieGetFast t k = some x → (k, x) ∈ khTrieToList t := by
    intro α t k x hget
    rw [h_trieGetFast] at hget
    have h_sub : ∀ (tr : KhNatTrie α) (base mult : ℕ) (acc : List (ℕ × α)) (p : ℕ × α),
        p ∈ acc → p ∈ khTrieToListAux tr base mult acc := by
      intro tr
      induction tr with
      | empty => intro _ _ _ _ hp; exact hp
      | node v l r ihl ihr =>
          intro base mult acc p hp
          unfold khTrieToListAux
          have hp1 := ihr (base + mult) (mult <<< 1) acc p hp
          have hp2 := ihl base (mult <<< 1) _ p hp1
          cases v with
          | none => exact hp2
          | some _ => exact List.mem_cons_of_mem _ hp2
    have h_aux : ∀ (tr : KhNatTrie α) (u base mult : ℕ) (acc : List (ℕ × α)),
        khTrieGet tr u = some x → (base + mult * u, x) ∈ khTrieToListAux tr base mult acc := by
      intro tr
      induction tr with
      | empty => intro _ _ _ _ h; cases h
      | node v l r ihl ihr =>
          intro u base mult acc h
          unfold khTrieGet at h
          unfold khTrieToListAux
          cases hu0 : Nat.beq u 0
          · have hmod : u &&& 1 = u % 2 := Nat.and_one_is_mod u
            have hdiv : u >>> 1 = u / 2 := Nat.shiftRight_eq_div_pow u 1
            have hsh : mult <<< 1 = mult * 2 := by simp [Nat.shiftLeft_eq]
            cases hu1 : Nat.beq (u &&& 1) 0
            · simp only [hu0, hu1, Bool.false_eq_true, ↓reduceIte] at h
              have hmod1 : u % 2 = 1 := by
                have hne : u &&& 1 ≠ 0 := (h_beq_f _ _).mp hu1
                omega
              have hmemR := ihr (u >>> 1) (base + mult) (mult <<< 1) acc h
              have hmemL := h_sub l base (mult <<< 1) _ _ hmemR
              have heq_idx : (base + mult) + (mult <<< 1) * (u >>> 1) = base + mult * u := by
                rw [hsh, hdiv]
                have hu_eq : u = 2 * (u / 2) + 1 := by omega
                conv_rhs => rw [hu_eq]
                ring
              rw [heq_idx] at hmemL
              cases v with
              | none => exact hmemL
              | some _ => exact List.mem_cons_of_mem _ hmemL
            · simp only [hu0, hu1, Bool.false_eq_true, ↓reduceIte] at h
              have hmod0 : u % 2 = 0 := by
                have heq0 : u &&& 1 = 0 := (h_beq_t _ _).mp hu1
                omega
              have hmemL := ihl (u >>> 1) base (mult <<< 1) (khTrieToListAux r (base + mult) (mult <<< 1) acc) h
              have heq_idx : base + (mult <<< 1) * (u >>> 1) = base + mult * u := by
                rw [hsh, hdiv]
                have hu_eq : u = 2 * (u / 2) := by omega
                conv_rhs => rw [hu_eq]
                ring
              rw [heq_idx] at hmemL
              cases v with
              | none => exact hmemL
              | some _ => exact List.mem_cons_of_mem _ hmemL
          · simp only [hu0, ↓reduceIte] at h
            have hu_eq : u = 0 := (h_beq_t u 0).mp hu0
            subst hu_eq; subst h
            simp only [Nat.mul_zero, Nat.add_zero, List.mem_cons, true_or]
    have h0 := h_aux t k 0 1 [] hget
    unfold khTrieToList
    simpa using h0

  have h_mkNode_get : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α) (k : ℕ),
      khTrieGet (khTrieMkNode v l r) k = khTrieGet (.node v l r) k := by
    intro α v l r k
    cases v <;> cases l <;> cases r <;>
      simp only [khTrieMkNode, khTrieGet] <;>
      cases Nat.beq k 0 <;> cases Nat.beq (k &&& 1) 0 <;> rfl
  have h_forceMkNode : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α),
      khForceMkNode v l r = some (khTrieMkNode v l r) := by
    intro α v l r; cases l <;> cases r <;> cases v <;> rfl
  have h_trieEmpty_get : ∀ {α : Type} (t : KhNatTrie α),
      khTrieIsEmpty t = true → ∀ k : ℕ, khTrieGet t k = none := by
    intro α t
    induction t with
    | empty => intro _ _; rfl
    | node v l r ihl ihr =>
        intro h k
        cases v with
        | some _ => cases h
        | none =>
            unfold khTrieIsEmpty at h
            have ⟨hl, hr⟩ := (Bool.and_eq_true _ _).mp h
            unfold khTrieGet
            cases Nat.beq k 0
            · cases Nat.beq (k &&& 1) 0 <;> simp [ihl hl, ihr hr]
            · rfl
  have h_trieSetAux_get : ∀ {α : Type} (fuel : ℕ) (t : KhNatTrie α) (k : ℕ)
      (val : Option α) (k' : ℕ),
      k < fuel → khTrieGet (khTrieSetAux fuel t k val) k' =
        if k' = k then val else khTrieGet t k' := by
    intro α fuel
    induction fuel with
    | zero => intro _ _ _ _ hk; omega
    | succ fuel ih =>
        intro t k val k' hk
        have hk_div : k ≠ 0 → k >>> 1 < fuel := by
          intro hne
          rw [Nat.shiftRight_eq_div_pow k 1]
          omega
        cases t with
        | empty =>
            cases k with
            | zero =>
                cases val <;> simp only [khTrieSetAux, khTrieGet] <;>
                  cases hk' : Nat.beq k' 0
                · have hne : k' ≠ 0 := (h_beq_f k' 0).mp hk'; simp [hne]
                · have heq : k' = 0 := (h_beq_t k' 0).mp hk'; simp [heq]
                · have hne : k' ≠ 0 := (h_beq_f k' 0).mp hk'; simp [hne]
                · have heq : k' = 0 := (h_beq_t k' 0).mp hk'; simp [heq]
            | succ km =>
                cases val with
                | none =>
                    simp only [khTrieSetAux, khTrieGet]
                    have : (if k' = km + 1 then (none : Option α) else none) = none := ite_self _
                    exact this.symm
                | some v =>
                    simp only [khTrieSetAux]
                    have hk_ne : km + 1 ≠ 0 := Nat.succ_ne_zero km
                    have h_mod_k : (km + 1) &&& 1 = (km + 1) % 2 := Nat.and_one_is_mod _
                    have h_div_k : (km + 1) >>> 1 = (km + 1) / 2 := Nat.shiftRight_eq_div_pow _ 1
                    cases hb : Nat.beq ((km + 1) &&& 1) 0 <;>
                      simp only [Bool.false_eq_true, ↓reduceIte, h_mkNode_get, khTrieGet] <;>
                      cases hk'0 : Nat.beq k' 0
                    · have hk'_ne : k' ≠ 0 := (h_beq_f k' 0).mp hk'0
                      have h_mod_k' : k' &&& 1 = k' % 2 := Nat.and_one_is_mod _
                      have h_div_k' : k' >>> 1 = k' / 2 := Nat.shiftRight_eq_div_pow _ 1
                      have hk_odd : (km + 1) % 2 = 1 := by
                        have := (h_beq_f _ _).mp hb; omega
                      cases hb' : Nat.beq (k' &&& 1) 0
                      · simp only [Bool.false_eq_true, ↓reduceIte, ih .empty _ _ _ (hk_div hk_ne), khTrieGet]
                        have hk'_odd : k' % 2 = 1 := by
                          have := (h_beq_f _ _).mp hb'; omega
                        have hiff : (k' >>> 1 = (km + 1) >>> 1) ↔ k' = km + 1 := by
                          rw [h_div_k', h_div_k]; omega
                        simp [hiff]
                      · simp only [↓reduceIte, khTrieGet]
                        have hk'_even : k' % 2 = 0 := by
                          have := (h_beq_t _ _).mp hb'; omega
                        have hne' : k' ≠ km + 1 := by omega
                        simp [hne']
                    · have hk'_eq0 : k' = 0 := (h_beq_t k' 0).mp hk'0
                      subst hk'_eq0; simp
                    · have hk'_ne : k' ≠ 0 := (h_beq_f k' 0).mp hk'0
                      have h_mod_k' : k' &&& 1 = k' % 2 := Nat.and_one_is_mod _
                      have h_div_k' : k' >>> 1 = k' / 2 := Nat.shiftRight_eq_div_pow _ 1
                      have hk_even : (km + 1) % 2 = 0 := by
                        have := (h_beq_t _ _).mp hb; omega
                      cases hb' : Nat.beq (k' &&& 1) 0
                      · simp only [Bool.false_eq_true, ↓reduceIte, khTrieGet]
                        have hk'_odd : k' % 2 = 1 := by
                          have := (h_beq_f _ _).mp hb'; omega
                        have hne' : k' ≠ km + 1 := by omega
                        simp [hne']
                      · simp only [↓reduceIte, ih .empty _ _ _ (hk_div hk_ne), khTrieGet]
                        have hk'_even : k' % 2 = 0 := by
                          have := (h_beq_t _ _).mp hb'; omega
                        have hiff : (k' >>> 1 = (km + 1) >>> 1) ↔ k' = km + 1 := by
                          rw [h_div_k', h_div_k]; omega
                        simp [hiff]
                    · have hk'_eq0 : k' = 0 := (h_beq_t k' 0).mp hk'0
                      subst hk'_eq0; simp
        | node v l r =>
            cases k with
            | zero =>
                simp only [khTrieSetAux, h_mkNode_get, khTrieGet]
                cases hk'0 : Nat.beq k' 0
                · have hne : k' ≠ 0 := (h_beq_f k' 0).mp hk'0; simp [hne]
                · have heq : k' = 0 := (h_beq_t k' 0).mp hk'0; simp [heq]
            | succ km =>
                simp only [khTrieSetAux]
                have hk_ne : km + 1 ≠ 0 := Nat.succ_ne_zero km
                have h_mod_k : (km + 1) &&& 1 = (km + 1) % 2 := Nat.and_one_is_mod _
                have h_div_k : (km + 1) >>> 1 = (km + 1) / 2 := Nat.shiftRight_eq_div_pow _ 1
                cases hb : Nat.beq ((km + 1) &&& 1) 0 <;>
                  simp only [Bool.false_eq_true, ↓reduceIte, h_mkNode_get, khTrieGet] <;>
                  cases hk'0 : Nat.beq k' 0
                · have h_mod_k' : k' &&& 1 = k' % 2 := Nat.and_one_is_mod _
                  have h_div_k' : k' >>> 1 = k' / 2 := Nat.shiftRight_eq_div_pow _ 1
                  have hk_odd : (km + 1) % 2 = 1 := by
                    have := (h_beq_f _ _).mp hb; omega
                  cases hb' : Nat.beq (k' &&& 1) 0
                  · simp only [Bool.false_eq_true, ↓reduceIte, ih r _ _ _ (hk_div hk_ne)]
                    have hk'_odd : k' % 2 = 1 := by
                      have := (h_beq_f _ _).mp hb'; omega
                    have hiff : (k' >>> 1 = (km + 1) >>> 1) ↔ k' = km + 1 := by
                      rw [h_div_k', h_div_k]; omega
                    simp [hiff]
                  · simp only [↓reduceIte]
                    have hk'_even : k' % 2 = 0 := by
                      have := (h_beq_t _ _).mp hb'; omega
                    have hne' : k' ≠ km + 1 := by omega
                    simp [hne']
                · have hk'_eq0 : k' = 0 := (h_beq_t k' 0).mp hk'0
                  subst hk'_eq0; simp
                · have h_mod_k' : k' &&& 1 = k' % 2 := Nat.and_one_is_mod _
                  have h_div_k' : k' >>> 1 = k' / 2 := Nat.shiftRight_eq_div_pow _ 1
                  have hk_even : (km + 1) % 2 = 0 := by
                    have := (h_beq_t _ _).mp hb; omega
                  cases hb' : Nat.beq (k' &&& 1) 0
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hk'_odd : k' % 2 = 1 := by
                      have := (h_beq_f _ _).mp hb'; omega
                    have hne' : k' ≠ km + 1 := by omega
                    simp [hne']
                  · simp only [↓reduceIte, ih l _ _ _ (hk_div hk_ne)]
                    have hk'_even : k' % 2 = 0 := by
                      have := (h_beq_t _ _).mp hb'; omega
                    have hiff : (k' >>> 1 = (km + 1) >>> 1) ↔ k' = km + 1 := by
                      rw [h_div_k', h_div_k]; omega
                    simp [hiff]
                · have hk'_eq0 : k' = 0 := (h_beq_t k' 0).mp hk'0
                  subst hk'_eq0; simp
  have h_trieSet_get : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
      khTrieGet (khTrieSet t k val) k' = if k' = k then val else khTrieGet t k' :=
    fun t k val k' => h_trieSetAux_get (k + 1) t k val k' (Nat.lt_succ_self k)

  have h_strictSetAux_eq : ∀ {α : Type} {rf : α → Option α},
      (∀ x, rf x = some x) →
      ∀ (fuel : ℕ) (t : KhNatTrie α) (k : ℕ) (val : Option α) (t' : KhNatTrie α),
        khStrictSetAux rf fuel t k val = some t' →
        ∀ k' : ℕ, khTrieGet t' k' = if k' = k then val else khTrieGet t k' := by
    intro α rf hrf fuel
    induction fuel with
    | zero => intro _ _ _ _ h; cases h
    | succ fuel ih =>
        intro t k val t' h k'
        unfold khStrictSetAux at h
        cases t with
        | empty =>
            cases val with
            | none =>
                rw [← Option.some.inj h]
                simp [khTrieGet, ite_self]
            | some v =>
                cases hk0 : Nat.beq k 0
                · rw [hk0] at h
                  have hk_ne : k ≠ 0 := (h_beq_f k 0).mp hk0
                  have h_mod_k : k &&& 1 = k % 2 := Nat.and_one_is_mod k
                  have h_div_k : k >>> 1 = k / 2 := Nat.shiftRight_eq_div_pow k 1
                  change (match Nat.beq (k &&& 1) 0 with
                    | true =>
                        match khStrictSetAux rf fuel .empty (k >>> 1) (some v) with
                        | some l' => khForceMkNode none l' .empty
                        | none => none
                    | false =>
                        match khStrictSetAux rf fuel .empty (k >>> 1) (some v) with
                        | some r' => khForceMkNode none .empty r'
                        | none => none) = some t' at h
                  cases hb : Nat.beq (k &&& 1) 0
                  · cases hsub : khStrictSetAux rf fuel .empty (k >>> 1) (some v) with
                    | none => simp only [hb, hsub] at h; cases h
                    | some r' =>
                        simp only [hb, hsub, h_forceMkNode] at h
                        rw [← Option.some.inj h, h_mkNode_get, khTrieGet]
                        cases hk'0 : Nat.beq k' 0
                        · have hk_odd : k % 2 = 1 := by have := (h_beq_f _ _).mp hb; omega
                          have h_mod_k' : k' &&& 1 = k' % 2 := Nat.and_one_is_mod k'
                          have h_div_k' : k' >>> 1 = k' / 2 := Nat.shiftRight_eq_div_pow k' 1
                          cases hb' : Nat.beq (k' &&& 1) 0
                          · simp only [hk'0, hb', Bool.false_eq_true, ↓reduceIte, ih .empty _ _ r' hsub, khTrieGet]
                            have hk'_odd : k' % 2 = 1 := by have := (h_beq_f _ _).mp hb'; omega
                            have hiff : (k' >>> 1 = k >>> 1) ↔ k' = k := by rw [h_div_k', h_div_k]; omega
                            simp [hiff]
                          · simp only [hk'0, hb', Bool.false_eq_true, ↓reduceIte, khTrieGet]
                            have hk'_even : k' % 2 = 0 := by have := (h_beq_t _ _).mp hb'; omega
                            have hne' : k' ≠ k := by omega
                            simp [hne']
                        · have hk'_eq0 : k' = 0 := (h_beq_t k' 0).mp hk'0
                          subst hk'_eq0; simp [Ne.symm hk_ne, khTrieGet]
                  · cases hsub : khStrictSetAux rf fuel .empty (k >>> 1) (some v) with
                    | none => simp only [hb, hsub] at h; cases h
                    | some l' =>
                        simp only [hb, hsub, h_forceMkNode] at h
                        rw [← Option.some.inj h, h_mkNode_get, khTrieGet]
                        cases hk'0 : Nat.beq k' 0
                        · have hk_even : k % 2 = 0 := by have := (h_beq_t _ _).mp hb; omega
                          have h_mod_k' : k' &&& 1 = k' % 2 := Nat.and_one_is_mod k'
                          have h_div_k' : k' >>> 1 = k' / 2 := Nat.shiftRight_eq_div_pow k' 1
                          cases hb' : Nat.beq (k' &&& 1) 0
                          · simp only [hk'0, hb', Bool.false_eq_true, ↓reduceIte, khTrieGet]
                            have hk'_odd : k' % 2 = 1 := by have := (h_beq_f _ _).mp hb'; omega
                            have hne' : k' ≠ k := by omega
                            simp [hne']
                          · simp only [hk'0, hb', Bool.false_eq_true, ↓reduceIte, ih .empty _ _ l' hsub, khTrieGet]
                            have hk'_even : k' % 2 = 0 := by have := (h_beq_t _ _).mp hb'; omega
                            have hiff : (k' >>> 1 = k >>> 1) ↔ k' = k := by rw [h_div_k', h_div_k]; omega
                            simp [hiff]
                        · have hk'_eq0 : k' = 0 := (h_beq_t k' 0).mp hk'0
                          subst hk'_eq0; simp [Ne.symm hk_ne, khTrieGet]
                · simp only [hk0, hrf v] at h
                  have hk_eq : k = 0 := (h_beq_t k 0).mp hk0
                  subst hk_eq
                  rw [← Option.some.inj h]
                  simp only [khTrieGet]
                  cases hk'0 : Nat.beq k' 0
                  · have hne : k' ≠ 0 := (h_beq_f k' 0).mp hk'0; simp [hk'0, hne]
                  · have heq : k' = 0 := (h_beq_t k' 0).mp hk'0; simp [heq]
        | node v l r =>
            cases hk0 : Nat.beq k 0
            · simp only [hk0] at h
              have hk_ne : k ≠ 0 := (h_beq_f k 0).mp hk0
              have h_mod_k : k &&& 1 = k % 2 := Nat.and_one_is_mod k
              have h_div_k : k >>> 1 = k / 2 := Nat.shiftRight_eq_div_pow k 1
              change (match Nat.beq (k &&& 1) 0 with
                | true =>
                    match khStrictSetAux rf fuel l (k >>> 1) val with
                    | some l' => khForceMkNode v l' r
                    | none => none
                | false =>
                    match khStrictSetAux rf fuel r (k >>> 1) val with
                    | some r' => khForceMkNode v l r'
                    | none => none) = some t' at h
              cases hb : Nat.beq (k &&& 1) 0
              · cases hsub : khStrictSetAux rf fuel r (k >>> 1) val with
                | none => simp only [hb, hsub] at h; cases h
                | some r' =>
                    simp only [hb, hsub, h_forceMkNode] at h
                    simp only [← Option.some.inj h, h_mkNode_get, khTrieGet]
                    cases hk'0 : Nat.beq k' 0
                    · have hk_odd : k % 2 = 1 := by have := (h_beq_f _ _).mp hb; omega
                      have h_mod_k' : k' &&& 1 = k' % 2 := Nat.and_one_is_mod k'
                      have h_div_k' : k' >>> 1 = k' / 2 := Nat.shiftRight_eq_div_pow k' 1
                      cases hb' : Nat.beq (k' &&& 1) 0
                      · simp only [hk'0, hb', Bool.false_eq_true, ↓reduceIte, ih r _ _ r' hsub]
                        have hk'_odd : k' % 2 = 1 := by have := (h_beq_f _ _).mp hb'; omega
                        have hiff : (k' >>> 1 = k >>> 1) ↔ k' = k := by rw [h_div_k', h_div_k]; omega
                        simp [hiff]
                      · simp only [hk'0, hb', Bool.false_eq_true, ↓reduceIte]
                        have hk'_even : k' % 2 = 0 := by have := (h_beq_t _ _).mp hb'; omega
                        have hne' : k' ≠ k := by omega
                        simp [hne']
                    · have hk'_eq0 : k' = 0 := (h_beq_t k' 0).mp hk'0
                      subst hk'_eq0; simp [Ne.symm hk_ne]
              · cases hsub : khStrictSetAux rf fuel l (k >>> 1) val with
                | none => simp only [hb, hsub] at h; cases h
                | some l' =>
                    simp only [hb, hsub, h_forceMkNode] at h
                    simp only [← Option.some.inj h, h_mkNode_get, khTrieGet]
                    cases hk'0 : Nat.beq k' 0
                    · have hk_even : k % 2 = 0 := by have := (h_beq_t _ _).mp hb; omega
                      have h_mod_k' : k' &&& 1 = k' % 2 := Nat.and_one_is_mod k'
                      have h_div_k' : k' >>> 1 = k' / 2 := Nat.shiftRight_eq_div_pow k' 1
                      cases hb' : Nat.beq (k' &&& 1) 0
                      · simp only [hk'0, hb', Bool.false_eq_true, ↓reduceIte]
                        have hk'_odd : k' % 2 = 1 := by have := (h_beq_f _ _).mp hb'; omega
                        have hne' : k' ≠ k := by omega
                        simp [hne']
                      · simp only [hk'0, hb', Bool.false_eq_true, ↓reduceIte, ih l _ _ l' hsub]
                        have hk'_even : k' % 2 = 0 := by have := (h_beq_t _ _).mp hb'; omega
                        have hiff : (k' >>> 1 = k >>> 1) ↔ k' = k := by rw [h_div_k', h_div_k]; omega
                        simp [hiff]
                    · have hk'_eq0 : k' = 0 := (h_beq_t k' 0).mp hk'0
                      subst hk'_eq0; simp [Ne.symm hk_ne]
            · simp only [hk0] at h
              have hk_eq : k = 0 := (h_beq_t k 0).mp hk0
              subst hk_eq
              cases val with
              | none =>
                  simp only [h_forceMkNode] at h
                  simp only [← Option.some.inj h, h_mkNode_get, khTrieGet]
                  cases hk'0 : Nat.beq k' 0
                  · have hne : k' ≠ 0 := (h_beq_f k' 0).mp hk'0; simp [hk'0, hne]
                  · have heq : k' = 0 := (h_beq_t k' 0).mp hk'0; simp [heq]
              | some x =>
                  simp only [hrf x, h_forceMkNode] at h
                  simp only [← Option.some.inj h, h_mkNode_get, khTrieGet]
                  cases hk'0 : Nat.beq k' 0
                  · have hne : k' ≠ 0 := (h_beq_f k' 0).mp hk'0; simp [hk'0, hne]
                  · have heq : k' = 0 := (h_beq_t k' 0).mp hk'0; simp [heq]

  have h_strictSetOpt_get : ∀ {α : Type} {rf : α → Option α},
      (∀ x, rf x = some x) →
      ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α) (t' : KhNatTrie α),
        khStrictSetOpt rf t k val = some t' →
        ∀ k' : ℕ, khTrieGetFast t' k' = if k' = k then val else khTrieGetFast t k' := by
    intro α rf hrf t k val t' h k'
    unfold khStrictSetOpt at h
    cases hb : Nat.ble k 1073741823
    · rw [hb] at h; cases h
    · rw [hb] at h
      rw [h_trieGetFast, h_trieGetFast]
      exact h_strictSetAux_eq hrf 31 t k val t' h k'
  have h_strictSet_force : ∀ {α : Type} (rf : α → Option α) (t : KhNatTrie α)
      (k : ℕ) (val : Option α),
      khStrictSetForceOpt rf t k val = some (khStrictSet rf t k val) := by
    intro α rf t k val
    unfold khStrictSetForceOpt khStrictSet
    cases khStrictSetOpt rf t k val <;> simp [h_rTrie_id]
  have h_strictSet_get : ∀ {α : Type} {rf : α → Option α},
      (∀ x, rf x = some x) →
      ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
        khTrieGetFast (khStrictSet rf t k val) k' =
          if k' = k then val else khTrieGetFast t k' := by
    intro α rf hrf t k val k'
    unfold khStrictSet
    cases hopt : khStrictSetOpt rf t k val with
    | some x => exact h_strictSetOpt_get hrf t k val x hopt k'
    | none =>
        rw [h_trieGetFast, h_trieGetFast]
        exact h_trieSet_get t k val k'

  have h_strictSet2_force : ∀ {α : Type} (rf : α → Option α)
      (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α),
      khStrictSet2ForceOpt rf t k1 k2 val = some (khStrictSet2 rf t k1 k2 val) := by
    intro α rf t k1 k2 val
    unfold khStrictSet2ForceOpt khStrictSet2
    cases khStrictSet2Opt rf t k1 k2 val <;> simp [h_rTrie_id]
  have h_strictSet2_get : ∀ {α : Type} {rf : α → Option α},
      (∀ x, rf x = some x) →
      ∀ (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α) (k1' k2' : ℕ),
        khTrieGet2Fast (khStrictSet2 rf t k1 k2 val) k1' k2' =
          if k1' = k1 ∧ k2' = k2 then val else khTrieGet2Fast t k1' k2' := by
    intro α rf hrf t k1 k2 val k1' k2'
    unfold khStrictSet2
    have h_sub_get : ∀ u : ℕ, khTrieGetFast ((khTrieGetFast t k1).getD .empty) u = khTrieGet2Fast t k1 u := by
      intro u; unfold khTrieGet2Fast; cases khTrieGetFast t k1 <;> rfl
    cases hopt2 : khStrictSet2Opt rf t k1 k2 val with
    | some x =>
        unfold khStrictSet2Opt at hopt2
        dsimp only at hopt2
        cases hsub : khStrictSetOpt rf ((khTrieGetFast t k1).getD .empty) k2 val with
        | none => rw [hsub] at hopt2; cases hopt2
        | some t2 =>
            rw [hsub] at hopt2
            have ht2_get : ∀ u, khTrieGetFast t2 u = if u = k2 then val else khTrieGet2Fast t k1 u := by
              intro u
              rw [h_strictSetOpt_get hrf _ k2 val t2 hsub u, h_sub_get]
            have hx_get := h_strictSetOpt_get h_rTrie_id t k1
              (match khTrieIsNil t2 with | true => none | false => some t2) x hopt2 k1'
            unfold khTrieGet2Fast
            rw [hx_get]
            by_cases hk1 : k1' = k1
            · subst hk1
              simp only [↓reduceIte, true_and]
              cases hnil : khTrieIsNil t2
              · dsimp only
                exact ht2_get k2'
              · dsimp only
                have ht2_emp : t2 = .empty := by cases t2 with | empty => rfl | node _ _ _ => cases hnil
                have h0 := ht2_get k2'
                rw [ht2_emp] at h0
                exact h0
            · simp [hk1]
    | none =>
        unfold khTrieSet2
        by_cases hk1 : k1' = k1
        · subst hk1
          simp only [true_and]
          have ht2_get : ∀ u, khTrieGet (khTrieSet ((khTrieGet t k1').getD .empty) k2 val) u =
              if u = k2 then val else khTrieGet2Fast t k1' u := by
            intro u
            rw [h_trieSet_get, ← h_trieGetFast, ← h_trieGetFast, h_sub_get]
          conv_lhs => unfold khTrieGet2Fast
          rw [h_trieGetFast, h_trieSet_get]
          simp only [↓reduceIte]
          cases hemp : khTrieIsEmpty (khTrieSet ((khTrieGet t k1').getD .empty) k2 val)
          · simp only [Bool.false_eq_true, ↓reduceIte, h_trieGetFast]
            exact ht2_get k2'
          · simp only [↓reduceIte]
            have h0 := h_trieEmpty_get _ hemp k2'
            rw [ht2_get k2'] at h0
            exact h0.symm
        · simp only [hk1, false_and, ↓reduceIte]
          unfold khTrieGet2Fast
          rw [h_trieGetFast (khTrieSet _ _ _), h_trieSet_get]
          simp only [hk1, ↓reduceIte, ← h_trieGetFast]

  have h_ctz_lt : ∀ (k n base : ℕ), khCtzBin k n base < base + 2 ^ k := by
    intro k
    induction k with
    | zero => intro _ base; simp [khCtzBin]
    | succ k ih =>
        intro n base
        unfold khCtzBin
        dsimp only
        have hsh : Nat.shiftLeft 1 k = 2 ^ k := by
          change 1 <<< k = 2 ^ k
          rw [Nat.shiftLeft_eq, one_mul]
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        cases hb : Nat.beq (Nat.shiftLeft (Nat.shiftRight n (Nat.shiftLeft 1 k)) (Nat.shiftLeft 1 k)) n
        · dsimp only
          have h1 := ih n base
          omega
        · dsimp only
          have h1 := ih (Nat.shiftRight n (Nat.shiftLeft 1 k)) (base + 2 ^ k)
          have hadd : Nat.add base (Nat.shiftLeft 1 k) = base + 2 ^ k := by
            change base + Nat.shiftLeft 1 k = base + 2 ^ k
            rw [hsh]
          rw [hadd]
          omega

  have h_shift_or_lt : ∀ {a b m k : ℕ}, a < 2 ^ m → b < 2 ^ k →
      (a <<< k) ||| b < 2 ^ (m + k) := by
    intro a b m k ha hb
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos k)
    · exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (Nat.le_add_left k m))

  have h_shift_or_inj : ∀ {k a₁ b₁ a₂ b₂ : ℕ},
      b₁ < 2 ^ k → b₂ < 2 ^ k → (a₁ <<< k) ||| b₁ = (a₂ <<< k) ||| b₂ →
      a₁ = a₂ ∧ b₁ = b₂ := by
    intro k a₁ b₁ a₂ b₂ hb₁ hb₂ heq
    have h_hi : ∀ (a b : ℕ) (i : ℕ), b < 2 ^ k → ((a <<< k) ||| b).testBit (k + i) = a.testBit i := by
      intro a b i hb
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : decide (k + i ≥ k) = true := decide_eq_true (Nat.le_add_right k i)
      have hsub : k + i - k = i := Nat.add_sub_cancel_left k i
      have hblt : b.testBit (k + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k i)))
      rw [hge, hsub, hblt, Bool.true_and, Bool.or_false]
    have ha : a₁ = a₂ := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [← h_hi a₁ b₁ i hb₁, ← h_hi a₂ b₂ i hb₂, heq]
    have hb : b₁ = b₂ := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < k
      · have h_lo : ∀ (a b : ℕ), ((a <<< k) ||| b).testBit i = b.testBit i := by
          intro a b
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          have hnge : decide (i ≥ k) = false := decide_eq_false (by omega)
          rw [hnge, Bool.false_and, Bool.false_or]
        rw [← h_lo a₁ b₁, ← h_lo a₂ b₂, heq]
      · have h1 : b₁.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb₁ (Nat.pow_le_pow_right (by decide) (by omega)))
        have h2 : b₂.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb₂ (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h1, h2]
    exact ⟨ha, hb⟩

  
  have h_s2 :
      ((∀ a b : KhAttachSliceState, khAttachStateEqBool a b = true → a = b) ∧
       (∀ (hdr : KhAttachHeader5) (nh : ℤ)
          (l₁ l₂ : List ((ℕ × ℕ) × KhCobLinComb)) (st : KhAttachSliceState),
          khCheckHdrMidsBool hdr = true →
          khRunAttachHfSlice hdr nh (l₁ ++ l₂) st =
            (khRunAttachHfSlice hdr nh l₁ st).bind (khRunAttachHfSlice hdr nh l₂)) ∧
       (∀ (T_prev : KhTangleComplex) (hdr : KhAttachHeader5)
          (c : Crossing) (win : Option (ℤ × ℤ)) (nh : ℤ)
          (nO_raw : ℕ) (tmaskOpt : Option ℕ)
          (st₁ st₂ : KhAttachSliceState) (dH : List ((ℕ × ℕ) × KhCobLinComb)),
          khCheckHdrMidsBool hdr = true →
          khRunAttachStep1 T_prev hdr nh = some st₁ →
          khRunAttachHfSlice hdr nh (khGetDiff T_prev (Int.sub nh hdr.h0)) st₁ = some st₂ →
          khFinishAttachFromState hdr nh nO_raw tmaskOpt st₂ = some dH →
          khEvalFilteredAttach T_prev hdr c win nh nO_raw tmaskOpt = dH)) ∧
      (∀ (T_prev : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) (hdr : KhAttachHeader5),
         khBuildAttachHeader5 T_prev c win = some hdr →
         khCheckHdrMidsBool hdr = true →
         khFastAttachAll5 T_prev c win = khFastAttach5 T_prev c win) := by
    have h_attEq : ∀ a b : KhAttachSliceState, khAttachStateEqBool a b = true → a = b := by
      rintro ⟨rv1, act1⟩ ⟨rv2, act2⟩ h
      unfold khAttachStateEqBool at h
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      rw [h_vec4096Eq (h_trieEq (fun _ _ hx => Nat.beq_eq.mp hx)) rv1 rv2 h1,
          h_trieEq (fun _ _ hx => (h_boolEq _ _).mp hx) act1 act2 h2]

    let ValidMidWord (nO mw : ℕ) : Prop :=
      ∀ idx < nO, Nat.land (Nat.shiftRight mw (Nat.shiftLeft idx 4)) 65535 < 256
    have h_hdr_mid : ∀ (hdr : KhAttachHeader5) (z : ℤ),
        khCheckHdrMidsBool hdr = true →
        let p := (khTrieGetFast hdr.midWordsTrie (khEncodeInt z)).getD (0, 0)
        ValidMidWord p.1 p.2 := by
      intro hdr z hchk
      unfold khCheckHdrMidsBool at hchk
      have ⟨_, hall⟩ := (Bool.and_eq_true _ _).mp hchk
      dsimp only
      cases hget : khTrieGetFast hdr.midWordsTrie (khEncodeInt z) with
      | none =>
          intro idx hlt; dsimp only [Option.getD] at hlt; omega
      | some pmw =>
          rcases pmw with ⟨nO, mw⟩
          dsimp only [Option.getD]
          intro idx hidx
          have hmem := h_trieMem hdr.midWordsTrie (khEncodeInt z) (nO, mw) hget
          have hp := List.all_eq_true.mp hall _ hmem
          dsimp only at hp
          have hi := List.all_eq_true.mp hp idx (List.mem_range.mpr hidx)
          have hle := (h_ble_t _ 256).mp hi
          change (mw.shiftRight (idx.shiftLeft 4)).land 65535 + 1 ≤ 256 at hle
          omega

    let mkTKey (m0 m1 : ℕ) (res : Bool) : ℕ :=
      Nat.lor (Nat.shiftLeft m0 9) (Nat.lor (Nat.shiftLeft m1 1) (match res with | true => 1 | false => 0))
    have h_tkey_inj : ∀ {m0 m1 m0' m1' : ℕ} {res res' : Bool},
        m0 < 256 → m1 < 256 → m0' < 256 → m1' < 256 →
        mkTKey m0 m1 res = mkTKey m0' m1' res' →
        m0 = m0' ∧ m1 = m1' ∧ res = res' := by
      intro m0 m1 m0' m1' res res' hm0 hm1 hm0' hm1' heq
      cases res <;> cases res' <;> dsimp only [mkTKey] at heq
      · obtain ⟨hm0_eq, hrest⟩ := @h_shift_or_inj 9 m0 ((m1 <<< 1) ||| 0) m0' ((m1' <<< 1) ||| 0)
          (h_shift_or_lt (m := 8) (k := 1) hm1 (by decide))
          (h_shift_or_lt (m := 8) (k := 1) hm1' (by decide)) heq
        obtain ⟨hm1_eq, _⟩ := @h_shift_or_inj 1 m1 0 m1' 0 (by decide) (by decide) hrest
        exact ⟨hm0_eq, hm1_eq, rfl⟩
      · obtain ⟨_, hrest⟩ := @h_shift_or_inj 9 m0 ((m1 <<< 1) ||| 0) m0' ((m1' <<< 1) ||| 1)
          (h_shift_or_lt (m := 8) (k := 1) hm1 (by decide))
          (h_shift_or_lt (m := 8) (k := 1) hm1' (by decide)) heq
        obtain ⟨_, h01⟩ := @h_shift_or_inj 1 m1 0 m1' 1 (by decide) (by decide) hrest
        cases h01
      · obtain ⟨_, hrest⟩ := @h_shift_or_inj 9 m0 ((m1 <<< 1) ||| 1) m0' ((m1' <<< 1) ||| 0)
          (h_shift_or_lt (m := 8) (k := 1) hm1 (by decide))
          (h_shift_or_lt (m := 8) (k := 1) hm1' (by decide)) heq
        obtain ⟨_, h10⟩ := @h_shift_or_inj 1 m1 1 m1' 0 (by decide) (by decide) hrest
        cases h10
      · obtain ⟨hm0_eq, hrest⟩ := @h_shift_or_inj 9 m0 ((m1 <<< 1) ||| 1) m0' ((m1' <<< 1) ||| 1)
          (h_shift_or_lt (m := 8) (k := 1) hm1 (by decide))
          (h_shift_or_lt (m := 8) (k := 1) hm1' (by decide)) heq
        obtain ⟨hm1_eq, _⟩ := @h_shift_or_inj 1 m1 1 m1' 1 (by decide) (by decide) hrest
        exact ⟨hm0_eq, hm1_eq, rfl⟩

    let expTopo (hdr : KhAttachHeader5) (m0 m1 : ℕ) (res : Bool) : Option (List KhHorizCompDesc) :=
      let sm0 := match res with | false => (khVec256Get hdr.smVec m0).1 | true => (khVec256Get hdr.smVec m0).2
      let sm1 := match res with | false => (khVec256Get hdr.smVec m1).1 | true => (khVec256Get hdr.smVec m1).2
      khBuildHorizTopo hdr.bPrev
        (khCyclesOfMatchingsFast (khVec256Get hdr.mVec m0) (khVec256Get hdr.mVec m1))
        (khCyclesOfMatchingsFast sm0.mNew sm1.mNew) sm0 sm1 res res
    let expVal (tp : Option (List KhHorizCompDesc)) (mF : ℕ) : Option (List ((ℕ × ℕ) × ℕ)) :=
      match khPackQuadsByBB (khEvalHorizTopo tp mF) 1 (khVec16Const 0) 0 with
      | none => none
      | some (bbV, bbM) => some (khExtractBBVecAux 16 bbM bbV [])
    let ValidTopoC (hdr : KhAttachHeader5) (tc : KhNatTrie (Option (List KhHorizCompDesc))) : Prop :=
      ∀ m0 < 256, ∀ m1 < 256, ∀ res tp,
        khTrieGetFast tc (mkTKey m0 m1 res) = some tp → tp = expTopo hdr m0 m1 res
    let ValidValC (hdr : KhAttachHeader5) (vc : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))) : Prop :=
      ∀ m0 < 256, ∀ m1 < 256, ∀ res mF bb,
        khTrieGet2Fast vc (mkTKey m0 m1 res) mF = some bb →
        expVal (expTopo hdr m0 m1 res) mF = some bb
    have h_vt_emp : ∀ hdr, ValidTopoC hdr .empty := by intro _ _ _ _ _ _ _ h; cases h
    have h_vv_emp : ∀ hdr, ValidValC hdr .empty := by intro _ _ _ _ _ _ _ _ h; cases h

    let rfTopo : Option (List KhHorizCompDesc) → Option (Option (List KhHorizCompDesc)) :=
      khReifyOpt (khReifyHead some)
    let rfBB : List ((ℕ × ℕ) × ℕ) → Option (List ((ℕ × ℕ) × ℕ)) :=
      khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) khPingBigNat)
    have h_rfTopo_id : ∀ x, rfTopo x = some x := h_rOpt_id (h_rHead_id (fun _ => rfl))
    have h_rfBB_id : ∀ x, rfBB x = some x :=
      h_rList_id (h_rPair_id (h_rPair_id h_rNat_id h_rNat_id) h_pingNat_id)

    have h_lc_sim : ∀ (hdr : KhAttachHeader5) (m0 m1 : ℕ) (res : Bool),
        m0 < 256 → m1 < 256 →
        ∀ (lc : KhCobLinComb) (pv : KhVec16 ℕ) (pm : ℕ)
          (vc₁ vc₂ : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))),
          ValidValC hdr vc₁ → ValidValC hdr vc₂ →
          ((khAttachHorizResLoop.lcLoop (mkTKey m0 m1 res) (expTopo hdr m0 m1 res) rfBB lc pv pm vc₁).map
             (fun x => (x.1, x.2.1)) =
           (khAttachHorizResLoop.lcLoop (mkTKey m0 m1 res) (expTopo hdr m0 m1 res) rfBB lc pv pm vc₂).map
             (fun x => (x.1, x.2.1))) ∧
          (∀ pv' pm' vc₁',
             khAttachHorizResLoop.lcLoop (mkTKey m0 m1 res) (expTopo hdr m0 m1 res) rfBB lc pv pm vc₁ =
               some (pv', pm', vc₁') →
             ValidValC hdr vc₁') := by
      intro hdr m0 m1 res hm0 hm1 lc
      have h_lc_step : ∀ (mF : ℕ) (pos : Bool) (cn cd : ℕ) (tl : List (ℕ × KhFrac))
          (pv : KhVec16 ℕ) (pm : ℕ) (vc : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))),
          ValidValC hdr vc →
          (expVal (expTopo hdr m0 m1 res) mF = none →
             khAttachHorizResLoop.lcLoop (mkTKey m0 m1 res) (expTopo hdr m0 m1 res) rfBB
               ((mF, (pos, cn, cd)) :: tl) pv pm vc = none) ∧
          (∀ bb, expVal (expTopo hdr m0 m1 res) mF = some bb →
             ∃ vc', ValidValC hdr vc' ∧
               ∀ w4, w4 = Nat.mul cn (if Nat.beq cd 1 then 4 else if Nat.beq cd 2 then 2 else 1) →
               ((khAttachHorizResLoop.lcLoop.bbAdd pos w4 bb pv pm = none →
                   khAttachHorizResLoop.lcLoop (mkTKey m0 m1 res) (expTopo hdr m0 m1 res) rfBB
                     ((mF, (pos, cn, cd)) :: tl) pv pm vc = none) ∧
                (∀ pv' pm', khAttachHorizResLoop.lcLoop.bbAdd pos w4 bb pv pm = some (pv', pm') →
                   khAttachHorizResLoop.lcLoop (mkTKey m0 m1 res) (expTopo hdr m0 m1 res) rfBB
                     ((mF, (pos, cn, cd)) :: tl) pv pm vc =
                   khAttachHorizResLoop.lcLoop (mkTKey m0 m1 res) (expTopo hdr m0 m1 res) rfBB
                     tl pv' pm' vc'))) := by
        intro mF pos cn cd tl pv pm vc hvc
        constructor
        · intro hnone
          unfold khAttachHorizResLoop.lcLoop
          dsimp only
          cases hhit : khTrieGet2Fast vc (mkTKey m0 m1 res) mF with
          | some bb =>
              have := hvc m0 hm0 m1 hm1 res mF bb hhit
              rw [hnone] at this; cases this
          | none =>
              dsimp only [expVal] at hnone
              cases hp : khPackQuadsByBB (khEvalHorizTopo (expTopo hdr m0 m1 res) mF) 1 (khVec16Const 0) 0 with
              | none => rfl
              | some p => rw [hp] at hnone; cases hnone
        · intro bb hsome
          cases hhit : khTrieGet2Fast vc (mkTKey m0 m1 res) mF with
          | some bb' =>
              have hbb' := hvc m0 hm0 m1 hm1 res mF bb' hhit
              rw [hsome] at hbb'
              injection hbb' with heq; subst heq
              refine ⟨vc, hvc, fun w4 hw4 => ⟨?_, ?_⟩⟩
              · intro hbb
                conv_lhs => unfold khAttachHorizResLoop.lcLoop
                rw [hhit]; dsimp only
                cases hcd1 : Nat.beq cd 1 <;> cases hcd2 : Nat.beq cd 2 <;>
                  simp only [hcd1, hcd2, Bool.false_eq_true, ↓reduceIte] at hw4 <;>
                  dsimp only <;> subst hw4 <;> rw [hbb]
              · intro pv' pm' hbb
                conv_lhs => unfold khAttachHorizResLoop.lcLoop
                rw [hhit]; dsimp only
                cases hcd1 : Nat.beq cd 1 <;> cases hcd2 : Nat.beq cd 2 <;>
                  simp only [hcd1, hcd2, Bool.false_eq_true, ↓reduceIte] at hw4 <;>
                  dsimp only <;> subst hw4 <;> rw [hbb]
          | none =>
              dsimp only [expVal] at hsome
              cases hp : khPackQuadsByBB (khEvalHorizTopo (expTopo hdr m0 m1 res) mF) 1 (khVec16Const 0) 0 with
              | none => rw [hp] at hsome; cases hsome
              | some p =>
                  rcases p with ⟨bbV, bbM⟩
                  rw [hp] at hsome
                  injection hsome with hbb; subst hbb
                  refine ⟨khStrictSet2 rfBB vc (mkTKey m0 m1 res) mF (some (khExtractBBVecAux 16 bbM bbV [])), ?_, fun w4 hw4 => ⟨?_, ?_⟩⟩
                  · intro m0' hm0' m1' hm1' res' mF' bb' hget'
                    rw [h_strictSet2_get h_rfBB_id] at hget'
                    split_ifs at hget' with hcond
                    · rcases hcond with ⟨hk1, rfl⟩
                      obtain ⟨rfl, rfl, rfl⟩ := h_tkey_inj hm0' hm1' hm0 hm1 hk1
                      injection hget' with hbb'; subst hbb'
                      dsimp only [expVal]; rw [hp]
                    · exact hvc m0' hm0' m1' hm1' res' mF' bb' hget'
                  · intro hbb
                    conv_lhs => unfold khAttachHorizResLoop.lcLoop
                    rw [hhit]; dsimp only
                    rw [hp]; dsimp only
                    rw [h_rfBB_id]; dsimp only
                    rw [h_strictSet2_force]; dsimp only
                    cases hcd1 : Nat.beq cd 1 <;> cases hcd2 : Nat.beq cd 2 <;>
                      simp only [hcd1, hcd2, Bool.false_eq_true, ↓reduceIte] at hw4 <;>
                      dsimp only <;> subst hw4 <;> rw [hbb]
                  · intro pv' pm' hbb
                    conv_lhs => unfold khAttachHorizResLoop.lcLoop
                    rw [hhit]; dsimp only
                    rw [hp]; dsimp only
                    rw [h_rfBB_id]; dsimp only
                    rw [h_strictSet2_force]; dsimp only
                    cases hcd1 : Nat.beq cd 1 <;> cases hcd2 : Nat.beq cd 2 <;>
                      simp only [hcd1, hcd2, Bool.false_eq_true, ↓reduceIte] at hw4 <;>
                      dsimp only <;> subst hw4 <;> rw [hbb]
      induction lc with
      | nil =>
          intro pv pm vc₁ vc₂ hvc₁ _
          unfold khAttachHorizResLoop.lcLoop
          exact ⟨rfl, fun _ _ _ h => by rcases Option.some.inj h with ⟨_, _, rfl⟩; exact hvc₁⟩
      | cons hd tl ih =>
          rcases hd with ⟨mF, ⟨pos, cn, cd⟩⟩
          intro pv pm vc₁ vc₂ hvc₁ hvc₂
          cases hexp : expVal (expTopo hdr m0 m1 res) mF with
          | none =>
              rw [(h_lc_step mF pos cn cd tl pv pm vc₁ hvc₁).1 hexp,
                  (h_lc_step mF pos cn cd tl pv pm vc₂ hvc₂).1 hexp]
              exact ⟨rfl, fun _ _ _ h => by cases h⟩
          | some bb =>
              obtain ⟨vc₁', hvc₁', hs1⟩ := (h_lc_step mF pos cn cd tl pv pm vc₁ hvc₁).2 bb hexp
              obtain ⟨vc₂', hvc₂', hs2⟩ := (h_lc_step mF pos cn cd tl pv pm vc₂ hvc₂).2 bb hexp
              let w4 := Nat.mul cn (if Nat.beq cd 1 then 4 else if Nat.beq cd 2 then 2 else 1)
              cases hbb : khAttachHorizResLoop.lcLoop.bbAdd pos w4 bb pv pm with
              | none =>
                  rw [(hs1 w4 rfl).1 hbb, (hs2 w4 rfl).1 hbb]
                  exact ⟨rfl, fun _ _ _ h => by cases h⟩
              | some pvpm =>
                  rcases pvpm with ⟨pv', pm'⟩
                  rw [(hs1 w4 rfl).2 pv' pm' hbb, (hs2 w4 rfl).2 pv' pm' hbb]
                  exact ih pv' pm' vc₁' vc₂' hvc₁' hvc₂'

    have h_horiz_sim : ∀ (hdr : KhAttachHeader5) (res : Bool) (h : ℤ)
        (nO0 nO1 iw0 iw1 mw0 mw1 : ℕ),
        ValidMidWord nO0 mw0 → ValidMidWord nO1 mw1 →
        ∀ (edges : List ((ℕ × ℕ) × KhCobLinComb))
          (rv : KhVec4096 (KhNatTrie ℕ)) (act : KhNatTrie Bool)
          (tc₁ : KhNatTrie (Option (List KhHorizCompDesc)))
          (vc₁ : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))))
          (tc₂ : KhNatTrie (Option (List KhHorizCompDesc)))
          (vc₂ : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))),
          ValidTopoC hdr tc₁ → ValidValC hdr vc₁ →
          ValidTopoC hdr tc₂ → ValidValC hdr vc₂ →
          ((khAttachHorizResLoop hdr res h nO0 nO1 iw0 iw1 mw0 mw1 edges rv act tc₁ vc₁).map
             (fun x => (x.1, x.2.1)) =
           (khAttachHorizResLoop hdr res h nO0 nO1 iw0 iw1 mw0 mw1 edges rv act tc₂ vc₂).map
             (fun x => (x.1, x.2.1))) ∧
          (∀ rv' act' tc₁' vc₁',
             khAttachHorizResLoop hdr res h nO0 nO1 iw0 iw1 mw0 mw1 edges rv act tc₁ vc₁ =
               some (rv', act', tc₁', vc₁') →
             ValidTopoC hdr tc₁' ∧ ValidValC hdr vc₁') := by
      intro hdr res h nO0 nO1 iw0 iw1 mw0 mw1 hmw0 hmw1 edges
      have h_horiz_one : ∀ (bRes : Bool) (sIdx tIdx : ℕ) (lc : KhCobLinComb)
          (rest : List ((ℕ × ℕ) × KhCobLinComb)) (pk : ℕ)
          (rv : KhVec4096 (KhNatTrie ℕ)) (act : KhNatTrie Bool)
          (tc : KhNatTrie (Option (List KhHorizCompDesc)))
          (vc : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))),
          (Nat.ble (Nat.add sIdx 1) nO0 && Nat.ble (Nat.add tIdx 1) nO1) = true →
          khPackLcQ4 lc = some pk →
          ValidTopoC hdr tc →
          let mid0 := Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft sIdx 4)) 65535
          let mid1 := Nat.land (Nat.shiftRight mw1 (Nat.shiftLeft tIdx 4)) 65535
          ∃ tc', ValidTopoC hdr tc' ∧
            (khAttachHorizResLoop.lcLoop (mkTKey mid0 mid1 bRes) (expTopo hdr mid0 mid1 bRes) rfBB
               lc (khVec16Const khZeroLc64) 0 vc = none →
             khAttachHorizResLoop hdr bRes h nO0 nO1 iw0 iw1 mw0 mw1 (((sIdx, tIdx), lc) :: rest) rv act tc vc = none) ∧
            (∀ pv pm vc_out,
               khAttachHorizResLoop.lcLoop (mkTKey mid0 mid1 bRes) (expTopo hdr mid0 mid1 bRes) rfBB
                 lc (khVec16Const khZeroLc64) 0 vc = some (pv, pm, vc_out) →
               (khAttachHorizResLoop.flushBB iw0 iw1 sIdx tIdx pv 16 pm rv act = none →
                  khAttachHorizResLoop hdr bRes h nO0 nO1 iw0 iw1 mw0 mw1 (((sIdx, tIdx), lc) :: rest) rv act tc vc = none) ∧
               (∀ rv' act',
                  khAttachHorizResLoop.flushBB iw0 iw1 sIdx tIdx pv 16 pm rv act = some (rv', act') →
                  khAttachHorizResLoop hdr bRes h nO0 nO1 iw0 iw1 mw0 mw1 (((sIdx, tIdx), lc) :: rest) rv act tc vc =
                    khAttachHorizResLoop hdr bRes h nO0 nO1 iw0 iw1 mw0 mw1 rest rv' act' tc' vc_out)) := by
        intro bRes sIdx tIdx lc rest pk rv act tc vc hbounds hpk htc
        have ⟨hb0, hb1⟩ := (Bool.and_eq_true _ _).mp hbounds
        have hs_lt : sIdx < nO0 := by have := (h_ble_t _ _).mp hb0; change sIdx + 1 ≤ nO0 at this; omega
        have ht_lt : tIdx < nO1 := by have := (h_ble_t _ _).mp hb1; change tIdx + 1 ≤ nO1 at this; omega
        let mid0 := Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft sIdx 4)) 65535
        let mid1 := Nat.land (Nat.shiftRight mw1 (Nat.shiftLeft tIdx 4)) 65535
        have hm0 : mid0 < 256 := hmw0 sIdx hs_lt
        have hm1 : mid1 < 256 := hmw1 tIdx ht_lt
        have htc_ins : ValidTopoC hdr (khStrictSet rfTopo tc (mkTKey mid0 mid1 bRes) (some (expTopo hdr mid0 mid1 bRes))) := by
          intro m0' hm0' m1' hm1' res' tp' hget'
          rw [h_strictSet_get h_rfTopo_id] at hget'
          split_ifs at hget' with hk
          · obtain ⟨rfl, rfl, rfl⟩ := h_tkey_inj hm0' hm1' hm0 hm1 hk
            exact (Option.some.inj hget').symm
          · exact htc m0' hm0' m1' hm1' res' tp' hget'
        cases bRes with
        | false =>
            cases hhit : khTrieGetFast tc (mkTKey mid0 mid1 false) with
            | some tp =>
                have htp := htc mid0 hm0 mid1 hm1 false tp hhit
                subst htp
                refine ⟨tc, htc, ?_, ?_⟩
                · intro hlc
                  conv_lhs => unfold khAttachHorizResLoop
                  rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                  dsimp only [mkTKey, mid0, mid1] at hhit
                  rw [hhit]; dsimp only
                  dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                  rw [hlc]
                · intro pv pm vc_out hlc
                  refine ⟨?_, ?_⟩
                  · intro hfl
                    conv_lhs => unfold khAttachHorizResLoop
                    rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                    dsimp only [mkTKey, mid0, mid1] at hhit
                    rw [hhit]; dsimp only
                    dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                    rw [hlc]; dsimp only; rw [hfl]
                  · intro rv' act' hfl
                    conv_lhs => unfold khAttachHorizResLoop
                    rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                    dsimp only [mkTKey, mid0, mid1] at hhit
                    rw [hhit]; dsimp only
                    dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                    rw [hlc]; dsimp only; rw [hfl]
            | none =>
                refine ⟨_, htc_ins, ?_, ?_⟩
                · intro hlc
                  conv_lhs => unfold khAttachHorizResLoop
                  rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                  dsimp only [mkTKey, mid0, mid1] at hhit
                  rw [hhit]; dsimp only
                  rw [h_strictSet_force]; dsimp only
                  dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                  rw [hlc]
                · intro pv pm vc_out hlc
                  refine ⟨?_, ?_⟩
                  · intro hfl
                    conv_lhs => unfold khAttachHorizResLoop
                    rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                    dsimp only [mkTKey, mid0, mid1] at hhit
                    rw [hhit]; dsimp only
                    rw [h_strictSet_force]; dsimp only
                    dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                    rw [hlc]; dsimp only; rw [hfl]
                  · intro rv' act' hfl
                    conv_lhs => unfold khAttachHorizResLoop
                    rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                    dsimp only [mkTKey, mid0, mid1] at hhit
                    rw [hhit]; dsimp only
                    rw [h_strictSet_force]; dsimp only
                    dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                    rw [hlc]; dsimp only; rw [hfl]
        | true =>
            cases hhit : khTrieGetFast tc (mkTKey mid0 mid1 true) with
            | some tp =>
                have htp := htc mid0 hm0 mid1 hm1 true tp hhit
                subst htp
                refine ⟨tc, htc, ?_, ?_⟩
                · intro hlc
                  conv_lhs => unfold khAttachHorizResLoop
                  rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                  dsimp only [mkTKey, mid0, mid1] at hhit
                  rw [hhit]; dsimp only
                  dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                  rw [hlc]
                · intro pv pm vc_out hlc
                  refine ⟨?_, ?_⟩
                  · intro hfl
                    conv_lhs => unfold khAttachHorizResLoop
                    rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                    dsimp only [mkTKey, mid0, mid1] at hhit
                    rw [hhit]; dsimp only
                    dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                    rw [hlc]; dsimp only; rw [hfl]
                  · intro rv' act' hfl
                    conv_lhs => unfold khAttachHorizResLoop
                    rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                    dsimp only [mkTKey, mid0, mid1] at hhit
                    rw [hhit]; dsimp only
                    dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                    rw [hlc]; dsimp only; rw [hfl]
            | none =>
                refine ⟨_, htc_ins, ?_, ?_⟩
                · intro hlc
                  conv_lhs => unfold khAttachHorizResLoop
                  rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                  dsimp only [mkTKey, mid0, mid1] at hhit
                  rw [hhit]; dsimp only
                  rw [h_strictSet_force]; dsimp only
                  dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                  rw [hlc]
                · intro pv pm vc_out hlc
                  refine ⟨?_, ?_⟩
                  · intro hfl
                    conv_lhs => unfold khAttachHorizResLoop
                    rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                    dsimp only [mkTKey, mid0, mid1] at hhit
                    rw [hhit]; dsimp only
                    rw [h_strictSet_force]; dsimp only
                    dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                    rw [hlc]; dsimp only; rw [hfl]
                  · intro rv' act' hfl
                    conv_lhs => unfold khAttachHorizResLoop
                    rw [hbounds]; dsimp only; rw [hpk]; dsimp only
                    dsimp only [mkTKey, mid0, mid1] at hhit
                    rw [hhit]; dsimp only
                    rw [h_strictSet_force]; dsimp only
                    dsimp only [mkTKey, expTopo, rfBB, mid0, mid1] at hlc
                    rw [hlc]; dsimp only; rw [hfl]
      induction edges with
      | nil =>
          intro rv act tc₁ vc₁ tc₂ vc₂ htc₁ hvc₁ _ _
          unfold khAttachHorizResLoop
          exact ⟨rfl, fun _ _ _ _ h => by
            injection h with h; injection h with _ h; injection h with _ h; injection h with htc hvc
            subst htc; subst hvc; exact ⟨htc₁, hvc₁⟩⟩
      | cons e rest ih =>
          rcases e with ⟨⟨sIdx, tIdx⟩, lc⟩
          intro rv act tc₁ vc₁ tc₂ vc₂ htc₁ hvc₁ htc₂ hvc₂
          cases hbounds : (Nat.ble (Nat.add sIdx 1) nO0 && Nat.ble (Nat.add tIdx 1) nO1)
          · unfold khAttachHorizResLoop; rw [hbounds]; exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
          · cases hpk : khPackLcQ4 lc with
            | none => unfold khAttachHorizResLoop; rw [hbounds]; dsimp only; rw [hpk]; exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
            | some pk =>
                have ⟨hb0, hb1⟩ := (Bool.and_eq_true _ _).mp hbounds
                have hs_lt : sIdx < nO0 := by have := (h_ble_t _ _).mp hb0; change sIdx + 1 ≤ nO0 at this; omega
                have ht_lt : tIdx < nO1 := by have := (h_ble_t _ _).mp hb1; change tIdx + 1 ≤ nO1 at this; omega
                let mid0 := Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft sIdx 4)) 65535
                let mid1 := Nat.land (Nat.shiftRight mw1 (Nat.shiftLeft tIdx 4)) 65535
                have hm0 : mid0 < 256 := hmw0 sIdx hs_lt
                have hm1 : mid1 < 256 := hmw1 tIdx ht_lt
                obtain ⟨tc₁', htc₁', h1_none, h1_some⟩ := h_horiz_one res sIdx tIdx lc rest pk rv act tc₁ vc₁ hbounds hpk htc₁
                obtain ⟨tc₂', htc₂', h2_none, h2_some⟩ := h_horiz_one res sIdx tIdx lc rest pk rv act tc₂ vc₂ hbounds hpk htc₂
                obtain ⟨hlc_eq, hlc_val1⟩ :=
                  h_lc_sim hdr mid0 mid1 res hm0 hm1 lc (khVec16Const khZeroLc64) 0 vc₁ vc₂ hvc₁ hvc₂
                obtain ⟨_, hlc_val2⟩ :=
                  h_lc_sim hdr mid0 mid1 res hm0 hm1 lc (khVec16Const khZeroLc64) 0 vc₂ vc₁ hvc₂ hvc₁
                cases hlc1 : khAttachHorizResLoop.lcLoop (mkTKey mid0 mid1 res) (expTopo hdr mid0 mid1 res)
                    rfBB lc (khVec16Const khZeroLc64) 0 vc₁ with
                | none =>
                    rw [hlc1] at hlc_eq
                    cases hlc2 : khAttachHorizResLoop.lcLoop (mkTKey mid0 mid1 res) (expTopo hdr mid0 mid1 res)
                        rfBB lc (khVec16Const khZeroLc64) 0 vc₂ with
                    | none =>
                        rw [h1_none hlc1, h2_none hlc2]
                        exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
                    | some _ => rw [hlc2] at hlc_eq; cases hlc_eq
                | some res1 =>
                    rcases res1 with ⟨pv1, pm1, vc₁_out⟩
                    have hvc₁_out := hlc_val1 pv1 pm1 vc₁_out hlc1
                    rw [hlc1] at hlc_eq
                    cases hlc2 : khAttachHorizResLoop.lcLoop (mkTKey mid0 mid1 res) (expTopo hdr mid0 mid1 res)
                        rfBB lc (khVec16Const khZeroLc64) 0 vc₂ with
                    | none => rw [hlc2] at hlc_eq; cases hlc_eq
                    | some res2 =>
                        rcases res2 with ⟨pv2, pm2, vc₂_out⟩
                        have hvc₂_out := hlc_val2 pv2 pm2 vc₂_out hlc2
                        rw [hlc2] at hlc_eq
                        dsimp only [Option.map] at hlc_eq
                        injection hlc_eq with hp
                        injection hp with hpv hpm
                        subst hpv; subst hpm
                        cases hfl : khAttachHorizResLoop.flushBB iw0 iw1 sIdx tIdx pv1 16 pm1 rv act with
                        | none =>
                            rw [(h1_some pv1 pm1 vc₁_out hlc1).1 hfl, (h2_some pv1 pm1 vc₂_out hlc2).1 hfl]
                            exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
                        | some ra =>
                            rcases ra with ⟨rv', act'⟩
                            rw [(h1_some pv1 pm1 vc₁_out hlc1).2 rv' act' hfl,
                                (h2_some pv1 pm1 vc₂_out hlc2).2 rv' act' hfl]
                            exact ih rv' act' tc₁' vc₁_out tc₂' vc₂_out htc₁' hvc₁_out htc₂' hvc₂_out

    have h_horiz_append : ∀ (hdr : KhAttachHeader5) (res : Bool) (h : ℤ)
        (nO0 nO1 iw0 iw1 mw0 mw1 : ℕ)
        (l₁ l₂ : List ((ℕ × ℕ) × KhCobLinComb))
        (rv : KhVec4096 (KhNatTrie ℕ)) (act : KhNatTrie Bool)
        (tc : KhNatTrie (Option (List KhHorizCompDesc)))
        (vc : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))),
        khAttachHorizResLoop hdr res h nO0 nO1 iw0 iw1 mw0 mw1 (l₁ ++ l₂) rv act tc vc =
          match khAttachHorizResLoop hdr res h nO0 nO1 iw0 iw1 mw0 mw1 l₁ rv act tc vc with
          | none => none
          | some (rv1, act1, tc1, vc1) =>
              khAttachHorizResLoop hdr res h nO0 nO1 iw0 iw1 mw0 mw1 l₂ rv1 act1 tc1 vc1 := by
      intro hdr res h nO0 nO1 iw0 iw1 mw0 mw1 l₁ l₂
      induction l₁ with
      | nil => intro rv act tc vc; rfl
      | cons e rest ih =>
          rcases e with ⟨⟨sIdx, tIdx⟩, lc⟩
          intro rv act tc vc
          simp only [List.cons_append, khAttachHorizResLoop]
          cases Nat.ble (Nat.add sIdx 1) nO0 && Nat.ble (Nat.add tIdx 1) nO1
          · rfl
          · cases khPackLcQ4 lc
            · rfl
            · dsimp only
              split
              · rfl
              · split
                · rfl
                · split
                  · rfl
                  · exact ih _ _ _ _

    have h_slice_append : ∀ (hdr : KhAttachHeader5) (nh : ℤ)
        (l₁ l₂ : List ((ℕ × ℕ) × KhCobLinComb)) (st : KhAttachSliceState),
        khCheckHdrMidsBool hdr = true →
        khRunAttachHfSlice hdr nh (l₁ ++ l₂) st =
          (khRunAttachHfSlice hdr nh l₁ st).bind (khRunAttachHfSlice hdr nh l₂) := by
      intro hdr nh l₁ l₂ st hchk
      unfold khRunAttachHfSlice
      dsimp only
      let h_f := Int.sub nh hdr.h0
      cases hb : (Nat.beq (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt h_f)).getD (0, 0)).1) 0 ||
                  Nat.beq (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add h_f 1))).getD (0, 0)).1) 0)
      · dsimp only
        have hmw0 := h_hdr_mid hdr h_f hchk
        have hmw1 := h_hdr_mid hdr (Int.add h_f 1) hchk
        rcases h0_eq : (khTrieGetFast hdr.midWordsTrie (khEncodeInt h_f)).getD (0, 0) with ⟨nO0, mw0⟩
        rcases h1_eq : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.add h_f 1))).getD (0, 0) with ⟨nO1, mw1⟩
        rw [h0_eq] at hmw0
        rw [h1_eq] at hmw1
        unfold khRunAttachHorizSlice
        rw [h_horiz_append]
        cases hrun1 : khAttachHorizResLoop hdr false h_f nO0 nO1
            (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt h_f)).getD (0, 0)).1)
            (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add h_f 1))).getD (0, 0)).1)
            mw0 mw1 l₁ st.1 st.2 .empty .empty with
        | none => rfl
        | some out1 =>
            rcases out1 with ⟨rv1, act1, tc1, vc1⟩
            dsimp only [Option.bind]
            let iw0 := ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt h_f)).getD (0, 0)).1
            let iw1 := ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add h_f 1))).getD (0, 0)).1
            have ⟨htc1, hvc1⟩ :=
              (h_horiz_sim hdr false h_f nO0 nO1 iw0 iw1 mw0 mw1 hmw0 hmw1 l₁ st.1 st.2
                .empty .empty .empty .empty
                (h_vt_emp hdr) (h_vv_emp hdr) (h_vt_emp hdr) (h_vv_emp hdr)).2
                rv1 act1 tc1 vc1 hrun1
            have hmap :=
              (h_horiz_sim hdr false h_f nO0 nO1 iw0 iw1 mw0 mw1 hmw0 hmw1 l₂ rv1 act1
                tc1 vc1 .empty .empty
                htc1 hvc1 (h_vt_emp hdr) (h_vv_emp hdr)).1
            cases hA : khAttachHorizResLoop hdr false h_f nO0 nO1 iw0 iw1 mw0 mw1 l₂ rv1 act1 tc1 vc1 <;>
              cases hB : khAttachHorizResLoop hdr false h_f nO0 nO1 iw0 iw1 mw0 mw1 l₂ rv1 act1 .empty .empty
            · rfl
            · rw [hA, hB] at hmap; cases hmap
            · rw [hA, hB] at hmap; cases hmap
            · rename_i qA qB
              rcases qA with ⟨rvA, actA, _, _⟩
              rcases qB with ⟨rvB, actB, _, _⟩
              rw [hA, hB] at hmap
              rcases Option.some.inj hmap with ⟨rfl, rfl⟩
              rfl
      · rfl

    have h_3stage : ∀ (T_prev : KhTangleComplex) (hdr : KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ)) (nh : ℤ)
        (nO_raw : ℕ) (tmaskOpt : Option ℕ)
        (st₁ st₂ : KhAttachSliceState) (dH : List ((ℕ × ℕ) × KhCobLinComb)),
        khCheckHdrMidsBool hdr = true →
        khRunAttachStep1 T_prev hdr nh = some st₁ →
        khRunAttachHfSlice hdr nh (khGetDiff T_prev (Int.sub nh hdr.h0)) st₁ = some st₂ →
        khFinishAttachFromState hdr nh nO_raw tmaskOpt st₂ = some dH →
        khEvalFilteredAttach T_prev hdr c win nh nO_raw tmaskOpt = dH := by
      intro T_prev hdr c win nh nO_raw tmaskOpt st₁ st₂ dH hchk h1 h2 h3
      rcases st₁ with ⟨st1_1, st1_2⟩
      rcases st₂ with ⟨st2_1, st2_2⟩
      have h_fin_some : ∀ msk,
          khFinishAttachFromState hdr nh nO_raw (some msk) (st2_1, st2_2) =
            (khFinishAttachFromState hdr nh nO_raw none (st2_1, st2_2)).map
              (fun raw => khFilterDiffByTMask raw nO_raw msk) := by
        intro msk
        unfold khFinishAttachFromState
        dsimp only
        rcases hiw : (khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨iwF_hf, iwT_hf⟩
        dsimp only
        cases hb3 : Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0
        · dsimp only
          rcases hm : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨nO_hf, mw_hf⟩
          dsimp only
          cases khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 st2_1 st2_2 .empty with
          | none => rfl
          | some q => rcases q with ⟨_, _, _⟩; rfl
        · rfl
      have h_st3_has : ∃ d0, khFinishAttachFromState hdr nh nO_raw none (st2_1, st2_2) = some d0 := by
        cases tmaskOpt with
        | none => exact ⟨dH, h3⟩
        | some msk =>
            rw [h_fin_some msk] at h3
            cases h0 : khFinishAttachFromState hdr nh nO_raw none (st2_1, st2_2) with
            | none => rw [h0] at h3; cases h3
            | some d0 => exact ⟨d0, rfl⟩
      obtain ⟨d0, hd0⟩ := h_st3_has
      have h_deg5_eq : khFastAttachDiffDeg5 T_prev hdr c win nh = d0 := by
        unfold khFastAttachDiffDeg5 khFastAttachDiffCached5
        unfold khRunAttachStep1 at h1
        unfold khRunAttachHfSlice at h2
        unfold khFinishAttachFromState at hd0
        dsimp only at h1 h2 hd0 ⊢
        obtain ⟨unpackFn, hunp⟩ : ∃ f, khUnpackLcQ4 = f := ⟨khUnpackLcQ4, rfl⟩
        with_reducible rw [hunp] at hd0 ⊢
        rcases hiw_f : (khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨iwF_hf, iwT_hf⟩
        dsimp only
        have hiw_fst : ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0)).1 = iwF_hf := by
          rw [hiw_f]
        rw [hiw_fst] at h2
        rw [hiw_f] at hd0
        dsimp only at hd0
        cases hb1 : (Nat.beq (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.sub nh hdr.h1))).getD (0, 0)).2) 0 ||
                     Nat.beq (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h1) 1))).getD (0, 0)).2) 0)
        · rw [hb1] at h1
          dsimp only at h1 ⊢
          have hmw0_1 := h_hdr_mid hdr (Int.sub nh hdr.h1) hchk
          have hmw1_1 := h_hdr_mid hdr (Int.add (Int.sub nh hdr.h1) 1) hchk
          rcases hm0_1 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h1))).getD (0, 0) with ⟨nO0_1, mw0_1⟩
          rcases hm1_1 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h1) 1))).getD (0, 0) with ⟨nO1_1, mw1_1⟩
          rw [hm0_1] at hmw0_1 h1
          rw [hm1_1] at hmw1_1 h1
          unfold khRunAttachHorizSlice at h1
          dsimp only at h1 ⊢
          cases hloop1 : khAttachHorizResLoop hdr true (Int.sub nh hdr.h1) nO0_1 nO1_1 _ _ mw0_1 mw1_1
              (khGetDiff T_prev (Int.sub nh hdr.h1)) (khVec4096Const .empty) .empty .empty .empty with
          | none => rw [hloop1] at h1; cases h1
          | some q1 =>
              rcases q1 with ⟨rv1, act1, tc1, vc1⟩
              rw [hloop1] at h1
              rcases Option.some.inj h1 with ⟨rfl, rfl⟩
              have ⟨htc1, hvc1⟩ :=
                (h_horiz_sim hdr true (Int.sub nh hdr.h1) nO0_1 nO1_1 _ _ mw0_1 mw1_1 hmw0_1 hmw1_1
                  (khGetDiff T_prev (Int.sub nh hdr.h1)) (khVec4096Const .empty) .empty
                  .empty .empty .empty .empty
                  (h_vt_emp hdr) (h_vv_emp hdr) (h_vt_emp hdr) (h_vv_emp hdr)).2
                  st1_1 st1_2 tc1 vc1 hloop1
              dsimp only
              cases hb2 : (Nat.beq iwF_hf 0 ||
                           Nat.beq (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0)).1) 0)
              · rw [hb2] at h2; dsimp only at h2 ⊢
                have hmw0_2 := h_hdr_mid hdr (Int.sub nh hdr.h0) hchk
                have hmw1_2 := h_hdr_mid hdr (Int.add (Int.sub nh hdr.h0) 1) hchk
                rcases hm0_2 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨nO0_2, mw0_2⟩
                rcases hm1_2 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0) with ⟨nO1_2, mw1_2⟩
                rw [hm0_2] at hmw0_2 h2; rw [hm1_2] at hmw1_2 h2
                unfold khRunAttachHorizSlice at h2; dsimp only at h2 ⊢
                let iw1_hf := ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0)).1
                have hmap :=
                  (h_horiz_sim hdr false (Int.sub nh hdr.h0) nO0_2 nO1_2 iwF_hf iw1_hf mw0_2 mw1_2 hmw0_2 hmw1_2
                    (khGetDiff T_prev (Int.sub nh hdr.h0)) st1_1 st1_2
                    tc1 vc1 .empty .empty htc1 hvc1 (h_vt_emp hdr) (h_vv_emp hdr)).1
                cases hloop_emp : khAttachHorizResLoop hdr false (Int.sub nh hdr.h0) nO0_2 nO1_2 iwF_hf iw1_hf mw0_2 mw1_2
                    (khGetDiff T_prev (Int.sub nh hdr.h0)) st1_1 st1_2 .empty .empty with
                | none => dsimp only [iw1_hf] at hloop_emp; rw [hloop_emp] at h2; cases h2
                | some q0 =>
                    rcases q0 with ⟨rv2_0, act2_0, _, _⟩
                    have hloop_emp' := hloop_emp; dsimp only [iw1_hf] at hloop_emp'
                    rw [hloop_emp'] at h2; rw [hloop_emp] at hmap
                    obtain ⟨hrv0, hact0⟩ := Prod.mk.inj (Option.some.inj h2)
                    rw [hrv0, hact0] at hmap
                    cases hloop_c : khAttachHorizResLoop hdr false (Int.sub nh hdr.h0) nO0_2 nO1_2 iwF_hf iw1_hf mw0_2 mw1_2
                        (khGetDiff T_prev (Int.sub nh hdr.h0)) st1_1 st1_2 tc1 vc1 with
                    | none => rw [hloop_c] at hmap; cases hmap
                    | some qc =>
                        rcases qc with ⟨rv2', act2', tc2, vc2⟩
                        rw [hloop_c] at hmap
                        dsimp only [Option.map] at hmap
                        obtain ⟨hr1, hr2⟩ := Prod.mk.inj (Option.some.inj hmap)
                        rw [hr1, hr2] at hloop_c
                        try rw [hr1, hr2]
                        dsimp only [iw1_hf] at hloop_c
                        simp only [hloop_c]
                        cases hb3 : (Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0)
                        · rw [hb3] at hd0; rw [hm0_2] at hd0; dsimp only at hd0 ⊢
                          cases hs3 : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw0_2 nO0_2 0 st2_1 st2_2 .empty with
                          | none => rw [hs3] at hd0; cases hd0
                          | some q3 =>
                              rcases q3 with ⟨rv3, act3, sad3⟩
                              rw [hs3] at hd0; dsimp only at hd0 ⊢
                              exact Option.some.inj hd0
                        · rw [hb3] at hd0; dsimp only at hd0 ⊢
                          exact Option.some.inj hd0
              · rw [hb2] at h2; dsimp only at h2 ⊢
                rcases Option.some.inj h2 with ⟨rfl, rfl⟩
                cases hb3 : (Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0)
                · rw [hb3] at hd0; dsimp only at hd0 ⊢
                  rcases hm_hf : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨nO_hf, mw_hf⟩
                  rw [hm_hf] at hd0; dsimp only at hd0 ⊢
                  cases hs3 : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 st1_1 st1_2 .empty with
                  | none => rw [hs3] at hd0; cases hd0
                  | some q3 =>
                      rcases q3 with ⟨rv3, act3, sad3⟩
                      rw [hs3] at hd0; dsimp only at hd0 ⊢
                      exact Option.some.inj hd0
                · rw [hb3] at hd0; dsimp only at hd0 ⊢
                  exact Option.some.inj hd0
        · rw [hb1] at h1
          rcases Option.some.inj h1 with ⟨rfl, rfl⟩
          dsimp only
          cases hb2 : (Nat.beq iwF_hf 0 ||
                       Nat.beq (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0)).1) 0)
          · rw [hb2] at h2; dsimp only at h2 ⊢
            rcases hm0_2 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨nO0_2, mw0_2⟩
            rcases hm1_2 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0) with ⟨nO1_2, mw1_2⟩
            rw [hm0_2, hm1_2] at h2
            unfold khRunAttachHorizSlice at h2; dsimp only at h2 ⊢
            cases hloop2 : khAttachHorizResLoop hdr false (Int.sub nh hdr.h0) nO0_2 nO1_2 iwF_hf _ mw0_2 mw1_2
                (khGetDiff T_prev (Int.sub nh hdr.h0)) (khVec4096Const .empty) .empty .empty .empty with
            | none => rw [hloop2] at h2; cases h2
            | some q2 =>
                rcases q2 with ⟨rv2, act2, tc2, vc2⟩
                rw [hloop2] at h2
                obtain ⟨hr1, hr2⟩ := Prod.mk.inj (Option.some.inj h2)
                rw [hr1, hr2]
                dsimp only
                cases hb3 : (Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0)
                · rw [hb3] at hd0; rw [hm0_2] at hd0; dsimp only at hd0 ⊢
                  cases hs3 : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw0_2 nO0_2 0 st2_1 st2_2 .empty with
                  | none => rw [hs3] at hd0; cases hd0
                  | some q3 =>
                      rcases q3 with ⟨rv3, act3, sad3⟩
                      rw [hs3] at hd0; dsimp only at hd0 ⊢
                      exact Option.some.inj hd0
                · rw [hb3] at hd0; dsimp only at hd0 ⊢
                  exact Option.some.inj hd0
          · rw [hb2] at h2; dsimp only at h2 ⊢
            rcases Option.some.inj h2 with ⟨rfl, rfl⟩
            cases hb3 : (Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0)
            · rw [hb3] at hd0; dsimp only at hd0 ⊢
              rcases hm_hf : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨nO_hf, mw_hf⟩
              rw [hm_hf] at hd0; dsimp only at hd0 ⊢
              cases hs3 : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 (khVec4096Const .empty) .empty .empty with
              | none => rw [hs3] at hd0; cases hd0
              | some q3 =>
                  rcases q3 with ⟨rv3, act3, sad3⟩
                  rw [hs3] at hd0; dsimp only at hd0 ⊢
                  exact Option.some.inj hd0
            · rw [hb3] at hd0; dsimp only at hd0 ⊢
              exact Option.some.inj hd0
      unfold khEvalFilteredAttach
      rw [h_deg5_eq]
      cases tmaskOpt with
      | none => rw [hd0] at h3; exact Option.some.inj h3
      | some msk =>
          rw [h_fin_some msk, hd0] at h3
          exact Option.some.inj h3

    
    let expSad (hdr : KhAttachHeader5) (mid : ℕ) : Option (List ((ℕ × ℕ) × ℕ)) :=
      let M := khVec256Get hdr.mVec mid
      match khVec256Get hdr.smVec mid with
      | (sm0, sm1) =>
          let tp := khBuildHorizTopo hdr.bPrev (khCyclesOfMatchingsFast M M)
                      (khCyclesOfMatchingsFast sm0.mNew sm1.mNew) sm0 sm1 false true
          match khPackQuadsByBB (khEvalHorizTopo tp 0) 4 (khVec16Const 0) 0 with
          | none => none
          | some (bbV, bbM) => some (khExtractBBVecAux 16 bbM bbV [])
    let ValidSadC (hdr : KhAttachHeader5) (sc : KhNatTrie (List ((ℕ × ℕ) × ℕ))) : Prop :=
      ∀ mid bb, khTrieGetFast sc mid = some bb → expSad hdr mid = some bb
    have h_vs_emp : ∀ hdr, ValidSadC hdr .empty := by intro _ _ _ h; cases h

    have h_sad_sim : ∀ (hdr : KhAttachHeader5) (isEvenH : Bool) (iwF iwT mw0 rem idx : ℕ)
        (rv : KhVec4096 (KhNatTrie ℕ)) (act : KhNatTrie Bool)
        (sc₁ sc₂ : KhNatTrie (List ((ℕ × ℕ) × ℕ))),
        ValidSadC hdr sc₁ → ValidSadC hdr sc₂ →
        ((khAttachSaddleLoop hdr isEvenH iwF iwT mw0 rem idx rv act sc₁).map (fun x => (x.1, x.2.1)) =
         (khAttachSaddleLoop hdr isEvenH iwF iwT mw0 rem idx rv act sc₂).map (fun x => (x.1, x.2.1))) ∧
        (∀ rv' act' sc₁',
           khAttachSaddleLoop hdr isEvenH iwF iwT mw0 rem idx rv act sc₁ = some (rv', act', sc₁') →
           ValidSadC hdr sc₁') := by
      intro hdr isEvenH iwF iwT mw0 rem
      have h_sad_one : ∀ (r idx : ℕ) (rv : KhVec4096 (KhNatTrie ℕ)) (act : KhNatTrie Bool)
          (sc : KhNatTrie (List ((ℕ × ℕ) × ℕ))),
          ValidSadC hdr sc →
          let mid := Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft idx 4)) 65535
          (expSad hdr mid = none →
             khAttachSaddleLoop hdr isEvenH iwF iwT mw0 (r + 1) idx rv act sc = none) ∧
          (∀ bb, expSad hdr mid = some bb →
             ∃ sc', ValidSadC hdr sc' ∧
               (khAttachSaddleLoop.addSadBB isEvenH iwF iwT idx bb rv act = none →
                  khAttachSaddleLoop hdr isEvenH iwF iwT mw0 (r + 1) idx rv act sc = none) ∧
               (∀ rv' act',
                  khAttachSaddleLoop.addSadBB isEvenH iwF iwT idx bb rv act = some (rv', act') →
                  khAttachSaddleLoop hdr isEvenH iwF iwT mw0 (r + 1) idx rv act sc =
                    khAttachSaddleLoop hdr isEvenH iwF iwT mw0 r (Nat.add idx 1) rv' act' sc')) := by
        intro r idx rv act sc hsc
        let mid := Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft idx 4)) 65535
        constructor
        · intro hnone
          unfold khAttachSaddleLoop
          dsimp only
          cases hhit : khTrieGetFast sc mid with
          | some bb =>
              have := hsc mid bb hhit
              rw [hnone] at this; cases this
          | none =>
              dsimp only [expSad] at hnone
              rcases hsm : khVec256Get hdr.smVec mid with ⟨sm0, sm1⟩
              rw [hsm] at hnone
              dsimp only at hnone ⊢
              cases hp : khPackQuadsByBB
                  (khEvalHorizTopo (khBuildHorizTopo hdr.bPrev
                    (khCyclesOfMatchingsFast (khVec256Get hdr.mVec (Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft idx 4)) 65535))
                      (khVec256Get hdr.mVec (Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft idx 4)) 65535)))
                    (khCyclesOfMatchingsFast sm0.mNew sm1.mNew) sm0 sm1 false true) 0)
                  4 (khVec16Const 0) 0 with
              | none => rfl
              | some p => rcases p with ⟨bbV, bbM⟩; rw [hp] at hnone; cases hnone
        · intro bb hsome
          cases hhit : khTrieGetFast sc mid with
          | some bb' =>
              have hbb' := hsc mid bb' hhit
              rw [hsome] at hbb'
              injection hbb' with heq; subst heq
              refine ⟨sc, hsc, ?_, ?_⟩
              · intro hadd
                conv_lhs => unfold khAttachSaddleLoop
                dsimp only
                dsimp only [mid] at hhit; rw [hhit]; dsimp only; rw [hadd]
              · intro rv' act' hadd
                conv_lhs => unfold khAttachSaddleLoop
                dsimp only
                dsimp only [mid] at hhit; rw [hhit]; dsimp only; rw [hadd, h_rNat_id]
          | none =>
              dsimp only [expSad] at hsome
              rcases hsm : khVec256Get hdr.smVec mid with ⟨sm0, sm1⟩
              rw [hsm] at hsome
              cases hp : khPackQuadsByBB
                  (khEvalHorizTopo (khBuildHorizTopo hdr.bPrev
                    (khCyclesOfMatchingsFast (khVec256Get hdr.mVec mid) (khVec256Get hdr.mVec mid))
                    (khCyclesOfMatchingsFast sm0.mNew sm1.mNew) sm0 sm1 false true) 0)
                  4 (khVec16Const 0) 0 with
              | none => rw [hp] at hsome; cases hsome
              | some p =>
                  rcases p with ⟨bbV, bbM⟩
                  rw [hp] at hsome
                  injection hsome with hbb; subst hbb
                  refine ⟨khStrictSet rfBB sc mid (some (khExtractBBVecAux 16 bbM bbV [])), ?_, ?_, ?_⟩
                  · intro mid' bb' hget'
                    rw [h_strictSet_get h_rfBB_id] at hget'
                    split_ifs at hget' with hk
                    · subst hk
                      injection hget' with hbb'; subst hbb'
                      dsimp only [expSad]; rw [hsm, hp]
                    · exact hsc mid' bb' hget'
                  · intro hadd
                    conv_lhs => unfold khAttachSaddleLoop
                    dsimp only
                    dsimp only [mid] at hhit hsm hp
                    rw [hhit]; dsimp only; rw [hsm]; dsimp only; rw [hp]; dsimp only
                    have hrf_eq := h_rfBB_id (khExtractBBVecAux 16 bbM bbV [])
                    dsimp only [rfBB] at hrf_eq
                    rw [hrf_eq]; dsimp only
                    rw [h_strictSet_force]; dsimp only
                    rw [hadd]
                  · intro rv' act' hadd
                    conv_lhs => unfold khAttachSaddleLoop
                    dsimp only
                    dsimp only [mid] at hhit hsm hp
                    rw [hhit]; dsimp only; rw [hsm]; dsimp only; rw [hp]; dsimp only
                    have hrf_eq := h_rfBB_id (khExtractBBVecAux 16 bbM bbV [])
                    dsimp only [rfBB] at hrf_eq
                    rw [hrf_eq]; dsimp only
                    rw [h_strictSet_force]; dsimp only
                    rw [hadd, h_rNat_id]
      induction rem with
      | zero =>
          intro idx rv act sc₁ sc₂ hsc₁ _
          unfold khAttachSaddleLoop
          exact ⟨rfl, fun _ _ _ h => by injection h with h; injection h with _ h; injection h with _ hsc; subst hsc; exact hsc₁⟩
      | succ rem ih =>
          intro idx rv act sc₁ sc₂ hsc₁ hsc₂
          let mid := Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft idx 4)) 65535
          cases hexp : expSad hdr mid with
          | none =>
              rw [(h_sad_one rem idx rv act sc₁ hsc₁).1 hexp,
                  (h_sad_one rem idx rv act sc₂ hsc₂).1 hexp]
              exact ⟨rfl, fun _ _ _ h => by cases h⟩
          | some bb =>
              obtain ⟨sc₁', hsc₁', hs1_n, hs1_s⟩ := (h_sad_one rem idx rv act sc₁ hsc₁).2 bb hexp
              obtain ⟨sc₂', hsc₂', hs2_n, hs2_s⟩ := (h_sad_one rem idx rv act sc₂ hsc₂).2 bb hexp
              cases hadd : khAttachSaddleLoop.addSadBB isEvenH iwF iwT idx bb rv act with
              | none =>
                  rw [hs1_n hadd, hs2_n hadd]
                  exact ⟨rfl, fun _ _ _ h => by cases h⟩
              | some ra =>
                  rcases ra with ⟨rv', act'⟩
                  rw [hs1_s rv' act' hadd, hs2_s rv' act' hadd]
                  exact ih (Nat.add idx 1) rv' act' sc₁' sc₂' hsc₁' hsc₂'

    have h_all5 : ∀ (T_prev : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) (hdr : KhAttachHeader5),
        khBuildAttachHeader5 T_prev c win = some hdr →
        khCheckHdrMidsBool hdr = true →
        khFastAttachAll5 T_prev c win = khFastAttach5 T_prev c win := by
      intro T_prev c win hdr hhdr hchk
      have h_cached_deg : ∀ (nh : ℤ)
          (tc0 : KhNatTrie (Option (List KhHorizCompDesc)))
          (vc0 : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))))
          (sc0 : KhNatTrie (List ((ℕ × ℕ) × ℕ))),
          ValidTopoC hdr tc0 → ValidValC hdr vc0 → ValidSadC hdr sc0 →
          ∃ dList tc' vc' sc',
            khFastAttachDiffCached5 T_prev hdr c win nh (tc0, vc0, sc0) = (dList, (tc', vc', sc')) ∧
            khFastAttachDiffCached5 T_prev hdr c win nh (.empty, .empty, .empty) =
              (dList, (khFastAttachDiffCached5 T_prev hdr c win nh (.empty, .empty, .empty)).2) ∧
            ValidTopoC hdr tc' ∧ ValidValC hdr vc' ∧ ValidSadC hdr sc' := by
        intro nh tc0 vc0 sc0 htc0 hvc0 hsc0
        have h_two : ∃ dList tcA vcA scA tcB vcB scB,
            khFastAttachDiffCached5 T_prev hdr c win nh (tc0, vc0, sc0) = (dList, (tcA, vcA, scA)) ∧
            khFastAttachDiffCached5 T_prev hdr c win nh (.empty, .empty, .empty) = (dList, (tcB, vcB, scB)) ∧
            ValidTopoC hdr tcA ∧ ValidValC hdr vcA ∧ ValidSadC hdr scA := by
          unfold khFastAttachDiffCached5
          dsimp only
          obtain ⟨unpackFn, hunp⟩ : ∃ f, khUnpackLcQ4 = f := ⟨khUnpackLcQ4, rfl⟩
          with_reducible rw [hunp]
          rcases hiw_f : (khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨iwF_hf, iwT_hf⟩
          dsimp only
          cases hb1 : (Nat.beq (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.sub nh hdr.h1))).getD (0, 0)).2) 0 ||
                       Nat.beq (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h1) 1))).getD (0, 0)).2) 0)
          · dsimp only
            have hmw0_1 := h_hdr_mid hdr (Int.sub nh hdr.h1) hchk
            have hmw1_1 := h_hdr_mid hdr (Int.add (Int.sub nh hdr.h1) 1) hchk
            rcases hm0_1 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h1))).getD (0, 0) with ⟨nO0_1, mw0_1⟩
            rcases hm1_1 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h1) 1))).getD (0, 0) with ⟨nO1_1, mw1_1⟩
            rw [hm0_1] at hmw0_1; rw [hm1_1] at hmw1_1; dsimp only
            let iw0_1 := ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.sub nh hdr.h1))).getD (0, 0)).2
            let iw1_1 := ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h1) 1))).getD (0, 0)).2
            have sim1A := h_horiz_sim hdr true (Int.sub nh hdr.h1) nO0_1 nO1_1 iw0_1 iw1_1 mw0_1 mw1_1 hmw0_1 hmw1_1
              (khGetDiff T_prev (Int.sub nh hdr.h1)) (khVec4096Const .empty) .empty tc0 vc0 .empty .empty htc0 hvc0 (h_vt_emp hdr) (h_vv_emp hdr)
            have sim1B := h_horiz_sim hdr true (Int.sub nh hdr.h1) nO0_1 nO1_1 iw0_1 iw1_1 mw0_1 mw1_1 hmw0_1 hmw1_1
              (khGetDiff T_prev (Int.sub nh hdr.h1)) (khVec4096Const .empty) .empty .empty .empty .empty .empty (h_vt_emp hdr) (h_vv_emp hdr) (h_vt_emp hdr) (h_vv_emp hdr)
            cases h1A : khAttachHorizResLoop hdr true (Int.sub nh hdr.h1) nO0_1 nO1_1 iw0_1 iw1_1 mw0_1 mw1_1 (khGetDiff T_prev (Int.sub nh hdr.h1)) (khVec4096Const .empty) .empty tc0 vc0 <;>
              cases h1B : khAttachHorizResLoop hdr true (Int.sub nh hdr.h1) nO0_1 nO1_1 iw0_1 iw1_1 mw0_1 mw1_1 (khGetDiff T_prev (Int.sub nh hdr.h1)) (khVec4096Const .empty) .empty .empty .empty
            · have h1A' := h1A; have h1B' := h1B; dsimp only [iw0_1, iw1_1] at h1A' h1B'
              simp only [h1A', h1B']; exact ⟨_, tc0, vc0, sc0, .empty, .empty, .empty, rfl, rfl, htc0, hvc0, hsc0⟩
            · have hm := sim1A.1; rw [h1A, h1B] at hm; cases hm
            · have hm := sim1A.1; rw [h1A, h1B] at hm; cases hm
            · rename_i q1A q1B
              rcases q1A with ⟨rv1, act1, tc1A, vc1A⟩
              rcases q1B with ⟨rv1', act1', tc1B, vc1B⟩
              have ⟨htc1A, hvc1A⟩ := sim1A.2 rv1 act1 tc1A vc1A h1A
              have ⟨htc1B, hvc1B⟩ := sim1B.2 rv1' act1' tc1B vc1B h1B
              have hm1 := sim1A.1; rw [h1A, h1B] at hm1
              rcases Option.some.inj hm1 with ⟨rfl, rfl⟩
              have h1A' := h1A; have h1B' := h1B; dsimp only [iw0_1, iw1_1] at h1A' h1B'
              simp only [h1A', h1B']
              cases hb2 : (Nat.beq iwF_hf 0 ||
                           Nat.beq (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0)).1) 0)
              · dsimp only
                have hmw0_2 := h_hdr_mid hdr (Int.sub nh hdr.h0) hchk
                have hmw1_2 := h_hdr_mid hdr (Int.add (Int.sub nh hdr.h0) 1) hchk
                rcases hm0_2 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨nO0_2, mw0_2⟩
                rcases hm1_2 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0) with ⟨nO1_2, mw1_2⟩
                rw [hm0_2] at hmw0_2; rw [hm1_2] at hmw1_2; dsimp only
                let iw1_2 := ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0)).1
                have sim2 := h_horiz_sim hdr false (Int.sub nh hdr.h0) nO0_2 nO1_2 iwF_hf iw1_2 mw0_2 mw1_2 hmw0_2 hmw1_2
                  (khGetDiff T_prev (Int.sub nh hdr.h0)) rv1 act1 tc1A vc1A tc1B vc1B htc1A hvc1A htc1B hvc1B
                cases h2A : khAttachHorizResLoop hdr false (Int.sub nh hdr.h0) nO0_2 nO1_2 iwF_hf iw1_2 mw0_2 mw1_2 (khGetDiff T_prev (Int.sub nh hdr.h0)) rv1 act1 tc1A vc1A <;>
                  cases h2B : khAttachHorizResLoop hdr false (Int.sub nh hdr.h0) nO0_2 nO1_2 iwF_hf iw1_2 mw0_2 mw1_2 (khGetDiff T_prev (Int.sub nh hdr.h0)) rv1 act1 tc1B vc1B
                · have h2A' := h2A; have h2B' := h2B; dsimp only [iw1_2] at h2A' h2B'
                  simp only [h2A', h2B']; exact ⟨_, tc1A, vc1A, sc0, tc1B, vc1B, .empty, rfl, rfl, htc1A, hvc1A, hsc0⟩
                · have hm := sim2.1; rw [h2A, h2B] at hm; cases hm
                · have hm := sim2.1; rw [h2A, h2B] at hm; cases hm
                · rename_i q2A q2B
                  rcases q2A with ⟨rv2, act2, tc2A, vc2A⟩
                  rcases q2B with ⟨rv2', act2', tc2B, vc2B⟩
                  have ⟨htc2A, hvc2A⟩ := sim2.2 rv2 act2 tc2A vc2A h2A
                  have hm2 := sim2.1; rw [h2A, h2B] at hm2
                  rcases Option.some.inj hm2 with ⟨rfl, rfl⟩
                  have h2A' := h2A; have h2B' := h2B; dsimp only [iw1_2] at h2A' h2B'
                  simp only [h2A', h2B']
                  cases hb3 : (Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0)
                  · dsimp only
                    have sim3 := h_sad_sim hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw0_2 nO0_2 0 rv2 act2 sc0 .empty hsc0 (h_vs_emp hdr)
                    cases h3A : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw0_2 nO0_2 0 rv2 act2 sc0 <;>
                      cases h3B : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw0_2 nO0_2 0 rv2 act2 .empty
                    · exact ⟨_, tc2A, vc2A, sc0, tc2B, vc2B, .empty, rfl, rfl, htc2A, hvc2A, hsc0⟩
                    · have hm := sim3.1; rw [h3A, h3B] at hm; cases hm
                    · have hm := sim3.1; rw [h3A, h3B] at hm; cases hm
                    · rename_i q3A q3B
                      rcases q3A with ⟨rv3, act3, sc3A⟩; rcases q3B with ⟨rv3', act3', sc3B⟩
                      have hsc3A := sim3.2 rv3 act3 sc3A h3A
                      have hm3 := sim3.1; rw [h3A, h3B] at hm3
                      rcases Option.some.inj hm3 with ⟨rfl, rfl⟩
                      exact ⟨_, tc2A, vc2A, sc3A, tc2B, vc2B, sc3B, rfl, rfl, htc2A, hvc2A, hsc3A⟩
                  · exact ⟨_, tc2A, vc2A, sc0, tc2B, vc2B, .empty, rfl, rfl, htc2A, hvc2A, hsc0⟩
              · dsimp only
                cases hb3 : (Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0)
                · dsimp only
                  rcases hm_hf : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨nO_hf, mw_hf⟩
                  dsimp only
                  have sim3 := h_sad_sim hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 rv1 act1 sc0 .empty hsc0 (h_vs_emp hdr)
                  cases h3A : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 rv1 act1 sc0 <;>
                    cases h3B : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 rv1 act1 .empty
                  · exact ⟨_, tc1A, vc1A, sc0, tc1B, vc1B, .empty, rfl, rfl, htc1A, hvc1A, hsc0⟩
                  · have hm := sim3.1; rw [h3A, h3B] at hm; cases hm
                  · have hm := sim3.1; rw [h3A, h3B] at hm; cases hm
                  · rename_i q3A q3B
                    rcases q3A with ⟨rv3, act3, sc3A⟩; rcases q3B with ⟨rv3', act3', sc3B⟩
                    have hsc3A := sim3.2 rv3 act3 sc3A h3A
                    have hm3 := sim3.1; rw [h3A, h3B] at hm3
                    rcases Option.some.inj hm3 with ⟨rfl, rfl⟩
                    exact ⟨_, tc1A, vc1A, sc3A, tc1B, vc1B, sc3B, rfl, rfl, htc1A, hvc1A, hsc3A⟩
                · exact ⟨_, tc1A, vc1A, sc0, tc1B, vc1B, .empty, rfl, rfl, htc1A, hvc1A, hsc0⟩
          · dsimp only
            cases hb2 : (Nat.beq iwF_hf 0 ||
                         Nat.beq (((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0)).1) 0)
            · dsimp only
              have hmw0_2 := h_hdr_mid hdr (Int.sub nh hdr.h0) hchk
              have hmw1_2 := h_hdr_mid hdr (Int.add (Int.sub nh hdr.h0) 1) hchk
              rcases hm0_2 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨nO0_2, mw0_2⟩
              rcases hm1_2 : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0) with ⟨nO1_2, mw1_2⟩
              rw [hm0_2] at hmw0_2; rw [hm1_2] at hmw1_2; dsimp only
              let iw1_2 := ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add (Int.sub nh hdr.h0) 1))).getD (0, 0)).1
              have sim2 := h_horiz_sim hdr false (Int.sub nh hdr.h0) nO0_2 nO1_2 iwF_hf iw1_2 mw0_2 mw1_2 hmw0_2 hmw1_2
                (khGetDiff T_prev (Int.sub nh hdr.h0)) (khVec4096Const .empty) .empty tc0 vc0 .empty .empty htc0 hvc0 (h_vt_emp hdr) (h_vv_emp hdr)
              cases h2A : khAttachHorizResLoop hdr false (Int.sub nh hdr.h0) nO0_2 nO1_2 iwF_hf iw1_2 mw0_2 mw1_2 (khGetDiff T_prev (Int.sub nh hdr.h0)) (khVec4096Const .empty) .empty tc0 vc0 <;>
                cases h2B : khAttachHorizResLoop hdr false (Int.sub nh hdr.h0) nO0_2 nO1_2 iwF_hf iw1_2 mw0_2 mw1_2 (khGetDiff T_prev (Int.sub nh hdr.h0)) (khVec4096Const .empty) .empty .empty .empty
              · have h2A' := h2A; have h2B' := h2B; dsimp only [iw1_2] at h2A' h2B'
                simp only [h2A', h2B']; exact ⟨_, tc0, vc0, sc0, .empty, .empty, .empty, rfl, rfl, htc0, hvc0, hsc0⟩
              · have hm := sim2.1; rw [h2A, h2B] at hm; cases hm
              · have hm := sim2.1; rw [h2A, h2B] at hm; cases hm
              · rename_i q2A q2B
                rcases q2A with ⟨rv2, act2, tc2A, vc2A⟩
                rcases q2B with ⟨rv2', act2', tc2B, vc2B⟩
                have ⟨htc2A, hvc2A⟩ := sim2.2 rv2 act2 tc2A vc2A h2A
                have hm2 := sim2.1; rw [h2A, h2B] at hm2
                rcases Option.some.inj hm2 with ⟨rfl, rfl⟩
                have h2A' := h2A; have h2B' := h2B; dsimp only [iw1_2] at h2A' h2B'
                simp only [h2A', h2B']
                cases hb3 : (Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0)
                · dsimp only
                  have sim3 := h_sad_sim hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw0_2 nO0_2 0 rv2 act2 sc0 .empty hsc0 (h_vs_emp hdr)
                  cases h3A : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw0_2 nO0_2 0 rv2 act2 sc0 <;>
                    cases h3B : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw0_2 nO0_2 0 rv2 act2 .empty
                  · exact ⟨_, tc2A, vc2A, sc0, tc2B, vc2B, .empty, rfl, rfl, htc2A, hvc2A, hsc0⟩
                  · have hm := sim3.1; rw [h3A, h3B] at hm; cases hm
                  · have hm := sim3.1; rw [h3A, h3B] at hm; cases hm
                  · rename_i q3A q3B
                    rcases q3A with ⟨rv3, act3, sc3A⟩; rcases q3B with ⟨rv3', act3', sc3B⟩
                    have hsc3A := sim3.2 rv3 act3 sc3A h3A
                    have hm3 := sim3.1; rw [h3A, h3B] at hm3
                    rcases Option.some.inj hm3 with ⟨rfl, rfl⟩
                    exact ⟨_, tc2A, vc2A, sc3A, tc2B, vc2B, sc3B, rfl, rfl, htc2A, hvc2A, hsc3A⟩
                · exact ⟨_, tc2A, vc2A, sc0, tc2B, vc2B, .empty, rfl, rfl, htc2A, hvc2A, hsc0⟩
            · dsimp only
              cases hb3 : (Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0)
              · dsimp only
                rcases hm_hf : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with ⟨nO_hf, mw_hf⟩
                dsimp only
                have sim3 := h_sad_sim hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 (khVec4096Const .empty) .empty sc0 .empty hsc0 (h_vs_emp hdr)
                cases h3A : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 (khVec4096Const .empty) .empty sc0 <;>
                  cases h3B : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 (khVec4096Const .empty) .empty .empty
                · exact ⟨_, tc0, vc0, sc0, .empty, .empty, .empty, rfl, rfl, htc0, hvc0, hsc0⟩
                · have hm := sim3.1; rw [h3A, h3B] at hm; cases hm
                · have hm := sim3.1; rw [h3A, h3B] at hm; cases hm
                · rename_i q3A q3B
                  rcases q3A with ⟨rv3, act3, sc3A⟩; rcases q3B with ⟨rv3', act3', sc3B⟩
                  have hsc3A := sim3.2 rv3 act3 sc3A h3A
                  have hm3 := sim3.1; rw [h3A, h3B] at hm3
                  rcases Option.some.inj hm3 with ⟨rfl, rfl⟩
                  exact ⟨_, tc0, vc0, sc3A, .empty, .empty, sc3B, rfl, rfl, htc0, hvc0, hsc3A⟩
              · exact ⟨_, tc0, vc0, sc0, .empty, .empty, .empty, rfl, rfl, htc0, hvc0, hsc0⟩
        obtain ⟨dList, tcA, vcA, scA, tcB, vcB, scB, hA, hB, htcA, hvcA, hscA⟩ := h_two
        exact ⟨dList, tcA, vcA, scA, hA, by rw [hB], htcA, hvcA, hscA⟩

      unfold khFastAttachAll5 khFastAttach5
      rw [hhdr]
      dsimp only
      have h_loop : ∀ (xs : List (ℤ × List (KhMatching × ℤ))) (caches : KhAttachCaches) (acc : List KhTangleDeg),
          ValidTopoC hdr caches.1 → ValidValC hdr caches.2.1 → ValidSadC hdr caches.2.2 →
          khFastAttachAll5.loop T_prev c win hdr xs caches acc =
            acc.reverse ++ xs.map (fun p => KhTangleDeg.mk p.1 p.2 (khFastAttachDiffDeg5 T_prev hdr c win p.1)) := by
        intro xs
        induction xs with
        | nil => intro _ acc _ _ _; simp [khFastAttachAll5.loop]
        | cons p rest ih =>
            rcases p with ⟨nh, oList⟩
            intro ⟨tc0, vc0, sc0⟩ acc htc hvc hsc
            unfold khFastAttachAll5.loop
            obtain ⟨dList, tc', vc', sc', hA, hB, htc', hvc', hsc'⟩ :=
              h_cached_deg nh tc0 vc0 sc0 htc hvc hsc
            have hdeg : khFastAttachDiffDeg5 T_prev hdr c win nh = dList := by
              unfold khFastAttachDiffDeg5
              rw [hB]
            simp only [List.map_cons, hA, hdeg, h_rDegShallow_id]
            rw [ih (tc', vc', sc') _ htc' hvc' hsc']
            simp [List.reverse_cons, List.append_assoc]
      rw [h_loop hdr.sortedObjs (.empty, .empty, .empty) [] (h_vt_emp hdr) (h_vv_emp hdr) (h_vs_emp hdr)]
      simp

    exact ⟨⟨h_attEq, h_slice_append, h_3stage⟩, h_all5⟩

  
  have h_s3 :
      (∀ s₁ s₂ : KhElimLoopState, khElimStateEqBool s₁ s₂ = true → s₁ = s₂) ∧
      (∀ (nS nT : ℕ) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
         (d₁ d₂ : List ((ℕ × ℕ) × KhCobLinComb)) (st : KhElimLoopState),
         khLoadDHSlice nS nT idHVec idH1Vec (d₁ ++ d₂) st =
           (khLoadDHSlice nS nT idHVec idH1Vec d₁ st).bind
             (khLoadDHSlice nS nT idHVec idH1Vec d₂)) ∧
      (∀ (oH oH1 : List (KhMatching × ℤ)) (cnt : ℕ)
         (mVec : KhVec256 KhMatching) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
         (sTrieOrder : List ℕ) (f₁ f₂ : ℕ) (st : KhElimLoopState),
         khInternElimPair oH oH1 = some (cnt, mVec, idHVec, idH1Vec) →
         khRunElimFuelChunk oH.length sTrieOrder mVec idHVec idH1Vec (f₁ + f₂) st =
           (khRunElimFuelChunk oH.length sTrieOrder mVec idHVec idH1Vec f₁ st).bind
             (khRunElimFuelChunk oH.length sTrieOrder mVec idHVec idH1Vec f₂)) ∧
      (∀ (oH oH1 : List (KhMatching × ℤ)) (dH : List ((ℕ × ℕ) × KhCobLinComb))
         (cnt : ℕ) (mVec : KhVec256 KhMatching) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
         (sTrieOrder : List ℕ) (st₀ st_fin : KhElimLoopState),
         oH.length ≤ 4096 → oH1.length ≤ 4096 →
         khInternElimPair oH oH1 = some (cnt, mVec, idHVec, idH1Vec) →
         khBuildSTrieOrder oH.length = some sTrieOrder →
         khLoadDHSlice oH.length oH1.length idHVec idH1Vec dH
           (khEmptyElimLoopState oH.length oH1.length) = some st₀ →
         khRunElimFuelChunk oH.length sTrieOrder mVec idHVec idH1Vec
           (2 * min oH.length oH1.length + 4) st₀ = some st_fin →
         khFastElimCore5 oH oH1 dH = some (khFinishElimCoreState oH oH1 sTrieOrder st_fin)) := by
    have h_elimEq : ∀ s₁ s₂ : KhElimLoopState, khElimStateEqBool s₁ s₂ = true → s₁ = s₂ := by
      rintro ⟨c1, p1, as1, at1, rn1, hp1, rd1, cd1, pr1, op1, cm1⟩
             ⟨c2, p2, as2, at2, rn2, hp2, rd2, cd2, pr2, op2, cm2⟩ h
      unfold khElimStateEqBool at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hp⟩, has⟩, hat⟩, hrn⟩, hhp⟩, hrd⟩, hcd⟩, hpr⟩, hop⟩, hcm⟩
      rw [(h_natListEq _ _).mp hc, Nat.beq_eq.mp hp, Nat.beq_eq.mp has, Nat.beq_eq.mp hat,
          Nat.beq_eq.mp hrn, Nat.beq_eq.mp hhp,
          h_vec4096Eq (fun _ _ hx => Nat.beq_eq.mp hx) _ _ hrd,
          h_vec4096Eq (fun _ _ hx => Nat.beq_eq.mp hx) _ _ hcd,
          h_vec4096Eq (h_trieEq (fun _ _ hx => (h_intEq_iff _ _).mp hx)) _ _ hpr,
          h_vec4096Eq (h_trieEq (fun _ _ hx => Nat.beq_eq.mp hx)) _ _ hop,
          h_vec4096Eq (fun _ _ hx => Nat.beq_eq.mp hx) _ _ hcm]

    have h_v16_mod_some : ∀ {α : Type} {f : α → Option α},
        (∀ a, ∃ b, f a = some b) →
        ∀ (v : KhVec16 α) (i : ℕ), ∃ v', khVec16ModifyOpt f v i = some v' := by
      rintro α f hf ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15⟩ i
      unfold khVec16ModifyOpt; dsimp only
      cases Nat.ble 8 i
      · cases Nat.ble 4 i
        · cases Nat.ble 2 i
          · cases Nat.beq i 0
            · obtain ⟨x, hx⟩ := hf a1; rw [hx]; exact ⟨_, rfl⟩
            · obtain ⟨x, hx⟩ := hf a0; rw [hx]; exact ⟨_, rfl⟩
          · cases Nat.beq i 2
            · obtain ⟨x, hx⟩ := hf a3; rw [hx]; exact ⟨_, rfl⟩
            · obtain ⟨x, hx⟩ := hf a2; rw [hx]; exact ⟨_, rfl⟩
        · cases Nat.ble 6 i
          · cases Nat.beq i 4
            · obtain ⟨x, hx⟩ := hf a5; rw [hx]; exact ⟨_, rfl⟩
            · obtain ⟨x, hx⟩ := hf a4; rw [hx]; exact ⟨_, rfl⟩
          · cases Nat.beq i 6
            · obtain ⟨x, hx⟩ := hf a7; rw [hx]; exact ⟨_, rfl⟩
            · obtain ⟨x, hx⟩ := hf a6; rw [hx]; exact ⟨_, rfl⟩
      · cases Nat.ble 12 i
        · cases Nat.ble 10 i
          · cases Nat.beq i 8
            · obtain ⟨x, hx⟩ := hf a9; rw [hx]; exact ⟨_, rfl⟩
            · obtain ⟨x, hx⟩ := hf a8; rw [hx]; exact ⟨_, rfl⟩
          · cases Nat.beq i 10
            · obtain ⟨x, hx⟩ := hf a11; rw [hx]; exact ⟨_, rfl⟩
            · obtain ⟨x, hx⟩ := hf a10; rw [hx]; exact ⟨_, rfl⟩
        · cases Nat.ble 14 i
          · cases Nat.beq i 12
            · obtain ⟨x, hx⟩ := hf a13; rw [hx]; exact ⟨_, rfl⟩
            · obtain ⟨x, hx⟩ := hf a12; rw [hx]; exact ⟨_, rfl⟩
          · cases Nat.beq i 14
            · obtain ⟨x, hx⟩ := hf a15; rw [hx]; exact ⟨_, rfl⟩
            · obtain ⟨x, hx⟩ := hf a14; rw [hx]; exact ⟨_, rfl⟩
    have h_v16_set_eq : ∀ {α : Type} {rf : α → Option α},
        (∀ x, rf x = some x) → ∀ (v : KhVec16 α) (i : ℕ) (x : α),
          khVec16SetOpt rf v i x = some (khVec16Set rf v i x) := by
      intro α rf hrf v i x
      unfold khVec16Set
      obtain ⟨v', hv'⟩ : ∃ v', khVec16SetOpt rf v i x = some v' :=
        h_v16_mod_some (fun _ => ⟨x, h_forceOpt_id hrf x⟩) v i
      rw [hv']; rfl
    have h_v256_set_eq : ∀ {α : Type} {rf : α → Option α},
        (∀ x, rf x = some x) → ∀ (v : KhVec256 α) (i : ℕ) (x : α),
          khVec256SetOpt rf v i x = some (khVec256Set rf v i x) := by
      intro α rf hrf v i x
      unfold khVec256Set
      obtain ⟨v', hv'⟩ : ∃ v', khVec256SetOpt rf v i x = some v' :=
        h_v16_mod_some (fun sub => ⟨_, h_v16_set_eq hrf sub (Nat.land i 15) x⟩) v (Nat.shiftRight i 4)
      rw [hv']; rfl
    have h_v4096_set_eq : ∀ {α : Type} {rf : α → Option α},
        (∀ x, rf x = some x) → ∀ (v : KhVec4096 α) (i : ℕ) (x : α),
          khVec4096SetOpt rf v i x = some (khVec4096Set rf v i x) := by
      intro α rf hrf v i x
      unfold khVec4096Set
      obtain ⟨v', hv'⟩ : ∃ v', khVec4096SetOpt rf v i x = some v' :=
        h_v16_mod_some (fun sub => ⟨_, h_v256_set_eq hrf sub (Nat.land i 255) x⟩) v (Nat.shiftRight i 8)
      rw [hv']; rfl

    have h_loadLoop_append : ∀ (nS nT : ℕ) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
        (d₁ d₂ : List ((ℕ × ℕ) × KhCobLinComb))
        (oV : KhVec4096 (KhNatTrie ℕ)) (cmV rdV cdV : KhVec4096 ℕ)
        (prV : KhVec4096 (KhNatTrie ℤ)) (rneM hpM : ℕ),
        khLoadDHLoop nS nT idHVec idH1Vec (d₁ ++ d₂) oV cmV rdV cdV prV rneM hpM =
          match khLoadDHLoop nS nT idHVec idH1Vec d₁ oV cmV rdV cdV prV rneM hpM with
          | none => none
          | some (oV', cmV', rdV', cdV', prV', rneM', hpM') =>
              khLoadDHLoop nS nT idHVec idH1Vec d₂ oV' cmV' rdV' cdV' prV' rneM' hpM' := by
      intro nS nT idHVec idH1Vec d₁
      induction d₁ with
      | nil => intros; rfl
      | cons e rest ih =>
          rcases e with ⟨⟨s, t⟩, lc⟩
          intro d₂ oV cmV rdV cdV prV rneM hpM
          simp only [List.cons_append, khLoadDHLoop]
          cases Nat.ble (Nat.add s 1) nS && Nat.ble (Nat.add t 1) nT && !lc.isEmpty
          · rfl
          · dsimp only
            cases khPackLcQ4 lc with
            | none => rfl
            | some pk =>
                dsimp only
                cases (khTrieGetFast (khVec4096Get oV s) t).isSome <;>
                  cases (Nat.beq (khVec4096Get idHVec s).1 (khVec4096Get idH1Vec t).1 &&
                         khIntEq (khVec4096Get idHVec s).2 (khVec4096Get idH1Vec t).2) <;>
                  dsimp only
                · simp only [h_v4096_set_eq h_rNat_id, h_v4096_set_eq h_pingNat_id,
                             h_strictSet_force, h_pingNat_id, h_v4096_set_eq h_rTrie_id]
                  exact ih d₂ _ _ _ _ _ _ _
                · cases Nat.beq (Nat.land pk 65535) 32768 <;>
                    dsimp only <;>
                    simp only [h_strictSet_force] <;>
                    cases khTrieIsNil _ <;>
                    simp only [h_v4096_set_eq h_rNat_id, h_v4096_set_eq h_pingNat_id,
                               h_v4096_set_eq h_rTrie_id, h_strictSet_force, h_pingNat_id] <;>
                    exact ih d₂ _ _ _ _ _ _ _
                · simp only [h_strictSet_force, h_pingNat_id, h_v4096_set_eq h_rTrie_id]
                  exact ih d₂ _ _ _ _ _ _ _
                · cases Nat.beq (Nat.land pk 65535) 32768 <;>
                    dsimp only <;>
                    simp only [h_strictSet_force] <;>
                    cases khTrieIsNil _ <;>
                    simp only [h_v4096_set_eq h_rTrie_id, h_strictSet_force, h_pingNat_id] <;>
                    exact ih d₂ _ _ _ _ _ _ _

    have h_loadSlice_append : ∀ (nS nT : ℕ) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
        (d₁ d₂ : List ((ℕ × ℕ) × KhCobLinComb)) (st : KhElimLoopState),
        khLoadDHSlice nS nT idHVec idH1Vec (d₁ ++ d₂) st =
          (khLoadDHSlice nS nT idHVec idH1Vec d₁ st).bind
            (khLoadDHSlice nS nT idHVec idH1Vec d₂) := by
      intro nS nT idHVec idH1Vec d₁ d₂ st
      unfold khLoadDHSlice
      rw [h_loadLoop_append]
      cases khLoadDHLoop nS nT idHVec idH1Vec d₁ st.outPk st.colMask st.rowDeg st.colDeg st.pivRow st.rowNeMask st.hasPivMask with
      | none => rfl
      | some q1 =>
          rcases q1 with ⟨oV, cmV, rdV, cdV, prV, rneM, hpM⟩
          dsimp only [Option.bind]

    
    let Vec16All {α : Type} (P : α → Prop) (v : KhVec16 α) : Prop :=
      match v with
      | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
          P a0 ∧ P a1 ∧ P a2 ∧ P a3 ∧ P a4 ∧ P a5 ∧ P a6 ∧ P a7 ∧
          P a8 ∧ P a9 ∧ P a10 ∧ P a11 ∧ P a12 ∧ P a13 ∧ P a14 ∧ P a15
    let Vec256All {α : Type} (P : α → Prop) : KhVec256 α → Prop := Vec16All (Vec16All P)
    let Vec4096All {α : Type} (P : α → Prop) : KhVec4096 α → Prop := Vec16All (Vec256All P)

    have h_v16_const : ∀ {α : Type} {P : α → Prop} {d : α}, P d → Vec16All P (khVec16Const d) :=
      fun hd => ⟨hd, hd, hd, hd, hd, hd, hd, hd, hd, hd, hd, hd, hd, hd, hd, hd⟩
    have h_v256_const : ∀ {α : Type} {P : α → Prop} {d : α}, P d → Vec256All P (khVec256Const d) := by
      intro α P d hd
      unfold khVec256Const
      rw [h_rVec16_id]
      exact h_v16_const (h_v16_const hd)
    have h_v4096_const : ∀ {α : Type} {P : α → Prop} {d : α}, P d → Vec4096All P (khVec4096Const d) := by
      intro α P d hd
      unfold khVec4096Const
      rw [h_rVec16_id]
      exact h_v16_const (h_v256_const hd)

    have h_v16_get : ∀ {α : Type} {P : α → Prop} {v : KhVec16 α} (i : ℕ),
        Vec16All P v → P (khVec16Get v i) := by
      rintro α P ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15⟩ i
        ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
      unfold khVec16Get; dsimp only
      cases Nat.ble 8 i
      · cases Nat.ble 4 i
        · cases Nat.ble 2 i
          · cases Nat.beq i 0 <;> assumption
          · cases Nat.beq i 2 <;> assumption
        · cases Nat.ble 6 i
          · cases Nat.beq i 4 <;> assumption
          · cases Nat.beq i 6 <;> assumption
      · cases Nat.ble 12 i
        · cases Nat.ble 10 i
          · cases Nat.beq i 8 <;> assumption
          · cases Nat.beq i 10 <;> assumption
        · cases Nat.ble 14 i
          · cases Nat.beq i 12 <;> assumption
          · cases Nat.beq i 14 <;> assumption
    have h_v4096_get : ∀ {α : Type} (P : α → Prop) {v : KhVec4096 α} (i : ℕ),
        Vec4096All P v → P (khVec4096Get v i) := by
      intro α P v i hv
      exact h_v16_get _ (h_v16_get _ (h_v16_get _ hv))

    have h_v16_mod_all : ∀ {α : Type} {P : α → Prop} {f : α → Option α},
        (∀ a b, P a → f a = some b → P b) →
        ∀ {v v' : KhVec16 α} {i : ℕ}, Vec16All P v → khVec16ModifyOpt f v i = some v' → Vec16All P v' := by
      intro α P f hf v v' i hv h
      rcases v with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15⟩
      rcases hv with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
      unfold khVec16ModifyOpt at h; dsimp only at h
      cases hb8 : Nat.ble 8 i <;> rw [hb8] at h <;> dsimp only at h
      · cases hb4 : Nat.ble 4 i <;> rw [hb4] at h <;> dsimp only at h
        · cases hb2 : Nat.ble 2 i <;> rw [hb2] at h <;> dsimp only at h
          · cases hq : Nat.beq i 0 <;> rw [hq] at h <;> dsimp only at h
            · cases hx : f a1 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, hf _ _ h1 hx, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
            · cases hx : f a0 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨hf _ _ h0 hx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
          · cases hq : Nat.beq i 2 <;> rw [hq] at h <;> dsimp only at h
            · cases hx : f a3 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, hf _ _ h3 hx, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
            · cases hx : f a2 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, hf _ _ h2 hx, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
        · cases hb6 : Nat.ble 6 i <;> rw [hb6] at h <;> dsimp only at h
          · cases hq : Nat.beq i 4 <;> rw [hq] at h <;> dsimp only at h
            · cases hx : f a5 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, hf _ _ h5 hx, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
            · cases hx : f a4 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, hf _ _ h4 hx, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
          · cases hq : Nat.beq i 6 <;> rw [hq] at h <;> dsimp only at h
            · cases hx : f a7 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, h5, h6, hf _ _ h7 hx, h8, h9, h10, h11, h12, h13, h14, h15⟩
            · cases hx : f a6 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, h5, hf _ _ h6 hx, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
      · cases hb12 : Nat.ble 12 i <;> rw [hb12] at h <;> dsimp only at h
        · cases hb10 : Nat.ble 10 i <;> rw [hb10] at h <;> dsimp only at h
          · cases hq : Nat.beq i 8 <;> rw [hq] at h <;> dsimp only at h
            · cases hx : f a9 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hf _ _ h9 hx, h10, h11, h12, h13, h14, h15⟩
            · cases hx : f a8 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, hf _ _ h8 hx, h9, h10, h11, h12, h13, h14, h15⟩
          · cases hq : Nat.beq i 10 <;> rw [hq] at h <;> dsimp only at h
            · cases hx : f a11 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hf _ _ h11 hx, h12, h13, h14, h15⟩
            · cases hx : f a10 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hf _ _ h10 hx, h11, h12, h13, h14, h15⟩
        · cases hb14 : Nat.ble 14 i <;> rw [hb14] at h <;> dsimp only at h
          · cases hq : Nat.beq i 12 <;> rw [hq] at h <;> dsimp only at h
            · cases hx : f a13 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hf _ _ h13 hx, h14, h15⟩
            · cases hx : f a12 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hf _ _ h12 hx, h13, h14, h15⟩
          · cases hq : Nat.beq i 14 <;> rw [hq] at h <;> dsimp only at h
            · cases hx : f a15 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hf _ _ h15 hx⟩
            · cases hx : f a14 <;> rw [hx] at h; · cases h
              injection h with h'; subst h'; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hf _ _ h14 hx, h15⟩

    have h_v4096_set_all : ∀ {α : Type} (P : α → Prop) {rf : α → Option α},
        (∀ a, rf a = some a) →
        ∀ {v : KhVec4096 α} {i : ℕ} {x : α},
          Vec4096All P v → P x → Vec4096All P (khVec4096Set rf v i x) := by
      intro α P rf hrf v i x hv hx
      have h16 : ∀ {u u' : KhVec16 α} {j : ℕ}, Vec16All P u → khVec16SetOpt rf u j x = some u' → Vec16All P u' := by
        intro u u' j hu hs
        exact h_v16_mod_all (fun _ b _ hb => by rw [h_forceOpt_id hrf x] at hb; injection hb with h'; subst h'; exact hx) hu hs
      have h256 : ∀ {u u' : KhVec256 α} {j : ℕ}, Vec256All P u → khVec256SetOpt rf u j x = some u' → Vec256All P u' := by
        intro u u' j hu hs
        exact h_v16_mod_all (fun _ _ ha hb => h16 ha hb) hu hs
      exact h_v16_mod_all (fun _ _ ha hb => h256 ha hb) hv (h_v4096_set_eq hrf v i x)
    have h_intern_lt : ∀ (oH oH1 : List (KhMatching × ℤ)) (cnt : ℕ)
        (mVec : KhVec256 KhMatching) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ)),
        khInternElimPair oH oH1 = some (cnt, mVec, idHVec, idH1Vec) →
        (∀ i, (khVec4096Get idHVec i).1 < 256) ∧ (∀ i, (khVec4096Get idH1Vec i).1 < 256) := by
      intro oH oH1 cnt mVec idHVec idH1Vec hintern
      let rfBkt := khReifyHead (khReifyPair khReifyMatching khReifyNat)
      have h_rfBkt_id : ∀ x, rfBkt x = some x := h_rHead_id (h_rPair_id h_rMatching_id h_rNat_id)
      let ValidBktTrie (hT : KhNatTrie (List (KhMatching × ℕ))) : Prop :=
        ∀ hk bkt p, khTrieGetFast hT hk = some bkt → p ∈ bkt → p.2 < 256
      have h_loop1 : ∀ (xs : List (KhMatching × ℤ)) (idx c0 : ℕ)
          (mV : KhVec256 KhMatching) (hT : KhNatTrie (List (KhMatching × ℕ)))
          (idV : KhVec4096 (ℕ × ℤ)) (c1 : ℕ) (mV' : KhVec256 KhMatching)
          (hT' : KhNatTrie (List (KhMatching × ℕ))) (idV' : KhVec4096 (ℕ × ℤ)),
          ValidBktTrie hT → Vec4096All (fun p => p.1 < 256) idV →
          khInternElimPair.loop1 rfBkt idx xs c0 mV hT idV = some (c1, mV', hT', idV') →
          ValidBktTrie hT' ∧ Vec4096All (fun p => p.1 < 256) idV' := by
        intro xs
        induction xs with
        | nil =>
            intro _ _ _ _ _ _ _ _ _ hhT hidV h
            unfold khInternElimPair.loop1 at h
            rcases Option.some.inj h with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨hhT, hidV⟩
        | cons mq rest ih =>
            rcases mq with ⟨M, q⟩
            intro idx c0 mV hT idV c1 mV' hT' idV' hhT hidV h
            unfold khInternElimPair.loop1 at h
            dsimp only at h
            let hk := khHashMatchingAux M 7
            let bkt := (khTrieGetFast hT hk).getD []
            have hbkt : ∀ p ∈ bkt, p.2 < 256 := by
              dsimp only [bkt]
              cases hget : khTrieGetFast hT hk with
              | none => intro p hp; cases hp
              | some b => intro p hp; exact hhT hk b p hget hp
            cases hfind : bkt.find? (fun p => khMatchingEq M p.1) with
            | some pm =>
                rcases pm with ⟨_, mid⟩
                have hmid : mid < 256 := hbkt _ (List.mem_of_find?_eq_some hfind)
                dsimp only [bkt, hk] at hfind
                rw [hfind] at h
                dsimp only at h
                rw [h_v4096_set_eq (h_rPair_id h_rNat_id h_rInt_id), h_rNat_id] at h
                dsimp only at h
                exact ih _ _ _ _ _ _ _ _ _ hhT
                  (h_v4096_set_all (fun p : ℕ × ℤ => p.1 < 256) (h_rPair_id h_rNat_id h_rInt_id) hidV hmid) h
            | none =>
                dsimp only [bkt, hk] at hfind
                rw [hfind] at h
                dsimp only at h
                cases hble : Nat.ble 256 c0
                · rw [hble] at h
                  dsimp only at h
                  have hc0 : c0 < 256 := (h_ble_f 256 c0).mp hble
                  dsimp only [rfBkt] at h h_rfBkt_id ⊢
                  simp only [h_v256_set_eq h_rMatching_id, h_strictSet_force,
                             h_v4096_set_eq (h_rPair_id h_rNat_id h_rInt_id), h_rNat_id] at h
                  have hhT1 : ValidBktTrie (khStrictSet (khReifyHead (khReifyPair khReifyMatching khReifyNat)) hT hk (some ((M, c0) :: bkt))) := by
                    intro hk' bkt' p hget' hp
                    rw [h_strictSet_get h_rfBkt_id] at hget'
                    split_ifs at hget' with heq_k
                    · injection hget' with hb'; subst hb'
                      rcases List.mem_cons.mp hp with rfl | hp'
                      · exact hc0
                      · exact hbkt p hp'
                    · exact hhT hk' bkt' p hget' hp
                  dsimp only [bkt, hk] at hhT1
                  exact ih _ _ _ _ _ _ _ _ _ hhT1
                    (h_v4096_set_all (fun p : ℕ × ℤ => p.1 < 256) (h_rPair_id h_rNat_id h_rInt_id) hidV hc0) h
                · rw [hble] at h; cases h
      unfold khInternElimPair at hintern
      dsimp only at hintern
      cases hl1 : khInternElimPair.loop1 rfBkt 0 oH 0 (khVec256Const []) .empty (khVec4096Const (0, 0)) with
      | none => dsimp only [rfBkt] at hl1; rw [hl1] at hintern; cases hintern
      | some q1 =>
          rcases q1 with ⟨cnt1, mV1, hT1, idH1_tmp⟩
          have ⟨hhT1, hid1⟩ := h_loop1 oH 0 0 (khVec256Const []) .empty (khVec4096Const (0, 0))
            cnt1 mV1 hT1 idH1_tmp (fun _ _ _ hg => by cases hg) (h_v4096_const (by decide)) hl1
          dsimp only [rfBkt] at hl1
          rw [hl1] at hintern
          dsimp only at hintern
          cases hl2 : khInternElimPair.loop1 rfBkt 0 oH1 cnt1 mV1 hT1 (khVec4096Const (1, 0)) with
          | none => dsimp only [rfBkt] at hl2; rw [hl2] at hintern; cases hintern
          | some q2 =>
              rcases q2 with ⟨cnt2, mV2, hT2, idH2_tmp⟩
              have ⟨_, hid2⟩ := h_loop1 oH1 0 cnt1 mV1 hT1 (khVec4096Const (1, 0))
                cnt2 mV2 hT2 idH2_tmp hhT1 (h_v4096_const (by decide)) hl2
              dsimp only [rfBkt] at hl2
              rw [hl2] at hintern
              rcases Option.some.inj hintern with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨fun i => h_v4096_get (fun p : ℕ × ℤ => p.1 < 256) i hid1,
                     fun i => h_v4096_get (fun p : ℕ × ℤ => p.1 < 256) i hid2⟩

    have h_lanes_lt : ∀ (pk : ℕ) (p : ℕ × ℤ), p ∈ khExtractLanes pk → p.1 < 64 := by
      have h_aux : ∀ (fuel df cur m : ℕ) (acc : List (ℕ × ℤ)),
          m + fuel ≤ 64 → (∀ p ∈ acc, p.1 < 64) →
          ∀ p ∈ khExtractLanesAux fuel df cur m acc, p.1 < 64 := by
        intro fuel
        induction fuel with
        | zero =>
            intro _ _ _ acc _ hacc p hp
            unfold khExtractLanesAux at hp
            exact hacc p (List.mem_reverse.mp hp)
        | succ fuel ih =>
            intro df cur m acc hmf hacc
            unfold khExtractLanesAux
            cases Nat.beq df 0
            · dsimp only
              simp only [h_rInt_id, h_pingNat_id, h_rNat_id]
              cases Nat.beq (Nat.land df 65535) 0 <;> dsimp only
              · apply ih _ _ (Nat.add m 1) _ (by change m + 1 + fuel ≤ 64; omega)
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · omega
                · exact hacc p hp'
              · exact ih _ _ (Nat.add m 1) _ (by change m + 1 + fuel ≤ 64; omega) hacc
            · intro p hp; exact hacc p (List.mem_reverse.mp hp)
      intro pk p hp
      exact h_aux 64 _ pk 0 [] (by decide) (fun _ h => nomatch h) p hp

    have h_ins_gamma : ∀ (midT gPk t : ℕ) (grp : List (ℕ × ℕ × List ℕ)),
        midT < 256 → (∀ g ∈ grp, g.1 < 256) →
        ∀ g ∈ khInsertGammaGroup midT gPk t grp, g.1 < 256 := by
      intro midT gPk t grp hmid hgrp
      induction grp with
      | nil =>
          intro g hg; simp [khInsertGammaGroup] at hg; subst hg; exact hmid
      | cons hd tl ih =>
          rcases hd with ⟨m, pk, ts⟩
          unfold khInsertGammaGroup
          cases Nat.beq midT m && Nat.beq gPk pk <;> intro g hg <;> rcases List.mem_cons.mp hg with rfl | hmem
          · exact hgrp (m, pk, ts) List.mem_cons_self
          · exact ih (fun x hx => hgrp x (List.mem_cons_of_mem _ hx)) g hmem
          · exact hgrp (m, pk, ts) List.mem_cons_self
          · exact hgrp g (List.mem_cons_of_mem _ hmem)

    
    let mkTriK (ms mp mt : ℕ) : ℕ :=
      Nat.lor (Nat.shiftLeft ms 16) (Nat.lor (Nat.shiftLeft mp 8) mt)
    let mkMmK (m01 m12 : ℕ) : ℕ :=
      Nat.lor (Nat.shiftLeft m01 6) m12

    have h_triK_inj : ∀ {ms mp mt ms' mp' mt' : ℕ},
        ms < 256 → mp < 256 → mt < 256 → ms' < 256 → mp' < 256 → mt' < 256 →
        mkTriK ms mp mt = mkTriK ms' mp' mt' →
        ms = ms' ∧ mp = mp' ∧ mt = mt' := by
      intro ms mp mt ms' mp' mt' _ hmp hmt _ hmp' hmt' heq
      dsimp only [mkTriK] at heq
      obtain ⟨hms_eq, hrest⟩ := @h_shift_or_inj 16 ms ((mp <<< 8) ||| mt) ms' ((mp' <<< 8) ||| mt')
        (h_shift_or_lt (m := 8) (k := 8) hmp hmt)
        (h_shift_or_lt (m := 8) (k := 8) hmp' hmt') heq
      obtain ⟨hmp_eq, hmt_eq⟩ := @h_shift_or_inj 8 mp mt mp' mt' hmt hmt' hrest
      exact ⟨hms_eq, hmp_eq, hmt_eq⟩

    have h_mmK_inj : ∀ {m01 m12 m01' m12' : ℕ},
        m12 < 64 → m12' < 64 →
        mkMmK m01 m12 = mkMmK m01' m12' →
        m01 = m01' ∧ m12 = m12' := by
      intro m01 m12 m01' m12' hm12 hm12' heq
      dsimp only [mkMmK] at heq
      exact @h_shift_or_inj 6 m01 m12 m01' m12' hm12 hm12' heq

    let expETopo (mVec : KhVec256 KhMatching) (ms mp mt : ℕ) : Option (List KhCompSurfDesc) :=
      khBuildComposeTopo (khVec256Get mVec ms) (khVec256Get mVec mp) (khVec256Get mVec mt)
    let expEVal (tp : Option (List KhCompSurfDesc)) (m01 m12 : ℕ) : Option (ℕ × ℕ) :=
      khPackComposeItems (khEvalComposeTopo tp m01 m12) 0 0
    let ValidETopoC (mVec : KhVec256 KhMatching) (tC : KhFastTopoCache) : Prop :=
      ∀ ms < 256, ∀ mp < 256, ∀ mt < 256, ∀ tp,
        khTrieGetFast tC (mkTriK ms mp mt) = some tp → tp = expETopo mVec ms mp mt
    let ValidEValC (mVec : KhVec256 KhMatching) (vC : KhFastValCache) : Prop :=
      ∀ ms < 256, ∀ mp < 256, ∀ mt < 256, ∀ m01 < 64, ∀ m12 < 64, ∀ wt,
        khTrieGet2Fast vC (mkTriK ms mp mt) (mkMmK m01 m12) = some wt →
        expEVal (expETopo mVec ms mp mt) m01 m12 = some wt

    have h_vet_emp : ∀ mVec, ValidETopoC mVec .empty := by intro _ _ _ _ _ _ _ _ h; cases h
    have h_vev_emp : ∀ mVec, ValidEValC mVec .empty := by intro _ _ _ _ _ _ _ _ _ _ _ _ h; cases h

    have h_buildGOpMs_sim : ∀ (mVec : KhVec256 KhMatching) (midPiv : ℕ),
        midPiv < 256 →
        ∀ (ugList : List (ℕ × List (ℕ × ℤ) × List ℕ)),
          (∀ u ∈ ugList, u.1 < 256 ∧ ∀ p ∈ u.2.1, p.1 < 64) →
          ∀ (activeM01ByMs : KhVec256 ℕ) (mRem msMask : ℕ)
            (gOpV : KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)))
            (tC₁ tC₂ : KhFastTopoCache) (vC₁ vC₂ : KhFastValCache),
            ValidETopoC mVec tC₁ → ValidEValC mVec vC₁ →
            ValidETopoC mVec tC₂ → ValidEValC mVec vC₂ →
            ((khElimChunkLoop.buildGOpMs mVec midPiv (khVec256Get mVec midPiv) ugList activeM01ByMs
                mRem msMask gOpV tC₁ vC₁).map Prod.fst =
             (khElimChunkLoop.buildGOpMs mVec midPiv (khVec256Get mVec midPiv) ugList activeM01ByMs
                mRem msMask gOpV tC₂ vC₂).map Prod.fst) ∧
            (∀ gOp' tC₁' vC₁',
               khElimChunkLoop.buildGOpMs mVec midPiv (khVec256Get mVec midPiv) ugList activeM01ByMs
                 mRem msMask gOpV tC₁ vC₁ = some (gOp', tC₁', vC₁') →
               ValidETopoC mVec tC₁' ∧ ValidEValC mVec vC₁') := by
      intro mVec midPiv hmp ugList hug activeM01ByMs
      have h_gl_sim : ∀ (ms mt m01 : ℕ),
          ms < 256 → mt < 256 → m01 < 64 →
          ∀ (gl : List (ℕ × ℤ)), (∀ p ∈ gl, p.1 < 64) →
            ∀ (accG devG : ℕ) (vC₁ vC₂ : KhFastValCache),
              ValidEValC mVec vC₁ → ValidEValC mVec vC₂ →
              ((khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                  (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) m01 gl accG devG vC₁).map
                    (fun x => (x.1, x.2.1)) =
               (khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                  (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) m01 gl accG devG vC₂).map
                    (fun x => (x.1, x.2.1))) ∧
              (∀ aG dG vC₁',
                 khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                   (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) m01 gl accG devG vC₁ =
                     some (aG, dG, vC₁') →
                 ValidEValC mVec vC₁') := by
        intro ms mt m01 hms hmt hm01 gl
        have h_gl_step : ∀ (m12 : ℕ) (v4_2 : ℤ) (glRest : List (ℕ × ℤ)) (accG devG : ℕ) (vC : KhFastValCache),
            m12 < 64 → ValidEValC mVec vC →
            (expEVal (expETopo mVec ms midPiv mt) m01 m12 = none →
               khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                 (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) m01 ((m12, v4_2) :: glRest) accG devG vC = none) ∧
            (∀ w1024 wtSum, expEVal (expETopo mVec ms midPiv mt) m01 m12 = some (w1024, wtSum) →
               ∃ vC', ValidEValC mVec vC' ∧
                 (Nat.ble (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) 16000 = false →
                    khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                      (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) m01 ((m12, v4_2) :: glRest) accG devG vC = none) ∧
                 (Nat.ble (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) 16000 = true →
                    ∀ aGF, aGF = (if khIntNonneg v4_2 then Nat.add accG (Nat.mul v4_2.natAbs w1024)
                                  else Nat.sub accG (Nat.mul v4_2.natAbs w1024)) →
                    khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                      (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) m01 ((m12, v4_2) :: glRest) accG devG vC =
                    khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                      (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) m01 glRest aGF
                      (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) vC')) := by
          intro m12 v4_2 glRest accG devG vC hm12 hvC
          constructor
          · intro hnone
            unfold khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
            dsimp only
            cases hhit : khTrieGet2Fast vC (mkTriK ms midPiv mt) (mkMmK m01 m12) with
            | some wt =>
                have := hvC ms hms midPiv hmp mt hmt m01 hm01 m12 hm12 wt hhit
                rw [hnone] at this; cases this
            | none =>
                dsimp only
                dsimp only [expEVal] at hnone; rw [hnone]
          · intro w1024 wtSum hsome
            cases hhit : khTrieGet2Fast vC (mkTriK ms midPiv mt) (mkMmK m01 m12) with
            | some wt' =>
                have hwt := hvC ms hms midPiv hmp mt hmt m01 hm01 m12 hm12 wt' hhit
                rw [hsome] at hwt; injection hwt with hwt'; subst hwt'
                refine ⟨vC, hvC, ?_, ?_⟩
                · intro hble
                  unfold khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop; dsimp only
                  dsimp only [mkMmK] at hhit; rw [hhit]; dsimp only; rw [hble]
                · intro hble aGF haGF
                  conv_lhs => unfold khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                  dsimp only
                  dsimp only [mkMmK] at hhit; rw [hhit]; dsimp only; rw [hble]; dsimp only
                  cases hpos : khIntNonneg v4_2 <;>
                    simp only [hpos, Bool.false_eq_true, ↓reduceIte] at haGF <;>
                    dsimp only <;> subst haGF <;>
                    simp only [h_pingNat_id, h_rNat_id]
            | none =>
                dsimp only [expEVal] at hsome
                refine ⟨khStrictSet2 (khReifyPair khPingBigNat khReifyNat) vC
                          (mkTriK ms midPiv mt) (mkMmK m01 m12) (some (w1024, wtSum)), ?_, ?_, ?_⟩
                · intro ms' hms' mp' hmp' mt' hmt' m01' hm01' m12' hm12' wt' hget'
                  rw [h_strictSet2_get (h_rPair_id h_pingNat_id h_rNat_id)] at hget'
                  split_ifs at hget' with hk
                  · obtain ⟨htri, hmm⟩ := hk
                    obtain ⟨rfl, rfl, rfl⟩ := h_triK_inj hms' hmp' hmt' hms hmp hmt htri
                    obtain ⟨rfl, rfl⟩ := h_mmK_inj hm12' hm12 hmm
                    injection hget' with hwt'; subst hwt'
                    exact hsome
                  · exact hvC ms' hms' mp' hmp' mt' hmt' m01' hm01' m12' hm12' wt' hget'
                · intro hble
                  conv_lhs => unfold khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                  dsimp only
                  dsimp only [mkMmK] at hhit; rw [hhit]; dsimp only
                  rw [hsome]; dsimp only; rw [h_strictSet2_force]; dsimp only; rw [hble]
                · intro hble aGF haGF
                  conv_lhs => unfold khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                  dsimp only
                  dsimp only [mkMmK] at hhit; rw [hhit]; dsimp only
                  rw [hsome]; dsimp only; rw [h_strictSet2_force]; dsimp only; rw [hble]; dsimp only
                  cases hpos : khIntNonneg v4_2 <;>
                    simp only [hpos, Bool.false_eq_true, ↓reduceIte] at haGF <;>
                    dsimp only [mkMmK] <;> subst haGF <;>
                    simp only [h_pingNat_id, h_rNat_id]
        induction gl with
        | nil =>
            intro _ accG devG vC₁ vC₂ hvC₁ _
            unfold khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
            simp only [h_pingNat_id, h_rNat_id]
            exact ⟨rfl, fun _ _ _ h => by rcases Option.some.inj h with ⟨_, _, rfl⟩; exact hvC₁⟩
        | cons hd glRest ih =>
            rcases hd with ⟨m12, v4_2⟩
            intro hgl accG devG vC₁ vC₂ hvC₁ hvC₂
            have hm12 : m12 < 64 := hgl (m12, v4_2) List.mem_cons_self
            have hgl' : ∀ p ∈ glRest, p.1 < 64 := fun p hp => hgl p (List.mem_cons_of_mem _ hp)
            cases hexp : expEVal (expETopo mVec ms midPiv mt) m01 m12 with
            | none =>
                rw [(h_gl_step m12 v4_2 glRest accG devG vC₁ hm12 hvC₁).1 hexp,
                    (h_gl_step m12 v4_2 glRest accG devG vC₂ hm12 hvC₂).1 hexp]
                exact ⟨rfl, fun _ _ _ h => by cases h⟩
            | some wt =>
                rcases wt with ⟨w1024, wtSum⟩
                obtain ⟨vC₁', hvC₁', hs1_f, hs1_t⟩ := (h_gl_step m12 v4_2 glRest accG devG vC₁ hm12 hvC₁).2 w1024 wtSum hexp
                obtain ⟨vC₂', hvC₂', hs2_f, hs2_t⟩ := (h_gl_step m12 v4_2 glRest accG devG vC₂ hm12 hvC₂).2 w1024 wtSum hexp
                cases hble : Nat.ble (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) 16000
                · rw [hs1_f hble, hs2_f hble]
                  exact ⟨rfl, fun _ _ _ h => by cases h⟩
                · let aGF := if khIntNonneg v4_2 then Nat.add accG (Nat.mul v4_2.natAbs w1024)
                             else Nat.sub accG (Nat.mul v4_2.natAbs w1024)
                  rw [hs1_t hble aGF rfl, hs2_t hble aGF rfl]
                  exact ih hgl' _ _ vC₁' vC₂' hvC₁' hvC₂'
      have h_m01_sim : ∀ (ms mt : ℕ) (gLanes : List (ℕ × ℤ)),
          ms < 256 → mt < 256 → (∀ p ∈ gLanes, p.1 < 64) →
          ∀ (kRem mMask : ℕ) (mAcc : List (ℕ × ℕ × ℕ)) (vC₁ vC₂ : KhFastValCache),
            ValidEValC mVec vC₁ → ValidEValC mVec vC₂ →
            ((khElimChunkLoop.buildGOpMs.ugLoop.m01Loop gLanes
                (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) kRem mMask mAcc vC₁).map Prod.fst =
             (khElimChunkLoop.buildGOpMs.ugLoop.m01Loop gLanes
                (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) kRem mMask mAcc vC₂).map Prod.fst) ∧
            (∀ mList vC₁',
               khElimChunkLoop.buildGOpMs.ugLoop.m01Loop gLanes
                 (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) kRem mMask mAcc vC₁ =
                   some (mList, vC₁') →
               ValidEValC mVec vC₁') := by
        intro ms mt gLanes hms hmt hgl kRem
        induction kRem with
        | zero =>
            intro _ mAcc vC₁ _ hvC₁ _
            unfold khElimChunkLoop.buildGOpMs.ugLoop.m01Loop
            exact ⟨rfl, fun _ _ h => by rcases Option.some.inj h with ⟨_, rfl⟩; exact hvC₁⟩
        | succ kRem ih =>
            intro mMask mAcc vC₁ vC₂ hvC₁ hvC₂
            unfold khElimChunkLoop.buildGOpMs.ugLoop.m01Loop
            cases Nat.beq mMask 0
            · dsimp only
              simp only [h_pingNat_id]
              let m01 := khCtzBin 6 mMask 0
              have hm01 : m01 < 64 := by have := h_ctz_lt 6 mMask 0; dsimp only [m01]; omega
              have sim1 := h_gl_sim ms mt m01 hms hmt hm01 gLanes hgl khZeroLc64 0 vC₁ vC₂ hvC₁ hvC₂
              have sim2 := h_gl_sim ms mt m01 hms hmt hm01 gLanes hgl khZeroLc64 0 vC₂ vC₁ hvC₂ hvC₁
              cases hg1 : khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                  (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) m01 gLanes khZeroLc64 0 vC₁ <;>
                cases hg2 : khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
                  (mkTriK ms midPiv mt) (expETopo mVec ms midPiv mt) m01 gLanes khZeroLc64 0 vC₂
              · exact ⟨rfl, fun _ _ h => by cases h⟩
              · rw [hg1, hg2] at sim1; cases sim1.1
              · rw [hg1, hg2] at sim1; cases sim1.1
              · rename_i q1 q2
                rcases q1 with ⟨accG, devG, vC₁'⟩
                rcases q2 with ⟨accG', devG', vC₂'⟩
                have hvC₁' := sim1.2 accG devG vC₁' hg1
                have hvC₂' := sim2.2 accG' devG' vC₂' hg2
                rw [hg1, hg2] at sim1
                rcases Option.some.inj sim1.1 with ⟨rfl, rfl⟩
                dsimp only
                exact ih _ _ vC₁' vC₂' hvC₁' hvC₂'
            · exact ⟨rfl, fun _ _ h => by rcases Option.some.inj h with ⟨_, rfl⟩; exact hvC₁⟩
      have h_ug_sim : ∀ (msId m01MaskInit : ℕ),
          msId < 256 →
          ∀ (ugs : List (ℕ × List (ℕ × ℤ) × List ℕ)),
            (∀ u ∈ ugs, u.1 < 256 ∧ ∀ p ∈ u.2.1, p.1 < 64) →
            ∀ (gAcc : List (List (ℕ × ℕ × ℕ) × List ℕ))
              (tC₁ tC₂ : KhFastTopoCache) (vC₁ vC₂ : KhFastValCache),
              ValidETopoC mVec tC₁ → ValidEValC mVec vC₁ →
              ValidETopoC mVec tC₂ → ValidEValC mVec vC₂ →
              ((khElimChunkLoop.buildGOpMs.ugLoop mVec midPiv (khVec256Get mVec midPiv)
                  msId (khVec256Get mVec msId) m01MaskInit ugs gAcc tC₁ vC₁).map Prod.fst =
               (khElimChunkLoop.buildGOpMs.ugLoop mVec midPiv (khVec256Get mVec midPiv)
                  msId (khVec256Get mVec msId) m01MaskInit ugs gAcc tC₂ vC₂).map Prod.fst) ∧
              (∀ gList tC₁' vC₁',
                 khElimChunkLoop.buildGOpMs.ugLoop mVec midPiv (khVec256Get mVec midPiv)
                   msId (khVec256Get mVec msId) m01MaskInit ugs gAcc tC₁ vC₁ =
                     some (gList, tC₁', vC₁') →
                 ValidETopoC mVec tC₁' ∧ ValidEValC mVec vC₁') := by
        intro msId m01MaskInit hms ugs
        have h_ug_one : ∀ (mtId : ℕ) (gLanes : List (ℕ × ℤ)) (tList : List ℕ)
            (ugRest : List (ℕ × List (ℕ × ℤ) × List ℕ))
            (gAcc : List (List (ℕ × ℕ × ℕ) × List ℕ))
            (tC : KhFastTopoCache) (vC : KhFastValCache),
            mtId < 256 → ValidETopoC mVec tC →
            ∃ tC', ValidETopoC mVec tC' ∧
              (khElimChunkLoop.buildGOpMs.ugLoop.m01Loop gLanes
                 (mkTriK msId midPiv mtId) (expETopo mVec msId midPiv mtId) 64 m01MaskInit [] vC = none →
               khElimChunkLoop.buildGOpMs.ugLoop mVec midPiv (khVec256Get mVec midPiv)
                 msId (khVec256Get mVec msId) m01MaskInit ((mtId, gLanes, tList) :: ugRest) gAcc tC vC = none) ∧
              (∀ m01List vC',
                 khElimChunkLoop.buildGOpMs.ugLoop.m01Loop gLanes
                   (mkTriK msId midPiv mtId) (expETopo mVec msId midPiv mtId) 64 m01MaskInit [] vC =
                     some (m01List, vC') →
                 ∀ gAcc', gAcc' = (if m01List.isEmpty then gAcc else (m01List, tList) :: gAcc) →
                 khElimChunkLoop.buildGOpMs.ugLoop mVec midPiv (khVec256Get mVec midPiv)
                   msId (khVec256Get mVec msId) m01MaskInit ((mtId, gLanes, tList) :: ugRest) gAcc tC vC =
                 khElimChunkLoop.buildGOpMs.ugLoop mVec midPiv (khVec256Get mVec midPiv)
                   msId (khVec256Get mVec msId) m01MaskInit ugRest gAcc' tC' vC') := by
          intro mtId gLanes tList ugRest gAcc tC vC hmt htC
          cases hhit : khTrieGetFast tC (mkTriK msId midPiv mtId) with
          | some tp =>
              have htp := htC msId hms midPiv hmp mtId hmt tp hhit
              subst htp
              refine ⟨tC, htC, ?_, ?_⟩
              · intro hm
                unfold khElimChunkLoop.buildGOpMs.ugLoop; dsimp only
                dsimp only [mkTriK] at hhit hm; rw [hhit]; dsimp only; rw [hm]
              · intro m01List vC' hm gAcc' hgAcc
                conv_lhs => unfold khElimChunkLoop.buildGOpMs.ugLoop
                dsimp only
                dsimp only [mkTriK] at hhit hm; rw [hhit]; dsimp only; rw [hm]; dsimp only
                cases hemp : m01List.isEmpty <;>
                  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hgAcc <;>
                  dsimp only <;> subst hgAcc <;> rfl
          | none =>
              refine ⟨khStrictSet (khReifyOpt (khReifyHead some)) tC (mkTriK msId midPiv mtId)
                        (some (expETopo mVec msId midPiv mtId)), ?_, ?_, ?_⟩
              · intro ms' hms' mp' hmp' mt' hmt' tp' hget'
                rw [h_strictSet_get (h_rOpt_id (h_rHead_id (fun _ => rfl)))] at hget'
                split_ifs at hget' with hk
                · obtain ⟨rfl, rfl, rfl⟩ := h_triK_inj hms' hmp' hmt' hms hmp hmt hk
                  injection hget' with htp'; exact htp'.symm
                · exact htC ms' hms' mp' hmp' mt' hmt' tp' hget'
              · intro hm
                conv_lhs => unfold khElimChunkLoop.buildGOpMs.ugLoop
                dsimp only
                dsimp only [mkTriK, expETopo] at hhit hm
                rw [hhit]; dsimp only; rw [h_strictSet_force]; dsimp only; rw [hm]
              · intro m01List vC' hm gAcc' hgAcc
                conv_lhs => unfold khElimChunkLoop.buildGOpMs.ugLoop
                dsimp only
                dsimp only [mkTriK, expETopo] at hhit hm
                rw [hhit]; dsimp only; rw [h_strictSet_force]; dsimp only; rw [hm]; dsimp only
                cases hemp : m01List.isEmpty <;>
                  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hgAcc <;>
                  dsimp only <;> subst hgAcc <;> rfl
        induction ugs with
        | nil =>
            intro _ gAcc tC₁ _ vC₁ _ htC₁ hvC₁ _ _
            unfold khElimChunkLoop.buildGOpMs.ugLoop
            exact ⟨rfl, fun _ _ _ h => by rcases Option.some.inj h with ⟨_, rfl, rfl⟩; exact ⟨htC₁, hvC₁⟩⟩
        | cons u ugRest ih =>
            rcases u with ⟨mtId, gLanes, tList⟩
            intro hugs gAcc tC₁ tC₂ vC₁ vC₂ htC₁ hvC₁ htC₂ hvC₂
            have ⟨hmt, hgl⟩ := hugs (mtId, gLanes, tList) List.mem_cons_self
            have hugs' : ∀ x ∈ ugRest, x.1 < 256 ∧ ∀ p ∈ x.2.1, p.1 < 64 :=
              fun x hx => hugs x (List.mem_cons_of_mem _ hx)
            obtain ⟨tC₁', htC₁', h1_n, h1_s⟩ := h_ug_one mtId gLanes tList ugRest gAcc tC₁ vC₁ hmt htC₁
            obtain ⟨tC₂', htC₂', h2_n, h2_s⟩ := h_ug_one mtId gLanes tList ugRest gAcc tC₂ vC₂ hmt htC₂
            have sim1 := h_m01_sim msId mtId gLanes hms hmt hgl 64 m01MaskInit [] vC₁ vC₂ hvC₁ hvC₂
            have sim2 := h_m01_sim msId mtId gLanes hms hmt hgl 64 m01MaskInit [] vC₂ vC₁ hvC₂ hvC₁
            cases hm1 : khElimChunkLoop.buildGOpMs.ugLoop.m01Loop gLanes
                (mkTriK msId midPiv mtId) (expETopo mVec msId midPiv mtId) 64 m01MaskInit [] vC₁ <;>
              cases hm2 : khElimChunkLoop.buildGOpMs.ugLoop.m01Loop gLanes
                (mkTriK msId midPiv mtId) (expETopo mVec msId midPiv mtId) 64 m01MaskInit [] vC₂
            · rw [h1_n hm1, h2_n hm2]
              exact ⟨rfl, fun _ _ _ h => by cases h⟩
            · rw [hm1, hm2] at sim1; cases sim1.1
            · rw [hm1, hm2] at sim1; cases sim1.1
            · rename_i q1 q2
              rcases q1 with ⟨m01List, vC₁'⟩
              rcases q2 with ⟨m01List', vC₂'⟩
              have hvC₁' := sim1.2 m01List vC₁' hm1
              have hvC₂' := sim2.2 m01List' vC₂' hm2
              rw [hm1, hm2] at sim1
              injection sim1.1 with hm_eq; subst hm_eq
              let gAcc' := if m01List.isEmpty then gAcc else (m01List, tList) :: gAcc
              rw [h1_s m01List vC₁' hm1 gAcc' rfl, h2_s m01List vC₂' hm2 gAcc' rfl]
              exact ih hugs' gAcc' tC₁' tC₂' vC₁' vC₂' htC₁' hvC₁' htC₂' hvC₂'
      intro mRem
      induction mRem with
      | zero =>
          intro _ gOpV tC₁ _ vC₁ _ htC₁ hvC₁ _ _
          unfold khElimChunkLoop.buildGOpMs
          exact ⟨rfl, fun _ _ _ h => by rcases Option.some.inj h with ⟨_, rfl, rfl⟩; exact ⟨htC₁, hvC₁⟩⟩
      | succ mRem ih =>
          intro msMask gOpV tC₁ tC₂ vC₁ vC₂ htC₁ hvC₁ htC₂ hvC₂
          unfold khElimChunkLoop.buildGOpMs
          cases Nat.beq msMask 0
          · dsimp only
            simp only [h_pingNat_id]
            let msId := khCtzBin 8 msMask 0
            have hms : msId < 256 := by have := h_ctz_lt 8 msMask 0; dsimp only [msId]; omega
            have sim1 := h_ug_sim msId (khVec256Get activeM01ByMs msId) hms ugList hug [] tC₁ tC₂ vC₁ vC₂ htC₁ hvC₁ htC₂ hvC₂
            have sim2 := h_ug_sim msId (khVec256Get activeM01ByMs msId) hms ugList hug [] tC₂ tC₁ vC₂ vC₁ htC₂ hvC₂ htC₁ hvC₁
            cases hu1 : khElimChunkLoop.buildGOpMs.ugLoop mVec midPiv (khVec256Get mVec midPiv)
                msId (khVec256Get mVec msId) (khVec256Get activeM01ByMs msId) ugList [] tC₁ vC₁ <;>
              cases hu2 : khElimChunkLoop.buildGOpMs.ugLoop mVec midPiv (khVec256Get mVec midPiv)
                msId (khVec256Get mVec msId) (khVec256Get activeM01ByMs msId) ugList [] tC₂ vC₂
            · exact ⟨rfl, fun _ _ _ h => by cases h⟩
            · rw [hu1, hu2] at sim1; cases sim1.1
            · rw [hu1, hu2] at sim1; cases sim1.1
            · rename_i q1 q2
              rcases q1 with ⟨msGOps, tC₁', vC₁'⟩
              rcases q2 with ⟨msGOps', tC₂', vC₂'⟩
              have ⟨htC₁', hvC₁'⟩ := sim1.2 msGOps tC₁' vC₁' hu1
              have ⟨htC₂', hvC₂'⟩ := sim2.2 msGOps' tC₂' vC₂' hu2
              rw [hu1, hu2] at sim1
              injection sim1.1 with hg_eq; subst hg_eq
              dsimp only
              simp only [h_v256_set_eq (h_rHead_id (fun _ => rfl))]
              exact ih _ _ tC₁' tC₂' vC₁' vC₂' htC₁' hvC₁' htC₂' hvC₂'
          · exact ⟨rfl, fun _ _ _ h => by rcases Option.some.inj h with ⟨_, rfl, rfl⟩; exact ⟨htC₁, hvC₁⟩⟩

    have h_ugList_bounds : ∀ (idH1Vec : KhVec4096 (ℕ × ℤ)),
        (∀ i, (khVec4096Get idH1Vec i).1 < 256) →
        ∀ (gammas : List (ℕ × ℕ))
          (f_ins : List (ℕ × ℕ × List ℕ) → ℕ × ℕ → List (ℕ × ℕ × List ℕ))
          (f_map : ℕ × ℕ × List ℕ → ℕ × List (ℕ × ℤ) × List ℕ),
          (∀ acc t gPk, f_ins acc (t, gPk) = khInsertGammaGroup (khVec4096Get idH1Vec t).1 gPk t acc) →
          (∀ midT gPk ts, f_map (midT, gPk, ts) = (midT, khExtractLanes gPk, ts)) →
          let rfUg := khReifyList (khReifyPair khReifyNat (khReifyPair khPingBigNat khForceListNatSpine))
          ∀ u ∈ (khFoldlOpt rfUg f_ins [] gammas).map f_map, u.1 < 256 ∧ ∀ p ∈ u.2.1, p.1 < 64 := by
      intro idH1Vec hidH1 gammas f_ins f_map hins hmap
      dsimp only
      rw [h_foldlOpt_eq (h_rList_id (h_rPair_id h_rNat_id (h_rPair_id h_pingNat_id h_forceSpine_id)))]
      have h_fold : ∀ (gs : List (ℕ × ℕ)) (acc : List (ℕ × ℕ × List ℕ)),
          (∀ g ∈ acc, g.1 < 256) →
          ∀ g ∈ gs.foldl f_ins acc, g.1 < 256 := by
        intro gs
        induction gs with
        | nil => intro acc hacc; exact hacc
        | cons p rest ih =>
            rcases p with ⟨t, gPk⟩
            intro acc hacc
            dsimp only [List.foldl]
            rw [hins]
            exact ih _ (h_ins_gamma _ gPk t acc (hidH1 t) hacc)
      have hraw := h_fold gammas [] (fun _ h => nomatch h)
      intro u hu
      obtain ⟨⟨midT, gPk, ts⟩, hmem, hu_eq⟩ := List.mem_map.mp hu
      rw [hmap] at hu_eq; subst hu_eq
      exact ⟨hraw _ hmem, fun p hp => h_lanes_lt gPk p hp⟩

    have h_ug_from_bg : ∀ {mVec : KhVec256 KhMatching} {midPiv mRem msMask : ℕ}
        {mPiv : KhMatching} {activeM01ByMs : KhVec256 ℕ}
        {gOpV : KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ))}
        {tC : KhFastTopoCache} {vC : KhFastValCache}
        {out : Option (KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)) × KhFastTopoCache × KhFastValCache)}
        {idH1Vec : KhVec4096 (ℕ × ℤ)} {gammas : List (ℕ × ℕ)}
        {f_ins : List (ℕ × ℕ × List ℕ) → ℕ × ℕ → List (ℕ × ℕ × List ℕ)}
        {f_map : ℕ × ℕ × List ℕ → ℕ × List (ℕ × ℤ) × List ℕ},
        (∀ i, (khVec4096Get idH1Vec i).1 < 256) →
        khElimChunkLoop.buildGOpMs mVec midPiv mPiv
          ((khFoldlOpt (khReifyList (khReifyPair khReifyNat (khReifyPair khPingBigNat khForceListNatSpine))) f_ins [] gammas).map f_map)
          activeM01ByMs mRem msMask gOpV tC vC = out →
        (∀ acc t gPk, f_ins acc (t, gPk) = khInsertGammaGroup (khVec4096Get idH1Vec t).1 gPk t acc) →
        (∀ midT gPk ts, f_map (midT, gPk, ts) = (midT, khExtractLanes gPk, ts)) →
        ∀ u ∈ (khFoldlOpt (khReifyList (khReifyPair khReifyNat (khReifyPair khPingBigNat khForceListNatSpine))) f_ins [] gammas).map f_map,
          u.1 < 256 ∧ ∀ p ∈ u.2.1, p.1 < 64 :=
      fun hidH1 _ hins hmap => h_ugList_bounds _ hidH1 _ _ _ hins hmap

    have h_chunk_cache : ∀ (nS : ℕ) (sTrieOrder : List ℕ)
        (mVec : KhVec256 KhMatching) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ)),
        (∀ i, (khVec4096Get idHVec i).1 < 256) →
        (∀ i, (khVec4096Get idH1Vec i).1 < 256) →
        ∀ (fuel : ℕ) (candS : List ℕ) (pivCnt aliveSMask aliveTMask rowNeMask hasPivMask : ℕ)
          (rowDeg colDeg : KhVec4096 ℕ) (pivRow : KhVec4096 (KhNatTrie ℤ))
          (outPk : KhVec4096 (KhNatTrie ℕ)) (colMask : KhVec4096 ℕ)
          (tC₁ tC₂ : KhFastTopoCache) (vC₁ vC₂ : KhFastValCache),
          ValidETopoC mVec tC₁ → ValidEValC mVec vC₁ →
          ValidETopoC mVec tC₂ → ValidEValC mVec vC₂ →
          khElimChunkLoop nS sTrieOrder mVec idHVec idH1Vec fuel candS pivCnt aliveSMask aliveTMask
            rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask tC₁ vC₁ =
          khElimChunkLoop nS sTrieOrder mVec idHVec idH1Vec fuel candS pivCnt aliveSMask aliveTMask
            rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask tC₂ vC₂ := by
      intro nS sTrieOrder mVec idHVec idH1Vec hidH hidH1 fuel
      induction fuel with
      | zero => intros; rfl
      | succ fuel ih =>
          intro candS pivCnt aliveSMask aliveTMask rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask tC₁ tC₂ vC₁ vC₂ ht1 hv1 ht2 hv2
          unfold khElimChunkLoop
          dsimp only
          cases khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow _ none [] with
          | mk pickOpt nextCands =>
              cases pickOpt with
              | none =>
                  cases candS.isEmpty
                  · exact ih [] pivCnt aliveSMask aliveTMask rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask tC₁ tC₂ vC₁ vC₂ ht1 hv1 ht2 hv2
                  · rfl
              | some q =>
                  rcases q with ⟨_, s0, t0, pf4⟩
                  dsimp only
                  cases Nat.beq pf4.natAbs 0
                  · simp only [h_rNat_id, h_pingNat_id, h_v4096_set_eq h_rTrie_id,
                               h_v4096_set_eq h_rNat_id, h_v4096_set_eq h_pingNat_id]
                    cases khElimChunkLoop.clearGammas s0 _ _ _ with
                    | none => rfl
                    | some cg =>
                        rcases cg with ⟨colMask1, colDeg1⟩
                        dsimp only
                        cases khElimChunkLoop.clearDeltas t0 _ _ _ _ _ _ with
                        | none => rfl
                        | some cd =>
                            rcases cd with ⟨outPk2, pivRow2, rowDeg2, rowNe2, hasPiv2⟩
                            dsimp only
                            cases ((khTrieToList (khExtractColMaskTrie nS (khVec4096Get colMask t0) outPk t0 .empty)).filter (fun p => !Nat.beq p.1 s0)).isEmpty ||
                                  ((khTrieToList (khVec4096Get outPk s0)).filter (fun p => !Nat.beq p.1 t0)).isEmpty
                            · dsimp only
                              cases khElimChunkLoop.extractDeltas idHVec _ 0 (khVec256Const 0) [] with
                              | none => rfl
                              | some ed =>
                                  rcases ed with ⟨activeMsMask, activeM01ByMs, dExtracted⟩
                                  dsimp only
                                  cases hb1 : khElimChunkLoop.buildGOpMs mVec (khVec4096Get idHVec s0).1 _ _ activeM01ByMs 256 activeMsMask (khVec256Const []) tC₁ vC₁ <;>
                                    cases hb2 : khElimChunkLoop.buildGOpMs mVec (khVec4096Get idHVec s0).1 _ _ activeM01ByMs 256 activeMsMask (khVec256Const []) tC₂ vC₂
                                  · rfl
                                  · have hug := h_ug_from_bg hidH1 hb1 (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                                    have sim1 := h_buildGOpMs_sim mVec (khVec4096Get idHVec s0).1 (hidH s0) _ hug
                                      activeM01ByMs 256 activeMsMask (khVec256Const []) tC₁ tC₂ vC₁ vC₂ ht1 hv1 ht2 hv2
                                    rw [hb1, hb2] at sim1; cases sim1.1
                                  · have hug := h_ug_from_bg hidH1 hb1 (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                                    have sim1 := h_buildGOpMs_sim mVec (khVec4096Get idHVec s0).1 (hidH s0) _ hug
                                      activeM01ByMs 256 activeMsMask (khVec256Const []) tC₁ tC₂ vC₁ vC₂ ht1 hv1 ht2 hv2
                                    rw [hb1, hb2] at sim1; cases sim1.1
                                  · rename_i qb1 qb2
                                    rcases qb1 with ⟨gOpVec, tC₁', vC₁'⟩
                                    rcases qb2 with ⟨gOpVec', tC₂', vC₂'⟩
                                    have hug := h_ug_from_bg hidH1 hb1 (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                                    have sim1 := h_buildGOpMs_sim mVec (khVec4096Get idHVec s0).1 (hidH s0) _ hug
                                      activeM01ByMs 256 activeMsMask (khVec256Const []) tC₁ tC₂ vC₁ vC₂ ht1 hv1 ht2 hv2
                                    have sim2 := h_buildGOpMs_sim mVec (khVec4096Get idHVec s0).1 (hidH s0) _ hug
                                      activeM01ByMs 256 activeMsMask (khVec256Const []) tC₂ tC₁ vC₂ vC₁ ht2 hv2 ht1 hv1
                                    have ⟨ht1', hv1'⟩ := sim1.2 gOpVec tC₁' vC₁' hb1
                                    have ⟨ht2', hv2'⟩ := sim2.2 gOpVec' tC₂' vC₂' hb2
                                    rw [hb1, hb2] at sim1
                                    injection sim1.1 with hgop; subst hgop
                                    dsimp only
                                    cases khElimChunkLoop.deltaStep idHVec idH1Vec pf4.natAbs (khIntNonneg pf4) gOpVec dExtracted outPk2 colMask1 rowDeg2 colDeg1 pivRow2 rowNe2 hasPiv2 nextCands with
                                    | none => rfl
                                    | some qd =>
                                        rcases qd with ⟨outPk3, colMask3, rowDeg3, colDeg3, pivRow3, rowNe3, hasPiv3, touchedS⟩
                                        exact ih touchedS _ _ _ rowNe3 hasPiv3 rowDeg3 colDeg3 pivRow3 outPk3 colMask3 tC₁' tC₂' vC₁' vC₂' ht1' hv1' ht2' hv2'
                            · exact ih _ _ _ _ rowNe2 hasPiv2 rowDeg2 colDeg1 pivRow2 outPk2 colMask1 tC₁ tC₂ vC₁ vC₂ ht1 hv1 ht2 hv2
                  · rfl

    have h_fuel_add : ∀ (oH oH1 : List (KhMatching × ℤ)) (cnt : ℕ)
        (mVec : KhVec256 KhMatching) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
        (sTrieOrder : List ℕ) (f₁ f₂ : ℕ) (st : KhElimLoopState),
        khInternElimPair oH oH1 = some (cnt, mVec, idHVec, idH1Vec) →
        khRunElimFuelChunk oH.length sTrieOrder mVec idHVec idH1Vec (f₁ + f₂) st =
          (khRunElimFuelChunk oH.length sTrieOrder mVec idHVec idH1Vec f₁ st).bind
            (khRunElimFuelChunk oH.length sTrieOrder mVec idHVec idH1Vec f₂) := by
      intro oH oH1 cnt mVec idHVec idH1Vec sTrieOrder f₁ f₂ st hintern
      obtain ⟨hidH, hidH1⟩ := h_intern_lt oH oH1 cnt mVec idHVec idH1Vec hintern
      induction f₁ generalizing st with
      | zero =>
          rw [Nat.zero_add]
          unfold khRunElimFuelChunk
          have h0 : khElimChunkLoop oH.length sTrieOrder mVec idHVec idH1Vec 0
              st.candS st.pivCnt st.aliveSMask st.aliveTMask st.rowNeMask st.hasPivMask
              st.rowDeg st.colDeg st.pivRow st.outPk st.colMask .empty .empty = some st := by
            cases st; rfl
          rw [h0]; rfl
      | succ f₁ ih =>
          rw [Nat.succ_add]
          change khElimChunkLoop oH.length sTrieOrder mVec idHVec idH1Vec ((f₁ + f₂) + 1)
              st.candS st.pivCnt st.aliveSMask st.aliveTMask st.rowNeMask st.hasPivMask
              st.rowDeg st.colDeg st.pivRow st.outPk st.colMask .empty .empty =
            (khElimChunkLoop oH.length sTrieOrder mVec idHVec idH1Vec (f₁ + 1)
              st.candS st.pivCnt st.aliveSMask st.aliveTMask st.rowNeMask st.hasPivMask
              st.rowDeg st.colDeg st.pivRow st.outPk st.colMask .empty .empty).bind
              (khRunElimFuelChunk oH.length sTrieOrder mVec idHVec idH1Vec f₂)
          simp only [khElimChunkLoop]
          cases hpick : khPickFromFastV3 (Nat.land st.aliveSMask st.hasPivMask) st.rowDeg st.colDeg st.pivRow _ none [] with
          | mk pickOpt nextCands =>
              cases pickOpt with
              | none =>
                  dsimp only
                  cases hemp : st.candS.isEmpty
                  · dsimp only
                    exact ih { st with candS := [] }
                  · dsimp only
                    have hst_id : KhElimLoopState.mk st.candS st.pivCnt st.aliveSMask
                        st.aliveTMask st.rowNeMask st.hasPivMask st.rowDeg st.colDeg
                        st.pivRow st.outPk st.colMask = st := by
                      cases st; rfl
                    rw [hst_id]
                    dsimp only [Option.bind]
                    cases f₂ with
                    | zero =>
                        unfold khRunElimFuelChunk khElimChunkLoop
                        exact congrArg some hst_id.symm
                    | succ f₂' =>
                        unfold khRunElimFuelChunk khElimChunkLoop
                        dsimp only
                        rw [hpick]
                        dsimp only
                        rw [hemp]
              | some q =>
                  rcases q with ⟨_, s0, t0, pf4⟩
                  dsimp only
                  cases Nat.beq pf4.natAbs 0
                  · simp only [h_rNat_id, h_pingNat_id, h_v4096_set_eq h_rTrie_id,
                               h_v4096_set_eq h_rNat_id, h_v4096_set_eq h_pingNat_id]
                    cases khElimChunkLoop.clearGammas s0 _ _ _ with
                    | none => rfl
                    | some cg =>
                        rcases cg with ⟨colMask1, colDeg1⟩
                        dsimp only
                        cases khElimChunkLoop.clearDeltas t0 _ _ _ _ _ _ with
                        | none => rfl
                        | some cd =>
                            rcases cd with ⟨outPk2, pivRow2, rowDeg2, rowNe2, hasPiv2⟩
                            dsimp only
                            cases ((khTrieToList (khExtractColMaskTrie oH.length (khVec4096Get st.colMask t0) st.outPk t0 .empty)).filter (fun p => !Nat.beq p.1 s0)).isEmpty ||
                                  ((khTrieToList (khVec4096Get st.outPk s0)).filter (fun p => !Nat.beq p.1 t0)).isEmpty
                            · dsimp only
                              cases khElimChunkLoop.extractDeltas idHVec _ 0 (khVec256Const 0) [] with
                              | none => rfl
                              | some ed =>
                                  rcases ed with ⟨activeMsMask, activeM01ByMs, dExtracted⟩
                                  dsimp only
                                  cases hb : khElimChunkLoop.buildGOpMs mVec (khVec4096Get idHVec s0).1 _ _ activeM01ByMs 256 activeMsMask (khVec256Const []) .empty .empty with
                                  | none => rfl
                                  | some qb =>
                                      rcases qb with ⟨gOpVec, tC', vC'⟩
                                      have hug := h_ug_from_bg hidH1 hb (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                                      have sim := h_buildGOpMs_sim mVec (khVec4096Get idHVec s0).1 (hidH s0) _ hug
                                        activeM01ByMs 256 activeMsMask (khVec256Const []) .empty .empty .empty .empty
                                        (h_vet_emp mVec) (h_vev_emp mVec) (h_vet_emp mVec) (h_vev_emp mVec)
                                      have ⟨ht', hv'⟩ := sim.2 gOpVec tC' vC' hb
                                      dsimp only
                                      cases khElimChunkLoop.deltaStep idHVec idH1Vec pf4.natAbs (khIntNonneg pf4) gOpVec dExtracted outPk2 colMask1 rowDeg2 colDeg1 pivRow2 rowNe2 hasPiv2 nextCands with
                                      | none => rfl
                                      | some qd =>
                                          rcases qd with ⟨outPk3, colMask3, rowDeg3, colDeg3, pivRow3, rowNe3, hasPiv3, touchedS⟩
                                          dsimp only
                                          rw [h_chunk_cache oH.length sTrieOrder mVec idHVec idH1Vec hidH hidH1 (f₁ + f₂) touchedS _ _ _ rowNe3 hasPiv3 rowDeg3 colDeg3 pivRow3 outPk3 colMask3 tC' .empty vC' .empty ht' hv' (h_vet_emp mVec) (h_vev_emp mVec),
                                              h_chunk_cache oH.length sTrieOrder mVec idHVec idH1Vec hidH hidH1 f₁ touchedS _ _ _ rowNe3 hasPiv3 rowDeg3 colDeg3 pivRow3 outPk3 colMask3 tC' .empty vC' .empty ht' hv' (h_vet_emp mVec) (h_vev_emp mVec)]
                                          exact ih { candS := touchedS, pivCnt := Nat.add st.pivCnt 1,
                                                     aliveSMask := khBitClear st.aliveSMask s0,
                                                     aliveTMask := khBitClear st.aliveTMask t0,
                                                     rowNeMask := rowNe3, hasPivMask := hasPiv3,
                                                     rowDeg := rowDeg3, colDeg := colDeg3,
                                                     pivRow := pivRow3, outPk := outPk3, colMask := colMask3 }
                            · dsimp only
                              exact ih { candS := khFoldlOpt (khReifyHead khReifyNat) (fun tS p => p.1 :: tS) nextCands
                                                    ((khTrieToList (khExtractColMaskTrie oH.length (khVec4096Get st.colMask t0) st.outPk t0 .empty)).filter (fun p => !Nat.beq p.1 s0)),
                                         pivCnt := Nat.add st.pivCnt 1,
                                         aliveSMask := khBitClear st.aliveSMask s0,
                                         aliveTMask := khBitClear st.aliveTMask t0,
                                         rowNeMask := rowNe2, hasPivMask := hasPiv2,
                                         rowDeg := rowDeg2, colDeg := colDeg1,
                                         pivRow := pivRow2, outPk := outPk2, colMask := colMask1 }
                  · rfl

    
    have h_core5_eq : ∀ (oH oH1 : List (KhMatching × ℤ)) (dH : List ((ℕ × ℕ) × KhCobLinComb))
        (cnt : ℕ) (mVec : KhVec256 KhMatching) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
        (sTrieOrder : List ℕ) (st₀ st_fin : KhElimLoopState),
        oH.length ≤ 4096 → oH1.length ≤ 4096 →
        khInternElimPair oH oH1 = some (cnt, mVec, idHVec, idH1Vec) →
        khBuildSTrieOrder oH.length = some sTrieOrder →
        khLoadDHSlice oH.length oH1.length idHVec idH1Vec dH
          (khEmptyElimLoopState oH.length oH1.length) = some st₀ →
        khRunElimFuelChunk oH.length sTrieOrder mVec idHVec idH1Vec
          (2 * min oH.length oH1.length + 4) st₀ = some st_fin →
        khFastElimCore5 oH oH1 dH = some (khFinishElimCoreState oH oH1 sTrieOrder st_fin) := by
      have h_loadDH_eq : ∀ (nS nT : ℕ) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
          (edges : List ((ℕ × ℕ) × KhCobLinComb))
          (oV : KhVec4096 (KhNatTrie ℕ)) (cmV rdV cdV : KhVec4096 ℕ)
          (prV : KhVec4096 (KhNatTrie ℤ)) (rneM hpM : ℕ),
          khFastElimCore5.loadDH nS nT idHVec idH1Vec edges oV cmV rdV cdV prV rneM hpM =
            khLoadDHLoop nS nT idHVec idH1Vec edges oV cmV rdV cdV prV rneM hpM := by
        intro nS nT idHVec idH1Vec edges
        induction edges with
        | nil => intros; rfl
        | cons e rest ih =>
            rcases e with ⟨⟨s, t⟩, lc⟩
            intro oV cmV rdV cdV prV rneM hpM
            unfold khFastElimCore5.loadDH khLoadDHLoop
            cases Nat.ble (Nat.add s 1) nS && Nat.ble (Nat.add t 1) nT && !lc.isEmpty
            · rfl
            · dsimp only
              cases khPackLcQ4 lc with
              | none => rfl
              | some pk =>
                  dsimp only
                  cases (khTrieGetFast (khVec4096Get oV s) t).isSome <;>
                    cases (Nat.beq (khVec4096Get idHVec s).1 (khVec4096Get idH1Vec t).1 &&
                           khIntEq (khVec4096Get idHVec s).2 (khVec4096Get idH1Vec t).2) <;>
                    dsimp only
                  · simp only [h_v4096_set_eq h_rNat_id, h_v4096_set_eq h_pingNat_id,
                               h_strictSet_force, h_pingNat_id, h_v4096_set_eq h_rTrie_id]
                    exact ih _ _ _ _ _ _ _
                  · cases Nat.beq (Nat.land pk 65535) 32768 <;>
                      dsimp only <;>
                      simp only [h_strictSet_force] <;>
                      cases khTrieIsNil _ <;>
                      simp only [h_v4096_set_eq h_rNat_id, h_v4096_set_eq h_pingNat_id,
                                 h_v4096_set_eq h_rTrie_id, h_strictSet_force, h_pingNat_id] <;>
                      exact ih _ _ _ _ _ _ _
                  · simp only [h_strictSet_force, h_pingNat_id, h_v4096_set_eq h_rTrie_id]
                    exact ih _ _ _ _ _ _ _
                  · cases Nat.beq (Nat.land pk 65535) 32768 <;>
                      dsimp only <;>
                      simp only [h_strictSet_force] <;>
                      cases khTrieIsNil _ <;>
                      simp only [h_v4096_set_eq h_rTrie_id, h_strictSet_force, h_pingNat_id] <;>
                      exact ih _ _ _ _ _ _ _

      have h_cg_eq : ∀ s0 gs cmV cdV,
          khElimLoopFastV3.clearGammas s0 gs cmV cdV = khElimChunkLoop.clearGammas s0 gs cmV cdV := by
        intro s0 gs
        induction gs with
        | nil => intros; rfl
        | cons g rest ih =>
            rcases g with ⟨t, _⟩; intro cmV cdV
            unfold khElimLoopFastV3.clearGammas khElimChunkLoop.clearGammas
            dsimp only
            cases Nat.beq (Nat.land (Nat.shiftRight (khVec4096Get cmV t) s0) 1) 1
            · exact ih cmV cdV
            · simp only [h_v4096_set_eq h_pingNat_id, h_v4096_set_eq h_rNat_id]
              exact ih _ _
      have h_cd_eq : ∀ t0 ds oV prV rdV rneM hpM,
          khElimLoopFastV3.clearDeltas t0 ds oV prV rdV rneM hpM =
            khElimChunkLoop.clearDeltas t0 ds oV prV rdV rneM hpM := by
        intro t0 ds
        induction ds with
        | nil => intros; rfl
        | cons d rest ih =>
            rcases d with ⟨s, _⟩; intro oV prV rdV rneM hpM
            unfold khElimLoopFastV3.clearDeltas khElimChunkLoop.clearDeltas
            dsimp only
            cases (khTrieGetFast (khVec4096Get oV s) t0).isSome
            · exact ih oV prV rdV rneM hpM
            · simp only [h_strictSet_force]
              cases Nat.beq (Nat.sub (khVec4096Get rdV s) 1) 0 <;>
                cases khTrieIsNil (khStrictSet khReifyInt (khVec4096Get prV s) t0 none) <;>
                simp only [h_v4096_set_eq h_rTrie_id, h_v4096_set_eq h_rNat_id, h_pingNat_id] <;>
                exact ih _ _ _ _ _
      have h_ed_eq : ∀ idHVec ds msM m01V acc,
          khElimLoopFastV3.extractDeltas idHVec ds msM m01V acc =
            khElimChunkLoop.extractDeltas idHVec ds msM m01V acc := by
        intro idHVec ds
        induction ds with
        | nil => intros; rfl
        | cons d rest ih =>
            rcases d with ⟨s, dPk⟩; intro msM m01V acc
            unfold khElimLoopFastV3.extractDeltas khElimChunkLoop.extractDeltas
            dsimp only
            simp only [h_pingNat_id, h_v256_set_eq h_pingNat_id]
            exact ih _ _ _
      have h_gl_eq : ∀ triK topoOpt m01 gl accG devG vCg,
          khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop.gLaneLoop triK topoOpt m01 gl accG devG vCg =
            khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop triK topoOpt m01 gl accG devG vCg := by
        intro triK topoOpt m01 gl
        induction gl with
        | nil => intro accG devG vCg; unfold khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop.gLaneLoop khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop; simp [h_pingNat_id, h_rNat_id]
        | cons g rest ih =>
            rcases g with ⟨m12, v4_2⟩; intro accG devG vCg
            unfold khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop.gLaneLoop khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop
            dsimp only
            cases khTrieGet2Fast vCg triK (Nat.lor (Nat.shiftLeft m01 6) m12) with
            | some wt =>
                rcases wt with ⟨w1024, wtSum⟩; dsimp only
                cases Nat.ble (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) 16000
                · rfl
                · dsimp only; cases khIntNonneg v4_2 <;> simp only [h_pingNat_id, h_rNat_id] <;> exact ih _ _ _
            | none =>
                dsimp only
                cases khPackComposeItems (khEvalComposeTopo topoOpt m01 m12) 0 0 with
                | none => rfl
                | some wt =>
                    rcases wt with ⟨w1024, wtSum⟩
                    simp only [h_strictSet2_force]
                    cases Nat.ble (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) 16000
                    · rfl
                    · dsimp only; cases khIntNonneg v4_2 <;> simp only [h_pingNat_id, h_rNat_id] <;> exact ih _ _ _
      have h_m01_eq : ∀ gLanes triK topoOpt kRem mMask mAcc vCm,
          khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop gLanes triK topoOpt kRem mMask mAcc vCm =
            khElimChunkLoop.buildGOpMs.ugLoop.m01Loop gLanes triK topoOpt kRem mMask mAcc vCm := by
        have h_gl_fn : @khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop.gLaneLoop =
            @khElimChunkLoop.buildGOpMs.ugLoop.m01Loop.gLaneLoop := by
          funext a b c d e f g; exact h_gl_eq a b c d e f g
        have hf : @khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop._f =
            @khElimChunkLoop.buildGOpMs.ugLoop.m01Loop._f := by
          obtain ⟨z64, hz64⟩ : ∃ z, khZeroLc64 = z := ⟨khZeroLc64, rfl⟩
          funext a b c d e f g h
          delta khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop._f khElimChunkLoop.buildGOpMs.ugLoop.m01Loop._f
          with_reducible rw [hz64, h_gl_fn]
        intro a b c d e f g
        delta khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop khElimChunkLoop.buildGOpMs.ugLoop.m01Loop
        with_reducible rw [hf]
      have h_ug_eq : ∀ mVec midPiv mPiv msId mS m01MaskInit ugs gAcc tCu vCu,
          khElimLoopFastV3.buildGOpMs.ugLoop mVec midPiv mPiv msId mS m01MaskInit ugs gAcc tCu vCu =
            khElimChunkLoop.buildGOpMs.ugLoop mVec midPiv mPiv msId mS m01MaskInit ugs gAcc tCu vCu := by
        intro mVec midPiv mPiv msId mS m01MaskInit ugs
        induction ugs with
        | nil => intros; rfl
        | cons u rest ih =>
            rcases u with ⟨mtId, gLanes, tList⟩; intro gAcc tCu vCu
            unfold khElimLoopFastV3.buildGOpMs.ugLoop khElimChunkLoop.buildGOpMs.ugLoop
            dsimp only
            cases khTrieGetFast tCu (Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv 8) mtId)) <;>
              simp only [h_strictSet_force, h_m01_eq] <;>
              (cases khElimChunkLoop.buildGOpMs.ugLoop.m01Loop gLanes _ _ 64 m01MaskInit [] vCu with
               | none => rfl
               | some q => rcases q with ⟨m01List, vCu1⟩; dsimp only; cases m01List.isEmpty <;> exact ih _ _ _)
      have h_bg_eq : ∀ mVec midPiv mPiv ugList activeM01ByMs mRem msMask gOpV tC vC,
          khElimLoopFastV3.buildGOpMs mVec midPiv mPiv ugList activeM01ByMs mRem msMask gOpV tC vC =
            khElimChunkLoop.buildGOpMs mVec midPiv mPiv ugList activeM01ByMs mRem msMask gOpV tC vC := by
        intro mVec midPiv mPiv ugList activeM01ByMs mRem
        induction mRem with
        | zero => intros; rfl
        | succ mRem ih =>
            intro msMask gOpV tC vC
            unfold khElimLoopFastV3.buildGOpMs khElimChunkLoop.buildGOpMs
            cases Nat.beq msMask 0
            · dsimp only; simp only [h_pingNat_id, h_ug_eq]
              cases khElimChunkLoop.buildGOpMs.ugLoop mVec midPiv mPiv (khCtzBin 8 msMask 0) _ _ ugList [] tC vC with
              | none => rfl
              | some q =>
                  rcases q with ⟨msGOps, tC', vC'⟩; dsimp only
                  simp only [h_v256_set_eq (h_rHead_id (fun _ => rfl))]
                  exact ih _ _ _ _
            · rfl
      have h_ea_eq : ∀ dLanes mList a16 cDev,
          khElimLoopFastV3.deltaStep.gOpStep.evalAcc16 dLanes mList a16 cDev =
            khElimChunkLoop.deltaStep.gOpStep.evalAcc16 dLanes mList a16 cDev := by
        have hf : @khElimLoopFastV3.deltaStep.gOpStep.evalAcc16._f =
            @khElimChunkLoop.deltaStep.gOpStep.evalAcc16._f := by
          obtain ⟨z64, hz64⟩ : ∃ z, khZeroLc64 = z := ⟨khZeroLc64, rfl⟩
          funext a b c d e
          delta khElimLoopFastV3.deltaStep.gOpStep.evalAcc16._f khElimChunkLoop.deltaStep.gOpStep.evalAcc16._f
          with_reducible rw [hz64]
        intro a b c d
        delta khElimLoopFastV3.deltaStep.gOpStep.evalAcc16 khElimChunkLoop.deltaStep.gOpStep.evalAcc16
        with_reducible rw [hf]
      have h_tu_eq : ∀ idH1Vec s idS signedDeltaPk ts rTr pTr rD cmB cdB,
          khElimLoopFastV3.deltaStep.gOpStep.tUpdate idH1Vec s idS signedDeltaPk ts rTr pTr rD cmB cdB =
            khElimChunkLoop.deltaStep.gOpStep.tUpdate idH1Vec s idS signedDeltaPk ts rTr pTr rD cmB cdB := by
        have hf : @khElimLoopFastV3.deltaStep.gOpStep.tUpdate._f =
            @khElimChunkLoop.deltaStep.gOpStep.tUpdate._f := by
          obtain ⟨z64, hz64⟩ : ∃ z, khZeroLc64 = z := ⟨khZeroLc64, rfl⟩
          obtain ⟨chkFn, hchk⟩ : ∃ f, khCheckLanesIn128 = f := ⟨khCheckLanesIn128, rfl⟩
          funext a b c d e f g h i j k
          delta khElimLoopFastV3.deltaStep.gOpStep.tUpdate._f khElimChunkLoop.deltaStep.gOpStep.tUpdate._f
          with_reducible rw [hz64, hchk]
        intro a b c d e f g h i j
        delta khElimLoopFastV3.deltaStep.gOpStep.tUpdate khElimChunkLoop.deltaStep.gOpStep.tUpdate
        with_reducible rw [hf]
      have h_gs_eq : ∀ idH1Vec magPf pfPos s dLanes idS gs sRow sPiv sDeg cmA cdA,
          khElimLoopFastV3.deltaStep.gOpStep idH1Vec magPf pfPos s dLanes idS gs sRow sPiv sDeg cmA cdA =
            khElimChunkLoop.deltaStep.gOpStep idH1Vec magPf pfPos s dLanes idS gs sRow sPiv sDeg cmA cdA := by
        have h_ea_fn : @khElimLoopFastV3.deltaStep.gOpStep.evalAcc16 =
            @khElimChunkLoop.deltaStep.gOpStep.evalAcc16 := by
          funext a b c d; exact h_ea_eq a b c d
        have h_tu_fn : @khElimLoopFastV3.deltaStep.gOpStep.tUpdate =
            @khElimChunkLoop.deltaStep.gOpStep.tUpdate := by
          funext a b c d e f g h i j; exact h_tu_eq a b c d e f g h i j
        have hf : @khElimLoopFastV3.deltaStep.gOpStep._f =
            @khElimChunkLoop.deltaStep.gOpStep._f := by
          obtain ⟨z64, hz64⟩ : ∃ z, khZeroLc64 = z := ⟨khZeroLc64, rfl⟩
          funext a b c d e f g h i j k l m
          delta khElimLoopFastV3.deltaStep.gOpStep._f khElimChunkLoop.deltaStep.gOpStep._f
          with_reducible rw [hz64, h_ea_fn, h_tu_fn]
        intro a b c d e f g h i j k l
        delta khElimLoopFastV3.deltaStep.gOpStep khElimChunkLoop.deltaStep.gOpStep
        with_reducible rw [hf]
      have h_ds_eq : ∀ idHVec idH1Vec magPf pfPos gOpVec ds oV cmV rdV cdV prV rneM hpM tS,
          khElimLoopFastV3.deltaStep idHVec idH1Vec magPf pfPos gOpVec ds oV cmV rdV cdV prV rneM hpM tS =
            khElimChunkLoop.deltaStep idHVec idH1Vec magPf pfPos gOpVec ds oV cmV rdV cdV prV rneM hpM tS := by
        intro idHVec idH1Vec magPf pfPos gOpVec ds
        induction ds with
        | nil => intros; rfl
        | cons d rest ih =>
            rcases d with ⟨s, msId, dLanes⟩; intro oV cmV rdV cdV prV rneM hpM tS
            unfold khElimLoopFastV3.deltaStep khElimChunkLoop.deltaStep
            dsimp only
            rw [h_gs_eq]
            cases khElimChunkLoop.deltaStep.gOpStep idH1Vec magPf pfPos s dLanes (khVec4096Get idHVec s)
                (khVec256Get gOpVec msId) (khVec4096Get oV s) (khVec4096Get prV s) (khVec4096Get rdV s) cmV cdV with
            | none => rfl
            | some q =>
                rcases q with ⟨sRowF, sPivF, sDegF, cmV', cdV'⟩; dsimp only
                cases Nat.beq sDegF 0 <;> cases khTrieIsNil sPivF <;>
                  simp only [h_v4096_set_eq h_rTrie_id, h_v4096_set_eq h_rNat_id, h_pingNat_id, h_rNat_id] <;>
                  exact ih _ _ _ _ _ _ _ _

      have h_v3_eq_chunk : ∀ nS sTrieOrder mVec idHVec idH1Vec fuel candS pivCnt aliveSMask aliveTMask
          rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask tCache vCache,
          khElimLoopFastV3 nS sTrieOrder mVec idHVec idH1Vec fuel candS pivCnt aliveSMask aliveTMask
            rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask tCache vCache =
          (khElimChunkLoop nS sTrieOrder mVec idHVec idH1Vec fuel candS pivCnt aliveSMask aliveTMask
            rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask tCache vCache).map
              (fun st => (st.pivCnt, st.aliveSMask, st.aliveTMask, st.outPk)) := by
        have h_bg_eq_ext : ∀ mVec midPiv mPiv ug1 ug2 activeM01ByMs mRem msMask gOpV tC vC,
            ug1 = ug2 →
            khElimLoopFastV3.buildGOpMs mVec midPiv mPiv ug1 activeM01ByMs mRem msMask gOpV tC vC =
              khElimChunkLoop.buildGOpMs mVec midPiv mPiv ug2 activeM01ByMs mRem msMask gOpV tC vC := by
          intros; subst_vars; exact h_bg_eq _ _ _ _ _ _ _ _ _ _
        have hug_eq : ∀ (f1 f2 : ℕ × ℕ × List ℕ → ℕ × List (ℕ × ℤ) × List ℕ)
            (i1 i2 : List (ℕ × ℕ × List ℕ) → ℕ × ℕ → List (ℕ × ℕ × List ℕ))
            (rf : List (ℕ × ℕ × List ℕ) → Option (List (ℕ × ℕ × List ℕ))) (gs : List (ℕ × ℕ)),
            (∀ m p t, f1 (m, p, t) = f2 (m, p, t)) →
            (∀ a t p, i1 a (t, p) = i2 a (t, p)) →
            (khFoldlOpt rf i1 [] gs).map f1 = (khFoldlOpt rf i2 [] gs).map f2 := by
          intro f1 f2 i1 i2 rf gs hf hi
          have hf' : f1 = f2 := by funext ⟨m, p, t⟩; exact hf m p t
          have hi' : i1 = i2 := by funext a ⟨t, p⟩; exact hi a t p
          rw [hf', hi']
        intro nS sTrieOrder mVec idHVec idH1Vec fuel
        induction fuel with
        | zero => intros; rfl
        | succ fuel ih =>
            intro candS pivCnt aliveSMask aliveTMask rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask tCache vCache
            unfold khElimLoopFastV3 khElimChunkLoop
            cases candS.isEmpty <;> dsimp only
            · cases khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow candS none [] with
              | mk pickOpt nextCands =>
                  cases pickOpt with
                  | none => exact ih [] pivCnt aliveSMask aliveTMask rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask tCache vCache
                  | some q =>
                      rcases q with ⟨_, s0, t0, pf4⟩; dsimp only
                      cases Nat.beq pf4.natAbs 0
                      · dsimp only
                        simp only [h_rNat_id, h_pingNat_id, h_v4096_set_eq h_rTrie_id,
                                   h_v4096_set_eq h_rNat_id, h_v4096_set_eq h_pingNat_id, h_cg_eq]
                        cases khElimChunkLoop.clearGammas s0 _ _ _ with
                        | none => rfl
                        | some cg =>
                            rcases cg with ⟨colMask1, colDeg1⟩; dsimp only; rw [h_cd_eq]
                            cases khElimChunkLoop.clearDeltas t0 _ _ _ _ _ _ with
                            | none => rfl
                            | some cd =>
                                rcases cd with ⟨outPk2, pivRow2, rowDeg2, rowNe2, hasPiv2⟩; dsimp only
                                cases ((khTrieToList (khExtractColMaskTrie nS (khVec4096Get colMask t0) outPk t0 .empty)).filter (fun p => !Nat.beq p.1 s0)).isEmpty ||
                                      ((khTrieToList (khVec4096Get outPk s0)).filter (fun p => !Nat.beq p.1 t0)).isEmpty
                                · dsimp only; rw [h_ed_eq]
                                  cases khElimChunkLoop.extractDeltas idHVec _ 0 (khVec256Const 0) [] with
                                  | none => rfl
                                  | some ed =>
                                      rcases ed with ⟨activeMsMask, activeM01ByMs, dExtracted⟩; dsimp only
                                      rw [h_bg_eq_ext _ _ _ _ _ _ _ _ _ _ _ (hug_eq _ _ _ _ _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl))]
                                      cases khElimChunkLoop.buildGOpMs mVec (khVec4096Get idHVec s0).1 _ _ activeM01ByMs 256 activeMsMask (khVec256Const []) tCache vCache with
                                      | none => rfl
                                      | some qb =>
                                          rcases qb with ⟨gOpVec, tC', vC'⟩; dsimp only; rw [h_ds_eq]
                                          cases khElimChunkLoop.deltaStep idHVec idH1Vec pf4.natAbs (khIntNonneg pf4) gOpVec dExtracted outPk2 colMask1 rowDeg2 colDeg1 pivRow2 rowNe2 hasPiv2 nextCands with
                                          | none => rfl
                                          | some qd =>
                                              rcases qd with ⟨outPk3, colMask3, rowDeg3, colDeg3, pivRow3, rowNe3, hasPiv3, touchedS⟩
                                              exact ih touchedS _ _ _ rowNe3 hasPiv3 rowDeg3 colDeg3 pivRow3 outPk3 colMask3 tC' vC'
                                · exact ih _ _ _ _ rowNe2 hasPiv2 rowDeg2 colDeg1 pivRow2 outPk2 colMask1 tCache vCache
                      · rfl
            · cases khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow
                  (sTrieOrder.filter (fun s => Nat.beq (Nat.land (Nat.shiftRight rowNeMask s) 1) 1)) none [] with
              | mk pickOpt nextCands =>
                  cases pickOpt with
                  | none => rfl
                  | some q =>
                      rcases q with ⟨_, s0, t0, pf4⟩; dsimp only
                      cases Nat.beq pf4.natAbs 0
                      · dsimp only
                        simp only [h_rNat_id, h_pingNat_id, h_v4096_set_eq h_rTrie_id,
                                   h_v4096_set_eq h_rNat_id, h_v4096_set_eq h_pingNat_id, h_cg_eq]
                        cases khElimChunkLoop.clearGammas s0 _ _ _ with
                        | none => rfl
                        | some cg =>
                            rcases cg with ⟨colMask1, colDeg1⟩; dsimp only; rw [h_cd_eq]
                            cases khElimChunkLoop.clearDeltas t0 _ _ _ _ _ _ with
                            | none => rfl
                            | some cd =>
                                rcases cd with ⟨outPk2, pivRow2, rowDeg2, rowNe2, hasPiv2⟩; dsimp only
                                cases ((khTrieToList (khExtractColMaskTrie nS (khVec4096Get colMask t0) outPk t0 .empty)).filter (fun p => !Nat.beq p.1 s0)).isEmpty ||
                                      ((khTrieToList (khVec4096Get outPk s0)).filter (fun p => !Nat.beq p.1 t0)).isEmpty
                                · dsimp only; rw [h_ed_eq]
                                  cases khElimChunkLoop.extractDeltas idHVec _ 0 (khVec256Const 0) [] with
                                  | none => rfl
                                  | some ed =>
                                      rcases ed with ⟨activeMsMask, activeM01ByMs, dExtracted⟩; dsimp only
                                      rw [h_bg_eq_ext _ _ _ _ _ _ _ _ _ _ _ (hug_eq _ _ _ _ _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl))]
                                      cases khElimChunkLoop.buildGOpMs mVec (khVec4096Get idHVec s0).1 _ _ activeM01ByMs 256 activeMsMask (khVec256Const []) tCache vCache with
                                      | none => rfl
                                      | some qb =>
                                          rcases qb with ⟨gOpVec, tC', vC'⟩; dsimp only; rw [h_ds_eq]
                                          cases khElimChunkLoop.deltaStep idHVec idH1Vec pf4.natAbs (khIntNonneg pf4) gOpVec dExtracted outPk2 colMask1 rowDeg2 colDeg1 pivRow2 rowNe2 hasPiv2 nextCands with
                                          | none => rfl
                                          | some qd =>
                                              rcases qd with ⟨outPk3, colMask3, rowDeg3, colDeg3, pivRow3, rowNe3, hasPiv3, touchedS⟩
                                              exact ih touchedS _ _ _ rowNe3 hasPiv3 rowDeg3 colDeg3 pivRow3 outPk3 colMask3 tC' vC'
                                · exact ih _ _ _ _ rowNe2 hasPiv2 rowDeg2 colDeg1 pivRow2 outPk2 colMask1 tCache vCache
                      · rfl

      intro oH oH1 dH cnt mVec idHVec idH1Vec sTrieOrder st₀ st_fin hoH hoH1 hintern hstrie hload hrun
      unfold khFastElimCore5
      dsimp only
      have hble_ok : (Nat.ble oH.length 4096 && Nat.ble oH1.length 4096) = true := by
        rw [(h_ble_t _ _).mpr hoH, (h_ble_t _ _).mpr hoH1]; rfl
      rw [hble_ok]
      dsimp only
      rw [hintern]
      dsimp only
      unfold khBuildSTrieOrder at hstrie
      rw [hstrie, h_pingNat_id, h_pingNat_id, h_loadDH_eq]
      dsimp only
      unfold khLoadDHSlice khEmptyElimLoopState at hload
      simp only [h_pingNat_id, h_rList_id h_rNat_id, Option.getD] at hload
      cases hld : khLoadDHLoop oH.length oH1.length idHVec idH1Vec dH
          (khVec4096Const .empty) (khVec4096Const 0) (khVec4096Const 0) (khVec4096Const 0) (khVec4096Const .empty) 0 0 with
      | none => rw [hld] at hload; cases hload
      | some q0 =>
          rcases q0 with ⟨out0, cm0, rd0, cd0, pr0, rne0, hp0⟩
          rw [hld] at hload
          injection hload with hst0; subst hst0
          dsimp only
          rw [h_v3_eq_chunk]
          unfold khRunElimFuelChunk at hrun
          dsimp only at hrun
          have hfuel_eq : Nat.add (Nat.mul 2 (min oH.length oH1.length)) 4 = 2 * min oH.length oH1.length + 4 := rfl
          rw [hfuel_eq, hrun]
          dsimp only [Option.map]
          obtain ⟨unpackFn, hunp⟩ : ∃ f, khUnpackLcQ4 = f := ⟨khUnpackLcQ4, rfl⟩
          unfold khFinishElimCoreState
          with_reducible rw [hunp]

    exact ⟨h_elimEq, h_loadSlice_append, h_fuel_add, h_core5_eq⟩

  
  have h_s4 :
      (∀ (T_prev T_next : KhTangleComplex) (hdr : KhAttachHeader5)
         (c : Crossing) (win : Option (ℤ × ℤ)) (isFirst : Bool)
         (hs : List ℤ) (wf_init wf_out : KhWfState),
         khStepWfRange T_prev T_next hdr c win isFirst hs wf_init = some wf_out →
         KhWfChain T_prev T_next hdr c win isFirst hs wf_init wf_out) ∧
      (∀ (T_prev T_next : KhTangleComplex) (hdr : KhAttachHeader5)
         (c : Crossing) (win : Option (ℤ × ℤ)) (isFirst : Bool)
         (s₁ s₂ : List ℤ) (wf₀ wf₁ wf₂ : KhWfState),
         KhWfChain T_prev T_next hdr c win isFirst s₁ wf₀ wf₁ →
         KhWfChain T_prev T_next hdr c win (if s₁.isEmpty then isFirst else false) s₂ wf₁ wf₂ →
         KhWfChain T_prev T_next hdr c win isFirst (s₁ ++ s₂) wf₀ wf₂) ∧
      (∀ (T_prev T_next : KhTangleComplex) (hdr : KhAttachHeader5)
         (c : Crossing) (win : Option (ℤ × ℤ))
         (h₀ : ℤ) (m : ℕ) (o₀ : List (KhMatching × ℤ)) (wf_m : KhWfState),
         khBuildAttachHeader5 T_prev c win = some hdr →
         khCheckStepSetupBool T_next hdr h₀ m = true →
         khLookupSortedObjs hdr.sortedObjs h₀ = some o₀ →
         KhWfChain T_prev T_next hdr c win true
           ((List.range m).map (fun k => Int.add h₀ (Int.ofNat k)))
           { prevDiff := [], currObjs := o₀, aliveTMask := none } wf_m →
         khCheckWfTailBool T_prev T_next hdr c win (Int.add h₀ (Int.ofNat m)) wf_m = true →
         khComplexEqBool T_next (khFastStep5 T_prev (c, win)) = true) := by
    have h_wf_range : ∀ (T_prev T_next : KhTangleComplex) (hdr : KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ)) (isFirst : Bool)
        (hs : List ℤ) (wf_init wf_out : KhWfState),
        khStepWfRange T_prev T_next hdr c win isFirst hs wf_init = some wf_out →
        KhWfChain T_prev T_next hdr c win isFirst hs wf_init wf_out := by
      intro T_prev T_next hdr c win isFirst hs
      induction hs generalizing isFirst with
      | nil =>
          intro wf_init wf_out h
          unfold khStepWfRange at h
          exact Option.some.inj h
      | cons eh rest ih =>
          intro wf_init wf_out h
          unfold khStepWfRange at h
          cases hc : khLookupSortedObjs hdr.sortedObjs eh with
          | none => rw [hc] at h; cases h
          | some rawCurr =>
              cases hn : khLookupSortedObjs hdr.sortedObjs (Int.add eh 1) with
              | none => rw [hc, hn] at h; cases h
              | some rawNext =>
                  rw [hc, hn] at h; dsimp only at h
                  cases hs : khWfStepFromDH wf_init
                      (khEvalFilteredAttach T_prev hdr c win eh rawCurr.length wf_init.aliveTMask) rawNext with
                  | none => rw [hs] at h; cases h
                  | some q =>
                      rcases q with ⟨finPrev, finObjs, wf'⟩
                      rw [hs] at h; dsimp only at h
                      cases isFirst <;> dsimp only at h
                      · cases hok : (khDiffEqBool (khGetDiff T_next (Int.sub eh 1)) finPrev &&
                                     khObjsEqBool (khGetObjs T_next eh) finObjs)
                        · rw [hok] at h; cases h
                        · rw [hok] at h
                          have ⟨hprev, hobjs⟩ := (Bool.and_eq_true _ _).mp hok
                          exact ⟨rawCurr, rawNext, finPrev, finObjs, wf', hc, hn, ⟨_, rfl, hs⟩,
                                 (h_diffEq _ _).mp hprev, (h_objsEq _ _).mp hobjs, ih false wf' wf_out h⟩
                      · cases hok : (finPrev.isEmpty && khObjsEqBool (khGetObjs T_next eh) finObjs)
                        · rw [hok] at h; cases h
                        · rw [hok] at h
                          have ⟨hprev, hobjs⟩ := (Bool.and_eq_true _ _).mp hok
                          have hfp : finPrev = [] := by cases finPrev <;> cases hprev; rfl
                          exact ⟨rawCurr, rawNext, finPrev, finObjs, wf', hc, hn, ⟨_, rfl, hs⟩,
                                 hfp, (h_objsEq _ _).mp hobjs, ih false wf' wf_out h⟩

    have h_wf_append : ∀ (T_prev T_next : KhTangleComplex) (hdr : KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ)) (isFirst : Bool)
        (s₁ s₂ : List ℤ) (wf₀ wf₁ wf₂ : KhWfState),
        KhWfChain T_prev T_next hdr c win isFirst s₁ wf₀ wf₁ →
        KhWfChain T_prev T_next hdr c win (if s₁.isEmpty then isFirst else false) s₂ wf₁ wf₂ →
        KhWfChain T_prev T_next hdr c win isFirst (s₁ ++ s₂) wf₀ wf₂ := by
      intro T_prev T_next hdr c win isFirst s₁ s₂ wf₀ wf₁ wf₂ h1 h2
      induction s₁ generalizing isFirst wf₀ with
      | nil =>
          unfold KhWfChain at h1
          subst h1
          simpa using h2
      | cons eh rest ih =>
          rcases h1 with ⟨rawCurr, rawNext, finPrev, finObjs, wf_mid, hc, hn, hv, hp, ho, hrest⟩
          have h2' : KhWfChain T_prev T_next hdr c win (if rest.isEmpty then false else false) s₂ wf₁ wf₂ := by
            simpa using h2
          exact ⟨rawCurr, rawNext, finPrev, finObjs, wf_mid, hc, hn, hv, hp, ho, ih false wf_mid hrest h2'⟩

    
    let ValidDegList (ds : List KhTangleDeg) : Prop :=
      ds.Pairwise (fun d₁ d₂ => d₁.h < d₂.h) ∧
      ∀ d ∈ ds, ¬(d.objs = [] ∧ d.diff = [])

    have h_strictInc_pw : ∀ zs : List ℤ, khIsStrictIncInt zs = true → zs.Pairwise (· < ·) := by
      intro zs
      induction zs with
      | nil => intro _; exact List.Pairwise.nil
      | cons a tl ih =>
          cases tl with
          | nil => intro _; exact List.Pairwise.cons (fun _ hx => nomatch hx) List.Pairwise.nil
          | cons b rest =>
              intro h
              unfold khIsStrictIncInt at h
              have ⟨hle, htl⟩ := (Bool.and_eq_true _ _).mp h
              have hab : a < b := by
                have := (h_intLe_iff (Int.add a 1) b).mp hle
                change a + 1 ≤ b at this; omega
              have hpw := ih htl
              rw [List.pairwise_cons] at hpw ⊢
              refine ⟨?_, List.Pairwise.cons hpw.1 hpw.2⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hxr
              · exact hab
              · have := hpw.1 x hxr; omega

    have h_find_mem : ∀ (ds : List KhTangleDeg) (z : ℤ) (d : KhTangleDeg),
        ds.Pairwise (fun d₁ d₂ => d₁.h < d₂.h) →
        (ds.find? (fun x => khIntEq x.h z) = some d ↔ d ∈ ds ∧ d.h = z) := by
      intro ds z d
      induction ds with
      | nil => simp
      | cons x xs ih =>
          rw [List.pairwise_cons]
          rintro ⟨hrel, hpw⟩
          unfold List.find?
          cases heq : khIntEq x.h z
          · have hne : x.h ≠ z := by
              intro hc; rw [(h_intEq_iff x.h z).mpr hc] at heq; cases heq
            rw [ih hpw]
            constructor
            · rintro ⟨hm, hz⟩; exact ⟨List.mem_cons_of_mem _ hm, hz⟩
            · rintro ⟨hm, hz⟩
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact absurd hz hne
              · exact ⟨hm', hz⟩
          · have hxz : x.h = z := (h_intEq_iff x.h z).mp heq
            constructor
            · intro hs; injection hs with hd; subst hd; exact ⟨List.mem_cons_self, hxz⟩
            · rintro ⟨hm, hz⟩
              rcases List.mem_cons.mp hm with rfl | hm'
              · rfl
              · have := hrel d hm'; omega

    have h_find_none : ∀ (ds : List KhTangleDeg) (z : ℤ),
        ds.Pairwise (fun d₁ d₂ => d₁.h < d₂.h) →
        (ds.find? (fun x => khIntEq x.h z) = none ↔ ∀ d ∈ ds, d.h ≠ z) := by
      intro ds z hpw
      cases hf : ds.find? (fun x => khIntEq x.h z) with
      | none =>
          simp only [true_iff]
          intro d hd hz
          have := (h_find_mem ds z d hpw).mpr ⟨hd, hz⟩
          rw [hf] at this; cases this
      | some d =>
          obtain ⟨hd, hz⟩ := (h_find_mem ds z d hpw).mp hf
          constructor
          · intro h; cases h
          · intro h; exact absurd hz (h d hd)

    have h_pw_filter : ∀ (p : KhTangleDeg → Bool) (ds : List KhTangleDeg),
        ds.Pairwise (fun d₁ d₂ => d₁.h < d₂.h) →
        (ds.filter p).Pairwise (fun d₁ d₂ => d₁.h < d₂.h) := by
      intro p ds
      induction ds with
      | nil => intro _; exact List.Pairwise.nil
      | cons x xs ih =>
          rw [List.pairwise_cons]
          rintro ⟨hx, hpw⟩
          unfold List.filter
          cases p x
          · exact ih hpw
          · rw [List.pairwise_cons]
            exact ⟨fun y hy => hx y (List.mem_filter.mp hy).1, ih hpw⟩

    have h_ins_mem : ∀ (d : KhTangleDeg) (xs : List KhTangleDeg) (y : KhTangleDeg),
        y ∈ khInsertDeg d xs ↔ y = d ∨ y ∈ xs := by
      intro d xs y
      induction xs with
      | nil => simp [khInsertDeg]
      | cons x xs ih =>
          unfold khInsertDeg
          cases khIntLe d.h x.h <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
          constructor
          · intro h
            rcases h with rfl | h
            · exact Or.inr (Or.inl rfl)
            · rcases h with rfl | h
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h)
          · intro h
            rcases h with rfl | h
            · exact Or.inr (Or.inl rfl)
            · rcases h with rfl | h
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h)

    have h_ins_pw : ∀ (d : KhTangleDeg) (xs : List KhTangleDeg),
        xs.Pairwise (fun d₁ d₂ => d₁.h < d₂.h) →
        (∀ x ∈ xs, x.h ≠ d.h) →
        (khInsertDeg d xs).Pairwise (fun d₁ d₂ => d₁.h < d₂.h) := by
      intro d xs
      induction xs with
      | nil => intros; simp [khInsertDeg]
      | cons x xs ih =>
          rw [List.pairwise_cons]
          rintro ⟨hx_lt, hpw⟩ hne
          have hxd : x.h ≠ d.h := hne x List.mem_cons_self
          have hne_xs : ∀ y ∈ xs, y.h ≠ d.h := fun y hy => hne y (List.mem_cons_of_mem _ hy)
          unfold khInsertDeg
          cases hle : khIntLe d.h x.h
          · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
            have hgt : x.h < d.h := by
              have h1 : ¬(d.h ≤ x.h) := by rw [← h_intLe_iff]; simp [hle]
              omega
            refine ⟨?_, ih hpw hne_xs⟩
            intro y hy
            rcases (h_ins_mem d xs y).mp hy with rfl | hy'
            · exact hgt
            · exact hx_lt y hy'
          · simp only [↓reduceIte, List.pairwise_cons]
            have hlt : d.h < x.h := by
              have := (h_intLe_iff d.h x.h).mp hle; omega
            refine ⟨?_, hx_lt, hpw⟩
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hlt
            · have := hx_lt y hy'; omega

    have h_setDeg_spec : ∀ (fr : List ℕ) (degs : List KhTangleDeg) (h : ℤ)
        (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)),
        ValidDegList degs →
        let degs' := khSetDegFast degs h objs diff
        ValidDegList degs' ∧
        (∀ z : ℤ, khGetObjs { frontier := fr, degs := degs' } z =
          if z = h then objs else khGetObjs { frontier := fr, degs := degs } z) ∧
        (∀ z : ℤ, khGetDiff { frontier := fr, degs := degs' } z =
          if z = h then diff else khGetDiff { frontier := fr, degs := degs } z) := by
      intro fr degs h objs diff ⟨hpw, hne_emp⟩
      dsimp only
      let filtered := degs.filter (fun d => !khIntEq d.h h)
      have hfilt_pw : filtered.Pairwise (fun d₁ d₂ => d₁.h < d₂.h) := h_pw_filter _ degs hpw
      have hfilt_mem : ∀ y, y ∈ filtered ↔ y ∈ degs ∧ y.h ≠ h := by
        intro y
        simp only [filtered, List.mem_filter, Bool.not_eq_true']
        constructor
        · rintro ⟨hy, hneq⟩
          refine ⟨hy, fun he => ?_⟩
          rw [(h_intEq_iff y.h h).mpr he] at hneq; cases hneq
        · rintro ⟨hy, hne⟩
          refine ⟨hy, ?_⟩
          cases hq : khIntEq y.h h
          · rfl
          · exact absurd ((h_intEq_iff y.h h).mp hq) hne
      have h_find_eq_of_mem_iff : ∀ (l₁ l₂ : List KhTangleDeg) (z : ℤ),
          l₁.Pairwise (fun d₁ d₂ => d₁.h < d₂.h) →
          l₂.Pairwise (fun d₁ d₂ => d₁.h < d₂.h) →
          (∀ d, (d ∈ l₁ ∧ d.h = z) ↔ (d ∈ l₂ ∧ d.h = z)) →
          l₁.find? (fun x => khIntEq x.h z) = l₂.find? (fun x => khIntEq x.h z) := by
        intro l₁ l₂ z hpw1 hpw2 hiff
        cases hf1 : l₁.find? (fun x => khIntEq x.h z) with
        | none =>
            have hn1 := (h_find_none l₁ z hpw1).mp hf1
            exact ((h_find_none l₂ z hpw2).mpr (fun d hd hz => hn1 d ((hiff d).mpr ⟨hd, hz⟩).1 hz)).symm
        | some d =>
            exact ((h_find_mem l₂ z d hpw2).mpr ((hiff d).mp ((h_find_mem l₁ z d hpw1).mp hf1))).symm
      unfold khSetDegFast
      dsimp only
      cases hemp : objs.isEmpty && diff.isEmpty
      · dsimp only
        have hne_od : ¬(objs = [] ∧ diff = []) := by rintro ⟨rfl, rfl⟩; cases hemp
        let dNew := KhTangleDeg.mk h objs diff
        have hins_pw : (khInsertDeg dNew filtered).Pairwise (fun d₁ d₂ => d₁.h < d₂.h) :=
          h_ins_pw dNew filtered hfilt_pw (fun x hx => (hfilt_mem x).mp hx |>.2)
        refine ⟨⟨hins_pw, ?_⟩, ?_, ?_⟩
        · intro y hy
          rcases (h_ins_mem dNew filtered y).mp hy with rfl | hyf
          · exact hne_od
          · exact hne_emp y ((hfilt_mem y).mp hyf).1
        · intro z
          unfold khGetObjs; dsimp only
          by_cases hz : z = h
          · subst hz
            have hf : (khInsertDeg dNew filtered).find? (fun d => khIntEq d.h z) = some dNew :=
              (h_find_mem _ z dNew hins_pw).mpr ⟨(h_ins_mem dNew filtered dNew).mpr (Or.inl rfl), rfl⟩
            dsimp only [dNew, filtered] at hf
            rw [hf]; simp
          · simp only [hz, ↓reduceIte]
            rw [h_find_eq_of_mem_iff _ degs z hins_pw hpw]
            intro d
            rw [h_ins_mem, hfilt_mem]
            constructor
            · rintro ⟨h1, hdz⟩
              rcases h1 with rfl | ⟨hd, _⟩
              · exact absurd hdz.symm hz
              · exact ⟨hd, hdz⟩
            · rintro ⟨hd, hdz⟩; exact ⟨Or.inr ⟨hd, by omega⟩, hdz⟩
        · intro z
          unfold khGetDiff; dsimp only
          by_cases hz : z = h
          · subst hz
            have hf : (khInsertDeg dNew filtered).find? (fun d => khIntEq d.h z) = some dNew :=
              (h_find_mem _ z dNew hins_pw).mpr ⟨(h_ins_mem dNew filtered dNew).mpr (Or.inl rfl), rfl⟩
            dsimp only [dNew, filtered] at hf
            rw [hf]; simp
          · simp only [hz, ↓reduceIte]
            rw [h_find_eq_of_mem_iff _ degs z hins_pw hpw]
            intro d
            rw [h_ins_mem, hfilt_mem]
            constructor
            · rintro ⟨h1, hdz⟩
              rcases h1 with rfl | ⟨hd, _⟩
              · exact absurd hdz.symm hz
              · exact ⟨hd, hdz⟩
            · rintro ⟨hd, hdz⟩; exact ⟨Or.inr ⟨hd, by omega⟩, hdz⟩
      · dsimp only
        have hod_emp : objs = [] ∧ diff = [] := by
          cases objs <;> cases diff <;> cases hemp; exact ⟨rfl, rfl⟩
        rcases hod_emp with ⟨rfl, rfl⟩
        refine ⟨⟨hfilt_pw, fun y hy => hne_emp y ((hfilt_mem y).mp hy).1⟩, ?_, ?_⟩
        · intro z
          unfold khGetObjs; dsimp only
          by_cases hz : z = h
          · subst hz
            have hf : filtered.find? (fun d => khIntEq d.h z) = none :=
              (h_find_none filtered z hfilt_pw).mpr (fun d hd => ((hfilt_mem d).mp hd).2)
            dsimp only [filtered] at hf
            rw [hf]; simp
          · simp only [hz, ↓reduceIte]
            rw [h_find_eq_of_mem_iff filtered degs z hfilt_pw hpw]
            intro d; rw [hfilt_mem]
            exact ⟨fun ⟨⟨hd, _⟩, hdz⟩ => ⟨hd, hdz⟩, fun ⟨hd, hdz⟩ => ⟨⟨hd, by omega⟩, hdz⟩⟩
        · intro z
          unfold khGetDiff; dsimp only
          by_cases hz : z = h
          · subst hz
            have hf : filtered.find? (fun d => khIntEq d.h z) = none :=
              (h_find_none filtered z hfilt_pw).mpr (fun d hd => ((hfilt_mem d).mp hd).2)
            dsimp only [filtered] at hf
            rw [hf]; simp
          · simp only [hz, ↓reduceIte]
            rw [h_find_eq_of_mem_iff filtered degs z hfilt_pw hpw]
            intro d; rw [hfilt_mem]
            exact ⟨fun ⟨⟨hd, _⟩, hdz⟩ => ⟨hd, hdz⟩, fun ⟨hd, hdz⟩ => ⟨⟨hd, by omega⟩, hdz⟩⟩

    have h_valid_ext : ∀ (T₁ T₂ : KhTangleComplex),
        T₁.frontier = T₂.frontier →
        ValidDegList T₁.degs → ValidDegList T₂.degs →
        (∀ z : ℤ, khGetObjs T₁ z = khGetObjs T₂ z) →
        (∀ z : ℤ, khGetDiff T₁ z = khGetDiff T₂ z) →
        T₁ = T₂ := by
      have h_pw_eq : ∀ (l₁ l₂ : List KhTangleDeg),
          l₁.Pairwise (fun a b => a.h < b.h) →
          l₂.Pairwise (fun a b => a.h < b.h) →
          (∀ d, d ∈ l₁ ↔ d ∈ l₂) → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil =>
            intro l₂ _ _ hmem
            cases l₂ with
            | nil => rfl
            | cons y ys => exfalso; exact List.not_mem_nil ((hmem y).mpr List.mem_cons_self)
        | cons x xs ih =>
            intro l₂ hpw1 hpw2 hmem
            cases l₂ with
            | nil => exfalso; exact List.not_mem_nil ((hmem x).mp List.mem_cons_self)
            | cons y ys =>
                rw [List.pairwise_cons] at hpw1 hpw2
                have hx2 : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
                have hy1 : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
                have hxy : x = y := by
                  rcases List.mem_cons.mp hx2 with rfl | hxy'
                  · rfl
                  · rcases List.mem_cons.mp hy1 with rfl | hyx'
                    · rfl
                    · have h1 := hpw2.1 x hxy'; have h2 := hpw1.1 y hyx'; omega
                subst hxy
                congr 1
                apply ih ys hpw1.2 hpw2.2
                intro d
                constructor
                · intro hdx
                  have hne : d ≠ x := by have := hpw1.1 d hdx; rintro rfl; omega
                  rcases List.mem_cons.mp ((hmem d).mp (List.mem_cons_of_mem _ hdx)) with rfl | hdy
                  · exact absurd rfl hne
                  · exact hdy
                · intro hdy
                  have hne : d ≠ x := by have := hpw2.1 d hdy; rintro rfl; omega
                  rcases List.mem_cons.mp ((hmem d).mpr (List.mem_cons_of_mem _ hdy)) with rfl | hdx
                  · exact absurd rfl hne
                  · exact hdx
      rintro ⟨fr1, ds1⟩ ⟨fr2, ds2⟩ hfr ⟨hpw1, hne1⟩ ⟨hpw2, hne2⟩ hobjs hdiff
      subst hfr
      congr 1
      apply h_pw_eq ds1 ds2 hpw1 hpw2
      have hfind_eq : ∀ z : ℤ, ds1.find? (fun d => khIntEq d.h z) = ds2.find? (fun d => khIntEq d.h z) := by
        intro z
        have ho := hobjs z; have hd := hdiff z
        unfold khGetObjs at ho; unfold khGetDiff at hd; dsimp only at ho hd
        cases hf1 : ds1.find? (fun d => khIntEq d.h z) <;> cases hf2 : ds2.find? (fun d => khIntEq d.h z)
        · rfl
        · rename_i d2
          rw [hf1, hf2] at ho hd; dsimp only at ho hd
          obtain ⟨hd2, _⟩ := (h_find_mem ds2 z d2 hpw2).mp hf2
          exact absurd ⟨ho.symm, hd.symm⟩ (hne2 d2 hd2)
        · rename_i d1
          rw [hf1, hf2] at ho hd; dsimp only at ho hd
          obtain ⟨hd1, _⟩ := (h_find_mem ds1 z d1 hpw1).mp hf1
          exact absurd ⟨ho, hd⟩ (hne1 d1 hd1)
        · rename_i d1 d2
          rw [hf1, hf2] at ho hd; dsimp only at ho hd
          obtain ⟨_, hz1⟩ := (h_find_mem ds1 z d1 hpw1).mp hf1
          obtain ⟨_, hz2⟩ := (h_find_mem ds2 z d2 hpw2).mp hf2
          cases d1; cases d2; dsimp only at ho hd hz1 hz2
          subst hz1; subst ho; subst hd; subst hz2; rfl
      intro d
      have h1 := h_find_mem ds1 d.h d hpw1
      have h2 := h_find_mem ds2 d.h d hpw2
      rw [hfind_eq d.h] at h1
      exact ⟨fun hm => (h2.mp (h1.mpr ⟨hm, rfl⟩)).1, fun hm => (h1.mp (h2.mpr ⟨hm, rfl⟩)).1⟩

    
    have h_tmap_align : ∀ (oH1 : List (KhMatching × ℤ)) (aliveTMask : ℕ)
        (dHp1 : List ((ℕ × ℕ) × KhCobLinComb)) (tMap_core : KhNatTrie ℕ)
        (f_core : (KhNatTrie ℕ × List (KhMatching × ℤ)) → ℕ → KhNatTrie ℕ × List (KhMatching × ℤ))
        (f_edge : ((ℕ × ℕ) × KhCobLinComb) → Option ((ℕ × ℕ) × KhCobLinComb)),
        (∀ mp lst t, f_core (mp, lst) t =
          if Nat.beq (Nat.land (Nat.shiftRight aliveTMask t) 1) 1 then
            (oH1[t]?).elim (mp, lst) (fun obj => (khStrictSet khReifyNat mp t (some lst.length), obj :: lst))
          else (mp, lst)) →
        (∀ a b lc, f_edge ((a, b), lc) = (khTrieGetFast tMap_core a).map (fun na => ((na, b), lc))) →
        tMap_core = (khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some)) f_core (.empty, []) (List.range oH1.length)).1 →
        dHp1.filterMap f_edge = khFilterDiffByTMask dHp1 oH1.length aliveTMask := by
      have h_get_some : ∀ {α : Type} (xs : List α) (t : ℕ), t < xs.length → ∃ x, xs[t]? = some x := by
        intro α xs
        induction xs with
        | nil => intro t ht; cases ht
        | cons x xs ih =>
            intro t ht
            cases t with
            | zero => exact ⟨x, rfl⟩
            | succ t => exact ih t (Nat.lt_of_succ_lt_succ ht)
      intro oH1 aliveTMask dHp1 tMap_core f_core f_edge hf_core hf_edge htMap
      subst htMap
      unfold khFilterDiffByTMask
      rw [h_foldlOpt_eq (h_rPair_id h_rTrie_id (h_rHead_id (fun _ => rfl)))] at hf_edge
      rw [h_foldlOpt_eq (h_rPair_id h_rTrie_id h_rNat_id)]
      have h_loop : ∀ {f_filt : (KhNatTrie ℕ × ℕ) → ℕ → KhNatTrie ℕ × ℕ},
          (∀ mp cnt t, f_filt (mp, cnt) t =
            if Nat.beq (Nat.land (Nat.shiftRight aliveTMask t) 1) 1 then
              (khStrictSet khReifyNat mp t (some cnt), Nat.add cnt 1)
            else (mp, cnt)) →
          ∀ (ts : List ℕ) (mp : KhNatTrie ℕ) (lst : List (KhMatching × ℤ)),
            (∀ t ∈ ts, t < oH1.length) →
            (ts.foldl f_core (mp, lst)).1 = (ts.foldl f_filt (mp, lst.length)).1 := by
        intro f_filt hf_filt ts
        induction ts with
        | nil => intros; rfl
        | cons t rest ih =>
            intro mp lst hts
            have ht : t < oH1.length := hts t List.mem_cons_self
            have hrest : ∀ u ∈ rest, u < oH1.length := fun u hu => hts u (List.mem_cons_of_mem _ hu)
            dsimp only [List.foldl]
            rw [hf_core, hf_filt]
            cases Nat.beq (Nat.land (Nat.shiftRight aliveTMask t) 1) 1
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih mp lst hrest
            · obtain ⟨obj, hobj⟩ := h_get_some oH1 t ht
              simp only [↓reduceIte, hobj, Option.elim]
              exact ih (khStrictSet khReifyNat mp t (some lst.length)) (obj :: lst) hrest
      have h_loop_top : ∀ {f_filt : (KhNatTrie ℕ × ℕ) → ℕ → KhNatTrie ℕ × ℕ} {tm2 : KhNatTrie ℕ} {cnt2 : ℕ},
          (∀ mp cnt t, f_filt (mp, cnt) t =
            if Nat.beq (Nat.land (Nat.shiftRight aliveTMask t) 1) 1 then
              (khStrictSet khReifyNat mp t (some cnt), Nat.add cnt 1)
            else (mp, cnt)) →
          (List.range oH1.length).foldl f_filt (.empty, 0) = (tm2, cnt2) →
          ((List.range oH1.length).foldl f_core (.empty, [])).1 = tm2 := by
        intro f_filt tm2 cnt2 hf_filt hff
        have h := h_loop hf_filt (List.range oH1.length) .empty [] (fun _ ht => List.mem_range.mp ht)
        dsimp only [List.length] at h
        rw [hff] at h
        exact h
      rcases hff : (List.range oH1.length).foldl
          (_ : (KhNatTrie ℕ × ℕ) → ℕ → KhNatTrie ℕ × ℕ) (KhNatTrie.empty, 0) with ⟨tm2, cnt2⟩
      dsimp only
      have htmap_eq := h_loop_top
        (fun mp cnt t => by cases Nat.beq (Nat.land (Nat.shiftRight aliveTMask t) 1) 1 <;> rfl) hff
      rw [htmap_eq] at hf_edge
      apply List.filterMap_congr
      rintro ⟨⟨a, b⟩, lc⟩ _
      exact hf_edge a b lc

    
    have h_step5_close : ∀ (T_prev T_next : KhTangleComplex) (hdr : KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ))
        (h₀ : ℤ) (m : ℕ) (o₀ : List (KhMatching × ℤ)) (wf_m : KhWfState),
        khBuildAttachHeader5 T_prev c win = some hdr →
        khCheckStepSetupBool T_next hdr h₀ m = true →
        khLookupSortedObjs hdr.sortedObjs h₀ = some o₀ →
        KhWfChain T_prev T_next hdr c win true
          ((List.range m).map (fun k => Int.add h₀ (Int.ofNat k)))
          { prevDiff := [], currObjs := o₀, aliveTMask := none } wf_m →
        khCheckWfTailBool T_prev T_next hdr c win (Int.add h₀ (Int.ofNat m)) wf_m = true →
        khComplexEqBool T_next (khFastStep5 T_prev (c, win)) = true := by
      intro T_prev T_next hdr c win h₀ m o₀ wf_m hhdr hsetup hl0 hchain htail
      unfold khCheckStepSetupBool at hsetup
      simp only [Bool.and_eq_true] at hsetup
      rcases hsetup with ⟨⟨⟨⟨⟨⟨hm_ge1, hchk_mids⟩, hso_fsts⟩, hso_ne⟩, htn_fr⟩, htn_inc⟩, htn_all⟩
      have hso_hs : hdr.sortedObjs.map Prod.fst =
          (List.range (Nat.add m 1)).map (fun k => Int.add h₀ (Int.ofNat k)) :=
        h_intListEq _ _ hso_fsts
      have htn_frontier : T_next.frontier = hdr.bNew := (h_natListEq _ _).mp htn_fr
      have htn_valid : ValidDegList T_next.degs := by
        refine ⟨List.pairwise_map.mp (h_strictInc_pw _ htn_inc), ?_⟩
        intro d hd
        have hp := List.all_eq_true.mp htn_all d hd
        simp only [Bool.and_eq_true] at hp
        rintro ⟨ho, hdf⟩
        rw [ho, hdf] at hp
        cases hp.1.1
      have htn_bounds : ∀ d ∈ T_next.degs, h₀ ≤ d.h ∧ d.h ≤ h₀ + (m : ℤ) := by
        intro d hd
        have hp := List.all_eq_true.mp htn_all d hd
        simp only [Bool.and_eq_true] at hp
        exact ⟨(h_intLe_iff h₀ d.h).mp hp.1.2, (h_intLe_iff d.h (Int.add h₀ (Int.ofNat m))).mp hp.2⟩
      have htn_outside : ∀ z : ℤ, (z < h₀ ∨ h₀ + (m : ℤ) < z) →
          khGetObjs T_next z = [] ∧ khGetDiff T_next z = [] := by
        intro z hz
        have hfn : T_next.degs.find? (fun d => khIntEq d.h z) = none := by
          apply (h_find_none T_next.degs z htn_valid.1).mpr
          intro d hd heq
          have ⟨hlo, hhi⟩ := htn_bounds d hd
          omega
        exact ⟨by unfold khGetObjs; rw [hfn], by unfold khGetDiff; rw [hfn]⟩

      let T₀ := khFastAttach5 T_prev c win
      have hT0_def : T₀ = KhTangleComplex.mk hdr.bNew
          (hdr.sortedObjs.map (fun p => KhTangleDeg.mk p.1 p.2 (khFastAttachDiffDeg5 T_prev hdr c win p.1))) := by
        dsimp only [T₀]; unfold khFastAttach5; rw [hhdr]
      have hT0_hs : T₀.degs.map KhTangleDeg.h =
          (List.range (Nat.add m 1)).map (fun k => Int.add h₀ (Int.ofNat k)) := by
        rw [hT0_def]; dsimp only
        rw [List.map_map]
        exact hso_hs
      have hso_pw : hdr.sortedObjs.Pairwise (fun p₁ p₂ => p₁.1 < p₂.1) := by
        apply List.pairwise_map.mp
        rw [hso_hs, List.pairwise_map]
        exact List.pairwise_lt_range.imp (fun {a b} hab => by change h₀ + (a : ℤ) < h₀ + (b : ℤ); omega)
      have hT0_valid : ValidDegList T₀.degs := by
        rw [hT0_def]; dsimp only
        refine ⟨List.pairwise_map.mpr (hso_pw.imp (fun h => h)), ?_⟩
        intro d hd
        obtain ⟨⟨nh, os⟩, hmem, rfl⟩ := List.mem_map.mp hd
        have hp := List.all_eq_true.mp hso_ne (nh, os) hmem
        rintro ⟨ho, _⟩
        dsimp only at ho hp
        rw [ho] at hp; cases hp
      have h_lookup_mem : ∀ (xs : List (ℤ × List (KhMatching × ℤ))) (z : ℤ) (os : List (KhMatching × ℤ)),
          xs.Pairwise (fun p₁ p₂ => p₁.1 < p₂.1) →
          (khLookupSortedObjs xs z = some os ↔ (z, os) ∈ xs) := by
        intro xs z os
        induction xs with
        | nil => simp [khLookupSortedObjs]
        | cons p rest ih =>
            rcases p with ⟨x, xos⟩
            rw [List.pairwise_cons]
            rintro ⟨hrel, hpw⟩
            unfold khLookupSortedObjs
            cases hxz : khIntEq x z
            · have hne : x ≠ z := by intro hc; rw [(h_intEq_iff x z).mpr hc] at hxz; cases hxz
              rw [ih hpw]
              constructor
              · intro hm; exact List.mem_cons_of_mem _ hm
              · intro hm; rcases List.mem_cons.mp hm with heq | hm'
                · injection heq with hx _; exact absurd hx.symm hne
                · exact hm'
            · have heq : x = z := (h_intEq_iff x z).mp hxz
              subst heq
              constructor
              · intro hs; injection hs with hos; subst hos; exact List.mem_cons_self
              · intro hm; rcases List.mem_cons.mp hm with heq | hm'
                · injection heq with _ hos; rw [hos]
                · have := hrel (x, os) hm'; dsimp only at this; omega
      have hT0_at_lookup : ∀ (z : ℤ) (os : List (KhMatching × ℤ)),
          khLookupSortedObjs hdr.sortedObjs z = some os →
          khGetObjs T₀ z = os ∧ khGetDiff T₀ z = khFastAttachDiffDeg5 T_prev hdr c win z := by
        intro z os hl
        have hmem := (h_lookup_mem hdr.sortedObjs z os hso_pw).mp hl
        let dTarget := KhTangleDeg.mk z os (khFastAttachDiffDeg5 T_prev hdr c win z)
        have hd_mem : dTarget ∈ T₀.degs := by
          rw [hT0_def]; dsimp only
          exact List.mem_map.mpr ⟨(z, os), hmem, rfl⟩
        have hf : T₀.degs.find? (fun d => khIntEq d.h z) = some dTarget :=
          (h_find_mem T₀.degs z dTarget hT0_valid.1).mpr ⟨hd_mem, rfl⟩
        exact ⟨by unfold khGetObjs; rw [hf], by unfold khGetDiff; rw [hf]⟩
      have hT0_outside : ∀ z : ℤ, (z < h₀ ∨ h₀ + (m : ℤ) < z) →
          khGetObjs T₀ z = [] ∧ khGetDiff T₀ z = [] := by
        intro z hz
        have hfn : T₀.degs.find? (fun d => khIntEq d.h z) = none := by
          apply (h_find_none T₀.degs z hT0_valid.1).mpr
          intro d hd heq
          have hmem_h : d.h ∈ T₀.degs.map KhTangleDeg.h := List.mem_map_of_mem hd
          rw [hT0_hs] at hmem_h
          obtain ⟨k, hk, hkh⟩ := List.mem_map.mp hmem_h
          have hkr : k < m + 1 := List.mem_range.mp hk
          change h₀ + (k : ℤ) = d.h at hkh
          omega
        exact ⟨by unfold khGetObjs; rw [hfn], by unfold khGetDiff; rw [hfn]⟩

      
      let WfInv (isFirst : Bool) (e₀ : ℤ) (T_cur : KhTangleComplex) (wf_cur : KhWfState) : Prop :=
        T_cur.frontier = hdr.bNew ∧
        ValidDegList T_cur.degs ∧
        (∀ z < e₀, khGetObjs T_cur z = khGetObjs T_next z) ∧
        (∀ z < e₀ - 1, khGetDiff T_cur z = khGetDiff T_next z) ∧
        (isFirst = true → e₀ = h₀ ∧ wf_cur.prevDiff = [] ∧ khGetDiff T_cur (e₀ - 1) = []) ∧
        khGetDiff T_cur (e₀ - 1) = wf_cur.prevDiff ∧
        khGetObjs T_cur e₀ = wf_cur.currObjs ∧
        (∀ rawCurr, khLookupSortedObjs hdr.sortedObjs e₀ = some rawCurr →
          khGetDiff T_cur e₀ = khEvalFilteredAttach T_prev hdr c win e₀ rawCurr.length wf_cur.aliveTMask) ∧
        (∀ z > e₀, khGetObjs T_cur z = khGetObjs T₀ z ∧ khGetDiff T_cur z = khGetDiff T₀ z)

      have h_wf_ind : ∀ (r : ℕ) (isFirst : Bool) (e₀ : ℤ)
          (T_cur : KhTangleComplex) (wf_cur : KhWfState),
          h₀ ≤ e₀ → e₀ + (r : ℤ) ≤ h₀ + (m : ℤ) →
          WfInv isFirst e₀ T_cur wf_cur →
          KhWfChain T_prev T_next hdr c win isFirst
            ((List.range r).map (fun k => Int.add e₀ (Int.ofNat k))) wf_cur wf_m →
          WfInv (if r = 0 then isFirst else false) (e₀ + (r : ℤ))
            (((List.range r).map (fun k => Int.add e₀ (Int.ofNat k))).foldl khFastElimDeg5 T_cur) wf_m := by
        intro r
        induction r with
        | zero =>
            intro isFirst e₀ T_cur wf_cur _ _ hinv hch
            simp only [List.range_zero, List.map_nil, List.foldl_nil, ↓reduceIte, Nat.cast_zero, add_zero] at hch ⊢
            unfold KhWfChain at hch
            subst hch; exact hinv
        | succ r ih =>
            intro isFirst e₀ T_cur wf_cur hlo hhi hinv hch
            have hrange_cons : (List.range (r + 1)).map (fun k => Int.add e₀ (Int.ofNat k)) =
                e₀ :: (List.range r).map (fun k => Int.add (e₀ + 1) (Int.ofNat k)) := by
              rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              congr 1
              · change e₀ + 0 = e₀; omega
              · apply List.map_congr_left
                intro k _
                change e₀ + ↑(k + 1) = (e₀ + 1) + ↑k; omega
            rw [hrange_cons] at hch ⊢
            dsimp only [List.foldl]
            rcases hch with ⟨rawCurr, rawNext, finPrev, finObjs, wf_mid, hc, hn, ⟨dH_w, hdH_eq, hstep⟩, hp, ho, hch_rest⟩
            rcases hinv with ⟨hfr_c, hval_c, hobjs_lt, hdiff_lt, hfirst_c, hprev_c, hcurr_c, hdH_c, hfut_c⟩
            have hdH_cur : khGetDiff T_cur e₀ = dH_w := by rw [hdH_c rawCurr hc, hdH_eq]
            have he1_eq : Int.add e₀ 1 = e₀ + 1 := rfl
            have hes1_eq : Int.sub e₀ 1 = e₀ - 1 := rfl
            rw [he1_eq] at hn
            have ⟨hnext_o0, hnext_d0⟩ := hT0_at_lookup (e₀ + 1) rawNext hn
            have ⟨hnext_o_cur, hnext_d_cur⟩ := hfut_c (e₀ + 1) (by omega)
            rw [hnext_o0] at hnext_o_cur
            rw [hnext_d0] at hnext_d_cur

            have h_one_step : WfInv false (e₀ + 1) (khFastElimDeg5 T_cur e₀) wf_mid := by
              unfold khFastElimDeg5
              dsimp only
              rw [he1_eq, hes1_eq, hcurr_c, hnext_o_cur, hdH_cur]
              unfold khWfStepFromDH at hstep
              cases hempty_o : wf_cur.currObjs.isEmpty || rawNext.isEmpty
              · rw [hempty_o] at hstep; dsimp only at hstep ⊢
                have h_rfE : ∀ x : List ((ℕ × ℕ) × KhCobLinComb),
                    khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)) x = some x :=
                  h_rList_id (h_rPair_id (h_rPair_id h_rNat_id h_rNat_id) (h_rList_id (fun _ => rfl)))
                rw [h_rfE dH_w] at hstep ⊢
                dsimp only at hstep ⊢
                cases hempty_d : dH_w.isEmpty
                · rw [hempty_d] at hstep; dsimp only at hstep ⊢
                  cases hcore : khFastElimCore5 wf_cur.currObjs rawNext dH_w with
                  | none => rw [hcore] at hstep; cases hstep
                  | some qcore =>
                      rcases qcore with ⟨pivCnt, aliveS', aliveT', sMap, tMap, newOH, newOH1, newDH⟩
                      rw [hcore] at hstep
                      unfold khWfStepFromCoreOut at hstep
                      simp only [h_rfE, Option.getD] at hstep ⊢
                      injection hstep with hs_p1
                      rcases Prod.mk.inj hs_p1 with ⟨hfp_eq, hs_p2⟩
                      rcases Prod.mk.inj hs_p2 with ⟨hnewOH_eq, hwf_eq⟩
                      subst hnewOH_eq; subst hwf_eq
                      have h_fm_to_fin : ∀ {f₁ f₂ : ((ℕ × ℕ) × KhCobLinComb) → Option ((ℕ × ℕ) × KhCobLinComb)},
                          wf_cur.prevDiff.filterMap f₂ = finPrev →
                          (∀ a b lc, f₁ ((a, b), lc) = f₂ ((a, b), lc)) →
                          (khGetDiff T_cur (e₀ - 1)).filterMap f₁ = finPrev := by
                        intro f₁ f₂ hfin hf
                        rw [hprev_c, ← hfin]
                        apply List.filterMap_congr
                        rintro ⟨⟨a, b⟩, lc⟩ _; exact hf a b lc
                      have htmap_ex : ∃ (f_core : (KhNatTrie ℕ × List (KhMatching × ℤ)) → ℕ → KhNatTrie ℕ × List (KhMatching × ℤ)),
                          (∀ mp lst t, f_core (mp, lst) t =
                            if Nat.beq (Nat.land (Nat.shiftRight aliveT' t) 1) 1 then
                              (rawNext[t]?).elim (mp, lst) (fun obj => (khStrictSet khReifyNat mp t (some lst.length), obj :: lst))
                            else (mp, lst)) ∧
                          tMap = (khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some)) f_core (.empty, []) (List.range rawNext.length)).1 := by
                        unfold khFastElimCore5 at hcore
                        dsimp only at hcore
                        cases hble_c : (Nat.ble wf_cur.currObjs.length 4096 && Nat.ble rawNext.length 4096)
                        · rw [hble_c] at hcore; cases hcore
                        · rw [hble_c] at hcore; dsimp only at hcore
                          cases hi_eq : khInternElimPair wf_cur.currObjs rawNext with
                          | none => rw [hi_eq] at hcore; cases hcore
                          | some qi =>
                              rcases qi with ⟨_, mVi, idHi, idH1i⟩
                              rw [hi_eq] at hcore; dsimp only at hcore
                              simp only [h_rList_id h_rNat_id, h_pingNat_id] at hcore
                              cases hl_eq : khFastElimCore5.loadDH wf_cur.currObjs.length rawNext.length idHi idH1i dH_w
                                  (khVec4096Const .empty) (khVec4096Const 0) (khVec4096Const 0) (khVec4096Const 0) (khVec4096Const .empty) 0 0 with
                              | none => rw [hl_eq] at hcore; cases hcore
                              | some ql =>
                                  rcases ql with ⟨o0, cm0, rd0, cd0, pr0, rn0, hp0⟩
                                  rw [hl_eq] at hcore; dsimp only at hcore
                                  cases hv3_eq : khElimLoopFastV3 wf_cur.currObjs.length _ mVi idHi idH1i _ _ 0 _ _ rn0 hp0 rd0 cd0 pr0 o0 cm0 .empty .empty with
                                  | none => rw [hv3_eq] at hcore; cases hcore
                                  | some qv =>
                                      rcases qv with ⟨pc', as', at', ofin⟩
                                      rw [hv3_eq] at hcore; dsimp only at hcore
                                      rcases hfs : khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some)) _ (.empty, []) (List.range wf_cur.currObjs.length) with ⟨sm', _⟩
                                      rw [hfs] at hcore; dsimp only at hcore
                                      rcases hft : khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some)) _ (.empty, []) (List.range rawNext.length) with ⟨tm', _⟩
                                      rw [hft] at hcore
                                      dsimp only at hcore
                                      injection hcore with hc1
                                      rcases Prod.mk.inj hc1 with ⟨_, hc2⟩
                                      rcases Prod.mk.inj hc2 with ⟨_, hc3⟩
                                      rcases Prod.mk.inj hc3 with ⟨h_at_eq, hc4⟩
                                      rcases Prod.mk.inj hc4 with ⟨_, hc5⟩
                                      rcases Prod.mk.inj hc5 with ⟨h_tm_eq, _⟩
                                      subst h_at_eq; subst h_tm_eq
                                      refine ⟨_, ?_, by rw [hft]⟩
                                      intro mp lst t
                                      cases Nat.beq (Nat.land (Nat.shiftRight at' t) 1) 1
                                      · rfl
                                      · cases rawNext[t]? <;> rfl
                      obtain ⟨f_core, hf_core, htmap_eq⟩ := htmap_ex
                      have h_p1_rw : ∀ {f_edge : ((ℕ × ℕ) × KhCobLinComb) → Option ((ℕ × ℕ) × KhCobLinComb)},
                          (∀ a b lc, f_edge ((a, b), lc) = (khTrieGetFast tMap a).map (fun na => ((na, b), lc))) →
                          (khGetDiff T_cur (e₀ + 1)).filterMap f_edge =
                            khEvalFilteredAttach T_prev hdr c win (e₀ + 1) rawNext.length (some aliveT') := by
                        intro f_edge hf_e
                        rw [hnext_d_cur]
                        unfold khEvalFilteredAttach; dsimp only
                        exact h_tmap_align rawNext aliveT' _ tMap f_core f_edge hf_core hf_e htmap_eq
                      rw [h_fm_to_fin hfp_eq (fun _ _ _ => rfl), h_p1_rw (fun _ _ _ => rfl)]
                      have ⟨hv1, ho1, hd1⟩ := h_setDeg_spec T_cur.frontier T_cur.degs (e₀ - 1) (khGetObjs T_cur (e₀ - 1)) finPrev hval_c
                      have ⟨hv2, ho2, hd2⟩ := h_setDeg_spec T_cur.frontier _ e₀ newOH newDH hv1
                      have ⟨hv3, ho3, hd3⟩ := h_setDeg_spec T_cur.frontier _ (e₀ + 1) newOH1
                        (khEvalFilteredAttach T_prev hdr c win (e₀ + 1) rawNext.length (some aliveT')) hv2
                      have hfinPrev_next : khGetDiff T_next (e₀ - 1) = finPrev := by
                        cases isFirst
                        · simpa [hes1_eq] using hp
                        · obtain ⟨rfl, _, _⟩ := hfirst_c rfl
                          have hfp0 : finPrev = [] := by simpa using hp
                          rw [hfp0, (htn_outside (e₀ - 1) (Or.inl (by omega))).2]
                      refine ⟨hfr_c, hv3, ?_, ?_, fun h => Bool.noConfusion h, ?_, ?_, ?_, ?_⟩
                      · intro z hz
                        change khGetObjs { frontier := T_cur.frontier, degs := _ } z = _
                        rw [ho3 z, ho2 z, ho1 z]
                        have hne3 : z ≠ e₀ + 1 := by omega
                        simp only [hne3, ↓reduceIte]
                        by_cases hze : z = e₀
                        · subst hze; simp [ho.symm]
                        · simp only [hze, ↓reduceIte]
                          split_ifs with hzem1
                          · subst hzem1; exact hobjs_lt (e₀ - 1) (by omega)
                          · exact hobjs_lt z (by omega)
                      · intro z hz
                        change khGetDiff { frontier := T_cur.frontier, degs := _ } z = _
                        rw [hd3 z, hd2 z, hd1 z]
                        have hne3 : z ≠ e₀ + 1 := by omega
                        have hne2 : z ≠ e₀ := by omega
                        simp only [hne3, hne2, ↓reduceIte]
                        by_cases hzem1 : z = e₀ - 1
                        · subst hzem1; simp [hfinPrev_next.symm]
                        · simp only [hzem1, ↓reduceIte]; exact hdiff_lt z (by omega)
                      · change khGetDiff { frontier := T_cur.frontier, degs := _ } ((e₀ + 1) - 1) = newDH
                        have he_simp : (e₀ + 1) - 1 = e₀ := by omega
                        rw [he_simp, hd3 e₀, hd2 e₀]
                        have hne : e₀ ≠ e₀ + 1 := by omega
                        simp [hne]
                      · change khGetObjs { frontier := T_cur.frontier, degs := _ } (e₀ + 1) = newOH1
                        rw [ho3 (e₀ + 1)]; simp
                      · intro rc' hrc'
                        rw [hn] at hrc'; injection hrc' with hrc_eq; subst hrc_eq
                        change khGetDiff { frontier := T_cur.frontier, degs := _ } (e₀ + 1) = _
                        rw [hd3 (e₀ + 1)]; simp
                      · intro z hz
                        have hne3 : z ≠ e₀ + 1 := by omega
                        have hne2 : z ≠ e₀ := by omega
                        have hne1 : z ≠ e₀ - 1 := by omega
                        refine ⟨?_, ?_⟩
                        · change khGetObjs { frontier := T_cur.frontier, degs := _ } z = _
                          rw [ho3 z, ho2 z, ho1 z]; simp only [hne3, hne2, hne1, ↓reduceIte]
                          exact (hfut_c z (by omega)).1
                        · change khGetDiff { frontier := T_cur.frontier, degs := _ } z = _
                          rw [hd3 z, hd2 z, hd1 z]; simp only [hne3, hne2, hne1, ↓reduceIte]
                          exact (hfut_c z (by omega)).2
                · rw [hempty_d] at hstep; dsimp only at hstep ⊢
                  injection hstep with hs_p1
                  rcases Prod.mk.inj hs_p1 with ⟨hfp_eq, hs_p2⟩
                  rcases Prod.mk.inj hs_p2 with ⟨hfo_eq, hwf_eq⟩
                  subst hfp_eq; subst hfo_eq; subst hwf_eq
                  have hdH_nil : dH_w = [] := by cases dH_w <;> cases hempty_d; rfl
                  have hprev_next : khGetDiff T_cur (e₀ - 1) = khGetDiff T_next (e₀ - 1) := by
                    cases isFirst
                    · rw [hprev_c]; simpa [hes1_eq] using hp.symm
                    · obtain ⟨rfl, hwf_nil, hcur_nil⟩ := hfirst_c rfl
                      rw [hcur_nil, (htn_outside (e₀ - 1) (Or.inl (by omega))).2]
                  refine ⟨hfr_c, hval_c, ?_, ?_, fun h => Bool.noConfusion h, ?_, hnext_o_cur, fun _ _ => hnext_d_cur, ?_⟩
                  · intro z hz
                    by_cases hze : z = e₀
                    · subst hze; rw [hcurr_c, ho]
                    · exact hobjs_lt z (by omega)
                  · intro z hz
                    by_cases hzem1 : z = e₀ - 1
                    · subst hzem1; exact hprev_next
                    · exact hdiff_lt z (by omega)
                  · dsimp only
                    have he_simp : (e₀ + 1) - 1 = e₀ := by omega
                    rw [he_simp, hdH_cur, hdH_nil]
                  · intro z hz; exact hfut_c z (by omega)
              · rw [hempty_o] at hstep; dsimp only at hstep ⊢
                injection hstep with hs_p1
                rcases Prod.mk.inj hs_p1 with ⟨hfp_eq, hs_p2⟩
                rcases Prod.mk.inj hs_p2 with ⟨hfo_eq, hwf_eq⟩
                subst hfp_eq; subst hfo_eq; subst hwf_eq
                have hprev_next : khGetDiff T_cur (e₀ - 1) = khGetDiff T_next (e₀ - 1) := by
                  cases isFirst
                  · rw [hprev_c]; simpa [hes1_eq] using hp.symm
                  · obtain ⟨rfl, _, hcur_nil⟩ := hfirst_c rfl
                    rw [hcur_nil, (htn_outside (e₀ - 1) (Or.inl (by omega))).2]
                refine ⟨hfr_c, hval_c, ?_, ?_, fun h => Bool.noConfusion h, ?_, hnext_o_cur, fun _ _ => hnext_d_cur, ?_⟩
                · intro z hz
                  by_cases hze : z = e₀
                  · subst hze; rw [hcurr_c, ho]
                  · exact hobjs_lt z (by omega)
                · intro z hz
                  by_cases hzem1 : z = e₀ - 1
                  · subst hzem1; exact hprev_next
                  · exact hdiff_lt z (by omega)
                · dsimp only
                  have he_simp : (e₀ + 1) - 1 = e₀ := by omega
                  rw [he_simp, hdH_cur]
                · intro z hz; exact hfut_c z (by omega)

            have h_res := ih false (e₀ + 1) (khFastElimDeg5 T_cur e₀) wf_mid
              (by omega) (by omega) h_one_step hch_rest
            have he_add : (e₀ + 1) + (r : ℤ) = e₀ + ((r + 1 : ℕ) : ℤ) := by omega
            have hif_false : (if r = 0 then false else false) = (if r + 1 = 0 then isFirst else false) := by
              cases r <;> rfl
            rw [he_add, hif_false] at h_res
            exact h_res

      have h_base : WfInv true h₀ T₀ { prevDiff := [], currObjs := o₀, aliveTMask := none } := by
        have ⟨ho0_eq, _⟩ := hT0_at_lookup h₀ o₀ hl0
        refine ⟨by rw [hT0_def], hT0_valid, ?_, ?_, ?_, ?_, ho0_eq, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
        · intro z hz
          rw [(hT0_outside z (Or.inl hz)).1, (htn_outside z (Or.inl hz)).1]
        · intro z hz
          rw [(hT0_outside z (Or.inl (by omega))).2, (htn_outside z (Or.inl (by omega))).2]
        · intro _; exact ⟨rfl, rfl, (hT0_outside (h₀ - 1) (Or.inl (by omega))).2⟩
        · exact (hT0_outside (h₀ - 1) (Or.inl (by omega))).2
        · intro rawCurr hrc
          exact (hT0_at_lookup h₀ rawCurr hrc).2

      have h_after_m := h_wf_ind m true h₀ T₀
        { prevDiff := [], currObjs := o₀, aliveTMask := none } (by omega) (by omega) h_base hchain
      let T_m := ((List.range m).map (fun k => Int.add h₀ (Int.ofNat k))).foldl khFastElimDeg5 T₀
      rcases h_after_m with ⟨hTm_fr, hTm_val, hTm_o_lt, hTm_d_lt, _, hTm_prev, hTm_curr, hTm_d_last, hTm_fut⟩

      
      let h_last : ℤ := h₀ + (m : ℤ)
      have hhlast_eq : Int.add h₀ (Int.ofNat m) = h_last := rfl
      unfold khCheckWfTailBool at htail
      rw [hhlast_eq] at htail
      cases hl_last : khLookupSortedObjs hdr.sortedObjs h_last with
      | none => rw [hl_last] at htail; cases htail
      | some rawLast =>
          rw [hl_last] at htail; dsimp only at htail
          simp only [Bool.and_eq_true] at htail
          rcases htail with ⟨⟨htail_prev, htail_curr⟩, htail_diff⟩
          have h_tn_prev : khGetDiff T_next (h_last - 1) = wf_m.prevDiff :=
            (h_diffEq _ _).mp htail_prev
          have h_tn_curr : khGetObjs T_next h_last = wf_m.currObjs :=
            (h_objsEq _ _).mp htail_curr
          have h_tn_diff : khGetDiff T_next h_last =
              khEvalFilteredAttach T_prev hdr c win h_last rawLast.length wf_m.aliveTMask :=
            (h_diffEq _ _).mp htail_diff

          
          have h_last_noop : khFastElimDeg5 T_m h_last = T_m := by
            unfold khFastElimDeg5
            dsimp only
            have ho_next : khGetObjs T_m (Int.add h_last 1) = [] := by
              change khGetObjs T_m (h_last + 1) = []
              rw [(hTm_fut (h_last + 1) (by omega)).1, (hT0_outside (h_last + 1) (Or.inr (by omega))).1]
            rw [ho_next]
            cases (khGetObjs T_m h_last).isEmpty <;> rfl

          
          have h_step5_eq : khFastStep5 T_prev (c, win) = T_m := by
            unfold khFastStep5
            dsimp only
            rw [h_s2.2 T_prev c win hdr hhdr hchk_mids]
            simp only [h_rCompShallow_id, h_foldlOpt_eq h_rCompLazy_id, Option.getD]
            change (T₀.degs.map KhTangleDeg.h).foldl khFastElimDeg5 T₀ = T_m
            rw [hT0_hs]
            have hm1 : Nat.add m 1 = m + 1 := rfl
            rw [hm1, List.range_succ, List.map_append, List.map_singleton, List.foldl_append]
            dsimp only [List.foldl]
            rw [hhlast_eq]
            exact h_last_noop

          
          have h_tn_eq_Tm : T_next = T_m := by
            apply h_valid_ext T_next T_m (htn_frontier.trans hTm_fr.symm) htn_valid hTm_val
            · intro z
              by_cases hz_lt : z < h_last
              · exact (hTm_o_lt z hz_lt).symm
              · by_cases hz_eq : z = h_last
                · subst hz_eq; rw [h_tn_curr, hTm_curr]
                · have hz_gt : h_last < z := by omega
                  rw [(htn_outside z (Or.inr hz_gt)).1, (hTm_fut z hz_gt).1, (hT0_outside z (Or.inr hz_gt)).1]
            · intro z
              by_cases hz_lt : z < h_last - 1
              · exact (hTm_d_lt z hz_lt).symm
              · by_cases hz_m1 : z = h_last - 1
                · subst hz_m1; rw [h_tn_prev, hTm_prev]
                · by_cases hz_eq : z = h_last
                  · subst hz_eq; rw [h_tn_diff, hTm_d_last rawLast hl_last]
                  · have hz_gt : h_last < z := by omega
                    rw [(htn_outside z (Or.inr hz_gt)).2, (hTm_fut z hz_gt).2, (hT0_outside z (Or.inr hz_gt)).2]

          rw [h_step5_eq, h_tn_eq_Tm]
          exact (h_complexEq T_m T_m).mpr rfl

    exact ⟨h_wf_range, h_wf_append, h_step5_close⟩

  refine ⟨⟨fun T₁ T₂ h => (h_complexEq T₁ T₂).mp h,
           h_wfStateEq,
           fun init xs => h_foldlOpt_eq h_rCompShallow_id khFastStep5 init xs,
           fun d₁ d₂ h => (h_diffEq d₁ d₂).mp h,
           fun o₁ o₂ h => (h_objsEq o₁ o₂).mp h⟩,
          h_s2.1, h_s3, h_s4⟩

