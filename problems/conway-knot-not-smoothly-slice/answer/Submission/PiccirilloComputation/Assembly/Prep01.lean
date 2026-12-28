import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem kh_cycles_and_closed_pair_block_fast_eq : UfForestSpec →
    (∀ (M0 M1 : KhMatching), khCyclesOfMatchingsFast M0 M1 = khCyclesOfMatchings M0 M1) ∧
    (∀ (B : List ℕ) (mA0 : KhMatching) (maskA : ℕ) (mA1 mFixed : KhMatching),
      khClosedPairBlockFast B mA0 maskA mA1 mFixed = khClosedPairBlock B mA0 maskA mA1 mFixed) :=
by
  intro hUF
  have h_land_eq : ∀ a b : ℕ, Nat.land a b = a &&& b := fun _ _ => rfl
  have h_lor_eq : ∀ a b : ℕ, Nat.lor a b = a ||| b := fun _ _ => rfl
  have h_xor_eq : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
  have h_shl_eq : ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  have h_shr_eq : ∀ a b : ℕ, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have h_add_eq : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have h_sub_eq : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have h_mul_eq : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b
    rw [Bool.eq_false_iff, Ne, h_ble_t]
    omega

  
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
    change (((n >>> 4) <<< 4) ||| (n &&& (2 ^ 4 - 1))).testBit k = n.testBit k
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hk : 4 ≤ k
    · have hk_ge : decide (k ≥ 4) = true := decide_eq_true hk
      have hk_lt : decide (k < 4) = false := decide_eq_false (by omega)
      have h4k : 4 + (k - 4) = k := by omega
      rw [hk_ge, Bool.true_and, Nat.testBit_shiftRight, h4k, hk_lt, Bool.and_false, Bool.or_false]
    · have hk_nge : decide (k ≥ 4) = false := decide_eq_false hk
      have hk_lt : decide (k < 4) = true := decide_eq_true (by omega)
      rw [hk_nge, Bool.false_and, Bool.false_or, hk_lt, Bool.and_true]
  have h_hex : ∀ (fuel n : ℕ), khEvalNatHexFast fuel n = some n := by
    intro fuel
    induction fuel with
    | zero => intro n; rfl
    | succ fuel ih =>
        intro n
        unfold khEvalNatHexFast
        cases h16 : Nat.ble 16 n
        · dsimp only
          rw [h_nib n ((h_ble_f 16 n).mp h16)]
        · dsimp only
          rw [ih (Nat.shiftRight n 4), h_nib (Nat.land n 15) (h_land15 n)]
          dsimp only
          rw [h_nibble_recon n]
  have h_rNat : ∀ n : ℕ, khReifyNat n = some n := by
    intro n
    unfold khReifyNat
    cases h16 : Nat.ble 16 n
    · dsimp only
      rw [h_nib n ((h_ble_f 16 n).mp h16)]
    · exact h_hex 8 n
  have h_ping : ∀ n : ℕ, khPingBigNat n = some n := by
    intro n
    unfold khPingBigNat
    have h0 : Nat.ble 0 n = true := (h_ble_t 0 n).mpr (Nat.zero_le n)
    rw [h0]
  have h_spine : ∀ xs : List ℕ, khForceListNatSpine xs = some xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih =>
        unfold khForceListNatSpine
        rw [ih]
  have h_rPair : ∀ {α β : Type} (ra : α → Option α) (rb : β → Option β),
      (∀ a, ra a = some a) → (∀ b, rb b = some b) →
      ∀ p : α × β, khReifyPair ra rb p = some p := by
    rintro α β ra rb hra hrb ⟨a, b⟩
    dsimp only [khReifyPair]
    rw [hra a, hrb b]
  have h_rRev : ∀ {α : Type} (ra : α → Option α),
      (∀ x, ra x = some x) →
      ∀ (xs acc : List α), khReifyRevAux ra xs acc = some (xs.reverse ++ acc) := by
    intro α ra hra xs
    induction xs with
    | nil =>
        intro acc
        unfold khReifyRevAux
        simp
    | cons x xs ih =>
        intro acc
        unfold khReifyRevAux
        rw [hra x]
        dsimp only
        rw [ih (x :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]
  have h_rList : ∀ {α : Type} (ra : α → Option α),
      (∀ x, ra x = some x) →
      ∀ xs : List α, khReifyList ra xs = some xs := by
    intro α ra hra xs
    unfold khReifyList
    rw [h_rRev ra hra xs [], List.append_nil]
    dsimp only
    rw [h_rRev some (fun _ => rfl) xs.reverse [], List.append_nil, List.reverse_reverse]
  have h_foldGo : ∀ {α β : Type} (rf : α → Option α),
      (∀ a, rf a = some a) →
      ∀ (f : α → β → α) (xs : List β) (acc : α),
        khFoldlOptGo rf f acc xs = xs.foldl f acc := by
    intro α β rf hrf f xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
        intro acc
        unfold khFoldlOptGo
        rw [hrf (f acc x)]
        exact ih (f acc x)
  have h_foldlOpt : ∀ {α β : Type} (rf : α → Option α),
      (∀ a, rf a = some a) →
      ∀ (f : α → β → α) (init : α) (xs : List β),
        khFoldlOpt rf f init xs = xs.foldl f init := by
    intro α β rf hrf f init xs
    cases xs with
    | nil =>
        unfold khFoldlOpt
        rw [hrf init]
        rfl
    | cons x xs =>
        unfold khFoldlOpt
        rw [hrf init]
        exact h_foldGo rf hrf f (x :: xs) init

  
  have h_ins_eq : ∀ (x : ℕ) (ys : List ℕ), khInsertSortedNatFast x ys = insertSortedNat x ys := by
    intro x ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
        unfold khInsertSortedNatFast insertSortedNat
        cases Nat.ble x y
        · dsimp only; rw [ih]; rfl
        · rfl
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
  have h_smallRaw_ins : ∀ (xs : List ℕ) (x : ℕ) (acc : List ℕ),
      sortNatListSmallRaw xs (insertSortedNat x acc) =
        insertSortedNat x (sortNatListSmallRaw xs acc) := by
    intro xs x
    induction xs with
    | nil => intro acc; rfl
    | cons y ys ih =>
        intro acc
        dsimp only [sortNatListSmallRaw]
        rw [h_ins_eq y (insertSortedNat x acc), h_ins_comm y x acc,
            ih (insertSortedNat y acc), h_ins_eq y acc]
  have h_smallRaw_nil : ∀ xs : List ℕ, sortNatListSmallRaw xs [] = sortNatList xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
        dsimp only [sortNatListSmallRaw, sortNatList]
        rw [h_ins_eq y [], h_smallRaw_ins ys y [], ih]
  have h_sortSmall_eq : ∀ xs : List ℕ, sortNatListSmall xs = sortNatList xs := by
    intro xs
    dsimp only [sortNatListSmall]
    rw [h_spine, Option.getD_some, h_smallRaw_nil]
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

  
  have h_memFast : ∀ (x : ℕ) (ys : List ℕ), khNatMemFast x ys = khNatMem x ys := by
    intro x ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
        unfold khNatMemFast khNatMem
        cases Nat.beq x y
        · exact ih
        · rfl
  have h_mem_cons : ∀ (x y : ℕ) (ys : List ℕ),
      khNatMem x (y :: ys) = (Nat.beq x y || khNatMem x ys) := by
    intro x y ys
    cases hxy : Nat.beq x y <;> simp [khNatMem, hxy]
  have h_mem_iff : ∀ (x : ℕ) (ys : List ℕ), khNatMem x ys = true ↔ x ∈ ys := by
    intro x ys
    induction ys with
    | nil => simp [khNatMem]
    | cons y ys ih =>
        rw [h_mem_cons, Bool.or_eq_true, Nat.beq_eq, ih, List.mem_cons]
  have h_mem_append : ∀ (x : ℕ) (ys zs : List ℕ),
      khNatMem x (ys ++ zs) = (khNatMem x ys || khNatMem x zs) := by
    intro x ys zs
    rw [Bool.eq_iff_iff, Bool.or_eq_true, h_mem_iff, h_mem_iff, h_mem_iff, List.mem_append]
  have h_perm_mem : ∀ {xs ys : List ℕ}, xs.Perm ys → ∀ z : ℕ, khNatMem z xs = khNatMem z ys := by
    intro xs ys hp z
    rw [Bool.eq_iff_iff, h_mem_iff, h_mem_iff]
    exact hp.mem_iff
  have h_partnerFast : ∀ (M : KhMatching) (x : ℕ), khPartnerFast M x = khPartner M x := by
    intro M x
    dsimp only [khPartnerFast, khPartner]
    rcases h : M.find? (fun p => Nat.beq p.1 x || Nat.beq p.2 x) with _ | ⟨u, v⟩
    · rw [h]
    · rw [h]
      dsimp only
      cases Nat.beq u x <;> simp
  have h_bit_test : ∀ m x : ℕ, Nat.beq (Nat.land (Nat.shiftRight m x) 1) 1 = m.testBit x := by
    intro m x
    have hmod : Nat.land (Nat.shiftRight m x) 1 = (m >>> x) % 2 := by
      change (m >>> x) &&& (2 ^ 1 - 1) = (m >>> x) % 2 ^ 1
      exact Nat.and_two_pow_sub_one_eq_mod (m >>> x) 1
    have h0 : (m >>> x).testBit 0 = m.testBit x := by
      rw [Nat.testBit_shiftRight, Nat.add_zero]
    rw [hmod, Bool.eq_iff_iff, Nat.beq_eq, ← h0, Nat.testBit_zero, decide_eq_true_eq]
  have h_shift1_test : ∀ a z : ℕ, (Nat.shiftLeft 1 a).testBit z = Nat.beq z a := by
    intro a z
    rw [h_shl_eq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        Bool.eq_iff_iff, decide_eq_true_eq, Nat.beq_eq, eq_comm]
  have h_trace : ∀ (M0 M1 : KhMatching) (fuel cur cycM : ℕ) (acc : List ℕ),
      (∀ z : ℕ, cycM.testBit z = khNatMem z acc) →
      (khTraceCycleMask M0 M1 fuel cur cycM acc).2 = khTraceCycleAux M0 M1 fuel cur acc ∧
      ∀ z : ℕ, (khTraceCycleMask M0 M1 fuel cur cycM acc).1.testBit z =
        khNatMem z (khTraceCycleAux M0 M1 fuel cur acc) := by
    intro M0 M1 fuel
    induction fuel with
    | zero =>
        intro cur cycM acc h_inv
        exact ⟨rfl, h_inv⟩
    | succ fuel ih =>
        intro cur cycM acc h_inv
        unfold khTraceCycleMask khTraceCycleAux
        rw [h_bit_test cycM cur, h_inv cur]
        cases hmem : khNatMem cur acc
        · dsimp only [Bool.false_eq_true, ↓reduceIte]
          rw [h_partnerFast M0 cur, h_partnerFast M1 (khPartner M0 cur)]
          let nxt := khPartner M0 cur
          let cycM' := Nat.lor cycM (Nat.lor (Nat.shiftLeft 1 cur) (Nat.shiftLeft 1 nxt))
          change (match khPingBigNat cycM' with
                  | some cmF => khTraceCycleMask M0 M1 fuel (khPartner M1 nxt) cmF (cur :: nxt :: acc)
                  | none => khTraceCycleMask M0 M1 fuel (khPartner M1 nxt) cycM' (cur :: nxt :: acc)).2 =
                   khTraceCycleAux M0 M1 fuel (khPartner M1 nxt) (cur :: nxt :: acc) ∧
                 ∀ z : ℕ,
                   (match khPingBigNat cycM' with
                    | some cmF => khTraceCycleMask M0 M1 fuel (khPartner M1 nxt) cmF (cur :: nxt :: acc)
                    | none => khTraceCycleMask M0 M1 fuel (khPartner M1 nxt) cycM' (cur :: nxt :: acc)).1.testBit z =
                     khNatMem z (khTraceCycleAux M0 M1 fuel (khPartner M1 nxt) (cur :: nxt :: acc))
          rw [h_ping cycM']
          dsimp only
          apply ih (khPartner M1 nxt) cycM' (cur :: nxt :: acc)
          intro z
          dsimp only [cycM']
          rw [h_lor_eq, h_lor_eq, Nat.testBit_or, Nat.testBit_or,
              h_inv z, h_shift1_test cur z, h_shift1_test nxt z,
              h_mem_cons, h_mem_cons]
          cases Nat.beq z cur <;> cases Nat.beq z nxt <;> cases khNatMem z acc <;> rfl
        · dsimp only [↓reduceIte]
          exact ⟨rfl, h_inv⟩
  have h_cycles_eq : ∀ (M0 M1 : KhMatching),
      khCyclesOfMatchingsFast M0 M1 = khCyclesOfMatchings M0 M1 := by
    intro M0 M1
    unfold khCyclesOfMatchingsFast
    dsimp only
    have h_flat : (fun p : ℕ × ℕ => match p with | (u, v) => [u, v]) =
        (fun p : ℕ × ℕ => [p.1, p.2]) := funext fun ⟨_, _⟩ => rfl
    cases (M0.flatMap (fun p => match p with | (u, v) => [u, v])).all (fun x => Nat.ble x 511) &&
          (M1.flatMap (fun p => match p with | (u, v) => [u, v])).all (fun x => Nat.ble x 511)
    · rfl
    · dsimp only
      let pts := sortNatList (M0.flatMap (fun p => [p.1, p.2]))
      let fuel := pts.length + 1
      let stepCyc : List ℕ × List (List ℕ) → ℕ → List ℕ × List (List ℕ) :=
        fun (vis, acc) p =>
          if khNatMem p vis then (vis, acc)
          else
            let c := sortNatList (khTraceCycleAux M0 M1 fuel p [])
            (vis ++ c, acc ++ [c])
      have h_go : ∀ (ps : List ℕ) (visM : ℕ) (accFast : List (List ℕ)) (vis : List ℕ),
          (∀ z : ℕ, visM.testBit z = khNatMem z vis) →
          khCyclesOfMatchingsFast.go M0 M1 fuel ps visM accFast =
            (ps.foldl stepCyc (vis, accFast.reverse)).2 := by
        intro ps
        induction ps with
        | nil =>
            intro visM accFast vis _
            unfold khCyclesOfMatchingsFast.go
            rfl
        | cons p rest ih =>
            intro visM accFast vis h_vis
            unfold khCyclesOfMatchingsFast.go
            rw [h_bit_test visM p, h_vis p, List.foldl_cons]
            cases hpv : khNatMem p vis
            · have h_sc : stepCyc (vis, accFast.reverse) p =
                  (vis ++ sortNatList (khTraceCycleAux M0 M1 fuel p []),
                   accFast.reverse ++ [sortNatList (khTraceCycleAux M0 M1 fuel p [])]) := by
                simp [stepCyc, hpv]
              rw [h_sc]
              dsimp only
              have hTr := h_trace M0 M1 fuel p 0 [] (fun z => Nat.zero_testBit z)
              rcases hTr_eq : khTraceCycleMask M0 M1 fuel p 0 [] with ⟨cycM, cRaw⟩
              rw [hTr_eq] at hTr
              dsimp only at hTr ⊢
              rw [h_ping (Nat.lor visM cycM)]
              dsimp only
              rw [h_sortSmall_eq cRaw, hTr.1]
              let c := sortNatList (khTraceCycleAux M0 M1 fuel p [])
              have h_vis' : ∀ z : ℕ, (Nat.lor visM cycM).testBit z = khNatMem z (vis ++ c) := by
                intro z
                rw [h_lor_eq, Nat.testBit_or, h_vis z, hTr.2 z, h_mem_append,
                    ← h_perm_mem (h_sort_perm (khTraceCycleAux M0 M1 fuel p [])) z]
              have h_step := ih (Nat.lor visM cycM) (c :: accFast) (vis ++ c) h_vis'
              rw [List.reverse_cons] at h_step
              exact h_step
            · have h_sc : stepCyc (vis, accFast.reverse) p = (vis, accFast.reverse) := by
                simp [stepCyc, hpv]
              rw [h_sc]
              exact ih visM accFast vis h_vis
      have h_pts_eq : sortNatListSmall (M0.flatMap (fun p => match p with | (u, v) => [u, v])) = pts := by
        rw [h_flat, h_sortSmall_eq]
      change (let pts0 := sortNatListSmall (M0.flatMap (fun p => match p with | (u, v) => [u, v]))
              let raw := khCyclesOfMatchingsFast.go M0 M1 (Nat.add pts0.length 1) pts0 0 []
              (khReifyList khForceListNatSpine raw).getD raw) = khCyclesOfMatchings M0 M1
      rw [h_pts_eq]
      dsimp only
      rw [h_rList khForceListNatSpine h_spine, Option.getD_some]
      exact h_go pts 0 [] [] (fun z => Nat.zero_testBit z)

  
  have h_maskIdx_eq : ∀ (cycs : List (List ℕ)) (p : ℕ),
      khCycleIdxFromMasks 0 (khRootMaskIndex cycs) p = khCycleIdxOfPt cycs p := by
    intro cycs p
    let maskOf : List ℕ → ℕ := fun c => c.foldl (fun m x => Nat.lor m (Nat.shiftLeft 1 x)) 0
    have h_rmi : khRootMaskIndex cycs = cycs.map maskOf := by
      dsimp only [khRootMaskIndex]
      have h_map_eq : (fun c : List ℕ => khFoldlOpt khPingBigNat (fun m x => Nat.lor m (Nat.shiftLeft 1 x)) 0 c) =
          maskOf := funext fun c => h_foldlOpt khPingBigNat h_ping _ 0 c
      rw [h_map_eq, h_rList khPingBigNat h_ping, Option.getD_some]
    have h_mask_fold : ∀ (c : List ℕ) (init : ℕ),
        (c.foldl (fun m x => Nat.lor m (Nat.shiftLeft 1 x)) init).testBit p =
          (init.testBit p || khNatMem p c) := by
      intro c
      induction c with
      | nil =>
          intro init
          simp [khNatMem]
      | cons x xs ih =>
          intro init
          simp only [List.foldl_cons]
          rw [ih, h_lor_eq, Nat.testBit_or, h_shift1_test x p, h_mem_cons, Bool.or_assoc]
    have h_mask_bit : ∀ c : List ℕ, (maskOf c).testBit p = khNatMem p c := by
      intro c
      dsimp only [maskOf]
      rw [h_mask_fold c 0, Nat.zero_testBit, Bool.false_or]
    have h_fromMasks : ∀ (cs : List (List ℕ)) (k : ℕ),
        khCycleIdxFromMasks k (cs.map maskOf) p =
          (((List.range cs.length).find? (fun j => khNatMem p (cs.getD j []))).map (· + k)).getD 0 := by
      intro cs
      induction cs with
      | nil =>
          intro k
          rfl
      | cons c rest ih =>
          intro k
          simp only [List.map_cons, khCycleIdxFromMasks, h_bit_test (maskOf c) p, h_mask_bit c,
                     List.length_cons, List.range_succ_eq_map, List.find?_cons]
          change (match khNatMem p c with
                  | true => k
                  | false => khCycleIdxFromMasks (k + 1) (rest.map maskOf) p) =
                 ((match khNatMem p c with
                   | true => some 0
                   | false => List.find? (fun j => khNatMem p ((c :: rest).getD j []))
                                (List.map Nat.succ (List.range rest.length))).map (· + k)).getD 0
          cases khNatMem p c
          · dsimp only
            rw [ih (k + 1), List.find?_map, Option.map_map]
            have h_comp : ((fun j => khNatMem p ((c :: rest).getD j [])) ∘ Nat.succ) =
                (fun j => khNatMem p (rest.getD j [])) := funext fun _ => rfl
            have h_add : ((· + k) ∘ Nat.succ) = (· + (k + 1)) := funext fun j => by dsimp; omega
            rw [h_comp, h_add]
          · simp
    rw [h_rmi, h_fromMasks cycs 0]
    unfold khCycleIdxOfPt
    rcases (List.range cycs.length).find? (fun j => khNatMem p (cycs.getD j [])) with _ | j <;> simp

  
  let byteAt (w v : ℕ) : ℕ := Nat.land (Nat.shiftRight w (Nat.shiftLeft v 3)) 255
  have h_shl3 : ∀ v : ℕ, v <<< 3 = 8 * v := by
    intro v
    rw [Nat.shiftLeft_eq]
    omega
  have h_byteAt_bit : ∀ (w v j : ℕ),
      (byteAt w v).testBit j = (w.testBit (8 * v + j) && decide (j < 8)) := by
    intro w v j
    change ((w >>> (v <<< 3)) &&& (2 ^ 8 - 1)).testBit j = _
    rw [h_shl3, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  have h_mask32 : khMaskAllBytes32 = 2 ^ 256 - 1 := by decide
  have h_byte_or : ∀ (acc idx val q : ℕ),
      val < 256 → byteAt acc idx = 0 →
      byteAt (Nat.lor acc (Nat.shiftLeft (Nat.land val 255) (Nat.shiftLeft idx 3))) q =
        if q = idx then val else byteAt acc q := by
    intro acc idx val q hval hacc0
    apply Nat.eq_of_testBit_eq
    intro j
    rw [h_byteAt_bit]
    by_cases hj : j < 8
    · have hj_t : decide (j < 8) = true := decide_eq_true hj
      rw [hj_t, Bool.and_true]
      change (acc ||| ((val &&& (2 ^ 8 - 1)) <<< (idx <<< 3))).testBit (8 * q + j) = _
      rw [h_shl3, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hq : q = idx
      · subst hq
        simp only [↓reduceIte]
        have h_acc_bit : acc.testBit (8 * q + j) = false := by
          have hb := congrArg (fun x => x.testBit j) hacc0
          rw [h_byteAt_bit, hj_t, Bool.and_true, Nat.zero_testBit] at hb
          exact hb
        have h_ge : decide (8 * q + j ≥ 8 * q) = true := decide_eq_true (by omega)
        have h_sub : 8 * q + j - 8 * q = j := by omega
        rw [h_acc_bit, Bool.false_or, h_ge, Bool.true_and, h_sub, hj_t, Bool.and_true]
      · simp only [hq, ↓reduceIte, h_byteAt_bit, hj_t, Bool.and_true]
        by_cases hql : q < idx
        · have h_nge : decide (8 * q + j ≥ 8 * idx) = false := decide_eq_false (by omega)
          rw [h_nge, Bool.false_and, Bool.or_false]
        · have h_nlt : decide (8 * q + j - 8 * idx < 8) = false := decide_eq_false (by omega)
          rw [h_nlt, Bool.and_false, Bool.and_false, Bool.or_false]
    · have hj_f : decide (j < 8) = false := decide_eq_false hj
      rw [hj_f, Bool.and_false]
      split_ifs with hq
      · symm
        apply Nat.testBit_lt_two_pow
        calc val < 2 ^ 8 := hval
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      · rw [h_byteAt_bit, hj_f, Bool.and_false]
  have h_byte_set : ∀ (w rx ry u : ℕ),
      rx < 32 → ry < 256 → u < 32 →
      let sh := Nat.shiftLeft rx 3
      let cleared := Nat.land w (Nat.xor khMaskAllBytes32 (Nat.shiftLeft 255 sh))
      let res := Nat.lor cleared (Nat.shiftLeft (Nat.land ry 255) sh)
      byteAt res u = if u = rx then ry else byteAt w u := by
    intro w rx ry u hrx hry hu
    dsimp only
    apply Nat.eq_of_testBit_eq
    intro j
    rw [h_byteAt_bit]
    by_cases hj : j < 8
    · have hj_t : decide (j < 8) = true := decide_eq_true hj
      rw [hj_t, Bool.and_true]
      change ((w &&& (khMaskAllBytes32 ^^^ ((2 ^ 8 - 1) <<< (rx <<< 3)))) |||
              ((ry &&& (2 ^ 8 - 1)) <<< (rx <<< 3))).testBit (8 * u + j) = _
      rw [h_mask32, h_shl3, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
          Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
          Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      have hk256 : decide (8 * u + j < 256) = true := decide_eq_true (by omega)
      rw [hk256]
      by_cases hur : u = rx
      · subst hur
        simp only [↓reduceIte]
        have h_ge : decide (8 * u + j ≥ 8 * u) = true := decide_eq_true (by omega)
        have h_sub : 8 * u + j - 8 * u = j := by omega
        rw [h_ge, h_sub, hj_t]
        simp
      · simp only [hur, ↓reduceIte, h_byteAt_bit, hj_t, Bool.and_true]
        by_cases hul : u < rx
        · have h_nge : decide (8 * u + j ≥ 8 * rx) = false := decide_eq_false (by omega)
          rw [h_nge]
          simp
        · have h_nlt : decide (8 * u + j - 8 * rx < 8) = false := decide_eq_false (by omega)
          rw [h_nlt]
          simp
    · have hj_f : decide (j < 8) = false := decide_eq_false hj
      rw [hj_f, Bool.and_false]
      split_ifs with hur
      · symm
        apply Nat.testBit_lt_two_pow
        calc ry < 2 ^ 8 := hry
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      · rw [h_byteAt_bit, hj_f, Bool.and_false]

  have h_uf_sim : ∀ (nVerts : ℕ) (pairs : List (ℕ × ℕ)),
      (∀ p ∈ pairs, p.1 < nVerts ∧ p.2 < nVerts) →
      let par := pairs.foldl (fun p e => khUfUnion p e.1 e.2) (List.range nVerts)
      let vRoot := (List.range nVerts).map (fun v => khUfFindAux par nVerts v)
      (∀ u < nVerts, vRoot.getD (vRoot.getD u 0) 0 = vRoot.getD u 0) ∧
      (nVerts ≤ 32 →
        let parW := pairs.foldl (fun w e => khUfUnionByte w nVerts e.1 e.2) khInitParByte32
        let vRootW := khBuildVRootByte nVerts 0 parW 0
        ∀ v < nVerts,
          byteAt vRootW v = vRoot.getD v 0 ∧ byteAt vRootW v = vRoot.getD v v) := by
    intro nVerts pairs hPairs par vRoot
    have h_vRoot_get : ∀ v < nVerts, ∀ d : ℕ, vRoot.getD v d = khUfFindAux par nVerts v := by
      intro v hv d
      dsimp only [vRoot]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
      rfl
    refine ⟨?_, ?_⟩
    · intro u hu
      have ⟨hr_lt, hr_idem, _⟩ := hUF nVerts pairs hPairs u hu
      change vRoot.getD (vRoot.getD u 0) 0 = vRoot.getD u 0
      rw [h_vRoot_get u hu 0, h_vRoot_get (khUfFindAux par nVerts u) hr_lt 0]
      exact hr_idem
    · intro hn32 parW vRootW
      let Coupled (w : ℕ) (p : List ℕ) : Prop :=
        p.length = nVerts ∧ ∀ v < nVerts, p.getD v v < nVerts ∧ byteAt w v = p.getD v v
      have h_find_eq : ∀ {w : ℕ} {p : List ℕ}, Coupled w p →
          ∀ (fuel x : ℕ), x < nVerts →
            khUfFindByte w fuel x = khUfFindAux p fuel x ∧ khUfFindAux p fuel x < nVerts := by
        intro w p hC fuel
        induction fuel with
        | zero =>
            intro x hx
            exact ⟨rfl, hx⟩
        | succ fuel ih =>
            intro x hx
            unfold khUfFindByte khUfFindAux
            have ⟨hpx_lt, hpx_eq⟩ := hC.2 x hx
            change (let px := byteAt w x
                    match Nat.beq px x with
                    | true => x
                    | false => khUfFindByte w fuel px) =
                   (let px := p.getD x x
                    if Nat.beq px x then x else khUfFindAux p fuel px) ∧ _
            rw [hpx_eq]
            dsimp only
            cases Nat.beq (p.getD x x) x
            · dsimp only [Bool.false_eq_true, ↓reduceIte]
              exact ih (p.getD x x) hpx_lt
            · dsimp only [↓reduceIte]
              exact ⟨rfl, hx⟩
      have h_union_coupled : ∀ {w : ℕ} {p : List ℕ}, Coupled w p →
          ∀ {x y : ℕ}, x < nVerts → y < nVerts →
            Coupled (khUfUnionByte w nVerts x y) (khUfUnion p x y) := by
        intro w p hC x y hx hy
        dsimp only [khUfUnionByte, khUfUnion]
        rw [hC.1]
        have ⟨hfx, hrx⟩ := h_find_eq hC nVerts x hx
        have ⟨hfy, hry⟩ := h_find_eq hC nVerts y hy
        rw [hfx, hfy]
        cases Nat.beq (khUfFindAux p nVerts x) (khUfFindAux p nVerts y)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [h_ping, Option.getD_some]
          refine ⟨by rw [List.length_set, hC.1], ?_⟩
          intro u hu
          have h_set_byte := h_byte_set w (khUfFindAux p nVerts x) (khUfFindAux p nVerts y) u
            (by omega) (by omega) (by omega)
          dsimp only at h_set_byte
          rw [h_set_byte, List.getD_eq_getElem?_getD, List.getElem?_set, hC.1]
          by_cases hru : khUfFindAux p nVerts x = u
          · subst hru
            simp [hrx, hry]
          · have hur : u ≠ khUfFindAux p nVerts x := Ne.symm hru
            simp only [hru, hur, ↓reduceIte, ← List.getD_eq_getElem?_getD]
            exact hC.2 u hu
        · simp only [↓reduceIte]
          exact hC
      have h_init_coupled : Coupled khInitParByte32 (List.range nVerts) := by
        refine ⟨List.length_range, ?_⟩
        intro v hv
        have h_rng : (List.range nVerts).getD v v = v := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_range hv]
          rfl
        rw [h_rng]
        refine ⟨hv, ?_⟩
        have hv32 : v < 32 := by omega
        dsimp only [byteAt]
        interval_cases v <;> decide
      have h_fold_coupled : ∀ (ps : List (ℕ × ℕ)) (w : ℕ) (p : List ℕ),
          (∀ e ∈ ps, e.1 < nVerts ∧ e.2 < nVerts) →
          Coupled w p →
          Coupled (ps.foldl (fun w' e => khUfUnionByte w' nVerts e.1 e.2) w)
                  (ps.foldl (fun p' e => khUfUnion p' e.1 e.2) p) := by
        intro ps
        induction ps with
        | nil =>
            intro w p _ hC
            exact hC
        | cons e rest ih =>
            intro w p hps hC
            simp only [List.foldl_cons]
            have ⟨he1, he2⟩ := hps e List.mem_cons_self
            exact ih _ _ (fun q hq => hps q (List.mem_cons_of_mem e hq))
              (h_union_coupled hC he1 he2)
      have hC_par : Coupled parW par :=
        h_fold_coupled pairs khInitParByte32 (List.range nVerts) hPairs h_init_coupled
      have h_build : ∀ (rem v acc : ℕ),
          v + rem = nVerts →
          (∀ u < nVerts, byteAt acc u = if u < v then khUfFindAux par nVerts u else 0) →
          ∀ u < nVerts, byteAt (khBuildVRootByte rem v parW acc) u = khUfFindAux par nVerts u := by
        intro rem
        induction rem with
        | zero =>
            intro v acc hvr hacc u hu
            unfold khBuildVRootByte
            rw [h_ping acc, Option.getD_some, hacc u hu]
            have huv : u < v := by omega
            simp [huv]
        | succ rem ih =>
            intro v acc hvr hacc u hu
            unfold khBuildVRootByte
            have hv_lt : v < nVerts := by omega
            have hnV : Nat.add v (Nat.add rem 1) = nVerts := by change v + (rem + 1) = nVerts; omega
            rw [hnV]
            dsimp only
            have ⟨hfv, hrv_lt⟩ := h_find_eq hC_par nVerts v hv_lt
            rw [hfv]
            let rv := khUfFindAux par nVerts v
            let acc' := Nat.lor acc (Nat.shiftLeft (Nat.land rv 255) (Nat.shiftLeft v 3))
            change byteAt
              (match khPingBigNat acc', khReifyNat (Nat.add v 1) with
               | some aF, some v' => khBuildVRootByte rem v' parW aF
               | _, _ => acc') u = khUfFindAux par nVerts u
            rw [h_ping acc', h_rNat (Nat.add v 1)]
            dsimp only
            refine ih (v + 1) acc' (by omega) ?_ u hu
            intro q hq
            have h_av : byteAt acc v = 0 := by
              rw [hacc v hv_lt]
              simp
            have h_or := h_byte_or acc v rv q (by omega) h_av
            rw [h_or, hacc q hq]
            by_cases hqv : q = v
            · subst hqv
              simp [rv]
            · have h_iff : (q < v) ↔ (q < v + 1) := by omega
              simp [hqv, h_iff]
      have h_zero_byte : ∀ u < nVerts, byteAt 0 u = if u < 0 then khUfFindAux par nVerts u else 0 := by
        intro u _
        simp only [Nat.not_lt_zero, ↓reduceIte]
        apply Nat.eq_of_testBit_eq
        intro j
        rw [h_byteAt_bit, Nat.zero_testBit, Nat.zero_testBit, Bool.false_and]
      intro v hv
      have h_vw := h_build nVerts 0 0 (Nat.zero_add nVerts) h_zero_byte v hv
      exact ⟨by rw [h_vw, h_vRoot_get v hv 0], by rw [h_vw, h_vRoot_get v hv v]⟩

  
  have h_cycIdxFast : ∀ (cycs : List (List ℕ)) (b : ℕ),
      khCycleIdxOfPtFast cycs b = khCycleIdxOfPt cycs b := by
    intro cycs b
    unfold khCycleIdxOfPtFast khCycleIdxOfPt
    have hpred : (fun i => khNatMemFast b (cycs.getD i [])) =
        (fun i => khNatMem b (cycs.getD i [])) := funext fun i => h_memFast b (cycs.getD i [])
    rw [hpred]
  have h_ufFindFast : ∀ (parent : List ℕ) (fuel x : ℕ),
      khUfFindFast parent fuel x = khUfFindAux parent fuel x := by
    intro parent fuel
    induction fuel with
    | zero => intro x; rfl
    | succ fuel ih =>
        intro x
        dsimp only [khUfFindFast, khUfFindAux]
        cases Nat.beq (parent.getD x x) x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (parent.getD x x)
        · simp only [↓reduceIte]
  have h_ufUnionFast : ∀ (parent : List ℕ) (x y : ℕ),
      khUfUnionFast parent x y = khUfUnion parent x y := by
    intro parent x y
    dsimp only [khUfUnionFast, khUfUnion]
    rw [h_ufFindFast, h_ufFindFast]
    cases Nat.beq (khUfFindAux parent parent.length x) (khUfFindAux parent parent.length y) <;> simp
  have h_sumFast : ∀ xs : List ℕ, khSumNatListFast xs = khSumNatList xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        unfold khSumNatListFast khSumNatList
        rw [ih]
        rfl
  have h_sum_fmap : ∀ (xs : List ℕ) (P : ℕ → Bool),
      khSumNatList (xs.filterMap (fun i => if P i then some 1 else none)) = (xs.filter P).length := by
    intro xs P
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases P x
        · exact ih
        · simp only [↓reduceIte, khSumNatList, List.length_cons, ih]
          omega
  have h_blt_ble : ∀ a b : ℕ, Nat.blt a b = !Nat.ble b a := by
    intro a b
    rw [Bool.eq_iff_iff, Bool.not_eq_true', Nat.blt_eq, h_ble_f]

  refine ⟨h_cycles_eq, ?_⟩
  intro B mA0 maskA mA1 mFixed
  dsimp only [khClosedPairBlockFast, khClosedPairBlock]
  rw [h_cycles_eq mA0 mFixed, h_cycles_eq mA1 mFixed, h_cycles_eq mA0 mA1]
  set cBot := khCyclesOfMatchings mA0 mFixed
  set cTop := khCyclesOfMatchings mA1 mFixed
  set cA := khCyclesOfMatchings mA0 mA1
  set nA := cA.length
  set nF := mFixed.length
  set nBot := cBot.length
  set nTop := cTop.length
  simp only [h_add_eq, h_sub_eq, h_mul_eq, h_land_eq, h_shl_eq, h_shr_eq]
  have h_nV : (nA + nF) + (nBot + nTop) = nA + nF + nBot + nTop := by omega
  rw [h_nV]
  set nVerts := nA + nF + nBot + nTop
  set fixIdxOf : ℕ → ℕ := fun b =>
    nA + (((List.range nF).find? (fun i =>
      Nat.beq (mFixed.getD i (0, 0)).1 b || Nat.beq (mFixed.getD i (0, 0)).2 b)).getD 0)
  let pairs1 : List (ℕ × ℕ) := B.map (fun b => (khCycleIdxOfPt cA b, fixIdxOf b))
  let pairs2 : List (ℕ × ℕ) := (List.range nBot).flatMap (fun i =>
    (cBot.getD i []).map (fun b => (nA + nF + i, khCycleIdxOfPt cA b)))
  let pairs3 : List (ℕ × ℕ) := (List.range nTop).flatMap (fun j =>
    (cTop.getD j []).map (fun b => (nA + nF + nBot + j, khCycleIdxOfPt cA b)))
  let allPairs : List (ℕ × ℕ) := pairs1 ++ pairs2 ++ pairs3

  have h_fold_allPairs : ∀ {α : Type} (U : α → ℕ → ℕ → α) (init : α),
      (List.range nTop).foldl (fun p j =>
        (cTop.getD j []).foldl (fun p' b => U p' (nA + nF + nBot + j) (khCycleIdxOfPt cA b)) p)
        ((List.range nBot).foldl (fun p i =>
          (cBot.getD i []).foldl (fun p' b => U p' (nA + nF + i) (khCycleIdxOfPt cA b)) p)
          (B.foldl (fun p b => U p (khCycleIdxOfPt cA b) (fixIdxOf b)) init)) =
      allPairs.foldl (fun acc e => U acc e.1 e.2) init := by
    intro α U init
    dsimp only [allPairs, pairs1, pairs2, pairs3]
    rw [List.foldl_append, List.foldl_append,
        List.foldl_map, List.foldl_flatMap, List.foldl_flatMap]
    have hs2 : (fun acc i => List.foldl (fun a (e : ℕ × ℕ) => U a e.1 e.2) acc
          ((cBot.getD i []).map (fun b => (nA + nF + i, khCycleIdxOfPt cA b)))) =
        (fun p i => (cBot.getD i []).foldl (fun p' b => U p' (nA + nF + i) (khCycleIdxOfPt cA b)) p) := by
      funext acc i; rw [List.foldl_map]
    have hs3 : (fun acc j => List.foldl (fun a (e : ℕ × ℕ) => U a e.1 e.2) acc
          ((cTop.getD j []).map (fun b => (nA + nF + nBot + j, khCycleIdxOfPt cA b)))) =
        (fun p j => (cTop.getD j []).foldl (fun p' b => U p' (nA + nF + nBot + j) (khCycleIdxOfPt cA b)) p) := by
      funext acc j; rw [List.foldl_map]
    rw [hs2, hs3]

  have h_cycIdx_lt : ∀ (cs : List (List ℕ)) (b : ℕ),
      1 ≤ nVerts → cs.length ≤ nVerts → khCycleIdxOfPt cs b < nVerts := by
    intro cs b hnV hlen
    unfold khCycleIdxOfPt
    rcases hf : (List.range cs.length).find? (fun i => khNatMem b (cs.getD i [])) with _ | i
    · dsimp only [Option.getD_none]; omega
    · dsimp only [Option.getD_some]
      have hi : i < cs.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      omega

  have h_nBot_pos_of_nA_pos : 1 ≤ nA → 1 ≤ nBot := by
    intro hnA
    have h_acc_le : ∀ (M1 : KhMatching) (fuel : ℕ) (ps vis : List ℕ) (acc : List (List ℕ)),
        acc.length ≤ (ps.foldl (fun (v, a) p =>
          if khNatMem p v then (v, a)
          else
            let c := sortNatList (khTraceCycleAux mA0 M1 fuel p [])
            (v ++ c, a ++ [c])) (vis, acc)).2.length := by
      intro M1 fuel ps
      induction ps with
      | nil => intro vis acc; exact le_refl _
      | cons p rest ih =>
          intro vis acc
          simp only [List.foldl_cons]
          cases khNatMem p vis
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact le_trans (by simp) (ih _ _)
          · simp only [↓reduceIte]
            exact ih vis acc
    dsimp only [nA, cA, nBot, cBot] at hnA ⊢
    unfold khCyclesOfMatchings at hnA ⊢
    rcases hpts : sortNatList (mA0.flatMap (fun p => [p.1, p.2])) with _ | ⟨p0, ps⟩
    · simp only [hpts, List.foldl_nil, List.length_nil] at hnA
      omega
    · simp only [hpts, List.foldl_cons]
      have hm0 : khNatMem p0 [] = false := rfl
      rw [hm0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hle := h_acc_le mFixed ((p0 :: ps).length + 1) ps
        ([] ++ sortNatList (khTraceCycleAux mA0 mFixed ((p0 :: ps).length + 1) p0 []))
        [sortNatList (khTraceCycleAux mA0 mFixed ((p0 :: ps).length + 1) p0 [])]
      simpa using hle

  have h_fix_lt : 1 ≤ nVerts → ∀ b : ℕ, fixIdxOf b < nVerts := by
    intro hnV b
    dsimp only [fixIdxOf]
    rcases hf : (List.range nF).find? (fun i =>
        Nat.beq (mFixed.getD i (0, 0)).1 b || Nat.beq (mFixed.getD i (0, 0)).2 b) with _ | i
    · dsimp only [Option.getD_none, Nat.add_zero]
      by_cases hnF : 1 ≤ nF
      · omega
      · by_cases hnA : 1 ≤ nA
        · have hnB := h_nBot_pos_of_nA_pos hnA
          omega
        · omega
    · dsimp only [Option.getD_some]
      have hi : i < nF := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      omega

  have h_bounds : 1 ≤ nVerts → ∀ p ∈ allPairs, p.1 < nVerts ∧ p.2 < nVerts := by
    intro hnV p hp
    dsimp only [allPairs, pairs1, pairs2, pairs3] at hp
    rw [List.mem_append, List.mem_append] at hp
    rcases hp with (hp1 | hp2) | hp3
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp1
      exact ⟨h_cycIdx_lt cA b hnV (by omega), h_fix_lt hnV b⟩
    · obtain ⟨i, hi, hp2'⟩ := List.mem_flatMap.mp hp2
      have hi_lt : i < nBot := List.mem_range.mp hi
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp2'
      exact ⟨by omega, h_cycIdx_lt cA b hnV (by omega)⟩
    · obtain ⟨j, hj, hp3'⟩ := List.mem_flatMap.mp hp3
      have hj_lt : j < nTop := List.mem_range.mp hj
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp3'
      exact ⟨by omega, h_cycIdx_lt cA b hnV (by omega)⟩

  have h_rfTriples : ∀ xs : List (ℕ × ℕ × ℕ),
      khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat)) xs = some xs :=
    h_rList _ (h_rPair khReifyNat _ h_rNat (h_rPair khReifyNat khReifyNat h_rNat h_rNat))

  cases hGuard : Nat.ble nVerts 30 && Nat.ble 1 nA && Nat.ble 1 nF && B.all (fun x => Nat.ble x 511)
  · 
    dsimp only
    have h_rfPar : ∀ xs : List ℕ, khReifyList khReifyNat xs = some xs :=
      h_rList khReifyNat h_rNat
    rw [h_foldlOpt (khReifyList khReifyNat) h_rfPar,
        h_foldlOpt (khReifyList khReifyNat) h_rfPar,
        h_foldlOpt (khReifyList khReifyNat) h_rfPar,
        h_foldlOpt _ h_rfTriples]
    have h_f1 : (fun p b => khUfUnionFast p (khCycleIdxOfPtFast cA b)
          (nA + (((List.range nF).find? (fun i =>
            Nat.beq (mFixed.getD i (0, 0)).1 b || Nat.beq (mFixed.getD i (0, 0)).2 b)).getD 0))) =
        (fun p b => khUfUnion p (khCycleIdxOfPt cA b) (fixIdxOf b)) := by
      funext p b; rw [h_ufUnionFast, h_cycIdxFast]
    have h_f2 : (fun p i => khFoldlOpt (khReifyList khReifyNat)
          (fun p' b => khUfUnionFast p' (nA + nF + i) (khCycleIdxOfPtFast cA b)) p (cBot.getD i [])) =
        (fun p i => (cBot.getD i []).foldl
          (fun p' b => khUfUnion p' (nA + nF + i) (khCycleIdxOfPt cA b)) p) := by
      funext p i
      rw [h_foldlOpt (khReifyList khReifyNat) h_rfPar]
      congr 1; funext p' b; rw [h_ufUnionFast, h_cycIdxFast]
    have h_f3 : (fun p j => khFoldlOpt (khReifyList khReifyNat)
          (fun p' b => khUfUnionFast p' (nA + nF + nBot + j) (khCycleIdxOfPtFast cA b)) p (cTop.getD j [])) =
        (fun p j => (cTop.getD j []).foldl
          (fun p' b => khUfUnion p' (nA + nF + nBot + j) (khCycleIdxOfPt cA b)) p) := by
      funext p j
      rw [h_foldlOpt (khReifyList khReifyNat) h_rfPar]
      congr 1; funext p' b; rw [h_ufUnionFast, h_cycIdxFast]
    have h_fRef1 : (fun p b => khUfUnion p (khCycleIdxOfPt cA b)
          (nA + (((List.range nF).find? (fun i =>
            Nat.beq (mFixed.getD i (0, 0)).1 b || Nat.beq (mFixed.getD i (0, 0)).2 b)).getD 0))) =
        (fun p b => khUfUnion p (khCycleIdxOfPt cA b) (fixIdxOf b)) := rfl
    rw [h_f1, h_f2, h_f3, h_fRef1]
    have h_par3 := h_fold_allPairs khUfUnion (List.range nVerts)
    rw [h_par3]
    set par3 := List.foldl (fun acc e => khUfUnion acc e.1 e.2) (List.range nVerts) allPairs
    have h_vRoot_fn : (fun v => khUfFindFast par3 nVerts v) = (fun v => khUfFindAux par3 nVerts v) :=
      funext fun v => h_ufFindFast par3 nVerts v
    rw [h_vRoot_fn]
    set vRoot := List.map (fun v => khUfFindAux par3 nVerts v) (List.range nVerts)
    have h_edges_eq : List.map (fun b => vRoot.getD (khCycleIdxOfPtFast cA b) 0) B =
        List.map (fun b => vRoot.getD (khCycleIdxOfPt cA b) 0) B := by
      congr 1; funext b; rw [h_cycIdxFast]
    rw [h_edges_eq]
    by_cases hnV0 : nVerts = 0
    · have h_rng0 : List.range nVerts = [] := by rw [hnV0]; rfl
      simp [h_rng0]
    · have hnV_pos : 1 ≤ nVerts := by omega
      have h_idem := (h_uf_sim nVerts allPairs (h_bounds hnV_pos)).1
      set edgeRoots := List.map (fun b => vRoot.getD (khCycleIdxOfPt cA b) 0) B
      have h_ecnt_eq : ∀ r : ℕ,
          (List.filter (fun e => Nat.beq (vRoot.getD e 0) r) edgeRoots).length =
            (List.filter (Nat.beq r) edgeRoots).length := by
        intro r
        congr 1
        apply List.filter_congr
        intro e he
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
        have h_idx : khCycleIdxOfPt cA b < nVerts := h_cycIdx_lt cA b hnV_pos (by omega)
        rw [h_idem (khCycleIdxOfPt cA b) h_idx, Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, eq_comm]
      congr 1
      funext entries r
      cases entries.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h_ecnt_eq r, h_blt_ble]
        cases Nat.ble ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
                (2 + (edgeRoots.filter (Nat.beq r)).length)
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases Nat.beq (((2 + (edgeRoots.filter (Nat.beq r)).length -
              ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length) &&& 1)) 0
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h_tbf : khTestBitFast = khTestBit := rfl
            rw [h_tbf, h_sum_fmap (List.range nA) (fun i => Nat.beq (vRoot.getD i 0) r && khTestBit maskA i)]
            set baseD := ((List.range nA).filter (fun i => Nat.beq (vRoot.getD i 0) r && khTestBit maskA i)).length +
              ((2 + (edgeRoots.filter (Nat.beq r)).length -
                ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length) >>> 1)
            cases Nat.ble 2 baseD
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [h_sumFast]
              cases Nat.beq baseD 1
              · dsimp only
                simp only [Bool.false_eq_true, ↓reduceIte]
                set ch2 := List.map (fun i =>
                    (khSumNatList (List.map (fun i => 1 <<< i)
                      (List.filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r) (List.range nBot))) - (1 <<< i),
                     0,
                     1 <<< ((2 + (edgeRoots.filter (Nat.beq r)).length -
                       ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length) >>> 1)))
                    (List.filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r) (List.range nBot)) ++
                  List.map (fun j =>
                    (khSumNatList (List.map (fun i => 1 <<< i)
                      (List.filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r) (List.range nBot))),
                     1 <<< j,
                     1 <<< ((2 + (edgeRoots.filter (Nat.beq r)).length -
                       ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length) >>> 1)))
                    (List.filter (fun j => Nat.beq (vRoot.getD (nA + nF + nBot + j) 0) r) (List.range nTop))
                cases ch2.isEmpty <;> simp
              · simp
            · simp
      · simp
  · 
    dsimp only
    have hGuard' : ((Nat.ble nVerts 30 = true ∧ Nat.ble 1 nA = true) ∧ Nat.ble 1 nF = true) ∧
        B.all (fun x => Nat.ble x 511) = true := by
      simpa only [Bool.and_eq_true] using hGuard
    obtain ⟨⟨⟨hb30, hbA⟩, _⟩, _⟩ := hGuard'
    have hn30 : nVerts ≤ 30 := (h_ble_t nVerts 30).mp hb30
    have hnA1 : 1 ≤ nA := (h_ble_t 1 nA).mp hbA
    have hnV_pos : 1 ≤ nVerts := by omega
    have hn32 : nVerts ≤ 32 := by omega
    rw [h_foldlOpt khPingBigNat h_ping,
        h_foldlOpt khPingBigNat h_ping,
        h_foldlOpt khPingBigNat h_ping,
        h_foldlOpt _ h_rfTriples]
    have h_b1 : (fun p b => khUfUnionByte p nVerts (khCycleIdxFromMasks 0 (khRootMaskIndex cA) b)
          (nA + (((List.range nF).find? (fun i =>
            Nat.beq (mFixed.getD i (0, 0)).1 b || Nat.beq (mFixed.getD i (0, 0)).2 b)).getD 0))) =
        (fun p b => khUfUnionByte p nVerts (khCycleIdxOfPt cA b) (fixIdxOf b)) := by
      funext p b; rw [h_maskIdx_eq cA b]
    have h_b2 : (fun p i => khFoldlOpt khPingBigNat
          (fun p' b => khUfUnionByte p' nVerts (nA + nF + i)
            (khCycleIdxFromMasks 0 (khRootMaskIndex cA) b)) p (cBot.getD i [])) =
        (fun p i => (cBot.getD i []).foldl
          (fun p' b => khUfUnionByte p' nVerts (nA + nF + i) (khCycleIdxOfPt cA b)) p) := by
      funext p i
      rw [h_foldlOpt khPingBigNat h_ping]
      congr 1; funext p' b; rw [h_maskIdx_eq cA b]
    have h_b3 : (fun p j => khFoldlOpt khPingBigNat
          (fun p' b => khUfUnionByte p' nVerts (nA + nF + nBot + j)
            (khCycleIdxFromMasks 0 (khRootMaskIndex cA) b)) p (cTop.getD j [])) =
        (fun p j => (cTop.getD j []).foldl
          (fun p' b => khUfUnionByte p' nVerts (nA + nF + nBot + j) (khCycleIdxOfPt cA b)) p) := by
      funext p j
      rw [h_foldlOpt khPingBigNat h_ping]
      congr 1; funext p' b; rw [h_maskIdx_eq cA b]
    have h_bRef1 : (fun p b => khUfUnion p (khCycleIdxOfPt cA b)
          (nA + (((List.range nF).find? (fun i =>
            Nat.beq (mFixed.getD i (0, 0)).1 b || Nat.beq (mFixed.getD i (0, 0)).2 b)).getD 0))) =
        (fun p b => khUfUnion p (khCycleIdxOfPt cA b) (fixIdxOf b)) := rfl
    rw [h_b1, h_b2, h_b3, h_bRef1]
    have h_parW := h_fold_allPairs (fun w x y => khUfUnionByte w nVerts x y) khInitParByte32
    have h_parL := h_fold_allPairs khUfUnion (List.range nVerts)
    rw [h_parW, h_parL]
    set parW := List.foldl (fun acc e => khUfUnionByte acc nVerts e.1 e.2) khInitParByte32 allPairs
    set parL := List.foldl (fun acc e => khUfUnion acc e.1 e.2) (List.range nVerts) allPairs
    set vRootW := khBuildVRootByte nVerts 0 parW 0
    set vRoot := List.map (fun v => khUfFindAux parL nVerts v) (List.range nVerts)
    have h_getRoot := (h_uf_sim nVerts allPairs (h_bounds hnV_pos)).2 hn32
    have h_gr1 : ∀ v < nVerts, ((vRootW >>> (v <<< 3)) &&& 255) = vRoot.getD v 0 :=
      fun v hv => (h_getRoot v hv).1
    have h_gr2 : ∀ v < nVerts, ((vRootW >>> (v <<< 3)) &&& 255) = vRoot.getD v v :=
      fun v hv => (h_getRoot v hv).2
    have h_roots_eq : List.filter (fun r => Nat.beq ((vRootW >>> (r <<< 3)) &&& 255) r) (List.range nVerts) =
        List.filter (fun r => Nat.beq (vRoot.getD r r) r) (List.range nVerts) := by
      apply List.filter_congr
      intro r hr
      rw [h_gr2 r (List.mem_range.mp hr)]
    have h_edgeRoots_eq : List.map (fun b => (vRootW >>> ((khCycleIdxFromMasks 0 (khRootMaskIndex cA) b) <<< 3)) &&& 255) B =
        List.map (fun b => vRoot.getD (khCycleIdxOfPt cA b) 0) B := by
      apply List.map_congr_left
      intro b _
      rw [h_maskIdx_eq cA b, h_gr1 (khCycleIdxOfPt cA b) (h_cycIdx_lt cA b hnV_pos (by omega))]
    rw [h_roots_eq, h_edgeRoots_eq]
    set edgeRoots := List.map (fun b => vRoot.getD (khCycleIdxOfPt cA b) 0) B
    congr 1
    funext entries r
    cases entries.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h_vCnt_eq : (List.filter (fun v => Nat.beq ((vRootW >>> (v <<< 3)) &&& 255) r) (List.range nVerts)).length =
          (List.filter (fun v => Nat.beq (vRoot.getD v 0) r) (List.range nVerts)).length := by
        congr 1
        apply List.filter_congr
        intro v hv
        rw [h_gr1 v (List.mem_range.mp hv)]
      have h_aDots_eq : (List.filter (fun i =>
            Nat.beq ((vRootW >>> (i <<< 3)) &&& 255) r && khTestBitFast maskA i) (List.range nA)).length =
          khSumNatList (List.filterMap (fun i =>
            if Nat.beq (vRoot.getD i 0) r && khTestBit maskA i then some 1 else none) (List.range nA)) := by
        rw [h_sum_fmap]
        congr 1
        apply List.filter_congr
        intro i hi
        have hi_lt : i < nVerts := by have := List.mem_range.mp hi; omega
        rw [h_gr1 i hi_lt]
        rfl
      have h_caps_eq : List.filter (fun i => Nat.beq ((vRootW >>> ((nA + nF + i) <<< 3)) &&& 255) r) (List.range nBot) =
          List.filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r) (List.range nBot) := by
        apply List.filter_congr
        intro i hi
        have hi_lt : nA + nF + i < nVerts := by have := List.mem_range.mp hi; omega
        rw [h_gr1 (nA + nF + i) hi_lt]
      have h_cups_eq : List.filter (fun j => Nat.beq ((vRootW >>> ((nA + nF + nBot + j) <<< 3)) &&& 255) r) (List.range nTop) =
          List.filter (fun j => Nat.beq (vRoot.getD (nA + nF + nBot + j) 0) r) (List.range nTop) := by
        apply List.filter_congr
        intro j hj
        have hj_lt : nA + nF + nBot + j < nVerts := by have := List.mem_range.mp hj; omega
        rw [h_gr1 (nA + nF + nBot + j) hj_lt]
      rw [h_vCnt_eq, h_blt_ble]
      cases Nat.ble ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
              (2 + (edgeRoots.filter (Nat.beq r)).length)
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases Nat.beq (((2 + (edgeRoots.filter (Nat.beq r)).length -
            ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length) &&& 1)) 0
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [h_aDots_eq, h_caps_eq, h_cups_eq, h_sumFast]
          set baseD := khSumNatList (List.filterMap (fun i =>
              if Nat.beq (vRoot.getD i 0) r && khTestBit maskA i then some 1 else none) (List.range nA)) +
            ((2 + (edgeRoots.filter (Nat.beq r)).length -
              ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length) >>> 1)
          cases Nat.ble 2 baseD
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases Nat.beq baseD 1
            · dsimp only
              simp only [Bool.false_eq_true, ↓reduceIte]
              set ch1 := List.map (fun i =>
                  (khSumNatList (List.map (fun i => 1 <<< i)
                    (List.filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r) (List.range nBot))) - (1 <<< i),
                   0,
                   1 <<< ((2 + (edgeRoots.filter (Nat.beq r)).length -
                     ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length) >>> 1)))
                  (List.filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r) (List.range nBot)) ++
                List.map (fun j =>
                  (khSumNatList (List.map (fun i => 1 <<< i)
                    (List.filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r) (List.range nBot))),
                   1 <<< j,
                   1 <<< ((2 + (edgeRoots.filter (Nat.beq r)).length -
                     ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length) >>> 1)))
                  (List.filter (fun j => Nat.beq (vRoot.getD (nA + nF + nBot + j) 0) r) (List.range nTop))
              cases ch1.isEmpty <;> simp
            · simp
          · simp
    · simp


theorem kh_lazy_pair_foundations_spec : TrieAndFracSpec → KhLazyPairFoundations :=
by
  intro hTF
  have hCanEmpty : ∀ {α : Type}, IsCanonicalTrie (.empty : KhNatTrie α) := hTF.1
  have hCanSet : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α),
      IsCanonicalTrie t → IsCanonicalTrie (khTrieSet t k val) := hTF.2.1
  have hIsEmptyIff : ∀ {α : Type} (t : KhNatTrie α),
      IsCanonicalTrie t → (khTrieIsEmpty t = true ↔ t = .empty) :=
    hTF.2.2.2.2.2.2.2.2.2.1
  have hIntLeIff : ∀ a b : ℤ, khIntLe a b = true ↔ a ≤ b :=
    hTF.2.2.2.2.2.2.2.2.2.2.2.2.1

  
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
  have c1 : ∀ (n m : ℕ), khReifyNat n = some m → m = n := by
    intro n m h
    unfold khReifyNat at h
    cases h16 : Nat.ble 16 n
    · rw [h16] at h
      rw [← Option.some.inj h]
      exact h_nib n (h_ble16_false n h16)
    · rw [h16] at h
      exact h_hex 8 n m h
  have c2 : ∀ (n m : ℕ), khPingBigNat n = some m → m = n := by
    intro n m h
    unfold khPingBigNat at h
    cases h0 : Nat.ble 0 n
    · rw [h0] at h; cases h
    · rw [h0] at h; exact (Option.some.inj h).symm
  have c3 : ∀ (z z' : ℤ), khReifyInt z = some z' → z' = z := by
    intro z z' h
    cases z with
    | ofNat n =>
        dsimp only [khReifyInt] at h
        cases hn : khReifyNat n with
        | none => rw [hn] at h; cases h
        | some n' =>
            rw [hn] at h
            rw [← Option.some.inj h, c1 n n' hn]
    | negSucc n =>
        dsimp only [khReifyInt] at h
        cases hn : khReifyNat n with
        | none => rw [hn] at h; cases h
        | some n' =>
            rw [hn] at h
            rw [← Option.some.inj h, c1 n n' hn]
  have h_rBool : ∀ b : Bool, khReifyBool b = some b := by
    intro b; cases b <;> rfl
  have c4 : ∀ (f f' : KhFrac), khReifyFrac f = some f' → f' = f := by
    rintro ⟨b, n, d⟩ f' h
    unfold khReifyFrac at h
    dsimp only at h
    rw [h_rBool b] at h
    cases hn : khReifyNat n with
    | none => rw [hn] at h; cases h
    | some n' =>
        cases hd : khReifyNat d with
        | none => rw [hn, hd] at h; cases h
        | some d' =>
            rw [hn, hd] at h
            rw [← Option.some.inj h, c1 n n' hn, c1 d d' hd]
  have h_rPair : ∀ {α β : Type} (ra : α → Option α) (rb : β → Option β),
      (∀ a a', ra a = some a' → a' = a) →
      (∀ b b', rb b = some b' → b' = b) →
      ∀ (p p' : α × β), khReifyPair ra rb p = some p' → p' = p := by
    rintro α β ra rb hra hrb ⟨a, b⟩ p' h
    unfold khReifyPair at h
    dsimp only at h
    cases ha : ra a with
    | none => rw [ha] at h; cases h
    | some a' =>
        cases hb : rb b with
        | none => rw [ha, hb] at h; cases h
        | some b' =>
            rw [ha, hb] at h
            rw [← Option.some.inj h, hra a a' ha, hrb b b' hb]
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
  have c5 : ∀ (M M' : KhMatching), khReifyMatching M = some M' → M' = M :=
    h_rList (khReifyPair khReifyNat khReifyNat) (h_rPair khReifyNat khReifyNat c1 c1)
  have c6 : ∀ {α β : Type} (rf : α → Option α),
      (∀ a a', rf a = some a' → a' = a) →
      ∀ (f : α → β → α) (init : α) (xs : List β),
        khFoldlOpt rf f init xs = xs.foldl f init := by
    intro α β rf hrf f init xs
    have h_foldGo : ∀ (ys : List β) (acc : α),
        khFoldlOptGo rf f acc ys = ys.foldl f acc := by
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
            exact h_foldGo (x :: xs) init

  
  have h_reifyVec16 : ∀ {α : Type} (w : KhVec16 α), khReifyVec16 w = some w := by
    rintro α ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
    rfl
  have h_forceOpt : ∀ {α : Type} (rf : α → Option α),
      (∀ a a', rf a = some a' → a' = a) → ∀ x : α, khForceOpt rf x = some x := by
    intro α rf hrf x
    unfold khForceOpt
    cases hr : rf x with
    | none => rfl
    | some y => exact congrArg some (hrf x y hr)
  have h_v16_const : ∀ {α : Type} (d : α) (i : ℕ), khVec16Get (khVec16Const d) i = d := by
    intro α d i
    unfold khVec16Const khVec16Get
    dsimp only
    cases Nat.ble 8 i
    · cases Nat.ble 4 i
      · cases Nat.ble 2 i
        · cases Nat.beq i 0 <;> rfl
        · cases Nat.beq i 2 <;> rfl
      · cases Nat.ble 6 i
        · cases Nat.beq i 4 <;> rfl
        · cases Nat.beq i 6 <;> rfl
    · cases Nat.ble 12 i
      · cases Nat.ble 10 i
        · cases Nat.beq i 8 <;> rfl
        · cases Nat.beq i 10 <;> rfl
      · cases Nat.ble 14 i
        · cases Nat.beq i 12 <;> rfl
        · cases Nat.beq i 14 <;> rfl
  have c7 : ∀ {α : Type} (d : α) (i : ℕ), khVec256Get (khVec256Const d) i = d := by
    intro α d i
    have hc : khVec256Const d = khVec16Const (khVec16Const d) := by
      unfold khVec256Const
      rw [h_reifyVec16]
    unfold khVec256Get
    rw [hc, h_v16_const, h_v16_const]
  have c10 : ∀ {α : Type} (d : α) (i : ℕ), khVec4096Get (khVec4096Const d) i = d := by
    intro α d i
    have hc : khVec4096Const d = khVec16Const (khVec256Const d) := by
      unfold khVec4096Const
      rw [h_reifyVec16]
    unfold khVec4096Get
    rw [hc, h_v16_const, c7]
  have c12 : ∀ {α : Type} (d : α) (i : ℕ), khVec65536Get (khVec65536Const d) i = d := by
    intro α d i
    have hc : khVec65536Const d = khVec16Const (khVec4096Const d) := by
      unfold khVec65536Const
      rw [h_reifyVec16]
    unfold khVec65536Get
    rw [hc, h_v16_const, c10]

  have h_mod16_ex : ∀ {α : Type} (g : α → α) (v : KhVec16 α) (k : ℕ),
      ∃ u : KhVec16 α, khVec16ModifyOpt (fun a => some (g a)) v k = some u := by
    rintro α g ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ k
    unfold khVec16ModifyOpt
    dsimp only
    cases Nat.ble 8 k
    · cases Nat.ble 4 k
      · cases Nat.ble 2 k
        · cases Nat.beq k 0 <;> exact ⟨_, rfl⟩
        · cases Nat.beq k 2 <;> exact ⟨_, rfl⟩
      · cases Nat.ble 6 k
        · cases Nat.beq k 4 <;> exact ⟨_, rfl⟩
        · cases Nat.beq k 6 <;> exact ⟨_, rfl⟩
    · cases Nat.ble 12 k
      · cases Nat.ble 10 k
        · cases Nat.beq k 8 <;> exact ⟨_, rfl⟩
        · cases Nat.beq k 10 <;> exact ⟨_, rfl⟩
      · cases Nat.ble 14 k
        · cases Nat.beq k 12 <;> exact ⟨_, rfl⟩
        · cases Nat.beq k 14 <;> exact ⟨_, rfl⟩
  have h_mod16_get : ∀ {α : Type} (g : α → α) (v u : KhVec16 α) (k : ℕ),
      k < 16 → khVec16ModifyOpt (fun a => some (g a)) v k = some u →
      ∀ l < 16, khVec16Get u l = if l = k then g (khVec16Get v k) else khVec16Get v l := by
    rintro α g ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ u k hk hu l hl
    interval_cases k <;>
      (dsimp only [khVec16ModifyOpt] at hu; injection hu with hu'; subst hu'; interval_cases l <;> rfl)
  have h_v16_setOpt : ∀ {α : Type} (rf : α → Option α),
      (∀ a a', rf a = some a' → a' = a) →
      ∀ (v : KhVec16 α) (i : ℕ) (x : α), khVec16SetOpt rf v i x = some (khVec16Set rf v i x) := by
    intro α rf hrf v i x
    have hf : (fun _ : α => khForceOpt rf x) = (fun a : α => some ((fun _ => x) a)) := by
      funext _; exact h_forceOpt rf hrf x
    obtain ⟨u, hu⟩ := h_mod16_ex (fun _ : α => x) v i
    have hopt : khVec16SetOpt rf v i x = some u := by
      unfold khVec16SetOpt; rw [hf]; exact hu
    unfold khVec16Set
    rw [hopt]
    rfl
  have h_v16_set_get : ∀ {α : Type} (rf : α → Option α),
      (∀ a a', rf a = some a' → a' = a) →
      ∀ (v : KhVec16 α) (i : ℕ) (x : α), i < 16 →
      ∀ j < 16, khVec16Get (khVec16Set rf v i x) j = if j = i then x else khVec16Get v j := by
    intro α rf hrf v i x hi j hj
    have hopt := h_v16_setOpt rf hrf v i x
    unfold khVec16SetOpt at hopt
    have hf : (fun _ : α => khForceOpt rf x) = (fun a : α => some ((fun _ => x) a)) := by
      funext _; exact h_forceOpt rf hrf x
    rw [hf] at hopt
    exact h_mod16_get (fun _ => x) v (khVec16Set rf v i x) i hi hopt j hj

  have h_shr4 : ∀ n : ℕ, Nat.shiftRight n 4 = n / 16 := by
    intro n; change n >>> 4 = n / 2 ^ 4; exact Nat.shiftRight_eq_div_pow n 4
  have h_and15 : ∀ n : ℕ, Nat.land n 15 = n % 16 := by
    intro n; change n &&& (2 ^ 4 - 1) = n % 2 ^ 4; exact Nat.and_two_pow_sub_one_eq_mod n 4
  have h_v256_setOpt : ∀ {α : Type} (rf : α → Option α),
      (∀ a a', rf a = some a' → a' = a) →
      ∀ (v : KhVec256 α) (i : ℕ) (x : α), khVec256SetOpt rf v i x = some (khVec256Set rf v i x) := by
    intro α rf hrf v i x
    let gSub : KhVec16 α → KhVec16 α := fun sub => khVec16Set rf sub (Nat.land i 15) x
    have hf : (fun sub : KhVec16 α => khVec16SetOpt rf sub (Nat.land i 15) x) =
        (fun sub => some (gSub sub)) := by
      funext sub; exact h_v16_setOpt rf hrf sub (Nat.land i 15) x
    obtain ⟨u, hu⟩ := h_mod16_ex gSub v (Nat.shiftRight i 4)
    have hopt : khVec256SetOpt rf v i x = some u := by
      unfold khVec256SetOpt; rw [hf]; exact hu
    unfold khVec256Set
    rw [hopt]
    rfl
  have c9 : ∀ {α : Type} (rf : α → Option α) (v : KhVec256 α) (i : ℕ) (x : α),
      (∀ a a', rf a = some a' → a' = a) → i < 256 →
      ∀ j < 256, khVec256Get (khVec256Set rf v i x) j = if j = i then x else khVec256Get v j := by
    intro α rf v i x hrf hi j hj
    let gSub : KhVec16 α → KhVec16 α := fun sub => khVec16Set rf sub (Nat.land i 15) x
    have hopt := h_v256_setOpt rf hrf v i x
    unfold khVec256SetOpt at hopt
    have hf : (fun sub : KhVec16 α => khVec16SetOpt rf sub (Nat.land i 15) x) =
        (fun sub => some (gSub sub)) := by
      funext sub; exact h_v16_setOpt rf hrf sub (Nat.land i 15) x
    rw [hf] at hopt
    have hi_div : Nat.shiftRight i 4 < 16 := by rw [h_shr4]; omega
    have hj_div : Nat.shiftRight j 4 < 16 := by rw [h_shr4]; omega
    have hi_mod : Nat.land i 15 < 16 := by rw [h_and15]; omega
    have hj_mod : Nat.land j 15 < 16 := by rw [h_and15]; omega
    have h1 := h_mod16_get gSub v (khVec256Set rf v i x) (Nat.shiftRight i 4) hi_div hopt
      (Nat.shiftRight j 4) hj_div
    unfold khVec256Get
    rw [h1]
    by_cases hq : Nat.shiftRight j 4 = Nat.shiftRight i 4
    · rw [if_pos hq]
      dsimp only [gSub]
      rw [h_v16_set_get rf hrf _ _ x hi_mod _ hj_mod, hq]
      by_cases hr : Nat.land j 15 = Nat.land i 15
      · have hji : j = i := by rw [h_shr4, h_shr4] at hq; rw [h_and15, h_and15] at hr; omega
        rw [if_pos hr, if_pos hji]
      · have hji : j ≠ i := by intro heq; subst heq; exact hr rfl
        rw [if_neg hr, if_neg hji]
    · have hji : j ≠ i := by intro heq; subst heq; exact hq rfl
      rw [if_neg hq, if_neg hji]
  have c8 : ∀ {α : Type} (rf : α → Option α) (v v' : KhVec256 α) (i : ℕ) (x : α),
      (∀ a a', rf a = some a' → a' = a) → i < 256 →
      khVec256SetOpt rf v i x = some v' →
      ∀ j < 256, khVec256Get v' j = if j = i then x else khVec256Get v j := by
    intro α rf v v' i x hrf hi hopt j hj
    rw [h_v256_setOpt rf hrf v i x] at hopt
    rw [← Option.some.inj hopt]
    exact c9 rf v i x hrf hi j hj

  have h_shr8 : ∀ n : ℕ, Nat.shiftRight n 8 = n / 256 := by
    intro n; change n >>> 8 = n / 2 ^ 8; exact Nat.shiftRight_eq_div_pow n 8
  have h_and255 : ∀ n : ℕ, Nat.land n 255 = n % 256 := by
    intro n; change n &&& (2 ^ 8 - 1) = n % 2 ^ 8; exact Nat.and_two_pow_sub_one_eq_mod n 8
  have h_v4096_setOpt : ∀ {α : Type} (rf : α → Option α),
      (∀ a a', rf a = some a' → a' = a) →
      ∀ (v : KhVec4096 α) (i : ℕ) (x : α), khVec4096SetOpt rf v i x = some (khVec4096Set rf v i x) := by
    intro α rf hrf v i x
    let gSub : KhVec256 α → KhVec256 α := fun sub => khVec256Set rf sub (Nat.land i 255) x
    have hf : (fun sub : KhVec256 α => khVec256SetOpt rf sub (Nat.land i 255) x) =
        (fun sub => some (gSub sub)) := by
      funext sub; exact h_v256_setOpt rf hrf sub (Nat.land i 255) x
    obtain ⟨u, hu⟩ := h_mod16_ex gSub v (Nat.shiftRight i 8)
    have hopt : khVec4096SetOpt rf v i x = some u := by
      unfold khVec4096SetOpt; rw [hf]; exact hu
    unfold khVec4096Set
    rw [hopt]
    rfl
  have h_v4096_set_get : ∀ {α : Type} (rf : α → Option α) (v : KhVec4096 α) (i : ℕ) (x : α),
      (∀ a a', rf a = some a' → a' = a) → i < 4096 →
      ∀ j < 4096, khVec4096Get (khVec4096Set rf v i x) j = if j = i then x else khVec4096Get v j := by
    intro α rf v i x hrf hi j hj
    let gSub : KhVec256 α → KhVec256 α := fun sub => khVec256Set rf sub (Nat.land i 255) x
    have hopt := h_v4096_setOpt rf hrf v i x
    unfold khVec4096SetOpt at hopt
    have hf : (fun sub : KhVec256 α => khVec256SetOpt rf sub (Nat.land i 255) x) =
        (fun sub => some (gSub sub)) := by
      funext sub; exact h_v256_setOpt rf hrf sub (Nat.land i 255) x
    rw [hf] at hopt
    have hi_div : Nat.shiftRight i 8 < 16 := by rw [h_shr8]; omega
    have hj_div : Nat.shiftRight j 8 < 16 := by rw [h_shr8]; omega
    have hi_mod : Nat.land i 255 < 256 := by rw [h_and255]; omega
    have hj_mod : Nat.land j 255 < 256 := by rw [h_and255]; omega
    have h1 := h_mod16_get gSub v (khVec4096Set rf v i x) (Nat.shiftRight i 8) hi_div hopt
      (Nat.shiftRight j 8) hj_div
    unfold khVec4096Get
    rw [h1]
    by_cases hq : Nat.shiftRight j 8 = Nat.shiftRight i 8
    · rw [if_pos hq]
      dsimp only [gSub]
      rw [c9 rf _ _ x hrf hi_mod _ hj_mod, hq]
      by_cases hr : Nat.land j 255 = Nat.land i 255
      · have hji : j = i := by rw [h_shr8, h_shr8] at hq; rw [h_and255, h_and255] at hr; omega
        rw [if_pos hr, if_pos hji]
      · have hji : j ≠ i := by intro heq; subst heq; exact hr rfl
        rw [if_neg hr, if_neg hji]
    · have hji : j ≠ i := by intro heq; subst heq; exact hq rfl
      rw [if_neg hq, if_neg hji]
  have c11 : ∀ {α : Type} (rf : α → Option α) (v v' : KhVec4096 α) (i : ℕ) (x : α),
      (∀ a a', rf a = some a' → a' = a) → i < 4096 →
      khVec4096SetOpt rf v i x = some v' →
      ∀ j < 4096, khVec4096Get v' j = if j = i then x else khVec4096Get v j := by
    intro α rf v v' i x hrf hi hopt j hj
    rw [h_v4096_setOpt rf hrf v i x] at hopt
    rw [← Option.some.inj hopt]
    exact h_v4096_set_get rf v i x hrf hi j hj

  have h_shr12 : ∀ n : ℕ, Nat.shiftRight n 12 = n / 4096 := by
    intro n; change n >>> 12 = n / 2 ^ 12; exact Nat.shiftRight_eq_div_pow n 12
  have h_and4095 : ∀ n : ℕ, Nat.land n 4095 = n % 4096 := by
    intro n; change n &&& (2 ^ 12 - 1) = n % 2 ^ 12; exact Nat.and_two_pow_sub_one_eq_mod n 12
  have h_v65536_setOpt : ∀ {α : Type} (rf : α → Option α),
      (∀ a a', rf a = some a' → a' = a) →
      ∀ (v : KhVec65536 α) (i : ℕ) (x : α), khVec65536SetOpt rf v i x = some (khVec65536Set rf v i x) := by
    intro α rf hrf v i x
    let gSub : KhVec4096 α → KhVec4096 α := fun sub => khVec4096Set rf sub (Nat.land i 4095) x
    have hf : (fun sub : KhVec4096 α => khVec4096SetOpt rf sub (Nat.land i 4095) x) =
        (fun sub => some (gSub sub)) := by
      funext sub; exact h_v4096_setOpt rf hrf sub (Nat.land i 4095) x
    obtain ⟨u, hu⟩ := h_mod16_ex gSub v (Nat.shiftRight i 12)
    have hopt : khVec65536SetOpt rf v i x = some u := by
      unfold khVec65536SetOpt; rw [hf]; exact hu
    unfold khVec65536Set
    rw [hopt]
    rfl
  have c13 : ∀ {α : Type} (rf : α → Option α) (v v' : KhVec65536 α) (i : ℕ) (x : α),
      (∀ a a', rf a = some a' → a' = a) → i < 65536 →
      khVec65536SetOpt rf v i x = some v' →
      ∀ j < 65536, khVec65536Get v' j = if j = i then x else khVec65536Get v j := by
    intro α rf v v' i x hrf hi hopt j hj
    rw [h_v65536_setOpt rf hrf v i x] at hopt
    rw [← Option.some.inj hopt]
    let gSub : KhVec4096 α → KhVec4096 α := fun sub => khVec4096Set rf sub (Nat.land i 4095) x
    have hopt0 := h_v65536_setOpt rf hrf v i x
    unfold khVec65536SetOpt at hopt0
    have hf : (fun sub : KhVec4096 α => khVec4096SetOpt rf sub (Nat.land i 4095) x) =
        (fun sub => some (gSub sub)) := by
      funext sub; exact h_v4096_setOpt rf hrf sub (Nat.land i 4095) x
    rw [hf] at hopt0
    have hi_div : Nat.shiftRight i 12 < 16 := by rw [h_shr12]; omega
    have hj_div : Nat.shiftRight j 12 < 16 := by rw [h_shr12]; omega
    have hi_mod : Nat.land i 4095 < 4096 := by rw [h_and4095]; omega
    have hj_mod : Nat.land j 4095 < 4096 := by rw [h_and4095]; omega
    have h1 := h_mod16_get gSub v (khVec65536Set rf v i x) (Nat.shiftRight i 12) hi_div hopt0
      (Nat.shiftRight j 12) hj_div
    unfold khVec65536Get
    rw [h1]
    by_cases hq : Nat.shiftRight j 12 = Nat.shiftRight i 12
    · rw [if_pos hq]
      dsimp only [gSub]
      rw [h_v4096_set_get rf _ _ x hrf hi_mod _ hj_mod, hq]
      by_cases hr : Nat.land j 4095 = Nat.land i 4095
      · have hji : j = i := by rw [h_shr12, h_shr12] at hq; rw [h_and4095, h_and4095] at hr; omega
        rw [if_pos hr, if_pos hji]
      · have hji : j ≠ i := by intro heq; subst heq; exact hr rfl
        rw [if_neg hr, if_neg hji]
    · have hji : j ≠ i := by intro heq; subst heq; exact hq rfl
      rw [if_neg hq, if_neg hji]

  
  have c14 : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ), khTrieGetFast t k = khTrieGet t k := by
    intro α t
    induction t with
    | empty => intro k; rfl
    | node v l r ihl ihr =>
        intro k
        unfold khTrieGetFast khTrieGet
        cases Nat.beq k 0
        · change (match Nat.beq (k &&& 1) 0 with
            | true => khTrieGetFast l (k >>> 1)
            | false => khTrieGetFast r (k >>> 1)) =
            if (Nat.beq (k &&& 1) 0) = true then khTrieGet l (k >>> 1) else khTrieGet r (k >>> 1)
          cases Nat.beq (k &&& 1) 0
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihr (k >>> 1)
          · simp only [↓reduceIte]; exact ihl (k >>> 1)
        · rfl
  have c15 : ∀ {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ),
      khTrieGet2Fast t k1 k2 = khTrieGet2 t k1 k2 := by
    intro α t k1 k2
    unfold khTrieGet2Fast khTrieGet2
    rw [c14 t k1]
    cases khTrieGet t k1 with
    | none => rfl
    | some t2 => exact c14 t2 k2

  have h_reifyTrie : ∀ {α : Type} (u : KhNatTrie α), khReifyTrie u = some u := by
    intro α u; cases u <;> rfl
  have h_forceMk : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α),
      khForceMkNode v l r = some (khTrieMkNode v l r) := by
    intro α v l r
    cases l <;> cases r <;> cases v <;> rfl
  have h_setAux_fuel : ∀ {α : Type} (m1 m2 : ℕ) (t : KhNatTrie α) (k : ℕ) (val : Option α),
      k < 2 ^ m1 → k < 2 ^ m2 →
      khTrieSetAux (m1 + 1) t k val = khTrieSetAux (m2 + 1) t k val := by
    intro α m1
    induction m1 with
    | zero =>
        intro m2 t k val hk1 _
        have hk0 : k = 0 := by omega
        subst hk0
        cases t <;> cases val <;> rfl
    | succ m1 ih =>
        intro m2 t k val hk1 hk2
        cases k with
        | zero =>
            cases t <;> cases val <;> rfl
        | succ k' =>
            cases m2 with
            | zero =>
                simp only [pow_zero] at hk2
                omega
            | succ m2 =>
                have hshr1 : (k' + 1) >>> 1 < 2 ^ m1 := by
                  rw [Nat.shiftRight_eq_div_pow]
                  have hpow : 2 ^ (m1 + 1) = 2 * 2 ^ m1 := by ring
                  omega
                have hshr2 : (k' + 1) >>> 1 < 2 ^ m2 := by
                  rw [Nat.shiftRight_eq_div_pow]
                  have hpow : 2 ^ (m2 + 1) = 2 * 2 ^ m2 := by ring
                  omega
                cases t with
                | empty =>
                    cases val with
                    | none => rfl
                    | some v =>
                        simp only [khTrieSetAux]
                        rw [ih m2 .empty ((k' + 1) >>> 1) (some v) hshr1 hshr2]
                | node v0 l r =>
                    simp only [khTrieSetAux]
                    rw [ih m2 l ((k' + 1) >>> 1) val hshr1 hshr2,
                        ih m2 r ((k' + 1) >>> 1) val hshr1 hshr2]
  have h_strictAux : ∀ {α : Type} (rf : α → Option α),
      (∀ a a', rf a = some a' → a' = a) →
      ∀ (m : ℕ) (t t' : KhNatTrie α) (k : ℕ) (val : Option α),
        k < 2 ^ m → khStrictSetAux rf (m + 1) t k val = some t' →
        t' = khTrieSetAux (m + 1) t k val := by
    intro α rf hrf m
    induction m with
    | zero =>
        intro t t' k val hk hs
        have hk0 : k = 0 := by omega
        subst hk0
        unfold khStrictSetAux at hs
        cases t with
        | empty =>
            cases val with
            | none => exact (Option.some.inj hs).symm
            | some v =>
                dsimp only [Nat.beq] at hs
                cases hr : rf v with
                | none => rw [hr] at hs; cases hs
                | some v' =>
                    rw [hr] at hs
                    rw [← Option.some.inj hs, hrf v v' hr]
                    rfl
        | node v0 l r =>
            dsimp only [Nat.beq] at hs
            cases val with
            | none =>
                rw [h_forceMk] at hs
                exact (Option.some.inj hs).symm
            | some x =>
                dsimp only at hs
                cases hr : rf x with
                | none => rw [hr] at hs; cases hs
                | some x' =>
                    rw [hr] at hs
                    dsimp only at hs
                    rw [hrf x x' hr, h_forceMk] at hs
                    exact (Option.some.inj hs).symm
    | succ m ih =>
        intro t t' k val hk hs
        cases k with
        | zero =>
            unfold khStrictSetAux at hs
            cases t with
            | empty =>
                cases val with
                | none => exact (Option.some.inj hs).symm
                | some v =>
                    dsimp only [Nat.beq] at hs
                    cases hr : rf v with
                    | none => rw [hr] at hs; cases hs
                    | some v' =>
                        rw [hr] at hs
                        rw [← Option.some.inj hs, hrf v v' hr]
                        rfl
            | node v0 l r =>
                dsimp only [Nat.beq] at hs
                cases val with
                | none =>
                    rw [h_forceMk] at hs
                    exact (Option.some.inj hs).symm
                | some x =>
                    dsimp only at hs
                    cases hr : rf x with
                    | none => rw [hr] at hs; cases hs
                    | some x' =>
                        rw [hr] at hs
                        dsimp only at hs
                        rw [hrf x x' hr, h_forceMk] at hs
                        exact (Option.some.inj hs).symm
        | succ k' =>
            have hshr : (k' + 1) >>> 1 < 2 ^ m := by
              rw [Nat.shiftRight_eq_div_pow]
              have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
              omega
            unfold khStrictSetAux at hs
            have hbeq0 : Nat.beq (k' + 1) 0 = false := rfl
            cases t with
            | empty =>
                cases val with
                | none => exact (Option.some.inj hs).symm
                | some v =>
                    rw [hbeq0] at hs
                    dsimp only at hs
                    change (match Nat.beq ((k' + 1) &&& 1) 0 with
                      | true =>
                          match khStrictSetAux rf (m + 1) .empty ((k' + 1) >>> 1) (some v) with
                          | some l' => khForceMkNode none l' .empty
                          | none => none
                      | false =>
                          match khStrictSetAux rf (m + 1) .empty ((k' + 1) >>> 1) (some v) with
                          | some r' => khForceMkNode none .empty r'
                          | none => none) = some t' at hs
                    simp only [khTrieSetAux]
                    cases hpar : Nat.beq ((k' + 1) &&& 1) 0 <;> rw [hpar] at hs
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      dsimp only at hs
                      cases hsub : khStrictSetAux rf (m + 1) .empty ((k' + 1) >>> 1) (some v) with
                      | none => rw [hsub] at hs; cases hs
                      | some r' =>
                          rw [hsub] at hs; dsimp only at hs; rw [h_forceMk] at hs
                          rw [← Option.some.inj hs, ih .empty r' _ (some v) hshr hsub]
                    · simp only [↓reduceIte]
                      dsimp only at hs
                      cases hsub : khStrictSetAux rf (m + 1) .empty ((k' + 1) >>> 1) (some v) with
                      | none => rw [hsub] at hs; cases hs
                      | some l' =>
                          rw [hsub] at hs; dsimp only at hs; rw [h_forceMk] at hs
                          rw [← Option.some.inj hs, ih .empty l' _ (some v) hshr hsub]
            | node v0 l r =>
                rw [hbeq0] at hs
                dsimp only at hs
                change (match Nat.beq ((k' + 1) &&& 1) 0 with
                  | true =>
                      match khStrictSetAux rf (m + 1) l ((k' + 1) >>> 1) val with
                      | some l' => khForceMkNode v0 l' r
                      | none => none
                  | false =>
                      match khStrictSetAux rf (m + 1) r ((k' + 1) >>> 1) val with
                      | some r' => khForceMkNode v0 l r'
                      | none => none) = some t' at hs
                simp only [khTrieSetAux]
                cases hpar : Nat.beq ((k' + 1) &&& 1) 0 <;> rw [hpar] at hs
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  dsimp only at hs
                  cases hsub : khStrictSetAux rf (m + 1) r ((k' + 1) >>> 1) val with
                  | none => rw [hsub] at hs; cases hs
                  | some r' =>
                      rw [hsub] at hs; dsimp only at hs; rw [h_forceMk] at hs
                      rw [← Option.some.inj hs, ih r r' _ val hshr hsub]
                · simp only [↓reduceIte]
                  dsimp only at hs
                  cases hsub : khStrictSetAux rf (m + 1) l ((k' + 1) >>> 1) val with
                  | none => rw [hsub] at hs; cases hs
                  | some l' =>
                      rw [hsub] at hs; dsimp only at hs; rw [h_forceMk] at hs
                      rw [← Option.some.inj hs, ih l l' _ val hshr hsub]
  have h_strictOpt : ∀ {α : Type} (rf : α → Option α),
      (∀ a a', rf a = some a' → a' = a) →
      ∀ (t t' : KhNatTrie α) (k : ℕ) (val : Option α),
        khStrictSetOpt rf t k val = some t' → t' = khTrieSet t k val := by
    intro α rf hrf t t' k val hs
    unfold khStrictSetOpt at hs
    cases hble : Nat.ble k 1073741823
    · rw [hble] at hs; cases hs
    · rw [hble] at hs
      have hk_le : k ≤ 1073741823 := Nat.ble_eq.mp hble
      have hk30 : k < 2 ^ 30 := by omega
      have h1 := h_strictAux rf hrf 30 t t' k val hk30 hs
      rw [h1]
      unfold khTrieSet
      exact h_setAux_fuel 30 k t k val hk30 Nat.lt_two_pow_self
  have c16 : ∀ {α : Type} (rf : α → Option α) (t t' : KhNatTrie α) (k : ℕ) (val : Option α),
      (∀ a a', rf a = some a' → a' = a) →
      khStrictSetForceOpt rf t k val = some t' → t' = khTrieSet t k val := by
    intro α rf t t' k val hrf hs
    unfold khStrictSetForceOpt at hs
    cases ho : khStrictSetOpt rf t k val with
    | none =>
        rw [ho, h_reifyTrie] at hs
        exact (Option.some.inj hs).symm
    | some x =>
        rw [ho] at hs
        rw [← Option.some.inj hs]
        exact h_strictOpt rf hrf t x k val ho
  have c17 : ∀ {α : Type} (rf : α → Option α) (t : KhNatTrie α) (k : ℕ) (val : Option α),
      (∀ a a', rf a = some a' → a' = a) →
      khStrictSet rf t k val = khTrieSet t k val := by
    intro α rf t k val hrf
    unfold khStrictSet
    cases ho : khStrictSetOpt rf t k val with
    | none => rfl
    | some x => exact h_strictOpt rf hrf t x k val ho
  have c18 : ∀ {α : Type} (rf : α → Option α) (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α),
      (∀ a a', rf a = some a' → a' = a) → IsCanonicalTrie2 t →
      khStrictSet2 rf t k1 k2 val = khTrieSet2 t k1 k2 val := by
    intro α rf t k1 k2 val hrf ht
    unfold khStrictSet2 khStrictSet2Opt
    rw [c14 t k1]
    dsimp only
    cases hs2 : khStrictSetOpt rf ((khTrieGet t k1).getD .empty) k2 val with
    | none => rfl
    | some t2 =>
        dsimp only
        have ht2_eq : t2 = khTrieSet ((khTrieGet t k1).getD .empty) k2 val :=
          h_strictOpt rf hrf _ t2 k2 val hs2
        have hcan_sub : IsCanonicalTrie ((khTrieGet t k1).getD .empty) := by
          cases hg : khTrieGet t k1 with
          | none => exact hCanEmpty
          | some u => exact (ht.2 k1 u hg).1
        have hcan_t2 : IsCanonicalTrie t2 := by
          rw [ht2_eq]
          exact hCanSet _ k2 val hcan_sub
        have h_nil_iff : khTrieIsNil t2 = true ↔ t2 = .empty := by
          cases t2 <;> simp [khTrieIsNil]
        have h_nil_eq : khTrieIsNil t2 = khTrieIsEmpty t2 :=
          Bool.eq_iff_iff.mpr (h_nil_iff.trans (hIsEmptyIff t2 hcan_t2).symm)
        have hrfTrie : ∀ (u u' : KhNatTrie α), khReifyTrie u = some u' → u' = u := by
          intro u u' hu; rw [h_reifyTrie] at hu; exact (Option.some.inj hu).symm
        unfold khTrieSet2
        dsimp only
        rw [← ht2_eq, h_nil_eq]
        cases khTrieIsEmpty t2
        · dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hs1 : khStrictSetOpt khReifyTrie t k1 (some t2) with
          | none => rfl
          | some x => exact h_strictOpt khReifyTrie hrfTrie t x k1 (some t2) hs1
        · dsimp only
          simp only [↓reduceIte]
          cases hs1 : khStrictSetOpt khReifyTrie t k1 none with
          | none => rfl
          | some x => exact h_strictOpt khReifyTrie hrfTrie t x k1 none hs1

  
  have c19 : ∀ zs : List ℤ, khIsStrictIncInt zs = true → zs.Nodup := by
    have h_pw : ∀ zs : List ℤ, khIsStrictIncInt zs = true → List.Pairwise (· < ·) zs := by
      intro zs
      induction zs with
      | nil => intro _; exact List.Pairwise.nil
      | cons a rest ih =>
          cases rest with
          | nil =>
              intro _
              exact List.Pairwise.cons (fun _ hm => nomatch hm) List.Pairwise.nil
          | cons b bs =>
              intro h
              unfold khIsStrictIncInt at h
              have ⟨hab_le, hrest⟩ := (Bool.and_eq_true _ _).mp h
              have hab : a < b := by
                have := (hIntLeIff (Int.add a 1) b).mp hab_le
                change a + 1 ≤ b at this
                omega
              have hpb := ih hrest
              refine List.Pairwise.cons ?_ hpb
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hmem
              · exact hab
              · exact lt_trans hab ((List.pairwise_cons.mp hpb).1 c hmem)
    intro zs h
    exact (h_pw zs h).imp (fun hlt => ne_of_lt hlt)

  have c20 : ∀ M1 M2 : KhMatching, khMatchingEq M1 M2 = true ↔ M1 = M2 := by
    have h_refl : ∀ M : KhMatching, khMatchingEq M M = true := by
      intro M
      induction M with
      | nil => rfl
      | cons p as ih =>
          rcases p with ⟨a1, a2⟩
          unfold khMatchingEq
          simp [ih]
    intro M1
    induction M1 with
    | nil =>
        intro M2
        cases M2 with
        | nil => simp [khMatchingEq]
        | cons _ _ => simp [khMatchingEq]
    | cons p1 as ih =>
        intro M2
        cases M2 with
        | nil => simp [khMatchingEq]
        | cons p2 bs =>
            rcases p1 with ⟨a1, a2⟩
            rcases p2 with ⟨b1, b2⟩
            constructor
            · intro h
              unfold khMatchingEq at h
              simp only [Bool.and_eq_true] at h
              rcases h with ⟨⟨h1, h2⟩, h3⟩
              rw [Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, (ih bs).mp h3]
            · rintro ⟨rfl, rfl, rfl⟩
              exact h_refl ((a1, a2) :: as)

  have c21 : ∀ bits : ℕ, bits < 65536 → khPopcountFast bits = khPopcount bits := by
    have h_pop_eq : ∀ (fuel n : ℕ), khPopcountAuxFast fuel n = khPopcountAux fuel n := by
      intro fuel
      induction fuel with
      | zero => intro n; rfl
      | succ fuel ih =>
          intro n
          unfold khPopcountAuxFast khPopcountAux
          cases Nat.beq n 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact congrArg (fun x => (n &&& 1) + x) (ih (n >>> 1))
          · rfl
    have h_pop_fuel : ∀ (f1 f2 n : ℕ),
        n < 2 ^ f1 → n < 2 ^ f2 → khPopcountAux f1 n = khPopcountAux f2 n := by
      intro f1
      induction f1 with
      | zero =>
          intro f2 n hn1 _
          have hn0 : n = 0 := by omega
          subst hn0
          cases f2 <;> rfl
      | succ f1 ih =>
          intro f2 n hn1 hn2
          cases h0 : Nat.beq n 0
          · have hne : n ≠ 0 := fun heq => by subst heq; cases h0
            cases f2 with
            | zero => simp only [pow_zero] at hn2; omega
            | succ f2 =>
                unfold khPopcountAux
                rw [h0]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hs1 : n >>> 1 < 2 ^ f1 := by
                  rw [Nat.shiftRight_eq_div_pow]
                  have : 2 ^ (f1 + 1) = 2 * 2 ^ f1 := by ring
                  omega
                have hs2 : n >>> 1 < 2 ^ f2 := by
                  rw [Nat.shiftRight_eq_div_pow]
                  have : 2 ^ (f2 + 1) = 2 * 2 ^ f2 := by ring
                  omega
                rw [ih f2 (n >>> 1) hs1 hs2]
          · have heq : n = 0 := Nat.beq_eq.mp h0
            subst heq
            cases f2 <;> rfl
    intro bits hbits
    unfold khPopcountFast khPopcount
    rw [h_pop_eq 16 bits]
    exact h_pop_fuel 16 bits bits (by omega) Nat.lt_two_pow_self

  have h_pack_inj : ∀ (s a1 b1 a2 b2 : ℕ), b1 < 2 ^ s → b2 < 2 ^ s →
      (Nat.lor (Nat.shiftLeft a1 s) b1 = Nat.lor (Nat.shiftLeft a2 s) b2 ↔ a1 = a2 ∧ b1 = b2) := by
    intro s a1 b1 a2 b2 hb1 hb2
    constructor
    · intro h
      constructor
      · apply Nat.eq_of_testBit_eq
        intro k
        have hk := congrArg (fun n => n.testBit (s + k)) h
        change (((a1 <<< s) ||| b1).testBit (s + k)) = (((a2 <<< s) ||| b2).testBit (s + k)) at hk
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft] at hk
        have hge : decide (s + k ≥ s) = true := decide_eq_true (by omega)
        have hsub : s + k - s = k := by omega
        have hb1_f : b1.testBit (s + k) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) (by omega)))
        have hb2_f : b2.testBit (s + k) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hb2 (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hge, hsub, hb1_f, hb2_f, Bool.true_and, Bool.true_and, Bool.or_false, Bool.or_false] at hk
        exact hk
      · apply Nat.eq_of_testBit_eq
        intro k
        by_cases hks : k < s
        · have hk := congrArg (fun n => n.testBit k) h
          change (((a1 <<< s) ||| b1).testBit k) = (((a2 <<< s) ||| b2).testBit k) at hk
          rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft] at hk
          have hnge : decide (k ≥ s) = false := decide_eq_false (by omega)
          simp only [hnge, Bool.false_and, Bool.false_or] at hk
          exact hk
        · have hb1_f : b1.testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) (by omega)))
          have hb2_f : b2.testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hb2 (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [hb1_f, hb2_f]
    · rintro ⟨rfl, rfl⟩
      rfl
  have c22 : ∀ a1 b1 a2 b2 : ℕ, b1 < 1024 → b2 < 1024 →
      (Nat.lor (Nat.shiftLeft a1 10) b1 = Nat.lor (Nat.shiftLeft a2 10) b2 ↔ a1 = a2 ∧ b1 = b2) :=
    fun a1 b1 a2 b2 hb1 hb2 => h_pack_inj 10 a1 b1 a2 b2 (by omega) (by omega)
  have c23 : ∀ i1 j1 i2 j2 : ℕ, j1 < 4096 → j2 < 4096 →
      (Nat.lor (Nat.shiftLeft i1 12) j1 = Nat.lor (Nat.shiftLeft i2 12) j2 ↔ i1 = i2 ∧ j1 = j2) :=
    fun i1 j1 i2 j2 hj1 hj2 => h_pack_inj 12 i1 j1 i2 j2 (by omega) (by omega)
  have c24 : ∀ x1 y1 z1 x2 y2 z2 : ℕ, y1 < 256 → z1 < 256 → y2 < 256 → z2 < 256 →
      (Nat.lor (Nat.shiftLeft x1 16) (Nat.lor (Nat.shiftLeft y1 8) z1) =
       Nat.lor (Nat.shiftLeft x2 16) (Nat.lor (Nat.shiftLeft y2 8) z2) ↔ x1 = x2 ∧ y1 = y2 ∧ z1 = z2) := by
    intro x1 y1 z1 x2 y2 z2 hy1 hz1 hy2 hz2
    have hyz1 : Nat.lor (Nat.shiftLeft y1 8) z1 < 2 ^ 16 := by
      change (y1 <<< 8) ||| z1 < 2 ^ 16
      apply Nat.or_lt_two_pow
      · rw [Nat.shiftLeft_eq]; omega
      · omega
    have hyz2 : Nat.lor (Nat.shiftLeft y2 8) z2 < 2 ^ 16 := by
      change (y2 <<< 8) ||| z2 < 2 ^ 16
      apply Nat.or_lt_two_pow
      · rw [Nat.shiftLeft_eq]; omega
      · omega
    exact (h_pack_inj 16 x1 _ x2 _ hyz1 hyz2).trans
      (and_congr_right (fun _ => h_pack_inj 8 y1 z1 y2 z2 (by omega) (by omega)))

  have h_lane_get_or : ∀ (b w idx val q : ℕ),
      val < 2 ^ (2 ^ b) →
      (∀ k < 2 ^ b, w.testBit (2 ^ b * idx + k) = false) →
      Nat.land (Nat.shiftRight (Nat.lor w (Nat.shiftLeft val (Nat.shiftLeft idx b))) (Nat.shiftLeft q b))
        (2 ^ (2 ^ b) - 1) =
      if q = idx then val else Nat.land (Nat.shiftRight w (Nat.shiftLeft q b)) (2 ^ (2 ^ b) - 1) := by
    intro b w idx val q hval hw
    let B := 2 ^ b
    have h_sh_idx : idx <<< b = B * idx := by rw [Nat.shiftLeft_eq, mul_comm]
    have h_sh_q : q <<< b = B * q := by rw [Nat.shiftLeft_eq, mul_comm]
    apply Nat.eq_of_testBit_eq
    intro k
    change ((((w ||| (val <<< (idx <<< b))) >>> (q <<< b)) &&& (2 ^ B - 1)).testBit k) =
      (if q = idx then val else ((w >>> (q <<< b)) &&& (2 ^ B - 1))).testBit k
    rw [h_sh_idx, h_sh_q]
    by_cases hkB : k < B
    · have hmask : (2 ^ B - 1).testBit k = true := by
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true hkB]
      rw [Nat.testBit_and, hmask, Bool.and_true, Nat.testBit_shiftRight,
          Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hq : q = idx
      · subst hq
        rw [if_pos rfl, hw k hkB, Bool.false_or, decide_eq_true (by omega),
            Bool.true_and, (by omega : B * q + k - B * q = k)]
      · rw [if_neg hq, Nat.testBit_and, hmask, Bool.and_true, Nat.testBit_shiftRight]
        by_cases hlt : q < idx
        · have hbound : B * q + k < B * idx := by
            have h1 : B * (q + 1) ≤ B * idx := Nat.mul_le_mul_left B (by omega)
            have h2 : B * (q + 1) = B * q + B := by ring
            omega
          rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false]
        · have hgeB : B ≤ B * q + k - B * idx := by
            have h1 : B * (idx + 1) ≤ B * q := Nat.mul_le_mul_left B (by omega)
            have h2 : B * (idx + 1) = B * idx + B := by ring
            omega
          have hv_f : val.testBit (B * q + k - B * idx) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) hgeB))
          rw [hv_f, Bool.and_false, Bool.or_false]
    · have hmask : (2 ^ B - 1).testBit k = false := by
        rw [Nat.testBit_two_pow_sub_one, decide_eq_false hkB]
      have hv_f : val.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [Nat.testBit_and, hmask, Bool.and_false]
      split_ifs
      · exact hv_f.symm
      · rw [Nat.testBit_and, hmask, Bool.and_false]
  have c25 : ∀ (w idx val q : ℕ), val < 16 → (∀ k < 4, w.testBit (4 * idx + k) = false) →
      Nat.land (Nat.shiftRight (Nat.lor w (Nat.shiftLeft val (Nat.shiftLeft idx 2))) (Nat.shiftLeft q 2)) 15 =
        if q = idx then val else Nat.land (Nat.shiftRight w (Nat.shiftLeft q 2)) 15 :=
    fun w idx val q hval hw => h_lane_get_or 2 w idx val q hval hw
  have c26 : ∀ (w idx val q : ℕ), val < 65536 → (∀ k < 16, w.testBit (16 * idx + k) = false) →
      Nat.land (Nat.shiftRight (Nat.lor w (Nat.shiftLeft val (Nat.shiftLeft idx 4))) (Nat.shiftLeft q 4)) 65535 =
        if q = idx then val else Nat.land (Nat.shiftRight w (Nat.shiftLeft q 4)) 65535 :=
    fun w idx val q hval hw => h_lane_get_or 4 w idx val q hval hw

  have h_low_zero : ∀ (n sh : ℕ),
      Nat.beq (Nat.shiftLeft (Nat.shiftRight n sh) sh) n = true ↔ ∀ j < sh, n.testBit j = false := by
    intro n sh
    rw [Nat.beq_eq]
    constructor
    · intro h j hj
      rw [← h]
      change (((n >>> sh) <<< sh).testBit j) = false
      rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
    · intro hj
      apply Nat.eq_of_testBit_eq
      intro j
      change (((n >>> sh) <<< sh).testBit j) = n.testBit j
      rw [Nat.testBit_shiftLeft]
      by_cases hlt : j < sh
      · rw [decide_eq_false (by omega), Bool.false_and, hj j hlt]
      · rw [decide_eq_true (by omega), Bool.true_and, Nat.testBit_shiftRight,
            (by omega : sh + (j - sh) = j)]
  have h_ctz : ∀ (k n base : ℕ),
      (∃ m < 2 ^ k, n.testBit m = true) →
      ∃ i < 2 ^ k, khCtzBin k n base = base + i ∧ n.testBit i = true ∧ ∀ j < i, n.testBit j = false := by
    intro k
    induction k with
    | zero =>
        rintro n base ⟨m, hm, htb⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨0, by omega, by simp [khCtzBin], htb, fun j hj => by omega⟩
    | succ k ih =>
        rintro n base ⟨m, hm, htb⟩
        unfold khCtzBin
        dsimp only
        have hsh : Nat.shiftLeft 1 k = 2 ^ k := Nat.one_shiftLeft k
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        cases hb : Nat.beq (Nat.shiftLeft (Nat.shiftRight n (Nat.shiftLeft 1 k)) (Nat.shiftLeft 1 k)) n
        · dsimp only
          have h_ex : ∃ m' < 2 ^ k, n.testBit m' = true := by
            by_contra h_none
            have h_all : ∀ j < Nat.shiftLeft 1 k, n.testBit j = false := by
              rw [hsh]
              intro j hj
              cases hnj : n.testBit j
              · rfl
              · exact absurd ⟨j, hj, hnj⟩ h_none
            have htrue := (h_low_zero n (Nat.shiftLeft 1 k)).mpr h_all
            rw [hb] at htrue
            cases htrue
          obtain ⟨i, hi_lt, hi_eq, hi_tb, hi_min⟩ := ih n base h_ex
          exact ⟨i, by omega, hi_eq, hi_tb, hi_min⟩
        · dsimp only
          have h_zero := (h_low_zero n (Nat.shiftLeft 1 k)).mp hb
          rw [hsh] at h_zero
          have hm_ge : 2 ^ k ≤ m := by
            by_contra hlt
            have hf := h_zero m (by omega)
            rw [htb] at hf
            cases hf
          have hm'_lt : m - 2 ^ k < 2 ^ k := by omega
          have hm'_tb : (Nat.shiftRight n (Nat.shiftLeft 1 k)).testBit (m - 2 ^ k) = true := by
            change (n >>> (1 <<< k)).testBit (m - 2 ^ k) = true
            rw [Nat.testBit_shiftRight]
            change n.testBit (Nat.shiftLeft 1 k + (m - 2 ^ k)) = true
            rw [hsh, (by omega : 2 ^ k + (m - 2 ^ k) = m)]
            exact htb
          obtain ⟨i0, hi0_lt, hi0_eq, hi0_tb, hi0_min⟩ :=
            ih (Nat.shiftRight n (Nat.shiftLeft 1 k)) (Nat.add base (Nat.shiftLeft 1 k)) ⟨m - 2 ^ k, hm'_lt, hm'_tb⟩
          refine ⟨2 ^ k + i0, by omega, ?_, ?_, ?_⟩
          · change khCtzBin k (Nat.shiftRight n (Nat.shiftLeft 1 k)) (Nat.add base (Nat.shiftLeft 1 k)) =
              base + (2 ^ k + i0)
            rw [hi0_eq]
            change base + Nat.shiftLeft 1 k + i0 = base + (2 ^ k + i0)
            rw [hsh]
            omega
          · change (n >>> (1 <<< k)).testBit i0 = true at hi0_tb
            rw [Nat.testBit_shiftRight] at hi0_tb
            change n.testBit (Nat.shiftLeft 1 k + i0) = true at hi0_tb
            rw [hsh] at hi0_tb
            exact hi0_tb
          · intro j hj
            by_cases hj_lt : j < 2 ^ k
            · exact h_zero j hj_lt
            · have hj0 := hi0_min (j - 2 ^ k) (by omega)
              change (n >>> (1 <<< k)).testBit (j - 2 ^ k) = false at hj0
              rw [Nat.testBit_shiftRight] at hj0
              change n.testBit (Nat.shiftLeft 1 k + (j - 2 ^ k)) = false at hj0
              rw [hsh, (by omega : 2 ^ k + (j - 2 ^ k) = j)] at hj0
              exact hj0
  have c27 : ∀ qm : ℕ, qm ≠ 0 → qm < 2 ^ 65536 →
      let qId := khCtzBin 16 qm 0
      qId < 65536 ∧ qm.testBit qId = true ∧ Nat.shiftLeft 1 qId ≤ qm ∧
      ∀ j : ℕ, (Nat.sub qm (Nat.shiftLeft 1 qId)).testBit j = (qm.testBit j && !decide (j = qId)) := by
    intro qm hqm0 hqm_lt
    dsimp only
    have h2_16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    have h_ex : ∃ m < 2 ^ 16, qm.testBit m = true := by
      by_contra h_none
      apply hqm0
      apply Nat.eq_of_testBit_eq
      intro j
      have h0j : (0 : ℕ).testBit j = false := Nat.testBit_lt_two_pow (by positivity)
      rw [h0j]
      by_cases hj : j < 2 ^ 16
      · cases hqj : qm.testBit j
        · rfl
        · exact absurd ⟨j, hj, hqj⟩ h_none
      · rw [h2_16] at hj
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hqm_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨i, hi_lt, hi_eq, hi_tb, hi_min⟩ := h_ctz 16 qm 0 h_ex
    clear hqm_lt
    rw [zero_add] at hi_eq
    rw [hi_eq]
    have hi65536 : i < 65536 := by omega
    have h_pow_le : Nat.shiftLeft 1 i ≤ qm := by
      change 1 <<< i ≤ qm
      rw [Nat.one_shiftLeft]
      by_contra hlt
      have hf := Nat.testBit_lt_two_pow (by omega : qm < 2 ^ i)
      rw [hi_tb] at hf
      cases hf
    let hi := qm >>> (i + 1)
    have h_qm_decomp : qm = (hi <<< (i + 1)) + (1 <<< i) := by
      have h_fact : qm = (2 * hi + 1) <<< i := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_shiftLeft]
        by_cases hj_lt : j < i
        · rw [decide_eq_false (by omega), Bool.false_and, hi_min j hj_lt]
        · by_cases hj_eq : j = i
          · rw [hj_eq, decide_eq_true (by omega), Bool.true_and, Nat.sub_self, hi_tb, Nat.testBit_zero]
            exact (decide_eq_true (by omega)).symm
          · rw [decide_eq_true (by omega), Bool.true_and]
            have hstep : j - i = (j - i - 1) + 1 := by omega
            rw [hstep, Nat.testBit_succ, (by omega : (2 * hi + 1) / 2 = hi)]
            dsimp only [hi]
            rw [Nat.testBit_shiftRight, (by omega : (i + 1) + (j - i - 1) = j)]
      rw [h_fact]
      simp only [Nat.shiftLeft_eq, pow_succ]
      ring
    have h_sub_eq : Nat.sub qm (Nat.shiftLeft 1 i) = hi <<< (i + 1) := by
      change qm - (1 <<< i) = hi <<< (i + 1)
      rw [h_qm_decomp, Nat.add_sub_cancel]
    refine ⟨hi65536, hi_tb, h_pow_le, ?_⟩
    intro j
    rw [h_sub_eq, Nat.testBit_shiftLeft]
    by_cases hj_lt : j < i
    · rw [decide_eq_false (by omega), Bool.false_and, hi_min j hj_lt, Bool.false_and]
    · by_cases hj_eq : j = i
      · rw [hj_eq, decide_eq_false (by omega), Bool.false_and, decide_eq_true rfl, Bool.not_true, Bool.and_false]
      · rw [decide_eq_true (by omega), Bool.true_and, decide_eq_false hj_eq, Bool.not_false, Bool.and_true]
        dsimp only [hi]
        rw [Nat.testBit_shiftRight, (by omega : (i + 1) + (j - (i + 1)) = j)]

  
  have h_norm_red : ∀ f : KhFrac, IsNormFrac f → IsReducedPosFrac f ∧ khFracToRat f ≠ 0 := by
    rintro _ ⟨p, n, d, hn0, hd0, rfl⟩
    have h_red : IsReducedPosFrac (khFracNormSigned p n d) := by
      unfold khFracNormSigned
      have hn_f : Nat.beq n 0 = false := Bool.eq_false_iff.mpr (fun h => hn0 (Nat.beq_eq.mp h))
      have hd_f : Nat.beq d 0 = false := Bool.eq_false_iff.mpr (fun h => hd0 (Nat.beq_eq.mp h))
      rw [hn_f, hd_f]
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      cases hd1 : Nat.beq d 1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hg1 : Nat.beq (Nat.gcd n d) 1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hg_pos : 0 < Nat.gcd n d := by
            by_contra hg0
            have h0 : Nat.gcd n d = 0 := by omega
            have hdvd := Nat.gcd_dvd_left n d
            rw [h0] at hdvd
            rcases hdvd with ⟨k, hk⟩
            omega
          refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n d)) hg_pos,
                  Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n d)) hg_pos, ?_⟩
          rw [Nat.gcd_div (Nat.gcd_dvd_left n d) (Nat.gcd_dvd_right n d)]
          exact Nat.div_self hg_pos
        · simp only [↓reduceIte]
          exact ⟨Nat.pos_of_ne_zero hn0, Nat.pos_of_ne_zero hd0, Nat.beq_eq.mp hg1⟩
      · simp only [↓reduceIte]
        exact ⟨Nat.pos_of_ne_zero hn0, le_refl 1, Nat.gcd_one_right n⟩
    refine ⟨h_red, ?_⟩
    rcases kf : khFracNormSigned p n d with ⟨pf, nf, df⟩
    rw [kf] at h_red
    have hpos : (0 : ℚ) < (nf : ℚ) / (df : ℚ) :=
      div_pos (by exact_mod_cast h_red.1) (by exact_mod_cast h_red.2.1)
    unfold khFracToRat
    cases pf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

  have h_half_red : ∀ z : ℤ, z ≠ 0 →
      IsReducedPosFrac (khHalfIntToFrac z) ∧ khFracToRat (khHalfIntToFrac z) = (z : ℚ) / 2 := by
    intro z hz
    have h_sgn : (if khIntNonneg z then (z.natAbs : ℚ) else -(z.natAbs : ℚ)) = (z : ℚ) := by
      cases z with
      | ofNat m => simp [khIntNonneg]
      | negSucc m => simp [khIntNonneg]
    have hmag_pos : 1 ≤ z.natAbs := by omega
    have hand : Nat.land z.natAbs 1 = z.natAbs % 2 := Nat.and_one_is_mod z.natAbs
    have hshr : Nat.shiftRight z.natAbs 1 = z.natAbs / 2 := by
      change z.natAbs >>> 1 = z.natAbs / 2 ^ 1; exact Nat.shiftRight_eq_div_pow z.natAbs 1
    unfold khHalfIntToFrac
    dsimp only
    cases hev : Nat.beq (Nat.land z.natAbs 1) 0
    · dsimp only
      have hmod1 : z.natAbs % 2 = 1 := by
        have hne : z.natAbs % 2 ≠ 0 := by
          intro h0; rw [hand, h0] at hev; cases hev
        omega
      have hgcd : Nat.gcd z.natAbs 2 = 1 := by
        rw [Nat.gcd_comm, Nat.gcd_rec 2 z.natAbs, hmod1]
        rfl
      refine ⟨⟨hmag_pos, show 1 ≤ 2 by decide, hgcd⟩, ?_⟩
      unfold khFracToRat
      dsimp only
      rw [← h_sgn]
      cases khIntNonneg z <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    · dsimp only
      have hmod0 : z.natAbs % 2 = 0 := by rw [← hand]; exact Nat.beq_eq.mp hev
      rw [hshr]
      dsimp only [IsReducedPosFrac]
      refine ⟨⟨by omega, le_refl 1, Nat.gcd_one_right _⟩, ?_⟩
      have h2q : (z.natAbs : ℚ) = 2 * ((z.natAbs / 2 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : z.natAbs = 2 * (z.natAbs / 2))
      unfold khFracToRat
      dsimp only
      rw [← h_sgn, h2q]
      cases khIntNonneg z <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

  have h_red_inj : ∀ a b : KhFrac,
      IsReducedPosFrac a → IsReducedPosFrac b → khFracToRat a = khFracToRat b → a = b := by
    rintro ⟨pa, na, da⟩ ⟨pb, nb, db⟩ ha hb heq
    have hpa : (0 : ℚ) < (na : ℚ) / (da : ℚ) :=
      div_pos (by exact_mod_cast ha.1) (by exact_mod_cast ha.2.1)
    have hpb : (0 : ℚ) < (nb : ℚ) / (db : ℚ) :=
      div_pos (by exact_mod_cast hb.1) (by exact_mod_cast hb.2.1)
    unfold khFracToRat at heq
    dsimp only at heq
    have hp : pa = pb := by
      cases pa <;> cases pb <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;> first | rfl | linarith
    subst hp
    have hdiv : (na : ℚ) / (da : ℚ) = (nb : ℚ) / (db : ℚ) := by
      cases pa <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;> linarith
    have hda1 : 1 ≤ da := ha.2.1
    have hdb1 : 1 ≤ db := hb.2.1
    have hda0 : (da : ℚ) ≠ 0 := by exact_mod_cast (by omega : da ≠ 0)
    have hdb0 : (db : ℚ) ≠ 0 := by exact_mod_cast (by omega : db ≠ 0)
    rw [div_eq_div_iff hda0 hdb0] at hdiv
    have hmul : na * db = nb * da := by exact_mod_cast hdiv
    have hcop_a : Nat.Coprime na da := ha.2.2
    have hcop_b : Nat.Coprime nb db := hb.2.2
    have h_ab : na ∣ nb := hcop_a.dvd_of_dvd_mul_right ⟨db, hmul.symm⟩
    have h_ba : nb ∣ na := hcop_b.dvd_of_dvd_mul_right ⟨da, hmul⟩
    have hna : na = nb := Nat.dvd_antisymm h_ab h_ba
    subst hna
    have hda : da = db := by
      have : 1 ≤ na := ha.1
      nlinarith
    subst hda
    rfl

  have h_get_even : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α) (m : ℕ),
      1 ≤ m → khTrieGet (.node v l r) (2 * m) = khTrieGet l m := by
    intro α v l r m hm
    conv_lhs => simp only [khTrieGet]
    have hb0 : Nat.beq (2 * m) 0 = false := by
      cases h : Nat.beq (2 * m) 0
      · rfl
      · have := Nat.beq_eq.mp h; omega
    have hpar : Nat.beq ((2 * m) &&& 1) 0 = true := by
      rw [Nat.and_one_is_mod, (by omega : 2 * m % 2 = 0)]; rfl
    have hshr : (2 * m) >>> 1 = m := by
      rw [Nat.shiftRight_eq_div_pow]; simp
    rw [hb0, hpar, hshr]
    simp only [Bool.false_eq_true, ↓reduceIte]
  have h_get_odd : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α) (m : ℕ),
      khTrieGet (.node v l r) (2 * m + 1) = khTrieGet r m := by
    intro α v l r m
    conv_lhs => simp only [khTrieGet]
    have hb0 : Nat.beq (2 * m + 1) 0 = false := by
      cases h : Nat.beq (2 * m + 1) 0
      · rfl
      · have := Nat.beq_eq.mp h; omega
    have hpar : Nat.beq ((2 * m + 1) &&& 1) 0 = false := by
      rw [Nat.and_one_is_mod, (by omega : (2 * m + 1) % 2 = 1)]; rfl
    have hshr : (2 * m + 1) >>> 1 = m := by
      rw [Nat.shiftRight_eq_div_pow]; simp; omega
    rw [hb0, hpar, hshr]
    simp only [Bool.false_eq_true, ↓reduceIte]
  have h_left_zero : ∀ {α : Type} (l : KhNatTrie α),
      (∀ vl ll rl, l = .node vl ll rl → vl = none) → khTrieGet l 0 = none := by
    intro α l hl
    cases l with
    | empty => rfl
    | node vl ll rl => exact hl vl ll rl rfl
  have h_can_empty : ∀ {α : Type} (t : KhNatTrie α),
      IsCanonicalTrie t → (∀ k, khTrieGet t k = none) → t = .empty := by
    intro α t
    induction t with
    | empty => intros; rfl
    | node v l r ihl ihr =>
        intro hcan hall
        have hv : v = none := hall 0
        have hl : l = .empty := by
          apply ihl hcan.2.2.1
          intro m
          cases m with
          | zero => exact h_left_zero l hcan.2.1
          | succ m' =>
              rw [← h_get_even v l r (m' + 1) (by omega)]
              exact hall (2 * (m' + 1))
        have hr : r = .empty := by
          apply ihr hcan.2.2.2
          intro m
          rw [← h_get_odd v l r m]
          exact hall (2 * m + 1)
        exact absurd ⟨hv, hl, hr⟩ hcan.1
  have h_can_ext : ∀ {α : Type} (t1 t2 : KhNatTrie α),
      IsCanonicalTrie t1 → IsCanonicalTrie t2 →
      (∀ k, khTrieGet t1 k = khTrieGet t2 k) → t1 = t2 := by
    intro α t1
    induction t1 with
    | empty =>
        intro t2 _ hcan2 heq
        exact (h_can_empty t2 hcan2 (fun k => (heq k).symm)).symm
    | node v1 l1 r1 ihl ihr =>
        intro t2 hcan1 hcan2 heq
        cases t2 with
        | empty =>
            exact h_can_empty (.node v1 l1 r1) hcan1 heq
        | node v2 l2 r2 =>
            have hv : v1 = v2 := heq 0
            have hl : l1 = l2 := by
              apply ihl l2 hcan1.2.2.1 hcan2.2.2.1
              intro m
              cases m with
              | zero => rw [h_left_zero l1 hcan1.2.1, h_left_zero l2 hcan2.2.1]
              | succ m' =>
                  rw [← h_get_even v1 l1 r1 (m' + 1) (by omega),
                      ← h_get_even v2 l2 r2 (m' + 1) (by omega)]
                  exact heq (2 * (m' + 1))
            have hr : r1 = r2 := by
              apply ihr r2 hcan1.2.2.2 hcan2.2.2.2
              intro m
              rw [← h_get_odd v1 l1 r1 m, ← h_get_odd v2 l2 r2 m]
              exact heq (2 * m + 1)
            rw [hv, hl, hr]

  have c28 : ∀ (dTr : KhNatTrie ℤ) (sTr : KhNatTrie KhFrac),
      IsCanonicalTrie dTr → IsCanonicalTrie sTr →
      (∀ k z, khTrieGet dTr k = some z → z ≠ 0) →
      (∀ k f, khTrieGet sTr k = some f → IsNormFrac f) →
      (∀ k : ℕ, khFracToRat ((khTrieGet sTr k).getD khFracZero) = (((khTrieGet dTr k).getD 0 : ℚ) / 2)) →
      (khTrieIsNil dTr = true ↔ sTr = .empty) ∧
      (khTrieToList dTr).map (fun kv => (kv.1, khHalfIntToFrac kv.2)) = khTrieToList sTr := by
    let trMap : KhNatTrie ℤ → KhNatTrie KhFrac :=
      fun t => KhNatTrie.rec .empty (fun v _ _ l' r' => .node (v.map khHalfIntToFrac) l' r') t
    have h_trMap_empty : ∀ t : KhNatTrie ℤ, trMap t = .empty ↔ t = .empty := by
      intro t
      cases t with
      | empty => simp [trMap]
      | node v l r =>
          change KhNatTrie.node (v.map khHalfIntToFrac) (trMap l) (trMap r) = KhNatTrie.empty ↔
            KhNatTrie.node v l r = KhNatTrie.empty
          simp
    have h_trMap_can : ∀ t : KhNatTrie ℤ, IsCanonicalTrie t → IsCanonicalTrie (trMap t) := by
      intro t
      induction t with
      | empty => intro _; trivial
      | node v l r ihl ihr =>
          intro hc
          change IsCanonicalTrie (.node (v.map khHalfIntToFrac) (trMap l) (trMap r))
          refine ⟨?_, ?_, ihl hc.2.2.1, ihr hc.2.2.2⟩
          · rintro ⟨hv, hl, hr⟩
            apply hc.1
            refine ⟨?_, (h_trMap_empty l).mp hl, (h_trMap_empty r).mp hr⟩
            cases v <;> simp at hv <;> rfl
          · intro vl' ll' rl' hl'
            cases l with
            | empty => cases hl'
            | node vl ll rl =>
                change KhNatTrie.node (vl.map khHalfIntToFrac) (trMap ll) (trMap rl) =
                  KhNatTrie.node vl' ll' rl' at hl'
                simp only [KhNatTrie.node.injEq] at hl'
                rw [← hl'.1, hc.2.1 vl ll rl rfl]
                rfl
    have h_trMap_get : ∀ (t : KhNatTrie ℤ) (k : ℕ),
        khTrieGet (trMap t) k = (khTrieGet t k).map khHalfIntToFrac := by
      intro t
      induction t with
      | empty => intro k; rfl
      | node v l r ihl ihr =>
          intro k
          change khTrieGet (KhNatTrie.node (v.map khHalfIntToFrac) (trMap l) (trMap r)) k =
            (khTrieGet (KhNatTrie.node v l r) k).map khHalfIntToFrac
          simp only [khTrieGet]
          split_ifs with h0 hp
          · rfl
          · exact ihl (k >>> 1)
          · exact ihr (k >>> 1)
    have h_trMap_aux : ∀ (t : KhNatTrie ℤ) (base mult : ℕ) (acc : List (ℕ × ℤ)),
        khTrieToListAux (trMap t) base mult (acc.map (fun kv => (kv.1, khHalfIntToFrac kv.2))) =
          (khTrieToListAux t base mult acc).map (fun kv => (kv.1, khHalfIntToFrac kv.2)) := by
      intro t
      induction t with
      | empty => intros; rfl
      | node v l r ihl ihr =>
          intro base mult acc
          change khTrieToListAux (KhNatTrie.node (v.map khHalfIntToFrac) (trMap l) (trMap r))
            base mult (acc.map (fun kv => (kv.1, khHalfIntToFrac kv.2))) =
            (khTrieToListAux (KhNatTrie.node v l r) base mult acc).map
              (fun kv => (kv.1, khHalfIntToFrac kv.2))
          simp only [khTrieToListAux]
          rw [ihr (base + mult) (mult <<< 1) acc,
              ihl base (mult <<< 1) (khTrieToListAux r (base + mult) (mult <<< 1) acc)]
          cases v <;> rfl
    intro dTr sTr hCanD hCanS hNzD hNormS hRat
    have hs_eq : sTr = trMap dTr := by
      apply h_can_ext sTr (trMap dTr) hCanS (h_trMap_can dTr hCanD)
      intro k
      rw [h_trMap_get]
      have hrk := hRat k
      have hfz : khFracToRat khFracZero = 0 := by norm_num [khFracZero, khFracToRat]
      cases hs : khTrieGet sTr k <;> cases hd : khTrieGet dTr k
      · rfl
      · rename_i z
        rw [hs, hd] at hrk
        dsimp only [Option.getD] at hrk
        rw [hfz] at hrk
        have hz0 : (z : ℚ) = 0 := by linarith
        exact absurd (by exact_mod_cast hz0) (hNzD k z hd)
      · rename_i f
        rw [hs, hd] at hrk
        dsimp only [Option.getD] at hrk
        norm_num at hrk
        exact absurd hrk (h_norm_red f (hNormS k f hs)).2
      · rename_i f z
        rw [hs, hd] at hrk
        dsimp only [Option.getD, Option.map] at hrk ⊢
        obtain ⟨hred_f, _⟩ := h_norm_red f (hNormS k f hs)
        obtain ⟨hred_h, hrat_h⟩ := h_half_red z (hNzD k z hd)
        rw [← hrat_h] at hrk
        exact congrArg some (h_red_inj f (khHalfIntToFrac z) hred_f hred_h hrk)
    subst hs_eq
    constructor
    · cases dTr with
      | empty => simp [khTrieIsNil, trMap]
      | node v l r =>
          change false = true ↔
            KhNatTrie.node (v.map khHalfIntToFrac) (trMap l) (trMap r) = KhNatTrie.empty
          simp
    · exact (h_trMap_aux dTr 0 1 []).symm

  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
         c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩

