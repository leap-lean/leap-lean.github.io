import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part07
import Submission.PiccirilloComputation.Part22

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem khfa_header_and_bb_pack_spec : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec →
    (∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) (hdr : KhAttachHeader5),
      WellFormedTangle5 T →
      khBuildAttachHeader5 T c win = some hdr →
      khfaValidHeader5 T c win hdr) ∧
    (∀ (qds : List (ℕ × ℕ × ℕ × ℕ)) (scaleWt : ℕ) (bbV : KhVec16 ℕ) (bbM : ℕ),
      1 ≤ scaleWt →
      khPackQuadsByBB qds scaleWt (khVec16Const 0) 0 = some (bbV, bbM) →
      khfaIsPackedQuadList qds scaleWt (khExtractBBVecAux 16 bbM bbV [])) :=
by
  intro hTF hData hPrim
  
  have hTrieGetSet : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
      khTrieGet (khTrieSet t k val) k' = if k' = k then val else khTrieGet t k' := by
    obtain ⟨_, _, _, _, h, _⟩ := hTF; exact h
  have hEncInj : Function.Injective khEncodeInt := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hTF; exact h
  have hIntEq : ∀ a b : ℤ, khIntEq a b = true ↔ a = b := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hTF; exact h
  have hReifyNat : ∀ n : ℕ, khReifyNat n = some n ∧ khPingBigNat n = some n := hData.2.1
  have hReifyInt : ∀ z : ℤ, khReifyInt z = some z ∧ khPingBigInt z = some z := hData.2.2.1
  have hReifyMatching : ∀ M : KhMatching, khReifyMatching M = some M := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hReifySmooth : ∀ sm : KhSmoothData, khReifySmooth sm = some sm := by
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hReifyComb : ∀ {α : Type} (ra : α → Option α), (∀ x, ra x = some x) →
      (∀ x, khForceOpt ra x = some x) ∧ (∀ o, khReifyOpt ra o = some o) ∧
      (∀ xs, khReifyHead ra xs = some xs) ∧ (∀ xs, khReifyList ra xs = some xs) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hReifyPair : ∀ {α β : Type} (ra : α → Option α) (rb : β → Option β),
      (∀ x, ra x = some x) → (∀ y, rb y = some y) → ∀ p : α × β, khReifyPair ra rb p = some p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hVec16Const : ∀ {α : Type} (d : α) (i : ℕ), khVec16Get (khVec16Const d) i = d := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hVec16Set : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
      ∀ (v : KhVec16 α) (i : ℕ) (x : α),
        khVec16SetOpt rf v i x = some (khVec16Set rf v i x) ∧
        (i < 16 → ∀ j < 16, khVec16Get (khVec16Set rf v i x) j = if j = i then x else khVec16Get v j) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hVec256Set : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
      ∀ (v : KhVec256 α) (i : ℕ) (x : α),
        khVec256SetOpt rf v i x = some (khVec256Set rf v i x) ∧
        (i < 256 → ∀ j < 256, khVec256Get (khVec256Set rf v i x) j = if j = i then x else khVec256Get v j) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hTrieGetFast : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ), khTrieGetFast t k = khTrieGet t k := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hStrictSet : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
      ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α),
        khStrictSetForceOpt rf t k val = some (khTrieSet t k val) ∧
        khStrictSet rf t k val = khTrieSet t k val := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hBitSetClear : ∀ mask i j : ℕ,
      (khBitSet mask i).testBit j = (if j = i then true else mask.testBit j) ∧
      (khBitClear mask i).testBit j = (if j = i then false else mask.testBit j) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hCtzBin : ∀ (k mask : ℕ), (∃ m < 2 ^ k, mask.testBit m = true) →
      let i := khCtzBin k mask 0
      i < 2 ^ k ∧ mask.testBit i = true ∧ (∀ j < i, mask.testBit j = false) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hWordU16 : ∀ (u : ℕ → ℕ), (∀ m < 64, u m < 65536) →
      khWord64OfU16 u < 2 ^ 1024 ∧
      (∀ m < 64, khLaneU16 (khWord64OfU16 u) m = u m) ∧
      ((khWord64OfU16 u : ℤ) = ∑ m ∈ Finset.range 64, (u m : ℤ) * (2 : ℤ) ^ (16 * m)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hData; exact h
  have hSortFast : ∀ xs : List ℕ,
      sortNatListFast xs = sortNatList xs ∧ sortNatListSmall xs = sortNatList xs ∧
      khDedupSortedNatFast xs = khDedupSortedNat xs := hPrim.1
  have hPopFast : ∀ bits : ℕ, bits < 65536 → khPopcountFast bits = khPopcount bits := hPrim.2.2.1
  have hMatchEq : ∀ M1 M2 : KhMatching, khMatchingEq M1 M2 = true ↔ M1 = M2 := hPrim.2.2.2.1
  have hInsInt : ∀ (z : ℤ) (zs : List ℤ), List.Pairwise (· < ·) zs →
      List.Pairwise (· < ·) (khInsertIntSorted z zs) ∧
      ∀ w : ℤ, w ∈ khInsertIntSorted z zs ↔ (w = z ∨ w ∈ zs) := hPrim.2.2.2.2.1
  have hSmoothFast : ∀ bPrev M c res, khSmoothCrossingFast bPrev M c res = khSmoothCrossing bPrev M c res :=
    hPrim.2.2.2.2.2.2.2.1
  clear hTF hData hPrim
  
  have hShLEq : ∀ a b : ℕ, Nat.shiftLeft a b = a * 2 ^ b := fun a b => Nat.shiftLeft_eq a b
  have hLane16Set : ∀ (w idx val q : ℕ), val < 65536 → (∀ k < 16, w.testBit (16 * idx + k) = false) →
      Nat.land (Nat.shiftRight (Nat.lor w (Nat.shiftLeft val (Nat.shiftLeft idx 4))) (Nat.shiftLeft q 4)) 65535 =
        if q = idx then val else Nat.land (Nat.shiftRight w (Nat.shiftLeft q 4)) 65535 := by
    intro w idx val q hval hw
    have hShIdx : Nat.shiftLeft idx 4 = 16 * idx := by rw [hShLEq]; omega
    have hShQ : Nat.shiftLeft q 4 = 16 * q := by rw [hShLEq]; omega
    by_cases hEq : q = idx
    · subst hEq
      rw [if_pos rfl]
      change (((w ||| (val <<< (Nat.shiftLeft q 4))) >>> (Nat.shiftLeft q 4)) &&& 65535) = val
      rw [hShQ]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk16 : k < 16
      · have hMaskT : (65535 : ℕ).testBit k = true := by interval_cases k <;> decide
        have hGe : decide (16 * q + k ≥ 16 * q) = true := decide_eq_true (by omega)
        have hSub : 16 * q + k - 16 * q = k := by omega
        rw [hMaskT, Bool.and_true, hw k hk16, Bool.false_or, hGe, Bool.true_and, hSub]
      · have hPow : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hMaskF : (65535 : ℕ).testBit k = false := Nat.testBit_lt_two_pow (by omega)
        have hValF : val.testBit k = false := Nat.testBit_lt_two_pow (by omega)
        rw [hMaskF, Bool.and_false, hValF]
    · rw [if_neg hEq]
      change (((w ||| (val <<< (Nat.shiftLeft idx 4))) >>> (Nat.shiftLeft q 4)) &&& 65535) =
        ((w >>> (Nat.shiftLeft q 4)) &&& 65535)
      rw [hShIdx, hShQ]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
          Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk16 : k < 16
      · by_cases hLt : q < idx
        · have hGeF : decide (16 * q + k ≥ 16 * idx) = false := by rw [decide_eq_false_iff_not]; omega
          rw [hGeF, Bool.false_and, Bool.or_false]
        · have hGt : idx < q := by omega
          have hPow : 2 ^ 16 ≤ 2 ^ (16 * q + k - 16 * idx) := Nat.pow_le_pow_right (by omega) (by omega)
          have hValF : val.testBit (16 * q + k - 16 * idx) = false := Nat.testBit_lt_two_pow (by omega)
          rw [hValF, Bool.and_false, Bool.or_false]
      · have hPow : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hMaskF : (65535 : ℕ).testBit k = false := Nat.testBit_lt_two_pow (by omega)
        rw [hMaskF, Bool.and_false, Bool.and_false]
  have hBle : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := by
    intro a
    induction a with
    | zero => intro b; simp [Nat.ble]
    | succ a ih =>
      intro b; cases b with
      | zero => simp [Nat.ble]
      | succ b => simp [Nat.ble, ih b]
  have hBleFalse : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b; rw [← Bool.not_eq_true, hBle]; omega
  have hBeq : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := by
    intro a
    induction a with
    | zero => intro b; cases b <;> simp [Nat.beq]
    | succ a ih =>
      intro b; cases b with
      | zero => simp [Nat.beq]
      | succ b => simp [Nat.beq, ih b]
  have hBeqFalse : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b; rw [← Bool.not_eq_true, hBeq]

  have hTestBit0Mod : ∀ x y : ℕ, x % 2 = y % 2 → x.testBit 0 = y.testBit 0 := by
    intro x y hmod
    have hAnd : (1 &&& (x >>> 0)) = (1 &&& (y >>> 0)) := by
      rw [Nat.shiftRight_zero, Nat.shiftRight_zero, Nat.and_comm 1 x, Nat.and_comm 1 y]
      change x &&& (2 ^ 1 - 1) = y &&& (2 ^ 1 - 1)
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      simpa using hmod
    unfold Nat.testBit
    rw [hAnd]

  have hSlot4Pack : ∀ idx b : ℕ, b < 4 → Nat.lor (Nat.shiftLeft idx 2) b = 4 * idx + b := by
    intro idx b hb
    change ((idx <<< 2) ||| b) = 4 * idx + b
    apply Nat.eq_of_testBit_eq
    intro k
    rcases k with _ | _ | m
    · simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
      have h0 : decide (0 ≥ 2) = false := by decide
      rw [h0, Bool.false_and, Bool.false_or]
      exact (hTestBit0Mod (4 * idx + b) b (by omega)).symm
    · change ((idx <<< 2) ||| b).testBit 1 = (4 * idx + b).testBit 1
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : decide (1 ≥ 2) = false := by decide
      rw [h1, Bool.false_and, Bool.false_or]
      have hL : b.testBit (1 + 0) = (b >>> 1).testBit 0 := (@Nat.testBit_shiftRight 1 0 b).symm
      have hR : (4 * idx + b).testBit (1 + 0) = ((4 * idx + b) >>> 1).testBit 0 :=
        (@Nat.testBit_shiftRight 1 0 (4 * idx + b)).symm
      change b.testBit (1 + 0) = (4 * idx + b).testBit (1 + 0)
      rw [hL, hR, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact hTestBit0Mod (b / 2 ^ 1) ((4 * idx + b) / 2 ^ 1) (by omega)
    · have hkEq : m + 1 + 1 = 2 + m := by omega
      rw [hkEq]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hbPow : b < 2 ^ (2 + m) := by
        have h4 : 2 ^ 2 ≤ 2 ^ (2 + m) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Nat.testBit_lt_two_pow hbPow]
      have hge : decide (2 + m ≥ 2) = true := decide_eq_true (by omega)
      rw [hge, Bool.true_and, Bool.or_false]
      have hsub : 2 + m - 2 = m := by omega
      rw [hsub]
      rw [← @Nat.testBit_shiftRight 2 m (4 * idx + b), Nat.shiftRight_eq_div_pow]
      have hdiv : (4 * idx + b) / 2 ^ 2 = idx := by omega
      rw [hdiv]

  have hSlot16Unpack : ∀ s : ℕ, s < 16 → Nat.shiftRight s 2 = s / 4 ∧ Nat.land s 3 = s % 4 := by
    intro s hs
    interval_cases s <;> decide

  have hLane16Zero : ∀ w q : ℕ, (∀ k ≥ 16 * q, w.testBit k = false) → khLaneU16 w q = 0 := by
    intro w q hw
    unfold khLaneU16
    apply Nat.eq_of_testBit_eq
    intro j
    change ((w >>> (Nat.shiftLeft q 4)) &&& 65535).testBit j = (0 : ℕ).testBit j
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hsh : Nat.shiftLeft q 4 = 16 * q := by rw [hShLEq]; omega
    rw [hsh, hw (16 * q + j) (by omega), Bool.false_and, Nat.zero_testBit]

  have hLane16Write : ∀ w idx val : ℕ, val < 65536 → (∀ k ≥ 16 * idx, w.testBit k = false) →
      let w' := Nat.lor w (Nat.shiftLeft val (Nat.shiftLeft idx 4))
      (∀ q : ℕ, khLaneU16 w' q = if q = idx then val else khLaneU16 w q) ∧
      (∀ k ≥ 16 * (idx + 1), w'.testBit k = false) := by
    intro w idx val hval hw
    refine ⟨?_, ?_⟩
    · intro q
      exact hLane16Set w idx val q hval (fun k _ => hw (16 * idx + k) (by omega))
    · intro k hk
      change (w ||| (val <<< (Nat.shiftLeft idx 4))).testBit k = false
      rw [Nat.testBit_or, hw k (by omega), Bool.false_or, Nat.testBit_shiftLeft]
      have hsh : Nat.shiftLeft idx 4 = 16 * idx := by rw [hShLEq]; omega
      rw [hsh]
      have hpow : val < 2 ^ (k - 16 * idx) := by
        have h16 : 2 ^ 16 ≤ 2 ^ (k - 16 * idx) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Nat.testBit_lt_two_pow hpow, Bool.and_false]

  
  
  
  have hConj2 : ∀ (qds : List (ℕ × ℕ × ℕ × ℕ)) (scaleWt : ℕ) (bbV : KhVec16 ℕ) (bbM : ℕ),
      1 ≤ scaleWt →
      khPackQuadsByBB qds scaleWt (khVec16Const 0) 0 = some (bbV, bbM) →
      khfaIsPackedQuadList qds scaleWt (khExtractBBVecAux 16 bbM bbV []) := by
    intro qds scaleWt bbV bbM hScale hPack
    have hWordZero : khWord64OfU16 (fun _ => 0) = 0 := by
      have hZ := (hWordU16 (fun _ => 0) (fun _ _ => Nat.zero_lt_succ 65535)).2.2
      have hRhs : (∑ m ∈ Finset.range 64, ((0 : ℕ) : ℤ) * (2 : ℤ) ^ (16 * m)) = 0 := by simp
      exact Int.ofNat.inj (hZ.trans hRhs)
    have hWordNeZero : ∀ (u : ℕ → ℕ), (∀ m < 64, u m ≤ 127) →
        ∀ m₀ < 64, 0 < u m₀ → khWord64OfU16 u ≠ 0 := by
      intro u hu m₀ hm₀ hpos hEq
      have hL := (hWordU16 u (by intro m hm; have := hu m hm; omega)).2.1 m₀ hm₀
      rw [hEq] at hL
      have hL0 : khLaneU16 0 m₀ = 0 := hLane16Zero 0 m₀ (by intro k _; exact Nat.zero_testBit k)
      omega
    have hWordAdd : ∀ (u : ℕ → ℕ) (outM mag : ℕ),
        (∀ m < 64, u m ≤ 127) → outM < 64 → u outM + mag ≤ 127 →
        Nat.add (khWord64OfU16 u) (Nat.shiftLeft mag (Nat.shiftLeft outM 4)) =
          khWord64OfU16 (fun m => u m + if m = outM then mag else 0) := by
      intro u outM mag hu hout hsum
      let u' : ℕ → ℕ := fun m => u m + if m = outM then mag else 0
      have hu64 : ∀ m < 64, u m < 65536 := by intro m hm; have := hu m hm; omega
      have hu'64 : ∀ m < 64, u' m < 65536 := by
        intro m hm; dsimp [u']; split_ifs with hEq
        · subst hEq; omega
        · have := hu m hm; omega
      have hZ1 := (hWordU16 u hu64).2.2
      have hZ2 := (hWordU16 u' hu'64).2.2
      have hSh1 : Nat.shiftLeft outM 4 = 16 * outM := by rw [hShLEq]; omega
      have hSh2 : Nat.shiftLeft mag (16 * outM) = mag * 2 ^ (16 * outM) := hShLEq mag (16 * outM)
      have hSumSplit : (∑ m ∈ Finset.range 64, (u' m : ℤ) * (2 : ℤ) ^ (16 * m)) =
          (∑ m ∈ Finset.range 64, (u m : ℤ) * (2 : ℤ) ^ (16 * m)) + (mag : ℤ) * (2 : ℤ) ^ (16 * outM) := by
        have hTerm : ∀ m ∈ Finset.range 64,
            (u' m : ℤ) * (2 : ℤ) ^ (16 * m) =
              (u m : ℤ) * (2 : ℤ) ^ (16 * m) + (if m = outM then (mag : ℤ) * (2 : ℤ) ^ (16 * m) else 0) := by
          intro m _
          dsimp [u']
          split_ifs <;> push_cast <;> ring
        rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr hout]
      have hCastEq : ((Nat.add (khWord64OfU16 u) (Nat.shiftLeft mag (Nat.shiftLeft outM 4)) : ℕ) : ℤ) =
          (khWord64OfU16 u' : ℤ) := by
        change ((khWord64OfU16 u + Nat.shiftLeft mag (Nat.shiftLeft outM 4) : ℕ) : ℤ) = (khWord64OfU16 u' : ℤ)
        rw [hSh1, hSh2]
        push_cast
        rw [hZ1, hZ2, hSumSplit]
      exact Int.ofNat.inj hCastEq

    let PackInv (vec : KhVec16 ℕ) (mask : ℕ) (u_acc : ℕ → ℕ → ℕ) : Prop :=
      (∀ s < 16, (∀ m < 64, u_acc s m ≤ 127) ∧ khVec16Get vec s = khWord64OfU16 (u_acc s)) ∧
      (∀ s : ℕ, mask.testBit s = true → s < 16 ∧ ∃ m < 64, 0 < u_acc s m) ∧
      (∀ s < 16, mask.testBit s = false → ∀ m < 64, u_acc s m = 0)

    have hPackLoop : ∀ (rem : List (ℕ × ℕ × ℕ × ℕ)) (vec : KhVec16 ℕ) (mask : ℕ) (u_acc : ℕ → ℕ → ℕ),
        PackInv vec mask u_acc →
        khPackQuadsByBB rem scaleWt vec mask = some (bbV, bbM) →
        (∀ q ∈ rem, 0 < q.2.2.2 → q.1 < 4 ∧ q.2.1 < 4 ∧ q.2.2.1 < 64) ∧
        ∃ u_fin : ℕ → ℕ → ℕ,
          PackInv bbV bbM u_fin ∧
          ∀ s < 16, ∀ m < 64,
            (u_fin s m : ℚ) = (u_acc s m : ℚ) + (scaleWt : ℚ) * khfaQuadSlotSumQ rem (s / 4) (s % 4) m := by
      intro rem
      induction rem with
      | nil =>
        intro vec mask u_acc hInv hStep
        simp only [khPackQuadsByBB, Option.some.injEq, Prod.mk.injEq] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        refine ⟨(by intro _ hmem; cases hmem), ⟨u_acc, hInv, ?_⟩⟩
        intro s _ m _
        simp [khfaQuadSlotSumQ]
      | cons q rest ih =>
        rcases q with ⟨b0, b1, outM, wt⟩
        intro vec mask u_acc hInv hStep
        simp only [khPackQuadsByBB] at hStep
        cases hWt0 : Nat.beq wt 0
        · rw [hWt0] at hStep
          have hWtPos : 1 ≤ wt := by
            have := (hBeqFalse wt 0).mp hWt0; omega
          cases hOob : (Nat.ble 4 b0 || Nat.ble 4 b1 || Nat.ble 64 outM)
          · rw [hOob] at hStep
            simp only [Bool.or_eq_false_iff, hBleFalse] at hOob
            rcases hOob with ⟨⟨hb0, hb1⟩, houtM⟩
            let mag := Nat.mul scaleWt wt
            have hMagPos : 1 ≤ mag := Nat.mul_le_mul hScale hWtPos
            cases hMagHi : Nat.ble 128 mag
            · rw [hMagHi] at hStep
              let slot := Nat.lor (Nat.shiftLeft b0 2) b1
              have hSlotEq : slot = 4 * b0 + b1 := hSlot4Pack b0 b1 hb1
              have hSlotLt : slot < 16 := by omega
              have hCurW : khVec16Get vec slot = khWord64OfU16 (u_acc slot) := (hInv.1 slot hSlotLt).2
              have hUAccLe : ∀ m < 64, u_acc slot m ≤ 127 := (hInv.1 slot hSlotLt).1
              have hCurLane : Nat.land (Nat.shiftRight (khVec16Get vec slot) (Nat.shiftLeft outM 4)) 65535 =
                  u_acc slot outM := by
                change khLaneU16 (khVec16Get vec slot) outM = u_acc slot outM
                rw [hCurW]
                exact (hWordU16 (u_acc slot) (by intro m hm; have := hUAccLe m hm; omega)).2.1 outM houtM
              cases hAddOk : Nat.ble (Nat.add (Nat.land (Nat.shiftRight (khVec16Get vec slot) (Nat.shiftLeft outM 4)) 65535) mag) 127
              · rw [hAddOk] at hStep; simp at hStep
              · rw [hAddOk] at hStep
                have hSumLe : u_acc slot outM + mag ≤ 127 := by
                  have h1 := (hBle _ 127).mp hAddOk
                  rw [hCurLane] at h1
                  simpa using h1
                let nextW := Nat.add (khVec16Get vec slot) (Nat.shiftLeft mag (Nat.shiftLeft outM 4))
                let mask' := Nat.lor mask (Nat.shiftLeft 1 slot)
                have hPing : ∀ a : ℕ, khPingBigNat a = some a := fun a => (hReifyNat a).2
                have hSetV := (hVec16Set khPingBigNat hPing vec slot nextW)
                rw [hSetV.1, (hReifyNat mask').1] at hStep
                dsimp only at hStep
                let vec' := khVec16Set khPingBigNat vec slot nextW
                let u_next : ℕ → ℕ → ℕ := fun s m =>
                  if s = slot then u_acc s m + (if m = outM then mag else 0) else u_acc s m
                have hNextWEq : nextW = khWord64OfU16 (u_next slot) := by
                  have hUnextSlot : u_next slot = (fun m => u_acc slot m + if m = outM then mag else 0) := by
                    funext m; simp [u_next]
                  rw [hUnextSlot]
                  change Nat.add (khVec16Get vec slot) (Nat.shiftLeft mag (Nat.shiftLeft outM 4)) = _
                  rw [hCurW]
                  exact hWordAdd (u_acc slot) outM mag hUAccLe houtM hSumLe
                have hMask'Bit : ∀ s : ℕ, mask'.testBit s = (mask.testBit s || decide (s = slot)) := by
                  intro s
                  change (khBitSet mask slot).testBit s = _
                  rw [(hBitSetClear mask slot s).1]
                  by_cases hEq : s = slot <;> simp [hEq]
                have hInv' : PackInv vec' mask' u_next := by
                  refine ⟨?_, ?_, ?_⟩
                  · intro s hs
                    rw [hSetV.2 hSlotLt s hs]
                    by_cases hEq : s = slot
                    · subst hEq
                      refine ⟨?_, by rw [if_pos rfl, hNextWEq]⟩
                      intro m hm; dsimp [u_next]; rw [if_pos rfl]
                      split_ifs with hmEq
                      · subst hmEq; exact hSumLe
                      · have := hUAccLe m hm; omega
                    · refine ⟨?_, ?_⟩
                      · intro m hm; dsimp [u_next]; rw [if_neg hEq]; exact (hInv.1 s hs).1 m hm
                      · rw [if_neg hEq, (hInv.1 s hs).2]
                        have hFunEq : u_next s = u_acc s := by funext m; dsimp [u_next]; rw [if_neg hEq]
                        rw [hFunEq]
                  · intro s hsBit
                    rw [hMask'Bit s, Bool.or_eq_true, decide_eq_true_eq] at hsBit
                    rcases hsBit with hsOld | rfl
                    · obtain ⟨hs16, m₀, hm₀, hpos⟩ := hInv.2.1 s hsOld
                      refine ⟨hs16, m₀, hm₀, ?_⟩
                      dsimp [u_next]; split_ifs <;> omega
                    · refine ⟨hSlotLt, outM, houtM, ?_⟩
                      dsimp [u_next]; rw [if_pos rfl, if_pos rfl]; omega
                  · intro s hs hsFalse m hm
                    rw [hMask'Bit s, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hsFalse
                    dsimp [u_next]; rw [if_neg hsFalse.2]
                    exact hInv.2.2 s hs hsFalse.1 m hm
                obtain ⟨hBoundsRest, u_fin, hInvFin, hSumRest⟩ := ih vec' mask' u_next hInv' hStep
                refine ⟨?_, u_fin, hInvFin, ?_⟩
                · intro q' hq' hqPos
                  rcases List.mem_cons.mp hq' with rfl | hMem
                  · exact ⟨hb0, hb1, houtM⟩
                  · exact hBoundsRest q' hMem hqPos
                · intro s hs m hm
                  rw [hSumRest s hs m hm]
                  have hQuadCons : khfaQuadSlotSumQ ((b0, b1, outM, wt) :: rest) (s / 4) (s % 4) m =
                      (if s = slot ∧ m = outM then (wt : ℚ) else 0) + khfaQuadSlotSumQ rest (s / 4) (s % 4) m := by
                    unfold khfaQuadSlotSumQ
                    rw [List.filter_cons]
                    dsimp only
                    have hCondIff : (Nat.beq b0 (s / 4) && Nat.beq b1 (s % 4) && Nat.beq outM m) = true ↔
                        (s = slot ∧ m = outM) := by
                      simp only [Bool.and_eq_true, hBeq]
                      omega
                    by_cases hCond : s = slot ∧ m = outM
                    · rw [if_pos (hCondIff.mpr hCond), if_pos hCond]
                      simp
                    · rw [if_neg (mt hCondIff.mp hCond), if_neg hCond]
                      simp
                  rw [hQuadCons]
                  dsimp [u_next, mag]
                  by_cases hS : s = slot <;> by_cases hM : m = outM <;> simp [hS, hM] <;> push_cast <;> ring
            · rw [hMagHi] at hStep; simp at hStep
          · rw [hOob] at hStep; simp at hStep
        · rw [hWt0] at hStep
          have hWtEq : wt = 0 := (hBeq wt 0).mp hWt0
          subst hWtEq
          obtain ⟨hBoundsRest, u_fin, hInvFin, hSumRest⟩ := ih vec mask u_acc hInv hStep
          refine ⟨?_, u_fin, hInvFin, ?_⟩
          · intro q' hq' hqPos
            rcases List.mem_cons.mp hq' with rfl | hMem
            · dsimp only at hqPos; omega
            · exact hBoundsRest q' hMem hqPos
          · intro s hs m hm
            rw [hSumRest s hs m hm]
            have hZeroHead : khfaQuadSlotSumQ ((b0, b1, outM, 0) :: rest) (s / 4) (s % 4) m =
                khfaQuadSlotSumQ rest (s / 4) (s % 4) m := by
              unfold khfaQuadSlotSumQ
              rw [List.filter_cons]
              split_ifs <;> simp
            rw [hZeroHead]

    have hInitInv : PackInv (khVec16Const 0) 0 (fun _ _ => 0) := by
      refine ⟨?_, ?_, ?_⟩
      · intro s _; exact ⟨fun _ _ => Nat.zero_le 127, by rw [hVec16Const 0 s, hWordZero]⟩
      · intro s hs; simp at hs
      · intro _ _ _ _ _; rfl

    obtain ⟨hBoundsAll, u_fin, hInvFin, hSumFin⟩ := hPackLoop qds (khVec16Const 0) 0 (fun _ _ => 0) hInitInv hPack

    
    have hSubEqClear : ∀ m slot : ℕ, m.testBit slot = true →
        Nat.sub m (Nat.shiftLeft 1 slot) = khBitClear m slot := by
      intro m slot hm
      unfold khBitClear
      have hBit1 : Nat.land (Nat.shiftRight m slot) 1 = 1 := by
        apply Nat.eq_of_testBit_eq
        intro j
        change ((m >>> slot) &&& 1).testBit j = (1 : ℕ).testBit j
        rcases j with _ | j
        · rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero, hm]
          decide
        · rw [Nat.testBit_and]
          have h1lt : (1 : ℕ) < 2 ^ (j + 1) := by
            have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          rw [Nat.testBit_lt_two_pow h1lt, Bool.and_false]
      have hBeq1 : Nat.beq (Nat.land (Nat.shiftRight m slot) 1) 1 = true := (hBeq _ 1).mpr hBit1
      rw [hBeq1]

    have hMaskActive : ∀ s : ℕ, bbM.testBit s = true → s < 16 ∧ khVec16Get bbV s ≠ 0 := by
      intro s hs
      obtain ⟨hs16, m₀, hm₀, hpos⟩ := hInvFin.2.1 s hs
      refine ⟨hs16, ?_⟩
      rw [(hInvFin.1 s hs16).2]
      exact hWordNeZero (u_fin s) (hInvFin.1 s hs16).1 m₀ hm₀ hpos

    let activeSet (m : ℕ) : Finset ℕ := (Finset.range 16).filter (fun s => m.testBit s = true)

    have hExtractLoop : ∀ (fuel mask : ℕ) (acc : List ((ℕ × ℕ) × ℕ)),
        (∀ s : ℕ, mask.testBit s = true → s < 16 ∧ khVec16Get bbV s ≠ 0) →
        (activeSet mask).card ≤ fuel →
        (acc.map Prod.fst).Nodup →
        (∀ s : ℕ, mask.testBit s = true → (Nat.shiftRight s 2, Nat.land s 3) ∉ acc.map Prod.fst) →
        let res := khExtractBBVecAux fuel mask bbV acc
        (res.map Prod.fst).Nodup ∧
        ∀ kv : (ℕ × ℕ) × ℕ, kv ∈ res ↔
          kv ∈ acc ∨ (∃ s < 16, mask.testBit s = true ∧ kv = ((Nat.shiftRight s 2, Nat.land s 3), khVec16Get bbV s)) := by
      intro fuel
      induction fuel with
      | zero =>
        intro mask acc hAct hCard hNodup _
        have hEmpty : activeSet mask = ∅ := Finset.card_eq_zero.mp (by omega)
        have hNoBit : ∀ s : ℕ, mask.testBit s = true → False := by
          intro s hs
          have hs16 := (hAct s hs).1
          have hMem : s ∈ activeSet mask := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs16, hs⟩
          rw [hEmpty] at hMem; exact Finset.notMem_empty s hMem
        refine ⟨hNodup, ?_⟩
        intro kv; simp only [khExtractBBVecAux]
        exact ⟨fun h => Or.inl h, fun h => h.elim id (fun ⟨s, _, hs, _⟩ => False.elim (hNoBit s hs))⟩
      | succ fuel ih =>
        intro mask acc hAct hCard hNodup hDisj
        simp only [khExtractBBVecAux]
        cases hM0 : Nat.beq mask 0
        · have hMaskNe : mask ≠ 0 := (hBeqFalse mask 0).mp hM0
          have hExBit : ∃ m < 2 ^ 4, mask.testBit m = true := by
            by_contra hNone
            apply hMaskNe
            apply Nat.eq_of_testBit_eq
            intro s
            rw [Nat.zero_testBit]
            cases hs : mask.testBit s
            · rfl
            · exfalso
              have hs16 := (hAct s hs).1
              have hsPow : s < 2 ^ 4 := by change s < 16; omega
              exact hNone ⟨s, hsPow, hs⟩
          obtain ⟨hSlotLt, hSlotBit, _⟩ := hCtzBin 4 mask hExBit
          let slot := khCtzBin 4 mask 0
          have hSlot16 : slot < 16 := by change khCtzBin 4 mask 0 < 16; omega
          have hWNe : khVec16Get bbV slot ≠ 0 := (hAct slot hSlotBit).2
          have hWBeq : Nat.beq (khVec16Get bbV slot) 0 = false := (hBeqFalse _ 0).mpr hWNe
          let mask' := Nat.sub mask (Nat.shiftLeft 1 slot)
          have hMask'Eq : mask' = khBitClear mask slot := hSubEqClear mask slot hSlotBit
          have hMask'Bit : ∀ j : ℕ, mask'.testBit j = (if j = slot then false else mask.testBit j) := by
            intro j; rw [hMask'Eq]; exact (hBitSetClear mask slot j).2
          rw [hWBeq, (hReifyNat mask').1]
          let acc' := ((Nat.shiftRight slot 2, Nat.land slot 3), khVec16Get bbV slot) :: acc
          have hAct' : ∀ s : ℕ, mask'.testBit s = true → s < 16 ∧ khVec16Get bbV s ≠ 0 := by
            intro s hs; rw [hMask'Bit s] at hs
            by_cases hEq : s = slot
            · simp [hEq] at hs
            · simp [hEq] at hs; exact hAct s hs
          have hEraseEq : activeSet mask' = (activeSet mask).erase slot := by
            ext s
            simp only [activeSet, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hMask'Bit]
            by_cases hEq : s = slot <;> simp [hEq]
          have hSlotMem : slot ∈ activeSet mask :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hSlot16, hSlotBit⟩
          have hCard' : (activeSet mask').card ≤ fuel := by
            have h1 := Finset.card_erase_add_one hSlotMem
            rw [← hEraseEq] at h1; omega
          have hNodup' : (acc'.map Prod.fst).Nodup := by
            rw [List.map_cons, List.nodup_cons]
            exact ⟨hDisj slot hSlotBit, hNodup⟩
          have hDisj' : ∀ s : ℕ, mask'.testBit s = true →
              (Nat.shiftRight s 2, Nat.land s 3) ∉ acc'.map Prod.fst := by
            intro s hs hMem
            rw [hMask'Bit s] at hs
            by_cases hEq : s = slot
            · rw [if_pos hEq] at hs; simp at hs
            · rw [if_neg hEq] at hs
              have hs16 := (hAct s hs).1
              rw [List.map_cons, List.mem_cons] at hMem
              rcases hMem with hPairEq | hInAcc
              · obtain ⟨hsDiv, hsMod⟩ := hSlot16Unpack s hs16
                obtain ⟨htDiv, htMod⟩ := hSlot16Unpack slot hSlot16
                rw [hsDiv, hsMod, htDiv, htMod, Prod.mk.injEq] at hPairEq
                omega
              · exact hDisj s hs hInAcc
          obtain ⟨hResNodup, hResMem⟩ := ih mask' acc' hAct' hCard' hNodup' hDisj'
          refine ⟨hResNodup, ?_⟩
          intro kv
          rw [hResMem kv]
          simp only [acc', List.mem_cons, hMask'Bit]
          constructor
          · rintro ((rfl | hInAcc) | ⟨s, hs16, hsIf, hkv⟩)
            · exact Or.inr ⟨slot, hSlot16, hSlotBit, rfl⟩
            · exact Or.inl hInAcc
            · by_cases hEq : s = slot
              · simp [hEq] at hsIf
              · simp [hEq] at hsIf; exact Or.inr ⟨s, hs16, hsIf, hkv⟩
          · rintro (hInAcc | ⟨s, hs16, hsBit, hkv⟩)
            · exact Or.inl (Or.inr hInAcc)
            · by_cases hEq : s = slot
              · subst hEq; exact Or.inl (Or.inl hkv)
              · exact Or.inr ⟨s, hs16, by rw [if_neg hEq]; exact hsBit, hkv⟩
        · have hMaskEq : mask = 0 := (hBeq mask 0).mp hM0
          subst hMaskEq
          refine ⟨hNodup, ?_⟩
          intro kv; simp [Nat.zero_testBit]

    have hInitCard : (activeSet bbM).card ≤ 16 := by
      calc (activeSet bbM).card ≤ (Finset.range 16).card := Finset.card_filter_le _ _
        _ = 16 := Finset.card_range 16

    obtain ⟨hBBNodup, hBBMem⟩ := hExtractLoop 16 bbM [] hMaskActive hInitCard List.nodup_nil (by intro _ _; simp)
    let bbList := khExtractBBVecAux 16 bbM bbV []
    refine ⟨hBBNodup, hBoundsAll, ?_, ?_⟩
    · intro p hp
      have hp' := (hBBMem p).mp hp
      rcases hp' with hNil | ⟨s, hs16, hsBit, rfl⟩
      · simp at hNil
      · obtain ⟨hsDiv, hsMod⟩ := hSlot16Unpack s hs16
        rw [hsDiv, hsMod]
        dsimp only
        refine ⟨by omega, by omega, u_fin s, (hInvFin.1 s hs16).1, (hInvFin.1 s hs16).2, ?_⟩
        intro m hm
        have hEq := hSumFin s hs16 m hm
        simp at hEq
        exact hEq
    · intro b0 hb0 b1 hb1 hNotMem m
      let s := 4 * b0 + b1
      have hs16 : s < 16 := by omega
      have hsDiv : s / 4 = b0 := by omega
      have hsMod : s % 4 = b1 := by omega
      have hsBitFalse : bbM.testBit s = false := by
        cases hB : bbM.testBit s
        · rfl
        · exfalso
          apply hNotMem
          have hIn : ((Nat.shiftRight s 2, Nat.land s 3), khVec16Get bbV s) ∈ bbList :=
            (hBBMem _).mpr (Or.inr ⟨s, hs16, hB, rfl⟩)
          obtain ⟨hU1, hU2⟩ := hSlot16Unpack s hs16
          rw [hU1, hU2, hsDiv, hsMod] at hIn
          exact List.mem_map_of_mem (f := Prod.fst) hIn
      by_cases hm64 : m < 64
      · have hU0 : u_fin s m = 0 := hInvFin.2.2 s hs16 hsBitFalse m hm64
        have hEq := hSumFin s hs16 m hm64
        rw [hU0, hsDiv, hsMod] at hEq
        simp only [Nat.cast_zero, zero_add] at hEq
        have hScNe : (scaleWt : ℚ) ≠ 0 := by exact_mod_cast (by omega : scaleWt ≠ 0)
        exact (mul_eq_zero.mp hEq.symm).resolve_left hScNe
      · unfold khfaQuadSlotSumQ
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨q, hqFilt, rfl⟩
        rw [List.mem_filter] at hqFilt
        rcases hqFilt with ⟨hqMem, hqPred⟩
        rcases q with ⟨qb0, qb1, qm, qwt⟩
        simp only [Bool.and_eq_true, hBeq] at hqPred
        have hqmEq : qm = m := hqPred.2
        have hwt0 : qwt = 0 := by
          by_contra hwtNe
          have hwtPos : 0 < qwt := by omega
          have hBnd := hBoundsAll (qb0, qb1, qm, qwt) hqMem hwtPos
          dsimp only at hBnd
          omega
        simp [hwt0]

  
  
  
  refine ⟨?_, hConj2⟩
  intro T c win hdr hWf hBuild
  have hPwDegs : List.Pairwise (fun d1 d2 => d1.h < d2.h) T.degs := hWf.1

  
  have hFindDegSome : ∀ (ds : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      ∀ d ∈ ds, ds.find? (fun x => khIntEq x.h d.h) = some d := by
    intro ds hpw
    induction hpw with
    | nil => intro _ hm; cases hm
    | @cons a rest hrel _ ih =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hMem
      · have hSelf : khIntEq d.h d.h = true := (hIntEq d.h d.h).mpr rfl
        simp [List.find?_cons, hSelf]
      · have hlt : a.h < d.h := hrel d hMem
        have hne : khIntEq a.h d.h = false := by
          rw [← Bool.not_eq_true, hIntEq]; omega
        simp [List.find?_cons, hne, ih d hMem]

  have hFindDegNone : ∀ (ds : List KhTangleDeg) (z : ℤ),
      (∀ d ∈ ds, d.h ≠ z) → ds.find? (fun x => khIntEq x.h z) = none := by
    intro ds z hall
    rw [List.find?_eq_none]
    intro d hd hEq
    exact hall d hd ((hIntEq d.h z).mp hEq)

  have hGetObjsMem : ∀ d ∈ T.degs, khGetObjs T d.h = d.objs := by
    intro d hd
    unfold khGetObjs
    rw [hFindDegSome T.degs hPwDegs d hd]

  have hGetObjsNone : ∀ z : ℤ, (∀ d ∈ T.degs, d.h ≠ z) → khGetObjs T z = [] := by
    intro z hz
    unfold khGetObjs
    rw [hFindDegNone T.degs z hz]

  
  let msStep (ms : List KhMatching) (p : KhMatching × ℤ) : List KhMatching :=
    if ms.any (khMatchingEq p.1) then ms else ms ++ [p.1]

  have hAllMsEq : khmsAllMatchings T = T.degs.foldl (fun ms d => d.objs.foldl msStep ms) [] := rfl

  have hMsFoldExt : ∀ (os : List (KhMatching × ℤ)) (ms : List KhMatching),
      ∃ ext : List KhMatching, os.foldl msStep ms = ms ++ ext := by
    intro os
    induction os with
    | nil => intro ms; exact ⟨[], by simp⟩
    | cons p rest ih =>
      intro ms
      simp only [List.foldl_cons]
      obtain ⟨ext, hext⟩ := ih (msStep ms p)
      dsimp [msStep] at hext ⊢
      split_ifs with hAny
      · rw [if_pos hAny] at hext; exact ⟨ext, hext⟩
      · rw [if_neg hAny] at hext; exact ⟨p.1 :: ext, by simpa [List.append_assoc] using hext⟩

  let InternInv (ms : List KhMatching) (cnt : ℕ) (mV : KhVec256 KhMatching)
      (hT : KhNatTrie (List (KhMatching × ℕ))) : Prop :=
    cnt = ms.length ∧ cnt ≤ 256 ∧
    (∀ i < cnt, khVec256Get mV i = ms.getD i []) ∧
    (∀ hk p, p ∈ (khTrieGet hT hk).getD [] → p.2 < cnt ∧ ms.getD p.2 [] = p.1) ∧
    (∀ i < cnt, (ms.getD i [], i) ∈ (khTrieGet hT (khHashMatchingAux (ms.getD i []) 7)).getD [])

  have hObjLoopSpec : ∀ (rfBkt : List (KhMatching × ℕ) → Option (List (KhMatching × ℕ))),
      (∀ x, rfBkt x = some x) →
      ∀ (rem prefObjs : List (KhMatching × ℤ)) (idx : ℕ) (ms : List KhMatching)
        (cnt : ℕ) (mV : KhVec256 KhMatching) (hT : KhNatTrie (List (KhMatching × ℕ))) (mw : ℕ)
        (cnt' : ℕ) (mV' : KhVec256 KhMatching) (hT' : KhNatTrie (List (KhMatching × ℕ))) (mw' : ℕ),
        InternInv ms cnt mV hT →
        idx = prefObjs.length →
        (∀ k ≥ 16 * idx, mw.testBit k = false) →
        (∀ j < idx, khLaneU16 mw j < cnt ∧ ms.getD (khLaneU16 mw j) [] = (prefObjs.getD j ([], 0)).1) →
        khInternAttachLoop.objLoop rfBkt idx rem cnt mV hT mw = some (cnt', mV', hT', mw') →
        let ms' := rem.foldl msStep ms
        let full := prefObjs ++ rem
        InternInv ms' cnt' mV' hT' ∧
        (∀ j < full.length, khLaneU16 mw' j < cnt' ∧ ms'.getD (khLaneU16 mw' j) [] = (full.getD j ([], 0)).1) := by
    intro rfBkt hRfBkt rem
    induction rem with
    | nil =>
      intro prefObjs idx ms cnt mV hT mw cnt' mV' hT' mw' hInv hIdx _ hLanes hCall
      simp only [khInternAttachLoop.objLoop, (hReifyNat mw).2, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨rfl, rfl, rfl, rfl⟩
      subst hIdx
      simpa using ⟨hInv, hLanes⟩
    | cons pq rest ih =>
      rcases pq with ⟨M, q⟩
      intro prefObjs idx ms cnt mV hT mw cnt' mV' hT' mw' hInv hIdx hHigh hLanes hCall
      rcases hInv with ⟨hCntEq, hCnt256, hMVGet, hBktSound, hBktComp⟩
      simp only [khInternAttachLoop.objLoop, hTrieGetFast] at hCall
      let hk := khHashMatchingAux M 7
      let bkt := (khTrieGet hT hk).getD []
      cases hFind : bkt.find? (fun p => khMatchingEq M p.1) with
      | some pHit =>
        rcases pHit with ⟨M', mid⟩
        rw [hFind] at hCall
        dsimp only at hCall
        have hPredHit : khMatchingEq M M' = true :=
          List.find?_some (p := fun p : KhMatching × ℕ => khMatchingEq M p.1) hFind
        have hEqM : M = M' := (hMatchEq M M').mp hPredHit
        subst hEqM
        have hInBkt : (M, mid) ∈ bkt := List.mem_of_find?_eq_some hFind
        obtain ⟨hMidLt, hMsMid⟩ := hBktSound hk (M, mid) hInBkt
        dsimp only at hMidLt hMsMid
        have hMidU16 : mid < 65536 := by omega
        let mw1 := Nat.lor mw (Nat.shiftLeft mid (Nat.shiftLeft idx 4))
        rw [(hReifyNat (Nat.add idx 1)).1, (hReifyNat mw1).2] at hCall
        dsimp only at hCall
        obtain ⟨hWriteEq, hWriteHigh⟩ := hLane16Write mw idx mid hMidU16 hHigh
        have hMemMs : M ∈ ms := by
          have hLen : mid < ms.length := by rw [← hCntEq]; exact hMidLt
          have hElem : ms.getD mid [] = ms[mid] := by simp [List.getD, hLen]
          rw [← hMsMid, hElem]
          exact List.getElem_mem hLen
        have hAnyTrue : ms.any (khMatchingEq M) = true :=
          List.any_eq_true.mpr ⟨M, hMemMs, (hMatchEq M M).mpr rfl⟩
        have hStepMs : msStep ms (M, q) = ms := by dsimp [msStep]; rw [if_pos hAnyTrue]
        have hLanes1 : ∀ j < idx + 1,
            khLaneU16 mw1 j < cnt ∧ ms.getD (khLaneU16 mw1 j) [] = ((prefObjs ++ [(M, q)]).getD j ([], 0)).1 := by
          intro j hj
          rw [hWriteEq j]
          by_cases hEqJ : j = idx
          · subst hEqJ
            rw [if_pos rfl]
            have hGetEnd : (prefObjs ++ [(M, q)]).getD prefObjs.length ([], 0) = (M, q) := by
              rw [List.getD_append_right prefObjs [(M, q)] ([], 0) prefObjs.length (le_refl _), Nat.sub_self]
              rfl
            rw [hIdx, hGetEnd]
            exact ⟨hMidLt, hMsMid⟩
          · have hjLt : j < idx := by omega
            rw [if_neg hEqJ, List.getD_append prefObjs [(M, q)] ([], 0) j (by omega)]
            exact hLanes j hjLt
        have hRes := ih (prefObjs ++ [(M, q)]) (idx + 1) ms cnt mV hT mw1 cnt' mV' hT' mw'
          ⟨hCntEq, hCnt256, hMVGet, hBktSound, hBktComp⟩ (by simp [hIdx]) hWriteHigh hLanes1 hCall
        simpa [List.foldl_cons, hStepMs, List.append_assoc] using hRes
      | none =>
        rw [hFind] at hCall
        cases hFull : Nat.ble 256 cnt
        · rw [hFull] at hCall
          have hCntLt256 : cnt < 256 := (hBleFalse 256 cnt).mp hFull
          have hCntU16 : cnt < 65536 := by omega
          let mw1 := Nat.lor mw (Nat.shiftLeft cnt (Nat.shiftLeft idx 4))
          have hSetM := hVec256Set khReifyMatching hReifyMatching mV cnt M
          have hSetH := (hStrictSet rfBkt hRfBkt hT hk (some ((M, cnt) :: bkt))).1
          rw [(hReifyNat (Nat.add idx 1)).1, (hReifyNat (Nat.add cnt 1)).1,
              hSetM.1, hSetH, (hReifyNat mw1).2] at hCall
          let mV1 := khVec256Set khReifyMatching mV cnt M
          let hT1 := khTrieSet hT hk (some ((M, cnt) :: bkt))
          have hNotInMs : M ∉ ms := by
            intro hIn
            obtain ⟨i, hiLen, hiEq⟩ := List.mem_iff_getElem.mp hIn
            have hiCnt : i < cnt := by rw [hCntEq]; exact hiLen
            have hGetI : ms.getD i [] = M := by simp [List.getD, hiLen, hiEq]
            have hInB := hBktComp i hiCnt
            rw [hGetI] at hInB
            have hNone := List.find?_eq_none.mp hFind (M, i) hInB
            exact hNone ((hMatchEq M M).mpr rfl)
          have hAnyFalse : ms.any (khMatchingEq M) = false := by
            rw [← Bool.not_eq_true, List.any_eq_true]
            rintro ⟨X, hX, hMX⟩
            have hEqX : M = X := (hMatchEq M X).mp hMX
            subst hEqX; exact hNotInMs hX
          have hStepMs : msStep ms (M, q) = ms ++ [M] := by dsimp [msStep]; rw [if_neg (by simp [hAnyFalse])]
          let ms1 := ms ++ [M]
          have hMs1GetOld : ∀ i < cnt, ms1.getD i [] = ms.getD i [] := by
            intro i hi; exact List.getD_append ms [M] [] i (by rw [← hCntEq]; exact hi)
          have hMs1GetCnt : ms1.getD cnt [] = M := by
            rw [hCntEq, List.getD_append_right ms [M] [] ms.length (le_refl _), Nat.sub_self]
            rfl
          have hInv1 : InternInv ms1 (cnt + 1) mV1 hT1 := by
            refine ⟨by simp [ms1, hCntEq], by omega, ?_, ?_, ?_⟩
            · intro i hi
              rw [hSetM.2 hCntLt256 i (by omega)]
              by_cases hEqI : i = cnt
              · subst hEqI; rw [if_pos rfl, hMs1GetCnt]
              · rw [if_neg hEqI, hMs1GetOld i (by omega)]; exact hMVGet i (by omega)
            · intro hk' p hp
              dsimp [hT1] at hp
              rw [hTrieGetSet hT hk _ hk'] at hp
              by_cases hEqHk : hk' = hk
              · subst hEqHk
                rw [if_pos rfl] at hp
                simp only [Option.getD_some, List.mem_cons] at hp
                rcases hp with rfl | hpOld
                · exact ⟨by omega, hMs1GetCnt⟩
                · obtain ⟨hpLt, hpEq⟩ := hBktSound hk p hpOld
                  exact ⟨by omega, by rw [hMs1GetOld p.2 hpLt]; exact hpEq⟩
              · rw [if_neg hEqHk] at hp
                obtain ⟨hpLt, hpEq⟩ := hBktSound hk' p hp
                exact ⟨by omega, by rw [hMs1GetOld p.2 hpLt]; exact hpEq⟩
            · intro i hi
              dsimp [hT1]
              by_cases hEqI : i = cnt
              · subst hEqI
                rw [hMs1GetCnt, hTrieGetSet hT hk _ hk, if_pos rfl]
                simp
              · have hiLt : i < cnt := by omega
                rw [hMs1GetOld i hiLt]
                let hk_i := khHashMatchingAux (ms.getD i []) 7
                rw [hTrieGetSet hT hk _ hk_i]
                by_cases hSameHk : hk_i = hk
                · rw [if_pos hSameHk]
                  simp only [Option.getD_some, List.mem_cons]
                  right
                  have hInOld := hBktComp i hiLt
                  dsimp [hk_i] at hSameHk
                  rw [hSameHk] at hInOld
                  exact hInOld
                · rw [if_neg hSameHk]
                  exact hBktComp i hiLt
          obtain ⟨hWriteEq, hWriteHigh⟩ := hLane16Write mw idx cnt hCntU16 hHigh
          have hLanes1 : ∀ j < idx + 1,
              khLaneU16 mw1 j < cnt + 1 ∧ ms1.getD (khLaneU16 mw1 j) [] = ((prefObjs ++ [(M, q)]).getD j ([], 0)).1 := by
            intro j hj
            rw [hWriteEq j]
            by_cases hEqJ : j = idx
            · subst hEqJ
              rw [if_pos rfl]
              have hGetEnd : (prefObjs ++ [(M, q)]).getD prefObjs.length ([], 0) = (M, q) := by
                rw [List.getD_append_right prefObjs [(M, q)] ([], 0) prefObjs.length (le_refl _), Nat.sub_self]
                rfl
              rw [hIdx, hGetEnd, hMs1GetCnt]
              exact ⟨by omega, rfl⟩
            · have hjLt : j < idx := by omega
              rw [if_neg hEqJ, List.getD_append prefObjs [(M, q)] ([], 0) j (by omega)]
              obtain ⟨hJLtCnt, hJMs⟩ := hLanes j hjLt
              exact ⟨by omega, by rw [hMs1GetOld _ hJLtCnt]; exact hJMs⟩
          have hRes := ih (prefObjs ++ [(M, q)]) (idx + 1) ms1 (cnt + 1) mV1 hT1 mw1 cnt' mV' hT' mw'
            hInv1 (by simp [hIdx]) hWriteHigh hLanes1 hCall
          simpa [List.foldl_cons, hStepMs, List.append_assoc, ms1] using hRes
        · rw [hFull] at hCall; simp at hCall

  
  have hRfBktId : ∀ xs : List (KhMatching × ℕ),
      khReifyHead (khReifyPair khReifyMatching khReifyNat) xs = some xs :=
    (hReifyComb _ (hReifyPair _ _ hReifyMatching (fun n => (hReifyNat n).1))).2.2.1
  have hRfMwVal : ∀ p : ℕ × ℕ, khReifyPair khReifyNat khPingBigNat p = some p :=
    hReifyPair _ _ (fun n => (hReifyNat n).1) (fun n => (hReifyNat n).2)

  have hInternLoopSpec : ∀ (ds pref : List KhTangleDeg)
      (cnt : ℕ) (mV : KhVec256 KhMatching) (hT : KhNatTrie (List (KhMatching × ℕ)))
      (mwTr : KhNatTrie (ℕ × ℕ)) (nMs : ℕ) (mVFin : KhVec256 KhMatching) (mwTrFin : KhNatTrie (ℕ × ℕ)),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) (pref ++ ds) →
      (let ms := pref.foldl (fun m d => d.objs.foldl msStep m) []
       InternInv ms cnt mV hT ∧
       (∀ d ∈ pref, ∃ mw : ℕ,
         khTrieGet mwTr (khEncodeInt d.h) = some (d.objs.length, mw) ∧
         d.objs.length ≤ 4096 ∧
         ∀ idx < d.objs.length, khLaneU16 mw idx < cnt ∧
           ms.getD (khLaneU16 mw idx) [] = (d.objs.getD idx ([], 0)).1) ∧
       (∀ z : ℤ, (∀ d ∈ pref, d.h ≠ z) → khTrieGet mwTr (khEncodeInt z) = none)) →
      khInternAttachLoop ds cnt mV hT mwTr = some (nMs, mVFin, mwTrFin) →
      let msAll := (pref ++ ds).foldl (fun m d => d.objs.foldl msStep m) []
      nMs = msAll.length ∧ nMs ≤ 256 ∧
      (∀ i < nMs, khVec256Get mVFin i = msAll.getD i []) ∧
      (∀ d ∈ pref ++ ds, ∃ mw : ℕ,
        khTrieGet mwTrFin (khEncodeInt d.h) = some (d.objs.length, mw) ∧
        d.objs.length ≤ 4096 ∧
        ∀ idx < d.objs.length, khLaneU16 mw idx < nMs ∧
          msAll.getD (khLaneU16 mw idx) [] = (d.objs.getD idx ([], 0)).1) ∧
      (∀ z : ℤ, (∀ d ∈ pref ++ ds, d.h ≠ z) → khTrieGet mwTrFin (khEncodeInt z) = none) := by
    intro ds
    induction ds with
    | nil =>
      intro pref cnt mV hT mwTr nMs mVFin mwTrFin _ hState hCall
      simp only [khInternAttachLoop, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨rfl, rfl, rfl⟩
      rcases hState with ⟨⟨hLen, h256, hGet, _, _⟩, hPrefSome, hPrefNone⟩
      simpa using ⟨hLen, h256, hGet, hPrefSome, hPrefNone⟩
    | cons d rest ih =>
      intro pref cnt mV hT mwTr nMs mVFin mwTrFin hPw hState hCall
      rcases hState with ⟨hInv, hPrefSome, hPrefNone⟩
      simp only [khInternAttachLoop] at hCall
      cases hLe4096 : Nat.ble d.objs.length 4096
      · rw [hLe4096] at hCall; simp at hCall
      · rw [hLe4096] at hCall
        have hNO4096 : d.objs.length ≤ 4096 := (hBle _ 4096).mp hLe4096
        cases hObj : khInternAttachLoop.objLoop (khReifyHead (khReifyPair khReifyMatching khReifyNat))
            0 d.objs cnt mV hT 0 with
        | none => rw [hObj] at hCall; simp at hCall
        | some q4 =>
          rw [hObj] at hCall
          rcases q4 with ⟨cnt', mV', hT', mw⟩
          dsimp only at hCall
          have hSetMw := (hStrictSet (khReifyPair khReifyNat khPingBigNat) hRfMwVal
            mwTr (khEncodeInt d.h) (some (d.objs.length, mw))).1
          rw [hSetMw] at hCall
          dsimp only at hCall
          let ms := pref.foldl (fun m x => x.objs.foldl msStep m) []
          obtain ⟨hInv', hLanes'⟩ := hObjLoopSpec _ hRfBktId d.objs [] 0 ms cnt mV hT 0
            cnt' mV' hT' mw hInv rfl (by intro k _; exact Nat.zero_testBit k) (by intro _ hj; omega) hObj
          simp only [List.nil_append] at hLanes'
          obtain ⟨ext, hExt⟩ := hMsFoldExt d.objs ms
          have hPrefLtD : ∀ d' ∈ pref, d'.h < d.h := by
            intro d' hd'
            exact (List.pairwise_append.mp hPw).2.2 d' hd' d (by simp)
          let mwTr' := khTrieSet mwTr (khEncodeInt d.h) (some (d.objs.length, mw))
          have hState' :
              let ms' := (pref ++ [d]).foldl (fun m x => x.objs.foldl msStep m) []
              InternInv ms' cnt' mV' hT' ∧
              (∀ d' ∈ pref ++ [d], ∃ mw' : ℕ,
                khTrieGet mwTr' (khEncodeInt d'.h) = some (d'.objs.length, mw') ∧
                d'.objs.length ≤ 4096 ∧
                ∀ idx < d'.objs.length, khLaneU16 mw' idx < cnt' ∧
                  ms'.getD (khLaneU16 mw' idx) [] = (d'.objs.getD idx ([], 0)).1) ∧
              (∀ z : ℤ, (∀ d' ∈ pref ++ [d], d'.h ≠ z) → khTrieGet mwTr' (khEncodeInt z) = none) := by
            simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
            refine ⟨hInv', ?_, ?_⟩
            · intro d' hd'
              rcases List.mem_append.mp hd' with hdPref | hdSing
              · have hNeH : d'.h ≠ d.h := by have := hPrefLtD d' hdPref; omega
                have hNeEnc : khEncodeInt d'.h ≠ khEncodeInt d.h := fun hEq => hNeH (hEncInj hEq)
                obtain ⟨mwOld, hGetOld, hLenOld, hLanesOld⟩ := hPrefSome d' hdPref
                refine ⟨mwOld, ?_, hLenOld, ?_⟩
                · dsimp [mwTr']; rw [hTrieGetSet, if_neg hNeEnc]; exact hGetOld
                · intro idx hIdx
                  obtain ⟨hLtCnt, hEqOld⟩ := hLanesOld idx hIdx
                  have hLtLen : khLaneU16 mwOld idx < ms.length := by rw [← hInv.1]; exact hLtCnt
                  have hCntLe : ms.length ≤ (d.objs.foldl msStep ms).length := by rw [hExt]; simp
                  refine ⟨by rw [hInv'.1]; omega, ?_⟩
                  rw [hExt, List.getD_append ms ext [] _ hLtLen]
                  exact hEqOld
              · have hdEq : d' = d := by simpa using hdSing
                subst hdEq
                refine ⟨mw, ?_, hNO4096, hLanes'⟩
                dsimp [mwTr']; rw [hTrieGetSet, if_pos rfl]
            · intro z hz
              have hNeD : z ≠ d.h := fun hEq => hz d (by simp) hEq.symm
              have hNeEnc : khEncodeInt z ≠ khEncodeInt d.h := fun hEq => hNeD (hEncInj hEq)
              dsimp [mwTr']; rw [hTrieGetSet, if_neg hNeEnc]
              exact hPrefNone z (fun d' hd' => hz d' (List.mem_append_left _ hd'))
          have hPw' : List.Pairwise (fun d1 d2 => d1.h < d2.h) ((pref ++ [d]) ++ rest) := by
            simpa [List.append_assoc] using hPw
          have hRes := ih (pref ++ [d]) cnt' mV' hT' mwTr' nMs mVFin mwTrFin hPw' hState' hCall
          simpa [List.append_assoc] using hRes

  
  have hRfSmPair : ∀ p : KhSmoothData × KhSmoothData,
      khReifyPair khReifySmooth khReifySmooth p = some p :=
    hReifyPair _ _ hReifySmooth hReifySmooth

  have hSmVecLoopSpec : ∀ (mVec : KhVec256 KhMatching) (nMs rem i : ℕ)
      (curSm smFin : KhVec256 (KhSmoothData × KhSmoothData)),
      i + rem = nMs → nMs ≤ 256 →
      (∀ mid < i,
        let M := khVec256Get mVec mid
        khVec256Get curSm mid =
          (khSmoothCrossing T.frontier M c false, khSmoothCrossing T.frontier M c true) ∧
        (khVec256Get curSm mid).1.loops.length ≤ 2 ∧
        (khVec256Get curSm mid).2.loops.length ≤ 2) →
      khBuildSmVecLoop T.frontier c mVec rem i curSm = some smFin →
      ∀ mid < nMs,
        let M := khVec256Get mVec mid
        khVec256Get smFin mid =
          (khSmoothCrossing T.frontier M c false, khSmoothCrossing T.frontier M c true) ∧
        (khVec256Get smFin mid).1.loops.length ≤ 2 ∧
        (khVec256Get smFin mid).2.loops.length ≤ 2 := by
    intro mVec nMs rem
    induction rem with
    | zero =>
      intro i curSm smFin hSum _ hPre hCall
      simp only [khBuildSmVecLoop, Option.some.injEq] at hCall
      subst hCall
      have hiEq : i = nMs := by omega
      subst hiEq; exact hPre
    | succ rem ih =>
      intro i curSm smFin hSum h256 hPre hCall
      simp only [khBuildSmVecLoop, hSmoothFast] at hCall
      let M := khVec256Get mVec i
      let sm0 := khSmoothCrossing T.frontier M c false
      let sm1 := khSmoothCrossing T.frontier M c true
      cases hLoops : (Nat.ble sm0.loops.length 2 && Nat.ble sm1.loops.length 2)
      · rw [hLoops] at hCall; simp at hCall
      · rw [hLoops] at hCall
        simp only [Bool.and_eq_true, hBle] at hLoops
        have hi256 : i < 256 := by omega
        have hSetS := hVec256Set (khReifyPair khReifySmooth khReifySmooth) hRfSmPair curSm i (sm0, sm1)
        rw [hSetS.1, (hReifyNat (Nat.add i 1)).1] at hCall
        let curSm' := khVec256Set (khReifyPair khReifySmooth khReifySmooth) curSm i (sm0, sm1)
        have hPre' : ∀ mid < i + 1,
            let M' := khVec256Get mVec mid
            khVec256Get curSm' mid =
              (khSmoothCrossing T.frontier M' c false, khSmoothCrossing T.frontier M' c true) ∧
            (khVec256Get curSm' mid).1.loops.length ≤ 2 ∧
            (khVec256Get curSm' mid).2.loops.length ≤ 2 := by
          intro mid hmid
          rw [hSetS.2 hi256 mid (by omega)]
          by_cases hEq : mid = i
          · subst hEq; rw [if_pos rfl]; exact ⟨rfl, hLoops.1, hLoops.2⟩
          · rw [if_neg hEq]; exact hPre mid (by omega)
        exact ih (i + 1) curSm' smFin (by omega) h256 hPre' hCall

  
  have hNodupApp : ∀ {α : Type} (l1 l2 : List α),
      l1.Nodup → l2.Nodup → (∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) → (l1 ++ l2).Nodup := by
    intro α l1 l2 h1 h2 hdisj
    induction l1 with
    | nil => simpa using h2
    | cons a as ih =>
      rw [List.cons_append, List.nodup_cons]
      rw [List.nodup_cons] at h1
      refine ⟨?_, ih h1.2 (fun x hx y hy => hdisj x (by simp [hx]) y hy)⟩
      rw [List.mem_append]
      rintro (ha | ha)
      · exact h1.1 ha
      · exact hdisj a (by simp) a ha rfl

  have hBlockNodup : ∀ (objs : List (KhMatching × ℤ)) (res : Bool),
      (khauBlockDescs T.frontier c objs res).Nodup ∧
      (∀ x ∈ khauBlockDescs T.frontier c objs res, x.1 = res) := by
    intro objs res
    let f (idx : ℕ) : List (Bool × ℕ × ℕ) :=
      (List.range (1 <<< (khSmoothCrossing T.frontier (objs.getD idx ([], 0)).1 c res).loops.length)).map
        (fun bits => (res, idx, bits))
    have hRange : ∀ n : ℕ, ((List.range n).flatMap f).Nodup ∧
        (∀ x ∈ (List.range n).flatMap f, x.1 = res ∧ x.2.1 < n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append]
        have hfN : (f n).Nodup := by
          dsimp [f]
          apply List.Nodup.map _ List.nodup_range
          intro b1 b2 hEq
          injection hEq with _ hEq2
          injection hEq2
        have hSing : [n].flatMap f = f n := by simp
        rw [hSing]
        refine ⟨hNodupApp _ _ ih.1 hfN ?_, ?_⟩
        · intro x hx y hy hEq
          have hxLt := (ih.2 x hx).2
          dsimp [f] at hy
          rw [List.mem_map] at hy
          rcases hy with ⟨_, _, rfl⟩
          subst hEq
          dsimp only at hxLt
          omega
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hxL | hxR
          · obtain ⟨h1, h2⟩ := ih.2 x hxL
            exact ⟨h1, by omega⟩
          · dsimp [f] at hxR
            rw [List.mem_map] at hxR
            rcases hxR with ⟨_, _, rfl⟩
            dsimp only
            exact ⟨rfl, by omega⟩
    obtain ⟨hN, hP⟩ := hRange objs.length
    exact ⟨hN, fun x hx => (hP x hx).1⟩

  have hDegDescsNodup : ∀ nh : ℤ, (khfaDegDescs T c win nh).Nodup := by
    intro nh
    unfold khfaDegDescs
    split_ifs with hW
    · unfold khauDegDescs
      obtain ⟨hNT, hPT⟩ := hBlockNodup (khGetObjs T ((nh - if c.2.2.2.2 then 0 else -1) - 1)) true
      obtain ⟨hNF, hPF⟩ := hBlockNodup (khGetObjs T (nh - if c.2.2.2.2 then 0 else -1)) false
      exact hNodupApp _ _ hNT hNF (by
        intro x hx y hy hEq
        have hx1 := hPT x hx
        have hy1 := hPF y hy
        rw [hEq, hy1] at hx1
        cases hx1)
    · exact List.nodup_nil

  have hFindIdxSome : ∀ (h : ℤ) (idx : ℕ) (res : Bool) (b nidx : ℕ),
      nidx < (khfaDegDescs T c win (h + if res then khfaH1 c else khfaH0 c)).length →
      (khfaDegDescs T c win (h + if res then khfaH1 c else khfaH0 c)).getD nidx (false, 0, 0) = (res, idx, b) →
      khfaFindIdx T c win h idx res b = some nidx := by
    intro h idx res b nidx hnidx hAt
    unfold khfaFindIdx
    let nh := h + (if res then khfaH1 c else khfaH0 c)
    let descs := khfaDegDescs T c win nh
    have hNodup : descs.Nodup := hDegDescsNodup nh
    let pred (k : ℕ) : Bool :=
      match descs.getD k (false, 0, 0) with
      | (r, i, bt) => (r == res) && Nat.beq i idx && Nat.beq bt b
    have hPredIff : ∀ k : ℕ, pred k = true ↔ descs.getD k (false, 0, 0) = (res, idx, b) := by
      intro k
      dsimp [pred]
      rcases hG : descs.getD k (false, 0, 0) with ⟨r, i, bt⟩
      simp only [Bool.and_eq_true, beq_iff_eq, hBeq, Prod.mk.injEq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    change (List.range descs.length).find? pred = some nidx
    change nidx < descs.length at hnidx
    cases hF : (List.range descs.length).find? pred with
    | none =>
      exfalso
      have hNone := List.find?_eq_none.mp hF nidx (List.mem_range.mpr hnidx)
      exact hNone ((hPredIff nidx).mpr hAt)
    | some k =>
      have hkLt : k < descs.length := List.mem_range.mp (List.mem_of_find?_eq_some hF)
      have hkAt : descs.getD k (false, 0, 0) = (res, idx, b) := (hPredIff k).mp (List.find?_some hF)
      have hElemEq : descs[k] = descs[nidx] := by
        have h1 : descs.getD k (false, 0, 0) = descs[k] := by simp [List.getD, hkLt]
        have h2 : descs.getD nidx (false, 0, 0) = descs[nidx] := by simp [List.getD, hnidx]
        rw [← h1, ← h2, hkAt, hAt]
      have hkEq : k = nidx := (hNodup.getElem_inj_iff (hi := hkLt) (hj := hnidx)).mp hElemEq
      rw [hkEq]

  have hFindIdxNone : ∀ (h : ℤ) (idx : ℕ) (res : Bool) (b : ℕ),
      (res, idx, b) ∉ khfaDegDescs T c win (h + if res then khfaH1 c else khfaH0 c) →
      khfaFindIdx T c win h idx res b = none := by
    intro h idx res b hNotMem
    unfold khfaFindIdx
    let nh := h + (if res then khfaH1 c else khfaH0 c)
    let descs := khfaDegDescs T c win nh
    dsimp only
    rw [List.find?_eq_none]
    intro k hk hPred
    have hkLt : k < descs.length := List.mem_range.mp hk
    rcases hG : descs.getD k (false, 0, 0) with ⟨r, i, bt⟩
    change (match descs.getD k (false, 0, 0) with | (r, i, bt) => (r == res) && Nat.beq i idx && Nat.beq bt b) = true at hPred
    rw [hG] at hPred
    simp only [Bool.and_eq_true, beq_iff_eq, hBeq] at hPred
    rcases hPred with ⟨⟨rfl, rfl⟩, rfl⟩
    have hElem : descs.getD k (false, 0, 0) = descs[k] := by simp [List.getD, hkLt]
    rw [hG] at hElem
    apply hNotMem
    rw [hElem]
    exact List.getElem_mem hkLt

  
  have hH1EqH0Add1 : khfaH1 c = khfaH0 c + 1 := by
    unfold khfaH1 khfaH0; cases c.2.2.2.2 <;> simp

  have hTrueBeforeFalse : ∀ (ds : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      ∀ a : ℤ,
        let objsOf (z : ℤ) := match ds.find? (fun d => khIntEq d.h z) with | some d => d.objs | none => []
        ds.flatMap (fun d =>
          (if d.h = a then khauBlockDescs T.frontier c d.objs false else []) ++
          (if d.h = a - 1 then khauBlockDescs T.frontier c d.objs true else [])) =
          khauBlockDescs T.frontier c (objsOf (a - 1)) true ++
            khauBlockDescs T.frontier c (objsOf a) false := by
    intro ds hpw
    induction hpw with
    | nil =>
      intro a; simp [khauBlockDescs]
    | @cons d rest hrel hpwRest ih =>
      intro a
      dsimp only
      simp only [List.flatMap_cons]
      have hIH := ih a
      dsimp only at hIH
      have hRestAllGt : ∀ x ∈ rest, d.h < x.h := hrel
      by_cases hEqM1 : d.h = a - 1
      · have hNeA : d.h ≠ a := by omega
        have hNoM1Rest : ∀ x ∈ rest, x.h ≠ a - 1 := by intro x hx; have := hRestAllGt x hx; omega
        have hFindM1 : (d :: rest).find? (fun x => khIntEq x.h (a - 1)) = some d := by
          have hT : khIntEq d.h (a - 1) = true := (hIntEq d.h (a - 1)).mpr hEqM1
          simp [List.find?_cons, hT]
        have hFindM1Rest : rest.find? (fun x => khIntEq x.h (a - 1)) = none :=
          hFindDegNone rest (a - 1) hNoM1Rest
        have hFindARest : (d :: rest).find? (fun x => khIntEq x.h a) = rest.find? (fun x => khIntEq x.h a) := by
          have hFalse : khIntEq d.h a = false := by rw [← Bool.not_eq_true, hIntEq]; exact hNeA
          simp [List.find?_cons, hFalse]
        rw [if_neg hNeA, if_pos hEqM1, List.nil_append, hIH, hFindM1, hFindM1Rest, hFindARest]
        simp [khauBlockDescs]
      · by_cases hEqA : d.h = a
        · have hNoM1Rest : ∀ x ∈ rest, x.h ≠ a - 1 := by intro x hx; have := hRestAllGt x hx; omega
          have hNoARest : ∀ x ∈ rest, x.h ≠ a := by intro x hx; have := hRestAllGt x hx; omega
          have hFindM1All : (d :: rest).find? (fun x => khIntEq x.h (a - 1)) = none :=
            hFindDegNone (d :: rest) (a - 1) (by
              intro x hx; rcases List.mem_cons.mp hx with rfl | hM
              · exact hEqM1
              · exact hNoM1Rest x hM)
          have hFindA : (d :: rest).find? (fun x => khIntEq x.h a) = some d := by
            have hT : khIntEq d.h a = true := (hIntEq d.h a).mpr hEqA
            simp [List.find?_cons, hT]
          have hRestEmpty : rest.flatMap (fun x =>
              (if x.h = a then khauBlockDescs T.frontier c x.objs false else []) ++
              (if x.h = a - 1 then khauBlockDescs T.frontier c x.objs true else [])) = [] := by
            rw [hIH, hFindDegNone rest (a - 1) hNoM1Rest, hFindDegNone rest a hNoARest]
            simp [khauBlockDescs]
          rw [if_pos hEqA, if_neg hEqM1, List.append_nil, hRestEmpty, List.append_nil, hFindM1All, hFindA]
          simp [khauBlockDescs]
        · have hFindM1 : (d :: rest).find? (fun x => khIntEq x.h (a - 1)) =
              rest.find? (fun x => khIntEq x.h (a - 1)) := by
            have hFalse : khIntEq d.h (a - 1) = false := by rw [← Bool.not_eq_true, hIntEq]; exact hEqM1
            simp [List.find?_cons, hFalse]
          have hFindA : (d :: rest).find? (fun x => khIntEq x.h a) =
              rest.find? (fun x => khIntEq x.h a) := by
            have hFalse : khIntEq d.h a = false := by rw [← Bool.not_eq_true, hIntEq]; exact hEqA
            simp [List.find?_cons, hFalse]
          rw [if_neg hEqA, if_neg hEqM1, List.nil_append, List.nil_append, hIH, hFindM1, hFindA]

  
  have hHeadSomePair : ∀ xs : List (ℕ × ℕ),
      khReifyHead (some : (ℕ × ℕ) → Option (ℕ × ℕ)) xs = some xs :=
    (hReifyComb _ (fun _ => rfl)).2.2.1
  have hRfObjElem : ∀ p : KhMatching × ℤ,
      khReifyPair (khReifyHead some) khReifyInt p = some p :=
    hReifyPair _ _ hHeadSomePair (fun z => (hReifyInt z).1)
  have hRfObjList : ∀ xs : List (KhMatching × ℤ),
      khReifyList (khReifyPair (khReifyHead some) khReifyInt) xs = some xs :=
    (hReifyComb _ hRfObjElem).2.2.2
  have hRfObjBucketId : ∀ b : ℕ × List (KhMatching × ℤ),
      khReifyPair khReifyNat (khReifyHead (khReifyPair (khReifyHead some) khReifyInt)) b = some b :=
    hReifyPair _ _ (fun n => (hReifyNat n).1) ((hReifyComb _ hRfObjElem).2.2.1)
  have hRfIntList : ∀ zs : List ℤ, khReifyList khReifyInt zs = some zs :=
    (hReifyComb _ (fun z => (hReifyInt z).1)).2.2.2
  have hRfIwPair : ∀ p : ℕ × ℕ, khReifyPair khPingBigNat khPingBigNat p = some p :=
    hReifyPair _ _ (fun n => (hReifyNat n).2) (fun n => (hReifyNat n).2)
  have hRfNatList : ∀ xs : List ℕ, khReifyList khReifyNat xs = some xs :=
    (hReifyComb _ (fun n => (hReifyNat n).1)).2.2.2
  have hRfSortedObjs : ∀ xs : List (ℤ × List (KhMatching × ℤ)),
      khReifyList (khReifyPair khReifyInt (khReifyHead some)) xs = some xs :=
    (hReifyComb _ (hReifyPair _ _ (fun z => (hReifyInt z).1)
      ((hReifyComb _ (fun _ => rfl)).2.2.1))).2.2.2

  
  let TrieDescsInv (curDescs : ℤ → List (Bool × ℕ × ℕ))
      (nT : KhNatTrie (ℕ × List (KhMatching × ℤ))) (hs : List ℤ) : Prop :=
    List.Pairwise (· < ·) hs ∧
    (∀ w : ℤ, w ∈ hs ↔ curDescs w ≠ []) ∧
    (∀ w : ℤ,
      (curDescs w).length ≤ 4096 ∧
      if curDescs w = [] then
        khTrieGet nT (khEncodeInt w) = none
      else
        khTrieGet nT (khEncodeInt w) =
          some ((curDescs w).length, ((curDescs w).map (khauObjOfDesc T.frontier c T w)).reverse))

  
  have hObjOfDescEval : ∀ (d : KhTangleDeg) (idx bits : ℕ) (res : Bool),
      d ∈ T.degs → bits < 4 →
      let dq : ℤ := if res then khfaQ1 c else khfaQ0 c
      let nh : ℤ := d.h + (if res then khfaH1 c else khfaH0 c)
      let M := (d.objs.getD idx ([], 0)).1
      let q := (d.objs.getD idx ([], 0)).2
      let sm := khSmoothCrossing T.frontier M c res
      khauObjOfDesc T.frontier c T nh (res, idx, bits) =
        (sm.mNew, Int.sub (Int.add (Int.add q dq) (Int.mul 2 (Int.ofNat (khPopcountFast bits))))
          (Int.ofNat sm.loops.length)) := by
    intro d idx bits res hdMem hbits
    have hPop : khPopcountFast bits = khPopcount bits := hPopFast bits (by omega)
    have hGetD : khGetObjs T d.h = d.objs := hGetObjsMem d hdMem
    unfold khauObjOfDesc khfaH0 khfaQ0 khfaH1 khfaQ1
    dsimp only
    rw [hPop]
    cases hPos : c.2.2.2.2 <;> cases res <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · have hSub : d.h + -1 - -1 = d.h := by omega
      rw [hSub, hGetD]; rfl
    · have hSub : d.h + 0 - -1 - 1 = d.h := by omega
      rw [hSub, hGetD]; rfl
    · have hSub : d.h + 0 - 0 = d.h := by omega
      rw [hSub, hGetD]; rfl
    · have hSub : d.h + 1 - 0 - 1 = d.h := by omega
      rw [hSub, hGetD]; rfl

  
  have hBitsLoopSpec : ∀ (rfB : ℕ × List (KhMatching × ℤ) → Option (ℕ × List (KhMatching × ℤ))),
      (∀ x, rfB x = some x) →
      ∀ (d : KhTangleDeg) (idx : ℕ) (res : Bool) (bRem bits : ℕ)
        (baseDescs : List (Bool × ℕ × ℕ))
        (nTb nT_out : KhNatTrie (ℕ × List (KhMatching × ℤ))) (iwb iw_out : ℕ),
        d ∈ T.degs →
        (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length ≤ 2 →
        bits + bRem = 1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length →
        baseDescs.length ≤ 4096 →
        (khTrieGet nTb (khEncodeInt (d.h + if res then khfaH1 c else khfaH0 c))).getD (0, []) =
          (baseDescs.length,
           (baseDescs.map (khauObjOfDesc T.frontier c T (d.h + if res then khfaH1 c else khfaH0 c))).reverse) →
        (∀ k ≥ 16 * (4 * idx + bits), iwb.testBit k = false) →
        khBuildAttachObjsLoop.idxLoop.bitsLoop rfB idx (d.objs.getD idx ([], 0)).2
          (if res then khfaQ1 c else khfaQ0 c)
          (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res)
          (khEncodeInt (d.h + if res then khfaH1 c else khfaH0 c))
          (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length
          bRem bits nTb iwb = some (nT_out, iw_out) →
        let nh : ℤ := d.h + (if res then khfaH1 c else khfaH0 c)
        let lCnt := (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length
        let added := (List.range bRem).map (fun t => (res, idx, bits + t))
        let outDescs := baseDescs ++ added
        outDescs.length ≤ 4096 ∧
        (bRem > 0 → khTrieGet nT_out (khEncodeInt nh) =
          some (outDescs.length, (outDescs.map (khauObjOfDesc T.frontier c T nh)).reverse)) ∧
        (∀ w : ℤ, w ≠ nh → khTrieGet nT_out (khEncodeInt w) = khTrieGet nTb (khEncodeInt w)) ∧
        (∀ k ≥ 16 * (4 * idx + (1 <<< lCnt)), iw_out.testBit k = false) ∧
        (∀ s < 4 * idx + bits, khLaneU16 iw_out s = khLaneU16 iwb s) ∧
        (∀ b : ℕ, bits ≤ b → b < 1 <<< lCnt →
          ∃ nidx < outDescs.length,
            outDescs.getD nidx (false, 0, 0) = (res, idx, b) ∧
            khLaneU16 iw_out (4 * idx + b) = nidx + 1) := by
    intro rfB hRfB d idx res bRem
    induction bRem with
    | zero =>
      intro bits baseDescs nTb nT_out iwb iw_out _ _ hSum hBaseLen _ hHigh hCall
      simp only [khBuildAttachObjsLoop.idxLoop.bitsLoop, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨rfl, rfl⟩
      have hBitsEq : bits = 1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length := by omega
      refine ⟨by simpa using hBaseLen, fun hPos => by omega, fun _ _ => rfl, ?_, fun _ _ => rfl, ?_⟩
      · rw [← hBitsEq]; exact hHigh
      · intro b hb1 hb2; omega
    | succ bRem ih =>
      intro bits baseDescs nTb nT_out iwb iw_out hdMem hLCnt hSum hBaseLen hBase hHigh hCall
      let dq : ℤ := if res then khfaQ1 c else khfaQ0 c
      let nh : ℤ := d.h + (if res then khfaH1 c else khfaH0 c)
      let M := (d.objs.getD idx ([], 0)).1
      let q := (d.objs.getD idx ([], 0)).2
      let sm := khSmoothCrossing T.frontier M c res
      let lCnt := sm.loops.length
      have hShiftBound : 1 <<< lCnt ≤ 4 := by
        change 1 <<< sm.loops.length ≤ 4
        have : sm.loops.length ≤ 2 := hLCnt
        interval_cases sm.loops.length <;> decide
      have hBitsLt4 : bits < 4 := by dsimp [lCnt, sm, M] at hShiftBound; omega
      simp only [khBuildAttachObjsLoop.idxLoop.bitsLoop, hTrieGetFast] at hCall
      change (match (khTrieGet nTb (khEncodeInt nh)).getD (0, []) with | (curLen, curRev) => _) = _ at hCall
      rw [hBase] at hCall
      dsimp only at hCall
      cases hLe4096 : Nat.ble (Nat.add baseDescs.length 1) 4096
      · rw [hLe4096] at hCall; simp at hCall
      · rw [hLe4096] at hCall
        have hLen1Le : baseDescs.length + 1 ≤ 4096 := (hBle _ 4096).mp hLe4096
        have hValU16 : Nat.add baseDescs.length 1 < 65536 := by
          change baseDescs.length + 1 < 65536; omega
        have hObjEq : (sm.mNew, Int.sub (Int.add (Int.add q dq) (Int.mul 2 (Int.ofNat (khPopcountFast bits))))
            (Int.ofNat lCnt)) = khauObjOfDesc T.frontier c T nh (res, idx, bits) :=
          (hObjOfDescEval d idx bits res hdMem hBitsLt4).symm
        have hSlotEq : Nat.lor (Nat.shiftLeft idx 2) bits = 4 * idx + bits := hSlot4Pack idx bits hBitsLt4
        let iwb' := Nat.lor iwb (Nat.shiftLeft (Nat.add baseDescs.length 1)
          (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) bits) 4))
        let newVal := (Nat.add baseDescs.length 1,
          (sm.mNew, Int.sub (Int.add (Int.add q dq) (Int.mul 2 (Int.ofNat (khPopcountFast bits)))) (Int.ofNat lCnt)) ::
            (baseDescs.map (khauObjOfDesc T.frontier c T nh)).reverse)
        have hSetB := (hStrictSet rfB hRfB nTb (khEncodeInt nh) (some newVal)).1
        rw [hSetB, (hReifyNat iwb').2, (hReifyNat (Nat.add bits 1)).1] at hCall
        dsimp only at hCall
        let nTb' := khTrieSet nTb (khEncodeInt nh) (some newVal)
        let baseDescs' := baseDescs ++ [(res, idx, bits)]
        have hGetNtb'Same : khTrieGet nTb' (khEncodeInt nh) =
            some (baseDescs'.length, (baseDescs'.map (khauObjOfDesc T.frontier c T nh)).reverse) := by
          have hNewValEq : newVal = (baseDescs.length + 1,
              khauObjOfDesc T.frontier c T nh (res, idx, bits) ::
                (baseDescs.map (khauObjOfDesc T.frontier c T nh)).reverse) := by
            change (baseDescs.length + 1,
              (sm.mNew, Int.sub (Int.add (Int.add q dq) (Int.mul 2 (Int.ofNat (khPopcountFast bits)))) (Int.ofNat lCnt)) ::
                (baseDescs.map (khauObjOfDesc T.frontier c T nh)).reverse) = _
            rw [hObjEq]
          dsimp [nTb', baseDescs']
          rw [hTrieGetSet, if_pos rfl, hNewValEq]
          simp
        have hGetNtb'Other : ∀ w : ℤ, w ≠ nh → khTrieGet nTb' (khEncodeInt w) = khTrieGet nTb (khEncodeInt w) := by
          intro w hw
          have hNeEnc : khEncodeInt w ≠ khEncodeInt nh := fun hEq => hw (hEncInj hEq)
          dsimp [nTb']; rw [hTrieGetSet, if_neg hNeEnc]
        have hIwb'Def : iwb' = Nat.lor iwb (Nat.shiftLeft (baseDescs.length + 1) (Nat.shiftLeft (4 * idx + bits) 4)) := by
          change Nat.lor iwb (Nat.shiftLeft (Nat.add baseDescs.length 1)
            (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) bits) 4)) = _
          rw [hSlotEq]
        obtain ⟨hWriteLane, hWriteHigh⟩ := hLane16Write iwb (4 * idx + bits) (baseDescs.length + 1)
          (by omega) hHigh
        rw [← hIwb'Def] at hWriteLane hWriteHigh
        have hHighNext : ∀ k ≥ 16 * (4 * idx + (bits + 1)), iwb'.testBit k = false := by
          intro k hk; exact hWriteHigh k (by omega)
        have hBase' : (khTrieGet nTb' (khEncodeInt nh)).getD (0, []) =
            (baseDescs'.length, (baseDescs'.map (khauObjOfDesc T.frontier c T nh)).reverse) := by
          rw [hGetNtb'Same]; rfl
        obtain ⟨hOutLen, hOutGet, hOutOther, hOutHigh, hOutPres, hOutNew⟩ :=
          ih (bits + 1) baseDescs' nTb' nT_out iwb' iw_out hdMem hLCnt (by omega)
            (by simpa [baseDescs'] using hLen1Le) hBase' hHighNext hCall
        have hRangeCons : (List.range (bRem + 1)).map (fun t => (res, idx, bits + t)) =
            (res, idx, bits) :: (List.range bRem).map (fun t => (res, idx, (bits + 1) + t)) := by
          rw [List.range_succ_eq_map]
          simp [List.map_map, Nat.add_assoc, Nat.add_comm 1]
        have hOutEq : baseDescs' ++ (List.range bRem).map (fun t => (res, idx, (bits + 1) + t)) =
            baseDescs ++ (List.range (bRem + 1)).map (fun t => (res, idx, bits + t)) := by
          dsimp [baseDescs']; rw [hRangeCons, List.append_assoc]; rfl
        refine ⟨by rw [← hOutEq]; exact hOutLen, ?_, ?_, hOutHigh, ?_, ?_⟩
        · intro _
          by_cases hRem0 : bRem = 0
          · subst hRem0
            simp only [khBuildAttachObjsLoop.idxLoop.bitsLoop, Option.some.injEq, Prod.mk.injEq] at hCall
            rcases hCall with ⟨rfl, rfl⟩
            rw [← hOutEq]; simpa using hGetNtb'Same
          · rw [← hOutEq]; exact hOutGet (by omega)
        · intro w hw
          rw [hOutOther w hw, hGetNtb'Other w hw]
        · intro s hs
          rw [hOutPres s (by omega), hWriteLane s, if_neg (by omega)]
        · intro b hbLo hbHi
          by_cases hEqB : b = bits
          · subst hEqB
            refine ⟨baseDescs.length, ?_, ?_, ?_⟩
            · rw [← hOutEq]; dsimp [baseDescs']; simp
            · rw [hRangeCons, List.getD_append_right baseDescs _ (false, 0, 0) baseDescs.length (le_refl _), Nat.sub_self]
              rfl
            · rw [hOutPres (4 * idx + b) (by omega), hWriteLane (4 * idx + b), if_pos rfl]
          · obtain ⟨nidx, hnLt, hnGet, hnLane⟩ := hOutNew b (by omega) hbHi
            rw [hOutEq] at hnLt hnGet
            exact ⟨nidx, hnLt, hnGet, hnLane⟩

  
  let IwPrefInv (d : KhTangleDeg) (curDescs : ℤ → List (Bool × ℕ × ℕ))
      (idx : ℕ) (res : Bool) (iw : ℕ) : Prop :=
    (∀ k ≥ 16 * (4 * idx), iw.testBit k = false) ∧
    (∀ i < idx, ∀ b < 4,
      let nh := d.h + (if res then khfaH1 c else khfaH0 c)
      if khfaInWin win nh = true ∧
         b < 1 <<< (khSmoothCrossing T.frontier (d.objs.getD i ([], 0)).1 c res).loops.length then
        ∃ nidx < (curDescs nh).length,
          (curDescs nh).getD nidx (false, 0, 0) = (res, i, b) ∧
          khLaneU16 iw (4 * i + b) = nidx + 1
      else
        khLaneU16 iw (4 * i + b) = 0)

  have hIwPrefExt : ∀ (d : KhTangleDeg) (cd1 cd2 : ℤ → List (Bool × ℕ × ℕ))
      (idx : ℕ) (res : Bool) (iw : ℕ),
      (∀ w : ℤ, ∃ ext, cd2 w = cd1 w ++ ext) →
      IwPrefInv d cd1 idx res iw → IwPrefInv d cd2 idx res iw := by
    intro d cd1 cd2 idx res iw hExt ⟨hHigh, hSlots⟩
    refine ⟨hHigh, ?_⟩
    intro i hi b hb
    have hOld := hSlots i hi b hb
    dsimp only at hOld ⊢
    let nh := d.h + (if res then khfaH1 c else khfaH0 c)
    by_cases hCond : khfaInWin win nh = true ∧
        b < 1 <<< (khSmoothCrossing T.frontier (d.objs.getD i ([], 0)).1 c res).loops.length
    · rw [if_pos hCond] at hOld ⊢
      obtain ⟨nidx, hnLt, hnGet, hnLane⟩ := hOld
      obtain ⟨ext, hEq⟩ := hExt nh
      dsimp only [nh] at hEq hnLt ⊢
      refine ⟨nidx, by rw [hEq]; simp; omega, ?_, hnLane⟩
      rw [hEq, List.getD_append _ ext (false, 0, 0) nidx hnLt]
      exact hnGet
    · rw [if_neg hCond] at hOld ⊢
      exact hOld

  have hStepResSpec : ∀ (rfB : ℕ × List (KhMatching × ℤ) → Option (ℕ × List (KhMatching × ℤ))),
      (∀ x, rfB x = some x) →
      ∀ (d : KhTangleDeg) (idx : ℕ) (res : Bool)
        (curDescs : ℤ → List (Bool × ℕ × ℕ))
        (nT_in nT_out : KhNatTrie (ℕ × List (KhMatching × ℤ)))
        (iw_in iw_out : ℕ) (hs_in hs_out : List ℤ),
        d ∈ T.degs →
        (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length ≤ 2 →
        TrieDescsInv curDescs nT_in hs_in →
        IwPrefInv d curDescs idx res iw_in →
        (match (match win with
                | none => true
                | some (lo, hi) =>
                    khIntLe lo (Int.add d.h (if res then khfaH1 c else khfaH0 c)) &&
                    khIntLe (Int.add d.h (if res then khfaH1 c else khfaH0 c)) hi) with
         | false => some (nT_in, iw_in, hs_in)
         | true =>
             let dh : ℤ := if res then khfaH1 c else khfaH0 c
             let dq : ℤ := if res then khfaQ1 c else khfaQ0 c
             let sm := khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res
             let nhEnc := khEncodeInt (Int.add d.h dh)
             let lCnt := sm.loops.length
             let hs_next := (khReifyList khReifyInt (khInsertIntSorted (Int.add d.h dh) hs_in)).getD
               (khInsertIntSorted (Int.add d.h dh) hs_in)
             match khBuildAttachObjsLoop.idxLoop.bitsLoop rfB idx (d.objs.getD idx ([], 0)).2 dq sm nhEnc lCnt
                     (Nat.shiftLeft 1 lCnt) 0 nT_in iw_in,
                   khReifyList khReifyInt hs_next with
             | some (nTo, iwo), some hsF => some (nTo, iwo, hsF)
             | _, _ => none) = some (nT_out, iw_out, hs_out) →
        let nh : ℤ := d.h + (if res then khfaH1 c else khfaH0 c)
        let sm := khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res
        let itemDescs := if khfaInWin win nh = true then
            (List.range (1 <<< sm.loops.length)).map (fun b => (res, idx, b))
          else []
        let nextDescs : ℤ → List (Bool × ℕ × ℕ) :=
          fun w => if w = nh then curDescs w ++ itemDescs else curDescs w
        TrieDescsInv nextDescs nT_out hs_out ∧
        IwPrefInv d nextDescs (idx + 1) res iw_out ∧
        (∀ w : ℤ, ∃ ext, nextDescs w = curDescs w ++ ext) := by
    intro rfB hRfB d idx res curDescs nT_in nT_out iw_in iw_out hs_in hs_out
      hdMem hLCnt hTrieInv hIwInv hStep
    let dh : ℤ := if res then khfaH1 c else khfaH0 c
    let dq : ℤ := if res then khfaQ1 c else khfaQ0 c
    let nh : ℤ := d.h + dh
    let M := (d.objs.getD idx ([], 0)).1
    let q := (d.objs.getD idx ([], 0)).2
    let sm := khSmoothCrossing T.frontier M c res
    have hAddDef : Int.add d.h dh = nh := rfl
    have hWinDef : (match win with | none => true | some (lo, hi) => khIntLe lo nh && khIntLe nh hi) =
        khfaInWin win nh := rfl
    rw [hAddDef, hWinDef] at hStep
    cases hW : khfaInWin win nh
    · rw [hW] at hStep
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl⟩
      dsimp only
      have hW' : khfaInWin win (d.h + if res then khfaH1 c else khfaH0 c) = false := hW
      have hNextEq : (fun w : ℤ => if w = d.h + (if res then khfaH1 c else khfaH0 c) then
          curDescs w ++ (if khfaInWin win (d.h + if res then khfaH1 c else khfaH0 c) = true then
            (List.range (1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length)).map
              (fun b => (res, idx, b)) else []) else curDescs w) = curDescs := by
        funext w
        by_cases hw : w = d.h + (if res then khfaH1 c else khfaH0 c)
        · rw [if_pos hw, if_neg (by rw [hW']; decide), List.append_nil]
        · rw [if_neg hw]
      rw [hNextEq]
      refine ⟨hTrieInv, ?_, fun w => ⟨[], by rw [congrFun hNextEq w, List.append_nil]⟩⟩
      refine ⟨by intro k hk; exact hIwInv.1 k (by omega), ?_⟩
      intro i hi b hb
      by_cases hEqI : i = idx
      · rcases hEqI with rfl
        dsimp only
        rw [if_neg (by rw [hW']; intro h; exact Bool.false_ne_true h.1)]
        exact hLane16Zero iw_in (4 * i + b) (fun k hk => hIwInv.1 k (by omega))
      · exact hIwInv.2 i (by omega) b hb
    · rw [hW] at hStep
      dsimp only at hStep
      change (match khBuildAttachObjsLoop.idxLoop.bitsLoop rfB idx q dq sm (khEncodeInt (Int.add d.h dh)) sm.loops.length
                  (Nat.shiftLeft 1 sm.loops.length) 0 nT_in iw_in,
                khReifyList khReifyInt ((khReifyList khReifyInt (khInsertIntSorted (Int.add d.h dh) hs_in)).getD
                  (khInsertIntSorted (Int.add d.h dh) hs_in)) with
              | some (nTo, iwo), some hsF => some (nTo, iwo, hsF)
              | _, _ => none) = some (nT_out, iw_out, hs_out) at hStep
      rw [hAddDef, hRfIntList (khInsertIntSorted nh hs_in)] at hStep
      dsimp only [Option.getD_some] at hStep
      rw [hRfIntList (khInsertIntSorted nh hs_in)] at hStep
      cases hBL : khBuildAttachObjsLoop.idxLoop.bitsLoop rfB idx q dq sm (khEncodeInt nh) sm.loops.length
          (Nat.shiftLeft 1 sm.loops.length) 0 nT_in iw_in with
      | none => rw [hBL] at hStep; simp at hStep
      | some pOut =>
        rw [hBL] at hStep
        rcases pOut with ⟨nTo, iwo⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hStep
        rcases hStep with ⟨rfl, rfl, rfl⟩
        have hShiftPos : 0 < 1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length := by
          interval_cases (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length <;> decide
        have hShiftLe4 : 1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length ≤ 4 := by
          interval_cases (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length <;> decide
        have hBaseGetD : (khTrieGet nT_in (khEncodeInt nh)).getD (0, []) =
            ((curDescs nh).length, ((curDescs nh).map (khauObjOfDesc T.frontier c T nh)).reverse) := by
          have hT := (hTrieInv.2.2 nh).2
          by_cases hEmp : curDescs nh = []
          · rw [if_pos hEmp] at hT; rw [hT, hEmp]; rfl
          · rw [if_neg hEmp] at hT; rw [hT]; rfl
        obtain ⟨hOutLen, hOutGet, hOutOther, hOutHigh, hOutPres, hOutNew⟩ :=
          hBitsLoopSpec rfB hRfB d idx res (1 <<< sm.loops.length) 0 (curDescs nh) nT_in nTo iw_in iwo
            hdMem hLCnt (Nat.zero_add _) (hTrieInv.2.2 nh).1 hBaseGetD
            (by intro k hk; exact hIwInv.1 k (by omega)) hBL
        simp only [Nat.zero_add] at hOutLen hOutGet hOutPres hOutNew
        let itemDescs := (List.range (1 <<< sm.loops.length)).map (fun b => (res, idx, b))
        let nextDescs : ℤ → List (Bool × ℕ × ℕ) :=
          fun w => if w = nh then curDescs w ++ itemDescs else curDescs w
        have hExtAll : ∀ w : ℤ, ∃ ext, nextDescs w = curDescs w ++ ext := by
          intro w; dsimp [nextDescs]
          by_cases hw : w = nh
          · exact ⟨itemDescs, by rw [if_pos hw]⟩
          · exact ⟨[], by rw [if_neg hw, List.append_nil]⟩
        have hItemNeNil : itemDescs ≠ [] := by
          intro hNil
          have hLen0 : itemDescs.length = 0 := by rw [hNil]; rfl
          dsimp [itemDescs] at hLen0
          rw [List.length_map, List.length_range] at hLen0
          have : 0 < 1 <<< sm.loops.length := hShiftPos
          omega
        obtain ⟨hPwHsOut, hMemHsOut⟩ := hInsInt nh hs_in hTrieInv.1
        have hTrieInvOut : TrieDescsInv nextDescs nTo (khInsertIntSorted nh hs_in) := by
          refine ⟨hPwHsOut, ?_, ?_⟩
          · intro w
            rw [hMemHsOut w]
            dsimp [nextDescs]
            by_cases hw : w = nh
            · subst hw
              rw [if_pos rfl]
              exact ⟨fun _ hAppNil => hItemNeNil (List.append_eq_nil_iff.mp hAppNil).2,
                     fun _ => Or.inl rfl⟩
            · rw [if_neg hw, hTrieInv.2.1 w]
              exact ⟨fun h => h.resolve_left hw, fun h => Or.inr h⟩
          · let P (w : ℤ) (L : List (Bool × ℕ × ℕ)) : Prop :=
              L.length ≤ 4096 ∧
                if L = [] then khTrieGet nTo (khEncodeInt w) = none
                else khTrieGet nTo (khEncodeInt w) =
                  some (L.length, (L.map (khauObjOfDesc T.frontier c T w)).reverse)
            intro w
            change P w (nextDescs w)
            by_cases hw : w = nh
            · subst hw
              have hEq : nextDescs nh = curDescs nh ++ itemDescs := if_pos rfl
              rw [hEq]
              dsimp only [P]
              have hNeNil : curDescs nh ++ itemDescs ≠ [] :=
                fun hAppNil => hItemNeNil (List.append_eq_nil_iff.mp hAppNil).2
              exact ⟨hOutLen, by rw [if_neg hNeNil]; exact hOutGet hShiftPos⟩
            · have hEq : nextDescs w = curDescs w := if_neg hw
              rw [hEq]
              dsimp only [P]
              rw [hOutOther w hw]
              exact hTrieInv.2.2 w
        have hW' : khfaInWin win (d.h + if res then khfaH1 c else khfaH0 c) = true := hW
        have hIwInvOut : IwPrefInv d nextDescs (idx + 1) res iwo := by
          refine ⟨?_, ?_⟩
          · intro k hk
            exact hOutHigh k (le_trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_left hShiftLe4 (4 * idx))) (by omega))
          · intro i hi b hb
            by_cases hEqI : i = idx
            · rcases hEqI with rfl
              dsimp only
              by_cases hbLt : b < 1 <<< (khSmoothCrossing T.frontier (d.objs.getD i ([], 0)).1 c res).loops.length
              · rw [if_pos ⟨hW', hbLt⟩]
                obtain ⟨nidx, hnLt, hnGet, hnLane⟩ := hOutNew b (Nat.zero_le b) hbLt
                dsimp only [nextDescs, nh, dh]
                rw [if_pos rfl]
                exact ⟨nidx, hnLt, hnGet, hnLane⟩
              · rw [if_neg (fun h => hbLt h.2)]
                exact hLane16Zero iwo (4 * i + b) (fun k hk =>
                  hOutHigh k (le_trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_left (Nat.le_of_not_lt hbLt) (4 * i))) hk))
            · have hOld := (hIwPrefExt d curDescs nextDescs idx res iw_in hExtAll hIwInv).2 i (by omega) b hb
              have hPres : khLaneU16 iwo (4 * i + b) = khLaneU16 iw_in (4 * i + b) :=
                hOutPres (4 * i + b) (by omega)
              rw [hPres]
              exact hOld
        dsimp only
        have hGoalNextEq : (fun w : ℤ =>
            if w = d.h + (if res then khfaH1 c else khfaH0 c) then
              curDescs w ++ (if khfaInWin win (d.h + if res then khfaH1 c else khfaH0 c) = true then
                (List.range (1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length)).map
                  (fun b => (res, idx, b)) else [])
            else curDescs w) = nextDescs := by
          funext w
          rw [if_pos hW']
        rw [hGoalNextEq]
        exact ⟨hTrieInvOut, hIwInvOut, fun w =>
          let ⟨ext, hext⟩ := hExtAll w
          ⟨ext, (congrFun hGoalNextEq w).trans hext⟩⟩

  
  have hIdxLoopSpec : ∀ (rfB : ℕ × List (KhMatching × ℤ) → Option (ℕ × List (KhMatching × ℤ))),
      (∀ x, rfB x = some x) →
      ∀ (smVec : KhVec256 (KhSmoothData × KhSmoothData)) (mw : ℕ) (d : KhTangleDeg)
        (objsRem objsPref : List (KhMatching × ℤ)) (idx : ℕ)
        (baseDescs : ℤ → List (Bool × ℕ × ℕ))
        (nT nT_out : KhNatTrie (ℕ × List (KhMatching × ℤ)))
        (iwF iwT iwF_out iwT_out : ℕ) (hAcc hs_out : List ℤ),
        d ∈ T.degs →
        d.objs = objsPref ++ objsRem →
        idx = objsPref.length →
        (∀ i < d.objs.length,
          let M := (d.objs.getD i ([], 0)).1
          khVec256Get smVec (khLaneU16 mw i) =
            (khSmoothCrossing T.frontier M c false, khSmoothCrossing T.frontier M c true) ∧
          (khSmoothCrossing T.frontier M c false).loops.length ≤ 2 ∧
          (khSmoothCrossing T.frontier M c true).loops.length ≤ 2) →
        TrieDescsInv baseDescs nT hAcc →
        IwPrefInv d baseDescs idx false iwF →
        IwPrefInv d baseDescs idx true iwT →
        khBuildAttachObjsLoop.idxLoop win (khfaH0 c) (khfaQ0 c) (khfaH1 c) (khfaQ1 c)
          smVec d.h mw rfB idx objsRem nT iwF iwT hAcc = some (nT_out, iwF_out, iwT_out, hs_out) →
        let remBlock (res : Bool) : List (Bool × ℕ × ℕ) :=
          ((List.range objsRem.length).map (idx + ·)).flatMap (fun i =>
            let M := (d.objs.getD i ([], 0)).1
            let lCnt := (khSmoothCrossing T.frontier M c res).loops.length
            (List.range (1 <<< lCnt)).map (fun b => (res, i, b)))
        let outDescs : ℤ → List (Bool × ℕ × ℕ) := fun w =>
          baseDescs w ++
            (if khfaInWin win w = true ∧ d.h + khfaH0 c = w then remBlock false else []) ++
            (if khfaInWin win w = true ∧ d.h + khfaH1 c = w then remBlock true else [])
        TrieDescsInv outDescs nT_out hs_out ∧
        IwPrefInv d outDescs d.objs.length false iwF_out ∧
        IwPrefInv d outDescs d.objs.length true iwT_out := by
    intro rfB hRfB smVec mw d objsRem
    induction objsRem with
    | nil =>
      intro objsPref idx baseDescs nT nT_out iwF iwT iwF_out iwT_out hAcc hs_out
        _ hObjsEq hIdx _ hTrieInv hIwF hIwT hCall
      simp only [khBuildAttachObjsLoop.idxLoop, (hReifyNat iwF).2, (hReifyNat iwT).2,
        Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨rfl, rfl, rfl, rfl⟩
      have hOutEq : (fun w : ℤ =>
          baseDescs w ++
            (if khfaInWin win w = true ∧ d.h + khfaH0 c = w then [] else []) ++
            (if khfaInWin win w = true ∧ d.h + khfaH1 c = w then [] else [])) = baseDescs := by
        funext w; split_ifs <;> simp
      have hLenEq : d.objs.length = idx := by rw [hObjsEq, List.append_nil, hIdx]
      rw [hLenEq]
      simpa [hOutEq] using ⟨hTrieInv, hIwF, hIwT⟩
    | cons mq rest ih =>
      rcases mq with ⟨M_cur, q_cur⟩
      intro objsPref idx baseDescs nT nT_out iwF iwT iwF_out iwT_out hAcc hs_out
        hdMem hObjsEq hIdx hSmAt hTrieInv hIwF hIwT hCall
      have hIdxLt : idx < d.objs.length := by rw [hObjsEq, hIdx]; simp
      have hGetIdx : d.objs.getD idx ([], 0) = (M_cur, q_cur) := by
        rw [hObjsEq, hIdx, List.getD_append_right objsPref ((M_cur, q_cur) :: rest) ([], 0)
          objsPref.length (le_refl _), Nat.sub_self]
        rfl
      obtain ⟨hSmEq, hL0, hL1⟩ := hSmAt idx hIdxLt
      rw [hGetIdx] at hSmEq hL0 hL1
      simp only [khBuildAttachObjsLoop.idxLoop] at hCall
      change khVec256Get smVec (Nat.land (Nat.shiftRight mw (Nat.shiftLeft idx 4)) 65535) = _ at hSmEq
      rw [hSmEq] at hCall
      dsimp only at hCall
      
      let step0Opt :=
        match (match win with | none => true | some (lo, hi) => khIntLe lo (Int.add d.h (khfaH0 c)) && khIntLe (Int.add d.h (khfaH0 c)) hi) with
        | false => some (nT, iwF, hAcc)
        | true =>
            let nhEnc := khEncodeInt (Int.add d.h (khfaH0 c))
            let smF := khSmoothCrossing T.frontier M_cur c false
            let lCnt := smF.loops.length
            let hs_next := (khReifyList khReifyInt (khInsertIntSorted (Int.add d.h (khfaH0 c)) hAcc)).getD
              (khInsertIntSorted (Int.add d.h (khfaH0 c)) hAcc)
            match khBuildAttachObjsLoop.idxLoop.bitsLoop rfB idx q_cur (khfaQ0 c) smF nhEnc lCnt
                    (Nat.shiftLeft 1 lCnt) 0 nT iwF,
                  khReifyList khReifyInt hs_next with
            | some (nTo, iwo), some hsF => some (nTo, iwo, hsF)
            | _, _ => none
      change (match step0Opt with
        | none => none
        | some (nT1, iwF', hAcc1) => _) = _ at hCall
      cases hS0 : step0Opt with
      | none => rw [hS0] at hCall; simp at hCall
      | some p1 =>
        rw [hS0] at hCall
        rcases p1 with ⟨nT1, iwF', hAcc1⟩
        dsimp only at hCall
        have hMcur : M_cur = (d.objs.getD idx ([], 0)).1 := by rw [hGetIdx]
        have hQcur : q_cur = (d.objs.getD idx ([], 0)).2 := by rw [hGetIdx]
        have hS0Typed := hS0
        dsimp only [step0Opt] at hS0Typed
        rw [hMcur, hQcur] at hS0Typed
        have hL0' : (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c false).loops.length ≤ 2 := by
          rw [← hMcur]; exact hL0
        have hStep0 := hStepResSpec rfB hRfB d idx false baseDescs nT nT1 iwF iwF' hAcc hAcc1
          hdMem hL0' hTrieInv hIwF hS0Typed
        rcases hStep0 with ⟨hTrie1, hIwF1, hExt0⟩
        have hIwT1 : IwPrefInv d _ idx true iwT := hIwPrefExt d baseDescs _ idx true iwT hExt0 hIwT
        
        rw [(hReifyNat (Nat.add idx 1)).1] at hCall
        let step1Opt :=
          match (match win with | none => true | some (lo, hi) => khIntLe lo (Int.add d.h (khfaH1 c)) && khIntLe (Int.add d.h (khfaH1 c)) hi) with
          | false => some (nT1, iwT, hAcc1)
          | true =>
              let nhEnc := khEncodeInt (Int.add d.h (khfaH1 c))
              let smT := khSmoothCrossing T.frontier M_cur c true
              let lCnt := smT.loops.length
              let hs_next := (khReifyList khReifyInt (khInsertIntSorted (Int.add d.h (khfaH1 c)) hAcc1)).getD
                (khInsertIntSorted (Int.add d.h (khfaH1 c)) hAcc1)
              match khBuildAttachObjsLoop.idxLoop.bitsLoop rfB idx q_cur (khfaQ1 c) smT nhEnc lCnt
                      (Nat.shiftLeft 1 lCnt) 0 nT1 iwT,
                    khReifyList khReifyInt hs_next with
              | some (nTo, iwo), some hsF => some (nTo, iwo, hsF)
              | _, _ => none
        change (match step1Opt, some (Nat.add idx 1) with
          | some (nT2, iwT', hAcc2), some idx' =>
              khBuildAttachObjsLoop.idxLoop win (khfaH0 c) (khfaQ0 c) (khfaH1 c) (khfaQ1 c)
                smVec d.h mw rfB idx' rest nT2 iwF' iwT' hAcc2
          | _, _ => none) = _ at hCall
        cases hS1 : step1Opt with
        | none => rw [hS1] at hCall; simp at hCall
        | some p2 =>
          rw [hS1] at hCall
          rcases p2 with ⟨nT2, iwT', hAcc2⟩
          dsimp only at hCall
          have hS1Typed := hS1
          dsimp only [step1Opt] at hS1Typed
          rw [hMcur, hQcur] at hS1Typed
          have hL1' : (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c true).loops.length ≤ 2 := by
            rw [← hMcur]; exact hL1
          obtain ⟨hTrie2, hIwT2, hExt1⟩ := hStepResSpec rfB hRfB d idx true _ nT1 nT2 iwT iwT' hAcc1 hAcc2
            hdMem hL1' hTrie1 hIwT1 hS1Typed
          have hIwF2 : IwPrefInv d _ (idx + 1) false iwF' := hIwPrefExt d _ _ (idx + 1) false iwF' hExt1 hIwF1
          have hObjsEq' : d.objs = (objsPref ++ [(M_cur, q_cur)]) ++ rest := by
            simpa [List.append_assoc] using hObjsEq
          obtain ⟨hTrieFin, hIwFFin, hIwTFin⟩ := ih (objsPref ++ [(M_cur, q_cur)]) (idx + 1)
            _ nT2 nT_out iwF' iwT' iwF_out iwT_out hAcc2 hs_out
            hdMem hObjsEq' (by simp [hIdx]) hSmAt hTrie2 hIwF2 hIwT2 hCall
          
          have hNhNe : d.h + khfaH0 c ≠ d.h + khfaH1 c := by rw [hH1EqH0Add1]; omega
          have hRangeShift : ∀ (res : Bool),
              ((List.range (rest.length + 1)).map (idx + ·)).flatMap (fun i =>
                let M := (d.objs.getD i ([], 0)).1
                let lCnt := (khSmoothCrossing T.frontier M c res).loops.length
                (List.range (1 <<< lCnt)).map (fun b => (res, i, b))) =
              (List.range (1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length)).map
                (fun b => (res, idx, b)) ++
              ((List.range rest.length).map ((idx + 1) + ·)).flatMap (fun i =>
                let M := (d.objs.getD i ([], 0)).1
                let lCnt := (khSmoothCrossing T.frontier M c res).loops.length
                (List.range (1 <<< lCnt)).map (fun b => (res, i, b))) := by
            intro res
            have hMapIdx : (List.range (rest.length + 1)).map (idx + ·) =
                idx :: (List.range rest.length).map ((idx + 1) + ·) := by
              rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
              congr 1
              apply List.map_congr_left
              intro x _
              dsimp [Function.comp]
              omega
            rw [hMapIdx, List.flatMap_cons]
          let lhsDescs : ℤ → List (Bool × ℕ × ℕ) := fun w =>
            (if w = d.h + khfaH1 c then
              (if w = d.h + khfaH0 c then
                baseDescs w ++ (if khfaInWin win (d.h + khfaH0 c) = true then
                  (List.range (1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c false).loops.length)).map
                    (fun b => (false, idx, b)) else [])
               else baseDescs w) ++
              (if khfaInWin win (d.h + khfaH1 c) = true then
                (List.range (1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c true).loops.length)).map
                  (fun b => (true, idx, b)) else [])
             else
              if w = d.h + khfaH0 c then
                baseDescs w ++ (if khfaInWin win (d.h + khfaH0 c) = true then
                  (List.range (1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c false).loops.length)).map
                    (fun b => (false, idx, b)) else [])
              else baseDescs w) ++
            (if khfaInWin win w = true ∧ d.h + khfaH0 c = w then
              ((List.range rest.length).map ((idx + 1) + ·)).flatMap (fun i =>
                let M := (d.objs.getD i ([], 0)).1
                let lCnt := (khSmoothCrossing T.frontier M c false).loops.length
                (List.range (1 <<< lCnt)).map (fun b => (false, i, b))) else []) ++
            (if khfaInWin win w = true ∧ d.h + khfaH1 c = w then
              ((List.range rest.length).map ((idx + 1) + ·)).flatMap (fun i =>
                let M := (d.objs.getD i ([], 0)).1
                let lCnt := (khSmoothCrossing T.frontier M c true).loops.length
                (List.range (1 <<< lCnt)).map (fun b => (true, i, b))) else [])
          let rhsDescs : ℤ → List (Bool × ℕ × ℕ) := fun w =>
            baseDescs w ++
              (if khfaInWin win w = true ∧ d.h + khfaH0 c = w then
                ((List.range (rest.length + 1)).map (idx + ·)).flatMap (fun i =>
                  let M := (d.objs.getD i ([], 0)).1
                  let lCnt := (khSmoothCrossing T.frontier M c false).loops.length
                  (List.range (1 <<< lCnt)).map (fun b => (false, i, b))) else []) ++
              (if khfaInWin win w = true ∧ d.h + khfaH1 c = w then
                ((List.range (rest.length + 1)).map (idx + ·)).flatMap (fun i =>
                  let M := (d.objs.getD i ([], 0)).1
                  let lCnt := (khSmoothCrossing T.frontier M c true).loops.length
                  (List.range (1 <<< lCnt)).map (fun b => (true, i, b))) else [])
          have hDescsFunEq : lhsDescs = rhsDescs := by
            funext w
            dsimp only [lhsDescs, rhsDescs]
            rw [hRangeShift false, hRangeShift true]
            by_cases hw0 : w = d.h + khfaH0 c
            · subst hw0
              have hw1 : d.h + khfaH0 c ≠ d.h + khfaH1 c := hNhNe
              cases hWin0 : khfaInWin win (d.h + khfaH0 c) <;> simp [hw1, hw1.symm, List.append_assoc]
            · by_cases hw1 : w = d.h + khfaH1 c
              · subst hw1
                have hw0' : d.h + khfaH1 c ≠ d.h + khfaH0 c := hNhNe.symm
                cases hWin1 : khfaInWin win (d.h + khfaH1 c) <;> simp [hw0', hw0'.symm, List.append_assoc]
              · have hw0' : d.h + khfaH0 c ≠ w := fun h => hw0 h.symm
                have hw1' : d.h + khfaH1 c ≠ w := fun h => hw1 h.symm
                simp [hw0, hw1, hw0', hw1']
          change TrieDescsInv lhsDescs nT_out hs_out at hTrieFin
          change IwPrefInv d lhsDescs d.objs.length false iwF_out at hIwFFin
          change IwPrefInv d lhsDescs d.objs.length true iwT_out at hIwTFin
          rw [hDescsFunEq] at hTrieFin hIwFFin hIwTFin
          exact ⟨hTrieFin, hIwFFin, hIwTFin⟩

  
  let partDescs (pref : List KhTangleDeg) (w : ℤ) : List (Bool × ℕ × ℕ) :=
    if khfaInWin win w = true then
      pref.flatMap (fun d =>
        (if d.h + khfaH0 c = w then khauBlockDescs T.frontier c d.objs false else []) ++
        (if d.h + khfaH1 c = w then khauBlockDescs T.frontier c d.objs true else []))
    else []

  let IwFullInv (d : KhTangleDeg) (cd : ℤ → List (Bool × ℕ × ℕ)) (iwF iwT : ℕ) : Prop :=
    ∀ (res : Bool) (idx b : ℕ), b < 4 →
      let iw := if res then iwT else iwF
      let nh := d.h + (if res then khfaH1 c else khfaH0 c)
      if khfaInWin win nh = true ∧ idx < d.objs.length ∧
         b < 1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length then
        ∃ nidx < (cd nh).length,
          (cd nh).getD nidx (false, 0, 0) = (res, idx, b) ∧
          khfaIwSlot iw idx b = nidx + 1
      else
        khfaIwSlot iw idx b = 0

  have hIwFullOfPref : ∀ (d : KhTangleDeg) (cd : ℤ → List (Bool × ℕ × ℕ)) (iwF iwT : ℕ),
      IwPrefInv d cd d.objs.length false iwF →
      IwPrefInv d cd d.objs.length true iwT →
      IwFullInv d cd iwF iwT := by
    intro d cd iwF iwT hF hT res idx b hb
    dsimp only
    have hSlotEq : khfaIwSlot (if res then iwT else iwF) idx b =
        khLaneU16 (if res then iwT else iwF) (4 * idx + b) := by
      unfold khfaIwSlot khLaneU16
      rw [hSlot4Pack idx b hb]
    rw [hSlotEq]
    have hChosen : IwPrefInv d cd d.objs.length res (if res then iwT else iwF) := by
      cases res <;> simpa using ‹_›
    by_cases hIdxLt : idx < d.objs.length
    · have h1 := hChosen.2 idx hIdxLt b hb
      dsimp only at h1
      by_cases hCond : khfaInWin win (d.h + if res then khfaH1 c else khfaH0 c) = true ∧
          b < 1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length
      · rw [if_pos ⟨hCond.1, hIdxLt, hCond.2⟩]
        rw [if_pos hCond] at h1
        exact h1
      · rw [if_neg (fun ⟨h1a, _, h3a⟩ => hCond ⟨h1a, h3a⟩)]
        rw [if_neg hCond] at h1
        exact h1
    · rw [if_neg (fun ⟨_, h2a, _⟩ => hIdxLt h2a)]
      exact hLane16Zero _ (4 * idx + b) (fun k hk => hChosen.1 k (by omega))

  have hIwFullExt : ∀ (d : KhTangleDeg) (cd1 cd2 : ℤ → List (Bool × ℕ × ℕ)) (iwF iwT : ℕ),
      (∀ w : ℤ, ∃ ext, cd2 w = cd1 w ++ ext) →
      IwFullInv d cd1 iwF iwT → IwFullInv d cd2 iwF iwT := by
    intro d cd1 cd2 iwF iwT hExt hFull res idx b hb
    have hOld := hFull res idx b hb
    dsimp only at hOld ⊢
    let nh := d.h + (if res then khfaH1 c else khfaH0 c)
    by_cases hCond : khfaInWin win nh = true ∧ idx < d.objs.length ∧
        b < 1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length
    · rw [if_pos hCond] at hOld ⊢
      obtain ⟨nidx, hnLt, hnGet, hnSlot⟩ := hOld
      obtain ⟨ext, hEq⟩ := hExt nh
      dsimp only [nh] at hEq hnLt ⊢
      refine ⟨nidx, by rw [hEq]; simp; omega, ?_, hnSlot⟩
      rw [hEq, List.getD_append _ ext (false, 0, 0) nidx hnLt]
      exact hnGet
    · rw [if_neg hCond] at hOld ⊢
      exact hOld

  have hObjsLoopSpec : ∀ (smVec : KhVec256 (KhSmoothData × KhSmoothData))
      (midWordsTrie : KhNatTrie (ℕ × ℕ))
      (ds pref : List KhTangleDeg)
      (nTr nTrFin : KhNatTrie (ℕ × List (KhMatching × ℤ)))
      (iwTr iwTrFin : KhNatTrie (ℕ × ℕ))
      (hs hsFin : List ℤ),
      T.degs = pref ++ ds →
      (∀ d ∈ T.degs, ∀ i < d.objs.length,
        let mw := ((khTrieGet midWordsTrie (khEncodeInt d.h)).getD (0, 0)).2
        let M := (d.objs.getD i ([], 0)).1
        khVec256Get smVec (khLaneU16 mw i) =
          (khSmoothCrossing T.frontier M c false, khSmoothCrossing T.frontier M c true) ∧
        (khSmoothCrossing T.frontier M c false).loops.length ≤ 2 ∧
        (khSmoothCrossing T.frontier M c true).loops.length ≤ 2) →
      TrieDescsInv (partDescs pref) nTr hs →
      (∀ d ∈ pref, ∃ iwF iwT : ℕ,
        khTrieGet iwTr (khEncodeInt d.h) = some (iwF, iwT) ∧
        IwFullInv d (partDescs pref) iwF iwT) →
      (∀ z : ℤ, (∀ d ∈ pref, d.h ≠ z) → khTrieGet iwTr (khEncodeInt z) = none) →
      khBuildAttachObjsLoop win (khfaH0 c) (khfaQ0 c) (khfaH1 c) (khfaQ1 c)
        smVec midWordsTrie ds nTr iwTr hs = some (nTrFin, iwTrFin, hsFin) →
      TrieDescsInv (partDescs T.degs) nTrFin hsFin ∧
      (∀ d ∈ T.degs, ∃ iwF iwT : ℕ,
        khTrieGet iwTrFin (khEncodeInt d.h) = some (iwF, iwT) ∧
        IwFullInv d (partDescs T.degs) iwF iwT) ∧
      (∀ z : ℤ, (∀ d ∈ T.degs, d.h ≠ z) → khTrieGet iwTrFin (khEncodeInt z) = none) := by
    intro smVec midWordsTrie ds
    induction ds with
    | nil =>
      intro pref nTr nTrFin iwTr iwTrFin hs hsFin hDegsEq _ hTrieInv hIwSome hIwNone hCall
      simp only [khBuildAttachObjsLoop, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [List.append_nil] at hDegsEq
      subst hDegsEq
      exact ⟨hTrieInv, hIwSome, hIwNone⟩
    | cons d rest ih =>
      intro pref nTr nTrFin iwTr iwTrFin hs hsFin hDegsEq hSmAll hTrieInv hIwSome hIwNone hCall
      have hdMem : d ∈ T.degs := by rw [hDegsEq]; simp
      simp only [khBuildAttachObjsLoop, hTrieGetFast] at hCall
      let mw := ((khTrieGet midWordsTrie (khEncodeInt d.h)).getD (0, 0)).2
      let rfB : ℕ × List (KhMatching × ℤ) → Option (ℕ × List (KhMatching × ℤ)) :=
        khReifyPair khReifyNat (khReifyHead (khReifyPair (khReifyHead (some : (ℕ × ℕ) → Option (ℕ × ℕ))) khReifyInt))
      cases hIL : khBuildAttachObjsLoop.idxLoop win (khfaH0 c) (khfaQ0 c) (khfaH1 c) (khfaQ1 c)
          smVec d.h mw rfB 0 d.objs nTr 0 0 hs with
      | none => rw [hIL] at hCall; simp at hCall
      | some q4 =>
        rw [hIL] at hCall
        rcases q4 with ⟨nTr', iwF, iwT, hs'⟩
        dsimp only at hCall
        have hSetIw := (hStrictSet (khReifyPair khPingBigNat khPingBigNat) hRfIwPair
          iwTr (khEncodeInt d.h) (some (iwF, iwT))).1
        rw [hSetIw] at hCall
        dsimp only at hCall
        have hIw0F : IwPrefInv d (partDescs pref) 0 false 0 :=
          ⟨fun k _ => Nat.zero_testBit k, fun _ hi => by omega⟩
        have hIw0T : IwPrefInv d (partDescs pref) 0 true 0 :=
          ⟨fun k _ => Nat.zero_testBit k, fun _ hi => by omega⟩
        obtain ⟨hTrieNext, hIwPrefF, hIwPrefT⟩ :=
          hIdxLoopSpec rfB hRfObjBucketId smVec mw d d.objs [] 0 (partDescs pref)
            nTr nTr' 0 0 iwF iwT hs hs' hdMem (by simp) rfl (hSmAll d hdMem) hTrieInv hIw0F hIw0T hIL
        have hBlockEq : ∀ res : Bool,
            ((List.range d.objs.length).map (0 + ·)).flatMap (fun i =>
              let M := (d.objs.getD i ([], 0)).1
              let lCnt := (khSmoothCrossing T.frontier M c res).loops.length
              (List.range (1 <<< lCnt)).map (fun b => (res, i, b))) =
            khauBlockDescs T.frontier c d.objs res := by
          intro res; simp [khauBlockDescs]
        have hPartDescsNext : (fun w : ℤ =>
            partDescs pref w ++
              (if khfaInWin win w = true ∧ d.h + khfaH0 c = w then
                ((List.range d.objs.length).map (0 + ·)).flatMap (fun i =>
                  let M := (d.objs.getD i ([], 0)).1
                  let lCnt := (khSmoothCrossing T.frontier M c false).loops.length
                  (List.range (1 <<< lCnt)).map (fun b => (false, i, b))) else []) ++
              (if khfaInWin win w = true ∧ d.h + khfaH1 c = w then
                ((List.range d.objs.length).map (0 + ·)).flatMap (fun i =>
                  let M := (d.objs.getD i ([], 0)).1
                  let lCnt := (khSmoothCrossing T.frontier M c true).loops.length
                  (List.range (1 <<< lCnt)).map (fun b => (true, i, b))) else [])) =
            partDescs (pref ++ [d]) := by
          funext w
          rw [hBlockEq false, hBlockEq true]
          dsimp [partDescs]
          cases hWinW : khfaInWin win w <;> simp [hWinW, List.flatMap_append, List.append_assoc]
        rw [hPartDescsNext] at hTrieNext hIwPrefF hIwPrefT
        have hFullD : IwFullInv d (partDescs (pref ++ [d])) iwF iwT :=
          hIwFullOfPref d (partDescs (pref ++ [d])) iwF iwT hIwPrefF hIwPrefT
        have hPartExt : ∀ w : ℤ, ∃ ext, partDescs (pref ++ [d]) w = partDescs pref w ++ ext := by
          intro w
          dsimp [partDescs]
          cases hWinW : khfaInWin win w
          · exact ⟨[], by simp [hWinW]⟩
          · simp only [hWinW, ite_true, List.flatMap_append]
            exact ⟨_, rfl⟩
        have hPrefLtD : ∀ d' ∈ pref, d'.h < d.h := by
          intro d' hd'
          have hPwSplit := hPwDegs
          rw [hDegsEq] at hPwSplit
          exact (List.pairwise_append.mp hPwSplit).2.2 d' hd' d (by simp)
        let iwTr' := khTrieSet iwTr (khEncodeInt d.h) (some (iwF, iwT))
        have hIwSome' : ∀ d' ∈ pref ++ [d], ∃ f t : ℕ,
            khTrieGet iwTr' (khEncodeInt d'.h) = some (f, t) ∧
            IwFullInv d' (partDescs (pref ++ [d])) f t := by
          intro d' hd'
          rcases List.mem_append.mp hd' with hdPref | hdSing
          · have hNeH : d'.h ≠ d.h := by have := hPrefLtD d' hdPref; omega
            have hNeEnc : khEncodeInt d'.h ≠ khEncodeInt d.h := fun hEq => hNeH (hEncInj hEq)
            obtain ⟨f0, t0, hGet0, hFull0⟩ := hIwSome d' hdPref
            refine ⟨f0, t0, ?_, hIwFullExt d' _ _ f0 t0 hPartExt hFull0⟩
            dsimp [iwTr']; rw [hTrieGetSet, if_neg hNeEnc]; exact hGet0
          · have hdEq : d' = d := by simpa using hdSing
            subst hdEq
            refine ⟨iwF, iwT, ?_, hFullD⟩
            dsimp [iwTr']; rw [hTrieGetSet, if_pos rfl]
        have hIwNone' : ∀ z : ℤ, (∀ d' ∈ pref ++ [d], d'.h ≠ z) → khTrieGet iwTr' (khEncodeInt z) = none := by
          intro z hz
          have hNeD : z ≠ d.h := fun hEq => hz d (by simp) hEq.symm
          have hNeEnc : khEncodeInt z ≠ khEncodeInt d.h := fun hEq => hNeD (hEncInj hEq)
          dsimp [iwTr']; rw [hTrieGetSet, if_neg hNeEnc]
          exact hIwNone z (fun d' hd' => hz d' (List.mem_append_left _ hd'))
        exact ih (pref ++ [d]) nTr' nTrFin iwTr' iwTrFin hs' hsFin
          (by simpa [List.append_assoc] using hDegsEq) hSmAll hTrieNext hIwSome' hIwNone' hCall

  
  have hPartEqDegDescs : ∀ w : ℤ, partDescs T.degs w = khfaDegDescs T c win w := by
    intro w
    dsimp [partDescs]
    unfold khfaDegDescs khauDegDescs
    have hH0Def : (if c.2.2.2.2 then (0 : ℤ) else -1) = khfaH0 c := rfl
    rw [hH0Def]
    cases hW : khfaInWin win w
    · simp [hW]
    · simp only [hW, ite_true]
      let a := w - khfaH0 c
      have hCond0 : ∀ x : ℤ, (x + khfaH0 c = w) ↔ (x = a) := by intro x; dsimp [a]; omega
      have hCond1 : ∀ x : ℤ, (x + khfaH1 c = w) ↔ (x = a - 1) := by
        intro x; dsimp [a]; rw [hH1EqH0Add1]; omega
      have hCongr : T.degs.flatMap (fun d =>
          (if d.h + khfaH0 c = w then khauBlockDescs T.frontier c d.objs false else []) ++
          (if d.h + khfaH1 c = w then khauBlockDescs T.frontier c d.objs true else [])) =
        T.degs.flatMap (fun d =>
          (if d.h = a then khauBlockDescs T.frontier c d.objs false else []) ++
          (if d.h = a - 1 then khauBlockDescs T.frontier c d.objs true else [])) := by
        apply List.flatMap_congr
        intro d _
        simp only [hCond0 d.h, hCond1 d.h]
      rw [hCongr, hTrueBeforeFalse T.degs hPwDegs a]
      rfl

  
  unfold khBuildAttachHeader5 at hBuild
  cases hInc : khIsStrictIncInt (T.degs.map KhTangleDeg.h)
  · rw [hInc] at hBuild; simp at hBuild
  · rw [hInc] at hBuild
    dsimp only at hBuild
    let allArcs := sortNatList (T.frontier ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
    have hAllArcsFast : sortNatListFast (T.frontier ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1]) = allArcs :=
      (hSortFast _).1
    have hDedupFast : khDedupSortedNatFast allArcs = khDedupSortedNat allArcs :=
      (hSortFast allArcs).2.2
    rw [hAllArcsFast, hDedupFast, hRfNatList _] at hBuild
    dsimp only at hBuild
    set bNewVal := (khDedupSortedNat allArcs).filter (fun a =>
      Nat.beq ((allArcs.filter (Nat.beq a)).length) 1)
    cases hIntern : khInternAttachLoop T.degs 0 (khVec256Const []) .empty .empty with
    | none => rw [hIntern] at hBuild; simp at hBuild
    | some pIntern =>
      rw [hIntern] at hBuild
      rcases pIntern with ⟨nMs, mVec, midWordsTrie⟩
      dsimp only at hBuild
      let emptySm : KhSmoothData := { bNew := [], mNew := [], loops := [], glues := [], openPairs := [] }
      cases hSm : khBuildSmVecLoop T.frontier c mVec nMs 0 (khVec256Const (emptySm, emptySm)) with
      | none => rw [hSm] at hBuild; simp at hBuild
      | some smVec =>
        rw [hSm] at hBuild
        dsimp only at hBuild
        simp only [hTrieGetFast, hRfObjList, Option.getD_some, hRfSortedObjs] at hBuild
        have hBuildNorm :
            (match khBuildAttachObjsLoop win (khfaH0 c) (khfaQ0 c) (khfaH1 c) (khfaQ1 c)
                     smVec midWordsTrie T.degs .empty .empty [] with
             | none => none
             | some (newObjsTrie, idxWordsTrie, sortedHs) =>
                 some {
                   bPrev := T.frontier, bNew := bNewVal, h0 := khfaH0 c, h1 := khfaH1 c,
                   nMs := nMs, mVec := mVec, smVec := smVec,
                   midWordsTrie := midWordsTrie, idxWordsTrie := idxWordsTrie,
                   sortedObjs := sortedHs.map (fun nh =>
                     (nh, match khTrieGet newObjsTrie (khEncodeInt nh) with
                          | some (_, rev) => rev.reverse
                          | none => []))
                 }) = some hdr := by
          unfold khfaH0 khfaQ0 khfaH1 khfaQ1
          cases hPos : c.2.2.2.2 <;> ((try rw [hPos] at hBuild); (try rw [hPos]); exact hBuild)
        cases hObjs : khBuildAttachObjsLoop win (khfaH0 c) (khfaQ0 c) (khfaH1 c) (khfaQ1 c)
            smVec midWordsTrie T.degs .empty .empty [] with
        | none => rw [hObjs] at hBuildNorm; simp at hBuildNorm
        | some pObjs =>
          rw [hObjs] at hBuildNorm
          rcases pObjs with ⟨newObjsTrie, idxWordsTrie, sortedHs⟩
          dsimp only at hBuildNorm
          obtain rfl := (Option.some.inj hBuildNorm).symm

          
          have hInitIntern : InternInv ([] : List KhMatching) 0 (khVec256Const []) .empty :=
            ⟨rfl, by omega, fun _ hi => by omega, fun _ _ hp => by simp [khTrieGet] at hp, fun _ hi => by omega⟩
          obtain ⟨hNMsLen, hNMs256, hMVecGet, hMwSome, hMwNone⟩ :=
            hInternLoopSpec T.degs [] 0 (khVec256Const []) .empty .empty nMs mVec midWordsTrie
              (by simpa using hPwDegs)
              ⟨hInitIntern, (by intro _ hd; cases hd), fun _ _ => rfl⟩
              hIntern
          simp only [List.nil_append, ← hAllMsEq] at hNMsLen hMVecGet hMwSome hMwNone

          have hSmSpec := hSmVecLoopSpec mVec nMs nMs 0 (khVec256Const (emptySm, emptySm)) smVec
            (by omega) hNMs256 (fun _ hi => by omega) hSm

          
          have hSmAll : ∀ d ∈ T.degs, ∀ i < d.objs.length,
              let mw := ((khTrieGet midWordsTrie (khEncodeInt d.h)).getD (0, 0)).2
              let M := (d.objs.getD i ([], 0)).1
              khVec256Get smVec (khLaneU16 mw i) =
                (khSmoothCrossing T.frontier M c false, khSmoothCrossing T.frontier M c true) ∧
              (khSmoothCrossing T.frontier M c false).loops.length ≤ 2 ∧
              (khSmoothCrossing T.frontier M c true).loops.length ≤ 2 := by
            intro d hd i hi
            dsimp only
            obtain ⟨mw, hGetMw, _, hLanesD⟩ := hMwSome d hd
            rw [hGetMw]
            dsimp only [Option.getD_some]
            obtain ⟨hMidLt, hMidMs⟩ := hLanesD i hi
            have hMVecMid : khVec256Get mVec (khLaneU16 mw i) = (d.objs.getD i ([], 0)).1 := by
              rw [hMVecGet _ hMidLt, hMidMs]
            have hSmMid := hSmSpec (khLaneU16 mw i) hMidLt
            dsimp only at hSmMid
            rw [hMVecMid] at hSmMid
            obtain ⟨hEqSm, hL0, hL1⟩ := hSmMid
            rw [hEqSm] at hL0 hL1
            exact ⟨hEqSm, hL0, hL1⟩

          have hPartNil : ∀ w : ℤ, partDescs [] w = [] := by
            intro w
            change (if khfaInWin win w = true then [] else []) = []
            cases khfaInWin win w <;> rfl
          have hInitTrieInv : TrieDescsInv (partDescs []) .empty [] :=
            ⟨List.Pairwise.nil,
             fun w => by rw [hPartNil w]; simp,
             fun w => by rw [hPartNil w]; exact ⟨Nat.zero_le 4096, rfl⟩⟩

          obtain ⟨hTrieFin, hIwFinSome, hIwFinNone⟩ :=
            hObjsLoopSpec smVec midWordsTrie T.degs [] .empty newObjsTrie .empty idxWordsTrie [] sortedHs
              rfl hSmAll hInitTrieInv (fun _ hd => nomatch hd) (fun _ _ => rfl) hObjs

          
          unfold khfaValidHeader5
          refine ⟨rfl, rfl, rfl, rfl, hNMsLen, hNMs256, ?_, ?_, ?_, ?_, ?_, ?_⟩
          
          · intro mid hMid
            have hM := hMVecGet mid hMid
            have hS := hSmSpec mid hMid
            dsimp only at hS
            rw [hM] at hS
            exact ⟨hM, hS.1, hS.2.1, hS.2.2⟩
          
          · intro h
            by_cases hEx : ∃ d ∈ T.degs, d.h = h
            · obtain ⟨d, hdMem, rfl⟩ := hEx
              obtain ⟨mw, hGetMw, hLen4096, hLanes⟩ := hMwSome d hdMem
              rw [hGetMw, hGetObjsMem d hdMem]
              dsimp only [Option.getD_some]
              refine ⟨rfl, hLen4096, ?_⟩
              intro idx hIdx
              obtain ⟨hLt, hMsEq⟩ := hLanes idx hIdx
              exact ⟨hLt, by rw [hMVecGet _ hLt, hMsEq]⟩
            · push_neg at hEx
              rw [hMwNone h hEx, hGetObjsNone h hEx]
              dsimp only [Option.getD_none]
              exact ⟨rfl, by omega, fun _ hi => by simp at hi⟩
          
          · intro h res
            let nh := h + (if res then khfaH1 c else khfaH0 c)
            have hLenBound : (khfaDegDescs T c win nh).length ≤ 4096 := by
              rw [← hPartEqDegDescs nh]
              exact (hTrieFin.2.2 nh).1
            
            have hMemDescIff : ∀ idx b : ℕ,
                (res, idx, b) ∈ khfaDegDescs T c win nh ↔
                  (khfaInWin win nh = true ∧ idx < (khGetObjs T h).length ∧
                   b < 1 <<< (khSmoothCrossing T.frontier ((khGetObjs T h).getD idx ([], 0)).1 c res).loops.length) := by
              intro idx b
              unfold khfaDegDescs khauDegDescs
              have hH0Def : (if c.2.2.2.2 then (0 : ℤ) else -1) = khfaH0 c := rfl
              rw [hH0Def]
              cases hWin : khfaInWin win nh
              · simp
              · simp only [ite_true, true_and, List.mem_append]
                cases res
                · have hSubF : nh - khfaH0 c = h := by dsimp [nh]; omega
                  rw [hSubF]
                  obtain ⟨_, hPT⟩ := hBlockNodup (khGetObjs T (h - 1)) true
                  have hNoT : (false, idx, b) ∉ khauBlockDescs T.frontier c (khGetObjs T (h - 1)) true := by
                    intro hm; have := hPT _ hm; cases this
                  constructor
                  · rintro (hInT | hInF)
                    · exact False.elim (hNoT hInT)
                    · simp only [khauBlockDescs, List.mem_flatMap, List.mem_range, List.mem_map] at hInF
                      rcases hInF with ⟨i, hi, bt, hbt, hEq⟩
                      injection hEq with _ hEq1; injection hEq1 with hI hB
                      subst hI hB; exact ⟨hi, hbt⟩
                  · rintro ⟨hi, hbt⟩
                    right
                    simp only [khauBlockDescs, List.mem_flatMap, List.mem_range, List.mem_map]
                    exact ⟨idx, hi, b, hbt, rfl⟩
                · have hSubT : (nh - khfaH0 c) - 1 = h := by dsimp [nh]; rw [hH1EqH0Add1]; omega
                  rw [hSubT]
                  obtain ⟨_, hPF⟩ := hBlockNodup (khGetObjs T (nh - khfaH0 c)) false
                  have hNoF : (true, idx, b) ∉ khauBlockDescs T.frontier c (khGetObjs T (nh - khfaH0 c)) false := by
                    intro hm; have := hPF _ hm; cases this
                  constructor
                  · rintro (hInT | hInF)
                    · simp only [khauBlockDescs, List.mem_flatMap, List.mem_range, List.mem_map] at hInT
                      rcases hInT with ⟨i, hi, bt, hbt, hEq⟩
                      injection hEq with _ hEq1; injection hEq1 with hI hB
                      subst hI hB; exact ⟨hi, hbt⟩
                    · exact False.elim (hNoF hInF)
                  · rintro ⟨hi, hbt⟩
                    left
                    simp only [khauBlockDescs, List.mem_flatMap, List.mem_range, List.mem_map]
                    exact ⟨idx, hi, b, hbt, rfl⟩
            have hGe4None : ∀ (idx b : ℕ), 4 ≤ b → khfaFindIdx T c win h idx res b = none := by
              intro idx b hb4
              apply hFindIdxNone h idx res b
              rw [hMemDescIff idx b]
              rintro ⟨_, hIdxLt, hbLt⟩
              by_cases hEx : ∃ d ∈ T.degs, d.h = h
              · obtain ⟨d, hdMem, rfl⟩ := hEx
                rw [hGetObjsMem d hdMem] at hIdxLt hbLt
                obtain ⟨_, hL0, hL1⟩ := hSmAll d hdMem idx hIdxLt
                have hLCntLe2 : (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length ≤ 2 := by
                  cases res <;> assumption
                have hSh4 : 1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length ≤ 4 := by
                  interval_cases (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length <;> decide
                omega
              · push_neg at hEx
                rw [hGetObjsNone h hEx] at hIdxLt
                simp at hIdxLt
            by_cases hEx : ∃ d ∈ T.degs, d.h = h
            · obtain ⟨d, hdMem, rfl⟩ := hEx
              obtain ⟨iwF, iwT, hGetIw, hFullIw⟩ := hIwFinSome d hdMem
              rw [hGetIw]
              dsimp only [Option.getD_some]
              refine ⟨hLenBound, ?_, hGe4None⟩
              intro idx b hb4
              have hSlotSpec := hFullIw res idx b hb4
              dsimp only [nh] at hSlotSpec ⊢
              rw [hPartEqDegDescs (d.h + if res then khfaH1 c else khfaH0 c)] at hSlotSpec
              by_cases hCond : khfaInWin win (d.h + if res then khfaH1 c else khfaH0 c) = true ∧
                  idx < d.objs.length ∧
                  b < 1 <<< (khSmoothCrossing T.frontier (d.objs.getD idx ([], 0)).1 c res).loops.length
              · rw [if_pos hCond] at hSlotSpec
                obtain ⟨nidx, hnLt, hnGet, hnSlot⟩ := hSlotSpec
                rw [hFindIdxSome d.h idx res b nidx hnLt hnGet, hnSlot]
              · rw [if_neg hCond] at hSlotSpec
                have hNotMem : (res, idx, b) ∉ khfaDegDescs T c win (d.h + if res then khfaH1 c else khfaH0 c) := by
                  rw [hMemDescIff idx b, hGetObjsMem d hdMem]
                  exact hCond
                rw [hFindIdxNone d.h idx res b hNotMem, hSlotSpec]
            · push_neg at hEx
              rw [hIwFinNone h hEx]
              dsimp only [Option.getD_none]
              refine ⟨hLenBound, ?_, hGe4None⟩
              intro idx b hb4
              have hZeroSlot : khfaIwSlot (if res then 0 else 0) idx b = 0 := by
                cases res <;> exact hLane16Zero 0 _ (fun k _ => Nat.zero_testBit k)
              have hNotMem : (res, idx, b) ∉ khfaDegDescs T c win nh := by
                rw [hMemDescIff idx b, hGetObjsNone h hEx]
                simp
              rw [hFindIdxNone h idx res b hNotMem, hZeroSlot]
          
          · have hFstEq : ∀ zs : List ℤ, (zs.map (fun nh =>
                (nh, match khTrieGet newObjsTrie (khEncodeInt nh) with
                     | some (_, rev) => rev.reverse
                     | none => []))).map Prod.fst = zs := by
              intro zs
              induction zs with
              | nil => rfl
              | cons a as ih => exact congrArg (a :: ·) ih
            rw [hFstEq sortedHs]
            exact hTrieFin.1
          
          · intro nh
            have hFstEq : ∀ zs : List ℤ, (zs.map (fun w =>
                (w, match khTrieGet newObjsTrie (khEncodeInt w) with
                    | some (_, rev) => rev.reverse
                    | none => []))).map Prod.fst = zs := by
              intro zs
              induction zs with
              | nil => rfl
              | cons a as ih => exact congrArg (a :: ·) ih
            rw [hFstEq sortedHs, hTrieFin.2.1 nh, hPartEqDegDescs nh]
          
          · intro p hp
            rw [List.mem_map] at hp
            rcases hp with ⟨nh, hNhMem, rfl⟩
            dsimp only
            have hNeNil : partDescs T.degs nh ≠ [] := (hTrieFin.2.1 nh).mp hNhMem
            have hTrEq := (hTrieFin.2.2 nh).2
            rw [if_neg hNeNil] at hTrEq
            rw [hTrEq]
            dsimp only
            rw [List.reverse_reverse, hPartEqDegDescs nh]


theorem khfa_rowvec_and_trie_ext_eq : TrieAndFracSpec → KhFastDataSpec →
      khfaRowVecStepSpec ∧
      ∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ))
        (hdr : KhAttachHeader5) (nh : ℤ)
        (rv : KhVec4096 (KhNatTrie ℕ)) (actNs : KhNatTrie Bool),
        khfaRefAttachSpec T c win (khAttachUnreducedStep T c win) →
        khfaValidHeader5 T c win hdr →
        khfaValidRowVec rv actNs (khfaTotalDiffQ T c win nh) →
        let rawD := (khTrieToList actNs).flatMap (fun p =>
          let ns := p.1
          (khTrieToList (khVec4096Get rv ns)).filterMap (fun q =>
            match q with
            | (nt, pk) =>
                let lc := khUnpackLcQ4 pk
                match lc.isEmpty with
                | true => none
                | false => some ((ns, nt), lc)))
        let rfEdge := khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)
        (khReifyList rfEdge rawD).getD rawD =
          khGetDiff (khAttachUnreducedStep T c win) nh :=
by
  intro hTF hData
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩

  
  · have hTF_empty : ∀ {α : Type}, IsCanonicalTrie (.empty : KhNatTrie α) := hTF.1
    have d18 := hData.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hD_v4096Const : ∀ {α : Type} (d : α) (i : ℕ), khVec4096Get (khVec4096Const d) i = d := d18.1
    refine ⟨hTF_empty, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, fun ns _ => ?_⟩
    dsimp only
    rw [hD_v4096Const]
    exact ⟨hTF_empty, rfl, (fun _ _ h => by cases h), fun _ _ => rfl⟩

  
  · have h_ne_empty_of_get : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (v : α),
        khTrieGet t k = some v → ∃ val l r, t = .node val l r := by
      intro α t k v hGet
      cases t with
      | empty => cases hGet
      | node val l r => exact ⟨val, l, r, rfl⟩

    have h_upd_row :
        ∀ (rv : KhVec4096 (KhNatTrie ℕ)) (actNs : KhNatTrie Bool) (F : ℕ → ℕ → ℕ → ℚ)
          (ns nt deltaPk : ℕ) (rTrie' : KhNatTrie ℕ) (actNs' : KhNatTrie Bool),
          khfaValidRowVec rv actNs F →
          ns < 4096 →
          IsCanonicalTrie rTrie' →
          IsCanonicalTrie actNs' →
          khTrieGet actNs' ns = (match rTrie' with | .empty => none | .node _ _ _ => some true) →
          (∀ ns' : ℕ, ns' ≠ ns → khTrieGet actNs' ns' = khTrieGet actNs ns') →
          (∀ nt' pk : ℕ, khTrieGet rTrie' nt' = some pk → IsValidQ4Word pk ∧ pk ≠ khZeroLc64) →
          (∀ nt' m : ℕ, F ns nt' m + (if nt' = nt then (khLaneS16 deltaPk m : ℚ) / 4 else 0) =
            match khTrieGet rTrie' nt' with
            | some pk => (khLaneS16 pk m : ℚ) / 4
            | none => 0) →
          khfaValidRowVec (khVec4096Set khReifyTrie rv ns rTrie') actNs'
            (fun ns' nt' m =>
              F ns' nt' m + if ns' = ns ∧ nt' = nt then (khLaneS16 deltaPk m : ℚ) / 4 else 0) := by
      have d4 := hData.2.2.2.2
      have d18 := d4.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hD_rTrie : ∀ {α : Type} (t : KhNatTrie α), khReifyTrie t = some t := d4.1
      have hD_v4096Set : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
          ∀ (v : KhVec4096 α) (i : ℕ) (x : α),
            khVec4096SetOpt rf v i x = some (khVec4096Set rf v i x) ∧
            (i < 4096 → ∀ j < 4096, khVec4096Get (khVec4096Set rf v i x) j =
              if j = i then x else khVec4096Get v j) := d18.2.1
      clear d18 d4 hTF hData
      intro rv actNs F ns nt deltaPk rTrie' actNs' hRV hNs u1 u2 u3 u4 u5 u6
      refine ⟨u2, ?_, ?_⟩
      · intro ns' hGe
        have hNe : ns' ≠ ns := by omega
        refine ⟨(u4 ns' hNe).trans (hRV.2.1 ns' hGe).1, fun nt' m => ?_⟩
        dsimp only
        rw [if_neg (fun h : ns' = ns ∧ nt' = nt => hNe h.1), add_zero]
        exact (hRV.2.1 ns' hGe).2 nt' m
      · intro ns' hNs'
        dsimp only
        rw [(hD_v4096Set khReifyTrie (fun a => hD_rTrie a) rv ns rTrie').2 hNs ns' hNs']
        by_cases hEqNs : ns' = ns
        · subst hEqNs
          rw [if_pos rfl]
          refine ⟨u1, u3, u5, fun nt' m => ?_⟩
          have hIteEq :
              (if ns' = ns' ∧ nt' = nt then (khLaneS16 deltaPk m : ℚ) / 4 else 0) =
              (if nt' = nt then (khLaneS16 deltaPk m : ℚ) / 4 else 0) := by
            by_cases hNt : nt' = nt
            · subst hNt; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
            · rw [if_neg (fun h => hNt h.2), if_neg hNt]
          rw [hIteEq]
          exact u6 nt' m
        · rw [if_neg hEqNs]
          have hRowOld := hRV.2.2 ns' hNs'
          dsimp only at hRowOld
          refine ⟨hRowOld.1, (u4 ns' hEqNs).trans hRowOld.2.1, hRowOld.2.2.1, fun nt' m => ?_⟩
          rw [if_neg (fun h : ns' = ns ∧ nt' = nt => hEqNs h.1), add_zero]
          exact hRowOld.2.2.2 nt' m

    have h_swar_step :
        ∀ (curPk deltaPk : ℕ),
          IsValidQ4Word curPk →
          IsValidQ4Word deltaPk →
          khCheckLanesIn128 (Nat.sub (Nat.add curPk deltaPk) khZeroLc64) = true →
          IsValidQ4Word (Nat.sub (Nat.add curPk deltaPk) khZeroLc64) ∧
          (∀ m : ℕ, khLaneS16 (Nat.sub (Nat.add curPk deltaPk) khZeroLc64) m =
            khLaneS16 curPk m + khLaneS16 deltaPk m) := by
      have d32 := hData.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hD_zeroWord : khZeroLc64 = khWord64OfS16 (fun _ => 0) := d32.1
      have hD_wordRecon : ∀ pk : ℕ, IsValidQ4Word pk → pk = khWord64OfS16 (khLaneS16 pk) := d32.2.2.1
      have hD_wordS16 : ∀ (f : ℕ → ℤ), (∀ m < 64, -30000 ≤ f m ∧ f m ≤ 30000) →
          khWord64OfS16 f < 2 ^ 1024 ∧
          (∀ m < 64, khLaneS16 (khWord64OfS16 f) m = f m) ∧
          ((khWord64OfS16 f : ℤ) = ∑ m ∈ Finset.range 64, (32768 + f m) * (2 : ℤ) ^ (16 * m)) ∧
          (khCheckLanesIn128 (khWord64OfS16 f) = true ↔ ∀ m < 64, -128 ≤ f m ∧ f m ≤ 127) := d32.2.2.2.2.1
      clear d32 hTF hData
      intro curPk deltaPk hVCur hVDel hChk
      generalize hf : (fun m : ℕ => khLaneS16 curPk m + khLaneS16 deltaPk m) = f_sum
      have hf_eval : ∀ m : ℕ, f_sum m = khLaneS16 curPk m + khLaneS16 deltaPk m := by
        intro m; rw [← hf]
      clear hf
      have hBdsSum : ∀ m < 64, -30000 ≤ f_sum m ∧ f_sum m ≤ 30000 := by
        intro m hm; have h1 := hVCur.2 m hm; have h2 := hVDel.2 m hm; rw [hf_eval m]; clear hVCur hVDel hChk hf_eval; omega
      have hBdsCur : ∀ m < 64, -30000 ≤ khLaneS16 curPk m ∧ khLaneS16 curPk m ≤ 30000 := by
        intro m hm; have h1 := hVCur.2 m hm; clear hVCur hVDel hChk hf_eval; omega
      have hBdsDel : ∀ m < 64, -30000 ≤ khLaneS16 deltaPk m ∧ khLaneS16 deltaPk m ≤ 30000 := by
        intro m hm; have h1 := hVDel.2 m hm; clear hVCur hVDel hChk hf_eval; omega
      have hBdsZero : ∀ m < 64, (-30000 : ℤ) ≤ (fun _ : ℕ => (0 : ℤ)) m ∧ (fun _ : ℕ => (0 : ℤ)) m ≤ 30000 := by
        clear hVCur hVDel hChk hf_eval; intro _ _; dsimp only; omega
      have hZSum := (hD_wordS16 f_sum hBdsSum).2.2.1
      have hZZero : (khZeroLc64 : ℤ) = ∑ m ∈ Finset.range 64, (32768 + (0 : ℤ)) * (2 : ℤ) ^ (16 * m) := by
        conv_lhs => rw [hD_zeroWord]
        exact (hD_wordS16 (fun _ => 0) hBdsZero).2.2.1
      have hZCur : (curPk : ℤ) = ∑ m ∈ Finset.range 64, (32768 + khLaneS16 curPk m) * (2 : ℤ) ^ (16 * m) := by
        conv_lhs => rw [hD_wordRecon curPk hVCur]
        exact (hD_wordS16 (khLaneS16 curPk) hBdsCur).2.2.1
      have hZDel : (deltaPk : ℤ) = ∑ m ∈ Finset.range 64, (32768 + khLaneS16 deltaPk m) * (2 : ℤ) ^ (16 * m) := by
        conv_lhs => rw [hD_wordRecon deltaPk hVDel]
        exact (hD_wordS16 (khLaneS16 deltaPk) hBdsDel).2.2.1
      have hIntEq : ((khWord64OfS16 f_sum + khZeroLc64 : ℕ) : ℤ) = ((curPk + deltaPk : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, hZSum, hZZero, hZCur, hZDel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [hf_eval m]
        ring
      have hNatEq : khWord64OfS16 f_sum + khZeroLc64 = curPk + deltaPk :=
        Int.ofNat_inj.mp hIntEq
      have hSumEqWord : Nat.sub (Nat.add curPk deltaPk) khZeroLc64 = khWord64OfS16 f_sum := by
        change (curPk + deltaPk) - khZeroLc64 = khWord64OfS16 f_sum
        rw [← hNatEq, Nat.add_sub_cancel]
      rw [hSumEqWord] at hChk ⊢
      have hW := hD_wordS16 f_sum hBdsSum
      have hLanes128 := hW.2.2.2.mp hChk
      refine ⟨⟨hW.1, fun m hm => by rw [hW.2.1 m hm]; exact hLanes128 m hm⟩, fun m => ?_⟩
      by_cases hm : m < 64
      · rw [hW.2.1 m hm, hf_eval m]
      · unfold khLaneS16
        rw [if_neg hm, if_neg hm, if_neg hm, add_zero]

    have h_caseB :
        ∀ (rv : KhVec4096 (KhNatTrie ℕ)) (actNs : KhNatTrie Bool) (F : ℕ → ℕ → ℕ → ℚ)
          (ns nt deltaPk : ℕ) (rv' : KhVec4096 (KhNatTrie ℕ)) (actNs' : KhNatTrie Bool),
          khfaValidRowVec rv actNs F →
          ns < 4096 →
          IsValidQ4Word deltaPk →
          deltaPk ≠ khZeroLc64 →
          khTrieGet (khVec4096Get rv ns) nt = none →
          (match khStrictSetForceOpt khPingBigNat (khVec4096Get rv ns) nt (some deltaPk),
                 (match khTrieIsNil (khVec4096Get rv ns) with
                  | true => khStrictSetForceOpt khReifyBool actNs ns (some true)
                  | false => some actNs) with
           | some rTrie', some activeNs' =>
               match khVec4096SetOpt khReifyTrie rv ns rTrie' with
               | some rv' => some (rv', activeNs')
               | none => none
           | _, _ => none) = some (rv', actNs') →
          khfaValidRowVec rv' actNs'
            (fun ns' nt' m => F ns' nt' m + if ns' = ns ∧ nt' = nt then (khLaneS16 deltaPk m : ℚ) / 4 else 0) := by
      have hTF_set_can : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α),
          IsCanonicalTrie t → IsCanonicalTrie (khTrieSet t k val) := hTF.2.1
      have hTF_get_set : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
          khTrieGet (khTrieSet t k val) k' = if k' = k then val else khTrieGet t k' := hTF.2.2.2.2.1
      have d4 := hData.2.2.2.2
      have d18 := d4.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have d23 := d18.2.2.2.2.2
      have hD_rBool : ∀ b : Bool, khReifyBool b = some b := hData.1
      have hD_rNat : ∀ n : ℕ, khReifyNat n = some n ∧ khPingBigNat n = some n := hData.2.1
      have hD_rTrie : ∀ {α : Type} (t : KhNatTrie α), khReifyTrie t = some t := d4.1
      have hD_v4096Set : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
          ∀ (v : KhVec4096 α) (i : ℕ) (x : α),
            khVec4096SetOpt rf v i x = some (khVec4096Set rf v i x) ∧
            (i < 4096 → ∀ j < 4096, khVec4096Get (khVec4096Set rf v i x) j =
              if j = i then x else khVec4096Get v j) := d18.2.1
      have hD_strictSet : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
          ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α),
            khStrictSetForceOpt rf t k val = some (khTrieSet t k val) ∧
            khStrictSet rf t k val = khTrieSet t k val := d23.1
      clear d23 d18 d4 hTF hData
      intro rv actNs F ns nt deltaPk rv' actNs' hRV hNs hValidDelta hDeltaNe hGetCur hAdd
      have hRow := hRV.2.2 ns hNs; dsimp only at hRow
      rcases hRow with ⟨hCanR, hActR, hWordsR, hEvalR⟩
      rw [(hD_strictSet khPingBigNat (fun n => (hD_rNat n).2) (khVec4096Get rv ns) nt (some deltaPk)).1] at hAdd
      let rTrie' := khTrieSet (khVec4096Get rv ns) nt (some deltaPk)
      have hCanR' : IsCanonicalTrie rTrie' := hTF_set_can (khVec4096Get rv ns) nt (some deltaPk) hCanR
      have hGetR'_nt : khTrieGet rTrie' nt = some deltaPk := by dsimp only [rTrie']; rw [hTF_get_set, if_pos rfl]
      obtain ⟨vR', lR', rR', hr'Eq⟩ := h_ne_empty_of_get rTrie' nt deltaPk hGetR'_nt
      have hWordsR' : ∀ nt' pk : ℕ, khTrieGet rTrie' nt' = some pk → IsValidQ4Word pk ∧ pk ≠ khZeroLc64 := by
        intro nt' pk hG; dsimp only [rTrie'] at hG; rw [hTF_get_set] at hG
        by_cases hEqNt : nt' = nt
        · rw [if_pos hEqNt] at hG; injection hG with hPk; subst hPk; exact ⟨hValidDelta, hDeltaNe⟩
        · rw [if_neg hEqNt] at hG; exact hWordsR nt' pk hG
      have hEvalR' : ∀ nt' m : ℕ,
          F ns nt' m + (if nt' = nt then (khLaneS16 deltaPk m : ℚ) / 4 else 0) =
          match khTrieGet rTrie' nt' with | some pk => (khLaneS16 pk m : ℚ) / 4 | none => 0 := by
        intro nt' m; dsimp only [rTrie']; rw [hTF_get_set]
        by_cases hEqNt : nt' = nt
        · subst hEqNt; rw [if_pos rfl, if_pos rfl, hEvalR nt' m, hGetCur, zero_add]
        · rw [if_neg hEqNt, if_neg hEqNt, add_zero, hEvalR nt' m]; rfl
      cases hr : khVec4096Get rv ns with
      | empty =>
          have hNil : khTrieIsNil (khVec4096Get rv ns) = true := by rw [hr]; rfl
          rw [hNil, (hD_strictSet khReifyBool hD_rBool actNs ns (some true)).1] at hAdd
          dsimp only at hAdd
          rw [(hD_v4096Set khReifyTrie (fun a => hD_rTrie a) rv ns rTrie').1] at hAdd
          obtain ⟨hRv', hAct'⟩ := Prod.mk.inj (Option.some.inj hAdd)
          rw [← hRv', ← hAct']
          refine h_upd_row rv actNs F ns nt deltaPk rTrie' (khTrieSet actNs ns (some true))
            hRV hNs hCanR' (hTF_set_can actNs ns (some true) hRV.1) ?_ ?_ hWordsR' hEvalR'
          · rw [hTF_get_set, if_pos rfl, hr'Eq]
          · intro ns' hNe; rw [hTF_get_set, if_neg hNe]
      | node v l r =>
          have hNil : khTrieIsNil (khVec4096Get rv ns) = false := by rw [hr]; rfl
          rw [hNil] at hAdd
          dsimp only at hAdd
          rw [(hD_v4096Set khReifyTrie (fun a => hD_rTrie a) rv ns rTrie').1] at hAdd
          obtain ⟨hRv', hAct'⟩ := Prod.mk.inj (Option.some.inj hAdd)
          rw [← hRv', ← hAct']
          refine h_upd_row rv actNs F ns nt deltaPk rTrie' actNs
            hRV hNs hCanR' hRV.1 ?_ (fun _ _ => rfl) hWordsR' hEvalR'
          rw [hActR, hr, hr'Eq]

    have h_caseC2 :
        ∀ (rv : KhVec4096 (KhNatTrie ℕ)) (actNs : KhNatTrie Bool) (F : ℕ → ℕ → ℕ → ℚ)
          (ns nt deltaPk curPk sumPk : ℕ) (rv' : KhVec4096 (KhNatTrie ℕ)) (actNs' : KhNatTrie Bool),
          khfaValidRowVec rv actNs F →
          ns < 4096 →
          khTrieGet (khVec4096Get rv ns) nt = some curPk →
          IsValidQ4Word sumPk →
          sumPk ≠ khZeroLc64 →
          (∀ m : ℕ, khLaneS16 sumPk m = khLaneS16 curPk m + khLaneS16 deltaPk m) →
          (match khStrictSetForceOpt khPingBigNat (khVec4096Get rv ns) nt (some sumPk) with
           | none => none
           | some rTrie' =>
               match khVec4096SetOpt khReifyTrie rv ns rTrie' with
               | some rv' => some (rv', actNs)
               | none => none) = some (rv', actNs') →
          khfaValidRowVec rv' actNs'
            (fun ns' nt' m => F ns' nt' m + if ns' = ns ∧ nt' = nt then (khLaneS16 deltaPk m : ℚ) / 4 else 0) := by
      have hTF_set_can : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α),
          IsCanonicalTrie t → IsCanonicalTrie (khTrieSet t k val) := hTF.2.1
      have hTF_get_set : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
          khTrieGet (khTrieSet t k val) k' = if k' = k then val else khTrieGet t k' := hTF.2.2.2.2.1
      have d4 := hData.2.2.2.2
      have d18 := d4.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have d23 := d18.2.2.2.2.2
      have hD_rNat : ∀ n : ℕ, khReifyNat n = some n ∧ khPingBigNat n = some n := hData.2.1
      have hD_rTrie : ∀ {α : Type} (t : KhNatTrie α), khReifyTrie t = some t := d4.1
      have hD_v4096Set : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
          ∀ (v : KhVec4096 α) (i : ℕ) (x : α),
            khVec4096SetOpt rf v i x = some (khVec4096Set rf v i x) ∧
            (i < 4096 → ∀ j < 4096, khVec4096Get (khVec4096Set rf v i x) j =
              if j = i then x else khVec4096Get v j) := d18.2.1
      have hD_strictSet : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
          ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α),
            khStrictSetForceOpt rf t k val = some (khTrieSet t k val) ∧
            khStrictSet rf t k val = khTrieSet t k val := d23.1
      clear d23 d18 d4 hTF hData
      intro rv actNs F ns nt deltaPk curPk sumPk rv' actNs' hRV hNs hGetCur hValidSum hSumNe hLaneAdd hAdd
      have hRow := hRV.2.2 ns hNs; dsimp only at hRow
      rcases hRow with ⟨hCanR, hActR, hWordsR, hEvalR⟩
      have hActSome : khTrieGet actNs ns = some true := by
        obtain ⟨v0, l0, r0, hr0⟩ := h_ne_empty_of_get (khVec4096Get rv ns) nt curPk hGetCur
        rw [hActR, hr0]
      rw [(hD_strictSet khPingBigNat (fun n => (hD_rNat n).2) (khVec4096Get rv ns) nt (some sumPk)).1] at hAdd
      dsimp only at hAdd
      let rTrie' := khTrieSet (khVec4096Get rv ns) nt (some sumPk)
      rw [(hD_v4096Set khReifyTrie (fun a => hD_rTrie a) rv ns rTrie').1] at hAdd
      obtain ⟨hRv', hAct'⟩ := Prod.mk.inj (Option.some.inj hAdd)
      rw [← hRv', ← hAct']
      have hCanR' : IsCanonicalTrie rTrie' := hTF_set_can (khVec4096Get rv ns) nt (some sumPk) hCanR
      have hGetR'_nt : khTrieGet rTrie' nt = some sumPk := by dsimp only [rTrie']; rw [hTF_get_set, if_pos rfl]
      refine h_upd_row rv actNs F ns nt deltaPk rTrie' actNs
        hRV hNs hCanR' hRV.1 ?_ (fun _ _ => rfl) ?_ ?_
      · obtain ⟨vR', lR', rR', hr'Eq⟩ := h_ne_empty_of_get rTrie' nt sumPk hGetR'_nt
        rw [hActSome, hr'Eq]
      · intro nt' pk hG; dsimp only [rTrie'] at hG; rw [hTF_get_set] at hG
        by_cases hEqNt : nt' = nt
        · rw [if_pos hEqNt] at hG; injection hG with hPk; subst hPk; exact ⟨hValidSum, hSumNe⟩
        · rw [if_neg hEqNt] at hG; exact hWordsR nt' pk hG
      · intro nt' m; dsimp only [rTrie']; rw [hTF_get_set]
        by_cases hEqNt : nt' = nt
        · subst hEqNt
          rw [if_pos rfl, if_pos rfl, hEvalR nt' m, hGetCur]
          dsimp only
          rw [hLaneAdd m]
          push_cast; ring
        · rw [if_neg hEqNt, if_neg hEqNt, add_zero, hEvalR nt' m]; rfl

    have h_caseC1 :
        ∀ (rv : KhVec4096 (KhNatTrie ℕ)) (actNs : KhNatTrie Bool) (F : ℕ → ℕ → ℕ → ℚ)
          (ns nt deltaPk curPk sumPk : ℕ) (rv' : KhVec4096 (KhNatTrie ℕ)) (actNs' : KhNatTrie Bool),
          khfaValidRowVec rv actNs F →
          ns < 4096 →
          khTrieGet (khVec4096Get rv ns) nt = some curPk →
          sumPk = khZeroLc64 →
          (∀ m : ℕ, khLaneS16 sumPk m = khLaneS16 curPk m + khLaneS16 deltaPk m) →
          (match khStrictSetForceOpt khPingBigNat (khVec4096Get rv ns) nt none with
           | none => none
           | some rTrie' =>
               let actOpt : Option (KhNatTrie Bool) :=
                 match khTrieIsNil rTrie' with
                 | true => khStrictSetForceOpt khReifyBool actNs ns none
                 | false => some actNs
               match khVec4096SetOpt khReifyTrie rv ns rTrie', actOpt with
               | some rv', some activeNs' => some (rv', activeNs')
               | _, _ => none) = some (rv', actNs') →
          khfaValidRowVec rv' actNs'
            (fun ns' nt' m => F ns' nt' m + if ns' = ns ∧ nt' = nt then (khLaneS16 deltaPk m : ℚ) / 4 else 0) := by
      have hTF_set_can : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α),
          IsCanonicalTrie t → IsCanonicalTrie (khTrieSet t k val) := hTF.2.1
      have hTF_get_set : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
          khTrieGet (khTrieSet t k val) k' = if k' = k then val else khTrieGet t k' := hTF.2.2.2.2.1
      have d4 := hData.2.2.2.2
      have d18 := d4.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have d23 := d18.2.2.2.2.2
      have d32 := d23.2.2.2.2.2.2.2.2.2
      have hD_rBool : ∀ b : Bool, khReifyBool b = some b := hData.1
      have hD_rNat : ∀ n : ℕ, khReifyNat n = some n ∧ khPingBigNat n = some n := hData.2.1
      have hD_rTrie : ∀ {α : Type} (t : KhNatTrie α), khReifyTrie t = some t := d4.1
      have hD_v4096Set : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
          ∀ (v : KhVec4096 α) (i : ℕ) (x : α),
            khVec4096SetOpt rf v i x = some (khVec4096Set rf v i x) ∧
            (i < 4096 → ∀ j < 4096, khVec4096Get (khVec4096Set rf v i x) j =
              if j = i then x else khVec4096Get v j) := d18.2.1
      have hD_strictSet : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
          ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α),
            khStrictSetForceOpt rf t k val = some (khTrieSet t k val) ∧
            khStrictSet rf t k val = khTrieSet t k val := d23.1
      have hD_zeroLane : ∀ m : ℕ, khLaneS16 khZeroLc64 m = 0 := d32.2.1
      clear d32 d23 d18 d4 hTF hData
      intro rv actNs F ns nt deltaPk curPk sumPk rv' actNs' hRV hNs hGetCur hSumZero hLaneAdd hAdd
      have hRow := hRV.2.2 ns hNs; dsimp only at hRow
      rcases hRow with ⟨hCanR, hActR, hWordsR, hEvalR⟩
      have hActSome : khTrieGet actNs ns = some true := by
        obtain ⟨v0, l0, r0, hr0⟩ := h_ne_empty_of_get (khVec4096Get rv ns) nt curPk hGetCur
        rw [hActR, hr0]
      rw [(hD_strictSet khPingBigNat (fun n => (hD_rNat n).2) (khVec4096Get rv ns) nt none).1] at hAdd
      dsimp only at hAdd
      let rTrie' := khTrieSet (khVec4096Get rv ns) nt none
      rw [(hD_v4096Set khReifyTrie (fun a => hD_rTrie a) rv ns rTrie').1] at hAdd
      have hCanR' : IsCanonicalTrie rTrie' := hTF_set_can (khVec4096Get rv ns) nt none hCanR
      have hWordsR' : ∀ nt' pk : ℕ, khTrieGet rTrie' nt' = some pk → IsValidQ4Word pk ∧ pk ≠ khZeroLc64 := by
        intro nt' pk hG; dsimp only [rTrie'] at hG; rw [hTF_get_set] at hG
        by_cases hEqNt : nt' = nt
        · rw [if_pos hEqNt] at hG; cases hG
        · rw [if_neg hEqNt] at hG; exact hWordsR nt' pk hG
      have hEvalR' : ∀ nt' m : ℕ,
          F ns nt' m + (if nt' = nt then (khLaneS16 deltaPk m : ℚ) / 4 else 0) =
          match khTrieGet rTrie' nt' with | some pk => (khLaneS16 pk m : ℚ) / 4 | none => 0 := by
        intro nt' m; dsimp only [rTrie']; rw [hTF_get_set]
        by_cases hEqNt : nt' = nt
        · subst hEqNt
          have hRatAdd : F ns nt' m + (khLaneS16 deltaPk m : ℚ) / 4 = (khLaneS16 sumPk m : ℚ) / 4 := by
            rw [hEvalR nt' m, hGetCur, hLaneAdd m]; push_cast; ring
          rw [if_pos rfl, if_pos rfl, hRatAdd, hSumZero, hD_zeroLane m, Int.cast_zero, zero_div]
        · rw [if_neg hEqNt, if_neg hEqNt, add_zero, hEvalR nt' m]; rfl
      cases hr' : rTrie' with
      | empty =>
          have hNil' : khTrieIsNil rTrie' = true := by rw [hr']; rfl
          rw [hNil'] at hAdd; dsimp only at hAdd
          rw [(hD_strictSet khReifyBool hD_rBool actNs ns none).1] at hAdd
          obtain ⟨hRv', hAct'⟩ := Prod.mk.inj (Option.some.inj hAdd)
          rw [← hRv', ← hAct']
          refine h_upd_row rv actNs F ns nt deltaPk rTrie' (khTrieSet actNs ns none)
            hRV hNs hCanR' (hTF_set_can actNs ns none hRV.1) ?_ ?_ hWordsR' hEvalR'
          · rw [hTF_get_set, if_pos rfl, hr']
          · intro ns' hNe; rw [hTF_get_set, if_neg hNe]
      | node v l r =>
          have hNil' : khTrieIsNil rTrie' = false := by rw [hr']; rfl
          rw [hNil'] at hAdd
          obtain ⟨hRv', hAct'⟩ := Prod.mk.inj (Option.some.inj hAdd)
          rw [← hRv', ← hAct']
          refine h_upd_row rv actNs F ns nt deltaPk rTrie' actNs
            hRV hNs hCanR' hRV.1 ?_ (fun _ _ => rfl) hWordsR' hEvalR'
          rw [hActSome, hr']

    have hD_getFast : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ), khTrieGetFast t k = khTrieGet t k :=
      hData.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hD_zeroLane : ∀ m : ℕ, khLaneS16 khZeroLc64 m = 0 :=
      hData.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    clear hTF hData
    intro rv actNs F ns nt deltaPk rv' actNs' hRV hNs hValidDelta hAdd
    refine Exists.elim (⟨khZeroLc64, rfl⟩ : ∃ z0 : ℕ, khZeroLc64 = z0) (fun z0 hz0 => ?_)
    refine Exists.elim (⟨khCheckLanesIn128, rfl⟩ : ∃ chkFn : ℕ → Bool, khCheckLanesIn128 = chkFn) (fun chkFn hChkFn => ?_)
    delta khAddEdgeRowVec at hAdd
    rw [hz0, hChkFn] at hAdd
    cases hBeqD : Nat.beq deltaPk z0
    · have hDeltaNe : deltaPk ≠ khZeroLc64 := fun hEq =>
        Bool.false_ne_true (hBeqD.symm.trans (Nat.beq_eq.mpr (hEq.trans hz0)))
      rw [hBeqD] at hAdd
      dsimp only at hAdd
      rw [hD_getFast] at hAdd
      cases hGetCur : khTrieGet (khVec4096Get rv ns) nt with
      | none =>
          rw [hGetCur] at hAdd
          dsimp only at hAdd
          exact h_caseB rv actNs F ns nt deltaPk rv' actNs' hRV hNs hValidDelta hDeltaNe hGetCur hAdd
      | some curPk =>
          rw [hGetCur] at hAdd
          dsimp only at hAdd
          have hValidCur : IsValidQ4Word curPk := ((hRV.2.2 ns hNs).2.2.1 nt curPk hGetCur).1
          refine Exists.elim
            (⟨Nat.sub (Nat.add curPk deltaPk) z0, rfl⟩ : ∃ sumPk : ℕ, Nat.sub (Nat.add curPk deltaPk) z0 = sumPk)
            (fun sumPk hSumDef => ?_)
          rw [hSumDef] at hAdd
          have hSumDef0 : Nat.sub (Nat.add curPk deltaPk) khZeroLc64 = sumPk := by
            rw [hz0]; exact hSumDef
          clear hSumDef
          cases hChk : chkFn sumPk
          · rw [hChk] at hAdd; cases hAdd
          · rw [hChk] at hAdd
            dsimp only at hAdd
            have hChkOrig : khCheckLanesIn128 (Nat.sub (Nat.add curPk deltaPk) khZeroLc64) = true := by
              rw [hChkFn, hSumDef0]; exact hChk
            obtain ⟨hValidSum, hLaneAdd⟩ := h_swar_step curPk deltaPk hValidCur hValidDelta hChkOrig
            rw [hSumDef0] at hValidSum hLaneAdd
            clear hSumDef0 hChkOrig
            cases hBeqS : Nat.beq sumPk z0
            · have hSumNe : sumPk ≠ khZeroLc64 := fun hEq =>
                Bool.false_ne_true (hBeqS.symm.trans (Nat.beq_eq.mpr (hEq.trans hz0)))
              rw [hBeqS] at hAdd
              dsimp only at hAdd
              exact h_caseC2 rv actNs F ns nt deltaPk curPk sumPk rv' actNs'
                hRV hNs hGetCur hValidSum hSumNe hLaneAdd hAdd
            · have hSumZero : sumPk = khZeroLc64 := (Nat.beq_eq.mp hBeqS).trans hz0.symm
              rw [hBeqS] at hAdd
              dsimp only at hAdd
              exact h_caseC1 rv actNs F ns nt deltaPk curPk sumPk rv' actNs'
                hRV hNs hGetCur hSumZero hLaneAdd hAdd
    · have hDeltaZero : deltaPk = khZeroLc64 := (Nat.beq_eq.mp hBeqD).trans hz0.symm
      rw [hBeqD] at hAdd
      obtain ⟨hRv', hAct'⟩ := Prod.mk.inj (Option.some.inj hAdd)
      rw [← hRv', ← hAct']
      have hEqF :
          (fun ns' nt' m =>
            F ns' nt' m + if ns' = ns ∧ nt' = nt then (khLaneS16 deltaPk m : ℚ) / 4 else 0) = F := by
        funext ns' nt' m
        rw [hDeltaZero, hD_zeroLane m, Int.cast_zero, zero_div, ite_self, add_zero]
      rw [hEqF]
      exact hRV

  
  · intro T c win hdr hHdr h res hIw0 idx b
    dsimp only at hHdr hIw0
    have hIdxW := hHdr.2.2.2.2.2.2.2.2.1 h res
    rcases hp : (khTrieGet hdr.idxWordsTrie (khEncodeInt h)).getD (0, 0) with ⟨iwF, iwT⟩
    rw [hp] at hIw0 hIdxW
    dsimp only at hIw0 hIdxW
    by_cases hb : b < 4
    · have hSlot := hIdxW.2.1 idx b hb
      rw [hIw0] at hSlot
      have hZeroSlot : khfaIwSlot 0 idx b = 0 := by
        unfold khfaIwSlot
        change (0 >>> _) &&& 65535 = 0
        rw [Nat.zero_shiftRight, Nat.zero_and]
      rw [hZeroSlot] at hSlot
      cases hFind : khfaFindIdx T c win h idx res b with
      | none => rfl
      | some nidx =>
          rw [hFind] at hSlot
          change 0 = nidx + 1 at hSlot
          exact absurd hSlot.symm (Nat.succ_ne_zero nidx)
    · exact hIdxW.2.2 idx b (by omega)

  
  · intro qds P α outM hP
    have hShr2 : ∀ n : ℕ, n >>> 2 = n / 4 := by
      intro n; change n >>> 2 = n / 2 ^ 2; exact Nat.shiftRight_eq_div_pow n 2
    have hAnd3 : ∀ n : ℕ, n &&& 3 = n % 4 := by
      intro n; change n &&& (2 ^ 2 - 1) = n % 2 ^ 2; exact Nat.and_two_pow_sub_one_eq_mod n 2
    induction qds with
    | nil =>
        simp [khfaQuadSlotSumQ]
    | cons q rest ih =>
        rcases q with ⟨b0, b1, m, wt⟩
        have hStepSlot : ∀ s0 s1 : ℕ,
            khfaQuadSlotSumQ ((b0, b1, m, wt) :: rest) s0 s1 outM =
              (if (Nat.beq b0 s0 && Nat.beq b1 s1 && Nat.beq m outM) then (wt : ℚ) else 0) +
                khfaQuadSlotSumQ rest s0 s1 outM := by
          intro s0 s1; unfold khfaQuadSlotSumQ; rw [List.filter_cons]; dsimp only
          by_cases hCond : (Nat.beq b0 s0 && Nat.beq b1 s1 && Nat.beq m outM) = true
          · rw [if_pos hCond, if_pos hCond, List.map_cons, List.sum_cons]
          · rw [if_neg hCond, if_neg hCond, zero_add]
        have hRhsSplit :
            (∑ slot ∈ Finset.range 16,
              if P (slot >>> 2) (slot &&& 3) then
                α * khfaQuadSlotSumQ ((b0, b1, m, wt) :: rest) (slot >>> 2) (slot &&& 3) outM
              else 0) =
            (∑ slot ∈ Finset.range 16,
              if P (slot >>> 2) (slot &&& 3) then
                α * (if (Nat.beq b0 (slot >>> 2) && Nat.beq b1 (slot &&& 3) && Nat.beq m outM)
                     then (wt : ℚ) else 0)
              else 0) +
            (∑ slot ∈ Finset.range 16,
              if P (slot >>> 2) (slot &&& 3) then
                α * khfaQuadSlotSumQ rest (slot >>> 2) (slot &&& 3) outM
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun slot _ => ?_)
          rw [hStepSlot (slot >>> 2) (slot &&& 3)]
          cases P (slot >>> 2) (slot &&& 3) <;> simp [mul_add]
        rw [List.map_cons, List.sum_cons, hRhsSplit, ← ih]
        congr 1; dsimp only
        by_cases hb : b0 < 4 ∧ b1 < 4
        · rcases hb with ⟨hb0, hb1⟩
          let s₀ := 4 * b0 + b1
          have hs0_mem : s₀ ∈ Finset.range 16 := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single s₀]
          · have hs0_div : s₀ >>> 2 = b0 ∧ s₀ &&& 3 = b1 := by dsimp only [s₀]; rw [hShr2, hAnd3]; omega
            rw [hs0_div.1, hs0_div.2, Nat.beq_refl b0, Nat.beq_refl b1]
            cases P b0 b1 <;> cases Nat.beq m outM <;> simp
          · intro slot _ hNe
            have hRecon : 4 * (slot >>> 2) + (slot &&& 3) = slot := by rw [hShr2, hAnd3]; omega
            have hPairNe : ¬(b0 = slot >>> 2 ∧ b1 = slot &&& 3) := by rintro ⟨rfl, rfl⟩; exact hNe hRecon.symm
            have hBeqFalse : (Nat.beq b0 (slot >>> 2) && Nat.beq b1 (slot &&& 3)) = false := by
              cases h1 : Nat.beq b0 (slot >>> 2)
              · rfl
              · cases h2 : Nat.beq b1 (slot &&& 3)
                · rfl
                · exact absurd ⟨Nat.beq_eq.mp h1, Nat.beq_eq.mp h2⟩ hPairNe
            rw [hBeqFalse]; simp
          · intro hNotMem; exact absurd hs0_mem hNotMem
        · have hOut : 4 ≤ b0 ∨ 4 ≤ b1 := by omega
          rw [hP b0 b1 hOut]; simp only [Bool.false_and]; rw [if_neg Bool.false_ne_true]; symm
          refine Finset.sum_eq_zero (fun slot hMem => ?_)
          have hSlotLt : slot < 16 := Finset.mem_range.mp hMem
          have hSlotBds : slot >>> 2 < 4 ∧ slot &&& 3 < 4 := by rw [hShr2, hAnd3]; omega
          have hPairNe : ¬(b0 = slot >>> 2 ∧ b1 = slot &&& 3) := by rintro ⟨rfl, rfl⟩; omega
          have hBeqFalse : (Nat.beq b0 (slot >>> 2) && Nat.beq b1 (slot &&& 3)) = false := by
            cases h1 : Nat.beq b0 (slot >>> 2)
            · rfl
            · cases h2 : Nat.beq b1 (slot &&& 3)
              · rfl
              · exact absurd ⟨Nat.beq_eq.mp h1, Nat.beq_eq.mp h2⟩ hPairNe
          rw [hBeqFalse]; simp

  
  · have tf10 := hTF.2.2.2.2.2.2.2.2.2.2
    have tf23 := tf10.2.2.2.2.2.2.2.2.2.2.2.2.2
    have tf32 := tf23.2.2.2.2.2.2.2.2.2
    have hTF_empty : ∀ {α : Type}, IsCanonicalTrie (.empty : KhNatTrie α) := hTF.1
    have hTF_toList : ∀ {α : Type} (t : KhNatTrie α), IsCanonicalTrie t →
        ((khTrieToList t).map Prod.fst).Nodup ∧
        (∀ k x, (k, x) ∈ khTrieToList t ↔ khTrieGet t k = some x) := tf10.1
    have hTF_fracZero_iff : ∀ a : KhFrac, IsWfFrac a →
        (khFracIsZero a = true ↔ khFracToRat a = 0) := tf23.1
    have hTF_eval_trie : ∀ t : KhNatTrie KhFrac, IsWfFracTrie t →
        ∀ m : ℕ, evalCobLc (khTrieToList t) m = khFracToRat ((khTrieGet t m).getD khFracZero) := tf32.1
    clear tf32 tf23 tf10 hTF
    have d11 := hData.2.2.2.2.2.2.2.2.2.2.2
    have d23 := d11.2.2.2.2.2.2.2.2.2.2.2.2
    have d32 := d23.2.2.2.2.2.2.2.2.2
    have hD_rNat : ∀ n : ℕ, khReifyNat n = some n ∧ khPingBigNat n = some n := hData.2.1
    have hD_rComb : ∀ {α : Type} (ra : α → Option α), (∀ x, ra x = some x) →
        (∀ x, khForceOpt ra x = some x) ∧
        (∀ o, khReifyOpt ra o = some o) ∧
        (∀ xs, khReifyHead ra xs = some xs) ∧
        (∀ xs, khReifyList ra xs = some xs) := d11.1
    have hD_rPair : ∀ {α β : Type} (ra : α → Option α) (rb : β → Option β),
        (∀ x, ra x = some x) → (∀ y, rb y = some y) →
        ∀ p : α × β, khReifyPair ra rb p = some p := d11.2.1
    have hD_trieExt : ∀ {α : Type} (t₁ t₂ : KhNatTrie α),
        IsCanonicalTrie t₁ → IsCanonicalTrie t₂ →
        (∀ k, khTrieGet t₁ k = khTrieGet t₂ k) → t₁ = t₂ := d23.2.2.1
    have hD_trieSub : ∀ {α β : Type} (t : KhNatTrie α) (u : KhNatTrie β),
        IsCanonicalTrie t → IsCanonicalTrie u →
        (∀ k, (khTrieGet t k).isSome = true → (khTrieGet u k).isSome = true) →
        (khTrieToList t).map Prod.fst =
          ((khTrieToList u).map Prod.fst).filter (fun k => (khTrieGet t k).isSome) := d23.2.2.2.1
    have hD_unpack : ∀ pk : ℕ, IsValidQ4Word pk →
        (pk = khZeroLc64 ↔ khUnpackLcQ4 pk = []) ∧
        (pk = khZeroLc64 ↔ ∀ m : ℕ, khLaneS16 pk m = 0) ∧
        (∀ m : ℕ, evalCobLc (khUnpackLcQ4 pk) m = (khLaneS16 pk m : ℚ) / 4) ∧
        (pk ≠ khZeroLc64 → IsCanonicalCobLc (khUnpackLcQ4 pk)) ∧
        (∀ lc : KhCobLinComb, pk ≠ khZeroLc64 → IsCanonicalCobLc lc →
          (∀ m : ℕ, evalCobLc lc m = (khLaneS16 pk m : ℚ) / 4) → khUnpackLcQ4 pk = lc) := d32.2.2.2.2.2.2.1
    clear d32 d23 d11 hData
    have h_ne_empty_of_get : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (v : α),
        khTrieGet t k = some v → ∃ val l r, t = .node val l r := by
      intro α t k v hGet; cases t with | empty => cases hGet | node val l r => exact ⟨val, l, r, rfl⟩
    intro T c win hdr nh rv actNs hRef hHdr hRV
    dsimp only
    let U := khAttachUnreducedStep T c win
    let rawD := (khTrieToList actNs).flatMap (fun p =>
      let ns := p.1
      (khTrieToList (khVec4096Get rv ns)).filterMap (fun q =>
        match q with
        | (nt, pk) =>
            let lc := khUnpackLcQ4 pk
            match lc.isEmpty with
            | true => none
            | false => some ((ns, nt), lc)))
    let rfEdge := khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList (some : (ℕ × KhFrac) → Option (ℕ × KhFrac)))

    have hRfPairNat : ∀ p : ℕ × ℕ, khReifyPair khReifyNat khReifyNat p = some p :=
      hD_rPair khReifyNat khReifyNat (fun n => (hD_rNat n).1) (fun n => (hD_rNat n).1)
    have hRfLc : ∀ lc : KhCobLinComb, khReifyList some lc = some lc :=
      (hD_rComb some (fun _ => rfl)).2.2.2
    have hRfEdge : ∀ e : (ℕ × ℕ) × KhCobLinComb, rfEdge e = some e :=
      hD_rPair _ _ hRfPairNat hRfLc
    have hReifyRaw : (khReifyList rfEdge rawD).getD rawD = rawD := by
      rw [(hD_rComb rfEdge hRfEdge).2.2.2 rawD]; rfl

    have hObjsBound : (khGetObjs U nh).length ≤ 4096 := by
      have hIdxF := (hHdr.2.2.2.2.2.2.2.2.1 (nh - khfaH0 c) false)
      rcases hp : (khTrieGet hdr.idxWordsTrie (khEncodeInt (nh - khfaH0 c))).getD (0, 0) with ⟨iwF, iwT⟩
      rw [hp] at hIdxF; dsimp only at hIdxF
      have hDegLen := hIdxF.1
      rw [if_neg Bool.false_ne_true, sub_add_cancel] at hDegLen
      rw [hRef.2.2.2.1 nh, List.length_map]
      exact hDegLen

    have h_nonempty_trie : ∀ {α : Type} (t : KhNatTrie α),
        IsCanonicalTrie t → t ≠ .empty → ∃ k x, khTrieGet t k = some x := by
      intro α t hCan hNe; by_contra hAllNone; apply hNe
      refine hD_trieExt t .empty hCan hTF_empty (fun k => ?_)
      cases hG : khTrieGet t k with | none => rfl | some x => exact absurd ⟨k, x, hG⟩ hAllNone

    have h_canon_lc_nz : ∀ lc : KhCobLinComb,
        IsCanonicalCobLc lc → ∃ m₀ : ℕ, evalCobLc lc m₀ ≠ 0 := by
      rintro lc ⟨hLcNe, tr, hCanTr, hRedTr, hLcEq⟩
      have hWfTr : IsWfFracTrie tr := by
        refine ⟨hCanTr, ?_⟩; intro k v hGv; obtain ⟨hn1, hd1, _⟩ := hRedTr k v hGv
        refine ⟨hd1, ?_⟩; unfold khFracIsZero; rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega
      cases hList : khTrieToList tr with
      | nil => rw [hList] at hLcEq; exact absurd hLcEq hLcNe
      | cons hd tl =>
          rcases hd with ⟨m₀, v₀⟩
          have hMem0 : (m₀, v₀) ∈ khTrieToList tr := by rw [hList]; exact List.mem_cons_self
          have hGet0 : khTrieGet tr m₀ = some v₀ := ((hTF_toList tr hCanTr).2 m₀ v₀).mp hMem0
          obtain ⟨hWf0, hFz0⟩ := hWfTr.2 m₀ v₀ hGet0
          have hRatNz : khFracToRat v₀ ≠ 0 := by
            intro hRat0; have hIsZ := (hTF_fracZero_iff v₀ hWf0).mpr hRat0; rw [hFz0] at hIsZ; cases hIsZ
          refine ⟨m₀, ?_⟩; rw [hLcEq, hTF_eval_trie tr hWfTr m₀, hGet0]; exact hRatNz

    obtain ⟨dTrie, hCan3, hDiffU, hEntryU, hEvalU⟩ := hRef.2.2.2.2 nh
    have h_dTrie_ns_lt : ∀ ns rTrie,
        khTrieGet dTrie ns = some rTrie →
        ns < 4096 ∧ IsCanonicalTrie rTrie ∧ ∃ nt cTrie, khTrieGet rTrie nt = some cTrie := by
      intro ns rTrie hGd
      obtain ⟨hCan2R, hNeR⟩ := hCan3.2 ns rTrie hGd
      obtain ⟨nt, cTrie, hGr⟩ := h_nonempty_trie rTrie hCan2R.1 hNeR
      have hLtObjs := (hEntryU ns rTrie nt cTrie hGd hGr).1
      exact ⟨Nat.lt_of_lt_of_le hLtObjs hObjsBound, hCan2R.1, nt, cTrie, hGr⟩

    have h_rv_to_dTrie : ∀ ns < 4096, ∀ nt pk,
        khTrieGet (khVec4096Get rv ns) nt = some pk →
        ∃ rTrie cTrie, khTrieGet dTrie ns = some rTrie ∧ khTrieGet rTrie nt = some cTrie := by
      intro ns hNs nt pk hGrv
      have hRow := hRV.2.2 ns hNs; dsimp only at hRow
      obtain ⟨hVPk, hNePk⟩ := hRow.2.2.1 nt pk hGrv
      have hNotAll0 : ¬(∀ m : ℕ, khLaneS16 pk m = 0) :=
        fun hAll => hNePk ((hD_unpack pk hVPk).2.1.mpr hAll)
      obtain ⟨m₀, hm₀⟩ := Classical.not_forall.mp hNotAll0
      have hQNz : (khLaneS16 pk m₀ : ℚ) / 4 ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hm₀) (by norm_num)
      have hTotNz : khfaTotalDiffQ T c win nh ns nt m₀ ≠ 0 := by rw [hRow.2.2.2 nt m₀, hGrv]; exact hQNz
      have hEv0 := hEvalU ns nt m₀
      cases hGd : khTrieGet dTrie ns with
      | none => rw [hGd] at hEv0; exact absurd hEv0.symm hTotNz
      | some rTrie =>
          rw [hGd] at hEv0; dsimp only at hEv0
          cases hGr : khTrieGet rTrie nt with
          | none => rw [hGr] at hEv0; exact absurd hEv0.symm hTotNz
          | some cTrie => exact ⟨rTrie, cTrie, rfl, hGr⟩

    have h_unpack_eq : ∀ ns < 4096, ∀ rTrie nt pk cTrie,
        khTrieGet dTrie ns = some rTrie → khTrieGet rTrie nt = some cTrie →
        khTrieGet (khVec4096Get rv ns) nt = some pk → khUnpackLcQ4 pk = khTrieToList cTrie := by
      intro ns hNs rTrie nt pk cTrie hGd hGr hGrv
      have hRow := hRV.2.2 ns hNs; dsimp only at hRow
      obtain ⟨hVPk, hNePk⟩ := hRow.2.2.1 nt pk hGrv
      have hCanLc : IsCanonicalCobLc (khTrieToList cTrie) := (hEntryU ns rTrie nt cTrie hGd hGr).2.2
      refine (hD_unpack pk hVPk).2.2.2.2 (khTrieToList cTrie) hNePk hCanLc (fun m => ?_)
      have hEv := hEvalU ns nt m
      rw [hGd] at hEv; dsimp only at hEv; rw [hGr] at hEv; dsimp only at hEv
      rw [hEv, hRow.2.2.2 nt m, hGrv]

    have h_dTrie_to_rv : ∀ ns rTrie nt cTrie,
        khTrieGet dTrie ns = some rTrie → khTrieGet rTrie nt = some cTrie →
        ∃ pk, khTrieGet (khVec4096Get rv ns) nt = some pk := by
      intro ns rTrie nt cTrie hGd hGr
      have hNs : ns < 4096 := (h_dTrie_ns_lt ns rTrie hGd).1
      have hCanLc : IsCanonicalCobLc (khTrieToList cTrie) := (hEntryU ns rTrie nt cTrie hGd hGr).2.2
      obtain ⟨m₀, hm₀⟩ := h_canon_lc_nz (khTrieToList cTrie) hCanLc
      have hEv0 := hEvalU ns nt m₀
      rw [hGd] at hEv0; dsimp only at hEv0; rw [hGr] at hEv0; dsimp only at hEv0
      have hRow := hRV.2.2 ns hNs; dsimp only at hRow
      rw [hRow.2.2.2 nt m₀] at hEv0
      cases hGrv : khTrieGet (khVec4096Get rv ns) nt with
      | none => rw [hGrv] at hEv0; exact absurd hEv0 hm₀
      | some pk => exact ⟨pk, rfl⟩

    have h_same_keys : ∀ {α β : Type} (t : KhNatTrie α) (u : KhNatTrie β),
        IsCanonicalTrie t → IsCanonicalTrie u →
        (∀ k : ℕ, (khTrieGet t k).isSome = (khTrieGet u k).isSome) →
        (khTrieToList t).map Prod.fst = (khTrieToList u).map Prod.fst := by
      intro α β t u hCanT hCanU hEqSome
      have hSub := hD_trieSub t u hCanT hCanU (fun k hk => by rw [← hEqSome k]; exact hk)
      rw [hSub]; refine List.filter_eq_self.mpr (fun k hk => ?_)
      rw [List.mem_map] at hk; rcases hk with ⟨⟨k', y⟩, hMemU, rfl⟩
      have hGu : khTrieGet u k' = some y := ((hTF_toList u hCanU).2 k' y).mp hMemU
      rw [hEqSome k', hGu]; rfl

    have h_outer_keys : (khTrieToList actNs).map Prod.fst = (khTrieToList dTrie).map Prod.fst := by
      refine h_same_keys actNs dTrie hRV.1 hCan3.1 (fun ns => ?_)
      rw [Bool.eq_iff_iff, Option.isSome_iff_exists, Option.isSome_iff_exists]
      constructor
      · rintro ⟨b, hGAct⟩
        have hNs : ns < 4096 := by
          by_contra hNotLt; have hNone := (hRV.2.1 ns (by omega)).1; rw [hNone] at hGAct; cases hGAct
        have hRow := hRV.2.2 ns hNs; dsimp only at hRow
        have hNeEmpty : khVec4096Get rv ns ≠ .empty := by
          intro hEmp; rw [hRow.2.1, hEmp] at hGAct; cases hGAct
        obtain ⟨nt, pk, hGrv⟩ := h_nonempty_trie (khVec4096Get rv ns) hRow.1 hNeEmpty
        obtain ⟨rTrie, _, hGd, _⟩ := h_rv_to_dTrie ns hNs nt pk hGrv
        exact ⟨rTrie, hGd⟩
      · rintro ⟨rTrie, hGd⟩
        obtain ⟨hNs, _, nt, cTrie, hGr⟩ := h_dTrie_ns_lt ns rTrie hGd
        obtain ⟨pk, hGrv⟩ := h_dTrie_to_rv ns rTrie nt cTrie hGd hGr
        have hRow := hRV.2.2 ns hNs; dsimp only at hRow
        obtain ⟨v0, l0, r0, hr0⟩ := h_ne_empty_of_get (khVec4096Get rv ns) nt pk hGrv
        refine ⟨true, ?_⟩; rw [hRow.2.1, hr0]

    have h_filterMap_congr :
        ∀ {κ α β γ : Type} (xs : List (κ × α)) (ys : List (κ × β))
          (f : κ × α → Option γ) (g : κ × β → Option γ),
          xs.map Prod.fst = ys.map Prod.fst →
          (∀ k a b, (k, a) ∈ xs → (k, b) ∈ ys → f (k, a) = g (k, b)) →
          xs.filterMap f = ys.filterMap g := by
      intro κ α β γ xs; induction xs with
      | nil => intro ys f g hMap _; cases ys with | nil => rfl | cons _ _ => cases hMap
      | cons x xs ih =>
          intro ys f g hMap hFg; cases ys with
          | nil => cases hMap
          | cons y ys =>
              rcases x with ⟨kx, ax⟩; rcases y with ⟨ky, by_⟩
              simp only [List.map_cons, List.cons.injEq] at hMap; rcases hMap with ⟨rfl, hMapTail⟩
              have hHead : f (kx, ax) = g (kx, by_) := hFg kx ax by_ List.mem_cons_self List.mem_cons_self
              have hTail : xs.filterMap f = ys.filterMap g :=
                ih ys f g hMapTail (fun k a b ha hb => hFg k a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
              simp only [List.filterMap_cons, hHead, hTail]

    have h_flatMap_congr :
        ∀ {κ α β γ : Type} (xs : List (κ × α)) (ys : List (κ × β))
          (F : κ × α → List γ) (G : κ × β → List γ),
          xs.map Prod.fst = ys.map Prod.fst →
          (∀ k a b, (k, a) ∈ xs → (k, b) ∈ ys → F (k, a) = G (k, b)) →
          xs.flatMap F = ys.flatMap G := by
      intro κ α β γ xs; induction xs with
      | nil => intro ys F G hMap _; cases ys with | nil => rfl | cons _ _ => cases hMap
      | cons x xs ih =>
          intro ys F G hMap hFG; cases ys with
          | nil => cases hMap
          | cons y ys =>
              rcases x with ⟨kx, ax⟩; rcases y with ⟨ky, by_⟩
              simp only [List.map_cons, List.cons.injEq] at hMap; rcases hMap with ⟨rfl, hMapTail⟩
              have hHead : F (kx, ax) = G (kx, by_) := hFG kx ax by_ List.mem_cons_self List.mem_cons_self
              have hTail : xs.flatMap F = ys.flatMap G :=
                ih ys F G hMapTail (fun k a b ha hb => hFG k a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
              simp only [List.flatMap_cons, hHead, hTail]

    rw [hReifyRaw, hDiffU]
    refine h_flatMap_congr (khTrieToList actNs) (khTrieToList dTrie) _ _ h_outer_keys
      (fun ns _ rTrie _ hMemD => ?_)
    dsimp only
    have hGd : khTrieGet dTrie ns = some rTrie := ((hTF_toList dTrie hCan3.1).2 ns rTrie).mp hMemD
    obtain ⟨hNs, hCanR_d, _⟩ := h_dTrie_ns_lt ns rTrie hGd
    have hCanR_rv : IsCanonicalTrie (khVec4096Get rv ns) := (hRV.2.2 ns hNs).1
    have h_inner_keys : (khTrieToList (khVec4096Get rv ns)).map Prod.fst = (khTrieToList rTrie).map Prod.fst := by
      refine h_same_keys (khVec4096Get rv ns) rTrie hCanR_rv hCanR_d (fun nt => ?_)
      rw [Bool.eq_iff_iff, Option.isSome_iff_exists, Option.isSome_iff_exists]
      constructor
      · rintro ⟨pk, hGrv⟩
        obtain ⟨rTrie', cTrie, hGd', hGr'⟩ := h_rv_to_dTrie ns hNs nt pk hGrv
        rw [hGd] at hGd'; injection hGd' with hEqR; subst hEqR; exact ⟨cTrie, hGr'⟩
      · rintro ⟨cTrie, hGr⟩; exact h_dTrie_to_rv ns rTrie nt cTrie hGd hGr
    refine h_filterMap_congr (khTrieToList (khVec4096Get rv ns)) (khTrieToList rTrie) _ _ h_inner_keys
      (fun nt pk cTrie hMemRv hMemR => ?_)
    dsimp only
    have hGrv : khTrieGet (khVec4096Get rv ns) nt = some pk := ((hTF_toList (khVec4096Get rv ns) hCanR_rv).2 nt pk).mp hMemRv
    have hGr : khTrieGet rTrie nt = some cTrie := ((hTF_toList rTrie hCanR_d).2 nt cTrie).mp hMemR
    rw [h_unpack_eq ns hNs rTrie nt pk cTrie hGd hGr hGrv]
    cases (khTrieToList cTrie).isEmpty <;> rfl


theorem khfa_horiz_res_loop_spec : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec →
      khfaRowVecStepSpec → khfaBBPackLaw →
      ∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) (hdr : KhAttachHeader5),
        khfaValidHeader5 T c win hdr →
        ∀ (res : Bool) (h : ℤ),
          let p0 := (khTrieGet hdr.idxWordsTrie (khEncodeInt h)).getD (0, 0)
          let p1 := (khTrieGet hdr.idxWordsTrie (khEncodeInt (h + 1))).getD (0, 0)
          let iw0 := if res then p0.2 else p0.1
          let iw1 := if res then p1.2 else p1.1
          let m0 := (khTrieGet hdr.midWordsTrie (khEncodeInt h)).getD (0, 0)
          let m1 := (khTrieGet hdr.midWordsTrie (khEncodeInt (h + 1))).getD (0, 0)
          ((iw0 = 0 ∨ iw1 = 0) → ∀ ns nt outM : ℕ, khfaHorizDegQ T c win res h ns nt outM = 0) ∧
          (∀ (rv : KhVec4096 (KhNatTrie ℕ)) (actNs : KhNatTrie Bool) (F : ℕ → ℕ → ℕ → ℚ)
             (topoC : KhNatTrie (Option (List KhHorizCompDesc)))
             (valC : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))))
             (sadC : KhNatTrie (List ((ℕ × ℕ) × ℕ)))
             (rv' : KhVec4096 (KhNatTrie ℕ)) (actNs' : KhNatTrie Bool)
             (topoC' : KhNatTrie (Option (List KhHorizCompDesc)))
             (valC' : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))),
            khfaValidRowVec rv actNs F →
            khfaValidCaches hdr (topoC, valC, sadC) →
            khAttachHorizResLoop hdr res h m0.1 m1.1 iw0 iw1 m0.2 m1.2
              (khGetDiff T h) rv actNs topoC valC = some (rv', actNs', topoC', valC') →
            khfaValidCaches hdr (topoC', valC', sadC) ∧
            khfaValidRowVec rv' actNs' (fun ns nt outM =>
              F ns nt outM + khfaHorizDegQ T c win res h ns nt outM)) :=
by
  intro hTF hData hPrim hStepSpec hBB T c win hdr hHdr res h
  dsimp only
  let p0 := (khTrieGet hdr.idxWordsTrie (khEncodeInt h)).getD (0, 0)
  let p1 := (khTrieGet hdr.idxWordsTrie (khEncodeInt (h + 1))).getD (0, 0)
  let iw0 := if res then p0.2 else p0.1
  let iw1 := if res then p1.2 else p1.1
  let m0 := (khTrieGet hdr.midWordsTrie (khEncodeInt h)).getD (0, 0)
  let m1 := (khTrieGet hdr.midWordsTrie (khEncodeInt (h + 1))).getD (0, 0)
  rcases hTF with ⟨_, hTrieSet_canon, _, hTrieSet2_canon, hTrieGet_set, hTrieGet2_set2, _⟩
  rcases hData with ⟨_, hReifyNatPing, _, _, _, _, _, _, _, _, _, hReifyLift, hReifyPair, _,
    hVec16Const, hVec16Set, _, _, _, _, hGetFast, hGet2Fast, _, hStrictSet, hStrictSet2,
    _, _, _, _, hBitSetClear, hCtzBin, hValidZero, _, hLaneZero, hPkEqS16, hWordU16,
    hWordS16, hPackLcQ4, _⟩
  rcases hPrim with ⟨_, _, _, _, _, _, _, _, hCycFast, hEvalHorizTopo, _⟩
  rcases hStepSpec with ⟨_, hAddEdge, hZeroFind, hQuadPart⟩
  have ⟨hHdr_bPrev, _, _, _, _, hHdr_nMs, hHdr_mSm, hHdr_mid, hHdr_iw, _⟩ := hHdr
  have hNoneBeq : ∀ x : ℕ, ((none : Option ℕ) == some x) = false := fun _ => rfl
  constructor
  · 
    intro hZero ns nt outM
    have hGuardFalse : ∀ sIdx tIdx b0 b1 m : ℕ,
        ((khfaFindIdx T c win h sIdx res b0 == some ns) &&
         (khfaFindIdx T c win (h + 1) tIdx res b1 == some nt) &&
         Nat.beq m outM) = false := by
      intro sIdx tIdx b0 b1 m
      rcases hZero with hiw0 | hiw1
      · have hF0 : khfaFindIdx T c win h sIdx res b0 = none :=
          hZeroFind T c win hdr hHdr h res hiw0 sIdx b0
        rw [hF0]
        rfl
      · have hF1 : khfaFindIdx T c win (h + 1) tIdx res b1 = none :=
          hZeroFind T c win hdr hHdr (h + 1) res hiw1 tIdx b1
        rw [hF1, hNoneBeq nt, Bool.and_false, Bool.false_and]
    have hEdgeZero : ∀ (sIdx tIdx : ℕ) (lc : KhCobLinComb),
        khfaHorizEdgeContribQ T c win res h sIdx tIdx lc ns nt outM = 0 := by
      intro sIdx tIdx lc
      unfold khfaHorizEdgeContribQ
      dsimp only
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨⟨mF, coeff⟩, _, rfl⟩
      dsimp only
      apply List.sum_eq_zero
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨⟨b0, b1, m, wt⟩, _, rfl⟩
      dsimp only
      rw [hGuardFalse sIdx tIdx b0 b1 m]
      rfl
    unfold khfaHorizDegQ
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨⟨sIdx, tIdx⟩, lc⟩, _, rfl⟩
    exact hEdgeZero sIdx tIdx lc
  · 
    intro rvInit actNsInit FInit topoCInit valCInit sadC rvFinal actNsFinal topoCFinal valCFinal
      hRVInit hCInit hLoopInit
    
    have h_tkey_pat : ∀ (a b : ℕ) (r : Bool),
        Nat.lor (Nat.shiftLeft a 9) (Nat.lor (Nat.shiftLeft b 1)
          (match r with | true => 1 | false => 0)) = khfaTKey a b r := by
      intro a b r; cases r <;> rfl
    have h_sm_pat : ∀ {α : Type} (p : α × α) (r : Bool),
        (match r with | false => p.1 | true => p.2) = (if r then p.2 else p.1) := by
      intro α p r; cases r <;> rfl
    have h_sc_pat : ∀ cd : ℕ,
        (match Nat.beq cd 1 with
         | true => 4
         | false => match Nat.beq cd 2 with | true => 2 | false => 1) =
        (if cd = 1 then 4 else if cd = 2 then 2 else 1) := by
      intro cd
      cases h1 : Nat.beq cd 1
      · have hne1 : cd ≠ 1 := fun heq => Bool.false_ne_true (h1.symm.trans (Nat.beq_eq.mpr heq))
        rw [if_neg hne1]
        cases h2 : Nat.beq cd 2
        · have hne2 : cd ≠ 2 := fun heq => Bool.false_ne_true (h2.symm.trans (Nat.beq_eq.mpr heq))
          rw [if_neg hne2]
        · rw [if_pos (Nat.beq_eq.mp h2)]
      · rw [if_pos (Nat.beq_eq.mp h1)]
    
    have h_tkey_bit9 : ∀ (mid0 mid1 : ℕ) (r : Bool), mid1 < 256 → ∀ i : ℕ,
        (khfaTKey mid0 mid1 r).testBit (9 + i) = mid0.testBit i := by
      intro mid0 mid1 r hmid1 i
      unfold khfaTKey
      change ((mid0 <<< 9) ||| ((mid1 <<< 1) ||| (if r then (1 : ℕ) else 0))).testBit (9 + i) =
        mid0.testBit i
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      have hd9 : decide (9 + i ≥ 9) = true := decide_eq_true (by omega)
      have hd1 : decide (9 + i ≥ 1) = true := decide_eq_true (by omega)
      have hsub9 : 9 + i - 9 = i := by omega
      have hsub1 : 9 + i - 1 = 8 + i := by omega
      have hm1_pow : mid1 < 2 ^ 8 := hmid1
      have hm1 : mid1.testBit (8 + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm1_pow (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      have hrb : (if r then (1 : ℕ) else 0).testBit (9 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have hlt2 : (if r then (1 : ℕ) else 0) < 2 ^ 1 := by cases r <;> decide
        exact lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hd9, hd1, hsub9, hsub1, hm1, hrb]
      simp only [Bool.true_and, Bool.or_false]
    have h_tkey_bit1 : ∀ (mid0 mid1 : ℕ) (r : Bool) (j : ℕ), j < 8 →
        (khfaTKey mid0 mid1 r).testBit (1 + j) = mid1.testBit j := by
      intro mid0 mid1 r j hj
      unfold khfaTKey
      change ((mid0 <<< 9) ||| ((mid1 <<< 1) ||| (if r then (1 : ℕ) else 0))).testBit (1 + j) =
        mid1.testBit j
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      have hd9 : decide (1 + j ≥ 9) = false := decide_eq_false (by omega)
      have hd1 : decide (1 + j ≥ 1) = true := decide_eq_true (by omega)
      have hsub1 : 1 + j - 1 = j := by omega
      have hrb : (if r then (1 : ℕ) else 0).testBit (1 + j) = false := by
        apply Nat.testBit_lt_two_pow
        have hlt2 : (if r then (1 : ℕ) else 0) < 2 ^ 1 := by cases r <;> decide
        exact lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hd9, hd1, hsub1, hrb]
      simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
    have h_tkey_bit0 : ∀ (mid0 mid1 : ℕ) (r : Bool),
        (khfaTKey mid0 mid1 r).testBit 0 = r := by
      intro mid0 mid1 r
      unfold khfaTKey
      change ((mid0 <<< 9) ||| ((mid1 <<< 1) ||| (if r then (1 : ℕ) else 0))).testBit 0 = r
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      cases r <;> rfl
    have h_tkey_inj : ∀ {mid0' mid1' : ℕ} {r' : Bool} {mid0 mid1 : ℕ} {r : Bool},
        mid1' < 256 → mid1 < 256 →
        khfaTKey mid0' mid1' r' = khfaTKey mid0 mid1 r →
        mid0' = mid0 ∧ mid1' = mid1 ∧ r' = r := by
      intro mid0' mid1' r' mid0 mid1 r hm1' hm1 hEq
      refine ⟨?_, ?_, ?_⟩
      · apply Nat.eq_of_testBit_eq
        intro i
        rw [← h_tkey_bit9 mid0' mid1' r' hm1' i, hEq, h_tkey_bit9 mid0 mid1 r hm1 i]
      · apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < 8
        · rw [← h_tkey_bit1 mid0' mid1' r' j hj, hEq, h_tkey_bit1 mid0 mid1 r j hj]
        · have hm1'_pow : mid1' < 2 ^ 8 := hm1'
          have hm1_pow : mid1 < 2 ^ 8 := hm1
          have hb1 : mid1'.testBit j = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm1'_pow (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          have hb2 : mid1.testBit j = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm1_pow (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          rw [hb1, hb2]
      · rw [← h_tkey_bit0 mid0' mid1' r', hEq, h_tkey_bit0 mid0 mid1 r]
    
    let rfTopo : Option (List KhHorizCompDesc) → Option (Option (List KhHorizCompDesc)) :=
      khReifyOpt (khReifyHead some)
    let rfBB : List ((ℕ × ℕ) × ℕ) → Option (List ((ℕ × ℕ) × ℕ)) :=
      khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) khPingBigNat)
    have h_rfTopo : ∀ o, rfTopo o = some o := by
      have hHead : ∀ xs : List KhHorizCompDesc, khReifyHead some xs = some xs :=
        (hReifyLift some (fun _ => rfl)).2.2.1
      exact (hReifyLift (khReifyHead some) hHead).2.1
    have h_rfBB : ∀ xs, rfBB xs = some xs := by
      have hPair1 : ∀ p : ℕ × ℕ, khReifyPair khReifyNat khReifyNat p = some p :=
        hReifyPair khReifyNat khReifyNat (fun n => (hReifyNatPing n).1) (fun n => (hReifyNatPing n).1)
      have hPair2 : ∀ q : (ℕ × ℕ) × ℕ,
          khReifyPair (khReifyPair khReifyNat khReifyNat) khPingBigNat q = some q :=
        hReifyPair _ khPingBigNat hPair1 (fun n => (hReifyNatPing n).2)
      exact (hReifyLift _ hPair2).2.2.2
    
    have h_valStep : ∀ (mid0 mid1 : ℕ) (topoC1 : KhNatTrie (Option (List KhHorizCompDesc)))
        (vC : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))))
        (topoOpt : Option (List KhHorizCompDesc)) (mF : ℕ)
        (bbList : List ((ℕ × ℕ) × ℕ))
        (vC' : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))),
        mid0 < 256 → mid1 < 256 →
        let tkey := khfaTKey mid0 mid1 res
        let M0 := khVec256Get hdr.mVec mid0
        let M1 := khVec256Get hdr.mVec mid1
        let sm0 := if res then (khVec256Get hdr.smVec mid0).2 else (khVec256Get hdr.smVec mid0).1
        let sm1 := if res then (khVec256Get hdr.smVec mid1).2 else (khVec256Get hdr.smVec mid1).1
        let qds_ref := khHorizDeloopAllBits hdr.bPrev (khCyclesOfMatchings M0 M1)
          (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 mF res res
        topoOpt = khBuildHorizTopo hdr.bPrev (khCyclesOfMatchingsFast M0 M1)
          (khCyclesOfMatchingsFast sm0.mNew sm1.mNew) sm0 sm1 res res →
        khfaValidCaches hdr (topoC1, vC, sadC) →
        (match khTrieGet2Fast vC tkey mF with
         | some bL => some (bL, vC)
         | none =>
             let qds := khEvalHorizTopo topoOpt mF
             match khPackQuadsByBB qds 1 (khVec16Const 0) 0 with
             | none => none
             | some (bbV, bbM) =>
                 let bbListRaw := khExtractBBVecAux 16 bbM bbV []
                 match rfBB bbListRaw with
                 | none => none
                 | some bL =>
                     match khStrictSet2ForceOpt rfBB vC tkey mF (some bL) with
                     | some vC1 => some (bL, vC1)
                     | none => none) = some (bbList, vC') →
        khfaIsPackedQuadList qds_ref 1 bbList ∧ khfaValidCaches hdr (topoC1, vC', sadC) := by
      intro mid0 mid1 topoC1 vC topoOpt mF bbList vC' hm0 hm1
      dsimp only
      intro hTopoEq hCv hVS
      let tkey := khfaTKey mid0 mid1 res
      let M0 := khVec256Get hdr.mVec mid0
      let M1 := khVec256Get hdr.mVec mid1
      let sm0 := if res then (khVec256Get hdr.smVec mid0).2 else (khVec256Get hdr.smVec mid0).1
      let sm1 := if res then (khVec256Get hdr.smVec mid1).2 else (khVec256Get hdr.smVec mid1).1
      let qds_ref := khHorizDeloopAllBits hdr.bPrev (khCyclesOfMatchings M0 M1)
        (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 mF res res
      rw [hGet2Fast vC tkey mF] at hVS
      cases hG2 : khTrieGet2 vC tkey mF with
      | some bL =>
          rw [hG2] at hVS
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hVS)
          exact ⟨hCv.2.2.2.2.1 mid0 hm0 mid1 hm1 res mF bL hG2, hCv⟩
      | none =>
          rw [hG2] at hVS
          dsimp only at hVS
          have hEvalEq : khEvalHorizTopo topoOpt mF = qds_ref := by
            rw [hTopoEq, hEvalHorizTopo, hCycFast, hCycFast]
          rw [hEvalEq] at hVS
          cases hPack : khPackQuadsByBB qds_ref 1 (khVec16Const 0) 0 with
          | none => rw [hPack] at hVS; cases hVS
          | some bbPair =>
              rcases bbPair with ⟨bbV, bbM⟩
              rw [hPack] at hVS
              dsimp only at hVS
              let bbListRaw := khExtractBBVecAux 16 bbM bbV []
              have hPackedRaw : khfaIsPackedQuadList qds_ref 1 bbListRaw :=
                hBB qds_ref 1 bbV bbM (le_refl 1) hPack
              rw [h_rfBB bbListRaw] at hVS
              dsimp only at hVS
              rw [hStrictSet2 rfBB h_rfBB vC tkey mF (some bbListRaw) hCv.2.1] at hVS
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hVS)
              refine ⟨hPackedRaw, hCv.1, hTrieSet2_canon vC tkey mF (some bbListRaw) hCv.2.1,
                hCv.2.2.1, hCv.2.2.2.1, ?_, hCv.2.2.2.2.2⟩
              intro mid0' hm0' mid1' hm1' res' mF' bL' hGet2'
              rw [hTrieGet2_set2] at hGet2'
              by_cases hCond : khfaTKey mid0' mid1' res' = tkey ∧ mF' = mF
              · rw [if_pos hCond] at hGet2'
                have hbEq : bbListRaw = bL' := Option.some.inj hGet2'
                obtain ⟨hEqM0, hEqM1, hEqR⟩ := h_tkey_inj hm1' hm1 hCond.1
                subst hEqM0; subst hEqM1; subst hEqR; subst hbEq
                rw [hCond.2]
                exact hPackedRaw
              · rw [if_neg hCond] at hGet2'
                exact hCv.2.2.2.2.1 mid0' hm0' mid1' hm1' res' mF' bL' hGet2'
    
    have h_qsum_vanish : ∀ (qds : List (ℕ × ℕ × ℕ × ℕ)) (bbList : List ((ℕ × ℕ) × ℕ)),
        khfaIsPackedQuadList qds 1 bbList →
        (∀ b0 b1 m : ℕ, (4 ≤ b0 ∨ 4 ≤ b1 ∨ 64 ≤ m) → khfaQuadSlotSumQ qds b0 b1 m = 0) ∧
        (∀ b0 b1 m : ℕ, (b0, b1) ∉ bbList.map Prod.fst → khfaQuadSlotSumQ qds b0 b1 m = 0) := by
      intro qds bbList hPkd
      have hOut : ∀ b0 b1 m : ℕ, (4 ≤ b0 ∨ 4 ≤ b1 ∨ 64 ≤ m) → khfaQuadSlotSumQ qds b0 b1 m = 0 := by
        intro b0 b1 m hBds
        unfold khfaQuadSlotSumQ
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨⟨qb0, qb1, qm, qwt⟩, hMemF, rfl⟩
        rw [List.mem_filter] at hMemF
        rcases hMemF with ⟨hInQds, hBeqAll⟩
        dsimp only at hBeqAll ⊢
        have ⟨hBeq01, hBeqM⟩ := (Bool.and_eq_true _ _).mp hBeqAll
        have ⟨hBeq0, hBeq1⟩ := (Bool.and_eq_true _ _).mp hBeq01
        have hEq0 : qb0 = b0 := Nat.beq_eq.mp hBeq0
        have hEq1 : qb1 = b1 := Nat.beq_eq.mp hBeq1
        have hEqM : qm = m := Nat.beq_eq.mp hBeqM
        by_cases hPos : 0 < qwt
        · have ⟨hlt0, hlt1, hltM⟩ := hPkd.2.1 (qb0, qb1, qm, qwt) hInQds hPos
          dsimp only at hlt0 hlt1 hltM
          exfalso; omega
        · have hz : qwt = 0 := by omega
          simp [hz]
      refine ⟨hOut, ?_⟩
      intro b0 b1 m hNotMem
      by_cases hb : b0 < 4 ∧ b1 < 4
      · exact hPkd.2.2.2 b0 hb.1 b1 hb.2 hNotMem m
      · exact hOut b0 b1 m (by omega)
    
    have h_bbAdd_word : ∀ (curP mag w1024 b0 b1 nextP : ℕ) (pos : Bool) (coeff : KhFrac)
        (qds : List (ℕ × ℕ × ℕ × ℕ)) (u : ℕ → ℕ),
        IsValidQ4Word curP →
        1 ≤ mag → mag ≤ 128 →
        khFracToRat coeff = (if pos then (mag : ℚ) else -(mag : ℚ)) / 4 →
        (∀ m < 64, u m ≤ 127) →
        w1024 = khWord64OfU16 u →
        (∀ m < 64, (u m : ℚ) = (1 : ℚ) * khfaQuadSlotSumQ qds b0 b1 m) →
        (∀ m : ℕ, 64 ≤ m → khfaQuadSlotSumQ qds b0 b1 m = 0) →
        (if pos then Nat.add curP (Nat.mul mag w1024) else Nat.sub curP (Nat.mul mag w1024)) = nextP →
        khCheckLanesIn128 nextP = true →
        IsValidQ4Word nextP ∧
        ∀ m : ℕ, (khLaneS16 nextP m : ℚ) / 4 =
          (khLaneS16 curP m : ℚ) / 4 + khFracToRat coeff * khfaQuadSlotSumQ qds b0 b1 m := by
      intro curP mag w1024 b0 b1 nextP pos coeff qds u hCurValid hMag1 hMag128 hCoeffRat
        hu127 hw1024 huQ hqVanish64 hNextDef hChk
      let sgnMag : ℤ := if pos then (mag : ℤ) else -(mag : ℤ)
      let f_next : ℕ → ℤ := fun m => khLaneS16 curP m + sgnMag * (u m : ℤ)
      have hCur30000 : ∀ m < 64, -30000 ≤ khLaneS16 curP m ∧ khLaneS16 curP m ≤ 30000 := by
        intro m hm; have hb := hCurValid.2 m hm; omega
      have hu65536 : ∀ m < 64, u m < 65536 := by
        intro m hm; have hb := hu127 m hm; omega
      have hNext30000 : ∀ m < 64, -30000 ≤ f_next m ∧ f_next m ≤ 30000 := by
        intro m hm
        have hb := hCurValid.2 m hm
        have hu := hu127 m hm
        have hmulZ : (mag : ℤ) * (u m : ℤ) ≤ 16256 := by
          have h1 : mag * u m ≤ 16256 := le_trans (Nat.mul_le_mul hMag128 hu) (by decide)
          exact_mod_cast h1
        have hmulZ0 : 0 ≤ (mag : ℤ) * (u m : ℤ) := by
          have h0 : 0 ≤ mag * u m := Nat.zero_le _
          exact_mod_cast h0
        dsimp only [f_next, sgnMag]
        by_cases hp : pos = true
        · rw [if_pos hp]; omega
        · rw [if_neg hp, neg_mul]; omega
      have hCurSum : (curP : ℤ) =
          ∑ m ∈ Finset.range 64, (32768 + khLaneS16 curP m) * (2 : ℤ) ^ (16 * m) := by
        conv_lhs => rw [hPkEqS16 curP hCurValid]
        exact (hWordS16 (khLaneS16 curP) hCur30000).2.2.1
      have hwSum : (w1024 : ℤ) = ∑ m ∈ Finset.range 64, (u m : ℤ) * (2 : ℤ) ^ (16 * m) := by
        conv_lhs => rw [hw1024]
        exact (hWordU16 u hu65536).2.2
      obtain ⟨hNextLt, hNextLane, hNextSum, hNextChkIff⟩ := hWordS16 f_next hNext30000
      have hNextEq : nextP = khWord64OfS16 f_next := by
        rw [← hNextDef]
        by_cases hp : pos = true
        · rw [if_pos hp]
          change curP + mag * w1024 = khWord64OfS16 f_next
          apply Int.ofNat_inj.mp
          push_cast
          rw [hCurSum, hwSum, hNextSum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          dsimp only [f_next, sgnMag]
          rw [if_pos hp]
          ring
        · rw [if_neg hp]
          change curP - mag * w1024 = khWord64OfS16 f_next
          have hAddEqZ : ((khWord64OfS16 f_next + mag * w1024 : ℕ) : ℤ) = (curP : ℤ) := by
            push_cast
            rw [hNextSum, hwSum, hCurSum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            dsimp only [f_next, sgnMag]
            rw [if_neg hp]
            ring
          have hAddEqN : khWord64OfS16 f_next + mag * w1024 = curP := Int.ofNat_inj.mp hAddEqZ
          rw [← hAddEqN]
          exact Nat.add_sub_cancel _ _
      rw [hNextEq] at hChk
      have hBds128 : ∀ m < 64, -128 ≤ f_next m ∧ f_next m ≤ 127 := hNextChkIff.mp hChk
      have hNextValid : IsValidQ4Word nextP := by
        refine ⟨by rw [hNextEq]; exact hNextLt, ?_⟩
        intro m hm
        rw [hNextEq, hNextLane m hm]
        exact hBds128 m hm
      refine ⟨hNextValid, ?_⟩
      intro m
      by_cases hm : m < 64
      · rw [hNextEq, hNextLane m hm, hCoeffRat]
        dsimp only [f_next, sgnMag]
        by_cases hp : pos = true
        · rw [if_pos hp, if_pos hp]
          push_cast
          rw [huQ m hm]
          ring
        · rw [if_neg hp, if_neg hp]
          push_cast
          rw [huQ m hm]
          ring
      · have hmGe : 64 ≤ m := by omega
        have hL1 : khLaneS16 nextP m = 0 := by unfold khLaneS16; rw [if_neg hm]
        have hL2 : khLaneS16 curP m = 0 := by unfold khLaneS16; rw [if_neg hm]
        rw [hL1, hL2, hqVanish64 m hmGe]
        simp
    
    have hSlotEq : ∀ a < 4, ∀ b < 4, Nat.lor (Nat.shiftLeft a 2) b = 4 * a + b := by
      intro a ha b hb
      interval_cases a <;> interval_cases b <;> rfl
    have hSlotDivMod : ∀ s < 16, (s >>> 2) < 4 ∧ (s &&& 3) < 4 ∧ 4 * (s >>> 2) + (s &&& 3) = s := by
      intro s hs
      interval_cases s <;> decide
    
    refine Exists.elim (⟨khZeroLc64, rfl⟩ : ∃ z0 : ℕ, khZeroLc64 = z0) (fun z0 hz0 => ?_)
    refine Exists.elim (⟨khCheckLanesIn128, rfl⟩ : ∃ chkFn : ℕ → Bool, khCheckLanesIn128 = chkFn)
      (fun chkFn hChkFn => ?_)
    
    let validPks (pv : KhVec16 ℕ) (pm : ℕ) (G : ℕ → ℕ → ℕ → ℚ) : Prop :=
      (∀ s : ℕ, 16 ≤ s → pm.testBit s = false) ∧
      (∀ b0 b1 m : ℕ, (4 ≤ b0 ∨ 4 ≤ b1 ∨ 64 ≤ m) → G b0 b1 m = 0) ∧
      (∀ s < 16, IsValidQ4Word (khVec16Get pv s) ∧
        (pm.testBit s = false → khVec16Get pv s = khZeroLc64)) ∧
      (∀ b0 < 4, ∀ b1 < 4, ∀ m : ℕ,
        G b0 b1 m = (khLaneS16 (khVec16Get pv (4 * b0 + b1)) m : ℚ) / 4)
    have h_validPks_init : validPks (khVec16Const z0) 0 (fun _ _ _ => 0) := by
      refine ⟨fun s _ => Nat.zero_testBit s, fun _ _ _ _ => rfl, ?_, ?_⟩
      · intro s _
        rw [hVec16Const z0 s, ← hz0]
        exact ⟨hValidZero, fun _ => rfl⟩
      · intro b0 _ b1 _ m
        rw [hVec16Const z0 (4 * b0 + b1), ← hz0, hLaneZero m]
        simp
    
    let fastBbAdd (pos : Bool) (mag : ℕ) :
        List ((ℕ × ℕ) × ℕ) → KhVec16 ℕ → ℕ → Option (KhVec16 ℕ × ℕ) :=
      fun rem => List.rec
        (fun pv pm => some (pv, pm))
        (fun hd _ ih_fn pv pm =>
          let slot := Nat.lor (Nat.shiftLeft hd.1.1 2) hd.1.2
          let curP := khVec16Get pv slot
          let scaledW := Nat.mul mag hd.2
          let nextP := if pos then Nat.add curP scaledW else Nat.sub curP scaledW
          match chkFn nextP with
          | false => none
          | true =>
              let pm' := Nat.lor pm (Nat.shiftLeft 1 slot)
              match khVec16SetOpt khPingBigNat pv slot nextP, khReifyNat pm' with
              | some pv', some pmFin => ih_fn pv' pmFin
              | _, _ => none)
        rem
    have h_bbAdd_eq_fast : ∀ (pos : Bool) (mag : ℕ) (rem : List ((ℕ × ℕ) × ℕ))
        (pv : KhVec16 ℕ) (pm : ℕ),
        khAttachHorizResLoop.lcLoop.bbAdd pos mag rem pv pm =
          fastBbAdd pos mag rem pv pm := by
      intro pos mag rem pv pm
      delta khAttachHorizResLoop.lcLoop.bbAdd khAttachHorizResLoop.lcLoop.bbAdd._f
      rw [hChkFn]
      revert pv pm
      induction rem with
      | nil =>
          intro pv pm
          rfl
      | cons hd bbRest ih =>
          rcases hd with ⟨⟨b0, b1⟩, w1024⟩
          intro pv pm
          let slot := Nat.lor (Nat.shiftLeft b0 2) b1
          let curP := khVec16Get pv slot
          let scaledW := Nat.mul mag w1024
          cases pos
          · let nextP := Nat.sub curP scaledW
            change (match chkFn nextP with
                    | false => none
                    | true =>
                        match khVec16SetOpt khPingBigNat pv slot nextP,
                              khReifyNat (Nat.lor pm (Nat.shiftLeft 1 slot)) with
                        | some pv', some pmFin => _
                        | _, _ => none) =
                   (match chkFn nextP with
                    | false => none
                    | true =>
                        match khVec16SetOpt khPingBigNat pv slot nextP,
                              khReifyNat (Nat.lor pm (Nat.shiftLeft 1 slot)) with
                        | some pv', some pmFin => fastBbAdd false mag bbRest pv' pmFin
                        | _, _ => none)
            cases chkFn nextP
            · rfl
            · cases khVec16SetOpt khPingBigNat pv slot nextP with
              | none => rfl
              | some pv' =>
                  cases khReifyNat (Nat.lor pm (Nat.shiftLeft 1 slot)) with
                  | none => rfl
                  | some pmFin => exact ih pv' pmFin
          · let nextP := Nat.add curP scaledW
            change (match chkFn nextP with
                    | false => none
                    | true =>
                        match khVec16SetOpt khPingBigNat pv slot nextP,
                              khReifyNat (Nat.lor pm (Nat.shiftLeft 1 slot)) with
                        | some pv', some pmFin => _
                        | _, _ => none) =
                   (match chkFn nextP with
                    | false => none
                    | true =>
                        match khVec16SetOpt khPingBigNat pv slot nextP,
                              khReifyNat (Nat.lor pm (Nat.shiftLeft 1 slot)) with
                        | some pv', some pmFin => fastBbAdd true mag bbRest pv' pmFin
                        | _, _ => none)
            cases chkFn nextP
            · rfl
            · cases khVec16SetOpt khPingBigNat pv slot nextP with
              | none => rfl
              | some pv' =>
                  cases khReifyNat (Nat.lor pm (Nat.shiftLeft 1 slot)) with
                  | none => rfl
                  | some pmFin => exact ih pv' pmFin
    have h_bbAdd_loop : ∀ (pos : Bool) (mag : ℕ) (coeff : KhFrac)
        (qds : List (ℕ × ℕ × ℕ × ℕ)) (bbList rem : List ((ℕ × ℕ) × ℕ))
        (pv : KhVec16 ℕ) (pm : ℕ) (G : ℕ → ℕ → ℕ → ℚ) (pvOut : KhVec16 ℕ) (pmOut : ℕ),
        1 ≤ mag → mag ≤ 128 →
        khFracToRat coeff = (if pos then (mag : ℚ) else -(mag : ℚ)) / 4 →
        khfaIsPackedQuadList qds 1 bbList →
        (rem.map Prod.fst).Nodup →
        (∀ p ∈ rem, p ∈ bbList) →
        validPks pv pm G →
        fastBbAdd pos mag rem pv pm = some (pvOut, pmOut) →
        validPks pvOut pmOut (fun b0 b1 m =>
          G b0 b1 m + if (b0, b1) ∈ rem.map Prod.fst then
            khFracToRat coeff * khfaQuadSlotSumQ qds b0 b1 m else 0) := by
      intro pos mag coeff qds bbList rem
      induction rem with
      | nil =>
          intro pv pm G pvOut pmOut _ _ _ _ _ _ hVP hBBStep
          dsimp only [fastBbAdd] at hBBStep
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hBBStep)
          have hEqG : (fun b0 b1 m =>
              G b0 b1 m + if (b0, b1) ∈ ([] : List ((ℕ × ℕ) × ℕ)).map Prod.fst then
                khFracToRat coeff * khfaQuadSlotSumQ qds b0 b1 m else 0) = G := by
            funext b0 b1 m
            simp
          rw [hEqG]
          exact hVP
      | cons hd bbRest ih =>
          rcases hd with ⟨⟨b0, b1⟩, w1024⟩
          intro pv pm G pvOut pmOut hMag1 hMag128 hCoeffRat hPkd hNodup hSub hVP hBBStep
          rw [List.map_cons, List.nodup_cons] at hNodup
          rcases hNodup with ⟨hFresh, hNodupRest⟩
          have hHeadMem : ((b0, b1), w1024) ∈ bbList := hSub _ List.mem_cons_self
          obtain ⟨hb0, hb1, u, hu127, hw1024, huQ⟩ := hPkd.2.2.1 ((b0, b1), w1024) hHeadMem
          dsimp only at hb0 hb1 hw1024 huQ
          obtain ⟨hqOut, _⟩ := h_qsum_vanish qds bbList hPkd
          let slot := Nat.lor (Nat.shiftLeft b0 2) b1
          have hSlotVal : slot = 4 * b0 + b1 := hSlotEq b0 hb0 b1 hb1
          have hSlotLt : slot < 16 := by omega
          let curP := khVec16Get pv slot
          have hCurValid : IsValidQ4Word curP := (hVP.2.2.1 slot hSlotLt).1
          dsimp only [fastBbAdd] at hBBStep
          refine Exists.elim
            (⟨if pos then Nat.add curP (Nat.mul mag w1024) else Nat.sub curP (Nat.mul mag w1024), rfl⟩ :
              ∃ nextP : ℕ,
                (if pos then Nat.add curP (Nat.mul mag w1024) else Nat.sub curP (Nat.mul mag w1024)) =
                  nextP)
            (fun nextP hNextDef => ?_)
          rw [hNextDef] at hBBStep
          cases hChk : chkFn nextP
          · rw [hChk] at hBBStep; cases hBBStep
          · rw [hChk] at hBBStep
            dsimp only at hBBStep
            have hChkReal : khCheckLanesIn128 nextP = true := by rw [hChkFn]; exact hChk
            obtain ⟨hNextValid, hNextLaneQ⟩ := h_bbAdd_word curP mag w1024 b0 b1 nextP pos coeff
              qds u hCurValid hMag1 hMag128 hCoeffRat hu127 hw1024 huQ
              (fun m hm => hqOut b0 b1 m (Or.inr (Or.inr hm))) hNextDef hChkReal
            let pm' := Nat.lor pm (Nat.shiftLeft 1 slot)
            let pv' := khVec16Set khPingBigNat pv slot nextP
            rw [(hVec16Set khPingBigNat (fun n => (hReifyNatPing n).2) pv slot nextP).1,
                (hReifyNatPing pm').1] at hBBStep
            dsimp only at hBBStep
            let G1 : ℕ → ℕ → ℕ → ℚ := fun b0' b1' m =>
              G b0' b1' m + if (b0', b1') = (b0, b1) then
                khFracToRat coeff * khfaQuadSlotSumQ qds b0' b1' m else 0
            have hVP1 : validPks pv' pm' G1 := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro s hs
                change (khBitSet pm slot).testBit s = false
                rw [(hBitSetClear pm slot s).1, if_neg (by omega)]
                exact hVP.1 s hs
              · intro b0' b1' m hOutBds
                dsimp only [G1]
                rw [hVP.2.1 b0' b1' m hOutBds, zero_add]
                by_cases hEq : (b0', b1') = (b0, b1)
                · rw [if_pos hEq, hqOut b0' b1' m hOutBds, mul_zero]
                · rw [if_neg hEq]
              · intro s hs
                rw [(hVec16Set khPingBigNat (fun n => (hReifyNatPing n).2) pv slot nextP).2 hSlotLt s hs]
                by_cases hsEq : s = slot
                · rw [if_pos hsEq]
                  refine ⟨hNextValid, fun hBitF => ?_⟩
                  rw [hsEq] at hBitF
                  change (khBitSet pm slot).testBit slot = false at hBitF
                  rw [(hBitSetClear pm slot slot).1, if_pos rfl] at hBitF
                  cases hBitF
                · rw [if_neg hsEq]
                  refine ⟨(hVP.2.2.1 s hs).1, fun hBitF => (hVP.2.2.1 s hs).2 ?_⟩
                  change (khBitSet pm slot).testBit s = false at hBitF
                  rw [(hBitSetClear pm slot s).1, if_neg hsEq] at hBitF
                  exact hBitF
              · intro b0' hb0' b1' hb1' m
                have hs' : 4 * b0' + b1' < 16 := by omega
                rw [(hVec16Set khPingBigNat (fun n => (hReifyNatPing n).2) pv slot nextP).2
                  hSlotLt (4 * b0' + b1') hs']
                dsimp only [G1]
                by_cases hPairEq : (b0', b1') = (b0, b1)
                · rcases Prod.mk.inj hPairEq with ⟨rfl, rfl⟩
                  rw [if_pos rfl, if_pos hSlotVal.symm, hVP.2.2.2 b0' hb0' b1' hb1' m]
                  have hCurEqSlot : khVec16Get pv (4 * b0' + b1') = curP := by
                    dsimp only [curP]; rw [hSlotVal]
                  rw [hCurEqSlot]
                  exact (hNextLaneQ m).symm
                · have hsNe : 4 * b0' + b1' ≠ slot := by
                    intro hEqS
                    apply hPairEq
                    exact Prod.ext (by omega) (by omega)
                  rw [if_neg hPairEq, if_neg hsNe, add_zero]
                  exact hVP.2.2.2 b0' hb0' b1' hb1' m
            have hVPOut := ih pv' pm' G1 pvOut pmOut hMag1 hMag128 hCoeffRat hPkd hNodupRest
              (fun p hp => hSub p (List.mem_cons_of_mem _ hp)) hVP1 hBBStep
            have hEqG2 : (fun b0' b1' m =>
                G1 b0' b1' m + if (b0', b1') ∈ bbRest.map Prod.fst then
                  khFracToRat coeff * khfaQuadSlotSumQ qds b0' b1' m else 0) =
              (fun b0' b1' m =>
                G b0' b1' m + if (b0', b1') ∈ (((b0, b1), w1024) :: bbRest).map Prod.fst then
                  khFracToRat coeff * khfaQuadSlotSumQ qds b0' b1' m else 0) := by
              funext b0' b1' m
              dsimp only [G1]
              rw [add_assoc]
              congr 1
              by_cases h1 : (b0', b1') = (b0, b1)
              · have hNotRest : (b0', b1') ∉ bbRest.map Prod.fst := by rw [h1]; exact hFresh
                have hMemCons : (b0', b1') ∈ (((b0, b1), w1024) :: bbRest).map Prod.fst :=
                  List.mem_cons.mpr (Or.inl h1)
                rw [if_pos h1, if_neg hNotRest, if_pos hMemCons, add_zero]
              · by_cases h2 : (b0', b1') ∈ bbRest.map Prod.fst
                · have hMemCons : (b0', b1') ∈ (((b0, b1), w1024) :: bbRest).map Prod.fst :=
                    List.mem_cons.mpr (Or.inr h2)
                  rw [if_neg h1, if_pos h2, if_pos hMemCons, zero_add]
                · have hNotCons : (b0', b1') ∉ (((b0, b1), w1024) :: bbRest).map Prod.fst := by
                    intro hMemC
                    rcases List.mem_cons.mp hMemC with hEq | hIn
                    · exact h1 hEq
                    · exact h2 hIn
                  rw [if_neg h1, if_neg h2, if_neg hNotCons, add_zero]
            rw [← hEqG2]
            exact hVPOut
    
    have h_lcLoop : ∀ (mid0 mid1 : ℕ) (topoOpt : Option (List KhHorizCompDesc))
        (topoC1 : KhNatTrie (Option (List KhHorizCompDesc)))
        (lc_full lc_rem : KhCobLinComb) (pkLc : ℕ)
        (pv : KhVec16 ℕ) (pm : ℕ) (G : ℕ → ℕ → ℕ → ℚ)
        (vC : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))))
        (pvOut : KhVec16 ℕ) (pmOut : ℕ)
        (vCOut : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))),
        mid0 < 256 → mid1 < 256 →
        let tkey := khfaTKey mid0 mid1 res
        let M0 := khVec256Get hdr.mVec mid0
        let M1 := khVec256Get hdr.mVec mid1
        let sm0 := if res then (khVec256Get hdr.smVec mid0).2 else (khVec256Get hdr.smVec mid0).1
        let sm1 := if res then (khVec256Get hdr.smVec mid1).2 else (khVec256Get hdr.smVec mid1).1
        let qdsOf := fun mF => khHorizDeloopAllBits hdr.bPrev (khCyclesOfMatchings M0 M1)
          (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 mF res res
        topoOpt = khBuildHorizTopo hdr.bPrev (khCyclesOfMatchingsFast M0 M1)
          (khCyclesOfMatchingsFast sm0.mNew sm1.mNew) sm0 sm1 res res →
        khPackLcQ4 lc_full = some pkLc →
        (∀ e ∈ lc_rem, e ∈ lc_full) →
        validPks pv pm G →
        khfaValidCaches hdr (topoC1, vC, sadC) →
        khAttachHorizResLoop.lcLoop tkey topoOpt rfBB lc_rem pv pm vC =
          some (pvOut, pmOut, vCOut) →
        khfaValidCaches hdr (topoC1, vCOut, sadC) ∧
        validPks pvOut pmOut (fun b0 b1 outM =>
          G b0 b1 outM + (lc_rem.map (fun (mF, coeff) =>
            khFracToRat coeff * khfaQuadSlotSumQ (qdsOf mF) b0 b1 outM)).sum) := by
      intro mid0 mid1 topoOpt topoC1 lc_full lc_rem pkLc
      induction lc_rem with
      | nil =>
          intro pv pm G vC pvOut pmOut vCOut _ _
          dsimp only
          intro _ _ _ hVP hCv hLcStep
          unfold khAttachHorizResLoop.lcLoop at hLcStep
          obtain ⟨rfl, hRest⟩ := Prod.mk.inj (Option.some.inj hLcStep)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRest
          refine ⟨hCv, ?_⟩
          have hEqG : (fun b0 b1 outM => G b0 b1 outM + (0 : ℚ)) = G := by
            funext b0 b1 outM; exact add_zero _
          simp only [List.map_nil, List.sum_nil]
          rw [hEqG]
          exact hVP
      | cons hd lcRest ih =>
          rcases hd with ⟨mF, ⟨pos, cn, cd⟩⟩
          intro pv pm G vC pvOut pmOut vCOut hm0 hm1
          dsimp only
          intro hTopoEq hPkLc hSubLc hVP hCv hLcStep
          let tkey := khfaTKey mid0 mid1 res
          let M0 := khVec256Get hdr.mVec mid0
          let M1 := khVec256Get hdr.mVec mid1
          let sm0 := if res then (khVec256Get hdr.smVec mid0).2 else (khVec256Get hdr.smVec mid0).1
          let sm1 := if res then (khVec256Get hdr.smVec mid1).2 else (khVec256Get hdr.smVec mid1).1
          let qdsOf := fun mF' => khHorizDeloopAllBits hdr.bPrev (khCyclesOfMatchings M0 M1)
            (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 mF' res res
          have hMemFull : (mF, (pos, cn, cd)) ∈ lc_full := hSubLc _ List.mem_cons_self
          obtain ⟨_, hMag1, hMag128, hCoeffRat⟩ :=
            (hPackLcQ4 lc_full pkLc hPkLc).2.2.1 mF pos cn cd hMemFull
          unfold khAttachHorizResLoop.lcLoop at hLcStep
          let sc := if cd = 1 then 4 else if cd = 2 then 2 else 1
          let scRaw : ℕ :=
            match Nat.beq cd 1 with
            | true => 4
            | false => match Nat.beq cd 2 with | true => 2 | false => 1
          have h_sc_eq : scRaw = sc := h_sc_pat cd
          let mag := Nat.mul cn sc
          let valStepOpt : Option (List ((ℕ × ℕ) × ℕ) × KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))) :=
            match khTrieGet2Fast vC tkey mF with
            | some bbList => some (bbList, vC)
            | none =>
                let qds := khEvalHorizTopo topoOpt mF
                match khPackQuadsByBB qds 1 (khVec16Const 0) 0 with
                | none => none
                | some (bbV, bbM) =>
                    let bbListRaw := khExtractBBVecAux 16 bbM bbV []
                    match rfBB bbListRaw with
                    | none => none
                    | some bbList =>
                        match khStrictSet2ForceOpt rfBB vC tkey mF (some bbList) with
                        | some vC' => some (bbList, vC')
                        | none => none
          change (match valStepOpt with
                  | none => none
                  | some (bbList, vC') =>
                      match khAttachHorizResLoop.lcLoop.bbAdd pos (Nat.mul cn scRaw) bbList pv pm with
                      | none => none
                      | some (pksVec', pksMask') =>
                          khAttachHorizResLoop.lcLoop tkey topoOpt rfBB lcRest pksVec' pksMask' vC') =
            some (pvOut, pmOut, vCOut) at hLcStep
          rw [h_sc_eq] at hLcStep
          cases hVS : valStepOpt with
          | none =>
              rw [hVS] at hLcStep; cases hLcStep
          | some valPair =>
              rcases valPair with ⟨bbList, vC'⟩
              rw [hVS] at hLcStep
              change (match khAttachHorizResLoop.lcLoop.bbAdd pos mag bbList pv pm with
                      | none => none
                      | some (pksVec', pksMask') =>
                          khAttachHorizResLoop.lcLoop tkey topoOpt rfBB lcRest pksVec' pksMask' vC') =
                some (pvOut, pmOut, vCOut) at hLcStep
              obtain ⟨hPkd, hCv'⟩ :=
                h_valStep mid0 mid1 topoC1 vC topoOpt mF bbList vC' hm0 hm1 hTopoEq hCv hVS
              cases hBBRun : khAttachHorizResLoop.lcLoop.bbAdd pos mag bbList pv pm with
              | none =>
                  rw [hBBRun] at hLcStep; cases hLcStep
              | some pvPm' =>
                  rcases pvPm' with ⟨pv', pm'⟩
                  rw [hBBRun] at hLcStep
                  change khAttachHorizResLoop.lcLoop tkey topoOpt rfBB lcRest pv' pm' vC' =
                    some (pvOut, pmOut, vCOut) at hLcStep
                  have hBBFast : fastBbAdd pos mag bbList pv pm = some (pv', pm') := by
                    rw [← h_bbAdd_eq_fast]; exact hBBRun
                  have hVP_raw := h_bbAdd_loop pos mag (pos, cn, cd) (qdsOf mF) bbList bbList
                    pv pm G pv' pm' hMag1 hMag128 hCoeffRat hPkd hPkd.1 (fun _ hp => hp) hVP hBBFast
                  have hVanUnlisted := (h_qsum_vanish (qdsOf mF) bbList hPkd).2
                  have hEqG1 : (fun b0 b1 m =>
                      G b0 b1 m + if (b0, b1) ∈ bbList.map Prod.fst then
                        khFracToRat (pos, cn, cd) * khfaQuadSlotSumQ (qdsOf mF) b0 b1 m else 0) =
                    (fun b0 b1 m =>
                      G b0 b1 m + khFracToRat (pos, cn, cd) * khfaQuadSlotSumQ (qdsOf mF) b0 b1 m) := by
                    funext b0 b1 m
                    by_cases hIn : (b0, b1) ∈ bbList.map Prod.fst
                    · rw [if_pos hIn]
                    · rw [if_neg hIn, hVanUnlisted b0 b1 m hIn, mul_zero]
                  rw [hEqG1] at hVP_raw
                  obtain ⟨hCvOut, hVPOut⟩ := ih pv' pm'
                    (fun b0 b1 m =>
                      G b0 b1 m + khFracToRat (pos, cn, cd) * khfaQuadSlotSumQ (qdsOf mF) b0 b1 m)
                    vC' pvOut pmOut vCOut hm0 hm1 hTopoEq hPkLc
                    (fun e he => hSubLc e (List.mem_cons_of_mem _ he)) hVP_raw hCv' hLcStep
                  refine ⟨hCvOut, ?_⟩
                  have hEqSum : (fun b0 b1 outM =>
                      (G b0 b1 outM + khFracToRat (pos, cn, cd) * khfaQuadSlotSumQ (qdsOf mF) b0 b1 outM) +
                      (lcRest.map (fun (mF', coeff') =>
                        khFracToRat coeff' * khfaQuadSlotSumQ (qdsOf mF') b0 b1 outM)).sum) =
                    (fun b0 b1 outM =>
                      G b0 b1 outM + (((mF, (pos, cn, cd)) :: lcRest).map (fun (mF', coeff') =>
                        khFracToRat coeff' * khfaQuadSlotSumQ (qdsOf mF') b0 b1 outM)).sum) := by
                    funext b0 b1 outM
                    simp only [List.map_cons, List.sum_cons]
                    exact add_assoc _ _ _
                  exact Eq.mp (congrArg (validPks pvOut pmOut) hEqSum) hVPOut
    
    let S_mask (pm : ℕ) : Finset ℕ := (Finset.range 16).filter (fun s => pm.testBit s = true)
    have h_flushBB : ∀ (sIdx tIdx : ℕ) (pksVec : KhVec16 ℕ) (pksMask : ℕ) (G_lc : ℕ → ℕ → ℕ → ℚ),
        validPks pksVec pksMask G_lc →
        let P_idx := fun (b0 b1 ns nt : ℕ) =>
          (khfaFindIdx T c win h sIdx res b0 == some ns) &&
          (khfaFindIdx T c win (h + 1) tIdx res b1 == some nt)
        let slotTerm := fun (s ns nt outM : ℕ) =>
          if P_idx (s >>> 2) (s &&& 3) ns nt then G_lc (s >>> 2) (s &&& 3) outM else 0
        ∀ (fRem pm : ℕ) (rvA : KhVec4096 (KhNatTrie ℕ)) (nsA : KhNatTrie Bool)
          (F_A : ℕ → ℕ → ℕ → ℚ) (rvOut : KhVec4096 (KhNatTrie ℕ)) (nsOut : KhNatTrie Bool),
          (∀ s : ℕ, 16 ≤ s → pm.testBit s = false) →
          (S_mask pm).card ≤ fRem →
          khfaValidRowVec rvA nsA F_A →
          khAttachHorizResLoop.flushBB iw0 iw1 sIdx tIdx pksVec fRem pm rvA nsA =
            some (rvOut, nsOut) →
          khfaValidRowVec rvOut nsOut (fun ns nt outM =>
            F_A ns nt outM + ∑ s ∈ S_mask pm, slotTerm s ns nt outM) := by
      intro sIdx tIdx pksVec pksMask G_lc hVP
      dsimp only
      let P_idx := fun (b0 b1 ns nt : ℕ) =>
        (khfaFindIdx T c win h sIdx res b0 == some ns) &&
        (khfaFindIdx T c win (h + 1) tIdx res b1 == some nt)
      let slotTerm := fun (s ns nt outM : ℕ) =>
        if P_idx (s >>> 2) (s &&& 3) ns nt then G_lc (s >>> 2) (s &&& 3) outM else 0
      intro fRem
      induction fRem with
      | zero =>
          intro pm rvA nsA F_A rvOut nsOut _ hCard0 hRV hFlush
          unfold khAttachHorizResLoop.flushBB at hFlush
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hFlush)
          have hEmp : S_mask pm = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCard0)
          have hEqF : (fun ns nt outM => F_A ns nt outM + ∑ s ∈ S_mask pm, slotTerm s ns nt outM) =
              F_A := by
            funext ns nt outM
            rw [hEmp, Finset.sum_empty, add_zero]
          rw [hEqF]
          exact hRV
      | succ fRem ih =>
          intro pm rvA nsA F_A rvOut nsOut hPmHi hCard hRV hFlush
          unfold khAttachHorizResLoop.flushBB at hFlush
          rw [hz0] at hFlush
          cases hPm0 : Nat.beq pm 0
          · rw [hPm0] at hFlush
            dsimp only at hFlush
            have hPmNe : pm ≠ 0 := fun hEq =>
              Bool.false_ne_true (hPm0.symm.trans (Nat.beq_eq.mpr hEq))
            have hExBit : ∃ m < 2 ^ 4, pm.testBit m = true := by
              by_contra hNo
              apply hPmNe
              apply Nat.eq_of_testBit_eq
              intro k
              rw [Nat.zero_testBit]
              by_cases hk : k < 16
              · cases hbk : pm.testBit k
                · rfl
                · exact absurd ⟨k, hk, hbk⟩ hNo
              · exact hPmHi k (by omega)
            let slot := khCtzBin 4 pm 0
            obtain ⟨hSlotLt, hSlotBit, _⟩ := hCtzBin 4 pm hExBit
            have hLand1 : Nat.land (Nat.shiftRight pm slot) 1 = 1 := by
              apply Nat.eq_of_testBit_eq
              intro k
              change ((pm >>> slot) &&& 1).testBit k = (1 : ℕ).testBit k
              rw [Nat.testBit_and, Nat.testBit_shiftRight]
              cases k with
              | zero =>
                  rw [Nat.add_zero, hSlotBit]
                  rfl
              | succ k' =>
                  have h1k : (1 : ℕ).testBit (k' + 1) = false :=
                    Nat.testBit_lt_two_pow
                      (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
                  rw [h1k, Bool.and_false]
            have hClearEq : Nat.sub pm (Nat.shiftLeft 1 slot) = khBitClear pm slot := by
              unfold khBitClear
              rw [hLand1]
            let pm' := khBitClear pm slot
            rw [hClearEq, (hReifyNatPing pm').1] at hFlush
            dsimp only at hFlush
            have hPm'Hi : ∀ s : ℕ, 16 ≤ s → pm'.testBit s = false := by
              intro s hs
              rw [(hBitSetClear pm slot s).2]
              split_ifs
              · rfl
              · exact hPmHi s hs
            have hNotMemPm' : slot ∉ S_mask pm' := by
              intro hMem
              have hBit' := (Finset.mem_filter.mp hMem).2
              rw [(hBitSetClear pm slot slot).2, if_pos rfl] at hBit'
              cases hBit'
            have hMaskIns : S_mask pm = insert slot (S_mask pm') := by
              ext j
              simp only [S_mask, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
              rw [(hBitSetClear pm slot j).2]
              by_cases hj : j = slot
              · rw [hj]
                have hSlotLt16 : slot < 16 := hSlotLt
                have hSlotBit' : pm.testBit slot = true := hSlotBit
                simp [hSlotLt16, hSlotBit']
              · simp [hj]
            have hCard' : (S_mask pm').card ≤ fRem := by
              rw [hMaskIns, Finset.card_insert_of_notMem hNotMemPm'] at hCard
              omega
            let pkVal := khVec16Get pksVec slot
            obtain ⟨hb0Lt, hb1Lt, hReconSlot⟩ := hSlotDivMod slot hSlotLt
            have hPkValid : IsValidQ4Word pkVal := (hVP.2.2.1 slot hSlotLt).1
            have hGlcSlot : ∀ outM : ℕ,
                G_lc (slot >>> 2) (slot &&& 3) outM = (khLaneS16 pkVal outM : ℚ) / 4 := by
              intro outM
              rw [hVP.2.2.2 (slot >>> 2) hb0Lt (slot &&& 3) hb1Lt outM, hReconSlot]
            cases hPkZ : Nat.beq pkVal z0
            · rw [hPkZ] at hFlush
              dsimp only at hFlush
              let b0 := slot >>> 2
              let b1 := slot &&& 3
              let nsRaw := khfaIwSlot iw0 sIdx b0
              let ntRaw := khfaIwSlot iw1 tIdx b1
              have hIw0Spec : nsRaw =
                  match khfaFindIdx T c win h sIdx res b0 with
                  | some nidx => nidx + 1
                  | none => 0 := (hHdr_iw h res).2.1 sIdx b0 hb0Lt
              have hIw1Spec : ntRaw =
                  match khfaFindIdx T c win (h + 1) tIdx res b1 with
                  | some nidx => nidx + 1
                  | none => 0 := (hHdr_iw (h + 1) res).2.1 tIdx b1 hb1Lt
              change (match Nat.beq nsRaw 0 || Nat.beq ntRaw 0 with
                      | true => khAttachHorizResLoop.flushBB iw0 iw1 sIdx tIdx pksVec fRem pm' rvA nsA
                      | false =>
                          match khAddEdgeRowVec rvA nsA (Nat.sub nsRaw 1) (Nat.sub ntRaw 1) pkVal with
                          | none => none
                          | some (rvA', nsA') =>
                              khAttachHorizResLoop.flushBB iw0 iw1 sIdx tIdx pksVec fRem pm' rvA' nsA') =
                     some (rvOut, nsOut) at hFlush
              cases hRaw0 : (Nat.beq nsRaw 0 || Nat.beq ntRaw 0)
              · rw [hRaw0] at hFlush
                dsimp only at hFlush
                have hNsNe0 : nsRaw ≠ 0 := by
                  intro h0; rw [Nat.beq_eq.mpr h0] at hRaw0; cases hRaw0
                have hNtNe0 : ntRaw ≠ 0 := by
                  intro h0; rw [Nat.beq_eq.mpr h0, Bool.or_true] at hRaw0; cases hRaw0
                cases hF0 : khfaFindIdx T c win h sIdx res b0 with
                | none =>
                    rw [hF0] at hIw0Spec
                    exact absurd hIw0Spec hNsNe0
                | some ns0 =>
                    rw [hF0] at hIw0Spec
                    dsimp only at hIw0Spec
                    cases hF1 : khfaFindIdx T c win (h + 1) tIdx res b1 with
                    | none =>
                        rw [hF1] at hIw1Spec
                        exact absurd hIw1Spec hNtNe0
                    | some nt0 =>
                        rw [hF1] at hIw1Spec
                        dsimp only at hIw1Spec
                        have hSubNs : Nat.sub nsRaw 1 = ns0 := by
                          rw [hIw0Spec]; rfl
                        have hSubNt : Nat.sub ntRaw 1 = nt0 := by
                          rw [hIw1Spec]; rfl
                        rw [hSubNs, hSubNt] at hFlush
                        have hNs0Lt : ns0 < 4096 := by
                          have hMemR := List.mem_of_find?_eq_some hF0
                          have hLtL := List.mem_range.mp hMemR
                          exact lt_of_lt_of_le hLtL (hHdr_iw h res).1
                        cases hAdd : khAddEdgeRowVec rvA nsA ns0 nt0 pkVal with
                        | none => rw [hAdd] at hFlush; cases hFlush
                        | some rvNs' =>
                            rcases rvNs' with ⟨rvA', nsA'⟩
                            rw [hAdd] at hFlush
                            dsimp only at hFlush
                            have hRV' := hAddEdge rvA nsA F_A ns0 nt0 pkVal rvA' nsA'
                              hRV hNs0Lt hPkValid hAdd
                            have hPCond : ∀ ns nt : ℕ,
                                P_idx (slot >>> 2) (slot &&& 3) ns nt =
                                  ((some ns0 == some ns) && (some nt0 == some nt)) := by
                              intro ns nt
                              change ((khfaFindIdx T c win h sIdx res b0 == some ns) &&
                                (khfaFindIdx T c win (h + 1) tIdx res b1 == some nt)) = _
                              rw [hF0, hF1]
                            have hEqSlot : (fun ns nt outM =>
                                F_A ns nt outM +
                                  if ns = ns0 ∧ nt = nt0 then (khLaneS16 pkVal outM : ℚ) / 4 else 0) =
                              (fun ns nt outM => F_A ns nt outM + slotTerm slot ns nt outM) := by
                              funext ns nt outM
                              congr 1
                              change (if ns = ns0 ∧ nt = nt0 then
                                  (khLaneS16 pkVal outM : ℚ) / 4 else 0) =
                                (if P_idx (slot >>> 2) (slot &&& 3) ns nt = true then
                                  G_lc (slot >>> 2) (slot &&& 3) outM else 0)
                              by_cases hEqIdx : ns = ns0 ∧ nt = nt0
                              · rcases hEqIdx with ⟨hEqNs, hEqNt⟩
                                have hPT : P_idx (slot >>> 2) (slot &&& 3) ns nt = true := by
                                  rw [hPCond, hEqNs, hEqNt]
                                  simp
                                rw [if_pos ⟨hEqNs, hEqNt⟩, if_pos hPT, hGlcSlot outM]
                              · have hPF : ¬(P_idx (slot >>> 2) (slot &&& 3) ns nt = true) := by
                                  rw [hPCond]
                                  intro hBT
                                  have ⟨hB1, hB2⟩ := (Bool.and_eq_true _ _).mp hBT
                                  have h1 : ns0 = ns := Option.some.inj (beq_iff_eq.mp hB1)
                                  have h2 : nt0 = nt := Option.some.inj (beq_iff_eq.mp hB2)
                                  exact hEqIdx ⟨h1.symm, h2.symm⟩
                                rw [if_neg hEqIdx, if_neg hPF]
                            rw [hEqSlot] at hRV'
                            have hIH := ih pm' rvA' nsA'
                              (fun ns nt outM => F_A ns nt outM + slotTerm slot ns nt outM)
                              rvOut nsOut hPm'Hi hCard' hRV' hFlush
                            have hEqIns : (fun ns nt outM =>
                                (F_A ns nt outM + slotTerm slot ns nt outM) +
                                  ∑ s ∈ S_mask pm', slotTerm s ns nt outM) =
                              (fun ns nt outM =>
                                F_A ns nt outM + ∑ s ∈ S_mask pm, slotTerm s ns nt outM) := by
                              funext ns nt outM
                              rw [hMaskIns, Finset.sum_insert hNotMemPm', add_assoc]
                            rw [← hEqIns]
                            exact hIH
              · rw [hRaw0] at hFlush
                dsimp only at hFlush
                have hSlotZero : ∀ ns nt outM : ℕ, slotTerm slot ns nt outM = 0 := by
                  intro ns nt outM
                  have hPNotTrue : ¬(P_idx (slot >>> 2) (slot &&& 3) ns nt = true) := by
                    have hPFalse : P_idx (slot >>> 2) (slot &&& 3) ns nt = false := by
                      change ((khfaFindIdx T c win h sIdx res b0 == some ns) &&
                        (khfaFindIdx T c win (h + 1) tIdx res b1 == some nt)) = false
                      cases hB0 : Nat.beq nsRaw 0
                      · rw [hB0, Bool.false_or] at hRaw0
                        have hNt0 : ntRaw = 0 := Nat.beq_eq.mp hRaw0
                        cases hF1 : khfaFindIdx T c win (h + 1) tIdx res b1 with
                        | none => rw [hNoneBeq nt, Bool.and_false]
                        | some n1 =>
                            have hSp : ntRaw =
                                match khfaFindIdx T c win (h + 1) tIdx res b1 with
                                | some nidx => nidx + 1
                                | none => 0 := (hHdr_iw (h + 1) res).2.1 tIdx b1 hb1Lt
                            rw [hNt0, hF1] at hSp
                            exact absurd hSp.symm (Nat.succ_ne_zero n1)
                      · have hNs0 : nsRaw = 0 := Nat.beq_eq.mp hB0
                        cases hF0 : khfaFindIdx T c win h sIdx res b0 with
                        | none => rfl
                        | some n0 =>
                            have hSp : nsRaw =
                                match khfaFindIdx T c win h sIdx res b0 with
                                | some nidx => nidx + 1
                                | none => 0 := (hHdr_iw h res).2.1 sIdx b0 hb0Lt
                            rw [hNs0, hF0] at hSp
                            exact absurd hSp.symm (Nat.succ_ne_zero n0)
                    rw [hPFalse]
                    exact Bool.false_ne_true
                  change (if P_idx (slot >>> 2) (slot &&& 3) ns nt = true then
                    G_lc (slot >>> 2) (slot &&& 3) outM else 0) = 0
                  exact if_neg hPNotTrue
                have hIH := ih pm' rvA nsA F_A rvOut nsOut hPm'Hi hCard' hRV hFlush
                have hEqIns : (fun ns nt outM =>
                    F_A ns nt outM + ∑ s ∈ S_mask pm', slotTerm s ns nt outM) =
                  (fun ns nt outM =>
                    F_A ns nt outM + ∑ s ∈ S_mask pm, slotTerm s ns nt outM) := by
                  funext ns nt outM
                  rw [hMaskIns, Finset.sum_insert hNotMemPm', hSlotZero ns nt outM, zero_add]
                rw [← hEqIns]
                exact hIH
            · rw [hPkZ] at hFlush
              dsimp only at hFlush
              have hPkEqZ : pkVal = khZeroLc64 := (Nat.beq_eq.mp hPkZ).trans hz0.symm
              have hSlotZero : ∀ ns nt outM : ℕ, slotTerm slot ns nt outM = 0 := by
                intro ns nt outM
                dsimp only [slotTerm]
                rw [hGlcSlot outM, hPkEqZ, hLaneZero outM]
                simp
              have hIH := ih pm' rvA nsA F_A rvOut nsOut hPm'Hi hCard' hRV hFlush
              have hEqIns : (fun ns nt outM =>
                  F_A ns nt outM + ∑ s ∈ S_mask pm', slotTerm s ns nt outM) =
                (fun ns nt outM =>
                  F_A ns nt outM + ∑ s ∈ S_mask pm, slotTerm s ns nt outM) := by
                funext ns nt outM
                rw [hMaskIns, Finset.sum_insert hNotMemPm', hSlotZero ns nt outM, zero_add]
              rw [← hEqIns]
              exact hIH
          · rw [hPm0] at hFlush
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hFlush)
            have hPmEq0 : pm = 0 := Nat.beq_eq.mp hPm0
            have hEmp : S_mask pm = ∅ := by
              rw [hPmEq0, Finset.eq_empty_iff_forall_notMem]
              intro x hx
              have hb := (Finset.mem_filter.mp hx).2
              rw [Nat.zero_testBit] at hb
              cases hb
            have hEqF : (fun ns nt outM => F_A ns nt outM + ∑ s ∈ S_mask pm, slotTerm s ns nt outM) =
                F_A := by
              funext ns nt outM
              rw [hEmp, Finset.sum_empty, add_zero]
            rw [hEqF]
            exact hRV
    
    suffices hDiffInd : ∀ (diff_list : List ((ℕ × ℕ) × KhCobLinComb))
        (rv : KhVec4096 (KhNatTrie ℕ)) (actNs : KhNatTrie Bool) (F : ℕ → ℕ → ℕ → ℚ)
        (topoC : KhNatTrie (Option (List KhHorizCompDesc)))
        (valC : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))))
        (rv' : KhVec4096 (KhNatTrie ℕ)) (actNs' : KhNatTrie Bool)
        (topoC' : KhNatTrie (Option (List KhHorizCompDesc)))
        (valC' : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))),
        khfaValidRowVec rv actNs F →
        khfaValidCaches hdr (topoC, valC, sadC) →
        khAttachHorizResLoop hdr res h m0.1 m1.1 iw0 iw1 m0.2 m1.2
          diff_list rv actNs topoC valC = some (rv', actNs', topoC', valC') →
        khfaValidCaches hdr (topoC', valC', sadC) ∧
        khfaValidRowVec rv' actNs' (fun ns nt outM =>
          F ns nt outM + (diff_list.map (fun ((sIdx, tIdx), lc) =>
            khfaHorizEdgeContribQ T c win res h sIdx tIdx lc ns nt outM)).sum) from
      hDiffInd (khGetDiff T h) rvInit actNsInit FInit topoCInit valCInit
        rvFinal actNsFinal topoCFinal valCFinal hRVInit hCInit hLoopInit
    intro diff_list
    induction diff_list with
    | nil =>
        intro rv actNs F topoC valC rv' actNs' topoC' valC' hRV hC hLoop
        unfold khAttachHorizResLoop at hLoop
        obtain ⟨rfl, hR1⟩ := Prod.mk.inj (Option.some.inj hLoop)
        obtain ⟨rfl, hR2⟩ := Prod.mk.inj hR1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hR2
        refine ⟨hC, ?_⟩
        simp only [List.map_nil, List.sum_nil]
        have hEqF : (fun ns nt outM => F ns nt outM + 0) = F := by
          funext ns nt outM; exact add_zero _
        rw [hEqF]
        exact hRV
    | cons edge rest ih =>
        rcases edge with ⟨⟨sIdx, tIdx⟩, lc⟩
        intro rv actNs F topoC valC rv' actNs' topoC' valC' hRV hC hLoop
        unfold khAttachHorizResLoop at hLoop
        rw [hz0] at hLoop
        cases hBle : (Nat.ble (Nat.add sIdx 1) m0.1 && Nat.ble (Nat.add tIdx 1) m1.1)
        · rw [hBle] at hLoop; cases hLoop
        · rw [hBle] at hLoop
          dsimp only at hLoop
          have ⟨hBleS, hBleT⟩ := (Bool.and_eq_true _ _).mp hBle
          have hsLt : sIdx < m0.1 := by
            rw [Nat.ble_eq] at hBleS
            change sIdx + 1 ≤ m0.1 at hBleS
            omega
          have htLt : tIdx < m1.1 := by
            rw [Nat.ble_eq] at hBleT
            change tIdx + 1 ≤ m1.1 at hBleT
            omega
          cases hPkLc : khPackLcQ4 lc with
          | none => rw [hPkLc] at hLoop; cases hLoop
          | some pkLc =>
              rw [hPkLc] at hLoop
              dsimp only at hLoop
              let mid0 : ℕ := khLaneU16 m0.2 sIdx
              let mid1 : ℕ := khLaneU16 m1.2 tIdx
              obtain ⟨hmid0_nMs, hM0_get⟩ := (hHdr_mid h).2.2 sIdx hsLt
              obtain ⟨hmid1_nMs, hM1_get⟩ := (hHdr_mid (h + 1)).2.2 tIdx htLt
              have hm0_256 : mid0 < 256 := lt_of_lt_of_le hmid0_nMs hHdr_nMs
              have hm1_256 : mid1 < 256 := lt_of_lt_of_le hmid1_nMs hHdr_nMs
              let tkey := khfaTKey mid0 mid1 res
              let M0 := khVec256Get hdr.mVec mid0
              let M1 := khVec256Get hdr.mVec mid1
              let sm0 := if res then (khVec256Get hdr.smVec mid0).2 else (khVec256Get hdr.smVec mid0).1
              let sm1 := if res then (khVec256Get hdr.smVec mid1).2 else (khVec256Get hdr.smVec mid1).1
              let tp_ref := khBuildHorizTopo hdr.bPrev (khCyclesOfMatchingsFast M0 M1)
                (khCyclesOfMatchingsFast sm0.mNew sm1.mNew) sm0 sm1 res res
              change (let topoStepOpt : Option (Option (List KhHorizCompDesc) ×
                        KhNatTrie (Option (List KhHorizCompDesc))) :=
                        match khTrieGetFast topoC
                          (Nat.lor (Nat.shiftLeft mid0 9) (Nat.lor (Nat.shiftLeft mid1 1)
                            (match res with | true => 1 | false => 0))) with
                        | some tp => some (tp, topoC)
                        | none =>
                            let c01 := khCyclesOfMatchingsFast M0 M1
                            let cOut := khCyclesOfMatchingsFast
                              (match res with
                               | false => (khVec256Get hdr.smVec mid0).1
                               | true => (khVec256Get hdr.smVec mid0).2).mNew
                              (match res with
                               | false => (khVec256Get hdr.smVec mid1).1
                               | true => (khVec256Get hdr.smVec mid1).2).mNew
                            let tp := khBuildHorizTopo hdr.bPrev c01 cOut
                              (match res with
                               | false => (khVec256Get hdr.smVec mid0).1
                               | true => (khVec256Get hdr.smVec mid0).2)
                              (match res with
                               | false => (khVec256Get hdr.smVec mid1).1
                               | true => (khVec256Get hdr.smVec mid1).2) res res
                            match khStrictSetForceOpt rfTopo topoC
                              (Nat.lor (Nat.shiftLeft mid0 9) (Nat.lor (Nat.shiftLeft mid1 1)
                                (match res with | true => 1 | false => 0))) (some tp) with
                            | some tc' => some (tp, tc')
                            | none => none
                      match topoStepOpt with
                      | none => none
                      | some (topoOpt, topoC1) =>
                          match khAttachHorizResLoop.lcLoop
                            (Nat.lor (Nat.shiftLeft mid0 9) (Nat.lor (Nat.shiftLeft mid1 1)
                              (match res with | true => 1 | false => 0)))
                            topoOpt rfBB lc (khVec16Const z0) 0 valC with
                          | none => none
                          | some (pksVec, pksMask, valC1) =>
                              match khAttachHorizResLoop.flushBB iw0 iw1 sIdx tIdx pksVec
                                16 pksMask rv actNs with
                              | none => none
                              | some (rvMid, actNsMid) =>
                                  khAttachHorizResLoop hdr res h m0.1 m1.1 iw0 iw1 m0.2 m1.2
                                    rest rvMid actNsMid topoC1 valC1) =
                    some (rv', actNs', topoC', valC') at hLoop
              rw [h_tkey_pat mid0 mid1 res,
                  h_sm_pat (khVec256Get hdr.smVec mid0) res,
                  h_sm_pat (khVec256Get hdr.smVec mid1) res,
                  hGetFast topoC tkey] at hLoop
              dsimp only at hLoop
              have hTopoStep : ∀ topoOpt topoC1,
                  (match khTrieGet topoC tkey with
                   | some tp => some (tp, topoC)
                   | none =>
                       match khStrictSetForceOpt rfTopo topoC tkey (some tp_ref) with
                       | some tc' => some (tp_ref, tc')
                       | none => none) = some (topoOpt, topoC1) →
                  topoOpt = tp_ref ∧ khfaValidCaches hdr (topoC1, valC, sadC) := by
                intro topoOpt topoC1 hTS
                cases hGT : khTrieGet topoC tkey with
                | some tp =>
                    rw [hGT] at hTS
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hTS)
                    exact ⟨hC.2.2.2.1 mid0 hm0_256 mid1 hm1_256 res tp hGT, hC⟩
                | none =>
                    rw [hGT, (hStrictSet rfTopo h_rfTopo topoC tkey (some tp_ref)).1] at hTS
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hTS)
                    refine ⟨rfl, hTrieSet_canon topoC tkey (some tp_ref) hC.1,
                      hC.2.1, hC.2.2.1, ?_, hC.2.2.2.2.1, hC.2.2.2.2.2⟩
                    intro mid0' hm0' mid1' hm1' res' tp' hGetT'
                    rw [hTrieGet_set] at hGetT'
                    by_cases hKEq : khfaTKey mid0' mid1' res' = tkey
                    · rw [if_pos hKEq] at hGetT'
                      have hTpEq : tp_ref = tp' := Option.some.inj hGetT'
                      obtain ⟨hEqM0, hEqM1, hEqR⟩ := h_tkey_inj hm1' hm1_256 hKEq
                      subst hEqM0; subst hEqM1; subst hEqR; subst hTpEq
                      rfl
                    · rw [if_neg hKEq] at hGetT'
                      exact hC.2.2.2.1 mid0' hm0' mid1' hm1' res' tp' hGetT'
              cases hTS :
                (match khTrieGet topoC tkey with
                 | some tp => some (tp, topoC)
                 | none =>
                     match khStrictSetForceOpt rfTopo topoC tkey (some tp_ref) with
                     | some tc' => some (tp_ref, tc')
                     | none => none) with
              | none => rw [hTS] at hLoop; cases hLoop
              | some topoPair =>
                  rcases topoPair with ⟨topoOpt, topoC1⟩
                  rw [hTS] at hLoop
                  dsimp only at hLoop
                  obtain ⟨hTopoEq, hC1⟩ := hTopoStep topoOpt topoC1 hTS
                  cases hLc : khAttachHorizResLoop.lcLoop tkey topoOpt rfBB lc
                      (khVec16Const z0) 0 valC with
                  | none => rw [hLc] at hLoop; cases hLoop
                  | some lcOut =>
                      rcases lcOut with ⟨pksVec, pksMask, valC1⟩
                      rw [hLc] at hLoop
                      dsimp only at hLoop
                      let qdsOf := fun mF => khHorizDeloopAllBits hdr.bPrev
                        (khCyclesOfMatchings M0 M1) (khCyclesOfMatchings sm0.mNew sm1.mNew)
                        sm0 sm1 mF res res
                      let G_lc : ℕ → ℕ → ℕ → ℚ := fun b0 b1 outM =>
                        (lc.map (fun (mF, coeff) =>
                          khFracToRat coeff * khfaQuadSlotSumQ (qdsOf mF) b0 b1 outM)).sum
                      obtain ⟨hC2, hVP_raw⟩ := h_lcLoop mid0 mid1 topoOpt topoC1 lc lc pkLc
                        (khVec16Const z0) 0 (fun _ _ _ => 0) valC pksVec pksMask valC1
                        hm0_256 hm1_256 hTopoEq hPkLc (fun _ he => he) h_validPks_init hC1 hLc
                      have hEqGlc : (fun b0 b1 outM => (0 : ℚ) + G_lc b0 b1 outM) = G_lc := by
                        funext b0 b1 outM; exact zero_add _
                      rw [hEqGlc] at hVP_raw
                      cases hFl : khAttachHorizResLoop.flushBB iw0 iw1 sIdx tIdx pksVec
                          16 pksMask rv actNs with
                      | none => rw [hFl] at hLoop; cases hLoop
                      | some flOut =>
                          rcases flOut with ⟨rvMid, actNsMid⟩
                          rw [hFl] at hLoop
                          dsimp only at hLoop
                          have hCard16 : (S_mask pksMask).card ≤ 16 := by
                            calc (S_mask pksMask).card
                                ≤ (Finset.range 16).card :=
                                  Finset.card_le_card (Finset.filter_subset _ _)
                              _ = 16 := Finset.card_range 16
                          have hRVMid := h_flushBB sIdx tIdx pksVec pksMask G_lc hVP_raw
                            16 pksMask rv actNs F rvMid actNsMid hVP_raw.1 hCard16 hRV hFl
                          
                          let P_idx := fun (b0 b1 ns nt : ℕ) =>
                            (khfaFindIdx T c win h sIdx res b0 == some ns) &&
                            (khfaFindIdx T c win (h + 1) tIdx res b1 == some nt)
                          have hP_out : ∀ ns nt b0 b1 : ℕ,
                              (4 ≤ b0 ∨ 4 ≤ b1) → P_idx b0 b1 ns nt = false := by
                            intro ns nt b0 b1 hBds
                            dsimp only [P_idx]
                            rcases hBds with hb0 | hb1
                            · rw [(hHdr_iw h res).2.2 sIdx b0 hb0]
                              rfl
                            · rw [(hHdr_iw (h + 1) res).2.2 tIdx b1 hb1, hNoneBeq nt, Bool.and_false]
                          have hSumExch : ∀ (xs : KhCobLinComb) (ns nt outM : ℕ),
                              (∑ s ∈ Finset.range 16,
                                if P_idx (s >>> 2) (s &&& 3) ns nt then
                                  (xs.map (fun (mF, coeff) =>
                                    khFracToRat coeff *
                                      khfaQuadSlotSumQ (qdsOf mF) (s >>> 2) (s &&& 3) outM)).sum
                                else 0) =
                              (xs.map (fun (mF, coeff) =>
                                ∑ s ∈ Finset.range 16,
                                  if P_idx (s >>> 2) (s &&& 3) ns nt then
                                    khFracToRat coeff *
                                      khfaQuadSlotSumQ (qdsOf mF) (s >>> 2) (s &&& 3) outM
                                  else 0)).sum := by
                            intro xs ns nt outM
                            induction xs with
                            | nil =>
                                simp only [List.map_nil, List.sum_nil, ite_self]
                                exact Finset.sum_eq_zero (fun _ _ => rfl)
                            | cons xhd xtl xih =>
                                rcases xhd with ⟨mF, coeff⟩
                                simp only [List.map_cons, List.sum_cons]
                                rw [← xih, ← Finset.sum_add_distrib]
                                refine Finset.sum_congr rfl (fun s _ => ?_)
                                by_cases hP : P_idx (s >>> 2) (s &&& 3) ns nt = true
                                · rw [if_pos hP, if_pos hP, if_pos hP]
                                · rw [if_neg hP, if_neg hP, if_neg hP, add_zero]
                          have hSm0Eq : sm0 = khSmoothCrossing T.frontier M0 c res := by
                            obtain ⟨hM0All, hSm0All, _⟩ := hHdr_mSm mid0 hmid0_nMs
                            dsimp only [sm0, M0]
                            rw [hSm0All, hM0All]
                            cases res <;> rfl
                          have hSm1Eq : sm1 = khSmoothCrossing T.frontier M1 c res := by
                            obtain ⟨hM1All, hSm1All, _⟩ := hHdr_mSm mid1 hmid1_nMs
                            dsimp only [sm1, M1]
                            rw [hSm1All, hM1All]
                            cases res <;> rfl
                          have hM0_eq : M0 = ((khGetObjs T h).getD sIdx ([], 0)).1 := hM0_get
                          have hM1_eq : M1 = ((khGetObjs T (h + 1)).getD tIdx ([], 0)).1 := hM1_get
                          have hQdsEq : ∀ mF : ℕ, qdsOf mF =
                              khHorizDeloopAllBits T.frontier
                                (khCyclesOfMatchings
                                  ((khGetObjs T h).getD sIdx ([], 0)).1
                                  ((khGetObjs T (h + 1)).getD tIdx ([], 0)).1)
                                (khCyclesOfMatchings
                                  (khSmoothCrossing T.frontier ((khGetObjs T h).getD sIdx ([], 0)).1 c res).mNew
                                  (khSmoothCrossing T.frontier ((khGetObjs T (h + 1)).getD tIdx ([], 0)).1 c res).mNew)
                                (khSmoothCrossing T.frontier ((khGetObjs T h).getD sIdx ([], 0)).1 c res)
                                (khSmoothCrossing T.frontier ((khGetObjs T (h + 1)).getD tIdx ([], 0)).1 c res)
                                mF res res := by
                            intro mF
                            dsimp only [qdsOf]
                            rw [hHdr_bPrev, hSm0Eq, hSm1Eq, hM0_eq, hM1_eq]
                          have hFlushEqContrib : ∀ ns nt outM : ℕ,
                              (∑ s ∈ S_mask pksMask,
                                if P_idx (s >>> 2) (s &&& 3) ns nt then
                                  G_lc (s >>> 2) (s &&& 3) outM else 0) =
                              khfaHorizEdgeContribQ T c win res h sIdx tIdx lc ns nt outM := by
                            intro ns nt outM
                            have hSubSum :
                                (∑ s ∈ S_mask pksMask,
                                  if P_idx (s >>> 2) (s &&& 3) ns nt then
                                    G_lc (s >>> 2) (s &&& 3) outM else 0) =
                                (∑ s ∈ Finset.range 16,
                                  if P_idx (s >>> 2) (s &&& 3) ns nt then
                                    G_lc (s >>> 2) (s &&& 3) outM else 0) := by
                              apply Finset.sum_subset (Finset.filter_subset _ _)
                              intro s hsR hsNot
                              have hsLt16 : s < 16 := Finset.mem_range.mp hsR
                              have hsBitF : pksMask.testBit s = false :=
                                Bool.eq_false_iff.mpr (fun hT =>
                                  hsNot (Finset.mem_filter.mpr ⟨hsR, hT⟩))
                              have hPkZ : khVec16Get pksVec s = khZeroLc64 :=
                                (hVP_raw.2.2.1 s hsLt16).2 hsBitF
                              obtain ⟨hb0, hb1, hRec⟩ := hSlotDivMod s hsLt16
                              have hG0 : G_lc (s >>> 2) (s &&& 3) outM = 0 := by
                                rw [hVP_raw.2.2.2 (s >>> 2) hb0 (s &&& 3) hb1 outM,
                                    hRec, hPkZ, hLaneZero outM]
                                simp
                              rw [hG0, ite_self]
                            rw [hSubSum]
                            dsimp only [G_lc]
                            rw [hSumExch lc ns nt outM]
                            unfold khfaHorizEdgeContribQ
                            dsimp only
                            apply congrArg List.sum
                            apply List.map_congr_left
                            rintro ⟨mF, coeff⟩ _
                            dsimp only
                            rw [← hQuadPart (qdsOf mF) (fun b0 b1 => P_idx b0 b1 ns nt)
                                  (khFracToRat coeff) outM (hP_out ns nt),
                                hQdsEq mF]
                          have hEqFMid : (fun ns nt outM =>
                              F ns nt outM + ∑ s ∈ S_mask pksMask,
                                if P_idx (s >>> 2) (s &&& 3) ns nt then
                                  G_lc (s >>> 2) (s &&& 3) outM else 0) =
                            (fun ns nt outM =>
                              F ns nt outM +
                                khfaHorizEdgeContribQ T c win res h sIdx tIdx lc ns nt outM) := by
                            funext ns nt outM
                            rw [hFlushEqContrib ns nt outM]
                          rw [hEqFMid] at hRVMid
                          obtain ⟨hCFinal, hRVFinal⟩ := ih rvMid actNsMid
                            (fun ns nt outM =>
                              F ns nt outM +
                                khfaHorizEdgeContribQ T c win res h sIdx tIdx lc ns nt outM)
                            topoC1 valC1 rv' actNs' topoC' valC' hRVMid hC2 hLoop
                          refine ⟨hCFinal, ?_⟩
                          have hEqFTot : (fun ns nt outM =>
                              (F ns nt outM +
                                khfaHorizEdgeContribQ T c win res h sIdx tIdx lc ns nt outM) +
                              (rest.map (fun ((sIdx', tIdx'), lc') =>
                                khfaHorizEdgeContribQ T c win res h sIdx' tIdx' lc' ns nt outM)).sum) =
                            (fun ns nt outM =>
                              F ns nt outM +
                              ((((sIdx, tIdx), lc) :: rest).map (fun ((sIdx', tIdx'), lc') =>
                                khfaHorizEdgeContribQ T c win res h sIdx' tIdx' lc' ns nt outM)).sum) := by
                            funext ns nt outM
                            simp only [List.map_cons, List.sum_cons]
                            exact add_assoc _ _ _
                          rw [← hEqFTot]
                          exact hRVFinal


theorem khfa_saddle_loop_spec : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec →
      khfaRowVecStepSpec → khfaBBPackLaw →
      ∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) (hdr : KhAttachHeader5),
        khfaValidHeader5 T c win hdr →
        ∀ (h : ℤ),
          let p := (khTrieGet hdr.idxWordsTrie (khEncodeInt h)).getD (0, 0)
          let m := (khTrieGet hdr.midWordsTrie (khEncodeInt h)).getD (0, 0)
          ((p.1 = 0 ∨ p.2 = 0) → ∀ ns nt outM : ℕ, khfaSaddleDegQ T c win h ns nt outM = 0) ∧
          (∀ (rv : KhVec4096 (KhNatTrie ℕ)) (actNs : KhNatTrie Bool) (F : ℕ → ℕ → ℕ → ℚ)
             (topoC : KhNatTrie (Option (List KhHorizCompDesc)))
             (valC : KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))))
             (sadC : KhNatTrie (List ((ℕ × ℕ) × ℕ)))
             (rv' : KhVec4096 (KhNatTrie ℕ)) (actNs' : KhNatTrie Bool)
             (sadC' : KhNatTrie (List ((ℕ × ℕ) × ℕ))),
            khfaValidRowVec rv actNs F →
            khfaValidCaches hdr (topoC, valC, sadC) →
            khAttachSaddleLoop hdr (khIntEven h) p.1 p.2 m.2 m.1 0 rv actNs sadC =
              some (rv', actNs', sadC') →
            khfaValidCaches hdr (topoC, valC, sadC') ∧
            khfaValidRowVec rv' actNs' (fun ns nt outM =>
              F ns nt outM + khfaSaddleDegQ T c win h ns nt outM)) :=
by
  intro hTF hData hPrim hStepSpec hBB T c win hdr hHdr h p m
  rcases hTF with ⟨_, hCanonSet, _, _, hTrieGetSet, _⟩
  rcases hData with ⟨_, hRNatPing, _, _, _, _, _, _, _, _, _, hRListSpec, hRPair,
    _, _, _, _, _, _, _, hGetFast, _, _, hStrictSet, _, _, _, _, _, _, _, _,
    hZeroEq, _, _, hWordU16, hWordS16, _⟩
  rcases hPrim with ⟨_, _, _, _, _, _, _, _, hCycFast, hTopoEq, _⟩
  rcases hStepSpec with ⟨_, hAddEdge, hZeroIw, hPart16⟩
  have hHdrCopy := hHdr
  rcases hHdrCopy with ⟨hBPrev, _, _, _, _, hNMsLe, hMidSpec, hMwSpec, hIwSpec, _⟩
  have hMwH : m.1 = (khGetObjs T h).length ∧ m.1 ≤ 4096 ∧
      ∀ idx < m.1, khLaneU16 m.2 idx < hdr.nMs ∧
        khVec256Get hdr.mVec (khLaneU16 m.2 idx) = ((khGetObjs T h).getD idx ([], 0)).1 :=
    hMwSpec h
  rcases hMwH with ⟨hm1_len, _, hMwIdx⟩
  have hIwF : (khfaDegDescs T c win (h + khfaH0 c)).length ≤ 4096 ∧
      (∀ (idx b : ℕ), b < 4 →
        khfaIwSlot p.1 idx b =
          match khfaFindIdx T c win h idx false b with
          | some nidx => nidx + 1
          | none => 0) ∧
      (∀ (idx b : ℕ), 4 ≤ b → khfaFindIdx T c win h idx false b = none) :=
    hIwSpec h false
  rcases hIwF with ⟨hDescF_le, hIwF_lt4, hIwF_ge4⟩
  have hIwT : (khfaDegDescs T c win (h + khfaH1 c)).length ≤ 4096 ∧
      (∀ (idx b : ℕ), b < 4 →
        khfaIwSlot p.2 idx b =
          match khfaFindIdx T c win h idx true b with
          | some nidx => nidx + 1
          | none => 0) ∧
      (∀ (idx b : ℕ), 4 ≤ b → khfaFindIdx T c win h idx true b = none) :=
    hIwSpec h true
  rcases hIwT with ⟨_, hIwT_lt4, hIwT_ge4⟩
  refine ⟨?_, ?_⟩
  · intro hp ns nt outM
    have hObjZero : ∀ idx : ℕ, khfaSaddleObjContribQ T c win h idx ns nt outM = 0 := by
      intro idx
      unfold khfaSaddleObjContribQ
      dsimp only
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨⟨b0, b1, m', wt⟩, _, rfl⟩
      rcases hp with hp1 | hp2
      · have hNone : khfaFindIdx T c win h idx false b0 = none :=
          hZeroIw T c win hdr hHdr h false hp1 idx b0
        simp [hNone]
      · have hNone : khfaFindIdx T c win h idx true b1 = none :=
          hZeroIw T c win hdr hHdr h true hp2 idx b1
        simp [hNone]
    unfold khfaSaddleDegQ
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨idx, _, rfl⟩
    exact hObjZero idx
  · intro rv0 actNs0 F0 topoC valC sadC0 rv_final actNs_final sadC_final hRv0 hC0 hLoop0
    have hRNat : ∀ n : ℕ, khReifyNat n = some n := fun n => (hRNatPing n).1
    have hPing : ∀ n : ℕ, khPingBigNat n = some n := fun n => (hRNatPing n).2
    have hRPairNat : ∀ q : ℕ × ℕ, khReifyPair khReifyNat khReifyNat q = some q :=
      hRPair khReifyNat khReifyNat hRNat hRNat
    have hRQuad : ∀ q : (ℕ × ℕ) × ℕ,
        khReifyPair (khReifyPair khReifyNat khReifyNat) khPingBigNat q = some q :=
      hRPair _ khPingBigNat hRPairNat hPing
    have hRfBB : ∀ xs : List ((ℕ × ℕ) × ℕ),
        khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) khPingBigNat) xs = some xs :=
      (hRListSpec _ hRQuad).2.2.2
    have hSetBB : ∀ (t : KhNatTrie (List ((ℕ × ℕ) × ℕ))) (k : ℕ)
        (val : Option (List ((ℕ × ℕ) × ℕ))),
        khStrictSetForceOpt
          (khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) khPingBigNat)) t k val =
          some (khTrieSet t k val) :=
      fun t k val => (hStrictSet _ hRfBB t k val).1
    have hSlotPack : ∀ b0 < 4, ∀ b1 < 4,
        4 * b0 + b1 < 16 ∧ (4 * b0 + b1) >>> 2 = b0 ∧ (4 * b0 + b1) &&& 3 = b1 := by
      intro b0 hb0 b1 hb1
      interval_cases b0 <;> interval_cases b1 <;> decide
    have hSlotUnpack : ∀ s < 16,
        s >>> 2 < 4 ∧ s &&& 3 < 4 ∧ 4 * (s >>> 2) + (s &&& 3) = s := by
      intro s hs
      interval_cases s <;> decide
    have hNodupSum : ∀ (term : ℕ → ℕ → ℚ) (xs : List (ℕ × ℕ)),
        xs.Nodup → (∀ ab ∈ xs, ab.1 < 4 ∧ ab.2 < 4) →
        (xs.map (fun ab => term ab.1 ab.2)).sum =
          ∑ s ∈ (Finset.range 16).filter (fun s => (s >>> 2, s &&& 3) ∈ xs),
            term (s >>> 2) (s &&& 3) := by
      intro term xs hNd hBounds
      induction xs with
      | nil =>
        simp
      | cons ab rest ih =>
        rcases ab with ⟨b0, b1⟩
        rw [List.nodup_cons] at hNd
        rcases hNd with ⟨hNotMem, hNdRest⟩
        have hb01 : b0 < 4 ∧ b1 < 4 := hBounds (b0, b1) (by simp)
        rcases hb01 with ⟨hb0, hb1⟩
        have hBoundsRest : ∀ ab ∈ rest, ab.1 < 4 ∧ ab.2 < 4 :=
          fun ab hab => hBounds ab (by simp [hab])
        rcases hSlotPack b0 hb0 b1 hb1 with ⟨hs0_lt, hs0_shr, hs0_and⟩
        have hFilterEq :
            (Finset.range 16).filter (fun s => (s >>> 2, s &&& 3) ∈ (b0, b1) :: rest) =
              insert (4 * b0 + b1)
                ((Finset.range 16).filter (fun s => (s >>> 2, s &&& 3) ∈ rest)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, List.mem_cons,
            Prod.mk.injEq]
          constructor
          · rintro ⟨hs_lt, ⟨h1, h2⟩ | hMem⟩
            · left
              have hEq := (hSlotUnpack s hs_lt).2.2
              rw [h1, h2] at hEq
              exact hEq.symm
            · right
              exact ⟨hs_lt, hMem⟩
          · rintro (rfl | ⟨hs_lt, hMem⟩)
            · exact ⟨hs0_lt, Or.inl ⟨hs0_shr, hs0_and⟩⟩
            · exact ⟨hs_lt, Or.inr hMem⟩
        have hNotInFilter :
            4 * b0 + b1 ∉ (Finset.range 16).filter (fun s => (s >>> 2, s &&& 3) ∈ rest) := by
          rw [Finset.mem_filter]
          rintro ⟨_, hMem⟩
          rw [hs0_shr, hs0_and] at hMem
          exact hNotMem hMem
        rw [hFilterEq, Finset.sum_insert hNotInFilter, hs0_shr, hs0_and,
          List.map_cons, List.sum_cons, ih hNdRest hBoundsRest]
    let isEvenH := khIntEven h
    let sgn : ℚ := if isEvenH then 1 else -1
    
    refine Exists.elim (⟨khZeroLc64, rfl⟩ : ∃ z0 : ℕ, khZeroLc64 = z0) (fun z0 hz0 => ?_)
    refine Exists.elim (⟨khCheckLanesIn128, rfl⟩ : ∃ chkFn : ℕ → Bool, khCheckLanesIn128 = chkFn)
      (fun chkFn hChkFn => ?_)
    have hPkLane : ∀ (qds_sad : List (ℕ × ℕ × ℕ × ℕ)) (bbList : List ((ℕ × ℕ) × ℕ)),
        khfaIsPackedQuadList qds_sad 4 bbList →
        ∀ (b0 b1 wScaled4 pkVal : ℕ), ((b0, b1), wScaled4) ∈ bbList →
        (if isEvenH then Nat.add z0 wScaled4 else Nat.sub z0 wScaled4) = pkVal →
        b0 < 4 ∧ b1 < 4 ∧ IsValidQ4Word pkVal ∧
          (∀ outM : ℕ, (khLaneS16 pkVal outM : ℚ) / 4 =
            sgn * khfaQuadSlotSumQ qds_sad b0 b1 outM) := by
      intro qds_sad bbList hPacked b0 b1 wScaled4 pkVal hMem hPkDef
      rcases hPacked with ⟨_, hPosBounds, hMemSpec, _⟩
      have hHighZero : ∀ outM : ℕ, 64 ≤ outM → khfaQuadSlotSumQ qds_sad b0 b1 outM = 0 := by
        intro outM houtM
        unfold khfaQuadSlotSumQ
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨⟨b0', b1', m'', wt⟩, hFilt, rfl⟩
        rw [List.mem_filter] at hFilt
        rcases hFilt with ⟨hqMem, hBeq⟩
        have hmEq : m'' = outM := by
          simp only [Bool.and_eq_true, Nat.beq_eq] at hBeq
          exact hBeq.2
        have hwt0 : wt = 0 := by
          by_contra hwtNe
          have hwtPos : 0 < wt := Nat.pos_of_ne_zero hwtNe
          have hLt64 : m'' < 64 := (hPosBounds (b0', b1', m'', wt) hqMem hwtPos).2.2
          omega
        simp [hwt0]
      rcases hMemSpec ((b0, b1), wScaled4) hMem with ⟨hb0, hb1, u, hu_bd, hw_eq, hu_rat⟩
      dsimp only at hb0 hb1 hw_eq hu_rat
      let f_sad : ℕ → ℤ := fun m' => if isEvenH then (u m' : ℤ) else -(u m' : ℤ)
      have hu_lt65536 : ∀ m' < 64, u m' < 65536 := by
        intro m' hm'
        have := hu_bd m' hm'
        omega
      have hf_in128 : ∀ m' < 64, -128 ≤ f_sad m' ∧ f_sad m' ≤ 127 := by
        intro m' hm'
        have := hu_bd m' hm'
        dsimp only [f_sad]
        cases hEv : isEvenH <;> simp <;> omega
      have hf_in30000 : ∀ m' < 64, -30000 ≤ f_sad m' ∧ f_sad m' ≤ 30000 := by
        intro m' hm'
        have := hf_in128 m' hm'
        omega
      have hw_z : (wScaled4 : ℤ) = ∑ m' ∈ Finset.range 64, (u m' : ℤ) * (2 : ℤ) ^ (16 * m') := by
        rw [hw_eq]
        exact (hWordU16 u hu_lt65536).2.2
      have hz_z : (khZeroLc64 : ℤ) =
          ∑ m' ∈ Finset.range 64, (32768 + (0 : ℤ)) * (2 : ℤ) ^ (16 * m') := by
        rw [hZeroEq]
        exact (hWordS16 (fun _ => 0) (by intro _ _; simp)).2.2.1
      rcases hWordS16 f_sad hf_in30000 with ⟨hs_lt, hs_lane, hs_z, _⟩
      have hPkEq : pkVal = khWord64OfS16 f_sad := by
        rw [← hPkDef, ← hz0]
        apply Int.ofNat_inj.mp
        by_cases hEv : isEvenH = true
        · rw [if_pos hEv]
          change ((khZeroLc64 + wScaled4 : ℕ) : ℤ) = (khWord64OfS16 f_sad : ℤ)
          rw [Nat.cast_add, hz_z, hw_z, hs_z, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun m' _ => ?_)
          dsimp only [f_sad]
          rw [if_pos hEv]
          ring
        · rw [if_neg hEv]
          change ((khZeroLc64 - wScaled4 : ℕ) : ℤ) = (khWord64OfS16 f_sad : ℤ)
          have hDiffZ : (khZeroLc64 : ℤ) - (wScaled4 : ℤ) = (khWord64OfS16 f_sad : ℤ) := by
            rw [hz_z, hw_z, hs_z, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun m' _ => ?_)
            dsimp only [f_sad]
            rw [if_neg hEv]
            ring
          have hLe : wScaled4 ≤ khZeroLc64 := by
            have hNonneg : (0 : ℤ) ≤ (khWord64OfS16 f_sad : ℤ) := Int.natCast_nonneg _
            omega
          rw [Int.ofNat_sub hLe, hDiffZ]
      have hValidPk : IsValidQ4Word pkVal := by
        rw [hPkEq]
        refine ⟨hs_lt, fun m' hm' => ?_⟩
        rw [hs_lane m' hm']
        exact hf_in128 m' hm'
      refine ⟨hb0, hb1, hValidPk, fun outM => ?_⟩
      by_cases houtM : outM < 64
      · rw [hPkEq, hs_lane outM houtM]
        have hu_r := hu_rat outM houtM
        push_cast at hu_r
        dsimp only [f_sad, sgn]
        by_cases hEv : isEvenH = true
        · rw [if_pos hEv, if_pos hEv]
          push_cast
          linarith [hu_r]
        · rw [if_neg hEv, if_neg hEv]
          push_cast
          linarith [hu_r]
      · have hGe64 : 64 ≤ outM := Nat.le_of_not_lt houtM
        have hLane0 : khLaneS16 pkVal outM = 0 := by
          unfold khLaneS16
          simp [houtM]
        rw [hLane0, hHighZero outM hGe64]
        simp
    have hOuter : ∀ (rem idx : ℕ)
        (rv : KhVec4096 (KhNatTrie ℕ)) (actNs : KhNatTrie Bool) (F : ℕ → ℕ → ℕ → ℚ)
        (sadC : KhNatTrie (List ((ℕ × ℕ) × ℕ)))
        (rv' : KhVec4096 (KhNatTrie ℕ)) (actNs' : KhNatTrie Bool)
        (sadC' : KhNatTrie (List ((ℕ × ℕ) × ℕ))),
        idx + rem = m.1 →
        khfaValidRowVec rv actNs F →
        khfaValidCaches hdr (topoC, valC, sadC) →
        khAttachSaddleLoop hdr isEvenH p.1 p.2 m.2 rem idx rv actNs sadC =
          some (rv', actNs', sadC') →
        khfaValidCaches hdr (topoC, valC, sadC') ∧
        khfaValidRowVec rv' actNs' (fun ns nt outM =>
          F ns nt outM +
            ((List.range rem).map (fun k =>
              khfaSaddleObjContribQ T c win h (idx + k) ns nt outM)).sum) := by
      intro rem
      induction rem with
      | zero =>
        intro idx rv actNs F sadC rv' actNs' sadC' _ hRv hC hLoop
        simp only [khAttachSaddleLoop] at hLoop
        injection hLoop with hEq
        rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        refine ⟨hC, ?_⟩
        have hFunEq : (fun ns nt outM =>
            F ns nt outM +
              ((List.range 0).map (fun k =>
                khfaSaddleObjContribQ T c win h (idx + k) ns nt outM)).sum) = F := by
          funext ns nt outM
          simp
        rw [hFunEq]
        exact hRv
      | succ rem ih =>
        intro idx rv actNs F sadC rv' actNs' sadC' hSum hRv hC hLoop
        have hIdxLt : idx < m.1 := by omega
        have hNextSum : (idx + 1) + rem = m.1 := by omega
        let mid := Nat.land (Nat.shiftRight m.2 (Nat.shiftLeft idx 4)) 65535
        let M := ((khGetObjs T h).getD idx ([], 0)).1
        let sm0 := khSmoothCrossing T.frontier M c false
        let sm1 := khSmoothCrossing T.frontier M c true
        let qds_sad := khHorizDeloopAllBits T.frontier (khCyclesOfMatchings M M)
          (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 0 false true
        have hMidLtN : mid < hdr.nMs := (hMwIdx idx hIdxLt).1
        have hMVec : khVec256Get hdr.mVec mid = M := (hMwIdx idx hIdxLt).2
        have hMidLt256 : mid < 256 := Nat.lt_of_lt_of_le hMidLtN hNMsLe
        have hAllEqM : (khmsAllMatchings T).getD mid [] = M :=
          (hMidSpec mid hMidLtN).1.symm.trans hMVec
        have hSmVec : khVec256Get hdr.smVec mid = (sm0, sm1) := by
          have hSmRaw := (hMidSpec mid hMidLtN).2.1
          rw [hAllEqM] at hSmRaw
          exact hSmRaw
        have hAfterSad : ∃ bbList sadC_mid,
            khfaValidCaches hdr (topoC, valC, sadC_mid) ∧
            khfaIsPackedQuadList qds_sad 4 bbList ∧
            (match khAttachSaddleLoop.addSadBB isEvenH p.1 p.2 idx bbList rv actNs,
                   khReifyNat (Nat.add idx 1) with
             | some (rv_m, actNs_m), some idx' =>
                 khAttachSaddleLoop hdr isEvenH p.1 p.2 m.2 rem idx' rv_m actNs_m sadC_mid
             | _, _ => none) = some (rv', actNs', sadC') := by
          simp only [khAttachSaddleLoop] at hLoop
          rw [hGetFast sadC mid] at hLoop
          rcases hC with ⟨hCanTopo, hCanVal, hCanSad, hTopoLaw, hValLaw, hSadLaw⟩
          cases hSadLookup : khTrieGet sadC mid with
          | some bbList0 =>
            rw [hSadLookup] at hLoop
            dsimp only at hLoop
            have hHit := hSadLaw mid bbList0 hMidLt256 hSadLookup
            dsimp only at hHit
            rw [hBPrev, hMVec, hSmVec] at hHit
            dsimp only at hHit
            exact ⟨bbList0, sadC, ⟨hCanTopo, hCanVal, hCanSad, hTopoLaw, hValLaw, hSadLaw⟩,
              hHit, hLoop⟩
          | none =>
            rw [hSadLookup] at hLoop
            dsimp only at hLoop
            rw [hSmVec, hMVec, hBPrev] at hLoop
            dsimp only at hLoop
            rw [hCycFast M M, hCycFast sm0.mNew sm1.mNew, hTopoEq] at hLoop
            cases hPack : khPackQuadsByBB qds_sad 4 (khVec16Const 0) 0 with
            | none =>
              rw [hPack] at hLoop
              dsimp only at hLoop
              nomatch hLoop
            | some bbVM =>
              rcases bbVM with ⟨bbV, bbM⟩
              rw [hPack] at hLoop
              dsimp only at hLoop
              let bbList := khExtractBBVecAux 16 bbM bbV []
              rw [hRfBB bbList] at hLoop
              dsimp only at hLoop
              rw [hSetBB sadC mid (some bbList)] at hLoop
              dsimp only at hLoop
              let sadC_mid := khTrieSet sadC mid (some bbList)
              have hPackLaw : khfaIsPackedQuadList qds_sad 4 bbList :=
                hBB qds_sad 4 bbV bbM (by decide) hPack
              have hCanSad' : IsCanonicalTrie sadC_mid :=
                hCanonSet sadC mid (some bbList) hCanSad
              have hSadLaw' : ∀ (mid' : ℕ) (bbList' : List ((ℕ × ℕ) × ℕ)),
                  mid' < 256 → khTrieGet sadC_mid mid' = some bbList' →
                  let M' := khVec256Get hdr.mVec mid'
                  let (sm0', sm1') := khVec256Get hdr.smVec mid'
                  khfaIsPackedQuadList
                    (khHorizDeloopAllBits hdr.bPrev (khCyclesOfMatchings M' M')
                      (khCyclesOfMatchings sm0'.mNew sm1'.mNew) sm0' sm1' 0 false true)
                    4 bbList' := by
                intro mid' bbList' hMid' hGet'
                rw [hTrieGetSet] at hGet'
                by_cases hEqMid : mid' = mid
                · subst hEqMid
                  simp only [↓reduceIte, Option.some.injEq] at hGet'
                  subst hGet'
                  dsimp only
                  rw [hBPrev, hMVec, hSmVec]
                  dsimp only
                  exact hPackLaw
                · simp only [hEqMid, ↓reduceIte] at hGet'
                  exact hSadLaw mid' bbList' hMid' hGet'
              exact ⟨bbList, sadC_mid,
                ⟨hCanTopo, hCanVal, hCanSad', hTopoLaw, hValLaw, hSadLaw'⟩,
                hPackLaw, hLoop⟩
        rcases hAfterSad with ⟨bbList, sadC_mid, hC_mid, hPacked, hCont⟩
        rw [hRNat (Nat.add idx 1)] at hCont
        cases hAddCall : khAttachSaddleLoop.addSadBB isEvenH p.1 p.2 idx bbList rv actNs with
        | none =>
          rw [hAddCall] at hCont
          nomatch hCont
        | some rvNs_mid =>
          rcases rvNs_mid with ⟨rv_mid, actNs_mid⟩
          rw [hAddCall] at hCont
          dsimp only at hCont
          let fastAddSadBB (ev : Bool) :
              List ((ℕ × ℕ) × ℕ) → KhVec4096 (KhNatTrie ℕ) → KhNatTrie Bool →
                Option (KhVec4096 (KhNatTrie ℕ) × KhNatTrie Bool) :=
            fun rem_bb => List.rec
              (fun r n => some (r, n))
              (fun hd _ ih_fn r n =>
                let nsRaw := Nat.land (Nat.shiftRight p.1 (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) hd.1.1) 4)) 65535
                let ntRaw := Nat.land (Nat.shiftRight p.2 (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) hd.1.2) 4)) 65535
                match Nat.beq nsRaw 0 || Nat.beq ntRaw 0 with
                | true => ih_fn r n
                | false =>
                    let pkVal := if ev then Nat.add z0 hd.2 else Nat.sub z0 hd.2
                    match chkFn pkVal with
                    | false => none
                    | true =>
                        match khAddEdgeRowVec r n (Nat.sub nsRaw 1) (Nat.sub ntRaw 1) pkVal with
                        | none => none
                        | some (r', n') => ih_fn r' n')
              rem_bb
          have h_addSadBB_eq_fast : ∀ (ev : Bool) (rem_bb : List ((ℕ × ℕ) × ℕ))
              (r : KhVec4096 (KhNatTrie ℕ)) (n : KhNatTrie Bool),
              khAttachSaddleLoop.addSadBB ev p.1 p.2 idx rem_bb r n =
                fastAddSadBB ev rem_bb r n := by
            intro ev rem_bb r n
            conv_lhs =>
              delta khAttachSaddleLoop.addSadBB
              arg 2
              whnf
            rw [hChkFn, hz0]
            revert r n
            cases ev
            · induction rem_bb with
              | nil =>
                intro r n
                rfl
              | cons hd bbRest ihEq =>
                rcases hd with ⟨⟨b0, b1⟩, wScaled4⟩
                intro r n
                let nsRaw := Nat.land (Nat.shiftRight p.1 (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) b0) 4)) 65535
                let ntRaw := Nat.land (Nat.shiftRight p.2 (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) b1) 4)) 65535
                let pkVal := Nat.sub z0 wScaled4
                change (match Nat.beq nsRaw 0 || Nat.beq ntRaw 0 with
                        | true => _
                        | false =>
                            match chkFn pkVal with
                            | false => none
                            | true =>
                                match khAddEdgeRowVec r n (Nat.sub nsRaw 1) (Nat.sub ntRaw 1) pkVal with
                                | none => none
                                | some (r', n') => _) =
                       (match Nat.beq nsRaw 0 || Nat.beq ntRaw 0 with
                        | true => fastAddSadBB false bbRest r n
                        | false =>
                            match chkFn pkVal with
                            | false => none
                            | true =>
                                match khAddEdgeRowVec r n (Nat.sub nsRaw 1) (Nat.sub ntRaw 1) pkVal with
                                | none => none
                                | some (r', n') => fastAddSadBB false bbRest r' n')
                cases Nat.beq nsRaw 0 || Nat.beq ntRaw 0
                · cases chkFn pkVal
                  · rfl
                  · cases khAddEdgeRowVec r n (Nat.sub nsRaw 1) (Nat.sub ntRaw 1) pkVal with
                    | none => rfl
                    | some pr =>
                      rcases pr with ⟨r', n'⟩
                      exact ihEq r' n'
                · exact ihEq r n
            · induction rem_bb with
              | nil =>
                intro r n
                rfl
              | cons hd bbRest ihEq =>
                rcases hd with ⟨⟨b0, b1⟩, wScaled4⟩
                intro r n
                let nsRaw := Nat.land (Nat.shiftRight p.1 (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) b0) 4)) 65535
                let ntRaw := Nat.land (Nat.shiftRight p.2 (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) b1) 4)) 65535
                let pkVal := Nat.add z0 wScaled4
                change (match Nat.beq nsRaw 0 || Nat.beq ntRaw 0 with
                        | true => _
                        | false =>
                            match chkFn pkVal with
                            | false => none
                            | true =>
                                match khAddEdgeRowVec r n (Nat.sub nsRaw 1) (Nat.sub ntRaw 1) pkVal with
                                | none => none
                                | some (r', n') => _) =
                       (match Nat.beq nsRaw 0 || Nat.beq ntRaw 0 with
                        | true => fastAddSadBB true bbRest r n
                        | false =>
                            match chkFn pkVal with
                            | false => none
                            | true =>
                                match khAddEdgeRowVec r n (Nat.sub nsRaw 1) (Nat.sub ntRaw 1) pkVal with
                                | none => none
                                | some (r', n') => fastAddSadBB true bbRest r' n')
                cases Nat.beq nsRaw 0 || Nat.beq ntRaw 0
                · cases chkFn pkVal
                  · rfl
                  · cases khAddEdgeRowVec r n (Nat.sub nsRaw 1) (Nat.sub ntRaw 1) pkVal with
                    | none => rfl
                    | some pr =>
                      rcases pr with ⟨r', n'⟩
                      exact ihEq r' n'
                · exact ihEq r n
          have hAddFast : fastAddSadBB isEvenH bbList rv actNs = some (rv_mid, actNs_mid) := by
            rw [← h_addSadBB_eq_fast]
            exact hAddCall
          let P (ns nt b0 b1 : ℕ) : Bool :=
            (khfaFindIdx T c win h idx false b0 == some ns) &&
            (khfaFindIdx T c win h idx true b1 == some nt)
          have hAddBB : ∀ (rem_bb : List ((ℕ × ℕ) × ℕ))
              (rvA : KhVec4096 (KhNatTrie ℕ)) (nsA : KhNatTrie Bool) (F_cur : ℕ → ℕ → ℕ → ℚ)
              (rv_out : KhVec4096 (KhNatTrie ℕ)) (ns_out : KhNatTrie Bool),
              (∀ q ∈ rem_bb, q ∈ bbList) →
              khfaValidRowVec rvA nsA F_cur →
              fastAddSadBB isEvenH rem_bb rvA nsA =
                some (rv_out, ns_out) →
              khfaValidRowVec rv_out ns_out (fun ns nt outM =>
                F_cur ns nt outM +
                  (rem_bb.map (fun ((b0, b1), _) =>
                    if P ns nt b0 b1 then sgn * khfaQuadSlotSumQ qds_sad b0 b1 outM else 0)).sum) := by
            intro rem_bb
            induction rem_bb with
            | nil =>
              intro rvA nsA F_cur rv_out ns_out _ hValid hCall
              dsimp only [fastAddSadBB] at hCall
              injection hCall with hPair
              rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
              have hFunEq : (fun ns nt outM =>
                  F_cur ns nt outM +
                    (([] : List ((ℕ × ℕ) × ℕ)).map (fun ((b0, b1), _) =>
                      if P ns nt b0 b1 then sgn * khfaQuadSlotSumQ qds_sad b0 b1 outM else 0)).sum) =
                    F_cur := by
                funext ns nt outM
                simp
              rw [hFunEq]
              exact hValid
            | cons hd bbRest ihBB =>
              intro rvA nsA F_cur rv_out ns_out hSub hValid hCall
              rcases hd with ⟨⟨b0, b1⟩, wScaled4⟩
              have hMemHd : ((b0, b1), wScaled4) ∈ bbList := hSub _ (by simp)
              have hSubRest : ∀ q ∈ bbRest, q ∈ bbList := fun q hq => hSub q (by simp [hq])
              refine Exists.elim
                (⟨if isEvenH then Nat.add z0 wScaled4 else Nat.sub z0 wScaled4, rfl⟩ :
                  ∃ pkVal : ℕ,
                    (if isEvenH then Nat.add z0 wScaled4 else Nat.sub z0 wScaled4) = pkVal)
                (fun pkVal hPkDef => ?_)
              rcases hPkLane qds_sad bbList hPacked b0 b1 wScaled4 pkVal hMemHd hPkDef with
                ⟨hb0, hb1, hValidPk, hLaneEq⟩
              dsimp only [fastAddSadBB] at hCall
              let nsRaw := Nat.land (Nat.shiftRight p.1 (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) b0) 4)) 65535
              let ntRaw := Nat.land (Nat.shiftRight p.2 (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) b1) 4)) 65535
              cases hSkip : (Nat.beq nsRaw 0 || Nat.beq ntRaw 0) with
              | true =>
                rw [hSkip] at hCall
                dsimp only at hCall
                have hPFalse : ∀ ns nt : ℕ, P ns nt b0 b1 = false := by
                  intro ns nt
                  rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hSkip
                  rcases hSkip with hNs0 | hNt0
                  · have hIwEq := hIwF_lt4 idx b0 hb0
                    change nsRaw = _ at hIwEq
                    cases hFF : khfaFindIdx T c win h idx false b0 with
                    | none => simp [P, hFF]
                    | some nidx =>
                      rw [hFF, hNs0] at hIwEq
                      nomatch hIwEq
                  · have hIwEq := hIwT_lt4 idx b1 hb1
                    change ntRaw = _ at hIwEq
                    cases hFT : khfaFindIdx T c win h idx true b1 with
                    | none => simp [P, hFT]
                    | some nidx =>
                      rw [hFT, hNt0] at hIwEq
                      nomatch hIwEq
                have hRes := ihBB rvA nsA F_cur rv_out ns_out hSubRest hValid hCall
                have hFunEq : (fun ns nt outM =>
                    F_cur ns nt outM +
                      ((((b0, b1), wScaled4) :: bbRest).map (fun ((b0', b1'), _) =>
                        if P ns nt b0' b1' then
                          sgn * khfaQuadSlotSumQ qds_sad b0' b1' outM
                        else 0)).sum) =
                    (fun ns nt outM =>
                      F_cur ns nt outM +
                        (bbRest.map (fun ((b0', b1'), _) =>
                          if P ns nt b0' b1' then
                            sgn * khfaQuadSlotSumQ qds_sad b0' b1' outM
                          else 0)).sum) := by
                  funext ns nt outM
                  simp [hPFalse ns nt]
                rw [hFunEq]
                exact hRes
              | false =>
                rw [hSkip] at hCall
                dsimp only at hCall
                rw [hPkDef] at hCall
                rw [Bool.or_eq_false_iff] at hSkip
                rcases hSkip with ⟨hSkip1, hSkip2⟩
                have hIwFEq := hIwF_lt4 idx b0 hb0
                change nsRaw = _ at hIwFEq
                cases hFindF : khfaFindIdx T c win h idx false b0 with
                | none =>
                  rw [hFindF] at hIwFEq
                  dsimp only at hIwFEq
                  rw [hIwFEq] at hSkip1
                  simp at hSkip1
                | some ns0 =>
                  rw [hFindF] at hIwFEq
                  dsimp only at hIwFEq
                  have hSubNs : Nat.sub nsRaw 1 = ns0 := by
                    rw [hIwFEq]
                    rfl
                  have hIwTEq := hIwT_lt4 idx b1 hb1
                  change ntRaw = _ at hIwTEq
                  cases hFindT : khfaFindIdx T c win h idx true b1 with
                  | none =>
                    rw [hFindT] at hIwTEq
                    dsimp only at hIwTEq
                    rw [hIwTEq] at hSkip2
                    simp at hSkip2
                  | some nt0 =>
                    rw [hFindT] at hIwTEq
                    dsimp only at hIwTEq
                    have hSubNt : Nat.sub ntRaw 1 = nt0 := by
                      rw [hIwTEq]
                      rfl
                    have hNs0Lt : ns0 < 4096 := by
                      have hFindF_unf := hFindF
                      unfold khfaFindIdx at hFindF_unf
                      have hMemR := List.mem_of_find?_eq_some hFindF_unf
                      rw [List.mem_range] at hMemR
                      exact Nat.lt_of_lt_of_le hMemR hDescF_le
                    cases hChk : chkFn pkVal with
                    | false =>
                      rw [hChk] at hCall
                      nomatch hCall
                    | true =>
                      rw [hChk] at hCall
                      dsimp only at hCall
                      rw [hSubNs, hSubNt] at hCall
                      cases hEdge : khAddEdgeRowVec rvA nsA ns0 nt0 pkVal with
                      | none =>
                        rw [hEdge] at hCall
                        nomatch hCall
                      | some rvNsA' =>
                        rcases rvNsA' with ⟨rvA', nsA'⟩
                        rw [hEdge] at hCall
                        dsimp only at hCall
                        have hValidNext :=
                          hAddEdge rvA nsA F_cur ns0 nt0 pkVal rvA' nsA' hValid hNs0Lt hValidPk hEdge
                        have hRes := ihBB rvA' nsA' _ rv_out ns_out hSubRest hValidNext hCall
                        have hFunEq : (fun ns nt outM =>
                            F_cur ns nt outM +
                              ((((b0, b1), wScaled4) :: bbRest).map (fun ((b0', b1'), _) =>
                                if P ns nt b0' b1' then
                                  sgn * khfaQuadSlotSumQ qds_sad b0' b1' outM
                                else 0)).sum) =
                            (fun ns nt outM =>
                              (F_cur ns nt outM +
                                if ns = ns0 ∧ nt = nt0 then
                                  (khLaneS16 pkVal outM : ℚ) / 4
                                else 0) +
                                (bbRest.map (fun ((b0', b1'), _) =>
                                  if P ns nt b0' b1' then
                                    sgn * khfaQuadSlotSumQ qds_sad b0' b1' outM
                                  else 0)).sum) := by
                          funext ns nt outM
                          rw [List.map_cons, List.sum_cons]
                          dsimp only
                          have hIteEq :
                              (if P ns nt b0 b1 then
                                sgn * khfaQuadSlotSumQ qds_sad b0 b1 outM
                              else 0) =
                              (if ns = ns0 ∧ nt = nt0 then
                                (khLaneS16 pkVal outM : ℚ) / 4
                              else 0) := by
                            by_cases hEqNsNt : ns = ns0 ∧ nt = nt0
                            · rcases hEqNsNt with ⟨rfl, rfl⟩
                              simp [P, hFindF, hFindT]
                              exact (hLaneEq outM).symm
                            · simp only [hEqNsNt, ↓reduceIte]
                              have hPNe : P ns nt b0 b1 = false := by
                                by_contra hPTr
                                simp only [Bool.not_eq_false] at hPTr
                                dsimp only [P] at hPTr
                                rw [hFindF, hFindT, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hPTr
                                injection hPTr.1 with h1
                                injection hPTr.2 with h2
                                exact hEqNsNt ⟨h1.symm, h2.symm⟩
                              simp [hPNe]
                          rw [hIteEq, add_assoc]
                        rw [hFunEq]
                        exact hRes
          have hRv_raw := hAddBB bbList rv actNs F rv_mid actNs_mid (fun _ hq => hq) hRv hAddFast
          have hSumEqObj : ∀ ns nt outM : ℕ,
              (bbList.map (fun ((b0, b1), _) =>
                if P ns nt b0 b1 then sgn * khfaQuadSlotSumQ qds_sad b0 b1 outM else 0)).sum =
              khfaSaddleObjContribQ T c win h idx ns nt outM := by
            intro ns nt outM
            rcases hPacked with ⟨hNdFst, _, hMemBds, hZeroOut⟩
            let term (b0 b1 : ℕ) : ℚ :=
              if P ns nt b0 b1 then sgn * khfaQuadSlotSumQ qds_sad b0 b1 outM else 0
            have hMapFst :
                bbList.map (fun ((b0, b1), _) => term b0 b1) =
                  (bbList.map Prod.fst).map (fun ab => term ab.1 ab.2) := by
              rw [List.map_map]
              rfl
            have hFstBds : ∀ ab ∈ bbList.map Prod.fst, ab.1 < 4 ∧ ab.2 < 4 := by
              intro ab hab
              rw [List.mem_map] at hab
              rcases hab with ⟨q, hq, rfl⟩
              exact ⟨(hMemBds q hq).1, (hMemBds q hq).2.1⟩
            change (bbList.map (fun ((b0, b1), _) => term b0 b1)).sum = _
            rw [hMapFst, hNodupSum term (bbList.map Prod.fst) hNdFst hFstBds]
            have hSubSum :
                ∑ s ∈ (Finset.range 16).filter (fun s => (s >>> 2, s &&& 3) ∈ bbList.map Prod.fst),
                  term (s >>> 2) (s &&& 3) =
                ∑ s ∈ Finset.range 16, term (s >>> 2) (s &&& 3) := by
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro s hsRange hsNotFilt
              rw [Finset.mem_range] at hsRange
              rw [Finset.mem_filter, Finset.mem_range] at hsNotFilt
              have hsNotMem : (s >>> 2, s &&& 3) ∉ bbList.map Prod.fst :=
                fun hIn => hsNotFilt ⟨hsRange, hIn⟩
              rcases hSlotUnpack s hsRange with ⟨hs1, hs2, _⟩
              have hSlot0 := hZeroOut (s >>> 2) hs1 (s &&& 3) hs2 hsNotMem outM
              dsimp only [term]
              rw [hSlot0, mul_zero, ite_self]
            rw [hSubSum]
            have hP_ge4 : ∀ b0 b1 : ℕ, (4 ≤ b0 ∨ 4 ≤ b1) → P ns nt b0 b1 = false := by
              intro b0 b1 hGe
              rcases hGe with hb0 | hb1
              · simp [P, hIwF_ge4 idx b0 hb0]
              · simp [P, hIwT_ge4 idx b1 hb1]
            have hPart := (hPart16 qds_sad (P ns nt) sgn outM hP_ge4).symm
            dsimp only [term]
            rw [hPart]
            rfl
          have hRv_mid : khfaValidRowVec rv_mid actNs_mid (fun ns nt outM =>
              F ns nt outM + khfaSaddleObjContribQ T c win h idx ns nt outM) := by
            have hFunEq : (fun ns nt outM =>
                F ns nt outM + khfaSaddleObjContribQ T c win h idx ns nt outM) =
                (fun ns nt outM =>
                  F ns nt outM +
                    (bbList.map (fun ((b0, b1), _) =>
                      if P ns nt b0 b1 then
                        sgn * khfaQuadSlotSumQ qds_sad b0 b1 outM
                      else 0)).sum) := by
              funext ns nt outM
              rw [hSumEqObj ns nt outM]
            rw [hFunEq]
            exact hRv_raw
          rcases ih (idx + 1) rv_mid actNs_mid _ sadC_mid rv' actNs' sadC'
            hNextSum hRv_mid hC_mid hCont with ⟨hC_out, hRv_out⟩
          refine ⟨hC_out, ?_⟩
          have hRangeFun : (fun ns nt outM =>
              F ns nt outM +
                ((List.range (rem + 1)).map (fun k =>
                  khfaSaddleObjContribQ T c win h (idx + k) ns nt outM)).sum) =
              (fun ns nt outM =>
                (F ns nt outM + khfaSaddleObjContribQ T c win h idx ns nt outM) +
                  ((List.range rem).map (fun k =>
                    khfaSaddleObjContribQ T c win h ((idx + 1) + k) ns nt outM)).sum) := by
            funext ns nt outM
            rw [@List.range_succ_eq_map rem, List.map_cons, List.sum_cons, List.map_map,
              Nat.add_zero, add_assoc]
            have hMapEq :
                (List.range rem).map
                  ((fun k => khfaSaddleObjContribQ T c win h (idx + k) ns nt outM) ∘ Nat.succ) =
                (List.range rem).map
                  (fun k => khfaSaddleObjContribQ T c win h ((idx + 1) + k) ns nt outM) :=
              congrArg (fun fn => List.map fn (List.range rem))
                (funext fun k =>
                  congrArg (fun j => khfaSaddleObjContribQ T c win h j ns nt outM)
                    (by change idx + (k + 1) = (idx + 1) + k; omega))
            rw [hMapEq]
          rw [hRangeFun]
          exact hRv_out
    rcases hOuter m.1 0 rv0 actNs0 F0 sadC0 rv_final actNs_final sadC_final
      (Nat.zero_add m.1) hRv0 hC0 hLoop0 with ⟨hC_fin, hRv_fin⟩
    refine ⟨hC_fin, ?_⟩
    have hFinalFun : (fun ns nt outM =>
        F0 ns nt outM + khfaSaddleDegQ T c win h ns nt outM) =
        (fun ns nt outM =>
          F0 ns nt outM +
            ((List.range m.1).map (fun k =>
              khfaSaddleObjContribQ T c win h (0 + k) ns nt outM)).sum) := by
      funext ns nt outM
      unfold khfaSaddleDegQ
      rw [← hm1_len]
      simp only [Nat.zero_add]
    rw [hFinalFun]
    exact hRv_fin


theorem khfa_fast_diff_cached_eq : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec →
    ∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) (hdr : KhAttachHeader5),
      WellFormedTangle5 T →
      khfaRefAttachSpec T c win (khAttachUnreducedStep T c win) →
      khfaValidHeader5 T c win hdr →
      (∀ (qds : List (ℕ × ℕ × ℕ × ℕ)) (scaleWt : ℕ) (bbV : KhVec16 ℕ) (bbM : ℕ),
        1 ≤ scaleWt →
        khPackQuadsByBB qds scaleWt (khVec16Const 0) 0 = some (bbV, bbM) →
        khfaIsPackedQuadList qds scaleWt (khExtractBBVecAux 16 bbM bbV [])) →
      ∀ (nh : ℤ) (caches : KhAttachCaches),
        khfaValidCaches hdr caches →
        let res := khFastAttachDiffCached5 T hdr c win nh caches
        res.1 = khGetDiff (khAttachUnreducedStep T c win) nh ∧
        khfaValidCaches hdr res.2 :=
by
  intro hTF hData hPrim T c win hdr _hWf hRef hHdr hBB nh caches hC
  obtain ⟨hStepSpec, hExt⟩ := khfa_rowvec_and_trie_ext_eq hTF hData
  have hHoriz := khfa_horiz_res_loop_spec hTF hData hPrim hStepSpec hBB T c win hdr hHdr
  have hSad := khfa_saddle_loop_spec hTF hData hPrim hStepSpec hBB T c win hdr hHdr
  have hRV0 : khfaValidRowVec (khVec4096Const .empty) .empty (fun _ _ _ => 0) := hStepSpec.1
  have hGetFast : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ), khTrieGetFast t k = khTrieGet t k := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGF, _⟩
    exact hGF
  have hHdr_h0 : hdr.h0 = khfaH0 c := hHdr.2.2.1
  have hHdr_h1 : hdr.h1 = khfaH1 c := hHdr.2.2.2.1
  have hOr : ∀ a b : ℕ, (Nat.beq a 0 || Nat.beq b 0) = true → a = 0 ∨ b = 0 := by
    intro a b h
    cases ha : Nat.beq a 0
    · rw [ha] at h
      exact Or.inr (Nat.beq_eq.mp h)
    · exact Or.inl (Nat.beq_eq.mp ha)
  have hIntSub : ∀ x y : ℤ, Int.sub x y = x - y := fun _ _ => rfl
  have hIntAdd : ∀ x y : ℤ, Int.add x y = x + y := fun _ _ => rfl
  let h_t : ℤ := nh - khfaH1 c
  let h_f : ℤ := nh - khfaH0 c
  let p_ht := (khTrieGet hdr.idxWordsTrie (khEncodeInt h_t)).getD (0, 0)
  let p_ht1 := (khTrieGet hdr.idxWordsTrie (khEncodeInt (h_t + 1))).getD (0, 0)
  let m_ht := (khTrieGet hdr.midWordsTrie (khEncodeInt h_t)).getD (0, 0)
  let m_ht1 := (khTrieGet hdr.midWordsTrie (khEncodeInt (h_t + 1))).getD (0, 0)
  let p_hf := (khTrieGet hdr.idxWordsTrie (khEncodeInt h_f)).getD (0, 0)
  let p_hf1 := (khTrieGet hdr.idxWordsTrie (khEncodeInt (h_f + 1))).getD (0, 0)
  let m_hf := (khTrieGet hdr.midWordsTrie (khEncodeInt h_f)).getD (0, 0)
  let m_hf1 := (khTrieGet hdr.midWordsTrie (khEncodeInt (h_f + 1))).getD (0, 0)
  rcases caches with ⟨topoC0, valC0, sadC0⟩
  have hStep1_true :
      (Nat.beq p_ht.2 0 || Nat.beq p_ht1.2 0) = true →
      khfaValidRowVec (khVec4096Const .empty) .empty (khfaHorizDegQ T c win true h_t) := by
    intro hb1
    have hZeroQ := (hHoriz true h_t).1 (hOr _ _ hb1)
    have hEqF : (fun (_ _ _ : ℕ) => (0 : ℚ)) = khfaHorizDegQ T c win true h_t := by
      funext ns nt outM
      exact (hZeroQ ns nt outM).symm
    rw [← hEqF]
    exact hRV0
  have hStep1_some :
      ∀ rv1 actNs1 topoC1 valC1,
        khAttachHorizResLoop hdr true h_t m_ht.1 m_ht1.1 p_ht.2 p_ht1.2 m_ht.2 m_ht1.2
          (khGetDiff T h_t) (khVec4096Const .empty) .empty topoC0 valC0 =
          some (rv1, actNs1, topoC1, valC1) →
        khfaValidCaches hdr (topoC1, valC1, sadC0) ∧
        khfaValidRowVec rv1 actNs1 (khfaHorizDegQ T c win true h_t) := by
    intro rv1 actNs1 topoC1 valC1 hL1
    obtain ⟨hC1, hRV1⟩ := (hHoriz true h_t).2
      (khVec4096Const .empty) .empty (fun _ _ _ => 0) topoC0 valC0 sadC0
      rv1 actNs1 topoC1 valC1 hRV0 hC hL1
    have hEqF : (fun ns nt outM => (0 : ℚ) + khfaHorizDegQ T c win true h_t ns nt outM) =
        khfaHorizDegQ T c win true h_t := by
      funext ns nt outM
      exact zero_add _
    rw [hEqF] at hRV1
    exact ⟨hC1, hRV1⟩
  have hStep2_true :
      ∀ rv1 actNs1,
        (Nat.beq p_hf.1 0 || Nat.beq p_hf1.1 0) = true →
        khfaValidRowVec rv1 actNs1 (khfaHorizDegQ T c win true h_t) →
        khfaValidRowVec rv1 actNs1 (fun ns nt outM =>
          khfaHorizDegQ T c win true h_t ns nt outM +
          khfaHorizDegQ T c win false h_f ns nt outM) := by
    intro rv1 actNs1 hb2 hRV1
    have hZeroQ := (hHoriz false h_f).1 (hOr _ _ hb2)
    have hEqF : khfaHorizDegQ T c win true h_t =
        (fun ns nt outM =>
          khfaHorizDegQ T c win true h_t ns nt outM +
          khfaHorizDegQ T c win false h_f ns nt outM) := by
      funext ns nt outM
      rw [hZeroQ ns nt outM, add_zero]
    rw [← hEqF]
    exact hRV1
  have hStep3_true :
      ∀ rv2 actNs2,
        (Nat.beq p_hf.1 0 || Nat.beq p_hf.2 0) = true →
        khfaValidRowVec rv2 actNs2 (fun ns nt outM =>
          khfaHorizDegQ T c win true h_t ns nt outM +
          khfaHorizDegQ T c win false h_f ns nt outM) →
        khfaValidRowVec rv2 actNs2 (khfaTotalDiffQ T c win nh) := by
    intro rv2 actNs2 hb3 hRV2
    have hZeroQ := (hSad h_f).1 (hOr _ _ hb3)
    have hEqF :
        (fun ns nt outM =>
          khfaHorizDegQ T c win true h_t ns nt outM +
          khfaHorizDegQ T c win false h_f ns nt outM) =
        khfaTotalDiffQ T c win nh := by
      funext ns nt outM
      unfold khfaTotalDiffQ
      dsimp only
      rw [hZeroQ ns nt outM, add_zero]
    rw [← hEqF]
    exact hRV2
  suffices hMain :
      ∀ r, khFastAttachDiffCached5 T hdr c win nh (topoC0, valC0, sadC0) = r →
        r.1 = khGetDiff (khAttachUnreducedStep T c win) nh ∧ khfaValidCaches hdr r.2 from
    hMain _ rfl
  intro r hr
  unfold khFastAttachDiffCached5 at hr
  dsimp only at hr
  simp only [hGetFast, hHdr_h0, hHdr_h1, hIntSub, hIntAdd] at hr
  cases hb1 : (Nat.beq p_ht.2 0 || Nat.beq p_ht1.2 0)
  · rw [hb1] at hr
    dsimp only at hr
    cases hL1 : khAttachHorizResLoop hdr true h_t m_ht.1 m_ht1.1 p_ht.2 p_ht1.2 m_ht.2 m_ht1.2
        (khGetDiff T h_t) (khVec4096Const .empty) .empty topoC0 valC0 with
    | none =>
        rw [hL1] at hr
        dsimp only at hr
        subst hr
        exact ⟨rfl, hC⟩
    | some st1 =>
        rcases st1 with ⟨rv1, actNs1, topoC1, valC1⟩
        obtain ⟨hC1, hRV1⟩ := hStep1_some rv1 actNs1 topoC1 valC1 hL1
        rw [hL1] at hr
        dsimp only at hr
        cases hb2 : (Nat.beq p_hf.1 0 || Nat.beq p_hf1.1 0)
        · rw [hb2] at hr
          dsimp only at hr
          cases hL2 : khAttachHorizResLoop hdr false h_f m_hf.1 m_hf1.1 p_hf.1 p_hf1.1 m_hf.2 m_hf1.2
              (khGetDiff T h_f) rv1 actNs1 topoC1 valC1 with
          | none =>
              rw [hL2] at hr
              dsimp only at hr
              subst hr
              exact ⟨rfl, hC1⟩
          | some st2 =>
              rcases st2 with ⟨rv2, actNs2, topoC2, valC2⟩
              obtain ⟨hC2, hRV2⟩ := (hHoriz false h_f).2
                rv1 actNs1 (khfaHorizDegQ T c win true h_t) topoC1 valC1 sadC0
                rv2 actNs2 topoC2 valC2 hRV1 hC1 hL2
              rw [hL2] at hr
              dsimp only at hr
              cases hb3 : (Nat.beq p_hf.1 0 || Nat.beq p_hf.2 0)
              · rw [hb3] at hr
                dsimp only at hr
                cases hL3 : khAttachSaddleLoop hdr (khIntEven h_f) p_hf.1 p_hf.2 m_hf.2 m_hf.1 0
                    rv2 actNs2 sadC0 with
                | none =>
                    rw [hL3] at hr
                    dsimp only at hr
                    subst hr
                    exact ⟨rfl, hC2⟩
                | some st3 =>
                    rcases st3 with ⟨rv3, actNs3, sadC3⟩
                    obtain ⟨hC3, hRV3⟩ := (hSad h_f).2
                      rv2 actNs2
                      (fun ns nt outM =>
                        khfaHorizDegQ T c win true h_t ns nt outM +
                        khfaHorizDegQ T c win false h_f ns nt outM)
                      topoC2 valC2 sadC0 rv3 actNs3 sadC3 hRV2 hC2 hL3
                    rw [hL3] at hr
                    dsimp only at hr
                    subst hr
                    exact ⟨hExt T c win hdr nh rv3 actNs3 hRef hHdr hRV3, hC3⟩
              · have hRV3 := hStep3_true rv2 actNs2 hb3 hRV2
                rw [hb3] at hr
                dsimp only at hr
                subst hr
                exact ⟨hExt T c win hdr nh rv2 actNs2 hRef hHdr hRV3, hC2⟩
        · have hRV2 := hStep2_true rv1 actNs1 hb2 hRV1
          rw [hb2] at hr
          dsimp only at hr
          cases hb3 : (Nat.beq p_hf.1 0 || Nat.beq p_hf.2 0)
          · rw [hb3] at hr
            dsimp only at hr
            cases hL3 : khAttachSaddleLoop hdr (khIntEven h_f) p_hf.1 p_hf.2 m_hf.2 m_hf.1 0
                rv1 actNs1 sadC0 with
            | none =>
                rw [hL3] at hr
                dsimp only at hr
                subst hr
                exact ⟨rfl, hC1⟩
            | some st3 =>
                rcases st3 with ⟨rv3, actNs3, sadC3⟩
                obtain ⟨hC3, hRV3⟩ := (hSad h_f).2
                  rv1 actNs1
                  (fun ns nt outM =>
                    khfaHorizDegQ T c win true h_t ns nt outM +
                    khfaHorizDegQ T c win false h_f ns nt outM)
                  topoC1 valC1 sadC0 rv3 actNs3 sadC3 hRV2 hC1 hL3
                rw [hL3] at hr
                dsimp only at hr
                subst hr
                exact ⟨hExt T c win hdr nh rv3 actNs3 hRef hHdr hRV3, hC3⟩
          · have hRV3 := hStep3_true rv1 actNs1 hb3 hRV2
            rw [hb3] at hr
            dsimp only at hr
            subst hr
            exact ⟨hExt T c win hdr nh rv1 actNs1 hRef hHdr hRV3, hC1⟩
  · have hRV1 := hStep1_true hb1
    rw [hb1] at hr
    dsimp only at hr
    cases hb2 : (Nat.beq p_hf.1 0 || Nat.beq p_hf1.1 0)
    · rw [hb2] at hr
      dsimp only at hr
      cases hL2 : khAttachHorizResLoop hdr false h_f m_hf.1 m_hf1.1 p_hf.1 p_hf1.1 m_hf.2 m_hf1.2
          (khGetDiff T h_f) (khVec4096Const .empty) .empty topoC0 valC0 with
      | none =>
          rw [hL2] at hr
          dsimp only at hr
          subst hr
          exact ⟨rfl, hC⟩
      | some st2 =>
          rcases st2 with ⟨rv2, actNs2, topoC2, valC2⟩
          obtain ⟨hC2, hRV2⟩ := (hHoriz false h_f).2
            (khVec4096Const .empty) .empty (khfaHorizDegQ T c win true h_t) topoC0 valC0 sadC0
            rv2 actNs2 topoC2 valC2 hRV1 hC hL2
          rw [hL2] at hr
          dsimp only at hr
          cases hb3 : (Nat.beq p_hf.1 0 || Nat.beq p_hf.2 0)
          · rw [hb3] at hr
            dsimp only at hr
            cases hL3 : khAttachSaddleLoop hdr (khIntEven h_f) p_hf.1 p_hf.2 m_hf.2 m_hf.1 0
                rv2 actNs2 sadC0 with
            | none =>
                rw [hL3] at hr
                dsimp only at hr
                subst hr
                exact ⟨rfl, hC2⟩
            | some st3 =>
                rcases st3 with ⟨rv3, actNs3, sadC3⟩
                obtain ⟨hC3, hRV3⟩ := (hSad h_f).2
                  rv2 actNs2
                  (fun ns nt outM =>
                    khfaHorizDegQ T c win true h_t ns nt outM +
                    khfaHorizDegQ T c win false h_f ns nt outM)
                  topoC2 valC2 sadC0 rv3 actNs3 sadC3 hRV2 hC2 hL3
                rw [hL3] at hr
                dsimp only at hr
                subst hr
                exact ⟨hExt T c win hdr nh rv3 actNs3 hRef hHdr hRV3, hC3⟩
          · have hRV3 := hStep3_true rv2 actNs2 hb3 hRV2
            rw [hb3] at hr
            dsimp only at hr
            subst hr
            exact ⟨hExt T c win hdr nh rv2 actNs2 hRef hHdr hRV3, hC2⟩
    · have hRV2 := hStep2_true (khVec4096Const .empty) .empty hb2 hRV1
      rw [hb2] at hr
      dsimp only at hr
      cases hb3 : (Nat.beq p_hf.1 0 || Nat.beq p_hf.2 0)
      · rw [hb3] at hr
        dsimp only at hr
        cases hL3 : khAttachSaddleLoop hdr (khIntEven h_f) p_hf.1 p_hf.2 m_hf.2 m_hf.1 0
            (khVec4096Const .empty) .empty sadC0 with
        | none =>
            rw [hL3] at hr
            dsimp only at hr
            subst hr
            exact ⟨rfl, hC⟩
        | some st3 =>
            rcases st3 with ⟨rv3, actNs3, sadC3⟩
            obtain ⟨hC3, hRV3⟩ := (hSad h_f).2
              (khVec4096Const .empty) .empty
              (fun ns nt outM =>
                khfaHorizDegQ T c win true h_t ns nt outM +
                khfaHorizDegQ T c win false h_f ns nt outM)
              topoC0 valC0 sadC0 rv3 actNs3 sadC3 hRV2 hC hL3
            rw [hL3] at hr
            dsimp only at hr
            subst hr
            exact ⟨hExt T c win hdr nh rv3 actNs3 hRef hHdr hRV3, hC3⟩
      · have hRV3 := hStep3_true (khVec4096Const .empty) .empty hb3 hRV2
        rw [hb3] at hr
        dsimp only at hr
        subst hr
        exact ⟨hExt T c win hdr nh (khVec4096Const .empty) .empty hRef hHdr hRV3, hC⟩


theorem kh_fast_attach_all5_eq : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec →
    ∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)),
      WellFormedTangle5 T →
      khFastAttachAll5 T c win = khAttachUnreducedStep T c win :=
by
  intro hTF hData hPrim T c win hWf
  unfold khFastAttachAll5
  cases hHdrOpt : khBuildAttachHeader5 T c win with
  | none => rfl
  | some hdr =>
      let U := khAttachUnreducedStep T c win
      have hRef : khfaRefAttachSpec T c win U :=
        khfa_ref_attach_spec hTF hData hPrim T c win hWf
      obtain ⟨hHdrFn, hBBFn⟩ := khfa_header_and_bb_pack_spec hTF hData hPrim
      have hHdr : khfaValidHeader5 T c win hdr := hHdrFn T c win hdr hWf hHdrOpt
      have hStep := khfa_fast_diff_cached_eq hTF hData hPrim T c win hdr hWf hRef hHdr hBBFn
      have hReifyDeg : ∀ d : KhTangleDeg, khReifyDegShallow d = some d := by
        rcases hData with ⟨_, _, _, _, _, _, _, _, _, hRD, _⟩
        exact fun d => (hRD d).1
      have hIntEq : ∀ a b : ℤ, khIntEq a b = true ↔ a = b := by
        rcases hTF with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hIE, _⟩
        exact hIE
      have hInitC : khfaValidCaches hdr (.empty, .empty, .empty) := by
        refine ⟨trivial, ⟨trivial, ?_⟩, trivial, ?_, ?_, ?_⟩
        · intro _ _ h; cases h
        · intro _ _ _ _ _ _ h; cases h
        · intro _ _ _ _ _ _ _ h; cases h
        · intro _ _ _ h; cases h
      have hLoop : ∀ (rem : List (ℤ × List (KhMatching × ℤ)))
          (caches : KhAttachCaches) (acc : List KhTangleDeg),
          khfaValidCaches hdr caches →
          khFastAttachAll5.loop T c win hdr rem caches acc =
            acc.reverse ++ rem.map (fun p => KhTangleDeg.mk p.1 p.2 (khGetDiff U p.1)) := by
        intro rem
        induction rem with
        | nil =>
            intro caches acc _
            simp [khFastAttachAll5.loop]
        | cons hd rest ih =>
            rcases hd with ⟨nh, oList⟩
            intro caches acc hC
            unfold khFastAttachAll5.loop
            obtain ⟨hDiffEq, hC'⟩ := hStep nh caches hC
            cases hRes : khFastAttachDiffCached5 T hdr c win nh caches with
            | mk dList caches' =>
                rw [hRes] at hDiffEq hC'
                dsimp only at hDiffEq hC' ⊢
                rw [hDiffEq, hReifyDeg]
                dsimp only
                rw [ih caches' (KhTangleDeg.mk nh oList (khGetDiff U nh) :: acc) hC']
                simp [List.reverse_cons, List.append_assoc]
      obtain ⟨hFrontU, hSortU_degs, hMemU, hObjsU, _⟩ := hRef
      obtain ⟨_, hFrontHdr, _, _, _, _, _, _, _, hSortHdr, hMemHdr, hObjsHdr⟩ := hHdr
      have hSortU_h : List.Pairwise (· < ·) (U.degs.map KhTangleDeg.h) :=
        List.pairwise_map.mpr hSortU_degs
      have hMapH : hdr.sortedObjs.map Prod.fst = U.degs.map KhTangleDeg.h :=
        List.Pairwise.eq_of_mem_iff hSortHdr hSortU_h
          (fun nh => (hMemHdr nh).trans (hMemU nh).symm)
      have hFindU : ∀ (ds : List KhTangleDeg),
          List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
          ∀ d ∈ ds, ds.find? (fun x => khIntEq x.h d.h) = some d := by
        intro ds hPw
        induction hPw with
        | nil => intro _ h; cases h
        | @cons a as hLt _ ih =>
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hMem
            · have hEq : khIntEq d.h d.h = true := (hIntEq d.h d.h).mpr rfl
              simp [List.find?, hEq]
            · have hNe : khIntEq a.h d.h = false := by
                have hlt : a.h < d.h := hLt d hMem
                rw [Bool.eq_false_iff, Ne, hIntEq]
                omega
              simp [List.find?, hNe, ih d hMem]
      let mkDeg : ℤ → KhTangleDeg := fun nh => KhTangleDeg.mk nh (khGetObjs U nh) (khGetDiff U nh)
      have hDegsEq : hdr.sortedObjs.map (fun p => KhTangleDeg.mk p.1 p.2 (khGetDiff U p.1)) = U.degs := by
        have h1 : hdr.sortedObjs.map (fun p => KhTangleDeg.mk p.1 p.2 (khGetDiff U p.1)) =
            (hdr.sortedObjs.map Prod.fst).map mkDeg := by
          rw [List.map_map]
          apply List.map_congr_left
          intro p hp
          dsimp only [Function.comp_apply, mkDeg]
          rw [hObjsHdr p hp, hObjsU p.1]
        have h2 : (U.degs.map KhTangleDeg.h).map mkDeg = U.degs := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id' U.degs]
          apply List.map_congr_left
          intro d hd
          dsimp only [Function.comp_apply, mkDeg, khGetObjs, khGetDiff]
          rw [hFindU U.degs hSortU_degs d hd]
        rw [h1, hMapH, h2]
      dsimp only
      rw [hLoop hdr.sortedObjs (.empty, .empty, .empty) [] hInitC, List.reverse_nil, List.nil_append,
          hDegsEq, hFrontHdr, ← hFrontU]

