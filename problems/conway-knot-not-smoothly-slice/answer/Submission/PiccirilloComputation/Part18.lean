import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem kh_closed_pair_precomp_invariants : TrieAndFracSpec →
    (∀ (M0 M1 : KhMatching), khCyclesOfMatchingsFast M0 M1 = khCyclesOfMatchings M0 M1) →
    KhLazyPairFoundations →
    ∀ (TL : KhTangleComplex) (hL_lo hL_hi : ℤ) (TR : KhTangleComplex) (qTarget hMid : ℤ)
      (nMs : ℕ) (mVec : KhVec256 KhMatching) (mwDummy : KhNatTrie (ℕ × ℕ))
      (midLMap midRMap : KhNatTrie (ℕ × ℕ)) (cycVec : KhVec256 ℕ)
      (n0 n1 n2 nQ1 nQ2 : ℕ) (pairBW : KhNatTrie (KhNatTrie ℕ))
      (quadVec1 : KhVec65536 KhTargetQuadInfo) (gidToQ1 : KhVec65536 ℕ)
      (quadVec2 : KhVec65536 KhTargetQuadInfo) (gidToQ2 : KhVec65536 ℕ),
      let degsL := TL.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)
      let degsR := TR.degs
      khIsStrictIncInt (degsL.map KhTangleDeg.h) = true →
      khIsStrictIncInt (degsR.map KhTangleDeg.h) = true →
      khInternAttachLoop (degsL ++ degsR) 0 (khVec256Const []) .empty .empty = some (nMs, mVec, mwDummy) →
      khPairBuildMidFast nMs mVec degsL = some midLMap →
      khPairBuildMidFast nMs mVec degsR = some midRMap →
      khPairBuildCycVec nMs mVec nMs 0 (khVec256Const 0) = some cycVec →
      khPairBasisLLoop qTarget hMid midLMap midRMap cycVec degsR degsL 0 0 0 0 0 .empty
        (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0)
        (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0) =
        some (n0, n1, n2, nQ1, nQ2, pairBW, quadVec1, gidToQ1, quadVec2, gidToQ2) →
      KhLazyPrecompSpec TL hL_lo hL_hi TR qTarget hMid nMs mVec midLMap midRMap
        n0 n1 n2 nQ1 nQ2 pairBW quadVec1 gidToQ1 quadVec2 gidToQ2 :=
by
  intro hTF hCycEq hFound
  intro TL hL_lo hL_hi TR qTarget hMid
  intro nMs mVec mwDummy midLMap midRMap cycVec
  intro n0 n1 n2 nQ1 nQ2 pairBW quadVec1 gidToQ1 quadVec2 gidToQ2
  intro degsL degsR hIncL hIncR hIntern hMidL hMidR hCyc hBasis

  rcases hTF with ⟨_, _, _, _, hTF_getSet, hTF_getSet2, hTF_getSet4, _, _, _, _, hTF_encInj, hTF_intLe, hTF_intEq, _, _⟩
  rcases hFound with ⟨hR_nat, hR_big, hR_int, _, hR_match, hFoldlOpt, hV256Const, hV256SetOpt, _,
    _, _, _, hV65536SetOpt, hGetFast, _, hStrictSetForceOpt, hStrictSet, _,
    hStrictIncNodup, hMatchEq, hPopFast, hKey10, hKey12, _, hLane4, hLane16, _, _⟩

  
  have hR_trie : ∀ {α : Type} (t t' : KhNatTrie α), khReifyTrie t = some t' → t' = t := by
    intro α t t' h
    cases t <;> exact (Option.some.inj h).symm
  have hR_pair : ∀ {α β : Type} (ra : α → Option α) (rb : β → Option β),
      (∀ a a', ra a = some a' → a' = a) →
      (∀ b b', rb b = some b' → b' = b) →
      ∀ (p p' : α × β), khReifyPair ra rb p = some p' → p' = p := by
    rintro α β ra rb hra hrb ⟨a, b⟩ p' h
    dsimp only [khReifyPair] at h
    cases ha : ra a with
    | none => rw [ha] at h; cases h
    | some a' =>
        cases hb : rb b with
        | none => rw [ha, hb] at h; cases h
        | some b' =>
            rw [ha, hb] at h
            rw [← Option.some.inj h, hra a a' ha, hrb b b' hb]
  have hR_head : ∀ {α : Type} (ra : α → Option α),
      (∀ a a', ra a = some a' → a' = a) →
      ∀ (xs ys : List α), khReifyHead ra xs = some ys → ys = xs := by
    intro α ra hra xs ys h
    cases xs with
    | nil => exact (Option.some.inj h).symm
    | cons x rest =>
        dsimp only [khReifyHead] at h
        cases hx : ra x with
        | none => rw [hx] at h; cases h
        | some x' =>
            rw [hx] at h
            cases rest with
            | nil => rw [← Option.some.inj h, hra x x' hx]
            | cons y rs => rw [← Option.some.inj h, hra x x' hx]
  have hR_rev : ∀ {α : Type} (ra : α → Option α),
      (∀ a a', ra a = some a' → a' = a) →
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
  have hR_some : ∀ {α : Type} (a a' : α), (some a : Option α) = some a' → a' = a :=
    fun _ _ h => (Option.some.inj h).symm
  have hZeroSR : ∀ k : ℕ, Nat.shiftRight 0 k = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => change Nat.shiftRight 0 k / 2 = 0; rw [ih]
  have hR_list : ∀ {α : Type} (ra : α → Option α),
      (∀ a a', ra a = some a' → a' = a) →
      ∀ (xs ys : List α), khReifyList ra xs = some ys → ys = xs := by
    intro α ra hra xs ys h
    unfold khReifyList at h
    cases hr : khReifyRevAux ra xs [] with
    | none => rw [hr] at h; cases h
    | some rev =>
        rw [hr] at h
        have h1 : rev = xs.reverse := by rw [hR_rev ra hra xs [] rev hr, List.append_nil]
        have h2 : ys = rev.reverse := by rw [hR_rev some hR_some rev [] ys h, List.append_nil]
        rw [h2, h1, List.reverse_reverse]
  have hR_bkt : ∀ xs ys, khReifyHead (khReifyPair khReifyMatching khReifyNat) xs = some ys → ys = xs :=
    hR_head _ (hR_pair _ _ hR_match hR_nat)
  have hR_np : ∀ p p', khReifyPair khReifyNat khPingBigNat p = some p' → p' = p :=
    hR_pair _ _ hR_nat hR_big
  have hR_rfQ : ∀ q q', khPairRfQ q = some q' → q' = q :=
    hR_pair _ _ hR_int (hR_pair _ _ hR_nat (hR_pair _ _ hR_int (hR_pair _ _ hR_nat
      (hR_list _ (hR_pair _ _ hR_nat hR_nat)))))
  have hR_natGetD : ∀ n : ℕ, (khReifyNat n).getD n = n := by
    intro n
    cases hn : khReifyNat n with
    | none => rfl
    | some m => exact hR_nat n m hn

  have hBitOr4 : ∀ (w idx val : ℕ), val < 16 →
      (∀ m ≥ 4 * idx, w.testBit m = false) →
      ∀ m ≥ 4 * (idx + 1), (Nat.lor w (Nat.shiftLeft val (Nat.shiftLeft idx 2))).testBit m = false := by
    intro w idx val hval hw m hm
    change (w ||| (val <<< (idx <<< 2))).testBit m = false
    have hsh : idx <<< 2 = 4 * idx := by rw [Nat.shiftLeft_eq]; omega
    rw [hsh, Nat.testBit_or, hw m (by omega), Bool.false_or, Nat.testBit_shiftLeft]
    have hlt : val < 2 ^ (m - 4 * idx) :=
      lt_of_lt_of_le (by omega : val < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]

  have hBitOr16 : ∀ (w idx val : ℕ), val < 65536 →
      (∀ m ≥ 16 * idx, w.testBit m = false) →
      ∀ m ≥ 16 * (idx + 1), (Nat.lor w (Nat.shiftLeft val (Nat.shiftLeft idx 4))).testBit m = false := by
    intro w idx val hval hw m hm
    change (w ||| (val <<< (idx <<< 4))).testBit m = false
    have hsh : idx <<< 4 = 16 * idx := by rw [Nat.shiftLeft_eq]; omega
    rw [hsh, Nat.testBit_or, hw m (by omega), Bool.false_or, Nat.testBit_shiftLeft]
    have hlt : val < 2 ^ (m - 16 * idx) :=
      lt_of_lt_of_le (by omega : val < 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]

  have hGetD_append : ∀ {α : Type} (pref : List α) (x : α) (rest : List α) (d : α),
      (pref ++ x :: rest).getD pref.length d = x := by
    intro α pref x rest d
    induction pref with
    | nil => rfl
    | cons _ ps ih => exact ih

  have hGetD_lt_mem : ∀ {α : Type} (xs : List α) (i : ℕ) (d : α), i < xs.length → xs.getD i d ∈ xs := by
    intro α xs i d hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi

  have hGetD_append_right : ∀ {α : Type} (xs : List α) (x d : α), (xs ++ [x]).getD xs.length d = x :=
    fun xs x d => hGetD_append xs x [] d

  have hGetD_append_left : ∀ {α : Type} (xs ys : List α) (i : ℕ) (d : α),
      i < xs.length → (xs ++ ys).getD i d = xs.getD i d := by
    intro α xs ys i d hi
    have hi' : i < (xs ++ ys).length := by rw [List.length_append]; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi,
        List.getElem_append_left hi]

  
  
  
  let P := khBuildPairPrecomp TL hL_lo hL_hi TR qTarget hMid
  have hFront : P.frontier = TL.frontier := rfl
  have hNodupL : (degsL.map KhTangleDeg.h).Nodup := hStrictIncNodup _ hIncL
  have hNodupR : (degsR.map KhTangleDeg.h).Nodup := hStrictIncNodup _ hIncR

  let addObjMs (ms : List KhMatching) (o : KhMatching × ℤ) : List KhMatching :=
    if ms.any (khMatchingEq o.1) then ms else ms ++ [o.1]
  let addDegMs (ms : List KhMatching) (d : KhTangleDeg) : List KhMatching :=
    d.objs.foldl addObjMs ms
  let allMs : List KhMatching := (degsL ++ degsR).foldl addDegMs []
  let mIdxOf (M : KhMatching) : ℕ :=
    ((List.range allMs.length).find? (fun i => khMatchingEq (allMs.getD i []) M)).getD 0

  let InternInv (ms : List KhMatching) (cnt : ℕ) (mV : KhVec256 KhMatching)
      (hT : KhNatTrie (List (KhMatching × ℕ))) : Prop :=
    ms.Nodup ∧ cnt = ms.length ∧ cnt ≤ 256 ∧
    (∀ i < cnt, khVec256Get mV i = ms.getD i []) ∧
    (∀ (hk : ℕ) (p : KhMatching × ℕ),
      p ∈ (khTrieGet hT hk).getD [] ↔
        (p.2 < cnt ∧ ms.getD p.2 [] = p.1 ∧ khHashMatchingAux p.1 7 = hk))

  have h_objLoop_inv : ∀ (os : List (KhMatching × ℤ)) (ms : List KhMatching) (idx c : ℕ)
      (mV : KhVec256 KhMatching) (hT : KhNatTrie (List (KhMatching × ℕ))) (mw c' : ℕ)
      (mV' : KhVec256 KhMatching) (hT' : KhNatTrie (List (KhMatching × ℕ))) (mw' : ℕ),
      InternInv ms c mV hT →
      khInternAttachLoop.objLoop (khReifyHead (khReifyPair khReifyMatching khReifyNat)) idx os c mV hT mw =
        some (c', mV', hT', mw') →
      InternInv (os.foldl addObjMs ms) c' mV' hT' := by
    intro os
    induction os with
    | nil =>
        intro ms idx c mV hT mw c' mV' hT' mw' hInv hStep
        unfold khInternAttachLoop.objLoop at hStep
        cases hp : khPingBigNat mw with
        | none => rw [hp] at hStep; cases hStep
        | some mwF =>
            rw [hp] at hStep
            rcases Option.some.inj hStep with ⟨rfl, rfl, rfl, _⟩
            exact hInv
    | cons o rest ih =>
        rcases o with ⟨M, qObj⟩
        intro ms idx c mV hT mw c' mV' hT' mw' hInv hStep
        unfold khInternAttachLoop.objLoop at hStep
        dsimp only at hStep
        rw [hGetFast] at hStep
        let hk := khHashMatchingAux M 7
        let bkt := (khTrieGet hT hk).getD []
        rcases hInv with ⟨hNd, hLen, hLe, hVec, hBkt⟩
        cases hFind : bkt.find? (fun p => khMatchingEq M p.1) with
        | some pm_mid =>
            rcases pm_mid with ⟨pm, mid⟩
            rw [hFind] at hStep
            dsimp only at hStep
            rcases hri : khReifyNat (Nat.add idx 1) with _ | idx'
            · rw [hri] at hStep; cases hStep
            · rcases hrp : khPingBigNat (Nat.lor mw (Nat.shiftLeft mid (Nat.shiftLeft idx 4))) with _ | mwFin
              · rw [hri, hrp] at hStep; cases hStep
              · rw [hri, hrp] at hStep
                have hMemBkt : (pm, mid) ∈ bkt := List.mem_of_find?_eq_some hFind
                have hFound := List.find?_some hFind
                dsimp only at hFound
                have hEqM : M = pm := (hMatchEq M pm).mp hFound
                have hMidSpec := (hBkt hk (pm, mid)).mp hMemBkt
                have hMidLt : mid < ms.length := by omega
                have hMemMs : M ∈ ms := by
                  have hm := hGetD_lt_mem ms mid [] hMidLt
                  rw [hMidSpec.2.1, ← hEqM] at hm
                  exact hm
                have hAny : ms.any (khMatchingEq M) = true :=
                  List.any_eq_true.mpr ⟨M, hMemMs, (hMatchEq M M).mpr rfl⟩
                have hAddEq : addObjMs ms (M, qObj) = ms := by
                  simp only [addObjMs, hAny, ↓reduceIte]
                simp only [List.foldl_cons, hAddEq]
                exact ih ms idx' c mV hT mwFin c' mV' hT' mw' ⟨hNd, hLen, hLe, hVec, hBkt⟩ hStep
        | none =>
            rw [hFind] at hStep
            dsimp only at hStep
            cases hBle : Nat.ble 256 c with
            | true => rw [hBle] at hStep; cases hStep
            | false =>
                rw [hBle] at hStep
                dsimp only at hStep
                have hcLt : c < 256 := by
                  have hne : ¬ (Nat.ble 256 c = true) := by rw [hBle]; decide
                  rw [Nat.ble_eq] at hne; omega
                rcases hri : khReifyNat (Nat.add idx 1) with _ | idx'
                · rw [hri] at hStep; cases hStep
                · rcases hrc : khReifyNat (Nat.add c 1) with _ | c1
                  · rw [hri, hrc] at hStep; cases hStep
                  · rcases hmv : khVec256SetOpt khReifyMatching mV c M with _ | mV1
                    · rw [hri, hrc, hmv] at hStep; cases hStep
                    · rcases hht : khStrictSetForceOpt (khReifyHead (khReifyPair khReifyMatching khReifyNat)) hT hk (some ((M, c) :: bkt)) with _ | hT1
                      · rw [hri, hrc, hmv, hht] at hStep; cases hStep
                      · rcases hrp : khPingBigNat (Nat.lor mw (Nat.shiftLeft c (Nat.shiftLeft idx 4))) with _ | mwFin
                        · rw [hri, hrc, hmv, hht, hrp] at hStep; cases hStep
                        · rw [hri, hrc, hmv, hht, hrp] at hStep
                          have hc1_eq : c1 = c + 1 := hR_nat _ _ hrc
                          have hhT1_eq : hT1 = khTrieSet hT hk (some ((M, c) :: bkt)) :=
                            hStrictSetForceOpt _ hT hT1 hk _ hR_bkt hht
                          have hNotMem : M ∉ ms := by
                            intro hIn
                            rw [List.mem_iff_getElem] at hIn
                            rcases hIn with ⟨k, hkLt, hMk⟩
                            have hGetDk : ms.getD k [] = M := by
                              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt, Option.getD_some, hMk]
                            have hInBkt : (M, k) ∈ bkt :=
                              (hBkt hk (M, k)).mpr ⟨by omega, hGetDk, rfl⟩
                            exact List.find?_eq_none.mp hFind (M, k) hInBkt ((hMatchEq M M).mpr rfl)
                          have hAnyF : ms.any (khMatchingEq M) = false := by
                            rw [List.any_eq_false]
                            intro x hx hMx
                            exact hNotMem ((hMatchEq M x).mp hMx ▸ hx)
                          have hAddEq : addObjMs ms (M, qObj) = ms ++ [M] := by
                            simp only [addObjMs, hAnyF, Bool.false_eq_true, ↓reduceIte]
                          simp only [List.foldl_cons, hAddEq]
                          have hInv1 : InternInv (ms ++ [M]) c1 mV1 hT1 := by
                            refine ⟨?_, ?_, ?_, ?_, ?_⟩
                            · rw [List.nodup_append]
                              exact ⟨hNd, List.nodup_singleton M, fun a ha b hb hEq =>
                                hNotMem (by simp only [List.mem_singleton] at hb; subst hb; subst hEq; exact ha)⟩
                            · rw [hc1_eq, List.length_append, List.length_singleton, hLen]
                            · omega
                            · intro i hi
                              have hi256 : i < 256 := by omega
                              rw [hV256SetOpt khReifyMatching mV mV1 c M hR_match hcLt hmv i hi256]
                              by_cases hic : i = c
                              · subst hic
                                simp only [↓reduceIte, hLen, hGetD_append_right]
                              · simp only [hic, ↓reduceIte]
                                have hiLt : i < ms.length := by omega
                                rw [hGetD_append_left ms [M] i [] hiLt]
                                exact hVec i (by omega)
                            · intro hk' p
                              rw [hhT1_eq, hTF_getSet, hc1_eq]
                              by_cases hkk : hk' = hk
                              · subst hkk
                                simp only [↓reduceIte, Option.getD_some, List.mem_cons]
                                constructor
                                · rintro (rfl | hpBkt)
                                  · refine ⟨by omega, ?_, rfl⟩
                                    rw [hLen, hGetD_append_right]
                                  · obtain ⟨hp1, hp2, hp3⟩ := (hBkt hk p).mp hpBkt
                                    refine ⟨by omega, ?_, hp3⟩
                                    rw [hGetD_append_left ms [M] p.2 [] (by omega), hp2]
                                · rintro ⟨hpLt, hpGet, hpHash⟩
                                  by_cases hpc : p.2 = c
                                  · left
                                    rcases p with ⟨pm, pid⟩
                                    dsimp only at hpc hpGet ⊢
                                    subst hpc
                                    rw [hLen, hGetD_append_right] at hpGet
                                    rw [← hpGet]
                                  · right
                                    refine (hBkt hk p).mpr ⟨by omega, ?_, hpHash⟩
                                    rw [hGetD_append_left ms [M] p.2 [] (by omega)] at hpGet
                                    exact hpGet
                              · simp only [hkk, ↓reduceIte]
                                constructor
                                · intro hpBkt
                                  obtain ⟨hp1, hp2, hp3⟩ := (hBkt hk' p).mp hpBkt
                                  refine ⟨by omega, ?_, hp3⟩
                                  rw [hGetD_append_left ms [M] p.2 [] (by omega), hp2]
                                · rintro ⟨hpLt, hpGet, hpHash⟩
                                  have hpc : p.2 ≠ c := by
                                    intro heq
                                    rw [heq, hLen, hGetD_append_right] at hpGet
                                    rw [← hpGet] at hpHash
                                    exact hkk hpHash.symm
                                  refine (hBkt hk' p).mpr ⟨by omega, ?_, hpHash⟩
                                  rw [hGetD_append_left ms [M] p.2 [] (by omega)] at hpGet
                                  exact hpGet
                          exact ih (ms ++ [M]) idx' c1 mV1 hT1 mwFin c' mV' hT' mw' hInv1 hStep

  have h_internLoop : ∀ (ds : List KhTangleDeg) (ms : List KhMatching) (cnt : ℕ)
      (mV : KhVec256 KhMatching) (hT : KhNatTrie (List (KhMatching × ℕ)))
      (mwTr : KhNatTrie (ℕ × ℕ)) (cntOut : ℕ) (mVOut : KhVec256 KhMatching)
      (mwOut : KhNatTrie (ℕ × ℕ)),
      InternInv ms cnt mV hT →
      khInternAttachLoop ds cnt mV hT mwTr = some (cntOut, mVOut, mwOut) →
      ∃ hTOut, InternInv (ds.foldl addDegMs ms) cntOut mVOut hTOut := by
    intro ds
    induction ds with
    | nil =>
        intro ms cnt mV hT mwTr cntOut mVOut mwOut hInv hStep
        unfold khInternAttachLoop at hStep
        rcases Option.some.inj hStep with ⟨rfl, rfl, _⟩
        exact ⟨hT, hInv⟩
    | cons d rest ih =>
        intro ms cnt mV hT mwTr cntOut mVOut mwOut hInv hStep
        unfold khInternAttachLoop at hStep
        dsimp only at hStep
        cases hBle : Nat.ble d.objs.length 4096 with
        | false => rw [hBle] at hStep; cases hStep
        | true =>
            rw [hBle] at hStep
            dsimp only at hStep
            rcases hObj : khInternAttachLoop.objLoop (khReifyHead (khReifyPair khReifyMatching khReifyNat)) 0 d.objs cnt mV hT 0 with
              _ | ⟨cnt', mV', hT', mw⟩
            · rw [hObj] at hStep; cases hStep
            · rw [hObj] at hStep
              dsimp only at hStep
              rcases hMw : khStrictSetForceOpt (khReifyPair khReifyNat khPingBigNat) mwTr (khEncodeInt d.h) (some (d.objs.length, mw)) with
                _ | mwTr'
              · rw [hMw] at hStep; cases hStep
              · rw [hMw] at hStep
                have hInv' := h_objLoop_inv d.objs ms 0 cnt mV hT 0 cnt' mV' hT' mw hInv hObj
                exact ih (addDegMs ms d) cnt' mV' hT' mwTr' cntOut mVOut mwOut hInv' hStep

  have hInvBase : InternInv [] 0 (khVec256Const []) .empty := by
    refine ⟨List.nodup_nil, rfl, by omega, fun _ hi => by omega, fun hk p => ?_⟩
    change p ∈ (none : Option (List (KhMatching × ℕ))).getD [] ↔ _
    simp
  obtain ⟨_, hAllNd, hNMsEq, hNMsLe, hMVecGetD, _⟩ :=
    h_internLoop (degsL ++ degsR) [] 0 (khVec256Const []) .empty .empty nMs mVec mwDummy hInvBase hIntern
  change allMs.Nodup at hAllNd
  change nMs = allMs.length at hNMsEq
  change ∀ i < nMs, khVec256Get mVec i = allMs.getD i [] at hMVecGetD

  
  have h_addObj_sub : ∀ (ms : List KhMatching) (o : KhMatching × ℤ) (x : KhMatching),
      x ∈ ms → x ∈ addObjMs ms o := by
    intro ms o x hx
    dsimp only [addObjMs]
    split_ifs
    · exact hx
    · exact List.mem_append_left _ hx
  have h_addObj_self : ∀ (ms : List KhMatching) (o : KhMatching × ℤ), o.1 ∈ addObjMs ms o := by
    intro ms o
    dsimp only [addObjMs]
    split_ifs with hAny
    · obtain ⟨y, hyMem, hyEq⟩ := List.any_eq_true.mp hAny
      exact (hMatchEq o.1 y).mp hyEq ▸ hyMem
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have h_foldObj_sub : ∀ (os : List (KhMatching × ℤ)) (ms : List KhMatching) (x : KhMatching),
      x ∈ ms → x ∈ os.foldl addObjMs ms := by
    intro os
    induction os with
    | nil => intro ms x hx; exact hx
    | cons o rest ih => intro ms x hx; exact ih _ x (h_addObj_sub ms o x hx)
  have h_foldObj_mem : ∀ (os : List (KhMatching × ℤ)) (ms : List KhMatching) (o : KhMatching × ℤ),
      o ∈ os → o.1 ∈ os.foldl addObjMs ms := by
    intro os
    induction os with
    | nil => intro _ _ h; cases h
    | cons o0 rest ih =>
        intro ms o ho
        rcases List.mem_cons.mp ho with rfl | hMem
        · exact h_foldObj_sub rest (addObjMs ms o) o.1 (h_addObj_self ms o)
        · exact ih (addObjMs ms o0) o hMem
  have h_foldDeg_sub : ∀ (ds : List KhTangleDeg) (ms : List KhMatching) (x : KhMatching),
      x ∈ ms → x ∈ ds.foldl addDegMs ms := by
    intro ds
    induction ds with
    | nil => intro ms x hx; exact hx
    | cons d rest ih => intro ms x hx; exact ih _ x (h_foldObj_sub d.objs ms x hx)
  have h_foldDeg_mem : ∀ (ds : List KhTangleDeg) (ms : List KhMatching) (d : KhTangleDeg) (o : KhMatching × ℤ),
      d ∈ ds → o ∈ d.objs → o.1 ∈ ds.foldl addDegMs ms := by
    intro ds
    induction ds with
    | nil => intro _ _ _ h _; cases h
    | cons d0 rest ih =>
        intro ms d o hd ho
        rcases List.mem_cons.mp hd with rfl | hdMem
        · exact h_foldDeg_sub rest (addDegMs ms d) o.1 (h_foldObj_mem d.objs ms o ho)
        · exact ih (addDegMs ms d0) d o hdMem ho
  have h_allMs_mem : ∀ (d : KhTangleDeg) (o : KhMatching × ℤ),
      d ∈ degsL ++ degsR → o ∈ d.objs → o.1 ∈ allMs :=
    fun d o hd ho => h_foldDeg_mem (degsL ++ degsR) [] d o hd ho

  
  have h_mTrie_pref : ∀ k ≤ allMs.length, ∀ mid : ℕ,
      khTrieGet ((List.range k).foldl (fun tr i => khTrieSet tr i (allMs[i]?)) .empty) mid =
        if mid < k then some (allMs.getD mid []) else none := by
    intro k hk
    induction k with
    | zero =>
        intro mid
        simp [khTrieGet]
    | succ k ih =>
        intro mid
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hTF_getSet]
        by_cases hmk : mid = k
        · subst hmk
          have hkLt : mid < allMs.length := by omega
          simp only [↓reduceIte, Nat.lt_succ_self, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hkLt, Option.getD_some]
        · simp only [hmk, ↓reduceIte, ih (by omega)]
          by_cases hlt : mid < k
          · have hlt' : mid < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ (mid < k + 1) := by omega
            simp [hlt, hlt']

  have hMVec_eq_mTrie : ∀ mid < nMs, khVec256Get mVec mid = (khTrieGet P.mTrie mid).getD [] := by
    intro mid hmid
    have hmP : P.mTrie = (List.range allMs.length).foldl (fun tr i => khTrieSet tr i (allMs[i]?)) .empty := rfl
    rw [hmP, h_mTrie_pref allMs.length (le_refl _) mid]
    have hmid' : mid < allMs.length := by omega
    simp only [hmid', ↓reduceIte, Option.getD_some]
    exact hMVecGetD mid hmid

  
  have h_hashTbl_spec : ∀ k ≤ nMs, ∀ (hk : ℕ) (p : KhMatching × ℕ),
      p ∈ (khTrieGet ((List.range k).foldl (fun hT i =>
        let M := khVec256Get mVec i
        let hk0 := khHashMatchingAux M 7
        let bkt := (khTrieGet hT hk0).getD []
        khTrieSet hT hk0 (some ((M, i) :: bkt))) .empty) hk).getD [] ↔
        (p.2 < k ∧ allMs.getD p.2 [] = p.1 ∧ khHashMatchingAux p.1 7 = hk) := by
    intro k hkLe
    induction k with
    | zero =>
        intro hk p
        change p ∈ (none : Option (List (KhMatching × ℕ))).getD [] ↔ _
        simp
    | succ k ih =>
        intro hk p
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        rw [hTF_getSet]
        have hmV_k : khVec256Get mVec k = allMs.getD k [] := hMVecGetD k (by omega)
        rw [hmV_k]
        by_cases hkh : hk = khHashMatchingAux (allMs.getD k []) 7
        · subst hkh
          simp only [↓reduceIte, Option.getD_some, List.mem_cons]
          rw [ih (by omega)]
          constructor
          · rintro (rfl | ⟨h1, h2, h3⟩)
            · exact ⟨by omega, rfl, rfl⟩
            · exact ⟨by omega, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩
            by_cases hpk : p.2 = k
            · left
              rcases p with ⟨pm, pid⟩
              dsimp only at hpk h2 ⊢
              subst hpk; subst h2; rfl
            · right
              exact ⟨by omega, h2, h3⟩
        · simp only [hkh, ↓reduceIte]
          rw [ih (by omega)]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨by omega, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩
            have hpk : p.2 ≠ k := by
              intro heq
              rw [heq] at h2
              rw [← h2] at h3
              exact hkh h3.symm
            exact ⟨by omega, h2, h3⟩

  have h_hashTbl_eq : khPairHashTbl nMs mVec =
      (List.range nMs).foldl (fun hT i =>
        let M := khVec256Get mVec i
        let hk0 := khHashMatchingAux M 7
        let bkt := (khTrieGet hT hk0).getD []
        khTrieSet hT hk0 (some ((M, i) :: bkt))) .empty := by
    unfold khPairHashTbl
    rw [hFoldlOpt khReifyTrie (@hR_trie _)]
    congr 1
    funext hT i
    dsimp only
    rw [hGetFast, hStrictSet _ _ _ _ hR_bkt]

  have h_allMs_inj : ∀ i < allMs.length, ∀ j < allMs.length,
      allMs.getD i [] = allMs.getD j [] → i = j := by
    intro i hi j hj hEq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hEq
    exact (hAllNd.getElem_inj_iff (hi := hi) (hj := hj)).mp hEq

  have h_lookup_eq_mIdx : ∀ M ∈ allMs,
      khPairLookupMid (khPairHashTbl nMs mVec) M = mIdxOf M ∧ mIdxOf M < nMs := by
    intro M hMem
    obtain ⟨i0, hi0, hMi0⟩ := List.mem_iff_getElem.mp hMem
    have hGetDi0 : allMs.getD i0 [] = M := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, Option.getD_some, hMi0]
    have hMIdx : mIdxOf M = i0 := by
      dsimp only [mIdxOf]
      cases hf : (List.range allMs.length).find? (fun i => khMatchingEq (allMs.getD i []) M) with
      | none =>
          exfalso
          exact List.find?_eq_none.mp hf i0 (List.mem_range.mpr hi0)
            ((hMatchEq _ M).mpr hGetDi0)
      | some i1 =>
          have hi1 : i1 < allMs.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          have hFound1 := List.find?_some hf
          have hEq1 : allMs.getD i1 [] = M := (hMatchEq _ M).mp hFound1
          exact h_allMs_inj i1 hi1 i0 hi0 (hEq1.trans hGetDi0.symm)
    have hLookup : khPairLookupMid (khPairHashTbl nMs mVec) M = i0 := by
      unfold khPairLookupMid
      dsimp only
      rw [hGetFast, h_hashTbl_eq]
      let hk := khHashMatchingAux M 7
      let bkt := (khTrieGet ((List.range nMs).foldl (fun hT i =>
        let M0 := khVec256Get mVec i
        let hk0 := khHashMatchingAux M0 7
        khTrieSet hT hk0 (some ((M0, i) :: (khTrieGet hT hk0).getD []))) .empty) hk).getD []
      change (match bkt.find? (fun p => khMatchingEq M p.1) with | some (_, id) => id | none => 0) = i0
      cases hf : bkt.find? (fun p => khMatchingEq M p.1) with
      | none =>
          exfalso
          have hInBkt : (M, i0) ∈ bkt :=
            (h_hashTbl_spec nMs (le_refl _) hk (M, i0)).mpr ⟨by omega, hGetDi0, rfl⟩
          exact List.find?_eq_none.mp hf (M, i0) hInBkt ((hMatchEq M M).mpr rfl)
      | some pm_id =>
          rcases pm_id with ⟨pm, pid⟩
          have hInBkt : (pm, pid) ∈ bkt := List.mem_of_find?_eq_some hf
          have hFoundPm := List.find?_some hf
          dsimp only at hFoundPm
          have hMpm : M = pm := (hMatchEq M pm).mp hFoundPm
          obtain ⟨hPidLt, hPidGet, _⟩ := (h_hashTbl_spec nMs (le_refl _) hk (pm, pid)).mp hInBkt
          exact h_allMs_inj pid (by omega) i0 hi0 (hPidGet.trans (hMpm.symm.trans hGetDi0.symm))
    rw [hMIdx, hLookup]
    exact ⟨rfl, by omega⟩

  
  have h_oLoop_spec : ∀ (os : List (KhMatching × ℤ)) (idx mw mwOut : ℕ),
      (∀ o ∈ os, o.1 ∈ allMs) →
      (∀ m ≥ 16 * idx, mw.testBit m = false) →
      khPairOLoop (khPairHashTbl nMs mVec) idx os mw = some mwOut →
      (∀ q < idx, Nat.land (Nat.shiftRight mwOut (Nat.shiftLeft q 4)) 65535 =
        Nat.land (Nat.shiftRight mw (Nat.shiftLeft q 4)) 65535) ∧
      (∀ r < os.length,
        Nat.land (Nat.shiftRight mwOut (Nat.shiftLeft (idx + r) 4)) 65535 =
          mIdxOf (os.getD r ([], 0)).1 ∧
        mIdxOf (os.getD r ([], 0)).1 < nMs) := by
    intro os
    induction os with
    | nil =>
        intro idx mw mwOut _ _ hStep
        unfold khPairOLoop at hStep
        rw [← hR_big mw mwOut hStep]
        exact ⟨fun _ _ => rfl, fun _ hr => by simp at hr⟩
    | cons o rest ih =>
        rcases o with ⟨M, qObj⟩
        intro idx mw mwOut hMemOs hBits hStep
        unfold khPairOLoop at hStep
        dsimp only at hStep
        let mid := khPairLookupMid (khPairHashTbl nMs mVec) M
        let mw' := Nat.lor mw (Nat.shiftLeft mid (Nat.shiftLeft idx 4))
        rcases hri : khReifyNat (Nat.add idx 1) with _ | idx'
        · rw [hri] at hStep; cases hStep
        · rcases hrw : khPingBigNat mw' with _ | mwF
          · rw [hri, hrw] at hStep; cases hStep
          · rw [hri, hrw] at hStep
            have hidx' : idx' = idx + 1 := hR_nat _ _ hri
            have hmwF : mwF = mw' := hR_big _ _ hrw
            subst hidx'; subst hmwF
            obtain ⟨hMidEq, hMidLt⟩ := h_lookup_eq_mIdx M (hMemOs (M, qObj) List.mem_cons_self)
            have hMidValLt : mid < 65536 := by dsimp [mid]; rw [hMidEq]; omega
            have hClear : ∀ k < 16, mw.testBit (16 * idx + k) = false :=
              fun k _ => hBits (16 * idx + k) (by omega)
            have hBits' : ∀ m ≥ 16 * (idx + 1), mw'.testBit m = false :=
              hBitOr16 mw idx mid hMidValLt hBits
            obtain ⟨ihPre, ihSuf⟩ :=
              ih (idx + 1) mw' mwOut (fun x hx => hMemOs x (List.mem_cons_of_mem _ hx)) hBits' hStep
            refine ⟨?_, ?_⟩
            · intro q hq
              rw [ihPre q (by omega), hLane16 mw idx mid q hMidValLt hClear, if_neg (by omega)]
            · intro r hr
              cases r with
              | zero =>
                  simp only [Nat.add_zero, List.getD_cons_zero]
                  rw [ihPre idx (by omega), hLane16 mw idx mid idx hMidValLt hClear, if_pos rfl]
                  exact ⟨hMidEq, hMidLt⟩
              | succ r' =>
                  simp only [List.length_cons] at hr
                  have hEqAdd : idx + (r' + 1) = (idx + 1) + r' := by omega
                  rw [hEqAdd, List.getD_cons_succ]
                  exact ihSuf r' (by omega)

  have h_dLoop_pres : ∀ (ds : List KhTangleDeg) (tr trOut : KhNatTrie (ℕ × ℕ)) (z : ℤ),
      (∀ d ∈ ds, d.h ≠ z) →
      khPairDLoop (khPairHashTbl nMs mVec) ds tr = some trOut →
      khTrieGet trOut (khEncodeInt z) = khTrieGet tr (khEncodeInt z) := by
    intro ds
    induction ds with
    | nil =>
        intro tr trOut z _ hStep
        unfold khPairDLoop at hStep
        rw [← Option.some.inj hStep]
    | cons d rest ih =>
        intro tr trOut z hNe hStep
        unfold khPairDLoop at hStep
        dsimp only at hStep
        cases hBle : Nat.ble d.objs.length 4096 with
        | false => rw [hBle] at hStep; cases hStep
        | true =>
            rw [hBle] at hStep; dsimp only at hStep
            rcases hOL : khPairOLoop (khPairHashTbl nMs mVec) 0 d.objs 0 with _ | mw
            · rw [hOL] at hStep; cases hStep
            · rw [hOL] at hStep; dsimp only at hStep
              rcases hSet : khStrictSetForceOpt (khReifyPair khReifyNat khPingBigNat) tr (khEncodeInt d.h) (some (d.objs.length, mw)) with _ | tr'
              · rw [hSet] at hStep; cases hStep
              · rw [hSet] at hStep
                rw [ih tr' trOut z (fun x hx => hNe x (List.mem_cons_of_mem _ hx)) hStep,
                    hStrictSetForceOpt _ tr tr' _ _ hR_np hSet, hTF_getSet,
                    if_neg (fun heq => hNe d List.mem_cons_self (hTF_encInj heq.symm))]

  have h_dLoop_spec : ∀ (ds : List KhTangleDeg) (tr trOut : KhNatTrie (ℕ × ℕ)),
      (ds.map KhTangleDeg.h).Nodup →
      (∀ d ∈ ds, ∀ o ∈ d.objs, o.1 ∈ allMs) →
      khPairDLoop (khPairHashTbl nMs mVec) ds tr = some trOut →
      (∀ z : ℤ, (∀ d ∈ ds, d.h ≠ z) → khTrieGet trOut (khEncodeInt z) = khTrieGet tr (khEncodeInt z)) ∧
      (∀ d ∈ ds, ∃ mw,
        khTrieGet trOut (khEncodeInt d.h) = some (d.objs.length, mw) ∧
        d.objs.length ≤ 4096 ∧
        ∀ i < d.objs.length,
          Nat.land (Nat.shiftRight mw (Nat.shiftLeft i 4)) 65535 = mIdxOf (d.objs.getD i ([], 0)).1 ∧
          mIdxOf (d.objs.getD i ([], 0)).1 < nMs) := by
    intro ds
    induction ds with
    | nil =>
        intro tr trOut _ _ hStep
        unfold khPairDLoop at hStep
        rw [← Option.some.inj hStep]
        exact ⟨fun _ _ => rfl, fun _ hd => by cases hd⟩
    | cons d rest ih =>
        intro tr trOut hNd hMem hStep
        have hStepOrig := hStep
        unfold khPairDLoop at hStep
        dsimp only at hStep
        rw [List.map_cons, List.nodup_cons] at hNd
        rcases hNd with ⟨hNotInRest, hNdRest⟩
        cases hBle : Nat.ble d.objs.length 4096 with
        | false => rw [hBle] at hStep; cases hStep
        | true =>
            rw [hBle] at hStep; dsimp only at hStep
            rcases hOL : khPairOLoop (khPairHashTbl nMs mVec) 0 d.objs 0 with _ | mw
            · rw [hOL] at hStep; cases hStep
            · rw [hOL] at hStep; dsimp only at hStep
              rcases hSet : khStrictSetForceOpt (khReifyPair khReifyNat khPingBigNat) tr (khEncodeInt d.h) (some (d.objs.length, mw)) with _ | tr'
              · rw [hSet] at hStep; cases hStep
              · rw [hSet] at hStep
                obtain ⟨_, ihFound⟩ :=
                  ih tr' trOut hNdRest (fun x hx => hMem x (List.mem_cons_of_mem _ hx)) hStep
                refine ⟨fun z hNe => h_dLoop_pres (d :: rest) tr trOut z hNe hStepOrig, ?_⟩
                intro d0 hd0
                rcases List.mem_cons.mp hd0 with rfl | hdRest
                · refine ⟨mw, ?_, Nat.ble_eq.mp hBle, ?_⟩
                  · have hNeRest : ∀ x ∈ rest, x.h ≠ d0.h :=
                      fun x hx heq => hNotInRest (heq ▸ List.mem_map_of_mem hx)
                    rw [h_dLoop_pres rest tr' trOut d0.h hNeRest hStep,
                        hStrictSetForceOpt _ tr tr' _ _ hR_np hSet, hTF_getSet, if_pos rfl]
                  · obtain ⟨_, hLanes⟩ := h_oLoop_spec d0.objs 0 0 mw
                      (hMem d0 List.mem_cons_self) (fun m _ => Nat.zero_testBit m) hOL
                    intro i hi
                    simpa using hLanes i hi
                · exact ihFound d0 hdRest

  
  have h_midInner : ∀ (enc : ℕ) (objs : List (KhMatching × ℤ)) (k : ℕ), k ≤ objs.length →
      ∀ (tr : KhNatTrie (KhNatTrie ℕ)) (enc' j : ℕ),
        khTrieGet2 ((List.range k).foldl (fun tr' i =>
          khTrieSet2 tr' enc i (some (mIdxOf (objs.getD i ([], 0)).1))) tr) enc' j =
        if enc' = enc ∧ j < k then some (mIdxOf (objs.getD j ([], 0)).1) else khTrieGet2 tr enc' j := by
    intro enc objs k hk
    induction k with
    | zero =>
        intro tr enc' j
        simp
    | succ k ih =>
        intro tr enc' j
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hTF_getSet2,
            ih (by omega)]
        by_cases he : enc' = enc
        · subst he
          by_cases hjk : j = k
          · subst hjk; simp
          · by_cases hlt : j < k
            · have hlt' : j < k + 1 := by omega
              simp [hjk, hlt, hlt']
            · have hlt' : ¬ (j < k + 1) := by omega
              simp [hjk, hlt, hlt']
        · simp [he]

  have h_midFold_pres : ∀ (ds : List KhTangleDeg) (tr : KhNatTrie (KhNatTrie ℕ)) (z : ℤ) (j : ℕ),
      (∀ d ∈ ds, d.h ≠ z) →
      khTrieGet2 (ds.foldl (fun tr0 d =>
        (List.range d.objs.length).foldl (fun tr' i =>
          khTrieSet2 tr' (khEncodeInt d.h) i (some (mIdxOf (d.objs.getD i ([], 0)).1))) tr0) tr)
        (khEncodeInt z) j = khTrieGet2 tr (khEncodeInt z) j := by
    intro ds
    induction ds with
    | nil => intro tr z j _; rfl
    | cons d rest ih =>
        intro tr z j hNe
        simp only [List.foldl_cons]
        rw [ih _ z j (fun x hx => hNe x (List.mem_cons_of_mem _ hx)),
            h_midInner (khEncodeInt d.h) d.objs d.objs.length (le_refl _),
            if_neg (fun h => hNe d List.mem_cons_self (hTF_encInj h.1.symm))]

  have h_midFold_spec : ∀ (ds : List KhTangleDeg) (tr : KhNatTrie (KhNatTrie ℕ)),
      (ds.map KhTangleDeg.h).Nodup →
      ∀ d ∈ ds, ∀ i < d.objs.length,
        khTrieGet2 (ds.foldl (fun tr0 d1 =>
          (List.range d1.objs.length).foldl (fun tr' k =>
            khTrieSet2 tr' (khEncodeInt d1.h) k (some (mIdxOf (d1.objs.getD k ([], 0)).1))) tr0) tr)
          (khEncodeInt d.h) i = some (mIdxOf (d.objs.getD i ([], 0)).1) := by
    intro ds
    induction ds with
    | nil => intro _ _ _ hd _; cases hd
    | cons d0 rest ih =>
        intro tr hNd d hd i hi
        rw [List.map_cons, List.nodup_cons] at hNd
        rcases hNd with ⟨hNotIn, hNdRest⟩
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hd with rfl | hdRest
        · rw [h_midFold_pres rest _ d.h i (fun x hx heq => hNotIn (heq ▸ List.mem_map_of_mem hx)),
              h_midInner (khEncodeInt d.h) d.objs d.objs.length (le_refl _),
              if_pos ⟨rfl, hi⟩]
        · exact ih _ hNdRest d hdRest i hi

  obtain ⟨hMidL_none, hMidL_some⟩ :=
    h_dLoop_spec degsL .empty midLMap hNodupL
      (fun d hd o ho => h_allMs_mem d o (List.mem_append_left _ hd) ho) hMidL
  obtain ⟨hMidR_none, hMidR_some⟩ :=
    h_dLoop_spec degsR .empty midRMap hNodupR
      (fun d hd o ho => h_allMs_mem d o (List.mem_append_right _ hd) ho) hMidR

  have hMidL_conj : ∀ a : ℤ,
      ((khTrieGet midLMap (khEncodeInt a)).isSome = true ↔ ∃ d ∈ degsL, d.h = a) ∧
      (∀ d ∈ degsL, d.h = a → ∃ mwL,
        khTrieGet midLMap (khEncodeInt a) = some (d.objs.length, mwL) ∧
        d.objs.length ≤ 4096 ∧
        ∀ iL < d.objs.length,
          Nat.land (Nat.shiftRight mwL (Nat.shiftLeft iL 4)) 65535 =
            (khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0 ∧
          (khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0 < nMs) := by
    intro a
    refine ⟨?_, ?_⟩
    · constructor
      · intro hSome
        by_contra hNo
        push_neg at hNo
        rw [hMidL_none a hNo] at hSome
        cases hSome
      · rintro ⟨d, hd, rfl⟩
        obtain ⟨mwL, hEq, _, _⟩ := hMidL_some d hd
        rw [hEq]; rfl
    · intro d hd hda
      subst hda
      obtain ⟨mwL, hEq, hLen, hLanes⟩ := hMidL_some d hd
      refine ⟨mwL, hEq, hLen, fun iL hiL => ?_⟩
      have hMidP : khTrieGet2 P.midLTrie (khEncodeInt d.h) iL = some (mIdxOf (d.objs.getD iL ([], 0)).1) :=
        h_midFold_spec degsL .empty hNodupL d hd iL hiL
      rw [hMidP, Option.getD_some]
      exact hLanes iL hiL

  have hMidR_conj : ∀ b : ℤ,
      ((khTrieGet midRMap (khEncodeInt b)).isSome = true ↔ ∃ d ∈ degsR, d.h = b) ∧
      (∀ d ∈ degsR, d.h = b → ∃ mwR,
        khTrieGet midRMap (khEncodeInt b) = some (d.objs.length, mwR) ∧
        d.objs.length ≤ 4096 ∧
        ∀ iR < d.objs.length,
          Nat.land (Nat.shiftRight mwR (Nat.shiftLeft iR 4)) 65535 =
            (khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0 ∧
          (khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0 < nMs) := by
    intro b
    refine ⟨?_, ?_⟩
    · constructor
      · intro hSome
        by_contra hNo
        push_neg at hNo
        rw [hMidR_none b hNo] at hSome
        cases hSome
      · rintro ⟨d, hd, rfl⟩
        obtain ⟨mwR, hEq, _, _⟩ := hMidR_some d hd
        rw [hEq]; rfl
    · intro d hd hdb
      subst hdb
      obtain ⟨mwR, hEq, hLen, hLanes⟩ := hMidR_some d hd
      refine ⟨mwR, hEq, hLen, fun iR hiR => ?_⟩
      have hMidP : khTrieGet2 P.midRTrie (khEncodeInt d.h) iR = some (mIdxOf (d.objs.getD iR ([], 0)).1) :=
        h_midFold_spec degsR .empty hNodupR d hd iR hiR
      rw [hMidP, Option.getD_some]
      exact hLanes iR hiR

  
  let stepOutEdge (enc : ℕ) (tr : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))))
      (e : (ℕ × ℕ) × KhCobLinComb) : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))) :=
    let ((s, j), lc) := e
    khTrieSet2 tr enc s (some ((j, lc) :: (khTrieGet2 tr enc s).getD []))

  have h_outEdge_fold : ∀ (diff : List ((ℕ × ℕ) × KhCobLinComb)) (enc : ℕ)
      (tr : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))),
      (∀ enc' idx, enc' ≠ enc → khTrieGet2 (diff.foldl (stepOutEdge enc) tr) enc' idx = khTrieGet2 tr enc' idx) ∧
      (∀ idx : ℕ, (khTrieGet2 (diff.foldl (stepOutEdge enc) tr) enc idx).getD [] =
        (((diff.filter (fun e => Nat.beq e.1.1 idx)).map (fun e => (e.1.2, e.2)))).reverse ++
          (khTrieGet2 tr enc idx).getD []) := by
    intro diff enc
    induction diff with
    | nil =>
        intro tr
        exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
    | cons e rest ih =>
        rcases e with ⟨⟨s, j⟩, lc⟩
        intro tr
        simp only [List.foldl_cons]
        obtain ⟨ihNe, ihEq⟩ := ih (stepOutEdge enc tr ((s, j), lc))
        refine ⟨?_, ?_⟩
        · intro enc' idx hne
          rw [ihNe enc' idx hne]
          dsimp only [stepOutEdge]
          rw [hTF_getSet2, if_neg (fun h => hne h.1)]
        · intro idx
          rw [ihEq idx]
          dsimp only [stepOutEdge]
          rw [hTF_getSet2]
          cases hbeq : Nat.beq s idx with
          | false =>
              have hne : idx ≠ s := fun heq => by rw [heq, Nat.beq_refl] at hbeq; cases hbeq
              simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte, hne, and_false]
          | true =>
              have heq : idx = s := (Nat.beq_eq.mp hbeq).symm
              subst heq
              simp only [List.filter_cons, hbeq, ↓reduceIte, true_and,
                Option.getD_some, List.map_cons, List.reverse_cons, List.append_assoc,
                List.singleton_append]

  have h_outDeg_pres : ∀ (skip : KhTangleDeg → Bool) (ds : List KhTangleDeg)
      (tr : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))) (z : ℤ) (idx : ℕ),
      (∀ d ∈ ds, skip d = true ∨ d.h ≠ z) →
      khTrieGet2 (ds.foldl (fun t d => if skip d then t else d.diff.foldl (stepOutEdge (khEncodeInt d.h)) t) tr)
        (khEncodeInt z) idx = khTrieGet2 tr (khEncodeInt z) idx := by
    intro skip ds
    induction ds with
    | nil => intro tr z idx _; rfl
    | cons d rest ih =>
        intro tr z idx hCond
        simp only [List.foldl_cons]
        rw [ih _ z idx (fun x hx => hCond x (List.mem_cons_of_mem _ hx))]
        cases hsk : skip d with
        | true => simp
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rcases hCond d List.mem_cons_self with hTrue | hNe
            · rw [hsk] at hTrue; cases hTrue
            · exact (h_outEdge_fold d.diff (khEncodeInt d.h) tr).1 (khEncodeInt z) idx
                (fun heq => hNe (hTF_encInj heq.symm))

  have h_outDeg_spec : ∀ (skip : KhTangleDeg → Bool) (ds : List KhTangleDeg)
      (tr : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))) (z : ℤ) (idx : ℕ),
      (ds.map KhTangleDeg.h).Nodup →
      (khTrieGet2 tr (khEncodeInt z) idx).getD [] = [] →
      (khTrieGet2 (ds.foldl (fun t d => if skip d then t else d.diff.foldl (stepOutEdge (khEncodeInt d.h)) t) tr)
        (khEncodeInt z) idx).getD [] =
      match ds.find? (fun d => khIntEq d.h z) with
      | none => []
      | some d =>
          if skip d then []
          else (((d.diff.filter (fun e => Nat.beq e.1.1 idx)).map (fun e => (e.1.2, e.2)))).reverse := by
    intro skip ds
    induction ds with
    | nil =>
        intro tr z idx _ hEmpty
        simpa using hEmpty
    | cons d rest ih =>
        intro tr z idx hNd hEmpty
        rw [List.map_cons, List.nodup_cons] at hNd
        rcases hNd with ⟨hNotIn, hNdRest⟩
        simp only [List.foldl_cons, List.find?_cons]
        cases hdz : khIntEq d.h z with
        | true =>
            have hEqZ : d.h = z := (hTF_intEq d.h z).mp hdz
            subst hEqZ
            have hNeRest : ∀ x ∈ rest, skip x = true ∨ x.h ≠ d.h :=
              fun x hx => Or.inr (fun heq => hNotIn (heq ▸ List.mem_map_of_mem hx))
            rw [h_outDeg_pres skip rest _ d.h idx hNeRest]
            cases hsk : skip d with
            | true => simp [hsk, hEmpty]
            | false =>
                simp only [hsk, Bool.false_eq_true, ↓reduceIte]
                rw [(h_outEdge_fold d.diff (khEncodeInt d.h) tr).2 idx, hEmpty, List.append_nil]
        | false =>
            have hNeZ : d.h ≠ z := fun heq => by rw [(hTF_intEq d.h z).mpr heq] at hdz; cases hdz
            apply ih _ z idx hNdRest
            cases hsk : skip d with
            | true => simp only [hsk, ↓reduceIte]; exact hEmpty
            | false =>
                simp only [hsk, Bool.false_eq_true, ↓reduceIte]
                rw [(h_outEdge_fold d.diff (khEncodeInt d.h) tr).1 (khEncodeInt z) idx
                  (fun heq => hNeZ (hTF_encInj heq.symm))]
                exact hEmpty

  have hOutR_conj : ∀ (b : ℤ) (iR : ℕ),
      (khTrieGet2 P.outRTrie (khEncodeInt b) iR).getD [] =
        (((khGetDiff TR b).filter (fun e => Nat.beq e.1.1 iR)).map (fun e => (e.1.2, e.2))).reverse := by
    intro b iR
    have hEqOutR : P.outRTrie =
        degsR.foldl (fun t d => if (fun _ => false) d then t else d.diff.foldl (stepOutEdge (khEncodeInt d.h)) t) .empty := by
      simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hEqOutR, h_outDeg_spec (fun _ => false) degsR .empty b iR hNodupR rfl]
    unfold khGetDiff
    dsimp only [degsR]
    cases TR.degs.find? (fun d => khIntEq d.h b) <;> simp

  have h_find_filter : ∀ (xs : List KhTangleDeg) (p : KhTangleDeg → Bool) (a : ℤ),
      (∀ d : KhTangleDeg, d.h = a → p d = true) →
      xs.find? (fun d => khIntEq d.h a) = (xs.filter p).find? (fun d => khIntEq d.h a) := by
    intro xs p a hp
    induction xs with
    | nil => rfl
    | cons d rest ih =>
        cases hda : khIntEq d.h a with
        | true =>
            have hpd : p d = true := hp d ((hTF_intEq d.h a).mp hda)
            simp only [List.find?_cons, List.filter_cons, hpd, ↓reduceIte, hda]
        | false =>
            cases hpd : p d with
            | true => simp only [List.find?_cons, List.filter_cons, hpd, ↓reduceIte, hda, ih]
            | false => simp only [List.find?_cons, List.filter_cons, hpd, Bool.false_eq_true, ↓reduceIte, hda, ih]

  have hOutL_conj : ∀ (a : ℤ) (iL : ℕ),
      (khTrieGet2 P.outLTrie (khEncodeInt a) iL).getD [] =
        if hL_lo ≤ a ∧ a + 1 ≤ hL_hi then
          (((khGetDiff TL a).filter (fun e => Nat.beq e.1.1 iL)).map (fun e => (e.1.2, e.2))).reverse
        else [] := by
    intro a iL
    have hEqOutL : P.outLTrie =
        degsL.foldl (fun t d => if khIntEq d.h hL_hi then t else d.diff.foldl (stepOutEdge (khEncodeInt d.h)) t) .empty := rfl
    rw [hEqOutL]
    by_cases hWin : hL_lo ≤ a ∧ a + 1 ≤ hL_hi
    · rw [if_pos hWin, h_outDeg_spec (fun d => khIntEq d.h hL_hi) degsL .empty a iL hNodupL rfl]
      have hpA : ∀ d : KhTangleDeg, d.h = a → (khIntLe hL_lo d.h && khIntLe d.h hL_hi) = true := by
        intro d hd
        rw [hd, Bool.and_eq_true, hTF_intLe, hTF_intLe]
        omega
      unfold khGetDiff
      rw [h_find_filter TL.degs (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi) a hpA]
      dsimp only [degsL]
      cases hf : (TL.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)).find? (fun d => khIntEq d.h a) with
      | none => simp
      | some d =>
          have hFound := List.find?_some hf
          have hda : d.h = a := (hTF_intEq d.h a).mp hFound
          have hNotHi : khIntEq d.h hL_hi = false := by
            rw [Bool.eq_false_iff, Ne, hTF_intEq]; omega
          simp [hNotHi]
    · rw [if_neg hWin]
      have hSkipOrNe : ∀ d ∈ degsL, khIntEq d.h hL_hi = true ∨ d.h ≠ a := by
        intro d hd
        have hdF := (List.mem_filter.mp hd).2
        rw [Bool.and_eq_true, hTF_intLe, hTF_intLe] at hdF
        by_cases hhi : d.h = hL_hi
        · exact Or.inl ((hTF_intEq d.h hL_hi).mpr hhi)
        · exact Or.inr (fun hda => hWin ⟨by omega, by omega⟩)
      rw [h_outDeg_pres (fun d => khIntEq d.h hL_hi) degsL .empty a iL hSkipOrNe]
      rfl

  
  
  
  let getM (mid : ℕ) : KhMatching := (khTrieGet P.mTrie mid).getD []
  let cycLenTrie : KhNatTrie (KhNatTrie ℕ) :=
    (List.range allMs.length).foldl (fun tr1 i =>
      let m1 := getM i
      (List.range allMs.length).foldl (fun tr2 j =>
        let m2 := getM j
        khTrieSet2 tr2 i j (some (khCyclesOfMatchings m1 m2).length)) tr1) .empty

  have h_cycInner : ∀ (i r2 : ℕ) (tr1 : KhNatTrie (KhNatTrie ℕ)) (p q : ℕ),
      khTrieGet2 ((List.range r2).foldl (fun tr2 j =>
        khTrieSet2 tr2 i j (some (khCyclesOfMatchings (getM i) (getM j)).length)) tr1) p q =
      if p = i ∧ q < r2 then some (khCyclesOfMatchings (getM i) (getM q)).length
      else khTrieGet2 tr1 p q := by
    intro i r2
    induction r2 with
    | zero => intro tr1 p q; simp
    | succ r2 ih =>
        intro tr1 p q
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hTF_getSet2, ih]
        by_cases hpi : p = i
        · subst hpi
          by_cases hqr : q = r2
          · subst hqr; simp
          · by_cases hlt : q < r2
            · have hlt' : q < r2 + 1 := by omega
              simp [hqr, hlt, hlt']
            · have hlt' : ¬ (q < r2 + 1) := by omega
              simp [hqr, hlt, hlt']
        · simp [hpi]

  have h_cycOuter : ∀ (r1 : ℕ) (p q : ℕ),
      khTrieGet2 ((List.range r1).foldl (fun tr1 i =>
        (List.range allMs.length).foldl (fun tr2 j =>
          khTrieSet2 tr2 i j (some (khCyclesOfMatchings (getM i) (getM j)).length)) tr1) .empty) p q =
      if p < r1 ∧ q < allMs.length then some (khCyclesOfMatchings (getM p) (getM q)).length
      else none := by
    intro r1
    induction r1 with
    | zero => intro p q; rfl
    | succ r1 ih =>
        intro p q
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h_cycInner, ih]
        by_cases hpr : p = r1
        · subst hpr
          by_cases hq : q < allMs.length <;> simp [hq]
        · by_cases hp : p < r1
          · have hp' : p < r1 + 1 := by omega
            simp [hpr, hp, hp']
          · have hp' : ¬ (p < r1 + 1) := by omega
            simp [hpr, hp, hp']

  have h_jLoop_spec : ∀ (m1 : KhMatching) (remJ j w wRow : ℕ),
      j + remJ = nMs →
      (∀ m ≥ 4 * j, w.testBit m = false) →
      khPairJLoop mVec m1 remJ j w = some wRow →
      (∀ q < j, Nat.land (Nat.shiftRight wRow (Nat.shiftLeft q 2)) 15 =
        Nat.land (Nat.shiftRight w (Nat.shiftLeft q 2)) 15) ∧
      (∀ q, j ≤ q → q < nMs →
        Nat.land (Nat.shiftRight wRow (Nat.shiftLeft q 2)) 15 =
          (khCyclesOfMatchings m1 (khVec256Get mVec q)).length ∧
        (khCyclesOfMatchings m1 (khVec256Get mVec q)).length ≤ 8) := by
    intro m1 remJ
    induction remJ with
    | zero =>
        intro j w wRow hj _ hStep
        unfold khPairJLoop at hStep
        rw [← hR_big w wRow hStep]
        exact ⟨fun _ _ => rfl, fun _ hge hlt => by omega⟩
    | succ remJ ih =>
        intro j w wRow hj hBits hStep
        unfold khPairJLoop at hStep
        dsimp only at hStep
        rw [hCycEq] at hStep
        let c := (khCyclesOfMatchings m1 (khVec256Get mVec j)).length
        cases hBle : Nat.ble c 8 with
        | false => rw [hBle] at hStep; cases hStep
        | true =>
            rw [hBle] at hStep; dsimp only at hStep
            let w' := Nat.lor w (Nat.shiftLeft c (Nat.shiftLeft j 2))
            rcases hrj : khReifyNat (Nat.add j 1) with _ | j'
            · rw [hrj] at hStep; cases hStep
            · rcases hrw : khPingBigNat w' with _ | wF
              · rw [hrj, hrw] at hStep; cases hStep
              · rw [hrj, hrw] at hStep
                have hj' : j' = j + 1 := hR_nat _ _ hrj
                have hwF : wF = w' := hR_big _ _ hrw
                subst hj'; subst hwF
                have hc8 : c ≤ 8 := Nat.ble_eq.mp hBle
                have hc16 : c < 16 := by omega
                have hClear : ∀ k < 4, w.testBit (4 * j + k) = false :=
                  fun k _ => hBits (4 * j + k) (by omega)
                obtain ⟨ihPre, ihSuf⟩ :=
                  ih (j + 1) w' wRow (by omega) (hBitOr4 w j c hc16 hBits) hStep
                refine ⟨?_, ?_⟩
                · intro q hq
                  rw [ihPre q (by omega), hLane4 w j c q hc16 hClear, if_neg (by omega)]
                · intro q hge hlt
                  by_cases hqj : q = j
                  · subst hqj
                    rw [ihPre q (by omega), hLane4 w q c q hc16 hClear, if_pos rfl]
                    exact ⟨rfl, hc8⟩
                  · exact ihSuf q (by omega) hlt

  have h_cycVec_loop : ∀ (remI i : ℕ) (cVec cycOut : KhVec256 ℕ),
      i + remI = nMs →
      khPairBuildCycVec nMs mVec remI i cVec = some cycOut →
      (∀ p < i, khVec256Get cycOut p = khVec256Get cVec p) ∧
      (∀ p, i ≤ p → p < nMs → ∀ q < nMs,
        Nat.land (Nat.shiftRight (khVec256Get cycOut p) (Nat.shiftLeft q 2)) 15 =
          (khCyclesOfMatchings (khVec256Get mVec p) (khVec256Get mVec q)).length ∧
        (khCyclesOfMatchings (khVec256Get mVec p) (khVec256Get mVec q)).length ≤ 8) := by
    intro remI
    induction remI with
    | zero =>
        intro i cVec cycOut hi hStep
        unfold khPairBuildCycVec at hStep
        rw [← Option.some.inj hStep]
        exact ⟨fun _ _ => rfl, fun _ hge hlt => by omega⟩
    | succ remI ih =>
        intro i cVec cycOut hi hStep
        unfold khPairBuildCycVec at hStep
        dsimp only at hStep
        rcases hJL : khPairJLoop mVec (khVec256Get mVec i) nMs 0 0 with _ | wRow
        · rw [hJL] at hStep; cases hStep
        · rw [hJL] at hStep; dsimp only at hStep
          rcases hSet : khVec256SetOpt khPingBigNat cVec i wRow with _ | cVec'
          · rw [hSet] at hStep; cases hStep
          · rcases hri : khReifyNat (Nat.add i 1) with _ | i'
            · rw [hSet, hri] at hStep; cases hStep
            · rw [hSet, hri] at hStep
              have hi' : i' = i + 1 := hR_nat _ _ hri
              subst hi'
              have hi256 : i < 256 := by omega
              obtain ⟨ihPre, ihSuf⟩ := ih (i + 1) cVec' cycOut (by omega) hStep
              obtain ⟨_, hRowSpec⟩ :=
                h_jLoop_spec (khVec256Get mVec i) nMs 0 0 wRow (by omega)
                  (fun m _ => Nat.zero_testBit m) hJL
              refine ⟨?_, ?_⟩
              · intro p hp
                rw [ihPre p (by omega),
                    hV256SetOpt khPingBigNat cVec cVec' i wRow hR_big hi256 hSet p (by omega),
                    if_neg (by omega)]
              · intro p hge hlt q hq
                by_cases hpi : p = i
                · subst hpi
                  rw [ihPre p (by omega),
                      hV256SetOpt khPingBigNat cVec cVec' p wRow hR_big hi256 hSet p hi256,
                      if_pos rfl]
                  exact hRowSpec q (by omega) hq
                · exact ihSuf p (by omega) hlt q hq

  have h_cycVec_spec : ∀ midL < nMs, ∀ midR < nMs,
      Nat.land (Nat.shiftRight (khVec256Get cycVec midL) (Nat.shiftLeft midR 2)) 15 =
        (khTrieGet2 cycLenTrie midL midR).getD 0 ∧
      (khTrieGet2 cycLenTrie midL midR).getD 0 ≤ 8 := by
    obtain ⟨_, hSuf⟩ := h_cycVec_loop nMs 0 (khVec256Const 0) cycVec (by omega) hCyc
    intro midL hL midR hR
    obtain ⟨hEq, hLe8⟩ := hSuf midL (by omega) hL midR hR
    rw [hMVec_eq_mTrie midL hL, hMVec_eq_mTrie midR hR] at hEq hLe8
    have hTrEq : khTrieGet2 cycLenTrie midL midR =
        some (khCyclesOfMatchings (getM midL) (getM midR)).length := by
      dsimp only [cycLenTrie]
      rw [h_cycOuter allMs.length midL midR, if_pos ⟨by omega, by omega⟩]
    rw [hTrEq, Option.getD_some]
    exact ⟨hEq, hLe8⟩

  
  have h_bits_mono : ∀ (reqPop baseGid bRem bits cnt bw added bwOut : ℕ)
      (bRev bList : List (ℕ × ℕ)),
      khPairBitsBuild reqPop baseGid bRem bits cnt bw bRev = some (added, bwOut, bList) →
      cnt ≤ added := by
    intro reqPop baseGid bRem
    induction bRem with
    | zero =>
        intro bits cnt bw added bwOut bRev bList hStep
        unfold khPairBitsBuild at hStep
        rcases hrc : khReifyNat cnt with _ | cF
        · rw [hrc] at hStep; cases hStep
        · rcases hrw : khPingBigNat bw with _ | bwF
          · rw [hrc, hrw] at hStep; cases hStep
          · rw [hrc, hrw] at hStep
            obtain ⟨ha, _⟩ := Prod.mk.inj (Option.some.inj hStep)
            rw [← ha, hR_nat cnt cF hrc]
    | succ bRem ih =>
        intro bits cnt bw added bwOut bRev bList hStep
        unfold khPairBitsBuild at hStep
        dsimp only at hStep
        cases hb : Nat.beq (khPopcountFast bits) reqPop with
        | false =>
            rw [hb] at hStep
            dsimp only at hStep
            rcases hrb : khReifyNat (Nat.add bits 1) with _ | bits'
            · rw [hrb] at hStep; cases hStep
            · rw [hrb] at hStep
              exact ih bits' cnt bw added bwOut bRev bList hStep
        | true =>
            rw [hb] at hStep
            dsimp only at hStep
            rcases hrb : khReifyNat (Nat.add bits 1) with _ | bits'
            · rw [hrb] at hStep; cases hStep
            · rcases hrc : khReifyNat (Nat.add cnt 1) with _ | cnt'
              · rw [hrb, hrc] at hStep; cases hStep
              · rcases hrw : khPingBigNat _ with _ | bwF
                · rw [hrb, hrc, hrw] at hStep; cases hStep
                · rcases hrg : khReifyNat (Nat.add baseGid cnt) with _ | gidF
                  · rw [hrb, hrc, hrw, hrg] at hStep; cases hStep
                  · rw [hrb, hrc, hrw, hrg] at hStep
                    have hcnt' : cnt' = cnt + 1 := hR_nat _ _ hrc
                    have hle := ih bits' cnt' bwF added bwOut _ bList hStep
                    omega

  let refBitsFold (reqPop baseGid k : ℕ) : ℕ × KhNatTrie ℕ :=
    (List.range k).foldl (fun (cnt, bm) bits =>
      if Nat.beq (khPopcount bits) reqPop then
        (cnt + 1, khTrieSet bm bits (some (baseGid + cnt)))
      else (cnt, bm)) (0, .empty)

  have h_refBits_step : ∀ (reqPop baseGid bits : ℕ),
      refBitsFold reqPop baseGid (bits + 1) =
        let prev := refBitsFold reqPop baseGid bits
        if Nat.beq (khPopcount bits) reqPop then
          (prev.1 + 1, khTrieSet prev.2 bits (some (baseGid + prev.1)))
        else prev := by
    intro reqPop baseGid bits
    dsimp only [refBitsFold]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

  have h_bits_loop : ∀ (reqPop baseGid c bRem bits cnt bw added bwOut : ℕ)
      (bRev bList : List (ℕ × ℕ)),
      c ≤ 8 →
      bits + bRem = 1 <<< c →
      (refBitsFold reqPop baseGid bits).1 = cnt →
      (bRev.reverse.map Prod.fst).Nodup →
      (∀ p ∈ bRev.reverse, p.1 < bits ∧ baseGid ≤ p.2 ∧ p.2 < baseGid + cnt) →
      bRev.reverse.map Prod.snd = (List.range cnt).map (fun k => baseGid + k) →
      (∀ b0 gid, (b0, gid) ∈ bRev.reverse ↔ khTrieGet (refBitsFold reqPop baseGid bits).2 b0 = some gid) →
      (baseGid + added ≤ 65534 →
        (∀ m ≥ 16 * bits, bw.testBit m = false) ∧
        (∀ b0 : ℕ,
          let sG1 := Nat.land (Nat.shiftRight bw (Nat.shiftLeft b0 4)) 65535
          if sG1 = 0 then khTrieGet (refBitsFold reqPop baseGid bits).2 b0 = none
          else khTrieGet (refBitsFold reqPop baseGid bits).2 b0 = some (sG1 - 1))) →
      khPairBitsBuild reqPop baseGid bRem bits cnt bw bRev = some (added, bwOut, bList) →
      (refBitsFold reqPop baseGid (1 <<< c)).1 = added ∧
      (bList.map Prod.fst).Nodup ∧ (bList.map Prod.snd).Nodup ∧
      bList.map Prod.snd = (List.range added).map (fun k => baseGid + k) ∧
      (∀ p ∈ bList, p.1 < 256 ∧ baseGid ≤ p.2 ∧ p.2 < baseGid + added) ∧
      (∀ b0 gid, (b0, gid) ∈ bList ↔ khTrieGet (refBitsFold reqPop baseGid (1 <<< c)).2 b0 = some gid) ∧
      (baseGid + added ≤ 65534 →
        (0 < added → bwOut ≠ 0) ∧
        ∀ b0 : ℕ,
          let sG1 := Nat.land (Nat.shiftRight bwOut (Nat.shiftLeft b0 4)) 65535
          if sG1 = 0 then khTrieGet (refBitsFold reqPop baseGid (1 <<< c)).2 b0 = none
          else khTrieGet (refBitsFold reqPop baseGid (1 <<< c)).2 b0 = some (sG1 - 1)) := by
    intro reqPop baseGid c bRem
    induction bRem with
    | zero =>
        intro bits cnt bw added bwOut bRev bList hc8 hSum hCnt hNd1 hBds hSnd hIff hBw hStep
        have h1c_le : 1 <<< c ≤ 256 := by
          rw [Nat.one_shiftLeft]
          exact Nat.pow_le_pow_right (by decide) hc8
        have hBitsEq : bits = 1 <<< c := by omega
        unfold khPairBitsBuild at hStep
        rcases hrc : khReifyNat cnt with _ | cF
        · rw [hrc] at hStep; cases hStep
        · rcases hrw : khPingBigNat bw with _ | bwF
          · rw [hrc, hrw] at hStep; cases hStep
          · rw [hrc, hrw] at hStep
            obtain ⟨ha, hEq2⟩ := Prod.mk.inj (Option.some.inj hStep)
            obtain ⟨hbw, hbl⟩ := Prod.mk.inj hEq2
            have hcEq : added = cnt := ha.symm.trans (hR_nat cnt cF hrc)
            have hbwEq : bwOut = bw := hbw.symm.trans (hR_big bw bwF hrw)
            subst hBitsEq; subst hcEq; subst hbwEq; subst hbl
            have hNd2 : (bRev.reverse.map Prod.snd).Nodup := by
              rw [hSnd]
              exact List.nodup_range.map (fun _ _ h => by omega)
            refine ⟨hCnt, hNd1, hNd2, hSnd, ?_, hIff, ?_⟩
            · intro p hp
              obtain ⟨h1, h2, h3⟩ := hBds p hp
              exact ⟨by omega, h2, h3⟩
            · intro hCap
              obtain ⟨_, hLaneBw⟩ := hBw hCap
              refine ⟨?_, hLaneBw⟩
              intro hPos hZero
              have hLenPos : 0 < bRev.reverse.length := by
                have hl : (bRev.reverse.map Prod.snd).length = added := by
                  rw [hSnd, List.length_map, List.length_range]
                rw [List.length_map] at hl; omega
              cases hbL : bRev.reverse with
              | nil => rw [hbL] at hLenPos; simp at hLenPos
              | cons p0 rest0 =>
                  have hp0Mem : p0 ∈ bRev.reverse := by rw [hbL]; exact List.mem_cons_self
                  have hGetSome : khTrieGet (refBitsFold reqPop baseGid (1 <<< c)).2 p0.1 = some p0.2 :=
                    (hIff p0.1 p0.2).mp hp0Mem
                  have hLane0 := hLaneBw p0.1
                  have hZeroLane : Nat.land (Nat.shiftRight bwOut (Nat.shiftLeft p0.1 4)) 65535 = 0 := by
                    rw [hZero, hZeroSR]; rfl
                  dsimp only at hLane0
                  rw [hZeroLane] at hLane0
                  simp only [↓reduceIte] at hLane0
                  rw [hLane0] at hGetSome
                  cases hGetSome
    | succ bRem ih =>
        intro bits cnt bw added bwOut bRev bList hc8 hSum hCnt hNd1 hBds hSnd hIff hBw hStep
        have h1c_le : 1 <<< c ≤ 256 := by
          rw [Nat.one_shiftLeft]
          exact Nat.pow_le_pow_right (by decide) hc8
        have hBitsLt : bits < 65536 := by omega
        have hPopEq : khPopcountFast bits = khPopcount bits := hPopFast bits hBitsLt
        unfold khPairBitsBuild at hStep
        dsimp only at hStep
        rw [hPopEq] at hStep
        have hRefStep : refBitsFold reqPop baseGid (bits + 1) =
            (if Nat.beq (khPopcount bits) reqPop then
               (cnt + 1, khTrieSet (refBitsFold reqPop baseGid bits).2 bits (some (baseGid + cnt)))
             else (cnt, (refBitsFold reqPop baseGid bits).2)) := by
          rw [h_refBits_step]
          rcases hrf : refBitsFold reqPop baseGid bits with ⟨cA, bmA⟩
          have hcA : cA = cnt := by rw [hrf] at hCnt; exact hCnt
          subst hcA
          rfl
        cases hBeq : Nat.beq (khPopcount bits) reqPop with
        | false =>
            rw [hBeq] at hStep hRefStep
            simp only [Bool.false_eq_true, ↓reduceIte] at hRefStep
            rcases hrb : khReifyNat (Nat.add bits 1) with _ | bits'
            · rw [hrb] at hStep; cases hStep
            · rw [hrb] at hStep
              have hbits' : bits' = bits + 1 := hR_nat _ _ hrb
              subst hbits'
              apply ih (bits + 1) cnt bw added bwOut bRev bList hc8 (by omega)
              · rw [hRefStep]
              · exact hNd1
              · intro p hp
                obtain ⟨h1, h2, h3⟩ := hBds p hp
                exact ⟨by omega, h2, h3⟩
              · exact hSnd
              · intro b0 gid; rw [hRefStep]; exact hIff b0 gid
              · intro hCap
                obtain ⟨hBt, hLn⟩ := hBw hCap
                refine ⟨fun m hm => hBt m (by omega), fun b0 => ?_⟩
                rw [hRefStep]; exact hLn b0
              · exact hStep
        | true =>
            rw [hBeq] at hStep hRefStep
            simp only [↓reduceIte] at hRefStep
            let gid := Nat.add baseGid cnt
            let bw' := Nat.lor bw (Nat.shiftLeft (Nat.add gid 1) (Nat.shiftLeft bits 4))
            rcases hrb : khReifyNat (Nat.add bits 1) with _ | bits'
            · rw [hrb] at hStep; cases hStep
            · rcases hrc : khReifyNat (Nat.add cnt 1) with _ | cnt'
              · rw [hrb, hrc] at hStep; cases hStep
              · rcases hrw : khPingBigNat bw' with _ | bwF
                · rw [hrb, hrc, hrw] at hStep; cases hStep
                · rcases hrg : khReifyNat gid with _ | gidF
                  · rw [hrb, hrc, hrw, hrg] at hStep; cases hStep
                  · rw [hrb, hrc, hrw, hrg] at hStep
                    have hbits' : bits' = bits + 1 := hR_nat _ _ hrb
                    have hcnt' : cnt' = cnt + 1 := hR_nat _ _ hrc
                    have hbwF : bwF = bw' := hR_big _ _ hrw
                    have hgidF : gidF = baseGid + cnt := hR_nat _ _ hrg
                    subst hbits'; subst hcnt'; subst hbwF; subst hgidF
                    have hCnt1Le : cnt + 1 ≤ added := h_bits_mono _ _ _ _ _ _ _ _ _ _ hStep
                    have hNoneAtBits : khTrieGet (refBitsFold reqPop baseGid bits).2 bits = none := by
                      cases hg : khTrieGet (refBitsFold reqPop baseGid bits).2 bits with
                      | none => rfl
                      | some g0 =>
                          have hMem := (hIff bits g0).mpr hg
                          have hLt := (hBds (bits, g0) hMem).1
                          omega
                    apply ih (bits + 1) (cnt + 1) bw' added bwOut ((bits, baseGid + cnt) :: bRev) bList hc8 (by omega)
                    · rw [hRefStep]
                    · rw [List.reverse_cons, List.map_append, List.map_singleton, List.nodup_append]
                      refine ⟨hNd1, List.nodup_singleton bits, fun a ha b hb heq => ?_⟩
                      simp only [List.mem_singleton] at hb
                      obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp ha
                      have hpLt := (hBds p hpMem).1
                      omega
                    · intro p hp
                      rw [List.reverse_cons, List.mem_append, List.mem_singleton] at hp
                      rcases hp with hpOld | rfl
                      · obtain ⟨h1, h2, h3⟩ := hBds p hpOld
                        exact ⟨by omega, h2, by omega⟩
                      · exact ⟨by omega, by omega, by omega⟩
                    · rw [List.reverse_cons, List.map_append, List.map_singleton, hSnd,
                          List.range_succ, List.map_append, List.map_singleton]
                    · intro b0 g0
                      rw [List.reverse_cons, List.mem_append, List.mem_singleton, hRefStep, hTF_getSet]
                      by_cases hb : b0 = bits
                      · subst hb
                        simp only [↓reduceIte, Prod.mk.injEq, true_and, Option.some.injEq]
                        constructor
                        · rintro (hOld | rfl)
                          · have hg := (hIff b0 g0).mp hOld
                            rw [hNoneAtBits] at hg; cases hg
                          · rfl
                        · intro hEq; exact Or.inr hEq.symm
                      · simp only [hb, ↓reduceIte, Prod.mk.injEq, false_and, or_false]
                        exact hIff b0 g0
                    · intro hCap
                      obtain ⟨hBt, hLn⟩ := hBw hCap
                      have hValLt : Nat.add gid 1 < 65536 := by dsimp [gid]; omega
                      have hClear : ∀ k < 16, bw.testBit (16 * bits + k) = false :=
                        fun k _ => hBt (16 * bits + k) (by omega)
                      refine ⟨hBitOr16 bw bits (Nat.add gid 1) hValLt hBt, fun b0 => ?_⟩
                      dsimp only [bw']
                      rw [hRefStep]
                      dsimp only
                      rw [hLane16 bw bits (Nat.add gid 1) b0 hValLt hClear, hTF_getSet]
                      by_cases hb : b0 = bits
                      · subst hb
                        have hNe0 : Nat.add gid 1 ≠ 0 := by dsimp [gid]; omega
                        have hSub1 : Nat.add gid 1 - 1 = baseGid + cnt := by dsimp [gid]
                        simp only [↓reduceIte, hNe0, hSub1]
                      · simp only [hb, ↓reduceIte]
                        exact hLn b0
                    · exact hStep

  have h_setMany_spec : ∀ (xs : List (ℕ × ℕ)) (val : ℕ) (vec vec' : KhVec65536 ℕ),
      (∀ p ∈ xs, p.2 < 65536) →
      khSetManyVec65536Nat xs val vec = some vec' →
      ∀ r < 65536, khVec65536Get vec' r = if r ∈ xs.map Prod.snd then val else khVec65536Get vec r := by
    intro xs
    induction xs with
    | nil =>
        intro val vec vec' _ hStep r _
        unfold khSetManyVec65536Nat at hStep
        rw [← Option.some.inj hStep]
        simp
    | cons p rest ih =>
        rcases p with ⟨b0, gid⟩
        intro val vec vec' hBds hStep r hr
        unfold khSetManyVec65536Nat at hStep
        rcases hSet : khVec65536SetOpt khReifyNat vec gid val with _ | vec1
        · rw [hSet] at hStep; cases hStep
        · rw [hSet] at hStep
          have hgidLt : gid < 65536 := hBds (b0, gid) List.mem_cons_self
          rw [ih val vec1 vec' (fun q hq => hBds q (List.mem_cons_of_mem _ hq)) hStep r hr,
              hV65536SetOpt khReifyNat vec vec1 gid val hR_nat hgidLt hSet r hr]
          simp only [List.map_cons, List.mem_cons]
          by_cases hMem : r ∈ rest.map Prod.snd
          · simp [hMem]
          · by_cases hrg : r = gid <;> simp [hMem, hrg]

  
  
  
  let hLo := hMid - 1
  let hHi := hMid + 1

  
  have h_encR_guard : ∀ (dL : KhTangleDeg) (mwL : ℕ) (dRs : List KhTangleDeg)
      (c0a c1a c2a q1a q2a : ℕ) (pBWa : KhNatTrie (KhNatTrie ℕ))
      (qV1a : KhVec65536 KhTargetQuadInfo) (g2q1a : KhVec65536 ℕ)
      (qV2a : KhVec65536 KhTargetQuadInfo) (g2q2a : KhVec65536 ℕ)
      (out : ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie (KhNatTrie ℕ) ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ),
      khPairBasisRLoop qTarget hMid midRMap cycVec dL mwL dRs c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a = some out →
      ∀ dR ∈ dRs, hLo ≤ dL.h + dR.h → dL.h + dR.h ≤ hHi →
        khEncodeInt dL.h ≤ 1023 ∧ khEncodeInt dR.h ≤ 1023 := by
    intro dL mwL dRs
    induction dRs with
    | nil => intro c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a out _ dR hdR; cases hdR
    | cons dR0 rest ih =>
        intro c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a out hStep dR hdR hge hle
        unfold khPairBasisRLoop at hStep
        dsimp only at hStep
        have hSub : Int.sub hMid 1 = hLo := rfl
        have hAdd : Int.add hMid 1 = hHi := rfl
        have hSumEq : Int.add dL.h dR0.h = dL.h + dR0.h := rfl
        rw [hSub, hAdd, hSumEq] at hStep
        rcases List.mem_cons.mp hdR with rfl | hdRest
        · have hWinT : (khIntLe hLo (dL.h + dR.h) && khIntLe (dL.h + dR.h) hHi) = true := by
            rw [Bool.and_eq_true, hTF_intLe, hTF_intLe]; exact ⟨hge, hle⟩
          rw [hWinT] at hStep
          dsimp only at hStep
          cases hBle : Nat.ble (khEncodeInt dL.h) 1023 && Nat.ble (khEncodeInt dR.h) 1023 with
          | false => rw [hBle] at hStep; cases hStep
          | true =>
              obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hBle
              exact ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩
        · cases hWin0 : khIntLe hLo (dL.h + dR0.h) && khIntLe (dL.h + dR0.h) hHi with
          | false =>
              rw [hWin0] at hStep
              exact ih _ _ _ _ _ _ _ _ _ _ out hStep dR hdRest hge hle
          | true =>
              rw [hWin0] at hStep; dsimp only at hStep
              cases hBle0 : Nat.ble (khEncodeInt dL.h) 1023 && Nat.ble (khEncodeInt dR0.h) 1023 with
              | false => rw [hBle0] at hStep; cases hStep
              | true =>
                  rw [hBle0] at hStep; dsimp only at hStep
                  rcases hIL : khPairILLoop qTarget dL.h dR0.h _ mwL _ cycVec dR0.objs 0 dL.objs c0a c1a c2a q1a q2a _ qV1a g2q1a qV2a g2q2a with
                    _ | ⟨c0e, c1e, c2e, q1e, q2e, abTrOut, qV1e, g2q1e, qV2e, g2q2e⟩
                  · rw [hIL] at hStep; cases hStep
                  · rw [hIL] at hStep; dsimp only at hStep
                    cases hNil : khTrieIsNil abTrOut with
                    | true =>
                        rw [hNil] at hStep; dsimp only at hStep
                        exact ih _ _ _ _ _ _ _ _ _ _ out hStep dR hdRest hge hle
                    | false =>
                        rw [hNil] at hStep; dsimp only at hStep
                        rcases hpBW : khStrictSetForceOpt khReifyTrie pBWa
                            (Nat.lor (Nat.shiftLeft (khEncodeInt dL.h) 10) (khEncodeInt dR0.h))
                            (some abTrOut) with _ | pBW'
                        · rw [hpBW] at hStep; cases hStep
                        · rw [hpBW] at hStep; dsimp only at hStep
                          exact ih _ _ _ _ _ _ _ _ _ _ out hStep dR hdRest hge hle

  have h_encL_guard : ∀ (dLs : List KhTangleDeg)
      (c0 c1 c2 q1 q2 : ℕ) (pBW : KhNatTrie (KhNatTrie ℕ))
      (qV1 : KhVec65536 KhTargetQuadInfo) (g2q1 : KhVec65536 ℕ)
      (qV2 : KhVec65536 KhTargetQuadInfo) (g2q2 : KhVec65536 ℕ)
      (out : ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie (KhNatTrie ℕ) ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ),
      khPairBasisLLoop qTarget hMid midLMap midRMap cycVec degsR dLs c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2 = some out →
      ∀ dL ∈ dLs, ∀ dR ∈ degsR, hLo ≤ dL.h + dR.h → dL.h + dR.h ≤ hHi →
        khEncodeInt dL.h ≤ 1023 ∧ khEncodeInt dR.h ≤ 1023 := by
    intro dLs
    induction dLs with
    | nil => intro c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2 out _ dL hdL; cases hdL
    | cons dL0 rest ih =>
        intro c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2 out hStep dL hdL dR hdR hge hle
        unfold khPairBasisLLoop at hStep
        dsimp only at hStep
        rcases hRL : khPairBasisRLoop qTarget hMid midRMap cycVec dL0 _ degsR c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2 with
          _ | ⟨c0', c1', c2', q1', q2', pBW', qV1', g2q1', qV2', g2q2'⟩
        · rw [hRL] at hStep; cases hStep
        · rw [hRL] at hStep
          rcases List.mem_cons.mp hdL with rfl | hdRest
          · exact h_encR_guard dL _ degsR c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2 _ hRL dR hdR hge hle
          · exact ih _ _ _ _ _ _ _ _ _ _ out hStep dL hdRest dR hdR hge hle

  have hEncConj : ∀ dL ∈ degsL, ∀ dR ∈ degsR, hLo ≤ dL.h + dR.h → dL.h + dR.h ≤ hHi →
      khEncodeInt dL.h ≤ 1023 ∧ khEncodeInt dR.h ≤ 1023 :=
    h_encL_guard degsL 0 0 0 0 0 .empty _ _ _ _ _ hBasis

  
  let flushBW (pBWa : KhNatTrie (KhNatTrie ℕ)) (abKey : ℕ) (abT : KhNatTrie ℕ) :
      KhNatTrie (KhNatTrie ℕ) :=
    if khTrieIsNil abT then pBWa else khTrieSet pBWa abKey (some abT)

  have h_isNil_iff : ∀ {α : Type} (t : KhNatTrie α), khTrieIsNil t = true ↔ t = .empty := by
    intro α t; cases t <;> simp [khTrieIsNil]

  have h_flush_set : ∀ (pBWa : KhNatTrie (KhNatTrie ℕ)) (abKey : ℕ) (abT : KhNatTrie ℕ) (ijKey bw : ℕ),
      khTrieGet pBWa abKey = none →
      let abT' := khTrieSet abT ijKey (some bw)
      (∀ k1 t2, khTrieGet (flushBW pBWa abKey abT') k1 = some t2 →
        k1 = abKey ∨ khTrieGet (flushBW pBWa abKey abT) k1 = some t2) ∧
      (∀ k1 k2 : ℕ, khTrieGet2 (flushBW pBWa abKey abT') k1 k2 =
        if k1 = abKey ∧ k2 = ijKey then some bw else khTrieGet2 (flushBW pBWa abKey abT) k1 k2) := by
    intro pBWa abKey abT ijKey bw hNone abT'
    have hNotNil : khTrieIsNil abT' = false := by
      rw [Bool.eq_false_iff, Ne, h_isNil_iff]
      intro hEmp
      have hSome : khTrieGet abT' ijKey = some bw := by
        dsimp [abT']; rw [hTF_getSet, if_pos rfl]
      rw [hEmp] at hSome; cases hSome
    have hFl' : flushBW pBWa abKey abT' = khTrieSet pBWa abKey (some abT') := by
      dsimp [flushBW]; rw [hNotNil]; rfl
    refine ⟨?_, ?_⟩
    · intro k1 t2 hGet
      rw [hFl', hTF_getSet] at hGet
      by_cases hk : k1 = abKey
      · exact Or.inl hk
      · right
        rw [if_neg hk] at hGet
        dsimp [flushBW]
        cases khTrieIsNil abT with
        | true => simpa using hGet
        | false => simp [hTF_getSet, hk, hGet]
    · intro k1 k2
      rw [hFl']
      unfold khTrieGet2
      rw [hTF_getSet]
      by_cases hk1 : k1 = abKey
      · subst hk1
        simp only [↓reduceIte, true_and]
        dsimp [abT']
        rw [hTF_getSet]
        by_cases hk2 : k2 = ijKey
        · subst hk2; simp
        · simp only [hk2, ↓reduceIte]
          dsimp [flushBW]
          cases hNil : khTrieIsNil abT with
          | true =>
              have hEmp : abT = .empty := (h_isNil_iff abT).mp hNil
              subst hEmp
              simp only [↓reduceIte, hNone]
              rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, hTF_getSet]
      · simp only [hk1, ↓reduceIte, false_and]
        dsimp [flushBW]
        cases khTrieIsNil abT with
        | true => simp
        | false => simp [hTF_getSet, hk1]

  
  let refQuadStep (a : ℤ) (aEnc iL : ℕ) (b : ℤ) (bEnc : ℕ) (degSlot : ℕ)
      (st : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ))
      (iR : ℕ) :
      (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ) :=
    let ((c0, c1, c2), pTr, actRev) := st
    let (_, qL) := (degsL.find? (fun d => khIntEq d.h a)).elim ([], 0) (fun d => d.objs.getD iL ([], 0))
    let _ := qL
    st

  
  let refIRBody (dL dR : KhTangleDeg)
      (st : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ))
      (iL iR : ℕ) :
      (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ) :=
    let a := dL.h
    let aEnc := khEncodeInt a
    let b := dR.h
    let bEnc := khEncodeInt b
    let h := a + b
    let degSlot : ℕ := if khIntEq h hLo then 0 else if khIntEq h hMid then 1 else 2
    let (_, qL) := dL.objs.getD iL ([], 0)
    let midL := (khTrieGet2 P.midLTrie aEnc iL).getD 0
    let ((c0, c1, c2), pTr, actRev) := st
    let (_, qR) := dR.objs.getD iR ([], 0)
    let midR := (khTrieGet2 P.midRTrie bEnc iR).getD 0
    let c := (khTrieGet2 cycLenTrie midL midR).getD 0
    let twoPop : ℤ := qTarget - qL - qR + (c : ℤ)
    if !khIntNonneg twoPop || !khIntLe twoPop (2 * (c : ℤ)) || !khIntEven twoPop then
      ((c0, c1, c2), pTr, actRev)
    else
      let reqPop : ℕ := twoPop.toNat >>> 1
      let baseGid : ℕ := if Nat.beq degSlot 0 then c0 else if Nat.beq degSlot 1 then c1 else c2
      let (added, bMap) := (List.range (1 <<< c)).foldl (fun (cnt, bm) bits =>
        if Nat.beq (khPopcount bits) reqPop then
          (cnt + 1, khTrieSet bm bits (some (baseGid + cnt)))
        else (cnt, bm)) (0, .empty)
      if Nat.beq added 0 then ((c0, c1, c2), pTr, actRev)
      else
        let newCounts :=
          if Nat.beq degSlot 0 then (c0 + added, c1, c2)
          else if Nat.beq degSlot 1 then (c0, c1 + added, c2)
          else (c0, c1, c2 + added)
        (newCounts,
         khTrieSet4 pTr aEnc iL bEnc iR (some (degSlot, bMap)),
         if Nat.blt degSlot 2 then (a, iL, b, iR) :: actRev else actRev)

  let SlotTrieSpec (pTr : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))))
      (degSlot : ℕ) (hTarget : ℤ) (nDst nQuads : ℕ)
      (quadVec : KhVec65536 KhTargetQuadInfo) (gidToQ : KhVec65536 ℕ) : Prop :=
    (∀ r < nDst, 1 ≤ khVec65536Get gidToQ r ∧ khVec65536Get gidToQ r ≤ nQuads) ∧
    (∀ qId < nQuads,
      let qInfo := khVec65536Get quadVec qId
      let a1 := qInfo.1
      let jL := qInfo.2.1
      let b1 := qInfo.2.2.1
      let jR := qInfo.2.2.2.1
      let tgtBList := qInfo.2.2.2.2
      a1 + b1 = hTarget ∧
      khEncodeInt a1 ≤ 1023 ∧ khEncodeInt b1 ≤ 1023 ∧
      (∃ dL1 ∈ degsL, dL1.h = a1 ∧ jL < dL1.objs.length) ∧
      (∃ dR1 ∈ degsR, dR1.h = b1 ∧ jR < dR1.objs.length) ∧
      (tgtBList.map Prod.fst).Nodup ∧ (tgtBList.map Prod.snd).Nodup ∧
      (∀ p ∈ tgtBList, p.1 < 256 ∧ p.2 < nDst ∧ khVec65536Get gidToQ p.2 = qId + 1) ∧
      (∃ tgtBMap,
        khTrieGet4 pTr (khEncodeInt a1) jL (khEncodeInt b1) jR = some (degSlot, tgtBMap) ∧
        ∀ b1_m tG, (b1_m, tG) ∈ tgtBList ↔ khTrieGet tgtBMap b1_m = some tG)) ∧
    (∀ (a1 : ℤ) (jL : ℕ) (b1 : ℤ) (jR : ℕ) (tgtBMap : KhNatTrie ℕ) (b1_m tG : ℕ),
      khTrieGet4 pTr (khEncodeInt a1) jL (khEncodeInt b1) jR = some (degSlot, tgtBMap) →
      khTrieGet tgtBMap b1_m = some tG →
      tG < nDst ∧
      let qId := khVec65536Get gidToQ tG - 1
      qId < nQuads ∧
      (khVec65536Get quadVec qId).1 = a1 ∧
      (khVec65536Get quadVec qId).2.1 = jL ∧
      (khVec65536Get quadVec qId).2.2.1 = b1 ∧
      (khVec65536Get quadVec qId).2.2.2.1 = jR)

  let BasisInv (VisAB : ℤ × ℤ → Prop) (VisQ : ℤ × ℕ × ℤ × ℕ → Prop)
      (c0 c1 c2 q1 q2 : ℕ) (pBW_eff : KhNatTrie (KhNatTrie ℕ))
      (qV1 : KhVec65536 KhTargetQuadInfo) (g2q1 : KhVec65536 ℕ)
      (qV2 : KhVec65536 KhTargetQuadInfo) (g2q2 : KhVec65536 ℕ)
      (refSt : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ)) : Prop :=
    let ((r0, r1, r2), pTr, actRev) := refSt
    (∀ a b, VisAB (a, b) →
      (∃ dL ∈ degsL, dL.h = a) ∧ (∃ dR ∈ degsR, dR.h = b) ∧
      hLo ≤ a + b ∧ a + b ≤ hHi ∧ khEncodeInt a ≤ 1023 ∧ khEncodeInt b ≤ 1023) ∧
    (∀ a iL b iR, VisQ (a, iL, b, iR) →
      (∃ dL ∈ degsL, dL.h = a ∧ iL < dL.objs.length) ∧
      (∃ dR ∈ degsR, dR.h = b ∧ iR < dR.objs.length) ∧
      hLo ≤ a + b ∧ a + b ≤ hHi ∧ khEncodeInt a ≤ 1023 ∧ khEncodeInt b ≤ 1023) ∧
    (c0 = r0 ∧ c1 = r1 ∧ c2 = r2 ∧
     c0 ≤ 65534 ∧ c1 ≤ 65534 ∧ c2 ≤ 65534 ∧ q1 ≤ 65535 ∧ q2 ≤ 65535 ∧
     (q1 = 0 ↔ r1 = 0) ∧ (q2 = 0 ↔ r2 = 0)) ∧
    (∀ aEnc iL bEnc iR ds bMap,
      khTrieGet4 pTr aEnc iL bEnc iR = some (ds, bMap) →
      ∃ a b, khEncodeInt a = aEnc ∧ khEncodeInt b = bEnc ∧ VisQ (a, iL, b, iR) ∧
        ds = (if a + b = hLo then 0 else if a + b = hMid then 1 else 2)) ∧
    (actRev.Nodup ∧
      ∀ a iL b iR, (a, iL, b, iR) ∈ actRev ↔
        ∃ ds bMap, khTrieGet4 pTr (khEncodeInt a) iL (khEncodeInt b) iR = some (ds, bMap) ∧ ds < 2) ∧
    (∀ k1 t2, khTrieGet pBW_eff k1 = some t2 →
      ∃ a b, VisAB (a, b) ∧ k1 = Nat.lor (Nat.shiftLeft (khEncodeInt a) 10) (khEncodeInt b)) ∧
    (∀ (a b : ℤ) (iL iR : ℕ),
      khEncodeInt a ≤ 1023 → khEncodeInt b ≤ 1023 → iL < 4096 → iR < 4096 →
      (a + b = hLo ∨ a + b = hMid) →
      let abKey := Nat.lor (Nat.shiftLeft (khEncodeInt a) 10) (khEncodeInt b)
      let ijKey := Nat.lor (Nat.shiftLeft iL 12) iR
      let srcBW := (khTrieGet2 pBW_eff abKey ijKey).getD 0
      (srcBW = 0 ↔ khTrieGet4 pTr (khEncodeInt a) iL (khEncodeInt b) iR = none) ∧
      (srcBW ≠ 0 → ∃ srcBMap,
        khTrieGet4 pTr (khEncodeInt a) iL (khEncodeInt b) iR =
          some (if a + b = hLo then 0 else 1, srcBMap) ∧
        ∀ b0 : ℕ,
          let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
          if sG1 = 0 then khTrieGet srcBMap b0 = none else khTrieGet srcBMap b0 = some (sG1 - 1))) ∧
    SlotTrieSpec pTr 1 hMid c1 q1 qV1 g2q1 ∧
    SlotTrieSpec pTr 2 hHi c2 q2 qV2 g2q2

  have h_basisInv_weaken : ∀ (VisAB VisAB' : ℤ × ℤ → Prop) (VisQ VisQ' : ℤ × ℕ × ℤ × ℕ → Prop)
      (c0 c1 c2 q1 q2 : ℕ) (pBW_eff : KhNatTrie (KhNatTrie ℕ))
      (qV1 : KhVec65536 KhTargetQuadInfo) (g2q1 : KhVec65536 ℕ)
      (qV2 : KhVec65536 KhTargetQuadInfo) (g2q2 : KhVec65536 ℕ)
      (refSt : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ)),
      BasisInv VisAB VisQ c0 c1 c2 q1 q2 pBW_eff qV1 g2q1 qV2 g2q2 refSt →
      (∀ p, VisAB p → VisAB' p) →
      (∀ q, VisQ q → VisQ' q) →
      (∀ a b, VisAB' (a, b) →
        (∃ dL ∈ degsL, dL.h = a) ∧ (∃ dR ∈ degsR, dR.h = b) ∧
        hLo ≤ a + b ∧ a + b ≤ hHi ∧ khEncodeInt a ≤ 1023 ∧ khEncodeInt b ≤ 1023) →
      (∀ a iL b iR, VisQ' (a, iL, b, iR) →
        (∃ dL ∈ degsL, dL.h = a ∧ iL < dL.objs.length) ∧
        (∃ dR ∈ degsR, dR.h = b ∧ iR < dR.objs.length) ∧
        hLo ≤ a + b ∧ a + b ≤ hHi ∧ khEncodeInt a ≤ 1023 ∧ khEncodeInt b ≤ 1023) →
      BasisInv VisAB' VisQ' c0 c1 c2 q1 q2 pBW_eff qV1 g2q1 qV2 g2q2 refSt := by
    rintro VisAB VisAB' VisQ VisQ' c0 c1 c2 q1 q2 pBW_eff qV1 g2q1 qV2 g2q2 ⟨⟨r0, r1, r2⟩, pTr, actRev⟩
      ⟨_, _, hCnt, hProv, hAct, hSupp, hLaneBW, hS1, hS2⟩ hSubAB hSubQ hDomAB hDomQ
    refine ⟨hDomAB, hDomQ, hCnt, ?_, hAct, ?_, hLaneBW, hS1, hS2⟩
    · intro aEnc iL bEnc iR ds bMap hGet
      obtain ⟨a, b, ha, hb, hVQ, hds⟩ := hProv aEnc iL bEnc iR ds bMap hGet
      exact ⟨a, b, ha, hb, hSubQ _ hVQ, hds⟩
    · intro k1 t2 hGet
      obtain ⟨a, b, hVAB, hk1⟩ := hSupp k1 t2 hGet
      exact ⟨a, b, hSubAB _ hVAB, hk1⟩

  
  have h_slot_other : ∀ (pTr : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))))
      (aEnc iL bEnc iR stepSlot : ℕ) (bMap : KhNatTrie ℕ)
      (slot : ℕ) (hTarget : ℤ) (nDst nQuads : ℕ)
      (qV : KhVec65536 KhTargetQuadInfo) (g2q : KhVec65536 ℕ),
      stepSlot ≠ slot →
      khTrieGet4 pTr aEnc iL bEnc iR = none →
      SlotTrieSpec pTr slot hTarget nDst nQuads qV g2q →
      SlotTrieSpec (khTrieSet4 pTr aEnc iL bEnc iR (some (stepSlot, bMap))) slot hTarget nDst nQuads qV g2q := by
    intro pTr aEnc iL bEnc iR stepSlot bMap slot hTarget nDst nQuads qV g2q hNeSlot hNone ⟨h1, h2, h3⟩
    have hEqSome : ∀ a1 jL b1 jR m,
        khTrieGet4 (khTrieSet4 pTr aEnc iL bEnc iR (some (stepSlot, bMap))) a1 jL b1 jR = some (slot, m) ↔
        khTrieGet4 pTr a1 jL b1 jR = some (slot, m) := by
      intro a1 jL b1 jR m
      rw [hTF_getSet4]
      split_ifs with hEq
      · rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        rw [hNone]
        simp [hNeSlot]
      · rfl
    refine ⟨h1, ?_, ?_⟩
    · intro qId hqId
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, ⟨tgtBMap, s9, s10⟩⟩ := h2 qId hqId
      exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, ⟨tgtBMap, (hEqSome _ _ _ _ _).mpr s9, s10⟩⟩
    · intro a1 jL b1 jR tgtBMap b1_m tG hGet hBm
      exact h3 a1 jL b1 jR tgtBMap b1_m tG ((hEqSome _ _ _ _ _).mp hGet) hBm

  have h_slot_same : ∀ (pTr : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))))
      (a : ℤ) (iL : ℕ) (b : ℤ) (iR : ℕ) (slot : ℕ) (hTarget : ℤ)
      (c_slot q_slot added : ℕ) (bMap : KhNatTrie ℕ) (bList : List (ℕ × ℕ))
      (qV qV' : KhVec65536 KhTargetQuadInfo) (g2q g2q' : KhVec65536 ℕ),
      a + b = hTarget →
      khEncodeInt a ≤ 1023 → khEncodeInt b ≤ 1023 →
      (∃ dL1 ∈ degsL, dL1.h = a ∧ iL < dL1.objs.length) →
      (∃ dR1 ∈ degsR, dR1.h = b ∧ iR < dR1.objs.length) →
      0 < added →
      c_slot + added ≤ 65534 →
      q_slot + 1 ≤ 65535 →
      khTrieGet4 pTr (khEncodeInt a) iL (khEncodeInt b) iR = none →
      (bList.map Prod.fst).Nodup →
      (bList.map Prod.snd).Nodup →
      bList.map Prod.snd = (List.range added).map (fun k => c_slot + k) →
      (∀ p ∈ bList, p.1 < 256 ∧ c_slot ≤ p.2 ∧ p.2 < c_slot + added) →
      (∀ b1_m tG, (b1_m, tG) ∈ bList ↔ khTrieGet bMap b1_m = some tG) →
      khVec65536SetOpt khPairRfQ qV q_slot (a, iL, b, iR, bList) = some qV' →
      khSetManyVec65536Nat bList (q_slot + 1) g2q = some g2q' →
      SlotTrieSpec pTr slot hTarget c_slot q_slot qV g2q →
      SlotTrieSpec (khTrieSet4 pTr (khEncodeInt a) iL (khEncodeInt b) iR (some (slot, bMap)))
        slot hTarget (c_slot + added) (q_slot + 1) qV' g2q' := by
    intro pTr a iL b iR slot hTarget c_slot q_slot added bMap bList qV qV' g2q g2q'
      hSumT haEnc hbEnc hdL1 hdR1 hAddPos hCLe hQLe hNone hNd1 hNd2 hSndEq hBLBds hBLIff hQVSet hG2QSet
      ⟨sG2Q, sQuads, sRev⟩
    have hqLt : q_slot < 65536 := by omega
    have hBL65536 : ∀ p ∈ bList, p.2 < 65536 := by
      intro p hp; have := hBLBds p hp; omega
    have hG2QGet : ∀ r < 65536, khVec65536Get g2q' r =
        if c_slot ≤ r ∧ r < c_slot + added then q_slot + 1 else khVec65536Get g2q r := by
      intro r hr
      rw [h_setMany_spec bList (q_slot + 1) g2q g2q' hBL65536 hG2QSet r hr, hSndEq]
      have hMemIff : r ∈ (List.range added).map (fun k => c_slot + k) ↔ c_slot ≤ r ∧ r < c_slot + added := by
        rw [List.mem_map]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hkLt := List.mem_range.mp hk
          omega
        · rintro ⟨hle, hlt⟩
          exact ⟨r - c_slot, List.mem_range.mpr (by omega), by omega⟩
      by_cases hCond : c_slot ≤ r ∧ r < c_slot + added
      · rw [if_pos (hMemIff.mpr hCond), if_pos hCond]
      · rw [if_neg (fun hm => hCond (hMemIff.mp hm)), if_neg hCond]
    have hQVGet : ∀ qId < 65536, khVec65536Get qV' qId =
        if qId = q_slot then (a, iL, b, iR, bList) else khVec65536Get qV qId :=
      hV65536SetOpt khPairRfQ qV qV' q_slot (a, iL, b, iR, bList) hR_rfQ hqLt hQVSet
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rw [hG2QGet r (by omega)]
      by_cases hNew : c_slot ≤ r ∧ r < c_slot + added
      · rw [if_pos hNew]; omega
      · rw [if_neg hNew]
        have hrOld : r < c_slot := by omega
        obtain ⟨h1, h2⟩ := sG2Q r hrOld
        exact ⟨h1, by omega⟩
    · intro qId hqId
      rw [hQVGet qId (by omega)]
      by_cases hEqQ : qId = q_slot
      · subst hEqQ
        simp only [↓reduceIte]
        refine ⟨hSumT, haEnc, hbEnc, hdL1, hdR1, hNd1, hNd2, ?_, ?_⟩
        · intro p hp
          obtain ⟨hp1, hp2, hp3⟩ := hBLBds p hp
          refine ⟨hp1, hp3, ?_⟩
          rw [hG2QGet p.2 (by omega), if_pos ⟨hp2, hp3⟩]
        · refine ⟨bMap, ?_, hBLIff⟩
          rw [hTF_getSet4, if_pos ⟨rfl, rfl, rfl, rfl⟩]
      · simp only [hEqQ, ↓reduceIte]
        have hqOld : qId < q_slot := by omega
        obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, ⟨tgtBMap, u9, u10⟩⟩ := sQuads qId hqOld
        refine ⟨u1, u2, u3, u4, u5, u6, u7, ?_, ?_⟩
        · intro p hp
          obtain ⟨hp1, hp2, hp3⟩ := u8 p hp
          refine ⟨hp1, by omega, ?_⟩
          rw [hG2QGet p.2 (by omega), if_neg (by omega), hp3]
        · refine ⟨tgtBMap, ?_, u10⟩
          rw [hTF_getSet4]
          split_ifs with hSame
          · rcases hSame with ⟨hE1, rfl, hE2, rfl⟩
            rw [hE1, hE2] at u9
            rw [hNone] at u9; cases u9
          · exact u9
    · intro a1 jL b1 jR tgtBMap b1_m tG hGet4 hBm
      rw [hTF_getSet4] at hGet4
      split_ifs at hGet4 with hSame
      · rcases hSame with ⟨hE1, rfl, hE2, rfl⟩
        have ha1 : a1 = a := hTF_encInj hE1
        have hb1 : b1 = b := hTF_encInj hE2
        subst ha1; subst hb1
        injection hGet4 with hPairEq
        injection hPairEq with _ hBmEq
        subst hBmEq
        have hInBL : (b1_m, tG) ∈ bList := (hBLIff b1_m tG).mpr hBm
        obtain ⟨_, htGGe, htGLt⟩ := hBLBds (b1_m, tG) hInBL
        refine ⟨htGLt, ?_⟩
        rw [hG2QGet tG (by omega), if_pos ⟨htGGe, htGLt⟩]
        dsimp only
        have hSub : q_slot + 1 - 1 = q_slot := by omega
        rw [hSub, hQVGet q_slot hqLt, if_pos rfl]
        exact ⟨by omega, rfl, rfl, rfl, rfl⟩
      · obtain ⟨htGLt, hqOld, e1, e2, e3, e4⟩ := sRev a1 jL b1 jR tgtBMap b1_m tG hGet4 hBm
        refine ⟨by omega, ?_⟩
        rw [hG2QGet tG (by omega), if_neg (by omega)]
        dsimp only at hqOld e1 e2 e3 e4 ⊢
        rw [hQVGet (khVec65536Get g2q tG - 1) (by omega), if_neg (by omega)]
        exact ⟨by omega, e1, e2, e3, e4⟩

  
  
  
  have h_quad_step : ∀ (VisAB : ℤ × ℤ → Prop) (VisQ : ℤ × ℕ × ℤ × ℕ → Prop)
      (dL dR : KhTangleDeg) (mwL mwR iL iR : ℕ) (qL qR : ℤ)
      (pBWa : KhNatTrie (KhNatTrie ℕ)) (abT : KhNatTrie ℕ)
      (c0 c1 c2 q1 q2 : ℕ)
      (qV1 : KhVec65536 KhTargetQuadInfo) (g2q1 : KhVec65536 ℕ)
      (qV2 : KhVec65536 KhTargetQuadInfo) (g2q2 : KhVec65536 ℕ)
      (refSt : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ))
      (oRs : List (KhMatching × ℤ))
      (out : ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie ℕ ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ),
      dL ∈ degsL → dR ∈ degsR →
      hLo ≤ dL.h + dR.h → dL.h + dR.h ≤ hHi →
      khEncodeInt dL.h ≤ 1023 → khEncodeInt dR.h ≤ 1023 →
      iL < dL.objs.length → iR < dR.objs.length →
      (dL.objs.getD iL ([], 0)).2 = qL →
      (dR.objs.getD iR ([], 0)).2 = qR →
      mwL = ((khTrieGet midLMap (khEncodeInt dL.h)).getD (0, 0)).2 →
      mwR = ((khTrieGet midRMap (khEncodeInt dR.h)).getD (0, 0)).2 →
      VisAB (dL.h, dR.h) →
      ¬ VisQ (dL.h, iL, dR.h, iR) →
      let abKey := Nat.lor (Nat.shiftLeft (khEncodeInt dL.h) 10) (khEncodeInt dR.h)
      let degSlot : ℕ :=
        match khIntEq (Int.add dL.h dR.h) (Int.sub hMid 1) with
        | true => 0
        | false => match khIntEq (Int.add dL.h dR.h) hMid with | true => 1 | false => 2
      let midL := Nat.land (Nat.shiftRight mwL (Nat.shiftLeft iL 4)) 65535
      let cycRow := khVec256Get cycVec midL
      khTrieGet pBWa abKey = none →
      BasisInv VisAB VisQ c0 c1 c2 q1 q2 (flushBW pBWa abKey abT) qV1 g2q1 qV2 g2q2 refSt →
      khPairIRLoop qTarget dL.h iL dR.h degSlot mwR cycRow qL
        iR (((dR.objs.getD iR ([], 0)).1, qR) :: oRs) c0 c1 c2 q1 q2 abT qV1 g2q1 qV2 g2q2 = some out →
      ∃ c0' c1' c2' q1' q2' abT' qV1' g2q1' qV2' g2q2',
        khPairIRLoop qTarget dL.h iL dR.h degSlot mwR cycRow qL
          (iR + 1) oRs c0' c1' c2' q1' q2' abT' qV1' g2q1' qV2' g2q2' = some out ∧
        BasisInv VisAB (fun q => VisQ q ∨ q = (dL.h, iL, dR.h, iR))
          c0' c1' c2' q1' q2' (flushBW pBWa abKey abT') qV1' g2q1' qV2' g2q2'
          (refIRBody dL dR refSt iL iR) := by
    intro VisAB VisQ dL dR mwL mwR iL iR qL qR pBWa abT c0 c1 c2 q1 q2 qV1 g2q1 qV2 g2q2
      refSt oRs out hdL hdR hSumGe hSumLe haEnc hbEnc hiL hiR hqL hqR hmwL hmwR hVisAB hNotVisQ
      abKey degSlot midL cycRow hNoneAB hInv hStep
    rcases refSt with ⟨⟨r0, r1, r2⟩, pTr, actRev⟩
    let VisQ' : ℤ × ℕ × ℤ × ℕ → Prop := fun q => VisQ q ∨ q = (dL.h, iL, dR.h, iR)
    have hDomAB : ∀ a b, VisAB (a, b) →
        (∃ dL0 ∈ degsL, dL0.h = a) ∧ (∃ dR0 ∈ degsR, dR0.h = b) ∧
        hLo ≤ a + b ∧ a + b ≤ hHi ∧ khEncodeInt a ≤ 1023 ∧ khEncodeInt b ≤ 1023 := hInv.1
    have hDomQ' : ∀ a0 iL0 b0 iR0, VisQ' (a0, iL0, b0, iR0) →
        (∃ dL0 ∈ degsL, dL0.h = a0 ∧ iL0 < dL0.objs.length) ∧
        (∃ dR0 ∈ degsR, dR0.h = b0 ∧ iR0 < dR0.objs.length) ∧
        hLo ≤ a0 + b0 ∧ a0 + b0 ≤ hHi ∧ khEncodeInt a0 ≤ 1023 ∧ khEncodeInt b0 ≤ 1023 := by
      intro a0 iL0 b0 iR0 hq
      rcases hq with hOld | hEq
      · exact hInv.2.1 a0 iL0 b0 iR0 hOld
      · injection hEq with ha0 hRest
        injection hRest with hiL0 hRest2
        injection hRest2 with hb0 hiR0
        subst ha0; subst hiL0; subst hb0; subst hiR0
        exact ⟨⟨dL, hdL, rfl, hiL⟩, ⟨dR, hdR, rfl, hiR⟩, hSumGe, hSumLe, haEnc, hbEnc⟩

    
    obtain ⟨mwL0, hMidLGet, hiL4096, hMidLLane⟩ := (hMidL_conj dL.h).2 dL hdL rfl
    have hmwL_eq : mwL = mwL0 := by rw [hmwL, hMidLGet]; rfl
    obtain ⟨hMidLEq, hMidLLt⟩ := hMidLLane iL hiL
    rw [← hmwL_eq] at hMidLEq
    change midL = (khTrieGet2 P.midLTrie (khEncodeInt dL.h) iL).getD 0 at hMidLEq

    obtain ⟨mwR0, hMidRGet, hiR4096, hMidRLane⟩ := (hMidR_conj dR.h).2 dR hdR rfl
    have hmwR_eq : mwR = mwR0 := by rw [hmwR, hMidRGet]; rfl
    obtain ⟨hMidREq, hMidRLt⟩ := hMidRLane iR hiR
    rw [← hmwR_eq] at hMidREq

    obtain ⟨hCycEqVal, hCycLe8⟩ :=
      h_cycVec_spec ((khTrieGet2 P.midLTrie (khEncodeInt dL.h) iL).getD 0) hMidLLt
        ((khTrieGet2 P.midRTrie (khEncodeInt dR.h) iR).getD 0) hMidRLt

    have hDegSlotEq : degSlot =
        (if khIntEq (dL.h + dR.h) hLo then 0 else if khIntEq (dL.h + dR.h) hMid then 1 else 2) := by
      change (match khIntEq (dL.h + dR.h) hLo with
              | true => 0
              | false => match khIntEq (dL.h + dR.h) hMid with | true => 1 | false => 2) = _
      cases khIntEq (dL.h + dR.h) hLo <;> cases khIntEq (dL.h + dR.h) hMid <;> rfl

    have hDegSlotIf : degSlot =
        (if dL.h + dR.h = hLo then 0 else if dL.h + dR.h = hMid then 1 else 2) := by
      rw [hDegSlotEq]
      by_cases h1 : dL.h + dR.h = hLo
      · rw [if_pos ((hTF_intEq _ _).mpr h1), if_pos h1]
      · have hf1 : khIntEq (dL.h + dR.h) hLo = false := by
          rw [Bool.eq_false_iff, Ne, hTF_intEq]; exact h1
        rw [if_neg (by simp [hf1]), if_neg h1]
        by_cases h2 : dL.h + dR.h = hMid
        · rw [if_pos ((hTF_intEq _ _).mpr h2), if_pos h2]
        · have hf2 : khIntEq (dL.h + dR.h) hMid = false := by
            rw [Bool.eq_false_iff, Ne, hTF_intEq]; exact h2
          rw [if_neg (by simp [hf2]), if_neg h2]

    unfold khPairIRLoop at hStep
    dsimp only at hStep
    have hiRNext : (khReifyNat (Nat.add iR 1)).getD (Nat.add iR 1) = iR + 1 := hR_natGetD (iR + 1)
    rw [hiRNext] at hStep
    let cRef := (khTrieGet2 cycLenTrie ((khTrieGet2 P.midLTrie (khEncodeInt dL.h) iL).getD 0)
                  ((khTrieGet2 P.midRTrie (khEncodeInt dR.h) iR).getD 0)).getD 0
    have hcFastEq : Nat.land (Nat.shiftRight cycRow (Nat.shiftLeft
        (Nat.land (Nat.shiftRight mwR (Nat.shiftLeft iR 4)) 65535) 2)) 15 = cRef := by
      dsimp only [cycRow]; rw [hMidLEq, hMidREq]; exact hCycEqVal
    rw [hcFastEq] at hStep

    let twoPop : ℤ := qTarget - qL - qR + (cRef : ℤ)
    have hTwoPopEq : Int.add (Int.sub (Int.sub qTarget qL) qR) (Int.ofNat cRef) = twoPop := rfl
    have hTwoC : Int.mul 2 (Int.ofNat cRef) = 2 * (cRef : ℤ) := rfl
    rw [hTwoPopEq, hTwoC] at hStep

    
    have hRefUnfold : refIRBody dL dR ((r0, r1, r2), pTr, actRev) iL iR =
        (if !khIntNonneg twoPop || !khIntLe twoPop (2 * (cRef : ℤ)) || !khIntEven twoPop then
           ((r0, r1, r2), pTr, actRev)
         else
           let reqPop : ℕ := twoPop.toNat >>> 1
           let baseGid : ℕ := if Nat.beq degSlot 0 then r0 else if Nat.beq degSlot 1 then r1 else r2
           let (added, bMap) := refBitsFold reqPop baseGid (1 <<< cRef)
           if Nat.beq added 0 then ((r0, r1, r2), pTr, actRev)
           else
             let newCounts :=
               if Nat.beq degSlot 0 then (r0 + added, r1, r2)
               else if Nat.beq degSlot 1 then (r0, r1 + added, r2)
               else (r0, r1, r2 + added)
             (newCounts,
              khTrieSet4 pTr (khEncodeInt dL.h) iL (khEncodeInt dR.h) iR (some (degSlot, bMap)),
              if Nat.blt degSlot 2 then (dL.h, iL, dR.h, iR) :: actRev else actRev)) := by
      dsimp only [refIRBody]
      rcases hdLo : dL.objs.getD iL ([], 0) with ⟨mL_d, qL_d⟩
      rcases hdRo : dR.objs.getD iR ([], 0) with ⟨mR_d, qR_d⟩
      have hqL_d : qL_d = qL := by rw [hdLo] at hqL; exact hqL
      have hqR_d : qR_d = qR := by rw [hdRo] at hqR; exact hqR
      subst hqL_d; subst hqR_d
      rw [← hDegSlotEq]
    rw [hRefUnfold]

    cases hGuard : khIntNonneg twoPop && khIntLe twoPop (2 * (cRef : ℤ)) && khIntEven twoPop with
    | false =>
        rw [hGuard] at hStep
        have hNegGuard : (!khIntNonneg twoPop || !khIntLe twoPop (2 * (cRef : ℤ)) || !khIntEven twoPop) = true := by
          revert hGuard
          cases khIntNonneg twoPop <;> cases khIntLe twoPop (2 * (cRef : ℤ)) <;> cases khIntEven twoPop <;> decide
        rw [if_pos hNegGuard]
        exact ⟨c0, c1, c2, q1, q2, abT, qV1, g2q1, qV2, g2q2, hStep,
          h_basisInv_weaken VisAB VisAB VisQ VisQ' c0 c1 c2 q1 q2
            (flushBW pBWa abKey abT) qV1 g2q1 qV2 g2q2 ((r0, r1, r2), pTr, actRev)
            hInv (fun _ h => h) (fun _ h => Or.inl h) hDomAB hDomQ'⟩
    | true =>
        rw [hGuard] at hStep
        have hNegGuard : (!khIntNonneg twoPop || !khIntLe twoPop (2 * (cRef : ℤ)) || !khIntEven twoPop) = false := by
          revert hGuard
          cases khIntNonneg twoPop <;> cases khIntLe twoPop (2 * (cRef : ℤ)) <;> cases khIntEven twoPop <;> decide
        rw [if_neg (by simp [hNegGuard])]
        dsimp only at hStep
        rcases hInv with ⟨_, hDomQ, ⟨hc0Eq, hc1Eq, hc2Eq, hc0Le, hc1Le, hc2Le, hq1Le, hq2Le, hq1Iff, hq2Iff⟩,
          hProv, ⟨hActNd, hActIff⟩, hSupp, hLaneBW, hSlot1, hSlot2⟩
        subst hc0Eq; subst hc1Eq; subst hc2Eq
        let reqPop : ℕ := twoPop.toNat >>> 1
        let baseGid : ℕ := if Nat.beq degSlot 0 then c0 else if Nat.beq degSlot 1 then c1 else c2
        have hReqPopEq : Nat.shiftRight twoPop.toNat 1 = reqPop := rfl
        have hShift1c : Nat.shiftLeft 1 cRef = 1 <<< cRef := rfl
        rw [hReqPopEq, hShift1c] at hStep

        rcases hBB : khPairBitsBuild reqPop baseGid (1 <<< cRef) 0 0 0 [] with _ | ⟨added, bw, bList⟩
        · exfalso
          dsimp only [baseGid] at hBB
          cases hb0 : Nat.beq degSlot 0
          · cases hb1 : Nat.beq degSlot 1
            · rw [hb0, hb1] at hBB hStep
              simp only [Bool.false_eq_true, ↓reduceIte] at hBB
              dsimp only at hStep
              rw [hBB] at hStep; cases hStep
            · rw [hb0, hb1] at hBB hStep
              simp only [Bool.false_eq_true, ↓reduceIte] at hBB
              dsimp only at hStep
              rw [hBB] at hStep; cases hStep
          · rw [hb0] at hBB hStep
            simp only [↓reduceIte] at hBB
            dsimp only at hStep
            rw [hBB] at hStep; cases hStep
        · obtain ⟨hRefCnt, hBLNd1, hBLNd2, hBLSnd, hBLBds, hBLIff, hBLCap⟩ :=
            h_bits_loop reqPop baseGid cRef (1 <<< cRef) 0 0 0 added bw [] bList hCycLe8
              (by omega) rfl List.nodup_nil (fun _ h => by cases h) rfl
              (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
              (fun _ => ⟨fun m _ => Nat.zero_testBit m, fun b0 => by
                have hz : Nat.land (Nat.shiftRight 0 (Nat.shiftLeft b0 4)) 65535 = 0 := by
                  rw [hZeroSR]; rfl
                dsimp only
                rw [hz]
                rfl⟩)
              hBB
          change ∃ c0' c1' c2' q1' q2' abT' qV1' g2q1' qV2' g2q2',
            khPairIRLoop qTarget dL.h iL dR.h degSlot mwR cycRow qL (iR + 1) oRs
              c0' c1' c2' q1' q2' abT' qV1' g2q1' qV2' g2q2' = some out ∧
            BasisInv VisAB VisQ' c0' c1' c2' q1' q2' (flushBW pBWa abKey abT') qV1' g2q1' qV2' g2q2'
              (let (added0, bMap0) := refBitsFold reqPop baseGid (1 <<< cRef)
               if Nat.beq added0 0 then ((c0, c1, c2), pTr, actRev)
               else
                 let newCounts :=
                   if Nat.beq degSlot 0 then (c0 + added0, c1, c2)
                   else if Nat.beq degSlot 1 then (c0, c1 + added0, c2)
                   else (c0, c1, c2 + added0)
                 (newCounts,
                  khTrieSet4 pTr (khEncodeInt dL.h) iL (khEncodeInt dR.h) iR (some (degSlot, bMap0)),
                  if Nat.blt degSlot 2 then (dL.h, iL, dR.h, iR) :: actRev else actRev))
          rcases hRefPair : refBitsFold reqPop baseGid (1 <<< cRef) with ⟨addedRef, bMap⟩
          rw [hRefPair] at hRefCnt hBLIff hBLCap
          dsimp only at hRefCnt hBLIff hBLCap ⊢
          subst addedRef

          cases hAdd0 : Nat.beq added 0 with
          | true =>
              have hStep0 : khPairIRLoop qTarget dL.h iL dR.h degSlot mwR cycRow qL
                  (iR + 1) oRs c0 c1 c2 q1 q2 abT qV1 g2q1 qV2 g2q2 = some out := by
                have hBB0 := hBB
                dsimp only [baseGid] at hBB0
                cases hb0 : Nat.beq degSlot 0
                · cases hb1 : Nat.beq degSlot 1
                  · rw [hb0, hb1] at hBB0 hStep
                    simp only [Bool.false_eq_true, ↓reduceIte] at hBB0
                    dsimp only at hStep
                    rw [hBB0] at hStep; dsimp only at hStep
                    rw [hAdd0] at hStep; exact hStep
                  · rw [hb0, hb1] at hBB0 hStep
                    simp only [Bool.false_eq_true, ↓reduceIte] at hBB0
                    dsimp only at hStep
                    rw [hBB0] at hStep; dsimp only at hStep
                    rw [hAdd0] at hStep; exact hStep
                · rw [hb0] at hBB0 hStep
                  simp only [↓reduceIte] at hBB0
                  dsimp only at hStep
                  rw [hBB0] at hStep; dsimp only at hStep
                  rw [hAdd0] at hStep; exact hStep
              simp only [↓reduceIte]
              exact ⟨c0, c1, c2, q1, q2, abT, qV1, g2q1, qV2, g2q2, hStep0,
                ⟨hDomAB, hDomQ', ⟨rfl, rfl, rfl, hc0Le, hc1Le, hc2Le, hq1Le, hq2Le, hq1Iff, hq2Iff⟩,
                 fun aE iL0 bE iR0 ds bm hg => by
                   obtain ⟨a0, b0, e1, e2, hVQ, e3⟩ := hProv aE iL0 bE iR0 ds bm hg
                   exact ⟨a0, b0, e1, e2, Or.inl hVQ, e3⟩,
                 ⟨hActNd, hActIff⟩, hSupp, hLaneBW, hSlot1, hSlot2⟩⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hAddPos : 0 < added := by
                have hne : added ≠ 0 := fun h0 => by rw [h0, Nat.beq_refl] at hAdd0; cases hAdd0
                omega
              cases hBleCap : Nat.ble (Nat.add baseGid added) 65534 with
              | false =>
                  exfalso
                  have hBB0 := hBB
                  dsimp only [baseGid] at hBB0 hBleCap
                  cases hb0 : Nat.beq degSlot 0
                  · cases hb1 : Nat.beq degSlot 1
                    · rw [hb0, hb1] at hBB0 hBleCap hStep
                      simp only [Bool.false_eq_true, ↓reduceIte] at hBB0 hBleCap
                      dsimp only at hStep
                      rw [hBB0] at hStep; dsimp only at hStep
                      rw [hAdd0] at hStep; dsimp only at hStep
                      rw [hBleCap] at hStep; cases hStep
                    · rw [hb0, hb1] at hBB0 hBleCap hStep
                      simp only [Bool.false_eq_true, ↓reduceIte] at hBB0 hBleCap
                      dsimp only at hStep
                      rw [hBB0] at hStep; dsimp only at hStep
                      rw [hAdd0] at hStep; dsimp only at hStep
                      rw [hBleCap] at hStep; cases hStep
                  · rw [hb0] at hBB0 hBleCap hStep
                    simp only [↓reduceIte] at hBB0 hBleCap
                    dsimp only at hStep
                    rw [hBB0] at hStep; dsimp only at hStep
                    rw [hAdd0] at hStep; dsimp only at hStep
                    rw [hBleCap] at hStep; cases hStep
              | true =>
                  have hCapLe : baseGid + added ≤ 65534 := Nat.ble_eq.mp hBleCap
                  obtain ⟨hBwNe0_fn, hBwLanes⟩ := hBLCap hCapLe
                  have hBwNe0 : bw ≠ 0 := hBwNe0_fn hAddPos

                  
                  have hNonePTr : khTrieGet4 pTr (khEncodeInt dL.h) iL (khEncodeInt dR.h) iR = none := by
                    cases hg : khTrieGet4 pTr (khEncodeInt dL.h) iL (khEncodeInt dR.h) iR with
                    | none => rfl
                    | some pair0 =>
                        rcases pair0 with ⟨ds0, bm0⟩
                        obtain ⟨a0, b0, ha0, hb0, hVQ0, _⟩ := hProv _ _ _ _ ds0 bm0 hg
                        have haEq : a0 = dL.h := hTF_encInj ha0
                        have hbEq : b0 = dR.h := hTF_encInj hb0
                        subst haEq; subst hbEq
                        exact absurd hVQ0 hNotVisQ

                  let pTr' := khTrieSet4 pTr (khEncodeInt dL.h) iL (khEncodeInt dR.h) iR (some (degSlot, bMap))
                  have hProv' : ∀ aEnc iL0 bEnc iR0 ds bm,
                      khTrieGet4 pTr' aEnc iL0 bEnc iR0 = some (ds, bm) →
                      ∃ a0 b0, khEncodeInt a0 = aEnc ∧ khEncodeInt b0 = bEnc ∧ VisQ' (a0, iL0, b0, iR0) ∧
                        ds = (if a0 + b0 = hLo then 0 else if a0 + b0 = hMid then 1 else 2) := by
                    intro aEnc iL0 bEnc iR0 ds bm hGet
                    dsimp [pTr'] at hGet
                    rw [hTF_getSet4] at hGet
                    split_ifs at hGet with hSame
                    · rcases hSame with ⟨rfl, rfl, rfl, rfl⟩
                      injection hGet with hPair
                      injection hPair with hds _
                      exact ⟨dL.h, dR.h, rfl, rfl, Or.inr rfl, hds.symm.trans hDegSlotIf⟩
                    · obtain ⟨a0, b0, e1, e2, hVQ, e3⟩ := hProv aEnc iL0 bEnc iR0 ds bm hGet
                      exact ⟨a0, b0, e1, e2, Or.inl hVQ, e3⟩

                  let actRev' := if Nat.blt degSlot 2 then (dL.h, iL, dR.h, iR) :: actRev else actRev
                  have hDegSlotCases : degSlot = 0 ∨ degSlot = 1 ∨ degSlot = 2 := by
                    rw [hDegSlotIf]; split_ifs <;> simp
                  have hAct' : actRev'.Nodup ∧
                      ∀ a0 iL0 b0 iR0, (a0, iL0, b0, iR0) ∈ actRev' ↔
                        ∃ ds bm, khTrieGet4 pTr' (khEncodeInt a0) iL0 (khEncodeInt b0) iR0 = some (ds, bm) ∧ ds < 2 := by
                    dsimp [actRev', pTr']
                    cases hBlt : Nat.blt degSlot 2 with
                    | true =>
                        have hLt2 : degSlot < 2 := Nat.blt_eq.mp hBlt
                        simp only [↓reduceIte]
                        have hNotInAct : (dL.h, iL, dR.h, iR) ∉ actRev := by
                          intro hIn
                          obtain ⟨ds0, bm0, hg0, _⟩ := (hActIff dL.h iL dR.h iR).mp hIn
                          rw [hNonePTr] at hg0; cases hg0
                        refine ⟨List.nodup_cons.mpr ⟨hNotInAct, hActNd⟩, fun a0 iL0 b0 iR0 => ?_⟩
                        rw [List.mem_cons, hTF_getSet4]
                        by_cases hSame : (a0, iL0, b0, iR0) = (dL.h, iL, dR.h, iR)
                        · injection hSame with ha0 h1; injection h1 with hiL0 h2; injection h2 with hb0 hiR0
                          subst ha0; subst hiL0; subst hb0; subst hiR0
                          simp only [true_or, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_iff]
                          exact ⟨degSlot, bMap, ⟨rfl, rfl⟩, hLt2⟩
                        · have hSameEnc : ¬ (khEncodeInt a0 = khEncodeInt dL.h ∧ iL0 = iL ∧
                              khEncodeInt b0 = khEncodeInt dR.h ∧ iR0 = iR) := by
                            rintro ⟨he1, rfl, he2, rfl⟩
                            exact hSame (by rw [hTF_encInj he1, hTF_encInj he2])
                          simp only [hSame, false_or, hSameEnc, ↓reduceIte]
                          exact hActIff a0 iL0 b0 iR0
                    | false =>
                        have hGe2 : ¬ (degSlot < 2) := by
                          intro hlt; rw [Nat.blt_eq.mpr hlt] at hBlt; cases hBlt
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        refine ⟨hActNd, fun a0 iL0 b0 iR0 => ?_⟩
                        rw [hTF_getSet4]
                        split_ifs with hSameEnc
                        · rcases hSameEnc with ⟨he1, hiL0_eq, he2, hiR0_eq⟩
                          rw [hTF_encInj he1, hiL0_eq, hTF_encInj he2, hiR0_eq]
                          constructor
                          · intro hIn
                            obtain ⟨ds0, bm0, hg0, _⟩ := (hActIff dL.h iL dR.h iR).mp hIn
                            rw [hNonePTr] at hg0; cases hg0
                          · rintro ⟨ds0, bm0, hg0, hlt0⟩
                            injection hg0 with hp; injection hp with hds0 _
                            subst hds0; exact absurd hlt0 hGe2
                        · exact hActIff a0 iL0 b0 iR0

                  
                  let ijKey := Nat.lor (Nat.shiftLeft iL 12) iR
                  rcases hDegSlotCases with hSlot0 | hSlot1_eq | hSlot2_eq
                  · 
                    have hSumEqLo : dL.h + dR.h = hLo := by
                      have hd := hDegSlotIf; rw [hSlot0] at hd
                      by_cases h1 : dL.h + dR.h = hLo
                      · exact h1
                      · rw [if_neg h1] at hd
                        by_cases h2 : dL.h + dR.h = hMid <;> simp [h2] at hd
                    have hBase0 : baseGid = c0 := by dsimp [baseGid]; rw [hSlot0]; rfl
                    have hBB0 : khPairBitsBuild reqPop c0 (1 <<< cRef) 0 0 0 [] = some (added, bw, bList) :=
                      hBase0 ▸ hBB
                    have hBle0 : Nat.ble (Nat.add c0 added) 65534 = true := hBase0 ▸ hBleCap
                    rw [hSlot0] at hStep; dsimp only at hStep
                    rw [hBB0] at hStep; dsimp only at hStep
                    rw [hAdd0] at hStep; dsimp only at hStep
                    rw [hBle0] at hStep; dsimp only at hStep
                    rcases habT : khStrictSetForceOpt khPingBigNat abT ijKey (some bw) with _ | abT'
                    · dsimp only [ijKey] at habT; rw [habT] at hStep; cases hStep
                    · have habT0 := habT; dsimp only [ijKey] at habT0
                      rw [habT0] at hStep; dsimp only at hStep
                      rcases hrc0 : khReifyNat (Nat.add c0 added) with _ | c0'
                      · rw [hrc0] at hStep; cases hStep
                      · rw [hrc0] at hStep; dsimp only at hStep
                        have hc0' : c0' = c0 + added := hR_nat _ _ hrc0
                        have habT'_eq : abT' = khTrieSet abT ijKey (some bw) :=
                          hStrictSetForceOpt _ abT abT' ijKey _ hR_big habT
                        subst hc0'; subst habT'_eq
                        rw [hBase0] at hCapLe hBLSnd hBLBds
                        obtain ⟨hFlSupp, hFlGet2⟩ := h_flush_set pBWa abKey abT ijKey bw hNoneAB
                        have hNewCnt : (if Nat.beq degSlot 0 then (c0 + added, c1, c2)
                            else if Nat.beq degSlot 1 then (c0, c1 + added, c2)
                            else (c0, c1, c2 + added)) = (c0 + added, c1, c2) := by
                          rw [hSlot0]; rfl
                        have hStepFin : khPairIRLoop qTarget dL.h iL dR.h degSlot mwR cycRow qL
                            (iR + 1) oRs (c0 + added) c1 c2 q1 q2
                            (khTrieSet abT ijKey (some bw)) qV1 g2q1 qV2 g2q2 = some out := by
                          rw [hSlot0]; exact hStep
                        have hS1' : SlotTrieSpec pTr' 1 hMid c1 q1 qV1 g2q1 := by
                          dsimp only [pTr']; rw [hSlot0]
                          exact h_slot_other pTr _ _ _ _ 0 bMap 1 hMid c1 q1 qV1 g2q1 (by decide) hNonePTr hSlot1
                        have hS2' : SlotTrieSpec pTr' 2 hHi c2 q2 qV2 g2q2 := by
                          dsimp only [pTr']; rw [hSlot0]
                          exact h_slot_other pTr _ _ _ _ 0 bMap 2 hHi c2 q2 qV2 g2q2 (by decide) hNonePTr hSlot2
                        rw [hNewCnt]
                        refine ⟨c0 + added, c1, c2, q1, q2, khTrieSet abT ijKey (some bw),
                          qV1, g2q1, qV2, g2q2, hStepFin,
                          ⟨hDomAB, hDomQ',
                           ⟨rfl, rfl, rfl, hCapLe, hc1Le, hc2Le, hq1Le, hq2Le, hq1Iff, hq2Iff⟩,
                           hProv', hAct', ?_, ?_, hS1', hS2'⟩⟩
                        · intro k1 t2 hGet
                          rcases hFlSupp k1 t2 hGet with rfl | hOld
                          · exact ⟨dL.h, dR.h, hVisAB, rfl⟩
                          · exact hSupp k1 t2 hOld
                        · intro a0 b0 iL0 iR0 ha0Enc hb0Enc hiL0 hiR0 hLoOrMid
                          dsimp only
                          rw [hFlGet2, hTF_getSet4]
                          have hKeyEqIff :
                              (Nat.lor (Nat.shiftLeft (khEncodeInt a0) 10) (khEncodeInt b0) = abKey ∧
                               Nat.lor (Nat.shiftLeft iL0 12) iR0 = ijKey) ↔
                              (khEncodeInt a0 = khEncodeInt dL.h ∧ iL0 = iL ∧
                               khEncodeInt b0 = khEncodeInt dR.h ∧ iR0 = iR) := by
                            dsimp only [abKey, ijKey]
                            rw [hKey10 (khEncodeInt a0) (khEncodeInt b0) (khEncodeInt dL.h) (khEncodeInt dR.h)
                                  (by omega) (by omega),
                                hKey12 iL0 iR0 iL iR hiR0 (by omega)]
                            exact ⟨fun ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ => ⟨e1, e3, e2, e4⟩,
                                   fun ⟨e1, e3, e2, e4⟩ => ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩⟩
                          by_cases hSameK :
                              Nat.lor (Nat.shiftLeft (khEncodeInt a0) 10) (khEncodeInt b0) = abKey ∧
                              Nat.lor (Nat.shiftLeft iL0 12) iR0 = ijKey
                          · have hSame4 := hKeyEqIff.mp hSameK
                            have ha0Eq : a0 = dL.h := hTF_encInj hSame4.1
                            have hb0Eq : b0 = dR.h := hTF_encInj hSame4.2.2.1
                            rw [if_pos hSameK, if_pos hSame4, Option.getD_some, ha0Eq, hb0Eq, if_pos hSumEqLo]
                            refine ⟨⟨fun h0 => absurd h0 hBwNe0, fun hN => by cases hN⟩,
                              fun _ => ⟨bMap, by rw [hSlot0], hBwLanes⟩⟩
                          · have hNotSame4 : ¬ (khEncodeInt a0 = khEncodeInt dL.h ∧ iL0 = iL ∧
                                khEncodeInt b0 = khEncodeInt dR.h ∧ iR0 = iR) :=
                              fun h4 => hSameK (hKeyEqIff.mpr h4)
                            rw [if_neg hSameK, if_neg hNotSame4]
                            exact hLaneBW a0 b0 iL0 iR0 ha0Enc hb0Enc hiL0 hiR0 hLoOrMid

                  · 
                    have hSumEqMid : dL.h + dR.h = hMid := by
                      have hd := hDegSlotIf; rw [hSlot1_eq] at hd
                      by_cases h1 : dL.h + dR.h = hLo
                      · rw [if_pos h1] at hd; omega
                      · rw [if_neg h1] at hd
                        by_cases h2 : dL.h + dR.h = hMid
                        · exact h2
                        · rw [if_neg h2] at hd; omega
                    have hSumNeLo : dL.h + dR.h ≠ hLo := by dsimp only [hLo]; omega
                    have hBase1 : baseGid = c1 := by dsimp [baseGid]; rw [hSlot1_eq]; rfl
                    have hBB1 : khPairBitsBuild reqPop c1 (1 <<< cRef) 0 0 0 [] = some (added, bw, bList) :=
                      hBase1 ▸ hBB
                    have hBle1 : Nat.ble (Nat.add c1 added) 65534 = true := hBase1 ▸ hBleCap
                    rw [hSlot1_eq] at hStep; dsimp only at hStep
                    rw [hBB1] at hStep; dsimp only at hStep
                    rw [hAdd0] at hStep; dsimp only at hStep
                    rw [hBle1] at hStep; dsimp only at hStep
                    rcases habT : khStrictSetForceOpt khPingBigNat abT ijKey (some bw) with _ | abT'
                    · dsimp only [ijKey] at habT; rw [habT] at hStep; cases hStep
                    · have habT0 := habT; dsimp only [ijKey] at habT0
                      rw [habT0] at hStep; dsimp only at hStep
                      cases hBleQ1 : Nat.ble (Nat.add q1 1) 65535 with
                      | false => rw [hBleQ1] at hStep; cases hStep
                      | true =>
                          rw [hBleQ1] at hStep; dsimp only at hStep
                          rcases hQV1 : khVec65536SetOpt khPairRfQ qV1 q1 (dL.h, iL, dR.h, iR, bList) with _ | qV1'
                          · rw [hQV1] at hStep; cases hStep
                          · rcases hG2Q1 : khSetManyVec65536Nat bList (Nat.add q1 1) g2q1 with _ | g2q1'
                            · rw [hQV1, hG2Q1] at hStep; cases hStep
                            · rcases hrc1 : khReifyNat (Nat.add c1 added) with _ | c1'
                              · rw [hQV1, hG2Q1, hrc1] at hStep; cases hStep
                              · rcases hrq1 : khReifyNat (Nat.add q1 1) with _ | q1'
                                · rw [hQV1, hG2Q1, hrc1, hrq1] at hStep; cases hStep
                                · rw [hQV1, hG2Q1, hrc1, hrq1] at hStep; dsimp only at hStep
                                  have hc1' : c1' = c1 + added := hR_nat _ _ hrc1
                                  have hq1' : q1' = q1 + 1 := hR_nat _ _ hrq1
                                  have habT'_eq : abT' = khTrieSet abT ijKey (some bw) :=
                                    hStrictSetForceOpt _ abT abT' ijKey _ hR_big habT
                                  subst hc1'; subst hq1'; subst habT'_eq
                                  rw [hBase1] at hCapLe hBLSnd hBLBds
                                  have hQ1Le' : q1 + 1 ≤ 65535 := Nat.ble_eq.mp hBleQ1
                                  obtain ⟨hFlSupp, hFlGet2⟩ := h_flush_set pBWa abKey abT ijKey bw hNoneAB
                                  have hNewCnt : (if Nat.beq degSlot 0 then (c0 + added, c1, c2)
                                      else if Nat.beq degSlot 1 then (c0, c1 + added, c2)
                                      else (c0, c1, c2 + added)) = (c0, c1 + added, c2) := by
                                    rw [hSlot1_eq]; rfl
                                  have hStepFin : khPairIRLoop qTarget dL.h iL dR.h degSlot mwR cycRow qL
                                      (iR + 1) oRs c0 (c1 + added) c2 (q1 + 1) q2
                                      (khTrieSet abT ijKey (some bw)) qV1' g2q1' qV2 g2q2 = some out := by
                                    rw [hSlot1_eq]; exact hStep
                                  have hS1' : SlotTrieSpec pTr' 1 hMid (c1 + added) (q1 + 1) qV1' g2q1' := by
                                    dsimp only [pTr']; rw [hSlot1_eq]
                                    exact h_slot_same pTr dL.h iL dR.h iR 1 hMid c1 q1 added bMap bList
                                      qV1 qV1' g2q1 g2q1' hSumEqMid haEnc hbEnc
                                      ⟨dL, hdL, rfl, hiL⟩ ⟨dR, hdR, rfl, hiR⟩
                                      hAddPos hCapLe hQ1Le' hNonePTr hBLNd1 hBLNd2 hBLSnd hBLBds hBLIff hQV1 hG2Q1 hSlot1
                                  have hS2' : SlotTrieSpec pTr' 2 hHi c2 q2 qV2 g2q2 := by
                                    dsimp only [pTr']; rw [hSlot1_eq]
                                    exact h_slot_other pTr _ _ _ _ 1 bMap 2 hHi c2 q2 qV2 g2q2 (by decide) hNonePTr hSlot2
                                  rw [hNewCnt]
                                  refine ⟨c0, c1 + added, c2, q1 + 1, q2, khTrieSet abT ijKey (some bw),
                                    qV1', g2q1', qV2, g2q2, hStepFin,
                                    ⟨hDomAB, hDomQ',
                                     ⟨rfl, rfl, rfl, hc0Le, hCapLe, hc2Le, hQ1Le', hq2Le, by omega, hq2Iff⟩,
                                     hProv', hAct', ?_, ?_, hS1', hS2'⟩⟩
                                  · intro k1 t2 hGet
                                    rcases hFlSupp k1 t2 hGet with rfl | hOld
                                    · exact ⟨dL.h, dR.h, hVisAB, rfl⟩
                                    · exact hSupp k1 t2 hOld
                                  · intro a0 b0 iL0 iR0 ha0Enc hb0Enc hiL0 hiR0 hLoOrMid
                                    dsimp only
                                    rw [hFlGet2, hTF_getSet4]
                                    have hKeyEqIff :
                                        (Nat.lor (Nat.shiftLeft (khEncodeInt a0) 10) (khEncodeInt b0) = abKey ∧
                                         Nat.lor (Nat.shiftLeft iL0 12) iR0 = ijKey) ↔
                                        (khEncodeInt a0 = khEncodeInt dL.h ∧ iL0 = iL ∧
                                         khEncodeInt b0 = khEncodeInt dR.h ∧ iR0 = iR) := by
                                      dsimp only [abKey, ijKey]
                                      rw [hKey10 (khEncodeInt a0) (khEncodeInt b0) (khEncodeInt dL.h) (khEncodeInt dR.h)
                                            (by omega) (by omega),
                                          hKey12 iL0 iR0 iL iR hiR0 (by omega)]
                                      exact ⟨fun ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ => ⟨e1, e3, e2, e4⟩,
                                             fun ⟨e1, e3, e2, e4⟩ => ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩⟩
                                    by_cases hSameK :
                                        Nat.lor (Nat.shiftLeft (khEncodeInt a0) 10) (khEncodeInt b0) = abKey ∧
                                        Nat.lor (Nat.shiftLeft iL0 12) iR0 = ijKey
                                    · have hSame4 := hKeyEqIff.mp hSameK
                                      have ha0Eq : a0 = dL.h := hTF_encInj hSame4.1
                                      have hb0Eq : b0 = dR.h := hTF_encInj hSame4.2.2.1
                                      rw [if_pos hSameK, if_pos hSame4, Option.getD_some, ha0Eq, hb0Eq, if_neg hSumNeLo]
                                      refine ⟨⟨fun h0 => absurd h0 hBwNe0, fun hN => by cases hN⟩,
                                        fun _ => ⟨bMap, by rw [hSlot1_eq], hBwLanes⟩⟩
                                    · have hNotSame4 : ¬ (khEncodeInt a0 = khEncodeInt dL.h ∧ iL0 = iL ∧
                                          khEncodeInt b0 = khEncodeInt dR.h ∧ iR0 = iR) :=
                                        fun h4 => hSameK (hKeyEqIff.mpr h4)
                                      rw [if_neg hSameK, if_neg hNotSame4]
                                      exact hLaneBW a0 b0 iL0 iR0 ha0Enc hb0Enc hiL0 hiR0 hLoOrMid

                  · 
                    have hSumEqHi : dL.h + dR.h = hHi := by
                      have hd := hDegSlotIf; rw [hSlot2_eq] at hd
                      by_cases h1 : dL.h + dR.h = hLo
                      · rw [if_pos h1] at hd; omega
                      · rw [if_neg h1] at hd
                        by_cases h2 : dL.h + dR.h = hMid
                        · rw [if_pos h2] at hd; omega
                        · dsimp only [hLo, hHi] at *; omega
                    have hBase2 : baseGid = c2 := by dsimp [baseGid]; rw [hSlot2_eq]; rfl
                    have hBB2 : khPairBitsBuild reqPop c2 (1 <<< cRef) 0 0 0 [] = some (added, bw, bList) :=
                      hBase2 ▸ hBB
                    have hBle2 : Nat.ble (Nat.add c2 added) 65534 = true := hBase2 ▸ hBleCap
                    rw [hSlot2_eq] at hStep; dsimp only at hStep
                    rw [hBB2] at hStep; dsimp only at hStep
                    rw [hAdd0] at hStep; dsimp only at hStep
                    rw [hBle2] at hStep; dsimp only at hStep
                    cases hBleQ2 : Nat.ble (Nat.add q2 1) 65535 with
                    | false => rw [hBleQ2] at hStep; cases hStep
                    | true =>
                        rw [hBleQ2] at hStep; dsimp only at hStep
                        rcases hQV2 : khVec65536SetOpt khPairRfQ qV2 q2 (dL.h, iL, dR.h, iR, bList) with _ | qV2'
                        · rw [hQV2] at hStep; cases hStep
                        · rcases hG2Q2 : khSetManyVec65536Nat bList (Nat.add q2 1) g2q2 with _ | g2q2'
                          · rw [hQV2, hG2Q2] at hStep; cases hStep
                          · rcases hrc2 : khReifyNat (Nat.add c2 added) with _ | c2'
                            · rw [hQV2, hG2Q2, hrc2] at hStep; cases hStep
                            · rcases hrq2 : khReifyNat (Nat.add q2 1) with _ | q2'
                              · rw [hQV2, hG2Q2, hrc2, hrq2] at hStep; cases hStep
                              · rw [hQV2, hG2Q2, hrc2, hrq2] at hStep; dsimp only at hStep
                                have hc2' : c2' = c2 + added := hR_nat _ _ hrc2
                                have hq2' : q2' = q2 + 1 := hR_nat _ _ hrq2
                                subst hc2'; subst hq2'
                                rw [hBase2] at hCapLe hBLSnd hBLBds
                                have hQ2Le' : q2 + 1 ≤ 65535 := Nat.ble_eq.mp hBleQ2
                                have hNewCnt : (if Nat.beq degSlot 0 then (c0 + added, c1, c2)
                                    else if Nat.beq degSlot 1 then (c0, c1 + added, c2)
                                    else (c0, c1, c2 + added)) = (c0, c1, c2 + added) := by
                                  rw [hSlot2_eq]; rfl
                                have hStepFin : khPairIRLoop qTarget dL.h iL dR.h degSlot mwR cycRow qL
                                    (iR + 1) oRs c0 c1 (c2 + added) q1 (q2 + 1)
                                    abT qV1 g2q1 qV2' g2q2' = some out := by
                                  rw [hSlot2_eq]; exact hStep
                                have hS1' : SlotTrieSpec pTr' 1 hMid c1 q1 qV1 g2q1 := by
                                  dsimp only [pTr']; rw [hSlot2_eq]
                                  exact h_slot_other pTr _ _ _ _ 2 bMap 1 hMid c1 q1 qV1 g2q1 (by decide) hNonePTr hSlot1
                                have hS2' : SlotTrieSpec pTr' 2 hHi (c2 + added) (q2 + 1) qV2' g2q2' := by
                                  dsimp only [pTr']; rw [hSlot2_eq]
                                  exact h_slot_same pTr dL.h iL dR.h iR 2 hHi c2 q2 added bMap bList
                                    qV2 qV2' g2q2 g2q2' hSumEqHi haEnc hbEnc
                                    ⟨dL, hdL, rfl, hiL⟩ ⟨dR, hdR, rfl, hiR⟩
                                    hAddPos hCapLe hQ2Le' hNonePTr hBLNd1 hBLNd2 hBLSnd hBLBds hBLIff hQV2 hG2Q2 hSlot2
                                rw [hNewCnt]
                                refine ⟨c0, c1, c2 + added, q1, q2 + 1, abT,
                                  qV1, g2q1, qV2', g2q2', hStepFin,
                                  ⟨hDomAB, hDomQ',
                                   ⟨rfl, rfl, rfl, hc0Le, hc1Le, hCapLe, hq1Le, hQ2Le', hq1Iff, by omega⟩,
                                   hProv', hAct', hSupp, ?_, hS1', hS2'⟩⟩
                                intro a0 b0 iL0 iR0 ha0Enc hb0Enc hiL0 hiR0 hLoOrMid
                                dsimp only
                                rw [hTF_getSet4]
                                have hNotSame4 : ¬ (khEncodeInt a0 = khEncodeInt dL.h ∧ iL0 = iL ∧
                                    khEncodeInt b0 = khEncodeInt dR.h ∧ iR0 = iR) := by
                                  rintro ⟨he1, _, he2, _⟩
                                  have ha0 : a0 = dL.h := hTF_encInj he1
                                  have hb0 : b0 = dR.h := hTF_encInj he2
                                  subst ha0; subst hb0
                                  dsimp only [hLo, hHi] at hLoOrMid hSumEqHi; omega
                                rw [if_neg hNotSame4]
                                exact hLaneBW a0 b0 iL0 iR0 ha0Enc hb0Enc hiL0 hiR0 hLoOrMid

  
  
  
  have h_iRLoop_sim : ∀ (oRs : List (KhMatching × ℤ)) (prefR : List (KhMatching × ℤ))
      (VisAB : ℤ × ℤ → Prop) (VisQ : ℤ × ℕ × ℤ × ℕ → Prop)
      (dL dR : KhTangleDeg) (mwL mwR iL : ℕ) (qL : ℤ)
      (pBWa : KhNatTrie (KhNatTrie ℕ)) (abT : KhNatTrie ℕ)
      (c0 c1 c2 q1 q2 : ℕ)
      (qV1 : KhVec65536 KhTargetQuadInfo) (g2q1 : KhVec65536 ℕ)
      (qV2 : KhVec65536 KhTargetQuadInfo) (g2q2 : KhVec65536 ℕ)
      (refSt : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ))
      (out : ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie ℕ ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ),
      dR.objs = prefR ++ oRs →
      dL ∈ degsL → dR ∈ degsR →
      hLo ≤ dL.h + dR.h → dL.h + dR.h ≤ hHi →
      khEncodeInt dL.h ≤ 1023 → khEncodeInt dR.h ≤ 1023 →
      iL < dL.objs.length →
      (dL.objs.getD iL ([], 0)).2 = qL →
      mwL = ((khTrieGet midLMap (khEncodeInt dL.h)).getD (0, 0)).2 →
      mwR = ((khTrieGet midRMap (khEncodeInt dR.h)).getD (0, 0)).2 →
      VisAB (dL.h, dR.h) →
      (∀ iR0, prefR.length ≤ iR0 → ¬ VisQ (dL.h, iL, dR.h, iR0)) →
      let abKey := Nat.lor (Nat.shiftLeft (khEncodeInt dL.h) 10) (khEncodeInt dR.h)
      let degSlot : ℕ :=
        match khIntEq (Int.add dL.h dR.h) (Int.sub hMid 1) with
        | true => 0
        | false => match khIntEq (Int.add dL.h dR.h) hMid with | true => 1 | false => 2
      let midL := Nat.land (Nat.shiftRight mwL (Nat.shiftLeft iL 4)) 65535
      let cycRow := khVec256Get cycVec midL
      khTrieGet pBWa abKey = none →
      BasisInv VisAB VisQ c0 c1 c2 q1 q2 (flushBW pBWa abKey abT) qV1 g2q1 qV2 g2q2
        ((List.range prefR.length).foldl (fun st iR => refIRBody dL dR st iL iR) refSt) →
      khPairIRLoop qTarget dL.h iL dR.h degSlot mwR cycRow qL
        prefR.length oRs c0 c1 c2 q1 q2 abT qV1 g2q1 qV2 g2q2 = some out →
      let (c0e, c1e, c2e, q1e, q2e, abTe, qV1e, g2q1e, qV2e, g2q2e) := out
      BasisInv VisAB
        (fun q => VisQ q ∨ ∃ iR0, prefR.length ≤ iR0 ∧ iR0 < dR.objs.length ∧ q = (dL.h, iL, dR.h, iR0))
        c0e c1e c2e q1e q2e (flushBW pBWa abKey abTe) qV1e g2q1e qV2e g2q2e
        ((List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) refSt) := by
    intro oRs
    induction oRs with
    | nil =>
        intro prefR VisAB VisQ dL dR mwL mwR iL qL pBWa abT c0 c1 c2 q1 q2 qV1 g2q1 qV2 g2q2
          refSt out hEqObjs _ _ _ _ _ _ _ _ _ _ _ _ abKey degSlot midL cycRow _ hInv hStep
        rw [List.append_nil] at hEqObjs
        unfold khPairIRLoop at hStep
        rw [← Option.some.inj hStep, hEqObjs]
        dsimp only
        refine h_basisInv_weaken VisAB VisAB VisQ
          (fun q => VisQ q ∨ ∃ iR0, prefR.length ≤ iR0 ∧ iR0 < prefR.length ∧ q = (dL.h, iL, dR.h, iR0))
          c0 c1 c2 q1 q2 (flushBW pBWa abKey abT) qV1 g2q1 qV2 g2q2
          ((List.range prefR.length).foldl (fun st iR => refIRBody dL dR st iL iR) refSt)
          hInv (fun _ h => h) (fun _ h => Or.inl h) hInv.1 ?_
        intro a0 iL0 b0 iR0 hq
        rcases hq with hOld | ⟨iR1, hge1, hlt1, _⟩
        · exact hInv.2.1 a0 iL0 b0 iR0 hOld
        · omega
    | cons oR rest ih =>
        rcases oR with ⟨MR, qR⟩
        intro prefR VisAB VisQ dL dR mwL mwR iL qL pBWa abT c0 c1 c2 q1 q2 qV1 g2q1 qV2 g2q2
          refSt out hEqObjs hdL hdR hSumGe hSumLe haEnc hbEnc hiL hqL hmwL hmwR hVisAB hFresh
          abKey degSlot midL cycRow hNoneAB hInv hStep
        have hiRLt : prefR.length < dR.objs.length := by
          rw [hEqObjs, List.length_append, List.length_cons]; omega
        have hGetDObj : dR.objs.getD prefR.length ([], 0) = (MR, qR) := by
          rw [hEqObjs]; exact hGetD_append prefR (MR, qR) rest ([], 0)
        have hStep' : khPairIRLoop qTarget dL.h iL dR.h degSlot mwR cycRow qL
            prefR.length (((dR.objs.getD prefR.length ([], 0)).1, qR) :: rest)
            c0 c1 c2 q1 q2 abT qV1 g2q1 qV2 g2q2 = some out := by
          rw [hGetDObj]; exact hStep
        obtain ⟨c0', c1', c2', q1', q2', abT', qV1', g2q1', qV2', g2q2', hStepNext, hInvNext⟩ :=
          h_quad_step VisAB VisQ dL dR mwL mwR iL prefR.length qL qR pBWa abT
            c0 c1 c2 q1 q2 qV1 g2q1 qV2 g2q2
            ((List.range prefR.length).foldl (fun st iR => refIRBody dL dR st iL iR) refSt)
            rest out hdL hdR hSumGe hSumLe haEnc hbEnc hiL hiRLt hqL
            (by rw [hGetDObj]) hmwL hmwR hVisAB (hFresh prefR.length (le_refl _))
            hNoneAB hInv hStep'
        have hPrefApp : dR.objs = (prefR ++ [(MR, qR)]) ++ rest := by
          rw [List.append_assoc, List.singleton_append]; exact hEqObjs
        have hLenApp : (prefR ++ [(MR, qR)]).length = prefR.length + 1 := by simp
        have hFoldNext : (List.range (prefR ++ [(MR, qR)]).length).foldl
            (fun st iR => refIRBody dL dR st iL iR) refSt =
            refIRBody dL dR ((List.range prefR.length).foldl (fun st iR => refIRBody dL dR st iL iR) refSt)
              iL prefR.length := by
          rw [hLenApp, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hFreshNext : ∀ iR0, (prefR ++ [(MR, qR)]).length ≤ iR0 →
            ¬ (VisQ (dL.h, iL, dR.h, iR0) ∨ (dL.h, iL, dR.h, iR0) = (dL.h, iL, dR.h, prefR.length)) := by
          intro iR0 hge
          rw [hLenApp] at hge
          rintro (hOld | hEq)
          · exact hFresh iR0 (by omega) hOld
          · injection hEq with _ h1; injection h1 with _ h2; injection h2 with _ h3; omega
        rw [← hLenApp] at hStepNext
        rw [← hFoldNext] at hInvNext
        have hIH := ih (prefR ++ [(MR, qR)]) VisAB
          (fun q => VisQ q ∨ q = (dL.h, iL, dR.h, prefR.length))
          dL dR mwL mwR iL qL pBWa abT' c0' c1' c2' q1' q2' qV1' g2q1' qV2' g2q2'
          refSt out hPrefApp hdL hdR hSumGe hSumLe haEnc hbEnc hiL hqL hmwL hmwR hVisAB
          hFreshNext hNoneAB hInvNext hStepNext
        rcases out with ⟨c0e, c1e, c2e, q1e, q2e, abTe, qV1e, g2q1e, qV2e, g2q2e⟩
        dsimp only at hIH ⊢
        refine h_basisInv_weaken VisAB VisAB
          (fun q => (VisQ q ∨ q = (dL.h, iL, dR.h, prefR.length)) ∨
            ∃ iR0, (prefR ++ [(MR, qR)]).length ≤ iR0 ∧ iR0 < dR.objs.length ∧ q = (dL.h, iL, dR.h, iR0))
          (fun q => VisQ q ∨ ∃ iR0, prefR.length ≤ iR0 ∧ iR0 < dR.objs.length ∧ q = (dL.h, iL, dR.h, iR0))
          c0e c1e c2e q1e q2e (flushBW pBWa abKey abTe) qV1e g2q1e qV2e g2q2e
          ((List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) refSt)
          hIH (fun _ h => h) ?_ hIH.1 ?_
        · intro q hq
          rcases hq with (hOld | rfl) | ⟨iR0, hge, hlt, rfl⟩
          · exact Or.inl hOld
          · exact Or.inr ⟨prefR.length, le_refl _, hiRLt, rfl⟩
          · rw [hLenApp] at hge
            exact Or.inr ⟨iR0, by omega, hlt, rfl⟩
        · intro a0 iL0 b0 iR0 hq
          rcases hq with hOld | ⟨iR1, hge1, hlt1, hEq⟩
          · exact hIH.2.1 a0 iL0 b0 iR0 (Or.inl (Or.inl hOld))
          · by_cases hiR1 : iR1 = prefR.length
            · subst hiR1
              exact hIH.2.1 a0 iL0 b0 iR0 (Or.inl (Or.inr hEq))
            · exact hIH.2.1 a0 iL0 b0 iR0 (Or.inr ⟨iR1, by rw [hLenApp]; omega, hlt1, hEq⟩)

  have h_iLLoop_sim : ∀ (oLs : List (KhMatching × ℤ)) (prefL : List (KhMatching × ℤ))
      (VisAB : ℤ × ℤ → Prop) (VisQ : ℤ × ℕ × ℤ × ℕ → Prop)
      (dL dR : KhTangleDeg) (mwL mwR : ℕ)
      (pBWa : KhNatTrie (KhNatTrie ℕ)) (abTr : KhNatTrie ℕ)
      (c0 c1 c2 q1 q2 : ℕ)
      (qV1 : KhVec65536 KhTargetQuadInfo) (g2q1 : KhVec65536 ℕ)
      (qV2 : KhVec65536 KhTargetQuadInfo) (g2q2 : KhVec65536 ℕ)
      (refSt : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ))
      (out : ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie ℕ ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ),
      dL.objs = prefL ++ oLs →
      dL ∈ degsL → dR ∈ degsR →
      hLo ≤ dL.h + dR.h → dL.h + dR.h ≤ hHi →
      khEncodeInt dL.h ≤ 1023 → khEncodeInt dR.h ≤ 1023 →
      mwL = ((khTrieGet midLMap (khEncodeInt dL.h)).getD (0, 0)).2 →
      mwR = ((khTrieGet midRMap (khEncodeInt dR.h)).getD (0, 0)).2 →
      VisAB (dL.h, dR.h) →
      (∀ iL0 iR0, prefL.length ≤ iL0 → ¬ VisQ (dL.h, iL0, dR.h, iR0)) →
      let abKey := Nat.lor (Nat.shiftLeft (khEncodeInt dL.h) 10) (khEncodeInt dR.h)
      let degSlot : ℕ :=
        match khIntEq (Int.add dL.h dR.h) (Int.sub hMid 1) with
        | true => 0
        | false => match khIntEq (Int.add dL.h dR.h) hMid with | true => 1 | false => 2
      khTrieGet pBWa abKey = none →
      BasisInv VisAB VisQ c0 c1 c2 q1 q2 (flushBW pBWa abKey abTr) qV1 g2q1 qV2 g2q2
        ((List.range prefL.length).foldl (fun stIL iL =>
          (List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) stIL) refSt) →
      khPairILLoop qTarget dL.h dR.h degSlot mwL mwR cycVec dR.objs
        prefL.length oLs c0 c1 c2 q1 q2 abTr qV1 g2q1 qV2 g2q2 = some out →
      let (c0e, c1e, c2e, q1e, q2e, abTe, qV1e, g2q1e, qV2e, g2q2e) := out
      BasisInv VisAB
        (fun q => VisQ q ∨ ∃ iL0 iR0, prefL.length ≤ iL0 ∧ iL0 < dL.objs.length ∧ iR0 < dR.objs.length ∧ q = (dL.h, iL0, dR.h, iR0))
        c0e c1e c2e q1e q2e (flushBW pBWa abKey abTe) qV1e g2q1e qV2e g2q2e
        ((List.range dL.objs.length).foldl (fun stIL iL =>
          (List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) stIL) refSt) := by
    intro oLs
    induction oLs with
    | nil =>
        intro prefL VisAB VisQ dL dR mwL mwR pBWa abTr c0 c1 c2 q1 q2 qV1 g2q1 qV2 g2q2
          refSt out hEqObjs _ _ _ _ _ _ _ _ _ _ abKey degSlot _ hInv hStep
        rw [List.append_nil] at hEqObjs
        unfold khPairILLoop at hStep
        rw [← Option.some.inj hStep, hEqObjs]
        dsimp only
        refine h_basisInv_weaken VisAB VisAB VisQ
          (fun q => VisQ q ∨ ∃ iL0 iR0, prefL.length ≤ iL0 ∧ iL0 < prefL.length ∧ iR0 < dR.objs.length ∧ q = (dL.h, iL0, dR.h, iR0))
          c0 c1 c2 q1 q2 (flushBW pBWa abKey abTr) qV1 g2q1 qV2 g2q2
          ((List.range prefL.length).foldl (fun stIL iL =>
            (List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) stIL) refSt)
          hInv (fun _ h => h) (fun _ h => Or.inl h) hInv.1 ?_
        intro a0 iL0 b0 iR0 hq
        rcases hq with hOld | ⟨iL1, _, hge1, hlt1, _, _⟩
        · exact hInv.2.1 a0 iL0 b0 iR0 hOld
        · omega
    | cons oL rest ih =>
        rcases oL with ⟨ML, qL⟩
        intro prefL VisAB VisQ dL dR mwL mwR pBWa abTr c0 c1 c2 q1 q2 qV1 g2q1 qV2 g2q2
          refSt out hEqObjs hdL hdR hSumGe hSumLe haEnc hbEnc hmwL hmwR hVisAB hFresh
          abKey degSlot hNoneAB hInv hStep
        have hiLLt : prefL.length < dL.objs.length := by
          rw [hEqObjs, List.length_append, List.length_cons]; omega
        have hGetDObj : dL.objs.getD prefL.length ([], 0) = (ML, qL) := by
          rw [hEqObjs]; exact hGetD_append prefL (ML, qL) rest ([], 0)
        unfold khPairILLoop at hStep
        dsimp only at hStep
        rcases hIR : khPairIRLoop qTarget dL.h prefL.length dR.h degSlot mwR
            (khVec256Get cycVec (Nat.land (Nat.shiftRight mwL (Nat.shiftLeft prefL.length 4)) 65535)) qL
            0 dR.objs c0 c1 c2 q1 q2 abTr qV1 g2q1 qV2 g2q2 with
          _ | ⟨c0d, c1d, c2d, q1d, q2d, abTr', qV1d, g2q1d, qV2d, g2q2d⟩
        · rw [hIR] at hStep; cases hStep
        · rcases hriL : khReifyNat (Nat.add prefL.length 1) with _ | iL'
          · rw [hIR, hriL] at hStep; cases hStep
          · rw [hIR, hriL] at hStep
            have hiL' : iL' = prefL.length + 1 := hR_nat _ _ hriL
            subst hiL'
            have hSimIR := h_iRLoop_sim dR.objs [] VisAB VisQ dL dR mwL mwR prefL.length qL
              pBWa abTr c0 c1 c2 q1 q2 qV1 g2q1 qV2 g2q2
              ((List.range prefL.length).foldl (fun stIL iL =>
                (List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) stIL) refSt)
              (c0d, c1d, c2d, q1d, q2d, abTr', qV1d, g2q1d, qV2d, g2q2d)
              rfl hdL hdR hSumGe hSumLe haEnc hbEnc hiLLt (by rw [hGetDObj]) hmwL hmwR hVisAB
              (fun iR0 _ => hFresh prefL.length iR0 (le_refl _)) hNoneAB hInv hIR
            dsimp only at hSimIR
            have hPrefApp : dL.objs = (prefL ++ [(ML, qL)]) ++ rest := by
              rw [List.append_assoc, List.singleton_append]; exact hEqObjs
            have hLenApp : (prefL ++ [(ML, qL)]).length = prefL.length + 1 := by simp
            have hFoldNext : (List.range (prefL ++ [(ML, qL)]).length).foldl (fun stIL iL =>
                (List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) stIL) refSt =
                (List.range dR.objs.length).foldl (fun st iR =>
                  refIRBody dL dR st prefL.length iR)
                  ((List.range prefL.length).foldl (fun stIL iL =>
                    (List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) stIL) refSt) := by
              rw [hLenApp, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            let VisQ_row : ℤ × ℕ × ℤ × ℕ → Prop :=
              fun q => VisQ q ∨ ∃ iR0, ([] : List (KhMatching × ℤ)).length ≤ iR0 ∧ iR0 < dR.objs.length ∧ q = (dL.h, prefL.length, dR.h, iR0)
            have hFreshNext : ∀ iL0 iR0, (prefL ++ [(ML, qL)]).length ≤ iL0 →
                ¬ VisQ_row (dL.h, iL0, dR.h, iR0) := by
              intro iL0 iR0 hge
              rw [hLenApp] at hge
              rintro (hOld | ⟨iR1, _, _, hEq⟩)
              · exact hFresh iL0 iR0 (by omega) hOld
              · injection hEq with _ h1; injection h1 with h2 _; omega
            rw [← hLenApp] at hStep
            rw [← hFoldNext] at hSimIR
            have hIH := ih (prefL ++ [(ML, qL)]) VisAB VisQ_row dL dR mwL mwR pBWa abTr'
              c0d c1d c2d q1d q2d qV1d g2q1d qV2d g2q2d refSt out
              hPrefApp hdL hdR hSumGe hSumLe haEnc hbEnc hmwL hmwR hVisAB hFreshNext hNoneAB hSimIR hStep
            rcases out with ⟨c0e, c1e, c2e, q1e, q2e, abTe, qV1e, g2q1e, qV2e, g2q2e⟩
            dsimp only at hIH ⊢
            refine h_basisInv_weaken VisAB VisAB
              (fun q => VisQ_row q ∨
                ∃ iL0 iR0, (prefL ++ [(ML, qL)]).length ≤ iL0 ∧ iL0 < dL.objs.length ∧ iR0 < dR.objs.length ∧ q = (dL.h, iL0, dR.h, iR0))
              (fun q => VisQ q ∨
                ∃ iL0 iR0, prefL.length ≤ iL0 ∧ iL0 < dL.objs.length ∧ iR0 < dR.objs.length ∧ q = (dL.h, iL0, dR.h, iR0))
              c0e c1e c2e q1e q2e (flushBW pBWa abKey abTe) qV1e g2q1e qV2e g2q2e
              ((List.range dL.objs.length).foldl (fun stIL iL =>
                (List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) stIL) refSt)
              hIH (fun _ h => h) ?_ hIH.1 ?_
            · intro q hq
              rcases hq with (hOld | ⟨iR1, _, hltR, rfl⟩) | ⟨iL0, iR0, hgeL, hltL, hltR, rfl⟩
              · exact Or.inl hOld
              · exact Or.inr ⟨prefL.length, iR1, le_refl _, hiLLt, hltR, rfl⟩
              · rw [hLenApp] at hgeL
                exact Or.inr ⟨iL0, iR0, by omega, hltL, hltR, rfl⟩
            · intro a0 iL0 b0 iR0 hq
              rcases hq with hOld | ⟨iL1, iR1, hgeL, hltL, hltR, hEq⟩
              · exact hIH.2.1 a0 iL0 b0 iR0 (Or.inl (Or.inl hOld))
              · by_cases hiL1 : iL1 = prefL.length
                · subst hiL1
                  exact hIH.2.1 a0 iL0 b0 iR0 (Or.inl (Or.inr ⟨iR1, Nat.zero_le _, hltR, hEq⟩))
                · exact hIH.2.1 a0 iL0 b0 iR0 (Or.inr ⟨iL1, iR1, by rw [hLenApp]; omega, hltL, hltR, hEq⟩)

  let refDRBody (dL : KhTangleDeg)
      (stR : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ))
      (dR : KhTangleDeg) :
      (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ) :=
    let h := dL.h + dR.h
    if !khIntLe hLo h || !khIntLe h hHi then stR
    else
      (List.range dL.objs.length).foldl (fun stIL iL =>
        (List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) stIL) stR

  have h_basisRLoop_sim : ∀ (dRs : List KhTangleDeg) (prefDR : List KhTangleDeg)
      (VisAB : ℤ × ℤ → Prop) (VisQ : ℤ × ℕ × ℤ × ℕ → Prop)
      (dL : KhTangleDeg) (mwL : ℕ)
      (c0a c1a c2a q1a q2a : ℕ) (pBWa : KhNatTrie (KhNatTrie ℕ))
      (qV1a : KhVec65536 KhTargetQuadInfo) (g2q1a : KhVec65536 ℕ)
      (qV2a : KhVec65536 KhTargetQuadInfo) (g2q2a : KhVec65536 ℕ)
      (refSt : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ))
      (out : ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie (KhNatTrie ℕ) ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ),
      degsR = prefDR ++ dRs →
      dL ∈ degsL →
      mwL = ((khTrieGet midLMap (khEncodeInt dL.h)).getD (0, 0)).2 →
      (∀ dR0 ∈ dRs, ¬ VisAB (dL.h, dR0.h)) →
      (∀ dR0 ∈ dRs, ∀ iL0 iR0, ¬ VisQ (dL.h, iL0, dR0.h, iR0)) →
      BasisInv VisAB VisQ c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a
        (prefDR.foldl (refDRBody dL) refSt) →
      khPairBasisRLoop qTarget hMid midRMap cycVec dL mwL dRs
        c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a = some out →
      let (c0e, c1e, c2e, q1e, q2e, pBWe, qV1e, g2q1e, qV2e, g2q2e) := out
      BasisInv
        (fun p => VisAB p ∨ ∃ dR0 ∈ dRs, hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧ p = (dL.h, dR0.h))
        (fun q => VisQ q ∨ ∃ dR0 ∈ dRs, ∃ iL0 iR0,
          hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧
          iL0 < dL.objs.length ∧ iR0 < dR0.objs.length ∧ q = (dL.h, iL0, dR0.h, iR0))
        c0e c1e c2e q1e q2e pBWe qV1e g2q1e qV2e g2q2e
        (degsR.foldl (refDRBody dL) refSt) := by
    intro dRs
    induction dRs with
    | nil =>
        intro prefDR VisAB VisQ dL mwL c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a
          refSt out hEqDR _ _ _ _ hInv hStep
        rw [List.append_nil] at hEqDR
        unfold khPairBasisRLoop at hStep
        rw [← Option.some.inj hStep, hEqDR]
        dsimp only
        refine h_basisInv_weaken VisAB
          (fun p => VisAB p ∨ ∃ dR0 ∈ ([] : List KhTangleDeg), hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧ p = (dL.h, dR0.h))
          VisQ
          (fun q => VisQ q ∨ ∃ dR0 ∈ ([] : List KhTangleDeg), ∃ iL0 iR0,
            hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧
            iL0 < dL.objs.length ∧ iR0 < dR0.objs.length ∧ q = (dL.h, iL0, dR0.h, iR0))
          c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a (prefDR.foldl (refDRBody dL) refSt)
          hInv (fun _ h => Or.inl h) (fun _ h => Or.inl h) ?_ ?_
        · intro a0 b0 hp
          rcases hp with hOld | ⟨_, hIn, _⟩
          · exact hInv.1 a0 b0 hOld
          · cases hIn
        · intro a0 iL0 b0 iR0 hq
          rcases hq with hOld | ⟨_, hIn, _⟩
          · exact hInv.2.1 a0 iL0 b0 iR0 hOld
          · cases hIn
    | cons dR rest ih =>
        intro prefDR VisAB VisQ dL mwL c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a
          refSt out hEqDR hdL hmwL hFreshAB hFreshQ hInv hStep
        have hdRMem : dR ∈ degsR := by
          rw [hEqDR]; exact List.mem_append_right _ List.mem_cons_self
        have hNdRest : ∀ dR' ∈ rest, dR'.h ≠ dR.h := by
          have hNd := hNodupR
          rw [hEqDR, List.map_append, List.nodup_append] at hNd
          obtain ⟨_, hNdSuf, _⟩ := hNd
          rw [List.map_cons, List.nodup_cons] at hNdSuf
          intro dR' hdR' heq
          exact hNdSuf.1 (heq ▸ List.mem_map_of_mem hdR')
        have hPrefApp : degsR = (prefDR ++ [dR]) ++ rest := by
          rw [List.append_assoc, List.singleton_append]; exact hEqDR
        unfold khPairBasisRLoop at hStep
        dsimp only at hStep
        have hSub : Int.sub hMid 1 = hLo := rfl
        have hAdd : Int.add hMid 1 = hHi := rfl
        have hSumEq : Int.add dL.h dR.h = dL.h + dR.h := rfl

        cases hWin : khIntLe (Int.sub hMid 1) (Int.add dL.h dR.h) && khIntLe (Int.add dL.h dR.h) (Int.add hMid 1) with
        | false =>
            rw [hWin] at hStep
            have hWin' : (khIntLe hLo (dL.h + dR.h) && khIntLe (dL.h + dR.h) hHi) = false := by
              rw [← hSub, ← hAdd, ← hSumEq]; exact hWin
            have hNotWinProp : ¬ (hLo ≤ dL.h + dR.h ∧ dL.h + dR.h ≤ hHi) := by
              rintro ⟨h1, h2⟩
              have ht : (khIntLe hLo (dL.h + dR.h) && khIntLe (dL.h + dR.h) hHi) = true := by
                rw [Bool.and_eq_true, hTF_intLe, hTF_intLe]; exact ⟨h1, h2⟩
              rw [ht] at hWin'; cases hWin'
            have hNegWin : (!khIntLe hLo (dL.h + dR.h) || !khIntLe (dL.h + dR.h) hHi) = true := by
              revert hWin'
              cases khIntLe hLo (dL.h + dR.h) <;> cases khIntLe (dL.h + dR.h) hHi <;> decide
            have hFoldSkip : (prefDR ++ [dR]).foldl (refDRBody dL) refSt = prefDR.foldl (refDRBody dL) refSt := by
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
              dsimp only [refDRBody]
              rw [if_pos hNegWin]
            rw [← hFoldSkip] at hInv
            have hIH := ih (prefDR ++ [dR]) VisAB VisQ dL mwL c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a
              refSt out hPrefApp hdL hmwL
              (fun x hx => hFreshAB x (List.mem_cons_of_mem _ hx))
              (fun x hx => hFreshQ x (List.mem_cons_of_mem _ hx))
              hInv hStep
            rcases out with ⟨c0e, c1e, c2e, q1e, q2e, pBWe, qV1e, g2q1e, qV2e, g2q2e⟩
            dsimp only at hIH ⊢
            refine h_basisInv_weaken
              (fun p => VisAB p ∨ ∃ dR0 ∈ rest, hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧ p = (dL.h, dR0.h))
              (fun p => VisAB p ∨ ∃ dR0 ∈ dR :: rest, hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧ p = (dL.h, dR0.h))
              (fun q => VisQ q ∨ ∃ dR0 ∈ rest, ∃ iL0 iR0,
                hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧
                iL0 < dL.objs.length ∧ iR0 < dR0.objs.length ∧ q = (dL.h, iL0, dR0.h, iR0))
              (fun q => VisQ q ∨ ∃ dR0 ∈ dR :: rest, ∃ iL0 iR0,
                hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧
                iL0 < dL.objs.length ∧ iR0 < dR0.objs.length ∧ q = (dL.h, iL0, dR0.h, iR0))
              c0e c1e c2e q1e q2e pBWe qV1e g2q1e qV2e g2q2e (degsR.foldl (refDRBody dL) refSt)
              hIH ?_ ?_ ?_ ?_
            · intro p hp
              rcases hp with hOld | ⟨dR0, hdR0, h1, h2, rfl⟩
              · exact Or.inl hOld
              · exact Or.inr ⟨dR0, List.mem_cons_of_mem _ hdR0, h1, h2, rfl⟩
            · intro q hq
              rcases hq with hOld | ⟨dR0, hdR0, iL0, iR0, h1, h2, h3, h4, rfl⟩
              · exact Or.inl hOld
              · exact Or.inr ⟨dR0, List.mem_cons_of_mem _ hdR0, iL0, iR0, h1, h2, h3, h4, rfl⟩
            · intro a0 b0 hp
              rcases hp with hOld | ⟨dR0, hdR0, h1, h2, hEq⟩
              · exact hIH.1 a0 b0 (Or.inl hOld)
              · rcases List.mem_cons.mp hdR0 with rfl | hdRest
                · exact absurd ⟨h1, h2⟩ hNotWinProp
                · exact hIH.1 a0 b0 (Or.inr ⟨dR0, hdRest, h1, h2, hEq⟩)
            · intro a0 iL0 b0 iR0 hq
              rcases hq with hOld | ⟨dR0, hdR0, iL1, iR1, h1, h2, h3, h4, hEq⟩
              · exact hIH.2.1 a0 iL0 b0 iR0 (Or.inl hOld)
              · rcases List.mem_cons.mp hdR0 with rfl | hdRest
                · exact absurd ⟨h1, h2⟩ hNotWinProp
                · exact hIH.2.1 a0 iL0 b0 iR0 (Or.inr ⟨dR0, hdRest, iL1, iR1, h1, h2, h3, h4, hEq⟩)
        | true =>
            rw [hWin] at hStep; dsimp only at hStep
            have hWin' : (khIntLe hLo (dL.h + dR.h) && khIntLe (dL.h + dR.h) hHi) = true := by
              rw [← hSub, ← hAdd, ← hSumEq]; exact hWin
            obtain ⟨hLe1, hLe2⟩ := Bool.and_eq_true _ _ |>.mp hWin'
            have hSumGe : hLo ≤ dL.h + dR.h := (hTF_intLe _ _).mp hLe1
            have hSumLe : dL.h + dR.h ≤ hHi := (hTF_intLe _ _).mp hLe2
            have hNegWin : (!khIntLe hLo (dL.h + dR.h) || !khIntLe (dL.h + dR.h) hHi) = false := by
              rw [hLe1, hLe2]; decide

            cases hBle : Nat.ble (khEncodeInt dL.h) 1023 && Nat.ble (khEncodeInt dR.h) 1023 with
            | false => rw [hBle] at hStep; cases hStep
            | true =>
                rw [hBle] at hStep; dsimp only at hStep
                obtain ⟨hBle1, hBle2⟩ := Bool.and_eq_true _ _ |>.mp hBle
                have haEnc : khEncodeInt dL.h ≤ 1023 := Nat.ble_eq.mp hBle1
                have hbEnc : khEncodeInt dR.h ≤ 1023 := Nat.ble_eq.mp hBle2
                let abKey := Nat.lor (Nat.shiftLeft (khEncodeInt dL.h) 10) (khEncodeInt dR.h)

                
                have hNoneAB : khTrieGet pBWa abKey = none := by
                  cases hg : khTrieGet pBWa abKey with
                  | none => rfl
                  | some t2 =>
                      obtain ⟨a0, b0, hVAB0, hkEq⟩ := hInv.2.2.2.2.2.1 abKey t2 hg
                      have hb0Enc : khEncodeInt b0 ≤ 1023 := (hInv.1 a0 b0 hVAB0).2.2.2.2.2
                      obtain ⟨heA, heB⟩ :=
                        (hKey10 (khEncodeInt dL.h) (khEncodeInt dR.h) (khEncodeInt a0) (khEncodeInt b0)
                          (by omega) (by omega)).mp hkEq
                      have ha0 : a0 = dL.h := hTF_encInj heA.symm
                      have hb0 : b0 = dR.h := hTF_encInj heB.symm
                      subst ha0; subst hb0
                      exact absurd hVAB0 (hFreshAB dR List.mem_cons_self)

                have habTrInit : (khTrieGetFast pBWa abKey).getD .empty = .empty := by
                  rw [hGetFast, hNoneAB]; rfl
                rw [habTrInit] at hStep
                have hmwRFast : ((khTrieGetFast midRMap (khEncodeInt dR.h)).getD (0, 0)).2 =
                    ((khTrieGet midRMap (khEncodeInt dR.h)).getD (0, 0)).2 := by
                  rw [hGetFast]

                let VisAB1 : ℤ × ℤ → Prop := fun p => VisAB p ∨ p = (dL.h, dR.h)
                have hInvExt : BasisInv VisAB1 VisQ c0a c1a c2a q1a q2a
                    (flushBW pBWa abKey .empty) qV1a g2q1a qV2a g2q2a
                    (prefDR.foldl (refDRBody dL) refSt) := by
                  have hFlEmp : flushBW pBWa abKey .empty = pBWa := rfl
                  rw [hFlEmp]
                  refine h_basisInv_weaken VisAB VisAB1 VisQ VisQ c0a c1a c2a q1a q2a pBWa
                    qV1a g2q1a qV2a g2q2a _ hInv (fun _ h => Or.inl h) (fun _ h => h) ?_ hInv.2.1
                  intro a0 b0 hp
                  rcases hp with hOld | hEq
                  · exact hInv.1 a0 b0 hOld
                  · injection hEq with ha0 hb0; subst ha0; subst hb0
                    exact ⟨⟨dL, hdL, rfl⟩, ⟨dR, hdRMem, rfl⟩, hSumGe, hSumLe, haEnc, hbEnc⟩

                rcases hIL : khPairILLoop qTarget dL.h dR.h _ mwL
                    ((khTrieGetFast midRMap (khEncodeInt dR.h)).getD (0, 0)).2
                    cycVec dR.objs 0 dL.objs c0a c1a c2a q1a q2a .empty qV1a g2q1a qV2a g2q2a with
                  _ | ⟨c0m, c1m, c2m, q1m, q2m, abTrOut, qV1m, g2q1m, qV2m, g2q2m⟩
                · rw [hIL] at hStep; cases hStep
                · rw [hIL] at hStep; dsimp only at hStep
                  have hSimIL := h_iLLoop_sim dL.objs [] VisAB1 VisQ dL dR mwL
                    ((khTrieGetFast midRMap (khEncodeInt dR.h)).getD (0, 0)).2
                    pBWa .empty c0a c1a c2a q1a q2a qV1a g2q1a qV2a g2q2a
                    (prefDR.foldl (refDRBody dL) refSt)
                    (c0m, c1m, c2m, q1m, q2m, abTrOut, qV1m, g2q1m, qV2m, g2q2m)
                    rfl hdL hdRMem hSumGe hSumLe haEnc hbEnc hmwL hmwRFast (Or.inr rfl)
                    (fun iL0 iR0 _ => hFreshQ dR List.mem_cons_self iL0 iR0)
                    hNoneAB hInvExt hIL
                  dsimp only at hSimIL

                  have hpBW_step : ∃ pBW', pBW' = flushBW pBWa abKey abTrOut ∧
                      khPairBasisRLoop qTarget hMid midRMap cycVec dL mwL rest
                        c0m c1m c2m q1m q2m pBW' qV1m g2q1m qV2m g2q2m = some out := by
                    cases hNil : khTrieIsNil abTrOut with
                    | true =>
                        rw [hNil] at hStep; dsimp only at hStep
                        refine ⟨pBWa, ?_, hStep⟩
                        dsimp [flushBW]; rw [hNil]; rfl
                    | false =>
                        rw [hNil] at hStep; dsimp only at hStep
                        rcases hpBW : khStrictSetForceOpt khReifyTrie pBWa abKey (some abTrOut) with _ | pBW'
                        · dsimp only [abKey] at hpBW; rw [hpBW] at hStep; cases hStep
                        · have hpBW0 := hpBW
                          dsimp only [abKey] at hpBW0
                          rw [hpBW0] at hStep; dsimp only at hStep
                          refine ⟨pBW', ?_, hStep⟩
                          dsimp [flushBW]; rw [hNil]
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          exact hStrictSetForceOpt _ pBWa pBW' abKey _ (@hR_trie _) hpBW
                  rcases hpBW_step with ⟨pBW', rfl, hStep⟩
                  have hFoldAct : (prefDR ++ [dR]).foldl (refDRBody dL) refSt =
                      (List.range dL.objs.length).foldl (fun stIL iL =>
                        (List.range dR.objs.length).foldl (fun st iR => refIRBody dL dR st iL iR) stIL)
                        (prefDR.foldl (refDRBody dL) refSt) := by
                    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                    dsimp only [refDRBody]
                    rw [if_neg (by simp [hNegWin])]
                  rw [← hFoldAct] at hSimIL

                  let VisQ1 : ℤ × ℕ × ℤ × ℕ → Prop :=
                    fun q => VisQ q ∨
                      ∃ iL0 iR0, ([] : List (KhMatching × ℤ)).length ≤ iL0 ∧ iL0 < dL.objs.length ∧ iR0 < dR.objs.length ∧
                        q = (dL.h, iL0, dR.h, iR0)
                  have hFreshABRest : ∀ dR0 ∈ rest, ¬ VisAB1 (dL.h, dR0.h) := by
                    intro dR0 hdR0 hp
                    rcases hp with hOld | hEq
                    · exact hFreshAB dR0 (List.mem_cons_of_mem _ hdR0) hOld
                    · injection hEq with _ hbEq
                      exact hNdRest dR0 hdR0 hbEq
                  have hFreshQRest : ∀ dR0 ∈ rest, ∀ iL0 iR0,
                      ¬ VisQ1 (dL.h, iL0, dR0.h, iR0) := by
                    intro dR0 hdR0 iL0 iR0 hq
                    rcases hq with hOld | ⟨iL1, iR1, _, _, _, hEq⟩
                    · exact hFreshQ dR0 (List.mem_cons_of_mem _ hdR0) iL0 iR0 hOld
                    · injection hEq with _ h1; injection h1 with _ h2; injection h2 with hbEq _
                      exact hNdRest dR0 hdR0 hbEq

                  have hIH := ih (prefDR ++ [dR]) VisAB1 VisQ1 dL mwL
                    c0m c1m c2m q1m q2m (flushBW pBWa abKey abTrOut) qV1m g2q1m qV2m g2q2m
                    refSt out hPrefApp hdL hmwL hFreshABRest hFreshQRest hSimIL hStep
                  rcases out with ⟨c0e, c1e, c2e, q1e, q2e, pBWe, qV1e, g2q1e, qV2e, g2q2e⟩
                  dsimp only at hIH ⊢
                  refine h_basisInv_weaken
                    (fun p => VisAB1 p ∨ ∃ dR0 ∈ rest, hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧ p = (dL.h, dR0.h))
                    (fun p => VisAB p ∨ ∃ dR0 ∈ dR :: rest, hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧ p = (dL.h, dR0.h))
                    (fun q => VisQ1 q ∨ ∃ dR0 ∈ rest, ∃ iL0 iR0,
                      hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧
                      iL0 < dL.objs.length ∧ iR0 < dR0.objs.length ∧ q = (dL.h, iL0, dR0.h, iR0))
                    (fun q => VisQ q ∨ ∃ dR0 ∈ dR :: rest, ∃ iL0 iR0,
                      hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧
                      iL0 < dL.objs.length ∧ iR0 < dR0.objs.length ∧ q = (dL.h, iL0, dR0.h, iR0))
                    c0e c1e c2e q1e q2e pBWe qV1e g2q1e qV2e g2q2e (degsR.foldl (refDRBody dL) refSt)
                    hIH ?_ ?_ ?_ ?_
                  · intro p hp
                    rcases hp with (hOld | rfl) | ⟨dR0, hdR0, h1, h2, rfl⟩
                    · exact Or.inl hOld
                    · exact Or.inr ⟨dR, List.mem_cons_self, hSumGe, hSumLe, rfl⟩
                    · exact Or.inr ⟨dR0, List.mem_cons_of_mem _ hdR0, h1, h2, rfl⟩
                  · intro q hq
                    rcases hq with (hOld | ⟨iL1, iR1, _, hltL, hltR, rfl⟩) | ⟨dR0, hdR0, iL0, iR0, h1, h2, h3, h4, rfl⟩
                    · exact Or.inl hOld
                    · exact Or.inr ⟨dR, List.mem_cons_self, iL1, iR1, hSumGe, hSumLe, hltL, hltR, rfl⟩
                    · exact Or.inr ⟨dR0, List.mem_cons_of_mem _ hdR0, iL0, iR0, h1, h2, h3, h4, rfl⟩
                  · intro a0 b0 hp
                    rcases hp with hOld | ⟨dR0, hdR0, h1, h2, hEq⟩
                    · exact hIH.1 a0 b0 (Or.inl (Or.inl hOld))
                    · rcases List.mem_cons.mp hdR0 with rfl | hdRest
                      · exact hIH.1 a0 b0 (Or.inl (Or.inr hEq))
                      · exact hIH.1 a0 b0 (Or.inr ⟨dR0, hdRest, h1, h2, hEq⟩)
                  · intro a0 iL0 b0 iR0 hq
                    rcases hq with hOld | ⟨dR0, hdR0, iL1, iR1, h1, h2, h3, h4, hEq⟩
                    · exact hIH.2.1 a0 iL0 b0 iR0 (Or.inl (Or.inl hOld))
                    · rcases List.mem_cons.mp hdR0 with rfl | hdRest
                      · exact hIH.2.1 a0 iL0 b0 iR0 (Or.inl (Or.inr ⟨iL1, iR1, Nat.zero_le _, h3, h4, hEq⟩))
                      · exact hIH.2.1 a0 iL0 b0 iR0 (Or.inr ⟨dR0, hdRest, iL1, iR1, h1, h2, h3, h4, hEq⟩)

  let refDLBody
      (stL : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ))
      (dL : KhTangleDeg) :
      (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ) :=
    degsR.foldl (refDRBody dL) stL

  have h_basisLLoop_sim : ∀ (dLs : List KhTangleDeg) (prefDL : List KhTangleDeg)
      (VisAB : ℤ × ℤ → Prop) (VisQ : ℤ × ℕ × ℤ × ℕ → Prop)
      (c0 c1 c2 q1 q2 : ℕ) (pBW : KhNatTrie (KhNatTrie ℕ))
      (qV1 : KhVec65536 KhTargetQuadInfo) (g2q1 : KhVec65536 ℕ)
      (qV2 : KhVec65536 KhTargetQuadInfo) (g2q2 : KhVec65536 ℕ)
      (refSt : (ℕ × ℕ × ℕ) × KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) × List (ℤ × ℕ × ℤ × ℕ))
      (out : ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie (KhNatTrie ℕ) ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
             KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ),
      degsL = prefDL ++ dLs →
      (∀ dL0 ∈ dLs, ∀ b0, ¬ VisAB (dL0.h, b0)) →
      (∀ dL0 ∈ dLs, ∀ iL0 b0 iR0, ¬ VisQ (dL0.h, iL0, b0, iR0)) →
      BasisInv VisAB VisQ c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2
        (prefDL.foldl refDLBody refSt) →
      khPairBasisLLoop qTarget hMid midLMap midRMap cycVec degsR dLs
        c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2 = some out →
      ∃ VisAB_end VisQ_end,
        let (c0e, c1e, c2e, q1e, q2e, pBWe, qV1e, g2q1e, qV2e, g2q2e) := out
        BasisInv VisAB_end VisQ_end c0e c1e c2e q1e q2e pBWe qV1e g2q1e qV2e g2q2e
          (degsL.foldl refDLBody refSt) := by
    intro dLs
    induction dLs with
    | nil =>
        intro prefDL VisAB VisQ c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2 refSt out hEqDL _ _ hInv hStep
        rw [List.append_nil] at hEqDL
        unfold khPairBasisLLoop at hStep
        rw [← Option.some.inj hStep, hEqDL]
        exact ⟨VisAB, VisQ, hInv⟩
    | cons dL rest ih =>
        intro prefDL VisAB VisQ c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2 refSt out
          hEqDL hFreshAB hFreshQ hInv hStep
        have hdLMem : dL ∈ degsL := by
          rw [hEqDL]; exact List.mem_append_right _ List.mem_cons_self
        have hNdRest : ∀ dL' ∈ rest, dL'.h ≠ dL.h := by
          have hNd := hNodupL
          rw [hEqDL, List.map_append, List.nodup_append] at hNd
          obtain ⟨_, hNdSuf, _⟩ := hNd
          rw [List.map_cons, List.nodup_cons] at hNdSuf
          intro dL' hdL' heq
          exact hNdSuf.1 (heq ▸ List.mem_map_of_mem hdL')
        have hPrefApp : degsL = (prefDL ++ [dL]) ++ rest := by
          rw [List.append_assoc, List.singleton_append]; exact hEqDL
        unfold khPairBasisLLoop at hStep
        dsimp only at hStep
        have hmwLFast : ((khTrieGetFast midLMap (khEncodeInt dL.h)).getD (0, 0)).2 =
            ((khTrieGet midLMap (khEncodeInt dL.h)).getD (0, 0)).2 := by
          rw [hGetFast]
        rcases hRL : khPairBasisRLoop qTarget hMid midRMap cycVec dL
            ((khTrieGetFast midLMap (khEncodeInt dL.h)).getD (0, 0)).2
            degsR c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2 with
          _ | ⟨c0', c1', c2', q1', q2', pBW', qV1', g2q1', qV2', g2q2'⟩
        · rw [hRL] at hStep; cases hStep
        · rw [hRL] at hStep
          have hSimRL := h_basisRLoop_sim degsR [] VisAB VisQ dL
            ((khTrieGetFast midLMap (khEncodeInt dL.h)).getD (0, 0)).2
            c0 c1 c2 q1 q2 pBW qV1 g2q1 qV2 g2q2
            (prefDL.foldl refDLBody refSt)
            (c0', c1', c2', q1', q2', pBW', qV1', g2q1', qV2', g2q2')
            rfl hdLMem hmwLFast
            (fun dR0 _ => hFreshAB dL List.mem_cons_self dR0.h)
            (fun dR0 _ iL0 iR0 => hFreshQ dL List.mem_cons_self iL0 dR0.h iR0)
            hInv hRL
          dsimp only at hSimRL
          have hFoldDL : (prefDL ++ [dL]).foldl refDLBody refSt =
              degsR.foldl (refDRBody dL) (prefDL.foldl refDLBody refSt) := by
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [← hFoldDL] at hSimRL
          let VisAB_next : ℤ × ℤ → Prop :=
            fun p => VisAB p ∨ ∃ dR0 ∈ degsR, hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧ p = (dL.h, dR0.h)
          let VisQ_next : ℤ × ℕ × ℤ × ℕ → Prop :=
            fun q => VisQ q ∨ ∃ dR0 ∈ degsR, ∃ iL0 iR0,
              hLo ≤ dL.h + dR0.h ∧ dL.h + dR0.h ≤ hHi ∧
              iL0 < dL.objs.length ∧ iR0 < dR0.objs.length ∧ q = (dL.h, iL0, dR0.h, iR0)
          have hFreshABRest : ∀ dL0 ∈ rest, ∀ b0, ¬ VisAB_next (dL0.h, b0) := by
            intro dL0 hdL0 b0 hp
            rcases hp with hOld | ⟨dR0, _, _, _, hEq⟩
            · exact hFreshAB dL0 (List.mem_cons_of_mem _ hdL0) b0 hOld
            · injection hEq with haEq _
              exact hNdRest dL0 hdL0 haEq
          have hFreshQRest : ∀ dL0 ∈ rest, ∀ iL0 b0 iR0, ¬ VisQ_next (dL0.h, iL0, b0, iR0) := by
            intro dL0 hdL0 iL0 b0 iR0 hq
            rcases hq with hOld | ⟨dR0, _, iL1, iR1, _, _, _, _, hEq⟩
            · exact hFreshQ dL0 (List.mem_cons_of_mem _ hdL0) iL0 b0 iR0 hOld
            · injection hEq with haEq _
              exact hNdRest dL0 hdL0 haEq
          exact ih (prefDL ++ [dL]) VisAB_next VisQ_next c0' c1' c2' q1' q2' pBW' qV1' g2q1' qV2' g2q2'
            refSt out hPrefApp hFreshABRest hFreshQRest hSimRL hStep

  
  let initBasis :
      (ℕ × ℕ × ℕ) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
      List (ℤ × ℕ × ℤ × ℕ) := ((0, 0, 0), .empty, [])

  have hBasisInit : BasisInv (fun _ => False) (fun _ => False)
      0 0 0 0 0 .empty
      (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0)
      (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0) initBasis := by
    refine ⟨fun _ _ h => False.elim h, fun _ _ _ _ h => False.elim h,
      ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega,
       ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩,
      (fun _ _ _ _ _ _ h => by cases h),
      ⟨List.nodup_nil, fun _ _ _ _ => ⟨(fun h => by cases h), (fun ⟨_, _, hg, _⟩ => by cases hg)⟩⟩,
      (fun _ _ h => by cases h),
      fun a b iL iR _ _ _ _ _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => absurd rfl h⟩,
      ⟨(fun _ hr => by omega), (fun _ hq => by omega), (fun _ _ _ _ _ _ _ hg _ => by cases hg)⟩,
      ⟨(fun _ hr => by omega), (fun _ hq => by omega), (fun _ _ _ _ _ _ _ hg _ => by cases hg)⟩⟩

  obtain ⟨VisAB_end, VisQ_end, hFinal⟩ :=
    h_basisLLoop_sim degsL [] (fun _ => False) (fun _ => False)
      0 0 0 0 0 .empty
      (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0)
      (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0)
      initBasis (n0, n1, n2, nQ1, nQ2, pairBW, quadVec1, gidToQ1, quadVec2, gidToQ2)
      rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) hBasisInit hBasis
  dsimp only at hFinal

  
  have hP_n0 : P.n0 = (degsL.foldl refDLBody initBasis).1.1 := rfl
  have hP_n1 : P.n1 = (degsL.foldl refDLBody initBasis).1.2.1 := rfl
  have hP_n2 : P.n2 = (degsL.foldl refDLBody initBasis).1.2.2 := rfl
  have hP_pTr : P.pairTrie = (degsL.foldl refDLBody initBasis).2.1 := rfl
  have hActEq : P.activePairs = (degsL.foldl refDLBody initBasis).2.2.reverse := rfl

  rcases hFoldRes : degsL.foldl refDLBody initBasis with ⟨⟨r0, r1, r2⟩, pTr, actRev⟩
  rw [hFoldRes] at hFinal hP_n0 hP_n1 hP_n2 hP_pTr hActEq
  dsimp only at hP_n0 hP_n1 hP_n2 hP_pTr hActEq
  have hr0 : r0 = P.n0 := hP_n0.symm
  have hr1 : r1 = P.n1 := hP_n1.symm
  have hr2 : r2 = P.n2 := hP_n2.symm
  have hpTr : pTr = P.pairTrie := hP_pTr.symm
  subst hr0; subst hr1; subst hr2; subst hpTr

  rcases hFinal with ⟨_, hDomQ_end,
    ⟨hn0Eq, hn1Eq, hn2Eq, _, hn1Le, hn2Le, hnQ1Le, hnQ2Le, hQ1Iff, hQ2Iff⟩,
    hProv_end, ⟨hActNd_end, hActIff_end⟩, _, hLaneBW_end, hSlot1_end, hSlot2_end⟩

  
  unfold KhLazyPrecompSpec
  refine ⟨hn0Eq, hn1Eq, hn2Eq,
    hn1Le, hn2Le, hnQ1Le, hnQ2Le,
    hQ1Iff, hQ2Iff,
    hFront, hNodupL, hNodupR,
    hNMsLe, hMVec_eq_mTrie,
    hMidL_conj, hMidR_conj,
    hOutL_conj, hOutR_conj,
    hEncConj, ?_, ?_, ?_, hLaneBW_end, hSlot1_end, hSlot2_end⟩
  · rw [hActEq, List.nodup_reverse]; exact hActNd_end
  · intro a iL b iR
    rw [hActEq, List.mem_reverse]
    exact hActIff_end a iL b iR
  · intro a iL b iR degSlot bMap hGet
    obtain ⟨a0, b0, ha0, hb0, hVQ, hds⟩ := hProv_end _ _ _ _ degSlot bMap hGet
    have haEq : a0 = a := hTF_encInj ha0
    have hbEq : b0 = b := hTF_encInj hb0
    subst haEq; subst hbEq
    obtain ⟨hdL_ex, hdR_ex, hge, hle, _, _⟩ := hDomQ_end a0 iL b0 iR hVQ
    exact ⟨hdL_ex, hdR_ex, hge, hle, hds⟩

