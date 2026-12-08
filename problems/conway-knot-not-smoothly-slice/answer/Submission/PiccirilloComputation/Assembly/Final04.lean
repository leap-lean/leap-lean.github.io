import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Assembly.Final02
import Submission.PiccirilloComputation.Assembly.Final03
import Submission.PiccirilloComputation.Part23
import Submission.PiccirilloComputation.Part24

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem kh_elim_v3_step_spec : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec →
    KhElimTrieAndSetupSpec → KhElimPickAndColSpec → KhElimQ4SchurSpec →
    ∀ (oH oH1 : List (KhMatching × ℤ)) (nMs : ℕ) (sTrieOrder : List ℕ)
      (mVec : KhVec256 KhMatching) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
      (fuel : ℕ) (candS : List ℕ)
      (pivCnt aliveSMask aliveTMask rowNeMask hasPivMask : ℕ)
      (rowDeg colDeg : KhVec4096 ℕ) (pivRow : KhVec4096 (KhNatTrie ℤ))
      (outPk : KhVec4096 (KhNatTrie ℕ)) (colMask : KhVec4096 ℕ)
      (tCache : KhFastTopoCache) (vCache : KhFastValCache)
      (aliveS aliveT : KhNatTrie Bool) (outF inT : KhNatTrie (KhNatTrie KhCobLinComb))
      (compCache : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
      (res : ℕ × ℕ × ℕ × KhVec4096 (KhNatTrie ℕ)),
      KhElimHeaderInv oH oH1 nMs sTrieOrder mVec idHVec idH1Vec →
      KhElimCoupled oH.length oH1.length idHVec idH1Vec aliveSMask aliveTMask rowNeMask hasPivMask
        rowDeg colDeg pivRow outPk colMask aliveS aliveT outF inT →
      KhElimCachesValid nMs mVec tCache vCache compCache →
      khElimLoopFastV3 oH.length sTrieOrder mVec idHVec idH1Vec (fuel + 1) candS
        pivCnt aliveSMask aliveTMask rowNeMask hasPivMask
        rowDeg colDeg pivRow outPk colMask tCache vCache = some res →
      let (ms, idL1, idL2) := khInternMatchings oH oH1
      let mTable := (List.range ms.length).foldl (fun tr i => khTrieSet tr i (ms[i]?)) .empty
      let idH := (List.range oH.length).foldl (fun tr s => khTrieSet tr s (idL1[s]?)) .empty
      let idH1 := (List.range oH1.length).foldl (fun tr t => khTrieSet tr t (idL2[t]?)) .empty
      (res = (pivCnt, aliveSMask, aliveTMask, outPk) ∧
        khElimLoopFast5 mTable idH idH1 (fuel + 1) candS aliveS aliveT outF inT compCache =
          (aliveS, aliveT, outF)) ∨
      (∃ (candS' : List ℕ) (pivCnt' aliveS1 aliveT1 rowNe3 hasPiv3 : ℕ)
         (rowDeg3 colDeg3 : KhVec4096 ℕ) (pivRow3 : KhVec4096 (KhNatTrie ℤ))
         (outPk3 : KhVec4096 (KhNatTrie ℕ)) (colMask3 : KhVec4096 ℕ)
         (tCache' : KhFastTopoCache) (vCache' : KhFastValCache)
         (aliveS' aliveT' : KhNatTrie Bool) (outF3 inT3 : KhNatTrie (KhNatTrie KhCobLinComb))
         (compCache' : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))),
        khElimLoopFastV3 oH.length sTrieOrder mVec idHVec idH1Vec fuel candS'
          pivCnt' aliveS1 aliveT1 rowNe3 hasPiv3
          rowDeg3 colDeg3 pivRow3 outPk3 colMask3 tCache' vCache' = some res ∧
        khElimLoopFast5 mTable idH idH1 (fuel + 1) candS aliveS aliveT outF inT compCache =
          khElimLoopFast5 mTable idH idH1 fuel candS' aliveS' aliveT' outF3 inT3 compCache' ∧
        KhElimCoupled oH.length oH1.length idHVec idH1Vec aliveS1 aliveT1 rowNe3 hasPiv3
          rowDeg3 colDeg3 pivRow3 outPk3 colMask3 aliveS' aliveT' outF3 inT3 ∧
        KhElimCachesValid nMs mVec tCache' vCache' compCache') :=
by
  have hBridgeTU : ∀ (idH1V : KhVec4096 (ℕ × ℤ)) (s : ℕ) (idS : ℕ × ℤ) (signedDeltaPk : ℕ) (ts : List ℕ)
      (rTr : KhNatTrie ℕ) (pTr : KhNatTrie ℤ) (rD : ℕ) (cmB cdB : KhVec4096 ℕ),
      khElimLoopFastV3.deltaStep.gOpStep.tUpdate idH1V s idS signedDeltaPk ts rTr pTr rD cmB cdB =
        khV3TUpdate idH1V s idS signedDeltaPk ts rTr pTr rD cmB cdB :=
    fun _ _ _ _ _ _ _ _ _ _ => rfl
  intro hTF hData hPrim hTrie hPick hSchur oH oH1 nMs sTrieOrder mVec idHVec idH1Vec fuel candS
    pivCnt aliveSMask aliveTMask rowNeMask hasPivMask
    rowDeg colDeg pivRow outPk colMask tCache vCache
    aliveS aliveT outF inT compCache res
    hHdr hCoup hCaches hV3
  have hPickSpec := hPick.2 oH oH1 nMs sTrieOrder mVec idHVec idH1Vec fuel candS
    aliveSMask aliveTMask rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask
    aliveS aliveT outF inT compCache hHdr hCoup
  unfold khElimLoopFastV3 at hV3
  dsimp only at hV3
  split at hV3
  · rename_i rem_v3 hPickRes
    let mTable :=
      (List.range (khInternMatchings oH oH1).1.length).foldl
        (fun tr i => khTrieSet tr i ((khInternMatchings oH oH1).1[i]?)) .empty
    let idH :=
      (List.range oH.length).foldl
        (fun tr s => khTrieSet tr s ((khInternMatchings oH oH1).2.1[s]?)) .empty
    let idH1 :=
      (List.range oH1.length).foldl
        (fun tr t => khTrieSet tr t ((khInternMatchings oH oH1).2.2[t]?)) .empty
    have hRefNone :
        khElimLoopFast5 mTable idH idH1 (fuel + 1) candS aliveS aliveT outF inT compCache =
          (if candS.isEmpty then (aliveS, aliveT, outF)
           else khElimLoopFast5 mTable idH idH1 fuel [] aliveS aliveT outF inT compCache) :=
      hPickSpec.2.1 rem_v3 hPickRes
    cases hCandEmp : candS.isEmpty
    · rw [hCandEmp] at hV3 hRefNone
      dsimp only at hV3
      simp only [Bool.false_eq_true, ↓reduceIte] at hRefNone
      exact Or.inr ⟨[], pivCnt, aliveSMask, aliveTMask, rowNeMask, hasPivMask,
        rowDeg, colDeg, pivRow, outPk, colMask, tCache, vCache,
        aliveS, aliveT, outF, inT, compCache, hV3, hRefNone, hCoup, hCaches⟩
    · rw [hCandEmp] at hV3 hRefNone
      dsimp only at hV3
      simp only [↓reduceIte] at hRefNone
      exact Or.inl ⟨(Option.some.inj hV3).symm, hRefNone⟩
  · rename_i cost s0 t0 pf4 nextCands hPickRes
    obtain ⟨hs0, ht0, _, _, hPf4Ne, phi, hPhiRed, hPf4Rat, hRefStep,
            hColCan, hColGet, hRowS0Map, hColT0Map⟩ :=
      hPickSpec.2.2 cost s0 t0 pf4 nextCands hPickRes
    have hMagPf : Nat.beq pf4.natAbs 0 = false := by
      cases hB : Nat.beq pf4.natAbs 0
      · rfl
      · exfalso
        exact hPf4Ne (Int.natAbs_eq_zero.mp (Nat.beq_eq.mp hB))
    rw [hMagPf] at hV3
    dsimp only at hV3
    have ⟨_, _, _, _, hGetSet, _, _, _, _, _, hToList, _⟩ := hTF
    have ⟨_, hRNat, _, _, hRTrie, hForceNat, _, _, _, _, _, hRComb, hRPair, hFoldlOpt,
          _, _, _, _, _, hV4096Set, _⟩ := hData
    have hInjOfId : ∀ {α : Type} {rf : α → Option α}, (∀ x, rf x = some x) →
        ∀ x y : α, rf x = some y → y = x := by
      intro α rf hId x y hxy
      rw [hId x] at hxy
      exact (Option.some.inj hxy).symm
    have hRNat1 : ∀ n : ℕ, khReifyNat n = some n := fun n => (hRNat n).1
    have hPingNat1 : ∀ n : ℕ, khPingBigNat n = some n := fun n => (hRNat n).2
    rw [hRNat1 (Nat.add pivCnt 1),
        hPingNat1 (khBitClear aliveSMask s0),
        hPingNat1 (khBitClear aliveTMask t0),
        hPingNat1 (khBitClear rowNeMask s0),
        hPingNat1 (khBitClear hasPivMask s0),
        (hV4096Set khReifyTrie hRTrie outPk s0 .empty).1,
        (hV4096Set khReifyTrie hRTrie pivRow s0 .empty).1,
        (hV4096Set khReifyNat hRNat1 rowDeg s0 0).1,
        (hV4096Set khPingBigNat hPingNat1 colMask t0 0).1,
        (hV4096Set khReifyNat hRNat1 colDeg t0 0).1] at hV3
    dsimp only at hV3
    have hBridgeCG : ∀ (s0_b : ℕ) (gs : List (ℕ × ℕ)) (cmV cdV : KhVec4096 ℕ),
        khElimLoopFastV3.clearGammas s0_b gs cmV cdV = khV3ClearGammas s0_b gs cmV cdV := by
      intro s0_b gs
      induction gs with
      | nil => intro cmV cdV; rfl
      | cons g gs ih =>
          rcases g with ⟨t, _⟩
          intro cmV cdV
          unfold khElimLoopFastV3.clearGammas khV3ClearGammas
          dsimp only
          cases Nat.beq (Nat.land (Nat.shiftRight (khVec4096Get cmV t) s0_b) 1) 1
          · exact ih cmV cdV
          · dsimp only
            cases khVec4096SetOpt khPingBigNat cmV t
                (Nat.sub (khVec4096Get cmV t) (Nat.shiftLeft 1 s0_b)) with
            | none => rfl
            | some cmV' =>
                cases khVec4096SetOpt khReifyNat cdV t (Nat.sub (khVec4096Get cdV t) 1) with
                | none => rfl
                | some cdV' => exact ih cmV' cdV'
    have hBridgeCD : ∀ (t0_b : ℕ) (ds : List (ℕ × ℕ))
        (oV : KhVec4096 (KhNatTrie ℕ)) (prV : KhVec4096 (KhNatTrie ℤ))
        (rdV : KhVec4096 ℕ) (rneM hpM : ℕ),
        khElimLoopFastV3.clearDeltas t0_b ds oV prV rdV rneM hpM =
          khV3ClearDeltas t0_b ds oV prV rdV rneM hpM := by
      intro t0_b ds
      induction ds with
      | nil => intro oV prV rdV rneM hpM; rfl
      | cons d ds ih =>
          rcases d with ⟨s, _⟩
          intro oV prV rdV rneM hpM
          unfold khElimLoopFastV3.clearDeltas khV3ClearDeltas
          dsimp only
          cases (khTrieGetFast (khVec4096Get oV s) t0_b).isSome
          · exact ih oV prV rdV rneM hpM
          · dsimp only
            cases khStrictSetForceOpt khPingBigNat (khVec4096Get oV s) t0_b none with
            | none => rfl
            | some rTr' =>
                cases khStrictSetForceOpt khReifyInt (khVec4096Get prV s) t0_b none with
                | none => rfl
                | some prTr' =>
                    dsimp only
                    cases khVec4096SetOpt khReifyTrie oV s rTr' with
                    | none => rfl
                    | some oV' =>
                        cases khVec4096SetOpt khReifyTrie prV s prTr' with
                        | none => rfl
                        | some prV' =>
                            cases khVec4096SetOpt khReifyNat rdV s (Nat.sub (khVec4096Get rdV s) 1) with
                            | none => rfl
                            | some rdV' =>
                                cases khPingBigNat
                                    (match Nat.beq (Nat.sub (khVec4096Get rdV s) 1) 0 with
                                     | true => khBitClear rneM s
                                     | false => rneM) with
                                | none => rfl
                                | some rneM' =>
                                    cases khPingBigNat
                                        (match khTrieIsNil prTr' with
                                         | true => khBitClear hpM s
                                         | false => hpM) with
                                    | none => rfl
                                    | some hpM' => exact ih oV' prV' rdV' rneM' hpM'
    let colT0Trie := khExtractColMaskTrie oH.length (khVec4096Get colMask t0) outPk t0 .empty
    let rowS0 := khTrieToList (khVec4096Get outPk s0)
    let colT0 := khTrieToList colT0Trie
    let gammas := rowS0.filter (fun p => !Nat.beq p.1 t0)
    let deltas := colT0.filter (fun p => !Nat.beq p.1 s0)
    let aliveS1 := khBitClear aliveSMask s0
    let aliveT1 := khBitClear aliveTMask t0
    let rowNe1 := khBitClear rowNeMask s0
    let hasPiv1 := khBitClear hasPivMask s0
    let outPk1 := khVec4096Set khReifyTrie outPk s0 .empty
    let pivRow1 := khVec4096Set khReifyTrie pivRow s0 .empty
    let rowDeg1 := khVec4096Set khReifyNat rowDeg s0 0
    let colMask0 := khVec4096Set khPingBigNat colMask t0 0
    let colDeg0 := khVec4096Set khReifyNat colDeg t0 0
    rw [hBridgeCG] at hV3
    rcases hCG : khV3ClearGammas s0 gammas colMask0 colDeg0 with _ | ⟨colMask1, colDeg1⟩
    · have hCG' := hCG
      dsimp only [gammas, rowS0, colMask0, colDeg0] at hCG'
      rw [hCG'] at hV3
      cases hV3
    · have hCG' := hCG
      dsimp only [gammas, rowS0, colMask0, colDeg0] at hCG'
      rw [hCG'] at hV3
      dsimp only at hV3
      rw [hBridgeCD] at hV3
      rcases hCD : khV3ClearDeltas t0 deltas outPk1 pivRow1 rowDeg1 rowNe1 hasPiv1 with
        _ | ⟨outPk2, pivRow2, rowDeg2, rowNe2, hasPiv2⟩
      · have hCD' := hCD
        dsimp only [deltas, colT0, colT0Trie, outPk1, pivRow1, rowDeg1, rowNe1, hasPiv1] at hCD'
        rw [hCD'] at hV3
        cases hV3
      · have hCD' := hCD
        dsimp only [deltas, colT0, colT0Trie, outPk1, pivRow1, rowDeg1, rowNe1, hasPiv1] at hCD'
        rw [hCD'] at hV3
        dsimp only at hV3
        have hCoup2 := kh_elim_v3_clear_piv_spec hTF hData hTrie
          oH.length oH1.length idHVec idH1Vec
          aliveSMask aliveTMask rowNeMask hasPivMask
          rowDeg colDeg pivRow outPk colMask
          aliveS aliveT outF inT s0 t0 colT0Trie
          colMask1 colDeg1 outPk2 pivRow2 rowDeg2 rowNe2 hasPiv2
          hCoup hs0 ht0 hColCan hColGet hCG hCD
        dsimp only at hCoup2
        let rowS0_ref := khTrieToList ((khTrieGet outF s0).getD .empty)
        let colT0_ref := khTrieToList ((khTrieGet inT t0).getD .empty)
        let aliveS' := khTrieSet aliveS s0 none
        let aliveT' := khTrieSet aliveT t0 none
        let inT1 := rowS0_ref.foldl (fun acc (t, _) => khTrieSet2 acc t s0 none) inT
        let outF1 := khTrieSet outF s0 none
        let outF2 := colT0_ref.foldl (fun acc (s, _) => khTrieSet2 acc s t0 none) outF1
        let inT2 := khTrieSet inT1 t0 none
        have hFilterMapFst : ∀ (xs : List (ℕ × ℕ)) (k0 : ℕ),
            (xs.filter (fun p => !Nat.beq p.1 k0)).map (fun p => (p.1, khUnpackLcQ4 p.2)) =
              (xs.map (fun p => (p.1, khUnpackLcQ4 p.2))).filter (fun p => !Nat.beq p.1 k0) := by
          intro xs k0
          induction xs with
          | nil => rfl
          | cons x xs ih =>
              dsimp only [List.filter, List.map]
              cases !Nat.beq x.1 k0 <;> simp only [List.map, ih]
        have hGammasRefEq :
            gammas.map (fun p => (p.1, khUnpackLcQ4 p.2)) =
              rowS0_ref.filter (fun p => !Nat.beq p.1 t0) := by
          dsimp only [gammas, rowS0_ref]
          rw [hFilterMapFst, hRowS0Map]
        have hDeltasRefEq :
            deltas.map (fun p => (p.1, khUnpackLcQ4 p.2)) =
              colT0_ref.filter (fun p => !Nat.beq p.1 s0) := by
          dsimp only [deltas, colT0_ref]
          rw [hFilterMapFst, hColT0Map]
        let mTable :=
          (List.range (khInternMatchings oH oH1).1.length).foldl
            (fun tr i => khTrieSet tr i ((khInternMatchings oH oH1).1[i]?)) .empty
        let idH :=
          (List.range oH.length).foldl
            (fun tr s => khTrieSet tr s ((khInternMatchings oH oH1).2.1[s]?)) .empty
        let idH1 :=
          (List.range oH1.length).foldl
            (fun tr t => khTrieSet tr t ((khInternMatchings oH oH1).2.2[t]?)) .empty
        let midPiv_ref := ((khTrieGet idH s0).getD (0, 0)).1
        let mPiv_ref := (khTrieGet mTable midPiv_ref).getD []
        let resFold :=
          khRefDeltaFold mTable idH idH1 midPiv_ref mPiv_ref (khFracNeg (khFracInv phi))
            (gammas.map (fun p => (p.1, khUnpackLcQ4 p.2)))
            (deltas.map (fun p => (p.1, khUnpackLcQ4 p.2)))
            outF2 inT2 compCache nextCands
        have hPivotStepDef :
            khRefPivotStep mTable idH idH1 s0 t0 phi nextCands aliveS aliveT outF inT compCache =
              (let (outF3, inT3, compCache', touchedS) :=
                 khRefDeltaFold mTable idH idH1 midPiv_ref mPiv_ref (khFracNeg (khFracInv phi))
                   (rowS0_ref.filter (fun p => !Nat.beq p.1 t0))
                   (colT0_ref.filter (fun p => !Nat.beq p.1 s0))
                   outF2 inT2 compCache nextCands
               (touchedS, aliveS', aliveT', outF3, inT3, compCache')) := rfl
        have hPivotEqFold :
            khRefPivotStep mTable idH idH1 s0 t0 phi nextCands aliveS aliveT outF inT compCache =
              (resFold.2.2.2, aliveS', aliveT', resFold.1, resFold.2.1, resFold.2.2.1) := by
          rw [hPivotStepDef, ← hGammasRefEq, ← hDeltasRefEq]
        have hAppPivot :
            ∀ p : List ℕ × KhNatTrie Bool × KhNatTrie Bool ×
                KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb) ×
                KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))),
              p = (resFold.2.2.2, aliveS', aliveT', resFold.1, resFold.2.1, resFold.2.2.1) →
              (let (ts, aS, aT, o3, i3, cC) := p
               khElimLoopFast5 mTable idH idH1 fuel ts aS aT o3 i3 cC) =
                khElimLoopFast5 mTable idH idH1 fuel
                  resFold.2.2.2 aliveS' aliveT' resFold.1 resFold.2.1 resFold.2.2.1 := by
          rintro _ rfl
          rfl
        have hRefStepFold :
            khElimLoopFast5 mTable idH idH1 (fuel + 1) candS aliveS aliveT outF inT compCache =
              khElimLoopFast5 mTable idH idH1 fuel
                resFold.2.2.2 aliveS' aliveT' resFold.1 resFold.2.1 resFold.2.2.1 :=
          hRefStep.trans (hAppPivot _ hPivotEqFold)
        cases hEmp : (deltas.isEmpty || gammas.isEmpty)
        · have hEmp' := hEmp
          dsimp only [deltas, colT0, colT0Trie, gammas, rowS0] at hEmp'
          rw [hEmp'] at hV3
          dsimp only at hV3
          have hRfUg :
              ∀ xs : List (ℕ × ℕ × List ℕ),
                khReifyList (khReifyPair khReifyNat (khReifyPair khPingBigNat khForceListNatSpine)) xs =
                  some xs :=
            fun xs => (hRComb _ (hRPair _ _ hRNat1 (hRPair _ _ hPingNat1 hForceNat))).2.2.2 xs
          rw [hFoldlOpt _ (hInjOfId hRfUg)] at hV3
          have hBridgeED : ∀ (rest : List (ℕ × ℕ)) (msM : ℕ) (m01V : KhVec256 ℕ)
              (acc : List (ℕ × ℕ × List (ℕ × ℤ))),
              khElimLoopFastV3.extractDeltas idHVec rest msM m01V acc =
                khV3ExtractDeltas idHVec rest msM m01V acc := by
            intro rest
            induction rest with
            | nil => intro msM m01V acc; rfl
            | cons d rest ih =>
                rcases d with ⟨s, dPk⟩
                intro msM m01V acc
                unfold khElimLoopFastV3.extractDeltas khV3ExtractDeltas
                dsimp only
                cases khPingBigNat (Nat.lor msM (Nat.shiftLeft 1 (khVec4096Get idHVec s).1)) with
                | none => rfl
                | some msM' =>
                    cases khVec256SetOpt khPingBigNat m01V (khVec4096Get idHVec s).1
                        (khFoldlOpt khPingBigNat (fun mAcc lp => Nat.lor mAcc (Nat.shiftLeft 1 lp.1))
                          (khVec256Get m01V (khVec4096Get idHVec s).1) (khExtractLanes dPk)) with
                    | none => rfl
                    | some m01V' => exact ih msM' m01V' _
          have hBridgeGL : ∀ (triK : ℕ) (topoOpt : Option (List KhCompSurfDesc)) (m01 : ℕ)
              (gl : List (ℕ × ℤ)) (accG devG : ℕ) (vCg : KhFastValCache),
              khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop.gLaneLoop triK topoOpt m01 gl accG devG vCg =
                khV3GLaneLoop triK topoOpt m01 gl accG devG vCg := by
            intro triK topoOpt m01 gl
            induction gl with
            | nil => intro accG devG vCg; rfl
            | cons g gl ih =>
                rcases g with ⟨m12, v4_2⟩
                intro accG devG vCg
                unfold khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop.gLaneLoop khV3GLaneLoop
                dsimp only
                have hPostGL : ∀ (w1024 wtSum : ℕ) (vCg' : KhFastValCache),
                    (match Nat.ble (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) 16000 with
                     | false => none
                     | true =>
                         match khPingBigNat
                                 (match khIntNonneg v4_2 with
                                  | true => Nat.add accG (Nat.mul v4_2.natAbs w1024)
                                  | false => Nat.sub accG (Nat.mul v4_2.natAbs w1024)),
                               khReifyNat (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) with
                         | some aGF, some dGF =>
                             khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop.gLaneLoop triK topoOpt m01 gl aGF dGF vCg'
                         | _, _ => none) =
                    (match Nat.ble (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) 16000 with
                     | false => none
                     | true =>
                         match khPingBigNat
                                 (match khIntNonneg v4_2 with
                                  | true => Nat.add accG (Nat.mul v4_2.natAbs w1024)
                                  | false => Nat.sub accG (Nat.mul v4_2.natAbs w1024)),
                               khReifyNat (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) with
                         | some aGF, some dGF =>
                             khV3GLaneLoop triK topoOpt m01 gl aGF dGF vCg'
                         | _, _ => none) := by
                  intro w1024 wtSum vCg'
                  cases Nat.ble (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) 16000
                  · rfl
                  · dsimp only
                    cases khPingBigNat
                        (match khIntNonneg v4_2 with
                         | true => Nat.add accG (Nat.mul v4_2.natAbs w1024)
                         | false => Nat.sub accG (Nat.mul v4_2.natAbs w1024)) with
                    | none => rfl
                    | some aGF =>
                        cases khReifyNat (Nat.add devG (Nat.mul v4_2.natAbs wtSum)) with
                        | none => rfl
                        | some dGF => exact ih aGF dGF vCg'
                cases khTrieGet2Fast vCg triK (Nat.lor (Nat.shiftLeft m01 6) m12) with
                | some wtPair =>
                    rcases wtPair with ⟨w1024, wtSum⟩
                    exact hPostGL w1024 wtSum vCg
                | none =>
                    dsimp only
                    cases khPackComposeItems (khEvalComposeTopo topoOpt m01 m12) 0 0 with
                    | none => rfl
                    | some wtPair =>
                        rcases wtPair with ⟨w1024, wtSum⟩
                        dsimp only
                        cases khStrictSet2ForceOpt (khReifyPair khPingBigNat khReifyNat) vCg
                            triK (Nat.lor (Nat.shiftLeft m01 6) m12) (some (w1024, wtSum)) with
                        | none => rfl
                        | some vCg' => exact hPostGL w1024 wtSum vCg'
          have hBridgeM01 : ∀ (gLanes : List (ℕ × ℤ)) (triK : ℕ)
              (topoOpt : Option (List KhCompSurfDesc))
              (kRem mMask : ℕ) (mAcc : List (ℕ × ℕ × ℕ)) (vCm : KhFastValCache),
              khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop gLanes triK topoOpt kRem mMask mAcc vCm =
                khV3M01Loop triK topoOpt gLanes kRem mMask mAcc vCm := by
            intro gLanes triK topoOpt kRem
            induction kRem with
            | zero => intro mMask mAcc vCm; rfl
            | succ kRem ih =>
                intro mMask mAcc vCm
                unfold khElimLoopFastV3.buildGOpMs.ugLoop.m01Loop khV3M01Loop
                dsimp only
                cases Nat.beq mMask 0
                · dsimp only
                  cases khPingBigNat (Nat.sub mMask (Nat.shiftLeft 1 (khCtzBin 6 mMask 0))) with
                  | none => rfl
                  | some mMask' =>
                      dsimp only
                      rw [hBridgeGL]
                      cases khV3GLaneLoop triK topoOpt (khCtzBin 6 mMask 0) gLanes khZeroLc64 0 vCm with
                      | none => rfl
                      | some glRes =>
                          rcases glRes with ⟨accG, devG, vCm'⟩
                          exact ih mMask' _ vCm'
                · rfl
          have hBridgeUG : ∀ (midPiv_b : ℕ) (mPiv_b : KhMatching)
              (msId : ℕ) (mS : KhMatching) (m01MaskInit : ℕ)
              (ugL : List (ℕ × List (ℕ × ℤ) × List ℕ))
              (gAcc : List (List (ℕ × ℕ × ℕ) × List ℕ))
              (tCu : KhFastTopoCache) (vCu : KhFastValCache),
              khElimLoopFastV3.buildGOpMs.ugLoop mVec midPiv_b mPiv_b msId mS m01MaskInit ugL gAcc tCu vCu =
                khV3UgLoop mVec midPiv_b mPiv_b msId mS m01MaskInit ugL gAcc tCu vCu := by
            intro midPiv_b mPiv_b msId mS m01MaskInit ugL
            induction ugL with
            | nil => intro gAcc tCu vCu; rfl
            | cons u ugRest ih =>
                rcases u with ⟨mtId, gLanes, tList⟩
                intro gAcc tCu vCu
                unfold khElimLoopFastV3.buildGOpMs.ugLoop khV3UgLoop
                dsimp only
                cases khTrieGetFast tCu (Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv_b 8) mtId)) with
                | some topoOpt =>
                    dsimp only
                    rw [hBridgeM01]
                    cases khV3M01Loop (Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv_b 8) mtId))
                        topoOpt gLanes 64 m01MaskInit [] vCu with
                    | none => rfl
                    | some mRes =>
                        rcases mRes with ⟨m01List, vCu1⟩
                        exact ih _ tCu vCu1
                | none =>
                    dsimp only
                    cases khStrictSetForceOpt (khReifyOpt (khReifyHead some)) tCu
                        (Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv_b 8) mtId))
                        (some (khBuildComposeTopo mS mPiv_b (khVec256Get mVec mtId))) with
                    | none => rfl
                    | some tCu1 =>
                        dsimp only
                        rw [hBridgeM01]
                        cases khV3M01Loop (Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv_b 8) mtId))
                            (khBuildComposeTopo mS mPiv_b (khVec256Get mVec mtId)) gLanes 64 m01MaskInit [] vCu with
                        | none => rfl
                        | some mRes =>
                            rcases mRes with ⟨m01List, vCu1⟩
                            exact ih _ tCu1 vCu1
          have hBridgeBG : ∀ (midPiv_b : ℕ) (mPiv_b : KhMatching)
              (ugList_b : List (ℕ × List (ℕ × ℤ) × List ℕ))
              (activeM01 : KhVec256 ℕ) (mRem msMask : ℕ)
              (gOpV : KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)))
              (tC : KhFastTopoCache) (vC : KhFastValCache),
              khElimLoopFastV3.buildGOpMs mVec midPiv_b mPiv_b ugList_b activeM01 mRem msMask gOpV tC vC =
                khV3BuildGOpMs mVec midPiv_b mPiv_b activeM01 ugList_b mRem msMask gOpV tC vC := by
            intro midPiv_b mPiv_b ugList_b activeM01 mRem
            induction mRem with
            | zero => intro msMask gOpV tC vC; rfl
            | succ mRem ih =>
                intro msMask gOpV tC vC
                unfold khElimLoopFastV3.buildGOpMs khV3BuildGOpMs
                dsimp only
                cases Nat.beq msMask 0
                · dsimp only
                  cases khPingBigNat (Nat.sub msMask (Nat.shiftLeft 1 (khCtzBin 8 msMask 0))) with
                  | none => rfl
                  | some msMask' =>
                      dsimp only
                      rw [hBridgeUG]
                      cases khV3UgLoop mVec midPiv_b mPiv_b (khCtzBin 8 msMask 0)
                          (khVec256Get mVec (khCtzBin 8 msMask 0))
                          (khVec256Get activeM01 (khCtzBin 8 msMask 0))
                          ugList_b [] tC vC with
                      | none => rfl
                      | some ugRes =>
                          rcases ugRes with ⟨msGOps, tC', vC'⟩
                          dsimp only
                          cases khVec256SetOpt (khReifyHead some) gOpV (khCtzBin 8 msMask 0) msGOps with
                          | none => rfl
                          | some gOpV' => exact ih msMask' gOpV' tC' vC'
                · rfl
          have hBridgeEA : ∀ (dLanes : List (ℕ × ℤ)) (mList : List (ℕ × ℕ × ℕ)) (a16 cDev : ℕ),
              khElimLoopFastV3.deltaStep.gOpStep.evalAcc16 dLanes mList a16 cDev =
                khV3EvalAcc16 dLanes mList a16 cDev := by
            intro dLanes mList
            induction mList with
            | nil => intro a16 cDev; rfl
            | cons mEntry mRest ih =>
                rcases mEntry with ⟨m01, gw, gDev⟩
                intro a16 cDev
                unfold khElimLoopFastV3.deltaStep.gOpStep.evalAcc16 khV3EvalAcc16
                dsimp only
                cases dLanes.find? (fun p => Nat.beq p.1 m01) with
                | none => exact ih a16 cDev
                | some lv =>
                    rcases lv with ⟨_, v4_1⟩
                    dsimp only
                    cases Nat.ble (Nat.add cDev (Nat.mul v4_1.natAbs gDev)) 30000
                    · rfl
                    · dsimp only
                      cases khPingBigNat
                          (match khIntNonneg v4_1 with
                           | true => Nat.sub (Nat.add a16 (Nat.mul v4_1.natAbs gw)) (Nat.mul v4_1.natAbs khZeroLc64)
                           | false => Nat.sub (Nat.add a16 (Nat.mul v4_1.natAbs khZeroLc64)) (Nat.mul v4_1.natAbs gw)) with
                      | none => rfl
                      | some a16Fin =>
                          cases khReifyNat (Nat.add cDev (Nat.mul v4_1.natAbs gDev)) with
                          | none => rfl
                          | some cDevFin => exact ih a16Fin cDevFin
          have hBridgeGS : ∀ (magPf_b : ℕ) (pfPos_b : Bool) (s : ℕ)
              (dLanes : List (ℕ × ℤ)) (idS : ℕ × ℤ)
              (gOps : List (List (ℕ × ℕ × ℕ) × List ℕ))
              (sRow : KhNatTrie ℕ) (sPiv : KhNatTrie ℤ) (sDeg : ℕ) (cmA cdA : KhVec4096 ℕ),
              khElimLoopFastV3.deltaStep.gOpStep idH1Vec magPf_b pfPos_b s dLanes idS gOps sRow sPiv sDeg cmA cdA =
                khV3GOpStep idH1Vec pfPos_b magPf_b s idS dLanes gOps sRow sPiv sDeg cmA cdA := by
            intro magPf_b pfPos_b s dLanes idS gOps
            induction gOps with
            | nil => intro sRow sPiv sDeg cmA cdA; rfl
            | cons gOp gRest ih =>
                rcases gOp with ⟨m01List, tList⟩
                intro sRow sPiv sDeg cmA cdA
                unfold khElimLoopFastV3.deltaStep.gOpStep khV3GOpStep
                rw [hBridgeEA]
                cases khV3EvalAcc16 dLanes m01List khZeroLc64 0 with
                | none => rfl
                | some accPair =>
                    rcases accPair with ⟨acc16, _⟩
                    dsimp only
                    cases Nat.beq acc16 khZeroLc64
                    · dsimp only
                      cases khDivNegPf4Aux pfPos_b magPf_b 64 (Nat.xor acc16 khZeroLc64) acc16 0 khZeroLc64 with
                      | none => rfl
                      | some signedDeltaPk =>
                          dsimp only
                          cases Nat.beq signedDeltaPk khZeroLc64
                          · dsimp only
                            rw [hBridgeTU]
                            cases khV3TUpdate idH1Vec s idS signedDeltaPk tList sRow sPiv sDeg cmA cdA with
                            | none => rfl
                            | some tuRes =>
                                rcases tuRes with ⟨sRow', sPiv', sDeg', cmA', cdA'⟩
                                exact ih sRow' sPiv' sDeg' cmA' cdA'
                          · exact ih sRow sPiv sDeg cmA cdA
                    · exact ih sRow sPiv sDeg cmA cdA
          have hBridgeDS : ∀ (magPf_b : ℕ) (pfPos_b : Bool)
              (gOpVec : KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)))
              (dExt : List (ℕ × ℕ × List (ℕ × ℤ)))
              (oV : KhVec4096 (KhNatTrie ℕ)) (cmV rdV cdV : KhVec4096 ℕ)
              (prV : KhVec4096 (KhNatTrie ℤ)) (rneM hpM : ℕ) (tS : List ℕ),
              khElimLoopFastV3.deltaStep idHVec idH1Vec magPf_b pfPos_b gOpVec dExt oV cmV rdV cdV prV rneM hpM tS =
                khV3DeltaStep idHVec idH1Vec pfPos_b magPf_b gOpVec dExt oV cmV rdV cdV prV rneM hpM tS := by
            intro magPf_b pfPos_b gOpVec dExt
            induction dExt with
            | nil => intro oV cmV rdV cdV prV rneM hpM tS; rfl
            | cons dRow dRest ih =>
                rcases dRow with ⟨s, msId, dLanes⟩
                intro oV cmV rdV cdV prV rneM hpM tS
                unfold khElimLoopFastV3.deltaStep khV3DeltaStep
                dsimp only
                rw [hBridgeGS]
                cases khV3GOpStep idH1Vec pfPos_b magPf_b s (khVec4096Get idHVec s) dLanes
                    (khVec256Get gOpVec msId) (khVec4096Get oV s) (khVec4096Get prV s)
                    (khVec4096Get rdV s) cmV cdV with
                | none => rfl
                | some gsRes =>
                    rcases gsRes with ⟨sRowFinal, sPivFinal, sDegFinal, cmV', cdV'⟩
                    dsimp only
                    cases khVec4096SetOpt khReifyTrie oV s sRowFinal with
                    | none => rfl
                    | some oV' =>
                        cases khVec4096SetOpt khReifyTrie prV s sPivFinal with
                        | none => rfl
                        | some prV' =>
                            cases khVec4096SetOpt khReifyNat rdV s sDegFinal with
                            | none => rfl
                            | some rdV' =>
                                cases khPingBigNat
                                    (match Nat.beq sDegFinal 0 with
                                     | true => khBitClear rneM s
                                     | false => khBitSet rneM s) with
                                | none => rfl
                                | some rneFin =>
                                    cases khPingBigNat
                                        (match khTrieIsNil sPivFinal with
                                         | true => khBitClear hpM s
                                         | false => khBitSet hpM s) with
                                    | none => rfl
                                    | some hpFin =>
                                        cases khReifyNat s with
                                        | none => rfl
                                        | some sFin =>
                                            exact ih oV' cmV' rdV' cdV' prV' rneFin hpFin (sFin :: tS)
          rw [hBridgeED] at hV3
          rcases hED : khV3ExtractDeltas idHVec deltas 0 (khVec256Const 0) [] with
            _ | ⟨activeMsMask, activeM01ByMs, dExtracted⟩
          · have hED' := hED
            dsimp only [deltas, colT0, colT0Trie] at hED'
            rw [hED'] at hV3
            cases hV3
          · have hED' := hED
            dsimp only [deltas, colT0, colT0Trie] at hED'
            rw [hED'] at hV3
            dsimp only at hV3
            rw [hBridgeBG] at hV3
            let midPiv := (khVec4096Get idHVec s0).1
            let ugRaw := gammas.foldl (fun acc p =>
              khInsertGammaGroup (khVec4096Get idH1Vec p.1).1 p.2 p.1 acc) []
            let ugList := ugRaw.map (fun g => (g.1, khExtractLanes g.2.1, g.2.2))
            rcases hBG : khV3BuildGOpMs mVec midPiv (khVec256Get mVec midPiv)
                activeM01ByMs ugList 256 activeMsMask (khVec256Const []) tCache vCache with
              _ | ⟨gOpVec, tCache', vCache'⟩
            · have hBG' := hBG
              dsimp only [midPiv, ugList, ugRaw, gammas, rowS0] at hBG'
              rw [hBG'] at hV3
              cases hV3
            · have hBG' := hBG
              dsimp only [midPiv, ugList, ugRaw, gammas, rowS0] at hBG'
              rw [hBG'] at hV3
              dsimp only at hV3
              rw [hBridgeDS] at hV3
              rcases hDS : khV3DeltaStep idHVec idH1Vec (khIntNonneg pf4) pf4.natAbs gOpVec dExtracted
                  outPk2 colMask1 rowDeg2 colDeg1 pivRow2 rowNe2 hasPiv2 nextCands with
                _ | ⟨outPk3, colMask3, rowDeg3, colDeg3, pivRow3, rowNe3, hasPiv3, touchedS⟩
              · rw [hDS] at hV3; cases hV3
              · rw [hDS] at hV3
                dsimp only at hV3
                have ⟨_, _, hnMs_le, _, _, _, hHdrS, hHdrT⟩ := hHdr
                have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hOutFSupp, hRowSpec, _⟩ := hCoup
                have hNodupMapFilter : ∀ {α β : Type} (f : α → β) (q : α → Bool) (xs : List α),
                    (xs.map f).Nodup → ((xs.filter q).map f).Nodup := by
                  intro α β f q xs
                  induction xs with
                  | nil => intro _; exact List.nodup_nil
                  | cons x xs ih =>
                      intro hNd
                      rw [List.map_cons, List.nodup_cons] at hNd
                      dsimp only [List.filter]
                      cases q x <;> dsimp only [List.map]
                      · exact ih hNd.2
                      · rw [List.nodup_cons]
                        refine ⟨fun hm => hNd.1 ?_, ih hNd.2⟩
                        rcases List.mem_map.mp hm with ⟨a, ha, hfa⟩
                        rw [← hfa]
                        exact List.mem_map_of_mem (List.mem_of_mem_filter ha)
                have hRowS0Can : IsCanonicalTrie (khVec4096Get outPk s0) := (hRowSpec s0 hs0).1
                have hGammasNodup : (gammas.map Prod.fst).Nodup :=
                  hNodupMapFilter Prod.fst (fun p => !Nat.beq p.1 t0) rowS0 (hToList _ hRowS0Can).1
                have hGammasFull : ∀ t gPk, (t, gPk) ∈ gammas →
                    t < oH1.length ∧ (khTrieGet aliveT' t).getD false = true ∧
                    IsValidQ4Word gPk ∧ gPk ≠ khZeroLc64 := by
                  intro t gPk hMem
                  obtain ⟨hInRow, hNeB⟩ := List.mem_filter.mp hMem
                  have hNeT0 : t ≠ t0 := by
                    intro hEq
                    subst hEq
                    simp at hNeB
                  have hGetPk : khTrieGet (khVec4096Get outPk s0) t = some gPk :=
                    ((hToList _ hRowS0Can).2 t gPk).mp hInRow
                  obtain ⟨ht_lt, hValidG, hNeZeroG, hOutFG⟩ :=
                    ((hRowSpec s0 hs0).2.2.1 t).1 gPk hGetPk
                  have hAliveTG : (khTrieGet aliveT t).getD false = true :=
                    (hOutFSupp s0 t _ hOutFG).2.2.2.1
                  have hAliveT'G : (khTrieGet aliveT' t).getD false = true := by
                    dsimp only [aliveT']
                    rw [hGetSet, if_neg hNeT0]
                    exact hAliveTG
                  exact ⟨ht_lt, hAliveT'G, hValidG, hNeZeroG⟩
                have hDeltasFull : ∀ s dPk, (s, dPk) ∈ deltas →
                    s < oH.length ∧ (khTrieGet aliveS' s).getD false = true ∧
                    IsValidQ4Word dPk ∧ dPk ≠ khZeroLc64 := by
                  intro s dPk hMem
                  obtain ⟨hInCol, hNeB⟩ := List.mem_filter.mp hMem
                  have hNeS0 : s ≠ s0 := by
                    intro hEq
                    subst hEq
                    simp at hNeB
                  have hGetCol : khTrieGet colT0Trie s = some dPk :=
                    ((hToList _ hColCan).2 s dPk).mp hInCol
                  rw [hColGet s] at hGetCol
                  have hs_lt : s < oH.length := by
                    by_contra hNotLt
                    rw [if_neg hNotLt] at hGetCol
                    cases hGetCol
                  rw [if_pos hs_lt] at hGetCol
                  obtain ⟨_, hValidD, hNeZeroD, hOutFD⟩ :=
                    ((hRowSpec s hs_lt).2.2.1 t0).1 dPk hGetCol
                  have hAliveSD : (khTrieGet aliveS s).getD false = true :=
                    (hOutFSupp s t0 _ hOutFD).2.2.1
                  have hAliveS'D : (khTrieGet aliveS' s).getD false = true := by
                    dsimp only [aliveS']
                    rw [hGetSet, if_neg hNeS0]
                    exact hAliveSD
                  exact ⟨hs_lt, hAliveS'D, hValidD, hNeZeroD⟩
                obtain ⟨hdExtEq, hdBits, hCaches1, hValidGOp⟩ :=
                  kh_elim_v3_build_gop_spec hTF hData hPrim hPick hSchur
                    oH.length oH1.length nMs mVec idHVec idH1Vec midPiv
                    gammas deltas tCache vCache compCache
                    activeMsMask activeM01ByMs dExtracted gOpVec tCache' vCache'
                    hnMs_le (hHdrS s0 hs0).2
                    (fun s hs => (hHdrS s hs).2)
                    (fun t ht => (hHdrT t ht).2.2)
                    hGammasNodup
                    (fun t gPk hm =>
                      let ⟨h1, _, h3, h4⟩ := hGammasFull t gPk hm
                      ⟨h1, h3, h4⟩)
                    (fun s dPk hm =>
                      let ⟨h1, _, h3, h4⟩ := hDeltasFull s dPk hm
                      ⟨h1, h3, h4⟩)
                    hCaches hED hBG
                rw [hdExtEq] at hDS
                have hDeltaRes := kh_elim_v3_delta_step_spec hTF hData hTrie hSchur
                  oH oH1 nMs sTrieOrder mVec idHVec idH1Vec s0 pf4 phi
                  gammas deltas nextCands activeMsMask activeM01ByMs gOpVec
                  aliveS1 aliveT1 rowNe2 hasPiv2 rowDeg2 colDeg1 pivRow2 outPk2 colMask1
                  aliveS' aliveT' outF2 inT2 tCache' vCache' compCache
                  outPk3 colMask3 rowDeg3 colDeg3 pivRow3 rowNe3 hasPiv3 touchedS
                  hHdr hs0 hPf4Ne hPhiRed hPf4Rat hGammasNodup hGammasFull
                  (fun s dPk hm =>
                    let ⟨h1, h2, h3, h4⟩ := hDeltasFull s dPk hm
                    ⟨h1, h2, h3, h4, hdBits s dPk hm⟩)
                  hValidGOp hCoup2 hCaches1 hDS
                have hDeltaRes' :
                    touchedS = resFold.2.2.2 ∧
                    KhElimCoupled oH.length oH1.length idHVec idH1Vec aliveS1 aliveT1 rowNe3 hasPiv3
                      rowDeg3 colDeg3 pivRow3 outPk3 colMask3 aliveS' aliveT' resFold.1 resFold.2.1 ∧
                    KhElimCachesValid nMs mVec tCache' vCache' resFold.2.2.1 :=
                  hDeltaRes
                obtain ⟨hTouchedEq, hCoup3, hCaches2⟩ := hDeltaRes'
                have hRefFinalB :
                    khElimLoopFast5 mTable idH idH1 (fuel + 1) candS aliveS aliveT outF inT compCache =
                      khElimLoopFast5 mTable idH idH1 fuel
                        touchedS aliveS' aliveT' resFold.1 resFold.2.1 resFold.2.2.1 := by
                  rw [hRefStepFold, ← hTouchedEq]
                exact Or.inr ⟨touchedS, Nat.add pivCnt 1, aliveS1, aliveT1, rowNe3, hasPiv3,
                  rowDeg3, colDeg3, pivRow3, outPk3, colMask3, tCache', vCache',
                  aliveS', aliveT', resFold.1, resFold.2.1, resFold.2.2.1,
                  hV3, hRefFinalB, hCoup3, hCaches2⟩
        · have hEmp' := hEmp
          dsimp only [deltas, colT0, colT0Trie, gammas, rowS0] at hEmp'
          rw [hEmp'] at hV3
          dsimp only at hV3
          have hRfHeadNat : ∀ xs : List ℕ, khReifyHead khReifyNat xs = some xs :=
            fun xs => (hRComb khReifyNat hRNat1).2.2.1 xs
          rw [hFoldlOpt _ (hInjOfId hRfHeadNat)] at hV3
          have hResFoldEmp :
              resFold = (outF2, inT2, compCache, deltas.foldl (fun tS p => p.1 :: tS) nextCands) := by
            dsimp only [resFold]
            have hSplitEmp : ∀ (gs ds : List (ℕ × ℕ)),
                (ds.isEmpty || gs.isEmpty) = true →
                khRefDeltaFold mTable idH idH1 midPiv_ref mPiv_ref (khFracNeg (khFracInv phi))
                  (gs.map (fun p => (p.1, khUnpackLcQ4 p.2)))
                  (ds.map (fun p => (p.1, khUnpackLcQ4 p.2))) outF2 inT2 compCache nextCands =
                  (outF2, inT2, compCache, ds.foldl (fun tS p => p.1 :: tS) nextCands) := by
              intro gs ds hE
              cases ds with
              | nil => rfl
              | cons d ds =>
                  cases gs with
                  | cons g gs => cases hE
                  | nil =>
                      have hEmptyGammasFold : ∀ (ds' : List (ℕ × ℕ)) (nc : List ℕ),
                          khRefDeltaFold mTable idH idH1 midPiv_ref mPiv_ref (khFracNeg (khFracInv phi))
                            [] (ds'.map (fun p => (p.1, khUnpackLcQ4 p.2))) outF2 inT2 compCache nc =
                            (outF2, inT2, compCache, ds'.foldl (fun tS p => p.1 :: tS) nc) := by
                        intro ds'
                        induction ds' with
                        | nil => intro nc; rfl
                        | cons d' ds' ih =>
                            intro nc
                            unfold khRefDeltaFold
                            dsimp only [List.map, List.foldl]
                            exact ih (d'.1 :: nc)
                      exact hEmptyGammasFold (d :: ds) nextCands
            exact hSplitEmp gammas deltas hEmp
          let candS_emp : List ℕ := deltas.foldl (fun tS (p : ℕ × ℕ) => p.1 :: tS) nextCands
          have hRefFinalA :
              khElimLoopFast5 mTable idH idH1 (fuel + 1) candS aliveS aliveT outF inT compCache =
                khElimLoopFast5 mTable idH idH1 fuel
                  candS_emp aliveS' aliveT' outF2 inT2 compCache := by
            rw [hRefStepFold, hResFoldEmp]
          exact Or.inr ⟨candS_emp,
            Nat.add pivCnt 1, aliveS1, aliveT1, rowNe2, hasPiv2,
            rowDeg2, colDeg1, pivRow2, outPk2, colMask1, tCache, vCache,
            aliveS', aliveT', outF2, inT2, compCache,
            hV3, hRefFinalA, hCoup2, hCaches⟩


theorem kh_fast_elim_deg5_eq : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec →
    ∀ (T : KhTangleComplex) (h : ℤ),
      WellFormedTangle5 T →
      khFastElimDeg5 T h = khGaussianEliminateDeg5 T h :=
by
  intro hTF hData hPrim T h hWf
  have hTrie := kh_elim_trie_and_setup_spec hTF hData hPrim
  have hPick := kh_elim_pick_and_col_spec hTF hData hTrie
  have hSchur := kh_elim_q4_schur_spec hTF hData hPrim hTrie
  have hStep := kh_elim_v3_step_spec hTF hData hPrim hTrie hPick hSchur
  rcases hTrie with ⟨_, _, _, hInternSpec, hInitCoupled, hInsertEdge, hPostRecon⟩
  rcases hTF with ⟨hCanEmpty, _, hCan2Empty, _, _, hGetSet2, _, _, _, _, _, _, _, hIntEq, _⟩
  rcases hData with
    ⟨hRBool, hRNat, hRInt, _, hRTrie, _, _, _, _, _, _, hRComb, hRPair, hFoldlOpt,
     _, _, _, _, _, hV4096Set, hGetFast, _, _, hStrictSet, _⟩
  rcases hPrim with ⟨_, _, _, _, _, _, hSetDegFast, _⟩
  have hInjOfId : ∀ {α : Type} {rf : α → Option α}, (∀ x, rf x = some x) →
      ∀ x y : α, rf x = some y → y = x := by
    intro α rf hId x y hxy
    rw [hId x] at hxy
    exact (Option.some.inj hxy).symm
  have hRNat1 : ∀ n : ℕ, khReifyNat n = some n := fun n => (hRNat n).1
  have hPingNat1 : ∀ n : ℕ, khPingBigNat n = some n := fun n => (hRNat n).2
  have hRInt1 : ∀ z : ℤ, khReifyInt z = some z := fun z => (hRInt z).1
  have hHeadSome : ∀ {α : Type} (xs : List α), khReifyHead some xs = some xs :=
    fun xs => (hRComb some (fun _ => rfl)).2.2.1 xs
  have hListSome : ∀ {α : Type} (xs : List α), khReifyList some xs = some xs :=
    fun xs => (hRComb some (fun _ => rfl)).2.2.2 xs
  have hRfEdgeList :
      ∀ xs : List ((ℕ × ℕ) × KhCobLinComb),
        khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)) xs = some xs :=
    fun xs => (hRComb _ (hRPair _ _ (hRPair _ _ hRNat1 hRNat1) hListSome)).2.2.2 xs
  have hRfEdgeHead :
      ∀ xs : List ((ℕ × ℕ) × KhCobLinComb),
        khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyHead some)) xs = some xs :=
    fun xs => (hRComb _ (hRPair _ _ (hRPair _ _ hRNat1 hRNat1) hHeadSome)).2.2.2 xs
  have hRfObjList :
      ∀ xs : List (KhMatching × ℤ),
        khReifyList (khReifyPair (khReifyHead some) khReifyInt) xs = some xs :=
    fun xs => (hRComb _ (hRPair _ _ hHeadSome hRInt1)).2.2.2 xs
  have hRfNatList : ∀ xs : List ℕ, khReifyList khReifyNat xs = some xs :=
    fun xs => (hRComb khReifyNat hRNat1).2.2.2 xs
  have hLoop :
      ∀ (oH oH1 : List (KhMatching × ℤ)) (nMs : ℕ) (sTrieOrder : List ℕ)
        (mVec : KhVec256 KhMatching) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
        (fuel : ℕ) (candS : List ℕ)
        (pivCnt aliveSMask aliveTMask rowNeMask hasPivMask : ℕ)
        (rowDeg colDeg : KhVec4096 ℕ) (pivRow : KhVec4096 (KhNatTrie ℤ))
        (outPk : KhVec4096 (KhNatTrie ℕ)) (colMask : KhVec4096 ℕ)
        (tCache : KhFastTopoCache) (vCache : KhFastValCache)
        (aliveS aliveT : KhNatTrie Bool) (outF inT : KhNatTrie (KhNatTrie KhCobLinComb))
        (compCache : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
        (pivCntF aliveSMaskF aliveTMaskF : ℕ) (outFinal : KhVec4096 (KhNatTrie ℕ)),
        KhElimHeaderInv oH oH1 nMs sTrieOrder mVec idHVec idH1Vec →
        KhElimCoupled oH.length oH1.length idHVec idH1Vec aliveSMask aliveTMask rowNeMask hasPivMask
          rowDeg colDeg pivRow outPk colMask aliveS aliveT outF inT →
        KhElimCachesValid nMs mVec tCache vCache compCache →
        khElimLoopFastV3 oH.length sTrieOrder mVec idHVec idH1Vec fuel candS
          pivCnt aliveSMask aliveTMask rowNeMask hasPivMask
          rowDeg colDeg pivRow outPk colMask tCache vCache =
            some (pivCntF, aliveSMaskF, aliveTMaskF, outFinal) →
        let (ms, idL1, idL2) := khInternMatchings oH oH1
        let mTable := (List.range ms.length).foldl (fun tr i => khTrieSet tr i (ms[i]?)) .empty
        let idH := (List.range oH.length).foldl (fun tr s => khTrieSet tr s (idL1[s]?)) .empty
        let idH1 := (List.range oH1.length).foldl (fun tr t => khTrieSet tr t (idL2[t]?)) .empty
        let (aliveSF, aliveTF, outFinal_ref) :=
          khElimLoopFast5 mTable idH idH1 fuel candS aliveS aliveT outF inT compCache
        ∃ (rowNeF hasPivF : ℕ) (rowDegF colDegF : KhVec4096 ℕ)
          (pivRowF : KhVec4096 (KhNatTrie ℤ)) (colMaskF : KhVec4096 ℕ)
          (inFinal_ref : KhNatTrie (KhNatTrie KhCobLinComb)),
          KhElimCoupled oH.length oH1.length idHVec idH1Vec aliveSMaskF aliveTMaskF rowNeF hasPivF
            rowDegF colDegF pivRowF outFinal colMaskF aliveSF aliveTF outFinal_ref inFinal_ref := by
    intro oH oH1 nMs sTrieOrder mVec idHVec idH1Vec fuel
    induction fuel with
    | zero =>
        intro candS pivCnt aliveSMask aliveTMask rowNeMask hasPivMask
          rowDeg colDeg pivRow outPk colMask tCache vCache
          aliveS aliveT outF inT compCache pivCntF aliveSMaskF aliveTMaskF outFinal
          _ hCoup _ hV3
        dsimp only [khElimLoopFastV3] at hV3
        injection hV3 with hEq
        injection hEq with _ hEq1
        injection hEq1 with hAS hEq2
        injection hEq2 with hAT hOut
        subst hAS; subst hAT; subst hOut
        dsimp only [khElimLoopFast5]
        exact ⟨rowNeMask, hasPivMask, rowDeg, colDeg, pivRow, colMask, inT, hCoup⟩
    | succ fuel ih =>
        intro candS pivCnt aliveSMask aliveTMask rowNeMask hasPivMask
          rowDeg colDeg pivRow outPk colMask tCache vCache
          aliveS aliveT outF inT compCache pivCntF aliveSMaskF aliveTMaskF outFinal
          hHdr hCoup hCaches hV3
        have hStepApp := hStep oH oH1 nMs sTrieOrder mVec idHVec idH1Vec fuel candS
            pivCnt aliveSMask aliveTMask rowNeMask hasPivMask
            rowDeg colDeg pivRow outPk colMask tCache vCache
            aliveS aliveT outF inT compCache
            (pivCntF, aliveSMaskF, aliveTMaskF, outFinal)
            hHdr hCoup hCaches hV3
        dsimp only at hStepApp
        rcases hStepApp with
          ⟨hResEq, hRefEq⟩ |
          ⟨candS', pivCnt', aliveS1, aliveT1, rowNe3, hasPiv3,
           rowDeg3, colDeg3, pivRow3, outPk3, colMask3, tCache', vCache',
           aliveS', aliveT', outF3, inT3, compCache',
           hV3Next, hRefNext, hCoupNext, hCachesNext⟩
        · dsimp only
          rw [hRefEq]
          injection hResEq with _ hEq1
          injection hEq1 with hAS hEq2
          injection hEq2 with hAT hOut
          subst hAS; subst hAT; subst hOut
          exact ⟨rowNeMask, hasPivMask, rowDeg, colDeg, pivRow, colMask, inT, hCoup⟩
        · dsimp only
          rw [hRefNext]
          exact ih candS' pivCnt' aliveS1 aliveT1 rowNe3 hasPiv3
            rowDeg3 colDeg3 pivRow3 outPk3 colMask3 tCache' vCache'
            aliveS' aliveT' outF3 inT3 compCache'
            pivCntF aliveSMaskF aliveTMaskF outFinal
            hHdr hCoupNext hCachesNext hV3Next
  unfold khFastElimDeg5
  change (let oH := khGetObjs T h
    let oH1 := khGetObjs T (h + 1)
    match oH.isEmpty || oH1.isEmpty with
    | true => T
    | false =>
        let rfEdge := khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)
        match khReifyList rfEdge (khGetDiff T h) with
        | none => khGaussianEliminateDeg5 T h
        | some dH =>
            match dH.isEmpty with
            | true => T
            | false =>
                match khFastElimCore5 oH oH1 dH with
                | none => khGaussianEliminateDeg5 T h
                | some (_, _, _, sMap, tMap, newOH, newOH1, newDH) =>
                    let dHm1Raw := (khGetDiff T (h - 1)).filterMap (fun e =>
                      match e with
                      | ((a, b), lc) => (khTrieGetFast sMap b).map (fun nb => ((a, nb), lc)))
                    let dHm1 := (khReifyList rfEdge dHm1Raw).getD dHm1Raw
                    let dHp1 := (khGetDiff T (h + 1)).filterMap (fun e =>
                      match e with
                      | ((a, b), lc) => (khTrieGetFast tMap a).map (fun na => ((na, b), lc)))
                    let degs1 := khSetDegFast T.degs (h - 1) (khGetObjs T (h - 1)) dHm1
                    let degs2 := khSetDegFast degs1 h newOH newDH
                    let degs3 := khSetDegFast degs2 (h + 1) newOH1 dHp1
                    { T with degs := degs3 }) = khGaussianEliminateDeg5 T h
  dsimp only
  rw [hRfEdgeList (khGetDiff T h)]
  dsimp only
  cases hObjEmpty : ((khGetObjs T h).isEmpty || (khGetObjs T (h + 1)).isEmpty)
  · dsimp only
    cases hDiffEmpty : (khGetDiff T h).isEmpty
    · dsimp only
      rcases hCore : khFastElimCore5 (khGetObjs T h) (khGetObjs T (h + 1)) (khGetDiff T h) with
        _ | ⟨pivCnt, aliveSMask, aliveTMask, sMap, tMap, newOH, newOH1, newDH⟩
      · rfl
      · dsimp only
        let oH := khGetObjs T h
        let oH1 := khGetObjs T (h + 1)
        let dH := khGetDiff T h
        have hWfDH : (dH.map Prod.fst).Nodup ∧
            ∀ e ∈ dH, e.1.1 < oH.length ∧ e.1.2 < oH1.length ∧ IsCanonicalCobLc e.2 := by
          have hFindSome : ∃ dDeg, T.degs.find? (fun d => khIntEq d.h h) = some dDeg := by
            cases hF : T.degs.find? (fun d => khIntEq d.h h) with
            | none =>
                have hEmptyD : khGetDiff T h = [] := by simp [khGetDiff, hF]
                rw [hEmptyD] at hDiffEmpty
                cases hDiffEmpty
            | some dDeg => exact ⟨dDeg, rfl⟩
          obtain ⟨dDeg, hF⟩ := hFindSome
          have hdMem : dDeg ∈ T.degs := List.mem_of_find?_eq_some hF
          have hdEqB : khIntEq dDeg.h h = true :=
            List.find?_some (p := fun d : KhTangleDeg => khIntEq d.h h) hF
          have hdEq : dDeg.h = h := (hIntEq dDeg.h h).mp hdEqB
          have hoH_eq : oH = dDeg.objs := by simp [oH, khGetObjs, hF]
          have hdH_eq : dH = dDeg.diff := by simp [dH, khGetDiff, hF]
          have hDegWf := hWf.2.2 dDeg hdMem
          rw [← hoH_eq, ← hdH_eq, hdEq] at hDegWf
          exact hDegWf
        change khFastElimCore5 oH oH1 dH =
          some (pivCnt, aliveSMask, aliveTMask, sMap, tMap, newOH, newOH1, newDH) at hCore
        unfold khFastElimCore5 at hCore
        dsimp only at hCore
        cases hBle : (Nat.ble oH.length 4096 && Nat.ble oH1.length 4096)
        · rw [hBle] at hCore; cases hCore
        · rw [hBle] at hCore; dsimp only at hCore
          have ⟨hBleS, hBleT⟩ := (Bool.and_eq_true _ _).mp hBle
          have hnS_le : oH.length ≤ 4096 := Nat.ble_eq.mp hBleS
          have hnT_le : oH1.length ≤ 4096 := Nat.ble_eq.mp hBleT
          rcases hIntern : khInternElimPair oH oH1 with _ | ⟨nMs, mVec, idHVec, idH1Vec⟩
          · rw [hIntern] at hCore; cases hCore
          · rw [hIntern] at hCore; dsimp only at hCore
            let fullS := (List.range oH.length).foldl (fun tr s => khTrieSet tr s (some true)) .empty
            let sTrieOrder := (khTrieToList fullS).map Prod.fst
            have hHdrInv : KhElimHeaderInv oH oH1 nMs sTrieOrder mVec idHVec idH1Vec :=
              hInternSpec oH oH1 nMs mVec idHVec idH1Vec hnS_le hnT_le hIntern
            have hFullSEq :
                khFoldlOpt khReifyTrie
                  (fun tr s => khStrictSet khReifyBool tr s (some true)) .empty (List.range oH.length) =
                  fullS := by
              rw [hFoldlOpt khReifyTrie (hInjOfId hRTrie)]
              have hFn :
                  (fun (tr : KhNatTrie Bool) (s : ℕ) => khStrictSet khReifyBool tr s (some true)) =
                    (fun tr s => khTrieSet tr s (some true)) := by
                funext tr s
                exact (hStrictSet khReifyBool hRBool tr s (some true)).2
              rw [hFn]
            rw [hFullSEq, hRfNatList sTrieOrder,
                hPingNat1 (Nat.sub (Nat.shiftLeft 1 oH.length) 1),
                hPingNat1 (Nat.sub (Nat.shiftLeft 1 oH1.length) 1)] at hCore
            dsimp only at hCore
            let aliveS0_ref :=
              (List.range oH.length).foldl (fun tr s => khTrieSet tr s (some true)) .empty
            let aliveT0_ref :=
              (List.range oH1.length).foldl (fun tr t => khTrieSet tr t (some true)) .empty
            have hInitC := hInitCoupled oH.length oH1.length idHVec idH1Vec hnS_le hnT_le
            have ⟨_, _, _, _, _, _, _, _, _, _, hBitS0, hBitT0, _⟩ := hInitC
            have hAliveS0 : ∀ s < oH.length, (khTrieGet aliveS0_ref s).getD false = true := by
              intro s hs
              rw [← hBitS0 s, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
              exact decide_eq_true hs
            have hAliveT0 : ∀ t < oH1.length, (khTrieGet aliveT0_ref t).getD false = true := by
              intro t ht
              rw [← hBitT0 t, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
              exact decide_eq_true ht
            have hLoadSpec :
                ∀ (rest : List ((ℕ × ℕ) × KhCobLinComb))
                  (oV : KhVec4096 (KhNatTrie ℕ)) (cmV rdV cdV : KhVec4096 ℕ)
                  (prV : KhVec4096 (KhNatTrie ℤ)) (rneM hpM : ℕ)
                  (oAcc iAcc : KhNatTrie (KhNatTrie KhCobLinComb))
                  (out0 cm0 rd0 cd0 pr0 rne0 hp0),
                  (rest.map Prod.fst).Nodup →
                  (∀ e ∈ rest, e.1.1 < oH.length ∧ e.1.2 < oH1.length ∧ IsCanonicalCobLc e.2) →
                  (∀ e ∈ rest, khTrieGet2 oAcc e.1.1 e.1.2 = none) →
                  KhElimCoupled oH.length oH1.length idHVec idH1Vec
                    ((1 <<< oH.length) - 1) ((1 <<< oH1.length) - 1) rneM hpM
                    rdV cdV prV oV cmV aliveS0_ref aliveT0_ref oAcc iAcc →
                  khFastElimCore5.loadDH oH.length oH1.length idHVec idH1Vec rest oV cmV rdV cdV prV rneM hpM =
                    some (out0, cm0, rd0, cd0, pr0, rne0, hp0) →
                  let (out0_ref, in0_ref) := rest.foldl (fun (oA, iA) ((s, t), lc) =>
                    if lc.isEmpty then (oA, iA)
                    else (khTrieSet2 oA s t (some lc), khTrieSet2 iA t s (some lc))) (oAcc, iAcc)
                  KhElimCoupled oH.length oH1.length idHVec idH1Vec
                    ((1 <<< oH.length) - 1) ((1 <<< oH1.length) - 1) rne0 hp0
                    rd0 cd0 pr0 out0 cm0 aliveS0_ref aliveT0_ref out0_ref in0_ref := by
              intro rest
              induction rest with
              | nil =>
                  intro oV cmV rdV cdV prV rneM hpM oAcc iAcc
                    out0 cm0 rd0 cd0 pr0 rne0 hp0 _ _ _ hCoup hLd
                  dsimp only [khFastElimCore5.loadDH] at hLd
                  injection hLd with hEq
                  cases hEq
                  exact hCoup
              | cons e rest ih =>
                  rcases e with ⟨⟨s, t⟩, lc⟩
                  intro oV cmV rdV cdV prV rneM hpM oAcc iAcc
                    out0 cm0 rd0 cd0 pr0 rne0 hp0 hNd hInWf hNone hCoup hLd
                  rw [List.map_cons, List.nodup_cons] at hNd
                  obtain ⟨hNotMem, hNdRest⟩ := hNd
                  obtain ⟨hs_lt, ht_lt, hLcCan⟩ := hInWf ((s, t), lc) List.mem_cons_self
                  have hNoneST : khTrieGet2 oAcc s t = none := hNone ((s, t), lc) List.mem_cons_self
                  have hLcNeNil : lc.isEmpty = false := by
                    cases hEmp : lc.isEmpty
                    · rfl
                    · exfalso; exact hLcCan.1 (List.isEmpty_iff.mp hEmp)
                  unfold khFastElimCore5.loadDH at hLd
                  cases hChk : (Nat.ble (Nat.add s 1) oH.length && Nat.ble (Nat.add t 1) oH1.length && !lc.isEmpty)
                  · rw [hChk] at hLd; cases hLd
                  · rw [hChk] at hLd; dsimp only at hLd
                    cases hPk : khPackLcQ4 lc with
                    | none => rw [hPk] at hLd; cases hLd
                    | some pk =>
                        rw [hPk] at hLd; dsimp only at hLd
                        obtain ⟨hHadFalse, hNextCoup⟩ :=
                          hInsertEdge oH.length oH1.length idHVec idH1Vec
                            ((1 <<< oH.length) - 1) ((1 <<< oH1.length) - 1)
                            rneM hpM rdV cdV prV oV cmV
                            aliveS0_ref aliveT0_ref oAcc iAcc s t lc pk
                            hCoup hs_lt ht_lt (hAliveS0 s hs_lt) (hAliveT0 t ht_lt)
                            hNoneST hLcCan hPk
                        dsimp only at hNextCoup
                        rw [hHadFalse,
                            (hV4096Set khReifyNat hRNat1 rdV s _).1,
                            (hV4096Set khReifyNat hRNat1 cdV t _).1,
                            (hV4096Set khPingBigNat hPingNat1 cmV t _).1,
                            (hStrictSet khPingBigNat hPingNat1 (khVec4096Get oV s) t (some pk)).1,
                            hPingNat1 (khBitSet rneM s)] at hLd
                        dsimp only at hLd
                        have hNoneRest : ∀ e' ∈ rest,
                            khTrieGet2 (khTrieSet2 oAcc s t (some lc)) e'.1.1 e'.1.2 = none := by
                          rintro ⟨⟨s', t'⟩, lc'⟩ he'
                          dsimp only
                          rw [hGetSet2]
                          have hne : ¬ (s' = s ∧ t' = t) := by
                            rintro ⟨rfl, rfl⟩
                            have hMemMap : (s', t') ∈ List.map Prod.fst rest :=
                              List.mem_map_of_mem (f := Prod.fst) he'
                            exact hNotMem hMemMap
                          simp only [hne, ↓reduceIte]
                          exact hNone ((s', t'), lc') (List.mem_cons_of_mem _ he')
                        have hInWfRest : ∀ e' ∈ rest,
                            e'.1.1 < oH.length ∧ e'.1.2 < oH1.length ∧ IsCanonicalCobLc e'.2 :=
                          fun e' he' => hInWf e' (List.mem_cons_of_mem _ he')
                        simp only [List.foldl_cons, hLcNeNil, Bool.false_eq_true, ↓reduceIte]
                        cases hIdEq : (Nat.beq (khVec4096Get idHVec s).1 (khVec4096Get idH1Vec t).1 &&
                            khIntEq (khVec4096Get idHVec s).2 (khVec4096Get idH1Vec t).2)
                        · rw [hIdEq] at hLd hNextCoup
                          simp only [Bool.false_eq_true, ↓reduceIte] at hNextCoup
                          dsimp only at hLd
                          rw [(hV4096Set khReifyTrie hRTrie oV s _).1] at hLd
                          dsimp only at hLd
                          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                            hNdRest hInWfRest hNoneRest hNextCoup hLd
                        · rw [hIdEq] at hLd hNextCoup
                          simp only [↓reduceIte] at hNextCoup
                          dsimp only at hLd
                          cases hL0 : Nat.beq (Nat.land pk 65535) 32768
                          · rw [hL0] at hLd hNextCoup
                            dsimp only at hLd
                            simp only [Bool.false_eq_true, ↓reduceIte] at hNextCoup
                            rw [(hStrictSet khReifyInt hRInt1 (khVec4096Get prV s) t _).1] at hLd
                            dsimp only at hLd
                            cases hNil : khTrieIsNil (khTrieSet (khVec4096Get prV s) t
                                (some (Int.sub (Int.ofNat (Nat.land pk 65535)) 32768)))
                            · rw [hNil] at hLd hNextCoup
                              dsimp only at hLd hNextCoup
                              simp only [Bool.false_eq_true, ↓reduceIte] at hNextCoup
                              rw [(hV4096Set khReifyTrie hRTrie prV s _).1,
                                  hPingNat1 _] at hLd
                              dsimp only at hLd
                              rw [(hV4096Set khReifyTrie hRTrie oV s _).1] at hLd
                              dsimp only at hLd
                              exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                                hNdRest hInWfRest hNoneRest hNextCoup hLd
                            · rw [hNil] at hLd hNextCoup
                              dsimp only at hLd hNextCoup
                              simp only [↓reduceIte] at hNextCoup
                              rw [(hV4096Set khReifyTrie hRTrie prV s _).1,
                                  hPingNat1 _] at hLd
                              dsimp only at hLd
                              rw [(hV4096Set khReifyTrie hRTrie oV s _).1] at hLd
                              dsimp only at hLd
                              exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                                hNdRest hInWfRest hNoneRest hNextCoup hLd
                          · rw [hL0] at hLd hNextCoup
                            dsimp only at hLd
                            simp only [↓reduceIte] at hNextCoup
                            rw [(hStrictSet khReifyInt hRInt1 (khVec4096Get prV s) t none).1] at hLd
                            dsimp only at hLd
                            cases hNil : khTrieIsNil (khTrieSet (khVec4096Get prV s) t none)
                            · rw [hNil] at hLd hNextCoup
                              dsimp only at hLd hNextCoup
                              simp only [Bool.false_eq_true, ↓reduceIte] at hNextCoup
                              rw [(hV4096Set khReifyTrie hRTrie prV s _).1,
                                  hPingNat1 _] at hLd
                              dsimp only at hLd
                              rw [(hV4096Set khReifyTrie hRTrie oV s _).1] at hLd
                              dsimp only at hLd
                              exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                                hNdRest hInWfRest hNoneRest hNextCoup hLd
                            · rw [hNil] at hLd hNextCoup
                              dsimp only at hLd hNextCoup
                              simp only [↓reduceIte] at hNextCoup
                              rw [(hV4096Set khReifyTrie hRTrie prV s _).1,
                                  hPingNat1 _] at hLd
                              dsimp only at hLd
                              rw [(hV4096Set khReifyTrie hRTrie oV s _).1] at hLd
                              dsimp only at hLd
                              exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                                hNdRest hInWfRest hNoneRest hNextCoup hLd
            rcases hLdRes : khFastElimCore5.loadDH oH.length oH1.length idHVec idH1Vec dH
                (khVec4096Const .empty) (khVec4096Const 0)
                (khVec4096Const 0) (khVec4096Const 0) (khVec4096Const .empty) 0 0 with
              _ | ⟨out0, cm0, rd0, cd0, pr0, rne0, hp0⟩
            · rw [hLdRes] at hCore; cases hCore
            · rw [hLdRes] at hCore; dsimp only at hCore
              have hCoup0 := hLoadSpec dH
                (khVec4096Const .empty) (khVec4096Const 0)
                (khVec4096Const 0) (khVec4096Const 0) (khVec4096Const .empty) 0 0
                .empty .empty out0 cm0 rd0 cd0 pr0 rne0 hp0
                hWfDH.1 hWfDH.2 (fun _ _ => rfl) hInitC hLdRes
              dsimp only at hCoup0
              rcases hLoopV3 : khElimLoopFastV3 oH.length sTrieOrder mVec idHVec idH1Vec
                  (Nat.add (Nat.mul 2 (min oH.length oH1.length)) 4) (List.range oH.length)
                  0 (Nat.sub (Nat.shiftLeft 1 oH.length) 1) (Nat.sub (Nat.shiftLeft 1 oH1.length) 1)
                  rne0 hp0 rd0 cd0 pr0 out0 cm0 .empty .empty with
                _ | ⟨pivCntF, aliveSMaskF, aliveTMaskF, outFinal⟩
              · rw [hLoopV3] at hCore; cases hCore
              · rw [hLoopV3] at hCore; dsimp only at hCore
                have hCaches0 : KhElimCachesValid nMs mVec .empty .empty .empty := by
                  refine ⟨hCanEmpty, hCan2Empty, ?_, ?_, ?_⟩
                  · dsimp only [khTrieGet]; intro _ _ _ _ _ _ _ hG; cases hG
                  · dsimp only [khTrieGet2, khTrieGet]; intro _ _ _ _ _ _ _ _ _ _ _ hG; cases hG
                  · dsimp only [khTrieGet5, khTrieGet]; intro _ _ _ _ _ _ _ _ _ hG; cases hG
                have hLoopApp :=
                  hLoop oH oH1 nMs sTrieOrder mVec idHVec idH1Vec
                    (2 * min oH.length oH1.length + 4) (List.range oH.length)
                    0 ((1 <<< oH.length) - 1) ((1 <<< oH1.length) - 1)
                    rne0 hp0 rd0 cd0 pr0 out0 cm0 .empty .empty
                    aliveS0_ref aliveT0_ref
                    (dH.foldl (fun (oA, iA) ((s, t), lc) =>
                      if lc.isEmpty then (oA, iA)
                      else (khTrieSet2 oA s t (some lc), khTrieSet2 iA t s (some lc))) (.empty, .empty)).1
                    (dH.foldl (fun (oA, iA) ((s, t), lc) =>
                      if lc.isEmpty then (oA, iA)
                      else (khTrieSet2 oA s t (some lc), khTrieSet2 iA t s (some lc))) (.empty, .empty)).2
                    .empty pivCntF aliveSMaskF aliveTMaskF outFinal
                    hHdrInv hCoup0 hCaches0 hLoopV3
                dsimp only at hLoopApp
                obtain ⟨rowNeF, hasPivF, rowDegF, colDegF, pivRowF, colMaskF, inFinal_ref, hCoupF⟩ := hLoopApp
                have hRfMap : ∀ {α : Type} (p : KhNatTrie ℕ × List α),
                    khReifyPair khReifyTrie (khReifyHead some) p = some p :=
                  fun p => hRPair _ _ hRTrie hHeadSome p
                rw [hFoldlOpt _ (hInjOfId hRfMap),
                    hFoldlOpt _ (hInjOfId hRfMap)] at hCore
                rw [hRfObjList _, hRfObjList _, hRfEdgeHead _] at hCore
                dsimp only [Option.getD] at hCore
                injection hCore with hTuple
                injection hTuple with hpivEq hTuple1
                injection hTuple1 with hASEq hTuple2
                injection hTuple2 with hATEq hTuple3
                injection hTuple3 with hsMap_v3 hTuple4
                injection hTuple4 with htMap_v3 hTuple5
                injection hTuple5 with hnewOH_v3 hTuple6
                injection hTuple6 with hnewOH1_v3 hnewDH_v3
                subst hpivEq; subst hASEq; subst hATEq
                have hPost := hPostRecon oH oH1 idHVec idH1Vec
                  aliveSMaskF aliveTMaskF rowNeF hasPivF rowDegF colDegF pivRowF outFinal colMaskF
                  _ _ _ inFinal_ref hCoupF
                dsimp only at hPost
                rcases hPost with ⟨hsMapEq, hOHRevEq, htMapEq, hOH1RevEq, hNewDHEq⟩
                have hFoldEq : ∀ {α β : Type} (f g : α → β → α) (init : α) (xs : List β),
                    (∀ a x, f a x = g a x) → xs.foldl f init = xs.foldl g init := by
                  intro α β f g init xs hfg; congr 1; funext a x; exact hfg a x
                have hFlatMapEq : ∀ {α β : Type} (f g : α → List β) (xs : List α),
                    (∀ x, f x = g x) → xs.flatMap f = xs.flatMap g := by
                  intro α β f g xs hfg; congr 1; funext x; exact hfg x
                have hFilterMapEq : ∀ {α β : Type} (f g : α → Option β) (xs : List α),
                    (∀ x, f x = g x) → xs.filterMap f = xs.filterMap g := by
                  intro α β f g xs hfg; congr 1; funext x; exact hfg x
                let refLoopRes := khElimLoopFast5
                  ((List.range (khInternMatchings oH oH1).1.length).foldl
                    (fun tr i => khTrieSet tr i ((khInternMatchings oH oH1).1[i]?)) .empty)
                  ((List.range oH.length).foldl
                    (fun tr s => khTrieSet tr s ((khInternMatchings oH oH1).2.1[s]?)) .empty)
                  ((List.range oH1.length).foldl
                    (fun tr t => khTrieSet tr t ((khInternMatchings oH oH1).2.2[t]?)) .empty)
                  (2 * min oH.length oH1.length + 4) (List.range oH.length)
                  aliveS0_ref aliveT0_ref
                  (dH.foldl (fun (x : KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb))
                      (x_1 : (ℕ × ℕ) × KhCobLinComb) =>
                    if x_1.2.isEmpty then (x.1, x.2)
                    else (khTrieSet2 x.1 x_1.1.1 x_1.1.2 (some x_1.2),
                          khTrieSet2 x.2 x_1.1.2 x_1.1.1 (some x_1.2))) (.empty, .empty)).1
                  (dH.foldl (fun (x : KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb))
                      (x_1 : (ℕ × ℕ) × KhCobLinComb) =>
                    if x_1.2.isEmpty then (x.1, x.2)
                    else (khTrieSet2 x.1 x_1.1.1 x_1.1.2 (some x_1.2),
                          khTrieSet2 x.2 x_1.1.2 x_1.1.1 (some x_1.2))) (.empty, .empty)).2
                  .empty
                let fS_ref_can := fun (p : KhNatTrie ℕ × List (KhMatching × ℤ)) (s : ℕ) =>
                  if (khTrieGet refLoopRes.1 s).getD false then
                    Option.casesOn oH[s]? p
                      (fun obj => (khTrieSet p.1 s (some p.2.length), obj :: p.2))
                  else p
                let fT_ref_can := fun (p : KhNatTrie ℕ × List (KhMatching × ℤ)) (t : ℕ) =>
                  if (khTrieGet refLoopRes.2.1 t).getD false then
                    Option.casesOn oH1[t]? p
                      (fun obj => (khTrieSet p.1 t (some p.2.length), obj :: p.2))
                  else p
                have hBridge : ∀ {α : Type} {a b c s : α}, a = s → b = c → a = b → c = s ∧ b = s := by
                  rintro α _ _ _ _ rfl rfl rfl; exact ⟨rfl, rfl⟩
                obtain ⟨hsPostRefToSMap, hsPostV3ToSMap⟩ := hBridge hsMap_v3 hsMapEq
                  (congrArg Prod.fst (hFoldEq _ _ _ _ (by
                    rintro ⟨mp, lst⟩ s; dsimp only
                    cases Nat.beq (Nat.land (Nat.shiftRight aliveSMaskF s) 1) 1 <;> cases oH[s]? <;> rfl)))
                obtain ⟨htPostRefToTMap, htPostV3ToTMap⟩ := hBridge htMap_v3 htMapEq
                  (congrArg Prod.fst (hFoldEq _ _ _ _ (by
                    rintro ⟨mp, lst⟩ t; dsimp only
                    cases Nat.beq (Nat.land (Nat.shiftRight aliveTMaskF t) 1) 1 <;> cases oH1[t]? <;> rfl)))
                have hGaussSMap :
                    ∀ (f : (KhNatTrie ℕ × List (KhMatching × ℤ)) → ℕ → (KhNatTrie ℕ × List (KhMatching × ℤ))),
                      (∀ mp lst s, f (mp, lst) s = fS_ref_can (mp, lst) s) →
                      ((List.range oH.length).foldl f (.empty, [])).1 = sMap := by
                  intro f hf
                  refine (congrArg Prod.fst (hFoldEq f fS_ref_can _ _ ?_)).trans
                    ((congrArg Prod.fst (hFoldEq _ fS_ref_can _ _ ?_)).symm.trans hsPostRefToSMap)
                  · rintro ⟨mp, lst⟩ s; exact hf mp lst s
                  · rintro ⟨mp, lst⟩ s; dsimp only [fS_ref_can]; cases oH[s]? <;> rfl
                have hGaussTMap :
                    ∀ (f : (KhNatTrie ℕ × List (KhMatching × ℤ)) → ℕ → (KhNatTrie ℕ × List (KhMatching × ℤ))),
                      (∀ mp lst t, f (mp, lst) t = fT_ref_can (mp, lst) t) →
                      ((List.range oH1.length).foldl f (.empty, [])).1 = tMap := by
                  intro f hf
                  refine (congrArg Prod.fst (hFoldEq f fT_ref_can _ _ ?_)).trans
                    ((congrArg Prod.fst (hFoldEq _ fT_ref_can _ _ ?_)).symm.trans htPostRefToTMap)
                  · rintro ⟨mp, lst⟩ t; exact hf mp lst t
                  · rintro ⟨mp, lst⟩ t; dsimp only [fT_ref_can]; cases oH1[t]? <;> rfl
                rw [hRfEdgeList _]
                dsimp only [Option.getD]
                rw [hSetDegFast, hSetDegFast, hSetDegFast]
                unfold khGaussianEliminateDeg5
                dsimp only
                have hNotAnyEmp :
                    ((khGetObjs T h).isEmpty || (khGetObjs T (h + 1)).isEmpty || (khGetDiff T h).isEmpty) = false := by
                  revert hObjEmpty hDiffEmpty
                  cases (khGetObjs T h).isEmpty <;>
                    cases (khGetObjs T (h + 1)).isEmpty <;>
                    cases (khGetDiff T h).isEmpty <;> decide
                rw [hNotAnyEmp]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hCongr3 :
                    ∀ (d1 d1' d2 d2' : List ((ℕ × ℕ) × KhCobLinComb))
                      (o1 o1' o2 o2' : List (KhMatching × ℤ))
                      (d3 d3' : List ((ℕ × ℕ) × KhCobLinComb)),
                      d1 = d1' → o1 = o1' → d2 = d2' → o2 = o2' → d3 = d3' →
                      ({ frontier := T.frontier,
                         degs := khSetDeg
                           (khSetDeg
                             (khSetDeg T.degs (h - 1) (khGetObjs T (h - 1)) d1)
                             h o1 d2)
                           (h + 1) o2 d3 } : KhTangleComplex) =
                      { frontier := T.frontier,
                        degs := khSetDeg
                          (khSetDeg
                            (khSetDeg T.degs (h - 1) (khGetObjs T (h - 1)) d1')
                            h o1' d2')
                          (h + 1) o2' d3' } := by
                  rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl; rfl
                refine hCongr3 _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
                · refine hFilterMapEq _ _ _ ?_
                  rintro ⟨⟨a, b⟩, lc⟩; dsimp only
                  rw [hGetFast, hGaussSMap]
                  intro mp lst s; dsimp only [fS_ref_can]; cases oH[s]? <;> rfl
                · rw [← hnewOH_v3]
                  congr 1
                  refine (congrArg Prod.snd (hFoldEq _ _ _ _ ?_)).trans
                    (hOHRevEq.trans (congrArg Prod.snd (hFoldEq _ _ _ _ ?_)))
                  · rintro ⟨mp, lst⟩ s; dsimp only
                    cases Nat.beq (Nat.land (Nat.shiftRight aliveSMaskF s) 1) 1 <;> cases oH[s]? <;> rfl
                  · rintro ⟨mp, lst⟩ s
                    cases oH[s]? <;> rfl
                · rw [← hnewDH_v3]
                  refine (hFlatMapEq _ _ _ ?_).trans (hNewDHEq.trans (hFlatMapEq _ _ _ ?_))
                  · intro s
                    rw [hsMap_v3, hsPostV3ToSMap]
                    cases khTrieGetFast sMap s with
                    | none => rfl
                    | some ns =>
                        dsimp only
                        cases khTrieIsNil (khVec4096Get outFinal s) with
                        | true => rfl
                        | false =>
                            dsimp only
                            refine hFilterMapEq _ _ _ ?_
                            rintro ⟨t, pk⟩; dsimp only
                            rw [htMap_v3, htPostV3ToTMap]
                            cases khTrieGetFast tMap t with
                            | none => rfl
                            | some nt =>
                                dsimp only
                                cases (khUnpackLcQ4 pk).isEmpty <;> rfl
                  · rintro ⟨s, rTrie⟩
                    apply Classical.byContradiction
                    intro hNeOuter
                    have hSep : ∃ v, v = _ ∧ v ≠ _ := ⟨_, rfl, hNeOuter⟩
                    rcases hSep with ⟨vL, hvL, hvR⟩
                    rw [hsPostRefToSMap, htPostRefToTMap] at hvL
                    rw [hGaussSMap] at hvR
                    · rw [hvL] at hvR
                      apply hvR
                      dsimp only
                      cases khTrieGet sMap s with
                      | none => rfl
                      | some ns =>
                          dsimp only
                          refine hFilterMapEq _ _ _ ?_
                          rintro ⟨t, lc⟩; dsimp only
                          apply Classical.byContradiction
                          intro hNeT
                          rw [hGaussTMap] at hNeT
                          · apply hNeT
                            cases khTrieGet tMap t <;> rfl
                          · intro mp lst t'; dsimp only [fT_ref_can]; cases oH1[t']? <;> rfl
                    · intro mp lst s'; dsimp only [fS_ref_can]; cases oH[s']? <;> rfl
                · rw [← hnewOH1_v3]
                  congr 1
                  refine (congrArg Prod.snd (hFoldEq _ _ _ _ ?_)).trans
                    (hOH1RevEq.trans (congrArg Prod.snd (hFoldEq _ _ _ _ ?_)))
                  · rintro ⟨mp, lst⟩ t; dsimp only
                    cases Nat.beq (Nat.land (Nat.shiftRight aliveTMaskF t) 1) 1 <;> cases oH1[t]? <;> rfl
                  · rintro ⟨mp, lst⟩ t
                    cases oH1[t]? <;> rfl
                · refine hFilterMapEq _ _ _ ?_
                  rintro ⟨⟨a, b⟩, lc⟩; dsimp only
                  rw [hGetFast, hGaussTMap]
                  intro mp lst t; dsimp only [fT_ref_can]; cases oH1[t]? <;> rfl
    · dsimp only
      unfold khGaussianEliminateDeg5
      dsimp only
      have hAnyEmp :
          ((khGetObjs T h).isEmpty || (khGetObjs T (h + 1)).isEmpty || (khGetDiff T h).isEmpty) = true := by
        revert hDiffEmpty
        cases (khGetObjs T h).isEmpty <;>
          cases (khGetObjs T (h + 1)).isEmpty <;>
          cases (khGetDiff T h).isEmpty <;> decide
      rw [hAnyEmp]
      simp only [↓reduceIte]
  · dsimp only
    unfold khGaussianEliminateDeg5
    dsimp only
    have hAnyEmp :
        ((khGetObjs T h).isEmpty || (khGetObjs T (h + 1)).isEmpty || (khGetDiff T h).isEmpty) = true := by
      revert hObjEmpty
      cases (khGetObjs T h).isEmpty <;>
        cases (khGetObjs T (h + 1)).isEmpty <;>
        cases (khGetDiff T h).isEmpty <;> decide
    rw [hAnyEmp]
    simp only [↓reduceIte]


theorem kh_scan_fast5_eq_and_valid (crs : List Crossing) (win : Option (ℤ × ℤ)) :
    khScanFast5 crs win = khScanTangle5 crs win ∧
    khValidDiffSrcBool (khScanTangle5 crs win) = true :=
by
  obtain ⟨hTF, hUF⟩ := kh_trie_frac_and_uf_foundations
  obtain ⟨hWfEmpty, hWfAttach, hWfElim, hWfValid⟩ := kh_wf_tangle5_preservation hTF
  have hData : KhFastDataSpec := kh_fast_reify_vec_q4_spec hTF
  have hPrim : KhFastPrimSpec := kh_fast_topo_and_uf_spec hTF hUF hData
  rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, hReifyComp, _, _, hFoldlOpt, _⟩
  have hShallowInj : ∀ x y : KhTangleComplex, khReifyComplexShallow x = some y → y = x := by
    intro x y h
    rw [(hReifyComp x).1] at h
    exact (Option.some.inj h).symm
  have hLazyInj : ∀ x y : KhTangleComplex, khReifyComplexLazy x = some y → y = x := by
    intro x y h
    rw [(hReifyComp x).2] at h
    exact (Option.some.inj h).symm
  have h_elim_list : ∀ (hs : List ℤ) (X : KhTangleComplex),
      WellFormedTangle5 X →
      hs.foldl khFastElimDeg5 X = hs.foldl khGaussianEliminateDeg5 X ∧
      WellFormedTangle5 (hs.foldl khGaussianEliminateDeg5 X) := by
    intro hs
    induction hs with
    | nil =>
        intro X hWfX
        exact ⟨rfl, hWfX⟩
    | cons h hs ih =>
        intro X hWfX
        simp only [List.foldl_cons]
        rw [kh_fast_elim_deg5_eq hTF (kh_fast_reify_vec_q4_spec hTF) hPrim X h hWfX]
        exact ih (khGaussianEliminateDeg5 X h) (hWfElim X h hWfX)
  have h_step : ∀ (T : KhTangleComplex) (c : Crossing) (sw : Option (ℤ × ℤ)),
      WellFormedTangle5 T →
      khFastStep5 T (c, sw) = khAttachAndReduceStep5 T c sw ∧
      WellFormedTangle5 (khAttachAndReduceStep5 T c sw) := by
    intro T c sw hWfT
    let U := khAttachUnreducedStep T c sw
    have hAttachEq : khFastAttachAll5 T c sw = U :=
      kh_fast_attach_all5_eq hTF (kh_fast_reify_vec_q4_spec hTF) hPrim T c sw hWfT
    have hWfU : WellFormedTangle5 U := hWfAttach T c sw hWfT
    have hUnredEq :
        (U.degs.map KhTangleDeg.h).foldl khGaussianEliminateDeg5 U =
          khAttachAndReduceStep5 T c sw := rfl
    obtain ⟨hElimEq, hWfRed⟩ := h_elim_list (U.degs.map KhTangleDeg.h) U hWfU
    rw [hUnredEq] at hElimEq hWfRed
    refine ⟨?_, hWfRed⟩
    dsimp only [khFastStep5]
    rw [hAttachEq, (hReifyComp U).1]
    dsimp only
    rw [(hReifyComp (khFoldlOpt khReifyComplexLazy khFastElimDeg5 U (U.degs.map KhTangleDeg.h))).1]
    dsimp only [Option.getD]
    rw [hFoldlOpt khReifyComplexLazy hLazyInj]
    exact hElimEq
  have h_plan : ∀ (plan : List (Crossing × Option (ℤ × ℤ))) (T : KhTangleComplex),
      WellFormedTangle5 T →
      plan.foldl khFastStep5 T =
        plan.foldl (fun acc (c, w) => khAttachAndReduceStep5 acc c w) T ∧
      WellFormedTangle5 (plan.foldl (fun acc (c, w) => khAttachAndReduceStep5 acc c w) T) := by
    intro plan
    induction plan with
    | nil =>
        intro T hWfT
        exact ⟨rfl, hWfT⟩
    | cons step rest ih =>
        intro T hWfT
        rcases step with ⟨c, sw⟩
        simp only [List.foldl_cons]
        obtain ⟨hStepEq, hStepWf⟩ := h_step T c sw hWfT
        rw [hStepEq]
        exact ih (khAttachAndReduceStep5 T c sw) hStepWf
  obtain ⟨hScanEq, hScanWf⟩ := h_plan (khMakeScanPlan crs win) khEmptyTangle hWfEmpty
  refine ⟨?_, hWfValid _ hScanWf⟩
  unfold khScanFast5 khScanTangle5
  rw [hFoldlOpt khReifyComplexShallow hShallowInj]
  exact hScanEq


theorem nonzero_coh_of_int_witnessLazy (L : KhLazyThreeTerm) (E : KhClosedThreeTerm)
    (scale : ℕ) (xWords : List ℕ) (w1 w2 pivCol : ℕ)
    (hMatch : KhLazyMatches L E)
    (hOk : khCheckIntCohWitnessLazy L scale xWords w1 w2 pivCol = true) :
    KhThreeTermNonzeroCoh E :=
by
  have h_intEq : ∀ a b : ℤ, khIntEq a b = true ↔ a = b := by
    intro a b
    unfold khIntEq
    constructor
    · intro h
      cases hab : a - b with
      | ofNat n =>
          cases n with
          | zero =>
              change a - b = 0 at hab
              omega
          | succ n =>
              rw [hab] at h
              cases h
      | negSucc n =>
          rw [hab] at h
          cases h
    · rintro rfl
      rw [sub_self]
      rfl
  have h_rat_one : khFracToRat khFracOne = 1 := by
    norm_num [khFracToRat, khFracOne]
  have h_rat_negOne : khFracToRat khFracNegOne = -1 := by
    norm_num [khFracToRat, khFracNegOne]

  have h_rnat : ∀ n m : ℕ, khReifyNat n = some m → m = n := by
    have h_nibble : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
      intro b hb
      interval_cases b <;> rfl
    have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
      intro n
      change n &&& (2 ^ 4 - 1) < 16
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt n (by decide)
    have h_lor_sh : ∀ n : ℕ, Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
      intro n
      apply Nat.eq_of_testBit_eq
      intro i
      change (((n >>> 4) <<< 4) ||| (n &&& 15)).testBit i = n.testBit i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
      by_cases hi : 4 ≤ i
      · have h15 : (15 : ℕ).testBit i = false := by
          apply Nat.testBit_lt_two_pow
          calc (15 : ℕ) < 2 ^ 4 := by decide
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
        simp [hi, h15, Nat.testBit_shiftRight, Nat.add_sub_cancel' hi]
      · have hi4 : i < 4 := by omega
        have h15 : (15 : ℕ).testBit i = true := by
          interval_cases i <;> decide
        simp [hi, h15]
    have h_hex : ∀ (fuel n m : ℕ), khEvalNatHexFast fuel n = some m → m = n := by
      intro fuel
      induction fuel with
      | zero =>
          intro n m h
          exact (Option.some.inj h).symm
      | succ fuel ih =>
          intro n m h
          unfold khEvalNatHexFast at h
          cases h16 : Nat.ble 16 n with
          | false =>
              rw [h16] at h
              have hm := Option.some.inj h
              have hn : n < 16 := by
                rw [Bool.eq_false_iff, Ne, Nat.ble_eq] at h16
                omega
              rw [← hm, h_nibble n hn]
          | true =>
              rw [h16] at h
              dsimp only at h
              cases hrec : khEvalNatHexFast fuel (Nat.shiftRight n 4) with
              | none => rw [hrec] at h; cases h
              | some hi =>
                  rw [hrec] at h
                  have hm := Option.some.inj h
                  have hhi : hi = Nat.shiftRight n 4 := ih _ _ hrec
                  rw [← hm, hhi, h_nibble (Nat.land n 15) (h_land15 n), h_lor_sh n]
    intro n m h
    unfold khReifyNat at h
    cases h16 : Nat.ble 16 n with
    | false =>
        rw [h16] at h
        have hm := Option.some.inj h
        have hn : n < 16 := by
          rw [Bool.eq_false_iff, Ne, Nat.ble_eq] at h16
          omega
        rw [← hm, h_nibble n hn]
    | true =>
        rw [h16] at h
        exact h_hex 8 n m h

  have h_pingNat : ∀ n m : ℕ, khPingBigNat n = some m → m = n := by
    intro n m h
    unfold khPingBigNat at h
    cases hb : Nat.ble 0 n with
    | false => rw [hb] at h; cases h
    | true => rw [hb] at h; exact (Option.some.inj h).symm

  have h_pingInt : ∀ z z' : ℤ, khPingBigInt z = some z' → z' = z := by
    intro z z' h
    cases z with
    | ofNat n =>
        simp only [khPingBigInt] at h
        cases hn : khPingBigNat n with
        | none => rw [hn] at h; cases h
        | some n' =>
            rw [hn] at h
            have hz := Option.some.inj h
            rw [← hz, h_pingNat n n' hn]
    | negSucc n =>
        simp only [khPingBigInt] at h
        cases hn : khPingBigNat n with
        | none => rw [hn] at h; cases h
        | some n' =>
            rw [hn] at h
            have hz := Option.some.inj h
            rw [← hz, h_pingNat n n' hn]

  have h_foldlOpt : ∀ {α β : Type} (rf : α → Option α),
      (∀ a a', rf a = some a' → a' = a) →
      ∀ (f : α → β → α) (init : α) (xs : List β),
      khFoldlOpt rf f init xs = xs.foldl f init := by
    intro α β rf hrf f init xs
    have h_go : ∀ (bs : List β) (acc : α),
        khFoldlOptGo rf f acc bs = bs.foldl f acc := by
      intro bs
      induction bs with
      | nil => intro acc; rfl
      | cons b bs ih =>
          intro acc
          simp only [khFoldlOptGo]
          cases hstep : rf (f acc b) with
          | none => rfl
          | some acc' =>
              dsimp only
              rw [hrf _ _ hstep, ih]
              rfl
    cases xs with
    | nil =>
        simp only [khFoldlOpt]
        cases h0 : rf init with
        | none => rfl
        | some a => exact hrf init a h0
    | cons x xs =>
        simp only [khFoldlOpt]
        cases h0 : rf init with
        | none => rfl
        | some init' =>
            dsimp only
            rw [hrf init init' h0]
            exact h_go (x :: xs) init

  have h_rangeOffset : ∀ lo len : ℕ,
      khRangeOffset lo len = (List.range len).map (fun d => lo + d) := by
    have h_aux : ∀ (k lo : ℕ) (acc : List ℕ),
        khRangeOffsetAux k (lo + k) acc = (List.range k).map (fun d => lo + d) ++ acc := by
      intro k
      induction k with
      | zero =>
          intro lo acc
          simp [khRangeOffsetAux]
      | succ k ih =>
          intro lo acc
          unfold khRangeOffsetAux
          have hprev : Nat.sub (lo + (k + 1)) 1 = lo + k := by
            change lo + (k + 1) - 1 = lo + k
            omega
          rw [hprev]
          dsimp only
          cases hr : khReifyNat (lo + k) with
          | none =>
              dsimp only
              rw [ih lo ((lo + k) :: acc), List.range_succ, List.map_append,
                  List.map_singleton, List.append_assoc]
              rfl
          | some p' =>
              dsimp only
              rw [h_rnat (lo + k) p' hr, ih lo ((lo + k) :: acc), List.range_succ,
                  List.map_append, List.map_singleton, List.append_assoc]
              rfl
    intro lo len
    unfold khRangeOffset
    change khRangeOffsetAux len (lo + len) [] = _
    rw [h_aux len lo [], List.append_nil]

  rcases hMatch with ⟨hn0, hn1, hn2, hInRows, hOutRows⟩
  have hOk' :
      (khCheckIntCohDualPart L scale (khDecodeXVecWords L.n1 xWords) w1 w2 pivCol &&
       (List.range ((L.n2 + 3299) / 3300)).all (fun s =>
         khCheckIntCohOutSlice L (khDecodeXVecWords L.n1 xWords) (s * 3300)
           (min 3300 (L.n2 - s * 3300)))) = true := hOk
  generalize hxVec : khDecodeXVecWords L.n1 xWords = xVec at hOk'
  clear hxVec
  let xLookup : ℕ → ℤ := khVec65536Get xVec
  obtain ⟨hDual, hSlices⟩ := (Bool.and_eq_true _ _).mp hOk'

  have h_fracEq : ∀ f g : KhFrac, khFracEqBool f g = true → f = g := by
    rintro ⟨p1, a1, b1⟩ ⟨p2, a2, b2⟩ h
    unfold khFracEqBool at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨⟨hp, rfl⟩, rfl⟩
    have hp_eq : p1 = p2 := by
      cases p1 <;> cases p2 <;> revert hp <;> decide
    subst hp_eq
    rfl

  unfold khCheckIntCohDualPart at hDual
  change (Nat.ble 1 scale && Nat.ble L.n1 65536 &&
    Nat.ble (w1 + 1) L.n1 && Nat.ble (w2 + 1) L.n1 &&
    !Nat.beq w1 w2 && Nat.ble (pivCol + 1) L.n0 &&
    (match L.evalInRows [w1, w2] with
     | [[(c1, f1)], [(c2, f2)]] =>
         Nat.beq c1 pivCol && khFracEqBool f1 khFracOne &&
         Nat.beq c2 pivCol && khFracEqBool f2 khFracNegOne
     | _ => false) &&
    !khIntEq (xLookup w1 + xLookup w2) 0) = true at hDual
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hDual
  rcases hDual with ⟨⟨⟨⟨⟨⟨⟨hScale, _⟩, hw1L⟩, hw2L⟩, _⟩, hpivL⟩, hMatchIn⟩, hSumFalse⟩

  have hScaleQ : (scale : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw1 : w1 < E.n1 := by omega
  have hw2 : w2 < E.n1 := by omega
  have hpiv : pivCol < E.n0 := by omega
  have hSumInt : xLookup w1 + xLookup w2 ≠ 0 := by
    intro h0
    have ht : khIntEq (xLookup w1 + xLookup w2) 0 = true := (h_intEq _ _).mpr h0
    rw [hSumFalse] at ht
    cases ht

  have hInEval : L.evalInRows [w1, w2] =
      [(khTrieGet E.dInByTgt w1).getD [], (khTrieGet E.dInByTgt w2).getD []] := by
    apply hInRows [w1, w2]
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> assumption
  rw [hInEval] at hMatchIn

  have hInPair :
      (khTrieGet E.dInByTgt w1).getD [] = [(pivCol, khFracOne)] ∧
      (khTrieGet E.dInByTgt w2).getD [] = [(pivCol, khFracNegOne)] := by
    cases hr1 : (khTrieGet E.dInByTgt w1).getD [] with
    | nil => rw [hr1] at hMatchIn; cases hMatchIn
    | cons p1 rest1 =>
        rcases p1 with ⟨c1, f1⟩
        cases rest1 with
        | cons _ _ => rw [hr1] at hMatchIn; cases hMatchIn
        | nil =>
            cases hr2 : (khTrieGet E.dInByTgt w2).getD [] with
            | nil => rw [hr1, hr2] at hMatchIn; cases hMatchIn
            | cons p2 rest2 =>
                rcases p2 with ⟨c2, f2⟩
                cases rest2 with
                | cons _ _ => rw [hr1, hr2] at hMatchIn; cases hMatchIn
                | nil =>
                    rw [hr1, hr2] at hMatchIn
                    dsimp only at hMatchIn
                    simp only [Bool.and_eq_true, Nat.beq_eq] at hMatchIn
                    rcases hMatchIn with ⟨⟨⟨rfl, hf1⟩, rfl⟩, hf2⟩
                    rw [h_fracEq _ _ hf1, h_fracEq _ _ hf2]
                    exact ⟨rfl, rfl⟩
  obtain ⟨hIn_w1, hIn_w2⟩ := hInPair

  let x : Fin E.n1 → ℚ := fun j => (xLookup j.val : ℚ) / (scale : ℚ)

  have h_scaleFrac : ∀ c : KhFrac, (c.2.2 = 1 ∨ c.2.2 = 2) →
      khFracToRat c = (khScaleFracInt c : ℚ) / 2 := by
    rintro ⟨pos, cn, cd⟩ hcd
    rcases hcd with rfl | rfl
    · cases pos
      · unfold khFracToRat khScaleFracInt
        change -((cn : ℚ) / (1 : ℚ)) = (-(Int.ofNat (2 * cn)) : ℤ) / (2 : ℚ)
        rw [Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
        ring
      · unfold khFracToRat khScaleFracInt
        change (cn : ℚ) / (1 : ℚ) = ((Int.ofNat (2 * cn) : ℤ) : ℚ) / (2 : ℚ)
        rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
        ring
    · cases pos
      · unfold khFracToRat khScaleFracInt
        change -((cn : ℚ) / (2 : ℚ)) = (-(Int.ofNat cn) : ℤ) / (2 : ℚ)
        rw [Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
        ring
      · unfold khFracToRat khScaleFracInt
        change (cn : ℚ) / (2 : ℚ) = ((Int.ofNat cn : ℤ) : ℚ) / (2 : ℚ)
        rw [Int.ofNat_eq_natCast, Int.cast_natCast]

  let step : ℤ → ℕ × KhFrac → ℤ := fun acc p =>
    match p with
    | (j, c) =>
        match Nat.ble (j + 1) L.n1 with
        | true => acc + khScaleFracInt c * xLookup j
        | false => acc
  let term : ℕ × KhFrac → ℤ := fun p =>
    match p with
    | (j, c) =>
        match Nat.ble (j + 1) L.n1 with
        | true => khScaleFracInt c * xLookup j
        | false => 0

  have h_step_eq : ∀ (acc : ℤ) (p : ℕ × KhFrac), step acc p = acc + term p := by
    intro acc p
    rcases p with ⟨j, c⟩
    dsimp only [step, term]
    cases Nat.ble (j + 1) L.n1 <;> simp

  have h_foldl_sum : ∀ (r : List (ℕ × KhFrac)) (acc : ℤ),
      r.foldl step acc = acc + (r.map term).sum := by
    intro r
    induction r with
    | nil => intro acc; simp
    | cons p ps ih =>
        intro acc
        rw [List.foldl_cons, ih (step acc p), h_step_eq acc p, List.map_cons, List.sum_cons]
        ring

  have h_cocycle : khEvalTrieMat E.n1 E.n2 E.dOutByTgt x = 0 := by
    ext k
    simp only [Pi.zero_apply]
    have hk : k.val < E.n2 := k.isLt
    have hkL : k.val < L.n2 := by omega
    let s := k.val / 3300
    let lo := s * 3300
    let len := min 3300 (L.n2 - lo)
    let d := k.val % 3300
    have hs : s < (L.n2 + 3299) / 3300 := by omega
    have hd : d < len := by omega
    have hlod : lo + d = k.val := by omega
    have hRangeBounds : ∀ m ∈ khRangeOffset lo len, m < E.n2 := by
      intro m hm
      rw [h_rangeOffset] at hm
      rw [List.mem_map] at hm
      obtain ⟨u, hu, rfl⟩ := hm
      have hu_lt : u < len := List.mem_range.mp hu
      omega
    have hSliceOk : khCheckIntCohOutSlice L xVec lo len = true :=
      List.all_eq_true.mp hSlices s (List.mem_range.mpr hs)
    unfold khCheckIntCohOutSlice at hSliceOk
    dsimp only at hSliceOk
    obtain ⟨_, hRowsAll⟩ := (Bool.and_eq_true _ _).mp hSliceOk
    rw [hOutRows (khRangeOffset lo len) hRangeBounds, h_rangeOffset] at hRowsAll
    let r_k := (khTrieGet E.dOutByTgt k.val).getD []
    have hr_mem : r_k ∈ ((List.range len).map (fun u => lo + u)).map
        (fun m => (khTrieGet E.dOutByTgt m).getD []) := by
      have hk_mem : k.val ∈ (List.range len).map (fun u => lo + u) := by
        rw [← hlod]
        exact List.mem_map_of_mem (List.mem_range.mpr hd)
      exact List.mem_map_of_mem hk_mem
    have hr_ok := List.all_eq_true.mp hRowsAll r_k hr_mem
    obtain ⟨hr_den_all, hr_dot⟩ := (Bool.and_eq_true _ _).mp hr_ok
    have hr_den : ∀ p ∈ r_k, p.2.2.2 = 1 ∨ p.2.2.2 = 2 := by
      intro p hp
      have hp_ok := List.all_eq_true.mp hr_den_all p hp
      rcases p with ⟨j, pos, cn, cd⟩
      dsimp only at hp_ok
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hp_ok
      exact hp_ok.2
    change khIntEq (khFoldlOpt khPingBigInt step 0 r_k) 0 = true at hr_dot
    rw [h_foldlOpt khPingBigInt h_pingInt step 0 r_k, h_foldl_sum r_k 0, zero_add] at hr_dot
    have h_sum_int : (r_k.map term).sum = 0 := (h_intEq _ _).mp hr_dot

    unfold khEvalTrieMat
    change (r_k.map (fun (j, c) => if h : j < E.n1 then khFracToRat c * x ⟨j, h⟩ else 0)).sum = 0
    let invScale : ℚ := (2 : ℚ)⁻¹ * (scale : ℚ)⁻¹
    have h_entry_eq : ∀ p ∈ r_k,
        (match p with | (j, c) => if h : j < E.n1 then khFracToRat c * x ⟨j, h⟩ else 0) =
        invScale * (term p : ℚ) := by
      rintro ⟨j, c⟩ hp
      by_cases hj : j < E.n1
      · have hble : Nat.ble (j + 1) L.n1 = true := by
          rw [Nat.ble_eq]
          omega
        simp only [hj, ↓reduceDIte, term, hble, x, invScale]
        rw [h_scaleFrac c (hr_den (j, c) hp), Int.cast_mul]
        ring
      · have hble : Nat.ble (j + 1) L.n1 = false := by
          rw [Bool.eq_false_iff, Ne, Nat.ble_eq]
          omega
        simp only [hj, ↓reduceDIte, term, hble, Int.cast_zero, mul_zero]
    have h_map : List.map (fun a => (term a : ℚ)) r_k = List.map Int.cast (List.map term r_k) := by
      rw [List.map_map]
      rfl
    rw [List.map_congr_left h_entry_eq, List.sum_map_mul_left, h_map,
        ← Int.cast_list_sum, h_sum_int, Int.cast_zero, mul_zero]

  have h_not_cob : ¬ ∃ y : Fin E.n0 → ℚ, khEvalTrieMat E.n0 E.n1 E.dInByTgt y = x := by
    rintro ⟨y, hy⟩
    have hy1 : x ⟨w1, hw1⟩ = y ⟨pivCol, hpiv⟩ := by
      have h1 := (congr_fun hy ⟨w1, hw1⟩).symm
      unfold khEvalTrieMat at h1
      dsimp only at h1
      simp only [hIn_w1, List.map_singleton, List.sum_singleton, hpiv, ↓reduceDIte, h_rat_one, one_mul] at h1
      exact h1
    have hy2 : x ⟨w2, hw2⟩ = -y ⟨pivCol, hpiv⟩ := by
      have h2 := (congr_fun hy ⟨w2, hw2⟩).symm
      unfold khEvalTrieMat at h2
      dsimp only at h2
      simp only [hIn_w2, List.map_singleton, List.sum_singleton, hpiv, ↓reduceDIte, h_rat_negOne, neg_one_mul] at h2
      exact h2
    have h_sum_zero : x ⟨w1, hw1⟩ + x ⟨w2, hw2⟩ = 0 := by linarith
    have h_sum_val : x ⟨w1, hw1⟩ + x ⟨w2, hw2⟩ =
        ((xLookup w1 + xLookup w2 : ℤ) : ℚ) / (scale : ℚ) := by
      simp only [x]
      rw [← add_div, Int.cast_add]
    have h_sum_nz : x ⟨w1, hw1⟩ + x ⟨w2, hw2⟩ ≠ 0 := by
      rw [h_sum_val]
      exact div_ne_zero (Int.cast_ne_zero.mpr hSumInt) hScaleQ
    exact h_sum_nz h_sum_zero

  exact ⟨x, h_cocycle, h_not_cob⟩

