import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

def khPackComposeItems : List (ℕ × ℕ) → ℕ → ℕ → Option (ℕ × ℕ)
  | [], w, tot =>
      match khPingBigNat w, khReifyNat tot with
      | some w', some t' => some (w', t')
      | _, _ => none
  | (m, wt) :: rest, w, tot =>
      match Nat.beq wt 0 with
      | true => khPackComposeItems rest w tot
      | false =>
          match Nat.ble 64 m with
          | true => none
          | false =>
              let tot' := Nat.add tot wt
              match Nat.ble tot' 64 with
              | false => none
              | true =>
                  let w' := Nat.add w (Nat.shiftLeft wt (Nat.shiftLeft m 4))
                  match khPingBigNat w', khReifyNat tot' with
                  | some wFin, some tFin => khPackComposeItems rest wFin tFin
                  | _, _ => none


def khInternElimPair (oH oH1 : List (KhMatching × ℤ)) :
    Option (ℕ × KhVec256 KhMatching × KhVec4096 (ℕ × ℤ) × KhVec4096 (ℕ × ℤ)) :=
  let rfBkt := khReifyHead (khReifyPair khReifyMatching khReifyNat)
  let rec loop1 : ℕ → List (KhMatching × ℤ) → ℕ → KhVec256 KhMatching →
      KhNatTrie (List (KhMatching × ℕ)) → KhVec4096 (ℕ × ℤ) →
      Option (ℕ × KhVec256 KhMatching × KhNatTrie (List (KhMatching × ℕ)) × KhVec4096 (ℕ × ℤ))
    | _, [], cnt, mV, hT, idV => some (cnt, mV, hT, idV)
    | idx, (M, q) :: rest, cnt, mV, hT, idV =>
        let hk := khHashMatchingAux M 7
        let bkt := (khTrieGetFast hT hk).getD []
        match bkt.find? (fun p => khMatchingEq M p.1) with
        | some (_, mid) =>
            match khVec4096SetOpt (khReifyPair khReifyNat khReifyInt) idV idx (mid, q),
                  khReifyNat (Nat.add idx 1) with
            | some idV', some idx' => loop1 idx' rest cnt mV hT idV'
            | _, _ => none
        | none =>
            match Nat.ble 256 cnt with
            | true => none
            | false =>
                match khVec256SetOpt khReifyMatching mV cnt M,
                      khStrictSetForceOpt rfBkt hT hk (some ((M, cnt) :: bkt)),
                      khVec4096SetOpt (khReifyPair khReifyNat khReifyInt) idV idx (cnt, q),
                      khReifyNat (Nat.add idx 1),
                      khReifyNat (Nat.add cnt 1) with
                | some mV', some hT', some idV', some idx', some cnt' =>
                    loop1 idx' rest cnt' mV' hT' idV'
                | _, _, _, _, _ => none
  match loop1 0 oH 0 (khVec256Const []) .empty (khVec4096Const (0, 0)) with
  | none => none
  | some (cnt1, mV1, hT1, idHVec) =>
      match loop1 0 oH1 cnt1 mV1 hT1 (khVec4096Const (1, 0)) with
      | none => none
      | some (cnt2, mV2, _, idH1Vec) => some (cnt2, mV2, idHVec, idH1Vec)


def khBitSet (mask i : ℕ) : ℕ :=
  Nat.lor mask (Nat.shiftLeft 1 i)


def khBitClear (mask i : ℕ) : ℕ :=
  match Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 with
  | true => Nat.sub mask (Nat.shiftLeft 1 i)
  | false => mask


def khExtractColMaskTrie : ℕ → ℕ → KhVec4096 (KhNatTrie ℕ) → ℕ → KhNatTrie ℕ → KhNatTrie ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, cm, outPk, t0, acc =>
      match Nat.beq cm 0 with
      | true => acc
      | false =>
          let s := khCtzBin 12 cm 0
          let cmNext := Nat.sub cm (Nat.shiftLeft 1 s)
          let pk := (khTrieGetFast (khVec4096Get outPk s) t0).getD khZeroLc64
          match khPingBigNat cmNext, khStrictSetForceOpt khPingBigNat acc s (some pk) with
          | some cm', some acc' => khExtractColMaskTrie fuel cm' outPk t0 acc'
          | _, _ => acc


def khInsertGammaGroup (midT gPk t : ℕ) :
    List (ℕ × ℕ × List ℕ) → List (ℕ × ℕ × List ℕ)
  | [] => [(midT, gPk, [t])]
  | (m, pk, ts) :: rest =>
      match Nat.beq midT m && Nat.beq gPk pk with
      | true => (m, pk, t :: ts) :: rest
      | false => (m, pk, ts) :: khInsertGammaGroup midT gPk t rest


def khDivNegPf4Aux (pfPos : Bool) (magPf : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _, acc => khPingBigNat acc
  | fuel + 1, df, cur, m, acc =>
      match Nat.beq df 0 with
      | true => khPingBigNat acc
      | false =>
          match Nat.beq (Nat.land df 65535) 0 with
          | true =>
              match khPingBigNat (Nat.shiftRight df 16), khPingBigNat (Nat.shiftRight cur 16), khReifyNat (Nat.add m 1) with
              | some df', some cur', some m' => khDivNegPf4Aux pfPos magPf fuel df' cur' m' acc
              | _, _, _ => none
          | false =>
              let lane := Nat.land cur 65535
              match (match Nat.ble 32768 lane with
                     | true => (true, Nat.sub lane 32768)
                     | false => (false, Nat.sub 32768 lane)) with
              | (valPos, mag16) =>
                  match Nat.beq mag16 0 with
                  | true =>
                      match khPingBigNat (Nat.shiftRight df 16), khPingBigNat (Nat.shiftRight cur 16), khReifyNat (Nat.add m 1) with
                      | some df', some cur', some m' => khDivNegPf4Aux pfPos magPf fuel df' cur' m' acc
                      | _, _, _ => none
                  | false =>
                      match Nat.beq (Nat.mod mag16 magPf) 0 with
                      | false => none
                      | true =>
                          let qMag := Nat.div mag16 magPf
                          let deltaPos := !khBoolEq valPos pfPos
                          let okMag := match deltaPos with | true => Nat.ble qMag 127 | false => Nat.ble qMag 128
                          match okMag with
                          | false => none
                          | true =>
                              let sh := Nat.shiftLeft m 4
                              let acc' :=
                                match deltaPos with
                                | true => Nat.add acc (Nat.shiftLeft qMag sh)
                                | false => Nat.sub acc (Nat.shiftLeft qMag sh)
                              match khPingBigNat acc', khPingBigNat (Nat.shiftRight df 16), khPingBigNat (Nat.shiftRight cur 16), khReifyNat (Nat.add m 1) with
                              | some a', some df', some cur', some m' => khDivNegPf4Aux pfPos magPf fuel df' cur' m' a'
                              | _, _, _, _ => none


abbrev KhFastTopoCache := KhNatTrie (Option (List KhCompSurfDesc))

abbrev KhFastValCache := KhNatTrie (KhNatTrie (ℕ × ℕ))

def khPickFromFastV3 (aliveAndPivMask : ℕ) (rowDeg colDeg : KhVec4096 ℕ)
    (pivRow : KhVec4096 (KhNatTrie ℤ)) :
    List ℕ → Option (ℕ × ℕ × ℕ × ℤ) → List ℕ → (Option (ℕ × ℕ × ℕ × ℤ) × List ℕ)
  | [], best, rem => (best, rem)
  | s :: rest, best, rem =>
      match Nat.beq (Nat.land (Nat.shiftRight aliveAndPivMask s) 1) 1 with
      | false => khPickFromFastV3 aliveAndPivMask rowDeg colDeg pivRow rest best rem
      | true =>
          let prList := khTrieToList (khVec4096Get pivRow s)
          let degS := khVec4096Get rowDeg s
          let rowBest : Option (ℕ × ℕ × ℕ × ℤ) :=
            prList.foldl (fun bAcc p =>
              match p with
              | (t, pf4) =>
                  let colLen := khVec4096Get colDeg t
                  let cost := Nat.mul degS colLen
                  match bAcc with
                  | none => some (cost, s, t, pf4)
                  | some (cOld, _, _, _) =>
                      match Nat.ble (Nat.add cost 1) cOld with
                      | true => some (cost, s, t, pf4)
                      | false => bAcc) none
          match rowBest with
          | none => khPickFromFastV3 aliveAndPivMask rowDeg colDeg pivRow rest best rem
          | some (cost, _, t, pf4) =>
              match Nat.ble cost 1 with
              | true => (some (cost, s, t, pf4), rest ++ rem)
              | false =>
                  match best with
                  | none => khPickFromFastV3 aliveAndPivMask rowDeg colDeg pivRow rest rowBest (s :: rem)
                  | some (cBest, _, _, _) =>
                      match Nat.ble (Nat.add cost 1) cBest with
                      | true => khPickFromFastV3 aliveAndPivMask rowDeg colDeg pivRow rest rowBest (s :: rem)
                      | false => khPickFromFastV3 aliveAndPivMask rowDeg colDeg pivRow rest best (s :: rem)


def khElimLoopFastV3 (nS : ℕ) (sTrieOrder : List ℕ)
    (mVec : KhVec256 KhMatching) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ)) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    KhVec4096 ℕ → KhVec4096 ℕ → KhVec4096 (KhNatTrie ℤ) →
    KhVec4096 (KhNatTrie ℕ) → KhVec4096 ℕ →
    KhFastTopoCache → KhFastValCache →
    Option (ℕ × ℕ × ℕ × KhVec4096 (KhNatTrie ℕ))
  | 0, _, pivCnt, aliveSMask, aliveTMask, _, _, _, _, _, outPk, _, _, _ =>
      some (pivCnt, aliveSMask, aliveTMask, outPk)
  | fuel + 1, candS, pivCnt, aliveSMask, aliveTMask, rowNeMask, hasPivMask,
    rowDeg, colDeg, pivRow, outPk, colMask, tCache, vCache =>
      let cands :=
        match candS.isEmpty with
        | true => sTrieOrder.filter (fun s => Nat.beq (Nat.land (Nat.shiftRight rowNeMask s) 1) 1)
        | false => candS
      match khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow cands none [] with
      | (none, _) =>
          match candS.isEmpty with
          | true => some (pivCnt, aliveSMask, aliveTMask, outPk)
          | false =>
              khElimLoopFastV3 nS sTrieOrder mVec idHVec idH1Vec fuel []
                pivCnt aliveSMask aliveTMask rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask tCache vCache
      | (some (_, s0, t0, pf4), nextCands) =>
          let magPf := pf4.natAbs
          match Nat.beq magPf 0 with
          | true => none
          | false =>
              let pfPos := khIntNonneg pf4
              let midPiv := (khVec4096Get idHVec s0).1
              let mPiv := khVec256Get mVec midPiv
              let rowS0 := khTrieToList (khVec4096Get outPk s0)
              let colT0Trie := khExtractColMaskTrie nS (khVec4096Get colMask t0) outPk t0 .empty
              let colT0 := khTrieToList colT0Trie
              let gammas := rowS0.filter (fun p => !Nat.beq p.1 t0)
              let deltas := colT0.filter (fun p => !Nat.beq p.1 s0)
              match khReifyNat (Nat.add pivCnt 1),
                    khPingBigNat (khBitClear aliveSMask s0),
                    khPingBigNat (khBitClear aliveTMask t0),
                    khPingBigNat (khBitClear rowNeMask s0),
                    khPingBigNat (khBitClear hasPivMask s0),
                    khVec4096SetOpt khReifyTrie outPk s0 .empty,
                    khVec4096SetOpt khReifyTrie pivRow s0 .empty,
                    khVec4096SetOpt khReifyNat rowDeg s0 0,
                    khVec4096SetOpt khPingBigNat colMask t0 0,
                    khVec4096SetOpt khReifyNat colDeg t0 0 with
              | some pivCnt', some aliveS1, some aliveT1, some rowNe1, some hasPiv1,
                some outPk1, some pivRow1, some rowDeg1, some colMask0, some colDeg0 =>
                  let rec clearGammas : List (ℕ × ℕ) → KhVec4096 ℕ → KhVec4096 ℕ →
                      Option (KhVec4096 ℕ × KhVec4096 ℕ)
                    | [], cmV, cdV => some (cmV, cdV)
                    | (t, _) :: gs, cmV, cdV =>
                        let cmOld := khVec4096Get cmV t
                        match Nat.beq (Nat.land (Nat.shiftRight cmOld s0) 1) 1 with
                        | false => clearGammas gs cmV cdV
                        | true =>
                            let cmNew := Nat.sub cmOld (Nat.shiftLeft 1 s0)
                            let cdNew := Nat.sub (khVec4096Get cdV t) 1
                            match khVec4096SetOpt khPingBigNat cmV t cmNew,
                                  khVec4096SetOpt khReifyNat cdV t cdNew with
                            | some cmV', some cdV' => clearGammas gs cmV' cdV'
                            | _, _ => none
                  match clearGammas gammas colMask0 colDeg0 with
                  | none => none
                  | some (colMask1, colDeg1) =>
                      let rec clearDeltas : List (ℕ × ℕ) →
                          KhVec4096 (KhNatTrie ℕ) → KhVec4096 (KhNatTrie ℤ) → KhVec4096 ℕ → ℕ → ℕ →
                          Option (KhVec4096 (KhNatTrie ℕ) × KhVec4096 (KhNatTrie ℤ) × KhVec4096 ℕ × ℕ × ℕ)
                        | [], oV, prV, rdV, rneM, hpM => some (oV, prV, rdV, rneM, hpM)
                        | (s, _) :: ds, oV, prV, rdV, rneM, hpM =>
                            let rTr := khVec4096Get oV s
                            match (khTrieGetFast rTr t0).isSome with
                            | false => clearDeltas ds oV prV rdV rneM hpM
                            | true =>
                                let rdNew := Nat.sub (khVec4096Get rdV s) 1
                                let rneNext := match Nat.beq rdNew 0 with | true => khBitClear rneM s | false => rneM
                                let prTr := khVec4096Get prV s
                                match khStrictSetForceOpt khPingBigNat rTr t0 none,
                                      khStrictSetForceOpt khReifyInt prTr t0 none with
                                | some rTr', some prTr' =>
                                    let hpNext := match khTrieIsNil prTr' with | true => khBitClear hpM s | false => hpM
                                    match khVec4096SetOpt khReifyTrie oV s rTr',
                                          khVec4096SetOpt khReifyTrie prV s prTr',
                                          khVec4096SetOpt khReifyNat rdV s rdNew,
                                          khPingBigNat rneNext, khPingBigNat hpNext with
                                    | some oV', some prV', some rdV', some rneM', some hpM' =>
                                        clearDeltas ds oV' prV' rdV' rneM' hpM'
                                    | _, _, _, _, _ => none
                                | _, _ => none
                      match clearDeltas deltas outPk1 pivRow1 rowDeg1 rowNe1 hasPiv1 with
                      | none => none
                      | some (outPk2, pivRow2, rowDeg2, rowNe2, hasPiv2) =>
                          match deltas.isEmpty || gammas.isEmpty with
                          | true =>
                              let touchedS := khFoldlOpt (khReifyHead khReifyNat) (fun tS p => p.1 :: tS) nextCands deltas
                              khElimLoopFastV3 nS sTrieOrder mVec idHVec idH1Vec fuel touchedS
                                pivCnt' aliveS1 aliveT1 rowNe2 hasPiv2
                                rowDeg2 colDeg1 pivRow2 outPk2 colMask1 tCache vCache
                          | false =>
                              let rfUg := khReifyList (khReifyPair khReifyNat (khReifyPair khPingBigNat khForceListNatSpine))
                              let ugRaw := khFoldlOpt rfUg (fun acc p =>
                                match p with
                                | (t, gPk) =>
                                    let midT := (khVec4096Get idH1Vec t).1
                                    khInsertGammaGroup midT gPk t acc) [] gammas
                              let ugList : List (ℕ × List (ℕ × ℤ) × List ℕ) :=
                                ugRaw.map (fun g =>
                                  match g with
                                  | (midT, gPk, ts) => (midT, khExtractLanes gPk, ts))
                              let rec extractDeltas : List (ℕ × ℕ) → ℕ → KhVec256 ℕ →
                                  List (ℕ × ℕ × List (ℕ × ℤ)) →
                                  Option (ℕ × KhVec256 ℕ × List (ℕ × ℕ × List (ℕ × ℤ)))
                                | [], msM, m01V, acc => some (msM, m01V, acc.reverse)
                                | (s, dPk) :: rest, msM, m01V, acc =>
                                    let msId := (khVec4096Get idHVec s).1
                                    let lanes := khExtractLanes dPk
                                    let curM01 := khVec256Get m01V msId
                                    let nextM01 := khFoldlOpt khPingBigNat (fun mAcc lp => Nat.lor mAcc (Nat.shiftLeft 1 lp.1)) curM01 lanes
                                    let msNext := Nat.lor msM (Nat.shiftLeft 1 msId)
                                    match khPingBigNat msNext, khVec256SetOpt khPingBigNat m01V msId nextM01 with
                                    | some msM', some m01V' =>
                                        extractDeltas rest msM' m01V' ((s, msId, lanes) :: acc)
                                    | _, _ => none
                              match extractDeltas deltas 0 (khVec256Const 0) [] with
                              | none => none
                              | some (activeMsMask, activeM01ByMs, dExtracted) =>
                                  let rec buildGOpMs : ℕ → ℕ →
                                      KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)) →
                                      KhFastTopoCache → KhFastValCache →
                                      Option (KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)) × KhFastTopoCache × KhFastValCache)
                                    | 0, _, gOpV, tC, vC => some (gOpV, tC, vC)
                                    | mRem + 1, msMask, gOpV, tC, vC =>
                                        match Nat.beq msMask 0 with
                                        | true => some (gOpV, tC, vC)
                                        | false =>
                                            let msId := khCtzBin 8 msMask 0
                                            let msMaskNext := Nat.sub msMask (Nat.shiftLeft 1 msId)
                                            match khPingBigNat msMaskNext with
                                            | none => none
                                            | some msMask' =>
                                                let mS := khVec256Get mVec msId
                                                let m01MaskInit := khVec256Get activeM01ByMs msId
                                                let rec ugLoop : List (ℕ × List (ℕ × ℤ) × List ℕ) →
                                                    List (List (ℕ × ℕ × ℕ) × List ℕ) →
                                                    KhFastTopoCache → KhFastValCache →
                                                    Option (List (List (ℕ × ℕ × ℕ) × List ℕ) × KhFastTopoCache × KhFastValCache)
                                                  | [], gAcc, tCu, vCu => some (gAcc, tCu, vCu)
                                                  | (mtId, gLanes, tList) :: ugRest, gAcc, tCu, vCu =>
                                                      let triK := Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv 8) mtId)
                                                      let tpStepOpt : Option (Option (List KhCompSurfDesc) × KhFastTopoCache) :=
                                                        match khTrieGetFast tCu triK with
                                                        | some tp => some (tp, tCu)
                                                        | none =>
                                                            let mT := khVec256Get mVec mtId
                                                            let tp := khBuildComposeTopo mS mPiv mT
                                                            match khStrictSetForceOpt (khReifyOpt (khReifyHead some)) tCu triK (some tp) with
                                                            | some tCu' => some (tp, tCu')
                                                            | none => none
                                                      match tpStepOpt with
                                                      | none => none
                                                      | some (topoOpt, tCu1) =>
                                                          let rec m01Loop : ℕ → ℕ → List (ℕ × ℕ × ℕ) → KhFastValCache →
                                                              Option (List (ℕ × ℕ × ℕ) × KhFastValCache)
                                                            | 0, _, mAcc, vCm => some (mAcc, vCm)
                                                            | kRem + 1, mMask, mAcc, vCm =>
                                                                match Nat.beq mMask 0 with
                                                                | true => some (mAcc, vCm)
                                                                | false =>
                                                                    let m01 := khCtzBin 6 mMask 0
                                                                    let mMaskNext := Nat.sub mMask (Nat.shiftLeft 1 m01)
                                                                    match khPingBigNat mMaskNext with
                                                                    | none => none
                                                                    | some mMask' =>
                                                                        let rec gLaneLoop : List (ℕ × ℤ) → ℕ → ℕ → KhFastValCache →
                                                                            Option (ℕ × ℕ × KhFastValCache)
                                                                          | [], accG, devG, vCg =>
                                                                              match khPingBigNat accG, khReifyNat devG with
                                                                              | some aG, some dG => some (aG, dG, vCg)
                                                                              | _, _ => none
                                                                          | (m12, v4_2) :: glRest, accG, devG, vCg =>
                                                                              let mmKey := Nat.lor (Nat.shiftLeft m01 6) m12
                                                                              let valStepOpt : Option ((ℕ × ℕ) × KhFastValCache) :=
                                                                                match khTrieGet2Fast vCg triK mmKey with
                                                                                | some wtPair => some (wtPair, vCg)
                                                                                | none =>
                                                                                    let items := khEvalComposeTopo topoOpt m01 m12
                                                                                    match khPackComposeItems items 0 0 with
                                                                                    | none => none
                                                                                    | some wtPair =>
                                                                                        match khStrictSet2ForceOpt (khReifyPair khPingBigNat khReifyNat) vCg triK mmKey (some wtPair) with
                                                                                        | some vCg' => some (wtPair, vCg')
                                                                                        | none => none
                                                                              match valStepOpt with
                                                                              | none => none
                                                                              | some ((w1024, wtSum), vCg') =>
                                                                                  let mag2 := v4_2.natAbs
                                                                                  let devG' := Nat.add devG (Nat.mul mag2 wtSum)
                                                                                  match Nat.ble devG' 16000 with
                                                                                  | false => none
                                                                                  | true =>
                                                                                      let accG' :=
                                                                                        match khIntNonneg v4_2 with
                                                                                        | true => Nat.add accG (Nat.mul mag2 w1024)
                                                                                        | false => Nat.sub accG (Nat.mul mag2 w1024)
                                                                                      match khPingBigNat accG', khReifyNat devG' with
                                                                                      | some aGF, some dGF => gLaneLoop glRest aGF dGF vCg'
                                                                                      | _, _ => none
                                                                        match gLaneLoop gLanes khZeroLc64 0 vCm with
                                                                        | none => none
                                                                        | some (accG, devG, vCm') =>
                                                                            let mAcc' :=
                                                                              match Nat.beq accG khZeroLc64 with
                                                                              | true => mAcc
                                                                              | false => (m01, accG, devG) :: mAcc
                                                                            m01Loop kRem mMask' mAcc' vCm'
                                                          match m01Loop 64 m01MaskInit [] vCu with
                                                          | none => none
                                                          | some (m01List, vCu1) =>
                                                              let gAcc' :=
                                                                match m01List.isEmpty with
                                                                | true => gAcc
                                                                | false => (m01List, tList) :: gAcc
                                                              ugLoop ugRest gAcc' tCu1 vCu1
                                                match ugLoop ugList [] tC vC with
                                                | none => none
                                                | some (msGOps, tC', vC') =>
                                                    match khVec256SetOpt (khReifyHead some) gOpV msId msGOps with
                                                    | some gOpV' => buildGOpMs mRem msMask' gOpV' tC' vC'
                                                    | none => none
                                  match buildGOpMs 256 activeMsMask (khVec256Const []) tCache vCache with
                                  | none => none
                                  | some (gOpVec, tCache', vCache') =>
                                      let rec deltaStep : List (ℕ × ℕ × List (ℕ × ℤ)) →
                                          KhVec4096 (KhNatTrie ℕ) → KhVec4096 ℕ →
                                          KhVec4096 ℕ → KhVec4096 ℕ → KhVec4096 (KhNatTrie ℤ) →
                                          ℕ → ℕ → List ℕ →
                                          Option (KhVec4096 (KhNatTrie ℕ) × KhVec4096 ℕ ×
                                                  KhVec4096 ℕ × KhVec4096 ℕ × KhVec4096 (KhNatTrie ℤ) ×
                                                  ℕ × ℕ × List ℕ)
                                        | [], oV, cmV, rdV, cdV, prV, rneM, hpM, tS =>
                                            some (oV, cmV, rdV, cdV, prV, rneM, hpM, tS)
                                        | (s, msId, dLanes) :: dRest, oV, cmV, rdV, cdV, prV, rneM, hpM, tS =>
                                            let idS := khVec4096Get idHVec s
                                            let rec gOpStep : List (List (ℕ × ℕ × ℕ) × List ℕ) →
                                                KhNatTrie ℕ → KhNatTrie ℤ → ℕ →
                                                KhVec4096 ℕ → KhVec4096 ℕ →
                                                Option (KhNatTrie ℕ × KhNatTrie ℤ × ℕ × KhVec4096 ℕ × KhVec4096 ℕ)
                                              | [], sRow, sPiv, sDeg, cmA, cdA => some (sRow, sPiv, sDeg, cmA, cdA)
                                              | (m01List, tList) :: gRest, sRow, sPiv, sDeg, cmA, cdA =>
                                                  let rec evalAcc16 : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Option (ℕ × ℕ)
                                                    | [], a16, cDev => some (a16, cDev)
                                                    | (m01, gw, gDev) :: mRest, a16, cDev =>
                                                        match dLanes.find? (fun p => Nat.beq p.1 m01) with
                                                        | none => evalAcc16 mRest a16 cDev
                                                        | some (_, v4_1) =>
                                                            let mag1 := v4_1.natAbs
                                                            let cDev' := Nat.add cDev (Nat.mul mag1 gDev)
                                                            match Nat.ble cDev' 30000 with
                                                            | false => none
                                                            | true =>
                                                                let a16' :=
                                                                  match khIntNonneg v4_1 with
                                                                  | true => Nat.sub (Nat.add a16 (Nat.mul mag1 gw)) (Nat.mul mag1 khZeroLc64)
                                                                  | false => Nat.sub (Nat.add a16 (Nat.mul mag1 khZeroLc64)) (Nat.mul mag1 gw)
                                                                match khPingBigNat a16', khReifyNat cDev' with
                                                                | some a16Fin, some cDevFin => evalAcc16 mRest a16Fin cDevFin
                                                                | _, _ => none
                                                  match evalAcc16 m01List khZeroLc64 0 with
                                                  | none => none
                                                  | some (acc16, _) =>
                                                      match Nat.beq acc16 khZeroLc64 with
                                                      | true => gOpStep gRest sRow sPiv sDeg cmA cdA
                                                      | false =>
                                                          match khDivNegPf4Aux pfPos magPf 64 (Nat.xor acc16 khZeroLc64) acc16 0 khZeroLc64 with
                                                          | none => none
                                                          | some signedDeltaPk =>
                                                              match Nat.beq signedDeltaPk khZeroLc64 with
                                                              | true => gOpStep gRest sRow sPiv sDeg cmA cdA
                                                              | false =>
                                                                  let rec tUpdate : List ℕ → KhNatTrie ℕ → KhNatTrie ℤ → ℕ →
                                                                      KhVec4096 ℕ → KhVec4096 ℕ →
                                                                      Option (KhNatTrie ℕ × KhNatTrie ℤ × ℕ × KhVec4096 ℕ × KhVec4096 ℕ)
                                                                    | [], rTr, pTr, rD, cmB, cdB => some (rTr, pTr, rD, cmB, cdB)
                                                                    | t :: tsRest, rTr, pTr, rD, cmB, cdB =>
                                                                        let oldOpt := khTrieGetFast rTr t
                                                                        let hadPrev := oldOpt.isSome
                                                                        let curPk := oldOpt.getD khZeroLc64
                                                                        let newPk := Nat.sub (Nat.add curPk signedDeltaPk) khZeroLc64
                                                                        match khCheckLanesIn128 newPk with
                                                                        | false => none
                                                                        | true =>
                                                                            match Nat.beq newPk khZeroLc64 with
                                                                            | false =>
                                                                                let idT := khVec4096Get idH1Vec t
                                                                                let pTrOpt : Option (KhNatTrie ℤ) :=
                                                                                  match Nat.beq idS.1 idT.1 && khIntEq idS.2 idT.2 with
                                                                                  | false => some pTr
                                                                                  | true =>
                                                                                      let l0 := Nat.land newPk 65535
                                                                                      match Nat.beq l0 32768 with
                                                                                      | true => khStrictSetForceOpt khReifyInt pTr t none
                                                                                      | false => khStrictSetForceOpt khReifyInt pTr t (some (Int.sub (Int.ofNat l0) 32768))
                                                                                let colStepOpt : Option (ℕ × KhVec4096 ℕ × KhVec4096 ℕ) :=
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
                                                                                | some rTr', some pTr', some (rD', cmB', cdB') =>
                                                                                    tUpdate tsRest rTr' pTr' rD' cmB' cdB'
                                                                                | _, _, _ => none
                                                                            | true =>
                                                                                match hadPrev with
                                                                                | false => tUpdate tsRest rTr pTr rD cmB cdB
                                                                                | true =>
                                                                                    let cmT := khBitClear (khVec4096Get cmB t) s
                                                                                    let cdT := Nat.sub (khVec4096Get cdB t) 1
                                                                                    match khStrictSetForceOpt khPingBigNat rTr t none,
                                                                                          khStrictSetForceOpt khReifyInt pTr t none,
                                                                                          khReifyNat (Nat.sub rD 1),
                                                                                          khVec4096SetOpt khPingBigNat cmB t cmT,
                                                                                          khVec4096SetOpt khReifyNat cdB t cdT with
                                                                                    | some rTr', some pTr', some rD', some cmB', some cdB' =>
                                                                                        tUpdate tsRest rTr' pTr' rD' cmB' cdB'
                                                                                    | _, _, _, _, _ => none
                                                                  match tUpdate tList sRow sPiv sDeg cmA cdA with
                                                                  | none => none
                                                                  | some (sRow', sPiv', sDeg', cmA', cdA') =>
                                                                      gOpStep gRest sRow' sPiv' sDeg' cmA' cdA'
                                            match gOpStep (khVec256Get gOpVec msId)
                                                    (khVec4096Get oV s) (khVec4096Get prV s) (khVec4096Get rdV s) cmV cdV with
                                            | none => none
                                            | some (sRowFinal, sPivFinal, sDegFinal, cmV', cdV') =>
                                                let rneNext :=
                                                  match Nat.beq sDegFinal 0 with
                                                  | true => khBitClear rneM s
                                                  | false => khBitSet rneM s
                                                let hpNext :=
                                                  match khTrieIsNil sPivFinal with
                                                  | true => khBitClear hpM s
                                                  | false => khBitSet hpM s
                                                match khVec4096SetOpt khReifyTrie oV s sRowFinal,
                                                      khVec4096SetOpt khReifyTrie prV s sPivFinal,
                                                      khVec4096SetOpt khReifyNat rdV s sDegFinal,
                                                      khPingBigNat rneNext, khPingBigNat hpNext,
                                                      khReifyNat s with
                                                | some oV', some prV', some rdV', some rneFin, some hpFin, some sFin =>
                                                    deltaStep dRest oV' cmV' rdV' cdV' prV' rneFin hpFin (sFin :: tS)
                                                | _, _, _, _, _, _ => none
                                      match deltaStep dExtracted outPk2 colMask1 rowDeg2 colDeg1 pivRow2 rowNe2 hasPiv2 nextCands with
                                      | none => none
                                      | some (outPk3, colMask3, rowDeg3, colDeg3, pivRow3, rowNe3, hasPiv3, touchedS) =>
                                          khElimLoopFastV3 nS sTrieOrder mVec idHVec idH1Vec fuel touchedS
                                            pivCnt' aliveS1 aliveT1 rowNe3 hasPiv3
                                            rowDeg3 colDeg3 pivRow3 outPk3 colMask3 tCache' vCache'
              | _, _, _, _, _, _, _, _, _, _ => none

def khFastElimCore5 (oH oH1 : List (KhMatching × ℤ)) (dH : List ((ℕ × ℕ) × KhCobLinComb)) :
    Option (ℕ × ℕ × ℕ × KhNatTrie ℕ × KhNatTrie ℕ ×
            List (KhMatching × ℤ) × List (KhMatching × ℤ) × List ((ℕ × ℕ) × KhCobLinComb)) :=
  let nS := oH.length
  let nT := oH1.length
  match Nat.ble nS 4096 && Nat.ble nT 4096 with
  | false => none
  | true =>
      match khInternElimPair oH oH1 with
      | none => none
      | some (_, mVec, idHVec, idH1Vec) =>
          let sTrieOrderRaw :=
            (khTrieToList (khFoldlOpt khReifyTrie
              (fun tr s => khStrictSet khReifyBool tr s (some true)) .empty (List.range nS))).map Prod.fst
          match khReifyList khReifyNat sTrieOrderRaw,
                khPingBigNat (Nat.sub (Nat.shiftLeft 1 nS) 1),
                khPingBigNat (Nat.sub (Nat.shiftLeft 1 nT) 1) with
          | some sTrieOrder, some aliveS0, some aliveT0 =>
              let rec loadDH : List ((ℕ × ℕ) × KhCobLinComb) →
                  KhVec4096 (KhNatTrie ℕ) → KhVec4096 ℕ →
                  KhVec4096 ℕ → KhVec4096 ℕ → KhVec4096 (KhNatTrie ℤ) → ℕ → ℕ →
                  Option (KhVec4096 (KhNatTrie ℕ) × KhVec4096 ℕ ×
                          KhVec4096 ℕ × KhVec4096 ℕ × KhVec4096 (KhNatTrie ℤ) × ℕ × ℕ)
                | [], oV, cmV, rdV, cdV, prV, rneM, hpM =>
                    some (oV, cmV, rdV, cdV, prV, rneM, hpM)
                | ((s, t), lc) :: rest, oV, cmV, rdV, cdV, prV, rneM, hpM =>
                    match Nat.ble (Nat.add s 1) nS && Nat.ble (Nat.add t 1) nT && !lc.isEmpty with
                    | false => none
                    | true =>
                        match khPackLcQ4 lc with
                        | none => none
                        | some pk =>
                            let rTr := khVec4096Get oV s
                            let had := (khTrieGetFast rTr t).isSome
                            let degStepOpt : Option (KhVec4096 ℕ × KhVec4096 ℕ × KhVec4096 ℕ) :=
                              match had with
                              | true => some (rdV, cdV, cmV)
                              | false =>
                                  match khVec4096SetOpt khReifyNat rdV s (Nat.add (khVec4096Get rdV s) 1),
                                        khVec4096SetOpt khReifyNat cdV t (Nat.add (khVec4096Get cdV t) 1),
                                        khVec4096SetOpt khPingBigNat cmV t (khBitSet (khVec4096Get cmV t) s) with
                                  | some rdV', some cdV', some cmV' => some (rdV', cdV', cmV')
                                  | _, _, _ => none
                            let idS := khVec4096Get idHVec s
                            let idT := khVec4096Get idH1Vec t
                            let pivStepOpt : Option (KhVec4096 (KhNatTrie ℤ) × ℕ) :=
                              match Nat.beq idS.1 idT.1 && khIntEq idS.2 idT.2 with
                              | false => some (prV, hpM)
                              | true =>
                                  let l0 := Nat.land pk 65535
                                  let prTr := khVec4096Get prV s
                                  let prTrOpt :=
                                    match Nat.beq l0 32768 with
                                    | true => khStrictSetForceOpt khReifyInt prTr t none
                                    | false => khStrictSetForceOpt khReifyInt prTr t (some (Int.sub (Int.ofNat l0) 32768))
                                  match prTrOpt with
                                  | none => none
                                  | some prTr' =>
                                      let hpNext :=
                                        match khTrieIsNil prTr' with
                                        | true => khBitClear hpM s
                                        | false => khBitSet hpM s
                                      match khVec4096SetOpt khReifyTrie prV s prTr', khPingBigNat hpNext with
                                      | some prV', some hpM' => some (prV', hpM')
                                      | _, _ => none
                            match khStrictSetForceOpt khPingBigNat rTr t (some pk),
                                  degStepOpt, pivStepOpt, khPingBigNat (khBitSet rneM s) with
                            | some rTr', some (rdV', cdV', cmV'), some (prV', hpM'), some rneM' =>
                                match khVec4096SetOpt khReifyTrie oV s rTr' with
                                | some oV' => loadDH rest oV' cmV' rdV' cdV' prV' rneM' hpM'
                                | none => none
                            | _, _, _, _ => none
              match loadDH dH (khVec4096Const .empty) (khVec4096Const 0)
                      (khVec4096Const 0) (khVec4096Const 0) (khVec4096Const .empty) 0 0 with
              | none => none
              | some (out0, cm0, rd0, cd0, pr0, rne0, hp0) =>
                  match khElimLoopFastV3 nS sTrieOrder mVec idHVec idH1Vec
                          (Nat.add (Nat.mul 2 (min nS nT)) 4) (List.range nS)
                          0 aliveS0 aliveT0 rne0 hp0 rd0 cd0 pr0 out0 cm0 .empty .empty with
                  | none => none
                  | some (pivCnt, aliveSMask, aliveTMask, outFinal) =>
                      match khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some))
                        (fun acc s =>
                          match acc with
                          | (mp, lst) =>
                              match Nat.beq (Nat.land (Nat.shiftRight aliveSMask s) 1) 1 with
                              | true =>
                                  match oH[s]? with
                                  | some obj => (khStrictSet khReifyNat mp s (some lst.length), obj :: lst)
                                  | none => (mp, lst)
                              | false => (mp, lst)) (.empty, []) (List.range nS) with
                      | (sMap, newOHRev) =>
                          let newOHRaw := newOHRev.reverse
                          let newOH := (khReifyList (khReifyPair (khReifyHead some) khReifyInt) newOHRaw).getD newOHRaw
                          match khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some))
                            (fun acc t =>
                              match acc with
                              | (mp, lst) =>
                                  match Nat.beq (Nat.land (Nat.shiftRight aliveTMask t) 1) 1 with
                                  | true =>
                                      match oH1[t]? with
                                      | some obj => (khStrictSet khReifyNat mp t (some lst.length), obj :: lst)
                                      | none => (mp, lst)
                                  | false => (mp, lst)) (.empty, []) (List.range nT) with
                          | (tMap, newOH1Rev) =>
                              let newOH1Raw := newOH1Rev.reverse
                              let newOH1 := (khReifyList (khReifyPair (khReifyHead some) khReifyInt) newOH1Raw).getD newOH1Raw
                              let rfEdge := khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyHead some)
                              let newDHRaw := sTrieOrder.flatMap (fun s =>
                                match khTrieGetFast sMap s with
                                | none => []
                                | some ns =>
                                    let rTrie := khVec4096Get outFinal s
                                    match khTrieIsNil rTrie with
                                    | true => []
                                    | false =>
                                        (khTrieToList rTrie).filterMap (fun q =>
                                          match q with
                                          | (t, pk) =>
                                              match khTrieGetFast tMap t with
                                              | none => none
                                              | some nt =>
                                                  let lc := khUnpackLcQ4 pk
                                                  match lc.isEmpty with
                                                  | true => none
                                                  | false => some ((ns, nt), lc)))
                              let newDH := (khReifyList rfEdge newDHRaw).getD newDHRaw
                              some (pivCnt, aliveSMask, aliveTMask, sMap, tMap, newOH, newOH1, newDH)
          | _, _, _ => none


def khSetDegFast (degs : List KhTangleDeg) (h : ℤ) (objs : List (KhMatching × ℤ))
    (diff : List ((ℕ × ℕ) × KhCobLinComb)) : List KhTangleDeg :=
  let filtered := degs.filter (fun d => !khIntEq d.h h)
  match objs.isEmpty && diff.isEmpty with
  | true => filtered
  | false => khInsertDeg (KhTangleDeg.mk h objs diff) filtered


def khFilterDiffByTMask (dHp1 : List ((ℕ × ℕ) × KhCobLinComb)) (nT aliveTMask : ℕ) :
    List ((ℕ × ℕ) × KhCobLinComb) :=
  match khFoldlOpt (khReifyPair khReifyTrie khReifyNat)
    (fun acc t =>
      match acc with
      | (mp, cnt) =>
          match Nat.beq (Nat.land (Nat.shiftRight aliveTMask t) 1) 1 with
          | true => (khStrictSet khReifyNat mp t (some cnt), Nat.add cnt 1)
          | false => (mp, cnt)) (.empty, 0) (List.range nT) with
  | (tMap, _) =>
      dHp1.filterMap (fun e =>
        match e with
        | ((a, b), lc) => (khTrieGetFast tMap a).map (fun na => ((na, b), lc)))


def khFastElimDeg5 (T : KhTangleComplex) (h : ℤ) : KhTangleComplex :=
  let oH := khGetObjs T h
  let oH1 := khGetObjs T (Int.add h 1)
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
                  let dHm1Raw := (khGetDiff T (Int.sub h 1)).filterMap (fun e =>
                    match e with
                    | ((a, b), lc) => (khTrieGetFast sMap b).map (fun nb => ((a, nb), lc)))
                  let dHm1 := (khReifyList rfEdge dHm1Raw).getD dHm1Raw
                  let dHp1 := (khGetDiff T (Int.add h 1)).filterMap (fun e =>
                    match e with
                    | ((a, b), lc) => (khTrieGetFast tMap a).map (fun na => ((na, b), lc)))
                  let degs1 := khSetDegFast T.degs (Int.sub h 1) (khGetObjs T (Int.sub h 1)) dHm1
                  let degs2 := khSetDegFast degs1 h newOH newDH
                  let degs3 := khSetDegFast degs2 (Int.add h 1) newOH1 dHp1
                  { T with degs := degs3 }


def khFastStep5 (T : KhTangleComplex) (step : Crossing × Option (ℤ × ℤ)) : KhTangleComplex :=
  match step with
  | (c, win) =>
      match khReifyComplexShallow (khFastAttachAll5 T c win) with
      | some T_unred =>
          let T_red := khFoldlOpt khReifyComplexLazy khFastElimDeg5 T_unred (T_unred.degs.map KhTangleDeg.h)
          (khReifyComplexShallow T_red).getD T_red
      | none =>
          let T_unred := khFastAttachAll5 T c win
          (T_unred.degs.map KhTangleDeg.h).foldl khFastElimDeg5 T_unred


def khScanFast5 (crs : List Crossing) (win : Option (ℤ × ℤ)) : KhTangleComplex :=
  khFoldlOpt khReifyComplexShallow khFastStep5 khEmptyTangle (khMakeScanPlan crs win)


def KhLazyMatches (L : KhLazyThreeTerm) (E : KhClosedThreeTerm) : Prop :=
  L.n0 = E.n0 ∧ L.n1 = E.n1 ∧ L.n2 = E.n2 ∧
  (∀ js : List ℕ, (∀ j ∈ js, j < E.n1) →
    L.evalInRows js = js.map (fun j => (khTrieGet E.dInByTgt j).getD [])) ∧
  (∀ ks : List ℕ, (∀ k ∈ ks, k < E.n2) →
    L.evalOutRows ks = ks.map (fun k => (khTrieGet E.dOutByTgt k).getD []))


def khClosedPairBlockFast (B : List ℕ) (mA0 : KhMatching) (maskA : ℕ) (mA1 mFixed : KhMatching) :
    List (ℕ × ℕ × ℕ) :=
  let cBot := khCyclesOfMatchingsFast mA0 mFixed
  let cTop := khCyclesOfMatchingsFast mA1 mFixed
  let cA := khCyclesOfMatchingsFast mA0 mA1
  let nA := cA.length
  let nF := mFixed.length
  let nBot := cBot.length
  let nTop := cTop.length
  let nVerts := Nat.add (Nat.add nA nF) (Nat.add nBot nTop)
  let fixIdxOf (b : ℕ) : ℕ :=
    Nat.add nA (((List.range nF).find? (fun i =>
      match mFixed.getD i (0, 0) with
      | (p1, p2) => Nat.beq p1 b || Nat.beq p2 b)).getD 0)
  let rfTriples := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
  match Nat.ble nVerts 30 && Nat.ble 1 nA && Nat.ble 1 nF && B.all (fun x => Nat.ble x 511) with
  | true =>
      let cAMasks := khRootMaskIndex cA
      let par1 := khFoldlOpt khPingBigNat (fun p b =>
        khUfUnionByte p nVerts (khCycleIdxFromMasks 0 cAMasks b) (fixIdxOf b)) khInitParByte32 B
      let par2 := khFoldlOpt khPingBigNat (fun p i =>
        khFoldlOpt khPingBigNat
          (fun p' b => khUfUnionByte p' nVerts (Nat.add (Nat.add nA nF) i) (khCycleIdxFromMasks 0 cAMasks b)) p (cBot.getD i [])) par1 (List.range nBot)
      let par3 := khFoldlOpt khPingBigNat (fun p j =>
        khFoldlOpt khPingBigNat
          (fun p' b => khUfUnionByte p' nVerts (Nat.add (Nat.add (Nat.add nA nF) nBot) j) (khCycleIdxFromMasks 0 cAMasks b)) p (cTop.getD j [])) par2 (List.range nTop)
      let vRootW := khBuildVRootByte nVerts 0 par3 0
      let getRoot (v : ℕ) : ℕ := Nat.land (Nat.shiftRight vRootW (Nat.shiftLeft v 3)) 255
      let vList := List.range nVerts
      let roots := vList.filter (fun r => Nat.beq (getRoot r) r)
      let edgeRoots := B.map (fun b => getRoot (khCycleIdxFromMasks 0 cAMasks b))
      khFoldlOpt rfTriples (fun entries r =>
        match entries.isEmpty with
        | true => []
        | false =>
            let vCnt := (vList.filter (fun v => Nat.beq (getRoot v) r)).length
            let eCnt := (edgeRoots.filter (Nat.beq r)).length
            match Nat.ble vCnt (Nat.add 2 eCnt) with
            | false => []
            | true =>
                let twoG := Nat.sub (Nat.add 2 eCnt) vCnt
                match Nat.beq (Nat.land twoG 1) 0 with
                | false => []
                | true =>
                    let g := Nat.shiftRight twoG 1
                    let aDots := ((List.range nA).filter (fun i =>
                      Nat.beq (getRoot i) r && khTestBitFast maskA i)).length
                    let baseD := Nat.add aDots g
                    match Nat.ble 2 baseD with
                    | true => []
                    | false =>
                        let wt := Nat.shiftLeft 1 g
                        let caps := (List.range nBot).filter (fun i => Nat.beq (getRoot (Nat.add (Nat.add nA nF) i)) r)
                        let cups := (List.range nTop).filter (fun j => Nat.beq (getRoot (Nat.add (Nat.add (Nat.add nA nF) nBot) j)) r)
                        let allCaps1 := khSumNatListFast (caps.map (fun i => Nat.shiftLeft 1 i))
                        let choices : List (ℕ × ℕ × ℕ) :=
                          match Nat.beq baseD 1 with
                          | true => [(allCaps1, 0, wt)]
                          | false =>
                              caps.map (fun i => (Nat.sub allCaps1 (Nat.shiftLeft 1 i), 0, wt)) ++
                              cups.map (fun j => (allCaps1, Nat.shiftLeft 1 j, wt))
                        match choices.isEmpty with
                        | true => []
                        | false =>
                            entries.flatMap (fun tr0 =>
                              match tr0 with
                              | (b0, b1, w0) =>
                                  choices.map (fun tr1 =>
                                    match tr1 with
                                    | (c0, c1, wc) => (Nat.add b0 c0, Nat.add b1 c1, Nat.mul w0 wc))))
        [(0, 0, 1)] roots
  | false =>
      let par0 := List.range nVerts
      let rfPar := khReifyList khReifyNat
      let par1 := khFoldlOpt rfPar (fun p b => khUfUnionFast p (khCycleIdxOfPtFast cA b) (fixIdxOf b)) par0 B
      let par2 := khFoldlOpt rfPar (fun p i =>
        khFoldlOpt rfPar (fun p' b => khUfUnionFast p' (Nat.add (Nat.add nA nF) i) (khCycleIdxOfPtFast cA b)) p (cBot.getD i [])) par1 (List.range nBot)
      let par3 := khFoldlOpt rfPar (fun p j =>
        khFoldlOpt rfPar (fun p' b => khUfUnionFast p' (Nat.add (Nat.add (Nat.add nA nF) nBot) j) (khCycleIdxOfPtFast cA b)) p (cTop.getD j [])) par2 (List.range nTop)
      let vRoot := (List.range nVerts).map (fun v => khUfFindFast par3 nVerts v)
      let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
      let edges := B.map (fun b => vRoot.getD (khCycleIdxOfPtFast cA b) 0)
      khFoldlOpt rfTriples (fun entries r =>
        match entries.isEmpty with
        | true => []
        | false =>
            let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
            let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
            match Nat.ble vCnt (Nat.add 2 eCnt) with
            | false => []
            | true =>
                let twoG := Nat.sub (Nat.add 2 eCnt) vCnt
                match Nat.beq (Nat.land twoG 1) 0 with
                | false => []
                | true =>
                    let g := Nat.shiftRight twoG 1
                    let aDots := ((List.range nA).filter (fun i =>
                      Nat.beq (vRoot.getD i 0) r && khTestBitFast maskA i)).length
                    let baseD := Nat.add aDots g
                    match Nat.ble 2 baseD with
                    | true => []
                    | false =>
                        let wt := Nat.shiftLeft 1 g
                        let caps := (List.range nBot).filter (fun i => Nat.beq (vRoot.getD (Nat.add (Nat.add nA nF) i) 0) r)
                        let cups := (List.range nTop).filter (fun j => Nat.beq (vRoot.getD (Nat.add (Nat.add (Nat.add nA nF) nBot) j) 0) r)
                        let allCaps1 := khSumNatListFast (caps.map (fun i => Nat.shiftLeft 1 i))
                        let choices : List (ℕ × ℕ × ℕ) :=
                          match Nat.beq baseD 1 with
                          | true => [(allCaps1, 0, wt)]
                          | false =>
                              caps.map (fun i => (Nat.sub allCaps1 (Nat.shiftLeft 1 i), 0, wt)) ++
                              cups.map (fun j => (allCaps1, Nat.shiftLeft 1 j, wt))
                        match choices.isEmpty with
                        | true => []
                        | false =>
                            entries.flatMap (fun tr0 =>
                              match tr0 with
                              | (b0, b1, w0) =>
                                  choices.map (fun tr1 =>
                                    match tr1 with
                                    | (c0, c1, wc) => (Nat.add b0 c0, Nat.add b1 c1, Nat.mul w0 wc))))
        [(0, 0, 1)] roots


def khBuildInDegVec (nTgtObjs : ℕ) (diff : List ((ℕ × ℕ) × KhCobLinComb)) :
    Option (KhVec4096 (List (ℕ × KhCobLinComb))) :=
  let rec loop : List ((ℕ × ℕ) × KhCobLinComb) → KhVec4096 (List (ℕ × KhCobLinComb)) →
      Option (KhVec4096 (List (ℕ × KhCobLinComb)))
    | [], vec => some vec
    | ((srcIdx, tgtIdx), lc) :: rest, vec =>
        match Nat.ble (Nat.add tgtIdx 1) nTgtObjs with
        | false => none
        | true =>
            let okLc := lc.all (fun p =>
              match p with
              | (m, (_, cn, cd)) =>
                  Nat.ble (Nat.add m 1) 256 && !Nat.beq cn 0 &&
                  (Nat.beq cd 1 || (Nat.beq cd 2 && Nat.beq (Nat.land cn 1) 1)))
            match okLc with
            | false => none
            | true =>
                let cur := khVec4096Get vec tgtIdx
                match khVec4096SetOpt (khReifyHead (khReifyPair khReifyNat (khReifyHead some))) vec tgtIdx ((srcIdx, lc) :: cur) with
                | some vec' => loop rest vec'
                | none => none
  loop diff (khVec4096Const [])


abbrev KhTargetQuadInfo := ℤ × ℕ × ℤ × ℕ × List (ℕ × ℕ)


def khSetManyVec65536Nat : List (ℕ × ℕ) → ℕ → KhVec65536 ℕ → Option (KhVec65536 ℕ)
  | [], _, vec => some vec
  | (_, gid) :: rest, val, vec =>
      match khVec65536SetOpt khReifyNat vec gid val with
      | some vec' => khSetManyVec65536Nat rest val vec'
      | none => none

def khClosedPairLazy (TL : KhTangleComplex) (hL_lo hL_hi : ℤ)
    (TR : KhTangleComplex) (qTarget hMid : ℤ) : KhLazyThreeTerm :=
  let fallback : Unit → KhLazyThreeTerm := fun _ =>
    let E := khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid
    { n0 := E.n0, n1 := E.n1, n2 := E.n2,
      evalInRows := fun js => js.map (fun j => (khTrieGet E.dInByTgt j).getD []),
      evalOutRows := fun ks => ks.map (fun k => (khTrieGet E.dOutByTgt k).getD []) }
  let degsL := TL.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)
  let degsR := TR.degs
  match khIsStrictIncInt (degsL.map KhTangleDeg.h) && khIsStrictIncInt (degsR.map KhTangleDeg.h) with
  | false => fallback ()
  | true =>
      match khInternAttachLoop (degsL ++ degsR) 0 (khVec256Const []) .empty .empty with
      | none => fallback ()
      | some (nMs, mVec, _) =>
          let hashTbl := khFoldlOpt khReifyTrie (fun hT i =>
            let M := khVec256Get mVec i
            let hk := khHashMatchingAux M 7
            let bkt := (khTrieGetFast hT hk).getD []
            khStrictSet (khReifyHead (khReifyPair khReifyMatching khReifyNat)) hT hk (some ((M, i) :: bkt)))
            .empty (List.range nMs)
          let lookupMid (M : KhMatching) : ℕ :=
            let hk := khHashMatchingAux M 7
            match ((khTrieGetFast hashTbl hk).getD []).find? (fun p => khMatchingEq M p.1) with
            | some (_, id) => id
            | none => 0
          let buildMidFast (ds : List KhTangleDeg) : Option (KhNatTrie (ℕ × ℕ)) :=
            let rec dLoop : List KhTangleDeg → KhNatTrie (ℕ × ℕ) → Option (KhNatTrie (ℕ × ℕ))
              | [], tr => some tr
              | d :: rest, tr =>
                  let nO := d.objs.length
                  match Nat.ble nO 4096 with
                  | false => none
                  | true =>
                      let rec oLoop : ℕ → List (KhMatching × ℤ) → ℕ → Option ℕ
                        | _, [], mw => khPingBigNat mw
                        | idx, (M, _) :: os, mw =>
                            let mid := lookupMid M
                            let mw' := Nat.lor mw (Nat.shiftLeft mid (Nat.shiftLeft idx 4))
                            match khReifyNat (Nat.add idx 1), khPingBigNat mw' with
                            | some idx', some mwF => oLoop idx' os mwF
                            | _, _ => none
                      match oLoop 0 d.objs 0 with
                      | none => none
                      | some mw =>
                          match khStrictSetForceOpt (khReifyPair khReifyNat khPingBigNat) tr (khEncodeInt d.h) (some (nO, mw)) with
                          | some tr' => dLoop rest tr'
                          | none => none
            dLoop ds .empty
          match buildMidFast degsL, buildMidFast degsR with
          | some midLMap, some midRMap =>
              let rec buildCycVec : ℕ → ℕ → KhVec256 ℕ → Option (KhVec256 ℕ)
                | 0, _, cVec => some cVec
                | remI + 1, i, cVec =>
                    let m1 := khVec256Get mVec i
                    let rec jLoop : ℕ → ℕ → ℕ → Option ℕ
                      | 0, _, w => khPingBigNat w
                      | remJ + 1, j, w =>
                          let m2 := khVec256Get mVec j
                          let c := (khCyclesOfMatchingsFast m1 m2).length
                          match Nat.ble c 8 with
                          | false => none
                          | true =>
                              let w' := Nat.lor w (Nat.shiftLeft c (Nat.shiftLeft j 2))
                              match khReifyNat (Nat.add j 1), khPingBigNat w' with
                              | some j', some wF => jLoop remJ j' wF
                              | _, _ => none
                    match jLoop nMs 0 0 with
                    | none => none
                    | some wRow =>
                        match khVec256SetOpt khPingBigNat cVec i wRow, khReifyNat (Nat.add i 1) with
                        | some cVec', some i' => buildCycVec remI i' cVec'
                        | _, _ => none
              match buildCycVec nMs 0 (khVec256Const 0) with
              | none => fallback ()
              | some cycVec =>
                  let hLo := Int.sub hMid 1
                  let hHi := Int.add hMid 1
                  let emptyQ : KhTargetQuadInfo := (0, 0, 0, 0, [])
                  let rfQ := khReifyPair khReifyInt (khReifyPair khReifyNat (khReifyPair khReifyInt (khReifyPair khReifyNat (khReifyList (khReifyPair khReifyNat khReifyNat)))))
                  let rec basisLLoop : List KhTangleDeg →
                      ℕ → ℕ → ℕ → ℕ → ℕ →
                      KhNatTrie (KhNatTrie ℕ) →
                      KhVec65536 KhTargetQuadInfo → KhVec65536 ℕ →
                      KhVec65536 KhTargetQuadInfo → KhVec65536 ℕ →
                      Option (ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie (KhNatTrie ℕ) ×
                              KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
                              KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ)
                    | [], c0, c1, c2, nQ1, nQ2, pBW, qV1, g2q1, qV2, g2q2 =>
                        some (c0, c1, c2, nQ1, nQ2, pBW, qV1, g2q1, qV2, g2q2)
                    | dL :: dLs, c0, c1, c2, nQ1, nQ2, pBW, qV1, g2q1, qV2, g2q2 =>
                        let a := dL.h
                        let aEnc := khEncodeInt a
                        let mwL := ((khTrieGetFast midLMap aEnc).getD (0, 0)).2
                        let rec basisRLoop : List KhTangleDeg →
                            ℕ → ℕ → ℕ → ℕ → ℕ →
                            KhNatTrie (KhNatTrie ℕ) →
                            KhVec65536 KhTargetQuadInfo → KhVec65536 ℕ →
                            KhVec65536 KhTargetQuadInfo → KhVec65536 ℕ →
                            Option (ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie (KhNatTrie ℕ) ×
                                    KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
                                    KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ)
                          | [], c0a, c1a, c2a, q1a, q2a, pBWa, qV1a, g2q1a, qV2a, g2q2a =>
                              some (c0a, c1a, c2a, q1a, q2a, pBWa, qV1a, g2q1a, qV2a, g2q2a)
                          | dR :: dRs, c0a, c1a, c2a, q1a, q2a, pBWa, qV1a, g2q1a, qV2a, g2q2a =>
                              let b := dR.h
                              let h := Int.add a b
                              match khIntLe hLo h && khIntLe h hHi with
                              | false =>
                                  basisRLoop dRs c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a
                              | true =>
                                  let bEnc := khEncodeInt b
                                  match Nat.ble aEnc 1023 && Nat.ble bEnc 1023 with
                                  | false => none
                                  | true =>
                                      let abKey := Nat.lor (Nat.shiftLeft aEnc 10) bEnc
                                      let mwR := ((khTrieGetFast midRMap bEnc).getD (0, 0)).2
                                      let degSlot : ℕ :=
                                        match khIntEq h hLo with
                                        | true => 0
                                        | false => match khIntEq h hMid with | true => 1 | false => 2
                                      let rec iLLoop : ℕ → List (KhMatching × ℤ) →
                                          ℕ → ℕ → ℕ → ℕ → ℕ →
                                          KhNatTrie ℕ →
                                          KhVec65536 KhTargetQuadInfo → KhVec65536 ℕ →
                                          KhVec65536 KhTargetQuadInfo → KhVec65536 ℕ →
                                          Option (ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie ℕ ×
                                                  KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
                                                  KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ)
                                        | _, [], c0b, c1b, c2b, q1b, q2b, abTr, qV1b, g2q1b, qV2b, g2q2b =>
                                            some (c0b, c1b, c2b, q1b, q2b, abTr, qV1b, g2q1b, qV2b, g2q2b)
                                        | iL, (_, qL) :: oLs, c0b, c1b, c2b, q1b, q2b, abTr, qV1b, g2q1b, qV2b, g2q2b =>
                                            let midL := Nat.land (Nat.shiftRight mwL (Nat.shiftLeft iL 4)) 65535
                                            let cycRow := khVec256Get cycVec midL
                                            let rec iRLoop : ℕ → List (KhMatching × ℤ) →
                                                ℕ → ℕ → ℕ → ℕ → ℕ →
                                                KhNatTrie ℕ →
                                                KhVec65536 KhTargetQuadInfo → KhVec65536 ℕ →
                                                KhVec65536 KhTargetQuadInfo → KhVec65536 ℕ →
                                                Option (ℕ × ℕ × ℕ × ℕ × ℕ × KhNatTrie ℕ ×
                                                        KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ ×
                                                        KhVec65536 KhTargetQuadInfo × KhVec65536 ℕ)
                                              | _, [], c0c, c1c, c2c, q1c, q2c, abT, qV1c, g2q1c, qV2c, g2q2c =>
                                                  some (c0c, c1c, c2c, q1c, q2c, abT, qV1c, g2q1c, qV2c, g2q2c)
                                              | iR, (_, qR) :: oRs, c0c, c1c, c2c, q1c, q2c, abT, qV1c, g2q1c, qV2c, g2q2c =>
                                                  let iRNext := (khReifyNat (Nat.add iR 1)).getD (Nat.add iR 1)
                                                  let midR := Nat.land (Nat.shiftRight mwR (Nat.shiftLeft iR 4)) 65535
                                                  let c := Nat.land (Nat.shiftRight cycRow (Nat.shiftLeft midR 2)) 15
                                                  let twoPop : ℤ := Int.add (Int.sub (Int.sub qTarget qL) qR) (Int.ofNat c)
                                                  match khIntNonneg twoPop && khIntLe twoPop (Int.mul 2 (Int.ofNat c)) && khIntEven twoPop with
                                                  | false =>
                                                      iRLoop iRNext oRs c0c c1c c2c q1c q2c abT qV1c g2q1c qV2c g2q2c
                                                  | true =>
                                                      let reqPop := Nat.shiftRight twoPop.toNat 1
                                                      let baseGid :=
                                                        match Nat.beq degSlot 0 with
                                                        | true => c0c
                                                        | false => match Nat.beq degSlot 1 with | true => c1c | false => c2c
                                                      let rec bitsBuild : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × ℕ × List (ℕ × ℕ))
                                                        | 0, _, cnt, bw, bRev =>
                                                            match khReifyNat cnt, khPingBigNat bw with
                                                            | some cF, some bwF => some (cF, bwF, bRev.reverse)
                                                            | _, _ => none
                                                        | bRem + 1, bits, cnt, bw, bRev =>
                                                            match Nat.beq (khPopcountFast bits) reqPop with
                                                            | false =>
                                                                match khReifyNat (Nat.add bits 1) with
                                                                | some bits' => bitsBuild bRem bits' cnt bw bRev
                                                                | none => none
                                                            | true =>
                                                                let gid := Nat.add baseGid cnt
                                                                let bw' := Nat.lor bw (Nat.shiftLeft (Nat.add gid 1) (Nat.shiftLeft bits 4))
                                                                match khReifyNat (Nat.add bits 1), khReifyNat (Nat.add cnt 1),
                                                                      khPingBigNat bw', khReifyNat gid with
                                                                | some bits', some cnt', some bwF, some gidF =>
                                                                    bitsBuild bRem bits' cnt' bwF ((bits, gidF) :: bRev)
                                                                | _, _, _, _ => none
                                                      match bitsBuild (Nat.shiftLeft 1 c) 0 0 0 [] with
                                                      | none => none
                                                      | some (added, bw, bList) =>
                                                          match Nat.beq added 0 with
                                                          | true =>
                                                              iRLoop iRNext oRs c0c c1c c2c q1c q2c abT qV1c g2q1c qV2c g2q2c
                                                          | false =>
                                                              match Nat.ble (Nat.add baseGid added) 65534 with
                                                              | false => none
                                                              | true =>
                                                                  let ijKey := Nat.lor (Nat.shiftLeft iL 12) iR
                                                                  let abTOpt : Option (KhNatTrie ℕ) :=
                                                                    match Nat.beq degSlot 2 with
                                                                    | true => some abT
                                                                    | false => khStrictSetForceOpt khPingBigNat abT ijKey (some bw)
                                                                  match abTOpt with
                                                                  | none => none
                                                                  | some abT' =>
                                                                      match Nat.beq degSlot 0 with
                                                                      | true =>
                                                                          match khReifyNat (Nat.add c0c added) with
                                                                          | some c0' =>
                                                                              iRLoop iRNext oRs c0' c1c c2c q1c q2c abT' qV1c g2q1c qV2c g2q2c
                                                                          | none => none
                                                                      | false =>
                                                                          match Nat.beq degSlot 1 with
                                                                          | true =>
                                                                              match Nat.ble (Nat.add q1c 1) 65535 with
                                                                              | false => none
                                                                              | true =>
                                                                                  match khVec65536SetOpt rfQ qV1c q1c (a, iL, b, iR, bList),
                                                                                        khSetManyVec65536Nat bList (Nat.add q1c 1) g2q1c,
                                                                                        khReifyNat (Nat.add c1c added),
                                                                                        khReifyNat (Nat.add q1c 1) with
                                                                                  | some qV1d, some g2q1d, some c1', some q1' =>
                                                                                      iRLoop iRNext oRs c0c c1' c2c q1' q2c abT' qV1d g2q1d qV2c g2q2c
                                                                                  | _, _, _, _ => none
                                                                          | false =>
                                                                              match Nat.ble (Nat.add q2c 1) 65535 with
                                                                              | false => none
                                                                              | true =>
                                                                                  match khVec65536SetOpt rfQ qV2c q2c (a, iL, b, iR, bList),
                                                                                        khSetManyVec65536Nat bList (Nat.add q2c 1) g2q2c,
                                                                                        khReifyNat (Nat.add c2c added),
                                                                                        khReifyNat (Nat.add q2c 1) with
                                                                                  | some qV2d, some g2q2d, some c2', some q2' =>
                                                                                      iRLoop iRNext oRs c0c c1c c2' q1c q2' abT' qV1c g2q1c qV2d g2q2d
                                                                                  | _, _, _, _ => none
                                            match iRLoop 0 dR.objs c0b c1b c2b q1b q2b abTr qV1b g2q1b qV2b g2q2b,
                                                  khReifyNat (Nat.add iL 1) with
                                            | some (c0d, c1d, c2d, q1d, q2d, abTr', qV1d, g2q1d, qV2d, g2q2d), some iL' =>
                                                iLLoop iL' oLs c0d c1d c2d q1d q2d abTr' qV1d g2q1d qV2d g2q2d
                                            | _, _ => none
                                      let abTrInit := (khTrieGetFast pBWa abKey).getD .empty
                                      match iLLoop 0 dL.objs c0a c1a c2a q1a q2a abTrInit qV1a g2q1a qV2a g2q2a with
                                      | none => none
                                      | some (c0e, c1e, c2e, q1e, q2e, abTrOut, qV1e, g2q1e, qV2e, g2q2e) =>
                                          let pBWOpt : Option (KhNatTrie (KhNatTrie ℕ)) :=
                                            match khTrieIsNil abTrOut with
                                            | true => some pBWa
                                            | false => khStrictSetForceOpt khReifyTrie pBWa abKey (some abTrOut)
                                          match pBWOpt with
                                          | some pBW' =>
                                              basisRLoop dRs c0e c1e c2e q1e q2e pBW' qV1e g2q1e qV2e g2q2e
                                          | none => none
                        match basisRLoop degsR c0 c1 c2 nQ1 nQ2 pBW qV1 g2q1 qV2 g2q2 with
                        | none => none
                        | some (c0', c1', c2', q1', q2', pBW', qV1', g2q1', qV2', g2q2') =>
                            basisLLoop dLs c0' c1' c2' q1' q2' pBW' qV1' g2q1' qV2' g2q2'
                  match basisLLoop degsL 0 0 0 0 0 .empty
                          (khVec65536Const emptyQ) (khVec65536Const 0)
                          (khVec65536Const emptyQ) (khVec65536Const 0) with
                  | none => fallback ()
                  | some (n0, n1, n2, nQ1, nQ2, pairBW, quadVec1, gidToQ1, quadVec2, gidToQ2) =>
                      let evalBatch (isOut : Bool) (nDst nQuads : ℕ)
                          (quadVec : KhVec65536 KhTargetQuadInfo) (gidToQ : KhVec65536 ℕ)
                          (reqRows : List ℕ) : List (List (ℕ × KhFrac)) :=
                        match reqRows.isEmpty || Nat.beq nQuads 0 with
                        | true => reqRows.map (fun _ => [])
                        | false =>
                            let qMask := khFoldlOpt khPingBigNat (fun m r =>
                              match Nat.ble (Nat.add r 1) nDst with
                              | false => m
                              | true =>
                                  let q1 := khVec65536Get gidToQ r
                                  match Nat.beq q1 0 with
                                  | true => m
                                  | false => Nat.lor m (Nat.shiftLeft 1 (Nat.sub q1 1))) 0 reqRows
                            let rfPairB := khReifyPair khReifyVec16 khReifyTrie
                            let rfRow := khReifyList (khReifyPair khReifyNat khReifyFrac)
                            let rec quadEvalLoop : ℕ → ℕ →
                                KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb)))) →
                                KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb)))) →
                                KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))) →
                                KhVec65536 (List (ℕ × KhFrac)) →
                                Option (KhVec65536 (List (ℕ × KhFrac)))
                              | 0, _, _, _, _, outRowsVec => some outRowsVec
                              | qRem + 1, qm, inLCache, inRCache, bCache, outRowsVec =>
                                  match Nat.beq qm 0 with
                                  | true => some outRowsVec
                                  | false =>
                                      let qId := khCtzBin 16 qm 0
                                      let qmNext := Nat.sub qm (Nat.shiftLeft 1 qId)
                                      match khPingBigNat qmNext with
                                      | none => none
                                      | some qm' =>
                                          match khVec65536Get quadVec qId with
                                          | (a1, jL, b1, jR, tgtBList) =>
                                              let a1Enc := khEncodeInt a1
                                              let b1Enc := khEncodeInt b1
                                              let midL1 := Nat.land (Nat.shiftRight (((khTrieGetFast midLMap a1Enc).getD (0, 0)).2) (Nat.shiftLeft jL 4)) 65535
                                              let midR1 := Nat.land (Nat.shiftRight (((khTrieGetFast midRMap b1Enc).getD (0, 0)).2) (Nat.shiftLeft jR 4)) 65535
                                              let a0 := Int.sub a1 1
                                              let a0Enc := khEncodeInt a0
                                              let inLStepOpt : Option (List (ℕ × KhCobLinComb) × KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb))))) :=
                                                match khIntLe hL_lo a0 && khIntLe (Int.add a0 1) hL_hi with
                                                | false => some ([], inLCache)
                                                | true =>
                                                    match khTrieGetFast inLCache a1Enc with
                                                    | some (some v) => some (khVec4096Get v jL, inLCache)
                                                    | some none => none
                                                    | none =>
                                                        let nTgtL := ((khTrieGetFast midLMap a1Enc).getD (0, 0)).1
                                                        match khBuildInDegVec nTgtL (khGetDiff TL a0) with
                                                        | none => none
                                                        | some v =>
                                                            match khStrictSetForceOpt (khReifyOpt khReifyVec16) inLCache a1Enc (some (some v)) with
                                                            | some inLC' => some (khVec4096Get v jL, inLC')
                                                            | none => none
                                              match inLStepOpt with
                                              | none => none
                                              | some (edgesL, inLCache1) =>
                                                  let ab0Key := Nat.lor (Nat.shiftLeft a0Enc 10) b1Enc
                                                  let ab0Trie := (khTrieGetFast pairBW ab0Key).getD .empty
                                                  let mwL0 := ((khTrieGetFast midLMap a0Enc).getD (0, 0)).2
                                                  let tgtBMask := khFoldlOpt khPingBigNat (fun m p => Nat.lor m (Nat.shiftLeft 1 p.1)) 0 tgtBList
                                                  match khFoldlOpt rfPairB
                                                    (fun st eL =>
                                                      match st, eL with
                                                      | (rAccV, bC), (iL, lc) =>
                                                          let srcBW := (khTrieGetFast ab0Trie (Nat.lor (Nat.shiftLeft iL 12) jR)).getD 0
                                                          match Nat.beq srcBW 0 with
                                                          | true => st
                                                          | false =>
                                                              let midL0 := Nat.land (Nat.shiftRight mwL0 (Nat.shiftLeft iL 4)) 65535
                                                              khFoldlOpt rfPairB
                                                                (fun st2 mc =>
                                                                  match st2, mc with
                                                                  | (rAV2, bC2), (mL, (pos, cn, cd)) =>
                                                                      let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                                                                      let s2 : ℤ := match pos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
                                                                      let bk1 := Nat.lor (Nat.shiftLeft midL0 16) (Nat.lor (Nat.shiftLeft midL1 8) midR1)
                                                                      match (match khTrieGet2Fast bC2 bk1 mL with
                                                                             | some ts => (ts, bC2)
                                                                             | none =>
                                                                                 let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec midL0) mL (khVec256Get mVec midL1) (khVec256Get mVec midR1)
                                                                                 let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                                                                                 (ts, khStrictSet2 rfTs bC2 bk1 mL (some ts))) with
                                                                      | (ts, bC3) =>
                                                                          let rAV3 := khFoldlOpt khReifyVec16 (fun rAV tr =>
                                                                            match tr with
                                                                            | (b0, b1_m, wt) =>
                                                                                let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
                                                                                match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
                                                                                | false => rAV
                                                                                | true =>
                                                                                    let sG := Nat.sub sG1 1
                                                                                    let dTr := khVec256Get rAV b1_m
                                                                                    let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                                                                                    let dTr' :=
                                                                                      match khIntEq nv 0 with
                                                                                      | true => khStrictSet khReifyInt dTr sG none
                                                                                      | false => khStrictSet khReifyInt dTr sG (some nv)
                                                                                    khVec256Set khReifyTrie rAV b1_m dTr') rAV2 ts
                                                                          (rAV3, bC3))
                                                                (rAccV, bC) lc)
                                                    (khVec256Const .empty, bCache) edgesL with
                                                  | (rAccV1, bCache1) =>
                                                      let b0Deg := Int.sub b1 1
                                                      let b0Enc := khEncodeInt b0Deg
                                                      let inRStepOpt : Option (List (ℕ × KhCobLinComb) × KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb))))) :=
                                                        match (khTrieGetFast midRMap b0Enc).isSome with
                                                        | false => some ([], inRCache)
                                                        | true =>
                                                            match khTrieGetFast inRCache b1Enc with
                                                            | some (some v) => some (khVec4096Get v jR, inRCache)
                                                            | some none => none
                                                            | none =>
                                                                let nTgtR := ((khTrieGetFast midRMap b1Enc).getD (0, 0)).1
                                                                match khBuildInDegVec nTgtR (khGetDiff TR b0Deg) with
                                                                | none => none
                                                                | some v =>
                                                                    match khStrictSetForceOpt (khReifyOpt khReifyVec16) inRCache b1Enc (some (some v)) with
                                                                    | some inRC' => some (khVec4096Get v jR, inRC')
                                                                    | none => none
                                                      match inRStepOpt with
                                                      | none => none
                                                      | some (edgesR, inRCache1) =>
                                                          let abRKey := Nat.lor (Nat.shiftLeft a1Enc 10) b0Enc
                                                          let abRTrie := (khTrieGetFast pairBW abRKey).getD .empty
                                                          let mwR0 := ((khTrieGetFast midRMap b0Enc).getD (0, 0)).2
                                                          let isEvenA1 := khIntEven a1
                                                          match khFoldlOpt rfPairB
                                                            (fun st eR =>
                                                              match st, eR with
                                                              | (rAccV, bC), (iR, lc) =>
                                                                  let srcBW := (khTrieGetFast abRTrie (Nat.lor (Nat.shiftLeft jL 12) iR)).getD 0
                                                                  match Nat.beq srcBW 0 with
                                                                  | true => st
                                                                  | false =>
                                                                      let midR0 := Nat.land (Nat.shiftRight mwR0 (Nat.shiftLeft iR 4)) 65535
                                                                      khFoldlOpt rfPairB
                                                                        (fun st2 mc =>
                                                                          match st2, mc with
                                                                          | (rAV2, bC2), (mR, (pos, cn, cd)) =>
                                                                              let effPos := khBoolEq isEvenA1 pos
                                                                              let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                                                                              let s2 : ℤ := match effPos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
                                                                              let bk1 := Nat.lor (Nat.shiftLeft midR0 16) (Nat.lor (Nat.shiftLeft midR1 8) midL1)
                                                                              match (match khTrieGet2Fast bC2 bk1 mR with
                                                                                     | some ts => (ts, bC2)
                                                                                     | none =>
                                                                                         let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec midR0) mR (khVec256Get mVec midR1) (khVec256Get mVec midL1)
                                                                                         let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                                                                                         (ts, khStrictSet2 rfTs bC2 bk1 mR (some ts))) with
                                                                              | (ts, bC3) =>
                                                                                  let rAV3 := khFoldlOpt khReifyVec16 (fun rAV tr =>
                                                                                    match tr with
                                                                                    | (b0, b1_m, wt) =>
                                                                                        let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
                                                                                        match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
                                                                                        | false => rAV
                                                                                        | true =>
                                                                                            let sG := Nat.sub sG1 1
                                                                                            let dTr := khVec256Get rAV b1_m
                                                                                            let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                                                                                            let dTr' :=
                                                                                              match khIntEq nv 0 with
                                                                                              | true => khStrictSet khReifyInt dTr sG none
                                                                                              | false => khStrictSet khReifyInt dTr sG (some nv)
                                                                                            khVec256Set khReifyTrie rAV b1_m dTr') rAV2 ts
                                                                                  (rAV3, bC3))
                                                                        (rAccV, bC) lc)
                                                            (rAccV1, bCache1) edgesR with
                                                          | (rAccV2, bCache2) =>
                                                              let rec storeTgtRows : List (ℕ × ℕ) → KhVec65536 (List (ℕ × KhFrac)) →
                                                                  Option (KhVec65536 (List (ℕ × KhFrac)))
                                                                | [], oVec => some oVec
                                                                | (b1_m, tG) :: bRest, oVec =>
                                                                    let dTr := khVec256Get rAccV2 b1_m
                                                                    match khTrieIsNil dTr with
                                                                    | true => storeTgtRows bRest oVec
                                                                    | false =>
                                                                        let rList := (khTrieToList dTr).map (fun kv =>
                                                                          match kv with
                                                                          | (sG, z2) =>
                                                                              let pos := khIntNonneg z2
                                                                              let mag := z2.natAbs
                                                                              let kf : KhFrac :=
                                                                                match Nat.beq (Nat.land mag 1) 0 with
                                                                                | true => (pos, Nat.shiftRight mag 1, 1)
                                                                                | false => (pos, mag, 2)
                                                                              (sG, kf))
                                                                        match khVec65536SetOpt rfRow oVec tG rList with
                                                                        | some oVec' => storeTgtRows bRest oVec'
                                                                        | none => none
                                                              match storeTgtRows tgtBList outRowsVec with
                                                              | some outRowsVec' =>
                                                                  quadEvalLoop qRem qm' inLCache1 inRCache1 bCache2 outRowsVec'
                                                              | none => none
                            match quadEvalLoop nQuads qMask .empty .empty .empty (khVec65536Const []) with
                            | some outRowsVec =>
                                reqRows.map (fun r =>
                                  match Nat.ble (Nat.add r 1) nDst with
                                  | true => khVec65536Get outRowsVec r
                                  | false => [])
                            | none =>
                                let E := khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid
                                let tr := match isOut with | false => E.dInByTgt | true => E.dOutByTgt
                                reqRows.map (fun r => (khTrieGet tr r).getD [])
                      { n0 := n0, n1 := n1, n2 := n2,
                        evalInRows := evalBatch false n1 nQ1 quadVec1 gidToQ1,
                        evalOutRows := evalBatch true n2 nQ2 quadVec2 gidToQ2 }
          | _, _ => fallback ()

def khRangeOffsetAux : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, hi, acc =>
      let prev := Nat.sub hi 1
      match khReifyNat prev with
      | some p' => khRangeOffsetAux k p' (p' :: acc)
      | none => khRangeOffsetAux k prev (prev :: acc)


def khRangeOffset (lo len : ℕ) : List ℕ :=
  khRangeOffsetAux len (Nat.add lo len) []


def khScaleFracInt : KhFrac → ℤ
  | (pos, n, d) =>
      let mag : ℕ := match Nat.beq d 1 with | true => Nat.mul 2 n | false => n
      match pos with | true => Int.ofNat mag | false => Int.neg (Int.ofNat mag)


def khDecodeXVecLoop (n1 : ℕ) : ℕ → ℕ → List ℕ → KhVec65536 ℤ → KhVec65536 ℤ
  | 0, _, _, xVec => xVec
  | cnt + 1, prevJ, dj :: vCode :: rest, xVec =>
      let j := Nat.add prevJ dj
      let pos := Nat.beq (Nat.land vCode 1) 1
      let mag := Nat.shiftRight vCode 1
      let zVal : ℤ := match pos with | true => Int.ofNat mag | false => Int.neg (Int.ofNat mag)
      let xOpt : Option (KhVec65536 ℤ) :=
        match Nat.ble (Nat.add j 1) n1 && Nat.ble (Nat.add j 1) 65536 with
        | true => khVec65536SetOpt khPingBigInt xVec j zVal
        | false => some xVec
      match xOpt, khReifyNat (Nat.add j 1) with
      | some xVec', some nextJ => khDecodeXVecLoop n1 cnt nextJ rest xVec'
      | _, _ => xVec
  | _, _, _, xVec => xVec


def khDecodeXVecWords (n1 : ℕ) (xWords : List ℕ) : KhVec65536 ℤ :=
  match khDecodeVarintsWords xWords with
  | cnt :: rest => khDecodeXVecLoop n1 cnt 0 rest (khVec65536Const 0)
  | [] => khVec65536Const 0


def khCheckIntCohDualPart (L : KhLazyThreeTerm) (scale : ℕ) (xVec : KhVec65536 ℤ)
    (w1 w2 pivCol : ℕ) : Bool :=
  Nat.ble 1 scale && Nat.ble L.n1 65536 &&
  Nat.ble (Nat.add w1 1) L.n1 && Nat.ble (Nat.add w2 1) L.n1 &&
  !Nat.beq w1 w2 && Nat.ble (Nat.add pivCol 1) L.n0 &&
  (match L.evalInRows [w1, w2] with
   | [[(c1, f1)], [(c2, f2)]] =>
       Nat.beq c1 pivCol && khFracEqBool f1 khFracOne &&
       Nat.beq c2 pivCol && khFracEqBool f2 khFracNegOne
   | _ => false) &&
  !khIntEq (Int.add (khVec65536Get xVec w1) (khVec65536Get xVec w2)) 0


def khCheckIntCohOutSlice (L : KhLazyThreeTerm) (xVec : KhVec65536 ℤ) (lo len : ℕ) : Bool :=
  let rows := L.evalOutRows (khRangeOffset lo len)
  Nat.beq rows.length len &&
  rows.all (fun r =>
    r.all (fun p =>
      match p with
      | (_, (_, cn, cd)) => !Nat.beq cn 0 && (Nat.beq cd 1 || Nat.beq cd 2)) &&
    let dot : ℤ := khFoldlOpt khPingBigInt (fun acc p =>
      match p with
      | (j, c) =>
          match Nat.ble (Nat.add j 1) L.n1 with
          | true => Int.add acc (Int.mul (khScaleFracInt c) (khVec65536Get xVec j))
          | false => acc) 0 r
    khIntEq dot 0)


def khCheckIntCohWitnessLazy (L : KhLazyThreeTerm) (scale : ℕ) (xWords : List ℕ)
    (w1 w2 pivCol : ℕ) : Bool :=
  let xVec := khDecodeXVecWords L.n1 xWords
  khCheckIntCohDualPart L scale xVec w1 w2 pivCol &&
  let nSlices := Nat.div (Nat.add L.n2 3299) 3300
  (List.range nSlices).all (fun s =>
    let lo := Nat.mul s 3300
    khCheckIntCohOutSlice L xVec lo (min 3300 (Nat.sub L.n2 lo)))


def khIsStrictIncBelow (bound : ℕ) : List ℕ → Bool
  | [] => true
  | [i] => Nat.ble (Nat.add i 1) bound
  | i :: j :: rest => Nat.ble (Nat.add i 1) j && khIsStrictIncBelow bound (j :: rest)


def khGf3AddBits (a1 a2 b1 b2 : ℕ) : ℕ × ℕ :=
  let bNz := Nat.lor b1 b2
  let aNz := Nat.lor a1 a2
  (Nat.lor (Nat.lor (Nat.xor a1 (Nat.land a1 bNz)) (Nat.xor b1 (Nat.land b1 aNz))) (Nat.land a2 b2),
   Nat.lor (Nat.lor (Nat.xor a2 (Nat.land a2 bNz)) (Nat.xor b2 (Nat.land b2 aNz))) (Nat.land a1 b1))


def khGf3EntryVal : KhFrac → ℕ
  | (pos, n, den) =>
      let dInv := match Nat.beq den 1 with | true => 1 | false => 2
      let raw := Nat.mod (Nat.mul (Nat.mod n 3) dInv) 3
      match Nat.beq raw 0 with
      | true => 0
      | false => match pos with | true => raw | false => Nat.sub 3 raw


def khGf3ReduceSubmatRow (i : ℕ) (basis : KhVec65536 (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, b1, b2 =>
      let nz := Nat.lor b1 b2
      match Nat.beq nz 0 with
      | true => none
      | false =>
          let lsb := khCtzBin 15 nz 0
          match Nat.beq lsb i with
          | true =>
              let normPair :=
                match khTestBitFast b2 i with
                | true => (b2, b1)
                | false => (b1, b2)
              khReifyPair khPingBigNat khPingBigNat normPair
          | false =>
              match Nat.ble (Nat.add lsb 1) i with
              | false => none
              | true =>
                  match khVec65536Get basis lsb with
                  | (pb1, pb2) =>
                      match (match khTestBitFast b1 lsb with
                             | true => khGf3AddBits b1 b2 pb2 pb1
                             | false => khGf3AddBits b1 b2 pb1 pb2) with
                      | (nb1, nb2) =>
                          match khPingBigNat nb1, khPingBigNat nb2 with
                          | some f1, some f2 => khGf3ReduceSubmatRow i basis fuel f1 f2
                          | _, _ => none


def khCheckGf3SubmatFullRank (nSrc nDst : ℕ)
    (evalRows : List ℕ → List (List (ℕ × KhFrac))) (pivWords : List ℕ) : Option ℕ :=
  match khDecodeVarintsWords pivWords with
  | [] => some 0
  | 0 :: [] => some 0
  | r :: rest =>
      match Nat.ble r 32768 && Nat.ble nSrc 65536 with
      | false => none
      | true =>
          let pivRows := rest.take r
          let pivCols := (rest.drop r).take r
          match Nat.beq pivRows.length r && Nat.beq pivCols.length r with
          | false => none
          | true =>
              let rec checkNodupRows : List ℕ → ℕ → Bool
                | [], _ => true
                | x :: xs, seen =>
                    match Nat.ble (Nat.add x 1) nDst && !khTestBitFast seen x with
                    | false => false
                    | true =>
                        match khPingBigNat (Nat.lor seen (Nat.shiftLeft 1 x)) with
                        | some seen' => checkNodupRows xs seen'
                        | none => false
              match checkNodupRows pivRows 0 with
              | false => none
              | true =>
                  let rec buildColMap : ℕ → List ℕ → KhVec65536 ℕ → Option (KhVec65536 ℕ)
                    | _, [], cmap => some cmap
                    | j, c :: cs, cmap =>
                        match Nat.ble (Nat.add c 1) nSrc && Nat.beq (khVec65536Get cmap c) 0 with
                        | false => none
                        | true =>
                            match khVec65536SetOpt khReifyNat cmap c (Nat.add j 1), khReifyNat (Nat.add j 1) with
                            | some cmap', some j' => buildColMap j' cs cmap'
                            | _, _ => none
                  match buildColMap 0 pivCols (khVec65536Const 0) with
                  | none => none
                  | some colMap =>
                      let subRows := evalRows pivRows
                      match Nat.beq subRows.length r with
                      | false => none
                      | true =>
                          let rec elimLoop : ℕ → List (List (ℕ × KhFrac)) → KhVec65536 (ℕ × ℕ) → Bool
                            | _, [], _ => true
                            | i, row :: rs, basis =>
                                let okRow :=
                                  khIsStrictIncBelow nSrc (sortNatListFast (row.map Prod.fst)) &&
                                  row.all (fun p =>
                                    match p with
                                    | (_, (_, cn, cd)) => !Nat.beq cn 0 && (Nat.beq cd 1 || Nat.beq cd 2))
                                match okRow with
                                | false => false
                                | true =>
                                    match khFoldlOpt (khReifyPair khPingBigNat khPingBigNat)
                                      (fun bp entry =>
                                        match bp, entry with
                                        | (b1, b2), (origC, kf) =>
                                            let j1 := khVec65536Get colMap origC
                                            match Nat.beq j1 0 with
                                            | true => bp
                                            | false =>
                                                let j := Nat.sub j1 1
                                                let v := khGf3EntryVal kf
                                                match Nat.beq v 1 with
                                                | true => (Nat.lor b1 (Nat.shiftLeft 1 j), b2)
                                                | false =>
                                                    match Nat.beq v 2 with
                                                    | true => (b1, Nat.lor b2 (Nat.shiftLeft 1 j))
                                                    | false => bp)
                                      (0, 0) row with
                                    | (b1, b2) =>
                                        match khGf3ReduceSubmatRow i basis (Nat.add i 1) b1 b2 with
                                        | none => false
                                        | some normP =>
                                            match khVec65536SetOpt (khReifyPair khPingBigNat khPingBigNat) basis i normP,
                                                  khReifyNat (Nat.add i 1) with
                                            | some basis', some i' => elimLoop i' rs basis'
                                            | _, _ => false
                          match elimLoop 0 subRows (khVec65536Const (0, 0)) with
                          | true => some r
                          | false => none


def khZeroRow32 (n0 : ℕ) : ℕ :=
  khFoldlOpt khPingBigNat (fun acc i =>
    Nat.lor acc (Nat.shiftLeft 1073741824 (Nat.shiftLeft i 5))) 0 (List.range n0)


def khPackInRowsSimd32 (n0 n1 : ℕ) (inRows : List (List (ℕ × KhFrac))) :
    Option (ℕ × KhVec65536 ℕ) :=
  match Nat.ble n0 16384 && Nat.ble n1 65536 && Nat.beq inRows.length n1 with
  | false => none
  | true =>
      let z32 := khZeroRow32 n0
      let rec packLoop : ℕ → List (List (ℕ × KhFrac)) → KhVec65536 ℕ → Option (KhVec65536 ℕ)
        | _, [], vec => some vec
        | j, row :: rs, vec =>
            match khIsStrictIncBelow n0 (sortNatListFast (row.map Prod.fst)) with
            | false => none
            | true =>
                let rec entryLoop : List (ℕ × KhFrac) → ℕ → Option ℕ
                  | [], w => khPingBigNat w
                  | (i, (pos, cn, cd)) :: es, w =>
                      match !Nat.beq cn 0 && (Nat.beq cd 1 || Nat.beq cd 2) with
                      | false => none
                      | true =>
                          let mag := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                          match Nat.ble mag 255 with
                          | false => none
                          | true =>
                              let sh := Nat.shiftLeft i 5
                              let w' :=
                                match pos with
                                | true => Nat.add w (Nat.shiftLeft mag sh)
                                | false => Nat.sub w (Nat.shiftLeft mag sh)
                              match khPingBigNat w' with
                              | some wF => entryLoop es wF
                              | none => none
                match entryLoop row z32 with
                | none => none
                | some wRow =>
                    match khVec65536SetOpt khPingBigNat vec j wRow, khReifyNat (Nat.add j 1) with
                    | some vec', some j' => packLoop j' rs vec'
                    | _, _ => none
      match packLoop 0 inRows (khVec65536Const z32) with
      | none => none
      | some inVec => some (z32, inVec)


def khCheckD2SimdSlice (n1 z32 : ℕ) (inVec : KhVec65536 ℕ)
    (outSlice : List (List (ℕ × KhFrac))) : Bool :=
  outSlice.all (fun outRow =>
    khIsStrictIncBelow n1 (sortNatListFast (outRow.map Prod.fst)) &&
    let rec foldOut : List (ℕ × KhFrac) → ℕ → ℕ → Bool
      | [], rowSum, _ => Nat.beq rowSum z32
      | (j, (pos, cn, cd)) :: rest, rowSum, absSum =>
          match !Nat.beq cn 0 && (Nat.beq cd 1 || Nat.beq cd 2) with
          | false => false
          | true =>
              let mag := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
              let absSum' := Nat.add absSum mag
              match Nat.ble absSum' 2000000 with
              | false => false
              | true =>
                  let inW := khVec65536Get inVec j
                  let rowSum' :=
                    match pos with
                    | true => Nat.sub (Nat.add rowSum (Nat.mul mag inW)) (Nat.mul mag z32)
                    | false => Nat.sub (Nat.add rowSum (Nat.mul mag z32)) (Nat.mul mag inW)
                  match khPingBigNat rowSum', khReifyNat absSum' with
                  | some rsF, some asF => foldOut rest rsF asF
                  | _, _ => false
    foldOut outRow z32 0)


def khCheckExactSubmatLazy (L : KhLazyThreeTerm) (pivInWords pivOutWords : List ℕ) : Bool :=
  match Nat.beq L.n1 0 with
  | true => true
  | false =>
      let okD2 : Bool :=
        match Nat.beq L.n0 0 || Nat.beq L.n2 0 with
        | true => true
        | false =>
            let inRows := L.evalInRows (khRangeOffset 0 L.n1)
            match khPackInRowsSimd32 L.n0 L.n1 inRows with
            | none => false
            | some (z32, inVec) =>
                let nSlices := Nat.div (Nat.add L.n2 4999) 5000
                (List.range nSlices).all (fun s =>
                  let lo := Nat.mul s 5000
                  let len := min 5000 (Nat.sub L.n2 lo)
                  khCheckD2SimdSlice L.n1 z32 inVec (L.evalOutRows (khRangeOffset lo len)))
      okD2 &&
      match khCheckGf3SubmatFullRank L.n0 L.n1 L.evalInRows pivInWords,
            khCheckGf3SubmatFullRank L.n1 L.n2 L.evalOutRows pivOutWords with
      | some rIn, some rOut => Nat.beq (Nat.add rIn rOut) L.n1
      | _, _ => false


def khDecodeSparseRowEntries : ℕ → List ℕ → List (ℕ × KhFrac) → (List (ℕ × KhFrac) × List ℕ)
  | 0, rest, acc => (acc.reverse, rest)
  | k + 1, sG :: code :: rest, acc =>
      let pos := Nat.beq (Nat.land code 1) 1
      let den := match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with | true => 1 | false => 2
      let num := Nat.shiftRight code 2
      match khReifyFrac (pos, num, den) with
      | some kf => khDecodeSparseRowEntries k rest ((sG, kf) :: acc)
      | none => khDecodeSparseRowEntries k rest ((sG, (pos, num, den)) :: acc)
  | _, rest, acc => (acc.reverse, rest)


def khDecodeSparseRowsLoop : ℕ → List ℕ → KhVec65536 (List (ℕ × KhFrac)) → KhVec65536 (List (ℕ × KhFrac))
  | 0, _, vec => vec
  | cnt + 1, tG :: rLen :: rest, vec =>
      match khDecodeSparseRowEntries rLen rest [] with
      | (rList, rest') =>
          let rfR := khReifyList (khReifyPair khReifyNat khReifyFrac)
          match khVec65536SetOpt rfR vec tG rList with
          | some vec' => khDecodeSparseRowsLoop cnt rest' vec'
          | none => vec
  | _, _, vec => vec


def khMatRowsEqBool : List (List (ℕ × KhFrac)) → List (List (ℕ × KhFrac)) → Bool
  | [], [] => true
  | r1 :: xs, r2 :: ys => khLcEqBool r1 r2 && khMatRowsEqBool xs ys
  | _, _ => false


def khHashMatchingExact : KhMatching → ℕ
  | [] => 0
  | (u, v) :: rest =>
      Nat.lor (Nat.shiftLeft (khHashMatchingExact rest) 16)
        (Nat.lor (Nat.shiftLeft (Nat.land u 255) 8) (Nat.land v 255))


def khGroupExtremaLoop (isMax : Bool) :
    List (KhMatching × ℤ) → KhNatTrie (KhMatching × ℤ) → Option (KhNatTrie (KhMatching × ℤ))
  | [], tr => some tr
  | (M, q) :: rest, tr =>
      match khPingBigNat (khHashMatchingExact M) with
      | none => none
      | some kF =>
          let rfMQ := khReifyPair khReifyMatching khReifyInt
          match khTrieGetFast tr kF with
          | none =>
              match khStrictSetForceOpt rfMQ tr kF (some (M, q)) with
              | some tr' => khGroupExtremaLoop isMax rest tr'
              | none => none
          | some (M0, q0) =>
              match khMatchingEq M0 M with
              | false => none
              | true =>
                  let qNew :=
                    match isMax with
                    | true => match khIntLe q q0 with | true => q0 | false => q
                    | false => match khIntLe q0 q with | true => q0 | false => q
                  match khStrictSetForceOpt rfMQ tr kF (some (M0, qNew)) with
                  | some tr' => khGroupExtremaLoop isMax rest tr'
                  | none => none


def khGroupExtremaObjs (isMax : Bool) (objs : List (KhMatching × ℤ)) : Option (List (KhMatching × ℤ)) :=
  match khGroupExtremaLoop isMax objs .empty with
  | some tr => some ((khTrieToList tr).map Prod.snd)
  | none => none


def khCheckQBoundPairsR (isUpper : Bool) (mL : KhMatching) (qL : ℤ) (kL : ℕ) :
    List (KhMatching × ℤ) → KhNatTrie (KhMatching × KhMatching × ℕ) →
    Option (KhNatTrie (KhMatching × KhMatching × ℕ))
  | [], cycC => some cycC
  | (mR, qR) :: restR, cycC =>
      match khPingBigNat (Nat.lor (Nat.shiftLeft kL 96) (khHashMatchingExact mR)) with
      | none => none
      | some kpF =>
          let cStepOpt : Option (ℕ × KhNatTrie (KhMatching × KhMatching × ℕ)) :=
            match khTrieGetFast cycC kpF with
            | some (m0, m1, cCached) =>
                match khMatchingEq m0 mL && khMatchingEq m1 mR with
                | true => some (cCached, cycC)
                | false => none
            | none =>
                let cVal := (khCyclesOfMatchings mL mR).length
                let rfMMN := khReifyPair khReifyMatching (khReifyPair khReifyMatching khReifyNat)
                match khReifyNat cVal with
                | none => none
                | some cF =>
                    match khStrictSetForceOpt rfMMN cycC kpF (some (mL, mR, cF)) with
                    | some cycC' => some (cF, cycC')
                    | none => none
          match cStepOpt with
          | none => none
          | some (c, cycC1) =>
              let ok :=
                match isUpper with
                | true => khIntLe (Int.add (Int.add qL qR) (Int.ofNat c)) 11
                | false => khIntLe (-5) (Int.sub (Int.add qL qR) (Int.ofNat c))
              match ok with
              | true => khCheckQBoundPairsR isUpper mL qL kL restR cycC1
              | false => none


def khCheckQBoundPairsL (isUpper : Bool) (grpR : List (KhMatching × ℤ)) :
    List (KhMatching × ℤ) → KhNatTrie (KhMatching × KhMatching × ℕ) →
    Option (KhNatTrie (KhMatching × KhMatching × ℕ))
  | [], cycC => some cycC
  | (mL, qL) :: restL, cycC =>
      match khPingBigNat (khHashMatchingExact mL) with
      | none => none
      | some kLF =>
          match khCheckQBoundPairsR isUpper mL qL kLF grpR cycC with
          | some cycC' => khCheckQBoundPairsL isUpper grpR restL cycC'
          | none => none


def khCheckPairQBoundsRLoop (dL : KhTangleDeg) :
    List KhTangleDeg → KhNatTrie (KhMatching × KhMatching × ℕ) →
    Option (KhNatTrie (KhMatching × KhMatching × ℕ))
  | [], cycC => some cycC
  | dR :: restR, cycC =>
      let h := Int.add dL.h dR.h
      match khIntEq h 1 with
      | true =>
          match khGroupExtremaObjs true dL.objs, khGroupExtremaObjs true dR.objs with
          | some grpL, some grpR =>
              match khCheckQBoundPairsL true grpR grpL cycC with
              | some cycC' => khCheckPairQBoundsRLoop dL restR cycC'
              | none => none
          | _, _ => none
      | false =>
          match khIntEq h (-1) with
          | true =>
              match khGroupExtremaObjs false dL.objs, khGroupExtremaObjs false dR.objs with
              | some grpL, some grpR =>
                  match khCheckQBoundPairsL false grpR grpL cycC with
                  | some cycC' => khCheckPairQBoundsRLoop dL restR cycC'
                  | none => none
              | _, _ => none
          | false => khCheckPairQBoundsRLoop dL restR cycC


def khCheckPairQBoundsLLoop (degsR : List KhTangleDeg) :
    List KhTangleDeg → KhNatTrie (KhMatching × KhMatching × ℕ) →
    Option (KhNatTrie (KhMatching × KhMatching × ℕ))
  | [], cycC => some cycC
  | dL :: restL, cycC =>
      match khCheckPairQBoundsRLoop dL degsR cycC with
      | some cycC' => khCheckPairQBoundsLLoop degsR restL cycC'
      | none => none


def khCheckPairQBoundsBool (TL TR : KhTangleComplex) (hL_lo hL_hi : ℤ) : Bool :=
  let degsL := TL.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)
  khIsStrictIncInt (degsL.map KhTangleDeg.h) &&
  khIsStrictIncInt (TR.degs.map KhTangleDeg.h) &&
  (khCheckPairQBoundsLLoop TR.degs degsL .empty).isSome

def piccirilloTR5Words : List ℕ :=
[
  42, 0x2c50e60a60eb07d0bf071076442d8b141a83ac3982fc2d82981f41d81c512ca, 42, 0xc510b62c50b60a60eb07d0bf07107644398b143982982fc1f43ac1c41d910b6,
  42, 0xac1d81c510e62c50eb07d0e60760bf0710a6442d8b143982983ac1f42fc1d81, 42, 0xfc1f43ac1c41d910e62c50e60a60bf0760eb07107d442d8b142d82982fc1f43,
  42, 0xfc1f43981d83ac1c429910b62c50e60a60bf07d0eb076071442d8b142d82982, 42, 0x98b142d82983ac1f43981d82fc1c512c50bf0a60eb07d0e6076071442d8b142,
  42, 0x71443acb143ac1f42d81d82fc1c429910e62c50b60a60eb07d0bf076071443, 42, 0xeb07107d442d8b142d82982fc1d83ac1c41f510e62c50b60a60bf07d0e6076,
  42, 0xbf07d0e60760eb07144b143ac2982fc1f43981d81c510b62c50bf0a60e6076, 42, 0xb60a60eb07d0e6076071442fcb142fc1f42d81d83ac1c429910e62c50b60a6,
  42, 0xb62c50b60a60e60760eb07107d442fcb142d82982fc1f43981c41d910eb2c5, 42, 0xc41d910b62c50bf0a60eb07d0b607607144398b142fc2983ac1f43981c41d91,
  42, 0xf42d81d81c510e62c50bf0a60b60760eb07107d44398b142fc2983981f43ac1, 42, 0x983ac1f43981c41d910bf2c50eb0a60bf07d0e6071076442d8b143ac2982fc1,
  42, 0x142fc2982d81f43ac1c41d910e62c50bf0a60eb07d0b607107644398b142d82, 42, 0x44398b142d82983981f43ac1c41d910bf2c50bf0a60e607d0eb076071442d8b,
  42, 0x760eb07144b142fc2983ac1f43981d82d81c512c50eb0a60bf07d0b6071076, 42, 0x7d0e60760b607144b142d82983981f43ac1d81c510bf2c50bf0a60b607d0e6,
  42, 0xa60b607d0e6076071443acb142fc2982d81f43ac1d81c510e62c50eb0a60bf, 42, 0x2022022100900014400490012000418c2fc2982d81f43981c41d910eb2c50bf,
  42, 0x102242250098001202248088048089108204241204089109402204208089109, 42, 0x89109404208210089089102208250088049089208404201204248250109088,
  42, 0x201242204248108048102241202244250109049091108208405241210089049, 42, 0x241202244208109049109208404201208089209402201244208210109049202,
  42, 0x100041fc0041f8d241242248210109049089109204201202204208108088202, 42, 0x1000040800c10410800040050a01428040a00c28020a004507f003041042000,
  42, 0x1c28462828001c10c01401040c01c0141040184041180240080204101181080, 42, 0x1001c114004128608100600a0a11c284e0a134284c0a12c284a0a12428480a1,
  42, 0x1412412800870802c038e34014028108130010100924d1c00c1241041301206, 42, 0x3001002061513411402401801010060413411502413012010061801c00c034f,
  42, 0x2883061c11c12c10c13823421402411012092000c10401801040c01c72c1280, 42, 0xa33028940a32828930a32028920a24428c60a240288f3c28411c02c0240180,
  42, 0x824804f04d01500500900104e1424840102803c28950a31c28cd0a32c28c0, 42, 0x5014c04700b00504900104e0160064c800028410f00905104124e05604a052,
  42, 0x804024604705305505101204c01405020a05304304200010204b00d045012, 42, 0x8200c0042c80103ce0130050010060140042801c100720b50504904600a004,
  42, 0x4901100a14504f04d00901104401018904f00708b0150452c900e55604604a, 42, 0x130c900e05618658a01400824304700b00305504901600204404824d007043,
  42, 0x3c28d60a44170a204f05304d04e04600a01204c04024701504e05404810b04b, 42, 0x829140a45029180a45c29130a44429050a44829010a44429130a43c29010a4,
  42, 0x5001006064010c04410401810810060170a45429020a41029030a41029030a4, 42, 0x73015c15802804845010c05401410401051012c0341281084200541380580,
  42, 0x3c05801814805004064810c03405406410410801070814c0241441481600400, 42, 0x3812c04c03412403803065812c14412814812051803c01c0241281480306281,
  42, 0x3803042405401415804844402c40c114064118a0860402c04c1540641480086, 42, 0x1c05400404806014063415c04c03415406415865405c00401811041401c0540,
  42, 0x20100a1c13c15c01c03842c15416404405802054c13415801811012010060c0, 42, 0x5829560a56829596828c00c05403005004053c13c1341141240380180281101,
  42, 0x28294a0a52429470a51c294e0a53829490a57029480a56c29490a51829470a5, 42, 0xc044104108110020000801a0a530295e0a53429400a530294b0a574294a0a5,
  42, 0x1003c14c04410411812804076012c11800802042003c02425004010054031c1, 42, 0x4801050803412401853043013c14c13411413035065031c14c0140040180206,
  42, 0x71811c00d73803005012062801c10c14413801813025004084811c10c1181, 42, 0x50401c14c13413812853804c14413801825012065831c10c0147381500200,
  42, 0x5056411c12414412803012062404403814810803005014074400c0040181401, 42, 0x2c11805001012063411c04d91803014055581c00c01812041401c12c4181481,
  42, 0x2804041c02c138048c3042c04c14404803015011064c01c01403000040c21c0, 42, 0x9900a60600a67c29905429001c134025b3815053c14c039a5004045c0240380,
  42, 0x9980a60630a72429920a73829850a60620a64429810a71829cc0a6482981842, 42, 0xd00500600a7501d000f00370504604a0480001c05429cd0a60829940a65c2,
  42, 0x1011404700904100e0020440481c404f7870c30c500904100e04820808f003, 42, 0x4600230419200f04708500900104204401020200900a04c04410c04f00e008,
  42, 0x4a00c04818e00300900e04604401018600704b04304d00a04c18a00f043045, 42, 0x801018900d04500104e00a0440501d100d04900104e05000018100f047045,
  42, 0x5020300f00b04304e14c00818d04f0070497cc0040080401c500f00b04614a, 42, 0xc42401810812062c23c11c00c03493801803074c13c00c1805041006004048,
  42, 0x9c19429d90a70644429412c13433811812834000073c11c10c11401841c11c0, 42, 0x602a040a80829de0a84829c1982a110a8142a130a8042a030a8402a140a83c2,
  42, 0x1c02812000042001403812813010054001c02c03400413801800800080110a8, 42, 0x1412410403811810811080801c02c03401801012063000c1341140041105100,
  42, 0x90403c11c13411403053803c01412410403851802c02400412812052840c0, 42, 0x4200404804018500700304504900600a18904700304908100e046061080301,
  42, 0x3002072c01411811000040c03c12c234114004038018008188c04028d04100e, 42, 0xa9282a5a4029803c13403812043c03c12401800802051c11c62c0341381280,
  42, 0x2a4a0a92c2a5e0a90660a96c2a480a9242a470a91c2a4c0a9582a41942a59, 42, 0x3410412800813063001c11811010041002411002010042000410810030100a9,
  42, 0x53813411401810801051811410402802042810c12411800813000060802c1, 42, 0x1043401c13411410441410c11402402042402c00c10410040411c02c1300201,
  42, 0x3033c01402412800811051c12c02811002042c01c10c11411840c11c02c0340, 42, 0x620aa042a910aa502a81842a850aa482a81802a9f0aa602a903829c0340240,
  42, 0x10020430014018000310014008020320008010100300e0aa082a970aa0630aa, 42, 0x2032400c10400830401c11811031800c01812032800c10411000040811c00c1,
  42, 0x1400831c00c00810032c10400801030c01c10c1183340140040183140180101, 42, 0x1000080242adc0ab742ac70ab382ad90ab782aca0ab0670ab064242a001c0,
  42, 0x1042083003040085001000081043041086002000082001042084043042088, 42, 0x42a800010c10010410010800010040ac542b170ac7c2b01a040a9043042087,
  5, 0xad069
]


def piccirilloTL5Step30Words_seg1 : List ℕ :=
[
  42, 0xe407d0eb078064781c510a62860f00eb0e40bf0b30a607d07807106479128c, 42, 0x7d0eb078064781c510a62860bf0b30e407d0eb0710a6781e110642860bf0b3,
  42, 0xe4078064781c510a62860e40b30bf07d0eb0710a6781e110642860e40b30bf, 42, 0x710b3781f510642860bf0b30e40780eb0710a6781f510642860bf0b30eb07d,
  42, 0x64781c510b32860bf0b30e407d0eb0780a6781c510642860e40a60bf0780eb, 42, 0x781c510a62860bf0b30e407d0eb071064781e110a62860e40a60eb07d0bf078,
  42, 0xc510642860e40b30bf0780eb0710a6781f510642860e40b30eb07d0bf078064, 42, 0x642860e40b30bf07d0eb071064781e110a62860e40b30bf07d0eb0780a6781,
  42, 0x2860bf0b30e40780eb071064781f510a62860bf0b30eb07d0e40780a6781c51, 42, 0xe40a60bf0780eb071064781f510b32860e40a60bf07d0eb0710b3781e11064,
  42, 0xa60eb07d0bf0780b3781c510642860bf0a60e40780eb0710b3781f51064286, 42, 0xeb07d0e4078064781c510b32860e40a60bf07d0eb078064781c510b32860e4,
  42, 0x780eb071064781f510a62860e40b30eb07d0bf0780a6781c510642860bf0a6, 42, 0xeb0710b37829910642860e40a60bf07d0eb071064781e110b32860e40b30bf,
  42, 0x71078781f510642860bf0a60e407d0eb0710b3781e110642860bf07d0e4078, 42, 0xb3781c510642860bf0a60e40780eb071064781f510b32860e40b30bf0a60eb,
  42, 0x781c510782860bf0a60eb07d0e40780b3781c510642860e40a60bf07d0eb078, 42, 0xc510b32860eb0a60bf07d0e4078064781c510b32860e40b30bf0a60eb07d064,
  42, 0x642860eb07d0bf0710e40640b3781e110a62860bf0a60e407d0eb078064781, 42, 0x2860e40b30bf0a60eb071064781f510782860e40b30bf07d0eb071078782991,
  42, 0xbf07d0e40780eb0710a6782cd10642860e40b30eb0a60bf07d064781c51078, 42, 0xa60eb07d0bf0710b3781e110642860eb07d0e40780bf0710b37819110a6286,
  42, 0xe407d0eb071064781e110b32860bf07d0e40780eb0710647829910b32860e4, 42, 0x7d0e40780b3781c510642860e40b30bf0a60eb07107d781e110642860bf0a6,
  42, 0xeb07d078781c510642860bf0a60e407d0eb0780b3781c510642860eb0a60bf, 42, 0x78064781c5107d2860eb0b30bf07d0e4078064781c510a62860e40b30bf0a6,
  42, 0xb3781e110a62860eb07d0bf0780e40640b3781c510a62860e40b30bf0a60eb, 42, 0x781e110a62860e40b30eb07d0bf071064781e110a62860bf07d0eb0710e4064,
  42, 0x9910782860e40b30eb07d0bf0710787819110a62860eb07d0e40710bf0640b3, 42, 0x642860e40b30eb0a60bf07d078781c510642860e40b30bf07d0eb071064782,
  42, 0x2860eb07d0e40780bf0710b37829910642860e40b30bf0a60eb07807d781c51, 42, 0xbf07d0e40780eb0710b37819110a62860bf0a60e40780eb07107d782cd1064,
  42, 0x7d0e40780bf0640b3781c510a62860eb07d0e40780bf071064782cd10a6286, 42, 0xeb07d0e40710b3781e110642860e40a60eb07d0bf071064781e110b32860eb,
  42, 0x780eb071064782cd10a62860e40b30eb07d0bf0710a6781e110642860bf0a6, 42, 0xe40640b3781f510a62860e40b30bf0a60eb071064781e1107d2860bf07d0e4,
  42, 0x78064781c5107d2860eb0b30bf07d0e40780a6781c510642860bf0780eb071, 42, 0xb3781e110a62860bf07d0eb0780e40640b3781c510a62860eb0b30bf0a60e4,
  42, 0x781e110a62860bf0b30eb07d0e4071064781e110a62860e407d0eb0710bf064, 42, 0x9910642860bf07d0e40710eb0640b3781e110a62860e40b30eb07d0bf064071,
  42, 0xa62860e40b30bf07d0eb0710787819110a62860e40b30eb07d0bf071078782, 42, 0x2860e40b30bf07d0eb064071781e110a62860e40b30eb07d0bf064078781c51,
  42, 0xeb07d0e40780bf0710a6782cd10642860eb07d0e40780bf0710647829910b3, 42, 0x7d0e40780bf064071782cd10a62860e40780eb0710bf0640b3781f510a6286,
  42, 0xbf07d0e40710b3781e110642860bf07d0e40780eb0640b3781c510a62860eb, 42, 0xa60eb07d071781e110642860bf0b30eb07d0e40710a6781e110642860eb0a6,
  42, 0xeb071064782cd107d2860bf0a60eb07d0e4071064781e110b32860e40b30bf, 42, 0x640b3781c510a62860eb0b30bf0a60e407807d781c510642860bf0a60e4078,
  42, 0x7d781e110a62860eb0b30bf07d0e4071064781e110a62860e407d0eb0780bf, 42, 0x781f510a62860e40b30eb07d0bf0710647829910782860e40b30eb0710bf064,
  42, 0xe110642860e40b30bf07d0eb064078781c510a62860e40b30eb0710bf064078, 42, 0x642860e40b30bf0a60eb07d064781e110712860e40b30eb0a60bf07d071781,
  42, 0x2860e40780eb0710bf06407d782cd10a62860bf0a60eb07d0e4078071782cd1, 42, 0xeb0a60bf07d0e4071064781e110b32860eb0b30bf07d0e40710a6781e11064,
  42, 0xb30e40710bf06407d781e110a62860e40b30eb0780bf06407d781c510a6286, 42, 0xeb07d0e4078064782cd10712860e40b30eb0a60bf07d064781e110712860eb,
  42, 0xa60e407107d781e110642860eb0b30e40780bf06407d781c510a62860bf0a6, 42, 0xe40640b3781e110712860eb0b30bf0a60e4071064781e1107d2860eb0b30bf,
  42, 0x640b3781e1107d2860bf0a60eb07d0e40640b3781e110712860eb0a60bf07d, 42, 0x881022012022042481081092024400500012400480010f30bf0a60eb0710e4,
  42, 0x49089108404201242204208109108202241202244248109049202201202089, 42, 0x202204250088108402242210089109202241242244208108089102201242089,
  42, 0x248109048202248201802201248088049402242244089048082202250088048, 42, 0x402208250089048402241250088049088208404244250089049082201242204,
  42, 0x89109204241242244250108048088108060109108402201202204250109208, 42, 0x241202248250108408060089048089108204208241802201242204210109049,
  42, 0x244241804201202204208109089202202204088048102208201802244201802, 42, 0x109209404241204088048402441244208250241805241244208241804241242,
  42, 0x49089108060109089402201202248201804201202250201804204208088048, 42, 0x601080490881090601094080600880480881084042412018024412422440c9,
  42, 0x244250108049090103241202244210108049088109209409060188048109208, 42, 0x60148048108208060108088202441202244208250148048109208404241202,
  42, 0x60108050088108208060149049108209404201242248250108049090108208, 42, 0x60108048108208404441242244248241805241402644208210148049088108,
  42, 0x242244250241805060001201202404208210149049209409060109049089208, 42, 0x108409060089109209409060108050088108208405441642244250241805441,
  42, 0x88103202201802244241802441642244248250149088060088048088109060, 42, 0x601090490881092044012022040c9049089208404202241802401442088050,
  42, 0xc90890600880480882094044412422480d9001401442244610108048088209, 42, 0x1c00828410a100207f291051089109404641242248210109049102401204250,
  42, 0x8850a21028830a208a0a0043045109001044048181207005009006042048000, 42, 0x4400814a1161880050022030440401402828c10a22428c00a42028870a4182,
  42, 0x4034154144140148518024180704800604014204d00b04c05000e14400d053, 42, 0x3c03004012801813891411402402d05c03c1302280580389244141081041104,
  42, 0x6028415414424c10c15c01c03db50148058a1c42410412011840c10812cb4c6, 42, 0xa544294b0a54029090a41428cf0a41028ce0a40c28cd0a40828cc0a32c28ca,
  42, 0x30600410800040180a50429090a55429400a41c29540a52829530a41c2952, 42, 0x2d0041a0024060a58e2c6301281a4e00014605505d01904b05705405205620e,
  42, 0x4a00424a0510418406401c07010600018810662120510930018c13d0067057, 42, 0x10410f00214a04e10805d05905c001a0079c06619001101905301b017590058,
  42, 0x5426412c0141601681781588301065001840067041901062154048109002144, 42, 0x14705501d3c18c36c051706404c01c05000605a05e00198d3c40c1081003041,
  42, 0x3810661930880016c70060091430550419c050106405a15760d00f00100c08e, 42, 0x38518604400014205105900501405c001a0048168106624b0080536418c06c1,
  42, 0x8414500318b00f00c08a1490419413407c11c10680180418817830662512c8, 42, 0x6415c060106614d00194034074006105905f057001802066255003185006009,
  42, 0x14294f0a534294c0a608294c0a60c294d0a52c29170a52829160690a2051075, 42, 0x4429970a670299b0a614299a0a50429990a66029890a53c294e0a610294e0a6,
  42, 0x9d30a61029870a61c29820a60610a60600a67c29960a678299d0a50029830a7, 42, 0x640018c0077048076065001d404886061c6041a420401000690a70620a6242,
  42, 0xc4106924180074007a001ec007501a001e4606800c40e0430862c4149001842, 42, 0xd817c0063041a8110270106504188940106804b001c8007306a58078006d041,
  42, 0xa0107004190006c04a06b072041ac0079041a49701196100241004100061041, 42, 0xd8006e041c80077041ac706404b00e00a04d1070194d53170d404101a18c041,
  42, 0xe01741066041d817c10720019c0060041ec106b001c41079354041e0006c341, 42, 0x8401c174038106c041d804c007a0019c107700194d6840c1085003080068041,
  42, 0xd8207200d001dc0073001940075041e4d06205001435204010a081a01078041, 42, 0x5d44f013001c8106005e04505a001e410692d2041e00061001d0138106c001,
  42, 0x1404210e081c0054074006c04a001b8107a06b077001bc1065041d4b780068, 42, 0x60041bc0065041c40149581070001901741072001dc0075001c47066617050,
  42, 0xc9186001a000700019010660419456400c184d00108210105104f0419c0201, 42, 0x788440068041e0007404198007601f001c8106b041b490613cc00e10a044041,
  42, 0xa307101a001a4b7401c0381280144141ac1a00061001c0106401d05f001c81, 42, 0x84201641540341dd801601205a1cd081c00542740066001b8006f001ec006b,
  42, 0x41b80063041e813418980c1dc1073041ec1065041d4106d381959301180241, 42, 0x59001e114411c3066001d8106e0418c14c0060041940071315019001e01076,
  42, 0x78076041c856db06a001dc0501700065001d4124007139b387003001080103, 42, 0xc836c006a041dc0062041c490630190714415401c03c14862c1068041c00066,
  42, 0xb420712df041a0106401d0019811806c040970006534188a4c13005c4076001, 42, 0x3019d06405c10c24164816863c12c0074041e8060020006f001940580075041,
  42, 0x1e012041c4b5c1068019281e0006104e00198107605f0018c107a041ec1079, 42, 0xa73429970a65829960a65c1f028c1068041c000640a406601f0018c1201065,
  42, 0xa81429850a86429cd0a72829cc0a70650a73029820a70640a72c29830a7063, 42, 0x690a80680a70429c00a80670a73c2a040a7382a018029ce0a61029c19829cf,
  42, 0xb429c00a706c0a86029c1ac2a1c0a85c2a060a73c29c10a73429d20a706a0a7, 42, 0xa160a81c2a01c429c1c029c1bc2a1d0a8782a080a706e0a73829d50a73029c1,
  42, 0x4800640c1fc10a004290b07158d0030410c007c0a80740a80730a80720a8242, 42, 0x59301414a75d05904d01c0019000600d61d2042ac106d0428c10a9057001dc0,
  42, 0x7b041cc0077001bc17000aa041e8206a3c1c80304076001b8e06204e051012, 42, 0x19c00680019856800750429c106b002b410b00419810ac1c1e4106d041e41,
  42, 0x1dc106f041f9a7c007c001d0107f042c000a0042901066001f51069008017, 42, 0x9c00a9001fc00a8141d402c22803414c13013c61003810ab0a50a3042a4106b,
  42, 0xe0007a1819413802d41004801814c05072c01006400610018c17c5581075002, 42, 0x8d564306b041cc15c006f079074001c0068007d2de001d41079041cc00a1041,
  42, 0x7b042a42077092006041f8006c0428800ae0c1fc16800a804291306d00b042, 42, 0x41c010a8042c01066401cc00c10581430830ab041b430a30019401018c1841,
  42, 0x610600561940828c10650429c10a96818c10a5001f000a20019034c10ae014, 42, 0x101d8006e29c001b410af042a41068002b800b0002b0707b0645400c05db064,
  42, 0x98007f001d81a429010ac001f4f06b041b41069001ac02800aa001a8a072056, 42, 0x48012013014002480205002ac00a3001ec00a9041ac006f001f804010aa042,
  42, 0x680418896000ab0028400a50520419004c007f041e810a8001b8a07704e04b, 42, 0x130140020029000ac001b8178001006701d0019410610418c10670060c1901,
  42, 0x816810a00419810ac01e04058180106d042bc0071001ec006b041cc0400078, 42, 0x1b400750028c106555b041ec00a9041ac1c81dc148007e041901068001fc1,
  42, 0x4007c1078001a0007f042a020a000188106e401bc05405c004d7095854000ab, 42, 0xfc10a4001f480720080654430c01cc14504138006d048002bc25c2992041f81,
  42, 0x42b4007c081d01064458014001c0006e01e3930428c00a700294106f013041, 42, 0x41e010a6041c0106005a041e810a8096041d9206304194106b057042940067,
  42, 0x6e201e813414411d70810051d57410ab075079042a403400a1081dc17010aa, 42, 0xa410a107a0aa001a802400a0001f486c12000af0419c10ad041b010ae042a01,
  42, 0x102981060042a0007200280007d00f3c1a8110020034144180600718d055041, 42, 0xa5042a810a6041d800a4181d800790429c3069001ec10a9001cc10a10a70aa,
  42, 0x7c0079041ec1077041d000780428060660d505701c4c1900060005197042ac1, 42, 0x73c106d001c5c07b041cc0077001bc00aa0029816810a0001d810a4041f4d,
  42, 0xb019000a6042b8107f002a018c1881076041b9106e05905b05705f058001980, 42, 0x3c1d0120d3420501c01450dc0ab041941079002a430a1011001f8107c002a81,
  42, 0x8885401010a7041c4107b001cc24801810ad010042880078053014002a000a4, 42, 0x1d4006b041dc106f041fc007a1819000650510570419c17c2a01901068781,
  42, 0x1b0107f001b867417402c1640079001c410a10520a907805a041e810a82c8, 42, 0xa810a6113014001e80076081f5106c00b00800d05300729418e041b4006b057,
  42, 0x2c1e0928004024d3041800a7041ac107300284145c0a5012042b4040007c042, 42, 0x1803581066219041941079041ec1073042b400aa0029810ae014041d800ac,
  42, 0x73001bc006c041d0007d1c1a044c32403001403c530a0650419c0701068007, 42, 0xaa0029814c0070001e80076041b9006104a0030784c525b3c524107b041ac1,
  42, 0x19406c060008106219100b001d410a7001c4306b0760730428410a5081bc0, 42, 0x582a419429ca0a92c29cb0a90630b10a400284106c001fc10a0041f4507005d,
  42, 0xa8582a01e02a020a80770a85c2a030a80760a80c2a020a90750a85c2a4a0a8, 42, 0x7a0a93c2a050a9482a1c0a90690a90660a90790a8142a040a9342a4c0a906e,
  42, 0xa090a81c2a41f42a41f02a41ec2a4f0a9382a41bc2a4e0a9542a040a906c0a8, 42, 0x42a428c2a41a42a4d0a9042a02882a02842a500a90a00a907f0a907e0a9402,
  42, 0xa80a50a9282a550a94c2a1e0a9502a02902a41a82a4b0a93c2a41902a520a9, 42, 0xa90a80a9342a429c2a4e0a9002a41f42a4a0a90a60a9002a4c0a906d0a906c,
  42, 0x41d410b5041e410710c2c4906d04300e0450480420441800b10a90aa0a90a9, 42, 0x780419800b6042e810b20029c00ab058042cc00b1282ac1078041f0107a01f,
  42, 0xe059002108041980062041ac1063001a411c67411812420416001071c6340, 42, 0x2970530d018f01c05e05b601a410055400a406d0760028c00a5002c4507500f,
  42, 0x6904d1819410ac042f010ae042d810ab042d41581061001c490a30121d5049, 42, 0x140040aa0a9041e401c00a15c1c4030120028010410006c041b81066041b41,
  42, 0x5410a80029000b4001f810a6001d810a2041c810af042dc007b013041f41075, 42, 0x59041ec00bb002f41079282bc15415c16813816404c15013485000b0042803,
  42, 0x1015811c82c1068001b8078106a00188006b04a1c184107c00f05a001bc00bf, 42, 0x29000a6041d800a2002c8107f0029c00a5001a4a079015017113042054060,
  42, 0x69042f010ae057002dc00a3002e420b11c29c17810620018c17411056400a0, 42, 0x1411c03450800b02c2e000ae002980072002c806c0073002cd40ad050002d4c,
  42, 0xb4107c001d0107e001d800770028c1075002840061041c410b12c1bc00c12c0, 42, 0xab0b1701f810a4001d015c10be0429816810a204e002fc0077002dc006d302,
  42, 0x72082c810af041fc1e9f001ac12000b30c201d002f400750ac0b5041e41071, 42, 0x2017457c1881a020ac001b013c20b4002b8007e04b06b0b6002a8007a002e81,
  42, 0xd800a701d0029410b504184807729201104100205011418a041c010680019c1, 42, 0xb7042ac06000b30140028400b12c294006001e05f04201d157002a0007e0c1,
  42, 0x2801c0348181060041b8178006f019041ac106d1c19c10b0042b810af001dc1, 42, 0x428015410a6081d810a2001ec00a3013042a400a12c1cc13c12c1300643601,
  42, 0x9c106b0418c7063002c015400b4001d800b2001ec10b3001a410b12428400b0, 42, 0x1db041d0107e00298107a002880072001fc00a9201ec1070041b8006a04c001,
  42, 0xbc07c10bb002cc10800b5056041e400b1312001a0106c00190006201f04505d, 42, 0xc4806b002f000ba041ac10bb0029410b5042e430b1202a410a8002d000b6042,
  42, 0x81079042c4906e346241002000101001d000ae041d8007701d041d41071042, 42, 0xa2002fc00a3002f400a5001d410b9282b00060041e0307c041dc107b002cc1,
  42, 0xd400a9001e507800b0055042b00074002b80072042c4707d001b010a6001d81, 42, 0x4240060001b110640c1d810aa041bc207f0df002fc0077041f407400a5041,
  42, 0x948581078001f810a60019810a20429c1077001d415010a1281d99540441401, 42, 0xcc2083075014042d410a9016001e430b165000180070406604105f05b01d281,
  42, 0x3c30b4041f802c10b6042a810720ad0af05f002fc0077002dc00bb008018042, 42, 0x6c04e001b41745066042b8007e002d80072042bc0075002e420b1202900540,
  42, 0x52001f810a20429c2073002b400650428480720060094d80420c0145041c01, 42, 0xe81072002c800b5001a490a0001c000bc042f8107605a0428c10bd001c480b0,
  42, 0x84507a041800068041b812c07c1067001ac30692018800ac041f000b405e001, 42, 0xe41fc17c107d01d002941075042d4010106900751a002a010a40029c00b3002,
  42, 0x1ac00bb042cc80a8001f000a4001f807800660c1d810b6002e95062041c81, 42, 0x1f00701074642981440076041e8007b141cca06a041f000a4017042e810b7,
  42, 0x8c04c007d09d0429405010a9001a430615c1c018490416d80020640050c10b8, 42, 0x3c2801540060042f010a4057042981066001d810ba042880077042ac007b441,
  42, 0x2d41ec2c4607f001e0006e002f800a6001e800ba00288164107b002f4a0ae, 42, 0xd8007f053002a4707804905e4c1ac36c00651c1a46060001f000ae041d800b3,
  42, 0x201a5800204d1d10418010640430419c1063001b407476000a80429000b4041, 42, 0x1b8106f01f001ac70680c2e000ba0028800b7042b400b91829803d22c1640,
  42, 0x1d0078107f05305d00184907400600904f04e0c101928d1c7001c0006c04f, 42, 0xbc07c10bb408013058002cc30815000b50ae581079002c563800a0042b0007c,
  42, 0xdc006b041b4007d002d410a94028815410a804f002d015c12c00b605a04e042, 42, 0x41ac160006918190107c002f005c00be082d810aa06a06a001e810ba01f042,
  42, 0x740501069002841071002c5607c3d20550460910130021141cc00180106605f, 42, 0x95001e020ac002f005c10be0419800aa002e810af06a067081ddc0ab001b40,
  42, 0xaa01501705805405615300180118270406605f01d3c194106921c042c010a0, 42, 0xa506607c041d0078107a001ec00b1181b000b0082e000a6001c800b2002b46,
  42, 0x82a960aa7c2a4a0aa0770aa5c2a4b0aa6c2a81d82a830aa0ab0a92c2a4a0e0, 42, 0xaa582a820aa0770aa082a830aa0760aa0c2a4d0a9302a82b42a82b02a970aa,
  42, 0xaa07a0aa0a10aa702a990aa0b00aa782a82bc2a990a93c2a4e0aa0ae0aa073, 42, 0xaa0b30aa0b20aa102a82842a82c42a840aa0a50aa102a9e0aa0a40aa142a85,
  42, 0x7e0aa0730aa0b70aa0b60aa0b50aa0c2ac28c2a9a0aa602a890aa0610aa0b4, 42, 0xaa6c2a850aa242a82c42a970aa0720aa242a830aa0a10aa702a9a0a90b80ab,
  42, 0x782a9f0aa582a840ab4c2a820aa0780aa742a870aa0600aa0a40a90b90aa0a2, 42, 0x1000e00aa0bc0aa0bb0aa0740aa0b30aa0ad0aa102a82e82a870aa082a9e0aa,
  42, 0x280e07c019082acb0a60419c02c1061501a80060041c0606604300160e040, 42, 0xa1001f400a0141d8f7046c058000440107b0028c007f041a40079001f4007e,
  42, 0x42900075002f0106d042e410a7042dc0060002bc11000bb342d800ba001fc1, 42, 0x81bc0069041a80072001b81901c01064281b813415010803042010ba0af0b6,
  42, 0x4820ba002c800a6002e000b4001f4106d0428806c1f02d4a0ae0018c0073013, 42, 0xa10029010b4081f400ac002a410a20029c00a0281f816001816c0281082586,
  42, 0xa5041d810bd012042fc107c0593c2f810630419c00c2c0194006415e042980, 42, 0x70041b0906a047043042008104042a810a3041cc1077058041fc00a4042880,
  42, 0x42fc20af044041d02c42eda06c682a8106b00f0018c0073001c41065001981, 42, 0xd810be0418430a4001942075042d0106a001e810b905b041d810bd002802060,
  42, 0x2980077042d810b80b30a401704294a07a001ac30ba0418c10b20419c2c82, 42, 0xa5002f410ad0630700102c2e8178060050074054148064768007b0028c1063,
  42, 0x42bc107c201c803c14c15003012014063010ba0c1bc00b80029000bc002c40, 42, 0xe010b004e042c400b70428000af041f0e0b2001ec10b6042e010b4042d41078,
  42, 0x7c0c2aca0a205800b045055006059194002e810a3042d8107f081bc0069002, 42, 0xc194006a001980060041c09062002a806010790429000ac0028810a5002b4b,
  42, 0x194106a001c80060081c0006c1c1a000c014008110408106b0018c01c0067, 42, 0x2b810a1042a4006a002e401810810a700280b0a80dc00e01b05a05915500d,
  42, 0x8c01420a4041d4006a042c420a5001d8106e042dc1070041f0c0780019c207f, 42, 0x2d8106f101e407000b5042dc10b3042ac80b801e013003005012010199042,
  42, 0x2dc007c059302c010730419c0507071041c8507004f00701300304d01018a, 42, 0x3828016000c01810816816464c10ba042c800b00dc041f403810b5041f80078,
  42, 0x60001ac160007f002a00069002c000a5041f810ad041a000a004190007c059, 42, 0x74141b042c014204138f2800811071810610050c194006a041881070041907,
  42, 0x9c1077042e000b000194106d0028810b5042bc068a0ac011001a80072001800, 42, 0x9c57c106f641a420650010019087010a6042e010a40419400a204294607c041,
  42, 0x201d015014404810843800ba062071042f0006d01d042f410681c2f01063041, 42, 0x42e41078042dc10af05a342d0107b0419c10770428400650660a2042d4007e,
  42, 0xae001a410b8001a810ad042dc80a4002e80063001fc00c10b8002901065057, 42, 0x28008110100704006b001840240062041981060001d0106c2019010aa2c1fc0,
  42, 0x42b400a704280a0a7041cc006700184106a00c081c0006c1c19c42c014004a, 42, 0x2dc007c381dc10c1700045599645441067042a0006900285806a002c4006e,
  42, 0xf430b7050282dc10b2001fc00a104184107a0c28805416c1076002d4107e042, 42, 0x41900074201bc10c73802934030052410aa002c816000be042e027010a2042,
  42, 0x41e810b905b042d41078002dc11000bb342bc1780071041941062001c80070, 42, 0x1a410a40019400a2042b400a7002bc007c341fc10b20c2d810be042d000a9,
  42, 0xbf0418c0067041c4006a041881060041c001087c006b041ec10630419c007f, 42, 0x5e018042f800ae001f414400ac001e800a2001f800a0042fc1074041f0064f,
  42, 0xab0c1bc1069001c41065041a8106e481c0040806b00700d009051042004185, 42, 0x42c800b6002a01061042c0006d042c416c1076002d400bd041b800b7042ece,
  42, 0x41941941b800056c10ba0028c20a60430429005c50a5001f810b704190a07b, 42, 0x14d042e800be042b810b8041c400bc01d042e400a50c2dc10702c2ec07cc06f,
  42, 0xfc17c10a4041f400a20429410a0016042cc607c042acb07304b05301104e052, 42, 0xb5041a070a3042c800a6001fc10b8042e410b10029416c106e302dca0b3041,
  42, 0x819c0061041c4006a001981070001900209063002a810a608285f07d002b00, 42, 0xa90418c306f041a4006500e041b800641c1a411412404800813012060c106b,
  42, 0x42dc010b079042a8106b001ec160307f001f405c00a9042880078041f0164c, 42, 0x42f800b4042f010ac082d470b9002d811400a4001d415c007a042e41062055,
  42, 0x1f4106d042880541076002d4c07105300d0450ce04c0040101cb002e820b6, 42, 0x428410b5002dc70b105809c05d05b0501570019c1077002d800a1041c40075,
  42, 0x42a800b204298307f002a000a90460429406c008a0a1002e800a6042d800b8, 42, 0xb4067042a000a10018410710c194106d0428801800a7001a010a004180e061,
  42, 0x5a156041cc0067001841065001a804800741c1b401c12c03812014051c00a6, 42, 0xa000780018010bb541f400b23c1e400b4002c420b3001f060ad05d015046004,
  42, 0x9c20b6041fc0069002901065001f400a9001e800625419800bd042b420a7001, 42, 0xa0002fc007c382f41cc19c0061041c410650020418067410aa701ac0063041,
  42, 0x5004401004063c07800a30029800b6042900075041f410bc042b01072042941, 42, 0x50158041ec00a1041d400b4041f4107a002d410a004180007c281d407804c0,
  42, 0xc2981ec2d800a40019410b4001b400b9002c4006e00280b0b504b00500e044, 42, 0xa8028006e1819400b6042b810690c28410ac041a800ad001a1f0a02429430ba,
  42, 0x640ab0630ab0a00ab06e0ab0bd0ab0630aa5c2a960e00a60419c27c0069341, 42, 0xab282acd0ab0be0ab282ac1c02aca0ab06e0ab302acb0ab2c2ac1ac2acd0ab,
  42, 0xab3c2ac2a42ac2fc2acc0ab302ac1942acd0ab342ac3842acd0ab0e00ab0bf, 42, 0xac2e02b050ab3c2ac1ec2b190ab0b80ac0af0ab07c0ab542ac3882ac1982ad2,
  42, 0xab0e40ab07f0ab0e30ab06f0ab07d0ac0b30ac102ace0ab382ac1b02ac2e42, 42, 0xac602b060ac0b10ac5c2acd0ac0720ac242ac1a82ac1ac2b070ab0700ab0e5,
  42, 0xbe0ab3c2ac29c2ac10ab342ac1ac2ac1982ad20ac0680ac0730ac0b70ab0a8, 42, 0xac0710ab06e0ac202b160ac782b1d0ab06d0ab002acc0ab382ac1bc2ad50ab,
  42, 0x1ac10ab3c198194d04630e0001000e00ab0e70ab0e60ab06f0ab07d0ab0b9, 42, 0xa320294007a01a0428807810a4041900074041f000a90818400650429c207b,
  42, 0x1ad507604d04a48f0460490100ce1d0002d800a400604294107d01f001bc0, 42, 0xae002801070002d01640069001e43071001d400b5001f4106d0020419c006f,
  42, 0x201072002c810b8002d01640079041cc00b3202d41580062041c81066001f80, 42, 0x48198078206804180c0690419c07c06c906e0775802801413c15414000821c8,
  42, 0xa844190107c05c002a400a1042d4124107d042dc07c006f0818c96d20ad04d, 42, 0x55042c4018106506407d041dc07c15000b304701b581f8907a002d81280780,
  42, 0x42ec1a81ace0bd001881072041d8207e002800070042c01064001d0107c059, 42, 0x4011001c71010b2002d810ae05c001b000ac002a43069041c430b5042dc006f,
  42, 0xa7081fc00af007001ece0a904188006604a041900061141a802810c13c1041, 42, 0x7b481e814474014811c45000aa00298028107e00290007c042e400a50c1d41,
  42, 0x41c8107e003001e000a0041d0207c059001015041e4006d001fc00af041cc1, 42, 0xd817810b80818000a40670b900c0060029410ad0019c007f002bcf0b905601a,
  42, 0x6605e05100180006c0018417c807204a00b08f00205200718c082e81066042, 42, 0x9818819800b6002b83068002e000a5302d400ad042dc006f05b382c42d41a83,
  42, 0xc006105d0419c7062002c8107e041f007000a1001c4107d1c288107a00d002, 42, 0xa01060002d012010a94419400a3241a01041181400081cc7142041a80682781,
  42, 0x8410ad0029c107f047301ed50a72d600a0d70080590060091d820288107e042, 42, 0xe800a204298128207e05e002a010780c2e010a000180107c01c002b00079441,
  42, 0x541181075002dc10af004041cc00b3042ace07800a013046002052007192041, 42, 0x72002d800b8002801640069002e410a5002d4a0b7016042e80072001d00641,
  42, 0xab582bc006a00198078106404f01f001ac707000d34a00904708014a042e81, 42, 0xe0106004190107c01c042b010690018401810b5002b42d82dc106f044001cc0,
  42, 0x80007a002881078002b0107f041ec60a0041e800ba042c800b607d78006e082, 42, 0xc4107d001b4107f002ecb0bf001a8168006601e04180006405c041068061241,
  42, 0x6b241b00280201041303181400082dc7206042a805800a6041e004c0070001, 42, 0xab3960970050190460490140072190c1a8068106205e04b00180106c081843,
  42, 0x301f000a6201d810a0057041f00079042c400a5041f4e077001bc0063001ecd, 42, 0x4f00c79011d056001e81076001e010b0041f010b1001d4107d041dc006f01b,
  42, 0x6400ac001a400b9002d4006d0c2b400a70019c20b7002bc10bb042ad50bb048, 42, 0x7c607404d0050060490440ce18e01a041c8106605e042b82e018010b4001b01,
  42, 0x68282c0007c042b070b1001f400b7041bc00b3382cc068006205301c041b00, 42, 0x188106605e08180114106404194074199f2419016000ba002c80076042d80,
  42, 0x8c60a600188106001c0418410650419c11c706700508664904404704e1401c1, 42, 0x41e41981c40067054241dc02804404c00444400a6041f800b80018000a5042,
  42, 0x8010b4042b00069002e400b5002dc0073001ecb0b6002c8106e001c010b401c, 42, 0x6810680018130690418c138506f05600304b0130410150021c90029820b8001,
  42, 0xb6002a030a00019012000b904284006506d07f282b815813021811015011c6, 42, 0x78106801c05f0418c66c10077c107a042e800a0002841075001fc607f002a80,
  42, 0x185002a83072002c800b600f001b036400ac002e4007d010002bc10bb342f81, 42, 0x64001d0107c002a4154006101d0429c207b042acf06b00a04304504f0c6042,
  42, 0x20007c019042a430a100294907506c07d041bcd0aa016001e810a205e042901, 42, 0x77001cc007b01b4c1ec15800c13014000815001c75400aa001c810b20c2801,
  42, 0xd8007e05e001b810b00419000740b907c01c055001e400a10018410b1041f41, 42, 0x481f81ac807304a01100b08f00100618d002e800b8042b000a3002cc50ba041,
  42, 0x7e042b800b8002e410a5041d4107d042bcf0b204188206601e05c041b007c1, 42, 0x5400b9001c401807410b70440028c050f5c26005830ba04d141c810b2002d81,
  42, 0xb10c29400b5001dc1fc1bc00a305b4428c10ba04298106e0050740a4041d00, 42, 0x1d0019c17c1109063002e830a6041980076001b81070002c011410ac001a40,
  42, 0x610419412407c206325b301a40142ec6044047103041982e9e041902700061, 42, 0xae0018010a900294007d0029c07c107b2c2a0006204198078d06405c001a41,
  42, 0xb5041dc00731c1e4034128044114190f00901200408e2530c1e91062001f80, 42, 0x2c00b2042d810b80028400b7142e016015c4641384700072001d810b0002c41,
  42, 0xb00d805600d15904c15b041a810650500419c106b141c542813c00410811c5, 42, 0xb800700419000b4059042b010690419410b5001f410b701f041bc00b3002ad5,
  42, 0x61041f800b800280107900284107b18284058107a002e810a2001881072042, 42, 0x4f0010550c600400720705a0680620019800640dc00194108006705f041aca,
  42, 0xecc0ac0428810b2041f810ae0018070b405c04c041c410ad6819cb06d01600a, 42, 0x6040156042a800a6001f810a806d078041f02079041f4006f0028c0073081,
  42, 0x5300504f0060501de04288107e001e01079001d410a3042cc707d058196057, 42, 0x818013c106c0bc0ac081a420b5050042b400b7041bc00b3002ed10bc051003,
  42, 0x6f0028d407501604b04f05504601001200420f0bd06a002e810b6002a000b8, 42, 0x41b810c10780c2e00060002d0107c002b00079042e40061041b410ad042dc0,
  42, 0xe0107c082b010b9042b410b7002bc1f01cc30b3342d0106a0720a604198007e, 42, 0x5f1419410a601e04290107c001c410b7041bc70a4042c810a6001f810780c2,
  42, 0xb02b418c2b42f42b01cc2b1f0ac0b60ac0c2b1b0ac5c2f029c178106001c046, 42, 0xa02b02f02b020ac0ad0ad0bf0ad282b160ac582b01dc2b01e02b4b0ac5c2b02,
  42, 0xe42b41f02b550ac0e90ad0690ad3c2b01e82b4c0ac082b030ad342b02882b03, 42, 0xa82b41bc2b41f42b4e0ac102b41b02b4e0ad07b0ad3c2b050ad0660ad482b41,
  42, 0xb410ad042b4d0ac0a20ad06d0ad302b43942b02ec2b42a02b02dc2b03ac2b03, 42, 0xad0620ad07b0ad442b4b0ad0be0ad402b4d0ad06a0ad482b4f0ad402b429c2,
  42, 0xb02902b1e0ad07d0ac0a50ac0bc0ac0a10ac0b10ac07a0ad07f0ad0a00ad0e1, 42, 0xa82b4a0ad06e0ad4c2b550ad282b4e0ad06c0ad0a60ad502b400ad002b01e02,
  42, 0x2ec00b0302e000a800c042e8107e2c1981141246041380081106002f02b03, 42, 0x38c0123003cc00bf00390112c003e00067043e8b0a6001d400b1002e400a9,
  42, 0x6000f3042fc10e70448000f2041e8707600501104a00c00401018f0438410a9, 42, 0xb900188012b041c810f7043d0012c001b41122043e8112a001c41126382d80,
  42, 0x56202e810fa044002f8107e002b81901b811c12c13411800802061c2801c01, 42, 0xe70039000a4002f000fc0c4b019838010a0002c010b8001e00128043a00122,
  42, 0x7501e041c000730019800e9003041d000bb01d045042fc10af067065003dc1, 42, 0xfc482e00078002a0106d0038800a20448800b2043c800ba05f004981a82b81,
  42, 0xc1d000bb044ac00bf001fc00ff154042bc0072782dc1f81dc1124057082f02, 42, 0x2d41780070003b400a100485a0b1001cc10b9041980079002a42f84a410e3,
  42, 0xa00bf0ba004001d8b7811210038c00f3003dc10ec0428800f201f201f8106a, 42, 0xa801c00c0341141282081303804204002d41075042e410a9042ec10a7002901,
  42, 0x83d801260650aa041d400bd042e400ab0e10af042c020b8002e804010a6281, 42, 0x83d010ec0152418002800f809b041b400e80420c18420f20019c27020ea09f,
  42, 0x8400737c3c402c00660c18800f3043ec00eb0450e20680419400f706d6800e7, 42, 0x18010e800185e07e00399707a0050520020080001530039414c10ad51e003,
  42, 0xe410a3001881074001fc10af003bc10f70439c10a4057043d000bc001f000fc, 42, 0xaf0429c10a4002b000a0082c010ba0680aa081f8000f6810a5003d400ed001,
  42, 0x41b81b81d0012b041c810f7042f010fc302e800bd002c400a9002ec38c1fc1, 42, 0x98064006b581c821c34401814811012034000082c11250419010fd001a410f9,
  42, 0x121041cc0066004a40074004ac1bd4041c81077041b0112c0550418400ea044, 42, 0xd41121043ac00f700490112c004a0006d0449890b204394012505804f041c01,
  42, 0xf410ed041e40063041f000ec0028810fa043f810ee002d800a604398e0a2042, 42, 0x301a080402420028400b1041fc10ac002a000a2002a8307e0082418950a5001,
  42, 0xbc10a41c2d00381942f000a00610ba001e810a6341a002c0341141440283080, 42, 0xe010e80028801220818400fa04299f0e60650a807d0750028580b90650b34c2
]


def piccirilloTL5Step30Words_seg2 : List ℕ :=
[
  42, 0xa03901fc20ef0c3dc10e70439030a4043d1f07c044b000ec00281f06004a041, 42, 0xd400ad041c010e100284107304b042a430a30018810f30c2ec00fb0e50ab041,
  42, 0x1a0439c107c003b010e804398b0780070450060120cc0440e6407441075003, 42, 0x448c10bb044ac0072003dc10e4584b000fa242e010e1043c410e9003cc0127,
  42, 0x2d80126019001ac1a81c003c11c12c014224904d28108130010020b241121, 42, 0xa042e010e80e70e2004881581061042e800ea002f8107e043f800ae0df048,
  42, 0xa4106e0c38c07411410bf014042bc00b7041dc006c0439c10400bc003f000ec, 42, 0x9410b30049c10e7003f00120001ac70b004294060107531e0028410b100b004,
  42, 0x41d01141065041b000575c00630018006c106d0420018427c164106b556004, 42, 0xf4044b006c1b818400f201c003a807c00f63c28016014d478107000198006e,
  42, 0x1041800a9002ec01800a80428810a61818010a304188012b041c800ef043dc0, 42, 0xb9002a400bb001fc3a02bc20b0012042e810aa001d800a6401b01141180081,
  42, 0x9010bc043f0112c003e800fe042d810a63c2b000b5001d43a42f410a1082c40, 42, 0x38010a0043c00128003a0b07c043f410e1001a41123042ec1882bc0127043,
  42, 0x1083400b50428400a40428000810a2001d877000f5043cc07400eb003dc00e7, 42, 0x580061042a817010be001f810ae043d81001a01d0c3c1340140042381192300,
  42, 0x9c00e75d70018c00ac003b000e00428015400600740f000a003a010810e206f, 42, 0x940125003d431c107304b001b810e9043cc57400eb081fc1c419400f7051042,
  42, 0xa400e3042eda0b7041dc10e4044901078001bc10fe043b800b63c2d010e5042, 42, 0x650429c10e0003c010f80419c00fa004a801010714829000b5001f41121004,
  42, 0x2b010a000a042e010ba241f8b0640019004c17800700419800f905d00506c, 42, 0xa2001d880670681c11802810803001004010080400750428400b9002ac00a4,
  42, 0x9d50aa01c0c1f817c10ee003d820e60720a70029400b5002c4035d0b7002c00, 42, 0x5c207c044b010a00818010f0042e01078003e010a80828810b2043c810ba001,
  42, 0xbb043ec07400680ea07f043fc10af003bc00b70019430f70429c10e4042903, 42, 0xa830a5083d4007d042b420ed041cc0066081e430a9003a410a30448c30f30eb,
  42, 0xdc10e9003cc107b003bc1120043a000f2003a8064907704b04d051050110001, 42, 0xd410b90448c10bb043dc10e4002901124004b0112804489a0ba044a800713c2,
  42, 0x5307078007348b045054041941c172018c118806000a042001bce2000b5043, 42, 0x7501e041c000e10019810f9045042fc10650439c00e0043a010e200488f06f,
  42, 0xf0044a0006d042c80061043c8130170006f04405f043d811260620af041901, 42, 0x85d073043c4206e0448c0074043cc03407410ff4140019406801819d5001801,
  42, 0x1b041b410800610c409f059041ac101b5419c3941bc1a82125003f41069044, 42, 0x5351e041c011c12c0066001b800c107404520194144106c0015d70018c0060,
  42, 0x1fc10af05a0570018c10f4001f01bc180006105c041f810f600399307f058, 42, 0x205001d410a1002e401400a7042a000a61df0429410fd001a400f1001881074,
  42, 0xb1002e400af011002b030b8042e810762c1ac12c00c284508604a04c044008, 42, 0x842e810aa044a810be001f800fe0720ae001c410b606d0ab042d40075042f41,
  42, 0x5c00bc003f000ac044b000e00428015410f0001e01128043881122016002c81, 42, 0x1e40129001b81123041d010bb081fc00ff014041dc10a70439000a4044901,
  42, 0x204184106f0040df048019001ada5010e5041a810a50049400b5003b410b9, 42, 0x7f780070041cc02c1066041b810c007400d014073065001b010402816c006d,
  42, 0xcc10bb0a207f003bc10f70439010a4044b000a201c043b800f6441ec0602853, 42, 0xaf0010029010b4042f010a0041e81c41f8f6c00f5001f400e90428c1123043,
  42, 0xc810aa003f810b6001d811260680bb0029400750428400a3042cc107b041fc0, 42, 0xaf042dc20770049c0124042f010fc082c000b8001e0048006d043881122042,
  42, 0x70001a430a1082c40073082a431290c48c20bb043ec0068081fc10ff0d40ec, 42, 0x650170418c118106004200c1c1bc010e30006a001d43b42f410fd042b40780,
  42, 0x6400e50048410e90048c0127004b00541078004a0907305301e1c1cd035d501, 42, 0xcc06003c0070001cc1066001b81074414001b006c006d00184006f059041acf,
  42, 0x8400f9044b000ec583e810a61c28c012500484006e0049c10ec003f810b61c2, 42, 0xa91828c00bb381ece07f0090029010b40428000a804288807a3818c0064043,
  42, 0x2d010bc782e010a8042e8007a401a401c10c13421014000060c0075042840, 42, 0x883061043c817c1942a403c00b9042a400a3042cc10bb041ec107f002bc00b7,
  42, 0xc3bc0065041dc00f70039c20a40449095c00f4542b010a0042a000e8002044, 42, 0x13042b487800702c3b43b8284b079003e401290828c1062043ec0140068014,
  42, 0x1b003e800ea003b8a0790053d105204208c0040481d2002d40064001d410f5, 42, 0x8400ba0419c012a05c001bc1071043d9e0b9041f410e90438c00eb004b000ec,
  42, 0xd020bb004ac007f054042bc1072042dc00e4044b011815400b8001e010f8001, 42, 0xe2041d8707100704a00c04810a0439410fd001c0006906c0730419800a9041,
  42, 0x6e281d001400651c1b0038706d00205f281acf6004c00e3003ac1124003801, 42, 0x12c1c284006c042d00120044a010e80048801261c2c406004dd787070041984,
  42, 0x7f0029010a0042c000a2002a8307e2c18400f50018800eb103dc10a4043d00, 42, 0xba003e800aa01c003a810be042b807c00f604006b06d007042a410bb002ad7,
  42, 0x5a04390012c0438005430b00418000f0041e006c10e2016002c81061003c80, 42, 0xe1042c400f1042a40129043a40123003cc30bb0dd041fc00ff014082bc1077,
  42, 0xc1406604500904194106c04619b041b410860612df39941700394106a042f40, 42, 0x44a010a20048810b204c0600ba003e811030a6003981ac2b486014c1c1e041,
  42, 0xddd0e40429030bc001f030fc07012c0860438000a00630b000181e0b8074078, 42, 0x8848c2074043cc0343c02ec012b042fd707f043fc3bc2bc1072482dc00650c3,
  42, 0x1b410e80020438810f205f04499107d001a81070067073002e40066382a42, 42, 0xc42e810aa001d800a64dd0130a07810a10018817410f70439c10f4003b000f0,
  42, 0xb5041d410b90c2a400c30bb001fc00b70f20a70829000ac0c28000b00c2e03, 42, 0xdc16800e706e5c006301b003a000f2003a807d20754cf04904e00610e042940,
  42, 0xe01078004881061041e960b5004940064043b400f1041e400f9001b800eb003, 42, 0x9801290048c00b3001d0007b004ac10bf014041c810ef041dc10b4043f018c2,
  42, 0x9800f9004ac10bf041c811810f8042a000f20419c07cc0a504f041c01073001, 42, 0x760ae5c2b41ac9d42a080a500b042ac00b7042b010a2002987065001901b81,
  42, 0xb4a0ae0770ae582b82b02b970ad2c2b830ae6c2b82ac2b81cc2b9f0ad0e10ae, 42, 0xb82f02b830ae0c2bcd0ae0a20ae0780af302b83a02b43982b820ae0ad0ae582,
  42, 0xbc2802bc3842b81cc2b82b02b970af2c2bc2f82b830af342b82882b9b0ae0c2, 42, 0xae582b9f0af282b81dc2b820ae082b820ae082b81e02b82b42b82f02b82d82,
  42, 0x482bcf0ae642b82c42b850ae142b82842b9e0ae0a40ae0600ae102bca0af06e, 42, 0xc42b81e82b9e0ae0b00ae0e90ae0670af07b0ae702b850ae642b82842b9c0af,
  42, 0xb30ae0600ae102b840ad0b90ae0a40ae782bc1f42b82942b438c2b82842b82, 42, 0xec2b81d02b82dc2b82d42b43b02b83a82b840ae782bd50ae102bce0af06c0ae,
  42, 0x642b82842b81c82b980ae0c2b9a0ae242b890ae0b10ae0780ae782b82d02b82, 42, 0xbc1882b81cc2b82d82bd10ae6c2b9c0ae5c2b9a0ae0c2b82f02b82882b850ae,
  42, 0xae082b820ae0600ae782b840ae742b870ad0b90ae0b30ae0ad0ae102b438c2, 42, 0xa82bc1fc2bc2a42bc2a02bc3b02bc3902bd30ae582b9f0ae0a40ae0610ae0ba,
  42, 0xaf402bc1a82c180af06b0af06a0b0242bc29c2bcd0af342bc1ac2b83ac2bc2, 42, 0xaf0aa0af402bc1f82bc2a02b81d02b82ec2c01a02c01d02c01cc2c01c82bcd,
  42, 0x680b00b70b00b50b0602c090b0682c030af06b0af07f0af0e40af0e70af0ec, 42, 0xaf342bd00af06a0af042bc29c2b82882bcd0ae0bc0b00b40b00720b00730b0,
  42, 0xa00af0620af07f0af0ed0af0e10af0620af0a00af0a80af07f0af0e50ae0eb, 42, 0xb00b40af0e50af0a80b00ee0af0a90b00740af07f0af0e10b00730b00b60af,
  42, 0xec0af06b0af0e40af342bc1fc2bd00b00720af06a0af0a70b0602c030af0aa, 42, 0xb00e80b00730b00b60b00c2c02ec2c02882c01c82c1a0b0242c1a0b00b50af,
  42, 0xbb0b00b40b00b70b00b50b00740af0ec0b00ee0b00bc0b00b70b00740b00b4, 42, 0xa20b00720b0682c030af342bc1ac2bc1a82c090b0682bcd0af07f0af0aa0b0,
  42, 0xb00bb0b00ee0af07f0af0a90b00b70b00740af0e10b00730b00b60af0ef0b0, 42, 0x7f0af0e40b00b70b00bb0b00740b00b40b00eb0af0a80af07f0af0e40af0e7,
  42, 0xbc3bc2c02882c1a0b00720b00bc0af06b0af0a70af342c030af0ec0af0aa0af, 42, 0x342bc2a42bc3802bc3b02bc1fc2bc2a82c02dc2c02ec2c03ac2c01d02c02d02,
  31, 0xb00ae0af0ef0af06b0af0ec0af07f0af0aa0af0e10af
]


def piccirilloTL5Step30Words : List ℕ := (piccirilloTL5Step30Words_seg1 ++ piccirilloTL5Step30Words_seg2)


def piccirilloTL5FullDictWords : List ℕ :=
[
  42, 0x2c50bf0a60eb07d0e6076071442d8b142fc2983981f43ac1d81c510b62c5069, 42, 0xc510b62c50b60a60e607d0eb076071442fcb142fc2982d81f43ac1c41d910e6,
  42, 0x981d83ac1c512c50e60a60eb07d0bf076071442d8b143982982fc1f43ac1d81, 42, 0xac1f43981d81c510bf2c50bf0a60b60760eb07107d44398b142fc2982d81f43,
  42, 0xfc2982d81f43ac1d81c510e62c50eb0a60bf07d0e6076071442d8b142d82983, 42, 0x98b142d82982fc1d83ac1c41f510e62c50b60a60bf07d0eb07107644398b142,
  42, 0x7d442fcb142fc2983981f43ac1c41d910b62c50b60a60bf07d0eb076071443, 42, 0xe60760eb07144b142fc2982d81f43981d81c510eb2c50b60a60e60760eb071,
  42, 0xb60760eb0710a644398b142fc2983981d83ac1c41f510b62c50b60a60bf07d, 42, 0xb60a60bf07d0e6076071443acb142fc2983ac1f42d81d81c510e62c50bf07d,
  42, 0xb62c50b60a60e607d0eb071076442fcb142d82983ac1f42fc1d81c510e62c5, 42, 0xc41d910b62c50e60a60bf0760eb07107d442d8b143982982fc1f43ac1c41d91,
  42, 0xf42d81d81c510e62c50bf07d0e60760eb0710a6442d8b143982983ac1f42fc1, 42, 0x983ac1f42fc1c41d910e62c50eb07d0e60760bf0710a6442d8b143ac2982fc1,
  42, 0x142fc2983ac1f43981c41d910b62c50b60a60eb07d0e60760bf07144b142d82, 42, 0x442fcb142fc2983ac1f42d81c41d910e62c50eb07d0b60760bf0710a644398b,
  42, 0x760b607144b143ac2982fc1f43981c41d910b62c50b60a60eb07d0e6071076, 42, 0x7d0e6071076443acb143ac2982fc1f42d81c41d910e62c50bf0a60eb07d0e6,
  42, 0x10244005000124004800107bd83ac2982fc1f43981d82d81c512c50b60a60bf, 42, 0x48082201208088088202241242089089202241244088048102242244088088,
  42, 0x24204804910224104b001640058001201048108202280049109202241248088, 42, 0x90102202210088109202241250088048402241204089048082202048049082,
  42, 0x89088102202248089108202248250089089402201248091091102202244090, 42, 0x244250091081441442090081204051041401048208402242208089101241208,
  42, 0x91202241242244248108108402401402088048088108204441444090050102, 42, 0x408088109402244210091051202404408090090202061001242210081800051,
  42, 0x2040c80894022416420880494024444480892084024422442480c8209402401, 42, 0x40220804a04a082248048050088103201602090101444048048090203201202,
  42, 0x2424440c90510891032012024040d12012c12c20980981022412424480c9048, 42, 0x2012022042481110502024412422440d90881024022042080c8049089103241,
  42, 0x2042481100480882032424442480c9049089103201242244248109048090103, 42, 0x826426440890490891082044080490c12024042080c8048089108204241202,
  42, 0x2440d00480891034412422040c92893026022440880c1441202081801051049, 42, 0xd10500822432452460c8050088203642244089281641048051089103201402,
  42, 0x284098041441450088051088103201242204248109089109209404202204408, 42, 0x1082042412022042081110891022060490490881082042822c40890510822c2,
  42, 0x4042412022042101018420590490824014100900881024412422480c8049089, 42, 0x822460482883024024440890c9282201642098050082201402088049088109,
  42, 0x4414040818020480882104032422042082101090891112034012022040d8048, 42, 0x8a1026022040882812412022442081100480822412022040c9051089111204,
  42, 0x24124220424810805009010320124224821011008810920324124224425010a, 42, 0xd80812414022440c908921140364144208b08b1022414422040d0049088103,
  42, 0x880901022412422482501081412012424480c184104905110920324624a24c, 42, 0x911034422042480d11102022424442080c8090109203249050049082401444,
  42, 0x21011a0012414422480d108810820324a2522580c9050088103401442099048, 42, 0x89048091103401448088048088108404402410088048089109404201242244,
  42, 0x6046080900490892032c22c808a04b08228104b081242444089058082201442, 42, 0x8811020406108184408a08a2024426440980982022422442480d8049090103,
  42, 0x2060d00481092032414422080c9049111203641202089051102241402088050, 42, 0x882084042450500881084036426480880891112036446480880c8282203205,
  42, 0x208404408410081842061202442450089048088209404201242244250109048, 42, 0x891082034012042080c8049091103441244088049090103402448088048088,
  42, 0x203601242081a4005805810220a2122180d10480882034484500886012c1050, 42, 0x1092042822c42c82901090c91824012440890500882036014022040c8050089,
  42, 0x49089108404241242248210110081804090048088110204601602088048089, 42, 0x242248250110049089403201244208210108088108208404201202204250109,
  42, 0xa4208b05b0881032414424440c80881104034422442500c8048109208404201, 42, 0x891092042032050818010600822016424040c90580911032412024080c8041,
  42, 0x480882032024440990812014042080c1c420500901102032012044480c9048, 42, 0x6424440c80480891032412022440c9249449289491605060050082641244089,
  42, 0x40420c0501112022412422040c80490882094046424442480c8090109403241, 42, 0x2042414024042081110891082034022442480c8188288303209048088109209,
  42, 0x4044444500890491092094044412022100c90480892084046c0050050090110, 42, 0x911912913034012040980818040890881092084044412482500c8048088209,
  42, 0x510991034016020900891026012040990892022424446480cb04a0822c12c8, 42, 0x418420880490892036024442080d80901022414042080d1090202241404089,
  42, 0x2032022442482501080891102034412022440c80c8182441061082402604089, 42, 0x81a440818020601022012442082501110490891112042422044080c9088111,
  42, 0x1082094044100490490881084042c22842100c805009010820440505a041069, 42, 0x1082032012022442101080902094032014022500cb04b1022c12822500c8088,
  42, 0x64208b0480822424042080d10418440880c8149289304201204208210109051, 42, 0x241644089049091108209405203209088248449289489605241061089103641,
  42, 0x891032012026042081090991024012022480c93012444082100d1048089203, 42, 0x2080c80500891102042012424080c90480912032412044480c9601403049059,
  42, 0x1080d02820680016412424480c90580881082042812c4089050090103202204, 42, 0x690891026024042080cb10a20240a4126180c9050091109204201442404208,
  42, 0x6500c80901182036422044480d104809820306009110220a24c088148248303, 42, 0x912084032014424442481080510892036424042080c9059088108204244448,
  42, 0x9130106020106004180408184106110224924a08b04b402242244248210109, 42, 0x10220324a0911812016040910490882034026042080c8049088108204442404,
  42, 0x1080c815018848850520320520a20c1110d1151183243245446252254148050, 42, 0x500891032422444500d105040224120220425010b08a208403281244288210,
  42, 0x208210108089108208404241242204250108089109208404242204208250118, 42, 0x4808268120208904b0824412024442481100d0150183601202060103241242,
  42, 0x82241204248250109041e42089041e024440c90490881192046014422480ca, 42, 0x2414446480c80911092032012024480c1842404088048110203069041061049,
  42, 0x510510818440c90c9142060090102203205252254101842644088089110403, 42, 0x911032414022480d0089109403061089102243249081801442081a42041a02,
  42, 0x6022040c8050109203241442444248101c4104b0cb14b1832014424440d1051, 42, 0xd10481192036012024080d00480881112044016422440c8059089109204241,
  42, 0x2422040c914818224324964a0c824828220921120c214109188282641402248, 42, 0x9a1022c22842882d01180d81420700812c22c4288290109048089108404201,
  42, 0x6500d008911820324624a09028124224420821011105108910320320920a0ca, 42, 0x1082032024086100c90881114032014422044481018012022040d0181242448,
  42, 0x6480d90490891092044412426440d1049091109204601202404208250151049, 42, 0x4056022044080c1842444088090108210404443050050090103070041241442,
  42, 0x4016022040da04a0881034432450900490882032414426040d0048088108209, 42, 0x149249303441204088051090109204401442244248450149050088108208405,
  42, 0x480892094042c22c42080ca48b5022012022482101080981022022042480c9, 42, 0x890490904032012422042101110480894034044100890881104032c2690088,
  42, 0x8a4022414024082501100480884032812c22100c91112084030a0001641602, 42, 0x20120424825010a08a10b20b4042412442082501081082104034022082100ca,
  42, 0x480981082044010600902032012422082101111104024412422500d0051402, 42, 0x44544944c0d00580818040d9081844089048091109209405201402404608118,
  42, 0x11920460144209b0490822016026040cb04b08a10307104908228204804a082, 42, 0x25120a212218141a4264408805908810920424324920a0c1801204088049088,
  42, 0x4040c8058081a040c1e41242099051088103442068108203068050088103249, 42, 0x2024440c91511822016440890c9249189289305254418091099109203241242,
  42, 0x1082094042432456460d90911022822042c80c9041a424440c8058091103201, 42, 0xc914824918830544324a0818414424480c848850224644a44c0c1a06049048,
  42, 0x254258149049088203642060102241068082243245211252254141e01402089, 42, 0x901030a104144124244464810a0490824412c26c424811804910224a25224c,
  42, 0x24944828848420520920620a1080d1242241060089203401402060203060051, 42, 0x64868224c2542180c18026040818032054092061110d1242201242404448109,
  42, 0x2480d125128206808910220106108810306905109110320921120a212418148, 42, 0x2042500c80418022040c1a014020818414420990d1149248199289306441644,
  42, 0x49088111208405441404248210111088102203211206214111049108403401, 42, 0x2412422842c810904908b10a2042424442484501090481104032424446500c8,
  42, 0x8120620c09008811820344664c0891892913032012022c4288118051088203, 42, 0x44c0892893086032034052510c8289488309504068050090103068088102079,
  42, 0x680891092044014024444081080881102104042062122140c814924830344a, 42, 0x2016426042081190480891082042026044080c18422442480c8051119203241,
  42, 0x44220440810908910820940424925120624a25220c214258209058099109204, 42, 0x1032140502114022014426440c9051088111204060081808091048088103201,
  42, 0x3052012444480c90d02491836014422440c90911094032014422080d9051089, 42, 0x418422080c81482491892893054412024040c80590911030610c9151248188,
  42, 0xd00490901034010601022424042480d0049090108204201242204408210148, 42, 0xd11092022422046480d01082022444082500c90d9249283078041401208210,
  42, 0x2432512120c90891018480d0190290303442061102061081a44091091101848, 42, 0x8a1082036c22c42480cb08a1092032422c40982812416422040c9050109203,
  42, 0x2822842d010b04b08b10a4042c22d00818412424440c90c924928320268409a, 42, 0x441079082241242204448250141a016022440c1801242089049090110204281,
  42, 0x890491102032014026080c80480818080d90901092034012426480d1210402, 42, 0x990418420992893022044086100c8048089118204442061111203069081844,
  42, 0x2840db08910b2032c124209b04a0911032832852860c8058088118204241604, 42, 0x1092084042032052460c81492893036422444480c80510891092094052c1242,
  42, 0x1110510818480c82884883085042412444500c814844850320320924a0c9048, 42, 0x20340360940a0c80d124928320921120a412418150048098103201602404408,
  42, 0x6828830360a41220c4181090c914928850960524a25224c254458151091111, 42, 0x21221411105908910321121808804180208a10b4022c4290090188288303206,
  42, 0x4913105044434450890490882094046436450818030510d1151491504203205, 42, 0x25015004809010820464404805110920325221408b28a3022c62922d40d1290,
  42, 0x2114464524542181480c84422114064124142181480c8188283241242444248, 42, 0x111211404601202404408110090108208404641442644448111051091111204,
  42, 0x6110184808a04808910a2042c12c22040ca08b1094032c12042c8250111091, 42, 0x4414080614032014486100d10500901112044012426080c1c40048048210403,
  42, 0x89108404401442204408610150090108209404061041848098049089108204, 42, 0x2101080490891092114052424442100d105108810940440140240445010a04a,
  42, 0x402404248250111089209403441442204248108050088108209405442444208, 42, 0x40a40c0c80d0150250304241642644648119048089109204241642444061204,
  42, 0x4412442480c18416420611036014040990591024412024440d9049091103209, 42, 0x30364605905108184464810924918828930420106109110324944a24c0d8181,
  42, 0x28b305681282081a812422840c1a832c528928628a14a05a08910360660a060, 42, 0x40c141e0120209a05a0822416426440d0041802090041a022040cb0cb24b18b,
  42, 0x6046416c2091041a422440c91511913036c16c209a04a08b10320524940624a, 42, 0x44506918307004808224520944620a44c15b08124520944644c1090c9251491,
  42, 0x6c10ab09b10306b05108206a048082283041ac0051041a4208a04a08b103443, 42, 0x4080c90d0249283601070088103060101808088248450310508605241069082,
  42, 0x480891182018101580d8249283068081a080910c9149259188291306201604, 42, 0x896486822012022444086101482884826020611020610d9248283201648088,
  42, 0x20524920620a20c18180160208804911021040440944a098298488603441602, 42, 0x842090048090103078041802081a41071082603060141a09606070298306203,
  42, 0x20c1490c9449188289489508607442410081801202081841061091103069041, 42, 0x28930520340921120640a24c6542182080c814824818829030644344920624a,
  42, 0x401402644648108041a024040c80d82481902993052416424040c80c8248190, 42, 0x4809110820420320924644a64c1490c9149449291489311508608202069102,
  42, 0x10914944224540660a20c1080c814824829048930644320524960660a20c191, 42, 0x4482100c914918928324344925124644a20c41421820911820220344520920a,
  42, 0x2591992893062452092060c804808811820444a64c0880c9148259189305241, 42, 0x40924620a24c151041c040880480818440c90984024034054124141100c9148,
  42, 0x50960524324520924644a24c1912482913036432452060d10d0190289304403, 42, 0x28930520320924624a44c15104909010920424344524924620c149248450310,
  42, 0x44918928849150960720521124625220c2142181c8111209403403249406060, 42, 0x2904903018141d10c925045048830951060724324924644a20c4144181c80c8,
  42, 0x4895106074016022440c814825118830420321120a412414658188151249189, 42, 0x1832842880890c924919048831050644344944a24c2546181890c8148449291,
  42, 0xa829030540a60c0910d118224625245425811128930260640a40c0c90d1148, 42, 0x2064122140d00d0241e0640a40c151042a420880c8448188488505205209606,
  42, 0x1018080d1059082a440c90c815124818828520921120620a41260c068510608, 42, 0x20424a25224c25411104909110321a21c0880d819029030464644a44c0d0090,
  42, 0x24524920620c150041842081801404098058402201242644248109048098108, 42, 0x901034414024440c9049090111204402644081843245249246110249282243,
  42, 0x20521120621221415005810820320360920a0c9051081804208101e41050051, 42, 0x2104032014042500c80d14482836414022080d10418424480c8048089218404,
  42, 0x20360124206010320924a081a022440602030600c8250449289605211049048, 42, 0x44c088041a024080d0081a442480c8041a42404448101a414422440d0049091,
  42, 0x10340106009110324324524644c1080c81511834032054060c804b08a20324a, 42, 0x8220320524920624a24c19a0480901036c12422440c8050098103641061088,
  42, 0x1036012422440da0ca1492501882883060610d9151183243245061183069048, 42, 0x24925124625224c2581c80418422440cb04910220320520920a20c14a049091,
  42, 0x1c805809010324520921120620a21220c2182080480818040c9148188303205, 42, 0x8820324106120224324560620a20c14805908910324520921120621220c218,
  42, 0x648119049089109211405078048090103241402404248118050108203061049, 42, 0x82801060082441602071103201079081c440c184320a098049202441442244,
  42, 0x19030424925144c454258158048088108210405241202244408250141c41444, 42, 0x24919828830640206110244a4520980418020880911182034426040880c8250,
  42, 0x2540881493022016022040c90c915018320320525124a4122142181d80d0148, 42, 0x1102042024042484101080490891192042412022046081080c8248188304251,
  42, 0x10818828848860424324524924a25244c4581c94814012442080c8041a02060, 42, 0x2481081884820690818442480c8048081804448109051111203441404448410,
  42, 0x2c8101e02204089181c4a24c0c1a026080890c914918a48b50b606441242204, 42, 0x2842c80c1a426480818026042480c908a10a20324120228406b2042812822c4,
  42, 0xad228c29411018929830320106908910920440112a09a103206078288303402, 42, 0x40a0c80c814818a48b50b60668668a20c0c905108a11b20420624a2cc0cb281,
  42, 0x28948a50a6050790891022432456c628a2526d42d81c804808a10b204243409, 42, 0xd015119b3042c26842886d010b08a11a20a40424324528607b281acc14a18a,
  42, 0x6034022c42880d11882993032132152160d10d114a18a29b4895066c22c4090, 42, 0x29a481ecc29414a18a2820a10891020610c924b18b28424924a28c0c9289491,
  42, 0x8a10328a4122cc298101e460490c914918b48a50a60620607028830360606b, 42, 0x10a101ac809929949960320320520620a6922d42981c905808910820424106a,
  42, 0x2d46d81c80c814818828464364528606128184c14a48b50b6036822842c8290, 42, 0x44a06b48a501ad81da08a10220124268428811908a10a20324324524624a2d2,
  42, 0x2042422c46880c4ec22c40890818042480c80c815019b48a50a606203205206, 42, 0x2903022422042480c80c915924818930544324524920640a40c188050098110,
  42, 0x60324324520620a10808921040320a20c2580c80c814860324324520644c110, 42, 0x81c44069203242204248250109249449189491319509607242404089488311,
  42, 0x14824819828420344924a40c1090c82511893046414022040d1041e422040c9, 42, 0x19028830564220406120320324920620a41220c21421820914824180640c108,
  42, 0x901092042432060892494481892884883085096086012422042481090c9258, 42, 0x25c10918930950860424a20c081c026040980c814824930420920a24c0c9051,
  42, 0x20919928185220c10809110821040424324924664a10180106808221924e21a, 42, 0x1034020711112032010a108810307905908910320921124620a21224c254218,
  42, 0x2501081492493030610490881034412426444481112481912903042410a0099, 42, 0x511607401208088089108209404401442404448109088119208404202244608,
  42, 0x60198304641079082069101a4808905108810921940524324945124664c061, 42, 0x8010700822416422042481090590818040c1c02068102061088119203403209,
  42, 0x9110260207110920307908810207905909910324325124664a6522542581c1, 42, 0x1112044580482894916032812c22480d10418444480c80500891082184050a0,
  42, 0x405601060098103212414098048202409048148248188304243209091059088, 42, 0x881092046412424442482101590490891082044016422480d1049089109208,
  42, 0x41a024040c1e014022040c1801202404250101e41202091058090103068048, 42, 0x50090103242604060203601242204208101841242444210101a014422040d9,
  42, 0x590820710418424440c180506024180c0c90c8158248444442060110203070, 42, 0xe4160209115924819930407105808220340520940640c1490c9148249184078,
  42, 0x8022040d10418424040d005810220324524924c10280104184506124184c0c1, 42, 0x20524924624c1418414020828412426440d9059402060049091109204068041,
  42, 0x2061080c81482432412084500c804911020324544920a0c80c8249189304203, 42, 0xe414420880492104032412424444081090c81482432416426040c1803245209,
  42, 0x4442080c83086020a00480981032014020611092044416420818414024440c1, 42, 0x70110202060101c084100d0290490310501818150098202442061110203442,
  42, 0x5018180d1081c440910901112104040612012422042080c1844448090511602, 42, 0x991092030610992024020681024024444080d00911082036022442080d0310,
  42, 0x881018080c80480904032410710891034420712024422480880891018080c9, 42, 0x40340320540620c1111912822412424500c818928830340620c089041844088,
  42, 0x6018124a20c21425810918830220460808809120940324620a24c0c9090208, 42, 0x24106909010306809010244a2526580d028849860324325144a252458149681,
  42, 0x30220340524920620c151042ac22c40c81092104036822c44080d0288490603, 42, 0x491882913032426c408a04908b1032452092c620a11b28b3022416c208b29b,
  42, 0x2042480d0041e826840c808a1022012026840ca1012442084500cb09a102684, 42, 0x442091048090109204069049091103070049082443061251283061051102441,
  42, 0x480881092040690490820680c8148248190289306071048082245246081c41, 42, 0xc915018828428128808a0cb1822c128409a08b2020610491026412422440d8,
  42, 0x2416420691032010780824010a00820a9041441242604408109051090103060, 42, 0x80208905911120306905108224340564960644a0683062014020601030b0041,
  42, 0x6480c1e41642091042842099049088109204641068082245646061303068041, 42, 0x1980891018080c80d1158259188281a4c1910d124928185224c061606442204,
  42, 0x820a80412416026040c80580818080c18414422040c80d1158259190281a4c, 42, 0x8422440c1a416422040d8041a422040c1a41061088103443445079183061048,
  42, 0x58088103442060102070181a0a0683032410680818040c90428422040c9042, 42, 0x40c2144181c91992913032412424040612040a1081c44091041802404408111,
  42, 0x404060203201402244408060405211246452454258148098202403205211452, 42, 0x60324964640a20c1080418424042481180481102036010b80901030e1081442,
  42, 0x24c109041a4206110364324964620a110151289303241402604448110288308, 42, 0x303068081804089050118203061091111403245206060281a0c1090d024184a,
  42, 0x41120624a2124141d10c9151188291305070081c040910580981036060e8288, 42, 0x50644120220420825014180306024280640a101c022440682030b1081203209,
  42, 0x81260c06851060720340521124620c214181a424446480c8248448189290490, 42, 0x25818828830524920a09118928849130860524525140a20c254149448190281,
  42, 0x24c0c90500881102040700901028080c1c420b1102201060081a440c1a43061, 42, 0x2100c2806042e06049258198290304071181a4a06930320106008910324a212,
  42, 0x700818040702030b8081241060098103241070088203641442069103442208, 42, 0x2434460880c8259181a4a0613054022482500c9658688703201060091108204,
  42, 0x21120624a452149041c0206810320321120640a41244c254418208050118203, 42, 0x61102241068081c040c1c016026040c8041e422040c9249448298488505209,
  42, 0x6909810220164206110364606128184c0c824844929148424524940a0c2802, 42, 0x510818040d024184a24c0c9051088111201850151043a426440d8059091103,
  42, 0x20a14b0d11424032452060c81502483036432c56c60d11410ba05a0826c1050, 42, 0x2032434490880c81481883040bb05b08207a04b08206b05b082683285209286,
  42, 0x2056c90d10d114824830420168220468811a09010b2032812426880cb08910a, 42, 0x20440344920624c101a412422440ca04a1022034052492ca11b0c914b2432c3,
  42, 0x40811024828830320340520920620c15a08810a2032812022040c904b08910b, 42, 0x30640920624c0c905008911120424324524a24c108251189289304401242244,
  42, 0x500881082104056414442480c80c92482834012024440c90c9150249198290, 42, 0x6422446481090418422080c90c925819029030524106008910344624a24c0d1,
  42, 0x252141a4320a0980c814918324324544a44c1090c8151250191288488507241, 42, 0x20206010820324324560624a21224c2141d10c9148448190485443245211206,
  42, 0x4811040324a24c2540c81102024016024046081090c8451189488309508607, 42, 0x8220206011820306808911020324320921240c414218188090202252254088,
  42, 0x40624a10905008840320624a089289602241242444448108051089403201068, 42, 0x48950720320524964624a44c1891492512883046026100890d0248283603249,
  42, 0x18928424925124c25410824844828949060524624a20c0d10c8249449189291, 42, 0x64106908225945a0911018480818460494883085096042414026440d10c9149,
  42, 0x2440c924944929149160524325140a612111089219403203209206060288305, 42, 0x4014024080d005009811820440960a090041c424040c90818042080d1041a02,
  42, 0x24a24c1490981082084044422044480c90901084034012480900c8248188304, 42, 0x9020840324320524924624c1490912094034012026080d0248282205249206,
  42, 0x18930440540940c0c1a012020900d814824818828524324524924620a24c188, 42, 0x14924220320520664c6542581880911192036010700981032426040880c9248,
  42, 0x64c1090c914818180a06030524a25208828848830850860540344644a24c108, 42, 0x2541490c814925018830520320564c0d10c818180a40c11028830240340544a,
  42, 0x2460692893030600902022016022042481080c814848850960520320520624c, 42, 0x64a20c0c81902826016420818024044080d0041c02081842448098090109203,
  42, 0x29130544624a44c0c90c915029049060524340920a24c1080c8151189284406, 42, 0x24c0c84c85424434452062521080c815118828930544640a24c0c90c9148199,
  42, 0x11818184a0613030a90881020610c914930324920c09128948930960444660a, 42, 0xd90d9148181a4a06130544a4524580c1c460490c914848850420320524a20c,
  42, 0x20520620a4522542181c80c815129148930950960706108910820320320540a, 42, 0x20420320920660a20c1500c8148248451489506201079090103242068102203,
  42, 0x3052432492460612893052540490c924928960420321120a218110051088109, 42, 0x60624324524644a44c14818929030324324545121224c2581880c8249189299,
  42, 0x20c4541c819030224324944a25224c2542581c80418420890c9148448488508, 42, 0x40a40c0c905120940344324544944a24c1490c9449289604203205209211252,
  42, 0x1890c924818829830525325508928950960324920640a40c109108210403206, 42, 0x1900d128930324324924664a24c1480c825044829060560320544924644a64c,
  42, 0x49860524324521124a214148449289483203205060183203205251252254258, 42, 0x1d00c8148248448289489508608443245249206108088111203203209060288,
  42, 0x24524921120a2122142181d10c914924945849050624324525120a412214218, 42, 0x444248210119049088103401404208250108041c022040c90c9249289509605,
  42, 0xc81492491892842432452490c80c815024324324920620c111050089103441, 42, 0x20324524620a24c14814924818830440140220420810a04808b403203245249,
  42, 0x890d91591834032050910d0182245406082e01202098058202061050090103, 42, 0x790c1e450890c914818320320560664a64c141a432052460d01c1068041a02,
  42, 0x2420601034034056060d10d115029030407005108240340540620a20c1580c1, 42, 0x11840324324524924c2581510490884034012022500c2e412420900d0142241,
  42, 0x5086082032090611992993052412442480c80881092084042052112120c8090, 42, 0x406068281c0c148041a422440c90c925818829830524324940660a412060318,
  42, 0x4903105086052142580880c914824324324920624a20c150098118203243249, 42, 0x6131151160824324907919129930520524620a0c814844224640a20c0c8288,
  42, 0xc90c9241c4664a44c14180660a60c0c90c814924918928520320944664a452, 42, 0xd00c1a460880c8258298304243249060198298305241078098103243205249,
  42, 0x4124141080c814184644a64c15131150220106909110320620a09118284a44c, 42, 0x64c25445820818848930960440660a40c0c9041a022040c818829030320620a,
  42, 0xc825119128948184c4542582080c824181224c06051060620320944644a252, 42, 0x19928948930960724525124a25224c45819019028830320a21220c254418148,
  42, 0x40810904809140324320524920c1080d014818320320944624a44c1480c8249, 42, 0x6412480980892022022084500c9149249189304203249099088202401602244,
  42, 0x20344964a0d11902883032022442480d104811120840420a258088049090403, 42, 0x810680c814824818420940a0894c95515834034052122141080c8150290304,
  42, 0x611082032432456462522541580d814180a06030420920c091198298303078, 42, 0x5086052c62d22940cb1882822012c22c40cb08b10840328a2cc09b09a102202,
  42, 0x881192042412024040602046416024440ca08a1094032d229408b28a48b30a, 42, 0x44c11104810820324320924620c1090c8249188289305060049088103061051,
  42, 0x601069089103071050081a440c80c815124929030524264406120324520924a, 42, 0x303061048089103441070088108204441644089049099103604049248288303,
  42, 0x201061119203061101249211606612254258188048090108208405445449061, 42, 0x14825019029030644344944a0c80d11491882913052416024480d9050089103,
  42, 0xc90490981032434490601984983106060600d014824818420520620c0c80c8, 42, 0x20244444810804909011020420320524920624c151451491511604445451454,
  42, 0x45119149150625125225425811815024828180c108148182401060090103241, 42, 0x6426442481090480818440c9149249189291305201402644448101a45209069,
  42, 0x30424324545124a24c4581890510891114042016424480c8050088110404241, 42, 0x44918928948950960724321124a2181110c914818928444640a0880c8149188,
  42, 0x15158124320624a2122141480d118930306008810244324544920624a1490c9, 42, 0x24324624a0c805109010324324524920620a24c189250282201442244208250,
  42, 0x4064124142581490500881092084054014026040c80c8250448189289308607, 42, 0x45224c4542581c905108910920940524320624a0c8448289488309508606251,
  42, 0x20611105908920306928125144625245425814805008810820840525144624a, 42, 0x4040610418420910510891092042412022482501090c8249189304243205209,
  42, 0x201402604408410150090110210404201602060103060041e02089050090109, 42, 0x111204061059082061041a424440c1a01602091049109211404641642071103,
  42, 0x81844448118041a026040d1050088109404643071151259191305641642061, 42, 0x68041241642061103401602068103060050081804408108048108203061051,
  42, 0x70058090103641061081e440d8050081a040d9049091111204641202069103, 42, 0xa0640a40c1510d11512432432450791830700418020b0103070042c02060103,
  42, 0x4440c28016020980500911030700418020701018081018416422440c80d1241, 23, 0x18058081804408109041842069103441642
]


def piccirilloTL5FullObjs_m4 : List ℕ :=
[
  4, 0x7c001
]


def piccirilloTL5FullDiff_m4 : List ℕ :=
[
  19, 0x100081cc604012a0c0040147001
]


def piccirilloTL5FullObjs_m3 : List ℕ :=
[
  22, 0x7e001f8507d101f8007d0c1f8207d047
]


def piccirilloTL5FullDiff_m3 : List ℕ :=
[
  42, 0xc130f4813890c118100dbc83cf0010495120472011ec34a4414c1500245147, 42, 0x2c1a4f05401200520600404000212a0c14000419451c000604d0513c82e13c0,
  42, 0xe1500405004a131385101440081ccb04814f12a3004802801c90805414414c1, 1, 0x1
]


def piccirilloTL5FullObjs_m2 : List ℕ :=
[
  42, 0x80507f0c1fc307e34280c0a0081fcb07f281fc107e241fc107e201fc707f196, 25, 0x1fc407f041fc407f38280507e14280007f102
]


def piccirilloTL5FullDiff_m2 : List ℕ :=
[
  42, 0x5000c15c918106205d041b4106305414d041b0106801d081b4006b041bc6456, 42, 0x19501105612a38840030110194d00501b04a282049053041981f190582e2681,
  42, 0x61041ac07ca2c1096001101f0504604318005c0a10680a8065041a41067052, 42, 0xb87b41883fc1b05068081b4106f0172130a278006a05c001b0006805d04d069,
  42, 0x5c7203066041a81641062050041b01068001940061001ac368106330f01e041, 42, 0x290040003ac704c04838b0451313c11810cb8d22c4041a80641540140601280,
  42, 0x7ce49444058124f40021414118dbca201073701304060048167065501a416c7, 42, 0x5c5241443801984f41a81062041b01068081b40069018001ac10630c1bc05c0,
  42, 0x501a4f06105a001bd47cc1c006400180b84194f06904f14e002041b40600500, 42, 0x24c3d100904e37040006450504f0433ca24301601327806a63d54010020f065,
  42, 0x847001b0306d018281ac38c18c95014c306604e501a945410602e106105a3df, 42, 0x3400670121c50010004071ec06404b04501b04604306506729005e001b80082,
  10, 0x110026d00a11c1
]


def piccirilloTL5FullObjs_m1 : List ℕ :=
[
  42, 0x201fd50a02428470a05028130a10428120a11828110a040284f0a0242846070, 42, 0x58284a0a12828470a12c280c0a12c28560a03428090a04828410a02428080a0,
  42, 0x6028440a014284e0a11028050a10428440a10c280d0a05c28430a158280d07f, 20, 0xa16828090a16428440a104284e0a0
]


def piccirilloTL5FullDiff_m1 : List ℕ :=
[
  42, 0x59514370063041f4044006d0c298f06205330e041a00381a4305005a142070, 42, 0x596042b0107f0029c006f242a000ab04290107e001cc00a62819817540663cd,
  42, 0xa019800710029c00943400a336f5010140633c1b000ad01e041b4f062018053, 42, 0xac107b0ff0aa401b8107a001e4107b0e30a211e008042a5430f0763c6002946,
  42, 0x2410671310a1002c0285238294207f041c4e0ae04e001b830a70428010af0c2, 42, 0x680065082b41ade0e00a600188c4419c1a01f1605005505b43a06d0429814c8,
  42, 0x71001c03842a010ab0c1cc107704288c06a0419cb06813d06604e0028cb400, 42, 0x13207001c002a00069001b0106b0c1cc30722d9002c010a9002b000a5001980,
  42, 0xac75010a1001e8006a042b06a4294207f041e40075042889062041a810a5016, 42, 0x1d041c410a70aa34165b1403c178160a10106a041fc00a7001f1c0a001a041,
  42, 0xaf041d440680019c37400640419815810a305c0018c068206d0c298b401067, 42, 0x1d000600a207519c3cc3c1d8007d63e06c0510029015470601310a5042b81,
  42, 0xaf001e400aa281b00061052001c400c00a7002bc04006881c10a9001d840a5, 42, 0x8105c03c2c81b0544106501e0584cc042c0107a082b100a50c1fc00ae002800,
  42, 0x8c128107d042b406c706435d042a4f30c0643893c1d8618c0a518d3591c5741, 42, 0xb000a4015001f810730133710723d304404807c1810c114000600010f181f02,
  42, 0x6804e0190aa7006816c80ce0a5081fc10a701934280106f002a01f01a41f01, 42, 0x402bc07030ad05e3019c010f310ec190f18e28144154f06501b24f0aa75b100,
  42, 0x6a002b000a504e001b810a7041f075c106709d0018414817c02c107422b0a3, 42, 0x429400a7041f01070042803b02a120ab0e007e081cc4f41dc006210288e7c0,
  42, 0x8cb131289040067002c000a50c1fc1e01c44c429c107c00280806f4c2b00076, 42, 0xad05e01841b07c06800c04198058150040178728010020124018104e1c108b,
  42, 0x4013c06c478060a180740200254180081340641941d001480a3040057281f41, 42, 0x61581901b1241f38b042bc170106004194078c48006705d06b2000710029df,
  42, 0x61082941f41fc0071041e020a7082800079082ac007b002a8c06b0019c3741, 42, 0x79002ac168006b001ec00a22818c0747070041bc0073041b4007219a0019c1,
  42, 0xa7041f0107004d014001a4006c001dc00a20c1c8f5400a104184307f041e00, 42, 0x64501d941810a50650800013d406c0553c194d2010b0002a413010a5041c41,
  42, 0xa50028cdc82900065082b47069041a1b1803813417017861412000a963f314, 42, 0x20018104b8df38705700f01b24b701a0106e010042ac006b15843c0a9041d88,
  42, 0xe42801075041eca7410a5041c010a0001a400630c1f810770640a2201840100, 42, 0x3400ac002948b01fc00a0042ac506d00184107a04294207f001e010a7041f05,
  42, 0xa400647c29410a3001b030a41819410670a606100198107404181b063001887, 2, 0x42
]


def piccirilloTL5FullObjs_p0 : List ℕ :=
[
  42, 0x4428930a22428890a15428920a22428c60a24428900a33c28930a20028820b1, 42, 0x428880a154284f0a15428940a170288c0a15828890a15428920a16c28910a2,
  42, 0x3428c70a27428920a16c28890a220284f0a22028550a22428920a24028900a1, 42, 0x5c284b0a23428560a200288d0a36828ca0a20828930a250288d0a250288d0a2,
  42, 0x1028980a21428c30a22428d60a36428970a158289e0a220288d0a20028940a2, 35, 0x28980a21428890a16428980a24828890a26028ce0a36828920a3
]


def piccirilloTL5FullDiff_p0 : List ℕ :=
[
  42, 0xef002e029829400eb043ec00ed0e10e9302ac10c28450410420440481800b1, 42, 0x4017401000f8401f543404cf7c12d0ede01d18a0428000ee043e430bc043d81,
  42, 0x640670620e90603c0347b02a810f004f04300b0450650af04c052056001c81, 42, 0xb4001d80075003d8006f6c1e439c29400f3201a030fa0018410eb043b40071,
  42, 0x2dca0a42d80510828000400f51418010ee2e207800206206b001e81ec2f00, 42, 0xb4043d8107d0428c106307c0a5083e800eb003b410f80600e95819804c19d7,
  42, 0x100442050419800b70029810a0043d438428800ee08190307a001a41f42f01, 42, 0x77002e800f448d1039810bf043e4107b042f8507501901700f0aa481580060,
  42, 0x41c00065041a800a6592002d43078041ac00690c1bc1079041cc10e4042e02, 42, 0x839410f1241b006410650580110550090d6001801290681075041e4c7c1066,
  42, 0xbc001d49e418c10e4003e8006c3d60019400bd042bc00620640e6001f8306d, 42, 0xd800e50428490f114290306e002bc10620a40a7002d400a2041ac2064001a43,
  42, 0xa00029c00bf05c041ac006943d0bc002944803cc00680730fa402bc00f0042, 42, 0x5f05801105500905b59e0d600180129068c2c1943dc1e02dc00a4002a41440,
  42, 0xd41942003e4007d0c1bc00630439010b80aa061002e800f4003e0006c5d4019, 42, 0xbc0439000ed042cc90a005904d041c010b70580050c1b800bd002bc10e6002,
  42, 0x4c2f020ea2e40f6042e000f31a90eb002ccd079043a010a0003b010e6003b81, 42, 0x74041a800b5041ad65010a804390106720e0438410ec043d400e3003c800f9,
  42, 0xc000e9241bc164194d058005002f40062043982078042003e410a3001e4c301, 42, 0xeb0aa0772c3b42981c420e9559002e46a82c410ac002ec10ea041d890b2002,
  42, 0xf5003b81078001c9b40006b041e830bc042d01076043d8106f07c073003e80, 42, 0x8810f9043a800e7043d810b2043bc00b8043d000f1003a4e0a80aa065342801,
  42, 0xeb043d000b3003a5307366034f7c05c12c10413147870820b9082c400f5042, 42, 0xc410ec003c80064041e810f94c2f010b4003a8e0f60038010b6003cc00fa06c,
  42, 0xeb003b40067243e01803a41a42b41b4199b58007a041d8007715d0e10b9002, 42, 0xac107a0445146610bc042d01076043d8106f12b0a5143cca06807f0fa341840,
  42, 0x22d0f000f3583c53d50c28000af00c043d4f494780580060003b81078342081, 42, 0xd810ef042b400b8042ac1061043ac4a82cd106a0b26543410aa51f382dc10a4,
  42, 0xfc10e5003d000e93c1f800e8041d1c0ec7439800b5043e400bc042d010ea003, 42, 0xb430e94019c00e8042c410ac043d400f9043a890e7003d800e0703bc10b8041,
  42, 0xa800a60028000f506b060043b838c1ad006907b0bc002d000f60c3e810eb043, 42, 0xe010ab0418400eb043d010ed002cd407701300705704e0462e36861c00b7001,
  42, 0xae042f410ec0039800f5002ec30f90e10e74c3d8107d0c3810f83bc00e4082, 42, 0xb400b700290006a0e30a0042fc10600787020bc0829410fa04184107b301841,
  42, 0x42c030fa041fc10eb0428410ed0620e950298106e00190d063042c0106d141, 42, 0xc00f00028000f52428810ee041ac1064001e81ec2f000b4001d800f60aa0a5,
  42, 0x43ac1077003d1d0b34c1c800ec003d810ef043ac00ed142881600441080504, 42, 0x42c4106e042b1c0ec002ec10f2003e520bc0c3a810e0002d810f3043e8106d,
  42, 0xe80438410f5042fc00b50c2f010b4083bc10e40418438c3b410e2301ec70ae, 42, 0xc3a570aa04194044154106241e0d600180107e041d410a3081b430a1301901,
  42, 0x43e520bc002d020ea003cc10ab042e830f4041ec20fb042f810ed0038800b3, 42, 0x810a80029400680418470680038428429010a60028010ec003d410ee0780f2,
  42, 0x83e800eb0c1dc00ed083a5b7011c10c1140240181cca0480002010580029c1, 42, 0xf50429c0060003b8206b0c1e8106907d0bc042d01075043d800730429410f3,
  42, 0xb02e000f3003ac10fb002ccd0ac27a066042dc10650429010740116d50c2801, 42, 0xc39400f4041b1a0b3641a410ec003c83fc3e430bc22d0ea043d810ef003901,
  42, 0x2ec10f2003e520bc041f830ea0439c00b2041cc10f30c3e810ab0418410eb, 42, 0x41ec1067412019045015052014146003a05a02b830b10c2b010bd703b1f0e6,
  42, 0xf7002dc8b82901e02a4107404180106b014082f010b80829410fa002e800f4, 42, 0x8f05828543f0bd002bc90e607e30648107c20207a1020b6103c430f8441d81,
  42, 0xf000b46c1f800f60428cd073043e810eb0a807b343b430e95818006483430aa, 42, 0x41e5f0713173419800702c28106c00f5001f00060043b818dc041ac0069082,
  42, 0xcd10b00039810f2003e410f310294065d06504f40e1d2356041e00072350040, 42, 0xa03e430bc0600ea043d810ef6620b8003cc10ab0418400eb0730ba3730f4082,
  42, 0xa81880078042002d91801b410e5002841071003c4d5410a6043b000b5003c85, 42, 0xbc042b410f3042ac107b003ec10be043b400e20c3a4e0a1002a810c16102c2,
  42, 0x6413417c15c13d039d6c030748c78d58d40474100e2400e1041d000f5383c92, 42, 0xf2003e410bc002d020ea043bc00e4042e000f30018400eb00389c0b3481e80,
  42, 0x8c0073083e8307f003adc0ed001b020e94418c00e81680ec002fc10b50038c0, 42, 0x9010a5043cc00fa39a00198d0a0043d400ee07d0bc042d0007e043d8107d001,
  42, 0x22d0f1043e080a9042dc10a4041d0106a07845d0a00429c0060002d430bc043, 42, 0x5028cf079001b400e50c2841e01c410f1511002f410f27c3e420b60428c10f3,
  42, 0x1c1c410aa2e50653c2f42dc398b992501f0d58007235039d3c3e4b941f810b6, 42, 0x429410f3041a000fa001ec00be4c2b810b7003d410b5002ec1069042e000ba,
  42, 0x6b003dc10b70650a40650a90110428010a701c1ed0f2001ac20f9041a430bc, 42, 0x1ac1f42f04f82d010f6002b410e40429410f3003e800eb003b410b3003a55,
  42, 0x84007f003940071043c41f01b164c10b70429004430a07429c0060183b810bb, 42, 0x1804b1ee06e07c0af0028900810720019029c2f0006f042d800b0403e81ac1,
  42, 0x3cc1941a010fa0018410673d0043a010bc003a810e9101fc1942a810f0003, 42, 0x3df601040581060048248002dc00a4718051002801060002041ac20bc0e70a5,
  42, 0x6630bc1ec0b40439030a5003e810ab003ac10be003b420e9581e056414c15c1, 42, 0xe9063062003a010e1042dc10a40428010f5001801d83b817010bb0038c006b,
  42, 0xf020b4083d84f41f400634610a507d0fa06b0610e007f0c3ac2803b420f81bd, 42, 0x456640a0042bc33020f51d2001f03b028830ee2c2041ac3064081e82111882,
  42, 0x9010b80aa0ab003ec1067042ccc06e3590019803420aa0670700a03c006a2d8, 42, 0xe800760a106f041e410e4001dc0071418042ec00f9082d090a8003bc00ad043,
  42, 0xc2f000e4003e800f41c29c04c507006b3c106a001002d41078041c8106b001, 42, 0x3acb0ed003e020e97c1d004c10c1441f1507c5814015071010f5042ec006b,
  42, 0xd41482902fc1060183b8199c402001ac21010690750bc1c2d010f6001cc60fa, 42, 0x419c1883a4189e059001980341f82a810700cf0180453428016c80af0cc043,
  42, 0x75003d8206f001e400b80e70a5003cc80680c3e80061043ac10ba043d010ed, 42, 0xdc00a42d80429814420a0003d41060043b820780020c1ac207a07b0bc002d00,
  42, 0xf030f0011055042bc0783580060041d42903cc00f82828c1ad9001980070002, 42, 0xa42d580bb043e400bc002d010ef0a80e4002e010fa042ac1061043d000b3401,
  42, 0xe81a01f43e820610c3ac38028430ed1ef0671bd0e9062065003a0006a003d41, 42, 0xf41ac207a2d44620bc082d02076001d420f6081bd00a30670796650a5083cc1,
  42, 0xc01ad906c7c20b707e0a42d805107b0a0083d4107c0ed0600c3b86ac1e00086, 42, 0x7e0fa0418440eb283b4006713f0e975b0019810ae042d010f6002c80063181,
  42, 0x42001c81f81ac807a1f00bc142d0107607c075143d8106f1210a5203cc4068, 28, 0x6d3202dc80a41d829107a0a0143d4a060103b81078
]


def piccirilloTL5FullObjs_p1 : List ℕ :=
[
  42, 0x4c28cb0a37029000a41428ce0a30428c40a40828cb0a328290c0a31c28c30fc, 42, 0x5429090a44829120a36c29100a44029110a30429110a42028d50a33c28d50a4,
  42, 0x7429120a36c29100a35428c10a45028dc0a430291d0a36c29090a35429080a3, 42, 0x5428c60a30428d50a35428880a35428cf0a33c28d60a37028d60a47428df0a4,
  42, 0x4829090a36c29120a36c29080a33c28d50a33c28910a35428c10a36c28db0a3, 42, 0x3429020a40828c70a358290d0a37028cb0a44c28d60a42429130a45028db0a4,
  42, 0x428c30a35828dc0a32c29050a47829180a40029180a41428c40a47829140a4, 42, 0x5c29140a420290d0a40029180a448290c0a45c290d0a32c291e0a32828d50a3,
  39, 0x28db0a41429180a36429050a40029018029180a41429090a46028d90a4
]


def piccirilloTL5FullDiff_p1 : List ℕ :=
[
  42, 0xf470e20029c00a2283a410f9382fc04810c1041181cc204c0440100002400fc, 42, 0xa4106600f0418005007c5680079001cc9ec3f801340c48400a60028000f7043,
  42, 0x6905e041c01077042f000b6042fc00a6041f40075041ec00fd0029c00a2542, 42, 0xc010ba044dca0e204288107106506c041a800b90429010a80028400a9002d41,
  42, 0xe8312805a044fc11391790ed0c2a800be044842135083a81129043c480750c4, 42, 0xe807410ac002a02b170a60e166612400294118006d043b01063001e831340c3,
  42, 0xf81126044c81122042a010e5044bc10e6044a8113b243b999c4983132056044, 42, 0x7c2e415ce06d042001a4707a0a807705a002f800740c2e01135001e00129401,
  42, 0x9c044106504e04184106800c001a518d0041f43075003dc10a2508042dc10a3, 42, 0xac113d044d400fb044f810f7001c500ba04180e4810730430419000a8049041,
  42, 0xb000b9003a000e91039810f50039c10f8044e010b5044f0013f004c40139044, 42, 0xe01981a0112e004fc013106c12f042cc10e6065137002d0b0a2004b5807a042,
  42, 0x50107e042b87c44c81f04e8312c0048800b9044d810f20428400f00a60a5044, 42, 0x8c1137044ec90f55028d66cb941e800af501e000b3181c4106c0419c0280784,
  42, 0xa2181301069004008010001d410f72c4084c8013a003f00138003bc1131044, 42, 0x13a043d410f204490013f042d810f1061075044dc00e2044ecd0b701200300e,
  42, 0x9401200c3e8113f044e40135003a800ad0a4137003cc00b4481902126084c80, 42, 0x3ec00fd104a811274038c3a01d83126042b89f04c81cc4e810eb004902982,
  42, 0x6d05c2dd004c801220c2b000e7003c00124044e000fe003bc1125004e430f4, 42, 0xcc107d041d410b404288f0783c1bd40663d6059081b8b95f0a86cf06b015464,
  42, 0x130043cc70aa041cc2dc28c00a8064067065065041841068501e81414078002, 42, 0x741f1f002a0299b041941061041a007001010a22d007c5c1541100128002bc1,
  42, 0x44f82130002e83137044ec012d5428800b9003a010bc044f840f20aa06207c, 42, 0xc1d8113a004881136002ec1138003b00134004fc113d0048430ea003c410b2,
  42, 0x802c82804f820ad4c28828c4b419c1f0112c044f010fa044ac1123143a8307e, 42, 0x2c4c0690880f468213f082d82804f59a02f800741600b80c2bd6078082cc2,
  42, 0x902122302b090b9301b120a8049381ac3d42ec30a50c4e030680dc0a00b5042, 42, 0xdc10e200288013b0a10f9001c4c06a66907e04180313a19d1310b70a00a30c1,
  42, 0x630e6001ec01370429c1133043a5d0ad781e5b06c004d800a104280107b004, 42, 0x90e0e8003e010a9003bc012e01e043e800bc702fc30e5044bc00fb04298007d,
  42, 0x2b01134044f810f7103e43126002f4012c0c2e400eb0038400e713e0f0484, 42, 0xedd0e1044980079043ac00fc004f000fb043880071202d4007300505100a102,
  42, 0xe81125004c4013d1a912f0660a6043c4113e0448c10e6043dd9a84dc00fd104, 42, 0xc8513a0c4b00122002e410fc0428400f0004901138003f8213c044b83134483,
  42, 0x8410fe041a41077002d831210029800750438800a70028810f93dc084999ac4, 42, 0x95c12e044c4113d044bc00b3044f800e6004dc107f5c1dc106a041b010a8002,
  42, 0x1f800ae0c4c81b41f010b0044e96062084b1d0b9004d800f27028410f0042, 42, 0xa011282e7130003cc00b40028890f0399003fc10ab00c701d01135002b4706d,
  42, 0xb000e10849001340048400f10428010e2043a4007130184106e042a00061001, 42, 0x282126042e410a80438400a10c4901121044dc113b043e4a0a00c4981073002,
  42, 0x4981122044ac10e5044b450e800f04b012014002a000720420cc053001d4a, 42, 0xcc006204184006806e06300c156041b010a8381a40070001d410f7002887060,
  42, 0x44c4113d042f8112f041e000a0002c8113e00398007b004dc00a2041fc18c1, 42, 0x742e40136042a000f26028410f004294008b063041a5c12e06307a0b407701a,
  42, 0x2f410fe084d000f7044cc50f7081f8313246507c0c2c0113a084b0e7400a3, 42, 0x9820ff04b0028c10ac005017002ed0601069001e98074044d41129082b4e062,
  42, 0x131004e42884f4012f044d400f1002802884f810e6301ec1137004b41071702, 42, 0x884b000f50048800b90a51360c28400f0044e100b5044b819c1c020fa004fc0,
  42, 0x4d07850138100418107e043b800f80038c10ef003d010ea1c2c40079084c81, 42, 0x6d0181de0039c00f2044f00139044ac113d044d400f1044f81123043dcb0b8,
  42, 0xac00e7043c010e8043e0112b044f410e6041ecc0ab041bc10600990c1b807c1, 42, 0x198306201d01f041b020650060418c0069041c0068b4800730448810ac043,
  42, 0xb5042002c41063001a4f07a00815a002d8c0be042bcf07807c0a004289906f, 42, 0xa2004ec113350290107e002b81060002c007540a30419000a8049042941701,
  42, 0xa8003c810a10c2a40070083e800bc004e4113504298007d001ec01370429c1, 42, 0x6b0553c1b4020c301136043ac1137044ec10f9041fc606b002f400f5044d80,
  42, 0xfa044e4112b004d400fb004a8d0ec1a806f501999b1605951f05b041940394, 42, 0x7d002c8013e0c2d1c0a2044b5a0750449810ac0038400e7043c82124004b83,
  42, 0xa8282940138002d400810b12c18c906901a044fc2902f080b6004f410be0a4, 42, 0x7d07807b0429c30a2044cc0071001fd2067081f96060284e817400a304489d,
  42, 0x1d400e93c2f400bd002b010b92029000eb2419c0281e42a407800bc042980, 42, 0x9810e9302cca5830ff002dc15c00e8286004d006810be001d00135104a4013e,
  42, 0x7d001d400a23c10c49800e10039c10f2042842124043a010fa044e40135043, 42, 0x74004dc60630018011cb0730019010a822f240067001940061001a01200400,
  42, 0x449010e3044803b038001390c3d011350a21272838010eb0429400ec003b41, 42, 0x341d8106f35d0a806a042a0006b6c1b4008b063041a406800a22db004e800ff,
  42, 0x389e81f810b0044e80122044e16061004fc113d06e0b2044f800b4004b4107f, 42, 0xb000fc0039c112b0448400fb0448c112d203bc106671f7db041041940700007,
  42, 0xd81120044d01128042a9d121042e000ea043c41130242e82137004ecf07f042, 42, 0xe8112d0049ca0e7045002a00440072001a414c1f01d400f7209001f810b0004,
  42, 0xc018c006905e041f4107504288d5401380c38c30e000390112b004a43123002, 42, 0x42c8113e141d400b40b50a22c4b41941c810600c18802c07407c00a80c1a08,
  42, 0x7010b538206c0b106e063181a4020140868013f282d8113d2c2f88c42bc807d, 42, 0x13a041ccb7410a30419001220ac0a80490419c10652029411380418480680e3,
  42, 0x13b1c2940132003c80138003e820f4044d41123004dc0127243d8307e201808, 42, 0xd800ab003ac90ec002a86a83a800b41c2c010a8002a401340048400f1044dc1,
  42, 0x7f1c2ec1126003f0013c003ec00f91439002c048007300904600a0901c5001, 42, 0xf410b206413e081d420b408288012d741e40126043ac1124003e0013c043bc1,
  42, 0x671ab0650429411380818420680640b5090004fc00b606413d002f80078081, 42, 0xac1a400b6041fc50690c1f819c1980060044e820730730a30048830a80091ab,
  42, 0x12d7428c1134002f010f7003a440f3005001b0178107d041d45441079042d41, 42, 0x141a5f070004fc00b606413d001d020b3042c81904f80075082b410f7042880,
  42, 0x44e800b70650a30048800ac042e400a80e10bb0429411380c1a01902d40063, 42, 0x139083d0012f004a80127203ac01d1819001b8006501507c6062c307e06506f,
  42, 0x7f06007d042b000a4043ac006704a002a400bf041c480a8004c80138043e81, 42, 0x232121003c4c0a0044f810750e10ba001ed313700388113b704b400f9041c41,
  42, 0x42dc0122042b000b9044d805c10a1046044e0212035a004fc10ed044f4b0be, 42, 0xf010f2003c00124003e010fa003b400e4041d001350449cb0ae056001f0113a,
  42, 0x102f0013a04490313c004fc0139044d460fa041cc1067011041f41075158041, 42, 0x3e00138043b010ef0039020f40039400b20448c90b2044981132044f010fa,
  42, 0xfc8b03d82884d400b3002b400f3182d801c1f0b041cc114128b88c044050203, 42, 0x1ac12e043e80125044ac113d044bc20fb04298013e0039800e23829d40e2003,
  42, 0x70020140568107d041d410a24cf0c4c8212c4c2b1d0b9003f020e77028400fe, 42, 0x137003cd406e04198106000188107300304190006c002a0124106701b0c1941,
  42, 0xe806410ff043adc12400294012004c0c3e8113f044e4d0ed042a82135003a81, 42, 0x2d000a22c28420f6002ec1135044a4113e084c060f1122126042b83132044,
  42, 0x122003941123004b460e9042ac1941b810a8242ec0061001a000b8042cc10ad, 42, 0xbc0848410a604280007d003f400e23429c10a2044cc00f9481ec0132044b00,
  42, 0x7458198006405b0f606500e157041e400bd042b01cc1a840b9003f81cc1dc0, 42, 0x79042f5c0b92028400a90737810bc042fc00a600280107d7029c00a2004cce,
  42, 0x6513f042d8013d042f800b2004f9607566d130003dc20f300288112d783e00, 42, 0x4e800a30448810a8057002940180138081a000b50418c0069041c0613401a,
  42, 0x6404d202a00067041001940061281a0040a07d281d4a0a2407081f8006f016, 42, 0x44c8113a003b810f60038010fa044e400f4004d4a0b90653ca060047001cc0,
  42, 0x4ec10e93829c00ff042ac00f6004a000b8044d49129044f80130243941076, 42, 0x750828907c3126005043ac00e1084901069042f000b6002fc107d004dc10e2,
  42, 0x670660018020730e006e0c2a00246ac19c6ac194106b081842068090081f42, 42, 0x84f000e0044fc11392439000aa704ac10f4004f40135004f801234c2b1006f,
  42, 0x61201a0070140807d201d480a23530049800b0003b800ab043d811241aa0e3, 42, 0xbc10782e70a0002c8007b00288107f741c01f018001c1073282a01067041941,
  42, 0x9010a80090428400a509c082d400810b10018c10690c81696830b666e0be082, 42, 0xd0107c00295b063042c810a2141981ec1f8007900180007c0c2c017420a3081,
  42, 0x58024306501818d004d800f8004e030fa044fc1131044e40135043ec1123283, 42, 0xb81121004bc1137044b490ed6df002c42a01e82d01dc107814194006f041980,
  42, 0x41b406010800b10cc004d02128281d42903a4f0af0049800fc043843124044, 42, 0x9c2065081a01063041c0240068007d001d400a241901609904b078148ad7006,
  42, 0x29000a8001a400bc042d810a0041d48068001980060012001cc10a8009001, 42, 0x13c044b8013406513d00484012f043ec00f1043981137004b400f9443ec1073,
  42, 0xfe001dc10bc041f4013e0690fd004ccc0be084c83b04b000b90428419c2a40, 40, 0x44c810eb043c01124043bc00e50428870b4042f41073042b0006a7c3a00
]


def piccirilloTL5FullObjs_p2 : List ℕ :=
[
  42, 0x14294a0a528294b0a51c290c0a450294b0a558290d0a45c29430a420290d160, 42, 0x54294f0a570295c0a558294b0a43429440a510294e0a564294e0a50429180a4,
  42, 0x7429410a56c295b0a56c29120a64029550a51829410a55429550a55429080a5, 42, 0x5429410a614295c0a51c29410a52c295b0a56c295b0a554295f0a44429550a6,
  42, 0x4295b0a56c29410a554294f0a57c29460a50429550a56c29550a57c29110a5, 42, 0x2429460a42029110a42029080a424294b0a44c290c0a56c29410a55429410a5,
  42, 0x5829430a570294f0a50429410a56c294f0a55429110a44429410a56c29120a4, 42, 0xa52829560a51c29418429470a558295c0a52c295c0a51c294b0a52c29560a5,
  42, 0x630a52c29440a57c294b0a56829440a510294e0a41429440a564295c0a5062, 42, 0x28294b0a43029430a55829100a558294e0a51c294f0a420290d0a558295c0a5,
  42, 0xa504295b0a51029590a51029410a50640a56429410a554294f0a56c294b0a5, 24, 0xa564295b0a56c295a0a50429410a510294e
]


def piccirilloTL5FullDiff_p2 : List ℕ :=
[
  42, 0x43c400ec042dc10f3042d800fb1680ee0650be052054131141e09040140160, 42, 0x2cc0081303070002f01074057002c0107b042b800f7083b430a4003c830b4,
  42, 0xe800af001ac4073056001901076001a000b5001bc0170041e000a3001c81067, 42, 0xc4017804490113a0c4b0016f0459c00f3004cc0129042b00176084c170e4001,
  42, 0x45b41174304a83dc49c3164042d41170004c80136005cc01280458020ff044, 42, 0x70044001d0106c4da0049c113c04598013a045d411220049410f3004a41176,
  42, 0x1add073056041d81068001bc0078041a80071081983040072019041b81303, 42, 0xa2002f41e43e410e2003d81161003e0ba03a800b6042ec2945d0016b0620a6,
  42, 0x2f91981d410e90597419c00b3003ac00800e1042f020e7003bc10f1085bc0, 42, 0x6000407017c2a9704280007b350043940073044f80064004c800b8041c4007e,
  42, 0xe2043cc00f61200f5003a800fb045d010f4682fc107301a01201b00d001d40, 42, 0xa417c1135013041d010a0008001b01cc488112c0029010fa003c00125043e41,
  42, 0x42dc10bd083e400e2004cc10f8003a81f03ec10ee70290016a044981062043, 42, 0x7e042f820750780e9015042a800eb013041d000a007306c0429011201680ef,
  42, 0xb001720c3f81cc3e410e8042d9f174045ad7137002bc0064001a00136001881, 42, 0x170002f81e01d40700162059078067043ac10804c00a707807b044b010f1003,
  42, 0xd82843edc0b52049c1138045c0013c044f4016e044e81163044a490fb083801, 42, 0xd000a00029c506c003dc50ef003e810bd002a400f90038810f3043e010ea042,
  42, 0xec00a2588401e800af002e80064001f810be103a405410aa0438404c00bc001, 42, 0xd812c106f041e0f06a04198106d001046359051001a48bcc041c015cf065041,
  42, 0x503a4f0725029810705029d19c5bcf172005a4b130001e8106b06b073016501, 42, 0x403b000750590019c10804c10f7003c8316f043e800ea281d5407f044bcf075,
  42, 0x298191f04490112c043bc00f1003c020fe003e470f37c3d810ac043d420fb, 42, 0x448800e4003dc10f204480016f044a80134003d410ee043d100ac005c01062,
  42, 0xbc0448800e404480216f002883a04d000f5384f86b05a8007346806205901f, 42, 0x16e505e00175043f40137044b800fc24380216a041c40062001d41cc3a407c1,
  42, 0xec0127004d80166585d41163004cc0176045941177005d0a1230a113c003fc1, 42, 0x980135081c010bc0029c00e4005bc20ad0028830a8284d010e8002b010e6502,
  42, 0x70dc4e0060990419cb08e4c107b404005a81b01fc10710c2ac1843a41072002, 42, 0x3dc016f003e800a2002a4a134401c01f0705a05204d0a614107507c241041,
  42, 0x3cc0165045aca12d401e8016a041cc1068001f8a0e9004d420740029c906c, 42, 0x1f2074048041b000fa043d410ea3de0449c1170044f0116e0650e7044ec016c,
  42, 0xec042a0d172284cc40ea7c3cc1073741901068042e01075003a415400aa0d3, 42, 0xc5b075003a4107969c00e0418d665b067003ad60811216d36c1ec10b9003b41,
  42, 0xe83b430b22c3b960b10039410e001a27d12f04b385c01060341e006ca136001, 42, 0xf8198206d0c1001c826410a6042f005c106522b0b00429c298294a07b043dc1,
  42, 0x2000f7005bc2a83e800a2004d000f5003a934c107a1f30736c1bca078241a81, 42, 0x1aa123003ec10fc482a8016a003002e000750580150590019c10841354694c0,
  42, 0x6617000d05e044ac01310641212449000fd044b000fe002c40134042c81130, 42, 0x172002f410a9083f82d03e400e8003ccba43a820b6042ed1a85d018c4ec012f,
  42, 0x19073067003ac00800e1053041d030a707307b0439c10a4045bc10ec004941, 42, 0x7105c041ec00a2181a410e50c3800170044c800b8041f96075003a41701162,
  42, 0x8c070e3816400673420048504c007b043b40172044c040fc4c3fc007a041a01, 42, 0x43d4013f3c4cc73c06812c1340385310060001e000750a2160042ac0066043,
  42, 0xb85063045a81064042e0107e055002a851350734c0171005bc10a2044d010e2, 42, 0x174343bd6064002e1c07e0428010a57c29000f51c1dc13c0078041d40072041,
  42, 0xea5c2b8112d045a01136045b821750c4b010f1043e400f3044a40177042ec1, 42, 0xa6043ac2902b810b906c0ed042fc00b4783c410a8042c41a43e41133002c89,
  42, 0xd40167044ec312e005d8a1272c39400e004b01b044d8d0717819810e9041e40, 42, 0x44cc00f8003d410ea042d9a0fb003b9807b66f13c083fc1162045b80131005,
  42, 0x44d81071001f800be0730e905901f043ac10e106306c703bc00bd043e410f3, 42, 0xad112b041ac03c11c2883001d40067042013004017001ecb0800ba001cc00b8,
  42, 0xf01901880128085b817c1166044e81175004880120044d0116c044cc10f5005, 42, 0x66041b40040079041c81181642a01a400703c19400a749c06416a670127004,
  42, 0x44cc10f6043e010fb045d190f107c06b06b0733c1d802c1f01bc36c2c81a88, 42, 0x19c10804c10bc001ec10e70640f70c3c59c45bc00a2043c00125043e400f3,
  42, 0x702dc00a80a60b1004cc00b2003e000ea5c2c010731c4c81136001d40706a59, 42, 0xb5045c001362c1c400be6c1b4a0e9003ac00bc003dc00b92300b4043b010a2,
  42, 0xbf043c400ec0a40f9043cc1133003e01903a810b6003ed50a50439410e006e, 42, 0xd83130404e420e0005c01981e01136041c400be043a400a6043ac00a7042b81,
  42, 0xf01173005b81d84c411780781350058c0167005c80134084cc01790c4b81b05, 42, 0x2c2901e016c007e341d41066001e41077001c000740029c00a9341a01170004,
  42, 0xa010f3043a810b62c3ec90ee0f50e60720b7004f8112004388013f103f41680, 42, 0xb810f7042fcba829000f2004802802d010f10c5bc00ec04288d0b7075134083,
  42, 0x4028c0643067002cc606e05f0824c4d400bc07507404280b06c04295d0e4042, 42, 0xcc1d01901dc1a0b0b5005c010c1ac1c4d0622c1f8107500581007c683a430e3,
  42, 0xf5043b920a1001a019018816004c02000f200480012a20a0a016a2c2bcdd01, 42, 0x900068043002e1c07e002f81067002381d010a004294d0a4042dc00bd003e00,
  42, 0x9819018806417c10e7044b010ef043c42983c00125043d400fb401c400732c1, 42, 0x840163042f400a9043a01133045e41177084e51131002bc1073004e01132044,
  42, 0x7906e0722300700029c80610449c112d085c010b8005cc10be043a4013d043, 42, 0x43f410b9004b010ec002b410a8003f81905d0016b381d816c1340071041b40,
  42, 0x60184960012f0a2131042b400a8044c000fc183d800e504380112f004ac00eb, 42, 0xb9004b00167044dc012913212e383b8174107f001d8306000188024306304a,
  42, 0x16e005d40163043b03133204fc0127005a0113c00580012b3c5e0013a045d41, 42, 0xa4174006b0b4064001d9f07e041f010610c1f41065241b40164672170005cc1,
  42, 0xd400740439c00e4003dc112c005bc00b7002f4a134003e0a0fb085d0116b542, 42, 0x16d043ec10bb673174085ac1bc494016a004e01132002e0007e002f810eb004,
  42, 0x12c003bc016f003b010b7004ec01720c3f890f9043882133005e401296c5845, 42, 0x88164d067002cc216e003ac00800e1045980135341d011750029c20e70c3900,
  42, 0xf410e50c5a800730049cb064083801138045c02132004d8013c341d4113d005, 42, 0x55d067002a800b3002053005c430bc041d01ec5bc00a20438810f52e80ea502,
  42, 0x5c00f7003c8016f003e8012a004d1718113e042e01071041f91981d410e9065, 42, 0xec607e001e9c16a04f007001a024805002400e908101c0ce05900c004d40101,
  42, 0x5b40165005dc10b60c4e48c85d0116b704bc10ba043816070002e410b4002, 42, 0x5d400a700488112c005bc00ec0449401720c3f80134003cc0179044a41176,
  42, 0xd45d400fe004b81130005dc11742c3d020e00c5c0013200588116e043ac0135, 42, 0xb706a0a2142a8901e0018c118107d50194d5410e0044d81173043fd1ac5e0d,
  42, 0x43cc0133003d810f5003a800fb005d0116b483ac1f1d001fd40760121a9060, 42, 0x640fb0c5d0016b644f40136001c41062003a417dd12c043bc00f1003c000f9,
  42, 0x163045bc10b70a2134005b000e8003cc0133005e40129005d810f8043a80165, 42, 0xc0106116007d4019420a75c1ac116a004c810be041d400eb0439010f7004b00,
  42, 0x41bc606a30188907e0c1982801b44c41f02042801c820630d9081dc03028c1, 42, 0xf0042dc10f3003d800ea045d0b0ee003d15121041ac3801cc0583d41fcb076,
  42, 0xe41138004c81062041f80075041d08bc39c10e4043dc10a4003c800f1045bc0, 42, 0xf810750419c00811350428011220429400e40780a4003d410ea043b810f44c2,
  42, 0x172004d010e80c4c071352e949650114044438016a001ccb064001a010cbac1, 42, 0xea1ac16b2c3e42c81d8148f06a041e400773c1946065045808b44c41e04d40,
  42, 0xa8004cc10b2303a9f0af004e0007e041d400eb001d000e7004b000a4044941, 42, 0x41079001c806410a6003adb069041c1406507c0b00429c10b916a0ed043b01,
  42, 0xe27039419c1cc10e0501d812c117001b0b706a004d8b07128198006d003a41, 42, 0xcc70830e7044b090f26740f1043c01d849410f9003cc10f6003a81174045ad7,
  42, 0xac043d420fc04398e1290c1cc1064041a0113204498107e001d40640067042, 42, 0xfc10f1003e0a07c06416a0640620058030ab05f044c40122004801134085a40,
  42, 0x64a069041c015cf065201ec10150410e5042e810b5002f9606e0038410ae042, 42, 0x6c007a07c06b06b073056501d802c806f201e036c2c81a88066041b40041181,
  42, 0xbd0058410f8003a8113f045d000ee5829cf07646406a045001dc00693c1946, 42, 0x44e010b804498106227e07e042f89f81d010e70c39000f1003c010b7004941,
  42, 0xf5003a810a1003d0f0e8001cc1601e590019c07c10804c00a0211041cc1068, 42, 0x2d82174444e0016a00188107e01f004d400a06048810a4003c81120004d1a,
  42, 0x136004f00173005980131145e0dd85d410a7045bc10ec044a4312e045943177, 42, 0x883075058103a415400aa053001d01f01b00120003e810f5043a90067044c80,
  42, 0xf41074045d410e7042900125044ec00ea045dc116b383f01064042e00071041, 42, 0xa9283e400e2043cc10f80650ea042d800bb0620b6004d8113c041f80075004,
  42, 0x8404c00bc081d01b028000a7041b01a01ec00f70029010f2043bc00fa042f40, 42, 0x7c03042400e5001e81073041a0007e042f800e906c55c067042a810b3042043,
  42, 0xcc17c20830740428010a50c29000f2043bc10b7003e48cc3b930a001600a0aa, 42, 0x125044a800f6004a40176005ad00e7002bd9d41cc2064081a010c0643067002,
  42, 0x172085a41903d0f5d016a001cc7b449c0132004a016400e7003c4a0f0042dc1, 42, 0x80112004284807301d001cc01c1078041d417010677020c48414c10b0041ec1,
  42, 0x7b042b8012c0a60f1045c800f9043cc00f8583b4007300188107505971f002, 42, 0xc500ad00f005c01078041d4116005c045880641067702004d40124053041841,
  42, 0x68e075002ac10660038c17100630193819c008e4ce07b003b5d0bf3770ad042, 42, 0x12c0059c113b0c4ccb124041cde068741c40075001d0106c003c8012a201b01,
  42, 0xa810a3002c000bf7c29020b1181e810e5005900170005a0113c005810f85b80, 42, 0xd400e97419c00800bc0a20a00429400f20c5bc10a2783a810a1043b930bc581,
  42, 0x750590019dd0812050f2044a800a1245001cc0064001a010c0071001f85e41, 42, 0x801125042f43134043a000f3045e40129005d81903d40139005d150e6041a00,
  42, 0xa83139005ac10f4604b8116a0c49c10b804188012805f044d47b048800a4004, 42, 0xf4013a2c1d000e42c29000b7004ec0134045b000e8005e41176043e0016d043,
  42, 0x8531140b4064041bc2a01a8124106515f005a82127004e0b07e042f81075004, 42, 0x12c043bc00f1003c000fe003e450f37c3d810f50448c00fb3c3a81500241402,
  42, 0xb1e044c40121042b410b1244d090ac004c000fc2c2ac1062042ac112b0647c1, 42, 0xa80170073136045b810eb005d4112c0058c7b44cc0177045aca13c04d582ac1,
  42, 0xadb120001ccbac190006804304188407e0150419c10aa002013341d000a0341, 42, 0x3420048404c3a03f4607b044b070ed002d000ec005c830fe0048c1dc5d02805,
  42, 0x9960b80a40e5083800060181e060751819810e301c04e0a61620591819c30eb, 42, 0x1352c1c1007d042f1c0e4005bc00a2042a01cc2c410e8042c80130003f01b83,
  42, 0xa8043b900a306540144000334b16a341c410ab2c1b580e90038c1131004840, 42, 0x7a065076041e000a3001c810a60c1c000bc0570429c107b003dc00bf042902,
  42, 0x62041d5d641135002f1c0f7043c91b05bc10a2044d010ea043b810f43c4d1f, 42, 0x6d66c1d9a078131079601c814400690fd0706d76c29da07b30190116a001cc0,
  42, 0x8404c00740029c1e01ec00a90a80f9043cc11330640ea042d800bb542a1607a, 42, 0xed46d0b10c2c8b0ee581e000e5044d8007e043a40701641e019c10eb042043,
  42, 0x819828c1b43049e828cb0720990429810bc0173819410b00429c007b043dc3, 42, 0xdc00b9043b5c0bf003b07c82a000b1044cc80ea4c2ccd07a1ad073001e0706a,
  42, 0x63041dc007d1c1b810e50038002c017005b044d81071203a40079043ac2881, 42, 0x484cc10f60c4a400f8003a80174043b8116b603d01ac384907f05b05e001e41,
  42, 0x88107b0439c00f70c4b010a4203c85a83c4216f0c59c10f00aa125003e400f3, 42, 0xa00136084f00062041f8316005c0190419c28c5b9c0801350c4e814c1074004,
  42, 0xa7041ec00ed0b216f505c8b9c5a400b2684a020e5045a831270c59031700c5, 42, 0x35407504198106d01e503a417003940721190419cf0a62c222c121053041f4f,
  42, 0xb518c100e041a4130007038429750194007b043c8112a6c33c1fc1060041e01, 42, 0x41e8006b0670733c1d80681068001bc148007801b501a80341500140066001,
  42, 0x75043a41b15042a804c10740b40a0003dc10f2085bc00f50660ea00285007d, 42, 0x49c0164005c01168044a00175743cc7b44a410b6243940064002e010711f2,
  42, 0xa007c00eb04488012c0058c11202c4d0016c004cc00f5005940139045d1012c, 42, 0xa80071741f8306d001c91b81b83070681d00065041b010a945d005a80062044,
  42, 0x134003e41133084b9a1760a40f8683c8106b041cc2a019011c1076001e01a41, 42, 0x75045801700641067002065131005e10135044e8e4c107b003c4016f0459c0,
  42, 0xd40109fd700280107b003dc016f003e80134592085c00132004d80173042f81, 42, 0x43d400fb4c3e0007a005a813c00730560db0cd014041d416000e905c01f004,
  42, 0x590113c06406200580116e05f004e80175044b01163043bc01677c3c000f6, 42, 0x590019c70800a5003dc3fc3c8016f044a800a12310f4403a410ba1049c112d,
  42, 0xf44cc1179084b81176085dd1bc5d0316b544e81064041a000c0062041f80075, 42, 0xe5085c001680c4d8313c4c5b830eb044c40178005d4112c003b0113b043a01,
  42, 0x750d90419c00b3182041d020f707a0f2085bc112a044fc30ee07a0f4443f81, 42, 0xa21323c01c36802433812814c15c120107b00284b2c2073044f80064081881,
  42, 0x3941136041c56075043a410eb043842a03e410f3044cc1903a810b6002ecd, 42, 0xec00f7043c8216f042a42d03e400f3004cc00f53780ea002d810bb00285e072,
  42, 0x3002e00136041f87c81d5054065606705f003ac00e1041d080a00429c1841, 42, 0x175004b0013b084cc0129005d81177004e42885d0016b384c810e5041e81073,
  42, 0x7e00198106d04e06e06e001dc1070741d010a92c1880136004f0216e003ac1, 42, 0x61159005a80071003a40135045bc290288112a004d000ea243dc0078001c5d,
  42, 0x1291849803c10780458001353818400bf043a010ac201d012c006005e0018dd, 42, 0xcc10ea002ec907f3792c06c0181f0a06b7c51c11271ee16e044e8113b044cc1,
  42, 0xc1c015c29028010a7201ec00a24018000e5042e81136073071043a410eb044, 42, 0xf8003a82139003ec1883d4007a041ac10760cb041bc807809b0c1e4007204a,
  42, 0xa0001b00163003bc016f0640fa042881134043e410e8043881179470176234, 42, 0x5c010b804498013c041f800be0c3a415400aa005b8e135044e81cd3041d01,
  42, 0x2e820e0002d401706c1c800a60029c00ec003ec10bb282c8107a0c49c1064, 42, 0x165002d9012201d0d208180006a054168062001f8124107c04c0018400a2316,
  42, 0x16a0049c1164005a00062045b9f7c01660448800e70448001340b4129003d41, 42, 0x141a00136701c400e90019c10b3003ac10800740029010f2004cc00ea401e40,
  42, 0x1240c3f400a70640e70c2d000ec0c5a410b60c48c00e6302e810af041cc1064, 42, 0xf5042d8d0fb045d15136041ac05832c26c040299504a0028883c00b5005880,
  42, 0x42e00062042f8e0e901f0438400a7004b0b0ef005bc10f0042f400a9043d80, 42, 0x581e01d80078054081e41072081c005c10650029c007b3019800ba044e00132,
  42, 0x2c880ea402d00127045c0113c045b8013a0458c1945d81139203e81901e80, 42, 0xe51038041700636c1136041c450e90690793029810eb002e440ec002a01133,
  42, 0x458007c00e1004b000ef0459c10f0043d81129045d9f0f5044e410fb483c01, 42, 0xc82063081dc20700418405c00a7001ec10a2401bc0127004b41168001881128,
  42, 0xd01137044b801300448cc0e306407a0e107f06c076001e00062041f8007c041, 23, 0x1164005cc10ab003fcf178044b00163042
]


def piccirilloTL5FullObjs_p3 : List ℕ :=
[
  42, 0x8298c0a65029940a634298d0a63429560a63429970a70c29d60a65c295617a, 42, 0x4829800a76429980a73829920a70429980a71029980a56429850a728298d0a6,
  42, 0x2029df0a70429880a64429d50a62429cb0a770298d0a71c29930a63429da0a6, 42, 0x2429db0a70429d50a73c29c60a77c29c60a62029d50a64429db0a62029d50a6,
  42, 0x2029d50a64429da0a65029c10a76c29d50a64429910a70429db0a64829c10a6, 42, 0x20294f0a64429880a64429880a62429930a64c29890a62429890a64829920a6,
  42, 0xa64829890a62429890a64829819429910a64029890a64429920a64429910a6, 42, 0xa73c29880a648299d0a70429db0a62429cf0a64429880a64429550a6242989,
  42, 0xa63429db0a71029c10a71029d90a71c29dc0a75829c70a75829d60a72c29db, 42, 0xa67829c70a64c29cb0a63429d60a630298c0a770298c0a64c29970a6482988,
  42, 0x44298d0a76829c40a76c29da0a76429c40a66029850a72829819829c1842994, 42, 0xa648298c0a66029880a640298d0a63429940a60670a70c29880a63429890a6,
  42, 0xa66029850a60029d90a76429d60a64029910a77c29cb0a63029940a6342982, 19, 0x29890a73829818029c40a73829c1
]


def piccirilloTL5FullDiff_p3_seg1 : List ℕ :=
[
  42, 0xdc1ab828ec5a1300ed068e04a9ce40064e4fcc5a0194f0171ec24106010017a, 42, 0x8f90ad06be19ddbe41a1fe4b5fa041879676069e013710740fa593c1b062e41,
  42, 0x63a4006ba006e9010fc37e9071067a002e2057ac5841a6804d841065a59e01, 42, 0x861001a6004fec3064a407290d8a85ac18a907106aa01066a07d0a8814fd471,
  42, 0x816622392fc06a21c3fc1d49e834f81f506b8003b90db84843b00ae875e31c1, 42, 0xc402ea397cc1061c411b2041a7005dc4057400192101c84106084116d074068,
  42, 0xc417316c18310818b107106ac013a921ac81066c13063c481f947206bc01a9f, 42, 0x53d003b561af4143941ef41d04cc2066f02d0ad83060f41b8193d014d43064,
  42, 0x473069b0d36548196d014a8422223506bf06b9ff43b8187d2d0a4677d28197d, 42, 0x69b94d43d09f9410619480699083fd05d950065940128081aec1af7ed0019ec,
  42, 0x679065d4026e0c1925058982b418a506f06a901b9a98742d3018e5007c803bd, 42, 0xd43bc19b4067063d411fd06f06bd166f50019f40cbb804b62ec061d41a81a74,
  42, 0xa7a08197b04ecc3066e982b4056f804a404183b0c1a3a0418350b6068d01c9e, 42, 0x17b48363610807d0196b014a40221041afa011a83e1fed9ec19fa046e99e81,
  42, 0xaf01c01a620019630ae62c05ab027ab216b81063ac13e0011819f1fac113d, 42, 0x11c500608c0068881bc18a306a06a8816a40c18e3007c04cc1ae214eec1137,
  42, 0x1f6063cc01fb0519012ec16c4b41be061cc11b4041a72019d19f41973241923, 42, 0x183f041a3e043b81064fc1563101a320418b3081ab239ad027b378ab01523,
  42, 0x87f086f03e41a7e67e6a0290a818d3d8006af806bf050e85e9efc1d4ae014a7, 42, 0x67f066b80063bd66ef55fbd2065bcb52b0018ff00fa897ff00be01d18803f41,
  42, 0x3be210f81ad7a4066801cbc1060bc14e80018af07d06ab813a716c6b0066129, 42, 0x5f8401a760cdbcde81977289c018d8a01bc18a7041aa628dfc6c018e7207cc1,
  42, 0x1cdda841a3604ebc04360bc7b76a02b02a0063dc2807f826f701fdc1067d98, 42, 0x18ba00ec8185ee81a4acc05bd1f4060e83068e41333058ec6fc193a0c1937,
  42, 0xa413620ae6fa051a537fa075067e415fb012e4a84187a473069e40065e9a273, 42, 0x7aa162066a4a8818ea06f06ba407ea044f01067a485ec112bc1f4186a6a2069,
  42, 0x41ae104ee816e200699906984176200196208192a211d91d18ad84e5042e01, 42, 0x65c8206489a8c18221610688400628801be041aa11819a10544744f90c18e2,
  42, 0x30193205cc9847b071068c406b3002f012ab047e82f01872006cc1a81a7116d, 42, 0xf5a91ff88069f4167f04197e0a33b601ef862b701298bb4183e0ed068f43337,
  42, 0xb81aed05bb817ee134067b5b061b9a941a6d20d9848c196e009a4122337b06b, 42, 0xf0196606d064b8184182e0b6068b4b4e72018ae04e981066b45b818ee007dc2,
  42, 0x9a5189fc3063981dc1ae561f9812bf16c5e8086a83e41a6500cf806670dd98d, 42, 0x41fd821660019f5017dc1901b814b76a6069d417760ad06498006298e6a70c1,
  42, 0x1321e0060f04fc1a3b00193c4418360744ee04eb817b61f712e0018f6081af5, 42, 0xe2065b08d41afb01bf019dff00061f0067d01df014f3007ac23b41ad7bc0a8,
  42, 0xa2b0139823a407d7ac053fc1a818ec087d43bdbb017ec1c19eb071061b00364, 42, 0xc18a4001aa3042d410668c2b93e803bc01f9011380019e300af480698c3b41,
  42, 0xcc16f4001b41ad2d46f81874475069cc4d419744c19240418242a00688c1625, 42, 0x15902064d017340018340418b4081ab304eb027b40672ad4818f40c7f0006b,
  42, 0x801c8197f093dc31ee001abf2db801135117881a81860476068fc1661541960, 42, 0xc05ec18700b6069bc03681b1064801224067060811dc19ff1be069fc16a139e,
  42, 0x61a003602d9a41d419305818b005ac447b006b12a3419af616cca8018f005f, 42, 0x5f9212e02061e1a9c1a77081928098a404e40018a804e80e06b9c16e8017a80,
  42, 0xe0184ac84e02ac16392cec018c4bc82b1016ec1d018f80c1af74dbe01067dc0, 42, 0xe406e1050ec2dc18610613fb236060a43a0a88043f478067a003b1050dd5066,
  42, 0xf419bc236060c5aa018b10616b20682aa047e403e30614b3041a2006842b40e, 42, 0x66e8f060d55066d01067d01a09b800679018579c1a04a0f067b14571610a4d,
  42, 0x41180113d0b2067a81a17b54061ac1363049981a1bec11ba050a0184197b479, 42, 0x390e8f066f813fa23673f6a9060ccf062cd4066c812ec1f84b417c060ac0126,
  42, 0xfcf0669811f304ef8143e0b20679940619ce3a70616b03c19ae06842a06877f, 42, 0x67e41a12e4f065e94066e42dc183a06163b04ebd043668ac0046604182700d,
  42, 0x6684150006388113600aecf7620018aa5019a90615ec30186a38d8810f20b2, 42, 0x99476e50197e0b26be00183e236060c8f062c81a1acc184aac04700b77a216e,
  42, 0xeb1b3060d9812e00abc184df910679412bf0615e840cf81a11e06c819ed04d, 42, 0xb018449c2dc19ab0614ff2ee1f55019eb0650691b3061b001eb25af14066ec0,
  42, 0x63811e019bf5018340613ac044b41a01b4026d6aa0668c2c819e30684e601e, 42, 0x9e737d061a004e90b7062c02ddac412a9052c903680b2067fc8d8197f0136ab,
  42, 0x68e0163a1019393201230612b10019f70614b8051d413a02360669d44fc3c1, 42, 0x67a054ae3c1a685018f9001879006e51e81ab8004c02c819b878ac845bc1f9,
  42, 0x8192934fbdac018296af062a5ab81aa83d3f4f063a403bf2a36e96ad7e96ac, 42, 0x6484146f041821101a200018a106642b13406b8016e11a806184f0698083fb,
  42, 0x47a001831278062c5ac41ab021ac94063c413e30726f10672ea043d80065c41, 42, 0x4f4041abc05af4013347b066f044a504688f068f010ec00193d4819310dcc40,
  42, 0xb54069b01990841065b4f57116b06bf013e9017f82852f11061f404292ddf41, 42, 0x9849018e5001ae4010f410679013fd055a54068b1ac9fb54067b02897bd4061,
  42, 0x3c18f5041af40019f4012d8bbc18750ee065d4a26e05898306294006a902f1a, 42, 0x241aba050e1acc19ba04ad00068e82891f86d018351f9068d0df9ed42c819b4,
  42, 0x390800065ac026650884106be806fb1637fb0c187b010a03065ec02741794f2, 42, 0x9e205794023e04192b6b4060ad4068a8462c056b84d1fad4067a8a5ed3c186b,
  42, 0xd0f061ccb424060065cc784192350bf010628c106a89ad41ae23d0f007e3001, 42, 0x6b7060cc2c81a321b4062cdad81ab23c19b20a15b62a4063cc4b1bcdb464052,
  42, 0xa8077f1795a2201abe05efd4066f812b8157846a01a3e1f23fa1a873f041933, 42, 0xaae16f066b805b23c18ef001aee1337ef04fa847ff01881ae4187f6b86a0290,
  42, 0x50fb9a0609c10629c042e1b406699ae818e70b70679815e93c186704192f081, 42, 0x937003a0006ad91e5edc12b00418f7051981067d815f80bd777062065dc0270,
  42, 0xee061e86d0197a409cc13b205ee8f066e4f060e8f068e4163b6bb064e81f81, 42, 0x4fe1b2063a817ea2819e9217b05061a86cc1a697c3c8d6fa01fe94067e4a4b9,
  42, 0x8e21be06b84f3ba1b3069846d1d881476053958062a807aa2a4066a42996b41, 42, 0x6b30a25b5007e856f23c18720c1922051c11f018223c1a213de884cc19a1041,
  42, 0x62f9506af4a8daf98060f86cc1a3d641932051ec6a018326bc068c54062c8a, 42, 0xf8186e501a6d3ddb85c0196e0018fe6bd06bf42f4187e219fcf065f82889dc0,
  42, 0xc0192e05cb810e606647837f068b403273c18ee05fb8bbc19ed0a15f0052c5a, 42, 0x12e04abc006bd4106e01dd8f17104df9b8018e66bf06b9406e601f99506794b,
  42, 0x1ef0f066ed1068ec10eb3019360a147f6e1060d87e41a3500cbc04ee51ed80, 42, 0xac00696e2061b00065b0026747c06bec2892ec1061f0167d293cc106aecb6bc,
  42, 0x99798166547d068ac19939817ac1a8066ac14ff0018ec007d406ec15fb0f067, 42, 0x15dc0472041a237589416a51250668cd4fa35b9017e43c4e0b9819e350af42,
  42, 0xab304eb0f7b4004b402ad3c18f405bd0006d052d4136c0a10f800197406426d, 42, 0x9bf6e3068fc006580053847e064d0a901834045ed4068cc04ec2a3062d0bc41,
  42, 0x63c1106bbdf4b21018700b7067fd4069fc6a0197f05312606380106afdb901, 42, 0x9c05ea47b061a01263134064c00730041a2f053a40062c0f6b1044a815b31b3,
  42, 0x119c1067dc84b80fa061e1b9419287d1d40062a06a019a73d3f0f6e81b5067, 42, 0x42f010a8042c01cc7cc01600058d207b501a373d8e482b10549c0063e006f8,
  42, 0xa383210e2001bc10af0029c107b002d40065002e410ae041d800a6782e800b2, 42, 0x6c22047f3e700bc801b90e0069e012720be062e401e91643b1004c0017f681,
  42, 0x4fbc27294a0060a403a106542f0ca882d418e9010fc12e2069069a01a418f9, 42, 0x19c81b1dc4e52c043fd206680a3b90be43b05f8412ba6e606184806980133a,
  42, 0xf9ba0183108ea416b26e7066c01f818f11201f90a746304ba81b018710651b2, 42, 0x7f2e6063069b019cd94e66e20888116a00bd82429237065f4e81ef402b6018,
  42, 0xa6448cf4a94ff4053306c3f144182d0418ad04e94143148a9801f629184a13e, 42, 0x94026e04fb40725085c01b0bf81122009f831f20653bd61b943850f412be341,
  42, 0x17c601a3404eb524354a17b5016e09063d433e50919405f61fa069d0236d290, 42, 0x80122100fa1ba41a7a00dcc66bb410e012b4281a3a04cd0363c40fe02060d41,
  42, 0x301a6209d8c056700fc09060ac85ae0018eb38f80213d017b42f8d8ce66c0d0, 42, 0x4b4063061cc1b01a7206536b09c8c1941a2208bf0194deca3bb6ea0618c01a7,
  42, 0x73f043b9bac1833072068c8132c00794e2ac0148c2a418f300f9021630cbb13, 42, 0xdbfc046d045ad24be1fb1bc136069f81fcedc1e90e8bc9efd31a406533807e,
  42, 0x7af404a5b066b80063bc01f80d188216038ba015f14c6c01941a6e00d9c552b, 42, 0xb418e70bb1f30cef92890f8013a04b8015e90cff803280418af6ec3a74dac02,
  42, 0x5f8086dc2e01a761f136f0fe270394b823ee0138d637f0757a70448c106699b, 42, 0x73a0818370f1068d9bb8cc003af0dadc8e10d83c1edc12b02f2063dc7f07f81,
  42, 0x8fa0cbcc04b96ef069e4067b009cc29c18ba04ec836ba281a3900ccc5858ed2, 42, 0xb84c49528c19a96f0063a8013c20b8c15ec006b45f41a6907a362602a07f41,
  42, 0x9a1007bc03ba1fe0618811a60f9069842762014c4072a211d81945cc14e506c, 42, 0xa806b32dec82066c40522007e901626f2061c8336a0690688432fb002d1bc41,
  42, 0xf4d069f5bcc2c86d8ed8195ef812b71711a3681a3d094d8147b07e060c82bce, 42, 0xe418ae3a10ba01eb835200fd063b8113f069069b4a98d9810f4009a406fe052,
  42, 0x9fc3c93ec1f818e6004e535e8136069948e0cf800a604623a060b98068b48, 42, 0x2f0060d8307e01ed8012e065063d8006e6f4069d407260c5c434e21cdf867a6,
  42, 0x147d429d9b48c42a51fcbd40065f029c18bc04ed011322f3068ec8c4284073c, 42, 0xa6300182c681a2b0f262d341e433a407e0b96f6066ac6dca945853fdbd418ec,
  42, 0x901a7304db029d4b4bc81a2300bf411e004df010b50600668c00639131f1341, 42, 0xa3f0198410ef0018b41613ac07b2ad2018f4007f035f5052d418c1874046d52,
  42, 0xf506c224063069fc1378043f8e88197f087b8194ee187e0004d52941860601, 42, 0x8c18b048ea01b5ec01f44a929819af056cd1063c102e9497c8bc81a6f019c40,
  42, 0x6f7069dc0271481828045c81f819a72c18e806c1ab06c360159a420a70c1ece, 42, 0x4a106d060e12331001fce907a103b02dee012b105f6f81ff041bc14b806c1b8,
  42, 0x5c1ab801ee40130071066e05f96f00060e40068e0063a01ce40064e4ea44b40, 42, 0x17ac2065a42063e4106be006f9011a037f90419f8397e80069e010fa0018b9,
  42, 0x3fb041929081829098a81062a5be81aa80818e9041ae805ba43c1fa5be419e8, 42, 0x9c192107d0688004bf0418a1009e824f8001ae009b8405e32a7061841069805,
  42, 0x5b40c18f10796f1017cc0061c40069c0167201dc410f61e0065c41574014b04, 42, 0x4a500cd929c193d04193101cc4047a001831681ab005ac817b10419b004aa80,
  42, 0xf027fd497f804bc30187d010a40065f402760418bd04ed42edaf45c019bc17e, 42, 0xb411280665b005bb577ed0819ec057bc1069b0b66e06942104196d054a8206b,
  42, 0x819e4012ac3981865046a4166620ff43065955064b403f105cb55060b40062, 42, 0x9f400bb95061d59069d12a01975109b802fe0e406a9006a6010b4106b9026e5,
  42, 0xd12900068e8173b00193b014fc1064d4147e3a5066d02063d401fd441af44c1, 42, 0xec146a31fec0067e80061ed7069e83065ec0274053c8006ae8aa019ba04ad0b,
  42, 0x60ac062c01ab137ab216b81edfac2067a845ed04186b019b014200418fb01b, 42, 0x6a8926a4310b010668920638c3b81ae20bb7e30999010658c053200192b170,
  42, 0x873001a72059d010f707b065cc126c6fb0648c14710c1823041a225c18a30ab, 42, 0x41a320018b3601ab201ad007b31e2066c81a0ab005b64818f305bcc17f3041,
  42, 0x10a8077f05688106af85fdafc11340019be05cfc1064fc056300fd0e981833, 42, 0x9ae016c8006bb9bf1fbc14220c196f054ac0063fc1067f99061fc11bc2f56a0,
  42, 0x6699bf418e70819e6057a410619c366804fc80060bc04e8041aae061129481, 42, 0x7f7157e01069d8036f01ddc10f91ff065dca27001c9c30609d10629cc06a980,
  42, 0x60e80068e4363b64193a481937053bc106ad807b704ac06063dc01fe0dbdc3, 42, 0x7fa6fe067e405fb112e41061e81069e40065e802730018ba4a97ba0419b90bc,
  42, 0xd5ea80066a404fe220063a9706ba40067a415ec012bc8ec186a2418fa011a42, 42, 0xae101b8875e4112a57069840663054c4847604182a045cc062b153942062a83,
  42, 0x1fc97061c99069c40065c81fc19221ff06088006288106a8404f90818e2001, 42, 0x8be04ed805e007b060f9bfc1932051ec1060c99068c446b300aac15b517f6f2,
  42, 0xa6d019bc176e123065b82ec18fe541afd1347fe00187e4c197e049dc05a1381, 42, 0xb4e4e70018ae05eb865b14c18ee047dc006bb43d5bb807ee0a9067b405f0001,
  42, 0xf826a70418e65c1ae52a706794166708196604192e01cb81991e00060b81068, 42, 0xeb8012e01498006bd411660019f52f45f7012dc4a01a750419260418a604d,
  42, 0x97c093cc681af01066ec45bf00183c5c1a3b018f4173c00193c0ee064d8047f, 42, 0xc18ec007d417ec1ae067ad1061b0006bed27fc052ec0061f03d19f4177c041,
  42, 0x76400196404192c01cb01060b02068ac5fd39806ad07b7ac0049c5066ac14ff, 42, 0x69cc00f8081924081824441a2301894006a8d50668c36e41277e416d0678c0,
  42, 0x47d041834493b1806acc13ac01ed00066cc02ad0818f4041af3001b414b506f, 42, 0x4f706d06380e6e001f81c8419bf00ae405e20c1a3f170065801564720064d00,
  42, 0xbc16f0059c41065c01a819204818202a9067fc162101a8427a004197f009e43, 42, 0xa01669003c40064c00068bc3062c006b105ec0112a0419af056cc1063c1706b,
  42, 0xa77019e400af2aa064a036292f44e407906a9c006b9d26e805fa000679d7061, 42, 0x1a1064e4db45cc073804ec012b12f45bb01be12067dc5fd7e414b81418785c1,
  42, 0x419f8081a781018b972406ae007b9723066e018d6f00060e4aac1a3872263a, 42, 0x8e905ba5c99fa5c9419e8001a680019691f15280818f912106be004681ae7f9,
  42, 0xa36e105f858061841981a60055948841929098a9ca018a972706aa012a2081, 42, 0x1871399c80771043d97065c4a52c4aa064843060841d41a20093e03d41ae0,
  42, 0x731011e9ca818313018b172906ac08066c012aa069063c4bd9bc41c1fc404b3, 42, 0xcc18bd341abc05af407bd72d066f018d2940068f0a63e72c064f5cac19314ab,
  42, 0x66e06942172f065b4c06bf0146c01ff405fe012f1cb8187d0d9f8277d013d0d, 42, 0xb41068b00062b411280695b00c1aec7307ed3a7067b015ef04186d041a6c0ae,
  42, 0x947cc1ae401b946b419e40179c7dc1865001a642f76660419654ac064b55060, 42, 0x4b65c187506f069d0036d125065d420649406263a806295606a9046a6061063,
  42, 0x73b014fcbdc1935051f97068d08f1ed52b419b47d4940063d404650a0067d01, 42, 0xe9cc9fec78c187b5c1a7a0ad065ec0274053c9cc419ba096f834a4101a3a073,
  42, 0x35eac2063ace4600777eb004f438419ea1e2061aca66c137065ac3063ec306b, 42, 0xb9f8cb067885069890fd99050658c1e14c8e064ac172b733060ac1068a8062c,
  42, 0x9737340648c10608c1068881c818a36c1aa22da901cc19a22c18e34af06b892, 42, 0xab200eacc7b323d066c805b6060063cc16f37357f3052d01061cc0069c83d81,
  42, 0x63066f824a7001a3e1e373f0c193f738064cdcdc1833061068c8b062cdcd81, 42, 0x34196f0818ff4b07ff0419fe739061fd9069f956a005689b06af81a5afd57bf,
  42, 0x82f013a02d418af22106ab903a705ac02e419ae016c81801aee73a7ef041a6e, 42, 0x65dc07270a00609d006699cf018e71819e60690619c866808192f09cbdcec1,
  42, 0xedcf4193a1e4064dc03af390d99063dc36f735fdcab019f6041a760b0777071, 42, 0x67e405fb6c187a041a792c197a2818ba12d7ba069066e51060e9e068e43958,
  42, 0xd5ea84066a5cfd3f81c018ea047d16067a5cf8186a641a691418fa3a97fa0ab, 42, 0x9a10a3063882c01ae11d790be01a612346630c1962054c41cc182a0a3062a83,
  42, 0x5b5294881a5bc81a8187200197276106489d801822001a210818a20c1aa16c1, 42, 0xabd01ef81d0183e641a3d014d9d8c193209cc878c1832762068c403aa00aac1,
  42, 0xf9d901afd0707fe0b0061f80069f4067f3ab065f812770785a13aa062f85f41, 42, 0x6d6ee4ab7ee766067b405f006f061b80069b41e19bc789db9d94196e4ae063,
  42, 0x5340fd064b88f9cb81a51e01060b97068b42062b817ae196c56063b85c81aed, 42, 0x9c04fb76906399da01ae51377e67670679415e8641a6538cf8e667001966064,
  42, 0x64f12b01936011fd7068d5c5260018f61f306bd435f7128069d4484192601a, 42, 0x2ad061f03d19f41065f004f3341abb0e06bc069066edda81a3b298f4173c07f,
  42, 0x2419ab393fc1a018ec1f87ec1ae067addac186c137065b12c41afb01ff014bb, 42, 0x1d91db019642f7064b0072c04182c2ab068ac062d0694e601ab428deb00127,
  42, 0x8245c1a230818a4081aa376e0668c00639036e44aa7e476d0678c00698ca665, 42, 0x13b1dbc1ab338eb167b42819b33018f401bd19069cc00f80419742c1924001,
  42, 0xd3dddc818e001f81dc419bf0e4068fc1841960770064d02734341834041a33, 42, 0xa6f38da016710419700ad064800060804cc19ff041a7f1e46a101e805b8197f,
  42, 0xd41868774064c017304b2062c057b00419af1f6063c1dcc1aef39bc027f05c1, 42, 0xa77776064a036290d3902062a029c1aa71270669cc6e82f77e86019e7057a9d,
  42, 0x89406c06453c041a370d6ec206bdcbe5be037f80a3067dc1a57e5ddc18785c1, 42, 0x73043bc106d042941e02e4d1f5042a410a1002e806800aa05c042a01123044,
  42, 0x6019bc4b35f30a1721581a206819e8009901d03f017c00af0429c00bb002ac0, 42, 0x7ab004996061adde19b1b067e91bd7f1a066e8f6365819f406b5b03d7bd4571,
  42, 0xec2d119811676c19f6515ac2893a1b066b81adafc8b14dde6b46c18e3057956, 42, 0x6c19f500bbd45e86019ed052c5676e160060f8f633011c005ad0fd061a82897,
  42, 0x43a5b067dc1ad7e58061a0eb13a412a9051b9a066fc581eb1de4186c6c183c, 42, 0xe81ab807a3b141ee41c819b8101839060068e00332018e80739041939377139,
  42, 0x65a48fc18f906206be004681ae7f91419f8006e44069e00427043e84062e5d, 42, 0x77b06aa01066a012a217e063a4506ba0eb5fa4013b070067a002e20643610e9,
  42, 0xfc027a06206b80a98ee417e100ae805e33ae061845069803064a403ef1018a9, 42, 0x69c019cda4167211dc400f677c065c4452c0eb064840721141a201418a1043,
  42, 0x62c49801ab01dec439419b0016d019818f107e1f905bc597f104ba84061c44, 42, 0xd83062f4006af0dd8ed416bd150e4a7bd0a9064f43064c40731051e84060c44,
  42, 0x1737ed06b13e0019ec141a6c299b84065b4e52a0e97fd072061f419c197d009, 42, 0x6b91f3bd11b94606194133d0599839419655c192d54182d0018ad007d85461,
  42, 0xd4dd47f44a01af40a22ee139061d44e01a744b5065d52d01aa40606a6010b41, 42, 0xa3a05cec1a0193b014fc1064d4132e04eb4143577d7b50f3066d0052517e063,
  42, 0xf9fec2061ec3cc1a7a14197b049d0406ae803b3150e0b7bb062066e814a4101, 42, 0x18eb40f80446019fac4067a84061ac466c050801529233063ec122105bedd,
  42, 0xae20ed7e30419e2019902941963014c82064ac172b54182b00e8c1bdab0e7ab, 42, 0xfc19230e50608c50688970628c01bf2ae06a88985a9010668900638c01f05c1,
  42, 0x7b33819b228ab015233af063cc11fb05fcc5061cc4069c85674043dc4065cdd, 42, 0xabe7a07bf00183f15cfc1064fc0064cc17333b0060cc5068c811e50b606ac9a,
  42, 0xa001b000d9ce065bce52b0018ff0727ff1419fe5c187f0a11bc1ddfc11ed001, 42, 0x92f01cbc0060bc306ab8a3a7204a44066b815b2047e0406bb804627a17ef10b,
  42, 0xdcbe819774b67271280629c1c01aa620dfc206699e8818e71019e60e5668001, 42, 0x64e80064dc506ad803af00ac1e8c18f739fdc5067d811b7141a760a236f05d,
  42, 0x61e85069e413720e9062e813b27a47ba23c060e84068e40333158ec00a0262, 42, 0xa404fe7a5063a83cc1ae9044f01067a419cb8c04af174063e907fa138067e44,
  42, 0xee815e4046983cc1a610998c106588153104182a05aac1902e018dea99066, 42, 0xc9f1b3138069c4036a0fe065c9e9c19227a606088006288106a8400b4041ae1,
  42, 0xf9906af5f7be0a9064c807321418327a8068c410bc007e81a1fc851620f3061, 42, 0x66f11db92dc196e0ed063f819088d2dc1afd7a97fe04187e4c197e01684e062,
  42, 0x98a0ba05eb805b13b1063b851f706006bb418dbb807ee004fd7067b44069b40, 42, 0x8e63b206b9418019e508afc36670ae06598180192e05cb85068b43a418ae04e,
  42, 0xa1166057dc1ac6d9ea81a75042b818819261418a606137e0e96a7009fc3f81, 42, 0x852e01a3b0e963d05cf00064f09881936001f843ae044b9f063d8406bd4b7f6,
  42, 0xe4186c7c2a4506bec06fc2fb7fc08187c06967d15df01065f011eb001abb006, 42, 0x92c01cb01060b02d81a2b04e9006ad7ac066adeac18ec107d407ec061067ac4,
  42, 0x904a01a23001aa35c19a30018e47cef03adf901a019e3019944764001964041, 42, 0x6acc97b41019b31018f4141af3046d52e41a7304db03ac19744019240e9060,
  42, 0x1ee11f8011350b6066fc05e206f0618011a505984bf019603b3064d0047d060, 42, 0x1e006480190890bec1820138067fc11bd00de006a10e97a014197f061063800,
  42, 0xc418b0042ec3ddec039419af4148418818f04b806bbc16f001fc01671381970, 42, 0xa014e40a506a9c03a005aa4406b9c17e804b846061a0e6691b1064c04068bce,
  42, 0xc803b10b420073807a3b0056ec07c052715be04061e03cc1a7700dc0667901c, 42, 0x1227ad3fd04a98142904183101ac8012b047e4a3fb0418290733ff04f9c1e09,
  42, 0x60cc04b41c186330182b0e25ae217b50420006e8d6bb0735f6261425209b80, 42, 0xc002b041099eb89c01cd38c07a70048d03fe01ac01e17c406ff052f8142a06d,
  42, 0x784bd0c68c86b30418620e24760049405ec041a012084b9389cc063b70000c, 42, 0x4538a9404ff04bd410a1044b8178037e1de984a96017a1c1816900f40736fe,
  42, 0xc407c11ff012e0e271042dc1e019c11c012a057c81cc3d402c00ef00eb012ad, 42, 0xa7874dc420fa013c04d418b9707a4a3b1071068e017393290b0007a003b000a,
  42, 0x2dba4143f2d2b84b01a6812c063e402201ad3e719fe44885a005fa046e52e81, 42, 0x3578c1d018610a03ef7af729123060a4b3a1010bc1066a012a2053f47f018e9,
  42, 0x463006c81369019c8152c005b40622050ac30ff4819a00c9e803b9410ec17e1, 42, 0x13304ad83060f421a220fe4c064f5ec0183104ca82062c52066c081f90cf8c1,
  42, 0x7d8013e08b983981a6c58d94166e709a1b222010a5ec4197d01af4ed1ef42, 42, 0xf412be052ac4b01a6408cf433fd05d94053344182d0643260418ad04e9422a6,
  42, 0xa03e519bd4b4657b2061d4b36d1e5065d4017006e6a6350b4027e15b941b50, 42, 0x97b0d0e01b9eec1060ec363c001835077068d013ad090d557b5016e04b018f5,
  42, 0x9cd62c0518077eb484f50363059b0d420085a5d2f40a31ba7b3069e9c373081, 42, 0xd09090648c272304dedc1f058eec143c044dc02bc0818632a70698827632d5,
  42, 0x3f4125060cdf17a0418b30079427b304ab01c418f30119021630d2d01d81873, 42, 0xec1a7e19a8004f607f3b761efc32b82d7840060fc488690033801cfc4883b8b,
  42, 0xbc34620ef7ef0858012e80c6c01367614ac13ea05bfcb46d04be02620092f92, 42, 0x57a4280ff81060bc1ece9c36b009ebc0129235066b80063bd21f812e3e201b,
  42, 0x74f984b8bc021b7054b8062858dfc242e1de9c1066981b418e74b01f316d43e, 42, 0xe833f6081837005f4bf41a3608cc0281adc14360f87b704ac04e818f71a21fe,
  42, 0xe8280bcc3981a79719ec0065e8d2730418ba0a06ba1dee812b370680163b49c, 42, 0x1d88053171ca833230c494eb419a97b4063a812e33b5069a410a83018fa35b,
  42, 0x66c401626c18720cda83bc182212c0688412fb706f9ed419a1007bc1d01862, 42, 0x1881b4183e071068f5d0ed2d4d8c064c80060c8017974cac1c0ea81b5ec82,
  42, 0x8ee007dd6061b84b01a6d60d984b89a52f1ff84b01a7d082c81486e0ed815e0, 42, 0x7667b8060b9d176077068b404e77b7062b9d3a67b60ba01eb81066b43520181,
  42, 0xd83a81a7501c98281388037e0c19a5089fc5c93ec01390d7a12ec1a6504cf83, 42, 0x44183c0ef068ec133501cf1ee418360ccbc24ee04eb807b6004b807877f6006,
  42, 0x53fc6063b031f50746ec0d9b410a91dff06b4bd40065f03062f0581ef00132, 42, 0xe002bd006a04b01a6300182c071068ac132517262d04e9000b9070066ac22a5,
  42, 0xd001b512f069cc036c0d4b44e81a2374781d37c0819a3353e800639131f1044, 42, 0x7428cc065800060d1d32d0018b404eb007b448ab40063d02817d414b50e6061,
  42, 0x1c18200e6069fc1378043f85b4197f007b813b801b8187e04bd061801dc1a3f, 42, 0x4c4a9ee819af2a9063c002e9097c8580187013a069bc1368019c400ab301920,
  42, 0x6d063a016e8046ac1360619a420a7085dc4881ec68818b048ea000bb06d7b0, 42, 0xe411e87bc3b02dee0012f087fc32f17bb069ddd72848182870c8560770019a7,
  42, 0xe910a0004fc01f8005800163004f4112b1828804a106d060e1c17e12e331058, 42, 0xa70c2d41079047d45e42e811a300288006c0611f3007e001600058c013d006,
  42, 0x9c1a018b91643b11240ea041c40040689e81c8dc81e05065001fc01e8047fc0, 42, 0x60c42066c04807e41463054b000668003b906843b40186144182900e8418cf,
  42, 0xf00060d4043504f94046500db412be00cf413fd00a9802e6010a41a0197d0fb, 42, 0x4690073f06a060cc016304bb014b400186301d8c013d068363059b01420058,
  42, 0x7a704ef81a10f813fe00e9c16b0007e014620058011b005bfc04be40edc143a, 42, 0x2f3009cc1062e816ba058ec073a00183700cc016b704ac001b7009c0184dfc7,
  42, 0x18320613aa0019b104da898c19a118186201d88112507a066a41362042a01, 42, 0x4e415e8002981a0182e061062b85e42e81520068366043d000b20468c0536,
  42, 0xfc166d042a418cbd41062f001eb042847801836041f8012e001b814e20614fb, 42, 0xec186004eb002ad057d4152d002d400668c11f106162d041e4a066ac02a5053,
  42, 0x8000b70019a70029c107b1a1062c003a8044a8bb819af00ba405f21f8065fc4, 42, 0x67a01067e08066e00060e42c44c51060e003310693b0042bc027100182804e,
  42, 0x7019f405d94b066f03060f52060c41062c411b201c84b068804061840060a47, 42, 0x20182b71eac0067a9c061acd067e825fc3419ba04183b041835018d9ef419b4,
  42, 0x19e6053a039019ae0419fe01cfced818330418b30019b27418e3044dc02bc, 42, 0x8820668417621019a90a0061a839019f9057ec0065e82ac183a7419f60419a6,
  42, 0x9f50c19a50dd981066b46067b5c76e00197e05af81b8183e0018320418b201e, 42, 0x66cc29419a32019e301d90489eb04066ac0067ad2f8186c54183c5c1836741,
  42, 0x669c04fc2c186800d8024e90418b001ac439019ff48197f3419bf001834078, 42, 0x2200e03e7046e51b41a782af062e411e920ec41130063068e0ae03e5d067dc0,
  42, 0x698023ef0dca43e0182904e8422a27be063a402e20a8069a003610a8063e41, 42, 0xc80369059c81771014b0116d003fd30668013b93b743b01f8402ba175061840,
  42, 0xd8163e04fcdefc183100ca833a907d066c03063c4a1f90918c02ea041871046, 42, 0x1f6044f832e60b4069b18365019b812682888814294bf065f404397e07bd04a,
  42, 0x6e5150f402be2c1a640ccf423fd054cc13f154182d005d40062b403a50ca981, 42, 0x5b83018f508f9434650b1069d0336d00fb417250c5c012fe049f821f200ef5a,
  42, 0x1ba7e1069e81373010e002b4041a3a098f03060d41a41a3400eb4343561ed41, 42, 0xec30618cd0698837630559c1063ac03e001181313d3b7363019b02420008841,
  42, 0x8c3ec18f30c58c02ec092d02d01873041a7200dac3723001a2200dec11f020e, 42, 0xa7e0a73b7010e8991efc21a40dcfc00ee04fd07d01833281a320479402ac054,
  42, 0x1f809188316000ba021b0001a6e114ac03ea01bfc146d00be034be086f07981, 42, 0x3b743e044e802e0017a423fe0018af1ff3a709ac037af044a56066b81063bc3,
  42, 0x17e031b706c069d8336f014b813206cdfc67a70019a61e10639df887cc03be, 42, 0x63b4dce83060dc117d17d068d8333004ebc26b7010d85f1edc99018f72301fe,
  42, 0x69a403622018fa08bcdf8c1a79059ec2062e803b209ae811a0041a3904ccc2, 42, 0x69843762054c4172a005cc04e5042e021257e6066a5f9418ea044f002e37e4,
  42, 0xe811625c1872046cc236a0a80688422fb4e00668411ef04ee81d41862006999, 42, 0x2b7063068f400ed0d4d8047b0c1832045e4032b0a93aa75ec83066c41522047,
  42, 0x1a00ba05eb825201a3063b82a01a6d2e7366049a4b069f430b227a3b601ef80, 42, 0xf93ec3063981139097a07981a6500cf88e4182e005d81a41a2d23a062b803a6,
  42, 0x4c95068ec173c7e8060d817b605e0018f6046d9f9c1a7505c9824e2049fc2, 42, 0xb92a6066ac32a5093fdfa418ec007d4266d002a4380bd41065f02062f003b4,
  42, 0x8c01e000df030668c10639121f12c1a6304182c063068ac03250be62d08e903, 42, 0x62d023ac4cab40063d011fc097d404b50b4061d0ac01a7300db0252d264068,
  42, 0xa7f00de000fe7eb065fc31ee00ee1a7e0044d5fa81860069068fc166100cb41, 42, 0xb9ec1212a7ec066bc05b34e1063c012e90d7c89901a6f00da01671048902d01,
  42, 0x42bd3060a013210c19a77418e800d8046690c29c207b7ed062c133a8042ec1, 42, 0x58497052841b81838045f83331007a05d4ec0d7b80c7fc006f046e12901a77,
  42, 0x429c01c00ab0d30c18c1740541065001f810ae01a002a80062042042f00064, 42, 0x60a4b3a10819a8050fc03612cf9dd2f20109c1a018b938ec4033216e0bc05f,
  42, 0xe41463097cc11b26cda4152c04fac24bf06c06681043b10186170ce803ef2fe, 42, 0x2d0c5b461049a1c16a04bd90065f40439058f813f3062060c4b6b20019b0407,
  42, 0x3341d8f003f805cec3a41835005f0bfd0d4e3e5049b801221caf8e90cf40175, 42, 0x419a2047c1d1a764182b59180013d057b50363059b0142004fa001ba010e1c,
  42, 0x808bc6c0016b0c183f04690873f04fd0594183309ad1d3e40058c016e1222fc, 42, 0xa03ee04c80e37f2848ca1f3410f813fe04182f04ca00062bc01f8066462005,
  42, 0xa4b5ec041a1d1ad38bcc14b90418ba00680a63b042801b1ce836b7786dc0426, 42, 0xed201832045e4e3aa05acc1522046cc198da938819a10e976204182a072066,
  42, 0x5d8e062b803a61a10ba05a1d480013f40d9980aa043d00065f811a3002880, 42, 0x4ff12b1f52cbd5fb8183601e586d84b85c4007628df8e4fb184e402bf40182e,
  42, 0x1a5003bc132d28eb000750c2d44b419a30651f1051dc0325398b41079056bca, 42, 0x8039c29c11c18018b006c3a84019af00ba56368602ac02c12f9701cc4061801,
  42, 0x1ba386b818c2a40331001fc01e82cac407c11ff2d2e0027106c060a0132100d, 42, 0xba05a0731af5868c20bc01c042d01064702a01e02c030a0207cc11f8044f41,
  42, 0x670429c10bb0730e7042d410a50052c1e4a1f50e30a90018560a1002b8118b, 42, 0x84107f082d410a90428405810a2042a000a0201d1d1e805f707fc106f702bc1,
  42, 0xa45bd7bc142900197d0c183d04183100f8dfbd7cc046f312fc03b9050ec2a44, 42, 0xe86a8fe85062ccb6b4012d005e524ff01363519b01266050a01060ec1765015,
  42, 0x886a83c8126510197a003a8b3f600ac0f56b04182f0018af1af066b803e2050, 42, 0x76600182e0418ae0419ad012c40065f81b4183e518cc03233019a91aa5ad04d,
  42, 0x5e60419ab243cd1060f000eb044b802af01e309bc037e06206694f5e8041983, 42, 0x4ec0006f1aa475045dc0062c05a12c8046e00197f101834044b4b889b4135d,
  42, 0xa40066a01c819e8017ac21680419f81d7e96062e49066e012b200183912b160, 42, 0xc002aa3918c4ad7cc14b3394b04721101a2012b4bf010ac043b222061842060,
  42, 0xe9fc019b41019f40579cee16c00571010a46439070066f12060c43062c50066, 42, 0x67a84061ac0363399b019908006fb1419fa00bd01817f01065ec6438072066,
  42, 0x605374a8060cc4adad00066c814b41c9b050638c03fc071060ac11e111eac0, 42, 0x419a60019e6153a011e301ac05066b833e20419fe01dfcc81afc1060fc273f,
  42, 0xb44c0186a125067e455fb789cce062e84cc183a35adc12b000f985067d832f0, 42, 0x65f82d5af8188183e0818320418b20d1c0107401e882066840501a819a90d6,
  42, 0x4b81785067d4006e012dc126f38e017a01a51e074e7070067b4476e00dd80, 42, 0x98189eb01127222066ac0067adfc4186c003cc16fc00dd05060f0763d241836,
  42, 0x4b2125067fd2065fc76e0072066fc1bc18601819b30710668c90678c0764253, 42, 0x67dcc817e4106f0819a7013f01c01868183c426b10019af1d48502e9381ac2,
  42, 0xe81072041881e020c1f020bc041d0050306804804280012300488198400ec05, 42, 0xbc007d01d001b43340075055001e401f5041c4005307e002b813800760160c1,
  42, 0xe9b427049c813320ea16a01f0710b70791c007b042ac02c00730818c10a3003, 42, 0x6fd00bd814bc046ec0429050e405f3012fc290fec1060a412a2057ac03ff017,
  42, 0x183504ab813e501194036d050942989b8037d01e94112204af833fd004a00, 42, 0x45adf6bf18183301ad034b4009b0a060ac15ae0a65ed00fa011ba050e0163c,
  42, 0x9a900804bcc2992e411ea058ec16b704ac022700448c00669813fe0dac012a8, 42, 0xc40681520057c010f47daf805360a66b3004b012ab05c0419a101d881476041,
  42, 0x56bc14ff01bf0063d06a060d8012e052dc036e056004e435e80139c52a7596, 42, 0x8400f504b01b8000618001a5043bc1062d013ac041d4a0668c14777d39802a5,
  42, 0x42e011f3047e0113d346e9207d05f7d7e40271002dc10f1007591e416b1014, 42, 0x429c00b32c2e41d87d41069002c41b82d80066041e800ba004fdc0b40a8078,
  42, 0x8109c23b106d066e012b21223322cfdc8b8398006b001a804810ac002e05061, 42, 0x43b2418615818292ce8432a2010fd5067a015eb0cd8422640488013e7085a02,
  42, 0xe405f3052cd21b21a3369094b01721001a20012fc042b0819a00ac3b90db843, 42, 0x10a43065f414394419bc08688063e23b060c41cc5e07062c43066c002aa0c7,
  42, 0x2be0579c106194033d04ff4212806b5b016d461104f81067b0066e70bd9d1bb, 42, 0x66e8163c04fe0373b010d4280f9428d1940067d028cdb5c37d044883067901,
  42, 0xac995180213d1c19ea0cd8c266c05081c3e801bec0067e802f40d7f07065ed1, 42, 0xb0d2ec4d2d03424049b0037b0c19a20018e3084dc32bc04ff01e0c9011e105e
]
