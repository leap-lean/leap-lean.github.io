import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert091
import Submission.PiccirilloComputation.TL5Late.Cert119

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step37_deg3_elim_tail4 : KhStepLocalitySpec →
    ∃ wf_last : KhWfState,
      khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs piccirilloS37V2_Hdr) 3 =
        some (piccirilloS37V2_RawObjs 3) ∧
      khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs piccirilloS37V2_Hdr) 4 =
        some (piccirilloS37V2_RawObjs 4) ∧
      khWfStepFromDH piccirilloWfStep37V2_p3 piccirilloS37V2_DH3
        (piccirilloS37V2_RawObjs 4) =
        some (khGetDiff piccirilloDecodedTL5 2, khGetObjs piccirilloDecodedTL5 3, wf_last) ∧
      khCheckWfTailBool piccirilloTL5Step36V2 piccirilloDecodedTL5
        piccirilloS37V2_Hdr piccirilloStep37V2_C piccirilloStep37V2_Win 4 wf_last = true :=
by
  have _h_hash : piccirilloS37V2_S7c_HashOk = true := by decide +kernel
  have hL01 : piccirilloS37V2_S7c_Leaf01_Load1 = true := piccirillo_s37_v2_s7c_leaf_01
  have hL02 : piccirilloS37V2_S7c_Leaf02_Load2 = true := piccirillo_s37_v2_s7c_leaf_02
  have hL03 : piccirilloS37V2_S7c_Leaf03_Load3 = true := piccirillo_s37_v2_s7c_leaf_03
  have hL04 : piccirilloS37V2_S7c_Leaf04_Fuel125 = true := piccirillo_s37_v2_s7c_leaf_04
  have hL05 : piccirilloS37V2_S7c_Leaf05_Fuel100 = true := piccirillo_s37_v2_s7c_leaf_05
  have hL06 : piccirilloS37V2_S7c_Leaf06_Fuel68 = true := piccirillo_s37_v2_s7c_leaf_06
  have hL07 : piccirilloS37V2_S7c_Leaf07_Fuel30 = true := piccirillo_s37_v2_s7c_leaf_07
  have hL08 : piccirilloS37V2_S7c_Leaf08_Fuel16 = true := piccirillo_s37_v2_s7c_leaf_08
  have hL09 : piccirilloS37V2_S7c_Leaf09_Fuel10 = true := piccirillo_s37_v2_s7c_leaf_09
  have hL10 : piccirilloS37V2_S7c_Leaf10_Fuel6 = true := piccirillo_s37_v2_s7c_leaf_10
  have hL11 : piccirilloS37V2_S7c_Leaf11_Fuel3 = true := piccirillo_s37_v2_s7c_leaf_11
  have hL12 : piccirilloS37V2_S7c_Leaf12_Fuel2 = true := piccirillo_s37_v2_s7c_leaf_12
  have hL13 : piccirilloS37V2_S7c_Leaf13_Fuel736 = true := piccirillo_s37_v2_s7c_leaf_13
  have hL14 : piccirilloS37V2_S7c_Leaf14_SurvAndTail4 = true := piccirillo_s37_v2_s7c_leaf_14
  have hL15 : piccirilloS37V2_S7c_Leaf15_NewDHLo = true := piccirillo_s37_v2_s7c_leaf_15
  have hL16 : piccirilloS37V2_S7c_Leaf16_NewDHHi = true := piccirillo_s37_v2_s7c_leaf_16


  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    intro b hb; interval_cases b <;> rfl
  have h_ble16_f : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne; omega
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_recon : ∀ n : ℕ,
      Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
    intro n; apply Nat.eq_of_testBit_eq; intro k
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
  have h_hex_tot : ∀ (fuel n : ℕ), khEvalNatHexFast fuel n = some n := by
    intro fuel; induction fuel with
    | zero => intro n; rfl
    | succ fuel ih =>
        intro n; unfold khEvalNatHexFast
        cases h16 : Nat.ble 16 n
        · exact congrArg some (h_nib n (h_ble16_f n h16))
        · dsimp only
          rw [ih (Nat.shiftRight n 4), h_nib (Nat.land n 15) (h_land15 n)]
          exact congrArg some (h_recon n)
  have h_rNat_tot : ∀ n : ℕ, khReifyNat n = some n := by
    intro n; unfold khReifyNat
    cases h16 : Nat.ble 16 n
    · exact congrArg some (h_nib n (h_ble16_f n h16))
    · exact h_hex_tot 8 n
  have h_rRev_tot : ∀ {α : Type} (ra : α → Option α),
      (∀ x, ra x = some x) →
      ∀ (xs acc : List α), khReifyRevAux ra xs acc = some (xs.reverse ++ acc) := by
    intro α ra hra xs; induction xs with
    | nil => intro acc; simp [khReifyRevAux]
    | cons x xs ih =>
        intro acc; unfold khReifyRevAux; rw [hra x]; dsimp only
        rw [ih (x :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]
  have h_rList_tot : ∀ {α : Type} (ra : α → Option α),
      (∀ x, ra x = some x) →
      ∀ (xs : List α), khReifyList ra xs = some xs := by
    intro α ra hra xs; unfold khReifyList
    rw [h_rRev_tot ra hra xs []]; dsimp only
    rw [List.append_nil, h_rRev_tot some (fun _ => rfl) xs.reverse [],
        List.append_nil, List.reverse_reverse]
  have h_rPair_tot : ∀ {α β : Type} (ra : α → Option α) (rb : β → Option β),
      (∀ a, ra a = some a) → (∀ b, rb b = some b) →
      ∀ (p : α × β), khReifyPair ra rb p = some p := by
    rintro α β ra rb hra hrb ⟨a, b⟩; unfold khReifyPair; dsimp only; rw [hra a, hrb b]
  have h_rHead_some : ∀ {α : Type} (xs : List α), khReifyHead some xs = some xs := by
    intro α xs; cases xs with | nil => rfl | cons x xs => cases xs <;> rfl
  have h_rfEdgeL_tot : ∀ xs : List ((ℕ × ℕ) × KhCobLinComb),
      khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)) xs =
        some xs :=
    h_rList_tot _ (h_rPair_tot _ _ (h_rPair_tot _ _ h_rNat_tot h_rNat_tot)
      (h_rList_tot some (fun _ => rfl)))
  have h_rfEdgeHead_tot : ∀ xs : List ((ℕ × ℕ) × KhCobLinComb),
      khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyHead some)) xs =
        some xs :=
    h_rList_tot _ (h_rPair_tot _ _ (h_rPair_tot _ _ h_rNat_tot h_rNat_tot) h_rHead_some)
  have h_optNatEq : ∀ a b : Option ℕ, khOptEqBool Nat.beq a b = true → a = b := by
    intro a b h; cases a <;> cases b <;> try cases h
    · rfl
    · exact congrArg some (Nat.beq_eq.mp h)
  have h_trieNatEq : ∀ t1 t2 : KhNatTrie ℕ, khNatTrieEqBool Nat.beq t1 t2 = true → t1 = t2 := by
    intro t1; induction t1 with
    | empty => intro t2 h; cases t2 with | empty => rfl | node _ _ _ => cases h
    | node v1 l1 r1 ihl ihr =>
        intro t2 h; cases t2 with
        | empty => cases h
        | node v2 l2 r2 =>
            unfold khNatTrieEqBool at h
            rcases (Bool.and_eq_true _ _).mp h with ⟨hvl, hr⟩
            rcases (Bool.and_eq_true _ _).mp hvl with ⟨hv, hl⟩
            rw [h_optNatEq v1 v2 hv, ihl l2 hl, ihr r2 hr]
  have h_isSome_getD : ∀ {α : Type} (o : Option α) (d : α),
      o.isSome = true → o = some (o.getD d) := by
    intro α o d h; cases o with | none => cases h | some x => rfl
  have h_not_true : ∀ b : Bool, (!b) = true → b = false := by
    intro b h; cases b <;> first | rfl | cases h


  have h_ping_id : ∀ m : ℕ, (khPingBigNat m).getD m = m := by
    intro m; unfold khPingBigNat
    have h0 : Nat.ble 0 m = true := Nat.ble_eq.mpr (Nat.zero_le m)
    rw [h0]; rfl

  have h_recon_tmask : ∀ (st : KhElimLoopState) (nS nT piv sm tm : ℕ) (sd : List ((ℕ × ℕ) × KhCobLinComb)),
      st = khReconstructFinStateV2 nS nT piv sm tm sd → st.aliveTMask = tm := by
    intro st nS nT piv sm tm sd h; rw [h]; unfold khReconstructFinStateV2
    dsimp only
    exact h_ping_id tm

  have h_extr_v2_split : ∀ (outPk : KhVec4096 (KhNatTrie ℕ)) (sMap tMap : KhNatTrie ℕ) (sOrd : List ℕ) (k : ℕ),
      khExtractNewDHSliceV2 outPk sMap tMap (sOrd.take k) ++
      khExtractNewDHSliceV2 outPk sMap tMap (sOrd.drop k) =
        khExtractNewDHSliceV2 outPk sMap tMap sOrd := by
    intro outPk sMap tMap sOrd k
    unfold khExtractNewDHSliceV2
    rw [← List.flatMap_append, List.take_append_drop]

  have h_finish_v2_bridge :
      ∀ (hSpec : KhStepLocalitySpec)
        (oH oH1 : List (KhMatching × ℤ)) (sOrd : List ℕ)
        (st_fin : KhElimLoopState) (sMapFast tMapFast : KhNatTrie ℕ)
        (wf_in wf_next : KhWfState) (tm : ℕ)
        (dPrev dCurr : List ((ℕ × ℕ) × KhCobLinComb))
        (oCurr oNext : List (KhMatching × ℤ)) (kd ks : ℕ),
      st_fin.aliveTMask = tm →
      wf_next = { prevDiff := dCurr, currObjs := oNext, aliveTMask := some tm } →
      (let svS := khBuildSurvMapV2 oH st_fin.aliveSMask
       let svT := khBuildSurvMapV2 oH1 st_fin.aliveTMask
       khNatTrieEqBool Nat.beq svS.1 sMapFast &&
       khNatTrieEqBool Nat.beq svT.1 tMapFast &&
       khDiffEqBool dPrev (khMapPrevDiffV2 wf_in.prevDiff svS.1) &&
       khObjsEqBool oCurr svS.2 &&
       khObjsEqBool oNext svT.2) = true →
      khDiffEqBool (dCurr.take kd) (khExtractNewDHSliceV2 st_fin.outPk sMapFast tMapFast (sOrd.take ks)) = true →
      khDiffEqBool (dCurr.drop kd) (khExtractNewDHSliceV2 st_fin.outPk sMapFast tMapFast (sOrd.drop ks)) = true →
      match khFinishElimCoreState oH oH1 sOrd st_fin with
      | (_, _, aliveTMask', sMap, _, newOH, newOH1, newDH) =>
          khWfStepFromCoreOut wf_in sMap aliveTMask' newOH newOH1 newDH = (dPrev, oCurr, wf_next) := by
    intro hSpec oH oH1 sOrd st_fin sMapFast tMapFast wf_in wf_next tm dPrev dCurr oCurr oNext kd ks
      hTm hWfNext hSurv hLo hHi
    dsimp only at hSurv
    rcases (Bool.and_eq_true _ _).mp hSurv with ⟨hS_abcd, hONext_b⟩
    rcases (Bool.and_eq_true _ _).mp hS_abcd with ⟨hS_abc, hOCurr_b⟩
    rcases (Bool.and_eq_true _ _).mp hS_abc with ⟨hS_ab, hDPrev_b⟩
    rcases (Bool.and_eq_true _ _).mp hS_ab with ⟨hSM_b, hTM_b⟩
    have hSM := h_trieNatEq _ _ hSM_b
    have hTM := h_trieNatEq _ _ hTM_b
    have hDPrev := hSpec.1.2.2.2.1 _ _ hDPrev_b
    have hOCurr := hSpec.1.2.2.2.2 _ _ hOCurr_b
    have hONext := hSpec.1.2.2.2.2 _ _ hONext_b
    have hDCurr : dCurr = khExtractNewDHSliceV2 st_fin.outPk sMapFast tMapFast sOrd := by
      calc dCurr = dCurr.take kd ++ dCurr.drop kd := (List.take_append_drop kd dCurr).symm
        _ = khExtractNewDHSliceV2 st_fin.outPk sMapFast tMapFast (sOrd.take ks) ++
            khExtractNewDHSliceV2 st_fin.outPk sMapFast tMapFast (sOrd.drop ks) := by
              rw [hSpec.1.2.2.2.1 _ _ hLo, hSpec.1.2.2.2.1 _ _ hHi]
        _ = khExtractNewDHSliceV2 st_fin.outPk sMapFast tMapFast sOrd :=
              h_extr_v2_split st_fin.outPk sMapFast tMapFast sOrd ks
    have hSurvS_def : khBuildSurvMapV2 oH st_fin.aliveSMask =
        match khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some))
          (fun acc i =>
            match acc with
            | (mp, lst) =>
                match Nat.beq (Nat.land (Nat.shiftRight st_fin.aliveSMask i) 1) 1 with
                | true =>
                    match oH[i]? with
                    | some obj => (khStrictSet khReifyNat mp i (some lst.length), obj :: lst)
                    | none => (mp, lst)
                | false => (mp, lst)) (.empty, []) (List.range oH.length) with
        | (mp, rev) => (mp, (khReifyList (khReifyPair (khReifyHead some) khReifyInt) rev.reverse).getD rev.reverse) := rfl
    have hSurvT_def : khBuildSurvMapV2 oH1 st_fin.aliveTMask =
        match khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some))
          (fun acc i =>
            match acc with
            | (mp, lst) =>
                match Nat.beq (Nat.land (Nat.shiftRight st_fin.aliveTMask i) 1) 1 with
                | true =>
                    match oH1[i]? with
                    | some obj => (khStrictSet khReifyNat mp i (some lst.length), obj :: lst)
                    | none => (mp, lst)
                | false => (mp, lst)) (.empty, []) (List.range oH1.length) with
        | (mp, rev) => (mp, (khReifyList (khReifyPair (khReifyHead some) khReifyInt) rev.reverse).getD rev.reverse) := rfl
    rw [hSurvS_def] at hSM hDPrev hOCurr
    rw [hSurvT_def] at hTM hONext
    change (match
      match khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some))
        (fun acc i =>
          match acc with
          | (mp, lst) =>
            match Nat.beq (Nat.land (Nat.shiftRight st_fin.aliveSMask i) 1) 1 with
            | true =>
              match oH[i]? with
              | some obj => (khStrictSet khReifyNat mp i (some lst.length), obj :: lst)
              | none => (mp, lst)
            | false => (mp, lst))
        (.empty, []) (List.range oH.length) with
      | (sMap, newOHRev) =>
        let newOHRaw := newOHRev.reverse
        let newOH := (khReifyList (khReifyPair (khReifyHead some) khReifyInt) newOHRaw).getD newOHRaw
        match khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some))
          (fun acc i =>
            match acc with
            | (mp, lst) =>
              match Nat.beq (Nat.land (Nat.shiftRight st_fin.aliveTMask i) 1) 1 with
              | true =>
                match oH1[i]? with
                | some obj => (khStrictSet khReifyNat mp i (some lst.length), obj :: lst)
                | none => (mp, lst)
              | false => (mp, lst))
          (.empty, []) (List.range oH1.length) with
        | (tMap, newOH1Rev) =>
          let newOH1Raw := newOH1Rev.reverse
          let newOH1 := (khReifyList (khReifyPair (khReifyHead some) khReifyInt) newOH1Raw).getD newOH1Raw
          let rfEdge := khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyHead some)
          let newDHRaw := khExtractNewDHSliceV2 st_fin.outPk sMap tMap sOrd
          let newDH := (khReifyList rfEdge newDHRaw).getD newDHRaw
          (st_fin.pivCnt, st_fin.aliveSMask, st_fin.aliveTMask, sMap, tMap, newOH, newOH1, newDH) with
      | (_, _, aliveTMask', sMap, _, newOH, newOH1, newDH) =>
          khWfStepFromCoreOut wf_in sMap aliveTMask' newOH newOH1 newDH) = (dPrev, oCurr, wf_next)
    rcases hFoldS : khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some))
      (fun acc i =>
        match acc with
        | (mp, lst) =>
            match Nat.beq (Nat.land (Nat.shiftRight st_fin.aliveSMask i) 1) 1 with
            | true =>
                match oH[i]? with
                | some obj => (khStrictSet khReifyNat mp i (some lst.length), obj :: lst)
                | none => (mp, lst)
            | false => (mp, lst)) (.empty, []) (List.range oH.length) with ⟨sMap, newOHRev⟩
    rcases hFoldT : khFoldlOpt (khReifyPair khReifyTrie (khReifyHead some))
      (fun acc i =>
        match acc with
        | (mp, lst) =>
            match Nat.beq (Nat.land (Nat.shiftRight st_fin.aliveTMask i) 1) 1 with
            | true =>
                match oH1[i]? with
                | some obj => (khStrictSet khReifyNat mp i (some lst.length), obj :: lst)
                | none => (mp, lst)
            | false => (mp, lst)) (.empty, []) (List.range oH1.length) with ⟨tMap, newOH1Rev⟩
    have hCoreEq :
        (let newOHRaw := newOHRev.reverse
         let newOH := (khReifyList (khReifyPair (khReifyHead some) khReifyInt) newOHRaw).getD newOHRaw
         let newOH1Raw := newOH1Rev.reverse
         let newOH1 := (khReifyList (khReifyPair (khReifyHead some) khReifyInt) newOH1Raw).getD newOH1Raw
         let rfEdge := khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyHead some)
         let newDHRaw := khExtractNewDHSliceV2 st_fin.outPk sMap tMap sOrd
         let newDH := (khReifyList rfEdge newDHRaw).getD newDHRaw
         khWfStepFromCoreOut wf_in sMap st_fin.aliveTMask newOH newOH1 newDH) =
        (dPrev, oCurr, wf_next) := by
      rw [hFoldS] at hSM hDPrev hOCurr
      rw [hFoldT] at hTM hONext
      dsimp only at hSM hTM hDPrev hOCurr hONext ⊢
      rw [h_rfEdgeHead_tot]
      dsimp only [Option.getD]
      unfold khWfStepFromCoreOut
      dsimp only
      have hMapEq : wf_in.prevDiff.filterMap (fun e =>
          match e with | ((a, b), lc) => (khTrieGetFast sMap b).map (fun nb => ((a, nb), lc))) =
          khMapPrevDiffV2 wf_in.prevDiff sMap := rfl
      rw [hMapEq, h_rfEdgeL_tot]
      dsimp only [Option.getD]
      rw [hSM] at hDPrev ⊢
      rw [hTM]
      rw [← hDPrev, ← hDCurr, hTm, hWfNext, hOCurr, hONext]
      rfl
    exact hCoreEq


  have h_master :
      ∀ (hSpec : KhStepLocalitySpec)
        (T_prev T_next : KhTangleComplex) (hdr : KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ))
        (wf_p3 wf_p4 : KhWfState)
        (raw3 raw4 oH oH1 : List (KhMatching × ℤ))
        (dh1 dh2 dh3 dH : List ((ℕ × ℕ) × KhCobLinComb))
        (intern : ℕ × KhVec256 KhMatching × KhVec4096 (ℕ × ℤ) × KhVec4096 (ℕ × ℤ))
        (sOrd : List ℕ)
        (stLd1 stLd2 st0 st125 st225 st293 st323 st339 st349 st355 st358 st360 stFin : KhElimLoopState)
        (sMapFast tMapFast : KhNatTrie ℕ) (finSM finTM : ℕ)
        (checkLd : List ((ℕ × ℕ) × KhCobLinComb) → KhElimLoopState → KhElimLoopState → Bool)
        (checkFl : ℕ → KhElimLoopState → KhElimLoopState → Bool),
      (∀ edges st_in st_exp, checkLd edges st_in st_exp =
        match khLoadDHSlice 546 2106 intern.2.2.1 intern.2.2.2 edges st_in with
        | none => false | some st => khElimStateEqBool st_exp st) →
      (∀ fuel st_in st_exp, checkFl fuel st_in st_exp =
        match khRunElimFuelChunk 546 sOrd intern.2.1 intern.2.2.1 intern.2.2.2 fuel st_in with
        | none => false | some st => khElimStateEqBool st_exp st) →
      raw3 = (khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) 3).getD [] →
      raw4 = (khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) 4).getD [] →
      dH = dh1 ++ (dh2 ++ dh3) →
      intern = (khInternElimPair oH oH1).getD (0, khVec256Const [], khVec4096Const (0, 0), khVec4096Const (1, 0)) →
      sOrd = (khBuildSTrieOrder 546).getD [] →
      stFin.aliveTMask = finTM →
      wf_p4 = { prevDiff := khGetDiff T_next 3, currObjs := khGetObjs T_next 4, aliveTMask := some finTM } →
      (khObjsEqBool (piccirilloS37V2_WfCurrObjs wf_p3) oH &&
       khObjsEqBool raw4 oH1 &&
       (khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) 3).isSome &&
       (khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) 4).isSome &&
       Nat.beq oH.length 546 &&
       Nat.beq oH1.length 2106 &&
       !dh1.isEmpty &&
       (khInternElimPair oH oH1).isSome &&
       (khBuildSTrieOrder 546).isSome &&
       checkLd dh1 (khEmptyElimLoopState 546 2106) stLd1) = true →
      checkLd dh2 stLd1 stLd2 = true →
      checkLd dh3 stLd2 st0 = true →
      checkFl 125 st0 st125 = true →
      checkFl 100 st125 st225 = true →
      checkFl 68 st225 st293 = true →
      checkFl 30 st293 st323 = true →
      checkFl 16 st323 st339 = true →
      checkFl 10 st339 st349 = true →
      checkFl 6 st349 st355 = true →
      checkFl 3 st355 st358 = true →
      checkFl 2 st358 st360 = true →
      checkFl 736 st360 stFin = true →
      (let svS := khBuildSurvMapV2 oH stFin.aliveSMask
       let svT := khBuildSurvMapV2 oH1 stFin.aliveTMask
       khNatTrieEqBool Nat.beq svS.1 sMapFast &&
       khNatTrieEqBool Nat.beq svT.1 tMapFast &&
       khDiffEqBool (khGetDiff T_next 2) (khMapPrevDiffV2 wf_p3.prevDiff svS.1) &&
       khObjsEqBool (khGetObjs T_next 3) svS.2 &&
       khObjsEqBool (khGetObjs T_next 4) svT.2 &&
       khCheckWfTailBool T_prev T_next hdr c win 4 wf_p4) = true →
      khDiffEqBool ((khGetDiff T_next 3).take 15475)
        (khExtractNewDHSliceV2 stFin.outPk sMapFast tMapFast (sOrd.take 273)) = true →
      khDiffEqBool ((khGetDiff T_next 3).drop 15475)
        (khExtractNewDHSliceV2 stFin.outPk sMapFast tMapFast (sOrd.drop 273)) = true →
      ∃ wf_last : KhWfState,
        khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) 3 = some raw3 ∧
        khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) 4 = some raw4 ∧
        khWfStepFromDH wf_p3 dH raw4 = some (khGetDiff T_next 2, khGetObjs T_next 3, wf_last) ∧
        khCheckWfTailBool T_prev T_next hdr c win 4 wf_last = true := by
    intro hSpec T_prev T_next hdr c win wf_p3 wf_p4 raw3 raw4 oH oH1 dh1 dh2 dh3 dH
      intern sOrd stLd1 stLd2 st0 st125 st225 st293 st323 st339 st349 st355 st358 st360 stFin
      sMapFast tMapFast finSM finTM
      checkLd checkFl hCLd hCFl
      hR3Def hR4Def hDHDef hIntDef hOrdDef hTm hWf4Def
      g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16
    rcases (Bool.and_eq_true _ _).mp g1 with ⟨g1_9, g_ld1⟩
    rcases (Bool.and_eq_true _ _).mp g1_9 with ⟨g1_8, g_ordS⟩
    rcases (Bool.and_eq_true _ _).mp g1_8 with ⟨g1_7, g_intS⟩
    rcases (Bool.and_eq_true _ _).mp g1_7 with ⟨g1_6, g_dh1NE⟩
    rcases (Bool.and_eq_true _ _).mp g1_6 with ⟨g1_5, g_nT⟩
    rcases (Bool.and_eq_true _ _).mp g1_5 with ⟨g1_4, g_nS⟩
    rcases (Bool.and_eq_true _ _).mp g1_4 with ⟨g1_3, g_lk4⟩
    rcases (Bool.and_eq_true _ _).mp g1_3 with ⟨g1_2, g_lk3⟩
    rcases (Bool.and_eq_true _ _).mp g1_2 with ⟨g_oH, g_oH1⟩
    have hLk3 : khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) 3 = some raw3 := by
      rw [hR3Def]; exact h_isSome_getD _ _ g_lk3
    have hLk4 : khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) 4 = some raw4 := by
      rw [hR4Def]; exact h_isSome_getD _ _ g_lk4
    have hCurrEq : wf_p3.currObjs = oH := hSpec.1.2.2.2.2 _ _ g_oH
    have hRaw4Eq : raw4 = oH1 := hSpec.1.2.2.2.2 _ _ g_oH1
    have hnS : oH.length = 546 := Nat.beq_eq.mp g_nS
    have hnT : oH1.length = 2106 := Nat.beq_eq.mp g_nT
    have hInt : khInternElimPair oH oH1 = some intern := by
      rw [hIntDef]; exact h_isSome_getD _ _ g_intS
    rcases intern with ⟨cnt, mVec, idHVec, idH1Vec⟩
    have hOrd : khBuildSTrieOrder oH.length = some sOrd := by
      rw [hnS, hOrdDef]; exact h_isSome_getD _ _ g_ordS
    have h_opt_elim : ∀ (stExp : KhElimLoopState) (opt : Option KhElimLoopState),
        (match opt with | none => false | some st => khElimStateEqBool stExp st) = true →
        opt = some stExp := by
      intro stExp opt h; cases opt with | none => cases h | some st => exact congrArg some (hSpec.2.2.1.1 stExp st h).symm
    rw [hCLd] at g_ld1 g2 g3
    rw [hCFl] at g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
    have hLd1 := h_opt_elim stLd1 _ g_ld1
    have hLd2 := h_opt_elim stLd2 _ g2
    have hLd3 := h_opt_elim st0 _ g3
    have hLoad23 : khLoadDHSlice 546 2106 idHVec idH1Vec (dh2 ++ dh3) stLd1 = some st0 := by
      rw [hSpec.2.2.1.2.1 546 2106 idHVec idH1Vec dh2 dh3 stLd1, hLd2]; exact hLd3
    have hLoadAll : khLoadDHSlice oH.length oH1.length idHVec idH1Vec dH (khEmptyElimLoopState oH.length oH1.length) = some st0 := by
      rw [hnS, hnT, hDHDef, hSpec.2.2.1.2.1 546 2106 idHVec idH1Vec dh1 (dh2 ++ dh3), hLd1]; exact hLoad23
    have hF1 := h_opt_elim st125 _ g4
    have hF2 := h_opt_elim st225 _ g5
    have hF3 := h_opt_elim st293 _ g6
    have hF4 := h_opt_elim st323 _ g7
    have hF5 := h_opt_elim st339 _ g8
    have hF6 := h_opt_elim st349 _ g9
    have hF7 := h_opt_elim st355 _ g10
    have hF8 := h_opt_elim st358 _ g11
    have hF9 := h_opt_elim st360 _ g12
    have hF10 := h_opt_elim stFin _ g13
    have hAdd : ∀ (fA fB : ℕ) (sA sB sC : KhElimLoopState),
        khRunElimFuelChunk 546 sOrd mVec idHVec idH1Vec fA sA = some sB →
        khRunElimFuelChunk 546 sOrd mVec idHVec idH1Vec fB sB = some sC →
        khRunElimFuelChunk 546 sOrd mVec idHVec idH1Vec (fA + fB) sA = some sC := by
      intro fA fB sA sB sC rA rB
      have hLaw := hSpec.2.2.1.2.2.1 oH oH1 cnt mVec idHVec idH1Vec sOrd fA fB sA hInt
      rw [hnS] at hLaw
      rw [hLaw, rA]; exact rB
    have c2 := hAdd 125 100 _ _ _ hF1 hF2
    have c3 := hAdd 225 68 _ _ _ c2 hF3
    have c4 := hAdd 293 30 _ _ _ c3 hF4
    have c5 := hAdd 323 16 _ _ _ c4 hF5
    have c6 := hAdd 339 10 _ _ _ c5 hF6
    have c7 := hAdd 349 6 _ _ _ c6 hF7
    have c8 := hAdd 355 3 _ _ _ c7 hF8
    have c9 := hAdd 358 2 _ _ _ c8 hF9
    have c10 := hAdd 360 736 _ _ _ c9 hF10
    have hRunTot : khRunElimFuelChunk oH.length sOrd mVec idHVec idH1Vec (2 * min oH.length oH1.length + 4) st0 = some stFin := by
      rw [hnS, hnT]; exact c10
    have hLeS : oH.length ≤ 4096 := by rw [hnS]; decide
    have hLeT : oH1.length ≤ 4096 := by rw [hnT]; decide
    have hCore := hSpec.2.2.1.2.2.2 oH oH1 dH cnt mVec idHVec idH1Vec sOrd st0 stFin hLeS hLeT hInt hOrd hLoadAll hRunTot
    dsimp only at g14
    rcases (Bool.and_eq_true _ _).mp g14 with ⟨g_surv, hTail4⟩
    have hBridge := h_finish_v2_bridge hSpec oH oH1 sOrd stFin sMapFast tMapFast wf_p3 wf_p4 finTM
      (khGetDiff T_next 2) (khGetDiff T_next 3) (khGetObjs T_next 3) (khGetObjs T_next 4) 15475 273
      hTm hWf4Def g_surv g15 g16
    have hNE_objs : (oH.isEmpty || oH1.isEmpty) = false := by
      cases oH with
      | nil => cases hnS
      | cons _ _ =>
          cases oH1 with
          | nil => cases hnT
          | cons _ _ => rfl
    have hNE_dH : dH.isEmpty = false := by
      have h1f := h_not_true _ g_dh1NE
      rw [hDHDef]
      cases dh1 with | nil => cases h1f | cons _ _ => rfl
    have hWfStep : khWfStepFromDH wf_p3 dH raw4 = some (khGetDiff T_next 2, khGetObjs T_next 3, wf_p4) := by
      unfold khWfStepFromDH
      rw [hCurrEq, hRaw4Eq, hNE_objs]; dsimp only
      rw [h_rfEdgeL_tot dH]; dsimp only
      rw [hNE_dH, hCore]
      generalize khFinishElimCoreState oH oH1 sOrd stFin = coreOut at hBridge ⊢
      rcases coreOut with ⟨_, _, aliveTMask', sMap, _, newOH, newOH1, newDH⟩
      dsimp only at hBridge ⊢
      rw [hBridge]
    exact ⟨wf_p4, hLk3, hLk4, hWfStep, hTail4⟩

  intro hSpec
  exact h_master hSpec
    piccirilloTL5Step36V2 piccirilloDecodedTL5 piccirilloS37V2_Hdr
    piccirilloStep37V2_C piccirilloStep37V2_Win
    piccirilloWfStep37V2_p3 piccirilloWfStep37V2_p4
    (piccirilloS37V2_RawObjs 3) (piccirilloS37V2_RawObjs 4)
    piccirilloS37V2_OH3 piccirilloS37V2_OH1_4
    piccirilloS37V2_DH3Slice1 piccirilloS37V2_DH3Slice2 piccirilloS37V2_DH3Slice3 piccirilloS37V2_DH3
    piccirilloS37V2_E3Intern piccirilloS37V2_E3STrieOrder
    piccirilloS37V2_StLd1 piccirilloS37V2_StLd2 piccirilloS37V2_St0
    piccirilloS37V2_St125 piccirilloS37V2_St225 piccirilloS37V2_St293
    piccirilloS37V2_St323 piccirilloS37V2_St339 piccirilloS37V2_St349
    piccirilloS37V2_St355 piccirilloS37V2_St358 piccirilloS37V2_St360 piccirilloS37V2_StFin
    piccirilloS37V2_SMapFast piccirilloS37V2_TMapFast
    piccirilloS37V2_FinAliveSMask piccirilloS37V2_FinAliveTMask
    piccirilloS37V2_S7c_CheckLoad piccirilloS37V2_S7c_CheckFuel
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    rfl rfl rfl rfl rfl
    (h_recon_tmask piccirilloS37V2_StFin 546 2106 360 piccirilloS37V2_FinAliveSMask piccirilloS37V2_FinAliveTMask (khGetDiff piccirilloDecodedTL5 3) rfl)
    rfl
    hL01 hL02 hL03 hL04 hL05 hL06 hL07 hL08 hL09 hL10 hL11 hL12 hL13 hL14 hL15 hL16

