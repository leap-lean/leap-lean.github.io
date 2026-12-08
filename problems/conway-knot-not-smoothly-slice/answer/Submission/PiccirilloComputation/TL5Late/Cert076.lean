import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert133
import Submission.PiccirilloComputation.TL5Late.Cert062

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step_36_v2 : KhStepLocalitySpec →
    khComplexEqBool piccirilloTL5Step36V2
      (khFastStep5 piccirilloTL5Step35 ((32, 55, 33, 56, false), some (-12, 5))) = true :=
by
  have _h_hash : piccirilloS36V2_HashOk = true := by decide +kernel
  have hL01 : piccirilloS36V2_Leaf01_SetupAndLoad1 = true := piccirillo_s36_v2_leaf_01
  have hL02 : piccirilloS36V2_Leaf02_Load2 = true := piccirillo_s36_v2_leaf_02
  have hL03 : piccirilloS36V2_Leaf03_Fuel55 = true := piccirillo_s36_v2_leaf_03
  have hL04 : piccirilloS36V2_Leaf04_Fuel38 = true := piccirillo_s36_v2_leaf_04
  have hL05 : piccirilloS36V2_Leaf05_Fuel22 = true := piccirillo_s36_v2_leaf_05
  have hL06 : piccirilloS36V2_Leaf06_Fuel12 = true := piccirillo_s36_v2_leaf_06
  have hL07 : piccirilloS36V2_Leaf07_Fuel6 = true := piccirillo_s36_v2_leaf_07
  have hL08 : piccirilloS36V2_Leaf08_Fuel3 = true := piccirillo_s36_v2_leaf_08
  have hL09 : piccirilloS36V2_Leaf09_Fuel1 = true := piccirillo_s36_v2_leaf_09
  have hL10 : piccirilloS36V2_Leaf10_Fuel835 = true := piccirillo_s36_v2_leaf_10
  have hL11 : piccirilloS36V2_Leaf11_SurvAndTail5 = true := piccirillo_s36_v2_leaf_11
  have hL12 : piccirilloS36V2_Leaf12_NewDHLo = true := piccirillo_s36_v2_leaf_12
  have hL13 : piccirilloS36V2_Leaf13_NewDHHi = true := piccirillo_s36_v2_leaf_13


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


  
  have h_mk9_props :
      ∀ (B dict om3 dm3 om2 dm2 om1 dm1 o0 d0 o1 d1 o2 d2 o3 d3 o4 d4a d4b o5 d5 : List ℕ)
        (Ta Tb : KhTangleComplex),
      Ta = khDecodeLazyComplex (B, dict, [
        (-3, om3, dm3), (-2, om2, dm2), (-1, om1, dm1), (0, o0, d0),
        (1, o1, d1), (2, o2, d2), (3, o3, d3), (4, o4, d4a), (5, o5, d5)]) →
      Tb = khDecodeLazyComplex (B, dict, [
        (-3, om3, dm3), (-2, om2, dm2), (-1, om1, dm1), (0, o0, d0),
        (1, o1, d1), (2, o2, d2), (3, o3, d3), (4, o4, d4b), (5, o5, d5)]) →
      (∀ a : ℤ, khGetObjs Tb a = khGetObjs Ta a) ∧
      (∀ a : ℤ, khIntEq 4 a = false → khGetDiff Tb a = khGetDiff Ta a) := by
    intro B dict om3 dm3 om2 dm2 om1 dm1 o0 d0 o1 d1 o2 d2 o3 d3 o4 d4a d4b o5 d5 Ta Tb hTa hTb
    subst hTa; subst hTb
    unfold khDecodeLazyComplex
    rcases khDecodeDictWords dict with ⟨msTbl, lcTbl⟩
    dsimp only [List.map]
    refine ⟨?_, ?_⟩
    · intro a; unfold khGetObjs; dsimp only [List.find?]
      cases khIntEq (-3) a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq (-2) a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq (-1) a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 0 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 1 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 2 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 3 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 4 a <;> dsimp only [List.find?] <;> rfl
    · intro a h4f; unfold khGetDiff; dsimp only [List.find?]
      cases khIntEq (-3) a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq (-2) a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq (-1) a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 0 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 1 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 2 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 3 a <;> dsimp only [List.find?] <;> try rfl
      rw [h4f]

  have h_chain_transfer :
      ∀ (T_prev Ta Tb : KhTangleComplex) (hdr : KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ)) (hs : List ℤ),
      (∀ a : ℤ, khGetObjs Tb a = khGetObjs Ta a) →
      (∀ a : ℤ, khIntEq 4 a = false → khGetDiff Tb a = khGetDiff Ta a) →
      (∀ eh ∈ hs, khIntEq 4 (Int.sub eh 1) = false) →
      ∀ (isFirst : Bool) (wf_in wf_out : KhWfState),
        KhWfChain T_prev Ta hdr c win isFirst hs wf_in wf_out →
        KhWfChain T_prev Tb hdr c win isFirst hs wf_in wf_out := by
    intro T_prev Ta Tb hdr c win hs hOb hDf
    induction hs with
    | nil => intro _ _ _ _ h; exact h
    | cons eh rest ih =>
        intro hNo4 isFirst wf_in wf_out hCh
        rcases hCh with ⟨rawCurr, rawNext, finPrev, finObjs, wf_mid, hLkC, hLkN, hVal, hPrev, hObjs, hRest⟩
        have hEh := hNo4 eh (List.mem_cons.mpr (Or.inl rfl))
        have hSub := fun x hx => hNo4 x (List.mem_cons.mpr (Or.inr hx))
        refine ⟨rawCurr, rawNext, finPrev, finObjs, wf_mid, hLkC, hLkN, hVal, ?_, ?_, ih hSub false wf_mid wf_out hRest⟩
        · cases isFirst
          · rw [if_neg Bool.false_ne_true] at hPrev ⊢; rw [hDf (Int.sub eh 1) hEh]; exact hPrev
          · exact hPrev
        · rw [hOb eh]; exact hObjs

  have h_extract_setup :
      ∀ (T_prev : KhTangleComplex) (hdr dummyHdr : KhAttachHeader5) (c : Crossing) (win : Option (ℤ × ℤ))
        (rawM3 raw4 raw5 : List (KhMatching × ℤ)) (dH4 : List ((ℕ × ℕ) × KhCobLinComb)),
      hdr = (khBuildAttachHeader5 T_prev c win).getD dummyHdr →
      rawM3 = (khLookupSortedObjs hdr.sortedObjs (-3)).getD [] →
      raw4 = (khLookupSortedObjs hdr.sortedObjs 4).getD [] →
      raw5 = (khLookupSortedObjs hdr.sortedObjs 5).getD [] →
      ((khBuildAttachHeader5 T_prev c win).isSome &&
       khCheckStepSetupBool piccirilloTL5Step36 hdr (-3) 8 &&
       (khLookupSortedObjs hdr.sortedObjs (-3)).isSome &&
       (khLookupSortedObjs hdr.sortedObjs 2).isSome &&
       (khLookupSortedObjs hdr.sortedObjs 3).isSome &&
       (khLookupSortedObjs hdr.sortedObjs 4).isSome &&
       (khLookupSortedObjs hdr.sortedObjs 5).isSome &&
       !piccirilloWfStep36Deg_p4.currObjs.isEmpty &&
       !raw5.isEmpty &&
       !dH4.isEmpty &&
       Nat.ble piccirilloWfStep36Deg_p4.currObjs.length 4096 &&
       Nat.ble raw5.length 4096 &&
       (khInternElimPair piccirilloWfStep36Deg_p4.currObjs raw5).isSome &&
       (khBuildSTrieOrder piccirilloWfStep36Deg_p4.currObjs.length).isSome &&
       Nat.beq (2 * min piccirilloWfStep36Deg_p4.currObjs.length raw5.length + 4) (115 + 857)) = true →
      khBuildAttachHeader5 T_prev c win = some hdr ∧
      khLookupSortedObjs hdr.sortedObjs (-3) = some rawM3 ∧
      khLookupSortedObjs hdr.sortedObjs 4 = some raw4 ∧
      khLookupSortedObjs hdr.sortedObjs 5 = some raw5 ∧
      dH4.isEmpty = false := by
    intro T_prev hdr dummyHdr c win rawM3 raw4 raw5 dH4 hd1 hd2 hd3 hd4 hAll
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, _⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, _⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, _⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, _⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, _⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, hdH4_ne⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, _⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, _⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, hLk5⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, hLk4⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, _⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, _⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hAll, hLkM3⟩
    rcases (Bool.and_eq_true _ _).mp hAll with ⟨hHdrS, _⟩
    refine ⟨by rw [hd1]; exact h_isSome_getD _ _ hHdrS,
            by rw [hd2]; exact h_isSome_getD _ _ hLkM3,
            by rw [hd3]; exact h_isSome_getD _ _ hLk4,
            by rw [hd4]; exact h_isSome_getD _ _ hLk5,
            h_not_true _ hdH4_ne⟩

  have h_master :
      ∀ (hSpec : KhStepLocalitySpec)
        (T_prev T_next : KhTangleComplex) (hdr : KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ))
        (rawM3 raw4 raw5 oH oH1 : List (KhMatching × ℤ))
        (wf_init wf_p4 wf_p5 : KhWfState)
        (dH4 : List ((ℕ × ℕ) × KhCobLinComb))
        (intern : ℕ × KhVec256 KhMatching × KhVec4096 (ℕ × ℤ) × KhVec4096 (ℕ × ℤ))
        (sOrd : List ℕ)
        (stLd1 st0 st55 st93 st115 st127 st133 st136 st137 stFin : KhElimLoopState)
        (sMapFast tMapFast : KhNatTrie ℕ) (finSM finTM : ℕ)
        (checkLd : List ((ℕ × ℕ) × KhCobLinComb) → KhElimLoopState → KhElimLoopState → Bool)
        (checkFl : ℕ → KhElimLoopState → KhElimLoopState → Bool),
      (∀ edges st_in st_exp, checkLd edges st_in st_exp =
        match khLoadDHSlice 484 1646 intern.2.2.1 intern.2.2.2 edges st_in with
        | none => false | some st => khElimStateEqBool st_exp st) →
      (∀ fuel st_in st_exp, checkFl fuel st_in st_exp =
        match khRunElimFuelChunk 484 sOrd intern.2.1 intern.2.2.1 intern.2.2.2 fuel st_in with
        | none => false | some st => khElimStateEqBool st_exp st) →
      wf_init = { prevDiff := [], currObjs := rawM3, aliveTMask := none } →
      intern = (khInternElimPair oH oH1).getD (0, khVec256Const [], khVec4096Const (0, 0), khVec4096Const (1, 0)) →
      sOrd = (khBuildSTrieOrder 484).getD [] →
      stFin.aliveTMask = finTM →
      wf_p5 = { prevDiff := khGetDiff T_next 4, currObjs := khGetObjs T_next 5, aliveTMask := some finTM } →
      (khBuildAttachHeader5 T_prev c win = some hdr ∧
       khLookupSortedObjs hdr.sortedObjs (-3) = some rawM3 ∧
       khLookupSortedObjs hdr.sortedObjs 4 = some raw4 ∧
       khLookupSortedObjs hdr.sortedObjs 5 = some raw5 ∧
       dH4.isEmpty = false) →
      KhWfChain T_prev T_next hdr c win true [-3, -2, -1, 0, 1, 2, 3] wf_init wf_p4 →
      khEvalFilteredAttach T_prev hdr c win 4 raw4.length wf_p4.aliveTMask = dH4 →
      (khCheckStepSetupBool T_next hdr (-3) 8 &&
       khObjsEqBool wf_p4.currObjs oH &&
       khObjsEqBool raw5 oH1 &&
       Nat.beq oH.length 484 &&
       Nat.beq oH1.length 1646 &&
       (khInternElimPair oH oH1).isSome &&
       (khBuildSTrieOrder 484).isSome &&
       checkLd (dH4.take 12000) (khEmptyElimLoopState 484 1646) stLd1) = true →
      checkLd (dH4.drop 12000) stLd1 st0 = true →
      checkFl 55 st0 st55 = true →
      checkFl 38 st55 st93 = true →
      checkFl 22 st93 st115 = true →
      checkFl 12 st115 st127 = true →
      checkFl 6 st127 st133 = true →
      checkFl 3 st133 st136 = true →
      checkFl 1 st136 st137 = true →
      checkFl 835 st137 stFin = true →
      (let svS := khBuildSurvMapV2 oH stFin.aliveSMask
       let svT := khBuildSurvMapV2 oH1 stFin.aliveTMask
       khNatTrieEqBool Nat.beq svS.1 sMapFast &&
       khNatTrieEqBool Nat.beq svT.1 tMapFast &&
       khDiffEqBool (khGetDiff T_next 3) (khMapPrevDiffV2 wf_p4.prevDiff svS.1) &&
       khObjsEqBool (khGetObjs T_next 4) svS.2 &&
       khObjsEqBool (khGetObjs T_next 5) svT.2 &&
       khCheckWfTailBool T_prev T_next hdr c win 5 wf_p5) = true →
      khDiffEqBool ((khGetDiff T_next 4).take 18730)
        (khExtractNewDHSliceV2 stFin.outPk sMapFast tMapFast (sOrd.take 242)) = true →
      khDiffEqBool ((khGetDiff T_next 4).drop 18730)
        (khExtractNewDHSliceV2 stFin.outPk sMapFast tMapFast (sOrd.drop 242)) = true →
      khComplexEqBool T_next (khFastStep5 T_prev (c, win)) = true := by
    intro hSpec T_prev T_next hdr c win rawM3 raw4 raw5 oH oH1 wf_init wf_p4 wf_p5 dH4
      intern sOrd stLd1 st0 st55 st93 st115 st127 st133 st136 st137 stFin sMapFast tMapFast finSM finTM
      checkLd checkFl hCLd hCFl
      hWfInitDef hIntDef hOrdDef hTm hWf5Def hSet5 hWfLo hAtt4
      g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
    rcases hSet5 with ⟨hHdr, hLkM3, hLk4, hLk5, hdH4_ne⟩
    rcases (Bool.and_eq_true _ _).mp g1 with ⟨g1_7, g_ld1⟩
    rcases (Bool.and_eq_true _ _).mp g1_7 with ⟨g1_6, g_ordS⟩
    rcases (Bool.and_eq_true _ _).mp g1_6 with ⟨g1_5, g_intS⟩
    rcases (Bool.and_eq_true _ _).mp g1_5 with ⟨g1_4, g_nT⟩
    rcases (Bool.and_eq_true _ _).mp g1_4 with ⟨g1_3, g_nS⟩
    rcases (Bool.and_eq_true _ _).mp g1_3 with ⟨g1_2, g_oH1⟩
    rcases (Bool.and_eq_true _ _).mp g1_2 with ⟨hSetupV2, g_oH⟩
    have hCurrEq : wf_p4.currObjs = oH := hSpec.1.2.2.2.2 _ _ g_oH
    have hRaw5Eq : raw5 = oH1 := hSpec.1.2.2.2.2 _ _ g_oH1
    have hnS : oH.length = 484 := Nat.beq_eq.mp g_nS
    have hnT : oH1.length = 1646 := Nat.beq_eq.mp g_nT
    have hInt : khInternElimPair oH oH1 = some intern := by
      rw [hIntDef]; exact h_isSome_getD _ _ g_intS
    rcases intern with ⟨cnt, mVec, idHVec, idH1Vec⟩
    have hOrd : khBuildSTrieOrder oH.length = some sOrd := by
      rw [hnS, hOrdDef]; exact h_isSome_getD _ _ g_ordS
    have h_opt_elim : ∀ (stExp : KhElimLoopState) (opt : Option KhElimLoopState),
        (match opt with | none => false | some st => khElimStateEqBool stExp st) = true →
        opt = some stExp := by
      intro stExp opt h; cases opt with | none => cases h | some st => exact congrArg some (hSpec.2.2.1.1 stExp st h).symm
    rw [hCLd] at g_ld1 g2
    rw [hCFl] at g3 g4 g5 g6 g7 g8 g9 g10
    have hLd1 := h_opt_elim stLd1 _ g_ld1
    have hLd2 := h_opt_elim st0 _ g2
    have hLoadAll : khLoadDHSlice oH.length oH1.length idHVec idH1Vec dH4 (khEmptyElimLoopState oH.length oH1.length) = some st0 := by
      rw [hnS, hnT, ← List.take_append_drop 12000 dH4,
          hSpec.2.2.1.2.1 484 1646 idHVec idH1Vec (dH4.take 12000) (dH4.drop 12000), hLd1]
      exact hLd2
    have hF1 := h_opt_elim st55 _ g3
    have hF2 := h_opt_elim st93 _ g4
    have hF3 := h_opt_elim st115 _ g5
    have hF4 := h_opt_elim st127 _ g6
    have hF5 := h_opt_elim st133 _ g7
    have hF6 := h_opt_elim st136 _ g8
    have hF7 := h_opt_elim st137 _ g9
    have hF8 := h_opt_elim stFin _ g10
    have hAdd : ∀ (fA fB : ℕ) (sA sB sC : KhElimLoopState),
        khRunElimFuelChunk 484 sOrd mVec idHVec idH1Vec fA sA = some sB →
        khRunElimFuelChunk 484 sOrd mVec idHVec idH1Vec fB sB = some sC →
        khRunElimFuelChunk 484 sOrd mVec idHVec idH1Vec (fA + fB) sA = some sC := by
      intro fA fB sA sB sC rA rB
      have hLaw := hSpec.2.2.1.2.2.1 oH oH1 cnt mVec idHVec idH1Vec sOrd fA fB sA hInt
      rw [hnS] at hLaw; rw [hLaw, rA]; exact rB
    have c2 := hAdd 55 38 _ _ _ hF1 hF2
    have c3 := hAdd 93 22 _ _ _ c2 hF3
    have c4 := hAdd 115 12 _ _ _ c3 hF4
    have c5 := hAdd 127 6 _ _ _ c4 hF5
    have c6 := hAdd 133 3 _ _ _ c5 hF6
    have c7 := hAdd 136 1 _ _ _ c6 hF7
    have c8 := hAdd 137 835 _ _ _ c7 hF8
    have hRunTot : khRunElimFuelChunk oH.length sOrd mVec idHVec idH1Vec (2 * min oH.length oH1.length + 4) st0 = some stFin := by
      rw [hnS, hnT]; exact c8
    have hLeS : oH.length ≤ 4096 := by rw [hnS]; decide
    have hLeT : oH1.length ≤ 4096 := by rw [hnT]; decide
    have hCore := hSpec.2.2.1.2.2.2 oH oH1 dH4 cnt mVec idHVec idH1Vec sOrd st0 stFin hLeS hLeT hInt hOrd hLoadAll hRunTot
    dsimp only at g11
    rcases (Bool.and_eq_true _ _).mp g11 with ⟨g_surv, hTail5⟩
    have hBridge := h_finish_v2_bridge hSpec oH oH1 sOrd stFin sMapFast tMapFast wf_p4 wf_p5 finTM
      (khGetDiff T_next 3) (khGetDiff T_next 4) (khGetObjs T_next 4) (khGetObjs T_next 5) 18730 242
      hTm hWf5Def g_surv g12 g13
    have hNE_objs : (oH.isEmpty || oH1.isEmpty) = false := by
      cases oH with | nil => cases hnS | cons _ _ => cases oH1 with | nil => cases hnT | cons _ _ => rfl
    have hWfStep : khWfStepFromDH wf_p4 dH4 raw5 = some (khGetDiff T_next 3, khGetObjs T_next 4, wf_p5) := by
      unfold khWfStepFromDH
      rw [hCurrEq, hRaw5Eq, hNE_objs]; dsimp only
      rw [h_rfEdgeL_tot dH4]; dsimp only
      rw [hdH4_ne, hCore]
      generalize khFinishElimCoreState oH oH1 sOrd stFin = coreOut at hBridge ⊢
      rcases coreOut with ⟨_, _, aliveTMask', sMap, _, newOH, newOH1, newDH⟩
      dsimp only at hBridge ⊢
      rw [hBridge]
    have hWf4 : KhWfChain T_prev T_next hdr c win false [4] wf_p4 wf_p5 :=
      ⟨raw4, raw5, khGetDiff T_next 3, khGetObjs T_next 4, wf_p5,
       hLk4, hLk5, ⟨dH4, hAtt4.symm, hWfStep⟩, rfl, rfl, rfl⟩
    have hWfAll := hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-3, -2, -1, 0, 1, 2, 3] [4] wf_init wf_p4 wf_p5 hWfLo hWf4
    rw [hWfInitDef] at hWfAll
    have hRng8 : (List.range 8).map (fun k => Int.add (-3) (Int.ofNat k)) = [-3, -2, -1, 0, 1, 2, 3] ++ [4] := rfl
    rw [← hRng8] at hWfAll
    exact hSpec.2.2.2.2.2 T_prev T_next hdr c win (-3) 8 rawM3 wf_p5 hHdr hSetupV2 hLkM3 hWfAll hTail5

  intro hSpec
  obtain ⟨hOb36, hDf36⟩ := h_mk9_props
    [11, 17, 33, 34, 49, 55, 61, 70, 86, 95, 102, 107] piccirilloTL5Step36DictWords
    piccirilloTL5Step36Objs_m3 piccirilloTL5Step36Diff_m3
    piccirilloTL5Step36Objs_m2 piccirilloTL5Step36Diff_m2
    piccirilloTL5Step36Objs_m1 piccirilloTL5Step36Diff_m1
    piccirilloTL5Step36Objs_p0 piccirilloTL5Step36Diff_p0
    piccirilloTL5Step36Objs_p1 piccirilloTL5Step36Diff_p1
    piccirilloTL5Step36Objs_p2 piccirilloTL5Step36Diff_p2
    piccirilloTL5Step36Objs_p3 piccirilloTL5Step36Diff_p3
    piccirilloTL5Step36Objs_p4 piccirilloTL5Step36Diff_p4 piccirilloTL5Step36Diff_p4V2
    piccirilloTL5Step36Objs_p5 piccirilloTL5Step36Diff_p5
    piccirilloTL5Step36 piccirilloTL5Step36V2 rfl rfl
  have hWfLoV2 := h_chain_transfer
    piccirilloTL5Step35 piccirilloTL5Step36 piccirilloTL5Step36V2
    piccirilloS36Hdr piccirilloS36Crs piccirilloS36Win [-3, -2, -1, 0, 1, 2, 3]
    hOb36 hDf36 (by decide) true piccirilloS36WfInit piccirilloWfStep36Deg_p4
    (piccirillo_s36_deg_m3_to_3 hSpec)
  exact h_master hSpec
    piccirilloTL5Step35 piccirilloTL5Step36V2 piccirilloS36Hdr
    piccirilloS36Crs piccirilloS36Win
    (piccirilloS36RawObjs (-3)) (piccirilloS36RawObjs 4) (piccirilloS36RawObjs 5)
    piccirilloS36V2_OH4 piccirilloS36V2_OH1_5
    piccirilloS36WfInit piccirilloWfStep36Deg_p4 piccirilloS36V2_WfP5
    piccirilloS36DH4 piccirilloS36V2_E4Intern piccirilloS36V2_E4STrieOrder
    piccirilloS36V2_StLd1 piccirilloS36V2_St0
    piccirilloS36V2_St55 piccirilloS36V2_St93 piccirilloS36V2_St115
    piccirilloS36V2_St127 piccirilloS36V2_St133 piccirilloS36V2_St136 piccirilloS36V2_St137 piccirilloS36V2_StFin
    piccirilloS36V2_SMapFast piccirilloS36V2_TMapFast
    piccirilloS36V2_FinAliveSMask piccirilloS36V2_FinAliveTMask
    piccirilloS36V2_CheckLoad piccirilloS36V2_CheckFuel
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    rfl rfl rfl
    (h_recon_tmask piccirilloS36V2_StFin 484 1646 137 piccirilloS36V2_FinAliveSMask piccirilloS36V2_FinAliveTMask (khGetDiff piccirilloTL5Step36V2 4) rfl)
    rfl
    (h_extract_setup piccirilloTL5Step35 piccirilloS36Hdr piccirilloS36DummyHdr piccirilloS36Crs piccirilloS36Win
      (piccirilloS36RawObjs (-3)) (piccirilloS36RawObjs 4) (piccirilloS36RawObjs 5) piccirilloS36DH4
      rfl rfl rfl rfl piccirillo_s36_header_and_setup)
    hWfLoV2
    (piccirillo_s36_deg_4_attach hSpec)
    hL01 hL02 hL03 hL04 hL05 hL06 hL07 hL08 hL09 hL10 hL11 hL12 hL13

