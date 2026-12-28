import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert055
import Submission.PiccirilloComputation.TL5Late.Cert089

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step37_wf_m4_to_2 : KhStepLocalitySpec →
    khBuildAttachHeader5 piccirilloTL5Step36V2 piccirilloStep37V2_C piccirilloStep37V2_Win =
      some piccirilloS37V2_Hdr ∧
    khCheckStepSetupBool piccirilloDecodedTL5 piccirilloS37V2_Hdr (-4) 8 = true ∧
    khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs piccirilloS37V2_Hdr) (-4) =
      some (piccirilloS37V2_RawObjs (-4)) ∧
    KhWfChain piccirilloTL5Step36V2 piccirilloDecodedTL5 piccirilloS37V2_Hdr
      piccirilloStep37V2_C piccirilloStep37V2_Win true
      [-4, -3, -2, -1, 0, 1, 2]
      piccirilloWfStep37V2_Init piccirilloWfStep37V2_p3 :=
by
  have _h_hash : piccirilloS37V2_S7a_HashOk = true := by decide +kernel
  have hL01 : piccirilloS37V2_S7a_Leaf01 = true := piccirillo_s37_v2_s7a_leaf_01
  have hL02 : piccirilloS37V2_S7a_Leaf02 = true := piccirillo_s37_v2_s7a_leaf_02
  have hL03 : piccirilloS37V2_S7a_Leaf03 = true := piccirillo_s37_v2_s7a_leaf_03
  have hL04 : piccirilloS37V2_S7a_Leaf04 = true := piccirillo_s37_v2_s7a_leaf_04
  have hL05 : piccirilloS37V2_S7a_Leaf05 = true := piccirillo_s37_v2_s7a_leaf_05
  have hL06 : piccirilloS37V2_S7a_Leaf06 = true := piccirillo_s37_v2_s7a_leaf_06
  have hL07 : piccirilloS37V2_S7a_Leaf07 = true := piccirillo_s37_v2_s7a_leaf_07
  have hL08 : piccirilloS37V2_S7a_Leaf08 = true := piccirillo_s37_v2_s7a_leaf_08
  have hL09 : piccirilloS37V2_S7a_Leaf09 = true := piccirillo_s37_v2_s7a_leaf_09
  have hL10 : piccirilloS37V2_S7a_Leaf10 = true := piccirillo_s37_v2_s7a_leaf_10
  have hL11 : piccirilloS37V2_S7a_Leaf11 = true := piccirillo_s37_v2_s7a_leaf_11
  have hL12 : piccirilloS37V2_S7a_Leaf12 = true := piccirillo_s37_v2_s7a_leaf_12
  have hL13 : piccirilloS37V2_S7a_Leaf13 = true := piccirillo_s37_v2_s7a_leaf_13
  have hL14 : piccirilloS37V2_S7a_Leaf14 = true := piccirillo_s37_v2_s7a_leaf_14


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


  have h_wf_eq_tmask : ∀ (wf : KhWfState) (ws : List ℕ) (tm : ℕ),
      wf = khDecodeWfState ws tm → wf.aliveTMask = some tm := by
    intro wf ws tm h; rw [h]; unfold khDecodeWfState; cases khDecodeWavefrontWords ws; rfl

  have h_master :
      ∀ (hSpec : KhStepLocalitySpec)
        (T_prev T_next : KhTangleComplex)
        (hdr emptyHdr : KhAttachHeader5) (c : Crossing) (win : Option (ℤ × ℤ))
        (o_m4 : List (KhMatching × ℤ))
        (wf_init wf_m1 wf_p0 wf_p1 wf_p2 wf_p3 : KhWfState)
        (tmOpt0 tmOpt1 tmOpt2 : Option ℕ)
        (att1_mid att2_mid : KhAttachSliceState)
        (dH0 dH1 dH2 : List ((ℕ × ℕ) × KhCobLinComb))
        (e0_75 e1_105 e2_95 e2_225 : KhElimLoopState),
      hdr = (khBuildAttachHeader5 T_prev c win).getD emptyHdr →
      o_m4 = (khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) (-4)).getD [] →
      wf_p0.aliveTMask = tmOpt0 →
      wf_p1.aliveTMask = tmOpt1 →
      wf_p2.aliveTMask = tmOpt2 →
      ((khBuildAttachHeader5 T_prev c win).isSome &&
       khCheckStepSetupBool T_next hdr (-4) 8 &&
       (khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) (-4)).isSome &&
       khCheckWfRangeBool T_prev T_next hdr c win true [-4, -3, -2] wf_init wf_m1) = true →
      khCheckWfRangeBool T_prev T_next hdr c win false [-1] wf_m1 wf_p0 = true →
      piccirilloS36M3To3_CheckAttach T_prev hdr c win 0 tmOpt0 dH0 = true →
      piccirilloS36M3To3_CheckLoadAndFuel hdr 0 wf_p0 dH0 75 e0_75 = true →
      piccirilloS36M3To3_CheckFuelFinish T_next hdr 0 wf_p0 75 389 e0_75 wf_p1 = true →
      piccirilloS36R2_CheckAttachPart1 T_prev hdr 1 600 att1_mid = true →
      piccirilloS36R2_CheckAttachPart2 T_prev hdr 1 600 tmOpt1 att1_mid dH1 = true →
      piccirilloS36M3To3_CheckLoadAndFuel hdr 1 wf_p1 dH1 105 e1_105 = true →
      piccirilloS36M3To3_CheckFuelFinish T_next hdr 1 wf_p1 105 603 e1_105 wf_p2 = true →
      piccirilloS36R2_CheckAttachPart1 T_prev hdr 2 3600 att2_mid = true →
      piccirilloS36R2_CheckAttachPart2 T_prev hdr 2 3600 tmOpt2 att2_mid dH2 = true →
      piccirilloS36M3To3_CheckLoadAndFuel hdr 2 wf_p2 dH2 95 e2_95 = true →
      piccirilloS36M3To3_CheckFuelStep hdr 2 wf_p2 130 e2_95 e2_225 = true →
      piccirilloS36M3To3_CheckFuelFinish T_next hdr 2 wf_p2 225 729 e2_225 wf_p3 = true →
      khBuildAttachHeader5 T_prev c win = some hdr ∧
      khCheckStepSetupBool T_next hdr (-4) 8 = true ∧
      khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) (-4) = some o_m4 ∧
      KhWfChain T_prev T_next hdr c win true [-4, -3, -2, -1, 0, 1, 2] wf_init wf_p3 := by
    intro hSpec T_prev T_next hdr emptyHdr c win o_m4
      wf_init wf_m1 wf_p0 wf_p1 wf_p2 wf_p3 tmOpt0 tmOpt1 tmOpt2
      att1_mid att2_mid dH0 dH1 dH2 e0_75 e1_105 e2_95 e2_225
      hHdrDef hOm4Def wt0 wt1 wt2
      g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14
    rcases (Bool.and_eq_true _ _).mp g1 with ⟨g1_abc, g1_rng⟩
    rcases (Bool.and_eq_true _ _).mp g1_abc with ⟨g1_ab, g1_lk⟩
    rcases (Bool.and_eq_true _ _).mp g1_ab with ⟨g1_hdr, g1_set⟩
    have hHdr : khBuildAttachHeader5 T_prev c win = some hdr := by
      rw [hHdrDef]; exact h_isSome_getD _ _ g1_hdr
    have hLkM4 : khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) (-4) = some o_m4 := by
      rw [hOm4Def]; exact h_isSome_getD _ _ g1_lk
    have h_range_to_chain :
        ∀ (isFirst : Bool) (hs : List ℤ) (wf_in wf_exp : KhWfState),
        khCheckWfRangeBool T_prev T_next hdr c win isFirst hs wf_in wf_exp = true →
        KhWfChain T_prev T_next hdr c win isFirst hs wf_in wf_exp := by
      intro isFirst hs wf_in wf_exp hOk
      unfold khCheckWfRangeBool at hOk
      cases hR : khStepWfRange T_prev T_next hdr c win isFirst hs wf_in with
      | none => rw [hR] at hOk; cases hOk
      | some wf_out =>
          rw [hR] at hOk; dsimp only at hOk
          rw [← hSpec.1.2.1 wf_exp wf_out hOk] at hR
          exact hSpec.2.2.2.1 T_prev T_next hdr c win isFirst hs wf_in wf_exp hR
    have h_core_to_wfStep :
        ∀ (wf_in : KhWfState) (dH : List ((ℕ × ℕ) × KhCobLinComb))
          (rawNext : List (KhMatching × ℤ)) (sOrd : List ℕ) (st_fin : KhElimLoopState),
        (wf_in.currObjs.isEmpty || rawNext.isEmpty) = false →
        dH.isEmpty = false →
        khFastElimCore5 wf_in.currObjs rawNext dH =
          some (khFinishElimCoreState wf_in.currObjs rawNext sOrd st_fin) →
        khWfStepFromDH wf_in dH rawNext =
          some (khFinishElimToWfStep wf_in rawNext sOrd st_fin) := by
      intro wf_in dH rawNext sOrd st_fin hNE hdH_ne hCore
      unfold khFinishElimToWfStep
      generalize khFinishElimCoreState wf_in.currObjs rawNext sOrd st_fin = res at hCore ⊢
      rcases res with ⟨_, _, aliveTMask', sMap, _, newOH, newOH1, newDH⟩
      unfold khWfStepFromDH
      rw [hNE]; dsimp only
      rw [h_rfEdgeL_tot dH]; dsimp only
      rw [hdH_ne, hCore]
    have h_elim_2chunk :
        ∀ (eh : ℤ) (f1 f2 : ℕ) (rawCurr : List (KhMatching × ℤ))
          (wf_in wf_out : KhWfState) (dH : List ((ℕ × ℕ) × KhCobLinComb)) (st1 : KhElimLoopState),
        khLookupSortedObjs hdr.sortedObjs eh = some rawCurr →
        dH = khEvalFilteredAttach T_prev hdr c win eh rawCurr.length wf_in.aliveTMask →
        piccirilloS36M3To3_CheckLoadAndFuel hdr eh wf_in dH f1 st1 = true →
        piccirilloS36M3To3_CheckFuelFinish T_next hdr eh wf_in f1 f2 st1 wf_out = true →
        KhWfChain T_prev T_next hdr c win false [eh] wf_in wf_out := by
      intro eh f1 f2 rawCurr wf_in wf_out dH st1 hCurr hdH hLF hFF
      unfold piccirilloS36M3To3_CheckLoadAndFuel at hLF
      unfold piccirilloS36M3To3_CheckFuelFinish at hFF
      cases hNext : khLookupSortedObjs hdr.sortedObjs (Int.add eh 1) with
      | none => rw [hNext] at hLF; cases hLF
      | some rawNext =>
          rw [hNext] at hLF hFF; dsimp only at hLF hFF
          rcases (Bool.and_eq_true _ _).mp hLF with ⟨hLF_a, hLF_m⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hLF_a, hLenT_b⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hLF_a, hLenS_b⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hNE_b, hdH_ne_b⟩
          have hNE := h_not_true _ hNE_b
          have hdH_ne := h_not_true _ hdH_ne_b
          have hLenS := Nat.ble_eq.mp hLenS_b
          have hLenT := Nat.ble_eq.mp hLenT_b
          rcases (Bool.and_eq_true _ _).mp hFF with ⟨hFuel_b, hFF_m⟩
          have hFuel := Nat.beq_eq.mp hFuel_b
          cases hInt : khInternElimPair wf_in.currObjs rawNext with
          | none => rw [hInt] at hLF_m; cases hLF_m
          | some quad =>
              rcases quad with ⟨cnt, mVec, idHVec, idH1Vec⟩
              cases hOrd : khBuildSTrieOrder wf_in.currObjs.length with
              | none => rw [hInt, hOrd] at hLF_m; cases hLF_m
              | some sOrd =>
                  rw [hInt, hOrd] at hLF_m hFF_m; dsimp only at hLF_m hFF_m
                  cases hLoad : khLoadDHSlice wf_in.currObjs.length rawNext.length idHVec idH1Vec dH
                      (khEmptyElimLoopState wf_in.currObjs.length rawNext.length) with
                  | none => rw [hLoad] at hLF_m; cases hLF_m
                  | some st0 =>
                      rw [hLoad] at hLF_m; dsimp only at hLF_m
                      cases hR1 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f1 st0 with
                      | none => rw [hR1] at hLF_m; cases hLF_m
                      | some st1_out =>
                          rw [hR1] at hLF_m; dsimp only at hLF_m
                          rw [← hSpec.2.2.1.1 st1 st1_out hLF_m] at hR1
                          cases hR2 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f2 st1 with
                          | none => rw [hR2] at hFF_m; cases hFF_m
                          | some st_fin =>
                              rw [hR2] at hFF_m; dsimp only at hFF_m
                              rcases hFin : khFinishElimToWfStep wf_in rawNext sOrd st_fin with ⟨finPrev, finObjs, wf_actual⟩
                              rw [hFin] at hFF_m; dsimp only at hFF_m
                              rcases (Bool.and_eq_true _ _).mp hFF_m with ⟨hDO_b, hWf_b⟩
                              rcases (Bool.and_eq_true _ _).mp hDO_b with ⟨hDiff_b, hObjs_b⟩
                              rw [← hSpec.1.2.1 wf_out wf_actual hWf_b] at hFin
                              have hRunTot : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec
                                  (2 * min wf_in.currObjs.length rawNext.length + 4) st0 = some st_fin := by
                                rw [← hFuel, hSpec.2.2.1.2.2.1 wf_in.currObjs rawNext cnt mVec idHVec idH1Vec sOrd f1 f2 st0 hInt, hR1]
                                exact hR2
                              have hCore := hSpec.2.2.1.2.2.2 wf_in.currObjs rawNext dH cnt mVec idHVec idH1Vec sOrd st0 st_fin
                                hLenS hLenT hInt hOrd hLoad hRunTot
                              have hStep : khWfStepFromDH wf_in dH rawNext = some (finPrev, finObjs, wf_out) := by
                                rw [h_core_to_wfStep wf_in dH rawNext sOrd st_fin hNE hdH_ne hCore, hFin]
                              exact ⟨rawCurr, rawNext, finPrev, finObjs, wf_out, hCurr, hNext, ⟨dH, hdH, hStep⟩,
                                hSpec.1.2.2.2.1 _ _ hDiff_b, hSpec.1.2.2.2.2 _ _ hObjs_b, rfl⟩
    have h_sliced_attach :
        ∀ (nh : ℤ) (kSplit : ℕ) (tmOpt : Option ℕ) (wf_in : KhWfState)
          (st_mid : KhAttachSliceState) (dH_exp : List ((ℕ × ℕ) × KhCobLinComb)),
        wf_in.aliveTMask = tmOpt →
        piccirilloS36R2_CheckAttachPart1 T_prev hdr nh kSplit st_mid = true →
        piccirilloS36R2_CheckAttachPart2 T_prev hdr nh kSplit tmOpt st_mid dH_exp = true →
        ∃ rawCurr,
          khLookupSortedObjs hdr.sortedObjs nh = some rawCurr ∧
          dH_exp = khEvalFilteredAttach T_prev hdr c win nh rawCurr.length wf_in.aliveTMask := by
      intro nh kSplit tmOpt wf_in st_mid dH_exp wt hA1 hA2
      unfold piccirilloS36R2_CheckAttachPart1 at hA1
      rcases (Bool.and_eq_true _ _).mp hA1 with ⟨hMids, hA1_m⟩
      cases hSt1 : khRunAttachStep1 T_prev hdr nh with
      | none => rw [hSt1] at hA1_m; cases hA1_m
      | some st1 =>
          rw [hSt1] at hA1_m; dsimp only at hA1_m
          cases hHf1 : khRunAttachHfSlice hdr nh ((khGetDiff T_prev (Int.sub nh hdr.h0)).take kSplit) st1 with
          | none => rw [hHf1] at hA1_m; cases hA1_m
          | some st_mid_out =>
              rw [hHf1] at hA1_m; dsimp only at hA1_m
              rw [← hSpec.2.1.1 st_mid st_mid_out hA1_m] at hHf1
              unfold piccirilloS36R2_CheckAttachPart2 at hA2
              cases hCurr : khLookupSortedObjs hdr.sortedObjs nh with
              | none => rw [hCurr] at hA2; cases hA2
              | some rawCurr =>
                  rw [hCurr] at hA2; dsimp only at hA2
                  cases hHf2 : khRunAttachHfSlice hdr nh ((khGetDiff T_prev (Int.sub nh hdr.h0)).drop kSplit) st_mid with
                  | none => rw [hHf2] at hA2; cases hA2
                  | some st2 =>
                      rw [hHf2] at hA2; dsimp only at hA2
                      cases hFin : khFinishAttachFromState hdr nh rawCurr.length tmOpt st2 with
                      | none => rw [hFin] at hA2; cases hA2
                      | some dH_out =>
                          rw [hFin] at hA2; dsimp only at hA2
                          rw [← hSpec.1.2.2.2.1 dH_exp dH_out hA2, ← wt] at hFin
                          have hHfFull : khRunAttachHfSlice hdr nh (khGetDiff T_prev (Int.sub nh hdr.h0)) st1 = some st2 := by
                            rw [← List.take_append_drop kSplit (khGetDiff T_prev (Int.sub nh hdr.h0)),
                                hSpec.2.1.2.1 hdr nh _ _ st1 hMids, hHf1]
                            exact hHf2
                          exact ⟨rawCurr, rfl,
                            (hSpec.2.1.2.2 T_prev hdr c win nh rawCurr.length wf_in.aliveTMask st1 st2 dH_exp
                              hMids hSt1 hHfFull hFin).symm⟩
    have h_elim_3chunk :
        ∀ (eh : ℤ) (f1 f2 f12 f3 : ℕ) (rawCurr : List (KhMatching × ℤ))
          (wf_in wf_out : KhWfState) (dH : List ((ℕ × ℕ) × KhCobLinComb)) (st1 st2 : KhElimLoopState),
        f1 + f2 = f12 →
        khLookupSortedObjs hdr.sortedObjs eh = some rawCurr →
        dH = khEvalFilteredAttach T_prev hdr c win eh rawCurr.length wf_in.aliveTMask →
        piccirilloS36M3To3_CheckLoadAndFuel hdr eh wf_in dH f1 st1 = true →
        piccirilloS36M3To3_CheckFuelStep hdr eh wf_in f2 st1 st2 = true →
        piccirilloS36M3To3_CheckFuelFinish T_next hdr eh wf_in f12 f3 st2 wf_out = true →
        KhWfChain T_prev T_next hdr c win false [eh] wf_in wf_out := by
      intro eh f1 f2 f12 f3 rawCurr wf_in wf_out dH st1 st2 hf12 hCurr hdH hLF hFS hFF
      unfold piccirilloS36M3To3_CheckLoadAndFuel at hLF
      unfold piccirilloS36M3To3_CheckFuelStep at hFS
      unfold piccirilloS36M3To3_CheckFuelFinish at hFF
      cases hNext : khLookupSortedObjs hdr.sortedObjs (Int.add eh 1) with
      | none => rw [hNext] at hLF; cases hLF
      | some rawNext =>
          rw [hNext] at hLF hFS hFF; dsimp only at hLF hFS hFF
          rcases (Bool.and_eq_true _ _).mp hLF with ⟨hLF_a, hLF_m⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hLF_a, hLenT_b⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hLF_a, hLenS_b⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hNE_b, hdH_ne_b⟩
          have hNE := h_not_true _ hNE_b
          have hdH_ne := h_not_true _ hdH_ne_b
          have hLenS := Nat.ble_eq.mp hLenS_b
          have hLenT := Nat.ble_eq.mp hLenT_b
          rcases (Bool.and_eq_true _ _).mp hFF with ⟨hFuel_b, hFF_m⟩
          have hFuel := Nat.beq_eq.mp hFuel_b
          cases hInt : khInternElimPair wf_in.currObjs rawNext with
          | none => rw [hInt] at hLF_m; cases hLF_m
          | some quad =>
              rcases quad with ⟨cnt, mVec, idHVec, idH1Vec⟩
              cases hOrd : khBuildSTrieOrder wf_in.currObjs.length with
              | none => rw [hInt, hOrd] at hLF_m; cases hLF_m
              | some sOrd =>
                  rw [hInt, hOrd] at hLF_m hFS hFF_m; dsimp only at hLF_m hFS hFF_m
                  cases hLoad : khLoadDHSlice wf_in.currObjs.length rawNext.length idHVec idH1Vec dH
                      (khEmptyElimLoopState wf_in.currObjs.length rawNext.length) with
                  | none => rw [hLoad] at hLF_m; cases hLF_m
                  | some st0 =>
                      rw [hLoad] at hLF_m; dsimp only at hLF_m
                      cases hR1 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f1 st0 with
                      | none => rw [hR1] at hLF_m; cases hLF_m
                      | some st1_out =>
                          rw [hR1] at hLF_m; dsimp only at hLF_m
                          rw [← hSpec.2.2.1.1 st1 st1_out hLF_m] at hR1
                          cases hR2 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f2 st1 with
                          | none => rw [hR2] at hFS; cases hFS
                          | some st2_out =>
                              rw [hR2] at hFS; dsimp only at hFS
                              rw [← hSpec.2.2.1.1 st2 st2_out hFS] at hR2
                              cases hR3 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f3 st2 with
                              | none => rw [hR3] at hFF_m; cases hFF_m
                              | some st_fin =>
                                  rw [hR3] at hFF_m; dsimp only at hFF_m
                                  rcases hFin : khFinishElimToWfStep wf_in rawNext sOrd st_fin with ⟨finPrev, finObjs, wf_actual⟩
                                  rw [hFin] at hFF_m; dsimp only at hFF_m
                                  rcases (Bool.and_eq_true _ _).mp hFF_m with ⟨hDO_b, hWf_b⟩
                                  rcases (Bool.and_eq_true _ _).mp hDO_b with ⟨hDiff_b, hObjs_b⟩
                                  rw [← hSpec.1.2.1 wf_out wf_actual hWf_b] at hFin
                                  have hR12 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f12 st0 = some st2 := by
                                    rw [← hf12, hSpec.2.2.1.2.2.1 wf_in.currObjs rawNext cnt mVec idHVec idH1Vec sOrd f1 f2 st0 hInt, hR1]
                                    exact hR2
                                  have hRunTot : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec
                                      (2 * min wf_in.currObjs.length rawNext.length + 4) st0 = some st_fin := by
                                    rw [← hFuel, hSpec.2.2.1.2.2.1 wf_in.currObjs rawNext cnt mVec idHVec idH1Vec sOrd f12 f3 st0 hInt, hR12]
                                    exact hR3
                                  have hCore := hSpec.2.2.1.2.2.2 wf_in.currObjs rawNext dH cnt mVec idHVec idH1Vec sOrd st0 st_fin
                                    hLenS hLenT hInt hOrd hLoad hRunTot
                                  have hStep : khWfStepFromDH wf_in dH rawNext = some (finPrev, finObjs, wf_out) := by
                                    rw [h_core_to_wfStep wf_in dH rawNext sOrd st_fin hNE hdH_ne hCore, hFin]
                                  exact ⟨rawCurr, rawNext, finPrev, finObjs, wf_out, hCurr, hNext, ⟨dH, hdH, hStep⟩,
                                    hSpec.1.2.2.2.1 _ _ hDiff_b, hSpec.1.2.2.2.2 _ _ hObjs_b, rfl⟩
    
    have hAtt0 : ∃ raw0, khLookupSortedObjs hdr.sortedObjs 0 = some raw0 ∧
        dH0 = khEvalFilteredAttach T_prev hdr c win 0 raw0.length wf_p0.aliveTMask := by
      unfold piccirilloS36M3To3_CheckAttach at g3
      cases hC0 : khLookupSortedObjs hdr.sortedObjs 0 with
      | none => rw [hC0] at g3; cases g3
      | some raw0 =>
          rw [hC0] at g3; dsimp only at g3
          exact ⟨raw0, rfl, by rw [wt0]; exact hSpec.1.2.2.2.1 _ _ g3⟩
    obtain ⟨raw0, hC0, hdH0⟩ := hAtt0
    obtain ⟨raw1, hC1, hdH1⟩ := h_sliced_attach 1 600 tmOpt1 wf_p1 att1_mid dH1 wt1 g6 g7
    obtain ⟨raw2, hC2, hdH2⟩ := h_sliced_attach 2 3600 tmOpt2 wf_p2 att2_mid dH2 wt2 g10 g11
    have cm4_m2 := h_range_to_chain true [-4, -3, -2] wf_init wf_m1 g1_rng
    have cm1 := h_range_to_chain false [-1] wf_m1 wf_p0 g2
    have c0 := h_elim_2chunk 0 75 389 raw0 wf_p0 wf_p1 dH0 e0_75 hC0 hdH0 g4 g5
    have c1 := h_elim_2chunk 1 105 603 raw1 wf_p1 wf_p2 dH1 e1_105 hC1 hdH1 g8 g9
    have c2 := h_elim_3chunk 2 95 130 225 729 raw2 wf_p2 wf_p3 dH2 e2_95 e2_225 rfl hC2 hdH2 g12 g13 g14
    have ca := hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-4, -3, -2] [-1] wf_init wf_m1 wf_p0 cm4_m2 cm1
    have cb := hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-4, -3, -2, -1] [0] wf_init wf_p0 wf_p1 ca c0
    have cc := hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-4, -3, -2, -1, 0] [1] wf_init wf_p1 wf_p2 cb c1
    have cd := hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-4, -3, -2, -1, 0, 1] [2] wf_init wf_p2 wf_p3 cc c2
    exact ⟨hHdr, g1_set, hLkM4, cd⟩

  intro hSpec
  exact h_master hSpec
    piccirilloTL5Step36V2 piccirilloDecodedTL5
    piccirilloS37V2_Hdr piccirilloS37V2_EmptyHdr piccirilloStep37V2_C piccirilloStep37V2_Win
    (piccirilloS37V2_RawObjs (-4))
    piccirilloWfStep37V2_Init piccirilloWfStep37V2_m1 piccirilloWfStep37V2_p0
    piccirilloWfStep37V2_p1 piccirilloWfStep37V2_p2 piccirilloWfStep37V2_p3
    (some piccirilloWfStep37V2_p0AliveTMask)
    (some piccirilloWfStep37V2_p1AliveTMask)
    (some piccirilloWfStep37V2_p2AliveTMask)
    piccirilloS37V2_H1AttMid piccirilloS37V2_H2AttMid
    piccirilloS37V2_DH0 piccirilloS37V2_DH1 piccirilloS37V2_DH2
    piccirilloS37V2_E0St75 piccirilloS37V2_E1St105 piccirilloS37V2_E2St95 piccirilloS37V2_E2St225
    rfl rfl
    (h_wf_eq_tmask piccirilloWfStep37V2_p0 piccirilloWfStep37V2_p0Words piccirilloWfStep37V2_p0AliveTMask rfl)
    (h_wf_eq_tmask piccirilloWfStep37V2_p1 piccirilloWfStep37V2_p1Words piccirilloWfStep37V2_p1AliveTMask rfl)
    (h_wf_eq_tmask piccirilloWfStep37V2_p2 piccirilloWfStep37V2_p2Words piccirilloWfStep37V2_p2AliveTMask rfl)
    hL01 hL02 hL03 hL04 hL05 hL06 hL07 hL08 hL09 hL10 hL11 hL12 hL13 hL14

