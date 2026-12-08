import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert011
import Submission.PiccirilloComputation.TL5Late.Cert038

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s35_leaf_15_tail : piccirilloS35_Leaf15 = true :=
by
  decide +kernel


theorem piccirillo_tl5_step_35 : KhStepLocalitySpec →
    khComplexEqBool piccirilloTL5Step35
      (khFastStep5 piccirilloTL5Step34 ((101, 35, 102, 34, true), some (-12, 6))) = true :=
by
  intro hSpec
  have h_master : ∀ (T_prev T_next : KhTangleComplex) (c c0 : Crossing) (win win0 : Option (ℤ × ℤ))
      (wf2 wf3 wf4 wf5 : KhWfState)
      (tmask3 tmask4 tmask5 : ℕ)
      (dH3 dH4 dH5 : List ((ℕ × ℕ) × KhCobLinComb))
      (stAttMid : KhAttachSliceState)
      (oH5 oH1_6 : List (KhMatching × ℤ))
      (st4_70 st5_0 st5_66 st5_108 st5_130 st5_144 : KhElimLoopState),
      c = c0 →
      win = win0 →
      wf3.aliveTMask = some tmask3 →
      wf4.aliveTMask = some tmask4 →
      wf5.aliveTMask = some tmask5 →
      piccirilloS35_CheckSetupAndLow T_prev T_next c win wf2 = true →
      piccirilloS35_CheckSingleWf T_prev T_next c win 2 wf2 wf3 = true →
      piccirilloS35_CheckAttachDeg T_prev c win 3 tmask3 dH3 = true →
      piccirilloS35_CheckElimDirect T_prev T_next c win 3 wf3 dH3 wf4 = true →
      piccirilloS35_CheckAttachDeg T_prev c win 4 tmask4 dH4 = true →
      piccirilloS35_CheckElim4A T_prev c win wf4 dH4 70 st4_70 = true →
      piccirilloS35_CheckElim4B T_prev T_next c win wf4 70 656 st4_70 wf5 = true →
      piccirilloS35_CheckAttach5A T_prev c win 4343 stAttMid = true →
      piccirilloS35_CheckAttach5B T_prev c win 4343 tmask5 stAttMid dH5 = true →
      piccirilloS35_CheckLoad5 T_prev c win wf5 oH5 oH1_6 dH5 st5_0 = true →
      piccirilloS35_CheckFuelStep oH5 oH1_6 66 st5_0 st5_66 = true →
      piccirilloS35_CheckFuelStep oH5 oH1_6 42 st5_66 st5_108 = true →
      piccirilloS35_CheckFuelStep oH5 oH1_6 22 st5_108 st5_130 = true →
      piccirilloS35_CheckFuelStep oH5 oH1_6 14 st5_130 st5_144 = true →
      piccirilloS35_CheckFinishAndTail T_prev T_next c win wf5 oH5 oH1_6 144 716 st5_144 = true →
      khComplexEqBool T_next (khFastStep5 T_prev (c0, win0)) = true := by
    intro T_prev T_next c c0 win win0 wf2 wf3 wf4 wf5 tmask3 tmask4 tmask5 dH3 dH4 dH5 stAttMid
      oH5 oH1_6 st4_70 st5_0 st5_66 st5_108 st5_130 st5_144 hc hw wt3 wt4 wt5
      L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15
    have h_not_true : ∀ b : Bool, (!b) = true → b = false := by
      intro b h
      rw [Bool.not_eq_true'] at h
      exact h
    have h_mids_of_setup : ∀ (Tn : KhTangleComplex) (hdr : KhAttachHeader5) (h₀ : ℤ) (m : ℕ),
        khCheckStepSetupBool Tn hdr h₀ m = true → khCheckHdrMidsBool hdr = true := by
      intro Tn hdr h₀ m h
      unfold khCheckStepSetupBool at h
      cases hm : khCheckHdrMidsBool hdr
      · rw [hm] at h
        simp only [Bool.and_false, Bool.false_and] at h
        cases h
      · rfl
    have h_wfRange_to_chain : ∀ (Tp Tn : KhTangleComplex) (hdr : KhAttachHeader5)
        (cr : Crossing) (wn : Option (ℤ × ℤ)) (isFirst : Bool) (hs : List ℤ) (wf_in wf_exp : KhWfState),
        khCheckWfRangeBool Tp Tn hdr cr wn isFirst hs wf_in wf_exp = true →
        KhWfChain Tp Tn hdr cr wn isFirst hs wf_in wf_exp := by
      intro Tp Tn hdr cr wn isFirst hs wf_in wf_exp h
      unfold khCheckWfRangeBool at h
      cases hStep : khStepWfRange Tp Tn hdr cr wn isFirst hs wf_in with
      | none => rw [hStep] at h; cases h
      | some wf_out =>
          rw [hStep] at h
          dsimp only at h
          rw [hSpec.1.2.1 wf_exp wf_out h]
          exact hSpec.2.2.2.1 Tp Tn hdr cr wn isFirst hs wf_in wf_out hStep
    have h_mk_single_chain : ∀ (Tp Tn : KhTangleComplex) (hdr : KhAttachHeader5)
        (cr : Crossing) (wn : Option (ℤ × ℤ)) (eh : ℤ)
        (rawCurr rawNext : List (KhMatching × ℤ))
        (dH finPrev : List ((ℕ × ℕ) × KhCobLinComb))
        (finObjs : List (KhMatching × ℤ))
        (wf_in wf_out : KhWfState),
        khLookupSortedObjs hdr.sortedObjs eh = some rawCurr →
        khLookupSortedObjs hdr.sortedObjs (Int.add eh 1) = some rawNext →
        dH = khEvalFilteredAttach Tp hdr cr wn eh rawCurr.length wf_in.aliveTMask →
        khWfStepFromDH wf_in dH rawNext = some (finPrev, finObjs, wf_out) →
        khGetDiff Tn (Int.sub eh 1) = finPrev →
        khGetObjs Tn eh = finObjs →
        KhWfChain Tp Tn hdr cr wn false [eh] wf_in wf_out := by
      intro Tp Tn hdr cr wn eh rawCurr rawNext dH finPrev finObjs wf_in wf_out
        hCurr hNext hdH hStep hDiff hObjs
      exact ⟨rawCurr, rawNext, finPrev, finObjs, wf_out, hCurr, hNext, ⟨dH, hdH, hStep⟩, hDiff, hObjs, rfl⟩
    have h_core_to_wfStep : ∀ (wf : KhWfState)
        (dH_in dH : List ((ℕ × ℕ) × KhCobLinComb))
        (rawNext : List (KhMatching × ℤ)) (sOrd : List ℕ) (st_fin : KhElimLoopState),
        (wf.currObjs.isEmpty || rawNext.isEmpty) = false →
        khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)) dH_in = some dH →
        dH.isEmpty = false →
        khFastElimCore5 wf.currObjs rawNext dH = some (khFinishElimCoreState wf.currObjs rawNext sOrd st_fin) →
        khWfStepFromDH wf dH_in rawNext = some (khFinishElimToWfStep wf rawNext sOrd st_fin) := by
      intro wf dH_in dH rawNext sOrd st_fin hNE hReify hdHNE hCore
      unfold khWfStepFromDH khFinishElimToWfStep
      rw [hNE]
      dsimp only
      rw [hReify]
      dsimp only
      rw [hdHNE]
      dsimp only
      rw [hCore]
    have h_unpack_att_deg : ∀ (Tp : KhTangleComplex) (hdr : KhAttachHeader5)
        (cr : Crossing) (wn : Option (ℤ × ℤ)) (eh : ℤ)
        (wf_in : KhWfState) (tm : ℕ) (dH_exp : List ((ℕ × ℕ) × KhCobLinComb)),
        khBuildAttachHeader5 Tp cr wn = some hdr →
        wf_in.aliveTMask = some tm →
        piccirilloS35_CheckAttachDeg Tp cr wn eh tm dH_exp = true →
        ∃ rawCurr,
          khLookupSortedObjs hdr.sortedObjs eh = some rawCurr ∧
          dH_exp = khEvalFilteredAttach Tp hdr cr wn eh rawCurr.length wf_in.aliveTMask := by
      intro Tp hdr cr wn eh wf_in tm dH_exp hHdr htm hAtt
      unfold piccirilloS35_CheckAttachDeg at hAtt
      rw [hHdr] at hAtt
      dsimp only at hAtt
      cases hCurr : khLookupSortedObjs hdr.sortedObjs eh with
      | none => rw [hCurr] at hAtt; cases hAtt
      | some rawCurr =>
          rw [hCurr] at hAtt
          dsimp only at hAtt
          rw [← htm] at hAtt
          exact ⟨rawCurr, rfl, hSpec.1.2.2.2.1 _ _ hAtt⟩
    have h_fuel_step : ∀ (oH oH1 : List (KhMatching × ℤ))
        (cnt : ℕ) (mVec : KhVec256 KhMatching) (idH idH1 : KhVec4096 (ℕ × ℤ)) (sOrd : List ℕ)
        (fuel : ℕ) (st_in st_exp : KhElimLoopState),
        khInternElimPair oH oH1 = some (cnt, mVec, idH, idH1) →
        khBuildSTrieOrder oH.length = some sOrd →
        piccirilloS35_CheckFuelStep oH oH1 fuel st_in st_exp = true →
        khRunElimFuelChunk oH.length sOrd mVec idH idH1 fuel st_in = some st_exp := by
      intro oH oH1 cnt mVec idH idH1 sOrd fuel st_in st_exp hInt hOrd hChk
      unfold piccirilloS35_CheckFuelStep at hChk
      rw [hInt, hOrd] at hChk
      dsimp only at hChk
      cases hRun : khRunElimFuelChunk oH.length sOrd mVec idH idH1 fuel st_in with
      | none => rw [hRun] at hChk; cases hChk
      | some st_out =>
          rw [hRun] at hChk
          dsimp only at hChk
          rw [hSpec.2.2.1.1 st_exp st_out hChk]
    cases hHdr : khBuildAttachHeader5 T_prev c win with
    | none =>
        unfold piccirilloS35_CheckSetupAndLow at L1
        rw [hHdr] at L1
        cases L1
    | some hdr =>
        unfold piccirilloS35_CheckSetupAndLow at L1
        rw [hHdr] at L1
        dsimp only at L1
        rw [Bool.and_eq_true] at L1
        rcases L1 with ⟨hSetup, hLowMatch⟩
        have hMids : khCheckHdrMidsBool hdr = true := h_mids_of_setup T_next hdr (-2) 8 hSetup
        cases hO0 : khLookupSortedObjs hdr.sortedObjs (-2) with
        | none => rw [hO0] at hLowMatch; cases hLowMatch
        | some o₀ =>
            rw [hO0] at hLowMatch
            dsimp only at hLowMatch
            have hChain_m2_1 : KhWfChain T_prev T_next hdr c win true [-2, -1, 0, 1]
                { prevDiff := [], currObjs := o₀, aliveTMask := none } wf2 :=
              h_wfRange_to_chain T_prev T_next hdr c win true [-2, -1, 0, 1] _ wf2 hLowMatch
            unfold piccirilloS35_CheckSingleWf at L2
            rw [hHdr] at L2
            dsimp only at L2
            have hChain_2 : KhWfChain T_prev T_next hdr c win false [2] wf2 wf3 :=
              h_wfRange_to_chain T_prev T_next hdr c win false [2] wf2 wf3 L2
            obtain ⟨rawCurr3, hCurr3, hdH3⟩ :=
              h_unpack_att_deg T_prev hdr c win 3 wf3 tmask3 dH3 hHdr wt3 L3
            unfold piccirilloS35_CheckElimDirect at L4
            rw [hHdr] at L4
            dsimp only at L4
            cases hNext4 : khLookupSortedObjs hdr.sortedObjs (Int.add 3 1) with
            | none => rw [hNext4] at L4; cases L4
            | some rawNext4 =>
                rw [hNext4] at L4
                dsimp only at L4
                cases hStep3 : khWfStepFromDH wf3 dH3 rawNext4 with
                | none => rw [hStep3] at L4; cases L4
                | some res3 =>
                    rw [hStep3] at L4
                    rcases res3 with ⟨finPrev3, finObjs3, wf4_out⟩
                    dsimp only at L4
                    rw [Bool.and_eq_true, Bool.and_eq_true] at L4
                    rcases L4 with ⟨⟨hDiff3, hObjs3⟩, hWf4⟩
                    rw [← hSpec.1.2.1 wf4 wf4_out hWf4] at hStep3
                    have hChain_3 : KhWfChain T_prev T_next hdr c win false [3] wf3 wf4 :=
                      h_mk_single_chain T_prev T_next hdr c win 3 rawCurr3 rawNext4 dH3 finPrev3 finObjs3 wf3 wf4
                        hCurr3 hNext4 hdH3 hStep3 (hSpec.1.2.2.2.1 _ _ hDiff3) (hSpec.1.2.2.2.2 _ _ hObjs3)
                    obtain ⟨rawCurr4, hCurr4, hdH4⟩ :=
                      h_unpack_att_deg T_prev hdr c win 4 wf4 tmask4 dH4 hHdr wt4 L5
                    unfold piccirilloS35_CheckElim4A at L6
                    rw [hHdr] at L6
                    dsimp only at L6
                    cases hNext5 : khLookupSortedObjs hdr.sortedObjs 5 with
                    | none => rw [hNext5] at L6; cases L6
                    | some rawNext5 =>
                        rw [hNext5] at L6
                        dsimp only at L6
                        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at L6
                        rcases L6 with ⟨⟨⟨hNE4_b, hLen4_0_b⟩, hLen4_1_b⟩, L6_rest⟩
                        have hNE4 : (wf4.currObjs.isEmpty || rawNext5.isEmpty) = false :=
                          h_not_true _ hNE4_b
                        have hLen4_0 : wf4.currObjs.length ≤ 4096 := Nat.ble_eq.mp hLen4_0_b
                        have hLen4_1 : rawNext5.length ≤ 4096 := Nat.ble_eq.mp hLen4_1_b
                        cases hReify4 : khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)) dH4 with
                        | none => rw [hReify4] at L6_rest; cases L6_rest
                        | some dH4_r =>
                            rw [hReify4] at L6_rest
                            dsimp only at L6_rest
                            rw [Bool.and_eq_true] at L6_rest
                            rcases L6_rest with ⟨hdH4NE_b, L6_elim⟩
                            have hdH4NE : dH4_r.isEmpty = false := h_not_true _ hdH4NE_b
                            cases hInt4 : khInternElimPair wf4.currObjs rawNext5 with
                            | none => rw [hInt4] at L6_elim; cases L6_elim
                            | some quad4 =>
                                rcases quad4 with ⟨cnt4, mVec4, idH4, idH1_4⟩
                                cases hOrd4 : khBuildSTrieOrder wf4.currObjs.length with
                                | none => rw [hInt4, hOrd4] at L6_elim; cases L6_elim
                                | some sOrd4 =>
                                    rw [hInt4, hOrd4] at L6_elim
                                    dsimp only at L6_elim
                                    cases hLoad4 : khLoadDHSlice wf4.currObjs.length rawNext5.length idH4 idH1_4 dH4_r
                                        (khEmptyElimLoopState wf4.currObjs.length rawNext5.length) with
                                    | none => rw [hLoad4] at L6_elim; cases L6_elim
                                    | some st4_0 =>
                                        rw [hLoad4] at L6_elim
                                        dsimp only at L6_elim
                                        cases hRun4_1 : khRunElimFuelChunk wf4.currObjs.length sOrd4 mVec4 idH4 idH1_4 70 st4_0 with
                                        | none => rw [hRun4_1] at L6_elim; cases L6_elim
                                        | some st4_mid_out =>
                                            rw [hRun4_1] at L6_elim
                                            dsimp only at L6_elim
                                            rw [← hSpec.2.2.1.1 st4_70 st4_mid_out L6_elim] at hRun4_1
                                            unfold piccirilloS35_CheckElim4B at L7
                                            rw [hHdr] at L7
                                            dsimp only at L7
                                            rw [hNext5] at L7
                                            dsimp only at L7
                                            rw [Bool.and_eq_true] at L7
                                            rcases L7 with ⟨hFuel4_b, L7_rest⟩
                                            have hFuel4 : 70 + 656 = 2 * min wf4.currObjs.length rawNext5.length + 4 :=
                                              Nat.beq_eq.mp hFuel4_b
                                            rw [hInt4, hOrd4] at L7_rest
                                            dsimp only at L7_rest
                                            cases hRun4_2 : khRunElimFuelChunk wf4.currObjs.length sOrd4 mVec4 idH4 idH1_4 656 st4_70 with
                                            | none => rw [hRun4_2] at L7_rest; cases L7_rest
                                            | some st4_fin =>
                                                rw [hRun4_2] at L7_rest
                                                dsimp only at L7_rest
                                                rcases hFinStep4 : khFinishElimToWfStep wf4 rawNext5 sOrd4 st4_fin with
                                                  ⟨finPrev4, finObjs4, wf5_out⟩
                                                rw [hFinStep4] at L7_rest
                                                dsimp only at L7_rest
                                                rw [Bool.and_eq_true, Bool.and_eq_true] at L7_rest
                                                rcases L7_rest with ⟨⟨hDiff4, hObjs4⟩, hWf5⟩
                                                rw [← hSpec.1.2.1 wf5 wf5_out hWf5] at hFinStep4
                                                have hRun4_tot : khRunElimFuelChunk wf4.currObjs.length sOrd4 mVec4 idH4 idH1_4
                                                    (2 * min wf4.currObjs.length rawNext5.length + 4) st4_0 = some st4_fin := by
                                                  rw [← hFuel4,
                                                      hSpec.2.2.1.2.2.1 wf4.currObjs rawNext5 cnt4 mVec4 idH4 idH1_4 sOrd4 70 656 st4_0 hInt4,
                                                      hRun4_1]
                                                  exact hRun4_2
                                                have hCore4 := hSpec.2.2.1.2.2.2 wf4.currObjs rawNext5 dH4_r
                                                  cnt4 mVec4 idH4 idH1_4 sOrd4 st4_0 st4_fin
                                                  hLen4_0 hLen4_1 hInt4 hOrd4 hLoad4 hRun4_tot
                                                have hStep4 : khWfStepFromDH wf4 dH4 rawNext5 = some (finPrev4, finObjs4, wf5) := by
                                                  rw [h_core_to_wfStep wf4 dH4 dH4_r rawNext5 sOrd4 st4_fin hNE4 hReify4 hdH4NE hCore4,
                                                      hFinStep4]
                                                have hChain_4 : KhWfChain T_prev T_next hdr c win false [4] wf4 wf5 :=
                                                  h_mk_single_chain T_prev T_next hdr c win 4 rawCurr4 rawNext5 dH4 finPrev4 finObjs4 wf4 wf5
                                                    hCurr4 hNext5 hdH4 hStep4 (hSpec.1.2.2.2.1 _ _ hDiff4) (hSpec.1.2.2.2.2 _ _ hObjs4)
                                                unfold piccirilloS35_CheckAttach5A at L8
                                                rw [hHdr] at L8
                                                dsimp only at L8
                                                cases hAttStep1 : khRunAttachStep1 T_prev hdr 5 with
                                                | none => rw [hAttStep1] at L8; cases L8
                                                | some stAtt1 =>
                                                    rw [hAttStep1] at L8
                                                    dsimp only at L8
                                                    cases hAttHf1 : khRunAttachHfSlice hdr 5 ((khGetDiff T_prev (Int.sub 5 hdr.h0)).take 4343) stAtt1 with
                                                    | none => rw [hAttHf1] at L8; cases L8
                                                    | some stAttMid_out =>
                                                        rw [hAttHf1] at L8
                                                        dsimp only at L8
                                                        rw [← hSpec.2.1.1 stAttMid stAttMid_out L8] at hAttHf1
                                                        unfold piccirilloS35_CheckAttach5B at L9
                                                        rw [hHdr] at L9
                                                        dsimp only at L9
                                                        cases hCurr5 : khLookupSortedObjs hdr.sortedObjs 5 with
                                                        | none => rw [hCurr5] at L9; cases L9
                                                        | some rawCurr5 =>
                                                            rw [hCurr5] at L9
                                                            dsimp only at L9
                                                            cases hAttHf2 : khRunAttachHfSlice hdr 5 ((khGetDiff T_prev (Int.sub 5 hdr.h0)).drop 4343) stAttMid with
                                                            | none => rw [hAttHf2] at L9; cases L9
                                                            | some stAtt2 =>
                                                                rw [hAttHf2] at L9
                                                                dsimp only at L9
                                                                cases hAttFin : khFinishAttachFromState hdr 5 rawCurr5.length (some tmask5) stAtt2 with
                                                                | none => rw [hAttFin] at L9; cases L9
                                                                | some dH5_out =>
                                                                    rw [hAttFin] at L9
                                                                    dsimp only at L9
                                                                    rw [← hSpec.1.2.2.2.1 dH5 dH5_out L9] at hAttFin
                                                                    have hAttHfAll : khRunAttachHfSlice hdr 5 (khGetDiff T_prev (Int.sub 5 hdr.h0)) stAtt1 = some stAtt2 := by
                                                                      rw [← List.take_append_drop 4343 (khGetDiff T_prev (Int.sub 5 hdr.h0)),
                                                                          hSpec.2.1.2.1 hdr 5 _ _ stAtt1 hMids,
                                                                          hAttHf1]
                                                                      exact hAttHf2
                                                                    have hdH5 : dH5 = khEvalFilteredAttach T_prev hdr c win 5 rawCurr5.length wf5.aliveTMask := by
                                                                      rw [wt5]
                                                                      exact (hSpec.2.1.2.2 T_prev hdr c win 5 rawCurr5.length (some tmask5)
                                                                        stAtt1 stAtt2 dH5 hMids hAttStep1 hAttHfAll hAttFin).symm
                                                                    unfold piccirilloS35_CheckLoad5 at L10
                                                                    rw [hHdr] at L10
                                                                    dsimp only at L10
                                                                    cases hNext6 : khLookupSortedObjs hdr.sortedObjs 6 with
                                                                    | none => rw [hNext6] at L10; cases L10
                                                                    | some rawNext6 =>
                                                                        rw [hNext6] at L10
                                                                        dsimp only at L10
                                                                        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                                                                            Bool.and_eq_true, Bool.and_eq_true] at L10
                                                                        rcases L10 with ⟨⟨⟨⟨⟨hOH5_b, hOH1_6_b⟩, hNE5_b⟩, hLen5_0_b⟩, hLen5_1_b⟩, L10_rest⟩
                                                                        have h_oh5 : oH5 = wf5.currObjs := hSpec.1.2.2.2.2 _ _ hOH5_b
                                                                        have h_oh1_6 : oH1_6 = rawNext6 := hSpec.1.2.2.2.2 _ _ hOH1_6_b
                                                                        have hNE5 : (oH5.isEmpty || oH1_6.isEmpty) = false :=
                                                                          h_not_true _ hNE5_b
                                                                        have hLen5_0 : oH5.length ≤ 4096 := Nat.ble_eq.mp hLen5_0_b
                                                                        have hLen5_1 : oH1_6.length ≤ 4096 := Nat.ble_eq.mp hLen5_1_b
                                                                        cases hReify5 : khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)) dH5 with
                                                                        | none => rw [hReify5] at L10_rest; cases L10_rest
                                                                        | some dH5_r =>
                                                                            rw [hReify5] at L10_rest
                                                                            dsimp only at L10_rest
                                                                            rw [Bool.and_eq_true] at L10_rest
                                                                            rcases L10_rest with ⟨hdH5NE_b, L10_load⟩
                                                                            have hdH5NE : dH5_r.isEmpty = false := h_not_true _ hdH5NE_b
                                                                            cases hInt5 : khInternElimPair oH5 oH1_6 with
                                                                            | none => rw [hInt5] at L10_load; cases L10_load
                                                                            | some quad5 =>
                                                                                rcases quad5 with ⟨cnt5, mVec5, idH5, idH1_5⟩
                                                                                cases hOrd5 : khBuildSTrieOrder oH5.length with
                                                                                | none => rw [hInt5, hOrd5] at L10_load; cases L10_load
                                                                                | some sOrd5 =>
                                                                                    rw [hInt5, hOrd5] at L10_load
                                                                                    dsimp only at L10_load
                                                                                    cases hLoad5 : khLoadDHSlice oH5.length oH1_6.length idH5 idH1_5 dH5_r
                                                                                        (khEmptyElimLoopState oH5.length oH1_6.length) with
                                                                                    | none => rw [hLoad5] at L10_load; cases L10_load
                                                                                    | some st5_0_out =>
                                                                                        rw [hLoad5] at L10_load
                                                                                        dsimp only at L10_load
                                                                                        rw [← hSpec.2.2.1.1 st5_0 st5_0_out L10_load] at hLoad5
                                                                                        have hR5_66 := h_fuel_step oH5 oH1_6 cnt5 mVec5 idH5 idH1_5 sOrd5 66 st5_0 st5_66 hInt5 hOrd5 L11
                                                                                        have hR5_108 := h_fuel_step oH5 oH1_6 cnt5 mVec5 idH5 idH1_5 sOrd5 42 st5_66 st5_108 hInt5 hOrd5 L12
                                                                                        have hR5_130 := h_fuel_step oH5 oH1_6 cnt5 mVec5 idH5 idH1_5 sOrd5 22 st5_108 st5_130 hInt5 hOrd5 L13
                                                                                        have hR5_144 := h_fuel_step oH5 oH1_6 cnt5 mVec5 idH5 idH1_5 sOrd5 14 st5_130 st5_144 hInt5 hOrd5 L14
                                                                                        have hR5_0_108 : khRunElimFuelChunk oH5.length sOrd5 mVec5 idH5 idH1_5 108 st5_0 = some st5_108 := by
                                                                                          change khRunElimFuelChunk oH5.length sOrd5 mVec5 idH5 idH1_5 (66 + 42) st5_0 = some st5_108
                                                                                          rw [hSpec.2.2.1.2.2.1 oH5 oH1_6 cnt5 mVec5 idH5 idH1_5 sOrd5 66 42 st5_0 hInt5, hR5_66]
                                                                                          exact hR5_108
                                                                                        have hR5_0_130 : khRunElimFuelChunk oH5.length sOrd5 mVec5 idH5 idH1_5 130 st5_0 = some st5_130 := by
                                                                                          change khRunElimFuelChunk oH5.length sOrd5 mVec5 idH5 idH1_5 (108 + 22) st5_0 = some st5_130
                                                                                          rw [hSpec.2.2.1.2.2.1 oH5 oH1_6 cnt5 mVec5 idH5 idH1_5 sOrd5 108 22 st5_0 hInt5, hR5_0_108]
                                                                                          exact hR5_130
                                                                                        have hR5_0_144 : khRunElimFuelChunk oH5.length sOrd5 mVec5 idH5 idH1_5 144 st5_0 = some st5_144 := by
                                                                                          change khRunElimFuelChunk oH5.length sOrd5 mVec5 idH5 idH1_5 (130 + 14) st5_0 = some st5_144
                                                                                          rw [hSpec.2.2.1.2.2.1 oH5 oH1_6 cnt5 mVec5 idH5 idH1_5 sOrd5 130 14 st5_0 hInt5, hR5_0_130]
                                                                                          exact hR5_144
                                                                                        unfold piccirilloS35_CheckFinishAndTail at L15
                                                                                        rw [hHdr] at L15
                                                                                        dsimp only at L15
                                                                                        rw [Bool.and_eq_true] at L15
                                                                                        rcases L15 with ⟨hFuel5_b, L15_rest⟩
                                                                                        have hFuel5 : 144 + 716 = 2 * min oH5.length oH1_6.length + 4 :=
                                                                                          Nat.beq_eq.mp hFuel5_b
                                                                                        rw [hInt5, hOrd5] at L15_rest
                                                                                        dsimp only at L15_rest
                                                                                        cases hR5_fin : khRunElimFuelChunk oH5.length sOrd5 mVec5 idH5 idH1_5 716 st5_144 with
                                                                                        | none => rw [hR5_fin] at L15_rest; cases L15_rest
                                                                                        | some st5_fin =>
                                                                                            rw [hR5_fin] at L15_rest
                                                                                            dsimp only at L15_rest
                                                                                            rcases hFinStep5 : khFinishElimToWfStep wf5 oH1_6 sOrd5 st5_fin with
                                                                                              ⟨finPrev5, finObjs5, wf_m⟩
                                                                                            rw [hFinStep5] at L15_rest
                                                                                            dsimp only at L15_rest
                                                                                            rw [Bool.and_eq_true, Bool.and_eq_true] at L15_rest
                                                                                            rcases L15_rest with ⟨⟨hDiff5, hObjs5⟩, hTail⟩
                                                                                            have hRun5_tot : khRunElimFuelChunk oH5.length sOrd5 mVec5 idH5 idH1_5
                                                                                                (2 * min oH5.length oH1_6.length + 4) st5_0 = some st5_fin := by
                                                                                              rw [← hFuel5,
                                                                                                  hSpec.2.2.1.2.2.1 oH5 oH1_6 cnt5 mVec5 idH5 idH1_5 sOrd5 144 716 st5_0 hInt5,
                                                                                                  hR5_0_144]
                                                                                              exact hR5_fin
                                                                                            have hCore5 := hSpec.2.2.1.2.2.2 oH5 oH1_6 dH5_r
                                                                                              cnt5 mVec5 idH5 idH1_5 sOrd5 st5_0 st5_fin
                                                                                              hLen5_0 hLen5_1 hInt5 hOrd5 hLoad5 hRun5_tot
                                                                                            rw [h_oh5, h_oh1_6] at hCore5 hNE5
                                                                                            rw [h_oh1_6] at hFinStep5
                                                                                            have hStep5 : khWfStepFromDH wf5 dH5 rawNext6 = some (finPrev5, finObjs5, wf_m) := by
                                                                                              rw [h_core_to_wfStep wf5 dH5 dH5_r rawNext6 sOrd5 st5_fin hNE5 hReify5 hdH5NE hCore5,
                                                                                                  hFinStep5]
                                                                                            have hChain_5 : KhWfChain T_prev T_next hdr c win false [5] wf5 wf_m :=
                                                                                              h_mk_single_chain T_prev T_next hdr c win 5 rawCurr5 rawNext6 dH5 finPrev5 finObjs5 wf5 wf_m
                                                                                                hCurr5 hNext6 hdH5 hStep5 (hSpec.1.2.2.2.1 _ _ hDiff5) (hSpec.1.2.2.2.2 _ _ hObjs5)
                                                                                            have hC_m2_2 : KhWfChain T_prev T_next hdr c win true [-2, -1, 0, 1, 2] _ wf3 :=
                                                                                              hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-2, -1, 0, 1] [2] _ wf2 wf3 hChain_m2_1 hChain_2
                                                                                            have hC_m2_3 : KhWfChain T_prev T_next hdr c win true [-2, -1, 0, 1, 2, 3] _ wf4 :=
                                                                                              hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-2, -1, 0, 1, 2] [3] _ wf3 wf4 hC_m2_2 hChain_3
                                                                                            have hC_m2_4 : KhWfChain T_prev T_next hdr c win true [-2, -1, 0, 1, 2, 3, 4] _ wf5 :=
                                                                                              hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-2, -1, 0, 1, 2, 3] [4] _ wf4 wf5 hC_m2_3 hChain_4
                                                                                            have hC_m2_5 : KhWfChain T_prev T_next hdr c win true [-2, -1, 0, 1, 2, 3, 4, 5] _ wf_m :=
                                                                                              hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-2, -1, 0, 1, 2, 3, 4] [5] _ wf5 wf_m hC_m2_4 hChain_5
                                                                                            rw [← hc, ← hw]
                                                                                            exact hSpec.2.2.2.2.2 T_prev T_next hdr c win (-2) 8 o₀ wf_m
                                                                                              hHdr hSetup hO0 hC_m2_5 hTail
  have h_wf_eq_tmask : ∀ (wf : KhWfState) (ws : List ℕ) (tm : ℕ),
      wf = khDecodeWfState ws tm → wf.aliveTMask = some tm := by
    intro wf ws tm h
    rw [h]
    unfold khDecodeWfState
    cases khDecodeWavefrontWords ws
    rfl
  exact h_master
    piccirilloTL5Step34 piccirilloTL5Step35
    piccirilloS35_Crossing (101, 35, 102, 34, true)
    piccirilloS35_Win (some (-12, 6))
    piccirilloWfStep35Deg_p2 piccirilloWfStep35Deg_p3
    piccirilloWfStep35Deg_p4 piccirilloWfStep35Deg_p5
    piccirilloWfStep35Deg_p3AliveTMask
    piccirilloWfStep35Deg_p4AliveTMask
    piccirilloWfStep35Deg_p5AliveTMask
    piccirilloS35_DH3 piccirilloS35_DH4 piccirilloS35_DH5
    piccirilloS35_Att5Mid
    piccirilloS35_OH5 piccirilloS35_OH1_6
    piccirilloS35_St4_70
    piccirilloS35_St5_0 piccirilloS35_St5_66
    piccirilloS35_St5_108 piccirilloS35_St5_130 piccirilloS35_St5_144
    rfl rfl
    (h_wf_eq_tmask piccirilloWfStep35Deg_p3 piccirilloWfStep35Deg_p3Words piccirilloWfStep35Deg_p3AliveTMask rfl)
    (h_wf_eq_tmask piccirilloWfStep35Deg_p4 piccirilloWfStep35Deg_p4Words piccirilloWfStep35Deg_p4AliveTMask rfl)
    (h_wf_eq_tmask piccirilloWfStep35Deg_p5 piccirilloWfStep35Deg_p5Words piccirilloWfStep35Deg_p5AliveTMask rfl)
    piccirillo_tl5_s35_leaf_01_low
    piccirillo_tl5_s35_leaf_02_deg2
    piccirillo_tl5_s35_leaf_03_att3
    piccirillo_tl5_s35_leaf_04_elim3
    piccirillo_tl5_s35_leaf_05_att4
    piccirillo_tl5_s35_leaf_06_elim4a
    piccirillo_tl5_s35_leaf_07_elim4b
    piccirillo_tl5_s35_leaf_08_att5a
    piccirillo_tl5_s35_leaf_09_att5b
    piccirillo_tl5_s35_leaf_10_load5
    piccirillo_tl5_s35_leaf_11_elim5a
    piccirillo_tl5_s35_leaf_12_elim5b
    piccirillo_tl5_s35_leaf_13_elim5c
    piccirillo_tl5_s35_leaf_14_elim5d
    piccirillo_tl5_s35_leaf_15_tail

