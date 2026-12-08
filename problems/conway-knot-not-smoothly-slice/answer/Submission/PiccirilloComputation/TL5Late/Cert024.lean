import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert25
import Submission.PiccirilloComputation.TL5Late.Cert022

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_steps_33_34_v2 : KhStepLocalitySpec →
    khComplexEqBool piccirilloTL5Step34
      (khFastStep5
        (khFastStep5 piccirilloTL5Step32V2 ((85, 10, 86, 11, false), some (-14, 6)))
        ((31, 101, 32, 100, true), some (-13, 6))) = true :=
by
  have _h_hash : piccirilloS3334V2_HashOk = true := by decide +kernel
  have hL01 : piccirilloS3334V2_Leaf01_S33Init = true := piccirillo_s3334_v2_leaf_01
  have hL02 : piccirilloS3334V2_Leaf02_S33P2 = true := piccirillo_s3334_v2_leaf_02
  have hL03 : piccirilloS3334V2_Leaf03_S33P3 = true := piccirillo_s3334_v2_leaf_03
  have hL04 : piccirilloS3334V2_Leaf04_S33P4 = true := piccirillo_s3334_v2_leaf_04
  have hL05 : piccirilloS3334V2_Leaf05_S33DH5 = true := piccirillo_s3334_v2_leaf_05
  have hL06 : piccirilloS3334V2_Leaf06_S33ElimC1 = true := piccirillo_s3334_v2_leaf_06
  have hL07 : piccirilloS3334V2_Leaf07_S33ElimC2Tail = true := piccirillo_s3334_v2_leaf_07
  have hL08 : piccirilloS3334V2_Leaf08_S34P3 = true := piccirillo_s3334_v2_leaf_08
  have hL09 : piccirilloS3334V2_Leaf09_S34DH5 = true := piccirillo_s3334_v2_leaf_09
  intro hSpec
  have h_ceq := hSpec.1.1
  have h_wfeq := hSpec.1.2.1
  have h_deq := hSpec.1.2.2.2.1
  have h_oeq := hSpec.1.2.2.2.2
  have h_eseq := hSpec.2.2.1.1
  have h_fadd := hSpec.2.2.1.2.2.1
  have h_ecore := hSpec.2.2.1.2.2.2
  have h_wfrng := hSpec.2.2.2.1
  have h_wfcat := hSpec.2.2.2.2.1
  have h_wfsnd := hSpec.2.2.2.2.2
  have h_range_to_chain :
      ∀ (T_prev T_next : KhTangleComplex) (hdr : KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ)) (isFirst : Bool)
        (hs : List ℤ) (wf_in wf_target : KhWfState),
        khCheckWfRangeBool T_prev T_next hdr c win isFirst hs wf_in wf_target = true →
        KhWfChain T_prev T_next hdr c win isFirst hs wf_in wf_target := by
    intro T_prev T_next hdr c win isFirst hs wf_in wf_target hr
    unfold khCheckWfRangeBool at hr
    cases h_step : khStepWfRange T_prev T_next hdr c win isFirst hs wf_in with
    | none => rw [h_step] at hr; cases hr
    | some wf_out =>
        rw [h_step] at hr
        have hw_eq : wf_target = wf_out := h_wfeq wf_target wf_out hr
        rw [← hw_eq] at h_step
        exact h_wfrng T_prev T_next hdr c win isFirst hs wf_in wf_target h_step
  have h_core_to_wfStep :
      ∀ (wf : KhWfState) (dH_in dH : List ((ℕ × ℕ) × KhCobLinComb))
        (rawNext : List (KhMatching × ℤ)) (sOrd : List ℕ) (st_fin : KhElimLoopState),
        (wf.currObjs.isEmpty || rawNext.isEmpty) = false →
        khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)) dH_in = some dH →
        dH.isEmpty = false →
        khFastElimCore5 wf.currObjs rawNext dH = some (khFinishElimCoreState wf.currObjs rawNext sOrd st_fin) →
        khWfStepFromDH wf dH_in rawNext = some (khFinishElimToWfStep wf rawNext sOrd st_fin) := by
    intro wf dH_in dH rawNext sOrd st_fin hNE hReify hdHNE hCore
    unfold khWfStepFromDH khFinishElimToWfStep
    rw [hNE]; dsimp only
    rw [hReify]; dsimp only
    rw [hdHNE]; dsimp only
    rw [hCore]
  have h_glue_step33 :
      ∀ (T_prev T_next : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ))
        (wf2 wf3 wf4 wf5 : KhWfState) (dh5W p1W : List ℕ),
        khCheckWfInit3334 T_prev T_next c win (-3) 9 [-3, -2, -1, 0, 1] wf2 = true →
        khCheckWfSeg3334 T_prev T_next c win [2] wf2 wf3 = true →
        khCheckWfSeg3334 T_prev T_next c win [3] wf3 wf4 = true →
        khCheckWfSeg3334 T_prev T_next c win [4] wf4 wf5 = true →
        khCheckDH3334 T_prev c win 5 wf5 dh5W = true →
        khCheckElimChunk1Bool3334 T_prev c win 5 wf5 dh5W 306 814 55 p1W = true →
        khCheckElimChunk2AndTail3334V2 T_prev T_next c win 5 wf5 dh5W 306 814 561 p1W = true →
        khComplexEqBool T_next (khFastStep5 T_prev (c, win)) = true := by
    intro T_prev T_next c win wf2 wf3 wf4 wf5 dh5W p1W g1 g2 g3 g4 g5 g6 g7
    unfold khCheckWfInit3334 at g1
    unfold khCheckWfSeg3334 at g2 g3 g4
    unfold khCheckDH3334 at g5
    unfold khCheckElimChunk1Bool3334 at g6
    unfold khCheckElimChunk2AndTail3334V2 at g7
    cases h_hdr : khBuildAttachHeader5 T_prev c win with
    | none => rw [h_hdr] at g1; cases g1
    | some hdr =>
        rw [h_hdr] at g1 g2 g3 g4 g5 g6 g7
        dsimp only at g1 g2 g3 g4 g5 g6 g7
        have ⟨h_setup, g1_rest⟩ := (Bool.and_eq_true _ _).mp g1
        cases h_o0 : khLookupSortedObjs hdr.sortedObjs (-3) with
        | none => rw [h_o0] at g1_rest; cases g1_rest
        | some o₀ =>
            rw [h_o0] at g1_rest; dsimp only at g1_rest
            have c_init := h_range_to_chain T_prev T_next hdr c win true [-3, -2, -1, 0, 1]
              { prevDiff := [], currObjs := o₀, aliveTMask := none } wf2 g1_rest
            have c_2 := h_range_to_chain T_prev T_next hdr c win false [2] wf2 wf3 g2
            have c_3 := h_range_to_chain T_prev T_next hdr c win false [3] wf3 wf4 g3
            have c_4 := h_range_to_chain T_prev T_next hdr c win false [4] wf4 wf5 g4
            cases h_curr5 : khLookupSortedObjs hdr.sortedObjs 5 with
            | none => rw [h_curr5] at g5; cases g5
            | some rawCurr =>
                rw [h_curr5] at g5; dsimp only at g5
                have h_dH_eq :
                    khDecodeDiffWithLcWords dh5W =
                      khEvalFilteredAttach T_prev hdr c win 5 rawCurr.length wf5.aliveTMask :=
                  (h_deq _ _ g5).symm
                cases h_next5 : khLookupSortedObjs hdr.sortedObjs (Int.add 5 1) with
                | none => rw [h_next5] at g6; cases g6
                | some rawNext =>
                    rw [h_next5] at g6 g7; dsimp only at g6 g7
                    cases h_prep : khPrepElimSetup3334 306 814 wf5.currObjs rawNext (khDecodeDiffWithLcWords dh5W) with
                    | none => rw [h_prep] at g6; cases g6
                    | some prepOut =>
                        rcases prepOut with ⟨dH, cnt, mVec, idHVec, idH1Vec, sTrieOrder, st₀⟩
                        rw [h_prep] at g6 g7; dsimp only at g6 g7
                        cases h_run1 : khRunElimFuelChunk wf5.currObjs.length sTrieOrder mVec idHVec idH1Vec 55 st₀ with
                        | none => rw [h_run1] at g6; cases g6
                        | some st₁_actual =>
                            rw [h_run1] at g6; dsimp only at g6
                            have h_st1_eq : khApplyElimPatchWords idHVec idH1Vec st₀ p1W = st₁_actual :=
                              h_eseq _ _ g6
                            rw [← h_st1_eq] at h_run1
                            cases h_run2 : khRunElimFuelChunk wf5.currObjs.length sTrieOrder mVec idHVec idH1Vec 561
                                (khApplyElimPatchWords idHVec idH1Vec st₀ p1W) with
                            | none => rw [h_run2] at g7; cases g7
                            | some st_fin =>
                                rw [h_run2] at g7; dsimp only at g7
                                rcases h_fin_step : khFinishElimToWfStep wf5 rawNext sTrieOrder st_fin with ⟨finPrev, finObjs, wf_last⟩
                                rw [h_fin_step] at g7; dsimp only at g7
                                have ⟨g7_12, h_tail⟩ := (Bool.and_eq_true _ _).mp g7
                                have ⟨g7_1, g7_2⟩ := (Bool.and_eq_true _ _).mp g7_12
                                have h_prev_eq : khGetDiff T_next (Int.sub 5 1) = finPrev := h_deq _ _ g7_1
                                have h_objs_eq : khGetObjs T_next 5 = finObjs := h_oeq _ _ g7_2
                                unfold khPrepElimSetup3334 at h_prep
                                cases h_ne_objs : (wf5.currObjs.isEmpty || rawNext.isEmpty) with
                                | true => rw [h_ne_objs] at h_prep; cases h_prep
                                | false =>
                                    rw [h_ne_objs] at h_prep; dsimp only at h_prep
                                    cases h_reify : khReifyList
                                        (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some))
                                        (khDecodeDiffWithLcWords dh5W) with
                                    | none => rw [h_reify] at h_prep; cases h_prep
                                    | some dH' =>
                                        rw [h_reify] at h_prep; dsimp only at h_prep
                                        cases h_ne_dH : dH'.isEmpty with
                                        | true => rw [h_ne_dH] at h_prep; cases h_prep
                                        | false =>
                                            rw [h_ne_dH] at h_prep; dsimp only at h_prep
                                            cases h_lens : (Nat.beq wf5.currObjs.length 306 && Nat.beq rawNext.length 814) with
                                            | false => rw [h_lens] at h_prep; cases h_prep
                                            | true =>
                                                rw [h_lens] at h_prep; dsimp only at h_prep
                                                have ⟨h_lenS_b, h_lenT_b⟩ := (Bool.and_eq_true _ _).mp h_lens
                                                have h_nS : wf5.currObjs.length = 306 := Nat.beq_eq.mp h_lenS_b
                                                have h_nT : rawNext.length = 814 := Nat.beq_eq.mp h_lenT_b
                                                cases h_intern : khInternElimPair wf5.currObjs rawNext with
                                                | none => rw [h_intern] at h_prep; cases h_prep
                                                | some internQuad =>
                                                    rcases internQuad with ⟨cnt', mVec', idHVec', idH1Vec'⟩
                                                    rw [h_intern] at h_prep
                                                    cases h_strie : khBuildSTrieOrder wf5.currObjs.length with
                                                    | none => rw [h_strie] at h_prep; cases h_prep
                                                    | some sTrieOrder' =>
                                                        rw [h_strie] at h_prep; dsimp only at h_prep
                                                        cases h_load : khLoadDHSlice wf5.currObjs.length rawNext.length idHVec' idH1Vec' dH'
                                                            (khEmptyElimLoopState wf5.currObjs.length rawNext.length) with
                                                        | none => rw [h_load] at h_prep; cases h_prep
                                                        | some st₀' =>
                                                            rw [h_load] at h_prep; dsimp only at h_prep
                                                            have h_tup := Option.some.inj h_prep
                                                            rcases Prod.mk.inj h_tup with ⟨rfl, h_tup1⟩
                                                            rcases Prod.mk.inj h_tup1 with ⟨rfl, h_tup2⟩
                                                            rcases Prod.mk.inj h_tup2 with ⟨rfl, h_tup3⟩
                                                            rcases Prod.mk.inj h_tup3 with ⟨rfl, h_tup4⟩
                                                            rcases Prod.mk.inj h_tup4 with ⟨rfl, h_tup5⟩
                                                            rcases Prod.mk.inj h_tup5 with ⟨rfl, rfl⟩
                                                            have h_run_tot :
                                                                khRunElimFuelChunk wf5.currObjs.length sTrieOrder' mVec' idHVec' idH1Vec'
                                                                  (2 * min wf5.currObjs.length rawNext.length + 4) st₀' = some st_fin := by
                                                              have h_fuel_eq : 2 * min wf5.currObjs.length rawNext.length + 4 = 55 + 561 := by
                                                                rw [h_nS, h_nT]; rfl
                                                              rw [h_fuel_eq,
                                                                  h_fadd wf5.currObjs rawNext cnt' mVec' idHVec' idH1Vec' sTrieOrder' 55 561 st₀' h_intern,
                                                                  h_run1]
                                                              exact h_run2
                                                            have h_leS : wf5.currObjs.length ≤ 4096 := by rw [h_nS]; exact Nat.ble_eq.mp rfl
                                                            have h_leT : rawNext.length ≤ 4096 := by rw [h_nT]; exact Nat.ble_eq.mp rfl
                                                            have h_core :=
                                                              h_ecore wf5.currObjs rawNext dH' cnt' mVec' idHVec' idH1Vec' sTrieOrder' st₀' st_fin
                                                                h_leS h_leT h_intern h_strie h_load h_run_tot
                                                            have h_wfstep :
                                                                khWfStepFromDH wf5 (khDecodeDiffWithLcWords dh5W) rawNext =
                                                                  some (finPrev, finObjs, wf_last) := by
                                                              rw [h_core_to_wfStep wf5 (khDecodeDiffWithLcWords dh5W) dH' rawNext sTrieOrder' st_fin
                                                                    h_ne_objs h_reify h_ne_dH h_core,
                                                                  h_fin_step]
                                                            have c_5 : KhWfChain T_prev T_next hdr c win false [5] wf5 wf_last :=
                                                              ⟨rawCurr, rawNext, finPrev, finObjs, wf_last,
                                                               h_curr5, h_next5,
                                                               ⟨khDecodeDiffWithLcWords dh5W, h_dH_eq, h_wfstep⟩,
                                                               h_prev_eq, h_objs_eq, rfl⟩
                                                            have c_12 := h_wfcat T_prev T_next hdr c win true [-3, -2, -1, 0, 1] [2] _ wf2 wf3 c_init c_2
                                                            have c_123 := h_wfcat T_prev T_next hdr c win true ([-3, -2, -1, 0, 1] ++ [2]) [3] _ wf3 wf4 c_12 c_3
                                                            have c_1234 := h_wfcat T_prev T_next hdr c win true (([-3, -2, -1, 0, 1] ++ [2]) ++ [3]) [4] _ wf4 wf5 c_123 c_4
                                                            have c_all := h_wfcat T_prev T_next hdr c win true ((([-3, -2, -1, 0, 1] ++ [2]) ++ [3]) ++ [4]) [5] _ wf5 wf_last c_1234 c_5
                                                            have h_rng9 :
                                                                (List.range 9).map (fun k => Int.add (-3) (Int.ofNat k)) =
                                                                  ((([-3, -2, -1, 0, 1] ++ [2]) ++ [3]) ++ [4]) ++ [5] := rfl
                                                            have h_last9 : Int.add (-3) (Int.ofNat 9) = Int.add 5 1 := rfl
                                                            rw [← h_rng9] at c_all
                                                            rw [← h_last9] at h_tail
                                                            exact h_wfsnd T_prev T_next hdr c win (-3) 9 o₀ wf_last h_hdr h_setup h_o0 c_all h_tail
  have h_glue_step34 :
      ∀ (T_prev T_next : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ))
        (wf3 wf4 wf5 : KhWfState) (dh5W : List ℕ),
        khCheckWfInit3334 T_prev T_next c win (-2) 8 [-2, -1, 0, 1, 2] wf3 = true →
        khCheckWfSeg3334 T_prev T_next c win [3] wf3 wf4 = true →
        khCheckWfSeg3334 T_prev T_next c win [4] wf4 wf5 = true →
        khCheckDH3334 T_prev c win 5 wf5 dh5W = true →
        khCheckElimAndTail3334 T_prev T_next c win 5 wf5 dh5W = true →
        khComplexEqBool T_next (khFastStep5 T_prev (c, win)) = true := by
    intro T_prev T_next c win wf3 wf4 wf5 dh5W k1 k2 k3 k4 k5
    unfold khCheckWfInit3334 at k1
    unfold khCheckWfSeg3334 at k2 k3
    unfold khCheckDH3334 at k4
    unfold khCheckElimAndTail3334 at k5
    cases h_hdr : khBuildAttachHeader5 T_prev c win with
    | none => rw [h_hdr] at k1; cases k1
    | some hdr =>
        rw [h_hdr] at k1 k2 k3 k4 k5
        dsimp only at k1 k2 k3 k4 k5
        have ⟨h_setup, k1_rest⟩ := (Bool.and_eq_true _ _).mp k1
        cases h_o0 : khLookupSortedObjs hdr.sortedObjs (-2) with
        | none => rw [h_o0] at k1_rest; cases k1_rest
        | some o₀ =>
            rw [h_o0] at k1_rest; dsimp only at k1_rest
            have c_init := h_range_to_chain T_prev T_next hdr c win true [-2, -1, 0, 1, 2]
              { prevDiff := [], currObjs := o₀, aliveTMask := none } wf3 k1_rest
            have c_3 := h_range_to_chain T_prev T_next hdr c win false [3] wf3 wf4 k2
            have c_4 := h_range_to_chain T_prev T_next hdr c win false [4] wf4 wf5 k3
            cases h_curr5 : khLookupSortedObjs hdr.sortedObjs 5 with
            | none => rw [h_curr5] at k4; cases k4
            | some rawCurr =>
                rw [h_curr5] at k4; dsimp only at k4
                have h_dH_eq :
                    khDecodeDiffWithLcWords dh5W =
                      khEvalFilteredAttach T_prev hdr c win 5 rawCurr.length wf5.aliveTMask :=
                  (h_deq _ _ k4).symm
                cases h_next5 : khLookupSortedObjs hdr.sortedObjs (Int.add 5 1) with
                | none => rw [h_next5] at k5; cases k5
                | some rawNext =>
                    rw [h_next5] at k5; dsimp only at k5
                    cases h_wfstep : khWfStepFromDH wf5 (khDecodeDiffWithLcWords dh5W) rawNext with
                    | none => rw [h_wfstep] at k5; cases k5
                    | some stepOut =>
                        rcases stepOut with ⟨finPrev, finObjs, wf_last⟩
                        rw [h_wfstep] at k5; dsimp only at k5
                        have ⟨k5_12, h_tail⟩ := (Bool.and_eq_true _ _).mp k5
                        have ⟨k5_1, k5_2⟩ := (Bool.and_eq_true _ _).mp k5_12
                        have h_prev_eq : khGetDiff T_next (Int.sub 5 1) = finPrev := h_deq _ _ k5_1
                        have h_objs_eq : khGetObjs T_next 5 = finObjs := h_oeq _ _ k5_2
                        have c_5 : KhWfChain T_prev T_next hdr c win false [5] wf5 wf_last :=
                          ⟨rawCurr, rawNext, finPrev, finObjs, wf_last,
                           h_curr5, h_next5,
                           ⟨khDecodeDiffWithLcWords dh5W, h_dH_eq, h_wfstep⟩,
                           h_prev_eq, h_objs_eq, rfl⟩
                        have c_13 := h_wfcat T_prev T_next hdr c win true [-2, -1, 0, 1, 2] [3] _ wf3 wf4 c_init c_3
                        have c_134 := h_wfcat T_prev T_next hdr c win true ([-2, -1, 0, 1, 2] ++ [3]) [4] _ wf4 wf5 c_13 c_4
                        have c_all := h_wfcat T_prev T_next hdr c win true (([-2, -1, 0, 1, 2] ++ [3]) ++ [4]) [5] _ wf5 wf_last c_134 c_5
                        have h_rng8 :
                            (List.range 8).map (fun k => Int.add (-2) (Int.ofNat k)) =
                              (([-2, -1, 0, 1, 2] ++ [3]) ++ [4]) ++ [5] := rfl
                        have h_last8 : Int.add (-2) (Int.ofNat 8) = Int.add 5 1 := rfl
                        rw [← h_rng8] at c_all
                        rw [← h_last8] at h_tail
                        exact h_wfsnd T_prev T_next hdr c win (-2) 8 o₀ wf_last h_hdr h_setup h_o0 c_all h_tail
  have h_two_step :
      ∀ (step : KhTangleComplex → Crossing × Option (ℤ × ℤ) → KhTangleComplex)
        (eqB : KhTangleComplex → KhTangleComplex → Bool)
        (heq : ∀ A B, eqB A B = true → A = B)
        (A B C : KhTangleComplex) (p₁ p₂ : Crossing × Option (ℤ × ℤ)),
        eqB B (step A p₁) = true →
        eqB C (step B p₂) = true →
        eqB C (step (step A p₁) p₂) = true := by
    intro step eqB heq A B C p₁ p₂ hAB hBC
    rw [← heq _ _ hAB]
    exact hBC
  exact h_two_step khFastStep5 khComplexEqBool h_ceq
    piccirilloTL5Step32V2 piccirilloTL5Step33 piccirilloTL5Step34
    ((85, 10, 86, 11, false), some (-14, 6))
    ((31, 101, 32, 100, true), some (-13, 6))
    (h_glue_step33 piccirilloTL5Step32V2 piccirilloTL5Step33
      (85, 10, 86, 11, false) (some (-14, 6))
      piccirilloWfStep33Deg_p2V2 piccirilloWfStep33Deg_p3 piccirilloWfStep33Deg_p4 piccirilloWfStep33Deg_p5
      piccirilloS33DH5Words piccirilloS33E5Patch1Words
      hL01 hL02 hL03 hL04 hL05 hL06 hL07)
    (h_glue_step34 piccirilloTL5Step33 piccirilloTL5Step34
      (31, 101, 32, 100, true) (some (-13, 6))
      piccirilloWfStep34Deg_p3 piccirilloWfStep34Deg_p4 piccirilloWfStep34Deg_p5
      piccirilloS34DH5Words
      piccirillo_tl5_s34_wf_m2_to_p2
      hL08
      piccirillo_tl5_s34_wf_p4
      hL09
      piccirillo_tl5_s34_elim_p5_tail)

