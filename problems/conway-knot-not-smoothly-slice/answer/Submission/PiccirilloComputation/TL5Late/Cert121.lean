import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert076
import Submission.PiccirilloComputation.TL5Late.Cert103

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_late_decoded : khComplexEqBool piccirilloDecodedTL5
      (khFoldlOpt khReifyComplexShallow khFastStep5 piccirilloTL5Step30
        ((khMakeScanPlan piccirilloCrsL (some (-11, 3))).drop 31)) = true :=
by
  have _h_hash : piccirilloLateRev3_HashOk = true := by decide +kernel
  have h_range8 : (List.range 8).map (fun k => Int.add (-4) (Int.ofNat k)) =
      [-4, -3, -2, -1, 0, 1, 2, 3] := rfl
  have h_step37_glue : ∀ (hS : KhStepLocalitySpec)
      (T36 T37 : KhTangleComplex) (hdr : KhAttachHeader5)
      (c : Crossing) (win : Option (ℤ × ℤ))
      (o_m4 o3 o4 : List (KhMatching × ℤ))
      (wf_p3 : KhWfState) (dH3 : List ((ℕ × ℕ) × KhCobLinComb)),
      (khBuildAttachHeader5 T36 c win = some hdr ∧
       khCheckStepSetupBool T37 hdr (-4) 8 = true ∧
       khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) (-4) = some o_m4 ∧
       KhWfChain T36 T37 hdr c win true [-4, -3, -2, -1, 0, 1, 2]
         { prevDiff := [], currObjs := o_m4, aliveTMask := none } wf_p3) →
      khEvalFilteredAttach T36 hdr c win 3 o3.length
        (piccirilloS37V2_WfAliveTMask wf_p3) = dH3 →
      (∃ wf_last : KhWfState,
        khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) 3 = some o3 ∧
        khLookupSortedObjs (piccirilloS37V2_HdrSortedObjs hdr) 4 = some o4 ∧
        khWfStepFromDH wf_p3 dH3 o4 =
          some (khGetDiff T37 2, khGetObjs T37 3, wf_last) ∧
        khCheckWfTailBool T36 T37 hdr c win 4 wf_last = true) →
      khComplexEqBool T37 (khFastStep5 T36 (c, win)) = true := by
    intro hS T36 T37 hdr c win o_m4 o3 o4 wf_p3 dH3 hs7a h_att3 hs7c
    rcases hs7a with ⟨h_hdr, h_setup, h_lk_m4, h_wf_lo⟩
    rcases hs7c with ⟨wf_last, h_lk3, h_lk4, h_step3, h_tail4⟩
    dsimp only [piccirilloS37V2_HdrSortedObjs, piccirilloS37V2_WfAliveTMask] at h_lk_m4 h_att3 h_lk3 h_lk4
    have h_wf3 : KhWfChain T36 T37 hdr c win false [3] wf_p3 wf_last :=
      ⟨o3, o4, khGetDiff T37 2, khGetObjs T37 3, wf_last,
       h_lk3, h_lk4, ⟨dH3, h_att3.symm, h_step3⟩, rfl, rfl, rfl⟩
    have h_wf_all : KhWfChain T36 T37 hdr c win true
        [-4, -3, -2, -1, 0, 1, 2, 3]
        { prevDiff := [], currObjs := o_m4, aliveTMask := none } wf_last :=
      hS.2.2.2.2.1 T36 T37 hdr c win true [-4, -3, -2, -1, 0, 1, 2] [3]
        { prevDiff := [], currObjs := o_m4, aliveTMask := none } wf_p3 wf_last
        h_wf_lo h_wf3
    rw [← h_range8] at h_wf_all
    exact hS.2.2.2.2.2 T36 T37 hdr c win (-4) 8 o_m4 wf_last
      h_hdr h_setup h_lk_m4 h_wf_all h_tail4
  have h_chain : ∀ (step : KhTangleComplex → Crossing × Option (ℤ × ℤ) → KhTangleComplex)
      (eqB : KhTangleComplex → KhTangleComplex → Bool)
      (heq : ∀ A B, eqB A B = true → A = B)
      (T30 T32 T34 T35 T36 T37 : KhTangleComplex)
      (s31 s32 s33 s34 s35 s36 s37 : Crossing × Option (ℤ × ℤ)),
      eqB T32 (step (step T30 s31) s32) = true →
      eqB T34 (step (step T32 s33) s34) = true →
      eqB T35 (step T34 s35) = true →
      eqB T36 (step T35 s36) = true →
      eqB T37 (step T36 s37) = true →
      eqB T37 ([s31, s32, s33, s34, s35, s36, s37].foldl step T30) = true := by
    intro step eqB heq T30 T32 T34 T35 T36 T37 s31 s32 s33 s34 s35 s36 s37 c32 c34 c35 c36 c37
    dsimp only [List.foldl]
    rw [← heq _ _ c32, ← heq _ _ c34, ← heq _ _ c35, ← heq _ _ c36]
    exact c37
  have h_subst : ∀ (a b : KhTangleComplex) (P : KhTangleComplex → Prop),
      P a → b = a → P b := by
    intro a b P hPa hba
    rw [hba]
    exact hPa
  have h_plan : (khMakeScanPlan piccirilloCrsL (some (-11, 3))).drop 31 =
      [((83, 30, 84, 31, false), some (-15, 7)),
       ((84, 36, 85, 35, true), some (-14, 7)),
       ((85, 10, 86, 11, false), some (-14, 6)),
       ((31, 101, 32, 100, true), some (-13, 6)),
       ((101, 35, 102, 34, true), some (-12, 6)),
       ((32, 55, 33, 56, false), some (-12, 5)),
       ((54, 33, 55, 34, false), some (-12, 4))] := rfl
  have hSpec : KhStepLocalitySpec := kh_fast_step5_locality_spec
  have h37 : khComplexEqBool piccirilloDecodedTL5
      (khFastStep5 piccirilloTL5Step36V2 ((54, 33, 55, 34, false), some (-12, 4))) = true :=
    h_step37_glue hSpec piccirilloTL5Step36V2 piccirilloDecodedTL5 piccirilloS37V2_Hdr
      piccirilloStep37V2_C piccirilloStep37V2_Win
      (piccirilloS37V2_RawObjs (-4)) (piccirilloS37V2_RawObjs 3) (piccirilloS37V2_RawObjs 4)
      piccirilloWfStep37V2_p3 piccirilloS37V2_DH3
      (piccirillo_tl5_step37_wf_m4_to_2 hSpec)
      (piccirillo_tl5_step37_deg3_attach hSpec)
      (piccirillo_tl5_step37_deg3_elim_tail4 hSpec)
  have h_rhs :
      khFoldlOpt khReifyComplexShallow khFastStep5 piccirilloTL5Step30
        ((khMakeScanPlan piccirilloCrsL (some (-11, 3))).drop 31) =
      [((83, 30, 84, 31, false), some (-15, 7)),
       ((84, 36, 85, 35, true), some (-14, 7)),
       ((85, 10, 86, 11, false), some (-14, 6)),
       ((31, 101, 32, 100, true), some (-13, 6)),
       ((101, 35, 102, 34, true), some (-12, 6)),
       ((32, 55, 33, 56, false), some (-12, 5)),
       ((54, 33, 55, 34, false), some (-12, 4))].foldl khFastStep5 piccirilloTL5Step30 :=
    (hSpec.1.2.2.1 piccirilloTL5Step30
      ((khMakeScanPlan piccirilloCrsL (some (-11, 3))).drop 31)).trans
      (congrArg (fun xs => xs.foldl khFastStep5 piccirilloTL5Step30) h_plan)
  exact h_subst
    ([((83, 30, 84, 31, false), some (-15, 7)),
      ((84, 36, 85, 35, true), some (-14, 7)),
      ((85, 10, 86, 11, false), some (-14, 6)),
      ((31, 101, 32, 100, true), some (-13, 6)),
      ((101, 35, 102, 34, true), some (-12, 6)),
      ((32, 55, 33, 56, false), some (-12, 5)),
      ((54, 33, 55, 34, false), some (-12, 4))].foldl khFastStep5 piccirilloTL5Step30)
    (khFoldlOpt khReifyComplexShallow khFastStep5 piccirilloTL5Step30
      ((khMakeScanPlan piccirilloCrsL (some (-11, 3))).drop 31))
    (fun X => khComplexEqBool piccirilloDecodedTL5 X = true)
    (h_chain khFastStep5 khComplexEqBool hSpec.1.1
      piccirilloTL5Step30 piccirilloTL5Step32V2 piccirilloTL5Step34
      piccirilloTL5Step35 piccirilloTL5Step36V2 piccirilloDecodedTL5
      ((83, 30, 84, 31, false), some (-15, 7))
      ((84, 36, 85, 35, true), some (-14, 7))
      ((85, 10, 86, 11, false), some (-14, 6))
      ((31, 101, 32, 100, true), some (-13, 6))
      ((101, 35, 102, 34, true), some (-12, 6))
      ((32, 55, 33, 56, false), some (-12, 5))
      ((54, 33, 55, 34, false), some (-12, 4))
      (piccirillo_tl5_steps_31_32_v2 hSpec)
      (piccirillo_tl5_steps_33_34_v2 hSpec)
      (piccirillo_tl5_step_35 hSpec)
      (piccirillo_tl5_step_36_v2 hSpec)
      h37)
    h_rhs

