import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert18
import Submission.PiccirilloComputation.TL5Late.Cert010

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_steps_31_32_v2 : KhStepLocalitySpec →
    khComplexEqBool piccirilloTL5Step32V2
      (khFastStep5
        (khFastStep5 piccirilloTL5Step30 ((83, 30, 84, 31, false), some (-15, 7)))
        ((84, 36, 85, 35, true), some (-14, 7))) = true :=
by
  have hL1 : piccirilloS3132V2_Leaf1_S31Seg1 = true := piccirillo_s3132_v2_leaf_01
  have hL2 : piccirilloS3132V2_Leaf2_S32Deg3 = true := piccirillo_s3132_v2_leaf_02
  intro hSpec

  have h_mk10_props :
      ∀ (B dict om2 dm2 om1 dm1 o0 d0 o1 d1 o2 d2 o3a o3b d3 o4 d4 o5 d5 o6 d6 o7 d7 : List ℕ)
        (Ta Tb : KhTangleComplex),
        Ta = khDecodeLazyComplex (B, dict, [
          (-2, om2, dm2), (-1, om1, dm1), (0, o0, d0), (1, o1, d1), (2, o2, d2),
          (3, o3a, d3), (4, o4, d4), (5, o5, d5), (6, o6, d6), (7, o7, d7)]) →
        Tb = khDecodeLazyComplex (B, dict, [
          (-2, om2, dm2), (-1, om1, dm1), (0, o0, d0), (1, o1, d1), (2, o2, d2),
          (3, o3b, d3), (4, o4, d4), (5, o5, d5), (6, o6, d6), (7, o7, d7)]) →
        (!(khGetObjs Tb 3).isEmpty) = true →
        (∀ a : ℤ, khGetDiff Tb a = khGetDiff Ta a) ∧
        (∀ a : ℤ, khIntEq 3 a = false → khGetObjs Tb a = khGetObjs Ta a) ∧
        (∀ hdr : KhAttachHeader5,
          khCheckStepSetupBool Ta hdr (-2) 9 = true →
          khCheckStepSetupBool Tb hdr (-2) 9 = true) := by
    intro B dict om2 dm2 om1 dm1 o0 d0 o1 d1 o2 d2 o3a o3b d3 o4 d4 o5 d5 o6 d6 o7 d7 Ta Tb hTa hTb hNe3
    subst hTa; subst hTb
    unfold khDecodeLazyComplex at hNe3 ⊢
    dsimp only at hNe3 ⊢
    rcases hDict : khDecodeDictWords dict with ⟨msTbl, lcTbl⟩
    rw [hDict] at hNe3
    dsimp only [List.map] at hNe3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro a
      unfold khGetDiff; dsimp only [List.find?]
      cases khIntEq (-2) a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq (-1) a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 0 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 1 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 2 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 3 a <;> dsimp only [List.find?] <;> rfl
    · intro a h3f
      unfold khGetObjs; dsimp only [List.find?]
      cases khIntEq (-2) a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq (-1) a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 0 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 1 a <;> dsimp only [List.find?] <;> try rfl
      cases khIntEq 2 a <;> dsimp only [List.find?] <;> try rfl
      rw [h3f]
    · intro hdr hSet
      have hGet3Eq : khGetObjs
          { frontier := B
            degs := [
              KhTangleDeg.mk (-2) (khDecodeObjsWords msTbl om2) (khDecodeDiffWords lcTbl dm2),
              KhTangleDeg.mk (-1) (khDecodeObjsWords msTbl om1) (khDecodeDiffWords lcTbl dm1),
              KhTangleDeg.mk 0 (khDecodeObjsWords msTbl o0) (khDecodeDiffWords lcTbl d0),
              KhTangleDeg.mk 1 (khDecodeObjsWords msTbl o1) (khDecodeDiffWords lcTbl d1),
              KhTangleDeg.mk 2 (khDecodeObjsWords msTbl o2) (khDecodeDiffWords lcTbl d2),
              KhTangleDeg.mk 3 (khDecodeObjsWords msTbl o3b) (khDecodeDiffWords lcTbl d3),
              KhTangleDeg.mk 4 (khDecodeObjsWords msTbl o4) (khDecodeDiffWords lcTbl d4),
              KhTangleDeg.mk 5 (khDecodeObjsWords msTbl o5) (khDecodeDiffWords lcTbl d5),
              KhTangleDeg.mk 6 (khDecodeObjsWords msTbl o6) (khDecodeDiffWords lcTbl d6),
              KhTangleDeg.mk 7 (khDecodeObjsWords msTbl o7) (khDecodeDiffWords lcTbl d7)] } 3 =
          khDecodeObjsWords msTbl o3b := rfl
      rw [hGet3Eq] at hNe3
      have hNe3' : (khDecodeObjsWords msTbl o3b).isEmpty = false :=
        Bool.not_eq_true' _ |>.mp hNe3
      have h_drop_mid : ∀ (p a0 a1 a2 a3 a4 x b : Bool),
          (p && (a0 && (a1 && (a2 && (a3 && (a4 && (x && b))))))) = true →
          (p && (a0 && (a1 && (a2 && (a3 && (a4 && (true && b))))))) = true := by
        intro p a0 a1 a2 a3 a4 x b h
        cases p <;> try cases h
        cases a0 <;> try cases h
        cases a1 <;> try cases h
        cases a2 <;> try cases h
        cases a3 <;> try cases h
        cases a4 <;> try cases h
        cases x <;> cases h
        rfl
      unfold khCheckStepSetupBool at hSet ⊢
      dsimp only [List.map, List.all] at hSet ⊢
      have hDeg3True : (!((khDecodeObjsWords msTbl o3b).isEmpty && (khDecodeDiffWords lcTbl d3).isEmpty) &&
          khIntLe (-2) 3 && khIntLe 3 (Int.add (-2) (Int.ofNat 9))) = true := by
        rw [hNe3']; rfl
      rw [hDeg3True]
      exact h_drop_mid _ _ _ _ _ _ _ _ hSet

  have h_transfer_all :
      ∀ (T_prev Ta Tb : KhTangleComplex) (optHdr : Option KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ)),
        (∀ a : ℤ, khGetDiff Tb a = khGetDiff Ta a) →
        (∀ a : ℤ, khIntEq 3 a = false → khGetObjs Tb a = khGetObjs Ta a) →
        (∀ hdr : KhAttachHeader5,
          khCheckStepSetupBool Ta hdr (-2) 9 = true →
          khCheckStepSetupBool Tb hdr (-2) 9 = true) →
        (∀ (wf3 : KhWfState),
          khCheckOptHdrSetupSeg3132 T_prev Ta optHdr c win (-2) 9 [-2, -1, 0, 1, 2] wf3 = true →
          khCheckOptHdrSetupSeg3132 T_prev Tb optHdr c win (-2) 9 [-2, -1, 0, 1, 2] wf3 = true) ∧
        (∀ (hs : List ℤ) (wf_in wf_out : KhWfState),
          (∀ eh ∈ hs, khIntEq 3 eh = false) →
          khCheckOptHdrMidSeg3132 T_prev Tb optHdr c win hs wf_in wf_out =
            khCheckOptHdrMidSeg3132 T_prev Ta optHdr c win hs wf_in wf_out) ∧
        (∀ (wf6 : KhWfState) (dH6 : List ((ℕ × ℕ) × KhCobLinComb)),
          khCheckOptHdrSplitElimToTail3132 T_prev Tb optHdr c win 6 7 wf6 dH6 =
            khCheckOptHdrSplitElimToTail3132 T_prev Ta optHdr c win 6 7 wf6 dH6) := by
    intro T_prev Ta Tb optHdr c win hDf hOb hSetImp
    have h_step_eq : ∀ (hdr : KhAttachHeader5) (hs : List ℤ),
        (∀ eh ∈ hs, khIntEq 3 eh = false) →
        ∀ (isFirst : Bool) (wf : KhWfState),
          khStepWfRange T_prev Tb hdr c win isFirst hs wf =
            khStepWfRange T_prev Ta hdr c win isFirst hs wf := by
      intro hdr hs
      induction hs with
      | nil => intro _ _ _; rfl
      | cons eh rest ih =>
          intro hNo3 isFirst wf
          have hEh : khIntEq 3 eh = false := hNo3 eh (List.mem_cons.mpr (Or.inl rfl))
          have hRest : ∀ x ∈ rest, khIntEq 3 x = false :=
            fun x hx => hNo3 x (List.mem_cons.mpr (Or.inr hx))
          unfold khStepWfRange
          cases khLookupSortedObjs hdr.sortedObjs eh <;> try rfl
          cases khLookupSortedObjs hdr.sortedObjs (Int.add eh 1) <;> try rfl
          dsimp only
          cases khWfStepFromDH wf _ _ with
          | none => rfl
          | some triple =>
              rcases triple with ⟨finPrev, finObjs, wf'⟩
              dsimp only
              rw [hOb eh hEh]
              cases isFirst <;> dsimp only
              · rw [hDf (Int.sub eh 1)]
                cases (khDiffEqBool (khGetDiff Ta (Int.sub eh 1)) finPrev &&
                       khObjsEqBool (khGetObjs Ta eh) finObjs) <;> try rfl
                exact ih hRest false wf'
              · cases (finPrev.isEmpty && khObjsEqBool (khGetObjs Ta eh) finObjs) <;> try rfl
                exact ih hRest false wf'
    refine ⟨?_, ?_, ?_⟩
    · intro wf3 hSeg1
      unfold khCheckOptHdrSetupSeg3132 at hSeg1 ⊢
      cases optHdr with
      | none => cases hSeg1
      | some hdr =>
          dsimp only at hSeg1 ⊢
          cases hLk : khLookupSortedObjs hdr.sortedObjs (-2) with
          | none => rw [hLk] at hSeg1; cases hSeg1
          | some o0 =>
              rw [hLk] at hSeg1
              dsimp only at hSeg1 ⊢
              obtain ⟨hS, hR⟩ := (Bool.and_eq_true _ _).mp hSeg1
              have hNo3_init : ∀ eh ∈ ([-2, -1, 0, 1, 2] : List ℤ), khIntEq 3 eh = false := by decide
              unfold khCheckWfRangeBool at hR ⊢
              rw [h_step_eq hdr [-2, -1, 0, 1, 2] hNo3_init true _]
              exact Bool.and_eq_true _ _ |>.mpr ⟨hSetImp hdr hS, hR⟩
    · intro hs wf_in wf_out hNo3
      unfold khCheckOptHdrMidSeg3132
      cases optHdr with
      | none => rfl
      | some hdr =>
          dsimp only
          unfold khCheckWfRangeBool
          rw [h_step_eq hdr hs hNo3 false wf_in]
    · intro wf6 dH6
      unfold khCheckOptHdrSplitElimToTail3132
      cases optHdr with
      | none => rfl
      | some hdr =>
          dsimp only
          cases khLookupSortedObjs hdr.sortedObjs 6 <;> try rfl
          cases khLookupSortedObjs hdr.sortedObjs (Int.add 6 1) <;> try rfl
          dsimp only
          cases khWfStepFromDH wf6 dH6 _ with
          | none => rfl
          | some triple =>
              rcases triple with ⟨finPrev, finObjs, wf_last⟩
              dsimp only
              have h3_6 : khIntEq 3 6 = false := rfl
              have h3_7 : khIntEq 3 7 = false := rfl
              rw [hDf (Int.sub 6 1), hOb 6 h3_6]
              unfold khCheckWfTailBool
              cases khLookupSortedObjs hdr.sortedObjs 7 <;> try rfl
              dsimp only
              rw [hDf (Int.sub 7 1), hOb 7 h3_7, hDf 7]

  have h_split_leaf2 : ∀ (T31 T32v2 : KhTangleComplex) (optHdr : Option KhAttachHeader5)
      (c : Crossing) (win : Option (ℤ × ℤ)) (wf3 wf4 : KhWfState),
      (!(khGetObjs T32v2 3).isEmpty &&
       khCheckOptHdrMidSeg3132 T31 T32v2 optHdr c win [3] wf3 wf4) = true →
      (!(khGetObjs T32v2 3).isEmpty) = true ∧
      khCheckOptHdrMidSeg3132 T31 T32v2 optHdr c win [3] wf3 wf4 = true :=
    fun _ _ _ _ _ _ _ h => (Bool.and_eq_true _ _).mp h
  have hL2_pair := h_split_leaf2 piccirilloTL5Step31 piccirilloTL5Step32V2 piccirilloHdr32Opt
    piccirilloCrs32 piccirilloWin32 piccirilloWfStep32Deg_p3 piccirilloWfStep32Deg_p4 hL2

  obtain ⟨hDf32, hOb32, hSet32⟩ := h_mk10_props
    [10, 17, 31, 35, 49, 56, 61, 70, 85, 95, 100, 107] piccirilloTL5Step32DictWords
    piccirilloTL5Step32Objs_m2 piccirilloTL5Step32Diff_m2
    piccirilloTL5Step32Objs_m1 piccirilloTL5Step32Diff_m1
    piccirilloTL5Step32Objs_p0 piccirilloTL5Step32Diff_p0
    piccirilloTL5Step32Objs_p1 piccirilloTL5Step32Diff_p1
    piccirilloTL5Step32Objs_p2 piccirilloTL5Step32Diff_p2
    piccirilloTL5Step32Objs_p3 piccirilloTL5Step32Objs_p3V2 piccirilloTL5Step32Diff_p3
    piccirilloTL5Step32Objs_p4 piccirilloTL5Step32Diff_p4
    piccirilloTL5Step32Objs_p5 piccirilloTL5Step32Diff_p5
    piccirilloTL5Step32Objs_p6 piccirilloTL5Step32Diff_p6
    piccirilloTL5Step32Objs_p7 piccirilloTL5Step32Diff_p7
    piccirilloTL5Step32 piccirilloTL5Step32V2 rfl rfl hL2_pair.1

  obtain ⟨hTrSetup, hTrMid, hTrTail⟩ := h_transfer_all
    piccirilloTL5Step31 piccirilloTL5Step32 piccirilloTL5Step32V2
    piccirilloHdr32Opt piccirilloCrs32 piccirilloWin32 hDf32 hOb32 hSet32

  have h_bool_eq_mp : ∀ (a b : Bool), b = a → a = true → b = true := by
    intro a b hba ha; rw [hba]; exact ha
  have h_s32_seg1_v2 := hTrSetup piccirilloWfStep32Deg_p3 piccirillo_tl5_s32_seg1
  have h_s32_deg4_v2 : khCheckOptHdrMidSeg3132 piccirilloTL5Step31 piccirilloTL5Step32V2 piccirilloHdr32Opt
      piccirilloCrs32 piccirilloWin32 [4] piccirilloWfStep32Deg_p4 piccirilloWfStep32Deg_p5 = true :=
    h_bool_eq_mp _ _ (hTrMid [4] piccirilloWfStep32Deg_p4 piccirilloWfStep32Deg_p5 (by decide)) piccirillo_tl5_s32_deg4
  have h_s32_deg5_v2 : khCheckOptHdrMidSeg3132 piccirilloTL5Step31 piccirilloTL5Step32V2 piccirilloHdr32Opt
      piccirilloCrs32 piccirilloWin32 [5] piccirilloWfStep32Deg_p5 piccirilloWfStep32Deg_p6 = true :=
    h_bool_eq_mp _ _ (hTrMid [5] piccirilloWfStep32Deg_p5 piccirilloWfStep32Deg_p6 (by decide)) piccirillo_tl5_s32_deg5
  have h_s32_tail_v2 : khCheckOptHdrSplitElimToTail3132 piccirilloTL5Step31 piccirilloTL5Step32V2 piccirilloHdr32Opt
      piccirilloCrs32 piccirilloWin32 6 7 piccirilloWfStep32Deg_p6 piccirilloS32DH6 = true :=
    h_bool_eq_mp _ _ (hTrTail piccirilloWfStep32Deg_p6 piccirilloS32DH6) piccirillo_tl5_s32_deg6_elim_tail

  have h_wf_range :
      ∀ (T_prev T_next : KhTangleComplex) (hdr : KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ)) (isFirst : Bool)
        (hs : List ℤ) (wf_in wf_target : KhWfState),
        khCheckWfRangeBool T_prev T_next hdr c win isFirst hs wf_in wf_target = true →
        KhWfChain T_prev T_next hdr c win isFirst hs wf_in wf_target := by
    intro T_prev T_next hdr c win isFirst hs wf_in wf_target h
    unfold khCheckWfRangeBool at h
    cases hStep : khStepWfRange T_prev T_next hdr c win isFirst hs wf_in with
    | none => rw [hStep] at h; cases h
    | some wf_out =>
        rw [hStep] at h
        have hEq : wf_target = wf_out := hSpec.1.2.1 wf_target wf_out h
        rw [hEq]
        exact hSpec.2.2.2.1 T_prev T_next hdr c win isFirst hs wf_in wf_out hStep

  have h_step31_glue :
      ∀ (T_prev T_next : KhTangleComplex) (optHdr : Option KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ)) (wf4 wf6 : KhWfState),
        optHdr = khBuildAttachHeader5 T_prev c win →
        khCheckOptHdrSetupSeg3132 T_prev T_next optHdr c win (-2) 9
          [-2, -1, 0, 1, 2, 3] wf4 = true →
        khCheckOptHdrMidSeg3132 T_prev T_next optHdr c win
          [4, 5] wf4 wf6 = true →
        khCheckOptHdrTailSeg3132 T_prev T_next optHdr c win
          [6] 7 wf6 = true →
        khComplexEqBool T_next (khFastStep5 T_prev (c, win)) = true := by
    intro T_prev T_next optHdr c win wf4 wf6 hHdr h1 h2 h3
    cases optHdr with
    | none => cases h1
    | some hdr =>
        have hBuild : khBuildAttachHeader5 T_prev c win = some hdr := hHdr.symm
        dsimp only [khCheckOptHdrSetupSeg3132] at h1
        dsimp only [khCheckOptHdrMidSeg3132] at h2
        dsimp only [khCheckOptHdrTailSeg3132, khCheckWfRangeToTailBool] at h3
        cases hO0 : khLookupSortedObjs hdr.sortedObjs (-2) with
        | none => rw [hO0] at h1; cases h1
        | some o₀ =>
            rw [hO0] at h1; dsimp only at h1
            obtain ⟨hSetup, hR1⟩ := (Bool.and_eq_true _ _).mp h1
            have c1 := h_wf_range T_prev T_next hdr c win true
              [-2, -1, 0, 1, 2, 3] { prevDiff := [], currObjs := o₀, aliveTMask := none } wf4 hR1
            have c2 := h_wf_range T_prev T_next hdr c win false [4, 5] wf4 wf6 h2
            cases hS3 : khStepWfRange T_prev T_next hdr c win false [6] wf6 with
            | none => rw [hS3] at h3; cases h3
            | some wf7 =>
                rw [hS3] at h3; dsimp only at h3
                have c3 := hSpec.2.2.2.1 T_prev T_next hdr c win false [6] wf6 wf7 hS3
                have c12 := hSpec.2.2.2.2.1 T_prev T_next hdr c win true
                  [-2, -1, 0, 1, 2, 3] [4, 5]
                  { prevDiff := [], currObjs := o₀, aliveTMask := none } wf4 wf6 c1 c2
                have c123 := hSpec.2.2.2.2.1 T_prev T_next hdr c win true
                  ([-2, -1, 0, 1, 2, 3] ++ [4, 5]) [6]
                  { prevDiff := [], currObjs := o₀, aliveTMask := none } wf6 wf7 c12 c3
                exact hSpec.2.2.2.2.2 T_prev T_next hdr c win (-2) 9 o₀ wf7
                  hBuild hSetup hO0 c123 h3

  have h_step32_glue :
      ∀ (T_prev T_next : KhTangleComplex) (optHdr : Option KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ)) (wf3 wf4 wf5 wf6 : KhWfState)
        (dH6 : List ((ℕ × ℕ) × KhCobLinComb)),
        optHdr = khBuildAttachHeader5 T_prev c win →
        khCheckOptHdrSetupSeg3132 T_prev T_next optHdr c win (-2) 9
          [-2, -1, 0, 1, 2] wf3 = true →
        khCheckOptHdrMidSeg3132 T_prev T_next optHdr c win [3] wf3 wf4 = true →
        khCheckOptHdrMidSeg3132 T_prev T_next optHdr c win [4] wf4 wf5 = true →
        khCheckOptHdrMidSeg3132 T_prev T_next optHdr c win [5] wf5 wf6 = true →
        khCheckOptHdrSplitAtt3132 T_prev optHdr c win 6 wf6 dH6 = true →
        khCheckOptHdrSplitElimToTail3132 T_prev T_next optHdr c win 6 7 wf6 dH6 = true →
        khComplexEqBool T_next (khFastStep5 T_prev (c, win)) = true := by
    intro T_prev T_next optHdr c win wf3 wf4 wf5 wf6 dH6 hHdr h1 h2 h3 h4 h5 h6
    cases optHdr with
    | none => cases h1
    | some hdr =>
        have hBuild : khBuildAttachHeader5 T_prev c win = some hdr := hHdr.symm
        dsimp only [khCheckOptHdrSetupSeg3132] at h1
        dsimp only [khCheckOptHdrMidSeg3132] at h2 h3 h4
        dsimp only [khCheckOptHdrSplitAtt3132] at h5
        dsimp only [khCheckOptHdrSplitElimToTail3132] at h6
        cases hO0 : khLookupSortedObjs hdr.sortedObjs (-2) with
        | none => rw [hO0] at h1; cases h1
        | some o₀ =>
            rw [hO0] at h1; dsimp only at h1
            obtain ⟨hSetup, hR1⟩ := (Bool.and_eq_true _ _).mp h1
            have c1 := h_wf_range T_prev T_next hdr c win true
              [-2, -1, 0, 1, 2] { prevDiff := [], currObjs := o₀, aliveTMask := none } wf3 hR1
            have c2 := h_wf_range T_prev T_next hdr c win false [3] wf3 wf4 h2
            have c3 := h_wf_range T_prev T_next hdr c win false [4] wf4 wf5 h3
            have c4 := h_wf_range T_prev T_next hdr c win false [5] wf5 wf6 h4
            cases hL6 : khLookupSortedObjs hdr.sortedObjs 6 with
            | none => rw [hL6] at h5; cases h5
            | some raw6 =>
                rw [hL6] at h5 h6; dsimp only at h5
                cases hL7 : khLookupSortedObjs hdr.sortedObjs (Int.add 6 1) with
                | none => rw [hL7] at h6; cases h6
                | some raw7 =>
                    rw [hL7] at h6; dsimp only at h6
                    cases hStep6 : khWfStepFromDH wf6 dH6 raw7 with
                    | none => rw [hStep6] at h6; cases h6
                    | some out6 =>
                        rcases out6 with ⟨finPrev6, finObjs6, wf7⟩
                        rw [hStep6] at h6; dsimp only at h6
                        obtain ⟨hDiffObjs, hTail⟩ := (Bool.and_eq_true _ _).mp h6
                        obtain ⟨hDiffB, hObjsB⟩ := (Bool.and_eq_true _ _).mp hDiffObjs
                        have hdH6 : dH6 = khEvalFilteredAttach T_prev hdr c win 6 raw6.length wf6.aliveTMask :=
                          hSpec.1.2.2.2.1 _ _ h5
                        have hDiff5 : khGetDiff T_next (Int.sub 6 1) = finPrev6 :=
                          hSpec.1.2.2.2.1 _ _ hDiffB
                        have hObjs6 : khGetObjs T_next 6 = finObjs6 :=
                          hSpec.1.2.2.2.2 _ _ hObjsB
                        have c5 : KhWfChain T_prev T_next hdr c win false [6] wf6 wf7 :=
                          ⟨raw6, raw7, finPrev6, finObjs6, wf7,
                           hL6, hL7, ⟨dH6, hdH6, hStep6⟩, hDiff5, hObjs6, rfl⟩
                        have c12 := hSpec.2.2.2.2.1 T_prev T_next hdr c win true
                          [-2, -1, 0, 1, 2] [3]
                          { prevDiff := [], currObjs := o₀, aliveTMask := none } wf3 wf4 c1 c2
                        have c123 := hSpec.2.2.2.2.1 T_prev T_next hdr c win true
                          ([-2, -1, 0, 1, 2] ++ [3]) [4]
                          { prevDiff := [], currObjs := o₀, aliveTMask := none } wf4 wf5 c12 c3
                        have c1234 := hSpec.2.2.2.2.1 T_prev T_next hdr c win true
                          (([-2, -1, 0, 1, 2] ++ [3]) ++ [4]) [5]
                          { prevDiff := [], currObjs := o₀, aliveTMask := none } wf5 wf6 c123 c4
                        have c12345 := hSpec.2.2.2.2.1 T_prev T_next hdr c win true
                          ((([-2, -1, 0, 1, 2] ++ [3]) ++ [4]) ++ [5]) [6]
                          { prevDiff := [], currObjs := o₀, aliveTMask := none } wf6 wf7 c1234 c5
                        exact hSpec.2.2.2.2.2 T_prev T_next hdr c win (-2) 9 o₀ wf7
                          hBuild hSetup hO0 c12345 hTail

  have h_two_step :
      ∀ (T30 T31 T32 : KhTangleComplex) (s31 s32 : Crossing × Option (ℤ × ℤ)),
        khComplexEqBool T31 (khFastStep5 T30 s31) = true →
        khComplexEqBool T32 (khFastStep5 T31 s32) = true →
        khComplexEqBool T32 (khFastStep5 (khFastStep5 T30 s31) s32) = true := by
    intro T30 T31 T32 s31 s32 e31 e32
    rw [← hSpec.1.1 T31 (khFastStep5 T30 s31) e31]
    exact e32

  exact h_two_step
    piccirilloTL5Step30 piccirilloTL5Step31 piccirilloTL5Step32V2
    (piccirilloCrs31, piccirilloWin31) (piccirilloCrs32, piccirilloWin32)
    (h_step31_glue piccirilloTL5Step30 piccirilloTL5Step31 piccirilloHdr31Opt
      piccirilloCrs31 piccirilloWin31 piccirilloWfStep31Deg_p4 piccirilloWfStep31Deg_p6
      rfl hL1 piccirillo_tl5_s31_seg2 piccirillo_tl5_s31_seg3_tail)
    (h_step32_glue piccirilloTL5Step31 piccirilloTL5Step32V2 piccirilloHdr32Opt
      piccirilloCrs32 piccirilloWin32
      piccirilloWfStep32Deg_p3 piccirilloWfStep32Deg_p4 piccirilloWfStep32Deg_p5 piccirilloWfStep32Deg_p6
      piccirilloS32DH6
      rfl h_s32_seg1_v2 hL2_pair.2 h_s32_deg4_v2
      h_s32_deg5_v2 piccirillo_tl5_s32_deg6_att h_s32_tail_v2)

