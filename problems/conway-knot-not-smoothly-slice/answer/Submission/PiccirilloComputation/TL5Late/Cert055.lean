import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert024
import Submission.PiccirilloComputation.TL5Late.Cert054

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_deg_m3_to_3 : KhStepLocalitySpec →
    KhWfChain piccirilloTL5Step35 piccirilloTL5Step36 piccirilloS36Hdr
      piccirilloS36Crs piccirilloS36Win true [-3, -2, -1, 0, 1, 2, 3]
      piccirilloS36WfInit piccirilloWfStep36Deg_p4 :=
by
  
  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    intro b hb
    interval_cases b <;> rfl
  have h_ble16_f : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    omega
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_recon : ∀ n : ℕ,
      Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro k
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
    intro fuel
    induction fuel with
    | zero =>
        intro n
        rfl
    | succ fuel ih =>
        intro n
        unfold khEvalNatHexFast
        cases h16 : Nat.ble 16 n
        · exact congrArg some (h_nib n (h_ble16_f n h16))
        · dsimp only
          rw [ih (Nat.shiftRight n 4), h_nib (Nat.land n 15) (h_land15 n)]
          exact congrArg some (h_recon n)
  have h_rNat_tot : ∀ n : ℕ, khReifyNat n = some n := by
    intro n
    unfold khReifyNat
    cases h16 : Nat.ble 16 n
    · exact congrArg some (h_nib n (h_ble16_f n h16))
    · exact h_hex_tot 8 n
  have h_rRev_tot : ∀ {α : Type} (ra : α → Option α),
      (∀ x, ra x = some x) →
      ∀ (xs acc : List α), khReifyRevAux ra xs acc = some (xs.reverse ++ acc) := by
    intro α ra hra xs
    induction xs with
    | nil =>
        intro acc
        simp [khReifyRevAux]
    | cons x xs ih =>
        intro acc
        unfold khReifyRevAux
        rw [hra x]
        dsimp only
        rw [ih (x :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]
  have h_rList_tot : ∀ {α : Type} (ra : α → Option α),
      (∀ x, ra x = some x) →
      ∀ (xs : List α), khReifyList ra xs = some xs := by
    intro α ra hra xs
    unfold khReifyList
    rw [h_rRev_tot ra hra xs []]
    dsimp only
    rw [List.append_nil, h_rRev_tot some (fun _ => rfl) xs.reverse [],
        List.append_nil, List.reverse_reverse]
  have h_rPair_tot : ∀ {α β : Type} (ra : α → Option α) (rb : β → Option β),
      (∀ a, ra a = some a) → (∀ b, rb b = some b) →
      ∀ (p : α × β), khReifyPair ra rb p = some p := by
    rintro α β ra rb hra hrb ⟨a, b⟩
    unfold khReifyPair
    dsimp only
    rw [hra a, hrb b]
  have h_rfEdgeL_tot : ∀ xs : List ((ℕ × ℕ) × KhCobLinComb),
      khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)) xs =
        some xs :=
    h_rList_tot _ (h_rPair_tot _ _ (h_rPair_tot _ _ h_rNat_tot h_rNat_tot)
      (h_rList_tot some (fun _ => rfl)))

  
  have h_wf_eq_tmask : ∀ (wf : KhWfState) (ws : List ℕ) (tm : ℕ),
      wf = khDecodeWfState ws tm → wf.aliveTMask = some tm := by
    intro wf ws tm h
    rw [h]
    unfold khDecodeWfState
    cases khDecodeWavefrontWords ws
    rfl

  have h_master :
      ∀ (hSpec : KhStepLocalitySpec)
        (T_prev T_next : KhTangleComplex)
        (hdr : KhAttachHeader5) (c : Crossing) (win : Option (ℤ × ℤ))
        (wf_init wf_p0 wf_p1 wf_p2 wf_p3 wf_p4 : KhWfState)
        (tmOpt1 tmOpt2 tmOpt3 : Option ℕ)
        (att2_mid att3_mid : KhAttachSliceState)
        (dH1 dH2 dH3 : List ((ℕ × ℕ) × KhCobLinComb))
        (e2_45 e3_32 e3_78 e3_103 : KhElimLoopState),
      wf_p1.aliveTMask = tmOpt1 →
      wf_p2.aliveTMask = tmOpt2 →
      wf_p3.aliveTMask = tmOpt3 →
      khCheckWfRangeBool T_prev T_next hdr c win true [-3, -2, -1] wf_init wf_p0 = true →
      khCheckWfRangeBool T_prev T_next hdr c win false [0] wf_p0 wf_p1 = true →
      piccirilloS36M3To3_CheckAttach T_prev hdr c win 1 tmOpt1 dH1 = true →
      piccirilloS36R2_CheckSingleElim T_next hdr 1 wf_p1 dH1 wf_p2 = true →
      piccirilloS36R2_CheckAttachPart1 T_prev hdr 2 600 att2_mid = true →
      piccirilloS36R2_CheckAttachPart2 T_prev hdr 2 600 tmOpt2 att2_mid dH2 = true →
      piccirilloS36M3To3_CheckLoadAndFuel hdr 2 wf_p2 dH2 45 e2_45 = true →
      piccirilloS36M3To3_CheckFuelFinish T_next hdr 2 wf_p2 45 585 e2_45 wf_p3 = true →
      piccirilloS36R2_CheckAttachPart1 T_prev hdr 3 1100 att3_mid = true →
      piccirilloS36R2_CheckAttachPart2 T_prev hdr 3 1100 tmOpt3 att3_mid dH3 = true →
      piccirilloS36M3To3_CheckLoadAndFuel hdr 3 wf_p3 dH3 32 e3_32 = true →
      piccirilloS36M3To3_CheckFuelStep hdr 3 wf_p3 46 e3_32 e3_78 = true →
      piccirilloS36M3To3_CheckFuelStep hdr 3 wf_p3 25 e3_78 e3_103 = true →
      piccirilloS36M3To3_CheckFuelFinish T_next hdr 3 wf_p3 103 735 e3_103 wf_p4 = true →
      KhWfChain T_prev T_next hdr c win true [-3, -2, -1, 0, 1, 2, 3] wf_init wf_p4 := by
    intro hSpec T_prev T_next hdr c win
      wf_init wf_p0 wf_p1 wf_p2 wf_p3 wf_p4
      tmOpt1 tmOpt2 tmOpt3 att2_mid att3_mid dH1 dH2 dH3 e2_45 e3_32 e3_78 e3_103
      wt1 wt2 wt3
      L_lo L_0 L_1a L_1e L_2a1 L_2a2 L_2e1 L_2e2 L_3a1 L_3a2 L_3e1 L_3e2 L_3e3 L_3e4
    have h_not_true : ∀ b : Bool, (!b) = true → b = false := by
      intro b h
      cases b
      · rfl
      · cases h
    have h_range_to_chain :
        ∀ (isFirst : Bool) (hs : List ℤ) (wf_in wf_exp : KhWfState),
        khCheckWfRangeBool T_prev T_next hdr c win isFirst hs wf_in wf_exp = true →
        KhWfChain T_prev T_next hdr c win isFirst hs wf_in wf_exp := by
      intro isFirst hs wf_in wf_exp hOk
      unfold khCheckWfRangeBool at hOk
      cases hR : khStepWfRange T_prev T_next hdr c win isFirst hs wf_in with
      | none => rw [hR] at hOk; cases hOk
      | some wf_out =>
          rw [hR] at hOk
          dsimp only at hOk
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
      rw [hNE]
      dsimp only
      rw [h_rfEdgeL_tot dH]
      dsimp only
      rw [hdH_ne, hCore]
    have h_deg_single_elim :
        ∀ (eh : ℤ) (tmOpt : Option ℕ) (wf_in wf_out : KhWfState)
          (dH : List ((ℕ × ℕ) × KhCobLinComb)),
        wf_in.aliveTMask = tmOpt →
        piccirilloS36M3To3_CheckAttach T_prev hdr c win eh tmOpt dH = true →
        piccirilloS36R2_CheckSingleElim T_next hdr eh wf_in dH wf_out = true →
        KhWfChain T_prev T_next hdr c win false [eh] wf_in wf_out := by
      intro eh tmOpt wf_in wf_out dH wt hAtt hSE
      unfold piccirilloS36M3To3_CheckAttach at hAtt
      cases hCurr : khLookupSortedObjs hdr.sortedObjs eh with
      | none => rw [hCurr] at hAtt; cases hAtt
      | some rawCurr =>
          rw [hCurr] at hAtt
          dsimp only at hAtt
          have hdH : dH = khEvalFilteredAttach T_prev hdr c win eh rawCurr.length wf_in.aliveTMask := by
            rw [wt]
            exact hSpec.1.2.2.2.1 _ _ hAtt
          unfold piccirilloS36R2_CheckSingleElim at hSE
          cases hNext : khLookupSortedObjs hdr.sortedObjs (Int.add eh 1) with
          | none => rw [hNext] at hSE; cases hSE
          | some rawNext =>
              rw [hNext] at hSE
              dsimp only at hSE
              cases hStep : khWfStepFromDH wf_in dH rawNext with
              | none => rw [hStep] at hSE; cases hSE
              | some triple =>
                  rcases triple with ⟨finPrev, finObjs, wf_act⟩
                  rw [hStep] at hSE
                  dsimp only at hSE
                  rcases (Bool.and_eq_true _ _).mp hSE with ⟨hDO_b, hWf_b⟩
                  rcases (Bool.and_eq_true _ _).mp hDO_b with ⟨hDiff_b, hObjs_b⟩
                  rw [← hSpec.1.2.1 wf_out wf_act hWf_b] at hStep
                  exact ⟨rawCurr, rawNext, finPrev, finObjs, wf_out,
                    hCurr, hNext, ⟨dH, hdH, hStep⟩,
                    hSpec.1.2.2.2.1 _ _ hDiff_b,
                    hSpec.1.2.2.2.2 _ _ hObjs_b,
                    rfl⟩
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
          rw [hSt1] at hA1_m
          dsimp only at hA1_m
          cases hHf1 : khRunAttachHfSlice hdr nh ((khGetDiff T_prev (Int.sub nh hdr.h0)).take kSplit) st1 with
          | none => rw [hHf1] at hA1_m; cases hA1_m
          | some st_mid_out =>
              rw [hHf1] at hA1_m
              dsimp only at hA1_m
              rw [← hSpec.2.1.1 st_mid st_mid_out hA1_m] at hHf1
              unfold piccirilloS36R2_CheckAttachPart2 at hA2
              cases hCurr : khLookupSortedObjs hdr.sortedObjs nh with
              | none => rw [hCurr] at hA2; cases hA2
              | some rawCurr =>
                  rw [hCurr] at hA2
                  dsimp only at hA2
                  cases hHf2 : khRunAttachHfSlice hdr nh ((khGetDiff T_prev (Int.sub nh hdr.h0)).drop kSplit) st_mid with
                  | none => rw [hHf2] at hA2; cases hA2
                  | some st2 =>
                      rw [hHf2] at hA2
                      dsimp only at hA2
                      cases hFin : khFinishAttachFromState hdr nh rawCurr.length tmOpt st2 with
                      | none => rw [hFin] at hA2; cases hA2
                      | some dH_out =>
                          rw [hFin] at hA2
                          dsimp only at hA2
                          rw [← hSpec.1.2.2.2.1 dH_exp dH_out hA2, ← wt] at hFin
                          have hHfFull : khRunAttachHfSlice hdr nh (khGetDiff T_prev (Int.sub nh hdr.h0)) st1 = some st2 := by
                            rw [← List.take_append_drop kSplit (khGetDiff T_prev (Int.sub nh hdr.h0)),
                                hSpec.2.1.2.1 hdr nh _ _ st1 hMids,
                                hHf1]
                            exact hHf2
                          exact ⟨rawCurr, rfl,
                            (hSpec.2.1.2.2 T_prev hdr c win nh rawCurr.length wf_in.aliveTMask st1 st2 dH_exp
                              hMids hSt1 hHfFull hFin).symm⟩
    have h_deg_2chunk_sliced :
        ∀ (eh : ℤ) (kSplit f1 f2 : ℕ) (tmOpt : Option ℕ)
          (wf_in wf_out : KhWfState) (st_mid : KhAttachSliceState)
          (dH : List ((ℕ × ℕ) × KhCobLinComb)) (st1 : KhElimLoopState),
        wf_in.aliveTMask = tmOpt →
        piccirilloS36R2_CheckAttachPart1 T_prev hdr eh kSplit st_mid = true →
        piccirilloS36R2_CheckAttachPart2 T_prev hdr eh kSplit tmOpt st_mid dH = true →
        piccirilloS36M3To3_CheckLoadAndFuel hdr eh wf_in dH f1 st1 = true →
        piccirilloS36M3To3_CheckFuelFinish T_next hdr eh wf_in f1 f2 st1 wf_out = true →
        KhWfChain T_prev T_next hdr c win false [eh] wf_in wf_out := by
      intro eh kSplit f1 f2 tmOpt wf_in wf_out st_mid dH st1 wt hA1 hA2 hLF hFF
      obtain ⟨rawCurr, hCurr, hdH⟩ := h_sliced_attach eh kSplit tmOpt wf_in st_mid dH wt hA1 hA2
      unfold piccirilloS36M3To3_CheckLoadAndFuel at hLF
      unfold piccirilloS36M3To3_CheckFuelFinish at hFF
      cases hNext : khLookupSortedObjs hdr.sortedObjs (Int.add eh 1) with
      | none => rw [hNext] at hLF; cases hLF
      | some rawNext =>
          rw [hNext] at hLF hFF
          dsimp only at hLF hFF
          rcases (Bool.and_eq_true _ _).mp hLF with ⟨hLF_a, hLF_m⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hLF_a, hLenT_b⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hLF_a, hLenS_b⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hNE_b, hdH_ne_b⟩
          have hNE : (wf_in.currObjs.isEmpty || rawNext.isEmpty) = false := h_not_true _ hNE_b
          have hdH_ne : dH.isEmpty = false := h_not_true _ hdH_ne_b
          have hLenS : wf_in.currObjs.length ≤ 4096 := Nat.ble_eq.mp hLenS_b
          have hLenT : rawNext.length ≤ 4096 := Nat.ble_eq.mp hLenT_b
          rcases (Bool.and_eq_true _ _).mp hFF with ⟨hFuel_b, hFF_m⟩
          have hFuel : f1 + f2 = 2 * min wf_in.currObjs.length rawNext.length + 4 :=
            Nat.beq_eq.mp hFuel_b
          cases hInt : khInternElimPair wf_in.currObjs rawNext with
          | none => rw [hInt] at hLF_m; cases hLF_m
          | some quad =>
              rcases quad with ⟨cnt, mVec, idHVec, idH1Vec⟩
              cases hOrd : khBuildSTrieOrder wf_in.currObjs.length with
              | none => rw [hInt, hOrd] at hLF_m; cases hLF_m
              | some sOrd =>
                  rw [hInt, hOrd] at hLF_m hFF_m
                  dsimp only at hLF_m hFF_m
                  cases hLoad : khLoadDHSlice wf_in.currObjs.length rawNext.length idHVec idH1Vec dH
                      (khEmptyElimLoopState wf_in.currObjs.length rawNext.length) with
                  | none => rw [hLoad] at hLF_m; cases hLF_m
                  | some st0 =>
                      rw [hLoad] at hLF_m
                      dsimp only at hLF_m
                      cases hR1 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f1 st0 with
                      | none => rw [hR1] at hLF_m; cases hLF_m
                      | some st1_out =>
                          rw [hR1] at hLF_m
                          dsimp only at hLF_m
                          rw [← hSpec.2.2.1.1 st1 st1_out hLF_m] at hR1
                          cases hR2 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f2 st1 with
                          | none => rw [hR2] at hFF_m; cases hFF_m
                          | some st_fin =>
                              rw [hR2] at hFF_m
                              dsimp only at hFF_m
                              rcases hFin : khFinishElimToWfStep wf_in rawNext sOrd st_fin with
                                ⟨finPrev, finObjs, wf_actual⟩
                              rw [hFin] at hFF_m
                              dsimp only at hFF_m
                              rcases (Bool.and_eq_true _ _).mp hFF_m with ⟨hDO_b, hWf_b⟩
                              rcases (Bool.and_eq_true _ _).mp hDO_b with ⟨hDiff_b, hObjs_b⟩
                              rw [← hSpec.1.2.1 wf_out wf_actual hWf_b] at hFin
                              have hRunTot : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec
                                  (2 * min wf_in.currObjs.length rawNext.length + 4) st0 = some st_fin := by
                                rw [← hFuel,
                                    hSpec.2.2.1.2.2.1 wf_in.currObjs rawNext cnt mVec idHVec idH1Vec sOrd f1 f2 st0 hInt,
                                    hR1]
                                exact hR2
                              have hCore := hSpec.2.2.1.2.2.2 wf_in.currObjs rawNext dH
                                cnt mVec idHVec idH1Vec sOrd st0 st_fin
                                hLenS hLenT hInt hOrd hLoad hRunTot
                              have hStep : khWfStepFromDH wf_in dH rawNext = some (finPrev, finObjs, wf_out) := by
                                rw [h_core_to_wfStep wf_in dH rawNext sOrd st_fin hNE hdH_ne hCore, hFin]
                              exact ⟨rawCurr, rawNext, finPrev, finObjs, wf_out,
                                hCurr, hNext, ⟨dH, hdH, hStep⟩,
                                hSpec.1.2.2.2.1 _ _ hDiff_b,
                                hSpec.1.2.2.2.2 _ _ hObjs_b,
                                rfl⟩
    have h_deg_4chunk_sliced :
        ∀ (eh : ℤ) (kSplit f1 f2 f12 f3 f123 f4 : ℕ) (tmOpt : Option ℕ)
          (wf_in wf_out : KhWfState) (st_mid : KhAttachSliceState)
          (dH : List ((ℕ × ℕ) × KhCobLinComb)) (st1 st2 st3 : KhElimLoopState),
        f1 + f2 = f12 →
        f12 + f3 = f123 →
        wf_in.aliveTMask = tmOpt →
        piccirilloS36R2_CheckAttachPart1 T_prev hdr eh kSplit st_mid = true →
        piccirilloS36R2_CheckAttachPart2 T_prev hdr eh kSplit tmOpt st_mid dH = true →
        piccirilloS36M3To3_CheckLoadAndFuel hdr eh wf_in dH f1 st1 = true →
        piccirilloS36M3To3_CheckFuelStep hdr eh wf_in f2 st1 st2 = true →
        piccirilloS36M3To3_CheckFuelStep hdr eh wf_in f3 st2 st3 = true →
        piccirilloS36M3To3_CheckFuelFinish T_next hdr eh wf_in f123 f4 st3 wf_out = true →
        KhWfChain T_prev T_next hdr c win false [eh] wf_in wf_out := by
      intro eh kSplit f1 f2 f12 f3 f123 f4 tmOpt wf_in wf_out st_mid dH st1 st2 st3
        hf12 hf123 wt hA1 hA2 hLF hFS1 hFS2 hFF
      obtain ⟨rawCurr, hCurr, hdH⟩ := h_sliced_attach eh kSplit tmOpt wf_in st_mid dH wt hA1 hA2
      unfold piccirilloS36M3To3_CheckLoadAndFuel at hLF
      unfold piccirilloS36M3To3_CheckFuelStep at hFS1 hFS2
      unfold piccirilloS36M3To3_CheckFuelFinish at hFF
      cases hNext : khLookupSortedObjs hdr.sortedObjs (Int.add eh 1) with
      | none => rw [hNext] at hLF; cases hLF
      | some rawNext =>
          rw [hNext] at hLF hFS1 hFS2 hFF
          dsimp only at hLF hFS1 hFS2 hFF
          rcases (Bool.and_eq_true _ _).mp hLF with ⟨hLF_a, hLF_m⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hLF_a, hLenT_b⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hLF_a, hLenS_b⟩
          rcases (Bool.and_eq_true _ _).mp hLF_a with ⟨hNE_b, hdH_ne_b⟩
          have hNE : (wf_in.currObjs.isEmpty || rawNext.isEmpty) = false := h_not_true _ hNE_b
          have hdH_ne : dH.isEmpty = false := h_not_true _ hdH_ne_b
          have hLenS : wf_in.currObjs.length ≤ 4096 := Nat.ble_eq.mp hLenS_b
          have hLenT : rawNext.length ≤ 4096 := Nat.ble_eq.mp hLenT_b
          rcases (Bool.and_eq_true _ _).mp hFF with ⟨hFuel_b, hFF_m⟩
          have hFuel : f123 + f4 = 2 * min wf_in.currObjs.length rawNext.length + 4 :=
            Nat.beq_eq.mp hFuel_b
          cases hInt : khInternElimPair wf_in.currObjs rawNext with
          | none => rw [hInt] at hLF_m; cases hLF_m
          | some quad =>
              rcases quad with ⟨cnt, mVec, idHVec, idH1Vec⟩
              cases hOrd : khBuildSTrieOrder wf_in.currObjs.length with
              | none => rw [hInt, hOrd] at hLF_m; cases hLF_m
              | some sOrd =>
                  rw [hInt, hOrd] at hLF_m hFS1 hFS2 hFF_m
                  dsimp only at hLF_m hFS1 hFS2 hFF_m
                  cases hLoad : khLoadDHSlice wf_in.currObjs.length rawNext.length idHVec idH1Vec dH
                      (khEmptyElimLoopState wf_in.currObjs.length rawNext.length) with
                  | none => rw [hLoad] at hLF_m; cases hLF_m
                  | some st0 =>
                      rw [hLoad] at hLF_m
                      dsimp only at hLF_m
                      cases hR1 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f1 st0 with
                      | none => rw [hR1] at hLF_m; cases hLF_m
                      | some st1_out =>
                          rw [hR1] at hLF_m
                          dsimp only at hLF_m
                          rw [← hSpec.2.2.1.1 st1 st1_out hLF_m] at hR1
                          cases hR2 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f2 st1 with
                          | none => rw [hR2] at hFS1; cases hFS1
                          | some st2_out =>
                              rw [hR2] at hFS1
                              dsimp only at hFS1
                              rw [← hSpec.2.2.1.1 st2 st2_out hFS1] at hR2
                              cases hR3 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f3 st2 with
                              | none => rw [hR3] at hFS2; cases hFS2
                              | some st3_out =>
                                  rw [hR3] at hFS2
                                  dsimp only at hFS2
                                  rw [← hSpec.2.2.1.1 st3 st3_out hFS2] at hR3
                                  cases hR4 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f4 st3 with
                                  | none => rw [hR4] at hFF_m; cases hFF_m
                                  | some st_fin =>
                                      rw [hR4] at hFF_m
                                      dsimp only at hFF_m
                                      rcases hFin : khFinishElimToWfStep wf_in rawNext sOrd st_fin with
                                        ⟨finPrev, finObjs, wf_actual⟩
                                      rw [hFin] at hFF_m
                                      dsimp only at hFF_m
                                      rcases (Bool.and_eq_true _ _).mp hFF_m with ⟨hDO_b, hWf_b⟩
                                      rcases (Bool.and_eq_true _ _).mp hDO_b with ⟨hDiff_b, hObjs_b⟩
                                      rw [← hSpec.1.2.1 wf_out wf_actual hWf_b] at hFin
                                      have hR12 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f12 st0 = some st2 := by
                                        rw [← hf12,
                                            hSpec.2.2.1.2.2.1 wf_in.currObjs rawNext cnt mVec idHVec idH1Vec sOrd f1 f2 st0 hInt,
                                            hR1]
                                        exact hR2
                                      have hR123 : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec f123 st0 = some st3 := by
                                        rw [← hf123,
                                            hSpec.2.2.1.2.2.1 wf_in.currObjs rawNext cnt mVec idHVec idH1Vec sOrd f12 f3 st0 hInt,
                                            hR12]
                                        exact hR3
                                      have hRunTot : khRunElimFuelChunk wf_in.currObjs.length sOrd mVec idHVec idH1Vec
                                          (2 * min wf_in.currObjs.length rawNext.length + 4) st0 = some st_fin := by
                                        rw [← hFuel,
                                            hSpec.2.2.1.2.2.1 wf_in.currObjs rawNext cnt mVec idHVec idH1Vec sOrd f123 f4 st0 hInt,
                                            hR123]
                                        exact hR4
                                      have hCore := hSpec.2.2.1.2.2.2 wf_in.currObjs rawNext dH
                                        cnt mVec idHVec idH1Vec sOrd st0 st_fin
                                        hLenS hLenT hInt hOrd hLoad hRunTot
                                      have hStep : khWfStepFromDH wf_in dH rawNext = some (finPrev, finObjs, wf_out) := by
                                        rw [h_core_to_wfStep wf_in dH rawNext sOrd st_fin hNE hdH_ne hCore, hFin]
                                      exact ⟨rawCurr, rawNext, finPrev, finObjs, wf_out,
                                        hCurr, hNext, ⟨dH, hdH, hStep⟩,
                                        hSpec.1.2.2.2.1 _ _ hDiff_b,
                                        hSpec.1.2.2.2.2 _ _ hObjs_b,
                                        rfl⟩
    have c_lo : KhWfChain T_prev T_next hdr c win true [-3, -2, -1] wf_init wf_p0 :=
      h_range_to_chain true [-3, -2, -1] wf_init wf_p0 L_lo
    have c_0 : KhWfChain T_prev T_next hdr c win false [0] wf_p0 wf_p1 :=
      h_range_to_chain false [0] wf_p0 wf_p1 L_0
    have c_1 : KhWfChain T_prev T_next hdr c win false [1] wf_p1 wf_p2 :=
      h_deg_single_elim 1 tmOpt1 wf_p1 wf_p2 dH1 wt1 L_1a L_1e
    have c_2 : KhWfChain T_prev T_next hdr c win false [2] wf_p2 wf_p3 :=
      h_deg_2chunk_sliced 2 600 45 585 tmOpt2 wf_p2 wf_p3 att2_mid dH2 e2_45 wt2 L_2a1 L_2a2 L_2e1 L_2e2
    have c_3 : KhWfChain T_prev T_next hdr c win false [3] wf_p3 wf_p4 :=
      h_deg_4chunk_sliced 3 1100 32 46 78 25 103 735 tmOpt3 wf_p3 wf_p4 att3_mid dH3 e3_32 e3_78 e3_103
        rfl rfl wt3 L_3a1 L_3a2 L_3e1 L_3e2 L_3e3 L_3e4
    have c_lo_0 : KhWfChain T_prev T_next hdr c win true [-3, -2, -1, 0] wf_init wf_p1 :=
      hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-3, -2, -1] [0] wf_init wf_p0 wf_p1 c_lo c_0
    have c_lo_1 : KhWfChain T_prev T_next hdr c win true [-3, -2, -1, 0, 1] wf_init wf_p2 :=
      hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-3, -2, -1, 0] [1] wf_init wf_p1 wf_p2 c_lo_0 c_1
    have c_lo_2 : KhWfChain T_prev T_next hdr c win true [-3, -2, -1, 0, 1, 2] wf_init wf_p3 :=
      hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-3, -2, -1, 0, 1] [2] wf_init wf_p2 wf_p3 c_lo_1 c_2
    exact hSpec.2.2.2.2.1 T_prev T_next hdr c win true [-3, -2, -1, 0, 1, 2] [3] wf_init wf_p3 wf_p4 c_lo_2 c_3

  intro hSpec
  exact h_master hSpec
    piccirilloTL5Step35 piccirilloTL5Step36
    piccirilloS36Hdr piccirilloS36Crs piccirilloS36Win
    piccirilloS36WfInit piccirilloS36R2WfDeg_p0
    piccirilloWfStep36Deg_p1 piccirilloWfStep36Deg_p2
    piccirilloWfStep36Deg_p3 piccirilloWfStep36Deg_p4
    (some piccirilloWfStep36Deg_p1AliveTMask)
    (some piccirilloWfStep36Deg_p2AliveTMask)
    (some piccirilloWfStep36Deg_p3AliveTMask)
    piccirilloS36R2H2AttMid piccirilloS36R2H3AttMid
    piccirilloS36R2DH1 piccirilloS36DH2 piccirilloS36DH3
    piccirilloS36E2St45 piccirilloS36R2E3St32 piccirilloS36R2E3St78 piccirilloS36R2E3St103
    (h_wf_eq_tmask piccirilloWfStep36Deg_p1 piccirilloWfStep36Deg_p1Words piccirilloWfStep36Deg_p1AliveTMask rfl)
    (h_wf_eq_tmask piccirilloWfStep36Deg_p2 piccirilloWfStep36Deg_p2Words piccirilloWfStep36Deg_p2AliveTMask rfl)
    (h_wf_eq_tmask piccirilloWfStep36Deg_p3 piccirilloWfStep36Deg_p3Words piccirilloWfStep36Deg_p3AliveTMask rfl)
    piccirillo_s36_r2_wf_m3_to_m1
    piccirillo_s36_r2_wf_deg0
    piccirillo_s36_r2_deg1_attach
    piccirillo_s36_r2_deg1_elim
    piccirillo_s36_r2_deg2_att_part1
    piccirillo_s36_r2_deg2_att_part2
    piccirillo_s36_m3_to_3_leaf_04_elim2a
    piccirillo_s36_m3_to_3_leaf_05_elim2b
    piccirillo_s36_r2_deg3_att_part1
    piccirillo_s36_r2_deg3_att_part2
    piccirillo_s36_r2_deg3_elim_a
    piccirillo_s36_r2_deg3_elim_b
    piccirillo_s36_r2_deg3_elim_c
    piccirillo_s36_r2_deg3_elim_d

