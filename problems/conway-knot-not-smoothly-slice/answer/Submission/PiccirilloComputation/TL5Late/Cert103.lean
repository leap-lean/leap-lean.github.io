import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert062
import Submission.PiccirilloComputation.TL5Late.Cert101

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step37_deg3_attach : KhStepLocalitySpec →
    khEvalFilteredAttach piccirilloTL5Step36V2 piccirilloS37V2_Hdr
      piccirilloStep37V2_C piccirilloStep37V2_Win 3
      (piccirilloS37V2_RawObjs 3).length
      (piccirilloS37V2_WfAliveTMask piccirilloWfStep37V2_p3) =
    piccirilloS37V2_DH3 :=
by
  have _h_hash : piccirilloS37V2_S7b_HashOk = true := by decide +kernel
  have hL01 : piccirilloS37V2_S7b_Leaf01 = true := piccirillo_s37_v2_s7b_leaf_01
  have hL02 : piccirilloS37V2_S7b_Leaf02 = true := piccirillo_s37_v2_s7b_leaf_02
  have hL03 : piccirilloS37V2_S7b_Leaf03 = true := piccirillo_s37_v2_s7b_leaf_03
  have hL04 : piccirilloS37V2_S7b_Leaf04 = true := piccirillo_s37_v2_s7b_leaf_04
  have hL05 : piccirilloS37V2_S7b_Leaf05 = true := piccirillo_s37_v2_s7b_leaf_05
  have hL06 : piccirilloS37V2_S7b_Leaf06 = true := piccirillo_s37_v2_s7b_leaf_06
  have hL07 : piccirilloS37V2_S7b_Leaf07 = true := piccirillo_s37_v2_s7b_leaf_07
  have hL08 : piccirilloS37V2_S7b_Leaf08 = true := piccirillo_s37_v2_s7b_leaf_08
  have hL09 : piccirilloS37V2_S7b_Leaf09 = true := piccirillo_s37_v2_s7b_leaf_09
  have hL10 : piccirilloS37V2_S7b_Leaf10 = true := piccirillo_s37_v2_s7b_leaf_10
  have hL11 : piccirilloS37V2_S7b_Leaf11 = true := piccirillo_s37_v2_s7b_leaf_11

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
  have h_rfEdgeL_tot : ∀ xs : List ((ℕ × ℕ) × KhCobLinComb),
      khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)) xs =
        some xs :=
    h_rList_tot _ (h_rPair_tot _ _ (h_rPair_tot _ _ h_rNat_tot h_rNat_tot)
      (h_rList_tot some (fun _ => rfl)))

  have h_wf_tmask : ∀ (wf : KhWfState) (ws : List ℕ) (tm : ℕ),
      wf = khDecodeWfState ws tm → piccirilloS37V2_WfAliveTMask wf = some tm := by
    intro wf ws tm h; rw [h]; unfold piccirilloS37V2_WfAliveTMask khDecodeWfState
    cases khDecodeWavefrontWords ws; rfl

  have h_extr_append : ∀ (rv3 : KhVec4096 (KhNatTrie ℕ)) (tMap : KhNatTrie ℕ) (A B : List (ℕ × Bool)),
      khExtractFilteredAttachSlice rv3 tMap A ++ khExtractFilteredAttachSlice rv3 tMap B =
        khExtractFilteredAttachSlice rv3 tMap (A ++ B) := by
    intro rv3 tMap A B
    unfold khExtractFilteredAttachSlice
    rw [← List.filterMap_append, ← List.flatMap_append]

  have h_list3 : ∀ {α : Type} (L : List α),
      L.take 270 ++ ((L.drop 270).take 298 ++ L.drop 568) = L := by
    intro α L
    have h2 : (L.drop 270).take 298 ++ L.drop 568 = L.drop 270 :=
      List.drop_take_append_drop L 270 298
    rw [h2, List.take_append_drop]

  have h_sad_bridge : ∀ (hdr : KhAttachHeader5) (nh : ℤ) (nO_raw msk : ℕ)
      (st : KhAttachSliceState) (rv3 : KhVec4096 (KhNatTrie ℕ)) (actNs3 : KhNatTrie Bool),
      khRunAttachSaddleStep hdr nh st = some (rv3, actNs3) →
      khFinishAttachFromState hdr nh nO_raw (some msk) st =
        some (khExtractFilteredAttachSlice rv3 (khBuildTMaskMap nO_raw msk) (khTrieToList actNs3)) := by
    intro hdr nh nO_raw msk st rv3 actNs3 hsad
    unfold khRunAttachSaddleStep at hsad
    unfold khFinishAttachFromState
    dsimp only at hsad ⊢
    cases h_iw : (khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with
    | mk iwF_hf iwT_hf =>
        rw [h_iw] at hsad; dsimp only at hsad ⊢
        cases h_b : (Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0)
        · rw [h_b] at hsad; dsimp only at hsad ⊢
          cases h_mw : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with
          | mk nO_hf mw_hf =>
              rw [h_mw] at hsad; dsimp only at hsad ⊢
              cases h_loop : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 st.1 st.2 .empty with
              | none => rw [h_loop] at hsad; cases hsad
              | some trip =>
                  rcases trip with ⟨rv3', actNs3', sadC3⟩
                  rw [h_loop] at hsad; dsimp only at hsad ⊢
                  have hinj := Option.some.inj hsad
                  have hrv : rv3' = rv3 := congrArg Prod.fst hinj
                  have hact : actNs3' = actNs3 := congrArg Prod.snd hinj
                  rw [hrv, hact, h_rfEdgeL_tot]
                  unfold khFilterDiffByTMask khBuildTMaskMap khExtractFilteredAttachSlice
                  cases khFoldlOpt (khReifyPair khReifyTrie khReifyNat)
                    (fun acc t =>
                      match acc with
                      | (mp, cnt) =>
                          match Nat.beq (Nat.land (Nat.shiftRight msk t) 1) 1 with
                          | true => (khStrictSet khReifyNat mp t (some cnt), Nat.add cnt 1)
                          | false => (mp, cnt)) (.empty, 0) (List.range nO_raw)
                  rfl
        · rw [h_b] at hsad; dsimp only at hsad ⊢
          have hinj := Option.some.inj hsad
          have hrv : st.1 = rv3 := congrArg Prod.fst hinj
          have hact : st.2 = actNs3 := congrArg Prod.snd hinj
          rw [hrv, hact, h_rfEdgeL_tot]
          unfold khFilterDiffByTMask khBuildTMaskMap khExtractFilteredAttachSlice
          cases khFoldlOpt (khReifyPair khReifyTrie khReifyNat)
            (fun acc t =>
              match acc with
              | (mp, cnt) =>
                  match Nat.beq (Nat.land (Nat.shiftRight msk t) 1) 1 with
                  | true => (khStrictSet khReifyNat mp t (some cnt), Nat.add cnt 1)
                  | false => (mp, cnt)) (.empty, 0) (List.range nO_raw)
          rfl

  have h_master :
      ∀ (hS : KhStepLocalitySpec)
        (T_prev : KhTangleComplex) (hdr : KhAttachHeader5)
        (c : Crossing) (win : Option (ℤ × ℤ))
        (raw3 : List (KhMatching × ℤ))
        (wf3 : KhWfState) (wf3Words : List ℕ) (tbox : KhTmaskBox)
        (hf1 hf2 hf3 hf4 hf5 hf6 hf7 : List ((ℕ × ℕ) × KhCobLinComb))
        (st1 st2 st3 st4 st5 st6 st7 : KhAttachSliceState)
        (dhS1 dhS2 dhS3 dH3 : List ((ℕ × ℕ) × KhCobLinComb)),
      wf3 = khDecodeWfState wf3Words tbox.val →
      dH3 = dhS1 ++ (dhS2 ++ dhS3) →
      khDiffEqBool (khGetDiff T_prev (Int.sub 3 hdr.h0))
        (hf1 ++ (hf2 ++ (hf3 ++ (hf4 ++ (hf5 ++ (hf6 ++ hf7)))))) = true →
      (khCheckHdrMidsBool hdr &&
        piccirilloS36_Att4_CheckSliceEq st1
          ((khRunAttachStep1 T_prev hdr 3).bind (khRunAttachHfSlice hdr 3 hf1))) = true →
      piccirilloS36_Att4_CheckSliceEq st2 (khRunAttachHfSlice hdr 3 hf2 st1) = true →
      piccirilloS36_Att4_CheckSliceEq st3 (khRunAttachHfSlice hdr 3 hf3 st2) = true →
      piccirilloS36_Att4_CheckSliceEq st4 (khRunAttachHfSlice hdr 3 hf4 st3) = true →
      piccirilloS36_Att4_CheckSliceEq st5 (khRunAttachHfSlice hdr 3 hf5 st4) = true →
      piccirilloS36_Att4_CheckSliceEq st6 (khRunAttachHfSlice hdr 3 hf6 st5) = true →
      piccirilloS36_Att4_CheckSliceEq st7 (khRunAttachHfSlice hdr 3 hf7 st6) = true →
      piccirilloS36_Att4_CheckSaddleSlice hdr 3 st7 raw3.length tbox.val dhS1 (List.take 270) = true →
      piccirilloS36_Att4_CheckSaddleSlice hdr 3 st7 raw3.length tbox.val dhS2 (fun xs => (xs.drop 270).take 298) = true →
      piccirilloS36_Att4_CheckSaddleSlice hdr 3 st7 raw3.length tbox.val dhS3 (List.drop 568) = true →
      khEvalFilteredAttach T_prev hdr c win 3 raw3.length (piccirilloS37V2_WfAliveTMask wf3) = dH3 := by
    intro hS T_prev hdr c win raw3 wf3 wf3Words tbox
      hf1 hf2 hf3 hf4 hf5 hf6 hf7 st1 st2 st3 st4 st5 st6 st7 dhS1 dhS2 dhS3 dH3
      h_wf_def h_dh_def g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
    have h_input : khGetDiff T_prev (Int.sub 3 hdr.h0) =
        hf1 ++ (hf2 ++ (hf3 ++ (hf4 ++ (hf5 ++ (hf6 ++ hf7))))) :=
      hS.1.2.2.2.1 _ _ g1
    obtain ⟨h_mids, g2_m⟩ := (Bool.and_eq_true _ _).mp g2
    have h_step_eq : ∀ (stExp : KhAttachSliceState) (opt : Option KhAttachSliceState),
        piccirilloS36_Att4_CheckSliceEq stExp opt = true → opt = some stExp := by
      intro stExp opt h
      unfold piccirilloS36_Att4_CheckSliceEq at h
      cases opt with
      | none => cases h
      | some st => dsimp only at h; exact congrArg some (hS.2.1.1 stExp st h).symm
    cases hs0 : khRunAttachStep1 T_prev hdr 3 with
    | none => rw [hs0] at g2_m; cases g2_m
    | some st0 =>
        rw [hs0] at g2_m; dsimp only [Option.bind] at g2_m
        have hs1 := h_step_eq st1 _ g2_m
        have hs2 := h_step_eq st2 _ g3
        have hs3 := h_step_eq st3 _ g4
        have hs4 := h_step_eq st4 _ g5
        have hs5 := h_step_eq st5 _ g6
        have hs6 := h_step_eq st6 _ g7
        have hs7 := h_step_eq st7 _ g8
        have hc67 : khRunAttachHfSlice hdr 3 (hf6 ++ hf7) st5 = some st7 := by
          rw [hS.2.1.2.1 hdr 3 hf6 hf7 st5 h_mids, hs6]; exact hs7
        have hc57 : khRunAttachHfSlice hdr 3 (hf5 ++ (hf6 ++ hf7)) st4 = some st7 := by
          rw [hS.2.1.2.1 hdr 3 hf5 (hf6 ++ hf7) st4 h_mids, hs5]; exact hc67
        have hc47 : khRunAttachHfSlice hdr 3 (hf4 ++ (hf5 ++ (hf6 ++ hf7))) st3 = some st7 := by
          rw [hS.2.1.2.1 hdr 3 hf4 _ st3 h_mids, hs4]; exact hc57
        have hc37 : khRunAttachHfSlice hdr 3 (hf3 ++ (hf4 ++ (hf5 ++ (hf6 ++ hf7)))) st2 = some st7 := by
          rw [hS.2.1.2.1 hdr 3 hf3 _ st2 h_mids, hs3]; exact hc47
        have hc27 : khRunAttachHfSlice hdr 3 (hf2 ++ (hf3 ++ (hf4 ++ (hf5 ++ (hf6 ++ hf7))))) st1 = some st7 := by
          rw [hS.2.1.2.1 hdr 3 hf2 _ st1 h_mids, hs2]; exact hc37
        have hc17 : khRunAttachHfSlice hdr 3 (hf1 ++ (hf2 ++ (hf3 ++ (hf4 ++ (hf5 ++ (hf6 ++ hf7)))))) st0 = some st7 := by
          rw [hS.2.1.2.1 hdr 3 hf1 _ st0 h_mids, hs1]; exact hc27
        have h_hf_all : khRunAttachHfSlice hdr 3 (khGetDiff T_prev (Int.sub 3 hdr.h0)) st0 = some st7 := by
          rw [h_input]; exact hc17
        unfold piccirilloS36_Att4_CheckSaddleSlice at g9 g10 g11
        cases hsad : khRunAttachSaddleStep hdr 3 st7 with
        | none => rw [hsad] at g9; cases g9
        | some sadPair =>
            rcases sadPair with ⟨rv3, actNs3⟩
            rw [hsad] at g9 g10 g11; dsimp only at g9 g10 g11
            have hd1 := hS.1.2.2.2.1 _ _ g9
            have hd2 := hS.1.2.2.2.1 _ _ g10
            have hd3 := hS.1.2.2.2.1 _ _ g11
            have hd_all : dH3 =
                khExtractFilteredAttachSlice rv3 (khBuildTMaskMap raw3.length tbox.val) (khTrieToList actNs3) := by
              rw [h_dh_def, hd1, hd2, hd3, h_extr_append, h_extr_append, h_list3]
            have h_tm : piccirilloS37V2_WfAliveTMask wf3 = some tbox.val :=
              h_wf_tmask wf3 wf3Words tbox.val h_wf_def
            have h_fin : khFinishAttachFromState hdr 3 raw3.length (piccirilloS37V2_WfAliveTMask wf3) st7 = some dH3 := by
              rw [h_tm, hd_all]
              exact h_sad_bridge hdr 3 raw3.length tbox.val st7 rv3 actNs3 hsad
            exact hS.2.1.2.2 T_prev hdr c win 3 raw3.length (piccirilloS37V2_WfAliveTMask wf3)
              st0 st7 dH3 h_mids hs0 h_hf_all h_fin

  intro hSpec
  exact h_master hSpec
    piccirilloTL5Step36V2 piccirilloS37V2_Hdr piccirilloStep37V2_C piccirilloStep37V2_Win
    (piccirilloS37V2_RawObjs 3) piccirilloWfStep37V2_p3 piccirilloWfStep37V2_p3Words piccirilloS37V2_Tmask3Box
    piccirilloS37V2_S7b_HfSlice1 piccirilloS37V2_S7b_HfSlice2 piccirilloS37V2_S7b_HfSlice3
    piccirilloS37V2_S7b_HfSlice4 piccirilloS37V2_S7b_HfSlice5 piccirilloS37V2_S7b_HfSlice6 piccirilloS37V2_S7b_HfSlice7
    piccirilloS37V2_S7b_AttSt1 piccirilloS37V2_S7b_AttSt2 piccirilloS37V2_S7b_AttSt3
    piccirilloS37V2_S7b_AttSt4 piccirilloS37V2_S7b_AttSt5 piccirilloS37V2_S7b_AttSt6 piccirilloS37V2_S7b_AttSt7
    piccirilloS37V2_DH3Slice1 piccirilloS37V2_DH3Slice2 piccirilloS37V2_DH3Slice3 piccirilloS37V2_DH3
    rfl rfl hL01 hL02 hL03 hL04 hL05 hL06 hL07 hL08 hL09 hL10 hL11

