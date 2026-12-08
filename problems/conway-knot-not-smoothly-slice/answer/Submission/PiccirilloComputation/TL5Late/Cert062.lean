import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert039
import Submission.PiccirilloComputation.TL5Late.Cert060

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_deg_4_attach : KhStepLocalitySpec →
    khEvalFilteredAttach piccirilloTL5Step35 piccirilloS36Hdr piccirilloS36Crs piccirilloS36Win
      4 (piccirilloS36RawObjs 4).length piccirilloWfStep36Deg_p4.aliveTMask =
    piccirilloS36DH4 :=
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
  have h_wf_tmask : ∀ (wf : KhWfState) (ws : List ℕ) (tm : ℕ),
      wf = khDecodeWfState ws tm → wf.aliveTMask = some tm := by
    intro wf ws tm h
    rw [h]
    unfold khDecodeWfState
    cases khDecodeWavefrontWords ws
    rfl

  have h_list4 : ∀ {α : Type} (L : List α),
      L.take 2100 ++ (((L.drop 2100).take 6100) ++ (((L.drop 8200).take 5900) ++ L.drop 14100)) = L := by
    intro α L
    have h3 : (L.drop 8200).take 5900 ++ L.drop 14100 = L.drop 8200 :=
      List.drop_take_append_drop L 8200 5900
    have h2 : (L.drop 2100).take 6100 ++ L.drop 8200 = L.drop 2100 :=
      List.drop_take_append_drop L 2100 6100
    rw [h3, h2, List.take_append_drop]

  have h_extr_split : ∀ (rv3 : KhVec4096 (KhNatTrie ℕ)) (tMap : KhNatTrie ℕ) (actL : List (ℕ × Bool)),
      khExtractFilteredAttachSlice rv3 tMap (actL.take 297) ++
      khExtractFilteredAttachSlice rv3 tMap (actL.drop 297) =
        khExtractFilteredAttachSlice rv3 tMap actL := by
    intro rv3 tMap actL
    unfold khExtractFilteredAttachSlice
    rw [← List.filterMap_append, ← List.flatMap_append, List.take_append_drop]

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
        rw [h_iw] at hsad
        dsimp only at hsad ⊢
        cases h_b : (Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0)
        · rw [h_b] at hsad
          dsimp only at hsad ⊢
          cases h_mw : (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.sub nh hdr.h0))).getD (0, 0) with
          | mk nO_hf mw_hf =>
              rw [h_mw] at hsad
              dsimp only at hsad ⊢
              cases h_loop : khAttachSaddleLoop hdr (khIntEven (Int.sub nh hdr.h0)) iwF_hf iwT_hf mw_hf nO_hf 0 st.1 st.2 .empty with
              | none =>
                  rw [h_loop] at hsad
                  cases hsad
              | some trip =>
                  rcases trip with ⟨rv3', actNs3', sadC3⟩
                  rw [h_loop] at hsad
                  dsimp only at hsad ⊢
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
        · rw [h_b] at hsad
          dsimp only at hsad ⊢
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
        (T_prev : KhTangleComplex)
        (hdr : KhAttachHeader5)
        (c : Crossing)
        (win : Option (ℤ × ℤ))
        (raw4 : List (KhMatching × ℤ))
        (wf4 : KhWfState)
        (wf4Words : List ℕ)
        (tbox : KhTmaskBox)
        (st1 st2 st3 st4 : KhAttachSliceState)
        (dH4 : List ((ℕ × ℕ) × KhCobLinComb)),
      wf4 = khDecodeWfState wf4Words tbox.val →
      (khCheckHdrMidsBool hdr &&
        piccirilloS36_Att4_CheckSliceEq st1
          ((khRunAttachStep1 T_prev hdr 4).bind
            (khRunAttachHfSlice hdr 4 ((khGetDiff T_prev (Int.sub 4 hdr.h0)).take 2100)))) = true →
      piccirilloS36_Att4_CheckSliceEq st2
        (khRunAttachHfSlice hdr 4
          (((khGetDiff T_prev (Int.sub 4 hdr.h0)).drop 2100).take 6100) st1) = true →
      piccirilloS36_Att4_CheckSliceEq st3
        (khRunAttachHfSlice hdr 4
          (((khGetDiff T_prev (Int.sub 4 hdr.h0)).drop 8200).take 5900) st2) = true →
      piccirilloS36_Att4_CheckSliceEq st4
        (khRunAttachHfSlice hdr 4
          ((khGetDiff T_prev (Int.sub 4 hdr.h0)).drop 14100) st3) = true →
      piccirilloS36_Att4_CheckSaddleSlice hdr 4 st4 raw4.length tbox.val
        (dH4.take 12027) (List.take 297) = true →
      piccirilloS36_Att4_CheckSaddleSlice hdr 4 st4 raw4.length tbox.val
        (dH4.drop 12027) (List.drop 297) = true →
      khEvalFilteredAttach T_prev hdr c win 4 raw4.length wf4.aliveTMask = dH4 := by
    intro hS T_prev hdr c win raw4 wf4 wf4Words tbox st1 st2 st3 st4 dH4 h_wf_def h1 h2 h3 h4 h5 h6
    obtain ⟨h_mids, h1_m⟩ := (Bool.and_eq_true _ _).mp h1
    unfold piccirilloS36_Att4_CheckSliceEq at h1_m h2 h3 h4
    cases hs0 : khRunAttachStep1 T_prev hdr 4 with
    | none =>
        rw [hs0] at h1_m
        cases h1_m
    | some st0 =>
        rw [hs0] at h1_m
        dsimp only [Option.bind] at h1_m
        cases hs1_raw : khRunAttachHfSlice hdr 4 ((khGetDiff T_prev (Int.sub 4 hdr.h0)).take 2100) st0 with
        | none =>
            rw [hs1_raw] at h1_m
            cases h1_m
        | some st1' =>
            rw [hs1_raw] at h1_m
            dsimp only at h1_m
            have h_eq1 : st1 = st1' := hS.2.1.1 st1 st1' h1_m
            have hs1 : khRunAttachHfSlice hdr 4 ((khGetDiff T_prev (Int.sub 4 hdr.h0)).take 2100) st0 = some st1 := by
              rw [h_eq1]
              exact hs1_raw
            cases hs2_raw : khRunAttachHfSlice hdr 4 (((khGetDiff T_prev (Int.sub 4 hdr.h0)).drop 2100).take 6100) st1 with
            | none =>
                rw [hs2_raw] at h2
                cases h2
            | some st2' =>
                rw [hs2_raw] at h2
                dsimp only at h2
                have h_eq2 : st2 = st2' := hS.2.1.1 st2 st2' h2
                have hs2 : khRunAttachHfSlice hdr 4 (((khGetDiff T_prev (Int.sub 4 hdr.h0)).drop 2100).take 6100) st1 = some st2 := by
                  rw [h_eq2]
                  exact hs2_raw
                cases hs3_raw : khRunAttachHfSlice hdr 4 (((khGetDiff T_prev (Int.sub 4 hdr.h0)).drop 8200).take 5900) st2 with
                | none =>
                    rw [hs3_raw] at h3
                    cases h3
                | some st3' =>
                    rw [hs3_raw] at h3
                    dsimp only at h3
                    have h_eq3 : st3 = st3' := hS.2.1.1 st3 st3' h3
                    have hs3 : khRunAttachHfSlice hdr 4 (((khGetDiff T_prev (Int.sub 4 hdr.h0)).drop 8200).take 5900) st2 = some st3 := by
                      rw [h_eq3]
                      exact hs3_raw
                    cases hs4_raw : khRunAttachHfSlice hdr 4 ((khGetDiff T_prev (Int.sub 4 hdr.h0)).drop 14100) st3 with
                    | none =>
                        rw [hs4_raw] at h4
                        cases h4
                    | some st4' =>
                        rw [hs4_raw] at h4
                        dsimp only at h4
                        have h_eq4 : st4 = st4' := hS.2.1.1 st4 st4' h4
                        have hs4 : khRunAttachHfSlice hdr 4 ((khGetDiff T_prev (Int.sub 4 hdr.h0)).drop 14100) st3 = some st4 := by
                          rw [h_eq4]
                          exact hs4_raw
                        let L := khGetDiff T_prev (Int.sub 4 hdr.h0)
                        have h_34 : khRunAttachHfSlice hdr 4 (((L.drop 8200).take 5900) ++ L.drop 14100) st2 = some st4 := by
                          rw [hS.2.1.2.1 hdr 4 ((L.drop 8200).take 5900) (L.drop 14100) st2 h_mids, hs3]
                          exact hs4
                        have h_234 : khRunAttachHfSlice hdr 4 (((L.drop 2100).take 6100) ++ (((L.drop 8200).take 5900) ++ L.drop 14100)) st1 = some st4 := by
                          rw [hS.2.1.2.1 hdr 4 ((L.drop 2100).take 6100) (((L.drop 8200).take 5900) ++ L.drop 14100) st1 h_mids, hs2]
                          exact h_34
                        have h_1234 : khRunAttachHfSlice hdr 4 (L.take 2100 ++ (((L.drop 2100).take 6100) ++ (((L.drop 8200).take 5900) ++ L.drop 14100))) st0 = some st4 := by
                          rw [hS.2.1.2.1 hdr 4 (L.take 2100) (((L.drop 2100).take 6100) ++ (((L.drop 8200).take 5900) ++ L.drop 14100)) st0 h_mids, hs1]
                          exact h_234
                        have h_hf_all : khRunAttachHfSlice hdr 4 L st0 = some st4 := by
                          rw [← h_list4 L]
                          exact h_1234
                        unfold piccirilloS36_Att4_CheckSaddleSlice at h5 h6
                        cases hsad : khRunAttachSaddleStep hdr 4 st4 with
                        | none =>
                            rw [hsad] at h5
                            cases h5
                        | some sadPair =>
                            rcases sadPair with ⟨rv3, actNs3⟩
                            rw [hsad] at h5 h6
                            dsimp only at h5 h6
                            have hd_tk : dH4.take 12027 =
                                khExtractFilteredAttachSlice rv3 (khBuildTMaskMap raw4.length tbox.val) ((khTrieToList actNs3).take 297) :=
                              hS.1.2.2.2.1 _ _ h5
                            have hd_dp : dH4.drop 12027 =
                                khExtractFilteredAttachSlice rv3 (khBuildTMaskMap raw4.length tbox.val) ((khTrieToList actNs3).drop 297) :=
                              hS.1.2.2.2.1 _ _ h6
                            have hd_all : dH4 =
                                khExtractFilteredAttachSlice rv3 (khBuildTMaskMap raw4.length tbox.val) (khTrieToList actNs3) := by
                              calc dH4 = dH4.take 12027 ++ dH4.drop 12027 := (List.take_append_drop 12027 dH4).symm
                                _ = khExtractFilteredAttachSlice rv3 (khBuildTMaskMap raw4.length tbox.val) ((khTrieToList actNs3).take 297) ++
                                    khExtractFilteredAttachSlice rv3 (khBuildTMaskMap raw4.length tbox.val) ((khTrieToList actNs3).drop 297) := by
                                      rw [hd_tk, hd_dp]
                                _ = khExtractFilteredAttachSlice rv3 (khBuildTMaskMap raw4.length tbox.val) (khTrieToList actNs3) :=
                                      h_extr_split rv3 (khBuildTMaskMap raw4.length tbox.val) (khTrieToList actNs3)
                            have h_tm : wf4.aliveTMask = some tbox.val :=
                              h_wf_tmask wf4 wf4Words tbox.val h_wf_def
                            have h_fin : khFinishAttachFromState hdr 4 raw4.length wf4.aliveTMask st4 = some dH4 := by
                              rw [h_tm, hd_all]
                              exact h_sad_bridge hdr 4 raw4.length tbox.val st4 rv3 actNs3 hsad
                            exact hS.2.1.2.2 T_prev hdr c win 4 raw4.length wf4.aliveTMask st0 st4 dH4
                              h_mids hs0 h_hf_all h_fin

  intro hSpec
  exact h_master hSpec
    piccirilloTL5Step35 piccirilloS36Hdr piccirilloS36Crs piccirilloS36Win
    (piccirilloS36RawObjs 4) piccirilloWfStep36Deg_p4 piccirilloWfStep36Deg_p4Words
    piccirilloS36Tmask4Box
    piccirilloS36H4AttSt1 piccirilloS36H4AttSt2 piccirilloS36H4AttSt3 piccirilloS36H4AttSt4
    piccirilloS36DH4
    rfl
    piccirillo_s36_att4_leaf_01
    piccirillo_s36_att4_leaf_02
    piccirillo_s36_att4_leaf_03
    piccirillo_s36_att4_leaf_04
    piccirillo_s36_att4_leaf_05
    piccirillo_s36_att4_leaf_06

