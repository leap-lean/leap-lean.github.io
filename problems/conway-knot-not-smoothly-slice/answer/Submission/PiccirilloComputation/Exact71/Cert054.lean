import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part20
import Submission.PiccirilloComputation.Exact71.Cert050

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_valid_src : khValidDiffSrcBool piccirilloDecodedTL5 = true ∧
    khValidDiffSrcBool piccirilloDecodedTR5 = true :=
by
  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    intro b hb
    interval_cases b <;> rfl
  have h_ble16_false : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    omega
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_nibble_recon : ∀ n : ℕ,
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
  have h_hex : ∀ (fuel n m : ℕ), khEvalNatHexFast fuel n = some m → m = n := by
    intro fuel
    induction fuel with
    | zero =>
        intro n m h
        exact (Option.some.inj h).symm
    | succ fuel ih =>
        intro n m h
        unfold khEvalNatHexFast at h
        cases h16 : Nat.ble 16 n
        · rw [h16] at h
          rw [← Option.some.inj h]
          exact h_nib n (h_ble16_false n h16)
        · rw [h16] at h
          dsimp only at h
          cases hh : khEvalNatHexFast fuel (Nat.shiftRight n 4) with
          | none => rw [hh] at h; cases h
          | some hi =>
              rw [hh] at h
              rw [← Option.some.inj h, ih (Nat.shiftRight n 4) hi hh,
                  h_nib (Nat.land n 15) (h_land15 n)]
              exact h_nibble_recon n
  have h_rNat : ∀ (n m : ℕ), khReifyNat n = some m → m = n := by
    intro n m h
    unfold khReifyNat at h
    cases h16 : Nat.ble 16 n
    · rw [h16] at h
      rw [← Option.some.inj h]
      exact h_nib n (h_ble16_false n h16)
    · rw [h16] at h
      exact h_hex 8 n m h
  have h_ping_eq : ∀ n : ℕ, khPingBigNat n = some n := fun _ => rfl
  have h_sextets_eq :
      ∀ (k w cur sh : ℕ) (acc : List ℕ),
        piccirilloD2HiValidSrc_DecodeWordSextets k w cur sh acc =
          khDecodeWordSextets k w cur sh acc := by
    intro k
    induction k with
    | zero =>
        intro w cur sh acc
        rfl
    | succ k ih =>
        intro w cur sh acc
        unfold piccirilloD2HiValidSrc_DecodeWordSextets khDecodeWordSextets
        dsimp only
        cases hb : Nat.beq (Nat.land (Nat.land w 63) 32) 0
        · dsimp only
          rw [h_ping_eq, h_ping_eq, h_ping_eq]
          dsimp only
          cases hs : khReifyNat (Nat.add sh 5) with
          | none =>
              dsimp only
              exact ih _ _ _ _
          | some sMid =>
              dsimp only
              rw [h_rNat (Nat.add sh 5) sMid hs]
              exact ih _ _ _ _
        · dsimp only
          rw [h_ping_eq, h_ping_eq]
          dsimp only
          cases h65 : Nat.ble 65536 (Nat.lor cur (Nat.shiftLeft (Nat.land (Nat.land w 63) 31) sh))
          · dsimp only
            cases hr : khReifyNat (Nat.lor cur (Nat.shiftLeft (Nat.land (Nat.land w 63) 31) sh)) with
            | none =>
                dsimp only
                exact ih _ _ _ _
            | some cFin =>
                dsimp only
                rw [h_rNat _ cFin hr]
                exact ih _ _ _ _
          · dsimp only
            exact ih _ _ _ _
  have h_packed_aux_eq :
      ∀ (n : ℕ) (ws : List ℕ), ws.length ≤ n → ∀ (cur sh : ℕ) (acc : List ℕ),
        piccirilloD2HiValidSrc_DecodePackedWordsAux ws cur sh acc =
          khDecodePackedWordsAux ws cur sh acc := by
    intro n
    induction n with
    | zero =>
        intro ws hlen cur sh acc
        cases ws with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons] at hlen; omega
    | succ n ih =>
        intro ws hlen cur sh acc
        rcases ws with _ | ⟨cnt, _ | ⟨w, rest⟩⟩
        · rfl
        · rfl
        · unfold piccirilloD2HiValidSrc_DecodePackedWordsAux khDecodePackedWordsAux
          rw [h_sextets_eq cnt w cur sh acc]
          rcases khDecodeWordSextets cnt w cur sh acc with ⟨cur', sh', acc'⟩
          dsimp only
          exact ih rest (by simp only [List.length_cons] at hlen; omega) cur' sh' acc'
  have h_varints_eq :
      ∀ ws : List ℕ, piccirilloD2HiValidSrc_DecodeVarintsFast ws = khDecodeVarintsWords ws := by
    intro ws
    exact h_packed_aux_eq ws.length ws (le_refl _) 0 0 []
  have h_all_rev :
      ∀ {α : Type} (p : α → Bool) (xs : List α),
        xs.all p = true → xs.reverse.all p = true := by
    intro α p xs hAll
    rw [List.all_eq_true] at hAll ⊢
    intro x hx
    exact hAll x (List.mem_reverse.mp hx)
  have h_objs_aux_len :
      ∀ (msTbl : KhNatTrie KhMatching) (k : ℕ) (rest : List ℕ) (acc : List (KhMatching × ℤ)),
        piccirilloD2HiValidSrc_HasPairs k rest = true →
        (khDecodeObjsAux msTbl k rest acc).1.length = acc.length + k := by
    intro msTbl k
    induction k with
    | zero =>
        intro rest acc _
        unfold khDecodeObjsAux
        simp only [List.length_reverse, Nat.add_zero]
    | succ k ih =>
        intro rest acc hPairs
        rcases rest with _ | ⟨mid, _ | ⟨qCode, rs⟩⟩
        · cases hPairs
        · cases hPairs
        · unfold piccirilloD2HiValidSrc_HasPairs at hPairs
          unfold khDecodeObjsAux
          dsimp only
          cases hm : khTrieGetFast msTbl mid with
          | none =>
              dsimp only
              rw [ih rs _ hPairs, List.length_cons]
              omega
          | some M =>
              cases hq : khReifyInt (Int.sub (Int.ofNat qCode) 64) with
              | none =>
                  dsimp only
                  rw [ih rs _ hPairs, List.length_cons]
                  omega
              | some q' =>
                  dsimp only
                  rw [ih rs _ hPairs, List.length_cons]
                  omega
  let validEdge (nSrc : ℕ) (e : (ℕ × ℕ) × KhCobLinComb) : Bool :=
    Nat.ble (Nat.add e.1.1 1) nSrc
  have h_run_tgts :
      ∀ (lcTbl : KhNatTrie KhCobLinComb) (ns nSrc rlen : ℕ)
        (rest : List ℕ) (acc : List ((ℕ × ℕ) × KhCobLinComb)),
        (khDecodeRunTargetsAux lcTbl ns rlen rest acc).2 =
          piccirilloD2HiValidSrc_SkipPairs rlen rest ∧
        (Nat.ble (Nat.add ns 1) nSrc = true →
          acc.all (validEdge nSrc) = true →
          (khDecodeRunTargetsAux lcTbl ns rlen rest acc).1.all (validEdge nSrc) = true) := by
    intro lcTbl ns nSrc rlen
    induction rlen with
    | zero =>
        intro rest acc
        exact ⟨rfl, fun _ hAcc => hAcc⟩
    | succ k ih =>
        intro rest acc
        rcases rest with _ | ⟨nt, _ | ⟨lcId, rs⟩⟩
        · exact ⟨rfl, fun _ hAcc => hAcc⟩
        · exact ⟨rfl, fun _ hAcc => hAcc⟩
        · unfold khDecodeRunTargetsAux piccirilloD2HiValidSrc_SkipPairs
          cases hlc : khTrieGetFast lcTbl lcId with
          | none =>
              dsimp only
              obtain ⟨hSkip, hValid⟩ := ih rs (((ns, nt), []) :: acc)
              refine ⟨hSkip, fun hNs hAcc => hValid hNs ?_⟩
              rw [List.all_cons, Bool.and_eq_true]
              exact ⟨hNs, hAcc⟩
          | some lc =>
              dsimp only
              obtain ⟨hSkip, hValid⟩ := ih rs (((ns, nt), lc) :: acc)
              refine ⟨hSkip, fun hNs hAcc => hValid hNs ?_⟩
              rw [List.all_cons, Bool.and_eq_true]
              exact ⟨hNs, hAcc⟩
  have h_runs_ok :
      ∀ (lcTbl : KhNatTrie KhCobLinComb) (nSrc nRuns : ℕ)
        (rest : List ℕ) (acc : List ((ℕ × ℕ) × KhCobLinComb)),
        piccirilloD2HiValidSrc_CheckRuns nSrc nRuns rest = true →
        acc.all (validEdge nSrc) = true →
        (khDecodeRunsAux lcTbl nRuns rest acc).1.all (validEdge nSrc) = true := by
    intro lcTbl nSrc nRuns
    induction nRuns with
    | zero =>
        intro rest acc _ hAcc
        unfold khDecodeRunsAux
        exact h_all_rev _ acc hAcc
    | succ k ih =>
        intro rest acc hChk hAcc
        rcases rest with _ | ⟨ns, _ | ⟨rlen, rs⟩⟩
        · unfold khDecodeRunsAux
          exact h_all_rev _ acc hAcc
        · unfold khDecodeRunsAux
          exact h_all_rev _ acc hAcc
        · unfold piccirilloD2HiValidSrc_CheckRuns at hChk
          have ⟨hNs, hRec⟩ := (Bool.and_eq_true _ _).mp hChk
          obtain ⟨hSkip, hStep⟩ := h_run_tgts lcTbl ns nSrc rlen rs acc
          have hAcc' := hStep hNs hAcc
          unfold khDecodeRunsAux
          rcases hTgt : khDecodeRunTargetsAux lcTbl ns rlen rs acc with ⟨acc', rest'⟩
          rw [hTgt] at hSkip hAcc'
          dsimp only at hSkip hAcc' ⊢
          rw [hSkip]
          exact ih (piccirilloD2HiValidSrc_SkipPairs rlen rs) acc' hRec hAcc'
  have h_lazy_deg_ok :
      ∀ (msTbl : KhNatTrie KhMatching) (lcTbl : KhNatTrie KhCobLinComb)
        (oWords dWords : List ℕ),
        piccirilloD2HiValidSrc_CheckLazyDeg oWords dWords = true →
        (khDecodeDiffWords lcTbl dWords).all
          (validEdge (khDecodeObjsWords msTbl oWords).length) = true := by
    intro msTbl lcTbl oWords dWords hDeg
    unfold piccirilloD2HiValidSrc_CheckLazyDeg at hDeg
    unfold khDecodeObjsWords khDecodeDiffWords
    rw [h_varints_eq oWords, h_varints_eq dWords] at hDeg
    cases ho : khDecodeVarintsWords oWords with
    | nil =>
        rw [ho] at hDeg
        dsimp only at hDeg ⊢
        cases hd : khDecodeVarintsWords dWords with
        | nil => rfl
        | cons nRuns dRest =>
            rw [hd] at hDeg
            dsimp only at hDeg ⊢
            rcases hRuns : khDecodeRunsAux lcTbl nRuns dRest [] with ⟨diff, _⟩
            have hOk := h_runs_ok lcTbl 0 nRuns dRest [] hDeg rfl
            rw [hRuns] at hOk
            exact hOk
    | cons nObjs oRest =>
        rw [ho] at hDeg
        dsimp only at hDeg ⊢
        have ⟨hPairs, hDiffChk⟩ := (Bool.and_eq_true _ _).mp hDeg
        have hLen : (khDecodeObjsAux msTbl nObjs oRest []).1.length = nObjs := by
          rw [h_objs_aux_len msTbl nObjs oRest [] hPairs, List.length_nil, Nat.zero_add]
        rcases hObjOut : khDecodeObjsAux msTbl nObjs oRest [] with ⟨objs, _⟩
        rw [hObjOut] at hLen
        dsimp only at hLen ⊢
        rw [hLen]
        cases hd : khDecodeVarintsWords dWords with
        | nil => rfl
        | cons nRuns dRest =>
            rw [hd] at hDiffChk
            dsimp only at hDiffChk ⊢
            rcases hRuns : khDecodeRunsAux lcTbl nRuns dRest [] with ⟨diff, _⟩
            have hOk := h_runs_ok lcTbl nObjs nRuns dRest [] hDiffChk rfl
            rw [hRuns] at hOk
            exact hOk
  have h_lazy_spec_ok :
      ∀ spec : List ℕ × List ℕ × List (ℤ × List ℕ × List ℕ),
        piccirilloD2HiValidSrc_CheckLazySpec spec = true →
        khValidDiffSrcBool (khDecodeLazyComplex spec) = true := by
    rintro ⟨B, dictWords, degSpecs⟩ hSpec
    unfold piccirilloD2HiValidSrc_CheckLazySpec at hSpec
    unfold khDecodeLazyComplex khValidDiffSrcBool
    dsimp only at hSpec ⊢
    rw [List.all_eq_true] at hSpec ⊢
    intro d hd
    rcases List.mem_map.mp hd with ⟨⟨h, oWords, dWords⟩, hMem, rfl⟩
    dsimp only
    exact h_lazy_deg_ok
      (khDecodeDictWords dictWords).1
      (khDecodeDictWords dictWords).2
      oWords dWords (hSpec (h, oWords, dWords) hMem)
  have h_cert :
      (piccirilloD2HiValidSrc_CheckLazySpec piccirilloTL5FullSpec &&
       khValidDiffSrcBool piccirilloDecodedTR5) = true := by
    decide +kernel
  have ⟨h_tl_fast, h_tr⟩ := (Bool.and_eq_true _ _).mp h_cert
  have h_tl : khValidDiffSrcBool piccirilloDecodedTL5 = true := by
    unfold piccirilloDecodedTL5
    exact h_lazy_spec_ok piccirilloTL5FullSpec h_tl_fast
  exact ⟨h_tl, h_tr⟩

