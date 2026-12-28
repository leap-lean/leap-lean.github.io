import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert114
import Submission.PiccirilloComputation.Exact71.Cert129

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_pos3_seg1 : khMatRowsEqBool
      (piccirilloGf3P71Pos3_L71FastFilt.evalOutRows (piccirilloGf3P71_Pos3Seg_1.map Prod.fst))
      (piccirilloGf3P71_Pos3Seg_1.map Prod.snd) = true :=
by
  decide +kernel


theorem piccirillo_gf3_p71_sector_pos3 (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut)
    (hBds : ∀ kr ∈ piccirilloGf3P71_SectorPos3Pairs, kr.1 < 27377) :
    ∀ kr ∈ piccirilloGf3P71_SectorPos3Pairs, fOut kr.1 = kr.2 :=
by
  have h_boolEq : ∀ b₁ b₂ : Bool, khBoolEq b₁ b₂ = true → b₁ = b₂ := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> cases h <;> rfl
  have h_fracEq : ∀ f₁ f₂ : KhFrac, khFracEqBool f₁ f₂ = true → f₁ = f₂ := by
    rintro ⟨p1, n1, d1⟩ ⟨p2, n2, d2⟩ h
    unfold khFracEqBool at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    rw [h_boolEq p1 p2 h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3]
  have h_lcEq : ∀ l₁ l₂ : KhCobLinComb, khLcEqBool l₁ l₂ = true → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ h
        cases l₂ with
        | nil => rfl
        | cons _ _ => cases h
    | cons p₁ xs ih =>
        intro l₂ h
        cases l₂ with
        | nil => cases h
        | cons p₂ ys =>
            rcases p₁ with ⟨m1, f1⟩
            rcases p₂ with ⟨m2, f2⟩
            unfold khLcEqBool at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨h1, h2⟩, h3⟩
            rw [Nat.beq_eq.mp h1, h_fracEq f1 f2 h2, ih ys h3]
  have h_matEq : ∀ xs ys : List (List (ℕ × KhFrac)), khMatRowsEqBool xs ys = true → xs = ys := by
    intro xs
    induction xs with
    | nil =>
        intro ys h
        cases ys with
        | nil => rfl
        | cons _ _ => cases h
    | cons r1 xs ih =>
        intro ys h
        cases ys with
        | nil => cases h
        | cons r2 ys =>
            unfold khMatRowsEqBool at h
            have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
            rw [h_lcEq r1 r2 h1, ih ys h2]
  have h_pairs_eq : ∀ (ps : List (ℕ × List (ℕ × KhFrac))),
      (ps.map Prod.fst).map fOut = ps.map Prod.snd →
      ∀ kr ∈ ps, fOut kr.1 = kr.2 := by
    intro ps
    induction ps with
    | nil =>
        intro _ kr hkr
        nomatch hkr
    | cons p rest ih =>
        rcases p with ⟨k, r⟩
        intro h kr hkr
        have h_inj := List.cons.inj h
        rcases List.mem_cons.mp hkr with rfl | hmem
        · exact h_inj.1
        · exact ih h_inj.2 kr hmem
  obtain ⟨hTF, hUF⟩ := kh_trie_frac_and_uf_foundations
  have hCycEq : ∀ (M0 M1 : KhMatching), khCyclesOfMatchingsFast M0 M1 = khCyclesOfMatchings M0 M1 :=
    (kh_cycles_and_closed_pair_block_fast_eq hUF).1
  have hLPF : KhLazyPairFoundations := kh_lazy_pair_foundations_spec hTF
  have h_rNat : ∀ n m : ℕ, khReifyNat n = some m → m = n := hLPF.1
  have h_ping : ∀ n m : ℕ, khPingBigNat n = some m → m = n := hLPF.2.1
  have h_fast_sextets : ∀ (k w cur sh : ℕ) (acc : List ℕ),
      piccirilloGf3P71Pos3_FastWordSextets k w cur sh acc =
        khDecodeWordSextets k w cur sh acc := by
    intro k
    induction k with
    | zero =>
        intro w cur sh acc
        rfl
    | succ k ih =>
        intro w cur sh acc
        unfold piccirilloGf3P71Pos3_FastWordSextets khDecodeWordSextets
        dsimp only
        set b := Nat.land w 63
        set w' := Nat.shiftRight w 6
        set cur' := Nat.lor cur (Nat.shiftLeft (Nat.land b 31) sh)
        cases Nat.beq (Nat.land b 32) 0
        · dsimp only
          set sh' := Nat.add sh 5
          rcases hC : khPingBigNat cur' with _ | cMid <;>
            rcases hS : khReifyNat sh' with _ | sMid <;>
            rcases hW : khPingBigNat w' with _ | wFin <;>
            dsimp only
          · exact ih w' cur' sh' acc
          · exact ih w' cur' sh' acc
          · exact ih w' cur' sh' acc
          · exact ih w' cur' sh' acc
          · exact ih w' cur' sh' acc
          · exact ih w' cur' sh' acc
          · exact ih w' cur' sh' acc
          · rw [h_ping cur' cMid hC, h_rNat sh' sMid hS, h_ping w' wFin hW]
            exact ih w' cur' sh' acc
        · dsimp only
          cases Nat.ble 65536 cur'
          · dsimp only
            rcases hC : khReifyNat cur' with _ | cFin <;>
              rcases hW : khPingBigNat w' with _ | wFin <;>
              dsimp only
            · exact ih w' 0 0 (cur' :: acc)
            · exact ih w' 0 0 (cur' :: acc)
            · exact ih w' 0 0 (cur' :: acc)
            · rw [h_rNat cur' cFin hC, h_ping w' wFin hW]
              exact ih w' 0 0 (cur' :: acc)
          · dsimp only
            rcases hC : khPingBigNat cur' with _ | cFin <;>
              rcases hW : khPingBigNat w' with _ | wFin <;>
              dsimp only
            · exact ih w' 0 0 (cur' :: acc)
            · exact ih w' 0 0 (cur' :: acc)
            · exact ih w' 0 0 (cur' :: acc)
            · rw [h_ping cur' cFin hC, h_ping w' wFin hW]
              exact ih w' 0 0 (cur' :: acc)
  have h_fast_packed_len : ∀ (n : ℕ) (ws : List ℕ) (cur sh : ℕ) (acc : List ℕ),
      ws.length ≤ n →
      piccirilloGf3P71Pos3_FastPackedWordsAux ws cur sh acc =
        khDecodePackedWordsAux ws cur sh acc := by
    intro n
    induction n with
    | zero =>
        intro ws cur sh acc hlen
        cases ws with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons] at hlen; omega
    | succ n ih =>
        intro ws cur sh acc hlen
        cases ws with
        | nil => rfl
        | cons cnt rest =>
            cases rest with
            | nil => rfl
            | cons w rest' =>
                unfold piccirilloGf3P71Pos3_FastPackedWordsAux khDecodePackedWordsAux
                dsimp only
                rw [h_fast_sextets cnt w cur sh acc]
                rcases khDecodeWordSextets cnt w cur sh acc with ⟨cur', sh', acc'⟩
                dsimp only
                apply ih rest' cur' sh' acc'
                simp only [List.length_cons] at hlen
                omega
  have h_fast_packed : ∀ (ws : List ℕ) (cur sh : ℕ) (acc : List ℕ),
      piccirilloGf3P71Pos3_FastPackedWordsAux ws cur sh acc =
        khDecodePackedWordsAux ws cur sh acc :=
    fun ws cur sh acc => h_fast_packed_len ws.length ws cur sh acc (Nat.le_refl _)
  have h_fast_varints : ∀ ws : List ℕ,
      piccirilloGf3P71Pos3_FastVarintsWords ws = khDecodeVarintsWords ws := by
    intro ws
    unfold piccirilloGf3P71Pos3_FastVarintsWords khDecodeVarintsWords
    exact h_fast_packed ws 0 0 []
  have h_fast_diff_filt : ∀ (lcTbl : KhNatTrie KhCobLinComb) (dWords : List ℕ) (keepTgt : ℕ → Bool),
      piccirilloGf3P71Pos3_FastDecodeDiffFiltered lcTbl dWords keepTgt =
        (khDecodeDiffWords lcTbl dWords).filter (fun e => match e with | ((_, jL), _) => keepTgt jL) := by
    intro lcTbl dWords keepTgt
    unfold piccirilloGf3P71Pos3_FastDecodeDiffFiltered khDecodeDiffWords
    rw [h_fast_varints dWords]
    cases khDecodeVarintsWords dWords with
    | nil => rfl
    | cons nRuns rest => rfl
  have h_decode_filt_eq : ∀ (spec : List ℕ × List ℕ × List (ℤ × List ℕ × List ℕ))
      (a0 : ℤ) (keepTgt : ℕ → Bool),
      piccirilloGf3P71Pos3_DecodeLazyComplexFiltered spec a0 keepTgt =
        piccirilloGf3P71Pos3_FilterDegDiff (khDecodeLazyComplex spec) a0 keepTgt := by
    rintro ⟨B, dictWords, degSpecs⟩ a0 keepTgt
    unfold piccirilloGf3P71Pos3_DecodeLazyComplexFiltered
      piccirilloGf3P71Pos3_FilterDegDiff khDecodeLazyComplex
    dsimp only
    rcases khDecodeDictWords dictWords with ⟨msTbl, lcTbl⟩
    dsimp only
    apply congrArg (KhTangleComplex.mk B)
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨h, oWords, dWords⟩ _
    dsimp only [Function.comp_apply]
    cases khIntEq h a0
    · rfl
    · exact congrArg (KhTangleDeg.mk h (khDecodeObjsWords msTbl oWords))
        (h_fast_diff_filt lcTbl dWords keepTgt)
  have h_lift_eval : ∀ (TL TR : KhTangleComplex) (keepTgt : ℕ → Bool) (allKs : List ℕ),
      khValidDiffSrcBool TL = true →
      khValidDiffSrcBool TR = true →
      piccirilloGf3P71Pos3_CheckTargetFilterOut TL (-12) 4 TR 7 1 3 keepTgt allKs = true →
      ∀ (subKs : List ℕ), (∀ k ∈ subKs, k ∈ allKs) →
        (khClosedPairLazy (piccirilloGf3P71Pos3_FilterDegDiff TL 3 keepTgt) (-12) 4 TR 7 1).evalOutRows subKs =
          (khClosedPairLazy TL (-12) 4 TR 7 1).evalOutRows subKs := by
    intro TL TR keepTgt allKs hVL hVR hGuard subKs hSub
    unfold piccirilloGf3P71Pos3_CheckTargetFilterOut at hGuard
    dsimp only at hGuard
    set degsL := TL.degs.filter (fun d => khIntLe (-12) d.h && khIntLe d.h 4)
    set degsR := TR.degs
    cases hIncL : khIsStrictIncInt (degsL.map KhTangleDeg.h) <;>
      cases hIncR : khIsStrictIncInt (degsR.map KhTangleDeg.h) <;>
      rw [hIncL, hIncR] at hGuard
    · cases hGuard
    · cases hGuard
    · cases hGuard
    · dsimp only at hGuard
      rcases hIntern : khInternAttachLoop (degsL ++ degsR) 0 (khVec256Const []) .empty .empty with
        _ | ⟨nMs, mVec, mwDummy⟩ <;> rw [hIntern] at hGuard
      · cases hGuard
      · dsimp only at hGuard
        rcases hMidL : khPairBuildMidFast nMs mVec degsL with _ | midLMap <;>
          rcases hMidR : khPairBuildMidFast nMs mVec degsR with _ | midRMap <;>
          rcases hCyc : khPairBuildCycVec nMs mVec nMs 0 (khVec256Const 0) with _ | cycVec <;>
          rw [hMidL, hMidR, hCyc] at hGuard
        any_goals cases hGuard
        dsimp only at hGuard
        rcases hBasis : khPairBasisLLoop 7 1 midLMap midRMap cycVec degsR degsL 0 0 0 0 0 .empty
            (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0)
            (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0) with
          _ | ⟨n0, n1, n2, nQ1, nQ2, pairBW, quadVec1, gidToQ1, quadVec2, gidToQ2⟩ <;>
          rw [hBasis] at hGuard
        · cases hGuard
        · dsimp only at hGuard
          have hPre : KhLazyPrecompSpec TL (-12) 4 TR 7 1 nMs mVec midLMap midRMap
              n0 n1 n2 nQ1 nQ2 pairBW quadVec1 gidToQ1 quadVec2 gidToQ2 :=
            kh_closed_pair_precomp_invariants hTF hCycEq hLPF TL (-12) 4 TR 7 1
              nMs mVec mwDummy midLMap midRMap cycVec n0 n1 n2 nQ1 nQ2 pairBW
              quadVec1 gidToQ1 quadVec2 gidToQ2
              hIncL hIncR hIntern hMidL hMidR hCyc hBasis
          have hFilt := piccirillo_gf3_p71_pos3_three_term_filter_eq hTF TL (-12) 4 TR 7 1 3 keepTgt
            nMs mVec midLMap midRMap n0 n1 n2 nQ1 nQ2 pairBW
            quadVec1 gidToQ1 quadVec2 gidToQ2 hPre
          rcases hFilt with ⟨hVL_imp, h_n2_eq, h_row_eq⟩
          have hVL' : khValidDiffSrcBool (piccirilloGf3P71Pos3_FilterDegDiff TL 3 keepTgt) = true :=
            hVL_imp hVL
          have hMatch := kh_closed_pair_lazy_matches_valid TL (-12) 4 TR 7 1 hVL hVR
          have hMatch' := kh_closed_pair_lazy_matches_valid
            (piccirilloGf3P71Pos3_FilterDegDiff TL 3 keepTgt) (-12) 4 TR 7 1 hVL' hVR
          have h_n2_E : n2 = (khClosedPairThreeTerm TL (-12) 4 TR 7 1).n2 := hPre.2.2.1
          have h_sub_props : ∀ k ∈ subKs,
              k < n2 ∧
              (let qId := Nat.sub (khVec65536Get gidToQ2 k) 1
               let qInfo := khVec65536Get quadVec2 qId
               match khIntEq qInfo.1 (Int.add 3 1) with
               | false => true
               | true => keepTgt qInfo.2.1) = true := by
            intro k hk
            have hk_all := List.all_eq_true.mp hGuard k (hSub k hk)
            cases hBle : Nat.ble (Nat.add k 1) n2 <;> rw [hBle] at hk_all
            · cases hk_all
            · rw [Nat.ble_eq] at hBle
              have hk_lt : k < n2 := by change k + 1 ≤ n2 at hBle; omega
              exact ⟨hk_lt, hk_all⟩
          have h_sub_lt_E : ∀ k ∈ subKs, k < (khClosedPairThreeTerm TL (-12) 4 TR 7 1).n2 := by
            intro k hk
            rw [← h_n2_E]
            exact (h_sub_props k hk).1
          have h_sub_lt_E' : ∀ k ∈ subKs,
              k < (khClosedPairThreeTerm (piccirilloGf3P71Pos3_FilterDegDiff TL 3 keepTgt) (-12) 4 TR 7 1).n2 := by
            intro k hk
            rw [h_n2_eq]
            exact h_sub_lt_E k hk
          rw [hMatch'.2.2.2.2 subKs h_sub_lt_E', hMatch.2.2.2.2 subKs h_sub_lt_E]
          apply List.map_congr_left
          intro k hk
          exact h_row_eq k (h_sub_props k hk).1 (h_sub_props k hk).2
  obtain ⟨hVL71, hVR71⟩ := piccirillo_d2_hi_valid_src
  have hGuard71 := piccirillo_gf3_p71_pos3_filt_guard
  have h_fast_tl5 : piccirilloGf3P71Pos3_FastFiltTL5 =
      piccirilloGf3P71Pos3_FilterDegDiff piccirilloDecodedTL5 3
        (khTestBitFast piccirilloGf3P71Pos3_MaskJL71) :=
    h_decode_filt_eq piccirilloTL5FullSpec 3 (khTestBitFast piccirilloGf3P71Pos3_MaskJL71)
  have h_L71_filt : piccirilloGf3P71Pos3_L71FastFilt =
      khClosedPairLazy
        (piccirilloGf3P71Pos3_FilterDegDiff piccirilloDecodedTL5 3
          (khTestBitFast piccirilloGf3P71Pos3_MaskJL71))
        (-12) 4 piccirilloDecodedTR5 7 1 := by
    unfold piccirilloGf3P71Pos3_L71FastFilt
    rw [h_fast_tl5]
  have h_L71_def : piccirilloL71 =
      khClosedPairLazy piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1 := rfl
  have h_sec_def : piccirilloGf3P71_SectorPos3Pairs =
      piccirilloGf3P71_Pos3Seg_0 ++ piccirilloGf3P71_Pos3Seg_1 := rfl
  have h_seg_solve : ∀ (seg : List (ℕ × List (ℕ × KhFrac))),
      (∀ kr ∈ seg, kr ∈ piccirilloGf3P71_SectorPos3Pairs) →
      khMatRowsEqBool (piccirilloGf3P71Pos3_L71FastFilt.evalOutRows (seg.map Prod.fst))
        (seg.map Prod.snd) = true →
      ∀ kr ∈ seg, fOut kr.1 = kr.2 := by
    intro seg hSubPair hSegOk
    have h_rows_eq : piccirilloGf3P71Pos3_L71FastFilt.evalOutRows (seg.map Prod.fst) =
        seg.map Prod.snd := h_matEq _ _ hSegOk
    have h_sub_ks : ∀ k ∈ seg.map Prod.fst,
        k ∈ piccirilloGf3P71_SectorPos3Pairs.map Prod.fst := by
      intro k hk
      rcases List.mem_map.mp hk with ⟨kr, hkr, rfl⟩
      exact List.mem_map.mpr ⟨kr, hSubPair kr hkr, rfl⟩
    have h_bds_ks : ∀ k ∈ seg.map Prod.fst, k < 27377 := by
      intro k hk
      rcases List.mem_map.mp hk with ⟨kr, hkr, rfl⟩
      exact hBds kr (hSubPair kr hkr)
    have h_eval_eq : piccirilloGf3P71Pos3_L71FastFilt.evalOutRows (seg.map Prod.fst) =
        piccirilloL71.evalOutRows (seg.map Prod.fst) := by
      rw [h_L71_filt, h_L71_def]
      exact h_lift_eval piccirilloDecodedTL5 piccirilloDecodedTR5
        (khTestBitFast piccirilloGf3P71Pos3_MaskJL71)
        (piccirilloGf3P71_SectorPos3Pairs.map Prod.fst)
        hVL71 hVR71 hGuard71 (seg.map Prod.fst) h_sub_ks
    rw [h_eval_eq, hOutMap (seg.map Prod.fst) h_bds_ks] at h_rows_eq
    exact h_pairs_eq seg h_rows_eq
  have h_seg0_mem : ∀ kr ∈ piccirilloGf3P71_Pos3Seg_0,
      kr ∈ piccirilloGf3P71_SectorPos3Pairs := by
    intro kr hkr
    rw [h_sec_def]
    exact List.mem_append.mpr (Or.inl hkr)
  have h_seg1_mem : ∀ kr ∈ piccirilloGf3P71_Pos3Seg_1,
      kr ∈ piccirilloGf3P71_SectorPos3Pairs := by
    intro kr hkr
    rw [h_sec_def]
    exact List.mem_append.mpr (Or.inr hkr)
  have h_ok0 := h_seg_solve piccirilloGf3P71_Pos3Seg_0 h_seg0_mem piccirillo_gf3_p71_pos3_seg0
  have h_ok1 := h_seg_solve piccirilloGf3P71_Pos3Seg_1 h_seg1_mem piccirillo_gf3_p71_pos3_seg1
  intro kr hkr
  rw [h_sec_def] at hkr
  rcases List.mem_append.mp hkr with h0 | h1
  · exact h_ok0 kr h0
  · exact h_ok1 kr h1

