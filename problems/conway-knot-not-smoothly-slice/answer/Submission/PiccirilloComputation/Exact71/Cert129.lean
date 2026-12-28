import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part22
import Submission.PiccirilloComputation.Exact71.Cert126

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_pos3_filt_guard : piccirilloGf3P71Pos3_CheckTargetFilterOut piccirilloDecodedTL5 (-12) 4
      piccirilloDecodedTR5 7 1 3 (khTestBitFast piccirilloGf3P71Pos3_MaskJL71)
      (piccirilloGf3P71_SectorPos3Pairs.map Prod.fst) = true :=
by
  decide +kernel


theorem piccirillo_gf3_p71_pos3_three_term_filter_eq (hTF : TrieAndFracSpec) (TL : KhTangleComplex) (hL_lo hL_hi : ℤ)
    (TR : KhTangleComplex) (qTarget hMid : ℤ) (a0 : ℤ) (keepTgt : ℕ → Bool)
    (nMs : ℕ) (mVec : KhVec256 KhMatching) (midLMap midRMap : KhNatTrie (ℕ × ℕ))
    (n0 n1 n2 nQ1 nQ2 : ℕ) (pairBW : KhNatTrie (KhNatTrie ℕ))
    (quadVec1 : KhVec65536 KhTargetQuadInfo) (gidToQ1 : KhVec65536 ℕ)
    (quadVec2 : KhVec65536 KhTargetQuadInfo) (gidToQ2 : KhVec65536 ℕ) :
    KhLazyPrecompSpec TL hL_lo hL_hi TR qTarget hMid nMs mVec midLMap midRMap
      n0 n1 n2 nQ1 nQ2 pairBW quadVec1 gidToQ1 quadVec2 gidToQ2 →
    let TL' := piccirilloGf3P71Pos3_FilterDegDiff TL a0 keepTgt
    let E := khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid
    let E' := khClosedPairThreeTerm TL' hL_lo hL_hi TR qTarget hMid
    (khValidDiffSrcBool TL = true → khValidDiffSrcBool TL' = true) ∧
    E'.n2 = E.n2 ∧
    ∀ k < n2,
      (let qId := Nat.sub (khVec65536Get gidToQ2 k) 1
       let qInfo := khVec65536Get quadVec2 qId
       match khIntEq qInfo.1 (Int.add a0 1) with
       | false => true
       | true => keepTgt qInfo.2.1) = true →
      (khTrieGet E'.dOutByTgt k).getD [] = (khTrieGet E.dOutByTgt k).getD [] :=
by
  intro hPre TL' E E'
  rcases hTF with ⟨_tf_can_emp, _tf_can_set, tf_can2_emp, tf_can2_set,
    tf_get_set, tf_get2_set2, tf_get4_set4, _tf_get5_set5,
    _tf_isEmpty_get, _tf_isEmpty_iff, tf_toList, tf_enc_inj,
    _tf_intLe, tf_intEq, _tf_rest⟩
  unfold KhLazyPrecompSpec at hPre
  dsimp only at hPre
  obtain ⟨P, hP_def⟩ : ∃ P, khBuildPairPrecomp TL hL_lo hL_hi TR qTarget hMid = P := ⟨_, rfl⟩
  rw [hP_def] at hPre
  rcases hPre with ⟨_hp_n0, _hp_n1, _hp_n2,
    _hp_n1_le, _hp_n2_le, _hp_nQ1_le, _hp_nQ2_le,
    _hp_nQ1_zero, _hp_nQ2_zero, _hp_front,
    _hp_nodupL, _hp_nodupR, _hp_nMs_le, _hp_mVec,
    _hp_midL, _hp_midR, _hp_outL, _hp_outR, _hp_encBds,
    _hp_actNodup, hp_actIff, hp_pairTrie, _hp_pairBW,
    _hp_slot1, hp_slot2⟩

  let keepEdge : ((ℕ × ℕ) × KhCobLinComb) → Bool :=
    fun e => match e with | ((_, jL), _) => keepTgt jL
  let filtDeg : KhTangleDeg → KhTangleDeg :=
    fun d =>
      match khIntEq d.h a0 with
      | true => KhTangleDeg.mk d.h d.objs (d.diff.filter keepEdge)
      | false => d
  have hTL'_eq : TL' = { frontier := TL.frontier, degs := TL.degs.map filtDeg } := rfl
  have h_filt_h : ∀ d : KhTangleDeg, (filtDeg d).h = d.h := by
    intro d; dsimp only [filtDeg]; cases khIntEq d.h a0 <;> rfl
  have h_filt_objs : ∀ d : KhTangleDeg, (filtDeg d).objs = d.objs := by
    intro d; dsimp only [filtDeg]; cases khIntEq d.h a0 <;> rfl
  have h_filt_diff_sub : ∀ (d : KhTangleDeg) e, e ∈ (filtDeg d).diff → e ∈ d.diff := by
    intro d
    dsimp only [filtDeg]
    cases khIntEq d.h a0
    · intro _ he; exact he
    · intro _ he; exact (List.mem_filter.mp he).1

  have h_valid_pres : khValidDiffSrcBool TL = true → khValidDiffSrcBool TL' = true := by
    intro hVL
    unfold khValidDiffSrcBool at hVL ⊢
    rw [hTL'_eq]
    dsimp only
    rw [List.all_eq_true] at hVL ⊢
    intro d' hd'
    obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hd'
    rw [h_filt_objs d]
    have hd_ok := hVL d hd_mem
    rw [List.all_eq_true] at hd_ok ⊢
    intro e he
    exact hd_ok e (h_filt_diff_sub d e he)

  obtain ⟨P', hP'_def⟩ : ∃ P', khBuildPairPrecomp TL' hL_lo hL_hi TR qTarget hMid = P' := ⟨_, rfl⟩
  let winPred : KhTangleDeg → Bool := fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi
  let degsL : List KhTangleDeg := TL.degs.filter winPred
  have h_win_comp : winPred ∘ filtDeg = winPred := by
    funext d
    dsimp only [Function.comp_apply, winPred]
    rw [h_filt_h d]
  have h_degsL' : TL'.degs.filter winPred = degsL.map filtDeg := by
    rw [hTL'_eq]
    dsimp only
    rw [List.filter_map, h_win_comp]
  have h_fold_filt : ∀ {α : Type} (step : α → KhTangleDeg → α) (ds : List KhTangleDeg) (init : α),
      (∀ acc d, step acc (filtDeg d) = step acc d) →
      (ds.map filtDeg).foldl step init = ds.foldl step init := by
    intro α step ds init h_step
    rw [List.foldl_map]
    congr 1
    funext acc d
    exact h_step acc d

  let outLEdgeStep (aEnc : ℕ)
      (tr' : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))) :
      ((ℕ × ℕ) × KhCobLinComb) → KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))) :=
    fun ((iL, jL), lc) =>
      let cur := (khTrieGet2 tr' aEnc iL).getD []
      khTrieSet2 tr' aEnc iL (some ((jL, lc) :: cur))
  let outLDegStep (tr : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))))
      (d : KhTangleDeg) : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))) :=
    if khIntEq d.h hL_hi then tr
    else
      let aEnc := khEncodeInt d.h
      d.diff.foldl (outLEdgeStep aEnc) tr

  have hP_And_OutL :
      P' = { P with outLTrie := P'.outLTrie } ∧
      P.outLTrie = degsL.foldl outLDegStep .empty ∧
      P'.outLTrie = (degsL.map filtDeg).foldl outLDegStep .empty := by
    have h1 := hP_def
    have h2 := hP'_def
    unfold khBuildPairPrecomp at h1 h2
    have h_front : TL'.frontier = TL.frontier := rfl
    have h_fL : TL.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi) = degsL := rfl
    have h_fL' : TL'.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi) =
        degsL.map filtDeg := h_degsL'
    dsimp only at h1 h2
    rw [h_fL] at h1
    rw [h_front, h_fL'] at h2
    let msStep : List KhMatching → KhTangleDeg → List KhMatching :=
      fun ms d => d.objs.foldl (fun ms' (M, _) =>
        if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms
    have h_allMs : (degsL.map filtDeg ++ TR.degs).foldl msStep [] =
        (degsL ++ TR.degs).foldl msStep [] := by
      rw [List.foldl_append, List.foldl_append]
      congr 1
      exact h_fold_filt msStep degsL [] (fun acc d => by simp only [msStep, h_filt_objs])
    change (let allMs := (degsL.map filtDeg ++ TR.degs).foldl msStep []; _) = P' at h2
    rw [h_allMs] at h2
    dsimp only at h2
    let allMs := (degsL ++ TR.degs).foldl msStep []
    let mIdxOf (M : KhMatching) : ℕ :=
      ((List.range allMs.length).find? (fun i => khMatchingEq (allMs.getD i []) M)).getD 0
    let mTrie : KhNatTrie KhMatching :=
      (List.range allMs.length).foldl (fun tr i => khTrieSet tr i (allMs[i]?)) .empty
    let getM0 (mid : ℕ) : KhMatching := (khTrieGet mTrie mid).getD []
    let cycLenTrie : KhNatTrie (KhNatTrie ℕ) :=
      (List.range allMs.length).foldl (fun tr1 i =>
        let m1 := getM0 i
        (List.range allMs.length).foldl (fun tr2 j =>
          let m2 := getM0 j
          khTrieSet2 tr2 i j (some (khCyclesOfMatchings m1 m2).length)) tr1) .empty
    let midLStep : KhNatTrie (KhNatTrie ℕ) → KhTangleDeg → KhNatTrie (KhNatTrie ℕ) :=
      fun tr d =>
        let aEnc := khEncodeInt d.h
        (List.range d.objs.length).foldl (fun tr' iL =>
          khTrieSet2 tr' aEnc iL (some (mIdxOf (d.objs.getD iL ([], 0)).1))) tr
    have h_midL : (degsL.map filtDeg).foldl midLStep .empty = degsL.foldl midLStep .empty :=
      h_fold_filt midLStep degsL .empty (fun acc d => by simp only [midLStep, h_filt_h, h_filt_objs])
    let midLTrie := degsL.foldl midLStep .empty
    let midRTrie : KhNatTrie (KhNatTrie ℕ) := TR.degs.foldl (fun tr d =>
      let bEnc := khEncodeInt d.h
      (List.range d.objs.length).foldl (fun tr' iR =>
        khTrieSet2 tr' bEnc iR (some (mIdxOf (d.objs.getD iR ([], 0)).1))) tr) .empty
    let basisStep :
        ((ℕ × ℕ × ℕ) ×
          KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
          List (ℤ × ℕ × ℤ × ℕ)) →
        KhTangleDeg →
        ((ℕ × ℕ × ℕ) ×
          KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
          List (ℤ × ℕ × ℤ × ℕ)) :=
      fun stL dL =>
        let a := dL.h
        let aEnc := khEncodeInt a
        TR.degs.foldl (fun stR dR =>
          let b := dR.h
          let bEnc := khEncodeInt b
          let h := a + b
          if !khIntLe (hMid - 1) h || !khIntLe h (hMid + 1) then stR
          else
            let degSlot : ℕ := if khIntEq h (hMid - 1) then 0 else if khIntEq h hMid then 1 else 2
            (List.range dL.objs.length).foldl (fun stIL iL =>
              let (_, qL) := dL.objs.getD iL ([], 0)
              let midL := (khTrieGet2 midLTrie aEnc iL).getD 0
              (List.range dR.objs.length).foldl (fun ((c0, c1, c2), pTr, actRev) iR =>
                let (_, qR) := dR.objs.getD iR ([], 0)
                let midR := (khTrieGet2 midRTrie bEnc iR).getD 0
                let c := (khTrieGet2 cycLenTrie midL midR).getD 0
                let twoPop : ℤ := qTarget - qL - qR + (c : ℤ)
                if !khIntNonneg twoPop || !khIntLe twoPop (2 * (c : ℤ)) || !khIntEven twoPop then
                  ((c0, c1, c2), pTr, actRev)
                else
                  let reqPop : ℕ := twoPop.toNat >>> 1
                  let baseGid : ℕ := if Nat.beq degSlot 0 then c0 else if Nat.beq degSlot 1 then c1 else c2
                  let (added, bMap) := (List.range (1 <<< c)).foldl (fun (cnt, bm) bits =>
                    if Nat.beq (khPopcount bits) reqPop then
                      (cnt + 1, khTrieSet bm bits (some (baseGid + cnt)))
                    else (cnt, bm)) (0, .empty)
                  if Nat.beq added 0 then ((c0, c1, c2), pTr, actRev)
                  else
                    let newCounts :=
                      if Nat.beq degSlot 0 then (c0 + added, c1, c2)
                      else if Nat.beq degSlot 1 then (c0, c1 + added, c2)
                      else (c0, c1, c2 + added)
                    (newCounts,
                     khTrieSet4 pTr aEnc iL bEnc iR (some (degSlot, bMap)),
                     if Nat.blt degSlot 2 then (a, iL, b, iR) :: actRev else actRev))
                stIL) stR) stL
    let outRTrie : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))) := TR.degs.foldl (fun tr d =>
      let bEnc := khEncodeInt d.h
      d.diff.foldl (fun tr' ((iR, jR), lc) =>
        let cur := (khTrieGet2 tr' bEnc iR).getD []
        khTrieSet2 tr' bEnc iR (some ((jR, lc) :: cur))) tr) .empty
    change (match degsL.foldl basisStep ((0, 0, 0), .empty, []) with
      | ((n0, n1, n2), pairTrie, activePairsRev) =>
          ({ frontier := TL.frontier, n0 := n0, n1 := n1, n2 := n2, mTrie := mTrie,
             midLTrie := midLTrie, midRTrie := midRTrie, pairTrie := pairTrie,
             outLTrie := degsL.foldl outLDegStep .empty, outRTrie := outRTrie,
             activePairs := activePairsRev.reverse } : KhPairPrecomp)) = P at h1
    change (let midLTrie' := (degsL.map filtDeg).foldl midLStep .empty; _) = P' at h2
    rw [h_midL] at h2
    dsimp only at h2
    have h_basis : (degsL.map filtDeg).foldl basisStep ((0, 0, 0), .empty, []) =
        degsL.foldl basisStep ((0, 0, 0), .empty, []) :=
      h_fold_filt basisStep degsL ((0, 0, 0), .empty, [])
        (fun acc d => by simp only [basisStep, h_filt_h, h_filt_objs])
    change (match (degsL.map filtDeg).foldl basisStep ((0, 0, 0), .empty, []) with
      | ((n0, n1, n2), pairTrie, activePairsRev) =>
          ({ frontier := TL.frontier, n0 := n0, n1 := n1, n2 := n2, mTrie := mTrie,
             midLTrie := midLTrie, midRTrie := midRTrie, pairTrie := pairTrie,
             outLTrie := (degsL.map filtDeg).foldl outLDegStep .empty, outRTrie := outRTrie,
             activePairs := activePairsRev.reverse } : KhPairPrecomp)) = P' at h2
    rw [h_basis] at h2
    rcases degsL.foldl basisStep ((0, 0, 0), .empty, []) with ⟨⟨c0, c1, c2⟩, pTr, actRev⟩
    dsimp only at h1 h2
    rw [← h1, ← h2]
    exact ⟨rfl, rfl, rfl⟩

  rcases hP_And_OutL with ⟨hP'_eq, hP_outL, hP'_outL⟩

  have h_n2_eq : E'.n2 = E.n2 := by
    change (khClosedPairThreeTerm TL' hL_lo hL_hi TR qTarget hMid).n2 =
      (khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid).n2
    unfold khClosedPairThreeTerm
    dsimp only
    rw [hP'_def, hP_def, hP'_eq]

  let a0Enc : ℕ := khEncodeInt a0
  let OutLInv (tr tr' : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))) : Prop :=
    (∀ k1 iL, k1 ≠ a0Enc → (khTrieGet2 tr' k1 iL).getD [] = (khTrieGet2 tr k1 iL).getD []) ∧
    (∀ iL, (khTrieGet2 tr' a0Enc iL).getD [] =
      ((khTrieGet2 tr a0Enc iL).getD []).filter (fun p => keepTgt p.1))

  have hOutL_edges_ne : ∀ (aEnc : ℕ), aEnc ≠ a0Enc →
      ∀ (es : List ((ℕ × ℕ) × KhCobLinComb)) tr tr',
        OutLInv tr tr' →
        OutLInv (es.foldl (outLEdgeStep aEnc) tr) (es.foldl (outLEdgeStep aEnc) tr') := by
    intro aEnc hNe es
    induction es with
    | nil => intro tr tr' hInv; exact hInv
    | cons e rest ih =>
        rcases e with ⟨⟨iL0, jL0⟩, lc0⟩
        intro tr tr' hInv
        simp only [List.foldl_cons]
        apply ih
        dsimp only [outLEdgeStep]
        rw [hInv.1 aEnc iL0 hNe]
        refine ⟨?_, ?_⟩
        · intro k1 iL hk1
          rw [tf_get2_set2, tf_get2_set2]
          by_cases hcond : k1 = aEnc ∧ iL = iL0
          · rw [if_pos hcond, if_pos hcond]
          · rw [if_neg hcond, if_neg hcond]
            exact hInv.1 k1 iL hk1
        · intro iL
          rw [tf_get2_set2, tf_get2_set2]
          have hcond : ¬ (a0Enc = aEnc ∧ iL = iL0) := fun h => hNe h.1.symm
          rw [if_neg hcond, if_neg hcond]
          exact hInv.2 iL

  have hOutL_edges_eq : ∀ (es : List ((ℕ × ℕ) × KhCobLinComb)) tr tr',
      OutLInv tr tr' →
      OutLInv (es.foldl (outLEdgeStep a0Enc) tr)
        ((es.filter keepEdge).foldl (outLEdgeStep a0Enc) tr') := by
    intro es
    induction es with
    | nil => intro tr tr' hInv; exact hInv
    | cons e rest ih =>
        rcases e with ⟨⟨iL0, jL0⟩, lc0⟩
        intro tr tr' hInv
        rw [List.filter_cons]
        have h_ke : keepEdge ((iL0, jL0), lc0) = keepTgt jL0 := rfl
        rw [h_ke]
        cases hk : keepTgt jL0
        · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
          apply ih
          dsimp only [outLEdgeStep]
          refine ⟨?_, ?_⟩
          · intro k1 iL hk1
            rw [tf_get2_set2]
            have hcond : ¬ (k1 = a0Enc ∧ iL = iL0) := fun h => hk1 h.1
            rw [if_neg hcond]
            exact hInv.1 k1 iL hk1
          · intro iL
            rw [tf_get2_set2]
            by_cases hi : iL = iL0
            · rw [hi, if_pos ⟨rfl, rfl⟩]
              dsimp only [Option.getD]
              rw [List.filter_cons]
              dsimp only
              rw [hk]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hInv.2 iL0
            · have hcond : ¬ (a0Enc = a0Enc ∧ iL = iL0) := fun h => hi h.2
              rw [if_neg hcond]
              exact hInv.2 iL
        · simp only [↓reduceIte, List.foldl_cons]
          apply ih
          dsimp only [outLEdgeStep]
          refine ⟨?_, ?_⟩
          · intro k1 iL hk1
            rw [tf_get2_set2, tf_get2_set2]
            have hcond : ¬ (k1 = a0Enc ∧ iL = iL0) := fun h => hk1 h.1
            rw [if_neg hcond, if_neg hcond]
            exact hInv.1 k1 iL hk1
          · intro iL
            rw [tf_get2_set2, tf_get2_set2]
            by_cases hi : iL = iL0
            · rw [hi, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
              dsimp only [Option.getD]
              rw [List.filter_cons]
              dsimp only
              rw [hk]
              simp only [↓reduceIte]
              exact congrArg ((jL0, lc0) :: ·) (hInv.2 iL0)
            · have hcond : ¬ (a0Enc = a0Enc ∧ iL = iL0) := fun h => hi h.2
              rw [if_neg hcond, if_neg hcond]
              exact hInv.2 iL

  have hOutL_degs : ∀ (ds : List KhTangleDeg) tr tr',
      OutLInv tr tr' →
      OutLInv (ds.foldl outLDegStep tr) ((ds.map filtDeg).foldl outLDegStep tr') := by
    intro ds
    induction ds with
    | nil => intro tr tr' hInv; exact hInv
    | cons d rest ih =>
        intro tr tr' hInv
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        dsimp only [outLDegStep]
        rw [h_filt_h d]
        cases khIntEq d.h hL_hi
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hEqA0 : khIntEq d.h a0
          · have hNeH : d.h ≠ a0 := by
              intro hEq
              have hTrue : khIntEq d.h a0 = true := (tf_intEq d.h a0).mpr hEq
              rw [hEqA0] at hTrue
              cases hTrue
            have hNeEnc : khEncodeInt d.h ≠ a0Enc := fun hEnc => hNeH (tf_enc_inj hEnc)
            have h_fd : filtDeg d = d := by
              dsimp only [filtDeg]
              rw [hEqA0]
            rw [h_fd]
            exact hOutL_edges_ne (khEncodeInt d.h) hNeEnc d.diff tr tr' hInv
          · have hEqH : d.h = a0 := (tf_intEq d.h a0).mp hEqA0
            have h_fd_diff : (filtDeg d).diff = d.diff.filter keepEdge := by
              dsimp only [filtDeg]
              rw [hEqA0]
            rw [h_fd_diff, hEqH]
            exact hOutL_edges_eq d.diff tr tr' hInv
        · simp only [↓reduceIte]
          exact hInv

  have hOutL : OutLInv P.outLTrie P'.outLTrie := by
    rw [hP_outL, hP'_outL]
    exact hOutL_degs degsL .empty .empty ⟨fun _ _ _ => rfl, fun _ => rfl⟩

  refine ⟨h_valid_pres, h_n2_eq, ?_⟩
  intro k _hk hKGuard

  have h_drop_cannot_hit_k :
      ∀ (iL : ℕ) (b : ℤ) (iR degSlot tgtSlot : ℕ)
        (srcBMap tgtBMap : KhNatTrie ℕ) (jL b1 : ℕ),
        (a0, iL, b, iR) ∈ P.activePairs →
        khTrieGet4 P.pairTrie (khEncodeInt a0) iL (khEncodeInt b) iR = some (degSlot, srcBMap) →
        Nat.beq degSlot 0 = false →
        keepTgt jL = false →
        khTrieGet4 P.pairTrie (khEncodeInt (a0 + 1)) jL (khEncodeInt b) iR = some (tgtSlot, tgtBMap) →
        khTrieGet tgtBMap b1 ≠ some k := by
    intro iL b iR degSlot tgtSlot srcBMap tgtBMap jL b1
      hAct hSrc hDsNe0 hKeepF hTgt hHit
    obtain ⟨degSlot', srcBMap', hSrc', hLt2⟩ := (hp_actIff a0 iL b iR).mp hAct
    rw [hSrc] at hSrc'
    have hDsEq : degSlot = degSlot' := (Prod.mk.inj (Option.some.inj hSrc')).1
    have hDsNe : degSlot ≠ 0 := by
      intro h0
      rw [h0] at hDsNe0
      cases hDsNe0
    have hDs1 : degSlot = 1 := by omega
    have hSlotSrc := (hp_pairTrie a0 iL b iR degSlot srcBMap hSrc).2.2.2.2
    rw [hDs1] at hSlotSrc
    have hab : a0 + b = hMid := by
      split_ifs at hSlotSrc <;> omega
    have hSlotTgt := (hp_pairTrie (a0 + 1) jL b iR tgtSlot tgtBMap hTgt).2.2.2.2
    have hTs2 : tgtSlot = 2 := by
      split_ifs at hSlotTgt <;> omega
    rw [hTs2] at hTgt
    have hQ := hp_slot2.2.2 (a0 + 1) jL b iR tgtBMap b1 k hTgt hHit
    have hq1 : (khVec65536Get quadVec2 (khVec65536Get gidToQ2 k - 1)).1 = a0 + 1 :=
      hQ.2.2.1
    have hq2 : (khVec65536Get quadVec2 (khVec65536Get gidToQ2 k - 1)).2.1 = jL :=
      hQ.2.2.2.1
    have hGuardSimpl :
        (match khIntEq (khVec65536Get quadVec2 (khVec65536Get gidToQ2 k - 1)).1 (a0 + 1) with
         | false => true
         | true => keepTgt (khVec65536Get quadVec2 (khVec65536Get gidToQ2 k - 1)).2.1) = true :=
      hKGuard
    rw [hq1, hq2, (tf_intEq (a0 + 1) (a0 + 1)).mpr rfl] at hGuardSimpl
    dsimp only at hGuardSimpl
    rw [hKeepF] at hGuardSimpl
    cases hGuardSimpl

  let getM (mid : ℕ) : KhMatching := (khTrieGet P.mTrie mid).getD []
  let addMat (mTrie : KhNatTrie (KhNatTrie KhFrac)) (sGid tGid : ℕ) (val : KhFrac) :
      KhNatTrie (KhNatTrie KhFrac) :=
    if khFracIsZero val then mTrie
    else
      let cur := (khTrieGet2 mTrie tGid sGid).getD khFracZero
      let nv := khFracAdd cur val
      khTrieSet2 mTrie tGid sGid (if khFracIsZero nv then none else some nv)

  have h_add_canon2 : ∀ mTrie sGid tGid val,
      IsCanonicalTrie2 mTrie → IsCanonicalTrie2 (addMat mTrie sGid tGid val) := by
    intro mTrie sGid tGid val hCan2
    dsimp only [addMat]
    cases khFracIsZero val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact tf_can2_set _ _ _ _ hCan2
    · simp only [↓reduceIte]
      exact hCan2

  have h_add_skip : ∀ mTrie sGid tGid val,
      tGid ≠ k → khTrieGet (addMat mTrie sGid tGid val) k = khTrieGet mTrie k := by
    intro mTrie sGid tGid val hNe
    dsimp only [addMat]
    cases khFracIsZero val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold khTrieSet2
      rw [tf_get_set, if_neg (Ne.symm hNe)]
    · simp only [↓reduceIte]

  have h_add_congr : ∀ mTrie mTrie' sGid tGid val,
      khTrieGet mTrie k = khTrieGet mTrie' k →
      khTrieGet (addMat mTrie sGid tGid val) k = khTrieGet (addMat mTrie' sGid tGid val) k := by
    intro mTrie mTrie' sGid tGid val hEq
    by_cases htk : tGid = k
    · rw [htk]
      dsimp only [addMat]
      cases khFracIsZero val
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hGet2 : khTrieGet2 mTrie k sGid = khTrieGet2 mTrie' k sGid := by
          unfold khTrieGet2
          rw [hEq]
        rw [hGet2]
        unfold khTrieSet2
        rw [hEq, tf_get_set, tf_get_set, if_pos rfl, if_pos rfl]
      · simp only [↓reduceIte]
        exact hEq
    · rw [h_add_skip mTrie sGid tGid val htk, h_add_skip mTrie' sGid tGid val htk]
      exact hEq

  let triplesFold (srcBMap tgtBMap : KhNatTrie ℕ) (c0 : KhFrac)
      (ts : List (ℕ × ℕ × ℕ)) (mInit : KhNatTrie (KhNatTrie KhFrac)) :
      KhNatTrie (KhNatTrie KhFrac) :=
    ts.foldl (fun mAcc (b0, b1, wt) =>
      match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
      | some sG, some tG => addMat mAcc sG tG (khFracMul c0 (true, wt, 1))
      | _, _ => mAcc) mInit

  have h_tr_canon2 : ∀ srcBMap tgtBMap c0 ts mInit,
      IsCanonicalTrie2 mInit →
      IsCanonicalTrie2 (triplesFold srcBMap tgtBMap c0 ts mInit) := by
    intro srcBMap tgtBMap c0 ts
    induction ts with
    | nil => intro mInit hCan2; exact hCan2
    | cons tr rest ih =>
        rcases tr with ⟨b0, b1, wt⟩
        intro mInit hCan2
        dsimp only [triplesFold]
        simp only [List.foldl_cons]
        apply ih
        rcases khTrieGet srcBMap b0 with _ | sG <;>
          rcases khTrieGet tgtBMap b1 with _ | tG
        · exact hCan2
        · exact hCan2
        · exact hCan2
        · exact h_add_canon2 mInit sG tG (khFracMul c0 (true, wt, 1)) hCan2

  have h_tr_skip : ∀ srcBMap tgtBMap c0 ts mInit,
      (∀ b1, khTrieGet tgtBMap b1 ≠ some k) →
      khTrieGet (triplesFold srcBMap tgtBMap c0 ts mInit) k = khTrieGet mInit k := by
    intro srcBMap tgtBMap c0 ts
    induction ts with
    | nil => intro mInit _; rfl
    | cons tr rest ih =>
        rcases tr with ⟨b0, b1, wt⟩
        intro mInit hNoHit
        dsimp only [triplesFold]
        simp only [List.foldl_cons]
        rw [ih _ hNoHit]
        rcases khTrieGet srcBMap b0 with _ | sG <;>
          rcases ht : khTrieGet tgtBMap b1 with _ | tG
        · rfl
        · rfl
        · rfl
        · have hNe : tG ≠ k := fun heq => hNoHit b1 (heq ▸ ht)
          exact h_add_skip mInit sG tG (khFracMul c0 (true, wt, 1)) hNe

  have h_tr_congr : ∀ srcBMap tgtBMap c0 ts mInit mInit',
      khTrieGet mInit k = khTrieGet mInit' k →
      khTrieGet (triplesFold srcBMap tgtBMap c0 ts mInit) k =
        khTrieGet (triplesFold srcBMap tgtBMap c0 ts mInit') k := by
    intro srcBMap tgtBMap c0 ts
    induction ts with
    | nil => intro mInit mInit' hEq; exact hEq
    | cons tr rest ih =>
        rcases tr with ⟨b0, b1, wt⟩
        intro mInit mInit' hEq
        dsimp only [triplesFold]
        simp only [List.foldl_cons]
        apply ih
        rcases khTrieGet srcBMap b0 with _ | sG <;>
          rcases khTrieGet tgtBMap b1 with _ | tG
        · exact hEq
        · exact hEq
        · exact hEq
        · exact h_add_congr mInit mInit' sG tG (khFracMul c0 (true, wt, 1)) hEq

  let IsValidBCache
      (bC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) : Prop :=
    ∀ k1 k2 k3 k4 ts,
      khTrieGet4 bC k1 k2 k3 k4 = some ts →
      ts = khClosedPairBlock P.frontier (getM k1) k2 (getM k3) (getM k4)

  let SingleInv
      (st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) : Prop :=
    IsCanonicalTrie2 st.2.1 ∧ IsValidBCache st.2.2

  let StepInv
      (st st' : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) : Prop :=
    SingleInv st ∧ SingleInv st' ∧ khTrieGet st.2.1 k = khTrieGet st'.2.1 k

  have h_bCache_step :
      ∀ (bC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))))
        (k1 m k3 k4 : ℕ),
        IsValidBCache bC →
        let res := match khTrieGet4 bC k1 m k3 k4 with
          | some ts => (ts, bC)
          | none =>
              let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
              (ts, khTrieSet4 bC k1 m k3 k4 (some ts))
        res.1 = khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4) ∧
        IsValidBCache res.2 := by
    intro bC k1 m k3 k4 hBC
    dsimp only
    rcases hg : khTrieGet4 bC k1 m k3 k4 with _ | ts
    · dsimp only
      refine ⟨rfl, ?_⟩
      intro k1' k2' k3' k4' ts' hGet
      rw [tf_get4_set4] at hGet
      split_ifs at hGet with hEqK
      · rw [hEqK.1, hEqK.2.1, hEqK.2.2.1, hEqK.2.2.2]
        exact (Option.some.inj hGet).symm
      · exact hBC k1' k2' k3' k4' ts' hGet
    · dsimp only
      exact ⟨hBC k1 m k3 k4 ts hg, hBC⟩

  let lcStep (degSlot k1 k3 k4 : ℕ) (scaleFn : KhFrac → KhFrac)
      (srcBMap tgtBMap : KhNatTrie ℕ) :
      (KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) →
      (ℕ × KhFrac) →
      (KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) :=
    fun (iT2, oT2, bC2) (m, coeff) =>
      let c0 := scaleFn coeff
      let (triples, bC3) := match khTrieGet4 bC2 k1 m k3 k4 with
        | some ts => (ts, bC2)
        | none =>
            let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
            (ts, khTrieSet4 bC2 k1 m k3 k4 (some ts))
      let updTrie := triplesFold srcBMap tgtBMap c0 triples
        (if Nat.beq degSlot 0 then iT2 else oT2)
      if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3)

  have h_one_lc_skip : ∀ degSlot k1 k3 k4 scaleFn srcBMap tgtBMap (mc : ℕ × KhFrac) st,
      (Nat.beq degSlot 0 = false → ∀ b1, khTrieGet tgtBMap b1 ≠ some k) →
      SingleInv st →
      SingleInv (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap st mc) ∧
      khTrieGet (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap st mc).2.1 k =
        khTrieGet st.2.1 k := by
    intro degSlot k1 k3 k4 scaleFn srcBMap tgtBMap mc st hNoHit hSt
    rcases mc with ⟨m, coeff⟩
    rcases st with ⟨iT2, oT2, bC2⟩
    have hBC_s := h_bCache_step bC2 k1 m k3 k4 hSt.2
    dsimp only at hBC_s
    dsimp only [lcStep]
    cases hDs0 : Nat.beq degSlot 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨h_tr_canon2 _ _ _ _ _ hSt.1, hBC_s.2⟩, h_tr_skip _ _ _ _ _ (hNoHit hDs0)⟩
    · simp only [↓reduceIte]
      exact ⟨⟨hSt.1, hBC_s.2⟩, trivial⟩

  have h_lc_skip : ∀ degSlot k1 k3 k4 scaleFn srcBMap tgtBMap (lc : KhCobLinComb) st,
      (Nat.beq degSlot 0 = false → ∀ b1, khTrieGet tgtBMap b1 ≠ some k) →
      SingleInv st →
      SingleInv (lc.foldl (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap) st) ∧
      khTrieGet (lc.foldl (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap) st).2.1 k =
        khTrieGet st.2.1 k := by
    intro degSlot k1 k3 k4 scaleFn srcBMap tgtBMap lc
    induction lc with
    | nil => intro st _ hSt; exact ⟨hSt, rfl⟩
    | cons mc rest ih =>
        intro st hNoHit hSt
        simp only [List.foldl_cons]
        obtain ⟨hMidInv, hMidEq⟩ :=
          h_one_lc_skip degSlot k1 k3 k4 scaleFn srcBMap tgtBMap mc st hNoHit hSt
        obtain ⟨hFinInv, hFinEq⟩ := ih _ hNoHit hMidInv
        exact ⟨hFinInv, hFinEq.trans hMidEq⟩

  have h_one_lc_lockstep : ∀ degSlot k1 k3 k4 scaleFn srcBMap tgtBMap (mc : ℕ × KhFrac) st st',
      StepInv st st' →
      StepInv (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap st mc)
        (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap st' mc) := by
    intro degSlot k1 k3 k4 scaleFn srcBMap tgtBMap mc st st' hInv
    rcases mc with ⟨m, coeff⟩
    rcases st with ⟨iT2, oT2, bC2⟩
    rcases st' with ⟨iT2', oT2', bC2'⟩
    have hBC_s := h_bCache_step bC2 k1 m k3 k4 hInv.1.2
    have hBC_s' := h_bCache_step bC2' k1 m k3 k4 hInv.2.1.2
    dsimp only at hBC_s hBC_s'
    dsimp only [lcStep]
    rw [hBC_s.1, hBC_s'.1]
    cases Nat.beq degSlot 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨h_tr_canon2 _ _ _ _ _ hInv.1.1, hBC_s.2⟩,
             ⟨h_tr_canon2 _ _ _ _ _ hInv.2.1.1, hBC_s'.2⟩,
             h_tr_congr _ _ _ _ _ _ hInv.2.2⟩
    · simp only [↓reduceIte]
      exact ⟨⟨hInv.1.1, hBC_s.2⟩, ⟨hInv.2.1.1, hBC_s'.2⟩, hInv.2.2⟩

  have h_lc_lockstep : ∀ degSlot k1 k3 k4 scaleFn srcBMap tgtBMap (lc : KhCobLinComb) st st',
      StepInv st st' →
      StepInv (lc.foldl (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap) st)
        (lc.foldl (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap) st') := by
    intro degSlot k1 k3 k4 scaleFn srcBMap tgtBMap lc
    induction lc with
    | nil => intro st st' hInv; exact hInv
    | cons mc rest ih =>
        intro st st' hInv
        simp only [List.foldl_cons]
        exact ih _ _ (h_one_lc_lockstep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap mc st st' hInv)

  let edgeStep (degSlot : ℕ) (getTgt : ℕ → Option (ℕ × KhNatTrie ℕ))
      (k1 : ℕ) (k3Of : ℕ → ℕ) (k4 : ℕ) (scaleFn : KhFrac → KhFrac) (srcBMap : KhNatTrie ℕ) :
      (KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) →
      (ℕ × KhCobLinComb) →
      (KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) :=
    fun (iT, oT, bC) (jIdx, lc) =>
      match getTgt jIdx with
      | none => (iT, oT, bC)
      | some (_, tgtBMap) =>
          lc.foldl (lcStep degSlot k1 (k3Of jIdx) k4 scaleFn srcBMap tgtBMap) (iT, oT, bC)

  have h_edges_eq : ∀ degSlot getTgt k1 k3Of k4 scaleFn srcBMap
      (es : List (ℕ × KhCobLinComb)) st st',
      StepInv st st' →
      StepInv (es.foldl (edgeStep degSlot getTgt k1 k3Of k4 scaleFn srcBMap) st)
        (es.foldl (edgeStep degSlot getTgt k1 k3Of k4 scaleFn srcBMap) st') := by
    intro degSlot getTgt k1 k3Of k4 scaleFn srcBMap es
    induction es with
    | nil => intro st st' hInv; exact hInv
    | cons p rest ih =>
        rcases p with ⟨jIdx, lc⟩
        intro st st' hInv
        rcases st with ⟨iT, oT, bC⟩
        rcases st' with ⟨iT', oT', bC'⟩
        simp only [List.foldl_cons]
        apply ih
        dsimp only [edgeStep]
        rcases getTgt jIdx with _ | ⟨slot', tgtBMap⟩
        · exact hInv
        · exact h_lc_lockstep degSlot k1 (k3Of jIdx) k4 scaleFn srcBMap tgtBMap lc
            (iT, oT, bC) (iT', oT', bC') hInv

  have h_edges_filt : ∀ degSlot getTgt k1 k3Of k4 scaleFn srcBMap
      (es : List (ℕ × KhCobLinComb)) st st',
      (∀ jL lc, (jL, lc) ∈ es → keepTgt jL = false → Nat.beq degSlot 0 = false →
        ∀ slot' tgtBMap, getTgt jL = some (slot', tgtBMap) → ∀ b1, khTrieGet tgtBMap b1 ≠ some k) →
      StepInv st st' →
      StepInv (es.foldl (edgeStep degSlot getTgt k1 k3Of k4 scaleFn srcBMap) st)
        ((es.filter (fun p => keepTgt p.1)).foldl
          (edgeStep degSlot getTgt k1 k3Of k4 scaleFn srcBMap) st') := by
    intro degSlot getTgt k1 k3Of k4 scaleFn srcBMap es
    induction es with
    | nil => intro st st' _ hInv; exact hInv
    | cons p rest ih =>
        rcases p with ⟨jL, lc⟩
        intro st st' hExcl hInv
        rcases st with ⟨iT, oT, bC⟩
        rcases st' with ⟨iT', oT', bC'⟩
        rw [List.filter_cons]
        dsimp only
        have hExclRest : ∀ jL' lc', (jL', lc') ∈ rest → keepTgt jL' = false →
            Nat.beq degSlot 0 = false →
            ∀ slot' tgtBMap, getTgt jL' = some (slot', tgtBMap) →
              ∀ b1, khTrieGet tgtBMap b1 ≠ some k :=
          fun jL' lc' hIn => hExcl jL' lc' (List.mem_cons_of_mem _ hIn)
        cases hk : keepTgt jL
        · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
          apply ih _ _ hExclRest
          dsimp only [edgeStep]
          rcases hTgt : getTgt jL with _ | ⟨slot', tgtBMap⟩
          · exact hInv
          · have hSkip := h_lc_skip degSlot k1 (k3Of jL) k4 scaleFn srcBMap tgtBMap lc
              (iT, oT, bC)
              (fun hDs0 => hExcl jL lc List.mem_cons_self hk hDs0 slot' tgtBMap hTgt)
              hInv.1
            exact ⟨hSkip.1, hInv.2.1, hSkip.2.trans hInv.2.2⟩
        · simp only [↓reduceIte, List.foldl_cons]
          apply ih _ _ hExclRest
          dsimp only [edgeStep]
          rcases getTgt jL with _ | ⟨slot', tgtBMap⟩
          · exact hInv
          · exact h_lc_lockstep degSlot k1 (k3Of jL) k4 scaleFn srcBMap tgtBMap lc
              (iT, oT, bC) (iT', oT', bC') hInv

  have h_active_fold : ∀ (qs : List (ℤ × ℕ × ℤ × ℕ)) st st',
      (∀ q ∈ qs, q ∈ P.activePairs) →
      StepInv st st' →
      StepInv (qs.foldl (khPairStepActive P) st) (qs.foldl (khPairStepActive P') st') := by
    intro qs
    induction qs with
    | nil => intro st st' _ hInv; exact hInv
    | cons quad rest ih =>
        rcases quad with ⟨a, iL, b, iR⟩
        intro st st' hSub hInv
        rcases st with ⟨iT0, oT0, bC0⟩
        rcases st' with ⟨iT0', oT0', bC0'⟩
        simp only [List.foldl_cons]
        apply ih _ _ (fun q hq => hSub q (List.mem_cons_of_mem _ hq))
        have hStepP' :
            khPairStepActive P' (iT0', oT0', bC0') (a, iL, b, iR) =
              khPairStepActive { P with outLTrie := P'.outLTrie } (iT0', oT0', bC0') (a, iL, b, iR) := by
          rw [← hP'_eq]
        rw [hStepP']
        unfold khPairStepActive
        dsimp only
        rcases hSrc : khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt b) iR with
          _ | ⟨degSlot, srcBMap⟩
        · dsimp only
          exact hInv
        · dsimp only
          let aEnc := khEncodeInt a
          let bEnc := khEncodeInt b
          let a1Enc := khEncodeInt (a + 1)
          let midL0 := (khTrieGet2 P.midLTrie aEnc iL).getD 0
          let midR0 := (khTrieGet2 P.midRTrie bEnc iR).getD 0
          let stepL := edgeStep degSlot (fun jL => khTrieGet4 P.pairTrie a1Enc jL bEnc iR)
            midL0 (fun jL => (khTrieGet2 P.midLTrie a1Enc jL).getD 0) midR0
            (fun coeff => coeff) srcBMap
          have hInv1 :
              StepInv (((khTrieGet2 P.outLTrie aEnc iL).getD []).foldl stepL (iT0, oT0, bC0))
                (((khTrieGet2 P'.outLTrie aEnc iL).getD []).foldl stepL (iT0', oT0', bC0')) := by
            dsimp only [stepL]
            by_cases ha : a = a0
            · have hEncEq : aEnc = a0Enc := congrArg khEncodeInt ha
              rw [hEncEq, hOutL.2 iL]
              refine h_edges_filt degSlot (fun jL => khTrieGet4 P.pairTrie a1Enc jL bEnc iR) midL0
                (fun jL => (khTrieGet2 P.midLTrie a1Enc jL).getD 0) midR0 (fun coeff => coeff) srcBMap
                ((khTrieGet2 P.outLTrie a0Enc iL).getD []) (iT0, oT0, bC0) (iT0', oT0', bC0') ?_ hInv
              intro jL _ _ hKeepF hDsNe0 slot' tgtBMap hTgt b1
              have hAct0 : (a0, iL, b, iR) ∈ P.activePairs := by
                rw [← ha]; exact hSub (a, iL, b, iR) List.mem_cons_self
              have hSrc0 :
                  khTrieGet4 P.pairTrie (khEncodeInt a0) iL (khEncodeInt b) iR =
                    some (degSlot, srcBMap) := by
                rw [← ha]; exact hSrc
              have hTgt0 :
                  khTrieGet4 P.pairTrie (khEncodeInt (a0 + 1)) jL (khEncodeInt b) iR =
                    some (slot', tgtBMap) := by
                dsimp only [a1Enc, bEnc] at hTgt
                rw [← ha]; exact hTgt
              exact h_drop_cannot_hit_k iL b iR degSlot slot' srcBMap tgtBMap jL b1
                hAct0 hSrc0 hDsNe0 hKeepF hTgt0
            · have hNeEnc : aEnc ≠ a0Enc := fun hEnc => ha (tf_enc_inj hEnc)
              rw [hOutL.1 aEnc iL hNeEnc]
              exact h_edges_eq degSlot (fun jL => khTrieGet4 P.pairTrie a1Enc jL bEnc iR) midL0
                (fun jL => (khTrieGet2 P.midLTrie a1Enc jL).getD 0) midR0 (fun coeff => coeff) srcBMap
                ((khTrieGet2 P.outLTrie aEnc iL).getD []) (iT0, oT0, bC0) (iT0', oT0', bC0') hInv
          let sgn : KhFrac := if khIntEven a then khFracOne else khFracNegOne
          let b1Enc := khEncodeInt (b + 1)
          let edgesR := (khTrieGet2 P.outRTrie bEnc iR).getD []
          let stepR := edgeStep degSlot (fun jR => khTrieGet4 P.pairTrie aEnc iL b1Enc jR)
            midR0 (fun jR => (khTrieGet2 P.midRTrie b1Enc jR).getD 0) midL0
            (fun coeff => khFracMul sgn coeff) srcBMap
          change StepInv
            (match ((khTrieGet2 P.outLTrie aEnc iL).getD []).foldl stepL (iT0, oT0, bC0) with
             | (inTr1, outTr1, bCache1) => edgesR.foldl stepR (inTr1, outTr1, bCache1))
            (match ((khTrieGet2 P'.outLTrie aEnc iL).getD []).foldl stepL (iT0', oT0', bC0') with
             | (inTr1', outTr1', bCache1') => edgesR.foldl stepR (inTr1', outTr1', bCache1'))
          rcases hSt1 : ((khTrieGet2 P.outLTrie aEnc iL).getD []).foldl stepL (iT0, oT0, bC0) with
            ⟨inTr1, outTr1, bCache1⟩
          rcases hSt1' : ((khTrieGet2 P'.outLTrie aEnc iL).getD []).foldl stepL (iT0', oT0', bC0') with
            ⟨inTr1', outTr1', bCache1'⟩
          rw [hSt1, hSt1'] at hInv1
          dsimp only [stepR]
          exact h_edges_eq degSlot (fun jR => khTrieGet4 P.pairTrie aEnc iL b1Enc jR) midR0
            (fun jR => (khTrieGet2 P.midRTrie b1Enc jR).getD 0) midL0 (fun coeff => khFracMul sgn coeff) srcBMap
            edgesR (inTr1, outTr1, bCache1) (inTr1', outTr1', bCache1') hInv1

  let flatStep (acc : KhNatTrie (List (ℕ × KhFrac))) (p : ℕ × KhNatTrie KhFrac) :
      KhNatTrie (List (ℕ × KhFrac)) :=
    match p with
    | (t, sTr) => khTrieSet acc t (some (khTrieToList sTr))

  have h_flat_not_mem : ∀ (xs : List (ℕ × KhNatTrie KhFrac))
      (acc : KhNatTrie (List (ℕ × KhFrac))),
      k ∉ xs.map Prod.fst →
      khTrieGet (xs.foldl flatStep acc) k = khTrieGet acc k := by
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons p rest ih =>
        rcases p with ⟨t, sTr⟩
        intro acc hNotMem
        simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
        simp only [List.foldl_cons]
        rw [ih _ hNotMem.2]
        dsimp only [flatStep]
        rw [tf_get_set, if_neg hNotMem.1]

  have h_flat_mem : ∀ (xs : List (ℕ × KhNatTrie KhFrac))
      (acc : KhNatTrie (List (ℕ × KhFrac))) (sTr0 : KhNatTrie KhFrac),
      (xs.map Prod.fst).Nodup →
      (k, sTr0) ∈ xs →
      khTrieGet (xs.foldl flatStep acc) k = some (khTrieToList sTr0) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ hMem; nomatch hMem
    | cons p rest ih =>
        rcases p with ⟨t, sTr⟩
        intro acc sTr0 hNd hMem
        rw [List.map_cons, List.nodup_cons] at hNd
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hMem with hEq | hInRest
        · have hk_eq : k = t := (Prod.mk.inj hEq).1
          have hs_eq : sTr0 = sTr := (Prod.mk.inj hEq).2
          rw [← hk_eq] at hNd
          rw [h_flat_not_mem rest _ hNd.1]
          dsimp only [flatStep]
          rw [tf_get_set, if_pos hk_eq, hs_eq]
        · exact ih _ sTr0 hNd.2 hInRest

  have h_flatten_get : ∀ (matTrie : KhNatTrie (KhNatTrie KhFrac)),
      IsCanonicalTrie2 matTrie →
      khTrieGet ((khTrieToList matTrie).foldl flatStep
        (.empty : KhNatTrie (List (ℕ × KhFrac)))) k =
        (khTrieGet matTrie k).map khTrieToList := by
    intro matTrie hCan2
    obtain ⟨hNd, hMem⟩ := tf_toList matTrie hCan2.1
    rcases hg : khTrieGet matTrie k with _ | sTr0
    · have hNotIn : k ∉ (khTrieToList matTrie).map Prod.fst := by
        intro hIn
        obtain ⟨p, hp_mem, hp_fst⟩ := List.mem_map.mp hIn
        rcases p with ⟨t, sTr⟩
        dsimp only at hp_fst
        rw [hp_fst] at hp_mem
        have hSome : khTrieGet matTrie k = some sTr := (hMem k sTr).mp hp_mem
        rw [hg] at hSome
        cases hSome
      rw [h_flat_not_mem _ _ hNotIn]
      rfl
    · have hIn : (k, sTr0) ∈ khTrieToList matTrie := (hMem k sTr0).mpr hg
      exact h_flat_mem _ _ sTr0 hNd hIn

  have hP'_act : P'.activePairs = P.activePairs := by rw [hP'_eq]
  have hInitInv : StepInv (.empty, .empty, .empty) (.empty, .empty, .empty) :=
    ⟨⟨tf_can2_emp, fun _ _ _ _ _ h => nomatch h⟩,
     ⟨tf_can2_emp, fun _ _ _ _ _ h => nomatch h⟩,
     rfl⟩
  have hFinalInv :
      StepInv (P.activePairs.foldl (khPairStepActive P) (.empty, .empty, .empty))
        (P'.activePairs.foldl (khPairStepActive P') (.empty, .empty, .empty)) := by
    rw [hP'_act]
    exact h_active_fold P.activePairs (.empty, .empty, .empty) (.empty, .empty, .empty)
      (fun _ hq => hq) hInitInv

  change (khTrieGet (khClosedPairThreeTerm TL' hL_lo hL_hi TR qTarget hMid).dOutByTgt k).getD [] =
    (khTrieGet (khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid).dOutByTgt k).getD []
  unfold khClosedPairThreeTerm
  dsimp only
  rw [hP'_def, hP_def]
  rcases hF : P.activePairs.foldl (khPairStepActive P) (.empty, .empty, .empty) with ⟨_, dOut, _⟩
  rcases hF' : P'.activePairs.foldl (khPairStepActive P') (.empty, .empty, .empty) with ⟨_, dOut', _⟩
  rw [hF, hF'] at hFinalInv
  dsimp only
  change (khTrieGet ((khTrieToList dOut').foldl flatStep (.empty : KhNatTrie (List (ℕ × KhFrac)))) k).getD [] =
    (khTrieGet ((khTrieToList dOut).foldl flatStep (.empty : KhNatTrie (List (ℕ × KhFrac)))) k).getD []
  rw [h_flatten_get dOut' hFinalInv.2.1.1, h_flatten_get dOut hFinalInv.1.1, hFinalInv.2.2]

