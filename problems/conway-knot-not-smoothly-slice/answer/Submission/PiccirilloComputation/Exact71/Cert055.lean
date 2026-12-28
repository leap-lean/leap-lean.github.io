import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part18
import Submission.PiccirilloComputation.Exact71.Cert051

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_meta_cert : piccirilloD2Hi_MetaCertBool piccirilloDecodedTL5 piccirilloDecodedTR5 = true :=
by
  decide +kernel


theorem piccirillo_d2_hi_target_band_three_term_eq (hTF : TrieAndFracSpec)
    (TL : KhTangleComplex) (hL_lo hL_hi : ℤ)
    (TR : KhTangleComplex) (qTarget hMid : ℤ)
    (a0_sel : ℤ) (jL_lo jL_hi : ℕ)
    (nMs : ℕ) (mVec : KhVec256 KhMatching)
    (midLMap midRMap : KhNatTrie (ℕ × ℕ))
    (n0 n1 n2 nQ1 nQ2 : ℕ) (pairBW : KhNatTrie (KhNatTrie ℕ))
    (quadVec1 : KhVec65536 KhTargetQuadInfo) (gidToQ1 : KhVec65536 ℕ)
    (quadVec2 : KhVec65536 KhTargetQuadInfo) (gidToQ2 : KhVec65536 ℕ)
    (hPre : KhLazyPrecompSpec TL hL_lo hL_hi TR qTarget hMid nMs mVec midLMap midRMap
      n0 n1 n2 nQ1 nQ2 pairBW quadVec1 gidToQ1 quadVec2 gidToQ2) :
    let E := khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid
    let E' := khClosedPairThreeTerm (piccirilloD2Hi_FilterTargetBand TL a0_sel jL_lo jL_hi)
      hL_lo hL_hi TR qTarget hMid
    E'.n2 = E.n2 ∧
    ∀ k < n2,
      let q1 := khVec65536Get gidToQ2 k
      q1 ≠ 0 →
      let qInfo := khVec65536Get quadVec2 (Nat.sub q1 1)
      qInfo.1 = a0_sel + 1 →
      jL_lo ≤ qInfo.2.1 →
      qInfo.2.1 < jL_hi →
      (khTrieGet E'.dOutByTgt k).getD [] = (khTrieGet E.dOutByTgt k).getD [] :=
by
  dsimp only
  rcases hTF with ⟨tf_can_emp, tf_can_set, _, _, tf_get_set, tf_get2_set2, tf_get4_set4,
    _, _, _, tf_toList, tf_enc_inj, _, tf_intEq, _⟩
  obtain ⟨TL', hTL'_def⟩ :
      ∃ x, piccirilloD2Hi_FilterTargetBand TL a0_sel jL_lo jL_hi = x := ⟨_, rfl⟩
  rw [hTL'_def]
  obtain ⟨P, hP_def⟩ : ∃ P, khBuildPairPrecomp TL hL_lo hL_hi TR qTarget hMid = P := ⟨_, rfl⟩
  obtain ⟨P', hP'_def⟩ : ∃ P', khBuildPairPrecomp TL' hL_lo hL_hi TR qTarget hMid = P' := ⟨_, rfl⟩
  unfold KhLazyPrecompSpec at hPre
  rw [hP_def] at hPre
  dsimp only at hPre
  rcases hPre with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hp_actIff, hp_pairTrie, _, _, hp_slot2⟩
  
  let keepJ (jL : ℕ) : Bool := Nat.ble jL_lo jL && Nat.ble (Nat.add jL 1) jL_hi
  let filtDeg (d : KhTangleDeg) : KhTangleDeg :=
    { h := d.h,
      objs := d.objs,
      diff := match khIntEq d.h a0_sel with
              | true => d.diff.filter (fun e => match e with | ((_, jL), _) => keepJ jL)
              | false => [] }
  let inWin (d : KhTangleDeg) : Bool := khIntLe hL_lo d.h && khIntLe d.h hL_hi
  let degsL := TL.degs.filter inWin
  let degsL' := TL'.degs.filter inWin
  have hTL'_front : TL'.frontier = TL.frontier := by
    rw [← hTL'_def]
    rfl
  have h_degsL' : degsL' = degsL.map filtDeg := by
    dsimp only [degsL', degsL]
    rw [← hTL'_def]
    exact List.filter_map
  let stepMs (ms : List KhMatching) (d : KhTangleDeg) : List KhMatching :=
    d.objs.foldl (fun ms' (M, _) =>
      if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms
  let allMs : List KhMatching := (degsL ++ TR.degs).foldl stepMs []
  let allMs' : List KhMatching := (degsL' ++ TR.degs).foldl stepMs []
  have h_allMs_eq : allMs' = allMs := by
    dsimp only [allMs', allMs]
    rw [h_degsL', List.foldl_append, List.foldl_append, List.foldl_map]
  let mIdxOfFn (ms : List KhMatching) (M : KhMatching) : ℕ :=
    ((List.range ms.length).find? (fun i => khMatchingEq (ms.getD i []) M)).getD 0
  let mTrieFn (ms : List KhMatching) : KhNatTrie KhMatching :=
    (List.range ms.length).foldl (fun tr i => khTrieSet tr i (ms[i]?)) .empty
  let cycTrieFn (ms : List KhMatching) : KhNatTrie (KhNatTrie ℕ) :=
    let mTr := mTrieFn ms
    let getM_loc (mid : ℕ) : KhMatching := (khTrieGet mTr mid).getD []
    (List.range ms.length).foldl (fun tr1 i =>
      let m1 := getM_loc i
      (List.range ms.length).foldl (fun tr2 j =>
        let m2 := getM_loc j
        khTrieSet2 tr2 i j (some (khCyclesOfMatchings m1 m2).length)) tr1) .empty
  let midLFn (ms : List KhMatching) (ds : List KhTangleDeg) : KhNatTrie (KhNatTrie ℕ) :=
    ds.foldl (fun tr d =>
      let aEnc := khEncodeInt d.h
      (List.range d.objs.length).foldl (fun tr' iL =>
        khTrieSet2 tr' aEnc iL (some (mIdxOfFn ms (d.objs.getD iL ([], 0)).1))) tr) .empty
  let midRFn (ms : List KhMatching) : KhNatTrie (KhNatTrie ℕ) :=
    TR.degs.foldl (fun tr d =>
      let bEnc := khEncodeInt d.h
      (List.range d.objs.length).foldl (fun tr' iR =>
        khTrieSet2 tr' bEnc iR (some (mIdxOfFn ms (d.objs.getD iR ([], 0)).1))) tr) .empty
  have h_midL_eq : midLFn allMs' degsL' = midLFn allMs degsL := by
    dsimp only [midLFn]
    rw [h_allMs_eq, h_degsL', List.foldl_map]
  let basisFn (cycTr midLTr midRTr : KhNatTrie (KhNatTrie ℕ)) (ds : List KhTangleDeg) :
      (ℕ × ℕ × ℕ) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
      List (ℤ × ℕ × ℤ × ℕ) :=
    let hLo := hMid - 1
    let hHi := hMid + 1
    ds.foldl (fun stL dL =>
      let a := dL.h
      let aEnc := khEncodeInt a
      TR.degs.foldl (fun stR dR =>
        let b := dR.h
        let bEnc := khEncodeInt b
        let h := a + b
        if !khIntLe hLo h || !khIntLe h hHi then stR
        else
          let degSlot : ℕ := if khIntEq h hLo then 0 else if khIntEq h hMid then 1 else 2
          (List.range dL.objs.length).foldl (fun stIL iL =>
            let (_, qL) := dL.objs.getD iL ([], 0)
            let midL := (khTrieGet2 midLTr aEnc iL).getD 0
            (List.range dR.objs.length).foldl (fun ((c0, c1, c2), pTr, actRev) iR =>
              let (_, qR) := dR.objs.getD iR ([], 0)
              let midR := (khTrieGet2 midRTr bEnc iR).getD 0
              let c := (khTrieGet2 cycTr midL midR).getD 0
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
              stIL) stR) stL) ((0, 0, 0), .empty, [])
  have h_basis_eq :
      basisFn (cycTrieFn allMs') (midLFn allMs' degsL') (midRFn allMs') degsL' =
        basisFn (cycTrieFn allMs) (midLFn allMs degsL) (midRFn allMs) degsL := by
    rw [h_midL_eq, h_allMs_eq]
    dsimp only [basisFn]
    rw [h_degsL', List.foldl_map]
  let addOut (aEnc : ℕ) (tr' : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))) :
      (ℕ × ℕ) × KhCobLinComb → KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))) :=
    fun ((iL, jL), lc) =>
      let cur := (khTrieGet2 tr' aEnc iL).getD []
      khTrieSet2 tr' aEnc iL (some ((jL, lc) :: cur))
  let outStep (tr : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))) (d : KhTangleDeg) :=
    if khIntEq d.h hL_hi then tr
    else d.diff.foldl (addOut (khEncodeInt d.h)) tr
  let outRTrie_val : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))) :=
    TR.degs.foldl (fun tr d =>
      let bEnc := khEncodeInt d.h
      d.diff.foldl (fun tr' ((iR, jR), lc) =>
        let cur := (khTrieGet2 tr' bEnc iR).getD []
        khTrieSet2 tr' bEnc iR (some ((jR, lc) :: cur))) tr) .empty
  let mkFromParts (B : List ℕ) (mTr : KhNatTrie KhMatching)
      (midLTr midRTr : KhNatTrie (KhNatTrie ℕ))
      (bas : (ℕ × ℕ × ℕ) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
        List (ℤ × ℕ × ℤ × ℕ))
      (outL : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))) : KhPairPrecomp :=
    let ((c0, c1, c2), pTr, actRev) := bas
    { frontier := B, n0 := c0, n1 := c1, n2 := c2, mTrie := mTr,
      midLTrie := midLTr, midRTrie := midRTr, pairTrie := pTr,
      outLTrie := outL, outRTrie := outRTrie_val, activePairs := actRev.reverse }
  have hP_mk :
      P = mkFromParts TL.frontier (mTrieFn allMs) (midLFn allMs degsL) (midRFn allMs)
        (basisFn (cycTrieFn allMs) (midLFn allMs degsL) (midRFn allMs) degsL)
        (degsL.foldl outStep .empty) :=
    hP_def.symm
  have hP'_mk :
      P' = mkFromParts TL'.frontier (mTrieFn allMs') (midLFn allMs' degsL') (midRFn allMs')
        (basisFn (cycTrieFn allMs') (midLFn allMs' degsL') (midRFn allMs') degsL')
        (degsL'.foldl outStep .empty) :=
    hP'_def.symm
  have hP'_struct_and_outL :
      P' = { P with outLTrie := P'.outLTrie } ∧
      P'.outLTrie = (degsL.map filtDeg).foldl outStep .empty ∧
      P.outLTrie = degsL.foldl outStep .empty := by
    rw [hTL'_front, h_basis_eq, h_midL_eq, h_allMs_eq, h_degsL'] at hP'_mk
    generalize basisFn (cycTrieFn allMs) (midLFn allMs degsL) (midRFn allMs) degsL = bas
      at hP_mk hP'_mk
    rcases bas with ⟨⟨c0, c1, c2⟩, pTr, actRev⟩
    dsimp only [mkFromParts] at hP_mk hP'_mk
    rw [hP_mk, hP'_mk]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hP'_struct, hP'_outL_def, hP_outL_def⟩ := hP'_struct_and_outL
  have h_n2_eq :
      (khClosedPairThreeTerm TL' hL_lo hL_hi TR qTarget hMid).n2 =
        (khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid).n2 := by
    change (khBuildPairPrecomp TL' hL_lo hL_hi TR qTarget hMid).n2 =
      (khBuildPairPrecomp TL hL_lo hL_hi TR qTarget hMid).n2
    rw [hP'_def, hP_def, hP'_struct]
  refine ⟨h_n2_eq, ?_⟩
  
  let OutLRel (tr' tr : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))) : Prop :=
    (∀ (a : ℤ) (iL : ℕ), a ≠ a0_sel → (khTrieGet2 tr' (khEncodeInt a) iL).getD [] = []) ∧
    (∀ (iL : ℕ),
      (khTrieGet2 tr' (khEncodeInt a0_sel) iL).getD [] =
        ((khTrieGet2 tr (khEncodeInt a0_sel) iL).getD []).filter (fun p => keepJ p.1))
  have h_addOut_other :
      ∀ (aEnc k1 k2 : ℕ) (es : List ((ℕ × ℕ) × KhCobLinComb))
        (tr : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))),
        k1 ≠ aEnc →
        khTrieGet2 (es.foldl (addOut aEnc) tr) k1 k2 = khTrieGet2 tr k1 k2 := by
    intro aEnc k1 k2 es
    induction es with
    | nil => intro tr _; rfl
    | cons e rest ih =>
        intro tr hNe
        rcases e with ⟨⟨iL, jL⟩, lc⟩
        simp only [List.foldl_cons]
        rw [ih _ hNe]
        dsimp only [addOut]
        rw [tf_get2_set2, if_neg (fun h => hNe h.1)]
  have h_addOut_sel :
      ∀ (es : List ((ℕ × ℕ) × KhCobLinComb))
        (tr' tr : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))),
        OutLRel tr' tr →
        let a0Enc := khEncodeInt a0_sel
        let es' := es.filter (fun e => match e with | ((_, jL), _) => keepJ jL)
        OutLRel (es'.foldl (addOut a0Enc) tr') (es.foldl (addOut a0Enc) tr) := by
    intro es
    induction es with
    | nil =>
        intro tr' tr hRel
        exact hRel
    | cons e rest ih =>
        intro tr' tr hRel
        rcases e with ⟨⟨s, jL⟩, lc⟩
        dsimp only
        cases hK : keepJ jL
        · simp only [List.filter_cons, hK, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
          apply ih tr' (addOut (khEncodeInt a0_sel) tr ((s, jL), lc))
          refine ⟨hRel.1, fun iL => ?_⟩
          dsimp only [addOut]
          rw [tf_get2_set2]
          by_cases his : iL = s
          · subst his
            rw [if_pos ⟨rfl, rfl⟩, Option.getD_some, List.filter_cons, hK]
            rw [if_neg (fun h => Bool.noConfusion h)]
            exact hRel.2 iL
          · rw [if_neg (fun h => his h.2)]
            exact hRel.2 iL
        · simp only [List.filter_cons, hK, ↓reduceIte, List.foldl_cons]
          apply ih (addOut (khEncodeInt a0_sel) tr' ((s, jL), lc))
            (addOut (khEncodeInt a0_sel) tr ((s, jL), lc))
          refine ⟨fun a iL ha => ?_, fun iL => ?_⟩
          · have hEncNe : khEncodeInt a ≠ khEncodeInt a0_sel := fun h => ha (tf_enc_inj h)
            dsimp only [addOut]
            rw [tf_get2_set2, if_neg (fun h => hEncNe h.1)]
            exact hRel.1 a iL ha
          · dsimp only [addOut]
            rw [tf_get2_set2, tf_get2_set2]
            by_cases his : iL = s
            · subst his
              rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, Option.getD_some, Option.getD_some,
                  List.filter_cons, hK, if_pos rfl, hRel.2 iL]
            · rw [if_neg (fun h => his h.2), if_neg (fun h => his h.2)]
              exact hRel.2 iL
  have h_outL_fold :
      ∀ (ds : List KhTangleDeg)
        (tr' tr : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))),
        OutLRel tr' tr →
        OutLRel (ds.foldl (fun acc d => outStep acc (filtDeg d)) tr') (ds.foldl outStep tr) := by
    intro ds
    induction ds with
    | nil => intro tr' tr hRel; exact hRel
    | cons d rest ih =>
        intro tr' tr hRel
        simp only [List.foldl_cons]
        dsimp only [outStep]
        have h_fh : (filtDeg d).h = d.h := rfl
        rw [h_fh]
        cases hHiEq : khIntEq d.h hL_hi
        · rw [if_neg (fun h => Bool.noConfusion h), if_neg (fun h => Bool.noConfusion h)]
          dsimp only [filtDeg]
          cases hSel : khIntEq d.h a0_sel
          · dsimp only [List.foldl_nil]
            apply ih tr' (d.diff.foldl (addOut (khEncodeInt d.h)) tr)
            have hNe : a0_sel ≠ d.h := by
              intro hEq
              rw [(tf_intEq d.h a0_sel).mpr hEq.symm] at hSel
              cases hSel
            have hEncNe : khEncodeInt a0_sel ≠ khEncodeInt d.h := fun h => hNe (tf_enc_inj h)
            refine ⟨hRel.1, fun iL => ?_⟩
            rw [h_addOut_other (khEncodeInt d.h) (khEncodeInt a0_sel) iL d.diff tr hEncNe]
            exact hRel.2 iL
          · dsimp only
            have hd_eq : d.h = a0_sel := (tf_intEq d.h a0_sel).mp hSel
            rw [hd_eq]
            exact ih _ _ (h_addOut_sel d.diff tr' tr hRel)
        · rw [if_pos rfl, if_pos rfl]
          exact ih tr' tr hRel
  have h_outL_rel : OutLRel P'.outLTrie P.outLTrie := by
    rw [hP'_outL_def, List.foldl_map, hP_outL_def]
    exact h_outL_fold degsL .empty .empty ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  
  intro k _ _ hq_a1 hq_lo hq_hi
  have h_hit_imp_band :
      ∀ (a : ℤ) (iL : ℕ) (b : ℤ) (iR degSlot jL ds_tgt : ℕ)
        (srcBMap tgtBMap : KhNatTrie ℕ) (b1 : ℕ),
        (a, iL, b, iR) ∈ P.activePairs →
        khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt b) iR = some (degSlot, srcBMap) →
        Nat.beq degSlot 0 = false →
        khTrieGet4 P.pairTrie (khEncodeInt (a + 1)) jL (khEncodeInt b) iR = some (ds_tgt, tgtBMap) →
        khTrieGet tgtBMap b1 = some k →
        a = a0_sel ∧ keepJ jL = true := by
    intro a iL b iR degSlot jL ds_tgt srcBMap tgtBMap b1 hAct hSrc hBeq0 hTgt hHit
    obtain ⟨ds', _, hSrc', hds_lt2⟩ := (hp_actIff a iL b iR).mp hAct
    rw [hSrc] at hSrc'
    have hds_eq : degSlot = ds' := (Prod.mk.inj (Option.some.inj hSrc')).1
    have hds_ne0 : degSlot ≠ 0 := by
      intro h0
      rw [Nat.beq_eq.mpr h0] at hBeq0
      cases hBeq0
    have hds1 : degSlot = 1 := by omega
    have hSrcSpec := (hp_pairTrie a iL b iR degSlot srcBMap hSrc).2.2.2.2
    rw [hds1] at hSrcSpec
    have hab : a + b = hMid := by
      split_ifs at hSrcSpec <;> omega
    have hTgtSpec := (hp_pairTrie (a + 1) jL b iR ds_tgt tgtBMap hTgt).2.2.2.2
    have hds2 : ds_tgt = 2 := by
      split_ifs at hTgtSpec <;> omega
    rw [hds2] at hTgt
    have hSlot := hp_slot2.2.2 (a + 1) jL b iR tgtBMap b1 k hTgt hHit
    have ha1_eq : (khVec65536Get quadVec2 (Nat.sub (khVec65536Get gidToQ2 k) 1)).1 = a + 1 :=
      hSlot.2.2.1
    have hjL_eq : (khVec65536Get quadVec2 (Nat.sub (khVec65536Get gidToQ2 k) 1)).2.1 = jL :=
      hSlot.2.2.2.1
    have ha_eq : a = a0_sel := by
      have : a0_sel + 1 = a + 1 := hq_a1.symm.trans ha1_eq
      omega
    have hj_lo : jL_lo ≤ jL := hjL_eq ▸ hq_lo
    have hj_hi : Nat.add jL 1 ≤ jL_hi := Nat.succ_le_of_lt (hjL_eq ▸ hq_hi)
    have hKeep : keepJ jL = true := by
      dsimp only [keepJ]
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
      exact ⟨hj_lo, hj_hi⟩
    exact ⟨ha_eq, hKeep⟩
  
  let addMatEntry (mTrie : KhNatTrie (KhNatTrie KhFrac)) (sGid tGid : ℕ) (val : KhFrac) :
      KhNatTrie (KhNatTrie KhFrac) :=
    if khFracIsZero val then mTrie
    else
      let cur := (khTrieGet2 mTrie tGid sGid).getD khFracZero
      let nv := khFracAdd cur val
      khTrieSet2 mTrie tGid sGid (if khFracIsZero nv then none else some nv)
  let getM (mid : ℕ) : KhMatching := (khTrieGet P.mTrie mid).getD []
  let BCacheInv (bC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) : Prop :=
    ∀ k1 m k3 k4 ts,
      khTrieGet4 bC k1 m k3 k4 = some ts →
      ts = khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
  let StateSync
      (st' st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) : Prop :=
    IsCanonicalTrie st'.2.1 ∧
    IsCanonicalTrie st.2.1 ∧
    BCacheInv st'.2.2 ∧
    BCacheInv st.2.2 ∧
    khTrieGet st'.2.1 k = khTrieGet st.2.1 k
  have h_addMat_miss :
      ∀ (mTrie : KhNatTrie (KhNatTrie KhFrac)) (sGid tGid : ℕ) (val : KhFrac),
        IsCanonicalTrie mTrie →
        k ≠ tGid →
        IsCanonicalTrie (addMatEntry mTrie sGid tGid val) ∧
          khTrieGet (addMatEntry mTrie sGid tGid val) k = khTrieGet mTrie k := by
    intro mTrie sGid tGid val hCan hNe
    dsimp only [addMatEntry]
    cases khFracIsZero val
    · rw [if_neg (fun h : false = true => Bool.noConfusion h)]
      unfold khTrieSet2
      refine ⟨tf_can_set mTrie tGid _ hCan, ?_⟩
      rw [tf_get_set, if_neg hNe]
    · rw [if_pos (rfl : true = true)]
      exact ⟨hCan, rfl⟩
  have h_addMat_sync :
      ∀ (mTrie' mTrie : KhNatTrie (KhNatTrie KhFrac)) (sGid tGid : ℕ) (val : KhFrac),
        IsCanonicalTrie mTrie' →
        IsCanonicalTrie mTrie →
        khTrieGet mTrie' k = khTrieGet mTrie k →
        IsCanonicalTrie (addMatEntry mTrie' sGid tGid val) ∧
          IsCanonicalTrie (addMatEntry mTrie sGid tGid val) ∧
          khTrieGet (addMatEntry mTrie' sGid tGid val) k =
            khTrieGet (addMatEntry mTrie sGid tGid val) k := by
    intro mTrie' mTrie sGid tGid val hCan' hCan hEq
    by_cases hk_eq : k = tGid
    · subst hk_eq
      dsimp only [addMatEntry]
      cases khFracIsZero val
      · rw [if_neg (fun h : false = true => Bool.noConfusion h),
            if_neg (fun h : false = true => Bool.noConfusion h)]
        have hGet2 : khTrieGet2 mTrie' k sGid = khTrieGet2 mTrie k sGid := by
          unfold khTrieGet2
          rw [hEq]
        rw [hGet2]
        unfold khTrieSet2
        refine ⟨tf_can_set mTrie' k _ hCan', tf_can_set mTrie k _ hCan, ?_⟩
        rw [hEq, tf_get_set, tf_get_set, if_pos rfl, if_pos rfl]
      · rw [if_pos (rfl : true = true), if_pos (rfl : true = true)]
        exact ⟨hCan', hCan, hEq⟩
    · obtain ⟨hC', hG'⟩ := h_addMat_miss mTrie' sGid tGid val hCan' hk_eq
      obtain ⟨hC, hG⟩ := h_addMat_miss mTrie sGid tGid val hCan hk_eq
      exact ⟨hC', hC, hG'.trans (hEq.trans hG.symm)⟩
  have h_bCache_step :
      ∀ (bC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))))
        (k1 m k3 k4 : ℕ),
        BCacheInv bC →
        let res := match khTrieGet4 bC k1 m k3 k4 with
          | some ts => (ts, bC)
          | none =>
              let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
              (ts, khTrieSet4 bC k1 m k3 k4 (some ts))
        res.1 = khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4) ∧
          BCacheInv res.2 := by
    intro bC k1 m k3 k4 hBC
    dsimp only
    cases hg : khTrieGet4 bC k1 m k3 k4 with
    | none =>
        refine ⟨rfl, ?_⟩
        intro k1' m' k3' k4' ts' hGet'
        rw [tf_get4_set4] at hGet'
        split_ifs at hGet' with hEqs
        · rcases hEqs with ⟨rfl, rfl, rfl, rfl⟩
          exact (Option.some.inj hGet').symm
        · exact hBC k1' m' k3' k4' ts' hGet'
    | some ts =>
        exact ⟨hBC k1 m k3 k4 ts hg, hBC⟩
  let tripleStep (srcBMap tgtBMap : KhNatTrie ℕ) (c : KhFrac)
      (mAcc : KhNatTrie (KhNatTrie KhFrac)) : ℕ × ℕ × ℕ → KhNatTrie (KhNatTrie KhFrac) :=
    fun (b0, b1, wt) =>
      match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
      | some sG, some tG => addMatEntry mAcc sG tG (khFracMul c (true, wt, 1))
      | _, _ => mAcc
  have h_triples_miss :
      ∀ (ts : List (ℕ × ℕ × ℕ)) (srcBMap tgtBMap : KhNatTrie ℕ) (c : KhFrac)
        (oT : KhNatTrie (KhNatTrie KhFrac)),
        IsCanonicalTrie oT →
        (∀ b1, khTrieGet tgtBMap b1 ≠ some k) →
        IsCanonicalTrie (ts.foldl (tripleStep srcBMap tgtBMap c) oT) ∧
          khTrieGet (ts.foldl (tripleStep srcBMap tgtBMap c) oT) k = khTrieGet oT k := by
    intro ts srcBMap tgtBMap c
    induction ts with
    | nil =>
        intro oT hCan _
        exact ⟨hCan, rfl⟩
    | cons tr rest ih =>
        intro oT hCan hNoHit
        rcases tr with ⟨b0, b1, wt⟩
        simp only [List.foldl_cons]
        have hStep :
            IsCanonicalTrie (tripleStep srcBMap tgtBMap c oT (b0, b1, wt)) ∧
              khTrieGet (tripleStep srcBMap tgtBMap c oT (b0, b1, wt)) k = khTrieGet oT k := by
          dsimp only [tripleStep]
          cases hs : khTrieGet srcBMap b0 with
          | none => exact ⟨hCan, rfl⟩
          | some sG =>
              cases ht : khTrieGet tgtBMap b1 with
              | none => exact ⟨hCan, rfl⟩
              | some tG =>
                  have hk_ne : k ≠ tG := fun he => hNoHit b1 (he ▸ ht)
                  exact h_addMat_miss oT sG tG _ hCan hk_ne
        obtain ⟨hC_rest, hG_rest⟩ := ih _ hStep.1 hNoHit
        exact ⟨hC_rest, hG_rest.trans hStep.2⟩
  have h_triples_sync :
      ∀ (ts : List (ℕ × ℕ × ℕ)) (srcBMap tgtBMap : KhNatTrie ℕ) (c : KhFrac)
        (oT' oT : KhNatTrie (KhNatTrie KhFrac)),
        IsCanonicalTrie oT' →
        IsCanonicalTrie oT →
        khTrieGet oT' k = khTrieGet oT k →
        IsCanonicalTrie (ts.foldl (tripleStep srcBMap tgtBMap c) oT') ∧
          IsCanonicalTrie (ts.foldl (tripleStep srcBMap tgtBMap c) oT) ∧
          khTrieGet (ts.foldl (tripleStep srcBMap tgtBMap c) oT') k =
            khTrieGet (ts.foldl (tripleStep srcBMap tgtBMap c) oT) k := by
    intro ts srcBMap tgtBMap c
    induction ts with
    | nil =>
        intro oT' oT hC' hC hEq
        exact ⟨hC', hC, hEq⟩
    | cons tr rest ih =>
        intro oT' oT hC' hC hEq
        rcases tr with ⟨b0, b1, wt⟩
        simp only [List.foldl_cons]
        have hStep :
            IsCanonicalTrie (tripleStep srcBMap tgtBMap c oT' (b0, b1, wt)) ∧
              IsCanonicalTrie (tripleStep srcBMap tgtBMap c oT (b0, b1, wt)) ∧
              khTrieGet (tripleStep srcBMap tgtBMap c oT' (b0, b1, wt)) k =
                khTrieGet (tripleStep srcBMap tgtBMap c oT (b0, b1, wt)) k := by
          dsimp only [tripleStep]
          cases khTrieGet srcBMap b0 with
          | none => exact ⟨hC', hC, hEq⟩
          | some sG =>
              cases khTrieGet tgtBMap b1 with
              | none => exact ⟨hC', hC, hEq⟩
              | some tG => exact h_addMat_sync oT' oT sG tG _ hC' hC hEq
        exact ih _ _ hStep.1 hStep.2.1 hStep.2.2
  let lcStep (degSlot k1 k3 k4 : ℕ) (scaleFn : KhFrac → KhFrac) (srcBMap tgtBMap : KhNatTrie ℕ) :
      (KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) →
      ℕ × KhFrac →
      (KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) :=
    fun (iT2, oT2, bC2) (m, coeff) =>
      let sc := scaleFn coeff
      let (triples, bC3) := match khTrieGet4 bC2 k1 m k3 k4 with
        | some ts => (ts, bC2)
        | none =>
            let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
            (ts, khTrieSet4 bC2 k1 m k3 k4 (some ts))
      let updTrie := triples.foldl (tripleStep srcBMap tgtBMap sc)
        (if Nat.beq degSlot 0 then iT2 else oT2)
      if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3)
  have h_lc_miss :
      ∀ (lc : KhCobLinComb) (degSlot k1 k3 k4 : ℕ) (scaleFn : KhFrac → KhFrac)
        (srcBMap tgtBMap : KhNatTrie ℕ) (st' st : _),
        StateSync st' st →
        (Nat.beq degSlot 0 = false → ∀ b1, khTrieGet tgtBMap b1 ≠ some k) →
        StateSync st' (lc.foldl (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap) st) := by
    intro lc degSlot k1 k3 k4 scaleFn srcBMap tgtBMap st'
    induction lc with
    | nil =>
        intro st hSync _
        exact hSync
    | cons mc rest ih =>
        intro st hSync hMiss
        rcases st with ⟨iT, oT, bC⟩
        rcases mc with ⟨m, coeff⟩
        simp only [List.foldl_cons]
        apply ih _ ?_ hMiss
        obtain ⟨hC', hC, hBC', hBC, hEq⟩ := hSync
        obtain ⟨_, hBC3⟩ := h_bCache_step bC k1 m k3 k4 hBC
        dsimp only [lcStep]
        cases hds0 : Nat.beq degSlot 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hC_upd, hG_upd⟩ := h_triples_miss _ srcBMap tgtBMap (scaleFn coeff) oT hC (hMiss hds0)
          exact ⟨hC', hC_upd, hBC', hBC3, hEq.trans hG_upd.symm⟩
        · simp only [↓reduceIte]
          exact ⟨hC', hC, hBC', hBC3, hEq⟩
  have h_lc_sync :
      ∀ (lc : KhCobLinComb) (degSlot k1 k3 k4 : ℕ) (scaleFn : KhFrac → KhFrac)
        (srcBMap tgtBMap : KhNatTrie ℕ) (st' st : _),
        StateSync st' st →
        StateSync
          (lc.foldl (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap) st')
          (lc.foldl (lcStep degSlot k1 k3 k4 scaleFn srcBMap tgtBMap) st) := by
    intro lc degSlot k1 k3 k4 scaleFn srcBMap tgtBMap
    induction lc with
    | nil =>
        intro st' st hSync
        exact hSync
    | cons mc rest ih =>
        intro st' st hSync
        rcases st' with ⟨iT', oT', bC'⟩
        rcases st with ⟨iT, oT, bC⟩
        rcases mc with ⟨m, coeff⟩
        simp only [List.foldl_cons]
        apply ih
        obtain ⟨hC', hC, hBC', hBC, hEq⟩ := hSync
        obtain ⟨hTs', hBC3'⟩ := h_bCache_step bC' k1 m k3 k4 hBC'
        obtain ⟨hTs, hBC3⟩ := h_bCache_step bC k1 m k3 k4 hBC
        dsimp only [lcStep]
        cases hds0 : Nat.beq degSlot 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hTsEq :
              (match khTrieGet4 bC' k1 m k3 k4 with
               | some ts => (ts, bC')
               | none =>
                   let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
                   (ts, khTrieSet4 bC' k1 m k3 k4 (some ts))).1 =
              (match khTrieGet4 bC k1 m k3 k4 with
               | some ts => (ts, bC)
               | none =>
                   let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
                   (ts, khTrieSet4 bC k1 m k3 k4 (some ts))).1 :=
            hTs'.trans hTs.symm
          have hTriSync := h_triples_sync
            (match khTrieGet4 bC k1 m k3 k4 with
             | some ts => (ts, bC)
             | none =>
                 let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
                 (ts, khTrieSet4 bC k1 m k3 k4 (some ts))).1
            srcBMap tgtBMap (scaleFn coeff) oT' oT hC' hC hEq
          refine ⟨?_, hTriSync.2.1, hBC3', hBC3, ?_⟩
          · change IsCanonicalTrie
              ((match khTrieGet4 bC' k1 m k3 k4 with
                | some ts => (ts, bC')
                | none =>
                    let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
                    (ts, khTrieSet4 bC' k1 m k3 k4 (some ts))).1.foldl
                (tripleStep srcBMap tgtBMap (scaleFn coeff)) oT')
            rw [hTsEq]
            exact hTriSync.1
          · change khTrieGet
              ((match khTrieGet4 bC' k1 m k3 k4 with
                | some ts => (ts, bC')
                | none =>
                    let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
                    (ts, khTrieSet4 bC' k1 m k3 k4 (some ts))).1.foldl
                (tripleStep srcBMap tgtBMap (scaleFn coeff)) oT') k = _
            rw [hTsEq]
            exact hTriSync.2.2
        · simp only [↓reduceIte]
          exact ⟨hC', hC, hBC3', hBC3, hEq⟩
  let edgeLStep (degSlot midL0 midR0 a1Enc bEnc iR : ℕ) (srcBMap : KhNatTrie ℕ) :
      (KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) →
      ℕ × KhCobLinComb →
      (KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) :=
    fun (iT, oT, bC) (jL, lc) =>
      match khTrieGet4 P.pairTrie a1Enc jL bEnc iR with
      | none => (iT, oT, bC)
      | some (_, tgtBMap) =>
          let midL1 := (khTrieGet2 P.midLTrie a1Enc jL).getD 0
          lc.foldl (lcStep degSlot midL0 midL1 midR0 (fun c => c) srcBMap tgtBMap) (iT, oT, bC)
  let edgeRStep (degSlot midR0 midL0 aEnc iL b1Enc : ℕ) (sgn : KhFrac) (srcBMap : KhNatTrie ℕ) :
      (KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) →
      ℕ × KhCobLinComb →
      (KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) :=
    fun (iT, oT, bC) (jR, lc) =>
      match khTrieGet4 P.pairTrie aEnc iL b1Enc jR with
      | none => (iT, oT, bC)
      | some (_, tgtBMap) =>
          let midR1 := (khTrieGet2 P.midRTrie b1Enc jR).getD 0
          lc.foldl (lcStep degSlot midR0 midR1 midL0 (khFracMul sgn) srcBMap tgtBMap) (iT, oT, bC)
  have h_edgesL_miss :
      ∀ (es : List (ℕ × KhCobLinComb)) (degSlot midL0 midR0 a1Enc bEnc iR : ℕ)
        (srcBMap : KhNatTrie ℕ) (st' st : _),
        StateSync st' st →
        (∀ jL ds_tgt tgtBMap,
          Nat.beq degSlot 0 = false →
          khTrieGet4 P.pairTrie a1Enc jL bEnc iR = some (ds_tgt, tgtBMap) →
          ∀ b1, khTrieGet tgtBMap b1 ≠ some k) →
        StateSync st' (es.foldl (edgeLStep degSlot midL0 midR0 a1Enc bEnc iR srcBMap) st) := by
    intro es degSlot midL0 midR0 a1Enc bEnc iR srcBMap st'
    induction es with
    | nil =>
        intro st hSync _
        exact hSync
    | cons e rest ih =>
        intro st hSync hMiss
        rcases st with ⟨iT, oT, bC⟩
        rcases e with ⟨jL, lc⟩
        simp only [List.foldl_cons]
        apply ih _ ?_ hMiss
        dsimp only [edgeLStep]
        cases hTgt : khTrieGet4 P.pairTrie a1Enc jL bEnc iR with
        | none => exact hSync
        | some pTgt =>
            rcases pTgt with ⟨ds_tgt, tgtBMap⟩
            exact h_lc_miss lc degSlot midL0 ((khTrieGet2 P.midLTrie a1Enc jL).getD 0) midR0
              (fun c => c) srcBMap tgtBMap st' (iT, oT, bC) hSync
              (fun hds0 => hMiss jL ds_tgt tgtBMap hds0 hTgt)
  have h_edgesL_filter_sync :
      ∀ (es : List (ℕ × KhCobLinComb)) (degSlot midL0 midR0 a1Enc bEnc iR : ℕ)
        (srcBMap : KhNatTrie ℕ) (st' st : _),
        StateSync st' st →
        (∀ jL ds_tgt tgtBMap,
          keepJ jL = false →
          Nat.beq degSlot 0 = false →
          khTrieGet4 P.pairTrie a1Enc jL bEnc iR = some (ds_tgt, tgtBMap) →
          ∀ b1, khTrieGet tgtBMap b1 ≠ some k) →
        StateSync
          ((es.filter (fun p => keepJ p.1)).foldl
            (edgeLStep degSlot midL0 midR0 a1Enc bEnc iR srcBMap) st')
          (es.foldl (edgeLStep degSlot midL0 midR0 a1Enc bEnc iR srcBMap) st) := by
    intro es degSlot midL0 midR0 a1Enc bEnc iR srcBMap
    induction es with
    | nil =>
        intro st' st hSync _
        exact hSync
    | cons e rest ih =>
        intro st' st hSync hMiss
        rcases st' with ⟨iT', oT', bC'⟩
        rcases st with ⟨iT, oT, bC⟩
        rcases e with ⟨jL, lc⟩
        cases hK : keepJ jL
        · simp only [List.filter_cons, hK, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
          apply ih _ _ ?_ hMiss
          dsimp only [edgeLStep]
          cases hTgt : khTrieGet4 P.pairTrie a1Enc jL bEnc iR with
          | none => exact hSync
          | some pTgt =>
              rcases pTgt with ⟨ds_tgt, tgtBMap⟩
              exact h_lc_miss lc degSlot midL0 ((khTrieGet2 P.midLTrie a1Enc jL).getD 0) midR0
                (fun c => c) srcBMap tgtBMap (iT', oT', bC') (iT, oT, bC) hSync
                (fun hds0 => hMiss jL ds_tgt tgtBMap hK hds0 hTgt)
        · simp only [List.filter_cons, hK, ↓reduceIte, List.foldl_cons]
          apply ih _ _ ?_ hMiss
          dsimp only [edgeLStep]
          cases hTgt : khTrieGet4 P.pairTrie a1Enc jL bEnc iR with
          | none => exact hSync
          | some pTgt =>
              rcases pTgt with ⟨ds_tgt, tgtBMap⟩
              exact h_lc_sync lc degSlot midL0 ((khTrieGet2 P.midLTrie a1Enc jL).getD 0) midR0
                (fun c => c) srcBMap tgtBMap (iT', oT', bC') (iT, oT, bC) hSync
  have h_edgesR_sync :
      ∀ (es : List (ℕ × KhCobLinComb)) (degSlot midR0 midL0 aEnc iL b1Enc : ℕ)
        (sgn : KhFrac) (srcBMap : KhNatTrie ℕ) (st' st : _),
        StateSync st' st →
        StateSync
          (es.foldl (edgeRStep degSlot midR0 midL0 aEnc iL b1Enc sgn srcBMap) st')
          (es.foldl (edgeRStep degSlot midR0 midL0 aEnc iL b1Enc sgn srcBMap) st) := by
    intro es degSlot midR0 midL0 aEnc iL b1Enc sgn srcBMap
    induction es with
    | nil =>
        intro st' st hSync
        exact hSync
    | cons e rest ih =>
        intro st' st hSync
        rcases st' with ⟨iT', oT', bC'⟩
        rcases st with ⟨iT, oT, bC⟩
        rcases e with ⟨jR, lc⟩
        simp only [List.foldl_cons]
        apply ih
        dsimp only [edgeRStep]
        cases hTgt : khTrieGet4 P.pairTrie aEnc iL b1Enc jR with
        | none => exact hSync
        | some pTgt =>
            rcases pTgt with ⟨_, tgtBMap⟩
            exact h_lc_sync lc degSlot midR0 ((khTrieGet2 P.midRTrie b1Enc jR).getD 0) midL0
              (khFracMul sgn) srcBMap tgtBMap (iT', oT', bC') (iT, oT, bC) hSync
  
  have h_active_fold :
      ∀ (qs : List (ℤ × ℕ × ℤ × ℕ)) (st' st : _),
        (∀ q ∈ qs, q ∈ P.activePairs) →
        StateSync st' st →
        StateSync
          (qs.foldl (khPairStepActive P') st')
          (qs.foldl (khPairStepActive P) st) := by
    intro qs
    induction qs with
    | nil =>
        intro st' st _ hSync
        exact hSync
    | cons quad rest ih =>
        intro st' st hSub hSync
        have hq_mem : quad ∈ P.activePairs := hSub quad List.mem_cons_self
        have hSub_rest : ∀ q ∈ rest, q ∈ P.activePairs :=
          fun q hq => hSub q (List.mem_cons_of_mem quad hq)
        simp only [List.foldl_cons]
        apply ih _ _ hSub_rest
        rcases st' with ⟨inTr', outTr', bCache'⟩
        rcases st with ⟨inTr, outTr, bCache⟩
        rcases quad with ⟨a, iL, b, iR⟩
        rw [hP'_struct]
        unfold khPairStepActive
        dsimp only
        cases hSrc : khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt b) iR with
        | none => exact hSync
        | some pSrc =>
            rcases pSrc with ⟨degSlot, srcBMap⟩
            dsimp only
            let midL0 := (khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0
            let midR0 := (khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0
            let a1Enc := khEncodeInt (a + 1)
            let bEnc := khEncodeInt b
            have hL_sync :
                StateSync
                  (((khTrieGet2 P'.outLTrie (khEncodeInt a) iL).getD []).foldl
                    (edgeLStep degSlot midL0 midR0 a1Enc bEnc iR srcBMap)
                    (inTr', outTr', bCache'))
                  (((khTrieGet2 P.outLTrie (khEncodeInt a) iL).getD []).foldl
                    (edgeLStep degSlot midL0 midR0 a1Enc bEnc iR srcBMap)
                    (inTr, outTr, bCache)) := by
              by_cases ha : a = a0_sel
              · subst ha
                rw [h_outL_rel.2 iL]
                apply h_edgesL_filter_sync _ _ _ _ _ _ _ _ _ _ hSync
                intro jL ds_tgt tgtBMap hKf hds0 hTgt b1 hHit
                have hBand := h_hit_imp_band a iL b iR degSlot jL ds_tgt srcBMap tgtBMap b1
                  hq_mem hSrc hds0 hTgt hHit
                rw [hBand.2] at hKf
                cases hKf
              · rw [h_outL_rel.1 a iL ha, List.foldl_nil]
                apply h_edgesL_miss _ _ _ _ _ _ _ _ _ _ hSync
                intro jL ds_tgt tgtBMap hds0 hTgt b1 hHit
                have hBand := h_hit_imp_band a iL b iR degSlot jL ds_tgt srcBMap tgtBMap b1
                  hq_mem hSrc hds0 hTgt hHit
                exact ha hBand.1
            obtain ⟨⟨iT1', oT1', bC1'⟩, hEq1'⟩ :
                ∃ u, ((khTrieGet2 P'.outLTrie (khEncodeInt a) iL).getD []).foldl
                  (edgeLStep degSlot midL0 midR0 a1Enc bEnc iR srcBMap)
                  (inTr', outTr', bCache') = u := ⟨_, rfl⟩
            obtain ⟨⟨iT1, oT1, bC1⟩, hEq1⟩ :
                ∃ u, ((khTrieGet2 P.outLTrie (khEncodeInt a) iL).getD []).foldl
                  (edgeLStep degSlot midL0 midR0 a1Enc bEnc iR srcBMap)
                  (inTr, outTr, bCache) = u := ⟨_, rfl⟩
            rw [hEq1', hEq1] at hL_sync
            change StateSync
              (((khTrieGet2 P.outRTrie (khEncodeInt b) iR).getD []).foldl
                (edgeRStep degSlot midR0 midL0 (khEncodeInt a) iL (khEncodeInt (b + 1))
                  (if khIntEven a then khFracOne else khFracNegOne) srcBMap)
                (let (inTr1, outTr1, bCache1) :=
                  ((khTrieGet2 P'.outLTrie (khEncodeInt a) iL).getD []).foldl
                    (edgeLStep degSlot midL0 midR0 a1Enc bEnc iR srcBMap)
                    (inTr', outTr', bCache')
                 (inTr1, outTr1, bCache1)))
              (((khTrieGet2 P.outRTrie (khEncodeInt b) iR).getD []).foldl
                (edgeRStep degSlot midR0 midL0 (khEncodeInt a) iL (khEncodeInt (b + 1))
                  (if khIntEven a then khFracOne else khFracNegOne) srcBMap)
                (let (inTr1, outTr1, bCache1) :=
                  ((khTrieGet2 P.outLTrie (khEncodeInt a) iL).getD []).foldl
                    (edgeLStep degSlot midL0 midR0 a1Enc bEnc iR srcBMap)
                    (inTr, outTr, bCache)
                 (inTr1, outTr1, bCache1)))
            rw [hEq1', hEq1]
            exact h_edgesR_sync _ _ _ _ _ _ _ _ _ (iT1', oT1', bC1') (iT1, oT1, bC1) hL_sync
  have h_init_sync :
      StateSync
        ((.empty : KhNatTrie (KhNatTrie KhFrac)),
         (.empty : KhNatTrie (KhNatTrie KhFrac)),
         (.empty : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))))
        (.empty, .empty, .empty) := by
    refine ⟨tf_can_emp, tf_can_emp, ?_, ?_, rfl⟩
    · intro _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h
  have h_final_sync :
      StateSync
        (P'.activePairs.foldl (khPairStepActive P') (.empty, .empty, .empty))
        (P.activePairs.foldl (khPairStepActive P) (.empty, .empty, .empty)) := by
    have hActEq : P'.activePairs = P.activePairs := by rw [hP'_struct]
    rw [hActEq]
    exact h_active_fold P.activePairs _ _ (fun _ hq => hq) h_init_sync
  let stepFlat (acc : KhNatTrie (List (ℕ × KhFrac))) :
      ℕ × KhNatTrie KhFrac → KhNatTrie (List (ℕ × KhFrac)) :=
    fun (t, sTr) => khTrieSet acc t (some (khTrieToList sTr))
  have h_flat_not_mem :
      ∀ (xs : List (ℕ × KhNatTrie KhFrac)) (acc : KhNatTrie (List (ℕ × KhFrac))),
        k ∉ xs.map Prod.fst →
        khTrieGet (xs.foldl stepFlat acc) k = khTrieGet acc k := by
    intro xs
    induction xs with
    | nil =>
        intro acc _
        rfl
    | cons x rest ih =>
        intro acc hNotMem
        rcases x with ⟨t, sTr⟩
        simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
        simp only [List.foldl_cons]
        rw [ih _ hNotMem.2]
        dsimp only [stepFlat]
        rw [tf_get_set, if_neg hNotMem.1]
  have h_flat_mem :
      ∀ (xs : List (ℕ × KhNatTrie KhFrac)) (acc : KhNatTrie (List (ℕ × KhFrac)))
        (sTr : KhNatTrie KhFrac),
        (xs.map Prod.fst).Nodup →
        (k, sTr) ∈ xs →
        khTrieGet (xs.foldl stepFlat acc) k = some (khTrieToList sTr) := by
    intro xs
    induction xs with
    | nil =>
        intro _ _ _ hMem
        cases hMem
    | cons x rest ih =>
        intro acc sTr hNodup hMem
        rcases x with ⟨t, sTr0⟩
        rw [List.map_cons, List.nodup_cons] at hNodup
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hMem with hEqPair | hInRest
        · rcases Prod.mk.inj hEqPair with ⟨rfl, rfl⟩
          rw [h_flat_not_mem rest _ hNodup.1]
          dsimp only [stepFlat]
          rw [tf_get_set, if_pos rfl]
        · exact ih _ sTr hNodup.2 hInRest
  have h_flatten_get :
      ∀ (matTrie : KhNatTrie (KhNatTrie KhFrac)),
        IsCanonicalTrie matTrie →
        khTrieGet ((khTrieToList matTrie).foldl stepFlat .empty) k =
          (khTrieGet matTrie k).map khTrieToList := by
    intro matTrie hCan
    obtain ⟨hNodup, hMemIff⟩ := tf_toList matTrie hCan
    cases hg : khTrieGet matTrie k with
    | none =>
        have hNotMem : k ∉ (khTrieToList matTrie).map Prod.fst := by
          intro hInMap
          obtain ⟨⟨t, sTr⟩, hIn, hFst⟩ := List.mem_map.mp hInMap
          dsimp only at hFst
          have hInK : (k, sTr) ∈ khTrieToList matTrie := hFst ▸ hIn
          have hSome : khTrieGet matTrie k = some sTr := (hMemIff k sTr).mp hInK
          rw [hg] at hSome
          cases hSome
        rw [h_flat_not_mem _ .empty hNotMem]
        rfl
    | some sTr =>
        exact h_flat_mem _ .empty sTr hNodup ((hMemIff k sTr).mpr hg)
  unfold khClosedPairThreeTerm
  change
    (khTrieGet
      (let P_1 := khBuildPairPrecomp TL' hL_lo hL_hi TR qTarget hMid
       let (dInTrie, dOutTrie, _) := P_1.activePairs.foldl (khPairStepActive P_1) (.empty, .empty, .empty)
       (khTrieToList dOutTrie).foldl stepFlat .empty) k).getD [] =
    (khTrieGet
      (let P_1 := khBuildPairPrecomp TL hL_lo hL_hi TR qTarget hMid
       let (dInTrie, dOutTrie, _) := P_1.activePairs.foldl (khPairStepActive P_1) (.empty, .empty, .empty)
       (khTrieToList dOutTrie).foldl stepFlat .empty) k).getD []
  rw [hP'_def, hP_def]
  dsimp only
  obtain ⟨⟨_, dOutTrie', _⟩, hSt'⟩ :
      ∃ u, P'.activePairs.foldl (khPairStepActive P') (.empty, .empty, .empty) = u := ⟨_, rfl⟩
  obtain ⟨⟨_, dOutTrie, _⟩, hSt⟩ :
      ∃ u, P.activePairs.foldl (khPairStepActive P) (.empty, .empty, .empty) = u := ⟨_, rfl⟩
  rw [hSt', hSt] at h_final_sync ⊢
  dsimp only
  rw [h_flatten_get dOutTrie' h_final_sync.1,
      h_flatten_get dOutTrie h_final_sync.2.1,
      h_final_sync.2.2.2.2]

