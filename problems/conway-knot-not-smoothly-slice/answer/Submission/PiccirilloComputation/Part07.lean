import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem kh_attach_unreduced_model_spec : TrieAndFracSpec → BipartiteCobordismSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool)
      (T : KhTangleComplex),
      IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
      ValidTangleComplex (subFrontier crs) (subFrontierCol crs cs) T →
      KhauUnreducedModel (subFrontier crs) (subFrontier (crs ++ [c])) c T
        (khAttachUnreducedStep T c none) :=
by
  intro hTF hCob crs cs c s T hSub hValid
  rcases hTF with ⟨hTF_can_emp, hTF_can_set, _, _, hTF_get_set, hTF_get2_set2, hTF_get4_set4,
    _, _, hTF_isEmp_iff, hTF_toList, hTF_enc_inj, hTF_intLe, hTF_intEq, _, _, _, _,
    hTF_wf0, hTF_wf1, hTF_wfNeg1, hTF_wfNat, _, hTF_isZero, hTF_rat0, hTF_rat1, hTF_ratNeg1,
    hTF_ratNat, hTF_add, hTF_mul, _, _, hTF_evalToList, _, _⟩
  rcases hCob with ⟨hCob_mEq, _, _, hCob_attach⟩
  have hCob4 := hCob_attach crs cs c s hSub
  dsimp only at hCob4
  rcases hCob4 with ⟨_, hCob_bNew, _, hCob_deloopH, hCob_deloopS, _⟩
  rcases hValid with ⟨hFrT, _, hPwT, _, hObjsT, hDiffT⟩

  let B := subFrontier crs
  let col := subFrontierCol crs cs
  let B' := subFrontier (crs ++ [c])
  let h0 : ℤ := if c.2.2.2.2 then 0 else -1
  let q0 : ℤ := if c.2.2.2.2 then 1 else -2
  let h1 : ℤ := if c.2.2.2.2 then 1 else 0
  let q1 : ℤ := if c.2.2.2.2 then 2 else -1

  have h_hq_tuple :
      (if c.2.2.2.2 then ((0 : ℤ), (1 : ℤ), (1 : ℤ), (2 : ℤ)) else (-1, -2, 0, -1)) =
        (h0, q0, h1, q1) := by
    by_cases hp : c.2.2.2.2 = true
    · simp [h0, q0, h1, q1, hp]
    · rw [Bool.not_eq_true] at hp
      simp [h0, q0, h1, q1, hp]

  have hh1 : h1 = h0 + 1 := by
    by_cases hp : c.2.2.2.2 = true
    · simp [h0, h1, hp]
    · rw [Bool.not_eq_true] at hp
      simp [h0, h1, hp]

  let bPrev := T.frontier
  let allArcs := sortNatList (bPrev ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
  let bNew := (khDedupSortedNat allArcs).filter (fun a =>
    Nat.beq ((allArcs.filter (Nat.beq a)).length) 1)
  let allMatchings := khmsAllMatchings T
  let mIdxOf := khmsMIdxOf allMatchings
  let smTable := khmsSmTable T c
  let getSm := khmsGetSm T c
  let initObjBuild :
      List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
      KhNatTrie (KhNatTrie ℕ) := ([], .empty, .empty)
  let stepObjDeg := khmsStepObjDeg T c h0 q0 h1 q1
  let objBuildRes := T.degs.foldl stepObjDeg initObjBuild
  let newObjsRevMap := objBuildRes.1
  let idxTrie := objBuildRes.2.1
  let objMidTrie := objBuildRes.2.2
  let getObjMid (h : ℤ) (idx : ℕ) : ℕ :=
    (khTrieGet2 objMidTrie (khEncodeInt h) idx).getD 0
  let findNewIdx (h : ℤ) (idx : ℕ) (res : Bool) (bits : ℕ) : Option ℕ :=
    khTrieGet4 idxTrie (khEncodeInt h) idx (if res then 1 else 0) bits
  let addSingleEdge := khmsAddSingleEdge
  let initDiff1 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))))) := ([], .empty)
  let stepDiff1Deg := khmsStepDiff1Deg T c h0 h1 getObjMid findNewIdx
  let diff1Res := T.degs.foldl stepDiff1Deg initDiff1
  let diffAcc1 := diff1Res.1
  let initDiff2 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)) := (diffAcc1, .empty)
  let stepDiff2Deg := khmsStepDiff2Deg T c h0 getObjMid findNewIdx
  let diff2Res := T.degs.foldl stepDiff2Deg initDiff2
  let diffAcc2 := diff2Res.1
  let collectHs := khmsCollectHs newObjsRevMap diffAcc2
  let oListOf := khmsOListOf newObjsRevMap
  let getDTrie := khmsGetDTrie
  let dListOf := khmsDListOf diffAcc2
  let sortedDegs := collectHs.foldl (fun degs nh =>
    khSetDeg degs nh (oListOf nh) (dListOf nh)) []
  let T' : KhTangleComplex := { frontier := bNew, degs := sortedDegs }

  have h_T'_eq : khAttachUnreducedStep T c none = T' := by
    unfold khAttachUnreducedStep
    dsimp only [T', sortedDegs, oListOf, khmsOListOf, dListOf, khmsDListOf, getDTrie, khmsGetDTrie,
      collectHs, khmsCollectHs, diffAcc2, diff2Res, initDiff2, stepDiff2Deg, khmsStepDiff2Deg,
      diffAcc1, diff1Res, initDiff1, stepDiff1Deg, khmsStepDiff1Deg,
      addSingleEdge, khmsAddSingleEdge, findNewIdx, getObjMid,
      objMidTrie, idxTrie, newObjsRevMap, objBuildRes, initObjBuild, stepObjDeg, khmsStepObjDeg,
      getSm, khmsGetSm, smTable, khmsSmTable, mIdxOf, khmsMIdxOf, allMatchings, khmsAllMatchings,
      bNew, allArcs, bPrev]
    rw [show (if c.2.2.2.2 then ((0 : ℤ), (1 : ℤ), (1 : ℤ), (2 : ℤ)) else (-1, -2, 0, -1)) =
      (h0, q0, h1, q1) from h_hq_tuple]
    rfl

  rw [h_T'_eq]

  
  
  
  have h_bNew_eq : bNew = B' := by
    dsimp only [bNew, allArcs, bPrev]
    rw [hFrT]
    exact hCob_bNew

  have h_nbeq_t : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := by
    intro a b
    exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

  have h_nbeq_f : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b
    rw [Bool.eq_false_iff, Ne, h_nbeq_t]

  have h_intEq_f : ∀ a b : ℤ, khIntEq a b = false ↔ a ≠ b := by
    intro a b
    rw [Bool.eq_false_iff, Ne, hTF_intEq]

  have h_intLe_f : ∀ a b : ℤ, khIntLe a b = false ↔ b < a := by
    intro a b
    rw [Bool.eq_false_iff, Ne, hTF_intLe]
    omega

  have h_getD : ∀ {α : Type} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length),
      xs.getD i d = xs[i]'hi := by
    intro α xs i d hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl

  have h_getD_mem : ∀ {α : Type} (xs : List α) (i : ℕ) (d : α),
      i < xs.length → xs.getD i d ∈ xs := by
    intro α xs i d hi
    rw [h_getD xs i d hi]
    exact List.getElem_mem hi

  have h_getD_append_left : ∀ {α : Type} (xs ys : List α) (i : ℕ) (d : α),
      i < xs.length → (xs ++ ys).getD i d = xs.getD i d := by
    intro α xs ys i d hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

  have h_getD_append_right : ∀ {α : Type} (xs ys : List α) (i : ℕ) (d : α),
      xs.length ≤ i → (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
    intro α xs ys i d hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

  have h_nodup_getD_inj : ∀ {α : Type} (xs : List α) (d : α),
      xs.Nodup → ∀ i < xs.length, ∀ j < xs.length, xs.getD i d = xs.getD j d → i = j := by
    intro α xs d hnd
    induction xs with
    | nil =>
        intro i hi
        simp at hi
    | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        intro i hi j hj heq
        cases i with
        | zero =>
            cases j with
            | zero => rfl
            | succ j' =>
                simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
                change x = rest.getD j' d at heq
                exact absurd (heq ▸ h_getD_mem rest j' d hj) hnd.1
        | succ i' =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
            cases j with
            | zero =>
                change rest.getD i' d = x at heq
                exact absurd (heq.symm ▸ h_getD_mem rest i' d hi) hnd.1
            | succ j' =>
                simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
                exact congrArg Nat.succ (ih hnd.2 i' hi j' hj heq)

  have h_nodup_flatMap_local : ∀ {α β : Type} (xs : List α) (f : α → List β),
      xs.Nodup →
      (∀ x ∈ xs, (f x).Nodup) →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z, z ∈ f x → z ∈ f y → False) →
      (xs.flatMap f).Nodup := by
    intro α β xs f hnd hf hdisj
    induction xs with
    | nil => simp
    | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hf x List.mem_cons_self,
          ih hnd.2 (fun y hy => hf y (List.mem_cons_of_mem x hy))
            (fun y1 hy1 y2 hy2 hne => hdisj y1 (List.mem_cons_of_mem x hy1)
              y2 (List.mem_cons_of_mem x hy2) hne), ?_⟩
        intro a ha b hb hab
        subst hab
        rw [List.mem_flatMap] at hb
        rcases hb with ⟨y, hy, hay⟩
        have hxy : x ≠ y := fun h => hnd.1 (h ▸ hy)
        exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hxy a ha hay

  have h_find_filter : ∀ {α : Type} (xs : List α) (p q : α → Bool),
      (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter q).find? p = xs.find? p := by
    intro α xs p q h
    induction xs with
    | nil => rfl
    | cons x rest ih =>
        have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
        cases hp : p x
        · cases hq : q x <;> simp [List.filter, hp, hq, ih']
        · have hq : q x = true := h x List.mem_cons_self hp
          simp [List.filter, hp, hq]

  have h_pw_find_mem : ∀ (ds : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      ∀ d ∈ ds, ds.find? (fun x => khIntEq x.h d.h) = some d := by
    intro ds hpw
    induction ds with
    | nil => intro d hd; cases hd
    | cons x rest ih =>
        rw [List.pairwise_cons] at hpw
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd_rest
        · have heq : khIntEq d.h d.h = true := (hTF_intEq d.h d.h).mpr rfl
          simp [heq]
        · have hlt : x.h < d.h := hpw.1 d hd_rest
          have hne : khIntEq x.h d.h = false := (h_intEq_f x.h d.h).mpr (by omega)
          simp [hne, ih hpw.2 d hd_rest]

  have h_pw_find_none : ∀ (ds : List KhTangleDeg) (h : ℤ),
      (∀ d ∈ ds, d.h ≠ h) → ds.find? (fun x => khIntEq x.h h) = none := by
    intro ds h hall
    rw [List.find?_eq_none]
    intro x hx
    rw [hTF_intEq]
    exact hall x hx

  have h_T_objs_mem : ∀ d ∈ T.degs, khGetObjs T d.h = d.objs := by
    intro d hd
    unfold khGetObjs
    rw [h_pw_find_mem T.degs hPwT d hd]

  have h_T_diff_mem : ∀ d ∈ T.degs, khGetDiff T d.h = d.diff := by
    intro d hd
    unfold khGetDiff
    rw [h_pw_find_mem T.degs hPwT d hd]

  have h_T_objs_none : ∀ h : ℤ, (∀ d ∈ T.degs, d.h ≠ h) → khGetObjs T h = [] := by
    intro h hall
    unfold khGetObjs
    rw [h_pw_find_none T.degs h hall]

  have h_T_objs_nonempty_mem : ∀ (h : ℤ), (khGetObjs T h).length ≠ 0 →
      ∃ d ∈ T.degs, d.h = h ∧ khGetObjs T h = d.objs := by
    intro h hne
    unfold khGetObjs at hne
    cases hfind : T.degs.find? (fun d => khIntEq d.h h) with
    | none => simp [hfind] at hne
    | some d =>
        have hd_mem : d ∈ T.degs := List.mem_of_find?_eq_some hfind
        have hfs := List.find?_some hfind
        have hd_eq : d.h = h := (hTF_intEq d.h h).mp hfs
        exact ⟨d, hd_mem, hd_eq, by subst hd_eq; exact h_T_objs_mem d hd_mem⟩

  
  
  
  have h_blockDescs_mem : ∀ (objs : List (KhMatching × ℤ)) (res : Bool) (x : Bool × ℕ × ℕ),
      x ∈ khauBlockDescs B c objs res ↔
        x.1 = res ∧ x.2.1 < objs.length ∧
        x.2.2 < (1 <<< (khSmoothCrossing B (objs.getD x.2.1 ([], 0)).1 c res).loops.length) := by
    intro objs res ⟨r, i, b⟩
    unfold khauBlockDescs
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨idx, hidx, bits, hbits, hr, hi, hb⟩
      subst hr; subst hi; subst hb
      exact ⟨rfl, hidx, hbits⟩
    · rintro ⟨rfl, hi, hb⟩
      exact ⟨i, hi, b, hb, rfl, rfl, rfl⟩

  have h_blockDescs_nodup : ∀ (objs : List (KhMatching × ℤ)) (res : Bool),
      (khauBlockDescs B c objs res).Nodup := by
    intro objs res
    unfold khauBlockDescs
    apply h_nodup_flatMap_local _ _ List.nodup_range
    · intro idx _
      refine List.Nodup.map ?_ List.nodup_range
      intro b1 b2 h
      exact (Prod.mk.inj (Prod.mk.inj h).2).2
    · intro idx1 _ idx2 _ hne z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨b1, _, rfl⟩
      rcases hz2 with ⟨b2, _, heq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm

  have h_degDescs_nodup : ∀ nh : ℤ, (khauDegDescs B c T nh).Nodup := by
    intro nh
    unfold khauDegDescs
    rw [List.nodup_append]
    refine ⟨h_blockDescs_nodup _ true, h_blockDescs_nodup _ false, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hxt := (h_blockDescs_mem _ true x).mp hx
    have hxf := (h_blockDescs_mem _ false x).mp hy
    rw [hxt.1] at hxf
    cases hxf.1

  have h_degDescs_idx_bound : ∀ (nh : ℤ) (u : ℕ),
      u < (khauDegDescs B c T nh).length →
      let du := (khauDegDescs B c T nh).getD u (false, 0, 0)
      let hSrc : ℤ := if du.1 then (nh - h0) - 1 else nh - h0
      du.2.1 < (khGetObjs T hSrc).length ∧
      du.2.2 < (1 <<< (khSmoothCrossing B ((khGetObjs T hSrc).getD du.2.1 ([], 0)).1 c du.1).loops.length) := by
    intro nh u hu
    dsimp only
    have hmem : (khauDegDescs B c T nh).getD u (false, 0, 0) ∈ khauDegDescs B c T nh :=
      h_getD_mem _ u _ hu
    rcases hx : (khauDegDescs B c T nh).getD u (false, 0, 0) with ⟨res_u, idx_u, b_u⟩
    rw [hx] at hmem
    dsimp only
    unfold khauDegDescs at hmem
    change (res_u, idx_u, b_u) ∈
      khauBlockDescs B c (khGetObjs T (nh - h0 - 1)) true ++
        khauBlockDescs B c (khGetObjs T (nh - h0)) false at hmem
    rcases List.mem_append.mp hmem with h_in_t | h_in_f
    · have ht := (h_blockDescs_mem _ true (res_u, idx_u, b_u)).mp h_in_t
      rcases ht with ⟨rfl, h1_lt, h2_lt⟩
      exact ⟨h1_lt, h2_lt⟩
    · have hf := (h_blockDescs_mem _ false (res_u, idx_u, b_u)).mp h_in_f
      rcases hf with ⟨rfl, h1_lt, h2_lt⟩
      exact ⟨h1_lt, h2_lt⟩

  
  
  
  let stepM (ms' : List KhMatching) (p : KhMatching × ℤ) : List KhMatching :=
    if ms'.any (khMatchingEq p.1) then ms' else ms' ++ [p.1]

  have h_stepM : ∀ (ms : List KhMatching) (p : KhMatching × ℤ),
      (∀ x ∈ ms, x ∈ stepM ms p) ∧ p.1 ∈ stepM ms p := by
    intro ms p
    dsimp only [stepM]
    cases hany : ms.any (khMatchingEq p.1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun x hx => List.mem_append_left _ hx,
        List.mem_append_right _ (List.mem_singleton_self _)⟩
    · simp only [↓reduceIte]
      rw [List.any_eq_true] at hany
      rcases hany with ⟨y, hy, hmeq⟩
      have hp_eq : p.1 = y := (hCob_mEq p.1 y).mp hmeq
      exact ⟨fun x hx => hx, hp_eq ▸ hy⟩

  have h_fold_objs_M : ∀ (objs : List (KhMatching × ℤ)) (ms : List KhMatching),
      (∀ x ∈ ms, x ∈ objs.foldl stepM ms) ∧
      (∀ p ∈ objs, p.1 ∈ objs.foldl stepM ms) := by
    intro objs
    induction objs with
    | nil =>
        intro ms
        exact ⟨fun x hx => hx, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons p rest ih =>
        intro ms
        simp only [List.foldl_cons]
        have hs := h_stepM ms p
        have ih' := ih (stepM ms p)
        refine ⟨fun x hx => ih'.1 x (hs.1 x hx), ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · exact ih'.1 q.1 hs.2
        · exact ih'.2 q hq_rest

  have h_fold_degs_M : ∀ (ds : List KhTangleDeg) (ms : List KhMatching),
      (∀ x ∈ ms, x ∈ ds.foldl (fun acc d => d.objs.foldl stepM acc) ms) ∧
      (∀ d ∈ ds, ∀ p ∈ d.objs, p.1 ∈ ds.foldl (fun acc d => d.objs.foldl stepM acc) ms) := by
    intro ds
    induction ds with
    | nil =>
        intro ms
        exact ⟨fun x hx => hx, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons d rest ih =>
        intro ms
        simp only [List.foldl_cons]
        have ho := h_fold_objs_M d.objs ms
        have ih' := ih (d.objs.foldl stepM ms)
        refine ⟨fun x hx => ih'.1 x (ho.1 x hx), ?_⟩
        intro d' hd' p hp
        rcases List.mem_cons.mp hd' with rfl | hd'_rest
        · exact ih'.1 p.1 (ho.2 p hp)
        · exact ih'.2 d' hd'_rest p hp

  have h_allM_mem : ∀ d ∈ T.degs, ∀ p ∈ d.objs, p.1 ∈ allMatchings := by
    dsimp only [allMatchings, khmsAllMatchings]
    exact (h_fold_degs_M T.degs []).2

  have h_mIdxOf_spec : ∀ M ∈ allMatchings,
      mIdxOf M < allMatchings.length ∧ allMatchings.getD (mIdxOf M) [] = M := by
    intro M hM
    rcases List.mem_iff_getElem.mp hM with ⟨j, hj, hj_eq⟩
    have hj_getD : allMatchings.getD j [] = M := by
      rw [h_getD allMatchings j [] hj]
      exact hj_eq
    have hj_pred : khMatchingEq (allMatchings.getD j []) M = true := by
      rw [hj_getD, hCob_mEq]
    dsimp only [mIdxOf, khmsMIdxOf]
    cases hfind : (List.range allMatchings.length).find?
        (fun i => khMatchingEq (allMatchings.getD i []) M) with
    | none =>
        have hnone := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
        exact absurd hj_pred hnone
    | some i =>
        have hi_lt : i < allMatchings.length :=
          List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hfs := List.find?_some hfind
        have hi_eq : allMatchings.getD i [] = M :=
          (hCob_mEq _ M).mp hfs
        exact ⟨hi_lt, hi_eq⟩

  have h_smTable_go : ∀ r : ℕ,
      let tr := (List.range r).foldl (fun tr i =>
        let M := allMatchings.getD i []
        let tr0 := khTrieSet tr (i <<< 1) (some (khSmoothCrossing bPrev M c false))
        khTrieSet tr0 ((i <<< 1) + 1) (some (khSmoothCrossing bPrev M c true))) .empty
      ∀ mid < r, ∀ res : Bool,
        khTrieGet tr ((mid <<< 1) + (if res then 1 else 0)) =
          some (khSmoothCrossing bPrev (allMatchings.getD mid []) c res) := by
    intro r
    induction r with
    | zero =>
        intro mid hlt
        omega
    | succ r ih =>
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        intro mid hmid res
        have h_sh_mid : mid <<< 1 = 2 * mid := by rw [Nat.shiftLeft_eq]; ring
        have h_sh_r : r <<< 1 = 2 * r := by rw [Nat.shiftLeft_eq]; ring
        rw [hTF_get_set, hTF_get_set]
        by_cases hmr : mid = r
        · subst hmr
          cases res
          · have hne1 : (mid <<< 1) + 0 ≠ (mid <<< 1) + 1 := by rw [h_sh_mid]; omega
            simp [hne1]
          · simp
        · have hlt_r : mid < r := by omega
          have h1 : (mid <<< 1) + (if res then 1 else 0) ≠ (r <<< 1) + 1 := by
            rw [h_sh_mid, h_sh_r]
            cases res <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          have h2 : (mid <<< 1) + (if res then 1 else 0) ≠ r <<< 1 := by
            rw [h_sh_mid, h_sh_r]
            cases res <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          simp only [h1, h2, ↓reduceIte]
          exact ih mid hlt_r res

  have h_getSm_spec : ∀ mid < allMatchings.length, ∀ res : Bool,
      getSm mid res = khSmoothCrossing B (allMatchings.getD mid []) c res := by
    intro mid hmid res
    dsimp only [getSm, khmsGetSm, khmsSmTable]
    change (khTrieGet ((List.range allMatchings.length).foldl _ .empty) _).getD _ = _
    rw [h_smTable_go allMatchings.length mid hmid res]
    dsimp only [Option.getD, bPrev]
    rw [hFrT]

  
  
  
  let assocObj (nM : List (ℤ × (ℕ × List (KhMatching × ℤ)))) (z : ℤ) :
      ℕ × List (KhMatching × ℤ) :=
    (nM.find? (fun p => khIntEq p.1 z)).map Prod.snd |>.getD (0, [])

  have h_assocObj_upd : ∀ (nM : List (ℤ × (ℕ × List (KhMatching × ℤ)))) (nh : ℤ)
      (val : ℕ × List (KhMatching × ℤ)) (z : ℤ),
      assocObj ((nh, val) :: nM.filter (fun p => !khIntEq p.1 nh)) z =
        if z = nh then val else assocObj nM z := by
    intro nM nh val z
    dsimp only [assocObj]
    by_cases hzn : z = nh
    · subst hzn
      have heq : khIntEq z z = true := (hTF_intEq z z).mpr rfl
      simp [heq]
    · have hne : khIntEq nh z = false := (h_intEq_f nh z).mpr (Ne.symm hzn)
      simp only [List.find?_cons, hne, hzn, ↓reduceIte]
      rw [h_find_filter nM (fun p => khIntEq p.1 z) (fun p => !khIntEq p.1 nh)]
      intro p _ hpz
      have hp_eq : p.1 = z := (hTF_intEq p.1 z).mp hpz
      have hp_ne : khIntEq p.1 nh = false := (h_intEq_f p.1 nh).mpr (hp_eq ▸ hzn)
      simp [hp_ne]

  
  have h_bits_fold : ∀ (hEnc idx resKey : ℕ) (nh q dq : ℤ) (sm : KhSmoothData) (R : ℕ)
      (nM0 : List (ℤ × (ℕ × List (KhMatching × ℤ))))
      (iT0 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))))
      (mT0 : KhNatTrie (KhNatTrie ℕ)),
      let lCnt := sm.loops.length
      let base := assocObj nM0 nh
      let res := (List.range R).foldl (fun (nM3, iT3, mT3) bits =>
        let pop := khPopcount bits
        let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
        let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
        let nidx := curLen
        let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
          nM3.filter (fun p => !khIntEq p.1 nh)
        let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
        (nM4, iT4, mT3)) (nM0, iT0, mT0)
      res.2.2 = mT0 ∧
      (∀ z : ℤ, assocObj res.1 z =
        if z = nh then
          (base.1 + R,
            (((List.range R).map (fun bits =>
              (sm.mNew, q + dq + 2 * (khPopcount bits : ℤ) - (lCnt : ℤ)))).reverse) ++ base.2)
        else assocObj nM0 z) ∧
      (∀ k1 k2 k3 k4 : ℕ, khTrieGet4 res.2.1 k1 k2 k3 k4 =
        if k1 = hEnc ∧ k2 = idx ∧ k3 = resKey ∧ k4 < R then some (base.1 + k4)
        else khTrieGet4 iT0 k1 k2 k3 k4) := by
    intro hEnc idx resKey nh q dq sm R nM0 iT0 mT0
    dsimp only
    induction R with
    | zero =>
        simp
    | succ R ih =>
        rcases ih with ⟨ih_mT, ih_nM, ih_iT⟩
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        let prev := (List.range R).foldl (fun (nM3, iT3, mT3) bits =>
          let pop := khPopcount bits
          let nq := q + dq + 2 * (pop : ℤ) - (sm.loops.length : ℤ)
          let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
          let nidx := curLen
          let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
            nM3.filter (fun p => !khIntEq p.1 nh)
          let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
          (nM4, iT4, mT3)) (nM0, iT0, mT0)
        have h_prev_nh : ((prev.1.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])) =
            ((assocObj nM0 nh).1 + R,
              (((List.range R).map (fun bits =>
                (sm.mNew, q + dq + 2 * (khPopcount bits : ℤ) - (sm.loops.length : ℤ)))).reverse) ++
                (assocObj nM0 nh).2) := by
          have h := ih_nM nh
          simp only [↓reduceIte] at h
          exact h
        change (let (curLen, curRev) :=
            (prev.1.find? (fun p : ℤ × (ℕ × List (KhMatching × ℤ)) => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
          ((nh, (curLen + 1,
              (sm.mNew, q + dq + 2 * (khPopcount R : ℤ) - (sm.loops.length : ℤ)) :: curRev)) ::
            prev.1.filter (fun p => !khIntEq p.1 nh),
           khTrieSet4 prev.2.1 hEnc idx resKey R (some curLen),
           prev.2.2)).2.2 = mT0 ∧ _
        rw [h_prev_nh]
        dsimp only
        refine ⟨ih_mT, ?_, ?_⟩
        · intro z
          rw [h_assocObj_upd]
          by_cases hzn : z = nh
          · subst hzn
            simp only [↓reduceIte, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, List.cons_append, List.nil_append,
              Nat.add_assoc]
          · rw [if_neg hzn, ih_nM z]
            simp only [hzn, ↓reduceIte]
        · intro k1 k2 k3 k4
          rw [hTF_get4_set4, ih_iT]
          by_cases hk123 : k1 = hEnc ∧ k2 = idx ∧ k3 = resKey
          · rcases hk123 with ⟨rfl, rfl, rfl⟩
            by_cases hk4 : k4 = R
            · subst hk4
              simp
            · have hiff : (k4 < R + 1) ↔ (k4 < R) := by omega
              simp [hk4, hiff]
          · have hnot1 : ¬(k1 = hEnc ∧ k2 = idx ∧ k3 = resKey ∧ k4 = R) :=
              fun ⟨h1, h2, h3, _⟩ => hk123 ⟨h1, h2, h3⟩
            have hnot2 : ¬(k1 = hEnc ∧ k2 = idx ∧ k3 = resKey ∧ k4 < R + 1) :=
              fun ⟨h1, h2, h3, _⟩ => hk123 ⟨h1, h2, h3⟩
            have hnot3 : ¬(k1 = hEnc ∧ k2 = idx ∧ k3 = resKey ∧ k4 < R) :=
              fun ⟨h1, h2, h3, _⟩ => hk123 ⟨h1, h2, h3⟩
            rw [if_neg hnot1, if_neg hnot2, if_neg hnot3]

  
  let blockPrefix (r : ℕ) (objs : List (KhMatching × ℤ)) (res : Bool) : List (Bool × ℕ × ℕ) :=
    (List.range r).flatMap (fun idx =>
      let M := (objs.getD idx ([], 0)).1
      let lCnt := (khSmoothCrossing B M c res).loops.length
      (List.range (1 <<< lCnt)).map (fun bits => (res, idx, bits)))

  have h_idx_fold : ∀ (d : KhTangleDeg), d ∈ T.degs →
      ∀ (r : ℕ), r ≤ d.objs.length →
      ∀ (nM0 : List (ℤ × (ℕ × List (KhMatching × ℤ))))
        (iT0 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))))
        (mT0 : KhNatTrie (KhNatTrie ℕ)),
      let h := d.h
      let hEnc := khEncodeInt h
      let baseF := assocObj nM0 (h + h0)
      let baseT := assocObj nM0 (h + h1)
      let res := (List.range r).foldl (fun (nM, iT, mT) idx =>
        let (M, q) := d.objs.getD idx ([], 0)
        let mid := mIdxOf M
        let mT' := khTrieSet2 mT hEnc idx (some mid)
        [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (resB, dh, dq) =>
          let nh := h + dh
          let sm := getSm mid resB
          let lCnt := sm.loops.length
          let resKey := if resB then 1 else 0
          (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
            let pop := khPopcount bits
            let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
            let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
            let nidx := curLen
            let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
              nM3.filter (fun p => !khIntEq p.1 nh)
            let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
            (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT')) (nM0, iT0, mT0)
      (∀ k1 k2 : ℕ, khTrieGet2 res.2.2 k1 k2 =
        if k1 = hEnc ∧ k2 < r then some (mIdxOf (d.objs.getD k2 ([], 0)).1)
        else khTrieGet2 mT0 k1 k2) ∧
      (∀ z : ℤ, assocObj res.1 z =
        if z = h + h0 then
          (baseF.1 + (blockPrefix r d.objs false).length,
            (((blockPrefix r d.objs false).map (khauObjOfDesc B c T (h + h0))).reverse) ++ baseF.2)
        else if z = h + h1 then
          (baseT.1 + (blockPrefix r d.objs true).length,
            (((blockPrefix r d.objs true).map (khauObjOfDesc B c T (h + h1))).reverse) ++ baseT.2)
        else assocObj nM0 z) ∧
      (∀ k1 k2 k3 k4 : ℕ, k1 ≠ hEnc → khTrieGet4 res.2.1 k1 k2 k3 k4 = khTrieGet4 iT0 k1 k2 k3 k4) ∧
      (∀ (idx : ℕ) (resB : Bool) (bits : ℕ),
        idx < r →
        bits < (1 <<< (khSmoothCrossing B (d.objs.getD idx ([], 0)).1 c resB).loops.length) →
        ∃ off < (blockPrefix r d.objs resB).length,
          khTrieGet4 res.2.1 hEnc idx (if resB then 1 else 0) bits =
            some ((if resB then baseT.1 else baseF.1) + off) ∧
          (blockPrefix r d.objs resB).getD off (false, 0, 0) = (resB, idx, bits)) := by
    intro d hd r hr nM0 iT0 mT0
    have hd_objs : khGetObjs T d.h = d.objs := h_T_objs_mem d hd
    have h_nh_ne : d.h + h1 ≠ d.h + h0 := by omega
    induction r with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k1 k2; simp
        · intro z
          by_cases hz0 : z = d.h + h0
          · subst hz0; simp [blockPrefix]
          · by_cases hz1 : z = d.h + h1
            · subst hz1; simp [blockPrefix, hz0]
            · simp [hz0, hz1]
        · intro k1 k2 k3 k4 _; rfl
        · intro idx _ _ hlt; omega
    | succ r ih =>
        have hr_lt : r < d.objs.length := by omega
        rcases ih (by omega) with ⟨ih_mT, ih_nM, ih_iT_ne, ih_iT_in⟩
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        let prev := (List.range r).foldl (fun (nM, iT, mT) idx =>
          let (M, q) := d.objs.getD idx ([], 0)
          let mid := mIdxOf M
          let mT' := khTrieSet2 mT (khEncodeInt d.h) idx (some mid)
          [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (resB, dh, dq) =>
            let nh := d.h + dh
            let sm := getSm mid resB
            let lCnt := sm.loops.length
            let resKey := if resB then 1 else 0
            (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
              let pop := khPopcount bits
              let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
              let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
              let nidx := curLen
              let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
                nM3.filter (fun p => !khIntEq p.1 nh)
              let iT4 := khTrieSet4 iT3 (khEncodeInt d.h) idx resKey bits (some nidx)
              (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT')) (nM0, iT0, mT0)
        let M_r := (d.objs.getD r ([], 0)).1
        let q_r := (d.objs.getD r ([], 0)).2
        have hM_r_in : M_r ∈ allMatchings :=
          h_allM_mem d hd (d.objs.getD r ([], 0)) (h_getD_mem d.objs r ([], 0) hr_lt)
        have hmid_lt : mIdxOf M_r < allMatchings.length := (h_mIdxOf_spec M_r hM_r_in).1
        have hmid_eq : allMatchings.getD (mIdxOf M_r) [] = M_r := (h_mIdxOf_spec M_r hM_r_in).2
        have hsmF : getSm (mIdxOf M_r) false = khSmoothCrossing B M_r c false := by
          rw [h_getSm_spec _ hmid_lt false, hmid_eq]
        have hsmT : getSm (mIdxOf M_r) true = khSmoothCrossing B M_r c true := by
          rw [h_getSm_spec _ hmid_lt true, hmid_eq]
        let mT_step := khTrieSet2 prev.2.2 (khEncodeInt d.h) r (some (mIdxOf M_r))
        have h_bf_F := h_bits_fold (khEncodeInt d.h) r 0 (d.h + h0) q_r q0
          (getSm (mIdxOf M_r) false) (1 <<< (getSm (mIdxOf M_r) false).loops.length)
          prev.1 prev.2.1 mT_step
        let stF := (List.range (1 <<< (getSm (mIdxOf M_r) false).loops.length)).foldl
          (fun (nM3, iT3, mT3) bits =>
            let pop := khPopcount bits
            let nq := q_r + q0 + 2 * (pop : ℤ) - ((getSm (mIdxOf M_r) false).loops.length : ℤ)
            let (curLen, curRev) :=
              (nM3.find? (fun p => khIntEq p.1 (d.h + h0))).map Prod.snd |>.getD (0, [])
            let nidx := curLen
            let nM4 := (d.h + h0, (curLen + 1, ((getSm (mIdxOf M_r) false).mNew, nq) :: curRev)) ::
              nM3.filter (fun p => !khIntEq p.1 (d.h + h0))
            let iT4 := khTrieSet4 iT3 (khEncodeInt d.h) r 0 bits (some nidx)
            (nM4, iT4, mT3)) (prev.1, prev.2.1, mT_step)
        have h_bf_T := h_bits_fold (khEncodeInt d.h) r 1 (d.h + h1) q_r q1
          (getSm (mIdxOf M_r) true) (1 <<< (getSm (mIdxOf M_r) true).loops.length)
          stF.1 stF.2.1 stF.2.2
        let stT := (List.range (1 <<< (getSm (mIdxOf M_r) true).loops.length)).foldl
          (fun (nM3, iT3, mT3) bits =>
            let pop := khPopcount bits
            let nq := q_r + q1 + 2 * (pop : ℤ) - ((getSm (mIdxOf M_r) true).loops.length : ℤ)
            let (curLen, curRev) :=
              (nM3.find? (fun p => khIntEq p.1 (d.h + h1))).map Prod.snd |>.getD (0, [])
            let nidx := curLen
            let nM4 := (d.h + h1, (curLen + 1, ((getSm (mIdxOf M_r) true).mNew, nq) :: curRev)) ::
              nM3.filter (fun p => !khIntEq p.1 (d.h + h1))
            let iT4 := khTrieSet4 iT3 (khEncodeInt d.h) r 1 bits (some nidx)
            (nM4, iT4, mT3)) (stF.1, stF.2.1, stF.2.2)
        
        change (∀ k1 k2 : ℕ, khTrieGet2 stT.2.2 k1 k2 = _) ∧
          (∀ z : ℤ, assocObj stT.1 z = _) ∧
          (∀ k1 k2 k3 k4 : ℕ, k1 ≠ khEncodeInt d.h → khTrieGet4 stT.2.1 k1 k2 k3 k4 = _) ∧
          (∀ (idx : ℕ) (resB : Bool) (bits : ℕ), idx < r + 1 →
            bits < (1 <<< (khSmoothCrossing B (d.objs.getD idx ([], 0)).1 c resB).loops.length) →
            ∃ off < (blockPrefix (r + 1) d.objs resB).length,
              khTrieGet4 stT.2.1 (khEncodeInt d.h) idx (if resB then 1 else 0) bits =
                some ((if resB then (assocObj nM0 (d.h + h1)).1 else (assocObj nM0 (d.h + h0)).1) + off) ∧
              (blockPrefix (r + 1) d.objs resB).getD off (false, 0, 0) = (resB, idx, bits))
        have h_objDesc_F : ∀ bits : ℕ,
            khauObjOfDesc B c T (d.h + h0) (false, r, bits) =
              ((khSmoothCrossing B M_r c false).mNew,
                q_r + q0 + 2 * (khPopcount bits : ℤ) -
                  ((khSmoothCrossing B M_r c false).loops.length : ℤ)) := by
          intro bits
          unfold khauObjOfDesc
          rw [h_hq_tuple]
          dsimp only [M_r, q_r]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h_sub : (d.h + h0) - h0 = d.h := by omega
          rw [h_sub, hd_objs]
        have h_objDesc_T : ∀ bits : ℕ,
            khauObjOfDesc B c T (d.h + h1) (true, r, bits) =
              ((khSmoothCrossing B M_r c true).mNew,
                q_r + q1 + 2 * (khPopcount bits : ℤ) -
                  ((khSmoothCrossing B M_r c true).loops.length : ℤ)) := by
          intro bits
          unfold khauObjOfDesc
          rw [h_hq_tuple]
          dsimp only [M_r, q_r]
          simp only [↓reduceIte]
          have h_sub : (d.h + h1) - h0 - 1 = d.h := by omega
          rw [h_sub, hd_objs]
        have h_prev_F : assocObj prev.1 (d.h + h0) =
            ((assocObj nM0 (d.h + h0)).1 + (blockPrefix r d.objs false).length,
              (((blockPrefix r d.objs false).map (khauObjOfDesc B c T (d.h + h0))).reverse) ++
                (assocObj nM0 (d.h + h0)).2) := by
          have := ih_nM (d.h + h0)
          simp only [↓reduceIte] at this
          exact this
        have h_stF_T : assocObj stF.1 (d.h + h1) =
            ((assocObj nM0 (d.h + h1)).1 + (blockPrefix r d.objs true).length,
              (((blockPrefix r d.objs true).map (khauObjOfDesc B c T (d.h + h1))).reverse) ++
                (assocObj nM0 (d.h + h1)).2) := by
          rw [h_bf_F.2.1 (d.h + h1)]
          simp only [h_nh_ne, ↓reduceIte]
          have := ih_nM (d.h + h1)
          simp only [h_nh_ne, ↓reduceIte] at this
          exact this
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k1 k2
          rw [h_bf_T.1, h_bf_F.1]
          dsimp only [mT_step]
          rw [hTF_get2_set2, ih_mT]
          by_cases hk1 : k1 = khEncodeInt d.h
          · subst hk1
            by_cases hk2 : k2 = r
            · subst hk2; simp [M_r]
            · have hiff : (k2 < r + 1) ↔ (k2 < r) := by omega
              simp [hk2, hiff]
          · simp [hk1]
        · intro z
          rw [h_bf_T.2.1 z, h_bf_F.2.1 z]
          by_cases hzF : z = d.h + h0
          · subst hzF
            have hneT : d.h + h0 ≠ d.h + h1 := Ne.symm h_nh_ne
            simp only [hneT, ↓reduceIte, h_prev_F, hsmF, blockPrefix, M_r, List.range_succ,
              List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_map,
              List.length_range, List.map_append, List.map_map, List.reverse_append,
              List.append_assoc]
            rw [Prod.mk.injEq]
            refine ⟨Nat.add_assoc _ _ _,
              congrArg (· ++ _) (congrArg List.reverse
                (List.map_congr_left fun bits _ => (h_objDesc_F bits).symm))⟩
          · by_cases hzT : z = d.h + h1
            · subst hzT
              simp only [h_nh_ne, ↓reduceIte, h_stF_T, hsmT, blockPrefix, M_r, List.range_succ,
                List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_map,
                List.length_range, List.map_append, List.map_map, List.reverse_append,
                List.append_assoc]
              rw [Prod.mk.injEq]
              refine ⟨Nat.add_assoc _ _ _,
                congrArg (· ++ _) (congrArg List.reverse
                  (List.map_congr_left fun bits _ => (h_objDesc_T bits).symm))⟩
            · rw [if_neg hzT, if_neg hzF, ih_nM z]
              simp only [hzF, hzT, ↓reduceIte]
        · intro k1 k2 k3 k4 hne
          rw [h_bf_T.2.2 k1 k2 k3 k4, h_bf_F.2.2 k1 k2 k3 k4]
          simp only [hne, false_and, ↓reduceIte]
          exact ih_iT_ne k1 k2 k3 k4 hne
        · intro idx resB bits hidx_lt hbits_lt
          have h_bp_succ : ∀ b : Bool, blockPrefix (r + 1) d.objs b =
              blockPrefix r d.objs b ++
                (List.range (1 <<< (khSmoothCrossing B M_r c b).loops.length)).map
                  (fun bt => (b, r, bt)) := by
            intro b
            simp [blockPrefix, List.range_succ, M_r]
          by_cases hidx_eq : idx = r
          · subst idx
            cases resB
            · 
              refine ⟨(blockPrefix r d.objs false).length + bits, ?_, ?_, ?_⟩
              · rw [h_bp_succ false, List.length_append, List.length_map, List.length_range]
                exact Nat.add_lt_add_left hbits_lt _
              · rw [h_bf_T.2.2, h_bf_F.2.2]
                simp only [Nat.reduceEqDiff, Bool.false_eq_true, false_and, and_false, ↓reduceIte,
                  true_and, hsmF, M_r, hbits_lt, h_prev_F]
                exact congrArg some (Nat.add_assoc _ _ _)
              · rw [h_bp_succ false, h_getD_append_right _ _ _ _ (Nat.le_add_right _ _)]
                simp only [Nat.add_sub_cancel_left]
                have hbits_map : bits < ((List.range (1 <<< (khSmoothCrossing B M_r c false).loops.length)).map
                    (fun bt => (false, r, bt))).length := by
                  simp only [List.length_map, List.length_range, M_r]
                  exact hbits_lt
                rw [h_getD _ bits _ hbits_map]
                simp
            · 
              refine ⟨(blockPrefix r d.objs true).length + bits, ?_, ?_, ?_⟩
              · rw [h_bp_succ true, List.length_append, List.length_map, List.length_range]
                exact Nat.add_lt_add_left hbits_lt _
              · rw [h_bf_T.2.2]
                simp only [true_and, hsmT, M_r, hbits_lt, ↓reduceIte, h_stF_T]
                exact congrArg some (Nat.add_assoc _ _ _)
              · rw [h_bp_succ true, h_getD_append_right _ _ _ _ (Nat.le_add_right _ _)]
                simp only [Nat.add_sub_cancel_left]
                have hbits_map : bits < ((List.range (1 <<< (khSmoothCrossing B M_r c true).loops.length)).map
                    (fun bt => (true, r, bt))).length := by
                  simp only [List.length_map, List.length_range, M_r]
                  exact hbits_lt
                rw [h_getD _ bits _ hbits_map]
                simp
          · 
            have hidx_r : idx < r := by omega
            obtain ⟨off, hoff_lt, hoff_get, hoff_desc⟩ := ih_iT_in idx resB bits hidx_r hbits_lt
            refine ⟨off, ?_, ?_, ?_⟩
            · rw [h_bp_succ resB, List.length_append]
              omega
            · rw [h_bf_T.2.2, h_bf_F.2.2]
              simp only [hidx_eq, false_and, and_false, ↓reduceIte]
              exact hoff_get
            · rw [h_bp_succ resB, h_getD_append_left _ _ off _ hoff_lt]
              exact hoff_desc

  
  let partDescs (ds : List KhTangleDeg) (nh : ℤ) : List (Bool × ℕ × ℕ) :=
    let a := nh - h0
    (if ∃ x ∈ ds, x.h = a - 1 then khauBlockDescs B c (khGetObjs T (a - 1)) true else []) ++
      (if ∃ x ∈ ds, x.h = a then khauBlockDescs B c (khGetObjs T a) false else [])

  have h_degs_obj_fold : ∀ (ds : List KhTangleDeg),
      (∀ d ∈ ds, d ∈ T.degs) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      let st := ds.foldl stepObjDeg initObjBuild
      (∀ (h : ℤ) (idx : ℕ), (∃ d ∈ ds, d.h = h) → idx < (khGetObjs T h).length →
        khTrieGet2 st.2.2 (khEncodeInt h) idx =
          some (mIdxOf ((khGetObjs T h).getD idx ([], 0)).1)) ∧
      (∀ nh : ℤ, assocObj st.1 nh =
        ((partDescs ds nh).length,
          ((partDescs ds nh).map (khauObjOfDesc B c T nh)).reverse)) ∧
      (∀ (h : ℤ) (idx : ℕ) (resB : Bool) (bits : ℕ),
        (∃ d ∈ ds, d.h = h) →
        idx < (khGetObjs T h).length →
        bits < (1 <<< (khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c resB).loops.length) →
        let nh := h + (if resB then h1 else h0)
        ∃ k < (partDescs ds nh).length,
          khTrieGet4 st.2.1 (khEncodeInt h) idx (if resB then 1 else 0) bits = some k ∧
          (partDescs ds nh).getD k (false, 0, 0) = (resB, idx, bits)) := by
    intro ds
    induction ds using List.reverseRecOn with
    | nil =>
        intro _ _
        refine ⟨?_, ?_, ?_⟩
        · rintro _ _ ⟨_, hd, _⟩; cases hd
        · intro nh
          dsimp only [initObjBuild, assocObj, partDescs]
          simp
        · rintro _ _ _ _ ⟨_, hd, _⟩; cases hd
    | append_singleton ds d ih =>
        intro h_sub h_pw
        rw [List.pairwise_append] at h_pw
        rcases h_pw with ⟨h_pw_ds, _, h_lt_d⟩
        have h_lt : ∀ x ∈ ds, x.h < d.h := fun x hx => h_lt_d x hx d (List.mem_singleton_self d)
        have hd_in : d ∈ T.degs := h_sub d (List.mem_append_right _ (List.mem_singleton_self d))
        have h_sub_ds : ∀ x ∈ ds, x ∈ T.degs := fun x hx => h_sub x (List.mem_append_left _ hx)
        have hd_objs : khGetObjs T d.h = d.objs := h_T_objs_mem d hd_in
        rcases ih h_sub_ds h_pw_ds with ⟨ih_mT, ih_nM, ih_iT⟩
        dsimp only
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        let prev := ds.foldl stepObjDeg initObjBuild
        change _ ∧ _ ∧ _
        dsimp only [stepObjDeg, khmsStepObjDeg]
        have h_step := h_idx_fold d hd_in d.objs.length (le_refl _) prev.1 prev.2.1 prev.2.2
        have h_bp_eq : ∀ b : Bool, blockPrefix d.objs.length d.objs b = khauBlockDescs B c d.objs b :=
          fun _ => rfl
        rcases h_step with ⟨hs_mT, hs_nM, hs_iT_ne, hs_iT_in⟩
        refine ⟨?_, ?_, ?_⟩
        · intro h idx ⟨x, hx, hxh⟩ hidx
          rw [hs_mT]
          rcases List.mem_append.mp hx with hx_ds | hx_d
          · have hlt : h < d.h := hxh ▸ h_lt x hx_ds
            have henc_ne : khEncodeInt h ≠ khEncodeInt d.h :=
              fun heq => absurd (hTF_enc_inj heq) (by omega)
            simp only [henc_ne, false_and, ↓reduceIte]
            exact ih_mT h idx ⟨x, hx_ds, hxh⟩ hidx
          · rw [List.mem_singleton] at hx_d
            subst hx_d; subst hxh
            rw [hd_objs] at hidx ⊢
            simp [hidx]
        · intro nh
          rw [hs_nM nh]
          let a := nh - h0
          by_cases h_caseF : nh = d.h + h0
          · 
            have hd_eq_a : d.h = a := by dsimp [a]; omega
            have h_no_a_ds : ¬∃ x ∈ ds, x.h = a := by
              rintro ⟨x, hx, hxa⟩
              have := h_lt x hx; omega
            have h_ex_a_new : ∃ x ∈ ds ++ [d], x.h = a :=
              ⟨d, List.mem_append_right _ (List.mem_singleton_self d), hd_eq_a⟩
            have h_iff_am1 : (∃ x ∈ ds ++ [d], x.h = a - 1) ↔ (∃ x ∈ ds, x.h = a - 1) := by
              constructor
              · rintro ⟨x, hx, hx1⟩
                rcases List.mem_append.mp hx with hx_ds | hx_d
                · exact ⟨x, hx_ds, hx1⟩
                · rw [List.mem_singleton] at hx_d; subst hx_d; omega
              · rintro ⟨x, hx, hx1⟩
                exact ⟨x, List.mem_append_left _ hx, hx1⟩
            let L_true := if ∃ x ∈ ds, x.h = a - 1 then khauBlockDescs B c (khGetObjs T (a - 1)) true else []
            have h_pd_prev : partDescs ds nh = L_true := by
              dsimp only [partDescs]
              change L_true ++ (if ∃ x ∈ ds, x.h = a then khauBlockDescs B c (khGetObjs T a) false else []) = L_true
              simp [h_no_a_ds]
            have h_pd_new : partDescs (ds ++ [d]) nh = L_true ++ khauBlockDescs B c d.objs false := by
              dsimp only [partDescs]
              change (if ∃ x ∈ ds ++ [d], x.h = a - 1 then khauBlockDescs B c (khGetObjs T (a - 1)) true else []) ++
                (if ∃ x ∈ ds ++ [d], x.h = a then khauBlockDescs B c (khGetObjs T a) false else []) = _
              simp only [h_iff_am1]
              rw [if_pos h_ex_a_new]
              congr 1
              rw [← hd_eq_a, hd_objs]
            rw [if_pos h_caseF]
            rw [← h_caseF, ih_nM nh, h_pd_prev, h_pd_new, h_bp_eq false]
            simp [List.length_append, List.map_append, List.reverse_append]
          · by_cases h_caseT : nh = d.h + h1
            · 
              have hd_eq_am1 : d.h = a - 1 := by dsimp [a]; omega
              have h_no_am1_ds : ¬∃ x ∈ ds, x.h = a - 1 := by
                rintro ⟨x, hx, hx1⟩
                have := h_lt x hx; omega
              have h_no_a_new : ¬∃ x ∈ ds ++ [d], x.h = a := by
                rintro ⟨x, hx, hxa⟩
                rcases List.mem_append.mp hx with hx_ds | hx_d
                · have := h_lt x hx_ds; omega
                · rw [List.mem_singleton] at hx_d; subst hx_d; omega
              have h_no_a_ds : ¬∃ x ∈ ds, x.h = a :=
                fun ⟨x, hx, hxa⟩ => h_no_a_new ⟨x, List.mem_append_left _ hx, hxa⟩
              have h_ex_am1_new : ∃ x ∈ ds ++ [d], x.h = a - 1 :=
                ⟨d, List.mem_append_right _ (List.mem_singleton_self d), hd_eq_am1⟩
              have h_pd_prev : partDescs ds nh = [] := by
                dsimp only [partDescs]
                change (if ∃ x ∈ ds, x.h = a - 1 then _ else []) ++
                  (if ∃ x ∈ ds, x.h = a then _ else []) = []
                simp [h_no_am1_ds, h_no_a_ds]
              have h_pd_new : partDescs (ds ++ [d]) nh = khauBlockDescs B c d.objs true := by
                dsimp only [partDescs]
                change (if ∃ x ∈ ds ++ [d], x.h = a - 1 then khauBlockDescs B c (khGetObjs T (a - 1)) true else []) ++
                  (if ∃ x ∈ ds ++ [d], x.h = a then _ else []) = _
                rw [if_pos h_ex_am1_new, if_neg h_no_a_new, List.append_nil, ← hd_eq_am1, hd_objs]
              rw [if_neg h_caseF, if_pos h_caseT]
              rw [← h_caseT, ih_nM nh, h_pd_prev, h_pd_new, h_bp_eq true]
              simp
            · 
              rw [if_neg h_caseF, if_neg h_caseT]
              have hd_ne_a : d.h ≠ a := by dsimp [a]; omega
              have hd_ne_am1 : d.h ≠ a - 1 := by dsimp [a]; omega
              have h_iff1 : (∃ x ∈ ds ++ [d], x.h = a - 1) ↔ (∃ x ∈ ds, x.h = a - 1) := by
                simp [hd_ne_am1]
              have h_iff2 : (∃ x ∈ ds ++ [d], x.h = a) ↔ (∃ x ∈ ds, x.h = a) := by
                simp [hd_ne_a]
              have h_pd_same : partDescs (ds ++ [d]) nh = partDescs ds nh := by
                dsimp only [partDescs]
                change (if ∃ x ∈ ds ++ [d], x.h = a - 1 then _ else []) ++
                  (if ∃ x ∈ ds ++ [d], x.h = a then _ else []) = _
                simp only [h_iff1, h_iff2]
                rfl
              rw [h_pd_same]
              exact ih_nM nh
        · intro h idx resB bits ⟨x, hx, hxh⟩ hidx hbits
          let nh := h + (if resB then h1 else h0)
          let a := nh - h0
          rcases List.mem_append.mp hx with hx_ds | hx_d
          · 
            have hlt : h < d.h := hxh ▸ h_lt x hx_ds
            have henc_ne : khEncodeInt h ≠ khEncodeInt d.h :=
              fun heq => absurd (hTF_enc_inj heq) (by omega)
            rw [hs_iT_ne _ _ _ _ henc_ne]
            obtain ⟨k, hk_lt, hk_get, hk_desc⟩ := ih_iT h idx resB bits ⟨x, hx_ds, hxh⟩ hidx hbits
            
            have hd_ne_am1 : d.h ≠ a - 1 := by
              dsimp [a, nh]
              cases resB <;> omega
            have h_iff1 : (∃ y ∈ ds ++ [d], y.h = a - 1) ↔ (∃ y ∈ ds, y.h = a - 1) := by
              simp [hd_ne_am1]
            by_cases hd_eq_a : d.h = a
            · 
              have hres_t : resB = true := by
                cases resB
                · dsimp [a, nh] at hd_eq_a; omega
                · rfl
              subst hres_t
              have h_no_a_ds : ¬∃ y ∈ ds, y.h = a := by
                rintro ⟨y, hy, hya⟩; have := h_lt y hy; omega
              have h_ex_a_new : ∃ y ∈ ds ++ [d], y.h = a :=
                ⟨d, List.mem_append_right _ (List.mem_singleton_self d), hd_eq_a⟩
              let L_true := if ∃ y ∈ ds, y.h = a - 1 then khauBlockDescs B c (khGetObjs T (a - 1)) true else []
              have h_pd_prev : partDescs ds nh = L_true := by
                dsimp only [partDescs]
                change L_true ++ (if ∃ y ∈ ds, y.h = a then _ else []) = L_true
                simp [h_no_a_ds]
              have h_pd_new : partDescs (ds ++ [d]) nh =
                  L_true ++ khauBlockDescs B c (khGetObjs T a) false := by
                dsimp only [partDescs]
                change (if ∃ y ∈ ds ++ [d], y.h = a - 1 then _ else []) ++
                  (if ∃ y ∈ ds ++ [d], y.h = a then _ else []) = _
                simp only [h_iff1]
                rw [if_pos h_ex_a_new]
              rw [h_pd_prev] at hk_lt hk_desc
              refine ⟨k, ?_, hk_get, ?_⟩
              · rw [h_pd_new, List.length_append]; omega
              · rw [h_pd_new, h_getD_append_left _ _ k _ hk_lt]
                exact hk_desc
            · have h_iff2 : (∃ y ∈ ds ++ [d], y.h = a) ↔ (∃ y ∈ ds, y.h = a) := by
                simp [hd_eq_a]
              have h_pd_same : partDescs (ds ++ [d]) nh = partDescs ds nh := by
                dsimp only [partDescs]
                change (if ∃ y ∈ ds ++ [d], y.h = a - 1 then _ else []) ++
                  (if ∃ y ∈ ds ++ [d], y.h = a then _ else []) = _
                simp only [h_iff1, h_iff2]
                rfl
              rw [h_pd_same]
              exact ⟨k, hk_lt, hk_get, hk_desc⟩
          · 
            rw [List.mem_singleton] at hx_d
            subst x; subst h
            rw [hd_objs] at hidx hbits
            obtain ⟨off, hoff_lt, hoff_get, hoff_desc⟩ := hs_iT_in idx resB bits hidx hbits
            rw [h_bp_eq resB] at hoff_lt hoff_desc
            cases resB
            · 
              have ha_eq : a = d.h := by dsimp [a, nh]; omega
              have h_no_a_ds : ¬∃ y ∈ ds, y.h = a := by
                rintro ⟨y, hy, hya⟩; have := h_lt y hy; omega
              have h_ex_a_new : ∃ y ∈ ds ++ [d], y.h = a :=
                ⟨d, List.mem_append_right _ (List.mem_singleton_self d), ha_eq.symm⟩
              have hd_ne_am1 : d.h ≠ a - 1 := by omega
              have h_iff1 : (∃ y ∈ ds ++ [d], y.h = a - 1) ↔ (∃ y ∈ ds, y.h = a - 1) := by
                simp [hd_ne_am1]
              let L_true := if ∃ y ∈ ds, y.h = a - 1 then khauBlockDescs B c (khGetObjs T (a - 1)) true else []
              have h_pd_prev : partDescs ds (d.h + h0) = L_true := by
                dsimp only [partDescs]
                change (if ∃ y ∈ ds, y.h = (d.h + h0) - h0 - 1 then _ else []) ++
                  (if ∃ y ∈ ds, y.h = (d.h + h0) - h0 then _ else []) = L_true
                have h_eq_a : (d.h + h0) - h0 = a := rfl
                rw [h_eq_a]
                simp [h_no_a_ds, L_true]
              have h_pd_new : partDescs (ds ++ [d]) (d.h + h0) = L_true ++ khauBlockDescs B c d.objs false := by
                dsimp only [partDescs]
                change (if ∃ y ∈ ds ++ [d], y.h = a - 1 then _ else []) ++
                  (if ∃ y ∈ ds ++ [d], y.h = a then _ else []) = _
                simp only [h_iff1]
                rw [if_pos h_ex_a_new]
                congr 1
                have hsub0 : d.h + h0 - h0 = d.h := by omega
                rw [hsub0, hd_objs]
              have h_base_len : (assocObj prev.1 (d.h + h0)).1 = L_true.length := by
                rw [ih_nM (d.h + h0), h_pd_prev]
              refine ⟨L_true.length + off, ?_, ?_, ?_⟩
              · change L_true.length + off < (partDescs (ds ++ [d]) (d.h + h0)).length
                rw [h_pd_new, List.length_append]
                omega
              · simp only [Bool.false_eq_true, ↓reduceIte] at hoff_get ⊢
                rw [h_base_len] at hoff_get
                exact hoff_get
              · change (partDescs (ds ++ [d]) (d.h + h0)).getD (L_true.length + off) (false, 0, 0) = _
                rw [h_pd_new, h_getD_append_right _ _ _ _ (Nat.le_add_right _ _)]
                simp only [Nat.add_sub_cancel_left]
                exact hoff_desc
            · 
              have ham1_eq : a - 1 = d.h := by dsimp [a, nh]; omega
              have h_no_am1_ds : ¬∃ y ∈ ds, y.h = a - 1 := by
                rintro ⟨y, hy, hy1⟩; have := h_lt y hy; omega
              have h_no_a_new : ¬∃ y ∈ ds ++ [d], y.h = a := by
                rintro ⟨y, hy, hya⟩
                rcases List.mem_append.mp hy with hy_ds | hy_d
                · have := h_lt y hy_ds; omega
                · rw [List.mem_singleton] at hy_d; subst hy_d; omega
              have h_no_a_ds : ¬∃ y ∈ ds, y.h = a :=
                fun ⟨y, hy, hya⟩ => h_no_a_new ⟨y, List.mem_append_left _ hy, hya⟩
              have h_ex_am1_new : ∃ y ∈ ds ++ [d], y.h = a - 1 :=
                ⟨d, List.mem_append_right _ (List.mem_singleton_self d), ham1_eq.symm⟩
              have h_pd_prev : partDescs ds (d.h + h1) = [] := by
                dsimp only [partDescs]
                change (if ∃ y ∈ ds, y.h = a - 1 then _ else []) ++
                  (if ∃ y ∈ ds, y.h = a then _ else []) = []
                simp [h_no_am1_ds, h_no_a_ds]
              have h_pd_new : partDescs (ds ++ [d]) (d.h + h1) = khauBlockDescs B c d.objs true := by
                dsimp only [partDescs]
                change (if ∃ y ∈ ds ++ [d], y.h = a - 1 then _ else []) ++
                  (if ∃ y ∈ ds ++ [d], y.h = a then _ else []) = _
                have hsub1 : d.h + h1 - h0 - 1 = d.h := by omega
                rw [if_pos h_ex_am1_new, if_neg h_no_a_new, List.append_nil, hsub1, hd_objs]
              have h_base_len : (assocObj prev.1 (d.h + h1)).1 = 0 := by
                rw [ih_nM (d.h + h1), h_pd_prev]; rfl
              refine ⟨off, ?_, ?_, ?_⟩
              · change off < (partDescs (ds ++ [d]) (d.h + h1)).length
                rw [h_pd_new]
                exact hoff_lt
              · simp only [↓reduceIte] at hoff_get ⊢
                rw [h_base_len, Nat.zero_add] at hoff_get
                exact hoff_get
              · change (partDescs (ds ++ [d]) (d.h + h1)).getD off (false, 0, 0) = _
                rw [h_pd_new]
                exact hoff_desc

  
  have h_partDescs_full : ∀ nh : ℤ, partDescs T.degs nh = khauDegDescs B c T nh := by
    intro nh
    dsimp only [partDescs, khauDegDescs]
    have h_if_eq : ∀ (h' : ℤ) (b : Bool),
        (if ∃ x ∈ T.degs, x.h = h' then khauBlockDescs B c (khGetObjs T h') b else []) =
          khauBlockDescs B c (khGetObjs T h') b := by
      intro h' b
      by_cases hex : ∃ x ∈ T.degs, x.h = h'
      · simp [hex]
      · simp only [hex, ↓reduceIte]
        have h_emp : khGetObjs T h' = [] :=
          h_T_objs_none h' (fun x hx hxh => hex ⟨x, hx, hxh⟩)
        rw [h_emp]
        rfl
    change (if ∃ x ∈ T.degs, x.h = nh - h0 - 1 then _ else []) ++
      (if ∃ x ∈ T.degs, x.h = nh - h0 then _ else []) = _
    rw [h_if_eq (nh - h0 - 1) true, h_if_eq (nh - h0) false]

  rcases h_degs_obj_fold T.degs (fun d hd => hd) hPwT with ⟨h_full_mT, h_full_nM, h_full_iT⟩

  have h_oList_eq : ∀ nh : ℤ,
      oListOf nh = (khauDegDescs B c T nh).map (khauObjOfDesc B c T nh) := by
    intro nh
    have hnM := h_full_nM nh
    rw [h_partDescs_full nh] at hnM
    dsimp only [assocObj] at hnM
    dsimp only [oListOf, khmsOListOf]
    cases hfind : newObjsRevMap.find? (fun p => khIntEq p.1 nh) with
    | none =>
        rw [hfind] at hnM
        dsimp only [Option.map, Option.getD] at hnM ⊢
        have hrev : ((khauDegDescs B c T nh).map (khauObjOfDesc B c T nh)).reverse = [] :=
          (Prod.mk.inj hnM).2.symm
        exact (List.reverse_eq_nil_iff.mp hrev).symm
    | some p =>
        rw [hfind] at hnM
        dsimp only [Option.map, Option.getD] at hnM ⊢
        have hrev : p.2.2 = ((khauDegDescs B c T nh).map (khauObjOfDesc B c T nh)).reverse :=
          (Prod.mk.inj hnM).2
        rw [hrev, List.reverse_reverse]

  have h_mid_spec : ∀ (h : ℤ) (idx : ℕ), idx < (khGetObjs T h).length →
      allMatchings.getD (getObjMid h idx) [] = ((khGetObjs T h).getD idx ([], 0)).1 ∧
      ∀ res : Bool, getSm (getObjMid h idx) res =
        khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c res := by
    intro h idx hidx
    obtain ⟨d, hd_in, hd_h, hd_objs⟩ := h_T_objs_nonempty_mem h (by omega)
    have h_mT := h_full_mT h idx ⟨d, hd_in, hd_h⟩ hidx
    have h_mid_eq : getObjMid h idx = mIdxOf ((khGetObjs T h).getD idx ([], 0)).1 := by
      dsimp only [getObjMid]
      rw [h_mT]
      rfl
    have hM_in : ((khGetObjs T h).getD idx ([], 0)).1 ∈ allMatchings := by
      rw [hd_objs] at hidx ⊢
      exact h_allM_mem d hd_in _ (h_getD_mem d.objs idx ([], 0) hidx)
    obtain ⟨hmid_lt, hmid_val⟩ := h_mIdxOf_spec _ hM_in
    rw [h_mid_eq]
    exact ⟨hmid_val, fun res => by rw [h_getSm_spec _ hmid_lt res, hmid_val]⟩

  have h_findNewIdx_spec : ∀ (h : ℤ) (idx : ℕ) (res : Bool) (bits : ℕ),
      idx < (khGetObjs T h).length →
      bits < (1 <<< (khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c res).loops.length) →
      let nh := h + (if res then h1 else h0)
      ∃ k < (khauDegDescs B c T nh).length,
        findNewIdx h idx res bits = some k ∧
        (khauDegDescs B c T nh).getD k (false, 0, 0) = (res, idx, bits) := by
    intro h idx res bits hidx hbits
    obtain ⟨d, hd_in, hd_h, _⟩ := h_T_objs_nonempty_mem h (by omega)
    obtain ⟨k, hk_lt, hk_get, hk_desc⟩ := h_full_iT h idx res bits ⟨d, hd_in, hd_h⟩ hidx hbits
    rw [h_partDescs_full] at hk_lt hk_desc
    exact ⟨k, hk_lt, hk_get, hk_desc⟩
  clear h_bits_fold h_idx_fold h_degs_obj_fold h_full_mT h_full_nM h_full_iT h_smTable_go

  
  
  
  let lenOf (nh : ℤ) : ℕ := (khauDegDescs B c T nh).length
  let evalAcc (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
      (nh : ℤ) (ns nt outM : ℕ) : ℚ :=
    let dTrie := getDTrie acc nh
    let rTrie := (khTrieGet dTrie ns).getD .empty
    let cTrie := (khTrieGet rTrie nt).getD .empty
    khFracToRat ((khTrieGet cTrie outM).getD khFracZero)
  let WfAcc (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))) : Prop :=
    ∀ nh : ℤ,
      let dTrie := getDTrie acc nh
      IsCanonicalTrie dTrie ∧
      ∀ ns rTrie, khTrieGet dTrie ns = some rTrie →
        ns < lenOf nh ∧
        IsCanonicalTrie rTrie ∧
        ∀ nt cTrie, khTrieGet rTrie nt = some cTrie →
          nt < lenOf (nh + 1) ∧ IsWfFracTrie cTrie

  have h_wf_init : WfAcc [] ∧ ∀ nh ns nt outM, evalAcc [] nh ns nt outM = 0 := by
    refine ⟨fun nh => ⟨hTF_can_emp, fun _ _ h => by cases h⟩, fun nh ns nt outM => ?_⟩
    dsimp only [evalAcc, getDTrie, khmsGetDTrie]
    exact hTF_rat0

  have h_addSingleEdge_spec : ∀ acc nh ns nt outM val,
      WfAcc acc → IsWfFrac val → ns < lenOf nh → nt < lenOf (nh + 1) →
      WfAcc (addSingleEdge acc nh ns nt outM val) ∧
      ∀ nh' ns' nt' m',
        evalAcc (addSingleEdge acc nh ns nt outM val) nh' ns' nt' m' =
          evalAcc acc nh' ns' nt' m' +
            if nh' = nh ∧ ns' = ns ∧ nt' = nt ∧ m' = outM then khFracToRat val else 0 := by
    intro acc nh ns nt outM val hWf hWfVal hns hnt
    dsimp only [addSingleEdge, khmsAddSingleEdge]
    cases hzVal : khFracIsZero val
    · 
      simp only [Bool.false_eq_true, ↓reduceIte]
      let dTrie := getDTrie acc nh
      let rTrie := (khTrieGet dTrie ns).getD .empty
      let cTrie := (khTrieGet rTrie nt).getD .empty
      let cur := (khTrieGet cTrie outM).getD khFracZero
      let nv := khFracAdd cur val
      let cTrie' := if khFracIsZero nv then khTrieSet cTrie outM none else khTrieSet cTrie outM (some nv)
      let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
      let dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
      let acc' := (nh, dTrie') :: acc.filter (fun p => !khIntEq p.1 nh)

      obtain ⟨hCanD, hSubD⟩ := hWf nh
      have hR_props : IsCanonicalTrie rTrie ∧
          ∀ nt0 cTr, khTrieGet rTrie nt0 = some cTr → nt0 < lenOf (nh + 1) ∧ IsWfFracTrie cTr := by
        dsimp only [rTrie]
        cases hg : khTrieGet dTrie ns with
        | none => exact ⟨hTF_can_emp, fun _ _ h => by cases h⟩
        | some rt => exact (hSubD ns rt hg).2
      obtain ⟨hCanR, hSubR⟩ := hR_props
      have hWfC : IsWfFracTrie cTrie := by
        dsimp only [cTrie]
        cases hg : khTrieGet rTrie nt with
        | none => exact ⟨hTF_can_emp, fun _ _ h => by cases h⟩
        | some ct => exact (hSubR nt ct hg).2
      have hWfCur : IsWfFrac cur := by
        dsimp only [cur]
        cases hg : khTrieGet cTrie outM with
        | none => exact hTF_wf0
        | some v => exact (hWfC.2 outM v hg).1
      obtain ⟨hWfNv, hRatNv⟩ := hTF_add cur val hWfCur hWfVal

      have hWfC' : IsWfFracTrie cTrie' := by
        dsimp only [cTrie']
        cases hznv : khFracIsZero nv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨hTF_can_set cTrie outM (some nv) hWfC.1, fun k w hk => ?_⟩
          rw [hTF_get_set] at hk
          by_cases hkm : k = outM
          · rw [if_pos hkm] at hk
            injection hk with hk_eq; subst hk_eq
            exact ⟨hWfNv, hznv⟩
          · rw [if_neg hkm] at hk
            exact hWfC.2 k w hk
        · simp only [↓reduceIte]
          refine ⟨hTF_can_set cTrie outM none hWfC.1, fun k w hk => ?_⟩
          rw [hTF_get_set] at hk
          by_cases hkm : k = outM
          · rw [if_pos hkm] at hk; cases hk
          · rw [if_neg hkm] at hk; exact hWfC.2 k w hk

      have hEvalC' : ∀ m' : ℕ,
          khFracToRat ((khTrieGet cTrie' m').getD khFracZero) =
            khFracToRat ((khTrieGet cTrie m').getD khFracZero) +
              if m' = outM then khFracToRat val else 0 := by
        intro m'
        dsimp only [cTrie']
        by_cases hm : m' = outM
        · subst hm
          cases hznv : khFracIsZero nv
          · rw [if_neg Bool.false_ne_true, hTF_get_set, if_pos rfl, if_pos rfl]
            exact hRatNv
          · rw [if_pos rfl, hTF_get_set, if_pos rfl, if_pos rfl]
            change khFracToRat khFracZero = khFracToRat cur + khFracToRat val
            rw [hTF_rat0, ← hRatNv]
            exact ((hTF_isZero nv hWfNv).mp hznv).symm
        · cases hznv : khFracIsZero nv <;> simp [hTF_get_set, hm]

      have hCanR' : IsCanonicalTrie rTrie' :=
        hTF_can_set rTrie nt _ hCanR

      have hGetR'_getD : ∀ nt' : ℕ,
          (khTrieGet rTrie' nt').getD .empty =
            if nt' = nt then cTrie' else (khTrieGet rTrie nt').getD .empty := by
        intro nt'
        dsimp only [rTrie']
        rw [hTF_get_set]
        by_cases h : nt' = nt
        · subst h
          simp only [↓reduceIte]
          cases hemp : khTrieIsEmpty cTrie'
          · rfl
          · have hc_emp : cTrie' = .empty := (hTF_isEmp_iff cTrie' hWfC'.1).mp hemp
            simp [hc_emp]
        · simp [h]

      have hSubR' : ∀ nt0 cTr, khTrieGet rTrie' nt0 = some cTr →
          nt0 < lenOf (nh + 1) ∧ IsWfFracTrie cTr := by
        intro nt0 cTr hg
        dsimp only [rTrie'] at hg
        rw [hTF_get_set] at hg
        by_cases h_eq : nt0 = nt
        · subst h_eq
          rw [if_pos rfl] at hg
          cases hemp : khTrieIsEmpty cTrie'
          · rw [hemp, if_neg Bool.false_ne_true] at hg
            injection hg with hg_eq; subst hg_eq
            exact ⟨hnt, hWfC'⟩
          · rw [hemp, if_pos rfl] at hg; cases hg
        · rw [if_neg h_eq] at hg
          exact hSubR nt0 cTr hg

      have hCanD' : IsCanonicalTrie dTrie' :=
        hTF_can_set dTrie ns _ hCanD

      have hGetD'_getD : ∀ ns' : ℕ,
          (khTrieGet dTrie' ns').getD .empty =
            if ns' = ns then rTrie' else (khTrieGet dTrie ns').getD .empty := by
        intro ns'
        dsimp only [dTrie']
        rw [hTF_get_set]
        by_cases h : ns' = ns
        · subst h
          simp only [↓reduceIte]
          cases hemp : khTrieIsEmpty rTrie'
          · rfl
          · have hr_emp : rTrie' = .empty := (hTF_isEmp_iff rTrie' hCanR').mp hemp
            simp [hr_emp]
        · simp [h]

      have hSubD' : ∀ ns0 rTr, khTrieGet dTrie' ns0 = some rTr →
          ns0 < lenOf nh ∧ IsCanonicalTrie rTr ∧
          ∀ nt0 cTr, khTrieGet rTr nt0 = some cTr → nt0 < lenOf (nh + 1) ∧ IsWfFracTrie cTr := by
        intro ns0 rTr hg
        dsimp only [dTrie'] at hg
        rw [hTF_get_set] at hg
        by_cases h_eq : ns0 = ns
        · subst h_eq
          rw [if_pos rfl] at hg
          cases hemp : khTrieIsEmpty rTrie'
          · rw [hemp, if_neg Bool.false_ne_true] at hg
            injection hg with hg_eq; subst hg_eq
            exact ⟨hns, hCanR', hSubR'⟩
          · rw [hemp, if_pos rfl] at hg; cases hg
        · rw [if_neg h_eq] at hg
          exact hSubD ns0 rTr hg

      have hGetAcc' : ∀ nh' : ℤ,
          getDTrie acc' nh' = if nh' = nh then dTrie' else getDTrie acc nh' := by
        intro nh'
        dsimp only [getDTrie, khmsGetDTrie, acc']
        by_cases h : nh' = nh
        · subst h
          have heq : khIntEq nh' nh' = true := (hTF_intEq nh' nh').mpr rfl
          simp [heq]
        · have hne : khIntEq nh nh' = false := (h_intEq_f nh nh').mpr (Ne.symm h)
          simp only [List.find?_cons, hne, h, ↓reduceIte]
          rw [h_find_filter acc (fun p => khIntEq p.1 nh') (fun p => !khIntEq p.1 nh)]
          intro p _ hp
          have hp_eq : p.1 = nh' := (hTF_intEq p.1 nh').mp hp
          have hp_ne : khIntEq p.1 nh = false := (h_intEq_f p.1 nh).mpr (hp_eq ▸ h)
          simp [hp_ne]

      refine ⟨?_, ?_⟩
      · intro nh'
        change IsCanonicalTrie (getDTrie acc' nh') ∧
          ∀ ns0 rTr, khTrieGet (getDTrie acc' nh') ns0 = some rTr → _
        rw [hGetAcc' nh']
        by_cases h_eq : nh' = nh
        · subst h_eq; rw [if_pos rfl]; exact ⟨hCanD', hSubD'⟩
        · rw [if_neg h_eq]; exact hWf nh'
      · intro nh' ns' nt' m'
        dsimp only [evalAcc]
        change khFracToRat ((khTrieGet ((khTrieGet ((khTrieGet (getDTrie acc' nh') ns').getD .empty) nt').getD .empty) m').getD khFracZero) = _
        rw [hGetAcc' nh']
        by_cases h1_eq : nh' = nh
        · subst h1_eq
          rw [if_pos rfl, hGetD'_getD]
          by_cases h2_eq : ns' = ns
          · subst h2_eq
            rw [if_pos rfl, hGetR'_getD]
            by_cases h3_eq : nt' = nt
            · subst h3_eq
              rw [if_pos rfl, hEvalC']
              by_cases hm' : m' = outM
              · subst hm'
                rw [if_pos rfl, if_pos ⟨rfl, rfl, rfl, rfl⟩]
              · rw [if_neg hm', if_neg (fun h => hm' h.2.2.2)]
            · have hn : ¬(nh' = nh' ∧ ns' = ns' ∧ nt' = nt ∧ m' = outM) :=
                fun h => h3_eq h.2.2.1
              rw [if_neg h3_eq, if_neg hn, add_zero]
          · have hn : ¬(nh' = nh' ∧ ns' = ns ∧ nt' = nt ∧ m' = outM) :=
              fun h => h2_eq h.2.1
            rw [if_neg h2_eq, if_neg hn, add_zero]
        · have hn : ¬(nh' = nh ∧ ns' = ns ∧ nt' = nt ∧ m' = outM) :=
            fun h => h1_eq h.1
          rw [if_neg h1_eq, if_neg hn, add_zero]
    · 
      simp only [↓reduceIte]
      have h0_val : khFracToRat val = 0 := (hTF_isZero val hWfVal).mp hzVal
      refine ⟨hWf, fun nh' ns' nt' m' => ?_⟩
      rw [h0_val, ite_self, add_zero]

  
  
  
  have h_quads_fold : ∀ (h0_s h1_s nh0 : ℤ) (idx0 idx1 : ℕ) (res0 res1 : Bool)
      (scale : KhFrac) (quads : List (ℕ × ℕ × ℕ × ℕ))
      (acc0 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))),
      WfAcc acc0 →
      IsWfFrac scale →
      nh0 = h0_s + (if res0 then h1 else h0) →
      nh0 + 1 = h1_s + (if res1 then h1 else h0) →
      idx0 < (khGetObjs T h0_s).length →
      idx1 < (khGetObjs T h1_s).length →
      (∀ qd ∈ quads,
        qd.1 < (1 <<< (khSmoothCrossing B ((khGetObjs T h0_s).getD idx0 ([], 0)).1 c res0).loops.length) ∧
        qd.2.1 < (1 <<< (khSmoothCrossing B ((khGetObjs T h1_s).getD idx1 ([], 0)).1 c res1).loops.length)) →
      let accEnd := quads.foldl (fun accQ (b0, b1, outM, wt) =>
        match findNewIdx h0_s idx0 res0 b0, findNewIdx h1_s idx1 res1 b1 with
        | some ns, some nt =>
            addSingleEdge accQ nh0 ns nt outM (khFracMul scale (true, wt, 1))
        | _, _ => accQ) acc0
      WfAcc accEnd ∧
      ∀ (nh : ℤ), ∀ u < lenOf nh, ∀ v < lenOf (nh + 1), ∀ m : ℕ,
        let du := (khauDegDescs B c T nh).getD u (false, 0, 0)
        let dv := (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0)
        evalAcc accEnd nh u v m = evalAcc acc0 nh u v m +
          if nh = nh0 ∧ du.1 = res0 ∧ du.2.1 = idx0 ∧ dv.1 = res1 ∧ dv.2.1 = idx1 then
            khFracToRat scale *
              (((quads.filter (fun qd =>
                Nat.beq qd.1 du.2.2 && Nat.beq qd.2.1 dv.2.2 && Nat.beq qd.2.2.1 m)).map
                (fun qd => (qd.2.2.2 : ℚ))).sum)
          else 0 := by
    intro h0_s h1_s nh0 idx0 idx1 res0 res1 scale quads acc0
      hWf0 hWfScale hnh0 hnh1 hidx0 hidx1 hqds
    induction quads generalizing acc0 with
    | nil =>
        refine ⟨hWf0, fun nh u _ v _ m => ?_⟩
        simp only [List.foldl_nil, List.filter_nil, List.map_nil, List.sum_nil,
          mul_zero, ite_self, add_zero]
    | cons qd rest ih =>
        rcases qd with ⟨b0, b1, outM, wt⟩
        obtain ⟨hb0, hb1⟩ := hqds (b0, b1, outM, wt) List.mem_cons_self
        have hqds_rest : ∀ q' ∈ rest, _ := fun q' hq' => hqds q' (List.mem_cons_of_mem _ hq')
        obtain ⟨ns, hns_lt, hns_find, hns_desc⟩ := h_findNewIdx_spec h0_s idx0 res0 b0 hidx0 hb0
        obtain ⟨nt, hnt_lt, hnt_find, hnt_desc⟩ := h_findNewIdx_spec h1_s idx1 res1 b1 hidx1 hb1
        rw [← hnh0] at hns_lt hns_desc
        rw [← hnh1] at hnt_lt hnt_desc
        obtain ⟨hWfMul, hRatMul⟩ := hTF_mul scale (true, wt, 1) hWfScale (hTF_wfNat true wt)
        rw [hTF_ratNat wt] at hRatMul
        obtain ⟨hWf1, hEval1⟩ := h_addSingleEdge_spec acc0 nh0 ns nt outM
          (khFracMul scale (true, wt, 1)) hWf0 hWfMul hns_lt hnt_lt
        dsimp only [List.foldl_cons]
        rw [hns_find, hnt_find]
        dsimp only
        obtain ⟨hWfEnd, hEvalRest⟩ := ih _ hWf1 hqds_rest
        refine ⟨hWfEnd, fun nh u hu v hv m => ?_⟩
        refine Eq.trans (hEvalRest nh u hu v hv m) ?_
        rw [hEval1 nh u v m, hRatMul]
        rcases hdu : (khauDegDescs B c T nh).getD u (false, 0, 0) with ⟨res_u, idx_u, b_u⟩
        rcases hdv : (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0) with ⟨res_v, idx_v, b_v⟩
        dsimp only
        by_cases h_match : nh = nh0 ∧ res_u = res0 ∧ idx_u = idx0 ∧ res_v = res1 ∧ idx_v = idx1
        · rw [if_pos h_match, if_pos h_match]
          rcases h_match with ⟨h_nh, h_ru, h_iu, h_rv, h_iv⟩
          have hu_iff : u = ns ↔ b0 = b_u := by
            constructor
            · intro hun; subst hun
              rw [← h_nh] at hns_desc
              rw [hns_desc] at hdu
              exact (Prod.mk.inj (Prod.mk.inj hdu).2).2
            · intro hb; subst hb
              rw [← h_nh] at hns_lt hns_desc
              apply h_nodup_getD_inj _ (false, 0, 0) (h_degDescs_nodup nh) u hu ns hns_lt
              rw [hdu, hns_desc, h_ru, h_iu]
          have hv_iff : v = nt ↔ b1 = b_v := by
            constructor
            · intro hvn; subst hvn
              rw [← h_nh] at hnt_desc
              rw [hnt_desc] at hdv
              exact (Prod.mk.inj (Prod.mk.inj hdv).2).2
            · intro hb; subst hb
              rw [← h_nh] at hnt_lt hnt_desc
              apply h_nodup_getD_inj _ (false, 0, 0) (h_degDescs_nodup (nh + 1)) v hv nt hnt_lt
              rw [hdv, hnt_desc, h_rv, h_iv]
          rw [List.filter_cons]
          by_cases hbm : b0 = b_u ∧ b1 = b_v ∧ m = outM
          · have hstep_t : nh = nh0 ∧ u = ns ∧ v = nt ∧ m = outM :=
              ⟨h_nh, hu_iff.mpr hbm.1, hv_iff.mpr hbm.2.1, hbm.2.2⟩
            have hfilt_t : (Nat.beq b0 b_u && Nat.beq b1 b_v && Nat.beq outM m) = true := by
              rcases hbm with ⟨rfl, rfl, rfl⟩
              simp
            rw [if_pos hstep_t, hfilt_t]
            simp only [↓reduceIte, List.map_cons, List.sum_cons]
            ring
          · have hstep_f : ¬(nh = nh0 ∧ u = ns ∧ v = nt ∧ m = outM) :=
              fun ⟨_, h1, h2, h3⟩ => hbm ⟨hu_iff.mp h1, hv_iff.mp h2, h3⟩
            have hfilt_f : (Nat.beq b0 b_u && Nat.beq b1 b_v && Nat.beq outM m) = false := by
              rw [Bool.eq_false_iff, Ne]
              intro htrue
              have h12 := (Bool.and_eq_true _ _).mp htrue
              have h1 := (Bool.and_eq_true _ _).mp h12.1
              exact hbm ⟨(h_nbeq_t _ _).mp h1.1, (h_nbeq_t _ _).mp h1.2,
                ((h_nbeq_t _ _).mp h12.2).symm⟩
            rw [if_neg hstep_f, hfilt_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            ring
        · have hnot_step : ¬(nh = nh0 ∧ u = ns ∧ v = nt ∧ m = outM) := by
            rintro ⟨rfl, rfl, rfl, _⟩
            rw [hns_desc] at hdu
            rw [hnt_desc] at hdv
            injection hdu with hr1 hp1
            injection hp1 with hi1 _
            injection hdv with hr2 hp2
            injection hp2 with hi2 _
            exact h_match ⟨rfl, hr1.symm, hi1.symm, hr2.symm, hi2.symm⟩
          rw [if_neg h_match, if_neg h_match, if_neg hnot_step]
          ring

  
  have h_range_ite_sum : ∀ (N k : ℕ) (val : ℚ), k < N →
      ((List.range N).map (fun mF => if mF = k then val else 0)).sum = val := by
    intro N
    induction N with
    | zero => intro k _ hk; omega
    | succ N ih =>
        intro k val hk
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases hkN : k = N
        · subst hkN
          have h0 : ((List.range k).map (fun mF => if mF = k then val else 0)).sum = 0 := by
            apply List.sum_eq_zero
            intro x hx
            rw [List.mem_map] at hx
            rcases hx with ⟨mF, hmF, rfl⟩
            have hm_lt : mF < k := List.mem_range.mp hmF
            simp [Nat.ne_of_lt hm_lt]
          simp [h0]
        · have hk_lt : k < N := by omega
          have hN_ne : N ≠ k := Ne.symm hkN
          simp [hN_ne, ih k val hk_lt]

  
  have h_evalCobLc_mem : ∀ (lc : KhCobLinComb) (p : ℕ × KhFrac),
      (lc.map Prod.fst).Nodup → p ∈ lc → evalCobLc lc p.1 = khFracToRat p.2 := by
    intro lc
    induction lc with
    | nil => intro p _ hp; cases hp
    | cons a rest ih =>
        intro p hnd hp
        rw [List.map_cons, List.nodup_cons] at hnd
        unfold evalCobLc
        rw [List.filter_cons]
        rcases List.mem_cons.mp hp with rfl | hp_rest
        · simp only [Nat.beq_refl, ↓reduceIte, List.map_cons, List.sum_cons]
          have h_rest_emp : rest.filter (fun q => Nat.beq q.1 p.1) = [] := by
            rw [List.filter_eq_nil_iff]
            intro q hq hbeq
            have hqp : q.1 = p.1 := (h_nbeq_t _ _).mp hbeq
            exact hnd.1 (hqp ▸ List.mem_map_of_mem hq)
          rw [h_rest_emp]
          simp
        · have hne : a.1 ≠ p.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hp_rest)
          have hbeq_f : Nat.beq a.1 p.1 = false := (h_nbeq_f _ _).mpr hne
          simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte]
          exact ih p hnd.2 hp_rest

  
  have h_lc_sum_eq_range : ∀ (N : ℕ) (W : ℕ → ℚ) (lc : KhCobLinComb),
      (∀ p ∈ lc, p.1 < N) →
      (lc.map (fun p => khFracToRat p.2 * W p.1)).sum =
        ((List.range N).map (fun mF => evalCobLc lc mF * W mF)).sum := by
    intro N W lc
    induction lc with
    | nil =>
        intro _
        unfold evalCobLc
        simp
    | cons a rest ih =>
        intro hbound
        have ha_lt : a.1 < N := hbound a List.mem_cons_self
        have hrest_b : ∀ p ∈ rest, p.1 < N :=
          fun p hp => hbound p (List.mem_cons_of_mem a hp)
        have h_eval_cons : ∀ mF : ℕ,
            evalCobLc (a :: rest) mF * W mF =
              (if mF = a.1 then khFracToRat a.2 * W a.1 else 0) +
                evalCobLc rest mF * W mF := by
          intro mF
          unfold evalCobLc
          rw [List.filter_cons]
          by_cases hm : mF = a.1
          · subst hm
            simp only [Nat.beq_refl, ↓reduceIte, List.map_cons, List.sum_cons]
            ring
          · have hbeq_f : Nat.beq a.1 mF = false := (h_nbeq_f _ _).mpr (Ne.symm hm)
            simp [hm, hbeq_f]
        have h_map_eq : (List.range N).map (fun mF => evalCobLc (a :: rest) mF * W mF) =
            (List.range N).map (fun mF =>
              (if mF = a.1 then khFracToRat a.2 * W a.1 else 0) + evalCobLc rest mF * W mF) :=
          List.map_congr_left (fun mF _ => h_eval_cons mF)
        rw [h_map_eq, List.sum_map_add, h_range_ite_sum N a.1 (khFracToRat a.2 * W a.1) ha_lt,
          ← ih hrest_b]
        simp

  
  let WfHdCache (hdC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)))))) : Prop :=
    ∀ m0 m1 rK mF qds, khTrieGet4 hdC m0 m1 rK mF = some qds →
      let res := Nat.beq rK 1
      let M0 := allMatchings.getD m0 []
      let M1 := allMatchings.getD m1 []
      let sm0 := getSm m0 res
      let sm1 := getSm m1 res
      qds = khHorizDeloopAllBits bPrev (khCyclesOfMatchings M0 M1)
        (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 mF res res

  have h_resKey_beq : ∀ res : Bool, Nat.beq (if res then 1 else 0) 1 = res := by
    intro res; cases res <;> rfl

  have h_diff1_lc_fold : ∀ (d : KhTangleDeg), d ∈ T.degs →
      ∀ (sIdx tIdx : ℕ) (lcFull : KhCobLinComb),
        ((sIdx, tIdx), lcFull) ∈ d.diff →
      ∀ (res : Bool) (dh : ℤ), dh = (if res then h1 else h0) →
      ∀ (lc : KhCobLinComb), (∀ p ∈ lc, p ∈ lcFull) →
      ∀ (acc0 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
        (hdC0 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)))))),
      WfAcc acc0 → WfHdCache hdC0 →
      let h := d.h
      let mid0 := getObjMid h sIdx
      let mid1 := getObjMid (h + 1) tIdx
      let M0 := allMatchings.getD mid0 []
      let M1 := allMatchings.getD mid1 []
      let nh0 := h + dh
      let resKey := if res then 1 else 0
      let sm0 := getSm mid0 res
      let sm1 := getSm mid1 res
      let stEnd := lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
        let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 resKey mF with
          | some qds => (qds, hdC4)
          | none =>
              let c01 := khCyclesOfMatchings M0 M1
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
              (qds, khTrieSet4 hdC4 mid0 mid1 resKey mF (some qds))
        let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
          match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
          | some ns, some nt =>
              addSingleEdge accQ nh0 ns nt outM (khFracMul coeff (true, wt, 1))
          | _, _ => accQ) acc4
        (acc5, hdC5)) (acc0, hdC0)
      WfAcc stEnd.1 ∧ WfHdCache stEnd.2 ∧
      ∀ (nh : ℤ), ∀ u < lenOf nh, ∀ v < lenOf (nh + 1), ∀ m : ℕ,
        let du := (khauDegDescs B c T nh).getD u (false, 0, 0)
        let dv := (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0)
        let M0_t := ((khGetObjs T h).getD sIdx ([], 0)).1
        let M1_t := ((khGetObjs T (h + 1)).getD tIdx ([], 0)).1
        let sm0_t := khSmoothCrossing B M0_t c res
        let sm1_t := khSmoothCrossing B M1_t c res
        let c01_t := khCyclesOfMatchings M0_t M1_t
        let cOut_t := khCyclesOfMatchings sm0_t.mNew sm1_t.mNew
        let W (mF : ℕ) : ℚ :=
          (((khHorizDeloopAllBits B c01_t cOut_t sm0_t sm1_t mF res res).filter (fun qd =>
            Nat.beq qd.1 du.2.2 && Nat.beq qd.2.1 dv.2.2 && Nat.beq qd.2.2.1 m)).map
            (fun qd => (qd.2.2.2 : ℚ))).sum
        evalAcc stEnd.1 nh u v m = evalAcc acc0 nh u v m +
          if nh = nh0 ∧ du.1 = res ∧ du.2.1 = sIdx ∧ dv.1 = res ∧ dv.2.1 = tIdx then
            (lc.map (fun p => khFracToRat p.2 * W p.1)).sum
          else 0 := by
    intro d hd sIdx tIdx lcFull he_mem res dh hdh_eq lc hlc_sub
    have he_diff : ((sIdx, tIdx), lcFull) ∈ khGetDiff T d.h := by
      rw [h_T_diff_mem d hd]; exact he_mem
    obtain ⟨hs_lt, ht_lt, _, hlc_nd, hlc_wf, hlc_deg0⟩ := (hDiffT d.h).2.1 _ he_diff
    dsimp only at hs_lt ht_lt hlc_nd hlc_wf hlc_deg0
    have hM0_bip : IsBipartiteMatching B col ((khGetObjs T d.h).getD sIdx ([], 0)).1 :=
      hObjsT d.h _ (h_getD_mem _ sIdx ([], 0) hs_lt)
    have hM1_bip : IsBipartiteMatching B col ((khGetObjs T (d.h + 1)).getD tIdx ([], 0)).1 :=
      hObjsT (d.h + 1) _ (h_getD_mem _ tIdx ([], 0) ht_lt)
    obtain ⟨hmid0_M, hmid0_sm⟩ := h_mid_spec d.h sIdx hs_lt
    obtain ⟨hmid1_M, hmid1_sm⟩ := h_mid_spec (d.h + 1) tIdx ht_lt
    induction lc with
    | nil =>
        intro acc0 hdC0 hWf0 hCache0
        refine ⟨hWf0, hCache0, fun nh u _ v _ m => ?_⟩
        simp only [List.foldl_nil, List.map_nil, List.sum_nil, ite_self, add_zero]
    | cons mv rest ih =>
        rcases mv with ⟨mF, coeff⟩
        intro acc0 hdC0 hWf0 hCache0
        have hmv_full : (mF, coeff) ∈ lcFull := hlc_sub (mF, coeff) List.mem_cons_self
        have hrest_sub : ∀ p ∈ rest, p ∈ lcFull :=
          fun p hp => hlc_sub p (List.mem_cons_of_mem _ hp)
        obtain ⟨hWfCoeff, hNzCoeff⟩ := hlc_wf (mF, coeff) hmv_full
        have hEvalNz : evalCobLc lcFull mF ≠ 0 := by
          rw [h_evalCobLc_mem lcFull (mF, coeff) hlc_nd hmv_full]
          intro h0_rat
          rw [(hTF_isZero coeff hWfCoeff).mpr h0_rat] at hNzCoeff
          cases hNzCoeff
        have hmF_lt : mF < (1 <<< (khCyclesOfMatchings
            ((khGetObjs T d.h).getD sIdx ([], 0)).1
            ((khGetObjs T (d.h + 1)).getD tIdx ([], 0)).1).length) :=
          (hlc_deg0 mF hEvalNz).1
        let mid0 := getObjMid d.h sIdx
        let mid1 := getObjMid (d.h + 1) tIdx
        let resKey := if res then 1 else 0
        let sm0_t := khSmoothCrossing B ((khGetObjs T d.h).getD sIdx ([], 0)).1 c res
        let sm1_t := khSmoothCrossing B ((khGetObjs T (d.h + 1)).getD tIdx ([], 0)).1 c res
        let c01_t := khCyclesOfMatchings ((khGetObjs T d.h).getD sIdx ([], 0)).1
          ((khGetObjs T (d.h + 1)).getD tIdx ([], 0)).1
        let cOut_t := khCyclesOfMatchings sm0_t.mNew sm1_t.mNew
        let qds_true := khHorizDeloopAllBits B c01_t cOut_t sm0_t sm1_t mF res res
        have h_cache_step :
            let (quads, hdC1) := match khTrieGet4 hdC0 mid0 mid1 resKey mF with
              | some qds => (qds, hdC0)
              | none =>
                  let M0 := allMatchings.getD mid0 []
                  let M1 := allMatchings.getD mid1 []
                  let sm0 := getSm mid0 res
                  let sm1 := getSm mid1 res
                  let c01 := khCyclesOfMatchings M0 M1
                  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                  let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
                  (qds, khTrieSet4 hdC0 mid0 mid1 resKey mF (some qds))
            quads = qds_true ∧ WfHdCache hdC1 := by
          cases hg : khTrieGet4 hdC0 mid0 mid1 resKey mF with
          | some qds =>
              dsimp only
              have hq := hCache0 mid0 mid1 resKey mF qds hg
              dsimp only [resKey] at hq
              rw [h_resKey_beq res, hmid0_M, hmid1_M, hmid0_sm res, hmid1_sm res] at hq
              dsimp only [bPrev] at hq
              rw [hFrT] at hq
              exact ⟨hq, hCache0⟩
          | none =>
              dsimp only
              refine ⟨?_, ?_⟩
              · dsimp only [bPrev, qds_true, c01_t, cOut_t, sm0_t, sm1_t]
                rw [hFrT, hmid0_M, hmid1_M, hmid0_sm res, hmid1_sm res]
              · intro k0 k1 k2 k3 q' hk
                rw [hTF_get4_set4] at hk
                split_ifs at hk with h_eq
                · rcases h_eq with ⟨rfl, rfl, rfl, rfl⟩
                  injection hk with hk_eq; subst hk_eq
                  dsimp only [resKey]
                  rw [h_resKey_beq res]
                · exact hCache0 k0 k1 k2 k3 q' hk
        let cachePair := match khTrieGet4 hdC0 mid0 mid1 resKey mF with
          | some qds => (qds, hdC0)
          | none =>
              let M0 := allMatchings.getD mid0 []
              let M1 := allMatchings.getD mid1 []
              let sm0 := getSm mid0 res
              let sm1 := getSm mid1 res
              let c01 := khCyclesOfMatchings M0 M1
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
              (qds, khTrieSet4 hdC0 mid0 mid1 resKey mF (some qds))
        have hqds_eq : cachePair.1 = qds_true := h_cache_step.1
        have hCache1 : WfHdCache cachePair.2 := h_cache_step.2
        have hqds_bounds : ∀ qd ∈ cachePair.1,
            qd.1 < (1 <<< sm0_t.loops.length) ∧ qd.2.1 < (1 <<< sm1_t.loops.length) := by
          rw [hqds_eq]
          intro qd hqd
          have hd4 := hCob_deloopH _ _ res mF qd hM0_bip hM1_bip hmF_lt hqd
          exact ⟨hd4.1, hd4.2.1⟩
        have h_nh1 : (d.h + dh) + 1 = (d.h + 1) + (if res then h1 else h0) := by omega
        obtain ⟨hWf1, hEval1⟩ := h_quads_fold d.h (d.h + 1) (d.h + dh) sIdx tIdx res res
          coeff cachePair.1 acc0 hWf0 hWfCoeff (congrArg (d.h + ·) hdh_eq) h_nh1 hs_lt ht_lt hqds_bounds
        obtain ⟨hWfEnd, hCacheEnd, hEvalRest⟩ := ih hrest_sub _ cachePair.2 hWf1 hCache1
        refine ⟨hWfEnd, hCacheEnd, fun nh u hu v hv m => ?_⟩
        refine Eq.trans (hEvalRest nh u hu v hv m) ?_
        rw [hEval1 nh u hu v hv m, hqds_eq]
        rcases hdu : (khauDegDescs B c T nh).getD u (false, 0, 0) with ⟨res_u, idx_u, b_u⟩
        rcases hdv : (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0) with ⟨res_v, idx_v, b_v⟩
        dsimp only
        by_cases hm_cond : nh = d.h + dh ∧ res_u = res ∧ idx_u = sIdx ∧ res_v = res ∧ idx_v = tIdx
        · rw [if_pos hm_cond, if_pos hm_cond, if_pos hm_cond]
          simp only [List.map_cons, List.sum_cons]
          ring
        · rw [if_neg hm_cond, if_neg hm_cond, if_neg hm_cond]
          ring

  
  have h_horizAttach_zero : ∀ (res : Bool) (M0 M1 : KhMatching) (b0 b1 outM : ℕ),
      horizAttachMap B c res M0 M1 (fun _ => 0) b0 b1 outM = 0 := by
    intro res M0 M1 b0 b1 outM
    unfold horizAttachMap
    simp

  have h_diff1_edges_fold : ∀ (d : KhTangleDeg), d ∈ T.degs →
      ∀ (es : List ((ℕ × ℕ) × KhCobLinComb)),
      (es.map Prod.fst).Nodup →
      (∀ e ∈ es, e ∈ d.diff) →
      ∀ (acc0 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
        (hdC0 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)))))),
      WfAcc acc0 → WfHdCache hdC0 →
      let h := d.h
      let stEnd := es.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
        let mid0 := getObjMid h sIdx
        let mid1 := getObjMid (h + 1) tIdx
        let M0 := allMatchings.getD mid0 []
        let M1 := allMatchings.getD mid1 []
        [(false, h0), (true, h1)].foldl (fun (acc3, hdC3) (res, dh) =>
          let nh0 := h + dh
          let resKey := if res then 1 else 0
          let sm0 := getSm mid0 res
          let sm1 := getSm mid1 res
          lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
            let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 resKey mF with
              | some qds => (qds, hdC4)
              | none =>
                  let c01 := khCyclesOfMatchings M0 M1
                  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                  let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
                  (qds, khTrieSet4 hdC4 mid0 mid1 resKey mF (some qds))
            let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
              match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
              | some ns, some nt =>
                  addSingleEdge accQ nh0 ns nt outM (khFracMul coeff (true, wt, 1))
              | _, _ => accQ) acc4
            (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) (acc0, hdC0)
      WfAcc stEnd.1 ∧ WfHdCache stEnd.2 ∧
      ∀ (nh : ℤ), ∀ u < lenOf nh, ∀ v < lenOf (nh + 1), ∀ m : ℕ,
        let du := (khauDegDescs B c T nh).getD u (false, 0, 0)
        let dv := (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0)
        let entryF : ℕ → ℚ := match es.find? (fun e => Nat.beq e.1.1 du.2.1 && Nat.beq e.1.2 dv.2.1) with
          | some (_, lc) => evalCobLc lc
          | none => fun _ => 0
        let M0_u := ((khGetObjs T h).getD du.2.1 ([], 0)).1
        let M1_v := ((khGetObjs T (h + 1)).getD dv.2.1 ([], 0)).1
        evalAcc stEnd.1 nh u v m = evalAcc acc0 nh u v m +
          (if nh = h + h0 ∧ du.1 = false ∧ dv.1 = false then
            horizAttachMap B c false M0_u M1_v entryF du.2.2 dv.2.2 m else 0) +
          (if nh = h + h1 ∧ du.1 = true ∧ dv.1 = true then
            horizAttachMap B c true M0_u M1_v entryF du.2.2 dv.2.2 m else 0) := by
    intro d hd es
    induction es with
    | nil =>
        intro _ _ acc0 hdC0 hWf0 hCache0
        refine ⟨hWf0, hCache0, fun nh u _ v _ m => ?_⟩
        dsimp only [List.foldl_nil, List.find?]
        rw [h_horizAttach_zero, h_horizAttach_zero, ite_self, ite_self, add_zero, add_zero]
    | cons e rest ih =>
        rcases e with ⟨⟨sIdx, tIdx⟩, lc⟩
        intro hnd he_sub acc0 hdC0 hWf0 hCache0
        rw [List.map_cons, List.nodup_cons] at hnd
        have he_in : ((sIdx, tIdx), lc) ∈ d.diff := he_sub _ List.mem_cons_self
        have hrest_sub : ∀ e' ∈ rest, e' ∈ d.diff :=
          fun e' he' => he_sub e' (List.mem_cons_of_mem _ he')
        have he_diff : ((sIdx, tIdx), lc) ∈ khGetDiff T d.h := by
          rw [h_T_diff_mem d hd]; exact he_in
        obtain ⟨hs_lt, ht_lt, _, hlc_nd, hlc_wf, hlc_deg0⟩ := (hDiffT d.h).2.1 _ he_diff
        have hlc_bound : ∀ p ∈ lc, p.1 < (1 <<< (khCyclesOfMatchings
            ((khGetObjs T d.h).getD sIdx ([], 0)).1
            ((khGetObjs T (d.h + 1)).getD tIdx ([], 0)).1).length) := by
          intro p hp
          obtain ⟨hWfP, hNzP⟩ := hlc_wf p hp
          have hEvalNz : evalCobLc lc p.1 ≠ 0 := by
            rw [h_evalCobLc_mem lc p hlc_nd hp]
            intro h0_r
            rw [(hTF_isZero p.2 hWfP).mpr h0_r] at hNzP
            cases hNzP
          exact (hlc_deg0 p.1 hEvalNz).1
        obtain ⟨hWfF, hCacheF, hEvalF⟩ := h_diff1_lc_fold d hd sIdx tIdx lc he_in
          false h0 rfl lc (fun p hp => hp) acc0 hdC0 hWf0 hCache0
        obtain ⟨hWfT, hCacheT, hEvalT⟩ := h_diff1_lc_fold d hd sIdx tIdx lc he_in
          true h1 rfl lc (fun p hp => hp) _ _ hWfF hCacheF
        obtain ⟨hWfEnd, hCacheEnd, hEvalRest⟩ := ih hnd.2 hrest_sub _ _ hWfT hCacheT
        refine ⟨hWfEnd, hCacheEnd, fun nh u hu v hv m => ?_⟩
        refine Eq.trans (hEvalRest nh u hu v hv m) ?_
        rw [hEvalT nh u hu v hv m, hEvalF nh u hu v hv m]
        rcases hdu : (khauDegDescs B c T nh).getD u (false, 0, 0) with ⟨res_u, idx_u, b_u⟩
        rcases hdv : (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0) with ⟨res_v, idx_v, b_v⟩
        dsimp only [List.find?]
        by_cases hij : idx_u = sIdx ∧ idx_v = tIdx
        · rcases hij with ⟨rfl, rfl⟩
          have h_rest_none : rest.find? (fun e' => Nat.beq e'.1.1 idx_u && Nat.beq e'.1.2 idx_v) = none := by
            rw [List.find?_eq_none]
            intro e' he' htrue
            have hand := (Bool.and_eq_true _ _).mp htrue
            have hfst : e'.1 = (idx_u, idx_v) := Prod.ext
              ((h_nbeq_t _ _).mp hand.1) ((h_nbeq_t _ _).mp hand.2)
            exact hnd.1 (List.mem_map.mpr ⟨e', he', hfst⟩)
          have hiffF : (nh = d.h + h0 ∧ res_u = false ∧ idx_u = idx_u ∧ res_v = false ∧ idx_v = idx_v) ↔
              (nh = d.h + h0 ∧ res_u = false ∧ res_v = false) := by simp
          have hiffT : (nh = d.h + h1 ∧ res_u = true ∧ idx_u = idx_u ∧ res_v = true ∧ idx_v = idx_v) ↔
              (nh = d.h + h1 ∧ res_u = true ∧ res_v = true) := by simp
          let M0_u := ((khGetObjs T d.h).getD idx_u ([], 0)).1
          let M1_v := ((khGetObjs T (d.h + 1)).getD idx_v ([], 0)).1
          have hW_F := h_lc_sum_eq_range (1 <<< (khCyclesOfMatchings M0_u M1_v).length)
            (fun mF => (((khHorizDeloopAllBits B (khCyclesOfMatchings M0_u M1_v)
              (khCyclesOfMatchings (khSmoothCrossing B M0_u c false).mNew
                (khSmoothCrossing B M1_v c false).mNew)
              (khSmoothCrossing B M0_u c false) (khSmoothCrossing B M1_v c false)
              mF false false).filter (fun qd =>
                Nat.beq qd.1 b_u && Nat.beq qd.2.1 b_v && Nat.beq qd.2.2.1 m)).map
              (fun qd => (qd.2.2.2 : ℚ))).sum) lc hlc_bound
          have hW_T := h_lc_sum_eq_range (1 <<< (khCyclesOfMatchings M0_u M1_v).length)
            (fun mF => (((khHorizDeloopAllBits B (khCyclesOfMatchings M0_u M1_v)
              (khCyclesOfMatchings (khSmoothCrossing B M0_u c true).mNew
                (khSmoothCrossing B M1_v c true).mNew)
              (khSmoothCrossing B M0_u c true) (khSmoothCrossing B M1_v c true)
              mF true true).filter (fun qd =>
                Nat.beq qd.1 b_u && Nat.beq qd.2.1 b_v && Nat.beq qd.2.2.1 m)).map
              (fun qd => (qd.2.2.2 : ℚ))).sum) lc hlc_bound
          dsimp only [M0_u, M1_v] at hW_F hW_T
          rw [h_rest_none, hW_F, hW_T, Nat.beq_refl idx_u, Nat.beq_refl idx_v]
          dsimp only [Bool.and_self]
          rw [h_horizAttach_zero, h_horizAttach_zero, ite_self, ite_self, add_zero, add_zero]
          have hc_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) →
              ∀ x y : ℚ, (if P then x else y) = (if Q then x else y) := by
            intro P Q _ _ h x y
            by_cases hP : P
            · rw [if_pos hP, if_pos (h.mp hP)]
            · rw [if_neg hP, if_neg (fun hQ => hP (h.mpr hQ))]
          rw [hc_ite _ _ hiffF, hc_ite _ _ hiffT]
          rfl
        · have h_beq_f : (Nat.beq sIdx idx_u && Nat.beq tIdx idx_v) = false := by
            rw [Bool.eq_false_iff, Ne]
            intro htrue
            have hand := (Bool.and_eq_true _ _).mp htrue
            exact hij ⟨((h_nbeq_t _ _).mp hand.1).symm, ((h_nbeq_t _ _).mp hand.2).symm⟩
          have hnotF : ¬(nh = d.h + h0 ∧ res_u = false ∧ idx_u = sIdx ∧ res_v = false ∧ idx_v = tIdx) :=
            fun ⟨_, _, h1, _, h2⟩ => hij ⟨h1, h2⟩
          have hnotT : ¬(nh = d.h + h1 ∧ res_u = true ∧ idx_u = sIdx ∧ res_v = true ∧ idx_v = tIdx) :=
            fun ⟨_, _, h1, _, h2⟩ => hij ⟨h1, h2⟩
          rw [h_beq_f, if_neg hnotF, if_neg hnotT]
          dsimp only
          ring

  
  have h_diff1_degs_fold : ∀ (ds : List KhTangleDeg),
      (∀ d ∈ ds, d ∈ T.degs) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      ∀ (acc0 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
        (hdC0 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)))))),
      WfAcc acc0 → WfHdCache hdC0 →
      let stEnd := ds.foldl stepDiff1Deg (acc0, hdC0)
      WfAcc stEnd.1 ∧ WfHdCache stEnd.2 ∧
      ∀ (nh : ℤ), ∀ u < lenOf nh, ∀ v < lenOf (nh + 1), ∀ m : ℕ,
        let a := nh - h0
        let du := (khauDegDescs B c T nh).getD u (false, 0, 0)
        let dv := (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0)
        evalAcc stEnd.1 nh u v m = evalAcc acc0 nh u v m +
          (if (∃ d ∈ ds, d.h = a) ∧ du.1 = false ∧ dv.1 = false then
            horizAttachMap B c false
              ((khGetObjs T a).getD du.2.1 ([], 0)).1
              ((khGetObjs T (a + 1)).getD dv.2.1 ([], 0)).1
              (tangleDiffEntry T a du.2.1 dv.2.1) du.2.2 dv.2.2 m else 0) +
          (if (∃ d ∈ ds, d.h = a - 1) ∧ du.1 = true ∧ dv.1 = true then
            horizAttachMap B c true
              ((khGetObjs T (a - 1)).getD du.2.1 ([], 0)).1
              ((khGetObjs T a).getD dv.2.1 ([], 0)).1
              (tangleDiffEntry T (a - 1) du.2.1 dv.2.1) du.2.2 dv.2.2 m else 0) := by
    intro ds
    induction ds with
    | nil =>
        intro _ _ acc0 hdC0 hWf0 hCache0
        refine ⟨hWf0, hCache0, fun nh u _ v _ m => ?_⟩
        have hno : ∀ z : ℤ, ¬∃ d ∈ ([] : List KhTangleDeg), d.h = z := by simp
        dsimp only [List.foldl_nil]
        simp only [hno, false_and, ↓reduceIte, add_zero]
    | cons d rest ih =>
        intro h_sub h_pw acc0 hdC0 hWf0 hCache0
        rw [List.pairwise_cons] at h_pw
        have hd_in : d ∈ T.degs := h_sub d List.mem_cons_self
        have hrest_sub : ∀ x ∈ rest, x ∈ T.degs :=
          fun x hx => h_sub x (List.mem_cons_of_mem d hx)
        have hd_diff_eq : d.diff = khGetDiff T d.h := (h_T_diff_mem d hd_in).symm
        have hd_nd : (d.diff.map Prod.fst).Nodup := by
          rw [hd_diff_eq]; exact (hDiffT d.h).1
        obtain ⟨hWf1, hCache1, hEval1⟩ := h_diff1_edges_fold d hd_in d.diff hd_nd
          (fun e he => he) acc0 hdC0 hWf0 hCache0
        obtain ⟨hWfEnd, hCacheEnd, hEvalRest⟩ := ih hrest_sub h_pw.2 _ _ hWf1 hCache1
        refine ⟨hWfEnd, hCacheEnd, fun nh u hu v hv m => ?_⟩
        refine Eq.trans (hEvalRest nh u hu v hv m) ?_
        rw [hEval1 nh u hu v hv m]
        rcases hdu : (khauDegDescs B c T nh).getD u (false, 0, 0) with ⟨res_u, idx_u, b_u⟩
        rcases hdv : (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0) with ⟨res_v, idx_v, b_v⟩
        dsimp only
        have h_entry_eq : (match d.diff.find? (fun e => Nat.beq e.1.1 idx_u && Nat.beq e.1.2 idx_v) with
            | some (_, lc) => evalCobLc lc | none => fun _ => 0) =
            tangleDiffEntry T d.h idx_u idx_v := by
          unfold tangleDiffEntry
          rw [← hd_diff_eq]
          cases d.diff.find? (fun e => Nat.beq e.1.1 idx_u && Nat.beq e.1.2 idx_v) with
          | none => rfl
          | some p => rcases p with ⟨_, lc⟩; rfl
        rw [h_entry_eq]
        let a := nh - h0
        
        have hF_sum :
            (if nh = d.h + h0 ∧ res_u = false ∧ res_v = false then
              horizAttachMap B c false
                ((khGetObjs T d.h).getD idx_u ([], 0)).1
                ((khGetObjs T (d.h + 1)).getD idx_v ([], 0)).1
                (tangleDiffEntry T d.h idx_u idx_v) b_u b_v m else 0) +
            (if (∃ x ∈ rest, x.h = a) ∧ res_u = false ∧ res_v = false then
              horizAttachMap B c false
                ((khGetObjs T a).getD idx_u ([], 0)).1
                ((khGetObjs T (a + 1)).getD idx_v ([], 0)).1
                (tangleDiffEntry T a idx_u idx_v) b_u b_v m else 0) =
            (if (∃ x ∈ d :: rest, x.h = a) ∧ res_u = false ∧ res_v = false then
              horizAttachMap B c false
                ((khGetObjs T a).getD idx_u ([], 0)).1
                ((khGetObjs T (a + 1)).getD idx_v ([], 0)).1
                (tangleDiffEntry T a idx_u idx_v) b_u b_v m else 0) := by
          by_cases hdh : d.h = a
          · have hnh_eq : nh = d.h + h0 := by dsimp [a] at hdh; omega
            have hno_rest : ¬∃ x ∈ rest, x.h = a := by
              rintro ⟨x, hx, hxa⟩; have := h_pw.1 x hx; omega
            have hex_all : ∃ x ∈ d :: rest, x.h = a := ⟨d, List.mem_cons_self, hdh⟩
            simp only [hnh_eq, hno_rest, hex_all, true_and, false_and, ↓reduceIte, add_zero]
            rw [hdh]
          · have hnh_ne : nh ≠ d.h + h0 := by dsimp [a] at hdh; omega
            have hiff : (∃ x ∈ d :: rest, x.h = a) ↔ (∃ x ∈ rest, x.h = a) := by
              simp [hdh]
            simp only [hnh_ne, hiff, false_and, ↓reduceIte, zero_add]
        
        have hT_sum :
            (if nh = d.h + h1 ∧ res_u = true ∧ res_v = true then
              horizAttachMap B c true
                ((khGetObjs T d.h).getD idx_u ([], 0)).1
                ((khGetObjs T (d.h + 1)).getD idx_v ([], 0)).1
                (tangleDiffEntry T d.h idx_u idx_v) b_u b_v m else 0) +
            (if (∃ x ∈ rest, x.h = a - 1) ∧ res_u = true ∧ res_v = true then
              horizAttachMap B c true
                ((khGetObjs T (a - 1)).getD idx_u ([], 0)).1
                ((khGetObjs T a).getD idx_v ([], 0)).1
                (tangleDiffEntry T (a - 1) idx_u idx_v) b_u b_v m else 0) =
            (if (∃ x ∈ d :: rest, x.h = a - 1) ∧ res_u = true ∧ res_v = true then
              horizAttachMap B c true
                ((khGetObjs T (a - 1)).getD idx_u ([], 0)).1
                ((khGetObjs T a).getD idx_v ([], 0)).1
                (tangleDiffEntry T (a - 1) idx_u idx_v) b_u b_v m else 0) := by
          by_cases hdh : d.h = a - 1
          · have hnh_eq : nh = d.h + h1 := by dsimp [a] at hdh; omega
            have hd1_eq : d.h + 1 = a := by omega
            have hno_rest : ¬∃ x ∈ rest, x.h = a - 1 := by
              rintro ⟨x, hx, hxa⟩; have := h_pw.1 x hx; omega
            have hex_all : ∃ x ∈ d :: rest, x.h = a - 1 := ⟨d, List.mem_cons_self, hdh⟩
            simp only [hnh_eq, hno_rest, hex_all, true_and, false_and, ↓reduceIte, add_zero]
            rw [hd1_eq, hdh]
          · have hnh_ne : nh ≠ d.h + h1 := by dsimp [a] at hdh; omega
            have hiff : (∃ x ∈ d :: rest, x.h = a - 1) ↔ (∃ x ∈ rest, x.h = a - 1) := by
              simp [hdh]
            simp only [hnh_ne, hiff, false_and, ↓reduceIte, zero_add]
        linarith

  have h_hdCache_empty : WfHdCache .empty := fun _ _ _ _ _ h => by cases h
  obtain ⟨hWfAcc1, _, hEvalAcc1_raw⟩ :=
    h_diff1_degs_fold T.degs (fun d hd => hd) hPwT [] .empty h_wf_init.1 h_hdCache_empty

  
  let WfSadCache (sC : KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))) : Prop :=
    ∀ mid qds, khTrieGet sC mid = some qds →
      let M := allMatchings.getD mid []
      let sm0 := getSm mid false
      let sm1 := getSm mid true
      qds = khHorizDeloopAllBits bPrev (khCyclesOfMatchings M M)
        (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 0 false true

  have h_diff2_idx_fold : ∀ (d : KhTangleDeg), d ∈ T.degs →
      ∀ (r : ℕ), r ≤ d.objs.length →
      ∀ (acc0 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
        (sC0 : KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))),
      WfAcc acc0 → WfSadCache sC0 →
      let h := d.h
      let nh0 := h + h0
      let sgn : KhFrac := if khIntEven h then khFracOne else khFracNegOne
      let stEnd := (List.range r).foldl (fun (acc2, sC2) idx =>
        let mid := getObjMid h idx
        let (quads, sC3) := match khTrieGet sC2 mid with
          | some qds => (qds, sC2)
          | none =>
              let M := allMatchings.getD mid []
              let sm0 := getSm mid false
              let sm1 := getSm mid true
              let c01 := khCyclesOfMatchings M M
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
              (qds, khTrieSet sC2 mid (some qds))
        let acc3 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
          match findNewIdx h idx false b0, findNewIdx h idx true b1 with
          | some ns, some nt =>
              addSingleEdge accQ nh0 ns nt outM (khFracMul sgn (true, wt, 1))
          | _, _ => accQ) acc2
        (acc3, sC3)) (acc0, sC0)
      WfAcc stEnd.1 ∧ WfSadCache stEnd.2 ∧
      ∀ (nh : ℤ), ∀ u < lenOf nh, ∀ v < lenOf (nh + 1), ∀ m : ℕ,
        let du := (khauDegDescs B c T nh).getD u (false, 0, 0)
        let dv := (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0)
        evalAcc stEnd.1 nh u v m = evalAcc acc0 nh u v m +
          if nh = nh0 ∧ du.1 = false ∧ dv.1 = true ∧ du.2.1 = dv.2.1 ∧ du.2.1 < r then
            (if khIntEven h then (1 : ℚ) else -1) *
              horizSaddleMap B c ((khGetObjs T h).getD du.2.1 ([], 0)).1 du.2.2 dv.2.2 m
          else 0 := by
    intro d hd r hr
    have hd_objs : khGetObjs T d.h = d.objs := h_T_objs_mem d hd
    have hWfSgn : IsWfFrac (if khIntEven d.h then khFracOne else khFracNegOne) := by
      cases khIntEven d.h <;> [exact hTF_wfNeg1; exact hTF_wf1]
    have hRatSgn : khFracToRat (if khIntEven d.h then khFracOne else khFracNegOne) =
        if khIntEven d.h then (1 : ℚ) else -1 := by
      cases khIntEven d.h <;> simp [hTF_rat1, hTF_ratNeg1]
    induction r with
    | zero =>
        intro acc0 sC0 hWf0 hSC0
        refine ⟨hWf0, hSC0, fun nh u _ v _ m => ?_⟩
        dsimp only [List.range_zero, List.foldl_nil]
        simp only [Nat.not_lt_zero, and_false, ↓reduceIte, add_zero]
    | succ r ih =>
        have hr_lt : r < (khGetObjs T d.h).length := by rw [hd_objs]; omega
        intro acc0 sC0 hWf0 hSC0
        obtain ⟨hWfPrev, hSCPrev, hEvalPrev⟩ := ih (by omega) acc0 sC0 hWf0 hSC0
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        let sgn : KhFrac := if khIntEven d.h then khFracOne else khFracNegOne
        let prev := (List.range r).foldl (fun (acc2, sC2) idx =>
          let mid := getObjMid d.h idx
          let (quads, sC3) := match khTrieGet sC2 mid with
            | some qds => (qds, sC2)
            | none =>
                let M := allMatchings.getD mid []
                let sm0 := getSm mid false
                let sm1 := getSm mid true
                let c01 := khCyclesOfMatchings M M
                let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
                (qds, khTrieSet sC2 mid (some qds))
          let acc3 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match findNewIdx d.h idx false b0, findNewIdx d.h idx true b1 with
            | some ns, some nt =>
                addSingleEdge accQ (d.h + h0) ns nt outM (khFracMul sgn (true, wt, 1))
            | _, _ => accQ) acc2
          (acc3, sC3)) (acc0, sC0)
        let mid := getObjMid d.h r
        let M_t := ((khGetObjs T d.h).getD r ([], 0)).1
        have hM_bip : IsBipartiteMatching B col M_t :=
          hObjsT d.h _ (h_getD_mem _ r ([], 0) hr_lt)
        obtain ⟨hmid_M, hmid_sm⟩ := h_mid_spec d.h r hr_lt
        let sm0_t := khSmoothCrossing B M_t c false
        let sm1_t := khSmoothCrossing B M_t c true
        let qds_true := khHorizDeloopAllBits B (khCyclesOfMatchings M_t M_t)
          (khCyclesOfMatchings sm0_t.mNew sm1_t.mNew) sm0_t sm1_t 0 false true
        have h_sc_step :
            let (quads, sC3) := match khTrieGet prev.2 mid with
              | some qds => (qds, prev.2)
              | none =>
                  let M := allMatchings.getD mid []
                  let sm0 := getSm mid false
                  let sm1 := getSm mid true
                  let c01 := khCyclesOfMatchings M M
                  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                  let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
                  (qds, khTrieSet prev.2 mid (some qds))
            quads = qds_true ∧ WfSadCache sC3 := by
          cases hg : khTrieGet prev.2 mid with
          | some qds =>
              dsimp only
              have hq := hSCPrev mid qds hg
              dsimp only [bPrev] at hq
              rw [hFrT, hmid_M, hmid_sm false, hmid_sm true] at hq
              exact ⟨hq, hSCPrev⟩
          | none =>
              dsimp only
              refine ⟨?_, ?_⟩
              · dsimp only [bPrev, qds_true, sm0_t, sm1_t]
                rw [hFrT, hmid_M, hmid_sm false, hmid_sm true]
              · intro k q' hk
                rw [hTF_get_set] at hk
                split_ifs at hk with h_eq
                · subst h_eq
                  injection hk with hk_eq; subst hk_eq
                  rfl
                · exact hSCPrev k q' hk
        let scPair := match khTrieGet prev.2 mid with
          | some qds => (qds, prev.2)
          | none =>
              let M := allMatchings.getD mid []
              let sm0 := getSm mid false
              let sm1 := getSm mid true
              let c01 := khCyclesOfMatchings M M
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
              (qds, khTrieSet prev.2 mid (some qds))
        have hqds_bounds : ∀ qd ∈ scPair.1,
            qd.1 < (1 <<< sm0_t.loops.length) ∧ qd.2.1 < (1 <<< sm1_t.loops.length) := by
          rw [h_sc_step.1]
          intro qd hqd
          have hd5 := hCob_deloopS M_t qd hM_bip hqd
          exact ⟨hd5.1, hd5.2.1⟩
        have h_nh1 : (d.h + h0) + 1 = d.h + (if true then h1 else h0) := by
          simp only [↓reduceIte]; omega
        obtain ⟨hWfStep, hEvalStep⟩ := h_quads_fold d.h d.h (d.h + h0) r r false true
          sgn scPair.1 prev.1 hWfPrev hWfSgn rfl h_nh1 hr_lt hr_lt hqds_bounds
        refine ⟨hWfStep, h_sc_step.2, fun nh u hu v hv m => ?_⟩
        refine Eq.trans (hEvalStep nh u hu v hv m) ?_
        rw [hEvalPrev nh u hu v hv m, h_sc_step.1, hRatSgn]
        rcases hdu : (khauDegDescs B c T nh).getD u (false, 0, 0) with ⟨res_u, idx_u, b_u⟩
        rcases hdv : (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0) with ⟨res_v, idx_v, b_v⟩
        dsimp only
        have h_sad_def : (((qds_true.filter (fun qd =>
            Nat.beq qd.1 b_u && Nat.beq qd.2.1 b_v && Nat.beq qd.2.2.1 m)).map
            (fun qd => (qd.2.2.2 : ℚ))).sum) = horizSaddleMap B c M_t b_u b_v m := rfl
        rw [h_sad_def]
        by_cases hbase : nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_v
        · rcases hbase with ⟨h_nh, h_ru, h_rv, h_ij⟩
          subst h_ij
          by_cases hur : idx_u = r
          · subst hur
            have hc1 : ¬(nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_u ∧ idx_u < idx_u) :=
              fun h => Nat.lt_irrefl _ h.2.2.2.2
            have hc2 : nh = d.h + h0 ∧ res_u = false ∧ idx_u = idx_u ∧ res_v = true ∧ idx_u = idx_u :=
              ⟨h_nh, h_ru, rfl, h_rv, rfl⟩
            have hc3 : nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_u ∧ idx_u < idx_u + 1 :=
              ⟨h_nh, h_ru, h_rv, rfl, Nat.lt_succ_self _⟩
            rw [if_neg hc1, if_pos hc2, if_pos hc3]
            dsimp only [M_t]
            ring
          · have hc2 : ¬(nh = d.h + h0 ∧ res_u = false ∧ idx_u = r ∧ res_v = true ∧ idx_u = r) :=
              fun h => hur h.2.2.1
            rw [if_neg hc2]
            by_cases hlt : idx_u < r
            · have hc1 : nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_u ∧ idx_u < r :=
                ⟨h_nh, h_ru, h_rv, rfl, hlt⟩
              have hc3 : nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_u ∧ idx_u < r + 1 :=
                ⟨h_nh, h_ru, h_rv, rfl, Nat.lt_succ_of_lt hlt⟩
              rw [if_pos hc1, if_pos hc3]
              ring
            · have hnlt1 : ¬(idx_u < r + 1) := by omega
              have hc1 : ¬(nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_u ∧ idx_u < r) :=
                fun h => hlt h.2.2.2.2
              have hc3 : ¬(nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_u ∧ idx_u < r + 1) :=
                fun h => hnlt1 h.2.2.2.2
              rw [if_neg hc1, if_neg hc3]
              ring
        · have hn1 : ¬(nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_v ∧ idx_u < r) :=
            fun ⟨h1, h2, h3, h4, _⟩ => hbase ⟨h1, h2, h3, h4⟩
          have hn2 : ¬(nh = d.h + h0 ∧ res_u = false ∧ idx_u = r ∧ res_v = true ∧ idx_v = r) :=
            fun ⟨h1, h2, h3, h4, h5⟩ => hbase ⟨h1, h2, h4, h3.trans h5.symm⟩
          have hn3 : ¬(nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_v ∧ idx_u < r + 1) :=
            fun ⟨h1, h2, h3, h4, _⟩ => hbase ⟨h1, h2, h3, h4⟩
          rw [if_neg hn1, if_neg hn2, if_neg hn3]
          ring

  have h_diff2_degs_fold : ∀ (ds : List KhTangleDeg),
      (∀ d ∈ ds, d ∈ T.degs) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      ∀ (acc0 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
        (sC0 : KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))),
      WfAcc acc0 → WfSadCache sC0 →
      let stEnd := ds.foldl stepDiff2Deg (acc0, sC0)
      WfAcc stEnd.1 ∧ WfSadCache stEnd.2 ∧
      ∀ (nh : ℤ), ∀ u < lenOf nh, ∀ v < lenOf (nh + 1), ∀ m : ℕ,
        let a := nh - h0
        let du := (khauDegDescs B c T nh).getD u (false, 0, 0)
        let dv := (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0)
        evalAcc stEnd.1 nh u v m = evalAcc acc0 nh u v m +
          if (∃ d ∈ ds, d.h = a) ∧ du.1 = false ∧ dv.1 = true ∧ du.2.1 = dv.2.1 then
            (if khIntEven a then (1 : ℚ) else -1) *
              horizSaddleMap B c ((khGetObjs T a).getD du.2.1 ([], 0)).1 du.2.2 dv.2.2 m
          else 0 := by
    intro ds
    induction ds with
    | nil =>
        intro _ _ acc0 sC0 hWf0 hSC0
        refine ⟨hWf0, hSC0, fun nh u _ v _ m => ?_⟩
        have hno : ∀ z : ℤ, ¬∃ d ∈ ([] : List KhTangleDeg), d.h = z := by simp
        dsimp only [List.foldl_nil]
        simp only [hno, false_and, ↓reduceIte, add_zero]
    | cons d rest ih =>
        intro h_sub h_pw acc0 sC0 hWf0 hSC0
        rw [List.pairwise_cons] at h_pw
        have hd_in : d ∈ T.degs := h_sub d List.mem_cons_self
        have hrest_sub : ∀ x ∈ rest, x ∈ T.degs :=
          fun x hx => h_sub x (List.mem_cons_of_mem d hx)
        have hd_objs : khGetObjs T d.h = d.objs := h_T_objs_mem d hd_in
        obtain ⟨hWf1, hSC1, hEval1⟩ := h_diff2_idx_fold d hd_in d.objs.length (le_refl _)
          acc0 sC0 hWf0 hSC0
        obtain ⟨hWfEnd, hSCEnd, hEvalRest⟩ := ih hrest_sub h_pw.2 _ _ hWf1 hSC1
        refine ⟨hWfEnd, hSCEnd, fun nh u hu v hv m => ?_⟩
        refine Eq.trans (hEvalRest nh u hu v hv m) ?_
        rw [hEval1 nh u hu v hv m]
        have hu_bound := h_degDescs_idx_bound nh u hu
        dsimp only at hu_bound
        rcases hdu : (khauDegDescs B c T nh).getD u (false, 0, 0) with ⟨res_u, idx_u, b_u⟩
        rcases hdv : (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0) with ⟨res_v, idx_v, b_v⟩
        rw [hdu] at hu_bound
        dsimp only at hu_bound ⊢
        let a := nh - h0
        by_cases hdh : d.h = a
        · have hnh_eq : nh = d.h + h0 := by dsimp [a] at hdh; omega
          have hno_rest : ¬∃ x ∈ rest, x.h = a := by
            rintro ⟨x, hx, hxa⟩; have := h_pw.1 x hx; omega
          have hex_all : ∃ x ∈ d :: rest, x.h = a := ⟨d, List.mem_cons_self, hdh⟩
          by_cases hrf : res_u = false ∧ res_v = true ∧ idx_u = idx_v
          · rcases hrf with ⟨rfl, rfl, rfl⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at hu_bound
            have hidx_lt : idx_u < d.objs.length := by
              rw [← hd_objs, hdh]; exact hu_bound.1
            have hc1 : nh = d.h + h0 ∧ false = false ∧ true = true ∧ idx_u = idx_u ∧ idx_u < d.objs.length :=
              ⟨hnh_eq, rfl, rfl, rfl, hidx_lt⟩
            have hc2 : ¬((∃ x ∈ rest, x.h = a) ∧ false = false ∧ true = true ∧ idx_u = idx_u) :=
              fun h => hno_rest h.1
            have hc3 : (∃ x ∈ d :: rest, x.h = a) ∧ false = false ∧ true = true ∧ idx_u = idx_u :=
              ⟨hex_all, rfl, rfl, rfl⟩
            rw [if_pos hc1, if_neg hc2, if_pos hc3, hdh]
            ring
          · have hn1 : ¬(nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_v ∧ idx_u < d.objs.length) :=
              fun ⟨_, h2, h3, h4, _⟩ => hrf ⟨h2, h3, h4⟩
            have hn2 : ¬((∃ x ∈ rest, x.h = a) ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_v) :=
              fun ⟨_, h2, h3, h4⟩ => hrf ⟨h2, h3, h4⟩
            have hn3 : ¬((∃ x ∈ d :: rest, x.h = a) ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_v) :=
              fun ⟨_, h2, h3, h4⟩ => hrf ⟨h2, h3, h4⟩
            rw [if_neg hn1, if_neg hn2, if_neg hn3]
            ring
        · have hnh_ne : nh ≠ d.h + h0 := by dsimp [a] at hdh; omega
          have hn1 : ¬(nh = d.h + h0 ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_v ∧ idx_u < d.objs.length) :=
            fun h => hnh_ne h.1
          have hiff : (∃ x ∈ d :: rest, x.h = nh - h0) ↔ (∃ x ∈ rest, x.h = nh - h0) := by
            dsimp [a] at hdh
            simp [hdh]
          have hiff2 : ((∃ x ∈ d :: rest, x.h = nh - h0) ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_v) ↔
              ((∃ x ∈ rest, x.h = nh - h0) ∧ res_u = false ∧ res_v = true ∧ idx_u = idx_v) :=
            and_congr_left' hiff
          rw [if_neg hn1]
          simp only [hiff2]
          ring

  have h_sadCache_empty : WfSadCache .empty := fun _ _ h => by cases h
  obtain ⟨hWfAcc2, _, hEvalAcc2_raw⟩ :=
    h_diff2_degs_fold T.degs (fun d hd => hd) hPwT diffAcc1 .empty hWfAcc1 h_sadCache_empty

  have h_evalAcc2_model : ∀ (nh : ℤ), ∀ u < lenOf nh, ∀ v < lenOf (nh + 1),
      evalAcc diffAcc2 nh u v = khauDiffModel B c T nh u v := by
    intro nh u hu v hv
    ext m
    rw [hEvalAcc2_raw nh u hu v hv m, hEvalAcc1_raw nh u hu v hv m, h_wf_init.2 nh u v m]
    unfold khauDiffModel
    have hu_bound := h_degDescs_idx_bound nh u hu
    dsimp only at hu_bound
    rcases hdu : (khauDegDescs B c T nh).getD u (false, 0, 0) with ⟨res_u, idx_u, b_u⟩
    rcases hdv : (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0) with ⟨res_v, idx_v, b_v⟩
    rw [hdu] at hu_bound
    dsimp only at hu_bound ⊢
    let a := nh - h0
    cases res_u
    · 
      simp only [Bool.false_eq_true, ↓reduceIte] at hu_bound
      obtain ⟨d_a, hd_a_in, hd_a_h, _⟩ :=
        h_T_objs_nonempty_mem (nh - h0) (Nat.ne_of_gt (Nat.zero_lt_of_lt hu_bound.1))
      have hex_a : ∃ d ∈ T.degs, d.h = a := ⟨d_a, hd_a_in, hd_a_h⟩
      cases res_v
      · 
        have hcF : (∃ d ∈ T.degs, d.h = a) ∧ false = false ∧ false = false := ⟨hex_a, rfl, rfl⟩
        have hcT : ¬((∃ d ∈ T.degs, d.h = a - 1) ∧ false = true ∧ false = true) :=
          fun h => Bool.false_ne_true h.2.1
        have hcS : ¬((∃ d ∈ T.degs, d.h = a) ∧ false = false ∧ false = true ∧ idx_u = idx_v) :=
          fun h => Bool.false_ne_true h.2.2.1
        rw [if_pos hcF, if_neg hcT, if_neg hcS, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        change ((0 : ℚ) + horizAttachMap B c false ((khGetObjs T a).getD idx_u ([], 0)).1
          ((khGetObjs T (a + 1)).getD idx_v ([], 0)).1 (tangleDiffEntry T a idx_u idx_v) b_u b_v m + 0) + 0 =
          horizAttachMap B c false ((khGetObjs T a).getD idx_u ([], 0)).1
          ((khGetObjs T (a + 1)).getD idx_v ([], 0)).1 (tangleDiffEntry T a idx_u idx_v) b_u b_v m
        ring
      · 
        have hcF : ¬((∃ d ∈ T.degs, d.h = a) ∧ false = false ∧ true = false) :=
          fun h => Bool.false_ne_true h.2.2.symm
        have hcT : ¬((∃ d ∈ T.degs, d.h = a - 1) ∧ false = true ∧ true = true) :=
          fun h => Bool.false_ne_true h.2.1
        rw [if_neg hcF, if_neg hcT, if_neg Bool.false_ne_true, if_pos rfl]
        by_cases hij : idx_u = idx_v
        · have hcS : (∃ d ∈ T.degs, d.h = a) ∧ false = false ∧ true = true ∧ idx_u = idx_v :=
            ⟨hex_a, rfl, rfl, hij⟩
          rw [if_pos hcS, if_pos hij]
          change ((0 : ℚ) + 0 + 0) + (if khIntEven a then (1 : ℚ) else -1) *
            horizSaddleMap B c ((khGetObjs T a).getD idx_u ([], 0)).1 b_u b_v m =
            (if khIntEven a then (1 : ℚ) else -1) *
            horizSaddleMap B c ((khGetObjs T a).getD idx_u ([], 0)).1 b_u b_v m
          ring
        · have hcS : ¬((∃ d ∈ T.degs, d.h = a) ∧ false = false ∧ true = true ∧ idx_u = idx_v) :=
            fun h => hij h.2.2.2
          rw [if_neg hcS, if_neg hij]
          ring
    · 
      simp only [↓reduceIte] at hu_bound
      obtain ⟨d_am1, hd_am1_in, hd_am1_h, _⟩ :=
        h_T_objs_nonempty_mem (nh - h0 - 1) (Nat.ne_of_gt (Nat.zero_lt_of_lt hu_bound.1))
      have hex_am1 : ∃ d ∈ T.degs, d.h = a - 1 := ⟨d_am1, hd_am1_in, hd_am1_h⟩
      have hcF : ¬((∃ d ∈ T.degs, d.h = a) ∧ true = false ∧ res_v = false) :=
        fun h => Bool.false_ne_true h.2.1.symm
      have hcS : ¬((∃ d ∈ T.degs, d.h = a) ∧ true = false ∧ res_v = true ∧ idx_u = idx_v) :=
        fun h => Bool.false_ne_true h.2.1.symm
      rw [if_neg hcF, if_neg hcS, if_pos rfl]
      cases res_v
      · 
        have hcT : ¬((∃ d ∈ T.degs, d.h = a - 1) ∧ true = true ∧ false = true) :=
          fun h => Bool.false_ne_true h.2.2
        rw [if_neg hcT, if_neg Bool.false_ne_true]
        ring
      · 
        have hcT : (∃ d ∈ T.degs, d.h = a - 1) ∧ true = true ∧ true = true := ⟨hex_am1, rfl, rfl⟩
        rw [if_pos hcT, if_pos rfl]
        change ((0 : ℚ) + 0 + horizAttachMap B c true ((khGetObjs T (a - 1)).getD idx_u ([], 0)).1
          ((khGetObjs T a).getD idx_v ([], 0)).1 (tangleDiffEntry T (a - 1) idx_u idx_v) b_u b_v m) + 0 =
          horizAttachMap B c true ((khGetObjs T (a - 1)).getD idx_u ([], 0)).1
          ((khGetObjs T a).getD idx_v ([], 0)).1 (tangleDiffEntry T (a - 1) idx_u idx_v) b_u b_v m
        ring
  clear h_quads_fold h_diff1_lc_fold h_diff1_edges_fold h_diff1_degs_fold hEvalAcc1_raw
    h_diff2_idx_fold h_diff2_degs_fold hEvalAcc2_raw h_addSingleEdge_spec

  
  
  
  have h_insertDeg_spec : ∀ (d0 : KhTangleDeg) (xs : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) xs →
      (∀ x ∈ xs, x.h ≠ d0.h) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) (khInsertDeg d0 xs) ∧
      (∀ y, y ∈ khInsertDeg d0 xs ↔ y = d0 ∨ y ∈ xs) := by
    intro d0 xs
    induction xs with
    | nil =>
        intro _ _
        simp [khInsertDeg]
    | cons x rest ih =>
        intro hpw hne
        rw [List.pairwise_cons] at hpw
        have hx_ne : x.h ≠ d0.h := hne x List.mem_cons_self
        have hrest_ne : ∀ y ∈ rest, y.h ≠ d0.h :=
          fun y hy => hne y (List.mem_cons_of_mem x hy)
        obtain ⟨ih_pw, ih_mem⟩ := ih hpw.2 hrest_ne
        unfold khInsertDeg
        cases hle : khIntLe d0.h x.h
        · 
          have hlt_xd : x.h < d0.h := (h_intLe_f d0.h x.h).mp hle
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [List.pairwise_cons]
          refine ⟨⟨?_, ih_pw⟩, fun y => ?_⟩
          · intro y hy
            rw [ih_mem] at hy
            rcases hy with rfl | hy_rest
            · exact hlt_xd
            · exact hpw.1 y hy_rest
          · simp only [List.mem_cons, ih_mem]
            tauto
        · 
          have hle_dx : d0.h ≤ x.h := (hTF_intLe d0.h x.h).mp hle
          have hlt_dx : d0.h < x.h := by omega
          simp only [↓reduceIte]
          rw [List.pairwise_cons]
          refine ⟨⟨?_, List.pairwise_cons.mpr hpw⟩, fun _ => List.mem_cons⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy_rest
          · exact hlt_dx
          · exact lt_trans hlt_dx (hpw.1 y hy_rest)

  have h_setDeg_spec : ∀ (degs : List KhTangleDeg) (k : ℤ)
      (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) degs →
      (∀ d ∈ degs, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) →
      let degs' := khSetDeg degs k objs diff
      List.Pairwise (fun d1 d2 => d1.h < d2.h) degs' ∧
      (∀ d ∈ degs', ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) ∧
      (∀ z : ℤ, khGetObjs ⟨bNew, degs'⟩ z = if z = k then objs else khGetObjs ⟨bNew, degs⟩ z) ∧
      (∀ z : ℤ, khGetDiff ⟨bNew, degs'⟩ z = if z = k then diff else khGetDiff ⟨bNew, degs⟩ z) := by
    intro degs k objs diff hpw hne_emp
    unfold khSetDeg
    let filtered := degs.filter (fun d => !khIntEq d.h k)
    have h_filt_pw : List.Pairwise (fun d1 d2 => d1.h < d2.h) filtered := hpw.filter _
    have h_filt_ne_emp : ∀ d ∈ filtered, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true) :=
      fun d hd => hne_emp d (List.mem_filter.mp hd).1
    have h_filt_ne_k : ∀ d ∈ filtered, d.h ≠ k := by
      intro d hd
      have hbf := (List.mem_filter.mp hd).2
      rw [Bool.not_eq_true'] at hbf
      exact (h_intEq_f d.h k).mp hbf
    have h_filt_find_other : ∀ z : ℤ, z ≠ k →
        filtered.find? (fun d => khIntEq d.h z) = degs.find? (fun d => khIntEq d.h z) := by
      intro z hzk
      apply h_find_filter
      intro d _ hdz
      have hdh : d.h = z := (hTF_intEq d.h z).mp hdz
      have hdk : khIntEq d.h k = false := (h_intEq_f d.h k).mpr (hdh ▸ hzk)
      simp [hdk]
    cases hemp_both : objs.isEmpty && diff.isEmpty
    · 
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h_ins_pw, h_ins_mem⟩ := h_insertDeg_spec ⟨k, objs, diff⟩ filtered h_filt_pw h_filt_ne_k
      refine ⟨h_ins_pw, ?_, ?_, ?_⟩
      · intro d hd
        rw [h_ins_mem] at hd
        rcases hd with rfl | hd_filt
        · rintro ⟨ho, hdf⟩
          rw [ho, hdf] at hemp_both
          cases hemp_both
        · exact h_filt_ne_emp d hd_filt
      · intro z
        by_cases hzk : z = k
        · subst hzk
          simp only [↓reduceIte, khGetObjs]
          have hmem_k : KhTangleDeg.mk z objs diff ∈ khInsertDeg ⟨z, objs, diff⟩ filtered :=
            (h_ins_mem _).mpr (Or.inl rfl)
          rw [h_pw_find_mem _ h_ins_pw ⟨z, objs, diff⟩ hmem_k]
        · simp only [hzk, ↓reduceIte, khGetObjs, ← h_filt_find_other z hzk]
          by_cases hex : ∃ d ∈ filtered, d.h = z
          · rcases hex with ⟨d, hd_f, rfl⟩
            have hd_ins : d ∈ khInsertDeg ⟨k, objs, diff⟩ filtered :=
              (h_ins_mem d).mpr (Or.inr hd_f)
            rw [h_pw_find_mem _ h_ins_pw d hd_ins, h_pw_find_mem _ h_filt_pw d hd_f]
          · have hall_f : ∀ d ∈ filtered, d.h ≠ z := fun d hd hdz => hex ⟨d, hd, hdz⟩
            have hall_ins : ∀ d ∈ khInsertDeg ⟨k, objs, diff⟩ filtered, d.h ≠ z := by
              intro d hd
              rw [h_ins_mem] at hd
              rcases hd with rfl | hd_f
              · exact Ne.symm hzk
              · exact hall_f d hd_f
            rw [h_pw_find_none _ z hall_ins, h_pw_find_none _ z hall_f]
      · intro z
        by_cases hzk : z = k
        · subst hzk
          simp only [↓reduceIte, khGetDiff]
          have hmem_k : KhTangleDeg.mk z objs diff ∈ khInsertDeg ⟨z, objs, diff⟩ filtered :=
            (h_ins_mem _).mpr (Or.inl rfl)
          rw [h_pw_find_mem _ h_ins_pw ⟨z, objs, diff⟩ hmem_k]
        · simp only [hzk, ↓reduceIte, khGetDiff, ← h_filt_find_other z hzk]
          by_cases hex : ∃ d ∈ filtered, d.h = z
          · rcases hex with ⟨d, hd_f, rfl⟩
            have hd_ins : d ∈ khInsertDeg ⟨k, objs, diff⟩ filtered :=
              (h_ins_mem d).mpr (Or.inr hd_f)
            rw [h_pw_find_mem _ h_ins_pw d hd_ins, h_pw_find_mem _ h_filt_pw d hd_f]
          · have hall_f : ∀ d ∈ filtered, d.h ≠ z := fun d hd hdz => hex ⟨d, hd, hdz⟩
            have hall_ins : ∀ d ∈ khInsertDeg ⟨k, objs, diff⟩ filtered, d.h ≠ z := by
              intro d hd
              rw [h_ins_mem] at hd
              rcases hd with rfl | hd_f
              · exact Ne.symm hzk
              · exact hall_f d hd_f
            rw [h_pw_find_none _ z hall_ins, h_pw_find_none _ z hall_f]
    · 
      simp only [↓reduceIte]
      have hb := (Bool.and_eq_true _ _).mp hemp_both
      have hobjs_nil : objs = [] := List.isEmpty_iff.mp hb.1
      have hdiff_nil : diff = [] := List.isEmpty_iff.mp hb.2
      subst hobjs_nil; subst hdiff_nil
      refine ⟨h_filt_pw, h_filt_ne_emp, ?_, ?_⟩
      · intro z
        by_cases hzk : z = k
        · subst hzk
          simp only [↓reduceIte, khGetObjs]
          rw [h_pw_find_none filtered z h_filt_ne_k]
        · simp only [hzk, ↓reduceIte, khGetObjs]
          rw [h_filt_find_other z hzk]
      · intro z
        by_cases hzk : z = k
        · subst hzk
          simp only [↓reduceIte, khGetDiff]
          rw [h_pw_find_none filtered z h_filt_ne_k]
        · simp only [hzk, ↓reduceIte, khGetDiff]
          rw [h_filt_find_other z hzk]

  have h_collectHs_mem : ∀ z ∈ newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst,
      z ∈ collectHs := by
    dsimp only [collectHs, khmsCollectHs]
    have h_step_z : ∀ (hs : List ℤ) (z : ℤ),
        (∀ x ∈ hs, x ∈ (if hs.any (khIntEq z) then hs else hs ++ [z])) ∧
        z ∈ (if hs.any (khIntEq z) then hs else hs ++ [z]) := by
      intro hs z
      cases hany : hs.any (khIntEq z)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun x hx => List.mem_append_left _ hx,
          List.mem_append_right _ (List.mem_singleton_self _)⟩
      · simp only [↓reduceIte]
        rw [List.any_eq_true] at hany
        rcases hany with ⟨y, hy, hzeq⟩
        exact ⟨fun x hx => hx, (hTF_intEq z y).mp hzeq ▸ hy⟩
    have h_go : ∀ (zs hs : List ℤ),
        (∀ x ∈ hs, x ∈ zs.foldl (fun acc z => if acc.any (khIntEq z) then acc else acc ++ [z]) hs) ∧
        (∀ z ∈ zs, z ∈ zs.foldl (fun acc z => if acc.any (khIntEq z) then acc else acc ++ [z]) hs) := by
      intro zs
      induction zs with
      | nil => intro hs; exact ⟨fun x hx => hx, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons a rest ih =>
          intro hs
          simp only [List.foldl_cons]
          have hs_a := h_step_z hs a
          have ih' := ih (if hs.any (khIntEq a) then hs else hs ++ [a])
          refine ⟨fun x hx => ih'.1 x (hs_a.1 x hx), fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz_rest
          · exact ih'.1 z hs_a.2
          · exact ih'.2 z hz_rest
    exact (h_go _ []).2

  have h_fold_setDeg : ∀ (hs : List ℤ) (degs0 : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) degs0 →
      (∀ d ∈ degs0, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) →
      let degsEnd := hs.foldl (fun degs nh => khSetDeg degs nh (oListOf nh) (dListOf nh)) degs0
      List.Pairwise (fun d1 d2 => d1.h < d2.h) degsEnd ∧
      (∀ d ∈ degsEnd, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) ∧
      (∀ z : ℤ, khGetObjs ⟨bNew, degsEnd⟩ z = if z ∈ hs then oListOf z else khGetObjs ⟨bNew, degs0⟩ z) ∧
      (∀ z : ℤ, khGetDiff ⟨bNew, degsEnd⟩ z = if z ∈ hs then dListOf z else khGetDiff ⟨bNew, degs0⟩ z) := by
    intro hs
    induction hs with
    | nil =>
        intro degs0 hpw hne
        exact ⟨hpw, hne, fun z => by simp, fun z => by simp⟩
    | cons k rest ih =>
        intro degs0 hpw hne
        obtain ⟨hpw1, hne1, hobjs1, hdiff1⟩ := h_setDeg_spec degs0 k (oListOf k) (dListOf k) hpw hne
        obtain ⟨hpwEnd, hneEnd, hobjsEnd, hdiffEnd⟩ := ih _ hpw1 hne1
        dsimp only [List.foldl_cons]
        refine ⟨hpwEnd, hneEnd, fun z => ?_, fun z => ?_⟩
        · rw [hobjsEnd z, hobjs1 z]
          by_cases hzr : z ∈ rest
          · simp [hzr]
          · by_cases hzk : z = k <;> simp [hzr, hzk]
        · rw [hdiffEnd z, hdiff1 z]
          by_cases hzr : z ∈ rest
          · simp [hzr]
          · by_cases hzk : z = k <;> simp [hzr, hzk]

  obtain ⟨hPwT', hNonEmpT', hObjsT'_raw, hDiffT'_raw⟩ :=
    h_fold_setDeg collectHs [] List.Pairwise.nil (fun _ h => False.elim (List.not_mem_nil h))

  have h_T'_objs : ∀ nh : ℤ, khGetObjs T' nh = oListOf nh := by
    intro nh
    rw [hObjsT'_raw nh]
    by_cases hmem : nh ∈ collectHs
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      have hnone : newObjsRevMap.find? (fun p => khIntEq p.1 nh) = none := by
        rw [List.find?_eq_none]
        intro p hp hp_eq
        have hp_nh : p.1 = nh := (hTF_intEq p.1 nh).mp hp_eq
        apply hmem
        apply h_collectHs_mem
        exact List.mem_append_left _ (hp_nh ▸ List.mem_map_of_mem hp)
      dsimp only [oListOf, khmsOListOf]
      rw [hnone]
      rfl

  have h_T'_diff : ∀ nh : ℤ, khGetDiff T' nh = dListOf nh := by
    intro nh
    rw [hDiffT'_raw nh]
    by_cases hmem : nh ∈ collectHs
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      have hnone : diffAcc2.find? (fun p => khIntEq p.1 nh) = none := by
        rw [List.find?_eq_none]
        intro p hp hp_eq
        have hp_nh : p.1 = nh := (hTF_intEq p.1 nh).mp hp_eq
        apply hmem
        apply h_collectHs_mem
        exact List.mem_append_right _ (hp_nh ▸ List.mem_map_of_mem hp)
      dsimp only [dListOf, khmsDListOf, getDTrie, khmsGetDTrie]
      rw [hnone]
      rfl

  have h_T'_objs_len : ∀ nh : ℤ, (khGetObjs T' nh).length = lenOf nh := by
    intro nh
    rw [h_T'_objs nh, h_oList_eq nh, List.length_map]

  
  have h_dList_mem : ∀ (nh : ℤ) (e : (ℕ × ℕ) × KhCobLinComb),
      e ∈ dListOf nh ↔
        ∃ rTrie cTrie,
          khTrieGet (getDTrie diffAcc2 nh) e.1.1 = some rTrie ∧
          khTrieGet rTrie e.1.2 = some cTrie ∧
          e.2 = khTrieToList cTrie ∧
          (khTrieToList cTrie).isEmpty = false := by
    intro nh ⟨⟨u, v⟩, lc⟩
    obtain ⟨hCanD, hSubD⟩ := hWfAcc2 nh
    have hListD := (hTF_toList _ hCanD).2
    dsimp only [dListOf, khmsDListOf, getDTrie]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨ns, rTrie⟩, hns_mem, hv_mem⟩
      rw [hListD ns rTrie] at hns_mem
      obtain ⟨_, hCanR, _⟩ := hSubD ns rTrie hns_mem
      have hListR := (hTF_toList _ hCanR).2
      rw [List.mem_filterMap] at hv_mem
      rcases hv_mem with ⟨⟨nt, cTrie⟩, hnt_mem, hopt⟩
      rw [hListR nt cTrie] at hnt_mem
      dsimp only at hopt
      cases hemp : (khTrieToList cTrie).isEmpty
      · rw [hemp] at hopt; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at hopt
        rcases hopt with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨rTrie, cTrie, hns_mem, hnt_mem, rfl, hemp⟩
      · rw [hemp] at hopt; simp at hopt
    · rintro ⟨rTrie, cTrie, hu_get, hv_get, rfl, hemp⟩
      obtain ⟨_, hCanR, _⟩ := hSubD u rTrie hu_get
      refine ⟨(u, rTrie), (hListD u rTrie).mpr hu_get, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨(v, cTrie), ((hTF_toList _ hCanR).2 v cTrie).mpr hv_get, ?_⟩
      dsimp only
      rw [hemp]
      rfl

  have h_nodup_filterMap_fst : ∀ {α β γ : Type} (xs : List (α × β)) (g : α × β → Option γ),
      (xs.map Prod.fst).Nodup →
      (∀ p1 p2 y, g p1 = some y → g p2 = some y → p1.1 = p2.1) →
      (xs.filterMap g).Nodup := by
    intro α β γ xs g hnd hinj
    induction xs with
    | nil => simp
    | cons a rest ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        rw [List.filterMap_cons]
        cases hga : g a with
        | none => exact ih hnd.2
        | some y =>
            rw [List.nodup_cons]
            refine ⟨?_, ih hnd.2⟩
            intro hy_mem
            rw [List.mem_filterMap] at hy_mem
            rcases hy_mem with ⟨b, hb_mem, hgb⟩
            have hab : a.1 = b.1 := hinj a b y hga hgb
            exact hnd.1 (hab ▸ List.mem_map_of_mem hb_mem)

  have h_dList_nodup : ∀ nh : ℤ, ((dListOf nh).map Prod.fst).Nodup := by
    intro nh
    obtain ⟨hCanD, hSubD⟩ := hWfAcc2 nh
    obtain ⟨hNdD, hMemD⟩ := hTF_toList _ hCanD
    dsimp only [dListOf, khmsDListOf, getDTrie]
    rw [List.map_flatMap]
    let rowF : ℕ × KhNatTrie (KhNatTrie KhFrac) → List (ℕ × ℕ) := fun p =>
      ((khTrieToList p.2).filterMap (fun (nt, cTrie) =>
        let lc := khTrieToList cTrie
        if lc.isEmpty then none else some ((p.1, nt), lc))).map Prod.fst
    change ((khTrieToList (getDTrie diffAcc2 nh)).flatMap rowF).Nodup
    have h_nodup_pairs : ∀ {α β : Type} (xs : List (α × β)),
        (xs.map Prod.fst).Nodup → xs.Nodup := by
      intro α β xs hnd
      exact List.Nodup.of_map Prod.fst hnd
    apply h_nodup_flatMap_local _ rowF (h_nodup_pairs _ hNdD)
    · intro ⟨ns, rTrie⟩ hns_mem
      rw [hMemD ns rTrie] at hns_mem
      obtain ⟨_, hCanR, _⟩ := hSubD ns rTrie hns_mem
      obtain ⟨hNdR, _⟩ := hTF_toList _ hCanR
      dsimp only [rowF]
      rw [List.map_filterMap]
      apply h_nodup_filterMap_fst _ _ hNdR
      intro ⟨nt1, c1⟩ ⟨nt2, c2⟩ y hy1 hy2
      dsimp only [Option.map] at hy1 hy2
      cases h1 : (khTrieToList c1).isEmpty <;> rw [h1] at hy1
      · cases h2 : (khTrieToList c2).isEmpty <;> rw [h2] at hy2
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hy1 hy2
          rw [← hy2] at hy1
          exact (Prod.mk.inj hy1).2
        · simp at hy2
      · simp at hy1
    · intro ⟨ns1, r1⟩ hm1 ⟨ns2, r2⟩ hm2 hne z hz1 hz2
      have hns_ne : ns1 ≠ ns2 := by
        intro heq; subst heq
        rw [hMemD] at hm1 hm2
        rw [hm1] at hm2
        injection hm2 with hr_eq; subst hr_eq
        exact hne rfl
      dsimp only [rowF] at hz1 hz2
      rw [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨e1, he1, rfl⟩
      rcases hz2 with ⟨e2, he2, heq_fst⟩
      rw [List.mem_filterMap] at he1 he2
      rcases he1 with ⟨⟨nt1, c1⟩, _, ho1⟩
      rcases he2 with ⟨⟨nt2, c2⟩, _, ho2⟩
      dsimp only at ho1 ho2
      cases h1 : (khTrieToList c1).isEmpty <;> rw [h1] at ho1
      · cases h2 : (khTrieToList c2).isEmpty <;> rw [h2] at ho2
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ho1 ho2
          rw [← ho1, ← ho2] at heq_fst
          exact hns_ne (Prod.mk.inj heq_fst).1.symm
        · simp at ho2
      · simp at ho1

  have h_T'_entry_eq_eval : ∀ (nh : ℤ) (u v : ℕ),
      tangleDiffEntry T' nh u v = evalAcc diffAcc2 nh u v := by
    intro nh u v
    ext m
    unfold tangleDiffEntry
    rw [h_T'_diff nh]
    obtain ⟨_, hSubD⟩ := hWfAcc2 nh
    cases hfind : (dListOf nh).find? (fun e => Nat.beq e.1.1 u && Nat.beq e.1.2 v) with
    | some e =>
        rcases e with ⟨⟨eu, ev⟩, lc⟩
        have he_mem : ((eu, ev), lc) ∈ dListOf nh := List.mem_of_find?_eq_some hfind
        have h_pred := List.find?_some hfind
        have hand := (Bool.and_eq_true _ _).mp h_pred
        have heu : eu = u := (h_nbeq_t _ _).mp hand.1
        have hev : ev = v := (h_nbeq_t _ _).mp hand.2
        subst eu; subst ev
        obtain ⟨rTrie, cTrie, hu_get, hv_get, rfl, _⟩ := (h_dList_mem nh _).mp he_mem
        obtain ⟨_, _, hSubR⟩ := hSubD u rTrie hu_get
        obtain ⟨_, hWfC⟩ := hSubR v cTrie hv_get
        dsimp only [evalAcc]
        rw [hu_get, Option.getD_some, hv_get, Option.getD_some]
        exact hTF_evalToList cTrie hWfC m
    | none =>
        dsimp only [evalAcc]
        cases hu_get : khTrieGet (getDTrie diffAcc2 nh) u with
        | none => exact hTF_rat0.symm
        | some rTrie =>
            dsimp only [Option.getD]
            cases hv_get : khTrieGet rTrie v with
            | none => exact hTF_rat0.symm
            | some cTrie =>
                dsimp only [Option.getD]
                obtain ⟨_, _, hSubR⟩ := hSubD u rTrie hu_get
                obtain ⟨_, hWfC⟩ := hSubR v cTrie hv_get
                cases hemp : (khTrieToList cTrie).isEmpty
                · exfalso
                  have he_in : ((u, v), khTrieToList cTrie) ∈ dListOf nh :=
                    (h_dList_mem nh _).mpr ⟨rTrie, cTrie, hu_get, hv_get, rfl, hemp⟩
                  have hnone := List.find?_eq_none.mp hfind _ he_in
                  simp at hnone
                · have hnil : khTrieToList cTrie = [] := List.isEmpty_iff.mp hemp
                  cases hm_get : khTrieGet cTrie m with
                  | none => exact hTF_rat0.symm
                  | some w =>
                      have hmem_w := ((hTF_toList cTrie hWfC.1).2 m w).mpr hm_get
                      rw [hnil] at hmem_w
                      cases hmem_w

  
  
  
  refine ⟨h_bNew_eq, hPwT', hNonEmpT', ?_, ?_, ?_⟩
  · intro nh
    rw [h_T'_objs nh, h_oList_eq nh]
  · intro nh
    rw [h_T'_diff nh, h_T'_objs_len nh, h_T'_objs_len (nh + 1)]
    refine ⟨h_dList_nodup nh, fun e he => ?_⟩
    obtain ⟨rTrie, cTrie, hu_get, hv_get, he2_eq, hemp⟩ := (h_dList_mem nh e).mp he
    obtain ⟨_, hSubD⟩ := hWfAcc2 nh
    obtain ⟨hu_lt, _, hSubR⟩ := hSubD e.1.1 rTrie hu_get
    obtain ⟨hv_lt, hWfC⟩ := hSubR e.1.2 cTrie hv_get
    obtain ⟨hNdC, hMemC⟩ := hTF_toList cTrie hWfC.1
    rw [he2_eq]
    refine ⟨hu_lt, hv_lt, ?_, hNdC, ?_⟩
    · intro hnil
      rw [hnil] at hemp
      cases hemp
    · intro ⟨m, w⟩ hmw
      rw [hMemC m w] at hmw
      exact hWfC.2 m w hmw
  · intro nh u hu v hv
    rw [h_T'_objs_len nh] at hu
    rw [h_T'_objs_len (nh + 1)] at hv
    rw [h_T'_entry_eq_eval nh u v]
    exact h_evalAcc2_model nh u hu v hv


theorem kh_attach_model_valid_complex : TrieAndFracSpec → BipartiteCobordismSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool)
      (T T' : KhTangleComplex),
      IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
      ValidTangleComplex (subFrontier crs) (subFrontierCol crs cs) T →
      KhauUnreducedModel (subFrontier crs) (subFrontier (crs ++ [c])) c T T' →
      ValidTangleComplex (subFrontier (crs ++ [c])) (subFrontierCol (crs ++ [c]) (cs ++ [s])) T' :=
by
  intro hTF hCob crs cs c s T T' hSub hV hM
  let B := subFrontier crs
  let col := subFrontierCol crs cs
  let B' := subFrontier (crs ++ [c])
  let col' := subFrontierCol (crs ++ [c]) (cs ++ [s])
  let h0 : ℤ := if c.2.2.2.2 then 0 else -1
  let q0 : ℤ := if c.2.2.2.2 then 1 else -2
  let q1 : ℤ := if c.2.2.2.2 then 2 else -1
  let mOf (X : KhTangleComplex) (h : ℤ) (idx : ℕ) : KhMatching :=
    ((khGetObjs X h).getD idx ([], 0)).1
  let qOf (X : KhTangleComplex) (h : ℤ) (idx : ℕ) : ℤ :=
    ((khGetObjs X h).getD idx ([], 0)).2

  have hEvenSpec : ∀ a : ℤ, khIntEven a = true ↔ Even a :=
    hTF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBip' : IsBipartiteFrontier B' col' :=
    hCob.2.1 (crs ++ [c]) (cs ++ [s]) hSub
  have hCross := hCob.2.2.2 crs cs c s hSub
  have hSmoothBip : ∀ (M : KhMatching) (res : Bool),
      IsBipartiteMatching B col M →
      IsBipartiteMatching B' col' (khSmoothCrossing B M c res).mNew :=
    fun M res hMb => (hCross.2.2.1 M res hMb).2
  have hDeloopDeg := hCross.2.2.2.1
  have hSaddleDeg := hCross.2.2.2.2.1
  have hHorizComp := hCross.2.2.2.2.2.2.1
  have hSaddleNat := hCross.2.2.2.2.2.2.2

  have hV_objs : ∀ h : ℤ, ∀ obj ∈ khGetObjs T h, IsBipartiteMatching B col obj.1 :=
    hV.2.2.2.2.1
  have hV_diff := hV.2.2.2.2.2

  obtain ⟨hM_fr, hM_pw, hM_ne, hM_objs, hM_diff_wf, hM_entry⟩ := hM

  
  have h_list_sum_range : ∀ (N : ℕ) (φ : ℕ → ℚ),
      ((List.range N).map φ).sum = ∑ k ∈ Finset.range N, φ k := by
    intro N φ
    induction N with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp

  have h_list_sum_ne_zero : ∀ {α : Type} (xs : List α) (g : α → ℚ),
      (xs.map g).sum ≠ 0 → ∃ x ∈ xs, g x ≠ 0 := by
    intro α xs g
    induction xs with
    | nil =>
        intro h
        simp at h
    | cons x xs ih =>
        intro h
        rw [List.map_cons, List.sum_cons] at h
        by_cases hgx : g x = 0
        · rw [hgx, zero_add] at h
          obtain ⟨y, hy, hgy⟩ := ih h
          exact ⟨y, List.mem_cons_of_mem x hy, hgy⟩
        · exact ⟨x, List.mem_cons_self, hgx⟩

  have h_getD_mem : ∀ {α : Type} (L : List α) (j : ℕ) (d0 : α),
      j < L.length → L.getD j d0 ∈ L := by
    intro α L j d0 hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj

  have h_map_getD : ∀ {α β : Type} (L : List α) (f : α → β) (j : ℕ) (dα : α) (dβ : β),
      j < L.length → (L.map f).getD j dβ = f (L.getD j dα) := by
    intro α β L f j dα dβ hj
    have hj' : j < (L.map f).length := by simpa using hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
        List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

  have h_range_getD_eq : ∀ {α : Type} (L : List α) (d0 : α),
      (List.range L.length).map (fun j => L.getD j d0) = L := by
    intro α L d0
    induction L with
    | nil => rfl
    | cons x xs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        exact congrArg (x :: ·) ih

  have h_range_getD_sum : ∀ {α : Type} (L : List α) (d0 : α) (Φ : α → ℚ),
      ((List.range L.length).map (fun j => Φ (L.getD j d0))).sum = (L.map Φ).sum := by
    intro α L d0 Φ
    have h1 : (List.range L.length).map (fun j => Φ (L.getD j d0)) =
        ((List.range L.length).map (fun j => L.getD j d0)).map Φ := by
      rw [List.map_map]
      rfl
    rw [h1, h_range_getD_eq L d0]

  have h_flatMap_sum : ∀ {α β : Type} (L : List α) (g : α → List β) (Φ : β → ℚ),
      ((L.flatMap g).map Φ).sum = (L.map (fun a => ((g a).map Φ).sum)).sum := by
    intro α β L g Φ
    induction L with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

  
  have h_khauObj_eq : ∀ (nh : ℤ) (res : Bool) (idx bits : ℕ),
      khauObjOfDesc B c T nh (res, idx, bits) =
        let a := nh - h0
        let hSrc : ℤ := if res then a - 1 else a
        let dq : ℤ := if res then q1 else q0
        let sm := khSmoothCrossing B (mOf T hSrc idx) c res
        (sm.mNew, qOf T hSrc idx + dq + 2 * (khPopcount bits : ℤ) - (sm.loops.length : ℤ)) := by
    intro nh res idx bits
    dsimp only [khauObjOfDesc, h0, q0, q1, mOf, qOf]
    cases c.2.2.2.2 <;> rfl

  have h_q1_sub_q0 : q1 - q0 = 1 := by
    dsimp only [q0, q1]
    cases c.2.2.2.2 <;> rfl

  have h_block_mem : ∀ (objs : List (KhMatching × ℤ)) (res : Bool) (d : Bool × ℕ × ℕ),
      d ∈ khauBlockDescs B c objs res →
        d.1 = res ∧
        d.2.1 < objs.length ∧
        d.2.2 < (1 <<< (khSmoothCrossing B ((objs.getD d.2.1 ([], 0)).1) c res).loops.length) := by
    intro objs res d hd
    unfold khauBlockDescs at hd
    rw [List.mem_flatMap] at hd
    rcases hd with ⟨idx, hidx_mem, hbits_mem⟩
    rw [List.mem_range] at hidx_mem
    rw [List.mem_map] at hbits_mem
    rcases hbits_mem with ⟨bits, hbits_range, rfl⟩
    rw [List.mem_range] at hbits_range
    exact ⟨rfl, hidx_mem, hbits_range⟩

  have h_degDescs_mem : ∀ (nh : ℤ) (d : Bool × ℕ × ℕ),
      d ∈ khauDegDescs B c T nh →
        d.2.1 < (khGetObjs T (if d.1 then (nh - h0) - 1 else nh - h0)).length ∧
        d.2.2 < (1 <<< (khSmoothCrossing B
          (mOf T (if d.1 then (nh - h0) - 1 else nh - h0) d.2.1) c d.1).loops.length) := by
    intro nh d hd
    unfold khauDegDescs at hd
    change d ∈ khauBlockDescs B c (khGetObjs T ((nh - h0) - 1)) true ++
      khauBlockDescs B c (khGetObjs T (nh - h0)) false at hd
    rw [List.mem_append] at hd
    rcases hd with ht | hf
    · obtain ⟨hd1, hd21, hd22⟩ := h_block_mem _ true d ht
      rw [hd1]
      simpa [mOf] using And.intro hd21 hd22
    · obtain ⟨hd1, hd21, hd22⟩ := h_block_mem _ false d hf
      rw [hd1]
      simpa [mOf] using And.intro hd21 hd22

  have h_block_sum : ∀ (objs : List (KhMatching × ℤ)) (res : Bool) (Φ : Bool × ℕ × ℕ → ℚ),
      ((khauBlockDescs B c objs res).map Φ).sum =
        ∑ idx ∈ Finset.range objs.length,
          ∑ bits ∈ Finset.range
            (1 <<< (khSmoothCrossing B ((objs.getD idx ([], 0)).1) c res).loops.length),
            Φ (res, idx, bits) := by
    intro objs res Φ
    unfold khauBlockDescs
    rw [h_flatMap_sum, h_list_sum_range]
    refine Finset.sum_congr rfl (fun idx _ => ?_)
    rw [List.map_map, h_list_sum_range]
    rfl

  have h_obj_bip : ∀ (h : ℤ) (idx : ℕ),
      idx < (khGetObjs T h).length → IsBipartiteMatching B col (mOf T h idx) := by
    intro h idx hidx
    exact hV_objs h ((khGetObjs T h).getD idx ([], 0))
      (h_getD_mem (khGetObjs T h) idx ([], 0) hidx)

  have h_deg_zero : ∀ (Bf : List ℕ) (M0 M1 : KhMatching) (qa qb : ℤ),
      IsDegZeroCob Bf M0 M1 qa qb (fun _ => 0) :=
    fun _ _ _ _ _ _ hm => absurd rfl hm

  have h_diff_deg : ∀ (h : ℤ) (u v : ℕ),
      IsDegZeroCob B (mOf T h u) (mOf T (h + 1) v) (qOf T h u) (qOf T (h + 1) v)
        (tangleDiffEntry T h u v) := by
    intro h u v
    unfold tangleDiffEntry
    cases hfind : (khGetDiff T h).find? (fun e => Nat.beq e.1.1 u && Nat.beq e.1.2 v) with
    | none => exact h_deg_zero B _ _ _ _
    | some p =>
        rcases p with ⟨⟨eu, ev⟩, lc⟩
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        rw [Bool.and_eq_true] at hpred
        have heu : eu = u := Nat.eq_of_beq_eq_true hpred.1
        have hev : ev = v := Nat.eq_of_beq_eq_true hpred.2
        rw [← heu, ← hev]
        exact ((hV_diff h).2.1 ((eu, ev), lc) hmem).2.2.2.2.2

  
  have hConj5 : ∀ nh : ℤ, ∀ obj ∈ khGetObjs T' nh, IsBipartiteMatching B' col' obj.1 := by
    intro nh obj hobj
    rw [hM_objs nh, List.mem_map] at hobj
    rcases hobj with ⟨⟨res, idx, bits⟩, hdesc_mem, hdesc_eq⟩
    have h_idx_lt : idx < (khGetObjs T (if res then (nh - h0) - 1 else nh - h0)).length :=
      (h_degDescs_mem nh (res, idx, bits) hdesc_mem).1
    have hM_bip : IsBipartiteMatching B col
        (mOf T (if res then (nh - h0) - 1 else nh - h0) idx) :=
      h_obj_bip _ idx h_idx_lt
    have hSm_bip := hSmoothBip _ res hM_bip
    rw [← hdesc_eq, h_khauObj_eq]
    exact hSm_bip

  
  have h_deg_attach : ∀ (M0 M1 : KhMatching) (q_src q_tgt dq : ℤ) (res : Bool)
      (f : ℕ → ℚ) (b0 b1 : ℕ),
      IsBipartiteMatching B col M0 →
      IsBipartiteMatching B col M1 →
      IsDegZeroCob B M0 M1 q_src q_tgt f →
      let sm0 := khSmoothCrossing B M0 c res
      let sm1 := khSmoothCrossing B M1 c res
      IsDegZeroCob B' sm0.mNew sm1.mNew
        (q_src + dq + 2 * (khPopcount b0 : ℤ) - (sm0.loops.length : ℤ))
        (q_tgt + dq + 2 * (khPopcount b1 : ℤ) - (sm1.loops.length : ℤ))
        (horizAttachMap B c res M0 M1 f b0 b1) := by
    intro M0 M1 q_src q_tgt dq res f b0 b1 hM0 hM1 hf
    dsimp only
    intro outM hout
    unfold horizAttachMap at hout
    dsimp only at hout
    obtain ⟨mF, _, hprod_ne⟩ := h_list_sum_ne_zero _ _ hout
    have hfmF : f mF ≠ 0 := fun h0f => hprod_ne (by rw [h0f, zero_mul])
    have hinner_ne :
        ((((khHorizDeloopAllBits B (khCyclesOfMatchings M0 M1)
            (khCyclesOfMatchings (khSmoothCrossing B M0 c res).mNew
              (khSmoothCrossing B M1 c res).mNew)
            (khSmoothCrossing B M0 c res) (khSmoothCrossing B M1 c res) mF res res).filter
          (fun qd => Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
          (fun qd => (qd.2.2.2 : ℚ))).sum) ≠ 0 :=
      fun h0i => hprod_ne (by rw [h0i, mul_zero])
    obtain ⟨qd, hqd_filt, _⟩ := h_list_sum_ne_zero _ _ hinner_ne
    rw [List.mem_filter] at hqd_filt
    rcases hqd_filt with ⟨hqd_mem, hqd_beq⟩
    rw [Bool.and_eq_true, Bool.and_eq_true] at hqd_beq
    have hq1 : qd.1 = b0 := Nat.eq_of_beq_eq_true hqd_beq.1.1
    have hq2 : qd.2.1 = b1 := Nat.eq_of_beq_eq_true hqd_beq.1.2
    have hq3 : qd.2.2.1 = outM := Nat.eq_of_beq_eq_true hqd_beq.2
    obtain ⟨hmF_lt, hmF_pop⟩ := hf mF hfmF
    obtain ⟨_, _, hout_lt, hout_pop⟩ := hDeloopDeg M0 M1 res mF qd hM0 hM1 hmF_lt hqd_mem
    rw [hq3] at hout_lt
    rw [hq1, hq2, hq3] at hout_pop
    refine ⟨hout_lt, ?_⟩
    dsimp only [B, B'] at hmF_pop hout_pop ⊢
    omega

  have h_deg_saddle : ∀ (M : KhMatching) (q : ℤ) (sgn : ℚ) (b0 b1 : ℕ),
      IsBipartiteMatching B col M →
      let sm0 := khSmoothCrossing B M c false
      let sm1 := khSmoothCrossing B M c true
      IsDegZeroCob B' sm0.mNew sm1.mNew
        (q + q0 + 2 * (khPopcount b0 : ℤ) - (sm0.loops.length : ℤ))
        (q + q1 + 2 * (khPopcount b1 : ℤ) - (sm1.loops.length : ℤ))
        (fun outM => sgn * horizSaddleMap B c M b0 b1 outM) := by
    intro M q sgn b0 b1 hMb
    dsimp only
    intro outM hout
    have hsad_ne : horizSaddleMap B c M b0 b1 outM ≠ 0 :=
      fun h0s => hout (by dsimp only; rw [h0s, mul_zero])
    unfold horizSaddleMap at hsad_ne
    dsimp only at hsad_ne
    obtain ⟨qd, hqd_filt, _⟩ := h_list_sum_ne_zero _ _ hsad_ne
    rw [List.mem_filter] at hqd_filt
    rcases hqd_filt with ⟨hqd_mem, hqd_beq⟩
    rw [Bool.and_eq_true, Bool.and_eq_true] at hqd_beq
    have hq1 : qd.1 = b0 := Nat.eq_of_beq_eq_true hqd_beq.1.1
    have hq2 : qd.2.1 = b1 := Nat.eq_of_beq_eq_true hqd_beq.1.2
    have hq3 : qd.2.2.1 = outM := Nat.eq_of_beq_eq_true hqd_beq.2
    obtain ⟨_, _, hout_lt, hout_pop⟩ := hSaddleDeg M qd hMb hqd_mem
    rw [hq3] at hout_lt
    rw [hq1, hq2, hq3] at hout_pop
    refine ⟨hout_lt, ?_⟩
    dsimp only [B, B'] at hout_pop ⊢
    omega

  have h_model_deg : ∀ (nh : ℤ) (u v : ℕ),
      u < (khGetObjs T' nh).length →
      v < (khGetObjs T' (nh + 1)).length →
      IsDegZeroCob B'
        ((khGetObjs T' nh).getD u ([], 0)).1
        ((khGetObjs T' (nh + 1)).getD v ([], 0)).1
        ((khGetObjs T' nh).getD u ([], 0)).2
        ((khGetObjs T' (nh + 1)).getD v ([], 0)).2
        (khauDiffModel B c T nh u v) := by
    intro nh u v hu hv
    have hu_d : u < (khauDegDescs B c T nh).length := by
      rw [hM_objs nh, List.length_map] at hu; exact hu
    have hv_d : v < (khauDegDescs B c T (nh + 1)).length := by
      rw [hM_objs (nh + 1), List.length_map] at hv; exact hv
    have h_obj_u : (khGetObjs T' nh).getD u ([], 0) =
        khauObjOfDesc B c T nh ((khauDegDescs B c T nh).getD u (false, 0, 0)) := by
      rw [hM_objs nh]
      exact h_map_getD _ _ u (false, 0, 0) ([], 0) hu_d
    have h_obj_v : (khGetObjs T' (nh + 1)).getD v ([], 0) =
        khauObjOfDesc B c T (nh + 1) ((khauDegDescs B c T (nh + 1)).getD v (false, 0, 0)) := by
      rw [hM_objs (nh + 1)]
      exact h_map_getD _ _ v (false, 0, 0) ([], 0) hv_d
    rw [h_obj_u, h_obj_v]
    have hdu_mem : (khauDegDescs B c T nh).getD u (false, 0, 0) ∈ khauDegDescs B c T nh :=
      h_getD_mem _ u (false, 0, 0) hu_d
    have hdv_mem : (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0) ∈ khauDegDescs B c T (nh + 1) :=
      h_getD_mem _ v (false, 0, 0) hv_d
    rcases hdu_eq : (khauDegDescs B c T nh).getD u (false, 0, 0) with ⟨res_u, idx_u, b_u⟩
    rcases hdv_eq : (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0) with ⟨res_v, idx_v, b_v⟩
    rw [hdu_eq] at hdu_mem
    rw [hdv_eq] at hdv_mem
    have hdu_lt := (h_degDescs_mem nh (res_u, idx_u, b_u) hdu_mem).1
    have hdv_lt := (h_degDescs_mem (nh + 1) (res_v, idx_v, b_v) hdv_mem).1
    have h_a1_sub : (nh + 1) - h0 - 1 = nh - h0 := by omega
    have h_a1 : (nh + 1) - h0 = (nh - h0) + 1 := by omega
    have h_sub_add : (nh - h0 - 1) + 1 = nh - h0 := by omega
    rw [h_khauObj_eq, h_khauObj_eq]
    unfold khauDiffModel
    change IsDegZeroCob B' _ _ _ _
      (let a : ℤ := nh - h0
       let (res_u0, idx_u0, b_u0) := (khauDegDescs B c T nh).getD u (false, 0, 0)
       let (res_v0, idx_v0, b_v0) := (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0)
       if res_u0 then
         if res_v0 then
           horizAttachMap B c true (mOf T (a - 1) idx_u0) (mOf T a idx_v0)
             (tangleDiffEntry T (a - 1) idx_u0 idx_v0) b_u0 b_v0
         else fun _ => 0
       else
         if res_v0 then
           if idx_u0 = idx_v0 then
             fun outM => (if khIntEven a then (1 : ℚ) else -1) *
               horizSaddleMap B c (mOf T a idx_u0) b_u0 b_v0 outM
           else fun _ => 0
         else
           horizAttachMap B c false (mOf T a idx_u0) (mOf T (a + 1) idx_v0)
             (tangleDiffEntry T a idx_u0 idx_v0) b_u0 b_v0)
    rw [hdu_eq, hdv_eq]
    cases res_u <;> cases res_v
    · dsimp only at hdu_lt hdv_lt ⊢
      rw [h_a1] at hdv_lt ⊢
      exact h_deg_attach (mOf T (nh - h0) idx_u) (mOf T ((nh - h0) + 1) idx_v)
        (qOf T (nh - h0) idx_u) (qOf T ((nh - h0) + 1) idx_v) q0 false
        (tangleDiffEntry T (nh - h0) idx_u idx_v) b_u b_v
        (h_obj_bip _ _ hdu_lt) (h_obj_bip _ _ hdv_lt) (h_diff_deg (nh - h0) idx_u idx_v)
    · dsimp only at hdu_lt ⊢
      by_cases hidx : idx_u = idx_v
      · simp only [hidx, ↓reduceIte]
        rw [← hidx, h_a1_sub]
        exact h_deg_saddle (mOf T (nh - h0) idx_u) (qOf T (nh - h0) idx_u)
          (if khIntEven (nh - h0) then 1 else -1) b_u b_v (h_obj_bip _ _ hdu_lt)
      · simp only [hidx, ↓reduceIte]
        exact h_deg_zero B' _ _ _ _
    · dsimp only
      exact h_deg_zero B' _ _ _ _
    · dsimp only at hdu_lt hdv_lt ⊢
      rw [h_a1_sub] at hdv_lt ⊢
      have hd_t := h_diff_deg ((nh - h0) - 1) idx_u idx_v
      rw [h_sub_add] at hd_t
      exact h_deg_attach (mOf T ((nh - h0) - 1) idx_u) (mOf T (nh - h0) idx_v)
        (qOf T ((nh - h0) - 1) idx_u) (qOf T (nh - h0) idx_v) q1 true
        (tangleDiffEntry T ((nh - h0) - 1) idx_u idx_v) b_u b_v
        (h_obj_bip _ _ hdu_lt) (h_obj_bip _ _ hdv_lt) hd_t

  
  have h_nodup_fst_eq : ∀ {α β : Type} (l : List (α × β)) (x y : α × β),
      (l.map Prod.fst).Nodup → x ∈ l → y ∈ l → x.1 = y.1 → x = y := by
    intro α β l x y hnd hx hy hfst
    induction l with
    | nil => nomatch hx
    | cons z zs ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hx with rfl | hxzs <;>
          rcases List.mem_cons.mp hy with rfl | hyzs
        · rfl
        · exfalso
          apply hnd.1
          rw [hfst]
          exact List.mem_map_of_mem hyzs
        · exfalso
          apply hnd.1
          rw [← hfst]
          exact List.mem_map_of_mem hxzs
        · exact ih hnd.2 hxzs hyzs

  have h_find_nodup_pair : ∀ {β : Type} (l : List ((ℕ × ℕ) × β)) (e : (ℕ × ℕ) × β),
      (l.map Prod.fst).Nodup → e ∈ l →
      l.find? (fun x => Nat.beq x.1.1 e.1.1 && Nat.beq x.1.2 e.1.2) = some e := by
    intro β l e hnd he
    cases hfind : l.find? (fun x => Nat.beq x.1.1 e.1.1 && Nat.beq x.1.2 e.1.2) with
    | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind e he
        simp [Nat.beq_refl] at hnone
    | some x =>
        have hx_mem : x ∈ l := List.mem_of_find?_eq_some hfind
        have hx_pred := List.find?_some hfind
        rw [Bool.and_eq_true] at hx_pred
        have hx1 : x.1.1 = e.1.1 := Nat.eq_of_beq_eq_true hx_pred.1
        have hx2 : x.1.2 = e.1.2 := Nat.eq_of_beq_eq_true hx_pred.2
        have hxfst : x.1 = e.1 := Prod.ext hx1 hx2
        exact congrArg some (h_nodup_fst_eq l x e hnd hx_mem he hxfst)

  have hConj6b : ∀ nh : ℤ, ∀ e ∈ khGetDiff T' nh,
      e.1.1 < (khGetObjs T' nh).length ∧
      e.1.2 < (khGetObjs T' (nh + 1)).length ∧
      e.2 ≠ [] ∧
      (e.2.map Prod.fst).Nodup ∧
      (∀ mv ∈ e.2, IsWfFrac mv.2 ∧ khFracIsZero mv.2 = false) ∧
      IsDegZeroCob B'
        ((khGetObjs T' nh).getD e.1.1 ([], 0)).1
        ((khGetObjs T' (nh + 1)).getD e.1.2 ([], 0)).1
        ((khGetObjs T' nh).getD e.1.1 ([], 0)).2
        ((khGetObjs T' (nh + 1)).getD e.1.2 ([], 0)).2
        (evalCobLc e.2) := by
    intro nh e he
    obtain ⟨heu, hev, he_ne, he_nd, he_wf⟩ := (hM_diff_wf nh).2 e he
    refine ⟨heu, hev, he_ne, he_nd, he_wf, ?_⟩
    have h_eval_eq : evalCobLc e.2 = khauDiffModel B c T nh e.1.1 e.1.2 := by
      rw [← hM_entry nh e.1.1 heu e.1.2 hev]
      unfold tangleDiffEntry
      rw [h_find_nodup_pair (khGetDiff T' nh) e (hM_diff_wf nh).1 he]
    rw [h_eval_eq]
    exact h_model_deg nh e.1.1 e.1.2 heu hev

  
  have h_cobCompQ_eq : ∀ (M0 M1 M2 : KhMatching) (f g : ℕ → ℚ) (m02 : ℕ),
      cobCompQ M0 M1 M2 f g m02 =
        ∑ m01 ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M1).length),
          ∑ m12 ∈ Finset.range (1 <<< (khCyclesOfMatchings M1 M2).length),
            f m01 * g m12 *
              (((khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map
                (fun p => (p.2 : ℚ))).sum := by
    intro M0 M1 M2 f g m02
    unfold cobCompQ
    rw [h_list_sum_range]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [h_list_sum_range]

  have h_comp_zero_left : ∀ M0 M1 M2 g m, cobCompQ M0 M1 M2 (fun _ => 0) g m = 0 := by
    intro M0 M1 M2 g m
    rw [h_cobCompQ_eq]
    simp only [zero_mul, Finset.sum_const_zero]

  have h_comp_zero_right : ∀ M0 M1 M2 f m, cobCompQ M0 M1 M2 f (fun _ => 0) m = 0 := by
    intro M0 M1 M2 f m
    rw [h_cobCompQ_eq]
    simp only [mul_zero, zero_mul, Finset.sum_const_zero]

  have h_comp_smul_left : ∀ M0 M1 M2 (c_q : ℚ) f g m,
      cobCompQ M0 M1 M2 (fun x => c_q * f x) g m = c_q * cobCompQ M0 M1 M2 f g m := by
    intro M0 M1 M2 c_q f g m
    rw [h_cobCompQ_eq, h_cobCompQ_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_smul_right : ∀ M0 M1 M2 f (c_q : ℚ) g m,
      cobCompQ M0 M1 M2 f (fun x => c_q * g x) m = c_q * cobCompQ M0 M1 M2 f g m := by
    intro M0 M1 M2 f c_q g m
    rw [h_cobCompQ_eq, h_cobCompQ_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_ham_eq : ∀ (res : Bool) (M0 M1 : KhMatching) (f : ℕ → ℚ) (b0 b1 outM : ℕ),
      horizAttachMap B c res M0 M1 f b0 b1 outM =
        let sm0 := khSmoothCrossing B M0 c res
        let sm1 := khSmoothCrossing B M1 c res
        let c01 := khCyclesOfMatchings M0 M1
        let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
        ∑ mF ∈ Finset.range (1 <<< c01.length),
          f mF *
            (((khHorizDeloopAllBits B c01 cOut sm0 sm1 mF res res).filter (fun qd =>
              Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
              (fun qd => (qd.2.2.2 : ℚ))).sum := by
    intro res M0 M1 f b0 b1 outM
    unfold horizAttachMap
    dsimp only
    rw [h_list_sum_range]

  have h_ham_zero : ∀ res M0 M1 b0 b1 outM,
      horizAttachMap B c res M0 M1 (fun _ => 0) b0 b1 outM = 0 := by
    intro res M0 M1 b0 b1 outM
    rw [h_ham_eq]
    simp only [zero_mul, Finset.sum_const_zero]

  have h_ham_add : ∀ res M0 M1 f₁ f₂ b0 b1 outM,
      horizAttachMap B c res M0 M1 (fun m => f₁ m + f₂ m) b0 b1 outM =
        horizAttachMap B c res M0 M1 f₁ b0 b1 outM +
          horizAttachMap B c res M0 M1 f₂ b0 b1 outM := by
    intro res M0 M1 f₁ f₂ b0 b1 outM
    rw [h_ham_eq, h_ham_eq, h_ham_eq]
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun mF _ => ?_)
    ring

  have h_ham_sum : ∀ (res : Bool) (M0 M1 : KhMatching) (s : Finset ℕ) (Φ : ℕ → ℕ → ℚ)
      (b0 b1 outM : ℕ),
      horizAttachMap B c res M0 M1 (fun m => ∑ j ∈ s, Φ j m) b0 b1 outM =
        ∑ j ∈ s, horizAttachMap B c res M0 M1 (Φ j) b0 b1 outM := by
    intro res M0 M1 s Φ b0 b1 outM
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact h_ham_zero res M0 M1 b0 b1 outM
    | @insert x s hx ih =>
        have h_fn : (fun m => ∑ j ∈ insert x s, Φ j m) =
            (fun m => Φ x m + ∑ j ∈ s, Φ j m) := by
          ext m
          exact Finset.sum_insert hx
        rw [h_fn, h_ham_add, ih, Finset.sum_insert hx]

  
  have h_eps_cancel : ∀ a : ℤ,
      (if khIntEven a then (1 : ℚ) else -1) + (if khIntEven (a + 1) then (1 : ℚ) else -1) = 0 := by
    intro a
    cases ha : khIntEven a <;> cases ha1 : khIntEven (a + 1)
    · exfalso
      have hna : ¬ Even a := fun h => by
        have ht := (hEvenSpec a).mpr h
        rw [ha] at ht
        cases ht
      have hea1 : Even (a + 1) := Int.even_add_one.mpr hna
      have ht1 := (hEvenSpec (a + 1)).mpr hea1
      rw [ha1] at ht1
      cases ht1
    · norm_num
    · norm_num
    · exfalso
      have hea : Even a := (hEvenSpec a).mp ha
      have hea1 : Even (a + 1) := (hEvenSpec (a + 1)).mp ha1
      exact (Int.even_add_one.mp hea1) hea

  
  obtain ⟨mNewOf, h_mno⟩ : ∃ f : ℤ → (Bool × ℕ × ℕ) → KhMatching,
      f = fun hCur desc => (khauObjOfDesc B c T hCur desc).1 := ⟨_, rfl⟩
  obtain ⟨diffOfDescs, h_dod⟩ : ∃ f : ℤ → (Bool × ℕ × ℕ) → (Bool × ℕ × ℕ) → ℕ → ℚ,
      f = fun hCur d_u d_v =>
        let aCur : ℤ := hCur - h0
        let (res_u, idx_u, b_u) := d_u
        let (res_v, idx_v, b_v) := d_v
        if res_u then
          if res_v then
            horizAttachMap B c true (mOf T (aCur - 1) idx_u) (mOf T aCur idx_v)
              (tangleDiffEntry T (aCur - 1) idx_u idx_v) b_u b_v
          else fun _ => 0
        else
          if res_v then
            if idx_u = idx_v then
              let sgn : ℚ := if khIntEven aCur then 1 else -1
              fun outM => sgn * horizSaddleMap B c (mOf T aCur idx_u) b_u b_v outM
            else fun _ => 0
          else
            horizAttachMap B c false (mOf T aCur idx_u) (mOf T (aCur + 1) idx_v)
              (tangleDiffEntry T aCur idx_u idx_v) b_u b_v := ⟨_, rfl⟩

  have h_mno_t : ∀ (hCur : ℤ) (idx bits : ℕ),
      mNewOf hCur (true, idx, bits) =
        (khSmoothCrossing B (mOf T ((hCur - h0) - 1) idx) c true).mNew := by
    intro hCur idx bits
    rw [h_mno]
    dsimp only
    rw [h_khauObj_eq]
    rfl

  have h_mno_f : ∀ (hCur : ℤ) (idx bits : ℕ),
      mNewOf hCur (false, idx, bits) =
        (khSmoothCrossing B (mOf T (hCur - h0) idx) c false).mNew := by
    intro hCur idx bits
    rw [h_mno]
    dsimp only
    rw [h_khauObj_eq]
    rfl

  have h_khauDiff_eq : ∀ (hCur : ℤ) (u v : ℕ),
      khauDiffModel B c T hCur u v =
        diffOfDescs hCur
          ((khauDegDescs B c T hCur).getD u (false, 0, 0))
          ((khauDegDescs B c T (hCur + 1)).getD v (false, 0, 0)) := by
    intro hCur u v
    rw [h_dod]
    rfl

  have h_dod_tt : ∀ (hCur : ℤ) (idx_u b_u idx_v b_v : ℕ),
      diffOfDescs hCur (true, idx_u, b_u) (true, idx_v, b_v) =
        horizAttachMap B c true (mOf T ((hCur - h0) - 1) idx_u) (mOf T (hCur - h0) idx_v)
          (tangleDiffEntry T ((hCur - h0) - 1) idx_u idx_v) b_u b_v := by
    intro hCur idx_u b_u idx_v b_v; rw [h_dod]; rfl

  have h_dod_tf : ∀ (hCur : ℤ) (idx_u b_u idx_v b_v : ℕ),
      diffOfDescs hCur (true, idx_u, b_u) (false, idx_v, b_v) = (fun _ => 0) := by
    intro hCur idx_u b_u idx_v b_v; rw [h_dod]; rfl

  have h_dod_ft : ∀ (hCur : ℤ) (idx_u b_u idx_v b_v : ℕ),
      diffOfDescs hCur (false, idx_u, b_u) (true, idx_v, b_v) =
        (if idx_u = idx_v then
          fun outM => (if khIntEven (hCur - h0) then (1 : ℚ) else -1) *
            horizSaddleMap B c (mOf T (hCur - h0) idx_u) b_u b_v outM
        else fun _ => 0) := by
    intro hCur idx_u b_u idx_v b_v; rw [h_dod]; rfl

  have h_dod_ff : ∀ (hCur : ℤ) (idx_u b_u idx_v b_v : ℕ),
      diffOfDescs hCur (false, idx_u, b_u) (false, idx_v, b_v) =
        horizAttachMap B c false (mOf T (hCur - h0) idx_u) (mOf T ((hCur - h0) + 1) idx_v)
          (tangleDiffEntry T (hCur - h0) idx_u idx_v) b_u b_v := by
    intro hCur idx_u b_u idx_v b_v; rw [h_dod]; rfl

  have hConj6c : ∀ (nh : ℤ) (i : ℕ), i < (khGetObjs T' nh).length →
      ∀ (k : ℕ), k < (khGetObjs T' (nh + 2)).length → ∀ outM : ℕ,
      ((List.range (khGetObjs T' (nh + 1)).length).map (fun j =>
        cobCompQ
          ((khGetObjs T' nh).getD i ([], 0)).1
          ((khGetObjs T' (nh + 1)).getD j ([], 0)).1
          ((khGetObjs T' (nh + 2)).getD k ([], 0)).1
          (tangleDiffEntry T' nh i j)
          (tangleDiffEntry T' (nh + 1) j k)
          outM)).sum = 0 := by
    intro nh i hi k hk outM
    let a : ℤ := nh - h0
    have h_nh2 : nh + 1 + 1 = nh + 2 := by omega
    have h_a1_sub : (nh + 1) - h0 - 1 = a := by omega
    have h_a1 : (nh + 1) - h0 = a + 1 := by omega
    have h_a1_add : ((nh + 1) - h0) + 1 = a + 2 := by omega
    have h_a2_sub : (nh + 2) - h0 - 1 = a + 1 := by omega
    have h_a2 : (nh + 2) - h0 = a + 2 := by omega
    have hi_d : i < (khauDegDescs B c T nh).length := by
      rw [hM_objs nh, List.length_map] at hi; exact hi
    have hk_d : k < (khauDegDescs B c T (nh + 2)).length := by
      rw [hM_objs (nh + 2), List.length_map] at hk; exact hk
    let desc_i := (khauDegDescs B c T nh).getD i (false, 0, 0)
    let desc_k := (khauDegDescs B c T (nh + 2)).getD k (false, 0, 0)
    have h_mi : ((khGetObjs T' nh).getD i ([], 0)).1 = mNewOf nh desc_i := by
      rw [hM_objs nh, h_map_getD _ _ i (false, 0, 0) ([], 0) hi_d, h_mno]
    have h_mk : ((khGetObjs T' (nh + 2)).getD k ([], 0)).1 = mNewOf (nh + 2) desc_k := by
      rw [hM_objs (nh + 2), h_map_getD _ _ k (false, 0, 0) ([], 0) hk_d, h_mno]
    obtain ⟨Φ, hΦ⟩ : ∃ f : (Bool × ℕ × ℕ) → ℚ,
        f = fun dj =>
          cobCompQ (mNewOf nh desc_i) (mNewOf (nh + 1) dj) (mNewOf (nh + 2) desc_k)
            (diffOfDescs nh desc_i dj) (diffOfDescs (nh + 1) dj desc_k) outM := ⟨_, rfl⟩
    have hΦ_app : ∀ dj : Bool × ℕ × ℕ,
        Φ dj = cobCompQ (mNewOf nh desc_i) (mNewOf (nh + 1) dj) (mNewOf (nh + 2) desc_k)
          (diffOfDescs nh desc_i dj) (diffOfDescs (nh + 1) dj desc_k) outM := by
      intro dj; rw [hΦ]
    have h_len1 : (khGetObjs T' (nh + 1)).length = (khauDegDescs B c T (nh + 1)).length := by
      rw [hM_objs (nh + 1), List.length_map]
    have h_map_eq :
        (List.range (khGetObjs T' (nh + 1)).length).map (fun j =>
          cobCompQ
            ((khGetObjs T' nh).getD i ([], 0)).1
            ((khGetObjs T' (nh + 1)).getD j ([], 0)).1
            ((khGetObjs T' (nh + 2)).getD k ([], 0)).1
            (tangleDiffEntry T' nh i j)
            (tangleDiffEntry T' (nh + 1) j k)
            outM) =
        (List.range (khauDegDescs B c T (nh + 1)).length).map
          (fun j => Φ ((khauDegDescs B c T (nh + 1)).getD j (false, 0, 0))) := by
      rw [h_len1]
      refine List.map_congr_left (fun j hj_mem => ?_)
      have hj_d : j < (khauDegDescs B c T (nh + 1)).length := List.mem_range.mp hj_mem
      have hj : j < (khGetObjs T' (nh + 1)).length := by rwa [h_len1]
      have hk' : k < (khGetObjs T' (nh + 1 + 1)).length := by rwa [h_nh2]
      have h_mj : ((khGetObjs T' (nh + 1)).getD j ([], 0)).1 =
          mNewOf (nh + 1) ((khauDegDescs B c T (nh + 1)).getD j (false, 0, 0)) := by
        rw [hM_objs (nh + 1), h_map_getD _ _ j (false, 0, 0) ([], 0) hj_d, h_mno]
      have h_dij : tangleDiffEntry T' nh i j =
          diffOfDescs nh desc_i ((khauDegDescs B c T (nh + 1)).getD j (false, 0, 0)) := by
        rw [hM_entry nh i hi j hj, h_khauDiff_eq nh i j]
      have h_djk : tangleDiffEntry T' (nh + 1) j k =
          diffOfDescs (nh + 1) ((khauDegDescs B c T (nh + 1)).getD j (false, 0, 0)) desc_k := by
        rw [hM_entry (nh + 1) j hj k hk', h_khauDiff_eq (nh + 1) j k, h_nh2]
      rw [h_mi, h_mj, h_mk, h_dij, h_djk, hΦ_app]
    rw [h_map_eq, h_range_getD_sum (khauDegDescs B c T (nh + 1)) (false, 0, 0) Φ]
    have h_descs1_split : khauDegDescs B c T (nh + 1) =
        khauBlockDescs B c (khGetObjs T a) true ++
          khauBlockDescs B c (khGetObjs T (a + 1)) false := by
      unfold khauDegDescs
      change khauBlockDescs B c (khGetObjs T ((nh + 1) - h0 - 1)) true ++
        khauBlockDescs B c (khGetObjs T ((nh + 1) - h0)) false = _
      rw [h_a1_sub, h_a1]
    rw [h_descs1_split, List.map_append, List.sum_append, h_block_sum, h_block_sum]

    have hdi_mem : desc_i ∈ khauDegDescs B c T nh := h_getD_mem _ i (false, 0, 0) hi_d
    have hdk_mem : desc_k ∈ khauDegDescs B c T (nh + 2) := h_getD_mem _ k (false, 0, 0) hk_d
    rcases hdi_eq : desc_i with ⟨res_i, idx_i, b_i⟩
    rcases hdk_eq : desc_k with ⟨res_k, idx_k, b_k⟩
    rw [hdi_eq] at hdi_mem hΦ_app
    rw [hdk_eq] at hdk_mem hΦ_app
    have h_idx_i_raw := (h_degDescs_mem nh (res_i, idx_i, b_i) hdi_mem).1
    have h_idx_k_raw := (h_degDescs_mem (nh + 2) (res_k, idx_k, b_k) hdk_mem).1

    cases res_i <;> cases res_k
    · 
      have h_idx_i : idx_i < (khGetObjs T a).length := h_idx_i_raw
      have h_idx_k : idx_k < (khGetObjs T (a + 2)).length := by
        dsimp only at h_idx_k_raw; rwa [h_a2] at h_idx_k_raw
      have hMi := h_obj_bip a idx_i h_idx_i
      have hMk := h_obj_bip (a + 2) idx_k h_idx_k
      have hS_true :
          (∑ idx_j ∈ Finset.range (khGetObjs T a).length,
            ∑ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T a).getD idx_j ([], 0)).1) c true).loops.length),
              Φ (true, idx_j, b_j)) = 0 := by
        refine Finset.sum_eq_zero (fun idx_j _ => Finset.sum_eq_zero (fun b_j _ => ?_))
        rw [hΦ_app, h_dod_tf]
        exact h_comp_zero_right _ _ _ _ outM
      have hS_false :
          (∑ idx_j ∈ Finset.range (khGetObjs T (a + 1)).length,
            ∑ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T (a + 1)).getD idx_j ([], 0)).1) c false).loops.length),
              Φ (false, idx_j, b_j)) = 0 := by
        have h_collapse : ∀ idx_j ∈ Finset.range (khGetObjs T (a + 1)).length,
            (∑ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T (a + 1)).getD idx_j ([], 0)).1) c false).loops.length),
              Φ (false, idx_j, b_j)) =
            horizAttachMap B c false (mOf T a idx_i) (mOf T (a + 2) idx_k)
              (cobCompQ (mOf T a idx_i) (mOf T (a + 1) idx_j) (mOf T (a + 2) idx_k)
                (tangleDiffEntry T a idx_i idx_j) (tangleDiffEntry T (a + 1) idx_j idx_k))
              b_i b_k outM := by
          intro idx_j h_idx_j_mem
          have hMj := h_obj_bip (a + 1) idx_j (Finset.mem_range.mp h_idx_j_mem)
          have h_inner : ∀ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T (a + 1)).getD idx_j ([], 0)).1) c false).loops.length),
              Φ (false, idx_j, b_j) =
                cobCompQ
                  (khSmoothCrossing B (mOf T a idx_i) c false).mNew
                  (khSmoothCrossing B (mOf T (a + 1) idx_j) c false).mNew
                  (khSmoothCrossing B (mOf T (a + 2) idx_k) c false).mNew
                  (horizAttachMap B c false (mOf T a idx_i) (mOf T (a + 1) idx_j)
                    (tangleDiffEntry T a idx_i idx_j) b_i b_j)
                  (horizAttachMap B c false (mOf T (a + 1) idx_j) (mOf T (a + 2) idx_k)
                    (tangleDiffEntry T (a + 1) idx_j idx_k) b_j b_k)
                  outM := by
            intro b_j _
            rw [hΦ_app, h_mno_f, h_mno_f, h_mno_f, h_dod_ff, h_dod_ff, h_a1_add, h_a1, h_a2]
          rw [Finset.sum_congr rfl h_inner]
          change (∑ b_j ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf T (a + 1) idx_j) c false).loops.length), _) = _
          rw [← h_list_sum_range, ← hHorizComp (mOf T a idx_i) (mOf T (a + 1) idx_j)
            (mOf T (a + 2) idx_k) false _ _ b_i b_k outM hMi hMj hMk]
        rw [Finset.sum_congr rfl h_collapse, ← h_ham_sum]
        have h_d2_zero : (fun m => ∑ idx_j ∈ Finset.range (khGetObjs T (a + 1)).length,
            cobCompQ (mOf T a idx_i) (mOf T (a + 1) idx_j) (mOf T (a + 2) idx_k)
              (tangleDiffEntry T a idx_i idx_j) (tangleDiffEntry T (a + 1) idx_j idx_k) m) =
            (fun _ => 0) := by
          ext m
          rw [← h_list_sum_range]
          exact (hV_diff a).2.2 idx_i h_idx_i idx_k h_idx_k m
        rw [h_d2_zero, h_ham_zero]
      rw [hS_true, hS_false, add_zero]

    · 
      have h_idx_i : idx_i < (khGetObjs T a).length := h_idx_i_raw
      have h_idx_k : idx_k < (khGetObjs T (a + 1)).length := by
        dsimp only at h_idx_k_raw; rwa [h_a2_sub] at h_idx_k_raw
      have hMi := h_obj_bip a idx_i h_idx_i
      have hMk := h_obj_bip (a + 1) idx_k h_idx_k
      have hS_true :
          (∑ idx_j ∈ Finset.range (khGetObjs T a).length,
            ∑ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T a).getD idx_j ([], 0)).1) c true).loops.length),
              Φ (true, idx_j, b_j)) =
          (if khIntEven a then (1 : ℚ) else -1) *
            ((List.range (1 <<< (khSmoothCrossing B (mOf T a idx_i) c true).loops.length)).map (fun bMid =>
              cobCompQ
                (khSmoothCrossing B (mOf T a idx_i) c false).mNew
                (khSmoothCrossing B (mOf T a idx_i) c true).mNew
                (khSmoothCrossing B (mOf T (a + 1) idx_k) c true).mNew
                (horizSaddleMap B c (mOf T a idx_i) b_i bMid)
                (horizAttachMap B c true (mOf T a idx_i) (mOf T (a + 1) idx_k)
                  (tangleDiffEntry T a idx_i idx_k) bMid b_k) outM)).sum := by
        rw [Finset.sum_eq_single idx_i]
        · have h_diag : ∀ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T a).getD idx_i ([], 0)).1) c true).loops.length),
              Φ (true, idx_i, b_j) =
                (if khIntEven a then (1 : ℚ) else -1) *
                  cobCompQ
                    (khSmoothCrossing B (mOf T a idx_i) c false).mNew
                    (khSmoothCrossing B (mOf T a idx_i) c true).mNew
                    (khSmoothCrossing B (mOf T (a + 1) idx_k) c true).mNew
                    (horizSaddleMap B c (mOf T a idx_i) b_i b_j)
                    (horizAttachMap B c true (mOf T a idx_i) (mOf T (a + 1) idx_k)
                      (tangleDiffEntry T a idx_i idx_k) b_j b_k) outM := by
            intro b_j _
            rw [hΦ_app, h_mno_f, h_mno_t, h_mno_t, h_dod_ft, h_dod_tt]
            simp only [↓reduceIte]
            rw [h_a1_sub, h_a1, h_a2_sub]
            exact h_comp_smul_left _ _ _ _ _ _ outM
          rw [Finset.sum_congr rfl h_diag, ← Finset.mul_sum, h_list_sum_range]
        · intro idx_j _ hne
          refine Finset.sum_eq_zero (fun b_j _ => ?_)
          have hne' : idx_i ≠ idx_j := Ne.symm hne
          rw [hΦ_app, h_dod_ft]
          simp only [hne', ↓reduceIte]
          exact h_comp_zero_left _ _ _ _ outM
        · intro hnot
          exact absurd (Finset.mem_range.mpr h_idx_i) hnot
      have hS_false :
          (∑ idx_j ∈ Finset.range (khGetObjs T (a + 1)).length,
            ∑ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T (a + 1)).getD idx_j ([], 0)).1) c false).loops.length),
              Φ (false, idx_j, b_j)) =
          (if khIntEven (a + 1) then (1 : ℚ) else -1) *
            ((List.range (1 <<< (khSmoothCrossing B (mOf T (a + 1) idx_k) c false).loops.length)).map (fun bMid =>
              cobCompQ
                (khSmoothCrossing B (mOf T a idx_i) c false).mNew
                (khSmoothCrossing B (mOf T (a + 1) idx_k) c false).mNew
                (khSmoothCrossing B (mOf T (a + 1) idx_k) c true).mNew
                (horizAttachMap B c false (mOf T a idx_i) (mOf T (a + 1) idx_k)
                  (tangleDiffEntry T a idx_i idx_k) b_i bMid)
                (horizSaddleMap B c (mOf T (a + 1) idx_k) bMid b_k) outM)).sum := by
        rw [Finset.sum_eq_single idx_k]
        · have h_diag : ∀ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T (a + 1)).getD idx_k ([], 0)).1) c false).loops.length),
              Φ (false, idx_k, b_j) =
                (if khIntEven (a + 1) then (1 : ℚ) else -1) *
                  cobCompQ
                    (khSmoothCrossing B (mOf T a idx_i) c false).mNew
                    (khSmoothCrossing B (mOf T (a + 1) idx_k) c false).mNew
                    (khSmoothCrossing B (mOf T (a + 1) idx_k) c true).mNew
                    (horizAttachMap B c false (mOf T a idx_i) (mOf T (a + 1) idx_k)
                      (tangleDiffEntry T a idx_i idx_k) b_i b_j)
                    (horizSaddleMap B c (mOf T (a + 1) idx_k) b_j b_k) outM := by
            intro b_j _
            rw [hΦ_app, h_mno_f, h_mno_f, h_mno_t, h_dod_ff, h_dod_ft]
            simp only [↓reduceIte]
            rw [h_a1, h_a2_sub]
            exact h_comp_smul_right _ _ _ _ _ _ outM
          rw [Finset.sum_congr rfl h_diag, ← Finset.mul_sum, h_list_sum_range]
        · intro idx_j _ hne
          refine Finset.sum_eq_zero (fun b_j _ => ?_)
          rw [hΦ_app, h_dod_ft]
          simp only [hne, ↓reduceIte]
          exact h_comp_zero_right _ _ _ _ outM
        · intro hnot
          exact absurd (Finset.mem_range.mpr h_idx_k) hnot
      rw [hS_true, hS_false,
          hSaddleNat (mOf T a idx_i) (mOf T (a + 1) idx_k)
            (tangleDiffEntry T a idx_i idx_k) b_i b_k outM hMi hMk,
          ← add_mul, h_eps_cancel a, zero_mul]

    · 
      have hS_true :
          (∑ idx_j ∈ Finset.range (khGetObjs T a).length,
            ∑ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T a).getD idx_j ([], 0)).1) c true).loops.length),
              Φ (true, idx_j, b_j)) = 0 := by
        refine Finset.sum_eq_zero (fun idx_j _ => Finset.sum_eq_zero (fun b_j _ => ?_))
        rw [hΦ_app, h_dod_tf]
        exact h_comp_zero_right _ _ _ _ outM
      have hS_false :
          (∑ idx_j ∈ Finset.range (khGetObjs T (a + 1)).length,
            ∑ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T (a + 1)).getD idx_j ([], 0)).1) c false).loops.length),
              Φ (false, idx_j, b_j)) = 0 := by
        refine Finset.sum_eq_zero (fun idx_j _ => Finset.sum_eq_zero (fun b_j _ => ?_))
        rw [hΦ_app, h_dod_tf]
        exact h_comp_zero_left _ _ _ _ outM
      rw [hS_true, hS_false, add_zero]

    · 
      have h_idx_i : idx_i < (khGetObjs T (a - 1)).length := h_idx_i_raw
      have h_idx_k : idx_k < (khGetObjs T (a + 1)).length := by
        dsimp only at h_idx_k_raw; rwa [h_a2_sub] at h_idx_k_raw
      have hMi := h_obj_bip (a - 1) idx_i h_idx_i
      have hMk := h_obj_bip (a + 1) idx_k h_idx_k
      have hS_false :
          (∑ idx_j ∈ Finset.range (khGetObjs T (a + 1)).length,
            ∑ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T (a + 1)).getD idx_j ([], 0)).1) c false).loops.length),
              Φ (false, idx_j, b_j)) = 0 := by
        refine Finset.sum_eq_zero (fun idx_j _ => Finset.sum_eq_zero (fun b_j _ => ?_))
        rw [hΦ_app, h_dod_tf]
        exact h_comp_zero_left _ _ _ _ outM
      have hS_true :
          (∑ idx_j ∈ Finset.range (khGetObjs T a).length,
            ∑ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T a).getD idx_j ([], 0)).1) c true).loops.length),
              Φ (true, idx_j, b_j)) = 0 := by
        have h_collapse : ∀ idx_j ∈ Finset.range (khGetObjs T a).length,
            (∑ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T a).getD idx_j ([], 0)).1) c true).loops.length),
              Φ (true, idx_j, b_j)) =
            horizAttachMap B c true (mOf T (a - 1) idx_i) (mOf T (a + 1) idx_k)
              (cobCompQ (mOf T (a - 1) idx_i) (mOf T a idx_j) (mOf T (a + 1) idx_k)
                (tangleDiffEntry T (a - 1) idx_i idx_j) (tangleDiffEntry T a idx_j idx_k))
              b_i b_k outM := by
          intro idx_j h_idx_j_mem
          have hMj := h_obj_bip a idx_j (Finset.mem_range.mp h_idx_j_mem)
          have h_inner : ∀ b_j ∈ Finset.range
              (1 <<< (khSmoothCrossing B (((khGetObjs T a).getD idx_j ([], 0)).1) c true).loops.length),
              Φ (true, idx_j, b_j) =
                cobCompQ
                  (khSmoothCrossing B (mOf T (a - 1) idx_i) c true).mNew
                  (khSmoothCrossing B (mOf T a idx_j) c true).mNew
                  (khSmoothCrossing B (mOf T (a + 1) idx_k) c true).mNew
                  (horizAttachMap B c true (mOf T (a - 1) idx_i) (mOf T a idx_j)
                    (tangleDiffEntry T (a - 1) idx_i idx_j) b_i b_j)
                  (horizAttachMap B c true (mOf T a idx_j) (mOf T (a + 1) idx_k)
                    (tangleDiffEntry T a idx_j idx_k) b_j b_k)
                  outM := by
            intro b_j _
            rw [hΦ_app, h_mno_t, h_mno_t, h_mno_t, h_dod_tt, h_dod_tt, h_a1_sub, h_a1, h_a2_sub]
          rw [Finset.sum_congr rfl h_inner]
          change (∑ b_j ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf T a idx_j) c true).loops.length), _) = _
          rw [← h_list_sum_range, ← hHorizComp (mOf T (a - 1) idx_i) (mOf T a idx_j)
            (mOf T (a + 1) idx_k) true _ _ b_i b_k outM hMi hMj hMk]
        rw [Finset.sum_congr rfl h_collapse, ← h_ham_sum]
        have h_am1_1 : (a - 1) + 1 = a := by omega
        have h_am1_2 : (a - 1) + 2 = a + 1 := by omega
        have h_d2_zero : (fun m => ∑ idx_j ∈ Finset.range (khGetObjs T a).length,
            cobCompQ (mOf T (a - 1) idx_i) (mOf T a idx_j) (mOf T (a + 1) idx_k)
              (tangleDiffEntry T (a - 1) idx_i idx_j) (tangleDiffEntry T a idx_j idx_k) m) =
            (fun _ => 0) := by
          ext m
          rw [← h_list_sum_range]
          have hd2 := (hV_diff (a - 1)).2.2
          rw [h_am1_1, h_am1_2] at hd2
          exact hd2 idx_i h_idx_i idx_k h_idx_k m
        rw [h_d2_zero, h_ham_zero]
      rw [hS_true, hS_false, add_zero]

  exact ⟨hM_fr, hBip', hM_pw, hM_ne, hConj5,
    fun nh => ⟨(hM_diff_wf nh).1, hConj6b nh, hConj6c nh⟩⟩


theorem kh_attach_model_homotopy_lift : TrieAndFracSpec → BipartiteCobordismSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool)
      (T₁ T₂ T'₁ T'₂ : KhTangleComplex),
      IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
      TangleHomotopyEquiv (subFrontier crs) (subFrontierCol crs cs) T₁ T₂ →
      ValidTangleComplex (subFrontier (crs ++ [c])) (subFrontierCol (crs ++ [c]) (cs ++ [s])) T'₁ →
      ValidTangleComplex (subFrontier (crs ++ [c])) (subFrontierCol (crs ++ [c]) (cs ++ [s])) T'₂ →
      KhauUnreducedModel (subFrontier crs) (subFrontier (crs ++ [c])) c T₁ T'₁ →
      KhauUnreducedModel (subFrontier crs) (subFrontier (crs ++ [c])) c T₂ T'₂ →
      TangleHomotopyEquiv (subFrontier (crs ++ [c])) (subFrontierCol (crs ++ [c]) (cs ++ [s]))
        T'₁ T'₂ :=
by
  intro hTF hCob crs cs c s T₁ T₂ T'₁ T'₂ hSub hEquiv hV1' hV2' hM1 hM2
  let B := subFrontier crs
  let col := subFrontierCol crs cs
  let B' := subFrontier (crs ++ [c])
  let col' := subFrontierCol (crs ++ [c]) (cs ++ [s])
  let h0 : ℤ := if c.2.2.2.2 then 0 else -1
  let q0 : ℤ := if c.2.2.2.2 then 1 else -2
  let q1 : ℤ := if c.2.2.2.2 then 2 else -1
  let mOf (T : KhTangleComplex) (h : ℤ) (i : ℕ) : KhMatching :=
    ((khGetObjs T h).getD i ([], 0)).1
  let qOf (T : KhTangleComplex) (h : ℤ) (i : ℕ) : ℤ :=
    ((khGetObjs T h).getD i ([], 0)).2
  let sadSgn (z : ℤ) : ℚ := if khIntEven z then 1 else -1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hIntEven, _⟩ := hTF
  have hCross := hCob.2.2.2 crs cs c s hSub
  have hDeloopDeg := hCross.2.2.2.1
  have hAttachId := hCross.2.2.2.2.2.1
  have hAttachComp := hCross.2.2.2.2.2.2.1
  have hSaddleNat := hCross.2.2.2.2.2.2.2
  obtain ⟨hV1, hV2, F, G, H, K, hDegF, hDegG, hDegH, hDegK, hChainF, hChainG, hHomH, hHomK⟩ :=
    hEquiv
  obtain ⟨F', hF'_def⟩ : ∃ F', F' = khauLiftMor B c T₁ T₂ F false := ⟨_, rfl⟩
  obtain ⟨G', hG'_def⟩ : ∃ G', G' = khauLiftMor B c T₂ T₁ G false := ⟨_, rfl⟩
  obtain ⟨H', hH'_def⟩ : ∃ H', H' = khauLiftMor B c T₁ T₁ H true := ⟨_, rfl⟩
  obtain ⟨K', hK'_def⟩ : ∃ K', K' = khauLiftMor B c T₂ T₂ K true := ⟨_, rfl⟩

  
  have h_map_getD : ∀ {α β : Type} (l : List α) (f : α → β) (d_in : α) (d_out : β) (u : ℕ),
      u < l.length → (l.map f).getD u d_out = f (l.getD u d_in) := by
    intro α β l f d_in d_out u hu
    have hu_map : u < (l.map f).length := by simpa using hu
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hu_map, List.getElem?_eq_getElem hu,
        Option.getD_some, Option.getD_some, List.getElem_map]

  have h_getD_mem : ∀ {α : Type} (l : List α) (d0 : α) (u : ℕ),
      u < l.length → l.getD u d0 ∈ l := by
    intro α l d0 u hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    simp

  have h_obj_bip : ∀ (T : KhTangleComplex), ValidTangleComplex B col T →
      ∀ (h : ℤ) (i : ℕ), i < (khGetObjs T h).length →
        IsBipartiteMatching B col (mOf T h i) := by
    intro T hVT h i hi
    exact hVT.2.2.2.2.1 h _ (h_getD_mem (khGetObjs T h) ([], 0) i hi)

  have h_exists_nz : ∀ {α : Type} (l : List α) (g : α → ℚ),
      (l.map g).sum ≠ 0 → ∃ x ∈ l, g x ≠ 0 := by
    intro α l g hnz
    induction l with
    | nil => simp at hnz
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons] at hnz
        by_cases hga : g a = 0
        · rw [hga, zero_add] at hnz
          obtain ⟨x, hx, hgx⟩ := ih hnz
          exact ⟨x, List.mem_cons_of_mem a hx, hgx⟩
        · exact ⟨a, List.mem_cons_self, hga⟩

  
  have h_blockDescs_mem : ∀ (objs : List (KhMatching × ℤ)) (res : Bool) (d : Bool × ℕ × ℕ),
      d ∈ khauBlockDescs B c objs res ↔
        d.1 = res ∧ d.2.1 < objs.length ∧
        d.2.2 < (1 <<< (khSmoothCrossing B (objs.getD d.2.1 ([], 0)).1 c res).loops.length) := by
    intro objs res ⟨r, idx, b⟩
    unfold khauBlockDescs
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, bits, hbits, rfl, rfl, rfl⟩
      exact ⟨rfl, hi, hbits⟩
    · rintro ⟨rfl, hidx, hb⟩
      exact ⟨idx, hidx, b, hb, rfl, rfl, rfl⟩

  have h_blockDescs_nodup : ∀ (objs : List (KhMatching × ℤ)) (res : Bool),
      (khauBlockDescs B c objs res).Nodup := by
    intro objs res
    unfold khauBlockDescs
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro idx _
      refine List.Nodup.map ?_ List.nodup_range
      intro b1 b2 h
      injection h with _ h2
      injection h2
    · refine List.Pairwise.imp ?_ List.nodup_range
      intro i1 i2 hne d hd1 hd2
      rw [List.mem_map] at hd1 hd2
      obtain ⟨_, _, rfl⟩ := hd1
      obtain ⟨_, _, heq⟩ := hd2
      injection heq with _ h2
      injection h2 with hidx _
      exact hne hidx.symm

  have h_degDescs_mem : ∀ (T : KhTangleComplex) (nh : ℤ) (d : Bool × ℕ × ℕ),
      d ∈ khauDegDescs B c T nh →
      let hSrc : ℤ := if d.1 then nh - h0 - 1 else nh - h0
      d.2.1 < (khGetObjs T hSrc).length ∧
      d.2.2 < (1 <<< (khSmoothCrossing B (mOf T hSrc d.2.1) c d.1).loops.length) := by
    intro T nh ⟨r, idx, b⟩ hd
    unfold khauDegDescs at hd
    rw [List.mem_append] at hd
    rcases hd with hd_t | hd_f
    · obtain ⟨rfl, hidx, hb⟩ := (h_blockDescs_mem _ true (r, idx, b)).mp hd_t
      exact ⟨hidx, hb⟩
    · obtain ⟨rfl, hidx, hb⟩ := (h_blockDescs_mem _ false (r, idx, b)).mp hd_f
      exact ⟨hidx, hb⟩

  have h_degDescs_nodup : ∀ (T : KhTangleComplex) (nh : ℤ),
      (khauDegDescs B c T nh).Nodup := by
    intro T nh
    unfold khauDegDescs
    rw [List.nodup_append]
    refine ⟨h_blockDescs_nodup _ true, h_blockDescs_nodup _ false, ?_⟩
    intro d1 hd1 d2 hd2 heq
    subst heq
    have h1 := ((h_blockDescs_mem _ true d1).mp hd1).1
    have h2 := ((h_blockDescs_mem _ false d1).mp hd2).1
    rw [h1] at h2
    cases h2

  have h_degDescs_inj : ∀ (T : KhTangleComplex) (nh : ℤ) (u u' : ℕ),
      u < (khauDegDescs B c T nh).length →
      u' < (khauDegDescs B c T nh).length →
      ((khauDegDescs B c T nh).getD u (false, 0, 0) =
        (khauDegDescs B c T nh).getD u' (false, 0, 0) ↔ u = u') := by
    intro T nh u u' hu hu'
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hu',
        Option.getD_some, Option.getD_some]
    exact (h_degDescs_nodup T nh).getElem_inj_iff

  have h_objOfDesc_eq : ∀ (T : KhTangleComplex) (nh : ℤ) (d : Bool × ℕ × ℕ),
      let hSrc : ℤ := if d.1 then nh - h0 - 1 else nh - h0
      let dq : ℤ := if d.1 then q1 else q0
      let sm := khSmoothCrossing B (mOf T hSrc d.2.1) c d.1
      khauObjOfDesc B c T nh d =
        (sm.mNew, qOf T hSrc d.2.1 + dq + 2 * (khPopcount d.2.2 : ℤ) - (sm.loops.length : ℤ)) := by
    intro T nh ⟨r, idx, b⟩
    unfold khauObjOfDesc
    dsimp only [h0, q0, q1, mOf, qOf]
    cases c.2.2.2.2 <;> cases r <;> simp only [Bool.false_eq_true, ↓reduceIte]

  have h_model_len : ∀ (T T' : KhTangleComplex),
      KhauUnreducedModel B B' c T T' →
      ∀ nh : ℤ, (khGetObjs T' nh).length = (khauDegDescs B c T nh).length := by
    intro T T' hM nh
    rw [hM.2.2.2.1 nh, List.length_map]

  have h_model_mOf : ∀ (T T' : KhTangleComplex),
      KhauUnreducedModel B B' c T T' →
      ∀ (nh : ℤ) (u : ℕ), u < (khauDegDescs B c T nh).length →
        let d := (khauDegDescs B c T nh).getD u (false, 0, 0)
        let hSrc : ℤ := if d.1 then nh - h0 - 1 else nh - h0
        mOf T' nh u = (khSmoothCrossing B (mOf T hSrc d.2.1) c d.1).mNew := by
    intro T T' hM nh u hu
    dsimp only [mOf]
    rw [hM.2.2.2.1 nh, h_map_getD _ _ (false, 0, 0) ([], 0) u hu, h_objOfDesc_eq]

  have h_model_qOf : ∀ (T T' : KhTangleComplex),
      KhauUnreducedModel B B' c T T' →
      ∀ (nh : ℤ) (u : ℕ), u < (khauDegDescs B c T nh).length →
        let d := (khauDegDescs B c T nh).getD u (false, 0, 0)
        let hSrc : ℤ := if d.1 then nh - h0 - 1 else nh - h0
        let dq : ℤ := if d.1 then q1 else q0
        let sm := khSmoothCrossing B (mOf T hSrc d.2.1) c d.1
        qOf T' nh u = qOf T hSrc d.2.1 + dq + 2 * (khPopcount d.2.2 : ℤ) - (sm.loops.length : ℤ) := by
    intro T T' hM nh u hu
    dsimp only [qOf]
    rw [hM.2.2.2.1 nh, h_map_getD _ _ (false, 0, 0) ([], 0) u hu, h_objOfDesc_eq]

  have h_liftMor_inbounds : ∀ (X Y : KhTangleComplex) (Φ : ℤ → ℕ → ℕ → ℕ → ℚ)
      (isHom : Bool) (nh : ℤ) (u v : ℕ),
      u < (khauDegDescs B c X nh).length →
      v < (khauDegDescs B c Y (if isHom then nh - 1 else nh)).length →
      let du := (khauDegDescs B c X nh).getD u (false, 0, 0)
      let dv := (khauDegDescs B c Y (if isHom then nh - 1 else nh)).getD v (false, 0, 0)
      khauLiftMor B c X Y Φ isHom nh u v =
        if Bool.beq du.1 dv.1 then
          let a : ℤ := nh - h0
          let hSrc : ℤ := if du.1 then a - 1 else a
          let hTgt : ℤ := if isHom then hSrc - 1 else hSrc
          horizAttachMap B c du.1 (mOf X hSrc du.2.1) (mOf Y hTgt dv.2.1)
            (Φ hSrc du.2.1 dv.2.1) du.2.2 dv.2.2
        else fun _ => 0 := by
    intro X Y Φ isHom nh u v hu hv
    unfold khauLiftMor
    dsimp only
    rw [if_pos ⟨hu, hv⟩]

  have h_liftMor_true_succ : ∀ (X : KhTangleComplex) (Θ : ℤ → ℕ → ℕ → ℕ → ℚ)
      (nh : ℤ) (k u' : ℕ),
      k < (khauDegDescs B c X (nh + 1)).length →
      u' < (khauDegDescs B c X nh).length →
      let dk := (khauDegDescs B c X (nh + 1)).getD k (false, 0, 0)
      let du' := (khauDegDescs B c X nh).getD u' (false, 0, 0)
      khauLiftMor B c X X Θ true (nh + 1) k u' =
        if Bool.beq dk.1 du'.1 then
          let a1 : ℤ := (nh + 1) - h0
          let hSrc : ℤ := if dk.1 then a1 - 1 else a1
          horizAttachMap B c dk.1 (mOf X hSrc dk.2.1) (mOf X (hSrc - 1) du'.2.1)
            (Θ hSrc dk.2.1 du'.2.1) dk.2.2 du'.2.2
        else fun _ => 0 := by
    intro X Θ nh k u' hk hu'
    unfold khauLiftMor
    dsimp only
    rw [add_sub_cancel_right nh 1, if_pos ⟨hk, hu'⟩]
    rfl

  have h_diffModel_eq : ∀ (T : KhTangleComplex) (nh : ℤ) (u v : ℕ),
      let du := (khauDegDescs B c T nh).getD u (false, 0, 0)
      let dv := (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0)
      let a : ℤ := nh - h0
      khauDiffModel B c T nh u v =
        if du.1 then
          if dv.1 then
            horizAttachMap B c true (mOf T (a - 1) du.2.1) (mOf T a dv.2.1)
              (tangleDiffEntry T (a - 1) du.2.1 dv.2.1) du.2.2 dv.2.2
          else fun _ => 0
        else
          if dv.1 then
            if du.2.1 = dv.2.1 then
              fun outM => sadSgn a * horizSaddleMap B c (mOf T a du.2.1) du.2.2 dv.2.2 outM
            else fun _ => 0
          else
            horizAttachMap B c false (mOf T a du.2.1) (mOf T (a + 1) dv.2.1)
              (tangleDiffEntry T a du.2.1 dv.2.1) du.2.2 dv.2.2 := by
    intro T nh u v
    rfl

  have h_diffModel_pred : ∀ (T : KhTangleComplex) (nh : ℤ) (k u' : ℕ),
      let dk := (khauDegDescs B c T (nh - 1)).getD k (false, 0, 0)
      let du' := (khauDegDescs B c T nh).getD u' (false, 0, 0)
      let a1 : ℤ := (nh - 1) - h0
      khauDiffModel B c T (nh - 1) k u' =
        if dk.1 then
          if du'.1 then
            horizAttachMap B c true (mOf T (a1 - 1) dk.2.1) (mOf T a1 du'.2.1)
              (tangleDiffEntry T (a1 - 1) dk.2.1 du'.2.1) dk.2.2 du'.2.2
          else fun _ => 0
        else
          if du'.1 then
            if dk.2.1 = du'.2.1 then
              fun outM => sadSgn a1 * horizSaddleMap B c (mOf T a1 dk.2.1) dk.2.2 du'.2.2 outM
            else fun _ => 0
          else
            horizAttachMap B c false (mOf T a1 dk.2.1) (mOf T (a1 + 1) du'.2.1)
              (tangleDiffEntry T a1 dk.2.1 du'.2.1) dk.2.2 du'.2.2 := by
    intro T nh k u'
    unfold khauDiffModel
    dsimp only
    rw [sub_add_cancel nh 1]

  
  have h_list_sum_range : ∀ (N : ℕ) (φ : ℕ → ℚ),
      ((List.range N).map φ).sum = ∑ k ∈ Finset.range N, φ k := by
    intro N φ
    induction N with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp

  have h_range_map_getD : ∀ {α : Type} (l : List α) (d0 : α),
      (List.range l.length).map (fun k => l.getD k d0) = l := by
    intro α l d0
    induction l with
    | nil => rfl
    | cons x xs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
        rw [ih]

  have h_flatMap_map_sum : ∀ {α β : Type} (xs : List α) (g : α → List β) (Ψ : β → ℚ),
      ((xs.flatMap g).map Ψ).sum = (xs.map (fun x => ((g x).map Ψ).sum)).sum := by
    intro α β xs g Ψ
    induction xs with
    | nil => rfl
    | cons x rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons, ih]

  have h_sum_blockDescs : ∀ (objs : List (KhMatching × ℤ)) (res : Bool) (Ψ : Bool × ℕ × ℕ → ℚ),
      ((khauBlockDescs B c objs res).map Ψ).sum =
        ∑ idx ∈ Finset.range objs.length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (objs.getD idx ([], 0)).1 c res).loops.length),
            Ψ (res, idx, b) := by
    intro objs res Ψ
    unfold khauBlockDescs
    rw [h_flatMap_map_sum, h_list_sum_range]
    refine Finset.sum_congr rfl (fun idx _ => ?_)
    rw [List.map_map]
    exact h_list_sum_range _ (fun b => Ψ (res, idx, b))

  have h_sum_degDescs : ∀ (T T' : KhTangleComplex),
      KhauUnreducedModel B B' c T T' →
      ∀ (nh : ℤ) (φ : ℕ → ℚ) (Ψ : Bool × ℕ × ℕ → ℚ),
        (∀ k < (khauDegDescs B c T nh).length,
          φ k = Ψ ((khauDegDescs B c T nh).getD k (false, 0, 0))) →
        ((List.range (khGetObjs T' nh).length).map φ).sum =
          (∑ idx ∈ Finset.range (khGetObjs T (nh - h0 - 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf T (nh - h0 - 1) idx) c true).loops.length),
              Ψ (true, idx, b)) +
          (∑ idx ∈ Finset.range (khGetObjs T (nh - h0)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf T (nh - h0) idx) c false).loops.length),
              Ψ (false, idx, b)) := by
    intro T T' hM nh φ Ψ hcongr
    rw [h_model_len T T' hM nh]
    have hmap : (List.range (khauDegDescs B c T nh).length).map φ =
        (List.range (khauDegDescs B c T nh).length).map
          (fun k => Ψ ((khauDegDescs B c T nh).getD k (false, 0, 0))) :=
      List.map_congr_left (fun k hk => hcongr k (List.mem_range.mp hk))
    have hcomp : (List.range (khauDegDescs B c T nh).length).map
          (fun k => Ψ ((khauDegDescs B c T nh).getD k (false, 0, 0))) =
        ((List.range (khauDegDescs B c T nh).length).map
          (fun k => (khauDegDescs B c T nh).getD k (false, 0, 0))).map Ψ := by
      rw [List.map_map]
      rfl
    rw [hmap, hcomp, h_range_map_getD]
    unfold khauDegDescs
    dsimp only
    rw [List.map_append, List.sum_append, h_sum_blockDescs, h_sum_blockDescs]

  have h_double_sum_zero : ∀ (N : ℕ) (M : ℕ → ℕ) (φ : ℕ → ℕ → ℚ),
      (∀ idx < N, ∀ b < M idx, φ idx b = 0) →
      (∑ idx ∈ Finset.range N, ∑ b ∈ Finset.range (M idx), φ idx b) = 0 := by
    intro N M φ h0_all
    refine Finset.sum_eq_zero (fun idx hidx => ?_)
    refine Finset.sum_eq_zero (fun b hb => ?_)
    exact h0_all idx (Finset.mem_range.mp hidx) b (Finset.mem_range.mp hb)

  
  have h_attach_eq_sum : ∀ (res : Bool) (M0 M1 : KhMatching) (f : ℕ → ℚ) (b0 b1 outM : ℕ),
      horizAttachMap B c res M0 M1 f b0 b1 outM =
        ∑ mF ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M1).length),
          f mF *
            (((khHorizDeloopAllBits B (khCyclesOfMatchings M0 M1)
                (khCyclesOfMatchings (khSmoothCrossing B M0 c res).mNew
                  (khSmoothCrossing B M1 c res).mNew)
                (khSmoothCrossing B M0 c res) (khSmoothCrossing B M1 c res) mF res res).filter
              (fun qd => Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
              (fun qd => (qd.2.2.2 : ℚ))).sum := by
    intro res M0 M1 f b0 b1 outM
    unfold horizAttachMap
    exact h_list_sum_range _ _

  have h_attach_zero : ∀ (res : Bool) (M0 M1 : KhMatching) (b0 b1 : ℕ),
      horizAttachMap B c res M0 M1 (fun _ => 0) b0 b1 = fun _ => 0 := by
    intro res M0 M1 b0 b1
    funext outM
    rw [h_attach_eq_sum]
    exact Finset.sum_eq_zero (fun _ _ => by ring)

  have h_attach_add : ∀ (res : Bool) (M0 M1 : KhMatching) (f g : ℕ → ℚ) (b0 b1 outM : ℕ),
      horizAttachMap B c res M0 M1 (fun m => f m + g m) b0 b1 outM =
        horizAttachMap B c res M0 M1 f b0 b1 outM +
        horizAttachMap B c res M0 M1 g b0 b1 outM := by
    intro res M0 M1 f g b0 b1 outM
    rw [h_attach_eq_sum, h_attach_eq_sum, h_attach_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring

  have h_attach_sub : ∀ (res : Bool) (M0 M1 : KhMatching) (f g : ℕ → ℚ) (b0 b1 outM : ℕ),
      horizAttachMap B c res M0 M1 (fun m => f m - g m) b0 b1 outM =
        horizAttachMap B c res M0 M1 f b0 b1 outM -
        horizAttachMap B c res M0 M1 g b0 b1 outM := by
    intro res M0 M1 f g b0 b1 outM
    rw [h_attach_eq_sum, h_attach_eq_sum, h_attach_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring

  have h_attach_sum : ∀ (res : Bool) (M0 M1 : KhMatching) (N : ℕ) (Φ : ℕ → ℕ → ℚ)
      (b0 b1 outM : ℕ),
      horizAttachMap B c res M0 M1 (fun m => ∑ k ∈ Finset.range N, Φ k m) b0 b1 outM =
        ∑ k ∈ Finset.range N, horizAttachMap B c res M0 M1 (Φ k) b0 b1 outM := by
    intro res M0 M1 N Φ b0 b1 outM
    rw [h_attach_eq_sum]
    have h_in : ∀ mF ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M1).length),
        (∑ k ∈ Finset.range N, Φ k mF) *
          (((khHorizDeloopAllBits B (khCyclesOfMatchings M0 M1)
              (khCyclesOfMatchings (khSmoothCrossing B M0 c res).mNew
                (khSmoothCrossing B M1 c res).mNew)
              (khSmoothCrossing B M0 c res) (khSmoothCrossing B M1 c res) mF res res).filter
            (fun qd => Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
            (fun qd => (qd.2.2.2 : ℚ))).sum =
        ∑ k ∈ Finset.range N,
          Φ k mF *
            (((khHorizDeloopAllBits B (khCyclesOfMatchings M0 M1)
                (khCyclesOfMatchings (khSmoothCrossing B M0 c res).mNew
                  (khSmoothCrossing B M1 c res).mNew)
                (khSmoothCrossing B M0 c res) (khSmoothCrossing B M1 c res) mF res res).filter
              (fun qd => Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
              (fun qd => (qd.2.2.2 : ℚ))).sum := by
      intro mF _
      exact Finset.sum_mul _ _ _
    rw [Finset.sum_congr rfl h_in, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← h_attach_eq_sum]

  have h_comp_eq_sum : ∀ (M0 M1 M2 : KhMatching) (f g : ℕ → ℚ) (m02 : ℕ),
      cobCompQ M0 M1 M2 f g m02 =
        ∑ m01 ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M1).length),
          ∑ m12 ∈ Finset.range (1 <<< (khCyclesOfMatchings M1 M2).length),
            f m01 * g m12 *
              (((khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map
                (fun p => (p.2 : ℚ))).sum := by
    intro M0 M1 M2 f g m02
    unfold cobCompQ
    rw [h_list_sum_range]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    exact h_list_sum_range _ _

  have h_comp_zero_left : ∀ (M0 M1 M2 : KhMatching) (g : ℕ → ℚ) (m02 : ℕ),
      cobCompQ M0 M1 M2 (fun _ => 0) g m02 = 0 := by
    intro M0 M1 M2 g m02
    rw [h_comp_eq_sum]
    exact h_double_sum_zero _ _ _ (fun _ _ _ _ => by ring)

  have h_comp_zero_right : ∀ (M0 M1 M2 : KhMatching) (f : ℕ → ℚ) (m02 : ℕ),
      cobCompQ M0 M1 M2 f (fun _ => 0) m02 = 0 := by
    intro M0 M1 M2 f m02
    rw [h_comp_eq_sum]
    exact h_double_sum_zero _ _ _ (fun _ _ _ _ => by ring)

  have h_comp_smul_left : ∀ (M0 M1 M2 : KhMatching) (α : ℚ) (f g : ℕ → ℚ) (m02 : ℕ),
      cobCompQ M0 M1 M2 (fun m => α * f m) g m02 = α * cobCompQ M0 M1 M2 f g m02 := by
    intro M0 M1 M2 α f g m02
    rw [h_comp_eq_sum, h_comp_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring

  have h_comp_smul_right : ∀ (M0 M1 M2 : KhMatching) (α : ℚ) (f g : ℕ → ℚ) (m02 : ℕ),
      cobCompQ M0 M1 M2 f (fun m => α * g m) m02 = α * cobCompQ M0 M1 M2 f g m02 := by
    intro M0 M1 M2 α f g m02
    rw [h_comp_eq_sum, h_comp_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring

  have h_block_comp_collapse : ∀ (Z : KhTangleComplex), ValidTangleComplex B col Z →
      ∀ (hMid : ℤ) (r : Bool) (M0 M2 : KhMatching),
        IsBipartiteMatching B col M0 →
        IsBipartiteMatching B col M2 →
        ∀ (f g : ℕ → ℕ → ℚ) (b0 b2 outM : ℕ),
          (∑ idx_m ∈ Finset.range (khGetObjs Z hMid).length,
            ∑ b_m ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Z hMid idx_m) c r).loops.length),
              cobCompQ (khSmoothCrossing B M0 c r).mNew
                (khSmoothCrossing B (mOf Z hMid idx_m) c r).mNew
                (khSmoothCrossing B M2 c r).mNew
                (horizAttachMap B c r M0 (mOf Z hMid idx_m) (f idx_m) b0 b_m)
                (horizAttachMap B c r (mOf Z hMid idx_m) M2 (g idx_m) b_m b2) outM) =
          horizAttachMap B c r M0 M2
            (fun m => ((List.range (khGetObjs Z hMid).length).map (fun idx_m =>
              cobCompQ M0 (mOf Z hMid idx_m) M2 (f idx_m) (g idx_m) m)).sum)
            b0 b2 outM := by
    intro Z hVZ hMid r M0 M2 hM0 hM2 f g b0 b2 outM
    have h_step1 : (∑ idx_m ∈ Finset.range (khGetObjs Z hMid).length,
        ∑ b_m ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Z hMid idx_m) c r).loops.length),
          cobCompQ (khSmoothCrossing B M0 c r).mNew
            (khSmoothCrossing B (mOf Z hMid idx_m) c r).mNew
            (khSmoothCrossing B M2 c r).mNew
            (horizAttachMap B c r M0 (mOf Z hMid idx_m) (f idx_m) b0 b_m)
            (horizAttachMap B c r (mOf Z hMid idx_m) M2 (g idx_m) b_m b2) outM) =
      ∑ idx_m ∈ Finset.range (khGetObjs Z hMid).length,
        horizAttachMap B c r M0 M2
          (cobCompQ M0 (mOf Z hMid idx_m) M2 (f idx_m) (g idx_m)) b0 b2 outM := by
      refine Finset.sum_congr rfl (fun idx_m hidx => ?_)
      have hMm := h_obj_bip Z hVZ hMid idx_m (Finset.mem_range.mp hidx)
      rw [← h_list_sum_range]
      exact (hAttachComp M0 (mOf Z hMid idx_m) M2 r (f idx_m) (g idx_m) b0 b2 outM
        hM0 hMm hM2).symm
    rw [h_step1, ← h_attach_sum]
    have h_fn : (fun m => ∑ idx_m ∈ Finset.range (khGetObjs Z hMid).length,
          cobCompQ M0 (mOf Z hMid idx_m) M2 (f idx_m) (g idx_m) m) =
        (fun m => ((List.range (khGetObjs Z hMid).length).map (fun idx_m =>
          cobCompQ M0 (mOf Z hMid idx_m) M2 (f idx_m) (g idx_m) m)).sum) := by
      funext m
      exact (h_list_sum_range _ _).symm
    rw [h_fn]

  have h_saddle_right_collapse : ∀ (Z : KhTangleComplex) (hMid : ℤ)
      (M_u : KhMatching) (f : ℕ → ℕ → ℚ) (sgn : ℚ) (idx_tgt b_u b_tgt outM : ℕ),
      idx_tgt < (khGetObjs Z hMid).length →
      (∑ idx_m ∈ Finset.range (khGetObjs Z hMid).length,
        ∑ b_m ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Z hMid idx_m) c false).loops.length),
          cobCompQ (khSmoothCrossing B M_u c false).mNew
            (khSmoothCrossing B (mOf Z hMid idx_m) c false).mNew
            (khSmoothCrossing B (mOf Z hMid idx_tgt) c true).mNew
            (horizAttachMap B c false M_u (mOf Z hMid idx_m) (f idx_m) b_u b_m)
            (if idx_m = idx_tgt then
              fun m => sgn * horizSaddleMap B c (mOf Z hMid idx_m) b_m b_tgt m
             else fun _ => 0) outM) =
      sgn * ((List.range (1 <<< (khSmoothCrossing B (mOf Z hMid idx_tgt) c false).loops.length)).map
        (fun b_m =>
          cobCompQ (khSmoothCrossing B M_u c false).mNew
            (khSmoothCrossing B (mOf Z hMid idx_tgt) c false).mNew
            (khSmoothCrossing B (mOf Z hMid idx_tgt) c true).mNew
            (horizAttachMap B c false M_u (mOf Z hMid idx_tgt) (f idx_tgt) b_u b_m)
            (horizSaddleMap B c (mOf Z hMid idx_tgt) b_m b_tgt) outM)).sum := by
    intro Z hMid M_u f sgn idx_tgt b_u b_tgt outM h_tgt
    rw [Finset.sum_eq_single idx_tgt]
    · simp only [↓reduceIte]
      rw [h_list_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b_m _ => ?_)
      exact h_comp_smul_right _ _ _ sgn _ _ outM
    · intro idx_m _ hne
      refine Finset.sum_eq_zero (fun b_m _ => ?_)
      rw [if_neg hne]
      exact h_comp_zero_right _ _ _ _ outM
    · intro hnot
      exact absurd (Finset.mem_range.mpr h_tgt) hnot

  have h_saddle_left_collapse : ∀ (Z : KhTangleComplex) (hMid : ℤ)
      (M_tgt : KhMatching) (g : ℕ → ℕ → ℚ) (sgn : ℚ) (idx_src b_src b_tgt outM : ℕ),
      idx_src < (khGetObjs Z hMid).length →
      (∑ idx_m ∈ Finset.range (khGetObjs Z hMid).length,
        ∑ b_m ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Z hMid idx_m) c true).loops.length),
          cobCompQ (khSmoothCrossing B (mOf Z hMid idx_src) c false).mNew
            (khSmoothCrossing B (mOf Z hMid idx_m) c true).mNew
            (khSmoothCrossing B M_tgt c true).mNew
            (if idx_src = idx_m then
              fun m => sgn * horizSaddleMap B c (mOf Z hMid idx_src) b_src b_m m
             else fun _ => 0)
            (horizAttachMap B c true (mOf Z hMid idx_m) M_tgt (g idx_m) b_m b_tgt) outM) =
      sgn * ((List.range (1 <<< (khSmoothCrossing B (mOf Z hMid idx_src) c true).loops.length)).map
        (fun b_m =>
          cobCompQ (khSmoothCrossing B (mOf Z hMid idx_src) c false).mNew
            (khSmoothCrossing B (mOf Z hMid idx_src) c true).mNew
            (khSmoothCrossing B M_tgt c true).mNew
            (horizSaddleMap B c (mOf Z hMid idx_src) b_src b_m)
            (horizAttachMap B c true (mOf Z hMid idx_src) M_tgt (g idx_src) b_m b_tgt) outM)).sum := by
    intro Z hMid M_tgt g sgn idx_src b_src b_tgt outM h_src
    rw [Finset.sum_eq_single idx_src]
    · simp only [↓reduceIte]
      rw [h_list_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b_m _ => ?_)
      exact h_comp_smul_left _ _ _ sgn _ _ outM
    · intro idx_m _ hne
      refine Finset.sum_eq_zero (fun b_m _ => ?_)
      rw [if_neg (Ne.symm hne)]
      exact h_comp_zero_left _ _ _ _ outM
    · intro hnot
      exact absurd (Finset.mem_range.mpr h_src) hnot

  
  have h_sadSgn_add_one : ∀ z : ℤ, sadSgn z + sadSgn (z + 1) = 0 := by
    intro z
    dsimp only [sadSgn]
    cases hz : khIntEven z <;> cases hz1 : khIntEven (z + 1)
    · exfalso
      have hne : ¬Even z := fun he => by rw [(hIntEven z).mpr he] at hz; cases hz
      have he1 : Even (z + 1) := Int.even_add_one.mpr hne
      rw [(hIntEven (z + 1)).mpr he1] at hz1
      cases hz1
    · norm_num
    · norm_num
    · exfalso
      have he : Even z := (hIntEven z).mp hz
      have hne : ¬Even z := Int.even_add_one.mp ((hIntEven (z + 1)).mp hz1)
      exact hne he

  have h_sadSgn_sub_one : ∀ a : ℤ, sadSgn (a - 1) + sadSgn a = 0 := by
    intro a
    have h := h_sadSgn_add_one (a - 1)
    rwa [sub_add_cancel a 1] at h

  
  have h_lift_deg_zero : ∀ (X Y X' Y' : KhTangleComplex) (isHom : Bool)
      (Φ : ℤ → ℕ → ℕ → ℕ → ℚ),
      ValidTangleComplex B col X →
      ValidTangleComplex B col Y →
      KhauUnreducedModel B B' c X X' →
      KhauUnreducedModel B B' c Y Y' →
      (∀ h : ℤ, ∀ i < (khGetObjs X h).length,
        ∀ j < (khGetObjs Y (if isHom then h - 1 else h)).length,
        IsDegZeroCob B (mOf X h i) (mOf Y (if isHom then h - 1 else h) j)
          (qOf X h i) (qOf Y (if isHom then h - 1 else h) j) (Φ h i j)) →
      ∀ (nh : ℤ) (u : ℕ), u < (khGetObjs X' nh).length →
        ∀ (v : ℕ), v < (khGetObjs Y' (if isHom then nh - 1 else nh)).length →
          let nhTgt : ℤ := if isHom then nh - 1 else nh
          IsDegZeroCob B' (mOf X' nh u) (mOf Y' nhTgt v)
            (qOf X' nh u) (qOf Y' nhTgt v) (khauLiftMor B c X Y Φ isHom nh u v) := by
    intro X Y X' Y' isHom Φ hVX hVY hMX hMY hDegΦ nh u hu v hv
    let nhTgt : ℤ := if isHom then nh - 1 else nh
    have hu_d : u < (khauDegDescs B c X nh).length := by
      rwa [← h_model_len X X' hMX nh]
    have hv_d : v < (khauDegDescs B c Y nhTgt).length := by
      rwa [← h_model_len Y Y' hMY nhTgt]
    rw [h_liftMor_inbounds X Y Φ isHom nh u v hu_d hv_d]
    let du := (khauDegDescs B c X nh).getD u (false, 0, 0)
    let dv := (khauDegDescs B c Y nhTgt).getD v (false, 0, 0)
    change IsDegZeroCob B' (mOf X' nh u) (mOf Y' nhTgt v) (qOf X' nh u) (qOf Y' nhTgt v)
      (if Bool.beq du.1 dv.1 then
        let a : ℤ := nh - h0
        let hSrc : ℤ := if du.1 then a - 1 else a
        let hTgt : ℤ := if isHom then hSrc - 1 else hSrc
        horizAttachMap B c du.1 (mOf X hSrc du.2.1) (mOf Y hTgt dv.2.1)
          (Φ hSrc du.2.1 dv.2.1) du.2.2 dv.2.2
       else fun _ => 0)
    cases hbeq : Bool.beq du.1 dv.1
    · intro _ hm
      exact absurd rfl hm
    · simp only [↓reduceIte]
      have h_res_eq : dv.1 = du.1 := (beq_iff_eq.mp hbeq).symm
      let r := du.1
      let a : ℤ := nh - h0
      let hSrc : ℤ := if r then a - 1 else a
      let hTgt : ℤ := if isHom then hSrc - 1 else hSrc
      let dq : ℤ := if r then q1 else q0
      have h_tgt_deg : (if dv.1 then nhTgt - h0 - 1 else nhTgt - h0) = hTgt := by
        rw [h_res_eq]
        dsimp only [nhTgt, hTgt, hSrc, r, a]
        cases isHom <;> by_cases h_du1 : du.1 = true <;>
          simp only [h_du1, Bool.false_eq_true, ↓reduceIte] <;> omega
      have hdu_mem := h_degDescs_mem X nh du (h_getD_mem _ _ u hu_d)
      have hdv_mem := h_degDescs_mem Y nhTgt dv (h_getD_mem _ _ v hv_d)
      have h_idx_u : du.2.1 < (khGetObjs X hSrc).length := hdu_mem.1
      have h_idx_v : dv.2.1 < (khGetObjs Y hTgt).length := by
        have hv1 := hdv_mem.1
        rwa [h_tgt_deg] at hv1
      let M0 := mOf X hSrc du.2.1
      let M1 := mOf Y hTgt dv.2.1
      have hM0 : IsBipartiteMatching B col M0 := h_obj_bip X hVX hSrc du.2.1 h_idx_u
      have hM1 : IsBipartiteMatching B col M1 := h_obj_bip Y hVY hTgt dv.2.1 h_idx_v
      have hm_u : mOf X' nh u = (khSmoothCrossing B M0 c r).mNew :=
        h_model_mOf X X' hMX nh u hu_d
      have hm_v : mOf Y' nhTgt v = (khSmoothCrossing B M1 c r).mNew := by
        have hv_m := h_model_mOf Y Y' hMY nhTgt v hv_d
        dsimp only at hv_m
        rw [hv_m]
        change (khSmoothCrossing B (mOf Y (if dv.1 then nhTgt - h0 - 1 else nhTgt - h0) dv.2.1) c dv.1).mNew = _
        rw [h_tgt_deg, h_res_eq]
      have hq_u : qOf X' nh u = qOf X hSrc du.2.1 + dq +
          2 * (khPopcount du.2.2 : ℤ) - ((khSmoothCrossing B M0 c r).loops.length : ℤ) :=
        h_model_qOf X X' hMX nh u hu_d
      have hq_v : qOf Y' nhTgt v = qOf Y hTgt dv.2.1 + dq +
          2 * (khPopcount dv.2.2 : ℤ) - ((khSmoothCrossing B M1 c r).loops.length : ℤ) := by
        have hv_q := h_model_qOf Y Y' hMY nhTgt v hv_d
        dsimp only at hv_q
        rw [hv_q]
        change qOf Y (if dv.1 then nhTgt - h0 - 1 else nhTgt - h0) dv.2.1 +
          (if dv.1 then q1 else q0) + 2 * (khPopcount dv.2.2 : ℤ) -
          ((khSmoothCrossing B (mOf Y (if dv.1 then nhTgt - h0 - 1 else nhTgt - h0) dv.2.1) c dv.1).loops.length : ℤ) = _
        rw [h_tgt_deg, h_res_eq]
      rw [hm_u, hm_v, hq_u, hq_v]
      intro outM h_nz
      unfold horizAttachMap at h_nz
      obtain ⟨mF, _, hmF_prod_nz⟩ := h_exists_nz _ _ h_nz
      have hΦ_nz : Φ hSrc du.2.1 dv.2.1 mF ≠ 0 := by
        intro h0_Φ
        apply hmF_prod_nz
        rw [h0_Φ, zero_mul]
      have h_inner_nz :
          (((khHorizDeloopAllBits B (khCyclesOfMatchings M0 M1)
              (khCyclesOfMatchings (khSmoothCrossing B M0 c r).mNew (khSmoothCrossing B M1 c r).mNew)
              (khSmoothCrossing B M0 c r) (khSmoothCrossing B M1 c r) mF r r).filter
            (fun qd => Nat.beq qd.1 du.2.2 && Nat.beq qd.2.1 dv.2.2 && Nat.beq qd.2.2.1 outM)).map
            (fun qd => (qd.2.2.2 : ℚ))).sum ≠ 0 := by
        intro h0_in
        apply hmF_prod_nz
        rw [h0_in, mul_zero]
      obtain ⟨qd, hqd_filt, _⟩ := h_exists_nz _ _ h_inner_nz
      rw [List.mem_filter] at hqd_filt
      obtain ⟨hqd_mem, hqd_beq⟩ := hqd_filt
      have hqd12 := (Bool.and_eq_true _ _).mp hqd_beq
      have hqd1 := (Bool.and_eq_true _ _).mp hqd12.1
      have h_b0 : qd.1 = du.2.2 := Nat.eq_of_beq_eq_true hqd1.1
      have h_b1 : qd.2.1 = dv.2.2 := Nat.eq_of_beq_eq_true hqd1.2
      have h_out : qd.2.2.1 = outM := Nat.eq_of_beq_eq_true hqd12.2
      obtain ⟨hmF_lt, hmF_pop⟩ := hDegΦ hSrc du.2.1 h_idx_u dv.2.1 h_idx_v mF hΦ_nz
      obtain ⟨_, _, hout_lt, hqd_deg⟩ :=
        hDeloopDeg M0 M1 r mF qd hM0 hM1 hmF_lt hqd_mem
      rw [h_out] at hout_lt
      rw [h_b0, h_b1, h_out] at hqd_deg
      refine ⟨hout_lt, ?_⟩
      dsimp only [IsDegZeroCob, B, B', M0, M1, hTgt] at hmF_pop hqd_deg ⊢
      omega

  have h_beq_ff : Bool.beq false false = true := rfl
  have h_beq_tt : Bool.beq true true = true := rfl

  
  have h_lift_chain_comm : ∀ (X Y X' Y' : KhTangleComplex) (Φ : ℤ → ℕ → ℕ → ℕ → ℚ),
      ValidTangleComplex B col X →
      ValidTangleComplex B col Y →
      KhauUnreducedModel B B' c X X' →
      KhauUnreducedModel B B' c Y Y' →
      (∀ h : ℤ, ∀ i < (khGetObjs X h).length, ∀ j' < (khGetObjs Y (h + 1)).length, ∀ m : ℕ,
        ((List.range (khGetObjs Y h).length).map (fun j =>
          cobCompQ (mOf X h i) (mOf Y h j) (mOf Y (h + 1) j')
            (Φ h i j) (tangleDiffEntry Y h j j') m)).sum =
        ((List.range (khGetObjs X (h + 1)).length).map (fun i' =>
          cobCompQ (mOf X h i) (mOf X (h + 1) i') (mOf Y (h + 1) j')
            (tangleDiffEntry X h i i') (Φ (h + 1) i' j') m)).sum) →
      ∀ (nh : ℤ) (u : ℕ), u < (khGetObjs X' nh).length →
        ∀ (v' : ℕ), v' < (khGetObjs Y' (nh + 1)).length →
          ∀ (outM : ℕ),
            let Φ' := khauLiftMor B c X Y Φ false
            ((List.range (khGetObjs Y' nh).length).map (fun v =>
              cobCompQ (mOf X' nh u) (mOf Y' nh v) (mOf Y' (nh + 1) v')
                (Φ' nh u v) (tangleDiffEntry Y' nh v v') outM)).sum =
            ((List.range (khGetObjs X' (nh + 1)).length).map (fun u' =>
              cobCompQ (mOf X' nh u) (mOf X' (nh + 1) u') (mOf Y' (nh + 1) v')
                (tangleDiffEntry X' nh u u') (Φ' (nh + 1) u' v') outM)).sum := by
    intro X Y X' Y' Φ hVX hVY hMX hMY hCommΦ nh u hu v' hv' outM
    let a : ℤ := nh - h0
    have h_a1_sub : (nh + 1) - h0 - 1 = a := by dsimp [a]; omega
    have h_a1_eq : (nh + 1) - h0 = a + 1 := by dsimp [a]; omega
    have hu_d : u < (khauDegDescs B c X nh).length := by
      rwa [← h_model_len X X' hMX nh]
    have hv'_d : v' < (khauDegDescs B c Y (nh + 1)).length := by
      rwa [← h_model_len Y Y' hMY (nh + 1)]
    let du := (khauDegDescs B c X nh).getD u (false, 0, 0)
    let dv' := (khauDegDescs B c Y (nh + 1)).getD v' (false, 0, 0)
    have hdu_mem := h_degDescs_mem X nh du (h_getD_mem _ _ u hu_d)
    have hdv'_mem := h_degDescs_mem Y (nh + 1) dv' (h_getD_mem _ _ v' hv'_d)
    have hm_u : mOf X' nh u =
        (khSmoothCrossing B (mOf X (if du.1 then a - 1 else a) du.2.1) c du.1).mNew :=
      h_model_mOf X X' hMX nh u hu_d
    have hm_v' : mOf Y' (nh + 1) v' =
        (khSmoothCrossing B (mOf Y (if dv'.1 then (nh + 1) - h0 - 1 else (nh + 1) - h0) dv'.2.1) c dv'.1).mNew :=
      h_model_mOf Y Y' hMY (nh + 1) v' hv'_d

    let Ψ_L : Bool × ℕ × ℕ → ℚ := fun dv =>
      cobCompQ (mOf X' nh u)
        (khSmoothCrossing B (mOf Y (if dv.1 then a - 1 else a) dv.2.1) c dv.1).mNew
        (mOf Y' (nh + 1) v')
        (if Bool.beq du.1 dv.1 then
          let hSrc : ℤ := if du.1 then a - 1 else a
          horizAttachMap B c du.1 (mOf X hSrc du.2.1) (mOf Y hSrc dv.2.1)
            (Φ hSrc du.2.1 dv.2.1) du.2.2 dv.2.2
         else fun _ => 0)
        (if dv.1 then
          if dv'.1 then
            horizAttachMap B c true (mOf Y (a - 1) dv.2.1) (mOf Y a dv'.2.1)
              (tangleDiffEntry Y (a - 1) dv.2.1 dv'.2.1) dv.2.2 dv'.2.2
          else fun _ => 0
         else
          if dv'.1 then
            if dv.2.1 = dv'.2.1 then
              fun m => sadSgn a * horizSaddleMap B c (mOf Y a dv.2.1) dv.2.2 dv'.2.2 m
            else fun _ => 0
          else
            horizAttachMap B c false (mOf Y a dv.2.1) (mOf Y (a + 1) dv'.2.1)
              (tangleDiffEntry Y a dv.2.1 dv'.2.1) dv.2.2 dv'.2.2)
        outM

    have hLHS_split := h_sum_degDescs Y Y' hMY nh
      (fun v => cobCompQ (mOf X' nh u) (mOf Y' nh v) (mOf Y' (nh + 1) v')
        (khauLiftMor B c X Y Φ false nh u v) (tangleDiffEntry Y' nh v v') outM)
      Ψ_L (by
        intro v hv_d
        have hv_len : v < (khGetObjs Y' nh).length := by rwa [h_model_len Y Y' hMY nh]
        rw [h_model_mOf Y Y' hMY nh v hv_d,
            h_liftMor_inbounds X Y Φ false nh u v hu_d hv_d,
            hMY.2.2.2.2.2 nh v hv_len v' hv',
            h_diffModel_eq Y nh v v']
        rfl)

    let Ψ_R : Bool × ℕ × ℕ → ℚ := fun du' =>
      cobCompQ (mOf X' nh u)
        (khSmoothCrossing B (mOf X (if du'.1 then (nh + 1) - h0 - 1 else (nh + 1) - h0) du'.2.1) c du'.1).mNew
        (mOf Y' (nh + 1) v')
        (if du.1 then
          if du'.1 then
            horizAttachMap B c true (mOf X (a - 1) du.2.1) (mOf X a du'.2.1)
              (tangleDiffEntry X (a - 1) du.2.1 du'.2.1) du.2.2 du'.2.2
          else fun _ => 0
         else
          if du'.1 then
            if du.2.1 = du'.2.1 then
              fun m => sadSgn a * horizSaddleMap B c (mOf X a du.2.1) du.2.2 du'.2.2 m
            else fun _ => 0
          else
            horizAttachMap B c false (mOf X a du.2.1) (mOf X (a + 1) du'.2.1)
              (tangleDiffEntry X a du.2.1 du'.2.1) du.2.2 du'.2.2)
        (if Bool.beq du'.1 dv'.1 then
          let a1 : ℤ := (nh + 1) - h0
          let hSrc : ℤ := if du'.1 then a1 - 1 else a1
          horizAttachMap B c du'.1 (mOf X hSrc du'.2.1) (mOf Y hSrc dv'.2.1)
            (Φ hSrc du'.2.1 dv'.2.1) du'.2.2 dv'.2.2
         else fun _ => 0)
        outM

    have hRHS_split := h_sum_degDescs X X' hMX (nh + 1)
      (fun u' => cobCompQ (mOf X' nh u) (mOf X' (nh + 1) u') (mOf Y' (nh + 1) v')
        (tangleDiffEntry X' nh u u') (khauLiftMor B c X Y Φ false (nh + 1) u' v') outM)
      Ψ_R (by
        intro u' hu'_d
        have hu'_len : u' < (khGetObjs X' (nh + 1)).length := by
          rwa [h_model_len X X' hMX (nh + 1)]
        rw [h_model_mOf X X' hMX (nh + 1) u' hu'_d,
            hMX.2.2.2.2.2 nh u hu u' hu'_len,
            h_diffModel_eq X nh u u',
            h_liftMor_inbounds X Y Φ false (nh + 1) u' v' hu'_d hv'_d]
        rfl)

    dsimp only
    rw [hLHS_split, hRHS_split]
    rcases hdu_eq : du with ⟨res_u, idx_u, b_u⟩
    rcases hdv'_eq : dv' with ⟨res_v', idx_v', b_v'⟩
    rw [hdu_eq] at hdu_mem hm_u
    rw [hdv'_eq] at hdv'_mem hm_v'

    cases res_u <;> cases res_v'
    · 
      have h_idx_u : idx_u < (khGetObjs X a).length := hdu_mem.1
      have h_idx_v' : idx_v' < (khGetObjs Y (a + 1)).length := by
        have h := hdv'_mem.1; dsimp only at h; rwa [h_a1_eq] at h
      have hM_u : IsBipartiteMatching B col (mOf X a idx_u) := h_obj_bip X hVX a idx_u h_idx_u
      have hM_v' : IsBipartiteMatching B col (mOf Y (a + 1) idx_v') :=
        h_obj_bip Y hVY (a + 1) idx_v' h_idx_v'
      have hL_t : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0 - 1) idx) c true).loops.length),
            Ψ_L (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_L]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R]
        rw [hdv'_eq]
        exact h_comp_zero_right _ _ _ _ outM
      rw [hL_t, hR_t, zero_add, zero_add]
      have hL_f : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
            Ψ_L (false, idx, b)) =
        horizAttachMap B c false (mOf X a idx_u) (mOf Y (a + 1) idx_v')
          (fun m => ((List.range (khGetObjs Y a).length).map (fun j =>
            cobCompQ (mOf X a idx_u) (mOf Y a j) (mOf Y (a + 1) idx_v')
              (Φ a idx_u j) (tangleDiffEntry Y a j idx_v') m)).sum)
          b_u b_v' outM := by
        have h_in : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
              Ψ_L (false, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs Y a).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y a idx) c false).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
                (khSmoothCrossing B (mOf Y a idx) c false).mNew
                (khSmoothCrossing B (mOf Y (a + 1) idx_v') c false).mNew
                (horizAttachMap B c false (mOf X a idx_u) (mOf Y a idx) (Φ a idx_u idx) b_u b)
                (horizAttachMap B c false (mOf Y a idx) (mOf Y (a + 1) idx_v')
                  (tangleDiffEntry Y a idx idx_v') b b_v') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_L]
          rw [hm_u, hm_v', hdu_eq, hdv'_eq, h_a1_eq]
          simp only [h_beq_ff, Bool.false_eq_true, ↓reduceIte]
        rw [h_in]
        exact h_block_comp_collapse Y hVY a false (mOf X a idx_u) (mOf Y (a + 1) idx_v')
          hM_u hM_v' (fun j => Φ a idx_u j) (fun j => tangleDiffEntry Y a j idx_v')
          b_u b_v' outM
      have hR_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0) idx) c false).loops.length),
            Ψ_R (false, idx, b)) =
        horizAttachMap B c false (mOf X a idx_u) (mOf Y (a + 1) idx_v')
          (fun m => ((List.range (khGetObjs X (a + 1)).length).map (fun i' =>
            cobCompQ (mOf X a idx_u) (mOf X (a + 1) i') (mOf Y (a + 1) idx_v')
              (tangleDiffEntry X a idx_u i') (Φ (a + 1) i' idx_v') m)).sum)
          b_u b_v' outM := by
        rw [h_a1_eq]
        have h_in : (∑ idx ∈ Finset.range (khGetObjs X (a + 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (a + 1) idx) c false).loops.length),
              Ψ_R (false, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs X (a + 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (a + 1) idx) c false).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
                (khSmoothCrossing B (mOf X (a + 1) idx) c false).mNew
                (khSmoothCrossing B (mOf Y (a + 1) idx_v') c false).mNew
                (horizAttachMap B c false (mOf X a idx_u) (mOf X (a + 1) idx)
                  (tangleDiffEntry X a idx_u idx) b_u b)
                (horizAttachMap B c false (mOf X (a + 1) idx) (mOf Y (a + 1) idx_v')
                  (Φ (a + 1) idx idx_v') b b_v') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_R]
          rw [hm_u, hm_v', hdu_eq, hdv'_eq, h_a1_eq]
          simp only [h_beq_ff, Bool.false_eq_true, ↓reduceIte]
        rw [h_in]
        exact h_block_comp_collapse X hVX (a + 1) false (mOf X a idx_u) (mOf Y (a + 1) idx_v')
          hM_u hM_v' (fun i' => tangleDiffEntry X a idx_u i') (fun i' => Φ (a + 1) i' idx_v')
          b_u b_v' outM
      rw [hL_f, hR_f]
      have h_eq_fn : (fun m => ((List.range (khGetObjs Y a).length).map (fun j =>
            cobCompQ (mOf X a idx_u) (mOf Y a j) (mOf Y (a + 1) idx_v')
              (Φ a idx_u j) (tangleDiffEntry Y a j idx_v') m)).sum) =
          (fun m => ((List.range (khGetObjs X (a + 1)).length).map (fun i' =>
            cobCompQ (mOf X a idx_u) (mOf X (a + 1) i') (mOf Y (a + 1) idx_v')
              (tangleDiffEntry X a idx_u i') (Φ (a + 1) i' idx_v') m)).sum) := by
        funext m
        exact hCommΦ a idx_u h_idx_u idx_v' h_idx_v' m
      rw [h_eq_fn]

    · 
      have h_idx_u : idx_u < (khGetObjs X a).length := hdu_mem.1
      have h_idx_v' : idx_v' < (khGetObjs Y a).length := by
        have h := hdv'_mem.1; dsimp only at h; rwa [h_a1_sub] at h
      have hM_u : IsBipartiteMatching B col (mOf X a idx_u) := h_obj_bip X hVX a idx_u h_idx_u
      have hM_v' : IsBipartiteMatching B col (mOf Y a idx_v') := h_obj_bip Y hVY a idx_v' h_idx_v'
      have hL_t : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0 - 1) idx) c true).loops.length),
            Ψ_L (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_L]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0) idx) c false).loops.length),
            Ψ_R (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R]
        rw [hdv'_eq]
        exact h_comp_zero_right _ _ _ _ outM
      rw [hL_t, hR_f, zero_add, add_zero]
      have hL_f : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
            Ψ_L (false, idx, b)) =
        sadSgn a * ((List.range (1 <<< (khSmoothCrossing B (mOf Y a idx_v') c false).loops.length)).map
          (fun b_m =>
            cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
              (khSmoothCrossing B (mOf Y a idx_v') c false).mNew
              (khSmoothCrossing B (mOf Y a idx_v') c true).mNew
              (horizAttachMap B c false (mOf X a idx_u) (mOf Y a idx_v') (Φ a idx_u idx_v') b_u b_m)
              (horizSaddleMap B c (mOf Y a idx_v') b_m b_v') outM)).sum := by
        have h_in : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
              Ψ_L (false, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs Y a).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y a idx) c false).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
                (khSmoothCrossing B (mOf Y a idx) c false).mNew
                (khSmoothCrossing B (mOf Y a idx_v') c true).mNew
                (horizAttachMap B c false (mOf X a idx_u) (mOf Y a idx) (Φ a idx_u idx) b_u b)
                (if idx = idx_v' then
                  fun m => sadSgn a * horizSaddleMap B c (mOf Y a idx) b b_v' m
                 else fun _ => 0) outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_L]
          rw [hm_u, hm_v', hdu_eq, hdv'_eq, h_a1_sub]
          simp only [h_beq_ff, Bool.false_eq_true, ↓reduceIte]
        rw [h_in]
        exact h_saddle_right_collapse Y a (mOf X a idx_u) (fun idx => Φ a idx_u idx)
          (sadSgn a) idx_v' b_u b_v' outM h_idx_v'
      have hR_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R (true, idx, b)) =
        sadSgn a * ((List.range (1 <<< (khSmoothCrossing B (mOf X a idx_u) c true).loops.length)).map
          (fun b_m =>
            cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
              (khSmoothCrossing B (mOf X a idx_u) c true).mNew
              (khSmoothCrossing B (mOf Y a idx_v') c true).mNew
              (horizSaddleMap B c (mOf X a idx_u) b_u b_m)
              (horizAttachMap B c true (mOf X a idx_u) (mOf Y a idx_v') (Φ a idx_u idx_v') b_m b_v') outM)).sum := by
        rw [h_a1_sub]
        have h_in : (∑ idx ∈ Finset.range (khGetObjs X a).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X a idx) c true).loops.length),
              Ψ_R (true, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs X a).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X a idx) c true).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
                (khSmoothCrossing B (mOf X a idx) c true).mNew
                (khSmoothCrossing B (mOf Y a idx_v') c true).mNew
                (if idx_u = idx then
                  fun m => sadSgn a * horizSaddleMap B c (mOf X a idx_u) b_u b m
                 else fun _ => 0)
                (horizAttachMap B c true (mOf X a idx) (mOf Y a idx_v') (Φ a idx idx_v') b b_v') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_R]
          rw [hm_u, hm_v', hdu_eq, hdv'_eq, h_a1_sub]
          simp only [h_beq_tt, Bool.false_eq_true, ↓reduceIte]
        rw [h_in]
        exact h_saddle_left_collapse X a (mOf Y a idx_v') (fun idx => Φ a idx idx_v')
          (sadSgn a) idx_u b_u b_v' outM h_idx_u
      rw [hL_f, hR_t, hSaddleNat (mOf X a idx_u) (mOf Y a idx_v') (Φ a idx_u idx_v')
        b_u b_v' outM hM_u hM_v']

    · 
      have hL_t : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0 - 1) idx) c true).loops.length),
            Ψ_L (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_L]
        rw [hdv'_eq]
        exact h_comp_zero_right _ _ _ _ outM
      have hL_f : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
            Ψ_L (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_L]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R]
        rw [hdv'_eq]
        exact h_comp_zero_right _ _ _ _ outM
      have hR_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0) idx) c false).loops.length),
            Ψ_R (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      rw [hL_t, hL_f, hR_t, hR_f]

    · 
      let b_deg : ℤ := a - 1
      have ha_eq_b1 : a = b_deg + 1 := by dsimp [b_deg]; omega
      have h_a1_sub_b1 : (nh + 1) - h0 - 1 = b_deg + 1 := by rw [h_a1_sub, ha_eq_b1]
      have h_idx_u : idx_u < (khGetObjs X b_deg).length := hdu_mem.1
      have h_idx_v' : idx_v' < (khGetObjs Y (b_deg + 1)).length := by
        have h := hdv'_mem.1; dsimp only at h; rwa [h_a1_sub_b1] at h
      have hM_u : IsBipartiteMatching B col (mOf X b_deg idx_u) := h_obj_bip X hVX b_deg idx_u h_idx_u
      have hM_v' : IsBipartiteMatching B col (mOf Y (b_deg + 1) idx_v') :=
        h_obj_bip Y hVY (b_deg + 1) idx_v' h_idx_v'
      have hL_f : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
            Ψ_L (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_L]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0) idx) c false).loops.length),
            Ψ_R (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      rw [hL_f, hR_f, add_zero, add_zero]
      have hL_t : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0 - 1) idx) c true).loops.length),
            Ψ_L (true, idx, b)) =
        horizAttachMap B c true (mOf X b_deg idx_u) (mOf Y (b_deg + 1) idx_v')
          (fun m => ((List.range (khGetObjs Y b_deg).length).map (fun j =>
            cobCompQ (mOf X b_deg idx_u) (mOf Y b_deg j) (mOf Y (b_deg + 1) idx_v')
              (Φ b_deg idx_u j) (tangleDiffEntry Y b_deg j idx_v') m)).sum)
          b_u b_v' outM := by
        have h_in : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0 - 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0 - 1) idx) c true).loops.length),
              Ψ_L (true, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs Y b_deg).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y b_deg idx) c true).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X b_deg idx_u) c true).mNew
                (khSmoothCrossing B (mOf Y b_deg idx) c true).mNew
                (khSmoothCrossing B (mOf Y (b_deg + 1) idx_v') c true).mNew
                (horizAttachMap B c true (mOf X b_deg idx_u) (mOf Y b_deg idx)
                  (Φ b_deg idx_u idx) b_u b)
                (horizAttachMap B c true (mOf Y b_deg idx) (mOf Y (b_deg + 1) idx_v')
                  (tangleDiffEntry Y b_deg idx idx_v') b b_v') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_L]
          rw [hm_u, hm_v', hdu_eq, hdv'_eq, h_a1_sub_b1]
          simp only [h_beq_tt, ↓reduceIte]
          rw [ha_eq_b1]
          simp only [add_sub_cancel_right]
        rw [h_in]
        exact h_block_comp_collapse Y hVY b_deg true (mOf X b_deg idx_u) (mOf Y (b_deg + 1) idx_v')
          hM_u hM_v' (fun j => Φ b_deg idx_u j) (fun j => tangleDiffEntry Y b_deg j idx_v')
          b_u b_v' outM
      have hR_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R (true, idx, b)) =
        horizAttachMap B c true (mOf X b_deg idx_u) (mOf Y (b_deg + 1) idx_v')
          (fun m => ((List.range (khGetObjs X (b_deg + 1)).length).map (fun i' =>
            cobCompQ (mOf X b_deg idx_u) (mOf X (b_deg + 1) i') (mOf Y (b_deg + 1) idx_v')
              (tangleDiffEntry X b_deg idx_u i') (Φ (b_deg + 1) i' idx_v') m)).sum)
          b_u b_v' outM := by
        rw [h_a1_sub_b1]
        have h_in : (∑ idx ∈ Finset.range (khGetObjs X (b_deg + 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (b_deg + 1) idx) c true).loops.length),
              Ψ_R (true, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs X (b_deg + 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (b_deg + 1) idx) c true).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X b_deg idx_u) c true).mNew
                (khSmoothCrossing B (mOf X (b_deg + 1) idx) c true).mNew
                (khSmoothCrossing B (mOf Y (b_deg + 1) idx_v') c true).mNew
                (horizAttachMap B c true (mOf X b_deg idx_u) (mOf X (b_deg + 1) idx)
                  (tangleDiffEntry X b_deg idx_u idx) b_u b)
                (horizAttachMap B c true (mOf X (b_deg + 1) idx) (mOf Y (b_deg + 1) idx_v')
                  (Φ (b_deg + 1) idx idx_v') b b_v') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_R]
          rw [hm_u, hm_v', hdu_eq, hdv'_eq, h_a1_sub_b1]
          simp only [h_beq_tt, ↓reduceIte]
          rw [ha_eq_b1]
          simp only [add_sub_cancel_right]
        rw [h_in]
        exact h_block_comp_collapse X hVX (b_deg + 1) true
          (mOf X b_deg idx_u) (mOf Y (b_deg + 1) idx_v')
          hM_u hM_v' (fun i' => tangleDiffEntry X b_deg idx_u i')
          (fun i' => Φ (b_deg + 1) i' idx_v') b_u b_v' outM
      rw [hL_t, hR_t]
      have h_eq_fn : (fun m => ((List.range (khGetObjs Y b_deg).length).map (fun j =>
            cobCompQ (mOf X b_deg idx_u) (mOf Y b_deg j) (mOf Y (b_deg + 1) idx_v')
              (Φ b_deg idx_u j) (tangleDiffEntry Y b_deg j idx_v') m)).sum) =
          (fun m => ((List.range (khGetObjs X (b_deg + 1)).length).map (fun i' =>
            cobCompQ (mOf X b_deg idx_u) (mOf X (b_deg + 1) i') (mOf Y (b_deg + 1) idx_v')
              (tangleDiffEntry X b_deg idx_u i') (Φ (b_deg + 1) i' idx_v') m)).sum) := by
        funext m
        exact hCommΦ b_deg idx_u h_idx_u idx_v' h_idx_v' m
      rw [h_eq_fn]

  
  have h_id_attach : ∀ (r : Bool) (M_0 M_1 : KhMatching) (idx_0 idx_1 b_0 b_1 outM : ℕ),
      IsBipartiteMatching B col M_1 →
      b_0 < (1 <<< (khSmoothCrossing B M_0 c r).loops.length) →
      b_1 < (1 <<< (khSmoothCrossing B M_1 c r).loops.length) →
      (idx_0 = idx_1 → M_0 = M_1) →
      horizAttachMap B c r M_0 M_1 (fun m => if idx_0 = idx_1 then cobIdQ m else 0) b_0 b_1 outM =
        if (idx_0 = idx_1 ∧ b_0 = b_1) then cobIdQ outM else 0 := by
    intro r M_0 M_1 idx_0 idx_1 b_0 b_1 outM hM1 hb0 hb1 hM_eq
    by_cases h_idx : idx_0 = idx_1
    · have hM01 : M_0 = M_1 := hM_eq h_idx
      subst h_idx
      rw [hM01] at hb0 ⊢
      simp only [↓reduceIte, true_and]
      have h_id := congrFun (hAttachId M_1 r b_0 b_1 hM1 hb0 hb1) outM
      rw [h_id]
      split_ifs <;> rfl
    · simp only [h_idx, ↓reduceIte, false_and]
      exact congrFun (h_attach_zero r M_0 M_1 b_0 b_1) outM

  have h_lift_homotopy_eq : ∀ (X Y X' Y' : KhTangleComplex)
      (Φ Ψ Θ : ℤ → ℕ → ℕ → ℕ → ℚ),
      ValidTangleComplex B col X →
      ValidTangleComplex B col Y →
      KhauUnreducedModel B B' c X X' →
      KhauUnreducedModel B B' c Y Y' →
      (∀ h : ℤ, ∀ i < (khGetObjs X h).length, ∀ i' < (khGetObjs X h).length, ∀ m : ℕ,
        (if i = i' then cobIdQ m else 0) -
          ((List.range (khGetObjs Y h).length).map (fun j =>
            cobCompQ (mOf X h i) (mOf Y h j) (mOf X h i') (Φ h i j) (Ψ h j i') m)).sum =
        ((List.range (khGetObjs X (h - 1)).length).map (fun k =>
          cobCompQ (mOf X h i) (mOf X (h - 1) k) (mOf X h i')
            (Θ h i k) (tangleDiffEntry X (h - 1) k i') m)).sum +
        ((List.range (khGetObjs X (h + 1)).length).map (fun k =>
          cobCompQ (mOf X h i) (mOf X (h + 1) k) (mOf X h i')
            (tangleDiffEntry X h i k) (Θ (h + 1) k i') m)).sum) →
      ∀ (nh : ℤ) (u : ℕ), u < (khGetObjs X' nh).length →
        ∀ (u' : ℕ), u' < (khGetObjs X' nh).length →
          ∀ (outM : ℕ),
            let Φ' := khauLiftMor B c X Y Φ false
            let Ψ' := khauLiftMor B c Y X Ψ false
            let Θ' := khauLiftMor B c X X Θ true
            (if u = u' then cobIdQ outM else 0) -
              ((List.range (khGetObjs Y' nh).length).map (fun v =>
                cobCompQ (mOf X' nh u) (mOf Y' nh v) (mOf X' nh u')
                  (Φ' nh u v) (Ψ' nh v u') outM)).sum =
            ((List.range (khGetObjs X' (nh - 1)).length).map (fun k =>
              cobCompQ (mOf X' nh u) (mOf X' (nh - 1) k) (mOf X' nh u')
                (Θ' nh u k) (tangleDiffEntry X' (nh - 1) k u') outM)).sum +
            ((List.range (khGetObjs X' (nh + 1)).length).map (fun k =>
              cobCompQ (mOf X' nh u) (mOf X' (nh + 1) k) (mOf X' nh u')
                (tangleDiffEntry X' nh u k) (Θ' (nh + 1) k u') outM)).sum := by
    intro X Y X' Y' Φ Ψ Θ hVX hVY hMX hMY hHtpy nh u hu u' hu' outM
    let a : ℤ := nh - h0
    have h_nh_sub_add : (nh - 1) + 1 = nh := sub_add_cancel nh 1
    have h_am1_eq : (nh - 1) - h0 = a - 1 := by dsimp [a]; omega
    have h_ap1_eq : (nh + 1) - h0 = a + 1 := by dsimp [a]; omega
    have h_ap1_sub : (nh + 1) - h0 - 1 = a := by dsimp [a]; omega
    have hu_d : u < (khauDegDescs B c X nh).length := by
      rwa [← h_model_len X X' hMX nh]
    have hu'_d : u' < (khauDegDescs B c X nh).length := by
      rwa [← h_model_len X X' hMX nh]
    let du := (khauDegDescs B c X nh).getD u (false, 0, 0)
    let du' := (khauDegDescs B c X nh).getD u' (false, 0, 0)
    have hdu_mem := h_degDescs_mem X nh du (h_getD_mem _ _ u hu_d)
    have hdu'_mem := h_degDescs_mem X nh du' (h_getD_mem _ _ u' hu'_d)
    have h_uu' : (u = u') ↔ du = du' := (h_degDescs_inj X nh u u' hu_d hu'_d).symm
    have hm_u : mOf X' nh u =
        (khSmoothCrossing B (mOf X (if du.1 then a - 1 else a) du.2.1) c du.1).mNew :=
      h_model_mOf X X' hMX nh u hu_d
    have hm_u' : mOf X' nh u' =
        (khSmoothCrossing B (mOf X (if du'.1 then a - 1 else a) du'.2.1) c du'.1).mNew :=
      h_model_mOf X X' hMX nh u' hu'_d

    let Ψ_FG : Bool × ℕ × ℕ → ℚ := fun dv =>
      cobCompQ (mOf X' nh u)
        (khSmoothCrossing B (mOf Y (if dv.1 then a - 1 else a) dv.2.1) c dv.1).mNew
        (mOf X' nh u')
        (if Bool.beq du.1 dv.1 then
          let hSrc : ℤ := if du.1 then a - 1 else a
          horizAttachMap B c du.1 (mOf X hSrc du.2.1) (mOf Y hSrc dv.2.1)
            (Φ hSrc du.2.1 dv.2.1) du.2.2 dv.2.2
         else fun _ => 0)
        (if Bool.beq dv.1 du'.1 then
          let hSrc : ℤ := if dv.1 then a - 1 else a
          horizAttachMap B c dv.1 (mOf Y hSrc dv.2.1) (mOf X hSrc du'.2.1)
            (Ψ hSrc dv.2.1 du'.2.1) dv.2.2 du'.2.2
         else fun _ => 0)
        outM

    have hFG_split := h_sum_degDescs Y Y' hMY nh
      (fun v => cobCompQ (mOf X' nh u) (mOf Y' nh v) (mOf X' nh u')
        (khauLiftMor B c X Y Φ false nh u v) (khauLiftMor B c Y X Ψ false nh v u') outM)
      Ψ_FG (by
        intro v hv_d
        rw [h_model_mOf Y Y' hMY nh v hv_d,
            h_liftMor_inbounds X Y Φ false nh u v hu_d hv_d,
            h_liftMor_inbounds Y X Ψ false nh v u' hv_d hu'_d]
        rfl)

    let Ψ_R1 : Bool × ℕ × ℕ → ℚ := fun dk =>
      let a1 : ℤ := (nh - 1) - h0
      cobCompQ (mOf X' nh u)
        (khSmoothCrossing B (mOf X (if dk.1 then a1 - 1 else a1) dk.2.1) c dk.1).mNew
        (mOf X' nh u')
        (if Bool.beq du.1 dk.1 then
          let hSrc : ℤ := if du.1 then a - 1 else a
          horizAttachMap B c du.1 (mOf X hSrc du.2.1) (mOf X (hSrc - 1) dk.2.1)
            (Θ hSrc du.2.1 dk.2.1) du.2.2 dk.2.2
         else fun _ => 0)
        (if dk.1 then
          if du'.1 then
            horizAttachMap B c true (mOf X (a1 - 1) dk.2.1) (mOf X a1 du'.2.1)
              (tangleDiffEntry X (a1 - 1) dk.2.1 du'.2.1) dk.2.2 du'.2.2
          else fun _ => 0
         else
          if du'.1 then
            if dk.2.1 = du'.2.1 then
              fun m => sadSgn a1 * horizSaddleMap B c (mOf X a1 dk.2.1) dk.2.2 du'.2.2 m
            else fun _ => 0
          else
            horizAttachMap B c false (mOf X a1 dk.2.1) (mOf X (a1 + 1) du'.2.1)
              (tangleDiffEntry X a1 dk.2.1 du'.2.1) dk.2.2 du'.2.2)
        outM

    have hR1_split := h_sum_degDescs X X' hMX (nh - 1)
      (fun k => cobCompQ (mOf X' nh u) (mOf X' (nh - 1) k) (mOf X' nh u')
        (khauLiftMor B c X X Θ true nh u k) (tangleDiffEntry X' (nh - 1) k u') outM)
      Ψ_R1 (by
        intro k hk_d
        have hk_len : k < (khGetObjs X' (nh - 1)).length := by
          rwa [h_model_len X X' hMX (nh - 1)]
        have hu'_sub : u' < (khGetObjs X' ((nh - 1) + 1)).length := by
          rwa [h_nh_sub_add]
        rw [h_model_mOf X X' hMX (nh - 1) k hk_d,
            h_liftMor_inbounds X X Θ true nh u k hu_d hk_d,
            hMX.2.2.2.2.2 (nh - 1) k hk_len u' hu'_sub,
            h_diffModel_pred X nh k u']
        rfl)

    let Ψ_R2 : Bool × ℕ × ℕ → ℚ := fun dk =>
      let a1 : ℤ := (nh + 1) - h0
      cobCompQ (mOf X' nh u)
        (khSmoothCrossing B (mOf X (if dk.1 then a1 - 1 else a1) dk.2.1) c dk.1).mNew
        (mOf X' nh u')
        (if du.1 then
          if dk.1 then
            horizAttachMap B c true (mOf X (a - 1) du.2.1) (mOf X a dk.2.1)
              (tangleDiffEntry X (a - 1) du.2.1 dk.2.1) du.2.2 dk.2.2
          else fun _ => 0
         else
          if dk.1 then
            if du.2.1 = dk.2.1 then
              fun m => sadSgn a * horizSaddleMap B c (mOf X a du.2.1) du.2.2 dk.2.2 m
            else fun _ => 0
          else
            horizAttachMap B c false (mOf X a du.2.1) (mOf X (a + 1) dk.2.1)
              (tangleDiffEntry X a du.2.1 dk.2.1) du.2.2 dk.2.2)
        (if Bool.beq dk.1 du'.1 then
          let hSrc : ℤ := if dk.1 then a1 - 1 else a1
          horizAttachMap B c dk.1 (mOf X hSrc dk.2.1) (mOf X (hSrc - 1) du'.2.1)
            (Θ hSrc dk.2.1 du'.2.1) dk.2.2 du'.2.2
         else fun _ => 0)
        outM

    have hR2_split := h_sum_degDescs X X' hMX (nh + 1)
      (fun k => cobCompQ (mOf X' nh u) (mOf X' (nh + 1) k) (mOf X' nh u')
        (tangleDiffEntry X' nh u k) (khauLiftMor B c X X Θ true (nh + 1) k u') outM)
      Ψ_R2 (by
        intro k hk_d
        have hk_len : k < (khGetObjs X' (nh + 1)).length := by
          rwa [h_model_len X X' hMX (nh + 1)]
        rw [h_model_mOf X X' hMX (nh + 1) k hk_d,
            hMX.2.2.2.2.2 nh u hu k hk_len,
            h_diffModel_eq X nh u k,
            h_liftMor_true_succ X Θ nh k u' hk_d hu'_d])

    dsimp only
    rw [hFG_split, hR1_split, hR2_split]
    rcases hdu_eq : du with ⟨res_u, idx_u, b_u⟩
    rcases hdu'_eq : du' with ⟨res_u', idx_u', b_u'⟩
    rw [hdu_eq] at hdu_mem hm_u h_uu'
    rw [hdu'_eq] at hdu'_mem hm_u' h_uu'

    cases res_u <;> cases res_u'
    · 
      have h_idx_u : idx_u < (khGetObjs X a).length := hdu_mem.1
      have h_b_u : b_u < (1 <<< (khSmoothCrossing B (mOf X a idx_u) c false).loops.length) :=
        hdu_mem.2
      have h_idx_u' : idx_u' < (khGetObjs X a).length := hdu'_mem.1
      have h_b_u' : b_u' < (1 <<< (khSmoothCrossing B (mOf X a idx_u') c false).loops.length) :=
        hdu'_mem.2
      have hM_u : IsBipartiteMatching B col (mOf X a idx_u) := h_obj_bip X hVX a idx_u h_idx_u
      have hM_u' : IsBipartiteMatching B col (mOf X a idx_u') := h_obj_bip X hVX a idx_u' h_idx_u'
      have h_id_eq : (if u = u' then cobIdQ outM else 0) =
          horizAttachMap B c false (mOf X a idx_u) (mOf X a idx_u')
            (fun m => if idx_u = idx_u' then cobIdQ m else 0) b_u b_u' outM := by
        rw [h_id_attach false (mOf X a idx_u) (mOf X a idx_u') idx_u idx_u' b_u b_u' outM
          hM_u' h_b_u h_b_u' (fun heq => by rw [heq])]
        have h_iff : (u = u') ↔ (idx_u = idx_u' ∧ b_u = b_u') := by
          simp only [h_uu', Prod.mk.injEq, true_and]
        by_cases huu : u = u'
        · rw [if_pos huu, if_pos (h_iff.mp huu)]
        · rw [if_neg huu, if_neg (fun h => huu (h_iff.mpr h))]
      have hFG_t : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0 - 1) idx) c true).loops.length),
            Ψ_FG (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_FG]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR1_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh - 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh - 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R1 (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R1]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR2_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R2 (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R2]
        rw [hdu'_eq]
        exact h_comp_zero_right _ _ _ _ outM
      rw [h_id_eq, hFG_t, hR1_t, hR2_t, zero_add, zero_add, zero_add]
      have hFG_f : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
            Ψ_FG (false, idx, b)) =
        horizAttachMap B c false (mOf X a idx_u) (mOf X a idx_u')
          (fun m => ((List.range (khGetObjs Y a).length).map (fun j =>
            cobCompQ (mOf X a idx_u) (mOf Y a j) (mOf X a idx_u')
              (Φ a idx_u j) (Ψ a j idx_u') m)).sum)
          b_u b_u' outM := by
        have h_in : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
              Ψ_FG (false, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs Y a).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y a idx) c false).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
                (khSmoothCrossing B (mOf Y a idx) c false).mNew
                (khSmoothCrossing B (mOf X a idx_u') c false).mNew
                (horizAttachMap B c false (mOf X a idx_u) (mOf Y a idx) (Φ a idx_u idx) b_u b)
                (horizAttachMap B c false (mOf Y a idx) (mOf X a idx_u') (Ψ a idx idx_u') b b_u') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_FG]
          rw [hm_u, hm_u', hdu_eq, hdu'_eq]
          simp only [h_beq_ff, Bool.false_eq_true, ↓reduceIte]
        rw [h_in]
        exact h_block_comp_collapse Y hVY a false (mOf X a idx_u) (mOf X a idx_u')
          hM_u hM_u' (fun j => Φ a idx_u j) (fun j => Ψ a j idx_u') b_u b_u' outM
      have hR1_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh - 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh - 1) - h0) idx) c false).loops.length),
            Ψ_R1 (false, idx, b)) =
        horizAttachMap B c false (mOf X a idx_u) (mOf X a idx_u')
          (fun m => ((List.range (khGetObjs X (a - 1)).length).map (fun k =>
            cobCompQ (mOf X a idx_u) (mOf X (a - 1) k) (mOf X a idx_u')
              (Θ a idx_u k) (tangleDiffEntry X (a - 1) k idx_u') m)).sum)
          b_u b_u' outM := by
        rw [h_am1_eq]
        have h_in : (∑ idx ∈ Finset.range (khGetObjs X (a - 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (a - 1) idx) c false).loops.length),
              Ψ_R1 (false, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs X (a - 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (a - 1) idx) c false).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
                (khSmoothCrossing B (mOf X (a - 1) idx) c false).mNew
                (khSmoothCrossing B (mOf X a idx_u') c false).mNew
                (horizAttachMap B c false (mOf X a idx_u) (mOf X (a - 1) idx)
                  (Θ a idx_u idx) b_u b)
                (horizAttachMap B c false (mOf X (a - 1) idx) (mOf X a idx_u')
                  (tangleDiffEntry X (a - 1) idx idx_u') b b_u') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_R1]
          rw [hm_u, hm_u', hdu_eq, hdu'_eq, h_am1_eq]
          simp only [h_beq_ff, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]
        rw [h_in]
        exact h_block_comp_collapse X hVX (a - 1) false (mOf X a idx_u) (mOf X a idx_u')
          hM_u hM_u' (fun k => Θ a idx_u k) (fun k => tangleDiffEntry X (a - 1) k idx_u')
          b_u b_u' outM
      have hR2_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0) idx) c false).loops.length),
            Ψ_R2 (false, idx, b)) =
        horizAttachMap B c false (mOf X a idx_u) (mOf X a idx_u')
          (fun m => ((List.range (khGetObjs X (a + 1)).length).map (fun k =>
            cobCompQ (mOf X a idx_u) (mOf X (a + 1) k) (mOf X a idx_u')
              (tangleDiffEntry X a idx_u k) (Θ (a + 1) k idx_u') m)).sum)
          b_u b_u' outM := by
        rw [h_ap1_eq]
        have h_in : (∑ idx ∈ Finset.range (khGetObjs X (a + 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (a + 1) idx) c false).loops.length),
              Ψ_R2 (false, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs X (a + 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (a + 1) idx) c false).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
                (khSmoothCrossing B (mOf X (a + 1) idx) c false).mNew
                (khSmoothCrossing B (mOf X a idx_u') c false).mNew
                (horizAttachMap B c false (mOf X a idx_u) (mOf X (a + 1) idx)
                  (tangleDiffEntry X a idx_u idx) b_u b)
                (horizAttachMap B c false (mOf X (a + 1) idx) (mOf X a idx_u')
                  (Θ (a + 1) idx idx_u') b b_u') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_R2]
          rw [hm_u, hm_u', hdu_eq, hdu'_eq, h_ap1_eq]
          simp only [h_beq_ff, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right]
        rw [h_in]
        exact h_block_comp_collapse X hVX (a + 1) false (mOf X a idx_u) (mOf X a idx_u')
          hM_u hM_u' (fun k => tangleDiffEntry X a idx_u k) (fun k => Θ (a + 1) k idx_u')
          b_u b_u' outM
      rw [hFG_f, hR1_f, hR2_f, ← h_attach_sub, ← h_attach_add]
      have h_eq_fn : (fun m => (if idx_u = idx_u' then cobIdQ m else 0) -
            ((List.range (khGetObjs Y a).length).map (fun j =>
              cobCompQ (mOf X a idx_u) (mOf Y a j) (mOf X a idx_u')
                (Φ a idx_u j) (Ψ a j idx_u') m)).sum) =
          (fun m => ((List.range (khGetObjs X (a - 1)).length).map (fun k =>
              cobCompQ (mOf X a idx_u) (mOf X (a - 1) k) (mOf X a idx_u')
                (Θ a idx_u k) (tangleDiffEntry X (a - 1) k idx_u') m)).sum +
            ((List.range (khGetObjs X (a + 1)).length).map (fun k =>
              cobCompQ (mOf X a idx_u) (mOf X (a + 1) k) (mOf X a idx_u')
                (tangleDiffEntry X a idx_u k) (Θ (a + 1) k idx_u') m)).sum) := by
        funext m
        exact hHtpy a idx_u h_idx_u idx_u' h_idx_u' m
      rw [h_eq_fn]

    · 
      have h_idx_u : idx_u < (khGetObjs X a).length := hdu_mem.1
      have h_idx_u' : idx_u' < (khGetObjs X (a - 1)).length := hdu'_mem.1
      have hM_u : IsBipartiteMatching B col (mOf X a idx_u) := h_obj_bip X hVX a idx_u h_idx_u
      have hM_u' : IsBipartiteMatching B col (mOf X (a - 1) idx_u') :=
        h_obj_bip X hVX (a - 1) idx_u' h_idx_u'
      have hu_ne : u ≠ u' := by
        intro heq
        have h := h_uu'.mp heq
        injection h with hr _
        cases hr
      have hFG_t : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0 - 1) idx) c true).loops.length),
            Ψ_FG (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_FG]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hFG_f : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
            Ψ_FG (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_FG]
        rw [hdu'_eq]
        exact h_comp_zero_right _ _ _ _ outM
      have hR1_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh - 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh - 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R1 (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R1]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR2_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0) idx) c false).loops.length),
            Ψ_R2 (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R2]
        rw [hdu'_eq]
        exact h_comp_zero_right _ _ _ _ outM
      rw [if_neg hu_ne, hFG_t, hFG_f, hR1_t, hR2_f, add_zero, sub_zero, zero_add, add_zero]
      have hR1_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh - 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh - 1) - h0) idx) c false).loops.length),
            Ψ_R1 (false, idx, b)) =
        sadSgn (a - 1) * ((List.range (1 <<< (khSmoothCrossing B (mOf X (a - 1) idx_u') c false).loops.length)).map
          (fun b_m =>
            cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
              (khSmoothCrossing B (mOf X (a - 1) idx_u') c false).mNew
              (khSmoothCrossing B (mOf X (a - 1) idx_u') c true).mNew
              (horizAttachMap B c false (mOf X a idx_u) (mOf X (a - 1) idx_u')
                (Θ a idx_u idx_u') b_u b_m)
              (horizSaddleMap B c (mOf X (a - 1) idx_u') b_m b_u') outM)).sum := by
        rw [h_am1_eq]
        have h_in : (∑ idx ∈ Finset.range (khGetObjs X (a - 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (a - 1) idx) c false).loops.length),
              Ψ_R1 (false, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs X (a - 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (a - 1) idx) c false).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
                (khSmoothCrossing B (mOf X (a - 1) idx) c false).mNew
                (khSmoothCrossing B (mOf X (a - 1) idx_u') c true).mNew
                (horizAttachMap B c false (mOf X a idx_u) (mOf X (a - 1) idx)
                  (Θ a idx_u idx) b_u b)
                (if idx = idx_u' then
                  fun m => sadSgn (a - 1) * horizSaddleMap B c (mOf X (a - 1) idx) b b_u' m
                 else fun _ => 0) outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_R1]
          rw [hm_u, hm_u', hdu_eq, hdu'_eq, h_am1_eq]
          simp only [h_beq_ff, Bool.false_eq_true, ↓reduceIte]
        rw [h_in]
        exact h_saddle_right_collapse X (a - 1) (mOf X a idx_u) (fun idx => Θ a idx_u idx)
          (sadSgn (a - 1)) idx_u' b_u b_u' outM h_idx_u'
      have hR2_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R2 (true, idx, b)) =
        sadSgn a * ((List.range (1 <<< (khSmoothCrossing B (mOf X a idx_u) c true).loops.length)).map
          (fun b_m =>
            cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
              (khSmoothCrossing B (mOf X a idx_u) c true).mNew
              (khSmoothCrossing B (mOf X (a - 1) idx_u') c true).mNew
              (horizSaddleMap B c (mOf X a idx_u) b_u b_m)
              (horizAttachMap B c true (mOf X a idx_u) (mOf X (a - 1) idx_u')
                (Θ a idx_u idx_u') b_m b_u') outM)).sum := by
        rw [h_ap1_sub]
        have h_in : (∑ idx ∈ Finset.range (khGetObjs X a).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X a idx) c true).loops.length),
              Ψ_R2 (true, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs X a).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X a idx) c true).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X a idx_u) c false).mNew
                (khSmoothCrossing B (mOf X a idx) c true).mNew
                (khSmoothCrossing B (mOf X (a - 1) idx_u') c true).mNew
                (if idx_u = idx then
                  fun m => sadSgn a * horizSaddleMap B c (mOf X a idx_u) b_u b m
                 else fun _ => 0)
                (horizAttachMap B c true (mOf X a idx) (mOf X (a - 1) idx_u')
                  (Θ a idx idx_u') b b_u') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_R2]
          rw [hm_u, hm_u', hdu_eq, hdu'_eq, h_ap1_sub]
          simp only [h_beq_tt, Bool.false_eq_true, ↓reduceIte]
        rw [h_in]
        exact h_saddle_left_collapse X a (mOf X (a - 1) idx_u') (fun idx => Θ a idx idx_u')
          (sadSgn a) idx_u b_u b_u' outM h_idx_u
      rw [hR1_f, hR2_t, hSaddleNat (mOf X a idx_u) (mOf X (a - 1) idx_u')
        (Θ a idx_u idx_u') b_u b_u' outM hM_u hM_u', ← add_mul, h_sadSgn_sub_one a, zero_mul]

    · 
      have hu_ne : u ≠ u' := by
        intro heq
        have h := h_uu'.mp heq
        injection h with hr _
        cases hr
      have hFG_t : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0 - 1) idx) c true).loops.length),
            Ψ_FG (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_FG]
        rw [hdu'_eq]
        exact h_comp_zero_right _ _ _ _ outM
      have hFG_f : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
            Ψ_FG (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_FG]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR1_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh - 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh - 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R1 (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R1]
        rw [hdu'_eq]
        exact h_comp_zero_right _ _ _ _ outM
      have hR1_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh - 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh - 1) - h0) idx) c false).loops.length),
            Ψ_R1 (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R1]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR2_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R2 (true, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R2]
        rw [hdu'_eq]
        exact h_comp_zero_right _ _ _ _ outM
      have hR2_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0) idx) c false).loops.length),
            Ψ_R2 (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R2]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      rw [if_neg hu_ne, hFG_t, hFG_f, hR1_t, hR1_f, hR2_t, hR2_f]
      ring

    · 
      let b_deg : ℤ := a - 1
      have ha_eq_b1 : a = b_deg + 1 := by dsimp [b_deg]; omega
      have h_am1_b : (nh - 1) - h0 = b_deg := h_am1_eq
      have h_am1_sub_b : (nh - 1) - h0 - 1 = b_deg - 1 := by rw [h_am1_b]
      have h_ap1_sub_b1 : (nh + 1) - h0 - 1 = b_deg + 1 := by rw [h_ap1_sub, ha_eq_b1]
      have h_idx_u : idx_u < (khGetObjs X b_deg).length := hdu_mem.1
      have h_b_u : b_u < (1 <<< (khSmoothCrossing B (mOf X b_deg idx_u) c true).loops.length) :=
        hdu_mem.2
      have h_idx_u' : idx_u' < (khGetObjs X b_deg).length := hdu'_mem.1
      have h_b_u' : b_u' < (1 <<< (khSmoothCrossing B (mOf X b_deg idx_u') c true).loops.length) :=
        hdu'_mem.2
      have hM_u : IsBipartiteMatching B col (mOf X b_deg idx_u) := h_obj_bip X hVX b_deg idx_u h_idx_u
      have hM_u' : IsBipartiteMatching B col (mOf X b_deg idx_u') :=
        h_obj_bip X hVX b_deg idx_u' h_idx_u'
      have h_id_eq : (if u = u' then cobIdQ outM else 0) =
          horizAttachMap B c true (mOf X b_deg idx_u) (mOf X b_deg idx_u')
            (fun m => if idx_u = idx_u' then cobIdQ m else 0) b_u b_u' outM := by
        rw [h_id_attach true (mOf X b_deg idx_u) (mOf X b_deg idx_u') idx_u idx_u' b_u b_u' outM
          hM_u' h_b_u h_b_u' (fun heq => by rw [heq])]
        have h_iff : (u = u') ↔ (idx_u = idx_u' ∧ b_u = b_u') := by
          simp only [h_uu', Prod.mk.injEq, true_and]
        by_cases huu : u = u'
        · rw [if_pos huu, if_pos (h_iff.mp huu)]
        · rw [if_neg huu, if_neg (fun h => huu (h_iff.mpr h))]
      have hFG_f : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0) idx) c false).loops.length),
            Ψ_FG (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_FG]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR1_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh - 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh - 1) - h0) idx) c false).loops.length),
            Ψ_R1 (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R1]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      have hR2_f : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0) idx) c false).loops.length),
            Ψ_R2 (false, idx, b)) = 0 := by
        refine h_double_sum_zero _ _ _ (fun idx _ b _ => ?_)
        dsimp only [Ψ_R2]
        rw [hdu_eq]
        exact h_comp_zero_left _ _ _ _ outM
      rw [h_id_eq, hFG_f, hR1_f, hR2_f, add_zero, add_zero, add_zero]
      have hFG_t : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0 - 1) idx) c true).loops.length),
            Ψ_FG (true, idx, b)) =
        horizAttachMap B c true (mOf X b_deg idx_u) (mOf X b_deg idx_u')
          (fun m => ((List.range (khGetObjs Y b_deg).length).map (fun j =>
            cobCompQ (mOf X b_deg idx_u) (mOf Y b_deg j) (mOf X b_deg idx_u')
              (Φ b_deg idx_u j) (Ψ b_deg j idx_u') m)).sum)
          b_u b_u' outM := by
        have h_in : (∑ idx ∈ Finset.range (khGetObjs Y (nh - h0 - 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y (nh - h0 - 1) idx) c true).loops.length),
              Ψ_FG (true, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs Y b_deg).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf Y b_deg idx) c true).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X b_deg idx_u) c true).mNew
                (khSmoothCrossing B (mOf Y b_deg idx) c true).mNew
                (khSmoothCrossing B (mOf X b_deg idx_u') c true).mNew
                (horizAttachMap B c true (mOf X b_deg idx_u) (mOf Y b_deg idx)
                  (Φ b_deg idx_u idx) b_u b)
                (horizAttachMap B c true (mOf Y b_deg idx) (mOf X b_deg idx_u')
                  (Ψ b_deg idx idx_u') b b_u') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_FG]
          rw [hm_u, hm_u', hdu_eq, hdu'_eq]
          simp only [h_beq_tt, ↓reduceIte]
          rfl
        rw [h_in]
        exact h_block_comp_collapse Y hVY b_deg true (mOf X b_deg idx_u) (mOf X b_deg idx_u')
          hM_u hM_u' (fun j => Φ b_deg idx_u j) (fun j => Ψ b_deg j idx_u') b_u b_u' outM
      have hR1_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh - 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh - 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R1 (true, idx, b)) =
        horizAttachMap B c true (mOf X b_deg idx_u) (mOf X b_deg idx_u')
          (fun m => ((List.range (khGetObjs X (b_deg - 1)).length).map (fun k =>
            cobCompQ (mOf X b_deg idx_u) (mOf X (b_deg - 1) k) (mOf X b_deg idx_u')
              (Θ b_deg idx_u k) (tangleDiffEntry X (b_deg - 1) k idx_u') m)).sum)
          b_u b_u' outM := by
        rw [h_am1_sub_b]
        have h_in : (∑ idx ∈ Finset.range (khGetObjs X (b_deg - 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (b_deg - 1) idx) c true).loops.length),
              Ψ_R1 (true, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs X (b_deg - 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (b_deg - 1) idx) c true).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X b_deg idx_u) c true).mNew
                (khSmoothCrossing B (mOf X (b_deg - 1) idx) c true).mNew
                (khSmoothCrossing B (mOf X b_deg idx_u') c true).mNew
                (horizAttachMap B c true (mOf X b_deg idx_u) (mOf X (b_deg - 1) idx)
                  (Θ b_deg idx_u idx) b_u b)
                (horizAttachMap B c true (mOf X (b_deg - 1) idx) (mOf X b_deg idx_u')
                  (tangleDiffEntry X (b_deg - 1) idx idx_u') b b_u') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_R1]
          rw [hm_u, hm_u', hdu_eq, hdu'_eq, h_am1_b]
          simp only [h_beq_tt, ↓reduceIte]
          rfl
        rw [h_in]
        exact h_block_comp_collapse X hVX (b_deg - 1) true
          (mOf X b_deg idx_u) (mOf X b_deg idx_u')
          hM_u hM_u' (fun k => Θ b_deg idx_u k) (fun k => tangleDiffEntry X (b_deg - 1) k idx_u')
          b_u b_u' outM
      have hR2_t : (∑ idx ∈ Finset.range (khGetObjs X ((nh + 1) - h0 - 1)).length,
          ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X ((nh + 1) - h0 - 1) idx) c true).loops.length),
            Ψ_R2 (true, idx, b)) =
        horizAttachMap B c true (mOf X b_deg idx_u) (mOf X b_deg idx_u')
          (fun m => ((List.range (khGetObjs X (b_deg + 1)).length).map (fun k =>
            cobCompQ (mOf X b_deg idx_u) (mOf X (b_deg + 1) k) (mOf X b_deg idx_u')
              (tangleDiffEntry X b_deg idx_u k) (Θ (b_deg + 1) k idx_u') m)).sum)
          b_u b_u' outM := by
        rw [h_ap1_sub_b1]
        have h_in : (∑ idx ∈ Finset.range (khGetObjs X (b_deg + 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (b_deg + 1) idx) c true).loops.length),
              Ψ_R2 (true, idx, b)) =
          ∑ idx ∈ Finset.range (khGetObjs X (b_deg + 1)).length,
            ∑ b ∈ Finset.range (1 <<< (khSmoothCrossing B (mOf X (b_deg + 1) idx) c true).loops.length),
              cobCompQ (khSmoothCrossing B (mOf X b_deg idx_u) c true).mNew
                (khSmoothCrossing B (mOf X (b_deg + 1) idx) c true).mNew
                (khSmoothCrossing B (mOf X b_deg idx_u') c true).mNew
                (horizAttachMap B c true (mOf X b_deg idx_u) (mOf X (b_deg + 1) idx)
                  (tangleDiffEntry X b_deg idx_u idx) b_u b)
                (horizAttachMap B c true (mOf X (b_deg + 1) idx) (mOf X b_deg idx_u')
                  (Θ (b_deg + 1) idx idx_u') b b_u') outM := by
          refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun b _ => ?_))
          dsimp only [Ψ_R2]
          rw [hm_u, hm_u', hdu_eq, hdu'_eq, h_ap1_sub_b1]
          simp only [h_beq_tt, ↓reduceIte]
          rw [ha_eq_b1]
          simp only [add_sub_cancel_right]
        rw [h_in]
        exact h_block_comp_collapse X hVX (b_deg + 1) true
          (mOf X b_deg idx_u) (mOf X b_deg idx_u')
          hM_u hM_u' (fun k => tangleDiffEntry X b_deg idx_u k)
          (fun k => Θ (b_deg + 1) k idx_u') b_u b_u' outM
      rw [hFG_t, hR1_t, hR2_t, ← h_attach_sub, ← h_attach_add]
      have h_eq_fn : (fun m => (if idx_u = idx_u' then cobIdQ m else 0) -
            ((List.range (khGetObjs Y b_deg).length).map (fun j =>
              cobCompQ (mOf X b_deg idx_u) (mOf Y b_deg j) (mOf X b_deg idx_u')
                (Φ b_deg idx_u j) (Ψ b_deg j idx_u') m)).sum) =
          (fun m => ((List.range (khGetObjs X (b_deg - 1)).length).map (fun k =>
              cobCompQ (mOf X b_deg idx_u) (mOf X (b_deg - 1) k) (mOf X b_deg idx_u')
                (Θ b_deg idx_u k) (tangleDiffEntry X (b_deg - 1) k idx_u') m)).sum +
            ((List.range (khGetObjs X (b_deg + 1)).length).map (fun k =>
              cobCompQ (mOf X b_deg idx_u) (mOf X (b_deg + 1) k) (mOf X b_deg idx_u')
                (tangleDiffEntry X b_deg idx_u k) (Θ (b_deg + 1) k idx_u') m)).sum) := by
        funext m
        exact hHtpy b_deg idx_u h_idx_u idx_u' h_idx_u' m
      rw [h_eq_fn]

  
  have hDegF' : ∀ nh : ℤ, ∀ u < (khGetObjs T'₁ nh).length, ∀ v < (khGetObjs T'₂ nh).length,
      IsDegZeroCob B' (mOf T'₁ nh u) (mOf T'₂ nh v) (qOf T'₁ nh u) (qOf T'₂ nh v) (F' nh u v) := by
    rw [hF'_def]
    exact h_lift_deg_zero T₁ T₂ T'₁ T'₂ false F hV1 hV2 hM1 hM2 hDegF

  have hDegG' : ∀ nh : ℤ, ∀ v < (khGetObjs T'₂ nh).length, ∀ u < (khGetObjs T'₁ nh).length,
      IsDegZeroCob B' (mOf T'₂ nh v) (mOf T'₁ nh u) (qOf T'₂ nh v) (qOf T'₁ nh u) (G' nh v u) := by
    rw [hG'_def]
    exact h_lift_deg_zero T₂ T₁ T'₂ T'₁ false G hV2 hV1 hM2 hM1 hDegG

  have hDegH' : ∀ nh : ℤ, ∀ u < (khGetObjs T'₁ nh).length,
      ∀ u' < (khGetObjs T'₁ (nh - 1)).length,
      IsDegZeroCob B' (mOf T'₁ nh u) (mOf T'₁ (nh - 1) u')
        (qOf T'₁ nh u) (qOf T'₁ (nh - 1) u') (H' nh u u') := by
    rw [hH'_def]
    exact h_lift_deg_zero T₁ T₁ T'₁ T'₁ true H hV1 hV1 hM1 hM1 hDegH

  have hDegK' : ∀ nh : ℤ, ∀ v < (khGetObjs T'₂ nh).length,
      ∀ v' < (khGetObjs T'₂ (nh - 1)).length,
      IsDegZeroCob B' (mOf T'₂ nh v) (mOf T'₂ (nh - 1) v')
        (qOf T'₂ nh v) (qOf T'₂ (nh - 1) v') (K' nh v v') := by
    rw [hK'_def]
    exact h_lift_deg_zero T₂ T₂ T'₂ T'₂ true K hV2 hV2 hM2 hM2 hDegK

  have hChainF' : ∀ nh : ℤ, ∀ u < (khGetObjs T'₁ nh).length,
      ∀ v' < (khGetObjs T'₂ (nh + 1)).length, ∀ outM : ℕ,
      ((List.range (khGetObjs T'₂ nh).length).map (fun v =>
        cobCompQ (mOf T'₁ nh u) (mOf T'₂ nh v) (mOf T'₂ (nh + 1) v')
          (F' nh u v) (tangleDiffEntry T'₂ nh v v') outM)).sum =
      ((List.range (khGetObjs T'₁ (nh + 1)).length).map (fun u' =>
        cobCompQ (mOf T'₁ nh u) (mOf T'₁ (nh + 1) u') (mOf T'₂ (nh + 1) v')
          (tangleDiffEntry T'₁ nh u u') (F' (nh + 1) u' v') outM)).sum := by
    rw [hF'_def]
    exact h_lift_chain_comm T₁ T₂ T'₁ T'₂ F hV1 hV2 hM1 hM2 hChainF

  have hChainG' : ∀ nh : ℤ, ∀ v < (khGetObjs T'₂ nh).length,
      ∀ u' < (khGetObjs T'₁ (nh + 1)).length, ∀ outM : ℕ,
      ((List.range (khGetObjs T'₁ nh).length).map (fun u =>
        cobCompQ (mOf T'₂ nh v) (mOf T'₁ nh u) (mOf T'₁ (nh + 1) u')
          (G' nh v u) (tangleDiffEntry T'₁ nh u u') outM)).sum =
      ((List.range (khGetObjs T'₂ (nh + 1)).length).map (fun v' =>
        cobCompQ (mOf T'₂ nh v) (mOf T'₂ (nh + 1) v') (mOf T'₁ (nh + 1) u')
          (tangleDiffEntry T'₂ nh v v') (G' (nh + 1) v' u') outM)).sum := by
    rw [hG'_def]
    exact h_lift_chain_comm T₂ T₁ T'₂ T'₁ G hV2 hV1 hM2 hM1 hChainG

  have hHomH' : ∀ nh : ℤ, ∀ u < (khGetObjs T'₁ nh).length,
      ∀ u' < (khGetObjs T'₁ nh).length, ∀ outM : ℕ,
      (if u = u' then cobIdQ outM else 0) -
        ((List.range (khGetObjs T'₂ nh).length).map (fun v =>
          cobCompQ (mOf T'₁ nh u) (mOf T'₂ nh v) (mOf T'₁ nh u')
            (F' nh u v) (G' nh v u') outM)).sum =
      ((List.range (khGetObjs T'₁ (nh - 1)).length).map (fun k =>
        cobCompQ (mOf T'₁ nh u) (mOf T'₁ (nh - 1) k) (mOf T'₁ nh u')
          (H' nh u k) (tangleDiffEntry T'₁ (nh - 1) k u') outM)).sum +
      ((List.range (khGetObjs T'₁ (nh + 1)).length).map (fun k =>
        cobCompQ (mOf T'₁ nh u) (mOf T'₁ (nh + 1) k) (mOf T'₁ nh u')
          (tangleDiffEntry T'₁ nh u k) (H' (nh + 1) k u') outM)).sum := by
    rw [hF'_def, hG'_def, hH'_def]
    exact h_lift_homotopy_eq T₁ T₂ T'₁ T'₂ F G H hV1 hV2 hM1 hM2 hHomH

  have hHomK' : ∀ nh : ℤ, ∀ v < (khGetObjs T'₂ nh).length,
      ∀ v' < (khGetObjs T'₂ nh).length, ∀ outM : ℕ,
      (if v = v' then cobIdQ outM else 0) -
        ((List.range (khGetObjs T'₁ nh).length).map (fun u =>
          cobCompQ (mOf T'₂ nh v) (mOf T'₁ nh u) (mOf T'₂ nh v')
            (G' nh v u) (F' nh u v') outM)).sum =
      ((List.range (khGetObjs T'₂ (nh - 1)).length).map (fun k =>
        cobCompQ (mOf T'₂ nh v) (mOf T'₂ (nh - 1) k) (mOf T'₂ nh v')
          (K' nh v k) (tangleDiffEntry T'₂ (nh - 1) k v') outM)).sum +
      ((List.range (khGetObjs T'₂ (nh + 1)).length).map (fun k =>
        cobCompQ (mOf T'₂ nh v) (mOf T'₂ (nh + 1) k) (mOf T'₂ nh v')
          (tangleDiffEntry T'₂ nh v k) (K' (nh + 1) k v') outM)).sum := by
    rw [hG'_def, hF'_def, hK'_def]
    exact h_lift_homotopy_eq T₂ T₁ T'₂ T'₁ G F K hV2 hV1 hM2 hM1 hHomK

  exact ⟨hV1', hV2', F', G', H', K', hDegF', hDegG', hDegH', hDegK',
    hChainF', hChainG', hHomH', hHomK'⟩


theorem kh_attach_unreduced_step_homotopy : TrieAndFracSpec → BipartiteCobordismSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool)
      (T₁ T₂ : KhTangleComplex),
      IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
      TangleHomotopyEquiv (subFrontier crs) (subFrontierCol crs cs) T₁ T₂ →
      TangleHomotopyEquiv (subFrontier (crs ++ [c])) (subFrontierCol (crs ++ [c]) (cs ++ [s]))
        (khAttachUnreducedStep T₁ c none) (khAttachUnreducedStep T₂ c none) :=
by
  intro hTF hCob crs cs c s T₁ T₂ hSub hEquiv
  have hM1 := kh_attach_unreduced_model_spec hTF hCob crs cs c s T₁ hSub hEquiv.1
  have hM2 := kh_attach_unreduced_model_spec hTF hCob crs cs c s T₂ hSub hEquiv.2.1
  have hV1' := kh_attach_model_valid_complex hTF hCob crs cs c s T₁
    (khAttachUnreducedStep T₁ c none) hSub hEquiv.1 hM1
  have hV2' := kh_attach_model_valid_complex hTF hCob crs cs c s T₂
    (khAttachUnreducedStep T₂ c none) hSub hEquiv.2.1 hM2
  exact kh_attach_model_homotopy_lift hTF hCob crs cs c s T₁ T₂
    (khAttachUnreducedStep T₁ c none) (khAttachUnreducedStep T₂ c none)
    hSub hEquiv hV1' hV2' hM1 hM2

