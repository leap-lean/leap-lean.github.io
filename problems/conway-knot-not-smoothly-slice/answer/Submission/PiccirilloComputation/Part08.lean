import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Part06
import Submission.PiccirilloComputation.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem kh_window_step_and_elim_locality : TrieAndFracSpec → BipartiteCobordismSpec →
    (∀ (T_trunc T_tilde : KhTangleComplex) (c : Crossing) (A_prev B_prev A_s B_s : ℤ),
      let h0 : ℤ := if c.2.2.2.2 then 0 else -1
      let h1 : ℤ := if c.2.2.2.2 then 1 else 0
      KhWfTruncComplex T_trunc →
      KhWfTruncComplex T_tilde →
      T_trunc.frontier = T_tilde.frontier →
      A_prev ≤ A_s - h1 →
      B_s - h0 ≤ B_prev →
      (∀ a : ℤ, A_prev ≤ a → a ≤ B_prev → khGetObjs T_trunc a = khGetObjs T_tilde a) →
      (∀ a : ℤ, A_prev ≤ a → a ≤ B_prev - 1 → khGetDiff T_trunc a = khGetDiff T_tilde a) →
      let U_trunc := khAttachUnreducedStep T_trunc c (some (A_s, B_s))
      let U_tilde := khAttachUnreducedStep T_tilde c none
      KhWfTruncComplex U_trunc ∧
      U_trunc.frontier = U_tilde.frontier ∧
      (∀ d ∈ U_trunc.degs, A_s ≤ d.h ∧ d.h ≤ B_s) ∧
      (∀ a : ℤ, A_s ≤ a → a ≤ B_s → khGetObjs U_trunc a = khGetObjs U_tilde a) ∧
      (∀ a : ℤ, A_s ≤ a → a ≤ B_s - 1 → khGetDiff U_trunc a = khGetDiff U_tilde a)) ∧
    (∀ (X_trunc X_tilde : KhTangleComplex) (A_s B_s h : ℤ),
      KhWfTruncComplex X_trunc →
      X_trunc.frontier = X_tilde.frontier →
      (∀ d ∈ X_trunc.degs, d.h ≤ B_s) →
      (∀ a : ℤ, A_s ≤ a → a ≤ B_s → khGetObjs X_trunc a = khGetObjs X_tilde a) →
      (∀ a : ℤ, A_s ≤ a → a ≤ B_s - 1 → khGetDiff X_trunc a = khGetDiff X_tilde a) →
      (B_s ≤ h → khGaussianEliminateDeg5 X_trunc h = X_trunc) ∧
      (A_s ≤ h → h ≤ B_s - 1 →
        let Y_trunc := khGaussianEliminateDeg5 X_trunc h
        let Y_tilde := khGaussianEliminateDeg5 X_tilde h
        KhWfTruncComplex Y_trunc ∧
        Y_trunc.frontier = Y_tilde.frontier ∧
        (∀ d ∈ Y_trunc.degs, d.h ≤ B_s) ∧
        (∀ a : ℤ, A_s ≤ a → a ≤ B_s → khGetObjs Y_trunc a = khGetObjs Y_tilde a) ∧
        (∀ a : ℤ, A_s ≤ a → a ≤ B_s - 1 → khGetDiff Y_trunc a = khGetDiff Y_tilde a))) :=
by
  intro hTF hCob
  have hMatchEq := hCob.1
  obtain ⟨hCanEmpty, hCanSet, _hCan2Empty, _hCan2Set, hTrieGetSet, hTrieGetSet2,
    hTrieGetSet4, _hTrieGetSet5, _hIsEmptyGet, _hIsEmptyEq, hTrieToList,
    hEncInj, hIntLe, hIntEq, _⟩ := hTF

  have hIntEq_f : ∀ a b : ℤ, khIntEq a b = false ↔ a ≠ b := by
    intro a b
    rw [Bool.eq_false_iff, Ne, hIntEq]
  have hIntLe_f : ∀ a b : ℤ, khIntLe a b = false ↔ b < a := by
    intro a b
    rw [Bool.eq_false_iff, Ne, hIntLe]
    omega
  have h_hq_bool : ∀ b : Bool,
      (if b then ((0 : ℤ), (1 : ℤ), (1 : ℤ), (2 : ℤ)) else (-1, -2, 0, -1)) =
        (if b then 0 else -1, if b then 1 else -2, if b then 1 else 0, if b then 2 else -1) ∧
      (if b then (1 : ℤ) else 0) = (if b then 0 else -1) + 1 :=
    fun b => by cases b <;> decide

  
  have h_find_filter : ∀ {α : Type} (xs : List α) (p q : α → Bool),
      (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter q).find? p = xs.find? p := by
    intro α xs p q
    induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
        intro himp
        have ih_rest := ih (fun y hy => himp y (List.mem_cons_of_mem x hy))
        cases hpx : p x
        · cases hqx : q x
          · simp [List.filter, hqx, List.find?, hpx, ih_rest]
          · simp [List.filter, hqx, List.find?, hpx, ih_rest]
        · have hqx : q x = true := himp x List.mem_cons_self hpx
          simp [List.filter, hqx, List.find?, hpx]

  let assocGet {V : Type} (acc : List (ℤ × V)) (dflt : V) (k : ℤ) : V :=
    ((acc.find? (fun p => khIntEq p.1 k)).map Prod.snd).getD dflt
  let assocUpdate {V : Type} (acc : List (ℤ × V)) (k : ℤ) (v : V) : List (ℤ × V) :=
    (k, v) :: acc.filter (fun p => !khIntEq p.1 k)

  have h_assoc_get_upd : ∀ {V : Type} (acc : List (ℤ × V)) (dflt : V) (k : ℤ) (v : V) (k' : ℤ),
      assocGet (assocUpdate acc k v) dflt k' =
        if k' = k then v else assocGet acc dflt k' := by
    intro V acc dflt k v k'
    by_cases hk : k' = k
    · subst hk
      have heq : khIntEq k' k' = true := (hIntEq k' k').mpr rfl
      simp [assocGet, assocUpdate, List.find?, heq]
    · have hneq : khIntEq k k' = false := (hIntEq_f k k').mpr (Ne.symm hk)
      have hfilt : (acc.filter (fun p => !khIntEq p.1 k)).find? (fun p => khIntEq p.1 k') =
          acc.find? (fun p => khIntEq p.1 k') := by
        apply h_find_filter
        intro p _ hp
        have hp_eq : p.1 = k' := (hIntEq p.1 k').mp hp
        subst hp_eq
        have hp_ne : khIntEq p.1 k = false := (hIntEq_f p.1 k).mpr hk
        simp [hp_ne]
      simp [assocGet, assocUpdate, List.find?, hneq, hfilt, hk]

  have h_assoc_mem_upd : ∀ {V : Type} (acc : List (ℤ × V)) (k : ℤ) (v : V) (p : ℤ × V),
      p ∈ assocUpdate acc k v → p = (k, v) ∨ p ∈ acc := by
    intro V acc k v p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (List.mem_filter.mp hmem).1

  
  have h_ins_mem : ∀ (d : KhTangleDeg) (xs : List KhTangleDeg) (y : KhTangleDeg),
      y ∈ khInsertDeg d xs → y = d ∨ y ∈ xs := by
    intro d xs
    induction xs with
    | nil =>
        intro y hy
        exact Or.inl (List.mem_singleton.mp hy)
    | cons x rest ih =>
        intro y hy
        unfold khInsertDeg at hy
        cases hle : khIntLe d.h x.h
        · rw [hle] at hy
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hy
          rcases hy with rfl | hrest
          · exact Or.inr List.mem_cons_self
          · rcases ih y hrest with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem x hmem)
        · rw [hle] at hy
          simp only [↓reduceIte, List.mem_cons] at hy
          rcases hy with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons.mpr hmem)

  have h_ins_find_ne : ∀ (d : KhTangleDeg) (xs : List KhTangleDeg) (a : ℤ),
      d.h ≠ a →
      (khInsertDeg d xs).find? (fun x => khIntEq x.h a) =
        xs.find? (fun x => khIntEq x.h a) := by
    intro d xs a hne
    have hda : khIntEq d.h a = false := (hIntEq_f d.h a).mpr hne
    induction xs with
    | nil => simp [khInsertDeg, List.find?, hda]
    | cons x rest ih =>
        unfold khInsertDeg
        cases khIntLe d.h x.h
        · simp only [Bool.false_eq_true, ↓reduceIte, List.find?]
          cases khIntEq x.h a
          · exact ih
          · rfl
        · simp [List.find?, hda]

  have h_ins_find_eq : ∀ (d : KhTangleDeg) (xs : List KhTangleDeg),
      (∀ x ∈ xs, x.h ≠ d.h) →
      (khInsertDeg d xs).find? (fun x => khIntEq x.h d.h) = some d := by
    intro d xs
    have hdd : khIntEq d.h d.h = true := (hIntEq d.h d.h).mpr rfl
    induction xs with
    | nil =>
        intro _
        simp [khInsertDeg, List.find?, hdd]
    | cons x rest ih =>
        intro hall
        have hx_ne : khIntEq x.h d.h = false :=
          (hIntEq_f x.h d.h).mpr (hall x List.mem_cons_self)
        unfold khInsertDeg
        cases khIntLe d.h x.h
        · simp only [Bool.false_eq_true, ↓reduceIte, List.find?, hx_ne]
          exact ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
        · simp [List.find?, hdd]

  have h_ins_pw : ∀ (d : KhTangleDeg) (xs : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) xs →
      (∀ x ∈ xs, x.h ≠ d.h) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) (khInsertDeg d xs) := by
    intro d xs
    induction xs with
    | nil =>
        intro _ _
        simp [khInsertDeg]
    | cons x rest ih =>
        intro hpw hall
        rw [List.pairwise_cons] at hpw
        have hx_ne : x.h ≠ d.h := hall x List.mem_cons_self
        have hrest_ne : ∀ y ∈ rest, y.h ≠ d.h :=
          fun y hy => hall y (List.mem_cons_of_mem x hy)
        unfold khInsertDeg
        cases hle : khIntLe d.h x.h
        · have hlt : x.h < d.h := (hIntLe_f d.h x.h).mp hle
          simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun y hy => ?_, ih hpw.2 hrest_ne⟩
          rcases h_ins_mem d rest y hy with rfl | hyr
          · exact hlt
          · exact hpw.1 y hyr
        · have hle' : d.h ≤ x.h := (hIntLe d.h x.h).mp hle
          have hlt : d.h < x.h := lt_of_le_of_ne hle' hx_ne.symm
          simp only [↓reduceIte, List.pairwise_cons]
          refine ⟨fun y hy => ?_, hpw⟩
          rcases List.mem_cons.mp hy with rfl | hyr
          · exact hlt
          · exact lt_trans hlt (hpw.1 y hyr)

  have h_setDeg_get : ∀ (fr : List ℕ) (degs : List KhTangleDeg) (k : ℤ)
      (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)) (a : ℤ),
      khGetObjs ⟨fr, khSetDeg degs k objs diff⟩ a =
        (if a = k then objs else khGetObjs ⟨fr, degs⟩ a) ∧
      khGetDiff ⟨fr, khSetDeg degs k objs diff⟩ a =
        (if a = k then diff else khGetDiff ⟨fr, degs⟩ a) := by
    intro fr degs k objs diff a
    let filtered := degs.filter (fun d => !khIntEq d.h k)
    have hfilt_ne : ∀ x ∈ filtered, x.h ≠ k := by
      intro x hx
      have hb := (List.mem_filter.mp hx).2
      rw [Bool.not_eq_true'] at hb
      exact (hIntEq_f x.h k).mp hb
    by_cases hak : a = k
    · subst hak
      have hnone : filtered.find? (fun d => khIntEq d.h a) = none :=
        List.find?_eq_none.mpr (fun x hx => by
          rw [(hIntEq_f x.h a).mpr (hfilt_ne x hx)]
          decide)
      unfold khSetDeg
      dsimp only
      cases hemp : (objs.isEmpty && diff.isEmpty)
      · have hsome : (khInsertDeg ⟨a, objs, diff⟩ filtered).find? (fun d => khIntEq d.h a) =
            some ⟨a, objs, diff⟩ := h_ins_find_eq ⟨a, objs, diff⟩ filtered hfilt_ne
        simp [khGetObjs, khGetDiff, filtered, hsome]
      · obtain ⟨ho, hd⟩ := (Bool.and_eq_true _ _).mp hemp
        rw [List.isEmpty_iff.mp ho, List.isEmpty_iff.mp hd]
        simp [khGetObjs, khGetDiff, filtered, hnone]
    · have hfilt_find : filtered.find? (fun d => khIntEq d.h a) =
          degs.find? (fun d => khIntEq d.h a) := by
        apply h_find_filter
        intro d _ hda
        have hd_eq : d.h = a := (hIntEq d.h a).mp hda
        have hd_ne : khIntEq d.h k = false := (hIntEq_f d.h k).mpr (hd_eq ▸ hak)
        simp [hd_ne]
      unfold khSetDeg
      dsimp only
      cases hemp : (objs.isEmpty && diff.isEmpty)
      · have hins := h_ins_find_ne ⟨k, objs, diff⟩ filtered a (Ne.symm hak)
        simp [khGetObjs, khGetDiff, filtered, hins, hfilt_find, hak]
      · simp [khGetObjs, khGetDiff, filtered, hfilt_find, hak]

  have h_setDeg_wf : ∀ (degs : List KhTangleDeg) (k : ℤ)
      (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)),
      (∀ d' ∈ khSetDeg degs k objs diff, d'.h = k ∨ d' ∈ degs) ∧
      (List.Pairwise (fun d1 d2 => d1.h < d2.h) degs →
        List.Pairwise (fun d1 d2 => d1.h < d2.h) (khSetDeg degs k objs diff)) ∧
      ((∀ d ∈ degs, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) →
        ∀ d' ∈ khSetDeg degs k objs diff, ¬(d'.objs.isEmpty = true ∧ d'.diff.isEmpty = true)) := by
    intro degs k objs diff
    let filtered := degs.filter (fun d => !khIntEq d.h k)
    have hfilt_sub : ∀ x ∈ filtered, x ∈ degs := fun x hx => (List.mem_filter.mp hx).1
    have hfilt_ne : ∀ x ∈ filtered, x.h ≠ k := by
      intro x hx
      have hb := (List.mem_filter.mp hx).2
      rw [Bool.not_eq_true'] at hb
      exact (hIntEq_f x.h k).mp hb
    unfold khSetDeg
    dsimp only
    cases hemp : (objs.isEmpty && diff.isEmpty)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro d' hd'
        rcases h_ins_mem ⟨k, objs, diff⟩ filtered d' hd' with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (hfilt_sub d' hmem)
      · intro hpw
        exact h_ins_pw ⟨k, objs, diff⟩ filtered (hpw.filter _) hfilt_ne
      · intro hne d' hd'
        rcases h_ins_mem ⟨k, objs, diff⟩ filtered d' hd' with rfl | hmem
        · rintro ⟨ho, hd⟩
          have : (objs.isEmpty && diff.isEmpty) = true := (Bool.and_eq_true _ _).mpr ⟨ho, hd⟩
          rw [hemp] at this
          cases this
        · exact hne d' (hfilt_sub d' hmem)
    · simp only [↓reduceIte]
      refine ⟨fun d' hd' => Or.inr (hfilt_sub d' hd'),
              fun hpw => hpw.filter _,
              fun hne d' hd' => hne d' (hfilt_sub d' hd')⟩

  
  have h_gauss_part : ∀ (X_trunc X_tilde : KhTangleComplex) (A_s B_s h : ℤ),
      KhWfTruncComplex X_trunc →
      X_trunc.frontier = X_tilde.frontier →
      (∀ d ∈ X_trunc.degs, d.h ≤ B_s) →
      (∀ a : ℤ, A_s ≤ a → a ≤ B_s → khGetObjs X_trunc a = khGetObjs X_tilde a) →
      (∀ a : ℤ, A_s ≤ a → a ≤ B_s - 1 → khGetDiff X_trunc a = khGetDiff X_tilde a) →
      (B_s ≤ h → khGaussianEliminateDeg5 X_trunc h = X_trunc) ∧
      (A_s ≤ h → h ≤ B_s - 1 →
        let Y_trunc := khGaussianEliminateDeg5 X_trunc h
        let Y_tilde := khGaussianEliminateDeg5 X_tilde h
        KhWfTruncComplex Y_trunc ∧
        Y_trunc.frontier = Y_tilde.frontier ∧
        (∀ d ∈ Y_trunc.degs, d.h ≤ B_s) ∧
        (∀ a : ℤ, A_s ≤ a → a ≤ B_s → khGetObjs Y_trunc a = khGetObjs Y_tilde a) ∧
        (∀ a : ℤ, A_s ≤ a → a ≤ B_s - 1 → khGetDiff Y_trunc a = khGetDiff Y_tilde a)) := by
    intro X_trunc X_tilde A_s B_s h hWfX hFrX hDegsX hObjsX hDiffX
    refine ⟨?_, ?_⟩
    · intro hBh
      have h_no_hp1 : khGetObjs X_trunc (h + 1) = [] := by
        unfold khGetObjs
        rw [List.find?_eq_none.mpr]
        intro d hd
        have hle := hDegsX d hd
        have hne : d.h ≠ h + 1 := by omega
        rw [(hIntEq_f d.h (h + 1)).mpr hne]
        decide
      unfold khGaussianEliminateDeg5
      simp [h_no_hp1]
    · intro hAh hBs1
      have h_oH_eq : khGetObjs X_trunc h = khGetObjs X_tilde h :=
        hObjsX h hAh (by omega)
      have h_oH1_eq : khGetObjs X_trunc (h + 1) = khGetObjs X_tilde (h + 1) :=
        hObjsX (h + 1) (by omega) (by omega)
      have h_dH_eq : khGetDiff X_trunc h = khGetDiff X_tilde h :=
        hDiffX h hAh hBs1
      let oH := khGetObjs X_trunc h
      let oH1 := khGetObjs X_trunc (h + 1)
      let dH := khGetDiff X_trunc h
      let nS := oH.length
      let nT := oH1.length
      let msId := khInternMatchings oH oH1
      let mTable := (List.range msId.1.length).foldl (fun tr i => khTrieSet tr i (msId.1[i]?)) .empty
      let idH := (List.range nS).foldl (fun tr s => khTrieSet tr s (msId.2.1[s]?)) .empty
      let idH1 := (List.range nT).foldl (fun tr t => khTrieSet tr t (msId.2.2[t]?)) .empty
      let aliveS0 := (List.range nS).foldl (fun tr s => khTrieSet tr s (some true)) .empty
      let aliveT0 := (List.range nT).foldl (fun tr t => khTrieSet tr t (some true)) .empty
      let outIn0 := dH.foldl (fun (oAcc, iAcc) ((s, t), lc) =>
        if lc.isEmpty then (oAcc, iAcc)
        else (khTrieSet2 oAcc s t (some lc), khTrieSet2 iAcc t s (some lc))) (.empty, .empty)
      let elimOut := khElimLoopFast5 mTable idH idH1 (2 * min nS nT + 4) (List.range nS)
        aliveS0 aliveT0 outIn0.1 outIn0.2 .empty
      let aliveS := elimOut.1
      let aliveT := elimOut.2.1
      let outFinal := elimOut.2.2
      let sBuild := (List.range nS).foldl (fun (mp, lst) s =>
        if (khTrieGet aliveS s).getD false then
          match oH[s]? with
          | some obj => (khTrieSet mp s (some lst.length), obj :: lst)
          | none => (mp, lst)
        else (mp, lst)) (.empty, [])
      let sMap := sBuild.1
      let newOH := sBuild.2.reverse
      let tBuild := (List.range nT).foldl (fun (mp, lst) t =>
        if (khTrieGet aliveT t).getD false then
          match oH1[t]? with
          | some obj => (khTrieSet mp t (some lst.length), obj :: lst)
          | none => (mp, lst)
        else (mp, lst)) (.empty, [])
      let tMap := tBuild.1
      let newOH1 := tBuild.2.reverse
      let newDH := (khTrieToList outFinal).flatMap (fun (s, rTrie) =>
        match khTrieGet sMap s with
        | none => []
        | some ns =>
            (khTrieToList rTrie).filterMap (fun (t, lc) =>
              match khTrieGet tMap t with
              | some nt => if lc.isEmpty then none else some ((ns, nt), lc)
              | none => none))
      let mkY (X : KhTangleComplex) : KhTangleComplex :=
        let dHm1 := (khGetDiff X (h - 1)).filterMap (fun ((a, b), lc) =>
          (khTrieGet sMap b).map (fun nb => ((a, nb), lc)))
        let dHp1 := (khGetDiff X (h + 1)).filterMap (fun ((a, b), lc) =>
          (khTrieGet tMap a).map (fun na => ((na, b), lc)))
        let degs1 := khSetDeg X.degs (h - 1) (khGetObjs X (h - 1)) dHm1
        let degs2 := khSetDeg degs1 h newOH newDH
        let degs3 := khSetDeg degs2 (h + 1) newOH1 dHp1
        { X with degs := degs3 }
      have h_elim_trunc : khGaussianEliminateDeg5 X_trunc h =
          if oH.isEmpty || oH1.isEmpty || dH.isEmpty then X_trunc else mkY X_trunc := rfl
      have h_elim_tilde : khGaussianEliminateDeg5 X_tilde h =
          if oH.isEmpty || oH1.isEmpty || dH.isEmpty then X_tilde else mkY X_tilde := by
        unfold khGaussianEliminateDeg5
        rw [← h_oH_eq, ← h_oH1_eq, ← h_dH_eq]
        rfl
      dsimp only
      rw [h_elim_trunc, h_elim_tilde]
      cases hemp : (oH.isEmpty || oH1.isEmpty || dH.isEmpty)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h_surv_bound : ∀ (alive : KhNatTrie Bool) (objs : List (KhMatching × ℤ))
            (xs : List ℕ) (st : KhNatTrie ℕ × List (KhMatching × ℤ)),
            (∀ u v, khTrieGet st.1 u = some v → v < st.2.length) →
            let st' := xs.foldl (fun (mp, lst) u =>
              if (khTrieGet alive u).getD false then
                match objs[u]? with
                | some obj => (khTrieSet mp u (some lst.length), obj :: lst)
                | none => (mp, lst)
              else (mp, lst)) st
            ∀ u v, khTrieGet st'.1 u = some v → v < st'.2.length := by
          intro alive objs xs
          induction xs with
          | nil =>
              intro st hst
              exact hst
          | cons x rest ih =>
              intro st hst
              apply ih
              rcases st with ⟨mp, lst⟩
              dsimp only at hst ⊢
              cases (khTrieGet alive x).getD false
              · exact hst
              · simp only [↓reduceIte]
                cases objs[x]? with
                | none => exact hst
                | some obj =>
                    intro u v huv
                    rw [hTrieGetSet] at huv
                    by_cases hux : u = x
                    · simp only [hux, ↓reduceIte, Option.some.injEq] at huv
                      subst huv
                      simp
                    · simp only [hux, ↓reduceIte] at huv
                      have hv := hst u v huv
                      simp only [List.length_cons]
                      omega
        have h_sMap_lt : ∀ s ns, khTrieGet sMap s = some ns → ns < newOH.length := by
          intro s ns hs
          rw [List.length_reverse]
          exact h_surv_bound aliveS oH (List.range nS) (.empty, [])
            (fun _ _ h0 => nomatch h0) s ns hs
        have h_tMap_lt : ∀ t nt, khTrieGet tMap t = some nt → nt < newOH1.length := by
          intro t nt ht
          rw [List.length_reverse]
          exact h_surv_bound aliveT oH1 (List.range nT) (.empty, [])
            (fun _ _ h0 => nomatch h0) t nt ht
        have h_mkY_get : ∀ (X : KhTangleComplex) (k : ℤ),
            khGetObjs (mkY X) k =
              (if k = h + 1 then newOH1 else if k = h then newOH else khGetObjs X k) ∧
            khGetDiff (mkY X) k =
              (if k = h + 1 then
                 (khGetDiff X (h + 1)).filterMap (fun ((a, b), lc) =>
                   (khTrieGet tMap a).map (fun na => ((na, b), lc)))
               else if k = h then newDH
               else if k = h - 1 then
                 (khGetDiff X (h - 1)).filterMap (fun ((a, b), lc) =>
                   (khTrieGet sMap b).map (fun nb => ((a, nb), lc)))
               else khGetDiff X k) := by
          intro X k
          dsimp only [mkY]
          rw [(h_setDeg_get X.frontier _ (h + 1) _ _ k).1,
              (h_setDeg_get X.frontier _ (h + 1) _ _ k).2,
              (h_setDeg_get X.frontier _ h _ _ k).1,
              (h_setDeg_get X.frontier _ h _ _ k).2,
              (h_setDeg_get X.frontier _ (h - 1) _ _ k).1,
              (h_setDeg_get X.frontier _ (h - 1) _ _ k).2]
          refine ⟨?_, rfl⟩
          split_ifs with h1 h2 h3
          · rfl
          · rfl
          · subst h3; rfl
          · rfl
        let dHm1_tr := (khGetDiff X_trunc (h - 1)).filterMap (fun ((a, b), lc) =>
          (khTrieGet sMap b).map (fun nb => ((a, nb), lc)))
        let dHp1_tr := (khGetDiff X_trunc (h + 1)).filterMap (fun ((a, b), lc) =>
          (khTrieGet tMap a).map (fun na => ((na, b), lc)))
        let degs1_tr := khSetDeg X_trunc.degs (h - 1) (khGetObjs X_trunc (h - 1)) dHm1_tr
        let degs2_tr := khSetDeg degs1_tr h newOH newDH
        have hwf1 := h_setDeg_wf X_trunc.degs (h - 1) (khGetObjs X_trunc (h - 1)) dHm1_tr
        have hwf2 := h_setDeg_wf degs1_tr h newOH newDH
        have hwf3 := h_setDeg_wf degs2_tr (h + 1) newOH1 dHp1_tr
        refine ⟨?_, hFrX, ?_, ?_, ?_⟩
        · obtain ⟨hpwX, hneX, hedgeX⟩ := hWfX
          refine ⟨hwf3.2.1 (hwf2.2.1 (hwf1.2.1 hpwX)),
                  hwf3.2.2 (hwf2.2.2 (hwf1.2.2 hneX)), ?_⟩
          intro k e he
          rw [(h_mkY_get X_trunc k).2] at he
          rw [(h_mkY_get X_trunc k).1, (h_mkY_get X_trunc (k + 1)).1]
          by_cases hk1 : k = h + 1
          · subst hk1
            simp only [↓reduceIte, show h + 1 + 1 ≠ h + 1 by omega, show h + 1 + 1 ≠ h by omega] at he ⊢
            rcases List.mem_filterMap.mp he with ⟨⟨⟨a, b⟩, lc⟩, hab_mem, hab_map⟩
            rcases Option.map_eq_some_iff.mp hab_map with ⟨na, hna, rfl⟩
            exact ⟨h_tMap_lt a na hna, (hedgeX (h + 1) _ hab_mem).2⟩
          · by_cases hk0 : k = h
            · subst hk0
              simp only [hk1, ↓reduceIte] at he ⊢
              rcases List.mem_flatMap.mp he with ⟨⟨s, rTrie⟩, _, hs_mem⟩
              dsimp only at hs_mem
              cases hs : khTrieGet sMap s with
              | none => rw [hs] at hs_mem; simp at hs_mem
              | some ns =>
                  rw [hs] at hs_mem
                  rcases List.mem_filterMap.mp hs_mem with ⟨⟨t, lc⟩, _, ht_eq⟩
                  dsimp only at ht_eq
                  cases ht : khTrieGet tMap t with
                  | none => rw [ht] at ht_eq; simp at ht_eq
                  | some nt =>
                      rw [ht] at ht_eq
                      dsimp only at ht_eq
                      cases hlc : lc.isEmpty
                      · rw [hlc] at ht_eq
                        injection ht_eq with ht_eq
                        subst ht_eq
                        exact ⟨h_sMap_lt s ns hs, h_tMap_lt t nt ht⟩
                      · rw [hlc] at ht_eq
                        simp at ht_eq
            · by_cases hkm1 : k = h - 1
              · subst hkm1
                have h_add1 : h - 1 + 1 = h := by omega
                simp only [hk1, hk0, ↓reduceIte, h_add1, show h ≠ h + 1 by omega] at he ⊢
                rcases List.mem_filterMap.mp he with ⟨⟨⟨a, b⟩, lc⟩, hab_mem, hab_map⟩
                rcases Option.map_eq_some_iff.mp hab_map with ⟨nb, hnb, rfl⟩
                exact ⟨(hedgeX (h - 1) _ hab_mem).1, h_sMap_lt b nb hnb⟩
              · have hkp1_ne1 : k + 1 ≠ h + 1 := by omega
                have hkp1_ne0 : k + 1 ≠ h := by omega
                simp only [hk1, hk0, hkm1, hkp1_ne1, hkp1_ne0, ↓reduceIte] at he ⊢
                exact hedgeX k e he
        · intro d hd
          rcases hwf3.1 d hd with hd_eq | hd2
          · omega
          · rcases hwf2.1 d hd2 with hd_eq | hd1
            · omega
            · rcases hwf1.1 d hd1 with hd_eq | hd0
              · omega
              · exact hDegsX d hd0
        · intro a ha1 ha2
          rw [(h_mkY_get X_trunc a).1, (h_mkY_get X_tilde a).1]
          split_ifs
          · rfl
          · rfl
          · exact hObjsX a ha1 ha2
        · intro a ha1 ha2
          rw [(h_mkY_get X_trunc a).2, (h_mkY_get X_tilde a).2]
          split_ifs with h1 h2 h3
          · subst h1
            rw [hDiffX (h + 1) (by omega) ha2]
          · rfl
          · subst h3
            rw [hDiffX (h - 1) ha1 (by omega)]
          · exact hDiffX a ha1 ha2
      · simp only [↓reduceIte]
        exact ⟨hWfX, hFrX, hDegsX, hObjsX, hDiffX⟩

  
  let WfDTrie (len0 len1 : ℕ) (dTrie : KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) : Prop :=
    IsCanonicalTrie dTrie ∧
    ∀ ns rTrie, khTrieGet dTrie ns = some rTrie →
      IsCanonicalTrie rTrie ∧ ns < len0 ∧
      ∀ nt cTrie, khTrieGet rTrie nt = some cTrie → nt < len1

  have h_wfDTrie_empty : ∀ len0 len1, WfDTrie len0 len1 .empty := by
    intro len0 len1
    exact ⟨hCanEmpty, fun _ _ h => by cases h⟩

  have h_addEdge_wf : ∀ (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
      (oLen : ℤ → ℕ) (A_s B_s nh : ℤ) (ns nt outMask : ℕ) (val : KhFrac),
      (∀ p ∈ acc, A_s ≤ p.1 ∧ p.1 ≤ B_s) →
      (∀ z : ℤ, WfDTrie (oLen z) (oLen (z + 1)) (assocGet acc .empty z)) →
      A_s ≤ nh → nh ≤ B_s → ns < oLen nh → nt < oLen (nh + 1) →
      let acc' :=
        if khFracIsZero val then acc
        else
          let dTrie := assocGet acc .empty nh
          let rTrie := (khTrieGet dTrie ns).getD .empty
          let cTrie := (khTrieGet rTrie nt).getD .empty
          let cur := (khTrieGet cTrie outMask).getD khFracZero
          let nv := khFracAdd cur val
          let cTrie' := if khFracIsZero nv then khTrieSet cTrie outMask none else khTrieSet cTrie outMask (some nv)
          let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
          let dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
          assocUpdate acc nh dTrie'
      (∀ p ∈ acc', A_s ≤ p.1 ∧ p.1 ≤ B_s) ∧
      (∀ z : ℤ, WfDTrie (oLen z) (oLen (z + 1)) (assocGet acc' .empty z)) := by
    intro acc oLen A_s B_s nh ns nt outMask val hMem hWf hAs hBs hns hnt
    dsimp only
    cases khFracIsZero val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases h_assoc_mem_upd _ _ _ p hp with rfl | hp_old
        · exact ⟨hAs, hBs⟩
        · exact hMem p hp_old
      · intro z
        rw [h_assoc_get_upd]
        by_cases hzn : z = nh
        · subst hzn
          simp only [↓reduceIte]
          let dTrie := assocGet acc .empty z
          obtain ⟨hCanD, hSubD⟩ := hWf z
          let rTrie := (khTrieGet dTrie ns).getD .empty
          have h_rTrie : IsCanonicalTrie rTrie ∧
              (∀ nt' cTrie, khTrieGet rTrie nt' = some cTrie → nt' < oLen (z + 1)) := by
            cases hget : khTrieGet dTrie ns with
            | none =>
                dsimp [rTrie]
                rw [hget]
                exact ⟨hCanEmpty, fun _ _ h => by cases h⟩
            | some rt =>
                dsimp [rTrie]
                rw [hget]
                obtain ⟨hCanR, _, hSubR⟩ := hSubD ns rt hget
                exact ⟨hCanR, hSubR⟩
          let cTrie := (khTrieGet rTrie nt).getD .empty
          let cur := (khTrieGet cTrie outMask).getD khFracZero
          let nv := khFracAdd cur val
          let cTrie' := if khFracIsZero nv then khTrieSet cTrie outMask none else khTrieSet cTrie outMask (some nv)
          let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
          have hCanR' : IsCanonicalTrie rTrie' := hCanSet rTrie nt _ h_rTrie.1
          have hSubR' : ∀ nt' ct, khTrieGet rTrie' nt' = some ct → nt' < oLen (z + 1) := by
            intro nt' ct hct
            dsimp only [rTrie'] at hct
            rw [hTrieGetSet] at hct
            by_cases hnt_eq : nt' = nt
            · subst hnt_eq; exact hnt
            · simp only [hnt_eq, ↓reduceIte] at hct
              exact h_rTrie.2 nt' ct hct
          let dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
          refine ⟨hCanSet dTrie ns _ hCanD, ?_⟩
          intro ns' rt' hrt'
          change khTrieGet (khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')) ns' =
            some rt' at hrt'
          rw [hTrieGetSet] at hrt'
          by_cases hns_eq : ns' = ns
          · subst hns_eq
            simp only [↓reduceIte] at hrt'
            cases hemp_r : khTrieIsEmpty rTrie'
            · rw [hemp_r] at hrt'
              simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrt'
              subst hrt'
              exact ⟨hCanR', hns, hSubR'⟩
            · rw [hemp_r] at hrt'
              simp at hrt'
          · simp only [hns_eq, ↓reduceIte] at hrt'
            exact hSubD ns' rt' hrt'
        · simp only [hzn, ↓reduceIte]
          exact hWf z
    · exact ⟨hMem, hWf⟩

  have h_dedup_hs : ∀ (xs init : List ℤ) (a : ℤ),
      a ∈ xs.foldl (fun hs z => if hs.any (khIntEq z) then hs else hs ++ [z]) init ↔
        (a ∈ init ∨ a ∈ xs) := by
    intro xs
    induction xs with
    | nil =>
        intro init a
        simp
    | cons x rest ih =>
        intro init a
        simp only [List.foldl_cons, List.mem_cons]
        rw [ih]
        cases hany : init.any (khIntEq x)
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
          tauto
        · simp only [↓reduceIte]
          rcases List.any_eq_true.mp hany with ⟨y, hy, hxy⟩
          have hx_eq : x = y := (hIntEq x y).mp hxy
          subst hx_eq
          constructor
          · rintro (h1 | h2)
            · exact Or.inl h1
            · exact Or.inr (Or.inr h2)
          · rintro (h1 | rfl | h2)
            · exact Or.inl h1
            · exact Or.inl hy
            · exact Or.inr h2

  have h_fold_setDeg : ∀ (fr : List ℕ) (oFn : ℤ → List (KhMatching × ℤ))
      (dFn : ℤ → List ((ℕ × ℕ) × KhCobLinComb)) (hs : List ℤ) (degs0 : List KhTangleDeg),
      let res := hs.foldl (fun degs nh => khSetDeg degs nh (oFn nh) (dFn nh)) degs0
      (∀ d' ∈ res, d'.h ∈ hs ∨ d' ∈ degs0) ∧
      (List.Pairwise (fun d1 d2 => d1.h < d2.h) degs0 →
        List.Pairwise (fun d1 d2 => d1.h < d2.h) res) ∧
      ((∀ d ∈ degs0, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) →
        ∀ d' ∈ res, ¬(d'.objs.isEmpty = true ∧ d'.diff.isEmpty = true)) ∧
      (∀ a : ℤ, khGetObjs ⟨fr, res⟩ a = if a ∈ hs then oFn a else khGetObjs ⟨fr, degs0⟩ a) ∧
      (∀ a : ℤ, khGetDiff ⟨fr, res⟩ a = if a ∈ hs then dFn a else khGetDiff ⟨fr, degs0⟩ a) := by
    intro fr oFn dFn hs
    induction hs with
    | nil =>
        intro degs0
        simp
    | cons z rest ih =>
        intro degs0
        let degs1 := khSetDeg degs0 z (oFn z) (dFn z)
        obtain ⟨hMemR, hPwR, hNeR, hObjR, hDiffR⟩ := ih degs1
        have hwf1 := h_setDeg_wf degs0 z (oFn z) (dFn z)
        have hget1 := h_setDeg_get fr degs0 z (oFn z) (dFn z)
        simp only [List.foldl_cons]
        refine ⟨?_, fun hpw => hPwR (hwf1.2.1 hpw), fun hne => hNeR (hwf1.2.2 hne), ?_, ?_⟩
        · intro d' hd'
          rcases hMemR d' hd' with hr | hd1
          · exact Or.inl (List.mem_cons_of_mem z hr)
          · rcases hwf1.1 d' hd1 with rfl | hd0
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hd0
        · intro a
          rw [hObjR a, (hget1 a).1]
          by_cases har : a ∈ rest
          · simp [har, List.mem_cons_of_mem z har]
          · by_cases haz : a = z
            · subst haz; simp [har]
            · simp [har, haz]
        · intro a
          rw [hDiffR a, (hget1 a).2]
          by_cases har : a ∈ rest
          · simp [har, List.mem_cons_of_mem z har]
          · by_cases haz : a = z
            · subst haz; simp [har]
            · simp [har, haz]

  have h_attach_wf : ∀ (T : KhTangleComplex) (c : Crossing) (A_s B_s : ℤ),
      let U := khAttachUnreducedStep T c (some (A_s, B_s))
      KhWfTruncComplex U ∧
      (∀ d ∈ U.degs, A_s ≤ d.h ∧ d.h ≤ B_s) := by
    intro T c A_s B_s
    let isPos := c.2.2.2.2
    let h0 : ℤ := if isPos then 0 else -1
    let q0 : ℤ := if isPos then 1 else -2
    let h1 : ℤ := if isPos then 1 else 0
    let q1 : ℤ := if isPos then 2 else -1
    have h_hq_tup : (if isPos then ((0 : ℤ), (1 : ℤ), (1 : ℤ), (2 : ℤ)) else (-1, -2, 0, -1)) =
        (h0, q0, h1, q1) := (h_hq_bool isPos).1
    have h1_eq : h1 = h0 + 1 := (h_hq_bool isPos).2
    let bPrev := T.frontier
    let allArcs := sortNatList (bPrev ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
    let bNew := (khDedupSortedNat allArcs).filter (fun a =>
      Nat.beq ((allArcs.filter (Nat.beq a)).length) 1)
    let allMatchings : List KhMatching := T.degs.foldl (fun ms d =>
      d.objs.foldl (fun ms' (M, _) =>
        if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms) []
    let mIdxOf (M : KhMatching) : ℕ :=
      ((List.range allMatchings.length).find? (fun i => khMatchingEq (allMatchings.getD i []) M)).getD 0
    let smTable : KhNatTrie KhSmoothData :=
      (List.range allMatchings.length).foldl (fun tr i =>
        let M := allMatchings.getD i []
        let tr0 := khTrieSet tr (i <<< 1) (some (khSmoothCrossing bPrev M c false))
        khTrieSet tr0 ((i <<< 1) + 1) (some (khSmoothCrossing bPrev M c true))) .empty
    let getSm (mid : ℕ) (res : Bool) : KhSmoothData :=
      (khTrieGet smTable ((mid <<< 1) + (if res then 1 else 0))).getD
        { bNew := [], mNew := [], loops := [], glues := [], openPairs := [] }
    let ObjSt := List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
      KhNatTrie (KhNatTrie ℕ)
    let ObjInv (st : ObjSt) : Prop :=
      (∀ p ∈ st.1, A_s ≤ p.1 ∧ p.1 ≤ B_s ∧ p.2.1 = p.2.2.length) ∧
      (∀ (h : ℤ) (idx : ℕ) (res : Bool) (bits nidx : ℕ),
        khTrieGet4 st.2.1 (khEncodeInt h) idx (if res then 1 else 0) bits = some nidx →
        let nh := h + (if res then h1 else h0)
        A_s ≤ nh ∧ nh ≤ B_s ∧ nidx < (assocGet st.1 (0, []) nh).1)
    have h_bits_inv : ∀ (h nh : ℤ) (idx : ℕ) (res : Bool) (sm : KhSmoothData) (q dq : ℤ)
        (ks : List ℕ) (st : ObjSt),
        nh = h + (if res then h1 else h0) →
        A_s ≤ nh → nh ≤ B_s →
        ObjInv st →
        ObjInv (ks.foldl (fun (nM3, iT3, mT3) bits =>
          let pop := khPopcount bits
          let nq := q + dq + 2 * (pop : ℤ) - (sm.loops.length : ℤ)
          let (curLen, curRev) := assocGet nM3 (0, []) nh
          let nM4 := assocUpdate nM3 nh (curLen + 1, (sm.mNew, nq) :: curRev)
          let iT4 := khTrieSet4 iT3 (khEncodeInt h) idx (if res then 1 else 0) bits (some curLen)
          (nM4, iT4, mT3)) st) := by
      intro h nh idx res sm q dq ks
      induction ks with
      | nil => intro st _ _ _ hst; exact hst
      | cons bits rest ih =>
          intro st hnh hAs hBs hst
          apply ih _ hnh hAs hBs
          rcases st with ⟨nM3, iT3, mT3⟩
          obtain ⟨hMem3, hIdx3⟩ := hst
          dsimp only at hMem3 hIdx3 ⊢
          have h_cur_eq : (assocGet nM3 (0, []) nh).1 = (assocGet nM3 (0, []) nh).2.length := by
            dsimp [assocGet]
            cases hfind : nM3.find? (fun p => khIntEq p.1 nh) with
            | none => rfl
            | some p =>
                have hp_mem := List.mem_of_find?_eq_some hfind
                exact (hMem3 p hp_mem).2.2
          rcases hcur : assocGet nM3 (0, []) nh with ⟨curLen, curRev⟩
          rw [hcur] at h_cur_eq
          dsimp only at h_cur_eq
          refine ⟨?_, ?_⟩
          · intro p hp
            dsimp only at hp
            rcases h_assoc_mem_upd _ _ _ p hp with rfl | hp3
            · exact ⟨hAs, hBs, by simp [h_cur_eq]⟩
            · exact hMem3 p hp3
          · intro h' idx' res' bits' nidx' hget4
            dsimp only at hget4 ⊢
            rw [hTrieGetSet4] at hget4
            by_cases hmatch : khEncodeInt h' = khEncodeInt h ∧ idx' = idx ∧
                (if res' then 1 else 0) = (if res then 1 else 0) ∧ bits' = bits
            · rw [if_pos hmatch] at hget4
              injection hget4 with hget4
              have hh : h' = h := hEncInj hmatch.1
              have hres : res' = res := by
                cases res' <;> cases res <;> simp at hmatch ⊢
              subst hh hres hget4
              rw [← hnh, h_assoc_get_upd, if_pos rfl]
              exact ⟨hAs, hBs, by omega⟩
            · rw [if_neg hmatch] at hget4
              obtain ⟨hA', hB', hlt'⟩ := hIdx3 h' idx' res' bits' nidx' hget4
              refine ⟨hA', hB', ?_⟩
              rw [h_assoc_get_upd]
              by_cases heq : h' + (if res' then h1 else h0) = nh
              · rw [if_pos heq]
                rw [heq, hcur] at hlt'
                dsimp only at hlt' ⊢
                omega
              · rw [if_neg heq]
                exact hlt'

    let objBuildOut := T.degs.foldl (fun (nMap, iTr, mTr) d =>
      let h := d.h
      let hEnc := khEncodeInt h
      (List.range d.objs.length).foldl (fun (nM, iT, mT) idx =>
        let (M, q) := d.objs.getD idx ([], 0)
        let mid := mIdxOf M
        let mT' := khTrieSet2 mT hEnc idx (some mid)
        [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
          let nh := h + dh
          let inWin := khIntLe A_s nh && khIntLe nh B_s
          if !inWin then (nM2, iT2, mT2)
          else
            let sm := getSm mid res
            let lCnt := sm.loops.length
            let resKey := if res then 1 else 0
            (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
              let pop := khPopcount bits
              let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
              let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
              let nidx := curLen
              let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
                nM3.filter (fun p => !khIntEq p.1 nh)
              let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
              (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT'))
        (nMap, iTr, mTr)) (([], .empty, .empty) : ObjSt)

    have h_objBuild_inv : ObjInv objBuildOut := by
      have h_degs : ∀ (ds : List KhTangleDeg) (st0 : ObjSt),
          ObjInv st0 →
          ObjInv (ds.foldl (fun (nMap, iTr, mTr) d =>
            let h := d.h
            let hEnc := khEncodeInt h
            (List.range d.objs.length).foldl (fun (nM, iT, mT) idx =>
              let (M, q) := d.objs.getD idx ([], 0)
              let mid := mIdxOf M
              let mT' := khTrieSet2 mT hEnc idx (some mid)
              [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
                let nh := h + dh
                let inWin := khIntLe A_s nh && khIntLe nh B_s
                if !inWin then (nM2, iT2, mT2)
                else
                  let sm := getSm mid res
                  let lCnt := sm.loops.length
                  let resKey := if res then 1 else 0
                  (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
                    let pop := khPopcount bits
                    let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
                    let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
                    let nidx := curLen
                    let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
                      nM3.filter (fun p => !khIntEq p.1 nh)
                    let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
                    (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT'))
              (nMap, iTr, mTr)) st0) := by
        intro ds
        induction ds with
        | nil => intro st0 h0_inv; exact h0_inv
        | cons d rest ih_d =>
            intro st0 h0_inv
            apply ih_d
            have h_idxs : ∀ (is : List ℕ) (st1 : ObjSt),
                ObjInv st1 →
                ObjInv (is.foldl (fun (nM, iT, mT) idx =>
                  let (M, q) := d.objs.getD idx ([], 0)
                  let mid := mIdxOf M
                  let mT' := khTrieSet2 mT (khEncodeInt d.h) idx (some mid)
                  [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
                    let nh := d.h + dh
                    let inWin := khIntLe A_s nh && khIntLe nh B_s
                    if !inWin then (nM2, iT2, mT2)
                    else
                      let sm := getSm mid res
                      let lCnt := sm.loops.length
                      let resKey := if res then 1 else 0
                      (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
                        let pop := khPopcount bits
                        let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
                        let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
                        let nidx := curLen
                        let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
                          nM3.filter (fun p => !khIntEq p.1 nh)
                        let iT4 := khTrieSet4 iT3 (khEncodeInt d.h) idx resKey bits (some nidx)
                        (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT')) st1) := by
              intro is
              induction is with
              | nil => intro st1 h1_inv; exact h1_inv
              | cons idx rest_i ih_i =>
                  intro st1 h1_inv
                  apply ih_i
                  rcases st1 with ⟨nM, iT, mT⟩
                  have h1_mT : ObjInv (nM, iT, khTrieSet2 mT (khEncodeInt d.h) idx (some (mIdxOf (d.objs.getD idx ([], 0)).1))) := h1_inv
                  have h_one_res : ∀ (res : Bool) (dh dq : ℤ) (st2 : ObjSt),
                      dh = (if res then h1 else h0) →
                      ObjInv st2 →
                      ObjInv (
                        let nh := d.h + dh
                        let inWin := khIntLe A_s nh && khIntLe nh B_s
                        if !inWin then st2
                        else
                          let sm := getSm (mIdxOf (d.objs.getD idx ([], 0)).1) res
                          (List.range (1 <<< sm.loops.length)).foldl (fun (nM3, iT3, mT3) bits =>
                            let pop := khPopcount bits
                            let nq := (d.objs.getD idx ([], 0)).2 + dq + 2 * (pop : ℤ) - (sm.loops.length : ℤ)
                            let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
                            let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
                              nM3.filter (fun p => !khIntEq p.1 nh)
                            let iT4 := khTrieSet4 iT3 (khEncodeInt d.h) idx (if res then 1 else 0) bits (some curLen)
                            (nM4, iT4, mT3)) st2) := by
                    intro res dh dq st2 hdh h2_inv
                    dsimp only
                    cases hin : (khIntLe A_s (d.h + dh) && khIntLe (d.h + dh) B_s)
                    · exact h2_inv
                    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      obtain ⟨hA_le, hB_le⟩ := (Bool.and_eq_true _ _).mp hin
                      exact h_bits_inv d.h (d.h + dh) idx res _ _ dq _ st2
                        (by rw [hdh]) ((hIntLe _ _).mp hA_le) ((hIntLe _ _).mp hB_le) h2_inv
                  simp only [List.foldl_cons, List.foldl_nil]
                  exact h_one_res true h1 q1 _ rfl (h_one_res false h0 q0 _ rfl h1_mT)
            exact h_idxs (List.range d.objs.length) st0 h0_inv
      exact h_degs T.degs ([], .empty, .empty)
        (And.intro (fun _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h))

    let newObjsRevMap := objBuildOut.1
    let idxTrie := objBuildOut.2.1
    let objMidTrie := objBuildOut.2.2
    let oList (nh : ℤ) : List (KhMatching × ℤ) :=
      ((newObjsRevMap.find? (fun p => khIntEq p.1 nh)).map (fun p => p.2.2.reverse)).getD []
    have h_oList_len : ∀ nh : ℤ, (oList nh).length = (assocGet newObjsRevMap (0, []) nh).1 := by
      intro nh
      dsimp [oList, assocGet]
      cases hfind : newObjsRevMap.find? (fun p => khIntEq p.1 nh) with
      | none => rfl
      | some p =>
          have hp := h_objBuild_inv.1 p (List.mem_of_find?_eq_some hfind)
          simp [List.length_reverse, hp.2.2]
    let findNewIdx (h : ℤ) (idx : ℕ) (res : Bool) (bits : ℕ) : Option ℕ :=
      khTrieGet4 idxTrie (khEncodeInt h) idx (if res then 1 else 0) bits
    have h_findNewIdx_bound : ∀ h idx res bits nidx,
        findNewIdx h idx res bits = some nidx →
        let nh := h + (if res then h1 else h0)
        A_s ≤ nh ∧ nh ≤ B_s ∧ nidx < (oList nh).length := by
      intro h idx res bits nidx hf
      dsimp only
      rw [h_oList_len]
      exact h_objBuild_inv.2 h idx res bits nidx hf

    let getObjMid (h : ℤ) (idx : ℕ) : ℕ :=
      (khTrieGet2 objMidTrie (khEncodeInt h) idx).getD 0
    let addSingleEdge (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
        (nh : ℤ) (ns nt outMask : ℕ) (val : KhFrac) :
        List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) :=
      if khFracIsZero val then acc
      else
        let dTrie := (acc.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD .empty
        let rTrie := (khTrieGet dTrie ns).getD .empty
        let cTrie := (khTrieGet rTrie nt).getD .empty
        let cur := (khTrieGet cTrie outMask).getD khFracZero
        let nv := khFracAdd cur val
        let cTrie' := if khFracIsZero nv then khTrieSet cTrie outMask none else khTrieSet cTrie outMask (some nv)
        let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
        let dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
        (nh, dTrie') :: acc.filter (fun p => !khIntEq p.1 nh)

    let DiffInv (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))) : Prop :=
      (∀ p ∈ acc, A_s ≤ p.1 ∧ p.1 ≤ B_s) ∧
      (∀ z : ℤ, WfDTrie (oList z).length (oList (z + 1)).length (assocGet acc .empty z))

    have h_quads_inv1 : ∀ (h dh : ℤ) (sIdx tIdx : ℕ) (res : Bool) (coeff : KhFrac)
        (qds : List (ℕ × ℕ × ℕ × ℕ)) (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))),
        dh = (if res then h1 else h0) →
        DiffInv acc →
        DiffInv (qds.foldl (fun accQ (b0, b1, outM, wt) =>
          match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
          | some ns, some nt =>
              addSingleEdge accQ (h + dh) ns nt outM (khFracMul coeff (true, wt, 1))
          | _, _ => accQ) acc) := by
      intro h dh sIdx tIdx res coeff qds
      induction qds with
      | nil => intro acc _ hacc; exact hacc
      | cons qd rest ih =>
          intro acc hdh hacc
          apply ih _ hdh
          rcases qd with ⟨b0, b1, outM, wt⟩
          dsimp only
          cases hf0 : findNewIdx h sIdx res b0 with
          | none => exact hacc
          | some ns =>
              cases hf1 : findNewIdx (h + 1) tIdx res b1 with
              | none => exact hacc
              | some nt =>
                  obtain ⟨hA0, hB0, hns⟩ := h_findNewIdx_bound h sIdx res b0 ns hf0
                  obtain ⟨_, _, hnt⟩ := h_findNewIdx_bound (h + 1) tIdx res b1 nt hf1
                  rw [← hdh] at hA0 hB0 hns hnt
                  have h_add_eq : h + 1 + dh = h + dh + 1 := by omega
                  rw [h_add_eq] at hnt
                  exact h_addEdge_wf acc (fun z => (oList z).length) A_s B_s (h + dh)
                    ns nt outM _ hacc.1 hacc.2 hA0 hB0 hns hnt

    have h_quads_inv2 : ∀ (h : ℤ) (idx : ℕ) (sgn : KhFrac)
        (qds : List (ℕ × ℕ × ℕ × ℕ)) (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))),
        DiffInv acc →
        DiffInv (qds.foldl (fun accQ (b0, b1, outM, wt) =>
          match findNewIdx h idx false b0, findNewIdx h idx true b1 with
          | some ns, some nt =>
              addSingleEdge accQ (h + h0) ns nt outM (khFracMul sgn (true, wt, 1))
          | _, _ => accQ) acc) := by
      intro h idx sgn qds
      induction qds with
      | nil => intro acc hacc; exact hacc
      | cons qd rest ih =>
          intro acc hacc
          apply ih
          rcases qd with ⟨b0, b1, outM, wt⟩
          dsimp only
          cases hf0 : findNewIdx h idx false b0 with
          | none => exact hacc
          | some ns =>
              cases hf1 : findNewIdx h idx true b1 with
              | none => exact hacc
              | some nt =>
                  obtain ⟨hA0, hB0, hns⟩ := h_findNewIdx_bound h idx false b0 ns hf0
                  obtain ⟨_, _, hnt⟩ := h_findNewIdx_bound h idx true b1 nt hf1
                  simp only [↓reduceIte, Bool.false_eq_true] at hA0 hB0 hns hnt
                  have h_add_eq : h + h1 = h + h0 + 1 := by omega
                  rw [h_add_eq] at hnt
                  exact h_addEdge_wf acc (fun z => (oList z).length) A_s B_s (h + h0)
                    ns nt outM _ hacc.1 hacc.2 hA0 hB0 hns hnt

    let Diff1StW := List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)))))
    let diff1Out := T.degs.foldl (fun (acc, hdCache) (d : KhTangleDeg) =>
      let h := d.h
      d.diff.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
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
            (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) (acc, hdCache))
      (([], .empty) : Diff1StW)

    have h_diff1_inv : DiffInv diff1Out.1 := by
      have h_degs1 : ∀ (ds : List KhTangleDeg) (st : Diff1StW),
          DiffInv st.1 →
          DiffInv (ds.foldl (fun (acc, hdCache) (d : KhTangleDeg) =>
            let h := d.h
            d.diff.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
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
                  (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) (acc, hdCache)) st).1 := by
        intro ds
        induction ds with
        | nil => intro st hst; exact hst
        | cons d rest ih_d =>
            intro st hst
            apply ih_d
            have h_edges : ∀ (es : List ((ℕ × ℕ) × KhCobLinComb)) (st2 : Diff1StW),
                DiffInv st2.1 →
                DiffInv (es.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
                  let mid0 := getObjMid d.h sIdx
                  let mid1 := getObjMid (d.h + 1) tIdx
                  let M0 := allMatchings.getD mid0 []
                  let M1 := allMatchings.getD mid1 []
                  [(false, h0), (true, h1)].foldl (fun (acc3, hdC3) (res, dh) =>
                    let nh0 := d.h + dh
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
                        match findNewIdx d.h sIdx res b0, findNewIdx (d.h + 1) tIdx res b1 with
                        | some ns, some nt =>
                            addSingleEdge accQ nh0 ns nt outM (khFracMul coeff (true, wt, 1))
                        | _, _ => accQ) acc4
                      (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) st2).1 := by
              intro es
              induction es with
              | nil => intro st2 h2; exact h2
              | cons e rest_e ih_e =>
                  intro st2 h2
                  apply ih_e
                  rcases e with ⟨⟨sIdx, tIdx⟩, lc⟩
                  have h_res_lc : ∀ (res : Bool) (dh : ℤ) (items : KhCobLinComb) (st3 : Diff1StW),
                      dh = (if res then h1 else h0) →
                      DiffInv st3.1 →
                      DiffInv (items.foldl (fun (acc4, hdC4) (mF, coeff) =>
                        let mid0 := getObjMid d.h sIdx
                        let mid1 := getObjMid (d.h + 1) tIdx
                        let M0 := allMatchings.getD mid0 []
                        let M1 := allMatchings.getD mid1 []
                        let sm0 := getSm mid0 res
                        let sm1 := getSm mid1 res
                        let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 (if res then 1 else 0) mF with
                          | some qds => (qds, hdC4)
                          | none =>
                              let c01 := khCyclesOfMatchings M0 M1
                              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                              let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
                              (qds, khTrieSet4 hdC4 mid0 mid1 (if res then 1 else 0) mF (some qds))
                        let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
                          match findNewIdx d.h sIdx res b0, findNewIdx (d.h + 1) tIdx res b1 with
                          | some ns, some nt =>
                              addSingleEdge accQ (d.h + dh) ns nt outM (khFracMul coeff (true, wt, 1))
                          | _, _ => accQ) acc4
                        (acc5, hdC5)) st3).1 := by
                    intro res dh items
                    induction items with
                    | nil => intro st3 _ h3; exact h3
                    | cons mc rest_mc ih_mc =>
                        intro st3 hdh h3
                        apply ih_mc _ hdh
                        rcases st3 with ⟨acc4, hdC4⟩
                        rcases mc with ⟨mF, coeff⟩
                        exact h_quads_inv1 d.h dh sIdx tIdx res coeff _ acc4 hdh h3
                  simp only [List.foldl_cons, List.foldl_nil]
                  exact h_res_lc true h1 lc _ rfl (h_res_lc false h0 lc st2 rfl h2)
            exact h_edges d.diff st hst
      exact h_degs1 T.degs ([], .empty)
        (And.intro (fun _ h => nomatch h) (fun _ => h_wfDTrie_empty _ _))

    let Diff2StW := List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))
    let diff2Out := T.degs.foldl (fun (acc, sadCache) (d : KhTangleDeg) =>
      let h := d.h
      let nh0 := h + h0
      let sgn : KhFrac := if khIntEven h then khFracOne else khFracNegOne
      (List.range d.objs.length).foldl (fun (acc2, sC2) idx =>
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
        (acc3, sC3)) (acc, sadCache))
      ((diff1Out.1, .empty) : Diff2StW)

    have h_diff2_inv : DiffInv diff2Out.1 := by
      have h_degs2 : ∀ (ds : List KhTangleDeg) (st : Diff2StW),
          DiffInv st.1 →
          DiffInv (ds.foldl (fun (acc, sadCache) (d : KhTangleDeg) =>
            let h := d.h
            let nh0 := h + h0
            let sgn : KhFrac := if khIntEven h then khFracOne else khFracNegOne
            (List.range d.objs.length).foldl (fun (acc2, sC2) idx =>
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
              (acc3, sC3)) (acc, sadCache)) st).1 := by
        intro ds
        induction ds with
        | nil => intro st hst; exact hst
        | cons d rest ih_d =>
            intro st hst
            apply ih_d
            have h_idxs2 : ∀ (is : List ℕ) (st2 : Diff2StW),
                DiffInv st2.1 →
                DiffInv (is.foldl (fun (acc2, sC2) idx =>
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
                        addSingleEdge accQ (d.h + h0) ns nt outM
                          (khFracMul (if khIntEven d.h then khFracOne else khFracNegOne) (true, wt, 1))
                    | _, _ => accQ) acc2
                  (acc3, sC3)) st2).1 := by
              intro is
              induction is with
              | nil => intro st2 h2; exact h2
              | cons idx rest_i ih_i =>
                  intro st2 h2
                  apply ih_i
                  rcases st2 with ⟨acc2, sC2⟩
                  exact h_quads_inv2 d.h idx _ _ acc2 h2
            exact h_idxs2 (List.range d.objs.length) st hst
      exact h_degs2 T.degs (diff1Out.1, .empty) h_diff1_inv

    let diffAcc2 := diff2Out.1
    let dList (nh : ℤ) : List ((ℕ × ℕ) × KhCobLinComb) :=
      let dTrie := assocGet diffAcc2 .empty nh
      (khTrieToList dTrie).flatMap (fun (ns, rTrie) =>
        (khTrieToList rTrie).filterMap (fun (nt, cTrie) =>
          let lc := khTrieToList cTrie
          if lc.isEmpty then none else some ((ns, nt), lc)))
    let collectHs : List ℤ := (newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst).foldl
      (fun hs z => if hs.any (khIntEq z) then hs else hs ++ [z]) []
    let sortedDegs := collectHs.foldl (fun degs nh => khSetDeg degs nh (oList nh) (dList nh)) []
    let U_loc : KhTangleComplex := { frontier := bNew, degs := sortedDegs }
    have hU_eq : khAttachUnreducedStep T c (some (A_s, B_s)) = U_loc := by
      unfold khAttachUnreducedStep
      dsimp only [isPos]
      rw [h_hq_tup]
      rfl
    rw [hU_eq]
    have h_collect_mem : ∀ z : ℤ,
        z ∈ collectHs ↔ z ∈ newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst := by
      intro z
      rw [h_dedup_hs _ [] z]
      simp
    have h_fold_res := h_fold_setDeg bNew oList dList collectHs []
    have h_get_o : ∀ a : ℤ, khGetObjs U_loc a = oList a := by
      intro a
      rw [h_fold_res.2.2.2.1 a]
      split_ifs with ha
      · rfl
      · have ha_not : a ∉ newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst :=
          fun hm => ha ((h_collect_mem a).mpr hm)
        have hnone : newObjsRevMap.find? (fun p => khIntEq p.1 a) = none := by
          apply List.find?_eq_none.mpr
          intro p hp
          cases heq : khIntEq p.1 a
          · decide
          · have hp1 : p.1 = a := (hIntEq p.1 a).mp heq
            exact absurd (List.mem_append_left _ (hp1 ▸ List.mem_map_of_mem hp)) ha_not
        simp [khGetObjs, oList, hnone]
    have h_get_d : ∀ a : ℤ, khGetDiff U_loc a = dList a := by
      intro a
      rw [h_fold_res.2.2.2.2 a]
      split_ifs with ha
      · rfl
      · have ha_not : a ∉ newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst :=
          fun hm => ha ((h_collect_mem a).mpr hm)
        have hnone : diffAcc2.find? (fun p => khIntEq p.1 a) = none := by
          apply List.find?_eq_none.mpr
          intro p hp
          cases heq : khIntEq p.1 a
          · decide
          · have hp1 : p.1 = a := (hIntEq p.1 a).mp heq
            exact absurd (List.mem_append_right _ (hp1 ▸ List.mem_map_of_mem hp)) ha_not
        have hd_empty : dList a = [] := by
          simp [dList, assocGet, hnone, khTrieToList, khTrieToListAux]
        simp [khGetDiff, hd_empty]
    refine ⟨⟨h_fold_res.2.1 List.Pairwise.nil, h_fold_res.2.2.1 (fun _ h => nomatch h), ?_⟩, ?_⟩
    · intro nh e he
      rw [h_get_d nh] at he
      rw [h_get_o nh, h_get_o (nh + 1)]
      obtain ⟨hCanD, hSubD⟩ := h_diff2_inv.2 nh
      rcases List.mem_flatMap.mp he with ⟨⟨ns, rTrie⟩, hns_mem, he_filt⟩
      have hns_get : khTrieGet (assocGet diffAcc2 .empty nh) ns = some rTrie :=
        ((hTrieToList _ hCanD).2 ns rTrie).mp hns_mem
      obtain ⟨hCanR, hns_lt, hSubR⟩ := hSubD ns rTrie hns_get
      rcases List.mem_filterMap.mp he_filt with ⟨⟨nt, cTrie⟩, hnt_mem, he_opt⟩
      have hnt_get : khTrieGet rTrie nt = some cTrie :=
        ((hTrieToList _ hCanR).2 nt cTrie).mp hnt_mem
      have hnt_lt : nt < (oList (nh + 1)).length := hSubR nt cTrie hnt_get
      dsimp only at he_opt
      cases hemp_c : (khTrieToList cTrie).isEmpty
      · rw [hemp_c] at he_opt
        injection he_opt with he_opt
        subst he_opt
        exact ⟨hns_lt, hnt_lt⟩
      · rw [hemp_c] at he_opt
        simp at he_opt
    · intro d hd
      rcases h_fold_res.1 d hd with hdh | hnil
      · rcases List.mem_append.mp ((h_collect_mem d.h).mp hdh) with hm1 | hm2
        · rcases List.mem_map.mp hm1 with ⟨p, hp, hp_eq⟩
          rw [← hp_eq]
          exact ⟨(h_objBuild_inv.1 p hp).1, (h_objBuild_inv.1 p hp).2.1⟩
        · rcases List.mem_map.mp hm2 with ⟨p, hp, hp_eq⟩
          rw [← hp_eq]
          exact h_diff2_inv.1 p hp
      · cases hnil

  
  have h_get_cons_ne : ∀ (d : KhTangleDeg) (rest : List KhTangleDeg) (k : ℤ),
      d.h ≠ k →
      khGetObjs ⟨[], d :: rest⟩ k = khGetObjs ⟨[], rest⟩ k ∧
      khGetDiff ⟨[], d :: rest⟩ k = khGetDiff ⟨[], rest⟩ k := by
    intro d rest k hne
    have hdk : khIntEq d.h k = false := (hIntEq_f d.h k).mpr hne
    simp [khGetObjs, khGetDiff, List.find?, hdk]

  have h_get_cons_eq : ∀ (d : KhTangleDeg) (rest : List KhTangleDeg),
      khGetObjs ⟨[], d :: rest⟩ d.h = d.objs ∧
      khGetDiff ⟨[], d :: rest⟩ d.h = d.diff := by
    intro d rest
    have hdd : khIntEq d.h d.h = true := (hIntEq d.h d.h).mpr rfl
    simp [khGetObjs, khGetDiff, List.find?, hdd]

  have h_get_none_gt : ∀ (xs : List KhTangleDeg) (k : ℤ),
      (∀ x ∈ xs, k < x.h) →
      khGetObjs ⟨[], xs⟩ k = [] ∧ khGetDiff ⟨[], xs⟩ k = [] := by
    intro xs k hgt
    have hnone : xs.find? (fun d => khIntEq d.h k) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      have hne : x.h ≠ k := by have := hgt x hx; omega
      rw [(hIntEq_f x.h k).mpr hne]
      decide
    simp [khGetObjs, khGetDiff, hnone]

  have h_pw_mem_get : ∀ (ds : List KhTangleDeg) (d : KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      d ∈ ds →
      khGetObjs ⟨[], ds⟩ d.h = d.objs ∧ khGetDiff ⟨[], ds⟩ d.h = d.diff := by
    intro ds
    induction ds with
    | nil => intro d _ hd; cases hd
    | cons x rest ih =>
        intro d hpw hd
        rw [List.pairwise_cons] at hpw
        rcases List.mem_cons.mp hd with rfl | hmem
        · exact h_get_cons_eq d rest
        · have hne : x.h ≠ d.h := by have := hpw.1 d hmem; omega
          rw [(h_get_cons_ne x rest d.h hne).1, (h_get_cons_ne x rest d.h hne).2]
          exact ih d hpw.2 hmem

  have h_eval2 : ∀ {S V : Type} (Inv : S → Prop) (proj : S → V)
      (step : S → KhTangleDeg → S) (k1 k2 : ℤ)
      (F1 F2 : List (KhMatching × ℤ) → List ((ℕ × ℕ) × KhCobLinComb) → V → V),
      k1 < k2 →
      (∀ v, F1 [] [] v = v) →
      (∀ v, F2 [] [] v = v) →
      ∀ (ds : List KhTangleDeg) (st : S),
        List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
        Inv st →
        (∀ d ∈ ds, ∀ s, Inv s → Inv (step s d)) →
        (∀ d ∈ ds, ∀ s, Inv s → d.h ≠ k1 → d.h ≠ k2 → proj (step s d) = proj s) →
        (∀ d ∈ ds, ∀ s, Inv s → d.h = k1 → proj (step s d) = F1 d.objs d.diff (proj s)) →
        (∀ d ∈ ds, ∀ s, Inv s → d.h = k2 → proj (step s d) = F2 d.objs d.diff (proj s)) →
        proj (ds.foldl step st) =
          F2 (khGetObjs ⟨[], ds⟩ k2) (khGetDiff ⟨[], ds⟩ k2)
            (F1 (khGetObjs ⟨[], ds⟩ k1) (khGetDiff ⟨[], ds⟩ k1) (proj st)) := by
    intro S V Inv proj step k1 k2 F1 F2 hk12 hF1_id hF2_id ds
    induction ds with
    | nil =>
        intro st _ _ _ _ _ _
        simp [khGetObjs, khGetDiff, hF1_id, hF2_id]
    | cons d rest ih =>
        intro st hpw hInv hPres hNe hEq1 hEq2
        rw [List.pairwise_cons] at hpw
        have hInv' : Inv (step st d) := hPres d List.mem_cons_self st hInv
        have h_ih := ih (step st d) hpw.2 hInv'
          (fun x hx => hPres x (List.mem_cons_of_mem d hx))
          (fun x hx => hNe x (List.mem_cons_of_mem d hx))
          (fun x hx => hEq1 x (List.mem_cons_of_mem d hx))
          (fun x hx => hEq2 x (List.mem_cons_of_mem d hx))
        simp only [List.foldl_cons]
        rw [h_ih]
        by_cases hd1 : d.h = k1
        · have hd2 : d.h ≠ k2 := by omega
          have hr1 := h_get_none_gt rest k1 (fun x hx => by have := hpw.1 x hx; omega)
          have hc2 := h_get_cons_ne d rest k2 hd2
          have hc1 := h_get_cons_eq d rest
          rw [hr1.1, hr1.2, hF1_id, hEq1 d List.mem_cons_self st hInv hd1,
              ← hc2.1, ← hc2.2, ← hd1, ← hc1.1, ← hc1.2]
        · by_cases hd2 : d.h = k2
          · have hr2 := h_get_none_gt rest k2 (fun x hx => by have := hpw.1 x hx; omega)
            have hr1 := h_get_none_gt rest k1 (fun x hx => by have := hpw.1 x hx; omega)
            have hcr1 := h_get_none_gt (d :: rest) k1 (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hxr
              · omega
              · have := hpw.1 x hxr; omega)
            have hc2 := h_get_cons_eq d rest
            rw [hr2.1, hr2.2, hr1.1, hr1.2, hcr1.1, hcr1.2, hF1_id, hF2_id, hF1_id,
                hEq2 d List.mem_cons_self st hInv hd2, ← hd2, ← hc2.1, ← hc2.2]
          · have hc1 := h_get_cons_ne d rest k1 hd1
            have hc2 := h_get_cons_ne d rest k2 hd2
            rw [hNe d List.mem_cons_self st hInv hd1 hd2, hc1.1, hc1.2, hc2.1, hc2.2]

  let inWinFn (win : Option (ℤ × ℤ)) (nh : ℤ) : Bool :=
    match win with
    | none => true
    | some (lo, hi) => khIntLe lo nh && khIntLe nh hi

  let stepBlockObjs (bPrev : List ℕ) (c : Crossing) (res : Bool) (dq : ℤ)
      (objs : List (KhMatching × ℤ)) : List (KhMatching × ℤ) :=
    (List.range objs.length).flatMap (fun idx =>
      let pq := objs.getD idx ([], 0)
      let sm := khSmoothCrossing bPrev pq.1 c res
      let lCnt := sm.loops.length
      (List.range (1 <<< lCnt)).map (fun bits =>
        (sm.mNew, pq.2 + dq + 2 * (khPopcount bits : ℤ) - (lCnt : ℤ))))

  let stepObjsAt (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ))
      (nh : ℤ) : List (KhMatching × ℤ) :=
    let h0 : ℤ := if c.2.2.2.2 then 0 else -1
    let q0 : ℤ := if c.2.2.2.2 then 1 else -2
    let h1 : ℤ := if c.2.2.2.2 then 1 else 0
    let q1 : ℤ := if c.2.2.2.2 then 2 else -1
    if inWinFn win nh then
      stepBlockObjs T.frontier c true q1 (khGetObjs T (nh - h1)) ++
      stepBlockObjs T.frontier c false q0 (khGetObjs T (nh - h0))
    else []

  let blockOffset (bPrev : List ℕ) (c : Crossing) (res : Bool)
      (objs : List (KhMatching × ℤ)) (idx : ℕ) : ℕ :=
    ((List.range idx).map (fun j =>
      1 <<< (khSmoothCrossing bPrev (objs.getD j ([], 0)).1 c res).loops.length)).sum

  let blockIdx (bPrev : List ℕ) (c : Crossing) (res : Bool)
      (objs : List (KhMatching × ℤ)) (idx bits : ℕ) : Option ℕ :=
    if Nat.blt idx objs.length then
      let lCnt := (khSmoothCrossing bPrev (objs.getD idx ([], 0)).1 c res).loops.length
      if Nat.blt bits (1 <<< lCnt) then
        some (blockOffset bPrev c res objs idx + bits)
      else none
    else none

  let addEdgeTrie (dTrie : KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))
      (ns nt outMask : ℕ) (val : KhFrac) :
      KhNatTrie (KhNatTrie (KhNatTrie KhFrac)) :=
    if khFracIsZero val then dTrie
    else
      let rTrie := (khTrieGet dTrie ns).getD .empty
      let cTrie := (khTrieGet rTrie nt).getD .empty
      let cur := (khTrieGet cTrie outMask).getD khFracZero
      let nv := khFracAdd cur val
      let cTrie' := if khFracIsZero nv then khTrieSet cTrie outMask none else khTrieSet cTrie outMask (some nv)
      let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
      khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')

  let stepDiffAt (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ))
      (nh0 : ℤ) : List ((ℕ × ℕ) × KhCobLinComb) :=
    let bPrev := T.frontier
    let h0 : ℤ := if c.2.2.2.2 then 0 else -1
    let h1 : ℤ := if c.2.2.2.2 then 1 else 0
    let q1 : ℤ := if c.2.2.2.2 then 2 else -1
    let in0 := inWinFn win nh0
    let in1 := inWinFn win (nh0 + 1)
    let o_am1 := khGetObjs T (nh0 - h1)
    let o_a := khGetObjs T (nh0 - h0)
    let o_ap1 := khGetObjs T (nh0 - h0 + 1)
    let diff_am1 := khGetDiff T (nh0 - h1)
    let diff_a := khGetDiff T (nh0 - h0)
    let len_true_0 := (stepBlockObjs bPrev c true q1 o_am1).length
    let len_true_1 := (stepBlockObjs bPrev c true q1 o_a).length
    let tr1 : KhNatTrie (KhNatTrie (KhNatTrie KhFrac)) :=
      diff_am1.foldl (fun acc ((sIdx, tIdx), lc) =>
        let M0 := (o_am1.getD sIdx ([], 0)).1
        let M1 := (o_a.getD tIdx ([], 0)).1
        let sm0 := khSmoothCrossing bPrev M0 c true
        let sm1 := khSmoothCrossing bPrev M1 c true
        let c01 := khCyclesOfMatchings M0 M1
        let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
        lc.foldl (fun acc2 (mF, coeff) =>
          let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF true true
          quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match (if in0 then blockIdx bPrev c true o_am1 sIdx b0 else none),
                  (if in1 then blockIdx bPrev c true o_a tIdx b1 else none) with
            | some ns, some nt =>
                addEdgeTrie accQ ns nt outM (khFracMul coeff (true, wt, 1))
            | _, _ => accQ) acc2) acc) .empty
    let tr2 : KhNatTrie (KhNatTrie (KhNatTrie KhFrac)) :=
      diff_a.foldl (fun acc ((sIdx, tIdx), lc) =>
        let M0 := (o_a.getD sIdx ([], 0)).1
        let M1 := (o_ap1.getD tIdx ([], 0)).1
        let sm0 := khSmoothCrossing bPrev M0 c false
        let sm1 := khSmoothCrossing bPrev M1 c false
        let c01 := khCyclesOfMatchings M0 M1
        let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
        lc.foldl (fun acc2 (mF, coeff) =>
          let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF false false
          quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match (if in0 then blockIdx bPrev c false o_a sIdx b0 else none),
                  (if in1 then blockIdx bPrev c false o_ap1 tIdx b1 else none) with
            | some k0, some k1 =>
                addEdgeTrie accQ (len_true_0 + k0) (len_true_1 + k1) outM
                  (khFracMul coeff (true, wt, 1))
            | _, _ => accQ) acc2) acc) tr1
    let sgn : KhFrac := if khIntEven (nh0 - h0) then khFracOne else khFracNegOne
    let tr3 : KhNatTrie (KhNatTrie (KhNatTrie KhFrac)) :=
      (List.range o_a.length).foldl (fun acc idx =>
        let M := (o_a.getD idx ([], 0)).1
        let sm0 := khSmoothCrossing bPrev M c false
        let sm1 := khSmoothCrossing bPrev M c true
        let c01 := khCyclesOfMatchings M M
        let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
        let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
        quads.foldl (fun accQ (b0, b1, outM, wt) =>
          match (if in0 then blockIdx bPrev c false o_a idx b0 else none),
                (if in1 then blockIdx bPrev c true o_a idx b1 else none) with
          | some k0, some nt =>
              addEdgeTrie accQ (len_true_0 + k0) nt outM (khFracMul sgn (true, wt, 1))
          | _, _ => accQ) acc) tr2
    (khTrieToList tr3).flatMap (fun (ns, rTrie) =>
      (khTrieToList rTrie).filterMap (fun (nt, cTrie) =>
        let lc := khTrieToList cTrie
        if lc.isEmpty then none else some ((ns, nt), lc)))

  have h_getD_mem : ∀ {α : Type} (xs : List α) (dflt : α) (j : ℕ),
      j < xs.length → xs.getD j dflt ∈ xs := by
    intro α xs dflt j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj

  have h_attach_eval : ∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)),
      KhWfTruncComplex T →
      let U := khAttachUnreducedStep T c win
      (∀ nh : ℤ, khGetObjs U nh = stepObjsAt T c win nh) ∧
      (∀ nh0 : ℤ, khGetDiff U nh0 = stepDiffAt T c win nh0) := by
    intro T c win hWfT
    obtain ⟨hpwT, _hneT, hedgeT⟩ := hWfT
    let isPos := c.2.2.2.2
    let h0 : ℤ := if isPos then 0 else -1
    let q0 : ℤ := if isPos then 1 else -2
    let h1 : ℤ := if isPos then 1 else 0
    let q1 : ℤ := if isPos then 2 else -1
    have h_hq_tup : (if isPos then ((0 : ℤ), (1 : ℤ), (1 : ℤ), (2 : ℤ)) else (-1, -2, 0, -1)) =
        (h0, q0, h1, q1) := (h_hq_bool isPos).1
    have h1_eq : h1 = h0 + 1 := (h_hq_bool isPos).2
    let bPrev := T.frontier
    let allArcs := sortNatList (bPrev ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
    let bNew := (khDedupSortedNat allArcs).filter (fun a =>
      Nat.beq ((allArcs.filter (Nat.beq a)).length) 1)
    let allMatchings : List KhMatching := T.degs.foldl (fun ms d =>
      d.objs.foldl (fun ms' (M, _) =>
        if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms) []
    let mIdxOf (M : KhMatching) : ℕ :=
      ((List.range allMatchings.length).find? (fun i => khMatchingEq (allMatchings.getD i []) M)).getD 0
    let smTable : KhNatTrie KhSmoothData :=
      (List.range allMatchings.length).foldl (fun tr i =>
        let M := allMatchings.getD i []
        let tr0 := khTrieSet tr (i <<< 1) (some (khSmoothCrossing bPrev M c false))
        khTrieSet tr0 ((i <<< 1) + 1) (some (khSmoothCrossing bPrev M c true))) .empty
    let getSm (mid : ℕ) (res : Bool) : KhSmoothData :=
      (khTrieGet smTable ((mid <<< 1) + (if res then 1 else 0))).getD
        { bNew := [], mNew := [], loops := [], glues := [], openPairs := [] }

    
    have h_am_objs : ∀ (objs : List (KhMatching × ℤ)) (ms : List KhMatching) (M0 : KhMatching),
        M0 ∈ objs.foldl (fun ms' (M, _) =>
          if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms ↔
          (M0 ∈ ms ∨ M0 ∈ objs.map Prod.fst) := by
      intro objs
      induction objs with
      | nil => intro ms M0; simp
      | cons pq rest ih =>
          intro ms M0
          rcases pq with ⟨M, q⟩
          simp only [List.foldl_cons, List.map_cons, List.mem_cons]
          rw [ih]
          cases hany : ms.any (khMatchingEq M)
          · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
            tauto
          · simp only [↓reduceIte]
            rcases List.any_eq_true.mp hany with ⟨M', hM', hMM'⟩
            have hMeq : M = M' := (hMatchEq M M').mp hMM'
            subst hMeq
            constructor
            · rintro (h1 | h2)
              · exact Or.inl h1
              · exact Or.inr (Or.inr h2)
            · rintro (h1 | rfl | h2)
              · exact Or.inl h1
              · exact Or.inl hM'
              · exact Or.inr h2

    have h_am_degs : ∀ (ds : List KhTangleDeg) (ms : List KhMatching) (M0 : KhMatching),
        (M0 ∈ ms ∨ ∃ d ∈ ds, ∃ p ∈ d.objs, p.1 = M0) →
        M0 ∈ ds.foldl (fun ms1 d =>
          d.objs.foldl (fun ms' (M, _) =>
            if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms1) ms := by
      intro ds
      induction ds with
      | nil =>
          intro ms M0 h
          rcases h with hms | ⟨_, hd, _⟩
          · exact hms
          · cases hd
      | cons d rest ih =>
          intro ms M0 h
          simp only [List.foldl_cons]
          apply ih
          rcases h with hms | ⟨d', hd', p, hp, rfl⟩
          · exact Or.inl ((h_am_objs d.objs ms M0).mpr (Or.inl hms))
          · rcases List.mem_cons.mp hd' with hd_eq | hd_rest
            · rw [hd_eq] at hp
              exact Or.inl ((h_am_objs d.objs ms p.1).mpr (Or.inr (List.mem_map_of_mem hp)))
            · exact Or.inr ⟨d', hd_rest, p, hp, rfl⟩

    have h_am_mem : ∀ d ∈ T.degs, ∀ p ∈ d.objs, p.1 ∈ allMatchings :=
      fun d hd p hp => h_am_degs T.degs [] p.1 (Or.inr ⟨d, hd, p, hp, rfl⟩)

    have h_mIdxOf : ∀ M ∈ allMatchings,
        mIdxOf M < allMatchings.length ∧ allMatchings.getD (mIdxOf M) [] = M := by
      intro M hM
      rcases List.mem_iff_getElem.mp hM with ⟨i, hi, hget⟩
      have hi_mem : i ∈ List.range allMatchings.length := List.mem_range.mpr hi
      have hi_eq : khMatchingEq (allMatchings.getD i []) M = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]
        exact (hMatchEq M M).mpr rfl
      dsimp only [mIdxOf]
      cases hfind : (List.range allMatchings.length).find?
          (fun j => khMatchingEq (allMatchings.getD j []) M) with
      | none =>
          have hnone := List.find?_eq_none.mp hfind i hi_mem
          rw [hi_eq] at hnone
          contradiction
      | some j =>
          dsimp only [Option.getD_some]
          have hj_lt : j < allMatchings.length :=
            List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hj_prop := List.find?_some hfind
          have hj_eq : allMatchings.getD j [] = M :=
            (hMatchEq (allMatchings.getD j []) M).mp hj_prop
          exact ⟨hj_lt, hj_eq⟩

    have h_sh1 : ∀ x : ℕ, x <<< 1 = 2 * x := fun x => by
      rw [Nat.shiftLeft_eq]
      ring

    have h_smTable_get : ∀ (n : ℕ),
        let tr := (List.range n).foldl (fun tr i =>
          let M := allMatchings.getD i []
          let tr0 := khTrieSet tr (i <<< 1) (some (khSmoothCrossing bPrev M c false))
          khTrieSet tr0 ((i <<< 1) + 1) (some (khSmoothCrossing bPrev M c true))) .empty
        ∀ mid < n, ∀ res : Bool,
          khTrieGet tr ((mid <<< 1) + (if res then 1 else 0)) =
            some (khSmoothCrossing bPrev (allMatchings.getD mid []) c res) := by
      intro n
      induction n with
      | zero =>
          intro mid hlt
          omega
      | succ n ih =>
          dsimp only at ih ⊢
          intro mid hlt res
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hTrieGetSet, hTrieGetSet]
          by_cases hmn : mid = n
          · subst hmn
            cases res
            · have hne : mid <<< 1 + 0 ≠ mid <<< 1 + 1 := by rw [h_sh1]; omega
              simp [hne]
            · simp
          · have hlt' : mid < n := by omega
            cases res
            · have h1 : mid <<< 1 + 0 ≠ n <<< 1 + 1 := by rw [h_sh1 mid, h_sh1 n]; omega
              have h2 : mid <<< 1 + 0 ≠ n <<< 1 := by rw [h_sh1 mid, h_sh1 n]; omega
              simp only [Bool.false_eq_true, ↓reduceIte, h1, h2]
              exact ih mid hlt' false
            · have h1 : mid <<< 1 + 1 ≠ n <<< 1 + 1 := by rw [h_sh1 mid, h_sh1 n]; omega
              have h2 : mid <<< 1 + 1 ≠ n <<< 1 := by rw [h_sh1 mid, h_sh1 n]; omega
              simp only [↓reduceIte, h1, h2]
              exact ih mid hlt' true

    have h_getSm : ∀ mid < allMatchings.length, ∀ res : Bool,
        getSm mid res = khSmoothCrossing bPrev (allMatchings.getD mid []) c res := by
      intro mid hlt res
      dsimp only [getSm, smTable]
      rw [h_smTable_get allMatchings.length mid hlt res]
      rfl

    
    let ObjSt := List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
      KhNatTrie (KhNatTrie ℕ)

    let bitsStep (hEnc idx resKey : ℕ) (nh : ℤ) (mNew : KhMatching) (q dq : ℤ) (lCnt : ℕ)
        (st : ObjSt) (bits : ℕ) : ObjSt :=
      let (nM3, iT3, mT3) := st
      let pop := khPopcount bits
      let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
      let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
      let nidx := curLen
      let nM4 := (nh, (curLen + 1, (mNew, nq) :: curRev)) ::
        nM3.filter (fun p => !khIntEq p.1 nh)
      let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
      (nM4, iT4, mT3)

    have h_bits_eval : ∀ (hEnc idx resKey : ℕ) (nh : ℤ) (mNew : KhMatching) (q dq : ℤ) (lCnt : ℕ)
        (st0 : ObjSt) (k : ℕ),
        let st_k := (List.range k).foldl (bitsStep hEnc idx resKey nh mNew q dq lCnt) st0
        let len0 := (assocGet st0.1 (0, []) nh).1
        let rev0 := (assocGet st0.1 (0, []) nh).2
        st_k.2.2 = st0.2.2 ∧
        (∀ z : ℤ, assocGet st_k.1 (0, []) z =
          if z = nh then
            (len0 + k,
             ((List.range k).map (fun b =>
               (mNew, q + dq + 2 * (khPopcount b : ℤ) - (lCnt : ℤ)))).reverse ++ rev0)
          else assocGet st0.1 (0, []) z) ∧
        (∀ hE' idx' rk' b',
          khTrieGet4 st_k.2.1 hE' idx' rk' b' =
            if hE' = hEnc ∧ idx' = idx ∧ rk' = resKey ∧ b' < k then some (len0 + b')
            else khTrieGet4 st0.2.1 hE' idx' rk' b') := by
      intro hEnc idx resKey nh mNew q dq lCnt st0 k
      induction k with
      | zero =>
          dsimp only
          refine ⟨rfl, fun z => ?_, fun hE' idx' rk' b' => ?_⟩
          · split_ifs with hz
            · subst hz; simp
            · rfl
          · simp
      | succ k ih =>
          obtain ⟨ih_mT, ih_nM, ih_iT⟩ := ih
          dsimp only at ih_mT ih_nM ih_iT ⊢
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases hstk : (List.range k).foldl (bitsStep hEnc idx resKey nh mNew q dq lCnt) st0 with
            ⟨nMk, iTk, mTk⟩
          rw [hstk] at ih_mT ih_nM ih_iT
          dsimp only at ih_mT ih_nM ih_iT
          have hcur : ((nMk.find? (fun p => khIntEq p.1 nh)).map Prod.snd).getD (0, []) =
              ((assocGet st0.1 (0, []) nh).1 + k,
               ((List.range k).map (fun b =>
                 (mNew, q + dq + 2 * (khPopcount b : ℤ) - (lCnt : ℤ)))).reverse ++
               (assocGet st0.1 (0, []) nh).2) := by
            have := ih_nM nh
            simpa [assocGet] using this
          dsimp only [bitsStep]
          rw [hcur]
          dsimp only
          refine ⟨ih_mT, fun z => ?_, fun hE' idx' rk' b' => ?_⟩
          · change assocGet (assocUpdate nMk nh _) (0, []) z = _
            rw [h_assoc_get_upd]
            by_cases hz : z = nh
            · subst hz
              simp [List.range_succ, Nat.add_assoc]
            · simp only [hz, ↓reduceIte]
              rw [ih_nM z, if_neg hz]
          · rw [hTrieGetSet4]
            by_cases hmatch : hE' = hEnc ∧ idx' = idx ∧ rk' = resKey ∧ b' = k
            · rw [if_pos hmatch]
              rcases hmatch with ⟨rfl, rfl, rfl, rfl⟩
              simp [Nat.lt_succ_self]
            · rw [if_neg hmatch, ih_iT]
              by_cases hlt_k : hE' = hEnc ∧ idx' = idx ∧ rk' = resKey ∧ b' < k
              · rcases hlt_k with ⟨rfl, rfl, rfl, hb⟩
                simp [hb, Nat.lt_succ_of_lt hb]
              · have hnot_k1 : ¬(hE' = hEnc ∧ idx' = idx ∧ rk' = resKey ∧ b' < k + 1) := by
                  rintro ⟨rfl, rfl, rfl, hb1⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hb1 with hbk | rfl
                  · exact hlt_k ⟨rfl, rfl, rfl, hbk⟩
                  · exact hmatch ⟨rfl, rfl, rfl, rfl⟩
                rw [if_neg hlt_k, if_neg hnot_k1]

    have h_pref_len : ∀ (objs : List (KhMatching × ℤ)) (res : Bool) (dq : ℤ) (r : ℕ),
        ((List.range r).flatMap (fun j =>
          let pq := objs.getD j ([], 0)
          let sm := khSmoothCrossing bPrev pq.1 c res
          (List.range (1 <<< sm.loops.length)).map (fun b =>
            (sm.mNew, pq.2 + dq + 2 * (khPopcount b : ℤ) - (sm.loops.length : ℤ))))).length =
        blockOffset bPrev c res objs r := by
      intro objs res dq r
      induction r with
      | zero => simp [blockOffset]
      | succ r ih =>
          simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            List.length_append, List.length_map, List.length_range, ih,
            blockOffset, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

    let degStepObj (st : ObjSt) (d : KhTangleDeg) : ObjSt :=
      let (nMap, iTr, mTr) := st
      let h := d.h
      let hEnc := khEncodeInt h
      (List.range d.objs.length).foldl (fun (nM, iT, mT) idx =>
        let (M, q) := d.objs.getD idx ([], 0)
        let mid := mIdxOf M
        let mT' := khTrieSet2 mT hEnc idx (some mid)
        [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
          let nh := h + dh
          let inWin := match win with
            | none => true
            | some (lo, hi) => khIntLe lo nh && khIntLe nh hi
          if !inWin then (nM2, iT2, mT2)
          else
            let sm := getSm mid res
            let lCnt := sm.loops.length
            let resKey := if res then 1 else 0
            (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
              let pop := khPopcount bits
              let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
              let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
              let nidx := curLen
              let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
                nM3.filter (fun p => !khIntEq p.1 nh)
              let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
              (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT'))
        (nMap, iTr, mTr)

    have h_degStepObj_eval : ∀ d ∈ T.degs, ∀ (st0 : ObjSt),
        let st' := degStepObj st0 d
        let len_f0 := (assocGet st0.1 (0, []) (d.h + h0)).1
        let rev_f0 := (assocGet st0.1 (0, []) (d.h + h0)).2
        let len_t0 := (assocGet st0.1 (0, []) (d.h + h1)).1
        let rev_t0 := (assocGet st0.1 (0, []) (d.h + h1)).2
        (∀ hE' j, khTrieGet2 st'.2.2 hE' j =
          if hE' = khEncodeInt d.h ∧ j < d.objs.length then
            some (mIdxOf (d.objs.getD j ([], 0)).1)
          else khTrieGet2 st0.2.2 hE' j) ∧
        (∀ z : ℤ, assocGet st'.1 (0, []) z =
          if z = d.h + h0 then
            if inWinFn win (d.h + h0) then
              (len_f0 + (stepBlockObjs bPrev c false q0 d.objs).length,
               (stepBlockObjs bPrev c false q0 d.objs).reverse ++ rev_f0)
            else (len_f0, rev_f0)
          else if z = d.h + h1 then
            if inWinFn win (d.h + h1) then
              (len_t0 + (stepBlockObjs bPrev c true q1 d.objs).length,
               (stepBlockObjs bPrev c true q1 d.objs).reverse ++ rev_t0)
            else (len_t0, rev_t0)
          else assocGet st0.1 (0, []) z) ∧
        (∀ hE' j (res : Bool) b,
          khTrieGet4 st'.2.1 hE' j (if res then 1 else 0) b =
            if hE' = khEncodeInt d.h then
              let dh := if res then h1 else h0
              let len0 := if res then len_t0 else len_f0
              if inWinFn win (d.h + dh) then
                match blockIdx bPrev c res d.objs j b with
                | some k => some (len0 + k)
                | none => khTrieGet4 st0.2.1 hE' j (if res then 1 else 0) b
              else khTrieGet4 st0.2.1 hE' j (if res then 1 else 0) b
            else khTrieGet4 st0.2.1 hE' j (if res then 1 else 0) b) := by
      intro d hd st0
      have h_nh_ne : d.h + h0 ≠ d.h + h1 := by omega
      let prefObjs (res : Bool) (dq : ℤ) (r : ℕ) : List (KhMatching × ℤ) :=
        (List.range r).flatMap (fun j =>
          let pq := d.objs.getD j ([], 0)
          let sm := khSmoothCrossing bPrev pq.1 c res
          (List.range (1 <<< sm.loops.length)).map (fun b =>
            (sm.mNew, pq.2 + dq + 2 * (khPopcount b : ℤ) - (sm.loops.length : ℤ))))
      have h_idx_loop : ∀ (r : ℕ), r ≤ d.objs.length →
          let st_r := (List.range r).foldl (fun (nM, iT, mT) idx =>
            let (M, q) := d.objs.getD idx ([], 0)
            let mid := mIdxOf M
            let mT' := khTrieSet2 mT (khEncodeInt d.h) idx (some mid)
            [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
              let nh := d.h + dh
              let inWin := match win with
                | none => true
                | some (lo, hi) => khIntLe lo nh && khIntLe nh hi
              if !inWin then (nM2, iT2, mT2)
              else
                let sm := getSm mid res
                let lCnt := sm.loops.length
                let resKey := if res then 1 else 0
                (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
                  let pop := khPopcount bits
                  let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
                  let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
                  let nidx := curLen
                  let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
                    nM3.filter (fun p => !khIntEq p.1 nh)
                  let iT4 := khTrieSet4 iT3 (khEncodeInt d.h) idx resKey bits (some nidx)
                  (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT')) st0
          let len_f0 := (assocGet st0.1 (0, []) (d.h + h0)).1
          let rev_f0 := (assocGet st0.1 (0, []) (d.h + h0)).2
          let len_t0 := (assocGet st0.1 (0, []) (d.h + h1)).1
          let rev_t0 := (assocGet st0.1 (0, []) (d.h + h1)).2
          (∀ hE' j, khTrieGet2 st_r.2.2 hE' j =
            if hE' = khEncodeInt d.h ∧ j < r then
              some (mIdxOf (d.objs.getD j ([], 0)).1)
            else khTrieGet2 st0.2.2 hE' j) ∧
          (∀ z : ℤ, assocGet st_r.1 (0, []) z =
            if z = d.h + h0 then
              if inWinFn win (d.h + h0) then
                (len_f0 + blockOffset bPrev c false d.objs r,
                 (prefObjs false q0 r).reverse ++ rev_f0)
              else (len_f0, rev_f0)
            else if z = d.h + h1 then
              if inWinFn win (d.h + h1) then
                (len_t0 + blockOffset bPrev c true d.objs r,
                 (prefObjs true q1 r).reverse ++ rev_t0)
              else (len_t0, rev_t0)
            else assocGet st0.1 (0, []) z) ∧
          (∀ hE' j (res : Bool) b,
            khTrieGet4 st_r.2.1 hE' j (if res then 1 else 0) b =
              if hE' = khEncodeInt d.h ∧ j < r then
                let dh := if res then h1 else h0
                let len0 := if res then len_t0 else len_f0
                let lCnt := (khSmoothCrossing bPrev (d.objs.getD j ([], 0)).1 c res).loops.length
                if inWinFn win (d.h + dh) && b < 1 <<< lCnt then
                  some (len0 + blockOffset bPrev c res d.objs j + b)
                else khTrieGet4 st0.2.1 hE' j (if res then 1 else 0) b
              else khTrieGet4 st0.2.1 hE' j (if res then 1 else 0) b) := by
        intro r
        induction r with
        | zero =>
            intro _
            dsimp only
            simp only [List.range_zero, List.foldl_nil]
            refine ⟨fun hE' j => by simp, fun z => ?_, fun hE' j res b => by simp⟩
            by_cases hz0 : z = d.h + h0
            · subst hz0
              rw [if_pos rfl]
              cases inWinFn win (d.h + h0) <;> simp [blockOffset, prefObjs]
            · rw [if_neg hz0]
              by_cases hz1 : z = d.h + h1
              · subst hz1
                rw [if_pos rfl]
                cases inWinFn win (d.h + h1) <;> simp [blockOffset, prefObjs]
              · rw [if_neg hz1]
        | succ r ih =>
            intro hr_le
            have hr_lt : r < d.objs.length := by omega
            obtain ⟨ih_mT, ih_nM, ih_iT⟩ := ih (by omega)
            dsimp only at ih_mT ih_nM ih_iT ⊢
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rcases hstr : (List.range r).foldl _ st0 with ⟨nMr, iTr, mTr⟩
            rw [hstr] at ih_mT ih_nM ih_iT
            dsimp only at ih_mT ih_nM ih_iT
            rcases hpq : d.objs.getD r ([], 0) with ⟨M, q⟩
            have hM_in : M ∈ allMatchings := by
              have hmem := h_getD_mem d.objs ([], 0) r hr_lt
              rw [hpq] at hmem
              exact h_am_mem d hd (M, q) hmem
            have hmIdx := h_mIdxOf M hM_in
            have hSmF : getSm (mIdxOf M) false = khSmoothCrossing bPrev M c false := by
              rw [h_getSm (mIdxOf M) hmIdx.1 false, hmIdx.2]
            have hSmT : getSm (mIdxOf M) true = khSmoothCrossing bPrev M c true := by
              rw [h_getSm (mIdxOf M) hmIdx.1 true, hmIdx.2]
            
            dsimp only
            simp only [List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte]
            let mT' := khTrieSet2 mTr (khEncodeInt d.h) r (some (mIdxOf M))
            let stAfterF : ObjSt :=
              if !(inWinFn win (d.h + h0)) then (nMr, iTr, mT')
              else (List.range (1 <<< (getSm (mIdxOf M) false).loops.length)).foldl
                (bitsStep (khEncodeInt d.h) r 0 (d.h + h0) (getSm (mIdxOf M) false).mNew q q0
                  (getSm (mIdxOf M) false).loops.length) (nMr, iTr, mT')
            let stAfterT : ObjSt :=
              if !(inWinFn win (d.h + h1)) then stAfterF
              else (List.range (1 <<< (getSm (mIdxOf M) true).loops.length)).foldl
                (bitsStep (khEncodeInt d.h) r 1 (d.h + h1) (getSm (mIdxOf M) true).mNew q q1
                  (getSm (mIdxOf M) true).loops.length) stAfterF
            have h_fold2_eq :
                (match stAfterF with
                 | (nM2, iT2, mT2) =>
                   if (!(inWinFn win (d.h + h1))) = true then (nM2, iT2, mT2)
                   else (List.range (1 <<< (getSm (mIdxOf M) true).loops.length)).foldl
                     (bitsStep (khEncodeInt d.h) r 1 (d.h + h1) (getSm (mIdxOf M) true).mNew q q1
                       (getSm (mIdxOf M) true).loops.length) (nM2, iT2, mT2)) = stAfterT := rfl
            rw [h_fold2_eq]
            have hF_mT : stAfterF.2.2 = mT' := by
              dsimp only [stAfterF]
              cases inWinFn win (d.h + h0)
              · rfl
              · exact (h_bits_eval _ _ _ _ _ _ _ _ _ _).1
            have hT_mT : stAfterT.2.2 = mT' := by
              dsimp only [stAfterT]
              cases inWinFn win (d.h + h1)
              · exact hF_mT
              · exact ((h_bits_eval _ _ _ _ _ _ _ _ _ _).1).trans hF_mT
            have hF_nM : ∀ z : ℤ, assocGet stAfterF.1 (0, []) z =
                if z = d.h + h0 then
                  if inWinFn win (d.h + h0) then
                    ((assocGet st0.1 (0, []) (d.h + h0)).1 + blockOffset bPrev c false d.objs (r + 1),
                     (prefObjs false q0 (r + 1)).reverse ++ (assocGet st0.1 (0, []) (d.h + h0)).2)
                  else assocGet st0.1 (0, []) (d.h + h0)
                else assocGet nMr (0, []) z := by
              intro z
              dsimp only [stAfterF]
              cases hinF : inWinFn win (d.h + h0)
              · simp only [Bool.not_false, ↓reduceIte]
                by_cases hz0 : z = d.h + h0
                · subst hz0
                  rw [if_pos rfl, ih_nM (d.h + h0), if_pos rfl]
                  simp [hinF]
                · rw [if_neg hz0]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [(h_bits_eval _ _ _ _ _ _ _ _ _ _).2.1 z]
                by_cases hz0 : z = d.h + h0
                · subst hz0
                  simp only [↓reduceIte]
                  have hnMr0 := ih_nM (d.h + h0)
                  rw [if_pos rfl, hinF, if_pos rfl] at hnMr0
                  rw [hnMr0, hSmF]
                  dsimp only [blockOffset, prefObjs]
                  simp only [List.range_succ, List.map_append, List.map_singleton,
                    List.sum_append, List.sum_singleton, hpq, List.flatMap_append,
                    List.flatMap_singleton, List.reverse_append, Nat.add_assoc, List.append_assoc]
                · simp only [hz0, ↓reduceIte]
            have hT_nM : ∀ z : ℤ, assocGet stAfterT.1 (0, []) z =
                if z = d.h + h0 then
                  if inWinFn win (d.h + h0) then
                    ((assocGet st0.1 (0, []) (d.h + h0)).1 + blockOffset bPrev c false d.objs (r + 1),
                     (prefObjs false q0 (r + 1)).reverse ++ (assocGet st0.1 (0, []) (d.h + h0)).2)
                  else assocGet st0.1 (0, []) (d.h + h0)
                else if z = d.h + h1 then
                  if inWinFn win (d.h + h1) then
                    ((assocGet st0.1 (0, []) (d.h + h1)).1 + blockOffset bPrev c true d.objs (r + 1),
                     (prefObjs true q1 (r + 1)).reverse ++ (assocGet st0.1 (0, []) (d.h + h1)).2)
                  else assocGet st0.1 (0, []) (d.h + h1)
                else assocGet st0.1 (0, []) z := by
              intro z
              dsimp only [stAfterT]
              cases hinT : inWinFn win (d.h + h1)
              · simp only [Bool.not_false, ↓reduceIte, hF_nM z]
                by_cases hz0 : z = d.h + h0
                · simp [hz0]
                · simp only [hz0, hinT, Bool.false_eq_true, ↓reduceIte, ih_nM z]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [(h_bits_eval _ _ _ _ _ _ _ _ _ _).2.1 z]
                by_cases hz1 : z = d.h + h1
                · subst hz1
                  have hne0 : d.h + h1 ≠ d.h + h0 := h_nh_ne.symm
                  simp only [hne0, ↓reduceIte]
                  have hF1 := hF_nM (d.h + h1)
                  rw [if_neg hne0, ih_nM (d.h + h1), if_neg hne0, if_pos rfl, hinT, if_pos rfl] at hF1
                  rw [hF1, hSmT]
                  dsimp only [blockOffset, prefObjs]
                  simp only [List.range_succ, List.map_append, List.map_singleton,
                    List.sum_append, List.sum_singleton, hpq, List.flatMap_append,
                    List.flatMap_singleton, List.reverse_append, Nat.add_assoc, List.append_assoc]
                · simp only [hz1, ↓reduceIte, hF_nM z]
                  by_cases hz0 : z = d.h + h0
                  · simp [hz0]
                  · simp only [hz0, ↓reduceIte, ih_nM z, hz1]
            refine ⟨?_, hT_nM, ?_⟩
            · intro hE' j
              rw [hT_mT]
              dsimp only [mT']
              rw [hTrieGetSet2]
              by_cases hjr : hE' = khEncodeInt d.h ∧ j = r
              · rw [if_pos hjr, hjr.1, hjr.2, hpq]
                simp
              · rw [if_neg hjr, ih_mT]
                by_cases hjlt : hE' = khEncodeInt d.h ∧ j < r
                · rcases hjlt with ⟨rfl, hj⟩
                  simp [hj, Nat.lt_succ_of_lt hj]
                · have hnot1 : ¬(hE' = khEncodeInt d.h ∧ j < r + 1) := by
                    rintro ⟨rfl, hj1⟩
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hj | rfl
                    · exact hjlt ⟨rfl, hj⟩
                    · exact hjr ⟨rfl, rfl⟩
                  rw [if_neg hjlt, if_neg hnot1]
            · intro hE' j res b
              have hF_iT : khTrieGet4 stAfterF.2.1 hE' j (if res then 1 else 0) b =
                  if hE' = khEncodeInt d.h ∧ j = r ∧ res = false then
                    let lCnt := (khSmoothCrossing bPrev M c false).loops.length
                    if inWinFn win (d.h + h0) && b < 1 <<< lCnt then
                      some ((assocGet st0.1 (0, []) (d.h + h0)).1 + blockOffset bPrev c false d.objs r + b)
                    else khTrieGet4 iTr hE' j (if res then 1 else 0) b
                  else khTrieGet4 iTr hE' j (if res then 1 else 0) b := by
                dsimp only [stAfterF]
                cases hinF : inWinFn win (d.h + h0)
                · simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> rfl
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
                  rw [(h_bits_eval _ _ _ _ _ _ _ _ _ _).2.2 hE' j (if res then 1 else 0) b]
                  have hnMr0 := ih_nM (d.h + h0)
                  rw [if_pos rfl, hinF, if_pos rfl] at hnMr0
                  rw [hnMr0, hSmF]
                  dsimp only
                  by_cases hcond : hE' = khEncodeInt d.h ∧ j = r ∧ res = false
                  · rcases hcond with ⟨rfl, rfl, rfl⟩
                    simp
                  · have hnot4 : ¬(hE' = khEncodeInt d.h ∧ j = r ∧
                        (if res then 1 else 0) = 0 ∧
                        b < 1 <<< (khSmoothCrossing bPrev M c false).loops.length) := by
                      rintro ⟨rfl, rfl, hrk, _⟩
                      cases res
                      · exact hcond ⟨rfl, rfl, rfl⟩
                      · simp at hrk
                    rw [if_neg hnot4, if_neg hcond]
              dsimp only [stAfterT]
              cases hinT : inWinFn win (d.h + h1)
              · simp only [Bool.not_false, ↓reduceIte]
                rw [hF_iT, ih_iT]
                by_cases hjr : hE' = khEncodeInt d.h ∧ j = r
                · rw [hjr.1, hjr.2, hpq]
                  have hnot_lt : ¬(r < r) := Nat.lt_irrefl r
                  cases res
                  · simp [hnot_lt]
                  · simp [hinT, hnot_lt]
                · by_cases hjlt : hE' = khEncodeInt d.h ∧ j < r
                  · rcases hjlt with ⟨rfl, hj⟩
                    have hne_r : j ≠ r := by omega
                    simp [hj, Nat.lt_succ_of_lt hj, hne_r]
                  · have hnot1 : ¬(hE' = khEncodeInt d.h ∧ j < r + 1) := by
                      rintro ⟨rfl, hj1⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hj | rfl
                      · exact hjlt ⟨rfl, hj⟩
                      · exact hjr ⟨rfl, rfl⟩
                    have hnotF : ¬(hE' = khEncodeInt d.h ∧ j = r ∧ res = false) :=
                      fun hc => hjr ⟨hc.1, hc.2.1⟩
                    rw [if_neg hnotF, if_neg hjlt, if_neg hnot1]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [(h_bits_eval _ _ _ _ _ _ _ _ _ _).2.2 hE' j (if res then 1 else 0) b]
                have hF1 := hF_nM (d.h + h1)
                have hne0 : d.h + h1 ≠ d.h + h0 := h_nh_ne.symm
                rw [if_neg hne0, ih_nM (d.h + h1), if_neg hne0, if_pos rfl, hinT, if_pos rfl] at hF1
                rw [hF1, hSmT]
                dsimp only
                rw [hF_iT, ih_iT]
                by_cases hjr : hE' = khEncodeInt d.h ∧ j = r
                · rw [hjr.1, hjr.2, hpq]
                  have hnot_lt : ¬(r < r) := Nat.lt_irrefl r
                  cases res
                  · simp [hnot_lt]
                  · simp [hinT, hnot_lt]
                · have hnotT : ¬(hE' = khEncodeInt d.h ∧ j = r ∧
                      (if res then 1 else 0) = 1 ∧
                      b < 1 <<< (khSmoothCrossing bPrev M c true).loops.length) :=
                    fun hc => hjr ⟨hc.1, hc.2.1⟩
                  have hnotF : ¬(hE' = khEncodeInt d.h ∧ j = r ∧ res = false) :=
                    fun hc => hjr ⟨hc.1, hc.2.1⟩
                  rw [if_neg hnotT, if_neg hnotF]
                  by_cases hjlt : hE' = khEncodeInt d.h ∧ j < r
                  · rcases hjlt with ⟨rfl, hj⟩
                    simp [hj, Nat.lt_succ_of_lt hj]
                  · have hnot1 : ¬(hE' = khEncodeInt d.h ∧ j < r + 1) := by
                      rintro ⟨rfl, hj1⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hj | rfl
                      · exact hjlt ⟨rfl, hj⟩
                      · exact hjr ⟨rfl, rfl⟩
                    rw [if_neg hjlt, if_neg hnot1]
      
      rcases st0 with ⟨nMap0, iTr0, mTr0⟩
      obtain ⟨h1_mT, h2_nM, h3_iT⟩ := h_idx_loop d.objs.length (le_refl _)
      have h_pref_eq : ∀ res dq, prefObjs res dq d.objs.length = stepBlockObjs bPrev c res dq d.objs :=
        fun _ _ => rfl
      have h_off_eq : ∀ res dq, blockOffset bPrev c res d.objs d.objs.length =
          (stepBlockObjs bPrev c res dq d.objs).length :=
        fun res dq => (h_pref_len d.objs res dq d.objs.length).symm
      refine ⟨h1_mT, fun z => ?_, fun hE' j res b => ?_⟩
      · rw [h2_nM z, h_off_eq false q0, h_off_eq true q1, h_pref_eq false q0, h_pref_eq true q1]
      · rw [h3_iT hE' j res b]
        by_cases hhE : hE' = khEncodeInt d.h
        · subst hhE
          dsimp only [blockIdx]
          by_cases hj_lt : j < d.objs.length
          · have hblt_j : Nat.blt j d.objs.length = true := Nat.blt_eq.mpr hj_lt
            simp only [hj_lt, and_self, ↓reduceIte, hblt_j]
            cases hin : inWinFn win (d.h + if res then h1 else h0)
            · simp
            · simp only [Bool.true_and, ↓reduceIte]
              by_cases hb_lt : b < 1 <<< (khSmoothCrossing bPrev (d.objs.getD j ([], 0)).1 c res).loops.length
              · have hblt_b : Nat.blt b (1 <<< (khSmoothCrossing bPrev (d.objs.getD j ([], 0)).1 c res).loops.length) = true :=
                  Nat.blt_eq.mpr hb_lt
                simp only [hb_lt, hblt_b, decide_true, Bool.and_self, ↓reduceIte, Nat.add_assoc]
              · have hblt_b : Nat.blt b (1 <<< (khSmoothCrossing bPrev (d.objs.getD j ([], 0)).1 c res).loops.length) = false := by
                  rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; exact hb_lt
                simp only [hb_lt, hblt_b, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · have hblt_j : Nat.blt j d.objs.length = false := by
              rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; exact hj_lt
            simp [hj_lt, hblt_j]
        · simp [hhE]

    
    let objBuildOut : ObjSt := T.degs.foldl degStepObj ([], .empty, .empty)
    let newObjsRevMap := objBuildOut.1
    let idxTrie := objBuildOut.2.1
    let objMidTrie := objBuildOut.2.2
    let oList (nh : ℤ) : List (KhMatching × ℤ) :=
      ((newObjsRevMap.find? (fun p => khIntEq p.1 nh)).map (fun p => p.2.2.reverse)).getD []

    have h_oList_eq : ∀ nh : ℤ, oList nh = (assocGet newObjsRevMap (0, []) nh).2.reverse := by
      intro nh
      dsimp only [oList, assocGet]
      cases newObjsRevMap.find? (fun p => khIntEq p.1 nh) <;> rfl

    have h_oList_eval : ∀ nh : ℤ, oList nh = stepObjsAt T c win nh := by
      intro nh
      rw [h_oList_eq nh]
      have hk_lt : nh - h1 < nh - h0 := by omega
      let F1 (objs : List (KhMatching × ℤ)) (_ : List ((ℕ × ℕ) × KhCobLinComb))
          (rev : List (KhMatching × ℤ)) : List (KhMatching × ℤ) :=
        if inWinFn win nh then (stepBlockObjs bPrev c true q1 objs).reverse ++ rev else rev
      let F2 (objs : List (KhMatching × ℤ)) (_ : List ((ℕ × ℕ) × KhCobLinComb))
          (rev : List (KhMatching × ℤ)) : List (KhMatching × ℤ) :=
        if inWinFn win nh then (stepBlockObjs bPrev c false q0 objs).reverse ++ rev else rev
      have h_ev := h_eval2 (fun _ : ObjSt => True)
        (fun st : ObjSt => (assocGet st.1 (0, []) nh).2)
        degStepObj (nh - h1) (nh - h0) F1 F2 hk_lt
        (fun v => by dsimp [F1, stepBlockObjs]; split_ifs <;> rfl)
        (fun v => by dsimp [F2, stepBlockObjs]; split_ifs <;> rfl)
        T.degs ([], .empty, .empty) hpwT trivial (fun _ _ _ _ => trivial)
        (fun d hd s _ hne1 hne2 => by
          rw [(h_degStepObj_eval d hd s).2.1 nh,
              if_neg (by omega : nh ≠ d.h + h0), if_neg (by omega : nh ≠ d.h + h1)])
        (fun d hd s _ heq1 => by
          rw [(h_degStepObj_eval d hd s).2.1 nh,
              if_neg (by omega : nh ≠ d.h + h0), if_pos (by omega : nh = d.h + h1)]
          dsimp only [F1]
          have hnh_eq : d.h + h1 = nh := by omega
          rw [hnh_eq]
          cases inWinFn win nh <;> rfl)
        (fun d hd s _ heq2 => by
          rw [(h_degStepObj_eval d hd s).2.1 nh, if_pos (by omega : nh = d.h + h0)]
          dsimp only [F2]
          have hnh_eq : d.h + h0 = nh := by omega
          rw [hnh_eq]
          cases inWinFn win nh <;> rfl)
      change (assocGet objBuildOut.1 (0, []) nh).2.reverse = _
      rw [h_ev]
      change (F2 (khGetObjs T (nh - h0)) (khGetDiff T (nh - h0))
        (F1 (khGetObjs T (nh - h1)) (khGetDiff T (nh - h1)) [])).reverse = _
      dsimp only [F1, F2, stepObjsAt]
      cases inWinFn win nh
      · rfl
      · simp only [↓reduceIte, List.append_nil, List.reverse_append, List.reverse_reverse]
        rfl

    let findNewIdx (h : ℤ) (idx : ℕ) (res : Bool) (bits : ℕ) : Option ℕ :=
      khTrieGet4 idxTrie (khEncodeInt h) idx (if res then 1 else 0) bits

    have h_findNewIdx_true : ∀ (h : ℤ) (idx bits : ℕ),
        findNewIdx h idx true bits =
          if inWinFn win (h + h1) then blockIdx bPrev c true (khGetObjs T h) idx bits else none := by
      intro h idx bits
      let nh := h + h1
      have hk_lt : h < h + 1 := by omega
      let F1 (objs : List (KhMatching × ℤ)) (_ : List ((ℕ × ℕ) × KhCobLinComb))
          (pr : ℕ × Option ℕ) : ℕ × Option ℕ :=
        if inWinFn win nh then
          (pr.1 + (stepBlockObjs bPrev c true q1 objs).length,
           match blockIdx bPrev c true objs idx bits with
           | some k => some (pr.1 + k)
           | none => pr.2)
        else pr
      let F2 (objs : List (KhMatching × ℤ)) (_ : List ((ℕ × ℕ) × KhCobLinComb))
          (pr : ℕ × Option ℕ) : ℕ × Option ℕ :=
        if inWinFn win nh then
          (pr.1 + (stepBlockObjs bPrev c false q0 objs).length, pr.2)
        else pr
      have h_ev := h_eval2 (fun _ : ObjSt => True)
        (fun st : ObjSt => ((assocGet st.1 (0, []) nh).1,
          khTrieGet4 st.2.1 (khEncodeInt h) idx 1 bits))
        degStepObj h (h + 1) F1 F2 hk_lt
        (fun pr => by dsimp [F1, stepBlockObjs, blockIdx]; split_ifs <;> simp)
        (fun pr => by dsimp [F2, stepBlockObjs]; split_ifs <;> simp)
        T.degs ([], .empty, .empty) hpwT trivial (fun _ _ _ _ => trivial)
        (fun d hd s _ hne1 hne2 => by
          have hd_eval := h_degStepObj_eval d hd s
          have hE_ne : khEncodeInt h ≠ khEncodeInt d.h := fun he => hne1 (hEncInj he).symm
          ext1
          · rw [hd_eval.2.1 nh, if_neg (by omega : nh ≠ d.h + h0), if_neg (by omega : nh ≠ d.h + h1)]
          · have h4 := hd_eval.2.2 (khEncodeInt h) idx true bits
            simp only [↓reduceIte] at h4
            dsimp only
            rw [h4, if_neg hE_ne])
        (fun d hd s _ heq1 => by
          have hd_eval := h_degStepObj_eval d hd s
          subst heq1
          ext1
          · rw [hd_eval.2.1 nh, if_neg (by omega : nh ≠ d.h + h0), if_pos rfl]
            dsimp only [F1]
            cases inWinFn win nh <;> rfl
          · have h4 := hd_eval.2.2 (khEncodeInt d.h) idx true bits
            simp only [↓reduceIte] at h4
            dsimp only
            rw [h4]
            dsimp only [F1, nh]
            cases inWinFn win (d.h + h1) <;> rfl)
        (fun d hd s _ heq2 => by
          have hd_eval := h_degStepObj_eval d hd s
          have hE_ne : khEncodeInt h ≠ khEncodeInt d.h :=
            fun he => (by omega : h ≠ d.h) (hEncInj he)
          have hnh_eq : d.h + h0 = nh := by omega
          ext1
          · rw [hd_eval.2.1 nh, if_pos hnh_eq.symm, hnh_eq]
            dsimp only [F2]
            cases inWinFn win nh <;> rfl
          · have h4 := hd_eval.2.2 (khEncodeInt h) idx true bits
            simp only [↓reduceIte] at h4
            dsimp only
            rw [h4, if_neg hE_ne]
            dsimp only [F2]
            cases inWinFn win nh <;> rfl)
      have h_snd := congrArg Prod.snd h_ev
      dsimp only at h_snd
      change khTrieGet4 (T.degs.foldl degStepObj ([], .empty, .empty)).2.1 (khEncodeInt h) idx 1 bits = _
      rw [h_snd]
      change (F2 (khGetObjs T (h + 1)) (khGetDiff T (h + 1))
        (F1 (khGetObjs T h) (khGetDiff T h) (0, none))).2 = _
      dsimp only [F1, F2, nh]
      cases inWinFn win (h + h1)
      · rfl
      · cases blockIdx bPrev c true (khGetObjs T h) idx bits <;> simp

    have h_findNewIdx_false : ∀ (h : ℤ) (idx bits : ℕ),
        findNewIdx h idx false bits =
          if inWinFn win (h + h0) then
            (blockIdx bPrev c false (khGetObjs T h) idx bits).map
              ((stepBlockObjs bPrev c true q1 (khGetObjs T (h - 1))).length + ·)
          else none := by
      intro h idx bits
      let nh := h + h0
      have hk_lt : h - 1 < h := by omega
      let F1 (objs : List (KhMatching × ℤ)) (_ : List ((ℕ × ℕ) × KhCobLinComb))
          (pr : ℕ × Option ℕ) : ℕ × Option ℕ :=
        if inWinFn win nh then
          (pr.1 + (stepBlockObjs bPrev c true q1 objs).length, pr.2)
        else pr
      let F2 (objs : List (KhMatching × ℤ)) (_ : List ((ℕ × ℕ) × KhCobLinComb))
          (pr : ℕ × Option ℕ) : ℕ × Option ℕ :=
        if inWinFn win nh then
          (pr.1 + (stepBlockObjs bPrev c false q0 objs).length,
           match blockIdx bPrev c false objs idx bits with
           | some k => some (pr.1 + k)
           | none => pr.2)
        else pr
      have h_ev := h_eval2 (fun _ : ObjSt => True)
        (fun st : ObjSt => ((assocGet st.1 (0, []) nh).1,
          khTrieGet4 st.2.1 (khEncodeInt h) idx 0 bits))
        degStepObj (h - 1) h F1 F2 hk_lt
        (fun pr => by dsimp [F1, stepBlockObjs]; split_ifs <;> simp)
        (fun pr => by dsimp [F2, stepBlockObjs, blockIdx]; split_ifs <;> simp)
        T.degs ([], .empty, .empty) hpwT trivial (fun _ _ _ _ => trivial)
        (fun d hd s _ hne1 hne2 => by
          have hd_eval := h_degStepObj_eval d hd s
          have hE_ne : khEncodeInt h ≠ khEncodeInt d.h := fun he => hne2 (hEncInj he).symm
          ext1
          · rw [hd_eval.2.1 nh, if_neg (by omega : nh ≠ d.h + h0), if_neg (by omega : nh ≠ d.h + h1)]
          · have h4 := hd_eval.2.2 (khEncodeInt h) idx false bits
            simp only [Bool.false_eq_true, ↓reduceIte] at h4
            dsimp only
            rw [h4, if_neg hE_ne])
        (fun d hd s _ heq1 => by
          have hd_eval := h_degStepObj_eval d hd s
          have hE_ne : khEncodeInt h ≠ khEncodeInt d.h :=
            fun he => (by omega : h ≠ d.h) (hEncInj he)
          have hnh_eq : d.h + h1 = nh := by omega
          ext1
          · rw [hd_eval.2.1 nh, if_neg (by omega : nh ≠ d.h + h0), if_pos hnh_eq.symm, hnh_eq]
            dsimp only [F1]
            cases inWinFn win nh <;> rfl
          · have h4 := hd_eval.2.2 (khEncodeInt h) idx false bits
            simp only [Bool.false_eq_true, ↓reduceIte] at h4
            dsimp only
            rw [h4, if_neg hE_ne]
            dsimp only [F1]
            cases inWinFn win nh <;> rfl)
        (fun d hd s _ heq2 => by
          have hd_eval := h_degStepObj_eval d hd s
          subst heq2
          ext1
          · rw [hd_eval.2.1 nh, if_pos rfl]
            dsimp only [F2]
            cases inWinFn win nh <;> rfl
          · have h4 := hd_eval.2.2 (khEncodeInt d.h) idx false bits
            simp only [Bool.false_eq_true, ↓reduceIte] at h4
            dsimp only
            rw [h4]
            dsimp only [F2, nh]
            cases inWinFn win (d.h + h0) <;> rfl)
      have h_snd := congrArg Prod.snd h_ev
      dsimp only at h_snd
      change khTrieGet4 (T.degs.foldl degStepObj ([], .empty, .empty)).2.1 (khEncodeInt h) idx 0 bits = _
      rw [h_snd]
      change (F2 (khGetObjs T h) (khGetDiff T h)
        (F1 (khGetObjs T (h - 1)) (khGetDiff T (h - 1)) (0, none))).2 = _
      dsimp only [F1, F2, nh]
      cases inWinFn win (h + h0)
      · rfl
      · cases blockIdx bPrev c false (khGetObjs T h) idx bits <;> simp

    let getObjMid (h : ℤ) (idx : ℕ) : ℕ :=
      (khTrieGet2 objMidTrie (khEncodeInt h) idx).getD 0

    have h_getObjMid : ∀ (h : ℤ) (idx : ℕ),
        idx < (khGetObjs T h).length →
        allMatchings.getD (getObjMid h idx) [] = ((khGetObjs T h).getD idx ([], 0)).1 ∧
        ∀ res : Bool, getSm (getObjMid h idx) res =
          khSmoothCrossing bPrev ((khGetObjs T h).getD idx ([], 0)).1 c res := by
      intro h idx hidx
      let F2 (objs : List (KhMatching × ℤ)) (_ : List ((ℕ × ℕ) × KhCobLinComb))
          (opt : Option ℕ) : Option ℕ :=
        if idx < objs.length then some (mIdxOf (objs.getD idx ([], 0)).1) else opt
      have h_ev := h_eval2 (fun _ : ObjSt => True)
        (fun st : ObjSt => khTrieGet2 st.2.2 (khEncodeInt h) idx)
        degStepObj (h - 1) h (fun _ _ v => v) F2 (by omega)
        (fun _ => rfl) (fun v => by simp [F2])
        T.degs ([], .empty, .empty) hpwT trivial (fun _ _ _ _ => trivial)
        (fun d hd s _ _ hne2 => by
          have hE_ne : khEncodeInt h ≠ khEncodeInt d.h := fun he => hne2 (hEncInj he).symm
          rw [(h_degStepObj_eval d hd s).1 (khEncodeInt h) idx, if_neg (fun hc => hE_ne hc.1)])
        (fun d hd s _ heq1 => by
          have hE_ne : khEncodeInt h ≠ khEncodeInt d.h :=
            fun he => (by omega : h ≠ d.h) (hEncInj he)
          rw [(h_degStepObj_eval d hd s).1 (khEncodeInt h) idx, if_neg (fun hc => hE_ne hc.1)])
        (fun d hd s _ heq2 => by
          subst heq2
          rw [(h_degStepObj_eval d hd s).1 (khEncodeInt d.h) idx]
          dsimp only [F2]
          by_cases hlt : idx < d.objs.length <;> simp [hlt])
      have h_mid_eq : getObjMid h idx = mIdxOf ((khGetObjs T h).getD idx ([], 0)).1 := by
        dsimp only [getObjMid, objMidTrie]
        rw [h_ev]
        change (F2 (khGetObjs T h) (khGetDiff T h) none).getD 0 = _
        simp [F2, hidx]
      have hM_in : ((khGetObjs T h).getD idx ([], 0)).1 ∈ allMatchings := by
        unfold khGetObjs at hidx ⊢
        cases hf : T.degs.find? (fun d => khIntEq d.h h) with
        | none => simp [hf] at hidx
        | some d =>
            simp only [hf] at hidx ⊢
            exact h_am_mem d (List.mem_of_find?_eq_some hf) _ (h_getD_mem d.objs ([], 0) idx hidx)
      obtain ⟨h_lt, h_getD⟩ := h_mIdxOf _ hM_in
      rw [h_mid_eq]
      exact ⟨h_getD, fun res => by rw [h_getSm _ h_lt res, h_getD]⟩

    
    let addSingleEdge (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
        (nh : ℤ) (ns nt outMask : ℕ) (val : KhFrac) :
        List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) :=
      if khFracIsZero val then acc
      else
        let dTrie := (acc.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD .empty
        let rTrie := (khTrieGet dTrie ns).getD .empty
        let cTrie := (khTrieGet rTrie nt).getD .empty
        let cur := (khTrieGet cTrie outMask).getD khFracZero
        let nv := khFracAdd cur val
        let cTrie' := if khFracIsZero nv then khTrieSet cTrie outMask none else khTrieSet cTrie outMask (some nv)
        let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
        let dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
        (nh, dTrie') :: acc.filter (fun p => !khIntEq p.1 nh)

    have h_assoc_addSingleEdge : ∀ acc nh_step ns nt outM val nh0,
        assocGet (addSingleEdge acc nh_step ns nt outM val) .empty nh0 =
          if nh0 = nh_step then addEdgeTrie (assocGet acc .empty nh0) ns nt outM val
          else assocGet acc .empty nh0 := by
      intro acc nh_step ns nt outM val nh0
      dsimp only [addSingleEdge, addEdgeTrie]
      cases khFracIsZero val
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change assocGet (assocUpdate acc nh_step _) .empty nh0 = _
        rw [h_assoc_get_upd]
        by_cases h01 : nh0 = nh_step
        · subst h01
          rw [if_pos rfl]
        · rw [if_neg h01, if_neg h01]
      · simp only [↓reduceIte]
        by_cases h01 : nh0 = nh_step
        · rw [if_pos h01]
        · rw [if_neg h01]

    have h_quads_ne : ∀ (nh_step nh0 : ℤ) (o0 o1 : ℕ → Option ℕ) (scale : ℕ → KhFrac)
        (qds : List (ℕ × ℕ × ℕ × ℕ)) (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))),
        nh0 ≠ nh_step →
        assocGet (qds.foldl (fun accQ (b0, b1, outM, wt) =>
          match o0 b0, o1 b1 with
          | some ns, some nt => addSingleEdge accQ nh_step ns nt outM (scale wt)
          | _, _ => accQ) acc) .empty nh0 = assocGet acc .empty nh0 := by
      intro nh_step nh0 o0 o1 scale qds
      induction qds with
      | nil => intro acc _; rfl
      | cons qd rest ih =>
          intro acc hne
          rcases qd with ⟨b0, b1, outM, wt⟩
          simp only [List.foldl_cons]
          rw [ih _ hne]
          cases o0 b0 with
          | none => rfl
          | some ns =>
              cases o1 b1 with
              | none => rfl
              | some nt =>
                  rw [h_assoc_addSingleEdge, if_neg hne]

    have h_quads_eq : ∀ (nh0 : ℤ) (o0 o1 : ℕ → Option ℕ) (scale : ℕ → KhFrac)
        (qds : List (ℕ × ℕ × ℕ × ℕ)) (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))),
        assocGet (qds.foldl (fun accQ (b0, b1, outM, wt) =>
          match o0 b0, o1 b1 with
          | some ns, some nt => addSingleEdge accQ nh0 ns nt outM (scale wt)
          | _, _ => accQ) acc) .empty nh0 =
        qds.foldl (fun tr (b0, b1, outM, wt) =>
          match o0 b0, o1 b1 with
          | some ns, some nt => addEdgeTrie tr ns nt outM (scale wt)
          | _, _ => tr) (assocGet acc .empty nh0) := by
      intro nh0 o0 o1 scale qds
      induction qds with
      | nil => intro acc; rfl
      | cons qd rest ih =>
          intro acc
          rcases qd with ⟨b0, b1, outM, wt⟩
          simp only [List.foldl_cons]
          rw [ih]
          congr 1
          cases o0 b0 with
          | none => rfl
          | some ns =>
              cases o1 b1 with
              | none => rfl
              | some nt =>
                  rw [h_assoc_addSingleEdge, if_pos rfl]

    let Diff1St := List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)))))
    let HdCacheInv (st : Diff1St) : Prop :=
      ∀ mid0 mid1 rk mF qds,
        khTrieGet4 st.2 mid0 mid1 rk mF = some qds →
        ∀ res : Bool, rk = (if res then 1 else 0) →
          let M0 := allMatchings.getD mid0 []
          let M1 := allMatchings.getD mid1 []
          let sm0 := getSm mid0 res
          let sm1 := getSm mid1 res
          qds = khHorizDeloopAllBits bPrev (khCyclesOfMatchings M0 M1)
            (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 mF res res

    let degStepDiff1 (st : Diff1St) (d : KhTangleDeg) : Diff1St :=
      let (acc, hdCache) := st
      let h := d.h
      d.diff.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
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
            (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) (acc, hdCache)

    have h_lc_step1 : ∀ (h dh nh0 : ℤ) (sIdx tIdx mid0 mid1 : ℕ) (res : Bool)
        (items : KhCobLinComb) (st3 : Diff1St),
        HdCacheInv st3 →
        let M0 := allMatchings.getD mid0 []
        let M1 := allMatchings.getD mid1 []
        let sm0 := getSm mid0 res
        let sm1 := getSm mid1 res
        let stOut := items.foldl (fun (acc4, hdC4) (mF, coeff) =>
          let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 (if res then 1 else 0) mF with
            | some qds => (qds, hdC4)
            | none =>
                let c01 := khCyclesOfMatchings M0 M1
                let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
                (qds, khTrieSet4 hdC4 mid0 mid1 (if res then 1 else 0) mF (some qds))
          let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
            | some ns, some nt =>
                addSingleEdge accQ (h + dh) ns nt outM (khFracMul coeff (true, wt, 1))
            | _, _ => accQ) acc4
          (acc5, hdC5)) st3
        HdCacheInv stOut ∧
        (nh0 ≠ h + dh → assocGet stOut.1 .empty nh0 = assocGet st3.1 .empty nh0) ∧
        (nh0 = h + dh → assocGet stOut.1 .empty nh0 =
          items.foldl (fun tr (mF, coeff) =>
            let quads := khHorizDeloopAllBits bPrev (khCyclesOfMatchings M0 M1)
              (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 mF res res
            quads.foldl (fun accQ (b0, b1, outM, wt) =>
              match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
              | some ns, some nt =>
                  addEdgeTrie accQ ns nt outM (khFracMul coeff (true, wt, 1))
              | _, _ => accQ) tr) (assocGet st3.1 .empty nh0)) := by
      intro h dh nh0 sIdx tIdx mid0 mid1 res items
      induction items with
      | nil =>
          intro st3 hInv3
          exact ⟨hInv3, fun _ => rfl, fun _ => rfl⟩
      | cons mc rest ih =>
          intro st3 hInv3
          rcases st3 with ⟨acc4, hdC4⟩
          rcases mc with ⟨mF, coeff⟩
          let M0 := allMatchings.getD mid0 []
          let M1 := allMatchings.getD mid1 []
          let sm0 := getSm mid0 res
          let sm1 := getSm mid1 res
          let qds_true := khHorizDeloopAllBits bPrev (khCyclesOfMatchings M0 M1)
            (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 mF res res
          have h_cache_step :
              let pr := match khTrieGet4 hdC4 mid0 mid1 (if res then 1 else 0) mF with
                | some qds => (qds, hdC4)
                | none => (qds_true, khTrieSet4 hdC4 mid0 mid1 (if res then 1 else 0) mF (some qds_true))
              pr.1 = qds_true ∧ HdCacheInv (acc4, pr.2) := by
            cases hget : khTrieGet4 hdC4 mid0 mid1 (if res then 1 else 0) mF with
            | some qds =>
                dsimp only
                exact ⟨hInv3 mid0 mid1 _ mF qds hget res rfl, hInv3⟩
            | none =>
                dsimp only
                refine ⟨rfl, ?_⟩
                intro m0' m1' rk' mF' qds' hg' res' hrk'
                dsimp only at hg'
                rw [hTrieGetSet4] at hg'
                by_cases hm : m0' = mid0 ∧ m1' = mid1 ∧ rk' = (if res then 1 else 0) ∧ mF' = mF
                · rw [if_pos hm] at hg'
                  injection hg' with hg'
                  rcases hm with ⟨rfl, rfl, hrk_eq, rfl⟩
                  have hres_eq : res' = res := by
                    cases res' <;> cases res <;> simp at hrk' hrk_eq ⊢ <;> omega
                  subst hres_eq hg'
                  rfl
                · rw [if_neg hm] at hg'
                  exact hInv3 m0' m1' rk' mF' qds' hg' res' hrk'
          dsimp only at h_cache_step ⊢
          let mcStep1 (st : Diff1St) (mc0 : ℕ × KhFrac) : Diff1St :=
            let (a4, c4) := st
            let (mF0, cf0) := mc0
            let (qds, c5) := match khTrieGet4 c4 mid0 mid1 (if res then 1 else 0) mF0 with
              | some qds => (qds, c4)
              | none =>
                  let c01 := khCyclesOfMatchings M0 M1
                  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                  let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF0 res res
                  (qds, khTrieSet4 c4 mid0 mid1 (if res then 1 else 0) mF0 (some qds))
            let a5 := qds.foldl (fun accQ (b0, b1, outM, wt) =>
              match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
              | some ns, some nt =>
                  addSingleEdge accQ (h + dh) ns nt outM (khFracMul cf0 (true, wt, 1))
              | _, _ => accQ) a4
            (a5, c5)
          change HdCacheInv (((mF, coeff) :: rest).foldl mcStep1 (acc4, hdC4)) ∧
            (nh0 ≠ h + dh → assocGet (((mF, coeff) :: rest).foldl mcStep1 (acc4, hdC4)).1 .empty nh0 = _) ∧
            (nh0 = h + dh → assocGet (((mF, coeff) :: rest).foldl mcStep1 (acc4, hdC4)).1 .empty nh0 = _)
          rcases hpr : (match khTrieGet4 hdC4 mid0 mid1 (if res then 1 else 0) mF with
            | some qds => (qds, hdC4)
            | none => (qds_true, khTrieSet4 hdC4 mid0 mid1 (if res then 1 else 0) mF (some qds_true))) with
            ⟨quads, hdC5⟩
          rw [hpr] at h_cache_step
          obtain ⟨hquads_eq, hInv5⟩ := h_cache_step
          subst hquads_eq
          let acc5 := qds_true.foldl (fun accQ (b0, b1, outM, wt) =>
            match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
            | some ns, some nt =>
                addSingleEdge accQ (h + dh) ns nt outM (khFracMul coeff (true, wt, 1))
            | _, _ => accQ) acc4
          have h_mcStep_eq : mcStep1 (acc4, hdC4) (mF, coeff) = (acc5, hdC5) := by
            dsimp only [mcStep1]
            change (let (qds, c5) := match khTrieGet4 hdC4 mid0 mid1 (if res then 1 else 0) mF with
              | some qds => (qds, hdC4)
              | none => (qds_true, khTrieSet4 hdC4 mid0 mid1 (if res then 1 else 0) mF (some qds_true))
              (qds.foldl _ acc4, c5)) = (acc5, hdC5)
            rw [hpr]
          have hInv5' : HdCacheInv (acc5, hdC5) := hInv5
          obtain ⟨ih_inv, ih_ne, ih_eq⟩ := ih (acc5, hdC5) hInv5'
          dsimp only at ih_inv ih_ne ih_eq
          rw [List.foldl_cons, h_mcStep_eq]
          refine ⟨ih_inv, fun hne => ?_, fun heq => ?_⟩
          · rw [ih_ne hne]
            exact h_quads_ne (h + dh) nh0
              (findNewIdx h sIdx res) (findNewIdx (h + 1) tIdx res)
              (fun wt => khFracMul coeff (true, wt, 1)) qds_true acc4 hne
          · rw [List.foldl_cons, ih_eq heq]
            dsimp only [acc5, qds_true]
            congr 1
            subst heq
            exact h_quads_eq (h + dh)
              (findNewIdx h sIdx res) (findNewIdx (h + 1) tIdx res)
              (fun wt => khFracMul coeff (true, wt, 1)) _ acc4

    have h_degStepDiff1_eval : ∀ (nh0 : ℤ), ∀ d ∈ T.degs, ∀ (st0 : Diff1St),
        HdCacheInv st0 →
        let st' := degStepDiff1 st0 d
        let in0 := inWinFn win nh0
        let in1 := inWinFn win (nh0 + 1)
        let o_am1 := khGetObjs T (nh0 - h1)
        let o_a := khGetObjs T (nh0 - h0)
        let o_ap1 := khGetObjs T (nh0 - h0 + 1)
        let len_true_0 := (stepBlockObjs bPrev c true q1 o_am1).length
        let len_true_1 := (stepBlockObjs bPrev c true q1 o_a).length
        HdCacheInv st' ∧
        (d.h ≠ nh0 - h1 → d.h ≠ nh0 - h0 →
          assocGet st'.1 .empty nh0 = assocGet st0.1 .empty nh0) ∧
        (d.h = nh0 - h1 →
          assocGet st'.1 .empty nh0 =
            d.diff.foldl (fun acc ((sIdx, tIdx), lc) =>
              let M0 := (o_am1.getD sIdx ([], 0)).1
              let M1 := (o_a.getD tIdx ([], 0)).1
              let sm0 := khSmoothCrossing bPrev M0 c true
              let sm1 := khSmoothCrossing bPrev M1 c true
              let c01 := khCyclesOfMatchings M0 M1
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              lc.foldl (fun acc2 (mF, coeff) =>
                let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF true true
                quads.foldl (fun accQ (b0, b1, outM, wt) =>
                  match (if in0 then blockIdx bPrev c true o_am1 sIdx b0 else none),
                        (if in1 then blockIdx bPrev c true o_a tIdx b1 else none) with
                  | some ns, some nt =>
                      addEdgeTrie accQ ns nt outM (khFracMul coeff (true, wt, 1))
                  | _, _ => accQ) acc2) acc) (assocGet st0.1 .empty nh0)) ∧
        (d.h = nh0 - h0 →
          assocGet st'.1 .empty nh0 =
            d.diff.foldl (fun acc ((sIdx, tIdx), lc) =>
              let M0 := (o_a.getD sIdx ([], 0)).1
              let M1 := (o_ap1.getD tIdx ([], 0)).1
              let sm0 := khSmoothCrossing bPrev M0 c false
              let sm1 := khSmoothCrossing bPrev M1 c false
              let c01 := khCyclesOfMatchings M0 M1
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              lc.foldl (fun acc2 (mF, coeff) =>
                let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF false false
                quads.foldl (fun accQ (b0, b1, outM, wt) =>
                  match (if in0 then blockIdx bPrev c false o_a sIdx b0 else none),
                        (if in1 then blockIdx bPrev c false o_ap1 tIdx b1 else none) with
                  | some k0, some k1 =>
                      addEdgeTrie accQ (len_true_0 + k0) (len_true_1 + k1) outM
                        (khFracMul coeff (true, wt, 1))
                  | _, _ => accQ) acc2) acc) (assocGet st0.1 .empty nh0)) := by
      intro nh0 d hd
      have hd_diff_eq : khGetDiff T d.h = d.diff := (h_pw_mem_get T.degs d hpwT hd).2
      have h_edges_loop : ∀ (es : List ((ℕ × ℕ) × KhCobLinComb)),
          (∀ e ∈ es, e ∈ khGetDiff T d.h) →
          ∀ (st0 : Diff1St), HdCacheInv st0 →
          let st' := es.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
            let mid0 := getObjMid d.h sIdx
            let mid1 := getObjMid (d.h + 1) tIdx
            let M0 := allMatchings.getD mid0 []
            let M1 := allMatchings.getD mid1 []
            [(false, h0), (true, h1)].foldl (fun (acc3, hdC3) (res, dh) =>
              let nh_s := d.h + dh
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
                  match findNewIdx d.h sIdx res b0, findNewIdx (d.h + 1) tIdx res b1 with
                  | some ns, some nt =>
                      addSingleEdge accQ nh_s ns nt outM (khFracMul coeff (true, wt, 1))
                  | _, _ => accQ) acc4
                (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) st0
          let in0 := inWinFn win nh0
          let in1 := inWinFn win (nh0 + 1)
          let o_am1 := khGetObjs T (nh0 - h1)
          let o_a := khGetObjs T (nh0 - h0)
          let o_ap1 := khGetObjs T (nh0 - h0 + 1)
          let len_true_0 := (stepBlockObjs bPrev c true q1 o_am1).length
          let len_true_1 := (stepBlockObjs bPrev c true q1 o_a).length
          HdCacheInv st' ∧
          (d.h ≠ nh0 - h1 → d.h ≠ nh0 - h0 →
            assocGet st'.1 .empty nh0 = assocGet st0.1 .empty nh0) ∧
          (d.h = nh0 - h1 →
            assocGet st'.1 .empty nh0 =
              es.foldl (fun acc ((sIdx, tIdx), lc) =>
                let M0 := (o_am1.getD sIdx ([], 0)).1
                let M1 := (o_a.getD tIdx ([], 0)).1
                let sm0 := khSmoothCrossing bPrev M0 c true
                let sm1 := khSmoothCrossing bPrev M1 c true
                let c01 := khCyclesOfMatchings M0 M1
                let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                lc.foldl (fun acc2 (mF, coeff) =>
                  let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF true true
                  quads.foldl (fun accQ (b0, b1, outM, wt) =>
                    match (if in0 then blockIdx bPrev c true o_am1 sIdx b0 else none),
                          (if in1 then blockIdx bPrev c true o_a tIdx b1 else none) with
                    | some ns, some nt =>
                        addEdgeTrie accQ ns nt outM (khFracMul coeff (true, wt, 1))
                    | _, _ => accQ) acc2) acc) (assocGet st0.1 .empty nh0)) ∧
          (d.h = nh0 - h0 →
            assocGet st'.1 .empty nh0 =
              es.foldl (fun acc ((sIdx, tIdx), lc) =>
                let M0 := (o_a.getD sIdx ([], 0)).1
                let M1 := (o_ap1.getD tIdx ([], 0)).1
                let sm0 := khSmoothCrossing bPrev M0 c false
                let sm1 := khSmoothCrossing bPrev M1 c false
                let c01 := khCyclesOfMatchings M0 M1
                let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                lc.foldl (fun acc2 (mF, coeff) =>
                  let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF false false
                  quads.foldl (fun accQ (b0, b1, outM, wt) =>
                    match (if in0 then blockIdx bPrev c false o_a sIdx b0 else none),
                          (if in1 then blockIdx bPrev c false o_ap1 tIdx b1 else none) with
                    | some k0, some k1 =>
                        addEdgeTrie accQ (len_true_0 + k0) (len_true_1 + k1) outM
                          (khFracMul coeff (true, wt, 1))
                    | _, _ => accQ) acc2) acc) (assocGet st0.1 .empty nh0)) := by
        intro es
        induction es with
        | nil =>
            intro _ st0 hInv0
            exact ⟨hInv0, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
        | cons e rest ih =>
            intro hsub st0 hInv0
            rcases e with ⟨⟨sIdx, tIdx⟩, lc⟩
            rcases st0 with ⟨acc2, hdC2⟩
            have he_mem : ((sIdx, tIdx), lc) ∈ khGetDiff T d.h := hsub _ List.mem_cons_self
            obtain ⟨hs_lt, ht_lt⟩ := hedgeT d.h _ he_mem
            obtain ⟨hM0_eq, hSm0_eq⟩ := h_getObjMid d.h sIdx hs_lt
            obtain ⟨hM1_eq, hSm1_eq⟩ := h_getObjMid (d.h + 1) tIdx ht_lt
            have hStepF := h_lc_step1 d.h h0 nh0 sIdx tIdx (getObjMid d.h sIdx)
              (getObjMid (d.h + 1) tIdx) false lc (acc2, hdC2) hInv0
            let stF := lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
              let mid0 := getObjMid d.h sIdx
              let mid1 := getObjMid (d.h + 1) tIdx
              let M0 := allMatchings.getD mid0 []
              let M1 := allMatchings.getD mid1 []
              let sm0 := getSm mid0 false
              let sm1 := getSm mid1 false
              let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 0 mF with
                | some qds => (qds, hdC4)
                | none =>
                    let c01 := khCyclesOfMatchings M0 M1
                    let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                    let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF false false
                    (qds, khTrieSet4 hdC4 mid0 mid1 0 mF (some qds))
              let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
                match findNewIdx d.h sIdx false b0, findNewIdx (d.h + 1) tIdx false b1 with
                | some ns, some nt =>
                    addSingleEdge accQ (d.h + h0) ns nt outM (khFracMul coeff (true, wt, 1))
                | _, _ => accQ) acc4
              (acc5, hdC5)) (acc2, hdC2)
            have hStepT := h_lc_step1 d.h h1 nh0 sIdx tIdx (getObjMid d.h sIdx)
              (getObjMid (d.h + 1) tIdx) true lc stF hStepF.1
            let stT := lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
              let mid0 := getObjMid d.h sIdx
              let mid1 := getObjMid (d.h + 1) tIdx
              let M0 := allMatchings.getD mid0 []
              let M1 := allMatchings.getD mid1 []
              let sm0 := getSm mid0 true
              let sm1 := getSm mid1 true
              let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 1 mF with
                | some qds => (qds, hdC4)
                | none =>
                    let c01 := khCyclesOfMatchings M0 M1
                    let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                    let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF true true
                    (qds, khTrieSet4 hdC4 mid0 mid1 1 mF (some qds))
              let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
                match findNewIdx d.h sIdx true b0, findNewIdx (d.h + 1) tIdx true b1 with
                | some ns, some nt =>
                    addSingleEdge accQ (d.h + h1) ns nt outM (khFracMul coeff (true, wt, 1))
                | _, _ => accQ) acc4
              (acc5, hdC5)) stF
            obtain ⟨ih_inv, ih_ne, ih_eq1, ih_eq0⟩ :=
              ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) stT hStepT.1
            have hStepF_ne : nh0 ≠ d.h + h0 → assocGet stF.1 .empty nh0 = assocGet acc2 .empty nh0 :=
              hStepF.2.1
            have hStepF_eq : nh0 = d.h + h0 → assocGet stF.1 .empty nh0 = _ := hStepF.2.2
            have hStepT_ne : nh0 ≠ d.h + h1 → assocGet stT.1 .empty nh0 = assocGet stF.1 .empty nh0 :=
              hStepT.2.1
            have hStepT_eq : nh0 = d.h + h1 → assocGet stT.1 .empty nh0 = _ := hStepT.2.2
            dsimp only at ih_inv ih_ne ih_eq1 ih_eq0 ⊢
            rw [List.foldl_cons]
            refine ⟨ih_inv, fun hne1 hne0 => ?_, fun heq1 => ?_, fun heq0 => ?_⟩
            · change assocGet (rest.foldl _ stT).1 .empty nh0 = _
              rw [ih_ne hne1 hne0,
                  hStepT_ne (by omega : nh0 ≠ d.h + h1),
                  hStepF_ne (by omega : nh0 ≠ d.h + h0)]
            · rw [List.foldl_cons]
              change assocGet (rest.foldl _ stT).1 .empty nh0 = _
              rw [ih_eq1 heq1,
                  hStepT_eq (by omega : nh0 = d.h + h1),
                  hStepF_ne (by omega : nh0 ≠ d.h + h0)]
              congr 1
              rw [hM0_eq, hM1_eq, hSm0_eq true, hSm1_eq true]
              have hd1 : d.h + 1 = nh0 - h0 := by omega
              rw [hd1, heq1]
              congr 1
              funext tr mc
              rcases mc with ⟨mF, coeff⟩
              dsimp only
              congr 1
              funext accQ qd
              rcases qd with ⟨b0, b1, outM, wt⟩
              dsimp only
              rw [h_findNewIdx_true (nh0 - h1) sIdx b0, h_findNewIdx_true (nh0 - h0) tIdx b1]
              have ha0 : nh0 - h1 + h1 = nh0 := by omega
              have ha1 : nh0 - h0 + h1 = nh0 + 1 := by omega
              rw [ha0, ha1]
            · rw [List.foldl_cons]
              change assocGet (rest.foldl _ stT).1 .empty nh0 = _
              rw [ih_eq0 heq0,
                  hStepT_ne (by omega : nh0 ≠ d.h + h1),
                  hStepF_eq (by omega : nh0 = d.h + h0)]
              congr 1
              rw [hM0_eq, hM1_eq, hSm0_eq false, hSm1_eq false]
              rw [heq0]
              congr 1
              funext tr mc
              rcases mc with ⟨mF, coeff⟩
              dsimp only
              congr 1
              funext accQ qd
              rcases qd with ⟨b0, b1, outM, wt⟩
              dsimp only
              rw [h_findNewIdx_false (nh0 - h0) sIdx b0, h_findNewIdx_false (nh0 - h0 + 1) tIdx b1]
              have ha0 : nh0 - h0 + h0 = nh0 := by omega
              have ha1 : nh0 - h0 + 1 + h0 = nh0 + 1 := by omega
              have hm0 : nh0 - h0 - 1 = nh0 - h1 := by omega
              have hm1 : nh0 - h0 + 1 - 1 = nh0 - h0 := by omega
              rw [ha0, ha1, hm0, hm1]
              cases inWinFn win nh0 <;> cases inWinFn win (nh0 + 1) <;>
                cases blockIdx bPrev c false (khGetObjs T (nh0 - h0)) sIdx b0 <;>
                cases blockIdx bPrev c false (khGetObjs T (nh0 - h0 + 1)) tIdx b1 <;> rfl
      intro st0 hInv0
      rcases st0 with ⟨acc, hdCache⟩
      exact h_edges_loop d.diff (fun e he => hd_diff_eq ▸ he) (acc, hdCache) hInv0

    let diff1Out : Diff1St := T.degs.foldl degStepDiff1 ([], .empty)

    let Diff2St := List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))
    let SadCacheInv (st : Diff2St) : Prop :=
      ∀ mid qds, khTrieGet st.2 mid = some qds →
        let M := allMatchings.getD mid []
        let sm0 := getSm mid false
        let sm1 := getSm mid true
        qds = khHorizDeloopAllBits bPrev (khCyclesOfMatchings M M)
          (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 0 false true

    let degStepDiff2 (st : Diff2St) (d : KhTangleDeg) : Diff2St :=
      let (acc, sadCache) := st
      let h := d.h
      let nh0 := h + h0
      let sgn : KhFrac := if khIntEven h then khFracOne else khFracNegOne
      (List.range d.objs.length).foldl (fun (acc2, sC2) idx =>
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
        (acc3, sC3)) (acc, sadCache)

    have h_degStepDiff2_eval : ∀ (nh0 : ℤ), ∀ d ∈ T.degs, ∀ (st0 : Diff2St),
        SadCacheInv st0 →
        let st' := degStepDiff2 st0 d
        let in0 := inWinFn win nh0
        let in1 := inWinFn win (nh0 + 1)
        let o_am1 := khGetObjs T (nh0 - h1)
        let o_a := khGetObjs T (nh0 - h0)
        let len_true_0 := (stepBlockObjs bPrev c true q1 o_am1).length
        let sgn : KhFrac := if khIntEven (nh0 - h0) then khFracOne else khFracNegOne
        SadCacheInv st' ∧
        (d.h ≠ nh0 - h0 → assocGet st'.1 .empty nh0 = assocGet st0.1 .empty nh0) ∧
        (d.h = nh0 - h0 → assocGet st'.1 .empty nh0 =
          (List.range d.objs.length).foldl (fun acc idx =>
            let M := (o_a.getD idx ([], 0)).1
            let sm0 := khSmoothCrossing bPrev M c false
            let sm1 := khSmoothCrossing bPrev M c true
            let c01 := khCyclesOfMatchings M M
            let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
            let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
            quads.foldl (fun accQ (b0, b1, outM, wt) =>
              match (if in0 then blockIdx bPrev c false o_a idx b0 else none),
                    (if in1 then blockIdx bPrev c true o_a idx b1 else none) with
              | some k0, some nt =>
                  addEdgeTrie accQ (len_true_0 + k0) nt outM (khFracMul sgn (true, wt, 1))
              | _, _ => accQ) acc) (assocGet st0.1 .empty nh0)) := by
      intro nh0 d hd
      have hd_objs_eq : khGetObjs T d.h = d.objs := (h_pw_mem_get T.degs d hpwT hd).1
      have h_idx_loop2 : ∀ (is : List ℕ),
          (∀ idx ∈ is, idx < d.objs.length) →
          ∀ (st0 : Diff2St), SadCacheInv st0 →
          let st' := is.foldl (fun (acc2, sC2) idx =>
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
                  addSingleEdge accQ (d.h + h0) ns nt outM
                    (khFracMul (if khIntEven d.h then khFracOne else khFracNegOne) (true, wt, 1))
              | _, _ => accQ) acc2
            (acc3, sC3)) st0
          let in0 := inWinFn win nh0
          let in1 := inWinFn win (nh0 + 1)
          let o_am1 := khGetObjs T (nh0 - h1)
          let o_a := khGetObjs T (nh0 - h0)
          let len_true_0 := (stepBlockObjs bPrev c true q1 o_am1).length
          let sgn : KhFrac := if khIntEven (nh0 - h0) then khFracOne else khFracNegOne
          SadCacheInv st' ∧
          (d.h ≠ nh0 - h0 → assocGet st'.1 .empty nh0 = assocGet st0.1 .empty nh0) ∧
          (d.h = nh0 - h0 → assocGet st'.1 .empty nh0 =
            is.foldl (fun acc idx =>
              let M := (o_a.getD idx ([], 0)).1
              let sm0 := khSmoothCrossing bPrev M c false
              let sm1 := khSmoothCrossing bPrev M c true
              let c01 := khCyclesOfMatchings M M
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
              quads.foldl (fun accQ (b0, b1, outM, wt) =>
                match (if in0 then blockIdx bPrev c false o_a idx b0 else none),
                      (if in1 then blockIdx bPrev c true o_a idx b1 else none) with
                | some k0, some nt =>
                    addEdgeTrie accQ (len_true_0 + k0) nt outM (khFracMul sgn (true, wt, 1))
                | _, _ => accQ) acc) (assocGet st0.1 .empty nh0)) := by
        intro is
        induction is with
        | nil =>
            intro _ st0 hInv0
            exact ⟨hInv0, fun _ => rfl, fun _ => rfl⟩
        | cons idx rest ih =>
            intro hsub st0 hInv0
            rcases st0 with ⟨acc2, sC2⟩
            have hidx_lt : idx < (khGetObjs T d.h).length := by
              rw [hd_objs_eq]; exact hsub idx List.mem_cons_self
            obtain ⟨hM_eq, hSm_eq⟩ := h_getObjMid d.h idx hidx_lt
            let mid := getObjMid d.h idx
            let M := allMatchings.getD mid []
            let sm0 := getSm mid false
            let sm1 := getSm mid true
            let qds_true := khHorizDeloopAllBits bPrev (khCyclesOfMatchings M M)
              (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 0 false true
            have h_cache_step :
                let pr := match khTrieGet sC2 mid with
                  | some qds => (qds, sC2)
                  | none => (qds_true, khTrieSet sC2 mid (some qds_true))
                pr.1 = qds_true ∧ SadCacheInv (acc2, pr.2) := by
              cases hget : khTrieGet sC2 mid with
              | some qds =>
                  dsimp only
                  exact ⟨hInv0 mid qds hget, hInv0⟩
              | none =>
                  dsimp only
                  refine ⟨rfl, ?_⟩
                  intro mid' qds' hg'
                  dsimp only at hg'
                  rw [hTrieGetSet] at hg'
                  by_cases hm : mid' = mid
                  · rw [if_pos hm] at hg'
                    injection hg' with hg'
                    subst hm hg'
                    rfl
                  · rw [if_neg hm] at hg'
                    exact hInv0 mid' qds' hg'
            dsimp only at h_cache_step ⊢
            let idxStep2 (st : Diff2St) (i : ℕ) : Diff2St :=
              let (a2, s2) := st
              let md := getObjMid d.h i
              let (qds, s3) := match khTrieGet s2 md with
                | some qds => (qds, s2)
                | none =>
                    let M0 := allMatchings.getD md []
                    let sm0' := getSm md false
                    let sm1' := getSm md true
                    let c01 := khCyclesOfMatchings M0 M0
                    let cOut := khCyclesOfMatchings sm0'.mNew sm1'.mNew
                    let qds := khHorizDeloopAllBits bPrev c01 cOut sm0' sm1' 0 false true
                    (qds, khTrieSet s2 md (some qds))
              let a3 := qds.foldl (fun accQ (b0, b1, outM, wt) =>
                match findNewIdx d.h i false b0, findNewIdx d.h i true b1 with
                | some ns, some nt =>
                    addSingleEdge accQ (d.h + h0) ns nt outM
                      (khFracMul (if khIntEven d.h then khFracOne else khFracNegOne) (true, wt, 1))
                | _, _ => accQ) a2
              (a3, s3)
            change SadCacheInv ((idx :: rest).foldl idxStep2 (acc2, sC2)) ∧
              (d.h ≠ nh0 - h0 → assocGet ((idx :: rest).foldl idxStep2 (acc2, sC2)).1 .empty nh0 = _) ∧
              (d.h = nh0 - h0 → assocGet ((idx :: rest).foldl idxStep2 (acc2, sC2)).1 .empty nh0 = _)
            rcases hpr : (match khTrieGet sC2 mid with
              | some qds => (qds, sC2)
              | none => (qds_true, khTrieSet sC2 mid (some qds_true))) with ⟨quads, sC3⟩
            rw [hpr] at h_cache_step
            obtain ⟨hq_eq, hInv3⟩ := h_cache_step
            subst hq_eq
            let acc3 := qds_true.foldl (fun accQ (b0, b1, outM, wt) =>
              match findNewIdx d.h idx false b0, findNewIdx d.h idx true b1 with
              | some ns, some nt =>
                  addSingleEdge accQ (d.h + h0) ns nt outM
                    (khFracMul (if khIntEven d.h then khFracOne else khFracNegOne) (true, wt, 1))
              | _, _ => accQ) acc2
            have h_step2_eq : idxStep2 (acc2, sC2) idx = (acc3, sC3) := by
              dsimp only [idxStep2]
              change (let (qds, s3) := match khTrieGet sC2 mid with
                | some qds => (qds, sC2)
                | none => (qds_true, khTrieSet sC2 mid (some qds_true))
                (qds.foldl _ acc2, s3)) = (acc3, sC3)
              rw [hpr]
            have hInv3' : SadCacheInv (acc3, sC3) := hInv3
            obtain ⟨ih_inv, ih_ne, ih_eq⟩ :=
              ih (fun j hj => hsub j (List.mem_cons_of_mem idx hj)) (acc3, sC3) hInv3'
            dsimp only at ih_inv ih_ne ih_eq
            rw [List.foldl_cons, h_step2_eq]
            refine ⟨ih_inv, fun hne => ?_, fun heq => ?_⟩
            · rw [ih_ne hne]
              exact h_quads_ne (d.h + h0) nh0
                (findNewIdx d.h idx false) (findNewIdx d.h idx true)
                (fun wt => khFracMul (if khIntEven d.h then khFracOne else khFracNegOne) (true, wt, 1))
                qds_true acc2 (by omega)
            · rw [List.foldl_cons, ih_eq heq]
              congr 1
              have hnh_eq : d.h + h0 = nh0 := by omega
              have h_acc3_eq : assocGet acc3 .empty nh0 =
                  qds_true.foldl (fun tr (b0, b1, outM, wt) =>
                    match findNewIdx d.h idx false b0, findNewIdx d.h idx true b1 with
                    | some ns, some nt =>
                        addEdgeTrie tr ns nt outM
                          (khFracMul (if khIntEven d.h then khFracOne else khFracNegOne) (true, wt, 1))
                    | _, _ => tr) (assocGet acc2 .empty nh0) := by
                change assocGet (qds_true.foldl (fun accQ (b0, b1, outM, wt) =>
                  match findNewIdx d.h idx false b0, findNewIdx d.h idx true b1 with
                  | some ns, some nt =>
                      addSingleEdge accQ (d.h + h0) ns nt outM
                        (khFracMul (if khIntEven d.h then khFracOne else khFracNegOne) (true, wt, 1))
                  | _, _ => accQ) acc2) .empty nh0 = _
                rw [hnh_eq]
                exact h_quads_eq nh0
                  (findNewIdx d.h idx false) (findNewIdx d.h idx true)
                  (fun wt => khFracMul (if khIntEven d.h then khFracOne else khFracNegOne) (true, wt, 1))
                  qds_true acc2
              rw [h_acc3_eq]
              dsimp only [qds_true, M, sm0, sm1, mid]
              rw [hM_eq, hSm_eq false, hSm_eq true, heq]
              congr 1
              funext accQ qd
              rcases qd with ⟨b0, b1, outM, wt⟩
              dsimp only
              rw [h_findNewIdx_false (nh0 - h0) idx b0, h_findNewIdx_true (nh0 - h0) idx b1]
              have ha0 : nh0 - h0 + h0 = nh0 := by omega
              have ha1 : nh0 - h0 + h1 = nh0 + 1 := by omega
              have hm0 : nh0 - h0 - 1 = nh0 - h1 := by omega
              rw [ha0, ha1, hm0]
              cases inWinFn win nh0 <;> cases inWinFn win (nh0 + 1) <;>
                cases blockIdx bPrev c false (khGetObjs T (nh0 - h0)) idx b0 <;>
                cases blockIdx bPrev c true (khGetObjs T (nh0 - h0)) idx b1 <;> rfl
      intro st0 hInv0
      rcases st0 with ⟨acc, sadCache⟩
      exact h_idx_loop2 (List.range d.objs.length)
        (fun idx hmem => List.mem_range.mp hmem) (acc, sadCache) hInv0

    let diff2Out : Diff2St := T.degs.foldl degStepDiff2 (diff1Out.1, .empty)
    let diffAcc2 := diff2Out.1
    let dList (nh : ℤ) : List ((ℕ × ℕ) × KhCobLinComb) :=
      let dTrie := assocGet diffAcc2 .empty nh
      (khTrieToList dTrie).flatMap (fun (ns, rTrie) =>
        (khTrieToList rTrie).filterMap (fun (nt, cTrie) =>
          let lc := khTrieToList cTrie
          if lc.isEmpty then none else some ((ns, nt), lc)))
    let collectHs : List ℤ := (newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst).foldl
      (fun hs z => if hs.any (khIntEq z) then hs else hs ++ [z]) []
    let sortedDegs := collectHs.foldl (fun degs nh => khSetDeg degs nh (oList nh) (dList nh)) []
    let U_loc : KhTangleComplex := { frontier := bNew, degs := sortedDegs }
    have hU_eq : khAttachUnreducedStep T c win = U_loc := by
      unfold khAttachUnreducedStep
      dsimp only [isPos]
      rw [h_hq_tup]
      rfl
    rw [hU_eq]
    have h_collect_mem : ∀ z : ℤ,
        z ∈ collectHs ↔ z ∈ newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst := by
      intro z
      rw [h_dedup_hs _ [] z]
      simp
    have h_fold_res := h_fold_setDeg bNew oList dList collectHs []
    have h_get_o : ∀ a : ℤ, khGetObjs U_loc a = oList a := by
      intro a
      rw [h_fold_res.2.2.2.1 a]
      split_ifs with ha
      · rfl
      · have ha_not : a ∉ newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst :=
          fun hm => ha ((h_collect_mem a).mpr hm)
        have hnone : newObjsRevMap.find? (fun p => khIntEq p.1 a) = none := by
          apply List.find?_eq_none.mpr
          intro p hp
          cases heq : khIntEq p.1 a
          · decide
          · have hp1 : p.1 = a := (hIntEq p.1 a).mp heq
            exact absurd (List.mem_append_left _ (hp1 ▸ List.mem_map_of_mem hp)) ha_not
        simp [khGetObjs, oList, hnone]
    have h_get_d : ∀ a : ℤ, khGetDiff U_loc a = dList a := by
      intro a
      rw [h_fold_res.2.2.2.2 a]
      split_ifs with ha
      · rfl
      · have ha_not : a ∉ newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst :=
          fun hm => ha ((h_collect_mem a).mpr hm)
        have hnone : diffAcc2.find? (fun p => khIntEq p.1 a) = none := by
          apply List.find?_eq_none.mpr
          intro p hp
          cases heq : khIntEq p.1 a
          · decide
          · have hp1 : p.1 = a := (hIntEq p.1 a).mp heq
            exact absurd (List.mem_append_right _ (hp1 ▸ List.mem_map_of_mem hp)) ha_not
        have hd_empty : dList a = [] := by
          simp [dList, assocGet, hnone, khTrieToList, khTrieToListAux]
        simp [khGetDiff, hd_empty]

    refine ⟨fun nh => (h_get_o nh).trans (h_oList_eval nh), fun nh0 => ?_⟩
    rw [h_get_d nh0]
    have hk_lt : nh0 - h1 < nh0 - h0 := by omega
    let in0 := inWinFn win nh0
    let in1 := inWinFn win (nh0 + 1)
    let o_am1 := khGetObjs T (nh0 - h1)
    let o_a := khGetObjs T (nh0 - h0)
    let o_ap1 := khGetObjs T (nh0 - h0 + 1)
    let len_true_0 := (stepBlockObjs bPrev c true q1 o_am1).length
    let len_true_1 := (stepBlockObjs bPrev c true q1 o_a).length
    let sgn : KhFrac := if khIntEven (nh0 - h0) then khFracOne else khFracNegOne
    let F1_d1 (_ : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb))
        (tr : KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) :=
      diff.foldl (fun acc ((sIdx, tIdx), lc) =>
        let M0 := (o_am1.getD sIdx ([], 0)).1
        let M1 := (o_a.getD tIdx ([], 0)).1
        let sm0 := khSmoothCrossing bPrev M0 c true
        let sm1 := khSmoothCrossing bPrev M1 c true
        let c01 := khCyclesOfMatchings M0 M1
        let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
        lc.foldl (fun acc2 (mF, coeff) =>
          let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF true true
          quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match (if in0 then blockIdx bPrev c true o_am1 sIdx b0 else none),
                  (if in1 then blockIdx bPrev c true o_a tIdx b1 else none) with
            | some ns, some nt =>
                addEdgeTrie accQ ns nt outM (khFracMul coeff (true, wt, 1))
            | _, _ => accQ) acc2) acc) tr
    let F2_d1 (_ : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb))
        (tr : KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) :=
      diff.foldl (fun acc ((sIdx, tIdx), lc) =>
        let M0 := (o_a.getD sIdx ([], 0)).1
        let M1 := (o_ap1.getD tIdx ([], 0)).1
        let sm0 := khSmoothCrossing bPrev M0 c false
        let sm1 := khSmoothCrossing bPrev M1 c false
        let c01 := khCyclesOfMatchings M0 M1
        let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
        lc.foldl (fun acc2 (mF, coeff) =>
          let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF false false
          quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match (if in0 then blockIdx bPrev c false o_a sIdx b0 else none),
                  (if in1 then blockIdx bPrev c false o_ap1 tIdx b1 else none) with
            | some k0, some k1 =>
                addEdgeTrie accQ (len_true_0 + k0) (len_true_1 + k1) outM
                  (khFracMul coeff (true, wt, 1))
            | _, _ => accQ) acc2) acc) tr
    have h_ev1 := h_eval2 HdCacheInv (fun st : Diff1St => assocGet st.1 .empty nh0)
      degStepDiff1 (nh0 - h1) (nh0 - h0) F1_d1 F2_d1 hk_lt
      (fun _ => rfl) (fun _ => rfl)
      T.degs ([], .empty) hpwT (fun _ _ _ _ _ h => nomatch h)
      (fun d hd s hs => (h_degStepDiff1_eval nh0 d hd s hs).1)
      (fun d hd s hs hne1 hne2 => (h_degStepDiff1_eval nh0 d hd s hs).2.1 hne1 hne2)
      (fun d hd s hs heq1 => (h_degStepDiff1_eval nh0 d hd s hs).2.2.1 heq1)
      (fun d hd s hs heq2 => (h_degStepDiff1_eval nh0 d hd s hs).2.2.2 heq2)
    let F2_d2 (objs : List (KhMatching × ℤ)) (_ : List ((ℕ × ℕ) × KhCobLinComb))
        (tr : KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) :=
      (List.range objs.length).foldl (fun acc idx =>
        let M := (o_a.getD idx ([], 0)).1
        let sm0 := khSmoothCrossing bPrev M c false
        let sm1 := khSmoothCrossing bPrev M c true
        let c01 := khCyclesOfMatchings M M
        let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
        let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
        quads.foldl (fun accQ (b0, b1, outM, wt) =>
          match (if in0 then blockIdx bPrev c false o_a idx b0 else none),
                (if in1 then blockIdx bPrev c true o_a idx b1 else none) with
          | some k0, some nt =>
              addEdgeTrie accQ (len_true_0 + k0) nt outM (khFracMul sgn (true, wt, 1))
          | _, _ => accQ) acc) tr
    have h_ev2 := h_eval2 SadCacheInv (fun st : Diff2St => assocGet st.1 .empty nh0)
      degStepDiff2 (nh0 - h1) (nh0 - h0) (fun _ _ tr => tr) F2_d2 hk_lt
      (fun _ => rfl) (fun _ => rfl)
      T.degs (diff1Out.1, .empty) hpwT (fun _ _ h => nomatch h)
      (fun d hd s hs => (h_degStepDiff2_eval nh0 d hd s hs).1)
      (fun d hd s hs _ hne2 => (h_degStepDiff2_eval nh0 d hd s hs).2.1 hne2)
      (fun d hd s hs heq1 => (h_degStepDiff2_eval nh0 d hd s hs).2.1 (by omega))
      (fun d hd s hs heq2 => (h_degStepDiff2_eval nh0 d hd s hs).2.2 heq2)
    have h_dTrie_eq : assocGet diffAcc2 .empty nh0 =
        F2_d2 (khGetObjs T (nh0 - h0)) (khGetDiff T (nh0 - h0))
          (F2_d1 (khGetObjs T (nh0 - h0)) (khGetDiff T (nh0 - h0))
            (F1_d1 (khGetObjs T (nh0 - h1)) (khGetDiff T (nh0 - h1)) .empty)) := by
      change assocGet diff2Out.1 .empty nh0 = _
      rw [h_ev2]
      dsimp only
      change F2_d2 (khGetObjs T (nh0 - h0)) (khGetDiff T (nh0 - h0))
        (assocGet diff1Out.1 .empty nh0) = _
      rw [h_ev1]
      rfl
    dsimp only [dList]
    rw [h_dTrie_eq]

  
  refine ⟨?_, h_gauss_part⟩
  intro T_trunc T_tilde c A_prev B_prev A_s B_s
  dsimp only
  intro hWf1 hWf2 hFr hA hB hObjs hDiff
  obtain ⟨hWfU, hDegsU⟩ := h_attach_wf T_trunc c A_s B_s
  obtain ⟨hEvalO1, hEvalD1⟩ := h_attach_eval T_trunc c (some (A_s, B_s)) hWf1
  obtain ⟨hEvalO2, hEvalD2⟩ := h_attach_eval T_tilde c none hWf2
  have hFrU : (khAttachUnreducedStep T_trunc c (some (A_s, B_s))).frontier =
      (khAttachUnreducedStep T_tilde c none).frontier := by
    unfold khAttachUnreducedStep
    dsimp only
    rw [hFr]
  refine ⟨hWfU, hFrU, hDegsU, ?_, ?_⟩
  · intro a ha1 ha2
    rw [hEvalO1 a, hEvalO2 a]
    let h0 : ℤ := if c.2.2.2.2 then 0 else -1
    let h1 : ℤ := if c.2.2.2.2 then 1 else 0
    have hb1 : A_prev ≤ a - h1 ∧ a - h1 ≤ B_prev := by
      dsimp [h0, h1] at hA hB ⊢
      cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
    have hb0 : A_prev ≤ a - h0 ∧ a - h0 ≤ B_prev := by
      dsimp [h0, h1] at hA hB ⊢
      cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
    let stepObjsPure (bPrev : List ℕ) (inW : Bool)
        (o_am1 o_a : List (KhMatching × ℤ)) : List (KhMatching × ℤ) :=
      let q0 : ℤ := if c.2.2.2.2 then 1 else -2
      let q1 : ℤ := if c.2.2.2.2 then 2 else -1
      if inW then
        stepBlockObjs bPrev c true q1 o_am1 ++
        stepBlockObjs bPrev c false q0 o_a
      else []
    change stepObjsPure T_trunc.frontier (inWinFn (some (A_s, B_s)) a)
        (khGetObjs T_trunc (a - h1)) (khGetObjs T_trunc (a - h0)) =
      stepObjsPure T_tilde.frontier (inWinFn none a)
        (khGetObjs T_tilde (a - h1)) (khGetObjs T_tilde (a - h0))
    have h_in : inWinFn (some (A_s, B_s)) a = inWinFn none a :=
      (Bool.and_eq_true _ _).mpr ⟨(hIntLe _ _).mpr ha1, (hIntLe _ _).mpr ha2⟩
    rw [hFr, h_in, hObjs (a - h1) hb1.1 hb1.2, hObjs (a - h0) hb0.1 hb0.2]
  · intro a ha1 ha2
    rw [hEvalD1 a, hEvalD2 a]
    let h0 : ℤ := if c.2.2.2.2 then 0 else -1
    let h1 : ℤ := if c.2.2.2.2 then 1 else 0
    have ho_am1 : khGetObjs T_trunc (a - h1) = khGetObjs T_tilde (a - h1) := by
      apply hObjs
      · dsimp [h0, h1] at hA hB ⊢; cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
      · dsimp [h0, h1] at hA hB ⊢; cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
    have ho_a : khGetObjs T_trunc (a - h0) = khGetObjs T_tilde (a - h0) := by
      apply hObjs
      · dsimp [h0, h1] at hA hB ⊢; cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
      · dsimp [h0, h1] at hA hB ⊢; cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
    have ho_ap1 : khGetObjs T_trunc (a - h0 + 1) = khGetObjs T_tilde (a - h0 + 1) := by
      apply hObjs
      · dsimp [h0, h1] at hA hB ⊢; cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
      · dsimp [h0, h1] at hA hB ⊢; cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
    have hd_am1 : khGetDiff T_trunc (a - h1) = khGetDiff T_tilde (a - h1) := by
      apply hDiff
      · dsimp [h0, h1] at hA hB ⊢; cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
      · dsimp [h0, h1] at hA hB ⊢; cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
    have hd_a : khGetDiff T_trunc (a - h0) = khGetDiff T_tilde (a - h0) := by
      apply hDiff
      · dsimp [h0, h1] at hA hB ⊢; cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
      · dsimp [h0, h1] at hA hB ⊢; cases hpos : c.2.2.2.2 <;> simp [hpos] at hA hB ⊢ <;> omega
    let stepDiffPure (bPrev : List ℕ) (in0 in1 : Bool)
        (o_am1 o_a o_ap1 : List (KhMatching × ℤ))
        (diff_am1 diff_a : List ((ℕ × ℕ) × KhCobLinComb)) :
        List ((ℕ × ℕ) × KhCobLinComb) :=
      let q1 : ℤ := if c.2.2.2.2 then 2 else -1
      let len_true_0 := (stepBlockObjs bPrev c true q1 o_am1).length
      let len_true_1 := (stepBlockObjs bPrev c true q1 o_a).length
      let tr1 : KhNatTrie (KhNatTrie (KhNatTrie KhFrac)) :=
        diff_am1.foldl (fun acc ((sIdx, tIdx), lc) =>
          let M0 := (o_am1.getD sIdx ([], 0)).1
          let M1 := (o_a.getD tIdx ([], 0)).1
          let sm0 := khSmoothCrossing bPrev M0 c true
          let sm1 := khSmoothCrossing bPrev M1 c true
          let c01 := khCyclesOfMatchings M0 M1
          let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
          lc.foldl (fun acc2 (mF, coeff) =>
            let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF true true
            quads.foldl (fun accQ (b0, b1, outM, wt) =>
              match (if in0 then blockIdx bPrev c true o_am1 sIdx b0 else none),
                    (if in1 then blockIdx bPrev c true o_a tIdx b1 else none) with
              | some ns, some nt =>
                  addEdgeTrie accQ ns nt outM (khFracMul coeff (true, wt, 1))
              | _, _ => accQ) acc2) acc) .empty
      let tr2 : KhNatTrie (KhNatTrie (KhNatTrie KhFrac)) :=
        diff_a.foldl (fun acc ((sIdx, tIdx), lc) =>
          let M0 := (o_a.getD sIdx ([], 0)).1
          let M1 := (o_ap1.getD tIdx ([], 0)).1
          let sm0 := khSmoothCrossing bPrev M0 c false
          let sm1 := khSmoothCrossing bPrev M1 c false
          let c01 := khCyclesOfMatchings M0 M1
          let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
          lc.foldl (fun acc2 (mF, coeff) =>
            let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF false false
            quads.foldl (fun accQ (b0, b1, outM, wt) =>
              match (if in0 then blockIdx bPrev c false o_a sIdx b0 else none),
                    (if in1 then blockIdx bPrev c false o_ap1 tIdx b1 else none) with
              | some k0, some k1 =>
                  addEdgeTrie accQ (len_true_0 + k0) (len_true_1 + k1) outM
                    (khFracMul coeff (true, wt, 1))
              | _, _ => accQ) acc2) acc) tr1
      let sgn : KhFrac := if khIntEven (a - h0) then khFracOne else khFracNegOne
      let tr3 : KhNatTrie (KhNatTrie (KhNatTrie KhFrac)) :=
        (List.range o_a.length).foldl (fun acc idx =>
          let M := (o_a.getD idx ([], 0)).1
          let sm0 := khSmoothCrossing bPrev M c false
          let sm1 := khSmoothCrossing bPrev M c true
          let c01 := khCyclesOfMatchings M M
          let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
          let quads := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
          quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match (if in0 then blockIdx bPrev c false o_a idx b0 else none),
                  (if in1 then blockIdx bPrev c true o_a idx b1 else none) with
            | some k0, some nt =>
                addEdgeTrie accQ (len_true_0 + k0) nt outM (khFracMul sgn (true, wt, 1))
            | _, _ => accQ) acc) tr2
      (khTrieToList tr3).flatMap (fun (ns, rTrie) =>
        (khTrieToList rTrie).filterMap (fun (nt, cTrie) =>
          let lc := khTrieToList cTrie
          if lc.isEmpty then none else some ((ns, nt), lc)))
    change stepDiffPure T_trunc.frontier
        (inWinFn (some (A_s, B_s)) a) (inWinFn (some (A_s, B_s)) (a + 1))
        (khGetObjs T_trunc (a - h1)) (khGetObjs T_trunc (a - h0)) (khGetObjs T_trunc (a - h0 + 1))
        (khGetDiff T_trunc (a - h1)) (khGetDiff T_trunc (a - h0)) =
      stepDiffPure T_tilde.frontier
        (inWinFn none a) (inWinFn none (a + 1))
        (khGetObjs T_tilde (a - h1)) (khGetObjs T_tilde (a - h0)) (khGetObjs T_tilde (a - h0 + 1))
        (khGetDiff T_tilde (a - h1)) (khGetDiff T_tilde (a - h0))
    have h_in0 : inWinFn (some (A_s, B_s)) a = inWinFn none a :=
      (Bool.and_eq_true _ _).mpr ⟨(hIntLe _ _).mpr ha1, (hIntLe _ _).mpr (by omega)⟩
    have h_in1 : inWinFn (some (A_s, B_s)) (a + 1) = inWinFn none (a + 1) :=
      (Bool.and_eq_true _ _).mpr ⟨(hIntLe _ _).mpr (by omega), (hIntLe _ _).mpr (by omega)⟩
    rw [hFr, h_in0, h_in1, ho_am1, ho_a, ho_ap1, hd_am1, hd_a]


theorem tangle_scan_homotopy_and_window_commutation : TrieAndFracSpec → BipartiteCobordismSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool),
      IsSubCheckerboard crs cs →
      TangleHomotopyEquiv (subFrontier crs) (subFrontierCol crs cs)
        (khScanTangle5 crs none) (khScanUnreduced crs) ∧
      (∀ wLo wHi : ℤ,
        ∃ T_tilde : KhTangleComplex,
          TangleHomotopyEquiv (subFrontier crs) (subFrontierCol crs cs)
            T_tilde (khScanUnreduced crs) ∧
          (khScanTangle5 crs (some (wLo, wHi))).frontier = T_tilde.frontier ∧
          (∀ a : ℤ, wLo - 1 ≤ a → a ≤ wHi + 1 →
            khGetObjs (khScanTangle5 crs (some (wLo, wHi))) a = khGetObjs T_tilde a) ∧
          (∀ a : ℤ, wLo - 1 ≤ a → a ≤ wHi →
            khGetDiff (khScanTangle5 crs (some (wLo, wHi))) a = khGetDiff T_tilde a)) :=
by
  intro hTF hCob crs cs hSub
  have hCat : KhHomotopyCatSpec := kh_homotopy_cat_foundations hTF hCob
  have hEmptyValid := hCat.1
  have hRefl := hCat.2.1
  have hTrans := hCat.2.2.2
  obtain ⟨hWinAttach, hWinElim⟩ := kh_window_step_and_elim_locality hTF hCob

  have h_sub_prefix : ∀ (crs₁ crs₂ : PlanarDiagram) (cs₁ cs₂ : List Bool),
      cs₁.length = crs₁.length →
      IsSubCheckerboard (crs₁ ++ crs₂) (cs₁ ++ cs₂) →
      IsSubCheckerboard crs₁ cs₁ := by
    intro crs₁ crs₂ cs₁ cs₂ hlen hSub12
    have h_split_col : ∀ colB : Bool,
        khColoredPortArcs (crs₁ ++ crs₂) (cs₁ ++ cs₂) colB =
          khColoredPortArcs crs₁ cs₁ colB ++ khColoredPortArcs crs₂ cs₂ colB := by
      intro colB
      unfold khColoredPortArcs
      rw [List.zip_append hlen.symm, List.flatMap_append]
    have h_nd_t := hSub12.2.1
    have h_nd_f := hSub12.2.2
    rw [h_split_col true] at h_nd_t
    rw [h_split_col false] at h_nd_f
    exact ⟨hlen, (List.nodup_append.mp h_nd_t).1, (List.nodup_append.mp h_nd_f).1⟩

  have h_wf_of_valid : ∀ (B : List ℕ) (col : ℕ → Bool) (T : KhTangleComplex),
      ValidTangleComplex B col T → KhWfTruncComplex T := by
    intro B col T hV
    refine ⟨hV.2.2.1, hV.2.2.2.1, fun h e he => ?_⟩
    have hEdge := (hV.2.2.2.2.2 h).2.1 e he
    exact ⟨hEdge.1, hEdge.2.1⟩

  have h_attach_red_eq : ∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)),
      khAttachAndReduceStep5 T c win =
        ((khAttachUnreducedStep T c win).degs.map KhTangleDeg.h).foldl
          khGaussianEliminateDeg5 (khAttachUnreducedStep T c win) :=
    fun _ _ _ => rfl

  have h_plan_none : ∀ (l : List Crossing) (rP rN : ℕ),
      khMakeScanPlanGo l rP rN none = l.map (fun c => (c, none)) := by
    intro l
    induction l with
    | nil =>
        intro _ _
        rfl
    | cons c rest ih =>
        intro rP rN
        simp [khMakeScanPlanGo, ih]

  have h_scan5_none : ∀ l : PlanarDiagram,
      khScanTangle5 l none = l.foldl (fun T c => khAttachAndReduceStep5 T c none) khEmptyTangle := by
    intro l
    simp [khScanTangle5, khMakeScanPlan, h_plan_none, List.foldl_map]

  have h_fold_elim : ∀ (B : List ℕ) (col : ℕ → Bool) (Y : KhTangleComplex)
      (hs : List ℤ) (X : KhTangleComplex),
      TangleHomotopyEquiv B col X Y →
      TangleHomotopyEquiv B col (hs.foldl khGaussianEliminateDeg5 X) Y := by
    intro B col Y hs
    induction hs with
    | nil =>
        intro X hXY
        exact hXY
    | cons h rest ih =>
        intro X hXY
        have hStep : TangleHomotopyEquiv B col (khGaussianEliminateDeg5 X h) X :=
          kh_gaussian_elim_deg5_homotopy hTF hCob hCat B col X h hXY.1
        exact ih (khGaussianEliminateDeg5 X h) (hTrans B col _ _ _ hStep hXY)

  have h_split_snoc : ∀ {α : Type} (xs : List α) (n : ℕ),
      xs.length = n + 1 → ∃ (ys : List α) (y : α), ys.length = n ∧ xs = ys ++ [y] := by
    intro α xs
    induction xs using List.reverseRecOn with
    | nil =>
        intro n hlen
        simp at hlen
    | append_singleton ys y _ =>
        intro n hlen
        simp only [List.length_append, List.length_singleton] at hlen
        exact ⟨ys, y, by omega, rfl⟩

  have h_part1 : ∀ (l : PlanarDiagram) (cs_l : List Bool),
      IsSubCheckerboard l cs_l →
      TangleHomotopyEquiv (subFrontier l) (subFrontierCol l cs_l)
        (khScanTangle5 l none) (khScanUnreduced l) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
        intro cs_l hSub_l
        change TangleHomotopyEquiv (subFrontier []) (subFrontierCol [] cs_l)
          khEmptyTangle khEmptyTangle
        exact hRefl _ _ _ (hEmptyValid cs_l hSub_l)
    | append_singleton crs' c ih =>
        intro cs_l hSub_l
        have hlen_csl : cs_l.length = crs'.length + 1 := by
          have := hSub_l.1
          simp only [List.length_append, List.length_singleton] at this
          exact this
        obtain ⟨cs', s, hlen_cs', rfl⟩ := h_split_snoc cs_l crs'.length hlen_csl
        have hSub' : IsSubCheckerboard crs' cs' :=
          h_sub_prefix crs' [c] cs' [s] hlen_cs' hSub_l
        have hIH := ih cs' hSub'
        have hAtt := kh_attach_unreduced_step_homotopy hTF hCob crs' cs' c s
          (khScanTangle5 crs' none) (khScanUnreduced crs') hSub_l hIH
        have h_unred_snoc : khScanUnreduced (crs' ++ [c]) =
            khAttachUnreducedStep (khScanUnreduced crs') c none := by
          simp [khScanUnreduced, List.foldl_append]
        have h_scan5_snoc : khScanTangle5 (crs' ++ [c]) none =
            khAttachAndReduceStep5 (khScanTangle5 crs' none) c none := by
          rw [h_scan5_none, h_scan5_none, List.foldl_append]
          rfl
        rw [h_unred_snoc, h_scan5_snoc, h_attach_red_eq]
        exact h_fold_elim _ _ _ _ _ hAtt

  refine ⟨h_part1 crs cs hSub, ?_⟩
  intro wLo wHi

  have h_elim_fold_win : ∀ (B_n : List ℕ) (col_n : ℕ → Bool) (Ref : KhTangleComplex)
      (A' B' : ℤ) (hs : List ℤ),
      (∀ h ∈ hs, A' ≤ h ∧ h ≤ B') →
      ∀ (X_trunc X_tilde : KhTangleComplex),
        KhWfTruncComplex X_trunc →
        TangleHomotopyEquiv B_n col_n X_tilde Ref →
        X_trunc.frontier = X_tilde.frontier →
        (∀ d ∈ X_trunc.degs, d.h ≤ B') →
        (∀ a : ℤ, A' ≤ a → a ≤ B' → khGetObjs X_trunc a = khGetObjs X_tilde a) →
        (∀ a : ℤ, A' ≤ a → a ≤ B' - 1 → khGetDiff X_trunc a = khGetDiff X_tilde a) →
        ∃ Y_tilde : KhTangleComplex,
          let Y_trunc := hs.foldl khGaussianEliminateDeg5 X_trunc
          KhWfTruncComplex Y_trunc ∧
          TangleHomotopyEquiv B_n col_n Y_tilde Ref ∧
          Y_trunc.frontier = Y_tilde.frontier ∧
          (∀ d ∈ Y_trunc.degs, d.h ≤ B') ∧
          (∀ a : ℤ, A' ≤ a → a ≤ B' → khGetObjs Y_trunc a = khGetObjs Y_tilde a) ∧
          (∀ a : ℤ, A' ≤ a → a ≤ B' - 1 → khGetDiff Y_trunc a = khGetDiff Y_tilde a) := by
    intro B_n col_n Ref A' B' hs
    induction hs with
    | nil =>
        intro _ X_trunc X_tilde hWfX hEqX hFrX hDegsX hObjsX hDiffX
        exact ⟨X_tilde, hWfX, hEqX, hFrX, hDegsX, hObjsX, hDiffX⟩
    | cons h rest ih =>
        intro hBounds X_trunc X_tilde hWfX hEqX hFrX hDegsX hObjsX hDiffX
        have h_this : A' ≤ h ∧ h ≤ B' := hBounds h List.mem_cons_self
        have h_rest : ∀ z ∈ rest, A' ≤ z ∧ z ≤ B' :=
          fun z hz => hBounds z (List.mem_cons_of_mem h hz)
        obtain ⟨hNoOp, hInt⟩ := hWinElim X_trunc X_tilde A' B' h hWfX hFrX hDegsX hObjsX hDiffX
        by_cases hle : h ≤ B' - 1
        · obtain ⟨hWf', hFr', hDegs', hObjs', hDiff'⟩ := hInt h_this.1 hle
          have hStep : TangleHomotopyEquiv B_n col_n (khGaussianEliminateDeg5 X_tilde h) X_tilde :=
            kh_gaussian_elim_deg5_homotopy hTF hCob hCat B_n col_n X_tilde h hEqX.1
          have hEq' : TangleHomotopyEquiv B_n col_n (khGaussianEliminateDeg5 X_tilde h) Ref :=
            hTrans B_n col_n _ _ _ hStep hEqX
          simpa only [List.foldl_cons] using
            ih h_rest (khGaussianEliminateDeg5 X_trunc h) (khGaussianEliminateDeg5 X_tilde h)
              hWf' hEq' hFr' hDegs' hObjs' hDiff'
        · have hB_le : B' ≤ h := by omega
          have hEqTrunc : khGaussianEliminateDeg5 X_trunc h = X_trunc := hNoOp hB_le
          simpa only [List.foldl_cons, hEqTrunc] using
            ih h_rest X_trunc X_tilde hWfX hEqX hFrX hDegsX hObjsX hDiffX

  let countPos : PlanarDiagram → ℕ := fun l => (l.filter (fun c => c.2.2.2.2)).length
  have h_scan_win_go : ∀ (rem : PlanarDiagram) (cs_rem : List Bool)
      (crs_pre : PlanarDiagram) (cs_pre : List Bool)
      (T_trunc T_tilde : KhTangleComplex),
      let rPos : ℕ := countPos rem
      let rNeg : ℕ := rem.length - rPos
      let A : ℤ := wLo - 1 - (rPos : ℤ)
      let B : ℤ := wHi + 1 + (rNeg : ℤ)
      cs_rem.length = rem.length →
      cs_pre.length = crs_pre.length →
      IsSubCheckerboard (crs_pre ++ rem) (cs_pre ++ cs_rem) →
      TangleHomotopyEquiv (subFrontier crs_pre) (subFrontierCol crs_pre cs_pre)
        T_tilde (khScanUnreduced crs_pre) →
      KhWfTruncComplex T_trunc →
      T_trunc.frontier = T_tilde.frontier →
      (∀ a : ℤ, A ≤ a → a ≤ B → khGetObjs T_trunc a = khGetObjs T_tilde a) →
      (∀ a : ℤ, A ≤ a → a ≤ B - 1 → khGetDiff T_trunc a = khGetDiff T_tilde a) →
      ∃ T_tilde_end : KhTangleComplex,
        let T_end := (khMakeScanPlanGo rem rPos rNeg (some (wLo, wHi))).foldl
          (fun T (c, w) => khAttachAndReduceStep5 T c w) T_trunc
        TangleHomotopyEquiv (subFrontier (crs_pre ++ rem))
          (subFrontierCol (crs_pre ++ rem) (cs_pre ++ cs_rem))
          T_tilde_end (khScanUnreduced (crs_pre ++ rem)) ∧
        T_end.frontier = T_tilde_end.frontier ∧
        (∀ a : ℤ, wLo - 1 ≤ a → a ≤ wHi + 1 →
          khGetObjs T_end a = khGetObjs T_tilde_end a) ∧
        (∀ a : ℤ, wLo - 1 ≤ a → a ≤ wHi →
          khGetDiff T_end a = khGetDiff T_tilde_end a) := by
    intro rem
    induction rem with
    | nil =>
        dsimp only
        intro cs_rem crs_pre cs_pre T_trunc T_tilde hlen_rem _ _ hEq _ hFr hObjs hDiff
        cases cs_rem with
        | nil =>
            simp only [List.append_nil, khMakeScanPlanGo, List.foldl_nil]
            refine ⟨T_tilde, hEq, hFr, ?_, ?_⟩
            · intro a ha1 ha2
              exact hObjs a (by dsimp [countPos]; omega) (by dsimp [countPos]; omega)
            · intro a ha1 ha2
              exact hDiff a (by dsimp [countPos]; omega) (by dsimp [countPos]; omega)
        | cons _ _ =>
            simp at hlen_rem
    | cons c rest ih =>
        dsimp only
        intro cs_rem crs_pre cs_pre T_trunc T_tilde hlen_rem hlen_pre hSub_all hEq hWf hFr hObjs hDiff
        cases cs_rem with
        | nil =>
            simp at hlen_rem
        | cons s cs_rest =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_rem
            let rPos : ℕ := countPos (c :: rest)
            let rNeg : ℕ := (c :: rest).length - rPos
            let rPos' : ℕ := countPos rest
            let rNeg' : ℕ := rest.length - rPos'
            let A : ℤ := wLo - 1 - (rPos : ℤ)
            let B : ℤ := wHi + 1 + (rNeg : ℤ)
            let A' : ℤ := wLo - 1 - (rPos' : ℤ)
            let B' : ℤ := wHi + 1 + (rNeg' : ℤ)
            let h0 : ℤ := if c.2.2.2.2 then 0 else -1
            let h1 : ℤ := if c.2.2.2.2 then 1 else 0
            have h_filt_le : rPos' ≤ rest.length := List.length_filter_le _ rest
            have h_rPos_eq : rPos = (if c.2.2.2.2 then 1 else 0) + rPos' := by
              dsimp [rPos, rPos', countPos]
              cases hpos : c.2.2.2.2 <;> simp [hpos, Nat.add_comm]
            have h_rNeg_eq : rNeg = rest.length + 1 - rPos := rfl
            have h_rNeg'_eq : rNeg' = rest.length - rPos' := rfl
            have h_rPos_step : (if c.2.2.2.2 then rPos - 1 else rPos) = rPos' := by
              cases hpos : c.2.2.2.2 <;> simp [hpos] at h_rPos_eq ⊢ <;> omega
            have h_rNeg_step : (if c.2.2.2.2 then rNeg else rNeg - 1) = rNeg' := by
              cases hpos : c.2.2.2.2 <;> simp [hpos] at h_rPos_eq ⊢ <;> omega
            have hA_step : A ≤ A' - h1 := by
              dsimp [A, A', h1]
              cases hpos : c.2.2.2.2 <;> simp [hpos] at h_rPos_eq ⊢ <;> omega
            have hB_step : B' - h0 ≤ B := by
              dsimp [B, B', h0]
              cases hpos : c.2.2.2.2 <;> simp [hpos] at h_rPos_eq ⊢ <;> omega
            have h_crs_assoc : crs_pre ++ (c :: rest) = (crs_pre ++ [c]) ++ rest := by
              simp [List.append_assoc]
            have h_cs_assoc : cs_pre ++ (s :: cs_rest) = (cs_pre ++ [s]) ++ cs_rest := by
              simp [List.append_assoc]
            have hSub_assoc : IsSubCheckerboard ((crs_pre ++ [c]) ++ rest) ((cs_pre ++ [s]) ++ cs_rest) := by
              rwa [← h_crs_assoc, ← h_cs_assoc]
            have hSub_step : IsSubCheckerboard (crs_pre ++ [c]) (cs_pre ++ [s]) :=
              h_sub_prefix (crs_pre ++ [c]) rest (cs_pre ++ [s]) cs_rest
                (by simp [hlen_pre]) hSub_assoc
            have hAttEq : TangleHomotopyEquiv
                (subFrontier (crs_pre ++ [c]))
                (subFrontierCol (crs_pre ++ [c]) (cs_pre ++ [s]))
                (khAttachUnreducedStep T_tilde c none)
                (khScanUnreduced (crs_pre ++ [c])) := by
              have h_unred_snoc : khScanUnreduced (crs_pre ++ [c]) =
                  khAttachUnreducedStep (khScanUnreduced crs_pre) c none := by
                simp [khScanUnreduced, List.foldl_append]
              rw [h_unred_snoc]
              exact kh_attach_unreduced_step_homotopy hTF hCob crs_pre cs_pre c s
                T_tilde (khScanUnreduced crs_pre) hSub_step hEq
            obtain ⟨hWf_U, hFr_U, hDegs_U, hObjs_U, hDiff_U⟩ :=
              hWinAttach T_trunc T_tilde c A B A' B'
                hWf (h_wf_of_valid _ _ _ hEq.1) hFr hA_step hB_step hObjs hDiff
            let U_trunc := khAttachUnreducedStep T_trunc c (some (A', B'))
            let U_tilde := khAttachUnreducedStep T_tilde c none
            have h_hs_bounds : ∀ h ∈ U_trunc.degs.map KhTangleDeg.h, A' ≤ h ∧ h ≤ B' := by
              intro h hh
              rcases List.mem_map.mp hh with ⟨d, hd, rfl⟩
              exact hDegs_U d hd
            obtain ⟨Y_tilde, hWf_Y, hEq_Y, hFr_Y, _hDegs_Y, hObjs_Y, hDiff_Y⟩ :=
              h_elim_fold_win
                (subFrontier (crs_pre ++ [c]))
                (subFrontierCol (crs_pre ++ [c]) (cs_pre ++ [s]))
                (khScanUnreduced (crs_pre ++ [c]))
                A' B' (U_trunc.degs.map KhTangleDeg.h) h_hs_bounds
                U_trunc U_tilde hWf_U hAttEq hFr_U
                (fun d hd => (hDegs_U d hd).2) hObjs_U hDiff_U
            have h_plan_cons :
                khMakeScanPlanGo (c :: rest) rPos rNeg (some (wLo, wHi)) =
                  (c, some (A', B')) :: khMakeScanPlanGo rest rPos' rNeg' (some (wLo, wHi)) := by
              simp only [khMakeScanPlanGo, h_rPos_step, h_rNeg_step, Option.map_some, A', B']
            obtain ⟨T_tilde_end, hEq_end, hFr_end, hObjs_end, hDiff_end⟩ :=
              ih cs_rest (crs_pre ++ [c]) (cs_pre ++ [s])
                (khAttachAndReduceStep5 T_trunc c (some (A', B'))) Y_tilde
                hlen_rem (by simp [hlen_pre]) hSub_assoc hEq_Y
                (by rw [h_attach_red_eq]; exact hWf_Y)
                (by rw [h_attach_red_eq]; exact hFr_Y)
                (by rw [h_attach_red_eq]; exact hObjs_Y)
                (by rw [h_attach_red_eq]; exact hDiff_Y)
            rw [← h_crs_assoc, ← h_cs_assoc] at hEq_end
            refine ⟨T_tilde_end, hEq_end, ?_, ?_, ?_⟩
            · rw [h_plan_cons, List.foldl_cons]
              exact hFr_end
            · intro a ha1 ha2
              rw [h_plan_cons, List.foldl_cons]
              exact hObjs_end a ha1 ha2
            · intro a ha1 ha2
              rw [h_plan_cons, List.foldl_cons]
              exact hDiff_end a ha1 ha2

  have hSubEmpty : IsSubCheckerboard [] [] :=
    ⟨rfl, by simp [khColoredPortArcs], by simp [khColoredPortArcs]⟩
  have hValidEmpty : ValidTangleComplex (subFrontier []) (subFrontierCol [] []) khEmptyTangle :=
    hEmptyValid [] hSubEmpty
  have hEqEmpty : TangleHomotopyEquiv (subFrontier []) (subFrontierCol [] [])
      khEmptyTangle (khScanUnreduced []) :=
    hRefl _ _ _ hValidEmpty

  exact h_scan_win_go crs cs [] [] khEmptyTangle khEmptyTangle
    hSub.1 rfl hSub hEqEmpty (h_wf_of_valid _ _ _ hValidEmpty)
    rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)

