import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cpuc_windowed_three_term_transfer : TrieAndFracSpec → BipartiteCobordismSpec →
    ∀ (crsL : PlanarDiagram) (TR T_tildeL : KhTangleComplex)
      (B : List ℕ) (col : ℕ → Bool) (wLo wHi minHR maxHR q iMid : ℤ),
      ValidTangleComplex B col T_tildeL →
      ValidTangleComplex B col TR →
      (∀ d ∈ TR.degs, minHR ≤ d.h ∧ d.h ≤ maxHR) →
      wLo - 1 ≤ iMid - 1 - maxHR →
      iMid + 1 - minHR ≤ wHi + 1 →
      (khScanTangle5 crsL (some (wLo, wHi))).frontier = T_tildeL.frontier →
      (∀ a : ℤ, wLo - 1 ≤ a → a ≤ wHi + 1 →
        khGetObjs (khScanTangle5 crsL (some (wLo, wHi))) a = khGetObjs T_tildeL a) →
      (∀ a : ℤ, wLo - 1 ≤ a → a ≤ wHi →
        khGetDiff (khScanTangle5 crsL (some (wLo, wHi))) a = khGetDiff T_tildeL a) →
      let E := khClosedPairThreeTerm
        (khScanTangle5 crsL (some (wLo, wHi))) (wLo - 1) (wHi + 1)
        TR q iMid
      (KhThreeTermNonzeroCoh E → CpucPairNonzeroCoh T_tildeL TR q iMid) ∧
      (KhThreeTermExact E → CpucPairExactAt T_tildeL TR q iMid) :=
by
  intro hTF hCob crsL TR T_tildeL B col wLo wHi minHR maxHR q iMid
    hV_L hV_R h_suppR h_winLo h_winHi hFrL hObjL hDiffL E
  obtain ⟨_, _, h_can2_empty, h_can2_set, h_get_set, h_get2_set2,
    h_get4_set4, _, _, _, h_toList, h_enc_inj, h_intLe, h_intEq, h_intNonneg, h_intEven,
    _, h_pop_filter, h_wf_zero, h_wf_one, h_wf_negOne, h_wf_nat, _, h_frac_isZero,
    h_rat_zero, h_rat_one, h_rat_negOne, h_rat_nat, h_frac_add, h_frac_mul, _⟩ := hTF
  obtain ⟨h_matchEq, _, h_cob_bip, _⟩ := hCob
  obtain ⟨hFr_XL, hBip, hPw_XL, hNe_XL, hMatch_XL, hDiffSpec_XL⟩ := hV_L
  obtain ⟨_, _, hPw_XR, hNe_XR, hMatch_XR, hDiffSpec_XR⟩ := hV_R

  have h_nat_beq_refl : ∀ n : ℕ, Nat.beq n n = true := fun n => Nat.beq_eq.mpr rfl
  have h_intLe_f : ∀ a b : ℤ, khIntLe a b = false ↔ b < a := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_intLe]; omega
  have h_intEq_f : ∀ a b : ℤ, khIntEq a b = false ↔ a ≠ b := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_intEq]
  have h_intNonneg_f : ∀ a : ℤ, khIntNonneg a = false ↔ a < 0 := by
    intro a; rw [Bool.eq_false_iff, Ne, h_intNonneg]; omega
  have h_intEven_f : ∀ a : ℤ, khIntEven a = false ↔ ¬ Even a := by
    intro a; rw [Bool.eq_false_iff, Ne, h_intEven]
  have h_matchEq_f : ∀ M0 M1 : KhMatching, khMatchingEq M0 M1 = false ↔ M0 ≠ M1 := by
    intro M0 M1; rw [Bool.eq_false_iff, Ne, h_matchEq]

  
  
  
  let WfDegList (ds : List KhTangleDeg) : Prop :=
    List.Pairwise (fun d1 d2 => d1.h < d2.h) ds ∧
    ∀ d ∈ ds, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)

  have h_ins_mem : ∀ (d : KhTangleDeg) (xs : List KhTangleDeg) (y : KhTangleDeg),
      y ∈ khInsertDeg d xs → y = d ∨ y ∈ xs := by
    intro d xs
    induction xs with
    | nil =>
        intro y hy; simp [khInsertDeg] at hy; exact Or.inl hy
    | cons x xs ih =>
        intro y hy; unfold khInsertDeg at hy
        split_ifs at hy
        · rcases List.mem_cons.mp hy with rfl | h1
          · exact Or.inl rfl
          · exact Or.inr h1
        · rcases List.mem_cons.mp hy with rfl | h1
          · exact Or.inr List.mem_cons_self
          · rcases ih y h1 with rfl | h2
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem x h2)

  have h_ins_pw : ∀ (d : KhTangleDeg) (xs : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) xs →
      (∀ x ∈ xs, x.h ≠ d.h) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) (khInsertDeg d xs) := by
    intro d xs
    induction xs with
    | nil => intro _ _; simp [khInsertDeg]
    | cons x xs ih =>
        intro hpw hneq
        rw [List.pairwise_cons] at hpw
        have hne : x.h ≠ d.h := hneq x List.mem_cons_self
        unfold khInsertDeg
        cases hle : khIntLe d.h x.h
        · have hlt : x.h < d.h := (h_intLe_f d.h x.h).mp hle
          simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun z hz => ?_, ih hpw.2 (fun z hz => hneq z (List.mem_cons_of_mem x hz))⟩
          rcases h_ins_mem d xs z hz with rfl | hzs
          · exact hlt
          · exact hpw.1 z hzs
        · have hle' : d.h ≤ x.h := (h_intLe d.h x.h).mp hle
          have hlt : d.h < x.h := by omega
          simp only [↓reduceIte, List.pairwise_cons]
          refine ⟨fun z hz => ?_, hpw⟩
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact hlt
          · have := hpw.1 z hzs; omega

  have h_setDeg_wf : ∀ (ds : List KhTangleDeg) (h : ℤ)
      (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)),
      WfDegList ds → WfDegList (khSetDeg ds h objs diff) := by
    intro ds h objs diff ⟨hpw, hne⟩
    unfold khSetDeg; dsimp only
    set flt := ds.filter (fun d => !khIntEq d.h h)
    have hflt_pw : List.Pairwise (fun d1 d2 => d1.h < d2.h) flt := hpw.filter _
    have hflt_ne : ∀ d ∈ flt, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true) :=
      fun d hd => hne d (List.mem_of_mem_filter hd)
    cases hem : (objs.isEmpty && diff.isEmpty)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨h_ins_pw _ flt hflt_pw (fun x hx => ?_), fun y hy => ?_⟩
      · have hx_f := (List.mem_filter.mp hx).2
        simp only [Bool.not_eq_true'] at hx_f
        exact (h_intEq_f x.h h).mp hx_f
      · rcases h_ins_mem _ flt y hy with rfl | hyf
        · rintro ⟨ho, hd⟩; simp [ho, hd] at hem
        · exact hflt_ne y hyf
    · simp only [↓reduceIte]; exact ⟨hflt_pw, hflt_ne⟩

  have h_fold_wf : ∀ {α : Type} (xs : List α) (f : List KhTangleDeg → α → List KhTangleDeg)
      (init : List KhTangleDeg),
      WfDegList init → (∀ ds a, WfDegList ds → WfDegList (f ds a)) →
      WfDegList (xs.foldl f init) := by
    intro α xs f
    induction xs with
    | nil => intro init hinit _; exact hinit
    | cons x xs ih => intro init hinit hf; exact ih (f init x) (hf init x hinit) hf

  have h_foldT_wf : ∀ {α : Type} (xs : List α) (f : KhTangleComplex → α → KhTangleComplex)
      (init : KhTangleComplex),
      WfDegList init.degs → (∀ T a, WfDegList T.degs → WfDegList (f T a).degs) →
      WfDegList (xs.foldl f init).degs := by
    intro α xs f
    induction xs with
    | nil => intro init hinit _; exact hinit
    | cons x xs ih => intro init hinit hf; exact ih (f init x) (hf init x hinit) hf

  have h_ge5_wf : ∀ (T : KhTangleComplex) (h : ℤ),
      WfDegList T.degs → WfDegList (khGaussianEliminateDeg5 T h).degs := by
    intro T h hwf
    unfold khGaussianEliminateDeg5; dsimp only
    split_ifs
    · exact hwf
    · exact h_setDeg_wf _ _ _ _ (h_setDeg_wf _ _ _ _ (h_setDeg_wf _ _ _ _ hwf))

  have h_att5_wf : ∀ (T : KhTangleComplex) (c : Crossing) (w : Option (ℤ × ℤ)),
      WfDegList (khAttachAndReduceStep5 T c w).degs := by
    intro T c w
    unfold khAttachAndReduceStep5
    apply h_foldT_wf
    · apply h_fold_wf
      · exact ⟨List.Pairwise.nil, by simp⟩
      · intro ds nh hds; exact h_setDeg_wf ds nh _ _ hds
    · intro X h hX; exact h_ge5_wf X h hX

  let TL := khScanTangle5 crsL (some (wLo, wHi))
  have h_TL_wf : WfDegList TL.degs := by
    change WfDegList (khScanTangle5 crsL (some (wLo, wHi))).degs
    unfold khScanTangle5
    apply h_foldT_wf
    · refine ⟨by simp [khEmptyTangle], ?_⟩
      intro d hd; simp [khEmptyTangle] at hd; subst hd; simp
    · intro T cw _; exact h_att5_wf T cw.1 cw.2

  have h_XL_wf : WfDegList T_tildeL.degs := ⟨hPw_XL, hNe_XL⟩
  have h_XR_wf : WfDegList TR.degs := ⟨hPw_XR, hNe_XR⟩

  have h_pw_find : ∀ (ds : List KhTangleDeg) (d : KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds → d ∈ ds →
      ds.find? (fun x => khIntEq x.h d.h) = some d := by
    intro ds d
    induction ds with
    | nil => simp
    | cons x xs ih =>
        intro hpw hd
        rw [List.pairwise_cons] at hpw
        rcases List.mem_cons.mp hd with rfl | hmem
        · have heq : khIntEq d.h d.h = true := (h_intEq d.h d.h).mpr rfl
          simp [List.find?, heq]
        · have hlt : x.h < d.h := hpw.1 d hmem
          have hne : khIntEq x.h d.h = false := (h_intEq_f x.h d.h).mpr (by omega)
          simp [List.find?, hne, ih hpw.2 hmem]

  have h_wf_mem_iff : ∀ (X : KhTangleComplex), WfDegList X.degs →
      ∀ d : KhTangleDeg, d ∈ X.degs ↔
        (d = ⟨d.h, khGetObjs X d.h, khGetDiff X d.h⟩ ∧
          (khGetObjs X d.h ≠ [] ∨ khGetDiff X d.h ≠ [])) := by
    intro X hwf d
    constructor
    · intro hd
      have hf := h_pw_find X.degs d hwf.1 hd
      have ho : khGetObjs X d.h = d.objs := by simp [khGetObjs, hf]
      have hdf : khGetDiff X d.h = d.diff := by simp [khGetDiff, hf]
      refine ⟨by cases d; simp [ho, hdf], ?_⟩
      have hne := hwf.2 d hd
      by_contra hall; push_neg at hall
      exact hne ⟨by simp [← ho, hall.1], by simp [← hdf, hall.2]⟩
    · rintro ⟨hdeq, hnon⟩
      cases hf : X.degs.find? (fun x => khIntEq x.h d.h) with
      | none =>
          exfalso
          have ho : khGetObjs X d.h = [] := by simp [khGetObjs, hf]
          have hdf : khGetDiff X d.h = [] := by simp [khGetDiff, hf]
          rcases hnon with h1 | h2
          · exact h1 ho
          · exact h2 hdf
      | some x =>
          have hx_mem : x ∈ X.degs := List.mem_of_find?_eq_some hf
          have hx_eq : x.h = d.h :=
            (h_intEq x.h d.h).mp (@List.find?_some _ (fun y : KhTangleDeg => khIntEq y.h d.h) x X.degs hf)
          have ho : khGetObjs X d.h = x.objs := by simp [khGetObjs, hf]
          have hdf : khGetDiff X d.h = x.diff := by simp [khGetDiff, hf]
          have hdx : d = x := by rw [hdeq, ho, hdf, ← hx_eq]
          rw [hdx]; exact hx_mem

  have h_pw_key_ext : ∀ {α : Type} (key : α → ℤ) (l1 l2 : List α),
      List.Pairwise (fun x y => key x < key y) l1 →
      List.Pairwise (fun x y => key x < key y) l2 →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
    intro α key l1
    induction l1 with
    | nil =>
        intro l2 _ _ hmem
        cases l2 with
        | nil => rfl
        | cons b bs => cases (hmem b).mpr List.mem_cons_self
    | cons a as ih =>
        intro l2 hpw1 hpw2 hmem
        cases l2 with
        | nil => cases (hmem a).mp List.mem_cons_self
        | cons b bs =>
            rw [List.pairwise_cons] at hpw1 hpw2
            have hab : a = b := by
              rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | habs
              · rfl
              · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hbas
                · rfl
                · have h1 := hpw2.1 a habs; have h2 := hpw1.1 b hbas; omega
            subst hab
            congr 1
            apply ih bs hpw1.2 hpw2.2
            intro x
            constructor
            · intro hx
              have hxa := hpw1.1 x hx
              rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxbs
              · omega
              · exact hxbs
            · intro hx
              have hxa := hpw2.1 x hx
              rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxas
              · omega
              · exact hxas

  let hL_lo : ℤ := wLo - 1
  let hL_hi : ℤ := wHi + 1

  have h_fold_nonEmpObjs : ∀ {α : Type} (f : α → KhTangleDeg → α) (ds : List KhTangleDeg) (init : α),
      (∀ st d1 d2, d1.h = d2.h → d1.objs = d2.objs → f st d1 = f st d2) →
      (∀ st d, d.objs = [] → f st d = st) →
      ds.foldl f init =
        ((ds.filter (fun d => !d.objs.isEmpty)).map (fun d => KhTangleDeg.mk d.h d.objs [])).foldl f init := by
    intro α f ds
    induction ds with
    | nil => intro init _ _; rfl
    | cons d rest ih =>
        intro init hcongr hempty
        cases ho : d.objs with
        | nil =>
            have his : d.objs.isEmpty = true := by simp [ho]
            simp only [List.filter_cons, his, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              List.foldl_cons, hempty init d ho]
            exact ih init hcongr hempty
        | cons obj objs' =>
            have his : d.objs.isEmpty = false := by simp [ho]
            simp only [List.filter_cons, his, Bool.not_false, ↓reduceIte, List.map_cons,
              List.foldl_cons]
            rw [hcongr init d ⟨d.h, d.objs, []⟩ rfl rfl]
            exact ih _ hcongr hempty

  have h_fold_skip_hi : ∀ {α : Type} (g : α → KhTangleDeg → α) (ds : List KhTangleDeg) (init : α),
      ds.foldl (fun st d => if khIntEq d.h hL_hi then st else g st d) init =
        (ds.filter (fun d => !khIntEq d.h hL_hi)).foldl g init := by
    intro α g ds
    induction ds with
    | nil => intro init; rfl
    | cons d rest ih =>
        intro init
        cases heq : khIntEq d.h hL_hi <;> simp [List.filter_cons, heq, ih]

  have h_fold_id : ∀ {α β : Type} (xs : List β) (st : α),
      xs.foldl (fun s _ => s) st = st := by
    intro α β xs
    induction xs with
    | nil => intro st; rfl
    | cons _ xs ih => intro st; exact ih st

  let winFilter (X : KhTangleComplex) : List KhTangleDeg :=
    X.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)
  let cleanObjsDegs (X : KhTangleComplex) : List KhTangleDeg :=
    ((winFilter X).filter (fun d => !d.objs.isEmpty)).map (fun d => KhTangleDeg.mk d.h d.objs [])
  let outDegs (X : KhTangleComplex) : List KhTangleDeg :=
    (winFilter X).filter (fun d => !khIntEq d.h hL_hi)

  have h_cleanObjs_eq : cleanObjsDegs TL = cleanObjsDegs T_tildeL := by
    have h_pw : ∀ X : KhTangleComplex, WfDegList X.degs →
        List.Pairwise (fun d1 d2 : KhTangleDeg => d1.h < d2.h) (cleanObjsDegs X) := by
      intro X hwf
      have hp1 : List.Pairwise (fun d1 d2 : KhTangleDeg => d1.h < d2.h)
          ((winFilter X).filter (fun d => !d.objs.isEmpty)) := (hwf.1.filter _).filter _
      exact List.Pairwise.map (fun d : KhTangleDeg => KhTangleDeg.mk d.h d.objs []) (fun _ _ h => h) hp1
    have h_mem : ∀ X : KhTangleComplex, WfDegList X.degs →
        ∀ x : KhTangleDeg, x ∈ cleanObjsDegs X ↔
          (hL_lo ≤ x.h ∧ x.h ≤ hL_hi ∧ x.objs = khGetObjs X x.h ∧ x.diff = [] ∧
            khGetObjs X x.h ≠ []) := by
      intro X hwf x
      simp only [cleanObjsDegs, winFilter, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨d, ⟨⟨hdX, hwin⟩, hne_o⟩, rfl⟩
        have hwin' := Bool.and_eq_true_iff.mp hwin
        have hlo := (h_intLe hL_lo d.h).mp hwin'.1
        have hhi := (h_intLe d.h hL_hi).mp hwin'.2
        obtain ⟨hdeq, _⟩ := (h_wf_mem_iff X hwf d).mp hdX
        have ho : d.objs = khGetObjs X d.h := by conv_lhs => rw [hdeq]
        have hne' : khGetObjs X d.h ≠ [] := by
          intro hem; simp [ho, hem] at hne_o
        exact ⟨hlo, hhi, ho, rfl, hne'⟩
      · rintro ⟨hlo, hhi, hxo, hxdf, hne'⟩
        let d : KhTangleDeg := ⟨x.h, khGetObjs X x.h, khGetDiff X x.h⟩
        have hdX : d ∈ X.degs := (h_wf_mem_iff X hwf d).mpr ⟨rfl, Or.inl hne'⟩
        refine ⟨d, ⟨⟨hdX, ?_⟩, ?_⟩, ?_⟩
        · exact Bool.and_eq_true_iff.mpr ⟨(h_intLe hL_lo x.h).mpr hlo, (h_intLe x.h hL_hi).mpr hhi⟩
        · cases hgo : khGetObjs X x.h with
          | nil => exact absurd hgo hne'
          | cons _ _ => simp [d, hgo]
        · cases x; simp at hxo hxdf; simp [d, hxo, hxdf]
    apply h_pw_key_ext KhTangleDeg.h _ _ (h_pw TL h_TL_wf) (h_pw T_tildeL h_XL_wf)
    intro x
    rw [h_mem TL h_TL_wf x, h_mem T_tildeL h_XL_wf x]
    constructor
    · rintro ⟨hlo, hhi, hxo, hxdf, hne'⟩
      have heq_o := hObjL x.h hlo hhi
      rw [heq_o] at hxo hne'
      exact ⟨hlo, hhi, hxo, hxdf, hne'⟩
    · rintro ⟨hlo, hhi, hxo, hxdf, hne'⟩
      have heq_o := hObjL x.h hlo hhi
      rw [← heq_o] at hxo hne'
      exact ⟨hlo, hhi, hxo, hxdf, hne'⟩

  have h_outDegs_eq : outDegs TL = outDegs T_tildeL := by
    have h_pw : ∀ X : KhTangleComplex, WfDegList X.degs →
        List.Pairwise (fun d1 d2 : KhTangleDeg => d1.h < d2.h) (outDegs X) :=
      fun X hwf => (hwf.1.filter _).filter _
    apply h_pw_key_ext KhTangleDeg.h _ _ (h_pw TL h_TL_wf) (h_pw T_tildeL h_XL_wf)
    intro d
    simp only [outDegs, winFilter, List.mem_filter, Bool.and_eq_true_iff, Bool.not_eq_true']
    rw [h_intLe, h_intLe, h_intEq_f, h_wf_mem_iff TL h_TL_wf d, h_wf_mem_iff T_tildeL h_XL_wf d]
    constructor
    · rintro ⟨⟨⟨hdeq, hnon⟩, hlo, hhi⟩, hne_hi⟩
      have hle_wHi : d.h ≤ wHi := by omega
      have ho : khGetObjs TL d.h = khGetObjs T_tildeL d.h := hObjL d.h hlo hhi
      have hdf : khGetDiff TL d.h = khGetDiff T_tildeL d.h := hDiffL d.h hlo hle_wHi
      rw [ho, hdf] at hdeq hnon
      exact ⟨⟨⟨hdeq, hnon⟩, hlo, hhi⟩, hne_hi⟩
    · rintro ⟨⟨⟨hdeq, hnon⟩, hlo, hhi⟩, hne_hi⟩
      have hle_wHi : d.h ≤ wHi := by omega
      have ho : khGetObjs TL d.h = khGetObjs T_tildeL d.h := hObjL d.h hlo hhi
      have hdf : khGetDiff TL d.h = khGetDiff T_tildeL d.h := hDiffL d.h hlo hle_wHi
      rw [← ho, ← hdf] at hdeq hnon
      exact ⟨⟨⟨hdeq, hnon⟩, hlo, hhi⟩, hne_hi⟩

  have h_precomp_eq :
      khBuildPairPrecomp TL hL_lo hL_hi TR q iMid =
        khBuildPairPrecomp T_tildeL hL_lo hL_hi TR q iMid := by
    let allMsOf (ds : List KhTangleDeg) : List KhMatching :=
      (ds ++ TR.degs).foldl (fun ms d =>
        d.objs.foldl (fun ms' (M, _) =>
          if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms) []
    let fMidLOf (ds : List KhTangleDeg) (mIdx : KhMatching → ℕ) : KhNatTrie (KhNatTrie ℕ) :=
      ds.foldl (fun tr d =>
        let aEnc := khEncodeInt d.h
        (List.range d.objs.length).foldl (fun tr' iL =>
          khTrieSet2 tr' aEnc iL (some (mIdx (d.objs.getD iL ([], 0)).1))) tr) .empty
    let fBasisOf (ds : List KhTangleDeg)
        (midLT midRT cycT : KhNatTrie (KhNatTrie ℕ)) :
        (ℕ × ℕ × ℕ) ×
          KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
          List (ℤ × ℕ × ℤ × ℕ) :=
      let hLo := iMid - 1
      let hHi := iMid + 1
      ds.foldl (fun stL dL =>
        let a := dL.h
        let aEnc := khEncodeInt a
        TR.degs.foldl (fun stR dR =>
          let b := dR.h
          let bEnc := khEncodeInt b
          let h := a + b
          if !khIntLe hLo h || !khIntLe h hHi then stR
          else
            let degSlot : ℕ := if khIntEq h hLo then 0 else if khIntEq h iMid then 1 else 2
            (List.range dL.objs.length).foldl (fun stIL iL =>
              let (_, qL) := dL.objs.getD iL ([], 0)
              let midL := (khTrieGet2 midLT aEnc iL).getD 0
              (List.range dR.objs.length).foldl (fun ((c0, c1, c2), pTr, actRev) iR =>
                let (_, qR) := dR.objs.getD iR ([], 0)
                let midR := (khTrieGet2 midRT bEnc iR).getD 0
                let c := (khTrieGet2 cycT midL midR).getD 0
                let twoPop : ℤ := q - qL - qR + (c : ℤ)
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
                stIL) stR) stL) (((0, 0, 0), .empty, []))
    let outLTOf (ds : List KhTangleDeg) : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))) :=
      ds.foldl (fun tr d =>
        if khIntEq d.h hL_hi then tr
        else
          let aEnc := khEncodeInt d.h
          d.diff.foldl (fun tr' ((iL, jL), lc) =>
            let cur := (khTrieGet2 tr' aEnc iL).getD []
            khTrieSet2 tr' aEnc iL (some ((jL, lc) :: cur))) tr) .empty
    let assemblePrecomp (fr : List ℕ) (allMs : List KhMatching)
        (fMidL : (KhMatching → ℕ) → KhNatTrie (KhNatTrie ℕ))
        (fBasis : KhNatTrie (KhNatTrie ℕ) → KhNatTrie (KhNatTrie ℕ) → KhNatTrie (KhNatTrie ℕ) →
          (ℕ × ℕ × ℕ) ×
            KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
            List (ℤ × ℕ × ℤ × ℕ))
        (outLTrie : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))) : KhPairPrecomp :=
      let degsR := TR.degs
      let mIdxOf (M : KhMatching) : ℕ :=
        ((List.range allMs.length).find? (fun i => khMatchingEq (allMs.getD i []) M)).getD 0
      let mTrie : KhNatTrie KhMatching :=
        (List.range allMs.length).foldl (fun tr i => khTrieSet tr i (allMs[i]?)) .empty
      let getM (mid : ℕ) : KhMatching := (khTrieGet mTrie mid).getD []
      let nMs := allMs.length
      let cycLenTrie : KhNatTrie (KhNatTrie ℕ) :=
        (List.range nMs).foldl (fun tr1 i =>
          let m1 := getM i
          (List.range nMs).foldl (fun tr2 j =>
            let m2 := getM j
            khTrieSet2 tr2 i j (some (khCyclesOfMatchings m1 m2).length)) tr1) .empty
      let midLTrie := fMidL mIdxOf
      let midRTrie : KhNatTrie (KhNatTrie ℕ) := degsR.foldl (fun tr d =>
        let bEnc := khEncodeInt d.h
        (List.range d.objs.length).foldl (fun tr' iR =>
          khTrieSet2 tr' bEnc iR (some (mIdxOf (d.objs.getD iR ([], 0)).1))) tr) .empty
      let ((n0, n1, n2), pairTrie, activePairsRev) := fBasis midLTrie midRTrie cycLenTrie
      let outRTrie : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))) := degsR.foldl (fun tr d =>
        let bEnc := khEncodeInt d.h
        d.diff.foldl (fun tr' ((iR, jR), lc) =>
          let cur := (khTrieGet2 tr' bEnc iR).getD []
          khTrieSet2 tr' bEnc iR (some ((jR, lc) :: cur))) tr) .empty
      { frontier := fr, n0 := n0, n1 := n1, n2 := n2, mTrie := mTrie,
        midLTrie := midLTrie, midRTrie := midRTrie, pairTrie := pairTrie,
        outLTrie := outLTrie, outRTrie := outRTrie, activePairs := activePairsRev.reverse }
    have h_def : ∀ X : KhTangleComplex,
        khBuildPairPrecomp X hL_lo hL_hi TR q iMid =
          assemblePrecomp X.frontier (allMsOf (winFilter X)) (fMidLOf (winFilter X))
            (fBasisOf (winFilter X)) (outLTOf (winFilter X)) := fun _ => rfl
    have h_allMs_eq : allMsOf (winFilter TL) = allMsOf (winFilter T_tildeL) := by
      have h_aux : ∀ X : KhTangleComplex, allMsOf (winFilter X) = allMsOf (cleanObjsDegs X) := by
        intro X
        change ((winFilter X) ++ TR.degs).foldl _ [] = ((cleanObjsDegs X) ++ TR.degs).foldl _ []
        rw [List.foldl_append, List.foldl_append]
        congr 1
        exact h_fold_nonEmpObjs _ (winFilter X) []
          (fun _ _ _ _ ho => by rw [ho])
          (fun _ d ho => by rw [ho]; rfl)
      rw [h_aux TL, h_aux T_tildeL, h_cleanObjs_eq]
    have h_fMidL_eq : fMidLOf (winFilter TL) = fMidLOf (winFilter T_tildeL) := by
      funext mIdx
      have h_aux : ∀ X : KhTangleComplex,
          fMidLOf (winFilter X) mIdx = fMidLOf (cleanObjsDegs X) mIdx := by
        intro X
        exact h_fold_nonEmpObjs _ (winFilter X) (KhNatTrie.empty : KhNatTrie (KhNatTrie ℕ))
          (fun _ _ _ hh ho => by rw [hh, ho])
          (fun _ d ho => by dsimp only; rw [ho]; rfl)
      rw [h_aux TL, h_aux T_tildeL, h_cleanObjs_eq]
    have h_fBasis_eq : fBasisOf (winFilter TL) = fBasisOf (winFilter T_tildeL) := by
      funext midLT midRT cycT
      have h_aux : ∀ X : KhTangleComplex,
          fBasisOf (winFilter X) midLT midRT cycT = fBasisOf (cleanObjsDegs X) midLT midRT cycT := by
        intro X
        refine h_fold_nonEmpObjs _ (winFilter X) (((0, 0, 0), KhNatTrie.empty, []))
          (fun _ _ _ hh ho => by dsimp only; rw [hh, ho]) ?_
        intro stL dL ho
        dsimp only
        rw [ho]
        have h_fn : (fun stR (dR : KhTangleDeg) =>
            if !khIntLe (iMid - 1) (dL.h + dR.h) || !khIntLe (dL.h + dR.h) (iMid + 1) then stR
            else (List.range ([] : List (KhMatching × ℤ)).length).foldl (fun stIL iL =>
              let (_, qL) := ([] : List (KhMatching × ℤ)).getD iL ([], 0)
              let midL := (khTrieGet2 midLT (khEncodeInt dL.h) iL).getD 0
              (List.range dR.objs.length).foldl (fun ((c0, c1, c2), pTr, actRev) iR =>
                let (_, qR) := dR.objs.getD iR ([], 0)
                let midR := (khTrieGet2 midRT (khEncodeInt dR.h) iR).getD 0
                let c := (khTrieGet2 cycT midL midR).getD 0
                let twoPop : ℤ := q - qL - qR + (c : ℤ)
                if !khIntNonneg twoPop || !khIntLe twoPop (2 * (c : ℤ)) || !khIntEven twoPop then
                  ((c0, c1, c2), pTr, actRev)
                else
                  let degSlot : ℕ := if khIntEq (dL.h + dR.h) (iMid - 1) then 0 else if khIntEq (dL.h + dR.h) iMid then 1 else 2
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
                     khTrieSet4 pTr (khEncodeInt dL.h) iL (khEncodeInt dR.h) iR (some (degSlot, bMap)),
                     if Nat.blt degSlot 2 then (dL.h, iL, dR.h, iR) :: actRev else actRev))
                stIL) stR) = (fun stR _ => stR) := by
          funext stR dR
          change (if !khIntLe (iMid - 1) (dL.h + dR.h) || !khIntLe (dL.h + dR.h) (iMid + 1) then stR else stR) = stR
          split_ifs <;> rfl
        rw [h_fn, h_fold_id]
      rw [h_aux TL, h_aux T_tildeL, h_cleanObjs_eq]
    have h_outLT_eq : outLTOf (winFilter TL) = outLTOf (winFilter T_tildeL) := by
      have h_aux : ∀ X : KhTangleComplex,
          outLTOf (winFilter X) = (outDegs X).foldl (fun tr (d : KhTangleDeg) =>
            let aEnc := khEncodeInt d.h
            d.diff.foldl (fun tr' ((iL, jL), lc) =>
              let cur := (khTrieGet2 tr' aEnc iL).getD []
              khTrieSet2 tr' aEnc iL (some ((jL, lc) :: cur))) tr) KhNatTrie.empty :=
        fun X => h_fold_skip_hi _ (winFilter X) KhNatTrie.empty
      rw [h_aux TL, h_aux T_tildeL, h_outDegs_eq]
    rw [h_def TL, h_def T_tildeL, hFrL, h_allMs_eq, h_fMidL_eq, h_fBasis_eq, h_outLT_eq]

  let XL := T_tildeL
  let XR := TR
  let P := khBuildPairPrecomp XL hL_lo hL_hi XR q iMid
  let E' : KhClosedThreeTerm :=
    let (dInTrie, dOutTrie, _) := P.activePairs.foldl (khPairStepActive P) (.empty, .empty, .empty)
    let flattenByTgt (tr : KhNatTrie (KhNatTrie KhFrac)) : KhNatTrie (List (ℕ × KhFrac)) :=
      (khTrieToList tr).foldl (fun acc (t, sTr) =>
        khTrieSet acc t (some (khTrieToList sTr))) .empty
    { n0 := P.n0, n1 := P.n1, n2 := P.n2,
      dInByTgt := flattenByTgt dInTrie,
      dOutByTgt := flattenByTgt dOutTrie }
  have hE_eq : E = E' := by
    change khClosedPairThreeTerm TL hL_lo hL_hi XR q iMid = E'
    unfold khClosedPairThreeTerm
    rw [h_precomp_eq]
  clear_value E
  clear hFrL hObjL hDiffL h_cleanObjs_eq h_outDegs_eq h_precomp_eq
  clear cleanObjsDegs outDegs winFilter h_TL_wf TL
  clear h_att5_wf h_ge5_wf h_foldT_wf h_fold_wf h_setDeg_wf h_ins_pw h_ins_mem
  clear h_fold_nonEmpObjs h_fold_skip_hi h_fold_id h_pw_key_ext

  
  
  
  let degsL := XL.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)
  let degsR := XR.degs
  let slotList (s : ℕ) : List CpucPairGen := cpucPairGenList XL XR q (iMid - 1 + (s : ℤ))
  let getM (mid : ℕ) : KhMatching := (khTrieGet P.mTrie mid).getD []

  
  let allMs : List KhMatching := (degsL ++ degsR).foldl (fun ms d =>
    d.objs.foldl (fun ms' (M, _) =>
      if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms) []
  let mIdxOf (M : KhMatching) : ℕ :=
    ((List.range allMs.length).find? (fun i => khMatchingEq (allMs.getD i []) M)).getD 0
  let nMs := allMs.length
  let cycLenTrie : KhNatTrie (KhNatTrie ℕ) :=
    (List.range nMs).foldl (fun tr1 i =>
      let m1 := getM i
      (List.range nMs).foldl (fun tr2 j =>
        let m2 := getM j
        khTrieSet2 tr2 i j (some (khCyclesOfMatchings m1 m2).length)) tr1) .empty

  have h_allMs_mem : ∀ d ∈ degsL ++ degsR, ∀ i < d.objs.length,
      (d.objs.getD i ([], 0)).1 ∈ allMs := by
    have h_step1 : ∀ (ms : List KhMatching) (M : KhMatching),
        M ∈ (if ms.any (khMatchingEq M) then ms else ms ++ [M]) ∧
        ∀ N ∈ ms, N ∈ (if ms.any (khMatchingEq M) then ms else ms ++ [M]) := by
      intro ms M
      cases hany : ms.any (khMatchingEq M)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp, fun N hN => List.mem_append_left [M] hN⟩
      · simp only [↓reduceIte]
        obtain ⟨M', hM'_in, hM'_eq⟩ := List.any_eq_true.mp hany
        rw [(h_matchEq M M').mp hM'_eq]
        exact ⟨hM'_in, fun _ h => h⟩
    have h_step_objs : ∀ (objs : List (KhMatching × ℤ)) (ms : List KhMatching),
        let res := objs.foldl (fun ms' (M, _) =>
          if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms
        (∀ N ∈ ms, N ∈ res) ∧ (∀ obj ∈ objs, obj.1 ∈ res) := by
      intro objs
      induction objs with
      | nil => intro ms; simp
      | cons o os ih =>
          intro ms
          rcases o with ⟨M, q0⟩
          simp only [List.foldl_cons]
          obtain ⟨hM_in, hms_sub⟩ := h_step1 ms M
          obtain ⟨h_sub2, h_os⟩ := ih (if ms.any (khMatchingEq M) then ms else ms ++ [M])
          refine ⟨fun N hN => h_sub2 N (hms_sub N hN), fun obj hobj => ?_⟩
          rcases List.mem_cons.mp hobj with rfl | hos
          · exact h_sub2 M hM_in
          · exact h_os obj hos
    have h_step_degs : ∀ (ds : List KhTangleDeg) (ms : List KhMatching),
        let res := ds.foldl (fun ms d =>
          d.objs.foldl (fun ms' (M, _) =>
            if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms) ms
        (∀ N ∈ ms, N ∈ res) ∧ (∀ d ∈ ds, ∀ obj ∈ d.objs, obj.1 ∈ res) := by
      intro ds
      induction ds with
      | nil => intro ms; simp
      | cons d ds ih =>
          intro ms
          simp only [List.foldl_cons]
          obtain ⟨h1, h2⟩ := h_step_objs d.objs ms
          obtain ⟨h3, h4⟩ := ih _
          refine ⟨fun N hN => h3 N (h1 N hN), fun d' hd' obj hobj => ?_⟩
          rcases List.mem_cons.mp hd' with rfl | hds'
          · exact h3 obj.1 (h2 obj hobj)
          · exact h4 d' hds' obj hobj
    intro d hd i hi
    rw [List.getD_eq_getElem d.objs ([], 0) hi]
    exact (h_step_degs (degsL ++ degsR) []).2 d hd (d.objs[i]) (List.getElem_mem hi)

  have h_mIdx_spec : ∀ M ∈ allMs, mIdxOf M < nMs ∧ allMs.getD (mIdxOf M) [] = M := by
    intro M hM
    obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hM
    have hk_in : k ∈ List.range nMs := List.mem_range.mpr hk
    have hk_p : khMatchingEq (allMs.getD k []) M = true := by
      rw [List.getD_eq_getElem allMs [] hk, hk_eq]
      exact (h_matchEq M M).mpr rfl
    cases hf : (List.range nMs).find? (fun i => khMatchingEq (allMs.getD i []) M) with
    | none =>
        exfalso
        exact List.find?_eq_none.mp hf k hk_in hk_p
    | some idx =>
        have hidx_lt : idx < nMs := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hidx_eq : allMs.getD idx [] = M :=
          (h_matchEq _ _).mp (@List.find?_some _ (fun i : ℕ => khMatchingEq (allMs.getD i []) M) idx (List.range nMs) hf)
        dsimp only [mIdxOf, nMs] at hf ⊢
        rw [hf]
        exact ⟨hidx_lt, hidx_eq⟩

  have h_range_trie1 : ∀ {α : Type} (N : ℕ) (f : ℕ → Option α) (k : ℕ),
      let tr := (List.range N).foldl (fun acc i => khTrieSet acc i (f i)) .empty
      khTrieGet tr k = if k < N then f k else none := by
    intro α N f
    induction N with
    | zero => intro k; simp [khTrieGet]
    | succ N ih =>
        intro k
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h_get_set]
        by_cases hkN : k = N
        · subst hkN; simp
        · simp only [hkN, ↓reduceIte, ih k]
          by_cases hk : k < N
          · have hk' : k < N + 1 := by omega
            simp [hk, hk']
          · have hk' : ¬(k < N + 1) := by omega
            simp [hk, hk']

  have h_getM_eq : ∀ k < nMs, getM k = allMs.getD k [] := by
    intro k hk
    change (khTrieGet ((List.range nMs).foldl (fun tr i => khTrieSet tr i (allMs[i]?)) .empty) k).getD [] = _
    rw [h_range_trie1 nMs (fun i => allMs[i]?) k, if_pos hk]
    rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem allMs [] hk]
    rfl

  have h_cycLen_eq : ∀ i < nMs, ∀ j < nMs,
      (khTrieGet2 cycLenTrie i j).getD 0 = (khCyclesOfMatchings (getM i) (getM j)).length := by
    have h_inner : ∀ (i N2 : ℕ) (tr0 : KhNatTrie (KhNatTrie ℕ)) (i' j' : ℕ),
        let tr := (List.range N2).foldl (fun tr2 j =>
          khTrieSet2 tr2 i j (some (khCyclesOfMatchings (getM i) (getM j)).length)) tr0
        khTrieGet2 tr i' j' =
          if i' = i ∧ j' < N2 then some (khCyclesOfMatchings (getM i) (getM j')).length
          else khTrieGet2 tr0 i' j' := by
      intro i N2 tr0
      induction N2 with
      | zero => intro i' j'; simp
      | succ N2 ih =>
          intro i' j'
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h_get2_set2]
          by_cases h1 : i' = i ∧ j' = N2
          · rcases h1 with ⟨rfl, rfl⟩; simp
          · simp only [h1, ↓reduceIte, ih i' j']
            by_cases hi : i' = i
            · subst hi
              have hjN : j' ≠ N2 := fun h => h1 ⟨rfl, h⟩
              by_cases hj : j' < N2
              · have hj' : j' < N2 + 1 := by omega
                simp [hj, hj']
              · have hj' : ¬(j' < N2 + 1) := by omega
                simp [hj, hj']
            · simp [hi]
    have h_outer : ∀ (N1 : ℕ) (i' j' : ℕ),
        let tr := (List.range N1).foldl (fun tr1 i =>
          (List.range nMs).foldl (fun tr2 j =>
            khTrieSet2 tr2 i j (some (khCyclesOfMatchings (getM i) (getM j)).length)) tr1) .empty
        khTrieGet2 tr i' j' =
          if i' < N1 ∧ j' < nMs then some (khCyclesOfMatchings (getM i') (getM j')).length
          else none := by
      intro N1
      induction N1 with
      | zero => intro i' j'; simp [khTrieGet2, khTrieGet]
      | succ N1 ih =>
          intro i' j'
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [h_inner N1 nMs _ i' j', ih i' j']
          by_cases hiN : i' = N1
          · subst hiN
            by_cases hj : j' < nMs <;> simp [hj]
          · by_cases hi : i' < N1
            · have hi' : i' < N1 + 1 := by omega
              simp [hiN, hi, hi']
            · have hi' : ¬(i' < N1 + 1) := by omega
              simp [hiN, hi, hi']
    intro i hi j hj
    change (khTrieGet2 ((List.range nMs).foldl _ .empty) i j).getD 0 = _
    rw [h_outer nMs i j, if_pos ⟨hi, hj⟩]
    rfl

  have h_midTrie_spec : ∀ (ds : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      let tr := ds.foldl (fun tr d =>
        let aEnc := khEncodeInt d.h
        (List.range d.objs.length).foldl (fun tr' idx =>
          khTrieSet2 tr' aEnc idx (some (mIdxOf (d.objs.getD idx ([], 0)).1))) tr) .empty
      ∀ d ∈ ds, ∀ idx < d.objs.length,
        khTrieGet2 tr (khEncodeInt d.h) idx = some (mIdxOf (d.objs.getD idx ([], 0)).1) := by
    have h_in1 : ∀ (aEnc N : ℕ) (f : ℕ → ℕ) (tr0 : KhNatTrie (KhNatTrie ℕ)) (k idx : ℕ),
        let tr := (List.range N).foldl (fun tr' i => khTrieSet2 tr' aEnc i (some (f i))) tr0
        khTrieGet2 tr k idx =
          if k = aEnc ∧ idx < N then some (f idx) else khTrieGet2 tr0 k idx := by
      intro aEnc N f tr0
      induction N with
      | zero => intro k idx; simp
      | succ N ih =>
          intro k idx
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h_get2_set2]
          by_cases h1 : k = aEnc ∧ idx = N
          · rcases h1 with ⟨rfl, rfl⟩; simp
          · simp only [h1, ↓reduceIte, ih k idx]
            by_cases hk : k = aEnc
            · subst hk
              have hiN : idx ≠ N := fun h => h1 ⟨rfl, h⟩
              by_cases hi : idx < N
              · have hi' : idx < N + 1 := by omega
                simp [hi, hi']
              · have hi' : ¬(idx < N + 1) := by omega
                simp [hi, hi']
            · simp [hk]
    intro ds hpw
    induction ds using List.reverseRecOn with
    | nil => dsimp only; intro d hd; cases hd
    | append_singleton pref last ih =>
        rw [List.pairwise_append] at hpw
        obtain ⟨hpw_pref, _, hlt_cross⟩ := hpw
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        intro d hd idx hidx
        rw [h_in1 (khEncodeInt last.h) last.objs.length _ _ (khEncodeInt d.h) idx]
        rw [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd_pref | rfl
        · have hlt : d.h < last.h := hlt_cross d hd_pref last List.mem_cons_self
          have hne_enc : khEncodeInt d.h ≠ khEncodeInt last.h := fun heq => by
            have := h_enc_inj heq; omega
          rw [if_neg (fun h => hne_enc h.1)]
          exact ih hpw_pref d hd_pref idx hidx
        · rw [if_pos ⟨rfl, hidx⟩]

  have h_midL_lookup : ∀ (a : ℤ) (iL : ℕ), hL_lo ≤ a → a ≤ hL_hi →
      iL < (khGetObjs XL a).length →
      let midL := (khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0
      midL < nMs ∧ getM midL = ((khGetObjs XL a).getD iL ([], 0)).1 := by
    intro a iL hlo hhi hiL
    dsimp only
    have hne_o : khGetObjs XL a ≠ [] := by intro hem; simp [hem] at hiL
    let d : KhTangleDeg := ⟨a, khGetObjs XL a, khGetDiff XL a⟩
    have hd_XL : d ∈ XL.degs := (h_wf_mem_iff XL h_XL_wf d).mpr ⟨rfl, Or.inl hne_o⟩
    have hd_degsL : d ∈ degsL := List.mem_filter.mpr ⟨hd_XL,
      Bool.and_eq_true_iff.mpr ⟨(h_intLe hL_lo a).mpr hlo, (h_intLe a hL_hi).mpr hhi⟩⟩
    have hP_midL : P.midLTrie = degsL.foldl (fun tr d =>
        let aEnc := khEncodeInt d.h
        (List.range d.objs.length).foldl (fun tr' idx =>
          khTrieSet2 tr' aEnc idx (some (mIdxOf (d.objs.getD idx ([], 0)).1))) tr) .empty := rfl
    have hget : khTrieGet2 P.midLTrie (khEncodeInt a) iL =
        some (mIdxOf (d.objs.getD iL ([], 0)).1) := by
      rw [hP_midL]
      exact h_midTrie_spec degsL (hPw_XL.filter _) d hd_degsL iL hiL
    rw [hget]
    dsimp only [Option.getD]
    have hM_in : (d.objs.getD iL ([], 0)).1 ∈ allMs :=
      h_allMs_mem d (List.mem_append_left degsR hd_degsL) iL hiL
    obtain ⟨hlt, heq⟩ := h_mIdx_spec _ hM_in
    exact ⟨hlt, (h_getM_eq _ hlt).trans heq⟩

  have h_midR_lookup : ∀ (b : ℤ) (iR : ℕ),
      iR < (khGetObjs XR b).length →
      let midR := (khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0
      midR < nMs ∧ getM midR = ((khGetObjs XR b).getD iR ([], 0)).1 := by
    intro b iR hiR
    dsimp only
    have hne_o : khGetObjs XR b ≠ [] := by intro hem; simp [hem] at hiR
    let d : KhTangleDeg := ⟨b, khGetObjs XR b, khGetDiff XR b⟩
    have hd_XR : d ∈ degsR := (h_wf_mem_iff XR h_XR_wf d).mpr ⟨rfl, Or.inl hne_o⟩
    have hP_midR : P.midRTrie = degsR.foldl (fun tr d =>
        let aEnc := khEncodeInt d.h
        (List.range d.objs.length).foldl (fun tr' idx =>
          khTrieSet2 tr' aEnc idx (some (mIdxOf (d.objs.getD idx ([], 0)).1))) tr) .empty := rfl
    have hget : khTrieGet2 P.midRTrie (khEncodeInt b) iR =
        some (mIdxOf (d.objs.getD iR ([], 0)).1) := by
      rw [hP_midR]
      exact h_midTrie_spec degsR hPw_XR d hd_XR iR hiR
    rw [hget]
    dsimp only [Option.getD]
    have hM_in : (d.objs.getD iR ([], 0)).1 ∈ allMs :=
      h_allMs_mem d (List.mem_append_right degsL hd_XR) iR hiR
    obtain ⟨hlt, heq⟩ := h_mIdx_spec _ hM_in
    exact ⟨hlt, (h_getM_eq _ hlt).trans heq⟩

  
  have h_nodup_flatMap : ∀ {α β : Type} (xs : List α) (f : α → List β),
      xs.Nodup → (∀ x ∈ xs, (f x).Nodup) →
      (∀ x1 ∈ xs, ∀ x2 ∈ xs, ∀ y, y ∈ f x1 → y ∈ f x2 → x1 = x2) →
      (xs.flatMap f).Nodup := by
    intro α β xs f
    induction xs with
    | nil => intro _ _ _; simp
    | cons x xs ih =>
        intro hnd hf hdisj
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hf x List.mem_cons_self,
          ih hnd.2 (fun z hz => hf z (List.mem_cons_of_mem x hz))
            (fun z1 hz1 z2 hz2 y hy1 hy2 =>
              hdisj z1 (List.mem_cons_of_mem x hz1) z2 (List.mem_cons_of_mem x hz2) y hy1 hy2),
          ?_⟩
        intro y hyx z hyxs heq
        subst heq
        rw [List.mem_flatMap] at hyxs
        obtain ⟨x2, hx2, hy2⟩ := hyxs
        have hxx2 := hdisj x List.mem_cons_self x2 (List.mem_cons_of_mem x hx2) y hyx hy2
        subst hxx2
        exact hnd.1 hx2

  have h_genList_nodup : ∀ h : ℤ, (cpucPairGenList XL XR q h).Nodup := by
    intro h
    unfold cpucPairGenList
    have hXL_nd : XL.degs.Nodup := by
      have : Std.Irrefl (fun d1 d2 : KhTangleDeg => d1.h < d2.h) := ⟨fun d hd => lt_irrefl d.h hd⟩
      exact hPw_XL.nodup
    have hXL_h_inj : ∀ d1 ∈ XL.degs, ∀ d2 ∈ XL.degs, d1.h = d2.h → d1 = d2 := by
      intro d1 hd1 d2 hd2 heq
      have hf1 := h_pw_find XL.degs d1 hPw_XL hd1
      have hf2 := h_pw_find XL.degs d2 hPw_XL hd2
      rw [heq] at hf1
      exact Option.some.inj (hf1.symm.trans hf2)
    apply h_nodup_flatMap XL.degs _ hXL_nd
    · intro dL _
      apply h_nodup_flatMap (List.range dL.objs.length) _ List.nodup_range
      · intro iL _
        apply h_nodup_flatMap (List.range (khGetObjs XR (h - dL.h)).length) _ List.nodup_range
        · intro iR _
          apply List.Nodup.filterMap _ List.nodup_range
          intro b1 b2 g hb1 hb2
          simp only [Option.mem_def] at hb1 hb2
          split_ifs at hb1 hb2
          injection hb1 with hg1; injection hb2 with hg2
          have := hg1.trans hg2.symm; simp at this; exact this
        · intro iR1 _ iR2 _ g hg1 hg2
          rw [List.mem_filterMap] at hg1 hg2
          obtain ⟨_, _, hb1⟩ := hg1; obtain ⟨_, _, hb2⟩ := hg2
          split_ifs at hb1 hb2
          injection hb1 with hg1'; injection hb2 with hg2'
          have := hg1'.trans hg2'.symm; simp at this; exact this.1
      · intro iL1 _ iL2 _ g hg1 hg2
        rw [List.mem_flatMap] at hg1 hg2
        obtain ⟨_, _, hg1⟩ := hg1; obtain ⟨_, _, hg2⟩ := hg2
        rw [List.mem_filterMap] at hg1 hg2
        obtain ⟨_, _, hb1⟩ := hg1; obtain ⟨_, _, hb2⟩ := hg2
        split_ifs at hb1 hb2
        injection hb1 with hg1'; injection hb2 with hg2'
        have := hg1'.trans hg2'.symm; simp at this; exact this.1
    · intro d1 hd1 d2 hd2 g hg1 hg2
      rw [List.mem_flatMap] at hg1 hg2
      obtain ⟨_, _, hg1⟩ := hg1; obtain ⟨_, _, hg2⟩ := hg2
      rw [List.mem_flatMap] at hg1 hg2
      obtain ⟨_, _, hg1⟩ := hg1; obtain ⟨_, _, hg2⟩ := hg2
      rw [List.mem_filterMap] at hg1 hg2
      obtain ⟨_, _, hb1⟩ := hg1; obtain ⟨_, _, hb2⟩ := hg2
      split_ifs at hb1 hb2
      injection hb1 with hg1'; injection hb2 with hg2'
      have := hg1'.trans hg2'.symm
      have hh : d1.h = d2.h := by injection this
      exact hXL_h_inj d1 hd1 d2 hd2 hh

  have h_genList_mem : ∀ (h : ℤ) (g : CpucPairGen),
      g ∈ cpucPairGenList XL XR q h →
      g.1 + g.2.2.1 = h ∧
      g.2.1 < (khGetObjs XL g.1).length ∧
      g.2.2.2.1 < (khGetObjs XR g.2.2.1).length ∧
      g.2.2.2.2 < 1 <<< (khCyclesOfMatchings
        (((khGetObjs XL g.1).getD g.2.1 ([], 0)).1)
        (((khGetObjs XR g.2.2.1).getD g.2.2.2.1 ([], 0)).1)).length := by
    intro h g hg
    unfold cpucPairGenList at hg
    rw [List.mem_flatMap] at hg; obtain ⟨dL, hdL, hg⟩ := hg
    have hdL_o : dL.objs = khGetObjs XL dL.h := by
      obtain ⟨heq, _⟩ := (h_wf_mem_iff XL h_XL_wf dL).mp hdL
      conv_lhs => rw [heq]
    rw [List.mem_flatMap] at hg; obtain ⟨iL, hiL, hg⟩ := hg
    rw [List.mem_flatMap] at hg; obtain ⟨iR, hiR, hg⟩ := hg
    rw [List.mem_filterMap] at hg; obtain ⟨bits, hbits, hg⟩ := hg
    split_ifs at hg
    injection hg with hgeq
    subst hgeq
    simp only [List.mem_range] at hiL hiR hbits
    rw [hdL_o] at hiL hbits
    dsimp only
    exact ⟨by omega, hiL, hiR, hbits⟩

  let pairBitsGen (a : ℤ) (iL : ℕ) (ML : KhMatching) (qL : ℤ)
      (b : ℤ) (iR : ℕ) (MR : KhMatching) (qR : ℤ) : List CpucPairGen :=
    let c := (khCyclesOfMatchings ML MR).length
    (List.range (1 <<< c)).filterMap (fun bits =>
      if khIntEq (qL + qR + 2 * (khPopcount bits : ℤ) - (c : ℤ)) q then
        some (a, iL, b, iR, bits)
      else none)

  let blockLR (a : ℤ) (objsL : List (KhMatching × ℤ))
      (b : ℤ) (objsR : List (KhMatching × ℤ)) : List CpucPairGen :=
    (List.range objsL.length).flatMap (fun iL =>
      let (ML, qL) := objsL.getD iL ([], 0)
      (List.range objsR.length).flatMap (fun iR =>
        let (MR, qR) := objsR.getD iR ([], 0)
        pairBitsGen a iL ML qL b iR MR qR))

  have h_filter_flatMap_eq : ∀ {α β : Type} (xs : List α) (p : α → Bool) (f : α → List β),
      (∀ x ∈ xs, p x = false → f x = []) →
      (xs.filter p).flatMap f = xs.flatMap f := by
    intro α β xs p f
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro hemp
        cases hpx : p x
        · simp [List.filter_cons, hpx, hemp x List.mem_cons_self hpx,
            ih (fun z hz => hemp z (List.mem_cons_of_mem x hz))]
        · simp [List.filter_cons, hpx, ih (fun z hz => hemp z (List.mem_cons_of_mem x hz))]

  have h_slotList_degsL : ∀ s < 3,
      slotList s = degsL.flatMap (fun dL =>
        let hs := iMid - 1 + (s : ℤ)
        blockLR dL.h dL.objs (hs - dL.h) (khGetObjs XR (hs - dL.h))) := by
    intro s hs_lt
    symm
    apply h_filter_flatMap_eq XL.degs (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)
    intro dL _ hp_false
    let hs := iMid - 1 + (s : ℤ)
    have h_oR_emp : khGetObjs XR (hs - dL.h) = [] := by
      by_contra hne
      let dR : KhTangleDeg := ⟨hs - dL.h, khGetObjs XR (hs - dL.h), khGetDiff XR (hs - dL.h)⟩
      have hdR : dR ∈ XR.degs := (h_wf_mem_iff XR h_XR_wf dR).mpr ⟨rfl, Or.inl hne⟩
      obtain ⟨hb_lo, hb_hi⟩ := h_suppR dR hdR
      have hdL_lo : hL_lo ≤ dL.h := by change minHR ≤ hs - dL.h at hb_lo; change hs - dL.h ≤ maxHR at hb_hi; omega
      have hdL_hi : dL.h ≤ hL_hi := by change minHR ≤ hs - dL.h at hb_lo; change hs - dL.h ≤ maxHR at hb_hi; omega
      have hp_true : (khIntLe hL_lo dL.h && khIntLe dL.h hL_hi) = true :=
        Bool.and_eq_true_iff.mpr ⟨(h_intLe hL_lo dL.h).mpr hdL_lo, (h_intLe dL.h hL_hi).mpr hdL_hi⟩
      rw [hp_true] at hp_false; cases hp_false
    dsimp only [blockLR]
    rw [h_oR_emp]
    simp

  
  have h_bits_fold : ∀ (xs : List ℕ) (p : ℕ → Bool) (baseGid : ℕ),
      xs.Nodup →
      let res := xs.foldl (fun (cnt, bm) bits =>
        if p bits then (cnt + 1, khTrieSet bm bits (some (baseGid + cnt)))
        else (cnt, bm)) (0, .empty)
      let ys := xs.filter p
      res.1 = ys.length ∧
      (∀ bits, bits ∉ xs → khTrieGet res.2 bits = none) ∧
      (∀ bits gid, khTrieGet res.2 bits = some gid ↔
        ∃ idx : ℕ, ∃ hidx : idx < ys.length, gid = baseGid + idx ∧ ys[idx]'hidx = bits) := by
    intro xs p baseGid
    induction xs using List.reverseRecOn with
    | nil =>
        intro _
        refine ⟨rfl, fun _ _ => rfl, fun bits gid => ?_⟩
        simp [khTrieGet]
    | append_singleton pref x ih =>
        intro hnd
        dsimp only
        rw [List.nodup_append] at hnd
        obtain ⟨hnd_pref, _, hdisj⟩ := hnd
        have hx_not_pref : x ∉ pref := fun hx => hdisj x hx x List.mem_cons_self rfl
        have ih' := ih hnd_pref
        dsimp only at ih'
        obtain ⟨hlen, h_out, h_get⟩ := ih'
        by_cases hpx_t : p x = true
        · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
            List.filter_cons, List.filter_nil, hpx_t, ↓reduceIte, List.length_append,
            List.length_singleton]
          refine ⟨by omega, ?_, ?_⟩
          · intro bits hbits
            have hne_x : bits ≠ x := fun heq => hbits (by simp [heq])
            rw [h_get_set, if_neg hne_x]
            exact h_out bits (fun hb => hbits (List.mem_append_left [x] hb))
          · intro bits gid
            rw [h_get_set]
            by_cases hbx : bits = x
            · subst hbx
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · intro hgid; subst hgid
                refine ⟨(pref.filter p).length, by simp, by omega, ?_⟩
                exact List.getElem_append_right (le_refl _) |>.trans (by simp)
              · rintro ⟨idx, hidx, hgid, hval⟩
                by_cases hlt : idx < (pref.filter p).length
                · exfalso
                  rw [List.getElem_append_left hlt] at hval
                  have h_in_ys : (pref.filter p)[idx] ∈ pref.filter p := List.getElem_mem hlt
                  exact hx_not_pref (List.mem_of_mem_filter (hval ▸ h_in_ys))
                · omega
            · simp only [hbx, ↓reduceIte, h_get bits gid]
              constructor
              · rintro ⟨idx, hidx, hgid, hval⟩
                refine ⟨idx, by omega, hgid, ?_⟩
                rw [List.getElem_append_left hidx]; exact hval
              · rintro ⟨idx, hidx, hgid, hval⟩
                by_cases hlt : idx < (pref.filter p).length
                · rw [List.getElem_append_left hlt] at hval
                  exact ⟨idx, hlt, hgid, hval⟩
                · exfalso
                  have heq_idx : idx = (pref.filter p).length := by omega
                  subst heq_idx
                  have hval' : (pref.filter p ++ [x])[(pref.filter p).length] = x :=
                    List.getElem_append_right (le_refl _) |>.trans (by simp)
                  rw [hval'] at hval
                  exact hbx hval.symm
        · have hpx_f : p x = false := Bool.eq_false_iff.mpr hpx_t
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
            List.filter_cons, List.filter_nil, hpx_f, Bool.false_eq_true, ↓reduceIte,
            List.append_nil]
          refine ⟨hlen, ?_, h_get⟩
          intro bits hbits
          exact h_out bits (fun hb => hbits (List.mem_append_left [x] hb))

  let accOf (acc0 acc1 acc2 : List CpucPairGen) (s : ℕ) : List CpucPairGen :=
    if s = 0 then acc0 else if s = 1 then acc1 else acc2

  let PreInv (st : (ℕ × ℕ × ℕ) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
      List (ℤ × ℕ × ℤ × ℕ))
      (acc0 acc1 acc2 : List CpucPairGen) : Prop :=
    let ((c0, c1, c2), pTr, actRev) := st
    c0 = acc0.length ∧ c1 = acc1.length ∧ c2 = acc2.length ∧
    (∀ (a : ℤ) (iL : ℕ) (b : ℤ) (iR s : ℕ) (bMap : KhNatTrie ℕ),
      khTrieGet4 pTr (khEncodeInt a) iL (khEncodeInt b) iR = some (s, bMap) →
      s < 3 ∧ a + b = iMid - 1 + (s : ℤ) ∧
      hL_lo ≤ a ∧ a ≤ hL_hi ∧
      iL < (khGetObjs XL a).length ∧ iR < (khGetObjs XR b).length ∧
      ∃ bits gid, khTrieGet bMap bits = some gid) ∧
    (∀ s < 3, ∀ (a : ℤ) (iL : ℕ) (b : ℤ) (iR bits gid : ℕ),
      (∃ bMap : KhNatTrie ℕ,
        khTrieGet4 pTr (khEncodeInt a) iL (khEncodeInt b) iR = some (s, bMap) ∧
        khTrieGet bMap bits = some gid) ↔
      (gid < (accOf acc0 acc1 acc2 s).length ∧
        (accOf acc0 acc1 acc2 s).getD gid (0, 0, 0, 0, 0) = (a, iL, b, iR, bits))) ∧
    actRev.Nodup ∧
    (∀ quad : ℤ × ℕ × ℤ × ℕ,
      quad ∈ actRev ↔
        ∃ s < 2, ∃ bMap : KhNatTrie ℕ,
          khTrieGet4 pTr (khEncodeInt quad.1) quad.2.1
            (khEncodeInt quad.2.2.1) quad.2.2.2 = some (s, bMap))

  have h_preInv_init : PreInv (((0, 0, 0), .empty, [])) [] [] [] := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, List.nodup_nil, ?_⟩
    · intro a iL b iR s bMap hget
      simp [khTrieGet4, khTrieGet2, khTrieGet] at hget
    · intro s _ a iL b iR bits gid
      have hlen0 : (accOf [] [] [] s).length = 0 := by dsimp [accOf]; split_ifs <;> rfl
      rw [hlen0]
      simp [khTrieGet4, khTrieGet2, khTrieGet]
    · intro quad; simp [khTrieGet4, khTrieGet2, khTrieGet]

  have h_step_one_pair :
      ∀ (st : (ℕ × ℕ × ℕ) ×
          KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
          List (ℤ × ℕ × ℤ × ℕ))
        (acc0 acc1 acc2 : List CpucPairGen)
        (a : ℤ) (iL : ℕ) (b : ℤ) (iR degSlot : ℕ),
      PreInv st acc0 acc1 acc2 →
      degSlot < 3 →
      a + b = iMid - 1 + (degSlot : ℤ) →
      hL_lo ≤ a → a ≤ hL_hi →
      iL < (khGetObjs XL a).length →
      iR < (khGetObjs XR b).length →
      (∀ s < 3, ∀ g ∈ accOf acc0 acc1 acc2 s, (g.1, g.2.1, g.2.2.1, g.2.2.2.1) ≠ (a, iL, b, iR)) →
      let (ML, qL) := (khGetObjs XL a).getD iL ([], 0)
      let (MR, qR) := (khGetObjs XR b).getD iR ([], 0)
      let midL := (khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0
      let midR := (khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0
      let c := (khTrieGet2 cycLenTrie midL midR).getD 0
      let ((c0, c1, c2), pTr, actRev) := st
      let twoPop : ℤ := q - qL - qR + (c : ℤ)
      let st' :=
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
             khTrieSet4 pTr (khEncodeInt a) iL (khEncodeInt b) iR (some (degSlot, bMap)),
             if Nat.blt degSlot 2 then (a, iL, b, iR) :: actRev else actRev)
      let gs := pairBitsGen a iL ML qL b iR MR qR
      PreInv st'
        (if degSlot = 0 then acc0 ++ gs else acc0)
        (if degSlot = 1 then acc1 ++ gs else acc1)
        (if degSlot = 2 then acc2 ++ gs else acc2) := by
    intro st acc0 acc1 acc2 a iL b iR degSlot hInv hSlot hab hlo hhi hiL hiR hFresh
    rcases st with ⟨⟨c0, c1, c2⟩, pTr, actRev⟩
    obtain ⟨hc0, hc1, hc2, hDom, hGid, hActNd, hActMem⟩ := hInv
    let ML := ((khGetObjs XL a).getD iL ([], 0)).1
    let qL := ((khGetObjs XL a).getD iL ([], 0)).2
    let MR := ((khGetObjs XR b).getD iR ([], 0)).1
    let qR := ((khGetObjs XR b).getD iR ([], 0)).2
    obtain ⟨hmidL_lt, hmidL_eq⟩ := h_midL_lookup a iL hlo hhi hiL
    obtain ⟨hmidR_lt, hmidR_eq⟩ := h_midR_lookup b iR hiR
    have hc_eq : (khTrieGet2 cycLenTrie
        ((khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0)
        ((khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0)).getD 0 =
        (khCyclesOfMatchings ML MR).length := by
      rw [h_cycLen_eq _ hmidL_lt _ hmidR_lt, hmidL_eq, hmidR_eq]
    set c := (khCyclesOfMatchings ML MR).length
    have hpTr_none : khTrieGet4 pTr (khEncodeInt a) iL (khEncodeInt b) iR = none := by
      cases hget : khTrieGet4 pTr (khEncodeInt a) iL (khEncodeInt b) iR with
      | none => rfl
      | some sb =>
          exfalso
          rcases sb with ⟨s, bMap⟩
          obtain ⟨hs3, _, _, _, _, _, bits, gid, hb⟩ := hDom a iL b iR s bMap hget
          obtain ⟨hgid_lt, hgid_eq⟩ := (hGid s hs3 a iL b iR bits gid).mp ⟨bMap, hget, hb⟩
          rw [List.getD_eq_getElem _ _ hgid_lt] at hgid_eq
          have hmem : (a, iL, b, iR, bits) ∈ accOf acc0 acc1 acc2 s :=
            hgid_eq ▸ List.getElem_mem hgid_lt
          exact hFresh s hs3 (a, iL, b, iR, bits) hmem rfl
    have hquad_not_act : (a, iL, b, iR) ∉ actRev := by
      intro hmem
      obtain ⟨s, _, bMap, hget⟩ := (hActMem (a, iL, b, iR)).mp hmem
      rw [hpTr_none] at hget; cases hget
    let twoPop : ℤ := q - qL - qR + (c : ℤ)
    let gs := pairBitsGen a iL ML qL b iR MR qR
    have h_unchanged : gs = [] →
        PreInv (((c0, c1, c2), pTr, actRev))
          (if degSlot = 0 then acc0 ++ gs else acc0)
          (if degSlot = 1 then acc1 ++ gs else acc1)
          (if degSlot = 2 then acc2 ++ gs else acc2) := by
      intro hgs
      rw [hgs]; simp only [List.append_nil, ite_self]
      exact ⟨hc0, hc1, hc2, hDom, hGid, hActNd, hActMem⟩
    dsimp only
    rw [hc_eq]
    cases hguard : (!khIntNonneg twoPop || !khIntLe twoPop (2 * (c : ℤ)) || !khIntEven twoPop)
    · 
      have hguard' : khIntNonneg twoPop = true ∧ khIntLe twoPop (2 * (c : ℤ)) = true ∧
          khIntEven twoPop = true := by
        cases h1 : khIntNonneg twoPop <;> cases h2 : khIntLe twoPop (2 * (c : ℤ)) <;>
          cases h3 : khIntEven twoPop <;> simp [h1, h2, h3] at hguard
        exact ⟨rfl, rfl, rfl⟩
      have htp_nn : 0 ≤ twoPop := (h_intNonneg twoPop).mp hguard'.1
      have htp_ev : Even twoPop := (h_intEven twoPop).mp hguard'.2.2
      let reqPop : ℕ := twoPop.toNat >>> 1
      have h_reqPop : 2 * (reqPop : ℤ) = twoPop := by
        obtain ⟨k, hk⟩ := htp_ev
        have h_shr : reqPop = twoPop.toNat / 2 := by
          simp [reqPop, Nat.shiftRight_eq_div_pow]
        omega
      have h_pred_eq : ∀ bits : ℕ,
          Nat.beq (khPopcount bits) reqPop =
            khIntEq (qL + qR + 2 * (khPopcount bits : ℤ) - (c : ℤ)) q := by
        intro bits
        cases hb : Nat.beq (khPopcount bits) reqPop
        · symm; rw [h_intEq_f]; intro heq
          have h1 : khPopcount bits = reqPop := by omega
          simp [h1] at hb
        · symm; rw [h_intEq]
          have h1 : khPopcount bits = reqPop := Nat.eq_of_beq_eq_true hb
          omega
      set ys := (List.range (1 <<< c)).filter (fun bits => Nat.beq (khPopcount bits) reqPop)
      have h_gs_ys : gs = ys.map (fun bits => (a, iL, b, iR, bits)) := by
        change (List.range (1 <<< c)).filterMap (fun bits =>
            if khIntEq (qL + qR + 2 * (khPopcount bits : ℤ) - (c : ℤ)) q then
              some (a, iL, b, iR, bits)
            else none) =
          ((List.range (1 <<< c)).filter (fun bits => Nat.beq (khPopcount bits) reqPop)).map
            (fun bits => (a, iL, b, iR, bits))
        clear *- h_pred_eq
        induction (List.range (1 <<< c)) with
        | nil => rfl
        | cons bt bts ih =>
            cases hb : Nat.beq (khPopcount bt) reqPop
            · have hq : khIntEq (qL + qR + 2 * (khPopcount bt : ℤ) - (c : ℤ)) q = false :=
                (h_pred_eq bt).symm.trans hb
              simp [List.filterMap, List.filter, hb, hq, ih]
            · have hq : khIntEq (qL + qR + 2 * (khPopcount bt : ℤ) - (c : ℤ)) q = true :=
                (h_pred_eq bt).symm.trans hb
              simp [List.filterMap, List.filter, hb, hq, ih]
      let baseGid : ℕ := if Nat.beq degSlot 0 then c0 else if Nat.beq degSlot 1 then c1 else c2
      have hbase_eq : baseGid = (accOf acc0 acc1 acc2 degSlot).length := by
        rcases (by omega : degSlot = 0 ∨ degSlot = 1 ∨ degSlot = 2) with rfl | rfl | rfl <;>
          simp [baseGid, accOf, hc0, hc1, hc2]
      let foldRes := (List.range (1 <<< c)).foldl (fun (cnt, bm) bits =>
        if Nat.beq (khPopcount bits) reqPop then
          (cnt + 1, khTrieSet bm bits (some (baseGid + cnt)))
        else (cnt, bm)) (0, .empty)
      have hbf := h_bits_fold (List.range (1 <<< c))
        (fun bits => Nat.beq (khPopcount bits) reqPop) baseGid List.nodup_range
      dsimp only at hbf
      obtain ⟨h_added_eq, _, h_bm_get⟩ := hbf
      change foldRes.1 = ys.length at h_added_eq
      change ∀ bits gid, khTrieGet foldRes.2 bits = some gid ↔
        ∃ idx : ℕ, ∃ hidx : idx < ys.length, gid = baseGid + idx ∧ ys[idx]'hidx = bits at h_bm_get
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hadd0 : Nat.beq foldRes.1 0
      · 
        have h_ys_pos : 0 < ys.length := by
          rw [← h_added_eq]
          exact Nat.pos_of_ne_zero (fun h => by simp [h] at hadd0)
        simp only [Bool.false_eq_true, ↓reduceIte]
        let acc0' := if degSlot = 0 then acc0 ++ gs else acc0
        let acc1' := if degSlot = 1 then acc1 ++ gs else acc1
        let acc2' := if degSlot = 2 then acc2 ++ gs else acc2
        have h_accOf_eq : ∀ s < 3,
            accOf acc0' acc1' acc2' s =
              if s = degSlot then accOf acc0 acc1 acc2 s ++ gs else accOf acc0 acc1 acc2 s := by
          intro s hs3
          rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
            rcases (by omega : degSlot = 0 ∨ degSlot = 1 ∨ degSlot = 2) with rfl | rfl | rfl <;>
            simp [accOf, acc0', acc1', acc2']
        have h_gs_len : gs.length = ys.length := by rw [h_gs_ys, List.length_map]
        let newCounts :=
          if Nat.beq degSlot 0 then (c0 + foldRes.1, c1, c2)
          else if Nat.beq degSlot 1 then (c0, c1 + foldRes.1, c2)
          else (c0, c1, c2 + foldRes.1)
        have hnc0 : newCounts.1 = acc0'.length := by
          rcases (by omega : degSlot = 0 ∨ degSlot = 1 ∨ degSlot = 2) with rfl | rfl | rfl
          · change c0 + foldRes.1 = (acc0 ++ gs).length
            rw [List.length_append, hc0, h_added_eq, h_gs_len]
          · change c0 = acc0.length; exact hc0
          · change c0 = acc0.length; exact hc0
        have hnc1 : newCounts.2.1 = acc1'.length := by
          rcases (by omega : degSlot = 0 ∨ degSlot = 1 ∨ degSlot = 2) with rfl | rfl | rfl
          · change c1 = acc1.length; exact hc1
          · change c1 + foldRes.1 = (acc1 ++ gs).length
            rw [List.length_append, hc1, h_added_eq, h_gs_len]
          · change c1 = acc1.length; exact hc1
        have hnc2 : newCounts.2.2 = acc2'.length := by
          rcases (by omega : degSlot = 0 ∨ degSlot = 1 ∨ degSlot = 2) with rfl | rfl | rfl
          · change c2 = acc2.length; exact hc2
          · change c2 = acc2.length; exact hc2
          · change c2 + foldRes.1 = (acc2 ++ gs).length
            rw [List.length_append, hc2, h_added_eq, h_gs_len]
        refine ⟨hnc0, hnc1, hnc2, ?_, ?_, ?_, ?_⟩
        · intro a' iL' b' iR' s' bMap' hget'
          rw [h_get4_set4] at hget'
          by_cases hkeys : khEncodeInt a' = khEncodeInt a ∧ iL' = iL ∧
              khEncodeInt b' = khEncodeInt b ∧ iR' = iR
          · rw [if_pos hkeys] at hget'
            injection hget' with hsb; injection hsb with hs_eq hbm_eq
            subst s' bMap'
            have ha_eq : a' = a := h_enc_inj hkeys.1
            have hb_eq : b' = b := h_enc_inj hkeys.2.2.1
            have hiL_eq : iL' = iL := hkeys.2.1
            have hiR_eq : iR' = iR := hkeys.2.2.2
            subst a' b' iL' iR'
            refine ⟨hSlot, hab, hlo, hhi, hiL, hiR, ys[0]'h_ys_pos, baseGid, ?_⟩
            exact (h_bm_get (ys[0]'h_ys_pos) baseGid).mpr ⟨0, h_ys_pos, by omega, rfl⟩
          · rw [if_neg hkeys] at hget'
            exact hDom a' iL' b' iR' s' bMap' hget'
        · intro s' hs3 a' iL' b' iR' bits' gid'
          rw [h_accOf_eq s' hs3, h_get4_set4]
          have hkeys_iff : (khEncodeInt a' = khEncodeInt a ∧ iL' = iL ∧
              khEncodeInt b' = khEncodeInt b ∧ iR' = iR) ↔
              (a', iL', b', iR') = (a, iL, b, iR) := by
            constructor
            · rintro ⟨h1, h2, h3, h4⟩
              rw [h_enc_inj h1, h2, h_enc_inj h3, h4]
            · intro h; injection h with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
              subst a' iL' b' iR'; exact ⟨rfl, rfl, rfl, rfl⟩
          by_cases hquad_eq : (a', iL', b', iR') = (a, iL, b, iR)
          · injection hquad_eq with ha' hrest
            injection hrest with hiL' hrest2
            injection hrest2 with hb' hiR'
            subst a' iL' b' iR'
            simp only [true_and, ↓reduceIte]
            by_cases hs_eq : s' = degSlot
            · subst s'
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left']
              rw [h_bm_get bits' gid', List.length_append, h_gs_len, ← hbase_eq]
              constructor
              · rintro ⟨idx, hidx, rfl, hval⟩
                refine ⟨by omega, ?_⟩
                rw [List.getD_eq_getElem _ _ (by rw [List.length_append, h_gs_len]; omega)]
                rw [List.getElem_append_right (by rw [← hbase_eq]; omega)]; simp only [← hbase_eq]
                have hsub : baseGid + idx - baseGid = idx := by omega
                simp only [hsub, h_gs_ys, List.getElem_map, hval]
              · rintro ⟨hgid_lt, hgid_eq⟩
                rw [List.getD_eq_getElem _ _ (by rw [List.length_append, h_gs_len]; omega)] at hgid_eq
                by_cases hlt_base : gid' < baseGid
                · exfalso
                  have hlt_acc : gid' < (accOf acc0 acc1 acc2 degSlot).length := by
                    rw [← hbase_eq]; exact hlt_base
                  rw [List.getElem_append_left hlt_acc] at hgid_eq
                  have hmem := hgid_eq ▸ List.getElem_mem hlt_acc
                  exact hFresh degSlot hs3 (a, iL, b, iR, bits') hmem rfl
                · have hidx_lt : gid' - baseGid < ys.length := by omega
                  refine ⟨gid' - baseGid, hidx_lt, by omega, ?_⟩
                  have hge : (accOf acc0 acc1 acc2 degSlot).length ≤ gid' := by rw [← hbase_eq]; omega
                  rw [List.getElem_append_right hge] at hgid_eq
                  simpa only [← hbase_eq, h_gs_ys, List.getElem_map, Prod.mk.injEq, true_and] using hgid_eq
            · simp only [hs_eq, ↓reduceIte]
              have hs_ne : degSlot ≠ s' := Ne.symm hs_eq
              simp only [Option.some.injEq, Prod.mk.injEq, hs_ne, false_and, exists_false, false_iff, not_and]
              intro hgid_lt hgid_eq
              rw [List.getD_eq_getElem _ _ hgid_lt] at hgid_eq
              exact hFresh s' hs3 (a, iL, b, iR, bits') (hgid_eq ▸ List.getElem_mem hgid_lt) rfl
          · have hkeys_f : ¬(khEncodeInt a' = khEncodeInt a ∧ iL' = iL ∧
                khEncodeInt b' = khEncodeInt b ∧ iR' = iR) :=
              fun hk => hquad_eq (hkeys_iff.mp hk)
            simp only [hkeys_f, ↓reduceIte, hGid s' hs3 a' iL' b' iR' bits' gid']
            by_cases hs_eq : s' = degSlot
            · subst s'
              simp only [↓reduceIte, List.length_append]
              constructor
              · rintro ⟨hgid_lt, hgid_eq⟩
                refine ⟨by omega, ?_⟩
                rw [List.getD_eq_getElem _ _ hgid_lt] at hgid_eq
                rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hgid_lt]
                exact hgid_eq
              · rintro ⟨hgid_lt, hgid_eq⟩
                rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; exact hgid_lt)] at hgid_eq
                by_cases hlt : gid' < (accOf acc0 acc1 acc2 degSlot).length
                · rw [List.getElem_append_left hlt] at hgid_eq
                  exact ⟨hlt, by rw [List.getD_eq_getElem _ _ hlt]; exact hgid_eq⟩
                · exfalso
                  have hge : (accOf acc0 acc1 acc2 degSlot).length ≤ gid' := by omega
                  rw [List.getElem_append_right hge] at hgid_eq
                  have hlt_gs : gid' - (accOf acc0 acc1 acc2 degSlot).length < ys.length := by
                    rw [h_gs_len] at hgid_lt; omega
                  simp only [h_gs_ys] at hgid_eq
                  have h_elem : (ys.map (fun bits => (a, iL, b, iR, bits)))[gid' - (accOf acc0 acc1 acc2 degSlot).length]'(by rw [List.length_map]; exact hlt_gs) =
                      (a, iL, b, iR, ys[gid' - (accOf acc0 acc1 acc2 degSlot).length]'hlt_gs) := List.getElem_map _
                  rw [h_elem] at hgid_eq
                  injection hgid_eq with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4; injection h4 with h4 _
                  exact hquad_eq (by rw [h1, h2, h3, h4])
            · simp [hs_eq]
        · by_cases hslt2 : degSlot < 2
          · have hblt : Nat.blt degSlot 2 = true := Nat.blt_eq.mpr hslt2
            simp only [hblt, ↓reduceIte, List.nodup_cons]
            exact ⟨hquad_not_act, hActNd⟩
          · have hblt : Nat.blt degSlot 2 = false := by
              rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; exact hslt2
            simp [hblt, hActNd]
        · intro quad
          rcases quad with ⟨qa, qiL, qb, qiR⟩
          rw [h_get4_set4]
          have hkeys_iff : (khEncodeInt qa = khEncodeInt a ∧ qiL = iL ∧
              khEncodeInt qb = khEncodeInt b ∧ qiR = iR) ↔
              (qa, qiL, qb, qiR) = (a, iL, b, iR) := by
            constructor
            · rintro ⟨h1, h2, h3, h4⟩; rw [h_enc_inj h1, h2, h_enc_inj h3, h4]
            · intro h; injection h with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
              subst qa qiL qb qiR; exact ⟨rfl, rfl, rfl, rfl⟩
          by_cases hqeq : (qa, qiL, qb, qiR) = (a, iL, b, iR)
          · injection hqeq with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
            subst qa qiL qb qiR
            simp only [true_and, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
            by_cases hslt2 : degSlot < 2
            · have hblt : Nat.blt degSlot 2 = true := Nat.blt_eq.mpr hslt2
              simp only [hblt, ↓reduceIte, List.mem_cons, true_or, true_iff]
              exact ⟨degSlot, hslt2, foldRes.2, rfl, rfl⟩
            · have hblt : Nat.blt degSlot 2 = false := by
                rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; exact hslt2
              simp only [hblt, Bool.false_eq_true, ↓reduceIte, hquad_not_act, false_iff]
              rintro ⟨s, hs2, bm, rfl, _⟩; exact hslt2 hs2
          · have hkeys_f : ¬(khEncodeInt qa = khEncodeInt a ∧ qiL = iL ∧
                khEncodeInt qb = khEncodeInt b ∧ qiR = iR) :=
              fun hk => hqeq (hkeys_iff.mp hk)
            simp only [hkeys_f, ↓reduceIte, ← hActMem (qa, qiL, qb, qiR)]
            cases Nat.blt degSlot 2 <;> simp [hqeq]
      · 
        simp only [↓reduceIte]
        have hys_emp : ys = [] := List.length_eq_zero_iff.mp (by
          rw [← h_added_eq]; exact Nat.eq_of_beq_eq_true hadd0)
        apply h_unchanged
        rw [h_gs_ys, hys_emp]; rfl
    · 
      simp only [↓reduceIte]
      apply h_unchanged
      dsimp [gs, pairBitsGen]
      rw [List.filterMap_eq_nil_iff]
      intro bits hbits
      split_ifs with heq
      · exfalso
        have hq_eq : qL + qR + 2 * (khPopcount bits : ℤ) - (c : ℤ) = q := (h_intEq _ _).mp heq
        have hbits_lt : bits < 1 <<< c := List.mem_range.mp hbits
        have hpop_le : khPopcount bits ≤ c := by
          rw [h_pop_filter c bits hbits_lt]
          exact (List.length_filter_le _ _).trans (by simp)
        have htp_eq : twoPop = 2 * (khPopcount bits : ℤ) := by omega
        have h1 : khIntNonneg twoPop = true := (h_intNonneg twoPop).mpr (by omega)
        have h2 : khIntLe twoPop (2 * (c : ℤ)) = true := (h_intLe twoPop _).mpr (by omega)
        have h3 : khIntEven twoPop = true :=
          (h_intEven twoPop).mpr ⟨(khPopcount bits : ℤ), by omega⟩
        simp [h1, h2, h3] at hguard
      · rfl

  
  have h_gs_quad : ∀ (a : ℤ) (iL : ℕ) (ML : KhMatching) (qL : ℤ)
      (b : ℤ) (iR : ℕ) (MR : KhMatching) (qR : ℤ) (g : CpucPairGen),
      g ∈ pairBitsGen a iL ML qL b iR MR qR →
      (g.1, g.2.1, g.2.2.1, g.2.2.2.1) = (a, iL, b, iR) := by
    intro a iL ML qL b iR MR qR g hg
    dsimp [pairBitsGen] at hg
    rw [List.mem_filterMap] at hg
    obtain ⟨bits, _, hb⟩ := hg
    split_ifs at hb
    injection hb with heq; subst heq; rfl

  have h_block_quad : ∀ (a : ℤ) (objsL : List (KhMatching × ℤ))
      (b : ℤ) (objsR : List (KhMatching × ℤ)) (g : CpucPairGen),
      g ∈ blockLR a objsL b objsR → g.1 = a ∧ g.2.2.1 = b := by
    intro a objsL b objsR g hg
    dsimp [blockLR] at hg
    rw [List.mem_flatMap] at hg; obtain ⟨iL, _, hg⟩ := hg
    rw [List.mem_flatMap] at hg; obtain ⟨iR, _, hg⟩ := hg
    have hq := h_gs_quad a iL _ _ b iR _ _ g hg
    injection hq with h1 h2; injection h2 with _ h3; injection h3 with h3 _
    exact ⟨h1, h3⟩

  have h_step_dL_dR :
      ∀ (st : (ℕ × ℕ × ℕ) ×
          KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
          List (ℤ × ℕ × ℤ × ℕ))
        (acc0 acc1 acc2 : List CpucPairGen)
        (dL dR : KhTangleDeg) (degSlot : ℕ),
      PreInv st acc0 acc1 acc2 →
      dL ∈ degsL → dR ∈ degsR →
      degSlot < 3 →
      dL.h + dR.h = iMid - 1 + (degSlot : ℤ) →
      (∀ s < 3, ∀ g ∈ accOf acc0 acc1 acc2 s, ¬(g.1 = dL.h ∧ g.2.2.1 = dR.h)) →
      let a := dL.h; let aEnc := khEncodeInt a
      let b := dR.h; let bEnc := khEncodeInt b
      let st' := (List.range dL.objs.length).foldl (fun stIL iL =>
        let (_, qL) := dL.objs.getD iL ([], 0)
        let midL := (khTrieGet2 P.midLTrie aEnc iL).getD 0
        (List.range dR.objs.length).foldl (fun ((c0, c1, c2), pTr, actRev) iR =>
          let (_, qR) := dR.objs.getD iR ([], 0)
          let midR := (khTrieGet2 P.midRTrie bEnc iR).getD 0
          let c := (khTrieGet2 cycLenTrie midL midR).getD 0
          let twoPop : ℤ := q - qL - qR + (c : ℤ)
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
          stIL) st
      let blk := blockLR a dL.objs b dR.objs
      PreInv st'
        (if degSlot = 0 then acc0 ++ blk else acc0)
        (if degSlot = 1 then acc1 ++ blk else acc1)
        (if degSlot = 2 then acc2 ++ blk else acc2) := by
    intro st acc0 acc1 acc2 dL dR degSlot hInv hdL hdR hSlot hab hFreshAB
    have hdL_filt := List.mem_filter.mp hdL
    have hwin := Bool.and_eq_true_iff.mp hdL_filt.2
    have hlo : hL_lo ≤ dL.h := (h_intLe hL_lo dL.h).mp hwin.1
    have hhi : dL.h ≤ hL_hi := (h_intLe dL.h hL_hi).mp hwin.2
    have hdL_o : dL.objs = khGetObjs XL dL.h := by
      obtain ⟨heq, _⟩ := (h_wf_mem_iff XL h_XL_wf dL).mp hdL_filt.1
      conv_lhs => rw [heq]
    have hdR_o : dR.objs = khGetObjs XR dR.h := by
      obtain ⟨heq, _⟩ := (h_wf_mem_iff XR h_XR_wf dR).mp hdR
      conv_lhs => rw [heq]
    let stepIR (iL : ℕ) := fun ((c0, c1, c2), pTr, actRev) (iR : ℕ) =>
      let (_, qL) := dL.objs.getD iL ([], 0)
      let midL := (khTrieGet2 P.midLTrie (khEncodeInt dL.h) iL).getD 0
      let (_, qR) := dR.objs.getD iR ([], 0)
      let midR := (khTrieGet2 P.midRTrie (khEncodeInt dR.h) iR).getD 0
      let c := (khTrieGet2 cycLenTrie midL midR).getD 0
      let twoPop : ℤ := q - qL - qR + (c : ℤ)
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
           khTrieSet4 pTr (khEncodeInt dL.h) iL (khEncodeInt dR.h) iR (some (degSlot, bMap)),
           if Nat.blt degSlot 2 then (dL.h, iL, dR.h, iR) :: actRev else actRev)
    have h_inner_iR : ∀ (iL : ℕ), iL < dL.objs.length →
        ∀ (NR : ℕ), NR ≤ dR.objs.length →
        ∀ st0 a0 a1 a2,
        PreInv st0 a0 a1 a2 →
        (∀ s < 3, ∀ g ∈ accOf a0 a1 a2 s, ¬(g.1 = dL.h ∧ g.2.1 = iL ∧ g.2.2.1 = dR.h)) →
        let gsR := (List.range NR).flatMap (fun iR =>
          let (ML, qL) := dL.objs.getD iL ([], 0)
          let (MR, qR) := dR.objs.getD iR ([], 0)
          pairBitsGen dL.h iL ML qL dR.h iR MR qR)
        PreInv ((List.range NR).foldl (stepIR iL) st0)
          (if degSlot = 0 then a0 ++ gsR else a0)
          (if degSlot = 1 then a1 ++ gsR else a1)
          (if degSlot = 2 then a2 ++ gsR else a2) := by
      intro iL hiL NR
      induction NR with
      | zero =>
          intro _ st0 a0 a1 a2 hI _
          simp only [List.range_zero, List.flatMap_nil, List.append_nil, ite_self, List.foldl_nil]
          exact hI
      | succ NR ihR =>
          intro hNR st0 a0 a1 a2 hI hFrIL
          have hIH := ihR (by omega) st0 a0 a1 a2 hI hFrIL
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.flatMap_append, List.flatMap_singleton]
          have hiL_XL : iL < (khGetObjs XL dL.h).length := by rw [← hdL_o]; exact hiL
          have hNR_XR : NR < (khGetObjs XR dR.h).length := by rw [← hdR_o]; omega
          have h_step := h_step_one_pair ((List.range NR).foldl (stepIR iL) st0)
            (if degSlot = 0 then a0 ++ _ else a0)
            (if degSlot = 1 then a1 ++ _ else a1)
            (if degSlot = 2 then a2 ++ _ else a2)
            dL.h iL dR.h NR degSlot hIH hSlot hab hlo hhi hiL_XL hNR_XR ?_
          · dsimp only [stepIR] at h_step ⊢
            rw [← hdL_o, ← hdR_o] at h_step
            rcases (by omega : degSlot = 0 ∨ degSlot = 1 ∨ degSlot = 2) with rfl | rfl | rfl <;>
              simpa only [↓reduceIte, Nat.reduceEqDiff, List.append_assoc] using h_step
          · intro s hs3 g hg heq
            have h_in_prev : g ∈ accOf a0 a1 a2 s ∨
                g ∈ (List.range NR).flatMap (fun iR =>
                  let (ML, qL) := dL.objs.getD iL ([], 0)
                  let (MR, qR) := dR.objs.getD iR ([], 0)
                  pairBitsGen dL.h iL ML qL dR.h iR MR qR) := by
              rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
                rcases (by omega : degSlot = 0 ∨ degSlot = 1 ∨ degSlot = 2) with rfl | rfl | rfl <;>
                (simp only [accOf, ↓reduceIte, Nat.reduceEqDiff, List.mem_append] at hg;
                 first | exact hg | exact Or.inl hg)
            injection heq with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
            rcases h_in_prev with hprev | hnew
            · exact hFrIL s hs3 g hprev ⟨h1, h2, h3⟩
            · rw [List.mem_flatMap] at hnew
              obtain ⟨iR', hiR', hg'⟩ := hnew
              have hq := h_gs_quad dL.h iL _ _ dR.h iR' _ _ g hg'
              injection hq with _ t1; injection t1 with _ t2; injection t2 with _ t3
              have hiR'_lt : iR' < NR := List.mem_range.mp hiR'
              omega
    have h_outer_iL : ∀ (NL : ℕ), NL ≤ dL.objs.length →
        let gsL := (List.range NL).flatMap (fun iL =>
          let (ML, qL) := dL.objs.getD iL ([], 0)
          (List.range dR.objs.length).flatMap (fun iR =>
            let (MR, qR) := dR.objs.getD iR ([], 0)
            pairBitsGen dL.h iL ML qL dR.h iR MR qR))
        PreInv ((List.range NL).foldl (fun stIL iL =>
            (List.range dR.objs.length).foldl (stepIR iL) stIL) st)
          (if degSlot = 0 then acc0 ++ gsL else acc0)
          (if degSlot = 1 then acc1 ++ gsL else acc1)
          (if degSlot = 2 then acc2 ++ gsL else acc2) := by
      intro NL
      induction NL with
      | zero =>
          intro _
          simp only [List.range_zero, List.flatMap_nil, List.append_nil, ite_self, List.foldl_nil]
          exact hInv
      | succ NL ihL =>
          intro hNL
          have hIH := ihL (by omega)
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.flatMap_append, List.flatMap_singleton]
          have h_step := h_inner_iR NL (by omega) dR.objs.length (le_refl _) _ _ _ _ hIH ?_
          · rcases (by omega : degSlot = 0 ∨ degSlot = 1 ∨ degSlot = 2) with rfl | rfl | rfl <;>
              simpa only [↓reduceIte, Nat.reduceEqDiff, List.append_assoc] using h_step
          · intro s hs3 g hg ⟨h1, h2, h3⟩
            have h_in_prev : g ∈ accOf acc0 acc1 acc2 s ∨
                g ∈ (List.range NL).flatMap (fun iL =>
                  let (ML, qL) := dL.objs.getD iL ([], 0)
                  (List.range dR.objs.length).flatMap (fun iR =>
                    let (MR, qR) := dR.objs.getD iR ([], 0)
                    pairBitsGen dL.h iL ML qL dR.h iR MR qR)) := by
              rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
                rcases (by omega : degSlot = 0 ∨ degSlot = 1 ∨ degSlot = 2) with rfl | rfl | rfl <;>
                (simp only [accOf, ↓reduceIte, Nat.reduceEqDiff, List.mem_append] at hg;
                 first | exact hg | exact Or.inl hg)
            rcases h_in_prev with hprev | hnew
            · exact hFreshAB s hs3 g hprev ⟨h1, h3⟩
            · rw [List.mem_flatMap] at hnew
              obtain ⟨iL', hiL', hg'⟩ := hnew
              rw [List.mem_flatMap] at hg'
              obtain ⟨iR', _, hg''⟩ := hg'
              have hq := h_gs_quad dL.h iL' _ _ dR.h iR' _ _ g hg''
              injection hq with _ t1; injection t1 with t1 _
              have hiL'_lt : iL' < NL := List.mem_range.mp hiL'
              omega
    exact h_outer_iL dL.objs.length (le_refl _)

  let stepDR (dL : KhTangleDeg) := fun stR (dR : KhTangleDeg) =>
    let a := dL.h
    let aEnc := khEncodeInt a
    let b := dR.h
    let bEnc := khEncodeInt b
    let h := a + b
    if !khIntLe (iMid - 1) h || !khIntLe h (iMid + 1) then stR
    else
      let degSlot : ℕ := if khIntEq h (iMid - 1) then 0 else if khIntEq h iMid then 1 else 2
      (List.range dL.objs.length).foldl (fun stIL iL =>
        let (_, qL) := dL.objs.getD iL ([], 0)
        let midL := (khTrieGet2 P.midLTrie aEnc iL).getD 0
        (List.range dR.objs.length).foldl (fun ((c0, c1, c2), pTr, actRev) iR =>
          let (_, qR) := dR.objs.getD iR ([], 0)
          let midR := (khTrieGet2 P.midRTrie bEnc iR).getD 0
          let c := (khTrieGet2 cycLenTrie midL midR).getD 0
          let twoPop : ℤ := q - qL - qR + (c : ℤ)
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
          stIL) stR

  have h_fold_degsR : ∀ (dL : KhTangleDeg), dL ∈ degsL →
      ∀ (rs : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) rs →
      (∀ dR ∈ rs, dR ∈ degsR) →
      ∀ st a0 a1 a2,
      PreInv st a0 a1 a2 →
      (∀ s < 3, ∀ g ∈ accOf a0 a1 a2 s, ¬(g.1 = dL.h ∧ ∃ dR ∈ rs, g.2.2.1 = dR.h)) →
      let addR (s : ℕ) := rs.flatMap (fun dR =>
        if dL.h + dR.h = iMid - 1 + (s : ℤ) then blockLR dL.h dL.objs dR.h dR.objs else [])
      PreInv (rs.foldl (stepDR dL) st) (a0 ++ addR 0) (a1 ++ addR 1) (a2 ++ addR 2) := by
    intro dL hdL rs
    induction rs with
    | nil =>
        intro _ _ st a0 a1 a2 hI _
        simp only [List.flatMap_nil, List.append_nil, List.foldl_nil]
        exact hI
    | cons dR rs ih =>
        intro hpw hsub st a0 a1 a2 hI hFr
        dsimp only
        rw [List.pairwise_cons] at hpw
        simp only [List.foldl_cons, List.flatMap_cons]
        cases h_out : (!khIntLe (iMid - 1) (dL.h + dR.h) || !khIntLe (dL.h + dR.h) (iMid + 1))
        · 
          have h_in_win : iMid - 1 ≤ dL.h + dR.h ∧ dL.h + dR.h ≤ iMid + 1 := by
            cases h1 : khIntLe (iMid - 1) (dL.h + dR.h) <;>
              cases h2 : khIntLe (dL.h + dR.h) (iMid + 1) <;> simp [h1, h2] at h_out
            exact ⟨(h_intLe _ _).mp h1, (h_intLe _ _).mp h2⟩
          let degSlot : ℕ :=
            if khIntEq (dL.h + dR.h) (iMid - 1) then 0
            else if khIntEq (dL.h + dR.h) iMid then 1 else 2
          have hSlot : degSlot < 3 := by dsimp [degSlot]; split_ifs <;> omega
          have hab : dL.h + dR.h = iMid - 1 + (degSlot : ℤ) := by
            dsimp [degSlot]
            cases h0 : khIntEq (dL.h + dR.h) (iMid - 1)
            · cases h1 : khIntEq (dL.h + dR.h) iMid
              · have hne0 := (h_intEq_f _ _).mp h0
                have hne1 := (h_intEq_f _ _).mp h1
                simp; omega
              · have heq1 := (h_intEq _ _).mp h1; simp; omega
            · have heq0 := (h_intEq _ _).mp h0; simp; omega
          have h_step := h_step_dL_dR st a0 a1 a2 dL dR degSlot hI hdL
            (hsub dR List.mem_cons_self) hSlot hab
            (fun s hs3 g hg ⟨hg1, hg3⟩ => hFr s hs3 g hg ⟨hg1, dR, List.mem_cons_self, hg3⟩)
          have h_hd_eq : stepDR dL st dR =
              (List.range dL.objs.length).foldl (fun stIL iL =>
                let (_, qL) := dL.objs.getD iL ([], 0)
                let midL := (khTrieGet2 P.midLTrie (khEncodeInt dL.h) iL).getD 0
                (List.range dR.objs.length).foldl (fun ((c0, c1, c2), pTr, actRev) iR =>
                  let (_, qR) := dR.objs.getD iR ([], 0)
                  let midR := (khTrieGet2 P.midRTrie (khEncodeInt dR.h) iR).getD 0
                  let c := (khTrieGet2 cycLenTrie midL midR).getD 0
                  let twoPop : ℤ := q - qL - qR + (c : ℤ)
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
                       khTrieSet4 pTr (khEncodeInt dL.h) iL (khEncodeInt dR.h) iR (some (degSlot, bMap)),
                       if Nat.blt degSlot 2 then (dL.h, iL, dR.h, iR) :: actRev else actRev))
                  stIL) st := by
            change (if (!khIntLe (iMid - 1) (dL.h + dR.h) || !khIntLe (dL.h + dR.h) (iMid + 1)) = true then st else _) = _
            rw [h_out]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          have h_eq_if : ∀ (s : ℕ), s < 3 →
              (if degSlot = s then blockLR dL.h dL.objs dR.h dR.objs else []) =
                (if dL.h + dR.h = iMid - 1 + (s : ℤ) then blockLR dL.h dL.objs dR.h dR.objs else []) := by
            intro s _; congr 1; apply propext
            constructor
            · rintro rfl; exact hab
            · intro hs; omega
          have h_append_if : ∀ (acc : List CpucPairGen) (s : ℕ), s < 3 →
              acc ++ (if dL.h + dR.h = iMid - 1 + (s : ℤ) then blockLR dL.h dL.objs dR.h dR.objs else []) =
                (if degSlot = s then acc ++ blockLR dL.h dL.objs dR.h dR.objs else acc) := by
            intro acc s hs3
            rw [← h_eq_if s hs3]
            split_ifs <;> simp
          have h_step' : PreInv (stepDR dL st dR)
              (a0 ++ if dL.h + dR.h = iMid - 1 + ((0 : ℕ) : ℤ) then blockLR dL.h dL.objs dR.h dR.objs else [])
              (a1 ++ if dL.h + dR.h = iMid - 1 + ((1 : ℕ) : ℤ) then blockLR dL.h dL.objs dR.h dR.objs else [])
              (a2 ++ if dL.h + dR.h = iMid - 1 + ((2 : ℕ) : ℤ) then blockLR dL.h dL.objs dR.h dR.objs else []) := by
            rw [h_append_if a0 0 (by omega), h_append_if a1 1 (by omega),
                h_append_if a2 2 (by omega), h_hd_eq]
            exact h_step
          have h_ih := ih hpw.2 (fun z hz => hsub z (List.mem_cons_of_mem dR hz)) _ _ _ _ h_step' ?_
          · dsimp only at h_ih ⊢
            rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
            exact h_ih
          · intro s hs3 g hg ⟨hg1, dR', hdR', hg3⟩
            have h_in_split : g ∈ accOf a0 a1 a2 s ∨
                g ∈ (if dL.h + dR.h = iMid - 1 + (s : ℤ) then blockLR dL.h dL.objs dR.h dR.objs else []) := by
              rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
                simpa [accOf] using hg
            rcases h_in_split with hprev | hnew
            · exact hFr s hs3 g hprev ⟨hg1, dR', List.mem_cons_of_mem dR hdR', hg3⟩
            · split_ifs at hnew
              · obtain ⟨_, hgb⟩ := h_block_quad _ _ _ _ g hnew
                have hlt := hpw.1 dR' hdR'
                omega
              · cases hnew
        · 
          have h_hd_eq : stepDR dL st dR = st := by
            change (if (!khIntLe (iMid - 1) (dL.h + dR.h) || !khIntLe (dL.h + dR.h) (iMid + 1)) = true then st else _) = st
            rw [h_out]; rfl
          have h_ne_s : ∀ (s : ℕ), s < 3 → dL.h + dR.h ≠ iMid - 1 + (s : ℤ) := by
            intro s hs3 heq
            have h1 : khIntLe (iMid - 1) (dL.h + dR.h) = true := (h_intLe _ _).mpr (by omega)
            have h2 : khIntLe (dL.h + dR.h) (iMid + 1) = true := (h_intLe _ _).mpr (by omega)
            simp [h1, h2] at h_out
          rw [h_hd_eq, if_neg (h_ne_s 0 (by omega)), if_neg (h_ne_s 1 (by omega)),
              if_neg (h_ne_s 2 (by omega))]
          simp only [List.nil_append]
          exact ih hpw.2 (fun z hz => hsub z (List.mem_cons_of_mem dR hz)) st a0 a1 a2 hI
            (fun s hs3 g hg ⟨hg1, dR', hdR', hg3⟩ =>
              hFr s hs3 g hg ⟨hg1, dR', List.mem_cons_of_mem dR hdR', hg3⟩)

  have h_degsR_slice_eq : ∀ (dL : KhTangleDeg) (s : ℕ), s < 3 →
      degsR.flatMap (fun dR =>
        if dL.h + dR.h = iMid - 1 + (s : ℤ) then blockLR dL.h dL.objs dR.h dR.objs else []) =
      blockLR dL.h dL.objs (iMid - 1 + (s : ℤ) - dL.h)
        (khGetObjs XR (iMid - 1 + (s : ℤ) - dL.h)) := by
    intro dL s _
    let b_s := iMid - 1 + (s : ℤ) - dL.h
    have h_gen : ∀ (rs : List KhTangleDeg),
        List.Pairwise (fun d1 d2 => d1.h < d2.h) rs →
        rs.flatMap (fun dR =>
          if dL.h + dR.h = iMid - 1 + (s : ℤ) then blockLR dL.h dL.objs dR.h dR.objs else []) =
        match rs.find? (fun dR => khIntEq dR.h b_s) with
        | some dR => blockLR dL.h dL.objs b_s dR.objs
        | none => [] := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
          intro hpw
          rw [List.pairwise_cons] at hpw
          rw [List.flatMap_cons]
          by_cases hrb : r.h = b_s
          · have heq1 : dL.h + r.h = iMid - 1 + (s : ℤ) := by omega
            have heq2 : khIntEq r.h b_s = true := (h_intEq r.h b_s).mpr hrb
            have hrs_emp : rs.flatMap (fun dR =>
                if dL.h + dR.h = iMid - 1 + (s : ℤ) then blockLR dL.h dL.objs dR.h dR.objs else []) = [] := by
              rw [List.flatMap_eq_nil_iff]
              intro r' hr'
              have hlt := hpw.1 r' hr'
              have hne : dL.h + r'.h ≠ iMid - 1 + (s : ℤ) := by omega
              simp [hne]
            have hf_cons : (r :: rs).find? (fun dR => khIntEq dR.h b_s) = some r := by
              simp [List.find?, heq2]
            rw [if_pos heq1, hrs_emp, List.append_nil, hf_cons, ← hrb]
          · have hne1 : dL.h + r.h ≠ iMid - 1 + (s : ℤ) := by omega
            have hne2 : khIntEq r.h b_s = false := (h_intEq_f r.h b_s).mpr hrb
            have hf_cons : (r :: rs).find? (fun dR => khIntEq dR.h b_s) =
                rs.find? (fun dR => khIntEq dR.h b_s) := by
              simp [List.find?, hne2]
            rw [if_neg hne1, List.nil_append, hf_cons, ih hpw.2]
    rw [h_gen degsR hPw_XR]
    cases hf : degsR.find? (fun dR => khIntEq dR.h b_s) with
    | none =>
        have ho_emp : khGetObjs XR b_s = [] := by
          unfold khGetObjs; dsimp [degsR] at hf; rw [hf]
        dsimp [blockLR]; rw [ho_emp]; simp
    | some dR =>
        have ho_eq : khGetObjs XR b_s = dR.objs := by
          unfold khGetObjs; dsimp [degsR] at hf; rw [hf]
        rw [ho_eq]

  have h_fold_degsL : ∀ (ls : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ls →
      (∀ dL ∈ ls, dL ∈ degsL) →
      ∀ st a0 a1 a2,
      PreInv st a0 a1 a2 →
      (∀ s < 3, ∀ g ∈ accOf a0 a1 a2 s, ¬∃ dL ∈ ls, g.1 = dL.h) →
      let addL (s : ℕ) := ls.flatMap (fun dL =>
        let hs := iMid - 1 + (s : ℤ)
        blockLR dL.h dL.objs (hs - dL.h) (khGetObjs XR (hs - dL.h)))
      PreInv (ls.foldl (fun stL dL => degsR.foldl (stepDR dL) stL) st)
        (a0 ++ addL 0) (a1 ++ addL 1) (a2 ++ addL 2) := by
    intro ls
    induction ls with
    | nil =>
        intro _ _ st a0 a1 a2 hI _
        simp only [List.flatMap_nil, List.append_nil, List.foldl_nil]
        exact hI
    | cons dL ls ih =>
        intro hpw hsub st a0 a1 a2 hI hFr
        rw [List.pairwise_cons] at hpw
        simp only [List.foldl_cons, List.flatMap_cons]
        have h_step := h_fold_degsR dL (hsub dL List.mem_cons_self) degsR hPw_XR (fun _ h => h)
          st a0 a1 a2 hI
          (fun s hs3 g hg ⟨hg1, _⟩ => hFr s hs3 g hg ⟨dL, List.mem_cons_self, hg1⟩)
        dsimp only at h_step
        rw [h_degsR_slice_eq dL 0 (by omega), h_degsR_slice_eq dL 1 (by omega),
            h_degsR_slice_eq dL 2 (by omega)] at h_step
        have h_ih := ih hpw.2 (fun z hz => hsub z (List.mem_cons_of_mem dL hz)) _ _ _ _ h_step ?_
        · simpa only [List.append_assoc] using h_ih
        · intro s hs3 g hg ⟨dL', hdL', hg1⟩
          have h_in_split : g ∈ accOf a0 a1 a2 s ∨
              g ∈ blockLR dL.h dL.objs (iMid - 1 + (s : ℤ) - dL.h)
                (khGetObjs XR (iMid - 1 + (s : ℤ) - dL.h)) := by
            rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
              simpa [accOf] using hg
          rcases h_in_split with hprev | hnew
          · exact hFr s hs3 g hprev ⟨dL', List.mem_cons_of_mem dL hdL', hg1⟩
          · obtain ⟨hga, _⟩ := h_block_quad _ _ _ _ g hnew
            have hlt := hpw.1 dL' hdL'
            omega

  have h_preInv_final : PreInv
      (degsL.foldl (fun stL dL => degsR.foldl (stepDR dL) stL) (((0, 0, 0), .empty, [])))
      (slotList 0) (slotList 1) (slotList 2) := by
    have h0 := h_fold_degsL degsL (hPw_XL.filter _) (fun _ h => h)
      (((0, 0, 0), .empty, [])) [] [] [] h_preInv_init
      (fun s _ g hg => by dsimp [accOf] at hg; split_ifs at hg <;> cases hg)
    simp only [List.nil_append] at h0
    rw [← h_slotList_degsL 0 (by omega), ← h_slotList_degsL 1 (by omega),
        ← h_slotList_degsL 2 (by omega)] at h0
    exact h0

  obtain ⟨hPn0, hPn1, hPn2, hPairDom, hPairGid, hActRevNd, hActRevMem⟩ :
      P.n0 = (slotList 0).length ∧
      P.n1 = (slotList 1).length ∧
      P.n2 = (slotList 2).length ∧
      (∀ (a : ℤ) (iL : ℕ) (b : ℤ) (iR s : ℕ) (bMap : KhNatTrie ℕ),
        khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt b) iR = some (s, bMap) →
        s < 3 ∧ a + b = iMid - 1 + (s : ℤ) ∧
        hL_lo ≤ a ∧ a ≤ hL_hi ∧
        iL < (khGetObjs XL a).length ∧ iR < (khGetObjs XR b).length ∧
        ∃ bits gid, khTrieGet bMap bits = some gid) ∧
      (∀ s < 3, ∀ (a : ℤ) (iL : ℕ) (b : ℤ) (iR bits gid : ℕ),
        (∃ bMap : KhNatTrie ℕ,
          khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt b) iR = some (s, bMap) ∧
          khTrieGet bMap bits = some gid) ↔
        (gid < (slotList s).length ∧
          (slotList s).getD gid (0, 0, 0, 0, 0) = (a, iL, b, iR, bits))) ∧
      P.activePairs.Nodup ∧
      (∀ quad : ℤ × ℕ × ℤ × ℕ,
        quad ∈ P.activePairs ↔
          ∃ s < 2, ∃ bMap : KhNatTrie ℕ,
            khTrieGet4 P.pairTrie (khEncodeInt quad.1) quad.2.1
              (khEncodeInt quad.2.2.1) quad.2.2.2 = some (s, bMap)) := by
    obtain ⟨c0_eq, c1_eq, c2_eq, dom_eq, gid_eq, nd_eq, mem_eq⟩ := h_preInv_final
    have hP_pTr : P.pairTrie =
        (degsL.foldl (fun stL dL => degsR.foldl (stepDR dL) stL) (((0, 0, 0), .empty, []))).2.1 := rfl
    refine ⟨c0_eq, c1_eq, c2_eq, dom_eq, ?_, List.nodup_reverse.mpr nd_eq, ?_⟩
    · intro s hs3 a iL b iR bits gid
      have h_acc_s : accOf (slotList 0) (slotList 1) (slotList 2) s = slotList s := by
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> rfl
      rw [hP_pTr, ← h_acc_s]
      exact gid_eq s hs3 a iL b iR bits gid
    · intro quad
      change quad ∈ (_ : List _).reverse ↔ _
      rw [List.mem_reverse]
      exact mem_eq quad

  have hAct_lt_hi : ∀ quad ∈ P.activePairs, hL_lo ≤ quad.1 ∧ quad.1 < hL_hi := by
    intro quad hq
    obtain ⟨s, hs2, bMap, hget⟩ := (hActRevMem quad).mp hq
    obtain ⟨_, hab, hlo, _, _, hiR, _⟩ := hPairDom quad.1 quad.2.1 quad.2.2.1 quad.2.2.2 s bMap hget
    have hne_o : khGetObjs XR quad.2.2.1 ≠ [] := by intro hem; simp [hem] at hiR
    let dR : KhTangleDeg := ⟨quad.2.2.1, khGetObjs XR quad.2.2.1, khGetDiff XR quad.2.2.1⟩
    have hdR : dR ∈ XR.degs := (h_wf_mem_iff XR h_XR_wf dR).mpr ⟨rfl, Or.inl hne_o⟩
    have hb_min : minHR ≤ quad.2.2.1 := (h_suppR dR hdR).1
    exact ⟨hlo, by omega⟩

  
  have h_adj_trie_spec : ∀ (ds : List KhTangleDeg) (skip : ℤ → Bool),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      let tr := ds.foldl (fun tr d =>
        if skip d.h then tr
        else
          let aEnc := khEncodeInt d.h
          d.diff.foldl (fun tr' ((i, j), lc) =>
            let cur := (khTrieGet2 tr' aEnc i).getD []
            khTrieSet2 tr' aEnc i (some ((j, lc) :: cur))) tr) .empty
      (∀ d ∈ ds, skip d.h = false → ∀ i : ℕ,
        (khTrieGet2 tr (khEncodeInt d.h) i).getD [] =
          (((d.diff.filter (fun e => Nat.beq e.1.1 i)).map (fun e => (e.1.2, e.2))).reverse)) ∧
      (∀ a : ℤ, (∀ d ∈ ds, d.h ≠ a) → ∀ i : ℕ,
        (khTrieGet2 tr (khEncodeInt a) i).getD [] = []) := by
    have h_diff_fold : ∀ (aEnc : ℕ) (edges : List ((ℕ × ℕ) × KhCobLinComb))
        (tr0 : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))),
        (∀ i : ℕ, khTrieGet2 tr0 aEnc i = none) →
        let tr' := edges.foldl (fun tr' ((i, j), lc) =>
          let cur := (khTrieGet2 tr' aEnc i).getD []
          khTrieSet2 tr' aEnc i (some ((j, lc) :: cur))) tr0
        (∀ k ≠ aEnc, ∀ i : ℕ, khTrieGet2 tr' k i = khTrieGet2 tr0 k i) ∧
        (∀ i : ℕ, (khTrieGet2 tr' aEnc i).getD [] =
          (((edges.filter (fun e => Nat.beq e.1.1 i)).map (fun e => (e.1.2, e.2))).reverse)) := by
      intro aEnc edges tr0 hnone
      induction edges using List.reverseRecOn with
      | nil =>
          refine ⟨fun _ _ _ => rfl, fun i => ?_⟩
          simp [hnone i]
      | append_singleton pref e ih =>
          rcases e with ⟨⟨i0, j0⟩, lc0⟩
          obtain ⟨h_other, h_same⟩ := ih
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨?_, ?_⟩
          · intro k hk i
            rw [h_get2_set2, if_neg (fun h => hk h.1)]
            exact h_other k hk i
          · intro i
            rw [h_get2_set2]
            by_cases hi : i = i0
            · subst hi
              simp only [and_self, ↓reduceIte, Option.getD_some, h_same i, List.filter_append,
                List.filter_cons, List.filter_nil, h_nat_beq_refl i, List.map_append,
                List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
                List.reverse_nil, List.nil_append, List.singleton_append]
            · have hbeq : Nat.beq i0 i = false := by
                rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact Ne.symm hi
              simp [hi, hbeq, h_same i]
    intro ds skip hpw
    induction ds using List.reverseRecOn with
    | nil =>
        dsimp only
        constructor
        · intro _ hd; cases hd
        · intro _ _ _; simp [khTrieGet2, khTrieGet]
    | append_singleton pref last ih =>
        rw [List.pairwise_append] at hpw
        obtain ⟨hpw_pref, _, hlt_cross⟩ := hpw
        obtain ⟨ih_in, ih_out⟩ := ih hpw_pref
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases hsk : skip last.h
        · simp only [Bool.false_eq_true, ↓reduceIte]
          set tr_pref := pref.foldl (fun tr (d : KhTangleDeg) =>
            if skip d.h then tr
            else
              let aEnc := khEncodeInt d.h
              d.diff.foldl (fun tr' ((i, j), lc) =>
                let cur := (khTrieGet2 tr' aEnc i).getD []
                khTrieSet2 tr' aEnc i (some ((j, lc) :: cur))) tr) .empty
          have hnone_gen : ∀ (ps : List KhTangleDeg),
              (∀ d ∈ ps, d.h ≠ last.h) →
              ∀ i : ℕ, khTrieGet2 (ps.foldl (fun tr (d : KhTangleDeg) =>
                if skip d.h then tr
                else
                  let aEnc := khEncodeInt d.h
                  d.diff.foldl (fun tr' ((i, j), lc) =>
                    let cur := (khTrieGet2 tr' aEnc i).getD []
                    khTrieSet2 tr' aEnc i (some ((j, lc) :: cur))) tr) .empty)
                (khEncodeInt last.h) i = none := by
            intro ps
            induction ps using List.reverseRecOn with
            | nil => intro _ i; simp [khTrieGet2, khTrieGet]
            | append_singleton p0 p1 ihp =>
                intro h_not_in i
                have hp0 : ∀ d ∈ p0, d.h ≠ last.h :=
                  fun d hd => h_not_in d (List.mem_append_left [p1] hd)
                have hp1 : khEncodeInt last.h ≠ khEncodeInt p1.h := fun heq =>
                  h_not_in p1 (List.mem_append_right p0 List.mem_cons_self) (h_enc_inj heq).symm
                simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
                split_ifs
                · exact ihp hp0 i
                · have h_keep : ∀ (es : List ((ℕ × ℕ) × KhCobLinComb)) trA,
                      khTrieGet2 trA (khEncodeInt last.h) i = none →
                      khTrieGet2 (es.foldl (fun tr' ((i', j'), lc') =>
                        let cur := (khTrieGet2 tr' (khEncodeInt p1.h) i').getD []
                        khTrieSet2 tr' (khEncodeInt p1.h) i' (some ((j', lc') :: cur))) trA)
                        (khEncodeInt last.h) i = none := by
                    intro es
                    induction es with
                    | nil => intro trA hA; exact hA
                    | cons e es ihe =>
                        rcases e with ⟨⟨i', j'⟩, lc'⟩
                        intro trA hA
                        simp only [List.foldl_cons]
                        apply ihe
                        rw [h_get2_set2, if_neg (fun h => hp1 h.1)]; exact hA
                  exact h_keep p1.diff _ (ihp hp0 i)
          have hnone_last : ∀ i : ℕ, khTrieGet2 tr_pref (khEncodeInt last.h) i = none :=
            hnone_gen pref (fun d hd heq => by
              have := hlt_cross d hd last List.mem_cons_self; omega)
          obtain ⟨h_oth, h_sm⟩ := h_diff_fold (khEncodeInt last.h) last.diff tr_pref hnone_last
          refine ⟨?_, ?_⟩
          · intro d hd hsk_d i
            rw [List.mem_append, List.mem_singleton] at hd
            rcases hd with hd_p | rfl
            · have hlt := hlt_cross d hd_p last List.mem_cons_self
              have hne : khEncodeInt d.h ≠ khEncodeInt last.h := fun heq => by
                have := h_enc_inj heq; omega
              rw [h_oth (khEncodeInt d.h) hne i]
              exact ih_in d hd_p hsk_d i
            · exact h_sm i
          · intro a ha i
            have hne_last : khEncodeInt a ≠ khEncodeInt last.h := fun heq =>
              ha last (List.mem_append_right pref List.mem_cons_self) (h_enc_inj heq).symm
            rw [h_oth (khEncodeInt a) hne_last i]
            exact ih_out a (fun d hd => ha d (List.mem_append_left [last] hd)) i
        · simp only [↓reduceIte]
          refine ⟨?_, ?_⟩
          · intro d hd hsk_d i
            rw [List.mem_append, List.mem_singleton] at hd
            rcases hd with hd_p | rfl
            · exact ih_in d hd_p hsk_d i
            · rw [hsk] at hsk_d; cases hsk_d
          · intro a ha i
            exact ih_out a (fun d hd => ha d (List.mem_append_left [last] hd)) i

  have h_flt_edges_spec : ∀ (diff : List ((ℕ × ℕ) × KhCobLinComb)) (i : ℕ),
      (diff.map Prod.fst).Nodup →
      let edges := (((diff.filter (fun e => Nat.beq e.1.1 i)).map (fun e => (e.1.2, e.2))).reverse)
      (edges.map Prod.fst).Nodup ∧
      ∀ (j : ℕ) (lc : KhCobLinComb), (j, lc) ∈ edges ↔ ((i, j), lc) ∈ diff := by
    intro diff i hnd
    refine ⟨?_, ?_⟩
    · rw [List.map_reverse, List.nodup_reverse, List.map_map]
      let flt := diff.filter (fun e => Nat.beq e.1.1 i)
      have hnd_flt : (flt.map Prod.fst).Nodup :=
        ((List.filter_sublist).map Prod.fst).nodup hnd
      have h_eq_map : flt.map (Prod.fst ∘ fun e : (ℕ × ℕ) × KhCobLinComb => (e.1.2, e.2)) =
          (flt.map Prod.fst).map Prod.snd := by
        rw [List.map_map]; rfl
      rw [h_eq_map]
      refine List.Nodup.map_on ?_ hnd_flt
      intro p1 hp1 p2 hp2 hsnd
      rw [List.mem_map] at hp1 hp2
      obtain ⟨e1, he1, rfl⟩ := hp1; obtain ⟨e2, he2, rfl⟩ := hp2
      have hi1 : e1.1.1 = i := Nat.eq_of_beq_eq_true (List.mem_filter.mp he1).2
      have hi2 : e2.1.1 = i := Nat.eq_of_beq_eq_true (List.mem_filter.mp he2).2
      exact Prod.ext (hi1.trans hi2.symm) hsnd
    · intro j lc
      rw [List.mem_reverse, List.mem_map]
      constructor
      · rintro ⟨⟨⟨i', j'⟩, lc'⟩, hmem, heq⟩
        obtain ⟨hmem_d, hbeq⟩ := List.mem_filter.mp hmem
        have hi' : i' = i := Nat.eq_of_beq_eq_true hbeq
        injection heq with hj' hlc'
        subst hi' hj' hlc'
        exact hmem_d
      · intro hmem_d
        refine ⟨((i, j), lc), List.mem_filter.mpr ⟨hmem_d, h_nat_beq_refl i⟩, rfl⟩

  have h_outL_spec : ∀ (a : ℤ) (iL : ℕ), hL_lo ≤ a → a < hL_hi →
      let edgesL := (khTrieGet2 P.outLTrie (khEncodeInt a) iL).getD []
      (edgesL.map Prod.fst).Nodup ∧
      ∀ (jL : ℕ) (lc : KhCobLinComb), (jL, lc) ∈ edgesL ↔ ((iL, jL), lc) ∈ khGetDiff XL a := by
    intro a iL hlo hlt_hi
    dsimp only
    obtain ⟨h_in, h_out⟩ := h_adj_trie_spec degsL (fun h => khIntEq h hL_hi) (hPw_XL.filter _)
    let trL0 := degsL.foldl (fun tr d =>
      if khIntEq d.h hL_hi then tr
      else
        let aEnc := khEncodeInt d.h
        d.diff.foldl (fun tr' ((i, j), lc) =>
          let cur := (khTrieGet2 tr' aEnc i).getD []
          khTrieSet2 tr' aEnc i (some ((j, lc) :: cur))) tr) .empty
    have h_eq_tr : P.outLTrie = trL0 := rfl
    rw [h_eq_tr]
    have hsk_f : khIntEq a hL_hi = false := (h_intEq_f a hL_hi).mpr (by omega)
    by_cases hdf_emp : khGetDiff XL a = []
    · by_cases ho_emp : khGetObjs XL a = []
      · have hno_d : ∀ d ∈ degsL, d.h ≠ a := by
          intro d hd heq; subst heq
          obtain ⟨_, hnon⟩ := (h_wf_mem_iff XL h_XL_wf d).mp (List.mem_filter.mp hd).1
          rcases hnon with h1 | h2; exact h1 ho_emp; exact h2 hdf_emp
        have h1 : (khTrieGet2 trL0 (khEncodeInt a) iL).getD [] = [] := h_out a hno_d iL
        rw [h1, hdf_emp]; simp
      · let d : KhTangleDeg := ⟨a, khGetObjs XL a, khGetDiff XL a⟩
        have hd_in : d ∈ degsL := List.mem_filter.mpr
          ⟨(h_wf_mem_iff XL h_XL_wf d).mpr ⟨rfl, Or.inl ho_emp⟩,
           Bool.and_eq_true_iff.mpr ⟨(h_intLe hL_lo a).mpr hlo, (h_intLe a hL_hi).mpr (by omega)⟩⟩
        have h1 : (khTrieGet2 trL0 (khEncodeInt a) iL).getD [] =
            (((khGetDiff XL a).filter (fun e => Nat.beq e.1.1 iL)).map (fun e => (e.1.2, e.2))).reverse :=
          h_in d hd_in hsk_f iL
        rw [h1, hdf_emp]; simp
    · let d : KhTangleDeg := ⟨a, khGetObjs XL a, khGetDiff XL a⟩
      have hd_in : d ∈ degsL := List.mem_filter.mpr
        ⟨(h_wf_mem_iff XL h_XL_wf d).mpr ⟨rfl, Or.inr hdf_emp⟩,
         Bool.and_eq_true_iff.mpr ⟨(h_intLe hL_lo a).mpr hlo, (h_intLe a hL_hi).mpr (by omega)⟩⟩
      have h1 : (khTrieGet2 trL0 (khEncodeInt a) iL).getD [] =
          (((khGetDiff XL a).filter (fun e => Nat.beq e.1.1 iL)).map (fun e => (e.1.2, e.2))).reverse :=
        h_in d hd_in hsk_f iL
      rw [h1]
      exact h_flt_edges_spec (khGetDiff XL a) iL (hDiffSpec_XL a).1

  have h_outR_spec : ∀ (b : ℤ) (iR : ℕ),
      let edgesR := (khTrieGet2 P.outRTrie (khEncodeInt b) iR).getD []
      (edgesR.map Prod.fst).Nodup ∧
      ∀ (jR : ℕ) (lc : KhCobLinComb), (jR, lc) ∈ edgesR ↔ ((iR, jR), lc) ∈ khGetDiff XR b := by
    intro b iR
    obtain ⟨h_in, h_out⟩ := h_adj_trie_spec degsR (fun _ => false) hPw_XR
    let trR0 := degsR.foldl (fun tr d =>
      if (fun _ => false) d.h then tr
      else
        let bEnc := khEncodeInt d.h
        d.diff.foldl (fun tr' ((i, j), lc) =>
          let cur := (khTrieGet2 tr' bEnc i).getD []
          khTrieSet2 tr' bEnc i (some ((j, lc) :: cur))) tr) .empty
    have h_eq_tr : P.outRTrie = trR0 := rfl
    change (((khTrieGet2 P.outRTrie (khEncodeInt b) iR).getD []).map Prod.fst).Nodup ∧
      ∀ (jR : ℕ) (lc : KhCobLinComb),
        (jR, lc) ∈ (khTrieGet2 P.outRTrie (khEncodeInt b) iR).getD [] ↔ ((iR, jR), lc) ∈ khGetDiff XR b
    rw [h_eq_tr]
    by_cases hdf_emp : khGetDiff XR b = []
    · by_cases ho_emp : khGetObjs XR b = []
      · have hno_d : ∀ d ∈ degsR, d.h ≠ b := by
          intro d hd heq; subst heq
          obtain ⟨_, hnon⟩ := (h_wf_mem_iff XR h_XR_wf d).mp hd
          rcases hnon with h1 | h2; exact h1 ho_emp; exact h2 hdf_emp
        have h1 : (khTrieGet2 trR0 (khEncodeInt b) iR).getD [] = [] := h_out b hno_d iR
        rw [h1, hdf_emp]; simp
      · let d : KhTangleDeg := ⟨b, khGetObjs XR b, khGetDiff XR b⟩
        have hd_in : d ∈ degsR := (h_wf_mem_iff XR h_XR_wf d).mpr ⟨rfl, Or.inl ho_emp⟩
        have h1 : (khTrieGet2 trR0 (khEncodeInt b) iR).getD [] =
            (((khGetDiff XR b).filter (fun e => Nat.beq e.1.1 iR)).map (fun e => (e.1.2, e.2))).reverse :=
          h_in d hd_in rfl iR
        rw [h1, hdf_emp]; simp
    · let d : KhTangleDeg := ⟨b, khGetObjs XR b, khGetDiff XR b⟩
      have hd_in : d ∈ degsR := (h_wf_mem_iff XR h_XR_wf d).mpr ⟨rfl, Or.inr hdf_emp⟩
      have h1 : (khTrieGet2 trR0 (khEncodeInt b) iR).getD [] =
          (((khGetDiff XR b).filter (fun e => Nat.beq e.1.1 iR)).map (fun e => (e.1.2, e.2))).reverse :=
        h_in d hd_in rfl iR
      rw [h1]
      exact h_flt_edges_spec (khGetDiff XR b) iR (hDiffSpec_XR b).1

  have hP_frontier : P.frontier = B := hFr_XL
  clear_value P nMs
  clear h_adj_trie_spec h_flt_edges_spec
  clear h_preInv_final h_fold_degsL h_degsR_slice_eq h_fold_degsR stepDR h_step_dL_dR
  clear h_block_quad h_gs_quad h_step_one_pair h_preInv_init PreInv accOf h_bits_fold
  clear h_slotList_degsL h_filter_flatMap_eq blockLR pairBitsGen
  clear h_midTrie_spec h_cycLen_eq cycLenTrie h_getM_eq h_range_trie1 h_mIdx_spec mIdxOf h_allMs_mem
  clear allMs degsL degsR

  
  
  
  let IsWfMatTrie2 (nSrc nDst : ℕ) (tr : KhNatTrie (KhNatTrie KhFrac)) : Prop :=
    IsCanonicalTrie2 tr ∧
    ∀ t s v, khTrieGet2 tr t s = some v →
      t < nDst ∧ s < nSrc ∧ IsWfFrac v ∧ khFracIsZero v = false

  let matVal (tr : KhNatTrie (KhNatTrie KhFrac)) (t s : ℕ) : ℚ :=
    khFracToRat ((khTrieGet2 tr t s).getD khFracZero)

  let addMatEntry (mTrie : KhNatTrie (KhNatTrie KhFrac)) (sGid tGid : ℕ) (val : KhFrac) :
      KhNatTrie (KhNatTrie KhFrac) :=
    if khFracIsZero val then mTrie
    else
      let cur := (khTrieGet2 mTrie tGid sGid).getD khFracZero
      let nv := khFracAdd cur val
      khTrieSet2 mTrie tGid sGid (if khFracIsZero nv then none else some nv)

  have h_wfMat_empty : ∀ nSrc nDst : ℕ,
      IsWfMatTrie2 nSrc nDst .empty ∧ ∀ t s : ℕ, matVal .empty t s = 0 := by
    intro nSrc nDst
    refine ⟨⟨h_can2_empty, fun t s v hget => by simp [khTrieGet2, khTrieGet] at hget⟩,
      fun t s => ?_⟩
    simp [matVal, khTrieGet2, khTrieGet, h_rat_zero]

  have h_addMatEntry_spec : ∀ (nSrc nDst : ℕ) (mTrie : KhNatTrie (KhNatTrie KhFrac))
      (s0 t0 : ℕ) (val : KhFrac),
      IsWfMatTrie2 nSrc nDst mTrie → s0 < nSrc → t0 < nDst → IsWfFrac val →
      let mTrie' := addMatEntry mTrie s0 t0 val
      IsWfMatTrie2 nSrc nDst mTrie' ∧
      ∀ t s : ℕ, matVal mTrie' t s =
        matVal mTrie t s + (if t = t0 ∧ s = s0 then khFracToRat val else 0) := by
    intro nSrc nDst mTrie s0 t0 val ⟨hCan2, hEntries⟩ hs0 ht0 hWfVal
    dsimp only [addMatEntry]
    cases hz : khFracIsZero val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      set cur := (khTrieGet2 mTrie t0 s0).getD khFracZero
      have hWfCur : IsWfFrac cur := by
        dsimp [cur]
        cases hget : khTrieGet2 mTrie t0 s0 with
        | none => exact h_wf_zero
        | some v => exact (hEntries t0 s0 v hget).2.2.1
      obtain ⟨hWfNv, hRatNv⟩ := h_frac_add cur val hWfCur hWfVal
      set nv := khFracAdd cur val
      set opt := if khFracIsZero nv then none else some nv
      refine ⟨⟨h_can2_set mTrie t0 s0 opt hCan2, ?_⟩, ?_⟩
      · intro t s v hget'
        rw [h_get2_set2] at hget'
        split_ifs at hget' with hts
        · rcases hts with ⟨rfl, rfl⟩
          dsimp [opt] at hget'
          cases hznv : khFracIsZero nv
          · rw [hznv] at hget'; simp at hget'
            subst hget'
            exact ⟨ht0, hs0, hWfNv, hznv⟩
          · rw [hznv] at hget'; simp at hget'
        · exact hEntries t s v hget'
      · intro t s
        dsimp only [matVal]
        rw [h_get2_set2]
        by_cases hts : t = t0 ∧ s = s0
        · rcases hts with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          dsimp [opt]
          cases hznv : khFracIsZero nv
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]
            exact hRatNv
          · simp only [↓reduceIte, Option.getD_none, h_rat_zero]
            have h0 : khFracToRat nv = 0 := (h_frac_isZero nv hWfNv).mp hznv
            dsimp only [cur, nv] at hRatNv h0
            linarith
        · simp [hts]
    · simp only [↓reduceIte]
      have h0 : khFracToRat val = 0 := (h_frac_isZero val hWfVal).mp hz
      refine ⟨⟨hCan2, hEntries⟩, fun t s => ?_⟩
      rw [h0, ite_self, add_zero]

  have h_eval_flatten : ∀ (nSrc nDst : ℕ) (tr : KhNatTrie (KhNatTrie KhFrac)),
      IsWfMatTrie2 nSrc nDst tr →
      let flt := (khTrieToList tr).foldl (fun acc (t, sTr) =>
        khTrieSet acc t (some (khTrieToList sTr))) .empty
      ∀ (v : Fin nSrc → ℚ) (j : Fin nDst),
        khEvalTrieMat nSrc nDst flt v j = ∑ i : Fin nSrc, matVal tr j.val i.val * v i := by
    have h_flt_lookup : ∀ (entries : List (ℕ × KhNatTrie KhFrac)),
        (entries.map Prod.fst).Nodup →
        let flt := entries.foldl (fun acc (t, sTr) =>
          khTrieSet acc t (some (khTrieToList sTr))) .empty
        (∀ t sTr, (t, sTr) ∈ entries → khTrieGet flt t = some (khTrieToList sTr)) ∧
        (∀ t, t ∉ entries.map Prod.fst → khTrieGet flt t = none) := by
      intro entries
      induction entries using List.reverseRecOn with
      | nil =>
          intro _
          dsimp only
          constructor
          · intro _ _ h; cases h
          · intro _ _; simp [khTrieGet]
      | append_singleton pref e ih =>
          rcases e with ⟨t0, sTr0⟩
          intro hnd
          rw [List.map_append, List.nodup_append] at hnd
          obtain ⟨hnd_p, _, hdisj⟩ := hnd
          obtain ⟨ih_in, ih_out⟩ := ih hnd_p
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨?_, ?_⟩
          · intro t sTr hmem
            rw [h_get_set]
            rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hp | heq
            · have hne : t ≠ t0 := fun ht => by
                subst ht
                exact hdisj t (List.mem_map_of_mem hp) t (by simp) rfl
              rw [if_neg hne]; exact ih_in t sTr hp
            · injection heq with ht hs; subst ht hs; simp
          · intro t hnot
            rw [List.map_append] at hnot
            have hne : t ≠ t0 := fun ht => hnot (by simp [ht])
            rw [h_get_set, if_neg hne]
            exact ih_out t (fun hp => hnot (List.mem_append_left _ hp))
    intro nSrc nDst tr ⟨hCan2, hEntries⟩ flt v j
    obtain ⟨hnd_tr, hmem_tr⟩ := h_toList tr hCan2.1
    obtain ⟨h_in, h_out⟩ := h_flt_lookup (khTrieToList tr) hnd_tr
    unfold khEvalTrieMat
    cases hrow : khTrieGet tr j.val with
    | none =>
        have hnot : j.val ∉ (khTrieToList tr).map Prod.fst := by
          intro hm; rw [List.mem_map] at hm
          obtain ⟨⟨t', sTr'⟩, hmem, ht'⟩ := hm; dsimp at ht'; subst ht'
          have hg := (hmem_tr j.val sTr').mp hmem
          rw [hrow] at hg; cases hg
        have hf_none : khTrieGet flt j.val = none := h_out j.val hnot
        rw [hf_none]; simp only [Option.getD_none, List.map_nil, List.sum_nil]
        symm; apply Finset.sum_eq_zero; intro i _
        have hg2 : khTrieGet2 tr j.val i.val = none := by simp [khTrieGet2, hrow]
        simp [matVal, hg2, h_rat_zero]
    | some sTr =>
        have hf_some : khTrieGet flt j.val = some (khTrieToList sTr) :=
          h_in j.val sTr ((hmem_tr j.val sTr).mpr hrow)
        rw [hf_some]; simp only [Option.getD_some]
        have hCan_sTr : IsCanonicalTrie sTr := (hCan2.2 j.val sTr hrow).1
        obtain ⟨hnd_sTr, hmem_sTr⟩ := h_toList sTr hCan_sTr
        let ks := (khTrieToList sTr).map Prod.fst
        let fNat (k : ℕ) : ℚ := if h : k < nSrc then matVal tr j.val k * v ⟨k, h⟩ else 0
        have h_map_eq : (khTrieToList sTr).map (fun (i, c) =>
            if h : i < nSrc then khFracToRat c * v ⟨i, h⟩ else 0) = ks.map fNat := by
          rw [List.map_map]
          apply List.map_congr_left
          rintro ⟨i, c⟩ hic
          have hg_ic : khTrieGet2 tr j.val i = some c := by
            simp [khTrieGet2, hrow, (hmem_sTr i c).mp hic]
          have hmv : matVal tr j.val i = khFracToRat c := by simp [matVal, hg_ic]
          dsimp [fNat]; rw [hmv]
        rw [h_map_eq, ← List.sum_toFinset fNat hnd_sTr]
        have h_ks_lt : ∀ k ∈ ks, k < nSrc := by
          intro k hk; rw [List.mem_map] at hk
          obtain ⟨⟨k', c⟩, hkc, rfl⟩ := hk
          have hg_kc : khTrieGet2 tr j.val k' = some c := by
            simp [khTrieGet2, hrow, (hmem_sTr k' c).mp hkc]
          exact (hEntries j.val k' c hg_kc).2.1
        let S : Finset (Fin nSrc) := Finset.univ.filter (fun i : Fin nSrc => i.val ∈ ks)
        have h_img : S.image Fin.val = ks.toFinset := by
          ext k
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_toFinset]
          exact ⟨fun ⟨_, hi, heq⟩ => heq ▸ hi, fun hk => ⟨⟨k, h_ks_lt k hk⟩, hk, rfl⟩⟩
        rw [← h_img, Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
        have h_S_congr : ∑ x ∈ S, fNat x.val = ∑ x ∈ S, matVal tr j.val x.val * v x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          simp [fNat, x.isLt]
        rw [h_S_congr]
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro x _ hx_not
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx_not
        have hg_none : khTrieGet sTr x.val = none := by
          cases hg : khTrieGet sTr x.val with
          | none => rfl
          | some c =>
              exfalso
              exact hx_not (List.mem_map_of_mem ((hmem_sTr x.val c).mpr hg))
        have hg2_none : khTrieGet2 tr j.val x.val = none := by simp [khTrieGet2, hrow, hg_none]
        simp [matVal, hg2_none, h_rat_zero]

  
  have h_triples_fold : ∀ (nSrc nDst : ℕ) (srcBMap tgtBMap : KhNatTrie ℕ)
      (triples : List (ℕ × ℕ × ℕ)) (scale : KhFrac) (mInit : KhNatTrie (KhNatTrie KhFrac)),
      (∀ b0 sG, khTrieGet srcBMap b0 = some sG → sG < nSrc) →
      (∀ b1 tG, khTrieGet tgtBMap b1 = some tG → tG < nDst) →
      IsWfFrac scale →
      IsWfMatTrie2 nSrc nDst mInit →
      let upd := triples.foldl (fun mAcc (b0, b1, wt) =>
        match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
        | some sG, some tG => addMatEntry mAcc sG tG (khFracMul scale (true, wt, 1))
        | _, _ => mAcc) mInit
      IsWfMatTrie2 nSrc nDst upd ∧
      (∀ tG sG : ℕ,
        ((∀ b0, khTrieGet srcBMap b0 ≠ some sG) ∨ (∀ b1, khTrieGet tgtBMap b1 ≠ some tG)) →
        matVal upd tG sG = matVal mInit tG sG) ∧
      (∀ (tG sG bits0 bits1 : ℕ),
        (∀ b0, khTrieGet srcBMap b0 = some sG ↔ b0 = bits0) →
        (∀ b1, khTrieGet tgtBMap b1 = some tG ↔ b1 = bits1) →
        matVal upd tG sG = matVal mInit tG sG +
          khFracToRat scale *
            (((triples.filter (fun tr => Nat.beq tr.1 bits0 && Nat.beq tr.2.1 bits1)).map
              (fun tr => (tr.2.2 : ℚ))).sum)) := by
    intro nSrc nDst srcBMap tgtBMap triples scale
    induction triples with
    | nil =>
        intro mInit _ _ _ hWfInit
        refine ⟨hWfInit, fun _ _ _ => rfl, fun _ _ _ _ _ _ => ?_⟩
        simp
    | cons tr rest ih =>
        rcases tr with ⟨b0, b1, wt⟩
        intro mInit hSrc hTgt hWfScale hWfInit
        simp only [List.foldl_cons, List.filter_cons]
        cases hs : khTrieGet srcBMap b0 with
        | none =>
            obtain ⟨hWfU, hUnch, hHit⟩ := ih mInit hSrc hTgt hWfScale hWfInit
            refine ⟨hWfU, hUnch, ?_⟩
            intro tG sG bits0 bits1 hiff0 hiff1
            have hb0_ne : Nat.beq b0 bits0 = false := by
              rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
              intro heq; subst heq
              have := (hiff0 b0).mpr rfl
              rw [hs] at this; cases this
            simp [hb0_ne, hHit tG sG bits0 bits1 hiff0 hiff1]
        | some sG0 =>
            cases ht : khTrieGet tgtBMap b1 with
            | none =>
                obtain ⟨hWfU, hUnch, hHit⟩ := ih mInit hSrc hTgt hWfScale hWfInit
                refine ⟨hWfU, hUnch, ?_⟩
                intro tG sG bits0 bits1 hiff0 hiff1
                have hb1_ne : Nat.beq b1 bits1 = false := by
                  rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
                  intro heq; subst heq
                  have := (hiff1 b1).mpr rfl
                  rw [ht] at this; cases this
                simp [hb1_ne, hHit tG sG bits0 bits1 hiff0 hiff1]
            | some tG0 =>
                obtain ⟨hWfProd, hRatProd⟩ := h_frac_mul scale (true, wt, 1) hWfScale (h_wf_nat true wt)
                rw [h_rat_nat wt] at hRatProd
                obtain ⟨hWfStep, hMvStep⟩ := h_addMatEntry_spec nSrc nDst mInit sG0 tG0
                  (khFracMul scale (true, wt, 1)) hWfInit (hSrc b0 sG0 hs) (hTgt b1 tG0 ht) hWfProd
                obtain ⟨hWfU, hUnch, hHit⟩ := ih _ hSrc hTgt hWfScale hWfStep
                refine ⟨hWfU, ?_, ?_⟩
                · intro tG sG hor
                  rw [hUnch tG sG hor, hMvStep tG sG]
                  have hne : ¬(tG = tG0 ∧ sG = sG0) := by
                    rintro ⟨rfl, rfl⟩
                    rcases hor with h1 | h2
                    · exact h1 b0 hs
                    · exact h2 b1 ht
                  rw [if_neg hne, add_zero]
                · intro tG sG bits0 bits1 hiff0 hiff1
                  rw [hHit tG sG bits0 bits1 hiff0 hiff1, hMvStep tG sG]
                  by_cases hmatch : b0 = bits0 ∧ b1 = bits1
                  · rcases hmatch with ⟨rfl, rfl⟩
                    have hs_eq : sG0 = sG := Option.some.inj (hs.symm.trans ((hiff0 b0).mpr rfl))
                    have ht_eq : tG0 = tG := Option.some.inj (ht.symm.trans ((hiff1 b1).mpr rfl))
                    subst hs_eq ht_eq
                    simp only [and_self, ↓reduceIte, hRatProd, h_nat_beq_refl b0,
                      h_nat_beq_refl b1, Bool.and_self, List.map_cons, List.sum_cons]
                    ring
                  · have hne_ts : ¬(tG = tG0 ∧ sG = sG0) := by
                      rintro ⟨rfl, rfl⟩
                      exact hmatch ⟨(hiff0 b0).mp hs, (hiff1 b1).mp ht⟩
                    have hcond_f : (Nat.beq b0 bits0 && Nat.beq b1 bits1) = false := by
                      cases hb0 : Nat.beq b0 bits0 <;> cases hb1 : Nat.beq b1 bits1 <;> simp
                      exact absurd ⟨Nat.eq_of_beq_eq_true hb0, Nat.eq_of_beq_eq_true hb1⟩ hmatch
                    simp [hne_ts, hcond_f]

  have h_evalCobLc_mem : ∀ (lc : KhCobLinComb) (p : ℕ × KhFrac),
      (lc.map Prod.fst).Nodup → p ∈ lc → evalCobLc lc p.1 = khFracToRat p.2 := by
    intro lc
    induction lc with
    | nil => intro _ _ hp; cases hp
    | cons q0 rest ih =>
        intro p hnd hp
        rw [List.map_cons, List.nodup_cons] at hnd
        unfold evalCobLc
        rw [List.filter_cons]
        rcases List.mem_cons.mp hp with rfl | hrest
        · simp only [h_nat_beq_refl p.1, ↓reduceIte, List.map_cons, List.sum_cons]
          have h_emp : rest.filter (fun r => Nat.beq r.1 p.1) = [] := by
            rw [List.filter_eq_nil_iff]
            intro r hr
            simp only [Bool.not_eq_true, Bool.eq_false_iff, Ne, Nat.beq_eq]
            intro heq; exact hnd.1 (heq ▸ List.mem_map_of_mem hr)
          rw [h_emp]; simp
        · have hne : p.1 ≠ q0.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hrest)
          have hbeq : Nat.beq q0.1 p.1 = false := by
            rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact Ne.symm hne
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          exact ih p hnd.2 hrest

  have h_range_single_sum : ∀ (N m0 : ℕ) (val : ℚ),
      m0 < N →
      ((List.range N).map (fun m => if m = m0 then val else 0)).sum = val := by
    intro N m0 val
    induction N with
    | zero => intro h; omega
    | succ N ih =>
        intro hlt
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases hmN : m0 = N
        · subst hmN
          simp only [↓reduceIte]
          have h0 : ((List.range m0).map (fun m => if m = m0 then val else 0)).sum = 0 := by
            apply List.sum_eq_zero
            intro x hx; rw [List.mem_map] at hx
            obtain ⟨m, hm, rfl⟩ := hx
            have := List.mem_range.mp hm
            rw [if_neg (by omega)]
          rw [h0, zero_add]
        · rw [if_neg (Ne.symm hmN), add_zero]
          exact ih (by omega)

  have h_lc_closedPair_sum : ∀ (lc : KhCobLinComb) (N : ℕ) (F : ℕ → ℚ),
      (∀ p ∈ lc, p.1 < N) →
      (lc.map (fun p => khFracToRat p.2 * F p.1)).sum =
        ((List.range N).map (fun m => evalCobLc lc m * F m)).sum := by
    intro lc N F
    induction lc with
    | nil =>
        intro _
        simp only [List.map_nil, List.sum_nil]
        symm; apply List.sum_eq_zero
        intro x hx; rw [List.mem_map] at hx
        obtain ⟨m, _, rfl⟩ := hx
        simp [evalCobLc]
    | cons p0 rest ih =>
        intro hlt
        have hp0_lt : p0.1 < N := hlt p0 List.mem_cons_self
        have h_eval_cons : ∀ m : ℕ,
            evalCobLc (p0 :: rest) m =
              (if m = p0.1 then khFracToRat p0.2 else 0) + evalCobLc rest m := by
          intro m
          unfold evalCobLc
          rw [List.filter_cons]
          by_cases hm : m = p0.1
          · subst hm; simp
          · have hbeq : Nat.beq p0.1 m = false := by
              rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact Ne.symm hm
            simp [hm, hbeq]
        have h_map_split : (List.range N).map (fun m => evalCobLc (p0 :: rest) m * F m) =
            (List.range N).map (fun m =>
              (if m = p0.1 then khFracToRat p0.2 * F p0.1 else 0) + evalCobLc rest m * F m) := by
          apply List.map_congr_left
          intro m _
          rw [h_eval_cons m, add_mul]
          congr 1
          by_cases hm : m = p0.1 <;> simp [hm]
        rw [h_map_split, List.sum_map_add, h_range_single_sum N p0.1 _ hp0_lt,
            ← ih (fun p hp => hlt p (List.mem_cons_of_mem p0 hp)), List.map_cons, List.sum_cons]

  have h_tangleDiffEntry_mem : ∀ (X : KhTangleComplex) (h : ℤ) (i j : ℕ) (lc : KhCobLinComb),
      ((khGetDiff X h).map Prod.fst).Nodup →
      ((i, j), lc) ∈ khGetDiff X h →
      tangleDiffEntry X h i j = evalCobLc lc := by
    intro X h i j lc hnd hmem
    have h_find : ∀ (es : List ((ℕ × ℕ) × KhCobLinComb)),
        (es.map Prod.fst).Nodup → ((i, j), lc) ∈ es →
        es.find? (fun e => Nat.beq e.1.1 i && Nat.beq e.1.2 j) = some ((i, j), lc) := by
      intro es
      induction es with
      | nil => intro _ hm; cases hm
      | cons e rest ihe =>
          intro hnd_e hm
          rw [List.map_cons, List.nodup_cons] at hnd_e
          rcases List.mem_cons.mp hm with rfl | hrest
          · simp [List.find?]
          · have hne : e.1 ≠ (i, j) := fun heq => hnd_e.1 (heq ▸ List.mem_map_of_mem hrest)
            have hcond : (Nat.beq e.1.1 i && Nat.beq e.1.2 j) = false := by
              cases h1 : Nat.beq e.1.1 i <;> cases h2 : Nat.beq e.1.2 j <;> simp
              exact absurd (Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)) hne
            simp [List.find?, hcond, ihe hnd_e.2 hrest]
    unfold tangleDiffEntry
    rw [h_find (khGetDiff X h) hnd hmem]

  have h_tangleDiffEntry_none : ∀ (X : KhTangleComplex) (h : ℤ) (i j : ℕ),
      (∀ lc, ((i, j), lc) ∉ khGetDiff X h) →
      tangleDiffEntry X h i j = fun _ => 0 := by
    intro X h i j hnot
    have hf : (khGetDiff X h).find? (fun e => Nat.beq e.1.1 i && Nat.beq e.1.2 j) = none := by
      rw [List.find?_eq_none]
      rintro ⟨⟨i', j'⟩, lc⟩ hmem
      simp only [Bool.not_eq_true]
      cases h1 : Nat.beq i' i <;> cases h2 : Nat.beq j' j <;> simp
      exact absurd hmem (by
        rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]; exact hnot lc)
    unfold tangleDiffEntry; rw [hf]

  have h_closedPairMap_zero : ∀ (mA0 mA1 mFix : KhMatching) (b0 b1 : ℕ),
      closedPairMap B mA0 mA1 mFix (fun _ => 0) b0 b1 = 0 := by
    intro mA0 mA1 mFix b0 b1
    unfold closedPairMap
    apply List.sum_eq_zero
    intro x hx; rw [List.mem_map] at hx
    obtain ⟨mA, _, rfl⟩ := hx; ring

  
  let cwttEntry (g0 g1 : CpucPairGen) : ℚ :=
    let (a0, iL0, b0_deg, iR0, bits0) := g0
    let (a1, jL1, b1_deg, jR1, bits1) := g1
    let ML0 := ((khGetObjs XL a0).getD iL0 ([], 0)).1
    let MR0 := ((khGetObjs XR b0_deg).getD iR0 ([], 0)).1
    let ML1 := ((khGetObjs XL a1).getD jL1 ([], 0)).1
    let MR1 := ((khGetObjs XR b1_deg).getD jR1 ([], 0)).1
    if a1 = a0 + 1 ∧ b1_deg = b0_deg ∧ jR1 = iR0 then
      closedPairMap B ML0 ML1 MR1 (tangleDiffEntry XL a0 iL0 jL1) bits0 bits1
    else if a1 = a0 ∧ jL1 = iL0 ∧ b1_deg = b0_deg + 1 then
      (if khIntEven a1 then (1 : ℚ) else -1) *
        closedPairMap B MR0 MR1 ML1 (tangleDiffEntry XR b0_deg iR0 jR1) bits0 bits1
    else 0

  let CacheSound (bC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) : Prop :=
    ∀ k1 k2 k3 k4 ts, khTrieGet4 bC k1 k2 k3 k4 = some ts →
      ts = khClosedPairBlock P.frontier (getM k1) k2 (getM k3) (getM k4)

  let StepInv (processed : List (ℤ × ℕ × ℤ × ℕ))
      (st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) : Prop :=
    let (inTr, outTr, bC) := st
    IsWfMatTrie2 P.n0 P.n1 inTr ∧
    IsWfMatTrie2 P.n1 P.n2 outTr ∧
    CacheSound bC ∧
    (∀ sG < (slotList 0).length, ∀ tG < (slotList 1).length,
      let g0 := (slotList 0).getD sG (0, 0, 0, 0, 0)
      let g1 := (slotList 1).getD tG (0, 0, 0, 0, 0)
      matVal inTr tG sG =
        if (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ∈ processed then cwttEntry g0 g1 else 0) ∧
    (∀ sG < (slotList 1).length, ∀ tG < (slotList 2).length,
      let g0 := (slotList 1).getD sG (0, 0, 0, 0, 0)
      let g1 := (slotList 2).getD tG (0, 0, 0, 0, 0)
      matVal outTr tG sG =
        if (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ∈ processed then cwttEntry g0 g1 else 0)

  
  have h_one_lc_fold : ∀ (degSlot : ℕ) (nS nT : ℕ)
      (srcBMap tgtBMap : KhNatTrie ℕ)
      (k1 k3 k4 : ℕ) (sgnFrac : KhFrac) (useSgn : Bool)
      (lc : KhCobLinComb)
      (st0 : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))
      )),
      degSlot < 2 →
      nS = (if degSlot = 0 then P.n0 else P.n1) →
      nT = (if degSlot = 0 then P.n1 else P.n2) →
      (∀ b0 sG, khTrieGet srcBMap b0 = some sG → sG < nS) →
      (∀ b1 tG, khTrieGet tgtBMap b1 = some tG → tG < nT) →
      IsWfFrac sgnFrac →
      (∀ mv ∈ lc, IsWfFrac mv.2) →
      IsWfMatTrie2 P.n0 P.n1 st0.1 →
      IsWfMatTrie2 P.n1 P.n2 st0.2.1 →
      CacheSound st0.2.2 →
      let res := lc.foldl (fun (iT2, oT2, bC2) (mA, coeff) =>
        let scaleC := if useSgn then khFracMul sgnFrac coeff else coeff
        let (triples, bC3) := match khTrieGet4 bC2 k1 mA k3 k4 with
          | some ts => (ts, bC2)
          | none =>
              let ts := khClosedPairBlock P.frontier (getM k1) mA (getM k3) (getM k4)
              (ts, khTrieSet4 bC2 k1 mA k3 k4 (some ts))
        let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
          match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
          | some sG, some tG => addMatEntry mAcc sG tG (khFracMul scaleC (true, wt, 1))
          | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
        if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3)) st0
      let actBefore := if Nat.beq degSlot 0 then st0.1 else st0.2.1
      let actAfter := if Nat.beq degSlot 0 then res.1 else res.2.1
      let othBefore := if Nat.beq degSlot 0 then st0.2.1 else st0.1
      let othAfter := if Nat.beq degSlot 0 then res.2.1 else res.1
      IsWfMatTrie2 P.n0 P.n1 res.1 ∧
      IsWfMatTrie2 P.n1 P.n2 res.2.1 ∧
      CacheSound res.2.2 ∧
      othAfter = othBefore ∧
      (∀ tG sG : ℕ,
        ((∀ b0, khTrieGet srcBMap b0 ≠ some sG) ∨ (∀ b1, khTrieGet tgtBMap b1 ≠ some tG)) →
        matVal actAfter tG sG = matVal actBefore tG sG) ∧
      (∀ (tG sG bits0 bits1 : ℕ),
        (∀ b0, khTrieGet srcBMap b0 = some sG ↔ b0 = bits0) →
        (∀ b1, khTrieGet tgtBMap b1 = some tG ↔ b1 = bits1) →
        matVal actAfter tG sG = matVal actBefore tG sG +
          (if useSgn then khFracToRat sgnFrac else 1) *
            ((lc.map (fun p =>
              khFracToRat p.2 *
                (((khClosedPairBlock P.frontier (getM k1) p.1 (getM k3) (getM k4)).filter
                  (fun tr => Nat.beq tr.1 bits0 && Nat.beq tr.2.1 bits1)).map
                  (fun tr => (tr.2.2 : ℚ))).sum)).sum)) := by
    intro degSlot nS nT srcBMap tgtBMap k1 k3 k4 sgnFrac useSgn lc
    induction lc with
    | nil =>
        intro st0 _ _ _ _ _ _ _ hWf0 hWf1 hCS
        refine ⟨hWf0, hWf1, hCS, rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => ?_⟩
        simp
    | cons mc rest ih =>
        rcases mc with ⟨mA, coeff⟩
        intro st0 hSlot hnS hnT hSrc hTgt hWfSgn hWfLc hWf0 hWf1 hCS
        rcases st0 with ⟨iT0, oT0, bC0⟩
        have hWfCoeff : IsWfFrac coeff := hWfLc (mA, coeff) List.mem_cons_self
        let scaleC := if useSgn then khFracMul sgnFrac coeff else coeff
        have hWfScaleC : IsWfFrac scaleC := by
          dsimp [scaleC]; cases useSgn
          · exact hWfCoeff
          · exact (h_frac_mul sgnFrac coeff hWfSgn hWfCoeff).1
        have hRatScaleC : khFracToRat scaleC =
            (if useSgn then khFracToRat sgnFrac else 1) * khFracToRat coeff := by
          dsimp [scaleC]; cases useSgn
          · simp
          · simp [(h_frac_mul sgnFrac coeff hWfSgn hWfCoeff).2]
        have h_cache_step :
            let tb := match khTrieGet4 bC0 k1 mA k3 k4 with
              | some ts => (ts, bC0)
              | none =>
                  let ts := khClosedPairBlock P.frontier (getM k1) mA (getM k3) (getM k4)
                  (ts, khTrieSet4 bC0 k1 mA k3 k4 (some ts))
            tb.1 = khClosedPairBlock P.frontier (getM k1) mA (getM k3) (getM k4) ∧
            CacheSound tb.2 := by
          cases hget : khTrieGet4 bC0 k1 mA k3 k4 with
          | some ts =>
              exact ⟨hCS k1 mA k3 k4 ts hget, hCS⟩
          | none =>
              refine ⟨rfl, ?_⟩
              intro a1 a2 a3 a4 ts' hget'
              rw [h_get4_set4] at hget'
              split_ifs at hget' with hk
              · rcases hk with ⟨rfl, rfl, rfl, rfl⟩
                injection hget' with heq; exact heq.symm
              · exact hCS a1 a2 a3 a4 ts' hget'
        let act0 := if Nat.beq degSlot 0 then iT0 else oT0
        have hWfAct0 : IsWfMatTrie2 nS nT act0 := by
          rcases (by omega : degSlot = 0 ∨ degSlot = 1) with rfl | rfl
          · simp only [ ↓reduceIte] at hnS hnT
            subst hnS hnT; exact hWf0
          · simp only [Nat.reduceEqDiff, ↓reduceIte] at hnS hnT
            subst hnS hnT; exact hWf1
        obtain ⟨hts_eq, hCS1⟩ := h_cache_step
        set tb := match khTrieGet4 bC0 k1 mA k3 k4 with
          | some ts => (ts, bC0)
          | none =>
              let ts := khClosedPairBlock P.frontier (getM k1) mA (getM k3) (getM k4)
              (ts, khTrieSet4 bC0 k1 mA k3 k4 (some ts))
        obtain ⟨hWfUpd, hUnch1, hHit1⟩ :=
          h_triples_fold nS nT srcBMap tgtBMap tb.1 scaleC act0 hSrc hTgt hWfScaleC hWfAct0
        set updTrie := tb.1.foldl (fun mAcc (b0, b1, wt) =>
          match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
          | some sG, some tG => addMatEntry mAcc sG tG (khFracMul scaleC (true, wt, 1))
          | _, _ => mAcc) act0
        let st1 := if Nat.beq degSlot 0 then (updTrie, oT0, tb.2) else (iT0, updTrie, tb.2)
        have hWf1_0 : IsWfMatTrie2 P.n0 P.n1 st1.1 := by
          rcases (by omega : degSlot = 0 ∨ degSlot = 1) with rfl | rfl
          · simp only [↓reduceIte] at hnS hnT; subst hnS hnT; exact hWfUpd
          · exact hWf0
        have hWf1_1 : IsWfMatTrie2 P.n1 P.n2 st1.2.1 := by
          rcases (by omega : degSlot = 0 ∨ degSlot = 1) with rfl | rfl
          · exact hWf1
          · simp only [Nat.reduceEqDiff, ↓reduceIte] at hnS hnT; subst hnS hnT; exact hWfUpd
        have h_act1 : (if Nat.beq degSlot 0 then st1.1 else st1.2.1) = updTrie := by
          rcases (by omega : degSlot = 0 ∨ degSlot = 1) with rfl | rfl <;> rfl
        have h_oth1 : (if Nat.beq degSlot 0 then st1.2.1 else st1.1) =
            (if Nat.beq degSlot 0 then oT0 else iT0) := by
          rcases (by omega : degSlot = 0 ∨ degSlot = 1) with rfl | rfl <;> rfl
        have hCS1' : CacheSound st1.2.2 := by
          rcases (by omega : degSlot = 0 ∨ degSlot = 1) with rfl | rfl <;> exact hCS1
        obtain ⟨hWfF0, hWfF1, hCSF, hOthF, hUnchF, hHitF⟩ :=
          ih st1 hSlot hnS hnT hSrc hTgt hWfSgn
            (fun mv hmv => hWfLc mv (List.mem_cons_of_mem (mA, coeff) hmv))
            hWf1_0 hWf1_1 hCS1'
        simp only [List.foldl_cons]
        refine ⟨hWfF0, hWfF1, hCSF, hOthF.trans h_oth1, ?_, ?_⟩
        · intro tG sG hor
          rw [hUnchF tG sG hor, h_act1, hUnch1 tG sG hor]
        · intro tG sG bits0 bits1 hiff0 hiff1
          rw [hHitF tG sG bits0 bits1 hiff0 hiff1, h_act1,
              hHit1 tG sG bits0 bits1 hiff0 hiff1, hts_eq, hRatScaleC,
              List.map_cons, List.sum_cons]
          ring

  have h_stepActive_preserves : ∀ (processed : List (ℤ × ℕ × ℤ × ℕ))
      (quad : ℤ × ℕ × ℤ × ℕ)
      (st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))),
      quad ∈ P.activePairs →
      quad ∉ processed →
      StepInv processed st →
      StepInv (processed ++ [quad]) (khPairStepActive P st quad) := by
    intro processed quad st hq_in hq_fresh hInv
    rcases st with ⟨inTr, outTr, bCache⟩
    rcases quad with ⟨a, iL, b, iR⟩
    obtain ⟨hWfIn, hWfOut, hCS0, hVal0, hVal1⟩ := hInv
    obtain ⟨degSlot, hSlot2, srcBMap, hSrcGet⟩ := (hActRevMem (a, iL, b, iR)).mp hq_in
    obtain ⟨hSlot3, hab_src, ha_lo, _, hiL_len, hiR_len, _⟩ :=
      hPairDom a iL b iR degSlot srcBMap hSrcGet
    obtain ⟨_, ha_lt_hi⟩ := hAct_lt_hi (a, iL, b, iR) hq_in
    unfold khPairStepActive
    dsimp only
    rw [hSrcGet]
    dsimp only
    let nS := if degSlot = 0 then P.n0 else P.n1
    let nT := if degSlot = 0 then P.n1 else P.n2
    let Ls := slotList degSlot
    let Lt := slotList (degSlot + 1)
    have hnS_len : nS = Ls.length := by
      rcases (by omega : degSlot = 0 ∨ degSlot = 1) with rfl | rfl
      · exact hPn0
      · exact hPn1
    have hnT_len : nT = Lt.length := by
      rcases (by omega : degSlot = 0 ∨ degSlot = 1) with rfl | rfl
      · exact hPn1
      · exact hPn2
    have hSrc_lt : ∀ b0 sG, khTrieGet srcBMap b0 = some sG → sG < nS := by
      intro b0 sG hb0
      have hlt := ((hPairGid degSlot hSlot3 a iL b iR b0 sG).mp ⟨srcBMap, hSrcGet, hb0⟩).1
      rw [hnS_len]; exact hlt
    have hSrc_quad_none : ∀ sG < Ls.length,
        let g0 := Ls.getD sG (0, 0, 0, 0, 0)
        (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ≠ (a, iL, b, iR) →
        ∀ b0, khTrieGet srcBMap b0 ≠ some sG := by
      intro sG hsG
      dsimp only
      intro hneq b0 hb0
      have hgeq := ((hPairGid degSlot hSlot3 a iL b iR b0 sG).mp ⟨srcBMap, hSrcGet, hb0⟩).2
      change Ls.getD sG (0, 0, 0, 0, 0) = (a, iL, b, iR, b0) at hgeq
      apply hneq; rw [hgeq]
    have hSrc_iff : ∀ sG < Ls.length, ∀ bits0 : ℕ,
        Ls.getD sG (0, 0, 0, 0, 0) = (a, iL, b, iR, bits0) →
        ∀ b0, khTrieGet srcBMap b0 = some sG ↔ b0 = bits0 := by
      intro sG hsG bits0 hgeq b0
      constructor
      · intro hb0
        have hgeq' := ((hPairGid degSlot hSlot3 a iL b iR b0 sG).mp ⟨srcBMap, hSrcGet, hb0⟩).2
        have := hgeq.symm.trans hgeq'
        injection this with _ t1; injection t1 with _ t2; injection t2 with _ t3
        injection t3 with _ t4; exact t4.symm
      · rintro rfl
        obtain ⟨bm, hbm_get, hb0⟩ :=
          (hPairGid degSlot hSlot3 a iL b iR b0 sG).mpr ⟨hsG, hgeq⟩
        rw [hSrcGet] at hbm_get
        injection hbm_get with hpair; injection hpair with _ hbm_eq; subst hbm_eq; exact hb0
    let midL0 := (khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0
    let midR0 := (khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0
    have h_midL0_M : getM midL0 = ((khGetObjs XL a).getD iL ([], 0)).1 :=
      (h_midL_lookup a iL ha_lo (by omega) hiL_len).2
    have h_midR0_M : getM midR0 = ((khGetObjs XR b).getD iR ([], 0)).1 :=
      (h_midR_lookup b iR hiR_len).2

    
    let edgesL := (khTrieGet2 P.outLTrie (khEncodeInt a) iL).getD []
    obtain ⟨hedgesL_nd, hedgesL_mem⟩ := h_outL_spec a iL ha_lo ha_lt_hi
    let stepEdgeL := fun (stE : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))))
        (e : ℕ × KhCobLinComb) =>
      let (iT, oT, bC) := stE
      let (jL, lc) := e
      match khTrieGet4 P.pairTrie (khEncodeInt (a + 1)) jL (khEncodeInt b) iR with
      | none => (iT, oT, bC)
      | some (_, tgtBMap) =>
          let midL1 := (khTrieGet2 P.midLTrie (khEncodeInt (a + 1)) jL).getD 0
          lc.foldl (fun (iT2, oT2, bC2) (mL, coeff) =>
            let (triples, bC3) := match khTrieGet4 bC2 midL0 mL midL1 midR0 with
              | some ts => (ts, bC2)
              | none =>
                  let ts := khClosedPairBlock P.frontier (getM midL0) mL (getM midL1) (getM midR0)
                  (ts, khTrieSet4 bC2 midL0 mL midL1 midR0 (some ts))
            let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
              match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
              | some sG, some tG => addMatEntry mAcc sG tG (khFracMul coeff (true, wt, 1))
              | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
            if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
            (iT, oT, bC)

    have h_edgesL_fold : ∀ (es : List (ℕ × KhCobLinComb))
        (stE : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
          KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))),
        (es.map Prod.fst).Nodup →
        (∀ e ∈ es, e ∈ edgesL) →
        IsWfMatTrie2 P.n0 P.n1 stE.1 →
        IsWfMatTrie2 P.n1 P.n2 stE.2.1 →
        CacheSound stE.2.2 →
        let res := es.foldl stepEdgeL stE
        let actBefore := if Nat.beq degSlot 0 then stE.1 else stE.2.1
        let actAfter := if Nat.beq degSlot 0 then res.1 else res.2.1
        let othBefore := if Nat.beq degSlot 0 then stE.2.1 else stE.1
        let othAfter := if Nat.beq degSlot 0 then res.2.1 else res.1
        IsWfMatTrie2 P.n0 P.n1 res.1 ∧
        IsWfMatTrie2 P.n1 P.n2 res.2.1 ∧
        CacheSound res.2.2 ∧
        othAfter = othBefore ∧
        (∀ sG < Ls.length, ∀ tG < Lt.length,
          let g0 := Ls.getD sG (0, 0, 0, 0, 0)
          let g1 := Lt.getD tG (0, 0, 0, 0, 0)
          matVal actAfter tG sG = matVal actBefore tG sG +
            if (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
               g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧
               g1.2.1 ∈ es.map Prod.fst then
              closedPairMap B
                (((khGetObjs XL a).getD iL ([], 0)).1)
                (((khGetObjs XL (a + 1)).getD g1.2.1 ([], 0)).1)
                (((khGetObjs XR b).getD iR ([], 0)).1)
                (tangleDiffEntry XL a iL g1.2.1) g0.2.2.2.2 g1.2.2.2.2
            else 0) := by
      intro es
      induction es with
      | nil =>
          intro stE _ _ hW0 hW1 hCS
          refine ⟨hW0, hW1, hCS, rfl, ?_⟩
          intro sG _ tG _; simp
      | cons e rest ihe =>
          rcases e with ⟨jL, lc⟩
          intro stE hnd_es hsub_es hW0 hW1 hCS
          rw [List.map_cons, List.nodup_cons] at hnd_es
          have hjL_in_XL : ((iL, jL), lc) ∈ khGetDiff XL a :=
            (hedgesL_mem jL lc).mp (hsub_es (jL, lc) List.mem_cons_self)
          obtain ⟨_, hjL_lt_o1, _, hlc_nd, hlc_wf, hlc_cob⟩ :=
            (hDiffSpec_XL a).2.1 ((iL, jL), lc) hjL_in_XL
          have htde_eq : tangleDiffEntry XL a iL jL = evalCobLc lc :=
            h_tangleDiffEntry_mem XL a iL jL lc (hDiffSpec_XL a).1 hjL_in_XL
          rcases stE with ⟨iT0, oT0, bC0⟩
          rw [List.foldl_cons]
          cases htgt : khTrieGet4 P.pairTrie (khEncodeInt (a + 1)) jL (khEncodeInt b) iR with
          | none =>
              have h_hd : stepEdgeL (iT0, oT0, bC0) (jL, lc) = (iT0, oT0, bC0) := by
                dsimp only [stepEdgeL]; rw [htgt]
              rw [h_hd]
              obtain ⟨hWF0, hWF1, hCSF, hOthF, hMvF⟩ :=
                ihe (iT0, oT0, bC0) hnd_es.2
                  (fun e' he' => hsub_es e' (List.mem_cons_of_mem (jL, lc) he')) hW0 hW1 hCS
              refine ⟨hWF0, hWF1, hCSF, hOthF, ?_⟩
              intro sG hsG tG htG
              rw [hMvF sG hsG tG htG]
              set g0 := Ls.getD sG (0, 0, 0, 0, 0)
              set g1 := Lt.getD tG (0, 0, 0, 0, 0)
              refine congrArg (_ + ·) ?_
              by_cases hjL_g1 : g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧ g1.2.1 = jL
              · exfalso
                have hg1_eq : g1 = (a + 1, jL, b, iR, g1.2.2.2.2) := by
                  rcases g1 with ⟨x1, x2, x3, x4, x5⟩
                  dsimp at hjL_g1 ⊢; rw [hjL_g1.1, hjL_g1.2.2.2, hjL_g1.2.1, hjL_g1.2.2.1]
                obtain ⟨bm, hbm_get, _⟩ :=
                  (hPairGid (degSlot + 1) (by omega) (a + 1) jL b iR g1.2.2.2.2 tG).mpr ⟨htG, hg1_eq⟩
                rw [htgt] at hbm_get; cases hbm_get
              · have hiff_c : ((g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧
                    g1.2.1 ∈ rest.map Prod.fst) ↔
                  ((g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧
                    g1.2.1 ∈ ((jL, lc) :: rest).map Prod.fst) := by
                  simp only [List.map_cons, List.mem_cons]
                  constructor
                  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, Or.inr h5⟩
                  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
                    · exact absurd ⟨h2, h3, h4, h5⟩ hjL_g1
                    · exact ⟨h1, h2, h3, h4, h5⟩
                by_cases hc : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧ g1.2.1 ∈ rest.map Prod.fst
                · rw [if_pos hc, if_pos (hiff_c.mp hc)]
                · rw [if_neg hc, if_neg (fun h => hc (hiff_c.mpr h))]
          | some tsPair =>
              rcases tsPair with ⟨tgtSlot, tgtBMap⟩
              obtain ⟨htSlot3, hab_tgt, ha1_lo, ha1_hi, _, _, _⟩ :=
                hPairDom (a + 1) jL b iR tgtSlot tgtBMap htgt
              have htSlot_eq : tgtSlot = degSlot + 1 := by omega
              subst tgtSlot
              let midL1 := (khTrieGet2 P.midLTrie (khEncodeInt (a + 1)) jL).getD 0
              have h_hd : stepEdgeL (iT0, oT0, bC0) (jL, lc) =
                  lc.foldl (fun (iT2, oT2, bC2) (mL, coeff) =>
                    let scaleC := if false then khFracMul khFracOne coeff else coeff
                    let (triples, bC3) := match khTrieGet4 bC2 midL0 mL midL1 midR0 with
                      | some ts => (ts, bC2)
                      | none =>
                          let ts := khClosedPairBlock P.frontier (getM midL0) mL (getM midL1) (getM midR0)
                          (ts, khTrieSet4 bC2 midL0 mL midL1 midR0 (some ts))
                    let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
                      match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
                      | some sG, some tG => addMatEntry mAcc sG tG (khFracMul scaleC (true, wt, 1))
                      | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
                    if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
                    (iT0, oT0, bC0) := by
                dsimp only [stepEdgeL]; rw [htgt]; rfl
              rw [h_hd]
              have hTgt_lt : ∀ b1 tG, khTrieGet tgtBMap b1 = some tG → tG < nT := by
                intro b1 tG hb1
                have hlt := ((hPairGid (degSlot + 1) htSlot3 (a + 1) jL b iR b1 tG).mp
                  ⟨tgtBMap, htgt, hb1⟩).1
                rw [hnT_len]; exact hlt
              have h_midL1_M : getM midL1 = ((khGetObjs XL (a + 1)).getD jL ([], 0)).1 :=
                (h_midL_lookup (a + 1) jL ha1_lo ha1_hi hjL_lt_o1).2
              obtain ⟨hW1_0, hW1_1, hCS1, hOth1, hUnch1, hHit1⟩ :=
                h_one_lc_fold degSlot nS nT srcBMap tgtBMap midL0 midL1 midR0 khFracOne false
                  lc (iT0, oT0, bC0) hSlot2 rfl rfl hSrc_lt hTgt_lt h_wf_one
                  (fun mv hmv => (hlc_wf mv hmv).1) hW0 hW1 hCS
              obtain ⟨hWF0, hWF1, hCSF, hOthF, hMvF⟩ :=
                ihe _ hnd_es.2
                  (fun e' he' => hsub_es e' (List.mem_cons_of_mem (jL, lc) he'))
                  hW1_0 hW1_1 hCS1
              refine ⟨hWF0, hWF1, hCSF, hOthF.trans hOth1, ?_⟩
              intro sG hsG tG htG
              dsimp only
              have hm := hMvF sG hsG tG htG; dsimp only at hm; rw [hm]
              set g0 := Ls.getD sG (0, 0, 0, 0, 0)
              set g1 := Lt.getD tG (0, 0, 0, 0, 0)
              by_cases hmatch : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                  g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧ g1.2.1 = jL
              · obtain ⟨hg0_q, hg1_a, hg1_b, hg1_iR, hg1_jL⟩ := hmatch
                have hg0_eq : g0 = (a, iL, b, iR, g0.2.2.2.2) := by
                  rcases g0 with ⟨x1, x2, x3, x4, x5⟩
                  dsimp at hg0_q ⊢
                  injection hg0_q with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
                  rw [h1, h2, h3, h4]
                have hg1_eq : g1 = (a + 1, jL, b, iR, g1.2.2.2.2) := by
                  rcases g1 with ⟨x1, x2, x3, x4, x5⟩
                  dsimp at hg1_a hg1_b hg1_iR hg1_jL ⊢
                  rw [hg1_a, hg1_jL, hg1_b, hg1_iR]
                have hiff0 := hSrc_iff sG hsG g0.2.2.2.2 hg0_eq
                have hiff1 : ∀ b1, khTrieGet tgtBMap b1 = some tG ↔ b1 = g1.2.2.2.2 := by
                  intro b1
                  constructor
                  · intro hb1
                    have hgeq' := ((hPairGid (degSlot + 1) htSlot3 (a + 1) jL b iR b1 tG).mp
                      ⟨tgtBMap, htgt, hb1⟩).2
                    have := hg1_eq.symm.trans hgeq'
                    injection this with _ t1; injection t1 with _ t2; injection t2 with _ t3
                    injection t3 with _ t4; exact t4.symm
                  · rintro rfl
                    obtain ⟨bm, hbm_get, hb1⟩ :=
                      (hPairGid (degSlot + 1) htSlot3 (a + 1) jL b iR g1.2.2.2.2 tG).mpr ⟨htG, hg1_eq⟩
                    rw [htgt] at hbm_get
                    injection hbm_get with hpair; injection hpair with _ hbm_eq; subst bm; exact hb1
                rw [hHit1 tG sG g0.2.2.2.2 g1.2.2.2.2 hiff0 hiff1]
                have h_rest_f : ¬((g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧ g1.2.1 ∈ rest.map Prod.fst) := by
                  rintro ⟨_, _, _, _, hm⟩; rw [hg1_jL] at hm; exact hnd_es.1 hm
                have h_cons_t : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧
                    g1.2.1 ∈ ((jL, lc) :: rest).map Prod.fst :=
                  ⟨hg0_q, hg1_a, hg1_b, hg1_iR, by simp [hg1_jL]⟩
                rw [if_neg h_rest_f, add_zero, if_pos h_cons_t]
                simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hg1_jL]
                refine congrArg (_ + ·) ?_
                rw [hP_frontier, h_midL0_M, h_midL1_M, h_midR0_M, htde_eq]
                have h_lc_lt : ∀ p ∈ lc, p.1 < 1 <<< (khCyclesOfMatchings
                    (((khGetObjs XL a).getD iL ([], 0)).1)
                    (((khGetObjs XL (a + 1)).getD jL ([], 0)).1)).length := by
                  intro p hp
                  have heval := h_evalCobLc_mem lc p hlc_nd hp
                  obtain ⟨hwf_p, hnz_p⟩ := hlc_wf p hp
                  have hrat_nz : khFracToRat p.2 ≠ 0 := by
                    intro h0; have := (h_frac_isZero p.2 hwf_p).mpr h0; rw [this] at hnz_p; cases hnz_p
                  exact (hlc_cob p.1 (by rw [heval]; exact hrat_nz)).1
                unfold closedPairMap
                generalize @khClosedPairBlock = cpb
                exact h_lc_closedPair_sum lc
                  (1 <<< (khCyclesOfMatchings
                    (((khGetObjs XL a).getD iL ([], 0)).1)
                    (((khGetObjs XL (a + 1)).getD jL ([], 0)).1)).length)
                  (fun mA =>
                    (((cpb B
                      (((khGetObjs XL a).getD iL ([], 0)).1) mA
                      (((khGetObjs XL (a + 1)).getD jL ([], 0)).1)
                      (((khGetObjs XR b).getD iR ([], 0)).1)).filter (fun tr =>
                        Nat.beq tr.1 g0.2.2.2.2 && Nat.beq tr.2.1 g1.2.2.2.2)).map
                      (fun tr => (tr.2.2 : ℚ))).sum)
                  h_lc_lt
              · have h_disj : (∀ b0, khTrieGet srcBMap b0 ≠ some sG) ∨
                    (∀ b1, khTrieGet tgtBMap b1 ≠ some tG) := by
                  by_cases hq0 : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR)
                  · right
                    intro b1 hb1
                    have hg1' := ((hPairGid (degSlot + 1) htSlot3 (a + 1) jL b iR b1 tG).mp
                      ⟨tgtBMap, htgt, hb1⟩).2
                    apply hmatch
                    refine ⟨hq0, ?_⟩
                    change g1 = (a + 1, jL, b, iR, b1) at hg1'
                    rw [hg1']; exact ⟨rfl, rfl, rfl, rfl⟩
                  · exact Or.inl (hSrc_quad_none sG hsG hq0)
                rw [hUnch1 tG sG h_disj]
                refine congrArg (_ + ·) ?_
                have hiff_c : ((g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧
                    g1.2.1 ∈ rest.map Prod.fst) ↔
                  ((g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧
                    g1.2.1 ∈ ((jL, lc) :: rest).map Prod.fst) := by
                  simp only [List.map_cons, List.mem_cons]
                  constructor
                  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, Or.inr h5⟩
                  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
                    · exact absurd ⟨h1, h2, h3, h4, h5⟩ hmatch
                    · exact ⟨h1, h2, h3, h4, h5⟩
                by_cases hc : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a + 1 ∧ g1.2.2.1 = b ∧ g1.2.2.2.1 = iR ∧ g1.2.1 ∈ rest.map Prod.fst
                · rw [if_pos hc, if_pos (hiff_c.mp hc)]
                · rw [if_neg hc, if_neg (fun h => hc (hiff_c.mpr h))]

    obtain ⟨hWL0, hWL1, hCSL, hOthL, hMvL⟩ :=
      h_edgesL_fold edgesL (inTr, outTr, bCache) hedgesL_nd (fun _ h => h) hWfIn hWfOut hCS0
    set stAfterL := edgesL.foldl stepEdgeL (inTr, outTr, bCache)

    
    let sgn : KhFrac := if khIntEven a then khFracOne else khFracNegOne
    have hWfSgn : IsWfFrac sgn := by dsimp [sgn]; split_ifs; exact h_wf_one; exact h_wf_negOne
    have hRatSgn : khFracToRat sgn = if khIntEven a then (1 : ℚ) else -1 := by
      dsimp [sgn]; cases khIntEven a <;> simp [h_rat_one, h_rat_negOne]
    let edgesR := (khTrieGet2 P.outRTrie (khEncodeInt b) iR).getD []
    obtain ⟨hedgesR_nd, hedgesR_mem⟩ := h_outR_spec b iR
    let stepEdgeR := fun (stE : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))))
        (e : ℕ × KhCobLinComb) =>
      let (iT, oT, bC) := stE
      let (jR, lc) := e
      match khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt (b + 1)) jR with
      | none => (iT, oT, bC)
      | some (_, tgtBMap) =>
          let midR1 := (khTrieGet2 P.midRTrie (khEncodeInt (b + 1)) jR).getD 0
          lc.foldl (fun (iT2, oT2, bC2) (mR, coeff) =>
            let sCoeff := khFracMul sgn coeff
            let (triples, bC3) := match khTrieGet4 bC2 midR0 mR midR1 midL0 with
              | some ts => (ts, bC2)
              | none =>
                  let ts := khClosedPairBlock P.frontier (getM midR0) mR (getM midR1) (getM midL0)
                  (ts, khTrieSet4 bC2 midR0 mR midR1 midL0 (some ts))
            let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
              match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
              | some sG, some tG => addMatEntry mAcc sG tG (khFracMul sCoeff (true, wt, 1))
              | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
            if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
            (iT, oT, bC)

    have h_edgesR_fold : ∀ (es : List (ℕ × KhCobLinComb))
        (stE : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
          KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))),
        (es.map Prod.fst).Nodup →
        (∀ e ∈ es, e ∈ edgesR) →
        IsWfMatTrie2 P.n0 P.n1 stE.1 →
        IsWfMatTrie2 P.n1 P.n2 stE.2.1 →
        CacheSound stE.2.2 →
        let res := es.foldl stepEdgeR stE
        let actBefore := if Nat.beq degSlot 0 then stE.1 else stE.2.1
        let actAfter := if Nat.beq degSlot 0 then res.1 else res.2.1
        let othBefore := if Nat.beq degSlot 0 then stE.2.1 else stE.1
        let othAfter := if Nat.beq degSlot 0 then res.2.1 else res.1
        IsWfMatTrie2 P.n0 P.n1 res.1 ∧
        IsWfMatTrie2 P.n1 P.n2 res.2.1 ∧
        CacheSound res.2.2 ∧
        othAfter = othBefore ∧
        (∀ sG < Ls.length, ∀ tG < Lt.length,
          let g0 := Ls.getD sG (0, 0, 0, 0, 0)
          let g1 := Lt.getD tG (0, 0, 0, 0, 0)
          matVal actAfter tG sG = matVal actBefore tG sG +
            if (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
               g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧
               g1.2.2.2.1 ∈ es.map Prod.fst then
              (if khIntEven a then (1 : ℚ) else -1) *
                closedPairMap B
                  (((khGetObjs XR b).getD iR ([], 0)).1)
                  (((khGetObjs XR (b + 1)).getD g1.2.2.2.1 ([], 0)).1)
                  (((khGetObjs XL a).getD iL ([], 0)).1)
                  (tangleDiffEntry XR b iR g1.2.2.2.1) g0.2.2.2.2 g1.2.2.2.2
            else 0) := by
      intro es
      induction es with
      | nil =>
          intro stE _ _ hW0 hW1 hCS
          refine ⟨hW0, hW1, hCS, rfl, ?_⟩
          intro sG _ tG _; simp
      | cons e rest ihe =>
          rcases e with ⟨jR, lc⟩
          intro stE hnd_es hsub_es hW0 hW1 hCS
          rw [List.map_cons, List.nodup_cons] at hnd_es
          have hjR_in_XR : ((iR, jR), lc) ∈ khGetDiff XR b :=
            (hedgesR_mem jR lc).mp (hsub_es (jR, lc) List.mem_cons_self)
          obtain ⟨_, hjR_lt_o1, _, hlc_nd, hlc_wf, hlc_cob⟩ :=
            (hDiffSpec_XR b).2.1 ((iR, jR), lc) hjR_in_XR
          have htde_eq : tangleDiffEntry XR b iR jR = evalCobLc lc :=
            h_tangleDiffEntry_mem XR b iR jR lc (hDiffSpec_XR b).1 hjR_in_XR
          rcases stE with ⟨iT0, oT0, bC0⟩
          rw [List.foldl_cons]
          cases htgt : khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt (b + 1)) jR with
          | none =>
              have h_hd : stepEdgeR (iT0, oT0, bC0) (jR, lc) = (iT0, oT0, bC0) := by
                dsimp only [stepEdgeR]; rw [htgt]
              rw [h_hd]
              obtain ⟨hWF0, hWF1, hCSF, hOthF, hMvF⟩ :=
                ihe (iT0, oT0, bC0) hnd_es.2
                  (fun e' he' => hsub_es e' (List.mem_cons_of_mem (jR, lc) he')) hW0 hW1 hCS
              refine ⟨hWF0, hWF1, hCSF, hOthF, ?_⟩
              intro sG hsG tG htG
              rw [hMvF sG hsG tG htG]
              set g0 := Ls.getD sG (0, 0, 0, 0, 0)
              set g1 := Lt.getD tG (0, 0, 0, 0, 0)
              refine congrArg (_ + ·) ?_
              by_cases hjR_g1 : g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧ g1.2.2.2.1 = jR
              · exfalso
                have hg1_eq : g1 = (a, iL, b + 1, jR, g1.2.2.2.2) := by
                  rcases g1 with ⟨x1, x2, x3, x4, x5⟩
                  dsimp at hjR_g1 ⊢; rw [hjR_g1.1, hjR_g1.2.1, hjR_g1.2.2.1, hjR_g1.2.2.2]
                obtain ⟨bm, hbm_get, _⟩ :=
                  (hPairGid (degSlot + 1) (by omega) a iL (b + 1) jR g1.2.2.2.2 tG).mpr ⟨htG, hg1_eq⟩
                rw [htgt] at hbm_get; cases hbm_get
              · have hiff_c : ((g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧
                    g1.2.2.2.1 ∈ rest.map Prod.fst) ↔
                  ((g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧
                    g1.2.2.2.1 ∈ ((jR, lc) :: rest).map Prod.fst) := by
                  simp only [List.map_cons, List.mem_cons]
                  constructor
                  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, Or.inr h5⟩
                  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
                    · exact absurd ⟨h2, h3, h4, h5⟩ hjR_g1
                    · exact ⟨h1, h2, h3, h4, h5⟩
                by_cases hc : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧ g1.2.2.2.1 ∈ rest.map Prod.fst
                · rw [if_pos hc, if_pos (hiff_c.mp hc)]
                · rw [if_neg hc, if_neg (fun h => hc (hiff_c.mpr h))]
          | some tsPair =>
              rcases tsPair with ⟨tgtSlot, tgtBMap⟩
              obtain ⟨htSlot3, hab_tgt, _, _, _, _, _⟩ :=
                hPairDom a iL (b + 1) jR tgtSlot tgtBMap htgt
              have htSlot_eq : tgtSlot = degSlot + 1 := by omega
              subst tgtSlot
              let midR1 := (khTrieGet2 P.midRTrie (khEncodeInt (b + 1)) jR).getD 0
              have h_hd : stepEdgeR (iT0, oT0, bC0) (jR, lc) =
                  lc.foldl (fun (iT2, oT2, bC2) (mR, coeff) =>
                    let scaleC := if true then khFracMul sgn coeff else coeff
                    let (triples, bC3) := match khTrieGet4 bC2 midR0 mR midR1 midL0 with
                      | some ts => (ts, bC2)
                      | none =>
                          let ts := khClosedPairBlock P.frontier (getM midR0) mR (getM midR1) (getM midL0)
                          (ts, khTrieSet4 bC2 midR0 mR midR1 midL0 (some ts))
                    let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
                      match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
                      | some sG, some tG => addMatEntry mAcc sG tG (khFracMul scaleC (true, wt, 1))
                      | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
                    if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
                    (iT0, oT0, bC0) := by
                dsimp only [stepEdgeR]; rw [htgt]; rfl
              rw [h_hd]
              have hTgt_lt : ∀ b1 tG, khTrieGet tgtBMap b1 = some tG → tG < nT := by
                intro b1 tG hb1
                have hlt := ((hPairGid (degSlot + 1) htSlot3 a iL (b + 1) jR b1 tG).mp
                  ⟨tgtBMap, htgt, hb1⟩).1
                rw [hnT_len]; exact hlt
              have h_midR1_M : getM midR1 = ((khGetObjs XR (b + 1)).getD jR ([], 0)).1 :=
                (h_midR_lookup (b + 1) jR hjR_lt_o1).2
              obtain ⟨hW1_0, hW1_1, hCS1, hOth1, hUnch1, hHit1⟩ :=
                h_one_lc_fold degSlot nS nT srcBMap tgtBMap midR0 midR1 midL0 sgn true
                  lc (iT0, oT0, bC0) hSlot2 rfl rfl hSrc_lt hTgt_lt hWfSgn
                  (fun mv hmv => (hlc_wf mv hmv).1) hW0 hW1 hCS
              obtain ⟨hWF0, hWF1, hCSF, hOthF, hMvF⟩ :=
                ihe _ hnd_es.2
                  (fun e' he' => hsub_es e' (List.mem_cons_of_mem (jR, lc) he'))
                  hW1_0 hW1_1 hCS1
              refine ⟨hWF0, hWF1, hCSF, hOthF.trans hOth1, ?_⟩
              intro sG hsG tG htG
              dsimp only
              have hm := hMvF sG hsG tG htG; dsimp only at hm; rw [hm]
              set g0 := Ls.getD sG (0, 0, 0, 0, 0)
              set g1 := Lt.getD tG (0, 0, 0, 0, 0)
              by_cases hmatch : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                  g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧ g1.2.2.2.1 = jR
              · obtain ⟨hg0_q, hg1_a, hg1_iL, hg1_b, hg1_jR⟩ := hmatch
                have hg0_eq : g0 = (a, iL, b, iR, g0.2.2.2.2) := by
                  rcases g0 with ⟨x1, x2, x3, x4, x5⟩
                  dsimp at hg0_q ⊢
                  injection hg0_q with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
                  rw [h1, h2, h3, h4]
                have hg1_eq : g1 = (a, iL, b + 1, jR, g1.2.2.2.2) := by
                  rcases g1 with ⟨x1, x2, x3, x4, x5⟩
                  dsimp at hg1_a hg1_iL hg1_b hg1_jR ⊢
                  rw [hg1_a, hg1_iL, hg1_b, hg1_jR]
                have hiff0 := hSrc_iff sG hsG g0.2.2.2.2 hg0_eq
                have hiff1 : ∀ b1, khTrieGet tgtBMap b1 = some tG ↔ b1 = g1.2.2.2.2 := by
                  intro b1
                  constructor
                  · intro hb1
                    have hgeq' := ((hPairGid (degSlot + 1) htSlot3 a iL (b + 1) jR b1 tG).mp
                      ⟨tgtBMap, htgt, hb1⟩).2
                    have := hg1_eq.symm.trans hgeq'
                    injection this with _ t1; injection t1 with _ t2; injection t2 with _ t3
                    injection t3 with _ t4; exact t4.symm
                  · rintro rfl
                    obtain ⟨bm, hbm_get, hb1⟩ :=
                      (hPairGid (degSlot + 1) htSlot3 a iL (b + 1) jR g1.2.2.2.2 tG).mpr ⟨htG, hg1_eq⟩
                    rw [htgt] at hbm_get
                    injection hbm_get with hpair; injection hpair with _ hbm_eq; subst bm; exact hb1
                rw [hHit1 tG sG g0.2.2.2.2 g1.2.2.2.2 hiff0 hiff1]
                have h_rest_f : ¬((g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧ g1.2.2.2.1 ∈ rest.map Prod.fst) := by
                  rintro ⟨_, _, _, _, hm⟩; rw [hg1_jR] at hm; exact hnd_es.1 hm
                have h_cons_t : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧
                    g1.2.2.2.1 ∈ ((jR, lc) :: rest).map Prod.fst :=
                  ⟨hg0_q, hg1_a, hg1_iL, hg1_b, by simp [hg1_jR]⟩
                rw [if_neg h_rest_f, add_zero, if_pos h_cons_t]
                simp only [↓reduceIte, hRatSgn, hg1_jR]
                refine congrArg (_ + ·) ?_
                refine congrArg (fun x : ℚ => (if khIntEven a then (1 : ℚ) else -1) * x) ?_
                rw [hP_frontier, h_midR0_M, h_midR1_M, h_midL0_M, htde_eq]
                have h_lc_lt : ∀ p ∈ lc, p.1 < 1 <<< (khCyclesOfMatchings
                    (((khGetObjs XR b).getD iR ([], 0)).1)
                    (((khGetObjs XR (b + 1)).getD jR ([], 0)).1)).length := by
                  intro p hp
                  have heval := h_evalCobLc_mem lc p hlc_nd hp
                  obtain ⟨hwf_p, hnz_p⟩ := hlc_wf p hp
                  have hrat_nz : khFracToRat p.2 ≠ 0 := by
                    intro h0; have := (h_frac_isZero p.2 hwf_p).mpr h0; rw [this] at hnz_p; cases hnz_p
                  exact (hlc_cob p.1 (by rw [heval]; exact hrat_nz)).1
                unfold closedPairMap
                generalize @khClosedPairBlock = cpb
                exact h_lc_closedPair_sum lc
                  (1 <<< (khCyclesOfMatchings
                    (((khGetObjs XR b).getD iR ([], 0)).1)
                    (((khGetObjs XR (b + 1)).getD jR ([], 0)).1)).length)
                  (fun mA =>
                    (((cpb B
                      (((khGetObjs XR b).getD iR ([], 0)).1) mA
                      (((khGetObjs XR (b + 1)).getD jR ([], 0)).1)
                      (((khGetObjs XL a).getD iL ([], 0)).1)).filter (fun tr =>
                        Nat.beq tr.1 g0.2.2.2.2 && Nat.beq tr.2.1 g1.2.2.2.2)).map
                      (fun tr => (tr.2.2 : ℚ))).sum)
                  h_lc_lt
              · have h_disj : (∀ b0, khTrieGet srcBMap b0 ≠ some sG) ∨
                    (∀ b1, khTrieGet tgtBMap b1 ≠ some tG) := by
                  by_cases hq0 : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR)
                  · right
                    intro b1 hb1
                    have hg1' := ((hPairGid (degSlot + 1) htSlot3 a iL (b + 1) jR b1 tG).mp
                      ⟨tgtBMap, htgt, hb1⟩).2
                    apply hmatch
                    refine ⟨hq0, ?_⟩
                    change g1 = (a, iL, b + 1, jR, b1) at hg1'
                    rw [hg1']; exact ⟨rfl, rfl, rfl, rfl⟩
                  · exact Or.inl (hSrc_quad_none sG hsG hq0)
                rw [hUnch1 tG sG h_disj]
                refine congrArg (_ + ·) ?_
                have hiff_c : ((g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧
                    g1.2.2.2.1 ∈ rest.map Prod.fst) ↔
                  ((g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧
                    g1.2.2.2.1 ∈ ((jR, lc) :: rest).map Prod.fst) := by
                  simp only [List.map_cons, List.mem_cons]
                  constructor
                  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, Or.inr h5⟩
                  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
                    · exact absurd ⟨h1, h2, h3, h4, h5⟩ hmatch
                    · exact ⟨h1, h2, h3, h4, h5⟩
                by_cases hc : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) ∧
                    g1.1 = a ∧ g1.2.1 = iL ∧ g1.2.2.1 = b + 1 ∧ g1.2.2.2.1 ∈ rest.map Prod.fst
                · rw [if_pos hc, if_pos (hiff_c.mp hc)]
                · rw [if_neg hc, if_neg (fun h => hc (hiff_c.mpr h))]

    obtain ⟨hWR0, hWR1, hCSR, hOthR, hMvR⟩ :=
      h_edgesR_fold edgesR stAfterL hedgesR_nd (fun _ h => h) hWL0 hWL1 hCSL
    set stAfterR := edgesR.foldl stepEdgeR stAfterL

    
    have h_act_comb : ∀ sG < Ls.length, ∀ tG < Lt.length,
        let g0 := Ls.getD sG (0, 0, 0, 0, 0)
        let g1 := Lt.getD tG (0, 0, 0, 0, 0)
        let actInit := if Nat.beq degSlot 0 then inTr else outTr
        let actFinal := if Nat.beq degSlot 0 then stAfterR.1 else stAfterR.2.1
        matVal actFinal tG sG = matVal actInit tG sG +
          if (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR) then cwttEntry g0 g1 else 0 := by
      intro sG hsG tG htG
      dsimp only
      rw [hMvR sG hsG tG htG, hMvL sG hsG tG htG, add_assoc]
      refine congrArg (_ + ·) ?_
      set g0 := Ls.getD sG (0, 0, 0, 0, 0)
      set g1 := Lt.getD tG (0, 0, 0, 0, 0)
      by_cases hq0 : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR)
      · rcases g0 with ⟨a0, iL0, b0_deg, iR0, bits0⟩
        rcases g1 with ⟨a1, jL1, b1_deg, jR1, bits1⟩
        dsimp at hq0
        injection hq0 with ha0 t1; injection t1 with hiL0 t2; injection t2 with hb0 hiR0
        subst a0 iL0 b0_deg iR0
        simp only [true_and, ↓reduceIte, cwttEntry]
        by_cases hLcase : a1 = a + 1 ∧ b1_deg = b ∧ jR1 = iR
        · rcases hLcase with ⟨ha1, hb1, hjR1⟩
          subst a1 b1_deg jR1
          have hR_f1 : ¬(a + 1 = a ∧ jL1 = iL ∧ b = b + 1 ∧ iR ∈ edgesR.map Prod.fst) :=
            fun h => by omega
          have hL_t2 : a + 1 = a + 1 ∧ b = b ∧ iR = iR := ⟨rfl, rfl, rfl⟩
          rw [if_neg hR_f1, add_zero, if_pos hL_t2]
          by_cases hjL_mem : jL1 ∈ edgesL.map Prod.fst
          · rw [if_pos ⟨rfl, rfl, rfl, hjL_mem⟩]
          · rw [if_neg (fun h => hjL_mem h.2.2.2)]
            have hnone : ∀ lc, ((iL, jL1), lc) ∉ khGetDiff XL a := by
              intro lc hmem
              exact hjL_mem (List.mem_map_of_mem ((hedgesL_mem jL1 lc).mpr hmem))
            rw [h_tangleDiffEntry_none XL a iL jL1 hnone, h_closedPairMap_zero]
        · by_cases hRcase : a1 = a ∧ jL1 = iL ∧ b1_deg = b + 1
          · rcases hRcase with ⟨ha1, hjL1, hb1⟩
            subst a1 jL1 b1_deg
            have hL_f1 : ¬(a = a + 1 ∧ b + 1 = b ∧ jR1 = iR ∧ iL ∈ edgesL.map Prod.fst) :=
              fun h => by omega
            have hL_f2 : ¬(a = a + 1 ∧ b + 1 = b ∧ jR1 = iR) :=
              fun h => by omega
            have hR_t2 : a = a ∧ iL = iL ∧ b + 1 = b + 1 := ⟨rfl, rfl, rfl⟩
            rw [if_neg hL_f1, zero_add, if_neg hL_f2, if_pos hR_t2]
            by_cases hjR_mem : jR1 ∈ edgesR.map Prod.fst
            · rw [if_pos ⟨rfl, rfl, rfl, hjR_mem⟩]
            · rw [if_neg (fun h => hjR_mem h.2.2.2)]
              have hnone : ∀ lc, ((iR, jR1), lc) ∉ khGetDiff XR b := by
                intro lc hmem
                exact hjR_mem (List.mem_map_of_mem ((hedgesR_mem jR1 lc).mpr hmem))
              rw [h_tangleDiffEntry_none XR b iR jR1 hnone, h_closedPairMap_zero, mul_zero]
          · have hnotL' : ¬(a1 = a + 1 ∧ b1_deg = b ∧ jR1 = iR ∧ jL1 ∈ edgesL.map Prod.fst) :=
              fun ⟨h1, h2, h3, _⟩ => hLcase ⟨h1, h2, h3⟩
            have hnotR' : ¬(a1 = a ∧ jL1 = iL ∧ b1_deg = b + 1 ∧ jR1 ∈ edgesR.map Prod.fst) :=
              fun ⟨h1, h2, h3, _⟩ => hRcase ⟨h1, h2, h3⟩
            rw [if_neg hnotL', if_neg hnotR', add_zero, if_neg hLcase, if_neg hRcase]
      · simp [hq0]

    have hOth_both : (if Nat.beq degSlot 0 then stAfterR.2.1 else stAfterR.1) =
        (if Nat.beq degSlot 0 then outTr else inTr) := hOthR.trans hOthL
    change StepInv (processed ++ [(a, iL, b, iR)]) stAfterR
    refine ⟨hWR0, hWR1, hCSR, ?_, ?_⟩
    · intro sG hsG tG htG
      dsimp only
      rcases (by omega : degSlot = 0 ∨ degSlot = 1) with hds0 | hds1
      · have hbeq : Nat.beq degSlot 0 = true := by rw [hds0]; rfl
        have hLs : Ls = slotList 0 := by dsimp [Ls]; rw [hds0]
        have hLt : Lt = slotList 1 := by dsimp [Lt]; rw [hds0]
        have hm := h_act_comb sG (by rw [hLs]; exact hsG) tG (by rw [hLt]; exact htG)
        dsimp only at hm
        rw [hbeq] at hm
        simp only [↓reduceIte, hLs, hLt] at hm
        rw [hm, hVal0 sG hsG tG htG]
        set g0 := (slotList 0).getD sG (0, 0, 0, 0, 0)
        by_cases hq_eq : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR)
        · simp only [List.mem_append, List.mem_singleton, hq_eq, hq_fresh, or_true, ↓reduceIte, zero_add]
        · by_cases hp : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ∈ processed <;>
            simp only [List.mem_append, List.mem_singleton, hp, hq_eq, or_false, ↓reduceIte, add_zero]
      · have hbeq : Nat.beq degSlot 0 = false := by rw [hds1]; rfl
        have h_oth_in : stAfterR.1 = inTr := by
          rw [hbeq] at hOth_both
          simpa only [Bool.false_eq_true, ↓reduceIte] using hOth_both
        rw [h_oth_in, hVal0 sG hsG tG htG]
        set g0 := (slotList 0).getD sG (0, 0, 0, 0, 0)
        have hne_q : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ≠ (a, iL, b, iR) := by
          intro heq
          have hg0_eq : g0 = (a, iL, b, iR, g0.2.2.2.2) := by
            rcases g0 with ⟨x1, x2, x3, x4, x5⟩
            dsimp at heq ⊢
            injection heq with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
            rw [h1, h2, h3, h4]
          obtain ⟨bm, hbm_get, _⟩ :=
            (hPairGid 0 (by omega) a iL b iR g0.2.2.2.2 sG).mpr ⟨hsG, hg0_eq⟩
          rw [hSrcGet, hds1] at hbm_get; cases hbm_get
        by_cases hp : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ∈ processed <;>
          simp only [List.mem_append, List.mem_singleton, hp, hne_q, or_false, ↓reduceIte]
    · intro sG hsG tG htG
      dsimp only
      rcases (by omega : degSlot = 0 ∨ degSlot = 1) with hds0 | hds1
      · have hbeq : Nat.beq degSlot 0 = true := by rw [hds0]; rfl
        have h_oth_out : stAfterR.2.1 = outTr := by
          rw [hbeq] at hOth_both
          simpa only [↓reduceIte] using hOth_both
        rw [h_oth_out, hVal1 sG hsG tG htG]
        set g0 := (slotList 1).getD sG (0, 0, 0, 0, 0)
        have hne_q : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ≠ (a, iL, b, iR) := by
          intro heq
          have hg0_eq : g0 = (a, iL, b, iR, g0.2.2.2.2) := by
            rcases g0 with ⟨x1, x2, x3, x4, x5⟩
            dsimp at heq ⊢
            injection heq with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
            rw [h1, h2, h3, h4]
          obtain ⟨bm, hbm_get, _⟩ :=
            (hPairGid 1 (by omega) a iL b iR g0.2.2.2.2 sG).mpr ⟨hsG, hg0_eq⟩
          rw [hSrcGet, hds0] at hbm_get; cases hbm_get
        by_cases hp : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ∈ processed <;>
          simp only [List.mem_append, List.mem_singleton, hp, hne_q, or_false, ↓reduceIte]
      · have hbeq : Nat.beq degSlot 0 = false := by rw [hds1]; rfl
        have hLs : Ls = slotList 1 := by dsimp [Ls]; rw [hds1]
        have hLt : Lt = slotList 2 := by dsimp [Lt]; rw [hds1]
        have hm := h_act_comb sG (by rw [hLs]; exact hsG) tG (by rw [hLt]; exact htG)
        dsimp only at hm
        rw [hbeq] at hm
        simp only [Bool.false_eq_true, ↓reduceIte, hLs, hLt] at hm
        rw [hm, hVal1 sG hsG tG htG]
        set g0 := (slotList 1).getD sG (0, 0, 0, 0, 0)
        by_cases hq_eq : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) = (a, iL, b, iR)
        · simp only [List.mem_append, List.mem_singleton, hq_eq, hq_fresh, or_true, ↓reduceIte, zero_add]
        · by_cases hp : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ∈ processed <;>
            simp only [List.mem_append, List.mem_singleton, hp, hq_eq, or_false, ↓reduceIte, add_zero]

  have h_stepInv_final : StepInv P.activePairs
      (P.activePairs.foldl (khPairStepActive P) (.empty, .empty, .empty)) := by
    have h_fold_act : ∀ (qs : List (ℤ × ℕ × ℤ × ℕ)),
        qs.Nodup → (∀ qd ∈ qs, qd ∈ P.activePairs) →
        StepInv qs (qs.foldl (khPairStepActive P) (.empty, .empty, .empty)) := by
      intro qs
      induction qs using List.reverseRecOn with
      | nil =>
          intro _ _
          refine ⟨(h_wfMat_empty P.n0 P.n1).1, (h_wfMat_empty P.n1 P.n2).1,
            fun _ _ _ _ _ h => by simp [khTrieGet4, khTrieGet2, khTrieGet] at h,
            fun sG _ tG _ => ?_, fun sG _ tG _ => ?_⟩
          · simp [(h_wfMat_empty P.n0 P.n1).2]
          · simp [(h_wfMat_empty P.n1 P.n2).2]
      | append_singleton pref qd ihq =>
          intro hnd hsub
          rw [List.nodup_append] at hnd
          obtain ⟨hnd_p, _, hdisj⟩ := hnd
          have hqd_fresh : qd ∉ pref := fun hm => hdisj qd hm qd List.mem_cons_self rfl
          have hqd_in : qd ∈ P.activePairs :=
            hsub qd (List.mem_append_right pref List.mem_cons_self)
          have hIH := ihq hnd_p (fun x hx => hsub x (List.mem_append_left [qd] hx))
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact h_stepActive_preserves pref qd _ hqd_in hqd_fresh hIH
    exact h_fold_act P.activePairs hActRevNd (fun _ h => h)

  obtain ⟨hWfInF, hWfOutF, _, hMatIn_eq, hMatOut_eq⟩ := h_stepInv_final

  
  let extChain (Ls : List CpucPairGen) (n : ℕ) (v : Fin n → ℚ) (g : CpucPairGen) : ℚ :=
    ∑ i : Fin n, if Ls.getD i.val (0, 0, 0, 0, 0) = g then v i else 0

  have h_diff_zero : cpucPairDiff XL XR q 0 = 0 := by
    funext g'
    rcases g' with ⟨a', jL, b', jR, b1⟩
    unfold cpucPairDiff
    dsimp only [Pi.zero_apply]
    cases hcont : (cpucPairGenList XL XR q (a' + b')).contains (a', jL, b', jR, b1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      have h0L : ((List.range (khGetObjs XL (a' - 1)).length).map (fun iL =>
          let ML0 := ((khGetObjs XL (a' - 1)).getD iL ([], 0)).1
          let c0 := (khCyclesOfMatchings ML0 (((khGetObjs XR b').getD jR ([], 0)).1)).length
          ((List.range (1 <<< c0)).map (fun b0 =>
            (0 : ℚ) * closedPairMap XL.frontier ML0 (((khGetObjs XL a').getD jL ([], 0)).1)
              (((khGetObjs XR b').getD jR ([], 0)).1) (tangleDiffEntry XL (a' - 1) iL jL) b0 b1)).sum)).sum = 0 := by
        apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨iL, _, rfl⟩ := hx
        apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨b0, _, rfl⟩ := hy
        ring
      have h0R : ((List.range (khGetObjs XR (b' - 1)).length).map (fun iR =>
          let MR0 := ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
          let c0 := (khCyclesOfMatchings MR0 (((khGetObjs XL a').getD jL ([], 0)).1)).length
          ((List.range (1 <<< c0)).map (fun b0 =>
            (if khIntEven a' then (1 : ℚ) else -1) * (0 : ℚ) *
              closedPairMap XL.frontier MR0 (((khGetObjs XR b').getD jR ([], 0)).1)
                (((khGetObjs XL a').getD jL ([], 0)).1) (tangleDiffEntry XR (b' - 1) iR jR) b0 b1)).sum)).sum = 0 := by
        apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨iR, _, rfl⟩ := hx
        apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨b0, _, rfl⟩ := hy
        ring
      rw [h0L, h0R, add_zero]

  have h_diff_add : ∀ u w : CpucPairGen → ℚ,
      cpucPairDiff XL XR q (u + w) = cpucPairDiff XL XR q u + cpucPairDiff XL XR q w := by
    intro u w
    funext g'
    rcases g' with ⟨a', jL, b', jR, b1⟩
    unfold cpucPairDiff
    dsimp only [Pi.add_apply]
    cases hcont : (cpucPairGenList XL XR q (a' + b')).contains (a', jL, b', jR, b1)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [↓reduceIte]
      have h_L : ∀ iL : ℕ,
          let ML0 := ((khGetObjs XL (a' - 1)).getD iL ([], 0)).1
          let c0 := (khCyclesOfMatchings ML0 (((khGetObjs XR b').getD jR ([], 0)).1)).length
          ((List.range (1 <<< c0)).map (fun b0 =>
            (u (a' - 1, iL, b', jR, b0) + w (a' - 1, iL, b', jR, b0)) *
              closedPairMap XL.frontier ML0 (((khGetObjs XL a').getD jL ([], 0)).1)
                (((khGetObjs XR b').getD jR ([], 0)).1) (tangleDiffEntry XL (a' - 1) iL jL) b0 b1)).sum =
          ((List.range (1 <<< c0)).map (fun b0 =>
            u (a' - 1, iL, b', jR, b0) *
              closedPairMap XL.frontier ML0 (((khGetObjs XL a').getD jL ([], 0)).1)
                (((khGetObjs XR b').getD jR ([], 0)).1) (tangleDiffEntry XL (a' - 1) iL jL) b0 b1)).sum +
          ((List.range (1 <<< c0)).map (fun b0 =>
            w (a' - 1, iL, b', jR, b0) *
              closedPairMap XL.frontier ML0 (((khGetObjs XL a').getD jL ([], 0)).1)
                (((khGetObjs XR b').getD jR ([], 0)).1) (tangleDiffEntry XL (a' - 1) iL jL) b0 b1)).sum := by
        intro iL; simp only [add_mul, List.sum_map_add]
      have h_R : ∀ iR : ℕ,
          let MR0 := ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
          let c0 := (khCyclesOfMatchings MR0 (((khGetObjs XL a').getD jL ([], 0)).1)).length
          let sgn : ℚ := if khIntEven a' then 1 else -1
          ((List.range (1 <<< c0)).map (fun b0 =>
            sgn * (u (a', jL, b' - 1, iR, b0) + w (a', jL, b' - 1, iR, b0)) *
              closedPairMap XL.frontier MR0 (((khGetObjs XR b').getD jR ([], 0)).1)
                (((khGetObjs XL a').getD jL ([], 0)).1) (tangleDiffEntry XR (b' - 1) iR jR) b0 b1)).sum =
          ((List.range (1 <<< c0)).map (fun b0 =>
            sgn * u (a', jL, b' - 1, iR, b0) *
              closedPairMap XL.frontier MR0 (((khGetObjs XR b').getD jR ([], 0)).1)
                (((khGetObjs XL a').getD jL ([], 0)).1) (tangleDiffEntry XR (b' - 1) iR jR) b0 b1)).sum +
          ((List.range (1 <<< c0)).map (fun b0 =>
            sgn * w (a', jL, b' - 1, iR, b0) *
              closedPairMap XL.frontier MR0 (((khGetObjs XR b').getD jR ([], 0)).1)
                (((khGetObjs XL a').getD jL ([], 0)).1) (tangleDiffEntry XR (b' - 1) iR jR) b0 b1)).sum := by
        intro iR
        have h_eq : ∀ b0 : ℕ,
            (if khIntEven a' then (1 : ℚ) else -1) *
              (u (a', jL, b' - 1, iR, b0) + w (a', jL, b' - 1, iR, b0)) *
              closedPairMap XL.frontier (((khGetObjs XR (b' - 1)).getD iR ([], 0)).1)
                (((khGetObjs XR b').getD jR ([], 0)).1)
                (((khGetObjs XL a').getD jL ([], 0)).1) (tangleDiffEntry XR (b' - 1) iR jR) b0 b1 =
            (if khIntEven a' then (1 : ℚ) else -1) * u (a', jL, b' - 1, iR, b0) *
              closedPairMap XL.frontier (((khGetObjs XR (b' - 1)).getD iR ([], 0)).1)
                (((khGetObjs XR b').getD jR ([], 0)).1)
                (((khGetObjs XL a').getD jL ([], 0)).1) (tangleDiffEntry XR (b' - 1) iR jR) b0 b1 +
            (if khIntEven a' then (1 : ℚ) else -1) * w (a', jL, b' - 1, iR, b0) *
              closedPairMap XL.frontier (((khGetObjs XR (b' - 1)).getD iR ([], 0)).1)
                (((khGetObjs XR b').getD jR ([], 0)).1)
                (((khGetObjs XL a').getD jL ([], 0)).1) (tangleDiffEntry XR (b' - 1) iR jR) b0 b1 :=
          fun _ => by ring
        simp only [h_eq, List.sum_map_add]
      simp only [h_L, h_R, List.sum_map_add]
      ring

  have h_diff_finSum : ∀ {n : ℕ} (S : Finset (Fin n)) (f : Fin n → CpucPairGen → ℚ) (g' : CpucPairGen),
      cpucPairDiff XL XR q (∑ i ∈ S, f i) g' = ∑ i ∈ S, cpucPairDiff XL XR q (f i) g' := by
    intro n S f g'
    induction S using Finset.induction_on with
    | empty => simp [h_diff_zero]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, h_diff_add, Pi.add_apply, ih, Finset.sum_insert ha]

  have h_diff_delta : ∀ (h0 h1 : ℤ) (g0 g1 : CpucPairGen) (val : ℚ),
      g0 ∈ cpucPairGenList XL XR q h0 →
      g1 ∈ cpucPairGenList XL XR q h1 →
      cpucPairDiff XL XR q (fun g => if g0 = g then val else 0) g1 = cwttEntry g0 g1 * val := by
    intro h0 h1 g0 g1 val hg0 hg1
    obtain ⟨_, hiL0, hiR0, hbits0⟩ := h_genList_mem h0 g0 hg0
    obtain ⟨hab1, hjL1, hjR1, _⟩ := h_genList_mem h1 g1 hg1
    rcases g0 with ⟨a0, iL0, b0_deg, iR0, bits0⟩
    rcases g1 with ⟨a1, jL1, b1_deg, jR1, bits1⟩
    dsimp at hiL0 hiR0 hbits0 hab1 hjL1 hjR1
    have hcont : (cpucPairGenList XL XR q (a1 + b1_deg)).contains (a1, jL1, b1_deg, jR1, bits1) = true := by
      rw [hab1]; exact List.contains_iff_mem.mpr hg1
    unfold cpucPairDiff
    dsimp only
    rw [hcont]; simp only [↓reduceIte]; rw [hFr_XL]
    dsimp only [cwttEntry]
    by_cases hL : a1 = a0 + 1 ∧ b1_deg = b0_deg ∧ jR1 = iR0
    · obtain ⟨ha1_eq, hb1_eq, hjR1_eq⟩ := hL
      have ha_sub : a1 - 1 = a0 := by omega
      simp only [ha1_eq, hb1_eq, hjR1_eq, and_self, ↓reduceIte]
      have h_sumR_zero : ((List.range (khGetObjs XR (b0_deg - 1)).length).map (fun iR =>
          let MR0 := ((khGetObjs XR (b0_deg - 1)).getD iR ([], 0)).1
          let c0 := (khCyclesOfMatchings MR0 (((khGetObjs XL (a0 + 1)).getD jL1 ([], 0)).1)).length
          ((List.range (1 <<< c0)).map (fun b0 =>
            (if khIntEven (a0 + 1) then (1 : ℚ) else -1) *
              (if (a0, iL0, b0_deg, iR0, bits0) = (a0 + 1, jL1, b0_deg - 1, iR, b0) then val else 0) *
              closedPairMap B MR0 (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)
                (((khGetObjs XL (a0 + 1)).getD jL1 ([], 0)).1)
                (tangleDiffEntry XR (b0_deg - 1) iR iR0) b0 bits1)).sum)).sum = 0 := by
        apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨iR, _, rfl⟩ := hx
        apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨b0, _, rfl⟩ := hy
        have hne : (a0, iL0, b0_deg, iR0, bits0) ≠ (a0 + 1, jL1, b0_deg - 1, iR, b0) := by
          intro h; injection h with h1 _; omega
        rw [if_neg hne]; ring
      have ha_sub2 : a0 + 1 - 1 = a0 := by omega
      simp only [ha_sub2, h_sumR_zero, add_zero]
      have h_innerL : ∀ iL : ℕ,
          let ML0 := ((khGetObjs XL a0).getD iL ([], 0)).1
          let c0 := (khCyclesOfMatchings ML0 (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)).length
          ((List.range (1 <<< c0)).map (fun b0 =>
            (if (a0, iL0, b0_deg, iR0, bits0) = (a0, iL, b0_deg, iR0, b0) then val else 0) *
              closedPairMap B ML0 (((khGetObjs XL (a0 + 1)).getD jL1 ([], 0)).1)
                (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)
                (tangleDiffEntry XL a0 iL jL1) b0 bits1)).sum =
          if iL = iL0 then
            closedPairMap B (((khGetObjs XL a0).getD iL0 ([], 0)).1)
              (((khGetObjs XL (a0 + 1)).getD jL1 ([], 0)).1)
              (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)
              (tangleDiffEntry XL a0 iL0 jL1) bits0 bits1 * val
          else 0 := by
        intro iL
        by_cases hi : iL = iL0
        · subst hi; simp only [↓reduceIte]
          have h_congr : (List.range (1 <<< (khCyclesOfMatchings
              (((khGetObjs XL a0).getD iL ([], 0)).1)
              (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)).length)).map (fun b0 =>
                (if (a0, iL, b0_deg, iR0, bits0) = (a0, iL, b0_deg, iR0, b0) then val else 0) *
                  closedPairMap B (((khGetObjs XL a0).getD iL ([], 0)).1)
                    (((khGetObjs XL (a0 + 1)).getD jL1 ([], 0)).1)
                    (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)
                    (tangleDiffEntry XL a0 iL jL1) b0 bits1) =
              (List.range (1 <<< (khCyclesOfMatchings
              (((khGetObjs XL a0).getD iL ([], 0)).1)
              (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)).length)).map (fun b0 =>
                if b0 = bits0 then
                  closedPairMap B (((khGetObjs XL a0).getD iL ([], 0)).1)
                    (((khGetObjs XL (a0 + 1)).getD jL1 ([], 0)).1)
                    (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)
                    (tangleDiffEntry XL a0 iL jL1) bits0 bits1 * val
                else 0) := by
            apply List.map_congr_left; intro b0 _
            by_cases hb0 : b0 = bits0
            · subst hb0; simp [mul_comm]
            · have hne : (a0, iL, b0_deg, iR0, bits0) ≠ (a0, iL, b0_deg, iR0, b0) := by
                intro h; injection h with _ t1; injection t1 with _ t2; injection t2 with _ t3
                injection t3 with _ t4; exact hb0 t4.symm
              simp [hb0, hne]
          rw [h_congr, h_range_single_sum _ bits0 _ hbits0]
        · rw [if_neg hi]
          apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨b0, _, rfl⟩ := hx
          have hne : (a0, iL0, b0_deg, iR0, bits0) ≠ (a0, iL, b0_deg, iR0, b0) := by
            intro h; injection h with _ t1; injection t1 with t1 _; exact hi t1.symm
          rw [if_neg hne, zero_mul]
      simp only [h_innerL]
      exact h_range_single_sum _ iL0 _ hiL0
    · simp only [hL, ↓reduceIte]
      by_cases hR : a1 = a0 ∧ jL1 = iL0 ∧ b1_deg = b0_deg + 1
      · obtain ⟨ha1_eq, hjL1_eq, hb1_eq⟩ := hR
        simp only [ha1_eq, hjL1_eq, hb1_eq, and_self, ↓reduceIte]
        have h_sumL_zero : ((List.range (khGetObjs XL (a0 - 1)).length).map (fun iL =>
            let ML0 := ((khGetObjs XL (a0 - 1)).getD iL ([], 0)).1
            let c0 := (khCyclesOfMatchings ML0 (((khGetObjs XR (b0_deg + 1)).getD jR1 ([], 0)).1)).length
            ((List.range (1 <<< c0)).map (fun b0 =>
              (if (a0, iL0, b0_deg, iR0, bits0) = (a0 - 1, iL, b0_deg + 1, jR1, b0) then val else 0) *
                closedPairMap B ML0 (((khGetObjs XL a0).getD iL0 ([], 0)).1)
                  (((khGetObjs XR (b0_deg + 1)).getD jR1 ([], 0)).1)
                  (tangleDiffEntry XL (a0 - 1) iL iL0) b0 bits1)).sum)).sum = 0 := by
          apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨iL, _, rfl⟩ := hx
          apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨b0, _, rfl⟩ := hy
          have hne : (a0, iL0, b0_deg, iR0, bits0) ≠ (a0 - 1, iL, b0_deg + 1, jR1, b0) := by
            intro h; injection h with h1 _; omega
          rw [if_neg hne, zero_mul]
        have hb_sub2 : b0_deg + 1 - 1 = b0_deg := by omega
        simp only [h_sumL_zero, zero_add, hb_sub2]
        have hML0_bip : IsBipartiteMatching B col (((khGetObjs XL a0).getD iL0 ([], 0)).1) := by
          rw [List.getD_eq_getElem _ _ hiL0]
          exact hMatch_XL a0 _ (List.getElem_mem hiL0)
        have hMR0_bip : IsBipartiteMatching B col (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1) := by
          rw [List.getD_eq_getElem _ _ hiR0]
          exact hMatch_XR b0_deg _ (List.getElem_mem hiR0)
        have h_cyc_symm : khCyclesOfMatchings
            (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)
            (((khGetObjs XL a0).getD iL0 ([], 0)).1) =
          khCyclesOfMatchings
            (((khGetObjs XL a0).getD iL0 ([], 0)).1)
            (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1) :=
          ((h_cob_bip B col hBip).1 _ _ hMR0_bip hML0_bip).1
        have hbits0_R : bits0 < 1 <<< (khCyclesOfMatchings
            (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)
            (((khGetObjs XL a0).getD iL0 ([], 0)).1)).length := by
          rw [h_cyc_symm]; exact hbits0
        have h_innerR : ∀ iR : ℕ,
            let MR0 := ((khGetObjs XR b0_deg).getD iR ([], 0)).1
            let c0 := (khCyclesOfMatchings MR0 (((khGetObjs XL a0).getD iL0 ([], 0)).1)).length
            ((List.range (1 <<< c0)).map (fun b0 =>
              (if khIntEven a0 then (1 : ℚ) else -1) *
                (if (a0, iL0, b0_deg, iR0, bits0) = (a0, iL0, b0_deg, iR, b0) then val else 0) *
                closedPairMap B MR0 (((khGetObjs XR (b0_deg + 1)).getD jR1 ([], 0)).1)
                  (((khGetObjs XL a0).getD iL0 ([], 0)).1)
                  (tangleDiffEntry XR b0_deg iR jR1) b0 bits1)).sum =
            if iR = iR0 then
              (if khIntEven a0 then (1 : ℚ) else -1) *
                closedPairMap B (((khGetObjs XR b0_deg).getD iR0 ([], 0)).1)
                  (((khGetObjs XR (b0_deg + 1)).getD jR1 ([], 0)).1)
                  (((khGetObjs XL a0).getD iL0 ([], 0)).1)
                  (tangleDiffEntry XR b0_deg iR0 jR1) bits0 bits1 * val
            else 0 := by
          intro iR
          by_cases hi : iR = iR0
          · subst hi; simp only [↓reduceIte]
            have h_congr : (List.range (1 <<< (khCyclesOfMatchings
                (((khGetObjs XR b0_deg).getD iR ([], 0)).1)
                (((khGetObjs XL a0).getD iL0 ([], 0)).1)).length)).map (fun b0 =>
                  (if khIntEven a0 then (1 : ℚ) else -1) *
                    (if (a0, iL0, b0_deg, iR, bits0) = (a0, iL0, b0_deg, iR, b0) then val else 0) *
                    closedPairMap B (((khGetObjs XR b0_deg).getD iR ([], 0)).1)
                      (((khGetObjs XR (b0_deg + 1)).getD jR1 ([], 0)).1)
                      (((khGetObjs XL a0).getD iL0 ([], 0)).1)
                      (tangleDiffEntry XR b0_deg iR jR1) b0 bits1) =
                (List.range (1 <<< (khCyclesOfMatchings
                (((khGetObjs XR b0_deg).getD iR ([], 0)).1)
                (((khGetObjs XL a0).getD iL0 ([], 0)).1)).length)).map (fun b0 =>
                  if b0 = bits0 then
                    (if khIntEven a0 then (1 : ℚ) else -1) *
                      closedPairMap B (((khGetObjs XR b0_deg).getD iR ([], 0)).1)
                        (((khGetObjs XR (b0_deg + 1)).getD jR1 ([], 0)).1)
                        (((khGetObjs XL a0).getD iL0 ([], 0)).1)
                        (tangleDiffEntry XR b0_deg iR jR1) bits0 bits1 * val
                  else 0) := by
              apply List.map_congr_left; intro b0 _
              by_cases hb0 : b0 = bits0
              · subst hb0; simp; ring
              · have hne : (a0, iL0, b0_deg, iR, bits0) ≠ (a0, iL0, b0_deg, iR, b0) := by
                  intro h; injection h with _ t1; injection t1 with _ t2; injection t2 with _ t3
                  injection t3 with _ t4; exact hb0 t4.symm
                simp [hb0, hne]
            rw [h_congr, h_range_single_sum _ bits0 _ hbits0_R]
          · rw [if_neg hi]
            apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨b0, _, rfl⟩ := hx
            have hne : (a0, iL0, b0_deg, iR0, bits0) ≠ (a0, iL0, b0_deg, iR, b0) := by
              intro h; injection h with _ t1; injection t1 with _ t2; injection t2 with _ t3
              injection t3 with t3 _; exact hi t3.symm
            rw [if_neg hne]; ring
        simp only [h_innerR]
        exact h_range_single_sum _ iR0 _ hiR0
      · simp only [hR, ↓reduceIte, zero_mul]
        have h0L : ((List.range (khGetObjs XL (a1 - 1)).length).map (fun iL =>
            let ML0 := ((khGetObjs XL (a1 - 1)).getD iL ([], 0)).1
            let c0 := (khCyclesOfMatchings ML0 (((khGetObjs XR b1_deg).getD jR1 ([], 0)).1)).length
            ((List.range (1 <<< c0)).map (fun b0 =>
              (if (a0, iL0, b0_deg, iR0, bits0) = (a1 - 1, iL, b1_deg, jR1, b0) then val else 0) *
                closedPairMap B ML0 (((khGetObjs XL a1).getD jL1 ([], 0)).1)
                  (((khGetObjs XR b1_deg).getD jR1 ([], 0)).1)
                  (tangleDiffEntry XL (a1 - 1) iL jL1) b0 bits1)).sum)).sum = 0 := by
          apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨iL, _, rfl⟩ := hx
          apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨b0, _, rfl⟩ := hy
          have hne : (a0, iL0, b0_deg, iR0, bits0) ≠ (a1 - 1, iL, b1_deg, jR1, b0) := by
            intro h; injection h with t1 t2; injection t2 with _ t3; injection t3 with t3 t4
            injection t4 with t4 _
            exact hL ⟨by omega, t3.symm, t4.symm⟩
          rw [if_neg hne, zero_mul]
        have h0R : ((List.range (khGetObjs XR (b1_deg - 1)).length).map (fun iR =>
            let MR0 := ((khGetObjs XR (b1_deg - 1)).getD iR ([], 0)).1
            let c0 := (khCyclesOfMatchings MR0 (((khGetObjs XL a1).getD jL1 ([], 0)).1)).length
            ((List.range (1 <<< c0)).map (fun b0 =>
              (if khIntEven a1 then (1 : ℚ) else -1) *
                (if (a0, iL0, b0_deg, iR0, bits0) = (a1, jL1, b1_deg - 1, iR, b0) then val else 0) *
                closedPairMap B MR0 (((khGetObjs XR b1_deg).getD jR1 ([], 0)).1)
                  (((khGetObjs XL a1).getD jL1 ([], 0)).1)
                  (tangleDiffEntry XR (b1_deg - 1) iR jR1) b0 bits1)).sum)).sum = 0 := by
          apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨iR, _, rfl⟩ := hx
          apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨b0, _, rfl⟩ := hy
          have hne : (a0, iL0, b0_deg, iR0, bits0) ≠ (a1, jL1, b1_deg - 1, iR, b0) := by
            intro h; injection h with t1 t2; injection t2 with t2 t3; injection t3 with t3 _
            exact hR ⟨t1.symm, t2.symm, by omega⟩
          rw [if_neg hne]; ring
        rw [h0L, h0R, add_zero]

  let L0 := cpucPairGenList XL XR q (iMid - 1)
  let L1 := cpucPairGenList XL XR q iMid
  let L2 := cpucPairGenList XL XR q (iMid + 1)
  have h_slot0_eq : slotList 0 = L0 := by
    change cpucPairGenList XL XR q (iMid - 1 + ((0 : ℕ) : ℤ)) = cpucPairGenList XL XR q (iMid - 1)
    congr 1; omega
  have h_slot1_eq : slotList 1 = L1 := by
    change cpucPairGenList XL XR q (iMid - 1 + ((1 : ℕ) : ℤ)) = cpucPairGenList XL XR q iMid
    congr 1; omega
  have h_slot2_eq : slotList 2 = L2 := by
    change cpucPairGenList XL XR q (iMid - 1 + ((2 : ℕ) : ℤ)) = cpucPairGenList XL XR q (iMid + 1)
    congr 1; omega

  have hE_n0 : E'.n0 = L0.length := hPn0.trans (by rw [h_slot0_eq])
  have hE_n1 : E'.n1 = L1.length := hPn1.trans (by rw [h_slot1_eq])
  have hE_n2 : E'.n2 = L2.length := hPn2.trans (by rw [h_slot2_eq])

  let finalTries := P.activePairs.foldl (khPairStepActive P) (.empty, .empty, .empty)
  have hEvalIn : ∀ (y : Fin E'.n0 → ℚ) (j : Fin E'.n1),
      khEvalTrieMat E'.n0 E'.n1 E'.dInByTgt y j =
        cpucPairDiff XL XR q (extChain L0 E'.n0 y) (L1.getD j.val (0, 0, 0, 0, 0)) := by
    intro y j
    have h1 : khEvalTrieMat E'.n0 E'.n1 E'.dInByTgt y j =
        ∑ i : Fin E'.n0, matVal finalTries.1 j.val i.val * y i :=
      h_eval_flatten P.n0 P.n1 finalTries.1 hWfInF y j
    rw [h1]
    have h_ext_sum : extChain L0 E'.n0 y =
        ∑ i : Fin E'.n0, (fun g => if L0.getD i.val (0, 0, 0, 0, 0) = g then y i else 0) := by
      funext g; simp [extChain, Finset.sum_apply]
    rw [h_ext_sum, h_diff_finSum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi0 : i.val < (slotList 0).length := by rw [h_slot0_eq, ← hE_n0]; exact i.isLt
    have hj1 : j.val < (slotList 1).length := by rw [h_slot1_eq, ← hE_n1]; exact j.isLt
    have hmv := hMatIn_eq i.val hi0 j.val hj1
    dsimp only at hmv
    set g0 := (slotList 0).getD i.val (0, 0, 0, 0, 0)
    have hg0_act : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ∈ P.activePairs := by
      have hg0_eq : g0 = (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1, g0.2.2.2.2) := by
        rcases g0 with ⟨x1, x2, x3, x4, x5⟩; rfl
      obtain ⟨bm, hbm, _⟩ :=
        (hPairGid 0 (by omega) g0.1 g0.2.1 g0.2.2.1 g0.2.2.2.1 g0.2.2.2.2 i.val).mpr ⟨hi0, hg0_eq⟩
      exact (hActRevMem _).mpr ⟨0, by omega, bm, hbm⟩
    rw [if_pos hg0_act] at hmv
    dsimp [g0] at hmv
    rw [h_slot0_eq, h_slot1_eq] at hmv
    have hiL0 : i.val < L0.length := by rw [← hE_n0]; exact i.isLt
    have hjL1 : j.val < L1.length := by rw [← hE_n1]; exact j.isLt
    have hg0_mem : L0.getD i.val (0, 0, 0, 0, 0) ∈ L0 := by
      rw [List.getD_eq_getElem _ _ hiL0]; exact List.getElem_mem hiL0
    have hg1_mem : L1.getD j.val (0, 0, 0, 0, 0) ∈ L1 := by
      rw [List.getD_eq_getElem _ _ hjL1]; exact List.getElem_mem hjL1
    change matVal finalTries.1 j.val i.val = _ at hmv
    rw [hmv, h_diff_delta (iMid - 1) iMid _ _ (y i) hg0_mem hg1_mem]

  have hEvalOut : ∀ (x : Fin E'.n1 → ℚ) (k : Fin E'.n2),
      khEvalTrieMat E'.n1 E'.n2 E'.dOutByTgt x k =
        cpucPairDiff XL XR q (extChain L1 E'.n1 x) (L2.getD k.val (0, 0, 0, 0, 0)) := by
    intro x k
    have h1 : khEvalTrieMat E'.n1 E'.n2 E'.dOutByTgt x k =
        ∑ i : Fin E'.n1, matVal finalTries.2.1 k.val i.val * x i :=
      h_eval_flatten P.n1 P.n2 finalTries.2.1 hWfOutF x k
    rw [h1]
    have h_ext_sum : extChain L1 E'.n1 x =
        ∑ i : Fin E'.n1, (fun g => if L1.getD i.val (0, 0, 0, 0, 0) = g then x i else 0) := by
      funext g; simp [extChain, Finset.sum_apply]
    rw [h_ext_sum, h_diff_finSum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi1 : i.val < (slotList 1).length := by rw [h_slot1_eq, ← hE_n1]; exact i.isLt
    have hk2 : k.val < (slotList 2).length := by rw [h_slot2_eq, ← hE_n2]; exact k.isLt
    have hmv := hMatOut_eq i.val hi1 k.val hk2
    dsimp only at hmv
    set g0 := (slotList 1).getD i.val (0, 0, 0, 0, 0)
    have hg0_act : (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1) ∈ P.activePairs := by
      have hg0_eq : g0 = (g0.1, g0.2.1, g0.2.2.1, g0.2.2.2.1, g0.2.2.2.2) := by
        rcases g0 with ⟨x1, x2, x3, x4, x5⟩; rfl
      obtain ⟨bm, hbm, _⟩ :=
        (hPairGid 1 (by omega) g0.1 g0.2.1 g0.2.2.1 g0.2.2.2.1 g0.2.2.2.2 i.val).mpr ⟨hi1, hg0_eq⟩
      exact (hActRevMem _).mpr ⟨1, by omega, bm, hbm⟩
    rw [if_pos hg0_act] at hmv
    dsimp [g0] at hmv
    rw [h_slot1_eq, h_slot2_eq] at hmv
    have hiL1 : i.val < L1.length := by rw [← hE_n1]; exact i.isLt
    have hkL2 : k.val < L2.length := by rw [← hE_n2]; exact k.isLt
    have hg0_mem : L1.getD i.val (0, 0, 0, 0, 0) ∈ L1 := by
      rw [List.getD_eq_getElem _ _ hiL1]; exact List.getElem_mem hiL1
    have hg1_mem : L2.getD k.val (0, 0, 0, 0, 0) ∈ L2 := by
      rw [List.getD_eq_getElem _ _ hkL2]; exact List.getElem_mem hkL2
    change matVal finalTries.2.1 k.val i.val = _ at hmv
    rw [hmv, h_diff_delta iMid (iMid + 1) _ _ (x i) hg0_mem hg1_mem]

  clear_value E'

  
  
  
  have h_ext_ch : ∀ (h : ℤ) (n : ℕ) (hLen : n = (cpucPairGenList XL XR q h).length)
      (v : Fin n → ℚ),
      IsCpucPairChain XL XR q h (extChain (cpucPairGenList XL XR q h) n v) := by
    intro h n hLen v g hnz
    have hex : ∃ i : Fin n, (cpucPairGenList XL XR q h).getD i.val (0, 0, 0, 0, 0) = g := by
      by_contra hall
      apply hnz
      dsimp [extChain]
      exact Finset.sum_eq_zero (fun i _ => if_neg (fun hi => hall ⟨i, hi⟩))
    obtain ⟨i, rfl⟩ := hex
    have hi : i.val < (cpucPairGenList XL XR q h).length := by rw [← hLen]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi

  have h_ext_eval : ∀ (h : ℤ) (n : ℕ) (hLen : n = (cpucPairGenList XL XR q h).length)
      (v : Fin n → ℚ) (j : Fin n),
      extChain (cpucPairGenList XL XR q h) n v
        ((cpucPairGenList XL XR q h).getD j.val (0, 0, 0, 0, 0)) = v j := by
    intro h n hLen v j
    dsimp [extChain]
    rw [Fintype.sum_eq_single j]
    · simp
    · intro i hij
      rw [if_neg]
      intro heq
      have hi : i.val < (cpucPairGenList XL XR q h).length := by rw [← hLen]; exact i.isLt
      have hj : j.val < (cpucPairGenList XL XR q h).length := by rw [← hLen]; exact j.isLt
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
      have hinj := (List.Nodup.getElem_inj_iff (h_genList_nodup h)).mp heq
      exact hij (Fin.ext hinj)

  have h_ext_res : ∀ (h : ℤ) (n : ℕ) (hLen : n = (cpucPairGenList XL XR q h).length)
      (z : CpucPairGen → ℚ),
      IsCpucPairChain XL XR q h z →
      extChain (cpucPairGenList XL XR q h) n
        (fun j : Fin n => z ((cpucPairGenList XL XR q h).getD j.val (0, 0, 0, 0, 0))) = z := by
    intro h n hLen z hz
    funext g
    by_cases hmem : g ∈ cpucPairGenList XL XR q h
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
      let j : Fin n := ⟨k, by rw [hLen]; exact hk⟩
      have hget : (cpucPairGenList XL XR q h)[k]'hk =
          (cpucPairGenList XL XR q h).getD j.val (0, 0, 0, 0, 0) :=
        (List.getD_eq_getElem _ _ hk).symm
      rw [hget]
      exact h_ext_eval h n hLen _ j
    · have hzg : z g = 0 := by_contra (fun hnz => hmem (hz g hnz))
      rw [hzg]
      dsimp [extChain]
      apply Finset.sum_eq_zero
      intro i _
      have hi : i.val < (cpucPairGenList XL XR q h).length := by rw [← hLen]; exact i.isLt
      have hne : (cpucPairGenList XL XR q h).getD i.val (0, 0, 0, 0, 0) ≠ g := by
        rw [List.getD_eq_getElem _ _ hi]
        intro heq; subst heq; exact hmem (List.getElem_mem hi)
      rw [if_neg hne]

  have h_diff_ch : ∀ (h : ℤ) (z : CpucPairGen → ℚ),
      IsCpucPairChain XL XR q h z →
      IsCpucPairChain XL XR q (h + 1) (cpucPairDiff XL XR q z) := by
    intro h z hz g' hnz
    rcases g' with ⟨a', jL, b', jR, b1⟩
    unfold cpucPairDiff at hnz
    dsimp only at hnz
    cases hcont : (cpucPairGenList XL XR q (a' + b')).contains (a', jL, b', jR, b1)
    · rw [hcont] at hnz
      simp at hnz
    · rw [hcont] at hnz
      simp only [↓reduceIte] at hnz
      have hg'_in : (a', jL, b', jR, b1) ∈ cpucPairGenList XL XR q (a' + b') :=
        List.contains_iff_mem.mp hcont
      suffices hab_eq : a' + b' = h + 1 by
        rw [hab_eq] at hg'_in; exact hg'_in
      by_contra hab_ne
      apply hnz
      have h0L : ((List.range (khGetObjs XL (a' - 1)).length).map (fun iL =>
          let ML0 := ((khGetObjs XL (a' - 1)).getD iL ([], 0)).1
          let c0 := (khCyclesOfMatchings ML0 (((khGetObjs XR b').getD jR ([], 0)).1)).length
          ((List.range (1 <<< c0)).map (fun b0 =>
            z (a' - 1, iL, b', jR, b0) *
              closedPairMap XL.frontier ML0 (((khGetObjs XL a').getD jL ([], 0)).1)
                (((khGetObjs XR b').getD jR ([], 0)).1)
                (tangleDiffEntry XL (a' - 1) iL jL) b0 b1)).sum)).sum = 0 := by
        apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨iL, _, rfl⟩ := hx
        apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨b0, _, rfl⟩ := hy
        have hz0 : z (a' - 1, iL, b', jR, b0) = 0 := by
          by_contra hznz
          have hdeg := (h_genList_mem h _ (hz _ hznz)).1
          dsimp at hdeg; omega
        rw [hz0, zero_mul]
      have h0R : ((List.range (khGetObjs XR (b' - 1)).length).map (fun iR =>
          let MR0 := ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
          let c0 := (khCyclesOfMatchings MR0 (((khGetObjs XL a').getD jL ([], 0)).1)).length
          ((List.range (1 <<< c0)).map (fun b0 =>
            (if khIntEven a' then (1 : ℚ) else -1) * z (a', jL, b' - 1, iR, b0) *
              closedPairMap XL.frontier MR0 (((khGetObjs XR b').getD jR ([], 0)).1)
                (((khGetObjs XL a').getD jL ([], 0)).1)
                (tangleDiffEntry XR (b' - 1) iR jR) b0 b1)).sum)).sum = 0 := by
        apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨iR, _, rfl⟩ := hx
        apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨b0, _, rfl⟩ := hy
        have hz0 : z (a', jL, b' - 1, iR, b0) = 0 := by
          by_contra hznz
          have hdeg := (h_genList_mem h _ (hz _ hznz)).1
          dsimp at hdeg; omega
        rw [hz0]; ring
      rw [h0L, h0R, add_zero]

  have h_ch_ext : ∀ (h : ℤ) (n : ℕ) (hLen : n = (cpucPairGenList XL XR q h).length)
      (u w : CpucPairGen → ℚ),
      IsCpucPairChain XL XR q h u →
      IsCpucPairChain XL XR q h w →
      (∀ j : Fin n, u ((cpucPairGenList XL XR q h).getD j.val (0, 0, 0, 0, 0)) =
        w ((cpucPairGenList XL XR q h).getD j.val (0, 0, 0, 0, 0))) →
      u = w := by
    intro h n hLen u w hu hw hag
    rw [← h_ext_res h n hLen u hu, ← h_ext_res h n hLen w hw]
    congr 1
    funext j
    exact hag j

  rw [hE_eq]
  constructor
  · 
    rintro ⟨x, hx_coc, hx_not_cob⟩
    let x_hat := extChain L1 E'.n1 x
    have hx_ch : IsCpucPairChain XL XR q iMid x_hat := h_ext_ch iMid E'.n1 hE_n1 x
    have hx_diff0 : cpucPairDiff XL XR q x_hat = 0 := by
      apply h_ch_ext (iMid + 1) E'.n2 hE_n2 _ 0 (h_diff_ch iMid x_hat hx_ch)
        (fun _ h => absurd rfl h)
      intro k
      have hk := congr_fun hx_coc k
      simp only [Pi.zero_apply] at hk ⊢
      rw [← hEvalOut x k]
      exact hk
    refine ⟨x_hat, hx_ch, hx_diff0, ?_⟩
    rintro ⟨y_hat, hy_ch, hy_eq⟩
    let y : Fin E'.n0 → ℚ := fun i => y_hat (L0.getD i.val (0, 0, 0, 0, 0))
    have hy_ext : extChain L0 E'.n0 y = y_hat := h_ext_res (iMid - 1) E'.n0 hE_n0 y_hat hy_ch
    apply hx_not_cob
    refine ⟨y, ?_⟩
    funext j
    rw [hEvalIn y j, hy_ext, hy_eq]
    exact h_ext_eval iMid E'.n1 hE_n1 x j
  · 
    intro hEx w_hat hw_ch hw_coc
    let x : Fin E'.n1 → ℚ := fun j => w_hat (L1.getD j.val (0, 0, 0, 0, 0))
    have hx_ext : extChain L1 E'.n1 x = w_hat := h_ext_res iMid E'.n1 hE_n1 w_hat hw_ch
    have hx_coc : khEvalTrieMat E'.n1 E'.n2 E'.dOutByTgt x = 0 := by
      funext k
      rw [hEvalOut x k, hx_ext, hw_coc]
      rfl
    obtain ⟨y, hy_eq⟩ := hEx x hx_coc
    let u_hat := extChain L0 E'.n0 y
    have hu_ch : IsCpucPairChain XL XR q (iMid - 1) u_hat :=
      h_ext_ch (iMid - 1) E'.n0 hE_n0 y
    refine ⟨u_hat, hu_ch, ?_⟩
    have hdu_ch : IsCpucPairChain XL XR q iMid (cpucPairDiff XL XR q u_hat) := by
      have hd := h_diff_ch (iMid - 1) u_hat hu_ch
      have h_id : iMid - 1 + 1 = iMid := by ring
      rw [h_id] at hd
      exact hd
    apply h_ch_ext iMid E'.n1 hE_n1 _ _ hdu_ch hw_ch
    intro j
    rw [← hEvalIn y j, congr_fun hy_eq j]


theorem cpuc_pair_homotopy_transfer : TrieAndFracSpec → BipartiteCobordismSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool)
      (XL1 XL2 XR1 XR2 : KhTangleComplex) (q iMid : ℤ),
      TangleHomotopyEquiv B col XL1 XL2 →
      TangleHomotopyEquiv B col XR1 XR2 →
      (CpucPairNonzeroCoh XL1 XR1 q iMid → CpucPairNonzeroCoh XL2 XR2 q iMid) ∧
      (CpucPairExactAt XL1 XR1 q iMid → CpucPairExactAt XL2 XR2 q iMid) :=
by
  intro hTF hCob B col XL1 XL2 XR1 XR2 q iMid hEqL hEqR
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hIntEq, _, hIntEven, _⟩ := hTF
  have hBip : IsBipartiteFrontier B col := hEqL.1.2.1
  obtain ⟨hCycSym, _, _, _, _, _, _, hBlockPop, hCpmId, hCpmComp, hCpmInter⟩ :=
    hCob.2.2.1 B col hBip

  
  have h_range_sum : ∀ (n : ℕ) (f : ℕ → ℚ),
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    have h1 := List.sum_toFinset f (List.nodup_range (n := n))
    rw [List.toFinset_range] at h1
    exact h1.symm

  have h_getD_mem : ∀ {α : Type} (l : List α) (i : ℕ) (d0 : α),
      i < l.length → l.getD i d0 ∈ l := by
    intro α l
    induction l with
    | nil =>
        intro i _ hi
        simp at hi
    | cons hd tl ih =>
        intro i d0 hi
        cases i with
        | zero =>
            simp [List.getD]
        | succ i' =>
            simp only [List.length_cons] at hi
            have hi' : i' < tl.length := by omega
            have hm := ih i' d0 hi'
            simpa [List.getD] using List.mem_cons_of_mem hd hm

  have h_even_sub1 : ∀ z : ℤ, khIntEven (z - 1) = !khIntEven z := by
    intro z
    cases h : khIntEven z
    · have hne : ¬ Even z := fun he => by
        rw [(hIntEven z).mpr he] at h
        cases h
      have he1 : Even (z - 1) := by
        rw [Int.even_sub]
        simp [hne]
      exact (hIntEven (z - 1)).mpr he1
    · have he : Even z := (hIntEven z).mp h
      have hne1 : ¬ Even (z - 1) := by
        rw [Int.even_sub]
        simp [he]
      cases hk : khIntEven (z - 1)
      · rfl
      · exfalso
        exact hne1 ((hIntEven (z - 1)).mp hk)

  have h_even_add1 : ∀ z : ℤ, khIntEven (z + 1) = !khIntEven z := by
    intro z
    cases h : khIntEven z
    · have hne : ¬ Even z := fun he => by
        rw [(hIntEven z).mpr he] at h
        cases h
      exact (hIntEven (z + 1)).mpr (Int.even_add_one.mpr hne)
    · have he : Even z := (hIntEven z).mp h
      have hne1 : ¬ Even (z + 1) := fun h1 => (Int.even_add_one.mp h1) he
      cases hk : khIntEven (z + 1)
      · rfl
      · exfalso
        exact hne1 ((hIntEven (z + 1)).mp hk)

  
  have h_find_deg : ∀ (degs : List KhTangleDeg) (a : ℤ) (d : KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) degs →
      (degs.find? (fun x => khIntEq x.h a) = some d ↔ d ∈ degs ∧ d.h = a) := by
    intro degs a d hpw
    induction degs with
    | nil => simp
    | cons d0 rest ih =>
        rw [List.pairwise_cons] at hpw
        simp only [List.find?_cons]
        cases hEq : khIntEq d0.h a
        · have hne : d0.h ≠ a := by
            intro he
            rw [(hIntEq d0.h a).mpr he] at hEq
            cases hEq
          rw [ih hpw.2]
          constructor
          · rintro ⟨hmem, hha⟩
            exact ⟨List.mem_cons_of_mem d0 hmem, hha⟩
          · rintro ⟨hmem, hha⟩
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd hha hne
            · exact ⟨hrest, hha⟩
        · have he : d0.h = a := (hIntEq d0.h a).mp hEq
          simp only [Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨List.mem_cons_self, he⟩
          · rintro ⟨hmem, hha⟩
            rcases List.mem_cons.mp hmem with rfl | hrest
            · rfl
            · have hlt := hpw.1 d hrest
              omega

  have h_objs_of_mem : ∀ (T : KhTangleComplex) (d : KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) T.degs →
      d ∈ T.degs → khGetObjs T d.h = d.objs := by
    intro T d hpw hd
    unfold khGetObjs
    have hf : T.degs.find? (fun x => khIntEq x.h d.h) = some d :=
      (h_find_deg T.degs d.h d hpw).mpr ⟨hd, rfl⟩
    rw [hf]

  have h_exists_deg_of_lt : ∀ (T : KhTangleComplex) (a : ℤ) (i : ℕ),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) T.degs →
      i < (khGetObjs T a).length →
      ∃ d ∈ T.degs, d.h = a ∧ d.objs = khGetObjs T a := by
    intro T a i hpw hi
    unfold khGetObjs at hi ⊢
    cases hf : T.degs.find? (fun x => khIntEq x.h a) with
    | none =>
        rw [hf] at hi
        simp at hi
    | some d =>
        obtain ⟨hd_mem, hd_h⟩ := (h_find_deg T.degs a d hpw).mp hf
        exact ⟨d, hd_mem, hd_h, rfl⟩

  have h_obj_bip : ∀ (T : KhTangleComplex) (a : ℤ) (i : ℕ),
      ValidTangleComplex B col T →
      i < (khGetObjs T a).length →
      IsBipartiteMatching B col ((khGetObjs T a).getD i ([], 0)).1 := by
    intro T a i hVal hi
    exact hVal.2.2.2.2.1 a _ (h_getD_mem (khGetObjs T a) i ([], 0) hi)

  have h_gen_deg_sum : ∀ (XL XR : KhTangleComplex) (q0 h0 : ℤ) (g : CpucPairGen),
      g ∈ cpucPairGenList XL XR q0 h0 → g.1 + g.2.2.1 = h0 := by
    intro XL XR q0 h0 ⟨a, iL, b, iR, bits⟩ hmem
    unfold cpucPairGenList at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨dL, _, hmem⟩ := hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨iL', _, hmem⟩ := hmem
    rcases hdLo : dL.objs.getD iL' ([], 0) with ⟨ML, qL⟩
    rw [hdLo] at hmem
    dsimp only at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨iR', _, hmem⟩ := hmem
    rcases hdRo : (khGetObjs XR (h0 - dL.h)).getD iR' ([], 0) with ⟨MR, qR⟩
    rw [hdRo] at hmem
    dsimp only at hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨bits', _, hif⟩ := hmem
    split_ifs at hif
    simp only [Option.some.injEq, Prod.mk.injEq] at hif
    obtain ⟨ha, _, hb, _, _⟩ := hif
    dsimp only
    omega

  have h_mem_gen : ∀ (XL XR : KhTangleComplex) (q0 h0 : ℤ)
      (a : ℤ) (iL : ℕ) (b : ℤ) (iR bits : ℕ),
      ValidTangleComplex B col XL →
      ((a, iL, b, iR, bits) ∈ cpucPairGenList XL XR q0 h0 ↔
        b = h0 - a ∧
        iL < (khGetObjs XL a).length ∧
        iR < (khGetObjs XR b).length ∧
        bits < 1 <<< (khCyclesOfMatchings
          ((khGetObjs XL a).getD iL ([], 0)).1
          ((khGetObjs XR b).getD iR ([], 0)).1).length ∧
        ((khGetObjs XL a).getD iL ([], 0)).2 +
          ((khGetObjs XR b).getD iR ([], 0)).2 +
          2 * (khPopcount bits : ℤ) -
          ((khCyclesOfMatchings
            ((khGetObjs XL a).getD iL ([], 0)).1
            ((khGetObjs XR b).getD iR ([], 0)).1).length : ℤ) = q0) := by
    intro XL XR q0 h0 a iL b iR bits hValL
    constructor
    · intro hmem
      unfold cpucPairGenList at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨dL, hdL_mem, hmem⟩ := hmem
      have h_objsL : khGetObjs XL dL.h = dL.objs :=
        h_objs_of_mem XL dL hValL.2.2.1 hdL_mem
      rw [List.mem_flatMap] at hmem
      obtain ⟨iL', hiL'_mem, hmem⟩ := hmem
      rcases hdLo : dL.objs.getD iL' ([], 0) with ⟨ML, qL⟩
      rw [hdLo] at hmem
      dsimp only at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨iR', hiR'_mem, hmem⟩ := hmem
      rcases hdRo : (khGetObjs XR (h0 - dL.h)).getD iR' ([], 0) with ⟨MR, qR⟩
      rw [hdRo] at hmem
      dsimp only at hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨bits', hbits'_mem, hif⟩ := hmem
      split_ifs at hif with hqEq
      simp only [Option.some.injEq, Prod.mk.injEq] at hif
      obtain ⟨ha, hiL_eq, hb, hiR_eq, hbits_eq⟩ := hif
      subst ha; subst hiL_eq; subst hb; subst hiR_eq; subst hbits_eq
      rw [List.mem_range] at hiL'_mem hiR'_mem hbits'_mem
      have hq_val : qL + qR + 2 * (khPopcount bits' : ℤ) -
          ((khCyclesOfMatchings ML MR).length : ℤ) = q0 :=
        (hIntEq _ q0).mp hqEq
      rw [h_objsL, hdLo, hdRo]
      exact ⟨rfl, hiL'_mem, hiR'_mem, hbits'_mem, hq_val⟩
    · rintro ⟨hb, hiL, hiR, hbits, hq⟩
      obtain ⟨dL, hdL_mem, hdL_h, hdL_objs⟩ :=
        h_exists_deg_of_lt XL a iL hValL.2.2.1 hiL
      unfold cpucPairGenList
      rw [List.mem_flatMap]
      refine ⟨dL, hdL_mem, ?_⟩
      subst hdL_h
      subst hb
      rw [hdL_objs, List.mem_flatMap]
      refine ⟨iL, List.mem_range.mpr hiL, ?_⟩
      rcases hdLo : (khGetObjs XL dL.h).getD iL ([], 0) with ⟨ML, qL⟩
      dsimp only [hdLo]
      rw [List.mem_flatMap]
      refine ⟨iR, List.mem_range.mpr hiR, ?_⟩
      rcases hdRo : (khGetObjs XR (h0 - dL.h)).getD iR ([], 0) with ⟨MR, qR⟩
      dsimp only [hdRo]
      rw [List.mem_filterMap]
      rw [hdLo, hdRo] at hbits hq
      refine ⟨bits, List.mem_range.mpr hbits, ?_⟩
      rw [(hIntEq _ q0).mpr hq]
      simp

  
  obtain ⟨swapSign, h_swapSign_def⟩ :
      ∃ swapSign : ℤ → ℤ → ℚ,
        swapSign = fun a b => if !khIntEven a && !khIntEven b then -1 else 1 := ⟨_, rfl⟩
  obtain ⟨swap, h_swap_def⟩ :
      ∃ swap : (CpucPairGen → ℚ) → (CpucPairGen → ℚ),
        swap = fun x g => swapSign g.2.2.1 g.1 * x (g.2.2.1, g.2.2.2.1, g.1, g.2.1, g.2.2.2.2) :=
    ⟨_, rfl⟩

  have h_swapSign_symm : ∀ a b : ℤ, swapSign b a = swapSign a b := by
    intro a b
    simp only [h_swapSign_def]
    rw [Bool.and_comm]

  have h_swapSign_sq : ∀ a b : ℤ, swapSign a b * swapSign a b = 1 := by
    intro a b
    simp only [h_swapSign_def]
    cases khIntEven a <;> cases khIntEven b <;> norm_num

  have h_swapSign_ne : ∀ a b : ℤ, swapSign a b ≠ 0 := by
    intro a b
    simp only [h_swapSign_def]
    cases khIntEven a <;> cases khIntEven b <;> norm_num

  have h_swap_inv : ∀ x : CpucPairGen → ℚ, swap (swap x) = x := by
    intro x
    ext ⟨a, iL, b, iR, bits⟩
    simp only [h_swap_def]
    rw [h_swapSign_symm a b, ← mul_assoc, h_swapSign_sq a b, one_mul]

  have h_swap_zero : swap 0 = 0 := by
    ext g
    simp [h_swap_def]

  have h_koszul_1 : ∀ a' b' : ℤ,
      swapSign a' (b' - 1) = swapSign a' b' * (if khIntEven a' then 1 else -1) := by
    intro a' b'
    simp only [h_swapSign_def]
    rw [h_even_sub1]
    cases khIntEven a' <;> cases khIntEven b' <;> norm_num

  have h_koszul_2 : ∀ a' b' : ℤ,
      (if khIntEven b' then 1 else -1) * swapSign (a' - 1) b' = swapSign a' b' := by
    intro a' b'
    simp only [h_swapSign_def]
    rw [h_even_sub1]
    cases khIntEven a' <;> cases khIntEven b' <;> norm_num

  have h_swap_mem : ∀ (XL XR : KhTangleComplex) (h0 : ℤ)
      (a : ℤ) (iL : ℕ) (b : ℤ) (iR bits : ℕ),
      ValidTangleComplex B col XL →
      ValidTangleComplex B col XR →
      ((b, iR, a, iL, bits) ∈ cpucPairGenList XR XL q h0 ↔
        (a, iL, b, iR, bits) ∈ cpucPairGenList XL XR q h0) := by
    intro XL XR h0 a iL b iR bits hValL hValR
    rw [h_mem_gen XR XL q h0 b iR a iL bits hValR,
        h_mem_gen XL XR q h0 a iL b iR bits hValL]
    constructor
    · rintro ⟨ha, hiR, hiL, hbits, hq⟩
      have hML := h_obj_bip XL a iL hValL hiL
      have hMR := h_obj_bip XR b iR hValR hiR
      have hcyc := (hCycSym _ _ hMR hML).1
      rw [hcyc] at hbits hq
      refine ⟨by omega, hiL, hiR, hbits, by omega⟩
    · rintro ⟨hb, hiL, hiR, hbits, hq⟩
      have hML := h_obj_bip XL a iL hValL hiL
      have hMR := h_obj_bip XR b iR hValR hiR
      have hcyc := (hCycSym _ _ hML hMR).1
      rw [hcyc] at hbits hq
      refine ⟨by omega, hiR, hiL, hbits, by omega⟩

  have h_swap_chain : ∀ (XL XR : KhTangleComplex) (h0 : ℤ) (x : CpucPairGen → ℚ),
      ValidTangleComplex B col XL →
      ValidTangleComplex B col XR →
      IsCpucPairChain XL XR q h0 x →
      IsCpucPairChain XR XL q h0 (swap x) := by
    intro XL XR h0 x hValL hValR hx ⟨b, iR, a, iL, bits⟩ hnz
    simp only [h_swap_def] at hnz
    have hx_nz : x (a, iL, b, iR, bits) ≠ 0 := right_ne_zero_of_mul hnz
    exact (h_swap_mem XL XR h0 a iL b iR bits hValL hValR).mpr (hx _ hx_nz)

  have h_swap_diff : ∀ (XL XR : KhTangleComplex) (x : CpucPairGen → ℚ),
      ValidTangleComplex B col XL →
      ValidTangleComplex B col XR →
      cpucPairDiff XR XL q (swap x) = swap (cpucPairDiff XL XR q x) := by
    intro XL XR x hValL hValR
    ext ⟨b', jR, a', jL, b1⟩
    have h_add_comm : b' + a' = a' + b' := add_comm b' a'
    have h_cont :
        (cpucPairGenList XR XL q (b' + a')).contains (b', jR, a', jL, b1) =
          (cpucPairGenList XL XR q (a' + b')).contains (a', jL, b', jR, b1) := by
      rw [h_add_comm]
      cases hc : (cpucPairGenList XL XR q (a' + b')).contains (a', jL, b', jR, b1)
      · apply Bool.eq_false_iff.mpr
        intro ht
        have hm := (h_swap_mem XL XR (a' + b') a' jL b' jR b1 hValL hValR).mp
          (List.contains_iff_mem.mp ht)
        rw [List.contains_iff_mem.mpr hm] at hc
        cases hc
      · exact List.contains_iff_mem.mpr
          ((h_swap_mem XL XR (a' + b') a' jL b' jR b1 hValL hValR).mpr
            (List.contains_iff_mem.mp hc))
    simp only [h_swap_def, cpucPairDiff]
    rw [h_cont]
    cases hc : (cpucPairGenList XL XR q (a' + b')).contains (a', jL, b', jR, b1)
    · simp
    · simp only [↓reduceIte, hValL.1, hValR.1]
      simp only [h_range_sum]
      have h_term1 :
          (∑ iR ∈ Finset.range (khGetObjs XR (b' - 1)).length,
            ∑ b0 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
              ((khGetObjs XL a').getD jL ([], 0)).1).length),
              swapSign a' (b' - 1) * x (a', jL, b' - 1, iR, b0) *
                closedPairMap B
                  ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                  ((khGetObjs XR b').getD jR ([], 0)).1
                  ((khGetObjs XL a').getD jL ([], 0)).1
                  (tangleDiffEntry XR (b' - 1) iR jR) b0 b1) =
          swapSign a' b' *
          (∑ iR ∈ Finset.range (khGetObjs XR (b' - 1)).length,
            ∑ b0 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
              ((khGetObjs XL a').getD jL ([], 0)).1).length),
              (if khIntEven a' then 1 else -1) * x (a', jL, b' - 1, iR, b0) *
                closedPairMap B
                  ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                  ((khGetObjs XR b').getD jR ([], 0)).1
                  ((khGetObjs XL a').getD jL ([], 0)).1
                  (tangleDiffEntry XR (b' - 1) iR jR) b0 b1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun iR _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b0 _ => ?_)
        rw [h_koszul_1 a' b']
        ring
      have h_term2 :
          (∑ iL ∈ Finset.range (khGetObjs XL (a' - 1)).length,
            ∑ b0 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs XL (a' - 1)).getD iL ([], 0)).1
              ((khGetObjs XR b').getD jR ([], 0)).1).length),
              (if khIntEven b' then 1 else -1) *
                (swapSign (a' - 1) b' * x (a' - 1, iL, b', jR, b0)) *
                closedPairMap B
                  ((khGetObjs XL (a' - 1)).getD iL ([], 0)).1
                  ((khGetObjs XL a').getD jL ([], 0)).1
                  ((khGetObjs XR b').getD jR ([], 0)).1
                  (tangleDiffEntry XL (a' - 1) iL jL) b0 b1) =
          swapSign a' b' *
          (∑ iL ∈ Finset.range (khGetObjs XL (a' - 1)).length,
            ∑ b0 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs XL (a' - 1)).getD iL ([], 0)).1
              ((khGetObjs XR b').getD jR ([], 0)).1).length),
              x (a' - 1, iL, b', jR, b0) *
                closedPairMap B
                  ((khGetObjs XL (a' - 1)).getD iL ([], 0)).1
                  ((khGetObjs XL a').getD jL ([], 0)).1
                  ((khGetObjs XR b').getD jR ([], 0)).1
                  (tangleDiffEntry XL (a' - 1) iL jL) b0 b1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun iL _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b0 _ => ?_)
        have hk2 := h_koszul_2 a' b'
        calc
          (if khIntEven b' then 1 else -1) *
              (swapSign (a' - 1) b' * x (a' - 1, iL, b', jR, b0)) *
              closedPairMap B _ _ _ _ b0 b1
            = ((if khIntEven b' then 1 else -1) * swapSign (a' - 1) b') *
                x (a' - 1, iL, b', jR, b0) * closedPairMap B _ _ _ _ b0 b1 := by ring
          _ = swapSign a' b' *
                (x (a' - 1, iL, b', jR, b0) * closedPairMap B _ _ _ _ b0 b1) := by
                rw [hk2]; ring
      rw [h_term1, h_term2]
      ring

  have h_swap_transfer : ∀ (XL XR : KhTangleComplex) (h0 : ℤ),
      ValidTangleComplex B col XL →
      ValidTangleComplex B col XR →
      (CpucPairNonzeroCoh XL XR q h0 → CpucPairNonzeroCoh XR XL q h0) ∧
      (CpucPairExactAt XL XR q h0 → CpucPairExactAt XR XL q h0) := by
    intro XL XR h0 hValL hValR
    constructor
    · rintro ⟨x, hx_ch, hx_coc, hx_ncob⟩
      refine ⟨swap x, h_swap_chain XL XR h0 x hValL hValR hx_ch, ?_, ?_⟩
      · rw [h_swap_diff XL XR x hValL hValR, hx_coc, h_swap_zero]
      · rintro ⟨y', hy'_ch, hy'_eq⟩
        apply hx_ncob
        refine ⟨swap y', h_swap_chain XR XL (h0 - 1) y' hValR hValL hy'_ch, ?_⟩
        rw [h_swap_diff XR XL y' hValR hValL, hy'_eq, h_swap_inv]
    · intro hEx w hw_ch hw_coc
      have hsw_ch : IsCpucPairChain XL XR q h0 (swap w) :=
        h_swap_chain XR XL h0 w hValR hValL hw_ch
      have hsw_coc : cpucPairDiff XL XR q (swap w) = 0 := by
        rw [h_swap_diff XR XL w hValR hValL, hw_coc, h_swap_zero]
      obtain ⟨u, hu_ch, hu_eq⟩ := hEx (swap w) hsw_ch hsw_coc
      refine ⟨swap u, h_swap_chain XL XR (h0 - 1) u hValL hValR hu_ch, ?_⟩
      rw [h_swap_diff XL XR u hValL hValR, hu_eq, h_swap_inv]

  
  have h_cpm_zero : ∀ (mA0 mA1 mFix : KhMatching) (b0 b1 : ℕ),
      closedPairMap B mA0 mA1 mFix (fun _ => 0) b0 b1 = 0 := by
    intro mA0 mA1 mFix b0 b1
    unfold closedPairMap
    rw [h_range_sum]
    simp

  have h_cpm_add : ∀ (mA0 mA1 mFix : KhMatching) (f g : ℕ → ℚ) (b0 b1 : ℕ),
      closedPairMap B mA0 mA1 mFix (fun m => f m + g m) b0 b1 =
        closedPairMap B mA0 mA1 mFix f b0 b1 + closedPairMap B mA0 mA1 mFix g b0 b1 := by
    intro mA0 mA1 mFix f g b0 b1
    unfold closedPairMap
    simp only [h_range_sum, add_mul, Finset.sum_add_distrib]

  have h_cpm_sub : ∀ (mA0 mA1 mFix : KhMatching) (f g : ℕ → ℚ) (b0 b1 : ℕ),
      closedPairMap B mA0 mA1 mFix (fun m => f m - g m) b0 b1 =
        closedPairMap B mA0 mA1 mFix f b0 b1 - closedPairMap B mA0 mA1 mFix g b0 b1 := by
    intro mA0 mA1 mFix f g b0 b1
    unfold closedPairMap
    simp only [h_range_sum, sub_mul, Finset.sum_sub_distrib]

  have h_cpm_sum : ∀ (mA0 mA1 mFix : KhMatching) (N : ℕ) (F : ℕ → ℕ → ℚ) (b0 b1 : ℕ),
      closedPairMap B mA0 mA1 mFix (fun m => ((List.range N).map (fun k => F k m)).sum) b0 b1 =
        ∑ k ∈ Finset.range N, closedPairMap B mA0 mA1 mFix (F k) b0 b1 := by
    intro mA0 mA1 mFix N F b0 b1
    unfold closedPairMap
    simp only [h_range_sum, Finset.sum_mul]
    rw [Finset.sum_comm]

  have h_cpm_guard : ∀ (mA0 mA1 mFix : KhMatching) (qA0 qA1 : ℤ) (f : ℕ → ℚ) (b0 b1 : ℕ),
      IsBipartiteMatching B col mA0 →
      IsBipartiteMatching B col mA1 →
      IsBipartiteMatching B col mFix →
      IsDegZeroCob B mA0 mA1 qA0 qA1 f →
      closedPairMap B mA0 mA1 mFix f b0 b1 ≠ 0 →
      b0 < 1 <<< (khCyclesOfMatchings mA0 mFix).length ∧
      b1 < 1 <<< (khCyclesOfMatchings mA1 mFix).length ∧
      qA0 + 2 * (khPopcount b0 : ℤ) - ((khCyclesOfMatchings mA0 mFix).length : ℤ) =
        qA1 + 2 * (khPopcount b1 : ℤ) - ((khCyclesOfMatchings mA1 mFix).length : ℤ) := by
    intro mA0 mA1 mFix qA0 qA1 f b0 b1 hmA0 hmA1 hmFix hDeg hnz
    unfold closedPairMap at hnz
    rw [h_range_sum] at hnz
    have h_ex_mA : ∃ mA ∈ Finset.range (1 <<< (khCyclesOfMatchings mA0 mA1).length),
        f mA * (((khClosedPairBlock B mA0 mA mA1 mFix).filter
          (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1)).map
          (fun tr => (tr.2.2 : ℚ))).sum ≠ 0 := by
      by_contra hall
      exact hnz (Finset.sum_eq_zero (fun mA hmA =>
        Classical.not_not.mp (fun hne => hall ⟨mA, hmA, hne⟩)))
    obtain ⟨mA, hmA_in, hmA_nz⟩ := h_ex_mA
    have hf_nz : f mA ≠ 0 := left_ne_zero_of_mul hmA_nz
    have hblk_nz : (((khClosedPairBlock B mA0 mA mA1 mFix).filter
        (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1)).map
        (fun tr => (tr.2.2 : ℚ))).sum ≠ 0 := right_ne_zero_of_mul hmA_nz
    have h_filt_ne : (khClosedPairBlock B mA0 mA mA1 mFix).filter
        (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1) ≠ [] := by
      intro hemp
      rw [hemp] at hblk_nz
      simp at hblk_nz
    obtain ⟨tr, htr_mem⟩ := List.exists_mem_of_ne_nil _ h_filt_ne
    rw [List.mem_filter] at htr_mem
    obtain ⟨htr_blk, htr_eq⟩ := htr_mem
    obtain ⟨htr1, htr2⟩ := (Bool.and_eq_true _ _).mp htr_eq
    have hb0_eq : tr.1 = b0 := Nat.eq_of_beq_eq_true htr1
    have hb1_eq : tr.2.1 = b1 := Nat.eq_of_beq_eq_true htr2
    obtain ⟨hmA_lt, hmA_pop⟩ := hDeg mA hf_nz
    obtain ⟨htr_b0, htr_b1, htr_pop⟩ := hBlockPop mA0 mA1 mFix mA tr hmA0 hmA1 hmFix hmA_lt htr_blk
    rw [hb0_eq] at htr_b0
    rw [hb1_eq] at htr_b1
    rw [hb0_eq, hb1_eq] at htr_pop
    exact ⟨htr_b0, htr_b1, by omega⟩

  
  let IsCobFam (X1 X2 : KhTangleComplex) (δ : ℤ) (M : ℤ → ℕ → ℕ → ℕ → ℚ) : Prop :=
    ∀ (a : ℤ) (i : ℕ), i < (khGetObjs X1 a).length →
      ∀ (j : ℕ), j < (khGetObjs X2 (a + δ)).length →
        IsDegZeroCob B
          ((khGetObjs X1 a).getD i ([], 0)).1
          ((khGetObjs X2 (a + δ)).getD j ([], 0)).1
          ((khGetObjs X1 a).getD i ([], 0)).2
          ((khGetObjs X2 (a + δ)).getD j ([], 0)).2
          (M a i j)

  obtain ⟨idFam, h_idFam_def⟩ :
      ∃ idFam : ℤ → ℕ → ℕ → ℕ → ℚ,
        idFam = fun _ i j m => if i = j then cobIdQ m else 0 := ⟨_, rfl⟩

  obtain ⟨compFam, h_compFam_def⟩ :
      ∃ compFam : KhTangleComplex → KhTangleComplex → KhTangleComplex →
          ℤ → ℤ → (ℤ → ℕ → ℕ → ℕ → ℚ) → (ℤ → ℕ → ℕ → ℕ → ℚ) → ℤ → ℕ → ℕ → ℕ → ℚ,
        compFam = fun X1 X2 X3 δ1 δ2 M1 M2 a0 i0 i2 m =>
          let a1 := a0 + δ1
          let ML0 := ((khGetObjs X1 a0).getD i0 ([], 0)).1
          let ML2 := ((khGetObjs X3 (a1 + δ2)).getD i2 ([], 0)).1
          ((List.range (khGetObjs X2 a1).length).map (fun i1 =>
            let ML1 := ((khGetObjs X2 a1).getD i1 ([], 0)).1
            cobCompQ ML0 ML1 ML2 (M1 a0 i0 i1) (M2 a1 i1 i2) m)).sum := ⟨_, rfl⟩

  obtain ⟨liftL, h_liftL_def⟩ :
      ∃ liftL : KhTangleComplex → KhTangleComplex → KhTangleComplex →
          ℤ → (ℤ → ℕ → ℕ → ℕ → ℚ) → (CpucPairGen → ℚ) → (CpucPairGen → ℚ),
        liftL = fun X1 X2 XR δ M x g' =>
          let (a', jL, b', jR, b1) := g'
          if (cpucPairGenList X2 XR q (a' + b')).contains g' then
            let Bf := X2.frontier
            let a0 := a' - δ
            let ML1 := ((khGetObjs X2 a').getD jL ([], 0)).1
            let MR1 := ((khGetObjs XR b').getD jR ([], 0)).1
            let objs0 := khGetObjs X1 a0
            ((List.range objs0.length).map (fun iL =>
              let ML0 := (objs0.getD iL ([], 0)).1
              let c0 := (khCyclesOfMatchings ML0 MR1).length
              ((List.range (1 <<< c0)).map (fun b0 =>
                x (a0, iL, b', jR, b0) *
                  closedPairMap Bf ML0 ML1 MR1 (M a0 iL jL) b0 b1)).sum)).sum
          else 0 := ⟨_, rfl⟩

  obtain ⟨diffR, h_diffR_def⟩ :
      ∃ diffR : KhTangleComplex → KhTangleComplex → (CpucPairGen → ℚ) → (CpucPairGen → ℚ),
        diffR = fun XL XR x g' =>
          let (a', jL, b', jR, b1) := g'
          if (cpucPairGenList XL XR q (a' + b')).contains g' then
            let Bf := XL.frontier
            let ML1 := ((khGetObjs XL a').getD jL ([], 0)).1
            let MR1 := ((khGetObjs XR b').getD jR ([], 0)).1
            let sgn : ℚ := if khIntEven a' then 1 else -1
            let objsRm1 := khGetObjs XR (b' - 1)
            ((List.range objsRm1.length).map (fun iR =>
              let MR0 := (objsRm1.getD iR ([], 0)).1
              let c0 := (khCyclesOfMatchings MR0 ML1).length
              ((List.range (1 <<< c0)).map (fun b0 =>
                sgn * x (a', jL, b' - 1, iR, b0) *
                  closedPairMap Bf MR0 MR1 ML1 (tangleDiffEntry XR (b' - 1) iR jR) b0 b1)).sum)).sum
          else 0 := ⟨_, rfl⟩

  
  have h_diff_split : ∀ (XL XR : KhTangleComplex) (x : CpucPairGen → ℚ),
      cpucPairDiff XL XR q x = liftL XL XL XR 1 (tangleDiffEntry XL) x + diffR XL XR x := by
    intro XL XR x
    ext ⟨a', jL, b', jR, b1⟩
    simp only [cpucPairDiff, h_liftL_def, h_diffR_def, Pi.add_apply]
    split_ifs <;> ring

  have h_liftL_zero : ∀ (X1 X2 XR : KhTangleComplex) (δ : ℤ) (M : ℤ → ℕ → ℕ → ℕ → ℚ),
      liftL X1 X2 XR δ M 0 = 0 := by
    intro X1 X2 XR δ M
    ext ⟨a', jL, b', jR, b1⟩
    simp only [h_liftL_def, Pi.zero_apply]
    cases (cpucPairGenList X2 XR q (a' + b')).contains (a', jL, b', jR, b1)
    · rfl
    · simp only [↓reduceIte, h_range_sum, zero_mul, Finset.sum_const_zero]

  have h_liftL_add : ∀ (X1 X2 XR : KhTangleComplex) (δ : ℤ) (M : ℤ → ℕ → ℕ → ℕ → ℚ)
      (u v : CpucPairGen → ℚ),
      liftL X1 X2 XR δ M (u + v) = liftL X1 X2 XR δ M u + liftL X1 X2 XR δ M v := by
    intro X1 X2 XR δ M u v
    ext ⟨a', jL, b', jR, b1⟩
    simp only [h_liftL_def, Pi.add_apply]
    cases (cpucPairGenList X2 XR q (a' + b')).contains (a', jL, b', jR, b1)
    · simp
    · simp only [↓reduceIte, h_range_sum, add_mul, Finset.sum_add_distrib]

  have h_diffR_zero : ∀ (XL XR : KhTangleComplex), diffR XL XR 0 = 0 := by
    intro XL XR
    ext ⟨a', jL, b', jR, b1⟩
    simp only [h_diffR_def, Pi.zero_apply]
    cases (cpucPairGenList XL XR q (a' + b')).contains (a', jL, b', jR, b1)
    · rfl
    · simp only [↓reduceIte, h_range_sum, mul_zero, zero_mul, Finset.sum_const_zero]

  have h_diffR_add : ∀ (XL XR : KhTangleComplex) (u v : CpucPairGen → ℚ),
      diffR XL XR (u + v) = diffR XL XR u + diffR XL XR v := by
    intro XL XR u v
    ext ⟨a', jL, b', jR, b1⟩
    simp only [h_diffR_def, Pi.add_apply]
    cases (cpucPairGenList XL XR q (a' + b')).contains (a', jL, b', jR, b1)
    · simp
    · simp only [↓reduceIte, h_range_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun iR _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b0 _ => ?_)
      ring

  have h_pairDiff_add : ∀ (XL XR : KhTangleComplex) (u v : CpucPairGen → ℚ),
      cpucPairDiff XL XR q (u + v) = cpucPairDiff XL XR q u + cpucPairDiff XL XR q v := by
    intro XL XR u v
    rw [h_diff_split, h_diff_split, h_diff_split, h_liftL_add, h_diffR_add]
    abel

  have h_liftL_fam_congr : ∀ (X1 X2 XR : KhTangleComplex) (δ : ℤ)
      (M M' : ℤ → ℕ → ℕ → ℕ → ℚ) (x : CpucPairGen → ℚ),
      ValidTangleComplex B col X2 →
      (∀ (a0 : ℤ) (iL : ℕ), iL < (khGetObjs X1 a0).length →
        ∀ (jL : ℕ), jL < (khGetObjs X2 (a0 + δ)).length →
          ∀ m : ℕ, M a0 iL jL m = M' a0 iL jL m) →
      liftL X1 X2 XR δ M x = liftL X1 X2 XR δ M' x := by
    intro X1 X2 XR δ M M' x hVal2 hEqM
    ext ⟨a', jL, b', jR, b1⟩
    simp only [h_liftL_def]
    cases hc : (cpucPairGenList X2 XR q (a' + b')).contains (a', jL, b', jR, b1)
    · simp
    · simp only [↓reduceIte, h_range_sum]
      have hm := (h_mem_gen X2 XR q (a' + b') a' jL b' jR b1 hVal2).mp
        (List.contains_iff_mem.mp hc)
      have hjL : jL < (khGetObjs X2 ((a' - δ) + δ)).length := by
        rw [sub_add_cancel]
        exact hm.2.1
      refine Finset.sum_congr rfl (fun iL hiL => ?_)
      have hiL' : iL < (khGetObjs X1 (a' - δ)).length := Finset.mem_range.mp hiL
      have hfn : M (a' - δ) iL jL = M' (a' - δ) iL jL :=
        funext (hEqM (a' - δ) iL hiL' jL hjL)
      rw [hfn]

  have h_liftL_fam_add : ∀ (X1 X2 XR : KhTangleComplex) (δ : ℤ)
      (M1 M2 : ℤ → ℕ → ℕ → ℕ → ℚ) (x : CpucPairGen → ℚ),
      ValidTangleComplex B col X2 →
      liftL X1 X2 XR δ (fun a i j m => M1 a i j m + M2 a i j m) x =
        liftL X1 X2 XR δ M1 x + liftL X1 X2 XR δ M2 x := by
    intro X1 X2 XR δ M1 M2 x hVal2
    ext ⟨a', jL, b', jR, b1⟩
    simp only [h_liftL_def, Pi.add_apply]
    split_ifs
    · simp only [hVal2.1, h_range_sum, h_cpm_add, mul_add, Finset.sum_add_distrib]
    · ring

  have h_liftL_fam_sub : ∀ (X1 X2 XR : KhTangleComplex) (δ : ℤ)
      (M1 M2 : ℤ → ℕ → ℕ → ℕ → ℚ) (x : CpucPairGen → ℚ),
      ValidTangleComplex B col X2 →
      liftL X1 X2 XR δ (fun a i j m => M1 a i j m - M2 a i j m) x =
        liftL X1 X2 XR δ M1 x - liftL X1 X2 XR δ M2 x := by
    intro X1 X2 XR δ M1 M2 x hVal2
    ext ⟨a', jL, b', jR, b1⟩
    simp only [h_liftL_def, Pi.sub_apply]
    split_ifs
    · simp only [hVal2.1, h_range_sum, h_cpm_sub, mul_sub, Finset.sum_sub_distrib]
    · ring

  have h_chain_add : ∀ (XL XR : KhTangleComplex) (h0 : ℤ) (u v : CpucPairGen → ℚ),
      IsCpucPairChain XL XR q h0 u →
      IsCpucPairChain XL XR q h0 v →
      IsCpucPairChain XL XR q h0 (u + v) := by
    intro XL XR h0 u v hu hv g hnz
    by_cases hug : u g = 0
    · have hvg : v g ≠ 0 := by
        intro hv0
        apply hnz
        simp [Pi.add_apply, hug, hv0]
      exact hv g hvg
    · exact hu g hug

  have h_diff_cob : ∀ (T : KhTangleComplex),
      ValidTangleComplex B col T →
      IsCobFam T T 1 (tangleDiffEntry T) := by
    intro T hVal a i _ j _
    unfold tangleDiffEntry
    cases hf : (khGetDiff T a).find? (fun e => Nat.beq e.1.1 i && Nat.beq e.1.2 j) with
    | none =>
        intro m hm
        exact absurd rfl hm
    | some e =>
        rcases e with ⟨⟨s0, t0⟩, lc⟩
        have he_mem : ((s0, t0), lc) ∈ khGetDiff T a := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        dsimp only at he_pred
        obtain ⟨hs0, ht0⟩ := (Bool.and_eq_true _ _).mp he_pred
        have hs_eq : s0 = i := Nat.eq_of_beq_eq_true hs0
        have ht_eq : t0 = j := Nat.eq_of_beq_eq_true ht0
        subst hs_eq; subst ht_eq
        exact ((hVal.2.2.2.2.2 a).2.1 _ he_mem).2.2.2.2.2

  
  have h_liftL_chain : ∀ (X1 X2 XR : KhTangleComplex) (δ h0 : ℤ)
      (M : ℤ → ℕ → ℕ → ℕ → ℚ) (x : CpucPairGen → ℚ),
      IsCpucPairChain X1 XR q h0 x →
      IsCpucPairChain X2 XR q (h0 + δ) (liftL X1 X2 XR δ M x) := by
    intro X1 X2 XR δ h0 M x hx ⟨a', jL, b', jR, b1⟩ hnz
    simp only [h_liftL_def] at hnz
    cases hc : (cpucPairGenList X2 XR q (a' + b')).contains (a', jL, b', jR, b1)
    · rw [hc] at hnz
      simp at hnz
    · rw [hc] at hnz
      simp only [↓reduceIte, h_range_sum] at hnz
      have h_ex : ∃ iL ∈ Finset.range (khGetObjs X1 (a' - δ)).length,
          ∃ b0 ∈ Finset.range (1 <<< (khCyclesOfMatchings
            ((khGetObjs X1 (a' - δ)).getD iL ([], 0)).1
            ((khGetObjs XR b').getD jR ([], 0)).1).length),
            x (a' - δ, iL, b', jR, b0) *
              closedPairMap X2.frontier
                ((khGetObjs X1 (a' - δ)).getD iL ([], 0)).1
                ((khGetObjs X2 a').getD jL ([], 0)).1
                ((khGetObjs XR b').getD jR ([], 0)).1
                (M (a' - δ) iL jL) b0 b1 ≠ 0 := by
        by_contra hall
        apply hnz
        refine Finset.sum_eq_zero (fun iL hiL => ?_)
        exact Finset.sum_eq_zero (fun b0 hb0 =>
          Classical.not_not.mp (fun hne => hall ⟨iL, hiL, b0, hb0, hne⟩))
      obtain ⟨iL, _, b0, _, hterm_nz⟩ := h_ex
      have hx_mem := hx _ (left_ne_zero_of_mul hterm_nz)
      have hdeg := h_gen_deg_sum X1 XR q h0 _ hx_mem
      dsimp only at hdeg
      have hab : a' + b' = h0 + δ := by omega
      rw [← hab]
      exact List.contains_iff_mem.mp hc

  have h_liftL_id : ∀ (X XR : KhTangleComplex) (h0 : ℤ) (x : CpucPairGen → ℚ),
      ValidTangleComplex B col X →
      ValidTangleComplex B col XR →
      IsCpucPairChain X XR q h0 x →
      liftL X X XR 0 idFam x = x := by
    intro X XR h0 x hValX hValR hx
    ext ⟨a', jL, b', jR, b1⟩
    simp only [h_liftL_def]
    cases hc : (cpucPairGenList X XR q (a' + b')).contains (a', jL, b', jR, b1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      by_contra hx_nz
      have hmem := hx _ hx_nz
      have hdeg := h_gen_deg_sum X XR q h0 _ hmem
      dsimp only at hdeg
      rw [← hdeg] at hmem
      rw [List.contains_iff_mem.mpr hmem] at hc
      cases hc
    · simp only [↓reduceIte, sub_zero, hValX.1, h_range_sum]
      obtain ⟨_, hjL, hjR, hb1, _⟩ :=
        (h_mem_gen X XR q (a' + b') a' jL b' jR b1 hValX).mp (List.contains_iff_mem.mp hc)
      have hML1 := h_obj_bip X a' jL hValX hjL
      have hMR1 := h_obj_bip XR b' jR hValR hjR
      rw [Finset.sum_eq_single jL]
      · rw [Finset.sum_eq_single b1]
        · have hid_jL : idFam a' jL jL = cobIdQ := by
            ext m; simp [h_idFam_def]
          rw [hid_jL, hCpmId _ _ b1 b1 hML1 hMR1 hb1 hb1]
          simp
        · intro b0 hb0 hne_b0
          have hb0_lt : b0 < 1 <<< (khCyclesOfMatchings
              ((khGetObjs X a').getD jL ([], 0)).1
              ((khGetObjs XR b').getD jR ([], 0)).1).length := Finset.mem_range.mp hb0
          have hid_jL : idFam a' jL jL = cobIdQ := by
            ext m; simp [h_idFam_def]
          rw [hid_jL, hCpmId _ _ b0 b1 hML1 hMR1 hb0_lt hb1]
          simp [hne_b0]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hb1) hnot
      · intro iL _ hne_iL
        refine Finset.sum_eq_zero (fun b0 _ => ?_)
        have hid_ne : idFam a' iL jL = fun _ => 0 := by
          ext m; simp [h_idFam_def, hne_iL]
        rw [hid_ne, h_cpm_zero, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hjL) hnot

  have h_sum4_swap : ∀ (s1 s0 : Finset ℕ) (t1 t0 : ℕ → Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℚ),
      (∑ i1 ∈ s1, ∑ b1 ∈ t1 i1, ∑ i0 ∈ s0, ∑ b0 ∈ t0 i0, F i1 b1 i0 b0) =
      (∑ i0 ∈ s0, ∑ b0 ∈ t0 i0, ∑ i1 ∈ s1, ∑ b1 ∈ t1 i1, F i1 b1 i0 b0) := by
    intro s1 s0 t1 t0 F
    have h1 : ∀ i1, (∑ b1 ∈ t1 i1, ∑ i0 ∈ s0, ∑ b0 ∈ t0 i0, F i1 b1 i0 b0) =
        ∑ i0 ∈ s0, ∑ b0 ∈ t0 i0, ∑ b1 ∈ t1 i1, F i1 b1 i0 b0 := by
      intro i1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i0 _ => ?_)
      rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i0 _ => ?_)
    rw [Finset.sum_comm]

  have h_liftL_comp : ∀ (X1 X2 X3 XR : KhTangleComplex) (δ1 δ2 : ℤ)
      (M1 M2 : ℤ → ℕ → ℕ → ℕ → ℚ) (x : CpucPairGen → ℚ),
      ValidTangleComplex B col X1 →
      ValidTangleComplex B col X2 →
      ValidTangleComplex B col X3 →
      ValidTangleComplex B col XR →
      IsCobFam X2 X3 δ2 M2 →
      liftL X2 X3 XR δ2 M2 (liftL X1 X2 XR δ1 M1 x) =
        liftL X1 X3 XR (δ1 + δ2) (compFam X1 X2 X3 δ1 δ2 M1 M2) x := by
    intro X1 X2 X3 XR δ1 δ2 M1 M2 x hVal1 hVal2 hVal3 hValR hCobM2
    ext ⟨a2, i2, b, jR, b2⟩
    simp only [h_liftL_def]
    cases hc : (cpucPairGenList X3 XR q (a2 + b)).contains (a2, i2, b, jR, b2)
    · simp
    · simp only [↓reduceIte, hVal2.1, hVal3.1, h_range_sum]
      obtain ⟨_, hi2, hjR, hb2, hq2⟩ :=
        (h_mem_gen X3 XR q (a2 + b) a2 i2 b jR b2 hVal3).mp (List.contains_iff_mem.mp hc)
      have hML2 := h_obj_bip X3 a2 i2 hVal3 hi2
      have hMR := h_obj_bip XR b jR hValR hjR
      let a1 := a2 - δ2
      let a0 := a2 - (δ1 + δ2)
      have ha1_sub : a1 - δ1 = a0 := by omega
      have ha0_add : a0 + δ1 = a1 := by omega
      have ha1_add : a1 + δ2 = a2 := by omega
      have h_unguard : ∀ i1 ∈ Finset.range (khGetObjs X2 a1).length,
          ∀ b1 ∈ Finset.range (1 <<< (khCyclesOfMatchings
            ((khGetObjs X2 a1).getD i1 ([], 0)).1
            ((khGetObjs XR b).getD jR ([], 0)).1).length),
          (if (cpucPairGenList X2 XR q (a1 + b)).contains (a1, i1, b, jR, b1) then
            ∑ i0 ∈ Finset.range (khGetObjs X1 a0).length,
              ∑ b0 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                ((khGetObjs X1 a0).getD i0 ([], 0)).1
                ((khGetObjs XR b).getD jR ([], 0)).1).length),
                x (a0, i0, b, jR, b0) *
                  closedPairMap B
                    ((khGetObjs X1 a0).getD i0 ([], 0)).1
                    ((khGetObjs X2 a1).getD i1 ([], 0)).1
                    ((khGetObjs XR b).getD jR ([], 0)).1
                    (M1 a0 i0 i1) b0 b1
           else 0) *
            closedPairMap B
              ((khGetObjs X2 a1).getD i1 ([], 0)).1
              ((khGetObjs X3 a2).getD i2 ([], 0)).1
              ((khGetObjs XR b).getD jR ([], 0)).1
              (M2 a1 i1 i2) b1 b2 =
          (∑ i0 ∈ Finset.range (khGetObjs X1 a0).length,
            ∑ b0 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs X1 a0).getD i0 ([], 0)).1
              ((khGetObjs XR b).getD jR ([], 0)).1).length),
              x (a0, i0, b, jR, b0) *
                closedPairMap B
                  ((khGetObjs X1 a0).getD i0 ([], 0)).1
                  ((khGetObjs X2 a1).getD i1 ([], 0)).1
                  ((khGetObjs XR b).getD jR ([], 0)).1
                  (M1 a0 i0 i1) b0 b1) *
            closedPairMap B
              ((khGetObjs X2 a1).getD i1 ([], 0)).1
              ((khGetObjs X3 a2).getD i2 ([], 0)).1
              ((khGetObjs XR b).getD jR ([], 0)).1
              (M2 a1 i1 i2) b1 b2 := by
        intro i1 hi1 b1 hb1
        by_cases hw2 : closedPairMap B
            ((khGetObjs X2 a1).getD i1 ([], 0)).1
            ((khGetObjs X3 a2).getD i2 ([], 0)).1
            ((khGetObjs XR b).getD jR ([], 0)).1
            (M2 a1 i1 i2) b1 b2 = 0
        · rw [hw2, mul_zero, mul_zero]
        · have hi1_lt : i1 < (khGetObjs X2 a1).length := Finset.mem_range.mp hi1
          have hb1_lt : b1 < 1 <<< (khCyclesOfMatchings
              ((khGetObjs X2 a1).getD i1 ([], 0)).1
              ((khGetObjs XR b).getD jR ([], 0)).1).length := Finset.mem_range.mp hb1
          have hML1 := h_obj_bip X2 a1 i1 hVal2 hi1_lt
          have hDegM2 : IsDegZeroCob B
              ((khGetObjs X2 a1).getD i1 ([], 0)).1
              ((khGetObjs X3 a2).getD i2 ([], 0)).1
              ((khGetObjs X2 a1).getD i1 ([], 0)).2
              ((khGetObjs X3 a2).getD i2 ([], 0)).2
              (M2 a1 i1 i2) := by
            have hd := hCobM2 a1 i1 hi1_lt i2 (by rw [ha1_add]; exact hi2)
            simpa [ha1_add] using hd
          obtain ⟨_, _, hq_shift⟩ := h_cpm_guard _ _ _ _ _ _ b1 b2 hML1 hML2 hMR hDegM2 hw2
          have hmem_mid : (a1, i1, b, jR, b1) ∈ cpucPairGenList X2 XR q (a1 + b) := by
            rw [h_mem_gen X2 XR q (a1 + b) a1 i1 b jR b1 hVal2]
            exact ⟨by omega, hi1_lt, hjR, hb1_lt, by omega⟩
          rw [List.contains_iff_mem.mpr hmem_mid]
          simp only [↓reduceIte]
      have h_lhs :
          (∑ i1 ∈ Finset.range (khGetObjs X2 a1).length,
            ∑ b1 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs X2 a1).getD i1 ([], 0)).1
              ((khGetObjs XR b).getD jR ([], 0)).1).length),
              (if (cpucPairGenList X2 XR q (a1 + b)).contains (a1, i1, b, jR, b1) then
                ∑ i0 ∈ Finset.range (khGetObjs X1 (a1 - δ1)).length,
                  ∑ b0 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                    ((khGetObjs X1 (a1 - δ1)).getD i0 ([], 0)).1
                    ((khGetObjs XR b).getD jR ([], 0)).1).length),
                    x (a1 - δ1, i0, b, jR, b0) *
                      closedPairMap B
                        ((khGetObjs X1 (a1 - δ1)).getD i0 ([], 0)).1
                        ((khGetObjs X2 a1).getD i1 ([], 0)).1
                        ((khGetObjs XR b).getD jR ([], 0)).1
                        (M1 (a1 - δ1) i0 i1) b0 b1
               else 0) *
                closedPairMap B
                  ((khGetObjs X2 a1).getD i1 ([], 0)).1
                  ((khGetObjs X3 a2).getD i2 ([], 0)).1
                  ((khGetObjs XR b).getD jR ([], 0)).1
                  (M2 a1 i1 i2) b1 b2) =
          ∑ i1 ∈ Finset.range (khGetObjs X2 a1).length,
            ∑ b1 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs X2 a1).getD i1 ([], 0)).1
              ((khGetObjs XR b).getD jR ([], 0)).1).length),
              ∑ i0 ∈ Finset.range (khGetObjs X1 a0).length,
                ∑ b0 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                  ((khGetObjs X1 a0).getD i0 ([], 0)).1
                  ((khGetObjs XR b).getD jR ([], 0)).1).length),
                  x (a0, i0, b, jR, b0) *
                    (closedPairMap B
                      ((khGetObjs X1 a0).getD i0 ([], 0)).1
                      ((khGetObjs X2 a1).getD i1 ([], 0)).1
                      ((khGetObjs XR b).getD jR ([], 0)).1
                      (M1 a0 i0 i1) b0 b1 *
                    closedPairMap B
                      ((khGetObjs X2 a1).getD i1 ([], 0)).1
                      ((khGetObjs X3 a2).getD i2 ([], 0)).1
                      ((khGetObjs XR b).getD jR ([], 0)).1
                      (M2 a1 i1 i2) b1 b2) := by
        rw [ha1_sub]
        refine Finset.sum_congr rfl (fun i1 hi1 => ?_)
        refine Finset.sum_congr rfl (fun b1 hb1 => ?_)
        rw [h_unguard i1 hi1 b1 hb1, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i0 _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun b0 _ => mul_assoc _ _ _)
      change _ = ∑ i0 ∈ Finset.range (khGetObjs X1 a0).length, _
      rw [h_lhs, h_sum4_swap]
      refine Finset.sum_congr rfl (fun i0 hi0 => ?_)
      have hi0_lt : i0 < (khGetObjs X1 a0).length := Finset.mem_range.mp hi0
      have hML0 := h_obj_bip X1 a0 i0 hVal1 hi0_lt
      refine Finset.sum_congr rfl (fun b0 _ => ?_)
      simp_rw [← Finset.mul_sum]
      congr 1
      simp only [h_compFam_def]
      rw [ha0_add, ha1_add, h_cpm_sum]
      refine Finset.sum_congr rfl (fun i1 hi1 => ?_)
      have hi1_lt : i1 < (khGetObjs X2 a1).length := Finset.mem_range.mp hi1
      have hML1 := h_obj_bip X2 a1 i1 hVal2 hi1_lt
      rw [hCpmComp _ _ _ _ _ _ b0 b2 hML0 hML1 hML2 hMR, h_range_sum]

  
  have h_interchange_gen : ∀ (X1 X2 XR : KhTangleComplex) (δ : ℤ)
      (M : ℤ → ℕ → ℕ → ℕ → ℚ) (x : CpucPairGen → ℚ) (g' : CpucPairGen),
      ValidTangleComplex B col X1 →
      ValidTangleComplex B col X2 →
      ValidTangleComplex B col XR →
      IsCobFam X1 X2 δ M →
      (if khIntEven (g'.1 - δ) then (1 : ℚ) else -1) *
        diffR X2 XR (liftL X1 X2 XR δ M x) g' =
      (if khIntEven g'.1 then (1 : ℚ) else -1) *
        liftL X1 X2 XR δ M (diffR X1 XR x) g' := by
    intro X1 X2 XR δ M x ⟨a', jL, b', jR, b11⟩ hVal1 hVal2 hValR hCobM
    simp only [h_diffR_def, h_liftL_def]
    cases hc : (cpucPairGenList X2 XR q (a' + b')).contains (a', jL, b', jR, b11)
    · simp
    · simp only [↓reduceIte, hVal1.1, hVal2.1, h_range_sum]
      obtain ⟨_, hjL, hjR, hb11, hq11⟩ :=
        (h_mem_gen X2 XR q (a' + b') a' jL b' jR b11 hVal2).mp (List.contains_iff_mem.mp hc)
      have hML1 := h_obj_bip X2 a' jL hVal2 hjL
      have hMR1 := h_obj_bip XR b' jR hValR hjR
      have hCobDR := h_diff_cob XR hValR
      let a0 := a' - δ
      have ha0_add : a0 + δ = a' := sub_add_cancel a' δ
      obtain ⟨S, hS_def⟩ : ∃ S : ℚ, S =
        ∑ iL ∈ Finset.range (khGetObjs X1 a0).length,
          ∑ iR ∈ Finset.range (khGetObjs XR (b' - 1)).length,
            ∑ b00 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs X1 a0).getD iL ([], 0)).1
              ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length),
              x (a0, iL, b' - 1, iR, b00) *
                (∑ b10 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                  ((khGetObjs X2 a').getD jL ([], 0)).1
                  ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length),
                  closedPairMap B
                    ((khGetObjs X1 a0).getD iL ([], 0)).1
                    ((khGetObjs X2 a').getD jL ([], 0)).1
                    ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                    (M a0 iL jL) b00 b10 *
                  closedPairMap B
                    ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                    ((khGetObjs XR b').getD jR ([], 0)).1
                    ((khGetObjs X2 a').getD jL ([], 0)).1
                    (tangleDiffEntry XR (b' - 1) iR jR) b10 b11) := ⟨_, rfl⟩
      have h_side1 :
          (∑ iR ∈ Finset.range (khGetObjs XR (b' - 1)).length,
            ∑ b10 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
              ((khGetObjs X2 a').getD jL ([], 0)).1).length),
              (if khIntEven a' then (1 : ℚ) else -1) *
                (if (cpucPairGenList X2 XR q (a' + (b' - 1))).contains (a', jL, b' - 1, iR, b10) then
                  ∑ iL ∈ Finset.range (khGetObjs X1 a0).length,
                    ∑ b00 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                      ((khGetObjs X1 a0).getD iL ([], 0)).1
                      ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length),
                      x (a0, iL, b' - 1, iR, b00) *
                        closedPairMap B
                          ((khGetObjs X1 a0).getD iL ([], 0)).1
                          ((khGetObjs X2 a').getD jL ([], 0)).1
                          ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                          (M a0 iL jL) b00 b10
                 else 0) *
                closedPairMap B
                  ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                  ((khGetObjs XR b').getD jR ([], 0)).1
                  ((khGetObjs X2 a').getD jL ([], 0)).1
                  (tangleDiffEntry XR (b' - 1) iR jR) b10 b11) =
          (if khIntEven a' then (1 : ℚ) else -1) * S := by
        rw [hS_def, Finset.mul_sum]
        have h_step1 :
            (∑ iR ∈ Finset.range (khGetObjs XR (b' - 1)).length,
              ∑ b10 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                ((khGetObjs X2 a').getD jL ([], 0)).1).length),
                (if khIntEven a' then (1 : ℚ) else -1) *
                  (if (cpucPairGenList X2 XR q (a' + (b' - 1))).contains (a', jL, b' - 1, iR, b10) then
                    ∑ iL ∈ Finset.range (khGetObjs X1 a0).length,
                      ∑ b00 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                        ((khGetObjs X1 a0).getD iL ([], 0)).1
                        ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length),
                        x (a0, iL, b' - 1, iR, b00) *
                          closedPairMap B
                            ((khGetObjs X1 a0).getD iL ([], 0)).1
                            ((khGetObjs X2 a').getD jL ([], 0)).1
                            ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                            (M a0 iL jL) b00 b10
                   else 0) *
                  closedPairMap B
                    ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                    ((khGetObjs XR b').getD jR ([], 0)).1
                    ((khGetObjs X2 a').getD jL ([], 0)).1
                    (tangleDiffEntry XR (b' - 1) iR jR) b10 b11) =
            ∑ iR ∈ Finset.range (khGetObjs XR (b' - 1)).length,
              ∑ iL ∈ Finset.range (khGetObjs X1 a0).length,
                (if khIntEven a' then (1 : ℚ) else -1) *
                  (∑ b00 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                    ((khGetObjs X1 a0).getD iL ([], 0)).1
                    ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length),
                    x (a0, iL, b' - 1, iR, b00) *
                      (∑ b10 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                        ((khGetObjs X2 a').getD jL ([], 0)).1
                        ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length),
                        closedPairMap B
                          ((khGetObjs X1 a0).getD iL ([], 0)).1
                          ((khGetObjs X2 a').getD jL ([], 0)).1
                          ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                          (M a0 iL jL) b00 b10 *
                        closedPairMap B
                          ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                          ((khGetObjs XR b').getD jR ([], 0)).1
                          ((khGetObjs X2 a').getD jL ([], 0)).1
                          (tangleDiffEntry XR (b' - 1) iR jR) b10 b11)) := by
          refine Finset.sum_congr rfl (fun iR hiR => ?_)
          have hiR_lt : iR < (khGetObjs XR (b' - 1)).length := Finset.mem_range.mp hiR
          have hMR0 := h_obj_bip XR (b' - 1) iR hValR hiR_lt
          have hcyc_RL : khCyclesOfMatchings
              ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
              ((khGetObjs X2 a').getD jL ([], 0)).1 =
            khCyclesOfMatchings
              ((khGetObjs X2 a').getD jL ([], 0)).1
              ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1 := (hCycSym _ _ hMR0 hML1).1
          have hcyc_R1L1 : khCyclesOfMatchings
              ((khGetObjs XR b').getD jR ([], 0)).1
              ((khGetObjs X2 a').getD jL ([], 0)).1 =
            khCyclesOfMatchings
              ((khGetObjs X2 a').getD jL ([], 0)).1
              ((khGetObjs XR b').getD jR ([], 0)).1 := (hCycSym _ _ hMR1 hML1).1
          rw [hcyc_RL]
          have h_ug : ∀ b10 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs X2 a').getD jL ([], 0)).1
              ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length),
              (if khIntEven a' then (1 : ℚ) else -1) *
                (if (cpucPairGenList X2 XR q (a' + (b' - 1))).contains (a', jL, b' - 1, iR, b10) then
                  ∑ iL ∈ Finset.range (khGetObjs X1 a0).length,
                    ∑ b00 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                      ((khGetObjs X1 a0).getD iL ([], 0)).1
                      ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length),
                      x (a0, iL, b' - 1, iR, b00) *
                        closedPairMap B
                          ((khGetObjs X1 a0).getD iL ([], 0)).1
                          ((khGetObjs X2 a').getD jL ([], 0)).1
                          ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                          (M a0 iL jL) b00 b10
                 else 0) *
                closedPairMap B
                  ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                  ((khGetObjs XR b').getD jR ([], 0)).1
                  ((khGetObjs X2 a').getD jL ([], 0)).1
                  (tangleDiffEntry XR (b' - 1) iR jR) b10 b11 =
              ∑ iL ∈ Finset.range (khGetObjs X1 a0).length,
                ∑ b00 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                  ((khGetObjs X1 a0).getD iL ([], 0)).1
                  ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length),
                  (if khIntEven a' then (1 : ℚ) else -1) *
                    (x (a0, iL, b' - 1, iR, b00) *
                      (closedPairMap B
                        ((khGetObjs X1 a0).getD iL ([], 0)).1
                        ((khGetObjs X2 a').getD jL ([], 0)).1
                        ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                        (M a0 iL jL) b00 b10 *
                      closedPairMap B
                        ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                        ((khGetObjs XR b').getD jR ([], 0)).1
                        ((khGetObjs X2 a').getD jL ([], 0)).1
                        (tangleDiffEntry XR (b' - 1) iR jR) b10 b11)) := by
            intro b10 hb10
            by_cases hwR : closedPairMap B
                ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                ((khGetObjs XR b').getD jR ([], 0)).1
                ((khGetObjs X2 a').getD jL ([], 0)).1
                (tangleDiffEntry XR (b' - 1) iR jR) b10 b11 = 0
            · rw [hwR, mul_zero]
              symm
              refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => ?_))
              rw [mul_zero, mul_zero, mul_zero]
            · have hb10_lt : b10 < 1 <<< (khCyclesOfMatchings
                  ((khGetObjs X2 a').getD jL ([], 0)).1
                  ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length := Finset.mem_range.mp hb10
              have hDegR : IsDegZeroCob B
                  ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                  ((khGetObjs XR b').getD jR ([], 0)).1
                  ((khGetObjs XR (b' - 1)).getD iR ([], 0)).2
                  ((khGetObjs XR b').getD jR ([], 0)).2
                  (tangleDiffEntry XR (b' - 1) iR jR) := by
                have hd := hCobDR (b' - 1) iR hiR_lt jR (by rw [sub_add_cancel]; exact hjR)
                simpa [sub_add_cancel] using hd
              obtain ⟨_, _, hq_sh⟩ := h_cpm_guard _ _ _ _ _ _ b10 b11 hMR0 hMR1 hML1 hDegR hwR
              rw [hcyc_RL, hcyc_R1L1] at hq_sh
              have hmem_mid : (a', jL, b' - 1, iR, b10) ∈ cpucPairGenList X2 XR q (a' + (b' - 1)) := by
                rw [h_mem_gen X2 XR q (a' + (b' - 1)) a' jL (b' - 1) iR b10 hVal2]
                exact ⟨by omega, hjL, hiR_lt, hb10_lt, by omega⟩
              rw [List.contains_iff_mem.mpr hmem_mid]
              simp only [↓reduceIte]
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun iL _ => ?_)
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun b00 _ => by ring)
          rw [Finset.sum_congr rfl (fun b10 hb10 => h_ug b10 hb10)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun iL _ => ?_)
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b00 _ => ?_)
          rw [← Finset.mul_sum, ← Finset.mul_sum]
        rw [h_step1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun iL _ => ?_)
        rw [Finset.mul_sum]

      have h_side2 :
          (∑ iL ∈ Finset.range (khGetObjs X1 a0).length,
            ∑ b01 ∈ Finset.range (1 <<< (khCyclesOfMatchings
              ((khGetObjs X1 a0).getD iL ([], 0)).1
              ((khGetObjs XR b').getD jR ([], 0)).1).length),
              (if (cpucPairGenList X1 XR q (a0 + b')).contains (a0, iL, b', jR, b01) then
                ∑ iR ∈ Finset.range (khGetObjs XR (b' - 1)).length,
                  ∑ b00 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                    ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                    ((khGetObjs X1 a0).getD iL ([], 0)).1).length),
                    (if khIntEven a0 then (1 : ℚ) else -1) * x (a0, iL, b' - 1, iR, b00) *
                      closedPairMap B
                        ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                        ((khGetObjs XR b').getD jR ([], 0)).1
                        ((khGetObjs X1 a0).getD iL ([], 0)).1
                        (tangleDiffEntry XR (b' - 1) iR jR) b00 b01
               else 0) *
              closedPairMap B
                ((khGetObjs X1 a0).getD iL ([], 0)).1
                ((khGetObjs X2 a').getD jL ([], 0)).1
                ((khGetObjs XR b').getD jR ([], 0)).1
                (M a0 iL jL) b01 b11) =
          (if khIntEven a0 then (1 : ℚ) else -1) * S := by
        rw [hS_def, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun iL hiL => ?_)
        have hiL_lt : iL < (khGetObjs X1 a0).length := Finset.mem_range.mp hiL
        have hML0 := h_obj_bip X1 a0 iL hVal1 hiL_lt
        have h_ug2 : ∀ b01 ∈ Finset.range (1 <<< (khCyclesOfMatchings
            ((khGetObjs X1 a0).getD iL ([], 0)).1
            ((khGetObjs XR b').getD jR ([], 0)).1).length),
            (if (cpucPairGenList X1 XR q (a0 + b')).contains (a0, iL, b', jR, b01) then
              ∑ iR ∈ Finset.range (khGetObjs XR (b' - 1)).length,
                ∑ b00 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                  ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                  ((khGetObjs X1 a0).getD iL ([], 0)).1).length),
                  (if khIntEven a0 then (1 : ℚ) else -1) * x (a0, iL, b' - 1, iR, b00) *
                    closedPairMap B
                      ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                      ((khGetObjs XR b').getD jR ([], 0)).1
                      ((khGetObjs X1 a0).getD iL ([], 0)).1
                      (tangleDiffEntry XR (b' - 1) iR jR) b00 b01
             else 0) *
            closedPairMap B
              ((khGetObjs X1 a0).getD iL ([], 0)).1
              ((khGetObjs X2 a').getD jL ([], 0)).1
              ((khGetObjs XR b').getD jR ([], 0)).1
              (M a0 iL jL) b01 b11 =
            ∑ iR ∈ Finset.range (khGetObjs XR (b' - 1)).length,
              ∑ b00 ∈ Finset.range (1 <<< (khCyclesOfMatchings
                ((khGetObjs X1 a0).getD iL ([], 0)).1
                ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1).length),
                (if khIntEven a0 then (1 : ℚ) else -1) *
                  (x (a0, iL, b' - 1, iR, b00) *
                    (closedPairMap B
                      ((khGetObjs XR (b' - 1)).getD iR ([], 0)).1
                      ((khGetObjs XR b').getD jR ([], 0)).1
                      ((khGetObjs X1 a0).getD iL ([], 0)).1
                      (tangleDiffEntry XR (b' - 1) iR jR) b00 b01 *
                    closedPairMap B
                      ((khGetObjs X1 a0).getD iL ([], 0)).1
                      ((khGetObjs X2 a').getD jL ([], 0)).1
                      ((khGetObjs XR b').getD jR ([], 0)).1
                      (M a0 iL jL) b01 b11)) := by
          intro b01 hb01
          by_cases hwL : closedPairMap B
              ((khGetObjs X1 a0).getD iL ([], 0)).1
              ((khGetObjs X2 a').getD jL ([], 0)).1
              ((khGetObjs XR b').getD jR ([], 0)).1
              (M a0 iL jL) b01 b11 = 0
          · rw [hwL, mul_zero]
            symm
            refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => ?_))
            rw [mul_zero, mul_zero, mul_zero]
          · have hb01_lt : b01 < 1 <<< (khCyclesOfMatchings
                ((khGetObjs X1 a0).getD iL ([], 0)).1
                ((khGetObjs XR b').getD jR ([], 0)).1).length := Finset.mem_range.mp hb01
            have hDegL : IsDegZeroCob B
                ((khGetObjs X1 a0).getD iL ([], 0)).1
                ((khGetObjs X2 a').getD jL ([], 0)).1
                ((khGetObjs X1 a0).getD iL ([], 0)).2
                ((khGetObjs X2 a').getD jL ([], 0)).2
                (M a0 iL jL) := by
              have hd := hCobM a0 iL hiL_lt jL (by rw [ha0_add]; exact hjL)
              simpa [ha0_add] using hd
            obtain ⟨_, _, hq_sh⟩ := h_cpm_guard _ _ _ _ _ _ b01 b11 hML0 hML1 hMR1 hDegL hwL
            have hmem_mid : (a0, iL, b', jR, b01) ∈ cpucPairGenList X1 XR q (a0 + b') := by
              rw [h_mem_gen X1 XR q (a0 + b') a0 iL b' jR b01 hVal1]
              exact ⟨by omega, hiL_lt, hjR, hb01_lt, by omega⟩
            rw [List.contains_iff_mem.mpr hmem_mid]
            simp only [↓reduceIte]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun iR hiR => ?_)
            have hiR_lt : iR < (khGetObjs XR (b' - 1)).length := Finset.mem_range.mp hiR
            have hMR0 := h_obj_bip XR (b' - 1) iR hValR hiR_lt
            rw [(hCycSym _ _ hMR0 hML0).1, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun b00 _ => by ring)
        rw [Finset.sum_congr rfl (fun b01 hb01 => h_ug2 b01 hb01)]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun iR hiR => ?_)
        have hiR_lt : iR < (khGetObjs XR (b' - 1)).length := Finset.mem_range.mp hiR
        have hMR0 := h_obj_bip XR (b' - 1) iR hValR hiR_lt
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b00 _ => ?_)
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hinter := hCpmInter _ _ _ _ (M a0 iL jL) (tangleDiffEntry XR (b' - 1) iR jR)
          b00 b11 hML0 hML1 hMR0 hMR1
        simp only [h_range_sum] at hinter
        rw [← hinter]

      change (if khIntEven a0 then (1 : ℚ) else -1) * _ =
        (if khIntEven a' then (1 : ℚ) else -1) * _
      rw [h_side1, h_side2]
      ring

  have h_interchange_0 : ∀ (X1 X2 XR : KhTangleComplex)
      (M : ℤ → ℕ → ℕ → ℕ → ℚ) (x : CpucPairGen → ℚ),
      ValidTangleComplex B col X1 →
      ValidTangleComplex B col X2 →
      ValidTangleComplex B col XR →
      IsCobFam X1 X2 0 M →
      diffR X2 XR (liftL X1 X2 XR 0 M x) = liftL X1 X2 XR 0 M (diffR X1 XR x) := by
    intro X1 X2 XR M x hVal1 hVal2 hValR hCobM
    ext g'
    have hg := h_interchange_gen X1 X2 XR 0 M x g' hVal1 hVal2 hValR hCobM
    rw [sub_zero] at hg
    have hs_ne : (if khIntEven g'.1 then (1 : ℚ) else -1) ≠ 0 := by
      cases khIntEven g'.1 <;> norm_num
    exact mul_left_cancel₀ hs_ne hg

  have h_interchange_neg1 : ∀ (X1 X2 XR : KhTangleComplex)
      (M : ℤ → ℕ → ℕ → ℕ → ℚ) (x : CpucPairGen → ℚ),
      ValidTangleComplex B col X1 →
      ValidTangleComplex B col X2 →
      ValidTangleComplex B col XR →
      IsCobFam X1 X2 (-1) M →
      diffR X2 XR (liftL X1 X2 XR (-1) M x) + liftL X1 X2 XR (-1) M (diffR X1 XR x) = 0 := by
    intro X1 X2 XR M x hVal1 hVal2 hValR hCobM
    ext g'
    simp only [Pi.add_apply, Pi.zero_apply]
    have hg := h_interchange_gen X1 X2 XR (-1) M x g' hVal1 hVal2 hValR hCobM
    have hsub : g'.1 - (-1) = g'.1 + 1 := sub_neg_eq_add g'.1 1
    rw [hsub, h_even_add1] at hg
    cases hk : khIntEven g'.1
    · rw [hk] at hg
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hg
      linarith
    · rw [hk] at hg
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hg
      linarith

  
  have h_left_transfer : ∀ (T1 T2 XR : KhTangleComplex) (h0 : ℤ),
      TangleHomotopyEquiv B col T1 T2 →
      ValidTangleComplex B col XR →
      (CpucPairNonzeroCoh T1 XR q h0 → CpucPairNonzeroCoh T2 XR q h0) ∧
      (CpucPairExactAt T1 XR q h0 → CpucPairExactAt T2 XR q h0) := by
    intro T1 T2 XR h0 hEq hValR
    obtain ⟨hVal1, hVal2, F, G, H, K, hF_deg, hG_deg, hH_deg, hK_deg,
            hF_ch, hG_ch, hH_htpy, hK_htpy⟩ := hEq
    have hCobD1 : IsCobFam T1 T1 1 (tangleDiffEntry T1) := h_diff_cob T1 hVal1
    have hCobD2 : IsCobFam T2 T2 1 (tangleDiffEntry T2) := h_diff_cob T2 hVal2
    have hCobF : IsCobFam T1 T2 0 F := by
      intro a i hi j hj
      rw [add_zero] at hj ⊢
      exact hF_deg a i hi j hj
    have hCobG : IsCobFam T2 T1 0 G := by
      intro a j hj i hi
      rw [add_zero] at hi ⊢
      exact hG_deg a j hj i hi
    have hCobH : IsCobFam T1 T1 (-1) H := by
      intro a i hi i' hi'
      have ha : a + (-1) = a - 1 := by omega
      rw [ha] at hi' ⊢
      exact hH_deg a i hi i' hi'
    have hCobK : IsCobFam T2 T2 (-1) K := by
      intro a j hj j' hj'
      have ha : a + (-1) = a - 1 := by omega
      rw [ha] at hj' ⊢
      exact hK_deg a j hj j' hj'

    let Fhat := liftL T1 T2 XR 0 F
    let Ghat := liftL T2 T1 XR 0 G
    let Hhat := liftL T1 T1 XR (-1) H
    let Khat := liftL T2 T2 XR (-1) K
    have hFhat_zero : Fhat 0 = 0 := h_liftL_zero T1 T2 XR 0 F
    have hGhat_zero : Ghat 0 = 0 := h_liftL_zero T2 T1 XR 0 G
    have hHhat_zero : Hhat 0 = 0 := h_liftL_zero T1 T1 XR (-1) H
    have hKhat_zero : Khat 0 = 0 := h_liftL_zero T2 T2 XR (-1) K
    have hFhat_add : ∀ u v, Fhat (u + v) = Fhat u + Fhat v := h_liftL_add T1 T2 XR 0 F
    have hGhat_add : ∀ u v, Ghat (u + v) = Ghat u + Ghat v := h_liftL_add T2 T1 XR 0 G
    have hHhat_add : ∀ u v, Hhat (u + v) = Hhat u + Hhat v := h_liftL_add T1 T1 XR (-1) H
    have hKhat_add : ∀ u v, Khat (u + v) = Khat u + Khat v := h_liftL_add T2 T2 XR (-1) K

    have hF_chain_map : ∀ x : CpucPairGen → ℚ,
        cpucPairDiff T2 XR q (Fhat x) = Fhat (cpucPairDiff T1 XR q x) := by
      intro x
      rw [h_diff_split T2 XR (Fhat x), h_diff_split T1 XR x, hFhat_add]
      have hL : liftL T2 T2 XR 1 (tangleDiffEntry T2) (Fhat x) =
          Fhat (liftL T1 T1 XR 1 (tangleDiffEntry T1) x) := by
        dsimp only [Fhat]
        rw [h_liftL_comp T1 T2 T2 XR 0 1 F (tangleDiffEntry T2) x hVal1 hVal2 hVal2 hValR hCobD2,
            h_liftL_comp T1 T1 T2 XR 1 0 (tangleDiffEntry T1) F x hVal1 hVal1 hVal2 hValR hCobF]
        have h01 : (0 : ℤ) + 1 = 1 := rfl
        have h10 : (1 : ℤ) + 0 = 1 := rfl
        rw [h01, h10]
        apply h_liftL_fam_congr T1 T2 XR 1 _ _ x hVal2
        intro a0 i0 hi0 j2 hj2 m
        simp only [h_compFam_def]
        have ha00 : a0 + 0 = a0 := add_zero a0
        have ha10 : a0 + 1 + 0 = a0 + 1 := add_zero (a0 + 1)
        simp only [ha00, ha10]
        exact hF_ch a0 i0 hi0 j2 hj2 m
      have hR : diffR T2 XR (Fhat x) = Fhat (diffR T1 XR x) :=
        h_interchange_0 T1 T2 XR F x hVal1 hVal2 hValR hCobF
      rw [hL, hR]

    have hG_chain_map : ∀ y : CpucPairGen → ℚ,
        cpucPairDiff T1 XR q (Ghat y) = Ghat (cpucPairDiff T2 XR q y) := by
      intro y
      rw [h_diff_split T1 XR (Ghat y), h_diff_split T2 XR y, hGhat_add]
      have hL : liftL T1 T1 XR 1 (tangleDiffEntry T1) (Ghat y) =
          Ghat (liftL T2 T2 XR 1 (tangleDiffEntry T2) y) := by
        dsimp only [Ghat]
        rw [h_liftL_comp T2 T1 T1 XR 0 1 G (tangleDiffEntry T1) y hVal2 hVal1 hVal1 hValR hCobD1,
            h_liftL_comp T2 T2 T1 XR 1 0 (tangleDiffEntry T2) G y hVal2 hVal2 hVal1 hValR hCobG]
        have h01 : (0 : ℤ) + 1 = 1 := rfl
        have h10 : (1 : ℤ) + 0 = 1 := rfl
        rw [h01, h10]
        apply h_liftL_fam_congr T2 T1 XR 1 _ _ y hVal1
        intro a0 j0 hj0 i2 hi2 m
        simp only [h_compFam_def]
        have ha00 : a0 + 0 = a0 := add_zero a0
        have ha10 : a0 + 1 + 0 = a0 + 1 := add_zero (a0 + 1)
        simp only [ha00, ha10]
        exact hG_ch a0 j0 hj0 i2 hi2 m
      have hR : diffR T1 XR (Ghat y) = Ghat (diffR T2 XR y) :=
        h_interchange_0 T2 T1 XR G y hVal2 hVal1 hValR hCobG
      rw [hL, hR]

    have hH_htpy_eq : ∀ (hs : ℤ) (x : CpucPairGen → ℚ),
        IsCpucPairChain T1 XR q hs x →
        x - Ghat (Fhat x) =
          cpucPairDiff T1 XR q (Hhat x) + Hhat (cpucPairDiff T1 XR q x) := by
      intro hs x hx
      have h_id : x = liftL T1 T1 XR 0 idFam x := (h_liftL_id T1 XR hs x hVal1 hValR hx).symm
      have h_gf : Ghat (Fhat x) = liftL T1 T1 XR 0 (compFam T1 T2 T1 0 0 F G) x :=
        h_liftL_comp T1 T2 T1 XR 0 0 F G x hVal1 hVal2 hVal1 hValR hCobG
      have h_dl_h : liftL T1 T1 XR 1 (tangleDiffEntry T1) (Hhat x) =
          liftL T1 T1 XR 0 (compFam T1 T1 T1 (-1) 1 H (tangleDiffEntry T1)) x := by
        have hc := h_liftL_comp T1 T1 T1 XR (-1) 1 H (tangleDiffEntry T1) x
          hVal1 hVal1 hVal1 hValR hCobD1
        have hz : (-1 : ℤ) + 1 = 0 := by omega
        rw [hz] at hc
        exact hc
      have h_h_dl : Hhat (liftL T1 T1 XR 1 (tangleDiffEntry T1) x) =
          liftL T1 T1 XR 0 (compFam T1 T1 T1 1 (-1) (tangleDiffEntry T1) H) x := by
        have hc := h_liftL_comp T1 T1 T1 XR 1 (-1) (tangleDiffEntry T1) H x
          hVal1 hVal1 hVal1 hValR hCobH
        have hz : (1 : ℤ) + (-1) = 0 := by omega
        rw [hz] at hc
        exact hc
      have h_vert : x - Ghat (Fhat x) =
          liftL T1 T1 XR 1 (tangleDiffEntry T1) (Hhat x) +
          Hhat (liftL T1 T1 XR 1 (tangleDiffEntry T1) x) := by
        have h_sub : x - Ghat (Fhat x) =
            liftL T1 T1 XR 0 idFam x - liftL T1 T1 XR 0 (compFam T1 T2 T1 0 0 F G) x :=
          congrArg₂ (· - ·) h_id h_gf
        rw [h_sub]
        rw [← h_liftL_fam_sub T1 T1 XR 0 idFam (compFam T1 T2 T1 0 0 F G) x hVal1]
        rw [h_dl_h, h_h_dl, ← h_liftL_fam_add T1 T1 XR 0 _ _ x hVal1]
        apply h_liftL_fam_congr T1 T1 XR 0 _ _ x hVal1
        intro a0 i hi i' hi' m
        rw [add_zero] at hi'
        simp only [h_idFam_def, h_compFam_def]
        have ha00 : a0 + 0 = a0 := add_zero a0
        have ham1 : a0 + (-1) = a0 - 1 := by omega
        have hap1m1 : a0 + 1 + (-1) = a0 := by omega
        simp only [ha00, ham1, sub_add_cancel, hap1m1]
        exact hH_htpy a0 i hi i' hi' m
      have h_horiz : diffR T1 XR (Hhat x) + Hhat (diffR T1 XR x) = 0 :=
        h_interchange_neg1 T1 T1 XR H x hVal1 hVal1 hValR hCobH
      rw [h_diff_split T1 XR (Hhat x), h_diff_split T1 XR x, hHhat_add]
      calc
        x - Ghat (Fhat x)
          = (liftL T1 T1 XR 1 (tangleDiffEntry T1) (Hhat x) +
              Hhat (liftL T1 T1 XR 1 (tangleDiffEntry T1) x)) + 0 := by rw [h_vert, add_zero]
        _ = (liftL T1 T1 XR 1 (tangleDiffEntry T1) (Hhat x) +
              Hhat (liftL T1 T1 XR 1 (tangleDiffEntry T1) x)) +
            (diffR T1 XR (Hhat x) + Hhat (diffR T1 XR x)) := by rw [h_horiz]
        _ = (liftL T1 T1 XR 1 (tangleDiffEntry T1) (Hhat x) + diffR T1 XR (Hhat x)) +
            (Hhat (liftL T1 T1 XR 1 (tangleDiffEntry T1) x) + Hhat (diffR T1 XR x)) := by abel

    have hK_htpy_eq : ∀ (hs : ℤ) (y : CpucPairGen → ℚ),
        IsCpucPairChain T2 XR q hs y →
        y - Fhat (Ghat y) =
          cpucPairDiff T2 XR q (Khat y) + Khat (cpucPairDiff T2 XR q y) := by
      intro hs y hy
      have h_id : y = liftL T2 T2 XR 0 idFam y := (h_liftL_id T2 XR hs y hVal2 hValR hy).symm
      have h_fg : Fhat (Ghat y) = liftL T2 T2 XR 0 (compFam T2 T1 T2 0 0 G F) y :=
        h_liftL_comp T2 T1 T2 XR 0 0 G F y hVal2 hVal1 hVal2 hValR hCobF
      have h_dl_k : liftL T2 T2 XR 1 (tangleDiffEntry T2) (Khat y) =
          liftL T2 T2 XR 0 (compFam T2 T2 T2 (-1) 1 K (tangleDiffEntry T2)) y := by
        have hc := h_liftL_comp T2 T2 T2 XR (-1) 1 K (tangleDiffEntry T2) y
          hVal2 hVal2 hVal2 hValR hCobD2
        have hz : (-1 : ℤ) + 1 = 0 := by omega
        rw [hz] at hc
        exact hc
      have h_k_dl : Khat (liftL T2 T2 XR 1 (tangleDiffEntry T2) y) =
          liftL T2 T2 XR 0 (compFam T2 T2 T2 1 (-1) (tangleDiffEntry T2) K) y := by
        have hc := h_liftL_comp T2 T2 T2 XR 1 (-1) (tangleDiffEntry T2) K y
          hVal2 hVal2 hVal2 hValR hCobK
        have hz : (1 : ℤ) + (-1) = 0 := by omega
        rw [hz] at hc
        exact hc
      have h_vert : y - Fhat (Ghat y) =
          liftL T2 T2 XR 1 (tangleDiffEntry T2) (Khat y) +
          Khat (liftL T2 T2 XR 1 (tangleDiffEntry T2) y) := by
        have h_sub : y - Fhat (Ghat y) =
            liftL T2 T2 XR 0 idFam y - liftL T2 T2 XR 0 (compFam T2 T1 T2 0 0 G F) y :=
          congrArg₂ (· - ·) h_id h_fg
        rw [h_sub]
        rw [← h_liftL_fam_sub T2 T2 XR 0 idFam (compFam T2 T1 T2 0 0 G F) y hVal2]
        rw [h_dl_k, h_k_dl, ← h_liftL_fam_add T2 T2 XR 0 _ _ y hVal2]
        apply h_liftL_fam_congr T2 T2 XR 0 _ _ y hVal2
        intro a0 j hj j' hj' m
        rw [add_zero] at hj'
        simp only [h_idFam_def, h_compFam_def]
        have ha00 : a0 + 0 = a0 := add_zero a0
        have ham1 : a0 + (-1) = a0 - 1 := by omega
        have hap1m1 : a0 + 1 + (-1) = a0 := by omega
        simp only [ha00, ham1, sub_add_cancel, hap1m1]
        exact hK_htpy a0 j hj j' hj' m
      have h_horiz : diffR T2 XR (Khat y) + Khat (diffR T2 XR y) = 0 :=
        h_interchange_neg1 T2 T2 XR K y hVal2 hVal2 hValR hCobK
      rw [h_diff_split T2 XR (Khat y), h_diff_split T2 XR y, hKhat_add]
      calc
        y - Fhat (Ghat y)
          = (liftL T2 T2 XR 1 (tangleDiffEntry T2) (Khat y) +
              Khat (liftL T2 T2 XR 1 (tangleDiffEntry T2) y)) + 0 := by rw [h_vert, add_zero]
        _ = (liftL T2 T2 XR 1 (tangleDiffEntry T2) (Khat y) +
              Khat (liftL T2 T2 XR 1 (tangleDiffEntry T2) y)) +
            (diffR T2 XR (Khat y) + Khat (diffR T2 XR y)) := by rw [h_horiz]
        _ = (liftL T2 T2 XR 1 (tangleDiffEntry T2) (Khat y) + diffR T2 XR (Khat y)) +
            (Khat (liftL T2 T2 XR 1 (tangleDiffEntry T2) y) + Khat (diffR T2 XR y)) := by abel

    constructor
    · rintro ⟨x, hx_ch, hx_coc, hx_ncob⟩
      have hFx_ch : IsCpucPairChain T2 XR q h0 (Fhat x) := by
        simpa using h_liftL_chain T1 T2 XR 0 h0 F x hx_ch
      have hFx_coc : cpucPairDiff T2 XR q (Fhat x) = 0 := by
        rw [hF_chain_map x, hx_coc, hFhat_zero]
      refine ⟨Fhat x, hFx_ch, hFx_coc, ?_⟩
      rintro ⟨y', hy'_ch, hy'_eq⟩
      apply hx_ncob
      let u := Ghat y' + Hhat x
      have hGy'_ch : IsCpucPairChain T1 XR q (h0 - 1) (Ghat y') := by
        simpa using h_liftL_chain T2 T1 XR 0 (h0 - 1) G y' hy'_ch
      have hHx_ch : IsCpucPairChain T1 XR q (h0 - 1) (Hhat x) := by
        have hc := h_liftL_chain T1 T1 XR (-1) h0 H x hx_ch
        have hz : h0 + (-1) = h0 - 1 := by omega
        rw [hz] at hc
        exact hc
      refine ⟨u, h_chain_add T1 XR (h0 - 1) _ _ hGy'_ch hHx_ch, ?_⟩
      have hht := hH_htpy_eq h0 x hx_ch
      rw [hx_coc, hHhat_zero, add_zero] at hht
      dsimp only [u]
      rw [h_pairDiff_add T1 XR (Ghat y') (Hhat x), hG_chain_map y', hy'_eq, ← hht]
      abel
    · intro hEx1 w hw_ch hw_coc
      have hGw_ch : IsCpucPairChain T1 XR q h0 (Ghat w) := by
        simpa using h_liftL_chain T2 T1 XR 0 h0 G w hw_ch
      have hGw_coc : cpucPairDiff T1 XR q (Ghat w) = 0 := by
        rw [hG_chain_map w, hw_coc, hGhat_zero]
      obtain ⟨u, hu_ch, hu_eq⟩ := hEx1 (Ghat w) hGw_ch hGw_coc
      let u' := Fhat u + Khat w
      have hFu_ch : IsCpucPairChain T2 XR q (h0 - 1) (Fhat u) := by
        simpa using h_liftL_chain T1 T2 XR 0 (h0 - 1) F u hu_ch
      have hKw_ch : IsCpucPairChain T2 XR q (h0 - 1) (Khat w) := by
        have hc := h_liftL_chain T2 T2 XR (-1) h0 K w hw_ch
        have hz : h0 + (-1) = h0 - 1 := by omega
        rw [hz] at hc
        exact hc
      refine ⟨u', h_chain_add T2 XR (h0 - 1) _ _ hFu_ch hKw_ch, ?_⟩
      have hht := hK_htpy_eq h0 w hw_ch
      rw [hw_coc, hKhat_zero, add_zero] at hht
      dsimp only [u']
      rw [h_pairDiff_add T2 XR (Fhat u) (Khat w), hF_chain_map u, hu_eq, ← hht]
      abel

  
  have hStepA := h_left_transfer XL1 XL2 XR1 iMid hEqL hEqR.1
  have hStepB := h_swap_transfer XL2 XR1 iMid hEqL.2.1 hEqR.1
  have hStepC := h_left_transfer XR1 XR2 XL2 iMid hEqR hEqL.2.1
  have hStepD := h_swap_transfer XR2 XL2 iMid hEqR.2.1 hEqL.2.1
  exact ⟨fun hCoh => hStepD.1 (hStepC.1 (hStepB.1 (hStepA.1 hCoh))),
         fun hEx => hStepD.2 (hStepC.2 (hStepB.2 (hStepA.2 hEx)))⟩

