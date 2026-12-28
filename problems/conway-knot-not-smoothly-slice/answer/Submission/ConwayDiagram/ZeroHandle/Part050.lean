import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08
import Submission.ConwayDiagram.ZeroHandle.Part034
import Submission.ConwayDiagram.ZeroHandle.Part049

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_kst_sec_tris_and_bdry_faces_spec : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      IsFC1CombMan3 M →
      (∀ v : Fin M.n, u v ≠ c) →
      (∀ t ∈ M.tets,
        (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
        (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      let M_cut := kstCutMan M u c
      let π_cut := kstIotaCarr M u c
      let E := (kstCutEdges M u c).length
      let sec := pfgsSecTris M u c
      IsFC1CombMan3 M_cut →
      Set.InjOn π_cut M_cut.carrier →
      π_cut '' M_cut.bdryCarrier =
        {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} →
      (∀ z : Fin M_cut.n, kstIsCut M u c z = true →
        ∃ f : Finset (Fin M_cut.n), M_cut.isBdryFace f ∧ z ∈ f) →
      (∀ tp ∈ sec, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) ∧
      (sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).Nodup ∧
      (∀ e : Fin E, ∃ tp ∈ sec, e ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))) ∧
      (∀ s₂ ∈ surf2Edges E (sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))),
        (sec.filter (fun tp =>
          decide (s₂ ⊆ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))))).length = 2) ∧
      (∀ tp₁ ∈ sec, ∀ tp₂ ∈ sec, tp₁ ≠ tp₂ → ∀ x y : Fin E,
        ¬ (pbtcTriHasDirEdge (if tp₁.2 then (tp₁.1.1, tp₁.1.2.2, tp₁.1.2.1) else tp₁.1) x y = true ∧
           pbtcTriHasDirEdge (if tp₂.2 then (tp₂.1.1, tp₂.1.2.2, tp₂.1.2.1) else tp₂.1) x y = true)) ∧
      (∀ e : Fin E,
        let trisE := sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))
        let lkEdges := (trisE.filter (fun f => decide (e ∈ f))).map (fun f => f \ {e})
        let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2) ∧
      (∀ f : Finset (Fin M_cut.n),
        M_cut.isBdryFace f →
          (∀ z ∈ f, kstIsCut M u c z = true) ∨
          ((∀ z ∈ f, kstIsCut M u c z = false) ∧
           ∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ (∀ v ∈ f_M, c < u v) ∧
             π_cut '' zhSimplexCarrier M_cut.n f = zhSimplexCarrier M.n f_M)) ∧
      (∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → (∀ v ∈ f_M, c < u v) →
        ∃ f : Finset (Fin M_cut.n),
          M_cut.isBdryFace f ∧ (∀ z ∈ f, kstIsCut M u c z = false) ∧
          π_cut '' zhSimplexCarrier M_cut.n f = zhSimplexCarrier M.n f_M) ∧
      (∀ f : Finset (Fin M_cut.n),
        (M_cut.isBdryFace f ∧ ∀ z ∈ f, kstIsCut M u c z = true) ↔
          ∃ tp ∈ sec,
            let z₀ : Fin M_cut.n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
            let z₁ : Fin M_cut.n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
            let z₂ : Fin M_cut.n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
            f = ({z₀, z₁, z₂} : Finset (Fin M_cut.n)) ∧
            ∃! t' : Fin M_cut.n × Fin M_cut.n × Fin M_cut.n × Fin M_cut.n,
              t' ∈ M_cut.tets ∧ f ⊆ zhTetFinset t' ∧
              (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
               else zhTetHasOrientedFace t' z₀ z₁ z₂ = true)) :=
by
  
  
  
  
  have hCard2Le : ∀ {α : Type} [DecidableEq α] (x y : α), ({x, y} : Finset α).card ≤ 2 := by
    intro α _ x y
    exact le_trans (Finset.card_insert_le x {y}) (by simp)
  have hCard3Le : ∀ {α : Type} [DecidableEq α] (x y z : α), ({x, y, z} : Finset α).card ≤ 3 := by
    intro α _ x y z
    exact le_trans (Finset.card_insert_le x {y, z}) (Nat.succ_le_succ (hCard2Le y z))
  have hCard3Iff : ∀ {α : Type} [DecidableEq α] (a b d : α),
      ({a, b, d} : Finset α).card = 3 ↔ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
    intro α _ a b d
    constructor
    · intro hc
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
      · have : ({a, a, d} : Finset α) = {a, d} := by ext; simp
        rw [this] at hc; linarith [hCard2Le a d]
      · have : ({a, b, a} : Finset α) = {a, b} := by ext; simp; tauto
        rw [this] at hc; linarith [hCard2Le a b]
      · have : ({a, b, b} : Finset α) = {a, b} := by ext; simp
        rw [this] at hc; linarith [hCard2Le a b]
    · rintro ⟨hab, had, hbd⟩
      rw [Finset.card_insert_of_notMem (by simp [hab, had]),
          Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
  have hCard4Iff : ∀ {α : Type} [DecidableEq α] (a b d e : α),
      ({a, b, d, e} : Finset α).card = 4 ↔
        a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e := by
    intro α _ a b d e
    constructor
    · intro hc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
      · have : ({a, a, d, e} : Finset α) = {a, d, e} := by ext; simp
        rw [this] at hc; linarith [hCard3Le a d e]
      · have : ({a, b, a, e} : Finset α) = {a, b, e} := by ext; simp; tauto
        rw [this] at hc; linarith [hCard3Le a b e]
      · have : ({a, b, d, a} : Finset α) = {a, b, d} := by ext; simp; tauto
        rw [this] at hc; linarith [hCard3Le a b d]
      · have : ({a, b, b, e} : Finset α) = {a, b, e} := by ext; simp
        rw [this] at hc; linarith [hCard3Le a b e]
      · have : ({a, b, d, b} : Finset α) = {a, b, d} := by ext; simp; tauto
        rw [this] at hc; linarith [hCard3Le a b d]
      · have : ({a, b, d, d} : Finset α) = {a, b, d} := by ext; simp
        rw [this] at hc; linarith [hCard3Le a b d]
    · rintro ⟨hab, had, hae, hbd, hbe, hde⟩
      rw [Finset.card_insert_of_notMem (by simp [hab, had, hae]),
          Finset.card_insert_of_notMem (by simp [hbd, hbe]),
          Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
  have hNodupMapInj : ∀ {α β : Type} (l : List α) (g : α → β),
      (l.map g).Nodup → ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y := by
    intro α β l g
    induction l with
    | nil => intro _ x hx; cases hx
    | cons a as ih =>
      intro hnd x hx y hy hEq
      rcases List.nodup_cons.mp hnd with ⟨ha_not, has_nd⟩
      rcases List.mem_cons.mp hx with rfl | hx' <;>
        rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact False.elim (ha_not (List.mem_map.mpr ⟨y, hy', hEq.symm⟩))
      · exact False.elim (ha_not (List.mem_map.mpr ⟨x, hx', hEq⟩))
      · exact ih has_nd x hx' y hy' hEq
  have hLen1Eq : ∀ {α : Type} (l : List α), l.length = 1 → ∀ x ∈ l, ∀ y ∈ l, x = y := by
    intro α l hlen x hx y hy
    rcases l with _ | ⟨a, _ | ⟨b, tl⟩⟩ <;> simp at hlen
    simp at hx hy
    exact hx.trans hy.symm
  have hNodupLen2Other : ∀ {α : Type} (l : List α),
      l.Nodup → l.length = 2 → ∀ x ∈ l, ∃ y ∈ l, y ≠ x := by
    intro α l hnd hlen x hx
    rcases l with _ | ⟨a, _ | ⟨b, _ | tl⟩⟩ <;> simp at hlen
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    simp at hx
    rcases hx with rfl | rfl
    · exact ⟨b, by simp, hab.symm⟩
    · exact ⟨a, by simp, hab⟩
  have hNodupLen2Cases : ∀ {α : Type} (l : List α),
      l.Nodup → l.length = 2 → ∀ x₁ ∈ l, ∀ x₂ ∈ l, x₁ ≠ x₂ → ∀ z ∈ l, z = x₁ ∨ z = x₂ := by
    intro α l _ hlen x₁ hx₁ x₂ hx₂ hne z hz
    rcases l with _ | ⟨a, _ | ⟨b, _ | tl⟩⟩ <;> simp at hlen
    simp at hx₁ hx₂ hz
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hz with rfl | rfl
    · exact False.elim (hne rfl)
    · exact False.elim (hne rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact False.elim (hne rfl)
    · exact False.elim (hne rfl)
  have hFlatMapSingle : ∀ {α β : Type} (l : List α), l.Nodup → ∀ x₀ ∈ l,
      ∀ (g : α → List β) (y₀ : β),
      g x₀ = [y₀] → (∀ x ∈ l, x ≠ x₀ → g x = []) → l.flatMap g = [y₀] := by
    intro α β l
    induction l with
    | nil => intro _ x₀ hx₀; cases hx₀
    | cons a as ih =>
      intro hl x₀ hx₀ g y₀ hg₀ hrest
      rcases List.nodup_cons.mp hl with ⟨ha_not, has_nd⟩
      rcases List.mem_cons.mp hx₀ with rfl | hx_as
      · simp only [List.flatMap_cons, hg₀]
        have hnil : as.flatMap g = [] := List.flatMap_eq_nil_iff.mpr (fun x hx =>
          hrest x (by simp [hx]) (fun h => ha_not (h ▸ hx)))
        rw [hnil]; rfl
      · have ha0 : g a = [] := hrest a (by simp) (fun h => ha_not (h ▸ hx_as))
        simp only [List.flatMap_cons, ha0, List.nil_append]
        exact ih has_nd x₀ hx_as g y₀ hg₀ (fun x hx => hrest x (by simp [hx]))
  have hFilterMapLen : ∀ {α β : Type} (l : List α) (φ : α → β) (p₁ : α → Bool) (p₂ : β → Bool),
      (∀ x ∈ l, p₁ x = p₂ (φ x)) →
      (l.filter p₁).length = ((l.map φ).filter p₂).length := by
    intro α β l φ p₁ p₂ hEq
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.filter_cons, hEq hd (by simp)]
      cases p₂ (φ hd) <;> simp [ih (fun x hx => hEq x (by simp [hx]))]
  have hPairwiseGetLt : ∀ {α : Type} (R : α → α → Prop) (l : List α),
      (∀ x, ¬ R x x) → (∀ x y, R x y → ¬ R y x) →
      List.Pairwise R l →
      ∀ (i j : Fin l.length), R (l[i.val]'i.isLt) (l[j.val]'j.isLt) → i < j := by
    intro α R l hIrr hAsym
    induction l with
    | nil => intro _ i; exact i.elim0
    | cons hd tl ih =>
      intro hpw ⟨iv, hi⟩ ⟨jv, hj⟩ hR
      rcases List.pairwise_cons.mp hpw with ⟨hhd, htl⟩
      cases iv with
      | zero =>
        cases jv with
        | zero =>
          simp at hR
          exact False.elim (hIrr _ hR)
        | succ j' => exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j')
      | succ i' =>
        have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
        cases jv with
        | zero =>
          simp at hR
          exact False.elim (hAsym _ _ hR (hhd _ (List.getElem_mem hi')))
        | succ j' =>
          have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
          simp at hR
          have hlt : (⟨i', hi'⟩ : Fin tl.length) < ⟨j', hj'⟩ := ih htl ⟨i', hi'⟩ ⟨j', hj'⟩ hR
          exact Fin.mk_lt_mk.mpr (Nat.succ_lt_succ (Fin.mk_lt_mk.mp hlt))
  have hListLenSum4 : ∀ {α : Type} (l₁ l₂ : List α), l₁.length + l₂.length = 4 →
      (∃ b₀ b₁ b₂ b₃, l₁ = [] ∧ l₂ = [b₀, b₁, b₂, b₃]) ∨
      (∃ a₀ b₀ b₁ b₂, l₁ = [a₀] ∧ l₂ = [b₀, b₁, b₂]) ∨
      (∃ a₀ a₁ b₀ b₁, l₁ = [a₀, a₁] ∧ l₂ = [b₀, b₁]) ∨
      (∃ a₀ a₁ a₂ b₀, l₁ = [a₀, a₁, a₂] ∧ l₂ = [b₀]) ∨
      (∃ a₀ a₁ a₂ a₃, l₁ = [a₀, a₁, a₂, a₃] ∧ l₂ = []) := by
    intro α l₁ l₂
    rcases l₁ with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
      rcases l₂ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩⟩ <;>
      intro h <;> simp only [List.length_cons, List.length_nil] at h <;> try omega
    · exact Or.inl ⟨b₀, b₁, b₂, b₃, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a₀, b₀, b₁, b₂, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a₀, a₁, b₀, b₁, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, a₁, a₂, b₀, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a₀, a₁, a₂, a₃, rfl, rfl⟩)))
  have hKstFindFin : ∀ {α : Type} [DecidableEq α] (l : List α), l.Nodup →
      (∀ (x : α) (i : Fin l.length), kstFindFin l x = some i ↔ l[i.val]'i.isLt = x) ∧
      (∀ x : α, x ∈ l ↔ ∃ i : Fin l.length, kstFindFin l x = some i) := by
    intro α _ l hl
    have hSome : ∀ (x : α) (i : Fin l.length), kstFindFin l x = some i ↔ l[i.val]'i.isLt = x := by
      intro x i
      constructor
      · intro hfind
        have hp := @List.find?_some (Fin l.length)
          (fun k => l[k.val]'k.isLt == x) i (List.finRange l.length) hfind
        exact beq_iff_eq.mp hp
      · intro hget
        cases hopt : kstFindFin l x with
        | none =>
          exfalso
          dsimp [kstFindFin] at hopt
          have hnone := List.find?_eq_none.mp hopt i (List.mem_finRange i)
          exact hnone (beq_iff_eq.mpr hget)
        | some j =>
          have hp := @List.find?_some (Fin l.length)
            (fun k => l[k.val]'k.isLt == x) j (List.finRange l.length) hopt
          have hj : l[j.val]'j.isLt = x := beq_iff_eq.mp hp
          have hij : j.val = i.val := (hl.getElem_inj_iff).mp (hj.trans hget.symm)
          exact congrArg some (Fin.ext hij)
    refine ⟨hSome, fun x => ⟨fun hx => ?_, fun ⟨i, hi⟩ => ?_⟩⟩
    · rcases List.mem_iff_getElem.mp hx with ⟨k, hk, hget⟩
      exact ⟨⟨k, hk⟩, (hSome x ⟨k, hk⟩).mpr hget⟩
    · rw [← (hSome x i).mp hi]
      exact List.getElem_mem _
  have hOrientFixFinset : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro N tet posPar
    cases posPar
    · ext x; simp only [kstOrientFix, Bool.false_eq_true, ↓reduceIte, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp,
             fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
    · simp [kstOrientFix]
  have hOrientFix012 : ∀ {N : ℕ} (z₀ z₁ z₂ w : Fin N) (p : Bool),
      (if p then zhTetHasOrientedFace (kstOrientFix (z₀, z₁, z₂, w) p) z₀ z₂ z₁ = true
       else zhTetHasOrientedFace (kstOrientFix (z₀, z₁, z₂, w) p) z₀ z₁ z₂ = true) := by
    intro N z₀ z₁ z₂ w p
    cases p <;> simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
  have hOrientFix013 : ∀ {N : ℕ} (z₀ z₁ z₂ w : Fin N) (p : Bool),
      (if (!p) then zhTetHasOrientedFace (kstOrientFix (z₀, z₁, w, z₂) p) z₀ z₂ z₁ = true
       else zhTetHasOrientedFace (kstOrientFix (z₀, z₁, w, z₂) p) z₀ z₁ z₂ = true) := by
    intro N z₀ z₁ z₂ w p
    cases p <;> simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
  have hEvenCycleRot : ∀ {α : Type} [DecidableEq α] (x y z a b d : α),
      zhEvenCycle3 x y z a b d = zhEvenCycle3 x y z b d a := by
    intro α _ x y z a b d
    rw [Bool.eq_iff_iff]
    simp only [zhEvenCycle3, decide_eq_true_eq]
    constructor <;>
      (rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp)
  have hFaceRot : ∀ {N : ℕ} (t : Fin N × Fin N × Fin N × Fin N) (a b d : Fin N),
      zhTetHasOrientedFace t a b d = zhTetHasOrientedFace t b d a := by
    intro N ⟨v₀, v₁, v₂, v₃⟩ a b d
    simp only [zhTetHasOrientedFace]
    rw [hEvenCycleRot v₁ v₂ v₃ a b d, hEvenCycleRot v₀ v₃ v₂ a b d,
        hEvenCycleRot v₀ v₁ v₃ a b d, hEvenCycleRot v₀ v₂ v₁ a b d]
  have hSumSingle : ∀ {n : ℕ} (v : Fin n), ∑ i : Fin n, (Pi.single v (1 : ℝ)) i = 1 := by
    intro n v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; exact Pi.single_eq_of_ne hne 1
    · intro hm; exact False.elim (hm (Finset.mem_univ v))
  have hComb3Mem : ∀ {n : ℕ} (x₀ x₁ x₂ : Fin n) (r₀ r₁ r₂ : ℝ),
      0 ≤ r₀ → 0 ≤ r₁ → 0 ≤ r₂ → r₀ + r₁ + r₂ = 1 →
      (r₀ • Pi.single x₀ (1 : ℝ) + r₁ • Pi.single x₁ 1 + r₂ • Pi.single x₂ 1) ∈
        zhSimplexCarrier n {x₀, x₁, x₂} := by
    intro n x₀ x₁ x₂ r₀ r₁ r₂ hr₀ hr₁ hr₂ hsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have p0 : 0 ≤ (Pi.single x₀ (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = x₀ <;> simp [h]
      have p1 : 0 ≤ (Pi.single x₁ (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = x₁ <;> simp [h]
      have p2 : 0 ≤ (Pi.single x₂ (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = x₂ <;> simp [h]
      exact add_nonneg (add_nonneg (mul_nonneg hr₀ p0) (mul_nonneg hr₁ p1)) (mul_nonneg hr₂ p2)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle, mul_one]
      exact hsum
    · intro i hi_not
      have h0 : i ≠ x₀ := fun h => hi_not (by simp [h])
      have h1 : i ≠ x₁ := fun h => hi_not (by simp [h])
      have h2 : i ≠ x₂ := fun h => hi_not (by simp [h])
      simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  have hSimplexExpand : ∀ {n : ℕ} (s : Finset (Fin n)) (w : Fin n → ℝ),
      w ∈ zhSimplexCarrier n s →
      (∑ i ∈ s, w i = 1) ∧ w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
    intro n s w ⟨_, hw_sum, hw_supp⟩
    refine ⟨?_, ?_⟩
    · rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) (fun i _ his => hw_supp i his)
    · ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hjs : j ∈ s
      · simp [hjs]
      · simp [hjs, hw_supp j hjs]
  have hSimplexImage3 : ∀ {n₁ n₂ : ℕ} (L : (Fin n₁ → ℝ) →ₗ[ℝ] (Fin n₂ → ℝ))
      (z₀ z₁ z₂ : Fin n₁) (b₀ b₁ b₂ : Fin n₂),
      z₀ ≠ z₁ → z₀ ≠ z₂ → z₁ ≠ z₂ →
      b₀ ≠ b₁ → b₀ ≠ b₂ → b₁ ≠ b₂ →
      L (Pi.single z₀ 1) = Pi.single b₀ 1 →
      L (Pi.single z₁ 1) = Pi.single b₁ 1 →
      L (Pi.single z₂ 1) = Pi.single b₂ 1 →
      L '' zhSimplexCarrier n₁ {z₀, z₁, z₂} = zhSimplexCarrier n₂ {b₀, b₁, b₂} := by
    intro n₁ n₂ L z₀ z₁ z₂ b₀ b₁ b₂ hz01 hz02 hz12 hb01 hb02 hb12 hL0 hL1 hL2
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hSimplexExpand {z₀, z₁, z₂} w hw with ⟨hw_sum, hw_eq⟩
      rw [Finset.sum_insert (by simp [hz01, hz02]),
          Finset.sum_insert (by simp [hz12]), Finset.sum_singleton] at hw_sum
      rw [Finset.sum_insert (by simp [hz01, hz02]),
          Finset.sum_insert (by simp [hz12]), Finset.sum_singleton, ← add_assoc] at hw_eq
      have hLw : L w =
          w z₀ • Pi.single b₀ (1 : ℝ) + w z₁ • Pi.single b₁ 1 + w z₂ • Pi.single b₂ 1 := by
        conv_lhs => rw [hw_eq]
        rw [map_add, map_add, map_smul, map_smul, map_smul, hL0, hL1, hL2]
      rw [hLw]
      exact hComb3Mem b₀ b₁ b₂ (w z₀) (w z₁) (w z₂) (hw.1 z₀) (hw.1 z₁) (hw.1 z₂)
        (by linarith)
    · intro hy
      rcases hSimplexExpand {b₀, b₁, b₂} y hy with ⟨hy_sum, hy_eq⟩
      rw [Finset.sum_insert (by simp [hb01, hb02]),
          Finset.sum_insert (by simp [hb12]), Finset.sum_singleton] at hy_sum
      rw [Finset.sum_insert (by simp [hb01, hb02]),
          Finset.sum_insert (by simp [hb12]), Finset.sum_singleton, ← add_assoc] at hy_eq
      let w : Fin n₁ → ℝ :=
        y b₀ • Pi.single z₀ (1 : ℝ) + y b₁ • Pi.single z₁ 1 + y b₂ • Pi.single z₂ 1
      refine ⟨w, hComb3Mem z₀ z₁ z₂ (y b₀) (y b₁) (y b₂) (hy.1 b₀) (hy.1 b₁) (hy.1 b₂)
        (by linarith), ?_⟩
      dsimp only [w]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hL0, hL1, hL2, ← hy_eq]
  have hLinEval_single : ∀ {n : ℕ} (u : Fin n → ℝ) (v : Fin n),
      pecsLinEval u (Pi.single v 1) = u v := by
    intro n u v
    unfold pecsLinEval
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))
  have hLinEval_add : ∀ {n : ℕ} (u w₁ w₂ : Fin n → ℝ),
      pecsLinEval u (w₁ + w₂) = pecsLinEval u w₁ + pecsLinEval u w₂ := by
    intro n u w₁ w₂
    unfold pecsLinEval
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hLinEval_smul : ∀ {n : ℕ} (u : Fin n → ℝ) (r : ℝ) (w : Fin n → ℝ),
      pecsLinEval u (r • w) = r * pecsLinEval u w := by
    intro n u r w
    unfold pecsLinEval
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have hLinEval_sum : ∀ {n : ℕ} {α : Type} [DecidableEq α] (u : Fin n → ℝ)
      (s : Finset α) (g : α → (Fin n → ℝ)),
      pecsLinEval u (∑ a ∈ s, g a) = ∑ a ∈ s, pecsLinEval u (g a) := by
    intro n α _ u s g
    refine Finset.induction_on s ?_ ?_
    · unfold pecsLinEval; simp
    · intro a s' ha ih
      rw [Finset.sum_insert ha, hLinEval_add, ih, Finset.sum_insert ha]

  
  
  
  have hPillarS3 :
      ∀ (K : ZHCombMan3) (E : ℕ) (hLE : E ≤ K.n)
        (sec : List ((Fin E × Fin E × Fin E) × Bool)),
        IsFC1CombMan3 K →
        (∀ z : Fin K.n, decide (z.val < E) = true →
          ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ z ∈ f) →
        (∀ f : Finset (Fin K.n), K.isBdryFace f →
          (∀ z ∈ f, decide (z.val < E) = true) ∨ (∀ z ∈ f, decide (z.val < E) = false)) →
        (∀ tp ∈ sec, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) →
        (sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).Nodup →
        (∀ f : Finset (Fin K.n),
          (K.isBdryFace f ∧ ∀ z ∈ f, decide (z.val < E) = true) ↔
            ∃ tp ∈ sec,
              let z₀ : Fin K.n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt hLE⟩
              let z₁ : Fin K.n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt hLE⟩
              let z₂ : Fin K.n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt hLE⟩
              f = ({z₀, z₁, z₂} : Finset (Fin K.n))) →
        (∀ e : Fin E, ∃ tp ∈ sec, e ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))) ∧
        (∀ s₂ ∈ surf2Edges E (sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))),
          (sec.filter (fun tp =>
            decide (s₂ ⊆ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))))).length = 2) ∧
        (∀ e : Fin E,
          let trisE := sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))
          let lkEdges := (trisE.filter (fun f => decide (e ∈ f))).map (fun f => f \ {e})
          let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2) := by
    intro K E hLE sec hFC1 hCutIsBdry hPureOrUncut hSort hNodupTris hPureIff
    let ι : Fin E → Fin K.n := fun e => ⟨e.val, Nat.lt_of_lt_of_le e.isLt hLE⟩
    let triSet : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin E) :=
      fun tp => {tp.1.1, tp.1.2.1, tp.1.2.2}
    have hInj_ι : Function.Injective ι := fun e₁ e₂ h => Fin.ext (Fin.mk.inj h)
    have hImageInj : Function.Injective (fun s : Finset (Fin E) => s.image ι) := by
      intro s₁ s₂ hEq
      dsimp only at hEq
      ext a
      have hiff : ι a ∈ s₁.image ι ↔ ι a ∈ s₂.image ι := by rw [hEq]
      simpa only [Finset.mem_image, hInj_ι.eq_iff, exists_eq_right] using hiff
    have hTriImage : ∀ tp : (Fin E × Fin E × Fin E) × Bool,
        (triSet tp).image ι = {ι tp.1.1, ι tp.1.2.1, ι tp.1.2.2} := by
      intro tp; simp [triSet]
    have hTriCard3 : ∀ F ∈ sec.map triSet, F.card = 3 := by
      intro F hF
      rcases List.mem_map.mp hF with ⟨tp, htp, rfl⟩
      rcases hSort tp htp with ⟨h01, h12⟩
      exact (hCard3Iff _ _ _).mpr
        ⟨Fin.ne_of_lt h01, Fin.ne_of_lt (lt_trans h01 h12), Fin.ne_of_lt h12⟩
    have hPureOfMem : ∀ f : Finset (Fin K.n), K.isBdryFace f →
        ∀ e : Fin E, ι e ∈ f → ∀ z ∈ f, decide (z.val < E) = true := by
      intro f hf e he_f
      rcases hPureOrUncut f hf with hall | hnone
      · exact hall
      · exfalso
        have h1 : decide ((ι e).val < E) = true := decide_eq_true e.isLt
        have h2 : decide ((ι e).val < E) = false := hnone (ι e) he_f
        exact Bool.noConfusion (h1.symm.trans h2)
    have hG3 : ∀ e : Fin E, ∃ tp ∈ sec, e ∈ triSet tp := by
      intro e
      obtain ⟨f, hf, he_f⟩ := hCutIsBdry (ι e) (decide_eq_true e.isLt)
      obtain ⟨tp, htp, hf_eq⟩ := (hPureIff f).mp ⟨hf, hPureOfMem f hf e he_f⟩
      change f = {ι tp.1.1, ι tp.1.2.1, ι tp.1.2.2} at hf_eq
      rw [← hTriImage tp] at hf_eq
      rw [hf_eq, Finset.mem_image] at he_f
      rcases he_f with ⟨e', he', heq⟩
      exact ⟨tp, htp, hInj_ι heq ▸ he'⟩
    have hG6 : ∀ e : Fin E,
        let trisE := sec.map triSet
        let lkEdges := (trisE.filter (fun f => decide (e ∈ f))).map (fun f => f \ {e})
        let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2 := by
      intro e trisE lkEdges lkVerts
      let z_e : Fin K.n := ι e
      let D_e : List (Finset (Fin K.n)) :=
        (K.tets.filter (fun t => decide (z_e ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {z_e})
      have hz_bdry : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ z_e ∈ f :=
        hCutIsBdry z_e (decide_eq_true e.isLt)
      obtain ⟨hDisk, hBdryE_iff, _⟩ := (hFC1.2.2.2.2.2.2 z_e).2 hz_bdry
      have hLe_nd : (trisE.filter (fun f => decide (e ∈ f))).Nodup := hNodupTris.filter _
      have hLkEdges_nd : lkEdges.Nodup := by
        refine List.Nodup.map_on (fun F₁ hF₁ F₂ hF₂ hEq => ?_) hLe_nd
        have he₁ : e ∈ F₁ := of_decide_eq_true (List.mem_filter.mp hF₁).2
        have he₂ : e ∈ F₂ := of_decide_eq_true (List.mem_filter.mp hF₂).2
        rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
        rw [← Finset.insert_erase he₁, ← Finset.insert_erase he₂, hEq]
      have hLkCard2 : ∀ s ∈ lkEdges, s.card = 2 ∧ e ∉ s := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨F, hF_filt, rfl⟩
        rcases List.mem_filter.mp hF_filt with ⟨hF_mem, he_dec⟩
        have he_F : e ∈ F := of_decide_eq_true he_dec
        rw [Finset.sdiff_singleton_eq_erase]
        refine ⟨?_, by simp⟩
        have hc := Finset.card_erase_add_one he_F
        rw [hTriCard3 F hF_mem] at hc
        omega
      have hFwdBdryE : ∀ s ∈ lkEdges, s.image ι ∈ surf2BdryEdges K.n D_e := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨F, hF_filt, rfl⟩
        rcases List.mem_filter.mp hF_filt with ⟨hF_mem, he_dec⟩
        have he_F : e ∈ F := of_decide_eq_true he_dec
        rcases List.mem_map.mp hF_mem with ⟨tp, htp, rfl⟩
        have hs_c2 := hLkCard2 (triSet tp \ {e}) hs
        rw [hBdryE_iff]
        refine ⟨by rw [Finset.card_image_of_injective _ hInj_ι]; exact hs_c2.1, ?_, ?_⟩
        · intro hz_in
          rcases Finset.mem_image.mp hz_in with ⟨a, ha, ha_eq⟩
          exact hs_c2.2 (hInj_ι ha_eq ▸ ha)
        · have hInsEq : insert z_e ((triSet tp \ {e}).image ι) = (triSet tp).image ι := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.image_erase hInj_ι,
                Finset.insert_erase (Finset.mem_image_of_mem ι he_F)]
          rw [hInsEq, hTriImage tp]
          exact ((hPureIff _).mpr ⟨tp, htp, rfl⟩).1
      have hRevBdryE : ∀ s_K ∈ surf2BdryEdges K.n D_e, ∃ s ∈ lkEdges, s.image ι = s_K := by
        intro s_K hs_K
        rcases (hBdryE_iff s_K).mp hs_K with ⟨_, hze_not, hf_bdry⟩
        have hall : ∀ z ∈ insert z_e s_K, decide (z.val < E) = true :=
          hPureOfMem (insert z_e s_K) hf_bdry e (Finset.mem_insert_self z_e s_K)
        obtain ⟨tp, htp, hf_eq⟩ := (hPureIff (insert z_e s_K)).mp ⟨hf_bdry, hall⟩
        change insert z_e s_K = {ι tp.1.1, ι tp.1.2.1, ι tp.1.2.2} at hf_eq
        rw [← hTriImage tp] at hf_eq
        have he_tp : e ∈ triSet tp := by
          have hz_mem : ι e ∈ (triSet tp).image ι := hf_eq ▸ Finset.mem_insert_self z_e s_K
          rcases Finset.mem_image.mp hz_mem with ⟨a, ha, ha_eq⟩
          exact hInj_ι ha_eq ▸ ha
        have hs_mem : triSet tp \ {e} ∈ lkEdges :=
          List.mem_map.mpr ⟨triSet tp,
            List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tp, htp, rfl⟩, decide_eq_true he_tp⟩, rfl⟩
        refine ⟨triSet tp \ {e}, hs_mem, ?_⟩
        rw [Finset.sdiff_singleton_eq_erase, Finset.image_erase hInj_ι, ← hf_eq]
        exact Finset.erase_insert hze_not
      have hBdryNe : (surf2BdryEdges K.n D_e).Nonempty := hDisk.2.2.2.2.2.2.1
      have hBdryConn := hDisk.2.2.2.2.2.2.2.1
      have hConn : IsSimpleGraphConn lkVerts lkEdges := by
        refine ⟨?_, ?_⟩
        · obtain ⟨s_K, hs_K⟩ := hBdryNe
          obtain ⟨s, hs, _⟩ := hRevBdryE s_K hs_K
          obtain ⟨q₀, _, _, hq₀_eq⟩ := Finset.card_eq_two.mp (hLkCard2 s hs).1
          exact ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, s, hs, by simp [hq₀_eq]⟩⟩
        · intro q₁ hq₁ q₂ hq₂
          rcases (Finset.mem_filter.mp hq₁).2 with ⟨s₁, hs₁, hq₁_s⟩
          rcases (Finset.mem_filter.mp hq₂).2 with ⟨s₂, hs₂, hq₂_s⟩
          have hw_K := hBdryConn (ι q₁) ⟨s₁.image ι, hFwdBdryE s₁ hs₁, Finset.mem_image_of_mem ι hq₁_s⟩
            (ι q₂) ⟨s₂.image ι, hFwdBdryE s₂ hs₂, Finset.mem_image_of_mem ι hq₂_s⟩
          have hPullWalk : ∀ {u_K v_K : Fin K.n},
              Relation.ReflTransGen
                (fun a b => ∃ s_K ∈ surf2BdryEdges K.n D_e, a ∈ s_K ∧ b ∈ s_K) u_K v_K →
              ∀ a₀ b₀ : Fin E, ι a₀ = u_K → ι b₀ = v_K →
                Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) a₀ b₀ := by
            intro u_K v_K hW
            induction hW with
            | refl =>
              intro a₀ b₀ ha hb
              exact hInj_ι (ha.trans hb.symm) ▸ Relation.ReflTransGen.refl
            | tail _ hStep ih =>
              intro a₀ b₀ ha hb
              rcases hStep with ⟨s_K, hs_K, hmid_in, hv_in⟩
              obtain ⟨s, hs, rfl⟩ := hRevBdryE s_K hs_K
              rcases Finset.mem_image.mp hmid_in with ⟨m₀, hm₀_s, hm₀_eq⟩
              rcases Finset.mem_image.mp (hb ▸ hv_in) with ⟨b', hb'_s, hb'_eq⟩
              have hb₀_s : b₀ ∈ s := hInj_ι hb'_eq ▸ hb'_s
              exact Relation.ReflTransGen.tail (ih a₀ m₀ ha hm₀_eq) ⟨s, hs, hm₀_s, hb₀_s⟩
          exact hPullWalk hw_K q₁ q₂ rfl rfl
      refine ⟨hConn, fun q hq => ?_⟩
      let v_q : Fin K.n := ι q
      rcases (Finset.mem_filter.mp hq).2 with ⟨s₀, hs₀, hq_s₀⟩
      have hs₀_bdry : s₀.image ι ∈ surf2BdryEdges K.n D_e := hFwdBdryE s₀ hs₀
      have hvq_s₀ : v_q ∈ s₀.image ι := Finset.mem_image_of_mem ι hq_s₀
      have hs₀_edge : s₀.image ι ∈ surf2Edges K.n D_e :=
        (Finset.mem_filter.mp hs₀_bdry).1
      rcases (Finset.mem_filter.mp hs₀_edge).2.2 with ⟨f_D, hf_D, hs₀_sub⟩
      have hvq_vert : v_q ∈ surf2Verts K.n D_e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v_q, f_D, hf_D, hs₀_sub hvq_s₀⟩
      have hU₁_card := ((hDisk.2.2.2.2.1 v_q hvq_vert).2.1 ⟨s₀.image ι, hs₀_bdry, hvq_s₀⟩).1
      let lkE_D := (D_e.filter (fun f => decide (v_q ∈ f))).map (fun f => f \ {v_q})
      let lkV_D := Finset.univ.filter (fun u => ∃ S ∈ lkE_D, u ∈ S)
      let U₁ := lkV_D.filter (fun u => (lkE_D.filter (fun S => decide (u ∈ S))).length = 1)
      change U₁.card = 2 at hU₁_card
      have hDegEqMult : ∀ u : Fin K.n, u ≠ v_q →
          (lkE_D.filter (fun S => decide (u ∈ S))).length =
          (D_e.filter (fun f => decide (({v_q, u} : Finset (Fin K.n)) ⊆ f))).length := by
        intro u hne
        have h1 := (hFilterMapLen (D_e.filter (fun f => decide (v_q ∈ f)))
          (fun f => f \ {v_q}) (fun f => decide (u ∈ f \ {v_q})) (fun S => decide (u ∈ S))
          (fun _ _ => rfl)).symm
        rw [h1, List.filter_filter]
        refine congrArg List.length (List.filter_congr (fun f _ => ?_))
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨fun ⟨⟨hu, _⟩, hv⟩ => ⟨hv, hu⟩, fun ⟨hv, hu⟩ => ⟨⟨hu, hne⟩, hv⟩⟩
      let B_q := (surf2BdryEdges K.n D_e).filter (fun e_K => v_q ∈ e_K)
      have hU₁_ne : ∀ u ∈ U₁, u ≠ v_q := by
        intro u hu
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 with ⟨S, hS, hu_S⟩
        rcases List.mem_map.mp hS with ⟨f, _, rfl⟩
        exact (Finset.mem_sdiff.mp hu_S).2 ∘ Finset.mem_singleton.mpr
      have hBq_eq_U₁ : B_q = U₁.image (fun u => ({v_q, u} : Finset (Fin K.n))) := by
        ext e_K
        simp only [B_q, U₁, lkV_D, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨he_bdry, hvq_in⟩
          rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, hlen1⟩
          rcases (Finset.mem_filter.mp he_edge).2 with ⟨he_c2, f₀, hf₀, he_sub⟩
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he_c2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvq_in
          rcases hvq_in with hvq_a | hvq_b
          · have hb_ne : b ≠ v_q := hvq_a ▸ hab.symm
            have hS_mem : f₀ \ {v_q} ∈ lkE_D :=
              List.mem_map.mpr ⟨f₀, List.mem_filter.mpr
                ⟨hf₀, decide_eq_true (he_sub (by simp [hvq_a]))⟩, rfl⟩
            have hb_S : b ∈ f₀ \ {v_q} := Finset.mem_sdiff.mpr
              ⟨he_sub (by simp), by simp [hb_ne]⟩
            refine ⟨b, ⟨⟨f₀ \ {v_q}, hS_mem, hb_S⟩, ?_⟩, by simp [hvq_a]⟩
            rw [hDegEqMult b hb_ne, hvq_a]
            exact hlen1
          · have ha_ne : a ≠ v_q := hvq_b ▸ hab
            have hSwap : ({v_q, a} : Finset (Fin K.n)) = {a, b} := by
              rw [hvq_b]; exact Finset.pair_comm b a
            have hS_mem : f₀ \ {v_q} ∈ lkE_D :=
              List.mem_map.mpr ⟨f₀, List.mem_filter.mpr
                ⟨hf₀, decide_eq_true (he_sub (by simp [hvq_b]))⟩, rfl⟩
            have ha_S : a ∈ f₀ \ {v_q} := Finset.mem_sdiff.mpr
              ⟨he_sub (by simp), by simp [ha_ne]⟩
            refine ⟨a, ⟨⟨f₀ \ {v_q}, hS_mem, ha_S⟩, ?_⟩, hSwap⟩
            rw [hDegEqMult a ha_ne, hSwap]
            exact hlen1
        · rintro ⟨u, ⟨⟨S, hS, hu_S⟩, hlen1⟩, rfl⟩
          rcases List.mem_map.mp hS with ⟨f₀, hf₀_filt, rfl⟩
          rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_mem, hvq_dec⟩
          have hvq_f₀ : v_q ∈ f₀ := of_decide_eq_true hvq_dec
          rcases Finset.mem_sdiff.mp hu_S with ⟨hu_f₀, hu_not⟩
          have hu_ne : u ≠ v_q := fun h => hu_not (Finset.mem_singleton.mpr h)
          rw [hDegEqMult u hu_ne] at hlen1
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.card_pair hu_ne.symm, f₀, hf₀_mem, ?_⟩, hlen1⟩, by simp⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      have hInj_pair : Set.InjOn (fun u => ({v_q, u} : Finset (Fin K.n))) ↑U₁ := by
        intro u₁ hu₁ u₂ hu₂ hEq
        have he1 : (({v_q, u₁} : Finset (Fin K.n))).erase v_q =
            (({v_q, u₂} : Finset (Fin K.n))).erase v_q :=
          congrArg (fun s => s.erase v_q) hEq
        have hn1 : v_q ∉ ({u₁} : Finset (Fin K.n)) := by simp [(hU₁_ne u₁ hu₁).symm]
        have hn2 : v_q ∉ ({u₂} : Finset (Fin K.n)) := by simp [(hU₁_ne u₂ hu₂).symm]
        rw [Finset.erase_insert hn1, Finset.erase_insert hn2] at he1
        exact Finset.singleton_injective he1
      have hBq_card : B_q.card = 2 := by
        rw [hBq_eq_U₁, Finset.card_image_of_injOn hInj_pair, hU₁_card]
      let L_q := lkEdges.filter (fun s => decide (q ∈ s))
      have hLq_nd : L_q.Nodup := hLkEdges_nd.filter _
      have hBq_eq_Lq : B_q = L_q.toFinset.image (fun s => s.image ι) := by
        ext e_K
        simp only [B_q, L_q, Finset.mem_filter, Finset.mem_image, List.mem_toFinset,
          List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨he_bdry, hvq_in⟩
          obtain ⟨s, hs, rfl⟩ := hRevBdryE e_K he_bdry
          rcases Finset.mem_image.mp hvq_in with ⟨q', hq'_s, hq'_eq⟩
          exact ⟨s, ⟨hs, hInj_ι hq'_eq ▸ hq'_s⟩, rfl⟩
        · rintro ⟨s, ⟨hs, hq_s⟩, rfl⟩
          exact ⟨hFwdBdryE s hs, Finset.mem_image_of_mem ι hq_s⟩
      have hCardEq : B_q.card = L_q.length := by
        rw [hBq_eq_Lq, Finset.card_image_of_injective _ hImageInj,
            List.toFinset_card_of_nodup hLq_nd]
      exact hCardEq.symm.trans hBq_card
    have hG4 : ∀ s₂ ∈ surf2Edges E (sec.map triSet),
        (sec.filter (fun tp => decide (s₂ ⊆ triSet tp))).length = 2 := by
      intro s₂ hs₂
      rcases (Finset.mem_filter.mp hs₂).2 with ⟨hs₂_c2, F₀, hF₀, hs₂_sub⟩
      obtain ⟨e₁, e₂, he12, rfl⟩ := Finset.card_eq_two.mp hs₂_c2
      have he₁_F₀ : e₁ ∈ F₀ := hs₂_sub (by simp)
      have he₂_F₀ : e₂ ∈ F₀ := hs₂_sub (by simp)
      let trisE := sec.map triSet
      let lkE₁ := (trisE.filter (fun f => decide (e₁ ∈ f))).map (fun f => f \ {e₁})
      let lkV₁ := Finset.univ.filter (fun q => ∃ s ∈ lkE₁, q ∈ s)
      have he₂_V₁ : e₂ ∈ lkV₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ e₂, F₀ \ {e₁}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨F₀, List.mem_filter.mpr ⟨hF₀, decide_eq_true he₁_F₀⟩, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨he₂_F₀, by simp [he12.symm]⟩
      have hdeg2 := (hG6 e₁).2 e₂ he₂_V₁
      change (lkE₁.filter (fun s => decide (e₂ ∈ s))).length = 2 at hdeg2
      have h1 := hFilterMapLen sec triSet
        (fun tp => decide (({e₁, e₂} : Finset (Fin E)) ⊆ triSet tp))
        (fun F => decide (({e₁, e₂} : Finset (Fin E)) ⊆ F)) (fun _ _ => rfl)
      have h2 := (hFilterMapLen (trisE.filter (fun f => decide (e₁ ∈ f)))
        (fun f => f \ {e₁}) (fun f => decide (e₂ ∈ f \ {e₁}))
        (fun s => decide (e₂ ∈ s)) (fun _ _ => rfl)).symm
      rw [h2, List.filter_filter] at hdeg2
      have h3 : (trisE.filter (fun a => decide (e₂ ∈ a \ {e₁}) && decide (e₁ ∈ a))) =
          trisE.filter (fun F => decide (({e₁, e₂} : Finset (Fin E)) ⊆ F)) := by
        refine List.filter_congr (fun F _ => ?_)
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨fun ⟨⟨h2', _⟩, h1'⟩ => ⟨h1', h2'⟩, fun ⟨h1', h2'⟩ => ⟨⟨h2', he12.symm⟩, h1'⟩⟩
      rw [h3] at hdeg2
      exact h1.trans hdeg2
    exact ⟨hG3, hG4, hG6⟩

  
  
  
  have hPosThirdExists : ∀ (N : ℕ),
      ∃ posThird : (Fin N × Fin N × Fin N × Fin N) → Fin N → Fin N → Fin N,
        ∀ (t' : Fin N × Fin N × Fin N × Fin N) (a b : Fin N),
          (zhTetFinset t').card = 4 →
          a ∈ zhTetFinset t' → b ∈ zhTetFinset t' → a ≠ b →
          posThird t' a b ∉ ({a, b} : Finset (Fin N)) ∧
          posThird t' b a ∉ ({a, b} : Finset (Fin N)) ∧
          posThird t' a b ≠ posThird t' b a ∧
          zhTetFinset t' = {a, b, posThird t' a b, posThird t' b a} ∧
          zhTetHasOrientedFace t' a b (posThird t' a b) = true ∧
          (∀ w : Fin N, zhTetHasOrientedFace t' a b w = true → w = posThird t' a b) := by
    intro N
    let pt : (Fin N × Fin N × Fin N × Fin N) → Fin N → Fin N → Fin N :=
      fun ⟨v₀, v₁, v₂, v₃⟩ a b =>
        if a = v₀ ∧ b = v₁ then v₃
        else if a = v₁ ∧ b = v₀ then v₂
        else if a = v₀ ∧ b = v₂ then v₁
        else if a = v₂ ∧ b = v₀ then v₃
        else if a = v₀ ∧ b = v₃ then v₂
        else if a = v₃ ∧ b = v₀ then v₁
        else if a = v₁ ∧ b = v₂ then v₃
        else if a = v₂ ∧ b = v₁ then v₀
        else if a = v₁ ∧ b = v₃ then v₀
        else if a = v₃ ∧ b = v₁ then v₂
        else if a = v₂ ∧ b = v₃ then v₁
        else v₀
    refine ⟨pt, ?_⟩
    rintro ⟨v₀, v₁, v₂, v₃⟩ a b hc4 ha hb hab
    rcases (hCard4Iff v₀ v₁ v₂ v₃).mp hc4 with ⟨h01, h02, h03, h12, h13, h23⟩
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      try exact False.elim (hab rfl)
    all_goals
      simp only [pt, h01, h02, h03, h12, h13, h23,
        h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
        and_self, and_false, false_and, ↓reduceIte]
      refine ⟨by simp [h01, h02, h03, h12, h13, h23,
                       h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm],
              by simp [h01, h02, h03, h12, h13, h23,
                       h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm],
              by simp [h01, h02, h03, h12, h13, h23,
                       h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm],
              by ext z; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto,
              by simp [zhTetHasOrientedFace, zhEvenCycle3],
              fun w hw => by
                simp [zhTetHasOrientedFace, zhEvenCycle3, h01, h02, h03, h12, h13, h23,
                  h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at hw
                exact hw⟩

  have hPillarS4 :
      ∀ (K : ZHCombMan3) (E : ℕ) (hLE : E ≤ K.n)
        (sec : List ((Fin E × Fin E × Fin E) × Bool)),
        (K.tets.map zhTetFinset).Nodup →
        (∀ t' ∈ K.tets, (zhTetFinset t').card = 4) →
        (∀ f : Finset (Fin K.n), f.card = 3 → (∃ t' ∈ K.tets, f ⊆ zhTetFinset t') →
          (K.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
          (K.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2) →
        (∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, t₁ ≠ t₂ → ∀ a b d : Fin K.n,
          ¬ (zhTetHasOrientedFace t₁ a b d = true ∧ zhTetHasOrientedFace t₂ a b d = true)) →
        (∀ f : Finset (Fin K.n), K.isBdryFace f →
          (∀ z ∈ f, decide (z.val < E) = true) ∨ (∀ z ∈ f, decide (z.val < E) = false)) →
        (∀ tp ∈ sec, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) →
        (sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).Nodup →
        (∀ s₂ ∈ surf2Edges E (sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))),
          (sec.filter (fun tp =>
            decide (s₂ ⊆ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))))).length = 2) →
        (∀ tp ∈ sec,
          let z₀ : Fin K.n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt hLE⟩
          let z₁ : Fin K.n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt hLE⟩
          let z₂ : Fin K.n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt hLE⟩
          K.isBdryFace ({z₀, z₁, z₂} : Finset (Fin K.n)) ∧
          ∃ t' ∈ K.tets, ({z₀, z₁, z₂} : Finset (Fin K.n)) ⊆ zhTetFinset t' ∧
            (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
             else zhTetHasOrientedFace t' z₀ z₁ z₂ = true)) →
        (∀ f : Finset (Fin K.n),
          K.isBdryFace f → (∀ z ∈ f, decide (z.val < E) = true) →
            ∃ tp ∈ sec,
              let z₀ : Fin K.n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt hLE⟩
              let z₁ : Fin K.n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt hLE⟩
              let z₂ : Fin K.n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt hLE⟩
              f = ({z₀, z₁, z₂} : Finset (Fin K.n))) →
        ∀ tp₁ ∈ sec, ∀ tp₂ ∈ sec, tp₁ ≠ tp₂ → ∀ x y : Fin E,
          ¬ (pbtcTriHasDirEdge (if tp₁.2 then (tp₁.1.1, tp₁.1.2.2, tp₁.1.2.1) else tp₁.1) x y = true ∧
             pbtcTriHasDirEdge (if tp₂.2 then (tp₂.1.1, tp₂.1.2.2, tp₂.1.2.1) else tp₂.1) x y = true) := by
    intro K E hLE sec hNodup_K hCard4_K hMult_K hNoClash_K hPureOrUncut hSort hNodupTris
      hEdgeMult2 hG9_each hPureRev tp₁ htp₁ tp₂ htp₂ hne_tp x y ⟨hdir₁, hdir₂⟩
    obtain ⟨posThird, hPT⟩ := hPosThirdExists K.n
    let ι : Fin E → Fin K.n := fun e => ⟨e.val, Nat.lt_of_lt_of_le e.isLt hLE⟩
    let triSet : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin E) :=
      fun tp => {tp.1.1, tp.1.2.1, tp.1.2.2}
    have hInj_ι : Function.Injective ι := fun e₁ e₂ h => Fin.ext (Fin.mk.inj h)
    have hTriImage : ∀ tp : (Fin E × Fin E × Fin E) × Bool,
        (triSet tp).image ι = {ι tp.1.1, ι tp.1.2.1, ι tp.1.2.2} := fun _ => by simp [triSet]
    have hUnpackDir : ∀ tp ∈ sec,
        pbtcTriHasDirEdge (if tp.2 then (tp.1.1, tp.1.2.2, tp.1.2.1) else tp.1) x y = true →
        x ≠ y ∧ ∃ q : Fin E, triSet tp = {x, y, q} ∧
          K.isBdryFace {ι x, ι y, ι q} ∧
          ∃ t' ∈ K.tets, ({ι x, ι y, ι q} : Finset (Fin K.n)) ⊆ zhTetFinset t' ∧
            zhTetHasOrientedFace t' (ι x) (ι y) (ι q) = true := by
      rintro ⟨⟨e₀, e₁, e₂⟩, b⟩ htp hdir
      rcases hSort ⟨⟨e₀, e₁, e₂⟩, b⟩ htp with ⟨h01, h12⟩
      have he01 : e₀ ≠ e₁ := Fin.ne_of_lt h01
      have he12 : e₁ ≠ e₂ := Fin.ne_of_lt h12
      have he02 : e₀ ≠ e₂ := Fin.ne_of_lt (lt_trans h01 h12)
      obtain ⟨hbdry_tp, t', ht'_mem, ht'_sub, ht'_ori⟩ := hG9_each ⟨⟨e₀, e₁, e₂⟩, b⟩ htp
      change K.isBdryFace {ι e₀, ι e₁, ι e₂} at hbdry_tp
      change ({ι e₀, ι e₁, ι e₂} : Finset (Fin K.n)) ⊆ zhTetFinset t' at ht'_sub
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, pbtcTriHasDirEdge, decide_eq_true_eq]
          at hdir ht'_ori
        change zhTetHasOrientedFace t' (ι e₀) (ι e₁) (ι e₂) = true at ht'_ori
        rcases hdir with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]
          exact ⟨he01, e₂, rfl, hbdry_tp, t', ht'_mem, ht'_sub, ht'_ori⟩
        · rw [hx, hy]
          have hSetEq : ({e₁, e₂, e₀} : Finset (Fin E)) = {e₀, e₁, e₂} := by
            ext w; simp; tauto
          have hSetEqK : ({ι e₁, ι e₂, ι e₀} : Finset (Fin K.n)) = {ι e₀, ι e₁, ι e₂} := by
            ext w; simp; tauto
          exact ⟨he12, e₀, hSetEq.symm, hSetEqK.symm ▸ hbdry_tp, t', ht'_mem,
            hSetEqK.symm ▸ ht'_sub, by rw [← hFaceRot]; exact ht'_ori⟩
        · rw [hx, hy]
          have hSetEq : ({e₂, e₀, e₁} : Finset (Fin E)) = {e₀, e₁, e₂} := by
            ext w; simp; tauto
          have hSetEqK : ({ι e₂, ι e₀, ι e₁} : Finset (Fin K.n)) = {ι e₀, ι e₁, ι e₂} := by
            ext w; simp; tauto
          exact ⟨he02.symm, e₁, hSetEq.symm, hSetEqK.symm ▸ hbdry_tp, t', ht'_mem,
            hSetEqK.symm ▸ ht'_sub, by rw [← hFaceRot, ← hFaceRot]; exact ht'_ori⟩
      · simp only [↓reduceIte, pbtcTriHasDirEdge, decide_eq_true_eq] at hdir ht'_ori
        change zhTetHasOrientedFace t' (ι e₀) (ι e₂) (ι e₁) = true at ht'_ori
        rcases hdir with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]
          have hSetEq : ({e₀, e₂, e₁} : Finset (Fin E)) = {e₀, e₁, e₂} := by
            ext w; simp; tauto
          have hSetEqK : ({ι e₀, ι e₂, ι e₁} : Finset (Fin K.n)) = {ι e₀, ι e₁, ι e₂} := by
            ext w; simp; tauto
          exact ⟨he02, e₁, hSetEq.symm, hSetEqK.symm ▸ hbdry_tp, t', ht'_mem,
            hSetEqK.symm ▸ ht'_sub, ht'_ori⟩
        · rw [hx, hy]
          have hSetEq : ({e₂, e₁, e₀} : Finset (Fin E)) = {e₀, e₁, e₂} := by
            ext w; simp; tauto
          have hSetEqK : ({ι e₂, ι e₁, ι e₀} : Finset (Fin K.n)) = {ι e₀, ι e₁, ι e₂} := by
            ext w; simp; tauto
          exact ⟨he12.symm, e₀, hSetEq.symm, hSetEqK.symm ▸ hbdry_tp, t', ht'_mem,
            hSetEqK.symm ▸ ht'_sub, by rw [← hFaceRot]; exact ht'_ori⟩
        · rw [hx, hy]
          have hSetEq : ({e₁, e₀, e₂} : Finset (Fin E)) = {e₀, e₁, e₂} := by
            ext w; simp; tauto
          have hSetEqK : ({ι e₁, ι e₀, ι e₂} : Finset (Fin K.n)) = {ι e₀, ι e₁, ι e₂} := by
            ext w; simp; tauto
          exact ⟨he01.symm, e₂, hSetEq.symm, hSetEqK.symm ▸ hbdry_tp, t', ht'_mem,
            hSetEqK.symm ▸ ht'_sub, by rw [← hFaceRot, ← hFaceRot]; exact ht'_ori⟩
    obtain ⟨hxy, q₁, htri₁, hf₁_bdry, t'₁, ht'₁_mem, hf₁_sub, hori₁⟩ := hUnpackDir tp₁ htp₁ hdir₁
    obtain ⟨_, q₂, htri₂, hf₂_bdry, t'₂, ht'₂_mem, hf₂_sub, hori₂⟩ := hUnpackDir tp₂ htp₂ hdir₂
    let z_x : Fin K.n := ι x
    let z_y : Fin K.n := ι y
    let w₁ : Fin K.n := ι q₁
    let w₂ : Fin K.n := ι q₂
    let f₁ : Finset (Fin K.n) := {z_x, z_y, w₁}
    let f₂ : Finset (Fin K.n) := {z_x, z_y, w₂}
    have hzx_ne_zy : z_x ≠ z_y := fun h => hxy (hInj_ι h)
    let F_xy : Finset (Fin K.n × Fin K.n × Fin K.n × Fin K.n) :=
      (K.tets.filter (fun t' => decide (({z_x, z_y} : Finset (Fin K.n)) ⊆ zhTetFinset t'))).toFinset
    have hMemFxy : ∀ t', t' ∈ F_xy ↔
        t' ∈ K.tets ∧ ({z_x, z_y} : Finset (Fin K.n)) ⊆ zhTetFinset t' := by
      intro t'
      simp [F_xy, List.mem_toFinset, List.mem_filter]
    let P : Finset (Fin K.n) := F_xy.image (fun t' => posThird t' z_x z_y)
    let Q : Finset (Fin K.n) := F_xy.image (fun t' => posThird t' z_y z_x)
    have hInjDir : ∀ (a b : Fin K.n), a ≠ b →
        (∀ t' ∈ F_xy, a ∈ zhTetFinset t' ∧ b ∈ zhTetFinset t') →
        Set.InjOn (fun t' => posThird t' a b) ↑F_xy := by
      intro a b hab hIn t'a hta t'b htb hEq
      dsimp only at hEq
      have hta_m := (hMemFxy t'a).mp hta
      have htb_m := (hMemFxy t'b).mp htb
      have hpa := (hPT t'a a b (hCard4_K t'a hta_m.1) (hIn t'a hta).1 (hIn t'a hta).2 hab).2.2.2.2.1
      have hpb := (hPT t'b a b (hCard4_K t'b htb_m.1) (hIn t'b htb).1 (hIn t'b htb).2 hab).2.2.2.2.1
      rw [hEq] at hpa
      by_contra hne
      exact hNoClash_K t'a hta_m.1 t'b htb_m.1 hne a b (posThird t'b a b) ⟨hpa, hpb⟩
    have hInFxy : ∀ t' ∈ F_xy, z_x ∈ zhTetFinset t' ∧ z_y ∈ zhTetFinset t' := by
      intro t' ht'
      have hsub := ((hMemFxy t').mp ht').2
      exact ⟨hsub (by simp), hsub (by simp)⟩
    have hInjP : Set.InjOn (fun t' => posThird t' z_x z_y) ↑F_xy :=
      hInjDir z_x z_y hzx_ne_zy hInFxy
    have hInjQ : Set.InjOn (fun t' => posThird t' z_y z_x) ↑F_xy :=
      hInjDir z_y z_x hzx_ne_zy.symm (fun t' ht' => ⟨(hInFxy t' ht').2, (hInFxy t' ht').1⟩)
    have hCardPQ : P.card = Q.card := by
      rw [Finset.card_image_of_injOn hInjP, Finset.card_image_of_injOn hInjQ]
    have ht'₁_Fxy : t'₁ ∈ F_xy := (hMemFxy t'₁).mpr
      ⟨ht'₁_mem, fun z hz => hf₁_sub (by simp at hz; rcases hz with rfl | rfl <;> simp [z_x, z_y])⟩
    have ht'₂_Fxy : t'₂ ∈ F_xy := (hMemFxy t'₂).mpr
      ⟨ht'₂_mem, fun z hz => hf₂_sub (by simp at hz; rcases hz with rfl | rfl <;> simp [z_x, z_y])⟩
    have hw₁_eq : w₁ = posThird t'₁ z_x z_y :=
      (hPT t'₁ z_x z_y (hCard4_K t'₁ ht'₁_mem) (hInFxy t'₁ ht'₁_Fxy).1
        (hInFxy t'₁ ht'₁_Fxy).2 hzx_ne_zy).2.2.2.2.2 w₁ hori₁
    have hw₂_eq : w₂ = posThird t'₂ z_x z_y :=
      (hPT t'₂ z_x z_y (hCard4_K t'₂ ht'₂_mem) (hInFxy t'₂ ht'₂_Fxy).1
        (hInFxy t'₂ ht'₂_Fxy).2 hzx_ne_zy).2.2.2.2.2 w₂ hori₂
    have hw₁_P : w₁ ∈ P := hw₁_eq ▸ Finset.mem_image_of_mem _ ht'₁_Fxy
    have hTets_nd : K.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K
    have hSec_nd : sec.Nodup := List.Nodup.of_map triSet hNodupTris
    have hQ_sub : Q ⊆ P.erase w₁ := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨t'₀, ht'₀_Fxy, hw_def⟩
      have ht'₀_mem : t'₀ ∈ K.tets := ((hMemFxy t'₀).mp ht'₀_Fxy).1
      rcases hPT t'₀ z_x z_y (hCard4_K t'₀ ht'₀_mem) (hInFxy t'₀ ht'₀_Fxy).1
        (hInFxy t'₀ ht'₀_Fxy).2 hzx_ne_zy with ⟨_, hw_not_xy, hpq_ne₀, hSet₀, _, _⟩
      rw [hw_def] at hw_not_xy hpq_ne₀ hSet₀
      let f_w : Finset (Fin K.n) := {z_x, z_y, w}
      have hfw_c3 : f_w.card = 3 := (hCard3Iff z_x z_y w).mpr
        ⟨hzx_ne_zy, fun h => hw_not_xy (by simp [← h]), fun h => hw_not_xy (by simp [← h])⟩
      have hfw_sub₀ : f_w ⊆ zhTetFinset t'₀ := by
        rw [hSet₀]; intro z hz
        simp only [f_w, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl <;> simp
      let L_w := K.tets.filter (fun t' => decide (f_w ⊆ zhTetFinset t'))
      have hLw_nd : L_w.Nodup := hTets_nd.filter _
      have ht'₀_Lw : t'₀ ∈ L_w := List.mem_filter.mpr ⟨ht'₀_mem, decide_eq_true hfw_sub₀⟩
      rcases hMult_K f_w hfw_c3 ⟨t'₀, ht'₀_mem, hfw_sub₀⟩ with hLw1 | hLw2
      · exfalso
        have hfw_bdry : K.isBdryFace f_w := ⟨hfw_c3, hLw1⟩
        have hall_fw : ∀ z ∈ f_w, decide (z.val < E) = true := by
          rcases hPureOrUncut f_w hfw_bdry with hall | hnone
          · exact hall
          · exfalso
            have h1 : decide (z_x.val < E) = true := decide_eq_true x.isLt
            have h2 : decide (z_x.val < E) = false := hnone z_x (by simp [f_w])
            exact Bool.noConfusion (h1.symm.trans h2)
        obtain ⟨tp_w, htp_w, hfw_eq⟩ := hPureRev f_w hfw_bdry hall_fw
        change f_w = {ι tp_w.1.1, ι tp_w.1.2.1, ι tp_w.1.2.2} at hfw_eq
        rw [← hTriImage tp_w] at hfw_eq
        have hxy_sub_w : ({x, y} : Finset (Fin E)) ⊆ triSet tp_w := by
          intro a ha
          have hia : ι a ∈ (triSet tp_w).image ι := by
            rw [← hfw_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl <;> simp [f_w, z_x, z_y]
          rcases Finset.mem_image.mp hia with ⟨a', ha', ha'_eq⟩
          exact hInj_ι ha'_eq ▸ ha'
        have hxy_edge : ({x, y} : Finset (Fin E)) ∈ surf2Edges E (sec.map triSet) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxy,
            triSet tp₁, List.mem_map.mpr ⟨tp₁, htp₁, rfl⟩, ?_⟩
          rw [htri₁]; intro a ha
          simp at ha; rcases ha with rfl | rfl <;> simp
        let L_sec := sec.filter (fun tp => decide (({x, y} : Finset (Fin E)) ⊆ triSet tp))
        have hLsec_len : L_sec.length = 2 := hEdgeMult2 {x, y} hxy_edge
        have hLsec_nd : L_sec.Nodup := hSec_nd.filter _
        have htp₁_L : tp₁ ∈ L_sec := List.mem_filter.mpr ⟨htp₁, decide_eq_true (by
          rw [htri₁]; intro a ha; simp at ha; rcases ha with rfl | rfl <;> simp)⟩
        have htp₂_L : tp₂ ∈ L_sec := List.mem_filter.mpr ⟨htp₂, decide_eq_true (by
          rw [htri₂]; intro a ha; simp at ha; rcases ha with rfl | rfl <;> simp)⟩
        have htpw_L : tp_w ∈ L_sec := List.mem_filter.mpr ⟨htp_w, decide_eq_true hxy_sub_w⟩
        rcases hNodupLen2Cases L_sec hLsec_nd hLsec_len tp₁ htp₁_L tp₂ htp₂_L hne_tp tp_w htpw_L
          with rfl | rfl
        · have hfw_eq1 : f_w = f₁ := by
            rw [hfw_eq, htri₁]; simp [f₁, z_x, z_y, w₁]
          have ht'₁_Lw : t'₁ ∈ L_w :=
            List.mem_filter.mpr ⟨ht'₁_mem, decide_eq_true (hfw_eq1.symm ▸ hf₁_sub)⟩
          have ht0_eq : t'₀ = t'₁ := hLen1Eq L_w hLw1 t'₀ ht'₀_Lw t'₁ ht'₁_Lw
          have hw_in_f1 : w ∈ f₁ := hfw_eq1 ▸ (by simp [f_w] : w ∈ f_w)
          simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hw_in_f1
          have hw_eq1 : w = w₁ := by
            rcases hw_in_f1 with h | h | h
            · exact False.elim (hw_not_xy (by simp [h]))
            · exact False.elim (hw_not_xy (by simp [h]))
            · exact h
          exact hpq_ne₀ (by rw [ht0_eq, ← hw₁_eq, ← hw_eq1])
        · have hfw_eq2 : f_w = f₂ := by
            rw [hfw_eq, htri₂]; simp [f₂, z_x, z_y, w₂]
          have ht'₂_Lw : t'₂ ∈ L_w :=
            List.mem_filter.mpr ⟨ht'₂_mem, decide_eq_true (hfw_eq2.symm ▸ hf₂_sub)⟩
          have ht0_eq : t'₀ = t'₂ := hLen1Eq L_w hLw1 t'₀ ht'₀_Lw t'₂ ht'₂_Lw
          have hw_in_f2 : w ∈ f₂ := hfw_eq2 ▸ (by simp [f_w] : w ∈ f_w)
          simp only [f₂, Finset.mem_insert, Finset.mem_singleton] at hw_in_f2
          have hw_eq2 : w = w₂ := by
            rcases hw_in_f2 with h | h | h
            · exact False.elim (hw_not_xy (by simp [h]))
            · exact False.elim (hw_not_xy (by simp [h]))
            · exact h
          exact hpq_ne₀ (by rw [ht0_eq, ← hw₂_eq, ← hw_eq2])
      · obtain ⟨t'_ot, ht'_ot_Lw, ht'_ot_ne⟩ := hNodupLen2Other L_w hLw_nd hLw2 t'₀ ht'₀_Lw
        rcases List.mem_filter.mp ht'_ot_Lw with ⟨ht'_ot_mem, hfw_sub_ot_dec⟩
        have hfw_sub_ot : f_w ⊆ zhTetFinset t'_ot := of_decide_eq_true hfw_sub_ot_dec
        have ht'_ot_Fxy : t'_ot ∈ F_xy := (hMemFxy t'_ot).mpr
          ⟨ht'_ot_mem, fun z hz => hfw_sub_ot (by simp at hz; rcases hz with rfl | rfl <;> simp [f_w])⟩
        have hSet_ot := (hPT t'_ot z_x z_y (hCard4_K t'_ot ht'_ot_mem)
          (hInFxy t'_ot ht'_ot_Fxy).1 (hInFxy t'_ot ht'_ot_Fxy).2 hzx_ne_zy).2.2.2.1
        have hw_in_ot : w ∈ zhTetFinset t'_ot := hfw_sub_ot (by simp [f_w])
        rw [hSet_ot] at hw_in_ot
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_ot
        have hw_pos_ot : w = posThird t'_ot z_x z_y := by
          rcases hw_in_ot with h | h | hp | hq
          · exact False.elim (hw_not_xy (by simp [h]))
          · exact False.elim (hw_not_xy (by simp [h]))
          · exact hp
          · exfalso
            exact ht'_ot_ne (hInjQ ht'_ot_Fxy ht'₀_Fxy (hq.symm.trans hw_def.symm))
        have hw_ne_w1 : w ≠ w₁ := by
          intro hEq
          have hfeq : f_w = f₁ := by simp [f_w, f₁, hEq]
          have h1 : (K.tets.filter (fun t' => decide (f_w ⊆ zhTetFinset t'))).length = 1 := by
            rw [hfeq]; exact hf₁_bdry.2
          rw [h1] at hLw2
          cases hLw2
        exact Finset.mem_erase.mpr ⟨hw_ne_w1, hw_pos_ot ▸ Finset.mem_image_of_mem _ ht'_ot_Fxy⟩
    have hle := Finset.card_le_card hQ_sub
    have her := Finset.card_erase_add_one hw₁_P
    omega

  
  
  
  have hPillarS1 :
      ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
        (∀ t ∈ M.tets,
          (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
          (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
          ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
        (kstIotaCarr M u c) '' (kstCutMan M u c).bdryCarrier =
          {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} →
        (∀ f : Finset (Fin (kstCutMan M u c).n),
          (kstCutMan M u c).isBdryFace f →
            (∀ z ∈ f, kstIsCut M u c z = true) ∨
            ((∀ z ∈ f, kstIsCut M u c z = false) ∧
             ∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ (∀ v ∈ f_M, c < u v) ∧
               (kstIotaCarr M u c) '' zhSimplexCarrier (kstCutMan M u c).n f =
                 zhSimplexCarrier M.n f_M)) ∧
        (∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → (∀ v ∈ f_M, c < u v) →
          ∃ f : Finset (Fin (kstCutMan M u c).n),
            (kstCutMan M u c).isBdryFace f ∧ (∀ z ∈ f, kstIsCut M u c z = false) ∧
            (kstIotaCarr M u c) '' zhSimplexCarrier (kstCutMan M u c).n f =
              zhSimplexCarrier M.n f_M) := by
    intro M u c hIso hBdry_cut
    let N_cut := (kstCutMan M u c).n
    let E := (kstCutEdges M u c).length
    let π₀ := kstIotaCarr M u c
    have hBdry_π₀ : π₀ '' (kstCutMan M u c).bdryCarrier =
        {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} :=
      hBdry_cut
    have hπ_single : ∀ z : Fin N_cut, π₀ (Pi.single z 1) = kstVertCarrier M u c z :=
      fun z => (Fintype.linearCombination_apply_single ℝ (kstVertCarrier M u c) z (1 : ℝ)).trans
        (one_smul ℝ (kstVertCarrier M u c z))
    have hOrig_mem : ∀ v : Fin M.n, v ∈ kstOrigVerts M u c ↔ c < u v := by
      intro v; simp [kstOrigVerts, List.mem_filter, List.mem_finRange]
    have hOrig_nd : (kstOrigVerts M u c).Nodup := (List.nodup_finRange M.n).filter _
    have hCut_mem : ∀ ab : Fin M.n × Fin M.n, ab ∈ kstCutEdges M u c ↔
        u ab.1 < c ∧ c < u ab.2 ∧ ∃ t ∈ M.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t := by
      intro ⟨a, b⟩
      simp [kstCutEdges, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange]
    have hVertProps : ∀ z : Fin N_cut,
        (∀ v : Fin M.n, 0 ≤ π₀ (Pi.single z 1) v) ∧
        (kstIsCut M u c z = true →
          pecsLinEval u (π₀ (Pi.single z 1)) = c ∧
          ∃ a : Fin M.n, 0 < π₀ (Pi.single z 1) a ∧
            ∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → a ∉ f_M) ∧
        (kstIsCut M u c z = false →
          c < pecsLinEval u (π₀ (Pi.single z 1)) ∧
          ∃ b : Fin M.n, c < u b ∧ π₀ (Pi.single z 1) = Pi.single b 1 ∧
            ∀ z' : Fin N_cut, kstIsCut M u c z' = false →
              π₀ (Pi.single z' 1) = Pi.single b 1 → z' = z) := by
      intro z
      rw [hπ_single]
      by_cases hz : z.val < E
      · have hcut_z : kstIsCut M u c z = true := decide_eq_true hz
        let ab := (kstCutEdges M u c)[z.val]'hz
        rcases (hCut_mem ab).mp (List.getElem_mem hz) with ⟨ha_lt, hb_gt, t₀, ht₀, ha_t, hb_t⟩
        have hdu : 0 < u ab.2 - u ab.1 := by linarith
        have hpa : 0 < c - u ab.1 := by linarith
        have hqb : 0 < u ab.2 - c := by linarith
        have hab_ne : ab.1 ≠ ab.2 := fun h => by rw [h] at ha_lt; linarith
        have hvc : kstVertCarrier M u c z =
            ((u ab.2 - c) / (u ab.2 - u ab.1)) • Pi.single ab.1 (1 : ℝ) +
            ((c - u ab.1) / (u ab.2 - u ab.1)) • Pi.single ab.2 (1 : ℝ) := by
          simp [kstVertCarrier, E, hz, ab]
        rw [hvc]
        refine ⟨?_, fun _ => ⟨?_, ab.1, ?_, ?_⟩, fun hf => Bool.noConfusion (hcut_z.symm.trans hf)⟩
        · intro v
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have p1 : 0 ≤ (Pi.single ab.1 (1 : ℝ) : Fin M.n → ℝ) v := by
            by_cases h : v = ab.1 <;> simp [h]
          have p2 : 0 ≤ (Pi.single ab.2 (1 : ℝ) : Fin M.n → ℝ) v := by
            by_cases h : v = ab.2 <;> simp [h]
          exact add_nonneg (mul_nonneg (div_nonneg (le_of_lt hqb) (le_of_lt hdu)) p1)
            (mul_nonneg (div_nonneg (le_of_lt hpa) (le_of_lt hdu)) p2)
        · rw [hLinEval_add, hLinEval_smul, hLinEval_smul, hLinEval_single, hLinEval_single]
          have hdu_ne : u ab.2 - u ab.1 ≠ 0 := ne_of_gt hdu
          field_simp [hdu_ne]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne hab_ne, mul_one, mul_zero, add_zero]
          exact div_pos hqb hdu
        · exact hIso t₀ ht₀ ⟨ab.1, ha_t, ha_lt⟩ ⟨ab.2, hb_t, hb_gt⟩ ab.1 ha_t
      · have hcut_z : kstIsCut M u c z = false := decide_eq_false hz
        have hlt : z.val - E < (kstOrigVerts M u c).length := by
          have := z.isLt; dsimp [N_cut, kstCutMan, kstNumVerts, E] at this; omega
        let b := (kstOrigVerts M u c)[z.val - E]'hlt
        have hb_gt : c < u b := (hOrig_mem b).mp (List.getElem_mem hlt)
        have hvc : kstVertCarrier M u c z = Pi.single b (1 : ℝ) := by
          simp [kstVertCarrier, E, hz, b]
        rw [hvc]
        refine ⟨?_, fun ht => Bool.noConfusion (hcut_z.symm.trans ht), fun _ => ⟨?_, b, hb_gt, rfl, ?_⟩⟩
        · intro v; by_cases h : v = b <;> simp [h]
        · rwa [hLinEval_single]
        · intro z' hz'_f hz'_eq
          rw [hπ_single] at hz'_eq
          have hz'_not : ¬ z'.val < E := by simpa [kstIsCut, E] using hz'_f
          have hlt' : z'.val - E < (kstOrigVerts M u c).length := by
            have := z'.isLt; dsimp [N_cut, kstCutMan, kstNumVerts, E] at this; omega
          have hvc' : kstVertCarrier M u c z' =
              Pi.single ((kstOrigVerts M u c)[z'.val - E]'hlt') (1 : ℝ) := by
            simp [kstVertCarrier, E, hz'_not]
          rw [hvc'] at hz'_eq
          have hb_eq : (kstOrigVerts M u c)[z'.val - E]'hlt' = b := by
            have h1 := congrFun hz'_eq b
            by_contra hne
            rw [Pi.single_eq_of_ne (Ne.symm hne), Pi.single_eq_same] at h1
            norm_num at h1
          have hidx := (hOrig_nd.getElem_inj_iff).mp hb_eq
          exact Fin.ext (by omega)
    have hEvalGe : ∀ z : Fin N_cut, c ≤ pecsLinEval u (π₀ (Pi.single z 1)) := by
      intro z
      cases hcz : kstIsCut M u c z
      · exact le_of_lt ((hVertProps z).2.2 hcz).1
      · exact le_of_eq (((hVertProps z).2.1 hcz).1).symm
    have hG7 : ∀ f : Finset (Fin (kstCutMan M u c).n),
        (kstCutMan M u c).isBdryFace f →
          (∀ z ∈ f, kstIsCut M u c z = true) ∨
          ((∀ z ∈ f, kstIsCut M u c z = false) ∧
           ∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ (∀ v ∈ f_M, c < u v) ∧
             π₀ '' zhSimplexCarrier (kstCutMan M u c).n f = zhSimplexCarrier M.n f_M) := by
      intro f hf
      obtain ⟨z₀, z₁, z₂, hz01, hz02, hz12, rfl⟩ := Finset.card_eq_three.mp hf.1
      let w_f : Fin (kstCutMan M u c).n → ℝ :=
        (1 / 3 : ℝ) • Pi.single z₀ 1 + (1 / 3 : ℝ) • Pi.single z₁ 1 + (1 / 3 : ℝ) • Pi.single z₂ 1
      have hwf_mem : w_f ∈ zhSimplexCarrier (kstCutMan M u c).n {z₀, z₁, z₂} :=
        hComb3Mem z₀ z₁ z₂ (1 / 3) (1 / 3) (1 / 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hπwf_bdry : π₀ w_f ∈ π₀ '' (kstCutMan M u c).bdryCarrier :=
        ⟨w_f, ⟨{z₀, z₁, z₂}, hf, hwf_mem⟩, rfl⟩
      rw [hBdry_π₀] at hπwf_bdry
      have hπwf_exp : π₀ w_f =
          (1 / 3 : ℝ) • π₀ (Pi.single z₀ 1) +
          (1 / 3 : ℝ) • π₀ (Pi.single z₁ 1) +
          (1 / 3 : ℝ) • π₀ (Pi.single z₂ 1) := by
        dsimp only [w_f]; rw [map_add, map_add, map_smul, map_smul, map_smul]
      rcases hπwf_bdry with ⟨⟨f_M, hf_M, hπ_in_fM⟩, _⟩ | ⟨_, hEvalEq⟩
      · right
        have hNoCutIn : ∀ z_k ∈ ({z₀, z₁, z₂} : Finset (Fin N_cut)),
            kstIsCut M u c z_k = false := by
          intro z_k hzk
          cases hcz : kstIsCut M u c z_k
          · rfl
          · exfalso
            obtain ⟨a, ha_pos, ha_not_fM⟩ := ((hVertProps z_k).2.1 hcz).2
            have ha_zero : (π₀ w_f) a = 0 := hπ_in_fM.2.2 a (ha_not_fM f_M hf_M)
            rw [hπwf_exp] at ha_zero
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha_zero
            have hn0 := (hVertProps z₀).1 a
            have hn1 := (hVertProps z₁).1 a
            have hn2 := (hVertProps z₂).1 a
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzk
            rcases hzk with rfl | rfl | rfl <;> linarith
        refine ⟨hNoCutIn, ?_⟩
        obtain ⟨b₀, hb₀_gt, hb₀_eq, hb₀_inj⟩ :=
          ((hVertProps z₀).2.2 (hNoCutIn z₀ (by simp))).2
        obtain ⟨b₁, hb₁_gt, hb₁_eq, hb₁_inj⟩ :=
          ((hVertProps z₁).2.2 (hNoCutIn z₁ (by simp))).2
        obtain ⟨b₂, hb₂_gt, hb₂_eq, _⟩ :=
          ((hVertProps z₂).2.2 (hNoCutIn z₂ (by simp))).2
        have hb01 : b₀ ≠ b₁ := fun h =>
          hz01 (hb₀_inj z₁ (hNoCutIn z₁ (by simp)) (hb₁_eq.trans (h ▸ rfl))).symm
        have hb02 : b₀ ≠ b₂ := fun h =>
          hz02 (hb₀_inj z₂ (hNoCutIn z₂ (by simp)) (hb₂_eq.trans (h ▸ rfl))).symm
        have hb12 : b₁ ≠ b₂ := fun h =>
          hz12 (hb₁_inj z₂ (hNoCutIn z₂ (by simp)) (hb₂_eq.trans (h ▸ rfl))).symm
        have hπwf_b : π₀ w_f =
            (1 / 3 : ℝ) • Pi.single b₀ 1 + (1 / 3 : ℝ) • Pi.single b₁ 1 +
              (1 / 3 : ℝ) • Pi.single b₂ 1 := by
          rw [hπwf_exp, hb₀_eq, hb₁_eq, hb₂_eq]
        have hSub_fM : ({b₀, b₁, b₂} : Finset (Fin M.n)) ⊆ f_M := by
          intro v hv
          by_contra hv_not
          have hv0 : (π₀ w_f) v = 0 := hπ_in_fM.2.2 v hv_not
          rw [hπwf_b] at hv0
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · simp [Pi.single_eq_of_ne hb01, Pi.single_eq_of_ne hb02] at hv0
          · simp [Pi.single_eq_of_ne hb01.symm, Pi.single_eq_of_ne hb12] at hv0
          · simp [Pi.single_eq_of_ne hb02.symm, Pi.single_eq_of_ne hb12.symm] at hv0
        have hfM_eq : ({b₀, b₁, b₂} : Finset (Fin M.n)) = f_M :=
          Finset.eq_of_subset_of_card_le hSub_fM
            (by rw [hf_M.1, (hCard3Iff b₀ b₁ b₂).mpr ⟨hb01, hb02, hb12⟩])
        refine ⟨f_M, hf_M, ?_, ?_⟩
        · rw [← hfM_eq]
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        · rw [← hfM_eq]
          exact hSimplexImage3 π₀ z₀ z₁ z₂ b₀ b₁ b₂ hz01 hz02 hz12 hb01 hb02 hb12
            hb₀_eq hb₁_eq hb₂_eq
      · left
        rw [hπwf_exp, hLinEval_add, hLinEval_add, hLinEval_smul, hLinEval_smul, hLinEval_smul]
          at hEvalEq
        have hg0 := hEvalGe z₀
        have hg1 := hEvalGe z₁
        have hg2 := hEvalGe z₂
        intro z hz
        cases hcz : kstIsCut M u c z
        · exfalso
          have hgt := ((hVertProps z).2.2 hcz).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> linarith
        · rfl
    refine ⟨hG7, fun f_M hf_M hpos => ?_⟩
    obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, rfl⟩ := Finset.card_eq_three.mp hf_M.1
    let w_M : Fin M.n → ℝ :=
      (1 / 3 : ℝ) • Pi.single v₀ 1 + (1 / 3 : ℝ) • Pi.single v₁ 1 + (1 / 3 : ℝ) • Pi.single v₂ 1
    have hwM_mem : w_M ∈ zhSimplexCarrier M.n {v₀, v₁, v₂} :=
      hComb3Mem v₀ v₁ v₂ (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hwM_eval : c < pecsLinEval u w_M := by
      dsimp only [w_M]
      rw [hLinEval_add, hLinEval_add, hLinEval_smul, hLinEval_smul, hLinEval_smul,
          hLinEval_single, hLinEval_single, hLinEval_single]
      have h0 := hpos v₀ (by simp)
      have h1 := hpos v₁ (by simp)
      have h2 := hpos v₂ (by simp)
      linarith
    have hwM_img : w_M ∈ π₀ '' (kstCutMan M u c).bdryCarrier := by
      rw [hBdry_π₀]
      exact Or.inl ⟨⟨{v₀, v₁, v₂}, hf_M, hwM_mem⟩, le_of_lt hwM_eval⟩
    rcases hwM_img with ⟨w, ⟨f, hf, hw_f⟩, hπw_eq⟩
    rcases hG7 f hf with hall_cut | ⟨hnone_cut, f'_M, hf'_M, _, hImgEq⟩
    · exfalso
      rcases hSimplexExpand f w hw_f with ⟨hw_sum, hw_eq⟩
      have hπw_sum : π₀ w = ∑ z ∈ f, w z • π₀ (Pi.single z 1) := by
        conv_lhs => rw [hw_eq]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun z _ => map_smul π₀ (w z) (Pi.single z 1))
      have hEval_c : pecsLinEval u (π₀ w) = c := by
        rw [hπw_sum, hLinEval_sum]
        have hterm : ∀ z ∈ f, pecsLinEval u (w z • π₀ (Pi.single z 1)) = w z * c := by
          intro z hz
          rw [hLinEval_smul, ((hVertProps z).2.1 (hall_cut z hz)).1]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hw_sum, one_mul]
      rw [hπw_eq] at hEval_c
      linarith
    · have hwM_in_f' : w_M ∈ zhSimplexCarrier M.n f'_M := by
        rw [← hImgEq]; exact ⟨w, hw_f, hπw_eq⟩
      have hSub : ({v₀, v₁, v₂} : Finset (Fin M.n)) ⊆ f'_M := by
        intro v hv
        by_contra hv_not
        have hv0 : w_M v = 0 := hwM_in_f'.2.2 v hv_not
        dsimp only [w_M] at hv0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · simp [Pi.single_eq_of_ne hv01, Pi.single_eq_of_ne hv02] at hv0
        · simp [Pi.single_eq_of_ne hv01.symm, Pi.single_eq_of_ne hv12] at hv0
        · simp [Pi.single_eq_of_ne hv02.symm, Pi.single_eq_of_ne hv12.symm] at hv0
      have hf'_eq : ({v₀, v₁, v₂} : Finset (Fin M.n)) = f'_M :=
        Finset.eq_of_subset_of_card_le hSub (by rw [hf'_M.1, hf_M.1])
      exact ⟨f, hf, hnone_cut, hf'_eq ▸ hImgEq⟩

  
  
  
  have hPillarS2 :
      ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
        (M.tets.map zhTetFinset).Nodup →
        (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
        (∀ v : Fin M.n, u v ≠ c) →
        let M_cut := kstCutMan M u c
        let E := (kstCutEdges M u c).length
        let sec := pfgsSecTris M u c
        (∀ tp ∈ sec, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) ∧
        (sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).Nodup ∧
        (∀ tp ∈ sec,
          let z₀ : Fin M_cut.n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
          let z₁ : Fin M_cut.n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
          let z₂ : Fin M_cut.n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
          M_cut.isBdryFace ({z₀, z₁, z₂} : Finset (Fin M_cut.n)) ∧
          ∃! t' : Fin M_cut.n × Fin M_cut.n × Fin M_cut.n × Fin M_cut.n,
            t' ∈ M_cut.tets ∧ ({z₀, z₁, z₂} : Finset (Fin M_cut.n)) ⊆ zhTetFinset t' ∧
            (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
             else zhTetHasOrientedFace t' z₀ z₁ z₂ = true)) ∧
        (∀ f : Finset (Fin M_cut.n),
          (M_cut.isBdryFace f ∧ ∀ z ∈ f, kstIsCut M u c z = true) ↔
            ∃ tp ∈ sec,
              let z₀ : Fin M_cut.n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
              let z₁ : Fin M_cut.n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
              let z₂ : Fin M_cut.n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
              f = ({z₀, z₁, z₂} : Finset (Fin M_cut.n)) ∧
              ∃! t' : Fin M_cut.n × Fin M_cut.n × Fin M_cut.n × Fin M_cut.n,
                t' ∈ M_cut.tets ∧ f ⊆ zhTetFinset t' ∧
                (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
                 else zhTetHasOrientedFace t' z₀ z₁ z₂ = true)) := by
    intro M u c hNodup_M hCard4_M hNe
    let edges := kstCutEdges M u c
    let E := edges.length
    let N_cut := kstNumVerts M u c
    let ι_cut : Fin E → Fin N_cut :=
      fun e => ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩
    let triSet : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin E) :=
      fun tp => {tp.1.1, tp.1.2.1, tp.1.2.2}
    have hInj_ι : Function.Injective ι_cut := fun e₁ e₂ h => Fin.ext (Fin.mk.inj h)
    have hCut_ι : ∀ e : Fin E, kstIsCut M u c (ι_cut e) = true :=
      fun e => decide_eq_true e.isLt
    have hLt_ι : ∀ {e₁ e₂ : Fin E}, e₁ < e₂ → ι_cut e₁ < ι_cut e₂ :=
      fun h => Fin.mk_lt_mk.mpr (Fin.mk_lt_mk.mp h)
    let lexLt : (Fin M.n × Fin M.n) → (Fin M.n × Fin M.n) → Prop :=
      fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
    have hLexIrr : ∀ p, ¬ lexLt p p := by
      rintro ⟨a, b⟩ (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
    have hLexAsym : ∀ p q, lexLt p q → ¬ lexLt q p := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ (h1 | ⟨rfl, h1⟩) (h2 | ⟨heq, h2⟩)
      · exact lt_asymm h1 h2
      · subst heq; exact lt_irrefl _ h1
      · exact lt_irrefl _ h2
      · exact lt_asymm h1 h2
    have hEdges_pw : List.Pairwise lexLt edges := by
      refine (List.pairwise_flatMap.mpr ⟨?_, ?_⟩).filter _
      · intro a _
        exact List.pairwise_map.mpr
          ((List.pairwise_lt_finRange M.n).imp (fun hb => Or.inr ⟨rfl, hb⟩))
      · refine (List.pairwise_lt_finRange M.n).imp (fun ha p₁ hp₁ p₂ hp₂ => ?_)
        rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hp₂ with ⟨_, _, rfl⟩
        exact Or.inl ha
    have hEdges_nd : edges.Nodup :=
      List.nodup_iff_pairwise_ne.mpr
        (hEdges_pw.imp (fun {p q} (h : lexLt p q) (hEq : p = q) => hLexIrr p (hEq ▸ h)))
    have hOrig_nd : (kstOrigVerts M u c).Nodup := (List.nodup_finRange M.n).filter _
    rcases hKstFindFin edges hEdges_nd with ⟨hFindCut, hMemCut⟩
    rcases hKstFindFin (kstOrigVerts M u c) hOrig_nd with ⟨hFindOrig, hMemOrig⟩
    have hFindLt : ∀ {p q : Fin M.n × Fin M.n} {i j : Fin E},
        lexLt p q → kstFindFin edges p = some i → kstFindFin edges q = some j → i < j := by
      intro p q i j hpq hi hj
      have hgi : edges[i.val]'i.isLt = p := (hFindCut p i).mp hi
      have hgj : edges[j.val]'j.isLt = q := (hFindCut q j).mp hj
      exact hPairwiseGetLt lexLt edges hLexIrr hLexAsym hEdges_pw i j
        (by rw [hgi, hgj]; exact hpq)
    have hOrig_mem : ∀ v : Fin M.n, v ∈ kstOrigVerts M u c ↔ c < u v := by
      intro v; simp [kstOrigVerts, List.mem_filter, List.mem_finRange]
    have hCut_mem : ∀ ab : Fin M.n × Fin M.n, ab ∈ edges ↔
        u ab.1 < c ∧ c < u ab.2 ∧ ∃ t ∈ M.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t := by
      intro ⟨a, b⟩
      simp [edges, kstCutEdges, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange]
    have hFindCutEx : ∀ t ∈ M.tets, ∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t,
        u a < c → c < u b → ∃ i : Fin E,
          kstFindFin edges (a, b) = some i ∧ kstCutIdx M u c (a, b) = some (ι_cut i) := by
      intro t ht a ha_t b hb_t ha hb
      rcases (hMemCut (a, b)).mp ((hCut_mem (a, b)).mpr ⟨ha, hb, t, ht, ha_t, hb_t⟩) with ⟨i, hi⟩
      exact ⟨i, hi, by dsimp [kstCutIdx, edges]; rw [hi]⟩
    have hOrigIdxEx : ∀ b : Fin M.n, c < u b →
        ∃ z : Fin N_cut, kstOrigIdx M u c b = some z ∧ kstIsCut M u c z = false := by
      intro b hb
      rcases (hMemOrig b).mp ((hOrig_mem b).mpr hb) with ⟨j, hj⟩
      refine ⟨⟨E + j.val, Nat.add_lt_add_left j.isLt _⟩, by dsimp [kstOrigIdx, E, edges]; rw [hj], ?_⟩
      simp [kstIsCut, E, edges]
    let suppRaw : Fin N_cut → Finset (Fin M.n) := fun z =>
      if h : z.val < E then
        let ab := edges[z.val]'h
        {ab.1, ab.2}
      else
        have h' : z.val - E < (kstOrigVerts M u c).length := by
          have hz := z.isLt; dsimp [N_cut, kstNumVerts, E, edges] at hz h ⊢; omega
        {(kstOrigVerts M u c)[z.val - E]'h'}
    have hSupp_cut : ∀ (ab : Fin M.n × Fin M.n) (i : Fin E),
        kstFindFin edges ab = some i → suppRaw (ι_cut i) = {ab.1, ab.2} := by
      intro ab i hi
      have hget : edges[i.val]'i.isLt = ab := (hFindCut ab i).mp hi
      simp [suppRaw, ι_cut, i.isLt, hget]
    have hSupp_orig : ∀ (v : Fin M.n) (z : Fin N_cut),
        kstOrigIdx M u c v = some z → suppRaw z = {v} := by
      intro v z hz
      dsimp [kstOrigIdx] at hz
      cases hopt : kstFindFin (kstOrigVerts M u c) v with
      | none => rw [hopt] at hz; cases hz
      | some j =>
        rw [hopt] at hz
        injection hz with hz_eq
        subst hz_eq
        have hget : (kstOrigVerts M u c)[j.val]'j.isLt = v := (hFindOrig v j).mp hopt
        have hnot : ¬ (E + j.val < E) := by omega
        simp [suppRaw, E, edges, hnot, hget]

    
    obtain ⟨hRegimes⟩ :
        (∀ t ∈ M.tets,
          (kstEmitTets M u c t = [] ∧ pfgsEmitSecTris M u c t = []) ∨
          ((∃ z₀ z₁ z₂ z₃ : Fin N_cut,
              kstIsCut M u c z₀ = false ∧ kstIsCut M u c z₁ = false ∧
              kstIsCut M u c z₂ = false ∧ kstIsCut M u c z₃ = false ∧
              suppRaw z₀ ⊆ zhTetFinset t ∧ suppRaw z₁ ⊆ zhTetFinset t ∧
              suppRaw z₂ ⊆ zhTetFinset t ∧ suppRaw z₃ ⊆ zhTetFinset t ∧
              kstEmitTets M u c t = [(z₀, z₁, z₂, z₃)]) ∧
            pfgsEmitSecTris M u c t = []) ∨
          (∃ (a₀ a₁ a₂ b : Fin M.n) (e₀ e₁ e₂ : Fin E) (zb : Fin N_cut) (posPar : Bool),
            e₀ < e₁ ∧ e₁ < e₂ ∧ kstIsCut M u c zb = false ∧
            zhTetFinset t = {a₀, a₁, a₂, b} ∧
            suppRaw (ι_cut e₀) = {a₀, b} ∧ suppRaw (ι_cut e₁) = {a₁, b} ∧
            suppRaw (ι_cut e₂) = {a₂, b} ∧ suppRaw zb = {b} ∧
            pfgsEmitSecTris M u c t = [((e₀, e₁, e₂), posPar)] ∧
            kstEmitTets M u c t = [kstOrientFix (ι_cut e₀, ι_cut e₁, ι_cut e₂, zb) posPar]) ∨
          (∃ (a b₀ b₁ b₂ : Fin M.n) (e₀ e₁ e₂ : Fin E) (T₀ T₁ T₂ : Fin N_cut) (posPar : Bool),
            e₀ < e₁ ∧ e₁ < e₂ ∧
            kstIsCut M u c T₀ = false ∧ kstIsCut M u c T₁ = false ∧ kstIsCut M u c T₂ = false ∧
            zhTetFinset t = {a, b₀, b₁, b₂} ∧
            suppRaw (ι_cut e₀) = {a, b₀} ∧ suppRaw (ι_cut e₁) = {a, b₁} ∧
            suppRaw (ι_cut e₂) = {a, b₂} ∧
            suppRaw T₀ = {b₀} ∧ suppRaw T₁ = {b₁} ∧ suppRaw T₂ = {b₂} ∧
            pfgsEmitSecTris M u c t = [((e₀, e₁, e₂), posPar)] ∧
            kstEmitTets M u c t = kstPrism3 (ι_cut e₀, ι_cut e₁, ι_cut e₂) (T₀, T₁, T₂) posPar) ∨
          (∃ (a₀ a₁ b₀ b₁ : Fin M.n) (i₀₀ i₀₁ i₁₀ i₁₁ : Fin E) (B₂ T₂ : Fin N_cut) (posPar : Bool),
            i₀₀ < i₀₁ ∧ i₀₁ < i₁₀ ∧ i₁₀ < i₁₁ ∧
            kstIsCut M u c B₂ = false ∧ kstIsCut M u c T₂ = false ∧
            zhTetFinset t = {a₀, a₁, b₀, b₁} ∧
            suppRaw (ι_cut i₀₀) = {a₀, b₀} ∧ suppRaw (ι_cut i₀₁) = {a₀, b₁} ∧
            suppRaw (ι_cut i₁₀) = {a₁, b₀} ∧ suppRaw (ι_cut i₁₁) = {a₁, b₁} ∧
            suppRaw B₂ = {b₀} ∧ suppRaw T₂ = {b₁} ∧
            pfgsEmitSecTris M u c t = [((i₀₀, i₁₀, i₁₁), !posPar), ((i₀₀, i₀₁, i₁₁), posPar)] ∧
            kstEmitTets M u c t =
              kstPrism3 (ι_cut i₀₀, ι_cut i₁₀, B₂) (ι_cut i₀₁, ι_cut i₁₁, T₂) posPar)) ∧ True := by
      refine ⟨fun t ht => ?_, trivial⟩
      let A_fn := (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c) (Classical.propDecidable _))
      let Bp_fn := (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _))
      have ⟨hEmitUnf, hSecUnf⟩ :
          (kstEmitTets M u c t =
            (let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
             match A_fn, Bp_fn with
             | [], [_, _, _, _] =>
                 match kstOrigIdx M u c t.1, kstOrigIdx M u c t.2.1,
                       kstOrigIdx M u c t.2.2.1, kstOrigIdx M u c t.2.2.2 with
                 | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
                 | _, _, _, _ => []
             | [a₀, a₁, a₂], [b] =>
                 let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
                 match kstCutIdx M u c (a₀, b), kstCutIdx M u c (a₁, b),
                       kstCutIdx M u c (a₂, b), kstOrigIdx M u c b with
                 | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
                 | _, _, _, _ => []
             | [a], [b₀, b₁, b₂] =>
                 let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
                 match kstCutIdx M u c (a, b₀), kstCutIdx M u c (a, b₁), kstCutIdx M u c (a, b₂),
                       kstOrigIdx M u c b₀, kstOrigIdx M u c b₁, kstOrigIdx M u c b₂ with
                 | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                     kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
                 | _, _, _, _, _, _ => []
             | [a₀, a₁], [b₀, b₁] =>
                 let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
                 match kstCutIdx M u c (a₀, b₀), kstCutIdx M u c (a₁, b₀), kstOrigIdx M u c b₀,
                       kstCutIdx M u c (a₀, b₁), kstCutIdx M u c (a₁, b₁), kstOrigIdx M u c b₁ with
                 | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                     kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
                 | _, _, _, _, _, _ => []
             | _, _ => [])) ∧
          (pfgsEmitSecTris M u c t =
            (let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
             match A_fn, Bp_fn with
             | [a₀, a₁, a₂], [b] =>
                 let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
                 match kstFindFin edges (a₀, b), kstFindFin edges (a₁, b), kstFindFin edges (a₂, b) with
                 | some e₀, some e₁, some e₂ => [((e₀, e₁, e₂), posPar)]
                 | _, _, _ => []
             | [a], [b₀, b₁, b₂] =>
                 let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
                 match kstFindFin edges (a, b₀), kstFindFin edges (a, b₁), kstFindFin edges (a, b₂) with
                 | some e₀, some e₁, some e₂ => [((e₀, e₁, e₂), posPar)]
                 | _, _, _ => []
             | [a₀, a₁], [b₀, b₁] =>
                 let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
                 match kstFindFin edges (a₀, b₀), kstFindFin edges (a₀, b₁),
                       kstFindFin edges (a₁, b₀), kstFindFin edges (a₁, b₁) with
                 | some i₀₀, some i₀₁, some i₁₀, some i₁₁ =>
                     [((i₀₀, i₁₀, i₁₁), !posPar), ((i₀₀, i₀₁, i₁₁), posPar)]
                 | _, _, _, _ => []
             | _, _ => [])) := ⟨rfl, rfl⟩
      have hApw : A_fn.Pairwise (· < ·) := (List.pairwise_lt_finRange M.n).filter _
      have hBpw : Bp_fn.Pairwise (· < ·) := (List.pairwise_lt_finRange M.n).filter _
      have hAnd : A_fn.Nodup := (List.nodup_finRange M.n).filter _
      have hBnd : Bp_fn.Nodup := (List.nodup_finRange M.n).filter _
      have hAmem : ∀ v : Fin M.n, v ∈ A_fn ↔ v ∈ zhTetFinset t ∧ u v < c := by
        intro v; simp [A_fn, List.mem_filter, List.mem_finRange]
      have hBmem : ∀ v : Fin M.n, v ∈ Bp_fn ↔ v ∈ zhTetFinset t ∧ c < u v := by
        intro v; simp [Bp_fn, List.mem_filter, List.mem_finRange]
      have hDisj : Disjoint A_fn.toFinset Bp_fn.toFinset := by
        rw [Finset.disjoint_left]
        intro v hvA hvB
        linarith [((hAmem v).mp (List.mem_toFinset.mp hvA)).2,
                  ((hBmem v).mp (List.mem_toFinset.mp hvB)).2]
      have hUnion : A_fn.toFinset ∪ Bp_fn.toFinset = zhTetFinset t := by
        ext v; simp only [Finset.mem_union, List.mem_toFinset, hAmem, hBmem]
        exact ⟨fun h => h.elim And.left And.left, fun hv =>
          (lt_or_gt_of_ne (hNe v)).elim (fun hlt => Or.inl ⟨hv, hlt⟩) (fun hgt => Or.inr ⟨hv, hgt⟩)⟩
      have hLen : A_fn.length + Bp_fn.length = 4 := by
        rw [← List.toFinset_card_of_nodup hAnd, ← List.toFinset_card_of_nodup hBnd,
            ← Finset.card_union_of_disjoint hDisj, hUnion, hCard4_M t ht]
      rcases hListLenSum4 A_fn Bp_fn hLen with
        ⟨b₀, b₁, b₂, b₃, hA_eq, hB_eq⟩ |
        ⟨a₀, b₀, b₁, b₂, hA_eq, hB_eq⟩ |
        ⟨a₀, a₁, b₀, b₁, hA_eq, hB_eq⟩ |
        ⟨a₀, a₁, a₂, b₀, hA_eq, hB_eq⟩ |
        ⟨a₀, a₁, a₂, a₃, hA_eq, hB_eq⟩
      · have ht_all : ∀ v ∈ zhTetFinset t, c < u v := by
          intro v hv
          rw [← hUnion, hA_eq, List.toFinset_nil, Finset.empty_union, List.mem_toFinset] at hv
          exact ((hBmem v).mp hv).2
        obtain ⟨z₀, hz₀, hc₀⟩ := hOrigIdxEx t.1 (ht_all t.1 (by simp [zhTetFinset]))
        obtain ⟨z₁, hz₁, hc₁⟩ := hOrigIdxEx t.2.1 (ht_all t.2.1 (by simp [zhTetFinset]))
        obtain ⟨z₂, hz₂, hc₂⟩ := hOrigIdxEx t.2.2.1 (ht_all t.2.2.1 (by simp [zhTetFinset]))
        obtain ⟨z₃, hz₃, hc₃⟩ := hOrigIdxEx t.2.2.2 (ht_all t.2.2.2 (by simp [zhTetFinset]))
        right; left
        refine ⟨⟨z₀, z₁, z₂, z₃, hc₀, hc₁, hc₂, hc₃,
          by rw [hSupp_orig _ _ hz₀]; simp [zhTetFinset],
          by rw [hSupp_orig _ _ hz₁]; simp [zhTetFinset],
          by rw [hSupp_orig _ _ hz₂]; simp [zhTetFinset],
          by rw [hSupp_orig _ _ hz₃]; simp [zhTetFinset],
          by rw [hEmitUnf, hA_eq, hB_eq]; dsimp only; rw [hz₀, hz₁, hz₂, hz₃]⟩,
          by rw [hSecUnf, hA_eq, hB_eq]⟩
      · rw [hB_eq] at hBpw
        rcases List.pairwise_cons.mp hBpw with ⟨hb₀_lt, hBpw1⟩
        rcases List.pairwise_cons.mp hBpw1 with ⟨hb₁_lt, _⟩
        have hb01 : b₀ < b₁ := hb₀_lt b₁ (by simp)
        have hb12 : b₁ < b₂ := hb₁_lt b₂ (by simp)
        have ha_m := (hAmem a₀).mp (by rw [hA_eq]; simp)
        have hb₀_m := (hBmem b₀).mp (by rw [hB_eq]; simp)
        have hb₁_m := (hBmem b₁).mp (by rw [hB_eq]; simp)
        have hb₂_m := (hBmem b₂).mp (by rw [hB_eq]; simp)
        obtain ⟨e₀, hf₀, hc₀⟩ := hFindCutEx t ht a₀ ha_m.1 b₀ hb₀_m.1 ha_m.2 hb₀_m.2
        obtain ⟨e₁, hf₁, hc₁⟩ := hFindCutEx t ht a₀ ha_m.1 b₁ hb₁_m.1 ha_m.2 hb₁_m.2
        obtain ⟨e₂, hf₂, hc₂⟩ := hFindCutEx t ht a₀ ha_m.1 b₂ hb₂_m.1 ha_m.2 hb₂_m.2
        obtain ⟨T₀, hT₀, hT₀_f⟩ := hOrigIdxEx b₀ hb₀_m.2
        obtain ⟨T₁, hT₁, hT₁_f⟩ := hOrigIdxEx b₁ hb₁_m.2
        obtain ⟨T₂, hT₂, hT₂_f⟩ := hOrigIdxEx b₂ hb₂_m.2
        right; right; right; left
        refine ⟨a₀, b₀, b₁, b₂, e₀, e₁, e₂, T₀, T₁, T₂, _,
          hFindLt (p := (a₀, b₀)) (q := (a₀, b₁)) (Or.inr ⟨rfl, hb01⟩) hf₀ hf₁,
          hFindLt (p := (a₀, b₁)) (q := (a₀, b₂)) (Or.inr ⟨rfl, hb12⟩) hf₁ hf₂,
          hT₀_f, hT₁_f, hT₂_f,
          by rw [← hUnion, hA_eq, hB_eq]; ext x; simp [or_assoc]
             constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp),
          hSupp_cut _ _ hf₀, hSupp_cut _ _ hf₁, hSupp_cut _ _ hf₂,
          hSupp_orig _ _ hT₀, hSupp_orig _ _ hT₁, hSupp_orig _ _ hT₂,
          by rw [hSecUnf, hA_eq, hB_eq]; dsimp only; rw [hf₀, hf₁, hf₂],
          by rw [hEmitUnf, hA_eq, hB_eq]; dsimp only; rw [hc₀, hc₁, hc₂, hT₀, hT₁, hT₂]⟩
      · rw [hA_eq] at hApw; rw [hB_eq] at hBpw
        have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hApw).1 a₁ (by simp)
        have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hBpw).1 b₁ (by simp)
        have ha₀_m := (hAmem a₀).mp (by rw [hA_eq]; simp)
        have ha₁_m := (hAmem a₁).mp (by rw [hA_eq]; simp)
        have hb₀_m := (hBmem b₀).mp (by rw [hB_eq]; simp)
        have hb₁_m := (hBmem b₁).mp (by rw [hB_eq]; simp)
        obtain ⟨i₀₀, hf00, hc00⟩ := hFindCutEx t ht a₀ ha₀_m.1 b₀ hb₀_m.1 ha₀_m.2 hb₀_m.2
        obtain ⟨i₀₁, hf01, hc01⟩ := hFindCutEx t ht a₀ ha₀_m.1 b₁ hb₁_m.1 ha₀_m.2 hb₁_m.2
        obtain ⟨i₁₀, hf10, hc10⟩ := hFindCutEx t ht a₁ ha₁_m.1 b₀ hb₀_m.1 ha₁_m.2 hb₀_m.2
        obtain ⟨i₁₁, hf11, hc11⟩ := hFindCutEx t ht a₁ ha₁_m.1 b₁ hb₁_m.1 ha₁_m.2 hb₁_m.2
        obtain ⟨B₂, hB₂, hB₂_f⟩ := hOrigIdxEx b₀ hb₀_m.2
        obtain ⟨T₂, hT₂, hT₂_f⟩ := hOrigIdxEx b₁ hb₁_m.2
        right; right; right; right
        refine ⟨a₀, a₁, b₀, b₁, i₀₀, i₀₁, i₁₀, i₁₁, B₂, T₂, _,
          hFindLt (p := (a₀, b₀)) (q := (a₀, b₁)) (Or.inr ⟨rfl, hb01⟩) hf00 hf01,
          hFindLt (Or.inl ha01) hf01 hf10,
          hFindLt (p := (a₁, b₀)) (q := (a₁, b₁)) (Or.inr ⟨rfl, hb01⟩) hf10 hf11,
          hB₂_f, hT₂_f,
          by rw [← hUnion, hA_eq, hB_eq]; ext x; simp [or_assoc]
             constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp),
          hSupp_cut _ _ hf00, hSupp_cut _ _ hf01, hSupp_cut _ _ hf10, hSupp_cut _ _ hf11,
          hSupp_orig _ _ hB₂, hSupp_orig _ _ hT₂,
          by rw [hSecUnf, hA_eq, hB_eq]; dsimp only; rw [hf00, hf01, hf10, hf11],
          by rw [hEmitUnf, hA_eq, hB_eq]; dsimp only; rw [hc00, hc10, hB₂, hc01, hc11, hT₂]⟩
      · rw [hA_eq] at hApw
        rcases List.pairwise_cons.mp hApw with ⟨ha₀_lt, hApw1⟩
        rcases List.pairwise_cons.mp hApw1 with ⟨ha₁_lt, _⟩
        have ha01 : a₀ < a₁ := ha₀_lt a₁ (by simp)
        have ha12 : a₁ < a₂ := ha₁_lt a₂ (by simp)
        have ha₀_m := (hAmem a₀).mp (by rw [hA_eq]; simp)
        have ha₁_m := (hAmem a₁).mp (by rw [hA_eq]; simp)
        have ha₂_m := (hAmem a₂).mp (by rw [hA_eq]; simp)
        have hb_m := (hBmem b₀).mp (by rw [hB_eq]; simp)
        obtain ⟨e₀, hf₀, hc₀⟩ := hFindCutEx t ht a₀ ha₀_m.1 b₀ hb_m.1 ha₀_m.2 hb_m.2
        obtain ⟨e₁, hf₁, hc₁⟩ := hFindCutEx t ht a₁ ha₁_m.1 b₀ hb_m.1 ha₁_m.2 hb_m.2
        obtain ⟨e₂, hf₂, hc₂⟩ := hFindCutEx t ht a₂ ha₂_m.1 b₀ hb_m.1 ha₂_m.2 hb_m.2
        obtain ⟨zb, hzb, hzb_f⟩ := hOrigIdxEx b₀ hb_m.2
        right; right; left
        refine ⟨a₀, a₁, a₂, b₀, e₀, e₁, e₂, zb, _,
          hFindLt (Or.inl ha01) hf₀ hf₁,
          hFindLt (Or.inl ha12) hf₁ hf₂,
          hzb_f,
          by rw [← hUnion, hA_eq, hB_eq]; ext x; simp [or_assoc],
          hSupp_cut _ _ hf₀, hSupp_cut _ _ hf₁, hSupp_cut _ _ hf₂, hSupp_orig _ _ hzb,
          by rw [hSecUnf, hA_eq, hB_eq]; dsimp only; rw [hf₀, hf₁, hf₂],
          by rw [hEmitUnf, hA_eq, hB_eq]; dsimp only; rw [hc₀, hc₁, hc₂, hzb]⟩
      · left
        exact ⟨by rw [hEmitUnf, hA_eq, hB_eq], by rw [hSecUnf, hA_eq, hB_eq]⟩

    have hSingleBiU : ∀ {α β : Type} [DecidableEq β] (a : α) (g : α → Finset β),
        ({a} : Finset α).biUnion g = g a := fun _ _ => by ext x; simp

    have hSecSuppEq : ∀ t ∈ M.tets, ∀ tp ∈ pfgsEmitSecTris M u c t,
        ((triSet tp).image ι_cut).biUnion suppRaw = zhTetFinset t := by
      intro t ht tp htp
      rcases hRegimes t ht with
        ⟨_, hS⟩ | ⟨_, hS⟩ |
        ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, _, _, _, _, _, ht_eq, hs0, hs1, hs2, _, hS, _⟩ |
        ⟨a, b₀, b₁, b₂, e₀, e₁, e₂, _, _, _, _, _, _, _, _, _, ht_eq, hs0, hs1, hs2, _, _, _, hS, _⟩ |
        ⟨a₀, a₁, b₀, b₁, i₀₀, i₀₁, i₁₀, i₁₁, _, _, _, _, _, _, _, _, ht_eq,
          hs00, hs01, hs10, hs11, _, _, hS, _⟩
      · rw [hS] at htp; cases htp
      · rw [hS] at htp; cases htp
      · rw [hS] at htp; simp at htp; subst htp
        dsimp only [triSet]
        rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
            Finset.biUnion_insert, Finset.biUnion_insert, hSingleBiU,
            hs0, hs1, hs2, ht_eq]
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx => by rcases hx with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> simp,
               fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
      · rw [hS] at htp; simp at htp; subst htp
        dsimp only [triSet]
        rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
            Finset.biUnion_insert, Finset.biUnion_insert, hSingleBiU,
            hs0, hs1, hs2, ht_eq]
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx => by rcases hx with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> simp,
               fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
      · rw [hS] at htp; simp at htp
        rcases htp with rfl | rfl
        · dsimp only [triSet]
          rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
              Finset.biUnion_insert, Finset.biUnion_insert, hSingleBiU,
              hs00, hs10, hs11, ht_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx => by rcases hx with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> simp,
                 fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
        · dsimp only [triSet]
          rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
              Finset.biUnion_insert, Finset.biUnion_insert, hSingleBiU,
              hs00, hs01, hs11, ht_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx => by rcases hx with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> simp,
                 fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩

    have hEmitSuppSub : ∀ t ∈ M.tets, ∀ t' ∈ kstEmitTets M u c t,
        (zhTetFinset t').biUnion suppRaw ⊆ zhTetFinset t := by
      intro t ht t' ht'
      rw [Finset.biUnion_subset]
      rcases hRegimes t ht with
        ⟨hEm, _⟩ |
        ⟨⟨z₀, z₁, z₂, z₃, _, _, _, _, hs0, hs1, hs2, hs3, hEm⟩, _⟩ |
        ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, zb, posPar, _, _, _, ht_eq, hs0, hs1, hs2, hsb, _, hEm⟩ |
        ⟨a, b₀, b₁, b₂, e₀, e₁, e₂, T₀, T₁, T₂, posPar, _, _, _, _, _, ht_eq,
          hs0, hs1, hs2, hst0, hst1, hst2, _, hEm⟩ |
        ⟨a₀, a₁, b₀, b₁, i₀₀, i₀₁, i₁₀, i₁₁, B₂, T₂, posPar, _, _, _, _, _, ht_eq,
          hs00, hs01, hs10, hs11, hsb2, hst2, _, hEm⟩
      · rw [hEm] at ht'; cases ht'
      · rw [hEm] at ht'; simp at ht'; subst ht'
        intro z hz; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · rw [hEm] at ht'; simp at ht'; subst ht'
        rw [hOrientFixFinset, ht_eq]
        intro z hz; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          (first | rw [hs0] | rw [hs1] | rw [hs2] | rw [hsb]) <;>
          (intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢;
           first | (subst hx; simp) | (rcases hx with rfl | rfl <;> simp))
      · rw [hEm, kstPrism3] at ht'; simp at ht'
        rw [ht_eq]
        rcases ht' with rfl | rfl | rfl <;>
          (rw [hOrientFixFinset]; intro z hz;
           simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz;
           rcases hz with rfl | rfl | rfl | rfl <;>
             (first | rw [hs0] | rw [hs1] | rw [hs2] | rw [hst0] | rw [hst1] | rw [hst2]) <;>
             (intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢;
              first | (subst hx; simp) | (rcases hx with rfl | rfl <;> simp)))
      · rw [hEm, kstPrism3] at ht'; simp at ht'
        rw [ht_eq]
        rcases ht' with rfl | rfl | rfl <;>
          (rw [hOrientFixFinset]; intro z hz;
           simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz;
           rcases hz with rfl | rfl | rfl | rfl <;>
             (first | rw [hs00] | rw [hs01] | rw [hs10] | rw [hs11] | rw [hsb2] | rw [hst2]) <;>
             (intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢;
              first | (subst hx; simp) | (rcases hx with rfl | rfl <;> simp)))

    have hG1 : ∀ tp ∈ pfgsSecTris M u c, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2 := by
      intro tp htp
      rcases List.mem_flatMap.mp htp with ⟨t, ht, htp_t⟩
      rcases hRegimes t ht with
        ⟨_, hS⟩ | ⟨_, hS⟩ |
        ⟨_, _, _, _, _, _, _, _, _, h01, h12, _, _, _, _, _, _, hS, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, h01, h12, _, _, _, _, _, _, _, _, _, _, hS, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, h00_01, h01_10, h10_11, _, _, _, _, _, _, _, _, _, hS, _⟩
      · rw [hS] at htp_t; cases htp_t
      · rw [hS] at htp_t; cases htp_t
      · rw [hS] at htp_t; simp at htp_t; subst htp_t; exact ⟨h01, h12⟩
      · rw [hS] at htp_t; simp at htp_t; subst htp_t; exact ⟨h01, h12⟩
      · rw [hS] at htp_t; simp at htp_t
        rcases htp_t with rfl | rfl
        · exact ⟨lt_trans h00_01 h01_10, h10_11⟩
        · exact ⟨h00_01, lt_trans h01_10 h10_11⟩

    have hPairwiseOfNodup : ∀ {α : Type} (l : List α) (R : α → α → Prop),
        l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y) → List.Pairwise R l := by
      intro α l R
      induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons hd tl ih =>
        intro hnd hall
        rcases List.nodup_cons.mp hnd with ⟨hhd, htl⟩
        exact List.pairwise_cons.mpr
          ⟨fun y hy => hall hd (by simp) y (by simp [hy]) (fun h => hhd (h ▸ hy)),
           ih htl (fun x hx y hy hne => hall x (by simp [hx]) y (by simp [hy]) hne)⟩
    have hFilterNil : ∀ {α : Type} (l : List α) (p : α → Bool),
        (∀ x ∈ l, p x ≠ true) → l.filter p = [] := by
      intro α l p h
      induction l with
      | nil => rfl
      | cons a as ih =>
        have ha : p a = false := Bool.eq_false_iff.mpr (h a (by simp))
        simp [List.filter_cons, ha, ih (fun x hx => h x (by simp [hx]))]
    have hFilterFlatMap : ∀ {α β : Type} (l : List α) (g : α → List β) (p : β → Bool),
        (l.flatMap g).filter p = l.flatMap (fun x => (g x).filter p) := by
      intro α β l g p
      induction l with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, List.filter_append, ih]

    have hM_nd : M.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_M

    have hG2 : ((pfgsSecTris M u c).map triSet).Nodup := by
      change ((M.tets.flatMap (pfgsEmitSecTris M u c)).map triSet).Nodup
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases hRegimes t ht with
          ⟨_, hS⟩ | ⟨_, hS⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hS, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hS, _⟩ |
          ⟨_, _, _, _, i₀₀, i₀₁, i₁₀, i₁₁, _, _, _, h00_01, h01_10, h10_11,
            _, _, _, _, _, _, _, _, _, hS, _⟩
        · rw [hS]; simp
        · rw [hS]; simp
        · rw [hS]; simp
        · rw [hS]; simp
        · rw [hS, List.map_cons, List.map_singleton]
          refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
          rw [List.mem_singleton]
          intro hEq
          dsimp only [triSet] at hEq
          have hi10_in : i₁₀ ∈ ({i₀₀, i₀₁, i₁₁} : Finset (Fin E)) := by rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi10_in
          rcases hi10_in with rfl | rfl | rfl
          · exact lt_irrefl _ (lt_trans h00_01 h01_10)
          · exact lt_irrefl _ h01_10
          · exact lt_irrefl _ h10_11
      · refine hPairwiseOfNodup M.tets _ hM_nd (fun t₁ ht₁ t₂ ht₂ hne F hF₁ hF₂ => ?_)
        rcases List.mem_map.mp hF₁ with ⟨tp₁, htp₁, rfl⟩
        rcases List.mem_map.mp hF₂ with ⟨tp₂, htp₂, hEqF⟩
        apply hne
        apply hNodupMapInj M.tets zhTetFinset hNodup_M t₁ ht₁ t₂ ht₂
        rw [← hSecSuppEq t₁ ht₁ tp₁ htp₁, ← hEqF, hSecSuppEq t₂ ht₂ tp₂ htp₂]

    have hCutNeFalse : ∀ (e : Fin E) (w : Fin N_cut), kstIsCut M u c w = false → ι_cut e ≠ w :=
      fun e w hw hEq => by have hc := hCut_ι e; rw [hEq, hw] at hc; cases hc
    have hIotaNe : ∀ {e₁ e₂ : Fin E}, e₁ ≠ e₂ → ι_cut e₁ ≠ ι_cut e₂ :=
      fun hne hEq => hne (hInj_ι hEq)
    have hNotSub_of_notMem : ∀ {z : Fin N_cut} {f S : Finset (Fin N_cut)},
        z ∈ f → z ∉ S → decide (f ⊆ S) = false :=
      fun hzf hzS => decide_eq_false (fun hsub => hzS (hsub hzf))

    have hG9_each : ∀ tp ∈ pfgsSecTris M u c,
        let z₀ : Fin (kstCutMan M u c).n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
        let z₁ : Fin (kstCutMan M u c).n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
        let z₂ : Fin (kstCutMan M u c).n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
        (kstCutMan M u c).isBdryFace ({z₀, z₁, z₂} : Finset (Fin (kstCutMan M u c).n)) ∧
        ∃! t' : Fin (kstCutMan M u c).n × Fin (kstCutMan M u c).n ×
                Fin (kstCutMan M u c).n × Fin (kstCutMan M u c).n,
          t' ∈ (kstCutMan M u c).tets ∧
          ({z₀, z₁, z₂} : Finset (Fin (kstCutMan M u c).n)) ⊆ zhTetFinset t' ∧
          (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
           else zhTetHasOrientedFace t' z₀ z₁ z₂ = true) := by
      dsimp only [ZHCombMan3.isBdryFace, kstCutMan]
      intro tp htp
      let f : Finset (Fin N_cut) := {ι_cut tp.1.1, ι_cut tp.1.2.1, ι_cut tp.1.2.2}
      have hf_img : (triSet tp).image ι_cut = f := by simp [triSet, f]
      rcases hG1 tp htp with ⟨h01_tp, h12_tp⟩
      have hf_card : f.card = 3 := (hCard3Iff _ _ _).mpr
        ⟨hIotaNe (Fin.ne_of_lt h01_tp),
         hIotaNe (Fin.ne_of_lt (lt_trans h01_tp h12_tp)),
         hIotaNe (Fin.ne_of_lt h12_tp)⟩
      rcases List.mem_flatMap.mp htp with ⟨t₀, ht₀, htp_t₀⟩
      have hOther_filt : ∀ t ∈ M.tets, t ≠ t₀ →
          (kstEmitTets M u c t).filter (fun t' => decide (f ⊆ zhTetFinset t')) = [] := by
        intro t ht hne
        refine hFilterNil _ _ (fun t' ht' hdec => hne ?_)
        have hsub : f ⊆ zhTetFinset t' := of_decide_eq_true hdec
        have hSubTet : zhTetFinset t₀ ⊆ zhTetFinset t := by
          rw [← hSecSuppEq t₀ ht₀ tp htp_t₀, hf_img]
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨z, hz, hvz⟩
          exact hEmitSuppSub t ht t' ht' (Finset.mem_biUnion.mpr ⟨z, hsub hz, hvz⟩)
        have hEqTet : zhTetFinset t₀ = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le hSubTet (by rw [hCard4_M t ht, hCard4_M t₀ ht₀])
        exact hNodupMapInj M.tets zhTetFinset hNodup_M t ht t₀ ht₀ hEqTet.symm
      have hLocal_t₀ : ∃ t'₀,
          (kstEmitTets M u c t₀).filter (fun t' => decide (f ⊆ zhTetFinset t')) = [t'₀] ∧
          (if tp.2 then zhTetHasOrientedFace t'₀ (ι_cut tp.1.1) (ι_cut tp.1.2.2) (ι_cut tp.1.2.1) = true
           else zhTetHasOrientedFace t'₀ (ι_cut tp.1.1) (ι_cut tp.1.2.1) (ι_cut tp.1.2.2) = true) := by
        rcases hRegimes t₀ ht₀ with
          ⟨_, hS⟩ | ⟨_, hS⟩ |
          ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, zb, posPar, _, _, _, _, _, _, _, _, hS, hEm⟩ |
          ⟨a, b₀, b₁, b₂, e₀, e₁, e₂, T₀, T₁, T₂, posPar, h01, h12, hT₀, hT₁, hT₂,
            _, _, _, _, _, _, _, hS, hEm⟩ |
          ⟨a₀, a₁, b₀, b₁, i₀₀, i₀₁, i₁₀, i₁₁, B₂, T₂, posPar,
            h00_01, h01_10, h10_11, hB₂, hT₂, _, _, _, _, _, _, _, hS, hEm⟩
        · rw [hS] at htp_t₀; cases htp_t₀
        · rw [hS] at htp_t₀; cases htp_t₀
        · rw [hS] at htp_t₀; simp at htp_t₀; subst htp_t₀
          refine ⟨kstOrientFix (ι_cut e₀, ι_cut e₁, ι_cut e₂, zb) posPar, ?_,
            hOrientFix012 (ι_cut e₀) (ι_cut e₁) (ι_cut e₂) zb posPar⟩
          have hd : decide (f ⊆ zhTetFinset (kstOrientFix (ι_cut e₀, ι_cut e₁, ι_cut e₂, zb) posPar)) = true :=
            decide_eq_true (by
              rw [hOrientFixFinset]; intro z hz
              simp only [f, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl <;> simp)
          rw [hEm]; simp [hd]
        · rw [hS] at htp_t₀; simp at htp_t₀; subst htp_t₀
          have he02 : e₀ ≠ e₂ := Fin.ne_of_lt (lt_trans h01 h12)
          have he12 : e₁ ≠ e₂ := Fin.ne_of_lt h12
          refine ⟨kstOrientFix (ι_cut e₀, ι_cut e₁, ι_cut e₂, T₂) posPar, ?_,
            hOrientFix012 (ι_cut e₀) (ι_cut e₁) (ι_cut e₂) T₂ posPar⟩
          have hd1 : decide (f ⊆ zhTetFinset (kstOrientFix (ι_cut e₀, ι_cut e₁, ι_cut e₂, T₂) posPar)) = true :=
            decide_eq_true (by
              rw [hOrientFixFinset]; intro z hz
              simp only [f, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl <;> simp)
          have hd2 : decide (f ⊆ zhTetFinset (kstOrientFix (ι_cut e₀, ι_cut e₁, T₂, T₁) posPar)) = false :=
            hNotSub_of_notMem (z := ι_cut e₂) (by simp [f]) (by
              rw [hOrientFixFinset]
              simp [zhTetFinset, hIotaNe he02.symm, hIotaNe he12.symm,
                hCutNeFalse e₂ T₂ hT₂, hCutNeFalse e₂ T₁ hT₁])
          have hd3 : decide (f ⊆ zhTetFinset (kstOrientFix (ι_cut e₀, T₀, T₁, T₂) posPar)) = false :=
            hNotSub_of_notMem (z := ι_cut e₂) (by simp [f]) (by
              rw [hOrientFixFinset]
              simp [zhTetFinset, hIotaNe he02.symm, hCutNeFalse e₂ T₀ hT₀,
                hCutNeFalse e₂ T₁ hT₁, hCutNeFalse e₂ T₂ hT₂])
          rw [hEm, kstPrism3]
          simp [hd1, hd2, hd3]
        · rw [hS] at htp_t₀; simp at htp_t₀
          have h00_10 : i₀₀ < i₁₀ := lt_trans h00_01 h01_10
          have h01_11 : i₀₁ < i₁₁ := lt_trans h01_10 h10_11
          have h00_11 : i₀₀ < i₁₁ := lt_trans h00_10 h10_11
          rcases htp_t₀ with rfl | rfl
          · refine ⟨kstOrientFix (ι_cut i₀₀, ι_cut i₁₀, T₂, ι_cut i₁₁) posPar, ?_,
              hOrientFix013 (ι_cut i₀₀) (ι_cut i₁₀) (ι_cut i₁₁) T₂ posPar⟩
            have hd1 : decide (f ⊆ zhTetFinset (kstOrientFix (ι_cut i₀₀, ι_cut i₁₀, B₂, T₂) posPar)) = false :=
              hNotSub_of_notMem (z := ι_cut i₁₁) (by simp [f]) (by
                rw [hOrientFixFinset]
                simp [zhTetFinset, hIotaNe (Fin.ne_of_lt h00_11).symm,
                  hIotaNe (Fin.ne_of_lt h10_11).symm,
                  hCutNeFalse i₁₁ B₂ hB₂, hCutNeFalse i₁₁ T₂ hT₂])
            have hd2 : decide (f ⊆ zhTetFinset (kstOrientFix (ι_cut i₀₀, ι_cut i₁₀, T₂, ι_cut i₁₁) posPar)) = true :=
              decide_eq_true (by
                rw [hOrientFixFinset]; intro z hz
                simp only [f, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl | rfl <;> simp)
            have hd3 : decide (f ⊆ zhTetFinset (kstOrientFix (ι_cut i₀₀, ι_cut i₀₁, ι_cut i₁₁, T₂) posPar)) = false :=
              hNotSub_of_notMem (z := ι_cut i₁₀) (by simp [f]) (by
                rw [hOrientFixFinset]
                simp [zhTetFinset, hIotaNe (Fin.ne_of_lt h00_10).symm,
                  hIotaNe (Fin.ne_of_lt h01_10).symm,
                  hIotaNe (Fin.ne_of_lt h10_11), hCutNeFalse i₁₀ T₂ hT₂])
            rw [hEm, kstPrism3]
            simp [hd1, hd2, hd3]
          · refine ⟨kstOrientFix (ι_cut i₀₀, ι_cut i₀₁, ι_cut i₁₁, T₂) posPar, ?_,
              hOrientFix012 (ι_cut i₀₀) (ι_cut i₀₁) (ι_cut i₁₁) T₂ posPar⟩
            have hd1 : decide (f ⊆ zhTetFinset (kstOrientFix (ι_cut i₀₀, ι_cut i₁₀, B₂, T₂) posPar)) = false :=
              hNotSub_of_notMem (z := ι_cut i₀₁) (by simp [f]) (by
                rw [hOrientFixFinset]
                simp [zhTetFinset, hIotaNe (Fin.ne_of_lt h00_01).symm,
                  hIotaNe (Fin.ne_of_lt h01_10),
                  hCutNeFalse i₀₁ B₂ hB₂, hCutNeFalse i₀₁ T₂ hT₂])
            have hd2 : decide (f ⊆ zhTetFinset (kstOrientFix (ι_cut i₀₀, ι_cut i₁₀, T₂, ι_cut i₁₁) posPar)) = false :=
              hNotSub_of_notMem (z := ι_cut i₀₁) (by simp [f]) (by
                rw [hOrientFixFinset]
                simp [zhTetFinset, hIotaNe (Fin.ne_of_lt h00_01).symm,
                  hIotaNe (Fin.ne_of_lt h01_10), hCutNeFalse i₀₁ T₂ hT₂,
                  hIotaNe (Fin.ne_of_lt h01_11)])
            have hd3 : decide (f ⊆ zhTetFinset (kstOrientFix (ι_cut i₀₀, ι_cut i₀₁, ι_cut i₁₁, T₂) posPar)) = true :=
              decide_eq_true (by
                rw [hOrientFixFinset]; intro z hz
                simp only [f, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl | rfl <;> simp)
            rw [hEm, kstPrism3]
            simp [hd1, hd2, hd3]
      rcases hLocal_t₀ with ⟨t'₀, ht₀_filt, hOri_t₀⟩
      have hFiltAll : ((M.tets.flatMap (kstEmitTets M u c)).filter (fun t' => decide (f ⊆ zhTetFinset t'))) = [t'₀] := by
        rw [hFilterFlatMap]
        exact hFlatMapSingle M.tets hM_nd t₀ ht₀ _ t'₀ ht₀_filt hOther_filt
      have ht'₀_in_filt : t'₀ ∈ (M.tets.flatMap (kstEmitTets M u c)).filter (fun t' => decide (f ⊆ zhTetFinset t')) := by
        rw [hFiltAll]; simp
      rcases List.mem_filter.mp ht'₀_in_filt with ⟨ht'₀_mem, ht'₀_sub_b⟩
      have ht'₀_sub : f ⊆ zhTetFinset t'₀ := of_decide_eq_true ht'₀_sub_b
      refine ⟨⟨hf_card, by
        change ((M.tets.flatMap (kstEmitTets M u c)).filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1
        rw [hFiltAll]; rfl⟩, t'₀,
        ⟨ht'₀_mem, ht'₀_sub, hOri_t₀⟩, ?_⟩
      rintro t' ⟨ht'_mem, ht'_sub, _⟩
      have ht'_in : t' ∈ (M.tets.flatMap (kstEmitTets M u c)).filter (fun t'' => decide (f ⊆ zhTetFinset t'')) :=
        List.mem_filter.mpr ⟨ht'_mem, decide_eq_true ht'_sub⟩
      rw [hFiltAll] at ht'_in
      exact List.mem_singleton.mp ht'_in

    have hG9 : ∀ f : Finset (Fin (kstCutMan M u c).n),
        ((kstCutMan M u c).isBdryFace f ∧ ∀ z ∈ f, kstIsCut M u c z = true) ↔
          ∃ tp ∈ pfgsSecTris M u c,
            let z₀ : Fin (kstCutMan M u c).n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
            let z₁ : Fin (kstCutMan M u c).n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
            let z₂ : Fin (kstCutMan M u c).n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
            f = ({z₀, z₁, z₂} : Finset (Fin (kstCutMan M u c).n)) ∧
            ∃! t' : Fin (kstCutMan M u c).n × Fin (kstCutMan M u c).n ×
                    Fin (kstCutMan M u c).n × Fin (kstCutMan M u c).n,
              t' ∈ (kstCutMan M u c).tets ∧ f ⊆ zhTetFinset t' ∧
              (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
               else zhTetHasOrientedFace t' z₀ z₁ z₂ = true) := by
      dsimp only [ZHCombMan3.isBdryFace, kstCutMan]
      intro f
      constructor
      · rintro ⟨⟨hf_card, hf_len1⟩, hf_cut⟩
        have hSub2False : ∀ (a b w₁ w₂ : Fin N_cut),
            kstIsCut M u c w₁ = false → kstIsCut M u c w₂ = false →
            ¬ (f ⊆ ({a, b, w₁, w₂} : Finset (Fin N_cut))) := by
          intro a b w₁ w₂ hw₁ hw₂ hsub
          have hsub_ab : f ⊆ ({a, b} : Finset (Fin N_cut)) := by
            intro z hz
            have hzc := hf_cut z hz
            have hzw1 : z ≠ w₁ := fun h => by rw [h, hw₁] at hzc; cases hzc
            have hzw2 : z ≠ w₂ := fun h => by rw [h, hw₂] at hzc; cases hzc
            have hmem := hsub hz
            simp only [Finset.mem_insert, Finset.mem_singleton, hzw1, hzw2, or_false] at hmem
            simp [hmem]
          have hle := le_trans (Finset.card_le_card hsub_ab) (hCard2Le a b)
          omega
        have hSub1FalseEq : ∀ (z₀ z₁ z₂ w : Fin N_cut),
            kstIsCut M u c w = false →
            f ⊆ ({z₀, z₁, z₂, w} : Finset (Fin N_cut)) →
            f = ({z₀, z₁, z₂} : Finset (Fin N_cut)) := by
          intro z₀ z₁ z₂ w hw hsub
          have hsub3 : f ⊆ ({z₀, z₁, z₂} : Finset (Fin N_cut)) := by
            intro z hz
            have hzc := hf_cut z hz
            have hzw : z ≠ w := fun h => by rw [h, hw] at hzc; cases hzc
            have hmem := hsub hz
            simp only [Finset.mem_insert, Finset.mem_singleton, hzw, or_false] at hmem
            simp [hmem]
          exact Finset.eq_of_subset_of_card_le hsub3 (by rw [hf_card]; exact hCard3Le z₀ z₁ z₂)
        obtain ⟨t', ht'_filt⟩ : ∃ t', t' ∈ (M.tets.flatMap (kstEmitTets M u c)).filter (fun t' => decide (f ⊆ zhTetFinset t')) := by
          cases hL : (M.tets.flatMap (kstEmitTets M u c)).filter (fun t' => decide (f ⊆ zhTetFinset t')) with
          | nil => rw [hL] at hf_len1; simp at hf_len1
          | cons hd tl => exact ⟨hd, by simp⟩
        rcases List.mem_filter.mp ht'_filt with ⟨ht'_mem, ht'_sub_b⟩
        have hf_sub : f ⊆ zhTetFinset t' := of_decide_eq_true ht'_sub_b
        rcases List.mem_flatMap.mp ht'_mem with ⟨t, ht, ht'_em⟩
        rcases hRegimes t ht with
          ⟨hEm, _⟩ |
          ⟨⟨z₀, z₁, z₂, z₃, _, _, hc₂, hc₃, _, _, _, _, hEm⟩, _⟩ |
          ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, zb, posPar, _, _, hzb, _, _, _, _, _, hS, hEm⟩ |
          ⟨a, b₀, b₁, b₂, e₀, e₁, e₂, T₀, T₁, T₂, posPar, _, _, hT₀, hT₁, hT₂,
            _, _, _, _, _, _, _, hS, hEm⟩ |
          ⟨a₀, a₁, b₀, b₁, i₀₀, i₀₁, i₁₀, i₁₁, B₂, T₂, posPar,
            _, _, _, hB₂, hT₂, _, _, _, _, _, _, _, hS, hEm⟩
        · rw [hEm] at ht'_em; cases ht'_em
        · rw [hEm] at ht'_em; simp at ht'_em; subst ht'_em
          exact False.elim (hSub2False z₀ z₁ z₂ z₃ hc₂ hc₃ hf_sub)
        · rw [hEm] at ht'_em; simp at ht'_em; subst ht'_em
          rw [hOrientFixFinset] at hf_sub
          have hfeq := hSub1FalseEq (ι_cut e₀) (ι_cut e₁) (ι_cut e₂) zb hzb hf_sub
          have htp : ((e₀, e₁, e₂), posPar) ∈ pfgsSecTris M u c :=
            List.mem_flatMap.mpr ⟨t, ht, by rw [hS]; simp⟩
          exact ⟨((e₀, e₁, e₂), posPar), htp, hfeq, by rw [hfeq]; exact (hG9_each _ htp).2⟩
        · rw [hEm, kstPrism3] at ht'_em; simp at ht'_em
          rcases ht'_em with rfl | rfl | rfl
          · rw [hOrientFixFinset] at hf_sub
            have hfeq := hSub1FalseEq (ι_cut e₀) (ι_cut e₁) (ι_cut e₂) T₂ hT₂ hf_sub
            have htp : ((e₀, e₁, e₂), posPar) ∈ pfgsSecTris M u c :=
              List.mem_flatMap.mpr ⟨t, ht, by rw [hS]; simp⟩
            exact ⟨((e₀, e₁, e₂), posPar), htp, hfeq, by rw [hfeq]; exact (hG9_each _ htp).2⟩
          · rw [hOrientFixFinset] at hf_sub
            exact False.elim (hSub2False (ι_cut e₀) (ι_cut e₁) T₂ T₁ hT₂ hT₁ hf_sub)
          · rw [hOrientFixFinset] at hf_sub
            exact False.elim (hSub2False (ι_cut e₀) T₀ T₁ T₂ hT₁ hT₂ hf_sub)
        · rw [hEm, kstPrism3] at ht'_em; simp at ht'_em
          rcases ht'_em with rfl | rfl | rfl
          · rw [hOrientFixFinset] at hf_sub
            exact False.elim (hSub2False (ι_cut i₀₀) (ι_cut i₁₀) B₂ T₂ hB₂ hT₂ hf_sub)
          · rw [hOrientFixFinset] at hf_sub
            have hf_sub' : f ⊆ ({ι_cut i₀₀, ι_cut i₁₀, ι_cut i₁₁, T₂} : Finset (Fin N_cut)) := by
              intro z hz
              have hm := hf_sub hz
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl <;> simp
            have hfeq := hSub1FalseEq (ι_cut i₀₀) (ι_cut i₁₀) (ι_cut i₁₁) T₂ hT₂ hf_sub'
            have htp : ((i₀₀, i₁₀, i₁₁), !posPar) ∈ pfgsSecTris M u c :=
              List.mem_flatMap.mpr ⟨t, ht, by rw [hS]; simp⟩
            exact ⟨((i₀₀, i₁₀, i₁₁), !posPar), htp, hfeq, by rw [hfeq]; exact (hG9_each _ htp).2⟩
          · rw [hOrientFixFinset] at hf_sub
            have hfeq := hSub1FalseEq (ι_cut i₀₀) (ι_cut i₀₁) (ι_cut i₁₁) T₂ hT₂ hf_sub
            have htp : ((i₀₀, i₀₁, i₁₁), posPar) ∈ pfgsSecTris M u c :=
              List.mem_flatMap.mpr ⟨t, ht, by rw [hS]; simp⟩
            exact ⟨((i₀₀, i₀₁, i₁₁), posPar), htp, hfeq, by rw [hfeq]; exact (hG9_each _ htp).2⟩
      · rintro ⟨tp, htp, hfeq, _⟩
        change f = {ι_cut tp.1.1, ι_cut tp.1.2.1, ι_cut tp.1.2.2} at hfeq
        rw [hfeq]
        refine ⟨(hG9_each tp htp).1, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact hCut_ι tp.1.1
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact hCut_ι tp.1.2.1
          · exact (Finset.mem_singleton.mp hz2) ▸ hCut_ι tp.1.2.2

    exact ⟨hG1, hG2, hG9_each, hG9⟩

  
  
  
  intro M u c hFC1 hNe hIso M_cut π_cut E sec hFC1_cut _hInj_cut hBdry_cut hCutIsBdry
  have ⟨_, hNodup_M, hCard4_M, _⟩ := hFC1
  have ⟨_, hNodup_cut, hCard4_cut, _, hMult_cut, hNoClash_cut, _⟩ := hFC1_cut
  rcases hPillarS1 M u c hIso hBdry_cut with ⟨hG7, hG8⟩
  rcases hPillarS2 M u c hNodup_M hCard4_M hNe with ⟨hG1, hG2, hG9_each, hG9⟩
  let hLE : E ≤ M_cut.n := Nat.le_add_right E (kstOrigVerts M u c).length
  have hPureOrUncut : ∀ f : Finset (Fin M_cut.n), M_cut.isBdryFace f →
      (∀ z ∈ f, decide (z.val < E) = true) ∨ (∀ z ∈ f, decide (z.val < E) = false) :=
    fun f hf => (hG7 f hf).imp id And.left
  have hPureIff : ∀ f : Finset (Fin M_cut.n),
      (M_cut.isBdryFace f ∧ ∀ z ∈ f, decide (z.val < E) = true) ↔
        ∃ tp ∈ sec,
          let z₀ : Fin M_cut.n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt hLE⟩
          let z₁ : Fin M_cut.n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt hLE⟩
          let z₂ : Fin M_cut.n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt hLE⟩
          f = ({z₀, z₁, z₂} : Finset (Fin M_cut.n)) := by
    intro f
    constructor
    · intro h
      rcases (hG9 f).mp h with ⟨tp, htp, hfeq, _⟩
      exact ⟨tp, htp, hfeq⟩
    · rintro ⟨tp, htp, hfeq⟩
      dsimp only at hfeq
      exact (hG9 f).mpr ⟨tp, htp, hfeq, by rw [hfeq]; exact (hG9_each tp htp).2⟩
  rcases hPillarS3 M_cut E hLE sec hFC1_cut hCutIsBdry hPureOrUncut hG1 hG2 hPureIff with
    ⟨hG3, hG4, hG6⟩
  have hG9_each_ex : ∀ tp ∈ sec,
      let z₀ : Fin M_cut.n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt hLE⟩
      let z₁ : Fin M_cut.n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt hLE⟩
      let z₂ : Fin M_cut.n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt hLE⟩
      M_cut.isBdryFace ({z₀, z₁, z₂} : Finset (Fin M_cut.n)) ∧
      ∃ t' ∈ M_cut.tets, ({z₀, z₁, z₂} : Finset (Fin M_cut.n)) ⊆ zhTetFinset t' ∧
        (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
         else zhTetHasOrientedFace t' z₀ z₁ z₂ = true) := by
    intro tp htp
    rcases hG9_each tp htp with ⟨hbd, t', ht', _⟩
    exact ⟨hbd, t', ht'⟩
  have hPureRev : ∀ f : Finset (Fin M_cut.n),
      M_cut.isBdryFace f → (∀ z ∈ f, decide (z.val < E) = true) →
        ∃ tp ∈ sec,
          let z₀ : Fin M_cut.n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt hLE⟩
          let z₁ : Fin M_cut.n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt hLE⟩
          let z₂ : Fin M_cut.n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt hLE⟩
          f = ({z₀, z₁, z₂} : Finset (Fin M_cut.n)) :=
    fun f hf hcut => (hPureIff f).mp ⟨hf, hcut⟩
  have hG5 := hPillarS4 M_cut E hLE sec hNodup_cut hCard4_cut hMult_cut hNoClash_cut
    hPureOrUncut hG1 hG2 hG4 hG9_each_ex hPureRev
  exact ⟨hG1, hG2, hG3, hG4, hG5, hG6, hG7, hG8, hG9⟩


theorem pecs_kst_cut_fc1_and_sec_tris : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      IsFC1CombMan3 M →
      (∀ v : Fin M.n, u v ≠ c) →
      (∀ t ∈ M.tets,
        (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
        (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      (∃ w₀ ∈ M.carrier, c < pecsLinEval u w₀) →
      PFGSKstCutSpec M u c :=
by
  intro M u c hFC1 hNe hIso hWit
  have ⟨_, hNodup_M, hCard4_M, hNoOrph_M, hMult_M, hNoClash_M, _⟩ := hFC1
  obtain ⟨hTetsNe_cut, hNodup_cut, hCard4_cut, hNoOrph_cut, hRef_cut, hInj_cut, hCarr_cut, _, _⟩ :=
    ssbc_kst_carrier_bij_and_star_lift_criteria M u c hNodup_M hCard4_M hNoOrph_M hNe hWit
  obtain ⟨hMult_cut, hNoClash_cut, hBdry_cut, hCutIsBdry, hOrigBdryIff⟩ :=
    ssbc_kst_faces_bdry_and_orientation M u c hNodup_M hCard4_M hNoOrph_M hMult_M hNoClash_M hNe hIso
  have hFC1_cut : IsFC1CombMan3 (kstCutMan M u c) := by
    refine ⟨hTetsNe_cut, hNodup_cut, hCard4_cut, hNoOrph_cut, hMult_cut, hNoClash_cut, ?_⟩
    intro z
    cases hcz : kstIsCut M u c z
    · exact pecs_kst_orig_vert_links_fc1 M u c hFC1 hNe hIso
        hNodup_cut hCard4_cut hNoOrph_cut hMult_cut hRef_cut hInj_cut hBdry_cut hOrigBdryIff z hcz
    · exact pecs_kst_cut_vert_links_fc1 M u c hFC1 hNe hIso
        hNodup_cut hCard4_cut hNoOrph_cut hMult_cut hRef_cut hBdry_cut hCutIsBdry z hcz
  have hSec :=
    pecs_kst_sec_tris_and_bdry_faces_spec M u c hFC1 hNe hIso hFC1_cut hInj_cut hBdry_cut hCutIsBdry
  exact ⟨hFC1_cut, hInj_cut, hCarr_cut, hBdry_cut, hRef_cut, hSec⟩


theorem pecs_pos_refinement_bdry_subdiv_spec : ∀ (N_raw N_pos : ZHCombMan3)
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)),
      IsFC1CombMan3 N_raw →
      IsFC1CombMan3 N_pos →
      Set.InjOn π_pos N_pos.carrier →
      π_pos '' N_pos.carrier = N_raw.carrier →
      π_pos '' N_pos.bdryCarrier = N_raw.bdryCarrier →
      (∀ t' ∈ N_pos.tets, ∃ t_r ∈ N_raw.tets, pecsTetRefinesPos π_pos t' t_r) →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos :=
by
  intro N_raw N_pos π_pos hFC1_raw hFC1_pos hInj hCarr hBdry hRef
  classical

  have hSingle_nn : ∀ {n : ℕ} (v i : Fin n),
      (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n → ℝ) i := by
    intro n v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {n : ℕ} (v : Fin n),
      ∑ i : Fin n, (Pi.single v (1 : ℝ) : Fin n → ℝ) i = 1 := by
    intro n v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hvs
    refine ⟨hSingle_nn v, hSingle_sum v, fun i hi => ?_⟩
    have hne : i ≠ v := fun heq => hi (heq ▸ hvs)
    simp [Pi.single_eq_of_ne hne]

  have hSingle_inj : ∀ {n : ℕ} {u₁ u₂ : Fin n},
      (Pi.single u₁ (1 : ℝ) : Fin n → ℝ) = Pi.single u₂ (1 : ℝ) → u₁ = u₂ := by
    intro n u₁ u₂ hEq
    by_contra hne
    have hval := congrFun hEq u₁
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval

  have hSimp_exists_pos : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n s → ∃ v ∈ s, 0 < w v := by
    intro n s w ⟨hw_nn, hw_sum, hw_supp⟩
    by_contra hAll
    push_neg at hAll
    have h0 : ∑ i : Fin n, w i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases his : i ∈ s
      · exact le_antisymm (hAll i his) (hw_nn i)
      · exact hw_supp i his
    linarith

  have hSimp_mono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h => hi (hsub h))⟩

  have hSimp_closed : ∀ (n : ℕ) (s : Finset (Fin n)), IsClosed (zhSimplexCarrier n s) := by
    intro n s
    have hEq : zhSimplexCarrier n s =
        (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
        {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
        (⋂ i : Fin n, ⋂ (_ : i ∉ s), {w : Fin n → ℝ | w i = 0}) := by
      ext w
      simp [zhSimplexCarrier, and_assoc]
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter ?_
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const

  have hSimp_compact : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (hSimp_closed n s) ?_
    intro w ⟨hw_nn, hw_sum, _⟩ i _
    refine ⟨hw_nn i, ?_⟩
    rw [← hw_sum]
    exact Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i)

  have hBdry_sub_carr : ∀ (M : ZHCombMan3), M.bdryCarrier ⊆ M.carrier := by
    rintro M w ⟨f, ⟨_, hlen⟩, hwf⟩
    cases hL : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => simp [hL] at hlen
    | cons t tl =>
        have ht_filt : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by simp [hL]
        rw [List.mem_filter] at ht_filt
        have hsub : f ⊆ zhTetFinset t := of_decide_eq_true ht_filt.2
        exact ⟨t, ht_filt.1, hSimp_mono hsub hwf⟩

  have hLin_maps_simplex : ∀ {a b : ℕ} (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (s : Finset (Fin a)) (s' : Finset (Fin b)) (w : Fin a → ℝ),
      w ∈ zhSimplexCarrier a s →
      (∀ i ∈ s, L (Pi.single i 1) ∈ zhSimplexCarrier b s') →
      L w ∈ zhSimplexCarrier b s' := by
    intro a b L s s' w ⟨hw_nn, hw_sum, hw_supp⟩ hVerts
    have hw_eq : w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
      ext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases his : i ∈ s
      · simp [his]
      · simp [his, hw_supp i his]
    have hLw : L w = ∑ i ∈ s, w i • L (Pi.single i 1) := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul L (w i) (Pi.single i 1)
    have hw_sum_s : ∑ i ∈ s, w i = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ his => hw_supp i his
    rw [hLw]
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i his =>
        mul_nonneg (hw_nn i) ((hVerts i his).1 j)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ i ∈ s, ∑ j : Fin b, w i * L (Pi.single i 1) j
          = ∑ i ∈ s, w i * ∑ j : Fin b, L (Pi.single i 1) j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ s, w i * 1 :=
            Finset.sum_congr rfl fun i his => by rw [(hVerts i his).2.1]
        _ = 1 := by simp [hw_sum_s]
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i his => ?_
      simp only [Pi.smul_apply, smul_eq_mul, (hVerts i his).2.2 j hj, mul_zero]

  have hSimp_conv : ∀ {n : ℕ} {s : Finset (Fin n)} {x y : Fin n → ℝ} {α β : ℝ},
      x ∈ zhSimplexCarrier n s → y ∈ zhSimplexCarrier n s →
      0 ≤ α → 0 ≤ β → α + β = 1 →
      α • x + β • y ∈ zhSimplexCarrier n s := by
    intro n s x y α β hx hy hα hβ hαβ
    refine ⟨fun i => add_nonneg (mul_nonneg hα (hx.1 i)) (mul_nonneg hβ (hy.1 i)), ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hαβ]
    · simp [hx.2.2 i hi, hy.2.2 i hi]

  have hTriBary : ∀ {n : ℕ} (a b c : Fin n),
      let w : Fin n → ℝ :=
        (1 / 3 : ℝ) • Pi.single a 1 + (1 / 3 : ℝ) • Pi.single b 1 + (1 / 3 : ℝ) • Pi.single c 1
      w ∈ zhSimplexCarrier n {a, b, c} ∧ 0 < w a ∧ 0 < w b ∧ 0 < w c := by
    intro n a b c w
    have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i =>
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hSingle_nn a i))
        (mul_nonneg (by norm_num) (hSingle_nn b i)))
        (mul_nonneg (by norm_num) (hSingle_nn c i))
    have hw_sum : ∑ i : Fin n, w i = 1 := by
      dsimp only [w]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingle_sum]
      norm_num
    have hw_supp : ∀ i : Fin n, i ∉ ({a, b, c} : Finset (Fin n)) → w i = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hia, hib, hic⟩
      dsimp only [w]
      simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hic]
    have hwa : 0 < w a := by
      dsimp only [w]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      linarith [hSingle_nn b a, hSingle_nn c a]
    have hwb : 0 < w b := by
      dsimp only [w]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      linarith [hSingle_nn a b, hSingle_nn c b]
    have hwc : 0 < w c := by
      dsimp only [w]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      linarith [hSingle_nn a c, hSingle_nn b c]
    exact ⟨⟨hw_nn, hw_sum, hw_supp⟩, hwa, hwb, hwc⟩

  have hVert_pos_carr : ∀ u : Fin N_pos.n, Pi.single u (1 : ℝ) ∈ N_pos.carrier := by
    intro u
    obtain ⟨t', ht', hu⟩ := hFC1_pos.2.2.2.1 u
    exact ⟨t', ht', hSingle_mem hu⟩

  have hVert_raw_carr : ∀ r : Fin N_raw.n, Pi.single r (1 : ℝ) ∈ N_raw.carrier := by
    intro r
    obtain ⟨t_r, ht_r, hr⟩ := hFC1_raw.2.2.2.1 r
    exact ⟨t_r, ht_r, hSingle_mem hr⟩

  have hVert_img_univ : ∀ u : Fin N_pos.n,
      π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n Finset.univ := by
    intro u
    obtain ⟨t', ht', hu⟩ := hFC1_pos.2.2.2.1 u
    obtain ⟨t_r, _, hRef_t'⟩ := hRef t' ht'
    exact hSimp_mono (Finset.subset_univ _) (hRef_t'.1 ⟨Pi.single u 1, hSingle_mem hu, rfl⟩)

  have hSupp : ∀ {w : Fin N_pos.n → ℝ} {F : Finset (Fin N_raw.n)},
      (∀ u : Fin N_pos.n, 0 ≤ w u) →
      π_pos w ∈ zhSimplexCarrier N_raw.n F →
      ∀ u : Fin N_pos.n, 0 < w u → π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n F := by
    intro w F hw_nn hπw u hu_pos
    have hu_univ := hVert_img_univ u
    refine ⟨hu_univ.1, hu_univ.2.1, fun i hiF => ?_⟩
    have hw_eq : w = ∑ x : Fin N_pos.n, w x • Pi.single x (1 : ℝ) := by
      ext x
      simp [Finset.sum_apply, Pi.single_apply]
    have hπw_i : (π_pos w) i = ∑ x : Fin N_pos.n, w x * (π_pos (Pi.single x 1)) i := by
      conv_lhs => rw [hw_eq, map_sum]
      simp [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hzero : ∑ x : Fin N_pos.n, w x * (π_pos (Pi.single x 1)) i = 0 := by
      rw [← hπw_i]
      exact hπw.2.2 i hiF
    have hterm0 : w u * (π_pos (Pi.single u 1)) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        mul_nonneg (hw_nn x) ((hVert_img_univ x).1 i)).mp hzero u (Finset.mem_univ u)
    rcases mul_eq_zero.mp hterm0 with hwu0 | hval0
    · linarith
    · exact hval0

  have hSimp1_eq : ∀ {n : ℕ} {r : Fin n} {z : Fin n → ℝ},
      z ∈ zhSimplexCarrier n {r} → z = Pi.single r 1 := by
    intro n r z hz
    have hzr : z r = 1 := by
      rw [← hz.2.1, Finset.sum_eq_single r]
      · intro i _ hir
        exact hz.2.2 i (by simp [hir])
      · intro hr; exact absurd (Finset.mem_univ r) hr
    ext i
    by_cases hir : i = r
    · subst hir; simp [hzr]
    · rw [hz.2.2 i (by simp [hir]), Pi.single_eq_of_ne hir]

  
  have hC1 : ∀ r : Fin N_raw.n, ∃! u : Fin N_pos.n, π_pos (Pi.single u 1) = Pi.single r 1 := by
    intro r
    have hr_img : Pi.single r (1 : ℝ) ∈ π_pos '' N_pos.carrier := by
      rw [hCarr]; exact hVert_raw_carr r
    obtain ⟨w, ⟨t', ht', hw_simp⟩, hπw⟩ := hr_img
    obtain ⟨u, _, hu_pos⟩ := hSimp_exists_pos hw_simp
    have hπw_r : π_pos w ∈ zhSimplexCarrier N_raw.n {r} := by
      rw [hπw]; exact hSingle_mem (Finset.mem_singleton_self r)
    have hu_eq : π_pos (Pi.single u 1) = Pi.single r 1 :=
      hSimp1_eq (hSupp hw_simp.1 hπw_r u hu_pos)
    refine ⟨u, hu_eq, fun u' hu'_eq => ?_⟩
    exact hSingle_inj (hInj (hVert_pos_carr u') (hVert_pos_carr u) (hu'_eq.trans hu_eq.symm))

  
  have hC2 : ∀ u : Fin N_pos.n,
      Pi.single u (1 : ℝ) ∈ N_pos.bdryCarrier ↔ π_pos (Pi.single u 1) ∈ N_raw.bdryCarrier := by
    intro u
    constructor
    · intro hu
      rw [← hBdry]
      exact ⟨Pi.single u 1, hu, rfl⟩
    · intro hπu
      rw [← hBdry] at hπu
      obtain ⟨w, hw_bdry, hEq⟩ := hπu
      have hw_eq : w = Pi.single u 1 :=
        hInj (hBdry_sub_carr N_pos hw_bdry) (hVert_pos_carr u) hEq
      exact hw_eq ▸ hw_bdry

  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨a, b, c, d⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c, d} : Finset (Fin n₀)) = {a, a, c, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, c, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, a, d} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, a} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, b, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, b} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, c} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega

  have hCard3_distinct : ∀ {n₀ : ℕ} {a b c : Fin n₀},
      ({a, b, c} : Finset (Fin n₀)).card = 3 → a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro n₀ a b c h3
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c} : Finset (Fin n₀)) = {a, a, c} := by ext x; simp
      rw [← hsub] at h3
      have hle : ({a, c} : Finset (Fin n₀)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
      omega
    · have hsub : ({a, b} : Finset (Fin n₀)) = {a, b, a} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl) <;> simp
      rw [← hsub] at h3
      have hle : ({a, b} : Finset (Fin n₀)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
      omega
    · have hsub : ({a, b} : Finset (Fin n₀)) = {a, b, b} := by ext x; simp
      rw [← hsub] at h3
      have hle : ({a, b} : Finset (Fin n₀)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
      omega

  have hBdryFace_tet_unique : ∀ (M : ZHCombMan3) {F : Finset (Fin M.n)}
      {t₁ t₂ : Fin M.n × Fin M.n × Fin M.n × Fin M.n},
      M.isBdryFace F → t₁ ∈ M.tets → t₂ ∈ M.tets →
      F ⊆ zhTetFinset t₁ → F ⊆ zhTetFinset t₂ → t₁ = t₂ := by
    intro M F t₁ t₂ ⟨_, hlen⟩ ht₁ ht₂ hsub₁ hsub₂
    have hm₁ : t₁ ∈ M.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) :=
      List.mem_filter.mpr ⟨ht₁, decide_eq_true hsub₁⟩
    have hm₂ : t₂ ∈ M.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) :=
      List.mem_filter.mpr ⟨ht₂, decide_eq_true hsub₂⟩
    cases hL : M.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) with
    | nil => simp [hL] at hlen
    | cons x xs =>
        cases xs with
        | nil =>
            rw [hL, List.mem_singleton] at hm₁ hm₂
            exact hm₁.trans hm₂.symm
        | cons y ys => simp [hL] at hlen

  have hSimp2_decomp : ∀ {n : ℕ} {a b : Fin n} (hab : a ≠ b) {z : Fin n → ℝ},
      z ∈ zhSimplexCarrier n {a, b} →
      0 ≤ z b ∧ z b ≤ 1 ∧ z a = 1 - z b ∧
      z = (1 - z b) • Pi.single a (1 : ℝ) + (z b) • Pi.single b (1 : ℝ) := by
    intro n a b hab z hz
    have hsum : z a + z b = 1 := by
      have h1 : ∑ i : Fin n, z i = ∑ i ∈ ({a, b} : Finset (Fin n)), z i :=
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz.2.2 i hi).symm
      rw [hz.2.1, Finset.sum_pair hab] at h1
      exact h1.symm
    have hza : z a = 1 - z b := by linarith
    refine ⟨hz.1 b, by linarith [hz.1 a], hza, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hia : i = a
    · subst hia; simp [Pi.single_eq_same, Pi.single_eq_of_ne hab, hza]
    · by_cases hib : i = b
      · subst hib; simp [Pi.single_eq_same, Pi.single_eq_of_ne hab.symm]
      · rw [hz.2.2 i (by simp [hia, hib])]
        simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]

  have hSimp3_sum : ∀ {n : ℕ} {a b c : Fin n}
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {z : Fin n → ℝ},
      z ∈ zhSimplexCarrier n {a, b, c} → z a + z b + z c = 1 := by
    intro n a b c hab hac hbc z hz
    have h1 : ∑ i : Fin n, z i = ∑ i ∈ ({a, b, c} : Finset (Fin n)), z i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz.2.2 i hi).symm
    have ha : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
    have hb : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
    rw [hz.2.1, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton] at h1
    linarith

  have hSimp4_sum : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 → ∀ {z : Fin n → ℝ},
      z ∈ zhSimplexCarrier n (zhTetFinset t) →
      z t.1 + z t.2.1 + z t.2.2.1 + z t.2.2.2 = 1 := by
    intro n t h4 z hz
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t h4
    have h1 : ∑ i : Fin n, z i = ∑ i ∈ zhTetFinset t, z i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz.2.2 i hi).symm
    rw [hz.2.1] at h1
    dsimp only [zhTetFinset] at h1
    have hm0 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) := by simp [h01, h02, h03]
    have hm1 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin n)) := by simp [h12, h13]
    have hm2 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin n)) := by simp [h23]
    rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
      Finset.sum_singleton] at h1
    linarith

  have hUnpack_oriFace : ∀ {f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n},
      f' ∈ pfgsOrientedBdryFaces N_pos →
      N_pos.isBdryFace {f'.1, f'.2.1, f'.2.2} ∧
      ∃ (t' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) (u₃ : Fin N_pos.n),
        t' ∈ N_pos.tets ∧
        f' ∈ pfgsTetOrientedFaces t' ∧
        ({f'.1, f'.2.1, f'.2.2} : Finset (Fin N_pos.n)) ⊆ zhTetFinset t' ∧
        u₃ ∈ zhTetFinset t' ∧
        ∀ x : Fin N_pos.n → R3,
          det3Vec (x f'.2.1 - x f'.1) (x f'.2.2 - x f'.1) (x u₃ - x f'.1) =
            - det3Vec (x t'.2.1 - x t'.1) (x t'.2.2.1 - x t'.1) (x t'.2.2.2 - x t'.1) := by
    intro f' hf'
    unfold pfgsOrientedBdryFaces at hf'
    rw [List.mem_filter, List.mem_flatMap] at hf'
    obtain ⟨⟨t', ht', hf'_tet⟩, hbdry_dec⟩ := hf'
    have hbdry : N_pos.isBdryFace {f'.1, f'.2.1, f'.2.2} :=
      @of_decide_eq_true _ (Classical.propDecidable _) hbdry_dec
    refine ⟨hbdry, ?_⟩
    have hf'_cases : f' = (t'.2.1, t'.2.2.1, t'.2.2.2) ∨ f' = (t'.1, t'.2.2.2, t'.2.2.1) ∨
        f' = (t'.1, t'.2.1, t'.2.2.2) ∨ f' = (t'.1, t'.2.2.1, t'.2.1) := by
      simpa [pfgsTetOrientedFaces] using hf'_tet
    rcases hf'_cases with rfl | rfl | rfl | rfl
    · refine ⟨t', t'.1, ht', hf'_tet, ?_, by simp [zhTetFinset], fun x => ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [zhTetFinset]
      · simp only [det3Vec, PiLp.sub_apply]; ring
    · refine ⟨t', t'.2.1, ht', hf'_tet, ?_, by simp [zhTetFinset], fun x => ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [zhTetFinset]
      · simp only [det3Vec, PiLp.sub_apply]; ring
    · refine ⟨t', t'.2.2.1, ht', hf'_tet, ?_, by simp [zhTetFinset], fun x => ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [zhTetFinset]
      · simp only [det3Vec, PiLp.sub_apply]; ring
    · refine ⟨t', t'.2.2.2, ht', hf'_tet, ?_, by simp [zhTetFinset], fun x => ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [zhTetFinset]
      · simp only [det3Vec, PiLp.sub_apply]; ring

  
  have hNondeg2 : ∀ f' ∈ pfgsOrientedBdryFaces N_pos,
      ∀ S : Finset (Fin N_raw.n), S.card ≤ 2 →
      ¬ (π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆
          zhSimplexCarrier N_raw.n S) := by
    intro f' hf' S hScard hSubS
    obtain ⟨_, t', u₃, ht', _, _, _, hDet_neg⟩ := hUnpack_oriFace hf'
    obtain ⟨t_r', _, hRef_t'⟩ := hRef t' ht'
    let p : (Fin N_raw.n → ℝ) → R3 :=
      fun w => BraidClosure.mkR3 (w t_r'.2.1) (w t_r'.2.2.1) (w t_r'.2.2.2)
    let x : Fin N_pos.n → R3 := fun v => p (π_pos (Pi.single v 1))
    have hD_pos : 0 < det3Vec (x t'.2.1 - x t'.1) (x t'.2.2.1 - x t'.1) (x t'.2.2.2 - x t'.1) :=
      hRef_t'.2
    have hNeg : det3Vec (x f'.2.1 - x f'.1) (x f'.2.2 - x f'.1) (x u₃ - x f'.1) < 0 := by
      rw [hDet_neg x]; linarith
    have hz0 : π_pos (Pi.single f'.1 1) ∈ zhSimplexCarrier N_raw.n S :=
      hSubS ⟨Pi.single f'.1 1, hSingle_mem (by simp), rfl⟩
    have hz1 : π_pos (Pi.single f'.2.1 1) ∈ zhSimplexCarrier N_raw.n S :=
      hSubS ⟨Pi.single f'.2.1 1, hSingle_mem (by simp), rfl⟩
    have hz2 : π_pos (Pi.single f'.2.2 1) ∈ zhSimplexCarrier N_raw.n S :=
      hSubS ⟨Pi.single f'.2.2 1, hSingle_mem (by simp), rfl⟩
    obtain ⟨s₀, hs₀_S, _⟩ := hSimp_exists_pos hz0
    have hErase_le1 : (S.erase s₀).card ≤ 1 := by
      have hc := Finset.card_erase_of_mem hs₀_S
      omega
    have hex_line : ∃ s₁ : Fin N_raw.n, ∀ z ∈ zhSimplexCarrier N_raw.n S,
        ∃ c : ℝ, z = (1 - c) • Pi.single s₀ (1 : ℝ) + c • Pi.single s₁ (1 : ℝ) := by
      by_cases hne : (S.erase s₀).Nonempty
      · obtain ⟨s₁, hs₁⟩ := hne
        have hs₀₁ : s₀ ≠ s₁ := (Finset.mem_erase.mp hs₁).1.symm
        have hS_sub : S ⊆ {s₀, s₁} := by
          intro i hi
          by_cases his₀ : i = s₀
          · simp [his₀]
          · have hi_er : i ∈ S.erase s₀ := Finset.mem_erase.mpr ⟨his₀, hi⟩
            have his₁ : i = s₁ := Finset.card_le_one.mp hErase_le1 i hi_er s₁ hs₁
            simp [his₁]
        refine ⟨s₁, fun z hz => ⟨z s₁, ?_⟩⟩
        exact (hSimp2_decomp hs₀₁ (hSimp_mono hS_sub hz)).2.2.2
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hS_sub : S ⊆ {s₀} := by
          intro i hi
          by_cases his₀ : i = s₀
          · simp [his₀]
          · have hi_er : i ∈ S.erase s₀ := Finset.mem_erase.mpr ⟨his₀, hi⟩
            rw [hne] at hi_er
            exact absurd hi_er (Finset.notMem_empty i)
        refine ⟨s₀, fun z hz => ⟨0, ?_⟩⟩
        rw [hSimp1_eq (hSimp_mono hS_sub hz)]
        simp
    obtain ⟨s₁, hLine⟩ := hex_line
    obtain ⟨c₀, hc₀⟩ := hLine _ hz0
    obtain ⟨c₁, hc₁⟩ := hLine _ hz1
    obtain ⟨c₂, hc₂⟩ := hLine _ hz2
    let d_S : R3 := p (Pi.single s₁ 1) - p (Pi.single s₀ 1)
    have hp_diff : ∀ (z w : Fin N_raw.n → ℝ) (cz cw : ℝ),
        z = (1 - cz) • Pi.single s₀ (1 : ℝ) + cz • Pi.single s₁ (1 : ℝ) →
        w = (1 - cw) • Pi.single s₀ (1 : ℝ) + cw • Pi.single s₁ (1 : ℝ) →
        p z - p w = (cz - cw) • d_S := by
      intro z w cz cw hz_eq hw_eq
      ext k
      fin_cases k <;> {
        simp [p, d_S, BraidClosure.mkR3, hz_eq, hw_eq]
        ring
      }
    have hx10 : x f'.2.1 - x f'.1 = (c₁ - c₀) • d_S := hp_diff _ _ c₁ c₀ hc₁ hc₀
    have hx20 : x f'.2.2 - x f'.1 = (c₂ - c₀) • d_S := hp_diff _ _ c₂ c₀ hc₂ hc₀
    have hDet0 : det3Vec (x f'.2.1 - x f'.1) (x f'.2.2 - x f'.1) (x u₃ - x f'.1) = 0 := by
      rw [hx10, hx20]
      simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
      ring
    linarith

  
  have hDet2D : ∀ (r₀ r₁ r₂ : Fin N_raw.n)
      (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n),
      N_raw.isBdryFace {r₀, r₁, r₂} →
      t_r ∈ N_raw.tets →
      zhTetHasOrientedFace t_r r₀ r₁ r₂ = true →
      ∀ f' ∈ pfgsOrientedBdryFaces N_pos,
        (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂}) →
        let q := fun x : Fin N_pos.n =>
          ((π_pos (Pi.single x 1)) r₁, (π_pos (Pi.single x 1)) r₂)
        0 < ((q f'.2.1).1 - (q f'.1).1) * ((q f'.2.2).2 - (q f'.1).2) -
            ((q f'.2.1).2 - (q f'.1).2) * ((q f'.2.2).1 - (q f'.1).1) := by
    intro r₀ r₁ r₂ t_r hBdryF ht_r hOri f' hf' hVertsF q
    obtain ⟨_, t', u₃, ht', _, hf'_sub_t', hu₃_t', hDet_neg⟩ := hUnpack_oriFace hf'
    obtain ⟨t_r', ht_r', hRef_t'⟩ := hRef t' ht'
    have hSub_inter : π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆
        zhSimplexCarrier N_raw.n ({r₀, r₁, r₂} ∩ zhTetFinset t_r') := by
      rintro _ ⟨w, hw, rfl⟩
      have hw_F : π_pos w ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := by
        refine hLin_maps_simplex π_pos {f'.1, f'.2.1, f'.2.2} {r₀, r₁, r₂} w hw ?_
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact hVertsF _ (by simp)
      have hw_tr' : π_pos w ∈ zhSimplexCarrier N_raw.n (zhTetFinset t_r') :=
        hRef_t'.1 ⟨w, hSimp_mono hf'_sub_t' hw, rfl⟩
      exact ⟨hw_F.1, hw_F.2.1, fun i hi => by
        rw [Finset.mem_inter, not_and_or] at hi
        rcases hi with hi1 | hi2
        · exact hw_F.2.2 i hi1
        · exact hw_tr'.2.2 i hi2⟩
    have hCard_inter_gt2 : ¬ (({r₀, r₁, r₂} ∩ zhTetFinset t_r').card ≤ 2) :=
      fun hle => hNondeg2 f' hf' _ hle hSub_inter
    have hInter_eq : ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ∩ zhTetFinset t_r' = {r₀, r₁, r₂} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by have := hBdryF.1; omega)
    have hF_sub_tr' : ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ⊆ zhTetFinset t_r' := by
      rw [← hInter_eq]; exact Finset.inter_subset_right
    unfold zhTetHasOrientedFace zhEvenCycle3 at hOri
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hOri
    have hF_sub_tr : ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ⊆ zhTetFinset t_r := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hOri with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
          (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
          (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
          (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        (rcases hv with rfl | rfl | rfl <;> simp [zhTetFinset])
    have htr_eq : t_r' = t_r := hBdryFace_tet_unique N_raw hBdryF ht_r' ht_r hF_sub_tr' hF_sub_tr
    subst t_r'
    have h4_tr : (zhTetFinset t_r).card = 4 := hFC1_raw.2.2.1 t_r ht_r
    rcases t_r with ⟨v₀, v₁, v₂, v₃⟩
    obtain ⟨hv01, hv02, hv03, hv12, hv13, hv23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4_tr
    dsimp only at hv01 hv02 hv03 hv12 hv13 hv23 hOri
    let z₀ := π_pos (Pi.single f'.1 1)
    let z₁ := π_pos (Pi.single f'.2.1 1)
    let z₂ := π_pos (Pi.single f'.2.2 1)
    let z₃ := π_pos (Pi.single u₃ 1)
    have hz₀_F : z₀ ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := hVertsF f'.1 (by simp)
    have hz₁_F : z₁ ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := hVertsF f'.2.1 (by simp)
    have hz₂_F : z₂ ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := hVertsF f'.2.2 (by simp)
    have hz₀_tr : z₀ ∈ zhSimplexCarrier N_raw.n (zhTetFinset (v₀, v₁, v₂, v₃)) :=
      hSimp_mono hF_sub_tr hz₀_F
    have hz₁_tr : z₁ ∈ zhSimplexCarrier N_raw.n (zhTetFinset (v₀, v₁, v₂, v₃)) :=
      hSimp_mono hF_sub_tr hz₁_F
    have hz₂_tr : z₂ ∈ zhSimplexCarrier N_raw.n (zhTetFinset (v₀, v₁, v₂, v₃)) :=
      hSimp_mono hF_sub_tr hz₂_F
    have hz₃_tr : z₃ ∈ zhSimplexCarrier N_raw.n (zhTetFinset (v₀, v₁, v₂, v₃)) :=
      hRef_t'.1 ⟨Pi.single u₃ 1, hSingle_mem hu₃_t', rfl⟩
    have hs₀ := hSimp4_sum (v₀, v₁, v₂, v₃) h4_tr hz₀_tr
    have hs₁ := hSimp4_sum (v₀, v₁, v₂, v₃) h4_tr hz₁_tr
    have hs₂ := hSimp4_sum (v₀, v₁, v₂, v₃) h4_tr hz₂_tr
    have hs₃ := hSimp4_sum (v₀, v₁, v₂, v₃) h4_tr hz₃_tr
    dsimp only at hs₀ hs₁ hs₂ hs₃
    have ha₀ : z₀ v₀ = 1 - z₀ v₁ - z₀ v₂ - z₀ v₃ := by linarith
    have ha₁ : z₁ v₀ = 1 - z₁ v₁ - z₁ v₂ - z₁ v₃ := by linarith
    have ha₂ : z₂ v₀ = 1 - z₂ v₁ - z₂ v₂ - z₂ v₃ := by linarith
    have ha₃ : z₃ v₀ = 1 - z₃ v₁ - z₃ v₂ - z₃ v₃ := by linarith
    let p : (Fin N_raw.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w v₁) (w v₂) (w v₃)
    let x : Fin N_pos.n → R3 := fun v => p (π_pos (Pi.single v 1))
    let negD_val : ℝ :=
      (z₁ v₁ - z₀ v₁) * ((z₂ v₂ - z₀ v₂) * (z₃ v₃ - z₀ v₃) - (z₂ v₃ - z₀ v₃) * (z₃ v₂ - z₀ v₂)) -
      (z₁ v₂ - z₀ v₂) * ((z₂ v₁ - z₀ v₁) * (z₃ v₃ - z₀ v₃) - (z₂ v₃ - z₀ v₃) * (z₃ v₁ - z₀ v₁)) +
      (z₁ v₃ - z₀ v₃) * ((z₂ v₁ - z₀ v₁) * (z₃ v₂ - z₀ v₂) - (z₂ v₂ - z₀ v₂) * (z₃ v₁ - z₀ v₁))
    have hD_pos : 0 < det3Vec (x t'.2.1 - x t'.1) (x t'.2.2.1 - x t'.1) (x t'.2.2.2 - x t'.1) :=
      hRef_t'.2
    have hnegD_eq : det3Vec (x f'.2.1 - x f'.1) (x f'.2.2 - x f'.1) (x u₃ - x f'.1) = negD_val := by
      simp [det3Vec, x, p, BraidClosure.mkR3, z₀, z₁, z₂, z₃, negD_val]
    have hnegD_lt : negD_val < 0 := by linarith [hDet_neg x]
    have hPos_of_mul : ∀ {A B : ℝ}, 0 ≤ B → A * B + negD_val = 0 → 0 < A := by
      intro A B hB hsum
      by_contra hle
      push_neg at hle
      have hnp : A * B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hB
      linarith
    change 0 < (z₁ r₁ - z₀ r₁) * (z₂ r₂ - z₀ r₂) - (z₁ r₂ - z₀ r₂) * (z₂ r₁ - z₀ r₁)
    rcases hOri with ((hB1 | hB2) | hB3) | hB4
    · rcases hB1 with ⟨hr0, hr1, hr2⟩ | ⟨hr0, hr1, hr2⟩ | ⟨hr0, hr1, hr2⟩ <;> {
        rw [hr0, hr1, hr2] at hz₀_F hz₁_F hz₂_F
        rw [hr1, hr2]
        have hz0_0 : z₀ v₀ = 0 := hz₀_F.2.2 v₀ (by simp [hv01, hv02, hv03])
        have hz1_0 : z₁ v₀ = 0 := hz₁_F.2.2 v₀ (by simp [hv01, hv02, hv03])
        have hz2_0 : z₂ v₀ = 0 := hz₂_F.2.2 v₀ (by simp [hv01, hv02, hv03])
        have hb₀ : z₀ v₁ = 1 - z₀ v₂ - z₀ v₃ := by linarith
        have hb₁ : z₁ v₁ = 1 - z₁ v₂ - z₁ v₃ := by linarith
        have hb₂ : z₂ v₁ = 1 - z₂ v₂ - z₂ v₃ := by linarith
        refine hPos_of_mul (hz₃_tr.1 v₀) ?_
        dsimp only [negD_val]
        rw [ha₃, hb₀, hb₁, hb₂]
        ring
      }
    · rcases hB2 with ⟨hr0, hr1, hr2⟩ | ⟨hr0, hr1, hr2⟩ | ⟨hr0, hr1, hr2⟩ <;> {
        rw [hr0, hr1, hr2] at hz₀_F hz₁_F hz₂_F
        rw [hr1, hr2]
        have hb₀ : z₀ v₁ = 0 := hz₀_F.2.2 v₁ (by simp [hv01.symm, hv12, hv13])
        have hb₁ : z₁ v₁ = 0 := hz₁_F.2.2 v₁ (by simp [hv01.symm, hv12, hv13])
        have hb₂ : z₂ v₁ = 0 := hz₂_F.2.2 v₁ (by simp [hv01.symm, hv12, hv13])
        refine hPos_of_mul (hz₃_tr.1 v₁) ?_
        dsimp only [negD_val]
        try rw [ha₀]
        try rw [ha₁]
        try rw [ha₂]
        rw [hb₀, hb₁, hb₂]
        ring
      }
    · rcases hB3 with ⟨hr0, hr1, hr2⟩ | ⟨hr0, hr1, hr2⟩ | ⟨hr0, hr1, hr2⟩ <;> {
        rw [hr0, hr1, hr2] at hz₀_F hz₁_F hz₂_F
        rw [hr1, hr2]
        have hc₀ : z₀ v₂ = 0 := hz₀_F.2.2 v₂ (by simp [hv02.symm, hv12.symm, hv23])
        have hc₁ : z₁ v₂ = 0 := hz₁_F.2.2 v₂ (by simp [hv02.symm, hv12.symm, hv23])
        have hc₂ : z₂ v₂ = 0 := hz₂_F.2.2 v₂ (by simp [hv02.symm, hv12.symm, hv23])
        refine hPos_of_mul (hz₃_tr.1 v₂) ?_
        dsimp only [negD_val]
        try rw [ha₀]
        try rw [ha₁]
        try rw [ha₂]
        rw [hc₀, hc₁, hc₂]
        ring
      }
    · rcases hB4 with ⟨hr0, hr1, hr2⟩ | ⟨hr0, hr1, hr2⟩ | ⟨hr0, hr1, hr2⟩ <;> {
        rw [hr0, hr1, hr2] at hz₀_F hz₁_F hz₂_F
        rw [hr1, hr2]
        have hd₀ : z₀ v₃ = 0 := hz₀_F.2.2 v₃ (by simp [hv03.symm, hv13.symm, hv23.symm])
        have hd₁ : z₁ v₃ = 0 := hz₁_F.2.2 v₃ (by simp [hv03.symm, hv13.symm, hv23.symm])
        have hd₂ : z₂ v₃ = 0 := hz₂_F.2.2 v₃ (by simp [hv03.symm, hv13.symm, hv23.symm])
        refine hPos_of_mul (hz₃_tr.1 v₃) ?_
        dsimp only [negD_val]
        try rw [ha₀]
        try rw [ha₁]
        try rw [ha₂]
        rw [hd₀, hd₁, hd₂]
        ring
      }

  
  have hAssignEx : ∀ f' ∈ pfgsOrientedBdryFaces N_pos,
      ∃ F_r : Finset (Fin N_raw.n),
        N_raw.isBdryFace F_r ∧
        π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆
          zhSimplexCarrier N_raw.n F_r := by
    intro f' hf'
    have hbdry_f' : N_pos.isBdryFace {f'.1, f'.2.1, f'.2.2} := (hUnpack_oriFace hf').1
    obtain ⟨hb_simp, hb1, hb2, hb3⟩ := hTriBary f'.1 f'.2.1 f'.2.2
    let b := (1 / 3 : ℝ) • Pi.single f'.1 1 + (1 / 3 : ℝ) • Pi.single f'.2.1 1 +
      (1 / 3 : ℝ) • Pi.single f'.2.2 1
    have hb_bdry : b ∈ N_pos.bdryCarrier := ⟨{f'.1, f'.2.1, f'.2.2}, hbdry_f', hb_simp⟩
    have hπb_bdry : π_pos b ∈ N_raw.bdryCarrier := by
      rw [← hBdry]; exact ⟨b, hb_bdry, rfl⟩
    obtain ⟨F_r, hFr_bdry, hπb_Fr⟩ := hπb_bdry
    refine ⟨F_r, hFr_bdry, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    refine hLin_maps_simplex π_pos {f'.1, f'.2.1, f'.2.2} F_r w hw ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hSupp hb_simp.1 hπb_Fr f'.1 hb1
    · exact hSupp hb_simp.1 hπb_Fr f'.2.1 hb2
    · exact hSupp hb_simp.1 hπb_Fr f'.2.2 hb3

  have hC3 : ∀ f' ∈ pfgsOrientedBdryFaces N_pos,
      ∃! F_r : Finset (Fin N_raw.n),
        N_raw.isBdryFace F_r ∧
        π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆
          zhSimplexCarrier N_raw.n F_r := by
    intro f' hf'
    obtain ⟨F_r, hFr_bdry, hFr_sub⟩ := hAssignEx f' hf'
    refine ⟨F_r, ⟨hFr_bdry, hFr_sub⟩, fun F₂ ⟨hF₂_bdry, hF₂_sub⟩ => ?_⟩
    have hSub_inter : π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆
        zhSimplexCarrier N_raw.n (F_r ∩ F₂) := by
      rintro y hy
      have hy1 := hFr_sub hy
      have hy2 := hF₂_sub hy
      exact ⟨hy1.1, hy1.2.1, fun i hi => by
        rw [Finset.mem_inter, not_and_or] at hi
        rcases hi with h1 | h2
        · exact hy1.2.2 i h1
        · exact hy2.2.2 i h2⟩
    have hgt2 : ¬ ((F_r ∩ F₂).card ≤ 2) := fun hle => hNondeg2 f' hf' _ hle hSub_inter
    have hEq1 : F_r ∩ F₂ = F_r :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by have := hFr_bdry.1; omega)
    have hEq2 : F_r ∩ F₂ = F₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := hF₂_bdry.1; omega)
    exact hEq2.symm.trans hEq1

  
  have hFaceCover : ∀ (r₀ r₁ r₂ : Fin N_raw.n),
      N_raw.isBdryFace {r₀, r₁, r₂} →
      zhSimplexCarrier N_raw.n {r₀, r₁, r₂} =
        ⋃ f' ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f =>
          @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
            (Classical.propDecidable _)),
          π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} := by
    intro r₀ r₁ r₂ hBdryF
    let subL := (pfgsOrientedBdryFaces N_pos).filter (fun f =>
      @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
        (Classical.propDecidable _))
    let U : Set (Fin N_raw.n → ℝ) :=
      ⋃ f' ∈ subL, π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2}
    change zhSimplexCarrier N_raw.n {r₀, r₁, r₂} = U
    have hU_sub : U ⊆ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := by
      rintro _ ⟨_, ⟨f', rfl⟩, _, ⟨hf'_mem, rfl⟩, w, hw, rfl⟩
      have hf'_verts : ∀ x ∈ [f'.1, f'.2.1, f'.2.2],
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf'_mem).2
      refine hLin_maps_simplex π_pos {f'.1, f'.2.1, f'.2.2} {r₀, r₁, r₂} w hw ?_
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hf'_verts _ (by simp)
    have hRelInt_sub : ∀ z ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂},
        0 < z r₀ → 0 < z r₁ → 0 < z r₂ → z ∈ U := by
      intro z hz hzr0 hzr1 hzr2
      have hz_bdry : z ∈ π_pos '' N_pos.bdryCarrier := by
        rw [hBdry]; exact ⟨{r₀, r₁, r₂}, hBdryF, hz⟩
      obtain ⟨w, ⟨G, hG_bdry, hw_G⟩, hπw⟩ := hz_bdry
      have ht'_ex : ∃ t' ∈ N_pos.tets, G ⊆ zhTetFinset t' := by
        have hlen := hG_bdry.2
        cases hL : N_pos.tets.filter (fun t => decide (G ⊆ zhTetFinset t)) with
        | nil => simp [hL] at hlen
        | cons t' tl =>
            have hm : t' ∈ N_pos.tets.filter (fun t => decide (G ⊆ zhTetFinset t)) := by simp [hL]
            rw [List.mem_filter] at hm
            exact ⟨t', hm.1, of_decide_eq_true hm.2⟩
      obtain ⟨t', ht', hG_sub_t'⟩ := ht'_ex
      have h4_t' : (zhTetFinset t').card = 4 := hFC1_pos.2.2.1 t' ht'
      have hNotAll : ¬ (t'.1 ∈ G ∧ t'.2.1 ∈ G ∧ t'.2.2.1 ∈ G ∧ t'.2.2.2 ∈ G) := by
        rintro ⟨hm0, hm1, hm2, hm3⟩
        have ht'_sub_G : zhTetFinset t' ⊆ G := by
          intro v hv
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> assumption
        have hle := Finset.card_le_card ht'_sub_G
        have hG3 := hG_bdry.1
        omega
      have hex_f' : ∃ f' ∈ pfgsTetOrientedFaces t',
          ({f'.1, f'.2.1, f'.2.2} : Finset (Fin N_pos.n)) = G := by
        have hCases : t'.1 ∉ G ∨ t'.2.1 ∉ G ∨ t'.2.2.1 ∉ G ∨ t'.2.2.2 ∉ G := by
          by_cases h0 : t'.1 ∈ G
          · by_cases h1 : t'.2.1 ∈ G
            · by_cases h2 : t'.2.2.1 ∈ G
              · by_cases h3 : t'.2.2.2 ∈ G
                · exact absurd ⟨h0, h1, h2, h3⟩ hNotAll
                · exact Or.inr (Or.inr (Or.inr h3))
              · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inl h1)
          · exact Or.inl h0
        have hCard_triple : ∀ a b c : Fin N_pos.n, ({a, b, c} : Finset (Fin N_pos.n)).card ≤ 3 :=
          fun a b c => le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        rcases hCases with hn0 | hn1 | hn2 | hn3
        · refine ⟨(t'.2.1, t'.2.2.1, t'.2.2.2), by simp [pfgsTetOrientedFaces], ?_⟩
          symm
          refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [hG_bdry.1]; exact hCard_triple _ _ _)
          have hvt := hG_sub_t' hv
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hvt
          rcases hvt with rfl | rfl | rfl | rfl
          · exact absurd hv hn0
          · simp
          · simp
          · simp
        · refine ⟨(t'.1, t'.2.2.2, t'.2.2.1), by simp [pfgsTetOrientedFaces], ?_⟩
          symm
          refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [hG_bdry.1]; exact hCard_triple _ _ _)
          have hvt := hG_sub_t' hv
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hvt
          rcases hvt with rfl | rfl | rfl | rfl
          · simp
          · exact absurd hv hn1
          · simp
          · simp
        · refine ⟨(t'.1, t'.2.1, t'.2.2.2), by simp [pfgsTetOrientedFaces], ?_⟩
          symm
          refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [hG_bdry.1]; exact hCard_triple _ _ _)
          have hvt := hG_sub_t' hv
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hvt
          rcases hvt with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hv hn2
          · simp
        · refine ⟨(t'.1, t'.2.2.1, t'.2.1), by simp [pfgsTetOrientedFaces], ?_⟩
          symm
          refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [hG_bdry.1]; exact hCard_triple _ _ _)
          have hvt := hG_sub_t' hv
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hvt
          rcases hvt with rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hv hn3
      obtain ⟨f', hf'_tet, hf'_G⟩ := hex_f'
      have hf'_ori : f' ∈ pfgsOrientedBdryFaces N_pos := by
        unfold pfgsOrientedBdryFaces
        rw [List.mem_filter]
        refine ⟨List.mem_flatMap.mpr ⟨t', ht', hf'_tet⟩, ?_⟩
        exact @decide_eq_true _ (Classical.propDecidable _) (hf'_G.symm ▸ hG_bdry)
      obtain ⟨F_r, hFr_bdry, hFr_sub⟩ := hAssignEx f' hf'_ori
      have hw_f' : w ∈ zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} := hf'_G ▸ hw_G
      have hz_Fr : z ∈ zhSimplexCarrier N_raw.n F_r := by
        rw [← hπw]; exact hFr_sub ⟨w, hw_f', rfl⟩
      have hF0_sub_Fr : ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ⊆ F_r := by
        intro r hr
        by_contra hnr
        have hz0_r : z r = 0 := hz_Fr.2.2 r hnr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> linarith
      have hFr_eq : F_r = {r₀, r₁, r₂} :=
        (Finset.eq_of_subset_of_card_le hF0_sub_Fr (by rw [hFr_bdry.1, hBdryF.1])).symm
      subst hFr_eq
      have hf'_subL : f' ∈ subL := by
        refine List.mem_filter.mpr ⟨hf'_ori, @decide_eq_true _ (Classical.propDecidable _) ?_⟩
        intro x hx
        have hx_in : x ∈ ({f'.1, f'.2.1, f'.2.2} : Finset (Fin N_pos.n)) := by
          simp at hx; rcases hx with rfl | rfl | rfl <;> simp
        exact hFr_sub ⟨Pi.single x 1, hSingle_mem hx_in, rfl⟩
      exact Set.mem_biUnion hf'_subL ⟨w, hw_f', hπw⟩
    have hU_closed : IsClosed U := by
      have hU_eq : U = ⋃ f' ∈ subL.toFinset,
          π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} := by
        ext y; simp [U]
      rw [hU_eq]
      exact (subL.toFinset.finite_toSet.isCompact_biUnion fun f' _ =>
        (hSimp_compact N_pos.n {f'.1, f'.2.1, f'.2.2}).image
          π_pos.continuous_of_finiteDimensional).isClosed
    refine Set.Subset.antisymm (fun y hy => ?_) hU_sub
    by_contra hy_not
    obtain ⟨hb₀_simp, hb₀_0, hb₀_1, hb₀_2⟩ := hTriBary r₀ r₁ r₂
    let b₀ := (1 / 3 : ℝ) • Pi.single r₀ 1 + (1 / 3 : ℝ) • Pi.single r₁ 1 +
      (1 / 3 : ℝ) • Pi.single r₂ 1
    let g : ℝ → (Fin N_raw.n → ℝ) := fun t => (1 - t) • y + t • b₀
    have hg_cont : Continuous g :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hOpen_pre : IsOpen (g ⁻¹' Uᶜ) := hU_closed.isOpen_compl.preimage hg_cont
    have h0_mem : (0 : ℝ) ∈ g ⁻¹' Uᶜ := by
      change g 0 ∉ U
      have hg0 : g 0 = y := by dsimp [g]; simp
      rwa [hg0]
    obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_pre 0 h0_mem
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hgt_not : g t ∉ U := hBall ht_ball
    have hgt_simp : g t ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} :=
      hSimp_conv hy hb₀_simp (by linarith) (le_of_lt ht_pos) (by ring)
    have hgt_r0 : 0 < g t r₀ := by
      dsimp [g]; nlinarith [hy.1 r₀]
    have hgt_r1 : 0 < g t r₁ := by
      dsimp [g]; nlinarith [hy.1 r₁]
    have hgt_r2 : 0 < g t r₂ := by
      dsimp [g]; nlinarith [hy.1 r₂]
    exact hgt_not (hRelInt_sub (g t) hgt_simp hgt_r0 hgt_r1 hgt_r2)

  have hC4 : ∀ (r₀ r₁ r₂ : Fin N_raw.n)
      (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n),
      N_raw.isBdryFace {r₀, r₁, r₂} →
      t_r ∈ N_raw.tets →
      zhTetHasOrientedFace t_r r₀ r₁ r₂ = true →
      (zhSimplexCarrier N_raw.n {r₀, r₁, r₂} =
        ⋃ f' ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f =>
          @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
            (Classical.propDecidable _)),
          π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2}) ∧
      (∀ f' ∈ pfgsOrientedBdryFaces N_pos,
        (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂}) →
        let q := fun x : Fin N_pos.n =>
          ((π_pos (Pi.single x 1)) r₁, (π_pos (Pi.single x 1)) r₂)
        0 < ((q f'.2.1).1 - (q f'.1).1) * ((q f'.2.2).2 - (q f'.1).2) -
            ((q f'.2.1).2 - (q f'.1).2) * ((q f'.2.2).1 - (q f'.1).1)) :=
    fun r₀ r₁ r₂ t_r hBdryF ht_r hOri =>
      ⟨hFaceCover r₀ r₁ r₂ hBdryF, hDet2D r₀ r₁ r₂ t_r hBdryF ht_r hOri⟩

  
  have hC5 : ∀ (r₀ r₁ r₂ : Fin N_raw.n)
      (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n),
      N_raw.isBdryFace {r₀, r₁, r₂} →
      t_r ∈ N_raw.tets →
      zhTetHasOrientedFace t_r r₀ r₁ r₂ = true →
      let ev := pfgsEdgeChain N_raw N_pos π_pos r₁ r₂
      2 ≤ ev.length ∧
      ev.Nodup ∧
      (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single r₁ 1) ∧
      (∀ hm : ev.length - 1 < ev.length,
        π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single r₂ 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        (π_pos (Pi.single (ev[k]'(Nat.lt_of_succ_lt hk)) 1)) r₂ <
          (π_pos (Pi.single (ev[k + 1]'hk) 1)) r₂) ∧
      (zhSimplexCarrier N_raw.n {r₁, r₂} =
        ⋃ k ∈ Finset.range (ev.length - 1),
          if hk : k + 1 < ev.length then
            π_pos '' zhSimplexCarrier N_pos.n
              {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}
          else ∅) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        ∃! f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
          f' ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f =>
            @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
              π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
              (Classical.propDecidable _)) ∧
          pbtcTriHasDirEdge f' (ev[k]'(Nat.lt_of_succ_lt hk)) (ev[k + 1]'hk) = true) ∧
      (∀ f' ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f =>
          @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
            (Classical.propDecidable _)),
        ∀ x y : Fin N_pos.n,
          pbtcTriHasDirEdge f' x y = true →
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} →
          π_pos (Pi.single y 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} →
          ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
            x = ev[k]'(Nat.lt_of_succ_lt hk) ∧ y = ev[k + 1]'hk) := by
    intro r₀ r₁ r₂ t_r hBdryF ht_r hOri ev
    obtain ⟨hr01, hr02, hr12⟩ := hCard3_distinct hBdryF.1
    let θ : Fin N_pos.n → ℝ := fun x => (π_pos (Pi.single x 1)) r₂
    let rawL : List (Fin N_pos.n) := (List.finRange N_pos.n).filter (fun x =>
      @decide ((∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂})
        (Classical.propDecidable _))
    let le_fn : Fin N_pos.n → Fin N_pos.n → Bool := fun x y =>
      @decide (θ x ≤ θ y) (Classical.propDecidable _)
    have hev_def : ev = rawL.mergeSort le_fn := rfl
    have hev_perm : ev.Perm rawL := List.mergeSort_perm rawL le_fn
    have hEv_nodup : ev.Nodup := hev_perm.nodup_iff.mpr ((List.nodup_finRange N_pos.n).filter _)
    have hMem_ev : ∀ x : Fin N_pos.n,
        x ∈ ev ↔ π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
      intro x
      rw [hev_perm.mem_iff]
      dsimp only [rawL]
      rw [List.mem_filter]
      constructor
      · intro h
        exact (@of_decide_eq_true _ (Classical.propDecidable _) h.2).2
      · intro hπx
        refine ⟨List.mem_finRange x, @decide_eq_true _ (Classical.propDecidable _) ⟨?_, hπx⟩⟩
        have hπx_bdry : π_pos (Pi.single x 1) ∈ N_raw.bdryCarrier :=
          ⟨{r₀, r₁, r₂}, hBdryF, hSimp_mono (fun i hi => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            rcases hi with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)) hπx⟩
        obtain ⟨f, hf_bdry, hxf⟩ := (hC2 x).mpr hπx_bdry
        refine ⟨f, hf_bdry, ?_⟩
        by_contra hnx
        have h10 := hxf.2.2 x hnx
        simp at h10
    have hTheta_inj : ∀ {x y : Fin N_pos.n}, x ∈ ev → y ∈ ev → θ x = θ y → x = y := by
      intro x y hx hy hθ
      have hx_eq := (hSimp2_decomp hr12 ((hMem_ev x).mp hx)).2.2.2
      have hy_eq := (hSimp2_decomp hr12 ((hMem_ev y).mp hy)).2.2.2
      have hπ_eq : π_pos (Pi.single x 1) = π_pos (Pi.single y 1) := by
        rw [hx_eq, hy_eq]; dsimp only [θ] at hθ; rw [hθ]
      exact hSingle_inj (hInj (hVert_pos_carr x) (hVert_pos_carr y) hπ_eq)
    obtain ⟨u₁, hu₁_eq, _⟩ := hC1 r₁
    obtain ⟨u₂, hu₂_eq, _⟩ := hC1 r₂
    have hu₁_ev : u₁ ∈ ev := (hMem_ev u₁).mpr (by rw [hu₁_eq]; exact hSingle_mem (by simp))
    have hu₂_ev : u₂ ∈ ev := (hMem_ev u₂).mpr (by rw [hu₂_eq]; exact hSingle_mem (by simp))
    have hθ_u₁ : θ u₁ = 0 := by
      dsimp only [θ]; rw [hu₁_eq, Pi.single_eq_of_ne hr12.symm]
    have hθ_u₂ : θ u₂ = 1 := by
      dsimp only [θ]; rw [hu₂_eq, Pi.single_eq_same]
    have hu₁₂_ne : u₁ ≠ u₂ := fun heq => by rw [heq, hθ_u₂] at hθ_u₁; norm_num at hθ_u₁
    have hEv_len2 : 2 ≤ ev.length := by
      by_contra hlt
      cases hL : ev with
      | nil => rw [hL] at hu₁_ev; simp at hu₁_ev
      | cons a tl =>
          cases tl with
          | nil =>
              rw [hL, List.mem_singleton] at hu₁_ev hu₂_ev
              exact hu₁₂_ne (hu₁_ev.trans hu₂_ev.symm)
          | cons b tl' =>
              rw [hL] at hlt; simp at hlt
    have hPW : List.Pairwise (fun a b => le_fn a b = true) ev := by
      rw [hev_def]
      refine List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) rawL
      · dsimp only [le_fn] at hab hbc ⊢
        have h1 := @of_decide_eq_true _ (Classical.propDecidable _) hab
        have h2 := @of_decide_eq_true _ (Classical.propDecidable _) hbc
        exact @decide_eq_true _ (Classical.propDecidable _) (le_trans h1 h2)
      · dsimp only [le_fn]
        rw [Bool.or_eq_true]
        rcases le_total (θ a) (θ b) with h | h
        · exact Or.inl (@decide_eq_true _ (Classical.propDecidable _) h)
        · exact Or.inr (@decide_eq_true _ (Classical.propDecidable _) h)
    have hStrictMono_ev : ∀ {i j : ℕ} (hij : i < j) (hj : j < ev.length),
        θ (ev[i]'(Nat.lt_trans hij hj)) < θ (ev[j]'hj) := by
      intro i j hij hj
      have hi : i < ev.length := Nat.lt_trans hij hj
      have hle_dec := List.pairwise_iff_getElem.mp hPW i j hi hj hij
      have hle : θ (ev[i]'hi) ≤ θ (ev[j]'hj) :=
        @of_decide_eq_true _ (Classical.propDecidable _) hle_dec
      have hne_v : ev[i]'hi ≠ ev[j]'hj := by
        intro heq
        have hij_eq := (hEv_nodup.getElem_inj_iff).mp heq
        omega
      have hne_θ : θ (ev[i]'hi) ≠ θ (ev[j]'hj) :=
        fun hθ => hne_v (hTheta_inj (List.getElem_mem hi) (List.getElem_mem hj) hθ)
      exact lt_of_le_of_ne hle hne_θ
    have h5c : ∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single r₁ 1 := by
      intro h0
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hu₁_ev
      have hidx0 : idx = 0 := by
        by_contra hne0
        have hpos : 0 < idx := Nat.pos_of_ne_zero hne0
        have hlt : θ (ev[0]'h0) < θ (ev[idx]'hidx) := hStrictMono_ev hpos hidx
        rw [hget, hθ_u₁] at hlt
        have hnn : (0 : ℝ) ≤ θ (ev[0]'h0) :=
          (hSimp2_decomp hr12 ((hMem_ev _).mp (List.getElem_mem h0))).1
        linarith
      subst hidx0
      rwa [hget]
    have h5d : ∀ hm : ev.length - 1 < ev.length,
        π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single r₂ 1 := by
      intro hm
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hu₂_ev
      have hidx_end : idx = ev.length - 1 := by
        by_contra hne
        have hlt_idx : idx < ev.length - 1 := by omega
        have hlt : θ (ev[idx]'hidx) < θ (ev[ev.length - 1]'hm) := hStrictMono_ev hlt_idx hm
        rw [hget, hθ_u₂] at hlt
        have hle1 : θ (ev[ev.length - 1]'hm) ≤ (1 : ℝ) :=
          (hSimp2_decomp hr12 ((hMem_ev _).mp (List.getElem_mem hm))).2.1
        linarith
      subst hidx_end
      rwa [hget]
    have h5e : ∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        θ (ev[k]'(Nat.lt_of_succ_lt hk)) < θ (ev[k + 1]'hk) :=
      fun k hk => hStrictMono_ev (Nat.lt_succ_self k) hk
    have h5f : zhSimplexCarrier N_raw.n {r₁, r₂} =
        ⋃ k ∈ Finset.range (ev.length - 1),
          if hk : k + 1 < ev.length then
            π_pos '' zhSimplexCarrier N_pos.n
              {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}
          else ∅ := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_range]
      constructor
      · intro hz
        obtain ⟨hs_nn, hs_le1, _, hz_eq⟩ := hSimp2_decomp hr12 hz
        let s := z r₂
        have h0_lt : 0 < ev.length := by omega
        have hScan : ∀ (m : ℕ) (hm : m < ev.length), 0 < m →
            θ (ev[0]'h0_lt) ≤ s →
            s ≤ θ (ev[m]'hm) →
            ∃ k < m, ∃ hk : k + 1 < ev.length,
              θ (ev[k]'(Nat.lt_of_succ_lt hk)) ≤ s ∧ s ≤ θ (ev[k + 1]'hk) := by
          intro m
          induction m with
          | zero => intro _ hpos; omega
          | succ m' ih =>
              intro hm hpos h0_le hs_m
              by_cases hm'0 : m' = 0
              · subst hm'0
                exact ⟨0, by omega, hm, h0_le, hs_m⟩
              · by_cases hsm' : s ≤ θ (ev[m']'(Nat.lt_of_succ_lt hm))
                · obtain ⟨k, hkm', hk, hk_lo, hk_hi⟩ :=
                    ih (Nat.lt_of_succ_lt hm) (Nat.pos_of_ne_zero hm'0) h0_le hsm'
                  exact ⟨k, Nat.lt_succ_of_lt hkm', hk, hk_lo, hk_hi⟩
                · exact ⟨m', Nat.lt_succ_self m', hm, le_of_lt (not_le.mp hsm'), hs_m⟩
        have hm_lt : ev.length - 1 < ev.length := by omega
        have hm_pos : 0 < ev.length - 1 := by omega
        have hθ0_eq : θ (ev[0]'h0_lt) = 0 := by
          dsimp only [θ]; rw [h5c h0_lt, Pi.single_eq_of_ne hr12.symm]
        have hθend_eq : θ (ev[ev.length - 1]'hm_lt) = 1 := by
          dsimp only [θ]; rw [h5d hm_lt, Pi.single_eq_same]
        obtain ⟨k, hkm, hk, hk_lo, hk_hi⟩ :=
          hScan (ev.length - 1) hm_lt hm_pos (by linarith) (by linarith)
        refine ⟨k, hkm, ?_⟩
        rw [dif_pos hk]
        let a_k := ev[k]'(Nat.lt_of_succ_lt hk)
        let b_k := ev[k + 1]'hk
        have hθ_lt : θ a_k < θ b_k := h5e k hk
        have hden_ne : θ b_k - θ a_k ≠ 0 := ne_of_gt (sub_pos.mpr hθ_lt)
        let α : ℝ := (s - θ a_k) / (θ b_k - θ a_k)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
        have h1α0 : 0 ≤ 1 - α := by
          have hsub : 1 - α = (θ b_k - s) / (θ b_k - θ a_k) := by dsimp [α]; field_simp [hden_ne]; ring
          rw [hsub]
          exact div_nonneg (by linarith) (by linarith)
        let w : Fin N_pos.n → ℝ := (1 - α) • Pi.single a_k 1 + α • Pi.single b_k 1
        have hw_simp : w ∈ zhSimplexCarrier N_pos.n {a_k, b_k} :=
          hSimp_conv (hSingle_mem (by simp)) (hSingle_mem (by simp)) h1α0 hα0 (by ring)
        refine ⟨w, hw_simp, ?_⟩
        have hπw_simp : π_pos w ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
          refine hLin_maps_simplex π_pos {a_k, b_k} {r₁, r₂} w hw_simp ?_
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact (hMem_ev a_k).mp (List.getElem_mem (Nat.lt_of_succ_lt hk))
          · exact (hMem_ev b_k).mp (List.getElem_mem hk)
        have hπw_r2 : (π_pos w) r₂ = s := by
          dsimp only [w]
          rw [map_add, map_smul, map_smul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change (1 - α) * θ a_k + α * θ b_k = s
          dsimp only [α]
          field_simp [hden_ne]
          ring
        rw [(hSimp2_decomp hr12 hπw_simp).2.2.2, hπw_r2, hz_eq]
      · rintro ⟨k, _, hw_img⟩
        by_cases hk : k + 1 < ev.length
        · rw [dif_pos hk] at hw_img
          rcases hw_img with ⟨w, hw_simp, rfl⟩
          refine hLin_maps_simplex π_pos _ {r₁, r₂} w hw_simp ?_
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact (hMem_ev _).mp (List.getElem_mem (Nat.lt_of_succ_lt hk))
          · exact (hMem_ev _).mp (List.getElem_mem hk)
        · rw [dif_neg hk] at hw_img
          exact absurd hw_img (Set.notMem_empty z)
    let subL := (pfgsOrientedBdryFaces N_pos).filter (fun f =>
      @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
        (Classical.propDecidable _))
    
    have hDirEdge_area : ∀ {f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n}
        {x y : Fin N_pos.n},
        f' ∈ subL →
        pbtcTriHasDirEdge f' x y = true →
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} →
        π_pos (Pi.single y 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} →
        ∃ z : Fin N_pos.n,
          ({f'.1, f'.2.1, f'.2.2} : Finset (Fin N_pos.n)) = {x, y, z} ∧
          0 < (π_pos (Pi.single z 1)) r₀ ∧
          θ x < θ y := by
      intro f' x y hf'_sub hdir hx_r12 hy_r12
      have hf'_ori : f' ∈ pfgsOrientedBdryFaces N_pos := (List.mem_filter.mp hf'_sub).1
      have hf'_verts : ∀ v ∈ [f'.1, f'.2.1, f'.2.2],
          π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf'_sub).2
      have hdet_pos := hDet2D r₀ r₁ r₂ t_r hBdryF ht_r hOri f' hf'_ori hf'_verts
      dsimp only at hdet_pos
      have hx_r1 : (π_pos (Pi.single x 1)) r₁ = 1 - θ x := (hSimp2_decomp hr12 hx_r12).2.2.1
      have hy_r1 : (π_pos (Pi.single y 1)) r₁ = 1 - θ y := (hSimp2_decomp hr12 hy_r12).2.2.1
      have hPos_both : ∀ {A B : ℝ}, 0 ≤ B → 0 < A * B → 0 < B ∧ A > 0 := by
        intro A B hB hAB
        have hB_pos : 0 < B := by
          rcases lt_or_eq_of_le hB with hp | h0
          · exact hp
          · rw [← h0, mul_zero] at hAB; linarith
        have hA_pos : 0 < A := by
          by_contra hle
          have hnp := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hB
          linarith
        exact ⟨hB_pos, hA_pos⟩
      unfold pbtcTriHasDirEdge at hdir
      rw [decide_eq_true_eq] at hdir
      rcases hdir with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
      · have hz_F := hf'_verts f'.2.2 (by simp)
        have hz_sum := hSimp3_sum hr01 hr02 hr12 hz_F
        have hz_r1 : (π_pos (Pi.single f'.2.2 1)) r₁ =
            1 - (π_pos (Pi.single f'.2.2 1)) r₀ - θ f'.2.2 := by dsimp [θ]; linarith
        rw [← hx_eq, ← hy_eq, hx_r1, hy_r1, hz_r1] at hdet_pos
        change 0 < ((1 - θ y) - (1 - θ x)) * (θ f'.2.2 - θ x) -
            (θ y - θ x) * ((1 - (π_pos (Pi.single f'.2.2 1)) r₀ - θ f'.2.2) - (1 - θ x)) at hdet_pos
        have hfac : ((1 - θ y) - (1 - θ x)) * (θ f'.2.2 - θ x) -
            (θ y - θ x) * ((1 - (π_pos (Pi.single f'.2.2 1)) r₀ - θ f'.2.2) - (1 - θ x)) =
            (θ y - θ x) * (π_pos (Pi.single f'.2.2 1)) r₀ := by ring
        rw [hfac] at hdet_pos
        obtain ⟨h1, h2⟩ := hPos_both (hz_F.1 r₀) hdet_pos
        exact ⟨f'.2.2, by rw [hx_eq, hy_eq], h1, by linarith⟩
      · have hz_F := hf'_verts f'.1 (by simp)
        have hz_sum := hSimp3_sum hr01 hr02 hr12 hz_F
        have hz_r1 : (π_pos (Pi.single f'.1 1)) r₁ =
            1 - (π_pos (Pi.single f'.1 1)) r₀ - θ f'.1 := by dsimp [θ]; linarith
        rw [← hx_eq, ← hy_eq, hx_r1, hy_r1, hz_r1] at hdet_pos
        change 0 < ((1 - θ x) - (1 - (π_pos (Pi.single f'.1 1)) r₀ - θ f'.1)) * (θ y - θ f'.1) -
            (θ x - θ f'.1) * ((1 - θ y) - (1 - (π_pos (Pi.single f'.1 1)) r₀ - θ f'.1)) at hdet_pos
        have hfac : ((1 - θ x) - (1 - (π_pos (Pi.single f'.1 1)) r₀ - θ f'.1)) * (θ y - θ f'.1) -
            (θ x - θ f'.1) * ((1 - θ y) - (1 - (π_pos (Pi.single f'.1 1)) r₀ - θ f'.1)) =
            (θ y - θ x) * (π_pos (Pi.single f'.1 1)) r₀ := by ring
        rw [hfac] at hdet_pos
        obtain ⟨h1, h2⟩ := hPos_both (hz_F.1 r₀) hdet_pos
        refine ⟨f'.1, ?_, h1, by linarith⟩
        rw [hx_eq, hy_eq]
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
      · have hz_F := hf'_verts f'.2.1 (by simp)
        have hz_sum := hSimp3_sum hr01 hr02 hr12 hz_F
        have hz_r1 : (π_pos (Pi.single f'.2.1 1)) r₁ =
            1 - (π_pos (Pi.single f'.2.1 1)) r₀ - θ f'.2.1 := by dsimp [θ]; linarith
        rw [← hx_eq, ← hy_eq, hx_r1, hy_r1, hz_r1] at hdet_pos
        change 0 < ((1 - (π_pos (Pi.single f'.2.1 1)) r₀ - θ f'.2.1) - (1 - θ y)) * (θ x - θ y) -
            (θ f'.2.1 - θ y) * ((1 - θ x) - (1 - θ y)) at hdet_pos
        have hfac : ((1 - (π_pos (Pi.single f'.2.1 1)) r₀ - θ f'.2.1) - (1 - θ y)) * (θ x - θ y) -
            (θ f'.2.1 - θ y) * ((1 - θ x) - (1 - θ y)) =
            (θ y - θ x) * (π_pos (Pi.single f'.2.1 1)) r₀ := by ring
        rw [hfac] at hdet_pos
        obtain ⟨h1, h2⟩ := hPos_both (hz_F.1 r₀) hdet_pos
        refine ⟨f'.2.1, ?_, h1, by linarith⟩
        rw [hx_eq, hy_eq]
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

    
    have h5h : ∀ f' ∈ subL, ∀ x y : Fin N_pos.n,
        pbtcTriHasDirEdge f' x y = true →
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} →
        π_pos (Pi.single y 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} →
        ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
          x = ev[k]'(Nat.lt_of_succ_lt hk) ∧ y = ev[k + 1]'hk := by
      intro f' hf'_sub x y hdir hx_r12 hy_r12
      obtain ⟨z, hf'_set, _, hθ_xy⟩ := hDirEdge_area hf'_sub hdir hx_r12 hy_r12
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp ((hMem_ev x).mpr hx_r12)
      obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp ((hMem_ev y).mpr hy_r12)
      have hij : i < j := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hji
        · rw [← hxi, ← hyj] at hθ_xy; linarith
        · have hlt := hStrictMono_ev hji hi
          rw [hxi, hyj] at hlt; linarith
      have hj_eq : j = i + 1 := by
        by_contra hne
        have hi1_lt_j : i + 1 < j := by omega
        have hi1_lt : i + 1 < ev.length := Nat.lt_trans hi1_lt_j hj
        let w_v := ev[i + 1]'hi1_lt
        have hθ_xw : θ x < θ w_v := by rw [← hxi]; exact hStrictMono_ev (Nat.lt_succ_self i) hi1_lt
        have hθ_wy : θ w_v < θ y := by rw [← hyj]; exact hStrictMono_ev hi1_lt_j hj
        have hden_ne : θ y - θ x ≠ 0 := ne_of_gt (sub_pos.mpr hθ_xy)
        let lam : ℝ := (θ w_v - θ x) / (θ y - θ x)
        have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
        have h1lam_nn : 0 ≤ 1 - lam := by
          have hsub : 1 - lam = (θ y - θ w_v) / (θ y - θ x) := by dsimp [lam]; field_simp [hden_ne]; ring
          rw [hsub]
          exact div_nonneg (by linarith) (by linarith)
        let p_vec : Fin N_pos.n → ℝ := (1 - lam) • Pi.single x 1 + lam • Pi.single y 1
        have hp_xy : p_vec ∈ zhSimplexCarrier N_pos.n {x, y} :=
          hSimp_conv (hSingle_mem (by simp)) (hSingle_mem (by simp)) h1lam_nn (le_of_lt hlam_pos) (by ring)
        have hp_f' : p_vec ∈ zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} := by
          rw [hf'_set]
          exact hSimp_mono (fun v hv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)) hp_xy
        have hf'_ori : f' ∈ pfgsOrientedBdryFaces N_pos := (List.mem_filter.mp hf'_sub).1
        have hp_carr : p_vec ∈ N_pos.carrier :=
          hBdry_sub_carr N_pos ⟨{f'.1, f'.2.1, f'.2.2}, (hUnpack_oriFace hf'_ori).1, hp_f'⟩
        have hπp_simp : π_pos p_vec ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
          refine hLin_maps_simplex π_pos {x, y} {r₁, r₂} p_vec hp_xy ?_
          intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
        have hπp_r2 : (π_pos p_vec) r₂ = θ w_v := by
          dsimp only [p_vec]
          rw [map_add, map_smul, map_smul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change (1 - lam) * θ x + lam * θ y = θ w_v
          dsimp only [lam]
          field_simp [hden_ne]; ring
        have hπw_simp : π_pos (Pi.single w_v 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} :=
          (hMem_ev w_v).mp (List.getElem_mem hi1_lt)
        have hπ_eq : π_pos p_vec = π_pos (Pi.single w_v 1) := by
          rw [(hSimp2_decomp hr12 hπp_simp).2.2.2, hπp_r2,
            (hSimp2_decomp hr12 hπw_simp).2.2.2]
        have hp_eq : p_vec = Pi.single w_v 1 :=
          hInj hp_carr (hVert_pos_carr w_v) hπ_eq
        have hy_ne_x : y ≠ x := fun heq => by rw [heq] at hθ_xy; linarith
        have hy_ne_w : y ≠ w_v := by
          intro heq
          rw [← hyj] at heq
          have hji := (hEv_nodup.getElem_inj_iff).mp heq
          omega
        have hval_y := congrFun hp_eq y
        dsimp only [p_vec] at hval_y
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hy_ne_x, Pi.single_eq_of_ne hy_ne_w] at hval_y
        linarith
      subst hj_eq
      exact ⟨i, hj, hxi.symm, hyj.symm⟩

    
    have h5g : ∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        ∃! f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
          f' ∈ subL ∧ pbtcTriHasDirEdge f' (ev[k]'(Nat.lt_of_succ_lt hk)) (ev[k + 1]'hk) = true := by
      intro k hk
      let a := ev[k]'(Nat.lt_of_succ_lt hk)
      let b := ev[k + 1]'hk
      have ha_r12 : π_pos (Pi.single a 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} :=
        (hMem_ev a).mp (List.getElem_mem (Nat.lt_of_succ_lt hk))
      have hb_r12 : π_pos (Pi.single b 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} :=
        (hMem_ev b).mp (List.getElem_mem hk)
      have hθ_ab : θ a < θ b := h5e k hk
      let θ_mid : ℝ := (θ a + θ b) / 2
      
      have hex : ∃ f' ∈ subL, pbtcTriHasDirEdge f' a b = true := by
        let y_mid : Fin N_raw.n → ℝ :=
          (1 / 2 : ℝ) • π_pos (Pi.single a 1) + (1 / 2 : ℝ) • π_pos (Pi.single b 1)
        have hymid_r12 : y_mid ∈ zhSimplexCarrier N_raw.n {r₁, r₂} :=
          hSimp_conv ha_r12 hb_r12 (by norm_num) (by norm_num) (by norm_num)
        have hymid_F : y_mid ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} :=
          hSimp_mono (fun v hv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)) hymid_r12
        rw [hFaceCover r₀ r₁ r₂ hBdryF] at hymid_F
        rcases Set.mem_iUnion₂.mp hymid_F with ⟨f', hf'_sub, w, hw_simp, hπw_mid⟩
        have hf'_ori : f' ∈ pfgsOrientedBdryFaces N_pos := (List.mem_filter.mp hf'_sub).1
        obtain ⟨hf'_bdry, _⟩ := hUnpack_oriFace hf'_ori
        obtain ⟨hf12, hf13, hf23⟩ := hCard3_distinct hf'_bdry.1
        have hw_sum3 : w f'.1 + w f'.2.1 + w f'.2.2 = 1 :=
          hSimp3_sum hf12 hf13 hf23 hw_simp
        have hπw_r12 : π_pos w ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := hπw_mid ▸ hymid_r12
        have hNotAll_r12 :
            ¬ (π_pos (Pi.single f'.1 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} ∧
               π_pos (Pi.single f'.2.1 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} ∧
               π_pos (Pi.single f'.2.2 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂}) := by
          rintro ⟨h1, h2, h3⟩
          have hdir0 : pbtcTriHasDirEdge f' f'.1 f'.2.1 = true := by
            simp [pbtcTriHasDirEdge]
          obtain ⟨z, hz_set, hz_r0_pos, _⟩ := hDirEdge_area hf'_sub hdir0 h1 h2
          have hz_in : z ∈ ({f'.1, f'.2.1, f'.2.2} : Finset (Fin N_pos.n)) := by
            rw [hz_set]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
          have hz_r12 : π_pos (Pi.single z 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
            rcases hz_in with rfl | rfl | rfl <;> assumption
          have hz_r0_zero : (π_pos (Pi.single z 1)) r₀ = 0 :=
            hz_r12.2.2 r₀ (by simp [hr01, hr02])
          linarith
        have hex_edge : ∃ x y : Fin N_pos.n,
            pbtcTriHasDirEdge f' x y = true ∧
            x ≠ y ∧
            w = (w x) • Pi.single x (1 : ℝ) + (w y) • Pi.single y (1 : ℝ) ∧
            w x + w y = 1 := by
          have hw_decomp3 : w = (w f'.1) • Pi.single f'.1 (1 : ℝ) +
              (w f'.2.1) • Pi.single f'.2.1 (1 : ℝ) +
              (w f'.2.2) • Pi.single f'.2.2 (1 : ℝ) := by
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hi1 : i = f'.1
            · subst hi1; simp [Pi.single_eq_same, Pi.single_eq_of_ne hf12, Pi.single_eq_of_ne hf13]
            · by_cases hi2 : i = f'.2.1
              · subst hi2
                simp [Pi.single_eq_same, Pi.single_eq_of_ne hf12.symm, Pi.single_eq_of_ne hf23]
              · by_cases hi3 : i = f'.2.2
                · subst hi3
                  simp [Pi.single_eq_same, Pi.single_eq_of_ne hf13.symm, Pi.single_eq_of_ne hf23.symm]
                · rw [hw_simp.2.2 i (by simp [hi1, hi2, hi3])]
                  simp [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
          have hZero_one : w f'.2.2 = 0 ∨ w f'.1 = 0 ∨ w f'.2.1 = 0 := by
            by_contra hAllNe
            push_neg at hAllNe
            rcases hAllNe with ⟨hne3, hne1, hne2⟩
            have hp1 : 0 < w f'.1 := lt_of_le_of_ne (hw_simp.1 f'.1) hne1.symm
            have hp2 : 0 < w f'.2.1 := lt_of_le_of_ne (hw_simp.1 f'.2.1) hne2.symm
            have hp3 : 0 < w f'.2.2 := lt_of_le_of_ne (hw_simp.1 f'.2.2) hne3.symm
            exact hNotAll_r12 ⟨hSupp hw_simp.1 hπw_r12 _ hp1,
              hSupp hw_simp.1 hπw_r12 _ hp2, hSupp hw_simp.1 hπw_r12 _ hp3⟩
          rcases hZero_one with hw3 | hw1 | hw2
          · refine ⟨f'.1, f'.2.1, by simp [pbtcTriHasDirEdge], hf12, ?_, by linarith⟩
            conv_lhs => rw [hw_decomp3]
            rw [hw3, zero_smul, add_zero]
          · refine ⟨f'.2.1, f'.2.2, by simp [pbtcTriHasDirEdge], hf23, ?_, by linarith⟩
            conv_lhs => rw [hw_decomp3]
            rw [hw1, zero_smul, zero_add]
          · refine ⟨f'.2.2, f'.1, by simp [pbtcTriHasDirEdge], hf13.symm, ?_, by linarith⟩
            conv_lhs => rw [hw_decomp3]
            rw [hw2, zero_smul, add_zero, add_comm]
        obtain ⟨x, y, hdir_xy, _, hw_xy, hw_xy_sum⟩ := hex_edge
        have hymid_r2 : y_mid r₂ = θ_mid := by
          dsimp [y_mid, θ_mid, θ]; ring
        have hπw_r2 : (π_pos w) r₂ = w x * θ x + w y * θ y := by
          conv_lhs => rw [hw_xy]
          rw [map_add, map_smul, map_smul]
          simp [θ]
        have hmid_eq : w x * θ x + w y * θ y = θ_mid := by
          rw [← hπw_r2, hπw_mid, hymid_r2]
        have hNo_ev_mid : ∀ u ∈ ev, θ u ≠ θ_mid := by
          intro u hu hEq_mid
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
          by_cases hle_k : idx ≤ k
          · have hle_θ : θ (ev[idx]'hidx) ≤ θ a := by
              rcases eq_or_lt_of_le hle_k with rfl | hlt
              · rfl
              · exact le_of_lt (hStrictMono_ev hlt (Nat.lt_of_succ_lt hk))
            dsimp [θ_mid] at hEq_mid; linarith
          · have hge_k1 : k + 1 ≤ idx := by omega
            have hge_θ : θ b ≤ θ (ev[idx]'hidx) := by
              rcases eq_or_lt_of_le hge_k1 with rfl | hlt
              · rfl
              · exact le_of_lt (hStrictMono_ev hlt hidx)
            dsimp [θ_mid] at hEq_mid; linarith
        have hwx_pos : 0 < w x := by
          rcases lt_or_eq_of_le (hw_simp.1 x) with hpos | hzero
          · exact hpos
          · exfalso
            have hwy1 : w y = 1 := by linarith
            have hy_ev : y ∈ ev :=
              (hMem_ev y).mpr (hSupp hw_simp.1 hπw_r12 y (by linarith))
            have hθy : θ y = θ_mid := by rw [← hzero, hwy1] at hmid_eq; linarith
            exact hNo_ev_mid y hy_ev hθy
        have hwy_pos : 0 < w y := by
          rcases lt_or_eq_of_le (hw_simp.1 y) with hpos | hzero
          · exact hpos
          · exfalso
            have hwx1 : w x = 1 := by linarith
            have hx_ev : x ∈ ev :=
              (hMem_ev x).mpr (hSupp hw_simp.1 hπw_r12 x (by linarith))
            have hθx : θ x = θ_mid := by rw [← hzero, hwx1] at hmid_eq; linarith
            exact hNo_ev_mid x hx_ev hθx
        obtain ⟨m, hm, hxm, hym⟩ := h5h f' hf'_sub x y hdir_xy
          (hSupp hw_simp.1 hπw_r12 x hwx_pos) (hSupp hw_simp.1 hπw_r12 y hwy_pos)
        have hθ_xy : θ x < θ y := by rw [hxm, hym]; exact h5e m hm
        have hθx_lt_mid : θ x < θ_mid := by
          have : θ x * (w x + w y) < w x * θ x + w y * θ y := by nlinarith
          rw [hw_xy_sum, mul_one, hmid_eq] at this; exact this
        have hmid_lt_θy : θ_mid < θ y := by
          have : w x * θ x + w y * θ y < θ y * (w x + w y) := by nlinarith
          rw [hw_xy_sum, mul_one, hmid_eq] at this; exact this
        have hmk : m = k := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hm1_le_k : m + 1 ≤ k := hlt
            have hle_θ : θ y ≤ θ a := by
              rw [hym]
              rcases eq_or_lt_of_le hm1_le_k with rfl | hlt'
              · rfl
              · exact le_of_lt (hStrictMono_ev hlt' (Nat.lt_of_succ_lt hk))
            dsimp [θ_mid] at hmid_lt_θy; linarith
          · have hk1_le_m : k + 1 ≤ m := hgt
            have hle_θ : θ b ≤ θ x := by
              rw [hxm]
              rcases eq_or_lt_of_le hk1_le_m with rfl | hlt'
              · rfl
              · exact le_of_lt (hStrictMono_ev hlt' (Nat.lt_of_succ_lt hm))
            dsimp [θ_mid] at hθx_lt_mid; linarith
        subst hmk
        refine ⟨f', hf'_sub, ?_⟩
        dsimp only [a, b]
        rwa [← hxm, ← hym]
      obtain ⟨f'₀, hf'₀_sub, hf'₀_dir⟩ := hex
      refine ⟨f'₀, ⟨hf'₀_sub, hf'₀_dir⟩, fun f'₁ ⟨hf'₁_sub, hf'₁_dir⟩ => ?_⟩
      
      let G₁ : Finset (Fin N_pos.n) := {f'₁.1, f'₁.2.1, f'₁.2.2}
      let G₀ : Finset (Fin N_pos.n) := {f'₀.1, f'₀.2.1, f'₀.2.2}
      have hf'₁_ori : f'₁ ∈ pfgsOrientedBdryFaces N_pos := (List.mem_filter.mp hf'₁_sub).1
      have hf'₀_ori : f'₀ ∈ pfgsOrientedBdryFaces N_pos := (List.mem_filter.mp hf'₀_sub).1
      obtain ⟨hG₁_bdry, t'₁, _, ht'₁, hf'₁_tet, hG₁_sub_t'₁, _, _⟩ := hUnpack_oriFace hf'₁_ori
      obtain ⟨hG₀_bdry, t'₀, _, ht'₀, hf'₀_tet, hG₀_sub_t'₀, _, _⟩ := hUnpack_oriFace hf'₀_ori
      by_cases hG_eq : G₁ = G₀
      · have hG₁_sub_t'₀ : G₁ ⊆ zhTetFinset t'₀ := by
          rw [hG_eq]; exact hG₀_sub_t'₀
        have ht'_eq : t'₁ = t'₀ :=
          hBdryFace_tet_unique N_pos hG₁_bdry ht'₁ ht'₀ hG₁_sub_t'₁ hG₁_sub_t'₀
        subst ht'_eq
        obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ :=
          hCard4_distinct t'₁ (hFC1_pos.2.2.1 t'₁ ht'₁)
        have hf'₁_cases : f'₁ = (t'₁.2.1, t'₁.2.2.1, t'₁.2.2.2) ∨
            f'₁ = (t'₁.1, t'₁.2.2.2, t'₁.2.2.1) ∨
            f'₁ = (t'₁.1, t'₁.2.1, t'₁.2.2.2) ∨
            f'₁ = (t'₁.1, t'₁.2.2.1, t'₁.2.1) := by
          simpa [pfgsTetOrientedFaces] using hf'₁_tet
        have hf'₀_cases : f'₀ = (t'₁.2.1, t'₁.2.2.1, t'₁.2.2.2) ∨
            f'₀ = (t'₁.1, t'₁.2.2.2, t'₁.2.2.1) ∨
            f'₀ = (t'₁.1, t'₁.2.1, t'₁.2.2.2) ∨
            f'₀ = (t'₁.1, t'₁.2.2.1, t'₁.2.1) := by
          simpa [pfgsTetOrientedFaces] using hf'₀_tet
        rcases hf'₁_cases with rfl | rfl | rfl | rfl <;>
          rcases hf'₀_cases with rfl | rfl | rfl | rfl
        · rfl
        · exfalso; have hm : t'₁.1 ∈ G₁ := by rw [hG_eq]; simp [G₀]
          simp [G₁, hd01, hd02, hd03] at hm
        · exfalso; have hm : t'₁.1 ∈ G₁ := by rw [hG_eq]; simp [G₀]
          simp [G₁, hd01, hd02, hd03] at hm
        · exfalso; have hm : t'₁.1 ∈ G₁ := by rw [hG_eq]; simp [G₀]
          simp [G₁, hd01, hd02, hd03] at hm
        · exfalso; have hm : t'₁.1 ∈ G₀ := by rw [← hG_eq]; simp [G₁]
          simp [G₀, hd01, hd02, hd03] at hm
        · rfl
        · exfalso; have hm : t'₁.2.1 ∈ G₁ := by rw [hG_eq]; simp [G₀]
          simp [G₁, hd01.symm, hd12, hd13] at hm
        · exfalso; have hm : t'₁.2.1 ∈ G₁ := by rw [hG_eq]; simp [G₀]
          simp [G₁, hd01.symm, hd12, hd13] at hm
        · exfalso; have hm : t'₁.1 ∈ G₀ := by rw [← hG_eq]; simp [G₁]
          simp [G₀, hd01, hd02, hd03] at hm
        · exfalso; have hm : t'₁.2.1 ∈ G₀ := by rw [← hG_eq]; simp [G₁]
          simp [G₀, hd01.symm, hd12, hd13] at hm
        · rfl
        · exfalso; have hm : t'₁.2.2.1 ∈ G₁ := by rw [hG_eq]; simp [G₀]
          simp [G₁, hd02.symm, hd12.symm, hd23] at hm
        · exfalso; have hm : t'₁.1 ∈ G₀ := by rw [← hG_eq]; simp [G₁]
          simp [G₀, hd01, hd02, hd03] at hm
        · exfalso; have hm : t'₁.2.1 ∈ G₀ := by rw [← hG_eq]; simp [G₁]
          simp [G₀, hd01.symm, hd12, hd13] at hm
        · exfalso; have hm : t'₁.2.2.1 ∈ G₀ := by rw [← hG_eq]; simp [G₁]
          simp [G₀, hd02.symm, hd12.symm, hd23] at hm
        · rfl
      · 
        exfalso
        obtain ⟨z₁, hG₁_set, hα₀₁_pos, _⟩ := hDirEdge_area hf'₁_sub hf'₁_dir ha_r12 hb_r12
        obtain ⟨z₂, hG₀_set, hα₀₂_pos, _⟩ := hDirEdge_area hf'₀_sub hf'₀_dir ha_r12 hb_r12
        change G₁ = {a, b, z₁} at hG₁_set
        change G₀ = {a, b, z₂} at hG₀_set
        have hz₁₂_ne : z₁ ≠ z₂ := fun heq => hG_eq (by rw [hG₁_set, hG₀_set, heq])
        have ha_r0 : (π_pos (Pi.single a 1)) r₀ = 0 := ha_r12.2.2 r₀ (by simp [hr01, hr02])
        have hb_r0 : (π_pos (Pi.single b 1)) r₀ = 0 := hb_r12.2.2 r₀ (by simp [hr01, hr02])
        have hz₂_ne_a : z₂ ≠ a := fun heq => by rw [heq, ha_r0] at hα₀₂_pos; linarith
        have hz₂_ne_b : z₂ ≠ b := fun heq => by rw [heq, hb_r0] at hα₀₂_pos; linarith
        let α₀₁ := (π_pos (Pi.single z₁ 1)) r₀
        let α₀₂ := (π_pos (Pi.single z₂ 1)) r₀
        let θ₁ := θ z₁
        let θ₂ := θ z₂
        let K_val : ℝ := (α₀₂ / α₀₁ - 1) * θ_mid + θ₂ - (α₀₂ / α₀₁) * θ₁
        let M_val : ℝ := |K_val| + 1
        have hM_pos : 0 < M_val := by positivity
        have hK_lt_M : |K_val| ≤ M_val := by dsimp [M_val]; linarith
        let ε₂ : ℝ := min (1 / 4) (min (α₀₁ / (4 * α₀₂)) ((θ b - θ a) / (16 * M_val)))
        have hε₂_pos : 0 < ε₂ :=
          lt_min (by norm_num) (lt_min (div_pos hα₀₁_pos (by linarith))
            (div_pos (by linarith) (by linarith)))
        have hε₂_le14 : ε₂ ≤ 1 / 4 := min_le_left _ _
        have hε₂_le_α : ε₂ ≤ α₀₁ / (4 * α₀₂) := le_trans (min_le_right _ _) (min_le_left _ _)
        have hε₂_le_M : ε₂ ≤ (θ b - θ a) / (16 * M_val) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        let ε₁ : ℝ := (α₀₂ / α₀₁) * ε₂
        have hε₁_pos : 0 < ε₁ := mul_pos (div_pos hα₀₂_pos hα₀₁_pos) hε₂_pos
        have hε₁_le14 : ε₁ ≤ 1 / 4 := by
          have h1 : α₀₁ ≠ 0 := ne_of_gt hα₀₁_pos
          have h2 : α₀₂ ≠ 0 := ne_of_gt hα₀₂_pos
          calc ε₁ = (α₀₂ / α₀₁) * ε₂ := rfl
            _ ≤ (α₀₂ / α₀₁) * (α₀₁ / (4 * α₀₂)) :=
                mul_le_mul_of_nonneg_left hε₂_le_α (le_of_lt (div_pos hα₀₂_pos hα₀₁_pos))
            _ = ((α₀₂ / α₀₁) * α₀₁) * (1 / (4 * α₀₂)) := by ring
            _ = α₀₂ * (1 / (4 * α₀₂)) := by rw [div_mul_cancel₀ α₀₂ h1]
            _ = (α₀₂ / α₀₂) * (1 / 4) := by ring
            _ = 1 / 4 := by rw [div_self h2, one_mul]
        let num : ℝ := (ε₁ - ε₂) * θ_mid + ε₂ * θ₂ - ε₁ * θ₁
        let den : ℝ := (1 - ε₁) * (θ b - θ a)
        have hden_ge : (3 / 4 : ℝ) * (θ b - θ a) ≤ den := by
          dsimp [den]; nlinarith
        have hden_pos : 0 < den := by linarith
        have hnum_eq : num = ε₂ * K_val := by dsimp [num, ε₁, K_val]; ring
        have hnum_abs : |num| ≤ (θ b - θ a) / 16 := by
          rw [hnum_eq, abs_mul, abs_of_pos hε₂_pos]
          calc ε₂ * |K_val|
              ≤ ((θ b - θ a) / (16 * M_val)) * M_val :=
                mul_le_mul hε₂_le_M hK_lt_M (abs_nonneg _)
                  (le_of_lt (div_pos (by linarith) (by linarith)))
            _ = (θ b - θ a) / 16 := by field_simp [ne_of_gt hM_pos]
        let δ : ℝ := num / den
        have hδ_abs : |δ| < 1 / 2 := by
          dsimp only [δ]
          rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
          linarith
        obtain ⟨hδ_lo, hδ_hi⟩ := abs_lt.mp hδ_abs
        let w₁ : Fin N_pos.n → ℝ :=
          ((1 - ε₁) * (1 / 2 - δ)) • Pi.single a 1 +
          ((1 - ε₁) * (1 / 2 + δ)) • Pi.single b 1 +
          ε₁ • Pi.single z₁ 1
        let w₂ : Fin N_pos.n → ℝ :=
          ((1 - ε₂) * (1 / 2)) • Pi.single a 1 +
          ((1 - ε₂) * (1 / 2)) • Pi.single b 1 +
          ε₂ • Pi.single z₂ 1
        have hc1a : 0 ≤ (1 - ε₁) * (1 / 2 - δ) := mul_nonneg (by linarith) (by linarith)
        have hc1b : 0 ≤ (1 - ε₁) * (1 / 2 + δ) := mul_nonneg (by linarith) (by linarith)
        have hc2a : 0 ≤ (1 - ε₂) * (1 / 2) := mul_nonneg (by linarith) (by norm_num)
        have hw₁_G₁ : w₁ ∈ zhSimplexCarrier N_pos.n G₁ := by
          rw [hG₁_set]
          refine ⟨fun i => add_nonneg (add_nonneg (mul_nonneg hc1a (hSingle_nn a i))
            (mul_nonneg hc1b (hSingle_nn b i))) (mul_nonneg (le_of_lt hε₁_pos) (hSingle_nn z₁ i)),
            ?_, fun i hi => ?_⟩
          · dsimp only [w₁]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSingle_sum, mul_one]
            ring
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rcases hi with ⟨h1, h2, h3⟩
            dsimp only [w₁]
            simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]
        have hw₂_G₀ : w₂ ∈ zhSimplexCarrier N_pos.n G₀ := by
          rw [hG₀_set]
          refine ⟨fun i => add_nonneg (add_nonneg (mul_nonneg hc2a (hSingle_nn a i))
            (mul_nonneg hc2a (hSingle_nn b i))) (mul_nonneg (le_of_lt hε₂_pos) (hSingle_nn z₂ i)),
            ?_, fun i hi => ?_⟩
          · dsimp only [w₂]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSingle_sum, mul_one]
            ring
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rcases hi with ⟨h1, h2, h3⟩
            dsimp only [w₂]
            simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]
        have hw₁_carr : w₁ ∈ N_pos.carrier := hBdry_sub_carr N_pos ⟨G₁, hG₁_bdry, hw₁_G₁⟩
        have hw₂_carr : w₂ ∈ N_pos.carrier := hBdry_sub_carr N_pos ⟨G₀, hG₀_bdry, hw₂_G₀⟩
        have hf'₁_verts : ∀ v ∈ [f'₁.1, f'₁.2.1, f'₁.2.2],
            π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf'₁_sub).2
        have hf'₀_verts : ∀ v ∈ [f'₀.1, f'₀.2.1, f'₀.2.2],
            π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf'₀_sub).2
        have hπw₁_F : π_pos w₁ ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := by
          refine hLin_maps_simplex π_pos G₁ {r₀, r₁, r₂} w₁ hw₁_G₁ ?_
          intro v hv; dsimp [G₁] at hv; simp at hv
          rcases hv with rfl | rfl | rfl <;> exact hf'₁_verts _ (by simp)
        have hπw₂_F : π_pos w₂ ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := by
          refine hLin_maps_simplex π_pos G₀ {r₀, r₁, r₂} w₂ hw₂_G₀ ?_
          intro v hv; dsimp [G₀] at hv; simp at hv
          rcases hv with rfl | rfl | rfl <;> exact hf'₀_verts _ (by simp)
        have hEq_r0 : (π_pos w₁) r₀ = (π_pos w₂) r₀ := by
          dsimp only [w₁, w₂]
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha_r0, hb_r0]
          change ((1 - ε₁) * (1 / 2 - δ)) * 0 + ((1 - ε₁) * (1 / 2 + δ)) * 0 + ε₁ * α₀₁ =
            ((1 - ε₂) * (1 / 2)) * 0 + ((1 - ε₂) * (1 / 2)) * 0 + ε₂ * α₀₂
          simp only [mul_zero, zero_add]
          dsimp only [ε₁]
          calc (α₀₂ / α₀₁ * ε₂) * α₀₁ = ε₂ * (α₀₂ / α₀₁ * α₀₁) := by ring
            _ = ε₂ * α₀₂ := by rw [div_mul_cancel₀ α₀₂ (ne_of_gt hα₀₁_pos)]
            _ = α₀₂ * ε₂ := mul_comm _ _
            _ = ε₂ * α₀₂ := mul_comm _ _
        have hEq_r2 : (π_pos w₁) r₂ = (π_pos w₂) r₂ := by
          dsimp only [w₁, w₂]
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change ((1 - ε₁) * (1 / 2 - δ)) * θ a + ((1 - ε₁) * (1 / 2 + δ)) * θ b + ε₁ * θ₁ =
            ((1 - ε₂) * (1 / 2)) * θ a + ((1 - ε₂) * (1 / 2)) * θ b + ε₂ * θ₂
          have hden_ne : den ≠ 0 := ne_of_gt hden_pos
          calc ((1 - ε₁) * (1 / 2 - δ)) * θ a + ((1 - ε₁) * (1 / 2 + δ)) * θ b + ε₁ * θ₁
              = (1 - ε₁) * θ_mid + δ * den + ε₁ * θ₁ := by dsimp [θ_mid, den]; ring
            _ = (1 - ε₁) * θ_mid + num + ε₁ * θ₁ := by
                  dsimp [δ]; rw [div_mul_cancel₀ num hden_ne]
            _ = ((1 - ε₂) * (1 / 2)) * θ a + ((1 - ε₂) * (1 / 2)) * θ b + ε₂ * θ₂ := by
                  dsimp [num, θ_mid]; ring
        have hEq_r1 : (π_pos w₁) r₁ = (π_pos w₂) r₁ := by
          have hs1 := hSimp3_sum hr01 hr02 hr12 hπw₁_F
          have hs2 := hSimp3_sum hr01 hr02 hr12 hπw₂_F
          linarith
        have hπ_eq : π_pos w₁ = π_pos w₂ := by
          ext i
          by_cases hi0 : i = r₀
          · subst hi0; exact hEq_r0
          · by_cases hi1 : i = r₁
            · subst hi1; exact hEq_r1
            · by_cases hi2 : i = r₂
              · subst hi2; exact hEq_r2
              · rw [hπw₁_F.2.2 i (by simp [hi0, hi1, hi2]),
                  hπw₂_F.2.2 i (by simp [hi0, hi1, hi2])]
        have hw_eq : w₁ = w₂ := hInj hw₁_carr hw₂_carr hπ_eq
        have hval_z2 := congrFun hw_eq z₂
        dsimp only [w₁, w₂] at hval_z2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hz₂_ne_a, Pi.single_eq_of_ne hz₂_ne_b,
          Pi.single_eq_of_ne hz₁₂_ne.symm] at hval_z2
        linarith

    exact ⟨hEv_len2, hEv_nodup, h5c, h5d, h5e, h5f, h5g, h5h⟩

  exact ⟨hC1, hC2, hC3, hC4, hC5⟩

