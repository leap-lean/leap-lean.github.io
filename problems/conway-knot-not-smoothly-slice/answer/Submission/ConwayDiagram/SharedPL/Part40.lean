import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem trunc_nhd_prism_diag_and_cut_edge_links : ∀ (M : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
    IsValidCombMan3 M K' →
    let V := truncNhdCombMan m K' f'
    ∀ e : Finset (Fin V.n), e.card = 2 → V.isSimplexOf e →
      3 ≤ (e.biUnion (truncNhdVertSupp m K' f')).card →
      let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) :=
by
  intro M m K' f' hValid
  have h_s2 : ∀ (V : CombMan3) (e : Finset (Fin V.n)), e.card = 2 →
      let chainEdges : List (Fin V.n) → List (Finset (Fin V.n)) :=
        fun W => List.zipWith (fun u v => ({u, v} : Finset (Fin V.n))) W W.tail
      let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      ((∃ W : List (Fin V.n), W.Nodup ∧ 2 ≤ W.length ∧ lkEdges.Perm (chainEdges W)) ∨
       (∃ (W : List (Fin V.n)) (u₀ : Fin V.n),
          W.Nodup ∧ 3 ≤ W.length ∧ W.head? = some u₀ ∧ lkEdges.Perm (chainEdges (W ++ [u₀])))) →
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro V e he_card chainEdges lkEdges lkVerts hOr
    have hCE_sing : ∀ u : Fin V.n, chainEdges [u] = [] := fun _ => rfl
    have hCE_cons₂ : ∀ (u v : Fin V.n) (rest : List (Fin V.n)),
        chainEdges (u :: v :: rest) = ({u, v} : Finset (Fin V.n)) :: chainEdges (v :: rest) :=
      fun _ _ _ => rfl
    have hCE_append_cons : ∀ (L₁ L₂ : List (Fin V.n)) (h : Fin V.n),
        chainEdges (L₁ ++ h :: L₂) = chainEdges (L₁ ++ [h]) ++ chainEdges (h :: L₂) := by
      intro L₁ L₂ h
      induction L₁ with
      | nil => rfl
      | cons a tl ih =>
        cases tl with
        | nil => rfl
        | cons b tl' =>
          change ({a, b} : Finset (Fin V.n)) :: chainEdges ((b :: tl') ++ h :: L₂) =
            ({a, b} : Finset (Fin V.n)) :: chainEdges ((b :: tl') ++ [h]) ++ chainEdges (h :: L₂)
          rw [ih, List.cons_append]
          rfl
    have hRTG_mono : ∀ {r p : Fin V.n → Fin V.n → Prop} {u v : Fin V.n},
        Relation.ReflTransGen r u v → (∀ a b, r a b → p a b) → Relation.ReflTransGen p u v := by
      intro r p u v hRel hImp
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact ih.tail (hImp _ _ hab)
    let vertsOf : List (Finset (Fin V.n)) → Finset (Fin V.n) :=
      fun L => Finset.univ.filter (fun u => ∃ s ∈ L, u ∈ s)
    let deg : List (Finset (Fin V.n)) → Fin V.n → ℕ :=
      fun L u => (L.filter (fun s => decide (u ∈ s))).length
    have hPermVerts : ∀ {L₁ L₂ : List (Finset (Fin V.n))}, L₁.Perm L₂ → vertsOf L₁ = vertsOf L₂ := by
      intro L₁ L₂ hP
      ext u
      simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hP.mem_iff.mp hs, hu⟩,
             fun ⟨s, hs, hu⟩ => ⟨s, hP.mem_iff.mpr hs, hu⟩⟩
    have hPermDeg : ∀ {L₁ L₂ : List (Finset (Fin V.n))}, L₁.Perm L₂ → ∀ u, deg L₁ u = deg L₂ u := by
      intro L₁ L₂ hP u
      exact (hP.filter (fun s => decide (u ∈ s))).length_eq
    have hPermConn : ∀ {L₁ L₂ : List (Finset (Fin V.n))}, L₁.Perm L₂ →
        IsSimpleGraphConn (vertsOf L₂) L₂ → IsSimpleGraphConn (vertsOf L₁) L₁ := by
      intro L₁ L₂ hP ⟨hNe, hPath⟩
      rw [hPermVerts hP]
      refine ⟨hNe, fun u hu v hv => ?_⟩
      exact hRTG_mono (hPath u hu v hv) (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hP.mem_iff.mpr hc, ha, hb⟩)
    have hDegFilter : ∀ u : Fin V.n, u ∉ e →
        deg lkEdges u = (V.tets.filter (fun t => decide (insert u e ⊆ tetFinset t))).length := by
      intro u hu_not_e
      dsimp only [deg, lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 2
      funext t
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.insert_subset_iff]
      exact ⟨fun ⟨⟨hu, _⟩, he⟩ => ⟨hu, he⟩, fun ⟨hu, he⟩ => ⟨⟨hu, hu_not_e⟩, he⟩⟩
    have hBdryIff : (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) ↔
        (∃ u ∈ lkVerts, deg lkEdges u = 1) := by
      constructor
      · rintro ⟨f, ⟨hf_card, hf_len⟩, he_sub⟩
        have hsdiff_card : (f \ e).card = 1 := by
          have h := Finset.card_sdiff_add_card_eq_card he_sub
          omega
        rcases Finset.card_eq_one.mp hsdiff_card with ⟨u, hu_eq⟩
        have hu_mem : u ∈ f \ e := by rw [hu_eq]; exact Finset.mem_singleton_self u
        have hu_not_e : u ∉ e := (Finset.mem_sdiff.mp hu_mem).2
        have hf_eq : insert u e = f := by
          ext x
          have hunion : (f \ e) ∪ e = f := Finset.sdiff_union_of_subset he_sub
          rw [← hunion, hu_eq]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        have hdeg1 : deg lkEdges u = 1 := by
          rw [hDegFilter u hu_not_e, hf_eq]
          exact hf_len
        have hfilt_ne : lkEdges.filter (fun s => decide (u ∈ s)) ≠ [] := by
          intro hnil
          have h0 : deg lkEdges u = 0 := by dsimp only [deg]; rw [hnil]; rfl
          omega
        rcases List.exists_mem_of_ne_nil _ hfilt_ne with ⟨s, hs_filt⟩
        rcases List.mem_filter.mp hs_filt with ⟨hs_lk, hu_s⟩
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs_lk, of_decide_eq_true hu_s⟩, hdeg1⟩
      · rintro ⟨u, hu_lk, hdeg1⟩
        rcases Finset.mem_filter.mp hu_lk with ⟨_, s, hs_lk, hu_s⟩
        rcases List.mem_map.mp hs_lk with ⟨t₀, _, hs_eq⟩
        rw [← hs_eq] at hu_s
        have hu_not_e : u ∉ e := (Finset.mem_sdiff.mp hu_s).2
        refine ⟨insert u e, ⟨?_, ?_⟩, Finset.subset_insert u e⟩
        · rw [Finset.card_insert_of_notMem hu_not_e, he_card]
        · rw [← hDegFilter u hu_not_e]
          exact hdeg1
    have hChainInd : ∀ (tl : List (Fin V.n)) (a b : Fin V.n),
        (a :: b :: tl).Nodup →
        let W := a :: b :: tl
        let last := (b :: tl).getLast (List.cons_ne_nil b tl)
        a ≠ last ∧
        vertsOf (chainEdges W) = W.toFinset ∧
        (∀ x ∈ W,
          Relation.ReflTransGen (fun p q => ∃ c ∈ chainEdges W, p ∈ c ∧ q ∈ c) a x ∧
          Relation.ReflTransGen (fun p q => ∃ c ∈ chainEdges W, p ∈ c ∧ q ∈ c) x a) ∧
        (∀ x : Fin V.n,
          deg (chainEdges W) x =
            if x = a ∨ x = last then 1 else if x ∈ W then 2 else 0) := by
      intro tl
      induction tl with
      | nil =>
        intro a b hNodup
        dsimp only
        have hab' : a ≠ b := by
          intro hEq
          exact (List.nodup_cons.mp hNodup).1 (by simp [hEq])
        refine ⟨hab', ?_, ?_, ?_⟩
        · ext u
          simp only [vertsOf, hCE_cons₂, hCE_sing, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_singleton, exists_eq_left, Finset.mem_insert, Finset.mem_singleton,
            List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
          · constructor
            · exact Relation.ReflTransGen.single ⟨{a, x}, by simp [hCE_cons₂, hCE_sing],
                by simp, by simp⟩
            · exact Relation.ReflTransGen.single ⟨{a, x}, by simp [hCE_cons₂, hCE_sing],
                by simp, by simp⟩
        · intro x
          dsimp only [deg]
          rw [hCE_cons₂, hCE_sing]
          by_cases hxa : x = a
          · subst hxa
            simp
          · by_cases hxb : x = b
            · subst hxb
              simp [hxa]
            · have hxnot : ¬ (x ∈ ({a, b} : Finset (Fin V.n))) := by simp [hxa, hxb]
              simp [hxa, hxb, hxnot]
      | cons c tl' ih =>
        intro a b hNodup
        dsimp only
        have hNodup_cons := List.nodup_cons.mp hNodup
        have ha_not : a ∉ b :: c :: tl' := hNodup_cons.1
        have hNodup' : (b :: c :: tl').Nodup := hNodup_cons.2
        have hLastCons : (b :: c :: tl').getLast (List.cons_ne_nil b (c :: tl')) =
            (c :: tl').getLast (List.cons_ne_nil c tl') :=
          List.getLast_cons (List.cons_ne_nil c tl')
        let last := (c :: tl').getLast (List.cons_ne_nil c tl')
        have ha_ne_last : a ≠ (b :: c :: tl').getLast (List.cons_ne_nil b (c :: tl')) := by
          rw [hLastCons]
          intro hEq
          apply ha_not
          rw [hEq]
          exact List.mem_cons_of_mem b (List.getLast_mem (List.cons_ne_nil c tl'))
        obtain ⟨hb_ne_last, hVerts', hConn', hDeg'⟩ := ih b c hNodup'
        have hab : a ≠ b := fun hEq => ha_not (hEq ▸ List.mem_cons_self)
        refine ⟨ha_ne_last, ?_, ?_, ?_⟩
        · ext u
          rw [hCE_cons₂]
          simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
          have hVertsMem : ∀ z, (∃ s ∈ chainEdges (b :: c :: tl'), z ∈ s) ↔ z ∈ b :: c :: tl' := by
            intro z
            have hz := Finset.ext_iff.mp hVerts' z
            simpa only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_toFinset] using hz
          constructor
          · rintro ⟨s, rfl | hs', hu_s⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
              rcases hu_s with rfl | rfl <;> simp [List.mem_toFinset]
            · have hz := (hVertsMem u).mp ⟨s, hs', hu_s⟩
              exact List.mem_toFinset.mpr (List.mem_cons_of_mem a hz)
          · intro hu_W
            rw [List.mem_toFinset, List.mem_cons] at hu_W
            rcases hu_W with rfl | hu_tl
            · exact ⟨{u, b}, Or.inl rfl, by simp⟩
            · rcases (hVertsMem u).mpr hu_tl with ⟨s, hs', hu_s⟩
              exact ⟨s, Or.inr hs', hu_s⟩
        · intro x hx
          rw [List.mem_cons] at hx
          have h_ab : Relation.ReflTransGen
              (fun p q => ∃ d ∈ chainEdges (a :: b :: c :: tl'), p ∈ d ∧ q ∈ d) a b :=
            Relation.ReflTransGen.single ⟨{a, b}, by simp [hCE_cons₂], by simp, by simp⟩
          have h_ba : Relation.ReflTransGen
              (fun p q => ∃ d ∈ chainEdges (a :: b :: c :: tl'), p ∈ d ∧ q ∈ d) b a :=
            Relation.ReflTransGen.single ⟨{a, b}, by simp [hCE_cons₂], by simp, by simp⟩
          rcases hx with rfl | hx'
          · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
          · obtain ⟨h_bx, h_xb⟩ := hConn' x hx'
            have hLift_bx : Relation.ReflTransGen
                (fun p q => ∃ d ∈ chainEdges (a :: b :: c :: tl'), p ∈ d ∧ q ∈ d) b x :=
              hRTG_mono h_bx (fun p q ⟨d, hd, hp, hq⟩ =>
                ⟨d, by rw [hCE_cons₂]; exact List.mem_cons_of_mem _ hd, hp, hq⟩)
            have hLift_xb : Relation.ReflTransGen
                (fun p q => ∃ d ∈ chainEdges (a :: b :: c :: tl'), p ∈ d ∧ q ∈ d) x b :=
              hRTG_mono h_xb (fun p q ⟨d, hd, hp, hq⟩ =>
                ⟨d, by rw [hCE_cons₂]; exact List.mem_cons_of_mem _ hd, hp, hq⟩)
            exact ⟨h_ab.trans hLift_bx, hLift_xb.trans h_ba⟩
        · intro x
          have hDegStep : deg (chainEdges (a :: b :: c :: tl')) x =
              (if x ∈ ({a, b} : Finset (Fin V.n)) then 1 else 0) + deg (chainEdges (b :: c :: tl')) x := by
            dsimp only [deg]
            rw [hCE_cons₂, List.filter_cons]
            by_cases hxab : x ∈ ({a, b} : Finset (Fin V.n))
            · simp [hxab]; omega
            · simp [hxab]
          rw [hDegStep, hDeg' x, hLastCons]
          by_cases hxa : x = a
          · subst hxa
            have hx_ne_last : x ≠ (c :: tl').getLast (List.cons_ne_nil c tl') := by
              rwa [← hLastCons]
            simp [hab, hx_ne_last, ha_not]
          · by_cases hxb : x = b
            · subst hxb
              simp [hxa, hb_ne_last]
            · have hx_not_ab : x ∉ ({a, b} : Finset (Fin V.n)) := by simp [hxa, hxb]
              simp only [hx_not_ab, ↓reduceIte, zero_add]
              by_cases hxl : x = (c :: tl').getLast (List.cons_ne_nil c tl')
              · rw [hxl]
                simp
              · simp only [hxa, hxb, hxl, or_false, false_or, ↓reduceIte, List.mem_cons]
    rcases hOr with ⟨W, hNodup, hLen2, hPerm⟩ | ⟨W, u₀, hNodup, hLen3, hHead, hPerm⟩
    · rcases W with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at hLen2
      · simp at hLen2
      · obtain ⟨ha_ne_last, hVertsW, hConnW, hDegW⟩ := hChainInd tl a b hNodup
        let last := (b :: tl).getLast (List.cons_ne_nil b tl)
        have hConnCE : IsSimpleGraphConn (vertsOf (chainEdges (a :: b :: tl))) (chainEdges (a :: b :: tl)) := by
          rw [hVertsW]
          refine ⟨⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩, fun u hu v hv => ?_⟩
          rw [List.mem_toFinset] at hu hv
          exact (hConnW u hu).2.trans (hConnW v hv).1
        have hConnLk : IsSimpleGraphConn lkVerts lkEdges := hPermConn hPerm hConnCE
        have hVertsLk : lkVerts = (a :: b :: tl).toFinset :=
          (hPermVerts hPerm).trans hVertsW
        have hDeg1Set : lkVerts.filter (fun u => deg lkEdges u = 1) = {a, last} := by
          ext u
          simp only [Finset.mem_filter, hVertsLk, List.mem_toFinset, hPermDeg hPerm u,
            hDegW u, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hu_mem, hdeg⟩
            split_ifs at hdeg with hor
            · exact hor
            · omega
          · intro hor
            have hor' : u = a ∨ u = (b :: tl).getLast (List.cons_ne_nil b tl) := hor
            refine ⟨?_, by rw [if_pos hor']⟩
            rcases hor' with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (List.getLast_mem (List.cons_ne_nil b tl))
        have hExDeg1 : ∃ u ∈ lkVerts, deg lkEdges u = 1 := by
          refine ⟨a, ?_, ?_⟩
          · rw [hVertsLk, List.mem_toFinset]; exact List.mem_cons_self
          · rw [hPermDeg hPerm a, hDegW a]; simp
        have hExBdry : ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f := hBdryIff.mpr hExDeg1
        refine ⟨hConnLk, fun _ => ⟨?_, ?_⟩, fun hNot => absurd hExBdry hNot⟩
        · change (lkVerts.filter (fun u => deg lkEdges u = 1)).card = 2
          rw [hDeg1Set]
          exact Finset.card_pair ha_ne_last
        · intro u hu
          change deg lkEdges u = 1 ∨ deg lkEdges u = 2
          rw [hPermDeg hPerm u, hDegW u]
          rw [hVertsLk, List.mem_toFinset] at hu
          split_ifs with hor
          · exact Or.inl rfl
          · exact Or.inr rfl
    · rcases W with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
      · simp at hLen3
      · simp at hLen3
      · simp at hLen3
      · simp only [List.head?_cons, Option.some.injEq] at hHead
        subst hHead
        let W₀ := a :: b :: c :: tl
        let tailW := b :: c :: tl
        let last := tailW.getLast (List.cons_ne_nil b (c :: tl))
        obtain ⟨ha_ne_last, hVertsW, hConnW, hDegW⟩ := hChainInd (c :: tl) a b hNodup
        have hSplitW : W₀ = (a :: tailW.dropLast) ++ [last] := by
          dsimp only [W₀, last]
          rw [List.cons_append, List.dropLast_append_getLast (List.cons_ne_nil b (c :: tl))]
        have hCycleCE : chainEdges (W₀ ++ [a]) = chainEdges W₀ ++ [{last, a}] := by
          have h1 : W₀ ++ [a] = (a :: tailW.dropLast) ++ last :: [a] := by
            nth_rw 1 [hSplitW]
            rw [List.append_assoc, List.singleton_append]
          rw [h1, hCE_append_cons, ← hSplitW]
          rfl
        have hLastMem : last ∈ W₀ :=
          List.mem_cons_of_mem a (List.getLast_mem (List.cons_ne_nil b (c :: tl)))
        have hVertsCyc : vertsOf (chainEdges (W₀ ++ [a])) = W₀.toFinset := by
          rw [hCycleCE]
          ext u
          simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
            List.mem_singleton]
          have hVertsMem : ∀ z, (∃ s ∈ chainEdges W₀, z ∈ s) ↔ z ∈ W₀ := by
            intro z
            have hz := Finset.ext_iff.mp hVertsW z
            simpa only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_toFinset] using hz
          constructor
          · rintro ⟨s, hs | rfl, hu_s⟩
            · exact List.mem_toFinset.mpr ((hVertsMem u).mp ⟨s, hs, hu_s⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
              rcases hu_s with rfl | rfl
              · exact List.mem_toFinset.mpr hLastMem
              · exact List.mem_toFinset.mpr List.mem_cons_self
          · intro hu_W
            rw [List.mem_toFinset] at hu_W
            rcases (hVertsMem u).mpr hu_W with ⟨s, hs, hu_s⟩
            exact ⟨s, Or.inl hs, hu_s⟩
        have hConnCyc : IsSimpleGraphConn (vertsOf (chainEdges (W₀ ++ [a]))) (chainEdges (W₀ ++ [a])) := by
          rw [hVertsCyc, hCycleCE]
          refine ⟨⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩, fun u hu v hv => ?_⟩
          rw [List.mem_toFinset] at hu hv
          have hPath := (hConnW u hu).2.trans (hConnW v hv).1
          exact hRTG_mono hPath
            (fun p q ⟨d, hd, hp, hq⟩ => ⟨d, List.mem_append_left _ hd, hp, hq⟩)
        have hDegCyc : ∀ u ∈ W₀, deg (chainEdges (W₀ ++ [a])) u = 2 := by
          intro u hu
          dsimp only [deg]
          rw [hCycleCE, List.filter_append, List.length_append]
          change deg (chainEdges W₀) u +
            (([{last, a}] : List (Finset (Fin V.n))).filter (fun s => decide (u ∈ s))).length = 2
          rw [hDegW u]
          change (if u = a ∨ u = last then 1 else if u ∈ W₀ then 2 else 0) +
            (([{last, a}] : List (Finset (Fin V.n))).filter (fun s => decide (u ∈ s))).length = 2
          by_cases hor : u = a ∨ u = last
          · have hmem_la : u ∈ ({last, a} : Finset (Fin V.n)) := by
              rcases hor with rfl | rfl <;> simp
            rw [if_pos hor, List.filter_cons]
            simp [hmem_la]
          · have hnot_la : u ∉ ({last, a} : Finset (Fin V.n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl)
              · exact hor (Or.inr rfl)
              · exact hor (Or.inl rfl)
            rw [if_neg hor, if_pos hu, List.filter_cons]
            simp [hnot_la]
        have hConnLk : IsSimpleGraphConn lkVerts lkEdges := hPermConn hPerm hConnCyc
        have hVertsLk : lkVerts = W₀.toFinset := (hPermVerts hPerm).trans hVertsCyc
        have hAllDeg2 : ∀ u ∈ lkVerts, deg lkEdges u = 2 := by
          intro u hu
          rw [hVertsLk, List.mem_toFinset] at hu
          rw [hPermDeg hPerm u]
          exact hDegCyc u hu
        have hNotBdry : ¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f := by
          intro hEx
          rcases hBdryIff.mp hEx with ⟨u, hu_lk, hdeg1⟩
          have hdeg2 := hAllDeg2 u hu_lk
          omega
        exact ⟨hConnLk, fun hEx => absurd hEx hNotBdry, fun _ u hu => hAllDeg2 u hu⟩
  have hAllWitness :
      let V₀ := truncNhdCombMan m K' f'
      let chainEdges : List (Fin V₀.n) → List (Finset (Fin V₀.n)) :=
        fun W => List.zipWith (fun u v => ({u, v} : Finset (Fin V₀.n))) W W.tail
      ∀ e : Finset (Fin V₀.n), e.card = 2 → V₀.isSimplexOf e →
        3 ≤ (e.biUnion (truncNhdVertSupp m K' f')).card →
        let lkEdges := (V₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        (∃ W : List (Fin V₀.n), W.Nodup ∧ 2 ≤ W.length ∧ lkEdges.Perm (chainEdges W)) ∨
        (∃ (W : List (Fin V₀.n)) (u₀ : Fin V₀.n),
          W.Nodup ∧ 3 ≤ W.length ∧ W.head? = some u₀ ∧ lkEdges.Perm (chainEdges (W ++ [u₀]))) := by
    dsimp only [truncNhdCombMan, CombMan3.isSimplexOf]
    have hP23 : ∀ {n : ℕ} {x y z w : Fin n}, tetFinset (z, x, y, w) = {x, y, z, w} := by
      intro n x y z w; ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hP24 : ∀ {n : ℕ} {x y z w : Fin n}, tetFinset (z, x, w, y) = {x, y, z, w} := by
      intro n x y z w; ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hP24s : ∀ {n : ℕ} {x y z w : Fin n}, tetFinset (w, x, z, y) = {x, y, z, w} := by
      intro n x y z w; ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hP34 : ∀ {n : ℕ} {x y z w : Fin n}, tetFinset (z, w, x, y) = {x, y, z, w} := by
      intro n x y z w; ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hP34s : ∀ {n : ℕ} {x y z w : Fin n}, tetFinset (w, z, x, y) = {x, y, z, w} := by
      intro n x y z w; ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hP14 : ∀ {n : ℕ} {x y z w : Fin n}, tetFinset (x, z, w, y) = {x, y, z, w} := by
      intro n x y z w; ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hP14s : ∀ {n : ℕ} {x y z w : Fin n}, tetFinset (x, w, z, y) = {x, y, z, w} := by
      intro n x y z w; ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hP13 : ∀ {n : ℕ} {x y z w : Fin n}, tetFinset (x, z, y, w) = {x, y, z, w} := by
      intro n x y z w; ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hP13s : ∀ {n : ℕ} {x y z w : Fin n}, tetFinset (x, w, y, z) = {x, y, z, w} := by
      intro n x y z w; ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hSub3_12 : ∀ {n : ℕ} {p q r : Fin n}, ({p, q} : Finset (Fin n)) ⊆ {p, q, r} := by
      intro n p q r z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hSub3_13 : ∀ {n : ℕ} {p q r : Fin n}, ({p, r} : Finset (Fin n)) ⊆ {p, q, r} := by
      intro n p q r z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hSub3_23 : ∀ {n : ℕ} {p q r : Fin n}, ({q, r} : Finset (Fin n)) ⊆ {p, q, r} := by
      intro n p q r z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hFourPerm : ∀ {n : ℕ} {z a b c w x y : Fin n},
        ({a, b, c} : Finset (Fin n)) = {w, x, y} → tetFinset (z, a, b, c) = {x, y, z, w} := by
      intro n z a b c w x y hEq
      ext u
      have hu := Finset.ext_iff.mp hEq u
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      tauto
    have hOrientTet : ∀ {n : ℕ} (pos : Fin n → R3) (q : Fin n × Fin n × Fin n × Fin n),
        tetFinset (truncNhdOrientTet pos q) = tetFinset q := by
      intro n pos q
      by_cases h : 0 < det3Vec (pos q.2.1 - pos q.1) (pos q.2.2.1 - pos q.1) (pos q.2.2.2 - pos q.1)
      · rw [truncNhdOrientTet, if_pos h]
      · rw [truncNhdOrientTet, if_neg h]
        ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hFilterOrient : ∀ {n : ℕ} {pos : Fin n → R3} {e : Finset (Fin n)}
        {raw : List (Fin n × Fin n × Fin n × Fin n)},
        (((raw.map (truncNhdOrientTet pos)).filter
          (fun s => decide (e ⊆ tetFinset s))).map (fun s => tetFinset s \ e)) =
        (raw.filter (fun q => decide (e ⊆ tetFinset q))).map (fun q => tetFinset q \ e) := by
      intro n pos e raw
      rw [List.filter_map, List.map_map]
      congr 1
      · funext q; simp only [Function.comp_apply, hOrientTet]
      · congr 1; funext q; simp only [Function.comp_apply, hOrientTet]
    let nV := truncNhdVertCard m K' f'
    let tetsV := truncNhdTets m K' f'
    let chainEdges : List (Fin nV) → List (Finset (Fin nV)) :=
      fun W => List.zipWith (fun u v => ({u, v} : Finset (Fin nV))) W W.tail
    let X₀ := truncNhdX0 m K' f'
    let VF := truncNhdVertFinset m K' f'
    let vSupp := truncNhdVertSupp m K' f'
    let mk := truncNhdMkVert m K' f'
    have hBiUnionSub : ∀ {s₁ s₂ : Finset (Fin nV)}, s₁ ⊆ s₂ →
        s₁.biUnion vSupp ⊆ s₂.biUnion vSupp := by
      intro s₁ s₂ hsub z hz
      rcases Finset.mem_biUnion.mp hz with ⟨u, hu, hzu⟩
      exact Finset.mem_biUnion.mpr ⟨u, hsub hu, hzu⟩
    have hCE_sing : ∀ u : Fin nV, chainEdges [u] = [] := fun _ => rfl
    have hCE_cons₂ : ∀ (u v : Fin nV) (rest : List (Fin nV)),
        chainEdges (u :: v :: rest) = ({u, v} : Finset (Fin nV)) :: chainEdges (v :: rest) :=
      fun _ _ _ => rfl
    have hCE_append_cons : ∀ (L₁ L₂ : List (Fin nV)) (h : Fin nV),
        chainEdges (L₁ ++ h :: L₂) = chainEdges (L₁ ++ [h]) ++ chainEdges (h :: L₂) := by
      intro L₁ L₂ h
      induction L₁ with
      | nil => rfl
      | cons a tl ih =>
        cases tl with
        | nil => rfl
        | cons b tl' =>
          change ({a, b} : Finset (Fin nV)) :: chainEdges ((b :: tl') ++ h :: L₂) =
            ({a, b} : Finset (Fin nV)) :: chainEdges ((b :: tl') ++ [h]) ++ chainEdges (h :: L₂)
          rw [ih, List.cons_append]
          rfl
    have hCE_reverse : ∀ (L : List (Fin nV)),
        chainEdges L.reverse = (chainEdges L).reverse := by
      intro L
      induction L with
      | nil => rfl
      | cons a tl ih =>
        cases tl with
        | nil => rfl
        | cons b tl' =>
          have hrev : (a :: b :: tl').reverse = tl'.reverse ++ b :: [a] := by
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          rw [hrev, hCE_append_cons]
          have hrev2 : tl'.reverse ++ [b] = (b :: tl').reverse := (List.reverse_cons).symm
          rw [hrev2, ih]
          simp only [hCE_cons₂, hCE_sing, List.reverse_cons, Finset.pair_comm b a]
    have hSuppMemVF : ∀ u : Fin nV, vSupp u ∈ VF :=
      fun u => ((truncNhdVertEquiv m K' f').symm u).2
    have hSuppInj : Function.Injective vSupp :=
      fun u₁ u₂ hEq => (truncNhdVertEquiv m K' f').symm.injective (Subtype.ext hEq)
    have hMkSupp : ∀ u : Fin nV, mk (vSupp u) = u := by
      intro u
      dsimp only [mk, truncNhdMkVert]
      rw [dif_pos (hSuppMemVF u)]
      exact (truncNhdVertEquiv m K' f').apply_symm_apply u
    have hSuppMk : ∀ {s : Finset (Fin K'.n)}, s ∈ VF → vSupp (mk s) = s := by
      intro s hs
      dsimp only [vSupp, truncNhdVertSupp, mk, truncNhdMkVert]
      rw [dif_pos hs, (truncNhdVertEquiv m K' f').symm_apply_apply]
    have hSingVF : ∀ {a : Fin K'.n}, a ∈ X₀ → ({a} : Finset (Fin K'.n)) ∈ VF :=
      fun ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    have hPairVF : ∀ {a b : Fin K'.n} {t},
        t ∈ K'.tets → a ∈ tetFinset t → b ∈ tetFinset t → a ∈ X₀ → b ∉ X₀ →
        ({a, b} : Finset (Fin K'.n)) ∈ VF := by
      intro a b t ht ha_t hb_t ha_X hb_notX
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩)
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
      exact ⟨⟨ha_X, Finset.mem_univ b, hb_notX⟩, decide_eq_true ⟨t, ht, ha_t, hb_t⟩⟩
    have hVertCard1 : ∀ u : Fin nV, (vSupp u).card = 1 →
        ∃ a ∈ X₀, vSupp u = {a} ∧ u = mk {a} := by
      intro u hc1
      have hu := hSuppMemVF u
      dsimp only [VF, truncNhdVertFinset] at hu
      rcases Finset.mem_union.mp hu with hSing | hPair
      · rcases Finset.mem_image.mp hSing with ⟨a, haX, ha_eq⟩
        have hSuppEq : vSupp u = {a} := ha_eq.symm
        exact ⟨a, haX, hSuppEq, by rw [← hMkSupp u, hSuppEq]⟩
      · rcases Finset.mem_image.mp hPair with ⟨p, hp, hp_eq⟩
        have hp_prod := (Finset.mem_filter.mp hp).1
        rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
        have hp2_not : p.2 ∉ X₀ := (Finset.mem_sdiff.mp hp2).2
        have hne : p.1 ≠ p.2 := fun h => hp2_not (h ▸ hp1)
        have hc2 : (vSupp u).card = 2 := by
          rw [← hp_eq]; exact Finset.card_pair hne
        omega
    have hVertCard2 : ∀ u : Fin nV, (vSupp u).card = 2 →
        ∃ a ∈ X₀, ∃ b ∉ X₀, vSupp u = {a, b} ∧ u = mk {a, b} := by
      intro u hc2
      have hu := hSuppMemVF u
      dsimp only [VF, truncNhdVertFinset] at hu
      rcases Finset.mem_union.mp hu with hSing | hPair
      · rcases Finset.mem_image.mp hSing with ⟨a, _, ha_eq⟩
        have hc1 : (vSupp u).card = 1 := by
          rw [← ha_eq, Finset.card_singleton]
        omega
      · rcases Finset.mem_image.mp hPair with ⟨p, hp, hp_eq⟩
        have hp_prod := (Finset.mem_filter.mp hp).1
        rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
        have hp2_not : p.2 ∉ X₀ := (Finset.mem_sdiff.mp hp2).2
        have hSuppEq : vSupp u = {p.1, p.2} := hp_eq.symm
        exact ⟨p.1, hp1, p.2, hp2_not, hSuppEq, by rw [← hMkSupp u, hSuppEq]⟩
    have hMkSingNePair : ∀ {a a' b : Fin K'.n},
        a ∈ X₀ → ({a', b} : Finset (Fin K'.n)) ∈ VF → b ∉ X₀ → mk {a} ≠ mk {a', b} := by
      intro a a' b ha hVF hb hEq
      have hs : ({a} : Finset (Fin K'.n)) = {a', b} := by
        rw [← hSuppMk (hSingVF ha), ← hSuppMk hVF, hEq]
      have hb_in : b ∈ ({a} : Finset (Fin K'.n)) := by rw [hs]; simp
      rw [Finset.mem_singleton] at hb_in
      exact hb (hb_in ▸ ha)
    have hMkSingNe : ∀ {a₁ a₂ : Fin K'.n},
        a₁ ∈ X₀ → a₂ ∈ X₀ → a₁ ≠ a₂ → mk {a₁} ≠ mk {a₂} := by
      intro a₁ a₂ ha₁ ha₂ hne hEq
      apply hne
      have hs : ({a₁} : Finset (Fin K'.n)) = {a₂} := by
        rw [← hSuppMk (hSingVF ha₁), ← hSuppMk (hSingVF ha₂), hEq]
      exact Finset.singleton_inj.mp hs
    have hMkPairNe : ∀ {a₁ b₁ a₂ b₂ : Fin K'.n},
        ({a₁, b₁} : Finset (Fin K'.n)) ∈ VF → ({a₂, b₂} : Finset (Fin K'.n)) ∈ VF →
        a₁ ∈ X₀ → b₁ ∉ X₀ → a₂ ∈ X₀ → b₂ ∉ X₀ → (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
        mk {a₁, b₁} ≠ mk {a₂, b₂} := by
      intro a₁ b₁ a₂ b₂ h₁ h₂ ha₁ hb₁ ha₂ hb₂ hne hEq
      have hs : ({a₁, b₁} : Finset (Fin K'.n)) = {a₂, b₂} := by
        rw [← hSuppMk h₁, ← hSuppMk h₂, hEq]
      have ha₁_in : a₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by rw [← hs]; simp
      have hb₁_in : b₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by rw [← hs]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_in hb₁_in
      have ha_eq : a₁ = a₂ := ha₁_in.resolve_right (fun h => hb₂ (h ▸ ha₁))
      have hb_eq : b₁ = b₂ := hb₁_in.resolve_left (fun h => hb₁ (h ▸ ha₂))
      rcases hne with hna | hnb
      · exact hna ha_eq
      · exact hnb hb_eq
    have hTetCard4 : ∀ t ∈ K'.tets, (tetFinset t).card = 4 := by
      intro t ht
      rcases t with ⟨v₀, v₁, v₂, v₃⟩
      have hDet := hValid.2.2.2.1 (v₀, v₁, v₂, v₃) ht
      have h01 : v₀ ≠ v₁ := by intro h; subst h; unfold det3Vec at hDet; simp at hDet
      have h02 : v₀ ≠ v₂ := by intro h; subst h; unfold det3Vec at hDet; simp at hDet
      have h03 : v₀ ≠ v₃ := by intro h; subst h; unfold det3Vec at hDet; simp at hDet
      have h12 : v₁ ≠ v₂ := by
        intro h; subst h; have h0 : det3Vec (K'.pos v₁ - K'.pos v₀) (K'.pos v₁ - K'.pos v₀) (K'.pos v₃ - K'.pos v₀) = 0 := by unfold det3Vec; ring
        linarith
      have h13 : v₁ ≠ v₃ := by
        intro h; subst h; have h0 : det3Vec (K'.pos v₁ - K'.pos v₀) (K'.pos v₂ - K'.pos v₀) (K'.pos v₁ - K'.pos v₀) = 0 := by unfold det3Vec; ring
        linarith
      have h23 : v₂ ≠ v₃ := by
        intro h; subst h; have h0 : det3Vec (K'.pos v₁ - K'.pos v₀) (K'.pos v₂ - K'.pos v₀) (K'.pos v₂ - K'.pos v₀) = 0 := by unfold det3Vec; ring
        linarith
      dsimp only [tetFinset]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair h23]
    let lA : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Fin K'.n) :=
      fun t => (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
    let lB : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Fin K'.n) :=
      fun t => (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
    have hLA_mem : ∀ t v, v ∈ lA t ↔ v ∈ tetFinset t ∧ v ∈ X₀ := by
      intro t v; simp [lA, List.mem_finRange]
    have hLB_mem : ∀ t v, v ∈ lB t ↔ v ∈ tetFinset t ∧ v ∉ X₀ := by
      intro t v; simp [lB, List.mem_finRange]
    have hLA_pw : ∀ t, List.Pairwise (· < ·) (lA t) :=
      fun _ => (List.sortedLT_finRange K'.n).pairwise.filter _
    have hLB_pw : ∀ t, List.Pairwise (· < ·) (lB t) :=
      fun _ => (List.sortedLT_finRange K'.n).pairwise.filter _
    have hLA_len : ∀ t, (lA t).length = (tetFinset t ∩ X₀).card := by
      intro t
      have hnd : (lA t).Nodup := (List.nodup_finRange K'.n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext v; simp [hLA_mem]
    have hLB_len : ∀ t, (lB t).length = (tetFinset t \ X₀).card := by
      intro t
      have hnd : (lB t).Nodup := (List.nodup_finRange K'.n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext v; simp [hLB_mem]
    have hPairwiseLtEq : ∀ {L₁ L₂ : List (Fin K'.n)},
        List.Pairwise (· < ·) L₁ → List.Pairwise (· < ·) L₂ →
        (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
      intro L₁
      induction L₁ with
      | nil =>
        intro L₂ _ _ hMem
        cases L₂ with
        | nil => rfl
        | cons y ys => exfalso; exact List.not_mem_nil ((hMem y).mpr List.mem_cons_self)
      | cons x xs ih =>
        intro L₂ hP₁ hP₂ hMem
        cases L₂ with
        | nil => exfalso; exact List.not_mem_nil ((hMem x).mp List.mem_cons_self)
        | cons y ys =>
          rw [List.pairwise_cons] at hP₁ hP₂
          have hxy : x = y := by
            have hx_in := (hMem x).mp List.mem_cons_self
            have hy_in := (hMem y).mpr List.mem_cons_self
            rw [List.mem_cons] at hx_in hy_in
            rcases hx_in with rfl | hx_ys
            · rfl
            · rcases hy_in with rfl | hy_xs
              · rfl
              · exfalso; exact lt_asymm (hP₁.1 y hy_xs) (hP₂.1 x hx_ys)
          subst hxy
          congr 1
          refine ih hP₁.2 hP₂.2 (fun z => ?_)
          constructor
          · intro hz
            rcases List.mem_cons.mp ((hMem z).mp (List.mem_cons_of_mem x hz)) with rfl | hzy
            · exfalso; exact lt_irrefl z (hP₁.1 z hz)
            · exact hzy
          · intro hz
            rcases List.mem_cons.mp ((hMem z).mpr (List.mem_cons_of_mem x hz)) with rfl | hzx
            · exfalso; exact lt_irrefl z (hP₂.1 z hz)
            · exact hzx
    let emitLk : Finset (Fin nV) → (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
        List (Finset (Fin nV)) :=
      fun e t => ((truncNhdTetEmit m K' f' t).filter (fun s => decide (e ⊆ tetFinset s))).map
        (fun s => tetFinset s \ e)
    have hEmitSuppSub : ∀ t ∈ K'.tets, ∀ s ∈ truncNhdTetEmit m K' f' t,
        (tetFinset s).biUnion vSupp ⊆ tetFinset t := by
      intro t ht s hs
      have hSingSub : ∀ {a}, a ∈ lA t → vSupp (mk {a}) ⊆ tetFinset t := by
        intro a ha
        rcases (hLA_mem t a).mp ha with ⟨ha_t, ha_X⟩
        rw [hSuppMk (hSingVF ha_X)]
        exact Finset.singleton_subset_iff.mpr ha_t
      have hPairSub : ∀ {a b}, a ∈ lA t → b ∈ lB t → vSupp (mk {a, b}) ⊆ tetFinset t := by
        intro a b ha hb
        rcases (hLA_mem t a).mp ha with ⟨ha_t, ha_X⟩
        rcases (hLB_mem t b).mp hb with ⟨hb_t, hb_X⟩
        rw [hSuppMk (hPairVF ht ha_t hb_t ha_X hb_X)]
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      dsimp only [truncNhdTetEmit] at hs
      rcases List.mem_map.mp hs with ⟨q, hq, rfl⟩
      rw [hOrientTet]
      change q ∈ (match lA t, lB t with
        | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
        | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
        | [a₀, a₁, a₂], [b₀] =>
            [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
             (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
             (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
        | [a₀, a₁], [b₀, b₁] =>
            [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
             (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
             (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
        | _, _ => []) at hq
      refine Finset.biUnion_subset.mpr ?_
      rcases hLA : lA t with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
        rcases hLB : lB t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;>
        rw [hLA, hLB] at hq
      all_goals simp only [List.not_mem_nil, List.mem_cons, List.mem_singleton, or_false] at hq
      all_goals try contradiction
      · rcases hq with rfl
        intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hSingSub (by rw [hLA]; simp)
        · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
        · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
        · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
      · rcases hq with rfl | rfl | rfl
        · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
        · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
        · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hSingSub (by rw [hLA]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
      · rcases hq with rfl | rfl | rfl
        · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hSingSub (by rw [hLA]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
        · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hSingSub (by rw [hLA]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
        · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
      · rcases hq with rfl
        intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hSingSub (by rw [hLA]; simp)
        · exact hSingSub (by rw [hLA]; simp)
        · exact hSingSub (by rw [hLA]; simp)
        · exact hSingSub (by rw [hLA]; simp)
    have hFilterFlatMapEq : ∀ {α β : Type} (L : List α) (p : α → Bool) (g : α → List β),
        (∀ x ∈ L, p x = false → g x = []) → (L.filter p).flatMap g = L.flatMap g := by
      intro α β L p g hg
      induction L with
      | nil => rfl
      | cons x xs ih =>
        rw [List.filter_cons, List.flatMap_cons]
        cases hpx : p x
        · simp only [Bool.false_eq_true, ↓reduceIte, hg x List.mem_cons_self hpx, List.nil_append]
          exact ih (fun y hy => hg y (List.mem_cons_of_mem x hy))
        · simp only [↓reduceIte, List.flatMap_cons, ih (fun y hy => hg y (List.mem_cons_of_mem x hy))]
    have hLkFlatMap : ∀ (e : Finset (Fin nV)),
        let F₀ := e.biUnion vSupp
        let lkEdges := (tetsV.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        lkEdges = (K'.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))).flatMap (emitLk e) := by
      intro e F₀ lkEdges
      have h1 : lkEdges = K'.tets.flatMap (emitLk e) := by
        dsimp only [lkEdges, tetsV, truncNhdTets, emitLk]
        rw [List.filter_flatMap, List.map_flatMap]
      rw [h1]
      symm
      refine hFilterFlatMapEq K'.tets (fun t => decide (F₀ ⊆ tetFinset t)) (emitLk e) ?_
      intro t ht hdec
      have hNotSub : ¬ (F₀ ⊆ tetFinset t) := by simpa using hdec
      dsimp only [emitLk]
      have hEmpty : (truncNhdTetEmit m K' f' t).filter (fun s => decide (e ⊆ tetFinset s)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro s hs
        simp only [decide_eq_true_eq]
        intro he_sub
        exact hNotSub ((hBiUnionSub he_sub).trans (hEmitSuppSub t ht s hs))
      rw [hEmpty, List.map_nil]
    have hTetHit : ∀ {q : Fin nV × Fin nV × Fin nV × Fin nV} {x y z w : Fin nV},
        tetFinset q = {x, y, z, w} → z ≠ x → z ≠ y → w ≠ x → w ≠ y →
        decide (({x, y} : Finset (Fin nV)) ⊆ tetFinset q) = true ∧
        tetFinset q \ ({x, y} : Finset (Fin nV)) = {z, w} := by
      intro q x y z w hq hzx hzy hwx hwy
      rw [hq]
      refine ⟨decide_eq_true (fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl <;> simp), ?_⟩
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
        · exfalso; exact hnot (Or.inl rfl)
        · exfalso; exact hnot (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rintro (rfl | rfl); exact hzx rfl; exact hzy rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rintro (rfl | rfl); exact hwx rfl; exact hwy rfl⟩
    have hTetMissL : ∀ {q : Fin nV × Fin nV × Fin nV × Fin nV} {x y : Fin nV},
        x ∉ tetFinset q → decide (({x, y} : Finset (Fin nV)) ⊆ tetFinset q) = false := by
      intro q x y hx
      exact decide_eq_false (fun hsub => hx (hsub (Finset.mem_insert_self x {y})))
    have hTetMissR : ∀ {q : Fin nV × Fin nV × Fin nV × Fin nV} {x y : Fin nV},
        y ∉ tetFinset q → decide (({x, y} : Finset (Fin nV)) ⊆ tetFinset q) = false := by
      intro q x y hy
      exact decide_eq_false (fun hsub => hy (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))))
    have hTsSplit : ∀ (e : Finset (Fin nV)) (t₀ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        let F₀ := e.biUnion vSupp
        let lkEdges := (tetsV.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        F₀.card = 3 → t₀ ∈ K'.tets → F₀ ⊆ tetFinset t₀ →
        (∃ t₁ w₁, t₁ ∈ K'.tets ∧ w₁ ∉ F₀ ∧ tetFinset t₁ = insert w₁ F₀ ∧ lkEdges = emitLk e t₁) ∨
        (∃ t₁ w₁ t₂ w₂, t₁ ∈ K'.tets ∧ t₂ ∈ K'.tets ∧ w₁ ∉ F₀ ∧ w₂ ∉ F₀ ∧ w₁ ≠ w₂ ∧
          tetFinset t₁ = insert w₁ F₀ ∧ tetFinset t₂ = insert w₂ F₀ ∧
          lkEdges = emitLk e t₁ ++ emitLk e t₂) := by
      intro e t₀ F₀ lkEdges hF3 ht₀ hF_sub₀
      let ts := K'.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))
      have hLkTs : lkEdges = ts.flatMap (emitLk e) := hLkFlatMap e
      have hF_ne : F₀.Nonempty := Finset.card_pos.mp (by omega)
      have hF_simp : K'.isSimplexOf F₀ := ⟨hF_ne, t₀, ht₀, hF_sub₀⟩
      have hTsLen := hValid.2.2.2.2.2.1 F₀ hF3 hF_simp
      change ts.length = 1 ∨ ts.length = 2 at hTsLen
      have hTsNodup : (ts.map tetFinset).Nodup :=
        hValid.2.1.sublist (List.filter_sublist.map tetFinset)
      have hFourth : ∀ t ∈ ts, t ∈ K'.tets ∧ ∃ w, w ∉ F₀ ∧ tetFinset t = insert w F₀ := by
        intro t ht_ts
        rcases List.mem_filter.mp ht_ts with ⟨ht_K, hsub_dec⟩
        have hsub : F₀ ⊆ tetFinset t := of_decide_eq_true hsub_dec
        have hc4 := hTetCard4 t ht_K
        have hsdiff1 : (tetFinset t \ F₀).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hsub; omega
        rcases Finset.card_eq_one.mp hsdiff1 with ⟨w, hw_eq⟩
        have hw_mem : w ∈ tetFinset t \ F₀ := by rw [hw_eq]; exact Finset.mem_singleton_self w
        have hw_not : w ∉ F₀ := (Finset.mem_sdiff.mp hw_mem).2
        have htet_eq : tetFinset t = insert w F₀ := by
          ext z
          have hunion := Finset.sdiff_union_of_subset hsub
          rw [← hunion, hw_eq]
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        exact ⟨ht_K, w, hw_not, htet_eq⟩
      rcases hTsLen with hLen1 | hLen2
      · left
        rcases ts with _ | ⟨t₁, _ | _⟩
        · simp at hLen1
        · obtain ⟨ht₁, w₁, hw₁_not, htet₁⟩ := hFourth t₁ List.mem_cons_self
          refine ⟨t₁, w₁, ht₁, hw₁_not, htet₁, ?_⟩
          rw [hLkTs]; simp
        · simp at hLen1
      · right
        rcases ts with _ | ⟨t₁, _ | ⟨t₂, _ | _⟩⟩
        · simp at hLen2
        · simp at hLen2
        · obtain ⟨ht₁, w₁, hw₁_not, htet₁⟩ := hFourth t₁ List.mem_cons_self
          obtain ⟨ht₂, w₂, hw₂_not, htet₂⟩ := hFourth t₂ (List.mem_cons_of_mem t₁ List.mem_cons_self)
          have hw_ne : w₁ ≠ w₂ := by
            intro hEq
            rw [List.map_cons, List.map_cons, List.nodup_cons] at hTsNodup
            exact hTsNodup.1 (List.mem_cons.mpr (Or.inl (by rw [htet₁, htet₂, hEq])))
          refine ⟨t₁, w₁, t₂, w₂, ht₁, ht₂, hw₁_not, hw₂_not, hw_ne, htet₁, htet₂, ?_⟩
          rw [hLkTs]; simp
        · simp at hLen2
    have hSpokeGlue : ∀ (e : Finset (Fin nV)) (h : Fin nV)
        (t₀ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        let F₀ := e.biUnion vSupp
        let lkEdges := (tetsV.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        F₀.card = 3 → t₀ ∈ K'.tets → F₀ ⊆ tetFinset t₀ → vSupp h \ F₀ = ∅ →
        (∀ t w, t ∈ K'.tets → w ∉ F₀ → tetFinset t = insert w F₀ →
          ∃ P : List (Fin nV), 1 ≤ P.length ∧ P.Nodup ∧
            (∀ u ∈ P, vSupp u \ F₀ = {w}) ∧ (emitLk e t).Perm (chainEdges (h :: P))) →
        ∃ W : List (Fin nV), W.Nodup ∧ 2 ≤ W.length ∧ lkEdges.Perm (chainEdges W) := by
      intro e h t₀ F₀ lkEdges hF3 ht₀ hF_sub₀ hh_empty hSpoke
      rcases hTsSplit e t₀ hF3 ht₀ hF_sub₀ with
        ⟨t₁, w₁, ht₁, hw₁_not, htet₁, hLk₁⟩ |
        ⟨t₁, w₁, t₂, w₂, ht₁, ht₂, hw₁_not, hw₂_not, hw_ne, htet₁, htet₂, hLk₁₂⟩
      · obtain ⟨P₁, hP₁_len, hP₁_nd, hP₁_supp, hP₁_perm⟩ := hSpoke t₁ w₁ ht₁ hw₁_not htet₁
        refine ⟨h :: P₁, ?_, by simp; omega, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hh_mem => ?_, hP₁_nd⟩
          have h1 := hP₁_supp h hh_mem
          rw [hh_empty] at h1
          exact Finset.singleton_ne_empty w₁ h1.symm
        · rw [show lkEdges = emitLk e t₁ from hLk₁]; exact hP₁_perm
      · obtain ⟨P₁, hP₁_len, hP₁_nd, hP₁_supp, hP₁_perm⟩ := hSpoke t₁ w₁ ht₁ hw₁_not htet₁
        obtain ⟨P₂, hP₂_len, hP₂_nd, hP₂_supp, hP₂_perm⟩ := hSpoke t₂ w₂ ht₂ hw₂_not htet₂
        refine ⟨P₁.reverse ++ h :: P₂, ?_, ?_, ?_⟩
        · refine List.nodup_append'.mpr ⟨List.nodup_reverse.mpr hP₁_nd, ?_, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨fun hh_mem => ?_, hP₂_nd⟩
            have h2 := hP₂_supp h hh_mem
            rw [hh_empty] at h2
            exact Finset.singleton_ne_empty w₂ h2.symm
          · intro u hu₁ hv₂
            rw [List.mem_reverse] at hu₁
            have h1 := hP₁_supp u hu₁
            rcases List.mem_cons.mp hv₂ with rfl | hu₂
            · rw [hh_empty] at h1
              exact Finset.singleton_ne_empty w₁ h1.symm
            · have h2 := hP₂_supp u hu₂
              exact hw_ne (Finset.singleton_inj.mp (h1.symm.trans h2))
        · rw [List.length_append, List.length_reverse, List.length_cons]; omega
        · rw [show lkEdges = emitLk e t₁ ++ emitLk e t₂ from hLk₁₂, hCE_append_cons]
          have hRevEq : P₁.reverse ++ [h] = (h :: P₁).reverse := (List.reverse_cons).symm
          rw [hRevEq, hCE_reverse]
          exact (hP₁_perm.trans (List.reverse_perm _).symm).append hP₂_perm
    have hLALB_21 : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {a a' b w : Fin K'.n},
        a ∈ X₀ → a' ∈ X₀ → a < a' → b ∉ X₀ →
        w ∉ ({a, a', b} : Finset (Fin K'.n)) →
        tetFinset t = insert w ({a, a', b} : Finset (Fin K'.n)) →
        (w ∈ X₀ ∧ w < a ∧ lA t = [w, a, a'] ∧ lB t = [b]) ∨
        (w ∈ X₀ ∧ a < w ∧ w < a' ∧ lA t = [a, w, a'] ∧ lB t = [b]) ∨
        (w ∈ X₀ ∧ a' < w ∧ lA t = [a, a', w] ∧ lB t = [b]) ∨
        (w ∉ X₀ ∧ w < b ∧ lA t = [a, a'] ∧ lB t = [w, b]) ∨
        (w ∉ X₀ ∧ b < w ∧ lA t = [a, a'] ∧ lB t = [b, w]) := by
      intro t a a' b w haX ha'X haa' hbX hw_not htet
      have hw_ne_a : w ≠ a := fun h => hw_not (by simp [h])
      have hw_ne_a' : w ≠ a' := fun h => hw_not (by simp [h])
      have hw_ne_b : w ≠ b := fun h => hw_not (by simp [h])
      by_cases hwX : w ∈ X₀
      · have hLB_eq : lB t = [b] := by
          refine hPairwiseLtEq (hLB_pw t) (List.pairwise_singleton _ b) (fun z => ?_)
          rw [hLB_mem, htet]
          simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
            · exfalso; exact hzX hwX
            · exfalso; exact hzX haX
            · exfalso; exact hzX ha'X
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hbX⟩
        have hMemLA : ∀ z, z ∈ lA t ↔ z = w ∨ z = a ∨ z = a' := by
          intro z; rw [hLA_mem, htet]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exfalso; exact hbX hzX
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl rfl, hwX⟩
            · exact ⟨Or.inr (Or.inl rfl), haX⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha'X⟩
        rcases lt_or_gt_of_ne hw_ne_a with hwa | haw
        · left
          refine ⟨hwX, hwa, hPairwiseLtEq (hLA_pw t) ?_ ?_, hLB_eq⟩
          · rw [List.pairwise_cons, List.pairwise_cons]
            exact ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hwa; exact hwa.trans haa',
                   by intro z hz; simp at hz; subst hz; exact haa', List.pairwise_singleton _ _⟩
          · intro z; rw [hMemLA]; simp
        · rcases lt_or_gt_of_ne hw_ne_a' with hwa' | ha'w
          · right; left
            refine ⟨hwX, haw, hwa', hPairwiseLtEq (hLA_pw t) ?_ ?_, hLB_eq⟩
            · rw [List.pairwise_cons, List.pairwise_cons]
              exact ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact haw; exact haa',
                     by intro z hz; simp at hz; subst hz; exact hwa', List.pairwise_singleton _ _⟩
            · intro z; rw [hMemLA]; simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
          · right; right; left
            refine ⟨hwX, ha'w, hPairwiseLtEq (hLA_pw t) ?_ ?_, hLB_eq⟩
            · rw [List.pairwise_cons, List.pairwise_cons]
              exact ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact haa'; exact haa'.trans ha'w,
                     by intro z hz; simp at hz; subst hz; exact ha'w, List.pairwise_singleton _ _⟩
            · intro z; rw [hMemLA]; simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      · have hLA_eq : lA t = [a, a'] := by
          refine hPairwiseLtEq (hLA_pw t) ?_ (fun z => ?_)
          · rw [List.pairwise_cons]
            exact ⟨by intro z hz; simp at hz; subst hz; exact haa', List.pairwise_singleton _ _⟩
          · rw [hLA_mem, htet]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
              · exfalso; exact hwX hzX
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exfalso; exact hbX hzX
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), haX⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha'X⟩
        have hMemLB : ∀ z, z ∈ lB t ↔ z = w ∨ z = b := by
          intro z; rw [hLB_mem, htet]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
            · exact Or.inl rfl
            · exfalso; exact hzX haX
            · exfalso; exact hzX ha'X
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hwX⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hbX⟩
        rcases lt_or_gt_of_ne hw_ne_b with hwb | hbw
        · right; right; right; left
          refine ⟨hwX, hwb, hLA_eq, hPairwiseLtEq (hLB_pw t) ?_ ?_⟩
          · rw [List.pairwise_cons]
            exact ⟨by intro z hz; simp at hz; subst hz; exact hwb, List.pairwise_singleton _ _⟩
          · intro z; rw [hMemLB]; simp
        · right; right; right; right
          refine ⟨hwX, hbw, hLA_eq, hPairwiseLtEq (hLB_pw t) ?_ ?_⟩
          · rw [List.pairwise_cons]
            exact ⟨by intro z hz; simp at hz; subst hz; exact hbw, List.pairwise_singleton _ _⟩
          · intro z; rw [hMemLB]; simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨by rintro (rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
    have h_s3 : ∀ (u₁ u₂ : Fin (truncNhdVertCard m K' f')), u₁ ≠ u₂ →
        (truncNhdVertSupp m K' f' u₁).card = 2 →
        (truncNhdVertSupp m K' f' u₂).card = 2 →
        (({u₁, u₂} : Finset (Fin (truncNhdVertCard m K' f'))).Nonempty ∧
          ∃ t ∈ truncNhdTets m K' f',
            ({u₁, u₂} : Finset (Fin (truncNhdVertCard m K' f'))) ⊆ tetFinset t) →
        ∃ W : List (Fin (truncNhdVertCard m K' f')),
          W.Nodup ∧ 2 ≤ W.length ∧
          (((truncNhdTets m K' f').filter
            (fun t => decide (({u₁, u₂} : Finset (Fin (truncNhdVertCard m K' f'))) ⊆ tetFinset t))).map
            (fun t => tetFinset t \ {u₁, u₂})).Perm
            (List.zipWith (fun u v => ({u, v} : Finset (Fin (truncNhdVertCard m K' f')))) W W.tail) := by
      intro u₁ u₂ hu_ne hc₁ hc₂ he_simp
      let e : Finset (Fin nV) := {u₁, u₂}
      let lkEdges := (tetsV.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      obtain ⟨a₁', ha₁'X, b₁', hb₁'X, hs₁, hu₁_mk⟩ := hVertCard2 u₁ hc₁
      obtain ⟨a₂', ha₂'X, b₂', hb₂'X, hs₂, hu₂_mk⟩ := hVertCard2 u₂ hc₂
      let F₀ := e.biUnion vSupp
      have hF₀_eq : F₀ = vSupp u₁ ∪ vSupp u₂ := by
        dsimp only [F₀, e]
        rw [Finset.biUnion_insert, Finset.singleton_biUnion]
      rcases he_simp with ⟨_, tV₀, htV₀_mem, he_sub_tV₀⟩
      change tV₀ ∈ K'.tets.flatMap (truncNhdTetEmit m K' f') at htV₀_mem
      rcases List.mem_flatMap.mp htV₀_mem with ⟨t₀, ht₀, htV₀_emit⟩
      have hF₀_sub_t₀ : F₀ ⊆ tetFinset t₀ :=
        (hBiUnionSub he_sub_tV₀).trans (hEmitSuppSub t₀ ht₀ tV₀ htV₀_emit)
      have hF₀_le4 : F₀.card ≤ 4 := by
        have := Finset.card_le_card hF₀_sub_t₀
        rw [hTetCard4 t₀ ht₀] at this
        exact this
      have hF₀_ge3 : 3 ≤ F₀.card := by
        change (vSupp u₁).card = 2 at hc₁
        change (vSupp u₂).card = 2 at hc₂
        by_contra hlt
        have hle2 : F₀.card ≤ 2 := by omega
        have hsub1 : vSupp u₁ ⊆ F₀ := by rw [hF₀_eq]; exact Finset.subset_union_left
        have hsub2 : vSupp u₂ ⊆ F₀ := by rw [hF₀_eq]; exact Finset.subset_union_right
        have heq1 : vSupp u₁ = F₀ := Finset.eq_of_subset_of_card_le hsub1 (by omega)
        have heq2 : vSupp u₂ = F₀ := Finset.eq_of_subset_of_card_le hsub2 (by omega)
        exact hu_ne (hSuppInj (heq1.trans heq2.symm))
      have hF₀_3or4 : F₀.card = 4 ∨ F₀.card = 3 := by omega
      rcases hF₀_3or4 with hF4 | hF3
      · 
        have hF_eq_t₀ : F₀ = tetFinset t₀ :=
          Finset.eq_of_subset_of_card_le hF₀_sub_t₀ (by rw [hTetCard4 t₀ ht₀, hF4])
        let ts := K'.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))
        have hTsEq : ts = [t₀] := by
          have ht₀_ts : t₀ ∈ ts := List.mem_filter.mpr ⟨ht₀, decide_eq_true hF₀_sub_t₀⟩
          have hTsNodup : (ts.map tetFinset).Nodup :=
            hValid.2.1.sublist (List.filter_sublist.map tetFinset)
          have hAllEq : ∀ t ∈ ts, tetFinset t = F₀ := by
            intro t ht_ts
            rcases List.mem_filter.mp ht_ts with ⟨ht_K, hdec⟩
            exact (Finset.eq_of_subset_of_card_le (of_decide_eq_true hdec)
              (by rw [hTetCard4 t ht_K, hF4])).symm
          rcases hts_eq : ts with _ | ⟨t₁, _ | ⟨t₂, tl⟩⟩
          · rw [hts_eq] at ht₀_ts; exact False.elim (List.not_mem_nil ht₀_ts)
          · rw [hts_eq, List.mem_singleton] at ht₀_ts; rw [ht₀_ts]
          · exfalso
            rw [hts_eq, List.map_cons, List.map_cons, List.nodup_cons] at hTsNodup
            have heq1 := hAllEq t₁ (by rw [hts_eq]; exact List.mem_cons_self)
            have heq2 := hAllEq t₂ (by rw [hts_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            exact hTsNodup.1 (List.mem_cons.mpr (Or.inl (heq1.trans heq2.symm)))
        have hLkEq : lkEdges = emitLk e t₀ := by
          have h1 := hLkFlatMap e
          change lkEdges = ts.flatMap (emitLk e) at h1
          rw [h1, hTsEq]; simp
        have ha_ne : a₁' ≠ a₂' := by
          intro hEq
          have hSub3 : F₀ ⊆ {a₁', b₁', b₂'} := by
            rw [hF₀_eq, hs₁, hs₂, hEq]
            exact Finset.union_subset hSub3_12 hSub3_13
          have hCard3 : ({a₁', b₁', b₂'} : Finset (Fin K'.n)).card ≤ 3 := Finset.card_le_three
          have := Finset.card_le_card hSub3
          omega
        have hb_ne : b₁' ≠ b₂' := by
          intro hEq
          have hSub3 : F₀ ⊆ {a₁', a₂', b₁'} := by
            rw [hF₀_eq, hs₁, hs₂, hEq]
            exact Finset.union_subset hSub3_13 hSub3_23
          have hCard3 : ({a₁', a₂', b₁'} : Finset (Fin K'.n)).card ≤ 3 := Finset.card_le_three
          have := Finset.card_le_card hSub3
          omega
        have hInterX : tetFinset t₀ ∩ X₀ = {a₁', a₂'} := by
          rw [← hF_eq_t₀, hF₀_eq, hs₁, hs₂]
          ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl) | (rfl | rfl), hzX⟩
            · exact Or.inl rfl
            · exfalso; exact hb₁'X hzX
            · exact Or.inr rfl
            · exfalso; exact hb₂'X hzX
          · rintro (rfl | rfl)
            · exact ⟨Or.inl (Or.inl rfl), ha₁'X⟩
            · exact ⟨Or.inr (Or.inl rfl), ha₂'X⟩
        have hSdiffX : tetFinset t₀ \ X₀ = {b₁', b₂'} := by
          rw [← hF_eq_t₀, hF₀_eq, hs₁, hs₂]
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl) | (rfl | rfl), hzX⟩
            · exfalso; exact hzX ha₁'X
            · exact Or.inl rfl
            · exfalso; exact hzX ha₂'X
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl (Or.inr rfl), hb₁'X⟩
            · exact ⟨Or.inr (Or.inr rfl), hb₂'X⟩
        have hLA2 : (lA t₀).length = 2 := by rw [hLA_len, hInterX, Finset.card_pair ha_ne]
        have hLB2 : (lB t₀).length = 2 := by rw [hLB_len, hSdiffX, Finset.card_pair hb_ne]
        rcases hLA_eq : lA t₀ with _ | ⟨a₀, _ | ⟨a₁, _ | _⟩⟩
        · rw [hLA_eq] at hLA2; simp at hLA2
        · rw [hLA_eq] at hLA2; simp at hLA2
        swap
        · rw [hLA_eq] at hLA2; simp at hLA2
        rcases hLB_eq : lB t₀ with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩
        · rw [hLB_eq] at hLB2; simp at hLB2
        · rw [hLB_eq] at hLB2; simp at hLB2
        swap
        · rw [hLB_eq] at hLB2; simp at hLB2
        have ha₀_lt : a₀ < a₁ := by
          have hp := hLA_pw t₀; rw [hLA_eq, List.pairwise_cons] at hp
          exact hp.1 a₁ List.mem_cons_self
        have hb₀_lt : b₀ < b₁ := by
          have hp := hLB_pw t₀; rw [hLB_eq, List.pairwise_cons] at hp
          exact hp.1 b₁ List.mem_cons_self
        have ha₀_ne : a₀ ≠ a₁ := ne_of_lt ha₀_lt
        have hb₀_ne : b₀ ≠ b₁ := ne_of_lt hb₀_lt
        have ha₀_mem := (hLA_mem t₀ a₀).mp (by rw [hLA_eq]; simp)
        have ha₁_mem := (hLA_mem t₀ a₁).mp (by rw [hLA_eq]; simp)
        have hb₀_mem := (hLB_mem t₀ b₀).mp (by rw [hLB_eq]; simp)
        have hb₁_mem := (hLB_mem t₀ b₁).mp (by rw [hLB_eq]; simp)
        have hVF00 := hPairVF ht₀ ha₀_mem.1 hb₀_mem.1 ha₀_mem.2 hb₀_mem.2
        have hVF01 := hPairVF ht₀ ha₀_mem.1 hb₁_mem.1 ha₀_mem.2 hb₁_mem.2
        have hVF10 := hPairVF ht₀ ha₁_mem.1 hb₀_mem.1 ha₁_mem.2 hb₀_mem.2
        have hVF11 := hPairVF ht₀ ha₁_mem.1 hb₁_mem.1 ha₁_mem.2 hb₁_mem.2
        let m₀₀ := mk {a₀, b₀}
        let m₀₁ := mk {a₀, b₁}
        let m₁₀ := mk {a₁, b₀}
        let m₁₁ := mk {a₁, b₁}
        have he_m00_m11 : e = {m₀₀, m₁₁} := by
          dsimp only [truncNhdTetEmit] at htV₀_emit
          rcases List.mem_map.mp htV₀_emit with ⟨q₀, hq₀, hq₀_eq⟩
          rw [← hq₀_eq, hOrientTet] at he_sub_tV₀
          change q₀ ∈ (match lA t₀, lB t₀ with
            | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
            | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
            | [a₀, a₁, a₂], [b₀] =>
                [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                 (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                 (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
            | [a₀, a₁], [b₀, b₁] =>
                [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
            | _, _ => []) at hq₀
          rw [hLA_eq, hLB_eq] at hq₀
          have hc₁' : (vSupp u₁).card = 2 := hc₁
          have hc₂' : (vSupp u₂).card = 2 := hc₂
          have hu₁_ne_a0 : u₁ ≠ mk {a₀} := fun h => by
            rw [h, hSuppMk (hSingVF ha₀_mem.2), Finset.card_singleton] at hc₁'; omega
          have hu₁_ne_a1 : u₁ ≠ mk {a₁} := fun h => by
            rw [h, hSuppMk (hSingVF ha₁_mem.2), Finset.card_singleton] at hc₁'; omega
          have hu₂_ne_a0 : u₂ ≠ mk {a₀} := fun h => by
            rw [h, hSuppMk (hSingVF ha₀_mem.2), Finset.card_singleton] at hc₂'; omega
          have hu₂_ne_a1 : u₂ ≠ mk {a₁} := fun h => by
            rw [h, hSuppMk (hSingVF ha₁_mem.2), Finset.card_singleton] at hc₂'; omega
          have hNotCard3 : ∀ {p q r : Fin K'.n},
              vSupp u₁ ⊆ {p, q, r} → vSupp u₂ ⊆ {p, q, r} → False := by
            intro p q r hx_sub hy_sub
            have hSub3 : F₀ ⊆ {p, q, r} := by
              rw [hF₀_eq]; exact Finset.union_subset hx_sub hy_sub
            have hc3 : ({p, q, r} : Finset (Fin K'.n)).card ≤ 3 := Finset.card_le_three
            have := Finset.card_le_card hSub3
            omega
          have hu₁_in_q₀ : u₁ ∈ tetFinset q₀ := he_sub_tV₀ (by simp)
          have hu₂_in_q₀ : u₂ ∈ tetFinset q₀ := he_sub_tV₀ (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₀
          rcases hq₀ with rfl | rfl | rfl
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton,
              hu₁_ne_a0, hu₂_ne_a0, false_or] at hu₁_in_q₀ hu₂_in_q₀
            rcases hu₁_in_q₀ with h1 | h1 | h1 <;> rcases hu₂_in_q₀ with h2 | h2 | h2
            · exfalso; exact hu_ne (h1.trans h2.symm)
            · exfalso; exact hNotCard3 (p := a₀) (q := b₀) (r := b₁)
                (by rw [h1, hSuppMk hVF00]; exact hSub3_12)
                (by rw [h2, hSuppMk hVF01]; exact hSub3_13)
            · dsimp only [e, m₀₀, m₁₁]; rw [h1, h2]
            · exfalso; exact hNotCard3 (p := a₀) (q := b₁) (r := b₀)
                (by rw [h1, hSuppMk hVF01]; exact hSub3_12)
                (by rw [h2, hSuppMk hVF00]; exact hSub3_13)
            · exfalso; exact hu_ne (h1.trans h2.symm)
            · exfalso; exact hNotCard3 (p := a₀) (q := a₁) (r := b₁)
                (by rw [h1, hSuppMk hVF01]; exact hSub3_13)
                (by rw [h2, hSuppMk hVF11]; exact hSub3_23)
            · dsimp only [e, m₀₀, m₁₁]; rw [h1, h2, Finset.pair_comm]
            · exfalso; exact hNotCard3 (p := a₁) (q := a₀) (r := b₁)
                (by rw [h1, hSuppMk hVF11]; exact hSub3_13)
                (by rw [h2, hSuppMk hVF01]; exact hSub3_23)
            · exfalso; exact hu_ne (h1.trans h2.symm)
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton,
              hu₁_ne_a0, hu₂_ne_a0, false_or] at hu₁_in_q₀ hu₂_in_q₀
            rcases hu₁_in_q₀ with h1 | h1 | h1 <;> rcases hu₂_in_q₀ with h2 | h2 | h2
            · exfalso; exact hu_ne (h1.trans h2.symm)
            · exfalso; exact hNotCard3 (p := a₀) (q := a₁) (r := b₀)
                (by rw [h1, hSuppMk hVF00]; exact hSub3_13)
                (by rw [h2, hSuppMk hVF10]; exact hSub3_23)
            · dsimp only [e, m₀₀, m₁₁]; rw [h1, h2]
            · exfalso; exact hNotCard3 (p := a₁) (q := a₀) (r := b₀)
                (by rw [h1, hSuppMk hVF10]; exact hSub3_13)
                (by rw [h2, hSuppMk hVF00]; exact hSub3_23)
            · exfalso; exact hu_ne (h1.trans h2.symm)
            · exfalso; exact hNotCard3 (p := a₁) (q := b₀) (r := b₁)
                (by rw [h1, hSuppMk hVF10]; exact hSub3_12)
                (by rw [h2, hSuppMk hVF11]; exact hSub3_13)
            · dsimp only [e, m₀₀, m₁₁]; rw [h1, h2, Finset.pair_comm]
            · exfalso; exact hNotCard3 (p := a₁) (q := b₁) (r := b₀)
                (by rw [h1, hSuppMk hVF11]; exact hSub3_12)
                (by rw [h2, hSuppMk hVF10]; exact hSub3_13)
            · exfalso; exact hu_ne (h1.trans h2.symm)
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton,
              hu₁_ne_a0, hu₁_ne_a1, hu₂_ne_a0, hu₂_ne_a1, false_or] at hu₁_in_q₀ hu₂_in_q₀
            exfalso
            rcases hu₁_in_q₀ with h1 | h1 <;> rcases hu₂_in_q₀ with h2 | h2
            · exact hu_ne (h1.trans h2.symm)
            · exact hNotCard3 (p := a₁) (q := b₀) (r := b₁)
                (by rw [h1, hSuppMk hVF10]; exact hSub3_12)
                (by rw [h2, hSuppMk hVF11]; exact hSub3_13)
            · exact hNotCard3 (p := a₁) (q := b₁) (r := b₀)
                (by rw [h1, hSuppMk hVF11]; exact hSub3_12)
                (by rw [h2, hSuppMk hVF10]; exact hSub3_13)
            · exact hu_ne (h1.trans h2.symm)
        have hEmit4 : emitLk e t₀ = [{mk {a₀}, m₀₁}, {mk {a₀}, m₁₀}] := by
          rw [he_m00_m11]
          dsimp only [emitLk, truncNhdTetEmit]
          change (((match lA t₀, lB t₀ with
            | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
            | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
            | [a₀, a₁, a₂], [b₀] =>
                [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                 (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                 (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
            | [a₀, a₁], [b₀, b₁] =>
                [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
            | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
              (fun s => decide (({m₀₀, m₁₁} : Finset (Fin nV)) ⊆ tetFinset s))).map
              (fun s => tetFinset s \ {m₀₀, m₁₁}) = [{mk {a₀}, m₀₁}, {mk {a₀}, m₁₀}]
          rw [hLA_eq, hLB_eq, hFilterOrient]
          have hT1 := hTetHit (q := (mk {a₀}, m₀₀, m₀₁, m₁₁)) (x := m₀₀) (y := m₁₁)
            (z := mk {a₀}) (w := m₀₁) hP24
            (hMkSingNePair ha₀_mem.2 hVF00 hb₀_mem.2)
            (hMkSingNePair ha₀_mem.2 hVF11 hb₁_mem.2)
            (hMkPairNe hVF01 hVF00 ha₀_mem.2 hb₁_mem.2 ha₀_mem.2 hb₀_mem.2 (Or.inr hb₀_ne.symm))
            (hMkPairNe hVF01 hVF11 ha₀_mem.2 hb₁_mem.2 ha₁_mem.2 hb₁_mem.2 (Or.inl ha₀_ne))
          have hT2 := hTetHit (q := (mk {a₀}, m₀₀, m₁₀, m₁₁)) (x := m₀₀) (y := m₁₁)
            (z := mk {a₀}) (w := m₁₀) hP24
            (hMkSingNePair ha₀_mem.2 hVF00 hb₀_mem.2)
            (hMkSingNePair ha₀_mem.2 hVF11 hb₁_mem.2)
            (hMkPairNe hVF10 hVF00 ha₁_mem.2 hb₀_mem.2 ha₀_mem.2 hb₀_mem.2 (Or.inl ha₀_ne.symm))
            (hMkPairNe hVF10 hVF11 ha₁_mem.2 hb₀_mem.2 ha₁_mem.2 hb₁_mem.2 (Or.inr hb₀_ne))
          have hT3 := hTetMissL (q := (mk {a₀}, mk {a₁}, m₁₀, m₁₁)) (x := m₀₀) (y := m₁₁) (by
            simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h | h)
            · exact hMkSingNePair ha₀_mem.2 hVF00 hb₀_mem.2 h.symm
            · exact hMkSingNePair ha₁_mem.2 hVF00 hb₀_mem.2 h.symm
            · exact hMkPairNe hVF00 hVF10 ha₀_mem.2 hb₀_mem.2 ha₁_mem.2 hb₀_mem.2 (Or.inl ha₀_ne) h
            · exact hMkPairNe hVF00 hVF11 ha₀_mem.2 hb₀_mem.2 ha₁_mem.2 hb₁_mem.2 (Or.inl ha₀_ne) h)
          change ([ (mk {a₀}, m₀₀, m₀₁, m₁₁), (mk {a₀}, m₀₀, m₁₀, m₁₁), (mk {a₀}, mk {a₁}, m₁₀, m₁₁) ].filter
            (fun q => decide (({m₀₀, m₁₁} : Finset (Fin nV)) ⊆ tetFinset q))).map
            (fun q => tetFinset q \ {m₀₀, m₁₁}) = [{mk {a₀}, m₀₁}, {mk {a₀}, m₁₀}]
          rw [List.filter_cons, hT1.1, List.filter_cons, hT2.1, List.filter_cons, hT3]
          simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil, hT1.2, hT2.2]
        refine ⟨[m₀₁, mk {a₀}, m₁₀], ?_, by simp, ?_⟩
        · rw [List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, List.nodup_singleton _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h)
            · exact hMkSingNePair ha₀_mem.2 hVF01 hb₁_mem.2 h.symm
            · exact hMkPairNe hVF01 hVF10 ha₀_mem.2 hb₁_mem.2 ha₁_mem.2 hb₀_mem.2 (Or.inl ha₀_ne) h
          · simp only [List.mem_singleton]
            exact hMkSingNePair ha₀_mem.2 hVF10 hb₀_mem.2
        · change lkEdges.Perm (chainEdges [m₀₁, mk {a₀}, m₁₀])
          rw [hLkEq, hEmit4, hCE_cons₂, hCE_cons₂, hCE_sing, Finset.pair_comm m₀₁ (mk {a₀})]
      · 
        have hInterPos : 1 ≤ (F₀ ∩ X₀).card := by
          refine Finset.card_pos.mpr ⟨a₁', Finset.mem_inter.mpr ⟨?_, ha₁'X⟩⟩
          rw [hF₀_eq, hs₁]; simp
        have hSdiffPos : 1 ≤ (F₀ \ X₀).card := by
          refine Finset.card_pos.mpr ⟨b₁', Finset.mem_sdiff.mpr ⟨?_, hb₁'X⟩⟩
          rw [hF₀_eq, hs₁]; simp
        have hSum3 : (F₀ ∩ X₀).card + (F₀ \ X₀).card = 3 :=
          (Finset.card_inter_add_card_sdiff F₀ X₀).trans hF3
        have hSplitE4 : ((F₀ ∩ X₀).card = 1 ∧ (F₀ \ X₀).card = 2) ∨
            ((F₀ ∩ X₀).card = 2 ∧ (F₀ \ X₀).card = 1) := by omega
        rcases hSplitE4 with ⟨hIX1, hSX2⟩ | ⟨hIX2, hSX1⟩
        · 
          rcases Finset.card_eq_one.mp hIX1 with ⟨a, ha_eq⟩
          rcases Finset.card_eq_two.mp hSX2 with ⟨b_raw, b'_raw, hb_raw_ne, hb_raw_eq⟩
          have hb_ord : ∃ b b' : Fin K'.n, b < b' ∧ F₀ \ X₀ = {b, b'} := by
            rcases lt_or_gt_of_ne hb_raw_ne with hlt | hgt
            · exact ⟨b_raw, b'_raw, hlt, hb_raw_eq⟩
            · exact ⟨b'_raw, b_raw, hgt, hb_raw_eq.trans (Finset.pair_comm _ _)⟩
          rcases hb_ord with ⟨b, b', hbb', hb_eq⟩
          have ha_in_IX : a ∈ F₀ ∩ X₀ := by rw [ha_eq]; simp
          have ha_F₀ : a ∈ F₀ := (Finset.mem_inter.mp ha_in_IX).1
          have haX : a ∈ X₀ := (Finset.mem_inter.mp ha_in_IX).2
          have hb_in_SX : b ∈ F₀ \ X₀ := by rw [hb_eq]; simp
          have hb'_in_SX : b' ∈ F₀ \ X₀ := by rw [hb_eq]; simp
          have hb_F₀ : b ∈ F₀ := (Finset.mem_sdiff.mp hb_in_SX).1
          have hbX : b ∉ X₀ := (Finset.mem_sdiff.mp hb_in_SX).2
          have hb'_F₀ : b' ∈ F₀ := (Finset.mem_sdiff.mp hb'_in_SX).1
          have hb'X : b' ∉ X₀ := (Finset.mem_sdiff.mp hb'_in_SX).2
          have hF₀_3set : F₀ = {a, b, b'} := by
            have hunion : F₀ = (F₀ ∩ X₀) ∪ (F₀ \ X₀) := by
              ext y; by_cases hy : y ∈ X₀ <;> simp [hy]
            ext z
            rw [hunion, ha_eq, hb_eq]
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, or_assoc]
          have hVF_ab : ({a, b} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht₀ (hF₀_sub_t₀ ha_F₀) (hF₀_sub_t₀ hb_F₀) haX hbX
          have hVF_ab' : ({a, b'} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht₀ (hF₀_sub_t₀ ha_F₀) (hF₀_sub_t₀ hb'_F₀) haX hb'X
          have he_ab_ab' : e = {mk {a, b}, mk {a, b'}} := by
            have ha₁'_eq : a₁' = a := by
              have : a₁' ∈ F₀ ∩ X₀ := Finset.mem_inter.mpr ⟨by rw [hF₀_eq, hs₁]; simp, ha₁'X⟩
              rw [ha_eq, Finset.mem_singleton] at this; exact this
            have ha₂'_eq : a₂' = a := by
              have : a₂' ∈ F₀ ∩ X₀ := Finset.mem_inter.mpr ⟨by rw [hF₀_eq, hs₂]; simp, ha₂'X⟩
              rw [ha_eq, Finset.mem_singleton] at this; exact this
            have hb₁'_mem : b₁' ∈ ({b, b'} : Finset (Fin K'.n)) := by
              rw [← hb_eq]; exact Finset.mem_sdiff.mpr ⟨by rw [hF₀_eq, hs₁]; simp, hb₁'X⟩
            have hb₂'_mem : b₂' ∈ ({b, b'} : Finset (Fin K'.n)) := by
              rw [← hb_eq]; exact Finset.mem_sdiff.mpr ⟨by rw [hF₀_eq, hs₂]; simp, hb₂'X⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁'_mem hb₂'_mem
            rcases hb₁'_mem with rfl | rfl <;> rcases hb₂'_mem with rfl | rfl
            · exfalso; apply hu_ne; rw [hu₁_mk, hu₂_mk, ha₁'_eq, ha₂'_eq]
            · dsimp only [e]; rw [hu₁_mk, hu₂_mk, ha₁'_eq, ha₂'_eq]
            · dsimp only [e]; rw [hu₁_mk, hu₂_mk, ha₁'_eq, ha₂'_eq, Finset.pair_comm]
            · exfalso; apply hu_ne; rw [hu₁_mk, hu₂_mk, ha₁'_eq, ha₂'_eq]
          let h := mk {a}
          have hh_empty : vSupp h \ F₀ = ∅ := by
            rw [hSuppMk (hSingVF haX), hF₀_3set]
            ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
              Finset.notMem_empty, iff_false]
            rintro ⟨rfl, hnot⟩
            exact hnot (Or.inl rfl)
          change ∃ W : List (Fin nV), W.Nodup ∧ 2 ≤ W.length ∧ lkEdges.Perm (chainEdges W)
          refine hSpokeGlue e h t₀ hF3 ht₀ hF₀_sub_t₀ hh_empty ?_
          intro t w ht hw_not htet
          dsimp only [F₀] at hF₀_3set
          have htet' : tetFinset t = insert w {a, b, b'} := by rwa [← hF₀_3set]
          have hw_ne_a : w ≠ a := fun hEq => hw_not (by rw [hF₀_3set]; simp [hEq])
          have hw_ne_b : w ≠ b := fun hEq => hw_not (by rw [hF₀_3set]; simp [hEq])
          have hw_ne_b' : w ≠ b' := fun hEq => hw_not (by rw [hF₀_3set]; simp [hEq])
          have ha_t : a ∈ tetFinset t := by rw [htet']; simp
          have hb_t : b ∈ tetFinset t := by rw [htet']; simp
          have hb'_t : b' ∈ tetFinset t := by rw [htet']; simp
          have hw_t : w ∈ tetFinset t := by rw [htet']; simp
          by_cases hwX : w ∈ X₀
          · have hLB_eq : lB t = [b, b'] := by
              refine hPairwiseLtEq (hLB_pw t) ?_ (fun z => ?_)
              · rw [List.pairwise_cons]
                exact ⟨by intro z hz; simp at hz; subst hz; exact hbb', List.pairwise_singleton _ _⟩
              · rw [hLB_mem, htet']
                simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                  · exfalso; exact hzX hwX
                  · exfalso; exact hzX haX
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbX⟩
                  · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb'X⟩
            have hVF_wb := hPairVF ht hw_t hb_t hwX hbX
            have hVF_wb' := hPairVF ht hw_t hb'_t hwX hb'X
            rcases lt_or_gt_of_ne hw_ne_a with hwa | haw
            · have hLA_eq : lA t = [w, a] := by
                refine hPairwiseLtEq (hLA_pw t) ?_ (fun z => ?_)
                · rw [List.pairwise_cons]
                  exact ⟨by intro z hz; simp at hz; subst hz; exact hwa, List.pairwise_singleton _ _⟩
                · rw [hLA_mem, htet']
                  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · exfalso; exact hbX hzX
                    · exfalso; exact hb'X hzX
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inl rfl, hwX⟩
                    · exact ⟨Or.inr (Or.inl rfl), haX⟩
              refine ⟨[mk {w}, mk {w, b}], by simp, ?_, ?_, ?_⟩
              · rw [List.nodup_cons]
                exact ⟨by simp [hMkSingNePair hwX hVF_wb hbX], List.nodup_singleton _⟩
              · intro u hu
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl
                · rw [hSuppMk (hSingVF hwX), hF₀_3set]
                  ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl, _⟩; rfl
                  · rintro rfl; exact ⟨rfl, by simp [hw_ne_a, hw_ne_b, hw_ne_b']⟩
                · rw [hSuppMk hVF_wb, hF₀_3set]
                  ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hnot⟩
                    · rfl
                    · exfalso; exact hnot (Or.inr (Or.inl rfl))
                  · rintro rfl; exact ⟨Or.inl rfl, by simp [hw_ne_a, hw_ne_b, hw_ne_b']⟩
              · have hEmitEq : emitLk e t = [{mk {w}, mk {w, b}}, {mk {w}, h}] := by
                  rw [he_ab_ab']
                  dsimp only [emitLk, truncNhdTetEmit]
                  change (((match lA t, lB t with
                    | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                    | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                    | [a₀, a₁, a₂], [b₀] =>
                        [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                         (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                         (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                    | [a₀, a₁], [b₀, b₁] =>
                        [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                         (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                         (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                    | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                      (fun s => decide (({mk {a, b}, mk {a, b'}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                      (fun s => tetFinset s \ {mk {a, b}, mk {a, b'}}) = [{mk {w}, mk {w, b}}, {mk {w}, h}]
                  rw [hLA_eq, hLB_eq, hFilterOrient]
                  have hT1 := hTetMissL (q := (mk {w}, mk {w, b}, mk {w, b'}, mk {a, b'}))
                    (x := mk {a, b}) (y := mk {a, b'}) (by
                      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                      rintro (h1 | h1 | h1 | h1)
                      · exact hMkSingNePair hwX hVF_ab hbX h1.symm
                      · exact hMkPairNe hVF_ab hVF_wb haX hbX hwX hbX (Or.inl hw_ne_a.symm) h1
                      · exact hMkPairNe hVF_ab hVF_wb' haX hbX hwX hb'X (Or.inl hw_ne_a.symm) h1
                      · exact hMkPairNe hVF_ab hVF_ab' haX hbX haX hb'X (Or.inr (ne_of_lt hbb')) h1)
                  have hT2 := hTetHit (q := (mk {w}, mk {w, b}, mk {a, b}, mk {a, b'}))
                    (x := mk {a, b}) (y := mk {a, b'}) (z := mk {w}) (w := mk {w, b})
                    hP34
                    (hMkSingNePair hwX hVF_ab hbX)
                    (hMkSingNePair hwX hVF_ab' hb'X)
                    (hMkPairNe hVF_wb hVF_ab hwX hbX haX hbX (Or.inl hw_ne_a))
                    (hMkPairNe hVF_wb hVF_ab' hwX hbX haX hb'X (Or.inl hw_ne_a))
                  have hT3 := hTetHit (q := (mk {w}, h, mk {a, b}, mk {a, b'}))
                    (x := mk {a, b}) (y := mk {a, b'}) (z := mk {w}) (w := h)
                    hP34
                    (hMkSingNePair hwX hVF_ab hbX)
                    (hMkSingNePair hwX hVF_ab' hb'X)
                    (hMkSingNePair haX hVF_ab hbX)
                    (hMkSingNePair haX hVF_ab' hb'X)
                  change ([(mk {w}, mk {w, b}, mk {w, b'}, mk {a, b'}),
                           (mk {w}, mk {w, b}, mk {a, b}, mk {a, b'}),
                           (mk {w}, h, mk {a, b}, mk {a, b'})].filter
                    (fun q => decide (({mk {a, b}, mk {a, b'}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                    (fun q => tetFinset q \ {mk {a, b}, mk {a, b'}}) = [{mk {w}, mk {w, b}}, {mk {w}, h}]
                  rw [List.filter_cons, hT1, List.filter_cons, hT2.1, List.filter_cons, hT3.1]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
                    hT2.2, hT3.2]
                rw [hEmitEq, hCE_cons₂, hCE_cons₂, hCE_sing, Finset.pair_comm h (mk {w})]
                exact List.Perm.swap _ _ []
            · have hLA_eq : lA t = [a, w] := by
                refine hPairwiseLtEq (hLA_pw t) ?_ (fun z => ?_)
                · rw [List.pairwise_cons]
                  exact ⟨by intro z hz; simp at hz; subst hz; exact haw, List.pairwise_singleton _ _⟩
                · rw [hLA_mem, htet']
                  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                    · exact Or.inr rfl
                    · exact Or.inl rfl
                    · exfalso; exact hbX hzX
                    · exfalso; exact hb'X hzX
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inr (Or.inl rfl), haX⟩
                    · exact ⟨Or.inl rfl, hwX⟩
              refine ⟨[mk {w, b'}], by simp, List.nodup_singleton _, ?_, ?_⟩
              · intro u hu; rw [List.mem_singleton] at hu; subst hu
                rw [hSuppMk hVF_wb', hF₀_3set]
                ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hnot⟩
                  · rfl
                  · exfalso; exact hnot (Or.inr (Or.inr rfl))
                · rintro rfl; exact ⟨Or.inl rfl, by simp [hw_ne_a, hw_ne_b, hw_ne_b']⟩
              · have hEmitEq : emitLk e t = [{h, mk {w, b'}}] := by
                  rw [he_ab_ab']
                  dsimp only [emitLk, truncNhdTetEmit]
                  change (((match lA t, lB t with
                    | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                    | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                    | [a₀, a₁, a₂], [b₀] =>
                        [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                         (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                         (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                    | [a₀, a₁], [b₀, b₁] =>
                        [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                         (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                         (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                    | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                      (fun s => decide (({mk {a, b}, mk {a, b'}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                      (fun s => tetFinset s \ {mk {a, b}, mk {a, b'}}) = [{h, mk {w, b'}}]
                  rw [hLA_eq, hLB_eq, hFilterOrient]
                  have hT1 := hTetHit (q := (h, mk {a, b}, mk {a, b'}, mk {w, b'}))
                    (x := mk {a, b}) (y := mk {a, b'}) (z := h) (w := mk {w, b'})
                    hP23
                    (hMkSingNePair haX hVF_ab hbX)
                    (hMkSingNePair haX hVF_ab' hb'X)
                    (hMkPairNe hVF_wb' hVF_ab hwX hb'X haX hbX (Or.inl hw_ne_a))
                    (hMkPairNe hVF_wb' hVF_ab' hwX hb'X haX hb'X (Or.inl hw_ne_a))
                  have hT2 := hTetMissR (q := (h, mk {a, b}, mk {w, b}, mk {w, b'}))
                    (x := mk {a, b}) (y := mk {a, b'}) (by
                      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                      rintro (h1 | h1 | h1 | h1)
                      · exact hMkSingNePair haX hVF_ab' hb'X h1.symm
                      · exact hMkPairNe hVF_ab' hVF_ab haX hb'X haX hbX (Or.inr (ne_of_gt hbb')) h1
                      · exact hMkPairNe hVF_ab' hVF_wb haX hb'X hwX hbX (Or.inl hw_ne_a.symm) h1
                      · exact hMkPairNe hVF_ab' hVF_wb' haX hb'X hwX hb'X (Or.inl hw_ne_a.symm) h1)
                  have hT3 := hTetMissR (q := (h, mk {w}, mk {w, b}, mk {w, b'}))
                    (x := mk {a, b}) (y := mk {a, b'}) (by
                      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                      rintro (h1 | h1 | h1 | h1)
                      · exact hMkSingNePair haX hVF_ab' hb'X h1.symm
                      · exact hMkSingNePair hwX hVF_ab' hb'X h1.symm
                      · exact hMkPairNe hVF_ab' hVF_wb haX hb'X hwX hbX (Or.inl hw_ne_a.symm) h1
                      · exact hMkPairNe hVF_ab' hVF_wb' haX hb'X hwX hb'X (Or.inl hw_ne_a.symm) h1)
                  change ([(h, mk {a, b}, mk {a, b'}, mk {w, b'}),
                           (h, mk {a, b}, mk {w, b}, mk {w, b'}),
                           (h, mk {w}, mk {w, b}, mk {w, b'})].filter
                    (fun q => decide (({mk {a, b}, mk {a, b'}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                    (fun q => tetFinset q \ {mk {a, b}, mk {a, b'}}) = [{h, mk {w, b'}}]
                  rw [List.filter_cons, hT1.1, List.filter_cons, hT2, List.filter_cons, hT3]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil, hT1.2]
                rw [hEmitEq, hCE_cons₂, hCE_sing]
          · have hLA_eq : lA t = [a] := by
              refine hPairwiseLtEq (hLA_pw t) (List.pairwise_singleton _ a) (fun z => ?_)
              rw [hLA_mem, htet']
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                · exfalso; exact hwX hzX
                · rfl
                · exfalso; exact hbX hzX
                · exfalso; exact hb'X hzX
              · rintro rfl; exact ⟨Or.inr (Or.inl rfl), haX⟩
            have hLB3 : (lB t).length = 3 := by
              have hsum := Finset.card_inter_add_card_sdiff (tetFinset t) X₀
              rw [← hLA_len, ← hLB_len, hLA_eq, hTetCard4 t ht] at hsum
              simp at hsum; omega
            rcases hLB_eq : lB t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
            · rw [hLB_eq] at hLB3; simp at hLB3
            · rw [hLB_eq] at hLB3; simp at hLB3
            · rw [hLB_eq] at hLB3; simp at hLB3
            swap
            · rw [hLB_eq] at hLB3; simp at hLB3
            have hLB_set : ({b₀, b₁, b₂} : Finset (Fin K'.n)) = {w, b, b'} := by
              ext z
              have hzLB := hLB_mem t z
              rw [hLB_eq, htet'] at hzLB
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
                Finset.mem_singleton] at hzLB ⊢
              constructor
              · intro hz; rcases (hzLB.mp hz).1 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exfalso; exact (hzLB.mp hz).2 haX
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              · rintro (rfl | rfl | rfl)
                · exact hzLB.mpr ⟨Or.inl rfl, hwX⟩
                · exact hzLB.mpr ⟨Or.inr (Or.inr (Or.inl rfl)), hbX⟩
                · exact hzLB.mpr ⟨Or.inr (Or.inr (Or.inr rfl)), hb'X⟩
            have hVF_aw := hPairVF ht ha_t hw_t haX hwX
            refine ⟨[mk {a, w}], by simp, List.nodup_singleton _, ?_, ?_⟩
            · intro u hu; rw [List.mem_singleton] at hu; subst hu
              rw [hSuppMk hVF_aw, hF₀_3set]
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · exfalso; exact hnot (Or.inl rfl)
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, by simp [hw_ne_a, hw_ne_b, hw_ne_b']⟩
            · have hEmitEq : emitLk e t = [{h, mk {a, w}}] := by
                rw [he_ab_ab']
                dsimp only [emitLk, truncNhdTetEmit]
                change (((match lA t, lB t with
                  | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                  | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                  | [a₀, a₁, a₂], [b₀] =>
                      [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                  | [a₀, a₁], [b₀, b₁] =>
                      [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                  | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                    (fun s => decide (({mk {a, b}, mk {a, b'}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                    (fun s => tetFinset s \ {mk {a, b}, mk {a, b'}}) = [{h, mk {a, w}}]
                rw [hLA_eq, hLB_eq, hFilterOrient]
                have hQ1Set : tetFinset (h, mk {a, b₀}, mk {a, b₁}, mk {a, b₂}) =
                    {mk {a, b}, mk {a, b'}, h, mk {a, w}} := by
                  refine hFourPerm ?_
                  have hImg : ({mk {a, b₀}, mk {a, b₁}, mk {a, b₂}} : Finset (Fin nV)) =
                      ({b₀, b₁, b₂} : Finset (Fin K'.n)).image (fun y => mk {a, y}) := by
                    simp only [Finset.image_insert, Finset.image_singleton]
                  have hImg2 : ({mk {a, w}, mk {a, b}, mk {a, b'}} : Finset (Fin nV)) =
                      ({w, b, b'} : Finset (Fin K'.n)).image (fun y => mk {a, y}) := by
                    simp only [Finset.image_insert, Finset.image_singleton]
                  rw [hImg, hLB_set, ← hImg2]
                have hQ1 := hTetHit (q := (h, mk {a, b₀}, mk {a, b₁}, mk {a, b₂}))
                  (x := mk {a, b}) (y := mk {a, b'}) (z := h) (w := mk {a, w}) hQ1Set
                  (hMkSingNePair haX hVF_ab hbX)
                  (hMkSingNePair haX hVF_ab' hb'X)
                  (hMkPairNe hVF_aw hVF_ab haX hwX haX hbX (Or.inr hw_ne_b))
                  (hMkPairNe hVF_aw hVF_ab' haX hwX haX hb'X (Or.inr hw_ne_b'))
                change ([(h, mk {a, b₀}, mk {a, b₁}, mk {a, b₂})].filter
                  (fun q => decide (({mk {a, b}, mk {a, b'}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                  (fun q => tetFinset q \ {mk {a, b}, mk {a, b'}}) = [{h, mk {a, w}}]
                rw [List.filter_cons, hQ1.1]
                simp only [↓reduceIte, List.filter_nil, List.map_cons, List.map_nil, hQ1.2]
              rw [hEmitEq, hCE_cons₂, hCE_sing]
        · 
          rcases Finset.card_eq_two.mp hIX2 with ⟨a_raw, a'_raw, ha_raw_ne, ha_raw_eq⟩
          rcases Finset.card_eq_one.mp hSX1 with ⟨b, hb_eq⟩
          have ha_ord : ∃ a a' : Fin K'.n, a < a' ∧ F₀ ∩ X₀ = {a, a'} := by
            rcases lt_or_gt_of_ne ha_raw_ne with hlt | hgt
            · exact ⟨a_raw, a'_raw, hlt, ha_raw_eq⟩
            · exact ⟨a'_raw, a_raw, hgt, ha_raw_eq.trans (Finset.pair_comm _ _)⟩
          rcases ha_ord with ⟨a, a', haa', ha_eq⟩
          have ha_in_IX : a ∈ F₀ ∩ X₀ := by rw [ha_eq]; simp
          have ha'_in_IX : a' ∈ F₀ ∩ X₀ := by rw [ha_eq]; simp
          have ha_F₀ : a ∈ F₀ := (Finset.mem_inter.mp ha_in_IX).1
          have haX : a ∈ X₀ := (Finset.mem_inter.mp ha_in_IX).2
          have ha'_F₀ : a' ∈ F₀ := (Finset.mem_inter.mp ha'_in_IX).1
          have ha'X : a' ∈ X₀ := (Finset.mem_inter.mp ha'_in_IX).2
          have hb_in_SX : b ∈ F₀ \ X₀ := by rw [hb_eq]; simp
          have hb_F₀ : b ∈ F₀ := (Finset.mem_sdiff.mp hb_in_SX).1
          have hbX : b ∉ X₀ := (Finset.mem_sdiff.mp hb_in_SX).2
          have hF₀_3set : F₀ = {a, a', b} := by
            have hunion : F₀ = (F₀ ∩ X₀) ∪ (F₀ \ X₀) := by
              ext y; by_cases hy : y ∈ X₀ <;> simp [hy]
            ext z
            rw [hunion, ha_eq, hb_eq]
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, or_assoc]
          have hVF_ab : ({a, b} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht₀ (hF₀_sub_t₀ ha_F₀) (hF₀_sub_t₀ hb_F₀) haX hbX
          have hVF_a'b : ({a', b} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht₀ (hF₀_sub_t₀ ha'_F₀) (hF₀_sub_t₀ hb_F₀) ha'X hbX
          have he_ab_a'b : e = {mk {a, b}, mk {a', b}} := by
            have hb₁'_eq : b₁' = b := by
              have : b₁' ∈ F₀ \ X₀ := Finset.mem_sdiff.mpr ⟨by rw [hF₀_eq, hs₁]; simp, hb₁'X⟩
              rw [hb_eq, Finset.mem_singleton] at this; exact this
            have hb₂'_eq : b₂' = b := by
              have : b₂' ∈ F₀ \ X₀ := Finset.mem_sdiff.mpr ⟨by rw [hF₀_eq, hs₂]; simp, hb₂'X⟩
              rw [hb_eq, Finset.mem_singleton] at this; exact this
            have ha₁'_mem : a₁' ∈ ({a, a'} : Finset (Fin K'.n)) := by
              rw [← ha_eq]; exact Finset.mem_inter.mpr ⟨by rw [hF₀_eq, hs₁]; simp, ha₁'X⟩
            have ha₂'_mem : a₂' ∈ ({a, a'} : Finset (Fin K'.n)) := by
              rw [← ha_eq]; exact Finset.mem_inter.mpr ⟨by rw [hF₀_eq, hs₂]; simp, ha₂'X⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁'_mem ha₂'_mem
            rcases ha₁'_mem with rfl | rfl <;> rcases ha₂'_mem with rfl | rfl
            · exfalso; apply hu_ne; rw [hu₁_mk, hu₂_mk, hb₁'_eq, hb₂'_eq]
            · dsimp only [e]; rw [hu₁_mk, hu₂_mk, hb₁'_eq, hb₂'_eq]
            · dsimp only [e]; rw [hu₁_mk, hu₂_mk, hb₁'_eq, hb₂'_eq, Finset.pair_comm]
            · exfalso; apply hu_ne; rw [hu₁_mk, hu₂_mk, hb₁'_eq, hb₂'_eq]
          let h := mk {a}
          have hh_empty : vSupp h \ F₀ = ∅ := by
            rw [hSuppMk (hSingVF haX), hF₀_3set]
            ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
              Finset.notMem_empty, iff_false]
            rintro ⟨rfl, hnot⟩
            exact hnot (Or.inl rfl)
          change ∃ W : List (Fin nV), W.Nodup ∧ 2 ≤ W.length ∧ lkEdges.Perm (chainEdges W)
          refine hSpokeGlue e h t₀ hF3 ht₀ hF₀_sub_t₀ hh_empty ?_
          intro t w ht hw_not htet
          dsimp only [F₀] at hF₀_3set
          have hw_not3 : w ∉ ({a, a', b} : Finset (Fin K'.n)) := by rwa [← hF₀_3set]
          have htet3 : tetFinset t = insert w ({a, a', b} : Finset (Fin K'.n)) := by rwa [← hF₀_3set]
          have hw_ne_a : w ≠ a := fun hEq => hw_not3 (by simp [hEq])
          have hw_ne_a' : w ≠ a' := fun hEq => hw_not3 (by simp [hEq])
          have hw_ne_b : w ≠ b := fun hEq => hw_not3 (by simp [hEq])
          have ha_t : a ∈ tetFinset t := by rw [htet3]; simp
          have ha'_t : a' ∈ tetFinset t := by rw [htet3]; simp
          have hb_t : b ∈ tetFinset t := by rw [htet3]; simp
          have hw_t : w ∈ tetFinset t := by rw [htet3]; simp
          rcases hLALB_21 haX ha'X haa' hbX hw_not3 htet3 with
            ⟨hwX, hwa, hLA_eq, hLB_eq⟩ |
            ⟨hwX, haw, hwa', hLA_eq, hLB_eq⟩ |
            ⟨hwX, ha'w, hLA_eq, hLB_eq⟩ |
            ⟨hwX, hwb, hLA_eq, hLB_eq⟩ |
            ⟨hwX, hbw, hLA_eq, hLB_eq⟩
          · have hVF_wb := hPairVF ht hw_t hb_t hwX hbX
            refine ⟨[mk {w}, mk {w, b}], by simp, ?_, ?_, ?_⟩
            · rw [List.nodup_cons]
              exact ⟨by simp [hMkSingNePair hwX hVF_wb hbX], List.nodup_singleton _⟩
            · intro u hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · rw [hSuppMk (hSingVF hwX), hF₀_3set]
                ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
                constructor
                · rintro ⟨rfl, _⟩; rfl
                · rintro rfl; exact ⟨rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
              · rw [hSuppMk hVF_wb, hF₀_3set]
                ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hnot⟩
                  · rfl
                  · exfalso; exact hnot (Or.inr (Or.inr rfl))
                · rintro rfl; exact ⟨Or.inl rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
            · have hEmitEq : emitLk e t = [{h, mk {w}}, {mk {w}, mk {w, b}}] := by
                rw [he_ab_a'b]
                dsimp only [emitLk, truncNhdTetEmit]
                change (((match lA t, lB t with
                  | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                  | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                  | [a₀, a₁, a₂], [b₀] =>
                      [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                  | [a₀, a₁], [b₀, b₁] =>
                      [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                  | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                    (fun s => decide (({mk {a, b}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                    (fun s => tetFinset s \ {mk {a, b}, mk {a', b}}) = [{h, mk {w}}, {mk {w}, mk {w, b}}]
                rw [hLA_eq, hLB_eq, hFilterOrient]
                have hP1 := hTetMissL (q := (mk {w}, h, mk {a'}, mk {a', b}))
                  (x := mk {a, b}) (y := mk {a', b}) (by
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                    rintro (h1 | h1 | h1 | h1)
                    · exact hMkSingNePair hwX hVF_ab hbX h1.symm
                    · exact hMkSingNePair haX hVF_ab hbX h1.symm
                    · exact hMkSingNePair ha'X hVF_ab hbX h1.symm
                    · exact hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl (ne_of_lt haa')) h1)
                have hP2 := hTetHit (q := (mk {w}, h, mk {a, b}, mk {a', b}))
                  (x := mk {a, b}) (y := mk {a', b}) (z := h) (w := mk {w})
                  hP34s
                  (hMkSingNePair haX hVF_ab hbX)
                  (hMkSingNePair haX hVF_a'b hbX)
                  (hMkSingNePair hwX hVF_ab hbX)
                  (hMkSingNePair hwX hVF_a'b hbX)
                have hP3 := hTetHit (q := (mk {w}, mk {w, b}, mk {a, b}, mk {a', b}))
                  (x := mk {a, b}) (y := mk {a', b}) (z := mk {w}) (w := mk {w, b})
                  hP34
                  (hMkSingNePair hwX hVF_ab hbX)
                  (hMkSingNePair hwX hVF_a'b hbX)
                  (hMkPairNe hVF_wb hVF_ab hwX hbX haX hbX (Or.inl hw_ne_a))
                  (hMkPairNe hVF_wb hVF_a'b hwX hbX ha'X hbX (Or.inl hw_ne_a'))
                change ([(mk {w}, h, mk {a'}, mk {a', b}),
                         (mk {w}, h, mk {a, b}, mk {a', b}),
                         (mk {w}, mk {w, b}, mk {a, b}, mk {a', b})].filter
                  (fun q => decide (({mk {a, b}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                  (fun q => tetFinset q \ {mk {a, b}, mk {a', b}}) = [{h, mk {w}}, {mk {w}, mk {w, b}}]
                rw [List.filter_cons, hP1, List.filter_cons, hP2.1, List.filter_cons, hP3.1]
                simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
                  hP2.2, hP3.2]
              rw [hEmitEq, hCE_cons₂, hCE_cons₂, hCE_sing]
          · have hVF_wb := hPairVF ht hw_t hb_t hwX hbX
            refine ⟨[mk {w, b}], by simp, List.nodup_singleton _, ?_, ?_⟩
            · intro u hu; rw [List.mem_singleton] at hu; subst hu
              rw [hSuppMk hVF_wb, hF₀_3set]
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · rfl
                · exfalso; exact hnot (Or.inr (Or.inr rfl))
              · rintro rfl; exact ⟨Or.inl rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
            · have hEmitEq : emitLk e t = [{h, mk {w, b}}] := by
                rw [he_ab_a'b]
                dsimp only [emitLk, truncNhdTetEmit]
                change (((match lA t, lB t with
                  | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                  | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                  | [a₀, a₁, a₂], [b₀] =>
                      [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                  | [a₀, a₁], [b₀, b₁] =>
                      [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                  | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                    (fun s => decide (({mk {a, b}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                    (fun s => tetFinset s \ {mk {a, b}, mk {a', b}}) = [{h, mk {w, b}}]
                rw [hLA_eq, hLB_eq, hFilterOrient]
                have hP1 := hTetMissL (q := (h, mk {w}, mk {a'}, mk {a', b}))
                  (x := mk {a, b}) (y := mk {a', b}) (by
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                    rintro (h1 | h1 | h1 | h1)
                    · exact hMkSingNePair haX hVF_ab hbX h1.symm
                    · exact hMkSingNePair hwX hVF_ab hbX h1.symm
                    · exact hMkSingNePair ha'X hVF_ab hbX h1.symm
                    · exact hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl (ne_of_lt haa')) h1)
                have hP2 := hTetMissL (q := (h, mk {w}, mk {w, b}, mk {a', b}))
                  (x := mk {a, b}) (y := mk {a', b}) (by
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                    rintro (h1 | h1 | h1 | h1)
                    · exact hMkSingNePair haX hVF_ab hbX h1.symm
                    · exact hMkSingNePair hwX hVF_ab hbX h1.symm
                    · exact hMkPairNe hVF_ab hVF_wb haX hbX hwX hbX (Or.inl hw_ne_a.symm) h1
                    · exact hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl (ne_of_lt haa')) h1)
                have hP3 := hTetHit (q := (h, mk {a, b}, mk {w, b}, mk {a', b}))
                  (x := mk {a, b}) (y := mk {a', b}) (z := h) (w := mk {w, b})
                  hP24
                  (hMkSingNePair haX hVF_ab hbX)
                  (hMkSingNePair haX hVF_a'b hbX)
                  (hMkPairNe hVF_wb hVF_ab hwX hbX haX hbX (Or.inl hw_ne_a))
                  (hMkPairNe hVF_wb hVF_a'b hwX hbX ha'X hbX (Or.inl hw_ne_a'))
                change ([(h, mk {w}, mk {a'}, mk {a', b}),
                         (h, mk {w}, mk {w, b}, mk {a', b}),
                         (h, mk {a, b}, mk {w, b}, mk {a', b})].filter
                  (fun q => decide (({mk {a, b}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                  (fun q => tetFinset q \ {mk {a, b}, mk {a', b}}) = [{h, mk {w, b}}]
                rw [List.filter_cons, hP1, List.filter_cons, hP2, List.filter_cons, hP3.1]
                simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil, hP3.2]
              rw [hEmitEq, hCE_cons₂, hCE_sing]
          · have hVF_wb := hPairVF ht hw_t hb_t hwX hbX
            refine ⟨[mk {w, b}], by simp, List.nodup_singleton _, ?_, ?_⟩
            · intro u hu; rw [List.mem_singleton] at hu; subst hu
              rw [hSuppMk hVF_wb, hF₀_3set]
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · rfl
                · exfalso; exact hnot (Or.inr (Or.inr rfl))
              · rintro rfl; exact ⟨Or.inl rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
            · have hEmitEq : emitLk e t = [{h, mk {w, b}}] := by
                rw [he_ab_a'b]
                dsimp only [emitLk, truncNhdTetEmit]
                change (((match lA t, lB t with
                  | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                  | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                  | [a₀, a₁, a₂], [b₀] =>
                      [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                  | [a₀, a₁], [b₀, b₁] =>
                      [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                  | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                    (fun s => decide (({mk {a, b}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                    (fun s => tetFinset s \ {mk {a, b}, mk {a', b}}) = [{h, mk {w, b}}]
                rw [hLA_eq, hLB_eq, hFilterOrient]
                have hP1 := hTetMissL (q := (h, mk {a'}, mk {w}, mk {w, b}))
                  (x := mk {a, b}) (y := mk {a', b}) (by
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                    rintro (h1 | h1 | h1 | h1)
                    · exact hMkSingNePair haX hVF_ab hbX h1.symm
                    · exact hMkSingNePair ha'X hVF_ab hbX h1.symm
                    · exact hMkSingNePair hwX hVF_ab hbX h1.symm
                    · exact hMkPairNe hVF_ab hVF_wb haX hbX hwX hbX (Or.inl hw_ne_a.symm) h1)
                have hP2 := hTetMissL (q := (h, mk {a'}, mk {a', b}, mk {w, b}))
                  (x := mk {a, b}) (y := mk {a', b}) (by
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                    rintro (h1 | h1 | h1 | h1)
                    · exact hMkSingNePair haX hVF_ab hbX h1.symm
                    · exact hMkSingNePair ha'X hVF_ab hbX h1.symm
                    · exact hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl (ne_of_lt haa')) h1
                    · exact hMkPairNe hVF_ab hVF_wb haX hbX hwX hbX (Or.inl hw_ne_a.symm) h1)
                have hP3 := hTetHit (q := (h, mk {a, b}, mk {a', b}, mk {w, b}))
                  (x := mk {a, b}) (y := mk {a', b}) (z := h) (w := mk {w, b})
                  hP23
                  (hMkSingNePair haX hVF_ab hbX)
                  (hMkSingNePair haX hVF_a'b hbX)
                  (hMkPairNe hVF_wb hVF_ab hwX hbX haX hbX (Or.inl hw_ne_a))
                  (hMkPairNe hVF_wb hVF_a'b hwX hbX ha'X hbX (Or.inl hw_ne_a'))
                change ([(h, mk {a'}, mk {w}, mk {w, b}),
                         (h, mk {a'}, mk {a', b}, mk {w, b}),
                         (h, mk {a, b}, mk {a', b}, mk {w, b})].filter
                  (fun q => decide (({mk {a, b}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                  (fun q => tetFinset q \ {mk {a, b}, mk {a', b}}) = [{h, mk {w, b}}]
                rw [List.filter_cons, hP1, List.filter_cons, hP2, List.filter_cons, hP3.1]
                simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil, hP3.2]
              rw [hEmitEq, hCE_cons₂, hCE_sing]
          · have hVF_aw := hPairVF ht ha_t hw_t haX hwX
            have hVF_a'w := hPairVF ht ha'_t hw_t ha'X hwX
            refine ⟨[mk {a, w}], by simp, List.nodup_singleton _, ?_, ?_⟩
            · intro u hu; rw [List.mem_singleton] at hu; subst hu
              rw [hSuppMk hVF_aw, hF₀_3set]
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · exfalso; exact hnot (Or.inl rfl)
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
            · have hEmitEq : emitLk e t = [{h, mk {a, w}}] := by
                rw [he_ab_a'b]
                dsimp only [emitLk, truncNhdTetEmit]
                change (((match lA t, lB t with
                  | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                  | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                  | [a₀, a₁, a₂], [b₀] =>
                      [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                  | [a₀, a₁], [b₀, b₁] =>
                      [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                  | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                    (fun s => decide (({mk {a, b}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                    (fun s => tetFinset s \ {mk {a, b}, mk {a', b}}) = [{h, mk {a, w}}]
                rw [hLA_eq, hLB_eq, hFilterOrient]
                have hT1 := hTetHit (q := (h, mk {a, w}, mk {a, b}, mk {a', b}))
                  (x := mk {a, b}) (y := mk {a', b}) (z := h) (w := mk {a, w})
                  hP34
                  (hMkSingNePair haX hVF_ab hbX)
                  (hMkSingNePair haX hVF_a'b hbX)
                  (hMkPairNe hVF_aw hVF_ab haX hwX haX hbX (Or.inr hw_ne_b))
                  (hMkPairNe hVF_aw hVF_a'b haX hwX ha'X hbX (Or.inl (ne_of_lt haa')))
                have hT2 := hTetMissL (q := (h, mk {a, w}, mk {a', w}, mk {a', b}))
                  (x := mk {a, b}) (y := mk {a', b}) (by
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                    rintro (h1 | h1 | h1 | h1)
                    · exact hMkSingNePair haX hVF_ab hbX h1.symm
                    · exact hMkPairNe hVF_ab hVF_aw haX hbX haX hwX (Or.inr hw_ne_b.symm) h1
                    · exact hMkPairNe hVF_ab hVF_a'w haX hbX ha'X hwX (Or.inl (ne_of_lt haa')) h1
                    · exact hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl (ne_of_lt haa')) h1)
                have hT3 := hTetMissL (q := (h, mk {a'}, mk {a', w}, mk {a', b}))
                  (x := mk {a, b}) (y := mk {a', b}) (by
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                    rintro (h1 | h1 | h1 | h1)
                    · exact hMkSingNePair haX hVF_ab hbX h1.symm
                    · exact hMkSingNePair ha'X hVF_ab hbX h1.symm
                    · exact hMkPairNe hVF_ab hVF_a'w haX hbX ha'X hwX (Or.inl (ne_of_lt haa')) h1
                    · exact hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl (ne_of_lt haa')) h1)
                change ([(h, mk {a, w}, mk {a, b}, mk {a', b}),
                         (h, mk {a, w}, mk {a', w}, mk {a', b}),
                         (h, mk {a'}, mk {a', w}, mk {a', b})].filter
                  (fun q => decide (({mk {a, b}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                  (fun q => tetFinset q \ {mk {a, b}, mk {a', b}}) = [{h, mk {a, w}}]
                rw [List.filter_cons, hT1.1, List.filter_cons, hT2, List.filter_cons, hT3]
                simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil, hT1.2]
              rw [hEmitEq, hCE_cons₂, hCE_sing]
          · have hVF_aw := hPairVF ht ha_t hw_t haX hwX
            have hVF_a'w := hPairVF ht ha'_t hw_t ha'X hwX
            refine ⟨[mk {a', w}], by simp, List.nodup_singleton _, ?_, ?_⟩
            · intro u hu; rw [List.mem_singleton] at hu; subst hu
              rw [hSuppMk hVF_a'w, hF₀_3set]
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · exfalso; exact hnot (Or.inr (Or.inl rfl))
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
            · have hEmitEq : emitLk e t = [{h, mk {a', w}}] := by
                rw [he_ab_a'b]
                dsimp only [emitLk, truncNhdTetEmit]
                change (((match lA t, lB t with
                  | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                  | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                  | [a₀, a₁, a₂], [b₀] =>
                      [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                  | [a₀, a₁], [b₀, b₁] =>
                      [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                       (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                  | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                    (fun s => decide (({mk {a, b}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                    (fun s => tetFinset s \ {mk {a, b}, mk {a', b}}) = [{h, mk {a', w}}]
                rw [hLA_eq, hLB_eq, hFilterOrient]
                have hT1 := hTetMissR (q := (h, mk {a, b}, mk {a, w}, mk {a', w}))
                  (x := mk {a, b}) (y := mk {a', b}) (by
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                    rintro (h1 | h1 | h1 | h1)
                    · exact hMkSingNePair haX hVF_a'b hbX h1.symm
                    · exact hMkPairNe hVF_a'b hVF_ab ha'X hbX haX hbX (Or.inl (ne_of_gt haa')) h1
                    · exact hMkPairNe hVF_a'b hVF_aw ha'X hbX haX hwX (Or.inl (ne_of_gt haa')) h1
                    · exact hMkPairNe hVF_a'b hVF_a'w ha'X hbX ha'X hwX (Or.inr hw_ne_b.symm) h1)
                have hT2 := hTetHit (q := (h, mk {a, b}, mk {a', b}, mk {a', w}))
                  (x := mk {a, b}) (y := mk {a', b}) (z := h) (w := mk {a', w})
                  hP23
                  (hMkSingNePair haX hVF_ab hbX)
                  (hMkSingNePair haX hVF_a'b hbX)
                  (hMkPairNe hVF_a'w hVF_ab ha'X hwX haX hbX (Or.inl (ne_of_gt haa')))
                  (hMkPairNe hVF_a'w hVF_a'b ha'X hwX ha'X hbX (Or.inr hw_ne_b))
                have hT3 := hTetMissL (q := (h, mk {a'}, mk {a', b}, mk {a', w}))
                  (x := mk {a, b}) (y := mk {a', b}) (by
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
                    rintro (h1 | h1 | h1 | h1)
                    · exact hMkSingNePair haX hVF_ab hbX h1.symm
                    · exact hMkSingNePair ha'X hVF_ab hbX h1.symm
                    · exact hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl (ne_of_lt haa')) h1
                    · exact hMkPairNe hVF_ab hVF_a'w haX hbX ha'X hwX (Or.inl (ne_of_lt haa')) h1)
                change ([(h, mk {a, b}, mk {a, w}, mk {a', w}),
                         (h, mk {a, b}, mk {a', b}, mk {a', w}),
                         (h, mk {a'}, mk {a', b}, mk {a', w})].filter
                  (fun q => decide (({mk {a, b}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                  (fun q => tetFinset q \ {mk {a, b}, mk {a', b}}) = [{h, mk {a', w}}]
                rw [List.filter_cons, hT1, List.filter_cons, hT2.1, List.filter_cons, hT3]
                simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil, hT2.2]
              rw [hEmitEq, hCE_cons₂, hCE_sing]
    have h_s4 : ∀ (u₁ u₂ : Fin (truncNhdVertCard m K' f')),
        (truncNhdVertSupp m K' f' u₁).card = 1 →
        (truncNhdVertSupp m K' f' u₂).card = 2 →
        (({u₁, u₂} : Finset (Fin (truncNhdVertCard m K' f'))).Nonempty ∧
          ∃ t ∈ truncNhdTets m K' f',
            ({u₁, u₂} : Finset (Fin (truncNhdVertCard m K' f'))) ⊆ tetFinset t) →
        3 ≤ (({u₁, u₂} : Finset (Fin (truncNhdVertCard m K' f'))).biUnion
          (truncNhdVertSupp m K' f')).card →
        (∃ W : List (Fin (truncNhdVertCard m K' f')),
          W.Nodup ∧ 2 ≤ W.length ∧
          (((truncNhdTets m K' f').filter
            (fun t => decide (({u₁, u₂} : Finset (Fin (truncNhdVertCard m K' f'))) ⊆ tetFinset t))).map
            (fun t => tetFinset t \ {u₁, u₂})).Perm
            (List.zipWith (fun u v => ({u, v} : Finset (Fin (truncNhdVertCard m K' f')))) W W.tail)) ∨
        (∃ (W : List (Fin (truncNhdVertCard m K' f'))) (u₀ : Fin (truncNhdVertCard m K' f')),
          W.Nodup ∧ 3 ≤ W.length ∧ W.head? = some u₀ ∧
          (((truncNhdTets m K' f').filter
            (fun t => decide (({u₁, u₂} : Finset (Fin (truncNhdVertCard m K' f'))) ⊆ tetFinset t))).map
            (fun t => tetFinset t \ {u₁, u₂})).Perm
            (List.zipWith (fun u v => ({u, v} : Finset (Fin (truncNhdVertCard m K' f'))))
              (W ++ [u₀]) (W ++ [u₀]).tail)) := by
      intro u₁ u₂ hc₁ hc₂ he_simp hGe3
      let e : Finset (Fin nV) := {u₁, u₂}
      let lkEdges := (tetsV.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      obtain ⟨a, haX, hs₁, hu₁_mk⟩ := hVertCard1 u₁ hc₁
      obtain ⟨a', ha'X, b, hbX, hs₂, hu₂_mk⟩ := hVertCard2 u₂ hc₂
      let F₀ := e.biUnion vSupp
      have hF₀_3set : F₀ = {a, a', b} := by
        dsimp only [F₀, e]
        rw [Finset.biUnion_insert, Finset.singleton_biUnion, hs₁, hs₂]
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have hF3 : F₀.card = 3 := by
        have hle3 : F₀.card ≤ 3 := by rw [hF₀_3set]; exact Finset.card_le_three
        change 3 ≤ F₀.card at hGe3
        omega
      have ha_ne_a' : a ≠ a' := by
        intro hEq
        rw [hF₀_3set, hEq, Finset.insert_eq_of_mem (by simp)] at hF3
        have hle2 : ({a', b} : Finset (Fin K'.n)).card ≤ 2 := Finset.card_le_two
        omega
      rcases he_simp with ⟨_, tV₀, htV₀_mem, he_sub_tV₀⟩
      change tV₀ ∈ K'.tets.flatMap (truncNhdTetEmit m K' f') at htV₀_mem
      rcases List.mem_flatMap.mp htV₀_mem with ⟨t₀, ht₀, htV₀_emit⟩
      have hF₀_sub_t₀ : F₀ ⊆ tetFinset t₀ :=
        (hBiUnionSub he_sub_tV₀).trans (hEmitSuppSub t₀ ht₀ tV₀ htV₀_emit)
      
      have haa' : a < a' := by
        have hExtSing : ∀ {x}, x ∈ lA t₀ → u₁ = mk {x} → a = x := by
          intro x hx huEq
          rcases (hLA_mem t₀ x).mp hx with ⟨_, hxX⟩
          have hsEq : ({a} : Finset (Fin K'.n)) = {x} := by
            rw [← hs₁, huEq, hSuppMk (hSingVF hxX)]
          exact Finset.singleton_inj.mp hsEq
        have hNotPair1 : ∀ {x y}, x ∈ lA t₀ → y ∈ lB t₀ → u₁ ≠ mk {x, y} := by
          intro x y hx hy
          rcases (hLA_mem t₀ x).mp hx with ⟨hx_t, hxX⟩
          rcases (hLB_mem t₀ y).mp hy with ⟨hy_t, hyX⟩
          rw [hu₁_mk]
          exact hMkSingNePair haX (hPairVF ht₀ hx_t hy_t hxX hyX) hyX
        have hNotSing2 : ∀ {x}, x ∈ lA t₀ → u₂ ≠ mk {x} := by
          intro x hx hEq
          rcases (hLA_mem t₀ x).mp hx with ⟨_, hxX⟩
          have hc₂' : (vSupp u₂).card = 2 := hc₂
          rw [hEq, hSuppMk (hSingVF hxX), Finset.card_singleton] at hc₂'
          omega
        have hExtPair : ∀ {x y}, x ∈ lA t₀ → y ∈ lB t₀ → u₂ = mk {x, y} → a' = x := by
          intro x y hx hy huEq
          rcases (hLA_mem t₀ x).mp hx with ⟨hx_t, hxX⟩
          rcases (hLB_mem t₀ y).mp hy with ⟨hy_t, hyX⟩
          have hsEq : ({a', b} : Finset (Fin K'.n)) = {x, y} := by
            rw [← hs₂, huEq, hSuppMk (hPairVF ht₀ hx_t hy_t hxX hyX)]
          have ha'_in : a' ∈ ({x, y} : Finset (Fin K'.n)) := by rw [← hsEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha'_in
          exact ha'_in.resolve_right (fun h => hyX (h ▸ ha'X))
        dsimp only [truncNhdTetEmit] at htV₀_emit
        rcases List.mem_map.mp htV₀_emit with ⟨q₀, hq₀, hq₀_eq⟩
        rw [← hq₀_eq, hOrientTet] at he_sub_tV₀
        have hu₁_in : u₁ ∈ tetFinset q₀ := he_sub_tV₀ (by simp)
        have hu₂_in : u₂ ∈ tetFinset q₀ := he_sub_tV₀ (by simp)
        change q₀ ∈ (match lA t₀, lB t₀ with
          | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
          | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
          | [a₀, a₁, a₂], [b₀] =>
              [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
               (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
               (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
          | [a₀, a₁], [b₀, b₁] =>
              [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
               (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
               (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
          | _, _ => []) at hq₀
        have hpwA := hLA_pw t₀
        rcases hLA : lA t₀ with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
          rcases hLB : lB t₀ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;>
          rw [hLA, hLB] at hq₀
        all_goals simp only [List.not_mem_nil, List.mem_cons, List.mem_singleton, or_false] at hq₀
        all_goals try contradiction
        · rcases hq₀ with rfl
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁_in hu₂_in
          have ha_eq : a = a₀ := by
            rcases hu₁_in with h1 | h1 | h1 | h1
            · exact hExtSing (by rw [hLA]; simp) h1
            · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
            · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
            · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
          have ha'_eq : a' = a₀ := by
            rcases hu₂_in with h2 | h2 | h2 | h2
            · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
            · exact hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2
            · exact hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2
            · exact hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2
          exfalso; exact ha_ne_a' (ha_eq.trans ha'_eq.symm)
        · rw [hLA, List.pairwise_cons] at hpwA
          have h01 : a₀ < a₁ := hpwA.1 a₁ List.mem_cons_self
          rcases hq₀ with rfl | rfl | rfl
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁_in hu₂_in
            have ha_eq : a = a₀ := by
              rcases hu₁_in with h1 | h1 | h1 | h1
              · exact hExtSing (by rw [hLA]; simp) h1
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
            rcases hu₂_in with h2 | h2 | h2 | h2
            · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
            · exfalso; exact ha_ne_a' (ha_eq.trans (hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2).symm)
            · exfalso; exact ha_ne_a' (ha_eq.trans (hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2).symm)
            · rw [ha_eq, hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2]; exact h01
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁_in hu₂_in
            have ha_eq : a = a₀ := by
              rcases hu₁_in with h1 | h1 | h1 | h1
              · exact hExtSing (by rw [hLA]; simp) h1
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
            rcases hu₂_in with h2 | h2 | h2 | h2
            · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
            · exfalso; exact ha_ne_a' (ha_eq.trans (hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2).symm)
            · rw [ha_eq, hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2]; exact h01
            · rw [ha_eq, hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2]; exact h01
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁_in hu₂_in
            have ha'_eq : a' = a₁ := by
              rcases hu₂_in with h2 | h2 | h2 | h2
              · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
              · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
              · exact hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2
              · exact hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2
            rcases hu₁_in with h1 | h1 | h1 | h1
            · rw [hExtSing (by rw [hLA]; simp) h1, ha'_eq]; exact h01
            · exfalso; exact ha_ne_a' ((hExtSing (by rw [hLA]; simp) h1).trans ha'_eq.symm)
            · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
            · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
        · rw [hLA, List.pairwise_cons, List.pairwise_cons] at hpwA
          have h01 : a₀ < a₁ := hpwA.1 a₁ List.mem_cons_self
          have h12 : a₁ < a₂ := hpwA.2.1 a₂ List.mem_cons_self
          have h02 : a₀ < a₂ := h01.trans h12
          rcases hq₀ with rfl | rfl | rfl
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁_in hu₂_in
            have ha'_eq : a' = a₂ := by
              rcases hu₂_in with h2 | h2 | h2 | h2
              · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
              · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
              · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
              · exact hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2
            rcases hu₁_in with h1 | h1 | h1 | h1
            · rw [hExtSing (by rw [hLA]; simp) h1, ha'_eq]; exact h02
            · rw [hExtSing (by rw [hLA]; simp) h1, ha'_eq]; exact h12
            · exfalso; exact ha_ne_a' ((hExtSing (by rw [hLA]; simp) h1).trans ha'_eq.symm)
            · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁_in hu₂_in
            have ha_or : a = a₀ ∨ a = a₁ := by
              rcases hu₁_in with h1 | h1 | h1 | h1
              · exact Or.inl (hExtSing (by rw [hLA]; simp) h1)
              · exact Or.inr (hExtSing (by rw [hLA]; simp) h1)
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
            have ha'_or : a' = a₁ ∨ a' = a₂ := by
              rcases hu₂_in with h2 | h2 | h2 | h2
              · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
              · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
              · exact Or.inl (hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2)
              · exact Or.inr (hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2)
            rcases ha_or with ha0 | ha1 <;> rcases ha'_or with ha'1 | ha'2
            · rw [ha0, ha'1]; exact h01
            · rw [ha0, ha'2]; exact h02
            · exfalso; exact ha_ne_a' (ha1.trans ha'1.symm)
            · rw [ha1, ha'2]; exact h12
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁_in hu₂_in
            have ha_eq : a = a₀ := by
              rcases hu₁_in with h1 | h1 | h1 | h1
              · exact hExtSing (by rw [hLA]; simp) h1
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
              · exfalso; exact hNotPair1 (by rw [hLA]; simp) (by rw [hLB]; simp) h1
            rcases hu₂_in with h2 | h2 | h2 | h2
            · exfalso; exact hNotSing2 (by rw [hLA]; simp) h2
            · exfalso; exact ha_ne_a' (ha_eq.trans (hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2).symm)
            · rw [ha_eq, hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2]; exact h01
            · rw [ha_eq, hExtPair (by rw [hLA]; simp) (by rw [hLB]; simp) h2]; exact h02
        · rcases hq₀ with rfl
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu₂_in
          exfalso
          rcases hu₂_in with h2 | h2 | h2 | h2 <;> exact hNotSing2 (by rw [hLA]; simp) h2
      
      have ha_t₀ : a ∈ tetFinset t₀ := hF₀_sub_t₀ (by rw [hF₀_3set]; simp)
      have ha'_t₀ : a' ∈ tetFinset t₀ := hF₀_sub_t₀ (by rw [hF₀_3set]; simp)
      have hb_t₀ : b ∈ tetFinset t₀ := hF₀_sub_t₀ (by rw [hF₀_3set]; simp)
      have hVF_ab : ({a, b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht₀ ha_t₀ hb_t₀ haX hbX
      have hVF_a'b : ({a', b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht₀ ha'_t₀ hb_t₀ ha'X hbX
      let uPos := mk {a'}
      let uNeg := mk {a, b}
      have he_mk : e = {mk {a}, mk {a', b}} := by
        dsimp only [e]; rw [hu₁_mk, hu₂_mk]
      have huPos_empty : vSupp uPos \ F₀ = ∅ := by
        rw [hSuppMk (hSingVF ha'X), hF₀_3set]
        ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hnot⟩
        exact hnot (Or.inr (Or.inl rfl))
      have huNeg_empty : vSupp uNeg \ F₀ = ∅ := by
        rw [hSuppMk hVF_ab, hF₀_3set]
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hnot⟩
        · exact hnot (Or.inl rfl)
        · exact hnot (Or.inr (Or.inr rfl))
      have huPos_ne_uNeg : uPos ≠ uNeg := hMkSingNePair ha'X hVF_ab hbX
      have hArc : ∀ t w, t ∈ K'.tets → w ∉ F₀ → tetFinset t = insert w F₀ →
          ∃ I : List (Fin nV), 1 ≤ I.length ∧ I.Nodup ∧
            (∀ u ∈ I, vSupp u \ F₀ = {w}) ∧
            (emitLk e t).Perm (chainEdges (uPos :: I ++ [uNeg])) := by
        intro t w ht hw_not htet
        have hw_not3 : w ∉ ({a, a', b} : Finset (Fin K'.n)) := by rwa [← hF₀_3set]
        have htet3 : tetFinset t = insert w ({a, a', b} : Finset (Fin K'.n)) := by rwa [← hF₀_3set]
        have hw_ne_a : w ≠ a := fun hEq => hw_not3 (by simp [hEq])
        have hw_ne_a' : w ≠ a' := fun hEq => hw_not3 (by simp [hEq])
        have hw_ne_b : w ≠ b := fun hEq => hw_not3 (by simp [hEq])
        have ha_t : a ∈ tetFinset t := by rw [htet3]; simp
        have ha'_t : a' ∈ tetFinset t := by rw [htet3]; simp
        have hb_t : b ∈ tetFinset t := by rw [htet3]; simp
        have hw_t : w ∈ tetFinset t := by rw [htet3]; simp
        rcases hLALB_21 haX ha'X haa' hbX hw_not3 htet3 with
          ⟨hwX, hwa, hLA_eq, hLB_eq⟩ |
          ⟨hwX, haw, hwa', hLA_eq, hLB_eq⟩ |
          ⟨hwX, ha'w, hLA_eq, hLB_eq⟩ |
          ⟨hwX, hwb, hLA_eq, hLB_eq⟩ |
          ⟨hwX, hbw, hLA_eq, hLB_eq⟩
        · have hVF_wb := hPairVF ht hw_t hb_t hwX hbX
          refine ⟨[mk {w}], by simp, List.nodup_singleton _, ?_, ?_⟩
          · intro u hu; rw [List.mem_singleton] at hu; subst hu
            dsimp only [F₀] at hF₀_3set ⊢
            rw [hSuppMk (hSingVF hwX), hF₀_3set]
            ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
            constructor
            · rintro ⟨rfl, _⟩; rfl
            · rintro rfl; exact ⟨rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
          · have hEmitEq : emitLk e t = [{uPos, mk {w}}, {mk {w}, uNeg}] := by
              rw [he_mk]
              dsimp only [emitLk, truncNhdTetEmit]
              change (((match lA t, lB t with
                | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                | [a₀, a₁, a₂], [b₀] =>
                    [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                     (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                     (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                | [a₀, a₁], [b₀, b₁] =>
                    [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                     (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                     (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                  (fun s => decide (({mk {a}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                  (fun s => tetFinset s \ {mk {a}, mk {a', b}}) = [{uPos, mk {w}}, {mk {w}, uNeg}]
              rw [hLA_eq, hLB_eq, hFilterOrient]
              have hP1 := hTetHit (q := (mk {w}, mk {a}, uPos, mk {a', b}))
                (x := mk {a}) (y := mk {a', b}) (z := uPos) (w := mk {w})
                hP24s
                (hMkSingNe ha'X haX ha_ne_a'.symm)
                (hMkSingNePair ha'X hVF_a'b hbX)
                (hMkSingNe hwX haX hw_ne_a)
                (hMkSingNePair hwX hVF_a'b hbX)
              have hP2 := hTetHit (q := (mk {w}, mk {a}, uNeg, mk {a', b}))
                (x := mk {a}) (y := mk {a', b}) (z := mk {w}) (w := uNeg)
                hP24
                (hMkSingNe hwX haX hw_ne_a)
                (hMkSingNePair hwX hVF_a'b hbX)
                (hMkSingNePair haX hVF_ab hbX).symm
                (hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl ha_ne_a'))
              have hP3 := hTetMissL (q := (mk {w}, mk {w, b}, uNeg, mk {a', b}))
                (x := mk {a}) (y := mk {a', b}) (by
                  simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, uNeg]
                  rintro (h1 | h1 | h1 | h1)
                  · exact hMkSingNe haX hwX hw_ne_a.symm h1
                  · exact hMkSingNePair haX hVF_wb hbX h1
                  · exact hMkSingNePair haX hVF_ab hbX h1
                  · exact hMkSingNePair haX hVF_a'b hbX h1)
              change ([(mk {w}, mk {a}, uPos, mk {a', b}),
                       (mk {w}, mk {a}, uNeg, mk {a', b}),
                       (mk {w}, mk {w, b}, uNeg, mk {a', b})].filter
                (fun q => decide (({mk {a}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                (fun q => tetFinset q \ {mk {a}, mk {a', b}}) = [{uPos, mk {w}}, {mk {w}, uNeg}]
              rw [List.filter_cons, hP1.1, List.filter_cons, hP2.1, List.filter_cons, hP3]
              simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
                hP1.2, hP2.2]
            rw [hEmitEq]; exact List.Perm.refl _
        · have hVF_wb := hPairVF ht hw_t hb_t hwX hbX
          refine ⟨[mk {w}, mk {w, b}], by simp, ?_, ?_, ?_⟩
          · rw [List.nodup_cons]
            exact ⟨by simp [hMkSingNePair hwX hVF_wb hbX], List.nodup_singleton _⟩
          · intro u hu
            dsimp only [F₀] at hF₀_3set ⊢
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · rw [hSuppMk (hSingVF hwX), hF₀_3set]
              ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
              constructor
              · rintro ⟨rfl, _⟩; rfl
              · rintro rfl; exact ⟨rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
            · rw [hSuppMk hVF_wb, hF₀_3set]
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · rfl
                · exfalso; exact hnot (Or.inr (Or.inr rfl))
              · rintro rfl; exact ⟨Or.inl rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
          · have hEmitEq : emitLk e t = [{uPos, mk {w}}, {mk {w}, mk {w, b}}, {mk {w, b}, uNeg}] := by
              rw [he_mk]
              dsimp only [emitLk, truncNhdTetEmit]
              change (((match lA t, lB t with
                | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                | [a₀, a₁, a₂], [b₀] =>
                    [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                     (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                     (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                | [a₀, a₁], [b₀, b₁] =>
                    [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                     (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                     (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                  (fun s => decide (({mk {a}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                  (fun s => tetFinset s \ {mk {a}, mk {a', b}}) =
                  [{uPos, mk {w}}, {mk {w}, mk {w, b}}, {mk {w, b}, uNeg}]
              rw [hLA_eq, hLB_eq, hFilterOrient]
              have hP1 := hTetHit (q := (mk {a}, mk {w}, uPos, mk {a', b}))
                (x := mk {a}) (y := mk {a', b}) (z := uPos) (w := mk {w})
                hP14s
                (hMkSingNe ha'X haX ha_ne_a'.symm)
                (hMkSingNePair ha'X hVF_a'b hbX)
                (hMkSingNe hwX haX hw_ne_a)
                (hMkSingNePair hwX hVF_a'b hbX)
              have hP2 := hTetHit (q := (mk {a}, mk {w}, mk {w, b}, mk {a', b}))
                (x := mk {a}) (y := mk {a', b}) (z := mk {w}) (w := mk {w, b})
                hP14
                (hMkSingNe hwX haX hw_ne_a)
                (hMkSingNePair hwX hVF_a'b hbX)
                (hMkSingNePair haX hVF_wb hbX).symm
                (hMkPairNe hVF_wb hVF_a'b hwX hbX ha'X hbX (Or.inl hw_ne_a'))
              have hP3 := hTetHit (q := (mk {a}, uNeg, mk {w, b}, mk {a', b}))
                (x := mk {a}) (y := mk {a', b}) (z := mk {w, b}) (w := uNeg)
                hP14s
                (hMkSingNePair haX hVF_wb hbX).symm
                (hMkPairNe hVF_wb hVF_a'b hwX hbX ha'X hbX (Or.inl hw_ne_a'))
                (hMkSingNePair haX hVF_ab hbX).symm
                (hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl ha_ne_a'))
              change ([(mk {a}, mk {w}, uPos, mk {a', b}),
                       (mk {a}, mk {w}, mk {w, b}, mk {a', b}),
                       (mk {a}, uNeg, mk {w, b}, mk {a', b})].filter
                (fun q => decide (({mk {a}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                (fun q => tetFinset q \ {mk {a}, mk {a', b}}) =
                [{uPos, mk {w}}, {mk {w}, mk {w, b}}, {mk {w, b}, uNeg}]
              rw [List.filter_cons, hP1.1, List.filter_cons, hP2.1, List.filter_cons, hP3.1]
              simp only [↓reduceIte, List.filter_nil, List.map_cons, List.map_nil, hP1.2, hP2.2, hP3.2]
            rw [hEmitEq]; exact List.Perm.refl _
        · have hVF_wb := hPairVF ht hw_t hb_t hwX hbX
          refine ⟨[mk {w, b}], by simp, List.nodup_singleton _, ?_, ?_⟩
          · intro u hu; rw [List.mem_singleton] at hu; subst hu
            dsimp only [F₀] at hF₀_3set ⊢
            rw [hSuppMk hVF_wb, hF₀_3set]
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hnot⟩
              · rfl
              · exfalso; exact hnot (Or.inr (Or.inr rfl))
            · rintro rfl; exact ⟨Or.inl rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
          · have hEmitEq : emitLk e t = [{uPos, mk {w, b}}, {mk {w, b}, uNeg}] := by
              rw [he_mk]
              dsimp only [emitLk, truncNhdTetEmit]
              change (((match lA t, lB t with
                | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                | [a₀, a₁, a₂], [b₀] =>
                    [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                     (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                     (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                | [a₀, a₁], [b₀, b₁] =>
                    [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                     (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                     (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                  (fun s => decide (({mk {a}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                  (fun s => tetFinset s \ {mk {a}, mk {a', b}}) = [{uPos, mk {w, b}}, {mk {w, b}, uNeg}]
              rw [hLA_eq, hLB_eq, hFilterOrient]
              have hP1 := hTetMissR (q := (mk {a}, uPos, mk {w}, mk {w, b}))
                (x := mk {a}) (y := mk {a', b}) (by
                  simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, uPos]
                  rintro (h1 | h1 | h1 | h1)
                  · exact hMkSingNePair haX hVF_a'b hbX h1.symm
                  · exact hMkSingNePair ha'X hVF_a'b hbX h1.symm
                  · exact hMkSingNePair hwX hVF_a'b hbX h1.symm
                  · exact hMkPairNe hVF_a'b hVF_wb ha'X hbX hwX hbX (Or.inl hw_ne_a'.symm) h1)
              have hP2 := hTetHit (q := (mk {a}, uPos, mk {a', b}, mk {w, b}))
                (x := mk {a}) (y := mk {a', b}) (z := uPos) (w := mk {w, b})
                hP13
                (hMkSingNe ha'X haX ha_ne_a'.symm)
                (hMkSingNePair ha'X hVF_a'b hbX)
                (hMkSingNePair haX hVF_wb hbX).symm
                (hMkPairNe hVF_wb hVF_a'b hwX hbX ha'X hbX (Or.inl hw_ne_a'))
              have hP3 := hTetHit (q := (mk {a}, uNeg, mk {a', b}, mk {w, b}))
                (x := mk {a}) (y := mk {a', b}) (z := mk {w, b}) (w := uNeg)
                hP13s
                (hMkSingNePair haX hVF_wb hbX).symm
                (hMkPairNe hVF_wb hVF_a'b hwX hbX ha'X hbX (Or.inl hw_ne_a'))
                (hMkSingNePair haX hVF_ab hbX).symm
                (hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl ha_ne_a'))
              change ([(mk {a}, uPos, mk {w}, mk {w, b}),
                       (mk {a}, uPos, mk {a', b}, mk {w, b}),
                       (mk {a}, uNeg, mk {a', b}, mk {w, b})].filter
                (fun q => decide (({mk {a}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                (fun q => tetFinset q \ {mk {a}, mk {a', b}}) = [{uPos, mk {w, b}}, {mk {w, b}, uNeg}]
              rw [List.filter_cons, hP1, List.filter_cons, hP2.1, List.filter_cons, hP3.1]
              simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
                hP2.2, hP3.2]
            rw [hEmitEq]; exact List.Perm.refl _
        · have hVF_aw := hPairVF ht ha_t hw_t haX hwX
          have hVF_a'w := hPairVF ht ha'_t hw_t ha'X hwX
          refine ⟨[mk {a', w}, mk {a, w}], by simp, ?_, ?_, ?_⟩
          · rw [List.nodup_cons]
            exact ⟨by simp [hMkPairNe hVF_a'w hVF_aw ha'X hwX haX hwX (Or.inl ha_ne_a'.symm)],
                   List.nodup_singleton _⟩
          · intro u hu
            dsimp only [F₀] at hF₀_3set ⊢
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · rw [hSuppMk hVF_a'w, hF₀_3set]
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · exfalso; exact hnot (Or.inr (Or.inl rfl))
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
            · rw [hSuppMk hVF_aw, hF₀_3set]
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · exfalso; exact hnot (Or.inl rfl)
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
          · have hEmitEq : emitLk e t = [{mk {a, w}, uNeg}, {mk {a', w}, mk {a, w}}, {uPos, mk {a', w}}] := by
              rw [he_mk]
              dsimp only [emitLk, truncNhdTetEmit]
              change (((match lA t, lB t with
                | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                | [a₀, a₁, a₂], [b₀] =>
                    [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                     (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                     (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                | [a₀, a₁], [b₀, b₁] =>
                    [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                     (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                     (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                  (fun s => decide (({mk {a}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                  (fun s => tetFinset s \ {mk {a}, mk {a', b}}) =
                  [{mk {a, w}, uNeg}, {mk {a', w}, mk {a, w}}, {uPos, mk {a', w}}]
              rw [hLA_eq, hLB_eq, hFilterOrient]
              have hT1 := hTetHit (q := (mk {a}, mk {a, w}, uNeg, mk {a', b}))
                (x := mk {a}) (y := mk {a', b}) (z := mk {a, w}) (w := uNeg)
                hP14
                (hMkSingNePair haX hVF_aw hwX).symm
                (hMkPairNe hVF_aw hVF_a'b haX hwX ha'X hbX (Or.inl ha_ne_a'))
                (hMkSingNePair haX hVF_ab hbX).symm
                (hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl ha_ne_a'))
              have hT2 := hTetHit (q := (mk {a}, mk {a, w}, mk {a', w}, mk {a', b}))
                (x := mk {a}) (y := mk {a', b}) (z := mk {a', w}) (w := mk {a, w})
                hP14s
                (hMkSingNePair haX hVF_a'w hwX).symm
                (hMkPairNe hVF_a'w hVF_a'b ha'X hwX ha'X hbX (Or.inr hw_ne_b))
                (hMkSingNePair haX hVF_aw hwX).symm
                (hMkPairNe hVF_aw hVF_a'b haX hwX ha'X hbX (Or.inl ha_ne_a'))
              have hT3 := hTetHit (q := (mk {a}, uPos, mk {a', w}, mk {a', b}))
                (x := mk {a}) (y := mk {a', b}) (z := uPos) (w := mk {a', w})
                hP14
                (hMkSingNe ha'X haX ha_ne_a'.symm)
                (hMkSingNePair ha'X hVF_a'b hbX)
                (hMkSingNePair haX hVF_a'w hwX).symm
                (hMkPairNe hVF_a'w hVF_a'b ha'X hwX ha'X hbX (Or.inr hw_ne_b))
              change ([(mk {a}, mk {a, w}, uNeg, mk {a', b}),
                       (mk {a}, mk {a, w}, mk {a', w}, mk {a', b}),
                       (mk {a}, uPos, mk {a', w}, mk {a', b})].filter
                (fun q => decide (({mk {a}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                (fun q => tetFinset q \ {mk {a}, mk {a', b}}) =
                [{mk {a, w}, uNeg}, {mk {a', w}, mk {a, w}}, {uPos, mk {a', w}}]
              rw [List.filter_cons, hT1.1, List.filter_cons, hT2.1, List.filter_cons, hT3.1]
              simp only [↓reduceIte, List.filter_nil, List.map_cons, List.map_nil, hT1.2, hT2.2, hT3.2]
            rw [hEmitEq]
            exact List.reverse_perm [{uPos, mk {a', w}}, {mk {a', w}, mk {a, w}}, {mk {a, w}, uNeg}]
        · have hVF_aw := hPairVF ht ha_t hw_t haX hwX
          have hVF_a'w := hPairVF ht ha'_t hw_t ha'X hwX
          refine ⟨[mk {a', w}], by simp, List.nodup_singleton _, ?_, ?_⟩
          · intro u hu; rw [List.mem_singleton] at hu; subst hu
            dsimp only [F₀] at hF₀_3set ⊢
            rw [hSuppMk hVF_a'w, hF₀_3set]
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hnot⟩
              · exfalso; exact hnot (Or.inr (Or.inl rfl))
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, by simp [hw_ne_a, hw_ne_a', hw_ne_b]⟩
          · have hEmitEq : emitLk e t = [{mk {a', w}, uNeg}, {uPos, mk {a', w}}] := by
              rw [he_mk]
              dsimp only [emitLk, truncNhdTetEmit]
              change (((match lA t, lB t with
                | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
                | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
                | [a₀, a₁, a₂], [b₀] =>
                    [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                     (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                     (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
                | [a₀, a₁], [b₀, b₁] =>
                    [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                     (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                     (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
                | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f'))).filter
                  (fun s => decide (({mk {a}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset s))).map
                  (fun s => tetFinset s \ {mk {a}, mk {a', b}}) = [{mk {a', w}, uNeg}, {uPos, mk {a', w}}]
              rw [hLA_eq, hLB_eq, hFilterOrient]
              have hT1 := hTetMissR (q := (mk {a}, uNeg, mk {a, w}, mk {a', w}))
                (x := mk {a}) (y := mk {a', b}) (by
                  simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, uNeg]
                  rintro (h1 | h1 | h1 | h1)
                  · exact hMkSingNePair haX hVF_a'b hbX h1.symm
                  · exact hMkPairNe hVF_a'b hVF_ab ha'X hbX haX hbX (Or.inl ha_ne_a'.symm) h1
                  · exact hMkPairNe hVF_a'b hVF_aw ha'X hbX haX hwX (Or.inl ha_ne_a'.symm) h1
                  · exact hMkPairNe hVF_a'b hVF_a'w ha'X hbX ha'X hwX (Or.inr hw_ne_b.symm) h1)
              have hT2 := hTetHit (q := (mk {a}, uNeg, mk {a', b}, mk {a', w}))
                (x := mk {a}) (y := mk {a', b}) (z := mk {a', w}) (w := uNeg)
                hP13s
                (hMkSingNePair haX hVF_a'w hwX).symm
                (hMkPairNe hVF_a'w hVF_a'b ha'X hwX ha'X hbX (Or.inr hw_ne_b))
                (hMkSingNePair haX hVF_ab hbX).symm
                (hMkPairNe hVF_ab hVF_a'b haX hbX ha'X hbX (Or.inl ha_ne_a'))
              have hT3 := hTetHit (q := (mk {a}, uPos, mk {a', b}, mk {a', w}))
                (x := mk {a}) (y := mk {a', b}) (z := uPos) (w := mk {a', w})
                hP13
                (hMkSingNe ha'X haX ha_ne_a'.symm)
                (hMkSingNePair ha'X hVF_a'b hbX)
                (hMkSingNePair haX hVF_a'w hwX).symm
                (hMkPairNe hVF_a'w hVF_a'b ha'X hwX ha'X hbX (Or.inr hw_ne_b))
              change ([(mk {a}, uNeg, mk {a, w}, mk {a', w}),
                       (mk {a}, uNeg, mk {a', b}, mk {a', w}),
                       (mk {a}, uPos, mk {a', b}, mk {a', w})].filter
                (fun q => decide (({mk {a}, mk {a', b}} : Finset (Fin nV)) ⊆ tetFinset q))).map
                (fun q => tetFinset q \ {mk {a}, mk {a', b}}) = [{mk {a', w}, uNeg}, {uPos, mk {a', w}}]
              rw [List.filter_cons, hT1, List.filter_cons, hT2.1, List.filter_cons, hT3.1]
              simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
                hT2.2, hT3.2]
            rw [hEmitEq]
            exact List.reverse_perm [{uPos, mk {a', w}}, {mk {a', w}, uNeg}]
      
      rcases hTsSplit e t₀ hF3 ht₀ hF₀_sub_t₀ with
        ⟨t₁, w₁, ht₁, hw₁_not, htet₁, hLk₁⟩ |
        ⟨t₁, w₁, t₂, w₂, ht₁, ht₂, hw₁_not, hw₂_not, hw_ne, htet₁, htet₂, hLk₁₂⟩
      · left
        obtain ⟨I₁, hI₁_len, hI₁_nd, hI₁_supp, hI₁_perm⟩ := hArc t₁ w₁ ht₁ hw₁_not htet₁
        refine ⟨uPos :: I₁ ++ [uNeg], ?_, ?_, ?_⟩
        · refine List.nodup_append'.mpr ⟨?_, List.nodup_singleton _, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hI₁_nd⟩
            have h1 := hI₁_supp uPos hmem
            rw [huPos_empty] at h1
            exact Finset.singleton_ne_empty w₁ h1.symm
          · intro u hu₁ hv₂
            rw [List.mem_singleton] at hv₂; subst hv₂
            rcases List.mem_cons.mp hu₁ with hEq | huI₁
            · exact huPos_ne_uNeg hEq.symm
            · have h1 := hI₁_supp uNeg huI₁
              rw [huNeg_empty] at h1
              exact Finset.singleton_ne_empty w₁ h1.symm
        · rw [List.length_append, List.length_cons, List.length_singleton]; omega
        · change lkEdges.Perm (chainEdges (uPos :: I₁ ++ [uNeg]))
          rw [show lkEdges = emitLk e t₁ from hLk₁]; exact hI₁_perm
      · right
        obtain ⟨I₁, hI₁_len, hI₁_nd, hI₁_supp, hI₁_perm⟩ := hArc t₁ w₁ ht₁ hw₁_not htet₁
        obtain ⟨I₂, hI₂_len, hI₂_nd, hI₂_supp, hI₂_perm⟩ := hArc t₂ w₂ ht₂ hw₂_not htet₂
        let W := (uPos :: I₁) ++ uNeg :: I₂.reverse
        refine ⟨W, uPos, ?_, ?_, rfl, ?_⟩
        · refine List.nodup_append'.mpr ⟨?_, ?_, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hI₁_nd⟩
            have h1 := hI₁_supp uPos hmem
            rw [huPos_empty] at h1
            exact Finset.singleton_ne_empty w₁ h1.symm
          · rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, List.nodup_reverse.mpr hI₂_nd⟩
            rw [List.mem_reverse] at hmem
            have h2 := hI₂_supp uNeg hmem
            rw [huNeg_empty] at h2
            exact Finset.singleton_ne_empty w₂ h2.symm
          · intro u hu₁ hv₂
            rcases List.mem_cons.mp hu₁ with hEq₁ | huI₁ <;>
              rcases List.mem_cons.mp hv₂ with hEq₂ | huI₂
            · exact huPos_ne_uNeg (hEq₁.symm.trans hEq₂)
            · subst hEq₁
              rw [List.mem_reverse] at huI₂
              have h2 := hI₂_supp uPos huI₂
              rw [huPos_empty] at h2
              exact Finset.singleton_ne_empty w₂ h2.symm
            · subst hEq₂
              have h1 := hI₁_supp uNeg huI₁
              rw [huNeg_empty] at h1
              exact Finset.singleton_ne_empty w₁ h1.symm
            · rw [List.mem_reverse] at huI₂
              have h1 := hI₁_supp u huI₁
              have h2 := hI₂_supp u huI₂
              exact hw_ne (Finset.singleton_inj.mp (h1.symm.trans h2))
        · dsimp only [W]
          rw [List.length_append, List.length_cons, List.length_cons, List.length_reverse]; omega
        · have hW_app : W ++ [uPos] = (uPos :: I₁) ++ uNeg :: (I₂.reverse ++ [uPos]) := by
            dsimp only [W]
            simp only [List.append_assoc, List.cons_append]
          have hRevArc : (uPos :: I₂ ++ [uNeg]).reverse = uNeg :: (I₂.reverse ++ [uPos]) := by
            simp only [List.cons_append, List.reverse_cons, List.reverse_append,
              List.reverse_nil, List.nil_append, List.singleton_append, List.append_assoc]
          change lkEdges.Perm (chainEdges (W ++ [uPos]))
          rw [show lkEdges = emitLk e t₁ ++ emitLk e t₂ from hLk₁₂,
            hW_app, hCE_append_cons, ← hRevArc, hCE_reverse]
          change (emitLk e t₁ ++ emitLk e t₂).Perm
            (chainEdges (uPos :: I₁ ++ [uNeg]) ++ (chainEdges (uPos :: I₂ ++ [uNeg])).reverse)
          exact hI₁_perm.append (hI₂_perm.trans (List.reverse_perm _).symm)
    have hVertCard : ∀ u : Fin nV,
        (truncNhdVertSupp m K' f' u).card = 1 ∨ (truncNhdVertSupp m K' f' u).card = 2 := by
      intro u
      have hu := hSuppMemVF u
      dsimp only [VF, truncNhdVertFinset] at hu
      rcases Finset.mem_union.mp hu with hSing | hPair
      · left
        rcases Finset.mem_image.mp hSing with ⟨a, _, ha_eq⟩
        change (vSupp u).card = 1
        rw [← ha_eq, Finset.card_singleton]
      · right
        rcases Finset.mem_image.mp hPair with ⟨p, hp, hp_eq⟩
        have hp_prod := (Finset.mem_filter.mp hp).1
        rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
        have hp2_not : p.2 ∉ X₀ := (Finset.mem_sdiff.mp hp2).2
        have hne : p.1 ≠ p.2 := fun h => hp2_not (h ▸ hp1)
        change (vSupp u).card = 2
        rw [← hp_eq]
        exact Finset.card_pair hne
    intro e he_card he_simp hGe3
    rcases Finset.card_eq_two.mp he_card with ⟨u₁, u₂, hu_ne, he_eq⟩
    rcases hVertCard u₁ with hc₁ | hc₁ <;> rcases hVertCard u₂ with hc₂ | hc₂
    · exfalso
      rw [he_eq, Finset.biUnion_insert, Finset.singleton_biUnion] at hGe3
      have hle := Finset.card_union_le (truncNhdVertSupp m K' f' u₁) (truncNhdVertSupp m K' f' u₂)
      omega
    · subst he_eq
      exact h_s4 u₁ u₂ hc₁ hc₂ he_simp hGe3
    · have he_comm : e = {u₂, u₁} := he_eq.trans (Finset.pair_comm u₁ u₂)
      subst he_comm
      exact h_s4 u₂ u₁ hc₂ hc₁ he_simp hGe3
    · subst he_eq
      exact Or.inl (h_s3 u₁ u₂ hu_ne hc₁ hc₂ he_simp)
  intro V e he_card he_simp hGe3
  exact h_s2 V e he_card (hAllWitness e he_card he_simp hGe3)


theorem trunc_nhd_singleton_vertex_links : ∀ (M : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
    IsValidCombMan3 M K' →
    let V := truncNhdCombMan m K' f'
    ∀ v : Fin V.n, (truncNhdVertSupp m K' f' v).card = 1 →
      let lkTris := (V.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin V.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      IsSimpleGraphConn lkVerts lkTris ∧
      ((∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) →
        (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
      ((¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) →
        (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) :=
by
  classical
  intro M m K' f' hValid V v hvCard lkTris lkEdgesSet lkVerts
  
  have hBdryIffLk : ∀ (K : CombMan3) (z : Fin K.n),
      let L := (K.tets.filter (fun t => decide (z ∈ tetFinset t))).map (fun t => tetFinset t \ {z})
      (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ z ∈ f) ↔
        (∃ c : Finset (Fin K.n), c.card = 2 ∧ z ∉ c ∧
          (L.filter (fun σ => decide (c ⊆ σ))).length = 1) := by
    intro K z L
    have hLenEq : ∀ {c : Finset (Fin K.n)}, z ∉ c →
        (L.filter (fun σ => decide (c ⊆ σ))).length =
          (K.tets.filter (fun t => decide (insert z c ⊆ tetFinset t))).length := by
      intro c hzc
      dsimp only [L]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr (fun t _ => ?_)
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      rw [Finset.insert_subset_iff, Finset.subset_sdiff, Finset.disjoint_singleton_right]
      tauto
    constructor
    · rintro ⟨f, ⟨hf3, hf1⟩, hzf⟩
      refine ⟨f \ {z}, ?_, by simp, ?_⟩
      · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hzf, hf3]
      · rw [hLenEq (by simp), Finset.insert_sdiff_self_of_mem hzf]
        exact hf1
    · rintro ⟨c, hc2, hzc, hc1⟩
      refine ⟨insert z c, ⟨?_, ?_⟩, Finset.mem_insert_self z c⟩
      · rw [Finset.card_insert_of_notMem hzc, hc2]
      · rw [← hLenEq hzc]
        exact hc1
  
  have hCardTwoSub : ∀ {α : Type} [DecidableEq α] {x y z : α} {c : Finset α},
      c.card = 2 → (c ⊆ ({x, y, z} : Finset α) ↔ c = {x, y} ∨ c = {x, z} ∨ c = {y, z}) := by
    intro α _ x y z c hc
    constructor
    · intro hsub
      rcases Finset.card_eq_two.mp hc with ⟨p, q, hpq, rfl⟩
      have hp : p = x ∨ p = y ∨ p = z := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub (Finset.mem_insert_self p {q})
      have hq : q = x ∨ q = y ∨ q = z := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.pair_comm _ _)
      · exact absurd rfl hpq
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact Or.inr (Or.inr (Finset.pair_comm _ _))
      · exact absurd rfl hpq
    · rintro (rfl | rfl | rfl) <;> intro w hw <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢ <;> tauto
  have hPairSub : ∀ {α : Type} [DecidableEq α] (p q x y z : α),
      ({p, q} : Finset α) ⊆ ({x, y, z} : Finset α) ↔
        (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z) := by
    intro α _ p q x y z
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_insert, Finset.mem_singleton]
  have hNodup3 : ∀ {α : Type} {x₀ x₁ x₂ : α},
      List.Nodup [x₀, x₁, x₂] ↔ x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ := by
    intro α x₀ x₁ x₂
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or]
    tauto
  have hNodup4 : ∀ {α : Type} {x₀ x₁ x₂ x₃ : α},
      List.Nodup [x₀, x₁, x₂, x₃] ↔
        x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
    intro α x₀ x₁ x₂ x₃
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or]
    tauto
  have hNodup5 : ∀ {α : Type} {x₀ x₁ x₂ x₃ x₄ : α},
      List.Nodup [x₀, x₁, x₂, x₃, x₄] ↔
        x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₀ ≠ x₄ ∧
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ := by
    intro α x₀ x₁ x₂ x₃ x₄
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or]
    tauto
  have hOrFan1V : ∀ (P₀ P₁ P₂ P₃ : Prop),
      ((P₀ ∨ P₁ ∨ P₃) ∨ (P₀ ∨ P₂ ∨ P₃)) ↔ (P₀ ∨ P₁ ∨ P₂ ∨ P₃) := by
    intro P₀ P₁ P₂ P₃; tauto
  have hOrFan2V : ∀ (P₀ P₁ P₂ P₃ P₄ : Prop),
      ((P₀ ∨ P₁ ∨ P₄) ∨ (P₀ ∨ P₃ ∨ P₄) ∨ (P₂ ∨ P₃ ∨ P₄)) ↔
        (P₀ ∨ P₁ ∨ P₂ ∨ P₃ ∨ P₄) := by
    intro P₀ P₁ P₂ P₃ P₄; tauto
  have hFan0 : ∀ (u₀ u₁ u₂ : Fin V.n), List.Nodup [u₀, u₁, u₂] →
      let L : List (Finset (Fin V.n)) := [{u₀, u₁, u₂}]
      let P : Finset (Finset (Fin V.n)) := {{u₀, u₁}, {u₀, u₂}, {u₁, u₂}}
      (∀ σ ∈ L, u₀ ∈ σ) ∧
      (∀ u, (∃ σ ∈ L, u ∈ σ) ↔ u ∈ ({u₀, u₁, u₂} : Finset (Fin V.n))) ∧
      (∀ c : Finset (Fin V.n), c.card = 2 →
        (c ∈ P → (L.filter (fun σ => decide (c ⊆ σ))).length = 1) ∧
        (c ∉ P → (L.filter (fun σ => decide (c ⊆ σ))).length = 0)) := by
    intro u₀ u₁ u₂ hnd L P
    rw [hNodup3] at hnd
    rcases hnd with ⟨h01, h02, h12⟩
    refine ⟨?_, ?_, ?_⟩
    · intro σ hσ
      simp only [L, List.mem_singleton] at hσ
      subst hσ
      simp
    · intro u
      simp [L]
    · intro c hc2
      constructor
      · intro hcP
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hcP
        rcases hcP with rfl | rfl | rfl <;>
          simp [L, hPairSub]
      · intro hcNotP
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro σ hσ
        simp only [L, List.mem_singleton] at hσ
        subst hσ
        rw [decide_eq_true_eq, hCardTwoSub hc2]
        rintro (rfl | rfl | rfl) <;> apply hcNotP <;> simp [P]
  have hFan1 : ∀ (u₀ u₁ u₂ m₁ : Fin V.n), List.Nodup [u₀, u₁, u₂, m₁] →
      let L : List (Finset (Fin V.n)) := [{u₀, u₁, m₁}, {u₀, u₂, m₁}]
      let P : Finset (Finset (Fin V.n)) := {{u₀, u₁}, {u₀, u₂}, {u₁, m₁}, {u₂, m₁}}
      (∀ σ ∈ L, u₀ ∈ σ) ∧
      (∀ u, (∃ σ ∈ L, u ∈ σ) ↔ u ∈ ({u₀, u₁, u₂, m₁} : Finset (Fin V.n))) ∧
      (∀ c : Finset (Fin V.n), c.card = 2 →
        (c = {u₀, m₁} → (L.filter (fun σ => decide (c ⊆ σ))).length = 2) ∧
        (c ∈ P → (L.filter (fun σ => decide (c ⊆ σ))).length = 1) ∧
        (c ≠ {u₀, m₁} → c ∉ P → (L.filter (fun σ => decide (c ⊆ σ))).length = 0)) := by
    intro u₀ u₁ u₂ m₁ hnd L P
    rw [hNodup4] at hnd
    rcases hnd with ⟨h01, h02, h0m1, h12, h1m1, h2m1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro σ hσ
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl <;> simp
    · intro u
      simp only [L, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Finset.mem_insert, Finset.mem_singleton]
      exact hOrFan1V _ _ _ _
    · intro c hc2
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        simp [L, hPairSub]
      · intro hcP
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hcP
        rcases hcP with rfl | rfl | rfl | rfl <;>
          simp [L, hPairSub, h01, h02, h12, h1m1, h2m1,
            Ne.symm h01, Ne.symm h02, Ne.symm h12, Ne.symm h1m1, Ne.symm h2m1]
      · intro hcNe hcNotP
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro σ hσ
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases hσ with rfl | rfl
        · rw [decide_eq_true_eq, hCardTwoSub hc2]
          rintro (rfl | rfl | rfl)
          · exact hcNotP (by simp [P])
          · exact hcNe rfl
          · exact hcNotP (by simp [P])
        · rw [decide_eq_true_eq, hCardTwoSub hc2]
          rintro (rfl | rfl | rfl)
          · exact hcNotP (by simp [P])
          · exact hcNe rfl
          · exact hcNotP (by simp [P])
  have hFan2 : ∀ (u₀ u₁ u₂ m₀ m₁ : Fin V.n), List.Nodup [u₀, u₁, u₂, m₀, m₁] →
      let L : List (Finset (Fin V.n)) := [{u₀, u₁, m₁}, {u₀, m₀, m₁}, {u₂, m₀, m₁}]
      let C : Finset (Finset (Fin V.n)) := {{u₀, m₁}, {m₀, m₁}}
      let P : Finset (Finset (Fin V.n)) := {{u₀, u₁}, {u₀, m₀}, {u₂, m₀}, {u₁, m₁}, {u₂, m₁}}
      (∀ σ ∈ L, m₁ ∈ σ) ∧
      (∀ u, (∃ σ ∈ L, u ∈ σ) ↔ u ∈ ({u₀, u₁, u₂, m₀, m₁} : Finset (Fin V.n))) ∧
      C.card = 2 ∧
      (∀ c : Finset (Fin V.n), c.card = 2 →
        (c ∈ C → (L.filter (fun σ => decide (c ⊆ σ))).length = 2) ∧
        (c ∈ P → (L.filter (fun σ => decide (c ⊆ σ))).length = 1) ∧
        (c ∉ C → c ∉ P → (L.filter (fun σ => decide (c ⊆ σ))).length = 0)) := by
    intro u₀ u₁ u₂ m₀ m₁ hnd L C P
    rw [hNodup5] at hnd
    rcases hnd with ⟨h01, h02, h0m0, h0m1, h12, h1m0, h1m1, h2m0, h2m1, hm01⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro σ hσ
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl <;> simp
    · intro u
      simp only [L, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Finset.mem_insert, Finset.mem_singleton]
      exact hOrFan2V _ _ _ _ _
    · refine Finset.card_pair ?_
      intro hEq
      have hmem : u₀ ∈ ({m₀, m₁} : Finset (Fin V.n)) := by
        rw [← hEq]; exact Finset.mem_insert_self u₀ {m₁}
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact h0m0 rfl
      · exact h0m1 rfl
    · intro c hc2
      refine ⟨?_, ?_, ?_⟩
      · intro hcC
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hcC
        rcases hcC with rfl | rfl <;>
          simp [L, hPairSub, h01, h02, h0m0, h0m1, hm01,
            Ne.symm h0m0, Ne.symm h0m1, Ne.symm h1m0, Ne.symm h1m1,
            Ne.symm h2m0, Ne.symm h2m1, Ne.symm hm01]
      · intro hcP
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hcP
        rcases hcP with rfl | rfl | rfl | rfl | rfl <;>
          simp [L, hPairSub, h01, h02, h0m0, h0m1, h12, h1m0, h1m1, h2m0, h2m1, hm01,
            Ne.symm h01, Ne.symm h02, Ne.symm h0m0, Ne.symm h0m1, Ne.symm h12,
            Ne.symm h1m0, Ne.symm h1m1, Ne.symm h2m0, Ne.symm h2m1, Ne.symm hm01]
      · intro hcNotC hcNotP
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro σ hσ
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases hσ with rfl | rfl | rfl
        · rw [decide_eq_true_eq, hCardTwoSub hc2]
          rintro (rfl | rfl | rfl)
          · exact hcNotP (by simp [P])
          · exact hcNotC (by simp [C])
          · exact hcNotP (by simp [P])
        · rw [decide_eq_true_eq, hCardTwoSub hc2]
          rintro (rfl | rfl | rfl)
          · exact hcNotP (by simp [P])
          · exact hcNotC (by simp [C])
          · exact hcNotC (by simp [C])
        · rw [decide_eq_true_eq, hCardTwoSub hc2]
          rintro (rfl | rfl | rfl)
          · exact hcNotP (by simp [P])
          · exact hcNotP (by simp [P])
          · exact hcNotC (by simp [C])
  
  obtain ⟨X₀, hX₀_def⟩ : ∃ x, x = truncNhdX0 m K' f' := ⟨_, rfl⟩
  obtain ⟨VF, hVF_def⟩ : ∃ x, x = truncNhdVertFinset m K' f' := ⟨_, rfl⟩
  obtain ⟨vSupp, hvSupp_def⟩ : ∃ x : Fin V.n → Finset (Fin K'.n), x = truncNhdVertSupp m K' f' :=
    ⟨_, rfl⟩
  obtain ⟨mk, hmk_def⟩ : ∃ x : Finset (Fin K'.n) → Fin V.n, x = truncNhdMkVert m K' f' :=
    ⟨_, rfl⟩
  have hInjSupp : Function.Injective vSupp := by
    rw [hvSupp_def]
    intro u₁ u₂ hEq
    exact (truncNhdVertEquiv m K' f').symm.injective (Subtype.ext hEq)
  have hSuppMk : ∀ {s : Finset (Fin K'.n)}, s ∈ VF → vSupp (mk s) = s := by
    intro s hs
    rw [hVF_def] at hs
    rw [hvSupp_def, hmk_def]
    dsimp only [truncNhdVertSupp, truncNhdMkVert]
    rw [dif_pos hs, Equiv.symm_apply_apply]
  have hMemVF_sing : ∀ {x : Fin K'.n}, x ∈ X₀ → ({x} : Finset (Fin K'.n)) ∈ VF := by
    intro x hx
    rw [hX₀_def] at hx
    rw [hVF_def]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hMemVF_pair : ∀ {x b : Fin K'.n}, x ∈ X₀ → b ∉ X₀ →
      (∃ t ∈ K'.tets, x ∈ tetFinset t ∧ b ∈ tetFinset t) →
      ({x, b} : Finset (Fin K'.n)) ∈ VF := by
    intro x b hx hb ht
    rw [hX₀_def] at hx hb
    rw [hVF_def]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, b), ?_, rfl⟩)
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    exact ⟨⟨hx, Finset.mem_univ b, hb⟩, decide_eq_true ht⟩
  have hvCard' : (vSupp v).card = 1 := by
    rw [hvSupp_def]; exact hvCard
  have hExCore : ∃ a ∈ X₀, vSupp v = {a} := by
    have hvVF : truncNhdVertSupp m K' f' v ∈ truncNhdVertFinset m K' f' :=
      ((truncNhdVertEquiv m K' f').symm v).2
    rcases Finset.mem_union.mp hvVF with hSing | hPair
    · rcases Finset.mem_image.mp hSing with ⟨a, haX₀, haEq⟩
      rw [← hX₀_def] at haX₀
      rw [← hvSupp_def] at haEq
      exact ⟨a, haX₀, haEq.symm⟩
    · exfalso
      rcases Finset.mem_image.mp hPair with ⟨p, hp, hpEq⟩
      have hpProd := (Finset.mem_filter.mp hp).1
      rcases Finset.mem_product.mp hpProd with ⟨hp1, hp2⟩
      have hp2Not : p.2 ∉ truncNhdX0 m K' f' := (Finset.mem_sdiff.mp hp2).2
      have hne : p.1 ≠ p.2 := fun h => hp2Not (h ▸ hp1)
      have hc2 : (vSupp v).card = 2 := by
        rw [hvSupp_def, ← hpEq]; exact Finset.card_pair hne
      omega
  obtain ⟨a, haX₀, haSupp⟩ := hExCore
  have hvMk : v = mk {a} :=
    hInjSupp (haSupp.trans (hSuppMk (hMemVF_sing haX₀)).symm)
  
  have hTetCard4 : ∀ t ∈ K'.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hDet : 0 < det3Vec (K'.pos t.2.1 - K'.pos t.1)
        (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) :=
      hValid.2.2.2.1 t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hDet; unfold det3Vec at hDet; simp at hDet
    have h13 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h, sub_self] at hDet; unfold det3Vec at hDet; simp at hDet
    have h14 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h, sub_self] at hDet; unfold det3Vec at hDet; simp at hDet
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hDet
      have h0 : det3Vec (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by
        unfold det3Vec; ring
      linarith
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hDet
      have h0 : det3Vec (K'.pos t.2.2.2 - K'.pos t.1)
          (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by
        unfold det3Vec; ring
      linarith
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hDet
      have h0 : det3Vec (K'.pos t.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by
        unfold det3Vec; ring
      linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]
  obtain ⟨lkTris₀, hLK₀_def⟩ : ∃ x,
      x = (K'.tets.filter (fun t => decide (a ∈ tetFinset t))).map (fun t => tetFinset t \ {a}) :=
    ⟨_, rfl⟩
  obtain ⟨lkEdgesSet₀, hLE₀_def⟩ : ∃ x,
      x = (Finset.univ : Finset (Finset (Fin K'.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris₀, s ⊆ f) :=
    ⟨_, rfl⟩
  obtain ⟨lkVerts₀, hLV₀_def⟩ : ∃ x,
      x = Finset.univ.filter (fun w : Fin K'.n => ∃ f ∈ lkTris₀, w ∈ f) :=
    ⟨_, rfl⟩
  have hLink₀ : IsSimpleGraphConn lkVerts₀ lkTris₀ ∧
      ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ a ∈ f) →
        (lkVerts₀.card : ℤ) - (lkEdgesSet₀.card : ℤ) + (lkTris₀.length : ℤ) = 1) ∧
      ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ a ∈ f) →
        (lkVerts₀.card : ℤ) - (lkEdgesSet₀.card : ℤ) + (lkTris₀.length : ℤ) = 2) := by
    have h := hValid.2.2.2.2.2.2.2.1 a
    dsimp only at h
    rwa [← hLK₀_def, ← hLE₀_def, ← hLV₀_def] at h
  obtain ⟨hConn₀, hChi₀Bdry, hChi₀Int⟩ := hLink₀
  have hTri₀Props : ∀ {τ : Finset (Fin K'.n)}, τ ∈ lkTris₀ →
      τ.card = 3 ∧ a ∉ τ ∧ ∃ t ∈ K'.tets, a ∈ tetFinset t ∧ insert a τ = tetFinset t := by
    intro τ hτ
    rw [hLK₀_def] at hτ
    rcases List.mem_map.mp hτ with ⟨t, htF, rfl⟩
    rw [List.mem_filter, decide_eq_true_eq] at htF
    have hIns : insert a (tetFinset t \ {a}) = tetFinset t :=
      Finset.insert_sdiff_self_of_mem htF.2
    have hCardIns : (insert a (tetFinset t \ {a})).card = (tetFinset t \ {a}).card + 1 :=
      Finset.card_insert_of_notMem (by simp)
    rw [hIns, hTetCard4 t htF.1] at hCardIns
    exact ⟨by omega, by simp, t, htF.1, htF.2, hIns⟩
  have hNodupT₀ : lkTris₀.Nodup := by
    let L_a := K'.tets.filter (fun t => decide (a ∈ tetFinset t))
    have hMapEq : L_a.map tetFinset =
        (K'.tets.map tetFinset).filter (fun S => decide (a ∈ S)) := by
      dsimp only [L_a]
      rw [List.filter_map]
      rfl
    have hNodupLa : (L_a.map tetFinset).Nodup := by
      rw [hMapEq]
      exact hValid.2.1.filter _
    have hLkEq : lkTris₀ = (L_a.map tetFinset).map (fun S => S \ {a}) := by
      rw [hLK₀_def]
      dsimp only [L_a]
      rw [List.map_map]
      rfl
    rw [hLkEq]
    refine List.Nodup.map_on ?_ hNodupLa
    intro S₁ hS₁ S₂ hS₂ hEq
    rcases List.mem_map.mp hS₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hS₂ with ⟨t₂, ht₂, rfl⟩
    have ha₁ : a ∈ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
    have ha₂ : a ∈ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
    calc tetFinset t₁ = insert a (tetFinset t₁ \ {a}) := (Finset.insert_sdiff_self_of_mem ha₁).symm
      _ = insert a (tetFinset t₂ \ {a}) := by rw [hEq]
      _ = tetFinset t₂ := Finset.insert_sdiff_self_of_mem ha₂
  
  obtain ⟨Φ_a, hΦ_def⟩ : ∃ x : Fin K'.n → Fin V.n,
      x = (fun w => if w ∈ X₀ then mk {w} else mk {a, w}) := ⟨_, rfl⟩
  obtain ⟨ψ₁, hψ₁_def⟩ : ∃ x : Fin V.n → Finset (Fin K'.n),
      x = (fun u => vSupp u \ {a}) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ_def⟩ : ∃ x : Finset (Fin V.n) → Finset (Fin K'.n),
      x = (fun c => c.biUnion ψ₁) := ⟨_, rfl⟩
  obtain ⟨E_sub, hEsub_def⟩ : ∃ x : Finset (Finset (Fin K'.n)),
      x = lkEdgesSet₀.filter (fun e => ∃ x ∈ X₀, ∃ b, b ∉ X₀ ∧ a < x ∧ e = {x, b}) := ⟨_, rfl⟩
  have hPsi1_v : ψ₁ v = ∅ := by
    rw [hψ₁_def]; dsimp only; rw [haSupp, Finset.sdiff_self]
  have hPsi1_phi : ∀ {w : Fin K'.n}, (∃ τ ∈ lkTris₀, w ∈ τ) → ψ₁ (Φ_a w) = {w} := by
    rintro w ⟨τ, hτ, hwτ⟩
    obtain ⟨_, haNotτ, t, ht, hat, hIns⟩ := hTri₀Props hτ
    have hwa : w ≠ a := fun h => haNotτ (h ▸ hwτ)
    have hwt : w ∈ tetFinset t := hIns ▸ Finset.mem_insert_of_mem hwτ
    rw [hψ₁_def, hΦ_def]
    dsimp only
    by_cases hwX : w ∈ X₀
    · rw [if_pos hwX, hSuppMk (hMemVF_sing hwX)]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hwa⟩⟩
    · rw [if_neg hwX, hSuppMk (hMemVF_pair haX₀ hwX ⟨t, ht, hat, hwt⟩)]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hza⟩
        · exact absurd rfl hza
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hwa⟩
  have hPsi1_cross : ∀ {x b : Fin K'.n}, x ∈ X₀ → b ∉ X₀ → x ≠ a →
      (∃ t ∈ K'.tets, x ∈ tetFinset t ∧ b ∈ tetFinset t) →
      ψ₁ (mk {x, b}) = {x, b} ∧ ({x, b} : Finset (Fin K'.n)).card = 2 := by
    intro x b hx hb hxa ht
    have hxb : x ≠ b := fun h => hb (h ▸ hx)
    have hba : b ≠ a := fun h => hb (h ▸ haX₀)
    refine ⟨?_, Finset.card_pair hxb⟩
    rw [hψ₁_def]; dsimp only
    rw [hSuppMk (hMemVF_pair hx hb ht)]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hxa⟩
      · exact ⟨Or.inr rfl, hba⟩
  have hPsi1_sub : ∀ {e : Finset (Fin K'.n)}, e ∈ E_sub → ψ₁ (mk e) = e ∧ e.card = 2 := by
    intro e he
    rw [hEsub_def] at he
    have heLk : e ∈ lkEdgesSet₀ := (Finset.mem_filter.mp he).1
    have heSub := (Finset.mem_filter.mp he).2
    rw [hLE₀_def] at heLk
    rcases (Finset.mem_filter.mp heLk).2.2 with ⟨τ, hτ, heτ⟩
    obtain ⟨_, _, t, ht, _, hIns⟩ := hTri₀Props hτ
    rcases heSub with ⟨x, hx, b, hb, hax, rfl⟩
    have hxt : x ∈ tetFinset t :=
      hIns ▸ Finset.mem_insert_of_mem (heτ (Finset.mem_insert_self x {b}))
    have hbt : b ∈ tetFinset t :=
      hIns ▸ Finset.mem_insert_of_mem (heτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    exact hPsi1_cross hx hb (ne_of_gt hax) ⟨t, ht, hxt, hbt⟩
  have hNeV_of_nonempty : ∀ {u : Fin V.n}, (ψ₁ u).Nonempty → u ≠ v := by
    intro u hne hEq
    rw [hEq, hPsi1_v] at hne
    exact Finset.not_nonempty_empty hne
  have hPhiNeV : ∀ {w : Fin K'.n}, (∃ τ ∈ lkTris₀, w ∈ τ) → Φ_a w ≠ v := by
    intro w hw
    refine hNeV_of_nonempty ?_
    rw [hPsi1_phi hw]
    exact Finset.singleton_nonempty w
  have hPhiInjOn : ∀ {w₁ w₂ : Fin K'.n},
      (∃ τ ∈ lkTris₀, w₁ ∈ τ) → (∃ τ ∈ lkTris₀, w₂ ∈ τ) →
      Φ_a w₁ = Φ_a w₂ → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ hEq
    have h := congrArg ψ₁ hEq
    rw [hPsi1_phi hw₁, hPsi1_phi hw₂] at h
    exact Finset.singleton_inj.mp h
  have hPhiNeCross : ∀ {w : Fin K'.n} {u : Fin V.n},
      (∃ τ ∈ lkTris₀, w ∈ τ) → (ψ₁ u).card = 2 → Φ_a w ≠ u := by
    intro w u hw hu2 hEq
    have h := congrArg (fun z => (ψ₁ z).card) hEq
    rw [hPsi1_phi hw, Finset.card_singleton, hu2] at h
    omega
  
  have hSortedEq : ∀ {l₁ l₂ : List (Fin K'.n)},
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ w, w ∈ l₁ ↔ w ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ h
      cases l₂ with
      | nil => rfl
      | cons y ys => cases (h y).mpr List.mem_cons_self
    | cons x xs ih =>
      intro l₂ hp₁ hp₂ h
      cases l₂ with
      | nil => cases (h x).mp List.mem_cons_self
      | cons y ys =>
        rw [List.pairwise_cons] at hp₁ hp₂
        have hxy : x = y := by
          have hx : x = y ∨ x ∈ ys := List.mem_cons.mp ((h x).mp List.mem_cons_self)
          have hy : y = x ∨ y ∈ xs := List.mem_cons.mp ((h y).mpr List.mem_cons_self)
          rcases hx with rfl | hx_ys
          · rfl
          · rcases hy with rfl | hy_xs
            · rfl
            · exact absurd (lt_trans (hp₁.1 y hy_xs) (hp₂.1 x hx_ys)) (lt_irrefl x)
        subst hxy
        congr 1
        refine ih hp₁.2 hp₂.2 (fun w => ⟨fun hw => ?_, fun hw => ?_⟩)
        · rcases List.mem_cons.mp ((h w).mp (List.mem_cons_of_mem x hw)) with rfl | hw'
          · exact absurd (hp₁.1 w hw) (lt_irrefl w)
          · exact hw'
        · rcases List.mem_cons.mp ((h w).mpr (List.mem_cons_of_mem x hw)) with rfl | hw'
          · exact absurd (hp₂.1 w hw) (lt_irrefl w)
          · exact hw'
  have hLen1 : ∀ {l : List (Fin K'.n)}, l.length = 1 → ∃ w₀, l = [w₀] := by
    intro l hlen
    rcases l with _ | ⟨w₀, _ | _⟩ <;> simp at hlen
    exact ⟨w₀, rfl⟩
  have hLen2 : ∀ {l : List (Fin K'.n)}, l.length = 2 → l.Pairwise (· < ·) →
      ∃ w₀ w₁, w₀ < w₁ ∧ l = [w₀, w₁] := by
    intro l hlen hp
    rcases l with _ | ⟨w₀, _ | ⟨w₁, _ | _⟩⟩ <;> simp at hlen
    rw [List.pairwise_cons] at hp
    exact ⟨w₀, w₁, hp.1 w₁ List.mem_cons_self, rfl⟩
  have hLen3 : ∀ {l : List (Fin K'.n)}, l.length = 3 → l.Pairwise (· < ·) →
      ∃ w₀ w₁ w₂, w₀ < w₁ ∧ w₁ < w₂ ∧ l = [w₀, w₁, w₂] := by
    intro l hlen hp
    rcases l with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | _⟩⟩⟩ <;> simp at hlen
    rw [List.pairwise_cons, List.pairwise_cons] at hp
    exact ⟨w₀, w₁, w₂, hp.1 w₁ List.mem_cons_self, hp.2.1 w₂ List.mem_cons_self, rfl⟩
  have hPairwise3 : ∀ {x₀ x₁ x₂ : Fin K'.n},
      x₀ < x₁ → x₁ < x₂ → [x₀, x₁, x₂].Pairwise (· < ·) := by
    intro x₀ x₁ x₂ h01 h12
    simp [h01, h12, lt_trans h01 h12]
  have hPairwise4 : ∀ {x₀ x₁ x₂ x₃ : Fin K'.n},
      x₀ < x₁ → x₁ < x₂ → x₂ < x₃ → [x₀, x₁, x₂, x₃].Pairwise (· < ·) := by
    intro x₀ x₁ x₂ x₃ h01 h12 h23
    simp [h01, h12, h23, lt_trans h01 h12, lt_trans h12 h23, lt_trans (lt_trans h01 h12) h23]
  have hPartAB : ∀ (τ : Finset (Fin K'.n)),
      let τ_A := (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∈ X₀))
      let τ_B := (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∉ X₀))
      τ_A.Pairwise (· < ·) ∧ τ_B.Pairwise (· < ·) ∧
      τ_A.length + τ_B.length = τ.card ∧
      (∀ w, w ∈ τ ↔ w ∈ τ_A ∨ w ∈ τ_B) := by
    intro τ τ_A τ_B
    have hpA : τ_A.Pairwise (· < ·) := (List.pairwise_lt_finRange K'.n).filter _
    have hpB : τ_B.Pairwise (· < ·) := (List.pairwise_lt_finRange K'.n).filter _
    have hnA : τ_A.Nodup := (List.nodup_finRange K'.n).filter _
    have hnB : τ_B.Nodup := (List.nodup_finRange K'.n).filter _
    have hfA : τ_A.toFinset = τ ∩ X₀ := by
      ext w; simp [τ_A]
    have hfB : τ_B.toFinset = τ \ X₀ := by
      ext w; simp [τ_B]
    have hLenSum : τ_A.length + τ_B.length = τ.card := by
      rw [← List.toFinset_card_of_nodup hnA, ← List.toFinset_card_of_nodup hnB,
        hfA, hfB, Finset.card_inter_add_card_sdiff]
    refine ⟨hpA, hpB, hLenSum, fun w => ?_⟩
    rw [← List.mem_toFinset, ← List.mem_toFinset, hfA, hfB, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hwX : w ∈ X₀
    · exact ⟨fun hw => Or.inl ⟨hw, hwX⟩, fun h => h.elim And.left And.left⟩
    · exact ⟨fun hw => Or.inr ⟨hw, hwX⟩, fun h => h.elim And.left And.left⟩
  
  obtain ⟨emit2D, hEmit_def⟩ : ∃ x : Finset (Fin K'.n) → List (Finset (Fin V.n)),
      x = (fun τ =>
        let τ_A := (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∈ X₀))
        let τ_B := (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∉ X₀))
        match τ_A, τ_B with
        | [x₀, x₁, x₂], [] =>
            [{Φ_a x₀, Φ_a x₁, Φ_a x₂}]
        | [], [b₀, b₁, b₂] =>
            [{Φ_a b₀, Φ_a b₁, Φ_a b₂}]
        | [x], [b₀, b₁] =>
            if x < a then
              [{Φ_a x, Φ_a b₀, Φ_a b₁}]
            else
              [{Φ_a b₀, Φ_a b₁, mk {x, b₁}},
               {Φ_a b₀, mk {x, b₀}, mk {x, b₁}},
               {Φ_a x, mk {x, b₀}, mk {x, b₁}}]
        | [x₀, x₁], [b₀] =>
            if x₁ < a then
              [{Φ_a x₀, Φ_a x₁, Φ_a b₀}]
            else if x₀ < a then
              [{Φ_a x₀, Φ_a x₁, mk {x₁, b₀}},
               {Φ_a x₀, Φ_a b₀, mk {x₁, b₀}}]
            else
              [{Φ_a x₀, Φ_a x₁, mk {x₁, b₀}},
               {Φ_a x₀, mk {x₀, b₀}, mk {x₁, b₀}},
               {Φ_a b₀, mk {x₀, b₀}, mk {x₁, b₀}}]
        | _, _ => []) := ⟨_, rfl⟩
  have hOrientTet : ∀ (pos : Fin V.n → R3) (q : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
      tetFinset (truncNhdOrientTet pos q) = tetFinset q := by
    intro pos q
    dsimp only [truncNhdOrientTet]
    split_ifs with h
    · rfl
    · ext u
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)),
             fun h => by rcases h with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))⟩
  have hHit1 : ∀ {u₀ u₁ u₂ : Fin V.n}, u₀ ≠ v → u₁ ≠ v → u₂ ≠ v →
      decide (v ∈ tetFinset (v, u₀, u₁, u₂)) = true ∧
      tetFinset (v, u₀, u₁, u₂) \ {v} = {u₀, u₁, u₂} := by
    intro u₀ u₁ u₂ h0 h1 h2
    refine ⟨decide_eq_true (by simp [tetFinset]), ?_⟩
    ext z
    simp only [tetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hzv⟩
      · exact absurd rfl hzv
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), h0⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h1⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h2⟩
  have hHit2 : ∀ {u₀ u₁ u₂ : Fin V.n}, u₀ ≠ v → u₁ ≠ v → u₂ ≠ v →
      decide (v ∈ tetFinset (u₀, v, u₁, u₂)) = true ∧
      tetFinset (u₀, v, u₁, u₂) \ {v} = {u₀, u₁, u₂} := by
    intro u₀ u₁ u₂ h0 h1 h2
    refine ⟨decide_eq_true (by simp [tetFinset]), ?_⟩
    ext z
    simp only [tetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hzv⟩
      · exact Or.inl rfl
      · exact absurd rfl hzv
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h0⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h1⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h2⟩
  have hHit3 : ∀ {u₀ u₁ u₂ : Fin V.n}, u₀ ≠ v → u₁ ≠ v → u₂ ≠ v →
      decide (v ∈ tetFinset (u₀, u₁, v, u₂)) = true ∧
      tetFinset (u₀, u₁, v, u₂) \ {v} = {u₀, u₁, u₂} := by
    intro u₀ u₁ u₂ h0 h1 h2
    refine ⟨decide_eq_true (by simp [tetFinset]), ?_⟩
    ext z
    simp only [tetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hzv⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hzv
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h0⟩
      · exact ⟨Or.inr (Or.inl rfl), h1⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h2⟩
  have hHit4 : ∀ {u₀ u₁ u₂ : Fin V.n}, u₀ ≠ v → u₁ ≠ v → u₂ ≠ v →
      decide (v ∈ tetFinset (u₀, u₁, u₂, v)) = true ∧
      tetFinset (u₀, u₁, u₂, v) \ {v} = {u₀, u₁, u₂} := by
    intro u₀ u₁ u₂ h0 h1 h2
    refine ⟨decide_eq_true (by simp [tetFinset]), ?_⟩
    ext z
    simp only [tetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hzv⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hzv
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h0⟩
      · exact ⟨Or.inr (Or.inl rfl), h1⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2⟩
  have hMiss : ∀ {u₀ u₁ u₂ u₃ : Fin V.n}, u₀ ≠ v → u₁ ≠ v → u₂ ≠ v → u₃ ≠ v →
      decide (v ∈ tetFinset (u₀, u₁, u₂, u₃)) = false := by
    intro u₀ u₁ u₂ u₃ h0 h1 h2 h3
    refine decide_eq_false ?_
    simp [tetFinset, h0.symm, h1.symm, h2.symm, h3.symm]
  have hFlat : lkTris = lkTris₀.flatMap emit2D := by
    have hFilterMapFlat : ∀ {α β γ : Type} (l : List α) (p : α → Bool) (g : α → β) (h : β → List γ),
        ((l.filter p).map g).flatMap h = l.flatMap (fun x => if p x then h (g x) else []) := by
      intro α β γ l p g h
      induction l with
      | nil => rfl
      | cons x xs ih =>
        cases hp : p x <;> simp [List.filter, hp, ih]
    let emitTet : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n →
        List (Fin V.n × Fin V.n × Fin V.n × Fin V.n) := truncNhdTetEmit m K' f'
    have hVtets : V.tets = K'.tets.flatMap emitTet := rfl
    dsimp only [lkTris]
    rw [hVtets, List.filter_flatMap, List.map_flatMap, hLK₀_def, hFilterMapFlat]
    refine List.flatMap_congr (fun t ht => ?_)
    let L_A := (List.finRange K'.n).filter (fun w => decide (w ∈ tetFinset t ∧ w ∈ X₀))
    let L_B := (List.finRange K'.n).filter (fun w => decide (w ∈ tetFinset t ∧ w ∉ X₀))
    let raw : List (Fin V.n × Fin V.n × Fin V.n × Fin V.n) :=
      match L_A, L_B with
      | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
      | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
      | [a₀, a₁, a₂], [b₀] =>
          [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
           (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
           (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
      | [a₀, a₁], [b₀, b₁] =>
          [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
           (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
           (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
      | _, _ => []
    have hTetEmitRaw : emitTet t = raw.map (truncNhdOrientTet V.pos) := by
      change truncNhdTetEmit m K' f' t = raw.map (truncNhdOrientTet (truncNhdPos m K' f'))
      dsimp only [truncNhdTetEmit, raw, L_A, L_B]
      rw [← hX₀_def, ← hmk_def]
      rfl
    rw [hTetEmitRaw]
    have hRawEq : ((raw.map (truncNhdOrientTet V.pos)).filter
          (fun q => decide (v ∈ tetFinset q))).map (fun q => tetFinset q \ {v}) =
        (raw.filter (fun q => decide (v ∈ tetFinset q))).map (fun q => tetFinset q \ {v}) := by
      rw [List.filter_map, List.map_map]
      have hFlt : raw.filter ((fun q => decide (v ∈ tetFinset q)) ∘ truncNhdOrientTet V.pos) =
          raw.filter (fun q => decide (v ∈ tetFinset q)) :=
        List.filter_congr (fun q _ => by simp only [Function.comp_apply, hOrientTet])
      rw [hFlt]
      exact List.map_congr_left (fun q _ => by simp only [Function.comp_apply, hOrientTet])
    rw [hRawEq]
    by_cases hat : a ∈ tetFinset t
    · rw [if_pos (decide_eq_true hat)]
      let τ := tetFinset t \ {a}
      have hτMem : τ ∈ lkTris₀ := by
        rw [hLK₀_def]
        exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hat⟩, rfl⟩
      obtain ⟨hτCard3, haNotτ, _⟩ := hTri₀Props hτMem
      have hInsτ : insert a τ = tetFinset t := Finset.insert_sdiff_self_of_mem hat
      let τ_A := (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∈ X₀))
      let τ_B := (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∉ X₀))
      have hTA : (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∈ X₀)) = τ_A := rfl
      have hTB : (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∉ X₀)) = τ_B := rfl
      obtain ⟨hpA, hpB, hLenSum, hMemAB⟩ := hPartAB τ
      rw [hτCard3] at hLenSum
      change τ_A.Pairwise (· < ·) at hpA
      change τ_B.Pairwise (· < ·) at hpB
      change τ_A.length + τ_B.length = 3 at hLenSum
      change ∀ w, w ∈ τ ↔ w ∈ τ_A ∨ w ∈ τ_B at hMemAB
      have hLBEq : L_B = τ_B := by
        refine List.filter_congr (fun w _ => ?_)
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, τ, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hwt, hwNotX⟩
          exact ⟨⟨hwt, fun hwa => hwNotX (hwa ▸ haX₀)⟩, hwNotX⟩
        · rintro ⟨⟨hwt, _⟩, hwNotX⟩
          exact ⟨hwt, hwNotX⟩
      have hpLA : L_A.Pairwise (· < ·) := (List.pairwise_lt_finRange K'.n).filter _
      have hMemLA : ∀ w, w ∈ L_A ↔ w = a ∨ w ∈ τ_A := by
        intro w
        simp only [L_A, τ_A, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          ← hInsτ, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hwτ, hwX⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hwτ, hwX⟩
        · rintro (rfl | ⟨hwτ, hwX⟩)
          · exact ⟨Or.inl rfl, haX₀⟩
          · exact ⟨Or.inr hwτ, hwX⟩
      have hPhiX : ∀ {w : Fin K'.n}, w ∈ X₀ → mk {w} = Φ_a w := by
        intro w hw; rw [hΦ_def]; dsimp only; rw [if_pos hw]
      have hPhiB : ∀ {w : Fin K'.n}, w ∉ X₀ → mk {a, w} = Φ_a w := by
        intro w hw; rw [hΦ_def]; dsimp only; rw [if_neg hw]
      have hCasesLen : (τ_A.length = 3 ∧ τ_B.length = 0) ∨
          (τ_A.length = 0 ∧ τ_B.length = 3) ∨
          (τ_A.length = 1 ∧ τ_B.length = 2) ∨
          (τ_A.length = 2 ∧ τ_B.length = 1) := by omega
      rcases hCasesLen with ⟨hA3, hB0⟩ | ⟨hA0, hB3⟩ | ⟨hA1, hB2⟩ | ⟨hA2, hB1⟩
      · obtain ⟨x₀, x₁, x₂, hx01, hx12, hτAEq⟩ := hLen3 hA3 hpA
        have hτBEq : τ_B = [] := List.length_eq_zero_iff.mp hB0
        have hx₀ : x₀ ∈ τ ∧ x₀ ∈ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ List.mem_cons_self : x₀ ∈ τ_A)).2
        have hx₁ : x₁ ∈ τ ∧ x₁ ∈ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ by simp : x₁ ∈ τ_A)).2
        have hx₂ : x₂ ∈ τ ∧ x₂ ∈ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ by simp : x₂ ∈ τ_A)).2
        have ha0 : a ≠ x₀ := fun h => haNotτ (h ▸ hx₀.1)
        have ha1 : a ≠ x₁ := fun h => haNotτ (h ▸ hx₁.1)
        have ha2 : a ≠ x₂ := fun h => haNotτ (h ▸ hx₂.1)
        have hv0 : Φ_a x₀ ≠ v := hPhiNeV ⟨τ, hτMem, hx₀.1⟩
        have hv1 : Φ_a x₁ ≠ v := hPhiNeV ⟨τ, hτMem, hx₁.1⟩
        have hv2 : Φ_a x₂ ≠ v := hPhiNeV ⟨τ, hτMem, hx₂.1⟩
        have hEmitEq : emit2D τ = [{Φ_a x₀, Φ_a x₁, Φ_a x₂}] := by
          rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]
        rw [hEmitEq]
        by_cases hc0 : a < x₀
        · have hLAEq : L_A = [a, x₀, x₁, x₂] := by
            refine hSortedEq hpLA (hPairwise4 hc0 hx01 hx12) (fun w => ?_)
            rw [hMemLA, hτAEq]; simp
          dsimp only [raw]; rw [hLAEq, hLBEq, hτBEq]; dsimp only
          rw [← hvMk, hPhiX hx₀.2, hPhiX hx₁.2, hPhiX hx₂.2]
          obtain ⟨hd, hs⟩ := hHit1 hv0 hv1 hv2
          simp [hd, hs]
        · have hx0a : x₀ < a := lt_of_le_of_ne (not_lt.mp hc0) ha0.symm
          by_cases hc1 : a < x₁
          · have hLAEq : L_A = [x₀, a, x₁, x₂] := by
              refine hSortedEq hpLA (hPairwise4 hx0a hc1 hx12) (fun w => ?_)
              rw [hMemLA, hτAEq]
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
                     fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩
            dsimp only [raw]; rw [hLAEq, hLBEq, hτBEq]; dsimp only
            rw [← hvMk, hPhiX hx₀.2, hPhiX hx₁.2, hPhiX hx₂.2]
            obtain ⟨hd, hs⟩ := hHit2 hv0 hv1 hv2
            simp [hd, hs]
          · have hx1a : x₁ < a := lt_of_le_of_ne (not_lt.mp hc1) ha1.symm
            by_cases hc2 : a < x₂
            · have hLAEq : L_A = [x₀, x₁, a, x₂] := by
                refine hSortedEq hpLA (hPairwise4 hx01 hx1a hc2) (fun w => ?_)
                rw [hMemLA, hτAEq]
                simp only [List.mem_cons, List.not_mem_nil, or_false]
                exact ⟨fun h => by rcases h with h | h | h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)),
                       fun h => by rcases h with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h))⟩
              dsimp only [raw]; rw [hLAEq, hLBEq, hτBEq]; dsimp only
              rw [← hvMk, hPhiX hx₀.2, hPhiX hx₁.2, hPhiX hx₂.2]
              obtain ⟨hd, hs⟩ := hHit3 hv0 hv1 hv2
              simp [hd, hs]
            · have hx2a : x₂ < a := lt_of_le_of_ne (not_lt.mp hc2) ha2.symm
              have hLAEq : L_A = [x₀, x₁, x₂, a] := by
                refine hSortedEq hpLA (hPairwise4 hx01 hx12 hx2a) (fun w => ?_)
                rw [hMemLA, hτAEq]
                simp only [List.mem_cons, List.not_mem_nil, or_false]
                exact ⟨fun h => by rcases h with h | h | h | h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)),
                       fun h => by rcases h with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h⟩
              dsimp only [raw]; rw [hLAEq, hLBEq, hτBEq]; dsimp only
              rw [← hvMk, hPhiX hx₀.2, hPhiX hx₁.2, hPhiX hx₂.2]
              obtain ⟨hd, hs⟩ := hHit4 hv0 hv1 hv2
              simp [hd, hs]
      · have hτAEq : τ_A = [] := List.length_eq_zero_iff.mp hA0
        obtain ⟨b₀, b₁, b₂, _, _, hτBEq⟩ := hLen3 hB3 hpB
        have hb₀ : b₀ ∈ τ ∧ b₀ ∉ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ List.mem_cons_self : b₀ ∈ τ_B)).2
        have hb₁ : b₁ ∈ τ ∧ b₁ ∉ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ by simp : b₁ ∈ τ_B)).2
        have hb₂ : b₂ ∈ τ ∧ b₂ ∉ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ by simp : b₂ ∈ τ_B)).2
        have hLAEq : L_A = [a] := by
          refine hSortedEq hpLA (by simp) (fun w => ?_)
          rw [hMemLA, hτAEq]; simp
        have hEmitEq : emit2D τ = [{Φ_a b₀, Φ_a b₁, Φ_a b₂}] := by
          rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]
        rw [hEmitEq]
        dsimp only [raw]; rw [hLAEq, hLBEq, hτBEq]; dsimp only
        rw [← hvMk, hPhiB hb₀.2, hPhiB hb₁.2, hPhiB hb₂.2]
        obtain ⟨hd, hs⟩ := hHit1 (hPhiNeV ⟨τ, hτMem, hb₀.1⟩)
          (hPhiNeV ⟨τ, hτMem, hb₁.1⟩) (hPhiNeV ⟨τ, hτMem, hb₂.1⟩)
        simp [hd, hs]
      · obtain ⟨x, hτAEq⟩ := hLen1 hA1
        obtain ⟨b₀, b₁, _, hτBEq⟩ := hLen2 hB2 hpB
        have hx : x ∈ τ ∧ x ∈ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ List.mem_cons_self : x ∈ τ_A)).2
        have hb₀ : b₀ ∈ τ ∧ b₀ ∉ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ List.mem_cons_self : b₀ ∈ τ_B)).2
        have hb₁ : b₁ ∈ τ ∧ b₁ ∉ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ by simp : b₁ ∈ τ_B)).2
        have hxa : x ≠ a := fun h => haNotτ (h ▸ hx.1)
        have hxt : x ∈ tetFinset t := hInsτ ▸ Finset.mem_insert_of_mem hx.1
        have hb₀t : b₀ ∈ tetFinset t := hInsτ ▸ Finset.mem_insert_of_mem hb₀.1
        have hb₁t : b₁ ∈ tetFinset t := hInsτ ▸ Finset.mem_insert_of_mem hb₁.1
        have hvx : Φ_a x ≠ v := hPhiNeV ⟨τ, hτMem, hx.1⟩
        have hvb₀ : Φ_a b₀ ≠ v := hPhiNeV ⟨τ, hτMem, hb₀.1⟩
        have hvb₁ : Φ_a b₁ ≠ v := hPhiNeV ⟨τ, hτMem, hb₁.1⟩
        have hvm₀ : mk {x, b₀} ≠ v := by
          refine hNeV_of_nonempty ?_
          rw [(hPsi1_cross hx.2 hb₀.2 hxa ⟨t, ht, hxt, hb₀t⟩).1]
          exact Finset.insert_nonempty x {b₀}
        have hvm₁ : mk {x, b₁} ≠ v := by
          refine hNeV_of_nonempty ?_
          rw [(hPsi1_cross hx.2 hb₁.2 hxa ⟨t, ht, hxt, hb₁t⟩).1]
          exact Finset.insert_nonempty x {b₁}
        by_cases hlt : x < a
        · have hLAEq : L_A = [x, a] := by
            refine hSortedEq hpLA (by simp [hlt]) (fun w => ?_)
            rw [hMemLA, hτAEq]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact or_comm
          have hEmitEq : emit2D τ = [{Φ_a x, Φ_a b₀, Φ_a b₁}] := by
            rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]; dsimp only; rw [if_pos hlt]
          rw [hEmitEq]
          dsimp only [raw]; rw [hLAEq, hLBEq, hτBEq]; dsimp only
          rw [← hvMk, hPhiX hx.2, hPhiB hb₀.2, hPhiB hb₁.2]
          have hm1 := hMiss hvx hvm₀ hvm₁ hvb₁
          have hm2 := hMiss hvx hvm₀ hvb₀ hvb₁
          obtain ⟨hd3, hs3⟩ := hHit2 hvx hvb₀ hvb₁
          simp [hm1, hm2, hd3, hs3]
        · have hax : a < x := lt_of_le_of_ne (not_lt.mp hlt) hxa.symm
          have hLAEq : L_A = [a, x] := by
            refine hSortedEq hpLA (by simp [hax]) (fun w => ?_)
            rw [hMemLA, hτAEq]; simp
          have hEmitEq : emit2D τ =
              [{Φ_a b₀, Φ_a b₁, mk {x, b₁}},
               {Φ_a b₀, mk {x, b₀}, mk {x, b₁}},
               {Φ_a x, mk {x, b₀}, mk {x, b₁}}] := by
            rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]; dsimp only; rw [if_neg hlt]
          rw [hEmitEq]
          dsimp only [raw]; rw [hLAEq, hLBEq, hτBEq]; dsimp only
          rw [← hvMk, hPhiX hx.2, hPhiB hb₀.2, hPhiB hb₁.2]
          obtain ⟨hd1, hs1⟩ := hHit1 hvb₀ hvb₁ hvm₁
          obtain ⟨hd2, hs2⟩ := hHit1 hvb₀ hvm₀ hvm₁
          obtain ⟨hd3, hs3⟩ := hHit1 hvx hvm₀ hvm₁
          simp [hd1, hs1, hd2, hs2, hd3, hs3]
      · obtain ⟨x₀, x₁, hx01, hτAEq⟩ := hLen2 hA2 hpA
        obtain ⟨b₀, hτBEq⟩ := hLen1 hB1
        have hx₀ : x₀ ∈ τ ∧ x₀ ∈ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ List.mem_cons_self : x₀ ∈ τ_A)).2
        have hx₁ : x₁ ∈ τ ∧ x₁ ∈ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ by simp : x₁ ∈ τ_A)).2
        have hb₀ : b₀ ∈ τ ∧ b₀ ∉ X₀ :=
          of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ List.mem_cons_self : b₀ ∈ τ_B)).2
        have hx₀a : x₀ ≠ a := fun h => haNotτ (h ▸ hx₀.1)
        have hx₁a : x₁ ≠ a := fun h => haNotτ (h ▸ hx₁.1)
        have hx₀t : x₀ ∈ tetFinset t := hInsτ ▸ Finset.mem_insert_of_mem hx₀.1
        have hx₁t : x₁ ∈ tetFinset t := hInsτ ▸ Finset.mem_insert_of_mem hx₁.1
        have hb₀t : b₀ ∈ tetFinset t := hInsτ ▸ Finset.mem_insert_of_mem hb₀.1
        have hvx₀ : Φ_a x₀ ≠ v := hPhiNeV ⟨τ, hτMem, hx₀.1⟩
        have hvx₁ : Φ_a x₁ ≠ v := hPhiNeV ⟨τ, hτMem, hx₁.1⟩
        have hvb₀ : Φ_a b₀ ≠ v := hPhiNeV ⟨τ, hτMem, hb₀.1⟩
        have hvm₀ : mk {x₀, b₀} ≠ v := by
          refine hNeV_of_nonempty ?_
          rw [(hPsi1_cross hx₀.2 hb₀.2 hx₀a ⟨t, ht, hx₀t, hb₀t⟩).1]
          exact Finset.insert_nonempty x₀ {b₀}
        have hvm₁ : mk {x₁, b₀} ≠ v := by
          refine hNeV_of_nonempty ?_
          rw [(hPsi1_cross hx₁.2 hb₀.2 hx₁a ⟨t, ht, hx₁t, hb₀t⟩).1]
          exact Finset.insert_nonempty x₁ {b₀}
        by_cases hlt1 : x₁ < a
        · have hLAEq : L_A = [x₀, x₁, a] := by
            refine hSortedEq hpLA (hPairwise3 hx01 hlt1) (fun w => ?_)
            rw [hMemLA, hτAEq]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
                   fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩
          have hEmitEq : emit2D τ = [{Φ_a x₀, Φ_a x₁, Φ_a b₀}] := by
            rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]; dsimp only; rw [if_pos hlt1]
          rw [hEmitEq]
          dsimp only [raw]; rw [hLAEq, hLBEq, hτBEq]; dsimp only
          rw [← hvMk, hPhiX hx₀.2, hPhiX hx₁.2, hPhiB hb₀.2]
          obtain ⟨hd1, hs1⟩ := hHit3 hvx₀ hvx₁ hvb₀
          have hm2 := hMiss hvx₀ hvx₁ hvm₁ hvb₀
          have hm3 := hMiss hvx₀ hvm₀ hvm₁ hvb₀
          simp [hd1, hs1, hm2, hm3]
        · have hax₁ : a < x₁ := lt_of_le_of_ne (not_lt.mp hlt1) hx₁a.symm
          by_cases hlt0 : x₀ < a
          · have hLAEq : L_A = [x₀, a, x₁] := by
              refine hSortedEq hpLA (hPairwise3 hlt0 hax₁) (fun w => ?_)
              rw [hMemLA, hτAEq]
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
                     fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩
            have hEmitEq : emit2D τ =
                [{Φ_a x₀, Φ_a x₁, mk {x₁, b₀}},
                 {Φ_a x₀, Φ_a b₀, mk {x₁, b₀}}] := by
              rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]; dsimp only
              rw [if_neg hlt1, if_pos hlt0]
            rw [hEmitEq]
            dsimp only [raw]; rw [hLAEq, hLBEq, hτBEq]; dsimp only
            rw [← hvMk, hPhiX hx₀.2, hPhiX hx₁.2, hPhiB hb₀.2]
            obtain ⟨hd1, hs1⟩ := hHit2 hvx₀ hvx₁ hvm₁
            obtain ⟨hd2, hs2⟩ := hHit2 hvx₀ hvb₀ hvm₁
            have hm3 := hMiss hvx₀ hvm₀ hvb₀ hvm₁
            simp [hd1, hs1, hd2, hs2, hm3]
          · have hax₀ : a < x₀ := lt_of_le_of_ne (not_lt.mp hlt0) hx₀a.symm
            have hLAEq : L_A = [a, x₀, x₁] := by
              refine hSortedEq hpLA (hPairwise3 hax₀ hx01) (fun w => ?_)
              rw [hMemLA, hτAEq]; simp
            have hEmitEq : emit2D τ =
                [{Φ_a x₀, Φ_a x₁, mk {x₁, b₀}},
                 {Φ_a x₀, mk {x₀, b₀}, mk {x₁, b₀}},
                 {Φ_a b₀, mk {x₀, b₀}, mk {x₁, b₀}}] := by
              rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]; dsimp only
              rw [if_neg hlt1, if_neg hlt0]
            rw [hEmitEq]
            dsimp only [raw]; rw [hLAEq, hLBEq, hτBEq]; dsimp only
            rw [← hvMk, hPhiX hx₀.2, hPhiX hx₁.2, hPhiB hb₀.2]
            obtain ⟨hd1, hs1⟩ := hHit1 hvx₀ hvx₁ hvm₁
            obtain ⟨hd2, hs2⟩ := hHit1 hvx₀ hvm₀ hvm₁
            obtain ⟨hd3, hs3⟩ := hHit1 hvb₀ hvm₀ hvm₁
            simp [hd1, hs1, hd2, hs2, hd3, hs3]
    · rw [if_neg (by simpa using hat)]
      have hNil : raw.filter (fun q => decide (v ∈ tetFinset q)) = [] := by
        rw [List.filter_eq_nil_iff]
        have hSingNe : ∀ {x : Fin K'.n}, x ∈ L_A → mk {x} ≠ v := by
          intro x hx hEq
          have hxP : x ∈ tetFinset t ∧ x ∈ X₀ := of_decide_eq_true (List.mem_filter.mp hx).2
          have hSuppEq := congrArg vSupp hEq
          rw [hSuppMk (hMemVF_sing hxP.2), haSupp] at hSuppEq
          exact hat (Finset.singleton_inj.mp hSuppEq ▸ hxP.1)
        have hPairNe : ∀ {x b : Fin K'.n}, x ∈ L_A → b ∈ L_B → mk {x, b} ≠ v := by
          intro x b hx hb hEq
          have hxP : x ∈ tetFinset t ∧ x ∈ X₀ := of_decide_eq_true (List.mem_filter.mp hx).2
          have hbP : b ∈ tetFinset t ∧ b ∉ X₀ := of_decide_eq_true (List.mem_filter.mp hb).2
          have hxb : x ≠ b := fun h => hbP.2 (h ▸ hxP.2)
          have hCardEq := congrArg (fun u => (vSupp u).card) hEq
          rw [hSuppMk (hMemVF_pair hxP.2 hbP.2 ⟨t, ht, hxP.1, hbP.1⟩),
            Finset.card_pair hxb, hvCard'] at hCardEq
          omega
        dsimp only [raw]
        generalize hLA : L_A = la
        generalize hLB : L_B = lb
        match la, lb with
        | [a₀, a₁, a₂, a₃], [] =>
          intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          rw [hMiss (hSingNe (hLA ▸ by simp)) (hSingNe (hLA ▸ by simp))
            (hSingNe (hLA ▸ by simp)) (hSingNe (hLA ▸ by simp))]
          decide
        | [a₀], [b₀, b₁, b₂] =>
          intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          rw [hMiss (hSingNe (hLA ▸ by simp))
            (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))
            (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))
            (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))]
          decide
        | [a₀, a₁, a₂], [b₀] =>
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · rw [hMiss (hSingNe (hLA ▸ by simp)) (hSingNe (hLA ▸ by simp))
              (hSingNe (hLA ▸ by simp)) (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))]
            decide
          · rw [hMiss (hSingNe (hLA ▸ by simp)) (hSingNe (hLA ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))]
            decide
          · rw [hMiss (hSingNe (hLA ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))]
            decide
        | [a₀, a₁], [b₀, b₁] =>
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · rw [hMiss (hSingNe (hLA ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))]
            decide
          · rw [hMiss (hSingNe (hLA ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))]
            decide
          · rw [hMiss (hSingNe (hLA ▸ by simp)) (hSingNe (hLA ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))
              (hPairNe (hLA ▸ by simp) (hLB ▸ by simp))]
            decide
        | [], _ => intro q hq; cases hq
        | [_], [] => intro q hq; cases hq
        | [_], [_] => intro q hq; cases hq
        | [_], [_, _] => intro q hq; cases hq
        | [_], _ :: _ :: _ :: _ :: _ => intro q hq; cases hq
        | [_, _], [] => intro q hq; cases hq
        | [_, _], [_] => intro q hq; cases hq
        | [_, _], _ :: _ :: _ :: _ => intro q hq; cases hq
        | [_, _, _], [] => intro q hq; cases hq
        | [_, _, _], _ :: _ :: _ => intro q hq; cases hq
        | [_, _, _, _], _ :: _ => intro q hq; cases hq
        | _ :: _ :: _ :: _ :: _ :: _, _ => intro q hq; cases hq
      rw [hNil]; rfl
  
  obtain ⟨S_sub, hSsub_def⟩ : ∃ x : Finset (Fin K'.n) → Finset (Finset (Fin K'.n)),
      x = (fun τ => E_sub.filter (fun e => e ⊆ τ)) := ⟨_, rfl⟩
  obtain ⟨edgeFib, hEdgeFib_def⟩ : ∃ x : Finset (Fin K'.n) → Finset (Finset (Fin V.n)),
      x = (fun e => if e ∈ E_sub then
          (e.image Φ_a).image (fun u => ({u, mk e} : Finset (Fin V.n)))
        else {e.image Φ_a}) := ⟨_, rfl⟩
  obtain ⟨perimOf, hPerim_def⟩ : ∃ x : Finset (Fin K'.n) → Finset (Finset (Fin V.n)),
      x = (fun τ => (lkEdgesSet₀.filter (fun e => e ⊆ τ)).biUnion edgeFib) := ⟨_, rfl⟩
  have hPsiPair : ∀ (u₁ u₂ : Fin V.n), ψ ({u₁, u₂} : Finset (Fin V.n)) = ψ₁ u₁ ∪ ψ₁ u₂ := by
    intro u₁ u₂
    rw [hψ_def]; dsimp only
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
  have hEdgeFibProps : ∀ {e : Finset (Fin K'.n)}, e ∈ lkEdgesSet₀ →
      (edgeFib e).Nonempty ∧
      (edgeFib e).card = (if e ∈ E_sub then 2 else 1) ∧
      (∀ c ∈ edgeFib e, c.card = 2 ∧ v ∉ c ∧ ψ c = e) := by
    intro e heLk
    have heLk' := heLk
    rw [hLE₀_def] at heLk'
    obtain ⟨he2, τ, hτ, heτ⟩ := (Finset.mem_filter.mp heLk').2
    rcases Finset.card_eq_two.mp he2 with ⟨p, q, hpq, rfl⟩
    have hp : ∃ τ' ∈ lkTris₀, p ∈ τ' := ⟨τ, hτ, heτ (Finset.mem_insert_self p {q})⟩
    have hq : ∃ τ' ∈ lkTris₀, q ∈ τ' :=
      ⟨τ, hτ, heτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))⟩
    have hPhiPQ : Φ_a p ≠ Φ_a q := fun h => hpq (hPhiInjOn hp hq h)
    have hImgPQ : ({p, q} : Finset (Fin K'.n)).image Φ_a = {Φ_a p, Φ_a q} := by
      rw [Finset.image_insert, Finset.image_singleton]
    by_cases heS : ({p, q} : Finset (Fin K'.n)) ∈ E_sub
    · obtain ⟨hPsiM, hmCard2⟩ := hPsi1_sub heS
      have hpm : Φ_a p ≠ mk {p, q} := hPhiNeCross hp (by rw [hPsiM]; exact hmCard2)
      have hqm : Φ_a q ≠ mk {p, q} := hPhiNeCross hq (by rw [hPsiM]; exact hmCard2)
      have hFibEq : edgeFib {p, q} = {{Φ_a p, mk {p, q}}, {Φ_a q, mk {p, q}}} := by
        rw [hEdgeFib_def]; dsimp only
        rw [if_pos heS, hImgPQ, Finset.image_insert, Finset.image_singleton]
      have hPairNe : ({Φ_a p, mk {p, q}} : Finset (Fin V.n)) ≠ {Φ_a q, mk {p, q}} := by
        intro hEq
        have hmem : Φ_a p ∈ ({Φ_a q, mk {p, q}} : Finset (Fin V.n)) := by
          rw [← hEq]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hPhiPQ h1
        · exact hpm h2
      rw [hFibEq, if_pos heS]
      refine ⟨Finset.insert_nonempty _ _, Finset.card_pair hPairNe, ?_⟩
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      have hvm : mk {p, q} ≠ v := hNeV_of_nonempty (by rw [hPsiM]; exact Finset.insert_nonempty p {q})
      rcases hc with rfl | rfl
      · refine ⟨Finset.card_pair hpm, ?_, ?_⟩
        · simp [Finset.mem_insert, Finset.mem_singleton, (hPhiNeV hp).symm, hvm.symm]
        · rw [hPsiPair, hPsi1_phi hp, hPsiM]
          ext z; simp
      · refine ⟨Finset.card_pair hqm, ?_, ?_⟩
        · simp [Finset.mem_insert, Finset.mem_singleton, (hPhiNeV hq).symm, hvm.symm]
        · rw [hPsiPair, hPsi1_phi hq, hPsiM]
          ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with h | h | h; exact Or.inr h; exact Or.inl h; exact Or.inr h,
                 fun h => Or.inr h⟩
    · have hFibEq : edgeFib {p, q} = {{Φ_a p, Φ_a q}} := by
        rw [hEdgeFib_def]; dsimp only
        rw [if_neg heS, hImgPQ]
      rw [hFibEq, if_neg heS]
      refine ⟨Finset.singleton_nonempty _, Finset.card_singleton _, ?_⟩
      intro c hc
      rw [Finset.mem_singleton] at hc
      subst hc
      refine ⟨Finset.card_pair hPhiPQ, ?_, ?_⟩
      · simp [Finset.mem_insert, Finset.mem_singleton, (hPhiNeV hp).symm, (hPhiNeV hq).symm]
      · rw [hPsiPair, hPsi1_phi hp, hPsi1_phi hq]
        ext z; simp
  have hTriEdgesEq : ∀ {τ : Finset (Fin K'.n)} {w₀ w₁ w₂ : Fin K'.n},
      τ ∈ lkTris₀ → List.Nodup [w₀, w₁, w₂] → τ = {w₀, w₁, w₂} →
      lkEdgesSet₀.filter (fun e => e ⊆ τ) = {{w₀, w₁}, {w₀, w₂}, {w₁, w₂}} := by
    intro τ w₀ w₁ w₂ hτ hnd hτEq
    rw [hNodup3] at hnd
    rcases hnd with ⟨h01, h02, h12⟩
    ext e
    rw [hLE₀_def]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨he2, _⟩, heSub⟩
      rw [hτEq] at heSub
      exact (hCardTwoSub he2).mp heSub
    · rintro (rfl | rfl | rfl)
      · have hsub : ({w₀, w₁} : Finset (Fin K'.n)) ⊆ τ := by
          rw [hτEq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        exact ⟨⟨Finset.card_pair h01, τ, hτ, hsub⟩, hsub⟩
      · have hsub : ({w₀, w₂} : Finset (Fin K'.n)) ⊆ τ := by
          rw [hτEq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        exact ⟨⟨Finset.card_pair h02, τ, hτ, hsub⟩, hsub⟩
      · have hsub : ({w₁, w₂} : Finset (Fin K'.n)) ⊆ τ := by
          rw [hτEq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        exact ⟨⟨Finset.card_pair h12, τ, hτ, hsub⟩, hsub⟩
  have hNotSubXX : ∀ {x₀ x₁ : Fin K'.n}, x₀ ∈ X₀ → x₁ ∈ X₀ →
      ({x₀, x₁} : Finset (Fin K'.n)) ∉ E_sub := by
    intro x₀ x₁ hx₀ hx₁ hmem
    rw [hEsub_def] at hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨x, _, b, hb, _, hEq⟩
    have hbMem : b ∈ ({x₀, x₁} : Finset (Fin K'.n)) := by
      rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbMem
    rcases hbMem with rfl | rfl
    · exact hb hx₀
    · exact hb hx₁
  have hNotSubBB : ∀ {b₀ b₁ : Fin K'.n}, b₀ ∉ X₀ → b₁ ∉ X₀ →
      ({b₀, b₁} : Finset (Fin K'.n)) ∉ E_sub := by
    intro b₀ b₁ hb₀ hb₁ hmem
    rw [hEsub_def] at hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨x, hx, b, _, _, hEq⟩
    have hxMem : x ∈ ({b₀, b₁} : Finset (Fin K'.n)) := by
      rw [hEq]; exact Finset.mem_insert_self x {b}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem
    rcases hxMem with rfl | rfl
    · exact hb₀ hx
    · exact hb₁ hx
  have hNotSubXB_lt : ∀ {x b : Fin K'.n}, x ∈ X₀ → b ∉ X₀ → x < a →
      ({x, b} : Finset (Fin K'.n)) ∉ E_sub := by
    intro x b hx hb hlt hmem
    rw [hEsub_def] at hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨x', hx', b', _, hax', hEq⟩
    have hxMem : x' ∈ ({x, b} : Finset (Fin K'.n)) := by
      rw [hEq]; exact Finset.mem_insert_self x' {b'}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem
    rcases hxMem with rfl | rfl
    · exact lt_asymm hlt hax'
    · exact hb hx'
  have hMemSubXB_gt : ∀ {τ : Finset (Fin K'.n)} {x b : Fin K'.n},
      τ ∈ lkTris₀ → x ∈ τ → b ∈ τ → x ∈ X₀ → b ∉ X₀ → a < x →
      ({x, b} : Finset (Fin K'.n)) ∈ E_sub := by
    intro τ x b hτ hxτ hbτ hxX hbX hax
    have hxb : x ≠ b := fun h => hbX (h ▸ hxX)
    have hSubτ : ({x, b} : Finset (Fin K'.n)) ⊆ τ := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hxτ, hbτ⟩
    rw [hEsub_def, Finset.mem_filter, hLE₀_def, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, Finset.card_pair hxb, τ, hτ, hSubτ⟩, x, hxX, b, hbX, hax, rfl⟩
  have hSsubSubLk : E_sub ⊆ lkEdgesSet₀ := by
    rw [hEsub_def]; exact Finset.filter_subset _ _
  have hEmitSpec : ∀ {τ : Finset (Fin K'.n)}, τ ∈ lkTris₀ →
      ∃ (hub : Fin V.n) (chords : Finset (Finset (Fin V.n))),
        (∀ σ ∈ emit2D τ, hub ∈ σ) ∧
        (∀ u : Fin V.n, (∃ σ ∈ emit2D τ, u ∈ σ) ↔
          u ∈ τ.image Φ_a ∪ (S_sub τ).image mk) ∧
        (emit2D τ).length = 1 + (S_sub τ).card ∧
        chords.card = (S_sub τ).card ∧
        (∀ c ∈ chords, c.card = 2 ∧ ψ c = τ) ∧
        (∀ c : Finset (Fin V.n), c.card = 2 →
          (c ∈ chords → ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 2) ∧
          (c ∈ perimOf τ → ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 1) ∧
          (c ∉ chords → c ∉ perimOf τ →
            ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 0)) := by
    intro τ hτ
    obtain ⟨hτCard3, haNotτ, _⟩ := hTri₀Props hτ
    let τ_A := (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∈ X₀))
    let τ_B := (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∉ X₀))
    have hTA : (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∈ X₀)) = τ_A := rfl
    have hTB : (List.finRange K'.n).filter (fun w => decide (w ∈ τ ∧ w ∉ X₀)) = τ_B := rfl
    obtain ⟨hpA, hpB, hLenSum, hMemAB⟩ := hPartAB τ
    rw [hτCard3] at hLenSum
    change τ_A.Pairwise (· < ·) at hpA
    change τ_B.Pairwise (· < ·) at hpB
    change τ_A.length + τ_B.length = 3 at hLenSum
    change ∀ w, w ∈ τ ↔ w ∈ τ_A ∨ w ∈ τ_B at hMemAB
    have hSsubFilter : S_sub τ = (lkEdgesSet₀.filter (fun e => e ⊆ τ)).filter (· ∈ E_sub) := by
      ext e
      rw [hSsub_def]; dsimp only
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨hSsubSubLk h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    have hFan0Case : ∀ {w₀ w₁ w₂ : Fin K'.n},
        List.Nodup [w₀, w₁, w₂] →
        τ = {w₀, w₁, w₂} →
        emit2D τ = [{Φ_a w₀, Φ_a w₁, Φ_a w₂}] →
        ({w₀, w₁} : Finset (Fin K'.n)) ∉ E_sub →
        ({w₀, w₂} : Finset (Fin K'.n)) ∉ E_sub →
        ({w₁, w₂} : Finset (Fin K'.n)) ∉ E_sub →
        ∃ (hub : Fin V.n) (chords : Finset (Finset (Fin V.n))),
          (∀ σ ∈ emit2D τ, hub ∈ σ) ∧
          (∀ u : Fin V.n, (∃ σ ∈ emit2D τ, u ∈ σ) ↔
            u ∈ τ.image Φ_a ∪ (S_sub τ).image mk) ∧
          (emit2D τ).length = 1 + (S_sub τ).card ∧
          chords.card = (S_sub τ).card ∧
          (∀ c ∈ chords, c.card = 2 ∧ ψ c = τ) ∧
          (∀ c : Finset (Fin V.n), c.card = 2 →
            (c ∈ chords → ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 2) ∧
            (c ∈ perimOf τ → ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 1) ∧
            (c ∉ chords → c ∉ perimOf τ →
              ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 0)) := by
      intro w₀ w₁ w₂ hndW hτEq hEm hne01 hne02 hne12
      have hTriE := hTriEdgesEq hτ hndW hτEq
      have hSsubEmpty : S_sub τ = ∅ := by
        rw [hSsubFilter, hTriE, Finset.filter_eq_empty_iff]
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hne01
        · exact hne02
        · exact hne12
      have hPerimEq : perimOf τ = {{Φ_a w₀, Φ_a w₁}, {Φ_a w₀, Φ_a w₂}, {Φ_a w₁, Φ_a w₂}} := by
        rw [hPerim_def]; dsimp only
        rw [hTriE, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
        rw [hEdgeFib_def]; dsimp only
        rw [if_neg hne01, if_neg hne02, if_neg hne12]
        simp only [Finset.image_insert, Finset.image_singleton]
        ext c
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have hw₀ : ∃ τ' ∈ lkTris₀, w₀ ∈ τ' := ⟨τ, hτ, hτEq ▸ by simp⟩
      have hw₁ : ∃ τ' ∈ lkTris₀, w₁ ∈ τ' := ⟨τ, hτ, hτEq ▸ by simp⟩
      have hw₂ : ∃ τ' ∈ lkTris₀, w₂ ∈ τ' := ⟨τ, hτ, hτEq ▸ by simp⟩
      rw [hNodup3] at hndW
      rcases hndW with ⟨h01, h02, h12⟩
      have hndU : List.Nodup [Φ_a w₀, Φ_a w₁, Φ_a w₂] := by
        rw [hNodup3]
        exact ⟨fun h => h01 (hPhiInjOn hw₀ hw₁ h), fun h => h02 (hPhiInjOn hw₀ hw₂ h),
          fun h => h12 (hPhiInjOn hw₁ hw₂ h)⟩
      obtain ⟨hHub, hVerts, hMult⟩ := hFan0 (Φ_a w₀) (Φ_a w₁) (Φ_a w₂) hndU
      refine ⟨Φ_a w₀, ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hEm]; exact hHub
      · intro u
        rw [hEm, hVerts u, hSsubEmpty, hτEq]
        simp [Finset.image_insert, Finset.image_singleton]
      · rw [hEm, hSsubEmpty]; simp
      · rw [hSsubEmpty]; simp
      · intro c hc; cases Finset.notMem_empty c hc
      · intro c hc2
        rw [hEm, hPerimEq]
        obtain ⟨hm1, hm0⟩ := hMult c hc2
        exact ⟨fun hc => False.elim (Finset.notMem_empty c hc), hm1, fun _ => hm0⟩
    have hFan2Case : ∀ {w₀ w₁ w₂ : Fin K'.n},
        List.Nodup [w₀, w₁, w₂] →
        τ = {w₀, w₁, w₂} →
        emit2D τ = [{Φ_a w₀, Φ_a w₁, mk {w₂, w₁}},
                    {Φ_a w₀, mk {w₂, w₀}, mk {w₂, w₁}},
                    {Φ_a w₂, mk {w₂, w₀}, mk {w₂, w₁}}] →
        ({w₀, w₁} : Finset (Fin K'.n)) ∉ E_sub →
        ({w₂, w₀} : Finset (Fin K'.n)) ∈ E_sub →
        ({w₂, w₁} : Finset (Fin K'.n)) ∈ E_sub →
        ∃ (hub : Fin V.n) (chords : Finset (Finset (Fin V.n))),
          (∀ σ ∈ emit2D τ, hub ∈ σ) ∧
          (∀ u : Fin V.n, (∃ σ ∈ emit2D τ, u ∈ σ) ↔
            u ∈ τ.image Φ_a ∪ (S_sub τ).image mk) ∧
          (emit2D τ).length = 1 + (S_sub τ).card ∧
          chords.card = (S_sub τ).card ∧
          (∀ c ∈ chords, c.card = 2 ∧ ψ c = τ) ∧
          (∀ c : Finset (Fin V.n), c.card = 2 →
            (c ∈ chords → ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 2) ∧
            (c ∈ perimOf τ → ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 1) ∧
            (c ∉ chords → c ∉ perimOf τ →
              ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 0)) := by
      intro w₀ w₁ w₂ hndW hτEq hEm hne01 hmem20 hmem21
      have hTriE := hTriEdgesEq hτ hndW hτEq
      have hm02 : ({w₀, w₂} : Finset (Fin K'.n)) ∈ E_sub := by
        rwa [Finset.pair_comm]
      have hm12 : ({w₁, w₂} : Finset (Fin K'.n)) ∈ E_sub := by
        rwa [Finset.pair_comm]
      have hSsubEq : S_sub τ = {{w₂, w₀}, {w₂, w₁}} := by
        rw [hSsubFilter, hTriE]
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, heS⟩
          · exact absurd heS hne01
          · exact Or.inl (Finset.pair_comm w₀ w₂)
          · exact Or.inr (Finset.pair_comm w₁ w₂)
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl (Finset.pair_comm w₂ w₀)), hmem20⟩
          · exact ⟨Or.inr (Or.inr (Finset.pair_comm w₂ w₁)), hmem21⟩
      rw [hNodup3] at hndW
      rcases hndW with ⟨h01, h02, h12⟩
      have hEdgesNe : ({w₂, w₀} : Finset (Fin K'.n)) ≠ {w₂, w₁} := by
        intro hEq
        have hmem : w₀ ∈ ({w₂, w₁} : Finset (Fin K'.n)) := by
          rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w₀)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact h02 rfl
        · exact h01 rfl
      have hSsubCard : (S_sub τ).card = 2 := by
        rw [hSsubEq]; exact Finset.card_pair hEdgesNe
      let u₀ := Φ_a w₀; let u₁ := Φ_a w₁; let u₂ := Φ_a w₂
      let m₀ := mk {w₂, w₀}; let m₁ := mk {w₂, w₁}
      have hw₀ : ∃ τ' ∈ lkTris₀, w₀ ∈ τ' := ⟨τ, hτ, hτEq ▸ by simp⟩
      have hw₁ : ∃ τ' ∈ lkTris₀, w₁ ∈ τ' := ⟨τ, hτ, hτEq ▸ by simp⟩
      have hw₂ : ∃ τ' ∈ lkTris₀, w₂ ∈ τ' := ⟨τ, hτ, hτEq ▸ by simp⟩
      obtain ⟨hPsiM0, hm0c2⟩ := hPsi1_sub hmem20
      obtain ⟨hPsiM1, hm1c2⟩ := hPsi1_sub hmem21
      have hm01Ne : m₀ ≠ m₁ := by
        intro hEq
        have h := congrArg ψ₁ hEq
        rw [hPsiM0, hPsiM1] at h
        exact hEdgesNe h
      have hndU : List.Nodup [u₀, u₁, u₂, m₀, m₁] := by
        rw [hNodup5]
        exact ⟨fun h => h01 (hPhiInjOn hw₀ hw₁ h), fun h => h02 (hPhiInjOn hw₀ hw₂ h),
          hPhiNeCross hw₀ (by rw [hPsiM0]; exact hm0c2),
          hPhiNeCross hw₀ (by rw [hPsiM1]; exact hm1c2),
          fun h => h12 (hPhiInjOn hw₁ hw₂ h),
          hPhiNeCross hw₁ (by rw [hPsiM0]; exact hm0c2),
          hPhiNeCross hw₁ (by rw [hPsiM1]; exact hm1c2),
          hPhiNeCross hw₂ (by rw [hPsiM0]; exact hm0c2),
          hPhiNeCross hw₂ (by rw [hPsiM1]; exact hm1c2),
          hm01Ne⟩
      have hPerimEq : perimOf τ = {{u₀, u₁}, {u₀, m₀}, {u₂, m₀}, {u₁, m₁}, {u₂, m₁}} := by
        rw [hPerim_def]; dsimp only
        rw [hTriE, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
        rw [hEdgeFib_def]; dsimp only
        rw [if_neg hne01, if_pos hm02, if_pos hm12]
        have hp20 : ({w₀, w₂} : Finset (Fin K'.n)) = {w₂, w₀} := Finset.pair_comm w₀ w₂
        have hp21 : ({w₁, w₂} : Finset (Fin K'.n)) = {w₂, w₁} := Finset.pair_comm w₁ w₂
        rw [hp20, hp21]
        simp only [Finset.image_insert, Finset.image_singleton]
        change ({{u₀, u₁}} ∪ ({{u₂, m₀}, {u₀, m₀}} ∪ {{u₂, m₁}, {u₁, m₁}}) : Finset _) =
          {{u₀, u₁}, {u₀, m₀}, {u₂, m₀}, {u₁, m₁}, {u₂, m₁}}
        ext c
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h1 | (h2 | h3) | (h4 | h5))
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
        · rintro (h1 | h3 | h2 | h5 | h4)
          · exact Or.inl h1
          · exact Or.inr (Or.inl (Or.inr h3))
          · exact Or.inr (Or.inl (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h5))
          · exact Or.inr (Or.inr (Or.inl h4))
      obtain ⟨hHub, hVerts, hCcard, hMult⟩ := hFan2 u₀ u₁ u₂ m₀ m₁ hndU
      refine ⟨m₁, {{u₀, m₁}, {m₀, m₁}}, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hEm]; exact hHub
      · intro u
        rw [hEm, hVerts u, hSsubEq, hτEq]
        simp only [Finset.image_insert, Finset.image_singleton]
        change u ∈ ({u₀, u₁, u₂, m₀, m₁} : Finset _) ↔ u ∈ ({u₀, u₁, u₂} : Finset _) ∪ {m₀, m₁}
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h0 | h1 | h2 | hm0 | hm1)
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr (Or.inl h1))
          · exact Or.inl (Or.inr (Or.inr h2))
          · exact Or.inr (Or.inl hm0)
          · exact Or.inr (Or.inr hm1)
        · rintro ((h0 | h1 | h2) | (hm0 | hm1))
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hm0)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hm1)))
      · rw [hEm, hSsubCard]; rfl
      · rw [hCcard, hSsubCard]
      · intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · refine ⟨Finset.card_pair (hPhiNeCross hw₀ (by rw [hPsiM1]; exact hm1c2)), ?_⟩
          rw [hPsiPair, hPsi1_phi hw₀, hPsiM1, hτEq]
          ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
                 fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩
        · refine ⟨Finset.card_pair hm01Ne, ?_⟩
          rw [hPsiPair, hPsiM0, hPsiM1, hτEq]
          ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with (h | h) | (h | h); exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
                 fun h => by rcases h with h | h | h; exact Or.inl (Or.inr h); exact Or.inr (Or.inr h); exact Or.inl (Or.inl h)⟩
      · intro c hc2
        rw [hEm, hPerimEq]
        exact hMult c hc2
    have hCasesLen : (τ_A.length = 3 ∧ τ_B.length = 0) ∨
        (τ_A.length = 0 ∧ τ_B.length = 3) ∨
        (τ_A.length = 1 ∧ τ_B.length = 2) ∨
        (τ_A.length = 2 ∧ τ_B.length = 1) := by omega
    rcases hCasesLen with ⟨hA3, hB0⟩ | ⟨hA0, hB3⟩ | ⟨hA1, hB2⟩ | ⟨hA2, hB1⟩
    · obtain ⟨x₀, x₁, x₂, hx01, hx12, hτAEq⟩ := hLen3 hA3 hpA
      have hτBEq : τ_B = [] := List.length_eq_zero_iff.mp hB0
      have hx₀ : x₀ ∈ τ ∧ x₀ ∈ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ List.mem_cons_self : x₀ ∈ τ_A)).2
      have hx₁ : x₁ ∈ τ ∧ x₁ ∈ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ by simp : x₁ ∈ τ_A)).2
      have hx₂ : x₂ ∈ τ ∧ x₂ ∈ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ by simp : x₂ ∈ τ_A)).2
      have hndW : List.Nodup [x₀, x₁, x₂] := by
        simp [ne_of_lt hx01, ne_of_lt hx12, ne_of_lt (lt_trans hx01 hx12)]
      have hτEq : τ = {x₀, x₁, x₂} := by
        ext w; rw [hMemAB w, hτAEq, hτBEq]; simp
      have hEm : emit2D τ = [{Φ_a x₀, Φ_a x₁, Φ_a x₂}] := by
        rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]
      exact hFan0Case hndW hτEq hEm (hNotSubXX hx₀.2 hx₁.2)
        (hNotSubXX hx₀.2 hx₂.2) (hNotSubXX hx₁.2 hx₂.2)
    · have hτAEq : τ_A = [] := List.length_eq_zero_iff.mp hA0
      obtain ⟨b₀, b₁, b₂, hb01, hb12, hτBEq⟩ := hLen3 hB3 hpB
      have hb₀ : b₀ ∈ τ ∧ b₀ ∉ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ List.mem_cons_self : b₀ ∈ τ_B)).2
      have hb₁ : b₁ ∈ τ ∧ b₁ ∉ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ by simp : b₁ ∈ τ_B)).2
      have hb₂ : b₂ ∈ τ ∧ b₂ ∉ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ by simp : b₂ ∈ τ_B)).2
      have hndW : List.Nodup [b₀, b₁, b₂] := by
        simp [ne_of_lt hb01, ne_of_lt hb12, ne_of_lt (lt_trans hb01 hb12)]
      have hτEq : τ = {b₀, b₁, b₂} := by
        ext w; rw [hMemAB w, hτAEq, hτBEq]; simp
      have hEm : emit2D τ = [{Φ_a b₀, Φ_a b₁, Φ_a b₂}] := by
        rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]
      exact hFan0Case hndW hτEq hEm (hNotSubBB hb₀.2 hb₁.2)
        (hNotSubBB hb₀.2 hb₂.2) (hNotSubBB hb₁.2 hb₂.2)
    · obtain ⟨x, hτAEq⟩ := hLen1 hA1
      obtain ⟨b₀, b₁, hb01, hτBEq⟩ := hLen2 hB2 hpB
      have hx : x ∈ τ ∧ x ∈ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ List.mem_cons_self : x ∈ τ_A)).2
      have hb₀ : b₀ ∈ τ ∧ b₀ ∉ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ List.mem_cons_self : b₀ ∈ τ_B)).2
      have hb₁ : b₁ ∈ τ ∧ b₁ ∉ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ by simp : b₁ ∈ τ_B)).2
      have hxa : x ≠ a := fun h => haNotτ (h ▸ hx.1)
      have hxb0 : x ≠ b₀ := fun h => hb₀.2 (h ▸ hx.2)
      have hxb1 : x ≠ b₁ := fun h => hb₁.2 (h ▸ hx.2)
      by_cases hlt : x < a
      · have hndW : List.Nodup [x, b₀, b₁] := by
          simp [hxb0, hxb1, ne_of_lt hb01]
        have hτEq : τ = {x, b₀, b₁} := by
          ext w; rw [hMemAB w, hτAEq, hτBEq]; simp
        have hEm : emit2D τ = [{Φ_a x, Φ_a b₀, Φ_a b₁}] := by
          rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]; dsimp only; rw [if_pos hlt]
        exact hFan0Case hndW hτEq hEm (hNotSubXB_lt hx.2 hb₀.2 hlt)
          (hNotSubXB_lt hx.2 hb₁.2 hlt) (hNotSubBB hb₀.2 hb₁.2)
      · have hax : a < x := lt_of_le_of_ne (not_lt.mp hlt) hxa.symm
        have hndW : List.Nodup [b₀, b₁, x] := by
          simp [ne_of_lt hb01, hxb0.symm, hxb1.symm]
        have hτEq : τ = {b₀, b₁, x} := by
          ext w
          rw [hMemAB w, hτAEq, hτBEq]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
                 fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩
        have hEm : emit2D τ =
            [{Φ_a b₀, Φ_a b₁, mk {x, b₁}},
             {Φ_a b₀, mk {x, b₀}, mk {x, b₁}},
             {Φ_a x, mk {x, b₀}, mk {x, b₁}}] := by
          rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]; dsimp only; rw [if_neg hlt]
        exact hFan2Case hndW hτEq hEm (hNotSubBB hb₀.2 hb₁.2)
          (hMemSubXB_gt hτ hx.1 hb₀.1 hx.2 hb₀.2 hax)
          (hMemSubXB_gt hτ hx.1 hb₁.1 hx.2 hb₁.2 hax)
    · obtain ⟨x₀, x₁, hx01, hτAEq⟩ := hLen2 hA2 hpA
      obtain ⟨b₀, hτBEq⟩ := hLen1 hB1
      have hx₀ : x₀ ∈ τ ∧ x₀ ∈ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ List.mem_cons_self : x₀ ∈ τ_A)).2
      have hx₁ : x₁ ∈ τ ∧ x₁ ∈ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτAEq ▸ by simp : x₁ ∈ τ_A)).2
      have hb₀ : b₀ ∈ τ ∧ b₀ ∉ X₀ :=
        of_decide_eq_true (List.mem_filter.mp (hτBEq ▸ List.mem_cons_self : b₀ ∈ τ_B)).2
      have hx₀a : x₀ ≠ a := fun h => haNotτ (h ▸ hx₀.1)
      have hx₁a : x₁ ≠ a := fun h => haNotτ (h ▸ hx₁.1)
      have hx₀b : x₀ ≠ b₀ := fun h => hb₀.2 (h ▸ hx₀.2)
      have hx₁b : x₁ ≠ b₀ := fun h => hb₀.2 (h ▸ hx₁.2)
      have hndW : List.Nodup [x₀, x₁, b₀] := by
        simp [ne_of_lt hx01, hx₀b, hx₁b]
      have hτEq : τ = {x₀, x₁, b₀} := by
        ext w; rw [hMemAB w, hτAEq, hτBEq]; simp [or_assoc]
      by_cases hlt1 : x₁ < a
      · have hEm : emit2D τ = [{Φ_a x₀, Φ_a x₁, Φ_a b₀}] := by
          rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]; dsimp only; rw [if_pos hlt1]
        exact hFan0Case hndW hτEq hEm (hNotSubXX hx₀.2 hx₁.2)
          (hNotSubXB_lt hx₀.2 hb₀.2 (lt_trans hx01 hlt1))
          (hNotSubXB_lt hx₁.2 hb₀.2 hlt1)
      · have hax₁ : a < x₁ := lt_of_le_of_ne (not_lt.mp hlt1) hx₁a.symm
        by_cases hlt0 : x₀ < a
        · 
          have hEm : emit2D τ =
              [{Φ_a x₀, Φ_a x₁, mk {x₁, b₀}},
               {Φ_a x₀, Φ_a b₀, mk {x₁, b₀}}] := by
            rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]; dsimp only
            rw [if_neg hlt1, if_pos hlt0]
          have hne01 : ({x₀, x₁} : Finset (Fin K'.n)) ∉ E_sub := hNotSubXX hx₀.2 hx₁.2
          have hne02 : ({x₀, b₀} : Finset (Fin K'.n)) ∉ E_sub := hNotSubXB_lt hx₀.2 hb₀.2 hlt0
          have hmem12 : ({x₁, b₀} : Finset (Fin K'.n)) ∈ E_sub :=
            hMemSubXB_gt hτ hx₁.1 hb₀.1 hx₁.2 hb₀.2 hax₁
          have hTriE := hTriEdgesEq hτ hndW hτEq
          have hSsubEq : S_sub τ = {{x₁, b₀}} := by
            rw [hSsubFilter, hTriE]
            ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, heS⟩
              · exact absurd heS hne01
              · exact absurd heS hne02
              · rfl
            · rintro rfl
              exact ⟨Or.inr (Or.inr rfl), hmem12⟩
          let u₀ := Φ_a x₀; let u₁ := Φ_a x₁; let u₂ := Φ_a b₀; let m₁ := mk {x₁, b₀}
          have hw₀ : ∃ τ' ∈ lkTris₀, x₀ ∈ τ' := ⟨τ, hτ, hx₀.1⟩
          have hw₁ : ∃ τ' ∈ lkTris₀, x₁ ∈ τ' := ⟨τ, hτ, hx₁.1⟩
          have hw₂ : ∃ τ' ∈ lkTris₀, b₀ ∈ τ' := ⟨τ, hτ, hb₀.1⟩
          obtain ⟨hPsiM1, hm1c2⟩ := hPsi1_sub hmem12
          have hndU : List.Nodup [u₀, u₁, u₂, m₁] := by
            rw [hNodup4]
            exact ⟨fun h => (ne_of_lt hx01) (hPhiInjOn hw₀ hw₁ h),
              fun h => hx₀b (hPhiInjOn hw₀ hw₂ h),
              hPhiNeCross hw₀ (by rw [hPsiM1]; exact hm1c2),
              fun h => hx₁b (hPhiInjOn hw₁ hw₂ h),
              hPhiNeCross hw₁ (by rw [hPsiM1]; exact hm1c2),
              hPhiNeCross hw₂ (by rw [hPsiM1]; exact hm1c2)⟩
          have hPerimEq : perimOf τ = {{u₀, u₁}, {u₀, u₂}, {u₁, m₁}, {u₂, m₁}} := by
            rw [hPerim_def]; dsimp only
            rw [hTriE, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
            rw [hEdgeFib_def]; dsimp only
            rw [if_neg hne01, if_neg hne02, if_pos hmem12]
            simp only [Finset.image_insert, Finset.image_singleton]
            change ({{u₀, u₁}} ∪ ({{u₀, u₂}} ∪ {{u₁, m₁}, {u₂, m₁}}) : Finset _) =
              {{u₀, u₁}, {u₀, u₂}, {u₁, m₁}, {u₂, m₁}}
            ext c
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          obtain ⟨hHub, hVerts, hMult⟩ := hFan1 u₀ u₁ u₂ m₁ hndU
          refine ⟨u₀, {{u₀, m₁}}, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hEm]; exact hHub
          · intro u
            rw [hEm, hVerts u, hSsubEq, hτEq]
            simp only [Finset.image_insert, Finset.image_singleton]
            change u ∈ ({u₀, u₁, u₂, m₁} : Finset _) ↔ u ∈ ({u₀, u₁, u₂} : Finset _) ∪ {m₁}
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
          · rw [hEm, hSsubEq]; simp
          · rw [hSsubEq]; simp
          · intro c hc
            rw [Finset.mem_singleton] at hc
            subst hc
            refine ⟨Finset.card_pair (hPhiNeCross hw₀ (by rw [hPsiM1]; exact hm1c2)), ?_⟩
            rw [hPsiPair, hPsi1_phi hw₀, hPsiM1, hτEq]
            ext z
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          · intro c hc2
            rw [hEm, hPerimEq]
            obtain ⟨hm2, hm1, hm0⟩ := hMult c hc2
            exact ⟨fun hc => hm2 (Finset.mem_singleton.mp hc), hm1,
              fun hc => hm0 (fun h => hc (Finset.mem_singleton.mpr h))⟩
        · have hax₀ : a < x₀ := lt_of_le_of_ne (not_lt.mp hlt0) hx₀a.symm
          have hEm : emit2D τ =
              [{Φ_a x₀, Φ_a x₁, mk {x₁, b₀}},
               {Φ_a x₀, mk {x₀, b₀}, mk {x₁, b₀}},
               {Φ_a b₀, mk {x₀, b₀}, mk {x₁, b₀}}] := by
            rw [hEmit_def]; dsimp only; rw [hTA, hTB, hτAEq, hτBEq]; dsimp only
            rw [if_neg hlt1, if_neg hlt0]
          have hp0b : ({b₀, x₀} : Finset (Fin K'.n)) = {x₀, b₀} := Finset.pair_comm b₀ x₀
          have hp1b : ({b₀, x₁} : Finset (Fin K'.n)) = {x₁, b₀} := Finset.pair_comm b₀ x₁
          have hEm' : emit2D τ =
              [{Φ_a x₀, Φ_a x₁, mk {b₀, x₁}},
               {Φ_a x₀, mk {b₀, x₀}, mk {b₀, x₁}},
               {Φ_a b₀, mk {b₀, x₀}, mk {b₀, x₁}}] := by
            rw [hp0b, hp1b]; exact hEm
          exact hFan2Case hndW hτEq hEm' (hNotSubXX hx₀.2 hx₁.2)
            (hp0b.symm ▸ hMemSubXB_gt hτ hx₀.1 hb₀.1 hx₀.2 hb₀.2 hax₀)
            (hp1b.symm ▸ hMemSubXB_gt hτ hx₁.1 hb₀.1 hx₁.2 hb₀.2 hax₁)
  
  have hConnV : IsSimpleGraphConn lkVerts lkTris := by
    let AdjV := fun u₁ u₂ : Fin V.n => ∃ σ ∈ lkTris, u₁ ∈ σ ∧ u₂ ∈ σ
    have hInSameFan : ∀ {τ : Finset (Fin K'.n)}, τ ∈ lkTris₀ →
        ∀ {u₁ u₂ : Fin V.n}, (∃ σ ∈ emit2D τ, u₁ ∈ σ) → (∃ σ ∈ emit2D τ, u₂ ∈ σ) →
          Relation.ReflTransGen AdjV u₁ u₂ := by
      intro τ hτ u₁ u₂ ⟨σ₁, hσ₁, hu₁⟩ ⟨σ₂, hσ₂, hu₂⟩
      obtain ⟨hub, _, hHub, _⟩ := hEmitSpec hτ
      have hσ₁Lk : σ₁ ∈ lkTris := by
        rw [hFlat]; exact List.mem_flatMap.mpr ⟨τ, hτ, hσ₁⟩
      have hσ₂Lk : σ₂ ∈ lkTris := by
        rw [hFlat]; exact List.mem_flatMap.mpr ⟨τ, hτ, hσ₂⟩
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨σ₁, hσ₁Lk, hu₁, hHub σ₁ hσ₁⟩)
        (Relation.ReflTransGen.single ⟨σ₂, hσ₂Lk, hHub σ₂ hσ₂, hu₂⟩)
    have hPhiInFan : ∀ {τ : Finset (Fin K'.n)} {w : Fin K'.n}, τ ∈ lkTris₀ → w ∈ τ →
        ∃ σ ∈ emit2D τ, Φ_a w ∈ σ := by
      intro τ w hτ hw
      obtain ⟨_, _, _, hVerts, _⟩ := hEmitSpec hτ
      exact (hVerts (Φ_a w)).mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw))
    have hPhiLiftWalk : ∀ {w₁ w₂ : Fin K'.n},
        Relation.ReflTransGen (fun p q => ∃ τ ∈ lkTris₀, p ∈ τ ∧ q ∈ τ) w₁ w₂ →
        Relation.ReflTransGen AdjV (Φ_a w₁) (Φ_a w₂) := by
      intro w₁ w₂ hWalk
      induction hWalk using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hStep _ ih =>
        rcases hStep with ⟨τ, hτ, hp, hq⟩
        exact Relation.ReflTransGen.trans
          (hInSameFan hτ (hPhiInFan hτ hp) (hPhiInFan hτ hq)) ih
    refine ⟨?_, ?_⟩
    · obtain ⟨w₀, hw₀⟩ := hConn₀.1
      rw [hLV₀_def] at hw₀
      rcases (Finset.mem_filter.mp hw₀).2 with ⟨τ₀, hτ₀, hw₀τ⟩
      obtain ⟨σ₀, hσ₀, hPhiMem⟩ := hPhiInFan hτ₀ hw₀τ
      refine ⟨Φ_a w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ₀, ?_, hPhiMem⟩⟩
      rw [hFlat]; exact List.mem_flatMap.mpr ⟨τ₀, hτ₀, hσ₀⟩
    · intro u₁ hu₁ u₂ hu₂
      rcases (Finset.mem_filter.mp hu₁).2 with ⟨σ₁, hσ₁, hu₁σ⟩
      rcases (Finset.mem_filter.mp hu₂).2 with ⟨σ₂, hσ₂, hu₂σ⟩
      rw [hFlat] at hσ₁ hσ₂
      rcases List.mem_flatMap.mp hσ₁ with ⟨τ₁, hτ₁, hσ₁Em⟩
      rcases List.mem_flatMap.mp hσ₂ with ⟨τ₂, hτ₂, hσ₂Em⟩
      have hτ₁Ne : τ₁.Nonempty := Finset.card_pos.mp (by rw [(hTri₀Props hτ₁).1]; omega)
      have hτ₂Ne : τ₂.Nonempty := Finset.card_pos.mp (by rw [(hTri₀Props hτ₂).1]; omega)
      obtain ⟨w₁, hw₁τ⟩ := hτ₁Ne
      obtain ⟨w₂, hw₂τ⟩ := hτ₂Ne
      have hw₁V : w₁ ∈ lkVerts₀ := by
        rw [hLV₀_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₁, hτ₁, hw₁τ⟩
      have hw₂V : w₂ ∈ lkVerts₀ := by
        rw [hLV₀_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₂, hτ₂, hw₂τ⟩
      exact Relation.ReflTransGen.trans
        (hInSameFan hτ₁ ⟨σ₁, hσ₁Em, hu₁σ⟩ (hPhiInFan hτ₁ hw₁τ))
        (Relation.ReflTransGen.trans
          (hPhiLiftWalk (hConn₀.2 w₁ hw₁V w₂ hw₂V))
          (hInSameFan hτ₂ (hPhiInFan hτ₂ hw₂τ) ⟨σ₂, hσ₂Em, hu₂σ⟩))
  
  have hPerimCountEq : ∀ {e : Finset (Fin K'.n)} {c : Finset (Fin V.n)},
      e ∈ lkEdgesSet₀ → c ∈ edgeFib e →
      (lkTris.filter (fun σ => decide (c ⊆ σ))).length =
        (lkTris₀.filter (fun τ => decide (e ⊆ τ))).length := by
    intro e c heLk hcFib
    obtain ⟨_, _, hcProps⟩ := hEdgeFibProps heLk
    obtain ⟨hc2, _, hPsiC⟩ := hcProps c hcFib
    have heLk' := heLk
    rw [hLE₀_def] at heLk'
    have heCard2 : e.card = 2 := (Finset.mem_filter.mp heLk').2.1
    have hPerEach : ∀ τ ∈ lkTris₀,
        ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length =
          if decide (e ⊆ τ) then 1 else 0 := by
      intro τ hτ
      obtain ⟨_, chords, _, _, _, _, hChordsPsi, hMult⟩ := hEmitSpec hτ
      have hcNotChord : c ∉ chords := by
        intro hcCh
        have hEqτ : ψ c = τ := (hChordsPsi c hcCh).2
        rw [hPsiC] at hEqτ
        have h3 := (hTri₀Props hτ).1
        rw [← hEqτ, heCard2] at h3
        omega
      by_cases heSubτ : e ⊆ τ
      · rw [if_pos (decide_eq_true heSubτ)]
        refine (hMult c hc2).2.1 ?_
        rw [hPerim_def]; dsimp only
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heLk, heSubτ⟩, hcFib⟩
      · rw [if_neg (by simpa using heSubτ)]
        refine (hMult c hc2).2.2 hcNotChord ?_
        intro hcPer
        rw [hPerim_def] at hcPer
        rcases Finset.mem_biUnion.mp hcPer with ⟨e', he'Flt, hcFib'⟩
        have he'Lk : e' ∈ lkEdgesSet₀ := (Finset.mem_filter.mp he'Flt).1
        have he'Subτ : e' ⊆ τ := (Finset.mem_filter.mp he'Flt).2
        have hPsiC' : ψ c = e' := ((hEdgeFibProps he'Lk).2.2 c hcFib').2.2
        rw [hPsiC] at hPsiC'
        exact heSubτ (hPsiC' ▸ he'Subτ)
    have hIndicatorSum : ∀ (l : List (Finset (Fin K'.n))),
        (l.map (fun τ => if decide (e ⊆ τ) then 1 else 0)).sum =
          (l.filter (fun τ => decide (e ⊆ τ))).length := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        cases hx : decide (e ⊆ x)
        · dsimp only [List.map, List.sum_cons, List.filter]
          rw [hx, ih]
          simp
        · dsimp only [List.map, List.sum_cons, List.filter]
          rw [hx, ih, List.length_cons]
          simp; omega
    rw [hFlat, List.filter_flatMap, List.length_flatMap]
    rw [List.map_congr_left hPerEach, hIndicatorSum]
  have hBdryEquiv : (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) ↔
      (∃ F : Finset (Fin K'.n), K'.isBdryFace F ∧ a ∈ F) := by
    have hBV := hBdryIffLk V v
    have hBK := hBdryIffLk K' a
    dsimp only at hBV hBK
    rw [hBV, hBK, ← hLK₀_def]
    change (∃ c : Finset (Fin V.n), c.card = 2 ∧ v ∉ c ∧
        (lkTris.filter (fun σ => decide (c ⊆ σ))).length = 1) ↔
      (∃ e : Finset (Fin K'.n), e.card = 2 ∧ a ∉ e ∧
        (lkTris₀.filter (fun τ => decide (e ⊆ τ))).length = 1)
    constructor
    · rintro ⟨c, hc2, _, hc1⟩
      have hPos : 0 < (lkTris.filter (fun σ => decide (c ⊆ σ))).length := by omega
      obtain ⟨σ₀, hσ₀Flt⟩ := List.exists_mem_of_length_pos hPos
      rw [List.mem_filter, decide_eq_true_eq, hFlat] at hσ₀Flt
      rcases List.mem_flatMap.mp hσ₀Flt.1 with ⟨τ₀, hτ₀, hσ₀Em⟩
      obtain ⟨_, chords, _, _, _, _, _, hMult⟩ := hEmitSpec hτ₀
      have hcEmPos : 0 < ((emit2D τ₀).filter (fun σ => decide (c ⊆ σ))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hσ₀Em, decide_eq_true hσ₀Flt.2⟩)
      have hcNotChord : c ∉ chords := by
        intro hcCh
        have h2 : ((emit2D τ₀).filter (fun σ => decide (c ⊆ σ))).length = 2 :=
          (hMult c hc2).1 hcCh
        have hGe2 : 2 ≤ (lkTris.filter (fun σ => decide (c ⊆ σ))).length := by
          rw [hFlat, List.filter_flatMap, List.length_flatMap, ← h2]
          exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map_of_mem hτ₀)
        omega
      have hcPer : c ∈ perimOf τ₀ := by
        by_contra hcNotPer
        have h0 := (hMult c hc2).2.2 hcNotChord hcNotPer
        omega
      rw [hPerim_def] at hcPer
      rcases Finset.mem_biUnion.mp hcPer with ⟨e, heFlt, hcFib⟩
      have heLk : e ∈ lkEdgesSet₀ := (Finset.mem_filter.mp heFlt).1
      have heSubτ₀ : e ⊆ τ₀ := (Finset.mem_filter.mp heFlt).2
      have heLk' := heLk; rw [hLE₀_def] at heLk'
      have heCard2 : e.card = 2 := (Finset.mem_filter.mp heLk').2.1
      have haNotE : a ∉ e := fun hae => (hTri₀Props hτ₀).2.1 (heSubτ₀ hae)
      refine ⟨e, heCard2, haNotE, ?_⟩
      rw [← hPerimCountEq heLk hcFib]
      exact hc1
    · rintro ⟨e, he2, _, he1⟩
      have hPos : 0 < (lkTris₀.filter (fun τ => decide (e ⊆ τ))).length := by omega
      obtain ⟨τ₀, hτ₀Flt⟩ := List.exists_mem_of_length_pos hPos
      rw [List.mem_filter, decide_eq_true_eq] at hτ₀Flt
      have heLk : e ∈ lkEdgesSet₀ := by
        rw [hLE₀_def]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, τ₀, hτ₀Flt.1, hτ₀Flt.2⟩
      obtain ⟨⟨c, hcFib⟩, _, hcProps⟩ := hEdgeFibProps heLk
      obtain ⟨hc2, hvNotC, _⟩ := hcProps c hcFib
      refine ⟨c, hc2, hvNotC, ?_⟩
      rw [hPerimCountEq heLk hcFib]
      exact he1
  
  have hEulerEq : (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) =
      (lkVerts₀.card : ℤ) - (lkEdgesSet₀.card : ℤ) + (lkTris₀.length : ℤ) := by
    
    have hVertsEq : lkVerts = lkVerts₀.image Φ_a ∪ E_sub.image mk := by
      ext u
      change u ∈ Finset.univ.filter (fun u' => ∃ f ∈ lkTris, u' ∈ f) ↔ _
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image, hFlat]
      constructor
      · rintro ⟨_, σ, hσLk, huσ⟩
        rcases List.mem_flatMap.mp hσLk with ⟨τ, hτ, hσEm⟩
        obtain ⟨_, _, _, hVerts, _⟩ := hEmitSpec hτ
        rcases Finset.mem_union.mp ((hVerts u).mp ⟨σ, hσEm, huσ⟩) with hImgΦ | hImgMk
        · rcases Finset.mem_image.mp hImgΦ with ⟨w, hwτ, rfl⟩
          refine Or.inl ⟨w, ?_, rfl⟩
          rw [hLV₀_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, hτ, hwτ⟩
        · rcases Finset.mem_image.mp hImgMk with ⟨e, heSsub, rfl⟩
          rw [hSsub_def] at heSsub
          exact Or.inr ⟨e, (Finset.mem_filter.mp heSsub).1, rfl⟩
      · rintro (⟨w, hwV₀, rfl⟩ | ⟨e, heSub, rfl⟩)
        · rw [hLV₀_def] at hwV₀
          rcases (Finset.mem_filter.mp hwV₀).2 with ⟨τ, hτ, hwτ⟩
          obtain ⟨_, _, _, hVerts, _⟩ := hEmitSpec hτ
          obtain ⟨σ, hσ, huσ⟩ :=
            (hVerts (Φ_a w)).mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hwτ))
          exact ⟨Finset.mem_univ _, σ, List.mem_flatMap.mpr ⟨τ, hτ, hσ⟩, huσ⟩
        · have heLk : e ∈ lkEdgesSet₀ := hSsubSubLk heSub
          rw [hLE₀_def] at heLk
          rcases (Finset.mem_filter.mp heLk).2.2 with ⟨τ, hτ, heτ⟩
          obtain ⟨_, _, _, hVerts, _⟩ := hEmitSpec hτ
          have heSsub : e ∈ S_sub τ := by
            rw [hSsub_def]; exact Finset.mem_filter.mpr ⟨heSub, heτ⟩
          obtain ⟨σ, hσ, huσ⟩ :=
            (hVerts (mk e)).mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ heSsub))
          exact ⟨Finset.mem_univ _, σ, List.mem_flatMap.mpr ⟨τ, hτ, hσ⟩, huσ⟩
    have hInjΦ : Set.InjOn Φ_a ↑lkVerts₀ := by
      intro w₁ hw₁ w₂ hw₂ hEq
      rw [Finset.mem_coe, hLV₀_def] at hw₁ hw₂
      exact hPhiInjOn (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2 hEq
    have hInjMk : Set.InjOn mk ↑E_sub := by
      intro e₁ he₁ e₂ he₂ hEq
      have h := congrArg ψ₁ hEq
      rw [(hPsi1_sub he₁).1, (hPsi1_sub he₂).1] at h
      exact h
    have hDisjVerts : Disjoint (lkVerts₀.image Φ_a) (E_sub.image mk) := by
      rw [Finset.disjoint_left]
      intro u huΦ huMk
      rcases Finset.mem_image.mp huΦ with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp huMk with ⟨e, he, hEq⟩
      rw [hLV₀_def] at hw
      exact hPhiNeCross (Finset.mem_filter.mp hw).2
        (by rw [← hEq, (hPsi1_sub he).1]; exact (hPsi1_sub he).2) rfl
    have hVertsCard : lkVerts.card = lkVerts₀.card + E_sub.card := by
      rw [hVertsEq, Finset.card_union_of_disjoint hDisjVerts,
        Finset.card_image_of_injOn hInjΦ, Finset.card_image_of_injOn hInjMk]
    
    have hMapAddSum : ∀ (l : List (Finset (Fin K'.n))) (g : Finset (Fin K'.n) → ℕ),
        (l.map (fun τ => 1 + g τ)).sum = l.length + (l.map g).sum := by
      intro l g
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih]; omega
    have hTrisLen : lkTris.length =
        lkTris₀.length + ∑ τ ∈ lkTris₀.toFinset, (S_sub τ).card := by
      rw [hFlat, List.length_flatMap]
      have hLenEach : ∀ τ ∈ lkTris₀, (emit2D τ).length = 1 + (S_sub τ).card :=
        fun τ hτ => (hEmitSpec hτ).choose_spec.choose_spec.2.2.1
      rw [List.map_congr_left hLenEach, hMapAddSum, List.sum_toFinset _ hNodupT₀]
    
    obtain ⟨E_perim, hEperim_def⟩ : ∃ x, x = lkEdgesSet₀.biUnion edgeFib := ⟨_, rfl⟩
    obtain ⟨C_a, hCa_def⟩ : ∃ x : Finset (Fin K'.n) → Finset (Finset (Fin V.n)),
        x = (fun τ => lkEdgesSet.filter (fun c => ψ c = τ)) := ⟨_, rfl⟩
    obtain ⟨E_chords, hEchords_def⟩ : ∃ x, x = lkTris₀.toFinset.biUnion C_a := ⟨_, rfl⟩
    have hPsiSubOfMem : ∀ {τ : Finset (Fin K'.n)} {σ : Finset (Fin V.n)} {c : Finset (Fin V.n)},
        τ ∈ lkTris₀ → σ ∈ emit2D τ → c ⊆ σ → ψ c ⊆ τ := by
      intro τ σ c hτ hσ hcσ z hz
      rw [hψ_def] at hz
      rcases Finset.mem_biUnion.mp hz with ⟨u, huc, hzu⟩
      obtain ⟨_, _, _, hVerts, _⟩ := hEmitSpec hτ
      have huMem := (hVerts u).mp ⟨σ, hσ, hcσ huc⟩
      rcases Finset.mem_union.mp huMem with huΦ | huMk
      · rcases Finset.mem_image.mp huΦ with ⟨w, hwτ, rfl⟩
        rw [hPsi1_phi ⟨τ, hτ, hwτ⟩, Finset.mem_singleton] at hzu
        exact hzu ▸ hwτ
      · rcases Finset.mem_image.mp huMk with ⟨e, heSsub, rfl⟩
        rw [hSsub_def] at heSsub
        rw [(hPsi1_sub (Finset.mem_filter.mp heSsub).1).1] at hzu
        exact (Finset.mem_filter.mp heSsub).2 hzu
    have hCaCard : ∀ τ ∈ lkTris₀.toFinset, (C_a τ).card = (S_sub τ).card := by
      intro τ hτFin
      have hτ : τ ∈ lkTris₀ := List.mem_toFinset.mp hτFin
      obtain ⟨_, chords, _, _, _, hChCard, hChPsi, hMult⟩ := hEmitSpec hτ
      have hCaEq : C_a τ = chords := by
        ext c
        rw [hCa_def]; dsimp only
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨hcLk, hPsiEq⟩
          obtain ⟨hc2, σ', hσ'Lk, hcσ'⟩ := (Finset.mem_filter.mp hcLk).2
          rw [hFlat] at hσ'Lk
          rcases List.mem_flatMap.mp hσ'Lk with ⟨τ', hτ', hσ'⟩
          have hSubτ' : τ ⊆ τ' := hPsiEq ▸ hPsiSubOfMem hτ' hσ' hcσ'
          have hτEq : τ = τ' := Finset.eq_of_subset_of_card_le hSubτ'
            (by rw [(hTri₀Props hτ).1, (hTri₀Props hτ').1])
          subst hτEq
          have hcPos : 0 < ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hσ', decide_eq_true hcσ'⟩)
          have hcNotPer : c ∉ perimOf τ := by
            intro hcPer
            rw [hPerim_def] at hcPer
            rcases Finset.mem_biUnion.mp hcPer with ⟨e, heFlt, hcFib⟩
            have heLk : e ∈ lkEdgesSet₀ := (Finset.mem_filter.mp heFlt).1
            have hPsiE : ψ c = e := ((hEdgeFibProps heLk).2.2 c hcFib).2.2
            have heLk' := heLk; rw [hLE₀_def] at heLk'
            have hCardEq : (ψ c).card = e.card := congrArg Finset.card hPsiE
            rw [hPsiEq, (hTri₀Props hτ).1, (Finset.mem_filter.mp heLk').2.1] at hCardEq
            omega
          by_contra hcNotCh
          have h0 := (hMult c hc2).2.2 hcNotCh hcNotPer
          omega
        · intro hcCh
          obtain ⟨hc2, hPsiEq⟩ := hChPsi c hcCh
          have h2 : ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 2 :=
            (hMult c hc2).1 hcCh
          obtain ⟨σ, hσFlt⟩ := List.exists_mem_of_length_pos (by rw [h2]; omega)
          rw [List.mem_filter, decide_eq_true_eq] at hσFlt
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, σ, ?_, hσFlt.2⟩, hPsiEq⟩
          rw [hFlat]; exact List.mem_flatMap.mpr ⟨τ, hτ, hσFlt.1⟩
      rw [hCaEq, hChCard]
    have hEdgesEq : lkEdgesSet = E_perim ∪ E_chords := by
      ext c
      constructor
      · intro hcLk
        obtain ⟨hc2, σ, hσLk, hcσ⟩ := (Finset.mem_filter.mp hcLk).2
        rw [hFlat] at hσLk
        rcases List.mem_flatMap.mp hσLk with ⟨τ, hτ, hσEm⟩
        obtain ⟨_, chords, _, _, _, _, hChPsi, hMult⟩ := hEmitSpec hτ
        have hcPos : 0 < ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hσEm, decide_eq_true hcσ⟩)
        by_cases hcCh : c ∈ chords
        · refine Finset.mem_union_right _ ?_
          rw [hEchords_def]
          refine Finset.mem_biUnion.mpr ⟨τ, List.mem_toFinset.mpr hτ, ?_⟩
          rw [hCa_def]; exact Finset.mem_filter.mpr ⟨hcLk, (hChPsi c hcCh).2⟩
        · have hcPer : c ∈ perimOf τ := by
            by_contra hcNotPer
            have h0 := (hMult c hc2).2.2 hcCh hcNotPer
            omega
          rw [hPerim_def] at hcPer
          rcases Finset.mem_biUnion.mp hcPer with ⟨e, heFlt, hcFib⟩
          refine Finset.mem_union_left _ ?_
          rw [hEperim_def]
          exact Finset.mem_biUnion.mpr ⟨e, (Finset.mem_filter.mp heFlt).1, hcFib⟩
      · intro hcU
        rcases Finset.mem_union.mp hcU with hcPer | hcCh
        · rw [hEperim_def] at hcPer
          rcases Finset.mem_biUnion.mp hcPer with ⟨e, heLk, hcFib⟩
          obtain ⟨_, _, hcProps⟩ := hEdgeFibProps heLk
          have hc2 : c.card = 2 := (hcProps c hcFib).1
          have heLk' := heLk; rw [hLE₀_def] at heLk'
          rcases (Finset.mem_filter.mp heLk').2.2 with ⟨τ, hτ, heτ⟩
          obtain ⟨_, _, _, _, _, _, _, hMult⟩ := hEmitSpec hτ
          have hcPerτ : c ∈ perimOf τ := by
            rw [hPerim_def]
            exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heLk, heτ⟩, hcFib⟩
          have h1 : ((emit2D τ).filter (fun σ => decide (c ⊆ σ))).length = 1 :=
            (hMult c hc2).2.1 hcPerτ
          obtain ⟨σ, hσFlt⟩ := List.exists_mem_of_length_pos (by rw [h1]; omega)
          rw [List.mem_filter, decide_eq_true_eq] at hσFlt
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, σ, ?_, hσFlt.2⟩
          rw [hFlat]; exact List.mem_flatMap.mpr ⟨τ, hτ, hσFlt.1⟩
        · rw [hEchords_def] at hcCh
          rcases Finset.mem_biUnion.mp hcCh with ⟨τ, _, hcCa⟩
          rw [hCa_def] at hcCa
          exact (Finset.mem_filter.mp hcCa).1
    have hPerimCard : E_perim.card = lkEdgesSet₀.card + E_sub.card := by
      have hDisjFib : (lkEdgesSet₀ : Set (Finset (Fin K'.n))).PairwiseDisjoint edgeFib := by
        intro e₁ he₁ e₂ he₂ hne
        change Disjoint (edgeFib e₁) (edgeFib e₂)
        rw [Finset.disjoint_left]
        intro c hc₁ hc₂
        have h1 : ψ c = e₁ := ((hEdgeFibProps he₁).2.2 c hc₁).2.2
        have h2 : ψ c = e₂ := ((hEdgeFibProps he₂).2.2 c hc₂).2.2
        exact hne (h1.symm.trans h2)
      rw [hEperim_def, Finset.card_biUnion hDisjFib]
      have hEach : ∀ e ∈ lkEdgesSet₀, (edgeFib e).card = 1 + (if e ∈ E_sub then 1 else 0) := by
        intro e he
        rw [(hEdgeFibProps he).2.1]
        split_ifs <;> rfl
      rw [Finset.sum_congr rfl hEach, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one, ← Finset.card_filter]
      have hFltEq : lkEdgesSet₀.filter (fun e => e ∈ E_sub) = E_sub := by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hSsubSubLk h, h⟩⟩
      rw [hFltEq]
    have hChordsCard : E_chords.card = ∑ τ ∈ lkTris₀.toFinset, (S_sub τ).card := by
      have hDisjCa : (lkTris₀.toFinset : Set (Finset (Fin K'.n))).PairwiseDisjoint C_a := by
        intro τ₁ _ τ₂ _ hne
        change Disjoint (C_a τ₁) (C_a τ₂)
        rw [Finset.disjoint_left]
        intro c hc₁ hc₂
        rw [hCa_def] at hc₁ hc₂
        exact hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)
      rw [hEchords_def, Finset.card_biUnion hDisjCa]
      exact Finset.sum_congr rfl hCaCard
    have hDisjEdges : Disjoint E_perim E_chords := by
      rw [Finset.disjoint_left]
      intro c hcPer hcCh
      rw [hEperim_def] at hcPer
      rw [hEchords_def] at hcCh
      rcases Finset.mem_biUnion.mp hcPer with ⟨e, heLk, hcFib⟩
      rcases Finset.mem_biUnion.mp hcCh with ⟨τ, hτFin, hcCa⟩
      rw [hCa_def] at hcCa
      have heLk' := heLk; rw [hLE₀_def] at heLk'
      have h1 : (ψ c).card = 2 := by
        rw [((hEdgeFibProps heLk).2.2 c hcFib).2.2]
        exact (Finset.mem_filter.mp heLk').2.1
      have h2 : (ψ c).card = 3 := by
        rw [(Finset.mem_filter.mp hcCa).2]
        exact (hTri₀Props (List.mem_toFinset.mp hτFin)).1
      omega
    have hEdgesCard : lkEdgesSet.card =
        lkEdgesSet₀.card + E_sub.card + ∑ τ ∈ lkTris₀.toFinset, (S_sub τ).card := by
      rw [hEdgesEq, Finset.card_union_of_disjoint hDisjEdges, hPerimCard, hChordsCard]
    rw [hVertsCard, hEdgesCard, hTrisLen]
    omega
  
  refine ⟨hConnV, ?_, ?_⟩
  · intro hBdryV
    rw [hEulerEq]
    exact hChi₀Bdry (hBdryEquiv.mp hBdryV)
  · intro hNotBdryV
    rw [hEulerEq]
    exact hChi₀Int (fun hBdryK => hNotBdryV (hBdryEquiv.mpr hBdryK))

