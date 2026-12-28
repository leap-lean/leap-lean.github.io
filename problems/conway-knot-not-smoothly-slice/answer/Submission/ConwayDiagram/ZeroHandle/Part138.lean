import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2epm_excised_man3_links_and_chordlessness : (∀ (K : ZHCombMan3),
      IsFC1CombMan3 K →
      ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
        (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
        s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b) →
    (∀ (N : ℕ) (ori₁ ori₂ : List (Fin N × Fin N × Fin N)),
      let T₁ := ori₁.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N)))
      let T₂ := ori₂.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N)))
      IsCut2EPMSurf2OpenOrientPatch N ori₁ →
      IsCut2EPMSurf2OpenOrientPatch N ori₂ →
      (((surf2Verts N T₁).card : ℤ) - ((surf2Edges N T₁).card : ℤ) + (T₁.length : ℤ)) +
      (((surf2Verts N T₂).card : ℤ) - ((surf2Edges N T₂).card : ℤ) + (T₂.length : ℤ)) = 2 →
      IsCombDisk2 N T₁ ∧ IsCombDisk2 N T₂) →
    ∀ (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ),
      IsFC1CombMan3 K' →
      (∃ v₀ : Fin K'.n, v₀ ∉ C'₂) →
      (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₂)) →
      (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
        ∀ b ∈ (zhTetFinset t \ C'₂) ∩ cut2epmBdryVerts K',
          ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ (zhTetFinset t ∩ C'₂) ∪ {b} ⊆ f_b) →
      IsCut2EPMBisectSpec K' C'₂ h' c₁ δ →
      let M₂ := cut2epmCutMan3 K' C'₂
      let r := cut2epmRExt K' C'₂
      IsFC1CombMan3 M₂ ∧
      (∀ F : Finset (Fin M₂.n), M₂.isBdryFace F ↔
        let F_bis := F.image (fun j => (r.symm j).1)
        F.card = 3 ∧
        ((F_bis ⊆ cut2epmVLid K' C'₂ ∧ ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, F_bis ⊆ zhTetFinset τ) ∨
         (¬ (F_bis ⊆ cut2epmVLid K' C'₂) ∧ (cut2epmBisMan K' C'₂).isBdryFace F_bis))) :=
by
  
  
  
  
  have h_mod1 :
      (∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
        Set.InjOn g (surf2Verts n tris) →
        let tris' := tris.map (fun f => f.image g)
        ((IsClosedCombSurf2 n tris ∧
          IsSimpleGraphConn (surf2Verts n tris) tris ∧
          ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
          IsClosedCombSurf2 m tris' ∧
          IsSimpleGraphConn (surf2Verts m tris') tris' ∧
          ((surf2Verts m tris').card : ℤ) - ((surf2Edges m tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧
        (IsCombDisk2 n tris → IsCombDisk2 m tris')) ∧
      (∀ (N : ℕ) (tris : List (Finset (Fin N))) (v : Fin N),
        IsCombDisk2 N tris →
        (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
        ((surf2BdryEdges N tris).filter (fun e => v ∈ e)).card = 2) ∧
      (∀ (N : ℕ) (E_sub : List (Finset (Fin N))),
        E_sub.Nodup →
        (∀ s ∈ E_sub, s.card = 2) →
        let V_sub := Finset.univ.filter (fun u : Fin N => ∃ s ∈ E_sub, u ∈ s)
        (∀ u ∈ V_sub,
          (E_sub.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (E_sub.filter (fun s => decide (u ∈ s))).length = 2) →
        Even (V_sub.filter (fun u => (E_sub.filter (fun s => decide (u ∈ s))).length = 1)).card) ∧
      (∀ (N : ℕ) (E_glob E_sub : List (Finset (Fin N))),
        E_glob.Nodup →
        (∀ s ∈ E_glob, s.card = 2) →
        E_sub.Sublist E_glob →
        let V_glob := Finset.univ.filter (fun u : Fin N => ∃ s ∈ E_glob, u ∈ s)
        let V_sub := Finset.univ.filter (fun u : Fin N => ∃ s ∈ E_sub, u ∈ s)
        IsSimpleGraphConn V_glob E_glob →
        (∀ u ∈ V_glob, (E_glob.filter (fun s => decide (u ∈ s))).length ≤ 2) →
        (∀ u ∈ V_sub,
          (E_sub.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (E_sub.filter (fun s => decide (u ∈ s))).length = 2) →
        (V_sub.filter (fun u => (E_sub.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
        IsSimpleGraphConn V_sub E_sub) := by
    have hRelabel : ∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
        Set.InjOn g (surf2Verts n tris) →
        let tris' := tris.map (fun f => f.image g)
        ((IsClosedCombSurf2 n tris ∧
          IsSimpleGraphConn (surf2Verts n tris) tris ∧
          ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
          IsClosedCombSurf2 m tris' ∧
          IsSimpleGraphConn (surf2Verts m tris') tris' ∧
          ((surf2Verts m tris').card : ℤ) - ((surf2Edges m tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧
        (IsCombDisk2 n tris → IsCombDisk2 m tris') := by
      intro n m tris g hg
      let V := surf2Verts n tris
      let tris' := tris.map (fun f => f.image g)
      change ((IsClosedCombSurf2 n tris ∧
          IsSimpleGraphConn (surf2Verts n tris) tris ∧
          ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
          IsClosedCombSurf2 m tris' ∧
          IsSimpleGraphConn (surf2Verts m tris') tris' ∧
          ((surf2Verts m tris').card : ℤ) - ((surf2Edges m tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧
        (IsCombDisk2 n tris → IsCombDisk2 m tris')
      have hTriSub : ∀ f ∈ tris, f ⊆ V := by
        intro f hf x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hx⟩
      have hSubIff : ∀ {A B : Finset (Fin n)}, A ⊆ V → B ⊆ V →
          (A.image g ⊆ B.image g ↔ A ⊆ B) := by
        intro A B hA hB
        constructor
        · intro hSub x hx
          rcases Finset.mem_image.mp (hSub (Finset.mem_image_of_mem g hx)) with ⟨y, hy, hgy⟩
          exact hg (hB hy) (hA hx) hgy ▸ hy
        · exact Finset.image_subset_image
      have hEqIff : ∀ {A B : Finset (Fin n)}, A ⊆ V → B ⊆ V →
          (A.image g = B.image g ↔ A = B) := by
        intro A B hA hB
        constructor
        · intro hEq
          exact Finset.Subset.antisymm
            ((hSubIff hA hB).mp hEq.le) ((hSubIff hB hA).mp hEq.ge)
        · intro hEq; rw [hEq]
      have hMemIff : ∀ {v : Fin n} {B : Finset (Fin n)}, v ∈ V → B ⊆ V →
          (g v ∈ B.image g ↔ v ∈ B) := by
        intro v B hv hB
        have h1 : ({v} : Finset (Fin n)) ⊆ V := Finset.singleton_subset_iff.mpr hv
        simpa using hSubIff h1 hB
      have hSdiffImg : ∀ {v : Fin n} {f : Finset (Fin n)}, v ∈ V → f ⊆ V →
          (f.image g) \ {g v} = (f \ {v}).image g := by
        intro v f hv hf
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hne⟩
          refine ⟨x, ⟨hx, fun hxv => hne (congrArg g hxv)⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩
          refine ⟨⟨x, hx, rfl⟩, fun hEq => hxv (hg (hf hx) hv hEq)⟩
      have hVertsEq : surf2Verts m tris' = V.image g := by
        ext y
        simp only [surf2Verts, tris', V, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨f', ⟨f, hf, rfl⟩, hy⟩
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact ⟨x, ⟨f, hf, hx⟩, rfl⟩
        · rintro ⟨x, ⟨f, hf, hx⟩, rfl⟩
          exact ⟨f.image g, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem g hx⟩
      have hVertsCard : (surf2Verts m tris').card = V.card := by
        rw [hVertsEq]; exact Finset.card_image_of_injOn hg
      have hMultEq : ∀ {e : Finset (Fin n)}, e ⊆ V →
          (tris'.filter (fun f' => decide (e.image g ⊆ f'))).length =
          (tris.filter (fun f => decide (e ⊆ f))).length := by
        intro e he
        dsimp only [tris']
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun f hf => ?_
        simp only [Function.comp_apply, decide_eq_decide]
        exact hSubIff he (hTriSub f hf)
      have hEdgeSub : ∀ e ∈ surf2Edges n tris, e ⊆ V := by
        intro e he
        rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf, hef⟩
        exact Finset.Subset.trans hef (hTriSub f hf)
      have hEdgesEq : surf2Edges m tris' = (surf2Edges n tris).image (fun e => e.image g) := by
        ext e'
        simp only [Finset.mem_image]
        constructor
        · intro he'
          rcases Finset.mem_filter.mp he' with ⟨_, he'2, f', hf', he'f'⟩
          rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
          let e : Finset (Fin n) := f.filter (fun x => g x ∈ e')
          have hef : e ⊆ f := Finset.filter_subset _ _
          have heV : e ⊆ V := Finset.Subset.trans hef (hTriSub f hf)
          have hImg : e.image g = e' := by
            ext y
            simp only [e, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨x, ⟨_, hgx⟩, rfl⟩; exact hgx
            · intro hy
              rcases Finset.mem_image.mp (he'f' hy) with ⟨x, hx, rfl⟩
              exact ⟨x, ⟨hx, hy⟩, rfl⟩
          have he2 : e.card = 2 := by
            have hc : (e.image g).card = e.card := Finset.card_image_of_injOn (hg.mono heV)
            rw [hImg] at hc; exact hc.symm.trans he'2
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, f, hf, hef⟩, hImg⟩
        · rintro ⟨e, he, rfl⟩
          rcases Finset.mem_filter.mp he with ⟨_, he2, f, hf, hef⟩
          have heV : e ⊆ V := Finset.Subset.trans hef (hTriSub f hf)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, f.image g,
            List.mem_map_of_mem hf, Finset.image_subset_image hef⟩
          rw [Finset.card_image_of_injOn (hg.mono heV)]; exact he2
      have hEdgesInj : Set.InjOn (fun e : Finset (Fin n) => e.image g) (surf2Edges n tris) :=
        fun e₁ he₁ e₂ he₂ hEq => (hEqIff (hEdgeSub e₁ he₁) (hEdgeSub e₂ he₂)).mp hEq
      have hEdgesCard : (surf2Edges m tris').card = (surf2Edges n tris).card := by
        rw [hEdgesEq]; exact Finset.card_image_of_injOn hEdgesInj
      have hBdryEdgesEq : surf2BdryEdges m tris' =
          (surf2BdryEdges n tris).image (fun e => e.image g) := by
        ext e'
        simp only [surf2BdryEdges, Finset.mem_filter, hEdgesEq, Finset.mem_image]
        constructor
        · rintro ⟨⟨e, he, rfl⟩, hlen⟩
          rw [hMultEq (hEdgeSub e he)] at hlen
          exact ⟨e, ⟨he, hlen⟩, rfl⟩
        · rintro ⟨e, ⟨he, hlen⟩, rfl⟩
          refine ⟨⟨e, he, rfl⟩, ?_⟩
          rw [hMultEq (hEdgeSub e he)]; exact hlen
      have hRTPushList : ∀ (C : List (Finset (Fin n))) {u v : Fin n},
          Relation.ReflTransGen (fun a b => ∃ c ∈ C, a ∈ c ∧ b ∈ c) u v →
          Relation.ReflTransGen (fun a' b' => ∃ c' ∈ C.map (fun c => c.image g), a' ∈ c' ∧ b' ∈ c')
            (g u) (g v) := by
        intro C u v hRT
        induction hRT with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hStep ih =>
          rcases hStep with ⟨c, hc, ha, hb⟩
          exact Relation.ReflTransGen.tail ih
            ⟨c.image g, List.mem_map_of_mem hc,
              Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb⟩
      have hConnPush : ∀ (W : Finset (Fin n)) (C : List (Finset (Fin n))),
          IsSimpleGraphConn W C →
          IsSimpleGraphConn (W.image g) (C.map (fun c => c.image g)) := by
        rintro W C ⟨hW_ne, hW_conn⟩
        refine ⟨hW_ne.image g, ?_⟩
        intro u' hu' v' hv'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        exact hRTPushList C (hW_conn u hu v hv)
      have hLkSetup : ∀ v ∈ V,
          let lkE := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
          let lkE' := (tris'.filter (fun f' => decide (g v ∈ f'))).map (fun f' => f' \ {g v})
          let lkV' := Finset.univ.filter (fun u' => ∃ s' ∈ lkE', u' ∈ s')
          lkV ⊆ V ∧
          lkE' = lkE.map (fun s => s.image g) ∧
          lkV' = lkV.image g ∧
          (∀ u ∈ lkV,
            (lkE'.filter (fun s' => decide (g u ∈ s'))).length =
            (lkE.filter (fun s => decide (u ∈ s))).length) := by
        intro v hv lkE lkV lkE' lkV'
        have hSub_lkE : ∀ s ∈ lkE, s ⊆ V := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_flt, rfl⟩
          exact Finset.Subset.trans Finset.sdiff_subset (hTriSub f (List.mem_filter.mp hf_flt).1)
        have hSub_lkV : lkV ⊆ V := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
          exact hSub_lkE s hs hus
        have hEq_lkE : lkE' = lkE.map (fun s => s.image g) := by
          dsimp only [lkE', lkE, tris']
          rw [List.filter_map, List.map_map, List.map_map]
          have hFlt : tris.filter ((fun f' => decide (g v ∈ f')) ∘ (fun f => f.image g)) =
              tris.filter (fun f => decide (v ∈ f)) := by
            refine List.filter_congr fun f hf => ?_
            simp only [Function.comp_apply, decide_eq_decide]
            exact hMemIff hv (hTriSub f hf)
          rw [hFlt]
          refine List.map_congr_left fun f hf_flt => ?_
          simp only [Function.comp_apply]
          exact hSdiffImg hv (hTriSub f (List.mem_filter.mp hf_flt).1)
        have hEq_lkV : lkV' = lkV.image g := by
          ext y
          simp only [lkV', lkV, hEq_lkE, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_map, Finset.mem_image]
          constructor
          · rintro ⟨s', ⟨s, hs, rfl⟩, hy⟩
            rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
            exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
          · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
            exact ⟨s.image g, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem g hu⟩
        have hDeg : ∀ u ∈ lkV,
            (lkE'.filter (fun s' => decide (g u ∈ s'))).length =
            (lkE.filter (fun s => decide (u ∈ s))).length := by
          intro u hu
          rw [hEq_lkE, List.filter_map, List.length_map]
          congr 1
          refine List.filter_congr fun s hs => ?_
          simp only [Function.comp_apply, decide_eq_decide]
          exact hMemIff (hSub_lkV hu) (hSub_lkE s hs)
        exact ⟨hSub_lkV, hEq_lkE, hEq_lkV, hDeg⟩
      constructor
      · rintro ⟨⟨hne, hnodup, hcard3, hedge2, hlk⟩, hconn, heuler⟩
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · intro hnil; exact hne (List.map_eq_nil_iff.mp hnil)
        · exact hnodup.map_on fun f₁ hf₁ f₂ hf₂ hEq =>
            (hEqIff (hTriSub f₁ hf₁) (hTriSub f₂ hf₂)).mp hEq
        · intro f' hf'
          rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
          rw [Finset.card_image_of_injOn (hg.mono (hTriSub f hf))]; exact hcard3 f hf
        · intro e' he'
          rw [hEdgesEq] at he'
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          rw [hMultEq (hEdgeSub e he)]; exact hedge2 e he
        · intro v' hv'
          rw [hVertsEq] at hv'
          rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
          obtain ⟨_, hEq_lkE, hEq_lkV, hDeg⟩ := hLkSetup v hv
          obtain ⟨hLkConn, hLkDeg2⟩ := hlk v hv
          let lkE := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
          let lkE' := (tris'.filter (fun f' => decide (g v ∈ f'))).map (fun f' => f' \ {g v})
          let lkV' := Finset.univ.filter (fun u' => ∃ s' ∈ lkE', u' ∈ s')
          change IsSimpleGraphConn lkV' lkE' ∧
            ∀ u' ∈ lkV', (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 2
          have hEq_lkE' : lkE' = lkE.map (fun s => s.image g) := hEq_lkE
          have hEq_lkV' : lkV' = lkV.image g := hEq_lkV
          refine ⟨?_, ?_⟩
          · rw [hEq_lkE', hEq_lkV']; exact hConnPush lkV lkE hLkConn
          · intro u' hu'
            rw [hEq_lkV'] at hu'
            rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
            have hDegU : (lkE'.filter (fun s' => decide (g u ∈ s'))).length =
                (lkE.filter (fun s => decide (u ∈ s))).length := hDeg u hu
            rw [hDegU]; exact hLkDeg2 u hu
        · rw [hVertsEq]; exact hConnPush V tris hconn
        · rw [hVertsCard, hEdgesCard, List.length_map]; exact heuler
      · rintro ⟨hne, hnodup, hcard3, hedge12, hlk, hconn, hbdry_ne, hbdry_conn, heuler⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hnil; exact hne (List.map_eq_nil_iff.mp hnil)
        · exact hnodup.map_on fun f₁ hf₁ f₂ hf₂ hEq =>
            (hEqIff (hTriSub f₁ hf₁) (hTriSub f₂ hf₂)).mp hEq
        · intro f' hf'
          rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
          rw [Finset.card_image_of_injOn (hg.mono (hTriSub f hf))]; exact hcard3 f hf
        · intro e' he'
          rw [hEdgesEq] at he'
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          rw [hMultEq (hEdgeSub e he)]; exact hedge12 e he
        · intro v' hv'
          rw [hVertsEq] at hv'
          rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
          obtain ⟨hSub_lkV, hEq_lkE, hEq_lkV, hDeg⟩ := hLkSetup v hv
          obtain ⟨hLkConn, hLkBdry, hLkInt⟩ := hlk v hv
          have hBdryVertIff : (∃ e' ∈ surf2BdryEdges m tris', g v ∈ e') ↔
              (∃ e ∈ surf2BdryEdges n tris, v ∈ e) := by
            rw [hBdryEdgesEq]; simp only [Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨e, he, rfl⟩, hgv⟩
              exact ⟨e, he, (hMemIff hv (hEdgeSub e (Finset.mem_of_mem_filter e he))).mp hgv⟩
            · rintro ⟨e, he, hve⟩
              exact ⟨e.image g, ⟨e, he, rfl⟩, Finset.mem_image_of_mem g hve⟩
          let lkE := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
          let lkE' := (tris'.filter (fun f' => decide (g v ∈ f'))).map (fun f' => f' \ {g v})
          let lkV' := Finset.univ.filter (fun u' => ∃ s' ∈ lkE', u' ∈ s')
          change IsSimpleGraphConn lkV' lkE' ∧
            ((∃ e' ∈ surf2BdryEdges m tris', g v ∈ e') →
              (lkV'.filter (fun u' => (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
              ∀ u' ∈ lkV',
                (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
                (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
            ((¬ ∃ e' ∈ surf2BdryEdges m tris', g v ∈ e') →
              ∀ u' ∈ lkV', (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 2)
          have hEq_lkE' : lkE' = lkE.map (fun s => s.image g) := hEq_lkE
          have hEq_lkV' : lkV' = lkV.image g := hEq_lkV
          refine ⟨?_, ?_, ?_⟩
          · rw [hEq_lkE', hEq_lkV']; exact hConnPush lkV lkE hLkConn
          · intro hB'
            obtain ⟨hCard2, hDeg12⟩ := hLkBdry (hBdryVertIff.mp hB')
            refine ⟨?_, ?_⟩
            · have hFltEq : lkV'.filter (fun u' =>
                  (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
                (lkV.filter (fun u =>
                  (lkE.filter (fun s => decide (u ∈ s))).length = 1)).image g := by
                ext y; simp only [Finset.mem_filter, Finset.mem_image]
                constructor
                · rintro ⟨hy_lkV', h1⟩
                  rw [hEq_lkV'] at hy_lkV'
                  rcases Finset.mem_image.mp hy_lkV' with ⟨u, hu, rfl⟩
                  have hDegU : (lkE'.filter (fun s' => decide (g u ∈ s'))).length =
                      (lkE.filter (fun s => decide (u ∈ s))).length := hDeg u hu
                  rw [hDegU] at h1; exact ⟨u, ⟨hu, h1⟩, rfl⟩
                · rintro ⟨u, ⟨hu, h1⟩, rfl⟩
                  have hgu_lkV' : g u ∈ lkV' := by
                    rw [hEq_lkV']; exact Finset.mem_image_of_mem g hu
                  have hDegU : (lkE'.filter (fun s' => decide (g u ∈ s'))).length =
                      (lkE.filter (fun s => decide (u ∈ s))).length := hDeg u hu
                  exact ⟨hgu_lkV', hDegU.trans h1⟩
              rw [hFltEq, Finset.card_image_of_injOn
                (hg.mono (Finset.Subset.trans (Finset.filter_subset _ _) hSub_lkV))]
              exact hCard2
            · intro u' hu'
              have hu'_img : u' ∈ lkV.image g := hEq_lkV ▸ hu'
              rcases Finset.mem_image.mp hu'_img with ⟨u, hu, rfl⟩
              have hDegU : (lkE'.filter (fun s' => decide (g u ∈ s'))).length =
                  (lkE.filter (fun s => decide (u ∈ s))).length := hDeg u hu
              rw [hDegU]; exact hDeg12 u hu
          · intro hnB' u' hu'
            have hnB : ¬ ∃ e ∈ surf2BdryEdges n tris, v ∈ e := fun h => hnB' (hBdryVertIff.mpr h)
            have hu'_img : u' ∈ lkV.image g := hEq_lkV ▸ hu'
            rcases Finset.mem_image.mp hu'_img with ⟨u, hu, rfl⟩
            have hDegU : (lkE'.filter (fun s' => decide (g u ∈ s'))).length =
                (lkE.filter (fun s => decide (u ∈ s))).length := hDeg u hu
            rw [hDegU]; exact hLkInt hnB u hu
        · rw [hVertsEq]; exact hConnPush V tris hconn
        · rw [hBdryEdgesEq]; exact hbdry_ne.image _
        · have hRTPushBdry : ∀ {a b : Fin n},
              Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges n tris, x ∈ e ∧ y ∈ e) a b →
              Relation.ReflTransGen (fun x' y' => ∃ e' ∈ surf2BdryEdges m tris', x' ∈ e' ∧ y' ∈ e')
                (g a) (g b) := by
            intro a b hRT
            induction hRT with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hStep ih =>
              rcases hStep with ⟨e, he, ha, hb⟩
              refine Relation.ReflTransGen.tail ih ⟨e.image g, ?_,
                Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb⟩
              rw [hBdryEdgesEq]; exact Finset.mem_image_of_mem _ he
          intro u' ⟨e₁', he₁', hu'⟩ v' ⟨e₂', he₂', hv'⟩
          rw [hBdryEdgesEq] at he₁' he₂'
          rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
          rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
          rcases Finset.mem_image.mp hu' with ⟨u, hue₁, rfl⟩
          rcases Finset.mem_image.mp hv' with ⟨v, hve₂, rfl⟩
          exact hRTPushBdry (hbdry_conn u ⟨e₁, he₁, hue₁⟩ v ⟨e₂, he₂, hve₂⟩)
        · rw [hVertsCard, hEdgesCard, List.length_map]; exact heuler

    have hBdryDeg2 : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (v : Fin N),
        IsCombDisk2 N tris →
        (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
        ((surf2BdryEdges N tris).filter (fun e => v ∈ e)).card = 2 := by
      intro N tris v hDisk hBdryV
      rcases hBdryV with ⟨e₀, he₀, hve₀⟩
      have hv_verts : v ∈ surf2Verts N tris := by
        rcases (Finset.mem_filter.mp (Finset.mem_of_mem_filter e₀ he₀)).2.2 with ⟨f, hf, hef⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf, hef hve₀⟩
      obtain ⟨_, hLkBdry, _⟩ := hDisk.2.2.2.2.1 v hv_verts
      obtain ⟨hCard2, _⟩ := hLkBdry ⟨e₀, he₀, hve₀⟩
      let lkE := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      let D1 := lkV.filter (fun u => (lkE.filter (fun s => decide (u ∈ s))).length = 1)
      have hNeV : ∀ u ∈ lkV, u ≠ v := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
        rcases List.mem_map.mp hs with ⟨f, _, rfl⟩
        exact (Finset.mem_sdiff.mp hus).2 |> Finset.notMem_singleton.mp
      have hMultPair : ∀ u : Fin N, u ≠ v →
          (lkE.filter (fun s => decide (u ∈ s))).length =
          (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
        intro u huv
        dsimp only [lkE]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr fun f _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hu_sdiff, hvf⟩ x hx
          rcases Finset.mem_insert.mp hx with rfl | hxu
          · exact hvf
          · rw [Finset.mem_singleton.mp hxu]; exact (Finset.mem_sdiff.mp hu_sdiff).1
        · intro hSub
          exact ⟨Finset.mem_sdiff.mpr ⟨hSub (by simp), Finset.notMem_singleton.mpr huv⟩,
            hSub (by simp)⟩
      have hEqImg : (surf2BdryEdges N tris).filter (fun e => v ∈ e) =
          D1.image (fun u => ({v, u} : Finset (Fin N))) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_image, D1, lkV]
        constructor
        · rintro ⟨he_bdry, hve⟩
          rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, hlen1⟩
          have he2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
          have h1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve]; omega
          rcases Finset.card_eq_one.mp h1 with ⟨u, hu_eq⟩
          have hu_mem_erase : u ∈ e.erase v := hu_eq ▸ Finset.mem_singleton_self u
          have huv : u ≠ v := (Finset.mem_erase.mp hu_mem_erase).1
          have he_eq : ({v, u} : Finset (Fin N)) = e := by rw [← hu_eq, Finset.insert_erase hve]
          have hMult1 : (lkE.filter (fun s => decide (u ∈ s))).length = 1 := by
            rw [hMultPair u huv, he_eq]; exact hlen1
          have hu_lk : ∃ s ∈ lkE, u ∈ s := by
            have hne : lkE.filter (fun s => decide (u ∈ s)) ≠ [] := by
              intro hnil; rw [hnil] at hMult1; simp at hMult1
            rcases List.exists_mem_of_ne_nil _ hne with ⟨s, hs⟩
            exact ⟨s, (List.mem_filter.mp hs).1, of_decide_eq_true (List.mem_filter.mp hs).2⟩
          exact ⟨u, ⟨⟨Finset.mem_univ u, hu_lk⟩, hMult1⟩, he_eq⟩
        · rintro ⟨u, ⟨hu_lkV, hMult1⟩, rfl⟩
          have huv : u ≠ v := hNeV u (Finset.mem_filter.mpr hu_lkV)
          have hTri1 : (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length = 1 := by
            rw [← hMultPair u huv]; exact hMult1
          have hExTri : ∃ f ∈ tris, ({v, u} : Finset (Fin N)) ⊆ f := by
            have hne : tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f)) ≠ [] := by
              intro hnil; rw [hnil] at hTri1; simp at hTri1
            rcases List.exists_mem_of_ne_nil _ hne with ⟨f, hf⟩
            exact ⟨f, (List.mem_filter.mp hf).1, of_decide_eq_true (List.mem_filter.mp hf).2⟩
          refine ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, hExTri⟩, hTri1⟩,
            by simp⟩
      have hInjD1 : Set.InjOn (fun u : Fin N => ({v, u} : Finset (Fin N))) D1 := by
        intro u₁ hu₁ u₂ _ hEq
        dsimp only at hEq
        have hu₁v : u₁ ≠ v := hNeV u₁ (Finset.mem_of_mem_filter u₁ hu₁)
        have hmem : u₁ ∈ ({v, u₂} : Finset (Fin N)) := by rw [← hEq]; simp
        rcases Finset.mem_insert.mp hmem with rfl | h2
        · exact absurd rfl hu₁v
        · exact Finset.mem_singleton.mp h2
      rw [hEqImg, Finset.card_image_of_injOn hInjD1]; exact hCard2

    have hParity : ∀ (N : ℕ) (E_sub : List (Finset (Fin N))),
        E_sub.Nodup →
        (∀ s ∈ E_sub, s.card = 2) →
        let V_sub := Finset.univ.filter (fun u : Fin N => ∃ s ∈ E_sub, u ∈ s)
        (∀ u ∈ V_sub,
          (E_sub.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (E_sub.filter (fun s => decide (u ∈ s))).length = 2) →
        Even (V_sub.filter (fun u => (E_sub.filter (fun s => decide (u ∈ s))).length = 1)).card := by
      intro N E_sub hNodup hCard2 V_sub hDeg12
      let deg : Fin N → ℕ := fun u => (E_sub.filter (fun s => decide (u ∈ s))).length
      let V1 := V_sub.filter (fun u => deg u = 1)
      let V2 := V_sub.filter (fun u => deg u = 2)
      have hDisj : Disjoint V1 V2 := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have h1 : deg u = 1 := (Finset.mem_filter.mp hu1).2
        have h2 : deg u = 2 := (Finset.mem_filter.mp hu2).2; omega
      have hUnion : V1 ∪ V2 = V_sub := by
        ext u; simp only [V1, V2, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by rcases h with ⟨hu, _⟩ | ⟨hu, _⟩ <;> exact hu,
          fun hu => by rcases hDeg12 u hu with h1 | h2; exact Or.inl ⟨hu, h1⟩; exact Or.inr ⟨hu, h2⟩⟩
      have hSumLHS : ∑ u ∈ V_sub, deg u = V1.card + 2 * V2.card := by
        rw [← hUnion, Finset.sum_union hDisj]
        have hS1 : ∑ u ∈ V1, deg u = V1.card := by
          calc ∑ u ∈ V1, deg u = ∑ _u ∈ V1, 1 :=
                Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
            _ = V1.card := by simp
        have hS2 : ∑ u ∈ V2, deg u = 2 * V2.card := by
          calc ∑ u ∈ V2, deg u = ∑ _u ∈ V2, 2 :=
                Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
            _ = V2.card * 2 := by simp
            _ = 2 * V2.card := Nat.mul_comm _ _
        rw [hS1, hS2]
      have hDegToCard : ∀ u : Fin N, deg u = ∑ s ∈ E_sub.toFinset, if u ∈ s then 1 else 0 := by
        intro u
        have hN_flt : (E_sub.filter (fun s => decide (u ∈ s))).Nodup := hNodup.filter _
        have hToFin : (E_sub.filter (fun s => decide (u ∈ s))).toFinset =
            E_sub.toFinset.filter (fun s => u ∈ s) := by ext s; simp
        calc deg u
            = (E_sub.filter (fun s => decide (u ∈ s))).toFinset.card :=
              (List.toFinset_card_of_nodup hN_flt).symm
          _ = (E_sub.toFinset.filter (fun s => u ∈ s)).card := by rw [hToFin]
          _ = ∑ s ∈ E_sub.toFinset, if u ∈ s then 1 else 0 := Finset.card_filter _ _
      have hSumRHS : ∑ u ∈ V_sub, deg u = 2 * E_sub.toFinset.card := by
        calc ∑ u ∈ V_sub, deg u
            = ∑ u ∈ V_sub, ∑ s ∈ E_sub.toFinset, (if u ∈ s then 1 else 0) :=
              Finset.sum_congr rfl fun u _ => hDegToCard u
          _ = ∑ s ∈ E_sub.toFinset, ∑ u ∈ V_sub, (if u ∈ s then 1 else 0) := Finset.sum_comm
          _ = ∑ s ∈ E_sub.toFinset, 2 := by
              refine Finset.sum_congr rfl fun s hs => ?_
              have hs_mem : s ∈ E_sub := List.mem_toFinset.mp hs
              rw [← Finset.card_filter]
              have hFltS : V_sub.filter (fun u => u ∈ s) = s := by
                ext u; simp only [V_sub, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => h.2, fun hus => ⟨⟨s, hs_mem, hus⟩, hus⟩⟩
              rw [hFltS]; exact hCard2 s hs_mem
          _ = E_sub.toFinset.card * 2 := by simp
          _ = 2 * E_sub.toFinset.card := Nat.mul_comm _ _
      refine ⟨E_sub.toFinset.card - V2.card, ?_⟩
      change V1.card = _; omega

    have hSubConn : ∀ (N : ℕ) (E_glob E_sub : List (Finset (Fin N))),
        E_glob.Nodup →
        (∀ s ∈ E_glob, s.card = 2) →
        E_sub.Sublist E_glob →
        let V_glob := Finset.univ.filter (fun u : Fin N => ∃ s ∈ E_glob, u ∈ s)
        let V_sub := Finset.univ.filter (fun u : Fin N => ∃ s ∈ E_sub, u ∈ s)
        IsSimpleGraphConn V_glob E_glob →
        (∀ u ∈ V_glob, (E_glob.filter (fun s => decide (u ∈ s))).length ≤ 2) →
        (∀ u ∈ V_sub,
          (E_sub.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (E_sub.filter (fun s => decide (u ∈ s))).length = 2) →
        (V_sub.filter (fun u => (E_sub.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
        IsSimpleGraphConn V_sub E_sub := by
      intro N E_glob E_sub hNodup_g hCard2_g hSub V_glob V_sub hConn_g hDegLe2_g hDeg12_s hCardV1
      have hNodup_s : E_sub.Nodup := hNodup_g.sublist hSub
      have hCard2_s : ∀ s ∈ E_sub, s.card = 2 := fun s hs => hCard2_g s (hSub.subset hs)
      have hVsub_sub : V_sub ⊆ V_glob := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hSub.subset hs, hus⟩
      let deg_s : Fin N → ℕ := fun u => (E_sub.filter (fun s => decide (u ∈ s))).length
      let V1 := V_sub.filter (fun u => deg_s u = 1)
      have hCardV1' : V1.card = 2 := hCardV1
      rcases Finset.card_eq_two.mp hCardV1' with ⟨x₁, x₂, _, hV1_eq⟩
      have hx₁_V1 : x₁ ∈ V1 := by rw [hV1_eq]; simp
      have hx₂_V1 : x₂ ∈ V1 := by rw [hV1_eq]; simp
      have hx₁_Vs : x₁ ∈ V_sub := (Finset.mem_filter.mp hx₁_V1).1
      let adj_s : Fin N → Fin N → Prop := fun a b => ∃ s ∈ E_sub, a ∈ s ∧ b ∈ s
      have hSymm : ∀ {a b : Fin N}, Relation.ReflTransGen adj_s a b →
          Relation.ReflTransGen adj_s b a := by
        intro a b h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hStep ih =>
          rcases hStep with ⟨s, hs, hc, hd⟩
          exact Relation.ReflTransGen.head ⟨s, hs, hd, hc⟩ ih
      let C_of : Fin N → Finset (Fin N) := fun y =>
        @Finset.filter (Fin N) (fun w => Relation.ReflTransGen adj_s y w) (Classical.decPred _) V_sub
      have hMemCof : ∀ {y w : Fin N}, w ∈ C_of y ↔ w ∈ V_sub ∧ Relation.ReflTransGen adj_s y w :=
        fun {y w} => @Finset.mem_filter (Fin N) _ (Classical.decPred _) V_sub w
      let E_of : Fin N → List (Finset (Fin N)) := fun y =>
        E_sub.filter (fun s => decide (s ⊆ C_of y))
      have hEdgeClosed : ∀ (y w : Fin N) (s : Finset (Fin N)),
          w ∈ C_of y → s ∈ E_sub → w ∈ s → s ⊆ C_of y := by
        intro y w s hw hs hws z hzs
        exact hMemCof.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, s, hs, hzs⟩,
          Relation.ReflTransGen.tail (hMemCof.mp hw).2 ⟨s, hs, hws, hzs⟩⟩
      have hDegComp : ∀ (y w : Fin N), w ∈ C_of y →
          ((E_of y).filter (fun s => decide (w ∈ s))) =
          (E_sub.filter (fun s => decide (w ∈ s))) := by
        intro y w hw
        dsimp only [E_of]; rw [List.filter_filter]
        refine List.filter_congr fun s hs => ?_
        by_cases hws : w ∈ s
        · simp [hws, hEdgeClosed y w s hw hs hws]
        · simp [hws]
      have hVertsComp : ∀ y ∈ V_sub,
          Finset.univ.filter (fun w : Fin N => ∃ s ∈ E_of y, w ∈ s) = C_of y := by
        intro y _; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_of]
        constructor
        · rintro ⟨s, hs_flt, hws⟩
          exact (of_decide_eq_true (List.mem_filter.mp hs_flt).2) hws
        · intro hw
          rcases (Finset.mem_filter.mp (hMemCof.mp hw).1).2 with ⟨s, hs, hws⟩
          exact ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true (hEdgeClosed y w s hw hs hws)⟩, hws⟩
      have hx₁_Cx₁ : x₁ ∈ C_of x₁ := hMemCof.mpr ⟨hx₁_Vs, Relation.ReflTransGen.refl⟩
      have hEven_Cx₁ : Even ((C_of x₁).filter (fun w => deg_s w = 1)).card := by
        have hP := hParity N (E_of x₁) (hNodup_s.filter _)
          (fun s hs => hCard2_s s (List.mem_filter.mp hs).1)
        dsimp only at hP; rw [hVertsComp x₁ hx₁_Vs] at hP
        have hDeg_Cx₁ : ∀ u ∈ C_of x₁,
            ((E_of x₁).filter (fun s => decide (u ∈ s))).length = 1 ∨
            ((E_of x₁).filter (fun s => decide (u ∈ s))).length = 2 := by
          intro u hu; rw [hDegComp x₁ u hu]; exact hDeg12_s u (hMemCof.mp hu).1
        have hEv := hP hDeg_Cx₁
        have hFltEq : (C_of x₁).filter (fun u =>
            ((E_of x₁).filter (fun s => decide (u ∈ s))).length = 1) =
            (C_of x₁).filter (fun w => deg_s w = 1) := by
          refine Finset.filter_congr fun u hu => ?_; rw [hDegComp x₁ u hu]
        rwa [hFltEq] at hEv
      have hx₂_Cx₁ : x₂ ∈ C_of x₁ := by
        let W1 := (C_of x₁).filter (fun w => deg_s w = 1)
        have hSubW1 : W1 ⊆ V1 := fun w hw =>
          Finset.mem_filter.mpr ⟨(hMemCof.mp (Finset.mem_filter.mp hw).1).1,
            (Finset.mem_filter.mp hw).2⟩
        have hx₁_W1 : x₁ ∈ W1 :=
          Finset.mem_filter.mpr ⟨hx₁_Cx₁, (Finset.mem_filter.mp hx₁_V1).2⟩
        have hPos : 1 ≤ W1.card := Finset.card_pos.mpr ⟨x₁, hx₁_W1⟩
        have hLe2 : W1.card ≤ 2 := hCardV1' ▸ Finset.card_le_card hSubW1
        rcases hEven_Cx₁ with ⟨k, hk⟩
        have hW1_card : W1.card = 2 := by change W1.card = k + k at hk; omega
        have hW1_eq : W1 = V1 := Finset.eq_of_subset_of_card_le hSubW1 (by omega)
        exact (Finset.mem_filter.mp (hW1_eq ▸ hx₂_V1)).1
      have hAllInCx₁ : ∀ y ∈ V_sub, y ∈ C_of x₁ := by
        intro y hy
        by_contra hny
        have hDeg2_Cy : ∀ w ∈ C_of y, deg_s w = 2 := by
          intro w hw
          have hw_Vs : w ∈ V_sub := (hMemCof.mp hw).1
          rcases hDeg12_s w hw_Vs with hd1 | hd2
          · exfalso
            have hw_V1 : w ∈ V1 := Finset.mem_filter.mpr ⟨hw_Vs, hd1⟩
            rw [hV1_eq] at hw_V1
            have hw_Cx₁ : w ∈ C_of x₁ := by
              rcases Finset.mem_insert.mp hw_V1 with rfl | hw2
              · exact hx₁_Cx₁
              · exact Finset.mem_singleton.mp hw2 ▸ hx₂_Cx₁
            exact hny (hMemCof.mpr ⟨hy, Relation.ReflTransGen.trans
              (hMemCof.mp hw_Cx₁).2 (hSymm (hMemCof.mp hw).2)⟩)
          · exact hd2
        have hGlobClosed : ∀ a b : Fin N, a ∈ C_of y →
            (∃ c ∈ E_glob, a ∈ c ∧ b ∈ c) → b ∈ C_of y := by
          rintro a b ha ⟨c, hc_g, hac, hbc⟩
          have ha_Vg : a ∈ V_glob := hVsub_sub (hMemCof.mp ha).1
          have hSub_flt : (E_sub.filter (fun s => decide (a ∈ s))).Sublist
              (E_glob.filter (fun s => decide (a ∈ s))) := hSub.filter _
          have hLenLe : (E_glob.filter (fun s => decide (a ∈ s))).length ≤
              (E_sub.filter (fun s => decide (a ∈ s))).length := by
            calc (E_glob.filter (fun s => decide (a ∈ s))).length ≤ 2 := hDegLe2_g a ha_Vg
              _ = deg_s a := (hDeg2_Cy a ha).symm
          have hEqFlt := hSub_flt.eq_of_length_le hLenLe
          have hc_s_flt : c ∈ E_sub.filter (fun s => decide (a ∈ s)) := by
            rw [hEqFlt]; exact List.mem_filter.mpr ⟨hc_g, decide_eq_true hac⟩
          exact hEdgeClosed y a c ha (List.mem_filter.mp hc_s_flt).1 hac hbc
        have hRT_ind : ∀ {a b : Fin N},
            Relation.ReflTransGen (fun u v => ∃ c ∈ E_glob, u ∈ c ∧ v ∈ c) a b →
            a ∈ C_of y → b ∈ C_of y := by
          intro a b hRT ha
          induction hRT with
          | refl => exact ha
          | tail _ hStep ih => exact hGlobClosed _ _ ih hStep
        have hy_Cy : y ∈ C_of y := hMemCof.mpr ⟨hy, Relation.ReflTransGen.refl⟩
        have hx₁_Cy : x₁ ∈ C_of y :=
          hRT_ind (hConn_g.2 y (hVsub_sub hy) x₁ (hVsub_sub hx₁_Vs)) hy_Cy
        exact hny (hMemCof.mpr ⟨hy, hSymm (hMemCof.mp hx₁_Cy).2⟩)
      refine ⟨⟨x₁, hx₁_Vs⟩, fun u hu v hv =>
        Relation.ReflTransGen.trans (hSymm (hMemCof.mp (hAllInCx₁ u hu)).2)
          (hMemCof.mp (hAllInCx₁ v hv)).2⟩

    exact ⟨hRelabel, hBdryDeg2, hParity, hSubConn⟩

  
  
  
  
  have h_mod2 :
      (∀ (M : ZHCombMan3) (v : Fin M.n),
        let lkTris := (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})
        ∀ e : Finset (Fin M.n),
          e ∈ surf2BdryEdges M.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ M.isBdryFace (insert v e))) ∧
      (∀ {n₀ : ℕ} (m : ℕ) (tets₀ : List (Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀))
         (e_fn : Fin m → Fin n₀ × Fin n₀),
        ∀ τ ∈ fc1tIterTets m tets₀ e_fn,
          ∃ t₀ ∈ tets₀,
            (∀ x : Fin n₀, fc1tCast0 x ∈ zhTetFinset τ → x ∈ zhTetFinset t₀) ∧
            (∀ j : Fin m, fc1tMidVert n₀ j ∈ zhTetFinset τ →
              (e_fn j).1 ∈ zhTetFinset t₀ ∧ (e_fn j).2 ∈ zhTetFinset t₀)) ∧
      ((∀ (K : ZHCombMan3),
          IsFC1CombMan3 K →
          ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
            (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
            s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b) →
        ∀ (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ),
          IsFC1CombMan3 K' →
          (∃ v₀ : Fin K'.n, v₀ ∉ C'₂) →
          (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
            ∀ b ∈ (zhTetFinset t \ C'₂) ∩ cut2epmBdryVerts K',
              ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ (zhTetFinset t ∩ C'₂) ∪ {b} ⊆ f_b) →
          IsCut2EPMBisectSpec K' C'₂ h' c₁ δ →
          let K_bis := cut2epmBisMan K' C'₂
          let M₂ := cut2epmCutMan3 K' C'₂
          let r := cut2epmRExt K' C'₂
          M₂.tets ≠ [] ∧
          (M₂.tets.map zhTetFinset).Nodup ∧
          (∀ t ∈ M₂.tets, (zhTetFinset t).card = 4) ∧
          (∀ v : Fin M₂.n, ∃ t ∈ M₂.tets, v ∈ zhTetFinset t) ∧
          (∀ f : Finset (Fin M₂.n), f.card = 3 → (∃ t ∈ M₂.tets, f ⊆ zhTetFinset t) →
            (M₂.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
            (M₂.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
          (∀ t₁ ∈ M₂.tets, ∀ t₂ ∈ M₂.tets, t₁ ≠ t₂ → ∀ a b c : Fin M₂.n,
            ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
          (∀ F : Finset (Fin M₂.n), M₂.isBdryFace F ↔
            let F_bis := F.image (fun j => (r.symm j).1)
            F.card = 3 ∧
            ((F_bis ⊆ cut2epmVLid K' C'₂ ∧ ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, F_bis ⊆ zhTetFinset τ) ∨
             (¬ (F_bis ⊆ cut2epmVLid K' C'₂) ∧ K_bis.isBdryFace F_bis))) ∧
          (∀ (w : Fin M₂.n → ℝ) (S : Finset (Fin M₂.n)),
            w ∈ zhSimplexCarrier M₂.n S ↔
              cut2epmEmbedM K' C'₂ w ∈ zhSimplexCarrier K_bis.n (S.image (fun j => (r.symm j).1))) ∧
          (∀ v : Fin M₂.n,
            let q := (r.symm v).1
            q ∈ cut2epmVOff K' C'₂ →
            let lkM := (M₂.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
              (fun t => zhTetFinset t \ {v})
            let lkB := (K_bis.tets.filter (fun τ => decide (q ∈ zhTetFinset τ))).map
              (fun τ => zhTetFinset τ \ {q})
            ((∃ F : Finset (Fin M₂.n), M₂.isBdryFace F ∧ v ∈ F) ↔
              (∃ F_b : Finset (Fin K_bis.n), K_bis.isBdryFace F_b ∧ q ∈ F_b)) ∧
            (∃ g : Fin K_bis.n → Fin M₂.n,
              Set.InjOn g (surf2Verts K_bis.n lkB) ∧
              lkM = lkB.map (fun f => f.image g)) ∧
            ((∃ F : Finset (Fin M₂.n), M₂.isBdryFace F ∧ v ∈ F) →
              M₂.closedStar v ∩ M₂.bdryCarrier =
                {w : Fin M₂.n → ℝ | ∃ F : Finset (Fin M₂.n),
                  M₂.isBdryFace F ∧ v ∈ F ∧ w ∈ zhSimplexCarrier M₂.n F}))) := by
    have hAttachFilter : ∀ {α : Type} (L : List α) (p : α → Bool),
        (L.attach.filter (fun x => p x.1)).map Subtype.val = L.filter p := by
      intro α L p
      rw [show (fun x : {a // a ∈ L} => p x.1) = p ∘ Subtype.val from rfl, ← List.filter_map]
      simp

    have hUniv7b2 : ∀ (M : ZHCombMan3) (v : Fin M.n),
        let lkTris := (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})
        ∀ e : Finset (Fin M.n),
          e ∈ surf2BdryEdges M.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ M.isBdryFace (insert v e)) := by
      intro M v lkTris e
      have hMult : v ∉ e →
          (lkTris.filter (fun f => decide (e ⊆ f))).length =
          (M.tets.filter (fun t => decide (insert v e ⊆ zhTetFinset t))).length := by
        intro hvne
        dsimp only [lkTris]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr fun t _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨he_sub, hvt⟩ x hx
          rcases Finset.mem_insert.mp hx with rfl | hxe
          · exact hvt
          · exact (Finset.mem_sdiff.mp (he_sub hxe)).1
        · intro hSub
          exact ⟨fun x hxe => Finset.mem_sdiff.mpr
            ⟨hSub (Finset.mem_insert_of_mem hxe),
             Finset.notMem_singleton.mpr (fun hxv => hvne (hxv ▸ hxe))⟩,
            hSub (Finset.mem_insert_self v e)⟩
      constructor
      · intro he_bdry
        rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, hlen1⟩
        rcases Finset.mem_filter.mp he_edge with ⟨_, he2, f, hf, hef⟩
        have hvne : v ∉ e := by
          rcases List.mem_map.mp hf with ⟨t, _, rfl⟩
          exact fun hve => Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (hef hve)).2 rfl
        refine ⟨he2, hvne, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hvne, he2]
        · rwa [← hMult hvne]
      · rintro ⟨he2, hvne, _, hlen1⟩
        have hlen_lk : (lkTris.filter (fun f => decide (e ⊆ f))).length = 1 := by
          rw [hMult hvne]; exact hlen1
        have hEx : ∃ f ∈ lkTris, e ⊆ f := by
          have hne : lkTris.filter (fun f => decide (e ⊆ f)) ≠ [] := by
            intro hnil; rw [hnil] at hlen_lk; simp at hlen_lk
          rcases List.exists_mem_of_ne_nil _ hne with ⟨f, hf⟩
          exact ⟨f, (List.mem_filter.mp hf).1, of_decide_eq_true (List.mem_filter.mp hf).2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, hEx⟩, hlen_lk⟩

    have hOriginIter : ∀ {n₀ : ℕ} (m : ℕ) (tets₀ : List (Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀))
         (e_fn : Fin m → Fin n₀ × Fin n₀),
        ∀ τ ∈ fc1tIterTets m tets₀ e_fn,
          ∃ t₀ ∈ tets₀,
            (∀ x : Fin n₀, fc1tCast0 x ∈ zhTetFinset τ → x ∈ zhTetFinset t₀) ∧
            (∀ j : Fin m, fc1tMidVert n₀ j ∈ zhTetFinset τ →
              (e_fn j).1 ∈ zhTetFinset t₀ ∧ (e_fn j).2 ∈ zhTetFinset t₀) := by
      have hOneStep : ∀ {N : ℕ} (prev : List (Fin N × Fin N × Fin N × Fin N)) (a b : Fin N),
          ∀ τ ∈ fc1tBisectTets prev a b,
            ∃ σ ∈ prev,
              (∀ u : Fin N, u.castSucc ∈ zhTetFinset τ → u ∈ zhTetFinset σ) ∧
              (Fin.last N ∈ zhTetFinset τ → a ∈ zhTetFinset σ ∧ b ∈ zhTetFinset σ) := by
        intro N prev a b τ hτ
        unfold fc1tBisectTets at hτ
        rcases List.mem_flatMap.mp hτ with ⟨σ, hσ, hτ_em⟩
        refine ⟨σ, hσ, ?_, ?_⟩
        · intro u hu
          split_ifs at hτ_em with hab
          · have hMapMem : ∀ (c : Fin N), u.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert c) σ) →
                u ∈ zhTetFinset σ := by
              intro c hmem
              have hImg : zhTetFinset (fc1iMapTet4 (fc1iRepVert c) σ) =
                  (zhTetFinset σ).image (fc1iRepVert c) := by
                ext z; simp [zhTetFinset, fc1iMapTet4]
              rw [hImg] at hmem
              rcases Finset.mem_image.mp hmem with ⟨x, hx, hEq⟩
              unfold fc1iRepVert at hEq
              split_ifs at hEq with hxc
              · exfalso; have hv := congrArg Fin.val hEq; simp at hv
                exact Nat.ne_of_lt u.isLt hv.symm
              · exact Fin.castSucc_injective N hEq ▸ hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_em
            rcases hτ_em with rfl | rfl
            · exact hMapMem b hu
            · exact hMapMem a hu
          · simp only [List.mem_singleton] at hτ_em; subst hτ_em
            have hImg : zhTetFinset (fc1iMapTet4 Fin.castSucc σ) =
                (zhTetFinset σ).image Fin.castSucc := by
              ext z; simp [zhTetFinset, fc1iMapTet4]
            rw [hImg] at hu
            rcases Finset.mem_image.mp hu with ⟨x, hx, hEq⟩
            exact Fin.castSucc_injective N hEq ▸ hx
        · intro hLast
          split_ifs at hτ_em with hab
          · exact hab
          · simp only [List.mem_singleton] at hτ_em; subst hτ_em; exfalso
            have hImg : zhTetFinset (fc1iMapTet4 Fin.castSucc σ) =
                (zhTetFinset σ).image Fin.castSucc := by
              ext z; simp [zhTetFinset, fc1iMapTet4]
            rw [hImg] at hLast
            rcases Finset.mem_image.mp hLast with ⟨x, _, hEq⟩
            have hv := congrArg Fin.val hEq; simp at hv
            exact Nat.ne_of_lt x.isLt hv
      intro n₀ m
      induction m with
      | zero =>
        intro tets₀ e_fn τ hτ
        refine ⟨τ, hτ, ?_, fun j => Fin.elim0 j⟩
        intro x hx
        have hEq : (fc1tCast0 x : Fin (n₀ + 0)) = x := Fin.ext rfl
        rwa [hEq] at hx
      | succ r ih =>
        intro tets₀ e_fn τ hτ
        unfold fc1tIterTets at hτ
        obtain ⟨σ, hσ, hCast_σ, hLast_σ⟩ := hOneStep _ _ _ τ hτ
        obtain ⟨t₀, ht₀, ih_cast, ih_mid⟩ := ih tets₀ (fun j => e_fn j.castSucc) σ hσ
        refine ⟨t₀, ht₀, ?_, ?_⟩
        · intro x hx
          have hEq : (fc1tCast0 x : Fin (n₀ + (r + 1))) =
              (fc1tCast0 x : Fin (n₀ + r)).castSucc := Fin.ext rfl
          rw [hEq] at hx; exact ih_cast x (hCast_σ _ hx)
        · intro j hj
          refine Fin.lastCases ?_ ?_ j hj
          · intro hj_last
            have hEq : (fc1tMidVert n₀ (Fin.last r) : Fin (n₀ + (r + 1))) =
                Fin.last (n₀ + r) := Fin.ext rfl
            rw [hEq] at hj_last
            obtain ⟨hp1, hp2⟩ := hLast_σ hj_last
            exact ⟨ih_cast _ hp1, ih_cast _ hp2⟩
          · intro j₀ hj₀
            have hEq : (fc1tMidVert n₀ j₀.castSucc : Fin (n₀ + (r + 1))) =
                (fc1tMidVert n₀ j₀ : Fin (n₀ + r)).castSucc := Fin.ext rfl
            rw [hEq] at hj₀; exact ih_mid j₀ (hCast_σ _ hj₀)

    refine ⟨hUniv7b2, hOriginIter, ?_⟩
    intro hBis_full K' C'₂ h' c₁ δ hFC1_K' hv₀_ex hBdrySlice hBisSpec
    dsimp only
    let K_bis := cut2epmBisMan K' C'₂
    let M₂ := cut2epmCutMan3 K' C'₂
    let r := cut2epmRExt K' C'₂
    let φ : Fin M₂.n → Fin K_bis.n := fun j => (r.symm j).1
    obtain ⟨hB1, _, hB3, hB4, hB5, hB6, _, _, hB7c, _, hB8, hB9, hB10, hB11, _, hB13⟩ :=
      hBisSpec

    have hMemBdryVerts : ∀ y : Fin K'.n,
        y ∈ cut2epmBdryVerts K' ↔ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ y ∈ f := by
      intro y; simp [cut2epmBdryVerts]
    have hMemExtVerts : ∀ x : Fin K_bis.n,
        x ∈ cut2epmExtVerts K' C'₂ ↔ ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, x ∈ zhTetFinset τ := by
      intro x; simp [cut2epmExtVerts]

    have hφ_inj : Function.Injective φ := Subtype.val_injective.comp r.symm.injective
    have hφ_mem : ∀ j : Fin M₂.n, φ j ∈ cut2epmExtVerts K' C'₂ := fun j =>
      (hMemExtVerts (φ j)).mpr (r.symm j).2
    have hφ_r : ∀ (q : Fin K_bis.n) (hq : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, q ∈ zhTetFinset τ),
        φ (r ⟨q, hq⟩) = q := by
      intro q hq
      change ((r.symm (r ⟨q, hq⟩)).1 : Fin K_bis.n) = q
      rw [r.symm_apply_apply]

    let liftTet : {τ // τ ∈ cut2epmExtTetsRaw K' C'₂} →
        Fin M₂.n × Fin M₂.n × Fin M₂.n × Fin M₂.n :=
      fun ⟨τ, hτ⟩ =>
        (r ⟨τ.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.2.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.2.2, τ, hτ, by simp [zhTetFinset]⟩)
    have hM2_tets : M₂.tets = (cut2epmExtTetsRaw K' C'₂).attach.map liftTet := rfl
    have hMapLift : ∀ x : {τ // τ ∈ cut2epmExtTetsRaw K' C'₂}, fc1iMapTet4 φ (liftTet x) = x.1 := by
      rintro ⟨⟨a₀, a₁, a₂, a₃⟩, hτ⟩; simp only [fc1iMapTet4, liftTet, hφ_r]
    have hFinsetLift : ∀ x : {τ // τ ∈ cut2epmExtTetsRaw K' C'₂},
        (zhTetFinset (liftTet x)).image φ = zhTetFinset x.1 := by
      intro x
      calc (zhTetFinset (liftTet x)).image φ
          = zhTetFinset (fc1iMapTet4 φ (liftTet x)) := by ext z; simp [zhTetFinset, fc1iMapTet4]
        _ = zhTetFinset x.1 := by rw [hMapLift x]

    have hText_sub : (cut2epmExtTetsRaw K' C'₂).Sublist K_bis.tets := List.filter_sublist
    have hCountEq : ∀ S : Finset (Fin M₂.n),
        (M₂.tets.filter (fun t => decide (S ⊆ zhTetFinset t))).length =
        ((cut2epmExtTetsRaw K' C'₂).filter (fun τ => decide (S.image φ ⊆ zhTetFinset τ))).length := by
      intro S
      rw [hM2_tets, List.filter_map, List.length_map]
      have hCongr : (cut2epmExtTetsRaw K' C'₂).attach.filter
          ((fun t => decide (S ⊆ zhTetFinset t)) ∘ liftTet) =
          (cut2epmExtTetsRaw K' C'₂).attach.filter
            (fun x => decide (S.image φ ⊆ zhTetFinset x.1)) := by
        refine List.filter_congr fun x _ => ?_
        simp only [Function.comp_apply, decide_eq_decide, ← hFinsetLift x]
        exact (Finset.image_subset_image_iff hφ_inj).symm
      rw [hCongr, ← List.length_map (f := Subtype.val),
        hAttachFilter (cut2epmExtTetsRaw K' C'₂) (fun τ => decide (S.image φ ⊆ zhTetFinset τ))]

    have hClause1 : M₂.tets ≠ [] := by
      rcases hv₀_ex with ⟨v₀, hv₀⟩
      have h_off : fc1tCast0 v₀ ∈ cut2epmVOff K' C'₂ :=
        Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv₀⟩)
      have h_ext : fc1tCast0 v₀ ∈ cut2epmExtVerts K' C'₂ := by
        rw [hB8]; exact Finset.mem_union_left _ h_off
      rcases (hMemExtVerts _).mp h_ext with ⟨τ₀, hτ₀, _⟩
      rw [hM2_tets]; intro hnil
      exact List.ne_nil_of_mem hτ₀ (List.attach_eq_nil_iff.mp (List.map_eq_nil_iff.mp hnil))

    have hClause2 : (M₂.tets.map zhTetFinset).Nodup := by
      have hMapEq : (M₂.tets.map zhTetFinset).map (fun s => s.image φ) =
          (cut2epmExtTetsRaw K' C'₂).map zhTetFinset := by
        rw [hM2_tets, List.map_map, List.map_map]
        have hCong : List.map (((fun s => Finset.image φ s) ∘ zhTetFinset) ∘ liftTet)
            (cut2epmExtTetsRaw K' C'₂).attach =
            List.map (fun x => zhTetFinset x.1) (cut2epmExtTetsRaw K' C'₂).attach :=
          List.map_congr_left fun x _ => hFinsetLift x
        rw [hCong]; simp
      have hNodup_raw : ((cut2epmExtTetsRaw K' C'₂).map zhTetFinset).Nodup :=
        hB1.2.1.sublist (hText_sub.map _)
      rw [← hMapEq] at hNodup_raw
      exact List.Nodup.of_map _ hNodup_raw

    have hClause3 : ∀ t ∈ M₂.tets, (zhTetFinset t).card = 4 := by
      intro t ht
      rw [hM2_tets] at ht
      rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
      have hc : ((zhTetFinset (liftTet x)).image φ).card = 4 := by
        rw [hFinsetLift x]; exact hB1.2.2.1 x.1 (hText_sub.subset x.2)
      rwa [Finset.card_image_of_injective _ hφ_inj] at hc

    have hClause4 : ∀ v : Fin M₂.n, ∃ t ∈ M₂.tets, v ∈ zhTetFinset t := by
      intro v
      rcases (r.symm v).2 with ⟨τ, hτ, hqτ⟩
      refine ⟨liftTet ⟨τ, hτ⟩, ?_, ?_⟩
      · rw [hM2_tets]; exact List.mem_map_of_mem (List.mem_attach _ ⟨τ, hτ⟩)
      · have hmem_img : φ v ∈ (zhTetFinset (liftTet ⟨τ, hτ⟩)).image φ := by
          rw [hFinsetLift ⟨τ, hτ⟩]; exact hqτ
        rcases Finset.mem_image.mp hmem_img with ⟨u, hu, hEq⟩
        exact hφ_inj hEq ▸ hu

    have hClause5 : ∀ f : Finset (Fin M₂.n), f.card = 3 → (∃ t ∈ M₂.tets, f ⊆ zhTetFinset t) →
        (M₂.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (M₂.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
      intro f hf3 ⟨t, ht, hft⟩
      rw [hCountEq f]
      rw [hM2_tets] at ht
      rcases List.mem_map.mp ht with ⟨⟨τ, hτ⟩, _, rfl⟩
      have hSub_τ : f.image φ ⊆ zhTetFinset τ := by
        rw [← hFinsetLift ⟨τ, hτ⟩]; exact Finset.image_subset_image hft
      have hPos : 1 ≤ ((cut2epmExtTetsRaw K' C'₂).filter
          (fun σ => decide (f.image φ ⊆ zhTetFinset σ))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hτ, decide_eq_true hSub_τ⟩)
      have hLeBis : ((cut2epmExtTetsRaw K' C'₂).filter
          (fun σ => decide (f.image φ ⊆ zhTetFinset σ))).length ≤
          ((cut2epmBisMan K' C'₂).tets.filter
            (fun σ => decide (f.image φ ⊆ zhTetFinset σ))).length :=
        (hText_sub.filter _).length_le
      have hf_bis3 : (f.image φ).card = 3 := by
        rw [Finset.card_image_of_injective _ hφ_inj]; exact hf3
      have h12 := hB1.2.2.2.2.1 (f.image φ) hf_bis3 ⟨τ, hText_sub.subset hτ, hSub_τ⟩
      rcases h12 with h1 | h2
      · have hLe1 : ((cut2epmExtTetsRaw K' C'₂).filter
            (fun σ => decide (f.image φ ⊆ zhTetFinset σ))).length ≤ 1 := h1 ▸ hLeBis
        left; omega
      · have hLe2 : ((cut2epmExtTetsRaw K' C'₂).filter
            (fun σ => decide (f.image φ ⊆ zhTetFinset σ))).length ≤ 2 := h2 ▸ hLeBis
        omega

    have hClause6 : ∀ t₁ ∈ M₂.tets, ∀ t₂ ∈ M₂.tets, t₁ ≠ t₂ → ∀ a b c : Fin M₂.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
      have hOriMap : ∀ (t : Fin M₂.n × Fin M₂.n × Fin M₂.n × Fin M₂.n) (a b c : Fin M₂.n),
          zhTetHasOrientedFace (fc1iMapTet4 φ t) (φ a) (φ b) (φ c) =
          zhTetHasOrientedFace t a b c := by
        intro t a b c
        simp only [zhTetHasOrientedFace, zhEvenCycle3, fc1iMapTet4, hφ_inj.eq_iff]
      intro t₁ ht₁ t₂ ht₂ hne a b c ⟨ho₁, ho₂⟩
      rw [hM2_tets] at ht₁ ht₂
      rcases List.mem_map.mp ht₁ with ⟨⟨τ₁, hτ₁⟩, _, rfl⟩
      rcases List.mem_map.mp ht₂ with ⟨⟨τ₂, hτ₂⟩, _, rfl⟩
      have hτ_ne : τ₁ ≠ τ₂ := fun hEq => by subst hEq; exact hne rfl
      have ho₁' : zhTetHasOrientedFace τ₁ (φ a) (φ b) (φ c) = true := by
        have hM1 := hMapLift ⟨τ₁, hτ₁⟩; dsimp only at hM1; rw [← hM1, hOriMap]; exact ho₁
      have ho₂' : zhTetHasOrientedFace τ₂ (φ a) (φ b) (φ c) = true := by
        have hM2 := hMapLift ⟨τ₂, hτ₂⟩; dsimp only at hM2; rw [← hM2, hOriMap]; exact ho₂
      exact hB1.2.2.2.2.2.1 τ₁ (hText_sub.subset hτ₁) τ₂ (hText_sub.subset hτ₂) hτ_ne
        (φ a) (φ b) (φ c) ⟨ho₁', ho₂'⟩

    have hBdryIff : ∀ F : Finset (Fin M₂.n), M₂.isBdryFace F ↔
        let F_bis := F.image φ
        F.card = 3 ∧
        ((F_bis ⊆ cut2epmVLid K' C'₂ ∧ ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, F_bis ⊆ zhTetFinset τ) ∨
         (¬ (F_bis ⊆ cut2epmVLid K' C'₂) ∧ K_bis.isBdryFace F_bis)) := by
      intro F
      dsimp only [ZHCombMan3.isBdryFace]
      rw [hCountEq F]
      let F_bis := F.image φ
      have hCardEq : F_bis.card = F.card := Finset.card_image_of_injective _ hφ_inj
      have hSubExt : F_bis ⊆ cut2epmVOff K' C'₂ ∪ cut2epmVLid K' C'₂ := by
        rw [← hB8]; intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hφ_mem j
      by_cases hSubLid : F_bis ⊆ cut2epmVLid K' C'₂
      · constructor
        · rintro ⟨hF3, hlen1⟩
          refine ⟨hF3, Or.inl ⟨hSubLid, ?_⟩⟩
          have hne : (cut2epmExtTetsRaw K' C'₂).filter
              (fun τ => decide (F_bis ⊆ zhTetFinset τ)) ≠ [] := by
            intro hnil; rw [hnil] at hlen1; simp at hlen1
          rcases List.exists_mem_of_ne_nil _ hne with ⟨τ, hτ⟩
          exact ⟨τ, (List.mem_filter.mp hτ).1, of_decide_eq_true (List.mem_filter.mp hτ).2⟩
        · rintro ⟨hF3, ⟨_, τ, hτ, hFτ⟩ | ⟨hnSub, _⟩⟩
          · exact ⟨hF3, (hB13 F_bis (hCardEq ▸ hF3) hSubLid ⟨τ, hText_sub.subset hτ, hFτ⟩).2.2⟩
          · exact absurd hSubLid hnSub
      · have hExOff : ∃ q₀ ∈ F_bis, q₀ ∈ cut2epmVOff K' C'₂ := by
          by_contra hNo; apply hSubLid; intro x hx
          rcases Finset.mem_union.mp (hSubExt hx) with hx_off | hx_lid
          · exfalso; exact hNo ⟨x, hx, hx_off⟩
          · exact hx_lid
        rcases hExOff with ⟨q₀, hq₀_F, hq₀_off⟩
        have hFltEq : (cut2epmExtTetsRaw K' C'₂).filter (fun τ => decide (F_bis ⊆ zhTetFinset τ)) =
            K_bis.tets.filter (fun τ => decide (F_bis ⊆ zhTetFinset τ)) := by
          unfold cut2epmExtTetsRaw; rw [List.filter_filter]
          refine List.filter_congr fun τ hτ => ?_
          by_cases hFτ : F_bis ⊆ zhTetFinset τ
          · have hDisj : Disjoint (zhTetFinset τ) (cut2epmC2Bis K' C'₂) := by
              rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne_inter
              exact hB9 τ hτ ⟨Finset.nonempty_iff_ne_empty.mpr hne_inter,
                ⟨q₀, Finset.mem_inter.mpr ⟨hFτ hq₀_F, hq₀_off⟩⟩⟩
            simp [hFτ, hDisj]
          · simp [hFτ]
        rw [hFltEq]
        constructor
        · rintro ⟨hF3, hlen1⟩; exact ⟨hF3, Or.inr ⟨hSubLid, hCardEq ▸ hF3, hlen1⟩⟩
        · rintro ⟨hF3, ⟨hSub, _⟩ | ⟨_, _, hlen1⟩⟩
          · exact absurd hSub hSubLid
          · exact ⟨hF3, hlen1⟩

    have hEmbedCarrier : ∀ (w : Fin M₂.n → ℝ) (S : Finset (Fin M₂.n)),
        w ∈ zhSimplexCarrier M₂.n S ↔
          cut2epmEmbedM K' C'₂ w ∈ zhSimplexCarrier K_bis.n (S.image φ) := by
      intro w S
      have hz_phi : ∀ j : Fin M₂.n, cut2epmEmbedM K' C'₂ w (φ j) = w j := by
        intro j
        change (if h : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, φ j ∈ zhTetFinset τ then
          w (r ⟨φ j, h⟩) else 0) = w j
        split_ifs with hex
        · have hSubEq : (⟨φ j, hex⟩ : Cut2epmExtSub K' C'₂) = r.symm j := Subtype.ext rfl
          rw [hSubEq]; exact congrArg w (r.apply_symm_apply j)
        · exact absurd (r.symm j).2 hex
      have hz_out : ∀ x : Fin K_bis.n, x ∉ cut2epmExtVerts K' C'₂ →
          cut2epmEmbedM K' C'₂ w x = 0 := by
        intro x hx_not
        have hno : ¬ ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, x ∈ zhTetFinset τ :=
          fun hex => hx_not ((hMemExtVerts x).mpr hex)
        change (if h : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, x ∈ zhTetFinset τ then
          w (r ⟨x, h⟩) else 0) = 0
        simp only [hno, ↓reduceDIte]
      have hVext_img : cut2epmExtVerts K' C'₂ = Finset.univ.image φ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hx => let hex := (hMemExtVerts x).mp hx; ⟨r ⟨x, hex⟩, hφ_r x hex⟩,
          fun ⟨j, hEq⟩ => hEq ▸ hφ_mem j⟩
      have hSumEq : ∑ x : Fin K_bis.n, cut2epmEmbedM K' C'₂ w x = ∑ j : Fin M₂.n, w j := by
        have hSplit : (Finset.univ : Finset (Fin K_bis.n)) =
            cut2epmExtVerts K' C'₂ ∪ (Finset.univ \ cut2epmExtVerts K' C'₂) := by
          ext x; by_cases hx : x ∈ cut2epmExtVerts K' C'₂ <;> simp [hx]
        rw [hSplit, Finset.sum_union Finset.disjoint_sdiff]
        have hZero : ∑ x ∈ Finset.univ \ cut2epmExtVerts K' C'₂, cut2epmEmbedM K' C'₂ w x = 0 :=
          Finset.sum_eq_zero fun x hx => hz_out x (Finset.mem_sdiff.mp hx).2
        rw [hZero, add_zero, hVext_img, Finset.sum_image (fun j₁ _ j₂ _ hEq => hφ_inj hEq)]
        exact Finset.sum_congr rfl fun j _ => hz_phi j
      constructor
      · rintro ⟨hw_nonneg, hw_sum, hw_supp⟩
        refine ⟨?_, ?_, ?_⟩
        · intro x
          by_cases hx : x ∈ cut2epmExtVerts K' C'₂
          · rw [hVext_img] at hx
            rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
            rw [hz_phi j]; exact hw_nonneg j
          · rw [hz_out x hx]
        · rw [hSumEq]; exact hw_sum
        · intro x hx_not
          by_cases hx : x ∈ cut2epmExtVerts K' C'₂
          · rw [hVext_img] at hx
            rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
            rw [hz_phi j]; exact hw_supp j (fun hjS => hx_not (Finset.mem_image_of_mem φ hjS))
          · exact hz_out x hx
      · rintro ⟨hz_nonneg, hz_sum, hz_supp⟩
        refine ⟨fun j => by rw [← hz_phi j]; exact hz_nonneg (φ j),
          by rw [← hSumEq]; exact hz_sum, fun j hjS => ?_⟩
        rw [← hz_phi j]
        refine hz_supp (φ j) fun hmem => ?_
        rcases Finset.mem_image.mp hmem with ⟨i, hiS, hEq⟩
        exact hjS (hφ_inj hEq ▸ hiS)

    have hOffStar : ∀ v : Fin M₂.n,
        let q := φ v
        q ∈ cut2epmVOff K' C'₂ →
        let lkM := (M₂.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})
        let lkB := (K_bis.tets.filter (fun τ => decide (q ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {q})
        ((∃ F : Finset (Fin M₂.n), M₂.isBdryFace F ∧ v ∈ F) ↔
          (∃ F_b : Finset (Fin K_bis.n), K_bis.isBdryFace F_b ∧ q ∈ F_b)) ∧
        (∃ g : Fin K_bis.n → Fin M₂.n,
          Set.InjOn g (surf2Verts K_bis.n lkB) ∧
          lkM = lkB.map (fun f => f.image g)) ∧
        ((∃ F : Finset (Fin M₂.n), M₂.isBdryFace F ∧ v ∈ F) →
          M₂.closedStar v ∩ M₂.bdryCarrier =
            {w : Fin M₂.n → ℝ | ∃ F : Finset (Fin M₂.n),
              M₂.isBdryFace F ∧ v ∈ F ∧ w ∈ zhSimplexCarrier M₂.n F}) := by
      intro v q hq_off lkM lkB
      rcases Finset.mem_image.mp hq_off with ⟨b, hb_sdiff, hqb_eq⟩
      have hb_not_C2 : b ∉ C'₂ := (Finset.mem_sdiff.mp hb_sdiff).2
      have hq_not_lid : q ∉ cut2epmVLid K' C'₂ := Finset.disjoint_left.mp hB7c hq_off
      have hTetInExt : ∀ τ ∈ K_bis.tets, q ∈ zhTetFinset τ → τ ∈ cut2epmExtTetsRaw K' C'₂ := by
        intro τ hτ hqτ
        refine List.mem_filter.mpr ⟨hτ, decide_eq_true ?_⟩
        rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
        exact hB9 τ hτ ⟨Finset.nonempty_iff_ne_empty.mpr hne,
          ⟨q, Finset.mem_inter.mpr ⟨hqτ, hq_off⟩⟩⟩
      let g : Fin K_bis.n → Fin M₂.n := fun x =>
        if hx : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, x ∈ zhTetFinset τ then (r ⟨x, hx⟩ : Fin M₂.n) else v
      have hφ_g : ∀ {x : Fin K_bis.n}, x ∈ cut2epmExtVerts K' C'₂ → φ (g x) = x := by
        intro x hx
        have hex := (hMemExtVerts x).mp hx
        have hg_eq : g x = (r ⟨x, hex⟩ : Fin M₂.n) := dif_pos hex
        rw [hg_eq]; exact hφ_r x hex
      have hg_inj : Set.InjOn g (cut2epmExtVerts K' C'₂) := fun x₁ hx₁ x₂ hx₂ hEq =>
        (hφ_g hx₁).symm.trans ((congrArg φ hEq).trans (hφ_g hx₂))
      have hg_q : g q = v := hφ_inj (hφ_g (hφ_mem v))
      have hImgRound : ∀ {S : Finset (Fin K_bis.n)}, S ⊆ cut2epmExtVerts K' C'₂ →
          (S.image g).image φ = S := by
        intro S hS; ext x; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hφ_g (hS hy)]; exact hy
        · intro hx; exact ⟨g x, ⟨x, hx, rfl⟩, hφ_g (hS hx)⟩

      have hBdryVertEq : (∃ F : Finset (Fin M₂.n), M₂.isBdryFace F ∧ v ∈ F) ↔
          (∃ F_b : Finset (Fin K_bis.n), K_bis.isBdryFace F_b ∧ q ∈ F_b) := by
        constructor
        · rintro ⟨F, hF_bdry, hvF⟩
          rw [hBdryIff F] at hF_bdry
          have hq_Fbis : q ∈ F.image φ := Finset.mem_image_of_mem φ hvF
          rcases hF_bdry.2 with ⟨hSubLid, _⟩ | ⟨_, hKbis_bdry⟩
          · exact absurd (hSubLid hq_Fbis) hq_not_lid
          · exact ⟨F.image φ, hKbis_bdry, hq_Fbis⟩
        · rintro ⟨F_b, hFb_bdry, hqFb⟩
          have hExτ : ∃ τ ∈ K_bis.tets, F_b ⊆ zhTetFinset τ := by
            have hlen1 := hFb_bdry.2
            have hne : K_bis.tets.filter (fun τ => decide (F_b ⊆ zhTetFinset τ)) ≠ [] := by
              intro hnil; rw [hnil] at hlen1; simp at hlen1
            rcases List.exists_mem_of_ne_nil _ hne with ⟨τ, hτ⟩
            exact ⟨τ, (List.mem_filter.mp hτ).1, of_decide_eq_true (List.mem_filter.mp hτ).2⟩
          rcases hExτ with ⟨τ, hτ, hFb_τ⟩
          have hτ_ext : τ ∈ cut2epmExtTetsRaw K' C'₂ := hTetInExt τ hτ (hFb_τ hqFb)
          have hFb_ext : F_b ⊆ cut2epmExtVerts K' C'₂ := fun x hx =>
            (hMemExtVerts x).mpr ⟨τ, hτ_ext, hFb_τ hx⟩
          refine ⟨F_b.image g, ?_, ?_⟩
          · rw [hBdryIff (F_b.image g)]; dsimp only
            rw [hImgRound hFb_ext, Finset.card_image_of_injOn (hg_inj.mono hFb_ext)]
            exact ⟨hFb_bdry.1, Or.inr ⟨fun hSub => hq_not_lid (hSub hqFb), hFb_bdry⟩⟩
          · rw [← hg_q]; exact Finset.mem_image_of_mem g hqFb

      have hLkRelabel : Set.InjOn g (surf2Verts K_bis.n lkB) ∧
          lkM = lkB.map (fun f => f.image g) := by
        have hSubLkB : surf2Verts K_bis.n lkB ⊆ cut2epmExtVerts K' C'₂ := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨f, hf, hxf⟩
          rcases List.mem_map.mp hf with ⟨τ, hτ_flt, rfl⟩
          rcases List.mem_filter.mp hτ_flt with ⟨hτ, hqτ_dec⟩
          exact (hMemExtVerts x).mpr
            ⟨τ, hTetInExt τ hτ (of_decide_eq_true hqτ_dec), (Finset.mem_sdiff.mp hxf).1⟩
        refine ⟨hg_inj.mono hSubLkB, ?_⟩
        have hFltRaw : (cut2epmExtTetsRaw K' C'₂).filter (fun τ => decide (q ∈ zhTetFinset τ)) =
            K_bis.tets.filter (fun τ => decide (q ∈ zhTetFinset τ)) := by
          unfold cut2epmExtTetsRaw; rw [List.filter_filter]
          refine List.filter_congr fun τ hτ => ?_
          by_cases hqτ : q ∈ zhTetFinset τ
          · have hDisj := of_decide_eq_true (List.mem_filter.mp (hTetInExt τ hτ hqτ)).2
            simp [hqτ, hDisj]
          · simp [hqτ]
        dsimp only [lkM, lkB]
        rw [hM2_tets, List.filter_map, List.map_map, ← hFltRaw]
        have hLiftSdiff : ∀ x : {τ // τ ∈ cut2epmExtTetsRaw K' C'₂},
            zhTetFinset (liftTet x) \ {v} = (zhTetFinset x.1 \ {q}).image g := by
          rintro ⟨τ, hτ⟩
          have hτ_V : zhTetFinset τ ⊆ cut2epmExtVerts K' C'₂ := fun y hy =>
            (hMemExtVerts y).mpr ⟨τ, hτ, hy⟩
          have hLiftImg : zhTetFinset (liftTet ⟨τ, hτ⟩) = (zhTetFinset τ).image g := by
            apply Finset.image_injective hφ_inj
            rw [hFinsetLift ⟨τ, hτ⟩, hImgRound hτ_V]
          rw [hLiftImg, ← hg_q]
          ext y; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun ⟨⟨z, hz, hgz⟩, hne⟩ => ⟨z, ⟨hz, fun hzq => hne (hgz ▸ congrArg g hzq)⟩, hgz⟩,
            fun ⟨z, ⟨hz, hzq⟩, hgz⟩ => ⟨⟨z, hz, hgz⟩,
              fun hEq => hzq (hg_inj (hτ_V hz) (hφ_mem v) (hgz.trans hEq))⟩⟩
        have hFltCongr : (cut2epmExtTetsRaw K' C'₂).attach.filter
            ((fun t => decide (v ∈ zhTetFinset t)) ∘ liftTet) =
            (cut2epmExtTetsRaw K' C'₂).attach.filter (fun x => decide (q ∈ zhTetFinset x.1)) := by
          refine List.filter_congr fun x _ => ?_
          simp only [Function.comp_apply, decide_eq_decide]
          constructor
          · intro hv_mem; rw [← hFinsetLift x]; exact Finset.mem_image_of_mem φ hv_mem
          · intro hq_mem; rw [← hFinsetLift x] at hq_mem
            rcases Finset.mem_image.mp hq_mem with ⟨u, hu, hEq⟩
            exact hφ_inj hEq ▸ hu
        rw [hFltCongr]
        calc List.map ((fun t => zhTetFinset t \ {v}) ∘ liftTet)
              ((cut2epmExtTetsRaw K' C'₂).attach.filter (fun x => decide (q ∈ zhTetFinset x.1)))
            = List.map ((fun τ => (zhTetFinset τ \ {q}).image g) ∘ Subtype.val)
              ((cut2epmExtTetsRaw K' C'₂).attach.filter (fun x => decide (q ∈ zhTetFinset x.1))) :=
                List.map_congr_left fun x _ => hLiftSdiff x
          _ = List.map (fun τ => (zhTetFinset τ \ {q}).image g)
              (List.map Subtype.val
                ((cut2epmExtTetsRaw K' C'₂).attach.filter (fun x => decide (q ∈ zhTetFinset x.1)))) := by
                rw [List.map_map]
          _ = List.map (fun f => f.image g)
              (List.map (fun τ => zhTetFinset τ \ {q})
                ((cut2epmExtTetsRaw K' C'₂).filter (fun τ => decide (q ∈ zhTetFinset τ)))) := by
                rw [hAttachFilter (cut2epmExtTetsRaw K' C'₂) (fun τ => decide (q ∈ zhTetFinset τ)),
                  List.map_map]
                rfl

      refine ⟨hBdryVertEq, ⟨g, hLkRelabel.1, hLkRelabel.2⟩, ?_⟩
      intro hM2BdryV
      have hKbisBdryQ : ∃ F_b : Finset (Fin K_bis.n), K_bis.isBdryFace F_b ∧ q ∈ F_b :=
        hBdryVertEq.mp hM2BdryV
      have hPiCast0 : ∀ i : Fin K'.n,
          cut2epmPiTot K' C'₂ h' c₁ δ (Pi.single (fc1tCast0 i) (1 : ℝ)) =
          (Pi.single i (1 : ℝ) : Fin K'.n → ℝ) := by
        intro i; ext k
        change (Pi.single (fc1tCast0 i) (1 : ℝ) : Fin K_bis.n → ℝ) (fc1tCast0 k) +
          ∑ j : Fin (cut2epmCrossEdges K' C'₂).length,
            (Pi.single (fc1tCast0 i) (1 : ℝ) : Fin K_bis.n → ℝ) (fc1tMidVert K'.n j) * _ =
          (Pi.single i (1 : ℝ) : Fin K'.n → ℝ) k
        have hSum0 : (∑ j : Fin (cut2epmCrossEdges K' C'₂).length,
            (Pi.single (fc1tCast0 i) (1 : ℝ) : Fin K_bis.n → ℝ) (fc1tMidVert K'.n j) *
              (if k = (cut2epmCrossFn K' C'₂ j).1 then 1 - cut2epmLamFn K' C'₂ h' c₁ δ j
               else if k = (cut2epmCrossFn K' C'₂ j).2 then cut2epmLamFn K' C'₂ h' c₁ δ j else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : fc1tMidVert K'.n j ≠ fc1tCast0 i := by
            intro hEq; have hv := congrArg Fin.val hEq
            dsimp [fc1tMidVert, fc1tCast0] at hv; have hi := i.isLt; omega
          rw [Pi.single_eq_of_ne hne, zero_mul]
        rw [hSum0, add_zero]
        have hCastEq : (fc1tCast0 k : Fin K_bis.n) = fc1tCast0 i ↔ k = i := by
          simp [fc1tCast0, Fin.ext_iff]
        by_cases hki : k = i
        · subst hki; simp
        · rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne (mt hCastEq.mp hki)]
      have hb_bdryVert : b ∈ cut2epmBdryVerts K' := by
        rcases hKbisBdryQ with ⟨F_b, hFb, hqFb⟩
        have hExτ : ∃ τ ∈ K_bis.tets, F_b ⊆ zhTetFinset τ := by
          have hlen1 := hFb.2
          have hne : K_bis.tets.filter (fun τ => decide (F_b ⊆ zhTetFinset τ)) ≠ [] := by
            intro hnil; rw [hnil] at hlen1; simp at hlen1
          rcases List.exists_mem_of_ne_nil _ hne with ⟨τ, hτ⟩
          exact ⟨τ, (List.mem_filter.mp hτ).1, of_decide_eq_true (List.mem_filter.mp hτ).2⟩
        rcases hExτ with ⟨τ, hτ, hFb_τ⟩
        have hw_q_Fb : (Pi.single q (1 : ℝ) : Fin K_bis.n → ℝ) ∈ zhSimplexCarrier K_bis.n F_b := by
          refine ⟨fun i => by by_cases h : i = q <;> simp [h], by simp, ?_⟩
          intro i hi
          have hne : i ≠ q := fun hEq => hi (hEq ▸ hqFb)
          exact Pi.single_eq_of_ne hne 1
        have hw_q_carr : (Pi.single q (1 : ℝ) : Fin K_bis.n → ℝ) ∈ K_bis.carrier :=
          ⟨τ, hτ, hw_q_Fb.1, hw_q_Fb.2.1, fun i hi => hw_q_Fb.2.2 i (fun h => hi (hFb_τ h))⟩
        have hPi_bdry : cut2epmPiTot K' C'₂ h' c₁ δ (Pi.single q 1) ∈ K'.bdryCarrier :=
          (hB3 _ hw_q_carr).mpr ⟨F_b, hFb, hw_q_Fb⟩
        rw [← hqb_eq, hPiCast0 b] at hPi_bdry
        rcases hPi_bdry with ⟨f_b, hf_b, hb_f⟩
        have hbm : b ∈ f_b := by by_contra hnb; have h0 := hb_f.2.2 b hnb; simp at h0
        exact (hMemBdryVerts b).mpr ⟨f_b, hf_b, hbm⟩

      ext w
      simp only [Set.mem_inter_iff]
      change (w ∈ M₂.closedStar v ∧ w ∈ M₂.bdryCarrier) ↔
        ∃ F : Finset (Fin M₂.n), M₂.isBdryFace F ∧ v ∈ F ∧ w ∈ zhSimplexCarrier M₂.n F
      constructor
      · rintro ⟨⟨t_m, ht_m, hv_tm, hw_tm⟩, ⟨F, hF_bdry, hw_F⟩⟩
        let z := cut2epmEmbedM K' C'₂ w
        rw [hM2_tets] at ht_m
        rcases List.mem_map.mp ht_m with ⟨⟨τ, hτ⟩, _, rfl⟩
        have hq_τ : q ∈ zhTetFinset τ := by
          rw [← hFinsetLift ⟨τ, hτ⟩]; exact Finset.mem_image_of_mem φ hv_tm
        have hz_τ : z ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ) := by
          rw [← hFinsetLift ⟨τ, hτ⟩]; exact (hEmbedCarrier w _).mp hw_tm
        have hz_Fbis : z ∈ zhSimplexCarrier K_bis.n (F.image φ) := (hEmbedCarrier w F).mp hw_F
        have hz_star : z ∈ K_bis.closedStar q := ⟨τ, hText_sub.subset hτ, hq_τ, hz_τ⟩
        have hz_carr : z ∈ K_bis.carrier := ⟨τ, hText_sub.subset hτ, hz_τ⟩
        have hz_bdry : z ∈ K_bis.bdryCarrier := by
          rw [hBdryIff F] at hF_bdry
          rcases hF_bdry.2 with ⟨hSubLid, _⟩ | ⟨_, hKbis_F⟩
          · let S_z := Finset.univ.filter (fun x : Fin K_bis.n => z x ≠ 0)
            have hSz_ne : S_z.Nonempty := by
              by_contra hEmp
              rw [Finset.not_nonempty_iff_eq_empty] at hEmp
              have hSum0 : ∑ x : Fin K_bis.n, z x = 0 := by
                refine Finset.sum_eq_zero fun x _ => ?_
                by_contra hzx
                have : x ∈ S_z := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hzx⟩
                rw [hEmp] at this; exact Finset.notMem_empty x this
              linarith [hz_τ.2.1]
            have hSz_sub : S_z ⊆ zhTetFinset τ ∩ cut2epmVLid K' C'₂ := by
              intro x hx
              have hzx : z x ≠ 0 := (Finset.mem_filter.mp hx).2
              have hx_τ : x ∈ zhTetFinset τ := by by_contra hnx; exact hzx (hz_τ.2.2 x hnx)
              have hx_F : x ∈ F.image φ := by by_contra hnx; exact hzx (hz_Fbis.2.2 x hnx)
              exact Finset.mem_inter.mpr ⟨hx_τ, hSubLid hx_F⟩
            have hτ_in_flat : τ ∈ K'.tets.flatMap
                (fun t => fc1tIterTets (cut2epmCrossEdges K' C'₂).length [t]
                  (cut2epmCrossFn K' C'₂)) := hB4 ▸ hText_sub.subset hτ
            rcases List.mem_flatMap.mp hτ_in_flat with ⟨t, ht, hτ_sub⟩
            have ht_C2_ne : (zhTetFinset t ∩ C'₂).Nonempty := by
              by_contra hNotNe
              rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hNotNe
              have hSubEq := hB6 t ht hNotNe; dsimp only at hSubEq
              rw [hSubEq, List.mem_singleton] at hτ_sub
              rcases hSz_ne with ⟨x₀, hx₀⟩
              have hx₀_τ : x₀ ∈ zhTetFinset τ := (Finset.mem_inter.mp (hSz_sub hx₀)).1
              have hx₀_lid : K'.n ≤ x₀.val :=
                (Finset.mem_filter.mp (Finset.mem_inter.mp (hSz_sub hx₀)).2).2
              rw [hτ_sub] at hx₀_τ
              have hImg0 : zhTetFinset
                  (fc1iMapTet4 (@fc1tCast0 K'.n (cut2epmCrossEdges K' C'₂).length) t) =
                  (zhTetFinset t).image (@fc1tCast0 K'.n (cut2epmCrossEdges K' C'₂).length) := by
                ext y; simp [zhTetFinset, fc1iMapTet4]
              rw [hImg0] at hx₀_τ
              rcases Finset.mem_image.mp hx₀_τ with ⟨u₀, _, rfl⟩
              exact Nat.not_le_of_lt u₀.isLt hx₀_lid
            obtain ⟨t_orig, ht_orig, hOrigCast, hOrigMid⟩ :=
              hOriginIter (cut2epmCrossEdges K' C'₂).length [t] (cut2epmCrossFn K' C'₂) τ hτ_sub
            rw [List.mem_singleton] at ht_orig; subst t_orig
            have hb_t : b ∈ zhTetFinset t := hOrigCast b (hqb_eq ▸ hq_τ)
            have hb_inter : b ∈ (zhTetFinset t \ C'₂) ∩ cut2epmBdryVerts K' :=
              Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_t, hb_not_C2⟩, hb_bdryVert⟩
            have hStage1 := (hB10 τ (hText_sub.subset hτ)
              ⟨b, Finset.mem_sdiff.mpr ⟨hb_bdryVert, hb_not_C2⟩, hqb_eq ▸ hq_τ⟩).2
            obtain ⟨f_b0, hf_b0, hf_b0_sub⟩ := hBdrySlice t ht ht_C2_ne b hb_inter
            let S_bdry := (zhTetFinset t ∩ C'₂) ∪ ((zhTetFinset t \ C'₂) ∩ cut2epmBdryVerts K')
            have hSbdry_sub : S_bdry ⊆ zhTetFinset t := by
              intro y hy
              rcases Finset.mem_union.mp hy with hy1 | hy2
              · exact (Finset.mem_inter.mp hy1).1
              · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).1).1
            have hSbdry_ne : S_bdry.Nonempty := ⟨b, Finset.mem_union_right _ hb_inter⟩
            have hSbdry_verts : ∀ y ∈ S_bdry, ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ y ∈ f := by
              intro y hy
              rcases Finset.mem_union.mp hy with hy1 | hy2
              · exact ⟨f_b0, hf_b0, hf_b0_sub (Finset.mem_union_left _ hy1)⟩
              · exact (hMemBdryVerts y).mp (Finset.mem_inter.mp hy2).2
            obtain ⟨_, f_star, hf_star, hSub_fstar⟩ :=
              hBis_full K' hFC1_K' t ht S_bdry hSbdry_sub hSbdry_ne hSbdry_verts
            have hPi_in_t : cut2epmPiTot K' C'₂ h' c₁ δ z ∈
                zhSimplexCarrier K'.n (zhTetFinset t) := by
              rw [← hB5 t ht]
              exact Set.mem_biUnion (List.mem_toFinset.mpr hτ_sub) ⟨z, hz_τ, rfl⟩
            have hPi_in_fstar : cut2epmPiTot K' C'₂ h' c₁ δ z ∈ zhSimplexCarrier K'.n f_star := by
              refine ⟨hPi_in_t.1, hPi_in_t.2.1, ?_⟩
              intro i hi_not
              change z (fc1tCast0 i) +
                ∑ j : Fin (cut2epmCrossEdges K' C'₂).length, z (fc1tMidVert K'.n j) * _ = 0
              have hz_cast0 : z (fc1tCast0 i) = 0 := by
                by_contra hzi
                have hi_Sz : fc1tCast0 i ∈ S_z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩
                have hi_lid : K'.n ≤ (fc1tCast0 i).val :=
                  (Finset.mem_filter.mp (Finset.mem_inter.mp (hSz_sub hi_Sz)).2).2
                exact Nat.not_le_of_lt i.isLt hi_lid
              rw [hz_cast0, zero_add]
              refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hzj : z (fc1tMidVert K'.n j) = 0
              · rw [hzj, zero_mul]
              · have hj_Sz : fc1tMidVert K'.n j ∈ S_z :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩
                have hj_τ : fc1tMidVert K'.n j ∈ zhTetFinset τ :=
                  (Finset.mem_inter.mp (hSz_sub hj_Sz)).1
                obtain ⟨hu_t, hb_j_t⟩ := hOrigMid j hj_τ
                have hu_C2 : (cut2epmCrossFn K' C'₂ j).1 ∈ C'₂ := (hB11 j).1
                have hb_j_bdry : (cut2epmCrossFn K' C'₂ j).2 ∈ cut2epmBdryVerts K' \ C'₂ :=
                  hStage1 j hj_τ
                have hu_fstar : (cut2epmCrossFn K' C'₂ j).1 ∈ f_star :=
                  hSub_fstar (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu_t, hu_C2⟩))
                have hb_j_fstar : (cut2epmCrossFn K' C'₂ j).2 ∈ f_star :=
                  hSub_fstar (Finset.mem_union_right _ (Finset.mem_inter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨hb_j_t, (Finset.mem_sdiff.mp hb_j_bdry).2⟩,
                     (Finset.mem_sdiff.mp hb_j_bdry).1⟩))
                have hi_ne_u : i ≠ (cut2epmCrossFn K' C'₂ j).1 := fun hEq => hi_not (hEq ▸ hu_fstar)
                have hi_ne_b : i ≠ (cut2epmCrossFn K' C'₂ j).2 := fun hEq => hi_not (hEq ▸ hb_j_fstar)
                rw [if_neg hi_ne_u, if_neg hi_ne_b, mul_zero]
            exact (hB3 z hz_carr).mp ⟨f_star, hf_star, hPi_in_fstar⟩
          · exact ⟨F.image φ, hKbis_F, hz_Fbis⟩
        have hChord_q := ((hB1.2.2.2.2.2.2 q).2 hKbisBdryQ).2.2
        have hz_mem : z ∈ K_bis.closedStar q ∩ K_bis.bdryCarrier := ⟨hz_star, hz_bdry⟩
        rw [hChord_q] at hz_mem
        rcases hz_mem with ⟨F'_bis, hF'_bdry, hq_F', hz_F'⟩
        have hExσ : ∃ σ ∈ K_bis.tets, F'_bis ⊆ zhTetFinset σ := by
          have hlen1 := hF'_bdry.2
          have hne : K_bis.tets.filter (fun σ => decide (F'_bis ⊆ zhTetFinset σ)) ≠ [] := by
            intro hnil; rw [hnil] at hlen1; simp at hlen1
          rcases List.exists_mem_of_ne_nil _ hne with ⟨σ, hσ⟩
          exact ⟨σ, (List.mem_filter.mp hσ).1, of_decide_eq_true (List.mem_filter.mp hσ).2⟩
        rcases hExσ with ⟨σ, hσ, hF'_σ⟩
        have hσ_ext : σ ∈ cut2epmExtTetsRaw K' C'₂ := hTetInExt σ hσ (hF'_σ hq_F')
        have hF'_ext : F'_bis ⊆ cut2epmExtVerts K' C'₂ := fun x hx =>
          (hMemExtVerts x).mpr ⟨σ, hσ_ext, hF'_σ hx⟩
        refine ⟨F'_bis.image g, ?_, ?_, ?_⟩
        · rw [hBdryIff (F'_bis.image g)]; dsimp only
          rw [hImgRound hF'_ext, Finset.card_image_of_injOn (hg_inj.mono hF'_ext)]
          exact ⟨hF'_bdry.1, Or.inr ⟨fun hSub => hq_not_lid (hSub hq_F'), hF'_bdry⟩⟩
        · rw [← hg_q]; exact Finset.mem_image_of_mem g hq_F'
        · rw [hEmbedCarrier w (F'_bis.image g), hImgRound hF'_ext]; exact hz_F'
      · rintro ⟨F, hF_bdry, hvF, hw_F⟩
        have hEx_t : ∃ t ∈ M₂.tets, F ⊆ zhTetFinset t := by
          have hlen1 := hF_bdry.2
          have hne : M₂.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) ≠ [] := by
            intro hnil; rw [hnil] at hlen1; simp at hlen1
          rcases List.exists_mem_of_ne_nil _ hne with ⟨t, ht⟩
          exact ⟨t, (List.mem_filter.mp ht).1, of_decide_eq_true (List.mem_filter.mp ht).2⟩
        rcases hEx_t with ⟨t, ht, hFt⟩
        exact ⟨⟨t, ht, hFt hvF, hw_F.1, hw_F.2.1, fun i hi => hw_F.2.2 i (fun h => hi (hFt h))⟩,
          ⟨F, hF_bdry, hw_F⟩⟩

    exact ⟨hClause1, hClause2, hClause3, hClause4, hClause5, hClause6,
      hBdryIff, hEmbedCarrier, hOffStar⟩

  
  
  
  have h_mod3 :
      ∀ (hBdryDeg2 : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (v : Fin N),
          IsCombDisk2 N tris →
          (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          ((surf2BdryEdges N tris).filter (fun e => v ∈ e)).card = 2)
        (hUniv7b2 : ∀ (M : ZHCombMan3) (v : Fin M.n),
          let lkTris := (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {v})
          ∀ e : Finset (Fin M.n),
            e ∈ surf2BdryEdges M.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ M.isBdryFace (insert v e)))
        (hOriginIter : ∀ {n₀ : ℕ} (m : ℕ) (tets₀ : List (Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀))
           (e_fn : Fin m → Fin n₀ × Fin n₀),
          ∀ τ ∈ fc1tIterTets m tets₀ e_fn,
            ∃ t₀ ∈ tets₀,
              (∀ x : Fin n₀, fc1tCast0 x ∈ zhTetFinset τ → x ∈ zhTetFinset t₀) ∧
              (∀ j : Fin m, fc1tMidVert n₀ j ∈ zhTetFinset τ →
                (e_fn j).1 ∈ zhTetFinset t₀ ∧ (e_fn j).2 ∈ zhTetFinset t₀))
        (hBis_full : ∀ (K : ZHCombMan3),
          IsFC1CombMan3 K →
          ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
            (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
            s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b)
        (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ),
        IsFC1CombMan3 K' →
        (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₂)) →
        (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
          ∀ b ∈ (zhTetFinset t \ C'₂) ∩ cut2epmBdryVerts K',
            ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ (zhTetFinset t ∩ C'₂) ∪ {b} ⊆ f_b) →
        IsCut2EPMBisectSpec K' C'₂ h' c₁ δ →
        let K_bis := cut2epmBisMan K' C'₂
        let V_lid := cut2epmVLid K' C'₂
        ∀ j : Fin (cut2epmCrossEdges K' C'₂).length,
          let mv := fc1tMidVert K'.n j
          let lkBis := (K_bis.tets.filter (fun τ => decide (mv ∈ zhTetFinset τ))).map
            (fun τ => zhTetFinset τ \ {mv})
          (∀ m' ∈ surf2Verts K_bis.n lkBis ∩ V_lid,
            let M_third := Finset.univ.filter (fun m'' : Fin K_bis.n =>
              m'' ∈ V_lid \ {mv, m'} ∧
              ∃ τ ∈ K_bis.tets, ({mv, m', m''} : Finset (Fin K_bis.n)) ⊆ zhTetFinset τ)
            1 ≤ M_third.card ∧ M_third.card ≤ 2 ∧
            ((∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e) → M_third.card = 1)) ∧
          ((∃ F : Finset (Fin K_bis.n), K_bis.isBdryFace F ∧ mv ∈ F) →
            let Γ_bdry := Finset.univ.filter (fun m' : Fin K_bis.n =>
              m' ∈ V_lid ∧ ∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e)
            1 ≤ Γ_bdry.card ∧ Γ_bdry.card ≤ 2) := by
    intro hBdryDeg2 hUniv7b2 hOriginIter hBis_full K' C'₂ h' c₁ δ hFC1_K' _hNotSub_C2
      hBdrySlice hBisSpec
    dsimp only
    obtain ⟨hB1, hB2, hB3, hB4, _, hB6, hB7a, hB7b, hB7c, hB7d, _, hB9, _, hB11, hB12, _⟩ :=
      hBisSpec
    obtain ⟨σ_tot, hCont_σ, hMaps_π, hMaps_σ, hLeft_σ, hRight_σ⟩ := hB2

    have hMemBdryVerts : ∀ y : Fin K'.n,
        y ∈ cut2epmBdryVerts K' ↔ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ y ∈ f := by
      intro y; simp [cut2epmBdryVerts]

    have hSumSingle : ∀ {N : ℕ} (p : Fin N),
        (∑ i : Fin N, (Pi.single p (1 : ℝ) : Fin N → ℝ) i) = 1 := by
      intro N p
      rw [Finset.sum_eq_single p]
      · simp
      · intro i _ hip; exact Pi.single_eq_of_ne hip 1
      · intro h; exact absurd (Finset.mem_univ p) h

    have hNodupFlat : ∀ (P_b : Fin K'.n → Bool) (Q : Fin K'.n → Fin K'.n → Bool),
        (((List.finRange K'.n).filter P_b).flatMap (fun b =>
          ((List.finRange K'.n).filter (Q b)).map (fun u => (u, b)))).Nodup := by
      intro P_b Q
      rw [List.nodup_flatMap]
      refine ⟨fun b _ => List.Nodup.map (fun u₁ u₂ h => (Prod.mk.inj h).1)
        ((List.nodup_finRange K'.n).filter (Q b)), ?_⟩
      refine ((List.nodup_finRange K'.n).filter P_b).imp ?_
      intro b₁ b₂ hne p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).2.symm

    have hNodupCross : (cut2epmCrossEdges K' C'₂).Nodup := by
      unfold cut2epmCrossEdges; rw [List.nodup_append]
      refine ⟨hNodupFlat _ _, hNodupFlat _ _, ?_⟩
      intro p₁ hp₁ p₂ hp₂ hp_eq; subst hp_eq
      unfold cut2epmBdryCrossEdges at hp₁
      unfold cut2epmIntCrossEdges at hp₂
      rcases List.mem_flatMap.mp hp₁ with ⟨b₁, hb₁, hp₁_m⟩
      rcases List.mem_map.mp hp₁_m with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hp₂ with ⟨b₂, hb₂, hp₂_m⟩
      rcases List.mem_map.mp hp₂_m with ⟨_, _, hEq⟩
      have hb_eq : b₂ = b₁ := (Prod.mk.inj hEq).2; subst hb_eq
      exact (of_decide_eq_true (List.mem_filter.mp hb₂).2).2
        (of_decide_eq_true (List.mem_filter.mp hb₁).2).2

    have he_inj : Function.Injective (cut2epmCrossFn K' C'₂) := fun _ _ hEq =>
      Fin.ext ((hNodupCross.getElem_inj_iff).mp hEq)

    have he_tet : ∀ k : Fin (cut2epmCrossEdges K' C'₂).length,
        ∃ t ∈ K'.tets, (cut2epmCrossFn K' C'₂ k).1 ∈ zhTetFinset t ∧
          (cut2epmCrossFn K' C'₂ k).2 ∈ zhTetFinset t := by
      intro k
      have hmem : cut2epmCrossFn K' C'₂ k ∈ cut2epmCrossEdges K' C'₂ := List.getElem_mem k.isLt
      unfold cut2epmCrossEdges at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · unfold cut2epmBdryCrossEdges at h1
        rcases List.mem_flatMap.mp h1 with ⟨b, _, hm⟩
        rcases List.mem_map.mp hm with ⟨u, hu, hEq⟩
        rw [← hEq]; exact (of_decide_eq_true (List.mem_filter.mp hu).2).2
      · unfold cut2epmIntCrossEdges at h2
        rcases List.mem_flatMap.mp h2 with ⟨b, _, hm⟩
        rcases List.mem_map.mp hm with ⟨u, hu, hEq⟩
        rw [← hEq]; exact (of_decide_eq_true (List.mem_filter.mp hu).2).2

    have hPiCast0 : ∀ i : Fin K'.n,
        cut2epmPiTot K' C'₂ h' c₁ δ (Pi.single (fc1tCast0 i) (1 : ℝ)) =
        (Pi.single i (1 : ℝ) : Fin K'.n → ℝ) := by
      intro i; ext r_i
      change (Pi.single (fc1tCast0 i) (1 : ℝ) : Fin (cut2epmBisMan K' C'₂).n → ℝ) (fc1tCast0 r_i) +
        ∑ k : Fin (cut2epmCrossEdges K' C'₂).length,
          (Pi.single (fc1tCast0 i) (1 : ℝ) : Fin (cut2epmBisMan K' C'₂).n → ℝ)
            (fc1tMidVert K'.n k) * _ =
        (Pi.single i (1 : ℝ) : Fin K'.n → ℝ) r_i
      have hSum0 : (∑ k : Fin (cut2epmCrossEdges K' C'₂).length,
          (Pi.single (fc1tCast0 i) (1 : ℝ) : Fin (cut2epmBisMan K' C'₂).n → ℝ)
            (fc1tMidVert K'.n k) *
            (if r_i = (cut2epmCrossFn K' C'₂ k).1 then 1 - cut2epmLamFn K' C'₂ h' c₁ δ k
             else if r_i = (cut2epmCrossFn K' C'₂ k).2 then cut2epmLamFn K' C'₂ h' c₁ δ k
             else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : fc1tMidVert K'.n k ≠ fc1tCast0 i := by
          intro hEq; have hv := congrArg Fin.val hEq
          dsimp [fc1tMidVert, fc1tCast0] at hv; have hi := i.isLt; omega
        rw [Pi.single_eq_of_ne hne, zero_mul]
      rw [hSum0, add_zero]
      have hCastEq : (fc1tCast0 r_i : Fin (cut2epmBisMan K' C'₂).n) = fc1tCast0 i ↔ r_i = i := by
        simp [fc1tCast0, Fin.ext_iff]
      by_cases hri : r_i = i
      · subst hri; simp
      · rw [Pi.single_eq_of_ne hri, Pi.single_eq_of_ne (mt hCastEq.mp hri)]

    have hPiMid : ∀ k : Fin (cut2epmCrossEdges K' C'₂).length,
        cut2epmPiTot K' C'₂ h' c₁ δ (Pi.single (fc1tMidVert K'.n k) (1 : ℝ)) =
        (1 - cut2epmLamFn K' C'₂ h' c₁ δ k) • (Pi.single (cut2epmCrossFn K' C'₂ k).1 (1 : ℝ)) +
        (cut2epmLamFn K' C'₂ h' c₁ δ k) • (Pi.single (cut2epmCrossFn K' C'₂ k).2 (1 : ℝ)) := by
      intro k
      have hub_ne : (cut2epmCrossFn K' C'₂ k).1 ≠ (cut2epmCrossFn K' C'₂ k).2 :=
        fun hEq => (hB11 k).2.1 (hEq ▸ (hB11 k).1)
      ext i
      change (Pi.single (fc1tMidVert K'.n k) (1 : ℝ) : Fin (cut2epmBisMan K' C'₂).n → ℝ)
          (fc1tCast0 i) +
        ∑ r : Fin (cut2epmCrossEdges K' C'₂).length,
          (Pi.single (fc1tMidVert K'.n k) (1 : ℝ) : Fin (cut2epmBisMan K' C'₂).n → ℝ)
            (fc1tMidVert K'.n r) * _ = _
      have hCast0 : (Pi.single (fc1tMidVert K'.n k) (1 : ℝ) : Fin (cut2epmBisMan K' C'₂).n → ℝ)
          (fc1tCast0 i) = 0 := by
        refine Pi.single_eq_of_ne ?_ 1
        intro hEq; have hv := congrArg Fin.val hEq
        dsimp [fc1tCast0, fc1tMidVert] at hv; have hi := i.isLt; omega
      rw [hCast0, zero_add, Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi1 : i = (cut2epmCrossFn K' C'₂ k).1
        · subst hi1; rw [if_pos rfl, Pi.single_eq_same, Pi.single_eq_of_ne hub_ne]; ring
        · rw [if_neg hi1, Pi.single_eq_of_ne hi1]
          by_cases hi2 : i = (cut2epmCrossFn K' C'₂ k).2
          · subst hi2; simp
          · rw [if_neg hi2, Pi.single_eq_of_ne hi2]; ring
      · intro r _ hrk
        have hne : fc1tMidVert K'.n r ≠ fc1tMidVert K'.n k := by
          intro hEq; apply hrk; apply Fin.ext
          have hv := congrArg Fin.val hEq; dsimp [fc1tMidVert] at hv; omega
        rw [Pi.single_eq_of_ne hne, zero_mul]
      · intro hAbs; exact absurd (Finset.mem_univ k) hAbs

    have hVertInBisCarr : ∀ x : Fin (cut2epmBisMan K' C'₂).n,
        (Pi.single x (1 : ℝ) : Fin (cut2epmBisMan K' C'₂).n → ℝ) ∈ (cut2epmBisMan K' C'₂).carrier := by
      intro x
      obtain ⟨τ, hτ, hxτ⟩ := hB1.2.2.2.1 x
      refine ⟨τ, hτ, fun i => by by_cases h : i = x <;> simp [h], by simp, fun i hi => ?_⟩
      by_cases hix : i = x
      · exact absurd (hix ▸ hxτ) hi
      · exact Pi.single_eq_of_ne hix 1

    have hLamIoo : ∀ k : Fin (cut2epmCrossEdges K' C'₂).length,
        0 < cut2epmLamFn K' C'₂ h' c₁ δ k ∧ cut2epmLamFn K' C'₂ h' c₁ δ k < 1 := by
      intro k
      let u_k := (cut2epmCrossFn K' C'₂ k).1
      let b_k := (cut2epmCrossFn K' C'₂ k).2
      let m_k := fc1tMidVert K'.n k
      let lam_k := cut2epmLamFn K' C'₂ h' c₁ δ k
      have hub_ne : (cut2epmCrossFn K' C'₂ k).1 ≠ (cut2epmCrossFn K' C'₂ k).2 :=
        fun hEq => (hB11 k).2.1 (hEq ▸ (hB11 k).1)
      rcases hMaps_π (hVertInBisCarr m_k) with ⟨_, _, hNonneg, _, _⟩
      have h1_nonneg : 0 ≤ 1 - lam_k := by
        have hval := hNonneg (cut2epmCrossFn K' C'₂ k).1
        dsimp only [m_k] at hval; rw [hPiMid k] at hval
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hub_ne, mul_one, mul_zero, add_zero] at hval
        exact hval
      have h0_nonneg : 0 ≤ lam_k := by
        have hval := hNonneg (cut2epmCrossFn K' C'₂ k).2
        dsimp only [m_k] at hval; rw [hPiMid k] at hval
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hub_ne.symm, mul_one, mul_zero, zero_add] at hval
        exact hval
      have hne0 : lam_k ≠ 0 := by
        intro h0
        have hEqPi : cut2epmPiTot K' C'₂ h' c₁ δ (Pi.single m_k 1) =
            cut2epmPiTot K' C'₂ h' c₁ δ (Pi.single (fc1tCast0 u_k) 1) := by
          rw [hPiMid k, hPiCast0 u_k]
          change (1 - lam_k) • Pi.single u_k 1 + lam_k • Pi.single b_k 1 = Pi.single u_k 1
          rw [h0]; simp
        have hEqW : (Pi.single m_k (1 : ℝ) : Fin (cut2epmBisMan K' C'₂).n → ℝ) =
            Pi.single (fc1tCast0 u_k) 1 :=
          (hLeft_σ _ (hVertInBisCarr m_k)).symm.trans
            ((congrArg σ_tot hEqPi).trans (hLeft_σ _ (hVertInBisCarr (fc1tCast0 u_k))))
        have hEval := congrFun hEqW m_k
        have hne_mk : m_k ≠ fc1tCast0 u_k := by
          intro hEq; have hv := congrArg Fin.val hEq
          dsimp [m_k, fc1tMidVert, fc1tCast0] at hv; have hu := u_k.isLt; omega
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne_mk] at hEval; norm_num at hEval
      have hne1 : lam_k ≠ 1 := by
        intro h1
        have hEqPi : cut2epmPiTot K' C'₂ h' c₁ δ (Pi.single m_k 1) =
            cut2epmPiTot K' C'₂ h' c₁ δ (Pi.single (fc1tCast0 b_k) 1) := by
          rw [hPiMid k, hPiCast0 b_k]
          change (1 - lam_k) • Pi.single u_k 1 + lam_k • Pi.single b_k 1 = Pi.single b_k 1
          rw [h1]; simp
        have hEqW : (Pi.single m_k (1 : ℝ) : Fin (cut2epmBisMan K' C'₂).n → ℝ) =
            Pi.single (fc1tCast0 b_k) 1 :=
          (hLeft_σ _ (hVertInBisCarr m_k)).symm.trans
            ((congrArg σ_tot hEqPi).trans (hLeft_σ _ (hVertInBisCarr (fc1tCast0 b_k))))
        have hEval := congrFun hEqW m_k
        have hne_mk : m_k ≠ fc1tCast0 b_k := by
          intro hEq; have hv := congrArg Fin.val hEq
          dsimp [m_k, fc1tMidVert, fc1tCast0] at hv; have hb := b_k.isLt; omega
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne_mk] at hEval; norm_num at hEval
      exact ⟨lt_of_le_of_ne h0_nonneg (Ne.symm hne0), lt_of_le_of_ne (by linarith) hne1⟩

    have hNodupK' : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1_K'.2.1

    have hBdryPairS0 : ∀ (j j' : Fin (cut2epmCrossEdges K' C'₂).length),
        j ≠ j' →
        (∃ F₀ : Finset (Fin (cut2epmBisMan K' C'₂).n),
          (cut2epmBisMan K' C'₂).isBdryFace F₀ ∧
          fc1tMidVert K'.n j ∈ F₀ ∧ fc1tMidVert K'.n j' ∈ F₀) →
        let S_0 : Finset (Fin K'.n) :=
          {(cut2epmCrossFn K' C'₂ j).1, (cut2epmCrossFn K' C'₂ j').1,
           (cut2epmCrossFn K' C'₂ j).2, (cut2epmCrossFn K' C'₂ j').2}
        S_0.card = 3 ∧ K'.isBdryFace S_0 := by
      intro j j' hjj' ⟨F₀, hF₀_bdry, hmv_F₀, hm'_F₀⟩ S_0
      have hExτ₀ : ∃ τ₀ ∈ (cut2epmBisMan K' C'₂).tets, F₀ ⊆ zhTetFinset τ₀ := by
        have hlen1 := hF₀_bdry.2
        have hne : (cut2epmBisMan K' C'₂).tets.filter
            (fun τ => decide (F₀ ⊆ zhTetFinset τ)) ≠ [] := by
          intro hnil; rw [hnil] at hlen1; simp at hlen1
        rcases List.exists_mem_of_ne_nil _ hne with ⟨τ₀, hτ₀⟩
        exact ⟨τ₀, (List.mem_filter.mp hτ₀).1, of_decide_eq_true (List.mem_filter.mp hτ₀).2⟩
      rcases hExτ₀ with ⟨τ₀, hτ₀, hF₀_τ₀⟩
      rcases List.mem_flatMap.mp (hB4 ▸ hτ₀) with ⟨t₀, ht₀, hτ₀_sub⟩
      obtain ⟨t_orig, ht_orig, _, hOrigMid⟩ :=
        hOriginIter (cut2epmCrossEdges K' C'₂).length [t₀] (cut2epmCrossFn K' C'₂) τ₀ hτ₀_sub
      rw [List.mem_singleton] at ht_orig; subst t_orig
      obtain ⟨hu_t0, hb_t0⟩ := hOrigMid j (hF₀_τ₀ hmv_F₀)
      obtain ⟨hu'_t0, hb'_t0⟩ := hOrigMid j' (hF₀_τ₀ hm'_F₀)
      have hS0_sub : S_0 ⊆ zhTetFinset t₀ := by
        intro x hx; simp only [S_0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hu_C2 : (cut2epmCrossFn K' C'₂ j).1 ∈ C'₂ := (hB11 j).1
      have hb_not : (cut2epmCrossFn K' C'₂ j).2 ∉ C'₂ := (hB11 j).2.1
      have hu'_C2 : (cut2epmCrossFn K' C'₂ j').1 ∈ C'₂ := (hB11 j').1
      have hb'_not : (cut2epmCrossFn K' C'₂ j').2 ∉ C'₂ := (hB11 j').2.1
      have hb_bdry : (cut2epmCrossFn K' C'₂ j).2 ∈ cut2epmBdryVerts K' :=
        ((hB11 j).2.2.2.1).mp ⟨F₀, hF₀_bdry, hmv_F₀⟩
      have hb'_bdry : (cut2epmCrossFn K' C'₂ j').2 ∈ cut2epmBdryVerts K' :=
        ((hB11 j').2.2.2.1).mp ⟨F₀, hF₀_bdry, hm'_F₀⟩
      obtain ⟨f_b, hf_b, hf_b_sub⟩ := hBdrySlice t₀ ht₀
        ⟨(cut2epmCrossFn K' C'₂ j).1, Finset.mem_inter.mpr ⟨hu_t0, hu_C2⟩⟩
        (cut2epmCrossFn K' C'₂ j).2
        (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_t0, hb_not⟩, hb_bdry⟩)
      have hS0_ne : S_0.Nonempty := ⟨(cut2epmCrossFn K' C'₂ j).1, by simp [S_0]⟩
      have hS0_verts : ∀ y ∈ S_0, ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ y ∈ f := by
        intro y hy; simp only [S_0, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact ⟨f_b, hf_b, hf_b_sub (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu_t0, hu_C2⟩))⟩
        · exact ⟨f_b, hf_b, hf_b_sub (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu'_t0, hu'_C2⟩))⟩
        · exact (hMemBdryVerts _).mp hb_bdry
        · exact (hMemBdryVerts _).mp hb'_bdry
      obtain ⟨hS0_le3, f_star, hf_star, hSub_fstar⟩ :=
        hBis_full K' hFC1_K' t₀ ht₀ S_0 hS0_sub hS0_ne hS0_verts
      have hPairNe : cut2epmCrossFn K' C'₂ j ≠ cut2epmCrossFn K' C'₂ j' :=
        fun hEq => hjj' (he_inj hEq)
      have hS0_union : S_0 = {(cut2epmCrossFn K' C'₂ j).1, (cut2epmCrossFn K' C'₂ j').1} ∪
          {(cut2epmCrossFn K' C'₂ j).2, (cut2epmCrossFn K' C'₂ j').2} := by
        ext y; simp only [S_0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hS0_disj : Disjoint
          ({(cut2epmCrossFn K' C'₂ j).1, (cut2epmCrossFn K' C'₂ j').1} : Finset (Fin K'.n))
          {(cut2epmCrossFn K' C'₂ j).2, (cut2epmCrossFn K' C'₂ j').2} := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        have hyC2 : y ∈ C'₂ := by
          rcases Finset.mem_insert.mp hy1 with rfl | hy1'
          · exact hu_C2
          · exact Finset.mem_singleton.mp hy1' ▸ hu'_C2
        rcases Finset.mem_insert.mp hy2 with rfl | hy2'
        · exact hb_not hyC2
        · exact hb'_not (Finset.mem_singleton.mp hy2' ▸ hyC2)
      have hCardGe3 : 3 ≤ S_0.card := by
        rw [hS0_union, Finset.card_union_of_disjoint hS0_disj]
        by_cases hu_eq : (cut2epmCrossFn K' C'₂ j).1 = (cut2epmCrossFn K' C'₂ j').1
        · have hb_ne : (cut2epmCrossFn K' C'₂ j).2 ≠ (cut2epmCrossFn K' C'₂ j').2 :=
            fun hb_eq => hPairNe (Prod.ext hu_eq hb_eq)
          rw [hu_eq, Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hb_ne]
        · rw [Finset.card_pair hu_eq]
          have hPos2 : 1 ≤ ({(cut2epmCrossFn K' C'₂ j).2,
              (cut2epmCrossFn K' C'₂ j').2} : Finset (Fin K'.n)).card :=
            Finset.card_pos.mpr ⟨(cut2epmCrossFn K' C'₂ j).2, by simp⟩
          omega
      have hS0_card3 : S_0.card = 3 := le_antisymm hS0_le3 hCardGe3
      have hEq_fstar : S_0 = f_star :=
        Finset.eq_of_subset_of_card_le hSub_fstar (by rw [hf_star.1, hS0_card3])
      exact ⟨hS0_card3, hEq_fstar ▸ hf_star⟩

    intro j
    let mv := fc1tMidVert K'.n j
    have hmv_lid : mv ∈ cut2epmVLid K' C'₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ mv, by dsimp [mv, fc1tMidVert]; omega⟩
    let lkBis := ((cut2epmBisMan K' C'₂).tets.filter
      (fun τ => decide (mv ∈ zhTetFinset τ))).map (fun τ => zhTetFinset τ \ {mv})
    constructor
    · intro m' hm'_inter
      let M_third := Finset.univ.filter (fun m'' : Fin (cut2epmBisMan K' C'₂).n =>
        m'' ∈ cut2epmVLid K' C'₂ \ {mv, m'} ∧
        ∃ τ ∈ (cut2epmBisMan K' C'₂).tets,
          ({mv, m', m''} : Finset (Fin (cut2epmBisMan K' C'₂).n)) ⊆ zhTetFinset τ)
      change 1 ≤ M_third.card ∧ M_third.card ≤ 2 ∧
        ((∃ e ∈ surf2BdryEdges (cut2epmBisMan K' C'₂).n lkBis, m' ∈ e) → M_third.card = 1)
      rcases Finset.mem_inter.mp hm'_inter with ⟨hm'_verts, hm'_lid⟩
      rcases (Finset.mem_filter.mp hm'_verts).2 with ⟨f₀, hf₀_lk, hm'_f₀⟩
      rcases List.mem_map.mp hf₀_lk with ⟨τ₀, hτ₀_flt, rfl⟩
      have hτ₀_mem : τ₀ ∈ (cut2epmBisMan K' C'₂).tets := (List.mem_filter.mp hτ₀_flt).1
      have hmv_τ₀ : mv ∈ zhTetFinset τ₀ := of_decide_eq_true (List.mem_filter.mp hτ₀_flt).2
      have hm'_τ₀ : m' ∈ zhTetFinset τ₀ := (Finset.mem_sdiff.mp hm'_f₀).1
      have hm'_ne_mv : m' ≠ mv := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hm'_f₀).2
      have hm'_ge : K'.n ≤ m'.val := (Finset.mem_filter.mp hm'_lid).2
      let j' : Fin (cut2epmCrossEdges K' C'₂).length := ⟨m'.val - K'.n, by have := m'.isLt; omega⟩
      have hm'_eq : fc1tMidVert K'.n j' = m' := Fin.ext (by dsimp [fc1tMidVert, j']; omega)
      have hjj' : j ≠ j' := fun hEq => hm'_ne_mv (hm'_eq ▸ congrArg (fc1tMidVert K'.n) hEq.symm)

      have hCardGe1 : 1 ≤ M_third.card := by
        rcases List.mem_flatMap.mp (hB4 ▸ hτ₀_mem) with ⟨t₀, ht₀, hτ₀_sub⟩
        have ht₀_C2_ne : (zhTetFinset t₀ ∩ C'₂).Nonempty := by
          by_contra hNotNe
          rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hNotNe
          have hSubEq := hB6 t₀ ht₀ hNotNe; dsimp only at hSubEq
          rw [hSubEq, List.mem_singleton] at hτ₀_sub; rw [hτ₀_sub] at hm'_τ₀
          have hImg0 : zhTetFinset
              (fc1iMapTet4 (@fc1tCast0 K'.n (cut2epmCrossEdges K' C'₂).length) t₀) =
              (zhTetFinset t₀).image (@fc1tCast0 K'.n (cut2epmCrossEdges K' C'₂).length) := by
            ext y; simp [zhTetFinset, fc1iMapTet4]
          rw [hImg0] at hm'_τ₀
          rcases Finset.mem_image.mp hm'_τ₀ with ⟨u₀, _, rfl⟩
          exact Nat.not_le_of_lt u₀.isLt hm'_ge
        obtain ⟨F_lid, hFlid3, hFlid_sub, hInter_sub, _, hExt1⟩ :=
          (hB12 t₀ ht₀ ht₀_C2_ne).2.1 τ₀ hτ₀_sub ⟨mv, Finset.mem_inter.mpr ⟨hmv_τ₀, hmv_lid⟩⟩
        have hPair_sub : ({mv, m'} : Finset _) ⊆ F_lid := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hInter_sub (Finset.mem_inter.mpr ⟨hmv_τ₀, hmv_lid⟩)
          · rw [Finset.mem_singleton.mp hx']
            exact hInter_sub (Finset.mem_inter.mpr ⟨hm'_τ₀, hm'_lid⟩)
        have hExσ : ∃ σ ∈ (cut2epmBisMan K' C'₂).tets, F_lid ⊆ zhTetFinset σ := by
          have hne : (cut2epmExtTetsRaw K' C'₂).filter
              (fun σ => decide (F_lid ⊆ zhTetFinset σ)) ≠ [] := by
            intro hnil; rw [hnil] at hExt1; simp at hExt1
          rcases List.exists_mem_of_ne_nil _ hne with ⟨σ, hσ⟩
          exact ⟨σ, (List.mem_filter.mp (List.mem_filter.mp hσ).1).1,
            of_decide_eq_true (List.mem_filter.mp hσ).2⟩
        rcases hExσ with ⟨σ, hσ, hFlid_σ⟩
        have hDiffCard : (F_lid \ {mv, m'}).card = 1 := by
          have hU := Finset.card_union_of_disjoint
            (Finset.sdiff_disjoint (s := {mv, m'}) (t := F_lid))
          rw [Finset.sdiff_union_of_subset hPair_sub, hFlid3, Finset.card_pair hm'_ne_mv.symm] at hU
          omega
        rcases Finset.card_pos.mp (by omega : 0 < (F_lid \ {mv, m'}).card) with ⟨m''₀, hm''₀⟩
        have hm''₀_Flid : m''₀ ∈ F_lid := (Finset.mem_sdiff.mp hm''₀).1
        have hm''₀_not : m''₀ ∉ ({mv, m'} : Finset _) := (Finset.mem_sdiff.mp hm''₀).2
        refine Finset.card_pos.mpr ⟨m''₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hFlid_sub hm''₀_Flid, hm''₀_not⟩, σ, hσ, ?_⟩⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hFlid_σ (hPair_sub (by simp))
        · exact hFlid_σ (hPair_sub (by simp))
        · exact hFlid_σ hm''₀_Flid

      let u_j := (cut2epmCrossFn K' C'₂ j).1
      let b_j := (cut2epmCrossFn K' C'₂ j).2
      let u_j' := (cut2epmCrossFn K' C'₂ j').1
      let b_j' := (cut2epmCrossFn K' C'₂ j').2
      let S_0 : Finset (Fin K'.n) := {u_j, u_j', b_j, b_j'}
      have hu_C2 : u_j ∈ C'₂ := (hB11 j).1
      have hb_not : b_j ∉ C'₂ := (hB11 j).2.1
      have hu'_C2 : u_j' ∈ C'₂ := (hB11 j').1
      have hb'_not : b_j' ∉ C'₂ := (hB11 j').2.1
      have hPairNe : cut2epmCrossFn K' C'₂ j ≠ cut2epmCrossFn K' C'₂ j' :=
        fun hEq => hjj' (he_inj hEq)
      have hS0_union : S_0 = {u_j, u_j'} ∪ {b_j, b_j'} := by
        ext y; simp only [S_0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hS0_disj : Disjoint ({u_j, u_j'} : Finset (Fin K'.n)) {b_j, b_j'} := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        have hyC2 : y ∈ C'₂ := by
          rcases Finset.mem_insert.mp hy1 with rfl | hy1'
          · exact hu_C2
          · exact Finset.mem_singleton.mp hy1' ▸ hu'_C2
        rcases Finset.mem_insert.mp hy2 with rfl | hy2'
        · exact hb_not hyC2
        · exact hb'_not (Finset.mem_singleton.mp hy2' ▸ hyC2)
      have hS0_card34 : S_0.card = 3 ∨ S_0.card = 4 := by
        rw [hS0_union, Finset.card_union_of_disjoint hS0_disj]
        by_cases hu_eq : u_j = u_j'
        · have hb_ne : b_j ≠ b_j' := fun hb_eq => hPairNe (Prod.ext hu_eq hb_eq)
          left
          have h1 : ({u_j, u_j'} : Finset (Fin K'.n)).card = 1 := by
            rw [hu_eq, Finset.pair_eq_singleton, Finset.card_singleton]
          rw [h1, Finset.card_pair hb_ne]
        · rw [Finset.card_pair hu_eq]
          by_cases hb_eq : b_j = b_j'
          · left
            have h2 : ({b_j, b_j'} : Finset (Fin K'.n)).card = 1 := by
              rw [hb_eq, Finset.pair_eq_singleton, Finset.card_singleton]
            rw [h2]
          · right; rw [Finset.card_pair hb_eq]

      have hParentHasS0 : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
          (τ : Fin (cut2epmBisMan K' C'₂).n × Fin (cut2epmBisMan K' C'₂).n ×
               Fin (cut2epmBisMan K' C'₂).n × Fin (cut2epmBisMan K' C'₂).n),
          τ ∈ fc1tIterTets (cut2epmCrossEdges K' C'₂).length [t] (cut2epmCrossFn K' C'₂) →
          mv ∈ zhTetFinset τ → m' ∈ zhTetFinset τ → S_0 ⊆ zhTetFinset t := by
        intro t τ hτ_sub hmv_τ hm'_τ
        obtain ⟨t_orig, ht_orig, _, hOrigMid⟩ :=
          hOriginIter (cut2epmCrossEdges K' C'₂).length [t] (cut2epmCrossFn K' C'₂) τ hτ_sub
        rw [List.mem_singleton] at ht_orig; subst t_orig
        obtain ⟨h1, h2⟩ := hOrigMid j hmv_τ
        obtain ⟨h3, h4⟩ := hOrigMid j' (hm'_eq.symm ▸ hm'_τ)
        intro y hy; simp only [S_0, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption

      have hExParentS0 : ∃ t₀ ∈ K'.tets, S_0 ⊆ zhTetFinset t₀ := by
        rcases List.mem_flatMap.mp (hB4 ▸ hτ₀_mem) with ⟨t₀, ht₀, hτ₀_sub⟩
        exact ⟨t₀, ht₀, hParentHasS0 t₀ τ₀ hτ₀_sub hmv_τ₀ hm'_τ₀⟩

      let M_t : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
          Finset (Fin (cut2epmBisMan K' C'₂).n) := fun t =>
        Finset.univ.filter (fun m'' : Fin (cut2epmBisMan K' C'₂).n =>
          m'' ∈ cut2epmVLid K' C'₂ \ {mv, m'} ∧
          ∃ τ ∈ fc1tIterTets (cut2epmCrossEdges K' C'₂).length [t] (cut2epmCrossFn K' C'₂),
            ({mv, m', m''} : Finset (Fin (cut2epmBisMan K' C'₂).n)) ⊆ zhTetFinset τ)
      let T_S0 := K'.tets.toFinset.filter (fun t => S_0 ⊆ zhTetFinset t)
      have hM_biUnion : M_third = T_S0.biUnion M_t := by
        ext m''
        simp only [M_third, T_S0, M_t, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, List.mem_toFinset]
        constructor
        · rintro ⟨hm''_lid, τ, hτ, hSub_τ⟩
          have hτ_flat : τ ∈ K'.tets.flatMap
              (fun t => fc1tIterTets (cut2epmCrossEdges K' C'₂).length [t] (cut2epmCrossFn K' C'₂)) := by
            rw [← hB4]; exact hτ
          rcases List.mem_flatMap.mp hτ_flat with ⟨t, ht, hτ_sub⟩
          exact ⟨t, ⟨ht, hParentHasS0 t τ hτ_sub (hSub_τ (by simp)) (hSub_τ (by simp))⟩,
            hm''_lid, τ, hτ_sub, hSub_τ⟩
        · rintro ⟨t, ⟨ht, _⟩, hm''_lid, τ, hτ_sub, hSub_τ⟩
          have hτ : τ ∈ (cut2epmBisMan K' C'₂).tets := by
            rw [hB4]; exact List.mem_flatMap.mpr ⟨t, ht, hτ_sub⟩
          exact ⟨hm''_lid, τ, hτ, hSub_τ⟩

      let pairOf : Fin (cut2epmBisMan K' C'₂).n → Fin K'.n × Fin K'.n := fun x =>
        if h : K'.n ≤ x.val then
          cut2epmCrossFn K' C'₂ ⟨x.val - K'.n, by
            have hx_lt : x.val < K'.n + (cut2epmCrossEdges K' C'₂).length := x.isLt; omega⟩
        else (u_j, b_j)
      have hPairOf_mid : ∀ k : Fin (cut2epmCrossEdges K' C'₂).length,
          pairOf (fc1tMidVert K'.n k) = cut2epmCrossFn K' C'₂ k := by
        intro k
        have hk_ge : K'.n ≤ (fc1tMidVert K'.n k).val := by dsimp [fc1tMidVert]; omega
        dsimp only [pairOf]; rw [dif_pos hk_ge]; congr 1
        apply Fin.ext; dsimp [fc1tMidVert]; omega
      have hPairOf_inj : Set.InjOn pairOf (cut2epmVLid K' C'₂) := by
        intro x₁ hx₁ x₂ hx₂ hEq
        have h1 : K'.n ≤ x₁.val := (Finset.mem_filter.mp hx₁).2
        have h2 : K'.n ≤ x₂.val := (Finset.mem_filter.mp hx₂).2
        dsimp only [pairOf] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
        have hIdx := congrArg Fin.val (he_inj hEq); dsimp at hIdx
        exact Fin.ext (by omega)

      have hLocalBound : ∀ t ∈ T_S0,
          (M_t t).card ≤ 2 ∧ (S_0.card = 3 → (M_t t).card ≤ 1) := by
        intro t ht_S0
        have ht : t ∈ K'.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht_S0).1
        have hS0_t : S_0 ⊆ zhTetFinset t := (Finset.mem_filter.mp ht_S0).2
        let A_t := zhTetFinset t ∩ C'₂
        let B_t := zhTetFinset t \ C'₂
        let P_t := A_t ×ˢ B_t
        have hUnionAB : A_t ∪ B_t = zhTetFinset t := by
          ext y; simp only [A_t, B_t, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hy : y ∈ C'₂ <;> simp [hy]
        have hDisjAB : Disjoint A_t B_t :=
          Finset.disjoint_left.mpr fun _ hx1 hx2 =>
            (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
        have hAt_B_card : A_t.card + B_t.card = 4 := by
          have hU := Finset.card_union_of_disjoint hDisjAB
          rw [hUnionAB, hFC1_K'.2.2.1 t ht] at hU; exact hU.symm
        have hu_At : u_j ∈ A_t := Finset.mem_inter.mpr ⟨hS0_t (by simp [S_0]), hu_C2⟩
        have hb_Bt : b_j ∈ B_t := Finset.mem_sdiff.mpr ⟨hS0_t (by simp [S_0]), hb_not⟩
        have hAt_pos : 1 ≤ A_t.card := Finset.card_pos.mpr ⟨u_j, hu_At⟩
        have hBt_pos : 1 ≤ B_t.card := Finset.card_pos.mpr ⟨b_j, hb_Bt⟩
        have hPt_le4 : P_t.card ≤ 4 := by
          rw [Finset.card_product]
          have hCases : A_t.card = 1 ∨ A_t.card = 2 ∨ A_t.card = 3 := by omega
          rcases hCases with h1 | h2 | h3
          · rw [h1]; omega
          · rw [h2]; omega
          · rw [h3]; omega
        have h_ej_Pt : cut2epmCrossFn K' C'₂ j ∈ P_t := Finset.mem_product.mpr ⟨hu_At, hb_Bt⟩
        have h_ej'_Pt : cut2epmCrossFn K' C'₂ j' ∈ P_t :=
          Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hS0_t (by simp [S_0, u_j']), hu'_C2⟩,
            Finset.mem_sdiff.mpr ⟨hS0_t (by simp [S_0, b_j']), hb'_not⟩⟩
        have hSub_Pt : (M_t t).image pairOf ⊆
            P_t \ {cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'} := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨m'', hm'', rfl⟩
          rcases (Finset.mem_filter.mp hm'').2 with ⟨hm''_sdiff, τ, hτ_sub, hSub_τ⟩
          rcases Finset.mem_sdiff.mp hm''_sdiff with ⟨hm''_lid, hm''_not⟩
          have hm''_ge : K'.n ≤ m''.val := (Finset.mem_filter.mp hm''_lid).2
          let j'' : Fin (cut2epmCrossEdges K' C'₂).length :=
            ⟨m''.val - K'.n, by
              have hm''_lt : m''.val < K'.n + (cut2epmCrossEdges K' C'₂).length := m''.isLt; omega⟩
          have hm''_eq : fc1tMidVert K'.n j'' = m'' := Fin.ext (by dsimp [fc1tMidVert, j'']; omega)
          rw [← hm''_eq, hPairOf_mid j'']
          obtain ⟨t_orig, ht_orig, _, hOrigMid⟩ :=
            hOriginIter (cut2epmCrossEdges K' C'₂).length [t] (cut2epmCrossFn K' C'₂) τ hτ_sub
          rw [List.mem_singleton] at ht_orig; subst t_orig
          obtain ⟨hu''_t, hb''_t⟩ := hOrigMid j'' (hm''_eq.symm ▸ hSub_τ (by simp))
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_inter.mpr ⟨hu''_t, (hB11 j'').1⟩,
             Finset.mem_sdiff.mpr ⟨hb''_t, (hB11 j'').2.1⟩⟩, ?_⟩
          intro hInPair
          rcases Finset.mem_insert.mp hInPair with hEq1 | hEq2
          · exact hm''_not (by rw [← hm''_eq, he_inj hEq1]; simp [mv])
          · exact hm''_not (by rw [← hm''_eq, he_inj (Finset.mem_singleton.mp hEq2), hm'_eq]; simp)
        have hMt_sub_lid : M_t t ⊆ cut2epmVLid K' C'₂ := fun x hx =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).2.1).1
        have hMt_card_img : ((M_t t).image pairOf).card = (M_t t).card :=
          Finset.card_image_of_injOn (hPairOf_inj.mono hMt_sub_lid)
        have hPairSubPt : ({cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'} : Finset _) ⊆ P_t := by
          intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact h_ej_Pt
          · exact Finset.mem_singleton.mp hp' ▸ h_ej'_Pt
        have hPairCard2 : ({cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'} : Finset _).card = 2 :=
          Finset.card_pair hPairNe
        have hRemCard : (P_t \ {cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'}).card + 2 =
            P_t.card := by
          have hU := Finset.card_union_of_disjoint
            (Finset.sdiff_disjoint (t := P_t)
              (s := {cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'}))
          rw [Finset.sdiff_union_of_subset hPairSubPt, hPairCard2] at hU; exact hU.symm
        have hMt_le2 : (M_t t).card ≤ 2 := by
          have h1 : (M_t t).card ≤
              (P_t \ {cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'}).card := by
            rw [← hMt_card_img]; exact Finset.card_le_card hSub_Pt
          omega
        refine ⟨hMt_le2, ?_⟩
        intro hS0_3
        by_cases hAt2 : A_t.card = 2
        · have hBt2 : B_t.card = 2 := by omega
          by_contra hNotLe1
          have hMt_eq2 : (M_t t).card = 2 := by omega
          have hPt_card4 : P_t.card = 4 := by rw [Finset.card_product, hAt2, hBt2]
          have hImgEqRem : (M_t t).image pairOf =
              P_t \ {cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'} :=
            Finset.eq_of_subset_of_card_le hSub_Pt (by rw [hMt_card_img]; omega)
          let All4 := M_t t ∪ {mv, m'}
          have hAll4_lid : All4 ⊆ cut2epmVLid K' C'₂ := by
            intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact hMt_sub_lid hx1
            · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
              · exact hmv_lid
              · exact Finset.mem_singleton.mp hx2' ▸ hm'_lid
          have hAll4_img : All4.image pairOf = P_t := by
            dsimp only [All4]; rw [Finset.image_union, hImgEqRem]
            have hPairImg : ({mv, m'} : Finset _).image pairOf =
                {cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'} := by
              rw [Finset.image_insert, Finset.image_singleton,
                hPairOf_mid j, ← hm'_eq, hPairOf_mid j']
            rw [hPairImg]; exact Finset.sdiff_union_of_subset hPairSubPt
          rcases Finset.card_eq_two.mp hAt2 with ⟨u₀, u₁, hu01_ne, hAt_eq⟩
          rcases Finset.card_eq_two.mp hBt2 with ⟨b₀, b₁, hb01_ne, hBt_eq⟩
          have hInPt : ∀ a ∈ A_t, ∀ b ∈ B_t, ∃ k : Fin (cut2epmCrossEdges K' C'₂).length,
              fc1tMidVert K'.n k ∈ All4 ∧ cut2epmCrossFn K' C'₂ k = (a, b) := by
            intro a ha b hb
            have hp : (a, b) ∈ All4.image pairOf := hAll4_img ▸ Finset.mem_product.mpr ⟨ha, hb⟩
            rcases Finset.mem_image.mp hp with ⟨x, hx_All4, hx_pair⟩
            have hx_ge : K'.n ≤ x.val := (Finset.mem_filter.mp (hAll4_lid hx_All4)).2
            let k : Fin (cut2epmCrossEdges K' C'₂).length :=
              ⟨x.val - K'.n, by
                have hx_lt : x.val < K'.n + (cut2epmCrossEdges K' C'₂).length := x.isLt; omega⟩
            have hxk : fc1tMidVert K'.n k = x := Fin.ext (by dsimp [fc1tMidVert, k]; omega)
            rw [← hxk, hPairOf_mid k] at hx_pair
            exact ⟨k, hxk.symm ▸ hx_All4, hx_pair⟩
          obtain ⟨j00, hj00_mem, hj00_eq⟩ := hInPt u₀ (hAt_eq ▸ by simp) b₀ (hBt_eq ▸ by simp)
          obtain ⟨j10, hj10_mem, hj10_eq⟩ := hInPt u₁ (hAt_eq ▸ by simp) b₀ (hBt_eq ▸ by simp)
          obtain ⟨j01, hj01_mem, hj01_eq⟩ := hInPt u₀ (hAt_eq ▸ by simp) b₁ (hBt_eq ▸ by simp)
          obtain ⟨j11, hj11_mem, hj11_eq⟩ := hInPt u₁ (hAt_eq ▸ by simp) b₁ (hBt_eq ▸ by simp)
          let m00 : Fin (cut2epmBisMan K' C'₂).n := fc1tMidVert K'.n j00
          let m10 : Fin (cut2epmBisMan K' C'₂).n := fc1tMidVert K'.n j10
          let m01 : Fin (cut2epmBisMan K' C'₂).n := fc1tMidVert K'.n j01
          let m11 : Fin (cut2epmBisMan K' C'₂).n := fc1tMidVert K'.n j11
          have hm_ne : ∀ {k₁ k₂ : Fin (cut2epmCrossEdges K' C'₂).length},
              cut2epmCrossFn K' C'₂ k₁ ≠ cut2epmCrossFn K' C'₂ k₂ →
              (fc1tMidVert K'.n k₁ : Fin (cut2epmBisMan K' C'₂).n) ≠ fc1tMidVert K'.n k₂ := by
            intro k₁ k₂ hne hEq; apply hne; congr 1; apply Fin.ext
            have hv := congrArg Fin.val hEq; dsimp [fc1tMidVert] at hv; omega
          have hm00_10 : m00 ≠ m10 := hm_ne (by rw [hj00_eq, hj10_eq]; intro h; exact hu01_ne (Prod.mk.inj h).1)
          have hm00_01 : m00 ≠ m01 := hm_ne (by rw [hj00_eq, hj01_eq]; intro h; exact hb01_ne (Prod.mk.inj h).2)
          have hm00_11 : m00 ≠ m11 := hm_ne (by rw [hj00_eq, hj11_eq]; intro h; exact hu01_ne (Prod.mk.inj h).1)
          have hm10_01 : m10 ≠ m01 := hm_ne (by rw [hj10_eq, hj01_eq]; intro h; exact hu01_ne.symm (Prod.mk.inj h).1)
          have hm10_11 : m10 ≠ m11 := hm_ne (by rw [hj10_eq, hj11_eq]; intro h; exact hb01_ne (Prod.mk.inj h).2)
          have hm01_11 : m01 ≠ m11 := hm_ne (by rw [hj01_eq, hj11_eq]; intro h; exact hu01_ne (Prod.mk.inj h).1)
          have hAll4_card : All4.card = 4 := by
            have hDisj_All4 : Disjoint (M_t t) {mv, m'} :=
              Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).2.1).2
            rw [Finset.card_union_of_disjoint hDisj_All4, hMt_eq2, Finset.card_pair hm'_ne_mv.symm]
          have hFour_sub : ({m00, m10, m01, m11} : Finset (Fin (cut2epmBisMan K' C'₂).n)) ⊆ All4 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hFour_card : ({m00, m10, m01, m11} : Finset (Fin (cut2epmBisMan K' C'₂).n)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, hm00_10, hm00_01, hm00_11, or_self, not_false_eq_true]),
                Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, hm10_01, hm10_11, or_self, not_false_eq_true]),
                Finset.card_pair hm01_11]
          have hAll4_eq : All4 = ({m00, m10, m01, m11} : Finset (Fin (cut2epmBisMan K' C'₂).n)) :=
            (Finset.eq_of_subset_of_card_le hFour_sub (by rw [hAll4_card, hFour_card])).symm
          let D1 : Finset (Fin (cut2epmBisMan K' C'₂).n) := {m00, m11}
          let D2 : Finset (Fin (cut2epmBisMan K' C'₂).n) := {m10, m01}
          have hFour_D12 : ({m00, m10, m01, m11} : Finset (Fin (cut2epmBisMan K' C'₂).n)) = D1 ∪ D2 := by
            ext x; simp only [D1, D2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by
              rcases h with h | h | h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact Or.inl (Or.inr h),
              fun h => by
              rcases h with (h | h) | (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))⟩
          have hAll4_D12 : All4 = D1 ∪ D2 := hAll4_eq.trans hFour_D12
          have hTetCard4 : (A_t ∪ B_t).card = 4 := by rw [hUnionAB, hFC1_K'.2.2.1 t ht]
          have hAtBt_eq4 : ({u₀, u₁, b₀, b₁} : Finset (Fin K'.n)).card = 4 := by
            have hEqU : A_t ∪ B_t = {u₀, u₁, b₀, b₁} := by
              rw [hAt_eq, hBt_eq]; ext y
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by
                rcases h with (h | h) | (h | h)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr h)),
                fun h => by
                rcases h with h | h | h | h
                · exact Or.inl (Or.inl h)
                · exact Or.inl (Or.inr h)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)⟩
            rwa [← hEqU]
          have hNotSubD1 : ¬ (({mv, m'} : Finset _) ⊆ D1) := by
            intro hSubD1
            have hEqD1 : ({mv, m'} : Finset _) = D1 :=
              Finset.eq_of_subset_of_card_le hSubD1
                (by rw [Finset.card_pair hm00_11, Finset.card_pair hm'_ne_mv.symm])
            have hImgD1 : (({mv, m'} : Finset _).image pairOf) = {(u₀, b₀), (u₁, b₁)} := by
              rw [hEqD1]; simp [D1, m00, m11, hPairOf_mid, hj00_eq, hj11_eq]
            have hPairEq : ({cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'} : Finset _) =
                {(u₀, b₀), (u₁, b₁)} := by
              rw [← hImgD1, Finset.image_insert, Finset.image_singleton,
                hPairOf_mid j, ← hm'_eq, hPairOf_mid j']
            have hS0_eq4 : S_0 = {u₀, u₁, b₀, b₁} := by
              have h1 : cut2epmCrossFn K' C'₂ j ∈ ({(u₀, b₀), (u₁, b₁)} : Finset _) := hPairEq ▸ by simp
              have h2 : cut2epmCrossFn K' C'₂ j' ∈ ({(u₀, b₀), (u₁, b₁)} : Finset _) := hPairEq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact absurd (h1.trans h2.symm) hPairNe
              · dsimp only [S_0, u_j, b_j, u_j', b_j']
                rw [show (cut2epmCrossFn K' C'₂ j).1 = u₀ from (Prod.mk.inj h1).1,
                    show (cut2epmCrossFn K' C'₂ j).2 = b₀ from (Prod.mk.inj h1).2,
                    show (cut2epmCrossFn K' C'₂ j').1 = u₁ from (Prod.mk.inj h2).1,
                    show (cut2epmCrossFn K' C'₂ j').2 = b₁ from (Prod.mk.inj h2).2]
              · dsimp only [S_0, u_j, b_j, u_j', b_j']
                rw [show (cut2epmCrossFn K' C'₂ j).1 = u₁ from (Prod.mk.inj h1).1,
                    show (cut2epmCrossFn K' C'₂ j).2 = b₁ from (Prod.mk.inj h1).2,
                    show (cut2epmCrossFn K' C'₂ j').1 = u₀ from (Prod.mk.inj h2).1,
                    show (cut2epmCrossFn K' C'₂ j').2 = b₀ from (Prod.mk.inj h2).2]
                ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by
                  rcases h with h | h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inr (Or.inr (Or.inl h)),
                  fun h => by
                  rcases h with h | h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inr (Or.inr (Or.inl h))⟩
              · exact absurd (h1.trans h2.symm) hPairNe
            rw [hS0_eq4, hAtBt_eq4] at hS0_3; norm_num at hS0_3
          have hNotSubD2 : ¬ (({mv, m'} : Finset _) ⊆ D2) := by
            intro hSubD2
            have hEqD2 : ({mv, m'} : Finset _) = D2 :=
              Finset.eq_of_subset_of_card_le hSubD2
                (by rw [Finset.card_pair hm10_01, Finset.card_pair hm'_ne_mv.symm])
            have hImgD2 : (({mv, m'} : Finset _).image pairOf) = {(u₁, b₀), (u₀, b₁)} := by
              rw [hEqD2]; simp [D2, m10, m01, hPairOf_mid, hj10_eq, hj01_eq]
            have hPairEq : ({cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'} : Finset _) =
                {(u₁, b₀), (u₀, b₁)} := by
              rw [← hImgD2, Finset.image_insert, Finset.image_singleton,
                hPairOf_mid j, ← hm'_eq, hPairOf_mid j']
            have hS0_eq4 : S_0 = {u₀, u₁, b₀, b₁} := by
              have h1 : cut2epmCrossFn K' C'₂ j ∈ ({(u₁, b₀), (u₀, b₁)} : Finset _) := hPairEq ▸ by simp
              have h2 : cut2epmCrossFn K' C'₂ j' ∈ ({(u₁, b₀), (u₀, b₁)} : Finset _) := hPairEq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact absurd (h1.trans h2.symm) hPairNe
              · dsimp only [S_0, u_j, b_j, u_j', b_j']
                rw [show (cut2epmCrossFn K' C'₂ j).1 = u₁ from (Prod.mk.inj h1).1,
                    show (cut2epmCrossFn K' C'₂ j).2 = b₀ from (Prod.mk.inj h1).2,
                    show (cut2epmCrossFn K' C'₂ j').1 = u₀ from (Prod.mk.inj h2).1,
                    show (cut2epmCrossFn K' C'₂ j').2 = b₁ from (Prod.mk.inj h2).2]
                ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by
                  rcases h with h | h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr h)),
                  fun h => by
                  rcases h with h | h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr h))⟩
              · dsimp only [S_0, u_j, b_j, u_j', b_j']
                rw [show (cut2epmCrossFn K' C'₂ j).1 = u₀ from (Prod.mk.inj h1).1,
                    show (cut2epmCrossFn K' C'₂ j).2 = b₁ from (Prod.mk.inj h1).2,
                    show (cut2epmCrossFn K' C'₂ j').1 = u₁ from (Prod.mk.inj h2).1,
                    show (cut2epmCrossFn K' C'₂ j').2 = b₀ from (Prod.mk.inj h2).2]
                ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by
                  rcases h with h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inr (Or.inr (Or.inl h)),
                  fun h => by
                  rcases h with h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inr (Or.inr (Or.inl h))⟩
              · exact absurd (h1.trans h2.symm) hPairNe
            rw [hS0_eq4, hAtBt_eq4] at hS0_3; norm_num at hS0_3
          have hmv_D12 : mv ∈ D1 ∪ D2 := hAll4_D12 ▸ Finset.mem_union_right _ (by simp)
          have hm'_D12 : m' ∈ D1 ∪ D2 := hAll4_D12 ▸ Finset.mem_union_right _ (by simp)
          have hEx_τA : ∃ τ_A ∈ fc1tIterTets (cut2epmCrossEdges K' C'₂).length [t]
              (cut2epmCrossFn K' C'₂), D1 ⊆ zhTetFinset τ_A := by
            have hMeetD1 : ∃ x ∈ ({mv, m'} : Finset _), x ∈ D1 := by
              by_contra hNo; apply hNotSubD2; intro x hx
              have hxD12 : x ∈ D1 ∪ D2 := by
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hmv_D12
                · exact Finset.mem_singleton.mp hx' ▸ hm'_D12
              rcases Finset.mem_union.mp hxD12 with hx1 | hx2
              · exfalso; exact hNo ⟨x, hx, hx1⟩
              · exact hx2
            have hDiffD1 : ∃ y ∈ D1, y ∉ ({mv, m'} : Finset _) := by
              by_contra hAll; apply hNotSubD1
              have hD1Sub : D1 ⊆ {mv, m'} := fun y hy => by by_contra hny; exact hAll ⟨y, hy, hny⟩
              exact (Finset.eq_of_subset_of_card_le hD1Sub
                (by rw [Finset.card_pair hm'_ne_mv.symm, Finset.card_pair hm00_11])).ge
            rcases hMeetD1 with ⟨d₁, hd₁_pair, hd₁_D1⟩
            rcases hDiffD1 with ⟨d'₁, hd'₁_D1, hd'₁_not⟩
            have hd'₁_All4 : d'₁ ∈ All4 := hAll4_D12 ▸ Finset.mem_union_left _ hd'₁_D1
            have hd'₁_Mt : d'₁ ∈ M_t t := by
              rcases Finset.mem_union.mp hd'₁_All4 with hMt | hPair
              · exact hMt
              · exact absurd hPair hd'₁_not
            rcases (Finset.mem_filter.mp hd'₁_Mt).2.2 with ⟨τ_A, hτ_A, hSub_A⟩
            have hne_d : d₁ ≠ d'₁ := fun hEq => hd'₁_not (hEq ▸ hd₁_pair)
            have hD1_eq : D1 = {d₁, d'₁} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact hd₁_D1
                · exact Finset.mem_singleton.mp hz' ▸ hd'₁_D1
              · rw [Finset.card_pair hm00_11, Finset.card_pair hne_d]
            refine ⟨τ_A, hτ_A, ?_⟩; rw [hD1_eq]; intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · rcases Finset.mem_insert.mp hd₁_pair with rfl | hd₁'
              · exact hSub_A (by simp)
              · rw [Finset.mem_singleton.mp hd₁']; exact hSub_A (by simp)
            · rw [Finset.mem_singleton.mp hz']; exact hSub_A (by simp)
          have hEx_τB : ∃ τ_B ∈ fc1tIterTets (cut2epmCrossEdges K' C'₂).length [t]
              (cut2epmCrossFn K' C'₂), D2 ⊆ zhTetFinset τ_B := by
            have hMeetD2 : ∃ x ∈ ({mv, m'} : Finset _), x ∈ D2 := by
              by_contra hNo; apply hNotSubD1; intro x hx
              have hxD12 : x ∈ D1 ∪ D2 := by
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hmv_D12
                · exact Finset.mem_singleton.mp hx' ▸ hm'_D12
              rcases Finset.mem_union.mp hxD12 with hx1 | hx2
              · exact hx1
              · exfalso; exact hNo ⟨x, hx, hx2⟩
            have hDiffD2 : ∃ y ∈ D2, y ∉ ({mv, m'} : Finset _) := by
              by_contra hAll; apply hNotSubD2
              have hD2Sub : D2 ⊆ {mv, m'} := fun y hy => by by_contra hny; exact hAll ⟨y, hy, hny⟩
              exact (Finset.eq_of_subset_of_card_le hD2Sub
                (by rw [Finset.card_pair hm'_ne_mv.symm, Finset.card_pair hm10_01])).ge
            rcases hMeetD2 with ⟨d₂, hd₂_pair, hd₂_D2⟩
            rcases hDiffD2 with ⟨d'₂, hd'₂_D2, hd'₂_not⟩
            have hd'₂_All4 : d'₂ ∈ All4 := hAll4_D12 ▸ Finset.mem_union_right _ hd'₂_D2
            have hd'₂_Mt : d'₂ ∈ M_t t := by
              rcases Finset.mem_union.mp hd'₂_All4 with hMt | hPair
              · exact hMt
              · exact absurd hPair hd'₂_not
            rcases (Finset.mem_filter.mp hd'₂_Mt).2.2 with ⟨τ_B, hτ_B, hSub_B⟩
            have hne_d : d₂ ≠ d'₂ := fun hEq => hd'₂_not (hEq ▸ hd₂_pair)
            have hD2_eq : D2 = {d₂, d'₂} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact hd₂_D2
                · exact Finset.mem_singleton.mp hz' ▸ hd'₂_D2
              · rw [Finset.card_pair hm10_01, Finset.card_pair hne_d]
            refine ⟨τ_B, hτ_B, ?_⟩; rw [hD2_eq]; intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · rcases Finset.mem_insert.mp hd₂_pair with rfl | hd₂'
              · exact hSub_B (by simp)
              · rw [Finset.mem_singleton.mp hd₂']; exact hSub_B (by simp)
            · rw [Finset.mem_singleton.mp hz']; exact hSub_B (by simp)
          obtain ⟨τ_A, hτ_A_sub, hD1_τA⟩ := hEx_τA
          obtain ⟨τ_B, hτ_B_sub, hD2_τB⟩ := hEx_τB
          have hτ_A : τ_A ∈ (cut2epmBisMan K' C'₂).tets := by
            rw [hB4]; exact List.mem_flatMap.mpr ⟨t, ht, hτ_A_sub⟩
          have hτ_B : τ_B ∈ (cut2epmBisMan K' C'₂).tets := by
            rw [hB4]; exact List.mem_flatMap.mpr ⟨t, ht, hτ_B_sub⟩
          let lam₀ := cut2epmLamFn K' C'₂ h' c₁ δ j00
          let lam₁ := cut2epmLamFn K' C'₂ h' c₁ δ j01
          have hlam10 : cut2epmLamFn K' C'₂ h' c₁ δ j10 = lam₀ := by
            dsimp only [lam₀, cut2epmLamFn]; rw [hj00_eq, hj10_eq]
          have hlam11 : cut2epmLamFn K' C'₂ h' c₁ δ j11 = lam₁ := by
            dsimp only [lam₁, cut2epmLamFn]; rw [hj01_eq, hj11_eq]
          obtain ⟨hlam₀_0, hlam₀_1⟩ := hLamIoo j00
          obtain ⟨hlam₁_0, hlam₁_1⟩ := hLamIoo j01
          let D_den : ℝ := (1 - lam₀) + (1 - lam₁)
          have hD_pos : 0 < D_den := by dsimp [D_den]; linarith
          have hD_ne : D_den ≠ 0 := ne_of_gt hD_pos
          let α : ℝ := (1 - lam₁) / D_den
          let β : ℝ := (1 - lam₀) / D_den
          have hα_pos : 0 < α := div_pos (by linarith) hD_pos
          have hβ_pos : 0 < β := div_pos (by linarith) hD_pos
          have hαβ_sum : α + β = 1 := by
            dsimp only [α, β]
            rw [← add_div, show (1 - lam₁) + (1 - lam₀) = D_den by dsimp [D_den]; ring]
            exact div_self hD_ne
          let w_A : Fin (cut2epmBisMan K' C'₂).n → ℝ :=
            α • Pi.single m00 (1 : ℝ) + β • Pi.single m11 (1 : ℝ)
          let w_B : Fin (cut2epmBisMan K' C'₂).n → ℝ :=
            α • Pi.single m10 (1 : ℝ) + β • Pi.single m01 (1 : ℝ)
          have hEdgeInSimp : ∀ {p₁ p₂ : Fin (cut2epmBisMan K' C'₂).n}
              {τ : Fin (cut2epmBisMan K' C'₂).n × Fin (cut2epmBisMan K' C'₂).n ×
                   Fin (cut2epmBisMan K' C'₂).n × Fin (cut2epmBisMan K' C'₂).n},
              p₁ ≠ p₂ → ({p₁, p₂} : Finset _) ⊆ zhTetFinset τ →
              (α • Pi.single p₁ (1 : ℝ) + β • Pi.single p₂ (1 : ℝ)) ∈
                zhSimplexCarrier (cut2epmBisMan K' C'₂).n (zhTetFinset τ) := by
            intro p₁ p₂ τ _ hSub
            refine ⟨?_, ?_, ?_⟩
            · intro x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              refine add_nonneg (mul_nonneg (le_of_lt hα_pos) ?_) (mul_nonneg (le_of_lt hβ_pos) ?_)
              · by_cases h : x = p₁ <;> simp [h]
              · by_cases h : x = p₂ <;> simp [h]
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, hSumSingle, mul_one]
              exact hαβ_sum
            · intro x hx
              have h1 : x ≠ p₁ := fun hEq => hx (hEq ▸ hSub (by simp))
              have h2 : x ≠ p₂ := fun hEq => hx (hEq ▸ hSub (by simp))
              simp [h1, h2]
          have hwA_carr : w_A ∈ (cut2epmBisMan K' C'₂).carrier :=
            ⟨τ_A, hτ_A, hEdgeInSimp hm00_11 hD1_τA⟩
          have hwB_carr : w_B ∈ (cut2epmBisMan K' C'₂).carrier :=
            ⟨τ_B, hτ_B, hEdgeInSimp hm10_01 hD2_τB⟩
          have hPiEq : cut2epmPiTot K' C'₂ h' c₁ δ w_A = cut2epmPiTot K' C'₂ h' c₁ δ w_B := by
            dsimp only [w_A, w_B]
            rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
              hPiMid j00, hPiMid j11, hPiMid j10, hPiMid j01,
              hj00_eq, hj11_eq, hj10_eq, hj01_eq, hlam11, hlam10]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            dsimp only [α, β, lam₀, lam₁]; field_simp [hD_ne]; ring
          have hwAB_eq : w_A = w_B :=
            (hLeft_σ w_A hwA_carr).symm.trans ((congrArg σ_tot hPiEq).trans (hLeft_σ w_B hwB_carr))
          have hEval := congrFun hwAB_eq m00
          dsimp only [w_A, w_B] at hEval
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne hm00_11, Pi.single_eq_of_ne hm00_10, Pi.single_eq_of_ne hm00_01,
            mul_one, mul_zero, add_zero] at hEval
          linarith
        · have hPt_card3 : P_t.card = 3 := by
            rw [Finset.card_product]
            have hCases : A_t.card = 1 ∨ A_t.card = 3 := by omega
            rcases hCases with h1 | h3
            · rw [h1]; omega
            · rw [h3]; omega
          have h1 : (M_t t).card ≤
              (P_t \ {cut2epmCrossFn K' C'₂ j, cut2epmCrossFn K' C'₂ j'}).card := by
            rw [← hMt_card_img]; exact Finset.card_le_card hSub_Pt
          omega

      have hTS0_eq_flt : T_S0 = (K'.tets.filter (fun t => decide (S_0 ⊆ zhTetFinset t))).toFinset := by
        ext t; simp [T_S0]
      have hTS0_card : T_S0.card =
          (K'.tets.filter (fun t => decide (S_0 ⊆ zhTetFinset t))).length := by
        rw [hTS0_eq_flt]; exact List.toFinset_card_of_nodup (hNodupK'.filter _)

      have hCardLe2 : M_third.card ≤ 2 := by
        have hBiLe : M_third.card ≤ ∑ t ∈ T_S0, (M_t t).card := by
          rw [hM_biUnion]; exact Finset.card_biUnion_le
        rcases hS0_card34 with h3 | h4
        · have hTS0_le2 : T_S0.card ≤ 2 := by
            rw [hTS0_card]; rcases hFC1_K'.2.2.2.2.1 S_0 h3 hExParentS0 with hc1 | hc2 <;> omega
          have hSumLe : ∑ t ∈ T_S0, (M_t t).card ≤ ∑ _t ∈ T_S0, 1 :=
            Finset.sum_le_sum fun t ht => (hLocalBound t ht).2 h3
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hSumLe; omega
        · have hTS0_le1 : T_S0.card ≤ 1 := by
            rw [Finset.card_le_one]; intro t₁ ht₁ t₂ ht₂
            have h1_mem : t₁ ∈ K'.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht₁).1
            have h2_mem : t₂ ∈ K'.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht₂).1
            have hEq1 : S_0 = zhTetFinset t₁ :=
              Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp ht₁).2
                (by rw [hFC1_K'.2.2.1 t₁ h1_mem, h4])
            have hEq2 : S_0 = zhTetFinset t₂ :=
              Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp ht₂).2
                (by rw [hFC1_K'.2.2.1 t₂ h2_mem, h4])
            have hFinEq : zhTetFinset t₁ = zhTetFinset t₂ := hEq1.symm.trans hEq2
            rcases List.getElem_of_mem h1_mem with ⟨i₁, hi₁, rfl⟩
            rcases List.getElem_of_mem h2_mem with ⟨i₂, hi₂, rfl⟩
            have hMapInj := (hFC1_K'.2.1.getElem_inj_iff
              (i := i₁) (hi := by simp [hi₁]) (j := i₂) (hj := by simp [hi₂])).mp
              (by simpa using hFinEq)
            simp [hMapInj]
          have hSumLe : ∑ t ∈ T_S0, (M_t t).card ≤ ∑ _t ∈ T_S0, 2 :=
            Finset.sum_le_sum fun t ht => (hLocalBound t ht).1
          simp only [Finset.sum_const, smul_eq_mul] at hSumLe; omega

      refine ⟨hCardGe1, hCardLe2, ?_⟩
      rintro ⟨e, he_bdry, hm'_e⟩
      obtain ⟨_, _, hInsBdry⟩ := (hUniv7b2 (cut2epmBisMan K' C'₂) mv e).mp he_bdry
      obtain ⟨hS0_3, hS0_bdry⟩ := hBdryPairS0 j j' hjj'
        ⟨insert mv e, hInsBdry, Finset.mem_insert_self mv e,
          hm'_eq.symm ▸ Finset.mem_insert_of_mem hm'_e⟩
      have hTS0_1 : T_S0.card = 1 := by rw [hTS0_card]; exact hS0_bdry.2
      have hBiLe : M_third.card ≤ ∑ t ∈ T_S0, (M_t t).card := by
        rw [hM_biUnion]; exact Finset.card_biUnion_le
      have hSumLe : ∑ t ∈ T_S0, (M_t t).card ≤ ∑ _t ∈ T_S0, 1 :=
        Finset.sum_le_sum fun t ht => (hLocalBound t ht).2 hS0_3
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hTS0_1] at hSumLe; omega

    · intro h_mv_bdry
      let E_bdry := surf2BdryEdges (cut2epmBisMan K' C'₂).n lkBis
      let Γ_bdry := Finset.univ.filter (fun m' : Fin (cut2epmBisMan K' C'₂).n =>
        m' ∈ cut2epmVLid K' C'₂ ∧ ∃ e ∈ E_bdry, m' ∈ e)
      change 1 ≤ Γ_bdry.card ∧ Γ_bdry.card ≤ 2
      have hDisk_lkBis : IsCombDisk2 (cut2epmBisMan K' C'₂).n lkBis :=
        ((hB1.2.2.2.2.2.2 mv).2 h_mv_bdry).1
      let u_j := (cut2epmCrossFn K' C'₂ j).1
      let b_j := (cut2epmCrossFn K' C'₂ j).2
      have hu_C2 : u_j ∈ C'₂ := (hB11 j).1
      have hb_not : b_j ∉ C'₂ := (hB11 j).2.1
      have hbj_bdry : b_j ∈ cut2epmBdryVerts K' := ((hB11 j).2.2.2.1).mp h_mv_bdry
      obtain ⟨t₀, ht₀, hu_t0, hb_t0⟩ := he_tet j
      obtain ⟨f_b₀, hf_b₀, hf_b₀_sub⟩ := hBdrySlice t₀ ht₀
        ⟨u_j, Finset.mem_inter.mpr ⟨hu_t0, hu_C2⟩⟩ b_j
        (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_t0, hb_not⟩, hbj_bdry⟩)
      have huj_fb0 : u_j ∈ f_b₀ :=
        hf_b₀_sub (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu_t0, hu_C2⟩))
      have hbj_fb0 : b_j ∈ f_b₀ :=
        hf_b₀_sub (Finset.mem_union_right _ (Finset.mem_singleton_self b_j))
      have hub_ne : u_j ≠ b_j := fun hEq => hb_not (by rw [← hEq]; exact hu_C2)

      have hGammaLe2 : Γ_bdry.card ≤ 2 := by
        let B_faces := @Finset.filter (Finset (Fin K'.n))
          (fun f_b => K'.isBdryFace f_b ∧ ({u_j, b_j} : Finset (Fin K'.n)) ⊆ f_b)
          (Classical.decPred _) Finset.univ
        have hMemBfaces : ∀ f_b : Finset (Fin K'.n),
            f_b ∈ B_faces ↔ K'.isBdryFace f_b ∧ ({u_j, b_j} : Finset (Fin K'.n)) ⊆ f_b := by
          intro f_b
          simp only [B_faces, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
        have hBfacesLe2 : B_faces.card ≤ 2 := by
          let lkK_u := (K'.tets.filter (fun t => decide (u_j ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {u_j})
          have hDisk_u : IsCombDisk2 K'.n lkK_u :=
            ((hFC1_K'.2.2.2.2.2.2 u_j).2 ⟨f_b₀, hf_b₀, huj_fb0⟩).1
          have h7b2_u := hUniv7b2 K' u_j
          let E_bu := (surf2BdryEdges K'.n lkK_u).filter (fun e => b_j ∈ e)
          have hMapInto : ∀ f_b ∈ B_faces, f_b \ {u_j} ∈ E_bu := by
            intro f_b hfb
            rcases (hMemBfaces f_b).mp hfb with ⟨hfb_bdry, hub_sub⟩
            have huj_fb : u_j ∈ f_b := hub_sub (by simp)
            have hbj_fb : b_j ∈ f_b := hub_sub (by simp)
            have he2 : (f_b \ {u_j}).card = 2 := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem huj_fb, hfb_bdry.1]
            have hIns : insert u_j (f_b \ {u_j}) = f_b := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase huj_fb]
            have he_bdry : f_b \ {u_j} ∈ surf2BdryEdges K'.n lkK_u :=
              (h7b2_u _).mpr ⟨he2, by simp, hIns.symm ▸ hfb_bdry⟩
            exact Finset.mem_filter.mpr ⟨he_bdry,
              Finset.mem_sdiff.mpr ⟨hbj_fb, Finset.notMem_singleton.mpr hub_ne.symm⟩⟩
          have hInj_sdiff : Set.InjOn (fun f_b : Finset (Fin K'.n) => f_b \ {u_j}) B_faces := by
            intro f₁ hf₁ f₂ hf₂ hEq; dsimp only at hEq
            have hu₁ : u_j ∈ f₁ := ((hMemBfaces f₁).mp hf₁).2 (by simp)
            have hu₂ : u_j ∈ f₂ := ((hMemBfaces f₂).mp hf₂).2 (by simp)
            calc f₁ = insert u_j (f₁ \ {u_j}) := by
                  rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hu₁]
              _ = insert u_j (f₂ \ {u_j}) := by rw [hEq]
              _ = f₂ := by rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hu₂]
          have hfb0_mem : f_b₀ ∈ B_faces := (hMemBfaces f_b₀).mpr ⟨hf_b₀, by
            intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact huj_fb0
            · exact Finset.mem_singleton.mp hy' ▸ hbj_fb0⟩
          have hm0 := hMapInto f_b₀ hfb0_mem
          have hEbu_card2 : E_bu.card = 2 := hBdryDeg2 K'.n lkK_u b_j hDisk_u
            ⟨f_b₀ \ {u_j}, (Finset.mem_filter.mp hm0).1, (Finset.mem_filter.mp hm0).2⟩
          calc B_faces.card
              = (B_faces.image (fun f_b => f_b \ {u_j})).card :=
                (Finset.card_image_of_injOn hInj_sdiff).symm
            _ ≤ E_bu.card := Finset.card_le_card (by
                intro e he; rcases Finset.mem_image.mp he with ⟨f_b, hfb, rfl⟩
                exact hMapInto f_b hfb)
            _ = 2 := hEbu_card2

        let faceOf : Fin (cut2epmBisMan K' C'₂).n → Finset (Fin K'.n) := fun m' =>
          if h : K'.n ≤ m'.val then
            let j' : Fin (cut2epmCrossEdges K' C'₂).length :=
              ⟨m'.val - K'.n, by
                have hlt : m'.val < K'.n + (cut2epmCrossEdges K' C'₂).length := m'.isLt; omega⟩
            {u_j, (cut2epmCrossFn K' C'₂ j').1, b_j, (cut2epmCrossFn K' C'₂ j').2}
          else ∅
        have hGamma_ne_mv : ∀ m' ∈ Γ_bdry, m' ≠ mv := by
          intro m' hm'
          rcases (Finset.mem_filter.mp hm').2.2 with ⟨e, he, hm'_e⟩
          obtain ⟨_, hmv_not_e, _⟩ := (hUniv7b2 (cut2epmBisMan K' C'₂) mv e).mp he
          exact fun hEq => hmv_not_e (hEq ▸ hm'_e)
        have hFaceInto : ∀ m' ∈ Γ_bdry, faceOf m' ∈ B_faces := by
          intro m' hm'
          rcases (Finset.mem_filter.mp hm').2 with ⟨hm'_lid, e, he, hm'_e⟩
          have hm'_ge : K'.n ≤ m'.val := (Finset.mem_filter.mp hm'_lid).2
          let j' : Fin (cut2epmCrossEdges K' C'₂).length :=
            ⟨m'.val - K'.n, by
              have hlt : m'.val < K'.n + (cut2epmCrossEdges K' C'₂).length := m'.isLt; omega⟩
          have hm'_eq : fc1tMidVert K'.n j' = m' := Fin.ext (by dsimp [fc1tMidVert, j']; omega)
          have hjj' : j ≠ j' := fun hEq =>
            hGamma_ne_mv m' hm' (hm'_eq ▸ congrArg (fc1tMidVert K'.n) hEq.symm)
          obtain ⟨_, _, hInsBdry⟩ := (hUniv7b2 (cut2epmBisMan K' C'₂) mv e).mp he
          obtain ⟨_, hS0_bdry⟩ := hBdryPairS0 j j' hjj' ⟨insert mv e, hInsBdry,
            Finset.mem_insert_self mv e, hm'_eq.symm ▸ Finset.mem_insert_of_mem hm'_e⟩
          have hFaceEq : faceOf m' =
              {u_j, (cut2epmCrossFn K' C'₂ j').1, b_j, (cut2epmCrossFn K' C'₂ j').2} :=
            dif_pos hm'_ge
          rw [hFaceEq]
          refine (hMemBfaces _).mpr ⟨hS0_bdry, ?_⟩
          intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
          · simp only [Finset.mem_insert, true_or]
          · rw [Finset.mem_singleton.mp hy']
            simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        have hFaceInj : Set.InjOn faceOf Γ_bdry := by
          intro m'₁ hm'₁ m'₂ hm'₂ hEq
          have hf₁_B : faceOf m'₁ ∈ B_faces := hFaceInto m'₁ hm'₁
          let f_b := faceOf m'₁
          have hfb_card3 : f_b.card = 3 := ((hMemBfaces f_b).mp hf₁_B).1.1
          have h1_ge : K'.n ≤ m'₁.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hm'₁).2.1).2
          have h2_ge : K'.n ≤ m'₂.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hm'₂).2.1).2
          let j'₁ : Fin (cut2epmCrossEdges K' C'₂).length :=
            ⟨m'₁.val - K'.n, by
              have hlt : m'₁.val < K'.n + (cut2epmCrossEdges K' C'₂).length := m'₁.isLt; omega⟩
          let j'₂ : Fin (cut2epmCrossEdges K' C'₂).length :=
            ⟨m'₂.val - K'.n, by
              have hlt : m'₂.val < K'.n + (cut2epmCrossEdges K' C'₂).length := m'₂.isLt; omega⟩
          have hm1_eq : fc1tMidVert K'.n j'₁ = m'₁ := Fin.ext (by dsimp [fc1tMidVert, j'₁]; omega)
          have hm2_eq : fc1tMidVert K'.n j'₂ = m'₂ := Fin.ext (by dsimp [fc1tMidVert, j'₂]; omega)
          have hjj1 : j ≠ j'₁ := fun h => hGamma_ne_mv m'₁ hm'₁ (hm1_eq ▸ congrArg (fc1tMidVert K'.n) h.symm)
          have hjj2 : j ≠ j'₂ := fun h => hGamma_ne_mv m'₂ hm'₂ (hm2_eq ▸ congrArg (fc1tMidVert K'.n) h.symm)
          have hf1_def : f_b =
              {u_j, (cut2epmCrossFn K' C'₂ j'₁).1, b_j, (cut2epmCrossFn K' C'₂ j'₁).2} := dif_pos h1_ge
          have hf2_def : f_b =
              {u_j, (cut2epmCrossFn K' C'₂ j'₂).1, b_j, (cut2epmCrossFn K' C'₂ j'₂).2} := hEq.trans (dif_pos h2_ge)
          let P_fb := (f_b ∩ C'₂) ×ˢ (f_b \ C'₂)
          have hSum3 : (f_b ∩ C'₂).card + (f_b \ C'₂).card = 3 := by
            have hDisj : Disjoint (f_b ∩ C'₂) (f_b \ C'₂) :=
              Finset.disjoint_left.mpr fun _ hx1 hx2 =>
                (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
            have hUn : (f_b ∩ C'₂) ∪ (f_b \ C'₂) = f_b := by
              ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              by_cases hy : y ∈ C'₂ <;> simp [hy]
            have hU := Finset.card_union_of_disjoint hDisj
            rw [hUn, hfb_card3] at hU; exact hU.symm
          have huj_A : u_j ∈ f_b ∩ C'₂ := Finset.mem_inter.mpr ⟨by rw [hf1_def]; simp, hu_C2⟩
          have hbj_B : b_j ∈ f_b \ C'₂ := Finset.mem_sdiff.mpr ⟨by rw [hf1_def]; simp, hb_not⟩
          have hA_pos : 1 ≤ (f_b ∩ C'₂).card := Finset.card_pos.mpr ⟨u_j, huj_A⟩
          have hB_pos : 1 ≤ (f_b \ C'₂).card := Finset.card_pos.mpr ⟨b_j, hbj_B⟩
          have hPfb_card2 : P_fb.card = 2 := by
            rw [Finset.card_product]
            have hCases : (f_b ∩ C'₂).card = 1 ∨ (f_b ∩ C'₂).card = 2 := by omega
            rcases hCases with hc1 | hc2
            · rw [hc1]; omega
            · rw [hc2]; omega
          have hej_P : cut2epmCrossFn K' C'₂ j ∈ P_fb := Finset.mem_product.mpr ⟨huj_A, hbj_B⟩
          have he1_erase : cut2epmCrossFn K' C'₂ j'₁ ∈ P_fb.erase (cut2epmCrossFn K' C'₂ j) :=
            Finset.mem_erase.mpr ⟨fun h => hjj1 (he_inj h.symm), Finset.mem_product.mpr
              ⟨Finset.mem_inter.mpr ⟨by rw [hf1_def]; simp, (hB11 j'₁).1⟩,
               Finset.mem_sdiff.mpr ⟨by rw [hf1_def]; simp, (hB11 j'₁).2.1⟩⟩⟩
          have he2_erase : cut2epmCrossFn K' C'₂ j'₂ ∈ P_fb.erase (cut2epmCrossFn K' C'₂ j) :=
            Finset.mem_erase.mpr ⟨fun h => hjj2 (he_inj h.symm), Finset.mem_product.mpr
              ⟨Finset.mem_inter.mpr ⟨by rw [hf2_def]; simp, (hB11 j'₂).1⟩,
               Finset.mem_sdiff.mpr ⟨by rw [hf2_def]; simp, (hB11 j'₂).2.1⟩⟩⟩
          have hErase1 : (P_fb.erase (cut2epmCrossFn K' C'₂ j)).card ≤ 1 := by
            rw [Finset.card_erase_of_mem hej_P, hPfb_card2]
          have hPairEq := Finset.card_le_one.mp hErase1 _ he1_erase _ he2_erase
          rw [← hm1_eq, ← hm2_eq, he_inj hPairEq]
        calc Γ_bdry.card
            = (Γ_bdry.image faceOf).card := (Finset.card_image_of_injOn hFaceInj).symm
          _ ≤ B_faces.card := Finset.card_le_card (by
              intro f hf; rcases Finset.mem_image.mp hf with ⟨m', hm', rfl⟩
              exact hFaceInto m' hm')
          _ ≤ 2 := hBfacesLe2

      have hGammaGe1 : 1 ≤ Γ_bdry.card := by
        by_contra hNotGe1
        have hGammaEmp : Γ_bdry = ∅ := Finset.card_eq_zero.mp (by omega)
        have hEx_tb0 : ∃ t_b ∈ K'.tets, f_b₀ ⊆ zhTetFinset t_b := by
          have hlen1 := hf_b₀.2
          have hne : K'.tets.filter (fun t => decide (f_b₀ ⊆ zhTetFinset t)) ≠ [] := by
            intro hnil; rw [hnil] at hlen1; simp at hlen1
          rcases List.exists_mem_of_ne_nil _ hne with ⟨t_b, ht_b⟩
          exact ⟨t_b, (List.mem_filter.mp ht_b).1, of_decide_eq_true (List.mem_filter.mp ht_b).2⟩
        rcases hEx_tb0 with ⟨t_b₀, ht_b₀, hfb0_tb0⟩
        let lam_j := cut2epmLamFn K' C'₂ h' c₁ δ j
        obtain ⟨hlam_0, hlam_1⟩ := hLamIoo j
        let z_mv : Fin K'.n → ℝ := cut2epmPiTot K' C'₂ h' c₁ δ (Pi.single mv (1 : ℝ))
        have hz_mv_eq : z_mv =
            (1 - lam_j) • Pi.single u_j (1 : ℝ) + lam_j • Pi.single b_j (1 : ℝ) := hPiMid j
        have hz_mv_fb0 : z_mv ∈ zhSimplexCarrier K'.n f_b₀ := by
          rw [hz_mv_eq]
          refine ⟨?_, ?_, ?_⟩
          · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            refine add_nonneg (mul_nonneg (by linarith) ?_) (mul_nonneg (le_of_lt hlam_0) ?_)
            · by_cases h : i = u_j <;> simp [h]
            · by_cases h : i = b_j <;> simp [h]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSumSingle, mul_one]
            ring
          · intro i hi
            have h1 : i ≠ u_j := fun h => hi (h ▸ huj_fb0)
            have h2 : i ≠ b_j := fun h => hi (h ▸ hbj_fb0)
            simp [h1, h2]
        have hSegInFb0 : ∀ (p_end : Fin K'.n) (hp : p_end ∈ f_b₀) (s : ℝ),
            0 ≤ s → s ≤ 1 →
            ((1 - s) • z_mv + s • Pi.single p_end (1 : ℝ)) ∈ zhSimplexCarrier K'.n f_b₀ := by
          intro p_end hp s hs0 hs1
          refine ⟨?_, ?_, ?_⟩
          · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            refine add_nonneg (mul_nonneg (by linarith) (hz_mv_fb0.1 i)) (mul_nonneg hs0 ?_)
            by_cases h : i = p_end <;> simp [h]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hz_mv_fb0.2.1, hSumSingle, mul_one]
            ring
          · intro i hi
            have hne : i ≠ p_end := fun h => hi (h ▸ hp)
            simp [hz_mv_fb0.2.2 i hi, hne]
        have hPerturb : ∀ (p_end : Fin K'.n), p_end ∈ f_b₀ →
            ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ F_s : Finset (Fin (cut2epmBisMan K' C'₂).n),
              let w_s := σ_tot ((1 - s) • z_mv + s • Pi.single p_end (1 : ℝ))
              (cut2epmBisMan K' C'₂).isBdryFace F_s ∧
              mv ∈ F_s ∧
              w_s ∈ zhSimplexCarrier (cut2epmBisMan K' C'₂).n F_s ∧
              cut2epmPiTot K' C'₂ h' c₁ δ w_s = (1 - s) • z_mv + s • Pi.single p_end (1 : ℝ) := by
          intro p_end hp_end
          let γ : ℝ → (Fin K'.n → ℝ) := fun s => (1 - s) • z_mv + s • Pi.single p_end (1 : ℝ)
          let φ_mv : ℝ → ℝ := fun s => σ_tot (γ s) mv
          have hCont_γ : Continuous γ :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          have hCont_φ : Continuous φ_mv := (continuous_apply mv).comp (hCont_σ.comp hCont_γ)
          have hφ0 : φ_mv 0 = 1 := by
            dsimp only [φ_mv, γ]
            have hγ0 : (1 - (0 : ℝ)) • z_mv + (0 : ℝ) • Pi.single p_end (1 : ℝ) = z_mv := by simp
            rw [hγ0]; dsimp only [z_mv]; rw [hLeft_σ _ (hVertInBisCarr mv)]; simp
          obtain ⟨δ_s, hδ_pos, hδ_close⟩ :=
            Metric.continuousAt_iff.mp hCont_φ.continuousAt (1 / 2 : ℝ) (by norm_num)
          let s₁ : ℝ := min (δ_s / 2) (1 / 2)
          have hs₁_pos : 0 < s₁ := lt_min (by linarith) (by norm_num)
          have hs₁_lt1 : s₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
          have hs₁_dist : dist s₁ 0 < δ_s := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hClose := hδ_close hs₁_dist
          rw [Real.dist_eq, hφ0] at hClose
          have hw_mv_pos : 0 < φ_mv s₁ := by linarith [(abs_lt.mp hClose).1]
          have hγ_fb0 : γ s₁ ∈ zhSimplexCarrier K'.n f_b₀ :=
            hSegInFb0 p_end hp_end s₁ (le_of_lt hs₁_pos) (le_of_lt hs₁_lt1)
          have hγ_carr : γ s₁ ∈ K'.carrier :=
            ⟨t_b₀, ht_b₀, hγ_fb0.1, hγ_fb0.2.1,
              fun i hi => hγ_fb0.2.2 i (fun h => hi (hfb0_tb0 h))⟩
          have hγ_bdry : γ s₁ ∈ K'.bdryCarrier := ⟨f_b₀, hf_b₀, hγ_fb0⟩
          let w_s := σ_tot (γ s₁)
          have hws_carr : w_s ∈ (cut2epmBisMan K' C'₂).carrier := hMaps_σ hγ_carr
          have hPi_ws : cut2epmPiTot K' C'₂ h' c₁ δ w_s = γ s₁ := hRight_σ (γ s₁)
          have hws_bdry : w_s ∈ (cut2epmBisMan K' C'₂).bdryCarrier :=
            (hB3 w_s hws_carr).mp (by rw [hPi_ws]; exact hγ_bdry)
          rcases hws_bdry with ⟨F_s, hFs_bdry, hws_Fs⟩
          have hmv_Fs : mv ∈ F_s := by
            by_contra hnm; have h0 := hws_Fs.2.2 mv hnm; change φ_mv s₁ = 0 at h0; linarith
          exact ⟨s₁, ⟨hs₁_pos, hs₁_lt1⟩, F_s, hFs_bdry, hmv_Fs, hws_Fs, hPi_ws⟩
        obtain ⟨s₁, ⟨hs₁_pos, _⟩, F_col, hFcol_bdry, hmv_Fcol, hwcol_Fs, hPi_wcol⟩ :=
          hPerturb u_j huj_fb0
        obtain ⟨s₂, ⟨hs₂_pos, _⟩, F_ext, hFext_bdry, hmv_Fext, hwext_Fs, hPi_wext⟩ :=
          hPerturb b_j hbj_fb0
        let w_col := σ_tot ((1 - s₁) • z_mv + s₁ • Pi.single u_j (1 : ℝ))
        let w_ext := σ_tot ((1 - s₂) • z_mv + s₂ • Pi.single b_j (1 : ℝ))
        let e_col := F_col \ {mv}
        let e_ext := F_ext \ {mv}
        have he_col_bdry : e_col ∈ E_bdry := by
          have hc2 : e_col.card = 2 := by
            dsimp only [e_col]
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmv_Fcol, hFcol_bdry.1]
          have hIns : insert mv e_col = F_col := by
            dsimp only [e_col]
            rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hmv_Fcol]
          exact (hUniv7b2 (cut2epmBisMan K' C'₂) mv e_col).mpr
            ⟨hc2, by simp [e_col], by rw [hIns]; exact hFcol_bdry⟩
        have he_ext_bdry : e_ext ∈ E_bdry := by
          have hc2 : e_ext.card = 2 := by
            dsimp only [e_ext]
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmv_Fext, hFext_bdry.1]
          have hIns : insert mv e_ext = F_ext := by
            dsimp only [e_ext]
            rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hmv_Fext]
          exact (hUniv7b2 (cut2epmBisMan K' C'₂) mv e_ext).mpr
            ⟨hc2, by simp [e_ext], by rw [hIns]; exact hFext_bdry⟩
        have hEdgeDichot : ∀ e ∈ E_bdry,
            e ⊆ cut2epmC2Bis K' C'₂ ∨ e ⊆ cut2epmVOff K' C'₂ := by
          intro e he
          have he_no_lid : ∀ x ∈ e, x ∉ cut2epmVLid K' C'₂ := by
            intro x hxe hxlid
            have hxG : x ∈ Γ_bdry := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxlid, e, he, hxe⟩
            rw [hGammaEmp] at hxG; exact Finset.notMem_empty x hxG
          have he_sub_union : e ⊆ cut2epmC2Bis K' C'₂ ∪ cut2epmVOff K' C'₂ := by
            intro x hxe
            have hx_univ : x ∈ cut2epmC2Bis K' C'₂ ∪ cut2epmVOff K' C'₂ ∪ cut2epmVLid K' C'₂ := by
              rw [hB7d]; exact Finset.mem_univ x
            rcases Finset.mem_union.mp hx_univ with hx12 | hxlid
            · exact hx12
            · exact absurd hxlid (he_no_lid x hxe)
          rcases (Finset.mem_filter.mp (Finset.mem_of_mem_filter e he)).2.2 with ⟨f, hf, hef⟩
          rcases List.mem_map.mp hf with ⟨τ, hτ_flt, rfl⟩
          have hτ : τ ∈ (cut2epmBisMan K' C'₂).tets := (List.mem_filter.mp hτ_flt).1
          have he_τ : e ⊆ zhTetFinset τ := Finset.Subset.trans hef Finset.sdiff_subset
          by_cases hSubC : e ⊆ cut2epmC2Bis K' C'₂
          · exact Or.inl hSubC
          · right
            have hExV : ∃ y ∈ e, y ∈ cut2epmVOff K' C'₂ := by
              by_contra hNo; apply hSubC; intro y hye
              rcases Finset.mem_union.mp (he_sub_union hye) with hyC | hyO
              · exact hyC
              · exfalso; exact hNo ⟨y, hye, hyO⟩
            rcases hExV with ⟨y₀, hy₀_e, hy₀_off⟩
            intro x hxe
            rcases Finset.mem_union.mp (he_sub_union hxe) with hxC | hxO
            · exfalso; exact hB9 τ hτ ⟨⟨x, Finset.mem_inter.mpr ⟨he_τ hxe, hxC⟩⟩,
                ⟨y₀, Finset.mem_inter.mpr ⟨he_τ hy₀_e, hy₀_off⟩⟩⟩
            · exact hxO
        have hNotColOff : ¬ (e_col ⊆ cut2epmVOff K' C'₂) := by
          intro hSubOff
          have hFcol_sub : F_col ⊆ insert mv (cut2epmVOff K' C'₂) := by
            intro x hx; by_cases hxmv : x = mv
            · subst hxmv; simp
            · exact Finset.mem_insert_of_mem (hSubOff (Finset.mem_sdiff.mpr
                ⟨hx, Finset.notMem_singleton.mpr hxmv⟩))
          have hw_cast_uj : w_col (fc1tCast0 u_j) = 0 := by
            refine hwcol_Fs.2.2 _ (fun hmem => ?_)
            have huj_C2bis : fc1tCast0 u_j ∈ cut2epmC2Bis K' C'₂ := Finset.mem_image_of_mem _ hu_C2
            rcases Finset.mem_insert.mp (hFcol_sub hmem) with hEqMv | hInOff
            · exact Finset.disjoint_left.mp hB7b huj_C2bis (hEqMv ▸ hmv_lid)
            · exact Finset.disjoint_left.mp hB7a huj_C2bis hInOff
          have hw_other_mid : ∀ k : Fin (cut2epmCrossEdges K' C'₂).length, k ≠ j →
              w_col (fc1tMidVert K'.n k) = 0 := by
            intro k hkj; refine hwcol_Fs.2.2 _ (fun hmem => ?_)
            rcases Finset.mem_insert.mp (hFcol_sub hmem) with hEqMv | hInOff
            · apply hkj; apply Fin.ext; have hv := congrArg Fin.val hEqMv
              dsimp [mv, fc1tMidVert] at hv; omega
            · exact Finset.disjoint_left.mp hB7c hInOff
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [fc1tMidVert]; omega⟩)
          have hLHS : cut2epmPiTot K' C'₂ h' c₁ δ w_col u_j = w_col mv * (1 - lam_j) := by
            change w_col (fc1tCast0 u_j) +
              ∑ k : Fin (cut2epmCrossEdges K' C'₂).length, w_col (fc1tMidVert K'.n k) * _ = _
            rw [hw_cast_uj, zero_add, Finset.sum_eq_single j]
            · change w_col mv * (if u_j = (cut2epmCrossFn K' C'₂ j).1 then
                  1 - cut2epmLamFn K' C'₂ h' c₁ δ j else _) = w_col mv * (1 - lam_j)
              dsimp only [u_j, lam_j]; rw [if_pos rfl]
            · intro k _ hkj; rw [hw_other_mid k hkj, zero_mul]
            · intro hAbs; exact absurd (Finset.mem_univ j) hAbs
          have hw_le1 : w_col mv ≤ 1 := by
            calc w_col mv ≤ ∑ x : Fin (cut2epmBisMan K' C'₂).n, w_col x :=
                  Finset.single_le_sum (fun x _ => hwcol_Fs.1 x) (Finset.mem_univ mv)
              _ = 1 := hwcol_Fs.2.1
          have hLHS_le : cut2epmPiTot K' C'₂ h' c₁ δ w_col u_j ≤ 1 - lam_j := by
            rw [hLHS]; nlinarith
          have hRHS : cut2epmPiTot K' C'₂ h' c₁ δ w_col u_j = (1 - lam_j) + s₁ * lam_j := by
            dsimp only [w_col]; rw [hPi_wcol, hz_mv_eq]
            dsimp only [u_j, b_j, lam_j] at hub_ne ⊢
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne hub_ne]
            ring
          nlinarith
        have hNotExtC2 : ¬ (e_ext ⊆ cut2epmC2Bis K' C'₂) := by
          intro hSubC2
          have hFext_sub : F_ext ⊆ insert mv (cut2epmC2Bis K' C'₂) := by
            intro x hx; by_cases hxmv : x = mv
            · subst hxmv; simp
            · exact Finset.mem_insert_of_mem (hSubC2 (Finset.mem_sdiff.mpr
                ⟨hx, Finset.notMem_singleton.mpr hxmv⟩))
          have hw_cast_bj : w_ext (fc1tCast0 b_j) = 0 := by
            refine hwext_Fs.2.2 _ (fun hmem => ?_)
            have hbj_off : fc1tCast0 b_j ∈ cut2epmVOff K' C'₂ :=
              Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b_j, hb_not⟩)
            rcases Finset.mem_insert.mp (hFext_sub hmem) with hEqMv | hInC2
            · exact Finset.disjoint_left.mp hB7c hbj_off (hEqMv ▸ hmv_lid)
            · exact Finset.disjoint_left.mp hB7a hInC2 hbj_off
          have hw_other_mid : ∀ k : Fin (cut2epmCrossEdges K' C'₂).length, k ≠ j →
              w_ext (fc1tMidVert K'.n k) = 0 := by
            intro k hkj; refine hwext_Fs.2.2 _ (fun hmem => ?_)
            rcases Finset.mem_insert.mp (hFext_sub hmem) with hEqMv | hInC2
            · apply hkj; apply Fin.ext; have hv := congrArg Fin.val hEqMv
              dsimp [mv, fc1tMidVert] at hv; omega
            · exact Finset.disjoint_left.mp hB7b hInC2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [fc1tMidVert]; omega⟩)
          have hLHS : cut2epmPiTot K' C'₂ h' c₁ δ w_ext b_j = w_ext mv * lam_j := by
            change w_ext (fc1tCast0 b_j) +
              ∑ k : Fin (cut2epmCrossEdges K' C'₂).length, w_ext (fc1tMidVert K'.n k) * _ = _
            rw [hw_cast_bj, zero_add, Finset.sum_eq_single j]
            · change w_ext mv * (if b_j = (cut2epmCrossFn K' C'₂ j).1 then
                  1 - cut2epmLamFn K' C'₂ h' c₁ δ j
                  else if b_j = (cut2epmCrossFn K' C'₂ j).2 then
                    cut2epmLamFn K' C'₂ h' c₁ δ j else 0) = w_ext mv * lam_j
              dsimp only [u_j, b_j, lam_j] at hub_ne ⊢
              rw [if_neg hub_ne.symm, if_pos rfl]
            · intro k _ hkj; rw [hw_other_mid k hkj, zero_mul]
            · intro hAbs; exact absurd (Finset.mem_univ j) hAbs
          have hw_le1 : w_ext mv ≤ 1 := by
            calc w_ext mv ≤ ∑ x : Fin (cut2epmBisMan K' C'₂).n, w_ext x :=
                  Finset.single_le_sum (fun x _ => hwext_Fs.1 x) (Finset.mem_univ mv)
              _ = 1 := hwext_Fs.2.1
          have hLHS_le : cut2epmPiTot K' C'₂ h' c₁ δ w_ext b_j ≤ lam_j := by
            rw [hLHS]; nlinarith
          have hRHS : cut2epmPiTot K' C'₂ h' c₁ δ w_ext b_j = lam_j + s₂ * (1 - lam_j) := by
            dsimp only [w_ext]; rw [hPi_wext, hz_mv_eq]
            dsimp only [u_j, b_j, lam_j] at hub_ne ⊢
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne hub_ne.symm]
            ring
          nlinarith
        have he_col_C2 : e_col ⊆ cut2epmC2Bis K' C'₂ :=
          (hEdgeDichot e_col he_col_bdry).resolve_right hNotColOff
        have he_ext_off : e_ext ⊆ cut2epmVOff K' C'₂ :=
          (hEdgeDichot e_ext he_ext_bdry).resolve_left hNotExtC2
        have hc_ne : e_col.Nonempty := by
          have hc2 := ((hUniv7b2 (cut2epmBisMan K' C'₂) mv e_col).mp he_col_bdry).1
          exact Finset.card_pos.mp (by omega)
        have he_ne : e_ext.Nonempty := by
          have hc2 := ((hUniv7b2 (cut2epmBisMan K' C'₂) mv e_ext).mp he_ext_bdry).1
          exact Finset.card_pos.mp (by omega)
        rcases hc_ne with ⟨x_col, hx_col⟩
        rcases he_ne with ⟨x_ext, hx_ext⟩
        have hStepClosed : ∀ {a b : Fin (cut2epmBisMan K' C'₂).n},
            a ∈ cut2epmC2Bis K' C'₂ → (∃ e ∈ E_bdry, a ∈ e ∧ b ∈ e) →
            b ∈ cut2epmC2Bis K' C'₂ := by
          rintro a b ha ⟨e, he, hae, hbe⟩
          rcases hEdgeDichot e he with hC | hO
          · exact hC hbe
          · exact absurd (hO hae) (Finset.disjoint_left.mp hB7a ha)
        have hRT_closed : ∀ {a b : Fin (cut2epmBisMan K' C'₂).n},
            Relation.ReflTransGen (fun u v => ∃ e ∈ E_bdry, u ∈ e ∧ v ∈ e) a b →
            a ∈ cut2epmC2Bis K' C'₂ → b ∈ cut2epmC2Bis K' C'₂ := by
          intro a b hRT ha
          induction hRT with
          | refl => exact ha
          | tail _ hStep ih => exact hStepClosed ih hStep
        have hRT := hDisk_lkBis.2.2.2.2.2.2.2.1
          x_col ⟨e_col, he_col_bdry, hx_col⟩
          x_ext ⟨e_ext, he_ext_bdry, hx_ext⟩
        exact Finset.disjoint_left.mp hB7a (hRT_closed hRT (he_col_C2 hx_col)) (he_ext_off hx_ext)

      exact ⟨hGammaGe1, hGammaLe2⟩


  
  
  
  
  have h_mod4 :
      ∀ (hParity : ∀ (N : ℕ) (E_sub : List (Finset (Fin N))),
          E_sub.Nodup →
          (∀ s ∈ E_sub, s.card = 2) →
          let V_sub := Finset.univ.filter (fun u : Fin N => ∃ s ∈ E_sub, u ∈ s)
          (∀ u ∈ V_sub,
            (E_sub.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (E_sub.filter (fun s => decide (u ∈ s))).length = 2) →
          Even (V_sub.filter (fun u => (E_sub.filter (fun s => decide (u ∈ s))).length = 1)).card)
        (hSubConn : ∀ (N : ℕ) (E_glob E_sub : List (Finset (Fin N))),
          E_glob.Nodup →
          (∀ s ∈ E_glob, s.card = 2) →
          E_sub.Sublist E_glob →
          let V_glob := Finset.univ.filter (fun u : Fin N => ∃ s ∈ E_glob, u ∈ s)
          let V_sub := Finset.univ.filter (fun u : Fin N => ∃ s ∈ E_sub, u ∈ s)
          IsSimpleGraphConn V_glob E_glob →
          (∀ u ∈ V_glob, (E_glob.filter (fun s => decide (u ∈ s))).length ≤ 2) →
          (∀ u ∈ V_sub,
            (E_sub.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (E_sub.filter (fun s => decide (u ∈ s))).length = 2) →
          (V_sub.filter (fun u => (E_sub.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
          IsSimpleGraphConn V_sub E_sub)
        (hBdryDeg2 : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (v : Fin N),
          IsCombDisk2 N tris →
          (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          ((surf2BdryEdges N tris).filter (fun e => v ∈ e)).card = 2)
        (_hUniv7b2 : ∀ (M : ZHCombMan3) (v : Fin M.n),
          let lkTris := (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {v})
          ∀ e : Finset (Fin M.n),
            e ∈ surf2BdryEdges M.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ M.isBdryFace (insert v e)))
        (hDiskSplit : ∀ (N : ℕ) (ori₁ ori₂ : List (Fin N × Fin N × Fin N)),
          let T₁ := ori₁.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N)))
          let T₂ := ori₂.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N)))
          IsCut2EPMSurf2OpenOrientPatch N ori₁ →
          IsCut2EPMSurf2OpenOrientPatch N ori₂ →
          (((surf2Verts N T₁).card : ℤ) - ((surf2Edges N T₁).card : ℤ) + (T₁.length : ℤ)) +
          (((surf2Verts N T₂).card : ℤ) - ((surf2Edges N T₂).card : ℤ) + (T₂.length : ℤ)) = 2 →
          IsCombDisk2 N T₁ ∧ IsCombDisk2 N T₂)
        (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ)
        (hBisSpec : IsCut2EPMBisectSpec K' C'₂ h' c₁ δ)
        (hBdryIff : ∀ F : Finset (Fin (cut2epmCutMan3 K' C'₂).n),
          (cut2epmCutMan3 K' C'₂).isBdryFace F ↔
            let F_bis := F.image (fun j => ((cut2epmRExt K' C'₂).symm j).1)
            F.card = 3 ∧
            ((F_bis ⊆ cut2epmVLid K' C'₂ ∧ ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, F_bis ⊆ zhTetFinset τ) ∨
             (¬ (F_bis ⊆ cut2epmVLid K' C'₂) ∧ (cut2epmBisMan K' C'₂).isBdryFace F_bis)))
        (hEmbedCarrier : ∀ (w : Fin (cut2epmCutMan3 K' C'₂).n → ℝ)
            (S : Finset (Fin (cut2epmCutMan3 K' C'₂).n)),
          w ∈ zhSimplexCarrier (cut2epmCutMan3 K' C'₂).n S ↔
            cut2epmEmbedM K' C'₂ w ∈ zhSimplexCarrier (cut2epmBisMan K' C'₂).n
              (S.image (fun j => ((cut2epmRExt K' C'₂).symm j).1)))
        (hCard : ∀ j : Fin (cut2epmCrossEdges K' C'₂).length,
          let K_bis := cut2epmBisMan K' C'₂
          let V_lid := cut2epmVLid K' C'₂
          let mv := fc1tMidVert K'.n j
          let lkBis := (K_bis.tets.filter (fun τ => decide (mv ∈ zhTetFinset τ))).map
            (fun τ => zhTetFinset τ \ {mv})
          (∀ m' ∈ surf2Verts K_bis.n lkBis ∩ V_lid,
            let M_third := Finset.univ.filter (fun m'' : Fin K_bis.n =>
              m'' ∈ V_lid \ {mv, m'} ∧
              ∃ τ ∈ K_bis.tets, ({mv, m', m''} : Finset (Fin K_bis.n)) ⊆ zhTetFinset τ)
            1 ≤ M_third.card ∧ M_third.card ≤ 2 ∧
            ((∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e) → M_third.card = 1)) ∧
          ((∃ F : Finset (Fin K_bis.n), K_bis.isBdryFace F ∧ mv ∈ F) →
            let Γ_bdry := Finset.univ.filter (fun m' : Fin K_bis.n =>
              m' ∈ V_lid ∧ ∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e)
            1 ≤ Γ_bdry.card ∧ Γ_bdry.card ≤ 2)),
        let K_bis := cut2epmBisMan K' C'₂
        let M₂ := cut2epmCutMan3 K' C'₂
        let r := cut2epmRExt K' C'₂
        ∀ v : Fin M₂.n,
          let mv := (r.symm v).1
          mv ∈ cut2epmVLid K' C'₂ →
          let lkM := (M₂.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {v})
          let lkExt := ((cut2epmExtTetsRaw K' C'₂).filter (fun τ => decide (mv ∈ zhTetFinset τ))).map
            (fun τ => zhTetFinset τ \ {mv})
          (∃ F : Finset (Fin M₂.n), M₂.isBdryFace F ∧ v ∈ F) ∧
          IsCombDisk2 K_bis.n lkExt ∧
          (∃ g : Fin K_bis.n → Fin M₂.n,
            Set.InjOn g (surf2Verts K_bis.n lkExt) ∧
            lkM = lkExt.map (fun f => f.image g)) ∧
          (M₂.closedStar v ∩ M₂.bdryCarrier =
            {w : Fin M₂.n → ℝ | ∃ F : Finset (Fin M₂.n),
              M₂.isBdryFace F ∧ v ∈ F ∧ w ∈ zhSimplexCarrier M₂.n F}) := by
    intro hParity hSubConn hBdryDeg2 _hUniv7b2 hDiskSplit K' C'₂ h' c₁ δ hBisSpec hBdryIff
      hEmbedCarrier hCard
    have hAttachFilter : ∀ {α : Type} (L : List α) (p : α → Bool),
        (L.attach.filter (fun x => p x.1)).map Subtype.val = L.filter p := by
      intro α L p
      rw [show (fun x : {a // a ∈ L} => p x.1) = p ∘ Subtype.val from rfl, ← List.filter_map]
      simp

    have hPermMiddle : ∀ {α : Type} (xs ys : List α) (a : α),
        (xs ++ a :: ys).Perm (a :: (xs ++ ys)) := by
      intro α xs ys a
      induction xs with
      | nil => exact List.Perm.refl _
      | cons x xs ih =>
          exact (List.Perm.cons x ih).trans (List.Perm.swap a x (xs ++ ys))

    have hFilterPartPerm : ∀ {α : Type} (L : List α) (P : α → Bool),
        ((L.filter P) ++ (L.filter (fun x => !P x))).Perm L := by
      intro α L P
      induction L with
      | nil => simp
      | cons a l ih =>
          cases hP : P a
          · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            exact (hPermMiddle (l.filter P) (l.filter (fun x => !P x)) a).trans (ih.cons a)
          · simp only [List.filter_cons, hP, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
              List.cons_append]
            exact ih.cons a

    have hTetLinkOriFinset : ∀ {N : ℕ} (τ : Fin N × Fin N × Fin N × Fin N) (m : Fin N),
        (zhTetFinset τ).card = 4 → m ∈ zhTetFinset τ →
        let q := cut2epmTetLinkOri τ m
        ({q.1, q.2.1, q.2.2} : Finset (Fin N)) = zhTetFinset τ \ {m} := by
      rintro N ⟨x₀, x₁, x₂, x₃⟩ m hCard4 hm
      have h4 : ({x₀, x₁, x₂, x₃} : Finset (Fin N)).card = 4 := hCard4
      have hSub3 : ∀ {a b c : Fin N} (S : Finset (Fin N)),
          S ⊆ ({a, b, c} : Finset (Fin N)) → S.card ≤ 3 := by
        intro a b c S hSub
        calc S.card ≤ ({a, b, c} : Finset (Fin N)).card := Finset.card_le_card hSub
          _ ≤ ({b, c} : Finset (Fin N)).card + 1 := Finset.card_insert_le a {b, c}
          _ ≤ ({c} : Finset (Fin N)).card + 1 + 1 := by have := Finset.card_insert_le b {c}; omega
          _ = 3 := by simp
      have hx01 : x₀ ≠ x₁ := by
        intro h; subst h
        have := hSub3 ({x₀, x₀, x₂, x₃} : Finset (Fin N)) (a := x₀) (b := x₂) (c := x₃)
          (fun y hy => by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto)
        omega
      have hx02 : x₀ ≠ x₂ := by
        intro h; subst h
        have := hSub3 ({x₀, x₁, x₀, x₃} : Finset (Fin N)) (a := x₀) (b := x₁) (c := x₃)
          (fun y hy => by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto)
        omega
      have hx03 : x₀ ≠ x₃ := by
        intro h; subst h
        have := hSub3 ({x₀, x₁, x₂, x₀} : Finset (Fin N)) (a := x₀) (b := x₁) (c := x₂)
          (fun y hy => by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto)
        omega
      have hx12 : x₁ ≠ x₂ := by
        intro h; subst h
        have := hSub3 ({x₀, x₁, x₁, x₃} : Finset (Fin N)) (a := x₀) (b := x₁) (c := x₃)
          (fun y hy => by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto)
        omega
      have hx13 : x₁ ≠ x₃ := by
        intro h; subst h
        have := hSub3 ({x₀, x₁, x₂, x₁} : Finset (Fin N)) (a := x₀) (b := x₁) (c := x₂)
          (fun y hy => by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto)
        omega
      have hx23 : x₂ ≠ x₃ := by
        intro h; subst h
        have := hSub3 ({x₀, x₁, x₂, x₂} : Finset (Fin N)) (a := x₀) (b := x₁) (c := x₂)
          (fun y hy => by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto)
        omega
      dsimp only [zhTetFinset] at hm ⊢
      by_cases hm0 : m = x₀
      · subst hm0; simp only [cut2epmTetLinkOri, ↓reduceIte]; ext y
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact ⟨by tauto, hx01.symm⟩; exact ⟨by tauto, hx02.symm⟩; exact ⟨by tauto, hx03.symm⟩,
          fun ⟨_, _⟩ => by tauto⟩
      · by_cases hm1 : m = x₁
        · subst hm1; simp only [cut2epmTetLinkOri, hm0, ↓reduceIte]; ext y
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact ⟨by tauto, hx01⟩; exact ⟨by tauto, hx13.symm⟩; exact ⟨by tauto, hx12.symm⟩,
            fun ⟨_, _⟩ => by tauto⟩
        · by_cases hm2 : m = x₂
          · subst hm2; simp only [cut2epmTetLinkOri, hm0, hm1, ↓reduceIte]; ext y
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact ⟨by tauto, hx02⟩; exact ⟨by tauto, hx12⟩; exact ⟨by tauto, hx23.symm⟩,
              fun ⟨_, _⟩ => by tauto⟩
          · have hm3 : m = x₃ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
            subst hm3; simp only [cut2epmTetLinkOri, hm0, hm1, hm2, ↓reduceIte]; ext y
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact ⟨by tauto, hx03⟩; exact ⟨by tauto, hx23⟩; exact ⟨by tauto, hx13⟩,
              fun ⟨_, _⟩ => by tauto⟩

    have hTetLinkOriRev : ∀ {N : ℕ} (τ : Fin N × Fin N × Fin N × Fin N) (m u w : Fin N),
        m ∈ zhTetFinset τ →
        fc1edTriHasDirEdge (cut2epmTetLinkOri τ m) u w = true →
        zhTetHasOrientedFace τ m w u = true := by
      rintro N ⟨x₀, x₁, x₂, x₃⟩ m u w hm hDir
      dsimp only [zhTetFinset] at hm
      by_cases hm0 : m = x₀
      · subst hm0
        simp only [cut2epmTetLinkOri, ↓reduceIte, fc1edTriHasDirEdge, decide_eq_true_eq] at hDir
        rcases hDir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [zhTetHasOrientedFace, zhEvenCycle3]
      · by_cases hm1 : m = x₁
        · subst hm1
          simp only [cut2epmTetLinkOri, hm0, ↓reduceIte, fc1edTriHasDirEdge, decide_eq_true_eq] at hDir
          rcases hDir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [zhTetHasOrientedFace, zhEvenCycle3]
        · by_cases hm2 : m = x₂
          · subst hm2
            simp only [cut2epmTetLinkOri, hm0, hm1, ↓reduceIte, fc1edTriHasDirEdge, decide_eq_true_eq] at hDir
            rcases hDir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [zhTetHasOrientedFace, zhEvenCycle3]
          · have hm3 : m = x₃ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
            subst hm3
            simp only [cut2epmTetLinkOri, hm0, hm1, hm2, ↓reduceIte, fc1edTriHasDirEdge, decide_eq_true_eq] at hDir
            rcases hDir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [zhTetHasOrientedFace, zhEvenCycle3]

    dsimp only
    let K_bis := cut2epmBisMan K' C'₂
    let M₂ := cut2epmCutMan3 K' C'₂
    let r := cut2epmRExt K' C'₂
    let φ : Fin M₂.n → Fin K_bis.n := fun j => (r.symm j).1
    let C'₂_bis := cut2epmC2Bis K' C'₂
    let V_off := cut2epmVOff K' C'₂
    let V_lid := cut2epmVLid K' C'₂
    have hBdryIff_φ : ∀ F : Finset (Fin M₂.n),
        M₂.isBdryFace F ↔
          F.card = 3 ∧
          (((F.image φ) ⊆ V_lid ∧ ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, (F.image φ) ⊆ zhTetFinset τ) ∨
           (¬ ((F.image φ) ⊆ V_lid) ∧ K_bis.isBdryFace (F.image φ))) :=
      fun F => hBdryIff F
    have hEmbedCarrier_φ : ∀ (w : Fin M₂.n → ℝ) (S : Finset (Fin M₂.n)),
        w ∈ zhSimplexCarrier M₂.n S ↔
          cut2epmEmbedM K' C'₂ w ∈ zhSimplexCarrier K_bis.n (S.image φ) :=
      fun w S => hEmbedCarrier w S
    obtain ⟨hB1, _, hB3, hB4, _, hB6, hB7a, hB7b, hB7c, hB7d, hB8, hB9, hB10, hB11, hB12, hB13⟩ :=
      hBisSpec

    have hMemBdryVerts : ∀ y : Fin K'.n,
        y ∈ cut2epmBdryVerts K' ↔ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ y ∈ f := by
      intro y; simp [cut2epmBdryVerts]
    have hMemExtVerts : ∀ x : Fin K_bis.n,
        x ∈ cut2epmExtVerts K' C'₂ ↔ ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, x ∈ zhTetFinset τ := by
      intro x; simp [cut2epmExtVerts]

    have hφ_inj : Function.Injective φ := Subtype.val_injective.comp r.symm.injective
    have hφ_mem : ∀ j : Fin M₂.n, φ j ∈ cut2epmExtVerts K' C'₂ := fun j =>
      (hMemExtVerts (φ j)).mpr (r.symm j).2
    have hφ_r : ∀ (q : Fin K_bis.n) (hq : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, q ∈ zhTetFinset τ),
        φ (r ⟨q, hq⟩) = q := by
      intro q hq; change ((r.symm (r ⟨q, hq⟩)).1 : Fin K_bis.n) = q; rw [r.symm_apply_apply]

    let liftTet : {τ // τ ∈ cut2epmExtTetsRaw K' C'₂} →
        Fin M₂.n × Fin M₂.n × Fin M₂.n × Fin M₂.n :=
      fun ⟨τ, hτ⟩ =>
        (r ⟨τ.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.2.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.2.2, τ, hτ, by simp [zhTetFinset]⟩)
    have hM2_tets : M₂.tets = (cut2epmExtTetsRaw K' C'₂).attach.map liftTet := rfl
    have hMapLift : ∀ x : {τ // τ ∈ cut2epmExtTetsRaw K' C'₂}, fc1iMapTet4 φ (liftTet x) = x.1 := by
      rintro ⟨⟨a₀, a₁, a₂, a₃⟩, hτ⟩; simp only [fc1iMapTet4, liftTet, hφ_r]
    have hFinsetLift : ∀ x : {τ // τ ∈ cut2epmExtTetsRaw K' C'₂},
        (zhTetFinset (liftTet x)).image φ = zhTetFinset x.1 := by
      intro x
      calc (zhTetFinset (liftTet x)).image φ
          = zhTetFinset (fc1iMapTet4 φ (liftTet x)) := by ext z; simp [zhTetFinset, fc1iMapTet4]
        _ = zhTetFinset x.1 := by rw [hMapLift x]

    have hText_sub : (cut2epmExtTetsRaw K' C'₂).Sublist K_bis.tets := List.filter_sublist

    have hLidTetParent : ∀ τ ∈ K_bis.tets, (zhTetFinset τ ∩ V_lid).Nonempty →
        ∃ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty ∧
          τ ∈ fc1tIterTets (cut2epmCrossEdges K' C'₂).length [t] (cut2epmCrossFn K' C'₂) := by
      intro τ hτ hLidNe
      have hτ_flat : τ ∈ K'.tets.flatMap
          (fun t => fc1tIterTets (cut2epmCrossEdges K' C'₂).length [t] (cut2epmCrossFn K' C'₂)) := by
        rw [← hB4]; exact hτ
      rcases List.mem_flatMap.mp hτ_flat with ⟨t, ht, hτ_sub⟩
      refine ⟨t, ht, ?_, hτ_sub⟩
      by_contra hNotNe
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hNotNe
      have hSubEq := hB6 t ht hNotNe; dsimp only at hSubEq
      rw [hSubEq, List.mem_singleton] at hτ_sub
      rcases hLidNe with ⟨x₀, hx₀⟩
      have hx₀_τ : x₀ ∈ zhTetFinset τ := (Finset.mem_inter.mp hx₀).1
      have hx₀_ge : K'.n ≤ x₀.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₀).2).2
      rw [hτ_sub] at hx₀_τ
      have hImg0 : zhTetFinset
          (fc1iMapTet4 (@fc1tCast0 K'.n (cut2epmCrossEdges K' C'₂).length) t) =
          (zhTetFinset t).image (@fc1tCast0 K'.n (cut2epmCrossEdges K' C'₂).length) := by
        ext y; simp [zhTetFinset, fc1iMapTet4]
      rw [hImg0] at hx₀_τ
      rcases Finset.mem_image.mp hx₀_τ with ⟨u₀, _, rfl⟩
      exact Nat.not_le_of_lt u₀.isLt hx₀_ge

    intro v hmv_lid
    let mv : Fin K_bis.n := φ v
    have hmv_ge : K'.n ≤ mv.val := (Finset.mem_filter.mp hmv_lid).2
    let j : Fin (cut2epmCrossEdges K' C'₂).length :=
      ⟨mv.val - K'.n, by
        have hlt : mv.val < K'.n + (cut2epmCrossEdges K' C'₂).length := mv.isLt; omega⟩
    have hmv_eq_mid : (fc1tMidVert K'.n j : Fin K_bis.n) = mv :=
      Fin.ext (by dsimp [fc1tMidVert, j]; omega)

    let lkM := (M₂.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v})
    let T_mv_bis := K_bis.tets.filter (fun τ => decide (mv ∈ zhTetFinset τ))
    let T_mv_col := K_bis.tets.filter
      (fun τ => decide (mv ∈ zhTetFinset τ ∧ (zhTetFinset τ ∩ C'₂_bis).Nonempty))
    let T_mv_ext := (cut2epmExtTetsRaw K' C'₂).filter (fun τ => decide (mv ∈ zhTetFinset τ))
    let lkBis := T_mv_bis.map (fun τ => zhTetFinset τ \ {mv})
    let lkCol := T_mv_col.map (fun τ => zhTetFinset τ \ {mv})
    let lkExt := T_mv_ext.map (fun τ => zhTetFinset τ \ {mv})

    let g : Fin K_bis.n → Fin M₂.n := fun x =>
      if hx : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, x ∈ zhTetFinset τ then (r ⟨x, hx⟩ : Fin M₂.n) else v
    have hφ_g : ∀ {x : Fin K_bis.n}, x ∈ cut2epmExtVerts K' C'₂ → φ (g x) = x := by
      intro x hx
      have hex := (hMemExtVerts x).mp hx
      have hg_eq : g x = (r ⟨x, hex⟩ : Fin M₂.n) := dif_pos hex
      rw [hg_eq]; exact hφ_r x hex
    have hg_inj : Set.InjOn g (cut2epmExtVerts K' C'₂) := fun x₁ hx₁ x₂ hx₂ hEq =>
      (hφ_g hx₁).symm.trans ((congrArg φ hEq).trans (hφ_g hx₂))
    have hg_mv : g mv = v := hφ_inj (hφ_g (hφ_mem v))
    have hImgRound : ∀ {S : Finset (Fin K_bis.n)}, S ⊆ cut2epmExtVerts K' C'₂ →
        (S.image g).image φ = S := by
      intro S hS; ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hφ_g (hS hy)]; exact hy
      · intro hx; exact ⟨g x, ⟨x, hx, rfl⟩, hφ_g (hS hx)⟩

    have hLkRelabel : Set.InjOn g (surf2Verts K_bis.n lkExt) ∧
        lkM = lkExt.map (fun f => f.image g) := by
      have hSubLkExt : surf2Verts K_bis.n lkExt ⊆ cut2epmExtVerts K' C'₂ := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨f, hf, hxf⟩
        rcases List.mem_map.mp hf with ⟨τ, hτ_flt, rfl⟩
        exact (hMemExtVerts x).mpr ⟨τ, (List.mem_filter.mp hτ_flt).1, (Finset.mem_sdiff.mp hxf).1⟩
      refine ⟨hg_inj.mono hSubLkExt, ?_⟩
      dsimp only [lkM, lkExt, T_mv_ext]
      rw [hM2_tets, List.filter_map, List.map_map]
      have hLiftSdiff : ∀ x : {τ // τ ∈ cut2epmExtTetsRaw K' C'₂},
          zhTetFinset (liftTet x) \ {v} = (zhTetFinset x.1 \ {mv}).image g := by
        rintro ⟨τ, hτ⟩
        have hτ_V : zhTetFinset τ ⊆ cut2epmExtVerts K' C'₂ := fun y hy =>
          (hMemExtVerts y).mpr ⟨τ, hτ, hy⟩
        have hLiftImg : zhTetFinset (liftTet ⟨τ, hτ⟩) = (zhTetFinset τ).image g := by
          apply Finset.image_injective hφ_inj
          rw [hFinsetLift ⟨τ, hτ⟩, hImgRound hτ_V]
        rw [hLiftImg, ← hg_mv]
        ext y; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun ⟨⟨z, hz, hgz⟩, hne⟩ => ⟨z, ⟨hz, fun hzm => hne (hgz ▸ congrArg g hzm)⟩, hgz⟩,
          fun ⟨z, ⟨hz, hzm⟩, hgz⟩ => ⟨⟨z, hz, hgz⟩,
            fun hEq => hzm (hg_inj (hτ_V hz) (hφ_mem v) (hgz.trans hEq))⟩⟩
      have hFltCongr : (cut2epmExtTetsRaw K' C'₂).attach.filter
          ((fun t => decide (v ∈ zhTetFinset t)) ∘ liftTet) =
          (cut2epmExtTetsRaw K' C'₂).attach.filter (fun x => decide (mv ∈ zhTetFinset x.1)) := by
        refine List.filter_congr fun x _ => ?_
        simp only [Function.comp_apply, decide_eq_decide]
        constructor
        · intro hv_mem; rw [← hFinsetLift x]; exact Finset.mem_image_of_mem φ hv_mem
        · intro hmv_mem; rw [← hFinsetLift x] at hmv_mem
          rcases Finset.mem_image.mp hmv_mem with ⟨u, hu, hEq⟩
          exact hφ_inj hEq ▸ hu
      rw [hFltCongr]
      calc List.map ((fun t => zhTetFinset t \ {v}) ∘ liftTet)
            ((cut2epmExtTetsRaw K' C'₂).attach.filter (fun x => decide (mv ∈ zhTetFinset x.1)))
          = List.map ((fun τ => (zhTetFinset τ \ {mv}).image g) ∘ Subtype.val)
            ((cut2epmExtTetsRaw K' C'₂).attach.filter (fun x => decide (mv ∈ zhTetFinset x.1))) :=
              List.map_congr_left fun x _ => hLiftSdiff x
        _ = List.map (fun τ => (zhTetFinset τ \ {mv}).image g)
            (List.map Subtype.val
              ((cut2epmExtTetsRaw K' C'₂).attach.filter (fun x => decide (mv ∈ zhTetFinset x.1)))) := by
              rw [List.map_map]
        _ = List.map (fun f => f.image g)
            (List.map (fun τ => zhTetFinset τ \ {mv})
              ((cut2epmExtTetsRaw K' C'₂).filter (fun τ => decide (mv ∈ zhTetFinset τ)))) := by
              rw [hAttachFilter (cut2epmExtTetsRaw K' C'₂) (fun τ => decide (mv ∈ zhTetFinset τ)),
                List.map_map]
              rfl

    have hLidFaceMult1 : ∀ F_lid : Finset (Fin K_bis.n),
        F_lid.card = 3 → F_lid ⊆ V_lid → mv ∈ F_lid →
        (∃ τ ∈ K_bis.tets, F_lid ⊆ zhTetFinset τ) →
        let e := F_lid \ {mv}
        (lkCol.filter (fun f => decide (e ⊆ f))).length = 1 ∧
        (lkExt.filter (fun f => decide (e ⊆ f))).length = 1 ∧
        e ∈ surf2BdryEdges K_bis.n lkCol ∧
        e ∈ surf2BdryEdges K_bis.n lkExt := by
      intro F_lid hCard3 hSubLid hmv_Flid hExτ e
      obtain ⟨_, hCol1, hExt1⟩ := hB13 F_lid hCard3 hSubLid hExτ
      have he2 : e.card = 2 := by
        dsimp only [e]; rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmv_Flid, hCard3]
      have hIns : insert mv e = F_lid := by
        dsimp only [e]; rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hmv_Flid]
      have hSubIff : ∀ τ : Fin K_bis.n × Fin K_bis.n × Fin K_bis.n × Fin K_bis.n,
          (mv ∈ zhTetFinset τ ∧ e ⊆ zhTetFinset τ \ {mv}) ↔ F_lid ⊆ zhTetFinset τ := by
        intro τ; rw [← hIns]
        constructor
        · rintro ⟨hmv_τ, he_sdiff⟩ x hx
          rcases Finset.mem_insert.mp hx with rfl | hxe
          · exact hmv_τ
          · exact (Finset.mem_sdiff.mp (he_sdiff hxe)).1
        · intro hSub
          exact ⟨hSub (Finset.mem_insert_self mv e), fun x hxe => Finset.mem_sdiff.mpr
            ⟨hSub (Finset.mem_insert_of_mem hxe), (Finset.mem_sdiff.mp hxe).2⟩⟩
      have hLenCol : (lkCol.filter (fun f => decide (e ⊆ f))).length = 1 := by
        dsimp only [lkCol, T_mv_col]
        rw [List.filter_map, List.length_map, List.filter_filter]
        have hCongr : K_bis.tets.filter
            (fun τ => ((fun f => decide (e ⊆ f)) ∘ (fun τ => zhTetFinset τ \ {mv})) τ &&
              decide (mv ∈ zhTetFinset τ ∧ (zhTetFinset τ ∩ C'₂_bis).Nonempty)) =
            K_bis.tets.filter
              (fun σ => decide (F_lid ⊆ zhTetFinset σ ∧ (zhTetFinset σ ∩ C'₂_bis).Nonempty)) := by
          refine List.filter_congr fun τ _ => ?_
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, ← hSubIff τ]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1, h3⟩⟩
        rw [hCongr]; exact hCol1
      have hLenExt : (lkExt.filter (fun f => decide (e ⊆ f))).length = 1 := by
        dsimp only [lkExt, T_mv_ext]
        rw [List.filter_map, List.length_map, List.filter_filter]
        have hCongr : (cut2epmExtTetsRaw K' C'₂).filter
            (fun τ => ((fun f => decide (e ⊆ f)) ∘ (fun τ => zhTetFinset τ \ {mv})) τ &&
              decide (mv ∈ zhTetFinset τ)) =
            (cut2epmExtTetsRaw K' C'₂).filter (fun σ => decide (F_lid ⊆ zhTetFinset σ)) := by
          refine List.filter_congr fun τ _ => ?_
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, ← hSubIff τ]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
        rw [hCongr]; exact hExt1
      have he_in_col : e ∈ surf2BdryEdges K_bis.n lkCol := by
        have hne : lkCol.filter (fun f => decide (e ⊆ f)) ≠ [] := by
          intro hnil; rw [hnil] at hLenCol; simp at hLenCol
        rcases List.exists_mem_of_ne_nil _ hne with ⟨f, hf⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2,
          f, (List.mem_filter.mp hf).1, of_decide_eq_true (List.mem_filter.mp hf).2⟩, hLenCol⟩
      have he_in_ext : e ∈ surf2BdryEdges K_bis.n lkExt := by
        have hne : lkExt.filter (fun f => decide (e ⊆ f)) ≠ [] := by
          intro hnil; rw [hnil] at hLenExt; simp at hLenExt
        rcases List.exists_mem_of_ne_nil _ hne with ⟨f, hf⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2,
          f, (List.mem_filter.mp hf).1, of_decide_eq_true (List.mem_filter.mp hf).2⟩, hLenExt⟩
      exact ⟨hLenCol, hLenExt, he_in_col, he_in_ext⟩

    rcases (r.symm v).2 with ⟨τ₀_v, hτ₀_v_ext, hmv_τ₀_v⟩
    obtain ⟨t₀_v, ht₀_v, ht₀_v_ne, hτ₀_v_sub⟩ := hLidTetParent τ₀_v
      (hText_sub.subset hτ₀_v_ext) ⟨mv, Finset.mem_inter.mpr ⟨hmv_τ₀_v, hmv_lid⟩⟩
    obtain ⟨F_lid₀, hFlid₀_3, hFlid₀_sub, hFlid₀_inter, _, hFlid₀_ext1⟩ :=
      (hB12 t₀_v ht₀_v ht₀_v_ne).2.1 τ₀_v hτ₀_v_sub ⟨mv, Finset.mem_inter.mpr ⟨hmv_τ₀_v, hmv_lid⟩⟩
    have hmv_Flid₀ : mv ∈ F_lid₀ := hFlid₀_inter (Finset.mem_inter.mpr ⟨hmv_τ₀_v, hmv_lid⟩)
    have hExσ_Flid₀ : ∃ σ ∈ cut2epmExtTetsRaw K' C'₂, F_lid₀ ⊆ zhTetFinset σ := by
      have hne : (cut2epmExtTetsRaw K' C'₂).filter (fun σ => decide (F_lid₀ ⊆ zhTetFinset σ)) ≠ [] := by
        intro hnil; rw [hnil] at hFlid₀_ext1; simp at hFlid₀_ext1
      rcases List.exists_mem_of_ne_nil _ hne with ⟨σ, hσ⟩
      exact ⟨σ, (List.mem_filter.mp hσ).1, of_decide_eq_true (List.mem_filter.mp hσ).2⟩
    have hM2BdryAtV : ∃ F : Finset (Fin M₂.n), M₂.isBdryFace F ∧ v ∈ F := by
      rcases hExσ_Flid₀ with ⟨σ₀, hσ₀_ext, hFlid₀_σ₀⟩
      have hFlid₀_Vext : F_lid₀ ⊆ cut2epmExtVerts K' C'₂ := fun x hx =>
        (hMemExtVerts x).mpr ⟨σ₀, hσ₀_ext, hFlid₀_σ₀ hx⟩
      refine ⟨F_lid₀.image g, ?_, ?_⟩
      · rw [hBdryIff_φ (F_lid₀.image g),
          hImgRound hFlid₀_Vext, Finset.card_image_of_injOn (hg_inj.mono hFlid₀_Vext)]
        exact ⟨hFlid₀_3, Or.inl ⟨hFlid₀_sub, σ₀, hσ₀_ext, hFlid₀_σ₀⟩⟩
      · rw [← hg_mv]; exact Finset.mem_image_of_mem g hmv_Flid₀

    have hTcol_eq : T_mv_col =
        T_mv_bis.filter (fun τ => decide ((zhTetFinset τ ∩ C'₂_bis).Nonempty)) := by
      dsimp only [T_mv_col, T_mv_bis]; rw [List.filter_filter]
      refine List.filter_congr fun τ _ => ?_
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    have hText_eq : T_mv_ext =
        T_mv_bis.filter (fun τ => !decide ((zhTetFinset τ ∩ C'₂_bis).Nonempty)) := by
      dsimp only [T_mv_ext, T_mv_bis]; unfold cut2epmExtTetsRaw
      rw [List.filter_filter, List.filter_filter]
      refine List.filter_congr fun τ _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    have hPerm_Tmv : (T_mv_col ++ T_mv_ext).Perm T_mv_bis := by
      rw [hTcol_eq, hText_eq]; exact hFilterPartPerm T_mv_bis _
    have hPerm_lk : (lkCol ++ lkExt).Perm lkBis := by
      dsimp only [lkCol, lkExt, lkBis]; rw [← List.map_append]; exact hPerm_Tmv.map _
    have hSub_lkCol : lkCol.Sublist lkBis := by
      dsimp only [lkCol, lkBis]; rw [hTcol_eq]; exact List.filter_sublist.map _
    have hSub_lkExt : lkExt.Sublist lkBis := by
      dsimp only [lkExt, lkBis]; rw [hText_eq]; exact List.filter_sublist.map _

    have hBisGlobal : lkBis.Nodup ∧ (∀ f ∈ lkBis, f.card = 3) ∧
        (∀ e ∈ surf2Edges K_bis.n lkBis,
          (lkBis.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (lkBis.filter (fun f => decide (e ⊆ f))).length = 2) ∧
        (∀ x ∈ surf2Verts K_bis.n lkBis,
          let lkE := (lkBis.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
          let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
          IsSimpleGraphConn lkV lkE ∧
          ((∃ e ∈ surf2BdryEdges K_bis.n lkBis, x ∈ e) →
            (lkV.filter (fun u => (lkE.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkV,
              (lkE.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkE.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges K_bis.n lkBis, x ∈ e) →
            ∀ u ∈ lkV, (lkE.filter (fun s => decide (u ∈ s))).length = 2)) := by
      by_cases hmv_bdry : ∃ F : Finset (Fin K_bis.n), K_bis.isBdryFace F ∧ mv ∈ F
      · have hD : IsCombDisk2 K_bis.n lkBis := ((hB1.2.2.2.2.2.2 mv).2 hmv_bdry).1
        exact ⟨hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1⟩
      · have hNo : ∀ F : Finset (Fin K_bis.n), K_bis.isBdryFace F → mv ∉ F :=
          fun F hF hm => hmv_bdry ⟨F, hF, hm⟩
        have hS : IsClosedCombSurf2 K_bis.n lkBis := ((hB1.2.2.2.2.2.2 mv).1 hNo).1
        have hNoBdryE : ∀ e : Finset (Fin K_bis.n), e ∉ surf2BdryEdges K_bis.n lkBis := by
          intro e he
          have hlen1 := (Finset.mem_filter.mp he).2
          have hlen2 := hS.2.2.2.1 e (Finset.mem_of_mem_filter e he)
          omega
        refine ⟨hS.2.1, hS.2.2.1, fun e he => Or.inr (hS.2.2.2.1 e he), fun x hx => ?_⟩
        obtain ⟨hConn, hDeg2⟩ := hS.2.2.2.2 x hx
        refine ⟨hConn, ?_, fun _ => hDeg2⟩
        rintro ⟨e, he, _⟩; exact absurd he (hNoBdryE e)

    obtain ⟨hNodup_lkBis, hCard3_lkBis, hEdgeMult_lkBis, hVertLk_lkBis⟩ := hBisGlobal
    have hNodup_app : (lkCol ++ lkExt).Nodup := hPerm_lk.nodup_iff.mpr hNodup_lkBis
    have hNodup_lkCol : lkCol.Nodup := (List.nodup_append.mp hNodup_app).1
    have hNodup_lkExt : lkExt.Nodup := (List.nodup_append.mp hNodup_app).2.1

    have hColTriProps : ∀ f ∈ lkCol,
        f ⊆ C'₂_bis ∪ (V_lid \ {mv}) ∧ (f ∩ C'₂_bis).Nonempty := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨τ, hτ_flt, rfl⟩
      have hτ : τ ∈ K_bis.tets := (List.mem_filter.mp hτ_flt).1
      obtain ⟨_, u₀, hu₀⟩ := of_decide_eq_true (List.mem_filter.mp hτ_flt).2
      rcases Finset.mem_inter.mp hu₀ with ⟨hu₀_τ, hu₀_C2⟩
      refine ⟨?_, ⟨u₀, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu₀_τ, ?_⟩, hu₀_C2⟩⟩⟩
      · intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hx_τ, hx_ne⟩
        have hx_univ : x ∈ C'₂_bis ∪ V_off ∪ V_lid := by rw [hB7d]; exact Finset.mem_univ x
        rcases Finset.mem_union.mp hx_univ with hxCO | hxL
        · rcases Finset.mem_union.mp hxCO with hxC | hxO
          · exact Finset.mem_union_left _ hxC
          · exfalso; exact hB9 τ hτ ⟨⟨u₀, Finset.mem_inter.mpr ⟨hu₀_τ, hu₀_C2⟩⟩,
              ⟨x, Finset.mem_inter.mpr ⟨hx_τ, hxO⟩⟩⟩
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxL, hx_ne⟩)
      · exact Finset.notMem_singleton.mpr fun hEq =>
          Finset.disjoint_left.mp hB7b hu₀_C2 (hEq ▸ hmv_lid)

    have hExtTriProps : ∀ f ∈ lkExt,
        f ⊆ V_off ∪ (V_lid \ {mv}) ∧ (f ∩ V_off).Nonempty := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨τ, hτ_flt, rfl⟩
      rcases List.mem_filter.mp hτ_flt with ⟨hτ_ext, hmv_dec⟩
      have hmv_τ : mv ∈ zhTetFinset τ := of_decide_eq_true hmv_dec
      rcases List.mem_filter.mp hτ_ext with ⟨hτ, hDisj_dec⟩
      have hDisj : Disjoint (zhTetFinset τ) C'₂_bis := of_decide_eq_true hDisj_dec
      obtain ⟨t_p, ht_p, ht_p_ne, hτ_sub⟩ :=
        hLidTetParent τ hτ ⟨mv, Finset.mem_inter.mpr ⟨hmv_τ, hmv_lid⟩⟩
      obtain ⟨b_int, hb_int, hb_τ⟩ := (hB12 t_p ht_p ht_p_ne).1 τ hτ_sub hDisj
      have hb_off : (fc1tCast0 b_int : Fin K_bis.n) ∈ V_off :=
        Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb_int).1).2⟩)
      refine ⟨?_, ⟨fc1tCast0 b_int, Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hb_τ, Finset.notMem_singleton.mpr fun hEq =>
          Finset.disjoint_left.mp hB7c hb_off (hEq ▸ hmv_lid)⟩, hb_off⟩⟩⟩
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx_τ, hx_ne⟩
      have hx_univ : x ∈ C'₂_bis ∪ V_off ∪ V_lid := by rw [hB7d]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hx_univ with hxCO | hxL
      · rcases Finset.mem_union.mp hxCO with hxC | hxO
        · exact absurd hxC (Finset.disjoint_left.mp hDisj hx_τ)
        · exact Finset.mem_union_left _ hxO
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxL, hx_ne⟩)

    have hFilterPerm : ∀ P : Finset (Fin K_bis.n) → Bool,
        ((lkCol.filter P) ++ (lkExt.filter P)).Perm (lkBis.filter P) := by
      intro P; rw [← List.filter_append]; exact hPerm_lk.filter P

    have hMultSum : ∀ e : Finset (Fin K_bis.n),
        (lkCol.filter (fun f => decide (e ⊆ f))).length +
        (lkExt.filter (fun f => decide (e ⊆ f))).length =
        (lkBis.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      have hL := (hFilterPerm (fun f => decide (e ⊆ f))).length_eq
      rw [List.length_append] at hL; exact hL

    have hEdgeMult_col : ∀ e ∈ surf2Edges K_bis.n lkCol,
        (lkCol.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (lkCol.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨he2, f₀, hf₀, hef₀⟩
      have he_bis : e ∈ surf2Edges K_bis.n lkBis :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, f₀, hSub_lkCol.subset hf₀, hef₀⟩
      have hPos : 1 ≤ (lkCol.filter (fun f => decide (e ⊆ f))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₀, decide_eq_true hef₀⟩)
      have hS := hMultSum e
      rcases hEdgeMult_lkBis e he_bis with h1 | h2 <;> omega

    have hEdgeMult_ext : ∀ e ∈ surf2Edges K_bis.n lkExt,
        (lkExt.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (lkExt.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨he2, f₀, hf₀, hef₀⟩
      have he_bis : e ∈ surf2Edges K_bis.n lkBis :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, f₀, hSub_lkExt.subset hf₀, hef₀⟩
      have hPos : 1 ≤ (lkExt.filter (fun f => decide (e ⊆ f))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₀, decide_eq_true hef₀⟩)
      have hS := hMultSum e
      rcases hEdgeMult_lkBis e he_bis with h1 | h2 <;> omega

    let Γ_mv := surf2Verts K_bis.n lkBis ∩ V_lid
    have hGammaInBothBdry : ∀ m' ∈ Γ_mv,
        m' ≠ mv ∧
        m' ∈ surf2Verts K_bis.n lkCol ∧
        m' ∈ surf2Verts K_bis.n lkExt ∧
        (∃ e ∈ surf2BdryEdges K_bis.n lkCol, m' ∈ e) ∧
        (∃ e ∈ surf2BdryEdges K_bis.n lkExt, m' ∈ e) := by
      intro m' hm'
      rcases Finset.mem_inter.mp hm' with ⟨hm'_V, hm'_lid⟩
      rcases (Finset.mem_filter.mp hm'_V).2 with ⟨f₀, hf₀, hm'_f₀⟩
      rcases List.mem_map.mp hf₀ with ⟨τ₀, hτ₀_flt, rfl⟩
      have hτ₀ : τ₀ ∈ K_bis.tets := (List.mem_filter.mp hτ₀_flt).1
      have hmv_τ₀ : mv ∈ zhTetFinset τ₀ := of_decide_eq_true (List.mem_filter.mp hτ₀_flt).2
      have hm'_τ₀ : m' ∈ zhTetFinset τ₀ := (Finset.mem_sdiff.mp hm'_f₀).1
      have hm'_ne : m' ≠ mv := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hm'_f₀).2
      obtain ⟨t_p, ht_p, ht_p_ne, hτ₀_sub⟩ :=
        hLidTetParent τ₀ hτ₀ ⟨mv, Finset.mem_inter.mpr ⟨hmv_τ₀, hmv_lid⟩⟩
      obtain ⟨F_lid, hFlid3, hFlid_sub, hFlid_inter, hC1, _⟩ :=
        (hB12 t_p ht_p ht_p_ne).2.1 τ₀ hτ₀_sub ⟨mv, Finset.mem_inter.mpr ⟨hmv_τ₀, hmv_lid⟩⟩
      have hmv_Flid : mv ∈ F_lid := hFlid_inter (Finset.mem_inter.mpr ⟨hmv_τ₀, hmv_lid⟩)
      have hm'_Flid : m' ∈ F_lid := hFlid_inter (Finset.mem_inter.mpr ⟨hm'_τ₀, hm'_lid⟩)
      have hExτ_Flid : ∃ σ ∈ K_bis.tets, F_lid ⊆ zhTetFinset σ := by
        have hne : K_bis.tets.filter
            (fun σ => decide (F_lid ⊆ zhTetFinset σ ∧ (zhTetFinset σ ∩ C'₂_bis).Nonempty)) ≠ [] := by
          intro hnil; rw [hnil] at hC1; simp at hC1
        rcases List.exists_mem_of_ne_nil _ hne with ⟨σ, hσ⟩
        exact ⟨σ, (List.mem_filter.mp hσ).1, (of_decide_eq_true (List.mem_filter.mp hσ).2).1⟩
      obtain ⟨_, _, he_col, he_ext⟩ := hLidFaceMult1 F_lid hFlid3 hFlid_sub hmv_Flid hExτ_Flid
      have hm'_e : m' ∈ F_lid \ {mv} :=
        Finset.mem_sdiff.mpr ⟨hm'_Flid, Finset.notMem_singleton.mpr hm'_ne⟩
      have hm'_Vcol : m' ∈ surf2Verts K_bis.n lkCol := by
        rcases (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ he_col)).2.2 with ⟨f, hf, hef⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ m', f, hf, hef hm'_e⟩
      have hm'_Vext : m' ∈ surf2Verts K_bis.n lkExt := by
        rcases (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ he_ext)).2.2 with ⟨f, hf, hef⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ m', f, hf, hef hm'_e⟩
      exact ⟨hm'_ne, hm'_Vcol, hm'_Vext, ⟨F_lid \ {mv}, he_col, hm'_e⟩,
        ⟨F_lid \ {mv}, he_ext, hm'_e⟩⟩

    let M_third_fn : Fin K_bis.n → Finset (Fin K_bis.n) := fun m' =>
      Finset.univ.filter (fun m'' : Fin K_bis.n =>
        m'' ∈ V_lid \ {mv, m'} ∧
        ∃ τ ∈ K_bis.tets, ({mv, m', m''} : Finset (Fin K_bis.n)) ⊆ zhTetFinset τ)

    have hCard_j := hCard j
    dsimp only at hCard_j
    have hCard_mv_A : ∀ m' ∈ Γ_mv,
        1 ≤ (M_third_fn m').card ∧ (M_third_fn m').card ≤ 2 ∧
        ((∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e) → (M_third_fn m').card = 1) := by
      intro m' hm'
      have h1 := hCard_j.1 m'; rw [hmv_eq_mid] at h1; exact h1 hm'

    have hGammaVertLink : ∀ m' ∈ Γ_mv,
        let E_glob := (lkBis.filter (fun f => decide (m' ∈ f))).map (fun f => f \ {m'})
        let E_c := (lkCol.filter (fun f => decide (m' ∈ f))).map (fun f => f \ {m'})
        let E_e := (lkExt.filter (fun f => decide (m' ∈ f))).map (fun f => f \ {m'})
        let V_glob := Finset.univ.filter (fun u => ∃ s ∈ E_glob, u ∈ s)
        let V_c := Finset.univ.filter (fun u => ∃ s ∈ E_c, u ∈ s)
        let V_e := Finset.univ.filter (fun u => ∃ s ∈ E_e, u ∈ s)
        (IsSimpleGraphConn V_c E_c ∧
         (V_c.filter (fun u => (E_c.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
         ∀ u ∈ V_c,
           (E_c.filter (fun s => decide (u ∈ s))).length = 1 ∨
           (E_c.filter (fun s => decide (u ∈ s))).length = 2) ∧
        (IsSimpleGraphConn V_e E_e ∧
         (V_e.filter (fun u => (E_e.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
         ∀ u ∈ V_e,
           (E_e.filter (fun s => decide (u ∈ s))).length = 1 ∨
           (E_e.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e) → (M_third_fn m').card = 2) ∧
        ((∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e) →
          ((V_glob ∩ C'₂_bis).filter
            (fun u => (E_glob.filter (fun s => decide (u ∈ s))).length = 1)).card = 1) := by
      intro m' hm' E_glob E_c E_e V_glob V_c V_e
      have hm'_Vbis : m' ∈ surf2Verts K_bis.n lkBis := (Finset.mem_inter.mp hm').1
      have hm'_lid : m' ∈ V_lid := (Finset.mem_inter.mp hm').2
      have hm'_ne_mv : m' ≠ mv := (hGammaInBothBdry m' hm').1
      obtain ⟨hConn_glob, hBdry_glob, hInt_glob⟩ := hVertLk_lkBis m' hm'_Vbis

      have hNodup_Eglob : E_glob.Nodup := by
        refine List.Nodup.map_on ?_ (hNodup_lkBis.filter _)
        intro f₁ hf₁ f₂ hf₂ hEq
        have hm₁ : m' ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
        have hm₂ : m' ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
        calc f₁ = insert m' (f₁ \ {m'}) := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hm₁]
          _ = insert m' (f₂ \ {m'}) := by rw [hEq]
          _ = f₂ := by rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hm₂]
      have hCard2_Eglob : ∀ s ∈ E_glob, s.card = 2 := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨f, hf_flt, rfl⟩
        rcases List.mem_filter.mp hf_flt with ⟨hf, hm_dec⟩
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (of_decide_eq_true hm_dec),
          hCard3_lkBis f hf]
      have hSub_Ec : E_c.Sublist E_glob := (hSub_lkCol.filter _).map _
      have hSub_Ee : E_e.Sublist E_glob := (hSub_lkExt.filter _).map _
      have hPerm_Ece : (E_c ++ E_e).Perm E_glob := by
        dsimp only [E_c, E_e, E_glob]; rw [← List.map_append]
        exact (hFilterPerm (fun f => decide (m' ∈ f))).map _
      have hDegSum : ∀ u : Fin K_bis.n,
          (E_c.filter (fun s => decide (u ∈ s))).length +
          (E_e.filter (fun s => decide (u ∈ s))).length =
          (E_glob.filter (fun s => decide (u ∈ s))).length := by
        intro u
        have hP := hPerm_Ece.filter (fun s => decide (u ∈ s))
        rw [List.filter_append] at hP
        have hL := hP.length_eq; rw [List.length_append] at hL; exact hL
      have hDegGlobLe2 : ∀ u ∈ V_glob, (E_glob.filter (fun s => decide (u ∈ s))).length ≤ 2 := by
        intro u hu; dsimp only [E_glob]
        by_cases hb : ∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e
        · rcases (hBdry_glob hb).2 u hu with h1 | h2 <;> omega
        · have h2 := hInt_glob hb u hu; omega
      have hDeg12_Ec : ∀ u ∈ V_c,
          (E_c.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (E_c.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
        have hPos : 1 ≤ (E_c.filter (fun s => decide (u ∈ s))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hs, decide_eq_true hus⟩)
        have hLe := hDegGlobLe2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hSub_Ec.subset hs, hus⟩)
        have hS := hDegSum u; omega
      have hDeg12_Ee : ∀ u ∈ V_e,
          (E_e.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (E_e.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
        have hPos : 1 ≤ (E_e.filter (fun s => decide (u ∈ s))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hs, decide_eq_true hus⟩)
        have hLe := hDegGlobLe2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hSub_Ee.subset hs, hus⟩)
        have hS := hDegSum u; omega

      have hDegEe_zero_on_C2 : ∀ u ∈ C'₂_bis,
          (E_e.filter (fun s => decide (u ∈ s))).length = 0 := by
        intro u huC; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro s hs
        rcases List.mem_map.mp hs with ⟨f, hf_flt, rfl⟩
        have hf_sub := (hExtTriProps f (List.mem_filter.mp hf_flt).1).1
        rw [decide_eq_true_iff]; intro hu_s
        rcases Finset.mem_union.mp (hf_sub (Finset.mem_sdiff.mp hu_s).1) with hO | hL
        · exact Finset.disjoint_left.mp hB7a huC hO
        · exact Finset.disjoint_left.mp hB7b huC (Finset.mem_sdiff.mp hL).1

      have hDegEc_zero_on_Off : ∀ u ∈ V_off,
          (E_c.filter (fun s => decide (u ∈ s))).length = 0 := by
        intro u huO; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro s hs
        rcases List.mem_map.mp hs with ⟨f, hf_flt, rfl⟩
        have hf_sub := (hColTriProps f (List.mem_filter.mp hf_flt).1).1
        rw [decide_eq_true_iff]; intro hu_s
        rcases Finset.mem_union.mp (hf_sub (Finset.mem_sdiff.mp hu_s).1) with hC | hL
        · exact Finset.disjoint_left.mp hB7a hC huO
        · exact Finset.disjoint_left.mp hB7c huO (Finset.mem_sdiff.mp hL).1

      have hVglobLid_eq : V_glob ∩ V_lid = M_third_fn m' := by
        ext u
        simp only [V_glob, M_third_fn, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨s, hs, hus⟩, hu_lid⟩
          rcases List.mem_map.mp hs with ⟨f, hf_flt, rfl⟩
          rcases List.mem_filter.mp hf_flt with ⟨hf_bis, hm'_dec⟩
          have hm'_f : m' ∈ f := of_decide_eq_true hm'_dec
          rcases List.mem_map.mp hf_bis with ⟨τ, hτ_flt, rfl⟩
          have hτ : τ ∈ K_bis.tets := (List.mem_filter.mp hτ_flt).1
          have hmv_τ : mv ∈ zhTetFinset τ := of_decide_eq_true (List.mem_filter.mp hτ_flt).2
          have hu_ne_m' : u ≠ m' := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hus).2
          have hu_f : u ∈ zhTetFinset τ \ {mv} := (Finset.mem_sdiff.mp hus).1
          have hu_ne_mv : u ≠ mv := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hu_f).2
          refine ⟨Finset.mem_sdiff.mpr ⟨hu_lid, by simp [hu_ne_mv, hu_ne_m']⟩, τ, hτ, ?_⟩
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact hmv_τ
          · exact (Finset.mem_sdiff.mp hm'_f).1
          · exact (Finset.mem_sdiff.mp hu_f).1
        · rintro ⟨hu_sdiff, τ, hτ, hSub3⟩
          rcases Finset.mem_sdiff.mp hu_sdiff with ⟨hu_lid, hu_not_pair⟩
          have hu_ne_mv : u ≠ mv := fun h => hu_not_pair (by simp [h])
          have hu_ne_m' : u ≠ m' := fun h => hu_not_pair (by simp [h])
          have hf_bis : zhTetFinset τ \ {mv} ∈ lkBis :=
            List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨hτ, decide_eq_true (hSub3 (by simp))⟩, rfl⟩
          have hm'_f : m' ∈ zhTetFinset τ \ {mv} :=
            Finset.mem_sdiff.mpr ⟨hSub3 (by simp), Finset.notMem_singleton.mpr hm'_ne_mv⟩
          have hs_glob : (zhTetFinset τ \ {mv}) \ {m'} ∈ E_glob :=
            List.mem_map.mpr ⟨zhTetFinset τ \ {mv},
              List.mem_filter.mpr ⟨hf_bis, decide_eq_true hm'_f⟩, rfl⟩
          exact ⟨⟨(zhTetFinset τ \ {mv}) \ {m'}, hs_glob, Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hSub3 (by simp), Finset.notMem_singleton.mpr hu_ne_mv⟩,
             Finset.notMem_singleton.mpr hu_ne_m'⟩⟩, hu_lid⟩

      have hDegOnMthird : ∀ u ∈ M_third_fn m',
          (E_c.filter (fun s => decide (u ∈ s))).length = 1 ∧
          (E_e.filter (fun s => decide (u ∈ s))).length = 1 ∧
          (E_glob.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u huM
        rcases (Finset.mem_filter.mp huM).2 with ⟨hu_sdiff, τ_w, hτ_w, hSub3⟩
        rcases Finset.mem_sdiff.mp hu_sdiff with ⟨hu_lid, hu_not_pair⟩
        have hu_ne_mv : u ≠ mv := fun h => hu_not_pair (by simp [h])
        have hu_ne_m' : u ≠ m' := fun h => hu_not_pair (by simp [h])
        let F3 : Finset (Fin K_bis.n) := {mv, m', u}
        have hF3_card : F3.card = 3 := by
          dsimp only [F3]
          rw [Finset.card_insert_of_notMem (by simp [hm'_ne_mv.symm, hu_ne_mv.symm]),
              Finset.card_pair hu_ne_m'.symm]
        have hF3_sub : F3 ⊆ V_lid := by
          intro y hy; simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        obtain ⟨hMultCol1, hMultExt1, _, _⟩ :=
          hLidFaceMult1 F3 hF3_card hF3_sub (by simp [F3]) ⟨τ_w, hτ_w, hSub3⟩
        have he3_eq : F3 \ {mv} = {m', u} := by
          ext y; simp only [F3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hne⟩ => by rcases h with rfl | rfl | rfl; exact absurd rfl hne; exact Or.inl rfl; exact Or.inr rfl,
            fun h => by rcases h with rfl | rfl; exact ⟨Or.inr (Or.inl rfl), hm'_ne_mv⟩; exact ⟨Or.inr (Or.inr rfl), hu_ne_mv⟩⟩
        rw [he3_eq] at hMultCol1 hMultExt1
        have hLinkDegEqTriMult : ∀ L : List (Finset (Fin K_bis.n)),
            (((L.filter (fun f => decide (m' ∈ f))).map (fun f => f \ {m'})).filter
              (fun s => decide (u ∈ s))).length =
            (L.filter (fun f => decide (({m', u} : Finset (Fin K_bis.n)) ⊆ f))).length := by
          intro L; rw [List.filter_map, List.length_map, List.filter_filter]; congr 1
          refine List.filter_congr fun f _ => ?_
          rw [Bool.eq_iff_iff]; simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨hu_s, hm'_f⟩ y hy => by
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hm'_f
              · rw [Finset.mem_singleton.mp hy']; exact (Finset.mem_sdiff.mp hu_s).1,
            fun hSub => ⟨Finset.mem_sdiff.mpr ⟨hSub (by simp), Finset.notMem_singleton.mpr hu_ne_m'⟩,
              hSub (by simp)⟩⟩
        have hc1 : (E_c.filter (fun s => decide (u ∈ s))).length = 1 := by
          dsimp only [E_c]; rw [hLinkDegEqTriMult lkCol]; exact hMultCol1
        have he1 : (E_e.filter (fun s => decide (u ∈ s))).length = 1 := by
          dsimp only [E_e]; rw [hLinkDegEqTriMult lkExt]; exact hMultExt1
        have hg2 : (E_glob.filter (fun s => decide (u ∈ s))).length = 2 := by
          have hS := hDegSum u; omega
        exact ⟨hc1, he1, hg2⟩

      let D1_c := V_c.filter (fun u => (E_c.filter (fun s => decide (u ∈ s))).length = 1)
      let D1_e := V_e.filter (fun u => (E_e.filter (fun s => decide (u ∈ s))).length = 1)
      let D1_glob := V_glob.filter (fun u => (E_glob.filter (fun s => decide (u ∈ s))).length = 1)
      let D1_bc := (V_glob ∩ C'₂_bis).filter
        (fun u => (E_glob.filter (fun s => decide (u ∈ s))).length = 1)
      let D1_be := (V_glob ∩ V_off).filter
        (fun u => (E_glob.filter (fun s => decide (u ∈ s))).length = 1)

      have hLenPosMem : ∀ (L : List (Finset (Fin K_bis.n))) (u : Fin K_bis.n),
          1 ≤ (L.filter (fun s => decide (u ∈ s))).length → ∃ s ∈ L, u ∈ s := by
        intro L u hPos
        have hne : L.filter (fun s => decide (u ∈ s)) ≠ [] := by
          intro hnil; rw [hnil] at hPos; simp at hPos
        rcases List.exists_mem_of_ne_nil _ hne with ⟨s, hs⟩
        exact ⟨s, (List.mem_filter.mp hs).1, of_decide_eq_true (List.mem_filter.mp hs).2⟩

      have hD1c_eq : D1_c = M_third_fn m' ∪ D1_bc := by
        ext u
        simp only [D1_c, D1_bc, V_c, V_glob, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨s, hs, hus⟩, hdeg1⟩
          rcases List.mem_map.mp hs with ⟨f, hf_flt, rfl⟩
          rcases Finset.mem_union.mp
              ((hColTriProps f (List.mem_filter.mp hf_flt).1).1 (Finset.mem_sdiff.mp hus).1) with huC | huL
          · right
            have h0 := hDegEe_zero_on_C2 u huC; have hS := hDegSum u
            have hg1 : (E_glob.filter (fun s => decide (u ∈ s))).length = 1 := by omega
            exact ⟨⟨hLenPosMem E_glob u (by omega), huC⟩, hg1⟩
          · left
            rw [← hVglobLid_eq]
            exact Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, _, hSub_Ec.subset hs, hus⟩,
               (Finset.mem_sdiff.mp huL).1⟩
        · rintro (huM | ⟨⟨_, huC⟩, hg1⟩)
          · have hc1 := (hDegOnMthird u huM).1
            exact ⟨hLenPosMem E_c u (by omega), hc1⟩
          · have h0 := hDegEe_zero_on_C2 u huC; have hS := hDegSum u
            have hc1 : (E_c.filter (fun s => decide (u ∈ s))).length = 1 := by omega
            exact ⟨hLenPosMem E_c u (by omega), hc1⟩

      have hD1e_eq : D1_e = M_third_fn m' ∪ D1_be := by
        ext u
        simp only [D1_e, D1_be, V_e, V_glob, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨s, hs, hus⟩, hdeg1⟩
          rcases List.mem_map.mp hs with ⟨f, hf_flt, rfl⟩
          rcases Finset.mem_union.mp
              ((hExtTriProps f (List.mem_filter.mp hf_flt).1).1 (Finset.mem_sdiff.mp hus).1) with huO | huL
          · right
            have h0 := hDegEc_zero_on_Off u huO; have hS := hDegSum u
            have hg1 : (E_glob.filter (fun s => decide (u ∈ s))).length = 1 := by omega
            exact ⟨⟨hLenPosMem E_glob u (by omega), huO⟩, hg1⟩
          · left
            rw [← hVglobLid_eq]
            exact Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, _, hSub_Ee.subset hs, hus⟩,
               (Finset.mem_sdiff.mp huL).1⟩
        · rintro (huM | ⟨⟨_, huO⟩, hg1⟩)
          · have he1 := (hDegOnMthird u huM).2.1
            exact ⟨hLenPosMem E_e u (by omega), he1⟩
          · have h0 := hDegEc_zero_on_Off u huO; have hS := hDegSum u
            have he1 : (E_e.filter (fun s => decide (u ∈ s))).length = 1 := by omega
            exact ⟨hLenPosMem E_e u (by omega), he1⟩

      have hD1glob_eq : D1_glob = D1_bc ∪ D1_be := by
        ext u
        simp only [D1_glob, D1_bc, D1_be, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨hu_glob, hg1⟩
          have hu_univ : u ∈ C'₂_bis ∪ V_off ∪ V_lid := by rw [hB7d]; exact Finset.mem_univ u
          rcases Finset.mem_union.mp hu_univ with huCO | huL
          · rcases Finset.mem_union.mp huCO with huC | huO
            · exact Or.inl ⟨⟨hu_glob, huC⟩, hg1⟩
            · exact Or.inr ⟨⟨hu_glob, huO⟩, hg1⟩
          · exfalso
            have huM : u ∈ M_third_fn m' := by
              rw [← hVglobLid_eq]; exact Finset.mem_inter.mpr ⟨hu_glob, huL⟩
            have hg2 := (hDegOnMthird u huM).2.2; omega
        · rintro (⟨⟨hu_glob, _⟩, hg1⟩ | ⟨⟨hu_glob, _⟩, hg1⟩) <;> exact ⟨hu_glob, hg1⟩

      have hDisj_M_bc : Disjoint (M_third_fn m') D1_bc :=
        Finset.disjoint_left.mpr fun _ huM hu_bc => Finset.disjoint_left.mp hB7b
          (Finset.mem_inter.mp (Finset.mem_filter.mp hu_bc).1).2
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp huM).2.1).1
      have hDisj_M_be : Disjoint (M_third_fn m') D1_be :=
        Finset.disjoint_left.mpr fun _ huM hu_be => Finset.disjoint_left.mp hB7c
          (Finset.mem_inter.mp (Finset.mem_filter.mp hu_be).1).2
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp huM).2.1).1
      have hDisj_bc_be : Disjoint D1_bc D1_be :=
        Finset.disjoint_left.mpr fun _ hu_bc hu_be => Finset.disjoint_left.mp hB7a
          (Finset.mem_inter.mp (Finset.mem_filter.mp hu_bc).1).2
          (Finset.mem_inter.mp (Finset.mem_filter.mp hu_be).1).2

      have hCard_D1c : D1_c.card = (M_third_fn m').card + D1_bc.card := by
        rw [hD1c_eq, Finset.card_union_of_disjoint hDisj_M_bc]
      have hCard_D1e : D1_e.card = (M_third_fn m').card + D1_be.card := by
        rw [hD1e_eq, Finset.card_union_of_disjoint hDisj_M_be]
      have hCard_D1glob : D1_glob.card = D1_bc.card + D1_be.card := by
        rw [hD1glob_eq, Finset.card_union_of_disjoint hDisj_bc_be]

      have hEven_c : Even D1_c.card :=
        hParity K_bis.n E_c (hSub_Ec.nodup hNodup_Eglob)
          (fun s hs => hCard2_Eglob s (hSub_Ec.subset hs)) hDeg12_Ec
      have hEven_e : Even D1_e.card :=
        hParity K_bis.n E_e (hSub_Ee.nodup hNodup_Eglob)
          (fun s hs => hCard2_Eglob s (hSub_Ee.subset hs)) hDeg12_Ee
      obtain ⟨hM_ge1, hM_le2, hM_eq1_on_bdry⟩ := hCard_mv_A m' hm'

      have hCardsExact : D1_c.card = 2 ∧ D1_e.card = 2 ∧
          ((¬ ∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e) → (M_third_fn m').card = 2) ∧
          ((∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e) → D1_bc.card = 1) := by
        rcases hEven_c with ⟨rc, hrc⟩
        rcases hEven_e with ⟨re, hre⟩
        by_cases hb : ∃ e ∈ surf2BdryEdges K_bis.n lkBis, m' ∈ e
        · have hM1 : (M_third_fn m').card = 1 := hM_eq1_on_bdry hb
          have hG2 : D1_glob.card = 2 := (hBdry_glob hb).1
          refine ⟨by omega, by omega, fun hnb => absurd hb hnb, by omega⟩
        · have hG0 : D1_glob.card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu; have h2 := hInt_glob hb u hu; dsimp only [E_glob]; omega
          refine ⟨by omega, by omega, fun _ => by omega, fun hb' => absurd hb' hb⟩

      have hConn_Ec : IsSimpleGraphConn V_c E_c :=
        hSubConn K_bis.n E_glob E_c hNodup_Eglob hCard2_Eglob hSub_Ec
          hConn_glob hDegGlobLe2 hDeg12_Ec hCardsExact.1
      have hConn_Ee : IsSimpleGraphConn V_e E_e :=
        hSubConn K_bis.n E_glob E_e hNodup_Eglob hCard2_Eglob hSub_Ee
          hConn_glob hDegGlobLe2 hDeg12_Ee hCardsExact.2.1
      exact ⟨⟨hConn_Ec, hCardsExact.1, hDeg12_Ec⟩,
             ⟨hConn_Ee, hCardsExact.2.1, hDeg12_Ee⟩,
             hCardsExact.2.2.1, hCardsExact.2.2.2⟩

    let ori_col := T_mv_col.map (fun τ => cut2epmTetLinkOri τ mv)
    let ori_ext := T_mv_ext.map (fun τ => cut2epmTetLinkOri τ mv)

    have hMapOri_col : ori_col.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin K_bis.n))) = lkCol := by
      dsimp only [ori_col, lkCol]; rw [List.map_map]
      refine List.map_congr_left fun τ hτ_flt => ?_
      exact hTetLinkOriFinset τ mv (hB1.2.2.1 τ (List.mem_filter.mp hτ_flt).1)
        (of_decide_eq_true (List.mem_filter.mp hτ_flt).2).1

    have hMapOri_ext : ori_ext.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin K_bis.n))) = lkExt := by
      dsimp only [ori_ext, lkExt]; rw [List.map_map]
      refine List.map_congr_left fun τ hτ_flt => ?_
      exact hTetLinkOriFinset τ mv (hB1.2.2.1 τ (hText_sub.subset (List.mem_filter.mp hτ_flt).1))
        (of_decide_eq_true (List.mem_filter.mp hτ_flt).2)

    have hB11_j := (hB11 j).2.2.2.2; dsimp only at hB11_j; rw [hmv_eq_mid] at hB11_j
    obtain ⟨hlkCol_ne, hlkExt_ne, hConn_lkCol, hConn_lkExt⟩ := hB11_j

    obtain ⟨_, _, hFlid₀_bdry_col, hFlid₀_bdry_ext⟩ := hLidFaceMult1 F_lid₀ hFlid₀_3 hFlid₀_sub
      hmv_Flid₀ (by rcases hExσ_Flid₀ with ⟨σ₀, hσ₀_ext, hSub⟩; exact ⟨σ₀, hText_sub.subset hσ₀_ext, hSub⟩)

    have hPatch_col : IsCut2EPMSurf2OpenOrientPatch K_bis.n ori_col := by
      dsimp only [IsCut2EPMSurf2OpenOrientPatch]; rw [hMapOri_col]
      refine ⟨hlkCol_ne, hNodup_lkCol,
        fun f hf => hCard3_lkBis f (hSub_lkCol.subset hf), ?_, hEdgeMult_col, ?_,
        hConn_lkCol, ⟨F_lid₀ \ {mv}, hFlid₀_bdry_col⟩⟩
      · intro q₁ hq₁ q₂ hq₂ hq_ne u w ⟨hd₁, hd₂⟩
        rcases List.mem_map.mp hq₁ with ⟨τ₁, hτ₁_flt, rfl⟩
        rcases List.mem_map.mp hq₂ with ⟨τ₂, hτ₂_flt, rfl⟩
        have hτ_ne : τ₁ ≠ τ₂ := fun hEq => hq_ne (congrArg (fun τ => cut2epmTetLinkOri τ mv) hEq)
        exact hB1.2.2.2.2.2.1 τ₁ (List.mem_filter.mp hτ₁_flt).1
          τ₂ (List.mem_filter.mp hτ₂_flt).1 hτ_ne mv w u
          ⟨hTetLinkOriRev τ₁ mv u w (of_decide_eq_true (List.mem_filter.mp hτ₁_flt).2).1 hd₁,
           hTetLinkOriRev τ₂ mv u w (of_decide_eq_true (List.mem_filter.mp hτ₂_flt).2).1 hd₂⟩
      · intro x hx_col
        rcases (Finset.mem_filter.mp hx_col).2 with ⟨f_x, hf_x, hxf_x⟩
        have hx_bis : x ∈ surf2Verts K_bis.n lkBis :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, f_x, hSub_lkCol.subset hf_x, hxf_x⟩
        rcases Finset.mem_union.mp ((hColTriProps f_x hf_x).1 hxf_x) with hx_C2 | hx_L
        · have hFltExtNil : lkExt.filter (fun f => decide (x ∈ f)) = [] := by
            rw [List.filter_eq_nil_iff]; intro f hf; rw [decide_eq_true_iff]; intro hxf
            rcases Finset.mem_union.mp ((hExtTriProps f hf).1 hxf) with hO | hL
            · exact Finset.disjoint_left.mp hB7a hx_C2 hO
            · exact Finset.disjoint_left.mp hB7b hx_C2 (Finset.mem_sdiff.mp hL).1
          have hFltColEq : lkCol.filter (fun f => decide (x ∈ f)) =
              lkBis.filter (fun f => decide (x ∈ f)) := by
            dsimp only [lkCol, lkBis, T_mv_col, T_mv_bis]
            rw [List.filter_map, List.filter_map, List.filter_filter, List.filter_filter]; congr 1
            refine List.filter_congr fun τ _ => ?_
            rw [Bool.eq_iff_iff]; simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun ⟨hx_s, hmv_τ, _⟩ => ⟨hx_s, hmv_τ⟩,
              fun ⟨hx_s, hmv_τ⟩ =>
                ⟨hx_s, hmv_τ, ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx_s).1, hx_C2⟩⟩⟩⟩
          have hBdryX_iff : (∃ e ∈ surf2BdryEdges K_bis.n lkCol, x ∈ e) ↔
              (∃ e ∈ surf2BdryEdges K_bis.n lkBis, x ∈ e) := by
            have hMultEqOnX : ∀ e : Finset (Fin K_bis.n), x ∈ e →
                (lkCol.filter (fun f => decide (e ⊆ f))).length =
                (lkBis.filter (fun f => decide (e ⊆ f))).length := by
              intro e hxe
              have h0 : (lkExt.filter (fun f => decide (e ⊆ f))).length = 0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro f hf
                rw [decide_eq_true_iff]; intro hef
                have hIn : f ∈ lkExt.filter (fun f => decide (x ∈ f)) :=
                  List.mem_filter.mpr ⟨hf, decide_eq_true (hef hxe)⟩
                rw [hFltExtNil] at hIn; exact List.not_mem_nil hIn
              have hS := hMultSum e; omega
            constructor
            · rintro ⟨e, he, hxe⟩
              rcases Finset.mem_filter.mp he with ⟨he_edge, hlen1⟩
              rcases (Finset.mem_filter.mp he_edge).2 with ⟨he2, f, hf, hef⟩
              refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ e, he2, f, hSub_lkCol.subset hf, hef⟩, ?_⟩, hxe⟩
              rw [← hMultEqOnX e hxe]; exact hlen1
            · rintro ⟨e, he, hxe⟩
              rcases Finset.mem_filter.mp he with ⟨he_edge, hlen1⟩
              have he2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
              have hc1 : (lkCol.filter (fun f => decide (e ⊆ f))).length = 1 := by
                rw [hMultEqOnX e hxe]; exact hlen1
              have hne : lkCol.filter (fun f => decide (e ⊆ f)) ≠ [] := by
                intro hnil; rw [hnil] at hc1; simp at hc1
              rcases List.exists_mem_of_ne_nil _ hne with ⟨f, hf⟩
              exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ e, he2, f, (List.mem_filter.mp hf).1,
                 of_decide_eq_true (List.mem_filter.mp hf).2⟩, hc1⟩, hxe⟩
          rw [hFltColEq]
          obtain ⟨hC, hB, hI⟩ := hVertLk_lkBis x hx_bis
          exact ⟨hC, fun hb => hB (hBdryX_iff.mp hb), fun hnb => hI (mt hBdryX_iff.mpr hnb)⟩
        · have hx_Gamma : x ∈ Γ_mv := Finset.mem_inter.mpr ⟨hx_bis, (Finset.mem_sdiff.mp hx_L).1⟩
          obtain ⟨hColLk, _, _, _⟩ := hGammaVertLink x hx_Gamma
          exact ⟨hColLk.1, fun _ => ⟨hColLk.2.1, hColLk.2.2⟩,
            fun hnb => absurd (hGammaInBothBdry x hx_Gamma).2.2.2.1 hnb⟩

    have hPatch_ext : IsCut2EPMSurf2OpenOrientPatch K_bis.n ori_ext := by
      dsimp only [IsCut2EPMSurf2OpenOrientPatch]; rw [hMapOri_ext]
      refine ⟨hlkExt_ne, hNodup_lkExt,
        fun f hf => hCard3_lkBis f (hSub_lkExt.subset hf), ?_, hEdgeMult_ext, ?_,
        hConn_lkExt, ⟨F_lid₀ \ {mv}, hFlid₀_bdry_ext⟩⟩
      · intro q₁ hq₁ q₂ hq₂ hq_ne u w ⟨hd₁, hd₂⟩
        rcases List.mem_map.mp hq₁ with ⟨τ₁, hτ₁_flt, rfl⟩
        rcases List.mem_map.mp hq₂ with ⟨τ₂, hτ₂_flt, rfl⟩
        have hτ_ne : τ₁ ≠ τ₂ := fun hEq => hq_ne (congrArg (fun τ => cut2epmTetLinkOri τ mv) hEq)
        exact hB1.2.2.2.2.2.1 τ₁ (hText_sub.subset (List.mem_filter.mp hτ₁_flt).1)
          τ₂ (hText_sub.subset (List.mem_filter.mp hτ₂_flt).1) hτ_ne mv w u
          ⟨hTetLinkOriRev τ₁ mv u w (of_decide_eq_true (List.mem_filter.mp hτ₁_flt).2) hd₁,
           hTetLinkOriRev τ₂ mv u w (of_decide_eq_true (List.mem_filter.mp hτ₂_flt).2) hd₂⟩
      · intro x hx_ext
        rcases (Finset.mem_filter.mp hx_ext).2 with ⟨f_x, hf_x, hxf_x⟩
        have hx_bis : x ∈ surf2Verts K_bis.n lkBis :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, f_x, hSub_lkExt.subset hf_x, hxf_x⟩
        rcases Finset.mem_union.mp ((hExtTriProps f_x hf_x).1 hxf_x) with hx_Off | hx_L
        · have hFltColNil : lkCol.filter (fun f => decide (x ∈ f)) = [] := by
            rw [List.filter_eq_nil_iff]; intro f hf; rw [decide_eq_true_iff]; intro hxf
            rcases Finset.mem_union.mp ((hColTriProps f hf).1 hxf) with hC | hL
            · exact Finset.disjoint_left.mp hB7a hC hx_Off
            · exact Finset.disjoint_left.mp hB7c hx_Off (Finset.mem_sdiff.mp hL).1
          have hFltExtEq : lkExt.filter (fun f => decide (x ∈ f)) =
              lkBis.filter (fun f => decide (x ∈ f)) := by
            dsimp only [lkExt, lkBis, T_mv_ext, T_mv_bis]; unfold cut2epmExtTetsRaw
            rw [List.filter_map, List.filter_map, List.filter_filter, List.filter_filter,
              List.filter_filter]; congr 1
            refine List.filter_congr fun τ hτ => ?_
            rw [Bool.eq_iff_iff]; simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨⟨hx_s, hmv_τ⟩, _⟩; exact ⟨hx_s, hmv_τ⟩
            · rintro ⟨hx_s, hmv_τ⟩; refine ⟨⟨hx_s, hmv_τ⟩, ?_⟩
              rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
              exact hB9 τ hτ ⟨Finset.nonempty_iff_ne_empty.mpr hne,
                ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx_s).1, hx_Off⟩⟩⟩
          have hBdryX_iff : (∃ e ∈ surf2BdryEdges K_bis.n lkExt, x ∈ e) ↔
              (∃ e ∈ surf2BdryEdges K_bis.n lkBis, x ∈ e) := by
            have hMultEqOnX : ∀ e : Finset (Fin K_bis.n), x ∈ e →
                (lkExt.filter (fun f => decide (e ⊆ f))).length =
                (lkBis.filter (fun f => decide (e ⊆ f))).length := by
              intro e hxe
              have h0 : (lkCol.filter (fun f => decide (e ⊆ f))).length = 0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro f hf
                rw [decide_eq_true_iff]; intro hef
                have hIn : f ∈ lkCol.filter (fun f => decide (x ∈ f)) :=
                  List.mem_filter.mpr ⟨hf, decide_eq_true (hef hxe)⟩
                rw [hFltColNil] at hIn; exact List.not_mem_nil hIn
              have hS := hMultSum e; omega
            constructor
            · rintro ⟨e, he, hxe⟩
              rcases Finset.mem_filter.mp he with ⟨he_edge, hlen1⟩
              rcases (Finset.mem_filter.mp he_edge).2 with ⟨he2, f, hf, hef⟩
              refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ e, he2, f, hSub_lkExt.subset hf, hef⟩, ?_⟩, hxe⟩
              rw [← hMultEqOnX e hxe]; exact hlen1
            · rintro ⟨e, he, hxe⟩
              rcases Finset.mem_filter.mp he with ⟨he_edge, hlen1⟩
              have he2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
              have he1 : (lkExt.filter (fun f => decide (e ⊆ f))).length = 1 := by
                rw [hMultEqOnX e hxe]; exact hlen1
              have hne : lkExt.filter (fun f => decide (e ⊆ f)) ≠ [] := by
                intro hnil; rw [hnil] at he1; simp at he1
              rcases List.exists_mem_of_ne_nil _ hne with ⟨f, hf⟩
              exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ e, he2, f, (List.mem_filter.mp hf).1,
                 of_decide_eq_true (List.mem_filter.mp hf).2⟩, he1⟩, hxe⟩
          rw [hFltExtEq]
          obtain ⟨hC, hB, hI⟩ := hVertLk_lkBis x hx_bis
          exact ⟨hC, fun hb => hB (hBdryX_iff.mp hb), fun hnb => hI (mt hBdryX_iff.mpr hnb)⟩
        · have hx_Gamma : x ∈ Γ_mv := Finset.mem_inter.mpr ⟨hx_bis, (Finset.mem_sdiff.mp hx_L).1⟩
          obtain ⟨_, hExtLk, _, _⟩ := hGammaVertLink x hx_Gamma
          exact ⟨hExtLk.1, fun _ => ⟨hExtLk.2.1, hExtLk.2.2⟩,
            fun hnb => absurd (hGammaInBothBdry x hx_Gamma).2.2.2.2 hnb⟩

    have hVertUnion : surf2Verts K_bis.n lkCol ∪ surf2Verts K_bis.n lkExt =
        surf2Verts K_bis.n lkBis := by
      ext x
      simp only [surf2Verts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨f, hf, hxf⟩ | ⟨f, hf, hxf⟩)
        · exact ⟨f, hSub_lkCol.subset hf, hxf⟩
        · exact ⟨f, hSub_lkExt.subset hf, hxf⟩
      · rintro ⟨f, hf, hxf⟩
        rcases List.mem_append.mp (hPerm_lk.mem_iff.mpr hf) with h1 | h2
        · exact Or.inl ⟨f, h1, hxf⟩
        · exact Or.inr ⟨f, h2, hxf⟩

    have hVertInter : surf2Verts K_bis.n lkCol ∩ surf2Verts K_bis.n lkExt = Γ_mv := by
      ext x; simp only [Γ_mv, Finset.mem_inter]
      constructor
      · rintro ⟨hx_col, hx_ext⟩
        rcases (Finset.mem_filter.mp hx_col).2 with ⟨f₁, hf₁, hxf₁⟩
        rcases (Finset.mem_filter.mp hx_ext).2 with ⟨f₂, hf₂, hxf₂⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, f₁, hSub_lkCol.subset hf₁, hxf₁⟩, ?_⟩
        rcases Finset.mem_union.mp ((hColTriProps f₁ hf₁).1 hxf₁) with hxC | hxL
        · rcases Finset.mem_union.mp ((hExtTriProps f₂ hf₂).1 hxf₂) with hxO | hxL
          · exact absurd hxO (Finset.disjoint_left.mp hB7a hxC)
          · exact (Finset.mem_sdiff.mp hxL).1
        · exact (Finset.mem_sdiff.mp hxL).1
      · intro hx_G
        have hx_G' : x ∈ Γ_mv := Finset.mem_inter.mpr hx_G
        exact ⟨(hGammaInBothBdry x hx_G').2.1, (hGammaInBothBdry x hx_G').2.2.1⟩

    let E_cut := (surf2Edges K_bis.n lkBis).filter (fun e => e ⊆ V_lid)
    have hEdgeUnion : surf2Edges K_bis.n lkCol ∪ surf2Edges K_bis.n lkExt =
        surf2Edges K_bis.n lkBis := by
      ext e
      simp only [surf2Edges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨he2, f, hf, hef⟩ | ⟨he2, f, hf, hef⟩)
        · exact ⟨he2, f, hSub_lkCol.subset hf, hef⟩
        · exact ⟨he2, f, hSub_lkExt.subset hf, hef⟩
      · rintro ⟨he2, f, hf, hef⟩
        rcases List.mem_append.mp (hPerm_lk.mem_iff.mpr hf) with h1 | h2
        · exact Or.inl ⟨he2, f, h1, hef⟩
        · exact Or.inr ⟨he2, f, h2, hef⟩

    have hEdgeInter : surf2Edges K_bis.n lkCol ∩ surf2Edges K_bis.n lkExt = E_cut := by
      ext e; simp only [E_cut, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨he_col, he_ext⟩
        rcases (Finset.mem_filter.mp he_col).2 with ⟨he2, f₁, hf₁, hef₁⟩
        rcases (Finset.mem_filter.mp he_ext).2 with ⟨_, f₂, hf₂, hef₂⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, f₁, hSub_lkCol.subset hf₁, hef₁⟩, ?_⟩
        intro x hxe
        rcases Finset.mem_union.mp ((hColTriProps f₁ hf₁).1 (hef₁ hxe)) with hxC | hxL
        · rcases Finset.mem_union.mp ((hExtTriProps f₂ hf₂).1 (hef₂ hxe)) with hxO | hxL
          · exact absurd hxO (Finset.disjoint_left.mp hB7a hxC)
          · exact (Finset.mem_sdiff.mp hxL).1
        · exact (Finset.mem_sdiff.mp hxL).1
      · rintro ⟨he_bis, he_lid⟩
        rcases (Finset.mem_filter.mp he_bis).2 with ⟨he2, f, hf, hef⟩
        rcases List.mem_map.mp hf with ⟨τ, hτ_flt, rfl⟩
        have hτ : τ ∈ K_bis.tets := (List.mem_filter.mp hτ_flt).1
        have hmv_τ : mv ∈ zhTetFinset τ := of_decide_eq_true (List.mem_filter.mp hτ_flt).2
        have hmv_not_e : mv ∉ e := fun hmve =>
          Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (hef hmve)).2 rfl
        let F_lid := insert mv e
        have hFlid3 : F_lid.card = 3 := by rw [Finset.card_insert_of_notMem hmv_not_e, he2]
        have hFlid_sub : F_lid ⊆ V_lid := fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hxe; exact hmv_lid; exact he_lid hxe
        have hFlid_τ : F_lid ⊆ zhTetFinset τ := fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hxe
          · exact hmv_τ
          · exact (Finset.mem_sdiff.mp (hef hxe)).1
        obtain ⟨_, _, he_col, he_ext⟩ := hLidFaceMult1 F_lid hFlid3 hFlid_sub
          (Finset.mem_insert_self mv e) ⟨τ, hτ, hFlid_τ⟩
        have hSdiffEq : F_lid \ {mv} = e := by
          dsimp only [F_lid]; rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hmv_not_e]
        rw [hSdiffEq] at he_col he_ext
        exact ⟨Finset.mem_of_mem_filter e he_col, Finset.mem_of_mem_filter e he_ext⟩

    have hLenSum : lkCol.length + lkExt.length = lkBis.length := by
      have hL := hPerm_lk.length_eq; rw [List.length_append] at hL; exact hL

    have hEcutDoubleCount : 2 * E_cut.card = ∑ m' ∈ Γ_mv, (M_third_fn m').card := by
      have hEcutOnM : ∀ m' ∈ Γ_mv, (E_cut.filter (fun e => m' ∈ e)).card = (M_third_fn m').card := by
        intro m' hm'
        have hm'_ne_mv : m' ≠ mv := (hGammaInBothBdry m' hm').1
        have hm'_lid : m' ∈ V_lid := (Finset.mem_inter.mp hm').2
        have hImgEq : E_cut.filter (fun e => m' ∈ e) =
            (M_third_fn m').image (fun m'' => ({m', m''} : Finset (Fin K_bis.n))) := by
          ext e
          simp only [E_cut, M_third_fn, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨he_bis, he_lid⟩, hm'_e⟩
            rcases (Finset.mem_filter.mp he_bis).2 with ⟨he2, f, hf, hef⟩
            rcases List.mem_map.mp hf with ⟨τ, hτ_flt, rfl⟩
            have hτ : τ ∈ K_bis.tets := (List.mem_filter.mp hτ_flt).1
            have hmv_τ : mv ∈ zhTetFinset τ := of_decide_eq_true (List.mem_filter.mp hτ_flt).2
            have h1 : (e.erase m').card = 1 := by rw [Finset.card_erase_of_mem hm'_e]; omega
            rcases Finset.card_eq_one.mp h1 with ⟨m'', hm''_eq⟩
            have hm''_er : m'' ∈ e.erase m' := hm''_eq ▸ Finset.mem_singleton_self m''
            have hm''_ne_m' : m'' ≠ m' := (Finset.mem_erase.mp hm''_er).1
            have hm''_e : m'' ∈ e := (Finset.mem_erase.mp hm''_er).2
            have hm''_ne_mv : m'' ≠ mv :=
              Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (hef hm''_e)).2
            have he_pair : ({m', m''} : Finset (Fin K_bis.n)) = e := by
              rw [← hm''_eq, Finset.insert_erase hm'_e]
            refine ⟨m'', ⟨Finset.mem_sdiff.mpr ⟨he_lid hm''_e, by simp [hm''_ne_mv, hm''_ne_m']⟩,
              τ, hτ, ?_⟩, he_pair⟩
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact hmv_τ
            · exact (Finset.mem_sdiff.mp (hef hm'_e)).1
            · exact (Finset.mem_sdiff.mp (hef hm''_e)).1
          · rintro ⟨m'', ⟨hm''_sdiff, τ, hτ, hSub3⟩, rfl⟩
            rcases Finset.mem_sdiff.mp hm''_sdiff with ⟨hm''_lid, hm''_not⟩
            have hm''_ne_mv : m'' ≠ mv := fun h => hm''_not (by simp [h])
            have hm''_ne_m' : m'' ≠ m' := fun h => hm''_not (by simp [h])
            have hf_bis : zhTetFinset τ \ {mv} ∈ lkBis :=
              List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨hτ, decide_eq_true (hSub3 (by simp))⟩, rfl⟩
            have hPairSub : ({m', m''} : Finset (Fin K_bis.n)) ⊆ zhTetFinset τ \ {mv} := fun y hy => by
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact Finset.mem_sdiff.mpr ⟨hSub3 (by simp), Finset.notMem_singleton.mpr hm'_ne_mv⟩
              · rw [Finset.mem_singleton.mp hy']
                exact Finset.mem_sdiff.mpr ⟨hSub3 (by simp), Finset.notMem_singleton.mpr hm''_ne_mv⟩
            have hPairLid : ({m', m''} : Finset (Fin K_bis.n)) ⊆ V_lid := fun y hy => by
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hm'_lid
              · exact Finset.mem_singleton.mp hy' ▸ hm''_lid
            exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.card_pair hm''_ne_m'.symm, zhTetFinset τ \ {mv}, hf_bis, hPairSub⟩,
              hPairLid⟩, by simp⟩
        have hInj : Set.InjOn (fun m'' : Fin K_bis.n => ({m', m''} : Finset (Fin K_bis.n)))
            (M_third_fn m') := by
          intro u₁ hu₁ u₂ _ hEq; dsimp only at hEq
          have hu₁_ne : u₁ ≠ m' := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₁).2.1).2 (by simp [h])
          have hIn : u₁ ∈ ({m', u₂} : Finset (Fin K_bis.n)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp hIn with rfl | h2
          · exact absurd rfl hu₁_ne
          · exact Finset.mem_singleton.mp h2
        rw [hImgEq, Finset.card_image_of_injOn hInj]
      have hLHS : ∑ e ∈ E_cut, (Γ_mv.filter (fun m' => m' ∈ e)).card = 2 * E_cut.card := by
        calc ∑ e ∈ E_cut, (Γ_mv.filter (fun m' => m' ∈ e)).card
            = ∑ _e ∈ E_cut, 2 := by
              refine Finset.sum_congr rfl fun e he => ?_
              rcases Finset.mem_filter.mp he with ⟨he_bis, he_lid⟩
              rcases (Finset.mem_filter.mp he_bis).2 with ⟨he2, f, hf, hef⟩
              have hFltEq : Γ_mv.filter (fun m' => m' ∈ e) = e := by
                ext x; simp only [Γ_mv, Finset.mem_filter, Finset.mem_inter]
                exact ⟨fun h => h.2, fun hxe =>
                  ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hef hxe⟩, he_lid hxe⟩, hxe⟩⟩
              rw [hFltEq]; exact he2
          _ = E_cut.card * 2 := by simp
          _ = 2 * E_cut.card := Nat.mul_comm _ _
      have hSwap : (∑ e ∈ E_cut, (Γ_mv.filter (fun m' => m' ∈ e)).card) =
          ∑ m' ∈ Γ_mv, (E_cut.filter (fun e => m' ∈ e)).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      have hRHS : ∑ m' ∈ Γ_mv, (E_cut.filter (fun e => m' ∈ e)).card =
          ∑ m' ∈ Γ_mv, (M_third_fn m').card :=
        Finset.sum_congr rfl fun m' hm' => hEcutOnM m' hm'
      omega

    have hEulerSum2 :
        (((surf2Verts K_bis.n lkCol).card : ℤ) - ((surf2Edges K_bis.n lkCol).card : ℤ) +
          (lkCol.length : ℤ)) +
        (((surf2Verts K_bis.n lkExt).card : ℤ) - ((surf2Edges K_bis.n lkExt).card : ℤ) +
          (lkExt.length : ℤ)) = 2 := by
      have hV_ie := Finset.card_union_add_card_inter
        (surf2Verts K_bis.n lkCol) (surf2Verts K_bis.n lkExt)
      rw [hVertUnion, hVertInter] at hV_ie
      have hE_ie := Finset.card_union_add_card_inter
        (surf2Edges K_bis.n lkCol) (surf2Edges K_bis.n lkExt)
      rw [hEdgeUnion, hEdgeInter] at hE_ie
      by_cases hmv_bdry : ∃ F : Finset (Fin K_bis.n), K_bis.isBdryFace F ∧ mv ∈ F
      · have hDisk_bis : IsCombDisk2 K_bis.n lkBis := ((hB1.2.2.2.2.2.2 mv).2 hmv_bdry).1
        have hChi_bis : ((surf2Verts K_bis.n lkBis).card : ℤ) -
            ((surf2Edges K_bis.n lkBis).card : ℤ) + (lkBis.length : ℤ) = 1 :=
          hDisk_bis.2.2.2.2.2.2.2.2
        let E_bdry := surf2BdryEdges K_bis.n lkBis
        let Γ_bdry := Finset.univ.filter (fun m' : Fin K_bis.n =>
          m' ∈ V_lid ∧ ∃ e ∈ E_bdry, m' ∈ e)
        have hGammaBounds : 1 ≤ Γ_bdry.card ∧ Γ_bdry.card ≤ 2 := by
          have h2 := hCard_j.2; rw [hmv_eq_mid] at h2; exact h2 hmv_bdry
        let E_bdry_col := E_bdry.filter (fun e => (e ∩ C'₂_bis).Nonempty)
        let V_bcol2 := C'₂_bis.filter (fun u => ∃ e ∈ E_bdry_col, u ∈ e)
        have hEbcol_sub : ∀ e ∈ E_bdry_col, e ⊆ Γ_bdry ∪ V_bcol2 := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨he_bdry, u₀, hu₀⟩
          rcases Finset.mem_inter.mp hu₀ with ⟨hu₀_e, hu₀_C2⟩
          rcases (Finset.mem_filter.mp (Finset.mem_of_mem_filter e he_bdry)).2.2 with ⟨f, hf, hef⟩
          rcases List.mem_map.mp hf with ⟨τ, hτ_flt, rfl⟩
          have hτ : τ ∈ K_bis.tets := (List.mem_filter.mp hτ_flt).1
          intro x hxe
          have hx_univ : x ∈ C'₂_bis ∪ V_off ∪ V_lid := by rw [hB7d]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hx_univ with hxCO | hxL
          · rcases Finset.mem_union.mp hxCO with hxC | hxO
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxC, e, he, hxe⟩)
            · exfalso; exact hB9 τ hτ
                ⟨⟨u₀, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (hef hu₀_e)).1, hu₀_C2⟩⟩,
                 ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (hef hxe)).1, hxO⟩⟩⟩
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxL, e, he_bdry, hxe⟩)
        have hDeg_Vbcol2 : ∀ u ∈ V_bcol2, (E_bdry_col.filter (fun e => u ∈ e)).card = 2 := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huC, e₀, he₀, hue₀⟩
          have hFltEq : E_bdry_col.filter (fun e => u ∈ e) = E_bdry.filter (fun e => u ∈ e) := by
            ext e; simp only [E_bdry_col, Finset.mem_filter]
            exact ⟨fun ⟨⟨he, _⟩, hue⟩ => ⟨he, hue⟩,
              fun ⟨he, hue⟩ => ⟨⟨he, ⟨u, Finset.mem_inter.mpr ⟨hue, huC⟩⟩⟩, hue⟩⟩
          rw [hFltEq]
          exact hBdryDeg2 K_bis.n lkBis u hDisk_bis ⟨e₀, (Finset.mem_filter.mp he₀).1, hue₀⟩
        have hGammaSubGmv : Γ_bdry ⊆ Γ_mv := by
          intro m' hm'
          rcases (Finset.mem_filter.mp hm').2 with ⟨hm'_lid, e, he, hm'_e⟩
          rcases (Finset.mem_filter.mp (Finset.mem_of_mem_filter e he)).2.2 with ⟨f, hf, hef⟩
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ m', f, hf, hef hm'_e⟩, hm'_lid⟩
        have hDeg_Gbdry : ∀ m' ∈ Γ_bdry, (E_bdry_col.filter (fun e => m' ∈ e)).card = 1 := by
          intro m' hm'
          have hm'_Gmv : m' ∈ Γ_mv := hGammaSubGmv hm'
          have hm'_lid : m' ∈ V_lid := (Finset.mem_inter.mp hm'_Gmv).2
          rcases (Finset.mem_filter.mp hm').2 with ⟨_, e₀, he₀, hm'_e₀⟩
          have hkbc1 := (hGammaVertLink m' hm'_Gmv).2.2.2 ⟨e₀, he₀, hm'_e₀⟩
          let E_glob_m := (lkBis.filter (fun f => decide (m' ∈ f))).map (fun f => f \ {m'})
          let V_glob_m := Finset.univ.filter (fun u => ∃ s ∈ E_glob_m, u ∈ s)
          let D1_bc_m := (V_glob_m ∩ C'₂_bis).filter
            (fun u => (E_glob_m.filter (fun s => decide (u ∈ s))).length = 1)
          change D1_bc_m.card = 1 at hkbc1
          have hMultPairM : ∀ u : Fin K_bis.n, u ≠ m' →
              (E_glob_m.filter (fun s => decide (u ∈ s))).length =
              (lkBis.filter (fun f => decide (({m', u} : Finset (Fin K_bis.n)) ⊆ f))).length := by
            intro u hum; dsimp only [E_glob_m]
            rw [List.filter_map, List.length_map, List.filter_filter]; congr 1
            refine List.filter_congr fun f _ => ?_
            rw [Bool.eq_iff_iff]; simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun ⟨hu_s, hm'_f⟩ y hy => by
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact hm'_f
                · rw [Finset.mem_singleton.mp hy']; exact (Finset.mem_sdiff.mp hu_s).1,
              fun hSub => ⟨Finset.mem_sdiff.mpr ⟨hSub (by simp), Finset.notMem_singleton.mpr hum⟩,
                hSub (by simp)⟩⟩
          have hImgEq : E_bdry_col.filter (fun e => m' ∈ e) =
              D1_bc_m.image (fun u => ({m', u} : Finset (Fin K_bis.n))) := by
            ext e
            simp only [E_bdry_col, D1_bc_m, V_glob_m, Finset.mem_filter, Finset.mem_image,
              Finset.mem_inter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨he_bdry, u₀, hu₀⟩, hm'_e⟩
              rcases Finset.mem_inter.mp hu₀ with ⟨hu₀_e, hu₀_C2⟩
              have hu₀_ne_m' : u₀ ≠ m' := fun h => Finset.disjoint_left.mp hB7b hu₀_C2 (h ▸ hm'_lid)
              rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, hlen1⟩
              have he2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
              have he_pair : ({m', u₀} : Finset (Fin K_bis.n)) = e :=
                Finset.eq_of_subset_of_card_le
                  (fun y hy => by rcases Finset.mem_insert.mp hy with rfl | hy'; exact hm'_e; exact Finset.mem_singleton.mp hy' ▸ hu₀_e)
                  (by rw [he2, Finset.card_pair hu₀_ne_m'.symm])
              have hdeg1 : (E_glob_m.filter (fun s => decide (u₀ ∈ s))).length = 1 := by
                rw [hMultPairM u₀ hu₀_ne_m', he_pair]; exact hlen1
              have hExS : ∃ s ∈ E_glob_m, u₀ ∈ s := by
                have hne : E_glob_m.filter (fun s => decide (u₀ ∈ s)) ≠ [] := by
                  intro hnil; rw [hnil] at hdeg1; simp at hdeg1
                rcases List.exists_mem_of_ne_nil _ hne with ⟨s, hs⟩
                exact ⟨s, (List.mem_filter.mp hs).1, of_decide_eq_true (List.mem_filter.mp hs).2⟩
              exact ⟨u₀, ⟨⟨hExS, hu₀_C2⟩, hdeg1⟩, he_pair⟩
            · rintro ⟨u, ⟨⟨_, huC⟩, hdeg1⟩, rfl⟩
              have hum : u ≠ m' := fun h => Finset.disjoint_left.mp hB7b huC (h ▸ hm'_lid)
              have hlen1 : (lkBis.filter
                  (fun f => decide (({m', u} : Finset (Fin K_bis.n)) ⊆ f))).length = 1 := by
                rw [← hMultPairM u hum]; exact hdeg1
              have hne : lkBis.filter
                  (fun f => decide (({m', u} : Finset (Fin K_bis.n)) ⊆ f)) ≠ [] := by
                intro hnil; rw [hnil] at hlen1; simp at hlen1
              rcases List.exists_mem_of_ne_nil _ hne with ⟨f, hf⟩
              have he_edge : ({m', u} : Finset (Fin K_bis.n)) ∈ surf2Edges K_bis.n lkBis :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hum.symm,
                  f, (List.mem_filter.mp hf).1, of_decide_eq_true (List.mem_filter.mp hf).2⟩
              exact ⟨⟨Finset.mem_filter.mpr ⟨he_edge, hlen1⟩,
                ⟨u, Finset.mem_inter.mpr ⟨by simp, huC⟩⟩⟩, by simp⟩
          have hInj : Set.InjOn (fun u : Fin K_bis.n => ({m', u} : Finset (Fin K_bis.n))) D1_bc_m := by
            intro u₁ hu₁ u₂ _ hEq; dsimp only at hEq
            have hu₁C : u₁ ∈ C'₂_bis := (Finset.mem_inter.mp (Finset.mem_filter.mp hu₁).1).2
            have hu₁_ne : u₁ ≠ m' := fun h => Finset.disjoint_left.mp hB7b hu₁C (h ▸ hm'_lid)
            have hIn : u₁ ∈ ({m', u₂} : Finset (Fin K_bis.n)) := by rw [← hEq]; simp
            rcases Finset.mem_insert.mp hIn with rfl | h2
            · exact absurd rfl hu₁_ne
            · exact Finset.mem_singleton.mp h2
          rw [hImgEq, Finset.card_image_of_injOn hInj]; exact hkbc1
        have hDisj_G_V2 : Disjoint Γ_bdry V_bcol2 :=
          Finset.disjoint_left.mpr fun _ hxG hxV2 => Finset.disjoint_left.mp hB7b
            (Finset.mem_filter.mp hxV2).1 (Finset.mem_filter.mp hxG).2.1
        have hHandBcol : Γ_bdry.card + 2 * V_bcol2.card = 2 * E_bdry_col.card := by
          have hLHS : ∑ x ∈ Γ_bdry ∪ V_bcol2, (E_bdry_col.filter (fun e => x ∈ e)).card =
              Γ_bdry.card + 2 * V_bcol2.card := by
            rw [Finset.sum_union hDisj_G_V2]
            have h1 : ∑ x ∈ Γ_bdry, (E_bdry_col.filter (fun e => x ∈ e)).card = Γ_bdry.card := by
              calc ∑ x ∈ Γ_bdry, (E_bdry_col.filter (fun e => x ∈ e)).card
                  = ∑ _x ∈ Γ_bdry, 1 := Finset.sum_congr rfl fun x hx => hDeg_Gbdry x hx
                _ = Γ_bdry.card := by simp
            have h2 : ∑ x ∈ V_bcol2, (E_bdry_col.filter (fun e => x ∈ e)).card = 2 * V_bcol2.card := by
              calc ∑ x ∈ V_bcol2, (E_bdry_col.filter (fun e => x ∈ e)).card
                  = ∑ _x ∈ V_bcol2, 2 := Finset.sum_congr rfl fun x hx => hDeg_Vbcol2 x hx
                _ = V_bcol2.card * 2 := by simp
                _ = 2 * V_bcol2.card := Nat.mul_comm _ _
            rw [h1, h2]
          have hSwap : (∑ x ∈ Γ_bdry ∪ V_bcol2, (E_bdry_col.filter (fun e => x ∈ e)).card) =
              ∑ e ∈ E_bdry_col, ((Γ_bdry ∪ V_bcol2).filter (fun x => x ∈ e)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          have hRHS : ∑ e ∈ E_bdry_col, ((Γ_bdry ∪ V_bcol2).filter (fun x => x ∈ e)).card =
              2 * E_bdry_col.card := by
            calc ∑ e ∈ E_bdry_col, ((Γ_bdry ∪ V_bcol2).filter (fun x => x ∈ e)).card
                = ∑ _e ∈ E_bdry_col, 2 := by
                  refine Finset.sum_congr rfl fun e he => ?_
                  have hSub := hEbcol_sub e he
                  have hFlt : (Γ_bdry ∪ V_bcol2).filter (fun x => x ∈ e) = e := by
                    ext x; simp only [Finset.mem_filter]
                    exact ⟨fun h => h.2, fun hxe => ⟨hSub hxe, hxe⟩⟩
                  rw [hFlt]
                  exact (Finset.mem_filter.mp (Finset.mem_of_mem_filter e
                    (Finset.mem_filter.mp he).1)).2.1
              _ = E_bdry_col.card * 2 := by simp
              _ = 2 * E_bdry_col.card := Nat.mul_comm _ _
          omega
        have hGammaCard2 : Γ_bdry.card = 2 := by omega
        have hDisjSplit : Disjoint Γ_bdry (Γ_mv \ Γ_bdry) := Finset.disjoint_sdiff
        have hUnionSplit : Γ_bdry ∪ (Γ_mv \ Γ_bdry) = Γ_mv :=
          Finset.union_sdiff_of_subset hGammaSubGmv
        have hCardSplit : Γ_bdry.card + (Γ_mv \ Γ_bdry).card = Γ_mv.card := by
          have hU := Finset.card_union_of_disjoint hDisjSplit
          rw [hUnionSplit] at hU; exact hU.symm
        have hSumEval : ∑ m' ∈ Γ_mv, (M_third_fn m').card + 2 = 2 * Γ_mv.card := by
          have hLHS_split : ∑ m' ∈ Γ_mv, (M_third_fn m').card =
              (∑ m' ∈ Γ_bdry, (M_third_fn m').card) +
              ∑ m' ∈ Γ_mv \ Γ_bdry, (M_third_fn m').card := by
            rw [← Finset.sum_union hDisjSplit, hUnionSplit]
          have hS1 : ∑ m' ∈ Γ_bdry, (M_third_fn m').card = 2 := by
            calc ∑ m' ∈ Γ_bdry, (M_third_fn m').card
                = ∑ _m' ∈ Γ_bdry, 1 := Finset.sum_congr rfl fun m' hm' =>
                    (hCard_mv_A m' (hGammaSubGmv hm')).2.2 (Finset.mem_filter.mp hm').2.2
              _ = Γ_bdry.card := by simp
              _ = 2 := hGammaCard2
          have hS2 : ∑ m' ∈ Γ_mv \ Γ_bdry, (M_third_fn m').card = 2 * (Γ_mv \ Γ_bdry).card := by
            calc ∑ m' ∈ Γ_mv \ Γ_bdry, (M_third_fn m').card
                = ∑ _m' ∈ Γ_mv \ Γ_bdry, 2 := Finset.sum_congr rfl fun m' hm' => by
                    rcases Finset.mem_sdiff.mp hm' with ⟨hm'_G, hm'_not⟩
                    refine (hGammaVertLink m' hm'_G).2.2.1 fun hb => hm'_not
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ m', (Finset.mem_inter.mp hm'_G).2, hb⟩)
              _ = (Γ_mv \ Γ_bdry).card * 2 := by simp
              _ = 2 * (Γ_mv \ Γ_bdry).card := Nat.mul_comm _ _
          rw [hLHS_split, hS1, hS2]; omega
        have hCutRel : Γ_mv.card = E_cut.card + 1 := by omega
        have hV_z : ((surf2Verts K_bis.n lkCol).card : ℤ) +
            ((surf2Verts K_bis.n lkExt).card : ℤ) =
            ((surf2Verts K_bis.n lkBis).card : ℤ) + (Γ_mv.card : ℤ) := by exact_mod_cast hV_ie.symm
        have hE_z : ((surf2Edges K_bis.n lkCol).card : ℤ) +
            ((surf2Edges K_bis.n lkExt).card : ℤ) =
            ((surf2Edges K_bis.n lkBis).card : ℤ) + (E_cut.card : ℤ) := by exact_mod_cast hE_ie.symm
        have hL_z : (lkCol.length : ℤ) + (lkExt.length : ℤ) = (lkBis.length : ℤ) := by
          exact_mod_cast hLenSum
        have hCut_z : (Γ_mv.card : ℤ) = (E_cut.card : ℤ) + 1 := by exact_mod_cast hCutRel
        linarith
      · have hNo : ∀ F : Finset (Fin K_bis.n), K_bis.isBdryFace F → mv ∉ F :=
          fun F hF hm => hmv_bdry ⟨F, hF, hm⟩
        have hS_pack := (hB1.2.2.2.2.2.2 mv).1 hNo
        have hChi_bis : ((surf2Verts K_bis.n lkBis).card : ℤ) -
            ((surf2Edges K_bis.n lkBis).card : ℤ) + (lkBis.length : ℤ) = 2 := hS_pack.2.2
        have hNoBdryE : ∀ e : Finset (Fin K_bis.n), e ∉ surf2BdryEdges K_bis.n lkBis := by
          intro e he
          have h1 := (Finset.mem_filter.mp he).2
          have h2 := hS_pack.1.2.2.2.1 e (Finset.mem_of_mem_filter e he)
          dsimp only [lkBis, T_mv_bis, K_bis] at h1 h2; omega
        have hSumEval : ∑ m' ∈ Γ_mv, (M_third_fn m').card = 2 * Γ_mv.card := by
          calc ∑ m' ∈ Γ_mv, (M_third_fn m').card
              = ∑ _m' ∈ Γ_mv, 2 := Finset.sum_congr rfl fun m' hm' =>
                  (hGammaVertLink m' hm').2.2.1 (fun ⟨e, he, _⟩ => hNoBdryE e he)
            _ = Γ_mv.card * 2 := by simp
            _ = 2 * Γ_mv.card := Nat.mul_comm _ _
        have hCutRel : E_cut.card = Γ_mv.card := by omega
        have hV_z : ((surf2Verts K_bis.n lkCol).card : ℤ) +
            ((surf2Verts K_bis.n lkExt).card : ℤ) =
            ((surf2Verts K_bis.n lkBis).card : ℤ) + (Γ_mv.card : ℤ) := by exact_mod_cast hV_ie.symm
        have hE_z : ((surf2Edges K_bis.n lkCol).card : ℤ) +
            ((surf2Edges K_bis.n lkExt).card : ℤ) =
            ((surf2Edges K_bis.n lkBis).card : ℤ) + (E_cut.card : ℤ) := by exact_mod_cast hE_ie.symm
        have hL_z : (lkCol.length : ℤ) + (lkExt.length : ℤ) = (lkBis.length : ℤ) := by
          exact_mod_cast hLenSum
        have hCut_z : (E_cut.card : ℤ) = (Γ_mv.card : ℤ) := by exact_mod_cast hCutRel
        linarith

    have hDiskExt : IsCombDisk2 K_bis.n lkExt := by
      have hBoth := hDiskSplit K_bis.n ori_col ori_ext hPatch_col hPatch_ext
        (by rw [hMapOri_col, hMapOri_ext]; exact hEulerSum2)
      rw [hMapOri_ext] at hBoth; exact hBoth.2

    have hChordless : M₂.closedStar v ∩ M₂.bdryCarrier =
        {w : Fin M₂.n → ℝ | ∃ F : Finset (Fin M₂.n),
          M₂.isBdryFace F ∧ v ∈ F ∧ w ∈ zhSimplexCarrier M₂.n F} := by
      ext w; simp only [Set.mem_inter_iff]
      change (w ∈ M₂.closedStar v ∧ w ∈ M₂.bdryCarrier) ↔
        ∃ F : Finset (Fin M₂.n), M₂.isBdryFace F ∧ v ∈ F ∧ w ∈ zhSimplexCarrier M₂.n F
      constructor
      · rintro ⟨⟨t_m, ht_m, hv_tm, hw_tm⟩, ⟨F, hF_bdry, hw_F⟩⟩
        let z := cut2epmEmbedM K' C'₂ w
        rw [hM2_tets] at ht_m
        rcases List.mem_map.mp ht_m with ⟨⟨τ, hτ_ext⟩, _, rfl⟩
        have hmv_τ : mv ∈ zhTetFinset τ := by
          rw [← hFinsetLift ⟨τ, hτ_ext⟩]; exact Finset.mem_image_of_mem φ hv_tm
        have hz_τ : z ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ) := by
          rw [← hFinsetLift ⟨τ, hτ_ext⟩]; exact (hEmbedCarrier_φ w _).mp hw_tm
        have hz_Fbis : z ∈ zhSimplexCarrier K_bis.n (F.image φ) := (hEmbedCarrier_φ w F).mp hw_F
        let S_z := Finset.univ.filter (fun x : Fin K_bis.n => z x ≠ 0)
        have hSz_sub_τ : S_z ⊆ zhTetFinset τ := fun x hx => by
          by_contra hnx; exact (Finset.mem_filter.mp hx).2 (hz_τ.2.2 x hnx)
        have hSz_sub_Fbis : S_z ⊆ F.image φ := fun x hx => by
          by_contra hnx; exact (Finset.mem_filter.mp hx).2 (hz_Fbis.2.2 x hnx)
        by_cases hSz_lid : S_z ⊆ V_lid
        · obtain ⟨t_p, ht_p, ht_p_ne, hτ_sub⟩ := hLidTetParent τ
            (hText_sub.subset hτ_ext) ⟨mv, Finset.mem_inter.mpr ⟨hmv_τ, hmv_lid⟩⟩
          obtain ⟨F'_lid, hF'3, hF'_sub, hF'_inter, _, hF'_ext1⟩ :=
            (hB12 t_p ht_p ht_p_ne).2.1 τ hτ_sub ⟨mv, Finset.mem_inter.mpr ⟨hmv_τ, hmv_lid⟩⟩
          have hExσ : ∃ σ ∈ cut2epmExtTetsRaw K' C'₂, F'_lid ⊆ zhTetFinset σ := by
            have hne : (cut2epmExtTetsRaw K' C'₂).filter
                (fun σ => decide (F'_lid ⊆ zhTetFinset σ)) ≠ [] := by
              intro hnil; rw [hnil] at hF'_ext1; simp at hF'_ext1
            rcases List.exists_mem_of_ne_nil _ hne with ⟨σ, hσ⟩
            exact ⟨σ, (List.mem_filter.mp hσ).1, of_decide_eq_true (List.mem_filter.mp hσ).2⟩
          rcases hExσ with ⟨σ, hσ_ext, hF'_σ⟩
          have hF'_Vext : F'_lid ⊆ cut2epmExtVerts K' C'₂ := fun x hx =>
            (hMemExtVerts x).mpr ⟨σ, hσ_ext, hF'_σ hx⟩
          refine ⟨F'_lid.image g, ?_, ?_, ?_⟩
          · rw [hBdryIff_φ (F'_lid.image g),
              hImgRound hF'_Vext, Finset.card_image_of_injOn (hg_inj.mono hF'_Vext)]
            exact ⟨hF'3, Or.inl ⟨hF'_sub, σ, hσ_ext, hF'_σ⟩⟩
          · rw [← hg_mv]
            exact Finset.mem_image_of_mem g (hF'_inter (Finset.mem_inter.mpr ⟨hmv_τ, hmv_lid⟩))
          · rw [hEmbedCarrier_φ w (F'_lid.image g), hImgRound hF'_Vext]
            refine ⟨hz_τ.1, hz_τ.2.1, fun x hx => ?_⟩
            by_contra hzx
            have hx_Sz : x ∈ S_z := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hzx⟩
            exact hx (hF'_inter (Finset.mem_inter.mpr ⟨hSz_sub_τ hx_Sz, hSz_lid hx_Sz⟩))
        · have hExQ0 : ∃ q₀ ∈ S_z, q₀ ∉ V_lid := by
            by_contra hAll; apply hSz_lid; intro x hx; by_contra hnx; exact hAll ⟨x, hx, hnx⟩
          rcases hExQ0 with ⟨q₀, hq₀_Sz, hq₀_not_lid⟩
          have hq₀_τ : q₀ ∈ zhTetFinset τ := hSz_sub_τ hq₀_Sz
          have hq₀_Fbis : q₀ ∈ F.image φ := hSz_sub_Fbis hq₀_Sz
          have hq₀_Vext : q₀ ∈ cut2epmExtVerts K' C'₂ := (hMemExtVerts q₀).mpr ⟨τ, hτ_ext, hq₀_τ⟩
          have hq₀_off : q₀ ∈ V_off := by
            rw [hB8] at hq₀_Vext
            rcases Finset.mem_union.mp hq₀_Vext with hO | hL
            · exact hO
            · exact absurd hL hq₀_not_lid
          have hNotSubLid_Fbis : ¬ (F.image φ ⊆ V_lid) := fun hSub => hq₀_not_lid (hSub hq₀_Fbis)
          rw [hBdryIff_φ F] at hF_bdry
          have hFbis_Kbdry : K_bis.isBdryFace (F.image φ) := by
            rcases hF_bdry.2 with ⟨hSub, _⟩ | ⟨_, hKb⟩
            · exact absurd hSub hNotSubLid_Fbis
            · exact hKb
          rcases Finset.mem_image.mp hq₀_off with ⟨b₀, hb₀_sdiff, hq₀_eq⟩
          have hb₀_not_C2 : b₀ ∉ C'₂ := (Finset.mem_sdiff.mp hb₀_sdiff).2
          have hPiCast0_b₀ : cut2epmPiTot K' C'₂ h' c₁ δ (Pi.single q₀ (1 : ℝ)) =
              (Pi.single b₀ (1 : ℝ) : Fin K'.n → ℝ) := by
            rw [← hq₀_eq]; ext r_i
            change (Pi.single (fc1tCast0 b₀) (1 : ℝ) : Fin K_bis.n → ℝ) (fc1tCast0 r_i) +
              ∑ k : Fin (cut2epmCrossEdges K' C'₂).length,
                (Pi.single (fc1tCast0 b₀) (1 : ℝ) : Fin K_bis.n → ℝ) (fc1tMidVert K'.n k) * _ =
              (Pi.single b₀ (1 : ℝ) : Fin K'.n → ℝ) r_i
            have hSum0 : (∑ k : Fin (cut2epmCrossEdges K' C'₂).length,
                (Pi.single (fc1tCast0 b₀) (1 : ℝ) : Fin K_bis.n → ℝ) (fc1tMidVert K'.n k) *
                  (if r_i = (cut2epmCrossFn K' C'₂ k).1 then 1 - cut2epmLamFn K' C'₂ h' c₁ δ k
                   else if r_i = (cut2epmCrossFn K' C'₂ k).2 then cut2epmLamFn K' C'₂ h' c₁ δ k
                   else 0)) = 0 := by
              refine Finset.sum_eq_zero fun k _ => ?_
              have hne : (fc1tMidVert K'.n k : Fin K_bis.n) ≠ fc1tCast0 b₀ := by
                intro hEq; have hv := congrArg Fin.val hEq
                dsimp [fc1tMidVert, fc1tCast0] at hv; have hb := b₀.isLt; omega
              rw [Pi.single_eq_of_ne hne, zero_mul]
            rw [hSum0, add_zero]
            have hCastEq : (fc1tCast0 r_i : Fin K_bis.n) = fc1tCast0 b₀ ↔ r_i = b₀ := by
              simp [fc1tCast0, Fin.ext_iff]
            by_cases hri : r_i = b₀
            · subst hri; simp
            · rw [Pi.single_eq_of_ne hri, Pi.single_eq_of_ne (mt hCastEq.mp hri)]
          have hSingleQ0_carr : (Pi.single q₀ (1 : ℝ) : Fin K_bis.n → ℝ) ∈ K_bis.carrier :=
            ⟨τ, hText_sub.subset hτ_ext, fun i => by by_cases h : i = q₀ <;> simp [h], by simp,
             fun i hi => by by_cases hiq : i = q₀; exact absurd (hiq ▸ hq₀_τ) hi; exact Pi.single_eq_of_ne hiq 1⟩
          have hSingleQ0_bdry : (Pi.single q₀ (1 : ℝ) : Fin K_bis.n → ℝ) ∈ K_bis.bdryCarrier :=
            ⟨F.image φ, hFbis_Kbdry, fun i => by by_cases h : i = q₀ <;> simp [h], by simp,
             fun i hi => by by_cases hiq : i = q₀; exact absurd (hiq ▸ hq₀_Fbis) hi; exact Pi.single_eq_of_ne hiq 1⟩
          have hSingleB0_bdry : (Pi.single b₀ (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.bdryCarrier := by
            rw [← hPiCast0_b₀]; exact (hB3 _ hSingleQ0_carr).mpr hSingleQ0_bdry
          rcases hSingleB0_bdry with ⟨f_b₀, hf_b₀, hSingle_fb0⟩
          have hb₀_fb0 : b₀ ∈ f_b₀ := by
            by_contra hnb; have h0 := hSingle_fb0.2.2 b₀ hnb; simp at h0
          have hb₀_bdryVert : b₀ ∈ cut2epmBdryVerts K' :=
            (hMemBdryVerts b₀).mpr ⟨f_b₀, hf_b₀, hb₀_fb0⟩
          have hbj_sdiff : (cut2epmCrossFn K' C'₂ j).2 ∈ cut2epmBdryVerts K' \ C'₂ :=
            (hB10 τ (hText_sub.subset hτ_ext)
              ⟨b₀, Finset.mem_sdiff.mpr ⟨hb₀_bdryVert, hb₀_not_C2⟩, hq₀_eq ▸ hq₀_τ⟩).2
              j (hmv_eq_mid.symm ▸ hmv_τ)
          have hmv_Kbdry : ∃ F_mv : Finset (Fin K_bis.n), K_bis.isBdryFace F_mv ∧ mv ∈ F_mv := by
            have hIff := (hB11 j).2.2.2.1; dsimp only at hIff; rw [hmv_eq_mid] at hIff
            exact hIff.mpr (Finset.mem_sdiff.mp hbj_sdiff).1
          have hz_star_bdry : z ∈ K_bis.closedStar mv ∩ K_bis.bdryCarrier :=
            ⟨⟨τ, hText_sub.subset hτ_ext, hmv_τ, hz_τ⟩, ⟨F.image φ, hFbis_Kbdry, hz_Fbis⟩⟩
          rw [((hB1.2.2.2.2.2.2 mv).2 hmv_Kbdry).2.2] at hz_star_bdry
          rcases hz_star_bdry with ⟨F'_bis, hF'bis_bdry, hmv_F'bis, hz_F'bis⟩
          have hq₀_F'bis : q₀ ∈ F'_bis := by
            by_contra hnq; exact (Finset.mem_filter.mp hq₀_Sz).2 (hz_F'bis.2.2 q₀ hnq)
          have hExτ_F' : ∃ σ ∈ K_bis.tets, F'_bis ⊆ zhTetFinset σ := by
            have hlen1 := hF'bis_bdry.2
            have hne : K_bis.tets.filter (fun σ => decide (F'_bis ⊆ zhTetFinset σ)) ≠ [] := by
              intro hnil; rw [hnil] at hlen1; simp at hlen1
            rcases List.exists_mem_of_ne_nil _ hne with ⟨σ, hσ⟩
            exact ⟨σ, (List.mem_filter.mp hσ).1, of_decide_eq_true (List.mem_filter.mp hσ).2⟩
          rcases hExτ_F' with ⟨σ, hσ, hF'bis_σ⟩
          have hσ_ext : σ ∈ cut2epmExtTetsRaw K' C'₂ := by
            refine List.mem_filter.mpr ⟨hσ, decide_eq_true ?_⟩
            rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
            exact hB9 σ hσ ⟨Finset.nonempty_iff_ne_empty.mpr hne,
              ⟨q₀, Finset.mem_inter.mpr ⟨hF'bis_σ hq₀_F'bis, hq₀_off⟩⟩⟩
          have hF'bis_Vext : F'_bis ⊆ cut2epmExtVerts K' C'₂ := fun x hx =>
            (hMemExtVerts x).mpr ⟨σ, hσ_ext, hF'bis_σ hx⟩
          refine ⟨F'_bis.image g, ?_, ?_, ?_⟩
          · rw [hBdryIff_φ (F'_bis.image g),
              hImgRound hF'bis_Vext, Finset.card_image_of_injOn (hg_inj.mono hF'bis_Vext)]
            exact ⟨hF'bis_bdry.1,
              Or.inr ⟨fun hSub => hq₀_not_lid (hSub hq₀_F'bis), hF'bis_bdry⟩⟩
          · rw [← hg_mv]; exact Finset.mem_image_of_mem g hmv_F'bis
          · rw [hEmbedCarrier_φ w (F'_bis.image g), hImgRound hF'bis_Vext]; exact hz_F'bis
      · rintro ⟨F, hF_bdry, hvF, hw_F⟩
        have hne : M₂.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) ≠ [] := by
          have h1 := hF_bdry.2; intro hnil; rw [hnil] at h1; simp at h1
        rcases List.exists_mem_of_ne_nil _ hne with ⟨t, ht⟩
        have ht_mem : t ∈ M₂.tets := (List.mem_filter.mp ht).1
        have hSub : F ⊆ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht).2
        exact ⟨⟨t, ht_mem, hSub hvF, hw_F.1, hw_F.2.1,
          fun i hi => hw_F.2.2 i (fun h => hi (hSub h))⟩, ⟨F, hF_bdry, hw_F⟩⟩

    exact ⟨hM2BdryAtV, hDiskExt, ⟨g, hLkRelabel.1, hLkRelabel.2⟩, hChordless⟩

  
  
  
  
  obtain ⟨hRelabel, hBdryDeg2, hParity, hSubConn⟩ := h_mod1
  obtain ⟨hUniv7b2, hOriginIter, hMod2Main⟩ := h_mod2
  intro hBis_full hDiskSplit K' C'₂ h' c₁ δ hFC1_K' hv₀_ex hNotSub_C2 hBdrySlice hBisSpec
  dsimp only
  let K_bis := cut2epmBisMan K' C'₂
  let M₂ := cut2epmCutMan3 K' C'₂
  let r := cut2epmRExt K' C'₂
  obtain ⟨hCl1, hCl2, hCl3, hCl4, hCl5, hCl6, hBdryIff, hEmbedCarrier, hOffRegime⟩ :=
    hMod2Main hBis_full K' C'₂ h' c₁ δ hFC1_K' hv₀_ex hBdrySlice hBisSpec
  have hCard :=
    h_mod3 hBdryDeg2 hUniv7b2 hOriginIter hBis_full K' C'₂ h' c₁ δ hFC1_K' hNotSub_C2 hBdrySlice
      hBisSpec
  have hLidRegime :=
    h_mod4 hParity hSubConn hBdryDeg2 hUniv7b2 hDiskSplit K' C'₂ h' c₁ δ hBisSpec hBdryIff
      hEmbedCarrier hCard
  obtain ⟨hB1, _, _, _, _, _, _, _, _, _, hB8, _, _, _, _, _⟩ := hBisSpec
  refine ⟨⟨hCl1, hCl2, hCl3, hCl4, hCl5, hCl6, ?_⟩, hBdryIff⟩
  intro v
  let q : Fin K_bis.n := (r.symm v).1
  have hq_mem : q ∈ cut2epmExtVerts K' C'₂ := by
    simp only [cut2epmExtVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (r.symm v).2
  rw [hB8] at hq_mem
  rcases Finset.mem_union.mp hq_mem with hq_off | hq_lid
  · obtain ⟨hBdryVertEq, ⟨g, hg_inj, hLkEq⟩, hChordOff⟩ := hOffRegime v hq_off
    obtain ⟨hBisInt, hBisBdry⟩ := hB1.2.2.2.2.2.2 q
    let lkB := (K_bis.tets.filter (fun τ => decide (q ∈ zhTetFinset τ))).map
      (fun τ => zhTetFinset τ \ {q})
    constructor
    · intro hNoM2
      have hNoBis : ∀ F_b : Finset (Fin K_bis.n), K_bis.isBdryFace F_b → q ∉ F_b := by
        intro F_b hFb hqF
        rcases hBdryVertEq.mpr ⟨F_b, hFb, hqF⟩ with ⟨F, hF, hvF⟩
        exact hNoM2 F hF hvF
      have hPackB := hBisInt hNoBis
      have hPush := (hRelabel K_bis.n M₂.n lkB g hg_inj).1 hPackB
      rwa [← hLkEq] at hPush
    · intro hExM2
      have hDiskB := (hBisBdry (hBdryVertEq.mp hExM2)).1
      have hDiskM := (hRelabel K_bis.n M₂.n lkB g hg_inj).2 hDiskB
      rw [← hLkEq] at hDiskM
      exact ⟨hDiskM, hUniv7b2 M₂ v, hChordOff hExM2⟩
  · obtain ⟨hExM2, hDiskExt, ⟨g, hg_inj, hLkEq⟩, hChordLid⟩ := hLidRegime v hq_lid
    let lkExt := ((cut2epmExtTetsRaw K' C'₂).filter (fun τ => decide (q ∈ zhTetFinset τ))).map
      (fun τ => zhTetFinset τ \ {q})
    constructor
    · intro hNoM2
      rcases hExM2 with ⟨F₀, hF₀, hvF₀⟩
      exact absurd hvF₀ (hNoM2 F₀ hF₀)
    · intro _
      have hDiskM := (hRelabel K_bis.n M₂.n lkExt g hg_inj).2 hDiskExt
      rw [← hLkEq] at hDiskM
      exact ⟨hDiskM, hUniv7b2 M₂ v, hChordLid⟩

