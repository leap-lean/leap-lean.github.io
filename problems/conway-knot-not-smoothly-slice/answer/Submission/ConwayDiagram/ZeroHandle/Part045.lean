import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1imb_surf2_relabel_and_cycle_susp : (∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
      Function.Injective g →
      let tris' := tris.map (fun f => f.image g)
      ((IsClosedCombSurf2 n tris ∧
        IsSimpleGraphConn (surf2Verts n tris) tris ∧
        ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
        IsClosedCombSurf2 m tris' ∧
        IsSimpleGraphConn (surf2Verts m tris') tris' ∧
        ((surf2Verts m tris').card : ℤ) - ((surf2Edges m tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧
      (IsCombDisk2 n tris →
        IsCombDisk2 m tris' ∧
        ∀ e' : Finset (Fin m),
          e' ∈ surf2BdryEdges m tris' ↔
            ∃ e ∈ surf2BdryEdges n tris, e' = e.image g)) ∧
    (∀ (m : ℕ) (p_a p_b : Fin m) (C : List (Finset (Fin m))),
      p_a ≠ p_b →
      C ≠ [] →
      C.Nodup →
      (∀ s ∈ C, s.card = 2 ∧ p_a ∉ s ∧ p_b ∉ s) →
      let V_C := Finset.univ.filter (fun u : Fin m => ∃ s ∈ C, u ∈ s)
      let tris_susp := C.flatMap (fun s => [insert p_a s, insert p_b s])
      IsSimpleGraphConn V_C C →
      (∀ u ∈ V_C, (C.filter (fun s => decide (u ∈ s))).length = 2) →
      IsClosedCombSurf2 m tris_susp ∧
      IsSimpleGraphConn (surf2Verts m tris_susp) tris_susp ∧
      ((surf2Verts m tris_susp).card : ℤ) - ((surf2Edges m tris_susp).card : ℤ) +
        (tris_susp.length : ℤ) = 2) :=
by
  constructor
  · 
    intro n m tris g hg tris'
    have hg_img : Function.Injective (fun s : Finset (Fin n) => s.image g) :=
      Finset.image_injective hg
    
    have hVertsPush : ∀ cells : List (Finset (Fin n)),
        Finset.univ.filter (fun u' : Fin m => ∃ c' ∈ cells.map (fun c => c.image g), u' ∈ c') =
          (Finset.univ.filter (fun u : Fin n => ∃ c ∈ cells, u ∈ c)).image g := by
      intro cells
      ext u'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, hu'⟩
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨c, hc, hu⟩, rfl⟩
      · rintro ⟨u, ⟨c, hc, hu⟩, rfl⟩
        exact ⟨c.image g, ⟨c, hc, rfl⟩, Finset.mem_image_of_mem g hu⟩
    have hDegPush : ∀ (cells : List (Finset (Fin n))) (u : Fin n),
        ((cells.map (fun c => c.image g)).filter (fun c' => decide (g u ∈ c'))).length =
          (cells.filter (fun c => decide (u ∈ c))).length := by
      intro cells u
      have hFilt : (cells.map (fun c => c.image g)).filter (fun c' => decide (g u ∈ c')) =
          (cells.filter (fun c => decide (u ∈ c))).map (fun c => c.image g) := by
        induction cells with
        | nil => rfl
        | cons c cs ih =>
          simp only [List.map_cons, List.filter_cons, hg.mem_finset_image]
          split_ifs <;> simp [ih]
      rw [hFilt, List.length_map]
    have hDeg1CardPush : ∀ cells : List (Finset (Fin n)),
        let cells' := cells.map (fun c => c.image g)
        let V := Finset.univ.filter (fun u : Fin n => ∃ c ∈ cells, u ∈ c)
        let V' := Finset.univ.filter (fun u' : Fin m => ∃ c' ∈ cells', u' ∈ c')
        (V'.filter (fun u' => (cells'.filter (fun c' => decide (u' ∈ c'))).length = 1)).card =
          (V.filter (fun u => (cells.filter (fun c => decide (u ∈ c))).length = 1)).card := by
      intro cells cells' V V'
      have hSet : V'.filter (fun u' => (cells'.filter (fun c' => decide (u' ∈ c'))).length = 1) =
          (V.filter (fun u => (cells.filter (fun c => decide (u ∈ c))).length = 1)).image g := by
        ext u'
        rw [show V' = V.image g from hVertsPush cells]
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hdeg⟩
          rw [hDegPush cells u] at hdeg
          exact ⟨u, ⟨hu, hdeg⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hdeg⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, (hDegPush cells u).trans hdeg⟩
      rw [hSet, Finset.card_image_of_injective _ hg]
    have hWalkPush : ∀ {P : Finset (Fin n) → Prop} {P' : Finset (Fin m) → Prop},
        (∀ c, P c → P' (c.image g)) →
        ∀ {u v : Fin n},
          Relation.ReflTransGen (fun a b => ∃ c, P c ∧ a ∈ c ∧ b ∈ c) u v →
          Relation.ReflTransGen (fun a' b' => ∃ c', P' c' ∧ a' ∈ c' ∧ b' ∈ c') (g u) (g v) := by
      intro P P' hPP' u v h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hab _ ih =>
        rcases hab with ⟨c, hc, ha, hb⟩
        exact Relation.ReflTransGen.head
          ⟨c.image g, hPP' c hc, Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb⟩ ih
    have hConnPush : ∀ cells : List (Finset (Fin n)),
        IsSimpleGraphConn (Finset.univ.filter (fun u : Fin n => ∃ c ∈ cells, u ∈ c)) cells →
        IsSimpleGraphConn
          (Finset.univ.filter (fun u' : Fin m => ∃ c' ∈ cells.map (fun c => c.image g), u' ∈ c'))
          (cells.map (fun c => c.image g)) := by
      intro cells ⟨hNe, hWalk⟩
      rw [hVertsPush cells]
      refine ⟨hNe.image g, ?_⟩
      intro u' hu' v' hv'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact hWalkPush (fun _ hc => List.mem_map_of_mem hc) (hWalk u hu v hv)
    
    have hSurfVerts : surf2Verts m tris' = (surf2Verts n tris).image g :=
      hVertsPush tris
    have hSurfVertsCard : (surf2Verts m tris').card = (surf2Verts n tris).card := by
      rw [hSurfVerts, Finset.card_image_of_injective _ hg]
    have hSurfEdges : surf2Edges m tris' = (surf2Edges n tris).image (fun e => e.image g) := by
      ext e'
      simp only [surf2Edges, tris', Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨hcard, _, ⟨f, hf, rfl⟩, hsub⟩
        rcases Finset.subset_image_iff.mp hsub with ⟨e, he_sub, rfl⟩
        have he_card : e.card = 2 := by
          rw [← Finset.card_image_of_injective e hg]
          exact hcard
        exact ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
      · rintro ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
        exact ⟨(Finset.card_image_of_injective e hg).trans he_card,
          f.image g, ⟨f, hf, rfl⟩, Finset.image_subset_image he_sub⟩
    have hSurfEdgesCard : (surf2Edges m tris').card = (surf2Edges n tris).card := by
      rw [hSurfEdges, Finset.card_image_of_injective _ hg_img]
    have hEdgeMult : ∀ e : Finset (Fin n),
        (tris'.filter (fun f' => decide (e.image g ⊆ f'))).length =
          (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      have hGen : ∀ L : List (Finset (Fin n)),
          ((L.map (fun f => f.image g)).filter (fun f' => decide (e.image g ⊆ f'))) =
            (L.filter (fun f => decide (e ⊆ f))).map (fun f => f.image g) := by
        intro L
        induction L with
        | nil => rfl
        | cons f fs ih =>
          simp only [List.map_cons, List.filter_cons, Finset.image_subset_image_iff hg]
          split_ifs <;> simp [ih]
      dsimp only [tris']
      rw [hGen tris, List.length_map]
    have hSurfBdryEdges : surf2BdryEdges m tris' =
        (surf2BdryEdges n tris).image (fun e => e.image g) := by
      ext e'
      simp only [surf2BdryEdges, Finset.mem_filter, hSurfEdges, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hlen⟩
        rw [hEdgeMult e] at hlen
        exact ⟨e, ⟨he, hlen⟩, rfl⟩
      · rintro ⟨e, ⟨he, hlen⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, (hEdgeMult e).trans hlen⟩
    have hBdryVertIff : ∀ v : Fin n,
        (∃ e' ∈ surf2BdryEdges m tris', g v ∈ e') ↔
          (∃ e ∈ surf2BdryEdges n tris, v ∈ e) := by
      intro v
      simp only [hSurfBdryEdges, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
        exact ⟨e, he, hg.mem_finset_image.mp hv⟩
      · rintro ⟨e, he, hv⟩
        exact ⟨e.image g, ⟨e, he, rfl⟩, Finset.mem_image_of_mem g hv⟩
    have hLkEdges : ∀ v : Fin n,
        (tris'.filter (fun f' => decide (g v ∈ f'))).map (fun f' => f' \ {g v}) =
          ((tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
            (fun s => s.image g) := by
      intro v
      have hGen : ∀ L : List (Finset (Fin n)),
          ((L.map (fun f => f.image g)).filter (fun f' => decide (g v ∈ f'))).map
            (fun f' => f' \ {g v}) =
            ((L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
              (fun s => s.image g) := by
        intro L
        induction L with
        | nil => rfl
        | cons f fs ih =>
          simp only [List.map_cons, List.filter_cons, hg.mem_finset_image]
          split_ifs
          · simp only [List.map_cons, ih, Finset.image_sdiff f {v} hg, Finset.image_singleton]
          · exact ih
      exact hGen tris
    constructor
    · 
      rintro ⟨⟨hNe, hNd, hCard3, hMult2, hLinks⟩, hConn, hChi⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · dsimp only [tris']
        exact mt List.map_eq_nil_iff.mp hNe
      · exact hNd.map hg_img
      · intro f' hf'
        rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
        rw [Finset.card_image_of_injective f hg]
        exact hCard3 f hf
      · intro e' he'
        rw [hSurfEdges] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [hEdgeMult e]
        exact hMult2 e he
      · intro v' hv'
        rw [hSurfVerts] at hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        obtain ⟨hLkConn, hLkDeg⟩ := hLinks v hv
        dsimp only
        rw [hLkEdges v]
        refine ⟨hConnPush _ hLkConn, ?_⟩
        intro u' hu'
        rw [hVertsPush] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hDegPush _ u]
        exact hLkDeg u hu
      · exact hConnPush tris hConn
      · rw [hSurfVertsCard, hSurfEdgesCard]
        dsimp only [tris']
        rw [List.length_map]
        exact hChi
    · 
      rintro ⟨hNe, hNd, hCard3, hMult12, hLinks, hConn, hBdryNe, hBdryWalk, hChi⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · dsimp only [tris']
        exact mt List.map_eq_nil_iff.mp hNe
      · exact hNd.map hg_img
      · intro f' hf'
        rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
        rw [Finset.card_image_of_injective f hg]
        exact hCard3 f hf
      · intro e' he'
        rw [hSurfEdges] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [hEdgeMult e]
        exact hMult12 e he
      · intro v' hv'
        rw [hSurfVerts] at hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        obtain ⟨hLkConn, hLkBdry, hLkInt⟩ := hLinks v hv
        dsimp only
        rw [hLkEdges v]
        refine ⟨hConnPush _ hLkConn, ?_, ?_⟩
        · intro hEx'
          obtain ⟨hDeg1Card, hDeg12⟩ := hLkBdry ((hBdryVertIff v).mp hEx')
          refine ⟨(hDeg1CardPush _).trans hDeg1Card, ?_⟩
          intro u' hu'
          rw [hVertsPush] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hDegPush _ u]
          exact hDeg12 u hu
        · intro hNotEx'
          have hNotEx : ¬ ∃ e ∈ surf2BdryEdges n tris, v ∈ e :=
            fun hEx => hNotEx' ((hBdryVertIff v).mpr hEx)
          intro u' hu'
          rw [hVertsPush] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hDegPush _ u]
          exact hLkInt hNotEx u hu
      · exact hConnPush tris hConn
      · rw [hSurfBdryEdges]
        exact hBdryNe.image _
      · intro u' hu' v' hv'
        rcases hu' with ⟨e₁', he₁', hu₁'⟩
        rw [hSurfBdryEdges] at he₁'
        rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hu₁' with ⟨u, hu₁, rfl⟩
        rcases hv' with ⟨e₂', he₂', hv₂'⟩
        rw [hSurfBdryEdges] at he₂'
        rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
        rcases Finset.mem_image.mp hv₂' with ⟨v, hv₂, rfl⟩
        refine hWalkPush (fun e he => ?_)
          (hBdryWalk u ⟨e₁, he₁, hu₁⟩ v ⟨e₂, he₂, hv₂⟩)
        rw [hSurfBdryEdges]
        exact Finset.mem_image_of_mem _ he
      · rw [hSurfVertsCard, hSurfEdgesCard]
        dsimp only [tris']
        rw [List.length_map]
        exact hChi
      · intro e'
        rw [hSurfBdryEdges, Finset.mem_image]
        constructor
        · rintro ⟨e, he, rfl⟩
          exact ⟨e, he, rfl⟩
        · rintro ⟨e, he, rfl⟩
          exact ⟨e, he, rfl⟩
  · 
    intro m p_a p_b C hp_ne hC_ne hC_nd hC_s V_C tris_susp hConn_C hDeg2_C
    
    have hVC_ne_poles : ∀ u ∈ V_C, u ≠ p_a ∧ u ≠ p_b := by
      intro u hu
      simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨s, hs, hus⟩
      obtain ⟨_, hpa_s, hpb_s⟩ := hC_s s hs
      exact ⟨fun h => hpa_s (h ▸ hus), fun h => hpb_s (h ▸ hus)⟩
    have hpa_not_VC : p_a ∉ V_C := fun h => (hVC_ne_poles p_a h).1 rfl
    have hpb_not_VC : p_b ∉ V_C := fun h => (hVC_ne_poles p_b h).2 rfl
    
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ ∈ C := List.exists_mem_of_ne_nil C hC_ne
    obtain ⟨u₀, hu₀⟩ : s₀.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hEmpty
      have hcard := (hC_s s₀ hs₀).1
      rw [hEmpty] at hcard
      simp at hcard
    
    have hVC_card : V_C.card = C.length := by
      have hRow : ∀ u ∈ V_C,
          (∑ s ∈ C.toFinset, if u ∈ s then (1 : ℕ) else 0) = 2 := by
        intro u hu
        rw [Finset.sum_boole, Nat.cast_id]
        have hFiltEq : C.toFinset.filter (fun s => u ∈ s) =
            (C.filter (fun s => decide (u ∈ s))).toFinset := by
          ext s
          simp
        rw [hFiltEq, List.toFinset_card_of_nodup (hC_nd.filter _)]
        exact hDeg2_C u hu
      have hCol : ∀ s ∈ C.toFinset,
          (∑ u ∈ V_C, if u ∈ s then (1 : ℕ) else 0) = 2 := by
        intro s hs_tf
        have hs : s ∈ C := List.mem_toFinset.mp hs_tf
        rw [Finset.sum_boole, Nat.cast_id]
        have hFiltEq : V_C.filter (fun u => u ∈ s) = s := by
          ext u
          simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun hu => ⟨⟨s, hs, hu⟩, hu⟩⟩
        rw [hFiltEq]
        exact (hC_s s hs).1
      have hSum1 : (∑ u ∈ V_C, ∑ s ∈ C.toFinset, if u ∈ s then (1 : ℕ) else 0) =
          V_C.card * 2 := by
        rw [Finset.sum_congr rfl hRow, Finset.sum_const, smul_eq_mul]
      have hSum2 : (∑ u ∈ V_C, ∑ s ∈ C.toFinset, if u ∈ s then (1 : ℕ) else 0) =
          C.length * 2 := by
        rw [Finset.sum_comm, Finset.sum_congr rfl hCol, Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup hC_nd]
      omega
    
    have hTrisNe : tris_susp ≠ [] := by
      refine List.ne_nil_of_mem (a := insert p_a s₀) ?_
      dsimp only [tris_susp]
      exact List.mem_flatMap.mpr ⟨s₀, hs₀, by simp⟩
    have hTrisLen : tris_susp.length = 2 * C.length := by
      dsimp only [tris_susp]
      have hGen : ∀ L : List (Finset (Fin m)),
          (L.flatMap (fun s => [insert p_a s, insert p_b s])).length = 2 * L.length := by
        intro L
        induction L with
        | nil => rfl
        | cons s cs ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
          omega
      exact hGen C
    have hTrisCard3 : ∀ f ∈ tris_susp, f.card = 3 := by
      intro f hf
      dsimp only [tris_susp] at hf
      rcases List.mem_flatMap.mp hf with ⟨s, hs, hf_mem⟩
      obtain ⟨hs_card, hpa_s, hpb_s⟩ := hC_s s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
      rcases hf_mem with rfl | rfl
      · rw [Finset.card_insert_of_notMem hpa_s, hs_card]
      · rw [Finset.card_insert_of_notMem hpb_s, hs_card]
    have hTrisNd : tris_susp.Nodup := by
      dsimp only [tris_susp]
      have hGen : ∀ L : List (Finset (Fin m)),
          L.Nodup →
          (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) →
          (L.flatMap (fun s => [insert p_a s, insert p_b s])).Nodup := by
        intro L hNd hPoles
        induction L with
        | nil => exact List.nodup_nil
        | cons s cs ih =>
          rw [List.nodup_cons] at hNd
          obtain ⟨hs_not_cs, hcs_nd⟩ := hNd
          obtain ⟨hpa_s, hpb_s⟩ := hPoles s List.mem_cons_self
          have hPoles_cs : ∀ s' ∈ cs, p_a ∉ s' ∧ p_b ∉ s' :=
            fun s' hs' => hPoles s' (List.mem_cons_of_mem s hs')
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
            List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false]
          refine ⟨?_, ?_, ih hcs_nd hPoles_cs⟩
          · rintro (hEq_ab | ⟨s', hs', hEq_a | hEq_b⟩)
            · have hmem : p_a ∈ insert p_b s := hEq_ab ▸ Finset.mem_insert_self p_a s
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact hp_ne h1
              · exact hpa_s h2
            · obtain ⟨hpa_s', _⟩ := hPoles_cs s' hs'
              have hs_eq : s = s' := by
                calc s = (insert p_a s).erase p_a := (Finset.erase_insert hpa_s).symm
                  _ = (insert p_a s').erase p_a := by rw [hEq_a]
                  _ = s' := Finset.erase_insert hpa_s'
              exact hs_not_cs (hs_eq ▸ hs')
            · obtain ⟨hpa_s', _⟩ := hPoles_cs s' hs'
              have hmem : p_a ∈ insert p_b s' := hEq_b ▸ Finset.mem_insert_self p_a s
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact hp_ne h1
              · exact hpa_s' h2
          · rintro ⟨s', hs', hEq_a | hEq_b⟩
            · obtain ⟨_, hpb_s'⟩ := hPoles_cs s' hs'
              have hmem : p_b ∈ insert p_a s' := hEq_a ▸ Finset.mem_insert_self p_b s
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact hp_ne h1.symm
              · exact hpb_s' h2
            · obtain ⟨_, hpb_s'⟩ := hPoles_cs s' hs'
              have hs_eq : s = s' := by
                calc s = (insert p_b s).erase p_b := (Finset.erase_insert hpb_s).symm
                  _ = (insert p_b s').erase p_b := by rw [hEq_b]
                  _ = s' := Finset.erase_insert hpb_s'
              exact hs_not_cs (hs_eq ▸ hs')
      exact hGen C hC_nd (fun s hs => (hC_s s hs).2)
    
    have hVertsEq : surf2Verts m tris_susp = insert p_a (insert p_b V_C) := by
      ext v
      simp only [surf2Verts, V_C, tris_susp, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨f, ⟨s, hs, hfs_a | hfs_b⟩, hv⟩
        · rw [hfs_a] at hv
          rcases Finset.mem_insert.mp hv with hv_a | hv_s
          · exact Or.inl hv_a
          · exact Or.inr (Or.inr ⟨s, hs, hv_s⟩)
        · rw [hfs_b] at hv
          rcases Finset.mem_insert.mp hv with hv_b | hv_s
          · exact Or.inr (Or.inl hv_b)
          · exact Or.inr (Or.inr ⟨s, hs, hv_s⟩)
      · rintro (hv_a | hv_b | ⟨s, hs, hv_s⟩)
        · rw [hv_a]
          exact ⟨insert p_a s₀, ⟨s₀, hs₀, Or.inl rfl⟩, Finset.mem_insert_self p_a s₀⟩
        · rw [hv_b]
          exact ⟨insert p_b s₀, ⟨s₀, hs₀, Or.inr rfl⟩, Finset.mem_insert_self p_b s₀⟩
        · exact ⟨insert p_a s, ⟨s, hs, Or.inl rfl⟩, Finset.mem_insert_of_mem hv_s⟩
    have hVertsCard : (surf2Verts m tris_susp).card = C.length + 2 := by
      have hpa_not_pbVC : p_a ∉ insert p_b V_C := by
        simp only [Finset.mem_insert, hp_ne, hpa_not_VC, or_self, not_false_eq_true]
      rw [hVertsEq, Finset.card_insert_of_notMem hpa_not_pbVC,
        Finset.card_insert_of_notMem hpb_not_VC, hVC_card]
    have hGlobalConn : IsSimpleGraphConn (surf2Verts m tris_susp) tris_susp := by
      refine ⟨⟨p_a, by rw [hVertsEq]; exact Finset.mem_insert_self _ _⟩, ?_⟩
      let Adj : Fin m → Fin m → Prop := fun x y => ∃ f ∈ tris_susp, x ∈ f ∧ y ∈ f
      have hToPole : ∀ x ∈ surf2Verts m tris_susp,
          Relation.ReflTransGen Adj x p_a ∧ Relation.ReflTransGen Adj p_a x := by
        intro x hx
        rw [hVertsEq] at hx
        simp only [Finset.mem_insert] at hx
        rcases hx with hxa | hxb | hx_VC
        · rw [hxa]
          exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        · rw [hxb]
          have hfa : insert p_a s₀ ∈ tris_susp :=
            List.mem_flatMap.mpr ⟨s₀, hs₀, by simp⟩
          have hfb : insert p_b s₀ ∈ tris_susp :=
            List.mem_flatMap.mpr ⟨s₀, hs₀, by simp⟩
          have h1 : Relation.ReflTransGen Adj p_b u₀ :=
            Relation.ReflTransGen.single ⟨insert p_b s₀, hfb,
              Finset.mem_insert_self p_b s₀, Finset.mem_insert_of_mem hu₀⟩
          have h2 : Relation.ReflTransGen Adj u₀ p_a :=
            Relation.ReflTransGen.single ⟨insert p_a s₀, hfa,
              Finset.mem_insert_of_mem hu₀, Finset.mem_insert_self p_a s₀⟩
          have h3 : Relation.ReflTransGen Adj p_a u₀ :=
            Relation.ReflTransGen.single ⟨insert p_a s₀, hfa,
              Finset.mem_insert_self p_a s₀, Finset.mem_insert_of_mem hu₀⟩
          have h4 : Relation.ReflTransGen Adj u₀ p_b :=
            Relation.ReflTransGen.single ⟨insert p_b s₀, hfb,
              Finset.mem_insert_of_mem hu₀, Finset.mem_insert_self p_b s₀⟩
          exact ⟨h1.trans h2, h3.trans h4⟩
        · simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and] at hx_VC
          rcases hx_VC with ⟨s, hs, hxs⟩
          have hf : insert p_a s ∈ tris_susp :=
            List.mem_flatMap.mpr ⟨s, hs, by simp⟩
          exact ⟨Relation.ReflTransGen.single ⟨insert p_a s, hf,
              Finset.mem_insert_of_mem hxs, Finset.mem_insert_self p_a s⟩,
            Relation.ReflTransGen.single ⟨insert p_a s, hf,
              Finset.mem_insert_self p_a s, Finset.mem_insert_of_mem hxs⟩⟩
      intro u hu v hv
      exact (hToPole u hu).1.trans (hToPole v hv).2
    
    let E_eq : Finset (Finset (Fin m)) := C.toFinset
    let E_a : Finset (Finset (Fin m)) := V_C.image (fun u => ({p_a, u} : Finset (Fin m)))
    let E_b : Finset (Finset (Fin m)) := V_C.image (fun u => ({p_b, u} : Finset (Fin m)))
    have hSubInsertEq : ∀ {e s : Finset (Fin m)} {p : Fin m},
        e.card = 2 → s.card = 2 → p ∉ e → (e ⊆ insert p s ↔ e = s) := by
      intro e s p he_c hs_c hp_e
      constructor
      · intro hsub
        have hes : e ⊆ s := by
          intro x hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hxs
          · exact False.elim (hp_e hx)
          · exact hxs
        exact Finset.eq_of_subset_of_card_le hes (by omega)
      · rintro rfl
        exact Finset.subset_insert p e
    have hEdgesEq : surf2Edges m tris_susp = (E_eq ∪ E_a) ∪ E_b := by
      ext e
      simp only [surf2Edges, E_eq, E_a, E_b, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, List.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨he_card, f, hf, hef⟩
        dsimp only [tris_susp] at hf
        rcases List.mem_flatMap.mp hf with ⟨s, hs, hf_mem⟩
        obtain ⟨hs_card, hpa_s, hpb_s⟩ := hC_s s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
        by_cases hpa_e : p_a ∈ e
        · have hf_eq : f = insert p_a s := by
            rcases hf_mem with rfl | rfl
            · rfl
            · exfalso
              rcases Finset.mem_insert.mp (hef hpa_e) with h1 | h2
              · exact hp_ne h1
              · exact hpa_s h2
          subst hf_eq
          have hcard1 : (e.erase p_a).card = 1 := by
            rw [Finset.card_erase_of_mem hpa_e]
            omega
          rcases Finset.card_eq_one.mp hcard1 with ⟨u, hu_eq⟩
          have hu_er : u ∈ e.erase p_a := by rw [hu_eq]; exact Finset.mem_singleton_self u
          have hu_ne_pa : u ≠ p_a := Finset.ne_of_mem_erase hu_er
          have hu_in_e : u ∈ e := Finset.mem_of_mem_erase hu_er
          have hu_in_s : u ∈ s := by
            rcases Finset.mem_insert.mp (hef hu_in_e) with rfl | hus
            · exact False.elim (hu_ne_pa rfl)
            · exact hus
          have hu_VC : u ∈ V_C := by
            simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨s, hs, hu_in_s⟩
          have he_pair : ({p_a, u} : Finset (Fin m)) = e := by
            rw [← hu_eq, Finset.insert_erase hpa_e]
          exact Or.inl (Or.inr ⟨u, hu_VC, he_pair⟩)
        · by_cases hpb_e : p_b ∈ e
          · have hf_eq : f = insert p_b s := by
              rcases hf_mem with rfl | rfl
              · exfalso
                rcases Finset.mem_insert.mp (hef hpb_e) with h1 | h2
                · exact hp_ne h1.symm
                · exact hpb_s h2
              · rfl
            subst hf_eq
            have hcard1 : (e.erase p_b).card = 1 := by
              rw [Finset.card_erase_of_mem hpb_e]
              omega
            rcases Finset.card_eq_one.mp hcard1 with ⟨u, hu_eq⟩
            have hu_er : u ∈ e.erase p_b := by rw [hu_eq]; exact Finset.mem_singleton_self u
            have hu_ne_pb : u ≠ p_b := Finset.ne_of_mem_erase hu_er
            have hu_in_e : u ∈ e := Finset.mem_of_mem_erase hu_er
            have hu_in_s : u ∈ s := by
              rcases Finset.mem_insert.mp (hef hu_in_e) with rfl | hus
              · exact False.elim (hu_ne_pb rfl)
              · exact hus
            have hu_VC : u ∈ V_C := by
              simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨s, hs, hu_in_s⟩
            have he_pair : ({p_b, u} : Finset (Fin m)) = e := by
              rw [← hu_eq, Finset.insert_erase hpb_e]
            exact Or.inr ⟨u, hu_VC, he_pair⟩
          · have he_eq_s : e = s := by
              rcases hf_mem with rfl | rfl
              · exact (hSubInsertEq he_card hs_card hpa_e).mp hef
              · exact (hSubInsertEq he_card hs_card hpb_e).mp hef
            exact Or.inl (Or.inl (he_eq_s ▸ hs))
      · rintro ((he_C | ⟨u, hu_VC, rfl⟩) | ⟨u, hu_VC, rfl⟩)
        · refine ⟨(hC_s e he_C).1, insert p_a e, ?_, Finset.subset_insert p_a e⟩
          exact List.mem_flatMap.mpr ⟨e, he_C, by simp⟩
        · obtain ⟨hu_ne_pa, _⟩ := hVC_ne_poles u hu_VC
          simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and] at hu_VC
          rcases hu_VC with ⟨s, hs, hus⟩
          refine ⟨Finset.card_pair hu_ne_pa.symm, insert p_a s,
            List.mem_flatMap.mpr ⟨s, hs, by simp⟩, ?_⟩
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_insert_self p_a s,
             Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hus)⟩
        · obtain ⟨_, hu_ne_pb⟩ := hVC_ne_poles u hu_VC
          simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and] at hu_VC
          rcases hu_VC with ⟨s, hs, hus⟩
          refine ⟨Finset.card_pair hu_ne_pb.symm, insert p_b s,
            List.mem_flatMap.mpr ⟨s, hs, by simp⟩, ?_⟩
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_insert_self p_b s,
             Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hus)⟩
    have hMultEq : ∀ e ∈ C,
        (tris_susp.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he_C
      obtain ⟨he_card, hpa_e, hpb_e⟩ := hC_s e he_C
      dsimp only [tris_susp]
      have hNone : ∀ L : List (Finset (Fin m)),
          (∀ s ∈ L, s.card = 2) → e ∉ L →
          (L.flatMap (fun s => [insert p_a s, insert p_b s])).filter (fun f => decide (e ⊆ f)) = [] := by
        intro L hL_c he_not
        induction L with
        | nil => rfl
        | cons s cs ih =>
          have hes : e ≠ s := fun h => he_not (h ▸ List.mem_cons_self)
          have h1 : ¬ (e ⊆ insert p_a s) :=
            fun h => hes ((hSubInsertEq he_card (hL_c s List.mem_cons_self) hpa_e).mp h)
          have h2 : ¬ (e ⊆ insert p_b s) :=
            fun h => hes ((hSubInsertEq he_card (hL_c s List.mem_cons_self) hpb_e).mp h)
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
            h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun s' hs' => hL_c s' (List.mem_cons_of_mem s hs'))
            (fun h => he_not (List.mem_cons_of_mem s h))
      have hOne : ∀ L : List (Finset (Fin m)),
          L.Nodup → (∀ s ∈ L, s.card = 2) → e ∈ L →
          (L.flatMap (fun s => [insert p_a s, insert p_b s])).filter (fun f => decide (e ⊆ f)) =
            [insert p_a e, insert p_b e] := by
        intro L hNd hL_c he_L
        induction L with
        | nil => nomatch he_L
        | cons s cs ih =>
          rw [List.nodup_cons] at hNd
          obtain ⟨hs_not_cs, hcs_nd⟩ := hNd
          rcases List.mem_cons.mp he_L with rfl | he_cs
          · have h1 : e ⊆ insert p_a e := Finset.subset_insert p_a e
            have h2 : e ⊆ insert p_b e := Finset.subset_insert p_b e
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
              h1, h2, decide_true, ↓reduceIte,
              hNone cs (fun s' hs' => hL_c s' (List.mem_cons_of_mem e hs')) hs_not_cs]
          · have hes : e ≠ s := fun h => hs_not_cs (h ▸ he_cs)
            have h1 : ¬ (e ⊆ insert p_a s) :=
              fun h => hes ((hSubInsertEq he_card (hL_c s List.mem_cons_self) hpa_e).mp h)
            have h2 : ¬ (e ⊆ insert p_b s) :=
              fun h => hes ((hSubInsertEq he_card (hL_c s List.mem_cons_self) hpb_e).mp h)
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
              h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ih hcs_nd (fun s' hs' => hL_c s' (List.mem_cons_of_mem s hs')) he_cs
      rw [hOne C hC_nd (fun s hs => (hC_s s hs).1) he_C]
      rfl
    have hMultPoleA : ∀ u ∈ V_C,
        (tris_susp.filter (fun f => decide (({p_a, u} : Finset (Fin m)) ⊆ f))).length = 2 := by
      intro u hu_VC
      obtain ⟨hu_ne_pa, _⟩ := hVC_ne_poles u hu_VC
      have hGen : ∀ L : List (Finset (Fin m)),
          (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) →
          ((L.flatMap (fun s => [insert p_a s, insert p_b s])).filter
            (fun f => decide (({p_a, u} : Finset (Fin m)) ⊆ f))).length =
            (L.filter (fun s => decide (u ∈ s))).length := by
        intro L hPoles
        induction L with
        | nil => rfl
        | cons s cs ih =>
          obtain ⟨hpa_s, _⟩ := hPoles s List.mem_cons_self
          have hSubA : ({p_a, u} : Finset (Fin m)) ⊆ insert p_a s ↔ u ∈ s := by
            constructor
            · intro hsub
              have hu_mem : u ∈ insert p_a s := hsub (by simp)
              rcases Finset.mem_insert.mp hu_mem with rfl | hus
              · exact False.elim (hu_ne_pa rfl)
              · exact hus
            · intro hus
              exact Finset.insert_subset_iff.mpr
                ⟨Finset.mem_insert_self p_a s,
                 Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hus)⟩
          have hNotSubB : ¬ (({p_a, u} : Finset (Fin m)) ⊆ insert p_b s) := by
            intro hsub
            have hpa_mem : p_a ∈ insert p_b s := hsub (Finset.mem_insert_self p_a {u})
            rcases Finset.mem_insert.mp hpa_mem with h1 | h2
            · exact hp_ne h1
            · exact hpa_s h2
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
            hSubA, hNotSubB, decide_false, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;>
            simp [ih (fun s' hs' => hPoles s' (List.mem_cons_of_mem s hs'))]
      dsimp only [tris_susp]
      rw [hGen C (fun s hs => (hC_s s hs).2)]
      exact hDeg2_C u hu_VC
    have hMultPoleB : ∀ u ∈ V_C,
        (tris_susp.filter (fun f => decide (({p_b, u} : Finset (Fin m)) ⊆ f))).length = 2 := by
      intro u hu_VC
      obtain ⟨_, hu_ne_pb⟩ := hVC_ne_poles u hu_VC
      have hGen : ∀ L : List (Finset (Fin m)),
          (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) →
          ((L.flatMap (fun s => [insert p_a s, insert p_b s])).filter
            (fun f => decide (({p_b, u} : Finset (Fin m)) ⊆ f))).length =
            (L.filter (fun s => decide (u ∈ s))).length := by
        intro L hPoles
        induction L with
        | nil => rfl
        | cons s cs ih =>
          obtain ⟨_, hpb_s⟩ := hPoles s List.mem_cons_self
          have hNotSubA : ¬ (({p_b, u} : Finset (Fin m)) ⊆ insert p_a s) := by
            intro hsub
            have hpb_mem : p_b ∈ insert p_a s := hsub (Finset.mem_insert_self p_b {u})
            rcases Finset.mem_insert.mp hpb_mem with h1 | h2
            · exact hp_ne h1.symm
            · exact hpb_s h2
          have hSubB : ({p_b, u} : Finset (Fin m)) ⊆ insert p_b s ↔ u ∈ s := by
            constructor
            · intro hsub
              have hu_mem : u ∈ insert p_b s := hsub (by simp)
              rcases Finset.mem_insert.mp hu_mem with rfl | hus
              · exact False.elim (hu_ne_pb rfl)
              · exact hus
            · intro hus
              exact Finset.insert_subset_iff.mpr
                ⟨Finset.mem_insert_self p_b s,
                 Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hus)⟩
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
            hNotSubA, hSubB, decide_false, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;>
            simp [ih (fun s' hs' => hPoles s' (List.mem_cons_of_mem s hs'))]
      dsimp only [tris_susp]
      rw [hGen C (fun s hs => (hC_s s hs).2)]
      exact hDeg2_C u hu_VC
    have hEdgesCard : (surf2Edges m tris_susp).card = 3 * C.length := by
      have hDisj1 : Disjoint E_eq E_a := by
        rw [Finset.disjoint_left]
        intro e he_eq he_a
        have he_C : e ∈ C := List.mem_toFinset.mp he_eq
        rcases Finset.mem_image.mp he_a with ⟨u, _, rfl⟩
        exact (hC_s _ he_C).2.1 (Finset.mem_insert_self p_a {u})
      have hDisj2 : Disjoint (E_eq ∪ E_a) E_b := by
        rw [Finset.disjoint_left]
        intro e he_union he_b
        rcases Finset.mem_image.mp he_b with ⟨u, _, rfl⟩
        have hpb_mem : p_b ∈ ({p_b, u} : Finset (Fin m)) := Finset.mem_insert_self p_b {u}
        rcases Finset.mem_union.mp he_union with he_eq | he_a
        · exact (hC_s _ (List.mem_toFinset.mp he_eq)).2.2 hpb_mem
        · rcases Finset.mem_image.mp he_a with ⟨w, hw_VC, hEq⟩
          rw [← hEq] at hpb_mem
          rcases Finset.mem_insert.mp hpb_mem with h1 | h2
          · exact hp_ne h1.symm
          · exact (hVC_ne_poles w hw_VC).2 (Finset.mem_singleton.mp h2).symm
      have hCardEq : E_eq.card = C.length := List.toFinset_card_of_nodup hC_nd
      have hCardA : E_a.card = C.length := by
        dsimp only [E_a]
        rw [Finset.card_image_of_injOn]
        · exact hVC_card
        · intro u₁ hu₁ u₂ _ hEq
          dsimp only at hEq
          have hu₁_ne : u₁ ≠ p_a := (hVC_ne_poles u₁ hu₁).1
          have hmem : u₁ ∈ ({p_a, u₂} : Finset (Fin m)) := by
            rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact False.elim (hu₁_ne h1)
          · exact Finset.mem_singleton.mp h2
      have hCardB : E_b.card = C.length := by
        dsimp only [E_b]
        rw [Finset.card_image_of_injOn]
        · exact hVC_card
        · intro u₁ hu₁ u₂ _ hEq
          dsimp only at hEq
          have hu₁_ne : u₁ ≠ p_b := (hVC_ne_poles u₁ hu₁).2
          have hmem : u₁ ∈ ({p_b, u₂} : Finset (Fin m)) := by
            rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact False.elim (hu₁_ne h1)
          · exact Finset.mem_singleton.mp h2
      rw [hEdgesEq, Finset.card_union_of_disjoint hDisj2,
        Finset.card_union_of_disjoint hDisj1, hCardEq, hCardA, hCardB]
      omega
    
    have hVertexLinks : ∀ v ∈ surf2Verts m tris_susp,
        let lkEdges := (tris_susp.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro v hv
      rw [hVertsEq] at hv
      simp only [Finset.mem_insert] at hv
      rcases hv with hva | hvb | hv_VC
      · 
        rw [hva]
        have hPoleLk_a : (tris_susp.filter (fun f => decide (p_a ∈ f))).map (fun f => f \ {p_a}) = C := by
          dsimp only [tris_susp]
          have hGen : ∀ L : List (Finset (Fin m)),
              (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) →
              ((L.flatMap (fun s => [insert p_a s, insert p_b s])).filter
                (fun f => decide (p_a ∈ f))).map (fun f => f \ {p_a}) = L := by
            intro L hPoles
            induction L with
            | nil => rfl
            | cons s cs ih =>
              obtain ⟨hpa_s, _⟩ := hPoles s List.mem_cons_self
              have hIn : p_a ∈ insert p_a s := Finset.mem_insert_self p_a s
              have hNot : p_a ∉ insert p_b s := by
                simp only [Finset.mem_insert, hp_ne, hpa_s, or_self, not_false_eq_true]
              have hSdiff : insert p_a s \ {p_a} = s := by
                rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hpa_s]
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
                hIn, hNot, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, hSdiff,
                ih (fun s' hs' => hPoles s' (List.mem_cons_of_mem s hs'))]
          exact hGen C (fun s hs => (hC_s s hs).2)
        dsimp only
        rw [hPoleLk_a]
        exact ⟨hConn_C, hDeg2_C⟩
      · 
        rw [hvb]
        have hPoleLk_b : (tris_susp.filter (fun f => decide (p_b ∈ f))).map (fun f => f \ {p_b}) = C := by
          dsimp only [tris_susp]
          have hGen : ∀ L : List (Finset (Fin m)),
              (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) →
              ((L.flatMap (fun s => [insert p_a s, insert p_b s])).filter
                (fun f => decide (p_b ∈ f))).map (fun f => f \ {p_b}) = L := by
            intro L hPoles
            induction L with
            | nil => rfl
            | cons s cs ih =>
              obtain ⟨_, hpb_s⟩ := hPoles s List.mem_cons_self
              have hNot : p_b ∉ insert p_a s := by
                simp only [Finset.mem_insert, hp_ne.symm, hpb_s, or_self, not_false_eq_true]
              have hIn : p_b ∈ insert p_b s := Finset.mem_insert_self p_b s
              have hSdiff : insert p_b s \ {p_b} = s := by
                rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hpb_s]
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
                hNot, hIn, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, hSdiff,
                ih (fun s' hs' => hPoles s' (List.mem_cons_of_mem s hs'))]
          exact hGen C (fun s hs => (hC_s s hs).2)
        dsimp only
        rw [hPoleLk_b]
        exact ⟨hConn_C, hDeg2_C⟩
      · 
        obtain ⟨hv_ne_pa, hv_ne_pb⟩ := hVC_ne_poles v hv_VC
        have hFiltEq : tris_susp.filter (fun f => decide (v ∈ f)) =
            (C.filter (fun s => decide (v ∈ s))).flatMap (fun s => [insert p_a s, insert p_b s]) := by
          dsimp only [tris_susp]
          have hGen : ∀ L : List (Finset (Fin m)),
              (L.flatMap (fun s => [insert p_a s, insert p_b s])).filter (fun f => decide (v ∈ f)) =
                (L.filter (fun s => decide (v ∈ s))).flatMap (fun s => [insert p_a s, insert p_b s]) := by
            intro L
            induction L with
            | nil => rfl
            | cons s cs ih =>
              have hInA : v ∈ insert p_a s ↔ v ∈ s := by
                simp [Finset.mem_insert, hv_ne_pa]
              have hInB : v ∈ insert p_b s ↔ v ∈ s := by
                simp [Finset.mem_insert, hv_ne_pb]
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
                hInA, hInB]
              split_ifs <;> simp [ih]
          exact hGen C
        obtain ⟨s₁, s₂, hLv⟩ := List.length_eq_two.mp (hDeg2_C v hv_VC)
        have hLv_nd : [s₁, s₂].Nodup := by
          rw [← hLv]
          exact hC_nd.filter _
        have hs12_ne : s₁ ≠ s₂ := by
          rw [List.nodup_cons] at hLv_nd
          exact fun h => hLv_nd.1 (by simp [h])
        have hs₁_mem_f : s₁ ∈ C.filter (fun s => decide (v ∈ s)) := by rw [hLv]; simp
        have hs₂_mem_f : s₂ ∈ C.filter (fun s => decide (v ∈ s)) := by rw [hLv]; simp
        obtain ⟨hs₁_C, hvs₁⟩ : s₁ ∈ C ∧ v ∈ s₁ := by simpa using List.mem_filter.mp hs₁_mem_f
        obtain ⟨hs₂_C, hvs₂⟩ : s₂ ∈ C ∧ v ∈ s₂ := by simpa using List.mem_filter.mp hs₂_mem_f
        have hCard1_er : (s₁.erase v).card = 1 := by
          rw [Finset.card_erase_of_mem hvs₁, (hC_s s₁ hs₁_C).1]
        have hCard2_er : (s₂.erase v).card = 1 := by
          rw [Finset.card_erase_of_mem hvs₂, (hC_s s₂ hs₂_C).1]
        rcases Finset.card_eq_one.mp hCard1_er with ⟨w₁, hw₁_eq⟩
        rcases Finset.card_eq_one.mp hCard2_er with ⟨w₂, hw₂_eq⟩
        have hw₁_er : w₁ ∈ s₁.erase v := by rw [hw₁_eq]; exact Finset.mem_singleton_self w₁
        have hw₂_er : w₂ ∈ s₂.erase v := by rw [hw₂_eq]; exact Finset.mem_singleton_self w₂
        have hw₁_ne_v : w₁ ≠ v := Finset.ne_of_mem_erase hw₁_er
        have hw₂_ne_v : w₂ ≠ v := Finset.ne_of_mem_erase hw₂_er
        have hw₁_in_s₁ : w₁ ∈ s₁ := Finset.mem_of_mem_erase hw₁_er
        have hw₂_in_s₂ : w₂ ∈ s₂ := Finset.mem_of_mem_erase hw₂_er
        have hs₁_pair : s₁ = {v, w₁} := by rw [← Finset.insert_erase hvs₁, hw₁_eq]
        have hs₂_pair : s₂ = {v, w₂} := by rw [← Finset.insert_erase hvs₂, hw₂_eq]
        
        have hpa_ne_w1 : p_a ≠ w₁ := fun h => (hC_s s₁ hs₁_C).2.1 (h ▸ hw₁_in_s₁)
        have hpb_ne_w1 : p_b ≠ w₁ := fun h => (hC_s s₁ hs₁_C).2.2 (h ▸ hw₁_in_s₁)
        have hpa_ne_w2 : p_a ≠ w₂ := fun h => (hC_s s₂ hs₂_C).2.1 (h ▸ hw₂_in_s₂)
        have hpb_ne_w2 : p_b ≠ w₂ := fun h => (hC_s s₂ hs₂_C).2.2 (h ▸ hw₂_in_s₂)
        have hw1_ne_w2 : w₁ ≠ w₂ := fun h => hs12_ne (by rw [hs₁_pair, hs₂_pair, h])
        have hSdiffPair : ∀ (p w : Fin m), p ≠ v → w ≠ v →
            insert p ({v, w} : Finset (Fin m)) \ {v} = {p, w} := by
          intro p w hpv hwv
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hxv⟩
            · exact Or.inl rfl
            · exact False.elim (hxv rfl)
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hpv⟩
            · exact ⟨Or.inr (Or.inr rfl), hwv⟩
        have hLkEdges4 : (tris_susp.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}) =
            [{p_a, w₁}, {p_b, w₁}, {p_a, w₂}, {p_b, w₂}] := by
          rw [hFiltEq, hLv, hs₁_pair, hs₂_pair]
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.map_cons, List.map_nil,
            hSdiffPair p_a w₁ hv_ne_pa.symm hw₁_ne_v,
            hSdiffPair p_b w₁ hv_ne_pb.symm hw₁_ne_v,
            hSdiffPair p_a w₂ hv_ne_pa.symm hw₂_ne_v,
            hSdiffPair p_b w₂ hv_ne_pb.symm hw₂_ne_v]
        dsimp only
        rw [hLkEdges4]
        let C4 : List (Finset (Fin m)) := [{p_a, w₁}, {p_b, w₁}, {p_a, w₂}, {p_b, w₂}]
        change IsSimpleGraphConn (Finset.univ.filter (fun u => ∃ s ∈ C4, u ∈ s)) C4 ∧
          ∀ u ∈ Finset.univ.filter (fun u => ∃ s ∈ C4, u ∈ s),
            (C4.filter (fun s => decide (u ∈ s))).length = 2
        have hLkVerts4 : Finset.univ.filter (fun u : Fin m => ∃ s ∈ C4, u ∈ s) =
            ({p_a, p_b, w₁, w₂} : Finset (Fin m)) := by
          ext u
          simp only [C4, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
            List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨s, (hs1 | hs2 | hs3 | hs4), hu⟩
            · rw [hs1] at hu
              rcases Finset.mem_insert.mp hu with hua | hu'
              · exact Or.inl hua
              · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp hu')))
            · rw [hs2] at hu
              rcases Finset.mem_insert.mp hu with hub | hu'
              · exact Or.inr (Or.inl hub)
              · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp hu')))
            · rw [hs3] at hu
              rcases Finset.mem_insert.mp hu with hua | hu'
              · exact Or.inl hua
              · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hu')))
            · rw [hs4] at hu
              rcases Finset.mem_insert.mp hu with hub | hu'
              · exact Or.inr (Or.inl hub)
              · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hu')))
          · rintro (hua | hub | hu1 | hu2)
            · rw [hua]; exact ⟨{p_a, w₁}, Or.inl rfl, Finset.mem_insert_self _ _⟩
            · rw [hub]; exact ⟨{p_b, w₁}, Or.inr (Or.inl rfl), Finset.mem_insert_self _ _⟩
            · rw [hu1]; exact ⟨{p_a, w₁}, Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            · rw [hu2]; exact ⟨{p_a, w₂}, Or.inr (Or.inr (Or.inl rfl)),
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        rw [hLkVerts4]
        refine ⟨⟨⟨p_a, by simp⟩, ?_⟩, ?_⟩
        · let Adj4 : Fin m → Fin m → Prop := fun x y => ∃ s ∈ C4, x ∈ s ∧ y ∈ s
          have hToPa4 : ∀ x ∈ ({p_a, p_b, w₁, w₂} : Finset (Fin m)),
              Relation.ReflTransGen Adj4 x p_a ∧ Relation.ReflTransGen Adj4 p_a x := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            have he1 : ({p_a, w₁} : Finset (Fin m)) ∈ C4 := by simp [C4]
            have he2 : ({p_b, w₁} : Finset (Fin m)) ∈ C4 := by simp [C4]
            have he3 : ({p_a, w₂} : Finset (Fin m)) ∈ C4 := by simp [C4]
            rcases hx with hxa | hxb | hx1 | hx2
            · rw [hxa]
              exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
            · rw [hxb]
              have h1 : Relation.ReflTransGen Adj4 p_b w₁ :=
                Relation.ReflTransGen.single ⟨{p_b, w₁}, he2, by simp, by simp⟩
              have h2 : Relation.ReflTransGen Adj4 w₁ p_a :=
                Relation.ReflTransGen.single ⟨{p_a, w₁}, he1, by simp, by simp⟩
              have h3 : Relation.ReflTransGen Adj4 p_a w₁ :=
                Relation.ReflTransGen.single ⟨{p_a, w₁}, he1, by simp, by simp⟩
              have h4 : Relation.ReflTransGen Adj4 w₁ p_b :=
                Relation.ReflTransGen.single ⟨{p_b, w₁}, he2, by simp, by simp⟩
              exact ⟨h1.trans h2, h3.trans h4⟩
            · rw [hx1]
              exact ⟨Relation.ReflTransGen.single ⟨{p_a, w₁}, he1, by simp, by simp⟩,
                Relation.ReflTransGen.single ⟨{p_a, w₁}, he1, by simp, by simp⟩⟩
            · rw [hx2]
              exact ⟨Relation.ReflTransGen.single ⟨{p_a, w₂}, he3, by simp, by simp⟩,
                Relation.ReflTransGen.single ⟨{p_a, w₂}, he3, by simp, by simp⟩⟩
          intro x hx y hy
          exact (hToPa4 x hx).1.trans (hToPa4 y hy).2
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with hua | hub | hu1 | hu2
          · rw [hua]; simp [C4, hp_ne, hpa_ne_w1, hpa_ne_w2]
          · rw [hub]; simp [C4, hp_ne.symm, hpb_ne_w1, hpb_ne_w2]
          · rw [hu1]; simp [C4, hpa_ne_w1.symm, hpb_ne_w1.symm, hw1_ne_w2]
          · rw [hu2]; simp [C4, hpa_ne_w2.symm, hpb_ne_w2.symm, hw1_ne_w2.symm]
    refine ⟨⟨hTrisNe, hTrisNd, hTrisCard3, ?_, hVertexLinks⟩, hGlobalConn, ?_⟩
    · intro e he
      rw [hEdgesEq] at he
      simp only [E_eq, E_a, E_b, Finset.mem_union, List.mem_toFinset, Finset.mem_image] at he
      rcases he with ((he_C | ⟨u, hu_VC, rfl⟩) | ⟨u, hu_VC, rfl⟩)
      · exact hMultEq e he_C
      · exact hMultPoleA u hu_VC
      · exact hMultPoleB u hu_VC
    · rw [hVertsCard, hEdgesCard, hTrisLen]
      omega


theorem fc1imb_surf2_interior_edge_subdiv : ∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y : Fin n),
      x ≠ y →
      (tris.filter (fun f => decide ({x, y} ⊆ f))).length = 2 →
      let tris' := tris.flatMap (fun f =>
        if x ∈ f ∧ y ∈ f then
          [f.image (fc1iRepVert y), f.image (fc1iRepVert x)]
        else
          [f.image Fin.castSucc])
      ((IsClosedCombSurf2 n tris ∧
        IsSimpleGraphConn (surf2Verts n tris) tris ∧
        ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
        IsClosedCombSurf2 (n + 1) tris' ∧
        IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' ∧
        ((surf2Verts (n + 1) tris').card : ℤ) - ((surf2Edges (n + 1) tris').card : ℤ) +
          (tris'.length : ℤ) = 2) ∧
      (IsCombDisk2 n tris →
        IsCombDisk2 (n + 1) tris' ∧
        ∀ e' : Finset (Fin (n + 1)),
          e' ∈ surf2BdryEdges (n + 1) tris' ↔
            ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc) :=
by
  intro n tris x y hxy hMult2
  dsimp only
  let m : Fin (n + 1) := Fin.last n
  let x' : Fin (n + 1) := Fin.castSucc x
  let y' : Fin (n + 1) := Fin.castSucc y
  let emit : Finset (Fin n) → List (Finset (Fin (n + 1))) := fun f =>
    if x ∈ f ∧ y ∈ f then
      [f.image (fc1iRepVert y), f.image (fc1iRepVert x)]
    else
      [f.image Fin.castSucc]
  set tris' : List (Finset (Fin (n + 1))) := tris.flatMap emit

  
  have hCast_ne_m : ∀ u : Fin n, Fin.castSucc u ≠ m := Fin.castSucc_ne_last
  have hm_ne_cast : ∀ u : Fin n, m ≠ Fin.castSucc u := fun u h => Fin.castSucc_ne_last u h.symm
  have hInj_cast : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) :=
    Fin.castSucc_injective n

  have hSymmWalk : ∀ {α : Type} {R : α → α → Prop},
      (∀ a b, R a b → R b a) →
      ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro α R hsymm a b hw
    induction hw using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep _ ih => exact ih.tail (hsymm _ _ hstep)

  have hSum21 : ∀ {α : Type} (L : List α) (p : α → Bool) (g : α → ℕ),
      (∀ a ∈ L, g a = if p a then 2 else 1) →
      (L.map g).sum = L.length + (L.filter p).length := by
    intro α L p g hg
    induction L with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, hg a List.mem_cons_self,
        ih (fun b hb => hg b (List.mem_cons_of_mem a hb)), List.length_cons, List.filter_cons]
      cases p a
      · simp; omega
      · simp; omega

  have hSum10 : ∀ {α : Type} (L : List α) (p : α → Bool) (g : α → ℕ),
      (∀ a ∈ L, g a = if p a then 1 else 0) →
      (L.map g).sum = (L.filter p).length := by
    intro α L p g hg
    induction L with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, hg a List.mem_cons_self,
        ih (fun b hb => hg b (List.mem_cons_of_mem a hb)), List.filter_cons]
      cases p a
      · simp
      · simp; omega

  have hFlatFilter : ∀ {α β : Type} (L : List α) (p : α → Bool) (H G : α → List β),
      (∀ a ∈ L, H a = if p a then G a else []) →
      L.flatMap H = (L.filter p).flatMap G := by
    intro α β L p H G hHG
    induction L with
    | nil => rfl
    | cons a as ih =>
      rw [List.flatMap_cons, hHG a List.mem_cons_self,
        ih (fun b hb => hHG b (List.mem_cons_of_mem a hb)), List.filter_cons]
      cases p a <;> simp

  have hFilterEqNodup : ∀ {α : Type} [DecidableEq α] (L : List α) (a : α),
      L.Nodup → a ∈ L → L.filter (fun b => decide (b = a)) = [a] := by
    intro α _ L a hnd ha
    induction L with
    | nil => cases ha
    | cons b bs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hb_not, hbs_nd⟩
      rw [List.filter_cons]
      rcases List.mem_cons.mp ha with hab | hbs
      · have hba : b = a := hab.symm
        simp only [hba, decide_true, ↓reduceIte]
        have htail : bs.filter (fun c => decide (c = a)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc
          simp only [decide_eq_true_eq]
          intro hca
          exact hb_not (hba.symm ▸ hca ▸ hc)
        rw [htail]
      · have hba : b ≠ a := fun hEq => hb_not (hEq ▸ hbs)
        simp only [hba, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih hbs_nd hbs

  have hTriSdiff3 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      a ≠ c → b ≠ c → ({a, b, c} : Finset α) \ {c} = {a, b} := by
    intro α _ a b c hac hbc
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hac⟩
      · exact ⟨Or.inr (Or.inl rfl), hbc⟩

  have hFilterLen1 : ∀ {α : Type} (s₁ : α) (p : α → Bool),
      ([s₁].filter p).length = if p s₁ then 1 else 0 := by
    intro α s₁ p
    rw [List.filter_cons, List.filter_nil]
    cases p s₁ <;> rfl

  have hFilterLen2 : ∀ {α : Type} (s₁ s₂ : α) (p : α → Bool),
      ([s₁, s₂].filter p).length = (if p s₁ then 1 else 0) + (if p s₂ then 1 else 0) := by
    intro α s₁ s₂ p
    rw [List.filter_cons, List.filter_cons, List.filter_nil]
    cases p s₁ <;> cases p s₂ <;> rfl

  have hFilterLen4 : ∀ {α : Type} (s₁ s₂ s₃ s₄ : α) (p : α → Bool),
      ([s₁, s₂, s₃, s₄].filter p).length =
        (if p s₁ then 1 else 0) + (if p s₂ then 1 else 0) +
        (if p s₃ then 1 else 0) + (if p s₄ then 1 else 0) := by
    intro α s₁ s₂ s₃ s₄ p
    rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons, List.filter_nil]
    cases p s₁ <;> cases p s₂ <;> cases p s₃ <;> cases p s₄ <;> rfl

  have hFltMem1_pos : ∀ (v' : Fin (n + 1)) (s₁ : Finset (Fin (n + 1))),
      v' ∈ s₁ → [s₁].filter (fun f' => decide (v' ∈ f')) = [s₁] := by
    intro v' s₁ h1
    rw [List.filter_cons, List.filter_nil, decide_eq_true h1]; rfl

  have hFltMem2_both : ∀ (v' : Fin (n + 1)) (s₁ s₂ : Finset (Fin (n + 1))),
      v' ∈ s₁ → v' ∈ s₂ → [s₁, s₂].filter (fun f' => decide (v' ∈ f')) = [s₁, s₂] := by
    intro v' s₁ s₂ h1 h2
    rw [List.filter_cons, List.filter_cons, List.filter_nil,
      decide_eq_true h1, decide_eq_true h2]; rfl

  have hFltMem2_fst : ∀ (v' : Fin (n + 1)) (s₁ s₂ : Finset (Fin (n + 1))),
      v' ∈ s₁ → v' ∉ s₂ → [s₁, s₂].filter (fun f' => decide (v' ∈ f')) = [s₁] := by
    intro v' s₁ s₂ h1 h2
    rw [List.filter_cons, List.filter_cons, List.filter_nil,
      decide_eq_true h1, decide_eq_false h2]; rfl

  have hFltMem2_snd : ∀ (v' : Fin (n + 1)) (s₁ s₂ : Finset (Fin (n + 1))),
      v' ∉ s₁ → v' ∈ s₂ → [s₁, s₂].filter (fun f' => decide (v' ∈ f')) = [s₂] := by
    intro v' s₁ s₂ h1 h2
    rw [List.filter_cons, List.filter_cons, List.filter_nil,
      decide_eq_false h1, decide_eq_true h2]; rfl

  have hFlatSingletonEqMap : ∀ {α β : Type} (L : List α) (h : α → β),
      L.flatMap (fun a => [h a]) = L.map h := by
    intro α β L h
    induction L with
    | nil => rfl
    | cons a as ih => simp [ih]

  
  have hInj_rep : ∀ t : Fin n, Function.Injective (fc1iRepVert t) := by
    intro t a b hEq
    unfold fc1iRepVert at hEq
    split_ifs at hEq with ha hb hb
    · rw [ha, hb]
    · exact absurd hEq.symm (Fin.castSucc_ne_last b)
    · exact absurd hEq (Fin.castSucc_ne_last a)
    · exact Fin.castSucc_inj.mp hEq

  have hImgSdiff : ∀ (g : Fin n → Fin (n + 1)), Function.Injective g →
      ∀ (f : Finset (Fin n)) (v : Fin n), (f.image g) \ {g v} = (f \ {v}).image g := by
    intro g hg f v
    rw [Finset.image_sdiff f {v} hg, Finset.image_singleton]

  have hMem_last_rep : ∀ (t : Fin n) (f : Finset (Fin n)),
      m ∈ f.image (fc1iRepVert t) ↔ t ∈ f := by
    intro t f
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, hEq⟩
      unfold fc1iRepVert at hEq
      split_ifs at hEq with hut
      · exact hut ▸ hu
      · exact absurd hEq (hCast_ne_m u)
    · intro ht
      exact ⟨t, ht, by simp [fc1iRepVert, m]⟩

  have hNotMem_last_cast : ∀ (f : Finset (Fin n)), m ∉ f.image Fin.castSucc := by
    intro f hm
    rcases Finset.mem_image.mp hm with ⟨u, _, hEq⟩
    exact hCast_ne_m u hEq

  have hMem_cast_rep : ∀ (t u : Fin n) (f : Finset (Fin n)),
      Fin.castSucc u ∈ f.image (fc1iRepVert t) ↔ (u ≠ t ∧ u ∈ f) := by
    intro t u f
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hEq⟩
      unfold fc1iRepVert at hEq
      split_ifs at hEq with hwt
      · exact absurd hEq.symm (hCast_ne_m u)
      · have hwu : w = u := Fin.castSucc_inj.mp hEq
        exact ⟨hwu ▸ hwt, hwu ▸ hw⟩
    · rintro ⟨hut, hu⟩
      exact ⟨u, hu, by simp [fc1iRepVert, hut]⟩

  have hSub_cast_rep : ∀ (t : Fin n) (e f : Finset (Fin n)),
      e.image Fin.castSucc ⊆ f.image (fc1iRepVert t) ↔ (t ∉ e ∧ e ⊆ f) := by
    intro t e f
    rw [Finset.subset_iff]
    constructor
    · intro h
      refine ⟨fun hte => ?_, fun u hu => ?_⟩
      · exact ((hMem_cast_rep t t f).mp (h (Finset.mem_image_of_mem Fin.castSucc hte))).1 rfl
      · exact ((hMem_cast_rep t u f).mp (h (Finset.mem_image_of_mem Fin.castSucc hu))).2
    · rintro ⟨ht, hef⟩ v' hv'
      rcases Finset.mem_image.mp hv' with ⟨u, hu, rfl⟩
      exact (hMem_cast_rep t u f).mpr ⟨fun hEq => ht (hEq ▸ hu), hef hu⟩

  have hPairSubIff : ∀ (f : Finset (Fin n)), ({x, y} : Finset (Fin n)) ⊆ f ↔ (x ∈ f ∧ y ∈ f) := by
    intro f
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]

  
  have hPillar1 : tris.Nodup → (∀ f ∈ tris, f.card = 3) →
      tris' ≠ [] ∧
      tris'.Nodup ∧
      (∀ f' ∈ tris', f'.card = 3) ∧
      tris'.length = tris.length + 2 ∧
      surf2Verts (n + 1) tris' = insert m ((surf2Verts n tris).image Fin.castSucc) ∧
      (surf2Verts (n + 1) tris').card = (surf2Verts n tris).card + 1 ∧
      (IsSimpleGraphConn (surf2Verts n tris) tris →
        IsSimpleGraphConn (surf2Verts (n + 1) tris') tris') ∧
      ∃ z₁ z₂ : Fin n,
        z₁ ≠ z₂ ∧ z₁ ≠ x ∧ z₁ ≠ y ∧ z₂ ≠ x ∧ z₂ ≠ y ∧
        tris.filter (fun f => decide ({x, y} ⊆ f)) =
          [({x, y, z₁} : Finset (Fin n)), ({x, y, z₂} : Finset (Fin n))] := by
    intro hNodup hCard3
    have hUnpackTri : ∀ f ∈ tris, ({x, y} : Finset (Fin n)) ⊆ f →
        ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ f = {x, y, z} := by
      intro f hf hsub
      have hf3 : f.card = 3 := hCard3 f hf
      have hsdiff1 : (f \ {x, y}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hf3, Finset.card_pair hxy]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff1
      have hz_mem : z ∈ f \ {x, y} := hz_eq ▸ Finset.mem_singleton_self z
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
      have hunion : {z} ∪ ({x, y} : Finset (Fin n)) = f := by
        rw [← hz_eq]; exact Finset.sdiff_union_of_subset hsub
      refine ⟨z, hz_mem.2.1, hz_mem.2.2, ?_⟩
      rw [← hunion]
      ext u
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
    obtain ⟨f₁, f₂, hFilterPair⟩ := List.length_eq_two.mp hMult2
    have hFilterNodup : (tris.filter (fun f => decide ({x, y} ⊆ f))).Nodup := hNodup.filter _
    rw [hFilterPair] at hFilterNodup
    have hf12_ne : f₁ ≠ f₂ := fun hEq =>
      (List.nodup_cons.mp hFilterNodup).1 (hEq ▸ List.mem_cons_self)
    have hf₁_flt : f₁ ∈ tris.filter (fun f => decide ({x, y} ⊆ f)) := by
      rw [hFilterPair]; exact List.mem_cons_self
    have hf₂_flt : f₂ ∈ tris.filter (fun f => decide ({x, y} ⊆ f)) := by
      rw [hFilterPair]; exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨hf₁_tris, hf₁_dec⟩ := List.mem_filter.mp hf₁_flt
    obtain ⟨hf₂_tris, hf₂_dec⟩ := List.mem_filter.mp hf₂_flt
    obtain ⟨z₁, hz1x, hz1y, rfl⟩ := hUnpackTri f₁ hf₁_tris (of_decide_eq_true hf₁_dec)
    obtain ⟨z₂, hz2x, hz2y, rfl⟩ := hUnpackTri f₂ hf₂_tris (of_decide_eq_true hf₂_dec)
    have hz12 : z₁ ≠ z₂ := fun hEq => hf12_ne (hEq ▸ rfl)

    have hT1_mem : ({x, y, z₁} : Finset (Fin n)).image (fc1iRepVert y) ∈ tris' := by
      refine List.mem_flatMap.mpr ⟨{x, y, z₁}, hf₁_tris, ?_⟩
      have hc : x ∈ ({x, y, z₁} : Finset (Fin n)) ∧ y ∈ ({x, y, z₁} : Finset (Fin n)) :=
        ⟨by simp, by simp⟩
      dsimp only [emit]
      simp only [hc, and_self, ↓reduceIte, List.mem_cons, true_or]

    have hm_in_T1 : m ∈ ({x, y, z₁} : Finset (Fin n)).image (fc1iRepVert y) :=
      (hMem_last_rep y {x, y, z₁}).mpr (by simp)
    have hx'_in_T1 : x' ∈ ({x, y, z₁} : Finset (Fin n)).image (fc1iRepVert y) :=
      (hMem_cast_rep y x {x, y, z₁}).mpr ⟨hxy, by simp⟩

    have hNe' : tris' ≠ [] := List.ne_nil_of_mem hT1_mem

    have hCard3' : ∀ f' ∈ tris', f'.card = 3 := by
      intro f' hf'
      rcases List.mem_flatMap.mp hf' with ⟨f, hf, hf'_em⟩
      dsimp only [emit] at hf'_em
      split_ifs at hf'_em with hsplit
      · rcases List.mem_cons.mp hf'_em with rfl | hr
        · rw [Finset.card_image_of_injective f (hInj_rep y)]; exact hCard3 f hf
        · rcases List.mem_singleton.mp hr with rfl
          rw [Finset.card_image_of_injective f (hInj_rep x)]; exact hCard3 f hf
      · rcases List.mem_singleton.mp hf'_em with rfl
        rw [Finset.card_image_of_injective f hInj_cast]; exact hCard3 f hf

    have hLen' : tris'.length = tris.length + 2 := by
      dsimp only [tris']
      rw [List.length_flatMap]
      have hlen_each : ∀ f ∈ tris, (emit f).length = if decide ({x, y} ⊆ f) then 2 else 1 := by
        intro f _
        dsimp only [emit]
        by_cases hsub : ({x, y} : Finset (Fin n)) ⊆ f
        · have hxy_f : x ∈ f ∧ y ∈ f := (hPairSubIff f).mp hsub
          simp [hsub, hxy_f]
        · have hnxy_f : ¬ (x ∈ f ∧ y ∈ f) := fun h => hsub ((hPairSubIff f).mpr h)
          simp [hsub, hnxy_f]
      rw [hSum21 tris (fun f => decide ({x, y} ⊆ f)) (fun f => (emit f).length) hlen_each, hMult2]

    have hNodup' : tris'.Nodup := by
      dsimp only [tris']
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro f _
        dsimp only [emit]
        split_ifs with hsplit
        · rw [List.nodup_cons]
          refine ⟨?_, List.nodup_singleton _⟩
          rw [List.mem_singleton]
          intro hEq
          have hx_in1 : x' ∈ f.image (fc1iRepVert y) :=
            (hMem_cast_rep y x f).mpr ⟨hxy, hsplit.1⟩
          rw [hEq] at hx_in1
          exact ((hMem_cast_rep x x f).mp hx_in1).1 rfl
        · exact List.nodup_singleton _
      · refine hNodup.imp ?_
        intro fa fb hfab S hSa hSb
        have hm_iff : ∀ g : Finset (Fin n), S ∈ emit g → (m ∈ S ↔ (x ∈ g ∧ y ∈ g)) := by
          intro g hgS
          dsimp only [emit] at hgS
          split_ifs at hgS with hsg
          · rcases List.mem_cons.mp hgS with rfl | hr
            · exact ⟨fun _ => hsg, fun h => (hMem_last_rep y g).mpr h.2⟩
            · rcases List.mem_singleton.mp hr with rfl
              exact ⟨fun _ => hsg, fun h => (hMem_last_rep x g).mpr h.1⟩
          · rcases List.mem_singleton.mp hgS with rfl
            exact ⟨fun hmS => absurd hmS (hNotMem_last_cast g), fun h => absurd h hsg⟩
        by_cases hmS : m ∈ S
        · have hsa : x ∈ fa ∧ y ∈ fa := (hm_iff fa hSa).mp hmS
          have hsb : x ∈ fb ∧ y ∈ fb := (hm_iff fb hSb).mp hmS
          dsimp only [emit] at hSa hSb
          simp only [hsa, and_self, ↓reduceIte] at hSa
          simp only [hsb, and_self, ↓reduceIte] at hSb
          by_cases hxS : x' ∈ S
          · have hSa1 : S = fa.image (fc1iRepVert y) := by
              rcases List.mem_cons.mp hSa with rfl | hr
              · rfl
              · rcases List.mem_singleton.mp hr with rfl
                exact False.elim (((hMem_cast_rep x x fa).mp hxS).1 rfl)
            have hSb1 : S = fb.image (fc1iRepVert y) := by
              rcases List.mem_cons.mp hSb with rfl | hr
              · rfl
              · rcases List.mem_singleton.mp hr with rfl
                exact False.elim (((hMem_cast_rep x x fb).mp hxS).1 rfl)
            exact hfab (Finset.image_injective (hInj_rep y) (hSa1.symm.trans hSb1))
          · have hSa2 : S = fa.image (fc1iRepVert x) := by
              rcases List.mem_cons.mp hSa with rfl | hr
              · exact absurd ((hMem_cast_rep y x fa).mpr ⟨hxy, hsa.1⟩) hxS
              · exact List.mem_singleton.mp hr
            have hSb2 : S = fb.image (fc1iRepVert x) := by
              rcases List.mem_cons.mp hSb with rfl | hr
              · exact absurd ((hMem_cast_rep y x fb).mpr ⟨hxy, hsb.1⟩) hxS
              · exact List.mem_singleton.mp hr
            exact hfab (Finset.image_injective (hInj_rep x) (hSa2.symm.trans hSb2))
        · have hnsa : ¬ (x ∈ fa ∧ y ∈ fa) := fun h => hmS ((hm_iff fa hSa).mpr h)
          have hnsb : ¬ (x ∈ fb ∧ y ∈ fb) := fun h => hmS ((hm_iff fb hSb).mpr h)
          dsimp only [emit] at hSa hSb
          simp only [hnsa, ↓reduceIte, List.mem_singleton] at hSa
          simp only [hnsb, ↓reduceIte, List.mem_singleton] at hSb
          exact hfab (Finset.image_injective hInj_cast (hSa.symm.trans hSb))

    have hVertsEq' : surf2Verts (n + 1) tris' =
        insert m ((surf2Verts n tris).image Fin.castSucc) := by
      ext v'
      refine Fin.lastCases ?_ (fun u => ?_) v'
      · change m ∈ surf2Verts (n + 1) tris' ↔ m ∈ insert m ((surf2Verts n tris).image Fin.castSucc)
        simp only [Finset.mem_insert_self, iff_true, surf2Verts, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨_, hT1_mem, hm_in_T1⟩
      · simp only [surf2Verts, Finset.mem_insert, hCast_ne_m u, false_or,
          hInj_cast.mem_finset_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨f', hf', huf'⟩
          rcases List.mem_flatMap.mp hf' with ⟨f, hf, hf'_em⟩
          dsimp only [emit] at hf'_em
          split_ifs at hf'_em with hsplit
          · rcases List.mem_cons.mp hf'_em with rfl | hr
            · exact ⟨f, hf, ((hMem_cast_rep y u f).mp huf').2⟩
            · rcases List.mem_singleton.mp hr with rfl
              exact ⟨f, hf, ((hMem_cast_rep x u f).mp huf').2⟩
          · rcases List.mem_singleton.mp hf'_em with rfl
            exact ⟨f, hf, hInj_cast.mem_finset_image.mp huf'⟩
        · rintro ⟨f, hf, huf⟩
          by_cases hsplit : x ∈ f ∧ y ∈ f
          · by_cases huy : u = y
            · subst huy
              refine ⟨f.image (fc1iRepVert x), List.mem_flatMap.mpr ⟨f, hf, ?_⟩,
                (hMem_cast_rep x u f).mpr ⟨hxy.symm, huf⟩⟩
              dsimp only [emit]
              simp only [hsplit, and_self, ↓reduceIte]
              exact List.mem_cons_of_mem _ List.mem_cons_self
            · refine ⟨f.image (fc1iRepVert y), List.mem_flatMap.mpr ⟨f, hf, ?_⟩,
                (hMem_cast_rep y u f).mpr ⟨huy, huf⟩⟩
              dsimp only [emit]
              simp only [hsplit, and_self, ↓reduceIte]
              exact List.mem_cons_self
          · refine ⟨f.image Fin.castSucc, List.mem_flatMap.mpr ⟨f, hf, ?_⟩,
              Finset.mem_image_of_mem _ huf⟩
            dsimp only [emit]
            simp only [hsplit, ↓reduceIte, List.mem_singleton]

    have hVertsCard' : (surf2Verts (n + 1) tris').card = (surf2Verts n tris).card + 1 := by
      rw [hVertsEq', Finset.card_insert_of_notMem (hNotMem_last_cast _),
        Finset.card_image_of_injective _ hInj_cast]

    have hConnImp : IsSimpleGraphConn (surf2Verts n tris) tris →
        IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' := by
      intro hConn
      refine ⟨⟨m, by rw [hVertsEq']; exact Finset.mem_insert_self _ _⟩, ?_⟩
      let R : Fin n → Fin n → Prop := fun a b => ∃ f ∈ tris, a ∈ f ∧ b ∈ f
      let R' : Fin (n + 1) → Fin (n + 1) → Prop := fun p q => ∃ f' ∈ tris', p ∈ f' ∧ q ∈ f'
      have hR'_symm : ∀ p q, R' p q → R' q p := fun p q ⟨f', hf', hp, hq⟩ => ⟨f', hf', hq, hp⟩
      have hAdj_m : ∀ f ∈ tris, x ∈ f ∧ y ∈ f → ∀ u ∈ f, R' (Fin.castSucc u) m := by
        intro f hf hsplit u huf
        by_cases huy : u = y
        · subst huy
          refine ⟨f.image (fc1iRepVert x), List.mem_flatMap.mpr ⟨f, hf, ?_⟩,
            (hMem_cast_rep x u f).mpr ⟨hxy.symm, huf⟩, (hMem_last_rep x f).mpr hsplit.1⟩
          dsimp only [emit]; simp only [hsplit, and_self, ↓reduceIte]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · refine ⟨f.image (fc1iRepVert y), List.mem_flatMap.mpr ⟨f, hf, ?_⟩,
            (hMem_cast_rep y u f).mpr ⟨huy, huf⟩, (hMem_last_rep y f).mpr hsplit.2⟩
          dsimp only [emit]; simp only [hsplit, and_self, ↓reduceIte]
          exact List.mem_cons_self
      have hLiftStep : ∀ a b : Fin n, R a b →
          Relation.ReflTransGen R' (Fin.castSucc a) (Fin.castSucc b) := by
        rintro a b ⟨f, hf, ha, hb⟩
        by_cases hsplit : x ∈ f ∧ y ∈ f
        · exact (Relation.ReflTransGen.single (hAdj_m f hf hsplit a ha)).tail
            (hR'_symm _ _ (hAdj_m f hf hsplit b hb))
        · refine Relation.ReflTransGen.single ⟨f.image Fin.castSucc,
            List.mem_flatMap.mpr ⟨f, hf, ?_⟩,
            Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
          dsimp only [emit]; simp only [hsplit, ↓reduceIte, List.mem_singleton]
      have hLiftWalk : ∀ a b : Fin n, Relation.ReflTransGen R a b →
          Relation.ReflTransGen R' (Fin.castSucc a) (Fin.castSucc b) := by
        intro a b hw
        induction hw using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hstep _ ih => exact (hLiftStep _ _ hstep).trans ih
      have hx_verts : x ∈ surf2Verts n tris := by
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨{x, y, z₁}, hf₁_tris, by simp⟩
      have hm_x' : R' m x' := ⟨_, hT1_mem, hm_in_T1, hx'_in_T1⟩
      have hTo_x' : ∀ w' ∈ surf2Verts (n + 1) tris', Relation.ReflTransGen R' w' x' := by
        intro w' hw'
        rw [hVertsEq'] at hw'
        rcases Finset.mem_insert.mp hw' with rfl | hw'_img
        · exact Relation.ReflTransGen.single hm_x'
        · rcases Finset.mem_image.mp hw'_img with ⟨w, hw, rfl⟩
          exact hLiftWalk w x (hConn.2 w hw x hx_verts)
      intro u' hu' v' hv'
      exact (hTo_x' u' hu').trans (hSymmWalk hR'_symm v' x' (hTo_x' v' hv'))

    exact ⟨hNe', hNodup', hCard3', hLen', hVertsEq', hVertsCard', hConnImp,
      z₁, z₂, hz12, hz1x, hz1y, hz2x, hz2y, hFilterPair⟩

  
  have hPillar2 : ∀ (z₁ z₂ : Fin n),
      (∀ f ∈ tris, f.card = 3) →
      z₁ ≠ z₂ → z₁ ≠ x → z₁ ≠ y → z₂ ≠ x → z₂ ≠ y →
      tris.filter (fun f => decide ({x, y} ⊆ f)) =
        [({x, y, z₁} : Finset (Fin n)), ({x, y, z₂} : Finset (Fin n))] →
      (surf2Edges (n + 1) tris').card = (surf2Edges n tris).card + 3 ∧
      ((∀ e ∈ surf2Edges n tris, (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
        ∀ e' ∈ surf2Edges (n + 1) tris', (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2) ∧
      ((∀ e ∈ surf2Edges n tris,
          (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
        ∀ e' ∈ surf2Edges (n + 1) tris',
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 1 ∨
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2) ∧
      (∀ e' : Finset (Fin (n + 1)),
        e' ∈ surf2BdryEdges (n + 1) tris' ↔
          ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc) ∧
      ((∀ u : Fin n, (∃ e ∈ surf2BdryEdges n tris, u ∈ e) →
          ∀ v : Fin n, (∃ e ∈ surf2BdryEdges n tris, v ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges n tris, a ∈ e ∧ b ∈ e) u v) →
        ∀ u' : Fin (n + 1), (∃ e' ∈ surf2BdryEdges (n + 1) tris', u' ∈ e') →
          ∀ v' : Fin (n + 1), (∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
            Relation.ReflTransGen
              (fun a b => ∃ e' ∈ surf2BdryEdges (n + 1) tris', a ∈ e' ∧ b ∈ e') u' v') := by
    intro z₁ z₂ hCard3 hz12 hz1x hz1y hz2x hz2y hFilterPair
    let z₁' : Fin (n + 1) := Fin.castSucc z₁
    let z₂' : Fin (n + 1) := Fin.castSucc z₂

    have hf₁_flt : ({x, y, z₁} : Finset (Fin n)) ∈ tris.filter (fun f => decide ({x, y} ⊆ f)) := by
      rw [hFilterPair]; exact List.mem_cons_self
    have hf₁_tris : ({x, y, z₁} : Finset (Fin n)) ∈ tris := (List.mem_filter.mp hf₁_flt).1

    have hImgRepY_tri : ∀ z : Fin n, z ≠ y →
        ({x, y, z} : Finset (Fin n)).image (fc1iRepVert y) = {x', m, Fin.castSucc z} := by
      intro z hzy
      simp only [Finset.image_insert, Finset.image_singleton, fc1iRepVert, hxy, hzy, ↓reduceIte, x', m]
    have hImgRepX_tri : ∀ z : Fin n, z ≠ x →
        ({x, y, z} : Finset (Fin n)).image (fc1iRepVert x) = {m, y', Fin.castSucc z} := by
      intro z hzx
      simp only [Finset.image_insert, Finset.image_singleton, fc1iRepVert, hxy.symm, hzx, ↓reduceIte, y', m]

    have hEmit_z1 : emit {x, y, z₁} = [{x', m, z₁'}, {m, y', z₁'}] := by
      have hc : x ∈ ({x, y, z₁} : Finset (Fin n)) ∧ y ∈ ({x, y, z₁} : Finset (Fin n)) :=
        ⟨by simp, by simp⟩
      dsimp only [emit]
      simp only [hc, and_self, ↓reduceIte, hImgRepY_tri z₁ hz1y, hImgRepX_tri z₁ hz1x, z₁']
    have hEmit_z2 : emit {x, y, z₂} = [{x', m, z₂'}, {m, y', z₂'}] := by
      have hc : x ∈ ({x, y, z₂} : Finset (Fin n)) ∧ y ∈ ({x, y, z₂} : Finset (Fin n)) :=
        ⟨by simp, by simp⟩
      dsimp only [emit]
      simp only [hc, and_self, ↓reduceIte, hImgRepY_tri z₂ hz2y, hImgRepX_tri z₂ hz2x, z₂']

    have hNo_xy' : ∀ f' ∈ tris', ¬ (({x', y'} : Finset (Fin (n + 1))) ⊆ f') := by
      intro f' hf' hsub
      have hImgEq : ({x, y} : Finset (Fin n)).image Fin.castSucc = {x', y'} := by
        simp [Finset.image_insert, Finset.image_singleton, x', y']
      rw [← hImgEq] at hsub
      rcases List.mem_flatMap.mp hf' with ⟨f, _, hf'_em⟩
      dsimp only [emit] at hf'_em
      split_ifs at hf'_em with hsplit
      · rcases List.mem_cons.mp hf'_em with rfl | hr
        · exact ((hSub_cast_rep y {x, y} f).mp hsub).1 (by simp)
        · rcases List.mem_singleton.mp hr with rfl
          exact ((hSub_cast_rep x {x, y} f).mp hsub).1 (by simp)
      · rcases List.mem_singleton.mp hf'_em with rfl
        exact hsplit ((hPairSubIff f).mp ((Finset.image_subset_image_iff hInj_cast).mp hsub))

    have hOldMult : ∀ e : Finset (Fin n), e.card = 2 → e ≠ {x, y} →
        (tris'.filter (fun f' => decide (e.image Fin.castSucc ⊆ f'))).length =
          (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e he_card he_ne
      let e' := e.image Fin.castSucc
      change (List.filter (fun f' => decide (e' ⊆ f')) (List.flatMap emit tris)).length = _
      rw [List.filter_flatMap, List.length_flatMap]
      refine hSum10 tris (fun f => decide (e ⊆ f))
        (fun f => ((emit f).filter (fun f' => decide (e' ⊆ f'))).length) ?_
      intro f hf
      have hf3 : f.card = 3 := hCard3 f hf
      by_cases hsplit : x ∈ f ∧ y ∈ f
      · have hEm : emit f = [f.image (fc1iRepVert y), f.image (fc1iRepVert x)] := by
          dsimp only [emit]; simp only [hsplit, and_self, ↓reduceIte]
        rw [hEm, hFilterLen2]
        have hc1 : decide (e' ⊆ f.image (fc1iRepVert y)) = decide (y ∉ e ∧ e ⊆ f) :=
          decide_eq_decide.mpr (hSub_cast_rep y e f)
        have hc2 : decide (e' ⊆ f.image (fc1iRepVert x)) = decide (x ∉ e ∧ e ⊆ f) :=
          decide_eq_decide.mpr (hSub_cast_rep x e f)
        rw [hc1, hc2]
        by_cases hef : e ⊆ f
        · have hxy_sub : ({x, y} : Finset (Fin n)) ⊆ f := (hPairSubIff f).mpr hsplit
          have hnot_both_in : ¬ (x ∈ e ∧ y ∈ e) := by
            rintro ⟨hxe, hye⟩
            have hsub_xy : ({x, y} : Finset (Fin n)) ⊆ e := (hPairSubIff e).mpr ⟨hxe, hye⟩
            have hcard_xy : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
            exact he_ne (Finset.eq_of_subset_of_card_le hsub_xy (by omega)).symm
          have hnot_both_out : ¬ (x ∉ e ∧ y ∉ e) := by
            rintro ⟨hxne, hyne⟩
            have hsub_sd : e ⊆ f \ {x, y} := by
              rw [Finset.subset_sdiff]
              refine ⟨hef, Finset.disjoint_right.mpr ?_⟩
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu2
              · exact hxne
              · rw [Finset.mem_singleton.mp hu2]; exact hyne
            have hle : e.card ≤ (f \ {x, y}).card := Finset.card_le_card hsub_sd
            rw [Finset.card_sdiff_of_subset hxy_sub, hf3, Finset.card_pair hxy] at hle
            omega
          by_cases hye : y ∈ e
          · have hxne : x ∉ e := fun hxe => hnot_both_in ⟨hxe, hye⟩
            simp [hef, hye, hxne]
          · have hxe : x ∈ e := by
              by_contra hxne
              exact hnot_both_out ⟨hxne, hye⟩
            simp [hef, hye, hxe]
        · simp [hef]
      · have hEm : emit f = [f.image Fin.castSucc] := by
          dsimp only [emit]; simp only [hsplit, ↓reduceIte]
        rw [hEm, hFilterLen1]
        have hc0 : decide (e' ⊆ f.image Fin.castSucc) = decide (e ⊆ f) :=
          decide_eq_decide.mpr (Finset.image_subset_image_iff hInj_cast)
        rw [hc0]

    have hSpokeFilter : ∀ w : Fin n,
        let s_w : Finset (Fin (n + 1)) := {m, Fin.castSucc w}
        tris'.filter (fun f' => decide (s_w ⊆ f')) =
          ([{x', m, z₁'}, {m, y', z₁'}, {x', m, z₂'}, {m, y', z₂'}] :
            List (Finset (Fin (n + 1)))).filter (fun f' => decide (s_w ⊆ f')) := by
      intro w s_w
      change List.filter (fun f' => decide (s_w ⊆ f')) (List.flatMap emit tris) = _
      rw [List.filter_flatMap]
      have hEqFlat := hFlatFilter tris (fun f => decide ({x, y} ⊆ f))
        (fun f => (emit f).filter (fun f' => decide (s_w ⊆ f')))
        (fun f => (emit f).filter (fun f' => decide (s_w ⊆ f')))
        (fun f _ => by
          by_cases hsub : ({x, y} : Finset (Fin n)) ⊆ f
          · simp [hsub]
          · have hnxy : ¬ (x ∈ f ∧ y ∈ f) := fun h => hsub ((hPairSubIff f).mpr h)
            have hns : ¬ (s_w ⊆ f.image Fin.castSucc) := fun hs =>
              hNotMem_last_cast f (hs (Finset.mem_insert_self m _))
            dsimp only [emit]
            simp [hsub, hnxy, hns])
      rw [hEqFlat, hFilterPair, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hEmit_z1, hEmit_z2, ← List.filter_append]
      rfl

    have hSpokeSub3 : ∀ (w : Fin n) (a b : Fin (n + 1)),
        ({m, Fin.castSucc w} : Finset (Fin (n + 1))) ⊆ {a, m, b} ↔
          (Fin.castSucc w = a ∨ Fin.castSucc w = b) := by
      intro w a b
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      have hm_in : m ∈ ({a, m, b} : Finset (Fin (n + 1))) := by simp
      simp only [hm_in, true_and, Finset.mem_insert, Finset.mem_singleton, hCast_ne_m w, false_or]

    have hSpokeSub3' : ∀ (w : Fin n) (b c : Fin (n + 1)),
        ({m, Fin.castSucc w} : Finset (Fin (n + 1))) ⊆ {m, b, c} ↔
          (Fin.castSucc w = b ∨ Fin.castSucc w = c) := by
      intro w b c
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      have hm_in : m ∈ ({m, b, c} : Finset (Fin (n + 1))) := by simp
      simp only [hm_in, true_and, Finset.mem_insert, Finset.mem_singleton, hCast_ne_m w, false_or]

    have hSpokeMult : ∀ w : Fin n,
        let s_w : Finset (Fin (n + 1)) := {m, Fin.castSucc w}
        (w = x ∨ w = y ∨ w = z₁ ∨ w = z₂ →
          (tris'.filter (fun f' => decide (s_w ⊆ f'))).length = 2) ∧
        (w ≠ x ∧ w ≠ y ∧ w ≠ z₁ ∧ w ≠ z₂ →
          (tris'.filter (fun f' => decide (s_w ⊆ f'))).length = 0) := by
      intro w s_w
      rw [hSpokeFilter w, hFilterLen4]
      have hd1 : decide (s_w ⊆ {x', m, z₁'}) = decide (w = x ∨ w = z₁) := by
        refine decide_eq_decide.mpr ((hSpokeSub3 w x' z₁').trans ?_)
        simp only [x', z₁', Fin.castSucc_inj]
      have hd2 : decide (s_w ⊆ {m, y', z₁'}) = decide (w = y ∨ w = z₁) := by
        refine decide_eq_decide.mpr ((hSpokeSub3' w y' z₁').trans ?_)
        simp only [y', z₁', Fin.castSucc_inj]
      have hd3 : decide (s_w ⊆ {x', m, z₂'}) = decide (w = x ∨ w = z₂) := by
        refine decide_eq_decide.mpr ((hSpokeSub3 w x' z₂').trans ?_)
        simp only [x', z₂', Fin.castSucc_inj]
      have hd4 : decide (s_w ⊆ {m, y', z₂'}) = decide (w = y ∨ w = z₂) := by
        refine decide_eq_decide.mpr ((hSpokeSub3' w y' z₂').trans ?_)
        simp only [y', z₂', Fin.castSucc_inj]
      rw [hd1, hd2, hd3, hd4]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · simp [hxy, hz1x.symm, hz2x.symm]
        · simp [hxy.symm, hz1y.symm, hz2y.symm]
        · simp [hz1x, hz1y, hz12]
        · simp [hz2x, hz2y, hz12.symm]
      · rintro ⟨hwx, hwy, hwz1, hwz2⟩
        simp [hwx, hwy, hwz1, hwz2]

    have hxy_in_edges : ({x, y} : Finset (Fin n)) ∈ surf2Edges n tris := by
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.card_pair hxy, {x, y, z₁}, hf₁_tris, by simp⟩

    let E_old : Finset (Finset (Fin n)) := (surf2Edges n tris).erase {x, y}
    let E'_cast : Finset (Finset (Fin (n + 1))) := E_old.image (fun e => e.image Fin.castSucc)
    let E'_new : Finset (Finset (Fin (n + 1))) :=
      {{m, x'}, {m, y'}, {m, z₁'}, {m, z₂'}}

    have hEdgesEq' : surf2Edges (n + 1) tris' = E'_cast ∪ E'_new := by
      ext e'
      rw [Finset.mem_union]
      constructor
      · intro he'
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        rcases he' with ⟨he'_card, f', hf', he'_sub⟩
        by_cases hme' : m ∈ e'
        · have her1 : (e'.erase m).card = 1 := by
            rw [Finset.card_erase_of_mem hme', he'_card]
          obtain ⟨v', hv'_eq⟩ := Finset.card_eq_one.mp her1
          have hv'_mem : v' ∈ e'.erase m := hv'_eq ▸ Finset.mem_singleton_self v'
          have hv'_ne_m : v' ≠ m := Finset.ne_of_mem_erase hv'_mem
          have he'_pair : e' = {m, v'} := by
            rw [← Finset.insert_erase hme', hv'_eq]
          refine Or.inr ?_
          refine Fin.lastCases (fun hm_eq _ => absurd rfl hm_eq) (fun w _ he'_w => ?_) v'
            hv'_ne_m he'_pair
          subst he'_w
          have hpos : 0 < (tris'.filter (fun g' => decide (({m, Fin.castSucc w} : Finset _) ⊆ g'))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hf', decide_eq_true he'_sub⟩)
          by_cases hw4 : w = x ∨ w = y ∨ w = z₁ ∨ w = z₂
          · rcases hw4 with rfl | rfl | rfl | rfl <;> simp [E'_new, x', y', z₁', z₂']
          · simp only [not_or] at hw4
            rw [(hSpokeMult w).2 hw4] at hpos
            omega
        · let e : Finset (Fin n) := Finset.univ.filter (fun u => Fin.castSucc u ∈ e')
          have he_img : e.image Fin.castSucc = e' := by
            ext v'
            refine Fin.lastCases ?_ (fun u => ?_) v'
            · change m ∈ e.image Fin.castSucc ↔ m ∈ e'
              exact ⟨fun h => absurd h (hNotMem_last_cast e), fun h => absurd h hme'⟩
            · simp [e, hInj_cast.mem_finset_image]
          have he_card : e.card = 2 := by
            have := Finset.card_image_of_injective e hInj_cast
            rw [he_img, he'_card] at this
            exact this.symm
          have he_ne_xy : e ≠ {x, y} := by
            intro hEq
            have hxy'_sub : ({x', y'} : Finset (Fin (n + 1))) ⊆ f' := by
              have hEq' : ({x, y} : Finset (Fin n)).image Fin.castSucc = {x', y'} := by
                simp [Finset.image_insert, Finset.image_singleton, x', y']
              rw [← hEq', ← hEq, he_img]
              exact he'_sub
            exact hNo_xy' f' hf' hxy'_sub
          have hpos' : 0 < (tris'.filter (fun g' => decide (e.image Fin.castSucc ⊆ g'))).length := by
            rw [he_img]
            exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hf', decide_eq_true he'_sub⟩)
          rw [hOldMult e he_card he_ne_xy, List.length_pos_iff_exists_mem] at hpos'
          obtain ⟨f, hf_flt⟩ := hpos'
          obtain ⟨hf_tris, hef_dec⟩ := List.mem_filter.mp hf_flt
          have he_mem_edges : e ∈ surf2Edges n tris := by
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨he_card, f, hf_tris, of_decide_eq_true hef_dec⟩
          exact Or.inl (Finset.mem_image.mpr ⟨e, Finset.mem_erase.mpr ⟨he_ne_xy, he_mem_edges⟩, he_img⟩)
      · rintro (he'_cast | he'_new)
        · rcases Finset.mem_image.mp he'_cast with ⟨e, he_old, rfl⟩
          rcases Finset.mem_erase.mp he_old with ⟨he_ne, he_edges⟩
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_edges ⊢
          rcases he_edges with ⟨he_card, f, hf_tris, hef⟩
          refine ⟨by rw [Finset.card_image_of_injective e hInj_cast]; exact he_card, ?_⟩
          have hpos : 0 < (tris.filter (fun g => decide (e ⊆ g))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hf_tris, decide_eq_true hef⟩)
          rw [← hOldMult e he_card he_ne, List.length_pos_iff_exists_mem] at hpos
          obtain ⟨f', hf'_flt⟩ := hpos
          obtain ⟨hf'_tris, hf'_sub⟩ := List.mem_filter.mp hf'_flt
          exact ⟨f', hf'_tris, of_decide_eq_true hf'_sub⟩
        · have hcase : ∃ w : Fin n, e' = {m, Fin.castSucc w} ∧
              (w = x ∨ w = y ∨ w = z₁ ∨ w = z₂) := by
            simp only [E'_new, Finset.mem_insert, Finset.mem_singleton] at he'_new
            rcases he'_new with rfl | rfl | rfl | rfl
            · exact ⟨x, rfl, Or.inl rfl⟩
            · exact ⟨y, rfl, Or.inr (Or.inl rfl)⟩
            · exact ⟨z₁, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
            · exact ⟨z₂, rfl, Or.inr (Or.inr (Or.inr rfl))⟩
          rcases hcase with ⟨w, rfl, hw4⟩
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Finset.card_pair (hm_ne_cast w), ?_⟩
          have hlen2 := (hSpokeMult w).1 hw4
          have hpos : 0 < (tris'.filter (fun f' => decide (({m, Fin.castSucc w} : Finset _) ⊆ f'))).length := by
            omega
          rw [List.length_pos_iff_exists_mem] at hpos
          obtain ⟨f', hf'_flt⟩ := hpos
          obtain ⟨hf'_tris, hf'_sub⟩ := List.mem_filter.mp hf'_flt
          exact ⟨f', hf'_tris, of_decide_eq_true hf'_sub⟩

    have hSpokeInj : ∀ a b : Fin n,
        ({m, Fin.castSucc a} : Finset (Fin (n + 1))) = {m, Fin.castSucc b} → a = b := by
      intro a b hEq
      have ha_mem : Fin.castSucc a ∈ ({m, Fin.castSucc b} : Finset (Fin (n + 1))) := by
        rw [← hEq]; simp
      rcases Finset.mem_insert.mp ha_mem with ham | hab
      · exact absurd ham (hCast_ne_m a)
      · exact Fin.castSucc_inj.mp (Finset.mem_singleton.mp hab)

    have hCardNew : E'_new.card = 4 := by
      dsimp only [E'_new]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact fun h => hz12 (hSpokeInj z₁ z₂ h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hz1y.symm (hSpokeInj y z₁ h), fun h => hz2y.symm (hSpokeInj y z₂ h)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hxy (hSpokeInj x y h),
          fun h => hz1x.symm (hSpokeInj x z₁ h),
          fun h => hz2x.symm (hSpokeInj x z₂ h)⟩

    have hDisjEdges : Disjoint E'_cast E'_new := by
      rw [Finset.disjoint_left]
      intro e' he'_cast he'_new
      rcases Finset.mem_image.mp he'_cast with ⟨e, _, rfl⟩
      have hm_in : m ∈ e.image Fin.castSucc := by
        simp only [E'_new, Finset.mem_insert, Finset.mem_singleton] at he'_new
        rcases he'_new with h | h | h | h <;> rw [h] <;> simp
      exact hNotMem_last_cast e hm_in

    have hEdgesCard' : (surf2Edges (n + 1) tris').card = (surf2Edges n tris).card + 3 := by
      rw [hEdgesEq', Finset.card_union_of_disjoint hDisjEdges,
        Finset.card_image_of_injective E_old (Finset.image_injective hInj_cast), hCardNew]
      have her := Finset.card_erase_add_one hxy_in_edges
      dsimp only [E_old]
      omega

    have hEdgeMultCases : ∀ e' ∈ surf2Edges (n + 1) tris',
        ((tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2) ∨
        (∃ e ∈ E_old, e' = e.image Fin.castSucc ∧
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length =
            (tris.filter (fun f => decide (e ⊆ f))).length) := by
      intro e' he'
      rw [hEdgesEq', Finset.mem_union] at he'
      rcases he' with he'_cast | he'_new
      · rcases Finset.mem_image.mp he'_cast with ⟨e, he_old, rfl⟩
        rcases Finset.mem_erase.mp he_old with ⟨he_ne, he_edges⟩
        have he_card : e.card = 2 := by
          simp only [surf2Edges, Finset.mem_filter] at he_edges
          exact he_edges.2.1
        exact Or.inr ⟨e, he_old, rfl, hOldMult e he_card he_ne⟩
      · left
        simp only [E'_new, Finset.mem_insert, Finset.mem_singleton] at he'_new
        rcases he'_new with rfl | rfl | rfl | rfl
        · exact (hSpokeMult x).1 (Or.inl rfl)
        · exact (hSpokeMult y).1 (Or.inr (Or.inl rfl))
        · exact (hSpokeMult z₁).1 (Or.inr (Or.inr (Or.inl rfl)))
        · exact (hSpokeMult z₂).1 (Or.inr (Or.inr (Or.inr rfl)))

    have hMult2Imp :
        (∀ e ∈ surf2Edges n tris, (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
        ∀ e' ∈ surf2Edges (n + 1) tris', (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro hAll2 e' he'
      rcases hEdgeMultCases e' he' with h2 | ⟨e, he_old, _, hEqLen⟩
      · exact h2
      · rw [hEqLen]; exact hAll2 e (Finset.mem_of_mem_erase he_old)

    have hMult12Imp :
        (∀ e ∈ surf2Edges n tris,
          (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
        ∀ e' ∈ surf2Edges (n + 1) tris',
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 1 ∨
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro hAll12 e' he'
      rcases hEdgeMultCases e' he' with h2 | ⟨e, he_old, _, hEqLen⟩
      · exact Or.inr h2
      · rw [hEqLen]; exact hAll12 e (Finset.mem_of_mem_erase he_old)

    have hBdryIff : ∀ e' : Finset (Fin (n + 1)),
        e' ∈ surf2BdryEdges (n + 1) tris' ↔
          ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc := by
      intro e'
      simp only [surf2BdryEdges, Finset.mem_filter]
      constructor
      · rintro ⟨he'_edges, hlen1⟩
        rcases hEdgeMultCases e' he'_edges with h2 | ⟨e, he_old, rfl, hEqLen⟩
        · omega
        · exact ⟨e, ⟨Finset.mem_of_mem_erase he_old, by omega⟩, rfl⟩
      · rintro ⟨e, ⟨he_edges, hlen1⟩, rfl⟩
        have he_ne_xy : e ≠ {x, y} := by
          intro hEq; subst hEq; omega
        have he_old : e ∈ E_old := Finset.mem_erase.mpr ⟨he_ne_xy, he_edges⟩
        have he'_edges : e.image Fin.castSucc ∈ surf2Edges (n + 1) tris' := by
          rw [hEdgesEq']
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he_old)
        have he_card : e.card = 2 := by
          simp only [surf2Edges, Finset.mem_filter] at he_edges
          exact he_edges.2.1
        rw [hOldMult e he_card he_ne_xy]
        exact ⟨he'_edges, hlen1⟩

    have hBdryWalkImp :
        (∀ u : Fin n, (∃ e ∈ surf2BdryEdges n tris, u ∈ e) →
          ∀ v : Fin n, (∃ e ∈ surf2BdryEdges n tris, v ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges n tris, a ∈ e ∧ b ∈ e) u v) →
        ∀ u' : Fin (n + 1), (∃ e' ∈ surf2BdryEdges (n + 1) tris', u' ∈ e') →
          ∀ v' : Fin (n + 1), (∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
            Relation.ReflTransGen
              (fun a b => ∃ e' ∈ surf2BdryEdges (n + 1) tris', a ∈ e' ∧ b ∈ e') u' v' := by
      have hLiftBW : ∀ a b : Fin n,
          Relation.ReflTransGen (fun p q => ∃ e ∈ surf2BdryEdges n tris, p ∈ e ∧ q ∈ e) a b →
          Relation.ReflTransGen
            (fun p q => ∃ e' ∈ surf2BdryEdges (n + 1) tris', p ∈ e' ∧ q ∈ e')
            (Fin.castSucc a) (Fin.castSucc b) := by
        intro a b hw
        induction hw using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hstep _ ih =>
          rcases hstep with ⟨e, he, ha, hb⟩
          exact Relation.ReflTransGen.head
            ⟨e.image Fin.castSucc, (hBdryIff _).mpr ⟨e, he, rfl⟩,
              Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
            ih
      intro hBW u' ⟨e₁', he₁', hu'⟩ v' ⟨e₂', he₂', hv'⟩
      rcases (hBdryIff e₁').mp he₁' with ⟨e₁, he₁, rfl⟩
      rcases (hBdryIff e₂').mp he₂' with ⟨e₂, he₂, rfl⟩
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact hLiftBW u v (hBW u ⟨e₁, he₁, hu⟩ v ⟨e₂, he₂, hv⟩)

    exact ⟨hEdgesCard', hMult2Imp, hMult12Imp, hBdryIff, hBdryWalkImp⟩

  
  let lkV : List (Finset (Fin n)) → Finset (Fin n) := fun E =>
    Finset.univ.filter (fun u => ∃ s ∈ E, u ∈ s)
  let lkV' : List (Finset (Fin (n + 1))) → Finset (Fin (n + 1)) := fun E' =>
    Finset.univ.filter (fun u' => ∃ s' ∈ E', u' ∈ s')
  let sub1 : Finset (Fin n) → List (Finset (Fin (n + 1))) := fun s =>
    if s = {x, y} then [{x', m}, {m, y'}] else [s.image Fin.castSucc]

  have h1DRelabel : ∀ (E : List (Finset (Fin n))) (g : Fin n → Fin (n + 1)),
      Function.Injective g →
      let E' := E.map (fun s => s.image g)
      (IsSimpleGraphConn (lkV E) E → IsSimpleGraphConn (lkV' E') E') ∧
      ((lkV' E').filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card =
        ((lkV E).filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card ∧
      ((∀ u ∈ lkV E, (E.filter (fun s => decide (u ∈ s))).length = 2) →
        ∀ u' ∈ lkV' E', (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
      ((∀ u ∈ lkV E,
          (E.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (E.filter (fun s => decide (u ∈ s))).length = 2) →
        ∀ u' ∈ lkV' E',
          (E'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
          (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
    intro E g hg E'
    have hV_eq : lkV' E' = (lkV E).image g := by
      ext u'
      simp only [lkV', lkV, E', Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, List.mem_map]
      constructor
      · rintro ⟨_, ⟨s, hsE, rfl⟩, hu'_img⟩
        rcases Finset.mem_image.mp hu'_img with ⟨u, hus, rfl⟩
        exact ⟨u, ⟨s, hsE, hus⟩, rfl⟩
      · rintro ⟨u, ⟨s, hsE, hus⟩, rfl⟩
        exact ⟨s.image g, ⟨s, hsE, rfl⟩, Finset.mem_image_of_mem g hus⟩
    have hDeg : ∀ u : Fin n,
        (E'.filter (fun s' => decide (g u ∈ s'))).length =
          (E.filter (fun s => decide (u ∈ s))).length := by
      intro u
      dsimp only [E']
      rw [List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun s _ => ?_
      exact decide_eq_decide.mpr hg.mem_finset_image
    have hDeg1Set :
        (lkV' E').filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
          ((lkV E).filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).image g := by
      ext u'
      rw [hV_eq, Finset.mem_filter, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hd1⟩
        rw [hDeg u] at hd1
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hd1⟩, rfl⟩
      · rintro ⟨u, hu_flt, rfl⟩
        rcases Finset.mem_filter.mp hu_flt with ⟨hu, hd1⟩
        exact ⟨⟨u, hu, rfl⟩, (hDeg u).trans hd1⟩
    have hLift1 : ∀ a b : Fin n,
        Relation.ReflTransGen (fun p q => ∃ s ∈ E, p ∈ s ∧ q ∈ s) a b →
        Relation.ReflTransGen (fun p q => ∃ s' ∈ E', p ∈ s' ∧ q ∈ s') (g a) (g b) := by
      intro a b hw
      induction hw using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hstep _ ih =>
        rcases hstep with ⟨s, hsE, ha, hb⟩
        exact Relation.ReflTransGen.head
          ⟨s.image g, List.mem_map_of_mem hsE,
            Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb⟩
          ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hConn1
      rw [hV_eq]
      refine ⟨hConn1.1.image g, ?_⟩
      intro u' hu' v' hv'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact hLift1 u v (hConn1.2 u hu v hv)
    · rw [hDeg1Set, Finset.card_image_of_injective _ hg]
    · intro hAll2 u' hu'
      rw [hV_eq] at hu'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rw [hDeg u]; exact hAll2 u hu
    · intro hAll12 u' hu'
      rw [hV_eq] at hu'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rw [hDeg u]; exact hAll12 u hu

  have h1DSubdiv : ∀ E : List (Finset (Fin n)),
      E.Nodup →
      ({x, y} : Finset (Fin n)) ∈ E →
      let E' := E.flatMap sub1
      (IsSimpleGraphConn (lkV E) E → IsSimpleGraphConn (lkV' E') E') ∧
      ((lkV' E').filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card =
        ((lkV E).filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card ∧
      ((∀ u ∈ lkV E, (E.filter (fun s => decide (u ∈ s))).length = 2) →
        ∀ u' ∈ lkV' E', (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
      ((∀ u ∈ lkV E,
          (E.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (E.filter (fun s => decide (u ∈ s))).length = 2) →
        ∀ u' ∈ lkV' E',
          (E'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
          (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
    intro E hENd hMemXY E'
    have hSub1_xy : sub1 {x, y} = [{x', m}, {m, y'}] := by simp [sub1]
    have hxm_mem : ({x', m} : Finset (Fin (n + 1))) ∈ E' := by
      refine List.mem_flatMap.mpr ⟨{x, y}, hMemXY, ?_⟩
      rw [hSub1_xy]; exact List.mem_cons_self
    have hmy_mem : ({m, y'} : Finset (Fin (n + 1))) ∈ E' := by
      refine List.mem_flatMap.mpr ⟨{x, y}, hMemXY, ?_⟩
      rw [hSub1_xy]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hV_eq : lkV' E' = insert m ((lkV E).image Fin.castSucc) := by
      ext u'
      refine Fin.lastCases ?_ (fun u => ?_) u'
      · change m ∈ lkV' E' ↔ m ∈ insert m ((lkV E).image Fin.castSucc)
        simp only [Finset.mem_insert_self, iff_true, lkV', Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨{x', m}, hxm_mem, by simp⟩
      · simp only [lkV', lkV, Finset.mem_insert, hCast_ne_m u, false_or,
          hInj_cast.mem_finset_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s', hs'E, hus'⟩
          rcases List.mem_flatMap.mp hs'E with ⟨s, hsE, hs'_sub⟩
          dsimp only [sub1] at hs'_sub
          split_ifs at hs'_sub with hs_xy
          · subst hs_xy
            rcases List.mem_cons.mp hs'_sub with rfl | hr
            · simp only [Finset.mem_insert, Finset.mem_singleton, hCast_ne_m u,
                or_false, x'] at hus'
              have hux : u = x := Fin.castSucc_inj.mp hus'
              exact ⟨{x, y}, hsE, by simp [hux]⟩
            · rcases List.mem_singleton.mp hr with rfl
              simp only [Finset.mem_insert, Finset.mem_singleton, hCast_ne_m u,
                false_or, y'] at hus'
              have huy : u = y := Fin.castSucc_inj.mp hus'
              exact ⟨{x, y}, hsE, by simp [huy]⟩
          · rcases List.mem_singleton.mp hs'_sub with rfl
            exact ⟨s, hsE, hInj_cast.mem_finset_image.mp hus'⟩
        · rintro ⟨s, hsE, hus⟩
          by_cases hs_xy : s = {x, y}
          · subst hs_xy
            rcases Finset.mem_insert.mp hus with rfl | huy
            · exact ⟨{x', m}, hxm_mem, by simp [x']⟩
            · rw [Finset.mem_singleton.mp huy]
              exact ⟨{m, y'}, hmy_mem, by simp [y']⟩
          · refine ⟨s.image Fin.castSucc, List.mem_flatMap.mpr ⟨s, hsE, ?_⟩,
              Finset.mem_image_of_mem _ hus⟩
            dsimp only [sub1]; simp only [hs_xy, ↓reduceIte, List.mem_singleton]
    have hDeg_m : (E'.filter (fun s' => decide (m ∈ s'))).length = 2 := by
      change (List.filter (fun s' => decide (m ∈ s')) (List.flatMap sub1 E)).length = 2
      rw [List.filter_flatMap]
      have hEqFlat := hFlatFilter E (fun s => decide (s = {x, y}))
        (fun s => (sub1 s).filter (fun s' => decide (m ∈ s')))
        (fun _ => [{x', m}, {m, y'}])
        (fun s _ => by
          dsimp only [sub1]
          by_cases hs : s = {x, y}
          · subst hs; simp
          · simp [hs, hNotMem_last_cast s])
      rw [hEqFlat, hFilterEqNodup E {x, y} hENd hMemXY]
      rfl
    have hDeg_cast : ∀ u : Fin n,
        (E'.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length =
          (E.filter (fun s => decide (u ∈ s))).length := by
      intro u
      change (List.filter (fun s' => decide (Fin.castSucc u ∈ s')) (List.flatMap sub1 E)).length = _
      rw [List.filter_flatMap, List.length_flatMap]
      refine hSum10 E (fun s => decide (u ∈ s))
        (fun s => ((sub1 s).filter (fun s' => decide (Fin.castSucc u ∈ s'))).length) ?_
      intro s _
      by_cases hs_xy : s = {x, y}
      · subst hs_xy
        rw [hSub1_xy, hFilterLen2]
        have hc1 : decide (Fin.castSucc u ∈ ({x', m} : Finset (Fin (n + 1)))) = decide (u = x) := by
          refine decide_eq_decide.mpr ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, hCast_ne_m u, or_false,
            x', Fin.castSucc_inj]
        have hc2 : decide (Fin.castSucc u ∈ ({m, y'} : Finset (Fin (n + 1)))) = decide (u = y) := by
          refine decide_eq_decide.mpr ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, hCast_ne_m u, false_or,
            y', Fin.castSucc_inj]
        rw [hc1, hc2]
        by_cases hux : u = x
        · subst hux; simp [hxy]
        · by_cases huy : u = y
          · subst huy; simp [hxy.symm]
          · simp [hux, huy]
      · have hSub1_other : sub1 s = [s.image Fin.castSucc] := by
          dsimp only [sub1]; simp only [hs_xy, ↓reduceIte]
        rw [hSub1_other, hFilterLen1]
        have hc0 : decide (Fin.castSucc u ∈ s.image Fin.castSucc) = decide (u ∈ s) :=
          decide_eq_decide.mpr hInj_cast.mem_finset_image
        rw [hc0]
    have hDeg1Set :
        (lkV' E').filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
          ((lkV E).filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).image
            Fin.castSucc := by
      ext u'
      refine Fin.lastCases ?_ (fun u => ?_) u'
      · change m ∈ (lkV' E').filter _ ↔ m ∈ Finset.image Fin.castSucc _
        simp only [Finset.mem_filter, hDeg_m, OfNat.ofNat_ne_one, and_false, false_iff]
        exact hNotMem_last_cast _
      · simp only [hV_eq, Finset.mem_filter, Finset.mem_insert, hCast_ne_m u, false_or,
          hInj_cast.mem_finset_image, hDeg_cast u]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hConn1
      refine ⟨⟨m, by rw [hV_eq]; exact Finset.mem_insert_self _ _⟩, ?_⟩
      let R1 : Fin n → Fin n → Prop := fun a b => ∃ s ∈ E, a ∈ s ∧ b ∈ s
      let R1' : Fin (n + 1) → Fin (n + 1) → Prop := fun p q => ∃ s' ∈ E', p ∈ s' ∧ q ∈ s'
      have hR1'_symm : ∀ p q, R1' p q → R1' q p := fun p q ⟨s', hs', hp, hq⟩ => ⟨s', hs', hq, hp⟩
      have hAdjXY_m : ∀ u ∈ ({x, y} : Finset (Fin n)), R1' (Fin.castSucc u) m := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huy
        · exact ⟨{x', m}, hxm_mem, by simp [x'], by simp⟩
        · rw [Finset.mem_singleton.mp huy]
          exact ⟨{m, y'}, hmy_mem, by simp [y'], by simp⟩
      have hStep1 : ∀ a b : Fin n, R1 a b →
          Relation.ReflTransGen R1' (Fin.castSucc a) (Fin.castSucc b) := by
        rintro a b ⟨s, hsE, ha, hb⟩
        by_cases hs_xy : s = {x, y}
        · subst hs_xy
          exact (Relation.ReflTransGen.single (hAdjXY_m a ha)).tail
            (hR1'_symm _ _ (hAdjXY_m b hb))
        · refine Relation.ReflTransGen.single ⟨s.image Fin.castSucc,
            List.mem_flatMap.mpr ⟨s, hsE, ?_⟩,
            Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
          dsimp only [sub1]; simp only [hs_xy, ↓reduceIte, List.mem_singleton]
      have hWalk1 : ∀ a b : Fin n, Relation.ReflTransGen R1 a b →
          Relation.ReflTransGen R1' (Fin.castSucc a) (Fin.castSucc b) := by
        intro a b hw
        induction hw using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hstep _ ih => exact (hStep1 _ _ hstep).trans ih
      have hx_V : x ∈ lkV E := by
        simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨{x, y}, hMemXY, by simp⟩
      have hm_x' : R1' m x' := ⟨{x', m}, hxm_mem, by simp, by simp⟩
      have hTo_x' : ∀ w' ∈ lkV' E', Relation.ReflTransGen R1' w' x' := by
        intro w' hw'
        rw [hV_eq] at hw'
        rcases Finset.mem_insert.mp hw' with rfl | hw'_img
        · exact Relation.ReflTransGen.single hm_x'
        · rcases Finset.mem_image.mp hw'_img with ⟨w, hw, rfl⟩
          exact hWalk1 w x (hConn1.2 w hw x hx_V)
      intro u' hu' v' hv'
      exact (hTo_x' u' hu').trans (hSymmWalk hR1'_symm v' x' (hTo_x' v' hv'))
    · rw [hDeg1Set, Finset.card_image_of_injective _ hInj_cast]
    · intro hAll2 u' hu'
      rw [hV_eq] at hu'
      rcases Finset.mem_insert.mp hu' with rfl | hu'_img
      · exact hDeg_m
      · rcases Finset.mem_image.mp hu'_img with ⟨u, hu, rfl⟩
        rw [hDeg_cast u]; exact hAll2 u hu
    · intro hAll12 u' hu'
      rw [hV_eq] at hu'
      rcases Finset.mem_insert.mp hu' with rfl | hu'_img
      · exact Or.inr hDeg_m
      · rcases Finset.mem_image.mp hu'_img with ⟨u, hu, rfl⟩
        rw [hDeg_cast u]; exact hAll12 u hu

  
  have hPillar4 : ∀ (z₁ z₂ : Fin n),
      tris.Nodup →
      z₁ ≠ z₂ → z₁ ≠ x → z₁ ≠ y → z₂ ≠ x → z₂ ≠ y →
      tris.filter (fun f => decide ({x, y} ⊆ f)) =
        [({x, y, z₁} : Finset (Fin n)), ({x, y, z₂} : Finset (Fin n))] →
      surf2Verts (n + 1) tris' = insert m ((surf2Verts n tris).image Fin.castSucc) →
      (∀ e' : Finset (Fin (n + 1)),
        e' ∈ surf2BdryEdges (n + 1) tris' ↔
          ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc) →
      ((∀ v ∈ surf2Verts n tris,
          let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
        ∀ v' ∈ surf2Verts (n + 1) tris',
          let lkEdges' := (tris'.filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})
          let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
          IsSimpleGraphConn lkVerts' lkEdges' ∧
          ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
      ((∀ v ∈ surf2Verts n tris,
          let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges n tris, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges n tris, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) →
        ∀ v' ∈ surf2Verts (n + 1) tris',
          let lkEdges' := (tris'.filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})
          let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
          IsSimpleGraphConn lkVerts' lkEdges' ∧
          ((∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
            (lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
            ∀ u' ∈ lkVerts',
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
          ((¬ ∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
            ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2)) := by
    intro z₁ z₂ hNodup hz12 hz1x hz1y hz2x hz2y hFilterPair hVertsEq' hBdryIff
    let z₁' : Fin (n + 1) := Fin.castSucc z₁
    let z₂' : Fin (n + 1) := Fin.castSucc z₂
    have hxy' : x' ≠ y' := fun h => hxy (Fin.castSucc_inj.mp h)
    have hz12' : z₁' ≠ z₂' := fun h => hz12 (Fin.castSucc_inj.mp h)
    have hz1x' : z₁' ≠ x' := fun h => hz1x (Fin.castSucc_inj.mp h)
    have hz1y' : z₁' ≠ y' := fun h => hz1y (Fin.castSucc_inj.mp h)
    have hz2x' : z₂' ≠ x' := fun h => hz2x (Fin.castSucc_inj.mp h)
    have hz2y' : z₂' ≠ y' := fun h => hz2y (Fin.castSucc_inj.mp h)

    have hf₁_flt : ({x, y, z₁} : Finset (Fin n)) ∈ tris.filter (fun f => decide ({x, y} ⊆ f)) := by
      rw [hFilterPair]; exact List.mem_cons_self
    have hf₂_flt : ({x, y, z₂} : Finset (Fin n)) ∈ tris.filter (fun f => decide ({x, y} ⊆ f)) := by
      rw [hFilterPair]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hf₁_tris : ({x, y, z₁} : Finset (Fin n)) ∈ tris := (List.mem_filter.mp hf₁_flt).1
    have hf₂_tris : ({x, y, z₂} : Finset (Fin n)) ∈ tris := (List.mem_filter.mp hf₂_flt).1

    have hImgRepY_tri : ∀ z : Fin n, z ≠ y →
        ({x, y, z} : Finset (Fin n)).image (fc1iRepVert y) = {x', m, Fin.castSucc z} := by
      intro z hzy
      simp only [Finset.image_insert, Finset.image_singleton, fc1iRepVert, hxy, hzy, ↓reduceIte, x', m]
    have hImgRepX_tri : ∀ z : Fin n, z ≠ x →
        ({x, y, z} : Finset (Fin n)).image (fc1iRepVert x) = {m, y', Fin.castSucc z} := by
      intro z hzx
      simp only [Finset.image_insert, Finset.image_singleton, fc1iRepVert, hxy.symm, hzx, ↓reduceIte, y', m]

    let lkE : Fin n → List (Finset (Fin n)) := fun v =>
      (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkE' : Fin (n + 1) → List (Finset (Fin (n + 1))) := fun v' =>
      (tris'.filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})
    let locLk : Fin (n + 1) → Finset (Fin n) → List (Finset (Fin (n + 1))) := fun v' f =>
      ((emit f).filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})

    have hLkE'_eq_flat : ∀ v' : Fin (n + 1), lkE' v' = tris.flatMap (locLk v') := by
      intro v'
      change List.map (fun f' => f' \ {v'})
        (List.filter (fun f' => decide (v' ∈ f')) (List.flatMap emit tris)) = _
      rw [List.filter_flatMap, List.map_flatMap]

    
    let E_m : List (Finset (Fin (n + 1))) := [{x', z₁'}, {y', z₁'}, {x', z₂'}, {y', z₂'}]
    have h1DCycle4 :
        IsSimpleGraphConn (lkV' E_m) E_m ∧
        ∀ u' ∈ lkV' E_m, (E_m.filter (fun s' => decide (u' ∈ s'))).length = 2 := by
      have hVm : lkV' E_m = {x', y', z₁', z₂'} := by
        ext u'
        simp only [lkV', E_m, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
      refine ⟨⟨⟨x', by rw [hVm]; simp⟩, ?_⟩, ?_⟩
      · let Rm : Fin (n + 1) → Fin (n + 1) → Prop := fun p q => ∃ s' ∈ E_m, p ∈ s' ∧ q ∈ s'
        have hRm_symm : ∀ p q, Rm p q → Rm q p := fun p q ⟨s', hs', hp, hq⟩ => ⟨s', hs', hq, hp⟩
        have hTo_x' : ∀ w' ∈ lkV' E_m, Relation.ReflTransGen Rm w' x' := by
          intro w' hw'
          rw [hVm] at hw'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
          rcases hw' with rfl | rfl | rfl | rfl
          · exact Relation.ReflTransGen.refl
          · have h1 : Rm y' z₁' :=
              ⟨{y', z₁'}, List.mem_cons_of_mem _ List.mem_cons_self, by simp, by simp⟩
            have h2 : Rm z₁' x' :=
              ⟨{x', z₁'}, List.mem_cons_self, by simp, by simp⟩
            exact (Relation.ReflTransGen.single h1).tail h2
          · exact Relation.ReflTransGen.single
              ⟨{x', z₁'}, List.mem_cons_self, by simp, by simp⟩
          · exact Relation.ReflTransGen.single
              ⟨{x', z₂'}, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                by simp, by simp⟩
        intro u' hu' v' hv'
        exact (hTo_x' u' hu').trans (hSymmWalk hRm_symm v' x' (hTo_x' v' hv'))
      · intro u' hu'
        rw [hVm] at hu'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
        dsimp only [E_m]
        rw [hFilterLen4]
        rcases hu' with rfl | rfl | rfl | rfl
        · simp [hxy', hz1x'.symm, hz2x'.symm]
        · simp [hxy'.symm, hz1y'.symm, hz2y'.symm]
        · simp [hz1x', hz1y', hz12']
        · simp [hz2x', hz2y', hz12'.symm]

    
    have hLk_m : lkE' m = E_m := by
      rw [hLkE'_eq_flat m]
      have hEqFlat := hFlatFilter tris (fun f => decide ({x, y} ⊆ f)) (locLk m) (locLk m)
        (fun f _ => by
          by_cases hsub : ({x, y} : Finset (Fin n)) ⊆ f
          · simp [hsub]
          · have hnxy : ¬ (x ∈ f ∧ y ∈ f) := fun h => hsub ((hPairSubIff f).mpr h)
            dsimp only [locLk, emit]
            simp [hsub, hnxy, hNotMem_last_cast f])
      rw [hEqFlat, hFilterPair, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hLoc_z : ∀ z : Fin n, z ≠ x → z ≠ y →
          locLk m {x, y, z} = [{x', Fin.castSucc z}, {y', Fin.castSucc z}] := by
        intro z hzx hzy
        dsimp only [locLk]
        have hEm : emit {x, y, z} = [{x', m, Fin.castSucc z}, {m, y', Fin.castSucc z}] := by
          have hc : x ∈ ({x, y, z} : Finset (Fin n)) ∧ y ∈ ({x, y, z} : Finset (Fin n)) :=
            ⟨by simp, by simp⟩
          dsimp only [emit]
          simp only [hc, and_self, ↓reduceIte, hImgRepY_tri z hzy, hImgRepX_tri z hzx]
        rw [hEm]
        have hm1 : m ∈ ({x', m, Fin.castSucc z} : Finset (Fin (n + 1))) := by simp
        have hm2 : m ∈ ({m, y', Fin.castSucc z} : Finset (Fin (n + 1))) := by simp
        rw [hFltMem2_both m _ _ hm1 hm2, List.map_cons, List.map_cons, List.map_nil]
        have hs1 : ({x', m, Fin.castSucc z} : Finset (Fin (n + 1))) \ {m} = {x', Fin.castSucc z} := by
          have hset : ({x', m, Fin.castSucc z} : Finset (Fin (n + 1))) = {x', Fin.castSucc z, m} := by
            ext u'; simp [or_comm]
          rw [hset]
          exact hTriSdiff3 x' (Fin.castSucc z) m (hCast_ne_m x) (hCast_ne_m z)
        have hs2 : ({m, y', Fin.castSucc z} : Finset (Fin (n + 1))) \ {m} = {y', Fin.castSucc z} := by
          have hset : ({m, y', Fin.castSucc z} : Finset (Fin (n + 1))) = {y', Fin.castSucc z, m} := by
            ext u'; simp [or_comm, or_left_comm]
          rw [hset]
          exact hTriSdiff3 y' (Fin.castSucc z) m (hCast_ne_m y) (hCast_ne_m z)
        rw [hs1, hs2]
      rw [hLoc_z z₁ hz1x hz1y, hLoc_z z₂ hz2x hz2y]
      rfl

    
    have hLk_x : lkE' x' = (lkE x).map (fun s => s.image (fc1iRepVert y)) := by
      rw [hLkE'_eq_flat x']
      have hEqFlat := hFlatFilter tris (fun f => decide (x ∈ f)) (locLk x')
        (fun f => [(f \ {x}).image (fc1iRepVert y)])
        (fun f _ => by
          by_cases hxf : x ∈ f
          · simp only [decide_eq_true hxf, ↓reduceIte]
            dsimp only [locLk, emit]
            by_cases hyf : y ∈ f
            · simp only [hxf, hyf, and_self, ↓reduceIte]
              have hc1 : x' ∈ f.image (fc1iRepVert y) :=
                (hMem_cast_rep y x f).mpr ⟨hxy, hxf⟩
              have hc2 : x' ∉ f.image (fc1iRepVert x) :=
                fun h => ((hMem_cast_rep x x f).mp h).1 rfl
              rw [hFltMem2_fst x' _ _ hc1 hc2, List.map_cons, List.map_nil]
              have hrep_x : fc1iRepVert y x = x' := by simp [fc1iRepVert, hxy, x']
              rw [← hrep_x, hImgSdiff (fc1iRepVert y) (hInj_rep y) f x]
            · simp only [hyf, and_false, ↓reduceIte]
              have hc0 : x' ∈ f.image Fin.castSucc :=
                Finset.mem_image_of_mem _ hxf
              rw [hFltMem1_pos x' _ hc0, List.map_cons, List.map_nil,
                hImgSdiff Fin.castSucc hInj_cast f x]
              congr 1
              refine Finset.image_congr fun u hu => ?_
              have huy : u ≠ y := fun hEq => hyf (hEq ▸ (Finset.mem_sdiff.mp hu).1)
              simp [fc1iRepVert, huy]
          · dsimp only [locLk, emit]
            have hnx' : x' ∉ f.image Fin.castSucc := fun h => hxf (hInj_cast.mem_finset_image.mp h)
            simp [hxf, hnx'])
      rw [hEqFlat, hFlatSingletonEqMap]
      dsimp only [lkE]
      rw [List.map_map]
      rfl

    
    have hLk_y : lkE' y' = (lkE y).map (fun s => s.image (fc1iRepVert x)) := by
      rw [hLkE'_eq_flat y']
      have hEqFlat := hFlatFilter tris (fun f => decide (y ∈ f)) (locLk y')
        (fun f => [(f \ {y}).image (fc1iRepVert x)])
        (fun f _ => by
          by_cases hyf : y ∈ f
          · simp only [decide_eq_true hyf, ↓reduceIte]
            dsimp only [locLk, emit]
            by_cases hxf : x ∈ f
            · simp only [hxf, hyf, and_self, ↓reduceIte]
              have hc1 : y' ∉ f.image (fc1iRepVert y) :=
                fun h => ((hMem_cast_rep y y f).mp h).1 rfl
              have hc2 : y' ∈ f.image (fc1iRepVert x) :=
                (hMem_cast_rep x y f).mpr ⟨hxy.symm, hyf⟩
              rw [hFltMem2_snd y' _ _ hc1 hc2, List.map_cons, List.map_nil]
              have hrep_y : fc1iRepVert x y = y' := by simp [fc1iRepVert, hxy.symm, y']
              rw [← hrep_y, hImgSdiff (fc1iRepVert x) (hInj_rep x) f y]
            · simp only [hxf, false_and, ↓reduceIte]
              have hc0 : y' ∈ f.image Fin.castSucc :=
                Finset.mem_image_of_mem _ hyf
              rw [hFltMem1_pos y' _ hc0, List.map_cons, List.map_nil,
                hImgSdiff Fin.castSucc hInj_cast f y]
              congr 1
              refine Finset.image_congr fun u hu => ?_
              have hux : u ≠ x := fun hEq => hxf (hEq ▸ (Finset.mem_sdiff.mp hu).1)
              simp [fc1iRepVert, hux]
          · dsimp only [locLk, emit]
            have hny' : y' ∉ f.image Fin.castSucc := fun h => hyf (hInj_cast.mem_finset_image.mp h)
            simp [hyf, hny'])
      rw [hEqFlat, hFlatSingletonEqMap]
      dsimp only [lkE]
      rw [List.map_map]
      rfl

    
    have hLk_z : ∀ z : Fin n, z ≠ x → z ≠ y →
        ({x, y, z} : Finset (Fin n)) ∈ tris →
        (∀ f ∈ tris, x ∈ f ∧ y ∈ f → z ∈ f → f = {x, y, z}) →
        lkE' (Fin.castSucc z) = (lkE z).flatMap sub1 ∧
        (lkE z).Nodup ∧
        ({x, y} : Finset (Fin n)) ∈ lkE z := by
      intro z hzx hzy hfz_tris hUniqueZ
      let z' := Fin.castSucc z
      have hz'_ne_x' : z' ≠ x' := fun h => hzx (Fin.castSucc_inj.mp h)
      have hz'_ne_y' : z' ≠ y' := fun h => hzy (Fin.castSucc_inj.mp h)
      refine ⟨?_, ?_, ?_⟩
      · rw [hLkE'_eq_flat z', List.flatMap_map]
        refine hFlatFilter tris (fun f => decide (z ∈ f)) (locLk z') (fun f => sub1 (f \ {z})) ?_
        intro f hf
        by_cases hzf : z ∈ f
        · simp only [decide_eq_true hzf, ↓reduceIte]
          by_cases hsplit : x ∈ f ∧ y ∈ f
          · have hf_eq : f = {x, y, z} := hUniqueZ f hf hsplit hzf
            subst hf_eq
            have hsdiff_xy : ({x, y, z} : Finset (Fin n)) \ {z} = {x, y} :=
              hTriSdiff3 x y z hzx.symm hzy.symm
            rw [hsdiff_xy]
            dsimp only [sub1]
            simp only [↓reduceIte]
            dsimp only [locLk]
            have hEm : emit {x, y, z} = [{x', m, z'}, {m, y', z'}] := by
              dsimp only [emit]
              simp only [hsplit, and_self, ↓reduceIte, hImgRepY_tri z hzy, hImgRepX_tri z hzx, z']
            have hc1 : z' ∈ ({x', m, z'} : Finset (Fin (n + 1))) := by simp
            have hc2 : z' ∈ ({m, y', z'} : Finset (Fin (n + 1))) := by simp
            rw [hEm, hFltMem2_both z' _ _ hc1 hc2, List.map_cons, List.map_cons, List.map_nil]
            rw [hTriSdiff3 x' m z' hz'_ne_x'.symm (hm_ne_cast z),
              hTriSdiff3 m y' z' (hm_ne_cast z) hz'_ne_y'.symm]
          · have hne_xy : f \ {z} ≠ {x, y} := by
              intro hEq
              have hx_in : x ∈ f \ {z} := hEq ▸ by simp
              have hy_in : y ∈ f \ {z} := hEq ▸ by simp
              exact hsplit ⟨(Finset.mem_sdiff.mp hx_in).1, (Finset.mem_sdiff.mp hy_in).1⟩
            dsimp only [sub1, locLk, emit]
            simp only [hne_xy, hsplit, ↓reduceIte]
            have hc0 : z' ∈ f.image Fin.castSucc :=
              Finset.mem_image_of_mem _ hzf
            rw [hFltMem1_pos z' _ hc0, List.map_cons, List.map_nil,
              hImgSdiff Fin.castSucc hInj_cast f z]
        · simp only [decide_eq_false hzf, Bool.false_eq_true, ↓reduceIte]
          dsimp only [locLk, emit]
          split_ifs with hsplit
          · have hn1 : z' ∉ f.image (fc1iRepVert y) :=
              fun h => hzf ((hMem_cast_rep y z f).mp h).2
            have hn2 : z' ∉ f.image (fc1iRepVert x) :=
              fun h => hzf ((hMem_cast_rep x z f).mp h).2
            simp [hn1, hn2]
          · have hn0 : z' ∉ f.image Fin.castSucc :=
              fun h => hzf (hInj_cast.mem_finset_image.mp h)
            simp [hn0]
      · refine List.Nodup.map_on ?_ (hNodup.filter _)
        intro f₁ hf₁ f₂ hf₂ hEq
        have hz₁ : z ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
        have hz₂ : z ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
        calc f₁ = insert z (f₁.erase z) := (Finset.insert_erase hz₁).symm
          _ = insert z (f₁ \ {z}) := by rw [Finset.sdiff_singleton_eq_erase]
          _ = insert z (f₂ \ {z}) := by rw [hEq]
          _ = insert z (f₂.erase z) := by rw [Finset.sdiff_singleton_eq_erase]
          _ = f₂ := Finset.insert_erase hz₂
      · dsimp only [lkE]
        refine List.mem_map.mpr ⟨{x, y, z},
          List.mem_filter.mpr ⟨hfz_tris, decide_eq_true (by simp)⟩, ?_⟩
        exact hTriSdiff3 x y z hzx.symm hzy.symm

    
    have hLk_other : ∀ v : Fin n, v ≠ x → v ≠ y → v ≠ z₁ → v ≠ z₂ →
        lkE' (Fin.castSucc v) = (lkE v).map (fun s => s.image Fin.castSucc) := by
      intro v hvx hvy hvz1 hvz2
      let v' := Fin.castSucc v
      rw [hLkE'_eq_flat v']
      have hNoSplitV : ∀ f ∈ tris, x ∈ f ∧ y ∈ f → v ∉ f := by
        intro f hf hsplit hvf
        have hf_flt : f ∈ tris.filter (fun g => decide ({x, y} ⊆ g)) :=
          List.mem_filter.mpr ⟨hf, decide_eq_true ((hPairSubIff f).mpr hsplit)⟩
        rw [hFilterPair] at hf_flt
        rcases List.mem_cons.mp hf_flt with rfl | hr
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
          rcases hvf with rfl | rfl | rfl
          · exact hvx rfl
          · exact hvy rfl
          · exact hvz1 rfl
        · rcases List.mem_singleton.mp hr with rfl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
          rcases hvf with rfl | rfl | rfl
          · exact hvx rfl
          · exact hvy rfl
          · exact hvz2 rfl
      have hEqFlat := hFlatFilter tris (fun f => decide (v ∈ f)) (locLk v')
        (fun f => [(f \ {v}).image Fin.castSucc])
        (fun f hf => by
          by_cases hvf : v ∈ f
          · have hnxy : ¬ (x ∈ f ∧ y ∈ f) := fun h => hNoSplitV f hf h hvf
            simp only [decide_eq_true hvf, ↓reduceIte]
            dsimp only [locLk, emit]
            simp only [hnxy, ↓reduceIte]
            have hc0 : v' ∈ f.image Fin.castSucc :=
              Finset.mem_image_of_mem _ hvf
            rw [hFltMem1_pos v' _ hc0, List.map_cons, List.map_nil,
              hImgSdiff Fin.castSucc hInj_cast f v]
          · simp only [decide_eq_false hvf, Bool.false_eq_true, ↓reduceIte]
            dsimp only [locLk, emit]
            split_ifs with hsplit
            · have hn1 : v' ∉ f.image (fc1iRepVert y) :=
                fun h => hvf ((hMem_cast_rep y v f).mp h).2
              have hn2 : v' ∉ f.image (fc1iRepVert x) :=
                fun h => hvf ((hMem_cast_rep x v f).mp h).2
              simp [hn1, hn2]
            · have hn0 : v' ∉ f.image Fin.castSucc :=
                fun h => hvf (hInj_cast.mem_finset_image.mp h)
              simp [hn0])
      rw [hEqFlat, hFlatSingletonEqMap]
      dsimp only [lkE]
      rw [List.map_map]
      rfl

    have hUniqueZ1 : ∀ f ∈ tris, x ∈ f ∧ y ∈ f → z₁ ∈ f → f = {x, y, z₁} := by
      intro f hf hsplit hz1f
      have hf_flt : f ∈ tris.filter (fun g => decide ({x, y} ⊆ g)) :=
        List.mem_filter.mpr ⟨hf, decide_eq_true ((hPairSubIff f).mpr hsplit)⟩
      rw [hFilterPair] at hf_flt
      rcases List.mem_cons.mp hf_flt with rfl | hr
      · rfl
      · rcases List.mem_singleton.mp hr with rfl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1f
        rcases hz1f with rfl | rfl | rfl
        · exact absurd rfl hz1x
        · exact absurd rfl hz1y
        · exact absurd rfl hz12

    have hUniqueZ2 : ∀ f ∈ tris, x ∈ f ∧ y ∈ f → z₂ ∈ f → f = {x, y, z₂} := by
      intro f hf hsplit hz2f
      have hf_flt : f ∈ tris.filter (fun g => decide ({x, y} ⊆ g)) :=
        List.mem_filter.mpr ⟨hf, decide_eq_true ((hPairSubIff f).mpr hsplit)⟩
      rw [hFilterPair] at hf_flt
      rcases List.mem_cons.mp hf_flt with rfl | hr
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz2f
        rcases hz2f with rfl | rfl | rfl
        · exact absurd rfl hz2x
        · exact absurd rfl hz2y
        · exact absurd rfl hz12.symm
      · exact List.mem_singleton.mp hr

    have hNotBdry_m : ¬ ∃ e' ∈ surf2BdryEdges (n + 1) tris', m ∈ e' := by
      rintro ⟨e', he', hme'⟩
      rcases (hBdryIff e').mp he' with ⟨e, _, rfl⟩
      exact hNotMem_last_cast e hme'

    have hBdryVert_iff : ∀ v : Fin n,
        (∃ e' ∈ surf2BdryEdges (n + 1) tris', Fin.castSucc v ∈ e') ↔
          (∃ e ∈ surf2BdryEdges n tris, v ∈ e) := by
      intro v
      constructor
      · rintro ⟨e', he', hv'⟩
        rcases (hBdryIff e').mp he' with ⟨e, he, rfl⟩
        exact ⟨e, he, hInj_cast.mem_finset_image.mp hv'⟩
      · rintro ⟨e, he, hv⟩
        exact ⟨e.image Fin.castSucc, (hBdryIff _).mpr ⟨e, he, rfl⟩,
          Finset.mem_image_of_mem _ hv⟩

    let LinkTransProp : List (Finset (Fin n)) → List (Finset (Fin (n + 1))) → Prop :=
      fun E M =>
        (IsSimpleGraphConn (lkV E) E → IsSimpleGraphConn (lkV' M) M) ∧
        ((lkV' M).filter (fun u' => (M.filter (fun s' => decide (u' ∈ s'))).length = 1)).card =
          ((lkV E).filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card ∧
        ((∀ u ∈ lkV E, (E.filter (fun s => decide (u ∈ s))).length = 2) →
          ∀ u' ∈ lkV' M, (M.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
        ((∀ u ∈ lkV E,
            (E.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (E.filter (fun s => decide (u ∈ s))).length = 2) →
          ∀ u' ∈ lkV' M,
            (M.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (M.filter (fun s' => decide (u' ∈ s'))).length = 2)

    have hTransferVert : ∀ v ∈ surf2Verts n tris, LinkTransProp (lkE v) (lkE' (Fin.castSucc v)) := by
      intro v _
      by_cases hvx : v = x
      · subst hvx
        exact Eq.mpr (congrArg (LinkTransProp (lkE v)) hLk_x)
          (h1DRelabel (lkE v) (fc1iRepVert y) (hInj_rep y))
      · by_cases hvy : v = y
        · subst hvy
          exact Eq.mpr (congrArg (LinkTransProp (lkE v)) hLk_y)
            (h1DRelabel (lkE v) (fc1iRepVert x) (hInj_rep x))
        · by_cases hvz1 : v = z₁
          · subst hvz1
            obtain ⟨hEq1, hNd1, hMem1⟩ := hLk_z v hvx hvy hf₁_tris hUniqueZ1
            exact Eq.mpr (congrArg (LinkTransProp (lkE v)) hEq1)
              (h1DSubdiv (lkE v) hNd1 hMem1)
          · by_cases hvz2 : v = z₂
            · subst hvz2
              obtain ⟨hEq2, hNd2, hMem2⟩ := hLk_z v hvx hvy hf₂_tris hUniqueZ2
              exact Eq.mpr (congrArg (LinkTransProp (lkE v)) hEq2)
                (h1DSubdiv (lkE v) hNd2 hMem2)
            · exact Eq.mpr (congrArg (LinkTransProp (lkE v)) (hLk_other v hvx hvy hvz1 hvz2))
                (h1DRelabel (lkE v) Fin.castSucc hInj_cast)

    refine ⟨?_, ?_⟩
    · intro hLinks v' hv'
      refine Fin.lastCases ?_ (fun v => ?_) v' hv'
      · intro _
        change IsSimpleGraphConn (lkV' (lkE' m)) (lkE' m) ∧
          ∀ u' ∈ lkV' (lkE' m), ((lkE' m).filter (fun s' => decide (u' ∈ s'))).length = 2
        rw [hLk_m]
        exact h1DCycle4
      · intro hv_mem'
        simp only [hVertsEq', Finset.mem_insert, hCast_ne_m v, false_or,
          hInj_cast.mem_finset_image] at hv_mem'
        obtain ⟨hConn_v, hDeg2_v⟩ := hLinks v hv_mem'
        obtain ⟨hConn_tr, _, hDeg2_tr, _⟩ := hTransferVert v hv_mem'
        exact ⟨hConn_tr hConn_v, hDeg2_tr hDeg2_v⟩
    · intro hLinks v' hv'
      refine Fin.lastCases ?_ (fun v => ?_) v' hv'
      · intro _
        change IsSimpleGraphConn (lkV' (lkE' m)) (lkE' m) ∧
          ((∃ e' ∈ surf2BdryEdges (n + 1) tris', m ∈ e') → _) ∧
          ((¬ ∃ e' ∈ surf2BdryEdges (n + 1) tris', m ∈ e') →
            ∀ u' ∈ lkV' (lkE' m), ((lkE' m).filter (fun s' => decide (u' ∈ s'))).length = 2)
        rw [hLk_m]
        exact ⟨h1DCycle4.1, fun h => absurd h hNotBdry_m, fun _ => h1DCycle4.2⟩
      · intro hv_mem'
        simp only [hVertsEq', Finset.mem_insert, hCast_ne_m v, false_or,
          hInj_cast.mem_finset_image] at hv_mem'
        obtain ⟨hConn_v, hBdry_v, hInt_v⟩ := hLinks v hv_mem'
        obtain ⟨hConn_tr, hCard1_tr, hDeg2_tr, hDeg12_tr⟩ := hTransferVert v hv_mem'
        refine ⟨hConn_tr hConn_v, ?_, ?_⟩
        · intro hEx'
          obtain ⟨hc1, hd12⟩ := hBdry_v ((hBdryVert_iff v).mp hEx')
          exact ⟨hCard1_tr.trans hc1, hDeg12_tr hd12⟩
        · intro hNex'
          exact hDeg2_tr (hInt_v (fun hEx => hNex' ((hBdryVert_iff v).mpr hEx)))

  
  constructor
  · rintro ⟨⟨_, hNodup, hCard3, hMult2All, hLinks⟩, hConn, hEuler2⟩
    obtain ⟨hNe', hNodup', hCard3', hLen', hVertsEq', hVertsCard', hConnImp,
        z₁, z₂, hz12, hz1x, hz1y, hz2x, hz2y, hFilterPair⟩ := hPillar1 hNodup hCard3
    obtain ⟨hEdgesCard', hMult2Imp, _, hBdryIff, _⟩ :=
      hPillar2 z₁ z₂ hCard3 hz12 hz1x hz1y hz2x hz2y hFilterPair
    obtain ⟨hLinksClosedImp, _⟩ :=
      hPillar4 z₁ z₂ hNodup hz12 hz1x hz1y hz2x hz2y hFilterPair hVertsEq' hBdryIff
    have hEuler' :
        ((surf2Verts (n + 1) tris').card : ℤ) - ((surf2Edges (n + 1) tris').card : ℤ) +
          (tris'.length : ℤ) = 2 := by
      rw [hVertsCard', hEdgesCard', hLen']
      push_cast
      linarith
    exact ⟨⟨hNe', hNodup', hCard3', hMult2Imp hMult2All, hLinksClosedImp hLinks⟩,
      hConnImp hConn, hEuler'⟩
  · rintro ⟨_, hNodup, hCard3, hMult12All, hLinks, hConn, ⟨e₀, he₀⟩, hBdryWalk, hEuler1⟩
    obtain ⟨hNe', hNodup', hCard3', hLen', hVertsEq', hVertsCard', hConnImp,
        z₁, z₂, hz12, hz1x, hz1y, hz2x, hz2y, hFilterPair⟩ := hPillar1 hNodup hCard3
    obtain ⟨hEdgesCard', _, hMult12Imp, hBdryIff, hBdryWalkImp⟩ :=
      hPillar2 z₁ z₂ hCard3 hz12 hz1x hz1y hz2x hz2y hFilterPair
    obtain ⟨_, hLinksDiskImp⟩ :=
      hPillar4 z₁ z₂ hNodup hz12 hz1x hz1y hz2x hz2y hFilterPair hVertsEq' hBdryIff
    have hEuler' :
        ((surf2Verts (n + 1) tris').card : ℤ) - ((surf2Edges (n + 1) tris').card : ℤ) +
          (tris'.length : ℤ) = 1 := by
      rw [hVertsCard', hEdgesCard', hLen']
      push_cast
      linarith
    exact ⟨⟨hNe', hNodup', hCard3', hMult12Imp hMult12All, hLinksDiskImp hLinks,
      hConnImp hConn, ⟨e₀.image Fin.castSucc, (hBdryIff _).mpr ⟨e₀, he₀, rfl⟩⟩,
      hBdryWalkImp hBdryWalk, hEuler'⟩, hBdryIff⟩


theorem c2is_surf2_path_susp_and_bdry_edge_subdiv : (∀ (m : ℕ) (p_a p_b : Fin m) (C : List (Finset (Fin m))),
      p_a ≠ p_b →
      C ≠ [] →
      C.Nodup →
      (∀ s ∈ C, s.card = 2 ∧ p_a ∉ s ∧ p_b ∉ s) →
      let V_C := Finset.univ.filter (fun u : Fin m => ∃ s ∈ C, u ∈ s)
      let tris_susp := C.flatMap (fun s => [insert p_a s, insert p_b s])
      IsSimpleGraphConn V_C C →
      (V_C.filter (fun u => (C.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
      (∀ u ∈ V_C,
        (C.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (C.filter (fun s => decide (u ∈ s))).length = 2) →
      IsCombDisk2 m tris_susp) ∧
    (∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y : Fin n),
      x ≠ y →
      {x, y} ∈ surf2BdryEdges n tris →
      let tris' := tris.flatMap (fun f =>
        if x ∈ f ∧ y ∈ f then
          [f.image (fc1iRepVert y), f.image (fc1iRepVert x)]
        else
          [f.image Fin.castSucc])
      IsCombDisk2 n tris →
      IsCombDisk2 (n + 1) tris' ∧
      ∀ e' : Finset (Fin (n + 1)),
        e' ∈ surf2BdryEdges (n + 1) tris' ↔
          (∃ e ∈ surf2BdryEdges n tris, e ≠ {x, y} ∧ e' = e.image Fin.castSucc) ∨
          e' = {x.castSucc, Fin.last n} ∨
          e' = {Fin.last n, y.castSucc}) :=
by
  
  have hPath2Link : ∀ {N : ℕ} (a b c : Fin N),
      a ≠ b → a ≠ c → b ≠ c →
      let E : List (Finset (Fin N)) := [{a, c}, {b, c}]
      let V : Finset (Fin N) := Finset.univ.filter (fun u => ∃ s ∈ E, u ∈ s)
      IsSimpleGraphConn V E ∧
      (V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      (∀ u ∈ V,
        (E.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (E.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro N a b c hab hac hbc E V
    have hV_eq : V = {a, b, c} := by
      ext u
      simp only [V, E, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, hs, hu⟩
        rcases hs with rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu <;> tauto
      · rintro (hua | hub | huc)
        · rw [hua]; exact ⟨{a, c}, Or.inl rfl, by simp⟩
        · rw [hub]; exact ⟨{b, c}, Or.inr rfl, by simp⟩
        · rw [huc]; exact ⟨{a, c}, Or.inl rfl, by simp⟩
    have hDeg_a : (E.filter (fun s => decide (a ∈ s))).length = 1 := by
      have h1 : decide (a ∈ ({a, c} : Finset (Fin N))) = true := by simp
      have h2 : decide (a ∈ ({b, c} : Finset (Fin N))) = false := by simp [hab, hac]
      simp only [E, List.filter_cons, List.filter_nil, h1, h2]
      rfl
    have hDeg_b : (E.filter (fun s => decide (b ∈ s))).length = 1 := by
      have h1 : decide (b ∈ ({a, c} : Finset (Fin N))) = false := by simp [hab.symm, hbc]
      have h2 : decide (b ∈ ({b, c} : Finset (Fin N))) = true := by simp
      simp only [E, List.filter_cons, List.filter_nil, h1, h2]
      rfl
    have hDeg_c : (E.filter (fun s => decide (c ∈ s))).length = 2 := by
      have h1 : decide (c ∈ ({a, c} : Finset (Fin N))) = true := by simp
      have h2 : decide (c ∈ ({b, c} : Finset (Fin N))) = true := by simp
      simp only [E, List.filter_cons, List.filter_nil, h1, h2]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨c, by rw [hV_eq]; simp⟩, ?_⟩
      intro u hu v hv
      have hToC : ∀ w ∈ V,
          Relation.ReflTransGen (fun x y => ∃ s ∈ E, x ∈ s ∧ y ∈ s) w c ∧
          Relation.ReflTransGen (fun x y => ∃ s ∈ E, x ∈ s ∧ y ∈ s) c w := by
        intro w hw
        rw [hV_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwa | hwb | hwc
        · rw [hwa]
          exact ⟨Relation.ReflTransGen.single ⟨{a, c}, by simp [E], by simp, by simp⟩,
            Relation.ReflTransGen.single ⟨{a, c}, by simp [E], by simp, by simp⟩⟩
        · rw [hwb]
          exact ⟨Relation.ReflTransGen.single ⟨{b, c}, by simp [E], by simp, by simp⟩,
            Relation.ReflTransGen.single ⟨{b, c}, by simp [E], by simp, by simp⟩⟩
        · rw [hwc]
          exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      exact (hToC u hu).1.trans (hToC v hv).2
    · have hFiltEq :
          V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1) = {a, b} := by
        ext u
        rw [Finset.mem_filter, hV_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hua | hub | huc, hlen⟩
          · exact Or.inl hua
          · exact Or.inr hub
          · rw [huc, hDeg_c] at hlen; omega
        · rintro (hua | hub)
          · rw [hua]; exact ⟨Or.inl rfl, hDeg_a⟩
          · rw [hub]; exact ⟨Or.inr (Or.inl rfl), hDeg_b⟩
      rw [hFiltEq]
      exact Finset.card_pair hab
    · intro u hu
      rw [hV_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hua | hub | huc
      · rw [hua]; exact Or.inl hDeg_a
      · rw [hub]; exact Or.inl hDeg_b
      · rw [huc]; exact Or.inr hDeg_c

  
  have hCycle4Link : ∀ {N : ℕ} (a b c d : Fin N),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      let E : List (Finset (Fin N)) := [{a, c}, {b, c}, {a, d}, {b, d}]
      let V : Finset (Fin N) := Finset.univ.filter (fun u => ∃ s ∈ E, u ∈ s)
      IsSimpleGraphConn V E ∧
      (∀ u ∈ V, (E.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro N a b c d hab hac had hbc hbd hcd E V
    have hV_eq : V = {a, b, c, d} := by
      ext u
      simp only [V, E, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, hs, hu⟩
        rcases hs with rfl | rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu <;> tauto
      · rintro (hua | hub | huc | hud)
        · rw [hua]; exact ⟨{a, c}, Or.inl rfl, by simp⟩
        · rw [hub]; exact ⟨{b, c}, Or.inr (Or.inl rfl), by simp⟩
        · rw [huc]; exact ⟨{a, c}, Or.inl rfl, by simp⟩
        · rw [hud]; exact ⟨{a, d}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    refine ⟨?_, ?_⟩
    · refine ⟨⟨a, by rw [hV_eq]; simp⟩, ?_⟩
      intro u hu v hv
      have hToA : ∀ w ∈ V,
          Relation.ReflTransGen (fun x y => ∃ s ∈ E, x ∈ s ∧ y ∈ s) w a ∧
          Relation.ReflTransGen (fun x y => ∃ s ∈ E, x ∈ s ∧ y ∈ s) a w := by
        intro w hw
        rw [hV_eq] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwa | hwb | hwc | hwd
        · rw [hwa]; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        · rw [hwb]
          have hbc_step : Relation.ReflTransGen (fun x y => ∃ s ∈ E, x ∈ s ∧ y ∈ s) b c :=
            Relation.ReflTransGen.single ⟨{b, c}, by simp [E], by simp, by simp⟩
          have hcb_step : Relation.ReflTransGen (fun x y => ∃ s ∈ E, x ∈ s ∧ y ∈ s) c b :=
            Relation.ReflTransGen.single ⟨{b, c}, by simp [E], by simp, by simp⟩
          have hca_step : Relation.ReflTransGen (fun x y => ∃ s ∈ E, x ∈ s ∧ y ∈ s) c a :=
            Relation.ReflTransGen.single ⟨{a, c}, by simp [E], by simp, by simp⟩
          have hac_step : Relation.ReflTransGen (fun x y => ∃ s ∈ E, x ∈ s ∧ y ∈ s) a c :=
            Relation.ReflTransGen.single ⟨{a, c}, by simp [E], by simp, by simp⟩
          exact ⟨hbc_step.trans hca_step, hac_step.trans hcb_step⟩
        · rw [hwc]
          exact ⟨Relation.ReflTransGen.single ⟨{a, c}, by simp [E], by simp, by simp⟩,
            Relation.ReflTransGen.single ⟨{a, c}, by simp [E], by simp, by simp⟩⟩
        · rw [hwd]
          exact ⟨Relation.ReflTransGen.single ⟨{a, d}, by simp [E], by simp, by simp⟩,
            Relation.ReflTransGen.single ⟨{a, d}, by simp [E], by simp, by simp⟩⟩
      exact (hToA u hu).1.trans (hToA v hv).2
    · intro u hu
      rw [hV_eq] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hua | hub | huc | hud
      · rw [hua]
        have h1 : decide (a ∈ ({a, c} : Finset (Fin N))) = true := by simp
        have h2 : decide (a ∈ ({b, c} : Finset (Fin N))) = false := by simp [hab, hac]
        have h3 : decide (a ∈ ({a, d} : Finset (Fin N))) = true := by simp
        have h4 : decide (a ∈ ({b, d} : Finset (Fin N))) = false := by simp [hab, had]
        simp only [E, List.filter_cons, List.filter_nil, h1, h2, h3, h4]; rfl
      · rw [hub]
        have h1 : decide (b ∈ ({a, c} : Finset (Fin N))) = false := by simp [hab.symm, hbc]
        have h2 : decide (b ∈ ({b, c} : Finset (Fin N))) = true := by simp
        have h3 : decide (b ∈ ({a, d} : Finset (Fin N))) = false := by simp [hab.symm, hbd]
        have h4 : decide (b ∈ ({b, d} : Finset (Fin N))) = true := by simp
        simp only [E, List.filter_cons, List.filter_nil, h1, h2, h3, h4]; rfl
      · rw [huc]
        have h1 : decide (c ∈ ({a, c} : Finset (Fin N))) = true := by simp
        have h2 : decide (c ∈ ({b, c} : Finset (Fin N))) = true := by simp
        have h3 : decide (c ∈ ({a, d} : Finset (Fin N))) = false := by simp [hac.symm, hcd]
        have h4 : decide (c ∈ ({b, d} : Finset (Fin N))) = false := by simp [hbc.symm, hcd]
        simp only [E, List.filter_cons, List.filter_nil, h1, h2, h3, h4]; rfl
      · rw [hud]
        have h1 : decide (d ∈ ({a, c} : Finset (Fin N))) = false := by simp [had.symm, hcd.symm]
        have h2 : decide (d ∈ ({b, c} : Finset (Fin N))) = false := by simp [hbd.symm, hcd.symm]
        have h3 : decide (d ∈ ({a, d} : Finset (Fin N))) = true := by simp
        have h4 : decide (d ∈ ({b, d} : Finset (Fin N))) = true := by simp
        simp only [E, List.filter_cons, List.filter_nil, h1, h2, h3, h4]; rfl

  constructor
  
  
  
  · intro m p_a p_b C hp_ne hC_ne hC_nd hC_s V_C tris_susp hConn_C hDeg1_card hDeg12_C
    obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil C hC_ne
    have hs₀_card : s₀.card = 2 := (hC_s s₀ hs₀).1
    obtain ⟨u₀, hu₀_s₀⟩ := Finset.card_pos.mp (by omega : 0 < s₀.card)
    have hu₀_VC : u₀ ∈ V_C := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, s₀, hs₀, hu₀_s₀⟩

    have hVC_ne_poles : ∀ u ∈ V_C, u ≠ p_a ∧ u ≠ p_b := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hu_s⟩
      exact ⟨fun h => (hC_s s hs).2.1 (h ▸ hu_s), fun h => (hC_s s hs).2.2 (h ▸ hu_s)⟩
    have hpa_not_VC : p_a ∉ V_C := fun h => (hVC_ne_poles p_a h).1 rfl
    have hpb_not_VC : p_b ∉ V_C := fun h => (hVC_ne_poles p_b h).2 rfl

    
    let degC : Fin m → ℕ := fun u => (C.filter (fun s => decide (u ∈ s))).length
    let V₁ : Finset (Fin m) := V_C.filter (fun u => degC u = 1)
    have hV₁_card : V₁.card = 2 := hDeg1_card
    obtain ⟨c₁, c₂, hc12_ne, hV₁_eq⟩ := Finset.card_eq_two.mp hV₁_card
    have hc₁_mem : c₁ ∈ V₁ := by rw [hV₁_eq]; simp
    have hc₂_mem : c₂ ∈ V₁ := by rw [hV₁_eq]; simp
    have hc₁_VC : c₁ ∈ V_C := (Finset.mem_filter.mp hc₁_mem).1
    have hc₂_VC : c₂ ∈ V_C := (Finset.mem_filter.mp hc₂_mem).1
    have hc₁_deg1 : degC c₁ = 1 := (Finset.mem_filter.mp hc₁_mem).2
    have hc₂_deg1 : degC c₂ = 1 := (Finset.mem_filter.mp hc₂_mem).2

    have hSumList : ∀ (L : List (Finset (Fin m))),
        (∀ s ∈ L, s.card = 2 ∧ s ⊆ V_C) →
        (∑ u ∈ V_C, (L.filter (fun s => decide (u ∈ s))).length) = 2 * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons s tl ih =>
        have hs_info := hL s (List.mem_cons_self ..)
        have htl_info : ∀ t ∈ tl, t.card = 2 ∧ t ⊆ V_C :=
          fun t ht => hL t (List.mem_cons_of_mem s ht)
        have hPoint : ∀ u ∈ V_C,
            ((s :: tl).filter (fun t => decide (u ∈ t))).length =
              (if u ∈ s then 1 else 0) + (tl.filter (fun t => decide (u ∈ t))).length := by
          intro u _
          by_cases hus : u ∈ s
          · simp [hus]; omega
          · simp [hus]
        rw [Finset.sum_congr rfl hPoint, Finset.sum_add_distrib, ih htl_info]
        have hBoole : (∑ u ∈ V_C, if u ∈ s then (1 : ℕ) else 0) = 2 := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hEqS : V_C.filter (fun u => u ∈ s) = s := by
            ext u
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hs_info.2 h, h⟩⟩
          rw [hEqS]
          exact hs_info.1
        rw [hBoole, List.length_cons]
        omega

    have hSumDegC : (∑ u ∈ V_C, degC u) = 2 * C.length := by
      refine hSumList C (fun s hs => ⟨(hC_s s hs).1, ?_⟩)
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hu⟩

    have hVC_card : V_C.card = C.length + 1 := by
      have hSub : V₁ ⊆ V_C := Finset.filter_subset _ V_C
      have hSplit := Finset.sum_sdiff hSub (f := degC)
      have hSumV₁ : (∑ u ∈ V₁, degC u) = 2 := by
        have h1 : ∀ u ∈ V₁, degC u = 1 := fun u hu => (Finset.mem_filter.mp hu).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hV₁_card]
      have hSumSdiff : (∑ u ∈ V_C \ V₁, degC u) = (V_C \ V₁).card * 2 := by
        have h2 : ∀ u ∈ V_C \ V₁, degC u = 2 := by
          intro u hu
          have hu_VC : u ∈ V_C := (Finset.mem_sdiff.mp hu).1
          have hu_not : u ∉ V₁ := (Finset.mem_sdiff.mp hu).2
          have hne1 : degC u ≠ 1 := fun h => hu_not (Finset.mem_filter.mpr ⟨hu_VC, h⟩)
          rcases hDeg12_C u hu_VC with h | h
          · exact absurd h hne1
          · exact h
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
      have hCardSdiff := Finset.card_sdiff_add_card_eq_card hSub
      rw [hSumSdiff, hSumV₁, hSumDegC] at hSplit
      rw [hV₁_card] at hCardSdiff
      omega

    
    have hMemSusp : ∀ f : Finset (Fin m),
        f ∈ tris_susp ↔ ∃ s ∈ C, f = insert p_a s ∨ f = insert p_b s := by
      intro f
      simp only [tris_susp, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

    have hSusp_ne : tris_susp ≠ [] := by
      intro hNil
      have hMem : insert p_a s₀ ∈ tris_susp := (hMemSusp _).mpr ⟨s₀, hs₀, Or.inl rfl⟩
      rw [hNil] at hMem
      exact List.not_mem_nil hMem

    have hSusp_len : tris_susp.length = 2 * C.length := by
      have hAux : ∀ L : List (Finset (Fin m)),
          (L.flatMap (fun s => [insert p_a s, insert p_b s])).length = 2 * L.length := by
        intro L
        induction L with
        | nil => simp
        | cons s tl ih => simp [List.flatMap_cons, ih]; omega
      exact hAux C

    have hSusp_card3 : ∀ f ∈ tris_susp, f.card = 3 := by
      intro f hf
      rcases (hMemSusp f).mp hf with ⟨s, hs, rfl | rfl⟩
      · rw [Finset.card_insert_of_notMem (hC_s s hs).2.1, (hC_s s hs).1]
      · rw [Finset.card_insert_of_notMem (hC_s s hs).2.2, (hC_s s hs).1]

    have hSusp_nd : tris_susp.Nodup := by
      have hAux : ∀ L : List (Finset (Fin m)),
          L.Nodup →
          (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) →
          (L.flatMap (fun s => [insert p_a s, insert p_b s])).Nodup := by
        intro L hL_nd hL_p
        induction L with
        | nil => simp
        | cons s tl ih =>
          rw [List.nodup_cons] at hL_nd
          have hs_p := hL_p s (List.mem_cons_self ..)
          have htl_p : ∀ t ∈ tl, p_a ∉ t ∧ p_b ∉ t :=
            fun t ht => hL_p t (List.mem_cons_of_mem s ht)
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨?_, ?_, ih hL_nd.2 htl_p⟩
          · intro hIn
            rcases List.mem_cons.mp hIn with hEq | hInTl
            · have hpa_in : p_a ∈ insert p_b s := hEq ▸ Finset.mem_insert_self p_a s
              rcases Finset.mem_insert.mp hpa_in with h | h
              · exact hp_ne h
              · exact hs_p.1 h
            · rcases List.mem_flatMap.mp hInTl with ⟨t, ht, hMem⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with hEq | hEq
              · have her : (insert p_a s).erase p_a = (insert p_a t).erase p_a := by rw [hEq]
                rw [Finset.erase_insert hs_p.1, Finset.erase_insert (htl_p t ht).1] at her
                exact hL_nd.1 (her ▸ ht)
              · have hpa_in : p_a ∈ insert p_b t := hEq ▸ Finset.mem_insert_self p_a s
                rcases Finset.mem_insert.mp hpa_in with h | h
                · exact hp_ne h
                · exact (htl_p t ht).1 h
          · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
            rintro ⟨t, ht, hEq | hEq⟩
            · have hpa_in : p_a ∈ insert p_b s := hEq.symm ▸ Finset.mem_insert_self p_a t
              rcases Finset.mem_insert.mp hpa_in with h | h
              · exact hp_ne h
              · exact hs_p.1 h
            · have her : (insert p_b s).erase p_b = (insert p_b t).erase p_b := by rw [hEq]
              rw [Finset.erase_insert hs_p.2, Finset.erase_insert (htl_p t ht).2] at her
              exact hL_nd.1 (her ▸ ht)
      exact hAux C hC_nd (fun s hs => (hC_s s hs).2)

    have hVertsSusp : surf2Verts m tris_susp = insert p_a (insert p_b V_C) := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, hMemSusp,
        Finset.mem_insert, V_C]
      constructor
      · rintro ⟨f, ⟨s, hs, rfl | rfl⟩, hv⟩
        · rcases Finset.mem_insert.mp hv with hva | hvs
          · exact Or.inl hva
          · exact Or.inr (Or.inr ⟨s, hs, hvs⟩)
        · rcases Finset.mem_insert.mp hv with hvb | hvs
          · exact Or.inr (Or.inl hvb)
          · exact Or.inr (Or.inr ⟨s, hs, hvs⟩)
      · rintro (hva | hvb | ⟨s, hs, hvs⟩)
        · rw [hva]; exact ⟨insert p_a s₀, ⟨s₀, hs₀, Or.inl rfl⟩, Finset.mem_insert_self _ _⟩
        · rw [hvb]; exact ⟨insert p_b s₀, ⟨s₀, hs₀, Or.inr rfl⟩, Finset.mem_insert_self _ _⟩
        · exact ⟨insert p_a s, ⟨s, hs, Or.inl rfl⟩, Finset.mem_insert_of_mem hvs⟩

    have hVertsSusp_card : (surf2Verts m tris_susp).card = C.length + 3 := by
      rw [hVertsSusp,
        Finset.card_insert_of_notMem (by simp [hp_ne, hpa_not_VC]),
        Finset.card_insert_of_notMem hpb_not_VC, hVC_card]

    have hSusp_conn : IsSimpleGraphConn (surf2Verts m tris_susp) tris_susp := by
      refine ⟨⟨p_a, by rw [hVertsSusp]; simp⟩, ?_⟩
      intro u hu v hv
      have hToPa : ∀ w ∈ surf2Verts m tris_susp,
          Relation.ReflTransGen (fun a b => ∃ f ∈ tris_susp, a ∈ f ∧ b ∈ f) w p_a ∧
          Relation.ReflTransGen (fun a b => ∃ f ∈ tris_susp, a ∈ f ∧ b ∈ f) p_a w := by
        intro w hw
        rw [hVertsSusp, Finset.mem_insert, Finset.mem_insert] at hw
        rcases hw with hwa | hwb | hw_VC
        · rw [hwa]; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        · rw [hwb]
          have hfa : insert p_a s₀ ∈ tris_susp := (hMemSusp _).mpr ⟨s₀, hs₀, Or.inl rfl⟩
          have hfb : insert p_b s₀ ∈ tris_susp := (hMemSusp _).mpr ⟨s₀, hs₀, Or.inr rfl⟩
          have h1 : Relation.ReflTransGen (fun a b => ∃ f ∈ tris_susp, a ∈ f ∧ b ∈ f) p_b u₀ :=
            Relation.ReflTransGen.single ⟨insert p_b s₀, hfb,
              Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu₀_s₀⟩
          have h2 : Relation.ReflTransGen (fun a b => ∃ f ∈ tris_susp, a ∈ f ∧ b ∈ f) u₀ p_a :=
            Relation.ReflTransGen.single ⟨insert p_a s₀, hfa,
              Finset.mem_insert_of_mem hu₀_s₀, Finset.mem_insert_self _ _⟩
          have h3 : Relation.ReflTransGen (fun a b => ∃ f ∈ tris_susp, a ∈ f ∧ b ∈ f) p_a u₀ :=
            Relation.ReflTransGen.single ⟨insert p_a s₀, hfa,
              Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu₀_s₀⟩
          have h4 : Relation.ReflTransGen (fun a b => ∃ f ∈ tris_susp, a ∈ f ∧ b ∈ f) u₀ p_b :=
            Relation.ReflTransGen.single ⟨insert p_b s₀, hfb,
              Finset.mem_insert_of_mem hu₀_s₀, Finset.mem_insert_self _ _⟩
          exact ⟨h1.trans h2, h3.trans h4⟩
        · rcases (Finset.mem_filter.mp hw_VC).2 with ⟨s, hs, hws⟩
          have hfa : insert p_a s ∈ tris_susp := (hMemSusp _).mpr ⟨s, hs, Or.inl rfl⟩
          exact ⟨Relation.ReflTransGen.single ⟨insert p_a s, hfa,
              Finset.mem_insert_of_mem hws, Finset.mem_insert_self _ _⟩,
            Relation.ReflTransGen.single ⟨insert p_a s, hfa,
              Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hws⟩⟩
      exact (hToPa u hu).1.trans (hToPa v hv).2

    
    have hMultEq : ∀ e ∈ C,
        (tris_susp.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      have he_info := hC_s e he
      have hAux : ∀ L : List (Finset (Fin m)),
          L.Nodup →
          (∀ s ∈ L, s.card = 2) →
          ((L.flatMap (fun s => [insert p_a s, insert p_b s])).filter
            (fun f => decide (e ⊆ f))).length =
            if e ∈ L then 2 else 0 := by
        intro L hL_nd hL_c
        induction L with
        | nil => simp
        | cons s tl ih =>
          rw [List.nodup_cons] at hL_nd
          have hs_c : s.card = 2 := hL_c s (List.mem_cons_self ..)
          have htl_c : ∀ t ∈ tl, t.card = 2 := fun t ht => hL_c t (List.mem_cons_of_mem s ht)
          have hSub_a : e ⊆ insert p_a s ↔ e = s := by
            constructor
            · intro hsub
              have hsub' : e ⊆ s := by
                intro x hx
                rcases Finset.mem_insert.mp (hsub hx) with hxp | hxs
                · exact absurd (hxp ▸ hx) he_info.2.1
                · exact hxs
              exact Finset.eq_of_subset_of_card_le hsub' (by omega)
            · intro hes
              rw [hes]
              exact Finset.subset_insert p_a s
          have hSub_b : e ⊆ insert p_b s ↔ e = s := by
            constructor
            · intro hsub
              have hsub' : e ⊆ s := by
                intro x hx
                rcases Finset.mem_insert.mp (hsub hx) with hxp | hxs
                · exact absurd (hxp ▸ hx) he_info.2.2
                · exact hxs
              exact Finset.eq_of_subset_of_card_le hsub' (by omega)
            · intro hes
              rw [hes]
              exact Finset.subset_insert p_b s
          have hDec_a : decide (e ⊆ insert p_a s) = decide (e = s) := decide_eq_decide.mpr hSub_a
          have hDec_b : decide (e ⊆ insert p_b s) = decide (e = s) := decide_eq_decide.mpr hSub_b
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
            hDec_a, hDec_b]
          by_cases hes : e = s
          · have hEqBool : decide (e = s) = true := decide_eq_true hes
            have hMem : e ∈ s :: tl := hes ▸ List.mem_cons_self ..
            have hNot : e ∉ tl := hes ▸ hL_nd.1
            simp only [hEqBool, ↓reduceIte, List.length_cons, ih hL_nd.2 htl_c,
              if_neg hNot, if_pos hMem]
          · simp only [decide_eq_true_eq, hes, ↓reduceIte, ih hL_nd.2 htl_c, List.mem_cons,
              false_or]
      have hRes := hAux C hC_nd (fun s hs => (hC_s s hs).1)
      rw [if_pos he] at hRes
      exact hRes

    have hMultPole : ∀ (p q : Fin m),
        p ≠ q →
        (p = p_a ∧ q = p_b ∨ p = p_b ∧ q = p_a) →
        ∀ u ∈ V_C,
          (tris_susp.filter (fun f => decide (({p, u} : Finset (Fin m)) ⊆ f))).length = degC u := by
      intro p q hpq hpq_cases u hu
      have hu_ne : u ≠ p := by
        rcases hpq_cases with ⟨hp, _⟩ | ⟨hp, _⟩
        · rw [hp]; exact (hVC_ne_poles u hu).1
        · rw [hp]; exact (hVC_ne_poles u hu).2
      have hAux : ∀ L : List (Finset (Fin m)),
          (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) →
          ((L.flatMap (fun s => [insert p_a s, insert p_b s])).filter
            (fun f => decide (({p, u} : Finset (Fin m)) ⊆ f))).length =
            (L.filter (fun s => decide (u ∈ s))).length := by
        intro L hL_p
        induction L with
        | nil => simp
        | cons s tl ih =>
          have hs_p := hL_p s (List.mem_cons_self ..)
          have htl_p : ∀ t ∈ tl, p_a ∉ t ∧ p_b ∉ t :=
            fun t ht => hL_p t (List.mem_cons_of_mem s ht)
          have hSame : (({p, u} : Finset (Fin m)) ⊆ insert p s ↔ u ∈ s) := by
            constructor
            · intro hsub
              have hu_in := hsub (by simp : u ∈ ({p, u} : Finset (Fin m)))
              rcases Finset.mem_insert.mp hu_in with h | h
              · exact absurd h hu_ne
              · exact h
            · intro hus x hx
              rcases Finset.mem_insert.mp hx with hxp | hxu
              · rw [hxp]; exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hxu]
                exact Finset.mem_insert_of_mem hus
          have hDiff : ∀ r : Fin m, r ≠ p → p ∉ s →
              ¬ (({p, u} : Finset (Fin m)) ⊆ insert r s) := by
            intro r hr hps hsub
            have hp_in := hsub (by simp : p ∈ ({p, u} : Finset (Fin m)))
            rcases Finset.mem_insert.mp hp_in with h | h
            · exact hr h.symm
            · exact hps h
          rcases hpq_cases with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · have h1 : decide (({p, u} : Finset (Fin m)) ⊆ insert p_a s) = decide (u ∈ s) := by
              rw [← hp]; exact decide_eq_decide.mpr hSame
            have h2 : decide (({p, u} : Finset (Fin m)) ⊆ insert p_b s) = false := by
              rw [← hq]; exact decide_eq_false (hDiff q hpq.symm (hp ▸ hs_p.1))
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
              h1, h2, Bool.false_eq_true, ↓reduceIte]
            by_cases hus : u ∈ s
            · simp [hus, ih htl_p]
            · simp [hus, ih htl_p]
          · have h1 : decide (({p, u} : Finset (Fin m)) ⊆ insert p_a s) = false := by
              rw [← hq]; exact decide_eq_false (hDiff q hpq.symm (hp ▸ hs_p.2))
            have h2 : decide (({p, u} : Finset (Fin m)) ⊆ insert p_b s) = decide (u ∈ s) := by
              rw [← hp]; exact decide_eq_decide.mpr hSame
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
              h1, h2, Bool.false_eq_true, ↓reduceIte]
            by_cases hus : u ∈ s
            · simp [hus, ih htl_p]
            · simp [hus, ih htl_p]
      exact hAux C (fun s hs => (hC_s s hs).2)

    have hMultPa : ∀ u ∈ V_C,
        (tris_susp.filter (fun f => decide (({p_a, u} : Finset (Fin m)) ⊆ f))).length = degC u :=
      hMultPole p_a p_b hp_ne (Or.inl ⟨rfl, rfl⟩)
    have hMultPb : ∀ u ∈ V_C,
        (tris_susp.filter (fun f => decide (({p_b, u} : Finset (Fin m)) ⊆ f))).length = degC u :=
      hMultPole p_b p_a hp_ne.symm (Or.inr ⟨rfl, rfl⟩)

    let E_eq : Finset (Finset (Fin m)) := C.toFinset
    let E_a : Finset (Finset (Fin m)) := V_C.image (fun u => ({p_a, u} : Finset (Fin m)))
    let E_b : Finset (Finset (Fin m)) := V_C.image (fun u => ({p_b, u} : Finset (Fin m)))

    have hEdgesSusp : surf2Edges m tris_susp = (E_eq ∪ E_a) ∪ E_b := by
      ext e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        E_eq, E_a, E_b, List.mem_toFinset, Finset.mem_image, hMemSusp]
      constructor
      · rintro ⟨he_card, f, ⟨s, hs, rfl | rfl⟩, hef⟩
        · by_cases hpa_e : p_a ∈ e
          · have her_card : (e.erase p_a).card = 1 := by
              rw [Finset.card_erase_of_mem hpa_e, he_card]
            rcases Finset.card_eq_one.mp her_card with ⟨u, hu_eq⟩
            have hu_er : u ∈ e.erase p_a := by rw [hu_eq]; simp
            have hu_ne : u ≠ p_a := (Finset.mem_erase.mp hu_er).1
            have hu_e : u ∈ e := (Finset.mem_erase.mp hu_er).2
            have hu_s : u ∈ s := by
              rcases Finset.mem_insert.mp (hef hu_e) with h | h
              · exact absurd h hu_ne
              · exact h
            have he_eq : ({p_a, u} : Finset (Fin m)) = e := by
              have h1 := Finset.insert_erase hpa_e
              rw [hu_eq] at h1
              exact h1
            exact Or.inl (Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hu_s⟩, he_eq⟩)
          · have he_sub_s : e ⊆ s := by
              intro x hx
              rcases Finset.mem_insert.mp (hef hx) with hxp | hxs
              · exact absurd (hxp ▸ hx) hpa_e
              · exact hxs
            have he_eq_s : e = s :=
              Finset.eq_of_subset_of_card_le he_sub_s (by rw [(hC_s s hs).1, he_card])
            exact Or.inl (Or.inl (he_eq_s ▸ hs))
        · by_cases hpb_e : p_b ∈ e
          · have her_card : (e.erase p_b).card = 1 := by
              rw [Finset.card_erase_of_mem hpb_e, he_card]
            rcases Finset.card_eq_one.mp her_card with ⟨u, hu_eq⟩
            have hu_er : u ∈ e.erase p_b := by rw [hu_eq]; simp
            have hu_ne : u ≠ p_b := (Finset.mem_erase.mp hu_er).1
            have hu_e : u ∈ e := (Finset.mem_erase.mp hu_er).2
            have hu_s : u ∈ s := by
              rcases Finset.mem_insert.mp (hef hu_e) with h | h
              · exact absurd h hu_ne
              · exact h
            have he_eq : ({p_b, u} : Finset (Fin m)) = e := by
              have h1 := Finset.insert_erase hpb_e
              rw [hu_eq] at h1
              exact h1
            exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hu_s⟩, he_eq⟩
          · have he_sub_s : e ⊆ s := by
              intro x hx
              rcases Finset.mem_insert.mp (hef hx) with hxp | hxs
              · exact absurd (hxp ▸ hx) hpb_e
              · exact hxs
            have he_eq_s : e = s :=
              Finset.eq_of_subset_of_card_le he_sub_s (by rw [(hC_s s hs).1, he_card])
            exact Or.inl (Or.inl (he_eq_s ▸ hs))
      · rintro ((he_C | ⟨u, hu_VC, rfl⟩) | ⟨u, hu_VC, rfl⟩)
        · exact ⟨(hC_s e he_C).1, insert p_a e, ⟨e, he_C, Or.inl rfl⟩, Finset.subset_insert _ _⟩
        · rcases (Finset.mem_filter.mp hu_VC).2 with ⟨s, hs, hus⟩
          refine ⟨Finset.card_pair (hVC_ne_poles u hu_VC).1.symm,
            insert p_a s, ⟨s, hs, Or.inl rfl⟩, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with hxp | hxu
          · rw [hxp]; exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hxu]
            exact Finset.mem_insert_of_mem hus
        · rcases (Finset.mem_filter.mp hu_VC).2 with ⟨s, hs, hus⟩
          refine ⟨Finset.card_pair (hVC_ne_poles u hu_VC).2.symm,
            insert p_b s, ⟨s, hs, Or.inr rfl⟩, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with hxp | hxu
          · rw [hxp]; exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hxu]
            exact Finset.mem_insert_of_mem hus

    have hSusp_mult12 : ∀ e ∈ surf2Edges m tris_susp,
        (tris_susp.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris_susp.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rw [hEdgesSusp] at he
      rcases Finset.mem_union.mp he with he1 | he_b
      · rcases Finset.mem_union.mp he1 with he_eq | he_a
        · exact Or.inr (hMultEq e (List.mem_toFinset.mp he_eq))
        · rcases Finset.mem_image.mp he_a with ⟨u, hu_VC, rfl⟩
          rw [hMultPa u hu_VC]
          exact hDeg12_C u hu_VC
      · rcases Finset.mem_image.mp he_b with ⟨u, hu_VC, rfl⟩
        rw [hMultPb u hu_VC]
        exact hDeg12_C u hu_VC

    have hEdgesSusp_card : (surf2Edges m tris_susp).card = 3 * C.length + 2 := by
      have hDisj1 : Disjoint E_eq E_a := by
        rw [Finset.disjoint_left]
        intro e he_eq he_a
        have hpa_not : p_a ∉ e := (hC_s e (List.mem_toFinset.mp he_eq)).2.1
        rcases Finset.mem_image.mp he_a with ⟨u, _, rfl⟩
        exact hpa_not (by simp)
      have hDisj2 : Disjoint (E_eq ∪ E_a) E_b := by
        rw [Finset.disjoint_left]
        intro e he_12 he_b
        rcases Finset.mem_image.mp he_b with ⟨u, _, rfl⟩
        have hpb_in : p_b ∈ ({p_b, u} : Finset (Fin m)) := by simp
        rcases Finset.mem_union.mp he_12 with he_eq | he_a
        · exact (hC_s _ (List.mem_toFinset.mp he_eq)).2.2 hpb_in
        · rcases Finset.mem_image.mp he_a with ⟨w, hw_VC, hEq⟩
          rw [← hEq] at hpb_in
          rcases Finset.mem_insert.mp hpb_in with h | h
          · exact hp_ne h.symm
          · exact (hVC_ne_poles w hw_VC).2 (Finset.mem_singleton.mp h).symm
      have hCard_eq : E_eq.card = C.length := List.toFinset_card_of_nodup hC_nd
      have hCard_a : E_a.card = C.length + 1 := by
        rw [Finset.card_image_of_injOn, hVC_card]
        intro u₁ hu₁ u₂ _ hEq
        dsimp only at hEq
        have hu₁_in : u₁ ∈ ({p_a, u₂} : Finset (Fin m)) := by rw [← hEq]; simp
        rcases Finset.mem_insert.mp hu₁_in with h | h
        · exact absurd h (hVC_ne_poles u₁ hu₁).1
        · exact Finset.mem_singleton.mp h
      have hCard_b : E_b.card = C.length + 1 := by
        rw [Finset.card_image_of_injOn, hVC_card]
        intro u₁ hu₁ u₂ _ hEq
        dsimp only at hEq
        have hu₁_in : u₁ ∈ ({p_b, u₂} : Finset (Fin m)) := by rw [← hEq]; simp
        rcases Finset.mem_insert.mp hu₁_in with h | h
        · exact absurd h (hVC_ne_poles u₁ hu₁).2
        · exact Finset.mem_singleton.mp h
      rw [hEdgesSusp, Finset.card_union_of_disjoint hDisj2,
        Finset.card_union_of_disjoint hDisj1, hCard_eq, hCard_a, hCard_b]
      omega

    have hSusp_chi :
        ((surf2Verts m tris_susp).card : ℤ) -
          ((surf2Edges m tris_susp).card : ℤ) +
          (tris_susp.length : ℤ) = 1 := by
      rw [hVertsSusp_card, hEdgesSusp_card, hSusp_len]
      omega

    
    have hBdrySusp_iff : ∀ e : Finset (Fin m),
        e ∈ surf2BdryEdges m tris_susp ↔
          e = {p_a, c₁} ∨ e = {p_a, c₂} ∨ e = {p_b, c₁} ∨ e = {p_b, c₂} := by
      intro e
      simp only [surf2BdryEdges, Finset.mem_filter]
      constructor
      · rintro ⟨he_edge, hmult1⟩
        rw [hEdgesSusp] at he_edge
        rcases Finset.mem_union.mp he_edge with he12 | he_b
        · rcases Finset.mem_union.mp he12 with he_eq | he_a
          · rw [hMultEq e (List.mem_toFinset.mp he_eq)] at hmult1
            omega
          · rcases Finset.mem_image.mp he_a with ⟨u, hu_VC, rfl⟩
            rw [hMultPa u hu_VC] at hmult1
            have hu_V₁ : u ∈ V₁ := Finset.mem_filter.mpr ⟨hu_VC, hmult1⟩
            rw [hV₁_eq] at hu_V₁
            rcases Finset.mem_insert.mp hu_V₁ with huc₁ | hu_c₂
            · rw [huc₁]; exact Or.inl rfl
            · rw [Finset.mem_singleton.mp hu_c₂]; exact Or.inr (Or.inl rfl)
        · rcases Finset.mem_image.mp he_b with ⟨u, hu_VC, rfl⟩
          rw [hMultPb u hu_VC] at hmult1
          have hu_V₁ : u ∈ V₁ := Finset.mem_filter.mpr ⟨hu_VC, hmult1⟩
          rw [hV₁_eq] at hu_V₁
          rcases Finset.mem_insert.mp hu_V₁ with huc₁ | hu_c₂
          · rw [huc₁]; exact Or.inr (Or.inr (Or.inl rfl))
          · rw [Finset.mem_singleton.mp hu_c₂]; exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (he | he | he | he) <;> rw [he]
        · refine ⟨?_, by rw [hMultPa c₁ hc₁_VC]; exact hc₁_deg1⟩
          rw [hEdgesSusp]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc₁_VC))
        · refine ⟨?_, by rw [hMultPa c₂ hc₂_VC]; exact hc₂_deg1⟩
          rw [hEdgesSusp]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc₂_VC))
        · refine ⟨?_, by rw [hMultPb c₁ hc₁_VC]; exact hc₁_deg1⟩
          rw [hEdgesSusp]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc₁_VC)
        · refine ⟨?_, by rw [hMultPb c₂ hc₂_VC]; exact hc₂_deg1⟩
          rw [hEdgesSusp]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc₂_VC)

    have hSusp_bdry_ne : (surf2BdryEdges m tris_susp).Nonempty :=
      ⟨{p_a, c₁}, (hBdrySusp_iff _).mpr (Or.inl rfl)⟩

    have hBdryVertSusp_iff : ∀ v : Fin m,
        (∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e) ↔
          (v = p_a ∨ v = p_b ∨ v = c₁ ∨ v = c₂) := by
      intro v
      constructor
      · rintro ⟨e, he, hv⟩
        rcases (hBdrySusp_iff e).mp he with rfl | rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;> tauto
      · rintro (hv | hv | hv | hv) <;> rw [hv]
        · exact ⟨{p_a, c₁}, (hBdrySusp_iff _).mpr (Or.inl rfl), by simp⟩
        · exact ⟨{p_b, c₁}, (hBdrySusp_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
        · exact ⟨{p_a, c₁}, (hBdrySusp_iff _).mpr (Or.inl rfl), by simp⟩
        · exact ⟨{p_a, c₂}, (hBdrySusp_iff _).mpr (Or.inr (Or.inl rfl)), by simp⟩

    have hSusp_bdry_walk : ∀ u : Fin m, (∃ e ∈ surf2BdryEdges m tris_susp, u ∈ e) →
        ∀ v : Fin m, (∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e) →
          Relation.ReflTransGen
            (fun a b => ∃ e ∈ surf2BdryEdges m tris_susp, a ∈ e ∧ b ∈ e) u v := by
      have he_ac₁ : ({p_a, c₁} : Finset (Fin m)) ∈ surf2BdryEdges m tris_susp :=
        (hBdrySusp_iff _).mpr (Or.inl rfl)
      have he_ac₂ : ({p_a, c₂} : Finset (Fin m)) ∈ surf2BdryEdges m tris_susp :=
        (hBdrySusp_iff _).mpr (Or.inr (Or.inl rfl))
      have he_bc₁ : ({p_b, c₁} : Finset (Fin m)) ∈ surf2BdryEdges m tris_susp :=
        (hBdrySusp_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      let RB : Fin m → Fin m → Prop := fun a b => ∃ e ∈ surf2BdryEdges m tris_susp, a ∈ e ∧ b ∈ e
      have hToPa : ∀ w : Fin m, (∃ e ∈ surf2BdryEdges m tris_susp, w ∈ e) →
          Relation.ReflTransGen RB w p_a ∧ Relation.ReflTransGen RB p_a w := by
        intro w hw
        rcases (hBdryVertSusp_iff w).mp hw with hw' | hw' | hw' | hw'
        · rw [hw']; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        · rw [hw']
          have h1 : Relation.ReflTransGen RB p_b c₁ :=
            Relation.ReflTransGen.single ⟨{p_b, c₁}, he_bc₁, by simp, by simp⟩
          have h2 : Relation.ReflTransGen RB c₁ p_a :=
            Relation.ReflTransGen.single ⟨{p_a, c₁}, he_ac₁, by simp, by simp⟩
          have h3 : Relation.ReflTransGen RB p_a c₁ :=
            Relation.ReflTransGen.single ⟨{p_a, c₁}, he_ac₁, by simp, by simp⟩
          have h4 : Relation.ReflTransGen RB c₁ p_b :=
            Relation.ReflTransGen.single ⟨{p_b, c₁}, he_bc₁, by simp, by simp⟩
          exact ⟨h1.trans h2, h3.trans h4⟩
        · rw [hw']
          exact ⟨Relation.ReflTransGen.single ⟨{p_a, c₁}, he_ac₁, by simp, by simp⟩,
            Relation.ReflTransGen.single ⟨{p_a, c₁}, he_ac₁, by simp, by simp⟩⟩
        · rw [hw']
          exact ⟨Relation.ReflTransGen.single ⟨{p_a, c₂}, he_ac₂, by simp, by simp⟩,
            Relation.ReflTransGen.single ⟨{p_a, c₂}, he_ac₂, by simp, by simp⟩⟩
      intro u hu v hv
      exact (hToPa u hu).1.trans (hToPa v hv).2

    
    have hSusp_links : ∀ v ∈ surf2Verts m tris_susp,
        let lkEdges := (tris_susp.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      have hPoleLk : ∀ (p q : Fin m),
          p ≠ q →
          (p = p_a ∧ q = p_b ∨ p = p_b ∧ q = p_a) →
          ((tris_susp.filter (fun f => decide (p ∈ f))).map (fun f => f \ {p})) = C := by
        intro p q hpq hpq_cases
        have hAux : ∀ L : List (Finset (Fin m)),
            (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) →
            (((L.flatMap (fun s => [insert p_a s, insert p_b s])).filter
              (fun f => decide (p ∈ f))).map (fun f => f \ {p})) = L := by
          intro L hL_p
          induction L with
          | nil => simp
          | cons s tl ih =>
            have hs_p := hL_p s (List.mem_cons_self ..)
            have htl_p : ∀ t ∈ tl, p_a ∉ t ∧ p_b ∉ t :=
              fun t ht => hL_p t (List.mem_cons_of_mem s ht)
            rcases hpq_cases with ⟨hp, _⟩ | ⟨hp, _⟩
            · have h1 : decide (p ∈ insert p_a s) = true := by simp [hp]
              have h2 : decide (p ∈ insert p_b s) = false := by
                rw [hp]; simp [hp_ne, hs_p.1]
              have her : insert p_a s \ {p} = s := by
                rw [hp, Finset.sdiff_singleton_eq_erase, Finset.erase_insert hs_p.1]
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
                h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons, her, ih htl_p]
            · have h1 : decide (p ∈ insert p_a s) = false := by
                rw [hp]; simp [hp_ne.symm, hs_p.2]
              have h2 : decide (p ∈ insert p_b s) = true := by simp [hp]
              have her : insert p_b s \ {p} = s := by
                rw [hp, Finset.sdiff_singleton_eq_erase, Finset.erase_insert hs_p.2]
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
                h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons, her, ih htl_p]
        exact hAux C (fun s hs => (hC_s s hs).2)

      intro v hv
      rw [hVertsSusp, Finset.mem_insert, Finset.mem_insert] at hv
      rcases hv with hva | hvb | hv_VC
      · 
        rw [hva]
        intro lkEdges lkVerts
        have hLkEq : lkEdges = C := hPoleLk p_a p_b hp_ne (Or.inl ⟨rfl, rfl⟩)
        have hVEq : lkVerts = V_C := by dsimp only [lkVerts, V_C]; rw [hLkEq]
        have hIsB : ∃ e ∈ surf2BdryEdges m tris_susp, p_a ∈ e :=
          (hBdryVertSusp_iff p_a).mpr (Or.inl rfl)
        rw [hLkEq, hVEq]
        exact ⟨hConn_C, fun _ => ⟨hDeg1_card, hDeg12_C⟩, fun hNot => False.elim (hNot hIsB)⟩
      · 
        rw [hvb]
        intro lkEdges lkVerts
        have hLkEq : lkEdges = C := hPoleLk p_b p_a hp_ne.symm (Or.inr ⟨rfl, rfl⟩)
        have hVEq : lkVerts = V_C := by dsimp only [lkVerts, V_C]; rw [hLkEq]
        have hIsB : ∃ e ∈ surf2BdryEdges m tris_susp, p_b ∈ e :=
          (hBdryVertSusp_iff p_b).mpr (Or.inr (Or.inl rfl))
        rw [hLkEq, hVEq]
        exact ⟨hConn_C, fun _ => ⟨hDeg1_card, hDeg12_C⟩, fun hNot => False.elim (hNot hIsB)⟩
      · 
        intro lkEdges lkVerts
        have hv_ne := hVC_ne_poles v hv_VC
        have hFiltEq : tris_susp.filter (fun f => decide (v ∈ f)) =
            (C.filter (fun s => decide (v ∈ s))).flatMap
              (fun s => [insert p_a s, insert p_b s]) := by
          have hAux : ∀ L : List (Finset (Fin m)),
              ((L.flatMap (fun s => [insert p_a s, insert p_b s])).filter
                (fun f => decide (v ∈ f))) =
              (L.filter (fun s => decide (v ∈ s))).flatMap
                (fun s => [insert p_a s, insert p_b s]) := by
            intro L
            induction L with
            | nil => simp
            | cons s tl ih =>
              have h1 : decide (v ∈ insert p_a s) = decide (v ∈ s) :=
                decide_eq_decide.mpr ⟨fun h => by
                  rcases Finset.mem_insert.mp h with h' | h'
                  · exact absurd h' hv_ne.1
                  · exact h',
                  fun h => Finset.mem_insert_of_mem h⟩
              have h2 : decide (v ∈ insert p_b s) = decide (v ∈ s) :=
                decide_eq_decide.mpr ⟨fun h => by
                  rcases Finset.mem_insert.mp h with h' | h'
                  · exact absurd h' hv_ne.2
                  · exact h',
                  fun h => Finset.mem_insert_of_mem h⟩
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
                h1, h2]
              by_cases hvs : v ∈ s
              · simp [hvs, ih]
              · simp [hvs, ih]
          exact hAux C

        have hUnpackEdge : ∀ s ∈ C, v ∈ s →
            ∃ w : Fin m, w ≠ v ∧ w ≠ p_a ∧ w ≠ p_b ∧ s = {v, w} := by
          intro s hs hvs
          have her : (s.erase v).card = 1 := by
            rw [Finset.card_erase_of_mem hvs, (hC_s s hs).1]
          rcases Finset.card_eq_one.mp her with ⟨w, hw_eq⟩
          have hw_er : w ∈ s.erase v := by rw [hw_eq]; simp
          have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hw_er).1
          have hw_s : w ∈ s := (Finset.mem_erase.mp hw_er).2
          have hs_eq : s = {v, w} := by
            have h1 := Finset.insert_erase hvs
            rw [hw_eq] at h1
            exact h1.symm
          exact ⟨w, hw_ne_v,
            fun h => (hC_s s hs).2.1 (h ▸ hw_s),
            fun h => (hC_s s hs).2.2 (h ▸ hw_s), hs_eq⟩

        have hSdiffPair : ∀ (p w : Fin m), p ≠ v → w ≠ v →
            (insert p ({v, w} : Finset (Fin m))) \ {v} = {p, w} := by
          intro p w hpv hwv
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hq | hq | hq, hqv⟩
            · exact Or.inl hq
            · exact absurd hq hqv
            · exact Or.inr hq
          · rintro (hq | hq) <;> rw [hq]
            · exact ⟨Or.inl rfl, hpv⟩
            · exact ⟨Or.inr (Or.inr rfl), hwv⟩

        rcases hDeg12_C v hv_VC with hDeg1 | hDeg2
        · 
          have hv_V₁ : v ∈ V₁ := Finset.mem_filter.mpr ⟨hv_VC, hDeg1⟩
          rw [hV₁_eq] at hv_V₁
          have hIsB : ∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e := by
            rw [hBdryVertSusp_iff]
            rcases Finset.mem_insert.mp hv_V₁ with hvc₁ | hv_c₂
            · exact Or.inr (Or.inr (Or.inl hvc₁))
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hv_c₂)))
          obtain ⟨s₁, hs₁_eq⟩ := List.length_eq_one_iff.mp hDeg1
          have hs₁_mem_filt : s₁ ∈ C.filter (fun s => decide (v ∈ s)) := by
            rw [hs₁_eq]; simp
          have hs₁_C : s₁ ∈ C := (List.mem_filter.mp hs₁_mem_filt).1
          have hv_s₁ : v ∈ s₁ := of_decide_eq_true (List.mem_filter.mp hs₁_mem_filt).2
          obtain ⟨w₀, hw₀_v, hw₀_pa, hw₀_pb, hs₁_pair⟩ := hUnpackEdge s₁ hs₁_C hv_s₁
          have hLkEq : lkEdges = [{p_a, w₀}, {p_b, w₀}] := by
            dsimp only [lkEdges]
            rw [hFiltEq, hs₁_eq, hs₁_pair]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
              List.map_nil, hSdiffPair p_a w₀ hv_ne.1.symm hw₀_v,
              hSdiffPair p_b w₀ hv_ne.2.symm hw₀_v]
          have hP2 := hPath2Link p_a p_b w₀ hp_ne hw₀_pa.symm hw₀_pb.symm
          have hVEq : lkVerts = Finset.univ.filter
              (fun u => ∃ s ∈ ([{p_a, w₀}, {p_b, w₀}] : List (Finset (Fin m))), u ∈ s) := by
            dsimp only [lkVerts]; rw [hLkEq]
          rw [hLkEq, hVEq]
          exact ⟨hP2.1, fun _ => ⟨hP2.2.1, hP2.2.2⟩, fun hNot => False.elim (hNot hIsB)⟩
        · 
          have hNotB : ¬ ∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e := by
            rw [hBdryVertSusp_iff]
            rintro (hva | hvb | hvc₁ | hvc₂)
            · exact hv_ne.1 hva
            · exact hv_ne.2 hvb
            · change degC v = 2 at hDeg2; rw [hvc₁, hc₁_deg1] at hDeg2; omega
            · change degC v = 2 at hDeg2; rw [hvc₂, hc₂_deg1] at hDeg2; omega
          obtain ⟨s₁, s₂, hs12_eq⟩ := List.length_eq_two.mp hDeg2
          have hFiltNd : (C.filter (fun s => decide (v ∈ s))).Nodup := hC_nd.filter _
          rw [hs12_eq, List.nodup_cons] at hFiltNd
          have hs₁_ne_s₂ : s₁ ≠ s₂ := fun h => hFiltNd.1 (by simp [h])
          have hs₁_filt : s₁ ∈ C.filter (fun s => decide (v ∈ s)) := by rw [hs12_eq]; simp
          have hs₂_filt : s₂ ∈ C.filter (fun s => decide (v ∈ s)) := by rw [hs12_eq]; simp
          obtain ⟨w₁, hw₁_v, hw₁_pa, hw₁_pb, hs₁_pair⟩ :=
            hUnpackEdge s₁ (List.mem_filter.mp hs₁_filt).1 (of_decide_eq_true (List.mem_filter.mp hs₁_filt).2)
          obtain ⟨w₂, hw₂_v, hw₂_pa, hw₂_pb, hs₂_pair⟩ :=
            hUnpackEdge s₂ (List.mem_filter.mp hs₂_filt).1 (of_decide_eq_true (List.mem_filter.mp hs₂_filt).2)
          have hw₁_ne_w₂ : w₁ ≠ w₂ := by
            intro hEq
            exact hs₁_ne_s₂ (by rw [hs₁_pair, hs₂_pair, hEq])
          have hLkEq : lkEdges = [{p_a, w₁}, {p_b, w₁}, {p_a, w₂}, {p_b, w₂}] := by
            dsimp only [lkEdges]
            rw [hFiltEq, hs12_eq, hs₁_pair, hs₂_pair]
            simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
              List.map_cons, List.map_nil,
              hSdiffPair p_a w₁ hv_ne.1.symm hw₁_v,
              hSdiffPair p_b w₁ hv_ne.2.symm hw₁_v,
              hSdiffPair p_a w₂ hv_ne.1.symm hw₂_v,
              hSdiffPair p_b w₂ hv_ne.2.symm hw₂_v]
          have hC4 := hCycle4Link p_a p_b w₁ w₂ hp_ne
            hw₁_pa.symm hw₂_pa.symm hw₁_pb.symm hw₂_pb.symm hw₁_ne_w₂
          have hVEq : lkVerts = Finset.univ.filter (fun u =>
              ∃ s ∈ ([{p_a, w₁}, {p_b, w₁}, {p_a, w₂}, {p_b, w₂}] : List (Finset (Fin m))),
                u ∈ s) := by
            dsimp only [lkVerts]; rw [hLkEq]
          rw [hLkEq, hVEq]
          exact ⟨hC4.1, fun hB => False.elim (hNotB hB), fun _ => hC4.2⟩

    exact ⟨hSusp_ne, hSusp_nd, hSusp_card3, hSusp_mult12, hSusp_links, hSusp_conn,
      hSusp_bdry_ne, hSusp_bdry_walk, hSusp_chi⟩

  
  
  
  · intro n tris x y hxy hBdryXY tris' hDisk
    rcases hDisk with ⟨_hNe0, hNd, hCard3, hMult12, hLinks0, hConn0, _hBdryNe0, hBdryWalk0, hChi0⟩
    let m : Fin (n + 1) := Fin.last n
    let x' : Fin (n + 1) := x.castSucc
    let y' : Fin (n + 1) := y.castSucc
    let emit : Finset (Fin n) → List (Finset (Fin (n + 1))) := fun f =>
      if x ∈ f ∧ y ∈ f then
        [f.image (fc1iRepVert y), f.image (fc1iRepVert x)]
      else
        [f.image Fin.castSucc]
    have hTris'_def : tris' = tris.flatMap emit := rfl

    
    have hEdgeXY : ({x, y} : Finset (Fin n)) ∈ surf2Edges n tris :=
      (Finset.mem_filter.mp hBdryXY).1
    have hMultXY : (tris.filter (fun f => decide (({x, y} : Finset (Fin n)) ⊆ f))).length = 1 :=
      (Finset.mem_filter.mp hBdryXY).2
    obtain ⟨f₀, hFilterXY⟩ := List.length_eq_one_iff.mp hMultXY
    have hf₀_filt : f₀ ∈ tris.filter (fun f => decide (({x, y} : Finset (Fin n)) ⊆ f)) := by
      rw [hFilterXY]; simp
    have hf₀_mem : f₀ ∈ tris := (List.mem_filter.mp hf₀_filt).1
    have hxy_sub_f₀ : ({x, y} : Finset (Fin n)) ⊆ f₀ :=
      of_decide_eq_true (List.mem_filter.mp hf₀_filt).2
    have hSplitIff : ∀ f ∈ tris, (x ∈ f ∧ y ∈ f) ↔ f = f₀ := by
      intro f hf
      constructor
      · rintro ⟨hxf, hyf⟩
        have hsub : ({x, y} : Finset (Fin n)) ⊆ f := by
          intro u hu
          rcases Finset.mem_insert.mp hu with hux | huy
          · exact hux ▸ hxf
          · rw [Finset.mem_singleton.mp huy]; exact hyf
        have hmem_filt : f ∈ tris.filter (fun g => decide (({x, y} : Finset (Fin n)) ⊆ g)) :=
          List.mem_filter.mpr ⟨hf, decide_eq_true hsub⟩
        rw [hFilterXY, List.mem_singleton] at hmem_filt
        exact hmem_filt
      · intro hf_eq
        rw [hf_eq]
        exact ⟨hxy_sub_f₀ (by simp), hxy_sub_f₀ (by simp)⟩

    have hf₀_sdiff_card : (f₀ \ {x, y}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hxy_sub_f₀, hCard3 f₀ hf₀_mem, Finset.card_pair hxy]
    obtain ⟨z, hz_sdiff_eq⟩ := Finset.card_eq_one.mp hf₀_sdiff_card
    have hz_in_sdiff : z ∈ f₀ \ ({x, y} : Finset (Fin n)) := by rw [hz_sdiff_eq]; simp
    have hz_in_f₀ : z ∈ f₀ := (Finset.mem_sdiff.mp hz_in_sdiff).1
    have hzx : z ≠ x := fun h => (Finset.mem_sdiff.mp hz_in_sdiff).2 (by simp [h])
    have hzy : z ≠ y := fun h => (Finset.mem_sdiff.mp hz_in_sdiff).2 (by simp [h])
    have hf₀_eq : f₀ = {x, y, z} := by
      have h1 := (Finset.sdiff_union_of_subset hxy_sub_f₀).symm
      rw [hz_sdiff_eq] at h1
      ext u
      rw [h1]
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      tauto
    let z' : Fin (n + 1) := z.castSucc

    have hx'_ne_y' : x' ≠ y' := fun h => hxy (Fin.castSucc_inj.mp h)
    have hz'_ne_x' : z' ≠ x' := fun h => hzx (Fin.castSucc_inj.mp h)
    have hz'_ne_y' : z' ≠ y' := fun h => hzy (Fin.castSucc_inj.mp h)
    have hx'_ne_m : x' ≠ m := Fin.castSucc_ne_last x
    have hy'_ne_m : y' ≠ m := Fin.castSucc_ne_last y
    have hz'_ne_m : z' ≠ m := Fin.castSucc_ne_last z

    
    have hRep_inj : ∀ t : Fin n, Function.Injective (fc1iRepVert t) := by
      intro t u₁ u₂ hEq
      dsimp only [fc1iRepVert] at hEq
      by_cases h1 : u₁ = t <;> by_cases h2 : u₂ = t
      · rw [h1, h2]
      · rw [if_pos h1, if_neg h2] at hEq
        exact absurd hEq.symm (Fin.castSucc_ne_last u₂)
      · rw [if_neg h1, if_pos h2] at hEq
        exact absurd hEq (Fin.castSucc_ne_last u₁)
      · rw [if_neg h1, if_neg h2] at hEq
        exact Fin.castSucc_inj.mp hEq

    let f₁ : Finset (Fin (n + 1)) := {x', m, z'}
    let f₂ : Finset (Fin (n + 1)) := {m, y', z'}
    have hf₁_eq : ({x, y, z} : Finset (Fin n)).image (fc1iRepVert y) = f₁ := by
      simp only [Finset.image_insert, Finset.image_singleton, fc1iRepVert,
        if_neg hxy, if_neg hzy, ↓reduceIte, f₁, x', m, z']
    have hf₂_eq : ({x, y, z} : Finset (Fin n)).image (fc1iRepVert x) = f₂ := by
      simp only [Finset.image_insert, Finset.image_singleton, fc1iRepVert,
        if_neg hxy.symm, if_neg hzx, ↓reduceIte, f₂, y', m, z']
    have hEmit_f₀ : emit f₀ = [f₁, f₂] := by
      dsimp only [emit]
      rw [if_pos ⟨hxy_sub_f₀ (by simp), hxy_sub_f₀ (by simp)⟩, hf₀_eq, hf₁_eq, hf₂_eq]
    have hf₁_mem : f₁ ∈ tris' := by
      rw [hTris'_def, List.mem_flatMap]
      exact ⟨f₀, hf₀_mem, by rw [hEmit_f₀]; simp⟩
    have hf₂_mem : f₂ ∈ tris' := by
      rw [hTris'_def, List.mem_flatMap]
      exact ⟨f₀, hf₀_mem, by rw [hEmit_f₀]; simp⟩

    have hTris'_ne : tris' ≠ [] := fun hNil => List.not_mem_nil (hNil ▸ hf₁_mem)

    have hTris'_card3 : ∀ f' ∈ tris', f'.card = 3 := by
      intro f' hf'
      rw [hTris'_def, List.mem_flatMap] at hf'
      rcases hf' with ⟨f, hf, hf'_emit⟩
      dsimp only [emit] at hf'_emit
      by_cases hxy_f : x ∈ f ∧ y ∈ f
      · rw [if_pos hxy_f] at hf'_emit
        rcases List.mem_cons.mp hf'_emit with rfl | hf'_tl
        · rw [Finset.card_image_of_injective _ (hRep_inj y), hCard3 f hf]
        · rw [List.mem_singleton.mp hf'_tl, Finset.card_image_of_injective _ (hRep_inj x),
            hCard3 f hf]
      · rw [if_neg hxy_f, List.mem_singleton] at hf'_emit
        rw [hf'_emit, Finset.card_image_of_injective _ (Fin.castSucc_injective n), hCard3 f hf]

    have hTris'_len : tris'.length = tris.length + 1 := by
      have hAux : ∀ L : List (Finset (Fin n)),
          (L.flatMap emit).length =
            L.length + (L.filter (fun f => decide (({x, y} : Finset (Fin n)) ⊆ f))).length := by
        intro L
        induction L with
        | nil => simp
        | cons f tl ih =>
          have hSubIff : ({x, y} : Finset (Fin n)) ⊆ f ↔ (x ∈ f ∧ y ∈ f) := by
            constructor
            · intro h; exact ⟨h (by simp), h (by simp)⟩
            · rintro ⟨hx, hy⟩ u hu
              rcases Finset.mem_insert.mp hu with hux | huy
              · exact hux ▸ hx
              · rw [Finset.mem_singleton.mp huy]; exact hy
          by_cases hxy_f : x ∈ f ∧ y ∈ f
          · have hdec : decide (({x, y} : Finset (Fin n)) ⊆ f) = true :=
              decide_eq_true (hSubIff.mpr hxy_f)
            simp only [List.flatMap_cons, emit, if_pos hxy_f, List.cons_append, List.nil_append,
              List.length_cons, List.filter_cons, hdec, ↓reduceIte, ih]
            omega
          · have hdec : decide (({x, y} : Finset (Fin n)) ⊆ f) = false :=
              decide_eq_false (fun h => hxy_f (hSubIff.mp h))
            simp only [List.flatMap_cons, emit, if_neg hxy_f, List.cons_append, List.nil_append,
              List.length_cons, List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte, ih]
            omega
      rw [hTris'_def, hAux tris, hMultXY]

    have hTris'_nd : tris'.Nodup := by
      have hm_in_rep : ∀ (t : Fin n) (f : Finset (Fin n)),
          t ∈ f → m ∈ f.image (fc1iRepVert t) := by
        intro t f ht
        exact Finset.mem_image.mpr ⟨t, ht, by simp [fc1iRepVert, m]⟩
      have hm_not_cast : ∀ f : Finset (Fin n), m ∉ f.image Fin.castSucc := by
        intro f hm_in
        rcases Finset.mem_image.mp hm_in with ⟨u, _, hu_eq⟩
        exact Fin.castSucc_ne_last u hu_eq
      have hx'_in_repy : ∀ f : Finset (Fin n), x ∈ f → x' ∈ f.image (fc1iRepVert y) := by
        intro f hxf
        exact Finset.mem_image.mpr ⟨x, hxf, by simp [fc1iRepVert, hxy, x']⟩
      have hx'_not_repx : ∀ f : Finset (Fin n), x' ∉ f.image (fc1iRepVert x) := by
        intro f hx_in
        rcases Finset.mem_image.mp hx_in with ⟨u, _, hu_eq⟩
        dsimp only [fc1iRepVert] at hu_eq
        by_cases hux : u = x
        · rw [if_pos hux] at hu_eq
          exact Fin.castSucc_ne_last x hu_eq.symm
        · rw [if_neg hux] at hu_eq
          exact hux (Fin.castSucc_inj.mp hu_eq)
      rw [hTris'_def, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro f _
        dsimp only [emit]
        by_cases hxy_f : x ∈ f ∧ y ∈ f
        · rw [if_pos hxy_f]
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true]
          intro hEq
          exact hx'_not_repx f (hEq ▸ hx'_in_repy f hxy_f.1)
        · rw [if_neg hxy_f]
          exact List.nodup_singleton _
      · refine hNd.imp ?_
        intro fa fb hne S hSa hSb
        dsimp only [emit] at hSa hSb
        by_cases ha : x ∈ fa ∧ y ∈ fa <;> by_cases hb : x ∈ fb ∧ y ∈ fb
        · rw [if_pos ha] at hSa
          rw [if_pos hb] at hSb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hSa hSb
          rcases hSa with rfl | rfl <;> rcases hSb with hEq | hEq
          · exact hne (Finset.image_injective (hRep_inj y) hEq)
          · exact hx'_not_repx fb (hEq ▸ hx'_in_repy fa ha.1)
          · exact hx'_not_repx fa (hEq.symm ▸ hx'_in_repy fb hb.1)
          · exact hne (Finset.image_injective (hRep_inj x) hEq)
        · rw [if_pos ha] at hSa
          rw [if_neg hb, List.mem_singleton] at hSb
          subst hSb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hSa
          rcases hSa with hEq | hEq
          · exact hm_not_cast fb (hEq ▸ hm_in_rep y fa ha.2)
          · exact hm_not_cast fb (hEq ▸ hm_in_rep x fa ha.1)
        · rw [if_neg ha, List.mem_singleton] at hSa
          rw [if_pos hb] at hSb
          subst hSa
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hSb
          rcases hSb with hEq | hEq
          · exact hm_not_cast fa (hEq.symm ▸ hm_in_rep y fb hb.2)
          · exact hm_not_cast fa (hEq.symm ▸ hm_in_rep x fb hb.1)
        · rw [if_neg ha, List.mem_singleton] at hSa
          rw [if_neg hb, List.mem_singleton] at hSb
          rw [hSa] at hSb
          exact hne (Finset.image_injective (Fin.castSucc_injective n) hSb)

    
    have hVerts' :
        surf2Verts (n + 1) tris' = insert m ((surf2Verts n tris).image Fin.castSucc) := by
      ext w
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · rintro ⟨f', hf', hw⟩
        rw [hTris'_def, List.mem_flatMap] at hf'
        rcases hf' with ⟨f, hf, hf'_emit⟩
        dsimp only [emit] at hf'_emit
        by_cases hxy_f : x ∈ f ∧ y ∈ f
        · rw [if_pos hxy_f] at hf'_emit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_emit
          rcases hf'_emit with rfl | rfl
          · rcases Finset.mem_image.mp hw with ⟨u, huf, rfl⟩
            dsimp only [fc1iRepVert]
            split_ifs
            · exact Or.inl rfl
            · exact Or.inr ⟨u, ⟨f, hf, huf⟩, rfl⟩
          · rcases Finset.mem_image.mp hw with ⟨u, huf, rfl⟩
            dsimp only [fc1iRepVert]
            split_ifs
            · exact Or.inl rfl
            · exact Or.inr ⟨u, ⟨f, hf, huf⟩, rfl⟩
        · rw [if_neg hxy_f, List.mem_singleton] at hf'_emit
          subst hf'_emit
          rcases Finset.mem_image.mp hw with ⟨u, huf, rfl⟩
          exact Or.inr ⟨u, ⟨f, hf, huf⟩, rfl⟩
      · rintro (hwm | ⟨u, ⟨f, hf, huf⟩, rfl⟩)
        · rw [hwm]; exact ⟨f₁, hf₁_mem, by simp [f₁]⟩
        · by_cases hux : u = x
          · rw [hux]; exact ⟨f₁, hf₁_mem, by simp [f₁, x']⟩
          · by_cases huy : u = y
            · rw [huy]; exact ⟨f₂, hf₂_mem, by simp [f₂, y']⟩
            · by_cases hxy_f : x ∈ f ∧ y ∈ f
              · refine ⟨f.image (fc1iRepVert y), ?_,
                  Finset.mem_image.mpr ⟨u, huf, by simp [fc1iRepVert, huy]⟩⟩
                rw [hTris'_def, List.mem_flatMap]
                exact ⟨f, hf, by simp [emit, hxy_f]⟩
              · refine ⟨f.image Fin.castSucc, ?_, Finset.mem_image_of_mem _ huf⟩
                rw [hTris'_def, List.mem_flatMap]
                exact ⟨f, hf, by simp [emit, hxy_f]⟩

    have hVerts'_card : (surf2Verts (n + 1) tris').card = (surf2Verts n tris).card + 1 := by
      have hm_not : m ∉ (surf2Verts n tris).image Fin.castSucc := by
        intro hm_in
        rcases Finset.mem_image.mp hm_in with ⟨u, _, hu_eq⟩
        exact Fin.castSucc_ne_last u hu_eq
      rw [hVerts', Finset.card_insert_of_notMem hm_not,
        Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

    have hTris'_conn : IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' := by
      refine ⟨⟨m, by rw [hVerts']; simp⟩, ?_⟩
      have hLiftStep : ∀ a b : Fin n,
          (∃ f ∈ tris, a ∈ f ∧ b ∈ f) →
          Relation.ReflTransGen (fun p q => ∃ f' ∈ tris', p ∈ f' ∧ q ∈ f')
            a.castSucc b.castSucc := by
        rintro a b ⟨f, hf, haf, hbf⟩
        by_cases hxy_f : x ∈ f ∧ y ∈ f
        · have hf_eq_f₀ : f = f₀ := (hSplitIff f hf).mp hxy_f
          rw [hf_eq_f₀, hf₀_eq] at haf hbf
          have hToM : ∀ u ∈ ({x, y, z} : Finset (Fin n)),
              Relation.ReflTransGen (fun p q => ∃ f' ∈ tris', p ∈ f' ∧ q ∈ f') u.castSucc m ∧
              Relation.ReflTransGen (fun p q => ∃ f' ∈ tris', p ∈ f' ∧ q ∈ f') m u.castSucc := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hu' | hu' | hu' <;> rw [hu']
            · exact ⟨Relation.ReflTransGen.single ⟨f₁, hf₁_mem, by simp [f₁, x'], by simp [f₁]⟩,
                Relation.ReflTransGen.single ⟨f₁, hf₁_mem, by simp [f₁], by simp [f₁, x']⟩⟩
            · exact ⟨Relation.ReflTransGen.single ⟨f₂, hf₂_mem, by simp [f₂, y'], by simp [f₂]⟩,
                Relation.ReflTransGen.single ⟨f₂, hf₂_mem, by simp [f₂], by simp [f₂, y']⟩⟩
            · exact ⟨Relation.ReflTransGen.single ⟨f₁, hf₁_mem, by simp [f₁, z'], by simp [f₁]⟩,
                Relation.ReflTransGen.single ⟨f₁, hf₁_mem, by simp [f₁], by simp [f₁, z']⟩⟩
          exact (hToM a haf).1.trans (hToM b hbf).2
        · have hf'_mem : f.image Fin.castSucc ∈ tris' := by
            rw [hTris'_def, List.mem_flatMap]
            exact ⟨f, hf, by simp [emit, hxy_f]⟩
          exact Relation.ReflTransGen.single
            ⟨f.image Fin.castSucc, hf'_mem,
              Finset.mem_image_of_mem _ haf, Finset.mem_image_of_mem _ hbf⟩
      have hLiftWalk : ∀ a b : Fin n,
          Relation.ReflTransGen (fun p q => ∃ f ∈ tris, p ∈ f ∧ q ∈ f) a b →
          Relation.ReflTransGen (fun p q => ∃ f' ∈ tris', p ∈ f' ∧ q ∈ f')
            a.castSucc b.castSucc := by
        intro a b hW
        refine Relation.ReflTransGen.head_induction_on hW Relation.ReflTransGen.refl ?_
        intro p q hpq _ ih
        exact (hLiftStep p q hpq).trans ih
      have hx_verts : x ∈ surf2Verts n tris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, f₀, hf₀_mem, hxy_sub_f₀ (by simp)⟩
      have hm_x' : Relation.ReflTransGen (fun p q => ∃ f' ∈ tris', p ∈ f' ∧ q ∈ f') m x' :=
        Relation.ReflTransGen.single ⟨f₁, hf₁_mem, by simp [f₁], by simp [f₁, x']⟩
      have hx'_m : Relation.ReflTransGen (fun p q => ∃ f' ∈ tris', p ∈ f' ∧ q ∈ f') x' m :=
        Relation.ReflTransGen.single ⟨f₁, hf₁_mem, by simp [f₁, x'], by simp [f₁]⟩
      intro u' hu' v' hv'
      rw [hVerts', Finset.mem_insert, Finset.mem_image] at hu' hv'
      rcases hu' with hu'm | ⟨u, hu, rfl⟩ <;> rcases hv' with hv'm | ⟨v, hv, rfl⟩
      · rw [hu'm, hv'm]
      · rw [hu'm]; exact hm_x'.trans (hLiftWalk x v (hConn0.2 x hx_verts v hv))
      · rw [hv'm]; exact (hLiftWalk u x (hConn0.2 u hu x hx_verts)).trans hx'_m
      · exact hLiftWalk u v (hConn0.2 u hu v hv)

    
    have hSubRep : ∀ (t : Fin n) (e f : Finset (Fin n)),
        e.image Fin.castSucc ⊆ f.image (fc1iRepVert t) ↔ t ∉ e ∧ e ⊆ f := by
      intro t e f
      constructor
      · intro hSub
        refine ⟨?_, ?_⟩
        · intro hte
          have ht_in := hSub (Finset.mem_image_of_mem Fin.castSucc hte)
          rcases Finset.mem_image.mp ht_in with ⟨w, _, hw_eq⟩
          dsimp only [fc1iRepVert] at hw_eq
          by_cases hwt : w = t
          · rw [if_pos hwt] at hw_eq
            exact Fin.castSucc_ne_last t hw_eq.symm
          · rw [if_neg hwt] at hw_eq
            exact hwt (Fin.castSucc_inj.mp hw_eq)
        · intro u hue
          have hu_in := hSub (Finset.mem_image_of_mem Fin.castSucc hue)
          rcases Finset.mem_image.mp hu_in with ⟨w, hwf, hw_eq⟩
          dsimp only [fc1iRepVert] at hw_eq
          by_cases hwt : w = t
          · rw [if_pos hwt] at hw_eq
            exact absurd hw_eq.symm (Fin.castSucc_ne_last u)
          · rw [if_neg hwt] at hw_eq
            exact (Fin.castSucc_inj.mp hw_eq) ▸ hwf
      · rintro ⟨hte, hef⟩ q hq
        rcases Finset.mem_image.mp hq with ⟨u, hue, rfl⟩
        have hut : u ≠ t := fun h => hte (h ▸ hue)
        exact Finset.mem_image.mpr ⟨u, hef hue, by simp [fc1iRepVert, hut]⟩

    have hNoXY' : ({x', y'} : Finset (Fin (n + 1))) ∉ surf2Edges (n + 1) tris' := by
      intro hMem
      rcases (Finset.mem_filter.mp hMem).2.2 with ⟨f', hf', hSub⟩
      have hImgXY : ({x, y} : Finset (Fin n)).image Fin.castSucc = {x', y'} := by
        simp [x', y']
      rw [← hImgXY] at hSub
      rw [hTris'_def, List.mem_flatMap] at hf'
      rcases hf' with ⟨f, _, hf'_emit⟩
      dsimp only [emit] at hf'_emit
      by_cases hxy_f : x ∈ f ∧ y ∈ f
      · rw [if_pos hxy_f] at hf'_emit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_emit
        rcases hf'_emit with rfl | rfl
        · exact ((hSubRep y {x, y} f).mp hSub).1 (by simp)
        · exact ((hSubRep x {x, y} f).mp hSub).1 (by simp)
      · rw [if_neg hxy_f, List.mem_singleton] at hf'_emit
        subst hf'_emit
        rw [Finset.image_subset_image_iff (Fin.castSucc_injective n)] at hSub
        exact hxy_f ⟨hSub (by simp), hSub (by simp)⟩

    have hMultCast : ∀ e : Finset (Fin n),
        e.card = 2 → e ≠ {x, y} →
        (tris'.filter (fun f' => decide (e.image Fin.castSucc ⊆ f'))).length =
          (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e he_card he_ne
      have hAux : ∀ L : List (Finset (Fin n)),
          (∀ f ∈ L, f.card = 3) →
          ((L.flatMap emit).filter (fun f' => decide (e.image Fin.castSucc ⊆ f'))).length =
            (L.filter (fun f => decide (e ⊆ f))).length := by
        intro L hL_c
        induction L with
        | nil => simp
        | cons f tl ih =>
          have hf_c : f.card = 3 := hL_c f (List.mem_cons_self ..)
          have htl_c : ∀ g ∈ tl, g.card = 3 := fun g hg => hL_c g (List.mem_cons_of_mem f hg)
          by_cases hxy_f : x ∈ f ∧ y ∈ f
          · have hd1 : decide (e.image Fin.castSucc ⊆ f.image (fc1iRepVert y)) =
                decide (y ∉ e ∧ e ⊆ f) := decide_eq_decide.mpr (hSubRep y e f)
            have hd2 : decide (e.image Fin.castSucc ⊆ f.image (fc1iRepVert x)) =
                decide (x ∉ e ∧ e ⊆ f) := decide_eq_decide.mpr (hSubRep x e f)
            have hEf : emit f = [f.image (fc1iRepVert y), f.image (fc1iRepVert x)] := if_pos hxy_f
            simp only [List.flatMap_cons, hEf, List.cons_append, List.nil_append,
              List.filter_cons, hd1, hd2]
            by_cases hef : e ⊆ f
            · have hNotBothOut : ¬ (x ∉ e ∧ y ∉ e) := by
                rintro ⟨hxe, hye⟩
                have hSubSdiff : ({x, y} : Finset (Fin n)) ⊆ f \ e := by
                  intro u hu
                  simp only [Finset.mem_sdiff]
                  rcases Finset.mem_insert.mp hu with hux | huy
                  · rw [hux]; exact ⟨hxy_f.1, hxe⟩
                  · rw [Finset.mem_singleton.mp huy]; exact ⟨hxy_f.2, hye⟩
                have hCardLe := Finset.card_le_card hSubSdiff
                rw [Finset.card_pair hxy, Finset.card_sdiff_of_subset hef, hf_c, he_card] at hCardLe
                omega
              have hNotBothIn : ¬ (x ∈ e ∧ y ∈ e) := by
                rintro ⟨hxe, hye⟩
                have hSubE : ({x, y} : Finset (Fin n)) ⊆ e := by
                  intro u hu
                  rcases Finset.mem_insert.mp hu with hux | huy
                  · exact hux ▸ hxe
                  · rw [Finset.mem_singleton.mp huy]; exact hye
                exact he_ne (Finset.eq_of_subset_of_card_le hSubE
                  (by rw [he_card, Finset.card_pair hxy])).symm
              by_cases hye : y ∈ e
              · have hxe : x ∉ e := fun hx => hNotBothIn ⟨hx, hye⟩
                have hb1 : decide (y ∉ e ∧ e ⊆ f) = false := decide_eq_false (fun h => h.1 hye)
                have hb2 : decide (x ∉ e ∧ e ⊆ f) = true := decide_eq_true ⟨hxe, hef⟩
                have hb0 : decide (e ⊆ f) = true := decide_eq_true hef
                simp only [hb1, hb2, hb0, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                  ih htl_c]
              · have hxe : x ∈ e := by
                  by_contra hx
                  exact hNotBothOut ⟨hx, hye⟩
                have hb1 : decide (y ∉ e ∧ e ⊆ f) = true := decide_eq_true ⟨hye, hef⟩
                have hb2 : decide (x ∉ e ∧ e ⊆ f) = false := decide_eq_false (fun h => h.1 hxe)
                have hb0 : decide (e ⊆ f) = true := decide_eq_true hef
                simp only [hb1, hb2, hb0, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                  ih htl_c]
            · have hb1 : decide (y ∉ e ∧ e ⊆ f) = false := decide_eq_false (fun h => hef h.2)
              have hb2 : decide (x ∉ e ∧ e ⊆ f) = false := decide_eq_false (fun h => hef h.2)
              have hb0 : decide (e ⊆ f) = false := decide_eq_false hef
              simp only [hb1, hb2, hb0, Bool.false_eq_true, ↓reduceIte, ih htl_c]
          · have hd : decide (e.image Fin.castSucc ⊆ f.image Fin.castSucc) = decide (e ⊆ f) :=
              decide_eq_decide.mpr (Finset.image_subset_image_iff (Fin.castSucc_injective n))
            have hEf : emit f = [f.image Fin.castSucc] := if_neg hxy_f
            simp only [List.flatMap_cons, hEf, List.cons_append, List.nil_append,
              List.filter_cons, hd]
            by_cases hef : e ⊆ f
            · have hb0 : decide (e ⊆ f) = true := decide_eq_true hef
              simp only [hb0, ↓reduceIte, List.length_cons, ih htl_c]
            · have hb0 : decide (e ⊆ f) = false := decide_eq_false hef
              simp only [hb0, Bool.false_eq_true, ↓reduceIte, ih htl_c]
      rw [hTris'_def]
      exact hAux tris hCard3

    have hEdgeCast_iff : ∀ e : Finset (Fin n),
        e.card = 2 → e ≠ {x, y} →
        (e.image Fin.castSucc ∈ surf2Edges (n + 1) tris' ↔ e ∈ surf2Edges n tris) := by
      intro e he_card he_ne
      have hImgCard : (e.image Fin.castSucc).card = 2 := by
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n), he_card]
      have hMultEq := hMultCast e he_card he_ne
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, f', hf', hsub'⟩
        have hpos' : 0 < (tris'.filter (fun g' => decide (e.image Fin.castSucc ⊆ g'))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hf', decide_eq_true hsub'⟩)
        rw [hMultEq] at hpos'
        obtain ⟨f, hf_filt⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos')
        exact ⟨he_card, f, (List.mem_filter.mp hf_filt).1,
          of_decide_eq_true (List.mem_filter.mp hf_filt).2⟩
      · rintro ⟨_, f, hf, hsub⟩
        have hpos : 0 < (tris.filter (fun g => decide (e ⊆ g))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true hsub⟩)
        rw [← hMultEq] at hpos
        obtain ⟨f', hf'_filt⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
        exact ⟨hImgCard, f', (List.mem_filter.mp hf'_filt).1,
          of_decide_eq_true (List.mem_filter.mp hf'_filt).2⟩

    
    have hTrisM : tris'.filter (fun f' => decide (m ∈ f')) = [f₁, f₂] := by
      have hAux : ∀ L : List (Finset (Fin n)),
          (L.flatMap emit).filter (fun f' => decide (m ∈ f')) =
            (L.filter (fun f => decide (({x, y} : Finset (Fin n)) ⊆ f))).flatMap
              (fun f => [f.image (fc1iRepVert y), f.image (fc1iRepVert x)]) := by
        intro L
        induction L with
        | nil => simp
        | cons f tl ih =>
          have hSubIff : ({x, y} : Finset (Fin n)) ⊆ f ↔ (x ∈ f ∧ y ∈ f) := by
            constructor
            · intro h; exact ⟨h (by simp), h (by simp)⟩
            · rintro ⟨hx, hy⟩ u hu
              rcases Finset.mem_insert.mp hu with hux | huy
              · exact hux ▸ hx
              · rw [Finset.mem_singleton.mp huy]; exact hy
          by_cases hxy_f : x ∈ f ∧ y ∈ f
          · have hd_sub : decide (({x, y} : Finset (Fin n)) ⊆ f) = true :=
              decide_eq_true (hSubIff.mpr hxy_f)
            have hd1 : decide (m ∈ f.image (fc1iRepVert y)) = true :=
              decide_eq_true (Finset.mem_image.mpr ⟨y, hxy_f.2, by simp [fc1iRepVert, m]⟩)
            have hd2 : decide (m ∈ f.image (fc1iRepVert x)) = true :=
              decide_eq_true (Finset.mem_image.mpr ⟨x, hxy_f.1, by simp [fc1iRepVert, m]⟩)
            simp only [List.flatMap_cons, emit, if_pos hxy_f, List.cons_append, List.nil_append,
              List.filter_cons, hd1, hd2, hd_sub, ↓reduceIte, ih]
          · have hd_sub : decide (({x, y} : Finset (Fin n)) ⊆ f) = false :=
              decide_eq_false (fun h => hxy_f (hSubIff.mp h))
            have hd_cast : decide (m ∈ f.image Fin.castSucc) = false :=
              decide_eq_false (fun hm_in => by
                rcases Finset.mem_image.mp hm_in with ⟨u, _, hu_eq⟩
                exact Fin.castSucc_ne_last u hu_eq)
            simp only [List.flatMap_cons, emit, if_neg hxy_f, List.cons_append, List.nil_append,
              List.filter_cons, hd_cast, hd_sub, Bool.false_eq_true, ↓reduceIte, ih]
      rw [hTris'_def, hAux tris, hFilterXY]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hf₀_eq, hf₁_eq, hf₂_eq]

    have hSpokeFilt : ∀ w : Fin n,
        tris'.filter (fun f' => decide (({w.castSucc, m} : Finset (Fin (n + 1))) ⊆ f')) =
          ([f₁, f₂] : List (Finset (Fin (n + 1)))).filter (fun f' => decide (w.castSucc ∈ f')) := by
      intro w
      have hSubIff : ∀ f' : Finset (Fin (n + 1)),
          decide (({w.castSucc, m} : Finset (Fin (n + 1))) ⊆ f') =
            (decide (m ∈ f') && decide (w.castSucc ∈ f')) := by
        intro f'
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        constructor
        · intro h; exact ⟨h (by simp), h (by simp)⟩
        · rintro ⟨hm_f, hw_f⟩ q hq
          rcases Finset.mem_insert.mp hq with hqw | hqm
          · exact hqw ▸ hw_f
          · rw [Finset.mem_singleton.mp hqm]; exact hm_f
      have hAux : ∀ L' : List (Finset (Fin (n + 1))),
          L'.filter (fun f' => decide (({w.castSucc, m} : Finset (Fin (n + 1))) ⊆ f')) =
            (L'.filter (fun f' => decide (m ∈ f'))).filter
              (fun f' => decide (w.castSucc ∈ f')) := by
        intro L'
        induction L' with
        | nil => simp
        | cons f' tl' ih =>
          rw [List.filter_cons, hSubIff f']
          by_cases hm_f : m ∈ f'
          · simp [hm_f, List.filter_cons, ih]
          · simp [hm_f, ih]
      rw [hAux tris', hTrisM]

    have hMult_xm :
        (tris'.filter (fun f' => decide (({x', m} : Finset (Fin (n + 1))) ⊆ f'))).length = 1 := by
      rw [hSpokeFilt x]
      have h1 : decide (x.castSucc ∈ f₁) = true := by simp [f₁, x']
      have h2 : decide (x.castSucc ∈ f₂) = false := by
        change decide (x' ∈ f₂) = false
        simp [f₂, hx'_ne_m, hx'_ne_y', hz'_ne_x'.symm]
      simp only [List.filter_cons, List.filter_nil, h1, h2]; rfl
    have hMult_my :
        (tris'.filter (fun f' => decide (({m, y'} : Finset (Fin (n + 1))) ⊆ f'))).length = 1 := by
      rw [Finset.pair_comm m y', hSpokeFilt y]
      have h1 : decide (y.castSucc ∈ f₁) = false := by
        change decide (y' ∈ f₁) = false
        simp [f₁, hx'_ne_y'.symm, hy'_ne_m, hz'_ne_y'.symm]
      have h2 : decide (y.castSucc ∈ f₂) = true := by simp [f₂, y']
      simp only [List.filter_cons, List.filter_nil, h1, h2]; rfl
    have hMult_mz :
        (tris'.filter (fun f' => decide (({m, z'} : Finset (Fin (n + 1))) ⊆ f'))).length = 2 := by
      rw [Finset.pair_comm m z', hSpokeFilt z]
      have h1 : decide (z.castSucc ∈ f₁) = true := by simp [f₁, z']
      have h2 : decide (z.castSucc ∈ f₂) = true := by simp [f₂, z']
      simp only [List.filter_cons, List.filter_nil, h1, h2]; rfl
    have hMult_m_other : ∀ w : Fin n, w ≠ x → w ≠ y → w ≠ z →
        (tris'.filter (fun f' => decide (({w.castSucc, m} : Finset (Fin (n + 1))) ⊆ f'))).length = 0 := by
      intro w hwx hwy hwz
      rw [hSpokeFilt w]
      have hwx' : w.castSucc ≠ x' := fun h => hwx (Fin.castSucc_inj.mp h)
      have hwy' : w.castSucc ≠ y' := fun h => hwy (Fin.castSucc_inj.mp h)
      have hwz' : w.castSucc ≠ z' := fun h => hwz (Fin.castSucc_inj.mp h)
      have hwm : w.castSucc ≠ m := Fin.castSucc_ne_last w
      have h1 : decide (w.castSucc ∈ f₁) = false := by simp [f₁, hwx', hwm, hwz']
      have h2 : decide (w.castSucc ∈ f₂) = false := by simp [f₂, hwm, hwy', hwz']
      simp only [List.filter_cons, List.filter_nil, h1, h2]; rfl

    
    have hFinCases : ∀ q : Fin (n + 1), q = m ∨ ∃ w : Fin n, q = w.castSucc :=
      fun q => Fin.lastCases (Or.inl rfl) (fun w => Or.inr ⟨w, rfl⟩) q

    let E_old : Finset (Finset (Fin n)) := (surf2Edges n tris).erase {x, y}
    let E'_cast : Finset (Finset (Fin (n + 1))) := E_old.image (fun e => e.image Fin.castSucc)
    let E'_new : Finset (Finset (Fin (n + 1))) := {{x', m}, {m, y'}, {m, z'}}

    have hEdges' : surf2Edges (n + 1) tris' = E'_cast ∪ E'_new := by
      ext e'
      constructor
      · intro he'
        have he'_card : e'.card = 2 := (Finset.mem_filter.mp he').2.1
        rcases (Finset.mem_filter.mp he').2.2 with ⟨f', hf', he'_sub⟩
        by_cases hm_e' : m ∈ e'
        · have her_card : (e'.erase m).card = 1 := by
            rw [Finset.card_erase_of_mem hm_e', he'_card]
          rcases Finset.card_eq_one.mp her_card with ⟨q, hq_eq⟩
          have hq_er : q ∈ e'.erase m := by rw [hq_eq]; simp
          have hq_ne_m : q ≠ m := (Finset.mem_erase.mp hq_er).1
          have he'_pair : e' = {q, m} := by
            have h1 := Finset.insert_erase hm_e'
            rw [hq_eq, Finset.pair_comm] at h1
            exact h1.symm
          rcases hFinCases q with hqm | ⟨w, rfl⟩
          · exact absurd hqm hq_ne_m
          · rw [he'_pair] at he'_sub ⊢
            have hpos : 0 < (tris'.filter
                (fun g' => decide (({w.castSucc, m} : Finset (Fin (n + 1))) ⊆ g'))).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hf', decide_eq_true he'_sub⟩)
            by_cases hwx : w = x
            · rw [hwx]; exact Finset.mem_union_right _ (by simp [E'_new, x'])
            · by_cases hwy : w = y
              · rw [hwy, Finset.pair_comm]
                exact Finset.mem_union_right _ (by simp [E'_new, y'])
              · by_cases hwz : w = z
                · rw [hwz, Finset.pair_comm]
                  exact Finset.mem_union_right _ (by simp [E'_new, z'])
                · rw [hMult_m_other w hwx hwy hwz] at hpos
                  omega
        · let e : Finset (Fin n) := Finset.univ.filter (fun u => u.castSucc ∈ e')
          have he_img : e.image Fin.castSucc = e' := by
            ext q
            simp only [Finset.mem_image, e, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact hu
            · intro hq
              rcases hFinCases q with hqm | ⟨u, rfl⟩
              · exact absurd (hqm ▸ hq) hm_e'
              · exact ⟨u, hq, rfl⟩
          have he_card : e.card = 2 := by
            have h1 := Finset.card_image_of_injective e (Fin.castSucc_injective n)
            rw [he_img, he'_card] at h1
            exact h1.symm
          have he_ne_xy : e ≠ {x, y} := by
            intro hEq
            rw [hEq] at he_img
            have hxy'_eq : ({x, y} : Finset (Fin n)).image Fin.castSucc = {x', y'} := by
              simp [x', y']
            rw [hxy'_eq] at he_img
            exact hNoXY' (he_img ▸ he')
          have he_edge : e ∈ surf2Edges n tris :=
            (hEdgeCast_iff e he_card he_ne_xy).mp (he_img.symm ▸ he')
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨e, Finset.mem_erase.mpr ⟨he_ne_xy, he_edge⟩, he_img⟩)
      · intro he'
        rcases Finset.mem_union.mp he' with he_cast | he_new
        · rcases Finset.mem_image.mp he_cast with ⟨e, he_old, rfl⟩
          have he_ne : e ≠ {x, y} := (Finset.mem_erase.mp he_old).1
          have he_edge : e ∈ surf2Edges n tris := (Finset.mem_erase.mp he_old).2
          have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
          exact (hEdgeCast_iff e he_card he_ne).mpr he_edge
        · simp only [E'_new, Finset.mem_insert, Finset.mem_singleton] at he_new
          rcases he_new with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hx'_ne_m,
              f₁, hf₁_mem, by intro q hq; simp [f₁] at hq ⊢; tauto⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hy'_ne_m.symm,
              f₂, hf₂_mem, by intro q hq; simp [f₂] at hq ⊢; tauto⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hz'_ne_m.symm,
              f₁, hf₁_mem, by intro q hq; simp [f₁] at hq ⊢; tauto⟩

    have hEdges'_card : (surf2Edges (n + 1) tris').card = (surf2Edges n tris).card + 2 := by
      have hDisj : Disjoint E'_cast E'_new := by
        rw [Finset.disjoint_left]
        intro e' he_c he_n
        rcases Finset.mem_image.mp he_c with ⟨e, _, rfl⟩
        have hm_not : m ∉ e.image Fin.castSucc := by
          intro hm_in
          rcases Finset.mem_image.mp hm_in with ⟨u, _, hu_eq⟩
          exact Fin.castSucc_ne_last u hu_eq
        simp only [E'_new, Finset.mem_insert, Finset.mem_singleton] at he_n
        rcases he_n with hEq | hEq | hEq <;> exact hm_not (by rw [hEq]; simp)
      have hCardCast : E'_cast.card = E_old.card :=
        Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective n))
      have hCardOld : E_old.card + 1 = (surf2Edges n tris).card :=
        Finset.card_erase_add_one hEdgeXY
      have hne12 : ({x', m} : Finset (Fin (n + 1))) ≠ {m, y'} := by
        intro hEq
        have hx_in : x' ∈ ({m, y'} : Finset (Fin (n + 1))) := hEq ▸ (by simp)
        simp [hx'_ne_m, hx'_ne_y'] at hx_in
      have hne13 : ({x', m} : Finset (Fin (n + 1))) ≠ {m, z'} := by
        intro hEq
        have hx_in : x' ∈ ({m, z'} : Finset (Fin (n + 1))) := hEq ▸ (by simp)
        simp [hx'_ne_m, hz'_ne_x'.symm] at hx_in
      have hne23 : ({m, y'} : Finset (Fin (n + 1))) ≠ {m, z'} := by
        intro hEq
        have hy_in : y' ∈ ({m, z'} : Finset (Fin (n + 1))) := hEq ▸ (by simp)
        simp [hy'_ne_m, hz'_ne_y'.symm] at hy_in
      have hCardNew : E'_new.card = 3 := by
        dsimp only [E'_new]
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
            Finset.card_insert_of_notMem (by simp [hne23]),
            Finset.card_singleton]
      rw [hEdges', Finset.card_union_of_disjoint hDisj, hCardCast, hCardNew]
      omega

    have hTris'_chi :
        ((surf2Verts (n + 1) tris').card : ℤ) -
          ((surf2Edges (n + 1) tris').card : ℤ) +
          (tris'.length : ℤ) = 1 := by
      rw [hVerts'_card, hEdges'_card, hTris'_len]
      omega

    have hTris'_mult12 : ∀ e' ∈ surf2Edges (n + 1) tris',
        (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 1 ∨
        (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro e' he'
      rw [hEdges'] at he'
      rcases Finset.mem_union.mp he' with he_cast | he_new
      · rcases Finset.mem_image.mp he_cast with ⟨e, he_old, rfl⟩
        have he_ne : e ≠ {x, y} := (Finset.mem_erase.mp he_old).1
        have he_edge : e ∈ surf2Edges n tris := (Finset.mem_erase.mp he_old).2
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
        rw [hMultCast e he_card he_ne]
        exact hMult12 e he_edge
      · simp only [E'_new, Finset.mem_insert, Finset.mem_singleton] at he_new
        rcases he_new with rfl | rfl | rfl
        · exact Or.inl hMult_xm
        · exact Or.inl hMult_my
        · exact Or.inr hMult_mz

    
    have hBdryIff : ∀ e' : Finset (Fin (n + 1)),
        e' ∈ surf2BdryEdges (n + 1) tris' ↔
          (∃ e ∈ surf2BdryEdges n tris, e ≠ {x, y} ∧ e' = e.image Fin.castSucc) ∨
          e' = {x.castSucc, Fin.last n} ∨
          e' = {Fin.last n, y.castSucc} := by
      intro e'
      simp only [surf2BdryEdges, Finset.mem_filter]
      constructor
      · rintro ⟨he'_edge, hmult1⟩
        rw [hEdges'] at he'_edge
        rcases Finset.mem_union.mp he'_edge with he_cast | he_new
        · rcases Finset.mem_image.mp he_cast with ⟨e, he_old, rfl⟩
          have he_ne : e ≠ {x, y} := (Finset.mem_erase.mp he_old).1
          have he_edge : e ∈ surf2Edges n tris := (Finset.mem_erase.mp he_old).2
          have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
          rw [hMultCast e he_card he_ne] at hmult1
          exact Or.inl ⟨e, ⟨he_edge, hmult1⟩, he_ne, rfl⟩
        · simp only [E'_new, Finset.mem_insert, Finset.mem_singleton] at he_new
          rcases he_new with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · rw [hMult_mz] at hmult1; omega
      · rintro (⟨e, ⟨he_edge, he_mult1⟩, he_ne, rfl⟩ | rfl | rfl)
        · have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
          refine ⟨(hEdgeCast_iff e he_card he_ne).mpr he_edge, ?_⟩
          rw [hMultCast e he_card he_ne]
          exact he_mult1
        · refine ⟨?_, hMult_xm⟩
          rw [hEdges']; exact Finset.mem_union_right _ (by simp [E'_new, x', m])
        · refine ⟨?_, hMult_my⟩
          rw [hEdges']; exact Finset.mem_union_right _ (by simp [E'_new, y', m])

    have hxm_bdry : ({x', m} : Finset (Fin (n + 1))) ∈ surf2BdryEdges (n + 1) tris' :=
      (hBdryIff _).mpr (Or.inr (Or.inl rfl))
    have hmy_bdry : ({m, y'} : Finset (Fin (n + 1))) ∈ surf2BdryEdges (n + 1) tris' :=
      (hBdryIff _).mpr (Or.inr (Or.inr rfl))

    have hTris'_bdry_ne : (surf2BdryEdges (n + 1) tris').Nonempty := ⟨{x', m}, hxm_bdry⟩

    have hBdryVert_m : ∃ e' ∈ surf2BdryEdges (n + 1) tris', m ∈ e' :=
      ⟨{x', m}, hxm_bdry, by simp⟩

    have hBdryVert_cast : ∀ v : Fin n,
        (∃ e' ∈ surf2BdryEdges (n + 1) tris', v.castSucc ∈ e') ↔
          (∃ e ∈ surf2BdryEdges n tris, v ∈ e) := by
      intro v
      constructor
      · rintro ⟨e', he', hv'⟩
        rcases (hBdryIff e').mp he' with ⟨e, he_b, _, rfl⟩ | rfl | rfl
        · exact ⟨e, he_b, (Fin.castSucc_injective n).mem_finset_image.mp hv'⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
          rcases hv' with hEq | hEq
          · exact ⟨{x, y}, hBdryXY, by rw [Fin.castSucc_inj.mp hEq]; simp⟩
          · exact absurd hEq (Fin.castSucc_ne_last v)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
          rcases hv' with hEq | hEq
          · exact absurd hEq (Fin.castSucc_ne_last v)
          · exact ⟨{x, y}, hBdryXY, by rw [Fin.castSucc_inj.mp hEq]; simp⟩
      · rintro ⟨e, he_b, hv_e⟩
        by_cases he_xy : e = {x, y}
        · subst he_xy
          rcases Finset.mem_insert.mp hv_e with hvx | hvy
          · rw [hvx]; exact ⟨{x', m}, hxm_bdry, by simp [x']⟩
          · rw [Finset.mem_singleton.mp hvy]
            exact ⟨{m, y'}, hmy_bdry, by simp [y']⟩
        · exact ⟨e.image Fin.castSucc, (hBdryIff _).mpr (Or.inl ⟨e, he_b, he_xy, rfl⟩),
            Finset.mem_image_of_mem _ hv_e⟩

    have hTris'_bdry_walk : ∀ u' : Fin (n + 1),
        (∃ e' ∈ surf2BdryEdges (n + 1) tris', u' ∈ e') →
        ∀ v' : Fin (n + 1), (∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
          Relation.ReflTransGen
            (fun a b => ∃ e' ∈ surf2BdryEdges (n + 1) tris', a ∈ e' ∧ b ∈ e') u' v' := by
      have hLiftBdryStep : ∀ a b : Fin n,
          (∃ e ∈ surf2BdryEdges n tris, a ∈ e ∧ b ∈ e) →
          Relation.ReflTransGen
            (fun p q => ∃ e' ∈ surf2BdryEdges (n + 1) tris', p ∈ e' ∧ q ∈ e')
            a.castSucc b.castSucc := by
        rintro a b ⟨e, he_b, hae, hbe⟩
        by_cases he_xy : e = {x, y}
        · subst he_xy
          have hToM : ∀ u ∈ ({x, y} : Finset (Fin n)),
              Relation.ReflTransGen
                (fun p q => ∃ e' ∈ surf2BdryEdges (n + 1) tris', p ∈ e' ∧ q ∈ e')
                u.castSucc m ∧
              Relation.ReflTransGen
                (fun p q => ∃ e' ∈ surf2BdryEdges (n + 1) tris', p ∈ e' ∧ q ∈ e')
                m u.castSucc := by
            intro u hu
            rcases Finset.mem_insert.mp hu with hux | huy
            · rw [hux]
              exact ⟨Relation.ReflTransGen.single ⟨{x', m}, hxm_bdry, by simp [x'], by simp⟩,
                Relation.ReflTransGen.single ⟨{x', m}, hxm_bdry, by simp, by simp [x']⟩⟩
            · rw [Finset.mem_singleton.mp huy]
              exact ⟨Relation.ReflTransGen.single ⟨{m, y'}, hmy_bdry, by simp [y'], by simp⟩,
                Relation.ReflTransGen.single ⟨{m, y'}, hmy_bdry, by simp, by simp [y']⟩⟩
          exact (hToM a hae).1.trans (hToM b hbe).2
        · exact Relation.ReflTransGen.single
            ⟨e.image Fin.castSucc, (hBdryIff _).mpr (Or.inl ⟨e, he_b, he_xy, rfl⟩),
              Finset.mem_image_of_mem _ hae, Finset.mem_image_of_mem _ hbe⟩
      have hLiftBdryWalk : ∀ a b : Fin n,
          Relation.ReflTransGen (fun p q => ∃ e ∈ surf2BdryEdges n tris, p ∈ e ∧ q ∈ e) a b →
          Relation.ReflTransGen
            (fun p q => ∃ e' ∈ surf2BdryEdges (n + 1) tris', p ∈ e' ∧ q ∈ e')
            a.castSucc b.castSucc := by
        intro a b hW
        refine Relation.ReflTransGen.head_induction_on hW Relation.ReflTransGen.refl ?_
        intro p q hpq _ ih
        exact (hLiftBdryStep p q hpq).trans ih
      have hx_bdry : ∃ e ∈ surf2BdryEdges n tris, x ∈ e := ⟨{x, y}, hBdryXY, by simp⟩
      have hm_to_x' : Relation.ReflTransGen
          (fun a b => ∃ e' ∈ surf2BdryEdges (n + 1) tris', a ∈ e' ∧ b ∈ e') m x' :=
        Relation.ReflTransGen.single ⟨{x', m}, hxm_bdry, by simp, by simp [x']⟩
      have hx'_to_m : Relation.ReflTransGen
          (fun a b => ∃ e' ∈ surf2BdryEdges (n + 1) tris', a ∈ e' ∧ b ∈ e') x' m :=
        Relation.ReflTransGen.single ⟨{x', m}, hxm_bdry, by simp [x'], by simp⟩
      intro u' hu' v' hv'
      rcases hFinCases u' with hu'm | ⟨u, rfl⟩ <;> rcases hFinCases v' with hv'm | ⟨v, rfl⟩
      · rw [hu'm, hv'm]
      · rw [hu'm]
        exact hm_to_x'.trans (hLiftBdryWalk x v (hBdryWalk0 x hx_bdry v ((hBdryVert_cast v).mp hv')))
      · rw [hv'm]
        exact (hLiftBdryWalk u x (hBdryWalk0 u ((hBdryVert_cast u).mp hu') x hx_bdry)).trans hx'_to_m
      · exact hLiftBdryWalk u v
          (hBdryWalk0 u ((hBdryVert_cast u).mp hu') v ((hBdryVert_cast v).mp hv'))

    
    
    have h1DRelabel : ∀ (v : Fin n) (g : Fin n → Fin (n + 1)),
        v ∈ surf2Verts n tris →
        Function.Injective g →
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let E' := lkEdges.map (fun s => s.image g)
        let V' := Finset.univ.filter (fun u' => ∃ s' ∈ E', u' ∈ s')
        IsSimpleGraphConn V' E' ∧
        ((∃ e' ∈ surf2BdryEdges (n + 1) tris', v.castSucc ∈ e') →
          (V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
          ∀ u' ∈ V',
            (E'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
        ((¬ ∃ e' ∈ surf2BdryEdges (n + 1) tris', v.castSucc ∈ e') →
          ∀ u' ∈ V', (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
      intro v g hv hg lkEdges E' V'
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      have hBase := hLinks0 v hv
      have hVEq : V' = lkVerts.image g := by
        ext u'
        simp only [V', lkVerts, E', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, List.mem_map]
        constructor
        · rintro ⟨s', ⟨s, hs, rfl⟩, hu'⟩
          rcases Finset.mem_image.mp hu' with ⟨u, hus, rfl⟩
          exact ⟨u, ⟨s, hs, hus⟩, rfl⟩
        · rintro ⟨u, ⟨s, hs, hus⟩, rfl⟩
          exact ⟨s.image g, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem g hus⟩
      have hDegMap : ∀ u : Fin n,
          (E'.filter (fun s' => decide (g u ∈ s'))).length =
            (lkEdges.filter (fun s => decide (u ∈ s))).length := by
        intro u
        have hDec : (fun s : Finset (Fin n) => decide (g u ∈ s.image g)) =
            (fun s => decide (u ∈ s)) := by
          ext s
          exact decide_eq_decide.mpr hg.mem_finset_image
        dsimp only [E']
        rw [List.filter_map, List.length_map]
        exact congrArg (fun p => (lkEdges.filter p).length) hDec
      refine ⟨?_, ?_, ?_⟩
      · rw [hVEq]
        refine ⟨hBase.1.1.image g, ?_⟩
        intro u' hu' w' hw'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
        have hW := hBase.1.2 u hu w hw
        refine Relation.ReflTransGen.head_induction_on hW Relation.ReflTransGen.refl ?_
        intro a b ⟨s, hs, has, hbs⟩ _ ih
        exact (Relation.ReflTransGen.single
          ⟨s.image g, List.mem_map.mpr ⟨s, hs, rfl⟩,
            Finset.mem_image_of_mem g has, Finset.mem_image_of_mem g hbs⟩).trans ih
      · intro hB'
        have hB := hBase.2.1 ((hBdryVert_cast v).mp hB')
        refine ⟨?_, ?_⟩
        · have hFiltImg :
              V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
              (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).image g := by
            ext u'
            rw [Finset.mem_filter, hVEq]
            simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hlen⟩
              rw [hDegMap u] at hlen
              exact ⟨u, ⟨hu, hlen⟩, rfl⟩
            · rintro ⟨u, ⟨hu, hlen⟩, rfl⟩
              rw [hDegMap u]
              exact ⟨⟨u, hu, rfl⟩, hlen⟩
          rw [hFiltImg, Finset.card_image_of_injective _ hg]
          exact hB.1
        · intro u' hu'
          rw [hVEq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hDegMap u]
          exact hB.2 u hu
      · intro hNotB' u' hu'
        have hNotB : ¬ ∃ e ∈ surf2BdryEdges n tris, v ∈ e :=
          fun hB => hNotB' ((hBdryVert_cast v).mpr hB)
        rw [hVEq] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hDegMap u]
        exact hBase.2.2 hNotB u hu

    
    let sub1 : Finset (Fin n) → List (Finset (Fin (n + 1))) := fun s =>
      if s = {x, y} then [{x', m}, {m, y'}] else [s.image Fin.castSucc]
    have h1DSubdiv :
        let lkZ := (tris.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})
        let E' := lkZ.flatMap sub1
        let V' := Finset.univ.filter (fun u' => ∃ s' ∈ E', u' ∈ s')
        IsSimpleGraphConn V' E' ∧
        ((∃ e' ∈ surf2BdryEdges (n + 1) tris', z.castSucc ∈ e') →
          (V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
          ∀ u' ∈ V',
            (E'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
        ((¬ ∃ e' ∈ surf2BdryEdges (n + 1) tris', z.castSucc ∈ e') →
          ∀ u' ∈ V', (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
      intro lkZ E' V'
      have hz_verts : z ∈ surf2Verts n tris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₀, hf₀_mem, hz_in_f₀⟩
      let VZ := Finset.univ.filter (fun u => ∃ s ∈ lkZ, u ∈ s)
      have hBase := hLinks0 z hz_verts
      have hLkZ_nd : lkZ.Nodup := by
        refine List.Nodup.map_on ?_ (hNd.filter _)
        intro fa hfa fb hfb hEq
        have hza : z ∈ fa := of_decide_eq_true (List.mem_filter.mp hfa).2
        have hzb : z ∈ fb := of_decide_eq_true (List.mem_filter.mp hfb).2
        rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
        calc fa = insert z (fa.erase z) := (Finset.insert_erase hza).symm
          _ = insert z (fb.erase z) := by rw [hEq]
          _ = fb := Finset.insert_erase hzb
      have hf₀_sdiff_z : f₀ \ {z} = {x, y} := by
        rw [hf₀_eq]
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu | hu | hu, huz⟩
          · exact Or.inl hu
          · exact Or.inr hu
          · exact absurd hu huz
        · rintro (hu | hu) <;> rw [hu]
          · exact ⟨Or.inl rfl, hzx.symm⟩
          · exact ⟨Or.inr (Or.inl rfl), hzy.symm⟩
      have hxy_in_lkZ : ({x, y} : Finset (Fin n)) ∈ lkZ := by
        dsimp only [lkZ]
        exact List.mem_map.mpr ⟨f₀,
          List.mem_filter.mpr ⟨hf₀_mem, decide_eq_true hz_in_f₀⟩, hf₀_sdiff_z⟩
      have hx_in_VZ : x ∈ VZ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, {x, y}, hxy_in_lkZ, by simp⟩
      have hy_in_VZ : y ∈ VZ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, {x, y}, hxy_in_lkZ, by simp⟩
      have hxm_in_E' : ({x', m} : Finset (Fin (n + 1))) ∈ E' := by
        dsimp only [E']
        exact List.mem_flatMap.mpr ⟨{x, y}, hxy_in_lkZ, by simp [sub1]⟩
      have hmy_in_E' : ({m, y'} : Finset (Fin (n + 1))) ∈ E' := by
        dsimp only [E']
        exact List.mem_flatMap.mpr ⟨{x, y}, hxy_in_lkZ, by simp [sub1]⟩
      have hV'Eq : V' = insert m (VZ.image Fin.castSucc) := by
        ext u'
        simp only [V', VZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · rintro ⟨s', hs', hu'⟩
          dsimp only [E'] at hs'
          rcases List.mem_flatMap.mp hs' with ⟨s, hs, hs'_sub⟩
          dsimp only [sub1] at hs'_sub
          by_cases hs_xy : s = {x, y}
          · rw [if_pos hs_xy] at hs'_sub
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'_sub
            rcases hs'_sub with rfl | rfl
            · rcases Finset.mem_insert.mp hu' with hu'x | h_m
              · rw [hu'x]; exact Or.inr ⟨x, ⟨{x, y}, hxy_in_lkZ, by simp⟩, rfl⟩
              · rw [Finset.mem_singleton.mp h_m]; exact Or.inl rfl
            · rcases Finset.mem_insert.mp hu' with hu'm | h_y
              · exact Or.inl hu'm
              · rw [Finset.mem_singleton.mp h_y]
                exact Or.inr ⟨y, ⟨{x, y}, hxy_in_lkZ, by simp⟩, rfl⟩
          · rw [if_neg hs_xy, List.mem_singleton] at hs'_sub
            subst hs'_sub
            rcases Finset.mem_image.mp hu' with ⟨u, hus, rfl⟩
            exact Or.inr ⟨u, ⟨s, hs, hus⟩, rfl⟩
        · rintro (hu'm | ⟨u, ⟨s, hs, hus⟩, rfl⟩)
          · rw [hu'm]; exact ⟨{x', m}, hxm_in_E', by simp⟩
          · by_cases hs_xy : s = {x, y}
            · subst hs_xy
              rcases Finset.mem_insert.mp hus with hux | huy
              · rw [hux]; exact ⟨{x', m}, hxm_in_E', by simp [x']⟩
              · rw [Finset.mem_singleton.mp huy]
                exact ⟨{m, y'}, hmy_in_E', by simp [y']⟩
            · refine ⟨s.image Fin.castSucc, ?_, Finset.mem_image_of_mem _ hus⟩
              dsimp only [E']
              exact List.mem_flatMap.mpr ⟨s, hs, by simp [sub1, hs_xy]⟩

      have hDeg_m : (E'.filter (fun s' => decide (m ∈ s'))).length = 2 := by
        have hAux : ∀ L : List (Finset (Fin n)),
            L.Nodup →
            ((L.flatMap sub1).filter (fun s' => decide (m ∈ s'))).length =
              if ({x, y} : Finset (Fin n)) ∈ L then 2 else 0 := by
          intro L hL_nd
          induction L with
          | nil => simp
          | cons s tl ih =>
            rw [List.nodup_cons] at hL_nd
            by_cases hs_xy : s = {x, y}
            · subst hs_xy
              have hd1 : decide (m ∈ ({x', m} : Finset (Fin (n + 1)))) = true := by simp
              have hd2 : decide (m ∈ ({m, y'} : Finset (Fin (n + 1)))) = true := by simp
              simp only [List.flatMap_cons, sub1, ↓reduceIte, List.cons_append, List.nil_append,
                List.filter_cons, hd1, hd2, List.length_cons, ih hL_nd.2, if_neg hL_nd.1,
                List.mem_cons, true_or]
            · have hd : decide (m ∈ s.image Fin.castSucc) = false :=
                decide_eq_false (fun hm_in => by
                  rcases Finset.mem_image.mp hm_in with ⟨u, _, hu_eq⟩
                  exact Fin.castSucc_ne_last u hu_eq)
              have hne_symm : ({x, y} : Finset (Fin n)) ≠ s := Ne.symm hs_xy
              simp only [List.flatMap_cons, sub1, if_neg hs_xy, List.cons_append, List.nil_append,
                List.filter_cons, hd, Bool.false_eq_true, ↓reduceIte, ih hL_nd.2, List.mem_cons,
                hne_symm, false_or]
        dsimp only [E']
        rw [hAux lkZ hLkZ_nd, if_pos hxy_in_lkZ]

      have hDeg_cast : ∀ u : Fin n,
          (E'.filter (fun s' => decide (u.castSucc ∈ s'))).length =
            (lkZ.filter (fun s => decide (u ∈ s))).length := by
        intro u
        have hAux : ∀ L : List (Finset (Fin n)),
            ((L.flatMap sub1).filter (fun s' => decide (u.castSucc ∈ s'))).length =
              (L.filter (fun s => decide (u ∈ s))).length := by
          intro L
          induction L with
          | nil => simp
          | cons s tl ih =>
            by_cases hs_xy : s = {x, y}
            · subst hs_xy
              have hum : u.castSucc ≠ m := Fin.castSucc_ne_last u
              by_cases hux : u = x
              · have hd1 : decide (u.castSucc ∈ ({x', m} : Finset (Fin (n + 1)))) = true := by
                  rw [hux]; simp [x']
                have hd2 : decide (u.castSucc ∈ ({m, y'} : Finset (Fin (n + 1)))) = false := by
                  rw [hux]; change decide (x' ∈ ({m, y'} : Finset (Fin (n + 1)))) = false
                  simp [hx'_ne_m, hx'_ne_y']
                have hd0 : decide (u ∈ ({x, y} : Finset (Fin n))) = true := by rw [hux]; simp
                simp only [List.flatMap_cons, sub1, ↓reduceIte, List.cons_append, List.nil_append,
                  List.filter_cons, hd1, hd2, hd0, Bool.false_eq_true, List.length_cons, ih]
              · by_cases huy : u = y
                · have hd1 : decide (u.castSucc ∈ ({x', m} : Finset (Fin (n + 1)))) = false := by
                    rw [huy]; change decide (y' ∈ ({x', m} : Finset (Fin (n + 1)))) = false
                    simp [hx'_ne_y'.symm, hy'_ne_m]
                  have hd2 : decide (u.castSucc ∈ ({m, y'} : Finset (Fin (n + 1)))) = true := by
                    rw [huy]; simp [y']
                  have hd0 : decide (u ∈ ({x, y} : Finset (Fin n))) = true := by rw [huy]; simp
                  simp only [List.flatMap_cons, sub1, ↓reduceIte, List.cons_append, List.nil_append,
                    List.filter_cons, hd1, hd2, hd0, Bool.false_eq_true, List.length_cons, ih]
                · have hux' : u.castSucc ≠ x' := fun h => hux (Fin.castSucc_inj.mp h)
                  have huy' : u.castSucc ≠ y' := fun h => huy (Fin.castSucc_inj.mp h)
                  have hd1 : decide (u.castSucc ∈ ({x', m} : Finset (Fin (n + 1)))) = false := by
                    simp [hux', hum]
                  have hd2 : decide (u.castSucc ∈ ({m, y'} : Finset (Fin (n + 1)))) = false := by
                    simp [hum, huy']
                  have hd0 : decide (u ∈ ({x, y} : Finset (Fin n))) = false := by simp [hux, huy]
                  simp only [List.flatMap_cons, sub1, ↓reduceIte, List.cons_append, List.nil_append,
                    List.filter_cons, hd1, hd2, hd0, Bool.false_eq_true, ih]
            · have hd : decide (u.castSucc ∈ s.image Fin.castSucc) = decide (u ∈ s) :=
                decide_eq_decide.mpr (Fin.castSucc_injective n).mem_finset_image
              have hSub : sub1 s = [s.image Fin.castSucc] := if_neg hs_xy
              simp only [List.flatMap_cons, hSub, List.cons_append, List.nil_append,
                List.filter_cons, hd]
              by_cases hus : u ∈ s
              · have hb : decide (u ∈ s) = true := decide_eq_true hus
                simp only [hb, ↓reduceIte, List.length_cons, ih]
              · have hb : decide (u ∈ s) = false := decide_eq_false hus
                simp only [hb, Bool.false_eq_true, ↓reduceIte, ih]
        exact hAux lkZ

      refine ⟨?_, ?_, ?_⟩
      · refine ⟨⟨m, by rw [hV'Eq]; simp⟩, ?_⟩
        have hLiftStep : ∀ a b : Fin n,
            (∃ s ∈ lkZ, a ∈ s ∧ b ∈ s) →
            Relation.ReflTransGen (fun p q => ∃ s' ∈ E', p ∈ s' ∧ q ∈ s')
              a.castSucc b.castSucc := by
          rintro a b ⟨s, hs, has, hbs⟩
          by_cases hs_xy : s = {x, y}
          · subst hs_xy
            have hToM : ∀ u ∈ ({x, y} : Finset (Fin n)),
                Relation.ReflTransGen (fun p q => ∃ s' ∈ E', p ∈ s' ∧ q ∈ s') u.castSucc m ∧
                Relation.ReflTransGen (fun p q => ∃ s' ∈ E', p ∈ s' ∧ q ∈ s') m u.castSucc := by
              intro u hu
              rcases Finset.mem_insert.mp hu with hux | huy
              · rw [hux]
                exact ⟨Relation.ReflTransGen.single ⟨{x', m}, hxm_in_E', by simp [x'], by simp⟩,
                  Relation.ReflTransGen.single ⟨{x', m}, hxm_in_E', by simp, by simp [x']⟩⟩
              · rw [Finset.mem_singleton.mp huy]
                exact ⟨Relation.ReflTransGen.single ⟨{m, y'}, hmy_in_E', by simp [y'], by simp⟩,
                  Relation.ReflTransGen.single ⟨{m, y'}, hmy_in_E', by simp, by simp [y']⟩⟩
            exact (hToM a has).1.trans (hToM b hbs).2
          · have hs'_in : s.image Fin.castSucc ∈ E' :=
              List.mem_flatMap.mpr ⟨s, hs, by simp [sub1, hs_xy]⟩
            exact Relation.ReflTransGen.single
              ⟨s.image Fin.castSucc, hs'_in,
                Finset.mem_image_of_mem _ has, Finset.mem_image_of_mem _ hbs⟩
        have hLiftWalk : ∀ a b : Fin n,
            Relation.ReflTransGen (fun p q => ∃ s ∈ lkZ, p ∈ s ∧ q ∈ s) a b →
            Relation.ReflTransGen (fun p q => ∃ s' ∈ E', p ∈ s' ∧ q ∈ s')
              a.castSucc b.castSucc := by
          intro a b hW
          refine Relation.ReflTransGen.head_induction_on hW Relation.ReflTransGen.refl ?_
          intro p q hpq _ ih
          exact (hLiftStep p q hpq).trans ih
        have hm_x' : Relation.ReflTransGen (fun p q => ∃ s' ∈ E', p ∈ s' ∧ q ∈ s') m x' :=
          Relation.ReflTransGen.single ⟨{x', m}, hxm_in_E', by simp, by simp [x']⟩
        have hx'_m : Relation.ReflTransGen (fun p q => ∃ s' ∈ E', p ∈ s' ∧ q ∈ s') x' m :=
          Relation.ReflTransGen.single ⟨{x', m}, hxm_in_E', by simp [x'], by simp⟩
        intro u' hu' w' hw'
        rw [hV'Eq, Finset.mem_insert, Finset.mem_image] at hu' hw'
        rcases hu' with hu'm | ⟨u, hu, rfl⟩ <;> rcases hw' with hw'm | ⟨w, hw, rfl⟩
        · rw [hu'm, hw'm]
        · rw [hu'm]; exact hm_x'.trans (hLiftWalk x w (hBase.1.2 x hx_in_VZ w hw))
        · rw [hw'm]; exact (hLiftWalk u x (hBase.1.2 u hu x hx_in_VZ)).trans hx'_m
        · exact hLiftWalk u w (hBase.1.2 u hu w hw)
      · intro hB'
        have hB := hBase.2.1 ((hBdryVert_cast z).mp hB')
        refine ⟨?_, ?_⟩
        · have hFiltImg :
              V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
              (VZ.filter (fun u => (lkZ.filter (fun s => decide (u ∈ s))).length = 1)).image
                Fin.castSucc := by
            ext u'
            rw [Finset.mem_filter, hV'Eq]
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨hu'm | ⟨u, hu, rfl⟩, hlen⟩
              · rw [hu'm, hDeg_m] at hlen; omega
              · rw [hDeg_cast u] at hlen
                exact ⟨u, ⟨hu, hlen⟩, rfl⟩
            · rintro ⟨u, ⟨hu, hlen⟩, rfl⟩
              rw [hDeg_cast u]
              exact ⟨Or.inr ⟨u, hu, rfl⟩, hlen⟩
          rw [hFiltImg, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
          exact hB.1
        · intro u' hu'
          rw [hV'Eq, Finset.mem_insert, Finset.mem_image] at hu'
          rcases hu' with hu'm | ⟨u, hu, rfl⟩
          · rw [hu'm]; exact Or.inr hDeg_m
          · rw [hDeg_cast u]; exact hB.2 u hu
      · intro hNotB' u' hu'
        have hNotB : ¬ ∃ e ∈ surf2BdryEdges n tris, z ∈ e :=
          fun hB => hNotB' ((hBdryVert_cast z).mpr hB)
        rw [hV'Eq, Finset.mem_insert, Finset.mem_image] at hu'
        rcases hu' with hu'm | ⟨u, hu, rfl⟩
        · rw [hu'm]; exact hDeg_m
        · rw [hDeg_cast u]; exact hBase.2.2 hNotB u hu

    
    have hTris'_links : ∀ v' ∈ surf2Verts (n + 1) tris',
        let lkEdges' := (tris'.filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})
        let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
        IsSimpleGraphConn lkVerts' lkEdges' ∧
        ((∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
          (lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
          ∀ u' ∈ lkVerts',
            (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
        ((¬ ∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
          ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
      intro v' hv'
      rw [hVerts', Finset.mem_insert, Finset.mem_image] at hv'
      rcases hv' with hv'm | ⟨v, hv_verts, rfl⟩
      · 
        rw [hv'm]
        intro lkEdges' lkVerts'
        have hLkM : lkEdges' = [{x', z'}, {y', z'}] := by
          dsimp only [lkEdges']
          rw [hTrisM]
          have hs1 : f₁ \ {m} = {x', z'} := by
            ext q
            simp only [f₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hq | hq | hq, hqm⟩
              · exact Or.inl hq
              · exact absurd hq hqm
              · exact Or.inr hq
            · rintro (hq | hq) <;> rw [hq]
              · exact ⟨Or.inl rfl, hx'_ne_m⟩
              · exact ⟨Or.inr (Or.inr rfl), hz'_ne_m⟩
          have hs2 : f₂ \ {m} = {y', z'} := by
            ext q
            simp only [f₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hq | hq | hq, hqm⟩
              · exact absurd hq hqm
              · exact Or.inl hq
              · exact Or.inr hq
            · rintro (hq | hq) <;> rw [hq]
              · exact ⟨Or.inr (Or.inl rfl), hy'_ne_m⟩
              · exact ⟨Or.inr (Or.inr rfl), hz'_ne_m⟩
          simp only [List.map_cons, List.map_nil, hs1, hs2]
        have hP2 := hPath2Link x' y' z' hx'_ne_y' hz'_ne_x'.symm hz'_ne_y'.symm
        have hVM : lkVerts' = Finset.univ.filter
            (fun u' => ∃ s' ∈ ([{x', z'}, {y', z'}] : List (Finset (Fin (n + 1)))), u' ∈ s') := by
          dsimp only [lkVerts']; rw [hLkM]
        rw [hLkM, hVM]
        exact ⟨hP2.1, fun _ => ⟨hP2.2.1, hP2.2.2⟩, fun hNot => False.elim (hNot hBdryVert_m)⟩
      · 
        by_cases hvx : v = x
        · 
          rw [hvx]
          intro lkEdges' lkVerts'
          have hx_verts : x ∈ surf2Verts n tris := hvx ▸ hv_verts
          have hLkX : lkEdges' =
              ((tris.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})).map
                (fun s => s.image (fc1iRepVert y)) := by
            have hAux : ∀ L : List (Finset (Fin n)),
                (((L.flatMap emit).filter (fun f' => decide (x' ∈ f'))).map
                  (fun f' => f' \ {x'})) =
                ((L.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})).map
                  (fun s => s.image (fc1iRepVert y)) := by
              intro L
              induction L with
              | nil => simp
              | cons f tl ih =>
                by_cases hxy_f : x ∈ f ∧ y ∈ f
                · have hd0 : decide (x ∈ f) = true := decide_eq_true hxy_f.1
                  have hd1 : decide (x' ∈ f.image (fc1iRepVert y)) = true :=
                    decide_eq_true (Finset.mem_image.mpr ⟨x, hxy_f.1, by simp [fc1iRepVert, hxy, x']⟩)
                  have hd2 : decide (x' ∈ f.image (fc1iRepVert x)) = false :=
                    decide_eq_false (fun hx_in => by
                      rcases Finset.mem_image.mp hx_in with ⟨u, _, hu_eq⟩
                      dsimp only [fc1iRepVert] at hu_eq
                      by_cases hux : u = x
                      · rw [if_pos hux] at hu_eq; exact Fin.castSucc_ne_last x hu_eq.symm
                      · rw [if_neg hux] at hu_eq; exact hux (Fin.castSucc_inj.mp hu_eq))
                  have hSdiff : f.image (fc1iRepVert y) \ {x'} = (f \ {x}).image (fc1iRepVert y) := by
                    have hSing : ({x'} : Finset (Fin (n + 1))) =
                        ({x} : Finset (Fin n)).image (fc1iRepVert y) := by
                      simp [fc1iRepVert, hxy, x']
                    rw [hSing, ← Finset.image_sdiff f {x} (hRep_inj y)]
                  simp only [List.flatMap_cons, emit, if_pos hxy_f, List.cons_append,
                    List.nil_append, List.filter_cons, hd1, hd2, hd0, Bool.false_eq_true,
                    ↓reduceIte, List.map_cons, hSdiff, ih]
                · have hd_cast : decide (x' ∈ f.image Fin.castSucc) = decide (x ∈ f) :=
                    decide_eq_decide.mpr (Fin.castSucc_injective n).mem_finset_image
                  have hEf : emit f = [f.image Fin.castSucc] := if_neg hxy_f
                  simp only [List.flatMap_cons, hEf, List.cons_append,
                    List.nil_append, List.filter_cons, hd_cast]
                  by_cases hxf : x ∈ f
                  · have hyf : y ∉ f := fun hy => hxy_f ⟨hxf, hy⟩
                    have hSdiff : f.image Fin.castSucc \ {x'} =
                        (f \ {x}).image (fc1iRepVert y) := by
                      have hSing : ({x'} : Finset (Fin (n + 1))) =
                          ({x} : Finset (Fin n)).image Fin.castSucc := by simp [x']
                      rw [hSing, ← Finset.image_sdiff f {x} (Fin.castSucc_injective n)]
                      refine Finset.image_congr (fun u hu => ?_)
                      have huy : u ≠ y := fun h => hyf (h ▸ (Finset.mem_sdiff.mp hu).1)
                      simp [fc1iRepVert, huy]
                    have hb : decide (x ∈ f) = true := decide_eq_true hxf
                    simp only [hb, ↓reduceIte, List.map_cons, hSdiff, ih]
                  · have hb : decide (x ∈ f) = false := decide_eq_false hxf
                    simp only [hb, Bool.false_eq_true, ↓reduceIte, ih]
            dsimp only [lkEdges', x']
            rw [hTris'_def]
            exact hAux tris
          have hRel := h1DRelabel x (fc1iRepVert y) hx_verts (hRep_inj y)
          have hVX : lkVerts' = Finset.univ.filter (fun u' =>
              ∃ s' ∈ (((tris.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})).map
                (fun s => s.image (fc1iRepVert y))), u' ∈ s') := by
            dsimp only [lkVerts']; rw [hLkX]
          rw [hLkX, hVX]
          exact hRel
        · by_cases hvy : v = y
          · 
            rw [hvy]
            intro lkEdges' lkVerts'
            have hy_verts : y ∈ surf2Verts n tris := hvy ▸ hv_verts
            have hLkY : lkEdges' =
                ((tris.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})).map
                  (fun s => s.image (fc1iRepVert x)) := by
              have hAux : ∀ L : List (Finset (Fin n)),
                  (((L.flatMap emit).filter (fun f' => decide (y' ∈ f'))).map
                    (fun f' => f' \ {y'})) =
                  ((L.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})).map
                    (fun s => s.image (fc1iRepVert x)) := by
                intro L
                induction L with
                | nil => simp
                | cons f tl ih =>
                  by_cases hxy_f : x ∈ f ∧ y ∈ f
                  · have hd0 : decide (y ∈ f) = true := decide_eq_true hxy_f.2
                    have hd1 : decide (y' ∈ f.image (fc1iRepVert y)) = false :=
                      decide_eq_false (fun hy_in => by
                        rcases Finset.mem_image.mp hy_in with ⟨u, _, hu_eq⟩
                        dsimp only [fc1iRepVert] at hu_eq
                        by_cases huy : u = y
                        · rw [if_pos huy] at hu_eq; exact Fin.castSucc_ne_last y hu_eq.symm
                        · rw [if_neg huy] at hu_eq; exact huy (Fin.castSucc_inj.mp hu_eq))
                    have hd2 : decide (y' ∈ f.image (fc1iRepVert x)) = true :=
                      decide_eq_true (Finset.mem_image.mpr
                        ⟨y, hxy_f.2, by simp [fc1iRepVert, hxy.symm, y']⟩)
                    have hSdiff : f.image (fc1iRepVert x) \ {y'} =
                        (f \ {y}).image (fc1iRepVert x) := by
                      have hSing : ({y'} : Finset (Fin (n + 1))) =
                          ({y} : Finset (Fin n)).image (fc1iRepVert x) := by
                        simp [fc1iRepVert, hxy.symm, y']
                      rw [hSing, ← Finset.image_sdiff f {y} (hRep_inj x)]
                    simp only [List.flatMap_cons, emit, if_pos hxy_f, List.cons_append,
                      List.nil_append, List.filter_cons, hd1, hd2, hd0, Bool.false_eq_true,
                      ↓reduceIte, List.map_cons, hSdiff, ih]
                  · have hd_cast : decide (y' ∈ f.image Fin.castSucc) = decide (y ∈ f) :=
                      decide_eq_decide.mpr (Fin.castSucc_injective n).mem_finset_image
                    have hEf : emit f = [f.image Fin.castSucc] := if_neg hxy_f
                    simp only [List.flatMap_cons, hEf, List.cons_append,
                      List.nil_append, List.filter_cons, hd_cast]
                    by_cases hyf : y ∈ f
                    · have hxf : x ∉ f := fun hx => hxy_f ⟨hx, hyf⟩
                      have hSdiff : f.image Fin.castSucc \ {y'} =
                          (f \ {y}).image (fc1iRepVert x) := by
                        have hSing : ({y'} : Finset (Fin (n + 1))) =
                            ({y} : Finset (Fin n)).image Fin.castSucc := by simp [y']
                        rw [hSing, ← Finset.image_sdiff f {y} (Fin.castSucc_injective n)]
                        refine Finset.image_congr (fun u hu => ?_)
                        have hux : u ≠ x := fun h => hxf (h ▸ (Finset.mem_sdiff.mp hu).1)
                        simp [fc1iRepVert, hux]
                      have hb : decide (y ∈ f) = true := decide_eq_true hyf
                      simp only [hb, ↓reduceIte, List.map_cons, hSdiff, ih]
                    · have hb : decide (y ∈ f) = false := decide_eq_false hyf
                      simp only [hb, Bool.false_eq_true, ↓reduceIte, ih]
              dsimp only [lkEdges', y']
              rw [hTris'_def]
              exact hAux tris
            have hRel := h1DRelabel y (fc1iRepVert x) hy_verts (hRep_inj x)
            have hVY : lkVerts' = Finset.univ.filter (fun u' =>
                ∃ s' ∈ (((tris.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})).map
                  (fun s => s.image (fc1iRepVert x))), u' ∈ s') := by
              dsimp only [lkVerts']; rw [hLkY]
            rw [hLkY, hVY]
            exact hRel
          · by_cases hvz : v = z
            · 
              rw [hvz]
              intro lkEdges' lkVerts'
              have hLkZ_eq : lkEdges' =
                  ((tris.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})).flatMap
                    sub1 := by
                have hAux : ∀ L : List (Finset (Fin n)),
                    (∀ f ∈ L, (x ∈ f ∧ y ∈ f) → f = {x, y, z}) →
                    (((L.flatMap emit).filter (fun f' => decide (z' ∈ f'))).map
                      (fun f' => f' \ {z'})) =
                    ((L.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})).flatMap
                      sub1 := by
                  intro L hL_split
                  induction L with
                  | nil => simp
                  | cons f tl ih =>
                    have htl_split : ∀ g ∈ tl, (x ∈ g ∧ y ∈ g) → g = {x, y, z} :=
                      fun g hg => hL_split g (List.mem_cons_of_mem f hg)
                    by_cases hxy_f : x ∈ f ∧ y ∈ f
                    · have hf_xyz : f = {x, y, z} :=
                        hL_split f (List.mem_cons_self ..) hxy_f
                      subst hf_xyz
                      have hd0 : decide (z ∈ ({x, y, z} : Finset (Fin n))) = true := by simp
                      have hd1 : decide (z' ∈ f₁) = true := by simp [f₁]
                      have hd2 : decide (z' ∈ f₂) = true := by simp [f₂]
                      have hs1 : f₁ \ {z'} = {x', m} := by
                        ext q
                        simp only [f₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                        constructor
                        · rintro ⟨hq | hq | hq, hqz⟩
                          · exact Or.inl hq
                          · exact Or.inr hq
                          · exact absurd hq hqz
                        · rintro (hq | hq) <;> rw [hq]
                          · exact ⟨Or.inl rfl, hz'_ne_x'.symm⟩
                          · exact ⟨Or.inr (Or.inl rfl), hz'_ne_m.symm⟩
                      have hs2 : f₂ \ {z'} = {m, y'} := by
                        ext q
                        simp only [f₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                        constructor
                        · rintro ⟨hq | hq | hq, hqz⟩
                          · exact Or.inl hq
                          · exact Or.inr hq
                          · exact absurd hq hqz
                        · rintro (hq | hq) <;> rw [hq]
                          · exact ⟨Or.inl rfl, hz'_ne_m.symm⟩
                          · exact ⟨Or.inr (Or.inl rfl), hz'_ne_y'.symm⟩
                      have hSdiffXYZ : ({x, y, z} : Finset (Fin n)) \ {z} = {x, y} := by
                        ext u
                        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                        constructor
                        · rintro ⟨hu | hu | hu, huz⟩
                          · exact Or.inl hu
                          · exact Or.inr hu
                          · exact absurd hu huz
                        · rintro (hu | hu) <;> rw [hu]
                          · exact ⟨Or.inl rfl, hzx.symm⟩
                          · exact ⟨Or.inr (Or.inl rfl), hzy.symm⟩
                      simp only [List.flatMap_cons, emit, if_pos hxy_f, hf₁_eq, hf₂_eq,
                        List.cons_append, List.nil_append, List.filter_cons, hd1, hd2, hd0,
                        ↓reduceIte, List.map_cons, hs1, hs2, hSdiffXYZ, sub1, ih htl_split]
                    · have hd_cast : decide (z' ∈ f.image Fin.castSucc) = decide (z ∈ f) :=
                        decide_eq_decide.mpr (Fin.castSucc_injective n).mem_finset_image
                      have hEf : emit f = [f.image Fin.castSucc] := if_neg hxy_f
                      simp only [List.flatMap_cons, hEf, List.cons_append,
                        List.nil_append, List.filter_cons, hd_cast]
                      by_cases hzf : z ∈ f
                      · have hNotXY : f \ {z} ≠ {x, y} := by
                          intro hEq
                          have hxf : x ∈ f :=
                            (Finset.mem_sdiff.mp (hEq ▸ (by simp : x ∈ ({x, y} : Finset (Fin n))))).1
                          have hyf : y ∈ f :=
                            (Finset.mem_sdiff.mp (hEq ▸ (by simp : y ∈ ({x, y} : Finset (Fin n))))).1
                          exact hxy_f ⟨hxf, hyf⟩
                        have hSdiff : f.image Fin.castSucc \ {z'} =
                            (f \ {z}).image Fin.castSucc := by
                          have hSing : ({z'} : Finset (Fin (n + 1))) =
                              ({z} : Finset (Fin n)).image Fin.castSucc := by simp [z']
                          rw [hSing, ← Finset.image_sdiff f {z} (Fin.castSucc_injective n)]
                        have hb : decide (z ∈ f) = true := decide_eq_true hzf
                        have hSub : sub1 (f \ {z}) = [(f \ {z}).image Fin.castSucc] := if_neg hNotXY
                        simp only [hb, ↓reduceIte, List.map_cons, List.flatMap_cons, hSub,
                          List.cons_append, List.nil_append, hSdiff, ih htl_split]
                      · have hb : decide (z ∈ f) = false := decide_eq_false hzf
                        simp only [hb, Bool.false_eq_true, ↓reduceIte, ih htl_split]
                dsimp only [lkEdges', z']
                rw [hTris'_def]
                exact hAux tris (fun f hf hxy_f => hf₀_eq ▸ (hSplitIff f hf).mp hxy_f)
              rcases h1DSubdiv with ⟨⟨⟨w₀, hw₀⟩, hWalkZ⟩, hBdryZ, hIntZ⟩
              have hMemiff : ∀ u', u' ∈ lkVerts' ↔
                  ∃ s' ∈ (((tris.filter (fun f => decide (z ∈ f))).map
                    (fun f => f \ {z})).flatMap sub1), u' ∈ s' := by
                intro u'
                simp only [lkVerts', Finset.mem_filter, Finset.mem_univ, true_and, hLkZ_eq]
              refine ⟨⟨⟨w₀, (hMemiff w₀).mpr (Finset.mem_filter.mp hw₀).2⟩, ?_⟩, ?_, ?_⟩
              · intro a ha b hb
                rw [hLkZ_eq]
                exact hWalkZ a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (hMemiff a).mp ha⟩)
                  b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (hMemiff b).mp hb⟩)
              · intro hBZ
                rcases hBdryZ hBZ with ⟨hCard2, hDeg12⟩
                refine ⟨?_, ?_⟩
                · rw [← hCard2]
                  congr 1
                  ext u'
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemiff, hLkZ_eq]
                · intro u' hu'
                  rw [hLkZ_eq]
                  exact hDeg12 u' (Finset.mem_filter.mpr ⟨Finset.mem_univ u', (hMemiff u').mp hu'⟩)
              · intro hNotBZ u' hu'
                rw [hLkZ_eq]
                exact hIntZ hNotBZ u'
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ u', (hMemiff u').mp hu'⟩)
            · 
              intro lkEdges' lkVerts'
              have hLkV : lkEdges' =
                  ((tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
                    (fun s => s.image Fin.castSucc) := by
                have hAux : ∀ L : List (Finset (Fin n)),
                    (∀ f ∈ L, (x ∈ f ∧ y ∈ f) → f = {x, y, z}) →
                    (((L.flatMap emit).filter (fun f' => decide (v.castSucc ∈ f'))).map
                      (fun f' => f' \ {v.castSucc})) =
                    ((L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
                      (fun s => s.image Fin.castSucc) := by
                  intro L hL_split
                  induction L with
                  | nil => simp
                  | cons f tl ih =>
                    have htl_split : ∀ g ∈ tl, (x ∈ g ∧ y ∈ g) → g = {x, y, z} :=
                      fun g hg => hL_split g (List.mem_cons_of_mem f hg)
                    by_cases hxy_f : x ∈ f ∧ y ∈ f
                    · have hf_xyz : f = {x, y, z} :=
                        hL_split f (List.mem_cons_self ..) hxy_f
                      subst hf_xyz
                      have hvx' : v.castSucc ≠ x' := fun h => hvx (Fin.castSucc_inj.mp h)
                      have hvy' : v.castSucc ≠ y' := fun h => hvy (Fin.castSucc_inj.mp h)
                      have hvz' : v.castSucc ≠ z' := fun h => hvz (Fin.castSucc_inj.mp h)
                      have hvm : v.castSucc ≠ m := Fin.castSucc_ne_last v
                      have hd0 : decide (v ∈ ({x, y, z} : Finset (Fin n))) = false := by
                        simp [hvx, hvy, hvz]
                      have hd1 : decide (v.castSucc ∈ f₁) = false := by
                        simp [f₁, hvx', hvm, hvz']
                      have hd2 : decide (v.castSucc ∈ f₂) = false := by
                        simp [f₂, hvm, hvy', hvz']
                      simp only [List.flatMap_cons, emit, if_pos hxy_f, hf₁_eq, hf₂_eq,
                        List.cons_append, List.nil_append, List.filter_cons, hd1, hd2, hd0,
                        Bool.false_eq_true, ↓reduceIte, ih htl_split]
                    · have hd_cast : decide (v.castSucc ∈ f.image Fin.castSucc) = decide (v ∈ f) :=
                        decide_eq_decide.mpr (Fin.castSucc_injective n).mem_finset_image
                      have hEf : emit f = [f.image Fin.castSucc] := if_neg hxy_f
                      simp only [List.flatMap_cons, hEf, List.cons_append,
                        List.nil_append, List.filter_cons, hd_cast]
                      by_cases hvf : v ∈ f
                      · have hSdiff : f.image Fin.castSucc \ {v.castSucc} =
                            (f \ {v}).image Fin.castSucc := by
                          have hSing : ({v.castSucc} : Finset (Fin (n + 1))) =
                              ({v} : Finset (Fin n)).image Fin.castSucc := by simp
                          rw [hSing, ← Finset.image_sdiff f {v} (Fin.castSucc_injective n)]
                        have hb : decide (v ∈ f) = true := decide_eq_true hvf
                        simp only [hb, ↓reduceIte, List.map_cons, hSdiff, ih htl_split]
                      · have hb : decide (v ∈ f) = false := decide_eq_false hvf
                        simp only [hb, Bool.false_eq_true, ↓reduceIte, ih htl_split]
                dsimp only [lkEdges']
                rw [hTris'_def]
                exact hAux tris (fun f hf hxy_f => hf₀_eq ▸ (hSplitIff f hf).mp hxy_f)
              have hRel := h1DRelabel v Fin.castSucc hv_verts (Fin.castSucc_injective n)
              have hVV : lkVerts' = Finset.univ.filter (fun u' =>
                  ∃ s' ∈ (((tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
                    (fun s => s.image Fin.castSucc)), u' ∈ s') := by
                dsimp only [lkVerts']; rw [hLkV]
              rw [hLkV, hVV]
              exact hRel

    exact ⟨⟨hTris'_ne, hTris'_nd, hTris'_card3, hTris'_mult12, hTris'_links, hTris'_conn,
      hTris'_bdry_ne, hTris'_bdry_walk, hTris'_chi⟩, hBdryIff⟩

