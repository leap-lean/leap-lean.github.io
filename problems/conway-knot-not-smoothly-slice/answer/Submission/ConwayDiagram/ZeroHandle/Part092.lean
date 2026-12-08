import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tp_dual_bicollar_cut_man3 : ∀ (n_amb : ℕ)
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
      (σ'_side : Fin K'.n → ℤ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (vMap : Fin N₂ → Fin K'.n)
      (K_sd : ZHCombMan3)
      (ι_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
      (sOf : Fin K_sd.n → Finset (Fin K'.n)),
      IsClosedOriSurf2 N₂ tris₂ →
      (tris₂.map dTriFinset).Nodup →
      IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
      IsFC1TPSdRelSpec K' (Finset.univ.image vMap) K_sd ι_sd sOf →
      ∃ (M₁ : ZHCombMan3)
        (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
        (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
        (r_cut : {q : Fin K_sd.n // ∃ τ_sd ∈ K_sd.tets,
          (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ Finset.univ.image vMap)) ∧
          q ∈ zhTetFinset τ_sd} ≃ Fin M₁.n),
        IsFC1TPCutGeomSpec K' ι_K' σ'_side vMap M₁ ι₁ T_minus T_plus B_in₁ ∧
        (∀ x, ι₁ (Pi.single (r_cut x) 1) = ι_K' (ι_sd (Pi.single x.1 1))) ∧
        (∀ f : Finset (Fin K'.n), K'.isBdryFace f →
          ∃ F₁ : Finset (Fin M₁.n),
            M₁.isBdryFace F₁ ∧
            zhSimplexCarrier M₁.n F₁ ⊆ B_in₁ ∧
            (∀ v ∈ f, ∃ q_v, sOf q_v.1 = {v} ∧ r_cut q_v ∈ F₁) ∧
            F₁.card = 3 ∧
            ι₁ '' zhSimplexCarrier M₁.n F₁ = ι_K' '' zhSimplexCarrier K'.n f) :=
by
  have h_s1 : Fc1tpcDiskToolkitProp := by
    have hSymmRTG : ∀ {α : Type} {R : α → α → Prop},
        (∀ a b, R a b → R b a) →
        ∀ {x y : α}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
      intro α R hSym x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact (Relation.ReflTransGen.single (hSym _ _ hstep)).trans ih

    
    have hIso : ∀ {N₀ N₁ : ℕ} (tris₀ : List (Finset (Fin N₀))) (tris₁ : List (Finset (Fin N₁)))
        (ι : Fin N₀ → Fin N₁),
        IsCombDisk2 N₀ tris₀ →
        Set.InjOn ι (surf2Verts N₀ tris₀ : Set (Fin N₀)) →
        tris₁.Perm (tris₀.map (fun f => f.image ι)) →
        IsCombDisk2 N₁ tris₁ := by
      intro N₀ N₁ tris₀ tris₁ ι hDisk₀ hInj hPerm
      obtain ⟨hNe₀, hNodup₀, hCard3₀, hMult₀, hLink₀, hConn₀, hBdryNe₀, hBdryConn₀, hEuler₀⟩ := hDisk₀
      set V₀ := surf2Verts N₀ tris₀

      have hf_sub_V0 : ∀ f ∈ tris₀, f ⊆ V₀ := by
        intro f hf x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hx⟩

      have hImgEq_iff : ∀ {A B : Finset (Fin N₀)}, A ⊆ V₀ → B ⊆ V₀ →
          (A.image ι = B.image ι ↔ A = B) := by
        intro A B hA hB
        constructor
        · intro hEq
          ext x
          constructor
          · intro hx
            have hm : ι x ∈ B.image ι := hEq ▸ Finset.mem_image_of_mem ι hx
            rcases Finset.mem_image.mp hm with ⟨y, hy, hyx⟩
            exact hInj (hB hy) (hA hx) hyx ▸ hy
          · intro hx
            have hm : ι x ∈ A.image ι := hEq.symm ▸ Finset.mem_image_of_mem ι hx
            rcases Finset.mem_image.mp hm with ⟨y, hy, hyx⟩
            exact hInj (hA hy) (hB hx) hyx ▸ hy
        · intro hEq; rw [hEq]

      have hImgSub_iff : ∀ {A B : Finset (Fin N₀)}, A ⊆ V₀ → B ⊆ V₀ →
          (A.image ι ⊆ B.image ι ↔ A ⊆ B) := by
        intro A B hA hB
        constructor
        · intro hSub x hx
          rcases Finset.mem_image.mp (hSub (Finset.mem_image_of_mem ι hx)) with ⟨y, hy, hyx⟩
          exact hInj (hB hy) (hA hx) hyx ▸ hy
        · exact Finset.image_subset_image

      have hImgMem_iff : ∀ {x : Fin N₀} {B : Finset (Fin N₀)}, x ∈ V₀ → B ⊆ V₀ →
          (ι x ∈ B.image ι ↔ x ∈ B) := by
        intro x B hx hB
        simpa using hImgSub_iff (Finset.singleton_subset_iff.mpr hx) hB

      have hImgSdiffSing : ∀ {f : Finset (Fin N₀)} {v : Fin N₀}, f ⊆ V₀ → v ∈ V₀ →
          (f \ {v}).image ι = f.image ι \ {ι v} := by
        intro f v hf hv
        ext y
        simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨x, ⟨hxf, hxv⟩, rfl⟩
          exact ⟨⟨x, hxf, rfl⟩, fun hEq => hxv (hInj (hf hxf) hv hEq)⟩
        · rintro ⟨⟨x, hxf, rfl⟩, hne⟩
          exact ⟨x, ⟨hxf, fun hEq => hne (congrArg ι hEq)⟩, rfl⟩

      have hNe₁ : tris₁ ≠ [] := by
        intro hNil
        have hlen := hPerm.length_eq
        simp [hNil] at hlen
        exact hNe₀ (List.eq_nil_of_length_eq_zero hlen.symm)

      have hMapNodup : (tris₀.map (fun f => f.image ι)).Nodup :=
        hNodup₀.map_on (fun f₁ hf₁ f₂ hf₂ hEq =>
          (hImgEq_iff (hf_sub_V0 f₁ hf₁) (hf_sub_V0 f₂ hf₂)).mp hEq)

      have hNodup₁ : tris₁.Nodup := hPerm.nodup_iff.mpr hMapNodup

      have hCard3₁ : ∀ f' ∈ tris₁, f'.card = 3 := by
        intro f' hf'
        rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
        rw [Finset.card_image_of_injOn (hInj.mono (hf_sub_V0 f hf))]
        exact hCard3₀ f hf

      have hVertsEq : surf2Verts N₁ tris₁ = V₀.image ι := by
        ext y
        simp only [surf2Verts, V₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨f', hf', hy⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact ⟨x, ⟨f, hf, hx⟩, rfl⟩
        · rintro ⟨x, ⟨f, hf, hx⟩, rfl⟩
          exact ⟨f.image ι, hPerm.mem_iff.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩),
            Finset.mem_image_of_mem ι hx⟩

      have hSubCountEq : ∀ {e₀ : Finset (Fin N₀)}, e₀ ⊆ V₀ →
          (tris₁.filter (fun f' => decide (e₀.image ι ⊆ f'))).length =
          (tris₀.filter (fun f => decide (e₀ ⊆ f))).length := by
        intro e₀ he₀
        rw [(hPerm.filter _).length_eq, List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun f hf => ?_
        simp [hImgSub_iff he₀ (hf_sub_V0 f hf)]

      have hEdgesSub : ∀ e₀ ∈ surf2Edges N₀ tris₀, e₀ ⊆ V₀ := by
        intro e₀ he₀
        rcases (Finset.mem_filter.mp he₀).2.2 with ⟨f, hf, hsub⟩
        exact hsub.trans (hf_sub_V0 f hf)

      have hEdgesEq : surf2Edges N₁ tris₁ = (surf2Edges N₀ tris₀).image (fun e => e.image ι) := by
        ext e'
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hc2, f', hf', hsub'⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
          let e₀ : Finset (Fin N₀) := f.filter (fun x => ι x ∈ e')
          have he₀_sub_f : e₀ ⊆ f := Finset.filter_subset _ _
          have he₀_img : e₀.image ι = e' := by
            ext y
            simp only [e₀, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨x, ⟨_, hy⟩, rfl⟩; exact hy
            · intro hy
              rcases Finset.mem_image.mp (hsub' hy) with ⟨x, hx, rfl⟩
              exact ⟨x, ⟨hx, hy⟩, rfl⟩
          have he₀_card : e₀.card = 2 := by
            have h := Finset.card_image_of_injOn
              (f := ι) (hInj.mono (he₀_sub_f.trans (hf_sub_V0 f hf)))
            rw [he₀_img, hc2] at h
            exact h.symm
          exact ⟨e₀, ⟨he₀_card, f, hf, he₀_sub_f⟩, he₀_img⟩
        · rintro ⟨e₀, ⟨hc2, f, hf, hsub⟩, rfl⟩
          refine ⟨?_, f.image ι, hPerm.mem_iff.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩),
            Finset.image_subset_image hsub⟩
          rw [Finset.card_image_of_injOn (hInj.mono (hsub.trans (hf_sub_V0 f hf))), hc2]

      have hBdryEdgesEq : surf2BdryEdges N₁ tris₁ =
          (surf2BdryEdges N₀ tris₀).image (fun e => e.image ι) := by
        ext e'
        simp only [surf2BdryEdges, Finset.mem_filter, hEdgesEq, Finset.mem_image]
        constructor
        · rintro ⟨⟨e₀, he₀, rfl⟩, hlen1⟩
          rw [hSubCountEq (hEdgesSub e₀ he₀)] at hlen1
          exact ⟨e₀, ⟨he₀, hlen1⟩, rfl⟩
        · rintro ⟨e₀, ⟨he₀, hlen1⟩, rfl⟩
          refine ⟨⟨e₀, he₀, rfl⟩, ?_⟩
          rw [hSubCountEq (hEdgesSub e₀ he₀)]
          exact hlen1

      have hMult₁ : ∀ e' ∈ surf2Edges N₁ tris₁,
          (tris₁.filter (fun f => decide (e' ⊆ f))).length = 1 ∨
          (tris₁.filter (fun f => decide (e' ⊆ f))).length = 2 := by
        intro e' he'
        rw [hEdgesEq] at he'
        rcases Finset.mem_image.mp he' with ⟨e₀, he₀, rfl⟩
        rw [hSubCountEq (hEdgesSub e₀ he₀)]
        exact hMult₀ e₀ he₀

      have hPushRTGList : ∀ {c₀ : List (Finset (Fin N₀))} {c₁ : List (Finset (Fin N₁))},
          (∀ s ∈ c₀, s.image ι ∈ c₁) →
          ∀ {u w : Fin N₀},
            Relation.ReflTransGen (fun a b => ∃ c ∈ c₀, a ∈ c ∧ b ∈ c) u w →
            Relation.ReflTransGen (fun a b => ∃ c ∈ c₁, a ∈ c ∧ b ∈ c) (ι u) (ι w) := by
        intro c₀ c₁ hc u w hrtg
        induction hrtg with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, ha, hb⟩
          exact ih.tail ⟨s.image ι, hc s hs,
            Finset.mem_image_of_mem ι ha, Finset.mem_image_of_mem ι hb⟩

      have hLink₁ : ∀ v' ∈ surf2Verts N₁ tris₁,
          let lkEdges₁ := (tris₁.filter (fun f => decide (v' ∈ f))).map (fun f => f \ {v'})
          let lkVerts₁ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₁, u ∈ s)
          IsSimpleGraphConn lkVerts₁ lkEdges₁ ∧
          ((∃ e ∈ surf2BdryEdges N₁ tris₁, v' ∈ e) →
            (lkVerts₁.filter (fun u => (lkEdges₁.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts₁,
              (lkEdges₁.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges₁.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N₁ tris₁, v' ∈ e) →
            ∀ u ∈ lkVerts₁, (lkEdges₁.filter (fun s => decide (u ∈ s))).length = 2) := by
        intro v' hv'
        rw [hVertsEq] at hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        set lkEdges₀ := (tris₀.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        set lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
        set lkEdges₁ := (tris₁.filter (fun f => decide (ι v ∈ f))).map (fun f => f \ {ι v})
        set lkVerts₁ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₁, u ∈ s)
        obtain ⟨hlkConn₀, hlkBdry₀, hlkInt₀⟩ := hLink₀ v hv
        have hlkSubV0 : ∀ s ∈ lkEdges₀, s ⊆ V₀ := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
          exact Finset.sdiff_subset.trans (hf_sub_V0 f (List.mem_filter.mp hf_filt).1)
        have hlkVertsSubV0 : lkVerts₀ ⊆ V₀ := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
          exact hlkSubV0 s hs hus
        have hlkPerm : lkEdges₁.Perm (lkEdges₀.map (fun s => s.image ι)) := by
          have hp1 : lkEdges₁.Perm
              (((tris₀.map (fun f => f.image ι)).filter (fun f' => decide (ι v ∈ f'))).map
                (fun f' => f' \ {ι v})) :=
            (hPerm.filter _).map _
          have hEqList : ((tris₀.map (fun f => f.image ι)).filter (fun f' => decide (ι v ∈ f'))).map
              (fun f' => f' \ {ι v}) = lkEdges₀.map (fun s => s.image ι) := by
            rw [List.filter_map, List.map_map]
            dsimp only [lkEdges₀]
            rw [List.map_map]
            have hfEq : tris₀.filter ((fun f' => decide (ι v ∈ f')) ∘ fun f => f.image ι) =
                tris₀.filter (fun f => decide (v ∈ f)) := by
              refine List.filter_congr fun f hf => ?_
              simp [hImgMem_iff hv (hf_sub_V0 f hf)]
            rw [hfEq]
            refine List.map_congr_left fun f hf_filt => ?_
            have hf := (List.mem_filter.mp hf_filt).1
            simpa using (hImgSdiffSing (hf_sub_V0 f hf) hv).symm
          exact hEqList ▸ hp1
        have hlkVertsEq : lkVerts₁ = lkVerts₀.image ι := by
          ext y
          simp only [lkVerts₁, lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨s', hs', hy⟩
            rcases List.mem_map.mp (hlkPerm.mem_iff.mp hs') with ⟨s, hs, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
            exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
          · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
            exact ⟨s.image ι, hlkPerm.mem_iff.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩),
              Finset.mem_image_of_mem ι hu⟩
        have hlkDegEq : ∀ u ∈ lkVerts₀,
            (lkEdges₁.filter (fun s' => decide (ι u ∈ s'))).length =
            (lkEdges₀.filter (fun s => decide (u ∈ s))).length := by
          intro u hu
          rw [(hlkPerm.filter _).length_eq, List.filter_map, List.length_map]
          congr 1
          refine List.filter_congr fun s hs => ?_
          simp [hImgMem_iff (hlkVertsSubV0 hu) (hlkSubV0 s hs)]
        have hBdryVertIff : (∃ e' ∈ surf2BdryEdges N₁ tris₁, ι v ∈ e') ↔
            (∃ e₀ ∈ surf2BdryEdges N₀ tris₀, v ∈ e₀) := by
          simp only [hBdryEdgesEq, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨e₀, he₀, rfl⟩, hmem⟩
            have he₀_sub : e₀ ⊆ V₀ := hEdgesSub e₀ (Finset.mem_filter.mp he₀).1
            exact ⟨e₀, he₀, (hImgMem_iff hv he₀_sub).mp hmem⟩
          · rintro ⟨e₀, he₀, hmem⟩
            exact ⟨e₀.image ι, ⟨e₀, he₀, rfl⟩, Finset.mem_image_of_mem ι hmem⟩
        change IsSimpleGraphConn lkVerts₁ lkEdges₁ ∧
          ((∃ e ∈ surf2BdryEdges N₁ tris₁, ι v ∈ e) →
            (lkVerts₁.filter (fun u => (lkEdges₁.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts₁,
              (lkEdges₁.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges₁.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N₁ tris₁, ι v ∈ e) →
            ∀ u ∈ lkVerts₁, (lkEdges₁.filter (fun s => decide (u ∈ s))).length = 2)
        refine ⟨?_, ?_, ?_⟩
        · rw [IsSimpleGraphConn, hlkVertsEq]
          refine ⟨hlkConn₀.1.image ι, ?_⟩
          intro u' hu' w' hw'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
          exact hPushRTGList
            (fun s hs => hlkPerm.mem_iff.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩))
            (hlkConn₀.2 u hu w hw)
        · intro hB₁
          obtain ⟨hc2, hall⟩ := hlkBdry₀ (hBdryVertIff.mp hB₁)
          refine ⟨?_, ?_⟩
          · have hFiltEq : lkVerts₁.filter
                (fun u' => (lkEdges₁.filter (fun s => decide (u' ∈ s))).length = 1) =
              (lkVerts₀.filter
                (fun u => (lkEdges₀.filter (fun s => decide (u ∈ s))).length = 1)).image ι := by
              ext y
              simp only [hlkVertsEq, Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨u, hu, rfl⟩, h1⟩
                rw [hlkDegEq u hu] at h1
                exact ⟨u, ⟨hu, h1⟩, rfl⟩
              · rintro ⟨u, ⟨hu, h1⟩, rfl⟩
                refine ⟨⟨u, hu, rfl⟩, ?_⟩
                rw [hlkDegEq u hu]; exact h1
            rw [hFiltEq, Finset.card_image_of_injOn
              (hInj.mono ((Finset.filter_subset _ _).trans hlkVertsSubV0))]
            exact hc2
          · intro u' hu'
            rw [hlkVertsEq] at hu'
            rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
            rw [hlkDegEq u hu]
            exact hall u hu
        · intro hNB₁ u' hu'
          rw [hlkVertsEq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hlkDegEq u hu]
          exact hlkInt₀ (mt hBdryVertIff.mpr hNB₁) u hu

      have hConn₁ : IsSimpleGraphConn (surf2Verts N₁ tris₁) tris₁ := by
        rw [hVertsEq]
        refine ⟨hConn₀.1.image ι, ?_⟩
        intro u' hu' w' hw'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
        exact hPushRTGList
          (fun f hf => hPerm.mem_iff.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩))
          (hConn₀.2 u hu w hw)

      have hBdryNe₁ : (surf2BdryEdges N₁ tris₁).Nonempty := by
        rw [hBdryEdgesEq]
        exact hBdryNe₀.image _

      have hBdryConn₁ : ∀ u' : Fin N₁, (∃ e ∈ surf2BdryEdges N₁ tris₁, u' ∈ e) →
          ∀ v' : Fin N₁, (∃ e ∈ surf2BdryEdges N₁ tris₁, v' ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N₁ tris₁, a ∈ e ∧ b ∈ e) u' v' := by
        intro u' ⟨e₁, he₁, hu₁⟩ v' ⟨e₂, he₂, hv₂⟩
        rw [hBdryEdgesEq] at he₁ he₂
        rcases Finset.mem_image.mp he₁ with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨s₂, hs₂, rfl⟩
        rcases Finset.mem_image.mp hu₁ with ⟨u, hu_s₁, rfl⟩
        rcases Finset.mem_image.mp hv₂ with ⟨v, hv_s₂, rfl⟩
        have hrtg₀ := hBdryConn₀ u ⟨s₁, hs₁, hu_s₁⟩ v ⟨s₂, hs₂, hv_s₂⟩
        clear hu₁ hv₂ hs₁ hs₂ hu_s₁ hv_s₂
        induction hrtg₀ with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, ha, hb⟩
          exact ih.tail ⟨s.image ι, hBdryEdgesEq ▸ Finset.mem_image_of_mem _ hs,
            Finset.mem_image_of_mem ι ha, Finset.mem_image_of_mem ι hb⟩

      have hEuler₁ : ((surf2Verts N₁ tris₁).card : ℤ) - ((surf2Edges N₁ tris₁).card : ℤ) +
          (tris₁.length : ℤ) = 1 := by
        have hV_card : (surf2Verts N₁ tris₁).card = V₀.card := by
          rw [hVertsEq, Finset.card_image_of_injOn hInj]
        have hE_card : (surf2Edges N₁ tris₁).card = (surf2Edges N₀ tris₀).card := by
          rw [hEdgesEq, Finset.card_image_of_injOn]
          intro s₁ hs₁ s₂ hs₂ hEq
          exact (hImgEq_iff (hEdgesSub s₁ hs₁) (hEdgesSub s₂ hs₂)).mp hEq
        have hT_len : tris₁.length = tris₀.length := by
          rw [hPerm.length_eq, List.length_map]
        rw [hV_card, hE_card, hT_len]
        exact hEuler₀

      exact ⟨hNe₁, hNodup₁, hCard3₁, hMult₁, hLink₁, hConn₁, hBdryNe₁, hBdryConn₁, hEuler₁⟩

    
    have hFinRangeNodup : ∀ n : ℕ, (List.finRange n).Nodup := List.nodup_finRange

    have hPairConnSound : ∀ {N : ℕ} (V : List (Fin N)) (E : List (Fin N × Fin N)),
        fc1tpcIsPairConn V E = true →
        V.toFinset.Nonempty ∧
        ∀ u ∈ V, ∀ w ∈ V,
          Relation.ReflTransGen
            (fun a b => ∃ e ∈ E, (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)) u w := by
      intro N V E hConn
      cases V with
      | nil => simp [fc1tpcIsPairConn] at hConn
      | cons v₀ tl =>
        dsimp only [fc1tpcIsPairConn] at hConn
        set R : Fin N → Fin N → Prop :=
          fun a b => ∃ e ∈ E, (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)
        have hStep : ∀ vis : List (Fin N),
            (∀ x ∈ vis, Relation.ReflTransGen R v₀ x) →
            (∀ x ∈ fc1tpcReachStep (v₀ :: tl) E vis, Relation.ReflTransGen R v₀ x) := by
          intro vis hvis w hw
          have hw_or := (List.mem_filter.mp hw).2
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hw_or
          rcases hw_or with ⟨x, hx, rfl⟩ | ⟨e, he, (⟨⟨x, hx, rfl⟩, rfl⟩ | ⟨⟨x, hx, rfl⟩, rfl⟩)⟩
          · exact hvis x hx
          · exact (hvis e.1 hx).tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
          · exact (hvis e.2 hx).tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
        have hIter : ∀ (m : ℕ) (vis : List (Fin N)),
            (∀ x ∈ vis, Relation.ReflTransGen R v₀ x) →
            (∀ x ∈ fc1tpcReachIter (v₀ :: tl) E m vis, Relation.ReflTransGen R v₀ x) := by
          intro m
          induction m with
          | zero => intro vis hvis; exact hvis
          | succ m ih => intro vis hvis; exact ih _ (hStep vis hvis)
        have hBase : ∀ x ∈ ([v₀] : List (Fin N)), Relation.ReflTransGen R v₀ x := by
          intro x hx
          rw [List.mem_singleton.mp hx]
        have hAllVis := List.all_eq_true.mp hConn
        have hReachFrom0 : ∀ u ∈ v₀ :: tl, Relation.ReflTransGen R v₀ u := by
          intro u hu
          have hmem := hAllVis u hu
          simp only [List.any_eq_true, beq_iff_eq] at hmem
          rcases hmem with ⟨x, hx, rfl⟩
          exact hIter ((v₀ :: tl).length) [v₀] hBase x hx
        refine ⟨⟨v₀, List.mem_toFinset.mpr (by simp)⟩, ?_⟩
        intro u hu w hw
        have hu0 : Relation.ReflTransGen R u v₀ :=
          @hSymmRTG (Fin N) R
            (fun a b ⟨e, he, hor⟩ =>
              ⟨e, he, hor.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩)
            v₀ u (hReachFrom0 u hu)
        exact hu0.trans (hReachFrom0 w hw)

    have hCheckSound : ∀ (N : ℕ) (rawTris : List (Fin N × Fin N × Fin N)),
        fc1tpcCheckModelDisk N rawTris = true →
        IsCombDisk2 N (rawTris.map (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin N)))) := by
      intro N rawTris hCheck
      set tris := rawTris.map (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin N)))
      set V := fc1tpcRawVerts N rawTris
      set E := fc1tpcRawEdges N rawTris
      set E_bdry := E.filter (fun e =>
        decide ((rawTris.filter (fun t => fc1tpcTriHasPair t e)).length = 1))
      set V_bdry := (List.finRange N).filter (fun v =>
        E_bdry.any (fun e => v == e.1 || v == e.2))
      dsimp only [fc1tpcCheckModelDisk] at hCheck
      simp only [Bool.and_eq_true] at hCheck
      rcases hCheck with ⟨⟨⟨⟨⟨⟨⟨⟨hNonEmptyB, hNoDup3B⟩, hDistB⟩, hMultB⟩, hLinkB⟩,
        hConnVB⟩, hBdryNeB⟩, hBdryConnB⟩, hEulerB⟩

      have hTriHasVertIff : ∀ (t : Fin N × Fin N × Fin N) (v : Fin N),
          fc1tpcTriHasVert t v = true ↔ v ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin N)) := by
        intro t v
        simp [fc1tpcTriHasVert, Bool.or_eq_true, beq_iff_eq, or_assoc]

      have hTriHasPairIff : ∀ (t : Fin N × Fin N × Fin N) (e : Fin N × Fin N),
          fc1tpcTriHasPair t e = true ↔
          ({e.1, e.2} : Finset (Fin N)) ⊆ ({t.1, t.2.1, t.2.2} : Finset (Fin N)) := by
        intro t e
        simp only [fc1tpcTriHasPair, Bool.and_eq_true, hTriHasVertIff]
        constructor
        · rintro ⟨h1, h2⟩ x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact h1
          · rw [Finset.mem_singleton.mp hx2]; exact h2
        · intro hsub
          exact ⟨hsub (by simp), hsub (by simp)⟩

      have hNe : tris ≠ [] := by
        intro hNil
        have hRawNil : rawTris = [] := List.map_eq_nil_iff.mp hNil
        simp [hRawNil] at hNonEmptyB

      have hSameSet3Iff : ∀ t₁ t₂ : Fin N × Fin N × Fin N,
          fc1tpcSameSet3 t₁ t₂ = true ↔
          ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin N)) = {t₂.1, t₂.2.1, t₂.2.2} := by
        intro t₁ t₂
        simp only [fc1tpcSameSet3, Bool.and_eq_true, hTriHasVertIff]
        constructor
        · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, g1⟩, g2⟩, g3⟩
          apply Finset.Subset.antisymm
          · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
          · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
        · intro hEq
          refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
          · rw [← hEq]; simp
          · rw [← hEq]; simp
          · rw [← hEq]; simp
          · rw [hEq]; simp
          · rw [hEq]; simp
          · rw [hEq]; simp

      have hNodup : tris.Nodup := by
        have hAux : ∀ L : List (Fin N × Fin N × Fin N),
            fc1tpcNoDupSets3 L = true →
            (L.map (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin N)))).Nodup := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hnd
            simp only [fc1tpcNoDupSets3, Bool.and_eq_true, Bool.not_eq_true',
              List.any_eq_false] at hnd
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hnd.2⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨t', ht', hEq⟩
            have hFalse := hnd.1 t' ht'
            have hTrue := (hSameSet3Iff hd t').mpr hEq.symm
            exact hFalse hTrue
        exact hAux rawTris hNoDup3B

      have hDist : ∀ t ∈ rawTris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
        intro t ht
        exact of_decide_eq_true (List.all_eq_true.mp hDistB t ht)

      have hCard3 : ∀ f ∈ tris, f.card = 3 := by
        intro f hf
        rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
        obtain ⟨h12, h23, h13⟩ := hDist t ht
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [h12, h13]

      have hVNodup : V.Nodup := (hFinRangeNodup N).filter _

      have hVToFinset : V.toFinset = surf2Verts N tris := by
        ext v
        simp only [V, fc1tpcRawVerts, List.mem_toFinset, List.mem_filter, List.mem_finRange,
          true_and, List.any_eq_true, hTriHasVertIff, surf2Verts, Finset.mem_filter,
          Finset.mem_univ, tris, List.mem_map]
        constructor
        · rintro ⟨t, ht, hv⟩; exact ⟨{t.1, t.2.1, t.2.2}, ⟨t, ht, rfl⟩, hv⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, hv⟩; exact ⟨t, ht, hv⟩

      have hAllPairsMem : ∀ e : Fin N × Fin N, e ∈ fc1tpcAllPairsLt N ↔ e.1 < e.2 := by
        intro e
        simp only [fc1tpcAllPairsLt, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨a, b, hab, hEq⟩
          cases hEq; exact hab
        · intro hlt
          exact ⟨e.1, e.2, hlt, Prod.eta e⟩

      have hAllPairsNodup : (fc1tpcAllPairsLt N).Nodup := by
        dsimp only [fc1tpcAllPairsLt]
        rw [List.nodup_flatMap]
        refine ⟨fun a _ => ?_, ?_⟩
        · exact ((hFinRangeNodup N).filter _).map (fun b₁ b₂ hEq => congrArg Prod.snd hEq)
        · refine (hFinRangeNodup N).pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
          intro e he₁ he₂
          rcases List.mem_map.mp he₁ with ⟨b₁, _, rfl⟩
          rcases List.mem_map.mp he₂ with ⟨b₂, _, hEq⟩
          exact hne (congrArg Prod.fst hEq).symm

      have hENodup : E.Nodup := hAllPairsNodup.filter _

      have hPairSetInjLt : ∀ e₁ e₂ : Fin N × Fin N, e₁.1 < e₁.2 → e₂.1 < e₂.2 →
          ({e₁.1, e₁.2} : Finset (Fin N)) = {e₂.1, e₂.2} → e₁ = e₂ := by
        intro e₁ e₂ h1 h2 hEq
        have hm1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin N)) := by rw [← hEq]; simp
        have hm2 : e₂.1 ∈ ({e₁.1, e₁.2} : Finset (Fin N)) := by rw [hEq]; simp
        have hm3 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin N)) := by rw [← hEq]; simp
        have hm4 : e₂.2 ∈ ({e₁.1, e₁.2} : Finset (Fin N)) := by rw [hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
        apply Prod.ext
        · rcases hm1 with h | h
          · rw [h]
          · rcases hm2 with g | g
            · rw [g]
            · exfalso; rw [h] at h1; rw [g] at h2; rw [Fin.lt_def] at h1 h2; omega
        · rcases hm3 with h | h
          · rcases hm4 with g | g
            · exfalso; rw [h] at h1; rw [g] at h2; rw [Fin.lt_def] at h1 h2; omega
            · rw [g]
          · rw [h]

      have hEMapNodup : (E.map (fun e => ({e.1, e.2} : Finset (Fin N)))).Nodup :=
        hENodup.map_on fun e₁ he₁ e₂ he₂ hEq =>
          hPairSetInjLt e₁ e₂
            ((hAllPairsMem e₁).mp (List.mem_filter.mp he₁).1)
            ((hAllPairsMem e₂).mp (List.mem_filter.mp he₂).1) hEq

      have hEToFinset : (E.map (fun e => ({e.1, e.2} : Finset (Fin N)))).toFinset =
          surf2Edges N tris := by
        ext s
        simp only [List.mem_toFinset, List.mem_map, E, fc1tpcRawEdges, List.mem_filter,
          hAllPairsMem, List.any_eq_true, hTriHasPairIff, surf2Edges, Finset.mem_filter,
          Finset.mem_univ, true_and, tris]
        constructor
        · rintro ⟨e, ⟨hlt, t, ht, hsub⟩, rfl⟩
          exact ⟨Finset.card_pair (ne_of_lt hlt), {t.1, t.2.1, t.2.2}, ⟨t, ht, rfl⟩, hsub⟩
        · rintro ⟨hc2, _, ⟨t, ht, rfl⟩, hsub⟩
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
          rcases lt_trichotomy x y with hlt | rfl | hgt
          · exact ⟨(x, y), ⟨hlt, t, ht, hsub⟩, rfl⟩
          · exact False.elim (hxy rfl)
          · rw [Finset.pair_comm] at hsub ⊢
            exact ⟨(y, x), ⟨hgt, t, ht, hsub⟩, rfl⟩

      have hPairCountEq : ∀ e : Fin N × Fin N,
          (tris.filter (fun f => decide (({e.1, e.2} : Finset (Fin N)) ⊆ f))).length =
          (rawTris.filter (fun t => fc1tpcTriHasPair t e)).length := by
        intro e
        dsimp only [tris]
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun t _ => ?_
        by_cases h : fc1tpcTriHasPair t e = true
        · simp [h, (hTriHasPairIff t e).mp h]
        · have hnot : ¬ (({e.1, e.2} : Finset (Fin N)) ⊆ {t.1, t.2.1, t.2.2}) :=
            mt (hTriHasPairIff t e).mpr h
          cases hc : fc1tpcTriHasPair t e
          · simp [hnot]
          · exact False.elim (h hc)

      have hMult : ∀ s ∈ surf2Edges N tris,
          (tris.filter (fun f => decide (s ⊆ f))).length = 1 ∨
          (tris.filter (fun f => decide (s ⊆ f))).length = 2 := by
        intro s hs
        rw [← hEToFinset, List.mem_toFinset] at hs
        rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
        rw [hPairCountEq e]
        exact of_decide_eq_true (List.all_eq_true.mp hMultB e he)

      have hEBdryToFinset : (E_bdry.map (fun e => ({e.1, e.2} : Finset (Fin N)))).toFinset =
          surf2BdryEdges N tris := by
        ext s
        simp only [surf2BdryEdges, Finset.mem_filter, ← hEToFinset, List.mem_toFinset,
          List.mem_map, E_bdry, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨e, ⟨he, h1⟩, rfl⟩
          exact ⟨⟨e, he, rfl⟩, by rw [hPairCountEq e]; exact h1⟩
        · rintro ⟨⟨e, he, rfl⟩, h1⟩
          rw [hPairCountEq e] at h1
          exact ⟨e, ⟨he, h1⟩, rfl⟩

      have hVBdryMem : ∀ v : Fin N,
          (∃ s ∈ surf2BdryEdges N tris, v ∈ s) ↔ V_bdry.any (fun x => x == v) = true := by
        intro v
        simp only [← hEBdryToFinset, List.mem_toFinset, List.mem_map, V_bdry,
          List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
          refine ⟨v, ⟨e, he, ?_⟩, rfl⟩
          rcases Finset.mem_insert.mp hv with rfl | hv2
          · left; rfl
          · right; exact Finset.mem_singleton.mp hv2
        · rintro ⟨_, ⟨e, he, (rfl | rfl)⟩, rfl⟩
          · exact ⟨{e.1, e.2}, ⟨e, he, rfl⟩, by simp⟩
          · exact ⟨{e.1, e.2}, ⟨e, he, rfl⟩, by simp⟩

      have hOppSetEq : ∀ (t : Fin N × Fin N × Fin N) (v : Fin N),
          t ∈ rawTris → fc1tpcTriHasVert t v = true →
          ({(fc1tpcOppPair t v).1, (fc1tpcOppPair t v).2} : Finset (Fin N)) =
          ({t.1, t.2.1, t.2.2} : Finset (Fin N)) \ {v} := by
        intro t v ht hv
        obtain ⟨h12, h23, h13⟩ := hDist t ht
        have hv_in := (hTriHasVertIff t v).mp hv
        dsimp only [fc1tpcOppPair]
        by_cases hv1 : v = t.1
        · subst hv1
          simp only [beq_self_eq_true, ↓reduceIte]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨by simp, h12.symm⟩
            · exact ⟨by simp, h13.symm⟩
          · rintro ⟨(rfl | rfl | rfl), hne⟩
            · exact False.elim (hne rfl)
            · left; rfl
            · right; rfl
        · by_cases hv2 : v = t.2.1
          · subst hv2
            have hb1 : (t.2.1 == t.1) = false := beq_eq_false_iff_ne.mpr h12.symm
            simp only [hb1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
            constructor
            · rintro (rfl | rfl)
              · exact ⟨by simp, h12⟩
              · exact ⟨by simp, h23.symm⟩
            · rintro ⟨(rfl | rfl | rfl), hne⟩
              · left; rfl
              · exact False.elim (hne rfl)
              · right; rfl
          · have hv3 : v = t.2.2 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
              rcases hv_in with rfl | rfl | rfl
              · exact False.elim (hv1 rfl)
              · exact False.elim (hv2 rfl)
              · rfl
            subst hv3
            have hb1 : (t.2.2 == t.1) = false := beq_eq_false_iff_ne.mpr h13.symm
            have hb2 : (t.2.2 == t.2.1) = false := beq_eq_false_iff_ne.mpr h23.symm
            simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
            constructor
            · rintro (rfl | rfl)
              · exact ⟨by simp, h13⟩
              · exact ⟨by simp, h23⟩
            · rintro ⟨(rfl | rfl | rfl), hne⟩
              · left; rfl
              · right; rfl
              · exact False.elim (hne rfl)

      have hLink : ∀ v ∈ surf2Verts N tris,
          let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
        intro v hv
        rw [← hVToFinset, List.mem_toFinset] at hv
        have hLv := List.all_eq_true.mp hLinkB v hv
        set lkRaw := (rawTris.filter (fun t => fc1tpcTriHasVert t v)).map (fun t => fc1tpcOppPair t v)
        set lkV := (List.finRange N).filter (fun u => lkRaw.any (fun p => u == p.1 || u == p.2))
        set lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        set lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        simp only [Bool.and_eq_true] at hLv
        obtain ⟨hlkConnB, hlkDegB⟩ := hLv
        have hlkEdgesEq : lkEdges = lkRaw.map (fun p => ({p.1, p.2} : Finset (Fin N))) := by
          dsimp only [lkEdges, lkRaw, tris]
          rw [List.filter_map, List.map_map, List.map_map]
          have hfEq : rawTris.filter ((fun f => decide (v ∈ f)) ∘ fun t => ({t.1, t.2.1, t.2.2} : Finset _)) =
              rawTris.filter (fun t => fc1tpcTriHasVert t v) := by
            refine List.filter_congr fun t _ => ?_
            by_cases h : fc1tpcTriHasVert t v = true
            · simp [h, (hTriHasVertIff t v).mp h]
            · have hn : v ∉ ({t.1, t.2.1, t.2.2} : Finset (Fin N)) := mt (hTriHasVertIff t v).mpr h
              cases hc : fc1tpcTriHasVert t v
              · simp [hn]
              · exact False.elim (h hc)
          rw [hfEq]
          refine List.map_congr_left fun t ht_filt => ?_
          exact (hOppSetEq t v (List.mem_filter.mp ht_filt).1 (List.mem_filter.mp ht_filt).2).symm
        have hlkVToFinset : lkV.toFinset = lkVerts := by
          ext u
          simp only [lkV, lkVerts, List.mem_toFinset, List.mem_filter, List.mem_finRange,
            true_and, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, Finset.mem_filter,
            Finset.mem_univ, hlkEdgesEq, List.mem_map]
          constructor
          · rintro ⟨p, hp, (rfl | rfl)⟩
            · exact ⟨{p.1, p.2}, ⟨p, hp, rfl⟩, by simp⟩
            · exact ⟨{p.1, p.2}, ⟨p, hp, rfl⟩, by simp⟩
          · rintro ⟨_, ⟨p, hp, rfl⟩, hu⟩
            rcases Finset.mem_insert.mp hu with rfl | hu2
            · exact ⟨p, hp, Or.inl rfl⟩
            · exact ⟨p, hp, Or.inr (Finset.mem_singleton.mp hu2)⟩
        have hlkDegEq : ∀ u : Fin N,
            (lkEdges.filter (fun s => decide (u ∈ s))).length =
            (lkRaw.filter (fun p => u == p.1 || u == p.2)).length := by
          intro u
          rw [hlkEdgesEq, List.filter_map, List.length_map]
          congr 1
          refine List.filter_congr fun p _ => ?_
          by_cases h : (u == p.1 || u == p.2) = true
          · have hm : u ∈ ({p.1, p.2} : Finset (Fin N)) := by
              simp only [Bool.or_eq_true, beq_iff_eq] at h
              rcases h with rfl | rfl <;> simp
            simp [h, hm]
          · have hn : u ∉ ({p.1, p.2} : Finset (Fin N)) := by
              intro hm; apply h
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              simp only [Bool.or_eq_true, beq_iff_eq]
              exact hm
            cases hc : (u == p.1 || u == p.2)
            · simp [hn]
            · exact False.elim (h hc)
        obtain ⟨hlkNe, hlkRTG⟩ := hPairConnSound lkV lkRaw hlkConnB
        change IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)
        refine ⟨⟨hlkVToFinset ▸ hlkNe, ?_⟩, ?_, ?_⟩
        · intro u hu w hw
          rw [← hlkVToFinset, List.mem_toFinset] at hu hw
          have hrtg := hlkRTG u hu w hw
          clear hu hw
          induction hrtg with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨p, hp, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
            · exact ih.tail ⟨{p.1, p.2}, hlkEdgesEq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩, by simp, by simp⟩
            · exact ih.tail ⟨{p.1, p.2}, hlkEdgesEq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩, by simp, by simp⟩
        · intro hBdryV
          have hIfTrue : V_bdry.any (fun x => x == v) = true := (hVBdryMem v).mp hBdryV
          rw [if_pos hIfTrue] at hlkDegB
          simp only [Bool.and_eq_true] at hlkDegB
          obtain ⟨hCard2B, hAll12B⟩ := hlkDegB
          refine ⟨?_, ?_⟩
          · have hlkVNodup : lkV.Nodup := (hFinRangeNodup N).filter _
            let lkV1 := lkV.filter (fun u =>
              decide ((lkRaw.filter (fun p => u == p.1 || u == p.2)).length = 1))
            have hlkV1Nodup : lkV1.Nodup := hlkVNodup.filter _
            have hSetEq : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
                lkV1.toFinset := by
              ext u
              simp only [Finset.mem_filter, ← hlkVToFinset, List.mem_toFinset, lkV1,
                List.mem_filter, decide_eq_true_eq, hlkDegEq u]
            rw [hSetEq, List.toFinset_card_of_nodup hlkV1Nodup]
            exact of_decide_eq_true hCard2B
          · intro u hu
            rw [← hlkVToFinset, List.mem_toFinset] at hu
            rw [hlkDegEq u]
            exact of_decide_eq_true (List.all_eq_true.mp hAll12B u hu)
        · intro hNotBdryV u hu
          have hIfFalse : ¬ (V_bdry.any (fun x => x == v) = true) := mt (hVBdryMem v).mpr hNotBdryV
          rw [if_neg hIfFalse] at hlkDegB
          rw [← hlkVToFinset, List.mem_toFinset] at hu
          rw [hlkDegEq u]
          exact of_decide_eq_true (List.all_eq_true.mp hlkDegB u hu)

      obtain ⟨hVNe, hVRTG⟩ := hPairConnSound V E hConnVB
      have hConn : IsSimpleGraphConn (surf2Verts N tris) tris := by
        refine ⟨hVToFinset ▸ hVNe, ?_⟩
        intro u hu w hw
        rw [← hVToFinset, List.mem_toFinset] at hu hw
        have hrtg := hVRTG u hu w hw
        clear hu hw
        induction hrtg with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨e, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
          · have hs : ({e.1, e.2} : Finset (Fin N)) ∈ surf2Edges N tris := by
              rw [← hEToFinset]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
            rcases (Finset.mem_filter.mp hs).2.2 with ⟨f, hf, hsub⟩
            exact ih.tail ⟨f, hf, hsub (by simp), hsub (by simp)⟩
          · have hs : ({e.1, e.2} : Finset (Fin N)) ∈ surf2Edges N tris := by
              rw [← hEToFinset]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
            rcases (Finset.mem_filter.mp hs).2.2 with ⟨f, hf, hsub⟩
            exact ih.tail ⟨f, hf, hsub (by simp), hsub (by simp)⟩

      have hBdryNe : (surf2BdryEdges N tris).Nonempty := by
        rw [← hEBdryToFinset]
        change (!E_bdry.isEmpty) = true at hBdryNeB
        cases hEb : E_bdry with
        | nil => simp [hEb] at hBdryNeB
        | cons e₀ tl => exact ⟨{e₀.1, e₀.2}, List.mem_toFinset.mpr (by simp)⟩

      obtain ⟨_, hVBdryRTG⟩ := hPairConnSound V_bdry E_bdry hBdryConnB
      have hBdryConn : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
          ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e) u v := by
        intro u hu v hv
        have hu_m : u ∈ V_bdry := by
          have h := (hVBdryMem u).mp hu
          simp only [List.any_eq_true, beq_iff_eq] at h
          rcases h with ⟨x, hx, rfl⟩; exact hx
        have hv_m : v ∈ V_bdry := by
          have h := (hVBdryMem v).mp hv
          simp only [List.any_eq_true, beq_iff_eq] at h
          rcases h with ⟨x, hx, rfl⟩; exact hx
        have hrtg := hVBdryRTG u hu_m v hv_m
        clear hu hv hu_m hv_m
        induction hrtg with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨e, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
          · exact ih.tail ⟨{e.1, e.2}, hEBdryToFinset ▸ List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨e, he, rfl⟩), by simp, by simp⟩
          · exact ih.tail ⟨{e.1, e.2}, hEBdryToFinset ▸ List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨e, he, rfl⟩), by simp, by simp⟩

      have hEuler : ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) +
          (tris.length : ℤ) = 1 := by
        have hVc : (surf2Verts N tris).card = V.length := by
          rw [← hVToFinset, List.toFinset_card_of_nodup hVNodup]
        have hEc : (surf2Edges N tris).card = E.length := by
          rw [← hEToFinset, List.toFinset_card_of_nodup hEMapNodup, List.length_map]
        have hTl : tris.length = rawTris.length := List.length_map _
        rw [hVc, hEc, hTl]
        exact of_decide_eq_true hEulerB

      exact ⟨hNe, hNodup, hCard3, hMult, hLink, hConn, hBdryNe, hBdryConn, hEuler⟩

    have hTetModels : ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) →
        IsCombDisk2 16 ((fc1tpcTetCutRaw k).map (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin 16)))) := by
      intro k hk
      rcases hk with rfl | rfl | rfl <;> exact hCheckSound 16 _ (by decide)

    have hFaceModels : ∀ k : ℕ, (k = 1 ∨ k = 2) →
        IsCombDisk2 10 ((fc1tpcFaceCutRaw k).map (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin 10)))) := by
      intro k hk
      rcases hk with rfl | rfl <;> exact hCheckSound 10 _ (by decide)

    
    have hWheel : ∀ {N : ℕ} (a₀ : Fin N) (G_V : Finset (Fin N)) (G_E tris : List (Finset (Fin N))),
        a₀ ∉ G_V →
        G_V.Nonempty →
        G_E.Nodup →
        (∀ g ∈ G_E, g.card = 2 ∧ g ⊆ G_V) →
        IsSimpleGraphConn G_V G_E →
        (∀ u ∈ G_V, (G_E.filter (fun g => decide (u ∈ g))).length = 2) →
        tris.Perm (G_E.map (fun g => insert a₀ g)) →
        IsCombDisk2 N tris := by
      intro N a₀ G_V G_E tris ha₀ hGV_ne hGE_nodup hGE_prop hConnG hDeg2 hPerm
      set tris₀ := G_E.map (fun g => insert a₀ g)
      suffices hDisk₀ : IsCombDisk2 N tris₀ by
        refine hIso tris₀ tris id hDisk₀ (Set.injOn_id _) ?_
        simpa [Finset.image_id] using hPerm

      have ha0_not_g : ∀ g ∈ G_E, a₀ ∉ g :=
        fun g hg h => ha₀ ((hGE_prop g hg).2 h)

      have hu_ne_a0 : ∀ u ∈ G_V, u ≠ a₀ := fun u hu hEq => ha₀ (hEq ▸ hu)

      have hTwoEdges : ∀ u ∈ G_V, ∃ g₁ g₂ : Finset (Fin N),
          G_E.filter (fun g => decide (u ∈ g)) = [g₁, g₂] ∧ g₁ ≠ g₂ := by
        intro u hu
        have hlen := hDeg2 u hu
        have hnd := hGE_nodup.filter (fun g => decide (u ∈ g))
        rcases hEq : G_E.filter (fun g => decide (u ∈ g)) with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, tl⟩⟩⟩
        · simp [hEq] at hlen
        · simp [hEq] at hlen
        · rw [hEq] at hnd
          exact ⟨g₁, g₂, rfl, (List.nodup_cons.mp hnd).1 ∘ List.mem_singleton.mpr⟩
        · simp [hEq] at hlen

      obtain ⟨u_any, hu_any⟩ := hGV_ne
      obtain ⟨g_any, _, hg_any_eq, _⟩ := hTwoEdges u_any hu_any
      have hg_any_filt : g_any ∈ G_E.filter (fun g => decide (u_any ∈ g)) := by
        rw [hg_any_eq]; simp
      have hg_any_in : g_any ∈ G_E := (List.mem_filter.mp hg_any_filt).1

      have hNe₀ : tris₀ ≠ [] := by
        intro hNil
        have hGENil : G_E = [] := List.map_eq_nil_iff.mp hNil
        rw [hGENil] at hg_any_in
        exact List.not_mem_nil hg_any_in

      have hNodup₀ : tris₀.Nodup :=
        hGE_nodup.map_on fun g₁ hg₁ g₂ hg₂ hEq => by
          have h1 := Finset.erase_insert (ha0_not_g g₁ hg₁)
          have h2 := Finset.erase_insert (ha0_not_g g₂ hg₂)
          rw [← h1, ← h2, hEq]

      have hCard3₀ : ∀ f ∈ tris₀, f.card = 3 := by
        intro f hf
        rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
        rw [Finset.card_insert_of_notMem (ha0_not_g g hg), (hGE_prop g hg).1]

      
      have hGELenEqGV : G_E.length = G_V.card := by
        let E_fin := G_E.toFinset
        have hEfin_card : E_fin.card = G_E.length := List.toFinset_card_of_nodup hGE_nodup
        have hSumU : (∑ u ∈ G_V, ∑ g ∈ E_fin, if u ∈ g then (1 : ℕ) else 0) = G_V.card * 2 := by
          have hEachU : ∀ u ∈ G_V, (∑ g ∈ E_fin, if u ∈ g then (1 : ℕ) else 0) = 2 := by
            intro u hu
            rw [Finset.sum_boole, Nat.cast_id]
            have hSetEq : E_fin.filter (fun g => u ∈ g) =
                (G_E.filter (fun g => decide (u ∈ g))).toFinset := by
              ext g; simp [E_fin]
            rw [hSetEq, List.toFinset_card_of_nodup (hGE_nodup.filter _)]
            exact hDeg2 u hu
          rw [Finset.sum_congr rfl hEachU, Finset.sum_const, smul_eq_mul]
        have hSumG : (∑ g ∈ E_fin, ∑ u ∈ G_V, if u ∈ g then (1 : ℕ) else 0) = G_E.length * 2 := by
          have hEachG : ∀ g ∈ E_fin, (∑ u ∈ G_V, if u ∈ g then (1 : ℕ) else 0) = 2 := by
            intro g hg_fin
            have hg := List.mem_toFinset.mp hg_fin
            rw [Finset.sum_boole, Nat.cast_id]
            have hSetEq : G_V.filter (fun u => u ∈ g) = g := by
              ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hu => (hGE_prop g hg).2 hu
            rw [hSetEq, (hGE_prop g hg).1]
          rw [Finset.sum_congr rfl hEachG, Finset.sum_const, smul_eq_mul, hEfin_card]
        have hComm := Finset.sum_comm (s := G_V) (t := E_fin)
          (f := fun u g => if u ∈ g then (1 : ℕ) else 0)
        omega

      have hVertsEq : surf2Verts N tris₀ = insert a₀ G_V := by
        ext v
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, tris₀,
          List.mem_map, Finset.mem_insert]
        constructor
        · rintro ⟨_, ⟨g, hg, rfl⟩, hv⟩
          rcases Finset.mem_insert.mp hv with rfl | hvg
          · left; rfl
          · right; exact (hGE_prop g hg).2 hvg
        · rintro (hv_eq | hv_GV)
          · rw [hv_eq]; exact ⟨insert a₀ g_any, ⟨g_any, hg_any_in, rfl⟩, by simp⟩
          · obtain ⟨g₁, _, hg₁_eq, _⟩ := hTwoEdges v hv_GV
            have hg₁_filt : g₁ ∈ G_E.filter (fun g => decide (v ∈ g)) := by
              rw [hg₁_eq]; simp
            exact ⟨insert a₀ g₁, ⟨g₁, (List.mem_filter.mp hg₁_filt).1, rfl⟩,
              Finset.mem_insert_of_mem (of_decide_eq_true (List.mem_filter.mp hg₁_filt).2)⟩

      let SpokeSet : Finset (Finset (Fin N)) :=
        G_V.image (fun u => ({a₀, u} : Finset (Fin N)))

      have hEdgesEq : surf2Edges N tris₀ = G_E.toFinset ∪ SpokeSet := by
        ext e
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, tris₀,
          List.mem_map, Finset.mem_union, List.mem_toFinset, SpokeSet, Finset.mem_image]
        constructor
        · rintro ⟨hc2, _, ⟨g, hg, rfl⟩, hsub⟩
          by_cases ha : a₀ ∈ e
          · have hc1 : (e.erase a₀).card = 1 := by
              rw [Finset.card_erase_of_mem ha, hc2]
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
            have hu_in_e : u ∈ e := Finset.mem_of_mem_erase (hu_eq ▸ Finset.mem_singleton_self u)
            have hu_ne : u ≠ a₀ := Finset.ne_of_mem_erase (hu_eq ▸ Finset.mem_singleton_self u)
            have he_eq : e = {a₀, u} := by
              rw [← Finset.insert_erase ha, hu_eq]
            have hu_in_g : u ∈ g := by
              rcases Finset.mem_insert.mp (hsub hu_in_e) with rfl | hug
              · exact False.elim (hu_ne rfl)
              · exact hug
            exact Or.inr ⟨u, (hGE_prop g hg).2 hu_in_g, he_eq.symm⟩
          · have he_sub_g : e ⊆ g := by
              intro x hx
              rcases Finset.mem_insert.mp (hsub hx) with rfl | hxg
              · exact False.elim (ha hx)
              · exact hxg
            have he_eq_g : e = g :=
              Finset.eq_of_subset_of_card_le he_sub_g (by rw [hc2, (hGE_prop g hg).1])
            exact Or.inl (he_eq_g ▸ hg)
        · rintro (hg | ⟨u, hu, rfl⟩)
          · exact ⟨(hGE_prop e hg).1, insert a₀ e, ⟨e, hg, rfl⟩, Finset.subset_insert _ _⟩
          · obtain ⟨g₁, _, hg₁_eq, _⟩ := hTwoEdges u hu
            have hg₁_filt : g₁ ∈ G_E.filter (fun g => decide (u ∈ g)) := by
              rw [hg₁_eq]; simp
            have hg₁_in := (List.mem_filter.mp hg₁_filt).1
            have hu_g₁ := of_decide_eq_true (List.mem_filter.mp hg₁_filt).2
            refine ⟨Finset.card_pair (hu_ne_a0 u hu).symm, insert a₀ g₁, ⟨g₁, hg₁_in, rfl⟩, ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_insert_of_mem hu_g₁

      have hNodupFilterEq1 : ∀ {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) {x : α},
          x ∈ L → (L.filter (fun y => decide (x = y))).length = 1 := by
        intro α _ L hnd x hx
        induction L with
        | nil => exact False.elim (List.not_mem_nil hx)
        | cons hd tl ih =>
          obtain ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
          rcases List.mem_cons.mp hx with rfl | htl
          · simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons,
              Nat.succ_eq_add_one, Nat.add_eq_right, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro y hy hdec
            exact hnot ((of_decide_eq_true hdec) ▸ hy)
          · have hne : x ≠ hd := fun hEq => hnot (hEq ▸ htl)
            simp [hne, ih hnd_tl htl]

      have hCountG : ∀ g ∈ G_E,
          (tris₀.filter (fun f => decide (g ⊆ f))).length = 1 := by
        intro g hg
        dsimp only [tris₀]
        rw [List.filter_map, List.length_map]
        have hfEq : G_E.filter ((fun f => decide (g ⊆ f)) ∘ fun g' => insert a₀ g') =
            G_E.filter (fun g' => decide (g = g')) := by
          refine List.filter_congr fun g' hg' => ?_
          have hiff : g ⊆ insert a₀ g' ↔ g = g' := by
            constructor
            · intro hsub
              have hsub' : g ⊆ g' := by
                intro x hx
                rcases Finset.mem_insert.mp (hsub hx) with rfl | hxg'
                · exact False.elim (ha0_not_g g hg hx)
                · exact hxg'
              exact Finset.eq_of_subset_of_card_le hsub'
                (by rw [(hGE_prop g hg).1, (hGE_prop g' hg').1])
            · rintro rfl; exact Finset.subset_insert _ _
          simp [hiff]
        rw [hfEq]
        exact hNodupFilterEq1 hGE_nodup hg

      have hCountSpoke : ∀ u ∈ G_V,
          (tris₀.filter (fun f => decide (({a₀, u} : Finset (Fin N)) ⊆ f))).length = 2 := by
        intro u hu
        dsimp only [tris₀]
        rw [List.filter_map, List.length_map]
        have hfEq : G_E.filter ((fun f => decide (({a₀, u} : Finset (Fin N)) ⊆ f)) ∘ fun g' => insert a₀ g') =
            G_E.filter (fun g' => decide (u ∈ g')) := by
          refine List.filter_congr fun g' _ => ?_
          have hiff : ({a₀, u} : Finset (Fin N)) ⊆ insert a₀ g' ↔ u ∈ g' := by
            constructor
            · intro hsub
              have hu_ins : u ∈ insert a₀ g' := hsub (by simp)
              rcases Finset.mem_insert.mp hu_ins with hEq | hug'
              · exact False.elim (hu_ne_a0 u hu hEq)
              · exact hug'
            · intro hug' x hx
              rcases Finset.mem_insert.mp hx with rfl | hx2
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_insert_of_mem hug'
          simp [hiff]
        rw [hfEq]
        exact hDeg2 u hu

      have hMult₀ : ∀ e ∈ surf2Edges N tris₀,
          (tris₀.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (tris₀.filter (fun f => decide (e ⊆ f))).length = 2 := by
        intro e he
        rw [hEdgesEq] at he
        rcases Finset.mem_union.mp he with hg_fin | hsp
        · left; exact hCountG e (List.mem_toFinset.mp hg_fin)
        · rcases Finset.mem_image.mp hsp with ⟨u, hu, rfl⟩
          right; exact hCountSpoke u hu

      have hBdryEdgesEq : surf2BdryEdges N tris₀ = G_E.toFinset := by
        ext e
        simp only [surf2BdryEdges, Finset.mem_filter, hEdgesEq, Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro ⟨(hg | hsp), h1⟩
          · exact hg
          · rcases Finset.mem_image.mp hsp with ⟨u, hu, rfl⟩
            rw [hCountSpoke u hu] at h1
            omega
        · intro hg
          exact ⟨Or.inl hg, hCountG e hg⟩

      have hBdryVertIff : ∀ v : Fin N,
          (∃ e ∈ surf2BdryEdges N tris₀, v ∈ e) ↔ v ∈ G_V := by
        intro v
        simp only [hBdryEdgesEq, List.mem_toFinset]
        constructor
        · rintro ⟨g, hg, hvg⟩; exact (hGE_prop g hg).2 hvg
        · intro hv
          obtain ⟨g₁, _, hg₁_eq, _⟩ := hTwoEdges v hv
          have hg₁_filt : g₁ ∈ G_E.filter (fun g => decide (v ∈ g)) := by
            rw [hg₁_eq]; simp
          exact ⟨g₁, (List.mem_filter.mp hg₁_filt).1,
            of_decide_eq_true (List.mem_filter.mp hg₁_filt).2⟩

      have hLink₀ : ∀ v ∈ surf2Verts N tris₀,
          let lkEdges := (tris₀.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N tris₀, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N tris₀, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
        intro v hv
        rw [hVertsEq] at hv
        set lkEdges := (tris₀.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        set lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        change IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N tris₀, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N tris₀, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)
        rcases Finset.mem_insert.mp hv with hv_eq | hv_GV
        · 
          have hlkE_eq : lkEdges = G_E := by
            dsimp only [lkEdges, tris₀]
            rw [hv_eq, List.filter_map, List.map_map]
            have hfAll : G_E.filter ((fun f => decide (a₀ ∈ f)) ∘ fun g => insert a₀ g) = G_E := by
              rw [List.filter_eq_self]
              intro g _; simp
            rw [hfAll]
            have hMapId : ∀ g ∈ G_E, insert a₀ g \ {a₀} = g := by
              intro g hg
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨(hxa | hxg), hne⟩
                · exact False.elim (hne hxa)
                · exact hxg
              · intro hxg
                exact ⟨Or.inr hxg, fun hEq => ha0_not_g g hg (hEq ▸ hxg)⟩
            exact (List.map_congr_left hMapId).trans (by simp)
          have hlkV_eq : lkVerts = G_V := by
            ext u
            simp only [lkVerts, hlkE_eq, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨g, hg, hug⟩ => (hGE_prop g hg).2 hug,
              fun hu => by
                obtain ⟨g₁, _, hg₁_eq, _⟩ := hTwoEdges u hu
                have hf : g₁ ∈ G_E.filter (fun g => decide (u ∈ g)) := by
                  rw [hg₁_eq]; simp
                exact ⟨g₁, (List.mem_filter.mp hf).1, of_decide_eq_true (List.mem_filter.mp hf).2⟩⟩
          refine ⟨by rw [hlkV_eq, hlkE_eq]; exact hConnG, ?_, ?_⟩
          · intro hB; rw [hv_eq] at hB; exact False.elim (ha₀ ((hBdryVertIff a₀).mp hB))
          · intro _ u hu
            rw [hlkV_eq] at hu
            rw [hlkE_eq]
            exact hDeg2 u hu
        · 
          obtain ⟨g₁, g₂, hg_filt_eq, hg12_ne⟩ := hTwoEdges v hv_GV
          have hg₁_filt : g₁ ∈ G_E.filter (fun g => decide (v ∈ g)) := by
            rw [hg_filt_eq]; simp
          have hg₂_filt : g₂ ∈ G_E.filter (fun g => decide (v ∈ g)) := by
            rw [hg_filt_eq]; simp
          have hg₁_in := (List.mem_filter.mp hg₁_filt).1
          have hv_g₁ := of_decide_eq_true (List.mem_filter.mp hg₁_filt).2
          have hg₂_in := (List.mem_filter.mp hg₂_filt).1
          have hv_g₂ := of_decide_eq_true (List.mem_filter.mp hg₂_filt).2
          have hc_er1 : (g₁.erase v).card = 1 := by
            rw [Finset.card_erase_of_mem hv_g₁, (hGE_prop g₁ hg₁_in).1]
          obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hc_er1
          have hc_er2 : (g₂.erase v).card = 1 := by
            rw [Finset.card_erase_of_mem hv_g₂, (hGE_prop g₂ hg₂_in).1]
          obtain ⟨w₂, hw₂_eq⟩ := Finset.card_eq_one.mp hc_er2
          have hw₁_in_g₁ : w₁ ∈ g₁ := Finset.mem_of_mem_erase (hw₁_eq ▸ Finset.mem_singleton_self _)
          have hw₂_in_g₂ : w₂ ∈ g₂ := Finset.mem_of_mem_erase (hw₂_eq ▸ Finset.mem_singleton_self _)
          have hg₁_pair : g₁ = {v, w₁} := by rw [← Finset.insert_erase hv_g₁, hw₁_eq]
          have hg₂_pair : g₂ = {v, w₂} := by rw [← Finset.insert_erase hv_g₂, hw₂_eq]
          have hw12_ne : w₁ ≠ w₂ := fun hEq => hg12_ne (by rw [hg₁_pair, hg₂_pair, hEq])
          have hw₁_ne_a0 : w₁ ≠ a₀ := hu_ne_a0 w₁ ((hGE_prop g₁ hg₁_in).2 hw₁_in_g₁)
          have hw₂_ne_a0 : w₂ ≠ a₀ := hu_ne_a0 w₂ ((hGE_prop g₂ hg₂_in).2 hw₂_in_g₂)
          have hSdiffG : ∀ (g : Finset (Fin N)) (w : Fin N),
              v ≠ a₀ → g.erase v = {w} → insert a₀ g \ {v} = {a₀, w} := by
            intro g w hv_ne h_er
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(rfl | hxg), hxv⟩
              · left; rfl
              · right
                have hx_er : x ∈ g.erase v := Finset.mem_erase.mpr ⟨hxv, hxg⟩
                rw [h_er] at hx_er
                exact Finset.mem_singleton.mp hx_er
            · rintro (hx_eq | hx_eq)
              · rw [hx_eq]; exact ⟨Or.inl rfl, hv_ne.symm⟩
              · rw [hx_eq]
                have hw_er : w ∈ g.erase v := h_er ▸ Finset.mem_singleton_self w
                exact ⟨Or.inr (Finset.mem_of_mem_erase hw_er), Finset.ne_of_mem_erase hw_er⟩
          have hlkE_eq : lkEdges = [{a₀, w₁}, {a₀, w₂}] := by
            dsimp only [lkEdges, tris₀]
            rw [List.filter_map, List.map_map]
            have hfEq : G_E.filter ((fun f => decide (v ∈ f)) ∘ fun g => insert a₀ g) =
                G_E.filter (fun g => decide (v ∈ g)) := by
              refine List.filter_congr fun g _ => ?_
              have hiff : v ∈ insert a₀ g ↔ v ∈ g := by
                simp [hu_ne_a0 v hv_GV]
              simp [hiff]
            rw [hfEq, hg_filt_eq]
            simp only [List.map, Function.comp_apply,
              hSdiffG g₁ w₁ (hu_ne_a0 v hv_GV) hw₁_eq,
              hSdiffG g₂ w₂ (hu_ne_a0 v hv_GV) hw₂_eq]
          have hlkV_eq : lkVerts = {a₀, w₁, w₂} := by
            ext u
            simp only [lkVerts, hlkE_eq, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨s, (rfl | rfl), hus⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hus
                tauto
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hus
                tauto
            · rintro (hu_eq | hu_eq | hu_eq)
              · rw [hu_eq]; exact ⟨{a₀, w₁}, Or.inl rfl, by simp⟩
              · rw [hu_eq]; exact ⟨{a₀, w₁}, Or.inl rfl, by simp⟩
              · rw [hu_eq]; exact ⟨{a₀, w₂}, Or.inr rfl, by simp⟩
          have hDeg_a0 : (lkEdges.filter (fun s => decide (a₀ ∈ s))).length = 2 := by
            rw [hlkE_eq]; simp
          have hDeg_w1 : (lkEdges.filter (fun s => decide (w₁ ∈ s))).length = 1 := by
            rw [hlkE_eq]; simp [hw₁_ne_a0, hw12_ne]
          have hDeg_w2 : (lkEdges.filter (fun s => decide (w₂ ∈ s))).length = 1 := by
            rw [hlkE_eq]; simp [hw₂_ne_a0, hw12_ne.symm]
          refine ⟨?_, ?_, ?_⟩
          · rw [hlkV_eq, hlkE_eq]
            refine ⟨by simp, ?_⟩
            have hToA0 : ∀ x ∈ ({a₀, w₁, w₂} : Finset (Fin N)),
                Relation.ReflTransGen
                  (fun a b => ∃ c ∈ ([{a₀, w₁}, {a₀, w₂}] : List (Finset (Fin N))), a ∈ c ∧ b ∈ c)
                  a₀ x := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx_eq | hx_eq | hx_eq
              · rw [hx_eq]
              · rw [hx_eq]; exact Relation.ReflTransGen.single ⟨{a₀, w₁}, by simp, by simp, by simp⟩
              · rw [hx_eq]; exact Relation.ReflTransGen.single ⟨{a₀, w₂}, by simp, by simp, by simp⟩
            intro x hx y hy
            exact (@hSymmRTG (Fin N) _ (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩) a₀ x (hToA0 x hx)).trans
              (hToA0 y hy)
          · intro _
            refine ⟨?_, ?_⟩
            · have hFiltEq : lkVerts.filter
                  (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) = {w₁, w₂} := by
                ext u
                simp only [hlkV_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨(hu_eq | hu_eq | hu_eq), h1⟩
                  · rw [hu_eq, hDeg_a0] at h1; omega
                  · left; exact hu_eq
                  · right; exact hu_eq
                · rintro (hu_eq | hu_eq)
                  · rw [hu_eq]; exact ⟨Or.inr (Or.inl rfl), hDeg_w1⟩
                  · rw [hu_eq]; exact ⟨Or.inr (Or.inr rfl), hDeg_w2⟩
              rw [hFiltEq, Finset.card_pair hw12_ne]
            · intro u hu
              rw [hlkV_eq] at hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with hu_eq | hu_eq | hu_eq
              · right; rw [hu_eq]; exact hDeg_a0
              · left; rw [hu_eq]; exact hDeg_w1
              · left; rw [hu_eq]; exact hDeg_w2
          · intro hNB
            exact False.elim (hNB ((hBdryVertIff v).mpr hv_GV))

      have hConn₀ : IsSimpleGraphConn (surf2Verts N tris₀) tris₀ := by
        rw [hVertsEq]
        refine ⟨Finset.insert_nonempty _ _, ?_⟩
        have hToA0 : ∀ x ∈ insert a₀ G_V,
            Relation.ReflTransGen (fun a b => ∃ c ∈ tris₀, a ∈ c ∧ b ∈ c) a₀ x := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_GV
          · exact Relation.ReflTransGen.refl
          · obtain ⟨g₁, _, hg₁_eq, _⟩ := hTwoEdges x hx_GV
            have hf : g₁ ∈ G_E.filter (fun g => decide (x ∈ g)) := by
              rw [hg₁_eq]; simp
            exact Relation.ReflTransGen.single
              ⟨insert a₀ g₁, List.mem_map.mpr ⟨g₁, (List.mem_filter.mp hf).1, rfl⟩,
                by simp, Finset.mem_insert_of_mem (of_decide_eq_true (List.mem_filter.mp hf).2)⟩
        intro x hx y hy
        exact (@hSymmRTG (Fin N) _ (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩) a₀ x (hToA0 x hx)).trans
          (hToA0 y hy)

      have hBdryNe₀ : (surf2BdryEdges N tris₀).Nonempty := by
        rw [hBdryEdgesEq]
        exact ⟨g_any, List.mem_toFinset.mpr hg_any_in⟩

      have hBdryConn₀ : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris₀, u ∈ e) →
          ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris₀, v ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris₀, a ∈ e ∧ b ∈ e) u v := by
        intro u hu v hv
        have hrtg := hConnG.2 u ((hBdryVertIff u).mp hu) v ((hBdryVertIff v).mp hv)
        clear hu hv
        induction hrtg with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨g, hg, ha, hb⟩
          exact ih.tail ⟨g, hBdryEdgesEq ▸ List.mem_toFinset.mpr hg, ha, hb⟩

      have hEuler₀ : ((surf2Verts N tris₀).card : ℤ) - ((surf2Edges N tris₀).card : ℤ) +
          (tris₀.length : ℤ) = 1 := by
        have hVc : (surf2Verts N tris₀).card = G_V.card + 1 := by
          rw [hVertsEq, Finset.card_insert_of_notMem ha₀]
        have hDisjEdges : Disjoint G_E.toFinset SpokeSet := by
          refine Finset.disjoint_left.mpr fun e he_G he_sp => ?_
          have hg := List.mem_toFinset.mp he_G
          rcases Finset.mem_image.mp he_sp with ⟨u, _, rfl⟩
          exact ha0_not_g _ hg (by simp)
        have hSpokeCard : SpokeSet.card = G_V.card := by
          refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ hEq => ?_
          have hm : u₁ ∈ ({a₀, u₂} : Finset (Fin N)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp hm with h1 | h2
          · exact False.elim (hu_ne_a0 u₁ hu₁ h1)
          · exact Finset.mem_singleton.mp h2
        have hEc : (surf2Edges N tris₀).card = G_E.length + G_V.card := by
          rw [hEdgesEq, Finset.card_union_of_disjoint hDisjEdges,
            List.toFinset_card_of_nodup hGE_nodup, hSpokeCard]
        have hTl : tris₀.length = G_E.length := List.length_map _
        rw [hVc, hEc, hTl]
        push_cast
        ring

      exact ⟨hNe₀, hNodup₀, hCard3₀, hMult₀, hLink₀, hConn₀, hBdryNe₀, hBdryConn₀, hEuler₀⟩

    exact ⟨hIso, hTetModels, hFaceModels, hWheel⟩
  have h_s2 : ∀ (n_amb : ℕ) (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
      (σ'_side : Fin K'.n → ℤ) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (vMap : Fin N₂ → Fin K'.n) (K_sd : ZHCombMan3)
      (ι_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
      (sOf : Fin K_sd.n → Finset (Fin K'.n)),
      IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
      IsFC1TPSdRelSpec K' (Finset.univ.image vMap) K_sd ι_sd sOf →
      let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
      let X₁ := fc1tDualBicollarSet K' ι_K' vMap
      let M₁ := fc1tpcCutMan3 K' vMap K_sd sOf
      let r := fc1tpcRCut K' vMap K_sd sOf
      let ι₁ := fc1tpcIota1 K' ι_K' vMap K_sd ι_sd sOf
      Set.InjOn ι₁ M₁.carrier ∧
      (∀ x : Fc1tpcCutSub K' vMap K_sd sOf,
        ι₁ (Pi.single (r x) 1) = ι_K' (ι_sd (Pi.single x.1 1))) ∧
      IsCompact X₁ ∧
      X₁ ∪ (ι₁ '' M₁.carrier) = ι_K' '' K'.carrier ∧
      (∀ t ∈ K'.tets, ∀ x ∈ zhTetFinset t \ C'₁, ∀ y ∈ zhTetFinset t \ C'₁,
        segment ℝ (ι_K' (Pi.single x 1)) (ι_K' (Pi.single y 1)) ⊆ ι₁ '' M₁.carrier) ∧
      (∀ t ∈ K'.tets, ∀ u : Fin N₂, ∀ w ∈ zhTetFinset t \ C'₁,
        ({vMap u, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t →
        segment ℝ (ι_K' (Pi.single w 1)) (ι_K' (simpBarycenter K'.n {vMap u, w})) ⊆
          ι₁ '' M₁.carrier) := by
    clear h_s1
    intro n_amb K' ι_K' σ'_side N₂ tris₂ vMap K_sd ι_sd sOf hTwoSided hSd
    set C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
    set X₁ : Set (Fin n_amb → ℝ) := fc1tDualBicollarSet K' ι_K' vMap
    set M₁ : ZHCombMan3 := fc1tpcCutMan3 K' vMap K_sd sOf
    set r := fc1tpcRCut K' vMap K_sd sOf
    set emb_M := fc1tpcEmbedM K' vMap K_sd sOf
    set ι₁ := fc1tpcIota1 K' ι_K' vMap K_sd ι_sd sOf
    obtain ⟨_, hInj_K', _, _, _, _, _, _, _, _, _⟩ := hTwoSided
    obtain ⟨_, hInj_sd, hImg_sd_carr, _, hsOf_props, _, hFlag_fwd, hFlag_bwd, _, hSeg_out, hSeg_half⟩ := hSd

    let P_cut : Fin K_sd.n → Prop := fun q =>
      ∃ τ_sd ∈ K_sd.tets,
        (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁)) ∧
        q ∈ zhTetFinset τ_sd
    let T_cut_carr : Set (Fin K_sd.n → ℝ) :=
      {w | ∃ τ_sd ∈ K_sd.tets,
        (∀ q ∈ zhTetFinset τ_sd, ¬ (sOf q ⊆ C'₁)) ∧
        w ∈ zhSimplexCarrier K_sd.n (zhTetFinset τ_sd)}
    let emb_v : Fin M₁.n → Fin K_sd.n := fun j => (r.symm j).1

    have hemb_v_inj : Function.Injective emb_v := by
      intro j₁ j₂ hEq
      exact r.symm.injective (Subtype.ext hEq)

    have hemb_M_in : ∀ (w : Fin M₁.n → ℝ) (x : Fc1tpcCutSub K' vMap K_sd sOf),
        emb_M w x.1 = w (r x) := by
      intro w x
      change (if h : P_cut x.1 then w (r ⟨x.1, h⟩) else 0) = w (r x)
      rw [dif_pos x.2]

    have hemb_M_out : ∀ (w : Fin M₁.n → ℝ) (i : Fin K_sd.n), ¬ P_cut i → emb_M w i = 0 := by
      intro w i hi
      change (if h : P_cut i then w (r ⟨i, h⟩) else 0) = 0
      exact dif_neg hi

    have hr_right : ∀ j : Fin M₁.n, r (r.symm j) = j := r.apply_symm_apply

    have hemb_M_inj : Function.Injective emb_M := by
      intro w₁ w₂ hEq
      ext j
      have h1 := hemb_M_in w₁ (r.symm j)
      have h2 := hemb_M_in w₂ (r.symm j)
      rw [hr_right j] at h1 h2
      rw [← h1, ← h2, hEq]

    have hemb_M_single : ∀ x : Fc1tpcCutSub K' vMap K_sd sOf,
        emb_M (Pi.single (r x) 1) = Pi.single x.1 1 := by
      intro x
      ext i
      by_cases hix : i = x.1
      · subst hix
        rw [hemb_M_in, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hix]
        by_cases hi : P_cut i
        · rw [hemb_M_in _ ⟨i, hi⟩]
          have hne : r ⟨i, hi⟩ ≠ r x := fun hEq => hix (congrArg Subtype.val (r.injective hEq))
          exact Pi.single_eq_of_ne hne 1
        · exact hemb_M_out _ i hi

    have hr_eval : ∀ x : Fc1tpcCutSub K' vMap K_sd sOf,
        ι₁ (Pi.single (r x) 1) = ι_K' (ι_sd (Pi.single x.1 1)) := by
      intro x
      change ι_K' (ι_sd (emb_M (Pi.single (r x) 1))) = ι_K' (ι_sd (Pi.single x.1 1))
      rw [hemb_M_single x]

    have hemb_M_sum : ∀ w : Fin M₁.n → ℝ,
        (∑ i : Fin K_sd.n, emb_M w i) = ∑ j : Fin M₁.n, w j := by
      intro w
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb_v))]
      · rw [Finset.sum_image (fun j₁ _ j₂ _ h => hemb_v_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 := hemb_M_in w (r.symm j)
        rw [hr_right j] at h1
        exact h1
      · intro i _ hi_not
        apply hemb_M_out w i
        intro hi_cut
        exact hi_not (Finset.mem_image.mpr ⟨r ⟨i, hi_cut⟩, Finset.mem_univ _, by
          dsimp [emb_v]; rw [r.symm_apply_apply]⟩)

    have hemb_M_simplex : ∀ F₁ : Finset (Fin M₁.n),
        emb_M '' zhSimplexCarrier M₁.n F₁ = zhSimplexCarrier K_sd.n (F₁.image emb_v) := by
      intro F₁
      ext z
      constructor
      · rintro ⟨w, ⟨hw0, hw1, hws⟩, rfl⟩
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · by_cases hi : P_cut i
          · rw [hemb_M_in w ⟨i, hi⟩]; exact hw0 _
          · rw [hemb_M_out w i hi]
        · rw [hemb_M_sum w, hw1]
        · by_cases hcut : P_cut i
          · rw [hemb_M_in w ⟨i, hcut⟩]
            apply hws
            intro hj
            exact hi (Finset.mem_image.mpr ⟨r ⟨i, hcut⟩, hj, by
              dsimp [emb_v]; rw [r.symm_apply_apply]⟩)
          · exact hemb_M_out w i hcut
      · rintro ⟨hz0, hz1, hzs⟩
        let w : Fin M₁.n → ℝ := fun j => z (emb_v j)
        have hw_mem : w ∈ zhSimplexCarrier M₁.n F₁ := by
          refine ⟨fun j => hz0 (emb_v j), ?_, fun j hj => ?_⟩
          · have heq : emb_M w = z := by
              ext i
              by_cases hcut : P_cut i
              · rw [hemb_M_in w ⟨i, hcut⟩]
                dsimp [w, emb_v]
                rw [r.symm_apply_apply]
              · rw [hemb_M_out w i hcut]
                symm
                apply hzs
                intro hmem
                rcases Finset.mem_image.mp hmem with ⟨j, _, hEq⟩
                rw [← hEq] at hcut
                exact hcut (r.symm j).2
            rw [← hemb_M_sum w, heq, hz1]
          · apply hzs
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j', hj', hEq⟩
            exact hj (hemb_v_inj hEq ▸ hj')
        refine ⟨w, hw_mem, ?_⟩
        ext i
        by_cases hcut : P_cut i
        · rw [hemb_M_in w ⟨i, hcut⟩]
          dsimp [w, emb_v]
          rw [r.symm_apply_apply]
        · rw [hemb_M_out w i hcut]
          symm
          apply hzs
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, _, hEq⟩
          rw [← hEq] at hcut
          exact hcut (r.symm j).2

    have hemb_v_r : ∀ x : Fc1tpcCutSub K' vMap K_sd sOf, emb_v (r x) = x.1 :=
      fun x => congrArg Subtype.val (r.symm_apply_apply x)

    have hemb_M_carr : emb_M '' M₁.carrier = T_cut_carr := by
      ext z
      constructor
      · rintro ⟨w, ⟨τ_M, hτ_M, hw⟩, rfl⟩
        dsimp [M₁, fc1tpcCutMan3] at hτ_M
        rcases List.mem_map.mp hτ_M with ⟨⟨τ_sd, hτ_raw⟩, _, rfl⟩
        have hτ_f := List.mem_filter.mp hτ_raw
        have hτ_mem : τ_sd ∈ K_sd.tets := hτ_f.1
        have hτ_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := of_decide_eq_true hτ_f.2
        let x₀ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₁ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₂ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.2.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₃ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.2.2, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let F₁ : Finset (Fin M₁.n) := zhTetFinset (r x₀, r x₁, r x₂, r x₃)
        have hF_img : F₁.image emb_v = zhTetFinset τ_sd := by
          dsimp only [F₁]
          rw [zhTetFinset]
          simp only [Finset.image_insert, Finset.image_singleton, hemb_v_r]
          rfl
        have hz_simp : emb_M w ∈ zhSimplexCarrier K_sd.n (zhTetFinset τ_sd) := by
          rw [← hF_img, ← hemb_M_simplex F₁]
          exact ⟨w, hw, rfl⟩
        exact ⟨τ_sd, hτ_mem, hτ_cut, hz_simp⟩
      · rintro ⟨τ_sd, hτ_mem, hτ_cut, hz⟩
        have hτ_raw : τ_sd ∈ fc1tpcCutTetsRaw K' vMap K_sd sOf := by
          dsimp [fc1tpcCutTetsRaw]
          exact List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hτ_cut⟩
        let x₀ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₁ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₂ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.2.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₃ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.2.2, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let τ_M := (r x₀, r x₁, r x₂, r x₃)
        have hτ_M : τ_M ∈ M₁.tets := by
          dsimp [M₁, fc1tpcCutMan3]
          exact List.mem_map.mpr ⟨⟨τ_sd, hτ_raw⟩, List.mem_attach _ _, rfl⟩
        have hF_img : (zhTetFinset τ_M).image emb_v = zhTetFinset τ_sd := by
          dsimp only [τ_M]
          rw [zhTetFinset]
          simp only [Finset.image_insert, Finset.image_singleton, hemb_v_r]
          rfl
        rw [← hF_img, ← hemb_M_simplex] at hz
        rcases hz with ⟨w, hw, rfl⟩
        exact ⟨w, ⟨τ_M, hτ_M, hw⟩, rfl⟩

    have hTcut_sub_Ksd : T_cut_carr ⊆ K_sd.carrier := by
      rintro z ⟨τ_sd, hτ_mem, _, hz⟩
      exact ⟨τ_sd, hτ_mem, hz⟩

    have hInj_ι₁ : Set.InjOn ι₁ M₁.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have hz₁ : emb_M w₁ ∈ K_sd.carrier := hTcut_sub_Ksd (hemb_M_carr ▸ Set.mem_image_of_mem _ hw₁)
      have hz₂ : emb_M w₂ ∈ K_sd.carrier := hTcut_sub_Ksd (hemb_M_carr ▸ Set.mem_image_of_mem _ hw₂)
      have hy₁ : ι_sd (emb_M w₁) ∈ K'.carrier := hImg_sd_carr ▸ Set.mem_image_of_mem _ hz₁
      have hy₂ : ι_sd (emb_M w₂) ∈ K'.carrier := hImg_sd_carr ▸ Set.mem_image_of_mem _ hz₂
      have hsd_eq : ι_sd (emb_M w₁) = ι_sd (emb_M w₂) := hInj_K' hy₁ hy₂ hEq
      have hemb_eq : emb_M w₁ = emb_M w₂ := hInj_sd hz₁ hz₂ hsd_eq
      exact hemb_M_inj hemb_eq

    have hSimpEqHull : ∀ (n : ℕ) (S : Finset (Fin n)),
        zhSimplexCarrier n S =
          convexHull ℝ ((fun i : Fin n => Pi.single i (1 : ℝ)) '' (S : Set (Fin n))) := by
      intro n S
      apply Set.Subset.antisymm
      · intro w ⟨hw0, hw1, hws⟩
        have hS_sum : (∑ i ∈ S, w i) = 1 := by
          rw [← hw1]
          exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hws i hi)
        have hw_eq : w = ∑ i ∈ S, w i • Pi.single i (1 : ℝ) := by
          ext k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero]
          by_cases hk : k ∈ S
          · simp [hk]
          · simp [hk, hws k hk]
        have hcm_eq : S.centerMass w (fun i : Fin n => Pi.single i (1 : ℝ)) = w := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hS_sum, ← hw_eq]
        rw [← hcm_eq]
        exact Finset.centerMass_mem_convexHull S (fun i _ => hw0 i)
          (by linarith) (fun i hi => Set.mem_image_of_mem _ hi)
      · refine convexHull_min ?_ ?_
        · rintro y ⟨i, hi, rfl⟩
          refine ⟨fun k => ?_, ?_, fun k hk => ?_⟩
          · by_cases hk : k = i <;> simp [Pi.single_apply, hk]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hb; simp [Pi.single_apply, hb]
            · intro h_abs; exact False.elim (h_abs (Finset.mem_univ i))
          · have hne : k ≠ i := fun hEq => hk (hEq ▸ hi)
            simp [Pi.single_apply, hne]
        · intro x hx y hy a b ha hb hab
          refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hx.2.1, hy.2.1, ← add_mul, hab, one_mul]
          · intro i hi
            simp [hx.2.2 i hi, hy.2.2 i hi]

    have hSdSimplexImg : ∀ S : Finset (Fin K_sd.n),
        ι_sd '' zhSimplexCarrier K_sd.n S =
          convexHull ℝ ((simpBarycenter K'.n) '' ((S.image sOf : Finset (Finset (Fin K'.n))) :
            Set (Finset (Fin K'.n)))) := by
      intro S
      rw [hSimpEqHull K_sd.n S, LinearMap.image_convexHull, ← Set.image_comp]
      congr 1
      ext v
      simp only [Set.mem_image, Function.comp_apply, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [(hsOf_props q).2.2]
        exact ⟨sOf q, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨s, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, (hsOf_props q).2.2⟩

    let T_bic : List (Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n) :=
      K_sd.tets.filter (fun τ_sd => decide (∃ p ∈ zhTetFinset τ_sd, sOf p ⊆ C'₁))
    let B_sd : Set (Fin K_sd.n → ℝ) :=
      {w | ∃ τ_sd ∈ T_bic, w ∈ zhSimplexCarrier K_sd.n (zhTetFinset τ_sd)}

    have hBsd_img_eq_X1 : (ι_K'.comp ι_sd) '' B_sd = X₁ := by
      ext x
      constructor
      · rintro ⟨w, ⟨τ_sd, hτ_bic, hw⟩, rfl⟩
        obtain ⟨hτ_mem, hτ_ex_dec⟩ := List.mem_filter.mp hτ_bic
        obtain ⟨p, hp_mem, hp_sub⟩ : ∃ p ∈ zhTetFinset τ_sd, sOf p ⊆ C'₁ :=
          of_decide_eq_true hτ_ex_dec
        obtain ⟨z_p, hz_p⟩ := (hsOf_props p).1
        have hp_inter : (sOf p ∩ C'₁).Nonempty := ⟨z_p, Finset.mem_inter.mpr ⟨hz_p, hp_sub hz_p⟩⟩
        obtain ⟨t, q₀, q₁, q₂, q₃, ht_mem, hτ_set, hcard0, hs01, hs12, hs23, hs3⟩ :=
          (hFlag_fwd τ_sd hτ_mem).2 ⟨p, hp_mem, hp_inter⟩
        have hs0_sub_p : sOf q₀ ⊆ sOf p := by
          rw [hτ_set] at hp_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
          rcases hp_mem with rfl | rfl | rfl | rfl
          · exact Finset.Subset.rfl
          · exact hs01.subset
          · exact hs01.subset.trans hs12.subset
          · exact hs01.subset.trans (hs12.subset.trans hs23.subset)
        have hs0_sub_C : sOf q₀ ⊆ C'₁ := hs0_sub_p.trans hp_sub
        obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hcard0
        have hv₀_C : v₀ ∈ C'₁ := hs0_sub_C (hv₀_eq ▸ Finset.mem_singleton_self v₀)
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv₀_C
        have hImg_sOf : (zhTetFinset τ_sd).image sOf =
            ({{vMap u}, sOf q₁, sOf q₂, zhTetFinset t} : Finset (Finset (Fin K'.n))) := by
          rw [hτ_set]
          ext s
          simp [hv₀_eq, hs3]
        have hmem_hull : ι_sd w ∈ convexHull ℝ ({simpBarycenter K'.n {vMap u},
            simpBarycenter K'.n (sOf q₁), simpBarycenter K'.n (sOf q₂),
            simpBarycenter K'.n (zhTetFinset t)} : Set (Fin K'.n → ℝ)) := by
          have h1 : ι_sd w ∈ ι_sd '' zhSimplexCarrier K_sd.n (zhTetFinset τ_sd) := ⟨w, hw, rfl⟩
          rw [hSdSimplexImg, hImg_sOf] at h1
          simpa [Set.image_insert_eq, Set.image_singleton] using h1
        exact ⟨u, sOf q₁, sOf q₂, t, ht_mem,
          hv₀_eq ▸ hs01, hs12, hs3 ▸ hs23, ⟨ι_sd w, hmem_hull, rfl⟩⟩
      · rintro ⟨u, s₁, s₂, t, ht_mem, hs01, hs12, hs23, ⟨y, hy_hull, rfl⟩⟩
        have hv_in_t : vMap u ∈ zhTetFinset t :=
          (hs01.subset.trans (hs12.subset.trans hs23.subset)) (Finset.mem_singleton_self _)
        have ht_inter : (zhTetFinset t ∩ C'₁).Nonempty :=
          ⟨vMap u, Finset.mem_inter.mpr ⟨hv_in_t, Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩⟩
        obtain ⟨τ_sd, hτ_mem, hImg_sOf⟩ :=
          hFlag_bwd t ht_mem ht_inter {vMap u} s₁ s₂ (Finset.card_singleton _) hs01 hs12 hs23
        have hq0_ex : ({vMap u} : Finset (Fin K'.n)) ∈ (zhTetFinset τ_sd).image sOf := by
          rw [hImg_sOf]; simp
        obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := Finset.mem_image.mp hq0_ex
        have hτ_bic : τ_sd ∈ T_bic := by
          refine List.mem_filter.mpr ⟨hτ_mem, decide_eq_true ⟨q₀, hq₀_mem, ?_⟩⟩
          rw [hq₀_eq]
          exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem vMap (Finset.mem_univ u))
        have hy_img : y ∈ ι_sd '' zhSimplexCarrier K_sd.n (zhTetFinset τ_sd) := by
          rw [hSdSimplexImg, hImg_sOf]
          simpa [Set.image_insert_eq, Set.image_singleton] using hy_hull
        rcases hy_img with ⟨w, hw, rfl⟩
        exact ⟨w, ⟨τ_sd, hτ_bic, hw⟩, rfl⟩

    have hComp_X1 : IsCompact X₁ := by
      rw [← hBsd_img_eq_X1]
      have hComp_Bsd : IsCompact B_sd := by
        have hEq : B_sd = ⋃ τ_sd ∈ ({τ | τ ∈ T_bic} : Set _),
            zhSimplexCarrier K_sd.n (zhTetFinset τ_sd) := by
          ext w; simp [B_sd]
        rw [hEq]
        refine T_bic.finite_toSet.isCompact_biUnion (fun τ_sd _ => ?_)
        let boxK : Set (Fin K_sd.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
        have hComp_box : IsCompact boxK := isCompact_univ_pi (fun _ => isCompact_Icc)
        have hCl_simp : IsClosed (zhSimplexCarrier K_sd.n (zhTetFinset τ_sd)) := by
          have hEqS : zhSimplexCarrier K_sd.n (zhTetFinset τ_sd) =
              ((⋂ i : Fin K_sd.n, {w : Fin K_sd.n → ℝ | 0 ≤ w i}) ∩ {w | ∑ i : Fin K_sd.n, w i = 1}) ∩
              (⋂ i : Fin K_sd.n, {w : Fin K_sd.n → ℝ | i ∉ zhTetFinset τ_sd → w i = 0}) := by
            ext w
            simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
          rw [hEqS]
          refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
            (isClosed_iInter fun i => ?_)
          by_cases hi : i ∉ zhTetFinset τ_sd
          · have hSetEq : {w : Fin K_sd.n → ℝ | i ∉ zhTetFinset τ_sd → w i = 0} =
                {w : Fin K_sd.n → ℝ | w i = 0} := by ext w; simp [hi]
            rw [hSetEq]; exact isClosed_eq (continuous_apply i) continuous_const
          · have hSetEq : {w : Fin K_sd.n → ℝ | i ∉ zhTetFinset τ_sd → w i = 0} = Set.univ := by
              ext w; simp [hi]
            rw [hSetEq]; exact isClosed_univ
        refine IsCompact.of_isClosed_subset hComp_box hCl_simp (fun w hw i _ => ⟨hw.1 i, ?_⟩)
        rw [← hw.2.1]
        exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      exact hComp_Bsd.image (ι_K'.comp ι_sd).continuous_of_finiteDimensional

    have hKsd_split : K_sd.carrier = B_sd ∪ T_cut_carr := by
      ext w
      constructor
      · rintro ⟨τ_sd, hτ_mem, hw⟩
        by_cases hex : ∃ p ∈ zhTetFinset τ_sd, sOf p ⊆ C'₁
        · exact Or.inl ⟨τ_sd, List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hex⟩, hw⟩
        · push_neg at hex
          exact Or.inr ⟨τ_sd, hτ_mem, hex, hw⟩
      · rintro (⟨τ_sd, hτ_bic, hw⟩ | ⟨τ_sd, hτ_mem, _, hw⟩)
        · exact ⟨τ_sd, (List.mem_filter.mp hτ_bic).1, hw⟩
        · exact ⟨τ_sd, hτ_mem, hw⟩

    have hImg_M1_eq : ι₁ '' M₁.carrier = ι_K' '' (ι_sd '' T_cut_carr) := by
      change (ι_K' ∘ ι_sd ∘ emb_M) '' M₁.carrier = ι_K' '' (ι_sd '' T_cut_carr)
      rw [Set.image_comp, Set.image_comp, hemb_M_carr]

    have hUnion_carr : X₁ ∪ (ι₁ '' M₁.carrier) = ι_K' '' K'.carrier := by
      rw [← hBsd_img_eq_X1, hImg_M1_eq]
      change (ι_K' ∘ ι_sd) '' B_sd ∪ ι_K' '' (ι_sd '' T_cut_carr) = ι_K' '' K'.carrier
      rw [Set.image_comp, ← Set.image_union, ← Set.image_union, ← hKsd_split, hImg_sd_carr]

    have hSegImg : ∀ a b : Fin K'.n → ℝ,
        segment ℝ (ι_K' a) (ι_K' b) = ι_K' '' segment ℝ a b := by
      intro a b
      simpa using (image_segment ℝ ι_K'.toAffineMap a b).symm

    have hSeg1 : ∀ t ∈ K'.tets, ∀ x ∈ zhTetFinset t \ C'₁, ∀ y ∈ zhTetFinset t \ C'₁,
        segment ℝ (ι_K' (Pi.single x 1)) (ι_K' (Pi.single y 1)) ⊆ ι₁ '' M₁.carrier := by
      intro t ht x hx y hy
      rw [hImg_M1_eq, hSegImg]
      exact Set.image_mono (hSeg_out t ht x hx y hy)

    have hSeg2 : ∀ t ∈ K'.tets, ∀ u : Fin N₂, ∀ w ∈ zhTetFinset t \ C'₁,
        ({vMap u, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t →
        segment ℝ (ι_K' (Pi.single w 1)) (ι_K' (simpBarycenter K'.n {vMap u, w})) ⊆
          ι₁ '' M₁.carrier := by
      intro t ht u w hw hsub
      rw [hImg_M1_eq, hSegImg]
      exact Set.image_mono
        (hSeg_half t ht (vMap u) (Finset.mem_image_of_mem vMap (Finset.mem_univ u)) w hw hsub)

    exact ⟨hInj_ι₁, hr_eval, hComp_X1, hUnion_carr, hSeg1, hSeg2⟩

  have h_s3 : ∀ (n_amb : ℕ) (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
      (σ'_side : Fin K'.n → ℤ) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (vMap : Fin N₂ → Fin K'.n) (K_sd : ZHCombMan3)
      (ι_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
      (sOf : Fin K_sd.n → Finset (Fin K'.n)),
      IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
      IsFC1TPSdRelSpec K' (Finset.univ.image vMap) K_sd ι_sd sOf →
      Fc1tpcBdryAndChordSpec K' ι_K' σ'_side vMap K_sd ι_sd sOf := by
    clear h_s1 h_s2
    intro n_amb K' ι_K' σ'_side N₂ tris₂ vMap K_sd ι_sd sOf hTwoSided hSd
    dsimp only [Fc1tpcBdryAndChordSpec]
    set C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
    set X₁ : Set (Fin n_amb → ℝ) := fc1tDualBicollarSet K' ι_K' vMap
    set M₁ : ZHCombMan3 := fc1tpcCutMan3 K' vMap K_sd sOf
    set r := fc1tpcRCut K' vMap K_sd sOf
    set emb_M := fc1tpcEmbedM K' vMap K_sd sOf
    set ι₁ := fc1tpcIota1 K' ι_K' vMap K_sd ι_sd sOf
    set T_minus := fc1tpcTLid K' σ'_side vMap K_sd sOf false
    set T_plus := fc1tpcTLid K' σ'_side vMap K_sd sOf true
    set B_in₁ := fc1tpcBIn1 K' vMap K_sd sOf

    obtain ⟨hMan_K', hInj_K', _, _, _, _, _, hDisj_bdry, hSide_zero, hSide_pm, hNoMix⟩ := hTwoSided
    obtain ⟨hMan_sd, hInj_sd, hImg_sd_carr, hsOf_inj, hsOf_props, hsOf_sing,
      hFlag_fwd, hFlag_bwd, hBdry_sd, _, _⟩ := hSd

    let P_cut : Fin K_sd.n → Prop := fun q =>
      ∃ τ_sd ∈ K_sd.tets,
        (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁)) ∧
        q ∈ zhTetFinset τ_sd
    let T_cut_carr : Set (Fin K_sd.n → ℝ) :=
      {w | ∃ τ_sd ∈ K_sd.tets,
        (∀ q ∈ zhTetFinset τ_sd, ¬ (sOf q ⊆ C'₁)) ∧
        w ∈ zhSimplexCarrier K_sd.n (zhTetFinset τ_sd)}
    let emb_v : Fin M₁.n → Fin K_sd.n := fun j => (r.symm j).1
    let T_cut_raw := fc1tpcCutTetsRaw K' vMap K_sd sOf
    let T_bic : List (Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n) :=
      K_sd.tets.filter (fun τ_sd => decide (∃ p ∈ zhTetFinset τ_sd, sOf p ⊆ C'₁))
    let B_sd : Set (Fin K_sd.n → ℝ) :=
      {w | ∃ τ_sd ∈ T_bic, w ∈ zhSimplexCarrier K_sd.n (zhTetFinset τ_sd)}

    have hemb_v_inj : Function.Injective emb_v := by
      intro j₁ j₂ hEq
      exact r.symm.injective (Subtype.ext hEq)

    have hr_right : ∀ j : Fin M₁.n, r (r.symm j) = j := r.apply_symm_apply

    have hemb_v_r : ∀ x : Fc1tpcCutSub K' vMap K_sd sOf, emb_v (r x) = x.1 :=
      fun x => congrArg Subtype.val (r.symm_apply_apply x)

    have hemb_M_in : ∀ (w : Fin M₁.n → ℝ) (x : Fc1tpcCutSub K' vMap K_sd sOf),
        emb_M w x.1 = w (r x) := by
      intro w x
      change (if h : P_cut x.1 then w (r ⟨x.1, h⟩) else 0) = w (r x)
      rw [dif_pos x.2]

    have hemb_M_out : ∀ (w : Fin M₁.n → ℝ) (i : Fin K_sd.n), ¬ P_cut i → emb_M w i = 0 := by
      intro w i hi
      change (if h : P_cut i then w (r ⟨i, h⟩) else 0) = 0
      exact dif_neg hi

    have hemb_M_inj : Function.Injective emb_M := by
      intro w₁ w₂ hEq
      ext j
      have h1 := hemb_M_in w₁ (r.symm j)
      have h2 := hemb_M_in w₂ (r.symm j)
      rw [hr_right j] at h1 h2
      rw [← h1, ← h2, hEq]

    have hemb_M_sum : ∀ w : Fin M₁.n → ℝ,
        (∑ i : Fin K_sd.n, emb_M w i) = ∑ j : Fin M₁.n, w j := by
      intro w
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb_v))]
      · rw [Finset.sum_image (fun j₁ _ j₂ _ h => hemb_v_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 := hemb_M_in w (r.symm j)
        rw [hr_right j] at h1
        exact h1
      · intro i _ hi_not
        apply hemb_M_out w i
        intro hi_cut
        exact hi_not (Finset.mem_image.mpr ⟨r ⟨i, hi_cut⟩, Finset.mem_univ _, by
          dsimp [emb_v]; rw [r.symm_apply_apply]⟩)

    have hemb_M_simplex : ∀ F₁ : Finset (Fin M₁.n),
        emb_M '' zhSimplexCarrier M₁.n F₁ = zhSimplexCarrier K_sd.n (F₁.image emb_v) := by
      intro F₁
      ext z
      constructor
      · rintro ⟨w, ⟨hw0, hw1, hws⟩, rfl⟩
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · by_cases hi : P_cut i
          · rw [hemb_M_in w ⟨i, hi⟩]; exact hw0 _
          · rw [hemb_M_out w i hi]
        · rw [hemb_M_sum w, hw1]
        · by_cases hcut : P_cut i
          · rw [hemb_M_in w ⟨i, hcut⟩]
            apply hws
            intro hj
            exact hi (Finset.mem_image.mpr ⟨r ⟨i, hcut⟩, hj, by
              dsimp [emb_v]; rw [r.symm_apply_apply]⟩)
          · exact hemb_M_out w i hcut
      · rintro ⟨hz0, hz1, hzs⟩
        let w : Fin M₁.n → ℝ := fun j => z (emb_v j)
        have hw_mem : w ∈ zhSimplexCarrier M₁.n F₁ := by
          refine ⟨fun j => hz0 (emb_v j), ?_, fun j hj => ?_⟩
          · have heq : emb_M w = z := by
              ext i
              by_cases hcut : P_cut i
              · rw [hemb_M_in w ⟨i, hcut⟩]
                dsimp [w, emb_v]; rw [r.symm_apply_apply]
              · rw [hemb_M_out w i hcut]
                symm; apply hzs; intro hmem
                rcases Finset.mem_image.mp hmem with ⟨j, _, hEq⟩
                rw [← hEq] at hcut; exact hcut (r.symm j).2
            rw [← hemb_M_sum w, heq, hz1]
          · apply hzs; intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j', hj', hEq⟩
            exact hj (hemb_v_inj hEq ▸ hj')
        refine ⟨w, hw_mem, ?_⟩
        ext i
        by_cases hcut : P_cut i
        · rw [hemb_M_in w ⟨i, hcut⟩]
          dsimp [w, emb_v]; rw [r.symm_apply_apply]
        · rw [hemb_M_out w i hcut]
          symm; apply hzs; intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, _, hEq⟩
          rw [← hEq] at hcut; exact hcut (r.symm j).2

    have hemb_M_carr : emb_M '' M₁.carrier = T_cut_carr := by
      ext z
      constructor
      · rintro ⟨w, ⟨τ_M, hτ_M, hw⟩, rfl⟩
        dsimp [M₁, fc1tpcCutMan3] at hτ_M
        rcases List.mem_map.mp hτ_M with ⟨⟨τ_sd, hτ_raw⟩, _, rfl⟩
        have hτ_f := List.mem_filter.mp hτ_raw
        have hτ_mem : τ_sd ∈ K_sd.tets := hτ_f.1
        have hτ_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := of_decide_eq_true hτ_f.2
        let x₀ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₁ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₂ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.2.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₃ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.2.2, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let F₁ : Finset (Fin M₁.n) := zhTetFinset (r x₀, r x₁, r x₂, r x₃)
        have hF_img : F₁.image emb_v = zhTetFinset τ_sd := by
          dsimp only [F₁]; rw [zhTetFinset]
          simp only [Finset.image_insert, Finset.image_singleton, hemb_v_r]; rfl
        have hz_simp : emb_M w ∈ zhSimplexCarrier K_sd.n (zhTetFinset τ_sd) := by
          rw [← hF_img, ← hemb_M_simplex F₁]; exact ⟨w, hw, rfl⟩
        exact ⟨τ_sd, hτ_mem, hτ_cut, hz_simp⟩
      · rintro ⟨τ_sd, hτ_mem, hτ_cut, hz⟩
        have hτ_raw : τ_sd ∈ T_cut_raw :=
          List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hτ_cut⟩
        let x₀ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₁ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₂ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.2.1, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let x₃ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.2.2, τ_sd, hτ_mem, hτ_cut, by simp [zhTetFinset]⟩
        let τ_M := (r x₀, r x₁, r x₂, r x₃)
        have hτ_M : τ_M ∈ M₁.tets := by
          dsimp [M₁, fc1tpcCutMan3]
          exact List.mem_map.mpr ⟨⟨τ_sd, hτ_raw⟩, List.mem_attach _ _, rfl⟩
        have hF_img : (zhTetFinset τ_M).image emb_v = zhTetFinset τ_sd := by
          dsimp only [τ_M]; rw [zhTetFinset]
          simp only [Finset.image_insert, Finset.image_singleton, hemb_v_r]; rfl
        rw [← hF_img, ← hemb_M_simplex] at hz
        rcases hz with ⟨w, hw, rfl⟩
        exact ⟨w, ⟨τ_M, hτ_M, hw⟩, rfl⟩

    have hSimpEqHull : ∀ (n : ℕ) (S : Finset (Fin n)),
        zhSimplexCarrier n S =
          convexHull ℝ ((fun i : Fin n => Pi.single i (1 : ℝ)) '' (S : Set (Fin n))) := by
      intro n S
      apply Set.Subset.antisymm
      · intro w ⟨hw0, hw1, hws⟩
        have hS_sum : (∑ i ∈ S, w i) = 1 := by
          rw [← hw1]
          exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hws i hi)
        have hw_eq : w = ∑ i ∈ S, w i • Pi.single i (1 : ℝ) := by
          ext k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero]
          by_cases hk : k ∈ S
          · simp [hk]
          · simp [hk, hws k hk]
        have hcm_eq : S.centerMass w (fun i : Fin n => Pi.single i (1 : ℝ)) = w := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hS_sum, ← hw_eq]
        rw [← hcm_eq]
        exact Finset.centerMass_mem_convexHull S (fun i _ => hw0 i)
          (by linarith) (fun i hi => Set.mem_image_of_mem _ hi)
      · refine convexHull_min ?_ ?_
        · rintro y ⟨i, hi, rfl⟩
          refine ⟨fun k => ?_, ?_, fun k hk => ?_⟩
          · by_cases hk : k = i <;> simp [Pi.single_apply, hk]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hb; simp [Pi.single_apply, hb]
            · intro h_abs; exact False.elim (h_abs (Finset.mem_univ i))
          · have hne : k ≠ i := fun hEq => hk (hEq ▸ hi)
            simp [Pi.single_apply, hne]
        · intro x hx y hy a b ha hb hab
          refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hx.2.1, hy.2.1, ← add_mul, hab, one_mul]
          · intro i hi
            simp [hx.2.2 i hi, hy.2.2 i hi]

    have hSdSimplexImg : ∀ S : Finset (Fin K_sd.n),
        ι_sd '' zhSimplexCarrier K_sd.n S =
          convexHull ℝ ((simpBarycenter K'.n) '' ((S.image sOf : Finset (Finset (Fin K'.n))) :
            Set (Finset (Fin K'.n)))) := by
      intro S
      rw [hSimpEqHull K_sd.n S, LinearMap.image_convexHull, ← Set.image_comp]
      congr 1
      ext v
      simp only [Set.mem_image, Function.comp_apply, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [(hsOf_props q).2.2]
        exact ⟨sOf q, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨s, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, (hsOf_props q).2.2⟩

    have hBsd_sub_X1_fwd : ∀ x ∈ X₁, x ∈ (ι_K'.comp ι_sd) '' B_sd := by
      rintro x ⟨u, s₁, s₂, t, ht_mem, hs01, hs12, hs23, ⟨y, hy_hull, rfl⟩⟩
      have hv_in_t : vMap u ∈ zhTetFinset t :=
        (hs01.subset.trans (hs12.subset.trans hs23.subset)) (Finset.mem_singleton_self _)
      have ht_inter : (zhTetFinset t ∩ C'₁).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨hv_in_t, Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩⟩
      obtain ⟨τ_sd, hτ_mem, hImg_sOf⟩ :=
        hFlag_bwd t ht_mem ht_inter {vMap u} s₁ s₂ (Finset.card_singleton _) hs01 hs12 hs23
      have hq0_ex : ({vMap u} : Finset (Fin K'.n)) ∈ (zhTetFinset τ_sd).image sOf := by
        rw [hImg_sOf]; simp
      obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := Finset.mem_image.mp hq0_ex
      have hτ_bic : τ_sd ∈ T_bic := by
        refine List.mem_filter.mpr ⟨hτ_mem, decide_eq_true ⟨q₀, hq₀_mem, ?_⟩⟩
        rw [hq₀_eq]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem vMap (Finset.mem_univ u))
      have hy_img : y ∈ ι_sd '' zhSimplexCarrier K_sd.n (zhTetFinset τ_sd) := by
        rw [hSdSimplexImg, hImg_sOf]
        simpa [Set.image_insert_eq, Set.image_singleton] using hy_hull
      rcases hy_img with ⟨w, hw, rfl⟩
      exact ⟨w, ⟨τ_sd, hτ_bic, hw⟩, rfl⟩

    
    have hClosedSimp : ∀ (n : ℕ) (S : Finset (Fin n)), IsClosed (zhSimplexCarrier n S) := by
      intro n S
      have hEqS : zhSimplexCarrier n S =
          ((⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩ {w | ∑ i : Fin n, w i = 1}) ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ S → w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
      rw [hEqS]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hi : i ∉ S
      · have hSetEq : {w : Fin n → ℝ | i ∉ S → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hSetEq]; exact isClosed_eq (continuous_apply i) continuous_const
      · have hSetEq : {w : Fin n → ℝ | i ∉ S → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [hSetEq]; exact isClosed_univ

    have hClosedUnionOfFaces : ∀ (P : Finset (Fin M₁.n) → Prop),
        IsClosed {w : Fin M₁.n → ℝ | ∃ F₁ : Finset (Fin M₁.n),
          P F₁ ∧ w ∈ zhSimplexCarrier M₁.n F₁} := by
      intro P
      have hEq : {w : Fin M₁.n → ℝ | ∃ F₁ : Finset (Fin M₁.n),
          P F₁ ∧ w ∈ zhSimplexCarrier M₁.n F₁} =
        ⋃ F₁ ∈ ({F : Finset (Fin M₁.n) | P F} : Set (Finset (Fin M₁.n))),
          zhSimplexCarrier M₁.n F₁ := by
        ext w; simp
      rw [hEq]
      exact (Set.toFinite _).isClosed_biUnion (fun F₁ _ => hClosedSimp M₁.n F₁)

    have hCl_Tminus : IsClosed T_minus := by
      simpa only [T_minus, fc1tpcTLid, and_assoc] using
        hClosedUnionOfFaces (fun F₁ =>
          M₁.isBdryFace F₁ ∧ ¬ K_sd.isBdryFace (F₁.image emb_v) ∧
          ∀ j ∈ F₁, ∃ z ∈ sOf (emb_v j), σ'_side z = (if false then 1 else -1))

    have hCl_Tplus : IsClosed T_plus := by
      simpa only [T_plus, fc1tpcTLid, and_assoc] using
        hClosedUnionOfFaces (fun F₁ =>
          M₁.isBdryFace F₁ ∧ ¬ K_sd.isBdryFace (F₁.image emb_v) ∧
          ∀ j ∈ F₁, ∃ z ∈ sOf (emb_v j), σ'_side z = (if true then 1 else -1))

    have hCl_Bin1 : IsClosed B_in₁ := by
      simpa only [B_in₁, fc1tpcBIn1, and_assoc] using
        hClosedUnionOfFaces (fun F₁ =>
          M₁.isBdryFace F₁ ∧ K_sd.isBdryFace (F₁.image emb_v))

    have hSimpMono : ∀ {n : ℕ} {S₁ S₂ : Finset (Fin n)}, S₁ ⊆ S₂ →
        zhSimplexCarrier n S₁ ⊆ zhSimplexCarrier n S₂ := by
      intro n S₁ S₂ hsub w ⟨hw0, hw1, hws⟩
      exact ⟨hw0, hw1, fun i hi => hws i (fun h => hi (hsub h))⟩

    have hSimpInterVert : ∀ {n : ℕ} {S₁ S₂ : Finset (Fin n)} {w : Fin n → ℝ},
        w ∈ zhSimplexCarrier n S₁ → w ∈ zhSimplexCarrier n S₂ →
        ∃ j ∈ S₁ ∩ S₂, 0 < w j := by
      intro n S₁ S₂ w hw₁ hw₂
      have hex : ∃ j ∈ S₁, 0 < w j := by
        by_contra hAll
        push_neg at hAll
        have h0 : ∀ j ∈ S₁, w j = 0 := fun j hj => le_antisymm (hAll j hj) (hw₁.1 j)
        have hsum : (∑ j : Fin n, w j) = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ S₁) (fun j _ hj => hw₁.2.2 j hj)]
          exact Finset.sum_eq_zero h0
        linarith [hw₁.2.1]
      rcases hex with ⟨j, hj₁, hpos⟩
      have hj₂ : j ∈ S₂ := by
        by_contra hj_not
        linarith [hw₂.2.2 j hj_not]
      exact ⟨j, Finset.mem_inter.mpr ⟨hj₁, hj₂⟩, hpos⟩

    
    have hListPart : ∀ {α : Type} (L : List α) (p q : α → Bool),
        (L.filter q).length =
          (L.filter (fun x => q x && !p x)).length +
          (L.filter (fun x => q x && p x)).length := by
      intro α L p q
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.filter_cons]
        cases p hd <;> cases q hd <;> simp [ih] <;> omega

    have hPmapVal : ∀ {α : Type} (P : α → Prop) (L : List α) (hp : ∀ x ∈ L, P x),
        (L.pmap Subtype.mk hp).map Subtype.val = L := by
      intro α P L hp
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.pmap, List.map_cons]
        congr 1
        exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))

    have hM1FilterLen : ∀ F₁ : Finset (Fin M₁.n),
        (M₁.tets.filter (fun τ_M => decide (F₁ ⊆ zhTetFinset τ_M))).length =
        (T_cut_raw.filter (fun τ_sd => decide (F₁.image emb_v ⊆ zhTetFinset τ_sd))).length := by
      intro F₁
      dsimp only [M₁, fc1tpcCutMan3]
      rw [List.filter_map, List.length_map]
      have hAttachVal : T_cut_raw.attach.map Subtype.val = T_cut_raw := by
        dsimp only [List.attach, List.attachWith]
        exact hPmapVal _ T_cut_raw _
      conv_rhs => rw [← hAttachVal, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun ⟨τ_sd, hτ⟩ _ => ?_
      dsimp only [Function.comp_apply]
      have h := List.mem_filter.mp hτ
      have h_mem : τ_sd ∈ K_sd.tets := h.1
      have h_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := of_decide_eq_true h.2
      let x₀ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.1, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩
      let x₁ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.1, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩
      let x₂ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.2.1, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩
      let x₃ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_sd.2.2.2, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩
      let τ_M := (r x₀, r x₁, r x₂, r x₃)
      have hImg : (zhTetFinset τ_M).image emb_v = zhTetFinset τ_sd := by
        dsimp only [τ_M]; rw [zhTetFinset]
        simp only [Finset.image_insert, Finset.image_singleton, hemb_v_r]; rfl
      change decide (F₁ ⊆ zhTetFinset τ_M) = decide (F₁.image emb_v ⊆ zhTetFinset τ_sd)
      simp only [← hImg, Finset.image_subset_image_iff hemb_v_inj]

    have hCountSplit : ∀ F₁ : Finset (Fin M₁.n),
        let F_sd := F₁.image emb_v
        (K_sd.tets.filter (fun τ_sd => decide (F_sd ⊆ zhTetFinset τ_sd))).length =
          (T_bic.filter (fun τ_sd => decide (F_sd ⊆ zhTetFinset τ_sd))).length +
          (M₁.tets.filter (fun τ_M => decide (F₁ ⊆ zhTetFinset τ_M))).length := by
      intro F₁
      dsimp only
      rw [hM1FilterLen F₁]
      dsimp only [T_bic, T_cut_raw, fc1tpcCutTetsRaw]
      rw [List.filter_filter, List.filter_filter]
      have hNotCut : ∀ τ_sd : Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n,
          (!decide (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ Finset.univ.image vMap))) =
          decide (∃ p ∈ zhTetFinset τ_sd, sOf p ⊆ C'₁) := by
        intro τ_sd
        change (!decide (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁))) =
          decide (∃ p ∈ zhTetFinset τ_sd, sOf p ⊆ C'₁)
        by_cases h : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁)
        · have hnot : ¬ ∃ p ∈ zhTetFinset τ_sd, sOf p ⊆ C'₁ := by push_neg; exact h
          rw [decide_eq_true h, decide_eq_false hnot]; rfl
        · have hex : ∃ p ∈ zhTetFinset τ_sd, sOf p ⊆ C'₁ := by push_neg at h; exact h
          rw [decide_eq_false h, decide_eq_true hex]; rfl
      have hBicEq : K_sd.tets.filter
          (fun a => decide (F₁.image emb_v ⊆ zhTetFinset a) &&
            decide (∃ p ∈ zhTetFinset a, sOf p ⊆ C'₁)) =
        K_sd.tets.filter
          (fun a => decide (F₁.image emb_v ⊆ zhTetFinset a) &&
            (!decide (∀ p ∈ zhTetFinset a, ¬ (sOf p ⊆ Finset.univ.image vMap)))) :=
        List.filter_congr fun a _ => by rw [hNotCut a]
      rw [hBicEq]
      exact hListPart K_sd.tets
        (fun τ_sd => decide (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ Finset.univ.image vMap)))
        (fun τ_sd => decide (F₁.image emb_v ⊆ zhTetFinset τ_sd))

    
    have hDisjNoBic : ∀ q : Fin K_sd.n, sOf q ∩ C'₁ = ∅ →
        ∀ τ_sd ∈ K_sd.tets, q ∈ zhTetFinset τ_sd →
        ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := by
      intro q hq_disj τ_sd hτ_mem hq_in p hp_in hp_sub
      obtain ⟨z_p, hz_p⟩ := (hsOf_props p).1
      have hp_inter : (sOf p ∩ C'₁).Nonempty := ⟨z_p, Finset.mem_inter.mpr ⟨hz_p, hp_sub hz_p⟩⟩
      obtain ⟨_, q₀, q₁, q₂, q₃, _, hτ_set, hcard0, hs01, hs12, hs23, _⟩ :=
        (hFlag_fwd τ_sd hτ_mem).2 ⟨p, hp_in, hp_inter⟩
      have hs0_sub : ∀ x ∈ zhTetFinset τ_sd, sOf q₀ ⊆ sOf x := by
        intro x hx
        rw [hτ_set] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Finset.Subset.rfl
        · exact hs01.subset
        · exact hs01.subset.trans hs12.subset
        · exact hs01.subset.trans (hs12.subset.trans hs23.subset)
      obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hcard0
      have hz₀_q : z₀ ∈ sOf q := hs0_sub q hq_in (hz₀_eq ▸ Finset.mem_singleton_self z₀)
      have hz₀_C : z₀ ∈ C'₁ := (hs0_sub p hp_in |>.trans hp_sub) (hz₀_eq ▸ Finset.mem_singleton_self z₀)
      have hz₀_inter : z₀ ∈ sOf q ∩ C'₁ := Finset.mem_inter.mpr ⟨hz₀_q, hz₀_C⟩
      rw [hq_disj] at hz₀_inter
      exact Finset.notMem_empty z₀ hz₀_inter

    have hDisj_Pcut : ∀ q : Fin K_sd.n, sOf q ∩ C'₁ = ∅ → P_cut q := by
      intro q hq_disj
      obtain ⟨τ_sd, hτ_mem, hq_in⟩ := hMan_sd.2.2.2.1 q
      exact ⟨τ_sd, hτ_mem, hDisjNoBic q hq_disj τ_sd hτ_mem hq_in, hq_in⟩

    have hBdryK'_disj_C : ∀ f : Finset (Fin K'.n), K'.isBdryFace f → ∀ z ∈ f, z ∉ C'₁ := by
      intro f hf z hz hz_C
      have hpos : 0 < (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
        rw [hf.2]; decide
      obtain ⟨t_f, ht_f_filt⟩ := List.exists_mem_of_length_pos hpos
      have ht_f_mem : t_f ∈ K'.tets := (List.mem_filter.mp ht_f_filt).1
      have hf_sub : f ⊆ zhTetFinset t_f := of_decide_eq_true (List.mem_filter.mp ht_f_filt).2
      have ht_inter : (zhTetFinset t_f ∩ C'₁).Nonempty :=
        ⟨z, Finset.mem_inter.mpr ⟨hf_sub hz, hz_C⟩⟩
      exact hDisj_bdry t_f ht_f_mem ht_inter z (hf_sub hz) f hf hz

    have hBdrySd_vert : ∀ F : Finset (Fin K_sd.n), K_sd.isBdryFace F →
        ∀ q ∈ F, (sOf q).card = 1 ∧ sOf q ∩ C'₁ = ∅ := by
      intro F hF q hq
      obtain ⟨f, hf_bdry, hImg⟩ := (hBdry_sd F).mp hF
      have hs_mem : sOf q ∈ f.image (fun z => ({z} : Finset (Fin K'.n))) := by
        rw [← hImg]; exact Finset.mem_image_of_mem sOf hq
      rcases Finset.mem_image.mp hs_mem with ⟨z, hz_f, hz_eq⟩
      refine ⟨by rw [← hz_eq]; simp, ?_⟩
      rw [← hz_eq]
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact hBdryK'_disj_C f hf_bdry x hz_f

    have hLiftBdrySd : ∀ F : Finset (Fin K_sd.n), K_sd.isBdryFace F →
        ∃ F₁ : Finset (Fin M₁.n), F₁.image emb_v = F ∧ M₁.isBdryFace F₁ := by
      intro F hF
      have hq_cut : ∀ q ∈ F, P_cut q := fun q hq => hDisj_Pcut q (hBdrySd_vert F hF q hq).2
      let F₁ : Finset (Fin M₁.n) := F.attach.image (fun x => r ⟨x.1, hq_cut x.1 x.2⟩)
      have hF1_img : F₁.image emb_v = F := by
        ext q
        simp only [F₁, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨j, ⟨a, ha, rfl⟩, rfl⟩
          rw [hemb_v_r]; exact ha
        · intro hq
          exact ⟨r ⟨q, hq_cut q hq⟩, ⟨q, hq, rfl⟩, hemb_v_r _⟩
      have hF1_card : F₁.card = 3 := by
        have hcard_eq := Finset.card_image_of_injective F₁ hemb_v_inj
        rw [hF1_img, hF.1] at hcard_eq
        exact hcard_eq.symm
      have hBicZero : (T_bic.filter (fun τ_sd => decide (F ⊆ zhTetFinset τ_sd))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro τ_sd hτ_bic hF_sub_dec
        have hF_sub : F ⊆ zhTetFinset τ_sd := of_decide_eq_true hF_sub_dec
        have hF_ne : F.Nonempty := Finset.card_pos.mp (by rw [hF.1]; decide)
        obtain ⟨q₀, hq₀_F⟩ := hF_ne
        obtain ⟨hτ_mem, hτ_ex_dec⟩ := List.mem_filter.mp hτ_bic
        obtain ⟨p, hp_in, hp_sub⟩ := of_decide_eq_true hτ_ex_dec
        exact hDisjNoBic q₀ (hBdrySd_vert F hF q₀ hq₀_F).2 τ_sd hτ_mem (hF_sub hq₀_F) p hp_in hp_sub
      have hSplit := hCountSplit F₁
      dsimp only at hSplit
      rw [hF1_img, hF.2, hBicZero] at hSplit
      exact ⟨F₁, hF1_img, hF1_card, by omega⟩

    
    let IsLidFaceSd (F_sd : Finset (Fin K_sd.n)) : Prop :=
      ∃ (u : Fin N₂) (w : Fin K'.n) (s₂ : Finset (Fin K'.n))
        (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t ∈ K'.tets ∧ w ∉ C'₁ ∧
        ({vMap u, w} : Finset (Fin K'.n)) ⊂ s₂ ∧ s₂ ⊂ zhTetFinset t ∧
        F_sd.image sOf = ({{vMap u, w}, s₂, zhTetFinset t} : Finset (Finset (Fin K'.n)))

    have hMakeLidFace : ∀ (u : Fin N₂) (w : Fin K'.n) (s₂ : Finset (Fin K'.n))
        (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t ∈ K'.tets → w ∉ C'₁ →
        ({vMap u, w} : Finset (Fin K'.n)) ⊂ s₂ → s₂ ⊂ zhTetFinset t →
        ∃ F₁ : Finset (Fin M₁.n),
          M₁.isBdryFace F₁ ∧
          ¬ K_sd.isBdryFace (F₁.image emb_v) ∧
          ((F₁.image emb_v).image sOf =
            ({{vMap u, w}, s₂, zhTetFinset t} : Finset (Finset (Fin K'.n)))) := by
      intro u w s₂ t ht_mem hw_notC hs12 hs23
      have hv_C : vMap u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
      have hvu_ne_w : vMap u ≠ w := fun hEq => hw_notC (hEq ▸ hv_C)
      have hv_in_t : vMap u ∈ zhTetFinset t :=
        (hs12.subset.trans hs23.subset) (by simp)
      have ht_inter : (zhTetFinset t ∩ C'₁).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨hv_in_t, hv_C⟩⟩
      have hs01_u : ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, w} := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨by intro x hx; simp at hx ⊢; left; exact hx, ?_⟩
        intro hEq
        have hw_in : w ∈ ({vMap u} : Finset (Fin K'.n)) := by rw [hEq]; simp
        exact hvu_ne_w (Finset.mem_singleton.mp hw_in).symm
      have hs01_w : ({w} : Finset (Fin K'.n)) ⊂ {vMap u, w} := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨by intro x hx; simp at hx ⊢; right; exact hx, ?_⟩
        intro hEq
        have hv_in : vMap u ∈ ({w} : Finset (Fin K'.n)) := by rw [hEq]; simp
        exact hvu_ne_w (Finset.mem_singleton.mp hv_in)
      obtain ⟨τ_bic, hτ_bic_mem, hImg_bic⟩ :=
        hFlag_bwd t ht_mem ht_inter {vMap u} {vMap u, w} s₂ (Finset.card_singleton _) hs01_u hs12 hs23
      obtain ⟨τ_cut, hτ_cut_mem, hImg_cut⟩ :=
        hFlag_bwd t ht_mem ht_inter {w} {vMap u, w} s₂ (Finset.card_singleton _) hs01_w hs12 hs23
      have hτ_in_bic : τ_bic ∈ T_bic := by
        have hex0 : ({vMap u} : Finset (Fin K'.n)) ∈ (zhTetFinset τ_bic).image sOf := by
          rw [hImg_bic]; simp
        rcases Finset.mem_image.mp hex0 with ⟨q₀, hq₀_in, hq₀_eq⟩
        refine List.mem_filter.mpr ⟨hτ_bic_mem, decide_eq_true ⟨q₀, hq₀_in, ?_⟩⟩
        rw [hq₀_eq]; exact Finset.singleton_subset_iff.mpr hv_C
      have hτ_cut_prop : ∀ p ∈ zhTetFinset τ_cut, ¬ (sOf p ⊆ C'₁) := by
        intro p hp_in hp_sub
        have hs_mem : sOf p ∈ ({{w}, {vMap u, w}, s₂, zhTetFinset t} : Finset _) := by
          rw [← hImg_cut]; exact Finset.mem_image_of_mem sOf hp_in
        have hw_in_p : w ∈ sOf p := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
          rcases hs_mem with hEq | hEq | hEq | hEq
          · rw [hEq]; simp
          · rw [hEq]; simp
          · rw [hEq]; exact hs12.subset (by simp)
          · rw [hEq]; exact (hs12.subset.trans hs23.subset) (by simp)
        exact hw_notC (hp_sub hw_in_p)
      have hτ_in_cut : τ_cut ∈ T_cut_raw :=
        List.mem_filter.mpr ⟨hτ_cut_mem, decide_eq_true hτ_cut_prop⟩
      have hex1 : ({vMap u, w} : Finset (Fin K'.n)) ∈ (zhTetFinset τ_cut).image sOf := by
        rw [hImg_cut]; simp
      have hex2 : s₂ ∈ (zhTetFinset τ_cut).image sOf := by
        rw [hImg_cut]; simp
      have hex3 : zhTetFinset t ∈ (zhTetFinset τ_cut).image sOf := by
        rw [hImg_cut]; simp
      rcases Finset.mem_image.mp hex1 with ⟨q₁, hq₁_in, hq₁_eq⟩
      rcases Finset.mem_image.mp hex2 with ⟨q₂, hq₂_in, hq₂_eq⟩
      rcases Finset.mem_image.mp hex3 with ⟨q₃, hq₃_in, hq₃_eq⟩
      let x₁ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨q₁, τ_cut, hτ_cut_mem, hτ_cut_prop, hq₁_in⟩
      let x₂ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨q₂, τ_cut, hτ_cut_mem, hτ_cut_prop, hq₂_in⟩
      let x₃ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨q₃, τ_cut, hτ_cut_mem, hτ_cut_prop, hq₃_in⟩
      let F₁ : Finset (Fin M₁.n) := {r x₁, r x₂, r x₃}
      let F_sd : Finset (Fin K_sd.n) := {q₁, q₂, q₃}
      have hF1_img : F₁.image emb_v = F_sd := by
        dsimp only [F₁, F_sd]
        simp only [Finset.image_insert, Finset.image_singleton, hemb_v_r]
        rfl
      have hFsd_sOf : F_sd.image sOf = ({{vMap u, w}, s₂, zhTetFinset t} : Finset _) := by
        dsimp only [F_sd]
        simp only [Finset.image_insert, Finset.image_singleton, hq₁_eq, hq₂_eq, hq₃_eq]
      have hc1 : ({vMap u, w} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hvu_ne_w
      have hc3 : (zhTetFinset t).card = 4 := hMan_K'.2.2.1 t ht_mem
      have hlt12 : 2 < s₂.card := hc1 ▸ Finset.card_lt_card hs12
      have hlt23 : s₂.card < 4 := hc3 ▸ Finset.card_lt_card hs23
      have hc2 : s₂.card = 3 := by omega
      have h3_card : ({{vMap u, w}, s₂, zhTetFinset t} : Finset (Finset (Fin K'.n))).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · intro hEq; have := congrArg Finset.card (Finset.mem_singleton.mp hEq); omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hEq | hEq) <;> { have := congrArg Finset.card hEq; omega }
      have hFsd_card : F_sd.card = 3 := by
        have hEq := Finset.card_image_of_injective F_sd hsOf_inj
        rw [hFsd_sOf, h3_card] at hEq
        exact hEq.symm
      have hF1_card : F₁.card = 3 := by
        have hEq := Finset.card_image_of_injective F₁ hemb_v_inj
        rw [hF1_img, hFsd_card] at hEq
        exact hEq.symm
      have hFsd_sub_cut : F_sd ⊆ zhTetFinset τ_cut := by
        intro q hq
        simp only [F_sd, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      have hFsd_sub_bic : F_sd ⊆ zhTetFinset τ_bic := by
        intro q hq
        have hs_mem : sOf q ∈ (zhTetFinset τ_bic).image sOf := by
          rw [hImg_bic]
          have hs_f : sOf q ∈ ({{vMap u, w}, s₂, zhTetFinset t} : Finset _) := by
            rw [← hFsd_sOf]; exact Finset.mem_image_of_mem sOf hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs_f ⊢
          tauto
        rcases Finset.mem_image.mp hs_mem with ⟨p, hp_in, hp_eq⟩
        exact hsOf_inj hp_eq ▸ hp_in
      have hPos_bic : 0 < (T_bic.filter (fun τ => decide (F_sd ⊆ zhTetFinset τ))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hτ_in_bic, decide_eq_true hFsd_sub_bic⟩)
      have hPos_cut : 0 < (M₁.tets.filter (fun τ => decide (F₁ ⊆ zhTetFinset τ))).length := by
        rw [hM1FilterLen F₁, hF1_img]
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hτ_in_cut, decide_eq_true hFsd_sub_cut⟩)
      have hKsd_12 := hMan_sd.2.2.2.2.1 F_sd hFsd_card ⟨τ_cut, hτ_cut_mem, hFsd_sub_cut⟩
      have hSplit := hCountSplit F₁
      dsimp only at hSplit
      rw [hF1_img] at hSplit
      have hCnt_M1 : (M₁.tets.filter (fun τ => decide (F₁ ⊆ zhTetFinset τ))).length = 1 := by
        rcases hKsd_12 with h1 | h2 <;> omega
      have hCnt_Ksd : (K_sd.tets.filter (fun τ => decide (F_sd ⊆ zhTetFinset τ))).length = 2 := by
        rcases hKsd_12 with h1 | h2 <;> omega
      refine ⟨F₁, ⟨hF1_card, hCnt_M1⟩, ?_, ?_⟩
      · rw [hF1_img]; intro hBdry; linarith [hBdry.2]
      · rw [hF1_img]; exact hFsd_sOf

    have hBdryM1_notSd_imp_lid : ∀ F₁ : Finset (Fin M₁.n),
        M₁.isBdryFace F₁ → ¬ K_sd.isBdryFace (F₁.image emb_v) →
        IsLidFaceSd (F₁.image emb_v) := by
      intro F₁ hF1_bdry hNotSd
      set F_sd := F₁.image emb_v
      have hFsd_card : F_sd.card = 3 := by
        rw [Finset.card_image_of_injective F₁ hemb_v_inj, hF1_bdry.1]
      have hPos_cut : 0 < (T_cut_raw.filter (fun τ_sd => decide (F_sd ⊆ zhTetFinset τ_sd))).length := by
        rw [← hM1FilterLen F₁, hF1_bdry.2]; decide
      obtain ⟨τ_cut, hτ_cut_filt⟩ := List.exists_mem_of_length_pos hPos_cut
      have hτ_cut_raw : τ_cut ∈ T_cut_raw := (List.mem_filter.mp hτ_cut_filt).1
      have hFsd_sub_cut : F_sd ⊆ zhTetFinset τ_cut := of_decide_eq_true (List.mem_filter.mp hτ_cut_filt).2
      have hτ_cut_mem : τ_cut ∈ K_sd.tets := (List.mem_filter.mp hτ_cut_raw).1
      have hτ_cut_prop : ∀ p ∈ zhTetFinset τ_cut, ¬ (sOf p ⊆ C'₁) :=
        of_decide_eq_true (List.mem_filter.mp hτ_cut_raw).2
      have hKsd_12 := hMan_sd.2.2.2.2.1 F_sd hFsd_card ⟨τ_cut, hτ_cut_mem, hFsd_sub_cut⟩
      have hKsd_ne1 : (K_sd.tets.filter (fun τ_sd => decide (F_sd ⊆ zhTetFinset τ_sd))).length ≠ 1 :=
        fun h1 => hNotSd ⟨hFsd_card, h1⟩
      have hKsd_eq2 : (K_sd.tets.filter (fun τ_sd => decide (F_sd ⊆ zhTetFinset τ_sd))).length = 2 := by
        rcases hKsd_12 with h1 | h2
        · exact False.elim (hKsd_ne1 h1)
        · exact h2
      have hSplit := hCountSplit F₁
      change (K_sd.tets.filter (fun τ_sd => decide (F_sd ⊆ zhTetFinset τ_sd))).length =
        (T_bic.filter (fun τ_sd => decide (F_sd ⊆ zhTetFinset τ_sd))).length +
        (M₁.tets.filter (fun τ_M => decide (F₁ ⊆ zhTetFinset τ_M))).length at hSplit
      have hPos_bic : 0 < (T_bic.filter (fun τ_sd => decide (F_sd ⊆ zhTetFinset τ_sd))).length := by
        have hM1_eq1 := hF1_bdry.2
        omega
      obtain ⟨τ_bic, hτ_bic_filt⟩ := List.exists_mem_of_length_pos hPos_bic
      have hτ_bic_in : τ_bic ∈ T_bic := (List.mem_filter.mp hτ_bic_filt).1
      have hFsd_sub_bic : F_sd ⊆ zhTetFinset τ_bic := of_decide_eq_true (List.mem_filter.mp hτ_bic_filt).2
      obtain ⟨hτ_bic_mem, hτ_bic_dec⟩ := List.mem_filter.mp hτ_bic_in
      obtain ⟨p, hp_in, hp_sub⟩ := of_decide_eq_true hτ_bic_dec
      obtain ⟨z_p, hz_p⟩ := (hsOf_props p).1
      have hp_inter : (sOf p ∩ C'₁).Nonempty := ⟨z_p, Finset.mem_inter.mpr ⟨hz_p, hp_sub hz_p⟩⟩
      obtain ⟨t, q₀, q₁, q₂, q₃, ht_mem, hτ_set, hcard0, hs01, hs12, hs23, hs3⟩ :=
        (hFlag_fwd τ_bic hτ_bic_mem).2 ⟨p, hp_in, hp_inter⟩
      have hs0_sub_p : sOf q₀ ⊆ sOf p := by
        rw [hτ_set] at hp_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
        rcases hp_in with rfl | rfl | rfl | rfl
        · exact Finset.Subset.rfl
        · exact hs01.subset
        · exact hs01.subset.trans hs12.subset
        · exact hs01.subset.trans (hs12.subset.trans hs23.subset)
      have hs0_sub_C : sOf q₀ ⊆ C'₁ := hs0_sub_p.trans hp_sub
      obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hcard0
      have hv₀_C : v₀ ∈ C'₁ := hs0_sub_C (hv₀_eq ▸ Finset.mem_singleton_self v₀)
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv₀_C
      have hq0_not_Fsd : q₀ ∉ F_sd := fun hq0_in =>
        hτ_cut_prop q₀ (hFsd_sub_cut hq0_in) hs0_sub_C
      have hFsd_sub_123 : F_sd ⊆ ({q₁, q₂, q₃} : Finset (Fin K_sd.n)) := by
        intro x hx
        have hx_bic := hFsd_sub_bic hx
        rw [hτ_set] at hx_bic
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_bic ⊢
        rcases hx_bic with rfl | h1 | h2 | h3
        · exact False.elim (hq0_not_Fsd hx)
        · left; exact h1
        · right; left; exact h2
        · right; right; exact h3
      have h123_card_le : ({q₁, q₂, q₃} : Finset (Fin K_sd.n)).card ≤ 3 := by
        have hc1 := Finset.card_insert_le q₁ ({q₂, q₃} : Finset (Fin K_sd.n))
        have hc2 := Finset.card_insert_le q₂ ({q₃} : Finset (Fin K_sd.n))
        simp only [Finset.card_singleton] at hc2
        omega
      have hFsd_eq : F_sd = ({q₁, q₂, q₃} : Finset (Fin K_sd.n)) :=
        Finset.eq_of_subset_of_card_le hFsd_sub_123 (by omega)
      have hlt01 := Finset.card_lt_card hs01
      have hlt12 := Finset.card_lt_card hs12
      have hlt23 := Finset.card_lt_card hs23
      have hc3 : (sOf q₃).card = 4 := by rw [hs3]; exact hMan_K'.2.2.1 t ht_mem
      have hcard1 : (sOf q₁).card = 2 := by omega
      have hq1_in_cut : q₁ ∈ zhTetFinset τ_cut :=
        hFsd_sub_cut (by rw [hFsd_eq]; simp)
      have hq1_not_C : ¬ (sOf q₁ ⊆ C'₁) := hτ_cut_prop q₁ hq1_in_cut
      obtain ⟨w, hw_in_q1, hw_notC⟩ := Finset.not_subset.mp hq1_not_C
      have hv_in_q1 : vMap u ∈ sOf q₁ := hs01.subset (hv₀_eq ▸ Finset.mem_singleton_self _)
      have hvu_ne_w : vMap u ≠ w := fun hEq =>
        hw_notC (hEq ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u))
      have hvw_sub : ({vMap u, w} : Finset (Fin K'.n)) ⊆ sOf q₁ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hvw_card : ({vMap u, w} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hvu_ne_w
      have hs1_eq : sOf q₁ = {vMap u, w} :=
        (Finset.eq_of_subset_of_card_le hvw_sub (by omega)).symm
      refine ⟨u, w, sOf q₂, t, ht_mem, hw_notC, hs1_eq ▸ hs12, hs3 ▸ hs23, ?_⟩
      rw [hFsd_eq]
      simp only [Finset.image_insert, Finset.image_singleton, hs1_eq, hs3]

    
    have hBdrySplit : M₁.bdryCarrier = T_minus ∪ T_plus ∪ B_in₁ := by
      ext w_M
      constructor
      · rintro ⟨F₁, hF₁_bdry, hw_M⟩
        by_cases hSdBdry : K_sd.isBdryFace (F₁.image emb_v)
        · exact Or.inr ⟨F₁, hF₁_bdry, hSdBdry, hw_M⟩
        · obtain ⟨u, w, s₂, t, ht_mem, hw_notC, hs12, hs23, hImg_sOf⟩ :=
            hBdryM1_notSd_imp_lid F₁ hF₁_bdry hSdBdry
          have hv_in_t : vMap u ∈ zhTetFinset t :=
            (hs12.subset.trans hs23.subset) (by simp)
          have ht_inter : (zhTetFinset t ∩ C'₁).Nonempty :=
            ⟨vMap u, Finset.mem_inter.mpr ⟨hv_in_t, Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩⟩
          have hw_in_t : w ∈ zhTetFinset t :=
            (hs12.subset.trans hs23.subset) (by simp)
          have hw_in_all : ∀ j ∈ F₁, w ∈ sOf (emb_v j) := by
            intro j hj
            have hs_mem : sOf (emb_v j) ∈ ({{vMap u, w}, s₂, zhTetFinset t} : Finset _) := by
              rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf (Finset.mem_image_of_mem emb_v hj)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
            rcases hs_mem with hEq | hEq | hEq
            · rw [hEq]; simp
            · rw [hEq]; exact hs12.subset (by simp)
            · rw [hEq]; exact hw_in_t
          rcases hSide_pm t ht_mem ht_inter w hw_in_t hw_notC with hw_neg | hw_pos
          · exact Or.inl (Or.inl ⟨F₁, hF₁_bdry, hSdBdry,
              fun j hj => ⟨w, hw_in_all j hj, hw_neg⟩, hw_M⟩)
          · exact Or.inl (Or.inr ⟨F₁, hF₁_bdry, hSdBdry,
              fun j hj => ⟨w, hw_in_all j hj, hw_pos⟩, hw_M⟩)
      · rintro ((⟨F₁, hF₁, _, _, hw_M⟩ | ⟨F₁, hF₁, _, _, hw_M⟩) | ⟨F₁, hF₁, _, hw_M⟩) <;>
          exact ⟨F₁, hF₁, hw_M⟩

    have hDisj_minus_plus : Disjoint T_minus T_plus := by
      refine Set.disjoint_left.mpr fun w_M hw_minus hw_plus => ?_
      rcases hw_minus with ⟨F₁, hF₁_bdry, hF₁_notSd, hF₁_sgn, hw₁⟩
      rcases hw_plus with ⟨F₂, _, _, hF₂_sgn, hw₂⟩
      obtain ⟨j₀, hj₀_inter, _⟩ := hSimpInterVert hw₁ hw₂
      obtain ⟨hj₀_1, hj₀_2⟩ := Finset.mem_inter.mp hj₀_inter
      obtain ⟨u, w, s₂, t, _, _, hs12, hs23, hImg_sOf⟩ :=
        hBdryM1_notSd_imp_lid F₁ hF₁_bdry hF₁_notSd
      have hs_mem : sOf (emb_v j₀) ∈ ({{vMap u, w}, s₂, zhTetFinset t} : Finset _) := by
        rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf (Finset.mem_image_of_mem emb_v hj₀_1)
      have hv_in_j0 : vMap u ∈ sOf (emb_v j₀) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
        rcases hs_mem with hEq | hEq | hEq
        · rw [hEq]; simp
        · rw [hEq]; exact hs12.subset (by simp)
        · rw [hEq]; exact (hs12.subset.trans hs23.subset) (by simp)
      obtain ⟨t_q, ht_q_mem, ht_q_sub⟩ := (hsOf_props (emb_v j₀)).2.1
      have ht_q_inter : (zhTetFinset t_q ∩ C'₁).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨ht_q_sub hv_in_j0,
          Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩⟩
      obtain ⟨z₁, hz₁_in, hz₁_sgn⟩ := hF₁_sgn j₀ hj₀_1
      obtain ⟨z₂, hz₂_in, hz₂_sgn⟩ := hF₂_sgn j₀ hj₀_2
      exact hNoMix t_q ht_q_mem ht_q_inter
        ⟨⟨z₁, ht_q_sub hz₁_in, hz₁_sgn⟩, ⟨z₂, ht_q_sub hz₂_in, hz₂_sgn⟩⟩

    have hDisj_lid_Bin : ∀ posSide : Bool,
        Disjoint (fc1tpcTLid K' σ'_side vMap K_sd sOf posSide) B_in₁ := by
      intro posSide
      refine Set.disjoint_left.mpr fun w_M hw_lid hw_bin => ?_
      rcases hw_lid with ⟨F₁, hF₁_bdry, hF₁_notSd, _, hw₁⟩
      rcases hw_bin with ⟨F₂, _, hF₂_sd, hw₂⟩
      obtain ⟨j₀, hj₀_inter, _⟩ := hSimpInterVert hw₁ hw₂
      obtain ⟨hj₀_1, hj₀_2⟩ := Finset.mem_inter.mp hj₀_inter
      have hc1 : (sOf (emb_v j₀)).card = 1 :=
        (hBdrySd_vert (F₂.image emb_v) hF₂_sd (emb_v j₀) (Finset.mem_image_of_mem emb_v hj₀_2)).1
      obtain ⟨u, w, s₂, t, _, hw_notC, hs12, hs23, hImg_sOf⟩ :=
        hBdryM1_notSd_imp_lid F₁ hF₁_bdry hF₁_notSd
      have hvu_ne_w : vMap u ≠ w := fun hEq =>
        hw_notC (hEq ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u))
      have hs_mem : sOf (emb_v j₀) ∈ ({{vMap u, w}, s₂, zhTetFinset t} : Finset _) := by
        rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf (Finset.mem_image_of_mem emb_v hj₀_1)
      have hvw_sub : ({vMap u, w} : Finset (Fin K'.n)) ⊆ sOf (emb_v j₀) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
        rcases hs_mem with hEq | hEq | hEq
        · rw [hEq]
        · rw [hEq]; exact hs12.subset
        · rw [hEq]; exact hs12.subset.trans hs23.subset
      have hc_ge2 : 2 ≤ (sOf (emb_v j₀)).card := by
        have h := Finset.card_le_card hvw_sub
        rw [Finset.card_pair hvu_ne_w] at h
        exact h
      omega

    
    have hImg_TLid : ∀ posSide : Bool,
        ι₁ '' fc1tpcTLid K' σ'_side vMap K_sd sOf posSide =
        fc1tDualLidSet K' ι_K' σ'_side vMap posSide := by
      intro posSide
      let sgn : ℤ := if posSide then 1 else -1
      have hsgn_ne0 : sgn ≠ 0 := by cases posSide <;> decide
      ext x
      constructor
      · rintro ⟨w_M, ⟨F₁, hF₁_bdry, hF₁_notSd, hF₁_sgn, hw_M⟩, rfl⟩
        obtain ⟨u, w, s₂, t, ht_mem, hw_notC, hs12, hs23, hImg_sOf⟩ :=
          hBdryM1_notSd_imp_lid F₁ hF₁_bdry hF₁_notSd
        have hex_vw : ({vMap u, w} : Finset (Fin K'.n)) ∈ (F₁.image emb_v).image sOf := by
          rw [hImg_sOf]; simp
        rcases Finset.mem_image.mp hex_vw with ⟨q₁, hq₁_in, hq₁_eq⟩
        rcases Finset.mem_image.mp hq₁_in with ⟨j₁, hj₁_in, hj₁_eq⟩
        obtain ⟨z, hz_in, hz_sgn⟩ := hF₁_sgn j₁ hj₁_in
        rw [show (r.symm j₁).1 = emb_v j₁ from rfl, hj₁_eq, hq₁_eq] at hz_in
        have hw_sgn : σ'_side w = sgn := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
          rcases hz_in with rfl | rfl
          · have hv0 : σ'_side (vMap u) = 0 :=
              (hSide_zero (vMap u)).mpr (Finset.mem_image_of_mem vMap (Finset.mem_univ u))
            exact False.elim (hsgn_ne0 (hz_sgn.symm.trans hv0))
          · exact hz_sgn
        have hz_simp : emb_M w_M ∈ zhSimplexCarrier K_sd.n (F₁.image emb_v) := by
          rw [← hemb_M_simplex F₁]; exact ⟨w_M, hw_M, rfl⟩
        have hy_hull : ι_sd (emb_M w_M) ∈ convexHull ℝ ({simpBarycenter K'.n {vMap u, w},
            simpBarycenter K'.n s₂, simpBarycenter K'.n (zhTetFinset t)} : Set (Fin K'.n → ℝ)) := by
          have h1 : ι_sd (emb_M w_M) ∈ ι_sd '' zhSimplexCarrier K_sd.n (F₁.image emb_v) :=
            ⟨emb_M w_M, hz_simp, rfl⟩
          rw [hSdSimplexImg, hImg_sOf] at h1
          simpa [Set.image_insert_eq, Set.image_singleton] using h1
        exact ⟨u, w, s₂, t, ht_mem, hw_sgn, hs12, hs23, ⟨ι_sd (emb_M w_M), hy_hull, rfl⟩⟩
      · rintro ⟨u, w, s₂, t, ht_mem, hw_sgn, hs12, hs23, ⟨y, hy_hull, rfl⟩⟩
        have hw_notC : w ∉ C'₁ := fun hw_C =>
          hsgn_ne0 (hw_sgn.symm.trans ((hSide_zero w).mpr hw_C))
        obtain ⟨F₁, hF₁_bdry, hF₁_notSd, hImg_sOf⟩ :=
          hMakeLidFace u w s₂ t ht_mem hw_notC hs12 hs23
        have hy_img : y ∈ ι_sd '' zhSimplexCarrier K_sd.n (F₁.image emb_v) := by
          rw [hSdSimplexImg, hImg_sOf]
          simpa [Set.image_insert_eq, Set.image_singleton] using hy_hull
        rcases hy_img with ⟨z_sd, hz_sd, rfl⟩
        rw [← hemb_M_simplex F₁] at hz_sd
        rcases hz_sd with ⟨w_M, hw_M, rfl⟩
        have hw_in_all : ∀ j ∈ F₁, w ∈ sOf (emb_v j) := by
          intro j hj
          have hs_mem : sOf (emb_v j) ∈ ({{vMap u, w}, s₂, zhTetFinset t} : Finset _) := by
            rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf (Finset.mem_image_of_mem emb_v hj)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
          rcases hs_mem with hEq | hEq | hEq
          · rw [hEq]; simp
          · rw [hEq]; exact hs12.subset (by simp)
          · rw [hEq]; exact (hs12.subset.trans hs23.subset) (by simp)
        refine ⟨w_M, ⟨F₁, hF₁_bdry, hF₁_notSd, ?_, hw_M⟩, rfl⟩
        intro j hj
        exact ⟨w, hw_in_all j hj, hw_sgn⟩

    
    have hBarySing : ∀ z : Fin K'.n, simpBarycenter K'.n {z} = Pi.single z (1 : ℝ) := by
      intro z; ext i
      by_cases h : i = z <;> simp [simpBarycenter, Pi.single_apply, h]

    have hSdSimpSingEq : ∀ (F_sd : Finset (Fin K_sd.n)) (f : Finset (Fin K'.n)),
        F_sd.image sOf = f.image (fun z => ({z} : Finset (Fin K'.n))) →
        ι_sd '' zhSimplexCarrier K_sd.n F_sd = zhSimplexCarrier K'.n f := by
      intro F_sd f hImg
      rw [hSdSimplexImg F_sd, hImg, hSimpEqHull K'.n f]
      congr 1
      ext v
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨s, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, (hBarySing z).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨{z}, ⟨z, hz, rfl⟩, hBarySing z⟩

    have hInnerLift : ∀ f : Finset (Fin K'.n), K'.isBdryFace f →
        ∃ F₁ : Finset (Fin M₁.n),
          M₁.isBdryFace F₁ ∧
          zhSimplexCarrier M₁.n F₁ ⊆ B_in₁ ∧
          (∀ v ∈ f, ∃ q_v : Fc1tpcCutSub K' vMap K_sd sOf, sOf q_v.1 = {v} ∧ r q_v ∈ F₁) ∧
          F₁.card = 3 ∧
          ι₁ '' zhSimplexCarrier M₁.n F₁ = ι_K' '' zhSimplexCarrier K'.n f := by
      intro f hf_bdry
      let qSing : Fin K'.n → Fin K_sd.n := fun z => Classical.choose (hsOf_sing z)
      have hqSing : ∀ z : Fin K'.n, sOf (qSing z) = {z} :=
        fun z => Classical.choose_spec (hsOf_sing z)
      let F_sd : Finset (Fin K_sd.n) := f.image qSing
      have hFsd_sOf : F_sd.image sOf = f.image (fun z => ({z} : Finset (Fin K'.n))) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun z _ => hqSing z
      have hFsd_bdry : K_sd.isBdryFace F_sd := (hBdry_sd F_sd).mpr ⟨f, hf_bdry, hFsd_sOf⟩
      obtain ⟨F₁, hF1_img, hF1_bdry⟩ := hLiftBdrySd F_sd hFsd_bdry
      refine ⟨F₁, hF1_bdry, ?_, ?_, hF1_bdry.1, ?_⟩
      · intro w_M hw_M
        exact ⟨F₁, hF1_bdry, hF1_img.symm ▸ hFsd_bdry, hw_M⟩
      · intro v hv_f
        have hq_in : qSing v ∈ F₁.image emb_v := by
          rw [hF1_img]; exact Finset.mem_image_of_mem qSing hv_f
        rcases Finset.mem_image.mp hq_in with ⟨j, hj_in, hj_eq⟩
        refine ⟨r.symm j, ?_, ?_⟩
        · change sOf (emb_v j) = {v}
          rw [hj_eq, hqSing v]
        · rw [hr_right j]; exact hj_in
      · change (ι_K' ∘ ι_sd ∘ emb_M) '' zhSimplexCarrier M₁.n F₁ = ι_K' '' zhSimplexCarrier K'.n f
        rw [Set.image_comp, Set.image_comp, hemb_M_simplex F₁, hF1_img,
          hSdSimpSingEq F_sd f hFsd_sOf]

    have hImg_Bin1 : ι₁ '' B_in₁ = ι_K' '' K'.bdryCarrier := by
      apply Set.Subset.antisymm
      · rintro x ⟨w_M, ⟨F₁, _, hFsd_bdry, hw_M⟩, rfl⟩
        obtain ⟨f, hf_bdry, hFsd_sOf⟩ := (hBdry_sd (F₁.image emb_v)).mp hFsd_bdry
        have hz_sd : emb_M w_M ∈ zhSimplexCarrier K_sd.n (F₁.image emb_v) := by
          rw [← hemb_M_simplex F₁]; exact ⟨w_M, hw_M, rfl⟩
        have hy_f : ι_sd (emb_M w_M) ∈ zhSimplexCarrier K'.n f := by
          rw [← hSdSimpSingEq (F₁.image emb_v) f hFsd_sOf]
          exact ⟨emb_M w_M, hz_sd, rfl⟩
        exact ⟨ι_sd (emb_M w_M), ⟨f, hf_bdry, hy_f⟩, rfl⟩
      · rintro x ⟨y, ⟨f, hf_bdry, hy_f⟩, rfl⟩
        obtain ⟨F₁, _, hSub_Bin, _, _, hImgEq⟩ := hInnerLift f hf_bdry
        have hx_in : ι_K' y ∈ ι₁ '' zhSimplexCarrier M₁.n F₁ := by
          rw [hImgEq]; exact ⟨y, hy_f, rfl⟩
        rcases hx_in with ⟨w_M, hw_M, hEq⟩
        exact ⟨w_M, hSub_Bin hw_M, hEq⟩

    
    have hUpwardComplete : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
        (q₁ q₂ q₃ : Fin K_sd.n) (S : Finset (Fin K_sd.n)),
        t ∈ K'.tets →
        (sOf q₁).card = 2 → (sOf q₂).card = 3 →
        sOf q₁ ⊂ sOf q₂ → sOf q₂ ⊂ sOf q₃ → sOf q₃ = zhTetFinset t →
        S.Nonempty → S ⊆ ({q₁, q₂, q₃} : Finset (Fin K_sd.n)) →
        (∀ q ∈ S, ∃ (u : Fin N₂) (w_out : Fin K'.n),
          w_out ∉ C'₁ ∧ ({vMap u, w_out} : Finset (Fin K'.n)) ⊆ sOf q) →
        ∃ F₁ : Finset (Fin M₁.n),
          M₁.isBdryFace F₁ ∧
          ¬ K_sd.isBdryFace (F₁.image emb_v) ∧
          S ⊆ F₁.image emb_v := by
      intro t q₁ q₂ q₃ S ht_mem hcard1 hcard2 hs12 hs23 hs3 hS_ne hS_sub hvw
      by_cases h1 : q₁ ∈ S
      · obtain ⟨u, w_out, hw_notC, hsub1⟩ := hvw q₁ h1
        have hvu_ne_w : vMap u ≠ w_out := fun hEq =>
          hw_notC (hEq ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u))
        have hvw_card : ({vMap u, w_out} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hvu_ne_w
        have hs1_eq : sOf q₁ = {vMap u, w_out} :=
          (Finset.eq_of_subset_of_card_le hsub1 (by omega)).symm
        obtain ⟨F₁, hF₁_bdry, hF₁_notSd, hImg_sOf⟩ :=
          hMakeLidFace u w_out (sOf q₂) t ht_mem hw_notC (hs1_eq ▸ hs12) (hs3 ▸ hs23)
        have hImg_eq : (F₁.image emb_v).image sOf = ({q₁, q₂, q₃} : Finset _).image sOf := by
          rw [hImg_sOf]
          simp only [Finset.image_insert, Finset.image_singleton, hs1_eq, hs3]
        have hFsd_eq : F₁.image emb_v = {q₁, q₂, q₃} := Finset.image_injective hsOf_inj hImg_eq
        exact ⟨F₁, hF₁_bdry, hF₁_notSd, hFsd_eq ▸ hS_sub⟩
      · by_cases h2 : q₂ ∈ S
        · obtain ⟨u, w_out, hw_notC, hsub2⟩ := hvw q₂ h2
          have hvu_ne_w : vMap u ≠ w_out := fun hEq =>
            hw_notC (hEq ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u))
          have hvw_card : ({vMap u, w_out} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hvu_ne_w
          have hs_vw_2 : ({vMap u, w_out} : Finset (Fin K'.n)) ⊂ sOf q₂ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, fun hEq => by
              have := congrArg Finset.card hEq; omega⟩
          obtain ⟨F₁, hF₁_bdry, hF₁_notSd, hImg_sOf⟩ :=
            hMakeLidFace u w_out (sOf q₂) t ht_mem hw_notC hs_vw_2 (hs3 ▸ hs23)
          have hq2_in : q₂ ∈ F₁.image emb_v := by
            have hm : sOf q₂ ∈ (F₁.image emb_v).image sOf := by rw [hImg_sOf]; simp
            rcases Finset.mem_image.mp hm with ⟨p, hp, hp_eq⟩
            exact hsOf_inj hp_eq ▸ hp
          have hq3_in : q₃ ∈ F₁.image emb_v := by
            have hm : sOf q₃ ∈ (F₁.image emb_v).image sOf := by rw [hImg_sOf, hs3]; simp
            rcases Finset.mem_image.mp hm with ⟨p, hp, hp_eq⟩
            exact hsOf_inj hp_eq ▸ hp
          refine ⟨F₁, hF₁_bdry, hF₁_notSd, fun q hq => ?_⟩
          have hq_123 := hS_sub hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_123
          rcases hq_123 with rfl | rfl | rfl
          · exact False.elim (h1 hq)
          · exact hq2_in
          · exact hq3_in
        · have hS_sub3 : S ⊆ {q₃} := by
            intro q hq
            have hq_123 := hS_sub hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_123 ⊢
            rcases hq_123 with rfl | rfl | rfl
            · exact False.elim (h1 hq)
            · exact False.elim (h2 hq)
            · rfl
          obtain ⟨q_x, hq_x⟩ := hS_ne
          have hq3_S : q₃ ∈ S := by
            have := Finset.mem_singleton.mp (hS_sub3 hq_x)
            subst this; exact hq_x
          obtain ⟨u, w_out, hw_notC, hsub3⟩ := hvw q₃ hq3_S
          rw [hs3] at hsub3
          have hvu_ne_w : vMap u ≠ w_out := fun hEq =>
            hw_notC (hEq ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u))
          have hvw_card : ({vMap u, w_out} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hvu_ne_w
          have ht_card : (zhTetFinset t).card = 4 := hMan_K'.2.2.1 t ht_mem
          have hsdiff_ne : (zhTetFinset t \ {vMap u, w_out}).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hEmp
            have hsub_rev := Finset.sdiff_eq_empty_iff_subset.mp hEmp
            have hle := Finset.card_le_card hsub_rev
            omega
          obtain ⟨z, hz_sdiff⟩ := hsdiff_ne
          obtain ⟨hz_in_t, hz_not_vw⟩ := Finset.mem_sdiff.mp hz_sdiff
          let s'₂ : Finset (Fin K'.n) := insert z {vMap u, w_out}
          have hs'₂_card : s'₂.card = 3 := by
            rw [Finset.card_insert_of_notMem hz_not_vw, hvw_card]
          have hs_vw_s2 : ({vMap u, w_out} : Finset (Fin K'.n)) ⊂ s'₂ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _, fun hEq => by
              have := congrArg Finset.card hEq; omega⟩
          have hs_s2_t : s'₂ ⊂ zhTetFinset t :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset hz_in_t hsub3, fun hEq => by
              have := congrArg Finset.card hEq; omega⟩
          obtain ⟨F₁, hF₁_bdry, hF₁_notSd, hImg_sOf⟩ :=
            hMakeLidFace u w_out s'₂ t ht_mem hw_notC hs_vw_s2 hs_s2_t
          have hq3_in : q₃ ∈ F₁.image emb_v := by
            have hm : sOf q₃ ∈ (F₁.image emb_v).image sOf := by rw [hImg_sOf, hs3]; simp
            rcases Finset.mem_image.mp hm with ⟨p, hp, hp_eq⟩
            exact hsOf_inj hp_eq ▸ hp
          exact ⟨F₁, hF₁_bdry, hF₁_notSd,
            hS_sub3.trans (Finset.singleton_subset_iff.mpr hq3_in)⟩

    
    have hBdrySubCarr : M₁.bdryCarrier ⊆ M₁.carrier := by
      rintro w_M ⟨F₁, hF₁_bdry, hw_M⟩
      have hpos : 0 < (M₁.tets.filter (fun τ => decide (F₁ ⊆ zhTetFinset τ))).length := by
        rw [hF₁_bdry.2]; decide
      obtain ⟨τ_M, hτ_filt⟩ := List.exists_mem_of_length_pos hpos
      exact ⟨τ_M, (List.mem_filter.mp hτ_filt).1,
        hSimpMono (of_decide_eq_true (List.mem_filter.mp hτ_filt).2) hw_M⟩

    have hInter_X1_M1 : X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) := by
      apply Set.Subset.antisymm
      · rintro x ⟨hx_X1, ⟨w_M, hw_M_carr, rfl⟩⟩
        obtain ⟨w_bic, ⟨τ_bic, hτ_bic_in, hw_bic⟩, hEq_amb⟩ := hBsd_sub_X1_fwd _ hx_X1
        have hw_bic_carr : w_bic ∈ K_sd.carrier :=
          ⟨τ_bic, (List.mem_filter.mp hτ_bic_in).1, hw_bic⟩
        have hz_cut_in : emb_M w_M ∈ T_cut_carr := by
          rw [← hemb_M_carr]; exact ⟨w_M, hw_M_carr, rfl⟩
        rcases hz_cut_in with ⟨τ_cut, hτ_cut_mem, hτ_cut_prop, hz_cut⟩
        have hz_cut_carr : emb_M w_M ∈ K_sd.carrier := ⟨τ_cut, hτ_cut_mem, hz_cut⟩
        have hy_bic_carr : ι_sd w_bic ∈ K'.carrier :=
          hImg_sd_carr ▸ Set.mem_image_of_mem _ hw_bic_carr
        have hy_cut_carr : ι_sd (emb_M w_M) ∈ K'.carrier :=
          hImg_sd_carr ▸ Set.mem_image_of_mem _ hz_cut_carr
        have hEq_K' : ι_sd w_bic = ι_sd (emb_M w_M) :=
          hInj_K' hy_bic_carr hy_cut_carr hEq_amb
        have hEq_sd : w_bic = emb_M w_M := hInj_sd hw_bic_carr hz_cut_carr hEq_K'
        rw [hEq_sd] at hw_bic
        obtain ⟨hτ_bic_mem, hτ_bic_dec⟩ := List.mem_filter.mp hτ_bic_in
        obtain ⟨p, hp_in, hp_sub⟩ := of_decide_eq_true hτ_bic_dec
        obtain ⟨z_p, hz_p⟩ := (hsOf_props p).1
        have hp_inter : (sOf p ∩ C'₁).Nonempty := ⟨z_p, Finset.mem_inter.mpr ⟨hz_p, hp_sub hz_p⟩⟩
        obtain ⟨t, q₀, q₁, q₂, q₃, ht_mem, hτ_set, hcard0, hs01, hs12, hs23, hs3⟩ :=
          (hFlag_fwd τ_bic hτ_bic_mem).2 ⟨p, hp_in, hp_inter⟩
        have hs0_sub_p : sOf q₀ ⊆ sOf p := by
          rw [hτ_set] at hp_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
          rcases hp_in with rfl | rfl | rfl | rfl
          · exact Finset.Subset.rfl
          · exact hs01.subset
          · exact hs01.subset.trans hs12.subset
          · exact hs01.subset.trans (hs12.subset.trans hs23.subset)
        have hs0_sub_C : sOf q₀ ⊆ C'₁ := hs0_sub_p.trans hp_sub
        obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hcard0
        have hv₀_C : v₀ ∈ C'₁ := hs0_sub_C (hv₀_eq ▸ Finset.mem_singleton_self v₀)
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv₀_C
        let S : Finset (Fin K_sd.n) := (zhTetFinset τ_bic).filter (fun q => 0 < (emb_M w_M) q)
        have hS_ne : S.Nonempty := by
          obtain ⟨q_s, hq_s_inter, hq_s_pos⟩ := hSimpInterVert hw_bic hz_cut
          exact ⟨q_s, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hq_s_inter).1, hq_s_pos⟩⟩
        have hS_in_cut : ∀ q ∈ S, q ∈ zhTetFinset τ_cut := by
          intro q hq
          have hpos := (Finset.mem_filter.mp hq).2
          by_contra hnot
          linarith [hz_cut.2.2 q hnot]
        have hq0_not_S : q₀ ∉ S := fun hq0_S =>
          hτ_cut_prop q₀ (hS_in_cut q₀ hq0_S) hs0_sub_C
        have hS_sub_123 : S ⊆ ({q₁, q₂, q₃} : Finset (Fin K_sd.n)) := by
          intro q hq
          have hq_bic := (Finset.mem_filter.mp hq).1
          rw [hτ_set] at hq_bic
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_bic ⊢
          rcases hq_bic with rfl | h1 | h2 | h3
          · exact False.elim (hq0_not_S hq)
          · left; exact h1
          · right; left; exact h2
          · right; right; exact h3
        have hlt01 := Finset.card_lt_card hs01
        have hlt12 := Finset.card_lt_card hs12
        have hlt23 := Finset.card_lt_card hs23
        have hc3 : (sOf q₃).card = 4 := by rw [hs3]; exact hMan_K'.2.2.1 t ht_mem
        have hvw : ∀ q ∈ S, ∃ (u' : Fin N₂) (w_out : Fin K'.n),
            w_out ∉ C'₁ ∧ ({vMap u', w_out} : Finset (Fin K'.n)) ⊆ sOf q := by
          intro q hq
          obtain ⟨w_out, hw_in, hw_notC⟩ := Finset.not_subset.mp (hτ_cut_prop q (hS_in_cut q hq))
          have hv_in : vMap u ∈ sOf q := by
            have hq_123 := hS_sub_123 hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_123
            have hv0_mem : vMap u ∈ sOf q₀ := hv₀_eq ▸ Finset.mem_singleton_self _
            rcases hq_123 with rfl | rfl | rfl
            · exact hs01.subset hv0_mem
            · exact (hs01.subset.trans hs12.subset) hv0_mem
            · exact (hs01.subset.trans (hs12.subset.trans hs23.subset)) hv0_mem
          refine ⟨u, w_out, hw_notC, fun z hz => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        obtain ⟨F₁, hF₁_bdry, hF₁_notSd, hS_sub_Fsd⟩ :=
          hUpwardComplete t q₁ q₂ q₃ S ht_mem (by omega) (by omega) hs12 hs23 hs3
            hS_ne hS_sub_123 hvw
        have hz_in_Fsd : emb_M w_M ∈ zhSimplexCarrier K_sd.n (F₁.image emb_v) := by
          refine ⟨hw_bic.1, hw_bic.2.1, fun i hi => ?_⟩
          by_cases hi_bic : i ∈ zhTetFinset τ_bic
          · by_contra hne0
            have hpos : 0 < (emb_M w_M) i := lt_of_le_of_ne (hw_bic.1 i) (Ne.symm hne0)
            exact hi (hS_sub_Fsd (Finset.mem_filter.mpr ⟨hi_bic, hpos⟩))
          · exact hw_bic.2.2 i hi_bic
        rw [← hemb_M_simplex F₁] at hz_in_Fsd
        rcases hz_in_Fsd with ⟨w'₁, hw'₁, hEmbEq⟩
        have hw_eq : w'₁ = w_M := hemb_M_inj hEmbEq
        rw [hw_eq] at hw'₁
        have hw_bdry : w_M ∈ M₁.bdryCarrier := ⟨F₁, hF₁_bdry, hw'₁⟩
        rw [hBdrySplit] at hw_bdry
        rcases hw_bdry with h_lid | ⟨F_bin, _, hF_bin_sd, hw_bin⟩
        · exact ⟨w_M, h_lid, rfl⟩
        · obtain ⟨j₀, hj₀, _⟩ := hSimpInterVert hw'₁ hw_bin
          obtain ⟨hj1, hj2⟩ := Finset.mem_inter.mp hj₀
          have hc1 := (hBdrySd_vert (F_bin.image emb_v) hF_bin_sd (emb_v j₀)
            (Finset.mem_image_of_mem emb_v hj2)).1
          obtain ⟨u₀, w₀, s₂₀, t₀, _, hw₀_notC, hs12₀, hs23₀, hImg₀⟩ :=
            hBdryM1_notSd_imp_lid F₁ hF₁_bdry hF₁_notSd
          have hne₀ : vMap u₀ ≠ w₀ := fun hEq =>
            hw₀_notC (hEq ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u₀))
          have hsm : sOf (emb_v j₀) ∈ ({{vMap u₀, w₀}, s₂₀, zhTetFinset t₀} : Finset _) := by
            rw [← hImg₀]; exact Finset.mem_image_of_mem sOf (Finset.mem_image_of_mem emb_v hj1)
          have hsub₀ : ({vMap u₀, w₀} : Finset _) ⊆ sOf (emb_v j₀) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsm
            rcases hsm with hEq | hEq | hEq
            · rw [hEq]
            · rw [hEq]; exact hs12₀.subset
            · rw [hEq]; exact hs12₀.subset.trans hs23₀.subset
          have hc2 := Finset.card_le_card hsub₀
          rw [Finset.card_pair hne₀] at hc2
          omega
      · intro x hx
        have hx_carr : x ∈ ι₁ '' M₁.carrier := by
          refine Set.image_mono ?_ hx
          intro w hw
          apply hBdrySubCarr
          rw [hBdrySplit]
          exact Or.inl hw
        have hx_X1 : x ∈ X₁ := by
          rw [Set.image_union, hImg_TLid false, hImg_TLid true] at hx
          have hLidSubX1 : ∀ posSide : Bool,
              fc1tDualLidSet K' ι_K' σ'_side vMap posSide ⊆ X₁ := by
            intro posSide y ⟨u, w, s₂, t, ht_mem, hw_sgn, hs12, hs23, hy_img⟩
            have hsgn_ne0 : (if posSide then (1 : ℤ) else -1) ≠ 0 := by cases posSide <;> decide
            have hw_notC : w ∉ C'₁ := fun hw_C =>
              hsgn_ne0 (hw_sgn.symm.trans ((hSide_zero w).mpr hw_C))
            have hvu_ne_w : vMap u ≠ w := fun hEq =>
              hw_notC (hEq ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u))
            have hs01 : ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, w} := by
              refine Finset.ssubset_iff_subset_ne.mpr
                ⟨by intro z hz; simp at hz ⊢; left; exact hz, ?_⟩
              intro hEq
              have hw_in : w ∈ ({vMap u} : Finset (Fin K'.n)) := by rw [hEq]; simp
              exact hvu_ne_w (Finset.mem_singleton.mp hw_in).symm
            refine ⟨u, {vMap u, w}, s₂, t, ht_mem, hs01, hs12, hs23, ?_⟩
            refine Set.image_mono (convexHull_mono ?_) hy_img
            intro p hp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
            tauto
          rcases hx with hx_m | hx_p
          · exact hLidSubX1 false hx_m
          · exact hLidSubX1 true hx_p
        exact ⟨hx_X1, hx_carr⟩

    
    have hBdryVertCrit : ∀ q : Fc1tpcCutSub K' vMap K_sd sOf,
        (sOf q.1 ∩ C'₁ = ∅ →
          ((∃ F₁ : Finset (Fin M₁.n), M₁.isBdryFace F₁ ∧ r q ∈ F₁) ↔
            ∃ F : Finset (Fin K_sd.n), K_sd.isBdryFace F ∧ q.1 ∈ F)) ∧
        ((sOf q.1 ∩ C'₁).Nonempty →
          ∃ F₁ : Finset (Fin M₁.n), M₁.isBdryFace F₁ ∧ r q ∈ F₁) := by
      intro q
      constructor
      · intro hq_disj
        constructor
        · rintro ⟨F₁, hF₁_bdry, hrq_in⟩
          refine ⟨F₁.image emb_v, ?_, ?_⟩
          · by_contra hNotSd
            obtain ⟨u, w, s₂, t, _, _, hs12, hs23, hImg_sOf⟩ :=
              hBdryM1_notSd_imp_lid F₁ hF₁_bdry hNotSd
            have hq_in_Fsd : q.1 ∈ F₁.image emb_v := by
              rw [← hemb_v_r q]; exact Finset.mem_image_of_mem emb_v hrq_in
            have hs_mem : sOf q.1 ∈ ({{vMap u, w}, s₂, zhTetFinset t} : Finset _) := by
              rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf hq_in_Fsd
            have hv_in : vMap u ∈ sOf q.1 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
              rcases hs_mem with hEq | hEq | hEq
              · rw [hEq]; simp
              · rw [hEq]; exact hs12.subset (by simp)
              · rw [hEq]; exact (hs12.subset.trans hs23.subset) (by simp)
            have hv_inter : vMap u ∈ sOf q.1 ∩ C'₁ :=
              Finset.mem_inter.mpr ⟨hv_in, Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩
            rw [hq_disj] at hv_inter
            exact Finset.notMem_empty _ hv_inter
          · rw [← hemb_v_r q]; exact Finset.mem_image_of_mem emb_v hrq_in
        · rintro ⟨F, hF_bdry, hq_in_F⟩
          obtain ⟨F₁, hF1_img, hF1_bdry⟩ := hLiftBdrySd F hF_bdry
          have hq_img : emb_v (r q) ∈ F₁.image emb_v := by
            rw [hemb_v_r q, hF1_img]; exact hq_in_F
          rcases Finset.mem_image.mp hq_img with ⟨j, hj_in, hj_eq⟩
          exact ⟨F₁, hF1_bdry, hemb_v_inj hj_eq ▸ hj_in⟩
      · intro hq_inter
        obtain ⟨τ_cut, hτ_cut_mem, hτ_cut_prop, hq_in_cut⟩ := q.2
        obtain ⟨t, q₀, q₁, q₂, q₃, ht_mem, hτ_set, hcard0, hs01, hs12, hs23, hs3⟩ :=
          (hFlag_fwd τ_cut hτ_cut_mem).2 ⟨q.1, hq_in_cut, hq_inter⟩
        obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hcard0
        have hq0_in_cut : q₀ ∈ zhTetFinset τ_cut := by rw [hτ_set]; simp
        have hw₀_notC : w₀ ∉ C'₁ := fun hw₀_C =>
          hτ_cut_prop q₀ hq0_in_cut (by rw [hw₀_eq]; exact Finset.singleton_subset_iff.mpr hw₀_C)
        have hq_ne_q0 : q.1 ≠ q₀ := by
          rintro rfl
          rcases hq_inter with ⟨z, hz_inter⟩
          obtain ⟨hz_q0, hz_C⟩ := Finset.mem_inter.mp hz_inter
          rw [hw₀_eq] at hz_q0
          exact hw₀_notC (Finset.mem_singleton.mp hz_q0 ▸ hz_C)
        have hq_sub_123 : ({q.1} : Finset (Fin K_sd.n)) ⊆ {q₁, q₂, q₃} := by
          intro x hx
          rw [Finset.mem_singleton.mp hx]
          have hx_cut := hq_in_cut
          rw [hτ_set] at hx_cut
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_cut ⊢
          rcases hx_cut with h0 | h1 | h2 | h3
          · exact False.elim (hq_ne_q0 h0)
          · left; exact h1
          · right; left; exact h2
          · right; right; exact h3
        have hlt01 := Finset.card_lt_card hs01
        have hlt12 := Finset.card_lt_card hs12
        have hlt23 := Finset.card_lt_card hs23
        have hc3 : (sOf q₃).card = 4 := by rw [hs3]; exact hMan_K'.2.2.1 t ht_mem
        have hvw : ∀ p ∈ ({q.1} : Finset (Fin K_sd.n)), ∃ (u : Fin N₂) (w_out : Fin K'.n),
            w_out ∉ C'₁ ∧ ({vMap u, w_out} : Finset (Fin K'.n)) ⊆ sOf p := by
          intro p hp
          rw [Finset.mem_singleton.mp hp]
          rcases hq_inter with ⟨z_c, hz_c⟩
          obtain ⟨hz_in_q, hz_C⟩ := Finset.mem_inter.mp hz_c
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz_C
          have hw₀_in_q : w₀ ∈ sOf q.1 := by
            have hq_123 := hq_sub_123 (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_123
            have hw₀_mem0 : w₀ ∈ sOf q₀ := hw₀_eq ▸ Finset.mem_singleton_self _
            rcases hq_123 with h1 | h2 | h3
            · rw [h1]; exact hs01.subset hw₀_mem0
            · rw [h2]; exact (hs01.subset.trans hs12.subset) hw₀_mem0
            · rw [h3]; exact (hs01.subset.trans (hs12.subset.trans hs23.subset)) hw₀_mem0
          refine ⟨u, w₀, hw₀_notC, fun z hz => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        obtain ⟨F₁, hF₁_bdry, _, hSub_Fsd⟩ :=
          hUpwardComplete t q₁ q₂ q₃ {q.1} ht_mem (by omega) (by omega) hs12 hs23 hs3
            (Finset.singleton_nonempty _) hq_sub_123 hvw
        have hq_img : emb_v (r q) ∈ F₁.image emb_v := by
          rw [hemb_v_r q]; exact hSub_Fsd (Finset.mem_singleton_self _)
        rcases Finset.mem_image.mp hq_img with ⟨j, hj_in, hj_eq⟩
        exact ⟨F₁, hF₁_bdry, hemb_v_inj hj_eq ▸ hj_in⟩

    
    have hChordless : ∀ v : Fin M₁.n, (∃ f : Finset (Fin M₁.n), M₁.isBdryFace f ∧ v ∈ f) →
        M₁.closedStar v ∩ M₁.bdryCarrier =
          {w : Fin M₁.n → ℝ | ∃ f : Finset (Fin M₁.n),
            M₁.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier M₁.n f} := by
      intro v hv_bdry
      let q := r.symm v
      have hrq : r q = v := hr_right v
      apply Set.Subset.antisymm
      · rintro w_M ⟨⟨τ_M, hτ_M, hv_in_τM, hw_τM⟩, ⟨F_b, hFb_bdry, hw_Fb⟩⟩
        dsimp [M₁, fc1tpcCutMan3] at hτ_M
        rcases List.mem_map.mp hτ_M with ⟨⟨τ_cut, hτ_raw⟩, _, rfl⟩
        have hτ_f := List.mem_filter.mp hτ_raw
        have hτ_cut_mem : τ_cut ∈ K_sd.tets := hτ_f.1
        have hτ_cut_prop : ∀ p ∈ zhTetFinset τ_cut, ¬ (sOf p ⊆ C'₁) := of_decide_eq_true hτ_f.2
        let x₀ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_cut.1, τ_cut, hτ_cut_mem, hτ_cut_prop, by simp [zhTetFinset]⟩
        let x₁ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_cut.2.1, τ_cut, hτ_cut_mem, hτ_cut_prop, by simp [zhTetFinset]⟩
        let x₂ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_cut.2.2.1, τ_cut, hτ_cut_mem, hτ_cut_prop, by simp [zhTetFinset]⟩
        let x₃ : Fc1tpcCutSub K' vMap K_sd sOf := ⟨τ_cut.2.2.2, τ_cut, hτ_cut_mem, hτ_cut_prop, by simp [zhTetFinset]⟩
        let τ_M₀ := (r x₀, r x₁, r x₂, r x₃)
        change v ∈ zhTetFinset τ_M₀ at hv_in_τM
        change w_M ∈ zhSimplexCarrier M₁.n (zhTetFinset τ_M₀) at hw_τM
        have hτM_img : (zhTetFinset τ_M₀).image emb_v = zhTetFinset τ_cut := by
          dsimp only [τ_M₀]; rw [zhTetFinset]
          simp only [Finset.image_insert, Finset.image_singleton, hemb_v_r]; rfl
        have hq_in_cut : q.1 ∈ zhTetFinset τ_cut := by
          rw [← hτM_img]
          exact Finset.mem_image_of_mem emb_v hv_in_τM
        have hz_τcut : emb_M w_M ∈ zhSimplexCarrier K_sd.n (zhTetFinset τ_cut) := by
          rw [← hτM_img, ← hemb_M_simplex]; exact ⟨w_M, hw_τM, rfl⟩
        have hz_Fb : emb_M w_M ∈ zhSimplexCarrier K_sd.n (F_b.image emb_v) := by
          rw [← hemb_M_simplex]; exact ⟨w_M, hw_Fb, rfl⟩
        obtain ⟨j₀, hj₀_inter, _⟩ := hSimpInterVert hw_τM hw_Fb
        obtain ⟨hj₀_τ, hj₀_Fb⟩ := Finset.mem_inter.mp hj₀_inter
        have hp0_in_cut : emb_v j₀ ∈ zhTetFinset τ_cut := by
          rw [← hτM_img]; exact Finset.mem_image_of_mem emb_v hj₀_τ
        have hp0_in_Fb : emb_v j₀ ∈ F_b.image emb_v := Finset.mem_image_of_mem emb_v hj₀_Fb
        by_cases hq_inter : (sOf q.1 ∩ C'₁).Nonempty
        · obtain ⟨t, q₀, q₁, q₂, q₃, ht_mem, hτ_set, hcard0, hs01, hs12, hs23, hs3⟩ :=
            (hFlag_fwd τ_cut hτ_cut_mem).2 ⟨q.1, hq_in_cut, hq_inter⟩
          have hq_sub_t : sOf q.1 ⊆ zhTetFinset t := by
            rw [← hs3]
            rw [hτ_set] at hq_in_cut
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in_cut
            rcases hq_in_cut with rfl | rfl | rfl | rfl
            · exact hs01.subset.trans (hs12.subset.trans hs23.subset)
            · exact hs12.subset.trans hs23.subset
            · exact hs23.subset
            · exact Finset.Subset.rfl
          have ht_inter : (zhTetFinset t ∩ C'₁).Nonempty := by
            rcases hq_inter with ⟨z, hz⟩
            exact ⟨z, Finset.mem_inter.mpr ⟨hq_sub_t (Finset.mem_inter.mp hz).1,
              (Finset.mem_inter.mp hz).2⟩⟩
          have hFb_notSd : ¬ K_sd.isBdryFace (F_b.image emb_v) := by
            intro hFb_sd
            obtain ⟨f₀, hf₀_bdry, hImg_f₀⟩ := (hBdry_sd (F_b.image emb_v)).mp hFb_sd
            have hs_p0 : sOf (emb_v j₀) ∈ f₀.image (fun z => ({z} : Finset (Fin K'.n))) := by
              rw [← hImg_f₀]; exact Finset.mem_image_of_mem sOf hp0_in_Fb
            rcases Finset.mem_image.mp hs_p0 with ⟨z₀, hz₀_f, hz₀_eq⟩
            have hp0_sub_t : sOf (emb_v j₀) ⊆ zhTetFinset t := by
              rw [← hs3]
              rw [hτ_set] at hp0_in_cut
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp0_in_cut
              rcases hp0_in_cut with rfl | rfl | rfl | rfl
              · exact hs01.subset.trans (hs12.subset.trans hs23.subset)
              · exact hs12.subset.trans hs23.subset
              · exact hs23.subset
              · exact Finset.Subset.rfl
            have hz₀_in_t : z₀ ∈ zhTetFinset t :=
              hp0_sub_t (hz₀_eq.symm ▸ Finset.mem_singleton_self z₀)
            exact hDisj_bdry t ht_mem ht_inter z₀ hz₀_in_t f₀ hf₀_bdry hz₀_f
          obtain ⟨u_b, w_b, s₂_b, t_b, _, _, hs12_b, hs23_b, hImg_Fb⟩ :=
            hBdryM1_notSd_imp_lid F_b hFb_bdry hFb_notSd
          have hFb_hasC : ∀ p ∈ F_b.image emb_v, (sOf p ∩ C'₁).Nonempty := by
            intro p hp
            have hs_p : sOf p ∈ ({{vMap u_b, w_b}, s₂_b, zhTetFinset t_b} : Finset _) := by
              rw [← hImg_Fb]; exact Finset.mem_image_of_mem sOf hp
            have hv_p : vMap u_b ∈ sOf p := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs_p
              rcases hs_p with hEq | hEq | hEq
              · rw [hEq]; simp
              · rw [hEq]; exact hs12_b.subset (by simp)
              · rw [hEq]; exact (hs12_b.subset.trans hs23_b.subset) (by simp)
            exact ⟨vMap u_b, Finset.mem_inter.mpr ⟨hv_p,
              Finset.mem_image_of_mem vMap (Finset.mem_univ u_b)⟩⟩
          obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hcard0
          have hq0_in_cut : q₀ ∈ zhTetFinset τ_cut := by rw [hτ_set]; simp
          have hw₀_notC : w₀ ∉ C'₁ := fun hw₀_C =>
            hτ_cut_prop q₀ hq0_in_cut (by rw [hw₀_eq]; exact Finset.singleton_subset_iff.mpr hw₀_C)
          let S : Finset (Fin K_sd.n) :=
            insert q.1 ((zhTetFinset τ_cut).filter (fun p => 0 < (emb_M w_M) p))
          have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
          have hS_hasC : ∀ p ∈ S, (sOf p ∩ C'₁).Nonempty := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp_filt
            · exact hq_inter
            · have hpos := (Finset.mem_filter.mp hp_filt).2
              have hp_in_Fb : p ∈ F_b.image emb_v := by
                by_contra hnot
                linarith [hz_Fb.2.2 p hnot]
              exact hFb_hasC p hp_in_Fb
          have hq0_not_S : q₀ ∉ S := by
            intro hq0_S
            rcases hS_hasC q₀ hq0_S with ⟨z, hz⟩
            obtain ⟨hz_0, hz_C⟩ := Finset.mem_inter.mp hz
            rw [hw₀_eq] at hz_0
            exact hw₀_notC (Finset.mem_singleton.mp hz_0 ▸ hz_C)
          have hS_sub_cut : S ⊆ zhTetFinset τ_cut :=
            Finset.insert_subset hq_in_cut (Finset.filter_subset _ _)
          have hS_sub_123 : S ⊆ ({q₁, q₂, q₃} : Finset (Fin K_sd.n)) := by
            intro p hp
            have hp_cut := hS_sub_cut hp
            rw [hτ_set] at hp_cut
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp_cut ⊢
            rcases hp_cut with rfl | h1 | h2 | h3
            · exact False.elim (hq0_not_S hp)
            · left; exact h1
            · right; left; exact h2
            · right; right; exact h3
          have hlt01 := Finset.card_lt_card hs01
          have hlt12 := Finset.card_lt_card hs12
          have hlt23 := Finset.card_lt_card hs23
          have hc3 : (sOf q₃).card = 4 := by rw [hs3]; exact hMan_K'.2.2.1 t ht_mem
          have hvw : ∀ p ∈ S, ∃ (u : Fin N₂) (w_out : Fin K'.n),
              w_out ∉ C'₁ ∧ ({vMap u, w_out} : Finset (Fin K'.n)) ⊆ sOf p := by
            intro p hp
            rcases hS_hasC p hp with ⟨z_c, hz_c⟩
            obtain ⟨hz_in_p, hz_C⟩ := Finset.mem_inter.mp hz_c
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz_C
            have hw₀_in_p : w₀ ∈ sOf p := by
              have hp_123 := hS_sub_123 hp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp_123
              have hw₀_mem0 : w₀ ∈ sOf q₀ := hw₀_eq ▸ Finset.mem_singleton_self _
              rcases hp_123 with rfl | rfl | rfl
              · exact hs01.subset hw₀_mem0
              · exact (hs01.subset.trans hs12.subset) hw₀_mem0
              · exact (hs01.subset.trans (hs12.subset.trans hs23.subset)) hw₀_mem0
            refine ⟨u, w₀, hw₀_notC, fun z hz => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          obtain ⟨F'₁, hF'₁_bdry, _, hS_sub_F'⟩ :=
            hUpwardComplete t q₁ q₂ q₃ S ht_mem (by omega) (by omega) hs12 hs23 hs3
              hS_ne hS_sub_123 hvw
          have hv_in_F' : v ∈ F'₁ := by
            have hq_img : emb_v v ∈ F'₁.image emb_v := hS_sub_F' (Finset.mem_insert_self _ _)
            rcases Finset.mem_image.mp hq_img with ⟨j, hj_in, hj_eq⟩
            exact hemb_v_inj hj_eq ▸ hj_in
          have hz_in_F' : emb_M w_M ∈ zhSimplexCarrier K_sd.n (F'₁.image emb_v) := by
            refine ⟨hz_τcut.1, hz_τcut.2.1, fun i hi => ?_⟩
            by_cases hi_cut : i ∈ zhTetFinset τ_cut
            · by_contra hne0
              have hpos : 0 < (emb_M w_M) i := lt_of_le_of_ne (hz_τcut.1 i) (Ne.symm hne0)
              exact hi (hS_sub_F' (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi_cut, hpos⟩)))
            · exact hz_τcut.2.2 i hi_cut
          rw [← hemb_M_simplex F'₁] at hz_in_F'
          rcases hz_in_F' with ⟨w', hw', hEmbEq⟩
          exact ⟨F'₁, hF'₁_bdry, hv_in_F', hemb_M_inj hEmbEq ▸ hw'⟩
        · have hq_disj : sOf q.1 ∩ C'₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hq_inter
          have hq_sd_bdry : ∃ F : Finset (Fin K_sd.n), K_sd.isBdryFace F ∧ q.1 ∈ F :=
            ((hBdryVertCrit q).1 hq_disj).mp (hrq ▸ hv_bdry)
          obtain ⟨F₀, hF₀_bdry, hq_in_F₀⟩ := hq_sd_bdry
          obtain ⟨f₀, hf₀_bdry, hImg_f₀⟩ := (hBdry_sd F₀).mp hF₀_bdry
          have hs_q : sOf q.1 ∈ f₀.image (fun z => ({z} : Finset (Fin K'.n))) := by
            rw [← hImg_f₀]; exact Finset.mem_image_of_mem sOf hq_in_F₀
          rcases Finset.mem_image.mp hs_q with ⟨z₀, hz₀_f₀, hz₀_eq⟩
          obtain ⟨t_cut, ht_cut_mem, ht_cut_sub⟩ := (hFlag_fwd τ_cut hτ_cut_mem).1
          have hz₀_in_t : z₀ ∈ zhTetFinset t_cut :=
            ht_cut_sub q.1 hq_in_cut (hz₀_eq.symm ▸ Finset.mem_singleton_self z₀)
          have hFb_sd : K_sd.isBdryFace (F_b.image emb_v) := by
            by_contra hNotSd
            obtain ⟨u_b, w_b, s₂_b, t_b, _, _, hs12_b, hs23_b, hImg_Fb⟩ :=
              hBdryM1_notSd_imp_lid F_b hFb_bdry hNotSd
            have hs_p0 : sOf (emb_v j₀) ∈ ({{vMap u_b, w_b}, s₂_b, zhTetFinset t_b} : Finset _) := by
              rw [← hImg_Fb]; exact Finset.mem_image_of_mem sOf hp0_in_Fb
            have hv_p0 : vMap u_b ∈ sOf (emb_v j₀) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs_p0
              rcases hs_p0 with hEq | hEq | hEq
              · rw [hEq]; simp
              · rw [hEq]; exact hs12_b.subset (by simp)
              · rw [hEq]; exact (hs12_b.subset.trans hs23_b.subset) (by simp)
            have ht_cut_inter : (zhTetFinset t_cut ∩ C'₁).Nonempty :=
              ⟨vMap u_b, Finset.mem_inter.mpr ⟨ht_cut_sub (emb_v j₀) hp0_in_cut hv_p0,
                Finset.mem_image_of_mem vMap (Finset.mem_univ u_b)⟩⟩
            exact hDisj_bdry t_cut ht_cut_mem ht_cut_inter z₀ hz₀_in_t f₀ hf₀_bdry hz₀_f₀
          have hz_cs_sd : emb_M w_M ∈ K_sd.closedStar q.1 ∩ K_sd.bdryCarrier :=
            ⟨⟨τ_cut, hτ_cut_mem, hq_in_cut, hz_τcut⟩, ⟨F_b.image emb_v, hFb_sd, hz_Fb⟩⟩
          have hChord_sd := ((hMan_sd.2.2.2.2.2.2 q.1).2 ⟨F₀, hF₀_bdry, hq_in_F₀⟩).2.2
          rw [hChord_sd] at hz_cs_sd
          rcases hz_cs_sd with ⟨F'_sd, hF'_sd_bdry, hq_in_F', hz_in_F'⟩
          obtain ⟨F'₁, hF'₁_img, hF'₁_bdry⟩ := hLiftBdrySd F'_sd hF'_sd_bdry
          have hv_in_F'₁ : v ∈ F'₁ := by
            have hm : emb_v v ∈ F'₁.image emb_v := by rw [hF'₁_img]; exact hq_in_F'
            rcases Finset.mem_image.mp hm with ⟨j, hj_in, hj_eq⟩
            exact hemb_v_inj hj_eq ▸ hj_in
          rw [← hF'₁_img, ← hemb_M_simplex F'₁] at hz_in_F'
          rcases hz_in_F' with ⟨w', hw', hEmbEq⟩
          exact ⟨F'₁, hF'₁_bdry, hv_in_F'₁, hemb_M_inj hEmbEq ▸ hw'⟩
      · rintro w_M ⟨f, hf_bdry, hv_in_f, hw_f⟩
        have hpos : 0 < (M₁.tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length := by
          rw [hf_bdry.2]; decide
        obtain ⟨τ_M, hτ_filt⟩ := List.exists_mem_of_length_pos hpos
        have hτ_mem : τ_M ∈ M₁.tets := (List.mem_filter.mp hτ_filt).1
        have hf_sub : f ⊆ zhTetFinset τ_M := of_decide_eq_true (List.mem_filter.mp hτ_filt).2
        exact ⟨⟨τ_M, hτ_mem, hf_sub hv_in_f, hSimpMono hf_sub hw_f⟩, ⟨f, hf_bdry, hw_f⟩⟩

    exact ⟨hCl_Tminus, hCl_Tplus, hCl_Bin1,
      hDisj_minus_plus, hDisj_lid_Bin false, hDisj_lid_Bin true,
      hBdrySplit, hImg_Bin1, hInter_X1_M1,
      hImg_TLid false, hImg_TLid true,
      hInnerLift, hBdryVertCrit, hChordless⟩
  have h_s4 : Fc1tpcDiskToolkitProp →
      ∀ (n_amb : ℕ) (K' : ZHCombMan3)
        (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
        (σ'_side : Fin K'.n → ℤ) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
        (vMap : Fin N₂ → Fin K'.n) (K_sd : ZHCombMan3)
        (ι_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
        (sOf : Fin K_sd.n → Finset (Fin K'.n)),
        IsClosedOriSurf2 N₂ tris₂ →
        IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
        IsFC1TPSdRelSpec K' (Finset.univ.image vMap) K_sd ι_sd sOf →
        Fc1tpcBdryAndChordSpec K' ι_K' σ'_side vMap K_sd ι_sd sOf →
        IsFC1CombMan3 (fc1tpcCutMan3 K' vMap K_sd sOf) := by
    clear h_s1 h_s2 h_s3
    intro hToolkit n_amb K' ι_K' σ'_side N₂ tris₂ vMap K_sd ι_sd sOf hOri hTwoSided hSd hSpec
    set C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
    set M₁ : ZHCombMan3 := fc1tpcCutMan3 K' vMap K_sd sOf
    set r := fc1tpcRCut K' vMap K_sd sOf
    set T_cut_raw := fc1tpcCutTetsRaw K' vMap K_sd sOf
    let emb_v : Fin M₁.n → Fin K_sd.n := fun j => (r.symm j).1
    let P_cut : Fin K_sd.n → Prop := fun q =>
      ∃ τ_sd ∈ K_sd.tets,
        (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁)) ∧
        q ∈ zhTetFinset τ_sd

    have hMan_K' := hTwoSided.1
    have hvMap_inj := hTwoSided.2.2.1
    have hNoSubC := hTwoSided.2.2.2.1
    have hTwoSidesTri := hTwoSided.2.2.2.2.2.2.1
    have hDisj_bdry := hTwoSided.2.2.2.2.2.2.2.1
    have hSide_zero := hTwoSided.2.2.2.2.2.2.2.2.1
    clear hTwoSided
    have hMan_sd := hSd.1
    have hsOf_inj := hSd.2.2.2.1
    have hsOf_props := hSd.2.2.2.2.1
    have hFlag_fwd := hSd.2.2.2.2.2.2.1
    have hFlag_bwd := hSd.2.2.2.2.2.2.2.1
    clear hSd
    have hBdryVertCrit := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hChordless := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2
    clear hSpec

    have hCardSdiffSub : ∀ {α : Type} [DecidableEq α] {A B : Finset α},
        A ⊆ B → (B \ A).card = B.card - A.card := by
      intro α _ A B hsub
      have hi : A ∩ B = A := by ext x; simp only [Finset.mem_inter, and_iff_left_iff_imp]; exact fun hx => hsub hx
      rw [Finset.card_sdiff, hi]

    have hemb_v_inj : Function.Injective emb_v :=
      fun _ _ hEq => r.symm.injective (Subtype.ext hEq)

    have hr_right : ∀ j : Fin M₁.n, r (r.symm j) = j := r.apply_symm_apply

    have hemb_v_r : ∀ x : Fc1tpcCutSub K' vMap K_sd sOf, emb_v (r x) = x.1 :=
      fun x => congrArg Subtype.val (r.symm_apply_apply x)

    have hPmapVal : ∀ {α : Type} (P : α → Prop) (L : List α) (hp : ∀ x ∈ L, P x),
        (L.pmap Subtype.mk hp).map Subtype.val = L := by
      intro α P L hp
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.pmap, List.map_cons]
        congr 1
        exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))

    have hAttachVal : ∀ {α : Type} (L : List α), L.attach.map Subtype.val = L := by
      intro α L
      dsimp only [List.attach, List.attachWith]
      exact hPmapVal _ L _

    have hInjOnOfMapNodup : ∀ {α β : Type} {L : List α} {f : α → β},
        (L.map f).Nodup → ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
      intro α β L f hnd
      induction L with
      | nil => intro x hx; exact False.elim (List.not_mem_nil hx)
      | cons hd tl ih =>
        obtain ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
        intro x hx y hy hEq
        rcases List.mem_cons.mp hx with hxhd | hxtl <;>
        rcases List.mem_cons.mp hy with hyhd | hytl
        · rw [hxhd, hyhd]
        · exfalso; rw [hxhd] at hEq
          exact hnot (hEq ▸ List.mem_map_of_mem hytl)
        · exfalso; rw [hyhd] at hEq
          exact hnot (hEq.symm ▸ List.mem_map_of_mem hxtl)
        · exact ih hnd_tl x hxtl y hytl hEq

    
    let liftTet : {τ_sd // τ_sd ∈ T_cut_raw} →
        (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) :=
      fun ⟨τ_sd, hτ⟩ =>
        let h := List.mem_filter.mp hτ
        have h_mem : τ_sd ∈ K_sd.tets := h.1
        have h_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ Finset.univ.image vMap) :=
          of_decide_eq_true h.2
        (r ⟨τ_sd.1, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩,
         r ⟨τ_sd.2.1, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩,
         r ⟨τ_sd.2.2.1, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩,
         r ⟨τ_sd.2.2.2, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩)

    have hM1TetsEq : M₁.tets = T_cut_raw.attach.map liftTet := rfl

    have hLiftTetCoords : ∀ x : {τ_sd // τ_sd ∈ T_cut_raw},
        emb_v (liftTet x).1 = x.1.1 ∧
        emb_v (liftTet x).2.1 = x.1.2.1 ∧
        emb_v (liftTet x).2.2.1 = x.1.2.2.1 ∧
        emb_v (liftTet x).2.2.2 = x.1.2.2.2 := by
      rintro ⟨τ_sd, hτ⟩
      dsimp only [liftTet]
      exact ⟨hemb_v_r _, hemb_v_r _, hemb_v_r _, hemb_v_r _⟩

    have hLiftTetFinset : ∀ x : {τ_sd // τ_sd ∈ T_cut_raw},
        (zhTetFinset (liftTet x)).image emb_v = zhTetFinset x.1 := by
      intro x
      obtain ⟨c0, c1, c2, c3⟩ := hLiftTetCoords x
      rw [zhTetFinset]
      simp only [Finset.image_insert, Finset.image_singleton, c0, c1, c2, c3]
      rfl

    have hM1FilterLen : ∀ F₁ : Finset (Fin M₁.n),
        (M₁.tets.filter (fun τ_M => decide (F₁ ⊆ zhTetFinset τ_M))).length =
        (T_cut_raw.filter (fun τ_sd => decide (F₁.image emb_v ⊆ zhTetFinset τ_sd))).length := by
      intro F₁
      rw [hM1TetsEq, List.filter_map, List.length_map]
      conv_rhs => rw [← hAttachVal T_cut_raw, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun x _ => ?_
      dsimp only [Function.comp_apply]
      simp only [← hLiftTetFinset x, Finset.image_subset_image_iff hemb_v_inj]

    
    have hClause1 : M₁.tets ≠ [] := by
      cases hTrisEq : tris₂ with
      | nil => exact False.elim (hOri.2.1 hTrisEq)
      | cons τ₀ _ =>
        have hτ₀_in : τ₀ ∈ tris₂ := by rw [hTrisEq]; simp
        obtain ⟨hne12, hne23, hne31⟩ := hOri.2.2.2.1 τ₀ hτ₀_in
        let f₀ : Finset (Fin K'.n) := {vMap τ₀.1, vMap τ₀.2.1, vMap τ₀.2.2}
        have hf₀_card : f₀.card = 3 := by
          dsimp only [f₀]
          rw [Finset.card_insert_of_notMem, Finset.card_pair (hvMap_inj.ne hne23)]
          simp [hvMap_inj.ne hne12, hvMap_inj.ne hne31.symm]
        obtain ⟨t_pos, ht_pos, hf₀_sub, hw_pos_all, _⟩ := (hTwoSidesTri τ₀ hτ₀_in).2
        have ht_card : (zhTetFinset t_pos).card = 4 := hMan_K'.2.2.1 t_pos ht_pos
        have hsdiff_ne : (zhTetFinset t_pos \ f₀).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hEmp
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hEmp)
          omega
        obtain ⟨w_p, hw_p_sdiff⟩ := hsdiff_ne
        obtain ⟨hw_p_in, hw_p_not_f₀⟩ := Finset.mem_sdiff.mp hw_p_sdiff
        have hw_p_sgn : σ'_side w_p = 1 := hw_pos_all w_p hw_p_sdiff
        have hw_p_notC : w_p ∉ C'₁ := fun hw_C => by
          have h0 := (hSide_zero w_p).mpr hw_C
          omega
        have hv1_in_t : vMap τ₀.1 ∈ zhTetFinset t_pos := hf₀_sub (by simp [f₀])
        have hv2_in_t : vMap τ₀.2.1 ∈ zhTetFinset t_pos := hf₀_sub (by simp [f₀])
        have ht_inter : (zhTetFinset t_pos ∩ C'₁).Nonempty :=
          ⟨vMap τ₀.1, Finset.mem_inter.mpr ⟨hv1_in_t,
            Finset.mem_image_of_mem vMap (Finset.mem_univ _)⟩⟩
        have hw_ne_v1 : w_p ≠ vMap τ₀.1 := fun hEq => hw_p_not_f₀ (by rw [hEq]; simp [f₀])
        have hw_ne_v2 : w_p ≠ vMap τ₀.2.1 := fun hEq => hw_p_not_f₀ (by rw [hEq]; simp [f₀])
        have hv1_ne_v2 : vMap τ₀.1 ≠ vMap τ₀.2.1 := hvMap_inj.ne hne12
        let s₁ : Finset (Fin K'.n) := {w_p, vMap τ₀.1}
        let s₂ : Finset (Fin K'.n) := {w_p, vMap τ₀.1, vMap τ₀.2.1}
        have hs₁_card : s₁.card = 2 := Finset.card_pair hw_ne_v1
        have hs₂_card : s₂.card = 3 := by
          dsimp only [s₂]
          rw [Finset.card_insert_of_notMem, Finset.card_pair hv1_ne_v2]
          simp [hw_ne_v1, hw_ne_v2]
        have hs01 : ({w_p} : Finset (Fin K'.n)) ⊂ s₁ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨by intro x hx; simp [s₁] at hx ⊢; left; exact hx,
            fun hEq => by have := congrArg Finset.card hEq; simp [hs₁_card] at this⟩
        have hs12 : s₁ ⊂ s₂ :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx => by
                simp only [s₁, s₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                exact hx.elim Or.inl (fun h => Or.inr (Or.inl h)),
             fun hEq => by have := congrArg Finset.card hEq; rw [hs₁_card, hs₂_card] at this; omega⟩
        have hs23 : s₂ ⊂ zhTetFinset t_pos :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨by intro x hx; simp [s₂] at hx; rcases hx with rfl | rfl | rfl <;> assumption,
             fun hEq => by have := congrArg Finset.card hEq; omega⟩
        obtain ⟨τ_sd, hτ_mem, hImg_sOf⟩ :=
          hFlag_bwd t_pos ht_pos ht_inter {w_p} s₁ s₂ (Finset.card_singleton _) hs01 hs12 hs23
        have hτ_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := by
          intro p hp hp_sub
          have hsm : sOf p ∈ ({{w_p}, s₁, s₂, zhTetFinset t_pos} : Finset _) := by
            rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf hp
          have hw_in_p : w_p ∈ sOf p := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsm
            rcases hsm with hEq | hEq | hEq | hEq
            · rw [hEq]; simp
            · rw [hEq]; simp [s₁]
            · rw [hEq]; simp [s₂]
            · rw [hEq]; exact hw_p_in
          exact hw_p_notC (hp_sub hw_in_p)
        have hτ_raw : τ_sd ∈ T_cut_raw :=
          List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hτ_cut⟩
        intro hNil
        rw [hM1TetsEq] at hNil
        have hAttNil := List.map_eq_nil_iff.mp hNil
        have hMemAtt : (⟨τ_sd, hτ_raw⟩ : {τ // τ ∈ T_cut_raw}) ∈ T_cut_raw.attach :=
          List.mem_attach _ _
        rw [hAttNil] at hMemAtt
        exact List.not_mem_nil hMemAtt

    
    have hClause2 : (M₁.tets.map zhTetFinset).Nodup := by
      have hMapImgEq : (M₁.tets.map zhTetFinset).map (fun F => F.image emb_v) =
          T_cut_raw.map zhTetFinset := by
        rw [hM1TetsEq, List.map_map, List.map_map]
        conv_rhs => rw [← hAttachVal T_cut_raw, List.map_map]
        refine List.map_congr_left fun x _ => hLiftTetFinset x
      have hRawNodup : (T_cut_raw.map zhTetFinset).Nodup :=
        hMan_sd.2.1.sublist ((List.filter_sublist).map zhTetFinset)
      rw [← hMapImgEq] at hRawNodup
      exact List.Nodup.of_map _ hRawNodup

    
    have hClause3 : ∀ t ∈ M₁.tets, (zhTetFinset t).card = 4 := by
      intro t ht
      rw [hM1TetsEq] at ht
      rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
      have hc := Finset.card_image_of_injective (zhTetFinset (liftTet x)) hemb_v_inj
      rw [hLiftTetFinset x, hMan_sd.2.2.1 x.1 (List.mem_filter.mp x.2).1] at hc
      exact hc.symm

    
    have hClause4 : ∀ v : Fin M₁.n, ∃ t ∈ M₁.tets, v ∈ zhTetFinset t := by
      intro v
      obtain ⟨τ_sd, hτ_mem, hτ_cut, hv_in⟩ := (r.symm v).2
      have hτ_raw : τ_sd ∈ T_cut_raw :=
        List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hτ_cut⟩
      let x : {τ // τ ∈ T_cut_raw} := ⟨τ_sd, hτ_raw⟩
      have hv_img : emb_v v ∈ (zhTetFinset (liftTet x)).image emb_v := by
        rw [hLiftTetFinset x]; exact hv_in
      rcases Finset.mem_image.mp hv_img with ⟨j, hj_in, hj_eq⟩
      refine ⟨liftTet x, ?_, hemb_v_inj hj_eq ▸ hj_in⟩
      rw [hM1TetsEq]
      exact List.mem_map_of_mem (List.mem_attach _ x)

    
    have hClause5 : ∀ f : Finset (Fin M₁.n), f.card = 3 → (∃ t ∈ M₁.tets, f ⊆ zhTetFinset t) →
        (M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
      intro f hf_card ⟨t_M, ht_M, hf_sub⟩
      have hPos : 0 < (M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨ht_M, decide_eq_true hf_sub⟩)
      rw [hM1TetsEq] at ht_M
      rcases List.mem_map.mp ht_M with ⟨x, _, rfl⟩
      have hf_sd_card : (f.image emb_v).card = 3 := by
        rw [Finset.card_image_of_injective f hemb_v_inj, hf_card]
      have hf_sd_sub : f.image emb_v ⊆ zhTetFinset x.1 := by
        rw [← hLiftTetFinset x]; exact Finset.image_subset_image hf_sub
      have hSd12 := hMan_sd.2.2.2.2.1 (f.image emb_v) hf_sd_card
        ⟨x.1, (List.mem_filter.mp x.2).1, hf_sd_sub⟩
      have hLe : (T_cut_raw.filter (fun τ_sd => decide (f.image emb_v ⊆ zhTetFinset τ_sd))).length ≤
          (K_sd.tets.filter (fun τ_sd => decide (f.image emb_v ⊆ zhTetFinset τ_sd))).length :=
        ((List.filter_sublist).filter _).length_le
      rw [← hM1FilterLen f] at hLe
      rcases hSd12 with h1 | h2 <;> omega

    
    have hClause6 : ∀ t₁ ∈ M₁.tets, ∀ t₂ ∈ M₁.tets, t₁ ≠ t₂ → ∀ a b c : Fin M₁.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
      have hCycInj : ∀ u v w a b c : Fin M₁.n,
          zhEvenCycle3 u v w a b c =
          zhEvenCycle3 (emb_v u) (emb_v v) (emb_v w) (emb_v a) (emb_v b) (emb_v c) := by
        intro u v w a b c
        simp only [zhEvenCycle3, hemb_v_inj.eq_iff]
      have hOriInj : ∀ x : {τ // τ ∈ T_cut_raw}, ∀ a b c : Fin M₁.n,
          zhTetHasOrientedFace (liftTet x) a b c =
          zhTetHasOrientedFace x.1 (emb_v a) (emb_v b) (emb_v c) := by
        intro x a b c
        obtain ⟨c0, c1, c2, c3⟩ := hLiftTetCoords x
        dsimp only [zhTetHasOrientedFace]
        rw [hCycInj, hCycInj, hCycInj, hCycInj, c0, c1, c2, c3]
      intro t₁ ht₁ t₂ ht₂ hne a b c ⟨ho₁, ho₂⟩
      rw [hM1TetsEq] at ht₁ ht₂
      rcases List.mem_map.mp ht₁ with ⟨x₁, _, rfl⟩
      rcases List.mem_map.mp ht₂ with ⟨x₂, _, rfl⟩
      have hx_ne : x₁.1 ≠ x₂.1 := fun hEq => hne (congrArg liftTet (Subtype.ext hEq))
      rw [hOriInj x₁] at ho₁
      rw [hOriInj x₂] at ho₂
      exact hMan_sd.2.2.2.2.2.1 x₁.1 (List.mem_filter.mp x₁.2).1
        x₂.1 (List.mem_filter.mp x₂.2).1 hx_ne (emb_v a) (emb_v b) (emb_v c) ⟨ho₁, ho₂⟩

    
    let lkTrisOf (v : Fin M₁.n) : List (Finset (Fin M₁.n)) :=
      (M₁.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {v})

    have hLkTrisNodup : ∀ v : Fin M₁.n, (lkTrisOf v).Nodup := by
      intro v
      have hSubNd : ((M₁.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map zhTetFinset).Nodup :=
        hClause2.sublist ((List.filter_sublist).map zhTetFinset)
      have hEqMap : lkTrisOf v =
          ((M₁.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map zhTetFinset).map
            (fun A => A \ {v}) := by
        dsimp only [lkTrisOf]; rw [List.map_map]; rfl
      rw [hEqMap]
      refine hSubNd.map_on fun A hA B hB hEq => ?_
      rcases List.mem_map.mp hA with ⟨tA, htA, rfl⟩
      rcases List.mem_map.mp hB with ⟨tB, htB, rfl⟩
      have hvA : v ∈ zhTetFinset tA := of_decide_eq_true (List.mem_filter.mp htA).2
      have hvB : v ∈ zhTetFinset tB := of_decide_eq_true (List.mem_filter.mp htB).2
      have hIns : ∀ S : Finset (Fin M₁.n), v ∈ S → insert v (S \ {v}) = S := by
        intro S hvS; ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hx, _⟩) <;> assumption
        · intro hx; by_cases hxv : x = v
          · left; exact hxv
          · right; exact ⟨hx, hxv⟩
      rw [← hIns _ hvA, ← hIns _ hvB, hEq]

    have hLkTrisChar : ∀ (v : Fin M₁.n) (F : Finset (Fin M₁.n)),
        F ∈ lkTrisOf v ↔
        ∃ τ_sd ∈ T_cut_raw, emb_v v ∈ zhTetFinset τ_sd ∧
          F.image emb_v = zhTetFinset τ_sd \ {emb_v v} := by
      intro v F
      have hImgSdiff : ∀ A : Finset (Fin M₁.n),
          (A \ {v}).image emb_v = A.image emb_v \ {emb_v v} := by
        intro A; ext y
        simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨j, ⟨hj, hjv⟩, rfl⟩
          exact ⟨⟨j, hj, rfl⟩, fun hEq => hjv (hemb_v_inj hEq)⟩
        · rintro ⟨⟨j, hj, rfl⟩, hne⟩
          exact ⟨j, ⟨hj, fun hEq => hne (congrArg emb_v hEq)⟩, rfl⟩
      constructor
      · intro hF
        rcases List.mem_map.mp hF with ⟨t_M, ht_filt, rfl⟩
        obtain ⟨ht_M, hv_dec⟩ := List.mem_filter.mp ht_filt
        have hv_in : v ∈ zhTetFinset t_M := of_decide_eq_true hv_dec
        rw [hM1TetsEq] at ht_M
        rcases List.mem_map.mp ht_M with ⟨x, _, rfl⟩
        refine ⟨x.1, x.2, ?_, ?_⟩
        · rw [← hLiftTetFinset x]; exact Finset.mem_image_of_mem emb_v hv_in
        · rw [hImgSdiff, hLiftTetFinset x]
      · rintro ⟨τ_sd, hτ_raw, hv_sd, hImgEq⟩
        let x : {τ // τ ∈ T_cut_raw} := ⟨τ_sd, hτ_raw⟩
        have hv_img : emb_v v ∈ (zhTetFinset (liftTet x)).image emb_v := by
          rw [hLiftTetFinset x]; exact hv_sd
        rcases Finset.mem_image.mp hv_img with ⟨j, hj_in, hj_eq⟩
        have hv_in : v ∈ zhTetFinset (liftTet x) := hemb_v_inj hj_eq ▸ hj_in
        have hFEq : F = zhTetFinset (liftTet x) \ {v} := by
          apply Finset.image_injective hemb_v_inj
          rw [hImgEq, hImgSdiff, hLiftTetFinset x]
        rw [hFEq]
        refine List.mem_map_of_mem (List.mem_filter.mpr ⟨?_, decide_eq_true hv_in⟩)
        rw [hM1TetsEq]; exact List.mem_map_of_mem (List.mem_attach _ x)

    have hLkBdryEdgesIff : ∀ (v : Fin M₁.n) (e : Finset (Fin M₁.n)),
        e ∈ surf2BdryEdges M₁.n (lkTrisOf v) ↔
          (e.card = 2 ∧ v ∉ e ∧ M₁.isBdryFace (insert v e)) := by
      intro v e
      have hCountIns : v ∉ e →
          ((lkTrisOf v).filter (fun s => decide (e ⊆ s))).length =
          (M₁.tets.filter (fun t => decide (insert v e ⊆ zhTetFinset t))).length := by
        intro hv_not
        dsimp only [lkTrisOf]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr fun t _ => ?_
        have hiff : (v ∈ zhTetFinset t ∧ e ⊆ zhTetFinset t \ {v}) ↔ insert v e ⊆ zhTetFinset t := by
          constructor
          · rintro ⟨hvt, hesub⟩ x hx
            rcases Finset.mem_insert.mp hx with rfl | hxe
            · exact hvt
            · exact (Finset.mem_sdiff.mp (hesub hxe)).1
          · intro hsub
            refine ⟨hsub (Finset.mem_insert_self _ _), fun x hxe => ?_⟩
            exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_of_mem hxe),
              Finset.notMem_singleton.mpr (fun hEq => hv_not (hEq ▸ hxe))⟩
        by_cases hR : insert v e ⊆ zhTetFinset t
        · obtain ⟨h1, h2⟩ := hiff.mpr hR
          simp [hR, h1, h2]
        · have hnotL : ¬ (v ∈ zhTetFinset t ∧ e ⊆ zhTetFinset t \ {v}) := mt hiff.mp hR
          by_cases h1 : v ∈ zhTetFinset t
          · have h2 : ¬ (e ⊆ zhTetFinset t \ {v}) := fun h2 => hnotL ⟨h1, h2⟩
            simp [hR, h1, h2]
          · simp [hR, h1]
      constructor
      · intro he_bdry
        obtain ⟨he_edge, hlen1⟩ := Finset.mem_filter.mp he_bdry
        obtain ⟨hc2, s, hs_lk, he_sub_s⟩ := (Finset.mem_filter.mp he_edge).2
        rcases List.mem_map.mp hs_lk with ⟨t, _, rfl⟩
        have hv_not : v ∉ e := fun hve =>
          (Finset.mem_sdiff.mp (he_sub_s hve)).2 (Finset.mem_singleton_self v)
        rw [hCountIns hv_not] at hlen1
        exact ⟨hc2, hv_not, ⟨by rw [Finset.card_insert_of_notMem hv_not, hc2], hlen1⟩⟩
      · rintro ⟨hc2, hv_not, ⟨_, hlen1⟩⟩
        have hpos : 0 < (M₁.tets.filter (fun t => decide (insert v e ⊆ zhTetFinset t))).length := by
          rw [hlen1]; decide
        obtain ⟨t₀, ht₀_filt⟩ := List.exists_mem_of_length_pos hpos
        obtain ⟨ht₀_mem, hsub_dec⟩ := List.mem_filter.mp ht₀_filt
        have hsub : insert v e ⊆ zhTetFinset t₀ := of_decide_eq_true hsub_dec
        have hv_in : v ∈ zhTetFinset t₀ := hsub (Finset.mem_insert_self _ _)
        have he_sub_sdiff : e ⊆ zhTetFinset t₀ \ {v} := fun x hxe =>
          Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_of_mem hxe),
            Finset.notMem_singleton.mpr (fun hEq => hv_not (hEq ▸ hxe))⟩
        have hs_lk : zhTetFinset t₀ \ {v} ∈ lkTrisOf v :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨ht₀_mem, decide_eq_true hv_in⟩)
        have he_edge : e ∈ surf2Edges M₁.n (lkTrisOf v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, zhTetFinset t₀ \ {v}, hs_lk, he_sub_sdiff⟩
        refine Finset.mem_filter.mpr ⟨he_edge, ?_⟩
        rw [hCountIns hv_not]; exact hlen1

    
    have hClosedSurfIso : ∀ {N₀ N₁ : ℕ} (tris₀ : List (Finset (Fin N₀)))
        (tris₁ : List (Finset (Fin N₁))) (ι : Fin N₀ → Fin N₁),
        IsClosedCombSurf2 N₀ tris₀ →
        IsSimpleGraphConn (surf2Verts N₀ tris₀) tris₀ →
        ((surf2Verts N₀ tris₀).card : ℤ) - ((surf2Edges N₀ tris₀).card : ℤ) + (tris₀.length : ℤ) = 2 →
        Set.InjOn ι (surf2Verts N₀ tris₀ : Set (Fin N₀)) →
        tris₁.Perm (tris₀.map (fun f => f.image ι)) →
        IsClosedCombSurf2 N₁ tris₁ ∧
        IsSimpleGraphConn (surf2Verts N₁ tris₁) tris₁ ∧
        ((surf2Verts N₁ tris₁).card : ℤ) - ((surf2Edges N₁ tris₁).card : ℤ) + (tris₁.length : ℤ) = 2 := by
      intro N₀ N₁ tris₀ tris₁ ι hCl₀ hConn₀ hEuler₀ hInj hPerm
      obtain ⟨hNe₀, hNodup₀, hCard3₀, hMult₀, hLink₀⟩ := hCl₀
      set V₀ := surf2Verts N₀ tris₀
      have hf_sub_V0 : ∀ f ∈ tris₀, f ⊆ V₀ :=
        fun f hf x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hx⟩
      have hImgEq_iff : ∀ {A B : Finset (Fin N₀)}, A ⊆ V₀ → B ⊆ V₀ →
          (A.image ι = B.image ι ↔ A = B) := by
        intro A B hA hB
        refine ⟨fun hEq => ?_, fun hEq => hEq ▸ rfl⟩
        ext x; constructor
        · intro hx
          rcases Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem ι hx) with ⟨y, hy, hyx⟩
          exact hInj (hB hy) (hA hx) hyx ▸ hy
        · intro hx
          rcases Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem ι hx) with ⟨y, hy, hyx⟩
          exact hInj (hA hy) (hB hx) hyx ▸ hy
      have hImgSub_iff : ∀ {A B : Finset (Fin N₀)}, A ⊆ V₀ → B ⊆ V₀ →
          (A.image ι ⊆ B.image ι ↔ A ⊆ B) := by
        intro A B hA hB
        refine ⟨fun hSub x hx => ?_, Finset.image_subset_image⟩
        rcases Finset.mem_image.mp (hSub (Finset.mem_image_of_mem ι hx)) with ⟨y, hy, hyx⟩
        exact hInj (hB hy) (hA hx) hyx ▸ hy
      have hImgMem_iff : ∀ {x : Fin N₀} {B : Finset (Fin N₀)}, x ∈ V₀ → B ⊆ V₀ →
          (ι x ∈ B.image ι ↔ x ∈ B) :=
        fun hx hB => by simpa using hImgSub_iff (Finset.singleton_subset_iff.mpr hx) hB
      have hImgSdiffSing : ∀ {f : Finset (Fin N₀)} {v : Fin N₀}, f ⊆ V₀ → v ∈ V₀ →
          (f \ {v}).image ι = f.image ι \ {ι v} := by
        intro f v hf hv; ext y
        simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun ⟨x, ⟨hxf, hxv⟩, hy⟩ => ⟨⟨x, hxf, hy⟩, fun hEq => hxv (hInj (hf hxf) hv (hy.trans hEq))⟩,
          fun ⟨⟨x, hxf, hy⟩, hne⟩ => ⟨x, ⟨hxf, fun hEq => hne (hy.symm.trans (congrArg ι hEq))⟩, hy⟩⟩
      have hNe₁ : tris₁ ≠ [] := fun hNil => by
        have hlen := hPerm.length_eq; simp [hNil] at hlen
        exact hNe₀ (List.eq_nil_of_length_eq_zero hlen.symm)
      have hNodup₁ : tris₁.Nodup :=
        hPerm.nodup_iff.mpr (hNodup₀.map_on fun f₁ hf₁ f₂ hf₂ hEq =>
          (hImgEq_iff (hf_sub_V0 f₁ hf₁) (hf_sub_V0 f₂ hf₂)).mp hEq)
      have hCard3₁ : ∀ f' ∈ tris₁, f'.card = 3 := by
        intro f' hf'
        rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
        rw [Finset.card_image_of_injOn (hInj.mono (hf_sub_V0 f hf)), hCard3₀ f hf]
      have hVertsEq : surf2Verts N₁ tris₁ = V₀.image ι := by
        ext y; simp only [surf2Verts, V₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨f', hf', hy⟩ => by
            rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            exact ⟨x, ⟨f, hf, hx⟩, rfl⟩,
          fun ⟨x, ⟨f, hf, hx⟩, hy⟩ =>
            hy ▸ ⟨f.image ι, hPerm.mem_iff.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩), Finset.mem_image_of_mem ι hx⟩⟩
      have hSubCountEq : ∀ {e₀ : Finset (Fin N₀)}, e₀ ⊆ V₀ →
          (tris₁.filter (fun f' => decide (e₀.image ι ⊆ f'))).length =
          (tris₀.filter (fun f => decide (e₀ ⊆ f))).length := by
        intro e₀ he₀
        rw [(hPerm.filter _).length_eq, List.filter_map, List.length_map]
        congr 1; refine List.filter_congr fun f hf => ?_
        simp [hImgSub_iff he₀ (hf_sub_V0 f hf)]
      have hEdgesSub : ∀ e₀ ∈ surf2Edges N₀ tris₀, e₀ ⊆ V₀ := by
        intro e₀ he₀
        rcases (Finset.mem_filter.mp he₀).2.2 with ⟨f, hf, hsub⟩
        exact hsub.trans (hf_sub_V0 f hf)
      have hEdgesEq : surf2Edges N₁ tris₁ = (surf2Edges N₀ tris₀).image (fun e => e.image ι) := by
        ext e'; simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hc2, f', hf', hsub'⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
          let e₀ : Finset (Fin N₀) := f.filter (fun x => ι x ∈ e')
          have he₀_sub : e₀ ⊆ f := Finset.filter_subset _ _
          have he₀_img : e₀.image ι = e' := by
            ext y; simp only [e₀, Finset.mem_image, Finset.mem_filter]
            exact ⟨fun ⟨x, ⟨_, hy⟩, hEq⟩ => hEq ▸ hy, fun hy => by
              rcases Finset.mem_image.mp (hsub' hy) with ⟨x, hx, rfl⟩
              exact ⟨x, ⟨hx, hy⟩, rfl⟩⟩
          have he₀_card : e₀.card = 2 := by
            have h := Finset.card_image_of_injOn (f := ι) (hInj.mono (he₀_sub.trans (hf_sub_V0 f hf)))
            rw [he₀_img, hc2] at h; exact h.symm
          exact ⟨e₀, ⟨he₀_card, f, hf, he₀_sub⟩, he₀_img⟩
        · rintro ⟨e₀, ⟨hc2, f, hf, hsub⟩, rfl⟩
          refine ⟨?_, f.image ι, hPerm.mem_iff.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩),
            Finset.image_subset_image hsub⟩
          rw [Finset.card_image_of_injOn (hInj.mono (hsub.trans (hf_sub_V0 f hf))), hc2]
      have hMult₁ : ∀ e' ∈ surf2Edges N₁ tris₁,
          (tris₁.filter (fun f => decide (e' ⊆ f))).length = 2 := by
        intro e' he'; rw [hEdgesEq] at he'
        rcases Finset.mem_image.mp he' with ⟨e₀, he₀, rfl⟩
        rw [hSubCountEq (hEdgesSub e₀ he₀), hMult₀ e₀ he₀]
      have hPushRTG : ∀ {c₀ : List (Finset (Fin N₀))} {c₁ : List (Finset (Fin N₁))},
          (∀ s ∈ c₀, s.image ι ∈ c₁) →
          ∀ {u w : Fin N₀},
            Relation.ReflTransGen (fun a b => ∃ c ∈ c₀, a ∈ c ∧ b ∈ c) u w →
            Relation.ReflTransGen (fun a b => ∃ c ∈ c₁, a ∈ c ∧ b ∈ c) (ι u) (ι w) := by
        intro c₀ c₁ hc u w hrtg
        induction hrtg with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, ha, hb⟩
          exact ih.tail ⟨s.image ι, hc s hs, Finset.mem_image_of_mem ι ha, Finset.mem_image_of_mem ι hb⟩
      have hLink₁ : ∀ v' ∈ surf2Verts N₁ tris₁,
          let lkEdges₁ := (tris₁.filter (fun f => decide (v' ∈ f))).map (fun f => f \ {v'})
          let lkVerts₁ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₁, u ∈ s)
          IsSimpleGraphConn lkVerts₁ lkEdges₁ ∧
          ∀ u ∈ lkVerts₁, (lkEdges₁.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro v' hv'; rw [hVertsEq] at hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        set lkEdges₀ := (tris₀.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        set lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
        set lkEdges₁ := (tris₁.filter (fun f => decide (ι v ∈ f))).map (fun f => f \ {ι v})
        set lkVerts₁ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₁, u ∈ s)
        change IsSimpleGraphConn lkVerts₁ lkEdges₁ ∧
          ∀ u ∈ lkVerts₁, (lkEdges₁.filter (fun s => decide (u ∈ s))).length = 2
        obtain ⟨hlkConn₀, hlkDeg₀⟩ := hLink₀ v hv
        have hlkSubV0 : ∀ s ∈ lkEdges₀, s ⊆ V₀ := by
          intro s hs; rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
          exact Finset.sdiff_subset.trans (hf_sub_V0 f (List.mem_filter.mp hf_filt).1)
        have hlkPerm : lkEdges₁.Perm (lkEdges₀.map (fun s => s.image ι)) := by
          have hp1 : lkEdges₁.Perm
              (((tris₀.map (fun f => f.image ι)).filter (fun f' => decide (ι v ∈ f'))).map
                (fun f' => f' \ {ι v})) := (hPerm.filter _).map _
          have hEqL : ((tris₀.map (fun f => f.image ι)).filter (fun f' => decide (ι v ∈ f'))).map
              (fun f' => f' \ {ι v}) = lkEdges₀.map (fun s => s.image ι) := by
            rw [List.filter_map, List.map_map]; dsimp only [lkEdges₀]; rw [List.map_map]
            have hfEq : tris₀.filter ((fun f' => decide (ι v ∈ f')) ∘ fun f => f.image ι) =
                tris₀.filter (fun f => decide (v ∈ f)) :=
              List.filter_congr fun f hf => by simp [hImgMem_iff hv (hf_sub_V0 f hf)]
            rw [hfEq]
            exact List.map_congr_left fun f hf_filt =>
              (hImgSdiffSing (hf_sub_V0 f (List.mem_filter.mp hf_filt).1) hv).symm
          exact hEqL ▸ hp1
        have hlkVertsEq : lkVerts₁ = lkVerts₀.image ι := by
          ext y; simp only [lkVerts₁, lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨s', hs', hy⟩ => by
              rcases List.mem_map.mp (hlkPerm.mem_iff.mp hs') with ⟨s, hs, rfl⟩
              rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
              exact ⟨u, ⟨s, hs, hu⟩, rfl⟩,
            fun ⟨u, ⟨s, hs, hu⟩, hy⟩ =>
              hy ▸ ⟨s.image ι, hlkPerm.mem_iff.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩), Finset.mem_image_of_mem ι hu⟩⟩
        refine ⟨?_, ?_⟩
        · rw [IsSimpleGraphConn, hlkVertsEq]
          refine ⟨hlkConn₀.1.image ι, fun u' hu' w' hw' => ?_⟩
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
          exact hPushRTG (fun s hs => hlkPerm.mem_iff.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩))
            (hlkConn₀.2 u hu w hw)
        · intro u' hu'; rw [hlkVertsEq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          have hu_V0 : u ∈ V₀ := by
            rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
            exact hlkSubV0 s hs hus
          rw [(hlkPerm.filter _).length_eq, List.filter_map, List.length_map]
          have hfEq : lkEdges₀.filter ((fun s' => decide (ι u ∈ s')) ∘ fun s => s.image ι) =
              lkEdges₀.filter (fun s => decide (u ∈ s)) :=
            List.filter_congr fun s hs => by simp [hImgMem_iff hu_V0 (hlkSubV0 s hs)]
          rw [hfEq]; exact hlkDeg₀ u hu
      have hConn₁ : IsSimpleGraphConn (surf2Verts N₁ tris₁) tris₁ := by
        rw [hVertsEq]; refine ⟨hConn₀.1.image ι, fun u' hu' w' hw' => ?_⟩
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
        exact hPushRTG (fun f hf => hPerm.mem_iff.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩))
          (hConn₀.2 u hu w hw)
      have hEuler₁ : ((surf2Verts N₁ tris₁).card : ℤ) - ((surf2Edges N₁ tris₁).card : ℤ) +
          (tris₁.length : ℤ) = 2 := by
        have hVc : (surf2Verts N₁ tris₁).card = V₀.card := by
          rw [hVertsEq, Finset.card_image_of_injOn hInj]
        have hEc : (surf2Edges N₁ tris₁).card = (surf2Edges N₀ tris₀).card := by
          rw [hEdgesEq, Finset.card_image_of_injOn]
          exact fun s₁ hs₁ s₂ hs₂ hEq => (hImgEq_iff (hEdgesSub s₁ hs₁) (hEdgesSub s₂ hs₂)).mp hEq
        have hTl : tris₁.length = tris₀.length := by rw [hPerm.length_eq, List.length_map]
        rw [hVc, hEc, hTl]; exact hEuler₀
      exact ⟨⟨hNe₁, hNodup₁, hCard3₁, hMult₁, hLink₁⟩, hConn₁, hEuler₁⟩

    
    have hActiveSubVert : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t ∈ K'.tets → (zhTetFinset t ∩ C'₁).Nonempty →
        ∀ A : Finset (Fin K'.n), A ⊆ zhTetFinset t → A.Nonempty → ¬ (A ⊆ C'₁) →
        ∃ x_A : Fc1tpcCutSub K' vMap K_sd sOf, sOf x_A.1 = A := by
      intro t ht_mem ht_inter A hA_sub hA_ne hA_notC
      obtain ⟨w, hw_in_A, hw_notC⟩ := Finset.not_subset.mp hA_notC
      have ht_card : (zhTetFinset t).card = 4 := hMan_K'.2.2.1 t ht_mem
      have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr hA_ne
      have hA_le4 : A.card ≤ 4 := ht_card ▸ Finset.card_le_card hA_sub
      have hPickOut : ∀ B : Finset (Fin K'.n), B ⊆ zhTetFinset t → B.card < 4 →
          ∃ z ∈ zhTetFinset t, z ∉ B := by
        intro B hB_sub hB_lt
        have hsdiff_ne : (zhTetFinset t \ B).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hEmp
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hEmp)
          omega
        rcases hsdiff_ne with ⟨z, hz⟩
        exact ⟨z, (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
      have hBuildFlag : ∃ B₁ B₂ : Finset (Fin K'.n),
          ({w} : Finset (Fin K'.n)) ⊂ B₁ ∧ B₁ ⊂ B₂ ∧ B₂ ⊂ zhTetFinset t ∧
          (A = {w} ∨ A = B₁ ∨ A = B₂ ∨ A = zhTetFinset t) := by
        have hc_cases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
        have hcw_1 : ({w} : Finset (Fin K'.n)).card = 1 := Finset.card_singleton w
        rcases hc_cases with hc1 | hc2 | hc3 | hc4
        · have hA_eq : A = {w} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw_in_A)
              (by rw [hc1, hcw_1])).symm
          obtain ⟨z₁, hz₁_t, hz₁_nw⟩ := hPickOut {w}
            (Finset.singleton_subset_iff.mpr (hA_sub hw_in_A)) (by simp)
          have hc_wz1 : (insert z₁ ({w} : Finset _)).card = 2 := by
            rw [Finset.card_insert_of_notMem hz₁_nw, Finset.card_singleton]
          obtain ⟨z₂, hz₂_t, hz₂_not⟩ := hPickOut (insert z₁ {w})
            (Finset.insert_subset hz₁_t (Finset.singleton_subset_iff.mpr (hA_sub hw_in_A)))
            (by omega)
          let B₁ := insert z₁ ({w} : Finset (Fin K'.n))
          let B₂ := insert z₂ B₁
          have hc_B1 : B₁.card = 2 := hc_wz1
          have hc_B2 : B₂.card = 3 := by rw [Finset.card_insert_of_notMem hz₂_not, hc_wz1]
          refine ⟨B₁, B₂,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _, fun hEq => by
              have := congrArg Finset.card hEq; rw [hcw_1, hc_B1] at this; omega⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _, fun hEq => by
              have := congrArg Finset.card hEq; rw [hc_B1, hc_B2] at this; omega⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset hz₂_t
              (Finset.insert_subset hz₁_t (Finset.singleton_subset_iff.mpr (hA_sub hw_in_A))),
              fun hEq => by have := congrArg Finset.card hEq; rw [hc_B2, ht_card] at this; omega⟩,
            Or.inl hA_eq⟩
        · obtain ⟨z₂, hz₂_t, hz₂_not⟩ := hPickOut A hA_sub (by omega)
          let B₂ := insert z₂ A
          have hc_B2 : B₂.card = 3 := by rw [Finset.card_insert_of_notMem hz₂_not, hc2]
          refine ⟨A, B₂,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hw_in_A, fun hEq => by
              have := congrArg Finset.card hEq; rw [hcw_1, hc2] at this; omega⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _, fun hEq => by
              have := congrArg Finset.card hEq; rw [hc2, hc_B2] at this; omega⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset hz₂_t hA_sub, fun hEq => by
              have := congrArg Finset.card hEq; rw [hc_B2, ht_card] at this; omega⟩,
            Or.inr (Or.inl rfl)⟩
        · have hEr_card : (A.erase w).card = 2 := by rw [Finset.card_erase_of_mem hw_in_A, hc3]
          obtain ⟨z₁, hz₁_er⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase w).card)
          have hz₁_A : z₁ ∈ A := Finset.mem_of_mem_erase hz₁_er
          have hz₁_nw : z₁ ≠ w := Finset.ne_of_mem_erase hz₁_er
          let B₁ : Finset (Fin K'.n) := {w, z₁}
          have hc_B1 : B₁.card = 2 := Finset.card_pair hz₁_nw.symm
          have hB1_sub_A : B₁ ⊆ A := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact hw_in_A
            · rw [Finset.mem_singleton.mp hx2]; exact hz₁_A
          refine ⟨B₁, A,
            Finset.ssubset_iff_subset_ne.mpr ⟨by intro x hx; simp [B₁] at hx ⊢; left; exact hx,
              fun hEq => by have := congrArg Finset.card hEq; rw [hcw_1, hc_B1] at this; omega⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨hB1_sub_A, fun hEq => by
              have := congrArg Finset.card hEq; rw [hc_B1, hc3] at this; omega⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, fun hEq => by
              have := congrArg Finset.card hEq; rw [hc3, ht_card] at this; omega⟩,
            Or.inr (Or.inr (Or.inl rfl))⟩
        · have hA_eq : A = zhTetFinset t := Finset.eq_of_subset_of_card_le hA_sub (by omega)
          obtain ⟨z₁, hz₁_t, hz₁_nw⟩ := hPickOut {w}
            (Finset.singleton_subset_iff.mpr (hA_sub hw_in_A)) (by simp)
          have hc_wz1 : (insert z₁ ({w} : Finset _)).card = 2 := by
            rw [Finset.card_insert_of_notMem hz₁_nw, Finset.card_singleton]
          obtain ⟨z₂, hz₂_t, hz₂_not⟩ := hPickOut (insert z₁ {w})
            (Finset.insert_subset hz₁_t (Finset.singleton_subset_iff.mpr (hA_sub hw_in_A)))
            (by omega)
          let B₁ := insert z₁ ({w} : Finset (Fin K'.n))
          let B₂ := insert z₂ B₁
          have hc_B1 : B₁.card = 2 := hc_wz1
          have hc_B2 : B₂.card = 3 := by rw [Finset.card_insert_of_notMem hz₂_not, hc_wz1]
          refine ⟨B₁, B₂,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _, fun hEq => by
              have := congrArg Finset.card hEq; rw [hcw_1, hc_B1] at this; omega⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _, fun hEq => by
              have := congrArg Finset.card hEq; rw [hc_B1, hc_B2] at this; omega⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset hz₂_t
              (Finset.insert_subset hz₁_t (Finset.singleton_subset_iff.mpr (hA_sub hw_in_A))),
              fun hEq => by have := congrArg Finset.card hEq; rw [hc_B2, ht_card] at this; omega⟩,
            Or.inr (Or.inr (Or.inr hA_eq))⟩
      obtain ⟨B₁, B₂, hs01, hs12, hs23, hA_mem4⟩ := hBuildFlag
      obtain ⟨τ_sd, hτ_mem, hImg_sOf⟩ :=
        hFlag_bwd t ht_mem ht_inter {w} B₁ B₂ (Finset.card_singleton _) hs01 hs12 hs23
      have hτ_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := by
        intro p hp hp_sub
        have hsm : sOf p ∈ ({{w}, B₁, B₂, zhTetFinset t} : Finset _) := by
          rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf hp
        have hw_p : w ∈ sOf p := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsm
          rcases hsm with hEq | hEq | hEq | hEq
          · rw [hEq]; simp
          · rw [hEq]; exact hs01.subset (by simp)
          · rw [hEq]; exact (hs01.subset.trans hs12.subset) (by simp)
          · rw [hEq]; exact hA_sub hw_in_A
        exact hw_notC (hp_sub hw_p)
      have hA_in_img : A ∈ (zhTetFinset τ_sd).image sOf := by
        rw [hImg_sOf]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hA_mem4
      rcases Finset.mem_image.mp hA_in_img with ⟨p_A, hp_A_in, hp_A_eq⟩
      exact ⟨⟨p_A, τ_sd, hτ_mem, hτ_cut, hp_A_in⟩, hp_A_eq⟩

    
    have hUnpack3 : ∀ A : Finset (Fin K'.n), A.card = 3 →
        ∃ a b c : Fin K'.n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ A = {a, b, c} := by
      intro A hA3
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hc2 : (A.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hA3]
      obtain ⟨b, c, hbc, hErEq⟩ := Finset.card_eq_two.mp hc2
      have hb_er : b ∈ A.erase a := by rw [hErEq]; simp
      have hc_er : c ∈ A.erase a := by rw [hErEq]; simp
      refine ⟨a, b, c, (Finset.ne_of_mem_erase hb_er).symm, (Finset.ne_of_mem_erase hc_er).symm, hbc, ?_⟩
      rw [← Finset.insert_erase ha, hErEq]

    have hOrder3 : ∀ S : Finset (Fin K'.n), S.card = 3 → (S ∩ C'₁).Nonempty → ¬ (S ⊆ C'₁) →
        let k := (S ∩ C'₁).card
        (k = 1 ∨ k = 2) ∧
        ∃ φ : Fin 3 → Fin K'.n,
          Function.Injective φ ∧
          Finset.univ.image φ = S ∧
          ∀ i : Fin 3, (φ i ∉ C'₁ ↔ k ≤ i.val) := by
      intro S hS3 hInter hNotSub
      dsimp only
      set k := (S ∩ C'₁).card
      have hDisj : Disjoint (S ∩ C'₁) (S \ C'₁) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      have hUnion : (S ∩ C'₁) ∪ (S \ C'₁) = S := by
        ext x; by_cases hx : x ∈ C'₁ <;> simp [hx]
      have hCardSum : k + (S \ C'₁).card = 3 := by
        have h := Finset.card_union_of_disjoint hDisj
        rw [hUnion, hS3] at h; exact h.symm
      have hk_ge1 : 1 ≤ k := Finset.card_pos.mpr hInter
      obtain ⟨w_out, hw_S, hw_notC⟩ := Finset.not_subset.mp hNotSub
      have hsdiff_ge1 : 1 ≤ (S \ C'₁).card :=
        Finset.card_pos.mpr ⟨w_out, Finset.mem_sdiff.mpr ⟨hw_S, hw_notC⟩⟩
      have hk12 : k = 1 ∨ k = 2 := by omega
      have hImg3 : ∀ a₀ a₁ a₂ : Fin K'.n,
          (Finset.univ : Finset (Fin 3)).image
            (fun i : Fin 3 => if i.val = 0 then a₀ else if i.val = 1 then a₁ else a₂) =
          {a₀, a₁, a₂} := by
        intro a₀ a₁ a₂; ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · rintro (h | h | h)
          · exact ⟨0, by simp [h]⟩
          · exact ⟨1, by simp [h]⟩
          · exact ⟨2, by simp [h]⟩
      refine ⟨hk12, ?_⟩
      rcases hk12 with hk1 | hk2
      · obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hk1
        obtain ⟨a₁, a₂, ha12, hsdiff_eq⟩ := Finset.card_eq_two.mp (by omega : (S \ C'₁).card = 2)
        have ha₀_C : a₀ ∈ C'₁ := (Finset.mem_inter.mp (ha₀_eq ▸ Finset.mem_singleton_self _)).2
        have ha₁_nC : a₁ ∉ C'₁ := (Finset.mem_sdiff.mp (by rw [hsdiff_eq]; simp)).2
        have ha₂_nC : a₂ ∉ C'₁ := (Finset.mem_sdiff.mp (by rw [hsdiff_eq]; simp)).2
        have ha01 : a₀ ≠ a₁ := fun h => ha₁_nC (h ▸ ha₀_C)
        have ha02 : a₀ ≠ a₂ := fun h => ha₂_nC (h ▸ ha₀_C)
        let φ : Fin 3 → Fin K'.n := fun i =>
          if i.val = 0 then a₀ else if i.val = 1 then a₁ else a₂
        refine ⟨φ, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [φ] at hij <;>
            first | rfl | exact False.elim (ha01 hij) | exact False.elim (ha01.symm hij) |
              exact False.elim (ha02 hij) | exact False.elim (ha02.symm hij) |
              exact False.elim (ha12 hij) | exact False.elim (ha12.symm hij)
        · rw [hImg3 a₀ a₁ a₂, ← hUnion, ha₀_eq, hsdiff_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        · intro i; rw [hk1]; fin_cases i <;> simp [φ, ha₀_C, ha₁_nC, ha₂_nC]
      · obtain ⟨a₀, a₁, ha01, hinter_eq⟩ := Finset.card_eq_two.mp hk2
        obtain ⟨a₂, hsdiff_eq⟩ := Finset.card_eq_one.mp (by omega : (S \ C'₁).card = 1)
        have ha₀_C : a₀ ∈ C'₁ := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
        have ha₁_C : a₁ ∈ C'₁ := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
        have ha₂_nC : a₂ ∉ C'₁ := (Finset.mem_sdiff.mp (hsdiff_eq ▸ Finset.mem_singleton_self _)).2
        have ha02 : a₀ ≠ a₂ := fun h => ha₂_nC (h ▸ ha₀_C)
        have ha12 : a₁ ≠ a₂ := fun h => ha₂_nC (h ▸ ha₁_C)
        let φ : Fin 3 → Fin K'.n := fun i =>
          if i.val = 0 then a₀ else if i.val = 1 then a₁ else a₂
        refine ⟨φ, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [φ] at hij <;>
            first | rfl | exact False.elim (ha01 hij) | exact False.elim (ha01.symm hij) |
              exact False.elim (ha02 hij) | exact False.elim (ha02.symm hij) |
              exact False.elim (ha12 hij) | exact False.elim (ha12.symm hij)
        · rw [hImg3 a₀ a₁ a₂, ← hUnion, hinter_eq, hsdiff_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
        · intro i; rw [hk2]; fin_cases i <;> simp [φ, ha₀_C, ha₁_C, ha₂_nC]

    have hOrder4 : ∀ S : Finset (Fin K'.n), S.card = 4 → (S ∩ C'₁).Nonempty → ¬ (S ⊆ C'₁) →
        let k := (S ∩ C'₁).card
        (k = 1 ∨ k = 2 ∨ k = 3) ∧
        ∃ φ : Fin 4 → Fin K'.n,
          Function.Injective φ ∧
          Finset.univ.image φ = S ∧
          ∀ i : Fin 4, (φ i ∉ C'₁ ↔ k ≤ i.val) := by
      intro S hS4 hInter hNotSub
      dsimp only
      set k := (S ∩ C'₁).card
      have hDisj : Disjoint (S ∩ C'₁) (S \ C'₁) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      have hUnion : (S ∩ C'₁) ∪ (S \ C'₁) = S := by
        ext x; by_cases hx : x ∈ C'₁ <;> simp [hx]
      have hCardSum : k + (S \ C'₁).card = 4 := by
        have h := Finset.card_union_of_disjoint hDisj
        rw [hUnion, hS4] at h; exact h.symm
      have hk_ge1 : 1 ≤ k := Finset.card_pos.mpr hInter
      obtain ⟨w_out, hw_S, hw_notC⟩ := Finset.not_subset.mp hNotSub
      have hsdiff_ge1 : 1 ≤ (S \ C'₁).card :=
        Finset.card_pos.mpr ⟨w_out, Finset.mem_sdiff.mpr ⟨hw_S, hw_notC⟩⟩
      have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      have hImg4 : ∀ a₀ a₁ a₂ a₃ : Fin K'.n,
          (Finset.univ : Finset (Fin 4)).image
            (fun i : Fin 4 =>
              if i.val = 0 then a₀ else if i.val = 1 then a₁ else if i.val = 2 then a₂ else a₃) =
          {a₀, a₁, a₂, a₃} := by
        intro a₀ a₁ a₂ a₃; ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · rintro (h | h | h | h)
          · exact ⟨0, by simp [h]⟩
          · exact ⟨1, by simp [h]⟩
          · exact ⟨2, by simp [h]⟩
          · exact ⟨3, by simp [h]⟩
      refine ⟨hk123, ?_⟩
      rcases hk123 with hk1 | hk2 | hk3
      · obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hk1
        obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, hsdiff_eq⟩ := hUnpack3 (S \ C'₁) (by omega)
        have ha₀_C : a₀ ∈ C'₁ := (Finset.mem_inter.mp (ha₀_eq ▸ Finset.mem_singleton_self _)).2
        have ha₁_nC : a₁ ∉ C'₁ := (Finset.mem_sdiff.mp (by rw [hsdiff_eq]; simp)).2
        have ha₂_nC : a₂ ∉ C'₁ := (Finset.mem_sdiff.mp (by rw [hsdiff_eq]; simp)).2
        have ha₃_nC : a₃ ∉ C'₁ := (Finset.mem_sdiff.mp (by rw [hsdiff_eq]; simp)).2
        have ha01 : a₀ ≠ a₁ := fun h => ha₁_nC (h ▸ ha₀_C)
        have ha02 : a₀ ≠ a₂ := fun h => ha₂_nC (h ▸ ha₀_C)
        have ha03 : a₀ ≠ a₃ := fun h => ha₃_nC (h ▸ ha₀_C)
        let φ : Fin 4 → Fin K'.n := fun i =>
          if i.val = 0 then a₀ else if i.val = 1 then a₁ else if i.val = 2 then a₂ else a₃
        refine ⟨φ, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [φ] at hij <;>
            first | rfl | exact False.elim (ha01 hij) | exact False.elim (ha01.symm hij) |
              exact False.elim (ha02 hij) | exact False.elim (ha02.symm hij) |
              exact False.elim (ha03 hij) | exact False.elim (ha03.symm hij) |
              exact False.elim (ha12 hij) | exact False.elim (ha12.symm hij) |
              exact False.elim (ha13 hij) | exact False.elim (ha13.symm hij) |
              exact False.elim (ha23 hij) | exact False.elim (ha23.symm hij)
        · rw [hImg4 a₀ a₁ a₂ a₃, ← hUnion, ha₀_eq, hsdiff_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        · intro i; rw [hk1]; fin_cases i <;> simp [φ, ha₀_C, ha₁_nC, ha₂_nC, ha₃_nC]
      · obtain ⟨a₀, a₁, ha01, hinter_eq⟩ := Finset.card_eq_two.mp hk2
        obtain ⟨a₂, a₃, ha23, hsdiff_eq⟩ := Finset.card_eq_two.mp (by omega : (S \ C'₁).card = 2)
        have ha₀_C : a₀ ∈ C'₁ := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
        have ha₁_C : a₁ ∈ C'₁ := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
        have ha₂_nC : a₂ ∉ C'₁ := (Finset.mem_sdiff.mp (by rw [hsdiff_eq]; simp)).2
        have ha₃_nC : a₃ ∉ C'₁ := (Finset.mem_sdiff.mp (by rw [hsdiff_eq]; simp)).2
        have ha02 : a₀ ≠ a₂ := fun h => ha₂_nC (h ▸ ha₀_C)
        have ha03 : a₀ ≠ a₃ := fun h => ha₃_nC (h ▸ ha₀_C)
        have ha12 : a₁ ≠ a₂ := fun h => ha₂_nC (h ▸ ha₁_C)
        have ha13 : a₁ ≠ a₃ := fun h => ha₃_nC (h ▸ ha₁_C)
        let φ : Fin 4 → Fin K'.n := fun i =>
          if i.val = 0 then a₀ else if i.val = 1 then a₁ else if i.val = 2 then a₂ else a₃
        refine ⟨φ, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [φ] at hij <;>
            first | rfl | exact False.elim (ha01 hij) | exact False.elim (ha01.symm hij) |
              exact False.elim (ha02 hij) | exact False.elim (ha02.symm hij) |
              exact False.elim (ha03 hij) | exact False.elim (ha03.symm hij) |
              exact False.elim (ha12 hij) | exact False.elim (ha12.symm hij) |
              exact False.elim (ha13 hij) | exact False.elim (ha13.symm hij) |
              exact False.elim (ha23 hij) | exact False.elim (ha23.symm hij)
        · rw [hImg4 a₀ a₁ a₂ a₃, ← hUnion, hinter_eq, hsdiff_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
        · intro i; rw [hk2]; fin_cases i <;> simp [φ, ha₀_C, ha₁_C, ha₂_nC, ha₃_nC]
      · obtain ⟨a₀, a₁, a₂, ha01, ha02, ha12, hinter_eq⟩ := hUnpack3 (S ∩ C'₁) hk3
        obtain ⟨a₃, hsdiff_eq⟩ := Finset.card_eq_one.mp (by omega : (S \ C'₁).card = 1)
        have ha₀_C : a₀ ∈ C'₁ := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
        have ha₁_C : a₁ ∈ C'₁ := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
        have ha₂_C : a₂ ∈ C'₁ := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
        have ha₃_nC : a₃ ∉ C'₁ := (Finset.mem_sdiff.mp (hsdiff_eq ▸ Finset.mem_singleton_self _)).2
        have ha03 : a₀ ≠ a₃ := fun h => ha₃_nC (h ▸ ha₀_C)
        have ha13 : a₁ ≠ a₃ := fun h => ha₃_nC (h ▸ ha₁_C)
        have ha23 : a₂ ≠ a₃ := fun h => ha₃_nC (h ▸ ha₂_C)
        let φ : Fin 4 → Fin K'.n := fun i =>
          if i.val = 0 then a₀ else if i.val = 1 then a₁ else if i.val = 2 then a₂ else a₃
        refine ⟨φ, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [φ] at hij <;>
            first | rfl | exact False.elim (ha01 hij) | exact False.elim (ha01.symm hij) |
              exact False.elim (ha02 hij) | exact False.elim (ha02.symm hij) |
              exact False.elim (ha03 hij) | exact False.elim (ha03.symm hij) |
              exact False.elim (ha12 hij) | exact False.elim (ha12.symm hij) |
              exact False.elim (ha13 hij) | exact False.elim (ha13.symm hij) |
              exact False.elim (ha23 hij) | exact False.elim (ha23.symm hij)
        · rw [hImg4 a₀ a₁ a₂ a₃, ← hUnion, hinter_eq, hsdiff_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
        · intro i; rw [hk3]; fin_cases i <;> simp [φ, ha₀_C, ha₁_C, ha₂_C, ha₃_nC]

    
    have hMask4_inj : Function.Injective fc1tpcMaskSet4 := by decide
    have hMask4_1 : ∀ i₀ : Fin 4,
        fc1tpcMaskSet4 ⟨(2 ^ i₀.val) % 16, Nat.mod_lt _ (by decide)⟩ = {i₀} := by decide
    have hMask4_2 : ∀ i₀ i₁ : Fin 4, i₁ ≠ i₀ →
        fc1tpcMaskSet4 ⟨(2 ^ i₀.val + 2 ^ i₁.val) % 16, Nat.mod_lt _ (by decide)⟩ = {i₀, i₁} := by
      decide
    have hMask4_3 : ∀ i₀ i₁ i₂ : Fin 4, i₁ ≠ i₀ → i₂ ≠ i₀ ∧ i₂ ≠ i₁ →
        fc1tpcMaskSet4 ⟨(2 ^ i₀.val + 2 ^ i₁.val + 2 ^ i₂.val) % 16, Nat.mod_lt _ (by decide)⟩ =
          {i₀, i₁, i₂} := by decide

    have hMask3_inj : ∀ m₁ m₂ : Fin 10, 2 ≤ m₁.val → 2 ≤ m₂.val →
        fc1tpcMaskSet3 m₁ = fc1tpcMaskSet3 m₂ → m₁ = m₂ := by decide
    have hMask3_1 : ∀ i₀ : Fin 3,
        fc1tpcMaskSet3 ⟨(2 + 2 ^ i₀.val) % 10, Nat.mod_lt _ (by decide)⟩ = {i₀} := by decide
    have hMask3_2 : ∀ i₀ i₁ : Fin 3, i₁ ≠ i₀ →
        fc1tpcMaskSet3 ⟨(2 + 2 ^ i₀.val + 2 ^ i₁.val) % 10, Nat.mod_lt _ (by decide)⟩ =
          {i₀, i₁} := by decide
    have hMask3_ge2_1 : ∀ i₀ : Fin 3,
        2 ≤ (⟨(2 + 2 ^ i₀.val) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).val := by decide
    have hMask3_ge2_2 : ∀ i₀ i₁ : Fin 3, i₁ ≠ i₀ →
        2 ≤ (⟨(2 + 2 ^ i₀.val + 2 ^ i₁.val) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).val := by
      decide

    
    have hClause7 : ∀ v : Fin M₁.n,
        let lkTris := lkTrisOf v
        ((∀ f : Finset (Fin M₁.n), M₁.isBdryFace f → v ∉ f) →
          IsClosedCombSurf2 M₁.n lkTris ∧
          IsSimpleGraphConn (surf2Verts M₁.n lkTris) lkTris ∧
          ((surf2Verts M₁.n lkTris).card : ℤ) - ((surf2Edges M₁.n lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2) ∧
        ((∃ f : Finset (Fin M₁.n), M₁.isBdryFace f ∧ v ∈ f) →
          IsCombDisk2 M₁.n lkTris ∧
          (∀ e : Finset (Fin M₁.n),
            e ∈ surf2BdryEdges M₁.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ M₁.isBdryFace (insert v e))) ∧
          M₁.closedStar v ∩ M₁.bdryCarrier =
            {w : Fin M₁.n → ℝ | ∃ f : Finset (Fin M₁.n),
              M₁.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier M₁.n f}) := by
      intro v
      dsimp only
      let q : Fc1tpcCutSub K' vMap K_sd sOf := r.symm v
      have hrq : r q = v := hr_right v
      have hq_val : emb_v v = q.1 := rfl

      by_cases hq_inter : (sOf q.1 ∩ C'₁).Nonempty
      · 
        have hv_is_bdry : ∃ F₁ : Finset (Fin M₁.n), M₁.isBdryFace F₁ ∧ v ∈ F₁ :=
          hrq ▸ (hBdryVertCrit q).2 hq_inter
        refine ⟨fun hNoBdry => ?_, fun hvB => ⟨?_, hLkBdryEdgesIff v, hChordless v hvB⟩⟩
        · rcases hv_is_bdry with ⟨F₁, hF₁, hvF₁⟩
          exact False.elim (hNoBdry F₁ hF₁ hvF₁)
        · 
          obtain ⟨τ_q_witness, _, hτ_q_cut, hq_in_witness⟩ := q.2
          have hq_not_subC : ¬ (sOf q.1 ⊆ C'₁) := hτ_q_cut q.1 hq_in_witness
          obtain ⟨w_q_out, hw_q_in, hw_q_notC⟩ := Finset.not_subset.mp hq_not_subC
          rcases hq_inter with ⟨z_q_inC, hz_q_inter⟩
          obtain ⟨hz_q_in, hz_q_C⟩ := Finset.mem_inter.mp hz_q_inter
          have hzw_ne : z_q_inC ≠ w_q_out := fun hEq => hw_q_notC (hEq ▸ hz_q_C)
          have hq_card_ge2 : 2 ≤ (sOf q.1).card := by
            have hsub : ({z_q_inC, w_q_out} : Finset _) ⊆ sOf q.1 := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
              · exact hz_q_in
              · rw [Finset.mem_singleton.mp hx2]; exact hw_q_in
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hzw_ne] at hle; exact hle
          obtain ⟨t_parent, ht_parent, hq_sub_parent⟩ := (hsOf_props q.1).2.1
          have hq_card_le4 : (sOf q.1).card ≤ 4 :=
            hMan_K'.2.2.1 t_parent ht_parent ▸ Finset.card_le_card hq_sub_parent
          have hq_inter' : (sOf q.1 ∩ C'₁).Nonempty := ⟨z_q_inC, hz_q_inter⟩
          have hCardCases : (sOf q.1).card = 4 ∨ (sOf q.1).card = 3 ∨ (sOf q.1).card = 2 := by
            omega

          rcases hCardCases with hc4 | hc3 | hc2
          · 
            have hs_eq_t : sOf q.1 = zhTetFinset t_parent :=
              Finset.eq_of_subset_of_card_le hq_sub_parent
                (by rw [hMan_K'.2.2.1 t_parent ht_parent, hc4])
            have ht_inter : (zhTetFinset t_parent ∩ C'₁).Nonempty := hs_eq_t ▸ hq_inter'
            have ht_notSub : ¬ (zhTetFinset t_parent ⊆ C'₁) := hNoSubC t_parent ht_parent
            obtain ⟨hk123, φ, hφ_inj, hφ_img, hφ_notC⟩ :=
              hOrder4 (zhTetFinset t_parent) (hMan_K'.2.2.1 t_parent ht_parent) ht_inter ht_notSub
            set k := (zhTetFinset t_parent ∩ C'₁).card
            set modelTris4 := (fc1tpcTetCutRaw k).map
              (fun x => ({x.1, x.2.1, x.2.2} : Finset (Fin 16)))
            have hDisk4 : IsCombDisk2 16 modelTris4 := hToolkit.2.1 k hk123
            have hφ_in_t : ∀ i : Fin 4, φ i ∈ zhTetFinset t_parent := by
              intro i; rw [← hφ_img]; exact Finset.mem_image_of_mem φ (Finset.mem_univ i)
            let ι_4 : Fin 16 → Fin M₁.n := fun m =>
              let A := (fc1tpcMaskSet4 m).image φ
              if hA : A.Nonempty ∧ ¬ (A ⊆ C'₁) then
                r (Classical.choose (hActiveSubVert t_parent ht_parent ht_inter A
                  (by intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hφ_in_t i)
                  hA.1 hA.2))
              else v
            have hι4_spec : ∀ (m : Fin 16),
                ((fc1tpcMaskSet4 m).image φ).Nonempty →
                ¬ ((fc1tpcMaskSet4 m).image φ ⊆ C'₁) →
                sOf (emb_v (ι_4 m)) = (fc1tpcMaskSet4 m).image φ := by
              intro m hne hnC
              have hcond : ((fc1tpcMaskSet4 m).image φ).Nonempty ∧
                  ¬ ((fc1tpcMaskSet4 m).image φ ⊆ C'₁) := ⟨hne, hnC⟩
              dsimp only [ι_4]
              rw [dif_pos hcond, hemb_v_r]
              exact Classical.choose_spec (hActiveSubVert t_parent ht_parent ht_inter
                ((fc1tpcMaskSet4 m).image φ)
                (by intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hφ_in_t i)
                hne hnC)
            have hVertMaskActive : ∀ m ∈ surf2Verts 16 modelTris4,
                ((fc1tpcMaskSet4 m).image φ).Nonempty ∧
                ¬ ((fc1tpcMaskSet4 m).image φ ⊆ C'₁) := by
              intro m hm
              rcases (Finset.mem_filter.mp hm).2 with ⟨f, hf, hmf⟩
              rcases List.mem_map.mp hf with ⟨tri, htri, rfl⟩
              simp only [fc1tpcTetCutRaw, List.mem_flatMap, List.mem_map, List.mem_filter,
                List.mem_finRange, true_and, decide_eq_true_eq] at htri
              rcases htri with ⟨i₀, hi₀_ge, i₁, hi₁_ne, i₂, hi₂_ne, rfl⟩
              have hi₀_notC : φ i₀ ∉ C'₁ := (hφ_notC i₀).mpr hi₀_ge
              have hi₀_in_mask : i₀ ∈ fc1tpcMaskSet4 m := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmf
                rcases hmf with hm_eq | hm_eq | hm_eq
                · rw [hm_eq, hMask4_1 i₀]; simp
                · rw [hm_eq, hMask4_2 i₀ i₁ hi₁_ne]; simp
                · rw [hm_eq, hMask4_3 i₀ i₁ i₂ hi₁_ne hi₂_ne]; simp
              have hφ0_in : φ i₀ ∈ (fc1tpcMaskSet4 m).image φ :=
                Finset.mem_image_of_mem φ hi₀_in_mask
              exact ⟨⟨φ i₀, hφ0_in⟩, fun hsub => hi₀_notC (hsub hφ0_in)⟩
            have hInj4 : Set.InjOn ι_4 (surf2Verts 16 modelTris4 : Set (Fin 16)) := by
              intro m₁ hm₁ m₂ hm₂ hEq
              obtain ⟨hne₁, hnC₁⟩ := hVertMaskActive m₁ hm₁
              obtain ⟨hne₂, hnC₂⟩ := hVertMaskActive m₂ hm₂
              have hsEq : (fc1tpcMaskSet4 m₁).image φ = (fc1tpcMaskSet4 m₂).image φ := by
                rw [← hι4_spec m₁ hne₁ hnC₁, ← hι4_spec m₂ hne₂ hnC₂, hEq]
              exact hMask4_inj (Finset.image_injective hφ_inj hsEq)
            have hMap4Nodup : (modelTris4.map (fun f => f.image ι_4)).Nodup := by
              refine hDisk4.2.1.map_on fun f₁ hf₁ f₂ hf₂ hEq => ?_
              have hf1_sub : f₁ ⊆ surf2Verts 16 modelTris4 :=
                fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, f₁, hf₁, hx⟩
              have hf2_sub : f₂ ⊆ surf2Verts 16 modelTris4 :=
                fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, f₂, hf₂, hx⟩
              ext x; constructor
              · intro hx
                rcases Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem ι_4 hx) with ⟨y, hy, hyx⟩
                exact hInj4 (hf2_sub hy) (hf1_sub hx) hyx ▸ hy
              · intro hx
                rcases Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem ι_4 hx) with ⟨y, hy, hyx⟩
                exact hInj4 (hf1_sub hy) (hf2_sub hx) hyx ▸ hy
            have hPerm4 : (lkTrisOf v).Perm (modelTris4.map (fun f => f.image ι_4)) := by
              rw [List.perm_ext_iff_of_nodup (hLkTrisNodup v) hMap4Nodup]
              intro F
              constructor
              · intro hF_lk
                obtain ⟨τ_sd, hτ_raw, hv_sd, hF_img⟩ := (hLkTrisChar v F).mp hF_lk
                rw [hq_val] at hv_sd hF_img
                obtain ⟨hτ_mem, hτ_cut_dec⟩ := List.mem_filter.mp hτ_raw
                have hτ_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := of_decide_eq_true hτ_cut_dec
                obtain ⟨t', p₀, p₁, p₂, p₃, ht'_mem, hτ_set, hcp0, hp01, hp12, hp23, hp3⟩ :=
                  (hFlag_fwd τ_sd hτ_mem).2 ⟨q.1, hv_sd, hq_inter'⟩
                have hlt01 := Finset.card_lt_card hp01
                have hlt12 := Finset.card_lt_card hp12
                have hlt23 := Finset.card_lt_card hp23
                have hcp3 : (sOf p₃).card = 4 := by rw [hp3]; exact hMan_K'.2.2.1 t' ht'_mem
                have hq_eq_p3 : q.1 = p₃ := by
                  have hq_mem := hv_sd; rw [hτ_set] at hq_mem
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
                  rcases hq_mem with hEq | hEq | hEq | hEq
                  · exfalso; rw [hEq] at hc4; omega
                  · exfalso; rw [hEq] at hc4; omega
                  · exfalso; rw [hEq] at hc4; omega
                  · exact hEq
                have ht'_eq : zhTetFinset t' = zhTetFinset t_parent := by
                  rw [← hp3, ← hq_eq_p3, hs_eq_t]
                have hp0_in : p₀ ∈ zhTetFinset τ_sd := by rw [hτ_set]; simp
                obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hcp0
                have hx₀_notC : x₀ ∉ C'₁ := fun hxC =>
                  hτ_cut p₀ hp0_in (by rw [hx₀_eq]; exact Finset.singleton_subset_iff.mpr hxC)
                have hx₀_in_t : x₀ ∈ zhTetFinset t_parent := by
                  rw [← ht'_eq, ← hp3]
                  exact (hp01.subset.trans (hp12.subset.trans hp23.subset))
                    (hx₀_eq ▸ Finset.mem_singleton_self _)
                have hcp1 : (sOf p₁).card = 2 := by omega
                have hcp2 : (sOf p₂).card = 3 := by omega
                have hc_er1 : ((sOf p₁).erase x₀).card = 1 := by
                  rw [Finset.card_erase_of_mem (hp01.subset (hx₀_eq ▸ Finset.mem_singleton_self _)), hcp1]
                obtain ⟨x₁, hx₁_er⟩ := Finset.card_eq_one.mp hc_er1
                have hx₁_ne0 : x₁ ≠ x₀ :=
                  Finset.ne_of_mem_erase (hx₁_er ▸ Finset.mem_singleton_self _)
                have hp1_eq : sOf p₁ = {x₀, x₁} := by
                  rw [← Finset.insert_erase (hp01.subset (hx₀_eq ▸ Finset.mem_singleton_self _)), hx₁_er]
                have hc_sdiff2 : (sOf p₂ \ sOf p₁).card = 1 := by
                  rw [hCardSdiffSub hp12.subset, hcp2, hcp1]
                obtain ⟨x₂, hx₂_sd⟩ := Finset.card_eq_one.mp hc_sdiff2
                have hx₂_sdiff : x₂ ∈ sOf p₂ \ sOf p₁ := hx₂_sd ▸ Finset.mem_singleton_self _
                have hx₂_not_p1 : x₂ ∉ sOf p₁ := (Finset.mem_sdiff.mp hx₂_sdiff).2
                have hx₂_ne0 : x₂ ≠ x₀ := fun h => hx₂_not_p1 (by rw [hp1_eq, h]; simp)
                have hx₂_ne1 : x₂ ≠ x₁ := fun h => hx₂_not_p1 (by rw [hp1_eq, h]; simp)
                have hp2_eq : sOf p₂ = {x₀, x₁, x₂} := by
                  have hsub : ({x₀, x₁, x₂} : Finset _) ⊆ sOf p₂ := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl
                    · exact hp12.subset (by rw [hp1_eq]; simp)
                    · exact hp12.subset (by rw [hp1_eq]; simp)
                    · exact (Finset.mem_sdiff.mp hx₂_sdiff).1
                  have hc_3 : ({x₀, x₁, x₂} : Finset _).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_pair hx₂_ne1.symm]
                    simp [hx₁_ne0.symm, hx₂_ne0.symm]
                  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                have hx₁_in_t : x₁ ∈ zhTetFinset t_parent := by
                  rw [← ht'_eq, ← hp3]; exact (hp12.subset.trans hp23.subset) (by rw [hp1_eq]; simp)
                have hx₂_in_t : x₂ ∈ zhTetFinset t_parent := by
                  rw [← ht'_eq, ← hp3]; exact hp23.subset (by rw [hp2_eq]; simp)
                rcases Finset.mem_image.mp (hφ_img.symm ▸ hx₀_in_t) with ⟨i₀, _, hi₀_eq⟩
                rcases Finset.mem_image.mp (hφ_img.symm ▸ hx₁_in_t) with ⟨i₁, _, hi₁_eq⟩
                rcases Finset.mem_image.mp (hφ_img.symm ▸ hx₂_in_t) with ⟨i₂, _, hi₂_eq⟩
                have hi₀_ge : k ≤ i₀.val := (hφ_notC i₀).mp (hi₀_eq.symm ▸ hx₀_notC)
                have hi₁_ne : i₁ ≠ i₀ := fun h => hx₁_ne0 (by rw [← hi₁_eq, ← hi₀_eq, h])
                have hi₂_ne : i₂ ≠ i₀ ∧ i₂ ≠ i₁ :=
                  ⟨fun h => hx₂_ne0 (by rw [← hi₂_eq, ← hi₀_eq, h]),
                   fun h => hx₂_ne1 (by rw [← hi₂_eq, ← hi₁_eq, h])⟩
                let m₀ : Fin 16 := ⟨(2 ^ i₀.val) % 16, Nat.mod_lt _ (by decide)⟩
                let m₁ : Fin 16 := ⟨(2 ^ i₀.val + 2 ^ i₁.val) % 16, Nat.mod_lt _ (by decide)⟩
                let m₂ : Fin 16 := ⟨(2 ^ i₀.val + 2 ^ i₁.val + 2 ^ i₂.val) % 16, Nat.mod_lt _ (by decide)⟩
                have hTriMem : (m₀, m₁, m₂) ∈ fc1tpcTetCutRaw k := by
                  simp only [fc1tpcTetCutRaw, List.mem_flatMap, List.mem_map, List.mem_filter,
                    List.mem_finRange, true_and, decide_eq_true_eq]
                  exact ⟨i₀, hi₀_ge, i₁, hi₁_ne, i₂, hi₂_ne, rfl⟩
                have hf_in_model : ({m₀, m₁, m₂} : Finset (Fin 16)) ∈ modelTris4 :=
                  List.mem_map.mpr ⟨(m₀, m₁, m₂), hTriMem, rfl⟩
                have hm0_v : m₀ ∈ surf2Verts 16 modelTris4 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, {m₀, m₁, m₂}, hf_in_model, by simp⟩
                have hm1_v : m₁ ∈ surf2Verts 16 modelTris4 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, {m₀, m₁, m₂}, hf_in_model, by simp⟩
                have hm2_v : m₂ ∈ surf2Verts 16 modelTris4 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, {m₀, m₁, m₂}, hf_in_model, by simp⟩
                have hs_m0 : sOf (emb_v (ι_4 m₀)) = sOf p₀ := by
                  obtain ⟨hne, hnC⟩ := hVertMaskActive m₀ hm0_v
                  rw [hι4_spec m₀ hne hnC, hMask4_1 i₀, hx₀_eq, Finset.image_singleton, hi₀_eq]
                have hs_m1 : sOf (emb_v (ι_4 m₁)) = sOf p₁ := by
                  obtain ⟨hne, hnC⟩ := hVertMaskActive m₁ hm1_v
                  rw [hι4_spec m₁ hne hnC, hMask4_2 i₀ i₁ hi₁_ne, hp1_eq]
                  simp [hi₀_eq, hi₁_eq]
                have hs_m2 : sOf (emb_v (ι_4 m₂)) = sOf p₂ := by
                  obtain ⟨hne, hnC⟩ := hVertMaskActive m₂ hm2_v
                  rw [hι4_spec m₂ hne hnC, hMask4_3 i₀ i₁ i₂ hi₁_ne hi₂_ne, hp2_eq]
                  simp [hi₀_eq, hi₁_eq, hi₂_eq]
                have hp3_sdiff : zhTetFinset τ_sd \ {q.1} = {p₀, p₁, p₂} := by
                  rw [hτ_set, hq_eq_p3]
                  ext p; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨(rfl | rfl | rfl | rfl), hne⟩
                    · left; rfl
                    · right; left; rfl
                    · right; right; rfl
                    · exact False.elim (hne rfl)
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨by simp, fun h => by rw [h] at hcp0; omega⟩
                    · exact ⟨by simp, fun h => by rw [h] at hcp1; omega⟩
                    · exact ⟨by simp, fun h => by rw [h] at hcp2; omega⟩
                have hFEq : ({m₀, m₁, m₂} : Finset (Fin 16)).image ι_4 = F := by
                  apply Finset.image_injective hemb_v_inj
                  rw [hF_img, hp3_sdiff]
                  simp only [Finset.image_insert, Finset.image_singleton,
                    hsOf_inj hs_m0, hsOf_inj hs_m1, hsOf_inj hs_m2]
                exact List.mem_map.mpr ⟨{m₀, m₁, m₂}, hf_in_model, hFEq⟩
              · intro hF_mod
                rcases List.mem_map.mp hF_mod with ⟨f_m, hf_m, rfl⟩
                rcases List.mem_map.mp hf_m with ⟨tri, htri, rfl⟩
                simp only [fc1tpcTetCutRaw, List.mem_flatMap, List.mem_map, List.mem_filter,
                  List.mem_finRange, true_and, decide_eq_true_eq] at htri
                rcases htri with ⟨i₀, hi₀_ge, i₁, hi₁_ne, i₂, hi₂_ne, rfl⟩
                let m₀ : Fin 16 := ⟨(2 ^ i₀.val) % 16, Nat.mod_lt _ (by decide)⟩
                let m₁ : Fin 16 := ⟨(2 ^ i₀.val + 2 ^ i₁.val) % 16, Nat.mod_lt _ (by decide)⟩
                let m₂ : Fin 16 := ⟨(2 ^ i₀.val + 2 ^ i₁.val + 2 ^ i₂.val) % 16, Nat.mod_lt _ (by decide)⟩
                change ({m₀, m₁, m₂} : Finset (Fin 16)) ∈ modelTris4 at hf_m
                change (({m₀, m₁, m₂} : Finset (Fin 16)).image ι_4) ∈ lkTrisOf v
                have hm0_v : m₀ ∈ surf2Verts 16 modelTris4 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, {m₀, m₁, m₂}, hf_m, by simp⟩
                have hm1_v : m₁ ∈ surf2Verts 16 modelTris4 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, {m₀, m₁, m₂}, hf_m, by simp⟩
                have hm2_v : m₂ ∈ surf2Verts 16 modelTris4 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, {m₀, m₁, m₂}, hf_m, by simp⟩
                let s₀ : Finset (Fin K'.n) := {φ i₀}
                let s₁ : Finset (Fin K'.n) := {φ i₀, φ i₁}
                let s₂ : Finset (Fin K'.n) := {φ i₀, φ i₁, φ i₂}
                have hc_s1 : s₁.card = 2 := Finset.card_pair (hφ_inj.ne hi₁_ne.symm)
                have hc_s2 : s₂.card = 3 := by
                  dsimp only [s₂]
                  rw [Finset.card_insert_of_notMem, Finset.card_pair (hφ_inj.ne hi₂_ne.2.symm)]
                  simp [hφ_inj.ne hi₁_ne.symm, hφ_inj.ne hi₂_ne.1.symm]
                have hs01 : s₀ ⊂ s₁ := Finset.ssubset_iff_subset_ne.mpr
                  ⟨by intro x hx; simp [s₀, s₁] at hx ⊢; left; exact hx,
                   fun hEq => by have := congrArg Finset.card hEq; simp [s₀, hc_s1] at this⟩
                have hs12 : s₁ ⊂ s₂ := Finset.ssubset_iff_subset_ne.mpr
                  ⟨fun x hx => by
                      simp only [s₁, s₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                      exact hx.elim Or.inl (fun h => Or.inr (Or.inl h)),
                   fun hEq => by have := congrArg Finset.card hEq; rw [hc_s1, hc_s2] at this; omega⟩
                have hs23 : s₂ ⊂ zhTetFinset t_parent := Finset.ssubset_iff_subset_ne.mpr
                  ⟨by intro x hx; simp [s₂] at hx; rcases hx with rfl | rfl | rfl <;> exact hφ_in_t _,
                   fun hEq => by
                     have := congrArg Finset.card hEq
                     rw [hc_s2, hMan_K'.2.2.1 t_parent ht_parent] at this; omega⟩
                obtain ⟨τ_sd, hτ_mem, hImg_sOf⟩ :=
                  hFlag_bwd t_parent ht_parent ht_inter s₀ s₁ s₂ (Finset.card_singleton _) hs01 hs12 hs23
                have hi₀_notC : φ i₀ ∉ C'₁ := (hφ_notC i₀).mpr hi₀_ge
                have hτ_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := by
                  intro p hp hp_sub
                  have hsm : sOf p ∈ ({s₀, s₁, s₂, zhTetFinset t_parent} : Finset _) := by
                    rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf hp
                  have hφ0_p : φ i₀ ∈ sOf p := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hsm
                    rcases hsm with hEq | hEq | hEq | hEq
                    · rw [hEq]; simp [s₀]
                    · rw [hEq]; simp [s₁]
                    · rw [hEq]; simp [s₂]
                    · rw [hEq]; exact hφ_in_t i₀
                  exact hi₀_notC (hp_sub hφ0_p)
                have hτ_raw : τ_sd ∈ T_cut_raw :=
                  List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hτ_cut⟩
                have hq_in_τ : q.1 ∈ zhTetFinset τ_sd := by
                  have hm : sOf q.1 ∈ (zhTetFinset τ_sd).image sOf := by
                    rw [hs_eq_t, hImg_sOf]; simp
                  rcases Finset.mem_image.mp hm with ⟨p, hp, hp_eq⟩
                  exact hsOf_inj hp_eq ▸ hp
                refine (hLkTrisChar v _).mpr ⟨τ_sd, hτ_raw, hq_val.symm ▸ hq_in_τ, ?_⟩
                apply Finset.image_injective hsOf_inj
                have hs_m0 : sOf (emb_v (ι_4 m₀)) = s₀ := by
                  obtain ⟨hne, hnC⟩ := hVertMaskActive m₀ hm0_v
                  rw [hι4_spec m₀ hne hnC, hMask4_1 i₀]; simp [s₀]
                have hs_m1 : sOf (emb_v (ι_4 m₁)) = s₁ := by
                  obtain ⟨hne, hnC⟩ := hVertMaskActive m₁ hm1_v
                  rw [hι4_spec m₁ hne hnC, hMask4_2 i₀ i₁ hi₁_ne]; simp [s₁]
                have hs_m2 : sOf (emb_v (ι_4 m₂)) = s₂ := by
                  obtain ⟨hne, hnC⟩ := hVertMaskActive m₂ hm2_v
                  rw [hι4_spec m₂ hne hnC, hMask4_3 i₀ i₁ i₂ hi₁_ne hi₂_ne]; simp [s₂]
                have hLHS : ((({m₀, m₁, m₂} : Finset (Fin 16)).image ι_4).image emb_v).image sOf =
                    {s₀, s₁, s₂} := by
                  simp [hs_m0, hs_m1, hs_m2]
                have hRHS : (zhTetFinset τ_sd \ {emb_v v}).image sOf = {s₀, s₁, s₂} := by
                  ext A; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton, hq_val]
                  constructor
                  · rintro ⟨p, ⟨hp_in, hp_ne⟩, rfl⟩
                    have hsm : sOf p ∈ ({s₀, s₁, s₂, zhTetFinset t_parent} : Finset _) := by
                      rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf hp_in
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hsm ⊢
                    rcases hsm with h0 | h1 | h2 | h3
                    · left; exact h0
                    · right; left; exact h1
                    · right; right; exact h2
                    · exact False.elim (hp_ne (hsOf_inj (h3.trans hs_eq_t.symm)))
                  · intro hA_mem
                    have hA_in4 : A ∈ (zhTetFinset τ_sd).image sOf := by
                      rw [hImg_sOf]
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hA_mem ⊢
                      rcases hA_mem with h | h | h
                      · left; exact h
                      · right; left; exact h
                      · right; right; left; exact h
                    rcases Finset.mem_image.mp hA_in4 with ⟨p, hp_in, hp_eq⟩
                    refine ⟨p, ⟨hp_in, fun hEq => ?_⟩, hp_eq⟩
                    rw [hEq, hs_eq_t] at hp_eq
                    have hcA : A.card = 4 := hp_eq ▸ hMan_K'.2.2.1 t_parent ht_parent
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hA_mem
                    rcases hA_mem with hEqA | hEqA | hEqA
                    · rw [hEqA] at hcA; simp [s₀] at hcA
                    · rw [hEqA, hc_s1] at hcA; omega
                    · rw [hEqA, hc_s2] at hcA; omega
                rw [hLHS, hRHS]
            exact hToolkit.1 modelTris4 (lkTrisOf v) ι_4 hDisk4 hInj4 hPerm4

          · 
            set s₂ := sOf q.1
            have ht_parent_inter : (zhTetFinset t_parent ∩ C'₁).Nonempty :=
              ⟨z_q_inC, Finset.mem_inter.mpr ⟨hq_sub_parent hz_q_in, hz_q_C⟩⟩
            have hs2_not_bdry : ¬ K'.isBdryFace s₂ := fun hs2_b =>
              hDisj_bdry t_parent ht_parent ht_parent_inter z_q_inC
                (hq_sub_parent hz_q_in) s₂ hs2_b hz_q_in
            have hMult_s2 := hMan_K'.2.2.2.2.1 s₂ hc3 ⟨t_parent, ht_parent, hq_sub_parent⟩
            have hCnt_s2 : (K'.tets.filter (fun t => decide (s₂ ⊆ zhTetFinset t))).length = 2 := by
              rcases hMult_s2 with h1 | h2
              · exact False.elim (hs2_not_bdry ⟨hc3, h1⟩)
              · exact h2
            have hFiltNd : (K'.tets.filter (fun t => decide (s₂ ⊆ zhTetFinset t))).Nodup :=
              (List.Nodup.of_map zhTetFinset hMan_K'.2.1).filter _
            obtain ⟨t_a, t_b, hFiltEq_ab, htab_ne⟩ : ∃ t_a t_b,
                K'.tets.filter (fun t => decide (s₂ ⊆ zhTetFinset t)) = [t_a, t_b] ∧ t_a ≠ t_b := by
              rcases hEq : K'.tets.filter (fun t => decide (s₂ ⊆ zhTetFinset t)) with
                _ | ⟨t_a, _ | ⟨t_b, _ | _⟩⟩
              · simp [hEq] at hCnt_s2
              · simp [hEq] at hCnt_s2
              · rw [hEq] at hFiltNd
                exact ⟨t_a, t_b, rfl, (List.nodup_cons.mp hFiltNd).1 ∘ List.mem_singleton.mpr⟩
              · simp [hEq] at hCnt_s2
            have hta_filt : t_a ∈ K'.tets.filter (fun t => decide (s₂ ⊆ zhTetFinset t)) := by
              rw [hFiltEq_ab]; simp
            have htb_filt : t_b ∈ K'.tets.filter (fun t => decide (s₂ ⊆ zhTetFinset t)) := by
              rw [hFiltEq_ab]; simp
            have hta_mem : t_a ∈ K'.tets := (List.mem_filter.mp hta_filt).1
            have htb_mem : t_b ∈ K'.tets := (List.mem_filter.mp htb_filt).1
            have hs2_sub_a : s₂ ⊆ zhTetFinset t_a := of_decide_eq_true (List.mem_filter.mp hta_filt).2
            have hs2_sub_b : s₂ ⊆ zhTetFinset t_b := of_decide_eq_true (List.mem_filter.mp htb_filt).2
            have hSet_ab_ne : zhTetFinset t_a ≠ zhTetFinset t_b := fun hEq =>
              htab_ne (hInjOnOfMapNodup hMan_K'.2.1 t_a hta_mem t_b htb_mem hEq)
            have hta_inter : (zhTetFinset t_a ∩ C'₁).Nonempty :=
              ⟨z_q_inC, Finset.mem_inter.mpr ⟨hs2_sub_a hz_q_in, hz_q_C⟩⟩
            have htb_inter : (zhTetFinset t_b ∩ C'₁).Nonempty :=
              ⟨z_q_inC, Finset.mem_inter.mpr ⟨hs2_sub_b hz_q_in, hz_q_C⟩⟩
            obtain ⟨x_ta, hx_ta_eq⟩ := hActiveSubVert t_a hta_mem hta_inter (zhTetFinset t_a)
              Finset.Subset.rfl ⟨w_q_out, hs2_sub_a hw_q_in⟩ (hNoSubC t_a hta_mem)
            obtain ⟨x_tb, hx_tb_eq⟩ := hActiveSubVert t_b htb_mem htb_inter (zhTetFinset t_b)
              Finset.Subset.rfl ⟨w_q_out, hs2_sub_b hw_q_in⟩ (hNoSubC t_b htb_mem)
            obtain ⟨hk12, φ, hφ_inj, hφ_img, hφ_notC⟩ :=
              hOrder3 s₂ hc3 hq_inter' hq_not_subC
            set k := (s₂ ∩ C'₁).card
            set modelTris3 := (fc1tpcFaceCutRaw k).map
              (fun x => ({x.1, x.2.1, x.2.2} : Finset (Fin 10)))
            have hDisk3 : IsCombDisk2 10 modelTris3 := hToolkit.2.2.1 k hk12
            have hφ_in_s2 : ∀ i : Fin 3, φ i ∈ s₂ := by
              intro i; rw [← hφ_img]; exact Finset.mem_image_of_mem φ (Finset.mem_univ i)
            let ι_3 : Fin 10 → Fin M₁.n := fun m =>
              if m.val = 0 then r x_ta
              else if m.val = 1 then r x_tb
              else
                let A := (fc1tpcMaskSet3 m).image φ
                if hA : A.Nonempty ∧ ¬ (A ⊆ C'₁) then
                  r (Classical.choose (hActiveSubVert t_a hta_mem hta_inter A
                    (by intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
                        exact hs2_sub_a (hφ_in_s2 i))
                    hA.1 hA.2))
                else v
            have hι3_0 : sOf (emb_v (ι_3 0)) = zhTetFinset t_a := by
              dsimp only [ι_3, Fin.val_zero]; rw [if_pos rfl, hemb_v_r, hx_ta_eq]
            have hι3_1 : sOf (emb_v (ι_3 1)) = zhTetFinset t_b := by
              dsimp only [ι_3, Fin.val_one]; rw [if_neg (by decide), if_pos rfl, hemb_v_r, hx_tb_eq]
            have hι3_ge2 : ∀ m : Fin 10, 2 ≤ m.val →
                ((fc1tpcMaskSet3 m).image φ).Nonempty →
                ¬ ((fc1tpcMaskSet3 m).image φ ⊆ C'₁) →
                sOf (emb_v (ι_3 m)) = (fc1tpcMaskSet3 m).image φ := by
              intro m hm2 hne hnC
              have h0 : m.val ≠ 0 := by omega
              have h1 : m.val ≠ 1 := by omega
              have hcond : ((fc1tpcMaskSet3 m).image φ).Nonempty ∧
                  ¬ ((fc1tpcMaskSet3 m).image φ ⊆ C'₁) := ⟨hne, hnC⟩
              dsimp only [ι_3]
              rw [if_neg h0, if_neg h1, dif_pos hcond, hemb_v_r]
              exact Classical.choose_spec (hActiveSubVert t_a hta_mem hta_inter
                ((fc1tpcMaskSet3 m).image φ)
                (by intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
                    exact hs2_sub_a (hφ_in_s2 i))
                hne hnC)
            have hVert3Cases : ∀ m ∈ surf2Verts 10 modelTris3,
                m = 0 ∨ m = 1 ∨
                (2 ≤ m.val ∧ ((fc1tpcMaskSet3 m).image φ).Nonempty ∧
                 ¬ ((fc1tpcMaskSet3 m).image φ ⊆ C'₁) ∧ ((fc1tpcMaskSet3 m).image φ).card ≤ 2) := by
              intro m hm
              rcases (Finset.mem_filter.mp hm).2 with ⟨f, hf, hmf⟩
              rcases List.mem_map.mp hf with ⟨tri, htri, rfl⟩
              simp only [fc1tpcFaceCutRaw, List.mem_flatMap, List.mem_map, List.mem_filter,
                List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons,
                List.not_mem_nil, or_false] at htri
              rcases htri with ⟨apex, hapex, i₀, hi₀_ge, i₁, hi₁_ne, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmf
              rcases hmf with rfl | hm_eq | hm_eq
              · rcases hapex with rfl | rfl
                · left; rfl
                · right; left; rfl
              · right; right
                have hge2 := hm_eq ▸ hMask3_ge2_1 i₀
                have hmk := hm_eq ▸ hMask3_1 i₀
                have hφ0_nC : φ i₀ ∉ C'₁ := (hφ_notC i₀).mpr hi₀_ge
                refine ⟨hge2, ?_, ?_, ?_⟩
                · rw [hmk]; simp
                · rw [hmk]; simp [hφ0_nC]
                · rw [hmk]; simp
              · right; right
                have hge2 := hm_eq ▸ hMask3_ge2_2 i₀ i₁ hi₁_ne
                have hmk := hm_eq ▸ hMask3_2 i₀ i₁ hi₁_ne
                have hφ0_nC : φ i₀ ∉ C'₁ := (hφ_notC i₀).mpr hi₀_ge
                refine ⟨hge2, ?_, ?_, ?_⟩
                · rw [hmk]; exact ⟨φ i₀, by simp⟩
                · rw [hmk]; intro hsub; exact hφ0_nC (hsub (by simp))
                · rw [hmk, Finset.card_image_of_injective _ hφ_inj, Finset.card_pair hi₁_ne.symm]
            have hInj3 : Set.InjOn ι_3 (surf2Verts 10 modelTris3 : Set (Fin 10)) := by
              intro m₁ hm₁ m₂ hm₂ hEq
              have hsEq : sOf (emb_v (ι_3 m₁)) = sOf (emb_v (ι_3 m₂)) := by rw [hEq]
              have hc_a : (zhTetFinset t_a).card = 4 := hMan_K'.2.2.1 t_a hta_mem
              have hc_b : (zhTetFinset t_b).card = 4 := hMan_K'.2.2.1 t_b htb_mem
              rcases hVert3Cases m₁ hm₁ with rfl | rfl | ⟨hge₁, hne₁, hnC₁, hle₁⟩ <;>
              rcases hVert3Cases m₂ hm₂ with rfl | rfl | ⟨hge₂, hne₂, hnC₂, hle₂⟩
              · rfl
              · rw [hι3_0, hι3_1] at hsEq; exact False.elim (hSet_ab_ne hsEq)
              · rw [hι3_0, hι3_ge2 m₂ hge₂ hne₂ hnC₂] at hsEq
                have := congrArg Finset.card hsEq; omega
              · rw [hι3_1, hι3_0] at hsEq; exact False.elim (hSet_ab_ne hsEq.symm)
              · rfl
              · rw [hι3_1, hι3_ge2 m₂ hge₂ hne₂ hnC₂] at hsEq
                have := congrArg Finset.card hsEq; omega
              · rw [hι3_ge2 m₁ hge₁ hne₁ hnC₁, hι3_0] at hsEq
                have := congrArg Finset.card hsEq; omega
              · rw [hι3_ge2 m₁ hge₁ hne₁ hnC₁, hι3_1] at hsEq
                have := congrArg Finset.card hsEq; omega
              · rw [hι3_ge2 m₁ hge₁ hne₁ hnC₁, hι3_ge2 m₂ hge₂ hne₂ hnC₂] at hsEq
                exact hMask3_inj m₁ m₂ hge₁ hge₂ (Finset.image_injective hφ_inj hsEq)
            have hMap3Nodup : (modelTris3.map (fun f => f.image ι_3)).Nodup := by
              refine hDisk3.2.1.map_on fun f₁ hf₁ f₂ hf₂ hEq => ?_
              have hf1_sub : f₁ ⊆ surf2Verts 10 modelTris3 :=
                fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, f₁, hf₁, hx⟩
              have hf2_sub : f₂ ⊆ surf2Verts 10 modelTris3 :=
                fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, f₂, hf₂, hx⟩
              ext x; constructor
              · intro hx
                rcases Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem ι_3 hx) with ⟨y, hy, hyx⟩
                exact hInj3 (hf2_sub hy) (hf1_sub hx) hyx ▸ hy
              · intro hx
                rcases Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem ι_3 hx) with ⟨y, hy, hyx⟩
                exact hInj3 (hf1_sub hy) (hf2_sub hx) hyx ▸ hy
            have hPerm3 : (lkTrisOf v).Perm (modelTris3.map (fun f => f.image ι_3)) := by
              rw [List.perm_ext_iff_of_nodup (hLkTrisNodup v) hMap3Nodup]
              intro F
              constructor
              · intro hF_lk
                obtain ⟨τ_sd, hτ_raw, hv_sd, hF_img⟩ := (hLkTrisChar v F).mp hF_lk
                rw [hq_val] at hv_sd hF_img
                obtain ⟨hτ_mem, hτ_cut_dec⟩ := List.mem_filter.mp hτ_raw
                have hτ_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := of_decide_eq_true hτ_cut_dec
                obtain ⟨t', p₀, p₁, p₂, p₃, ht'_mem, hτ_set, hcp0, hp01, hp12, hp23, hp3⟩ :=
                  (hFlag_fwd τ_sd hτ_mem).2 ⟨q.1, hv_sd, hq_inter'⟩
                have hlt01 := Finset.card_lt_card hp01
                have hlt12 := Finset.card_lt_card hp12
                have hlt23 := Finset.card_lt_card hp23
                have hcp3 : (sOf p₃).card = 4 := by rw [hp3]; exact hMan_K'.2.2.1 t' ht'_mem
                have hcp1 : (sOf p₁).card = 2 := by omega
                have hcp2 : (sOf p₂).card = 3 := by omega
                have hq_eq_p2 : q.1 = p₂ := by
                  have h_c : (sOf q.1).card = 3 := hc3
                  have hq_mem := hv_sd; rw [hτ_set] at hq_mem
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
                  rcases hq_mem with hEq | hEq | hEq | hEq
                  · exfalso; rw [hEq] at h_c; omega
                  · exfalso; rw [hEq] at h_c; omega
                  · exact hEq
                  · exfalso; rw [hEq] at h_c; omega
                have hs2_sub_t' : s₂ ⊆ zhTetFinset t' := by
                  change sOf q.1 ⊆ zhTetFinset t'
                  rw [← hp3, hq_eq_p2]; exact hp23.subset
                have ht'_in_filt : t' ∈ K'.tets.filter (fun t => decide (s₂ ⊆ zhTetFinset t)) :=
                  List.mem_filter.mpr ⟨ht'_mem, decide_eq_true hs2_sub_t'⟩
                rw [hFiltEq_ab] at ht'_in_filt
                obtain ⟨apex, hapex_in, hapex_sOf⟩ : ∃ apex : Fin 10,
                    apex ∈ ([(0 : Fin 10), 1] : List (Fin 10)) ∧
                    sOf (emb_v (ι_3 apex)) = sOf p₃ := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_in_filt
                  rcases ht'_in_filt with rfl | rfl
                  · exact ⟨0, by simp, by rw [hι3_0, hp3]⟩
                  · exact ⟨1, by simp, by rw [hι3_1, hp3]⟩
                have hp0_in : p₀ ∈ zhTetFinset τ_sd := by rw [hτ_set]; simp
                obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hcp0
                have hx₀_notC : x₀ ∉ C'₁ := fun hxC =>
                  hτ_cut p₀ hp0_in (by rw [hx₀_eq]; exact Finset.singleton_subset_iff.mpr hxC)
                have hc_er1 : ((sOf p₁).erase x₀).card = 1 := by
                  rw [Finset.card_erase_of_mem (hp01.subset (hx₀_eq ▸ Finset.mem_singleton_self _)), hcp1]
                obtain ⟨x₁, hx₁_er⟩ := Finset.card_eq_one.mp hc_er1
                have hx₁_ne0 : x₁ ≠ x₀ :=
                  Finset.ne_of_mem_erase (hx₁_er ▸ Finset.mem_singleton_self _)
                have hp1_eq : sOf p₁ = {x₀, x₁} := by
                  rw [← Finset.insert_erase (hp01.subset (hx₀_eq ▸ Finset.mem_singleton_self _)), hx₁_er]
                have hx₀_in_s2 : x₀ ∈ s₂ := by
                  change x₀ ∈ sOf q.1; rw [hq_eq_p2]
                  exact hp12.subset (by rw [hp1_eq]; simp)
                have hx₁_in_s2 : x₁ ∈ s₂ := by
                  change x₁ ∈ sOf q.1; rw [hq_eq_p2]
                  exact hp12.subset (by rw [hp1_eq]; simp)
                rcases Finset.mem_image.mp (hφ_img.symm ▸ hx₀_in_s2) with ⟨i₀, _, hi₀_eq⟩
                rcases Finset.mem_image.mp (hφ_img.symm ▸ hx₁_in_s2) with ⟨i₁, _, hi₁_eq⟩
                have hi₀_ge : k ≤ i₀.val := (hφ_notC i₀).mp (hi₀_eq.symm ▸ hx₀_notC)
                have hi₁_ne : i₁ ≠ i₀ := fun h => hx₁_ne0 (by rw [← hi₁_eq, ← hi₀_eq, h])
                let m₁ : Fin 10 := ⟨(2 + 2 ^ i₀.val) % 10, Nat.mod_lt _ (by decide)⟩
                let m₂ : Fin 10 := ⟨(2 + 2 ^ i₀.val + 2 ^ i₁.val) % 10, Nat.mod_lt _ (by decide)⟩
                have hTriMem : (apex, m₁, m₂) ∈ fc1tpcFaceCutRaw k := by
                  simp only [fc1tpcFaceCutRaw, List.mem_flatMap, List.mem_map, List.mem_filter,
                    List.mem_finRange, true_and, decide_eq_true_eq]
                  exact ⟨apex, hapex_in, i₀, hi₀_ge, i₁, hi₁_ne, rfl⟩
                have hf_in_model : ({apex, m₁, m₂} : Finset (Fin 10)) ∈ modelTris3 :=
                  List.mem_map.mpr ⟨(apex, m₁, m₂), hTriMem, rfl⟩
                have hs_m1 : sOf (emb_v (ι_3 m₁)) = sOf p₀ := by
                  have hmk := hMask3_1 i₀
                  have hφ0_nC : φ i₀ ∉ C'₁ := (hφ_notC i₀).mpr hi₀_ge
                  rw [hι3_ge2 m₁ (hMask3_ge2_1 i₀) (by rw [hmk]; simp) (by rw [hmk]; simp [hφ0_nC]),
                    hmk, hx₀_eq, Finset.image_singleton, hi₀_eq]
                have hs_m2 : sOf (emb_v (ι_3 m₂)) = sOf p₁ := by
                  have hmk := hMask3_2 i₀ i₁ hi₁_ne
                  have hφ0_nC : φ i₀ ∉ C'₁ := (hφ_notC i₀).mpr hi₀_ge
                  rw [hι3_ge2 m₂ (hMask3_ge2_2 i₀ i₁ hi₁_ne)
                    (by rw [hmk]; exact ⟨φ i₀, by simp⟩)
                    (by rw [hmk]; intro hsub; exact hφ0_nC (hsub (by simp))),
                    hmk, hp1_eq]
                  simp [hi₀_eq, hi₁_eq]
                have hp2_sdiff : zhTetFinset τ_sd \ {q.1} = {p₃, p₀, p₁} := by
                  rw [hτ_set, hq_eq_p2]
                  ext p; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨(rfl | rfl | rfl | rfl), hne⟩
                    · right; left; rfl
                    · right; right; rfl
                    · exact False.elim (hne rfl)
                    · left; rfl
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨by simp, fun h => by rw [h] at hcp3; omega⟩
                    · exact ⟨by simp, fun h => by rw [h] at hcp0; omega⟩
                    · exact ⟨by simp, fun h => by rw [h] at hcp1; omega⟩
                have hFEq : ({apex, m₁, m₂} : Finset (Fin 10)).image ι_3 = F := by
                  apply Finset.image_injective hemb_v_inj
                  rw [hF_img, hp2_sdiff]
                  simp only [Finset.image_insert, Finset.image_singleton,
                    hsOf_inj hapex_sOf, hsOf_inj hs_m1, hsOf_inj hs_m2]
                exact List.mem_map.mpr ⟨{apex, m₁, m₂}, hf_in_model, hFEq⟩
              · intro hF_mod
                rcases List.mem_map.mp hF_mod with ⟨f_m, hf_m, rfl⟩
                rcases List.mem_map.mp hf_m with ⟨tri, htri, rfl⟩
                simp only [fc1tpcFaceCutRaw, List.mem_flatMap, List.mem_map, List.mem_filter,
                  List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons,
                  List.not_mem_nil, or_false] at htri
                rcases htri with ⟨apex, hapex_in, i₀, hi₀_ge, i₁, hi₁_ne, rfl⟩
                let m₁ : Fin 10 := ⟨(2 + 2 ^ i₀.val) % 10, Nat.mod_lt _ (by decide)⟩
                let m₂ : Fin 10 := ⟨(2 + 2 ^ i₀.val + 2 ^ i₁.val) % 10, Nat.mod_lt _ (by decide)⟩
                change (({apex, m₁, m₂} : Finset (Fin 10)).image ι_3) ∈ lkTrisOf v
                obtain ⟨t_ap, ht_ap_mem, hs2_sub_ap, ht_ap_inter, hapex_sOf⟩ :
                    ∃ t_ap ∈ K'.tets, s₂ ⊆ zhTetFinset t_ap ∧
                      (zhTetFinset t_ap ∩ C'₁).Nonempty ∧
                      sOf (emb_v (ι_3 apex)) = zhTetFinset t_ap := by
                  rcases hapex_in with rfl | rfl
                  · exact ⟨t_a, hta_mem, hs2_sub_a, hta_inter, hι3_0⟩
                  · exact ⟨t_b, htb_mem, hs2_sub_b, htb_inter, hι3_1⟩
                let s₀ : Finset (Fin K'.n) := {φ i₀}
                let s₁ : Finset (Fin K'.n) := {φ i₀, φ i₁}
                have hc_s1 : s₁.card = 2 := Finset.card_pair (hφ_inj.ne hi₁_ne.symm)
                have hs01 : s₀ ⊂ s₁ := Finset.ssubset_iff_subset_ne.mpr
                  ⟨by intro x hx; simp [s₀, s₁] at hx ⊢; left; exact hx,
                   fun hEq => by have := congrArg Finset.card hEq; simp [s₀, hc_s1] at this⟩
                have hs12 : s₁ ⊂ s₂ := Finset.ssubset_iff_subset_ne.mpr
                  ⟨by intro x hx; simp [s₁] at hx; rcases hx with rfl | rfl <;> exact hφ_in_s2 _,
                   fun hEq => by have := congrArg Finset.card hEq; rw [hc_s1, hc3] at this; omega⟩
                have hs23 : s₂ ⊂ zhTetFinset t_ap := Finset.ssubset_iff_subset_ne.mpr
                  ⟨hs2_sub_ap, fun hEq => by
                    have := congrArg Finset.card hEq
                    rw [hc3, hMan_K'.2.2.1 t_ap ht_ap_mem] at this; omega⟩
                obtain ⟨τ_sd, hτ_mem, hImg_sOf⟩ :=
                  hFlag_bwd t_ap ht_ap_mem ht_ap_inter s₀ s₁ s₂
                    (Finset.card_singleton _) hs01 hs12 hs23
                have hi₀_notC : φ i₀ ∉ C'₁ := (hφ_notC i₀).mpr hi₀_ge
                have hτ_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := by
                  intro p hp hp_sub
                  have hsm : sOf p ∈ ({s₀, s₁, s₂, zhTetFinset t_ap} : Finset _) := by
                    rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf hp
                  have hφ0_p : φ i₀ ∈ sOf p := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hsm
                    rcases hsm with hEq | hEq | hEq | hEq
                    · rw [hEq]; simp [s₀]
                    · rw [hEq]; simp [s₁]
                    · rw [hEq]; exact hφ_in_s2 i₀
                    · rw [hEq]; exact hs2_sub_ap (hφ_in_s2 i₀)
                  exact hi₀_notC (hp_sub hφ0_p)
                have hτ_raw : τ_sd ∈ T_cut_raw :=
                  List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hτ_cut⟩
                have hq_in_τ : q.1 ∈ zhTetFinset τ_sd := by
                  have hm : sOf q.1 ∈ (zhTetFinset τ_sd).image sOf := by
                    change s₂ ∈ _; rw [hImg_sOf]; simp
                  rcases Finset.mem_image.mp hm with ⟨p, hp, hp_eq⟩
                  exact hsOf_inj hp_eq ▸ hp
                refine (hLkTrisChar v _).mpr ⟨τ_sd, hτ_raw, hq_val.symm ▸ hq_in_τ, ?_⟩
                apply Finset.image_injective hsOf_inj
                have hs_m1 : sOf (emb_v (ι_3 m₁)) = s₀ := by
                  have hmk := hMask3_1 i₀
                  rw [hι3_ge2 m₁ (hMask3_ge2_1 i₀) (by rw [hmk]; simp) (by rw [hmk]; simp [hi₀_notC]),
                    hmk]; simp [s₀]
                have hs_m2 : sOf (emb_v (ι_3 m₂)) = s₁ := by
                  have hmk := hMask3_2 i₀ i₁ hi₁_ne
                  rw [hι3_ge2 m₂ (hMask3_ge2_2 i₀ i₁ hi₁_ne)
                    (by rw [hmk]; exact ⟨φ i₀, by simp⟩)
                    (by rw [hmk]; intro hsub; exact hi₀_notC (hsub (by simp))),
                    hmk]; simp [s₁]
                have hLHS : ((({apex, m₁, m₂} : Finset (Fin 10)).image ι_3).image emb_v).image sOf =
                    {zhTetFinset t_ap, s₀, s₁} := by
                  simp [hapex_sOf, hs_m1, hs_m2]
                have hRHS : (zhTetFinset τ_sd \ {emb_v v}).image sOf =
                    {zhTetFinset t_ap, s₀, s₁} := by
                  ext A; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton, hq_val]
                  constructor
                  · rintro ⟨p, ⟨hp_in, hp_ne⟩, rfl⟩
                    have hsm : sOf p ∈ ({s₀, s₁, s₂, zhTetFinset t_ap} : Finset _) := by
                      rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf hp_in
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hsm ⊢
                    rcases hsm with h0 | h1 | h2 | h3
                    · right; left; exact h0
                    · right; right; exact h1
                    · exact False.elim (hp_ne (hsOf_inj h2))
                    · left; exact h3
                  · intro hA_mem
                    have hA_in4 : A ∈ (zhTetFinset τ_sd).image sOf := by
                      rw [hImg_sOf]
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hA_mem ⊢
                      rcases hA_mem with h | h | h
                      · right; right; right; exact h
                      · left; exact h
                      · right; left; exact h
                    rcases Finset.mem_image.mp hA_in4 with ⟨p, hp_in, hp_eq⟩
                    refine ⟨p, ⟨hp_in, fun hEq => ?_⟩, hp_eq⟩
                    rw [hEq] at hp_eq
                    have hcA : A.card = 3 := hp_eq ▸ hc3
                    have hc_ap : (zhTetFinset t_ap).card = 4 := hMan_K'.2.2.1 t_ap ht_ap_mem
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hA_mem
                    rcases hA_mem with hEqA | hEqA | hEqA
                    · rw [hEqA, hc_ap] at hcA; omega
                    · rw [hEqA] at hcA; simp [s₀] at hcA
                    · rw [hEqA, hc_s1] at hcA; omega
                rw [hLHS, hRHS]
            exact hToolkit.1 modelTris3 (lkTrisOf v) ι_3 hDisk3 hInj3 hPerm3

          · 
            set e₀ := sOf q.1
            have he₀_pair : e₀ = {z_q_inC, w_q_out} := by
              have hsub : ({z_q_inC, w_q_out} : Finset _) ⊆ e₀ := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
                · exact hz_q_in
                · rw [Finset.mem_singleton.mp hx2]; exact hw_q_in
              exact (Finset.eq_of_subset_of_card_le hsub
                (by rw [hc2, Finset.card_pair hzw_ne])).symm
            set v_c := z_q_inC
            set w₀ := w_q_out
            have hvc_not_bdry : ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v_c ∉ f := by
              intro f hf hv_f
              have hpos : 0 < (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
                rw [hf.2]; decide
              obtain ⟨t_f, ht_f_filt⟩ := List.exists_mem_of_length_pos hpos
              have ht_f_mem := (List.mem_filter.mp ht_f_filt).1
              have hf_sub := of_decide_eq_true (List.mem_filter.mp ht_f_filt).2
              exact hDisj_bdry t_f ht_f_mem
                ⟨v_c, Finset.mem_inter.mpr ⟨hf_sub hv_f, hz_q_C⟩⟩
                v_c (hf_sub hv_f) f hf hv_f
            have hCl_vc := ((hMan_K'.2.2.2.2.2.2 v_c).1 hvc_not_bdry).1
            set lkTris_vc := (K'.tets.filter (fun t => decide (v_c ∈ zhTetFinset t))).map
              (fun t => zhTetFinset t \ {v_c})
            have hw0_in_lk_vc : w₀ ∈ surf2Verts K'.n lkTris_vc := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, zhTetFinset t_parent \ {v_c}, ?_, ?_⟩
              · exact List.mem_map_of_mem (List.mem_filter.mpr
                  ⟨ht_parent, decide_eq_true (hq_sub_parent hz_q_in)⟩)
              · exact Finset.mem_sdiff.mpr ⟨hq_sub_parent hw_q_in,
                  Finset.notMem_singleton.mpr hzw_ne.symm⟩
            obtain ⟨hlkConn_w, hlkDeg_w⟩ := hCl_vc.2.2.2.2 w₀ hw0_in_lk_vc
            set T_e0 := K'.tets.filter (fun t => decide (e₀ ⊆ zhTetFinset t))
            set lkEdges_w := T_e0.map (fun t => zhTetFinset t \ e₀)
            have hlkE_w_eq : ((lkTris_vc.filter (fun f => decide (w₀ ∈ f))).map (fun f => f \ {w₀})) =
                lkEdges_w := by
              dsimp only [lkTris_vc, lkEdges_w, T_e0]
              rw [List.filter_map, List.map_map, List.filter_filter]
              have hfEq : K'.tets.filter (fun t =>
                  ((fun f => decide (w₀ ∈ f)) ∘ fun t => zhTetFinset t \ {v_c}) t &&
                  decide (v_c ∈ zhTetFinset t)) =
                K'.tets.filter (fun t => decide (e₀ ⊆ zhTetFinset t)) := by
                refine List.filter_congr fun t _ => ?_
                dsimp only [Function.comp_apply]
                have hiff : (v_c ∈ zhTetFinset t ∧ w₀ ∈ zhTetFinset t \ {v_c}) ↔
                    e₀ ⊆ zhTetFinset t := by
                  rw [he₀_pair]
                  constructor
                  · rintro ⟨h1, h2⟩ x hx
                    rcases Finset.mem_insert.mp hx with rfl | hx2
                    · exact h1
                    · rw [Finset.mem_singleton.mp hx2]; exact (Finset.mem_sdiff.mp h2).1
                  · intro hsub
                    exact ⟨hsub (by simp), Finset.mem_sdiff.mpr ⟨hsub (by simp),
                      Finset.notMem_singleton.mpr hzw_ne.symm⟩⟩
                by_cases hR : e₀ ⊆ zhTetFinset t
                · obtain ⟨h1, h2⟩ := hiff.mpr hR; simp [hR, h1, h2]
                · have hn := mt hiff.mp hR
                  by_cases h1 : v_c ∈ zhTetFinset t
                  · have h2 : w₀ ∉ zhTetFinset t \ {v_c} := fun h2 => hn ⟨h1, h2⟩
                    simp [hR, h1, h2]
                  · simp [hR, h1]
              rw [hfEq]
              refine List.map_congr_left fun t _ => ?_
              ext x; simp [he₀_pair, and_assoc, and_comm]
            set lkVerts_w := Finset.univ.filter (fun z => ∃ s ∈ lkEdges_w, z ∈ s)
            rw [hlkE_w_eq] at hlkConn_w hlkDeg_w
            change IsSimpleGraphConn lkVerts_w lkEdges_w at hlkConn_w
            change ∀ z ∈ lkVerts_w, (lkEdges_w.filter (fun s => decide (z ∈ s))).length = 2 at hlkDeg_w

            
            have ht_par_inter : (zhTetFinset t_parent ∩ C'₁).Nonempty :=
              ⟨v_c, Finset.mem_inter.mpr ⟨hq_sub_parent hz_q_in, hz_q_C⟩⟩
            obtain ⟨x_w0, hx_w0_eq⟩ := hActiveSubVert t_parent ht_parent ht_par_inter {w₀}
              (Finset.singleton_subset_iff.mpr (hq_sub_parent hw_q_in))
              (Finset.singleton_nonempty _)
              (fun hsub => hw_q_notC (hsub (Finset.mem_singleton_self _)))
            let a₀ : Fin M₁.n := r x_w0
            have ha₀_sOf : sOf (emb_v a₀) = {w₀} := by dsimp [a₀]; rw [hemb_v_r, hx_w0_eq]

            have hz_face_ex : ∀ z : Fin K'.n, z ∈ lkVerts_w →
                ∃ x_z : Fc1tpcCutSub K' vMap K_sd sOf, sOf x_z.1 = insert z e₀ := by
              intro z hz
              rcases (Finset.mem_filter.mp hz).2 with ⟨s, hs, hzs⟩
              rcases List.mem_map.mp hs with ⟨t, ht_filt, rfl⟩
              have ht_mem := (List.mem_filter.mp ht_filt).1
              have he0_sub := of_decide_eq_true (List.mem_filter.mp ht_filt).2
              have ht_inter : (zhTetFinset t ∩ C'₁).Nonempty :=
                ⟨v_c, Finset.mem_inter.mpr ⟨he0_sub hz_q_in, hz_q_C⟩⟩
              exact hActiveSubVert t ht_mem ht_inter (insert z e₀)
                (Finset.insert_subset (Finset.mem_sdiff.mp hzs).1 he0_sub)
                (Finset.insert_nonempty _ _)
                (fun hsub => hw_q_notC (hsub (Finset.mem_insert_of_mem hw_q_in)))

            have ht_tet_ex : ∀ t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n, t ∈ T_e0 →
                ∃ x_t : Fc1tpcCutSub K' vMap K_sd sOf, sOf x_t.1 = zhTetFinset t := by
              intro t ht_filt
              have ht_mem := (List.mem_filter.mp ht_filt).1
              have he0_sub := of_decide_eq_true (List.mem_filter.mp ht_filt).2
              have ht_inter : (zhTetFinset t ∩ C'₁).Nonempty :=
                ⟨v_c, Finset.mem_inter.mpr ⟨he0_sub hz_q_in, hz_q_C⟩⟩
              exact hActiveSubVert t ht_mem ht_inter (zhTetFinset t)
                Finset.Subset.rfl ⟨w₀, he0_sub hw_q_in⟩ (hNoSubC t ht_mem)

            let vFace : Fin K'.n → Fin M₁.n := fun z =>
              if hz : z ∈ lkVerts_w then r (Classical.choose (hz_face_ex z hz)) else a₀
            let vTet : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Fin M₁.n := fun t =>
              if ht : t ∈ T_e0 then r (Classical.choose (ht_tet_ex t ht)) else a₀

            have hvFace_sOf : ∀ z ∈ lkVerts_w, sOf (emb_v (vFace z)) = insert z e₀ := by
              intro z hz; dsimp only [vFace]; rw [dif_pos hz, hemb_v_r]
              exact Classical.choose_spec (hz_face_ex z hz)
            have hvFace_not_e0 : ∀ z ∈ lkVerts_w, z ∉ e₀ := by
              intro z hz
              rcases (Finset.mem_filter.mp hz).2 with ⟨s, hs, hzs⟩
              rcases List.mem_map.mp hs with ⟨t, _, rfl⟩
              exact (Finset.mem_sdiff.mp hzs).2
            have hvFace_card : ∀ z ∈ lkVerts_w, (sOf (emb_v (vFace z))).card = 3 := by
              intro z hz
              rw [hvFace_sOf z hz, Finset.card_insert_of_notMem (hvFace_not_e0 z hz), hc2]
            have hvTet_sOf : ∀ t ∈ T_e0, sOf (emb_v (vTet t)) = zhTetFinset t := by
              intro t ht; dsimp only [vTet]; rw [dif_pos ht, hemb_v_r]
              exact Classical.choose_spec (ht_tet_ex t ht)
            have hvTet_card : ∀ t ∈ T_e0, (sOf (emb_v (vTet t))).card = 4 := by
              intro t ht; rw [hvTet_sOf t ht]
              exact hMan_K'.2.2.1 t (List.mem_filter.mp ht).1
            have hvFace_inj : Set.InjOn vFace (lkVerts_w : Set (Fin K'.n)) := by
              intro z₁ hz₁ z₂ hz₂ hEq
              have hsEq : insert z₁ e₀ = insert z₂ e₀ := by
                rw [← hvFace_sOf z₁ hz₁, ← hvFace_sOf z₂ hz₂, hEq]
              have hm : z₁ ∈ insert z₂ e₀ := hsEq ▸ Finset.mem_insert_self z₁ e₀
              rcases Finset.mem_insert.mp hm with h12 | hz1_e0
              · exact h12
              · exact False.elim (hvFace_not_e0 z₁ hz₁ hz1_e0)
            have hvTet_inj : ∀ t₁ ∈ T_e0, ∀ t₂ ∈ T_e0, vTet t₁ = vTet t₂ → t₁ = t₂ := by
              intro t₁ ht₁ t₂ ht₂ hEq
              have hsEq : zhTetFinset t₁ = zhTetFinset t₂ := by
                rw [← hvTet_sOf t₁ ht₁, ← hvTet_sOf t₂ ht₂, hEq]
              exact hInjOnOfMapNodup hMan_K'.2.1
                t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 hsEq
            have hvFace_ne_vTet : ∀ z ∈ lkVerts_w, ∀ t ∈ T_e0, vFace z ≠ vTet t := by
              intro z hz t ht hEq
              have hc_eq : (sOf (emb_v (vFace z))).card = (sOf (emb_v (vTet t))).card := by rw [hEq]
              rw [hvFace_card z hz, hvTet_card t ht] at hc_eq; omega

            let G_V : Finset (Fin M₁.n) := lkVerts_w.image vFace ∪ T_e0.toFinset.image vTet
            let remVerts (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) : List (Fin K'.n) :=
              (List.finRange K'.n).filter (fun z => decide (z ∈ zhTetFinset t \ e₀))
            let G_E : List (Finset (Fin M₁.n)) :=
              T_e0.flatMap (fun t => (remVerts t).map (fun z => ({vFace z, vTet t} : Finset (Fin M₁.n))))

            have hRemMem : ∀ t z, z ∈ remVerts t ↔ z ∈ zhTetFinset t \ e₀ := by
              intro t z; simp [remVerts]
            have hRemInLk : ∀ t ∈ T_e0, ∀ z ∈ remVerts t, z ∈ lkVerts_w := by
              intro t ht z hz
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, zhTetFinset t \ e₀,
                List.mem_map_of_mem ht, (hRemMem t z).mp hz⟩
            have hRemNodup : ∀ t, (remVerts t).Nodup :=
              fun _ => (List.nodup_finRange K'.n).filter _
            have hRemLen2 : ∀ t ∈ T_e0, (remVerts t).length = 2 := by
              intro t ht
              have hToFin : (remVerts t).toFinset = zhTetFinset t \ e₀ := by
                ext z; simp [hRemMem]
              rw [← List.toFinset_card_of_nodup (hRemNodup t), hToFin,
                hCardSdiffSub (of_decide_eq_true (List.mem_filter.mp ht).2),
                hMan_K'.2.2.1 t (List.mem_filter.mp ht).1, hc2]

            
            have ha₀_not_GV : a₀ ∉ G_V := by
              intro hm
              have hc1 : (sOf (emb_v a₀)).card = 1 := by rw [ha₀_sOf]; simp
              rcases Finset.mem_union.mp hm with hF | hT
              · rcases Finset.mem_image.mp hF with ⟨z, hz, hEq⟩
                rw [← hEq, hvFace_card z hz] at hc1; omega
              · rcases Finset.mem_image.mp hT with ⟨t, ht, hEq⟩
                rw [← hEq, hvTet_card t (List.mem_toFinset.mp ht)] at hc1; omega

            have hGV_ne : G_V.Nonempty := by
              rcases hlkConn_w.1 with ⟨z₀, hz₀⟩
              exact ⟨vFace z₀, Finset.mem_union_left _ (Finset.mem_image_of_mem vFace hz₀)⟩

            have hTe0_nodup : T_e0.Nodup :=
              (List.Nodup.of_map zhTetFinset hMan_K'.2.1).filter _

            have hPairRecover : ∀ t₁ ∈ T_e0, ∀ z₁ ∈ remVerts t₁, ∀ t₂ ∈ T_e0, ∀ z₂ ∈ remVerts t₂,
                ({vFace z₁, vTet t₁} : Finset (Fin M₁.n)) = {vFace z₂, vTet t₂} →
                t₁ = t₂ ∧ z₁ = z₂ := by
              intro t₁ ht₁ z₁ hz₁ t₂ ht₂ z₂ hz₂ hEq
              have hz₁_lk := hRemInLk t₁ ht₁ z₁ hz₁
              have hz₂_lk := hRemInLk t₂ ht₂ z₂ hz₂
              have hm_t : vTet t₁ ∈ ({vFace z₂, vTet t₂} : Finset _) := by rw [← hEq]; simp
              have ht_eq : t₁ = t₂ := by
                rcases Finset.mem_insert.mp hm_t with hft | htt
                · exact False.elim (hvFace_ne_vTet z₂ hz₂_lk t₁ ht₁ hft.symm)
                · exact hvTet_inj t₁ ht₁ t₂ ht₂ (Finset.mem_singleton.mp htt)
              have hm_z : vFace z₁ ∈ ({vFace z₂, vTet t₂} : Finset _) := by rw [← hEq]; simp
              have hz_eq : z₁ = z₂ := by
                rcases Finset.mem_insert.mp hm_z with hff | hft
                · exact hvFace_inj hz₁_lk hz₂_lk hff
                · exact False.elim (hvFace_ne_vTet z₁ hz₁_lk t₂ ht₂ (Finset.mem_singleton.mp hft))
              exact ⟨ht_eq, hz_eq⟩

            have hGE_nodup : G_E.Nodup := by
              dsimp only [G_E]
              rw [List.nodup_flatMap]
              refine ⟨fun t ht => ?_, ?_⟩
              · exact (hRemNodup t).map_on fun z₁ hz₁ z₂ hz₂ hEq =>
                  (hPairRecover t ht z₁ hz₁ t ht z₂ hz₂ hEq).2
              · refine hTe0_nodup.pairwise_of_forall_ne fun t₁ ht₁ t₂ ht₂ hne g hg₁ hg₂ => ?_
                rcases List.mem_map.mp hg₁ with ⟨z₁, hz₁, rfl⟩
                rcases List.mem_map.mp hg₂ with ⟨z₂, hz₂, hEq⟩
                exact hne (hPairRecover t₁ ht₁ z₁ hz₁ t₂ ht₂ z₂ hz₂ hEq.symm).1

            have hGE_prop : ∀ g ∈ G_E, g.card = 2 ∧ g ⊆ G_V := by
              intro g hg
              rcases List.mem_flatMap.mp hg with ⟨t, ht, hg_t⟩
              rcases List.mem_map.mp hg_t with ⟨z, hz, rfl⟩
              have hz_lk := hRemInLk t ht z hz
              refine ⟨Finset.card_pair (hvFace_ne_vTet z hz_lk t ht), fun u hu => ?_⟩
              rcases Finset.mem_insert.mp hu with rfl | hu2
              · exact Finset.mem_union_left _ (Finset.mem_image_of_mem vFace hz_lk)
              · rw [Finset.mem_singleton.mp hu2]
                exact Finset.mem_union_right _ (Finset.mem_image_of_mem vTet (List.mem_toFinset.mpr ht))

            have hConn_GE : IsSimpleGraphConn G_V G_E := by
              refine ⟨hGV_ne, ?_⟩
              have hFaceConn : ∀ z₁ ∈ lkVerts_w, ∀ z₂ ∈ lkVerts_w,
                  Relation.ReflTransGen (fun a b => ∃ g ∈ G_E, a ∈ g ∧ b ∈ g)
                    (vFace z₁) (vFace z₂) := by
                intro z₁ hz₁ z₂ hz₂
                have hrtg := hlkConn_w.2 z₁ hz₁ z₂ hz₂
                clear hz₁ hz₂
                induction hrtg with
                | refl => exact Relation.ReflTransGen.refl
                | @tail b_z c_z _ hstep ih =>
                  rcases hstep with ⟨s, hs, ha_s, hb_s⟩
                  rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
                  have hg1 : ({vFace b_z, vTet t} : Finset _) ∈ G_E :=
                    List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem ((hRemMem t b_z).mpr ha_s)⟩
                  have hg2 : ({vFace c_z, vTet t} : Finset _) ∈ G_E :=
                    List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem ((hRemMem t c_z).mpr hb_s)⟩
                  have h1 : Relation.ReflTransGen (fun a b => ∃ g ∈ G_E, a ∈ g ∧ b ∈ g)
                      (vFace z₁) (vTet t) :=
                    ih.tail ⟨{vFace b_z, vTet t}, hg1, by simp, by simp⟩
                  exact h1.tail ⟨{vFace c_z, vTet t}, hg2, by simp, by simp⟩
              have hAnyToFace : ∀ u ∈ G_V, ∃ z ∈ lkVerts_w,
                  Relation.ReflTransGen (fun a b => ∃ g ∈ G_E, a ∈ g ∧ b ∈ g) u (vFace z) := by
                intro u hu
                rcases Finset.mem_union.mp hu with hF | hT
                · rcases Finset.mem_image.mp hF with ⟨z, hz, rfl⟩
                  exact ⟨z, hz, Relation.ReflTransGen.refl⟩
                · rcases Finset.mem_image.mp hT with ⟨t, ht_fin, rfl⟩
                  have ht := List.mem_toFinset.mp ht_fin
                  have hpos : 0 < (remVerts t).length := by rw [hRemLen2 t ht]; decide
                  obtain ⟨z, hz_rem⟩ := List.exists_mem_of_length_pos hpos
                  have hg : ({vFace z, vTet t} : Finset _) ∈ G_E :=
                    List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hz_rem⟩
                  exact ⟨z, hRemInLk t ht z hz_rem,
                    Relation.ReflTransGen.single ⟨_, hg, by simp, by simp⟩⟩
              have hSymmG : ∀ {x y : Fin M₁.n},
                  Relation.ReflTransGen (fun a b => ∃ g ∈ G_E, a ∈ g ∧ b ∈ g) x y →
                  Relation.ReflTransGen (fun a b => ∃ g ∈ G_E, a ∈ g ∧ b ∈ g) y x := by
                intro x y hxy
                induction hxy with
                | refl => exact Relation.ReflTransGen.refl
                | tail _ hstep ih =>
                  rcases hstep with ⟨g, hg, ha, hb⟩
                  exact (Relation.ReflTransGen.single ⟨g, hg, hb, ha⟩).trans ih
              intro u₁ hu₁ u₂ hu₂
              obtain ⟨z₁, hz₁, hr₁⟩ := hAnyToFace u₁ hu₁
              obtain ⟨z₂, hz₂, hr₂⟩ := hAnyToFace u₂ hu₂
              exact (hr₁.trans (hFaceConn z₁ hz₁ z₂ hz₂)).trans (hSymmG hr₂)

            have hDeg_GE : ∀ u ∈ G_V, (G_E.filter (fun g => decide (u ∈ g))).length = 2 := by
              have hFilterFlatMap : ∀ {α β : Type} (L : List α) (f : α → List β) (p : β → Bool),
                  (L.flatMap f).filter p = L.flatMap (fun x => (f x).filter p) := by
                intro α β L f p
                induction L with
                | nil => simp
                | cons hd tl ih => simp [List.flatMap_cons, List.filter_append, ih]
              have hNodupFilt1 : ∀ {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) {x : α},
                  x ∈ L → (L.filter (fun y => decide (y = x))).length = 1 := by
                intro α _ L hnd x hx
                induction L with
                | nil => exact False.elim (List.not_mem_nil hx)
                | cons hd tl ih =>
                  obtain ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
                  rcases List.mem_cons.mp hx with rfl | htl
                  · simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons,
                      Nat.succ_eq_add_one, Nat.add_eq_right, List.length_eq_zero_iff, List.filter_eq_nil_iff]
                    intro y hy hdec
                    exact hnot ((of_decide_eq_true hdec) ▸ hy)
                  · have hne : hd ≠ x := fun hEq => hnot (hEq ▸ htl)
                    simp [hne, ih hnd_tl htl]
              intro u hu
              dsimp only [G_E]
              rw [hFilterFlatMap, List.length_flatMap]
              rcases Finset.mem_union.mp hu with hF | hT
              · rcases Finset.mem_image.mp hF with ⟨z₀, hz₀_lk, rfl⟩
                have hEachT : ∀ t ∈ T_e0,
                    (((remVerts t).map (fun z => ({vFace z, vTet t} : Finset _))).filter
                      (fun g => decide (vFace z₀ ∈ g))).length =
                    if decide (z₀ ∈ zhTetFinset t \ e₀) then 1 else 0 := by
                  intro t ht
                  rw [List.filter_map, List.length_map]
                  have hfEq : (remVerts t).filter
                      ((fun g => decide (vFace z₀ ∈ g)) ∘ fun z => ({vFace z, vTet t} : Finset _)) =
                    (remVerts t).filter (fun z => decide (z = z₀)) := by
                    refine List.filter_congr fun z hz => ?_
                    have hz_lk := hRemInLk t ht z hz
                    have hiff : vFace z₀ ∈ ({vFace z, vTet t} : Finset _) ↔ z = z₀ := by
                      simp only [Finset.mem_insert, Finset.mem_singleton]
                      exact ⟨fun h => h.elim (fun h1 => (hvFace_inj hz₀_lk hz_lk h1).symm)
                          (fun h2 => False.elim (hvFace_ne_vTet z₀ hz₀_lk t ht h2)),
                        fun h => Or.inl (congrArg vFace h.symm)⟩
                    simp [hiff]
                  rw [hfEq]
                  by_cases hz_in : z₀ ∈ zhTetFinset t \ e₀
                  · simp only [decide_eq_true hz_in, ↓reduceIte]
                    exact hNodupFilt1 (hRemNodup t) ((hRemMem t z₀).mpr hz_in)
                  · simp only [decide_eq_false hz_in, Bool.false_eq_true, ↓reduceIte,
                      List.length_eq_zero_iff, List.filter_eq_nil_iff]
                    intro z hz hdec
                    exact hz_in (of_decide_eq_true hdec ▸ (hRemMem t z).mp hz)
                have hMapEq := List.map_congr_left hEachT
                rw [hMapEq]
                have hSumInd : ∀ L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
                    (L.map (fun t => if decide (z₀ ∈ zhTetFinset t \ e₀) then 1 else 0)).sum =
                    (L.filter (fun t => decide (z₀ ∈ zhTetFinset t \ e₀))).length := by
                  intro L; induction L with
                  | nil => simp
                  | cons hd tl ih =>
                    simp only [List.map_cons, List.sum_cons, List.filter_cons]
                    cases decide (z₀ ∈ zhTetFinset hd \ e₀) <;>
                      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih] <;> omega
                rw [hSumInd T_e0]
                have hDegEq : (lkEdges_w.filter (fun s => decide (z₀ ∈ s))).length =
                    (T_e0.filter (fun t => decide (z₀ ∈ zhTetFinset t \ e₀))).length := by
                  dsimp only [lkEdges_w]; rw [List.filter_map, List.length_map]
                  rfl
                rw [← hDegEq]
                exact hlkDeg_w z₀ hz₀_lk
              · rcases Finset.mem_image.mp hT with ⟨t₀, ht₀_fin, rfl⟩
                have ht₀ := List.mem_toFinset.mp ht₀_fin
                have hEachT : ∀ t ∈ T_e0,
                    (((remVerts t).map (fun z => ({vFace z, vTet t} : Finset _))).filter
                      (fun g => decide (vTet t₀ ∈ g))).length =
                    if decide (t = t₀) then 2 else 0 := by
                  intro t ht
                  rw [List.filter_map, List.length_map]
                  by_cases htt : t = t₀
                  · subst htt
                    simp only [decide_true, ↓reduceIte]
                    have hfAll : (remVerts t).filter
                        ((fun g => decide (vTet t ∈ g)) ∘ fun z => ({vFace z, vTet t} : Finset _)) =
                      remVerts t := by
                      rw [List.filter_eq_self]; intro z _; simp
                    rw [hfAll, hRemLen2 t ht]
                  · simp only [decide_eq_false htt, Bool.false_eq_true, ↓reduceIte,
                      List.length_eq_zero_iff, List.filter_eq_nil_iff]
                    intro z hz hdec
                    have hm := of_decide_eq_true hdec
                    simp only [Function.comp_apply, Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with htf | htu
                    · exact hvFace_ne_vTet z (hRemInLk t ht z hz) t₀ ht₀ htf.symm
                    · exact htt (hvTet_inj t ht t₀ ht₀ htu.symm)
                rw [List.map_congr_left hEachT]
                have hSum2 : ∀ {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) {x : α},
                    x ∈ L → (L.map (fun y => if decide (y = x) then 2 else 0)).sum = 2 := by
                  intro α _ L hnd x hx
                  induction L with
                  | nil => exact False.elim (List.not_mem_nil hx)
                  | cons hd tl ih =>
                    obtain ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
                    rcases List.mem_cons.mp hx with hxhd | htl
                    · rw [hxhd]
                      simp only [List.map_cons, decide_true, ↓reduceIte, List.sum_cons,
                        Nat.add_eq_left, List.sum_eq_zero_iff, List.mem_map]
                      rintro _ ⟨y, hy, rfl⟩
                      have hne : y ≠ hd := fun hEq => hnot (hEq ▸ hy)
                      simp [hne]
                    · have hne : hd ≠ x := fun hEq => hnot (hEq ▸ htl)
                      simp only [List.map_cons, decide_eq_false hne, Bool.false_eq_true,
                        ↓reduceIte, List.sum_cons, Nat.zero_add, ih hnd_tl htl]
                exact hSum2 hTe0_nodup ht₀

            have hMapInsNodup : (G_E.map (fun g => insert a₀ g)).Nodup := by
              refine hGE_nodup.map_on fun g₁ hg₁ g₂ hg₂ hEq => ?_
              have ha₁ : a₀ ∉ g₁ := fun h => ha₀_not_GV ((hGE_prop g₁ hg₁).2 h)
              have ha₂ : a₀ ∉ g₂ := fun h => ha₀_not_GV ((hGE_prop g₂ hg₂).2 h)
              rw [← Finset.erase_insert ha₁, ← Finset.erase_insert ha₂, hEq]

            have hPermWheel : (lkTrisOf v).Perm (G_E.map (fun g => insert a₀ g)) := by
              rw [List.perm_ext_iff_of_nodup (hLkTrisNodup v) hMapInsNodup]
              intro F
              constructor
              · intro hF_lk
                obtain ⟨τ_sd, hτ_raw, hv_sd, hF_img⟩ := (hLkTrisChar v F).mp hF_lk
                rw [hq_val] at hv_sd hF_img
                obtain ⟨hτ_mem, hτ_cut_dec⟩ := List.mem_filter.mp hτ_raw
                have hτ_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := of_decide_eq_true hτ_cut_dec
                obtain ⟨t', p₀, p₁, p₂, p₃, ht'_mem, hτ_set, hcp0, hp01, hp12, hp23, hp3⟩ :=
                  (hFlag_fwd τ_sd hτ_mem).2 ⟨q.1, hv_sd, hq_inter'⟩
                have hlt01 := Finset.card_lt_card hp01
                have hlt12 := Finset.card_lt_card hp12
                have hlt23 := Finset.card_lt_card hp23
                have hcp3 : (sOf p₃).card = 4 := by rw [hp3]; exact hMan_K'.2.2.1 t' ht'_mem
                have hcp1 : (sOf p₁).card = 2 := by omega
                have hcp2 : (sOf p₂).card = 3 := by omega
                have hq_eq_p1 : q.1 = p₁ := by
                  have h_c : (sOf q.1).card = 2 := hc2
                  have hq_mem := hv_sd; rw [hτ_set] at hq_mem
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
                  rcases hq_mem with hEq | hEq | hEq | hEq
                  · exfalso; rw [hEq] at h_c; omega
                  · exact hEq
                  · exfalso; rw [hEq] at h_c; omega
                  · exfalso; rw [hEq] at h_c; omega
                have hp1_eq_e0 : sOf p₁ = e₀ := hq_eq_p1 ▸ rfl
                have he0_sub_t' : e₀ ⊆ zhTetFinset t' := by
                  rw [← hp3, ← hp1_eq_e0]; exact hp12.subset.trans hp23.subset
                have ht'_in_Te0 : t' ∈ T_e0 :=
                  List.mem_filter.mpr ⟨ht'_mem, decide_eq_true he0_sub_t'⟩
                have hp0_in : p₀ ∈ zhTetFinset τ_sd := by rw [hτ_set]; simp
                obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hcp0
                have hx₀_notC : x₀ ∉ C'₁ := fun hxC =>
                  hτ_cut p₀ hp0_in (by rw [hx₀_eq]; exact Finset.singleton_subset_iff.mpr hxC)
                have hx₀_in_e0 : x₀ ∈ e₀ := by
                  rw [← hp1_eq_e0]; exact hp01.subset (hx₀_eq ▸ Finset.mem_singleton_self _)
                have hx₀_eq_w0 : x₀ = w₀ := by
                  rw [he₀_pair] at hx₀_in_e0
                  rcases Finset.mem_insert.mp hx₀_in_e0 with hvc | hw
                  · exact False.elim (hx₀_notC (hvc ▸ hz_q_C))
                  · exact Finset.mem_singleton.mp hw
                have hp0_sOf : sOf p₀ = {w₀} := by rw [hx₀_eq, hx₀_eq_w0]
                have hc_sdiff2 : (sOf p₂ \ e₀).card = 1 := by
                  rw [← hp1_eq_e0, hCardSdiffSub hp12.subset, hcp2, hcp1]
                obtain ⟨z, hz_sd⟩ := Finset.card_eq_one.mp hc_sdiff2
                have hz_sdiff : z ∈ sOf p₂ \ e₀ := hz_sd ▸ Finset.mem_singleton_self _
                have hz_in_rem : z ∈ remVerts t' := (hRemMem t' z).mpr
                  (Finset.mem_sdiff.mpr ⟨hp3 ▸ hp23.subset (Finset.mem_sdiff.mp hz_sdiff).1,
                    (Finset.mem_sdiff.mp hz_sdiff).2⟩)
                have hp2_sOf : sOf p₂ = insert z e₀ := by
                  have hsub : insert z e₀ ⊆ sOf p₂ := Finset.insert_subset
                    (Finset.mem_sdiff.mp hz_sdiff).1 (hp1_eq_e0 ▸ hp12.subset)
                  have hc_ins : (insert z e₀).card = 3 := by
                    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hz_sdiff).2, hc2]
                  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                have hg_in_GE : ({vFace z, vTet t'} : Finset _) ∈ G_E :=
                  List.mem_flatMap.mpr ⟨t', ht'_in_Te0, List.mem_map_of_mem hz_in_rem⟩
                have hp1_sdiff : zhTetFinset τ_sd \ {q.1} = {p₀, p₂, p₃} := by
                  rw [hτ_set, hq_eq_p1]
                  ext p; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨(rfl | rfl | rfl | rfl), hne⟩
                    · left; rfl
                    · exact False.elim (hne rfl)
                    · right; left; rfl
                    · right; right; rfl
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨by simp, fun h => by rw [h] at hcp0; omega⟩
                    · exact ⟨by simp, fun h => by rw [h] at hcp2; omega⟩
                    · exact ⟨by simp, fun h => by rw [h] at hcp3; omega⟩
                have hFEq : insert a₀ ({vFace z, vTet t'} : Finset _) = F := by
                  apply Finset.image_injective hemb_v_inj
                  rw [hF_img, hp1_sdiff]
                  have hz_lk := hRemInLk t' ht'_in_Te0 z hz_in_rem
                  have heq0 : emb_v a₀ = p₀ := hsOf_inj (ha₀_sOf.trans hp0_sOf.symm)
                  have heq2 : emb_v (vFace z) = p₂ := hsOf_inj ((hvFace_sOf z hz_lk).trans hp2_sOf.symm)
                  have heq3 : emb_v (vTet t') = p₃ := hsOf_inj ((hvTet_sOf t' ht'_in_Te0).trans hp3.symm)
                  simp [heq0, heq2, heq3]
                exact List.mem_map.mpr ⟨{vFace z, vTet t'}, hg_in_GE, hFEq⟩
              · intro hF_wheel
                rcases List.mem_map.mp hF_wheel with ⟨g, hg, rfl⟩
                rcases List.mem_flatMap.mp hg with ⟨t, ht_in_Te0, hg_t⟩
                rcases List.mem_map.mp hg_t with ⟨z, hz_rem, rfl⟩
                have ht_mem := (List.mem_filter.mp ht_in_Te0).1
                have he0_sub := of_decide_eq_true (List.mem_filter.mp ht_in_Te0).2
                obtain ⟨hz_in_t, hz_not_e0⟩ := Finset.mem_sdiff.mp ((hRemMem t z).mp hz_rem)
                have hz_lk := hRemInLk t ht_in_Te0 z hz_rem
                have ht_inter : (zhTetFinset t ∩ C'₁).Nonempty :=
                  ⟨v_c, Finset.mem_inter.mpr ⟨he0_sub hz_q_in, hz_q_C⟩⟩
                have hc_ins : (insert z e₀).card = 3 := by
                  rw [Finset.card_insert_of_notMem hz_not_e0, hc2]
                have hs01 : ({w₀} : Finset _) ⊂ e₀ := Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.singleton_subset_iff.mpr hw_q_in, fun hEq => by
                    have := congrArg Finset.card hEq; simp [hc2] at this⟩
                have hs12 : e₀ ⊂ insert z e₀ := Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.subset_insert _ _, fun hEq => by
                    have := congrArg Finset.card hEq; rw [hc2, hc_ins] at this; omega⟩
                have hs23 : insert z e₀ ⊂ zhTetFinset t := Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.insert_subset hz_in_t he0_sub, fun hEq => by
                    have := congrArg Finset.card hEq
                    rw [hc_ins, hMan_K'.2.2.1 t ht_mem] at this; omega⟩
                obtain ⟨τ_sd, hτ_mem, hImg_sOf⟩ :=
                  hFlag_bwd t ht_mem ht_inter {w₀} e₀ (insert z e₀)
                    (Finset.card_singleton _) hs01 hs12 hs23
                have hτ_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := by
                  intro p hp hp_sub
                  have hsm : sOf p ∈ ({{w₀}, e₀, insert z e₀, zhTetFinset t} : Finset _) := by
                    rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf hp
                  have hw_p : w₀ ∈ sOf p := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hsm
                    rcases hsm with hEq | hEq | hEq | hEq
                    · rw [hEq]; simp
                    · rw [hEq]; exact hw_q_in
                    · rw [hEq]; exact Finset.mem_insert_of_mem hw_q_in
                    · rw [hEq]; exact he0_sub hw_q_in
                  exact hw_q_notC (hp_sub hw_p)
                have hτ_raw : τ_sd ∈ T_cut_raw :=
                  List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hτ_cut⟩
                have hq_in_τ : q.1 ∈ zhTetFinset τ_sd := by
                  have hm : sOf q.1 ∈ (zhTetFinset τ_sd).image sOf := by
                    change e₀ ∈ _; rw [hImg_sOf]; simp
                  rcases Finset.mem_image.mp hm with ⟨p, hp, hp_eq⟩
                  exact hsOf_inj hp_eq ▸ hp
                refine (hLkTrisChar v _).mpr ⟨τ_sd, hτ_raw, hq_val.symm ▸ hq_in_τ, ?_⟩
                apply Finset.image_injective hsOf_inj
                have hLHS : ((insert a₀ ({vFace z, vTet t} : Finset _)).image emb_v).image sOf =
                    {{w₀}, insert z e₀, zhTetFinset t} := by
                  simp [ha₀_sOf, hvFace_sOf z hz_lk, hvTet_sOf t ht_in_Te0]
                have hRHS : (zhTetFinset τ_sd \ {emb_v v}).image sOf =
                    {{w₀}, insert z e₀, zhTetFinset t} := by
                  ext A; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton, hq_val]
                  constructor
                  · rintro ⟨p, ⟨hp_in, hp_ne⟩, rfl⟩
                    have hsm : sOf p ∈ ({{w₀}, e₀, insert z e₀, zhTetFinset t} : Finset _) := by
                      rw [← hImg_sOf]; exact Finset.mem_image_of_mem sOf hp_in
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hsm ⊢
                    rcases hsm with h0 | h1 | h2 | h3
                    · left; exact h0
                    · exact False.elim (hp_ne (hsOf_inj h1))
                    · right; left; exact h2
                    · right; right; exact h3
                  · intro hA_mem
                    have hA_in4 : A ∈ (zhTetFinset τ_sd).image sOf := by
                      rw [hImg_sOf]
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hA_mem ⊢
                      rcases hA_mem with h | h | h
                      · left; exact h
                      · right; right; left; exact h
                      · right; right; right; exact h
                    rcases Finset.mem_image.mp hA_in4 with ⟨p, hp_in, hp_eq⟩
                    refine ⟨p, ⟨hp_in, fun hEq => ?_⟩, hp_eq⟩
                    rw [hEq] at hp_eq
                    have hcA : A.card = 2 := hp_eq ▸ hc2
                    have hct4 : (zhTetFinset t).card = 4 := hMan_K'.2.2.1 t ht_mem
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hA_mem
                    rcases hA_mem with hEqA | hEqA | hEqA
                    · rw [hEqA] at hcA; simp at hcA
                    · rw [hEqA, hc_ins] at hcA; omega
                    · rw [hEqA, hct4] at hcA; omega
                rw [hLHS, hRHS]

            exact hToolkit.2.2.2 a₀ G_V G_E (lkTrisOf v)
              ha₀_not_GV hGV_ne hGE_nodup hGE_prop hConn_GE hDeg_GE hPermWheel

      · 
        have hq_disj : sOf q.1 ∩ C'₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hq_inter
        have hDisjNoBic : ∀ τ_sd ∈ K_sd.tets, q.1 ∈ zhTetFinset τ_sd →
            ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ C'₁) := by
          intro τ_sd hτ_mem hq_in p hp_in hp_sub
          obtain ⟨z_p, hz_p⟩ := (hsOf_props p).1
          have hp_inter : (sOf p ∩ C'₁).Nonempty := ⟨z_p, Finset.mem_inter.mpr ⟨hz_p, hp_sub hz_p⟩⟩
          obtain ⟨_, q₀, q₁, q₂, q₃, _, hτ_set, hcard0, hs01, hs12, hs23, _⟩ :=
            (hFlag_fwd τ_sd hτ_mem).2 ⟨p, hp_in, hp_inter⟩
          have hs0_sub : ∀ x ∈ zhTetFinset τ_sd, sOf q₀ ⊆ sOf x := by
            intro x hx; rw [hτ_set] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact Finset.Subset.rfl
            · exact hs01.subset
            · exact hs01.subset.trans hs12.subset
            · exact hs01.subset.trans (hs12.subset.trans hs23.subset)
          obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hcard0
          have hz₀_q : z₀ ∈ sOf q.1 := hs0_sub q.1 hq_in (hz₀_eq ▸ Finset.mem_singleton_self _)
          have hz₀_C : z₀ ∈ C'₁ := (hs0_sub p hp_in |>.trans hp_sub)
            (hz₀_eq ▸ Finset.mem_singleton_self _)
          have hz₀_inter : z₀ ∈ sOf q.1 ∩ C'₁ := Finset.mem_inter.mpr ⟨hz₀_q, hz₀_C⟩
          rw [hq_disj] at hz₀_inter
          exact Finset.notMem_empty _ hz₀_inter

        set lkTris_sd := (K_sd.tets.filter (fun τ => decide (q.1 ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {q.1})
        let ι_sd_M : Fin K_sd.n → Fin M₁.n := fun p =>
          if hp : P_cut p then r ⟨p, hp⟩ else v

        have hVertSdCut : ∀ p ∈ surf2Verts K_sd.n lkTris_sd, P_cut p := by
          intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨s, hs, hps⟩
          rcases List.mem_map.mp hs with ⟨τ_sd, hτ_filt, rfl⟩
          obtain ⟨hτ_mem, hq_dec⟩ := List.mem_filter.mp hτ_filt
          have hq_in := of_decide_eq_true hq_dec
          exact ⟨τ_sd, hτ_mem, hDisjNoBic τ_sd hτ_mem hq_in, (Finset.mem_sdiff.mp hps).1⟩

        have hιSdM_inv : ∀ p ∈ surf2Verts K_sd.n lkTris_sd, emb_v (ι_sd_M p) = p := by
          intro p hp
          dsimp only [ι_sd_M]; rw [dif_pos (hVertSdCut p hp), hemb_v_r]

        have hInj_sdM : Set.InjOn ι_sd_M (surf2Verts K_sd.n lkTris_sd : Set (Fin K_sd.n)) := by
          intro p₁ hp₁ p₂ hp₂ hEq
          rw [← hιSdM_inv p₁ hp₁, ← hιSdM_inv p₂ hp₂, hEq]

        have hLkSdNodup : lkTris_sd.Nodup := by
          have hSubNd : ((K_sd.tets.filter (fun τ => decide (q.1 ∈ zhTetFinset τ))).map
              zhTetFinset).Nodup :=
            hMan_sd.2.1.sublist ((List.filter_sublist).map zhTetFinset)
          have hEqM : lkTris_sd =
              ((K_sd.tets.filter (fun τ => decide (q.1 ∈ zhTetFinset τ))).map zhTetFinset).map
                (fun A => A \ {q.1}) := by
            dsimp only [lkTris_sd]; rw [List.map_map]; rfl
          rw [hEqM]
          refine hSubNd.map_on fun A hA B hB hEq => ?_
          rcases List.mem_map.mp hA with ⟨tA, htA, rfl⟩
          rcases List.mem_map.mp hB with ⟨tB, htB, rfl⟩
          have hqA := of_decide_eq_true (List.mem_filter.mp htA).2
          have hqB := of_decide_eq_true (List.mem_filter.mp htB).2
          have hIns : ∀ S : Finset (Fin K_sd.n), q.1 ∈ S → insert q.1 (S \ {q.1}) = S := by
            intro S hqS; ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨fun h => h.elim (fun h1 => h1 ▸ hqS) And.left,
              fun hx => if hxq : x = q.1 then Or.inl hxq else Or.inr ⟨hx, hxq⟩⟩
          rw [← hIns _ hqA, ← hIns _ hqB, hEq]

        have hMapSdNodup : (lkTris_sd.map (fun s => s.image ι_sd_M)).Nodup := by
          refine hLkSdNodup.map_on fun s₁ hs₁ s₂ hs₂ hEq => ?_
          have hs1_sub : s₁ ⊆ surf2Verts K_sd.n lkTris_sd :=
            fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, s₁, hs₁, hx⟩
          have hs2_sub : s₂ ⊆ surf2Verts K_sd.n lkTris_sd :=
            fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, s₂, hs₂, hx⟩
          ext x; constructor
          · intro hx
            rcases Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem ι_sd_M hx) with ⟨y, hy, hyx⟩
            exact hInj_sdM (hs2_sub hy) (hs1_sub hx) hyx ▸ hy
          · intro hx
            rcases Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem ι_sd_M hx) with ⟨y, hy, hyx⟩
            exact hInj_sdM (hs1_sub hy) (hs2_sub hx) hyx ▸ hy

        have hPermSd : (lkTrisOf v).Perm (lkTris_sd.map (fun s => s.image ι_sd_M)) := by
          rw [List.perm_ext_iff_of_nodup (hLkTrisNodup v) hMapSdNodup]
          intro F
          constructor
          · intro hF_lk
            obtain ⟨τ_sd, hτ_raw, hv_sd, hF_img⟩ := (hLkTrisChar v F).mp hF_lk
            rw [hq_val] at hv_sd hF_img
            have hτ_mem := (List.mem_filter.mp hτ_raw).1
            have hs_in_lk : zhTetFinset τ_sd \ {q.1} ∈ lkTris_sd :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hv_sd⟩)
            have hFEq : (zhTetFinset τ_sd \ {q.1}).image ι_sd_M = F := by
              apply Finset.image_injective hemb_v_inj
              rw [hF_img, Finset.image_image]
              conv_rhs => rw [← @Finset.image_id _ (zhTetFinset τ_sd \ {q.1})]
              refine Finset.image_congr fun p hp => ?_
              exact hιSdM_inv p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, _, hs_in_lk, hp⟩)
            exact List.mem_map.mpr ⟨zhTetFinset τ_sd \ {q.1}, hs_in_lk, hFEq⟩
          · intro hF_sd
            rcases List.mem_map.mp hF_sd with ⟨s, hs, rfl⟩
            rcases List.mem_map.mp hs with ⟨τ_sd, hτ_filt, rfl⟩
            obtain ⟨hτ_mem, hq_dec⟩ := List.mem_filter.mp hτ_filt
            have hq_in := of_decide_eq_true hq_dec
            have hτ_raw : τ_sd ∈ T_cut_raw :=
              List.mem_filter.mpr ⟨hτ_mem, decide_eq_true (hDisjNoBic τ_sd hτ_mem hq_in)⟩
            refine (hLkTrisChar v _).mpr ⟨τ_sd, hτ_raw, hq_val.symm ▸ hq_in, ?_⟩
            rw [hq_val, Finset.image_image]
            conv_rhs => rw [← @Finset.image_id _ (zhTetFinset τ_sd \ {q.1})]
            refine Finset.image_congr fun p hp => ?_
            exact hιSdM_inv p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, _, hs, hp⟩)

        have hBdryIff := (hBdryVertCrit q).1 hq_disj
        rw [hrq] at hBdryIff
        refine ⟨fun hNoBdryM => ?_, fun hBdryM => ⟨?_, hLkBdryEdgesIff v, hChordless v hBdryM⟩⟩
        · have hNoBdrySd : ∀ F : Finset (Fin K_sd.n), K_sd.isBdryFace F → q.1 ∉ F :=
            fun F hF hqF => by
              rcases hBdryIff.mpr ⟨F, hF, hqF⟩ with ⟨F₁, hF₁, hvF₁⟩
              exact hNoBdryM F₁ hF₁ hvF₁
          obtain ⟨hCl_sd, hConn_sd, hEuler_sd⟩ := (hMan_sd.2.2.2.2.2.2 q.1).1 hNoBdrySd
          exact hClosedSurfIso lkTris_sd (lkTrisOf v) ι_sd_M
            hCl_sd hConn_sd hEuler_sd hInj_sdM hPermSd
        · have hDisk_sd := ((hMan_sd.2.2.2.2.2.2 q.1).2 (hBdryIff.mp hBdryM)).1
          exact hToolkit.1 lkTris_sd (lkTrisOf v) ι_sd_M hDisk_sd hInj_sdM hPermSd

    exact ⟨hClause1, hClause2, hClause3, hClause4, hClause5, hClause6, hClause7⟩

  intro n_amb K' ι_K' σ'_side N₂ tris₂ vMap K_sd ι_sd sOf hOri _hNodup₂ hTwoSided hSd
  let M₁ := fc1tpcCutMan3 K' vMap K_sd sOf
  let ι₁ := fc1tpcIota1 K' ι_K' vMap K_sd ι_sd sOf
  let T_minus := fc1tpcTLid K' σ'_side vMap K_sd sOf false
  let T_plus := fc1tpcTLid K' σ'_side vMap K_sd sOf true
  let B_in₁ := fc1tpcBIn1 K' vMap K_sd sOf
  let r_cut := fc1tpcRCut K' vMap K_sd sOf
  obtain ⟨hInj_ι₁, hr_eval, hComp_X1, hUnion_carr, hSeg1, hSeg2⟩ :=
    h_s2 n_amb K' ι_K' σ'_side N₂ tris₂ vMap K_sd ι_sd sOf hTwoSided hSd
  have hSpec3 := h_s3 n_amb K' ι_K' σ'_side N₂ tris₂ vMap K_sd ι_sd sOf hTwoSided hSd
  have hMan_M₁ : IsFC1CombMan3 M₁ :=
    h_s4 h_s1 n_amb K' ι_K' σ'_side N₂ tris₂ vMap K_sd ι_sd sOf hOri hTwoSided hSd hSpec3
  obtain ⟨hCl_m, hCl_p, hCl_b, hDisj_mp, hDisj_mb, hDisj_pb, hBdryEq, hImg_Bin,
    hInter_XM, hImg_Tm, hImg_Tp, hInnerLift, _, _⟩ := hSpec3
  refine ⟨M₁, ι₁, T_minus, T_plus, B_in₁, r_cut, ?_, hr_eval, hInnerLift⟩
  exact ⟨hMan_M₁, hInj_ι₁, hComp_X1, hUnion_carr,
    hCl_m, hCl_p, hCl_b, hDisj_mp, hDisj_mb, hDisj_pb,
    hBdryEq, hImg_Bin, hInter_XM, hImg_Tm, hImg_Tp, hSeg1, hSeg2⟩

