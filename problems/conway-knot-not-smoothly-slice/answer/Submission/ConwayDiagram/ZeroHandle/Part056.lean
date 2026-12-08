import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part050
import Submission.ConwayDiagram.ZeroHandle.Part055

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_fc1_link_transport_and_disk_double : (∀ {N₀ N : ℕ} (φ : Fin N₀ → Fin N) (D₀ : List (Finset (Fin N₀))),
      Function.Injective φ →
      IsCombDisk2 N₀ D₀ →
      IsCombDisk2 N (D₀.map (Finset.image φ))) ∧
    ∀ (M : ZHCombMan3),
      M.tets ≠ [] →
      (M.tets.map zhTetFinset).Nodup →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, ∃ t ∈ M.tets, v ∈ zhTetFinset t) →
      (∀ f : Finset (Fin M.n), f.card = 3 → (∃ t ∈ M.tets, f ⊆ zhTetFinset t) →
        (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) →
      (∀ (M₀ : ZHCombMan3) (z₀ : Fin M₀.n) (φ : Fin M₀.n → Fin M.n),
        IsFC1CombMan3 M₀ →
        Function.Injective φ →
        List.Perm (M.tets.filter (fun t => decide (φ z₀ ∈ zhTetFinset t)))
          ((M₀.tets.filter (fun t₀ => decide (z₀ ∈ zhTetFinset t₀))).map (pbtcMapTet φ)) →
        (∀ f₀ : Finset (Fin M₀.n), M₀.isBdryFace f₀ → z₀ ∈ f₀ →
          M.isBdryFace (f₀.image φ)) →
        ((∃ f : Finset (Fin M.n), M.isBdryFace f ∧ φ z₀ ∈ f) →
          ∀ f : Finset (Fin M.n), M.isBdryFace f →
            ∃ f₀ : Finset (Fin M₀.n), M₀.isBdryFace f₀ ∧ f = f₀.image φ) →
        let lkTris := (M.tets.filter (fun t => decide (φ z₀ ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {φ z₀})
        ((∀ f : Finset (Fin M.n), M.isBdryFace f → φ z₀ ∉ f) →
          IsClosedCombSurf2 M.n lkTris ∧
          IsSimpleGraphConn (surf2Verts M.n lkTris) lkTris ∧
          ((surf2Verts M.n lkTris).card : ℤ) - ((surf2Edges M.n lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2) ∧
        ((∃ f : Finset (Fin M.n), M.isBdryFace f ∧ φ z₀ ∈ f) →
          IsCombDisk2 M.n lkTris ∧
          (∀ e : Finset (Fin M.n),
            e ∈ surf2BdryEdges M.n lkTris ↔
              (e.card = 2 ∧ φ z₀ ∉ e ∧ M.isBdryFace (insert (φ z₀) e))) ∧
          M.closedStar (φ z₀) ∩ M.bdryCarrier =
            {w : Fin M.n → ℝ | ∃ f : Finset (Fin M.n),
              M.isBdryFace f ∧ φ z₀ ∈ f ∧ w ∈ zhSimplexCarrier M.n f})) ∧
      (∀ (v : Fin M.n) (D₁ D₂ : List (Finset (Fin M.n))),
        (∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
        let lkTris := (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})
        List.Perm lkTris (D₁ ++ D₂) →
        IsCombDisk2 M.n D₁ →
        surf2Verts M.n D₁ ∩ surf2Verts M.n D₂ ⊆
          Finset.univ.filter (fun x => ∃ e ∈ surf2BdryEdges M.n D₁, x ∈ e) →
        PFGSFHalfLinkDisk M.n D₂ →
        IsClosedCombSurf2 M.n lkTris ∧
        IsSimpleGraphConn (surf2Verts M.n lkTris) lkTris ∧
        ((surf2Verts M.n lkTris).card : ℤ) - ((surf2Edges M.n lkTris).card : ℤ) +
          (lkTris.length : ℤ) = 2) :=
by
  
  
  
  have hImage_sdiff_singleton : ∀ {N₀ N : ℕ} {φ : Fin N₀ → Fin N} (hφ : Function.Injective φ)
      (s₀ : Finset (Fin N₀)) (v₀ : Fin N₀),
      (s₀.image φ) \ {φ v₀} = (s₀ \ {v₀}).image φ := by
    intro N₀ N φ hφ s₀ v₀
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hne⟩
      exact ⟨x, ⟨hx, fun h => hne (congrArg φ h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h => hne (hφ h)⟩

  have hSurf2Verts_image : ∀ {N₀ N : ℕ} (φ : Fin N₀ → Fin N) (L₀ : List (Finset (Fin N₀))),
      surf2Verts N (L₀.map (Finset.image φ)) = (surf2Verts N₀ L₀).image φ := by
    intro N₀ N φ L₀
    ext x
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨f₀, hf₀, rfl⟩, hx⟩
      rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
      exact ⟨x₀, ⟨f₀, hf₀, hx₀⟩, rfl⟩
    · rintro ⟨x₀, ⟨f₀, hf₀, hx₀⟩, rfl⟩
      exact ⟨f₀.image φ, ⟨f₀, hf₀, rfl⟩, Finset.mem_image_of_mem φ hx₀⟩

  have hSurf2Edges_image : ∀ {N₀ N : ℕ} {φ : Fin N₀ → Fin N} (hφ : Function.Injective φ)
      (L₀ : List (Finset (Fin N₀))),
      surf2Edges N (L₀.map (Finset.image φ)) = (surf2Edges N₀ L₀).image (Finset.image φ) := by
    intro N₀ N φ hφ L₀
    ext e
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨he_card, _, ⟨f₀, hf₀, rfl⟩, he_sub⟩
      let e₀ : Finset (Fin N₀) := f₀.filter (fun x => φ x ∈ e)
      have he₀_sub : e₀ ⊆ f₀ := Finset.filter_subset _ _
      have he₀_img : e₀.image φ = e := by
        ext y
        simp only [e₀, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hφx⟩, rfl⟩
          exact hφx
        · intro hy
          rcases Finset.mem_image.mp (he_sub hy) with ⟨x, hx_f₀, rfl⟩
          exact ⟨x, ⟨hx_f₀, hy⟩, rfl⟩
      have he₀_card : e₀.card = 2 := by
        rw [← Finset.card_image_of_injective e₀ hφ, he₀_img, he_card]
      exact ⟨e₀, ⟨he₀_card, f₀, hf₀, he₀_sub⟩, he₀_img⟩
    · rintro ⟨e₀, ⟨he₀_card, f₀, hf₀, he₀_sub⟩, rfl⟩
      exact ⟨by rw [Finset.card_image_of_injective e₀ hφ, he₀_card],
        f₀.image φ, ⟨f₀, hf₀, rfl⟩, Finset.image_subset_image he₀_sub⟩

  have hFiltSub_image : ∀ {N₀ N : ℕ} {φ : Fin N₀ → Fin N} (hφ : Function.Injective φ)
      (L₀ : List (Finset (Fin N₀))) (s₀ : Finset (Fin N₀)),
      ((L₀.map (Finset.image φ)).filter (fun f => decide (s₀.image φ ⊆ f))).length =
        (L₀.filter (fun f₀ => decide (s₀ ⊆ f₀))).length := by
    intro N₀ N φ hφ L₀ s₀
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun f₀ _ => ?_
    simp [Finset.image_subset_image_iff hφ]

  have hSurf2BdryEdges_image : ∀ {N₀ N : ℕ} {φ : Fin N₀ → Fin N} (hφ : Function.Injective φ)
      (L₀ : List (Finset (Fin N₀))),
      surf2BdryEdges N (L₀.map (Finset.image φ)) =
        (surf2BdryEdges N₀ L₀).image (Finset.image φ) := by
    intro N₀ N φ hφ L₀
    ext e
    simp only [surf2BdryEdges, Finset.mem_filter, hSurf2Edges_image hφ L₀, Finset.mem_image]
    constructor
    · rintro ⟨⟨e₀, he₀_E, rfl⟩, hlen⟩
      rw [hFiltSub_image hφ L₀ e₀] at hlen
      exact ⟨e₀, ⟨he₀_E, hlen⟩, rfl⟩
    · rintro ⟨e₀, ⟨he₀_E, hlen⟩, rfl⟩
      rw [← hFiltSub_image hφ L₀ e₀] at hlen
      exact ⟨⟨e₀, he₀_E, rfl⟩, hlen⟩

  have hLkEdges_image : ∀ {N₀ N : ℕ} {φ : Fin N₀ → Fin N} (hφ : Function.Injective φ)
      (L₀ : List (Finset (Fin N₀))) (v₀ : Fin N₀),
      (((L₀.map (Finset.image φ)).filter (fun f => decide (φ v₀ ∈ f))).map
        (fun f => f \ {φ v₀})) =
        ((L₀.filter (fun f₀ => decide (v₀ ∈ f₀))).map
          (fun f₀ => f₀ \ {v₀})).map (Finset.image φ) := by
    intro N₀ N φ hφ L₀ v₀
    have hFilt : (L₀.map (Finset.image φ)).filter (fun f => decide (φ v₀ ∈ f)) =
        (L₀.filter (fun f₀ => decide (v₀ ∈ f₀))).map (Finset.image φ) := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun f₀ _ => ?_
      simp [hφ.eq_iff]
    rw [hFilt, List.map_map, List.map_map]
    congr 1
    funext f₀
    exact hImage_sdiff_singleton hφ f₀ v₀

  have hFiltMem_image : ∀ {N₀ N : ℕ} {φ : Fin N₀ → Fin N} (hφ : Function.Injective φ)
      (C₀ : List (Finset (Fin N₀))) (u₀ : Fin N₀),
      ((C₀.map (Finset.image φ)).filter (fun s => decide (φ u₀ ∈ s))).length =
        (C₀.filter (fun s₀ => decide (u₀ ∈ s₀))).length := by
    intro N₀ N φ hφ C₀ u₀
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun s₀ _ => ?_
    simp [hφ.eq_iff]

  have hPush_walk : ∀ {N₀ N : ℕ} (φ : Fin N₀ → Fin N) (C₀ : List (Finset (Fin N₀)))
      {x₀ y₀ : Fin N₀},
      Relation.ReflTransGen (fun a b => ∃ c₀ ∈ C₀, a ∈ c₀ ∧ b ∈ c₀) x₀ y₀ →
      Relation.ReflTransGen (fun a b => ∃ c ∈ C₀.map (Finset.image φ), a ∈ c ∧ b ∈ c)
        (φ x₀) (φ y₀) := by
    intro N₀ N φ C₀ x₀ y₀ hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨c₀, hc₀, ha, hb⟩
      exact Relation.ReflTransGen.tail ih
        ⟨c₀.image φ, List.mem_map_of_mem hc₀,
          Finset.mem_image_of_mem φ ha, Finset.mem_image_of_mem φ hb⟩

  have hPush_finsetWalk : ∀ {N₀ N : ℕ} (φ : Fin N₀ → Fin N)
      (B₀ : Finset (Finset (Fin N₀))) (B : Finset (Finset (Fin N)))
      (hSub : ∀ e₀ ∈ B₀, e₀.image φ ∈ B) {x₀ y₀ : Fin N₀},
      Relation.ReflTransGen (fun a b => ∃ e₀ ∈ B₀, a ∈ e₀ ∧ b ∈ e₀) x₀ y₀ →
      Relation.ReflTransGen (fun a b => ∃ e ∈ B, a ∈ e ∧ b ∈ e) (φ x₀) (φ y₀) := by
    intro N₀ N φ B₀ B hSub x₀ y₀ hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨e₀, he₀, ha, hb⟩
      exact Relation.ReflTransGen.tail ih
        ⟨e₀.image φ, hSub e₀ he₀,
          Finset.mem_image_of_mem φ ha, Finset.mem_image_of_mem φ hb⟩

  have hWalk_mono : ∀ {N : ℕ} {L L' : List (Finset (Fin N))} (hSub : ∀ c ∈ L, c ∈ L')
      {a b : Fin N},
      Relation.ReflTransGen (fun x y => ∃ c ∈ L, x ∈ c ∧ y ∈ c) a b →
      Relation.ReflTransGen (fun x y => ∃ c ∈ L', x ∈ c ∧ y ∈ c) a b := by
    intro N L L' hSub a b hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨c, hc, ha, hb⟩
      exact Relation.ReflTransGen.tail ih ⟨c, hSub c hc, ha, hb⟩

  have hConn_congr : ∀ {N : ℕ} {V₁ V₂ : Finset (Fin N)} {C₁ C₂ : List (Finset (Fin N))},
      (∀ x, x ∈ V₁ ↔ x ∈ V₂) →
      (∀ c, c ∈ C₁ ↔ c ∈ C₂) →
      IsSimpleGraphConn V₁ C₁ →
      IsSimpleGraphConn V₂ C₂ := by
    rintro N V₁ V₂ C₁ C₂ hV hC ⟨⟨x₀, hx₀⟩, hWalk⟩
    refine ⟨⟨x₀, (hV x₀).mp hx₀⟩, fun u hu v hv => ?_⟩
    exact hWalk_mono (fun c hc => (hC c).mp hc) (hWalk u ((hV u).mpr hu) v ((hV v).mpr hv))

  have hConn_image : ∀ {N₀ N : ℕ} (φ : Fin N₀ → Fin N)
      (V₀ : Finset (Fin N₀)) (C₀ : List (Finset (Fin N₀))),
      IsSimpleGraphConn V₀ C₀ →
      IsSimpleGraphConn (V₀.image φ) (C₀.map (Finset.image φ)) := by
    rintro N₀ N φ V₀ C₀ ⟨hNe, hWalk⟩
    refine ⟨hNe.image φ, ?_⟩
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
    exact hPush_walk φ C₀ (hWalk u₀ hu₀ v₀ hv₀)

  have hDisk_image : ∀ {N₀ N : ℕ} (φ : Fin N₀ → Fin N) (D₀ : List (Finset (Fin N₀))),
      Function.Injective φ →
      IsCombDisk2 N₀ D₀ →
      IsCombDisk2 N (D₀.map (Finset.image φ)) := by
    intro N₀ N φ D₀ hφ hDisk
    rcases hDisk with ⟨hNe, hNodup, hCard3, hEdgeMult, hLinks, hConn, hBdryNe, hBdryConn, hEuler⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hNil
      exact hNe (List.map_eq_nil_iff.mp hNil)
    · exact hNodup.map (Finset.image_injective hφ)
    · intro f hf
      rcases List.mem_map.mp hf with ⟨f₀, hf₀, rfl⟩
      rw [Finset.card_image_of_injective f₀ hφ]
      exact hCard3 f₀ hf₀
    · intro e he
      rw [hSurf2Edges_image hφ D₀] at he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      rw [hFiltSub_image hφ D₀ e₀]
      exact hEdgeMult e₀ he₀
    · intro v hv
      dsimp only
      rw [hSurf2Verts_image φ D₀] at hv
      rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
      obtain ⟨hLkConn₀, hLkBdry₀, hLkInt₀⟩ := hLinks v₀ hv₀
      have hLkE_eq := hLkEdges_image hφ D₀ v₀
      have hLkV_mem : ∀ u : Fin N,
          (∃ s ∈ ((D₀.map (Finset.image φ)).filter (fun f => decide (φ v₀ ∈ f))).map
            (fun f => f \ {φ v₀}), u ∈ s) ↔
          ∃ u₀ : Fin N₀,
            (∃ s₀ ∈ (D₀.filter (fun f₀ => decide (v₀ ∈ f₀))).map (fun f₀ => f₀ \ {v₀}),
              u₀ ∈ s₀) ∧ φ u₀ = u := by
        intro u
        rw [hLkE_eq]
        simp only [List.mem_map]
        constructor
        · rintro ⟨_, ⟨s₀, hs₀, rfl⟩, hu⟩
          rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
          exact ⟨u₀, ⟨s₀, hs₀, hu₀⟩, rfl⟩
        · rintro ⟨u₀, ⟨s₀, hs₀, hu₀⟩, rfl⟩
          exact ⟨s₀.image φ, ⟨s₀, hs₀, rfl⟩, Finset.mem_image_of_mem φ hu₀⟩
      have hBdryVert_iff : (∃ e ∈ surf2BdryEdges N (D₀.map (Finset.image φ)), φ v₀ ∈ e) ↔
          (∃ e₀ ∈ surf2BdryEdges N₀ D₀, v₀ ∈ e₀) := by
        rw [hSurf2BdryEdges_image hφ D₀]
        constructor
        · rintro ⟨_, hm, hmem⟩
          rcases Finset.mem_image.mp hm with ⟨e₀, he₀, rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨x₀, hx₀, hEq⟩
          exact ⟨e₀, he₀, hφ hEq ▸ hx₀⟩
        · rintro ⟨e₀, he₀, hv₀_e₀⟩
          exact ⟨e₀.image φ, Finset.mem_image_of_mem _ he₀, Finset.mem_image_of_mem φ hv₀_e₀⟩
      refine ⟨?_, ?_, ?_⟩
      · refine hConn_congr
          (fun u => by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hLkV_mem u).symm)
          (fun c => by rw [hLkE_eq])
          (hConn_image φ _ _ hLkConn₀)
      · intro hBdryV
        obtain ⟨hDeg1Card₀, hDeg12₀⟩ := hLkBdry₀ (hBdryVert_iff.mp hBdryV)
        refine ⟨?_, ?_⟩
        · have hCardEq : ∀ {A : Finset (Fin N)} {A₀ : Finset (Fin N₀)},
              (∀ u, u ∈ A ↔ u ∈ A₀.image φ) → A.card = A₀.card := by
            intro A A₀ hiff
            rw [Finset.ext hiff, Finset.card_image_of_injective A₀ hφ]
          refine (hCardEq fun u => ?_).trans hDeg1Card₀
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hu_ex, hdeg⟩
            rcases (hLkV_mem u).mp hu_ex with ⟨u₀, hu₀_ex, rfl⟩
            rw [hLkE_eq, hFiltMem_image hφ _ u₀] at hdeg
            exact ⟨u₀, ⟨hu₀_ex, hdeg⟩, rfl⟩
          · rintro ⟨u₀, ⟨hu₀_ex, hdeg⟩, rfl⟩
            refine ⟨(hLkV_mem (φ u₀)).mpr ⟨u₀, hu₀_ex, rfl⟩, ?_⟩
            rw [hLkE_eq, hFiltMem_image hφ _ u₀]
            exact hdeg
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases (hLkV_mem u).mp hu with ⟨u₀, hu₀_ex, rfl⟩
          rw [hLkE_eq, hFiltMem_image hφ _ u₀]
          exact hDeg12₀ u₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_ex⟩)
      · intro hnBdryV u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases (hLkV_mem u).mp hu with ⟨u₀, hu₀_ex, rfl⟩
        rw [hLkE_eq, hFiltMem_image hφ _ u₀]
        exact hLkInt₀ (fun h => hnBdryV (hBdryVert_iff.mpr h)) u₀
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_ex⟩)
    · rw [hSurf2Verts_image φ D₀]
      exact hConn_image φ (surf2Verts N₀ D₀) D₀ hConn
    · rw [hSurf2BdryEdges_image hφ D₀]
      exact hBdryNe.image _
    · intro u ⟨eu, heu, hu_eu⟩ v ⟨ev, hev, hv_ev⟩
      rw [hSurf2BdryEdges_image hφ D₀] at heu hev
      rcases Finset.mem_image.mp heu with ⟨eu₀, heu₀, rfl⟩
      rcases Finset.mem_image.mp hu_eu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_image.mp hev with ⟨ev₀, hev₀, rfl⟩
      rcases Finset.mem_image.mp hv_ev with ⟨v₀, hv₀, rfl⟩
      exact hPush_finsetWalk φ (surf2BdryEdges N₀ D₀)
        (surf2BdryEdges N (D₀.map (Finset.image φ)))
        (fun e₀ he₀ => by
          rw [hSurf2BdryEdges_image hφ D₀]
          exact Finset.mem_image_of_mem _ he₀)
        (hBdryConn u₀ ⟨eu₀, heu₀, hu₀⟩ v₀ ⟨ev₀, hev₀, hv₀⟩)
    · rw [hSurf2Verts_image φ D₀, Finset.card_image_of_injective _ hφ,
          hSurf2Edges_image hφ D₀, Finset.card_image_of_injective _ (Finset.image_injective hφ),
          List.length_map]
      exact hEuler

  have hClosed_image : ∀ {N₀ N : ℕ} (φ : Fin N₀ → Fin N) (L₀ : List (Finset (Fin N₀))),
      Function.Injective φ →
      IsClosedCombSurf2 N₀ L₀ ∧
        IsSimpleGraphConn (surf2Verts N₀ L₀) L₀ ∧
        ((surf2Verts N₀ L₀).card : ℤ) - ((surf2Edges N₀ L₀).card : ℤ) + (L₀.length : ℤ) = 2 →
      IsClosedCombSurf2 N (L₀.map (Finset.image φ)) ∧
        IsSimpleGraphConn (surf2Verts N (L₀.map (Finset.image φ))) (L₀.map (Finset.image φ)) ∧
        ((surf2Verts N (L₀.map (Finset.image φ))).card : ℤ) -
          ((surf2Edges N (L₀.map (Finset.image φ))).card : ℤ) +
          ((L₀.map (Finset.image φ)).length : ℤ) = 2 := by
    rintro N₀ N φ L₀ hφ ⟨⟨hNe, hNodup, hCard3, hEdge2, hLinks⟩, hConn, hEuler⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro hNil
      exact hNe (List.map_eq_nil_iff.mp hNil)
    · exact hNodup.map (Finset.image_injective hφ)
    · intro f hf
      rcases List.mem_map.mp hf with ⟨f₀, hf₀, rfl⟩
      rw [Finset.card_image_of_injective f₀ hφ]
      exact hCard3 f₀ hf₀
    · intro e he
      rw [hSurf2Edges_image hφ L₀] at he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      rw [hFiltSub_image hφ L₀ e₀]
      exact hEdge2 e₀ he₀
    · intro v hv
      dsimp only
      rw [hSurf2Verts_image φ L₀] at hv
      rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
      obtain ⟨hLkConn₀, hLkDeg2₀⟩ := hLinks v₀ hv₀
      have hLkE_eq := hLkEdges_image hφ L₀ v₀
      have hLkV_mem : ∀ u : Fin N,
          (∃ s ∈ ((L₀.map (Finset.image φ)).filter (fun f => decide (φ v₀ ∈ f))).map
            (fun f => f \ {φ v₀}), u ∈ s) ↔
          ∃ u₀ : Fin N₀,
            (∃ s₀ ∈ (L₀.filter (fun f₀ => decide (v₀ ∈ f₀))).map (fun f₀ => f₀ \ {v₀}),
              u₀ ∈ s₀) ∧ φ u₀ = u := by
        intro u
        rw [hLkE_eq]
        simp only [List.mem_map]
        constructor
        · rintro ⟨_, ⟨s₀, hs₀, rfl⟩, hu⟩
          rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
          exact ⟨u₀, ⟨s₀, hs₀, hu₀⟩, rfl⟩
        · rintro ⟨u₀, ⟨s₀, hs₀, hu₀⟩, rfl⟩
          exact ⟨s₀.image φ, ⟨s₀, hs₀, rfl⟩, Finset.mem_image_of_mem φ hu₀⟩
      refine ⟨?_, ?_⟩
      · refine hConn_congr
          (fun u => by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hLkV_mem u).symm)
          (fun c => by rw [hLkE_eq])
          (hConn_image φ _ _ hLkConn₀)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases (hLkV_mem u).mp hu with ⟨u₀, hu₀_ex, rfl⟩
        rw [hLkE_eq, hFiltMem_image hφ _ u₀]
        exact hLkDeg2₀ u₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_ex⟩)
    · rw [hSurf2Verts_image φ L₀]
      exact hConn_image φ (surf2Verts N₀ L₀) L₀ hConn
    · rw [hSurf2Verts_image φ L₀, Finset.card_image_of_injective _ hφ,
          hSurf2Edges_image hφ L₀, Finset.card_image_of_injective _ (Finset.image_injective hφ),
          List.length_map]
      exact hEuler

  
  have hSurf2Verts_perm : ∀ {N : ℕ} {L₁ L₂ : List (Finset (Fin N))},
      List.Perm L₁ L₂ → surf2Verts N L₁ = surf2Verts N L₂ := by
    intro N L₁ L₂ hP
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨f, hf, hv⟩ => ⟨f, hP.mem_iff.mp hf, hv⟩,
           fun ⟨f, hf, hv⟩ => ⟨f, hP.mem_iff.mpr hf, hv⟩⟩

  have hSurf2Edges_perm : ∀ {N : ℕ} {L₁ L₂ : List (Finset (Fin N))},
      List.Perm L₁ L₂ → surf2Edges N L₁ = surf2Edges N L₂ := by
    intro N L₁ L₂ hP
    ext e
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hc, f, hf, hs⟩ => ⟨hc, f, hP.mem_iff.mp hf, hs⟩,
           fun ⟨hc, f, hf, hs⟩ => ⟨hc, f, hP.mem_iff.mpr hf, hs⟩⟩

  have hSurf2BdryEdges_perm : ∀ {N : ℕ} {L₁ L₂ : List (Finset (Fin N))},
      List.Perm L₁ L₂ → surf2BdryEdges N L₁ = surf2BdryEdges N L₂ := by
    intro N L₁ L₂ hP
    ext e
    simp only [surf2BdryEdges, Finset.mem_filter, hSurf2Edges_perm hP,
      (hP.filter (fun f => decide (e ⊆ f))).length_eq]

  have hDisk_perm : ∀ {N : ℕ} {L₁ L₂ : List (Finset (Fin N))},
      List.Perm L₁ L₂ → IsCombDisk2 N L₁ → IsCombDisk2 N L₂ := by
    rintro N L₁ L₂ hP ⟨hNe, hNodup, hCard3, hEdgeMult, hLinks, hConn, hBdryNe, hBdryConn, hEuler⟩
    refine ⟨?_, hP.nodup_iff.mp hNodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hNil
      subst hNil
      exact hNe hP.eq_nil
    · intro f hf
      exact hCard3 f (hP.mem_iff.mpr hf)
    · intro e he
      rw [← hSurf2Edges_perm hP] at he
      rw [← (hP.filter (fun f => decide (e ⊆ f))).length_eq]
      exact hEdgeMult e he
    · intro v hv
      dsimp only
      rw [← hSurf2Verts_perm hP] at hv
      obtain ⟨hLkConn, hLkBdry, hLkInt⟩ := hLinks v hv
      have hLkP : List.Perm
          ((L₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}))
          ((L₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})) :=
        (hP.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      refine ⟨hConn_congr
        (fun u => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hLkP.mem_iff.mp hs, hu⟩,
                 fun ⟨s, hs, hu⟩ => ⟨s, hLkP.mem_iff.mpr hs, hu⟩⟩)
        (fun c => hLkP.mem_iff) hLkConn, ?_, ?_⟩
      · intro hBdryV
        rw [← hSurf2BdryEdges_perm hP] at hBdryV
        obtain ⟨hDeg1Card, hDeg12⟩ := hLkBdry hBdryV
        refine ⟨?_, ?_⟩
        · refine Eq.trans (congrArg Finset.card (Finset.ext fun u => ?_)) hDeg1Card
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            (hLkP.filter (fun s => decide (u ∈ s))).length_eq]
          exact ⟨fun ⟨⟨s, hs, hu⟩, hd⟩ => ⟨⟨s, hLkP.mem_iff.mpr hs, hu⟩, hd⟩,
                 fun ⟨⟨s, hs, hu⟩, hd⟩ => ⟨⟨s, hLkP.mem_iff.mp hs, hu⟩, hd⟩⟩
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with ⟨s, hs, hu_s⟩
          rw [← (hLkP.filter (fun s => decide (u ∈ s))).length_eq]
          exact hDeg12 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hLkP.mem_iff.mpr hs, hu_s⟩)
      · intro hnBdryV u hu
        rw [← hSurf2BdryEdges_perm hP] at hnBdryV
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨s, hs, hu_s⟩
        rw [← (hLkP.filter (fun s => decide (u ∈ s))).length_eq]
        exact hLkInt hnBdryV u
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hLkP.mem_iff.mpr hs, hu_s⟩)
    · exact hConn_congr (fun x => by rw [hSurf2Verts_perm hP]) (fun c => hP.mem_iff) hConn
    · rwa [← hSurf2BdryEdges_perm hP]
    · simpa only [← hSurf2BdryEdges_perm hP] using hBdryConn
    · rw [← hSurf2Verts_perm hP, ← hSurf2Edges_perm hP, ← hP.length_eq]
      exact hEuler

  have hClosed_perm : ∀ {N : ℕ} {L₁ L₂ : List (Finset (Fin N))},
      List.Perm L₁ L₂ →
      IsClosedCombSurf2 N L₁ ∧
        IsSimpleGraphConn (surf2Verts N L₁) L₁ ∧
        ((surf2Verts N L₁).card : ℤ) - ((surf2Edges N L₁).card : ℤ) + (L₁.length : ℤ) = 2 →
      IsClosedCombSurf2 N L₂ ∧
        IsSimpleGraphConn (surf2Verts N L₂) L₂ ∧
        ((surf2Verts N L₂).card : ℤ) - ((surf2Edges N L₂).card : ℤ) + (L₂.length : ℤ) = 2 := by
    rintro N L₁ L₂ hP ⟨⟨hNe, hNodup, hCard3, hEdge2, hLinks⟩, hConn, hEuler⟩
    refine ⟨⟨?_, hP.nodup_iff.mp hNodup, ?_, ?_, ?_⟩,
      hConn_congr (fun x => by rw [hSurf2Verts_perm hP]) (fun c => hP.mem_iff) hConn, ?_⟩
    · intro hNil
      subst hNil
      exact hNe hP.eq_nil
    · intro f hf
      exact hCard3 f (hP.mem_iff.mpr hf)
    · intro e he
      rw [← hSurf2Edges_perm hP] at he
      rw [← (hP.filter (fun f => decide (e ⊆ f))).length_eq]
      exact hEdge2 e he
    · intro v hv
      dsimp only
      rw [← hSurf2Verts_perm hP] at hv
      obtain ⟨hLkConn, hLkDeg2⟩ := hLinks v hv
      have hLkP : List.Perm
          ((L₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}))
          ((L₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})) :=
        (hP.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      refine ⟨hConn_congr
        (fun u => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hLkP.mem_iff.mp hs, hu⟩,
                 fun ⟨s, hs, hu⟩ => ⟨s, hLkP.mem_iff.mpr hs, hu⟩⟩)
        (fun c => hLkP.mem_iff) hLkConn, ?_⟩
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨s, hs, hu_s⟩
      rw [← (hLkP.filter (fun s => decide (u ∈ s))).length_eq]
      exact hLkDeg2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hLkP.mem_iff.mpr hs, hu_s⟩)
    · rw [← hSurf2Verts_perm hP, ← hSurf2Edges_perm hP, ← hP.length_eq]
      exact hEuler

  
  
  
  have hLkEdgeMult_eq_tetMult : ∀ (M : ZHCombMan3) (v : Fin M.n) (e : Finset (Fin M.n)),
      v ∉ e →
      (((M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v})).filter (fun f => decide (e ⊆ f))).length =
        (M.tets.filter (fun t => decide (insert v e ⊆ zhTetFinset t))).length := by
    intro M v e hv_not_e
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    refine List.filter_congr fun t _ => Bool.eq_iff_iff.mpr ?_
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨he_sub, hv_mem⟩ x hx
      rcases Finset.mem_insert.mp hx with rfl | hxe
      · exact hv_mem
      · exact (Finset.mem_sdiff.mp (he_sub hxe)).1
    · intro hins
      refine ⟨fun x hxe => Finset.mem_sdiff.mpr ⟨hins (Finset.mem_insert_of_mem hxe), ?_⟩,
        hins (Finset.mem_insert_self v e)⟩
      rw [Finset.mem_singleton]
      rintro rfl
      exact hv_not_e hxe

  have hBdryEdge_iff_man3 : ∀ (M : ZHCombMan3) (v : Fin M.n) (e : Finset (Fin M.n)),
      e ∈ surf2BdryEdges M.n
        ((M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})) ↔
        (e.card = 2 ∧ v ∉ e ∧ M.isBdryFace (insert v e)) := by
    intro M v e
    let lkTris := (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v})
    constructor
    · intro he
      simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨⟨he_card, f, hf_lk, he_sub⟩, hlen1⟩
      have hv_not_e : v ∉ e := by
        intro hv_e
        rcases List.mem_map.mp hf_lk with ⟨t, _, rfl⟩
        exact (Finset.mem_sdiff.mp (he_sub hv_e)).2 (Finset.mem_singleton_self v)
      refine ⟨he_card, hv_not_e, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hv_not_e, he_card]
      · rwa [← hLkEdgeMult_eq_tetMult M v e hv_not_e]
    · rintro ⟨he_card, hv_not_e, _, hlen1_M⟩
      have hlen1_lk : (lkTris.filter (fun f => decide (e ⊆ f))).length = 1 := by
        dsimp only [lkTris]
        rwa [hLkEdgeMult_eq_tetMult M v e hv_not_e]
      have hex_f : ∃ f ∈ lkTris, e ⊆ f := by
        cases hF : lkTris.filter (fun f => decide (e ⊆ f)) with
        | nil => rw [hF] at hlen1_lk; contradiction
        | cons f tl =>
          have hm : f ∈ lkTris.filter (fun f => decide (e ⊆ f)) := by
            rw [hF]; exact List.mem_cons_self
          rcases List.mem_filter.mp hm with ⟨hf_lk, hdec⟩
          exact ⟨f, hf_lk, of_decide_eq_true hdec⟩
      simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨he_card, hex_f⟩, hlen1_lk⟩

  
  
  
  have hConn_union : ∀ {N : ℕ} (VA VB : Finset (Fin N)) (LA LB : List (Finset (Fin N))),
      IsSimpleGraphConn VA LA →
      IsSimpleGraphConn VB LB →
      (VA ∩ VB).Nonempty →
      IsSimpleGraphConn (VA ∪ VB) (LA ++ LB) := by
    rintro N VA VB LA LB ⟨hNeA, hWalkA⟩ ⟨_, hWalkB⟩ ⟨q, hq⟩
    rcases Finset.mem_inter.mp hq with ⟨hqA, hqB⟩
    refine ⟨hNeA.mono Finset.subset_union_left, ?_⟩
    have hToQ : ∀ u ∈ VA ∪ VB,
        Relation.ReflTransGen (fun x y => ∃ c ∈ LA ++ LB, x ∈ c ∧ y ∈ c) u q := by
      intro u hu
      rcases Finset.mem_union.mp hu with huA | huB
      · exact hWalk_mono (fun c hc => List.mem_append_left LB hc) (hWalkA u huA q hqA)
      · exact hWalk_mono (fun c hc => List.mem_append_right LA hc) (hWalkB u huB q hqB)
    have hFromQ : ∀ v ∈ VA ∪ VB,
        Relation.ReflTransGen (fun x y => ∃ c ∈ LA ++ LB, x ∈ c ∧ y ∈ c) q v := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvA | hvB
      · exact hWalk_mono (fun c hc => List.mem_append_left LB hc) (hWalkA q hqA v hvA)
      · exact hWalk_mono (fun c hc => List.mem_append_right LA hc) (hWalkB q hqB v hvB)
    intro u hu v hv
    exact Relation.ReflTransGen.trans (hToQ u hu) (hFromQ v hv)

  have hLkDeg_eq_edgeMult : ∀ {N : ℕ} (L : List (Finset (Fin N))) (x u : Fin N),
      u ≠ x →
      (((L.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})).filter
        (fun s => decide (u ∈ s))).length =
        (L.filter (fun f => decide (({x, u} : Finset (Fin N)) ⊆ f))).length := by
    intro N L x u hux
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    refine List.filter_congr fun f _ => Bool.eq_iff_iff.mpr ?_
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hu_sdiff, hx_f⟩ z hz
      rcases Finset.mem_insert.mp hz with rfl | hzu
      · exact hx_f
      · rw [Finset.mem_singleton.mp hzu]
        exact (Finset.mem_sdiff.mp hu_sdiff).1
    · intro hsub
      exact ⟨Finset.mem_sdiff.mpr ⟨hsub (by simp), Finset.notMem_singleton.mpr hux⟩,
        hsub (by simp)⟩

  
  
  
  refine ⟨fun φ D₀ hφ hD₀ => hDisk_image φ D₀ hφ hD₀, ?_⟩
  intro M _hM_ne hM_nodup hM_card4 hM_cov hM_mult
  refine ⟨?_, ?_⟩

  
  
  
  · intro M₀ z₀ φ hFC1₀ hφ hPerm_star hBdry_fwd hBdry_pull lkTris
    let lkTris₀ := (M₀.tets.filter (fun t₀ => decide (z₀ ∈ zhTetFinset t₀))).map
      (fun t₀ => zhTetFinset t₀ \ {z₀})
    have hTetFinset_map : ∀ t₀ : Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n,
        zhTetFinset (pbtcMapTet φ t₀) = (zhTetFinset t₀).image φ := by
      intro t₀
      ext y
      simp [zhTetFinset, pbtcMapTet]
    have hPerm_lk : List.Perm lkTris (lkTris₀.map (Finset.image φ)) := by
      have h1 := hPerm_star.map (fun t => zhTetFinset t \ {φ z₀})
      have hEq : (((M₀.tets.filter (fun t₀ => decide (z₀ ∈ zhTetFinset t₀))).map
          (pbtcMapTet φ)).map (fun t => zhTetFinset t \ {φ z₀})) =
          lkTris₀.map (Finset.image φ) := by
        dsimp only [lkTris₀]
        rw [List.map_map, List.map_map]
        congr 1
        funext t₀
        simp only [Function.comp_apply, hTetFinset_map t₀]
        exact hImage_sdiff_singleton hφ (zhTetFinset t₀) z₀
      rwa [hEq] at h1
    refine ⟨?_, ?_⟩
    
    · intro hNoBdry_M
      have hz₀_int : ∀ f₀ : Finset (Fin M₀.n), M₀.isBdryFace f₀ → z₀ ∉ f₀ := by
        intro f₀ hf₀ hz₀_f₀
        exact hNoBdry_M (f₀.image φ) (hBdry_fwd f₀ hf₀ hz₀_f₀)
          (Finset.mem_image_of_mem φ hz₀_f₀)
      have hSrc := (hFC1₀.2.2.2.2.2.2 z₀).1 hz₀_int
      exact hClosed_perm hPerm_lk.symm (hClosed_image φ lkTris₀ hφ hSrc)
    
    · intro hEx
      obtain ⟨f_ex, hf_ex, hφz_ex⟩ := hEx
      obtain ⟨f₀_ex, hf₀_ex, hf_ex_eq⟩ := hBdry_pull ⟨f_ex, hf_ex, hφz_ex⟩ f_ex hf_ex
      have hz₀_f₀_ex : z₀ ∈ f₀_ex := by
        rw [hf_ex_eq] at hφz_ex
        rcases Finset.mem_image.mp hφz_ex with ⟨x₀, hx₀, hEq⟩
        exact hφ hEq ▸ hx₀
      obtain ⟨hDisk₀, _, hStarBdry₀⟩ :=
        (hFC1₀.2.2.2.2.2.2 z₀).2 ⟨f₀_ex, hf₀_ex, hz₀_f₀_ex⟩
      refine ⟨hDisk_perm hPerm_lk.symm (hDisk_image φ lkTris₀ hφ hDisk₀),
        fun e => hBdryEdge_iff_man3 M (φ z₀) e, ?_⟩
      
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨t, ht_M, hφz_t, hw_t⟩, ⟨f_M, hf_M, hw_fM⟩⟩
        have ht_filt : t ∈ M.tets.filter (fun t' => decide (φ z₀ ∈ zhTetFinset t')) :=
          List.mem_filter.mpr ⟨ht_M, decide_eq_true hφz_t⟩
        have ht_map := hPerm_star.mem_iff.mp ht_filt
        rcases List.mem_map.mp ht_map with ⟨t₀, ht₀_filt, rfl⟩
        rcases List.mem_filter.mp ht₀_filt with ⟨ht₀_M₀, hz₀_t₀_dec⟩
        have hz₀_t₀ : z₀ ∈ zhTetFinset t₀ := of_decide_eq_true hz₀_t₀_dec
        rw [hTetFinset_map t₀] at hw_t
        obtain ⟨f₂, hf₂_bdry, rfl⟩ := hBdry_pull ⟨f_ex, hf_ex, hφz_ex⟩ f_M hf_M
        let w₀ : Fin M₀.n → ℝ := fun i => w (φ i)
        have hPullSimp : ∀ (s₀ : Finset (Fin M₀.n)),
            w ∈ zhSimplexCarrier M.n (s₀.image φ) →
            w₀ ∈ zhSimplexCarrier M₀.n s₀ := by
          intro s₀ ⟨hw_nn, hw_sum, hw_supp⟩
          refine ⟨fun i => hw_nn (φ i), ?_, fun i hi => ?_⟩
          · dsimp only [w₀]
            rw [← Finset.sum_image (f := w) (s := Finset.univ) (g := φ)
              (fun x _ y _ h => hφ h)]
            rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
            · exact hw_sum
            · intro j _ hj_not_img
              refine hw_supp j fun hj_s₀ => hj_not_img ?_
              rcases Finset.mem_image.mp hj_s₀ with ⟨i₀, _, rfl⟩
              exact Finset.mem_image_of_mem φ (Finset.mem_univ i₀)
          · dsimp only [w₀]
            refine hw_supp (φ i) fun hmem => hi ?_
            rcases Finset.mem_image.mp hmem with ⟨i', hi', hEq⟩
            exact hφ hEq ▸ hi'
        have hw₀_mem : w₀ ∈ M₀.closedStar z₀ ∩ M₀.bdryCarrier :=
          ⟨⟨t₀, ht₀_M₀, hz₀_t₀, hPullSimp (zhTetFinset t₀) hw_t⟩,
           ⟨f₂, hf₂_bdry, hPullSimp f₂ hw_fM⟩⟩
        rw [hStarBdry₀] at hw₀_mem
        obtain ⟨f₁, hf₁_bdry, hz₀_f₁, hw₀_f₁⟩ := hw₀_mem
        refine ⟨f₁.image φ, hBdry_fwd f₁ hf₁_bdry hz₀_f₁,
          Finset.mem_image_of_mem φ hz₀_f₁, hw_t.1, hw_t.2.1, ?_⟩
        intro j hj_not_f₁
        by_cases hj_rng : ∃ i : Fin M₀.n, φ i = j
        · rcases hj_rng with ⟨i, rfl⟩
          exact hw₀_f₁.2.2 i fun hi_f₁ => hj_not_f₁ (Finset.mem_image_of_mem φ hi_f₁)
        · refine hw_t.2.2 j fun hj_t₀ => hj_rng ?_
          rcases Finset.mem_image.mp hj_t₀ with ⟨i, _, rfl⟩
          exact ⟨i, rfl⟩
      · rintro ⟨f, hf_bdry, hφz_f, hw_f⟩
        have hex_t : ∃ t ∈ M.tets, f ⊆ zhTetFinset t := by
          have hlen1 := hf_bdry.2
          cases hF : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
          | nil => rw [hF] at hlen1; contradiction
          | cons t _ =>
            have hm : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
              rw [hF]; exact List.mem_cons_self
            rcases List.mem_filter.mp hm with ⟨ht_M, hdec⟩
            exact ⟨t, ht_M, of_decide_eq_true hdec⟩
        obtain ⟨t, ht_M, hf_sub_t⟩ := hex_t
        exact ⟨⟨t, ht_M, hf_sub_t hφz_f, hw_f.1, hw_f.2.1,
          fun j hj => hw_f.2.2 j (fun hjf => hj (hf_sub_t hjf))⟩,
          ⟨f, hf_bdry, hw_f⟩⟩

  
  
  
  · intro v D₁ D₂ hv_int lkTris hPerm hDisk₁ hVertInter_sub hHalf₂
    let T_v := M.tets.filter (fun t => decide (v ∈ zhTetFinset t))
    let V := surf2Verts M.n lkTris
    let E := surf2Edges M.n lkTris
    let V₁ := surf2Verts M.n D₁
    let V₂ := surf2Verts M.n D₂
    let E₁ := surf2Edges M.n D₁
    let E₂ := surf2Edges M.n D₂
    let B₁ := surf2BdryEdges M.n D₁
    let VB₁ := Finset.univ.filter (fun x : Fin M.n => ∃ e ∈ B₁, x ∈ e)

    
    have hLk_ne : lkTris ≠ [] := by
      obtain ⟨t₀, ht₀, hv_t₀⟩ := hM_cov v
      intro hNil
      have hm : zhTetFinset t₀ \ {v} ∈ lkTris :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨ht₀, decide_eq_true hv_t₀⟩)
      rw [hNil] at hm
      exact List.not_mem_nil hm

    have hLk_nodup : lkTris.Nodup := by
      have hTv_nodup : (T_v.map zhTetFinset).Nodup :=
        hM_nodup.sublist (List.Sublist.map zhTetFinset List.filter_sublist)
      have hMapEq : lkTris = (T_v.map zhTetFinset).map (fun S => S \ {v}) := by
        dsimp only [lkTris, T_v]
        rw [List.map_map]
        rfl
      rw [hMapEq]
      refine (List.nodup_map_iff_inj_on hTv_nodup).mpr ?_
      intro S₁ hS₁ S₂ hS₂ hEq
      rcases List.mem_map.mp hS₁ with ⟨t₁, ht₁_Tv, rfl⟩
      rcases List.mem_map.mp hS₂ with ⟨t₂, ht₂_Tv, rfl⟩
      have hv₁ : v ∈ zhTetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁_Tv).2
      have hv₂ : v ∈ zhTetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂_Tv).2
      have hIns : ∀ (S : Finset (Fin M.n)), v ∈ S → insert v (S \ {v}) = S := by
        intro S hvS
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun hxv => hxv ▸ hvS) And.left,
               fun hxS => if hxv : x = v then Or.inl hxv else Or.inr ⟨hxS, hxv⟩⟩
      rw [← hIns (zhTetFinset t₁) hv₁, ← hIns (zhTetFinset t₂) hv₂, hEq]

    have hLk_card3 : ∀ f ∈ lkTris, f.card = 3 := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨t, ht_Tv, rfl⟩
      rcases List.mem_filter.mp ht_Tv with ⟨ht_M, hv_dec⟩
      rw [Finset.sdiff_singleton_eq_erase,
          Finset.card_erase_of_mem (of_decide_eq_true hv_dec),
          hM_card4 t ht_M]

    have hLk_edgeMult2 : ∀ e ∈ E, (lkTris.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      simp only [E, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨he_card, f₀, hf₀_lk, he_f₀⟩
      rcases List.mem_map.mp hf₀_lk with ⟨t₀, ht₀_Tv, rfl⟩
      rcases List.mem_filter.mp ht₀_Tv with ⟨ht₀_M, hv_t₀_dec⟩
      have hv_t₀ : v ∈ zhTetFinset t₀ := of_decide_eq_true hv_t₀_dec
      have hv_not_e : v ∉ e := fun hve =>
        (Finset.mem_sdiff.mp (he_f₀ hve)).2 (Finset.mem_singleton_self v)
      have hins_card3 : (insert v e).card = 3 := by
        rw [Finset.card_insert_of_notMem hv_not_e, he_card]
      have hins_sub : insert v e ⊆ zhTetFinset t₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxe
        · exact hv_t₀
        · exact (Finset.mem_sdiff.mp (he_f₀ hxe)).1
      dsimp only [lkTris]
      rw [hLkEdgeMult_eq_tetMult M v e hv_not_e]
      rcases hM_mult (insert v e) hins_card3 ⟨t₀, ht₀_M, hins_sub⟩ with h1 | h2
      · exfalso
        exact hv_int (insert v e) ⟨hins_card3, h1⟩ (Finset.mem_insert_self v e)
      · exact h2

    have hLk_deg2 : ∀ w ∈ V,
        let lkE := (lkTris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
        let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
        ∀ u ∈ lkV, (lkE.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro w _ lkE lkV u hu
      simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨s, hs_lkE, hu_s⟩
      rcases List.mem_map.mp hs_lkE with ⟨f₀, hf₀_filt, rfl⟩
      rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_lk, hw_f₀_dec⟩
      have hw_f₀ : w ∈ f₀ := of_decide_eq_true hw_f₀_dec
      rcases Finset.mem_sdiff.mp hu_s with ⟨hu_f₀, hu_ne_w_s⟩
      have hu_ne_w : u ≠ w := Finset.notMem_singleton.mp hu_ne_w_s
      have hwu_E : ({w, u} : Finset (Fin M.n)) ∈ E := by
        simp only [E, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.card_pair hu_ne_w.symm, f₀, hf₀_lk, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzu
        · exact hw_f₀
        · rw [Finset.mem_singleton.mp hzu]; exact hu_f₀
      dsimp only [lkE]
      rw [hLkDeg_eq_edgeMult lkTris w u hu_ne_w]
      exact hLk_edgeMult2 {w, u} hwu_E

    
    have hV_union : V = V₁ ∪ V₂ := by
      rw [show V = surf2Verts M.n (D₁ ++ D₂) from hSurf2Verts_perm hPerm]
      ext x
      simp only [V₁, V₂, surf2Verts, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, List.mem_append]
      exact ⟨fun ⟨f, hf, hx⟩ => hf.elim (fun h1 => Or.inl ⟨f, h1, hx⟩) (fun h2 => Or.inr ⟨f, h2, hx⟩),
             fun h => h.elim (fun ⟨f, h1, hx⟩ => ⟨f, Or.inl h1, hx⟩)
               (fun ⟨f, h2, hx⟩ => ⟨f, Or.inr h2, hx⟩)⟩

    have hE_union : E = E₁ ∪ E₂ := by
      rw [show E = surf2Edges M.n (D₁ ++ D₂) from hSurf2Edges_perm hPerm]
      ext e
      simp only [E₁, E₂, surf2Edges, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, List.mem_append]
      constructor
      · rintro ⟨hc, f, hf1 | hf2, hs⟩
        · exact Or.inl ⟨hc, f, hf1, hs⟩
        · exact Or.inr ⟨hc, f, hf2, hs⟩
      · rintro (⟨hc, f, hf1, hs⟩ | ⟨hc, f, hf2, hs⟩)
        · exact ⟨hc, f, Or.inl hf1, hs⟩
        · exact ⟨hc, f, Or.inr hf2, hs⟩

    have hEdgeSum2 : ∀ e ∈ E,
        (D₁.filter (fun f => decide (e ⊆ f))).length +
          (D₂.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      have h2 := hLk_edgeMult2 e he
      rw [(hPerm.filter (fun f => decide (e ⊆ f))).length_eq,
          List.filter_append, List.length_append] at h2
      exact h2

    have hE_inter : E₁ ∩ E₂ = B₁ := by
      ext e
      simp only [Finset.mem_inter, B₁, surf2BdryEdges, Finset.mem_filter]
      constructor
      · rintro ⟨he₁, he₂⟩
        have he_E : e ∈ E := by rw [hE_union]; exact Finset.mem_union_left _ he₁
        have hsum := hEdgeSum2 e he_E
        have hpos₁ : 1 ≤ (D₁.filter (fun f => decide (e ⊆ f))).length := by
          rcases (Finset.mem_filter.mp he₁).2.2 with ⟨f₁, hf₁, he_f₁⟩
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₁, decide_eq_true he_f₁⟩)
        have hpos₂ : 1 ≤ (D₂.filter (fun f => decide (e ⊆ f))).length := by
          rcases (Finset.mem_filter.mp he₂).2.2 with ⟨f₂, hf₂, he_f₂⟩
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₂, decide_eq_true he_f₂⟩)
        exact ⟨he₁, by omega⟩
      · rintro ⟨he₁, hlen₁⟩
        have he_E : e ∈ E := by rw [hE_union]; exact Finset.mem_union_left _ he₁
        have hsum := hEdgeSum2 e he_E
        have hlen₂ : (D₂.filter (fun f => decide (e ⊆ f))).length = 1 := by omega
        have hex₂ : ∃ f₂ ∈ D₂, e ⊆ f₂ := by
          cases hF : D₂.filter (fun f => decide (e ⊆ f)) with
          | nil => rw [hF] at hlen₂; contradiction
          | cons f₂ _ =>
            have hm : f₂ ∈ D₂.filter (fun f => decide (e ⊆ f)) := by
              rw [hF]; exact List.mem_cons_self
            rcases List.mem_filter.mp hm with ⟨hf₂, hdec⟩
            exact ⟨f₂, hf₂, of_decide_eq_true hdec⟩
        exact ⟨he₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he₁).2.1, hex₂⟩⟩

    have hV_inter : V₁ ∩ V₂ = VB₁ := by
      refine Finset.Subset.antisymm hVertInter_sub ?_
      intro x hx
      simp only [VB₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨e, he_B₁, hx_e⟩
      rw [← hE_inter] at he_B₁
      rcases Finset.mem_inter.mp he_B₁ with ⟨he₁, he₂⟩
      rcases (Finset.mem_filter.mp he₁).2.2 with ⟨f₁, hf₁, he_f₁⟩
      rcases (Finset.mem_filter.mp he₂).2.2 with ⟨f₂, hf₂, he_f₂⟩
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, he_f₁ hx_e⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂, hf₂, he_f₂ hx_e⟩⟩

    
    have hGlobalConn : IsSimpleGraphConn V lkTris := by
      obtain ⟨e₀, he₀_B₁⟩ := hDisk₁.2.2.2.2.2.2.1
      have he₀_card : e₀.card = 2 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_B₁).1).2.1
      obtain ⟨q₀, hq₀_e₀⟩ := Finset.card_pos.mp (by omega : 0 < e₀.card)
      have hq₀_VB₁ : q₀ ∈ VB₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀, he₀_B₁, hq₀_e₀⟩
      rw [← hV_inter] at hq₀_VB₁
      have hConn12 : IsSimpleGraphConn (V₁ ∪ V₂) (D₁ ++ D₂) :=
        hConn_union V₁ V₂ D₁ D₂ hDisk₁.2.2.2.2.2.1 hHalf₂.1 ⟨q₀, hq₀_VB₁⟩
      exact hConn_congr (fun x => by rw [hV_union]) (fun c => hPerm.symm.mem_iff) hConn12

    have hLkConn_all : ∀ w ∈ V,
        let lkE := (lkTris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
        let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
        IsSimpleGraphConn lkV lkE := by
      intro w hw
      dsimp only
      let lkE := (lkTris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkE₁ := (D₁.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkE₂ := (D₂.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      have hLkPerm : List.Perm lkE (lkE₁ ++ lkE₂) := by
        have hp := (hPerm.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
        rw [List.filter_append, List.map_append] at hp
        exact hp
      have hNil_of_notMem : ∀ (C : List (Finset (Fin M.n))),
          w ∉ surf2Verts M.n C →
          (C.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}) = [] := by
        intro C hnw
        have hNil : C.filter (fun f => decide (w ∈ f)) = [] := by
          refine List.filter_eq_nil_iff.mpr fun f hf hdec => hnw ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, of_decide_eq_true hdec⟩
        rw [hNil, List.map_nil]
      by_cases hw₁ : w ∈ V₁
      · by_cases hw₂ : w ∈ V₂
        · have hw_VB₁ : w ∈ VB₁ := by
            rw [← hV_inter]; exact Finset.mem_inter.mpr ⟨hw₁, hw₂⟩
          simp only [VB₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw_VB₁
          obtain ⟨e₀, he₀_B₁, hw_e₀⟩ := hw_VB₁
          have he₀_inter : e₀ ∈ E₁ ∩ E₂ := by rwa [hE_inter]
          rcases Finset.mem_inter.mp he₀_inter with ⟨he₀_E₁, he₀_E₂⟩
          have he₀_card : e₀.card = 2 := (Finset.mem_filter.mp he₀_E₁).2.1
          have hErase_card : (e₀ \ {w}).card = 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hw_e₀, he₀_card]
          obtain ⟨q, hq_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (e₀ \ {w}).card)
          rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hq_e₀, hq_ne_w_s⟩
          have hConn₁ := (hDisk₁.2.2.2.2.1 w hw₁).1
          have hConn₂ := hHalf₂.2.1 w hw₂
          dsimp only at hConn₁ hConn₂
          have hq₁ : q ∈ Finset.univ.filter (fun u => ∃ s ∈ lkE₁, u ∈ s) := by
            rcases (Finset.mem_filter.mp he₀_E₁).2.2 with ⟨f₁, hf₁, he₀_f₁⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁ \ {w}, ?_,
              Finset.mem_sdiff.mpr ⟨he₀_f₁ hq_e₀, hq_ne_w_s⟩⟩
            exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₁, decide_eq_true (he₀_f₁ hw_e₀)⟩)
          have hq₂ : q ∈ Finset.univ.filter (fun u => ∃ s ∈ lkE₂, u ∈ s) := by
            rcases (Finset.mem_filter.mp he₀_E₂).2.2 with ⟨f₂, hf₂, he₀_f₂⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂ \ {w}, ?_,
              Finset.mem_sdiff.mpr ⟨he₀_f₂ hq_e₀, hq_ne_w_s⟩⟩
            exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₂, decide_eq_true (he₀_f₂ hw_e₀)⟩)
          have hConn12 := hConn_union _ _ lkE₁ lkE₂ hConn₁ hConn₂
            ⟨q, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · refine hConn_congr
              (fun u => by
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro (⟨s, hs, hu⟩ | ⟨s, hs, hu⟩)
                  · exact ⟨s, hLkPerm.symm.mem_iff.mp (List.mem_append_left _ hs), hu⟩
                  · exact ⟨s, hLkPerm.symm.mem_iff.mp (List.mem_append_right _ hs), hu⟩
                · rintro ⟨s, hs, hu⟩
                  rcases List.mem_append.mp (hLkPerm.mem_iff.mp hs) with hs1 | hs2
                  · exact Or.inl ⟨s, hs1, hu⟩
                  · exact Or.inr ⟨s, hs2, hu⟩)
              (fun c => hLkPerm.symm.mem_iff) hConn12
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ ⊢; exact hq₁
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₂ ⊢; exact hq₂
        · have hE₂_nil : lkE₂ = [] := hNil_of_notMem D₂ hw₂
          have hP' : List.Perm lkE₁ lkE := by
            simpa only [hE₂_nil, List.append_nil] using hLkPerm.symm
          have hConn₁ := (hDisk₁.2.2.2.2.1 w hw₁).1
          exact hConn_congr
            (fun u => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hP'.mem_iff.mp hs, hu⟩,
                     fun ⟨s, hs, hu⟩ => ⟨s, hP'.mem_iff.mpr hs, hu⟩⟩)
            (fun c => hP'.mem_iff) hConn₁
      · have hw₂ : w ∈ V₂ := by
          have hw_u : w ∈ V₁ ∪ V₂ := by rwa [← hV_union]
          rcases Finset.mem_union.mp hw_u with h1 | h2
          · exact absurd h1 hw₁
          · exact h2
        have hE₁_nil : lkE₁ = [] := hNil_of_notMem D₁ hw₁
        have hP' : List.Perm lkE₂ lkE := by
          simpa only [hE₁_nil, List.nil_append] using hLkPerm.symm
        have hConn₂ := hHalf₂.2.1 w hw₂
        dsimp only at hConn₂
        exact hConn_congr
          (fun u => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hP'.mem_iff.mp hs, hu⟩,
                   fun ⟨s, hs, hu⟩ => ⟨s, hP'.mem_iff.mpr hs, hu⟩⟩)
          (fun c => hP'.mem_iff) hConn₂

    
    have hVB₁_card_eq : VB₁.card = B₁.card := by
      let S : ℕ := ∑ x ∈ VB₁, ∑ e ∈ B₁, if x ∈ e then 1 else 0
      have hS_by_e : S = B₁.card * 2 := by
        dsimp only [S]
        rw [Finset.sum_comm]
        have hEachE : ∀ e ∈ B₁, (∑ x ∈ VB₁, if x ∈ e then 1 else 0) = 2 := by
          intro e he_B₁
          rw [← Finset.card_filter]
          have hFiltEq : VB₁.filter (fun x => x ∈ e) = e := by
            ext x
            simp only [VB₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨And.right, fun hx_e => ⟨⟨e, he_B₁, hx_e⟩, hx_e⟩⟩
          rw [hFiltEq]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp he_B₁).1).2.1
        rw [Finset.sum_congr rfl hEachE, Finset.sum_const, smul_eq_mul]
      have hS_by_x : S = VB₁.card * 2 := by
        dsimp only [S]
        have hEachX : ∀ x ∈ VB₁, (∑ e ∈ B₁, if x ∈ e then 1 else 0) = 2 := by
          intro x hx_VB₁
          rw [← Finset.card_filter]
          have hx_ex : ∃ e₀ ∈ B₁, x ∈ e₀ := (Finset.mem_filter.mp hx_VB₁).2
          have hx_V₁ : x ∈ V₁ := by
            obtain ⟨e₀, he₀_B₁, hx_e₀⟩ := hx_ex
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_B₁).1).2.2 with ⟨f₀, hf₀, he₀_f₀⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, he₀_f₀ hx_e₀⟩
          have hUx_card2 := ((hDisk₁.2.2.2.2.1 x hx_V₁).2.1 hx_ex).1
          let g_x : Fin M.n → Finset (Fin M.n) := fun u => ({x, u} : Finset (Fin M.n))
          have hg_inj : Function.Injective g_x := by
            intro u₁ u₂ hEq
            dsimp only [g_x] at hEq
            have h1 : u₁ ∈ ({x, u₂} : Finset (Fin M.n)) := by rw [← hEq]; simp
            have h2 : u₂ ∈ ({x, u₁} : Finset (Fin M.n)) := by rw [hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> first | rfl | exact h2.symm
          have hCardEq : ∀ {A : Finset (Finset (Fin M.n))} {A₀ : Finset (Fin M.n)},
              (∀ e, e ∈ A ↔ e ∈ A₀.image g_x) → A.card = A₀.card := by
            intro A A₀ hiff
            rw [Finset.ext hiff, Finset.card_image_of_injective A₀ hg_inj]
          refine (hCardEq fun e => ?_).trans hUx_card2
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨he_B₁, hx_e⟩
            rcases Finset.mem_filter.mp he_B₁ with ⟨he_E₁, he_len1⟩
            rcases Finset.mem_filter.mp he_E₁ with ⟨_, he_card, f₀, hf₀_D₁, he_f₀⟩
            have hErase_card : (e \ {x}).card = 1 := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hx_e, he_card]
            obtain ⟨u, hu_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (e \ {x}).card)
            rcases Finset.mem_sdiff.mp hu_sdiff with ⟨hu_e, hu_ne_x_s⟩
            have hu_ne_x : u ≠ x := Finset.notMem_singleton.mp hu_ne_x_s
            have hxu_eq_e : ({x, u} : Finset (Fin M.n)) = e := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hzu
                · exact hx_e
                · rw [Finset.mem_singleton.mp hzu]; exact hu_e
              · rw [he_card, Finset.card_pair hu_ne_x.symm]
            refine ⟨u, ⟨⟨f₀ \ {x},
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₀_D₁, decide_eq_true (he_f₀ hx_e)⟩),
              Finset.mem_sdiff.mpr ⟨he_f₀ hu_e, hu_ne_x_s⟩⟩, ?_⟩, hxu_eq_e⟩
            rw [hLkDeg_eq_edgeMult D₁ x u hu_ne_x, hxu_eq_e]
            exact he_len1
          · rintro ⟨u, ⟨⟨s, hs_lkE₁, hu_s⟩, hdeg1⟩, rfl⟩
            rcases List.mem_map.mp hs_lkE₁ with ⟨f₀, hf₀_filt, rfl⟩
            rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_D₁, hx_f₀_dec⟩
            have hx_f₀ : x ∈ f₀ := of_decide_eq_true hx_f₀_dec
            rcases Finset.mem_sdiff.mp hu_s with ⟨hu_f₀, hu_ne_x_s⟩
            have hu_ne_x : u ≠ x := Finset.notMem_singleton.mp hu_ne_x_s
            have hxu_E₁ : ({x, u} : Finset (Fin M.n)) ∈ E₁ := by
              simp only [E₁, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨Finset.card_pair hu_ne_x.symm, f₀, hf₀_D₁, ?_⟩
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzu
              · exact hx_f₀
              · rw [Finset.mem_singleton.mp hzu]; exact hu_f₀
            have hMult1 :
                (D₁.filter (fun f => decide (({x, u} : Finset (Fin M.n)) ⊆ f))).length = 1 := by
              rw [← hLkDeg_eq_edgeMult D₁ x u hu_ne_x]
              exact hdeg1
            exact ⟨Finset.mem_filter.mpr ⟨hxu_E₁, hMult1⟩, by simp [g_x]⟩
        rw [Finset.sum_congr rfl hEachX, Finset.sum_const, smul_eq_mul]
      omega

    have hEuler2 : ((V.card : ℤ) - (E.card : ℤ) + (lkTris.length : ℤ)) = 2 := by
      have hV_add : V.card + VB₁.card = V₁.card + V₂.card := by
        rw [hV_union, ← hV_inter]
        exact Finset.card_union_add_card_inter V₁ V₂
      have hE_add : E.card + B₁.card = E₁.card + E₂.card := by
        rw [hE_union, ← hE_inter]
        exact Finset.card_union_add_card_inter E₁ E₂
      have hF_add : lkTris.length = D₁.length + D₂.length :=
        hPerm.length_eq.trans List.length_append
      have hChi₁ : (V₁.card : ℤ) - (E₁.card : ℤ) + (D₁.length : ℤ) = 1 :=
        hDisk₁.2.2.2.2.2.2.2.2
      have hChi₂ : (V₂.card : ℤ) - (E₂.card : ℤ) + (D₂.length : ℤ) = 1 :=
        hHalf₂.2.2
      omega

    exact ⟨⟨hLk_ne, hLk_nodup, hLk_card3, hLk_edgeMult2,
      fun w hw => ⟨hLkConn_all w hw, hLk_deg2 w hw⟩⟩,
      hGlobalConn, hEuler2⟩


theorem pecs_guard_resplice_fc1_man3_and_bdry : ∀ (K_f N_raw N_pos : ZHCombMan3)
      (u_f : Fin K_f.n → ℝ)
      (c_in_g c_in_b c_out_b c_out_g : ℝ)
      (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (B_in_raw B_out_raw : Set (Fin N_raw.n → ℝ))
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)),
      PFGSValidFourLevelData K_f N_raw u_f c_in_g c_in_b c_out_b c_out_g
        π_raw B_in_raw B_out_raw →
      IsFC1CombMan3 N_pos →
      Set.InjOn π_pos N_pos.carrier →
      π_pos '' N_pos.carrier = N_raw.carrier →
      π_pos '' N_pos.bdryCarrier = N_raw.bdryCarrier →
      (∀ t' ∈ N_pos.tets, ∃ t_r ∈ N_raw.tets, pecsTetRefinesPos π_pos t' t_r) →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      let K₁ := pfgsSpliceMan3 K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
      let π₁_f := pfgsSpliceProj K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
      IsFC1CombMan3 K₁ ∧
      π₁_f '' K₁.bdryCarrier = K_f.bdryCarrier :=
by
  intro K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw B_in_raw B_out_raw π_pos
    hValid hFC1_pos hInj_pos hImg_pos hBdry_pos hRef_pos hSubdiv

  let N_tot : ℕ := pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let π₁_f : (Fin N_tot → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ) :=
    pfgsSpliceProj K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
  let R_in : ZHCombMan3 := kstCutMan K_f (-u_f) (-c_in_g)
  let R_out : ZHCombMan3 := kstCutMan K_f u_f c_out_g
  let inOrigIn := pfgsInOrigIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let inGuardIn := pfgsInGuardIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let ι_N := pfgsInNpos K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let inGuardOut := pfgsInGuardOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let inOrigOut := pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n

  obtain ⟨hCol_in, hCol_out, φ_Rin, φ_Rout, hInj_φRin, hInj_φRout,
      hMapRin_eq, hMapRout_eq, hCut_φRin, hRange_φRin, hCut_φRout, hRange_φRout,
      hRin_has_orig, hRout_has_orig, hRout_bdry_cut,
      hRin_pure_bdry, hRout_pure_bdry,
      hRin_guard_iff, hRin_guard_ori, hRout_guard_iff, hRout_guard_ori,
      hBdry_Kf_eq⟩ :=
    pecs_resplice_remnants_and_collar_data K_f N_raw N_pos u_f
      c_in_g c_in_b c_out_b c_out_g π_raw B_in_raw B_out_raw π_pos hValid

  rcases hValid with ⟨-, hFC1_raw, -, -, -, -, -, -, -, -, -, -,
      hCut_ing, -, -, hCut_outg, -, -, -, hUnion_B_raw, hDisj_B_raw, -, -, -⟩
  rcases hCut_ing with ⟨hFC1_Rin, -, -, -, -, -, -, -, -, -, -, hCut_ing_bdry_dich, -, -⟩
  have hFC1_Rout : IsFC1CombMan3 R_out := hCut_outg.1
  clear hCut_outg

  let T_Rin : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    R_in.tets.map (pbtcMapTet φ_Rin)
  let T_Gin : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    @pfgsCollarTets N_tot (kstCutEdges K_f u_f c_in_b).length
      K_f N_raw N_pos u_f c_in_b π_raw π_pos
      (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b)
      inGuardIn ι_N true
  let T_Npos : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    N_pos.tets.map (pbtcMapTet ι_N)
  let T_Gout : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    @pfgsCollarTets N_tot (kstCutEdges K_f u_f c_out_b).length
      K_f N_raw N_pos u_f c_out_b π_raw π_pos
      (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b)
      inGuardOut ι_N false
  let T_Rout : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    R_out.tets.map (pbtcMapTet φ_Rout)

  have hS2_in :
      (T_Gin.map zhTetFinset).Nodup ∧
      (∀ t ∈ T_Gin,
        (zhTetFinset t).card = 4 ∧
        (zhTetFinset t : Set (Fin N_tot)) ⊆ Set.range inGuardIn ∪ Set.range ι_N ∧
        (∃ x ∈ zhTetFinset t, x ∈ Set.range inGuardIn) ∧
        (∃ y ∈ zhTetFinset t, y ∈ Set.range ι_N)) ∧
      (∀ t ∈ T_Gin, ∀ u : Fin N_pos.n, ι_N u ∈ zhTetFinset t →
        (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) ∧
        π_pos (Pi.single u 1) ∈ B_in_raw) ∧
      (∀ t₁ ∈ T_Gin, ∀ t₂ ∈ T_Gin, t₁ ≠ t₂ → ∀ a b c : Fin N_tot,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
      (∀ f : Finset (Fin N_tot), f.card = 3 →
        (∃ x ∈ f, x ∈ Set.range inGuardIn) →
        (∃ y ∈ f, y ∈ Set.range ι_N) →
        (∃ t ∈ T_Gin, f ⊆ zhTetFinset t) →
        (T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
      (∀ f : Finset (Fin N_tot), f.card = 3 → (f : Set (Fin N_tot)) ⊆ Set.range inGuardIn →
        (((∃ tp ∈ pfgsSecTris K_f u_f c_in_b,
            f = ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} : Finset (Fin N_tot))) →
          (T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ∧
         ((¬ ∃ tp ∈ pfgsSecTris K_f u_f c_in_b,
            f = ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} : Finset (Fin N_tot))) →
          (T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 0))) ∧
      (∀ tp ∈ pfgsSecTris K_f u_f c_in_b, ∀ t ∈ T_Gin,
        ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} : Finset (Fin N_tot)) ⊆
          zhTetFinset t →
        let effPar := if true then tp.2 else !tp.2
        if effPar then
          zhTetHasOrientedFace t (inGuardIn tp.1.1) (inGuardIn tp.1.2.2) (inGuardIn tp.1.2.1) = true
        else
          zhTetHasOrientedFace t (inGuardIn tp.1.1) (inGuardIn tp.1.2.1) (inGuardIn tp.1.2.2) = true) ∧
      (∀ f_N : Finset (Fin N_pos.n), f_N.card = 3 →
        (((N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_in_raw) →
          (T_Gin.filter (fun t => decide (f_N.image ι_N ⊆ zhTetFinset t))).length = 1 ∧
          ∀ t_N ∈ N_pos.tets, f_N ⊆ zhTetFinset t_N →
            ∀ t_G ∈ T_Gin, f_N.image ι_N ⊆ zhTetFinset t_G →
              ∀ a b c : Fin N_tot,
                ¬ (zhTetHasOrientedFace (pbtcMapTet ι_N t_N) a b c = true ∧
                   zhTetHasOrientedFace t_G a b c = true)) ∧
         ((¬ (N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_in_raw)) →
          (T_Gin.filter (fun t => decide (f_N.image ι_N ⊆ zhTetFinset t))).length = 0))) :=
    pecs_collar_tets_nodup_faces_and_orient K_f N_raw N_pos u_f c_in_b π_raw π_pos
      (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b)
      inGuardIn ι_N true B_in_raw
      hFC1_raw hFC1_pos hInj_pos hSubdiv hCol_in
  obtain ⟨hNodup_Gin, hCardSub_Gin, hVertBdry_Gin, hNoClash_Gin,
      hMult2_Gin, hGuardMult_Gin, hGuardOri_Gin, hNposFace_Gin⟩ := hS2_in

  have hS2_out :
      (T_Gout.map zhTetFinset).Nodup ∧
      (∀ t ∈ T_Gout,
        (zhTetFinset t).card = 4 ∧
        (zhTetFinset t : Set (Fin N_tot)) ⊆ Set.range inGuardOut ∪ Set.range ι_N ∧
        (∃ x ∈ zhTetFinset t, x ∈ Set.range inGuardOut) ∧
        (∃ y ∈ zhTetFinset t, y ∈ Set.range ι_N)) ∧
      (∀ t ∈ T_Gout, ∀ u : Fin N_pos.n, ι_N u ∈ zhTetFinset t →
        (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) ∧
        π_pos (Pi.single u 1) ∈ B_out_raw) ∧
      (∀ t₁ ∈ T_Gout, ∀ t₂ ∈ T_Gout, t₁ ≠ t₂ → ∀ a b c : Fin N_tot,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
      (∀ f : Finset (Fin N_tot), f.card = 3 →
        (∃ x ∈ f, x ∈ Set.range inGuardOut) →
        (∃ y ∈ f, y ∈ Set.range ι_N) →
        (∃ t ∈ T_Gout, f ⊆ zhTetFinset t) →
        (T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
      (∀ f : Finset (Fin N_tot), f.card = 3 → (f : Set (Fin N_tot)) ⊆ Set.range inGuardOut →
        (((∃ tp ∈ pfgsSecTris K_f u_f c_out_b,
            f = ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} : Finset (Fin N_tot))) →
          (T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ∧
         ((¬ ∃ tp ∈ pfgsSecTris K_f u_f c_out_b,
            f = ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} : Finset (Fin N_tot))) →
          (T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 0))) ∧
      (∀ tp ∈ pfgsSecTris K_f u_f c_out_b, ∀ t ∈ T_Gout,
        ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} : Finset (Fin N_tot)) ⊆
          zhTetFinset t →
        let effPar := if false then tp.2 else !tp.2
        if effPar then
          zhTetHasOrientedFace t (inGuardOut tp.1.1) (inGuardOut tp.1.2.2) (inGuardOut tp.1.2.1) = true
        else
          zhTetHasOrientedFace t (inGuardOut tp.1.1) (inGuardOut tp.1.2.1) (inGuardOut tp.1.2.2) = true) ∧
      (∀ f_N : Finset (Fin N_pos.n), f_N.card = 3 →
        (((N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_out_raw) →
          (T_Gout.filter (fun t => decide (f_N.image ι_N ⊆ zhTetFinset t))).length = 1 ∧
          ∀ t_N ∈ N_pos.tets, f_N ⊆ zhTetFinset t_N →
            ∀ t_G ∈ T_Gout, f_N.image ι_N ⊆ zhTetFinset t_G →
              ∀ a b c : Fin N_tot,
                ¬ (zhTetHasOrientedFace (pbtcMapTet ι_N t_N) a b c = true ∧
                   zhTetHasOrientedFace t_G a b c = true)) ∧
         ((¬ (N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_out_raw)) →
          (T_Gout.filter (fun t => decide (f_N.image ι_N ⊆ zhTetFinset t))).length = 0))) :=
    pecs_collar_tets_nodup_faces_and_orient K_f N_raw N_pos u_f c_out_b π_raw π_pos
      (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b)
      inGuardOut ι_N false B_out_raw
      hFC1_raw hFC1_pos hInj_pos hSubdiv hCol_out
  obtain ⟨hNodup_Gout, hCardSub_Gout, hVertBdry_Gout, hNoClash_Gout,
      hMult2_Gout, hGuardMult_Gout, hGuardOri_Gout, hNposFace_Gout⟩ := hS2_out

  have hGuardHalf_in : ∀ e : Fin (kstCutEdges K_f u_f c_in_b).length,
      PFGSFHalfLinkDisk N_tot
        ((T_Gin.filter (fun t => decide (inGuardIn e ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {inGuardIn e})) :=
    pecs_collar_guard_vert_half_link_euler_one K_f N_raw N_pos u_f c_in_b π_raw π_pos
      (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b)
      inGuardIn ι_N true B_in_raw
      hFC1_raw hFC1_pos hInj_pos hImg_pos hBdry_pos hRef_pos hSubdiv hCol_in

  have hGuardHalf_out : ∀ e : Fin (kstCutEdges K_f u_f c_out_b).length,
      PFGSFHalfLinkDisk N_tot
        ((T_Gout.filter (fun t => decide (inGuardOut e ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {inGuardOut e})) :=
    pecs_collar_guard_vert_half_link_euler_one K_f N_raw N_pos u_f c_out_b π_raw π_pos
      (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b)
      inGuardOut ι_N false B_out_raw
      hFC1_raw hFC1_pos hInj_pos hImg_pos hBdry_pos hRef_pos hSubdiv hCol_out

  have hBoxHalf_in : ∀ u : Fin N_pos.n,
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) →
      π_pos (Pi.single u 1) ∈ B_in_raw →
      PFGSFHalfLinkDisk N_tot
        ((T_Gin.filter (fun t => decide (ι_N u ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {ι_N u})) :=
    pecs_collar_box_bdry_vert_half_link_euler_one K_f N_raw N_pos u_f c_in_b π_raw π_pos
      (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b)
      inGuardIn ι_N true B_in_raw
      hFC1_raw hFC1_pos hInj_pos hSubdiv hCol_in

  have hBoxHalf_out : ∀ u : Fin N_pos.n,
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) →
      π_pos (Pi.single u 1) ∈ B_out_raw →
      PFGSFHalfLinkDisk N_tot
        ((T_Gout.filter (fun t => decide (ι_N u ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {ι_N u})) :=
    pecs_collar_box_bdry_vert_half_link_euler_one K_f N_raw N_pos u_f c_out_b π_raw π_pos
      (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b)
      inGuardOut ι_N false B_out_raw
      hFC1_raw hFC1_pos hInj_pos hSubdiv hCol_out

  obtain ⟨hDisk_img, hTransDouble⟩ := pecs_fc1_link_transport_and_disk_double
  rcases hSubdiv with ⟨-, hSubdiv_bdry_vert, hSubdiv_face, -, -⟩
  rcases hCol_in with ⟨-, hInj_ιN, -, -, -, hSec_cov_in, -, -, -, hBin_sub_bdry, hFr_dich_in, -⟩
  rcases hCol_out with ⟨-, -, -, -, -, hSec_cov_out, -, -, -, -, -, -⟩

  
  have hLiftOpt_eq_map : ∀ {a b : ℕ} (g : Fin a → Option (Fin b)) (φ : Fin a → Fin b)
      (L : List (Fin a × Fin a × Fin a × Fin a)),
      (∀ z : Fin a, g z = some (φ z)) →
      L.flatMap (pfgsLiftTetOpt g) = L.map (pbtcMapTet φ) := by
    intro a b g φ L hg
    induction L with
    | nil => rfl
    | cons t tl ih =>
      simp [List.flatMap_cons, pfgsLiftTetOpt, hg, pbtcMapTet, ih]

  have hSplice_tets_eq :
      ((kstCutMan K_f (-u_f) (-c_in_g)).tets.flatMap
        (pfgsLiftTetOpt (pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n))) ++
      T_Gin ++ T_Npos ++ T_Gout ++
      ((kstCutMan K_f u_f c_out_g).tets.flatMap
        (pfgsLiftTetOpt (pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n))) =
      T_Rin ++ T_Gin ++ T_Npos ++ T_Gout ++ T_Rout := by
    have h1 : (kstCutMan K_f (-u_f) (-c_in_g)).tets.flatMap
        (pfgsLiftTetOpt (pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n)) = T_Rin :=
      hLiftOpt_eq_map _ φ_Rin R_in.tets hMapRin_eq
    have h2 : (kstCutMan K_f u_f c_out_g).tets.flatMap
        (pfgsLiftTetOpt (pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n)) = T_Rout :=
      hLiftOpt_eq_map _ φ_Rout R_out.tets hMapRout_eq
    rw [h1, h2]

  have hMan_eq :
      pfgsSpliceMan3 K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos =
      { n := N_tot, tets := T_Rin ++ T_Gin ++ T_Npos ++ T_Gout ++ T_Rout } :=
    congrArg (fun L => ({ n := N_tot, tets := L } : ZHCombMan3)) hSplice_tets_eq

  have hBdryCarr_eq :
      ((pfgsSpliceMan3 K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos).bdryCarrier :
        Set (Fin N_tot → ℝ)) =
      (({ n := N_tot, tets := T_Rin ++ T_Gin ++ T_Npos ++ T_Gout ++ T_Rout } : ZHCombMan3).bdryCarrier :
        Set (Fin N_tot → ℝ)) := by
    unfold pfgsSpliceMan3
    dsimp only
    exact @congrArg (List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot)) (Set (Fin N_tot → ℝ))
      _ _ (fun L => ZHCombMan3.bdryCarrier { n := N_tot, tets := L }) hSplice_tets_eq

  suffices hMain :
      IsFC1CombMan3 { n := N_tot, tets := T_Rin ++ T_Gin ++ T_Npos ++ T_Gout ++ T_Rout } ∧
      π₁_f '' ({ n := N_tot, tets := T_Rin ++ T_Gin ++ T_Npos ++ T_Gout ++ T_Rout } : ZHCombMan3).bdryCarrier =
        K_f.bdryCarrier from
    ⟨Eq.mp (congrArg IsFC1CombMan3 hMan_eq.symm) hMain.1,
     (congrArg (Set.image π₁_f) hBdryCarr_eq).trans hMain.2⟩

  clear hMan_eq hBdryCarr_eq hSplice_tets_eq hLiftOpt_eq_map
    hMapRin_eq hMapRout_eq hRef_pos hImg_pos hBdry_pos hInj_pos hFC1_raw
  clear_value T_Gin T_Gout

  let K₁' : ZHCombMan3 :=
    { n := N_tot, tets := T_Rin ++ T_Gin ++ T_Npos ++ T_Gout ++ T_Rout }
  have hK₁'_tets_eq : K₁'.tets = T_Rin ++ T_Gin ++ T_Npos ++ T_Gout ++ T_Rout := rfl

  have hSwap23 : ∀ {α : Type} [DecidableEq α] (x y z : α),
      ({x, z, y} : Finset α) = {x, y, z} := by
    intro α _ x y z
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

  have hPosFilter_ex : ∀ {α : Type} {L : List α} {p : α → Bool},
      (L.filter p).length = 1 → ∃ x ∈ L, p x = true := by
    intro α L p h1
    cases hL : L.filter p with
    | nil => rw [hL] at h1; contradiction
    | cons x _ =>
      have hm : x ∈ L.filter p := by simp only [hL, List.mem_cons, true_or]
      exact ⟨x, (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2⟩

  have hTetFinset_map : ∀ {a b : ℕ} (φ : Fin a → Fin b)
      (t : Fin a × Fin a × Fin a × Fin a),
      zhTetFinset (pbtcMapTet φ t) = (zhTetFinset t).image φ := by
    intro a b φ t
    ext x
    simp [zhTetFinset, pbtcMapTet]

  have hMapTets_nodup : ∀ {a b : ℕ} {φ : Fin a → Fin b}
      {L : List (Fin a × Fin a × Fin a × Fin a)},
      Function.Injective φ →
      (L.map zhTetFinset).Nodup →
      ((L.map (pbtcMapTet φ)).map zhTetFinset).Nodup := by
    intro a b φ L hφ hNodup
    rw [List.map_map]
    have hComp : (zhTetFinset ∘ pbtcMapTet φ) = (Finset.image φ ∘ zhTetFinset) := by
      funext t; exact hTetFinset_map φ t
    rw [hComp, ← List.map_map]
    refine hNodup.map ?_
    intro s₁ s₂ hEq
    ext x
    have hx : φ x ∈ s₁.image φ ↔ φ x ∈ s₂.image φ := by rw [hEq]
    simpa [hφ.eq_iff] using hx

  have hFilt_eq_nil : ∀ {α : Type} (L : List α) (p : α → Bool),
      (∀ x ∈ L, ¬ p x = true) → L.filter p = [] := by
    intro α L p h
    exact List.filter_eq_nil_iff.mpr h

  have hFilt_map_sub : ∀ {a b : ℕ} {φ : Fin a → Fin b} (hφ : Function.Injective φ)
      (L : List (Fin a × Fin a × Fin a × Fin a)) (f₀ : Finset (Fin a)),
      ((L.map (pbtcMapTet φ)).filter
        (fun t => decide (f₀.image φ ⊆ zhTetFinset t))).length =
      (L.filter (fun t₀ => decide (f₀ ⊆ zhTetFinset t₀))).length := by
    intro a b φ hφ L f₀
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun t₀ _ => ?_
    simp [hTetFinset_map, Finset.image_subset_image_iff hφ]

  have hFilt_map_mem : ∀ {a b : ℕ} {φ : Fin a → Fin b} (hφ : Function.Injective φ)
      (L : List (Fin a × Fin a × Fin a × Fin a)) (z₀ : Fin a),
      (L.map (pbtcMapTet φ)).filter (fun t => decide (φ z₀ ∈ zhTetFinset t)) =
      (L.filter (fun t₀ => decide (z₀ ∈ zhTetFinset t₀))).map (pbtcMapTet φ) := by
    intro a b φ hφ L z₀
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun t₀ _ => ?_
    simp [hTetFinset_map, hφ.eq_iff]

  have hLkMap_eq : ∀ {a b : ℕ} {φ : Fin a → Fin b} (hφ : Function.Injective φ)
      (L : List (Fin a × Fin a × Fin a × Fin a)) (z₀ : Fin a),
      ((L.map (pbtcMapTet φ)).filter (fun t => decide (φ z₀ ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {φ z₀}) =
      ((L.filter (fun t₀ => decide (z₀ ∈ zhTetFinset t₀))).map
        (fun t₀ => zhTetFinset t₀ \ {z₀})).map (Finset.image φ) := by
    intro a b φ hφ L z₀
    rw [hFilt_map_mem hφ L z₀, List.map_map, List.map_map]
    congr 1
    funext t₀
    ext y
    simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.mem_image, hTetFinset_map]
    constructor
    · rintro ⟨⟨a₁, ha₁, rfl⟩, hne⟩
      exact ⟨a₁, ⟨ha₁, fun h => hne (congrArg φ h)⟩, rfl⟩
    · rintro ⟨a₁, ⟨ha₁, hne⟩, rfl⟩
      exact ⟨⟨a₁, ha₁, rfl⟩, fun h => hne (hφ h)⟩

  have hPull_sub_range : ∀ {a b : ℕ} {φ : Fin a → Fin b} (hφ : Function.Injective φ)
      (f : Finset (Fin b)),
      (f : Set (Fin b)) ⊆ Set.range φ →
      ∃ f₀ : Finset (Fin a), f₀.card = f.card ∧ f = f₀.image φ := by
    intro a b φ hφ f hsub
    let f₀ : Finset (Fin a) := Finset.univ.filter (fun z => φ z ∈ f)
    have hf_eq : f = f₀.image φ := by
      ext y
      simp only [f₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy
        obtain ⟨z, rfl⟩ := hsub hy
        exact ⟨z, hy, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact hz
    refine ⟨f₀, ?_, hf_eq⟩
    rw [hf_eq, Finset.card_image_of_injective f₀ hφ]

  have hLen1_eq : ∀ {α : Type} {L : List α} {p : α → Bool} {x₁ x₂ : α},
      (L.filter p).length = 1 →
      x₁ ∈ L → p x₁ = true → x₂ ∈ L → p x₂ = true → x₁ = x₂ := by
    intro α L p x₁ x₂ hlen hx₁ hp₁ hx₂ hp₂
    have hm₁ : x₁ ∈ L.filter p := List.mem_filter.mpr ⟨hx₁, hp₁⟩
    have hm₂ : x₂ ∈ L.filter p := List.mem_filter.mpr ⟨hx₂, hp₂⟩
    cases hF : L.filter p with
    | nil => simp [hF] at hlen
    | cons w tl =>
      cases tl with
      | nil =>
        rw [hF, List.mem_singleton] at hm₁ hm₂
        exact hm₁.trans hm₂.symm
      | cons _ _ => simp [hF] at hlen

  have hSingle_mem : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ v) h
    · have hne : i ≠ v := fun heq => hi (heq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hSingle_in_iff : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s → v ∈ s := by
    intro n₀ s v hw
    by_contra hnv
    have h0 := hw.2.2 v hnv
    simp at h0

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
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, a, d} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, a} := by ext x; simp; tauto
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
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, b} := by ext x; simp; tauto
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

  have hCard3_distinct : ∀ {n₀ : ℕ} {x y z : Fin n₀},
      ({x, y, z} : Finset (Fin n₀)).card = 3 → x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro n₀ x y z h3
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({x, z} : Finset (Fin n₀)) = {x, x, z} := by ext u; simp
      rw [← hsub] at h3
      have hle : ({x, z} : Finset (Fin n₀)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
      omega
    · have hsub : ({x, y} : Finset (Fin n₀)) = {x, y, x} := by ext u; simp; tauto
      rw [← hsub] at h3
      have hle : ({x, y} : Finset (Fin n₀)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
      omega
    · have hsub : ({x, y} : Finset (Fin n₀)) = {x, y, y} := by ext u; simp
      rw [← hsub] at h3
      have hle : ({x, y} : Finset (Fin n₀)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
      omega

  have hDistinct_card3 : ∀ {n₀ : ℕ} {x y z : Fin n₀},
      x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset (Fin n₀)).card = 3 := by
    intro n₀ x y z hxy hxz hyz
    have hx : x ∉ ({y, z} : Finset (Fin n₀)) := by simp [hxy, hxz]
    have hy : y ∉ ({z} : Finset (Fin n₀)) := by simp [hyz]
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, Finset.card_singleton]

  have hEven3_set : ∀ {n₀ : ℕ} {p q r u v w : Fin n₀},
      zhEvenCycle3 p q r u v w = true →
      ({u, v, w} : Finset (Fin n₀)) = {p, q, r} := by
    intro n₀ p q r u v w h
    unfold zhEvenCycle3 at h
    rw [decide_eq_true_iff] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (ext m; simp; try tauto)

  have hOri_sub_and_card3 : ∀ {n₀ : ℕ} {t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀} {a b c : Fin n₀},
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin n₀)).card = 3 ∧ ({a, b, c} : Finset (Fin n₀)) ⊆ zhTetFinset t := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ a b c h4 hOri
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
    unfold zhTetHasOrientedFace at hOri
    simp only [Bool.or_eq_true] at hOri
    rcases hOri with ((h1 | h2) | h3) | h4'
    · rw [hEven3_set h1]
      exact ⟨hDistinct_card3 hne12 hne13 hne23, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
    · rw [hEven3_set h2]
      exact ⟨hDistinct_card3 hne03 hne02 hne23.symm, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
    · rw [hEven3_set h3]
      exact ⟨hDistinct_card3 hne01 hne03 hne13, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
    · rw [hEven3_set h4']
      exact ⟨hDistinct_card3 hne02 hne01 hne12.symm, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩

  have hOri_map_no_clash : ∀ {a₀ b₀ : ℕ} {φ : Fin a₀ → Fin b₀}
      {t₁ t₂ : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀} {a b c : Fin b₀},
      Function.Injective φ →
      (zhTetFinset t₁).card = 4 →
      pbtcMapTet φ t₁ ≠ pbtcMapTet φ t₂ →
      (∀ u v w : Fin a₀,
        ¬ (zhTetHasOrientedFace t₁ u v w = true ∧ zhTetHasOrientedFace t₂ u v w = true)) →
      ¬ (zhTetHasOrientedFace (pbtcMapTet φ t₁) a b c = true ∧
         zhTetHasOrientedFace (pbtcMapTet φ t₂) a b c = true) := by
    intro a₀ b₀ φ t₁ t₂ a b c hφ h4₁ hne hNo ⟨hO₁, hO₂⟩
    have ht₁_ne_t₂ : t₁ ≠ t₂ := fun heq => hne (heq ▸ rfl)
    have h4_map : (zhTetFinset (pbtcMapTet φ t₁)).card = 4 := by
      rw [hTetFinset_map, Finset.card_image_of_injective _ hφ, h4₁]
    have hsub := (hOri_sub_and_card3 h4_map hO₁).2
    rw [hTetFinset_map] at hsub
    have ha : a ∈ (zhTetFinset t₁).image φ := hsub (by simp)
    have hb : b ∈ (zhTetFinset t₁).image φ := hsub (by simp)
    have hc : c ∈ (zhTetFinset t₁).image φ := hsub (by simp)
    rcases Finset.mem_image.mp ha with ⟨a', _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', _, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c', _, rfl⟩
    have hMapEq : ∀ (s : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀),
        zhTetHasOrientedFace (pbtcMapTet φ s) (φ a') (φ b') (φ c') =
        zhTetHasOrientedFace s a' b' c' := by
      rintro ⟨s₀, s₁, s₂, s₃⟩
      simp [zhTetHasOrientedFace, zhEvenCycle3, pbtcMapTet, hφ.eq_iff]
    rw [hMapEq t₁] at hO₁
    rw [hMapEq t₂] at hO₂
    exact hNo a' b' c' ⟨hO₁, hO₂⟩

  have hOri_same_face_even : ∀ {n₀ : ℕ} {t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀}
      {x y z a b c : Fin n₀},
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t x y z = true →
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin n₀)) = {x, y, z} →
      zhEvenCycle3 x y z a b c = true := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ x y z a b c h4 hOx hOa hSetEq
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
    have hEven_trans : ∀ {p q r : Fin n₀},
        zhEvenCycle3 p q r x y z = true →
        zhEvenCycle3 p q r a b c = true →
        zhEvenCycle3 x y z a b c = true := by
      intro p q r h1 h2
      unfold zhEvenCycle3 at h1 h2 ⊢
      rw [decide_eq_true_iff] at h1 h2 ⊢
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
    unfold zhTetHasOrientedFace at hOx hOa
    simp only [Bool.or_eq_true] at hOx hOa
    rcases hOx with ((hx1 | hx2) | hx3) | hx4 <;>
      rcases hOa with ((ha1 | ha2) | ha3) | ha4
    · exact hEven_trans hx1 ha1
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx1, ← hSetEq, hEven3_set ha2]; simp
      simp [hne01, hne02, hne03] at hm
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx1, ← hSetEq, hEven3_set ha3]; simp
      simp [hne01, hne02, hne03] at hm
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx1, ← hSetEq, hEven3_set ha4]; simp
      simp [hne01, hne02, hne03] at hm
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha1, hSetEq, hEven3_set hx2]; simp
      simp [hne01, hne02, hne03] at hm
    · exact hEven_trans hx2 ha2
    · exfalso
      have hm : v₁ ∈ ({v₀, v₃, v₂} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx2, ← hSetEq, hEven3_set ha3]; simp
      simp [hne01.symm, hne13, hne12] at hm
    · exfalso
      have hm : v₁ ∈ ({v₀, v₃, v₂} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx2, ← hSetEq, hEven3_set ha4]; simp
      simp [hne01.symm, hne13, hne12] at hm
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha1, hSetEq, hEven3_set hx3]; simp
      simp [hne01, hne02, hne03] at hm
    · exfalso
      have hm : v₁ ∈ ({v₀, v₃, v₂} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha2, hSetEq, hEven3_set hx3]; simp
      simp [hne01.symm, hne13, hne12] at hm
    · exact hEven_trans hx3 ha3
    · exfalso
      have hm : v₂ ∈ ({v₀, v₁, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx3, ← hSetEq, hEven3_set ha4]; simp
      simp [hne02.symm, hne12.symm, hne23] at hm
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha1, hSetEq, hEven3_set hx4]; simp
      simp [hne01, hne02, hne03] at hm
    · exfalso
      have hm : v₁ ∈ ({v₀, v₃, v₂} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha2, hSetEq, hEven3_set hx4]; simp
      simp [hne01.symm, hne13, hne12] at hm
    · exfalso
      have hm : v₂ ∈ ({v₀, v₁, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha3, hSetEq, hEven3_set hx4]; simp
      simp [hne02.symm, hne12.symm, hne23] at hm
    · exact hEven_trans hx4 ha4

  have hOri_opp_no_clash : ∀ {n₀ : ℕ} {t₁ t₂ : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀}
      {x y z a b c : Fin n₀},
      (zhTetFinset t₁).card = 4 →
      (zhTetFinset t₂).card = 4 →
      ({x, y, z} : Finset (Fin n₀)).card = 3 →
      zhTetHasOrientedFace t₁ x y z = true →
      zhTetHasOrientedFace t₂ x z y = true →
      ({a, b, c} : Finset (Fin n₀)) = {x, y, z} →
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    intro n₀ t₁ t₂ x y z a b c h4₁ h4₂ h3 hO₁x hO₂x hSetEq ⟨hO₁a, hO₂a⟩
    obtain ⟨hxy, hxz, hyz⟩ := hCard3_distinct h3
    have he₁ := hOri_same_face_even h4₁ hO₁x hO₁a hSetEq
    have hSetEq' : ({a, b, c} : Finset (Fin n₀)) = {x, z, y} := by
      rw [hSetEq]; ext u; simp; tauto
    have he₂ := hOri_same_face_even h4₂ hO₂x hO₂a hSetEq'
    unfold zhEvenCycle3 at he₁ he₂
    rw [decide_eq_true_iff] at he₁ he₂
    rcases he₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases he₂ with ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩
    · exact hyz h2
    · exact hxz h1
    · exact hxy h1
    · exact hxy h1.symm
    · exact hyz h1
    · exact hxz h2.symm
    · exact hxz h1.symm
    · exact hxy h2
    · exact hyz h1.symm

  
  let B₁ : Set (Fin N_tot) := Set.range inOrigIn
  let B₂ : Set (Fin N_tot) := Set.range inGuardIn
  let B₃ : Set (Fin N_tot) := Set.range ι_N
  let B₄ : Set (Fin N_tot) := Set.range inGuardOut
  let B₅ : Set (Fin N_tot) := Set.range inOrigOut

  let V_in_len := (kstOrigVerts K_f (-u_f) (-c_in_g)).length
  let E_in_len := (kstCutEdges K_f u_f c_in_b).length
  let E_out_len := (kstCutEdges K_f u_f c_out_b).length
  let V_out_len := (kstOrigVerts K_f u_f c_out_g).length

  have hB₁_val : ∀ x : Fin N_tot, x ∈ B₁ → x.val < V_in_len := by
    rintro _ ⟨j, rfl⟩; exact j.isLt
  have hB₂_val : ∀ x : Fin N_tot, x ∈ B₂ → V_in_len ≤ x.val ∧ x.val < V_in_len + E_in_len := by
    rintro _ ⟨e, rfl⟩
    have := e.isLt
    dsimp [inGuardIn, pfgsInGuardIn, V_in_len, E_in_len]; omega
  have hB₃_val : ∀ x : Fin N_tot, x ∈ B₃ →
      V_in_len + E_in_len ≤ x.val ∧ x.val < V_in_len + E_in_len + N_pos.n := by
    rintro _ ⟨u, rfl⟩
    have := u.isLt
    dsimp [ι_N, pfgsInNpos, V_in_len, E_in_len]; omega
  have hB₄_val : ∀ x : Fin N_tot, x ∈ B₄ →
      V_in_len + E_in_len + N_pos.n ≤ x.val ∧
      x.val < V_in_len + E_in_len + N_pos.n + E_out_len := by
    rintro _ ⟨e, rfl⟩
    have := e.isLt
    dsimp [inGuardOut, pfgsInGuardOut, V_in_len, E_in_len, E_out_len]; omega
  have hB₅_val : ∀ x : Fin N_tot, x ∈ B₅ →
      V_in_len + E_in_len + N_pos.n + E_out_len ≤ x.val := by
    rintro _ ⟨j, rfl⟩
    dsimp [inOrigOut, pfgsInOrigOut, V_in_len, E_in_len, E_out_len]; omega

  have hVert_part : ∀ x : Fin N_tot,
      x ∈ B₁ ∨ x ∈ B₂ ∨ x ∈ B₃ ∨ x ∈ B₄ ∨ x ∈ B₅ := by
    intro x
    have hx := x.isLt
    dsimp [N_tot, pfgsSpliceNumVerts] at hx
    by_cases h1 : x.val < V_in_len
    · exact Or.inl ⟨⟨x.val, h1⟩, Fin.ext rfl⟩
    · by_cases h2 : x.val < V_in_len + E_in_len
      · right; left
        refine ⟨⟨x.val - V_in_len, by omega⟩, Fin.ext ?_⟩
        dsimp [inGuardIn, pfgsInGuardIn, V_in_len]; omega
      · by_cases h3 : x.val < V_in_len + E_in_len + N_pos.n
        · right; right; left
          refine ⟨⟨x.val - (V_in_len + E_in_len), by omega⟩, Fin.ext ?_⟩
          dsimp [ι_N, pfgsInNpos, V_in_len, E_in_len]; omega
        · by_cases h4 : x.val < V_in_len + E_in_len + N_pos.n + E_out_len
          · right; right; right; left
            refine ⟨⟨x.val - (V_in_len + E_in_len + N_pos.n), by omega⟩, Fin.ext ?_⟩
            dsimp [inGuardOut, pfgsInGuardOut, V_in_len, E_in_len]; omega
          · right; right; right; right
            refine ⟨⟨x.val - (V_in_len + E_in_len + N_pos.n + E_out_len),
              by dsimp [V_in_len, E_in_len, E_out_len, V_out_len] at h4 ⊢; omega⟩, Fin.ext ?_⟩
            dsimp [inOrigOut, pfgsInOrigOut, V_in_len, E_in_len, E_out_len]; omega

  
  have hSub_TRin : ∀ t ∈ T_Rin,
      (zhTetFinset t : Set (Fin N_tot)) ⊆ B₁ ∪ B₂ ∧
      ∃ x ∈ zhTetFinset t, x ∈ B₁ := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨t_R, ht_R, rfl⟩
    rw [hTetFinset_map]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
      rw [← hRange_φRin]
      exact ⟨z, rfl⟩
    · obtain ⟨z, hz_t, hz_ncut⟩ := hRin_has_orig t_R ht_R
      exact ⟨φ_Rin z, Finset.mem_image_of_mem _ hz_t, (hCut_φRin z).1.mp hz_ncut⟩

  have hSub_TNpos : ∀ t ∈ T_Npos, (zhTetFinset t : Set (Fin N_tot)) ⊆ B₃ := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨t_N, _, rfl⟩
    rw [hTetFinset_map]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩

  have hSub_TRout : ∀ t ∈ T_Rout,
      (zhTetFinset t : Set (Fin N_tot)) ⊆ B₄ ∪ B₅ ∧
      ∃ x ∈ zhTetFinset t, x ∈ B₅ := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨t_R, ht_R, rfl⟩
    rw [hTetFinset_map]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
      rw [← hRange_φRout]
      exact ⟨z, rfl⟩
    · obtain ⟨z, hz_t, hz_ncut⟩ := hRout_has_orig t_R ht_R
      exact ⟨φ_Rout z, Finset.mem_image_of_mem _ hz_t, (hCut_φRout z).1.mp hz_ncut⟩

  
  have hC1_ne : K₁'.tets ≠ [] := by
    intro hNil
    rw [hK₁'_tets_eq] at hNil
    simp only [List.append_eq_nil_iff] at hNil
    have hN_nil : N_pos.tets = [] := List.map_eq_nil_iff.mp hNil.1.1.2
    exact hFC1_pos.1 hN_nil

  
  have hNodup_TRin : (T_Rin.map zhTetFinset).Nodup :=
    hMapTets_nodup hInj_φRin hFC1_Rin.2.1
  have hNodup_TNpos : (T_Npos.map zhTetFinset).Nodup :=
    hMapTets_nodup hInj_ιN hFC1_pos.2.1
  have hNodup_TRout : (T_Rout.map zhTetFinset).Nodup :=
    hMapTets_nodup hInj_φRout hFC1_Rout.2.1

  have hC2_nodup : (K₁'.tets.map zhTetFinset).Nodup := by
    rw [hK₁'_tets_eq]
    simp only [List.map_append]
    have hN12 : (T_Rin.map zhTetFinset ++ T_Gin.map zhTetFinset).Nodup := by
      rw [List.nodup_append]
      refine ⟨hNodup_TRin, hNodup_Gin, ?_⟩
      rintro s₁ hs₁ s₂ hs₂ rfl
      rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, hEq⟩
      obtain ⟨x, hx₁, hxB₁⟩ := (hSub_TRin t₁ ht₁).2
      have hx_s₂ : x ∈ zhTetFinset t₂ := by rw [hEq]; exact hx₁
      rcases (hCardSub_Gin t₂ ht₂).2.1 hx_s₂ with hxB₂ | hxB₃
      · have := hB₁_val x hxB₁; have := hB₂_val x hxB₂; omega
      · have := hB₁_val x hxB₁; have := hB₃_val x hxB₃; omega
    have hN123 : ((T_Rin.map zhTetFinset ++ T_Gin.map zhTetFinset) ++
        T_Npos.map zhTetFinset).Nodup := by
      rw [List.nodup_append]
      refine ⟨hN12, hNodup_TNpos, ?_⟩
      rintro s₁ hs₁ s₂ hs₂ rfl
      rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
      rcases List.mem_append.mp hs₁ with hs_in | hs_gin
      · rcases List.mem_map.mp hs_in with ⟨t₁, ht₁, hEq⟩
        obtain ⟨x, hx₁, hxB₁⟩ := (hSub_TRin t₁ ht₁).2
        rw [hEq] at hx₁
        have hxB₃ := hSub_TNpos t₂ ht₂ hx₁
        have := hB₁_val x hxB₁; have := hB₃_val x hxB₃; omega
      · rcases List.mem_map.mp hs_gin with ⟨t₁, ht₁, hEq⟩
        obtain ⟨x, hx₁, hxB₂⟩ := (hCardSub_Gin t₁ ht₁).2.2.1
        rw [hEq] at hx₁
        have hxB₃ := hSub_TNpos t₂ ht₂ hx₁
        have := hB₂_val x hxB₂; have := hB₃_val x hxB₃; omega
    have hN1234 : (((T_Rin.map zhTetFinset ++ T_Gin.map zhTetFinset) ++
        T_Npos.map zhTetFinset) ++ T_Gout.map zhTetFinset).Nodup := by
      rw [List.nodup_append]
      refine ⟨hN123, hNodup_Gout, ?_⟩
      rintro s₁ hs₁ s₂ hs₂ rfl
      rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
      obtain ⟨y, hy₂, hyB₄⟩ := (hCardSub_Gout t₂ ht₂).2.2.1
      rcases List.mem_append.mp hs₁ with hs12 | hs3
      · rcases List.mem_append.mp hs12 with hs_in | hs_gin
        · rcases List.mem_map.mp hs_in with ⟨t₁, ht₁, hEq⟩
          rw [← hEq] at hy₂
          rcases (hSub_TRin t₁ ht₁).1 hy₂ with hyB₁ | hyB₂
          · have := hB₁_val y hyB₁; have := hB₄_val y hyB₄; omega
          · have := hB₂_val y hyB₂; have := hB₄_val y hyB₄; omega
        · rcases List.mem_map.mp hs_gin with ⟨t₁, ht₁, hEq⟩
          rw [← hEq] at hy₂
          rcases (hCardSub_Gin t₁ ht₁).2.1 hy₂ with hyB₂ | hyB₃
          · have := hB₂_val y hyB₂; have := hB₄_val y hyB₄; omega
          · have := hB₃_val y hyB₃; have := hB₄_val y hyB₄; omega
      · rcases List.mem_map.mp hs3 with ⟨t₁, ht₁, hEq⟩
        rw [← hEq] at hy₂
        have hyB₃ := hSub_TNpos t₁ ht₁ hy₂
        have := hB₃_val y hyB₃; have := hB₄_val y hyB₄; omega
    rw [List.nodup_append]
    refine ⟨hN1234, hNodup_TRout, ?_⟩
    rintro s₁ hs₁ s₂ hs₂ rfl
    rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
    obtain ⟨y, hy₂, hyB₅⟩ := (hSub_TRout t₂ ht₂).2
    rcases List.mem_append.mp hs₁ with hs123 | hs4
    · rcases List.mem_append.mp hs123 with hs12 | hs3
      · rcases List.mem_append.mp hs12 with hs_in | hs_gin
        · rcases List.mem_map.mp hs_in with ⟨t₁, ht₁, hEq⟩
          rw [← hEq] at hy₂
          rcases (hSub_TRin t₁ ht₁).1 hy₂ with hyB₁ | hyB₂
          · have := hB₁_val y hyB₁; have := hB₅_val y hyB₅; omega
          · have := hB₂_val y hyB₂; have := hB₅_val y hyB₅; omega
        · rcases List.mem_map.mp hs_gin with ⟨t₁, ht₁, hEq⟩
          rw [← hEq] at hy₂
          rcases (hCardSub_Gin t₁ ht₁).2.1 hy₂ with hyB₂ | hyB₃
          · have := hB₂_val y hyB₂; have := hB₅_val y hyB₅; omega
          · have := hB₃_val y hyB₃; have := hB₅_val y hyB₅; omega
      · rcases List.mem_map.mp hs3 with ⟨t₁, ht₁, hEq⟩
        rw [← hEq] at hy₂
        have hyB₃ := hSub_TNpos t₁ ht₁ hy₂
        have := hB₃_val y hyB₃; have := hB₅_val y hyB₅; omega
    · rcases List.mem_map.mp hs4 with ⟨t₁, ht₁, hEq⟩
      rw [← hEq] at hy₂
      rcases (hCardSub_Gout t₁ ht₁).2.1 hy₂ with hyB₄ | hyB₃
      · have := hB₄_val y hyB₄; have := hB₅_val y hyB₅; omega
      · have := hB₃_val y hyB₃; have := hB₅_val y hyB₅; omega

  
  have hC3_card4 : ∀ t ∈ K₁'.tets, (zhTetFinset t).card = 4 := by
    intro t ht
    rw [hK₁'_tets_eq] at ht
    simp only [List.mem_append] at ht
    rcases ht with (((ht_in | ht_gin) | ht_pos) | ht_gout) | ht_out
    · rcases List.mem_map.mp ht_in with ⟨t_R, ht_R, rfl⟩
      rw [hTetFinset_map, Finset.card_image_of_injective _ hInj_φRin]
      exact hFC1_Rin.2.2.1 t_R ht_R
    · exact (hCardSub_Gin t ht_gin).1
    · rcases List.mem_map.mp ht_pos with ⟨t_N, ht_N, rfl⟩
      rw [hTetFinset_map, Finset.card_image_of_injective _ hInj_ιN]
      exact hFC1_pos.2.2.1 t_N ht_N
    · exact (hCardSub_Gout t ht_gout).1
    · rcases List.mem_map.mp ht_out with ⟨t_R, ht_R, rfl⟩
      rw [hTetFinset_map, Finset.card_image_of_injective _ hInj_φRout]
      exact hFC1_Rout.2.2.1 t_R ht_R

  
  have hC4_cov : ∀ v : Fin K₁'.n, ∃ t ∈ K₁'.tets, v ∈ zhTetFinset t := by
    intro v
    rcases hVert_part v with hv1 | hv2 | hv3 | hv4 | hv5
    · have hv_rng : v ∈ Set.range φ_Rin := by rw [hRange_φRin]; exact Or.inl hv1
      rcases hv_rng with ⟨z, rfl⟩
      obtain ⟨t_R, ht_R, hz_t⟩ := hFC1_Rin.2.2.2.1 z
      refine ⟨pbtcMapTet φ_Rin t_R, ?_, ?_⟩
      · rw [hK₁'_tets_eq]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map_of_mem ht_R))))
      · rw [hTetFinset_map]; exact Finset.mem_image_of_mem _ hz_t
    · have hv_rng : v ∈ Set.range φ_Rin := by rw [hRange_φRin]; exact Or.inr hv2
      rcases hv_rng with ⟨z, rfl⟩
      obtain ⟨t_R, ht_R, hz_t⟩ := hFC1_Rin.2.2.2.1 z
      refine ⟨pbtcMapTet φ_Rin t_R, ?_, ?_⟩
      · rw [hK₁'_tets_eq]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map_of_mem ht_R))))
      · rw [hTetFinset_map]; exact Finset.mem_image_of_mem _ hz_t
    · rcases hv3 with ⟨u, rfl⟩
      obtain ⟨t_N, ht_N, hu_t⟩ := hFC1_pos.2.2.2.1 u
      refine ⟨pbtcMapTet ι_N t_N, ?_, ?_⟩
      · rw [hK₁'_tets_eq]
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem ht_N)))
      · rw [hTetFinset_map]; exact Finset.mem_image_of_mem _ hu_t
    · have hv_rng : v ∈ Set.range φ_Rout := by rw [hRange_φRout]; exact Or.inl hv4
      rcases hv_rng with ⟨z, rfl⟩
      obtain ⟨t_R, ht_R, hz_t⟩ := hFC1_Rout.2.2.2.1 z
      refine ⟨pbtcMapTet φ_Rout t_R, ?_, ?_⟩
      · rw [hK₁'_tets_eq]
        exact List.mem_append_right _ (List.mem_map_of_mem ht_R)
      · rw [hTetFinset_map]; exact Finset.mem_image_of_mem _ hz_t
    · have hv_rng : v ∈ Set.range φ_Rout := by rw [hRange_φRout]; exact Or.inr hv5
      rcases hv_rng with ⟨z, rfl⟩
      obtain ⟨t_R, ht_R, hz_t⟩ := hFC1_Rout.2.2.2.1 z
      refine ⟨pbtcMapTet φ_Rout t_R, ?_, ?_⟩
      · rw [hK₁'_tets_eq]
        exact List.mem_append_right _ (List.mem_map_of_mem ht_R)
      · rw [hTetFinset_map]; exact Finset.mem_image_of_mem _ hz_t

  
  have hNpos_bdry_dich : ∀ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N →
      (π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_in_raw ∧
        ¬ (π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_out_raw)) ∨
      (π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_out_raw ∧
        ¬ (π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_in_raw)) := by
    intro f_N hf_N
    obtain ⟨hf_N_card, hf_N_len⟩ := hf_N
    have hex_tN : ∃ t_N ∈ N_pos.tets, f_N ⊆ zhTetFinset t_N := by
      cases hF : N_pos.tets.filter (fun t => decide (f_N ⊆ zhTetFinset t)) with
      | nil => simp [hF] at hf_N_len
      | cons t_N _ =>
        have hm : t_N ∈ N_pos.tets.filter (fun t => decide (f_N ⊆ zhTetFinset t)) := by
          simp [hF]
        rcases List.mem_filter.mp hm with ⟨ht_N, hsub⟩
        exact ⟨t_N, ht_N, of_decide_eq_true hsub⟩
    obtain ⟨t_N, ht_N, hf_sub_tN⟩ := hex_tN
    have ht_N_card : (zhTetFinset t_N).card = 4 := hFC1_pos.2.2.1 t_N ht_N
    have hnot_all : ¬ (t_N.1 ∈ f_N ∧ t_N.2.1 ∈ f_N ∧ t_N.2.2.1 ∈ f_N ∧ t_N.2.2.2 ∈ f_N) := by
      rintro ⟨h0, h1, h2, h3⟩
      have hsub_rev : zhTetFinset t_N ⊆ f_N := by
        intro u hu
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub_rev
      omega
    have hex_ori_f : ∃ f' ∈ pfgsOrientedBdryFaces N_pos,
        ({f'.1, f'.2.1, f'.2.2} : Finset (Fin N_pos.n)) = f_N := by
      have hSlot : ∃ f' ∈ pfgsTetOrientedFaces t_N,
          ({f'.1, f'.2.1, f'.2.2} : Finset (Fin N_pos.n)) = f_N := by
        by_cases h0 : t_N.1 ∈ f_N
        · by_cases h1 : t_N.2.1 ∈ f_N
          · by_cases h2 : t_N.2.2.1 ∈ f_N
            · have h3 : t_N.2.2.2 ∉ f_N := fun h3 => hnot_all ⟨h0, h1, h2, h3⟩
              have hsub3 : f_N ⊆ {t_N.1, t_N.2.2.1, t_N.2.1} := by
                intro u hu
                have hut := hf_sub_tN hu
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
                rcases hut with rfl | rfl | rfl | rfl
                · simp
                · simp
                · simp
                · exact absurd hu h3
              have hle3 : ({t_N.1, t_N.2.2.1, t_N.2.1} : Finset (Fin N_pos.n)).card ≤ f_N.card := by
                rw [hf_N_card]
                exact le_trans (Finset.card_insert_le _ _)
                  (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
              exact ⟨(t_N.1, t_N.2.2.1, t_N.2.1), by simp [pfgsTetOrientedFaces],
                (Finset.eq_of_subset_of_card_le hsub3 hle3).symm⟩
            · have hsub2 : f_N ⊆ {t_N.1, t_N.2.1, t_N.2.2.2} := by
                intro u hu
                have hut := hf_sub_tN hu
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
                rcases hut with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd hu h2
                · simp
              have hle2 : ({t_N.1, t_N.2.1, t_N.2.2.2} : Finset (Fin N_pos.n)).card ≤ f_N.card := by
                rw [hf_N_card]
                exact le_trans (Finset.card_insert_le _ _)
                  (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
              exact ⟨(t_N.1, t_N.2.1, t_N.2.2.2), by simp [pfgsTetOrientedFaces],
                (Finset.eq_of_subset_of_card_le hsub2 hle2).symm⟩
          · have hsub1 : f_N ⊆ {t_N.1, t_N.2.2.2, t_N.2.2.1} := by
              intro u hu
              have hut := hf_sub_tN hu
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
              rcases hut with rfl | rfl | rfl | rfl
              · simp
              · exact absurd hu h1
              · simp
              · simp
            have hle1 : ({t_N.1, t_N.2.2.2, t_N.2.2.1} : Finset (Fin N_pos.n)).card ≤ f_N.card := by
              rw [hf_N_card]
              exact le_trans (Finset.card_insert_le _ _)
                (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
            exact ⟨(t_N.1, t_N.2.2.2, t_N.2.2.1), by simp [pfgsTetOrientedFaces],
              (Finset.eq_of_subset_of_card_le hsub1 hle1).symm⟩
        · have hsub0 : f_N ⊆ {t_N.2.1, t_N.2.2.1, t_N.2.2.2} := by
            intro u hu
            have hut := hf_sub_tN hu
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
            rcases hut with rfl | rfl | rfl | rfl
            · exact absurd hu h0
            · simp
            · simp
            · simp
          have hle0 : ({t_N.2.1, t_N.2.2.1, t_N.2.2.2} : Finset (Fin N_pos.n)).card ≤ f_N.card := by
            rw [hf_N_card]
            exact le_trans (Finset.card_insert_le _ _)
              (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
          exact ⟨(t_N.2.1, t_N.2.2.1, t_N.2.2.2), by simp [pfgsTetOrientedFaces],
            (Finset.eq_of_subset_of_card_le hsub0 hle0).symm⟩
      obtain ⟨f', hf'_slot, hf'_eq⟩ := hSlot
      refine ⟨f', ?_, hf'_eq⟩
      unfold pfgsOrientedBdryFaces
      rw [List.mem_filter]
      refine ⟨List.mem_flatMap.mpr ⟨t_N, ht_N, hf'_slot⟩, ?_⟩
      rw [hf'_eq]
      exact @decide_eq_true _ (Classical.propDecidable _) ⟨hf_N_card, hf_N_len⟩
    obtain ⟨f', hf'_mem, hf'_eq⟩ := hex_ori_f
    obtain ⟨F_r, ⟨hFr_bdry, hFr_sub⟩, _⟩ := hSubdiv_face f' hf'_mem
    rw [hf'_eq] at hFr_sub
    have hw_ne : π_pos (Pi.single f'.1 1) ∈ π_pos '' zhSimplexCarrier N_pos.n f_N := by
      refine ⟨Pi.single f'.1 1, hSingle_mem ?_, rfl⟩
      rw [← hf'_eq]; simp
    have hFr_bdry_sub : zhSimplexCarrier N_raw.n F_r ⊆ N_raw.bdryCarrier :=
      fun z hz => ⟨F_r, hFr_bdry, hz⟩
    rcases hFr_dich_in F_r hFr_bdry with hSub_in | hDisj_in
    · left
      have hSub₁ : π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_in_raw := hFr_sub.trans hSub_in
      refine ⟨hSub₁, fun hSub₂ => ?_⟩
      exact Set.disjoint_left.mp hDisj_B_raw (hSub₁ hw_ne) (hSub₂ hw_ne)
    · right
      have hSub_out : zhSimplexCarrier N_raw.n F_r ⊆ B_out_raw := by
        intro z hz
        have hz_b : z ∈ B_in_raw ∪ B_out_raw := by rw [hUnion_B_raw]; exact hFr_bdry_sub hz
        rcases hz_b with hz_in | hz_out
        · exact absurd hz_in (Set.disjoint_left.mp hDisj_in hz)
        · exact hz_out
      have hSub₂ : π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_out_raw := hFr_sub.trans hSub_out
      refine ⟨hSub₂, fun hSub₁ => ?_⟩
      exact Set.disjoint_left.mp hDisj_B_raw (hSub₁ hw_ne) (hSub₂ hw_ne)

  
  have hFace_master : ∀ f : Finset (Fin K₁'.n), f.card = 3 →
      (∃ t ∈ K₁'.tets, f ⊆ zhTetFinset t) →
      (((K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
       ((K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ↔
         ∃ f_R : Finset (Fin R_in.n),
           R_in.isBdryFace f_R ∧
           (∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = false) ∧
           f = f_R.image φ_Rin) ∧
       (∀ t₁ ∈ K₁'.tets, ∀ t₂ ∈ K₁'.tets, t₁ ≠ t₂ →
         f ⊆ zhTetFinset t₁ → f ⊆ zhTetFinset t₂ →
         ∀ a b c : Fin K₁'.n, ({a, b, c} : Finset (Fin K₁'.n)) = f →
           ¬ (zhTetHasOrientedFace t₁ a b c = true ∧
              zhTetHasOrientedFace t₂ a b c = true))) := by
    intro f hf_card ⟨t₀, ht₀, hf_t₀⟩
    have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
    
    by_cases hMeet1 : ∃ x ∈ f, x ∈ B₁
    · obtain ⟨x₁, hx₁_f, hx₁_B₁⟩ := hMeet1
      have hNil_Gin : T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        have hsub := of_decide_eq_true hdec
        rcases (hCardSub_Gin t ht).2.1 (hsub hx₁_f) with hB2 | hB3
        · have := hB₁_val x₁ hx₁_B₁; have := hB₂_val x₁ hB2; omega
        · have := hB₁_val x₁ hx₁_B₁; have := hB₃_val x₁ hB3; omega
      have hNil_Npos : T_Npos.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        have hB3 := hSub_TNpos t ht ((of_decide_eq_true hdec) hx₁_f)
        have := hB₁_val x₁ hx₁_B₁; have := hB₃_val x₁ hB3; omega
      have hNil_Gout : T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hCardSub_Gout t ht).2.1 ((of_decide_eq_true hdec) hx₁_f) with hB4 | hB3
        · have := hB₁_val x₁ hx₁_B₁; have := hB₄_val x₁ hB4; omega
        · have := hB₁_val x₁ hx₁_B₁; have := hB₃_val x₁ hB3; omega
      have hNil_Rout : T_Rout.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hSub_TRout t ht).1 ((of_decide_eq_true hdec) hx₁_f) with hB4 | hB5
        · have := hB₁_val x₁ hx₁_B₁; have := hB₄_val x₁ hB4; omega
        · have := hB₁_val x₁ hx₁_B₁; have := hB₅_val x₁ hB5; omega
      have hFilt_eq : K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) =
          T_Rin.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hK₁'_tets_eq]
        simp only [List.filter_append, hNil_Gin, hNil_Npos, hNil_Gout, hNil_Rout, List.append_nil]
      have ht₀_Rin : t₀ ∈ T_Rin := by
        have hm : t₀ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht₀, decide_eq_true hf_t₀⟩
        rw [hFilt_eq] at hm
        exact (List.mem_filter.mp hm).1
      have hf_rng : (f : Set (Fin N_tot)) ⊆ Set.range φ_Rin := by
        rw [hRange_φRin]
        exact fun y hy => (hSub_TRin t₀ ht₀_Rin).1 (hf_t₀ hy)
      obtain ⟨f_R, hfR_card, hf_eq⟩ := hPull_sub_range hInj_φRin f hf_rng
      rw [hf_card] at hfR_card
      rcases List.mem_map.mp ht₀_Rin with ⟨t_R₀, ht_R₀, rfl⟩
      have hfR_sub_tR₀ : f_R ⊆ zhTetFinset t_R₀ := by
        rw [hf_eq, hTetFinset_map, Finset.image_subset_image_iff hInj_φRin] at hf_t₀
        exact hf_t₀
      have hLen_eq : (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length =
          (R_in.tets.filter (fun t_R => decide (f_R ⊆ zhTetFinset t_R))).length := by
        rw [hFilt_eq, hf_eq]
        exact hFilt_map_sub hInj_φRin R_in.tets f_R
      refine ⟨?_, ?_, ?_⟩
      · rw [hLen_eq]
        exact hFC1_Rin.2.2.2.2.1 f_R hfR_card ⟨t_R₀, ht_R₀, hfR_sub_tR₀⟩
      · rw [hLen_eq]
        constructor
        · intro h1
          have hBdry_fR : R_in.isBdryFace f_R := ⟨hfR_card, h1⟩
          have hx₁_img : x₁ ∈ f_R.image φ_Rin := by rwa [← hf_eq]
          rcases Finset.mem_image.mp hx₁_img with ⟨z₁, hz₁_fR, rfl⟩
          have hz₁_ncut : kstIsCut K_f (-u_f) (-c_in_g) z₁ = false := (hCut_φRin z₁).1.mpr hx₁_B₁
          rcases hCut_ing_bdry_dich f_R hBdry_fR with hAll_true | ⟨hAll_false, _⟩
          · have := hAll_true z₁ hz₁_fR; rw [hz₁_ncut] at this; contradiction
          · exact ⟨f_R, hBdry_fR, hAll_false, hf_eq⟩
        · rintro ⟨f_R', hfR'_bdry, _, hf'_eq⟩
          have hfR_eq : f_R' = f_R := by
            ext z
            have : φ_Rin z ∈ f_R'.image φ_Rin ↔ φ_Rin z ∈ f_R.image φ_Rin := by
              rw [← hf'_eq, ← hf_eq]
            simpa [hInj_φRin.eq_iff] using this
          rw [← hfR_eq]
          exact hfR'_bdry.2
      · intro t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ a b c _
        have hm₁ : t₁ ∈ T_Rin := by
          have hm : t₁ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
            List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
          rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
        have hm₂ : t₂ ∈ T_Rin := by
          have hm : t₂ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
            List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
          rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
        rcases List.mem_map.mp hm₁ with ⟨t_R₁, ht_R₁, rfl⟩
        rcases List.mem_map.mp hm₂ with ⟨t_R₂, ht_R₂, rfl⟩
        have hne_R : t_R₁ ≠ t_R₂ := fun heq => hne (heq ▸ rfl)
        exact hOri_map_no_clash hInj_φRin (hFC1_Rin.2.2.1 t_R₁ ht_R₁) hne
          (hFC1_Rin.2.2.2.2.2.1 t_R₁ ht_R₁ t_R₂ ht_R₂ hne_R)
    · 
      have hNot_uncut_Rin : ¬ ∃ f_R : Finset (Fin R_in.n),
          R_in.isBdryFace f_R ∧
          (∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = false) ∧
          f = f_R.image φ_Rin := by
        rintro ⟨f_R, hfR_bdry, hAll_ncut, rfl⟩
        obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by have := hfR_bdry.1; omega : 0 < f_R.card)
        exact hMeet1 ⟨φ_Rin z₀, Finset.mem_image_of_mem _ hz₀,
          (hCut_φRin z₀).1.mp (hAll_ncut z₀ hz₀)⟩

      
      by_cases hMeet5 : ∃ x ∈ f, x ∈ B₅
      · obtain ⟨x₅, hx₅_f, hx₅_B₅⟩ := hMeet5
        have hNil_Rin : T_Rin.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
          refine hFilt_eq_nil _ _ fun t ht hdec => ?_
          rcases (hSub_TRin t ht).1 ((of_decide_eq_true hdec) hx₅_f) with hB1 | hB2
          · have := hB₁_val x₅ hB1; have := hB₅_val x₅ hx₅_B₅; omega
          · have := hB₂_val x₅ hB2; have := hB₅_val x₅ hx₅_B₅; omega
        have hNil_Gin : T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
          refine hFilt_eq_nil _ _ fun t ht hdec => ?_
          rcases (hCardSub_Gin t ht).2.1 ((of_decide_eq_true hdec) hx₅_f) with hB2 | hB3
          · have := hB₂_val x₅ hB2; have := hB₅_val x₅ hx₅_B₅; omega
          · have := hB₃_val x₅ hB3; have := hB₅_val x₅ hx₅_B₅; omega
        have hNil_Npos : T_Npos.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
          refine hFilt_eq_nil _ _ fun t ht hdec => ?_
          have hB3 := hSub_TNpos t ht ((of_decide_eq_true hdec) hx₅_f)
          have := hB₃_val x₅ hB3; have := hB₅_val x₅ hx₅_B₅; omega
        have hNil_Gout : T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
          refine hFilt_eq_nil _ _ fun t ht hdec => ?_
          rcases (hCardSub_Gout t ht).2.1 ((of_decide_eq_true hdec) hx₅_f) with hB4 | hB3
          · have := hB₄_val x₅ hB4; have := hB₅_val x₅ hx₅_B₅; omega
          · have := hB₃_val x₅ hB3; have := hB₅_val x₅ hx₅_B₅; omega
        have hFilt_eq : K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) =
            T_Rout.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          rw [hK₁'_tets_eq]
          simp only [List.filter_append, hNil_Rin, hNil_Gin, hNil_Npos, hNil_Gout, List.nil_append]
        have ht₀_Rout : t₀ ∈ T_Rout := by
          have hm : t₀ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
            List.mem_filter.mpr ⟨ht₀, decide_eq_true hf_t₀⟩
          rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
        have hf_rng : (f : Set (Fin N_tot)) ⊆ Set.range φ_Rout := by
          rw [hRange_φRout]; exact fun y hy => (hSub_TRout t₀ ht₀_Rout).1 (hf_t₀ hy)
        obtain ⟨f_R, hfR_card, hf_eq⟩ := hPull_sub_range hInj_φRout f hf_rng
        rw [hf_card] at hfR_card
        rcases List.mem_map.mp ht₀_Rout with ⟨t_R₀, ht_R₀, rfl⟩
        have hfR_sub_tR₀ : f_R ⊆ zhTetFinset t_R₀ := by
          rw [hf_eq, hTetFinset_map, Finset.image_subset_image_iff hInj_φRout] at hf_t₀
          exact hf_t₀
        have hLen_eq : (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length =
            (R_out.tets.filter (fun t_R => decide (f_R ⊆ zhTetFinset t_R))).length := by
          rw [hFilt_eq, hf_eq]; exact hFilt_map_sub hInj_φRout R_out.tets f_R
        have hLen2 : (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
          rw [hLen_eq]
          rcases hFC1_Rout.2.2.2.2.1 f_R hfR_card ⟨t_R₀, ht_R₀, hfR_sub_tR₀⟩ with h1 | h2
          · exfalso
            have hx₅_img : x₅ ∈ f_R.image φ_Rout := by rwa [← hf_eq]
            rcases Finset.mem_image.mp hx₅_img with ⟨z₅, hz₅_fR, rfl⟩
            have hz₅_ncut : kstIsCut K_f u_f c_out_g z₅ = false := (hCut_φRout z₅).1.mpr hx₅_B₅
            have hz₅_cut := hRout_bdry_cut f_R ⟨hfR_card, h1⟩ z₅ hz₅_fR
            rw [hz₅_ncut] at hz₅_cut; contradiction
          · exact h2
        refine ⟨Or.inr hLen2, ⟨fun h1 => by omega, fun h => absurd h hNot_uncut_Rin⟩, ?_⟩
        intro t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ a b c _
        have hm₁ : t₁ ∈ T_Rout := by
          have hm : t₁ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
            List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
          rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
        have hm₂ : t₂ ∈ T_Rout := by
          have hm : t₂ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
            List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
          rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
        rcases List.mem_map.mp hm₁ with ⟨t_R₁, ht_R₁, rfl⟩
        rcases List.mem_map.mp hm₂ with ⟨t_R₂, ht_R₂, rfl⟩
        have hne_R : t_R₁ ≠ t_R₂ := fun heq => hne (heq ▸ rfl)
        exact hOri_map_no_clash hInj_φRout (hFC1_Rout.2.2.1 t_R₁ ht_R₁) hne
          (hFC1_Rout.2.2.2.2.2.1 t_R₁ ht_R₁ t_R₂ ht_R₂ hne_R)
      · 
        have hf_234 : ∀ x ∈ f, x ∈ B₂ ∨ x ∈ B₃ ∨ x ∈ B₄ := by
          intro x hx
          rcases hVert_part x with h1 | h2 | h3 | h4 | h5
          · exact absurd ⟨x, hx, h1⟩ hMeet1
          · exact Or.inl h2
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4)
          · exact absurd ⟨x, hx, h5⟩ hMeet5

        
        by_cases hMeet2 : ∃ x ∈ f, x ∈ B₂
        · obtain ⟨x₂, hx₂_f, hx₂_B₂⟩ := hMeet2
          have hNil_Npos : T_Npos.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
            refine hFilt_eq_nil _ _ fun t ht hdec => ?_
            have hB3 := hSub_TNpos t ht ((of_decide_eq_true hdec) hx₂_f)
            have := hB₂_val x₂ hx₂_B₂; have := hB₃_val x₂ hB3; omega
          have hNil_Gout : T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
            refine hFilt_eq_nil _ _ fun t ht hdec => ?_
            rcases (hCardSub_Gout t ht).2.1 ((of_decide_eq_true hdec) hx₂_f) with hB4 | hB3
            · have := hB₂_val x₂ hx₂_B₂; have := hB₄_val x₂ hB4; omega
            · have := hB₂_val x₂ hx₂_B₂; have := hB₃_val x₂ hB3; omega
          have hNil_Rout : T_Rout.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
            refine hFilt_eq_nil _ _ fun t ht hdec => ?_
            rcases (hSub_TRout t ht).1 ((of_decide_eq_true hdec) hx₂_f) with hB4 | hB5
            · have := hB₂_val x₂ hx₂_B₂; have := hB₄_val x₂ hB4; omega
            · have := hB₂_val x₂ hx₂_B₂; have := hB₅_val x₂ hB5; omega
          by_cases hSub_B₂ : (f : Set (Fin N_tot)) ⊆ B₂
          · 
            have hFilt_eq : K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) =
                T_Rin.filter (fun t => decide (f ⊆ zhTetFinset t)) ++
                T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
              rw [hK₁'_tets_eq]
              simp only [List.filter_append, hNil_Npos, hNil_Gout, hNil_Rout, List.append_nil]
            have ht₀_in_or_gin : t₀ ∈ T_Rin ∨ t₀ ∈ T_Gin := by
              have hm : t₀ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht₀, decide_eq_true hf_t₀⟩
              rw [hFilt_eq, List.mem_append] at hm
              rcases hm with hm1 | hm2
              · exact Or.inl (List.mem_filter.mp hm1).1
              · exact Or.inr (List.mem_filter.mp hm2).1
            have hex_tp : ∃ tp ∈ pfgsSecTris K_f u_f c_in_b,
                f = ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} :
                      Finset (Fin N_tot)) := by
              rcases ht₀_in_or_gin with ht₀_in | ht₀_gin
              · rcases List.mem_map.mp ht₀_in with ⟨t_R₀, ht_R₀, rfl⟩
                have hf_rng : (f : Set (Fin N_tot)) ⊆ Set.range φ_Rin := by
                  rw [hRange_φRin]; exact fun y hy => Or.inr (hSub_B₂ hy)
                obtain ⟨f_R, hfR_card, hf_eq⟩ := hPull_sub_range hInj_φRin f hf_rng
                rw [hf_card] at hfR_card
                have hfR_sub : f_R ⊆ zhTetFinset t_R₀ := by
                  rw [hf_eq, hTetFinset_map, Finset.image_subset_image_iff hInj_φRin] at hf_t₀
                  exact hf_t₀
                have hfR_cut : ∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = true := by
                  intro z hz
                  exact (hCut_φRin z).2.mpr (hSub_B₂ (hf_eq ▸ Finset.mem_image_of_mem _ hz))
                have hfR_bdry : R_in.isBdryFace f_R :=
                  hRin_pure_bdry f_R hfR_card hfR_cut ⟨t_R₀, ht_R₀, hfR_sub⟩
                exact (hRin_guard_iff f hSub_B₂).mp ⟨f_R, hfR_bdry, hf_eq⟩
              · by_contra hNoTp
                have h0 := (hGuardMult_Gin f hf_card hSub_B₂).2 hNoTp
                have hm : t₀ ∈ T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                  List.mem_filter.mpr ⟨ht₀_gin, decide_eq_true hf_t₀⟩
                have hpos : 0 < (T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t))).length :=
                  List.length_pos_of_mem hm
                exact Nat.lt_irrefl 0 (Eq.mp (congrArg (0 < ·) h0) hpos)
            obtain ⟨tp, htp_mem, hf_tp⟩ := hex_tp
            obtain ⟨f_R, hfR_bdry, hf_eq⟩ := (hRin_guard_iff f hSub_B₂).mpr ⟨tp, htp_mem, hf_tp⟩
            have hLen_Rin : (T_Rin.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 := by
              rw [hf_eq, hFilt_map_sub hInj_φRin R_in.tets f_R]
              exact hfR_bdry.2
            have hLen_Gin : (T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 :=
              (hGuardMult_Gin f hf_card hSub_B₂).1 ⟨tp, htp_mem, hf_tp⟩
            have hLen2 : (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
              rw [hFilt_eq, List.length_append, hLen_Rin, hLen_Gin]
            refine ⟨Or.inr hLen2, ⟨fun h1 => by omega, fun h => absurd h hNot_uncut_Rin⟩, ?_⟩
            intro t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ a b c habc
            have hm₁ : t₁ ∈ T_Rin ∨ t₁ ∈ T_Gin := by
              have hm : t₁ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
              rw [hFilt_eq, List.mem_append] at hm
              exact hm.imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
            have hm₂ : t₂ ∈ T_Rin ∨ t₂ ∈ T_Gin := by
              have hm : t₂ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
              rw [hFilt_eq, List.mem_append] at hm
              exact hm.imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
            rcases hm₁ with hm₁_in | hm₁_gin <;> rcases hm₂ with hm₂_in | hm₂_gin
            · exact absurd (hLen1_eq hLen_Rin hm₁_in (decide_eq_true hf₁)
                hm₂_in (decide_eq_true hf₂)) hne
            · rcases List.mem_map.mp hm₁_in with ⟨t_R₁, ht_R₁, rfl⟩
              have h4₁ : (zhTetFinset (pbtcMapTet φ_Rin t_R₁)).card = 4 := hC3_card4 _ ht₁
              have h4₂ : (zhTetFinset t₂).card = 4 := hC3_card4 _ ht₂
              have hO₁ := hRin_guard_ori tp htp_mem t_R₁ ht_R₁ (hf_tp ▸ hf₁)
              have hO₂ := hGuardOri_Gin tp htp_mem t₂ hm₂_gin (hf_tp ▸ hf₂)
              dsimp only at hO₂
              cases hpar : tp.2
              · rw [hpar] at hO₁ hO₂; simp only [Bool.false_eq_true, ↓reduceIte] at hO₁ hO₂
                have h3' : ({inGuardIn tp.1.1, inGuardIn tp.1.2.2, inGuardIn tp.1.2.1} :
                    Finset (Fin N_tot)).card = 3 := by
                  rw [hSwap23, ← hf_tp, hf_card]
                have habc' : ({a, b, c} : Finset (Fin N_tot)) =
                    {inGuardIn tp.1.1, inGuardIn tp.1.2.2, inGuardIn tp.1.2.1} := by
                  rw [habc, hf_tp]; exact (hSwap23 _ _ _).symm
                exact hOri_opp_no_clash h4₁ h4₂ h3' hO₁ hO₂ habc'
              · rw [hpar] at hO₁ hO₂; simp only [↓reduceIte] at hO₁ hO₂
                have h3' : ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} :
                    Finset (Fin N_tot)).card = 3 := by rw [← hf_tp, hf_card]
                exact hOri_opp_no_clash h4₁ h4₂ h3' hO₁ hO₂ (habc.trans hf_tp)
            · rcases List.mem_map.mp hm₂_in with ⟨t_R₂, ht_R₂, rfl⟩
              have h4₁ : (zhTetFinset t₁).card = 4 := hC3_card4 _ ht₁
              have h4₂ : (zhTetFinset (pbtcMapTet φ_Rin t_R₂)).card = 4 := hC3_card4 _ ht₂
              have hO₁ := hGuardOri_Gin tp htp_mem t₁ hm₁_gin (hf_tp ▸ hf₁)
              have hO₂ := hRin_guard_ori tp htp_mem t_R₂ ht_R₂ (hf_tp ▸ hf₂)
              dsimp only at hO₁
              intro ⟨hA₁, hA₂⟩
              cases hpar : tp.2
              · rw [hpar] at hO₁ hO₂; simp only [Bool.false_eq_true, ↓reduceIte] at hO₁ hO₂
                have h3' : ({inGuardIn tp.1.1, inGuardIn tp.1.2.2, inGuardIn tp.1.2.1} :
                    Finset (Fin N_tot)).card = 3 := by
                  rw [hSwap23, ← hf_tp, hf_card]
                have habc' : ({a, b, c} : Finset (Fin N_tot)) =
                    {inGuardIn tp.1.1, inGuardIn tp.1.2.2, inGuardIn tp.1.2.1} := by
                  rw [habc, hf_tp]; exact (hSwap23 _ _ _).symm
                exact hOri_opp_no_clash h4₂ h4₁ h3' hO₂ hO₁ habc' ⟨hA₂, hA₁⟩
              · rw [hpar] at hO₁ hO₂; simp only [↓reduceIte] at hO₁ hO₂
                have h3' : ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} :
                    Finset (Fin N_tot)).card = 3 := by rw [← hf_tp, hf_card]
                exact hOri_opp_no_clash h4₂ h4₁ h3' hO₂ hO₁ (habc.trans hf_tp) ⟨hA₂, hA₁⟩
            · exact absurd (hLen1_eq hLen_Gin hm₁_gin (decide_eq_true hf₁)
                hm₂_gin (decide_eq_true hf₂)) hne
          · 
            have hex_notB₂ : ∃ y ∈ f, y ∉ B₂ := by
              by_contra hAll; push_neg at hAll; exact hSub_B₂ (fun y hy => hAll y hy)
            obtain ⟨y₀, hy₀_f, hy₀_nB₂⟩ := hex_notB₂
            have hNil_Rin : T_Rin.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
              refine hFilt_eq_nil _ _ fun t ht hdec => ?_
              rcases (hSub_TRin t ht).1 ((of_decide_eq_true hdec) hy₀_f) with hB1 | hB2
              · exact hMeet1 ⟨y₀, hy₀_f, hB1⟩
              · exact hy₀_nB₂ hB2
            have hFilt_eq : K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) =
                T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
              rw [hK₁'_tets_eq]
              simp only [List.filter_append, hNil_Rin, hNil_Npos, hNil_Gout, hNil_Rout,
                List.nil_append, List.append_nil]
            have ht₀_Gin : t₀ ∈ T_Gin := by
              have hm : t₀ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht₀, decide_eq_true hf_t₀⟩
              rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
            have hy₀_B₃ : y₀ ∈ B₃ := by
              rcases (hCardSub_Gin t₀ ht₀_Gin).2.1 (hf_t₀ hy₀_f) with hB2 | hB3
              · exact absurd hB2 hy₀_nB₂
              · exact hB3
            have hLen2 : (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
              rw [hFilt_eq]
              exact hMult2_Gin f hf_card ⟨x₂, hx₂_f, hx₂_B₂⟩ ⟨y₀, hy₀_f, hy₀_B₃⟩ ⟨t₀, ht₀_Gin, hf_t₀⟩
            refine ⟨Or.inr hLen2, ⟨fun h1 => by omega, fun h => absurd h hNot_uncut_Rin⟩, ?_⟩
            intro t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ a b c _
            have hm₁ : t₁ ∈ T_Gin := by
              have hm : t₁ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
              rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
            have hm₂ : t₂ ∈ T_Gin := by
              have hm : t₂ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
              rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
            exact hNoClash_Gin t₁ hm₁ t₂ hm₂ hne a b c
        · 
          by_cases hMeet4 : ∃ x ∈ f, x ∈ B₄
          · obtain ⟨x₄, hx₄_f, hx₄_B₄⟩ := hMeet4
            have hNil_Rin : T_Rin.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
              refine hFilt_eq_nil _ _ fun t ht hdec => ?_
              rcases (hSub_TRin t ht).1 ((of_decide_eq_true hdec) hx₄_f) with hB1 | hB2
              · have := hB₁_val x₄ hB1; have := hB₄_val x₄ hx₄_B₄; omega
              · have := hB₂_val x₄ hB2; have := hB₄_val x₄ hx₄_B₄; omega
            have hNil_Gin : T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
              refine hFilt_eq_nil _ _ fun t ht hdec => ?_
              rcases (hCardSub_Gin t ht).2.1 ((of_decide_eq_true hdec) hx₄_f) with hB2 | hB3
              · have := hB₂_val x₄ hB2; have := hB₄_val x₄ hx₄_B₄; omega
              · have := hB₃_val x₄ hB3; have := hB₄_val x₄ hx₄_B₄; omega
            have hNil_Npos : T_Npos.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
              refine hFilt_eq_nil _ _ fun t ht hdec => ?_
              have hB3 := hSub_TNpos t ht ((of_decide_eq_true hdec) hx₄_f)
              have := hB₃_val x₄ hB3; have := hB₄_val x₄ hx₄_B₄; omega
            by_cases hSub_B₄ : (f : Set (Fin N_tot)) ⊆ B₄
            · 
              have hFilt_eq : K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) =
                  T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t)) ++
                  T_Rout.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
                rw [hK₁'_tets_eq]
                simp only [List.filter_append, hNil_Rin, hNil_Gin, hNil_Npos, List.nil_append]
              have ht₀_gout_or_out : t₀ ∈ T_Gout ∨ t₀ ∈ T_Rout := by
                have hm : t₀ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                  List.mem_filter.mpr ⟨ht₀, decide_eq_true hf_t₀⟩
                rw [hFilt_eq, List.mem_append] at hm
                rcases hm with hm1 | hm2
                · exact Or.inl (List.mem_filter.mp hm1).1
                · exact Or.inr (List.mem_filter.mp hm2).1
              have hex_tp : ∃ tp ∈ pfgsSecTris K_f u_f c_out_b,
                  f = ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} :
                        Finset (Fin N_tot)) := by
                rcases ht₀_gout_or_out with ht₀_gout | ht₀_out
                · by_contra hNoTp
                  have h0 := (hGuardMult_Gout f hf_card hSub_B₄).2 hNoTp
                  have hm : t₀ ∈ T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                    List.mem_filter.mpr ⟨ht₀_gout, decide_eq_true hf_t₀⟩
                  have hpos : 0 < (T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t))).length :=
                    List.length_pos_of_mem hm
                  exact Nat.lt_irrefl 0 (Eq.mp (congrArg (0 < ·) h0) hpos)
                · rcases List.mem_map.mp ht₀_out with ⟨t_R₀, ht_R₀, rfl⟩
                  have hf_rng : (f : Set (Fin N_tot)) ⊆ Set.range φ_Rout := by
                    rw [hRange_φRout]; exact fun y hy => Or.inl (hSub_B₄ hy)
                  obtain ⟨f_R, hfR_card, hf_eq⟩ := hPull_sub_range hInj_φRout f hf_rng
                  rw [hf_card] at hfR_card
                  have hfR_sub : f_R ⊆ zhTetFinset t_R₀ := by
                    rw [hf_eq, hTetFinset_map, Finset.image_subset_image_iff hInj_φRout] at hf_t₀
                    exact hf_t₀
                  have hfR_cut : ∀ z ∈ f_R, kstIsCut K_f u_f c_out_g z = true := by
                    intro z hz
                    exact (hCut_φRout z).2.mpr (hSub_B₄ (hf_eq ▸ Finset.mem_image_of_mem _ hz))
                  have hfR_bdry : R_out.isBdryFace f_R :=
                    hRout_pure_bdry f_R hfR_card hfR_cut ⟨t_R₀, ht_R₀, hfR_sub⟩
                  exact (hRout_guard_iff f hSub_B₄).mp ⟨f_R, hfR_bdry, hf_eq⟩
              obtain ⟨tp, htp_mem, hf_tp⟩ := hex_tp
              obtain ⟨f_R, hfR_bdry, hf_eq⟩ := (hRout_guard_iff f hSub_B₄).mpr ⟨tp, htp_mem, hf_tp⟩
              have hLen_Gout : (T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 :=
                (hGuardMult_Gout f hf_card hSub_B₄).1 ⟨tp, htp_mem, hf_tp⟩
              have hLen_Rout : (T_Rout.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 := by
                rw [hf_eq, hFilt_map_sub hInj_φRout R_out.tets f_R]
                exact hfR_bdry.2
              have hLen2 : (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
                rw [hFilt_eq, List.length_append, hLen_Gout, hLen_Rout]
              refine ⟨Or.inr hLen2, ⟨fun h1 => by omega, fun h => absurd h hNot_uncut_Rin⟩, ?_⟩
              intro t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ a b c habc
              have hm₁ : t₁ ∈ T_Gout ∨ t₁ ∈ T_Rout := by
                have hm : t₁ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                  List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
                rw [hFilt_eq, List.mem_append] at hm
                exact hm.imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
              have hm₂ : t₂ ∈ T_Gout ∨ t₂ ∈ T_Rout := by
                have hm : t₂ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                  List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
                rw [hFilt_eq, List.mem_append] at hm
                exact hm.imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
              rcases hm₁ with hm₁_gout | hm₁_out <;> rcases hm₂ with hm₂_gout | hm₂_out
              · exact absurd (hLen1_eq hLen_Gout hm₁_gout (decide_eq_true hf₁)
                  hm₂_gout (decide_eq_true hf₂)) hne
              · rcases List.mem_map.mp hm₂_out with ⟨t_R₂, ht_R₂, rfl⟩
                have h4₁ : (zhTetFinset t₁).card = 4 := hC3_card4 _ ht₁
                have h4₂ : (zhTetFinset (pbtcMapTet φ_Rout t_R₂)).card = 4 := hC3_card4 _ ht₂
                have hO₁ := hGuardOri_Gout tp htp_mem t₁ hm₁_gout (hf_tp ▸ hf₁)
                have hO₂ := hRout_guard_ori tp htp_mem t_R₂ ht_R₂ (hf_tp ▸ hf₂)
                dsimp only at hO₁
                cases hpar : tp.2
                · rw [hpar] at hO₁ hO₂; simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hO₁ hO₂
                  have h3' : ({inGuardOut tp.1.1, inGuardOut tp.1.2.2, inGuardOut tp.1.2.1} :
                      Finset (Fin N_tot)).card = 3 := by
                    rw [hSwap23, ← hf_tp, hf_card]
                  have habc' : ({a, b, c} : Finset (Fin N_tot)) =
                      {inGuardOut tp.1.1, inGuardOut tp.1.2.2, inGuardOut tp.1.2.1} := by
                    rw [habc, hf_tp]; exact (hSwap23 _ _ _).symm
                  exact hOri_opp_no_clash h4₁ h4₂ h3' hO₁ hO₂ habc'
                · rw [hpar] at hO₁ hO₂; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hO₁ hO₂
                  have h3' : ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} :
                      Finset (Fin N_tot)).card = 3 := by rw [← hf_tp, hf_card]
                  exact hOri_opp_no_clash h4₁ h4₂ h3' hO₁ hO₂ (habc.trans hf_tp)
              · rcases List.mem_map.mp hm₁_out with ⟨t_R₁, ht_R₁, rfl⟩
                have h4₁ : (zhTetFinset (pbtcMapTet φ_Rout t_R₁)).card = 4 := hC3_card4 _ ht₁
                have h4₂ : (zhTetFinset t₂).card = 4 := hC3_card4 _ ht₂
                have hO₁ := hRout_guard_ori tp htp_mem t_R₁ ht_R₁ (hf_tp ▸ hf₁)
                have hO₂ := hGuardOri_Gout tp htp_mem t₂ hm₂_gout (hf_tp ▸ hf₂)
                dsimp only at hO₂
                intro ⟨hA₁, hA₂⟩
                cases hpar : tp.2
                · rw [hpar] at hO₁ hO₂; simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hO₁ hO₂
                  have h3' : ({inGuardOut tp.1.1, inGuardOut tp.1.2.2, inGuardOut tp.1.2.1} :
                      Finset (Fin N_tot)).card = 3 := by
                    rw [hSwap23, ← hf_tp, hf_card]
                  have habc' : ({a, b, c} : Finset (Fin N_tot)) =
                      {inGuardOut tp.1.1, inGuardOut tp.1.2.2, inGuardOut tp.1.2.1} := by
                    rw [habc, hf_tp]; exact (hSwap23 _ _ _).symm
                  exact hOri_opp_no_clash h4₂ h4₁ h3' hO₂ hO₁ habc' ⟨hA₂, hA₁⟩
                · rw [hpar] at hO₁ hO₂; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hO₁ hO₂
                  have h3' : ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} :
                      Finset (Fin N_tot)).card = 3 := by rw [← hf_tp, hf_card]
                  exact hOri_opp_no_clash h4₂ h4₁ h3' hO₂ hO₁ (habc.trans hf_tp) ⟨hA₂, hA₁⟩
              · exact absurd (hLen1_eq hLen_Rout hm₁_out (decide_eq_true hf₁)
                  hm₂_out (decide_eq_true hf₂)) hne
            · 
              have hex_notB₄ : ∃ y ∈ f, y ∉ B₄ := by
                by_contra hAll; push_neg at hAll; exact hSub_B₄ (fun y hy => hAll y hy)
              obtain ⟨y₀, hy₀_f, hy₀_nB₄⟩ := hex_notB₄
              have hNil_Rout : T_Rout.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
                refine hFilt_eq_nil _ _ fun t ht hdec => ?_
                rcases (hSub_TRout t ht).1 ((of_decide_eq_true hdec) hy₀_f) with hB4 | hB5
                · exact hy₀_nB₄ hB4
                · exact hMeet5 ⟨y₀, hy₀_f, hB5⟩
              have hFilt_eq : K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) =
                  T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
                rw [hK₁'_tets_eq]
                simp only [List.filter_append, hNil_Rin, hNil_Gin, hNil_Npos, hNil_Rout,
                  List.nil_append, List.append_nil]
              have ht₀_Gout : t₀ ∈ T_Gout := by
                have hm : t₀ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                  List.mem_filter.mpr ⟨ht₀, decide_eq_true hf_t₀⟩
                rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
              have hy₀_B₃ : y₀ ∈ B₃ := by
                rcases (hCardSub_Gout t₀ ht₀_Gout).2.1 (hf_t₀ hy₀_f) with hB4 | hB3
                · exact absurd hB4 hy₀_nB₄
                · exact hB3
              have hLen2 : (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
                rw [hFilt_eq]
                exact hMult2_Gout f hf_card ⟨x₄, hx₄_f, hx₄_B₄⟩ ⟨y₀, hy₀_f, hy₀_B₃⟩ ⟨t₀, ht₀_Gout, hf_t₀⟩
              refine ⟨Or.inr hLen2, ⟨fun h1 => by omega, fun h => absurd h hNot_uncut_Rin⟩, ?_⟩
              intro t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ a b c _
              have hm₁ : t₁ ∈ T_Gout := by
                have hm : t₁ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                  List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
                rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
              have hm₂ : t₂ ∈ T_Gout := by
                have hm : t₂ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                  List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
                rw [hFilt_eq] at hm; exact (List.mem_filter.mp hm).1
              exact hNoClash_Gout t₁ hm₁ t₂ hm₂ hne a b c
          · 
            have hf_B₃ : (f : Set (Fin N_tot)) ⊆ B₃ := by
              intro x hx
              rcases hf_234 x hx with h2 | h3 | h4
              · exact absurd ⟨x, hx, h2⟩ hMeet2
              · exact h3
              · exact absurd ⟨x, hx, h4⟩ hMeet4
            obtain ⟨x₃, hx₃_f⟩ := hf_ne
            have hx₃_B₃ : x₃ ∈ B₃ := hf_B₃ hx₃_f
            have hNil_Rin : T_Rin.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
              refine hFilt_eq_nil _ _ fun t ht hdec => ?_
              rcases (hSub_TRin t ht).1 ((of_decide_eq_true hdec) hx₃_f) with hB1 | hB2
              · have := hB₁_val x₃ hB1; have := hB₃_val x₃ hx₃_B₃; omega
              · have := hB₂_val x₃ hB2; have := hB₃_val x₃ hx₃_B₃; omega
            have hNil_Rout : T_Rout.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
              refine hFilt_eq_nil _ _ fun t ht hdec => ?_
              rcases (hSub_TRout t ht).1 ((of_decide_eq_true hdec) hx₃_f) with hB4 | hB5
              · have := hB₃_val x₃ hx₃_B₃; have := hB₄_val x₃ hB4; omega
              · have := hB₃_val x₃ hx₃_B₃; have := hB₅_val x₃ hB5; omega
            have hFilt_eq : K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) =
                T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t)) ++
                T_Npos.filter (fun t => decide (f ⊆ zhTetFinset t)) ++
                T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
              rw [hK₁'_tets_eq]
              simp only [List.filter_append, hNil_Rin, hNil_Rout, List.nil_append, List.append_nil]
            obtain ⟨f_N, hfN_card, hf_eq⟩ := hPull_sub_range hInj_ιN f hf_B₃
            rw [hf_card] at hfN_card
            have hex_tN : ∃ t_N ∈ N_pos.tets, f_N ⊆ zhTetFinset t_N := by
              have hm : t₀ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht₀, decide_eq_true hf_t₀⟩
              rw [hFilt_eq, List.mem_append, List.mem_append] at hm
              rcases hm with (hm_gin | hm_pos) | hm_gout
              · have hBdry : N_pos.isBdryFace f_N := by
                  by_contra hnb
                  have h0 := (hNposFace_Gin f_N hfN_card).2 (fun ⟨hb, _⟩ => hnb hb)
                  rw [← hf_eq] at h0
                  have hpos := List.length_pos_of_mem hm_gin
                  exact Nat.lt_irrefl 0 (Eq.mp (congrArg (0 < ·) h0) hpos)
                obtain ⟨t_N, ht_N, hdec⟩ := hPosFilter_ex hBdry.2
                exact ⟨t_N, ht_N, of_decide_eq_true hdec⟩
              · rcases List.mem_map.mp (List.mem_filter.mp hm_pos).1 with ⟨t_N, ht_N, rfl⟩
                refine ⟨t_N, ht_N, ?_⟩
                have hsub := of_decide_eq_true (List.mem_filter.mp hm_pos).2
                rw [hf_eq, hTetFinset_map, Finset.image_subset_image_iff hInj_ιN] at hsub
                exact hsub
              · have hBdry : N_pos.isBdryFace f_N := by
                  by_contra hnb
                  have h0 := (hNposFace_Gout f_N hfN_card).2 (fun ⟨hb, _⟩ => hnb hb)
                  rw [← hf_eq] at h0
                  have hpos := List.length_pos_of_mem hm_gout
                  exact Nat.lt_irrefl 0 (Eq.mp (congrArg (0 < ·) h0) hpos)
                obtain ⟨t_N, ht_N, hdec⟩ := hPosFilter_ex hBdry.2
                exact ⟨t_N, ht_N, of_decide_eq_true hdec⟩
            have hLen_Npos_eq : (T_Npos.filter (fun t => decide (f ⊆ zhTetFinset t))).length =
                (N_pos.tets.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N))).length := by
              rw [hf_eq]; exact hFilt_map_sub hInj_ιN N_pos.tets f_N
            rcases hFC1_pos.2.2.2.2.1 f_N hfN_card hex_tN with hN_len1 | hN_len2
            · 
              have hfN_bdry : N_pos.isBdryFace f_N := ⟨hfN_card, hN_len1⟩
              rcases hNpos_bdry_dich f_N hfN_bdry with ⟨hSub_in, hnSub_out⟩ | ⟨hSub_out, hnSub_in⟩
              · have hG_in := (hNposFace_Gin f_N hfN_card).1 ⟨hfN_bdry, hSub_in⟩
                have hG_out0 := (hNposFace_Gout f_N hfN_card).2 (fun ⟨_, h⟩ => hnSub_out h)
                rw [← hf_eq] at hG_in hG_out0
                have hNil_Gout : T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] :=
                  List.length_eq_zero_iff.mp hG_out0
                have hLen2 : (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
                  rw [hFilt_eq, List.length_append, List.length_append,
                    hG_in.1, hLen_Npos_eq, hN_len1, hG_out0]
                refine ⟨Or.inr hLen2, ⟨fun h1 => by omega, fun h => absurd h hNot_uncut_Rin⟩, ?_⟩
                intro t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ a b c _
                have hm₁ : t₁ ∈ T_Gin ∨ t₁ ∈ T_Npos := by
                  have hm : t₁ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                    List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
                  rw [hFilt_eq, hNil_Gout, List.append_nil, List.mem_append] at hm
                  exact hm.imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
                have hm₂ : t₂ ∈ T_Gin ∨ t₂ ∈ T_Npos := by
                  have hm : t₂ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                    List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
                  rw [hFilt_eq, hNil_Gout, List.append_nil, List.mem_append] at hm
                  exact hm.imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
                rcases hm₁ with hm₁_gin | hm₁_pos <;> rcases hm₂ with hm₂_gin | hm₂_pos
                · exact absurd (hLen1_eq hG_in.1 hm₁_gin (decide_eq_true hf₁)
                    hm₂_gin (decide_eq_true hf₂)) hne
                · rcases List.mem_map.mp hm₂_pos with ⟨t_N, ht_N, rfl⟩
                  have hfN_sub : f_N ⊆ zhTetFinset t_N := by
                    rw [hf_eq, hTetFinset_map, Finset.image_subset_image_iff hInj_ιN] at hf₂
                    exact hf₂
                  intro ⟨hA₁, hA₂⟩
                  exact hG_in.2 t_N ht_N hfN_sub t₁ hm₁_gin hf₁ a b c ⟨hA₂, hA₁⟩
                · rcases List.mem_map.mp hm₁_pos with ⟨t_N, ht_N, rfl⟩
                  have hfN_sub : f_N ⊆ zhTetFinset t_N := by
                    rw [hf_eq, hTetFinset_map, Finset.image_subset_image_iff hInj_ιN] at hf₁
                    exact hf₁
                  exact hG_in.2 t_N ht_N hfN_sub t₂ hm₂_gin hf₂ a b c
                · exact absurd (hLen1_eq (hLen_Npos_eq.trans hN_len1) hm₁_pos (decide_eq_true hf₁)
                    hm₂_pos (decide_eq_true hf₂)) hne
              · have hG_in0 := (hNposFace_Gin f_N hfN_card).2 (fun ⟨_, h⟩ => hnSub_in h)
                have hG_out := (hNposFace_Gout f_N hfN_card).1 ⟨hfN_bdry, hSub_out⟩
                rw [← hf_eq] at hG_in0 hG_out
                have hNil_Gin : T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] :=
                  List.length_eq_zero_iff.mp hG_in0
                have hLen2 : (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
                  rw [hFilt_eq, List.length_append, List.length_append,
                    hG_in0, hLen_Npos_eq, hN_len1, hG_out.1]
                refine ⟨Or.inr hLen2, ⟨fun h1 => by omega, fun h => absurd h hNot_uncut_Rin⟩, ?_⟩
                intro t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ a b c _
                have hm₁ : t₁ ∈ T_Npos ∨ t₁ ∈ T_Gout := by
                  have hm : t₁ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                    List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
                  rw [hFilt_eq, hNil_Gin, List.nil_append, List.mem_append] at hm
                  exact hm.imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
                have hm₂ : t₂ ∈ T_Npos ∨ t₂ ∈ T_Gout := by
                  have hm : t₂ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                    List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
                  rw [hFilt_eq, hNil_Gin, List.nil_append, List.mem_append] at hm
                  exact hm.imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
                rcases hm₁ with hm₁_pos | hm₁_gout <;> rcases hm₂ with hm₂_pos | hm₂_gout
                · exact absurd (hLen1_eq (hLen_Npos_eq.trans hN_len1) hm₁_pos (decide_eq_true hf₁)
                    hm₂_pos (decide_eq_true hf₂)) hne
                · rcases List.mem_map.mp hm₁_pos with ⟨t_N, ht_N, rfl⟩
                  have hfN_sub : f_N ⊆ zhTetFinset t_N := by
                    rw [hf_eq, hTetFinset_map, Finset.image_subset_image_iff hInj_ιN] at hf₁
                    exact hf₁
                  exact hG_out.2 t_N ht_N hfN_sub t₂ hm₂_gout hf₂ a b c
                · rcases List.mem_map.mp hm₂_pos with ⟨t_N, ht_N, rfl⟩
                  have hfN_sub : f_N ⊆ zhTetFinset t_N := by
                    rw [hf_eq, hTetFinset_map, Finset.image_subset_image_iff hInj_ιN] at hf₂
                    exact hf₂
                  intro ⟨hA₁, hA₂⟩
                  exact hG_out.2 t_N ht_N hfN_sub t₁ hm₁_gout hf₁ a b c ⟨hA₂, hA₁⟩
                · exact absurd (hLen1_eq hG_out.1 hm₁_gout (decide_eq_true hf₁)
                    hm₂_gout (decide_eq_true hf₂)) hne
            · 
              have hnBdry : ¬ N_pos.isBdryFace f_N := fun ⟨_, h1⟩ => by omega
              have hG_in0 := (hNposFace_Gin f_N hfN_card).2 (fun ⟨hb, _⟩ => hnBdry hb)
              have hG_out0 := (hNposFace_Gout f_N hfN_card).2 (fun ⟨hb, _⟩ => hnBdry hb)
              rw [← hf_eq] at hG_in0 hG_out0
              have hNil_Gin : T_Gin.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] :=
                List.length_eq_zero_iff.mp hG_in0
              have hNil_Gout : T_Gout.filter (fun t => decide (f ⊆ zhTetFinset t)) = [] :=
                List.length_eq_zero_iff.mp hG_out0
              have hFilt_pos : K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) =
                  T_Npos.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
                rw [hFilt_eq, hNil_Gin, hNil_Gout, List.nil_append, List.append_nil]
              have hLen2 : (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
                rw [hFilt_pos, hLen_Npos_eq, hN_len2]
              refine ⟨Or.inr hLen2, ⟨fun h1 => by omega, fun h => absurd h hNot_uncut_Rin⟩, ?_⟩
              intro t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ a b c _
              have hm₁ : t₁ ∈ T_Npos := by
                have hm : t₁ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                  List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
                rw [hFilt_pos] at hm; exact (List.mem_filter.mp hm).1
              have hm₂ : t₂ ∈ T_Npos := by
                have hm : t₂ ∈ K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                  List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
                rw [hFilt_pos] at hm; exact (List.mem_filter.mp hm).1
              rcases List.mem_map.mp hm₁ with ⟨t_N₁, ht_N₁, rfl⟩
              rcases List.mem_map.mp hm₂ with ⟨t_N₂, ht_N₂, rfl⟩
              have hne_N : t_N₁ ≠ t_N₂ := fun heq => hne (heq ▸ rfl)
              exact hOri_map_no_clash hInj_ιN (hFC1_pos.2.2.1 t_N₁ ht_N₁) hne
                (hFC1_pos.2.2.2.2.2.1 t_N₁ ht_N₁ t_N₂ ht_N₂ hne_N)

  
  have hC5_faces : ∀ f : Finset (Fin K₁'.n), f.card = 3 → (∃ t ∈ K₁'.tets, f ⊆ zhTetFinset t) →
      (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
      (K₁'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 :=
    fun f hc hex => (hFace_master f hc hex).1

  have hC6_orient : ∀ t₁ ∈ K₁'.tets, ∀ t₂ ∈ K₁'.tets, t₁ ≠ t₂ → ∀ a b c : Fin K₁'.n,
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    intro t₁ ht₁ t₂ ht₂ hne a b c ⟨hO₁, hO₂⟩
    obtain ⟨h3, hsub₁⟩ := hOri_sub_and_card3 (hC3_card4 t₁ ht₁) hO₁
    obtain ⟨_, hsub₂⟩ := hOri_sub_and_card3 (hC3_card4 t₂ ht₂) hO₂
    exact (hFace_master {a, b, c} h3 ⟨t₁, ht₁, hsub₁⟩).2.2
      t₁ ht₁ t₂ ht₂ hne hsub₁ hsub₂ a b c rfl ⟨hO₁, hO₂⟩

  
  have hK₁'_bdry_iff : ∀ f : Finset (Fin K₁'.n),
      K₁'.isBdryFace f ↔
        ∃ f_R : Finset (Fin R_in.n),
          R_in.isBdryFace f_R ∧
          (∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = false) ∧
          f = f_R.image φ_Rin := by
    intro f
    constructor
    · rintro ⟨hf_card, hf_len1⟩
      obtain ⟨t, ht, hdec⟩ := hPosFilter_ex hf_len1
      exact (hFace_master f hf_card ⟨t, ht, of_decide_eq_true hdec⟩).2.1.mp hf_len1
    · rintro ⟨f_R, hfR_bdry, hAll_ncut, rfl⟩
      have hf_card : (f_R.image φ_Rin).card = 3 := by
        rw [Finset.card_image_of_injective _ hInj_φRin, hfR_bdry.1]
      obtain ⟨t_R, ht_R, hdecR⟩ := hPosFilter_ex hfR_bdry.2
      have hfR_sub : f_R ⊆ zhTetFinset t_R := of_decide_eq_true hdecR
      have hex_t : ∃ t ∈ K₁'.tets, f_R.image φ_Rin ⊆ zhTetFinset t := by
        refine ⟨pbtcMapTet φ_Rin t_R, ?_, ?_⟩
        · rw [hK₁'_tets_eq]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_map_of_mem ht_R))))
        · rw [hTetFinset_map]; exact Finset.image_subset_image hfR_sub
      exact ⟨hf_card,
        (hFace_master (f_R.image φ_Rin) hf_card hex_t).2.1.mpr ⟨f_R, hfR_bdry, hAll_ncut, rfl⟩⟩

  have hBdry_img_eq : π₁_f '' K₁'.bdryCarrier = K_f.bdryCarrier := by
    rw [← hBdry_Kf_eq]
    ext w
    simp only [Set.mem_image, ZHCombMan3.bdryCarrier, Set.mem_setOf_eq]
    constructor
    · rintro ⟨w₁, ⟨f, hf_bdry, hw₁_f⟩, rfl⟩
      obtain ⟨f_R, hfR_bdry, hAll_ncut, rfl⟩ := (hK₁'_bdry_iff f).mp hf_bdry
      exact ⟨f_R, hfR_bdry, hAll_ncut, w₁, hw₁_f, rfl⟩
    · rintro ⟨f_R, hfR_bdry, hAll_ncut, w₁, hw₁_f, rfl⟩
      exact ⟨w₁, ⟨f_R.image φ_Rin,
        (hK₁'_bdry_iff _).mpr ⟨f_R, hfR_bdry, hAll_ncut, rfl⟩, hw₁_f⟩, rfl⟩

  have hK₁'_bdry_in_B₁ : ∀ f : Finset (Fin N_tot), K₁'.isBdryFace f → (f : Set (Fin N_tot)) ⊆ B₁ := by
    intro f hf x hx
    obtain ⟨f_R, _, hAll_ncut, rfl⟩ := (hK₁'_bdry_iff f).mp hf
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact (hCut_φRin z).1.mp (hAll_ncut z hz)

  
  have hBdryEdge_image_mem : ∀ {a₀ b₀ : ℕ} {φ : Fin a₀ → Fin b₀}
      (hφ : Function.Injective φ) (D₀ : List (Finset (Fin a₀))) (e₀ : Finset (Fin a₀)),
      e₀ ∈ surf2BdryEdges a₀ D₀ →
      e₀.image φ ∈ surf2BdryEdges b₀ (D₀.map (Finset.image φ)) := by
    intro a₀ b₀ φ hφ D₀ e₀ he₀
    simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he₀ ⊢
    rcases he₀ with ⟨⟨he₀_card, f₀, hf₀_mem, he₀_sub⟩, he₀_len1⟩
    refine ⟨⟨?_, f₀.image φ, List.mem_map_of_mem hf₀_mem, Finset.image_subset_image he₀_sub⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hφ, he₀_card]
    · rw [List.filter_map, List.length_map, ← he₀_len1]
      congr 1
      refine List.filter_congr fun g₀ _ => ?_
      simp [Finset.image_subset_image_iff hφ]

  
  obtain ⟨hLinkTrans, hDiskDouble⟩ :=
    hTransDouble K₁' hC1_ne hC2_nodup hC3_card4 hC4_cov hC5_faces

  have hC7_links : ∀ v : Fin K₁'.n,
      let lkTris := (K₁'.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v})
      ((∀ f : Finset (Fin K₁'.n), K₁'.isBdryFace f → v ∉ f) →
        IsClosedCombSurf2 K₁'.n lkTris ∧
        IsSimpleGraphConn (surf2Verts K₁'.n lkTris) lkTris ∧
        ((surf2Verts K₁'.n lkTris).card : ℤ) - ((surf2Edges K₁'.n lkTris).card : ℤ) +
          (lkTris.length : ℤ) = 2) ∧
      ((∃ f : Finset (Fin K₁'.n), K₁'.isBdryFace f ∧ v ∈ f) →
        IsCombDisk2 K₁'.n lkTris ∧
        (∀ e : Finset (Fin K₁'.n),
          e ∈ surf2BdryEdges K₁'.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ K₁'.isBdryFace (insert v e))) ∧
        K₁'.closedStar v ∩ K₁'.bdryCarrier =
          {w : Fin K₁'.n → ℝ | ∃ f : Finset (Fin K₁'.n),
            K₁'.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier K₁'.n f}) := by
    intro v
    rcases hVert_part v with hv1 | hv2 | hv3 | hv4 | hv5
    · 
      have hv_rng : v ∈ Set.range φ_Rin := by rw [hRange_φRin]; exact Or.inl hv1
      rcases hv_rng with ⟨z, rfl⟩
      have hz_ncut : kstIsCut K_f (-u_f) (-c_in_g) z = false := (hCut_φRin z).1.mpr hv1
      have hNil_Gin : T_Gin.filter (fun t => decide (φ_Rin z ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hCardSub_Gin t ht).2.1 (of_decide_eq_true hdec) with hB2 | hB3
        · have := hB₁_val _ hv1; have := hB₂_val _ hB2; omega
        · have := hB₁_val _ hv1; have := hB₃_val _ hB3; omega
      have hNil_Npos : T_Npos.filter (fun t => decide (φ_Rin z ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        have hB3 := hSub_TNpos t ht (of_decide_eq_true hdec)
        have := hB₁_val _ hv1; have := hB₃_val _ hB3; omega
      have hNil_Gout : T_Gout.filter (fun t => decide (φ_Rin z ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hCardSub_Gout t ht).2.1 (of_decide_eq_true hdec) with hB4 | hB3
        · have := hB₁_val _ hv1; have := hB₄_val _ hB4; omega
        · have := hB₁_val _ hv1; have := hB₃_val _ hB3; omega
      have hNil_Rout : T_Rout.filter (fun t => decide (φ_Rin z ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hSub_TRout t ht).1 (of_decide_eq_true hdec) with hB4 | hB5
        · have := hB₁_val _ hv1; have := hB₄_val _ hB4; omega
        · have := hB₁_val _ hv1; have := hB₅_val _ hB5; omega
      have hFilt_v : K₁'.tets.filter (fun t => decide (φ_Rin z ∈ zhTetFinset t)) =
          (R_in.tets.filter (fun t₀ => decide (z ∈ zhTetFinset t₀))).map (pbtcMapTet φ_Rin) := by
        rw [hK₁'_tets_eq]
        simp only [List.filter_append, hNil_Gin, hNil_Npos, hNil_Gout, hNil_Rout, List.append_nil]
        exact hFilt_map_mem hInj_φRin R_in.tets z
      refine hLinkTrans R_in z φ_Rin hFC1_Rin hInj_φRin (by rw [hFilt_v]) ?_ ?_
      · intro f₀ hf₀ hzf₀
        rcases hCut_ing_bdry_dich f₀ hf₀ with hAll_true | ⟨hAll_false, _⟩
        · have := hAll_true z hzf₀; rw [hz_ncut] at this; contradiction
        · exact (hK₁'_bdry_iff _).mpr ⟨f₀, hf₀, hAll_false, rfl⟩
      · intro _ f hf
        obtain ⟨f_R, hfR_bdry, _, rfl⟩ := (hK₁'_bdry_iff f).mp hf
        exact ⟨f_R, hfR_bdry, rfl⟩

    · 
      have hv_not_bdry : ∀ f : Finset (Fin K₁'.n), K₁'.isBdryFace f → v ∉ f := by
        intro f hf hvf
        have hvB₁ := hK₁'_bdry_in_B₁ f hf hvf
        have := hB₁_val v hvB₁; have := hB₂_val v hv2; omega
      refine ⟨fun _ => ?_, fun ⟨f, hf, hvf⟩ => absurd hvf (hv_not_bdry f hf)⟩
      rcases hv2 with ⟨e, rfl⟩
      have hv_rng : inGuardIn e ∈ Set.range φ_Rin := by rw [hRange_φRin]; exact Or.inr ⟨e, rfl⟩
      obtain ⟨z, hz_eq⟩ := hv_rng
      have hNil_Npos : T_Npos.filter (fun t => decide (inGuardIn e ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        have hB3 := hSub_TNpos t ht (of_decide_eq_true hdec)
        have := hB₂_val (inGuardIn e) ⟨e, rfl⟩; have := hB₃_val (inGuardIn e) hB3; omega
      have hNil_Gout : T_Gout.filter (fun t => decide (inGuardIn e ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hCardSub_Gout t ht).2.1 (of_decide_eq_true hdec) with hB4 | hB3
        · have := hB₂_val (inGuardIn e) ⟨e, rfl⟩; have := hB₄_val (inGuardIn e) hB4; omega
        · have := hB₂_val (inGuardIn e) ⟨e, rfl⟩; have := hB₃_val (inGuardIn e) hB3; omega
      have hNil_Rout : T_Rout.filter (fun t => decide (inGuardIn e ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hSub_TRout t ht).1 (of_decide_eq_true hdec) with hB4 | hB5
        · have := hB₂_val (inGuardIn e) ⟨e, rfl⟩; have := hB₄_val (inGuardIn e) hB4; omega
        · have := hB₂_val (inGuardIn e) ⟨e, rfl⟩; have := hB₅_val (inGuardIn e) hB5; omega
      let lk_Rin_z := (R_in.tets.filter (fun t₀ => decide (z ∈ zhTetFinset t₀))).map
        (fun t₀ => zhTetFinset t₀ \ {z})
      let D₁ := lk_Rin_z.map (Finset.image φ_Rin)
      let D₂ := (T_Gin.filter (fun t => decide (inGuardIn e ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {inGuardIn e})
      have hLk_eq : (K₁'.tets.filter (fun t => decide (inGuardIn e ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {inGuardIn e}) = D₁ ++ D₂ := by
        rw [hK₁'_tets_eq]
        simp only [List.filter_append, hNil_Npos, hNil_Gout, hNil_Rout, List.append_nil,
          List.map_append]
        congr 1
        rw [← hz_eq]
        exact hLkMap_eq hInj_φRin R_in.tets z
      have hz_bdry_ex : ∀ e' : Fin (kstCutEdges K_f u_f c_in_b).length,
          ∀ z' : Fin R_in.n, φ_Rin z' = inGuardIn e' →
          ∃ f_R : Finset (Fin R_in.n), R_in.isBdryFace f_R ∧ z' ∈ f_R := by
        intro e' z' hz'
        obtain ⟨tp, htp_mem, he'_tp⟩ := hSec_cov_in e'
        let f_G : Finset (Fin N_tot) :=
          {inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2}
        have hfG_sub : (f_G : Set (Fin N_tot)) ⊆ B₂ := by
          intro x hx
          simp only [f_G, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
        obtain ⟨f_R, hfR_bdry, hfG_eq⟩ := (hRin_guard_iff f_G hfG_sub).mpr ⟨tp, htp_mem, rfl⟩
        refine ⟨f_R, hfR_bdry, ?_⟩
        have hm : φ_Rin z' ∈ f_R.image φ_Rin := by
          rw [← hfG_eq, hz']
          simp only [Finset.mem_insert, Finset.mem_singleton] at he'_tp
          rcases he'_tp with rfl | rfl | rfl <;>
            simp only [f_G, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        rcases Finset.mem_image.mp hm with ⟨w, hw, hweq⟩
        exact hInj_φRin hweq ▸ hw
      have hz_bdry : ∃ f_R : Finset (Fin R_in.n), R_in.isBdryFace f_R ∧ z ∈ f_R :=
        hz_bdry_ex e z hz_eq
      obtain ⟨hDisk_Rin, hBdryE_Rin, hStarBdry_Rin⟩ := (hFC1_Rin.2.2.2.2.2.2 z).2 hz_bdry
      have hDisk_D₁ : IsCombDisk2 K₁'.n D₁ := hDisk_img φ_Rin lk_Rin_z hInj_φRin hDisk_Rin
      refine hDiskDouble (inGuardIn e) D₁ D₂ hv_not_bdry (by rw [hLk_eq]) hDisk_D₁ ?_
        (hGuardHalf_in e)
      intro x hx
      simp only [Finset.mem_inter, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨⟨f₁, hf₁_D₁, hx_f₁⟩, ⟨f₂, hf₂_D₂, hx_f₂⟩⟩
      rcases List.mem_map.mp hf₁_D₁ with ⟨f₀, hf₀_lk, rfl⟩
      rcases Finset.mem_image.mp hx_f₁ with ⟨y, hy_f₀, rfl⟩
      rcases List.mem_map.mp hf₀_lk with ⟨t_R, ht_R_filt, hf₀_eq⟩
      rcases List.mem_filter.mp ht_R_filt with ⟨ht_R, hz_tR_dec⟩
      have hz_tR : z ∈ zhTetFinset t_R := of_decide_eq_true hz_tR_dec
      rw [← hf₀_eq, Finset.mem_sdiff, Finset.mem_singleton] at hy_f₀
      rcases hy_f₀ with ⟨hy_tR, hy_ne_z⟩
      rcases List.mem_map.mp hf₂_D₂ with ⟨t_G, ht_G_filt, rfl⟩
      have ht_G : t_G ∈ T_Gin := (List.mem_filter.mp ht_G_filt).1
      have hx_tG : φ_Rin y ∈ zhTetFinset t_G := (Finset.mem_sdiff.mp hx_f₂).1
      have hy_B₂ : φ_Rin y ∈ B₂ := by
        have h12 : φ_Rin y ∈ B₁ ∪ B₂ := by rw [← hRange_φRin]; exact ⟨y, rfl⟩
        rcases h12 with hB1 | hB2
        · exfalso
          rcases (hCardSub_Gin t_G ht_G).2.1 hx_tG with hB2' | hB3'
          · have := hB₁_val _ hB1; have := hB₂_val _ hB2'; omega
          · have := hB₁_val _ hB1; have := hB₃_val _ hB3'; omega
        · exact hB2
      rcases hy_B₂ with ⟨e_y, he_y⟩
      obtain ⟨f_Ry, hfRy_bdry, hy_fRy⟩ := hz_bdry_ex e_y y he_y.symm
      have hw_star_bdry : Pi.single y (1 : ℝ) ∈ R_in.closedStar z ∩ R_in.bdryCarrier :=
        ⟨⟨t_R, ht_R, hz_tR, hSingle_mem hy_tR⟩, ⟨f_Ry, hfRy_bdry, hSingle_mem hy_fRy⟩⟩
      rw [hStarBdry_Rin] at hw_star_bdry
      obtain ⟨f_R, hfR_bdry, hz_fR, hy_mem_carr⟩ := hw_star_bdry
      have hy_fR : y ∈ f_R := hSingle_in_iff hy_mem_carr
      let e₀ : Finset (Fin R_in.n) := f_R \ {z}
      have he₀_card : e₀.card = 2 := by
        dsimp [e₀]
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hz_fR, hfR_bdry.1]
      have hz_not_e₀ : z ∉ e₀ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton.mpr rfl)
      have hins_e₀ : insert z e₀ = f_R := by
        dsimp [e₀]; ext u; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hu, _⟩) <;> assumption
        · intro hu; exact if huz : u = z then Or.inl huz else Or.inr ⟨hu, huz⟩
      have he₀_bdry : e₀ ∈ surf2BdryEdges R_in.n lk_Rin_z :=
        (hBdryE_Rin e₀).mpr ⟨he₀_card, hz_not_e₀, hins_e₀.symm ▸ hfR_bdry⟩
      exact ⟨e₀.image φ_Rin, hBdryEdge_image_mem hInj_φRin lk_Rin_z e₀ he₀_bdry,
        Finset.mem_image_of_mem _
          (Finset.mem_sdiff.mpr ⟨hy_fR, fun h => hy_ne_z (Finset.mem_singleton.mp h)⟩)⟩

    · 
      rcases hv3 with ⟨u, rfl⟩
      have hv_not_bdry : ∀ f : Finset (Fin K₁'.n), K₁'.isBdryFace f → ι_N u ∉ f := by
        intro f hf hvf
        have hvB₁ := hK₁'_bdry_in_B₁ f hf hvf
        have := hB₁_val (ι_N u) hvB₁; have := hB₃_val (ι_N u) ⟨u, rfl⟩; omega
      have hNil_Rin : T_Rin.filter (fun t => decide (ι_N u ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hSub_TRin t ht).1 (of_decide_eq_true hdec) with hB1 | hB2
        · have := hB₁_val (ι_N u) hB1; have := hB₃_val (ι_N u) ⟨u, rfl⟩; omega
        · have := hB₂_val (ι_N u) hB2; have := hB₃_val (ι_N u) ⟨u, rfl⟩; omega
      have hNil_Rout : T_Rout.filter (fun t => decide (ι_N u ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hSub_TRout t ht).1 (of_decide_eq_true hdec) with hB4 | hB5
        · have := hB₃_val (ι_N u) ⟨u, rfl⟩; have := hB₄_val (ι_N u) hB4; omega
        · have := hB₃_val (ι_N u) ⟨u, rfl⟩; have := hB₅_val (ι_N u) hB5; omega
      by_cases hu_bdry : ∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N
      · 
        refine ⟨fun _ => ?_, fun ⟨f, hf, hvf⟩ => absurd hvf (hv_not_bdry f hf)⟩
        obtain ⟨f_N₀, hf_N₀, hu_fN₀⟩ := hu_bdry
        have hu_carr_bdry : Pi.single u (1 : ℝ) ∈ N_pos.bdryCarrier :=
          ⟨f_N₀, hf_N₀, hSingle_mem hu_fN₀⟩
        have hπu_bdry : π_pos (Pi.single u 1) ∈ B_in_raw ∪ B_out_raw := by
          rw [hUnion_B_raw]; exact (hSubdiv_bdry_vert u).mp hu_carr_bdry
        obtain ⟨hDisk_Npos, hBdryE_Npos, hStarBdry_Npos⟩ :=
          (hFC1_pos.2.2.2.2.2.2 u).2 ⟨f_N₀, hf_N₀, hu_fN₀⟩
        let lk_Npos_u := (N_pos.tets.filter (fun t₀ => decide (u ∈ zhTetFinset t₀))).map
          (fun t₀ => zhTetFinset t₀ \ {u})
        let D₁ := lk_Npos_u.map (Finset.image ι_N)
        have hDisk_D₁ : IsCombDisk2 K₁'.n D₁ := hDisk_img ι_N lk_Npos_u hInj_ιN hDisk_Npos
        rcases hπu_bdry with hπu_in | hπu_out
        · 
          have hNil_Gout : T_Gout.filter (fun t => decide (ι_N u ∈ zhTetFinset t)) = [] := by
            refine hFilt_eq_nil _ _ fun t ht hdec => ?_
            have hπu_out := (hVertBdry_Gout t ht u (of_decide_eq_true hdec)).2
            exact Set.disjoint_left.mp hDisj_B_raw hπu_in hπu_out
          let D₂ := (T_Gin.filter (fun t => decide (ι_N u ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {ι_N u})
          have hLk_eq : (K₁'.tets.filter (fun t => decide (ι_N u ∈ zhTetFinset t))).map
              (fun t => zhTetFinset t \ {ι_N u}) = D₂ ++ D₁ := by
            rw [hK₁'_tets_eq]
            simp only [List.filter_append, hNil_Rin, hNil_Gout, hNil_Rout,
              List.nil_append, List.append_nil, List.map_append]
            congr 1
            exact hLkMap_eq hInj_ιN N_pos.tets u
          have hPerm : List.Perm
              ((K₁'.tets.filter (fun t => decide (ι_N u ∈ zhTetFinset t))).map
                (fun t => zhTetFinset t \ {ι_N u}))
              (D₁ ++ D₂) := by
            rw [hLk_eq]; exact List.perm_append_comm
          refine hDiskDouble (ι_N u) D₁ D₂ hv_not_bdry hPerm hDisk_D₁ ?_
            (hBoxHalf_in u ⟨f_N₀, hf_N₀, hu_fN₀⟩ hπu_in)
          intro x hx
          simp only [Finset.mem_inter, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
            at hx ⊢
          rcases hx with ⟨⟨f₁, hf₁_D₁, hx_f₁⟩, ⟨f₂, hf₂_D₂, hx_f₂⟩⟩
          rcases List.mem_map.mp hf₁_D₁ with ⟨f₀, hf₀_lk, rfl⟩
          rcases Finset.mem_image.mp hx_f₁ with ⟨y, hy_f₀, rfl⟩
          rcases List.mem_map.mp hf₀_lk with ⟨t_N, ht_N_filt, hf₀_eq⟩
          rcases List.mem_filter.mp ht_N_filt with ⟨ht_N, hu_tN_dec⟩
          have hu_tN : u ∈ zhTetFinset t_N := of_decide_eq_true hu_tN_dec
          rw [← hf₀_eq, Finset.mem_sdiff, Finset.mem_singleton] at hy_f₀
          rcases hy_f₀ with ⟨hy_tN, hy_ne_u⟩
          rcases List.mem_map.mp hf₂_D₂ with ⟨t_G, ht_G_filt, rfl⟩
          have ht_G : t_G ∈ T_Gin := (List.mem_filter.mp ht_G_filt).1
          have hx_tG : ι_N y ∈ zhTetFinset t_G := (Finset.mem_sdiff.mp hx_f₂).1
          obtain ⟨⟨f_Ny, hfNy_bdry, hy_fNy⟩, _⟩ := hVertBdry_Gin t_G ht_G y hx_tG
          have hw_star_bdry : Pi.single y (1 : ℝ) ∈ N_pos.closedStar u ∩ N_pos.bdryCarrier :=
            ⟨⟨t_N, ht_N, hu_tN, hSingle_mem hy_tN⟩, ⟨f_Ny, hfNy_bdry, hSingle_mem hy_fNy⟩⟩
          rw [hStarBdry_Npos] at hw_star_bdry
          obtain ⟨f_N, hfN_bdry, hu_fN, hy_mem_carr⟩ := hw_star_bdry
          have hy_fN : y ∈ f_N := hSingle_in_iff hy_mem_carr
          let e₀ : Finset (Fin N_pos.n) := f_N \ {u}
          have he₀_card : e₀.card = 2 := by
            dsimp [e₀]
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu_fN, hfN_bdry.1]
          have hu_not_e₀ : u ∉ e₀ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton.mpr rfl)
          have hins_e₀ : insert u e₀ = f_N := by
            dsimp [e₀]; ext q; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨hq, _⟩) <;> assumption
            · intro hq; exact if hqu : q = u then Or.inl hqu else Or.inr ⟨hq, hqu⟩
          have he₀_bdry : e₀ ∈ surf2BdryEdges N_pos.n lk_Npos_u :=
            (hBdryE_Npos e₀).mpr ⟨he₀_card, hu_not_e₀, hins_e₀.symm ▸ hfN_bdry⟩
          exact ⟨e₀.image ι_N, hBdryEdge_image_mem hInj_ιN lk_Npos_u e₀ he₀_bdry,
            Finset.mem_image_of_mem _
              (Finset.mem_sdiff.mpr ⟨hy_fN, fun h => hy_ne_u (Finset.mem_singleton.mp h)⟩)⟩
        · 
          have hNil_Gin : T_Gin.filter (fun t => decide (ι_N u ∈ zhTetFinset t)) = [] := by
            refine hFilt_eq_nil _ _ fun t ht hdec => ?_
            have hπu_in := (hVertBdry_Gin t ht u (of_decide_eq_true hdec)).2
            exact Set.disjoint_left.mp hDisj_B_raw hπu_in hπu_out
          let D₂ := (T_Gout.filter (fun t => decide (ι_N u ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {ι_N u})
          have hLk_eq : (K₁'.tets.filter (fun t => decide (ι_N u ∈ zhTetFinset t))).map
              (fun t => zhTetFinset t \ {ι_N u}) = D₁ ++ D₂ := by
            rw [hK₁'_tets_eq]
            simp only [List.filter_append, hNil_Rin, hNil_Gin, hNil_Rout,
              List.nil_append, List.append_nil, List.map_append]
            congr 1
            exact hLkMap_eq hInj_ιN N_pos.tets u
          refine hDiskDouble (ι_N u) D₁ D₂ hv_not_bdry (by rw [hLk_eq]) hDisk_D₁ ?_
            (hBoxHalf_out u ⟨f_N₀, hf_N₀, hu_fN₀⟩ hπu_out)
          intro x hx
          simp only [Finset.mem_inter, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
            at hx ⊢
          rcases hx with ⟨⟨f₁, hf₁_D₁, hx_f₁⟩, ⟨f₂, hf₂_D₂, hx_f₂⟩⟩
          rcases List.mem_map.mp hf₁_D₁ with ⟨f₀, hf₀_lk, rfl⟩
          rcases Finset.mem_image.mp hx_f₁ with ⟨y, hy_f₀, rfl⟩
          rcases List.mem_map.mp hf₀_lk with ⟨t_N, ht_N_filt, hf₀_eq⟩
          rcases List.mem_filter.mp ht_N_filt with ⟨ht_N, hu_tN_dec⟩
          have hu_tN : u ∈ zhTetFinset t_N := of_decide_eq_true hu_tN_dec
          rw [← hf₀_eq, Finset.mem_sdiff, Finset.mem_singleton] at hy_f₀
          rcases hy_f₀ with ⟨hy_tN, hy_ne_u⟩
          rcases List.mem_map.mp hf₂_D₂ with ⟨t_G, ht_G_filt, rfl⟩
          have ht_G : t_G ∈ T_Gout := (List.mem_filter.mp ht_G_filt).1
          have hx_tG : ι_N y ∈ zhTetFinset t_G := (Finset.mem_sdiff.mp hx_f₂).1
          obtain ⟨⟨f_Ny, hfNy_bdry, hy_fNy⟩, _⟩ := hVertBdry_Gout t_G ht_G y hx_tG
          have hw_star_bdry : Pi.single y (1 : ℝ) ∈ N_pos.closedStar u ∩ N_pos.bdryCarrier :=
            ⟨⟨t_N, ht_N, hu_tN, hSingle_mem hy_tN⟩, ⟨f_Ny, hfNy_bdry, hSingle_mem hy_fNy⟩⟩
          rw [hStarBdry_Npos] at hw_star_bdry
          obtain ⟨f_N, hfN_bdry, hu_fN, hy_mem_carr⟩ := hw_star_bdry
          have hy_fN : y ∈ f_N := hSingle_in_iff hy_mem_carr
          let e₀ : Finset (Fin N_pos.n) := f_N \ {u}
          have he₀_card : e₀.card = 2 := by
            dsimp [e₀]
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu_fN, hfN_bdry.1]
          have hu_not_e₀ : u ∉ e₀ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton.mpr rfl)
          have hins_e₀ : insert u e₀ = f_N := by
            dsimp [e₀]; ext q; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨hq, _⟩) <;> assumption
            · intro hq; exact if hqu : q = u then Or.inl hqu else Or.inr ⟨hq, hqu⟩
          have he₀_bdry : e₀ ∈ surf2BdryEdges N_pos.n lk_Npos_u :=
            (hBdryE_Npos e₀).mpr ⟨he₀_card, hu_not_e₀, hins_e₀.symm ▸ hfN_bdry⟩
          exact ⟨e₀.image ι_N, hBdryEdge_image_mem hInj_ιN lk_Npos_u e₀ he₀_bdry,
            Finset.mem_image_of_mem _
              (Finset.mem_sdiff.mpr ⟨hy_fN, fun h => hy_ne_u (Finset.mem_singleton.mp h)⟩)⟩
      · 
        have hNil_Gin : T_Gin.filter (fun t => decide (ι_N u ∈ zhTetFinset t)) = [] := by
          refine hFilt_eq_nil _ _ fun t ht hdec => ?_
          exact hu_bdry (hVertBdry_Gin t ht u (of_decide_eq_true hdec)).1
        have hNil_Gout : T_Gout.filter (fun t => decide (ι_N u ∈ zhTetFinset t)) = [] := by
          refine hFilt_eq_nil _ _ fun t ht hdec => ?_
          exact hu_bdry (hVertBdry_Gout t ht u (of_decide_eq_true hdec)).1
        have hFilt_v : K₁'.tets.filter (fun t => decide (ι_N u ∈ zhTetFinset t)) =
            (N_pos.tets.filter (fun t₀ => decide (u ∈ zhTetFinset t₀))).map (pbtcMapTet ι_N) := by
          rw [hK₁'_tets_eq]
          simp only [List.filter_append, hNil_Rin, hNil_Gin, hNil_Gout, hNil_Rout,
            List.nil_append, List.append_nil]
          exact hFilt_map_mem hInj_ιN N_pos.tets u
        refine hLinkTrans N_pos u ι_N hFC1_pos hInj_ιN (by rw [hFilt_v]) ?_ ?_
        · intro f₀ hf₀ huf₀; exact absurd ⟨f₀, hf₀, huf₀⟩ hu_bdry
        · rintro ⟨f, hf, hvf⟩; exact absurd hvf (hv_not_bdry f hf)

    · 
      have hv_not_bdry : ∀ f : Finset (Fin K₁'.n), K₁'.isBdryFace f → v ∉ f := by
        intro f hf hvf
        have hvB₁ := hK₁'_bdry_in_B₁ f hf hvf
        have := hB₁_val v hvB₁; have := hB₄_val v hv4; omega
      refine ⟨fun _ => ?_, fun ⟨f, hf, hvf⟩ => absurd hvf (hv_not_bdry f hf)⟩
      rcases hv4 with ⟨e, rfl⟩
      have hv_rng : inGuardOut e ∈ Set.range φ_Rout := by rw [hRange_φRout]; exact Or.inl ⟨e, rfl⟩
      obtain ⟨z, hz_eq⟩ := hv_rng
      have hNil_Rin : T_Rin.filter (fun t => decide (inGuardOut e ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hSub_TRin t ht).1 (of_decide_eq_true hdec) with hB1 | hB2
        · have := hB₁_val (inGuardOut e) hB1; have := hB₄_val (inGuardOut e) ⟨e, rfl⟩; omega
        · have := hB₂_val (inGuardOut e) hB2; have := hB₄_val (inGuardOut e) ⟨e, rfl⟩; omega
      have hNil_Gin : T_Gin.filter (fun t => decide (inGuardOut e ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hCardSub_Gin t ht).2.1 (of_decide_eq_true hdec) with hB2 | hB3
        · have := hB₂_val (inGuardOut e) hB2; have := hB₄_val (inGuardOut e) ⟨e, rfl⟩; omega
        · have := hB₃_val (inGuardOut e) hB3; have := hB₄_val (inGuardOut e) ⟨e, rfl⟩; omega
      have hNil_Npos : T_Npos.filter (fun t => decide (inGuardOut e ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        have hB3 := hSub_TNpos t ht (of_decide_eq_true hdec)
        have := hB₃_val (inGuardOut e) hB3; have := hB₄_val (inGuardOut e) ⟨e, rfl⟩; omega
      let lk_Rout_z := (R_out.tets.filter (fun t₀ => decide (z ∈ zhTetFinset t₀))).map
        (fun t₀ => zhTetFinset t₀ \ {z})
      let D₁ := lk_Rout_z.map (Finset.image φ_Rout)
      let D₂ := (T_Gout.filter (fun t => decide (inGuardOut e ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {inGuardOut e})
      have hLk_eq : (K₁'.tets.filter (fun t => decide (inGuardOut e ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {inGuardOut e}) = D₂ ++ D₁ := by
        rw [hK₁'_tets_eq]
        simp only [List.filter_append, hNil_Rin, hNil_Gin, hNil_Npos, List.nil_append,
          List.map_append]
        congr 1
        rw [← hz_eq]
        exact hLkMap_eq hInj_φRout R_out.tets z
      have hPerm : List.Perm
          ((K₁'.tets.filter (fun t => decide (inGuardOut e ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {inGuardOut e}))
          (D₁ ++ D₂) := by
        rw [hLk_eq]; exact List.perm_append_comm
      have hz_bdry_ex : ∀ e' : Fin (kstCutEdges K_f u_f c_out_b).length,
          ∀ z' : Fin R_out.n, φ_Rout z' = inGuardOut e' →
          ∃ f_R : Finset (Fin R_out.n), R_out.isBdryFace f_R ∧ z' ∈ f_R := by
        intro e' z' hz'
        obtain ⟨tp, htp_mem, he'_tp⟩ := hSec_cov_out e'
        let f_G : Finset (Fin N_tot) :=
          {inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2}
        have hfG_sub : (f_G : Set (Fin N_tot)) ⊆ B₄ := by
          intro x hx
          simp only [f_G, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
        obtain ⟨f_R, hfR_bdry, hfG_eq⟩ := (hRout_guard_iff f_G hfG_sub).mpr ⟨tp, htp_mem, rfl⟩
        refine ⟨f_R, hfR_bdry, ?_⟩
        have hm : φ_Rout z' ∈ f_R.image φ_Rout := by
          rw [← hfG_eq, hz']
          simp only [Finset.mem_insert, Finset.mem_singleton] at he'_tp
          rcases he'_tp with rfl | rfl | rfl <;>
            simp only [f_G, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        rcases Finset.mem_image.mp hm with ⟨w, hw, hweq⟩
        exact hInj_φRout hweq ▸ hw
      have hz_bdry : ∃ f_R : Finset (Fin R_out.n), R_out.isBdryFace f_R ∧ z ∈ f_R :=
        hz_bdry_ex e z hz_eq
      obtain ⟨hDisk_Rout, hBdryE_Rout, hStarBdry_Rout⟩ := (hFC1_Rout.2.2.2.2.2.2 z).2 hz_bdry
      have hDisk_D₁ : IsCombDisk2 K₁'.n D₁ := hDisk_img φ_Rout lk_Rout_z hInj_φRout hDisk_Rout
      refine hDiskDouble (inGuardOut e) D₁ D₂ hv_not_bdry hPerm hDisk_D₁ ?_
        (hGuardHalf_out e)
      intro x hx
      simp only [Finset.mem_inter, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨⟨f₁, hf₁_D₁, hx_f₁⟩, ⟨f₂, hf₂_D₂, hx_f₂⟩⟩
      rcases List.mem_map.mp hf₁_D₁ with ⟨f₀, hf₀_lk, rfl⟩
      rcases Finset.mem_image.mp hx_f₁ with ⟨y, hy_f₀, rfl⟩
      rcases List.mem_map.mp hf₀_lk with ⟨t_R, ht_R_filt, hf₀_eq⟩
      rcases List.mem_filter.mp ht_R_filt with ⟨ht_R, hz_tR_dec⟩
      have hz_tR : z ∈ zhTetFinset t_R := of_decide_eq_true hz_tR_dec
      rw [← hf₀_eq, Finset.mem_sdiff, Finset.mem_singleton] at hy_f₀
      rcases hy_f₀ with ⟨hy_tR, hy_ne_z⟩
      rcases List.mem_map.mp hf₂_D₂ with ⟨t_G, ht_G_filt, rfl⟩
      have ht_G : t_G ∈ T_Gout := (List.mem_filter.mp ht_G_filt).1
      have hx_tG : φ_Rout y ∈ zhTetFinset t_G := (Finset.mem_sdiff.mp hx_f₂).1
      have hy_B₄ : φ_Rout y ∈ B₄ := by
        have h45 : φ_Rout y ∈ B₄ ∪ B₅ := by rw [← hRange_φRout]; exact ⟨y, rfl⟩
        rcases h45 with hB4 | hB5
        · exact hB4
        · exfalso
          rcases (hCardSub_Gout t_G ht_G).2.1 hx_tG with hB4' | hB3'
          · have := hB₄_val _ hB4'; have := hB₅_val _ hB5; omega
          · have := hB₃_val _ hB3'; have := hB₅_val _ hB5; omega
      rcases hy_B₄ with ⟨e_y, he_y⟩
      obtain ⟨f_Ry, hfRy_bdry, hy_fRy⟩ := hz_bdry_ex e_y y he_y.symm
      have hw_star_bdry : Pi.single y (1 : ℝ) ∈ R_out.closedStar z ∩ R_out.bdryCarrier :=
        ⟨⟨t_R, ht_R, hz_tR, hSingle_mem hy_tR⟩, ⟨f_Ry, hfRy_bdry, hSingle_mem hy_fRy⟩⟩
      rw [hStarBdry_Rout] at hw_star_bdry
      obtain ⟨f_R, hfR_bdry, hz_fR, hy_mem_carr⟩ := hw_star_bdry
      have hy_fR : y ∈ f_R := hSingle_in_iff hy_mem_carr
      let e₀ : Finset (Fin R_out.n) := f_R \ {z}
      have he₀_card : e₀.card = 2 := by
        dsimp [e₀]
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hz_fR, hfR_bdry.1]
      have hz_not_e₀ : z ∉ e₀ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton.mpr rfl)
      have hins_e₀ : insert z e₀ = f_R := by
        dsimp [e₀]; ext u; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hu, _⟩) <;> assumption
        · intro hu; exact if huz : u = z then Or.inl huz else Or.inr ⟨hu, huz⟩
      have he₀_bdry : e₀ ∈ surf2BdryEdges R_out.n lk_Rout_z :=
        (hBdryE_Rout e₀).mpr ⟨he₀_card, hz_not_e₀, hins_e₀.symm ▸ hfR_bdry⟩
      exact ⟨e₀.image φ_Rout, hBdryEdge_image_mem hInj_φRout lk_Rout_z e₀ he₀_bdry,
        Finset.mem_image_of_mem _
          (Finset.mem_sdiff.mpr ⟨hy_fR, fun h => hy_ne_z (Finset.mem_singleton.mp h)⟩)⟩

    · 
      have hv_rng : v ∈ Set.range φ_Rout := by rw [hRange_φRout]; exact Or.inr hv5
      rcases hv_rng with ⟨z, rfl⟩
      have hz_ncut : kstIsCut K_f u_f c_out_g z = false := (hCut_φRout z).1.mpr hv5
      have hv_not_bdry : ∀ f : Finset (Fin K₁'.n), K₁'.isBdryFace f → φ_Rout z ∉ f := by
        intro f hf hvf
        have hvB₁ := hK₁'_bdry_in_B₁ f hf hvf
        have := hB₁_val _ hvB₁; have := hB₅_val _ hv5; omega
      have hNil_Rin : T_Rin.filter (fun t => decide (φ_Rout z ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hSub_TRin t ht).1 (of_decide_eq_true hdec) with hB1 | hB2
        · have := hB₁_val _ hB1; have := hB₅_val _ hv5; omega
        · have := hB₂_val _ hB2; have := hB₅_val _ hv5; omega
      have hNil_Gin : T_Gin.filter (fun t => decide (φ_Rout z ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hCardSub_Gin t ht).2.1 (of_decide_eq_true hdec) with hB2 | hB3
        · have := hB₂_val _ hB2; have := hB₅_val _ hv5; omega
        · have := hB₃_val _ hB3; have := hB₅_val _ hv5; omega
      have hNil_Npos : T_Npos.filter (fun t => decide (φ_Rout z ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        have hB3 := hSub_TNpos t ht (of_decide_eq_true hdec)
        have := hB₃_val _ hB3; have := hB₅_val _ hv5; omega
      have hNil_Gout : T_Gout.filter (fun t => decide (φ_Rout z ∈ zhTetFinset t)) = [] := by
        refine hFilt_eq_nil _ _ fun t ht hdec => ?_
        rcases (hCardSub_Gout t ht).2.1 (of_decide_eq_true hdec) with hB4 | hB3
        · have := hB₄_val _ hB4; have := hB₅_val _ hv5; omega
        · have := hB₃_val _ hB3; have := hB₅_val _ hv5; omega
      have hFilt_v : K₁'.tets.filter (fun t => decide (φ_Rout z ∈ zhTetFinset t)) =
          (R_out.tets.filter (fun t₀ => decide (z ∈ zhTetFinset t₀))).map (pbtcMapTet φ_Rout) := by
        rw [hK₁'_tets_eq]
        simp only [List.filter_append, hNil_Rin, hNil_Gin, hNil_Npos, hNil_Gout, List.nil_append]
        exact hFilt_map_mem hInj_φRout R_out.tets z
      refine hLinkTrans R_out z φ_Rout hFC1_Rout hInj_φRout (by rw [hFilt_v]) ?_ ?_
      · intro f₀ hf₀ hzf₀
        have hz_cut := hRout_bdry_cut f₀ hf₀ z hzf₀
        rw [hz_ncut] at hz_cut; contradiction
      · rintro ⟨f, hf, hvf⟩
        exact absurd hvf (hv_not_bdry f hf)

  exact ⟨⟨hC1_ne, hC2_nodup, hC3_card4, hC4_cov, hC5_faces, hC6_orient, hC7_links⟩,
    hBdry_img_eq⟩


theorem pecs_four_level_guard_slice_and_resplice : ∀ (K_f : ZHCombMan3)
      (Q_f : List (Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n))
      (t₀_f : Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n)
      (ψ_f : R3 → (Fin K_f.n → ℝ))
      (φ_f : (Fin K_f.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (Φ_f : (Fin K_f.n → ℝ) → Torus3)
      (u_f : Fin K_f.n → ℝ),
      IsZHOrientablePLMan3 K_f →
      IsPBTCValidBuffer K_f Q_f t₀_f ψ_f φ_f A_t0 →
      ContinuousOn Φ_f K_f.carrier →
      Set.InjOn Φ_f K_f.carrier →
      Φ_f '' K_f.bdryCarrier ⊆ pbtcOpenPuncture3 (1 / 16) \ punctureBox3 (3 / 64) →
      (pbtcOpenPuncture3 (1 / 16))ᶜ ⊆ Φ_f '' (K_f.carrier \ K_f.bdryCarrier) →
      (∀ t ∈ Q_f, ∀ w ∈ zhSimplexCarrier K_f.n (zhTetFinset t),
        Φ_f w ∉ pbtcOpenPuncture3 (1 / 4)) →
      (∀ v : Fin K_f.n, u_f v = pecsPunctureDist (Φ_f (Pi.single v 1))) →
      (∀ t ∈ K_f.tets,
        (∃ t_q ∈ Q_f, ∃ v_q ∈ zhTetFinset t_q, v_q ∈ zhTetFinset t) →
        ∀ w ∈ zhSimplexCarrier K_f.n (zhTetFinset t),
          15 / 64 < pecsPunctureDist (Φ_f w)) →
      (∀ t ∈ K_f.tets,
        (∃ w₀ ∈ zhSimplexCarrier K_f.n (zhTetFinset t),
          pecsPunctureDist (Φ_f w₀) ≤ 15 / 64) →
        ∀ w₁ ∈ zhSimplexCarrier K_f.n (zhTetFinset t),
          ∀ w₂ ∈ zhSimplexCarrier K_f.n (zhTetFinset t),
            |pecsPunctureDist (Φ_f w₁) - pecsPunctureDist (Φ_f w₂)| < 1 / 512) →
      ∃ (N_raw : ZHCombMan3)
        (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
        (B_in_raw B_out_raw : Set (Fin N_raw.n → ℝ))
        (c_in_box c_out_box : ℝ),
        c_in_box ∈ Set.Ioo (5 / 64 : ℝ) (11 / 128) ∧
        c_out_box ∈ Set.Ioo (12 / 64 : ℝ) (25 / 128) ∧
        IsZHOrientablePLMan3 N_raw ∧
        Set.InjOn π_raw N_raw.carrier ∧
        π_raw '' N_raw.carrier ⊆ K_f.carrier \ K_f.bdryCarrier ∧
        π_raw '' N_raw.carrier =
          {w ∈ K_f.carrier | c_in_box ≤ pecsLinEval u_f w ∧ pecsLinEval u_f w ≤ c_out_box} ∧
        IsClosed B_in_raw ∧
        IsClosed B_out_raw ∧
        Disjoint B_in_raw B_out_raw ∧
        B_in_raw ∪ B_out_raw = N_raw.bdryCarrier ∧
        (∀ w ∈ B_in_raw, pecsLinEval u_f (π_raw w) = c_in_box) ∧
        (∀ w ∈ B_out_raw, pecsLinEval u_f (π_raw w) = c_out_box) ∧
        (∀ w ∈ N_raw.carrier \ N_raw.bdryCarrier,
          c_in_box < pecsLinEval u_f (π_raw w) ∧ pecsLinEval u_f (π_raw w) < c_out_box) ∧
        (∀ (N_pos : ZHCombMan3) (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)),
          IsPECSStarAffineMan3 N_pos →
          Set.InjOn π_pos N_pos.carrier →
          π_pos '' N_pos.carrier = N_raw.carrier →
          π_pos '' N_pos.bdryCarrier = N_raw.bdryCarrier →
          (∀ t' ∈ N_pos.tets, ∃ t_r ∈ N_raw.tets, pecsTetRefinesPos π_pos t' t_r) →
          ∃ (K₁ : ZHCombMan3)
            (ι_f : Fin K_f.n → Fin K₁.n)
            (ι_N : Fin N_pos.n → Fin K₁.n)
            (π₁_f : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
            (K_inner_set K_outer_set : Set (Fin K₁.n → ℝ)),
            Function.Injective ι_f ∧
            Function.Injective ι_N ∧
            (∀ v : Fin K_f.n, π₁_f (Pi.single (ι_f v) 1) = Pi.single v 1) ∧
            (∀ w : Fin N_pos.n → ℝ, π₁_f (pbtcPushLinear ι_N w) = π_raw (π_pos w)) ∧
            IsZHOrientablePLMan3 K₁ ∧
            Set.InjOn π₁_f K₁.carrier ∧
            π₁_f '' K₁.carrier = K_f.carrier ∧
            π₁_f '' K₁.bdryCarrier = K_f.bdryCarrier ∧
            (∃ φ_buf₁ : (Fin K₁.n → ℝ) → R3,
              IsPBTCValidBuffer K₁ (Q_f.map (pbtcMapTet ι_f)) (pbtcMapTet ι_f t₀_f)
                (pbtcPushLinear ι_f ∘ ψ_f) φ_buf₁ A_t0) ∧
            (∀ u : Fin N_pos.n, Pi.single u (1 : ℝ) ∉ N_pos.bdryCarrier →
              K₁.closedStar (ι_N u) = pbtcPushLinear ι_N '' (N_pos.closedStar u)) ∧
            (∀ t_N ∈ N_pos.tets, pbtcMapTet ι_N t_N ∈ K₁.tets) ∧
            (∀ t ∈ K₁.tets,
              (∃ t_N ∈ N_pos.tets, t = pbtcMapTet ι_N t_N) ∨
              zhSimplexCarrier K₁.n (zhTetFinset t) ⊆ K_inner_set ∨
              zhSimplexCarrier K₁.n (zhTetFinset t) ⊆ K_outer_set) ∧
            IsCompact K_inner_set ∧
            IsCompact K_outer_set ∧
            K_inner_set ∪ (pbtcPushLinear ι_N '' N_pos.carrier) ∪ K_outer_set = K₁.carrier ∧
            Disjoint K_inner_set K_outer_set ∧
            K_inner_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) =
              pbtcPushLinear ι_N '' (π_pos ⁻¹' B_in_raw ∩ N_pos.carrier) ∧
            K_outer_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) =
              pbtcPushLinear ι_N '' (π_pos ⁻¹' B_out_raw ∩ N_pos.carrier) ∧
            Φ_f '' (π₁_f '' K_inner_set) ⊆ pbtcOpenPuncture3 (6 / 64) ∧
            Φ_f '' (π₁_f '' K_outer_set) ⊆ (punctureBox3 (11 / 64))ᶜ ∧
            Disjoint (pbtcPushLinear ι_N '' N_pos.carrier)
              (K₁.bdryCarrier ∪ {w : Fin K₁.n → ℝ |
                ∃ t ∈ Q_f.map (pbtcMapTet ι_f), w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)})) :=
by
  intro K_f Q_f t₀_f ψ_f φ_f A_t0 Φ_f u_f
    hMan_f hBuf_f hCont_Φf hInj_Φf hBdry_Φf hCover_Φf hBuf_out hu_f hStBuf hOsc
  classical

  have hFC1_iff : ∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K :=
    fc1_comb_links_iff_orientable_pl_man3 comb_disk2_square_pl_param
  have hFC1_f : IsFC1CombMan3 K_f := (hFC1_iff K_f).mp hMan_f

  
  have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hvs
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v <;> simp [h]
    · simp
    · by_cases h : i = v
      · exact absurd (h ▸ hvs) hi
      · simp [h]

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

  have hCarr_compact : ∀ (M : ZHCombMan3), IsCompact M.carrier := by
    intro M
    have hEq : M.carrier = ⋃ t ∈ M.tets.toFinset, zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact M.tets.toFinset.finite_toSet.isCompact_biUnion fun t _ =>
      hSimp_compact M.n (zhTetFinset t)

  have hBdry_closed : ∀ (M : ZHCombMan3), IsClosed M.bdryCarrier := by
    intro M
    have hEq : M.bdryCarrier =
        ⋃ f ∈ (Finset.univ : Finset (Finset (Fin M.n))).filter M.isBdryFace,
          zhSimplexCarrier M.n f := by
      ext w
      simp [ZHCombMan3.bdryCarrier]
    rw [hEq]
    exact (((Finset.univ : Finset (Finset (Fin M.n))).filter M.isBdryFace).finite_toSet.isCompact_biUnion
      fun f _ => hSimp_compact M.n f).isClosed

  have hBdry_sub_carr : ∀ (M : ZHCombMan3), M.bdryCarrier ⊆ M.carrier := by
    rintro M w ⟨f, ⟨_, hlen⟩, hwf⟩
    cases hL : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => simp [hL] at hlen
    | cons t tl =>
        have ht_filt : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by simp [hL]
        rw [List.mem_filter] at ht_filt
        have hsub : f ⊆ zhTetFinset t := of_decide_eq_true ht_filt.2
        exact ⟨t, ht_filt.1, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun h => hi (hsub h))⟩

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

  have hLinEval_single : ∀ {n : ℕ} (u : Fin n → ℝ) (v : Fin n),
      pecsLinEval u (Pi.single v 1) = u v := by
    intro n u v
    unfold pecsLinEval
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hLinEval_neg : ∀ {n : ℕ} (u w : Fin n → ℝ),
      pecsLinEval (-u) w = - pecsLinEval u w := by
    intro n u w
    unfold pecsLinEval
    simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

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
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

  have hLinEval_comp : ∀ {a b : ℕ} (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (u : Fin b → ℝ) (w : Fin a → ℝ),
      pecsLinEval (fun z => pecsLinEval u (π (Pi.single z 1))) w = pecsLinEval u (π w) := by
    intro a b π u w
    have hw_eq : w = ∑ z : Fin a, w z • Pi.single z (1 : ℝ) := by
      ext z
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw_eq, map_sum]
    unfold pecsLinEval
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ z : Fin a, (∑ i : Fin b, u i * π (Pi.single z 1) i) * w z
        = ∑ z : Fin a, ∑ i : Fin b, u i * (w z * π (Pi.single z 1) i) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin b, ∑ z : Fin a, u i * (w z * π (Pi.single z 1) i) := Finset.sum_comm
      _ = ∑ i : Fin b, u i * ∑ z : Fin a, w z * π (Pi.single z 1) i := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

  have hCont_linEval : ∀ {a b : ℕ} (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (u : Fin b → ℝ),
      Continuous (fun w : Fin a → ℝ => pecsLinEval u (π w)) := by
    intro a b π u
    unfold pecsLinEval
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact continuous_const.mul ((continuous_apply i).comp π.continuous_of_finiteDimensional)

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

  have hLinEval_lt_of_forall : ∀ {n : ℕ} {s : Finset (Fin n)} {u w : Fin n → ℝ} {B : ℝ},
      w ∈ zhSimplexCarrier n s → (∀ v ∈ s, u v < B) → pecsLinEval u w < B := by
    intro n s u w B hw hB
    rcases hw with ⟨hw_nn, hw_sum, hw_supp⟩
    obtain ⟨v₀, hv₀_s, hv₀_pos⟩ := hSimp_exists_pos ⟨hw_nn, hw_sum, hw_supp⟩
    have hsum_s : pecsLinEval u w = ∑ i ∈ s, u i * w i := by
      unfold pecsLinEval
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun i _ his => ?_
      rw [hw_supp i his, mul_zero]
    have hsum_w : ∑ i ∈ s, w i = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ his => hw_supp i his
    rw [hsum_s]
    calc ∑ i ∈ s, u i * w i
        < ∑ i ∈ s, B * w i := by
          refine Finset.sum_lt_sum (fun i his => ?_) ⟨v₀, hv₀_s, ?_⟩
          · exact mul_le_mul_of_nonneg_right (le_of_lt (hB i his)) (hw_nn i)
          · exact mul_lt_mul_of_pos_right (hB v₀ hv₀_s) hv₀_pos
      _ = B * ∑ i ∈ s, w i := (Finset.mul_sum s w B).symm
      _ = B := by rw [hsum_w, mul_one]

  have hLinEval_gt_of_forall : ∀ {n : ℕ} {s : Finset (Fin n)} {u w : Fin n → ℝ} {A : ℝ},
      w ∈ zhSimplexCarrier n s → (∀ v ∈ s, A < u v) → A < pecsLinEval u w := by
    intro n s u w A hw hA
    have h := hLinEval_lt_of_forall (u := -u) (B := -A) hw (fun v hv => neg_lt_neg (hA v hv))
    rw [hLinEval_neg] at h
    linarith

  
  have hPunc_eval : ∀ x : R3, (∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4) →
      pecsPunctureDist (torus3Proj x) =
        max (|x 0 - (1 / 2 : ℝ)|) (max (|x 1 - (1 / 2 : ℝ)|) (|x 2 - (1 / 2 : ℝ)|)) := by
    intro x hx
    have hp : ∃ y : R3, (∀ i : Fin 3, |y i - (1 / 2 : ℝ)| < 1 / 4) ∧
        torus3Proj y = torus3Proj x := ⟨x, hx, rfl⟩
    unfold pecsPunctureDist
    rw [dif_pos hp]
    have hy := Classical.choose_spec hp
    let y := Classical.choose hp
    have hy_eq : ∀ i : Fin 3, y i = x i := by
      intro i
      have hmk : (QuotientAddGroup.mk (y i) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (x i) := by
        have hproj : torus3Proj y = torus3Proj x := hy.2
        unfold torus3Proj at hproj
        fin_cases i
        · exact congrArg Prod.fst hproj
        · exact congrArg (Prod.fst ∘ Prod.snd) hproj
        · exact congrArg (Prod.snd ∘ Prod.snd) hproj
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmk
      obtain ⟨k, hk⟩ := hmk
      have hk' : (k : ℝ) = x i - y i := by
        simp only [zsmul_eq_mul, mul_one] at hk
        linarith
      have hxi := abs_lt.mp (hx i)
      have hyi := abs_lt.mp (hy.1 i)
      have hk_lo : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk_hi : (k : ℝ) < (1 : ℝ) := by linarith
      have hk_lo_z : (-1 : ℤ) < k := by exact_mod_cast hk_lo
      have hk_hi_z : k < (1 : ℤ) := by exact_mod_cast hk_hi
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero] at hk'
      linarith
    change max (|y 0 - (1 / 2 : ℝ)|) (max (|y 1 - (1 / 2 : ℝ)|) (|y 2 - (1 / 2 : ℝ)|)) = _
    rw [hy_eq 0, hy_eq 1, hy_eq 2]

  have hOpenPunc_iff : ∀ {r : ℝ}, r ≤ 1 / 4 → ∀ p : Torus3,
      p ∈ pbtcOpenPuncture3 r ↔ pecsPunctureDist p < r := by
    intro r hr p
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx4 : ∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4 :=
        fun i => lt_of_lt_of_le (hx i) hr
      rw [hPunc_eval x hx4]
      exact max_lt (hx 0) (max_lt (hx 1) (hx 2))
    · intro hlt
      unfold pecsPunctureDist at hlt
      by_cases hp : ∃ x : R3, (∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4) ∧ torus3Proj x = p
      · rw [dif_pos hp] at hlt
        let x := Classical.choose hp
        have hx := Classical.choose_spec hp
        refine ⟨x, fun i => ?_, hx.2⟩
        change max (|x 0 - (1 / 2 : ℝ)|) (max (|x 1 - (1 / 2 : ℝ)|) (|x 2 - (1 / 2 : ℝ)|)) < r at hlt
        fin_cases i
        · exact lt_of_le_of_lt (le_max_left _ _) hlt
        · exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt
        · exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlt
      · rw [dif_neg hp] at hlt
        linarith

  have hBoxPunc_le : ∀ {r : ℝ}, r < 1 / 4 → ∀ p ∈ punctureBox3 r,
      pecsPunctureDist p ≤ r := by
    rintro r hr _ ⟨x, hx, rfl⟩
    have hx4 : ∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4 :=
      fun i => lt_of_le_of_lt (hx i) hr
    rw [hPunc_eval x hx4]
    exact max_le (hx 0) (max_le (hx 1) (hx 2))

  have hLin_osc_of_wit : ∀ {t : Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n},
      t ∈ K_f.tets →
      (∃ w₀ ∈ zhSimplexCarrier K_f.n (zhTetFinset t), pecsPunctureDist (Φ_f w₀) ≤ 15 / 64) →
      ∀ w ∈ zhSimplexCarrier K_f.n (zhTetFinset t),
        |pecsLinEval u_f w - pecsPunctureDist (Φ_f w)| < 1 / 512 := by
    intro t ht hw₀ w hw
    have hv_osc : ∀ v ∈ zhTetFinset t, |u_f v - pecsPunctureDist (Φ_f w)| < 1 / 512 := by
      intro v hv
      rw [hu_f v]
      exact hOsc t ht hw₀ (Pi.single v 1) (hSingle_mem hv) w hw
    have hhi : pecsLinEval u_f w < pecsPunctureDist (Φ_f w) + 1 / 512 :=
      hLinEval_lt_of_forall hw fun v hv => by linarith [(abs_lt.mp (hv_osc v hv)).2]
    have hlo : pecsPunctureDist (Φ_f w) - 1 / 512 < pecsLinEval u_f w :=
      hLinEval_gt_of_forall hw fun v hv => by linarith [(abs_lt.mp (hv_osc v hv)).1]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

  have hWit_of_lin_le : ∀ {t : Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n} {w : Fin K_f.n → ℝ},
      w ∈ zhSimplexCarrier K_f.n (zhTetFinset t) →
      pecsLinEval u_f w ≤ 15 / 64 →
      ∃ w₀ ∈ zhSimplexCarrier K_f.n (zhTetFinset t), pecsPunctureDist (Φ_f w₀) ≤ 15 / 64 := by
    intro t w hw hle
    by_contra hNo
    push_neg at hNo
    have hv_gt : ∀ v ∈ zhTetFinset t, 15 / 64 < u_f v := by
      intro v hv
      rw [hu_f v]
      exact hNo (Pi.single v 1) (hSingle_mem hv)
    linarith [hLinEval_gt_of_forall hw hv_gt]

  
  have hInf_in : (Set.Ioo (5 / 64 : ℝ) (11 / 128) \ Set.range u_f).Nonempty :=
    ((Set.Ioo_infinite (by norm_num : (5 / 64 : ℝ) < 11 / 128)).sdiff (Set.finite_range u_f)).nonempty
  obtain ⟨c_in_mid, ⟨hcin_mid_lo, hcin_mid_hi⟩, hcin_mid_nmem⟩ := hInf_in
  have hcin_mid_ne : ∀ v : Fin K_f.n, u_f v ≠ c_in_mid := fun v h => hcin_mid_nmem ⟨v, h⟩
  let S_in : Finset ℝ :=
    insert (c_in_mid - 5 / 64)
      (insert (11 / 128 - c_in_mid) (Finset.univ.image fun v : Fin K_f.n => |u_f v - c_in_mid|))
  let δ_in : ℝ := S_in.min' (Finset.insert_nonempty _ _)
  have hδ_in_pos : 0 < δ_in := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [S_in, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨v, rfl⟩
    · linarith
    · linarith
    · exact abs_pos.mpr (sub_ne_zero.mpr (hcin_mid_ne v))
  have hδ_in_lo : δ_in ≤ c_in_mid - 5 / 64 :=
    Finset.min'_le S_in _ (Finset.mem_insert_self _ _)
  have hδ_in_hi : δ_in ≤ 11 / 128 - c_in_mid :=
    Finset.min'_le S_in _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hδ_in_vert : ∀ v : Fin K_f.n, δ_in ≤ |u_f v - c_in_mid| := fun v =>
    Finset.min'_le S_in _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
  let c_in_g : ℝ := c_in_mid - δ_in / 3
  let c_in_b : ℝ := c_in_mid + δ_in / 3
  have hc_in_g_gt : 5 / 64 < c_in_g := by dsimp [c_in_g]; linarith
  have hc_in_gb : c_in_g < c_in_b := by dsimp [c_in_g, c_in_b]; linarith
  have hc_in_b_lt : c_in_b < 11 / 128 := by dsimp [c_in_b]; linarith
  have hc_in_b_mem : c_in_b ∈ Set.Ioo (5 / 64 : ℝ) (11 / 128) := ⟨by linarith, hc_in_b_lt⟩
  have huv_in : ∀ v : Fin K_f.n, u_f v < c_in_g ∨ c_in_b < u_f v := by
    intro v
    have hdv := hδ_in_vert v
    rcases le_or_gt (u_f v) c_in_mid with hle | hgt
    · left
      have habs : |u_f v - c_in_mid| = c_in_mid - u_f v := by
        rw [abs_of_nonpos (by linarith)]; ring
      dsimp [c_in_g]; linarith
    · right
      have habs : |u_f v - c_in_mid| = u_f v - c_in_mid := abs_of_pos (by linarith)
      dsimp [c_in_b]; linarith

  
  have hInf_out : (Set.Ioo (12 / 64 : ℝ) (25 / 128) \ Set.range u_f).Nonempty :=
    ((Set.Ioo_infinite (by norm_num : (12 / 64 : ℝ) < 25 / 128)).sdiff (Set.finite_range u_f)).nonempty
  obtain ⟨c_out_mid, ⟨hcout_mid_lo, hcout_mid_hi⟩, hcout_mid_nmem⟩ := hInf_out
  have hcout_mid_ne : ∀ v : Fin K_f.n, u_f v ≠ c_out_mid := fun v h => hcout_mid_nmem ⟨v, h⟩
  let S_out : Finset ℝ :=
    insert (c_out_mid - 12 / 64)
      (insert (25 / 128 - c_out_mid) (Finset.univ.image fun v : Fin K_f.n => |u_f v - c_out_mid|))
  let δ_out : ℝ := S_out.min' (Finset.insert_nonempty _ _)
  have hδ_out_pos : 0 < δ_out := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [S_out, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨v, rfl⟩
    · linarith
    · linarith
    · exact abs_pos.mpr (sub_ne_zero.mpr (hcout_mid_ne v))
  have hδ_out_lo : δ_out ≤ c_out_mid - 12 / 64 :=
    Finset.min'_le S_out _ (Finset.mem_insert_self _ _)
  have hδ_out_hi : δ_out ≤ 25 / 128 - c_out_mid :=
    Finset.min'_le S_out _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hδ_out_vert : ∀ v : Fin K_f.n, δ_out ≤ |u_f v - c_out_mid| := fun v =>
    Finset.min'_le S_out _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
  let c_out_b : ℝ := c_out_mid - δ_out / 3
  let c_out_g : ℝ := c_out_mid + δ_out / 3
  have hc_out_b_gt : 12 / 64 < c_out_b := by dsimp [c_out_b]; linarith
  have hc_out_bg : c_out_b < c_out_g := by dsimp [c_out_b, c_out_g]; linarith
  have hc_out_g_lt : c_out_g < 25 / 128 := by dsimp [c_out_g]; linarith
  have hc_out_b_mem : c_out_b ∈ Set.Ioo (12 / 64 : ℝ) (25 / 128) := ⟨hc_out_b_gt, by linarith⟩
  have hc_in_out : c_in_b < c_out_b := by linarith
  have huv_out : ∀ v : Fin K_f.n, u_f v < c_out_b ∨ c_out_g < u_f v := by
    intro v
    have hdv := hδ_out_vert v
    rcases le_or_gt (u_f v) c_out_mid with hle | hgt
    · left
      have habs : |u_f v - c_out_mid| = c_out_mid - u_f v := by
        rw [abs_of_nonpos (by linarith)]; ring
      dsimp [c_out_b]; linarith
    · right
      have habs : |u_f v - c_out_mid| = u_f v - c_out_mid := abs_of_pos (by linarith)
      dsimp [c_out_g]; linarith

  
  have hBdryStar_lt : ∀ f : Finset (Fin K_f.n), K_f.isBdryFace f →
      ∀ t ∈ K_f.tets, (∃ v ∈ f, v ∈ zhTetFinset t) →
        ∀ x ∈ zhTetFinset t, u_f x < c_in_g := by
    intro f hf t ht ⟨v, hvf, hvt⟩ x hxt
    have hv_bdry : Pi.single v (1 : ℝ) ∈ K_f.bdryCarrier := ⟨f, hf, hSingle_mem hvf⟩
    have hΦv : Φ_f (Pi.single v 1) ∈ pbtcOpenPuncture3 (1 / 16) :=
      (hBdry_Φf ⟨Pi.single v 1, hv_bdry, rfl⟩).1
    have huv_lt16 : pecsPunctureDist (Φ_f (Pi.single v 1)) < 1 / 16 :=
      (hOpenPunc_iff (by norm_num) _).mp hΦv
    have hw₀ : ∃ w₀ ∈ zhSimplexCarrier K_f.n (zhTetFinset t), pecsPunctureDist (Φ_f w₀) ≤ 15 / 64 :=
      ⟨Pi.single v 1, hSingle_mem hvt, by linarith⟩
    have hosc_vx := (abs_lt.mp (hOsc t ht hw₀ (Pi.single x 1) (hSingle_mem hxt)
      (Pi.single v 1) (hSingle_mem hvt))).2
    rw [hu_f x]
    linarith

  have hBdryCarr_lt : ∀ w ∈ K_f.bdryCarrier, pecsLinEval u_f w < c_in_g := by
    rintro w ⟨f, hf, hwf⟩
    refine hLinEval_lt_of_forall hwf fun v hvf => ?_
    have hv_bdry : Pi.single v (1 : ℝ) ∈ K_f.bdryCarrier := ⟨f, hf, hSingle_mem hvf⟩
    have hΦv : Φ_f (Pi.single v 1) ∈ pbtcOpenPuncture3 (1 / 16) :=
      (hBdry_Φf ⟨Pi.single v 1, hv_bdry, rfl⟩).1
    have huv_lt16 : pecsPunctureDist (Φ_f (Pi.single v 1)) < 1 / 16 :=
      (hOpenPunc_iff (by norm_num) _).mp hΦv
    rw [hu_f v]
    linarith

  have hNoCross_in_out : ∀ t ∈ K_f.tets,
      ¬ ((∃ v₁ ∈ zhTetFinset t, u_f v₁ < c_in_b) ∧
         (∃ v₂ ∈ zhTetFinset t, c_out_b < u_f v₂)) := by
    rintro t ht ⟨⟨v₁, hv₁_t, hv₁_lt⟩, ⟨v₂, hv₂_t, hv₂_gt⟩⟩
    have hv₁_punc : pecsPunctureDist (Φ_f (Pi.single v₁ 1)) < c_in_b := by rwa [← hu_f v₁]
    have hw₀ : ∃ w₀ ∈ zhSimplexCarrier K_f.n (zhTetFinset t), pecsPunctureDist (Φ_f w₀) ≤ 15 / 64 :=
      ⟨Pi.single v₁ 1, hSingle_mem hv₁_t, by linarith⟩
    have hosc_12 := (abs_lt.mp (hOsc t ht hw₀ (Pi.single v₂ 1) (hSingle_mem hv₂_t)
      (Pi.single v₁ 1) (hSingle_mem hv₁_t))).2
    rw [hu_f v₂] at hv₂_gt
    linarith

  have hBufStar_gt : ∀ t ∈ K_f.tets,
      (∃ t_q ∈ Q_f, ∃ v_q ∈ zhTetFinset t_q, v_q ∈ zhTetFinset t) →
      ∀ v ∈ zhTetFinset t, c_out_g < u_f v := by
    intro t ht hsh v hvt
    have hgt15 : 15 / 64 < pecsPunctureDist (Φ_f (Pi.single v 1)) :=
      hStBuf t ht hsh (Pi.single v 1) (hSingle_mem hvt)
    rw [hu_f v]
    linarith

  have hWit_low : ∃ w_low ∈ K_f.carrier, pecsLinEval u_f w_low < c_in_g := by
    let x_low : R3 := BraidClosure.mkR3 (1 / 2 + 1 / 16) (1 / 2) (1 / 2)
    have hx_low_lt : ∀ i : Fin 3, |x_low i - (1 / 2 : ℝ)| < 1 / 4 := by
      intro i; fin_cases i <;> (dsimp [x_low, BraidClosure.mkR3]; norm_num)
    have hDist_low : pecsPunctureDist (torus3Proj x_low) = 1 / 16 := by
      rw [hPunc_eval x_low hx_low_lt]
      have h0 : |x_low 0 - (1 / 2 : ℝ)| = 1 / 16 := by dsimp [x_low, BraidClosure.mkR3]; norm_num
      have h1 : |x_low 1 - (1 / 2 : ℝ)| = 0 := by dsimp [x_low, BraidClosure.mkR3]; norm_num
      have h2 : |x_low 2 - (1 / 2 : ℝ)| = 0 := by dsimp [x_low, BraidClosure.mkR3]; norm_num
      rw [h0, h1, h2]; norm_num
    have hnmem_low : torus3Proj x_low ∈ (pbtcOpenPuncture3 (1 / 16))ᶜ := by
      intro hm
      have hlt := (hOpenPunc_iff (by norm_num) _).mp hm
      linarith
    obtain ⟨w_low, ⟨hw_low_c, _⟩, hΦ_low⟩ := hCover_Φf hnmem_low
    rcases hw_low_c with ⟨t_low, ht_low, hw_low_t⟩
    have hw₀ : ∃ w₀ ∈ zhSimplexCarrier K_f.n (zhTetFinset t_low),
        pecsPunctureDist (Φ_f w₀) ≤ 15 / 64 :=
      ⟨w_low, hw_low_t, by rw [hΦ_low, hDist_low]; norm_num⟩
    have hosc_low := (abs_lt.mp (hLin_osc_of_wit ht_low hw₀ w_low hw_low_t)).2
    rw [hΦ_low, hDist_low] at hosc_low
    exact ⟨w_low, ⟨t_low, ht_low, hw_low_t⟩, by linarith⟩

  have hWit_mid : ∃ w_mid ∈ K_f.carrier,
      c_in_b < pecsLinEval u_f w_mid ∧ pecsLinEval u_f w_mid < c_out_b := by
    let x_mid : R3 := BraidClosure.mkR3 (1 / 2 + 8 / 64) (1 / 2) (1 / 2)
    have hx_mid_lt : ∀ i : Fin 3, |x_mid i - (1 / 2 : ℝ)| < 1 / 4 := by
      intro i; fin_cases i <;> (dsimp [x_mid, BraidClosure.mkR3]; norm_num)
    have hDist_mid : pecsPunctureDist (torus3Proj x_mid) = 8 / 64 := by
      rw [hPunc_eval x_mid hx_mid_lt]
      have h0 : |x_mid 0 - (1 / 2 : ℝ)| = 8 / 64 := by dsimp [x_mid, BraidClosure.mkR3]; norm_num
      have h1 : |x_mid 1 - (1 / 2 : ℝ)| = 0 := by dsimp [x_mid, BraidClosure.mkR3]; norm_num
      have h2 : |x_mid 2 - (1 / 2 : ℝ)| = 0 := by dsimp [x_mid, BraidClosure.mkR3]; norm_num
      rw [h0, h1, h2]; norm_num
    have hnmem_mid : torus3Proj x_mid ∈ (pbtcOpenPuncture3 (1 / 16))ᶜ := by
      intro hm
      have hlt := (hOpenPunc_iff (by norm_num) _).mp hm
      linarith
    obtain ⟨w_mid, ⟨hw_mid_c, _⟩, hΦ_mid⟩ := hCover_Φf hnmem_mid
    rcases hw_mid_c with ⟨t_mid, ht_mid, hw_mid_t⟩
    have hw₀ : ∃ w₀ ∈ zhSimplexCarrier K_f.n (zhTetFinset t_mid),
        pecsPunctureDist (Φ_f w₀) ≤ 15 / 64 :=
      ⟨w_mid, hw_mid_t, by rw [hΦ_mid, hDist_mid]; norm_num⟩
    have hosc_mid := abs_lt.mp (hLin_osc_of_wit ht_mid hw₀ w_mid hw_mid_t)
    rw [hΦ_mid, hDist_mid] at hosc_mid
    exact ⟨w_mid, ⟨t_mid, ht_mid, hw_mid_t⟩, by linarith, by linarith⟩

  have hWit_top : ∃ w_top ∈ K_f.carrier, c_out_g < pecsLinEval u_f w_top := by
    have ht₀_mem : t₀_f ∈ K_f.tets := hBuf_f.1 t₀_f hBuf_f.2.1
    have hv₀_mem : t₀_f.1 ∈ zhTetFinset t₀_f := by simp [zhTetFinset]
    have hw_top_c : Pi.single t₀_f.1 (1 : ℝ) ∈ K_f.carrier :=
      ⟨t₀_f, ht₀_mem, hSingle_mem hv₀_mem⟩
    have hgt : c_out_g < u_f t₀_f.1 :=
      hBufStar_gt t₀_f ht₀_mem ⟨t₀_f, hBuf_f.2.1, t₀_f.1, hv₀_mem, hv₀_mem⟩ t₀_f.1 hv₀_mem
    refine ⟨Pi.single t₀_f.1 1, hw_top_c, ?_⟩
    rwa [hLinEval_single]

  
  have hCut_ing : PFGSKstCutSpec K_f (-u_f) (-c_in_g) := by
    refine pecs_kst_cut_fc1_and_sec_tris K_f (-u_f) (-c_in_g) hFC1_f
      (fun v h => by
        simp only [Pi.neg_apply] at h
        rcases huv_in v with hv | hv <;> linarith)
      (fun t ht ⟨v₁, hv₁_t, hv₁_lt⟩ _ v hvt f hf hvf => by
        simp only [Pi.neg_apply] at hv₁_lt
        linarith [hBdryStar_lt f hf t ht ⟨v, hvf, hvt⟩ v₁ hv₁_t])
      ?_
    obtain ⟨w_low, hw_low_c, hw_low_lt⟩ := hWit_low
    exact ⟨w_low, hw_low_c, by rw [hLinEval_neg]; linarith⟩

  have hCut_inb : PFGSKstCutSpec K_f u_f c_in_b := by
    refine pecs_kst_cut_fc1_and_sec_tris K_f u_f c_in_b hFC1_f
      (fun v h => by rcases huv_in v with hv | hv <;> linarith)
      (fun t ht _ ⟨v₂, hv₂_t, hv₂_gt⟩ v hvt f hf hvf => by
        linarith [hBdryStar_lt f hf t ht ⟨v, hvf, hvt⟩ v₂ hv₂_t])
      ?_
    obtain ⟨w_mid, hw_mid_c, hw_mid_gt, _⟩ := hWit_mid
    exact ⟨w_mid, hw_mid_c, hw_mid_gt⟩

  have hCut_outb : PFGSKstCutSpec K_f u_f c_out_b := by
    refine pecs_kst_cut_fc1_and_sec_tris K_f u_f c_out_b hFC1_f
      (fun v h => by rcases huv_out v with hv | hv <;> linarith)
      (fun t ht _ ⟨v₂, hv₂_t, hv₂_gt⟩ v hvt f hf hvf => by
        linarith [hBdryStar_lt f hf t ht ⟨v, hvf, hvt⟩ v₂ hv₂_t])
      ?_
    obtain ⟨w_top, hw_top_c, hw_top_gt⟩ := hWit_top
    exact ⟨w_top, hw_top_c, by linarith⟩

  have hCut_outg : PFGSKstCutSpec K_f u_f c_out_g := by
    refine pecs_kst_cut_fc1_and_sec_tris K_f u_f c_out_g hFC1_f
      (fun v h => by rcases huv_out v with hv | hv <;> linarith)
      (fun t ht _ ⟨v₂, hv₂_t, hv₂_gt⟩ v hvt f hf hvf => by
        linarith [hBdryStar_lt f hf t ht ⟨v, hvf, hvt⟩ v₂ hv₂_t])
      hWit_top

  let M_inb : ZHCombMan3 := kstCutMan K_f u_f c_in_b
  let π_inb : (Fin M_inb.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ) := kstIotaCarr K_f u_f c_in_b
  let u_inb : Fin M_inb.n → ℝ := fun z => pecsLinEval u_f (π_inb (Pi.single z 1))

  have hFC1_inb : IsFC1CombMan3 M_inb := hCut_inb.1
  have hInj_inb : Set.InjOn π_inb M_inb.carrier := hCut_inb.2.1
  have hCarr_inb : π_inb '' M_inb.carrier = {w ∈ K_f.carrier | c_in_b ≤ pecsLinEval u_f w} :=
    hCut_inb.2.2.1
  have hBdry_inb_raw : π_inb '' M_inb.bdryCarrier =
      {w ∈ K_f.bdryCarrier | c_in_b ≤ pecsLinEval u_f w} ∪
      {w ∈ K_f.carrier | pecsLinEval u_f w = c_in_b} := hCut_inb.2.2.2.1
  have hSub_inb : ∀ t' ∈ M_inb.tets, ∃ t ∈ K_f.tets,
      π_inb '' zhSimplexCarrier M_inb.n (zhTetFinset t') ⊆
        zhSimplexCarrier K_f.n (zhTetFinset t) := hCut_inb.2.2.2.2.1

  have hBdry_inb : π_inb '' M_inb.bdryCarrier =
      {w ∈ K_f.carrier | pecsLinEval u_f w = c_in_b} := by
    rw [hBdry_inb_raw]
    ext w
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨hw_b, hle⟩ | h)
      · linarith [hBdryCarr_lt w hw_b]
      · exact h
    · intro h; exact Or.inr h

  have hu_inb_eval : ∀ w : Fin M_inb.n → ℝ, pecsLinEval u_inb w = pecsLinEval u_f (π_inb w) :=
    hLinEval_comp π_inb u_f

  have hu_inb_ne : ∀ z : Fin M_inb.n, (-u_inb) z ≠ -c_out_b := by
    intro z hEq
    simp only [Pi.neg_apply, neg_inj] at hEq
    let z₀ : Fin (kstNumVerts K_f u_f c_in_b) := z
    have hz_eval : u_inb z = pecsLinEval u_f (kstVertCarrier K_f u_f c_in_b z₀) := by
      have hlin : π_inb (Pi.single z 1) = kstVertCarrier K_f u_f c_in_b z₀ := by
        change (Fintype.linearCombination ℝ (kstVertCarrier K_f u_f c_in_b)) (Pi.single z₀ 1) = _
        rw [Fintype.linearCombination_apply_single, one_smul]
      dsimp only [u_inb]
      rw [hlin]
    rw [hz_eval] at hEq
    unfold kstVertCarrier at hEq
    split_ifs at hEq with hz_cut
    · let ab := (kstCutEdges K_f u_f c_in_b)[z₀.val]'hz_cut
      have hab_mem : ab ∈ kstCutEdges K_f u_f c_in_b := List.getElem_mem hz_cut
      unfold kstCutEdges at hab_mem
      rw [List.mem_filter] at hab_mem
      have hab_prop := @of_decide_eq_true _ (Classical.propDecidable _) hab_mem.2
      have hden : u_f ab.2 - u_f ab.1 ≠ 0 := by linarith [hab_prop.1, hab_prop.2.1]
      change pecsLinEval u_f
        (((u_f ab.2 - c_in_b) / (u_f ab.2 - u_f ab.1)) • Pi.single ab.1 (1 : ℝ) +
         ((c_in_b - u_f ab.1) / (u_f ab.2 - u_f ab.1)) • Pi.single ab.2 (1 : ℝ)) = c_out_b at hEq
      rw [hLinEval_add, hLinEval_smul, hLinEval_smul, hLinEval_single, hLinEval_single] at hEq
      have hval : ((u_f ab.2 - c_in_b) / (u_f ab.2 - u_f ab.1)) * u_f ab.1 +
          ((c_in_b - u_f ab.1) / (u_f ab.2 - u_f ab.1)) * u_f ab.2 = c_in_b := by
        field_simp [hden]; ring
      linarith
    · rw [hLinEval_single] at hEq
      rcases huv_out ((kstOrigVerts K_f u_f c_in_b)[z₀.val - (kstCutEdges K_f u_f c_in_b).length]'(by
        have hlt := z₀.isLt; dsimp [kstNumVerts] at hlt; omega)) with hv | hv <;>
        linarith

  have hCut_raw : PFGSKstCutSpec M_inb (-u_inb) (-c_out_b) := by
    refine pecs_kst_cut_fc1_and_sec_tris M_inb (-u_inb) (-c_out_b) hFC1_inb hu_inb_ne
      (fun t' ht' ⟨z₁, hz₁_t', hz₁_lt⟩ _ z hzt' f hf hzf => ?_) ?_
    · simp only [Pi.neg_apply] at hz₁_lt
      have hz₁_gt : c_out_b < u_inb z₁ := by linarith
      have hz_bdry : Pi.single z (1 : ℝ) ∈ M_inb.bdryCarrier := ⟨f, hf, hSingle_mem hzf⟩
      have hπz_mem : π_inb (Pi.single z 1) ∈ π_inb '' M_inb.bdryCarrier :=
        ⟨Pi.single z 1, hz_bdry, rfl⟩
      rw [hBdry_inb] at hπz_mem
      obtain ⟨t, ht, hsub_t⟩ := hSub_inb t' ht'
      have hw_z : π_inb (Pi.single z 1) ∈ zhSimplexCarrier K_f.n (zhTetFinset t) :=
        hsub_t ⟨Pi.single z 1, hSingle_mem hzt', rfl⟩
      have hw_z1 : π_inb (Pi.single z₁ 1) ∈ zhSimplexCarrier K_f.n (zhTetFinset t) :=
        hsub_t ⟨Pi.single z₁ 1, hSingle_mem hz₁_t', rfl⟩
      have hex_lt : ∃ v₁ ∈ zhTetFinset t, u_f v₁ < c_in_b := by
        by_contra hAll
        push_neg at hAll
        have hgt_all : ∀ v ∈ zhTetFinset t, c_in_b < u_f v := by
          intro v hvt
          rcases huv_in v with hv | hv
          · linarith [hAll v hvt]
          · exact hv
        linarith [hLinEval_gt_of_forall hw_z hgt_all, hπz_mem.2]
      have hex_gt : ∃ v₂ ∈ zhTetFinset t, c_out_b < u_f v₂ := by
        by_contra hAll
        push_neg at hAll
        have hlt_all : ∀ v ∈ zhTetFinset t, u_f v < c_out_b := by
          intro v hvt
          rcases huv_out v with hv | hv
          · exact hv
          · linarith [hAll v hvt]
        linarith [hLinEval_lt_of_forall hw_z1 hlt_all, hz₁_gt]
      exact hNoCross_in_out t ht ⟨hex_lt, hex_gt⟩
    · obtain ⟨w_mid, hw_mid_c, hw_mid_lo, hw_mid_hi⟩ := hWit_mid
      have hw_mid_img : w_mid ∈ π_inb '' M_inb.carrier := by
        rw [hCarr_inb]; exact ⟨hw_mid_c, le_of_lt hw_mid_lo⟩
      obtain ⟨w'_mid, hw'_mid_c, hπ_mid⟩ := hw_mid_img
      refine ⟨w'_mid, hw'_mid_c, ?_⟩
      rw [hLinEval_neg, hu_inb_eval, hπ_mid]
      linarith

  
  let N_raw : ZHCombMan3 := kstCutMan M_inb (-u_inb) (-c_out_b)
  let π_outb : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin M_inb.n → ℝ) := kstIotaCarr M_inb (-u_inb) (-c_out_b)
  let π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ) := π_inb.comp π_outb
  let B_in_raw : Set (Fin N_raw.n → ℝ) :=
    {w ∈ N_raw.bdryCarrier | pecsLinEval u_f (π_raw w) = c_in_b}
  let B_out_raw : Set (Fin N_raw.n → ℝ) :=
    {w ∈ N_raw.bdryCarrier | pecsLinEval u_f (π_raw w) = c_out_b}

  have hFC1_raw : IsFC1CombMan3 N_raw := hCut_raw.1
  have hMan_raw : IsZHOrientablePLMan3 N_raw := (hFC1_iff N_raw).mpr hFC1_raw
  have hInj_outb : Set.InjOn π_outb N_raw.carrier := hCut_raw.2.1
  have hCarr_outb : π_outb '' N_raw.carrier =
      {z ∈ M_inb.carrier | -c_out_b ≤ pecsLinEval (-u_inb) z} := hCut_raw.2.2.1
  have hBdry_outb : π_outb '' N_raw.bdryCarrier =
      {z ∈ M_inb.bdryCarrier | -c_out_b ≤ pecsLinEval (-u_inb) z} ∪
      {z ∈ M_inb.carrier | pecsLinEval (-u_inb) z = -c_out_b} := hCut_raw.2.2.2.1

  have hMaps_outb : Set.MapsTo π_outb N_raw.carrier M_inb.carrier := by
    intro w hw
    have hm : π_outb w ∈ π_outb '' N_raw.carrier := ⟨w, hw, rfl⟩
    rw [hCarr_outb] at hm
    exact hm.1

  have hInj_raw : Set.InjOn π_raw N_raw.carrier := hInj_inb.comp hInj_outb hMaps_outb

  have hCarr_raw : π_raw '' N_raw.carrier =
      {w ∈ K_f.carrier | c_in_b ≤ pecsLinEval u_f w ∧ pecsLinEval u_f w ≤ c_out_b} := by
    change (π_inb ∘ π_outb) '' N_raw.carrier = _
    rw [Set.image_comp, hCarr_outb]
    ext w
    simp only [Set.mem_image, Set.mem_setOf_eq, hLinEval_neg, hu_inb_eval]
    constructor
    · rintro ⟨z, ⟨hz_c, hz_le⟩, rfl⟩
      have hm : π_inb z ∈ π_inb '' M_inb.carrier := ⟨z, hz_c, rfl⟩
      rw [hCarr_inb] at hm
      exact ⟨hm.1, hm.2, by linarith⟩
    · rintro ⟨hw_c, hw_lo, hw_hi⟩
      have hm : w ∈ π_inb '' M_inb.carrier := by rw [hCarr_inb]; exact ⟨hw_c, hw_lo⟩
      obtain ⟨z, hz_c, rfl⟩ := hm
      exact ⟨z, ⟨hz_c, by linarith⟩, rfl⟩

  have hSub_int_raw : π_raw '' N_raw.carrier ⊆ K_f.carrier \ K_f.bdryCarrier := by
    rw [hCarr_raw]
    rintro w ⟨hw_c, hw_lo, _⟩
    exact ⟨hw_c, fun hw_b => by linarith [hBdryCarr_lt w hw_b]⟩

  have hBdry_raw_img : π_raw '' N_raw.bdryCarrier =
      {w ∈ K_f.carrier | pecsLinEval u_f w = c_in_b ∨ pecsLinEval u_f w = c_out_b} := by
    change (π_inb ∘ π_outb) '' N_raw.bdryCarrier = _
    rw [Set.image_comp, hBdry_outb, Set.image_union]
    ext w
    simp only [Set.mem_union, Set.mem_image, Set.mem_setOf_eq, hLinEval_neg, hu_inb_eval]
    constructor
    · rintro (⟨z, ⟨hz_b, _⟩, rfl⟩ | ⟨z, ⟨hz_c, hz_eq⟩, rfl⟩)
      · have hm : π_inb z ∈ π_inb '' M_inb.bdryCarrier := ⟨z, hz_b, rfl⟩
        rw [hBdry_inb] at hm
        exact ⟨hm.1, Or.inl hm.2⟩
      · have hm : π_inb z ∈ π_inb '' M_inb.carrier := ⟨z, hz_c, rfl⟩
        rw [hCarr_inb] at hm
        exact ⟨hm.1, Or.inr (by linarith)⟩
    · rintro ⟨hw_c, heq | heq⟩
      · left
        have hm : w ∈ π_inb '' M_inb.bdryCarrier := by rw [hBdry_inb]; exact ⟨hw_c, heq⟩
        obtain ⟨z, hz_b, rfl⟩ := hm
        exact ⟨z, ⟨hz_b, by linarith⟩, rfl⟩
      · right
        have hm : w ∈ π_inb '' M_inb.carrier := by rw [hCarr_inb]; exact ⟨hw_c, by linarith⟩
        obtain ⟨z, hz_c, rfl⟩ := hm
        exact ⟨z, ⟨hz_c, by linarith⟩, rfl⟩

  have hClosed_Bin : IsClosed B_in_raw :=
    (hBdry_closed N_raw).inter (isClosed_eq (hCont_linEval π_raw u_f) continuous_const)
  have hClosed_Bout : IsClosed B_out_raw :=
    (hBdry_closed N_raw).inter (isClosed_eq (hCont_linEval π_raw u_f) continuous_const)
  have hDisj_B_raw : Disjoint B_in_raw B_out_raw := by
    rw [Set.disjoint_left]
    intro w h1 h2
    linarith [h1.2, h2.2]
  have hUnion_B_raw : B_in_raw ∪ B_out_raw = N_raw.bdryCarrier := by
    ext w
    simp only [B_in_raw, B_out_raw, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      have hm : π_raw w ∈ π_raw '' N_raw.bdryCarrier := ⟨w, hw, rfl⟩
      rw [hBdry_raw_img] at hm
      rcases hm.2 with h1 | h2
      · exact Or.inl ⟨hw, h1⟩
      · exact Or.inr ⟨hw, h2⟩
  have hEval_Bin : ∀ w ∈ B_in_raw, pecsLinEval u_f (π_raw w) = c_in_b := fun _ hw => hw.2
  have hEval_Bout : ∀ w ∈ B_out_raw, pecsLinEval u_f (π_raw w) = c_out_b := fun _ hw => hw.2
  have hEval_Int_raw : ∀ w ∈ N_raw.carrier \ N_raw.bdryCarrier,
      c_in_b < pecsLinEval u_f (π_raw w) ∧ pecsLinEval u_f (π_raw w) < c_out_b := by
    rintro w ⟨hw_c, hw_nb⟩
    have hm : π_raw w ∈ π_raw '' N_raw.carrier := ⟨w, hw_c, rfl⟩
    rw [hCarr_raw] at hm
    rcases hm with ⟨hw_fc, hlo, hhi⟩
    refine ⟨lt_of_le_of_ne hlo fun heq => ?_, lt_of_le_of_ne hhi fun heq => ?_⟩
    · have hbm : π_raw w ∈ π_raw '' N_raw.bdryCarrier := by
        rw [hBdry_raw_img]; exact ⟨hw_fc, Or.inl heq.symm⟩
      obtain ⟨w', hw'_b, hw'_eq⟩ := hbm
      exact hw_nb (hInj_raw hw_c (hBdry_sub_carr N_raw hw'_b) hw'_eq.symm ▸ hw'_b)
    · have hbm : π_raw w ∈ π_raw '' N_raw.bdryCarrier := by
        rw [hBdry_raw_img]; exact ⟨hw_fc, Or.inr heq⟩
      obtain ⟨w', hw'_b, hw'_eq⟩ := hbm
      exact hw_nb (hInj_raw hw_c (hBdry_sub_carr N_raw hw'_b) hw'_eq.symm ▸ hw'_b)

  have hValidData : PFGSValidFourLevelData K_f N_raw u_f c_in_g c_in_b c_out_b c_out_g
      π_raw B_in_raw B_out_raw :=
    ⟨hFC1_f, hFC1_raw, hc_in_gb, hc_in_out, hc_out_bg, huv_in, huv_out,
     hNoCross_in_out, hBdryStar_lt, hWit_low, hWit_mid, hWit_top,
     hCut_ing, hCut_inb, hCut_outb, hCut_outg,
     ⟨hCut_raw, ⟨rfl, fun z => by
       dsimp only [π_raw, π_outb, LinearMap.comp_apply, Fin.cast_refl]
       congr 2⟩⟩,
     hInj_raw, hCarr_raw, hUnion_B_raw, hDisj_B_raw, hEval_Bin, hEval_Bout, hEval_Int_raw⟩

  refine ⟨N_raw, π_raw, B_in_raw, B_out_raw, c_in_b, c_out_b,
    hc_in_b_mem, hc_out_b_mem, hMan_raw, hInj_raw, hSub_int_raw, hCarr_raw,
    hClosed_Bin, hClosed_Bout, hDisj_B_raw, hUnion_B_raw, hEval_Bin, hEval_Bout, hEval_Int_raw, ?_⟩

  
  intro N_pos π_pos hAff_pos hInj_pos hImg_pos hBdry_pos hRef_pos
  have hFC1_pos : IsFC1CombMan3 N_pos := (hFC1_iff N_pos).mp hAff_pos.1
  have hSubdiv_pos : PFGSPosBdrySubdivSpec N_raw N_pos π_pos :=
    pecs_pos_refinement_bdry_subdiv_spec N_raw N_pos π_pos
      hFC1_raw hFC1_pos hInj_pos hImg_pos hBdry_pos hRef_pos

  let K₁ : ZHCombMan3 :=
    pfgsSpliceMan3 K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
  let π₁_f : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ) :=
    pfgsSpliceProj K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
  let ι_N : Fin N_pos.n → Fin K₁.n :=
    pfgsInNpos K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n

  have hRes_bij :
      Set.InjOn π₁_f K₁.carrier ∧
      π₁_f '' K₁.carrier = K_f.carrier ∧
      (∀ t_N ∈ N_pos.tets, pbtcMapTet ι_N t_N ∈ K₁.tets) ∧
      (∀ t ∈ K₁.tets,
        (∃ t_N ∈ N_pos.tets, t = pbtcMapTet ι_N t_N) ∨
        (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t), pecsLinEval u_f (π₁_f w) ≤ c_in_b) ∨
        (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t), c_out_b ≤ pecsLinEval u_f (π₁_f w))) ∧
      (∀ u : Fin N_pos.n, Pi.single u (1 : ℝ) ∉ N_pos.bdryCarrier →
        K₁.closedStar (ι_N u) = pbtcPushLinear ι_N '' (N_pos.closedStar u)) ∧
      (∃ (ι_f : Fin K_f.n → Fin K₁.n) (φ_buf₁ : (Fin K₁.n → ℝ) → R3),
        Function.Injective ι_f ∧
        (∀ v : Fin K_f.n, π₁_f (Pi.single (ι_f v) 1) = Pi.single v 1) ∧
        IsPBTCValidBuffer K₁ (Q_f.map (pbtcMapTet ι_f)) (pbtcMapTet ι_f t₀_f)
          (pbtcPushLinear ι_f ∘ ψ_f) φ_buf₁ A_t0) :=
    pecs_guard_resplice_carrier_bij_and_buffer K_f N_raw N_pos Q_f t₀_f ψ_f φ_f A_t0 u_f
      c_in_g c_in_b c_out_b c_out_g π_raw B_in_raw B_out_raw π_pos
      hValidData hBuf_f hBufStar_gt hFC1_pos hInj_pos hImg_pos hBdry_pos hRef_pos hSubdiv_pos
  obtain ⟨hInj_π₁f, hImg_π₁f, hTets_N_K₁, hTets_tri_raw, hStar_N_K₁,
      ⟨ι_f, φ_buf₁, hInj_ιf, hπ₁f_single, hBuf_K₁⟩⟩ := hRes_bij

  have hRes_fc1 : IsFC1CombMan3 K₁ ∧ π₁_f '' K₁.bdryCarrier = K_f.bdryCarrier :=
    pecs_guard_resplice_fc1_man3_and_bdry K_f N_raw N_pos u_f
      c_in_g c_in_b c_out_b c_out_g π_raw B_in_raw B_out_raw π_pos
      hValidData hFC1_pos hInj_pos hImg_pos hBdry_pos hRef_pos hSubdiv_pos
  obtain ⟨hFC1_K₁, hBdry_π₁f⟩ := hRes_fc1

  have hMan_K₁ : IsZHOrientablePLMan3 K₁ := (hFC1_iff K₁).mpr hFC1_K₁

  let K_inner_set : Set (Fin K₁.n → ℝ) :=
    {w ∈ K₁.carrier | pecsLinEval u_f (π₁_f w) ≤ c_in_b}
  let K_outer_set : Set (Fin K₁.n → ℝ) :=
    {w ∈ K₁.carrier | c_out_b ≤ pecsLinEval u_f (π₁_f w)}

  have hInj_ιN : Function.Injective ι_N := by
    intro u₁ u₂ hEq
    have hv : (ι_N u₁).val = (ι_N u₂).val := congrArg Fin.val hEq
    dsimp [ι_N, pfgsInNpos] at hv
    exact Fin.ext (by omega)

  have hπ₁f_pushN : ∀ w : Fin N_pos.n → ℝ, π₁_f (pbtcPushLinear ι_N w) = π_raw (π_pos w) := by
    intro w
    have hSingle_N : ∀ u : Fin N_pos.n, π₁_f (Pi.single (ι_N u) 1) = π_raw (π_pos (Pi.single u 1)) := by
      intro u
      let z_u : Fin (pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n) := ι_N u
      change (Fintype.linearCombination ℝ
        (pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos))
        (Pi.single z_u 1) = _
      rw [Fintype.linearCombination_apply_single, one_smul]
      unfold pfgsVertCarr
      have hval : z_u.val =
          (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
          (kstCutEdges K_f u_f c_in_b).length + u.val := rfl
      have h1 : ¬ z_u.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := by omega
      have h2 : ¬ z_u.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
          (kstCutEdges K_f u_f c_in_b).length := by omega
      have h3 : z_u.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
          (kstCutEdges K_f u_f c_in_b).length + N_pos.n := by
        have := u.isLt; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have hidx : (⟨z_u.val - ((kstOrigVerts K_f (-u_f) (-c_in_g)).length +
          (kstCutEdges K_f u_f c_in_b).length), by omega⟩ : Fin N_pos.n) = u :=
        Fin.ext (by dsimp only; omega)
      congr 2
      ext j
      simp [Pi.single_apply, hidx]
    have hw_eq : w = ∑ u : Fin N_pos.n, w u • Pi.single u (1 : ℝ) := by
      ext u; simp [Finset.sum_apply, Pi.single_apply]
    change π₁_f (∑ u : Fin N_pos.n, w u • Pi.single (ι_N u) (1 : ℝ)) = π_raw (π_pos w)
    conv_rhs => rw [hw_eq, map_sum, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, map_smul, map_smul, hSingle_N u]

  have hTets_tri_K₁ : ∀ t ∈ K₁.tets,
      (∃ t_N ∈ N_pos.tets, t = pbtcMapTet ι_N t_N) ∨
      zhSimplexCarrier K₁.n (zhTetFinset t) ⊆ K_inner_set ∨
      zhSimplexCarrier K₁.n (zhTetFinset t) ⊆ K_outer_set := by
    intro t ht
    rcases hTets_tri_raw t ht with hN | hin | hout
    · exact Or.inl hN
    · exact Or.inr (Or.inl fun w hw => ⟨⟨t, ht, hw⟩, hin w hw⟩)
    · exact Or.inr (Or.inr fun w hw => ⟨⟨t, ht, hw⟩, hout w hw⟩)

  have hComp_inner : IsCompact K_inner_set :=
    IsCompact.of_isClosed_subset (hCarr_compact K₁)
      ((hCarr_compact K₁).isClosed.inter (isClosed_le (hCont_linEval π₁_f u_f) continuous_const))
      fun _ hw => hw.1
  have hComp_outer : IsCompact K_outer_set :=
    IsCompact.of_isClosed_subset (hCarr_compact K₁)
      ((hCarr_compact K₁).isClosed.inter (isClosed_le continuous_const (hCont_linEval π₁_f u_f)))
      fun _ hw => hw.1

  have hPushN_sub : pbtcPushLinear ι_N '' N_pos.carrier ⊆ K₁.carrier := by
    rintro _ ⟨w_N, ⟨t_N, ht_N, hw_N⟩, rfl⟩
    refine ⟨pbtcMapTet ι_N t_N, hTets_N_K₁ t_N ht_N, ?_⟩
    refine hLin_maps_simplex (pbtcPushLinear ι_N) (zhTetFinset t_N)
      (zhTetFinset (pbtcMapTet ι_N t_N)) w_N hw_N fun u hu => ?_
    have hps : pbtcPushLinear ι_N (Pi.single u 1) = Pi.single (ι_N u) 1 := by
      unfold pbtcPushLinear
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single u]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [hps]
    refine hSingle_mem ?_
    simp only [zhTetFinset, pbtcMapTet, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl <;> simp

  have hUnion_K₁ :
      K_inner_set ∪ (pbtcPushLinear ι_N '' N_pos.carrier) ∪ K_outer_set = K₁.carrier := by
    ext w
    constructor
    · rintro ((hw | hw) | hw)
      · exact hw.1
      · exact hPushN_sub hw
      · exact hw.1
    · intro hw
      by_cases hin : pecsLinEval u_f (π₁_f w) ≤ c_in_b
      · exact Or.inl (Or.inl ⟨hw, hin⟩)
      · by_cases hout : c_out_b ≤ pecsLinEval u_f (π₁_f w)
        · exact Or.inr ⟨hw, hout⟩
        · left; right
          have hw_f : π₁_f w ∈ K_f.carrier := by rw [← hImg_π₁f]; exact ⟨w, hw, rfl⟩
          have hw_raw_img : π₁_f w ∈ π_raw '' N_raw.carrier := by
            rw [hCarr_raw]; exact ⟨hw_f, by linarith, by linarith⟩
          obtain ⟨z_raw, hz_raw, hz_eq⟩ := hw_raw_img
          rw [← hImg_pos] at hz_raw
          obtain ⟨w_N, hw_N, rfl⟩ := hz_raw
          have hpush_c : pbtcPushLinear ι_N w_N ∈ K₁.carrier :=
            hPushN_sub ⟨w_N, hw_N, rfl⟩
          have hπ_eq : π₁_f (pbtcPushLinear ι_N w_N) = π₁_f w := by
            rw [hπ₁f_pushN w_N, hz_eq]
          exact ⟨w_N, hw_N, hInj_π₁f hpush_c hw hπ_eq⟩

  have hDisj_io : Disjoint K_inner_set K_outer_set := by
    rw [Set.disjoint_left]
    intro w h1 h2
    linarith [h1.2, h2.2]

  have hInter_inner : K_inner_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) =
      pbtcPushLinear ι_N '' (π_pos ⁻¹' B_in_raw ∩ N_pos.carrier) := by
    ext w
    constructor
    · rintro ⟨⟨_, hle⟩, ⟨w_N, hw_N, rfl⟩⟩
      refine ⟨w_N, ⟨?_, hw_N⟩, rfl⟩
      have hz_raw : π_pos w_N ∈ N_raw.carrier := by rw [← hImg_pos]; exact ⟨w_N, hw_N, rfl⟩
      have hm_raw : π_raw (π_pos w_N) ∈ π_raw '' N_raw.carrier := ⟨π_pos w_N, hz_raw, rfl⟩
      rw [hCarr_raw] at hm_raw
      rw [hπ₁f_pushN] at hle
      have heq : pecsLinEval u_f (π_raw (π_pos w_N)) = c_in_b := le_antisymm hle hm_raw.2.1
      have hz_bdry : π_pos w_N ∈ N_raw.bdryCarrier := by
        by_contra hnb
        linarith [(hEval_Int_raw (π_pos w_N) ⟨hz_raw, hnb⟩).1]
      exact ⟨hz_bdry, heq⟩
    · rintro ⟨w_N, ⟨hw_Bin, hw_N⟩, rfl⟩
      refine ⟨⟨hPushN_sub ⟨w_N, hw_N, rfl⟩, ?_⟩, ⟨w_N, hw_N, rfl⟩⟩
      rw [hπ₁f_pushN]
      exact le_of_eq (hEval_Bin (π_pos w_N) hw_Bin)

  have hInter_outer : K_outer_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) =
      pbtcPushLinear ι_N '' (π_pos ⁻¹' B_out_raw ∩ N_pos.carrier) := by
    ext w
    constructor
    · rintro ⟨⟨_, hge⟩, ⟨w_N, hw_N, rfl⟩⟩
      refine ⟨w_N, ⟨?_, hw_N⟩, rfl⟩
      have hz_raw : π_pos w_N ∈ N_raw.carrier := by rw [← hImg_pos]; exact ⟨w_N, hw_N, rfl⟩
      have hm_raw : π_raw (π_pos w_N) ∈ π_raw '' N_raw.carrier := ⟨π_pos w_N, hz_raw, rfl⟩
      rw [hCarr_raw] at hm_raw
      rw [hπ₁f_pushN] at hge
      have heq : pecsLinEval u_f (π_raw (π_pos w_N)) = c_out_b := le_antisymm hm_raw.2.2 hge
      have hz_bdry : π_pos w_N ∈ N_raw.bdryCarrier := by
        by_contra hnb
        linarith [(hEval_Int_raw (π_pos w_N) ⟨hz_raw, hnb⟩).2]
      exact ⟨hz_bdry, heq⟩
    · rintro ⟨w_N, ⟨hw_Bout, hw_N⟩, rfl⟩
      refine ⟨⟨hPushN_sub ⟨w_N, hw_N, rfl⟩, ?_⟩, ⟨w_N, hw_N, rfl⟩⟩
      rw [hπ₁f_pushN]
      exact le_of_eq (hEval_Bout (π_pos w_N) hw_Bout).symm

  have hPunc_inner : Φ_f '' (π₁_f '' K_inner_set) ⊆ pbtcOpenPuncture3 (6 / 64) := by
    rintro _ ⟨_, ⟨w, ⟨hw_c, hw_le⟩, rfl⟩, rfl⟩
    have hw_f : π₁_f w ∈ K_f.carrier := by rw [← hImg_π₁f]; exact ⟨w, hw_c, rfl⟩
    rcases hw_f with ⟨t, ht, hwt⟩
    have hw₀ := hWit_of_lin_le hwt (by linarith)
    have hosc := (abs_lt.mp (hLin_osc_of_wit ht hw₀ (π₁_f w) hwt)).1
    exact (hOpenPunc_iff (by norm_num) _).mpr (by linarith)

  have hPunc_outer : Φ_f '' (π₁_f '' K_outer_set) ⊆ (punctureBox3 (11 / 64))ᶜ := by
    rintro _ ⟨_, ⟨w, ⟨hw_c, hw_ge⟩, rfl⟩, rfl⟩ hbox
    have hw_f : π₁_f w ∈ K_f.carrier := by rw [← hImg_π₁f]; exact ⟨w, hw_c, rfl⟩
    rcases hw_f with ⟨t, ht, hwt⟩
    have hp_le : pecsPunctureDist (Φ_f (π₁_f w)) ≤ 11 / 64 := hBoxPunc_le (by norm_num) _ hbox
    have hw₀ : ∃ w₀ ∈ zhSimplexCarrier K_f.n (zhTetFinset t),
        pecsPunctureDist (Φ_f w₀) ≤ 15 / 64 := ⟨π₁_f w, hwt, by linarith⟩
    have hosc := (abs_lt.mp (hLin_osc_of_wit ht hw₀ (π₁_f w) hwt)).2
    linarith

  have hDisj_N_bdrybuf : Disjoint (pbtcPushLinear ι_N '' N_pos.carrier)
      (K₁.bdryCarrier ∪ {w : Fin K₁.n → ℝ |
        ∃ t ∈ Q_f.map (pbtcMapTet ι_f), w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w_N, hw_N, rfl⟩ hbad
    have hz_raw : π_pos w_N ∈ N_raw.carrier := by rw [← hImg_pos]; exact ⟨w_N, hw_N, rfl⟩
    have hm_raw : π_raw (π_pos w_N) ∈ π_raw '' N_raw.carrier := ⟨π_pos w_N, hz_raw, rfl⟩
    rw [hCarr_raw] at hm_raw
    have hmid := hm_raw.2
    rw [← hπ₁f_pushN w_N] at hmid
    rcases hbad with hbdry | ⟨t_m, ht_m, hw_tm⟩
    · have hm_b : π₁_f (pbtcPushLinear ι_N w_N) ∈ π₁_f '' K₁.bdryCarrier :=
        ⟨pbtcPushLinear ι_N w_N, hbdry, rfl⟩
      rw [hBdry_π₁f] at hm_b
      linarith [hBdryCarr_lt _ hm_b]
    · rw [List.mem_map] at ht_m
      obtain ⟨t_q, ht_q, rfl⟩ := ht_m
      have hπ_tq : π₁_f (pbtcPushLinear ι_N w_N) ∈ zhSimplexCarrier K_f.n (zhTetFinset t_q) := by
        refine hLin_maps_simplex π₁_f (zhTetFinset (pbtcMapTet ι_f t_q))
          (zhTetFinset t_q) (pbtcPushLinear ι_N w_N) hw_tm fun z hz => ?_
        simp only [zhTetFinset, pbtcMapTet, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          (rw [hπ₁f_single]; exact hSingle_mem (by simp [zhTetFinset]))
      have ht_q_mem : t_q ∈ K_f.tets := hBuf_f.1 t_q ht_q
      have hgt_all : ∀ v ∈ zhTetFinset t_q, c_out_g < u_f v := fun v hv =>
        hBufStar_gt t_q ht_q_mem ⟨t_q, ht_q, v, hv, hv⟩ v hv
      linarith [hLinEval_gt_of_forall hπ_tq hgt_all]

  exact ⟨K₁, ι_f, ι_N, π₁_f, K_inner_set, K_outer_set,
    hInj_ιf, hInj_ιN, hπ₁f_single, hπ₁f_pushN, hMan_K₁, hInj_π₁f,
    hImg_π₁f, hBdry_π₁f, ⟨φ_buf₁, hBuf_K₁⟩, hStar_N_K₁, hTets_N_K₁, hTets_tri_K₁,
    hComp_inner, hComp_outer, hUnion_K₁, hDisj_io,
    hInter_inner, hInter_outer, hPunc_inner, hPunc_outer, hDisj_N_bdrybuf⟩


theorem mhe_linear_star_man3_to_orientable_pl : (∀ (K : ZHCombMan3) (v : Fin K.n) (L_v : (Fin K.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
      (K.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
      (∃ t ∈ K.tets, v ∈ zhTetFinset t) →
      0 < δ →
      L_v (Pi.single v 1) = 0 →
      Set.InjOn L_v (K.closedStar v) →
      (∀ t ∈ K.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) →
      ((closedCube3 δ ⊆ L_v '' K.closedStar v →
        ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
          ContinuousOn φ_v (K.closedStar v) ∧
          IsZHChartPAOn (closedCube3 1) ψ_v ∧
          (∀ t ∈ K.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
          Set.MapsTo φ_v (K.closedStar v) (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (K.closedStar v) ∧
          (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' {w ∈ K.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
       ((L_v '' K.closedStar v ⊆ {x : R3 | 0 ≤ x 2} ∧
         {x : R3 | x ∈ closedCube3 δ ∧ 0 ≤ x 2} ⊆ L_v '' K.closedStar v ∧
         K.closedStar v ∩ K.bdryCarrier = {w ∈ K.closedStar v | (L_v w) 2 = 0}) →
        ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
          let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn φ_v (K.closedStar v) ∧
          IsZHChartPAOn H_plus ψ_v ∧
          (∀ t ∈ K.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
          Set.MapsTo φ_v (K.closedStar v) H_plus ∧
          Set.MapsTo ψ_v H_plus (K.closedStar v) ∧
          (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' (K.closedStar v ∩ K.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_v '' {w ∈ K.closedStar v | w v = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}))) →
    ∀ (K : ZHCombMan3) (isBdryV : Fin K.n → Prop) (B_set : Set (Fin K.n → ℝ))
      (L_star : Fin K.n → ((Fin K.n → ℝ) →ₗ[ℝ] R3)),
      K.tets ≠ [] →
      (K.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin K.n, ∃ t ∈ K.tets, v ∈ zhTetFinset t) →
      (∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, t₁ ≠ t₂ → ∀ a b c : Fin K.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) →
      B_set ⊆ K.carrier →
      (∀ w ∈ B_set, ∀ i : Fin K.n, 0 < w i → isBdryV i) →
      (∀ v : Fin K.n,
        L_star v (Pi.single v 1) = 0 ∧
        Set.InjOn (L_star v) (K.closedStar v) ∧
        (¬ isBdryV v →
          ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_star v '' K.closedStar v) ∧
        (isBdryV v →
          (∀ w ∈ K.closedStar v, 0 ≤ (L_star v w) 2 ∧ ((L_star v w) 2 = 0 ↔ w ∈ B_set)) ∧
          ∃ r : ℝ, 0 < r ∧ {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} ⊆ L_star v '' K.closedStar v)) →
      IsZHOrientablePLMan3 K ∧
      K.bdryCarrier = B_set ∧
      (∀ f : Finset (Fin K.n),
        K.isBdryFace f ↔
          f.card = 3 ∧ (∃ t ∈ K.tets, f ⊆ zhTetFinset t) ∧ zhSimplexCarrier K.n f ⊆ B_set) :=
by
  intro hStarCharts K isBdryV B_set L_star hNe hNodup hCard4 hVcov hOri hBsub hBsat hLstar
  classical

  
  
  
  have hTets_nodup : K.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup
  have hTet_inj : ∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    (List.nodup_map_iff_inj_on hTets_nodup).mp hNodup

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  have hNormSq : ∀ x : R3, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at h
    have h0 : ‖x.ofLp 0‖ ^ 2 = x 0 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have h1 : ‖x.ofLp 1‖ ^ 2 = x 1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have h2 : ‖x.ofLp 2‖ ^ 2 = x 2 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [h0, h1, h2] at h
    exact h

  have hSqSumPos : ∀ x : R3, x ≠ 0 → 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x hx
    rw [← hNormSq x]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)

  have hCubeSubBall : ∀ r : ℝ, 0 < r → closedCube3 (r / 2) ⊆ Metric.ball (0 : R3) r := by
    intro r hr x hx
    rw [Metric.mem_ball, dist_zero_right]
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    have hsq0 : x 0 ^ 2 ≤ (r / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
    have hsq1 : x 1 ^ 2 ≤ (r / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    have hsq2 : x 2 ^ 2 ≤ (r / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (x 2)]
    have hnsq := hNormSq x
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    nlinarith [norm_nonneg x]

  have hDet_cross : ∀ u v w : R3,
      det3Vec u v w =
        (crossR3 u v) 0 * w 0 + (crossR3 u v) 1 * w 1 + (crossR3 u v) 2 * w 2 := by
    intro u v w
    dsimp only [det3Vec, crossR3]
    rw [hMk0, hMk1, hMk2]
    ring

  have hCramerPoly : ∀ a₁ a₂ a₃ x : R3,
      (det3Vec x a₂ a₃) • a₁ + (det3Vec a₁ x a₃) • a₂ + (det3Vec a₁ a₂ x) • a₃ =
        (det3Vec a₁ a₂ a₃) • x := by
    intro a₁ a₂ a₃ x
    ext i
    fin_cases i
    · change det3Vec x a₂ a₃ * a₁ 0 + det3Vec a₁ x a₃ * a₂ 0 + det3Vec a₁ a₂ x * a₃ 0 =
        det3Vec a₁ a₂ a₃ * x 0
      dsimp only [det3Vec]; ring
    · change det3Vec x a₂ a₃ * a₁ 1 + det3Vec a₁ x a₃ * a₂ 1 + det3Vec a₁ a₂ x * a₃ 1 =
        det3Vec a₁ a₂ a₃ * x 1
      dsimp only [det3Vec]; ring
    · change det3Vec x a₂ a₃ * a₁ 2 + det3Vec a₁ x a₃ * a₂ 2 + det3Vec a₁ a₂ x * a₃ 2 =
        det3Vec a₁ a₂ a₃ * x 2
      dsimp only [det3Vec]; ring

  have hR3_sum_apply : ∀ {α : Type} (s : Finset α) (g : α → R3) (i : Fin 3),
      (∑ u ∈ s, g u) i = ∑ u ∈ s, g u i := by
    intro α s g i
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s _ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change g a i + (∑ u ∈ s, g u) i = g a i + ∑ u ∈ s, g u i
      rw [ih]

  have hSingle_mem_simp : ∀ {s : Finset (Fin K.n)} {u : Fin K.n},
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier K.n s := by
    intro s u hu
    refine ⟨fun i => ?_, Fintype.sum_pi_single' u (1 : ℝ), fun i hi => ?_⟩
    · by_cases h : i = u <;> simp [h]
    · have hne : i ≠ u := fun h => hi (h ▸ hu)
      exact Pi.single_eq_of_ne hne 1

  have hSimp_mono : ∀ {s₁ s₂ : Finset (Fin K.n)},
      s₁ ⊆ s₂ → zhSimplexCarrier K.n s₁ ⊆ zhSimplexCarrier K.n s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun his => hi (hsub his))⟩

  have hSimp_sum_eq : ∀ {s : Finset (Fin K.n)} {w : Fin K.n → ℝ},
      w ∈ zhSimplexCarrier K.n s → w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
    intro s w hw
    ext j
    rw [Finset.sum_apply]
    have hite : ∀ i : Fin K.n, (w i • Pi.single i (1 : ℝ)) j = if i = j then w j else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    simp_rw [hite, Finset.sum_ite_eq']
    split_ifs with hjs
    · rfl
    · exact hw.2.2 j hjs

  have hMap_simp_sum : ∀ (L : (Fin K.n → ℝ) →ₗ[ℝ] R3) {s : Finset (Fin K.n)} {w : Fin K.n → ℝ},
      w ∈ zhSimplexCarrier K.n s → L w = ∑ i ∈ s, w i • L (Pi.single i 1) := by
    intro L s w hw
    conv_lhs => rw [hSimp_sum_eq hw]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => L.map_smul (w i) (Pi.single i 1)

  have hComp_simp : ∀ s : Finset (Fin K.n), IsCompact (zhSimplexCarrier K.n s) := by
    intro s
    let K_box : Set (Fin K.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl_simp : IsClosed (zhSimplexCarrier K.n s) := by
      have hEq : zhSimplexCarrier K.n s =
          (⋂ i : Fin K.n, {w : Fin K.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin K.n → ℝ | (∑ i : Fin K.n, w i) = 1} ∩
          (⋂ i : Fin K.n, {w : Fin K.n → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · have hUniv : {w : Fin K.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [hUniv]; exact isClosed_univ
      · have hZero : {w : Fin K.n → ℝ | i ∉ s → w i = 0} = {w : Fin K.n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩

  
  
  
  have hCard3_le : ∀ a b c : Fin K.n, ({a, b, c} : Finset (Fin K.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin K.n)).card
        ≤ ({b, c} : Finset (Fin K.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin K.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by rw [Finset.card_singleton]

  have hTetDet_ne : ∀ (v : Fin K.n) (L_v : (Fin K.n → ℝ) →ₗ[ℝ] R3),
      Set.InjOn L_v (K.closedStar v) →
      ∀ q : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
        (zhTetFinset q).card = 4 →
        zhSimplexCarrier K.n (zhTetFinset q) ⊆ K.closedStar v →
        pkstTetDetL L_v q ≠ 0 := by
    intro v L_v hInj q hq_card hq_sub hDet0
    rcases q with ⟨q₀, q₁, q₂, q₃⟩
    have h01 : q₀ ≠ q₁ := by
      intro h; subst h
      have hle : (zhTetFinset (q₀, q₀, q₂, q₃)).card ≤ 3 := by
        simpa [zhTetFinset] using hCard3_le q₀ q₂ q₃
      omega
    have h02 : q₀ ≠ q₂ := by
      intro h; subst h
      have hEq : zhTetFinset (q₀, q₁, q₀, q₃) = {q₀, q₁, q₃} := by
        ext x; simp [zhTetFinset]; tauto
      have hle := hEq ▸ hCard3_le q₀ q₁ q₃
      omega
    have h03 : q₀ ≠ q₃ := by
      intro h; subst h
      have hEq : zhTetFinset (q₀, q₁, q₂, q₀) = {q₀, q₁, q₂} := by
        ext x; simp [zhTetFinset]; tauto
      have hle := hEq ▸ hCard3_le q₀ q₁ q₂
      omega
    have h12 : q₁ ≠ q₂ := by
      intro h; subst h
      have hEq : zhTetFinset (q₀, q₁, q₁, q₃) = {q₀, q₁, q₃} := by
        ext x; simp [zhTetFinset]
      have hle := hEq ▸ hCard3_le q₀ q₁ q₃
      omega
    have h13 : q₁ ≠ q₃ := by
      intro h; subst h
      have hEq : zhTetFinset (q₀, q₁, q₂, q₁) = {q₀, q₁, q₂} := by
        ext x; simp [zhTetFinset]; tauto
      have hle := hEq ▸ hCard3_le q₀ q₁ q₂
      omega
    have h23 : q₂ ≠ q₃ := by
      intro h; subst h
      have hEq : zhTetFinset (q₀, q₁, q₂, q₂) = {q₀, q₁, q₂} := by
        ext x; simp [zhTetFinset]
      have hle := hEq ▸ hCard3_le q₀ q₁ q₂
      omega
    have hEmb_eq : ∀ u : R3,
        zhStdTetEmbed K.n (q₀, q₁, q₂, q₃) u =
          (1 - u 0 - u 1 - u 2) • Pi.single q₀ (1 : ℝ) +
          u 0 • Pi.single q₁ (1 : ℝ) +
          u 1 • Pi.single q₂ (1 : ℝ) +
          u 2 • Pi.single q₃ (1 : ℝ) := fun _ => rfl
    have hEmb_mem : ∀ u ∈ stdTetSet3,
        zhStdTetEmbed K.n (q₀, q₁, q₂, q₃) u ∈ K.closedStar v := by
      intro u hu
      apply hq_sub
      rcases hu with ⟨hu0, hu1, hu2, husum⟩
      have hu_rem : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · rw [hEmb_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
        · exact mul_nonneg hu_rem (by by_cases h : i = q₀ <;> simp [h])
        · exact mul_nonneg hu0 (by by_cases h : i = q₁ <;> simp [h])
        · exact mul_nonneg hu1 (by by_cases h : i = q₂ <;> simp [h])
        · exact mul_nonneg hu2 (by by_cases h : i = q₃ <;> simp [h])
      · rw [hEmb_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
        ring
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hi0, hi1, hi2, hi3⟩
        rw [hEmb_eq]
        simp [hi0, hi1, hi2, hi3]
    have hEmb_read : ∀ u : R3,
        zhStdTetEmbed K.n (q₀, q₁, q₂, q₃) u q₁ = u 0 ∧
        zhStdTetEmbed K.n (q₀, q₁, q₂, q₃) u q₂ = u 1 ∧
        zhStdTetEmbed K.n (q₀, q₁, q₂, q₃) u q₃ = u 2 := by
      intro u
      rw [hEmb_eq]
      refine ⟨?_, ?_, ?_⟩
      · simp [h01.symm, h12, h13]
      · simp [h02.symm, h12.symm, h23]
      · simp [h03.symm, h13.symm, h23.symm]
    let p₀ : R3 := L_v (Pi.single q₀ 1)
    let a₁ : R3 := L_v (Pi.single q₁ 1) - p₀
    let a₂ : R3 := L_v (Pi.single q₂ 1) - p₀
    let a₃ : R3 := L_v (Pi.single q₃ 1) - p₀
    have hLv_emb : ∀ u : R3,
        L_v (zhStdTetEmbed K.n (q₀, q₁, q₂, q₃) u) =
          p₀ + u 0 • a₁ + u 1 • a₂ + u 2 • a₃ := by
      intro u
      rw [hEmb_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      ext i
      change (1 - u 0 - u 1 - u 2) * p₀ i + u 0 * L_v (Pi.single q₁ 1) i +
          u 1 * L_v (Pi.single q₂ 1) i + u 2 * L_v (Pi.single q₃ 1) i =
        p₀ i + u 0 * (L_v (Pi.single q₁ 1) i - p₀ i) +
          u 1 * (L_v (Pi.single q₂ 1) i - p₀ i) + u 2 * (L_v (Pi.single q₃ 1) i - p₀ i)
      ring
    have hKer : ∀ d : R3, d 0 • a₁ + d 1 • a₂ + d 2 • a₃ = 0 → d = 0 := by
      intro d hd_zero
      let u_c : R3 := BraidClosure.mkR3 (1 / 4) (1 / 4) (1 / 4)
      let M : ℝ := 1 + |d 0| + |d 1| + |d 2|
      have hM_pos : 0 < M := by
        dsimp only [M]; linarith [abs_nonneg (d 0), abs_nonneg (d 1), abs_nonneg (d 2)]
      let ε : ℝ := 1 / (16 * M)
      have hε_pos : 0 < ε := div_pos zero_lt_one (by linarith)
      have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
      let u' : R3 := u_c + ε • d
      have hBound : ∀ i : Fin 3, |ε * d i| ≤ 1 / 16 := by
        intro i
        have hdi : |d i| ≤ M := by
          fin_cases i
          · change |d 0| ≤ M; dsimp only [M]; linarith [abs_nonneg (d 1), abs_nonneg (d 2)]
          · change |d 1| ≤ M; dsimp only [M]; linarith [abs_nonneg (d 0), abs_nonneg (d 2)]
          · change |d 2| ≤ M; dsimp only [M]; linarith [abs_nonneg (d 0), abs_nonneg (d 1)]
        rw [abs_mul, abs_of_pos hε_pos]
        calc ε * |d i|
            ≤ ε * M := mul_le_mul_of_nonneg_left hdi (le_of_lt hε_pos)
          _ = 1 / 16 := by
              dsimp only [ε]
              have hM_ne : M ≠ 0 := ne_of_gt hM_pos
              field_simp [hM_ne]
      have hb0 := abs_le.mp (hBound 0)
      have hb1 := abs_le.mp (hBound 1)
      have hb2 := abs_le.mp (hBound 2)
      have huc_mem : u_c ∈ stdTetSet3 := by
        change 0 ≤ (1 / 4 : ℝ) ∧ 0 ≤ (1 / 4 : ℝ) ∧ 0 ≤ (1 / 4 : ℝ) ∧
          (1 / 4 : ℝ) + 1 / 4 + 1 / 4 ≤ 1
        norm_num
      have hu'_mem : u' ∈ stdTetSet3 := by
        have hu'0 : u' 0 = 1 / 4 + ε * d 0 := rfl
        have hu'1 : u' 1 = 1 / 4 + ε * d 1 := rfl
        have hu'2 : u' 2 = 1 / 4 + ε * d 2 := rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hu'0]; linarith
        · rw [hu'1]; linarith
        · rw [hu'2]; linarith
        · rw [hu'0, hu'1, hu'2]; linarith
      have hLv_eq : L_v (zhStdTetEmbed K.n (q₀, q₁, q₂, q₃) u') =
          L_v (zhStdTetEmbed K.n (q₀, q₁, q₂, q₃) u_c) := by
        rw [hLv_emb u', hLv_emb u_c]
        have hu'0 : u' 0 = u_c 0 + ε * d 0 := rfl
        have hu'1 : u' 1 = u_c 1 + ε * d 1 := rfl
        have hu'2 : u' 2 = u_c 2 + ε * d 2 := rfl
        have hSplit :
            p₀ + u' 0 • a₁ + u' 1 • a₂ + u' 2 • a₃ =
              (p₀ + u_c 0 • a₁ + u_c 1 • a₂ + u_c 2 • a₃) +
                ε • (d 0 • a₁ + d 1 • a₂ + d 2 • a₃) := by
          rw [hu'0, hu'1, hu'2]
          ext i
          change p₀ i + (u_c 0 + ε * d 0) * a₁ i + (u_c 1 + ε * d 1) * a₂ i +
              (u_c 2 + ε * d 2) * a₃ i =
            (p₀ i + u_c 0 * a₁ i + u_c 1 * a₂ i + u_c 2 * a₃ i) +
              ε * (d 0 * a₁ i + d 1 * a₂ i + d 2 * a₃ i)
          ring
        rw [hSplit, hd_zero, smul_zero, add_zero]
      have hw_eq : zhStdTetEmbed K.n (q₀, q₁, q₂, q₃) u' =
          zhStdTetEmbed K.n (q₀, q₁, q₂, q₃) u_c :=
        hInj (hEmb_mem u' hu'_mem) (hEmb_mem u_c huc_mem) hLv_eq
      have hr' := hEmb_read u'
      have hrc := hEmb_read u_c
      rw [hw_eq] at hr'
      have heq0 : u_c 0 + ε * d 0 = u_c 0 := hr'.1.symm.trans hrc.1
      have heq1 : u_c 1 + ε * d 1 = u_c 1 := hr'.2.1.symm.trans hrc.2.1
      have heq2 : u_c 2 + ε * d 2 = u_c 2 := hr'.2.2.symm.trans hrc.2.2
      have hd0 : d 0 = 0 := (mul_eq_zero.mp (by linarith : ε * d 0 = 0)).resolve_left hε_ne
      have hd1 : d 1 = 0 := (mul_eq_zero.mp (by linarith : ε * d 1 = 0)).resolve_left hε_ne
      have hd2 : d 2 = 0 := (mul_eq_zero.mp (by linarith : ε * d 2 = 0)).resolve_left hε_ne
      ext i
      fin_cases i
      · exact hd0
      · exact hd1
      · exact hd2
    change det3Vec a₁ a₂ a₃ = 0 at hDet0
    by_cases ha1 : a₁ = 0
    · let d : R3 := BraidClosure.mkR3 1 0 0
      have hd_z : d 0 • a₁ + d 1 • a₂ + d 2 • a₃ = 0 := by
        dsimp only [d]; rw [hMk0, hMk1, hMk2, ha1]; simp
      have hd_eq0 := hKer d hd_z
      have h10 : (1 : ℝ) = 0 := by
        calc (1 : ℝ) = d 0 := rfl
          _ = (0 : R3) 0 := by rw [hd_eq0]
          _ = 0 := rfl
      norm_num at h10
    · by_cases hcr : crossR3 a₁ a₂ = 0
      · have hs_pos : 0 < a₁ 0 ^ 2 + a₁ 1 ^ 2 + a₁ 2 ^ 2 := hSqSumPos a₁ ha1
        have hcr0 : a₁ 1 * a₂ 2 - a₁ 2 * a₂ 1 = 0 := by
          calc a₁ 1 * a₂ 2 - a₁ 2 * a₂ 1 = (crossR3 a₁ a₂) 0 := rfl
            _ = (0 : R3) 0 := by rw [hcr]
            _ = 0 := rfl
        have hcr1 : a₁ 2 * a₂ 0 - a₁ 0 * a₂ 2 = 0 := by
          calc a₁ 2 * a₂ 0 - a₁ 0 * a₂ 2 = (crossR3 a₁ a₂) 1 := rfl
            _ = (0 : R3) 1 := by rw [hcr]
            _ = 0 := rfl
        have hcr2 : a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0 = 0 := by
          calc a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0 = (crossR3 a₁ a₂) 2 := rfl
            _ = (0 : R3) 2 := by rw [hcr]
            _ = 0 := rfl
        let s : ℝ := a₁ 0 ^ 2 + a₁ 1 ^ 2 + a₁ 2 ^ 2
        let d : R3 := BraidClosure.mkR3 (-(a₁ 0 * a₂ 0 + a₁ 1 * a₂ 1 + a₁ 2 * a₂ 2)) s 0
        have hd_z : d 0 • a₁ + d 1 • a₂ + d 2 • a₃ = 0 := by
          ext i
          fin_cases i
          · change -(a₁ 0 * a₂ 0 + a₁ 1 * a₂ 1 + a₁ 2 * a₂ 2) * a₁ 0 + s * a₂ 0 + 0 * a₃ 0 = 0
            dsimp only [s]
            calc -(a₁ 0 * a₂ 0 + a₁ 1 * a₂ 1 + a₁ 2 * a₂ 2) * a₁ 0 +
                  (a₁ 0 ^ 2 + a₁ 1 ^ 2 + a₁ 2 ^ 2) * a₂ 0 + 0 * a₃ 0
                = -a₁ 1 * (a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0) + a₁ 2 * (a₁ 2 * a₂ 0 - a₁ 0 * a₂ 2) := by ring
              _ = 0 := by rw [hcr2, hcr1]; ring
          · change -(a₁ 0 * a₂ 0 + a₁ 1 * a₂ 1 + a₁ 2 * a₂ 2) * a₁ 1 + s * a₂ 1 + 0 * a₃ 1 = 0
            dsimp only [s]
            calc -(a₁ 0 * a₂ 0 + a₁ 1 * a₂ 1 + a₁ 2 * a₂ 2) * a₁ 1 +
                  (a₁ 0 ^ 2 + a₁ 1 ^ 2 + a₁ 2 ^ 2) * a₂ 1 + 0 * a₃ 1
                = a₁ 0 * (a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0) - a₁ 2 * (a₁ 1 * a₂ 2 - a₁ 2 * a₂ 1) := by ring
              _ = 0 := by rw [hcr2, hcr0]; ring
          · change -(a₁ 0 * a₂ 0 + a₁ 1 * a₂ 1 + a₁ 2 * a₂ 2) * a₁ 2 + s * a₂ 2 + 0 * a₃ 2 = 0
            dsimp only [s]
            calc -(a₁ 0 * a₂ 0 + a₁ 1 * a₂ 1 + a₁ 2 * a₂ 2) * a₁ 2 +
                  (a₁ 0 ^ 2 + a₁ 1 ^ 2 + a₁ 2 ^ 2) * a₂ 2 + 0 * a₃ 2
                = -a₁ 0 * (a₁ 2 * a₂ 0 - a₁ 0 * a₂ 2) + a₁ 1 * (a₁ 1 * a₂ 2 - a₁ 2 * a₂ 1) := by ring
              _ = 0 := by rw [hcr1, hcr0]; ring
        have hd_eq0 := hKer d hd_z
        have hs0 : s = 0 := by
          calc s = d 1 := rfl
            _ = (0 : R3) 1 := by rw [hd_eq0]
            _ = 0 := rfl
        linarith
      · let nf : R3 := crossR3 a₁ a₂
        have hS_pos : 0 < nf 0 ^ 2 + nf 1 ^ 2 + nf 2 ^ 2 := hSqSumPos nf hcr
        have hDet_nf : det3Vec a₁ a₂ nf = nf 0 ^ 2 + nf 1 ^ 2 + nf 2 ^ 2 := by
          rw [hDet_cross]; dsimp only [nf]; ring
        let d : R3 := BraidClosure.mkR3 (det3Vec a₃ a₂ nf) (det3Vec a₁ a₃ nf) (-det3Vec a₁ a₂ nf)
        have hd_z : d 0 • a₁ + d 1 • a₂ + d 2 • a₃ = 0 := by
          have hCr := hCramerPoly a₁ a₂ nf a₃
          rw [hDet0, zero_smul, add_zero] at hCr
          dsimp only [d]; rw [hMk0, hMk1, hMk2]
          calc det3Vec a₃ a₂ nf • a₁ + det3Vec a₁ a₃ nf • a₂ + (-det3Vec a₁ a₂ nf) • a₃
              = (det3Vec a₃ a₂ nf • a₁ + det3Vec a₁ a₃ nf • a₂) - det3Vec a₁ a₂ nf • a₃ := by
                  rw [neg_smul, sub_eq_add_neg]
            _ = 0 := by rw [hCr, sub_self]
        have hd_eq0 := hKer d hd_z
        have hS0 : -det3Vec a₁ a₂ nf = 0 := by
          calc -det3Vec a₁ a₂ nf = d 2 := rfl
            _ = (0 : R3) 2 := by rw [hd_eq0]
            _ = 0 := rfl
        linarith

  have hFourthVert : ∀ (v u₁ u₂ : Fin K.n),
      v ≠ u₁ → v ≠ u₂ → u₁ ≠ u₂ →
      ∀ t ∈ K.tets, ({v, u₁, u₂} : Finset (Fin K.n)) ⊆ zhTetFinset t →
        ∃ d : Fin K.n,
          d ∉ ({v, u₁, u₂} : Finset (Fin K.n)) ∧
          zhTetFinset t = insert d {v, u₁, u₂} ∧
          det3Vec (L_star v (Pi.single u₁ 1)) (L_star v (Pi.single u₂ 1))
            (L_star v (Pi.single d 1)) ≠ 0 := by
    intro v u₁ u₂ hvu₁ hvu₂ hu₁u₂ t ht hf_sub
    let f : Finset (Fin K.n) := {v, u₁, u₂}
    have hf_card : f.card = 3 := by
      have hv_not : v ∉ ({u₁, u₂} : Finset (Fin K.n)) := by simp [hvu₁, hvu₂]
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_pair hu₁u₂]
    have hsdiff_card : (zhTetFinset t \ f).card = 1 := by
      rw [Finset.card_sdiff_of_subset hf_sub, hCard4 t ht, hf_card]
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hd_mem : d ∈ zhTetFinset t \ f := hd_eq ▸ Finset.mem_singleton_self d
    have hd_not : d ∉ f := (Finset.mem_sdiff.mp hd_mem).2
    have hSet_eq : zhTetFinset t = insert d f := by
      calc zhTetFinset t = (zhTetFinset t \ f) ∪ f := (Finset.sdiff_union_of_subset hf_sub).symm
        _ = {d} ∪ f := by rw [hd_eq]
        _ = insert d f := Finset.singleton_union d f
    refine ⟨d, hd_not, hSet_eq, ?_⟩
    have hTuple_set : zhTetFinset (v, u₁, u₂, d) = zhTetFinset t := by
      rw [hSet_eq]
      ext x; simp [zhTetFinset, f]; tauto
    have hvt : v ∈ zhTetFinset t := hf_sub (by simp)
    have hDet := hTetDet_ne v (L_star v) (hLstar v).2.1 (v, u₁, u₂, d)
      (by rw [hTuple_set]; exact hCard4 t ht)
      (by rw [hTuple_set]; exact fun w hw => ⟨t, ht, hvt, hw⟩)
    dsimp only [pkstTetDetL] at hDet
    rw [(hLstar v).1, sub_zero, sub_zero, sub_zero] at hDet
    exact hDet

  have hSideUnique : ∀ (v u₁ u₂ : Fin K.n),
      v ≠ u₁ → v ≠ u₂ → u₁ ≠ u₂ →
      ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, ∀ (d₁ d₂ : Fin K.n),
        let f : Finset (Fin K.n) := {v, u₁, u₂}
        let L_v := L_star v
        let p₁ : R3 := L_v (Pi.single u₁ 1)
        let p₂ : R3 := L_v (Pi.single u₂ 1)
        d₁ ∉ f → d₂ ∉ f →
        zhTetFinset t₁ = insert d₁ f →
        zhTetFinset t₂ = insert d₂ f →
        0 < σ * det3Vec p₁ p₂ (L_v (Pi.single d₁ 1)) →
        0 < σ * det3Vec p₁ p₂ (L_v (Pi.single d₂ 1)) →
        t₁ = t₂ := by
    intro v u₁ u₂ hvu₁ hvu₂ hu₁u₂ σ hσ t₁ ht₁ t₂ ht₂ d₁ d₂ f L_v p₁ p₂
      hd₁ hd₂ hSet₁ hSet₂ hPos₁ hPos₂
    let pd₁ : R3 := L_v (Pi.single d₁ 1)
    let pd₂ : R3 := L_v (Pi.single d₂ 1)
    let D₁ : ℝ := σ * det3Vec p₁ p₂ pd₁
    let D₂ : ℝ := σ * det3Vec p₁ p₂ pd₂
    have hD₁_pos : 0 < D₁ := hPos₁
    have hD₂_pos : 0 < D₂ := hPos₂
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    let nf : R3 := crossR3 p₁ p₂
    have hnf_ne : nf ≠ 0 := by
      intro h0
      have hDet0 : det3Vec p₁ p₂ pd₁ = 0 := by
        rw [hDet_cross]; change nf 0 * pd₁ 0 + nf 1 * pd₁ 1 + nf 2 * pd₁ 2 = 0
        rw [h0]; simp
      dsimp only [D₁, pd₁] at hD₁_pos
      rw [hDet0, mul_zero] at hD₁_pos
      linarith
    let Sf : ℝ := nf 0 ^ 2 + nf 1 ^ 2 + nf 2 ^ 2
    have hSf_pos : 0 < Sf := hSqSumPos nf hnf_ne
    have hDet_nf : det3Vec p₁ p₂ nf = Sf := by
      rw [hDet_cross]; dsimp only [nf, Sf]; ring
    let M : ℝ := 1 + |det3Vec nf p₂ pd₁| + |det3Vec p₁ nf pd₁| +
      |det3Vec nf p₂ pd₂| + |det3Vec p₁ nf pd₂| + Sf
    have hM_pos : 0 < M := by
      dsimp only [M]
      linarith [abs_nonneg (det3Vec nf p₂ pd₁), abs_nonneg (det3Vec p₁ nf pd₁),
        abs_nonneg (det3Vec nf p₂ pd₂), abs_nonneg (det3Vec p₁ nf pd₂)]
    let ε : ℝ := min D₁ D₂ / (8 * M)
    have hε_pos : 0 < ε := div_pos (lt_min hD₁_pos hD₂_pos) (by linarith)
    have hε_mul : ε * (8 * M) = min D₁ D₂ := div_mul_cancel₀ _ (by linarith)
    let y : R3 := (1 / 4 : ℝ) • p₁ + (1 / 4 : ℝ) • p₂ + (σ * ε) • nf
    have hBaryEx : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (d : Fin K.n),
        t ∈ K.tets → d ∉ f → zhTetFinset t = insert d f →
        let pd := L_v (Pi.single d 1)
        let D := σ * det3Vec p₁ p₂ pd
        0 < D →
        8 * (ε * (|det3Vec nf p₂ pd| + |det3Vec p₁ nf pd| + Sf)) ≤ D →
        ∃ w ∈ zhSimplexCarrier K.n (zhTetFinset t),
          w ∈ K.closedStar v ∧ L_v w = y ∧ 0 < w d := by
      intro t d ht hd_not hSet pd D hD_pos hBnd
      let Dk : ℝ := det3Vec p₁ p₂ pd
      have hDk_ne : Dk ≠ 0 := by
        intro h0; dsimp only [D] at hD_pos; change 0 < σ * Dk at hD_pos
        rw [h0, mul_zero] at hD_pos; linarith
      let b₁ : ℝ := det3Vec y p₂ pd / Dk
      let b₂ : ℝ := det3Vec p₁ y pd / Dk
      let b₃ : ℝ := det3Vec p₁ p₂ y / Dk
      let b₀ : ℝ := 1 - b₁ - b₂ - b₃
      have hNum1 : σ * det3Vec y p₂ pd = (1 / 4) * D + ε * det3Vec nf p₂ pd := by
        dsimp only [D]
        rcases hσ with rfl | rfl <;>
          (dsimp only [y, det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      have hNum2 : σ * det3Vec p₁ y pd = (1 / 4) * D + ε * det3Vec p₁ nf pd := by
        dsimp only [D]
        rcases hσ with rfl | rfl <;>
          (dsimp only [y, det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      have hNum3 : σ * det3Vec p₁ p₂ y = ε * Sf := by
        rw [← hDet_nf]
        rcases hσ with rfl | rfl <;>
          (dsimp only [y, det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      have hb₁_eq : b₁ = ((1 / 4) * D + ε * det3Vec nf p₂ pd) / D := by
        dsimp only [b₁, D, Dk]
        rw [← mul_div_mul_left (det3Vec y p₂ pd) (det3Vec p₁ p₂ pd) hσ_ne, hNum1]
      have hb₂_eq : b₂ = ((1 / 4) * D + ε * det3Vec p₁ nf pd) / D := by
        dsimp only [b₂, D, Dk]
        rw [← mul_div_mul_left (det3Vec p₁ y pd) (det3Vec p₁ p₂ pd) hσ_ne, hNum2]
      have hb₃_eq : b₃ = (ε * Sf) / D := by
        dsimp only [b₃, D, Dk]
        rw [← mul_div_mul_left (det3Vec p₁ p₂ y) (det3Vec p₁ p₂ pd) hσ_ne, hNum3]
      have hb₁_pos : 0 < b₁ := by
        rw [hb₁_eq]
        refine div_pos ?_ hD_pos
        have := neg_abs_le (det3Vec nf p₂ pd)
        nlinarith [abs_nonneg (det3Vec p₁ nf pd)]
      have hb₂_pos : 0 < b₂ := by
        rw [hb₂_eq]
        refine div_pos ?_ hD_pos
        have := neg_abs_le (det3Vec p₁ nf pd)
        nlinarith [abs_nonneg (det3Vec nf p₂ pd)]
      have hb₃_pos : 0 < b₃ := by
        rw [hb₃_eq]; exact div_pos (mul_pos hε_pos hSf_pos) hD_pos
      have hb₀_pos : 0 < b₀ := by
        dsimp only [b₀]
        rw [hb₁_eq, hb₂_eq, hb₃_eq]
        have hSum :
            ((1 / 4) * D + ε * det3Vec nf p₂ pd) / D +
            ((1 / 4) * D + ε * det3Vec p₁ nf pd) / D +
            (ε * Sf) / D < 1 := by
          rw [← add_div, ← add_div, div_lt_one hD_pos]
          have := le_abs_self (det3Vec nf p₂ pd)
          have := le_abs_self (det3Vec p₁ nf pd)
          nlinarith
        linarith
      let w : Fin K.n → ℝ :=
        b₀ • Pi.single v 1 + b₁ • Pi.single u₁ 1 + b₂ • Pi.single u₂ 1 + b₃ • Pi.single d 1
      have hw_simp : w ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · dsimp only [w]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
          · exact mul_nonneg (le_of_lt hb₀_pos) (by by_cases h : i = v <;> simp [h])
          · exact mul_nonneg (le_of_lt hb₁_pos) (by by_cases h : i = u₁ <;> simp [h])
          · exact mul_nonneg (le_of_lt hb₂_pos) (by by_cases h : i = u₂ <;> simp [h])
          · exact mul_nonneg (le_of_lt hb₃_pos) (by by_cases h : i = d <;> simp [h])
        · dsimp only [w]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
          dsimp only [b₀]; ring
        · rw [hSet] at hi
          simp only [f, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases hi with ⟨hid, hiv, hiu₁, hiu₂⟩
          dsimp only [w]
          simp [hid, hiv, hiu₁, hiu₂]
      have hvt : v ∈ zhTetFinset t := by rw [hSet]; simp [f]
      have hLw : L_v w = y := by
        dsimp only [w]
        rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          (hLstar v).1, smul_zero, zero_add]
        change b₁ • p₁ + b₂ • p₂ + b₃ • pd = y
        have hCr := congrArg (fun z : R3 => Dk⁻¹ • z) (hCramerPoly p₁ p₂ pd y)
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          inv_mul_cancel₀ hDk_ne, one_smul] at hCr
        simpa only [b₁, b₂, b₃, div_eq_inv_mul, mul_comm] using hCr
      have hwd : 0 < w d := by
        simp only [f, Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
        rcases hd_not with ⟨hdv, hdu₁, hdu₂⟩
        have hwd_eq : w d = b₃ := by
          dsimp only [w]; simp [hdv, hdu₁, hdu₂]
        rwa [hwd_eq]
      exact ⟨w, hw_simp, ⟨t, ht, hvt, hw_simp⟩, hLw, hwd⟩
    obtain ⟨w₁, _, hw₁_star, hw₁_L, hw₁_d⟩ := hBaryEx t₁ d₁ ht₁ hd₁ hSet₁ hD₁_pos (by
      have h1 : |det3Vec nf p₂ pd₁| + |det3Vec p₁ nf pd₁| + Sf ≤ M := by
        dsimp only [M]; linarith [abs_nonneg (det3Vec nf p₂ pd₂), abs_nonneg (det3Vec p₁ nf pd₂)]
      have h2 : min D₁ D₂ ≤ D₁ := min_le_left _ _
      nlinarith [hε_pos, hε_mul])
    obtain ⟨w₂, hw₂_simp, hw₂_star, hw₂_L, _⟩ := hBaryEx t₂ d₂ ht₂ hd₂ hSet₂ hD₂_pos (by
      have h1 : |det3Vec nf p₂ pd₂| + |det3Vec p₁ nf pd₂| + Sf ≤ M := by
        dsimp only [M]; linarith [abs_nonneg (det3Vec nf p₂ pd₁), abs_nonneg (det3Vec p₁ nf pd₁)]
      have h2 : min D₁ D₂ ≤ D₂ := min_le_right _ _
      nlinarith [hε_pos, hε_mul])
    have hw_eq : w₁ = w₂ := (hLstar v).2.1 hw₁_star hw₂_star (hw₁_L.trans hw₂_L.symm)
    have hd_eq : d₁ = d₂ := by
      by_contra hne
      have hd₁_not : d₁ ∉ zhTetFinset t₂ := by
        rw [hSet₂]; simp [hne, hd₁]
      have hw₂_zero : w₂ d₁ = 0 := hw₂_simp.2.2 d₁ hd₁_not
      rw [← hw_eq] at hw₂_zero
      linarith
    exact hTet_inj t₁ ht₁ t₂ ht₂ (by rw [hSet₁, hSet₂, hd_eq])

  
  
  
  have hNormalRay : ∀ (v u₁ u₂ : Fin K.n) (U_cov : Set R3) (σ : ℝ),
      let f : Finset (Fin K.n) := {v, u₁, u₂}
      let L_v := L_star v
      let p₁ : R3 := L_v (Pi.single u₁ 1)
      let p₂ : R3 := L_v (Pi.single u₂ 1)
      v ≠ u₁ → v ≠ u₂ → u₁ ≠ u₂ →
      crossR3 p₁ p₂ ≠ 0 →
      (∃ t₀ ∈ K.tets, f ⊆ zhTetFinset t₀) →
      (σ = 1 ∨ σ = -1) →
      U_cov ⊆ L_v '' K.closedStar v →
      (∃ s : ℝ, 0 < s ∧ s < 1 / 3 ∧ s • (p₁ + p₂) ∈ interior U_cov) →
      ∃ t ∈ K.tets, ∃ d : Fin K.n,
        d ∉ f ∧ zhTetFinset t = insert d f ∧
        0 < σ * det3Vec p₁ p₂ (L_v (Pi.single d 1)) := by
    intro v u₁ u₂ U_cov σ f L_v p₁ p₂ hvu₁ hvu₂ hu₁u₂ hnf_ne ⟨t₀, ht₀, hf_sub₀⟩ hσ hU_sub
      ⟨s, hs_pos, hs_lt, hc_int⟩
    let nonF := K.tets.toFinset.filter (fun t => v ∈ zhTetFinset t ∧ ¬ (f ⊆ zhTetFinset t))
    let K_non_f : Set R3 := ⋃ t ∈ nonF, L_v '' zhSimplexCarrier K.n (zhTetFinset t)
    have hCl_nonF : IsClosed K_non_f :=
      (nonF.isCompact_biUnion fun t _ =>
        (hComp_simp (zhTetFinset t)).image L_v.continuous_of_finiteDimensional).isClosed
    let c_s : R3 := s • (p₁ + p₂)
    let w_s : Fin K.n → ℝ :=
      (1 - 2 * s) • Pi.single v 1 + s • Pi.single u₁ 1 + s • Pi.single u₂ 1
    have h12s_pos : 0 < 1 - 2 * s := by linarith
    have hws_f : w_s ∈ zhSimplexCarrier K.n f := by
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp only [w_s]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · exact mul_nonneg (le_of_lt h12s_pos) (by by_cases h : i = v <;> simp [h])
        · exact mul_nonneg (le_of_lt hs_pos) (by by_cases h : i = u₁ <;> simp [h])
        · exact mul_nonneg (le_of_lt hs_pos) (by by_cases h : i = u₂ <;> simp [h])
      · dsimp only [w_s]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
        ring
      · simp only [f, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hiv, hiu₁, hiu₂⟩
        dsimp only [w_s]
        simp [hiv, hiu₁, hiu₂]
    have hws_star : w_s ∈ K.closedStar v :=
      ⟨t₀, ht₀, hf_sub₀ (by simp [f]), hSimp_mono hf_sub₀ hws_f⟩
    have hLw_s : L_v w_s = c_s := by
      dsimp only [w_s, c_s]
      rw [map_add, map_add, map_smul, map_smul, map_smul, (hLstar v).1,
        smul_zero, zero_add, smul_add]
    have hc_not_nonF : c_s ∉ K_non_f := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨t', ht'_mem, w', hw'_simp, hw'_eq⟩
      rcases Finset.mem_filter.mp ht'_mem with ⟨ht'_tf, hvt', hnf_t'⟩
      have ht'_in : t' ∈ K.tets := List.mem_toFinset.mp ht'_tf
      have hw'_eq_ws : w' = w_s :=
        (hLstar v).2.1 ⟨t', ht'_in, hvt', hw'_simp⟩ hws_star (hw'_eq.trans hLw_s.symm)
      apply hnf_t'
      intro x hx
      by_contra hx_not
      have hw'x : w' x = 0 := hw'_simp.2.2 x hx_not
      rw [hw'_eq_ws] at hw'x
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have : w_s x = 1 - 2 * s := by
          dsimp only [w_s]; simp [hvu₁, hvu₂]
        linarith
      · have : w_s x = s := by
          dsimp only [w_s]; simp [hvu₁.symm, hu₁u₂]
        linarith
      · have : w_s x = s := by
          dsimp only [w_s]; simp [hvu₂.symm, hu₁u₂.symm]
        linarith
    have hOpen : IsOpen (interior U_cov \ K_non_f) := isOpen_interior.sdiff hCl_nonF
    obtain ⟨η, hη_pos, hBall_η⟩ :=
      Metric.isOpen_iff.mp hOpen c_s ⟨hc_int, hc_not_nonF⟩
    let nf : R3 := crossR3 p₁ p₂
    have hSf_pos : 0 < nf 0 ^ 2 + nf 1 ^ 2 + nf 2 ^ 2 := hSqSumPos nf hnf_ne
    let ε : ℝ := η / (2 * (‖nf‖ + 1))
    have hε_pos : 0 < ε := div_pos hη_pos (by linarith [norm_nonneg nf])
    let y : R3 := c_s + (σ * ε) • nf
    have hy_ball : y ∈ Metric.ball c_s η := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - c_s = (σ * ε) • nf := add_sub_cancel_left c_s ((σ * ε) • nf)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
      have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [hσ_abs, one_mul]
      have hmul : ε * (2 * (‖nf‖ + 1)) = η := div_mul_cancel₀ η (by linarith [norm_nonneg nf])
      nlinarith [norm_nonneg nf]
    have hy_good := hBall_η hy_ball
    have hy_star : y ∈ L_v '' K.closedStar v := hU_sub (interior_subset hy_good.1)
    rcases hy_star with ⟨w, ⟨t, ht, hvt, hwt⟩, hLw⟩
    have hf_sub_t : f ⊆ zhTetFinset t := by
      by_contra hnf
      apply hy_good.2
      rw [← hLw]
      exact Set.mem_iUnion₂.mpr
        ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, hvt, hnf⟩, w, hwt, rfl⟩
    obtain ⟨d, hd_not, hSet_t, _⟩ := hFourthVert v u₁ u₂ hvu₁ hvu₂ hu₁u₂ t ht hf_sub_t
    refine ⟨t, ht, d, hd_not, hSet_t, ?_⟩
    have hv_not : v ∉ ({u₁, u₂} : Finset (Fin K.n)) := by simp [hvu₁, hvu₂]
    have hu_not : u₁ ∉ ({u₂} : Finset (Fin K.n)) := by simp [hu₁u₂]
    have hwt' : w ∈ zhSimplexCarrier K.n (insert d {v, u₁, u₂}) := by rwa [← hSet_t]
    have hLw_exp : y = w d • L_v (Pi.single d 1) + w u₁ • p₁ + w u₂ • p₂ := by
      rw [← hLw, hMap_simp_sum L_v hwt', Finset.sum_insert hd_not,
        Finset.sum_insert hv_not, Finset.sum_insert hu_not, Finset.sum_singleton,
        (hLstar v).1, smul_zero, zero_add]
      abel
    let pd : R3 := L_v (Pi.single d 1)
    have hDet1 : σ * det3Vec p₁ p₂ y = w d * (σ * det3Vec p₁ p₂ pd) := by
      rw [hLw_exp]
      change σ * det3Vec p₁ p₂ (w d • pd + w u₁ • p₁ + w u₂ • p₂) = w d * (σ * det3Vec p₁ p₂ pd)
      dsimp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hDet2 : σ * det3Vec p₁ p₂ y = ε * (nf 0 ^ 2 + nf 1 ^ 2 + nf 2 ^ 2) := by
      have hDet_nf : det3Vec p₁ p₂ nf = nf 0 ^ 2 + nf 1 ^ 2 + nf 2 ^ 2 := by
        rw [hDet_cross]; dsimp only [nf]; ring
      rw [← hDet_nf]
      rcases hσ with rfl | rfl <;>
        (dsimp only [y, c_s, det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have hProd_pos : 0 < w d * (σ * det3Vec p₁ p₂ pd) := by
      rw [← hDet1, hDet2]; exact mul_pos hε_pos hSf_pos
    have hwd_nn : 0 ≤ w d := hwt.1 d
    by_contra hle
    have hle' : σ * det3Vec p₁ p₂ pd ≤ 0 := not_lt.mp hle
    have hle0 : w d * (σ * det3Vec p₁ p₂ pd) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hwd_nn hle'
    linarith

  
  
  
  have hZeroSliceCover : ∀ (v : Fin K.n) (r : ℝ),
      let L_v := L_star v
      0 < r →
      (∀ z ∈ K.closedStar v, 0 ≤ (L_v z) 2) →
      {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} ⊆ L_v '' K.closedStar v →
      ∀ w ∈ K.closedStar v, (L_v w) 2 = 0 →
        ∃ t ∈ K.tets, ∃ f : Finset (Fin K.n),
          v ∈ f ∧ f.card = 3 ∧ f ⊆ zhTetFinset t ∧
          (∀ z ∈ zhSimplexCarrier K.n f, (L_v z) 2 = 0) ∧
          w ∈ zhSimplexCarrier K.n f := by
    intro v r L_v hr_pos hNonnegZ hHalfBall w hw_star hLw2
    let Z_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → Finset (Fin K.n) :=
      fun t => (zhTetFinset t).filter (fun u => (L_v (Pi.single u 1)) 2 = 0)
    have hZ_props : ∀ t ∈ K.tets, v ∈ zhTetFinset t →
        v ∈ Z_of t ∧
        Z_of t ⊆ zhTetFinset t ∧
        (Z_of t).card ≤ 3 ∧
        (∀ z ∈ zhSimplexCarrier K.n (Z_of t), (L_v z) 2 = 0) ∧
        (∀ z ∈ zhSimplexCarrier K.n (zhTetFinset t),
          (L_v z) 2 = 0 → z ∈ zhSimplexCarrier K.n (Z_of t)) := by
      intro t ht hvt
      have hv_Z : v ∈ Z_of t := by
        refine Finset.mem_filter.mpr ⟨hvt, ?_⟩
        rw [(hLstar v).1]; rfl
      have hZ_sub : Z_of t ⊆ zhTetFinset t := Finset.filter_subset _ _
      have hVert_nn : ∀ u ∈ zhTetFinset t, 0 ≤ (L_v (Pi.single u 1)) 2 :=
        fun u hu => hNonnegZ _ ⟨t, ht, hvt, hSingle_mem_simp hu⟩
      have hEval2 : ∀ z ∈ zhSimplexCarrier K.n (zhTetFinset t),
          (L_v z) 2 = ∑ u ∈ zhTetFinset t, z u * (L_v (Pi.single u 1)) 2 := by
        intro z hz
        rw [hMap_simp_sum L_v hz,
          hR3_sum_apply (zhTetFinset t) (fun u => z u • L_v (Pi.single u 1)) 2]
        exact Finset.sum_congr rfl fun u _ => rfl
      have hZ_card_le3 : (Z_of t).card ≤ 3 := by
        have hle4 : (Z_of t).card ≤ 4 := by
          rw [← hCard4 t ht]; exact Finset.card_le_card hZ_sub
        by_contra hgt
        have hge4 : 4 ≤ (Z_of t).card := by omega
        have hEq : Z_of t = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le hZ_sub (by rw [hCard4 t ht]; exact hge4)
        have hSlot0 : ∀ u ∈ zhTetFinset t, (L_v (Pi.single u 1)) 2 = 0 := by
          intro u hu
          have huZ : u ∈ Z_of t := hEq.symm ▸ hu
          exact (Finset.mem_filter.mp huZ).2
        have h1 := hSlot0 t.1 (by simp [zhTetFinset])
        have h2 := hSlot0 t.2.1 (by simp [zhTetFinset])
        have h3 := hSlot0 t.2.2.1 (by simp [zhTetFinset])
        have h4 := hSlot0 t.2.2.2 (by simp [zhTetFinset])
        have hDet_ne := hTetDet_ne v L_v (hLstar v).2.1 t (hCard4 t ht)
          (fun z hz => ⟨t, ht, hvt, hz⟩)
        apply hDet_ne
        dsimp only [pkstTetDetL, det3Vec]
        change ((L_v (Pi.single t.2.1 1)) 0 - (L_v (Pi.single t.1 1)) 0) *
            (((L_v (Pi.single t.2.2.1 1)) 1 - (L_v (Pi.single t.1 1)) 1) *
              ((L_v (Pi.single t.2.2.2 1)) 2 - (L_v (Pi.single t.1 1)) 2) -
             ((L_v (Pi.single t.2.2.1 1)) 2 - (L_v (Pi.single t.1 1)) 2) *
              ((L_v (Pi.single t.2.2.2 1)) 1 - (L_v (Pi.single t.1 1)) 1)) -
          ((L_v (Pi.single t.2.1 1)) 1 - (L_v (Pi.single t.1 1)) 1) *
            (((L_v (Pi.single t.2.2.1 1)) 0 - (L_v (Pi.single t.1 1)) 0) *
              ((L_v (Pi.single t.2.2.2 1)) 2 - (L_v (Pi.single t.1 1)) 2) -
             ((L_v (Pi.single t.2.2.1 1)) 2 - (L_v (Pi.single t.1 1)) 2) *
              ((L_v (Pi.single t.2.2.2 1)) 0 - (L_v (Pi.single t.1 1)) 0)) +
          ((L_v (Pi.single t.2.1 1)) 2 - (L_v (Pi.single t.1 1)) 2) *
            (((L_v (Pi.single t.2.2.1 1)) 0 - (L_v (Pi.single t.1 1)) 0) *
              ((L_v (Pi.single t.2.2.2 1)) 1 - (L_v (Pi.single t.1 1)) 1) -
             ((L_v (Pi.single t.2.2.1 1)) 1 - (L_v (Pi.single t.1 1)) 1) *
              ((L_v (Pi.single t.2.2.2 1)) 0 - (L_v (Pi.single t.1 1)) 0)) = 0
        rw [h1, h2, h3, h4]; ring
      refine ⟨hv_Z, hZ_sub, hZ_card_le3, ?_, ?_⟩
      · intro z hz
        rw [hEval2 z (hSimp_mono hZ_sub hz)]
        refine Finset.sum_eq_zero fun u hu => ?_
        by_cases huZ : u ∈ Z_of t
        · rw [(Finset.mem_filter.mp huZ).2, mul_zero]
        · rw [hz.2.2 u huZ, zero_mul]
      · intro z hz hz0
        rw [hEval2 z hz] at hz0
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun u hu => mul_nonneg (hz.1 u) (hVert_nn u hu))).mp hz0
        refine ⟨hz.1, hz.2.1, fun i hi => ?_⟩
        by_cases hit : i ∈ zhTetFinset t
        · have hne : (L_v (Pi.single i 1)) 2 ≠ 0 :=
            fun h0 => hi (Finset.mem_filter.mpr ⟨hit, h0⟩)
          exact (mul_eq_zero.mp (hall0 i hit)).resolve_right hne
        · exact hz.2.2 i hit
    rcases hw_star with ⟨t_w, ht_w, hvt_w, hwt_w⟩
    let p : R3 := L_v w
    let s : ℝ := min (1 / 2) (r / (4 * (‖p‖ + 1)))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hr_pos (by linarith [norm_nonneg p]))
    have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
    have h1s_pos : 0 < 1 - s := by linarith
    have hs_mul_le : s * (4 * (‖p‖ + 1)) ≤ r :=
      (le_div_iff₀ (by linarith [norm_nonneg p] : 0 < 4 * (‖p‖ + 1))).mp (min_le_right _ _)
    let w_s : Fin K.n → ℝ := (1 - s) • Pi.single v 1 + s • w
    have hws_simp : w_s ∈ zhSimplexCarrier K.n (zhTetFinset t_w) := by
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp only [w_s]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg
          (mul_nonneg (le_of_lt h1s_pos) (by by_cases h : i = v <;> simp [h]))
          (mul_nonneg (le_of_lt hs_pos) (hwt_w.1 i))
      · dsimp only [w_s]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Fintype.sum_pi_single', hwt_w.2.1, mul_one]
        ring
      · have hiv : i ≠ v := fun h => hi (h ▸ hvt_w)
        dsimp only [w_s]
        simp [hiv, hwt_w.2.2 i hi]
    have hws_star : w_s ∈ K.closedStar v := ⟨t_w, ht_w, hvt_w, hws_simp⟩
    let q : R3 := L_v w_s
    have hq_eq : q = s • p := by
      dsimp only [q, w_s, p]
      rw [map_add, map_smul, map_smul, (hLstar v).1, smul_zero, zero_add]
    have hq2 : q 2 = 0 := by
      rw [hq_eq]; change s * (L_v w) 2 = 0; rw [hLw2, mul_zero]
    have hq_norm : ‖q‖ < r / 2 := by
      rw [hq_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
      nlinarith [norm_nonneg p]
    let incTets := K.tets.toFinset.filter (fun t => v ∈ zhTetFinset t)
    let inc3 := incTets.filter (fun t => (Z_of t).card = 3)
    let incLe2 := incTets.filter (fun t => (Z_of t).card ≤ 2)
    let C_3 : Set R3 := ⋃ t ∈ inc3, L_v '' zhSimplexCarrier K.n (Z_of t)
    let C_le2 : Set R3 := ⋃ t ∈ incLe2, L_v '' zhSimplexCarrier K.n (Z_of t)
    have hCl_C3 : IsClosed C_3 :=
      (inc3.isCompact_biUnion fun t _ =>
        (hComp_simp (Z_of t)).image L_v.continuous_of_finiteDimensional).isClosed
    have hBallZ_cov : ∀ y : R3, ‖y‖ < r → y 2 = 0 → y ∈ C_3 ∪ C_le2 := by
      intro y hy_norm hy2
      have hy_mem : y ∈ {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} := by
        refine ⟨?_, by linarith⟩
        rw [Metric.mem_ball, dist_zero_right]; exact hy_norm
      rcases hHalfBall hy_mem with ⟨z, ⟨t, ht, hvt, hzt⟩, rfl⟩
      obtain ⟨_, _, hZle3, _, hToZ⟩ := hZ_props t ht hvt
      have hzZ : z ∈ zhSimplexCarrier K.n (Z_of t) := hToZ z hzt hy2
      have ht_inc : t ∈ incTets := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, hvt⟩
      by_cases hc3 : (Z_of t).card = 3
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨ht_inc, hc3⟩, z, hzZ, rfl⟩)
      · have hle2 : (Z_of t).card ≤ 2 := by omega
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨ht_inc, hle2⟩, z, hzZ, rfl⟩)
    have hq_in_C3 : q ∈ C_3 := by
      by_contra hq_not_C3
      obtain ⟨δ₀, hδ₀_pos, hBall_δ₀⟩ :=
        Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hCl_C3) q hq_not_C3
      let δ : ℝ := min δ₀ (r / 2)
      have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hr_pos)
      have hDisk_in_le2 : ∀ y : R3, ‖y - q‖ < δ → y 2 = 0 → y ∈ C_le2 := by
        intro y hy_dist hy2
        have hy_not_C3 : y ∉ C_3 := by
          apply hBall_δ₀
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_lt_of_le hy_dist (min_le_left _ _)
        have hy_norm : ‖y‖ < r := by
          have htri : ‖y‖ ≤ ‖y - q‖ + ‖q‖ := by
            calc ‖y‖ = ‖(y - q) + q‖ := by rw [sub_add_cancel]
              _ ≤ ‖y - q‖ + ‖q‖ := norm_add_le _ _
          have hle : δ ≤ r / 2 := min_le_right _ _
          linarith
        exact (hBallZ_cov y hy_norm hy2).resolve_left hy_not_C3
      let u_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → Fin K.n :=
        fun t => if h : ((Z_of t).erase v).Nonempty then ((Z_of t).erase v).min' h else v
      let d_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → R3 :=
        fun t => L_v (Pi.single (u_of t) 1)
      let a_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → ℝ :=
        fun t => if (d_of t) 0 = 0 ∧ (d_of t) 1 = 0 then 1 else (d_of t) 1
      let b_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → ℝ :=
        fun t => if (d_of t) 0 = 0 ∧ (d_of t) 1 = 0 then 0 else -((d_of t) 0)
      have hLine_nontriv : ∀ t ∈ incLe2, ¬ (a_of t = 0 ∧ b_of t = 0) := by
        intro t _
        dsimp only [a_of, b_of]
        split_ifs with h0
        · rintro ⟨h1, _⟩; norm_num at h1
        · rintro ⟨hd1, hnd0⟩; exact h0 ⟨by linarith, hd1⟩
      have hLine_vanish : ∀ t ∈ incLe2,
          ∀ y ∈ L_v '' zhSimplexCarrier K.n (Z_of t), a_of t * y 0 + b_of t * y 1 = 0 := by
        rintro t ht_le2 _ ⟨z, hzZ, rfl⟩
        rcases Finset.mem_filter.mp ht_le2 with ⟨ht_inc, hZ_le2⟩
        rcases Finset.mem_filter.mp ht_inc with ⟨ht_tf, hvt⟩
        have ht_in : t ∈ K.tets := List.mem_toFinset.mp ht_tf
        have hv_Z : v ∈ Z_of t := (hZ_props t ht_in hvt).1
        have hEr_le1 : ((Z_of t).erase v).card ≤ 1 := by
          have := Finset.card_erase_of_mem hv_Z
          omega
        have hZ_sub_pair : Z_of t ⊆ {v, u_of t} := by
          intro x hx
          by_cases hxv : x = v
          · simp [hxv]
          · have hx_er : x ∈ (Z_of t).erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
            have hne_er : ((Z_of t).erase v).Nonempty := ⟨x, hx_er⟩
            have hu_mem : u_of t ∈ (Z_of t).erase v := by
              dsimp only [u_of]; simp only [hne_er, ↓reduceDIte]; exact Finset.min'_mem _ hne_er
            have hxu : x = u_of t := Finset.card_le_one.mp hEr_le1 x hx_er (u_of t) hu_mem
            simp [hxu]
        have hz_pair : z ∈ zhSimplexCarrier K.n {v, u_of t} := hSimp_mono hZ_sub_pair hzZ
        have hLz : L_v z = z (u_of t) • d_of t := by
          by_cases hvu : v = u_of t
          · have hpair_eq : ({v, u_of t} : Finset (Fin K.n)) = {v} := by
              rw [← hvu]; simp
            have hz_v : z ∈ zhSimplexCarrier K.n {v} := hpair_eq ▸ hz_pair
            rw [hMap_simp_sum L_v hz_v, Finset.sum_singleton]
            dsimp only [d_of]
            rw [← hvu, (hLstar v).1, smul_zero]
          · have hv_not : v ∉ ({u_of t} : Finset (Fin K.n)) := by simp [hvu]
            rw [hMap_simp_sum L_v hz_pair, Finset.sum_insert hv_not, Finset.sum_singleton,
              (hLstar v).1, smul_zero, zero_add]
        have hz0 : (L_v z) 0 = z (u_of t) * (d_of t) 0 := by rw [hLz]; rfl
        have hz1 : (L_v z) 1 = z (u_of t) * (d_of t) 1 := by rw [hLz]; rfl
        rw [hz0, hz1]
        dsimp only [a_of, b_of]
        split_ifs with h0
        · rw [h0.1, h0.2]; ring
        · ring
      let N : ℕ := incLe2.card
      let δ_step : ℝ := min (δ / 2) (1 / 2)
      have hδs_pos : 0 < δ_step := lt_min (half_pos hδ_pos) (by norm_num)
      have hδs_le_d2 : δ_step ≤ δ / 2 := min_le_left _ _
      have hδs_le_half : δ_step ≤ 1 / 2 := min_le_right _ _
      let τ : Fin (2 * N + 1) → ℝ :=
        fun m => (((m.val : ℝ) + 1) / (2 * (N : ℝ) + 2)) * δ_step
      let y_pt : Fin (2 * N + 1) → R3 :=
        fun m => q + BraidClosure.mkR3 (τ m) (τ m ^ 2) 0
      have hDen_pos : 0 < 2 * (N : ℝ) + 2 := by positivity
      have hτ_mono : ∀ m₁ m₂ : Fin (2 * N + 1), m₁ < m₂ → τ m₁ < τ m₂ := by
        intro m₁ m₂ hlt
        have hm : (m₁.val : ℝ) < (m₂.val : ℝ) := Nat.cast_lt.mpr hlt
        dsimp only [τ]
        refine mul_lt_mul_of_pos_right ?_ hδs_pos
        exact div_lt_div_of_pos_right (by linarith) hDen_pos
      have hSample_in : ∀ m : Fin (2 * N + 1),
          ∃ t ∈ incLe2, y_pt m ∈ L_v '' zhSimplexCarrier K.n (Z_of t) := by
        intro m
        have hm_lt : (m.val : ℝ) + 1 < 2 * (N : ℝ) + 2 := by
          have : m.val + 1 < 2 * N + 2 := by omega
          exact_mod_cast this
        have hfrac_pos : 0 < ((m.val : ℝ) + 1) / (2 * (N : ℝ) + 2) :=
          div_pos (by positivity) hDen_pos
        have hfrac_lt1 : ((m.val : ℝ) + 1) / (2 * (N : ℝ) + 2) < 1 :=
          (div_lt_one hDen_pos).mpr hm_lt
        have hτ_pos : 0 < τ m := mul_pos hfrac_pos hδs_pos
        have hτ_lt_step : τ m < δ_step := by
          dsimp only [τ]; nlinarith
        have hτ_lt_d2 : τ m < δ / 2 := lt_of_lt_of_le hτ_lt_step hδs_le_d2
        have hτ_lt_half : τ m < 1 / 2 := lt_of_lt_of_le hτ_lt_step hδs_le_half
        have hy_diff : y_pt m - q = BraidClosure.mkR3 (τ m) (τ m ^ 2) 0 :=
          add_sub_cancel_left q _
        have hy_dist : ‖y_pt m - q‖ < δ := by
          have hnsq := hNormSq (y_pt m - q)
          rw [hy_diff, hMk0, hMk1, hMk2] at hnsq
          have hτ2_lt1 : τ m ^ 2 < 1 / 4 := by nlinarith
          have hτ2_ltd : τ m ^ 2 < (δ / 2) ^ 2 := by nlinarith
          have hsq_lt : ‖y_pt m - q‖ ^ 2 < δ ^ 2 := by
            rw [hy_diff]
            have hId : τ m ^ 2 + (τ m ^ 2) ^ 2 + 0 ^ 2 = τ m ^ 2 * (1 + τ m ^ 2) := by ring
            rw [hId] at hnsq
            nlinarith [sq_pos_of_pos hδ_pos]
          nlinarith [norm_nonneg (y_pt m - q)]
        have hy2 : (y_pt m) 2 = 0 := by
          dsimp only [y_pt]; change q 2 + (BraidClosure.mkR3 (τ m) (τ m ^ 2) 0) 2 = 0
          rw [hq2, hMk2, add_zero]
        rcases Set.mem_iUnion₂.mp (hDisk_in_le2 (y_pt m) hy_dist hy2) with ⟨t, ht, hmem⟩
        exact ⟨t, ht, hmem⟩
      let g : Fin (2 * N + 1) → (Fin K.n × Fin K.n × Fin K.n × Fin K.n) :=
        fun m => Classical.choose (hSample_in m)
      have hg_mem : ∀ m : Fin (2 * N + 1), g m ∈ incLe2 :=
        fun m => (Classical.choose_spec (hSample_in m)).1
      have hg_quad : ∀ m : Fin (2 * N + 1),
          a_of (g m) * (q 0 + τ m) + b_of (g m) * (q 1 + τ m ^ 2) = 0 := by
        intro m
        have hL := hLine_vanish (g m) (hg_mem m) (y_pt m)
          (Classical.choose_spec (hSample_in m)).2
        have hy0 : (y_pt m) 0 = q 0 + τ m := rfl
        have hy1 : (y_pt m) 1 = q 1 + τ m ^ 2 := rfl
        rwa [hy0, hy1] at hL
      have hFiber_le2 : ∀ t ∈ incLe2,
          (Finset.univ.filter (fun m : Fin (2 * N + 1) => g m = t)).card ≤ 2 := by
        intro t ht
        let F_t : Finset (Fin (2 * N + 1)) := Finset.univ.filter (fun m => g m = t)
        change F_t.card ≤ 2
        by_contra hgt
        have hge3 : 3 ≤ F_t.card := by omega
        have hne1 : F_t.Nonempty := Finset.card_pos.mp (by omega)
        let m₁ := F_t.min' hne1
        have hm₁_mem : m₁ ∈ F_t := Finset.min'_mem F_t hne1
        let S₂ := F_t.erase m₁
        have hS2_eq : S₂.card = F_t.card - 1 := Finset.card_erase_of_mem hm₁_mem
        have hS2_card : 2 ≤ S₂.card := by omega
        have hne2 : S₂.Nonempty := Finset.card_pos.mp (by omega)
        let m₂ := S₂.min' hne2
        have hm₂_S2 : m₂ ∈ S₂ := Finset.min'_mem S₂ hne2
        have hm₂_ne1 : m₂ ≠ m₁ := (Finset.mem_erase.mp hm₂_S2).1
        have hm₂_mem : m₂ ∈ F_t := (Finset.mem_erase.mp hm₂_S2).2
        have hm₁_lt_m₂ : m₁ < m₂ :=
          lt_of_le_of_ne (Finset.min'_le F_t m₂ hm₂_mem) hm₂_ne1.symm
        let S₃ := S₂.erase m₂
        have hne3 : S₃.Nonempty := by
          have hS3_eq : S₃.card = S₂.card - 1 := Finset.card_erase_of_mem hm₂_S2
          exact Finset.card_pos.mp (by omega)
        let m₃ := S₃.min' hne3
        have hm₃_S3 : m₃ ∈ S₃ := Finset.min'_mem S₃ hne3
        have hm₃_ne2 : m₃ ≠ m₂ := (Finset.mem_erase.mp hm₃_S3).1
        have hm₃_S2 : m₃ ∈ S₂ := (Finset.mem_erase.mp hm₃_S3).2
        have hm₃_mem : m₃ ∈ F_t := (Finset.mem_erase.mp hm₃_S2).2
        have hm₂_lt_m₃ : m₂ < m₃ :=
          lt_of_le_of_ne (Finset.min'_le S₂ m₃ hm₃_S2) hm₃_ne2.symm
        have hg1 : g m₁ = t := (Finset.mem_filter.mp hm₁_mem).2
        have hg2 : g m₂ = t := (Finset.mem_filter.mp hm₂_mem).2
        have hg3 : g m₃ = t := (Finset.mem_filter.mp hm₃_mem).2
        have hq1 := hg_quad m₁; rw [hg1] at hq1
        have hq2 := hg_quad m₂; rw [hg2] at hq2
        have hq3 := hg_quad m₃; rw [hg3] at hq3
        have hτ12 : τ m₁ < τ m₂ := hτ_mono m₁ m₂ hm₁_lt_m₂
        have hτ23 : τ m₂ < τ m₃ := hτ_mono m₂ m₃ hm₂_lt_m₃
        have hd12 : (τ m₂ - τ m₁) * (a_of t + b_of t * (τ m₁ + τ m₂)) = 0 := by
          calc (τ m₂ - τ m₁) * (a_of t + b_of t * (τ m₁ + τ m₂))
              = (a_of t * (q 0 + τ m₂) + b_of t * (q 1 + τ m₂ ^ 2)) -
                (a_of t * (q 0 + τ m₁) + b_of t * (q 1 + τ m₁ ^ 2)) := by ring
            _ = 0 := by rw [hq2, hq1, sub_zero]
        have hd23 : (τ m₃ - τ m₂) * (a_of t + b_of t * (τ m₂ + τ m₃)) = 0 := by
          calc (τ m₃ - τ m₂) * (a_of t + b_of t * (τ m₂ + τ m₃))
              = (a_of t * (q 0 + τ m₃) + b_of t * (q 1 + τ m₃ ^ 2)) -
                (a_of t * (q 0 + τ m₂) + b_of t * (q 1 + τ m₂ ^ 2)) := by ring
            _ = 0 := by rw [hq3, hq2, sub_zero]
        have heq12 : a_of t + b_of t * (τ m₁ + τ m₂) = 0 :=
          (mul_eq_zero.mp hd12).resolve_left (by linarith)
        have heq23 : a_of t + b_of t * (τ m₂ + τ m₃) = 0 :=
          (mul_eq_zero.mp hd23).resolve_left (by linarith)
        have hb_mul : b_of t * (τ m₃ - τ m₁) = 0 := by linarith
        have hb0 : b_of t = 0 := (mul_eq_zero.mp hb_mul).resolve_right (by linarith)
        have ha0 : a_of t = 0 := by rw [hb0] at heq12; linarith
        exact hLine_nontriv t ht ⟨ha0, hb0⟩
      have hUniv_sub :
          (Finset.univ : Finset (Fin (2 * N + 1))) ⊆
            incLe2.biUnion (fun t => Finset.univ.filter (fun m => g m = t)) := by
        intro m _
        exact Finset.mem_biUnion.mpr ⟨g m, hg_mem m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, rfl⟩⟩
      have hCard_bound : 2 * N + 1 ≤ N * 2 := by
        calc 2 * N + 1
            = (Finset.univ : Finset (Fin (2 * N + 1))).card := by
                rw [Finset.card_univ, Fintype.card_fin]
          _ ≤ (incLe2.biUnion (fun t => Finset.univ.filter (fun m => g m = t))).card :=
                Finset.card_le_card hUniv_sub
          _ ≤ ∑ t ∈ incLe2, (Finset.univ.filter (fun m => g m = t)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ _t ∈ incLe2, 2 := Finset.sum_le_sum hFiber_le2
          _ = N * 2 := by rw [Finset.sum_const, smul_eq_mul]
      omega
    rcases Set.mem_iUnion₂.mp hq_in_C3 with ⟨t, ht_inc3, z₀, hz₀_Z, hz₀_eq⟩
    rcases Finset.mem_filter.mp ht_inc3 with ⟨ht_inc, hZ_card3⟩
    rcases Finset.mem_filter.mp ht_inc with ⟨ht_tf, hvt⟩
    have ht_in : t ∈ K.tets := List.mem_toFinset.mp ht_tf
    obtain ⟨hv_Z, hZ_sub, _, hZ_zero, _⟩ := hZ_props t ht_in hvt
    have hz₀_star : z₀ ∈ K.closedStar v := ⟨t, ht_in, hvt, hSimp_mono hZ_sub hz₀_Z⟩
    have hz₀_eq_ws : z₀ = w_s := (hLstar v).2.1 hz₀_star hws_star hz₀_eq
    have hws_in_Z : w_s ∈ zhSimplexCarrier K.n (Z_of t) := hz₀_eq_ws ▸ hz₀_Z
    refine ⟨t, ht_in, Z_of t, hv_Z, hZ_card3, hZ_sub, hZ_zero, hwt_w.1, hwt_w.2.1, fun i hi => ?_⟩
    have hws_i : w_s i = 0 := hws_in_Z.2.2 i hi
    dsimp only [w_s, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hws_i
    have h1_nn : 0 ≤ (1 - s) * (Pi.single v 1 : Fin K.n → ℝ) i :=
      mul_nonneg (le_of_lt h1s_pos) (by by_cases h : i = v <;> simp [h])
    have h2_nn : 0 ≤ w i := hwt_w.1 i
    nlinarith

  
  
  
  have hFaceDich : ∀ f : Finset (Fin K.n),
      f.card = 3 → (∃ t₀ ∈ K.tets, f ⊆ zhTetFinset t₀) →
      (zhSimplexCarrier K.n f ⊆ B_set ∧
        (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ∨
      (¬ (zhSimplexCarrier K.n f ⊆ B_set) ∧
        (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) := by
    intro f hf_card ⟨t₀, ht₀, hf_sub₀⟩
    obtain ⟨v, u₁, u₂, hvu₁, hvu₂, hu₁u₂, hf_eq⟩ := Finset.card_eq_three.mp hf_card
    let L_v := L_star v
    let p₁ : R3 := L_v (Pi.single u₁ 1)
    let p₂ : R3 := L_v (Pi.single u₂ 1)
    obtain ⟨hLv0, _hLv_inj, hLv_int, hLv_bdry⟩ := hLstar v
    have hf_sub₀' : ({v, u₁, u₂} : Finset (Fin K.n)) ⊆ zhTetFinset t₀ := hf_eq ▸ hf_sub₀
    obtain ⟨d₀, hd₀_not, hSet_t₀, hDet_d₀⟩ :=
      hFourthVert v u₁ u₂ hvu₁ hvu₂ hu₁u₂ t₀ ht₀ hf_sub₀'
    have hnf_ne : crossR3 p₁ p₂ ≠ 0 := by
      intro h0
      apply hDet_d₀
      rw [hDet_cross, h0]; simp
    let L_f := K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))
    have hLf_card_eq : L_f.length = L_f.toFinset.card :=
      (List.toFinset_card_of_nodup (hTets_nodup.filter _)).symm
    have hMem_Lf : ∀ t, t ∈ L_f.toFinset ↔ t ∈ K.tets ∧ f ⊆ zhTetFinset t := by
      intro t
      simp only [L_f, List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
    have hCountTwo :
        (∃ t_p ∈ K.tets, ∃ d_p ∉ ({v, u₁, u₂} : Finset (Fin K.n)),
          zhTetFinset t_p = insert d_p {v, u₁, u₂} ∧
          0 < (1 : ℝ) * det3Vec p₁ p₂ (L_v (Pi.single d_p 1))) →
        (∃ t_m ∈ K.tets, ∃ d_m ∉ ({v, u₁, u₂} : Finset (Fin K.n)),
          zhTetFinset t_m = insert d_m {v, u₁, u₂} ∧
          0 < (-1 : ℝ) * det3Vec p₁ p₂ (L_v (Pi.single d_m 1))) →
        L_f.length = 2 := by
      rintro ⟨t_p, ht_p, d_p, hd_p, hSet_p, hPos_p⟩ ⟨t_m, ht_m, d_m, hd_m, hSet_m, hPos_m⟩
      have ht_ne : t_p ≠ t_m := by
        intro hEq
        have hIns : insert d_p ({v, u₁, u₂} : Finset (Fin K.n)) = insert d_m {v, u₁, u₂} :=
          hSet_p.symm.trans (hEq ▸ hSet_m)
        have hdp_in : d_p ∈ insert d_m ({v, u₁, u₂} : Finset (Fin K.n)) :=
          hIns ▸ Finset.mem_insert_self d_p _
        have hd_eq : d_p = d_m := (Finset.mem_insert.mp hdp_in).resolve_right hd_p
        rw [hd_eq] at hPos_p
        linarith
      have hPair_eq : L_f.toFinset = {t_p, t_m} := by
        ext t
        rw [hMem_Lf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, hsub⟩
          have hsub' : ({v, u₁, u₂} : Finset (Fin K.n)) ⊆ zhTetFinset t := hf_eq ▸ hsub
          obtain ⟨d, hd_not, hSet_t, hDet_ne⟩ :=
            hFourthVert v u₁ u₂ hvu₁ hvu₂ hu₁u₂ t ht hsub'
          rcases lt_or_gt_of_ne hDet_ne with hlt | hgt
          · right
            exact hSideUnique v u₁ u₂ hvu₁ hvu₂ hu₁u₂ (-1) (Or.inr rfl)
              t ht t_m ht_m d d_m hd_not hd_m hSet_t hSet_m (by linarith) hPos_m
          · left
            exact hSideUnique v u₁ u₂ hvu₁ hvu₂ hu₁u₂ 1 (Or.inl rfl)
              t ht t_p ht_p d d_p hd_not hd_p hSet_t hSet_p (by linarith) hPos_p
        · rintro (rfl | rfl)
          · exact ⟨ht_p, by rw [hf_eq, hSet_p]; exact Finset.subset_insert d_p _⟩
          · exact ⟨ht_m, by rw [hf_eq, hSet_m]; exact Finset.subset_insert d_m _⟩
      rw [hLf_card_eq, hPair_eq, Finset.card_pair ht_ne]
    by_cases hb : isBdryV v
    · obtain ⟨hZ, r, hr_pos, hHalfBall⟩ := hLv_bdry hb
      have hvt₀ : v ∈ zhTetFinset t₀ := hf_sub₀' (by simp)
      have hu₁_star : Pi.single u₁ 1 ∈ K.closedStar v :=
        ⟨t₀, ht₀, hvt₀, hSingle_mem_simp (hf_sub₀' (by simp))⟩
      have hu₂_star : Pi.single u₂ 1 ∈ K.closedStar v :=
        ⟨t₀, ht₀, hvt₀, hSingle_mem_simp (hf_sub₀' (by simp))⟩
      have hp₁_nn : 0 ≤ p₁ 2 := (hZ _ hu₁_star).1
      have hp₂_nn : 0 ≤ p₂ 2 := (hZ _ hu₂_star).1
      by_cases h00 : p₁ 2 = 0 ∧ p₂ 2 = 0
      · 
        rcases h00 with ⟨hp1_0, hp2_0⟩
        left
        refine ⟨?_, ?_⟩
        · intro w hw
          have hw_star : w ∈ K.closedStar v := ⟨t₀, ht₀, hvt₀, hSimp_mono hf_sub₀ hw⟩
          have hw' : w ∈ zhSimplexCarrier K.n {v, u₁, u₂} := hf_eq ▸ hw
          have hv_not : v ∉ ({u₁, u₂} : Finset (Fin K.n)) := by simp [hvu₁, hvu₂]
          have hu_not : u₁ ∉ ({u₂} : Finset (Fin K.n)) := by simp [hu₁u₂]
          have hLw2 : (L_v w) 2 = 0 := by
            rw [hMap_simp_sum L_v hw', Finset.sum_insert hv_not, Finset.sum_insert hu_not,
              Finset.sum_singleton, hLv0, smul_zero, zero_add]
            change w u₁ * p₁ 2 + w u₂ * p₂ 2 = 0
            rw [hp1_0, hp2_0]; ring
          exact (hZ w hw_star).2.mp hLw2
        · have hDet2D : ∀ x : R3, det3Vec p₁ p₂ x = (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) * x 2 := by
            intro x; dsimp only [det3Vec]; rw [hp1_0, hp2_0]; ring
          let δ₂D : ℝ := p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0
          have hδ₂D_ne : δ₂D ≠ 0 := by
            intro h0
            apply hDet_d₀
            rw [hDet2D, show p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0 = δ₂D from rfl, h0, zero_mul]
          let σ₀ : ℝ := if 0 < δ₂D then 1 else -1
          have hσ₀_cases : σ₀ = 1 ∨ σ₀ = -1 := by
            dsimp only [σ₀]; split_ifs <;> simp
          have hσ₀_pos : 0 < σ₀ * δ₂D := by
            dsimp only [σ₀]
            split_ifs with hpos
            · linarith
            · have : δ₂D < 0 := lt_of_le_of_ne (not_lt.mp hpos) hδ₂D_ne
              linarith
          have hd₀_star : Pi.single d₀ 1 ∈ K.closedStar v :=
            ⟨t₀, ht₀, hvt₀, hSingle_mem_simp (by rw [hSet_t₀]; simp)⟩
          have hpd₀_nn : 0 ≤ (L_v (Pi.single d₀ 1)) 2 := (hZ _ hd₀_star).1
          have hpd₀_ne : (L_v (Pi.single d₀ 1)) 2 ≠ 0 := by
            intro h0; apply hDet_d₀; rw [hDet2D, h0, mul_zero]
          have hpd₀_pos : 0 < (L_v (Pi.single d₀ 1)) 2 :=
            lt_of_le_of_ne hpd₀_nn (Ne.symm hpd₀_ne)
          have hPos_t₀ : 0 < σ₀ * det3Vec p₁ p₂ (L_v (Pi.single d₀ 1)) := by
            rw [hDet2D]
            calc 0 < (σ₀ * δ₂D) * (L_v (Pi.single d₀ 1)) 2 := mul_pos hσ₀_pos hpd₀_pos
              _ = σ₀ * ((p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) * (L_v (Pi.single d₀ 1)) 2) := by
                  dsimp only [δ₂D]; ring
          have hSing_eq : L_f.toFinset = {t₀} := by
            ext t
            rw [hMem_Lf, Finset.mem_singleton]
            constructor
            · rintro ⟨ht, hsub⟩
              have hsub' : ({v, u₁, u₂} : Finset (Fin K.n)) ⊆ zhTetFinset t := hf_eq ▸ hsub
              obtain ⟨d, hd_not, hSet_t, hDet_d⟩ :=
                hFourthVert v u₁ u₂ hvu₁ hvu₂ hu₁u₂ t ht hsub'
              have hd_star : Pi.single d 1 ∈ K.closedStar v :=
                ⟨t, ht, hsub' (by simp), hSingle_mem_simp (by rw [hSet_t]; simp)⟩
              have hpd_nn : 0 ≤ (L_v (Pi.single d 1)) 2 := (hZ _ hd_star).1
              have hpd_ne : (L_v (Pi.single d 1)) 2 ≠ 0 := by
                intro h0; apply hDet_d; rw [hDet2D, h0, mul_zero]
              have hpd_pos : 0 < (L_v (Pi.single d 1)) 2 :=
                lt_of_le_of_ne hpd_nn (Ne.symm hpd_ne)
              have hPos_t : 0 < σ₀ * det3Vec p₁ p₂ (L_v (Pi.single d 1)) := by
                rw [hDet2D]
                calc 0 < (σ₀ * δ₂D) * (L_v (Pi.single d 1)) 2 := mul_pos hσ₀_pos hpd_pos
                  _ = σ₀ * ((p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) * (L_v (Pi.single d 1)) 2) := by
                      dsimp only [δ₂D]; ring
              exact hSideUnique v u₁ u₂ hvu₁ hvu₂ hu₁u₂ σ₀ hσ₀_cases
                t ht t₀ ht₀ d d₀ hd_not hd₀_not hSet_t hSet_t₀ hPos_t hPos_t₀
            · rintro rfl
              exact ⟨ht₀, hf_sub₀⟩
          rw [hLf_card_eq, hSing_eq, Finset.card_singleton]
      · 
        right
        refine ⟨?_, ?_⟩
        · intro hSub
          apply h00
          have hu₁_in : Pi.single u₁ 1 ∈ B_set :=
            hSub (hSingle_mem_simp (hf_eq ▸ by simp))
          have hu₂_in : Pi.single u₂ 1 ∈ B_set :=
            hSub (hSingle_mem_simp (hf_eq ▸ by simp))
          exact ⟨(hZ _ hu₁_star).2.mpr hu₁_in, (hZ _ hu₂_star).2.mpr hu₂_in⟩
        · have hSum_pos : 0 < p₁ 2 + p₂ 2 := by
            by_contra hle; apply h00; constructor <;> linarith
          let U_cov : Set R3 := {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2}
          let U_strict : Set R3 := Metric.ball (0 : R3) r ∩ {x : R3 | 0 < x 2}
          have hOpen_str : IsOpen U_strict :=
            Metric.isOpen_ball.inter
              (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
          have hSub_int : U_strict ⊆ interior U_cov :=
            interior_maximal (fun _ ⟨h1, h2⟩ => ⟨h1, le_of_lt h2⟩) hOpen_str
          let s : ℝ := min (1 / 4) (r / (2 * (‖p₁ + p₂‖ + 1)))
          have hs_pos : 0 < s :=
            lt_min (by norm_num) (div_pos hr_pos (by linarith [norm_nonneg (p₁ + p₂)]))
          have hs_lt : s < 1 / 3 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          have hs_mul_le : s * (2 * (‖p₁ + p₂‖ + 1)) ≤ r :=
            (le_div_iff₀ (by linarith [norm_nonneg (p₁ + p₂)] : 0 < 2 * (‖p₁ + p₂‖ + 1))).mp
              (min_le_right _ _)
          have hc_str : s • (p₁ + p₂) ∈ U_strict := by
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_ball, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (le_of_lt hs_pos)]
              nlinarith [norm_nonneg (p₁ + p₂)]
            · change 0 < s * (p₁ 2 + p₂ 2)
              exact mul_pos hs_pos hSum_pos
          have hEx_s : ∃ s' : ℝ, 0 < s' ∧ s' < 1 / 3 ∧ s' • (p₁ + p₂) ∈ interior U_cov :=
            ⟨s, hs_pos, hs_lt, hSub_int hc_str⟩
          exact hCountTwo
            (hNormalRay v u₁ u₂ U_cov 1 hvu₁ hvu₂ hu₁u₂ hnf_ne ⟨t₀, ht₀, hf_sub₀'⟩
              (Or.inl rfl) hHalfBall hEx_s)
            (hNormalRay v u₁ u₂ U_cov (-1) hvu₁ hvu₂ hu₁u₂ hnf_ne ⟨t₀, ht₀, hf_sub₀'⟩
              (Or.inr rfl) hHalfBall hEx_s)
    · 
      obtain ⟨r, hr_pos, hBall⟩ := hLv_int hb
      right
      refine ⟨?_, ?_⟩
      · intro hSub
        have hv_in : Pi.single v 1 ∈ B_set :=
          hSub (hSingle_mem_simp (hf_eq ▸ by simp))
        exact hb (hBsat (Pi.single v 1) hv_in v (by simp))
      · let s : ℝ := min (1 / 4) (r / (2 * (‖p₁ + p₂‖ + 1)))
        have hs_pos : 0 < s :=
          lt_min (by norm_num) (div_pos hr_pos (by linarith [norm_nonneg (p₁ + p₂)]))
        have hs_lt : s < 1 / 3 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hs_mul_le : s * (2 * (‖p₁ + p₂‖ + 1)) ≤ r :=
          (le_div_iff₀ (by linarith [norm_nonneg (p₁ + p₂)] : 0 < 2 * (‖p₁ + p₂‖ + 1))).mp
            (min_le_right _ _)
        have hc_int : s • (p₁ + p₂) ∈ interior (Metric.ball (0 : R3) r) := by
          rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right,
            norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          nlinarith [norm_nonneg (p₁ + p₂)]
        have hEx_s : ∃ s' : ℝ, 0 < s' ∧ s' < 1 / 3 ∧
            s' • (p₁ + p₂) ∈ interior (Metric.ball (0 : R3) r) :=
          ⟨s, hs_pos, hs_lt, hc_int⟩
        exact hCountTwo
          (hNormalRay v u₁ u₂ (Metric.ball (0 : R3) r) 1 hvu₁ hvu₂ hu₁u₂ hnf_ne
            ⟨t₀, ht₀, hf_sub₀'⟩ (Or.inl rfl) hBall hEx_s)
          (hNormalRay v u₁ u₂ (Metric.ball (0 : R3) r) (-1) hvu₁ hvu₂ hu₁u₂ hnf_ne
            ⟨t₀, ht₀, hf_sub₀'⟩ (Or.inr rfl) hBall hEx_s)

  have hMult12 : ∀ f : Finset (Fin K.n), f.card = 3 → (∃ t ∈ K.tets, f ⊆ zhTetFinset t) →
      (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
      (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
    intro f hf_card hf_ex
    rcases hFaceDich f hf_card hf_ex with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2

  have hBdryFace_iff : ∀ f : Finset (Fin K.n),
      K.isBdryFace f ↔
        f.card = 3 ∧ (∃ t ∈ K.tets, f ⊆ zhTetFinset t) ∧ zhSimplexCarrier K.n f ⊆ B_set := by
    intro f
    constructor
    · rintro ⟨hf_card, hlen1⟩
      have hpos : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
        rw [hlen1]; decide
      obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hpos
      rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub_b⟩
      have hf_ex : ∃ t ∈ K.tets, f ⊆ zhTetFinset t :=
        ⟨t, ht_mem, of_decide_eq_true hf_sub_b⟩
      rcases hFaceDich f hf_card hf_ex with ⟨hSub, _⟩ | ⟨_, hlen2⟩
      · exact ⟨hf_card, hf_ex, hSub⟩
      · omega
    · rintro ⟨hf_card, hf_ex, hSub⟩
      rcases hFaceDich f hf_card hf_ex with ⟨_, hlen1⟩ | ⟨hNotSub, _⟩
      · exact ⟨hf_card, hlen1⟩
      · exact False.elim (hNotSub hSub)

  have hBdryCarrier_eq : K.bdryCarrier = B_set := by
    apply Set.Subset.antisymm
    · rintro w ⟨f, hf_bdry, hwf⟩
      exact ((hBdryFace_iff f).mp hf_bdry).2.2 hwf
    · intro w hw
      obtain ⟨t_w, ht_w, hwt_w⟩ := hBsub hw
      have hex_pos : ∃ v : Fin K.n, 0 < w v := by
        by_contra hall
        have hzero : ∀ i : Fin K.n, w i = 0 :=
          fun i => le_antisymm (not_lt.mp fun hi => hall ⟨i, hi⟩) (hwt_w.1 i)
        have hsum0 : (∑ i : Fin K.n, w i) = 0 := Finset.sum_eq_zero fun i _ => hzero i
        linarith [hwt_w.2.1]
      obtain ⟨v, hwv_pos⟩ := hex_pos
      have hvt_w : v ∈ zhTetFinset t_w := by
        by_contra hv_not; have := hwt_w.2.2 v hv_not; linarith
      have hw_star : w ∈ K.closedStar v := ⟨t_w, ht_w, hvt_w, hwt_w⟩
      have hb : isBdryV v := hBsat w hw v hwv_pos
      obtain ⟨hZ, r, hr_pos, hHalfBall⟩ := (hLstar v).2.2.2 hb
      have hLw2 : (L_star v w) 2 = 0 := (hZ w hw_star).2.mpr hw
      obtain ⟨t, ht, f, hvf, hf_card, hf_sub, hf_z0, hwf⟩ :=
        hZeroSliceCover v r hr_pos (fun z hz => (hZ z hz).1) hHalfBall w hw_star hLw2
      have hf_B : zhSimplexCarrier K.n f ⊆ B_set := by
        intro z hz
        have hz_star : z ∈ K.closedStar v :=
          ⟨t, ht, hf_sub hvf, hSimp_mono hf_sub hz⟩
        exact (hZ z hz_star).2.mp (hf_z0 z hz)
      have hf_bdry : K.isBdryFace f :=
        (hBdryFace_iff f).mpr ⟨hf_card, ⟨t, ht, hf_sub⟩, hf_B⟩
      exact ⟨f, hf_bdry, hwf⟩

  have hBdryV_iff : ∀ v : Fin K.n,
      (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) ↔ isBdryV v := by
    intro v
    constructor
    · rintro ⟨f, hf_bdry, hvf⟩
      have hsingle_bdry : Pi.single v (1 : ℝ) ∈ K.bdryCarrier :=
        ⟨f, hf_bdry, hSingle_mem_simp hvf⟩
      rw [hBdryCarrier_eq] at hsingle_bdry
      exact hBsat (Pi.single v 1) hsingle_bdry v (by simp)
    · intro hb
      obtain ⟨t_v, ht_v, hvt_v⟩ := hVcov v
      have hsingle_star : Pi.single v (1 : ℝ) ∈ K.closedStar v :=
        ⟨t_v, ht_v, hvt_v, hSingle_mem_simp hvt_v⟩
      obtain ⟨hZ, _⟩ := (hLstar v).2.2.2 hb
      have hLv0 : (L_star v (Pi.single v 1)) 2 = 0 := by rw [(hLstar v).1]; rfl
      have hsingle_B : Pi.single v (1 : ℝ) ∈ B_set := (hZ _ hsingle_star).2.mp hLv0
      rw [← hBdryCarrier_eq] at hsingle_B
      rcases hsingle_B with ⟨f, hf_bdry, hsingle_f⟩
      refine ⟨f, hf_bdry, ?_⟩
      by_contra hvnf
      have h0 := hsingle_f.2.2 v hvnf
      simp at h0

  have hCharts_all : ∀ v : Fin K.n,
      ((∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f) →
        ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
          ContinuousOn φ_v (K.closedStar v) ∧
          IsZHChartPAOn (closedCube3 1) ψ_v ∧
          (∀ t ∈ K.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
          Set.MapsTo φ_v (K.closedStar v) (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (K.closedStar v) ∧
          (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' {w ∈ K.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
      ((∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
        ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
          let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn φ_v (K.closedStar v) ∧
          IsZHChartPAOn H_plus ψ_v ∧
          (∀ t ∈ K.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
          Set.MapsTo φ_v (K.closedStar v) H_plus ∧
          Set.MapsTo ψ_v H_plus (K.closedStar v) ∧
          (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' (K.closedStar v ∩ K.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_v '' {w ∈ K.closedStar v | w v = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) := by
    intro v
    obtain ⟨hLv0, hLv_inj, hLv_int, hLv_bdry⟩ := hLstar v
    have hDet_v : ∀ t ∈ K.tets, v ∈ zhTetFinset t → pkstTetDetL (L_star v) t ≠ 0 :=
      fun t ht hvt => hTetDet_ne v (L_star v) hLv_inj t (hCard4 t ht)
        (fun w hw => ⟨t, ht, hvt, hw⟩)
    refine ⟨?_, ?_⟩
    · intro hNoBdry
      have hnb : ¬ isBdryV v := by
        intro hb
        obtain ⟨f, hf, hvf⟩ := (hBdryV_iff v).mpr hb
        exact hNoBdry f hf hvf
      obtain ⟨r, hr_pos, hBall⟩ := hLv_int hnb
      exact (hStarCharts K v (L_star v) (r / 2) hNodup hCard4 (hVcov v)
        (half_pos hr_pos) hLv0 hLv_inj hDet_v).1
        (Set.Subset.trans (hCubeSubBall r hr_pos) hBall)
    · intro hExBdry
      have hb : isBdryV v := (hBdryV_iff v).mp hExBdry
      obtain ⟨hZ, r, hr_pos, hHalfBall⟩ := hLv_bdry hb
      refine (hStarCharts K v (L_star v) (r / 2) hNodup hCard4 (hVcov v)
        (half_pos hr_pos) hLv0 hLv_inj hDet_v).2 ⟨?_, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩; exact (hZ w hw).1
      · exact fun x ⟨hx1, hx2⟩ => hHalfBall ⟨hCubeSubBall r hr_pos hx1, hx2⟩
      · rw [hBdryCarrier_eq]
        ext w
        exact and_congr_right fun hw => ((hZ w hw).2).symm

  exact ⟨⟨hNe, hNodup, hCard4, hVcov, hMult12, hOri, hCharts_all⟩,
    hBdryCarrier_eq, hBdryFace_iff⟩

