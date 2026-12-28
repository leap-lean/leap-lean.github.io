import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part05
import Submission.ConwayDiagram.SharedPL.Part06
import Submission.ConwayDiagram.ZeroHandle.Part009

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_rim_subdiv_preserves_3d_vertex_links : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (W : ZHLoopMan3 N_base) (σ : Finset (Fin W.n)),
      IsValidZHLoopMan3 M_carr M_bdry W →
      (σ.card = 2 ∨ σ.card = 3) →
      (∃ f₀ : Finset (Fin W.n), W.isBdryFace f₀ ∧ σ ⊆ f₀) →
      ∀ v : Fin (zhRimSubdivMan W σ).n,
        let lkTris := ((zhRimSubdivMan W σ).tets.filter (fun t => decide (v ∈ tetFinset t))).map
          (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin (zhRimSubdivMan W σ).n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin (zhRimSubdivMan W σ).n), (zhRimSubdivMan W σ).isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin (zhRimSubdivMan W σ).n), (zhRimSubdivMan W σ).isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) :=
by
  intro N_base M_carr M_bdry W σ hValid hCard hBdry v
  obtain ⟨_hTetsNe, hMapNodup, hCard4, _hAllVerts, _hOriFace, _hStarGeom,
    _hFace12, hEdgeLk, hVertLk, _hPreconn, _hMapsCarr, _hOldBdry⟩ := hValid
  have hTetsNodup : W.tets.Nodup := List.Nodup.of_map tetFinset hMapNodup
  have hTetInj : ∀ t₁ ∈ W.tets, ∀ t₂ ∈ W.tets, tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    (List.nodup_map_iff_inj_on hTetsNodup).mp hMapNodup

  
  have hStepSymm : ∀ {m : ℕ} (cells : List (Finset (Fin m))) {x y : Fin m},
      Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) x y →
      Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) y x := by
    intro m cells x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨c, hc, ha, hb⟩
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨c, hc, hb, ha⟩) ih

  have hConnOfHub : ∀ {m : ℕ} (verts : Finset (Fin m)) (cells : List (Finset (Fin m)))
      (x₀ : Fin m),
      x₀ ∈ verts →
      (∀ x ∈ verts, Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) x₀ x) →
      IsSimpleGraphConn verts cells := by
    intro m verts cells x₀ hx₀ hHub
    refine ⟨⟨x₀, hx₀⟩, ?_⟩
    intro x hx y hy
    exact Relation.ReflTransGen.trans (hStepSymm cells (hHub x hx)) (hHub y hy)

  have hPairInj : ∀ {α : Type} [DecidableEq α] (c : α),
      Function.Injective (fun x : α => ({c, x} : Finset α)) := by
    intro α _ c x y hEq
    dsimp only at hEq
    by_cases hxc : x = c
    · subst hxc
      have hy : y ∈ ({x, x} : Finset α) := by
        rw [hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hy
      exact hy.symm
    · have hx : x ∈ ({c, y} : Finset α) := by
        rw [← hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
      rcases Finset.mem_insert.mp hx with rfl | hxy
      · exact absurd rfl hxc
      · exact Finset.mem_singleton.mp hxy

  have hTetMap : ∀ {m₁ m₂ : ℕ} (φ : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      tetFinset (rimMapTet φ t) = (tetFinset t).image φ := by
    intro m₁ m₂ φ t
    ext y
    simp only [tetFinset, rimMapTet, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨t.1, Or.inl rfl, rfl⟩
      · exact ⟨t.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨t.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨t.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

  have hRimSubstInj : ∀ c : Fin W.n, Function.Injective (rimSubst W.n c) := by
    intro c x y hxy
    dsimp only [rimSubst] at hxy
    split_ifs at hxy with hxc hyc
    · rw [hxc, hyc]
    · exact absurd hxy.symm (Fin.castSucc_ne_last y)
    · exact absurd hxy (Fin.castSucc_ne_last x)
    · exact Fin.castSucc_injective W.n hxy

  have hLastMemSubst : ∀ (s : Finset (Fin W.n)) (c : Fin W.n),
      Fin.last W.n ∈ s.image (rimSubst W.n c) ↔ c ∈ s := by
    intro s c
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hEq⟩
      dsimp only [rimSubst] at hEq
      split_ifs at hEq with hxc
      · exact hxc ▸ hx
      · exact absurd hEq (Fin.castSucc_ne_last x)
    · intro hc
      exact ⟨c, hc, by simp [rimSubst]⟩

  have hCastMemSubst : ∀ (s : Finset (Fin W.n)) (c u : Fin W.n),
      Fin.castSucc u ∈ s.image (rimSubst W.n c) ↔ u ∈ s ∧ u ≠ c := by
    intro s c u
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hEq⟩
      dsimp only [rimSubst] at hEq
      split_ifs at hEq with hxc
      · exact absurd hEq.symm (Fin.castSucc_ne_last u)
      · have hxu : x = u := Fin.castSucc_injective W.n hEq
        exact ⟨hxu ▸ hx, hxu ▸ hxc⟩
    · rintro ⟨hu, huc⟩
      exact ⟨u, hu, by simp [rimSubst, huc]⟩

  have hSubstSdiffLast : ∀ (s : Finset (Fin W.n)) (c : Fin W.n),
      s.image (rimSubst W.n c) \ {Fin.last W.n} = (s \ {c}).image Fin.castSucc := by
    intro s c
    ext y
    refine Fin.lastCases ?_ ?_ y
    · simp [Fin.castSucc_ne_last]
    · intro x
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Fin.castSucc_ne_last,
        not_false_eq_true, and_true, hCastMemSubst, Finset.mem_image, Fin.castSucc_inj]
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact hz

  have hSubstSdiffCast : ∀ (s : Finset (Fin W.n)) (c u : Fin W.n), c ≠ u →
      s.image (rimSubst W.n c) \ {Fin.castSucc u} = (s \ {u}).image (rimSubst W.n c) := by
    intro s c u hcu
    have hφu : rimSubst W.n c u = Fin.castSucc u := by simp [rimSubst, Ne.symm hcu]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hne⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      intro hxu; subst hxu; exact hne hφu
    · rintro ⟨x, ⟨hx, hxu⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      intro hEq
      rw [← hφu] at hEq
      exact hxu (hRimSubstInj c hEq)

  let σL : List (Fin W.n) := σ.sort (· ≤ ·)
  have hσL_nodup : σL.Nodup := σ.sort_nodup (· ≤ ·)
  have hσL_mem : ∀ x : Fin W.n, x ∈ σL ↔ x ∈ σ := fun x => Finset.mem_sort (· ≤ ·)
  have hσL_len : σL.length = σ.card := Finset.length_sort (· ≤ ·)

  have hCountσL : ∀ p : Fin W.n → Bool,
      (σL.filter p).length = (σ.filter (fun x => p x = true)).card := by
    intro p
    have hnd : (σL.filter p).Nodup := hσL_nodup.filter p
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, hσL_mem, Finset.mem_filter]

  have hFlatMapFilterConst : ∀ {α β : Type} (L : List α) (F : α → List β)
      (q : β → Bool) (r : α → Bool) (k : ℕ),
      (∀ a ∈ L, ((F a).filter q).length = (if r a then k else 0)) →
      ((L.flatMap F).filter q).length = k * (L.filter r).length := by
    intro α β L F q r k
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro hF
      have ha : ((F a).filter q).length = (if r a then k else 0) := hF a List.mem_cons_self
      have has : ((as.flatMap F).filter q).length = k * (as.filter r).length :=
        ih (fun x hx => hF x (List.mem_cons_of_mem _ hx))
      rw [List.flatMap_cons, List.filter_append, List.length_append, ha, has, List.filter_cons]
      cases r a
      · simp
      · simp; ring

  
  
  
  let emit : Fin W.n × Fin W.n × Fin W.n × Fin W.n →
      List (Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1)) :=
    fun t =>
      if σ ⊆ tetFinset t then
        σL.map (fun c => rimMapTet (rimSubst W.n c) t)
      else
        [rimMapTet Fin.castSucc t]

  have hType1a : ∀ (f : Finset (Fin W.n)), σ ⊆ f →
      ¬ (zhRimSubdivMan W σ).isBdryFace (f.image Fin.castSucc) := by
    intro f hsub ⟨_, hlen⟩
    have hZero : (((W.tets.flatMap emit).filter
        (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length) =
        0 * (W.tets.filter (fun _ => false)).length := by
      refine hFlatMapFilterConst W.tets emit _ (fun _ => false) 0 ?_
      intro t _
      dsimp only [emit]
      by_cases hσt : σ ⊆ tetFinset t
      · simp only [hσt, Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff,
          List.filter_eq_nil_iff, List.mem_map]
        rintro t' ⟨c, hcL, rfl⟩
        rw [decide_eq_true_eq, hTetMap]
        intro hbad
        have hc_f : c ∈ f := hsub ((hσL_mem c).mp hcL)
        have hc_in : Fin.castSucc c ∈ (tetFinset t).image (rimSubst W.n c) :=
          hbad (Finset.mem_image_of_mem _ hc_f)
        exact ((hCastMemSubst (tetFinset t) c c).mp hc_in).2 rfl
      · simp only [hσt, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil]
        have hfalse : decide (f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t)) = false := by
          rw [decide_eq_false_iff_not, hTetMap]
          intro hbad
          refine hσt (fun x hx => ?_)
          have hx' : Fin.castSucc x ∈ (tetFinset t).image Fin.castSucc :=
            hbad (Finset.mem_image_of_mem _ (hsub hx))
          rcases Finset.mem_image.mp hx' with ⟨y, hy, hyx⟩
          exact (Fin.castSucc_injective W.n hyx) ▸ hy
        rw [hfalse]
        rfl
    change ((W.tets.flatMap emit).filter
      (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length = 1 at hlen
    omega

  have hType1b : ∀ (f : Finset (Fin W.n)), f.card = 3 → ¬ (σ ⊆ f) →
      ((zhRimSubdivMan W σ).isBdryFace (f.image Fin.castSucc) ↔ W.isBdryFace f) := by
    intro f hf3 hnsub
    have hf'_card : (f.image Fin.castSucc).card = 3 := by
      rw [Finset.card_image_of_injective f (Fin.castSucc_injective W.n), hf3]
    have hLenEq : ((W.tets.flatMap emit).filter
        (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length =
        1 * (W.tets.filter (fun t => decide (f ⊆ tetFinset t))).length := by
      refine hFlatMapFilterConst W.tets emit _ (fun t => decide (f ⊆ tetFinset t)) 1 ?_
      intro t ht
      dsimp only [emit]
      by_cases hσt : σ ⊆ tetFinset t
      · simp only [hσt, ↓reduceIte, List.filter_map, List.length_map]
        by_cases hft : f ⊆ tetFinset t
        · rw [decide_eq_true hft]
          simp only [↓reduceIte]
          have hsdiff_card : (tetFinset t \ f).card = 1 := by
            have hadd := Finset.card_sdiff_add_card_eq_card hft
            have hc4 := hCard4 t ht
            omega
          obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hsdiff_card
          obtain ⟨c₁, hc₁_σ, hc₁_nf⟩ := Finset.not_subset.mp hnsub
          have hc₁_sdiff : c₁ ∈ tetFinset t \ f := Finset.mem_sdiff.mpr ⟨hσt hc₁_σ, hc₁_nf⟩
          rw [hd_eq, Finset.mem_singleton] at hc₁_sdiff
          have hd_σ : d ∈ σ := hc₁_sdiff ▸ hc₁_σ
          have hPredEq : σL.filter
              ((fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t')) ∘
                fun c => rimMapTet (rimSubst W.n c) t) =
              σL.filter (fun c => decide (c = d)) := by
            refine List.filter_congr fun c hcL => ?_
            have hc_t : c ∈ tetFinset t := hσt ((hσL_mem c).mp hcL)
            simp only [Function.comp_apply, hTetMap, decide_eq_decide]
            constructor
            · intro hsub'
              have hcn : c ∉ f := by
                intro hcf
                have hbad := hsub' (Finset.mem_image_of_mem _ hcf)
                exact ((hCastMemSubst (tetFinset t) c c).mp hbad).2 rfl
              have hc_sd : c ∈ tetFinset t \ f := Finset.mem_sdiff.mpr ⟨hc_t, hcn⟩
              rwa [hd_eq, Finset.mem_singleton] at hc_sd
            · rintro rfl y hy
              rcases Finset.mem_image.mp hy with ⟨x, hxf, rfl⟩
              rw [hCastMemSubst]
              refine ⟨hft hxf, ?_⟩
              intro hxd; subst hxd
              have hx_sd : x ∈ tetFinset t \ f := by rw [hd_eq]; exact Finset.mem_singleton_self x
              exact (Finset.mem_sdiff.mp hx_sd).2 hxf
          rw [hPredEq, hCountσL]
          have hFiltD : σ.filter (fun x => decide (x = d) = true) = {d} := by
            ext x
            simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hd_σ, h⟩⟩
          rw [hFiltD, Finset.card_singleton]
        · rw [decide_eq_false hft]
          simp only [Bool.false_eq_true, ↓reduceIte,
            List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro c _
          simp only [Function.comp_apply, hTetMap, decide_eq_true_eq]
          intro hsub'
          refine hft (fun x hxf => ?_)
          have hx' := hsub' (Finset.mem_image_of_mem _ hxf)
          exact ((hCastMemSubst (tetFinset t) c x).mp hx').1
      · simp only [hσt, ↓reduceIte, List.filter_cons, List.filter_nil]
        have hIff : decide (f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t)) =
            decide (f ⊆ tetFinset t) := by
          rw [hTetMap, decide_eq_decide]
          refine ⟨fun h x hx => ?_, Finset.image_subset_image⟩
          rcases Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hx)) with ⟨y, hy, hyx⟩
          exact (Fin.castSucc_injective W.n hyx) ▸ hy
        rw [hIff]
        cases decide (f ⊆ tetFinset t) <;> rfl
    unfold ZHLoopMan3.isBdryFace
    change ((f.image Fin.castSucc).card = 3 ∧
      ((W.tets.flatMap emit).filter
        (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length = 1) ↔ _
    rw [hf'_card, hLenEq, one_mul, hf3]

  have hType2 : ∀ (g : Finset (Fin W.n)), g.card = 2 →
      ((zhRimSubdivMan W σ).isBdryFace (insert (Fin.last W.n) (g.image Fin.castSucc)) ↔
        (σ \ g).card = 1 ∧ W.isBdryFace (σ ∪ g)) := by
    intro g hg2
    let f' : Finset (Fin (W.n + 1)) := insert (Fin.last W.n) (g.image Fin.castSucc)
    have hlast_ng : Fin.last W.n ∉ g.image Fin.castSucc := by
      rw [Finset.mem_image]
      rintro ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx
    have hf'_card : f'.card = 3 := by
      dsimp only [f']
      rw [Finset.card_insert_of_notMem hlast_ng,
        Finset.card_image_of_injective g (Fin.castSucc_injective W.n), hg2]
    have hLenEq : ((W.tets.flatMap emit).filter (fun t' => decide (f' ⊆ tetFinset t'))).length =
        (σ \ g).card * (W.tets.filter (fun t => decide (σ ∪ g ⊆ tetFinset t))).length := by
      refine hFlatMapFilterConst W.tets emit _ (fun t => decide (σ ∪ g ⊆ tetFinset t))
        (σ \ g).card ?_
      intro t _
      dsimp only [emit]
      by_cases hσt : σ ⊆ tetFinset t
      · simp only [hσt, ↓reduceIte, List.filter_map, List.length_map]
        by_cases hgt : g ⊆ tetFinset t
        · have hug : σ ∪ g ⊆ tetFinset t := Finset.union_subset hσt hgt
          rw [decide_eq_true hug]
          simp only [↓reduceIte]
          have hPredEq : σL.filter
              ((fun t' => decide (f' ⊆ tetFinset t')) ∘ fun c => rimMapTet (rimSubst W.n c) t) =
              σL.filter (fun c => decide (c ∉ g)) := by
            refine List.filter_congr fun c hcL => ?_
            have hc_t : c ∈ tetFinset t := hσt ((hσL_mem c).mp hcL)
            simp only [Function.comp_apply, hTetMap, decide_eq_decide, f', Finset.insert_subset_iff,
              hLastMemSubst, hc_t, true_and]
            constructor
            · intro hsub' hcg
              have hbad := hsub' (Finset.mem_image_of_mem _ hcg)
              exact ((hCastMemSubst (tetFinset t) c c).mp hbad).2 rfl
            · intro hcng y hy
              rcases Finset.mem_image.mp hy with ⟨x, hxg, rfl⟩
              rw [hCastMemSubst]
              exact ⟨hgt hxg, fun hxc => hcng (hxc ▸ hxg)⟩
          rw [hPredEq, hCountσL]
          congr 1
          ext x
          simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
        · have hnug : ¬ (σ ∪ g ⊆ tetFinset t) := fun h => hgt (Finset.subset_union_right.trans h)
          rw [decide_eq_false hnug]
          simp only [Bool.false_eq_true, ↓reduceIte,
            List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro c _
          simp only [Function.comp_apply, hTetMap, decide_eq_true_eq, f', Finset.insert_subset_iff]
          rintro ⟨_, hsub'⟩
          refine hgt (fun x hxg => ?_)
          exact ((hCastMemSubst (tetFinset t) c x).mp (hsub' (Finset.mem_image_of_mem _ hxg))).1
      · have hnug : ¬ (σ ∪ g ⊆ tetFinset t) := fun h => hσt (Finset.subset_union_left.trans h)
        rw [decide_eq_false hnug]
        simp only [hσt, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
          List.filter_nil]
        have hfalse : decide (f' ⊆ tetFinset (rimMapTet Fin.castSucc t)) = false := by
          rw [decide_eq_false_iff_not, hTetMap]
          intro hbad
          have hlast_in := hbad (Finset.mem_insert_self (Fin.last W.n) _)
          rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        rw [hfalse]
        rfl
    unfold ZHLoopMan3.isBdryFace
    change (f'.card = 3 ∧
      ((W.tets.flatMap emit).filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 1) ↔ _
    rw [hf'_card, hLenEq, mul_eq_one]
    have hCardRel : (σ \ g).card + g.card = (σ ∪ g).card := Finset.card_sdiff_add_card σ g
    constructor
    · rintro ⟨_, hsd1, hmult1⟩
      exact ⟨hsd1, ⟨by omega, hmult1⟩⟩
    · rintro ⟨hsd1, ⟨_, hmult1⟩⟩
      exact ⟨rfl, hsd1, hmult1⟩

  have hLastBdry : ∃ f' : Finset (Fin (zhRimSubdivMan W σ).n),
      (zhRimSubdivMan W σ).isBdryFace f' ∧ Fin.last W.n ∈ f' := by
    obtain ⟨f₀, hf₀_bdry, hσ_f₀⟩ := hBdry
    have hσ_pos : 0 < σ.card := by omega
    obtain ⟨c₀, hc₀_σ⟩ := Finset.card_pos.mp hσ_pos
    have hc₀_f₀ : c₀ ∈ f₀ := hσ_f₀ hc₀_σ
    let g₀ : Finset (Fin W.n) := f₀ \ {c₀}
    have hg₀_card : g₀.card = 2 := by
      have hsub : ({c₀} : Finset (Fin W.n)) ⊆ f₀ := Finset.singleton_subset_iff.mpr hc₀_f₀
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      have hf₀3 := hf₀_bdry.1
      simp only [Finset.card_singleton] at hadd
      dsimp only [g₀]
      omega
    have hUnion : σ ∪ g₀ = f₀ := by
      ext x
      simp only [Finset.mem_union, g₀, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (hxσ | ⟨hxf₀, _⟩)
        · exact hσ_f₀ hxσ
        · exact hxf₀
      · intro hxf₀
        by_cases hxc : x = c₀
        · exact Or.inl (hxc ▸ hc₀_σ)
        · exact Or.inr ⟨hxf₀, hxc⟩
    have hSdiff : σ \ g₀ = {c₀} := by
      ext x
      simp only [Finset.mem_sdiff, g₀, Finset.mem_singleton]
      constructor
      · rintro ⟨hxσ, hnot⟩
        by_contra hxc
        exact hnot ⟨hσ_f₀ hxσ, hxc⟩
      · rintro rfl
        exact ⟨hc₀_σ, fun h => h.2 rfl⟩
    refine ⟨insert (Fin.last W.n) (g₀.image Fin.castSucc), ?_, Finset.mem_insert_self _ _⟩
    rw [hType2 g₀ hg₀_card, hSdiff, Finset.card_singleton, hUnion]
    exact ⟨rfl, hf₀_bdry⟩

  have hCastBdryIff : ∀ u : Fin W.n,
      (∃ f' : Finset (Fin (zhRimSubdivMan W σ).n),
        (zhRimSubdivMan W σ).isBdryFace f' ∧ Fin.castSucc u ∈ f') ↔
      (∃ f : Finset (Fin W.n), W.isBdryFace f ∧ u ∈ f) := by
    intro u
    constructor
    · rintro ⟨f', hf'_bdry, hu_f'⟩
      let g : Finset (Fin W.n) := Finset.univ.filter (fun x => Fin.castSucc x ∈ f')
      have hu_g : u ∈ g := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_f'⟩
      by_cases hlast : Fin.last W.n ∈ f'
      · have hf'_eq : f' = insert (Fin.last W.n) (g.image Fin.castSucc) := by
          ext y
          refine Fin.lastCases ?_ ?_ y
          · simp [hlast]
          · intro x
            simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_image,
              Fin.castSucc_inj, g, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ => hzx ▸ hz⟩
        have hlast_ng : Fin.last W.n ∉ g.image Fin.castSucc := by
          rw [Finset.mem_image]; rintro ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
        have hg2 : g.card = 2 := by
          have hc3 : f'.card = 3 := hf'_bdry.1
          rw [hf'_eq, Finset.card_insert_of_notMem hlast_ng,
            Finset.card_image_of_injective g (Fin.castSucc_injective W.n)] at hc3
          omega
        rw [hf'_eq] at hf'_bdry
        obtain ⟨_, hbdry_ug⟩ := (hType2 g hg2).mp hf'_bdry
        exact ⟨σ ∪ g, hbdry_ug, Finset.mem_union_right _ hu_g⟩
      · have hf'_eq : f' = g.image Fin.castSucc := by
          ext y
          refine Fin.lastCases ?_ ?_ y
          · simp [hlast, Fin.castSucc_ne_last]
          · intro x
            simp only [Finset.mem_image, Fin.castSucc_inj, g, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ => hzx ▸ hz⟩
        have hg3 : g.card = 3 := by
          have hc3 : f'.card = 3 := hf'_bdry.1
          rwa [hf'_eq, Finset.card_image_of_injective g (Fin.castSucc_injective W.n)] at hc3
        rw [hf'_eq] at hf'_bdry
        have hnsub : ¬ (σ ⊆ g) := fun hsub => hType1a g hsub hf'_bdry
        exact ⟨g, (hType1b g hg3 hnsub).mp hf'_bdry, hu_g⟩
    · rintro ⟨f, hf_bdry, hu_f⟩
      by_cases hsub : σ ⊆ f
      · have hnot_sub_u : ¬ (σ ⊆ ({u} : Finset (Fin W.n))) := by
          intro hbad
          have hle := Finset.card_le_card hbad
          rw [Finset.card_singleton] at hle
          omega
        obtain ⟨c, hc_σ, hc_nu⟩ := Finset.not_subset.mp hnot_sub_u
        rw [Finset.mem_singleton] at hc_nu
        have hc_f : c ∈ f := hsub hc_σ
        let g : Finset (Fin W.n) := f \ {c}
        have hg2 : g.card = 2 := by
          have hs : ({c} : Finset (Fin W.n)) ⊆ f := Finset.singleton_subset_iff.mpr hc_f
          have hadd := Finset.card_sdiff_add_card_eq_card hs
          have hf3 := hf_bdry.1
          simp only [Finset.card_singleton] at hadd
          dsimp only [g]
          omega
        have hu_g : u ∈ g := Finset.mem_sdiff.mpr ⟨hu_f, Finset.mem_singleton.not.mpr (Ne.symm hc_nu)⟩
        have hUnion : σ ∪ g = f := by
          ext x
          simp only [Finset.mem_union, g, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (hxσ | ⟨hxf, _⟩)
            · exact hsub hxσ
            · exact hxf
          · intro hxf
            by_cases hxc : x = c
            · exact Or.inl (hxc ▸ hc_σ)
            · exact Or.inr ⟨hxf, hxc⟩
        have hSdiff : σ \ g = {c} := by
          ext x
          simp only [Finset.mem_sdiff, g, Finset.mem_singleton]
          constructor
          · rintro ⟨hxσ, hnot⟩
            by_contra hxc
            exact hnot ⟨hsub hxσ, hxc⟩
          · rintro rfl
            exact ⟨hc_σ, fun h => h.2 rfl⟩
        refine ⟨insert (Fin.last W.n) (g.image Fin.castSucc), ?_,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_g)⟩
        rw [hType2 g hg2, hSdiff, Finset.card_singleton, hUnion]
        exact ⟨rfl, hf_bdry⟩
      · exact ⟨f.image Fin.castSucc, (hType1b f hf_bdry.1 hsub).mpr hf_bdry,
          Finset.mem_image_of_mem _ hu_f⟩

  
  
  
  have hInjTransport : ∀ (u : Fin W.n) (φ : Fin W.n → Fin (W.n + 1))
      (lkTris' : List (Finset (Fin (W.n + 1)))),
      Function.Injective φ →
      let lkTris_u := (W.tets.filter (fun t => decide (u ∈ tetFinset t))).map
        (fun t => tetFinset t \ {u})
      let lkEdgesSet_u := (Finset.univ : Finset (Finset (Fin W.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris_u, s ⊆ f)
      let lkVerts_u := Finset.univ.filter (fun x => ∃ f ∈ lkTris_u, x ∈ f)
      let lkEdgesSet' := (Finset.univ : Finset (Finset (Fin (W.n + 1)))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris', s ⊆ f)
      let lkVerts' := Finset.univ.filter (fun x => ∃ f ∈ lkTris', x ∈ f)
      lkTris' = lkTris_u.map (Finset.image φ) →
      IsSimpleGraphConn lkVerts' lkTris' ∧
      (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) =
        (lkVerts_u.card : ℤ) - (lkEdgesSet_u.card : ℤ) + (lkTris_u.length : ℤ) := by
    intro u φ lkTris' hφ lkTris_u lkEdgesSet_u lkVerts_u lkEdgesSet' lkVerts' hTrisEq
    have hVertsEq : lkVerts' = lkVerts_u.image φ := by
      ext y
      simp only [lkVerts', lkVerts_u, hTrisEq, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, hyf⟩
        rcases Finset.mem_image.mp hyf with ⟨x, hxf, rfl⟩
        exact ⟨x, ⟨f, hf, hxf⟩, rfl⟩
      · rintro ⟨x, ⟨f, hf, hxf⟩, rfl⟩
        exact ⟨f.image φ, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem φ hxf⟩
    have hEdgesEq : lkEdgesSet' = lkEdgesSet_u.image (Finset.image φ) := by
      ext s'
      simp only [lkEdgesSet', lkEdgesSet_u, hTrisEq, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨hs'2, _, ⟨f, hf, rfl⟩, hsub⟩
        let s : Finset (Fin W.n) := f.filter (fun x => φ x ∈ s')
        have hs_img : s.image φ = s' := by
          ext y
          simp only [Finset.mem_image, s, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hy
            rcases Finset.mem_image.mp (hsub hy) with ⟨x, hxf, rfl⟩
            exact ⟨x, ⟨hxf, hy⟩, rfl⟩
        have hs2 : s.card = 2 := by
          rw [← Finset.card_image_of_injective s hφ, hs_img]
          exact hs'2
        exact ⟨s, ⟨hs2, f, hf, Finset.filter_subset _ f⟩, hs_img⟩
      · rintro ⟨s, ⟨hs2, f, hf, hsf⟩, rfl⟩
        refine ⟨by rw [Finset.card_image_of_injective s hφ, hs2], f.image φ, ⟨f, hf, rfl⟩,
          Finset.image_subset_image hsf⟩
    obtain ⟨hNe_u, hWalk_u⟩ := (hVertLk u).1
    have hLiftWalk : ∀ {a b : Fin W.n},
        Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris_u, x ∈ c ∧ y ∈ c) a b →
        Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris', x ∈ c ∧ y ∈ c) (φ a) (φ b) := by
      intro a b hRel
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨c, hc, hx, hy⟩
        refine Relation.ReflTransGen.tail ih ⟨c.image φ, ?_,
          Finset.mem_image_of_mem φ hx, Finset.mem_image_of_mem φ hy⟩
        rw [hTrisEq]
        exact List.mem_map_of_mem hc
    refine ⟨⟨by rw [hVertsEq]; exact hNe_u.image φ, ?_⟩, ?_⟩
    · intro x' hx' y' hy'
      rw [hVertsEq] at hx' hy'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
      exact hLiftWalk (hWalk_u x hx y hy)
    · rw [hVertsEq, Finset.card_image_of_injective _ hφ,
        hEdgesEq, Finset.card_image_of_injective _ (Finset.image_injective hφ),
        hTrisEq, List.length_map]

  
  
  
  have hLastLink :
      let lkTris_last := ((zhRimSubdivMan W σ).tets.filter
        (fun t => decide (Fin.last W.n ∈ tetFinset t))).map (fun t => tetFinset t \ {Fin.last W.n})
      let lkEdgesSet_last := (Finset.univ : Finset (Finset (Fin (zhRimSubdivMan W σ).n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris_last, s ⊆ f)
      let lkVerts_last := Finset.univ.filter (fun u => ∃ f ∈ lkTris_last, u ∈ f)
      IsSimpleGraphConn lkVerts_last lkTris_last ∧
      (lkVerts_last.card : ℤ) - (lkEdgesSet_last.card : ℤ) + (lkTris_last.length : ℤ) = 1 := by
    intro lkTris_last lkEdgesSet_last lkVerts_last
    let L_σ := W.tets.filter (fun t => decide (σ ⊆ tetFinset t))
    have hTrisLastEq : lkTris_last =
        L_σ.flatMap (fun t => σL.map (fun c => (tetFinset t \ {c}).image Fin.castSucc)) := by
      change (((W.tets.flatMap emit).filter
        (fun t => decide (Fin.last W.n ∈ tetFinset t))).map
        (fun t => tetFinset t \ {Fin.last W.n})) = _
      dsimp only [L_σ]
      have hGen : ∀ ts : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
          (((ts.flatMap emit).filter
            (fun t => decide (Fin.last W.n ∈ tetFinset t))).map
            (fun t => tetFinset t \ {Fin.last W.n})) =
          (ts.filter (fun t => decide (σ ⊆ tetFinset t))).flatMap
            (fun t => σL.map (fun c => (tetFinset t \ {c}).image Fin.castSucc)) := by
        intro ts
        induction ts with
        | nil => rfl
        | cons t ts ih =>
          rw [List.flatMap_cons, List.filter_append, List.map_append, ih, List.filter_cons]
          dsimp only [emit]
          by_cases hσt : σ ⊆ tetFinset t
          · rw [decide_eq_true hσt]
            simp only [hσt, ↓reduceIte, List.flatMap_cons]
            congr 1
            rw [List.filter_map, List.map_map]
            have hAllTrue : σL.filter
                ((fun t' => decide (Fin.last W.n ∈ tetFinset t')) ∘
                  fun c => rimMapTet (rimSubst W.n c) t) = σL := by
              rw [List.filter_eq_self]
              intro c hcL
              simp only [Function.comp_apply, hTetMap, decide_eq_true_eq, hLastMemSubst]
              exact hσt ((hσL_mem c).mp hcL)
            rw [hAllTrue]
            refine List.map_congr_left fun c _ => ?_
            simp only [Function.comp_apply, hTetMap, hSubstSdiffLast]
          · rw [decide_eq_false hσt]
            simp only [hσt, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
              List.filter_nil]
            have hfalse : decide (Fin.last W.n ∈ tetFinset (rimMapTet Fin.castSucc t)) = false := by
              rw [decide_eq_false_iff_not, hTetMap, Finset.mem_image]
              rintro ⟨x, _, hx⟩
              exact Fin.castSucc_ne_last x hx
            rw [hfalse]
            rfl
      exact hGen W.tets

    rcases hCard with hCard2 | hCard3
    · 
      obtain ⟨a, b, hab_ne, hσ_eq⟩ := Finset.card_eq_two.mp hCard2
      obtain ⟨f₀, hf₀_bdry, hσ_f₀⟩ := hBdry
      have hf₀_ne : W.tets.filter (fun t => decide (f₀ ⊆ tetFinset t)) ≠ [] := by
        intro hnil
        have h1 := hf₀_bdry.2
        rw [hnil] at h1
        nomatch h1
      obtain ⟨t₀, ht₀_filt⟩ := List.exists_mem_of_ne_nil _ hf₀_ne
      rcases List.mem_filter.mp ht₀_filt with ⟨ht₀_mem, hf₀_t₀_dec⟩
      have hσ_t₀ : σ ⊆ tetFinset t₀ := hσ_f₀.trans (of_decide_eq_true hf₀_t₀_dec)
      have ht₀_Lσ : t₀ ∈ L_σ := List.mem_filter.mpr ⟨ht₀_mem, decide_eq_true hσ_t₀⟩
      have hSimp_σ : W.isSimplexOf σ :=
        ⟨⟨a, by simp [hσ_eq]⟩, t₀, ht₀_mem, hσ_t₀⟩

      let E_e : List (Finset (Fin W.n)) := L_σ.map (fun t => tetFinset t \ σ)
      let V_e : Finset (Fin W.n) := Finset.univ.filter (fun x => ∃ s ∈ E_e, x ∈ s)
      have hEe_len : E_e.length = L_σ.length := List.length_map _
      have hEe_props : ∀ s ∈ E_e, s.card = 2 ∧ s ⊆ V_e ∧ a ∉ s ∧ b ∉ s := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t, htL, rfl⟩
        rcases List.mem_filter.mp htL with ⟨ht_mem, hσt_dec⟩
        have hσt : σ ⊆ tetFinset t := of_decide_eq_true hσt_dec
        have hscard : (tetFinset t \ σ).card = 2 := by
          have hadd := Finset.card_sdiff_add_card_eq_card hσt
          have hc4 := hCard4 t ht_mem
          omega
        refine ⟨hscard, ?_, ?_, ?_⟩
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, tetFinset t \ σ, hs, hx⟩
        · intro ha_s
          exact (Finset.mem_sdiff.mp ha_s).2 (by simp [hσ_eq])
        · intro hb_s
          exact (Finset.mem_sdiff.mp hb_s).2 (by simp [hσ_eq])
      have ha_nVe : a ∉ V_e := by
        intro ha
        rcases (Finset.mem_filter.mp ha).2 with ⟨s, hs, has⟩
        exact (hEe_props s hs).2.2.1 has
      have hb_nVe : b ∉ V_e := by
        intro hb
        rcases (Finset.mem_filter.mp hb).2 with ⟨s, hs, hbs⟩
        exact (hEe_props s hs).2.2.2 hbs
      have hEe_nodup : E_e.Nodup := by
        refine List.Nodup.map_on ?_ (hTetsNodup.filter _)
        intro t₁ ht₁ t₂ ht₂ hEq
        have hσ1 : σ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hσ2 : σ ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        refine hTetInj t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 ?_
        rw [← Finset.sdiff_union_of_subset hσ1, ← Finset.sdiff_union_of_subset hσ2, hEq]

      let s₀ : Finset (Fin W.n) := tetFinset t₀ \ σ
      have hs₀_Ee : s₀ ∈ E_e := List.mem_map_of_mem ht₀_Lσ
      obtain ⟨x₀, hx₀_s₀⟩ := Finset.card_pos.mp (by rw [(hEe_props s₀ hs₀_Ee).1]; omega)
      have hx₀_Ve : x₀ ∈ V_e := (hEe_props s₀ hs₀_Ee).2.1 hx₀_s₀

      have hSdiffA : ∀ t ∈ L_σ, tetFinset t \ {a} = insert b (tetFinset t \ σ) := by
        intro t htL
        have hσt : σ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp htL).2
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, hσ_eq]
        constructor
        · rintro ⟨hxt, hxa⟩
          by_cases hxb : x = b
          · exact Or.inl hxb
          · exact Or.inr ⟨hxt, by simp [hxa, hxb]⟩
        · rintro (rfl | ⟨hxt, hxab⟩)
          · exact ⟨hσt (by simp [hσ_eq]), Ne.symm hab_ne⟩
          · exact ⟨hxt, fun hxa => hxab (by simp [hxa])⟩

      have hSdiffB : ∀ t ∈ L_σ, tetFinset t \ {b} = insert a (tetFinset t \ σ) := by
        intro t htL
        have hσt : σ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp htL).2
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, hσ_eq]
        constructor
        · rintro ⟨hxt, hxb⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨hxt, by simp [hxa, hxb]⟩
        · rintro (rfl | ⟨hxt, hxab⟩)
          · exact ⟨hσt (by simp [hσ_eq]), hab_ne⟩
          · exact ⟨hxt, fun hxb => hxab (by simp [hxb])⟩

      have hMemTrisLast : ∀ f' : Finset (Fin (W.n + 1)),
          f' ∈ lkTris_last ↔
            ∃ s ∈ E_e, f' = (insert b s).image Fin.castSucc ∨
              f' = (insert a s).image Fin.castSucc := by
        intro f'
        rw [hTrisLastEq, List.mem_flatMap]
        constructor
        · rintro ⟨t, htL, hf'_map⟩
          rcases List.mem_map.mp hf'_map with ⟨c, hcL, rfl⟩
          have hcσ : c ∈ σ := (hσL_mem c).mp hcL
          rw [hσ_eq, Finset.mem_insert, Finset.mem_singleton] at hcσ
          refine ⟨tetFinset t \ σ, List.mem_map_of_mem htL, ?_⟩
          rcases hcσ with rfl | rfl
          · exact Or.inl (congrArg (Finset.image Fin.castSucc) (hSdiffA t htL))
          · exact Or.inr (congrArg (Finset.image Fin.castSucc) (hSdiffB t htL))
        · rintro ⟨s, hs_Ee, hOr⟩
          rcases List.mem_map.mp hs_Ee with ⟨t, htL, rfl⟩
          refine ⟨t, htL, List.mem_map.mpr ?_⟩
          rcases hOr with rfl | rfl
          · exact ⟨a, (hσL_mem a).mpr (by simp [hσ_eq]),
              congrArg (Finset.image Fin.castSucc) (hSdiffA t htL)⟩
          · exact ⟨b, (hσL_mem b).mpr (by simp [hσ_eq]),
              congrArg (Finset.image Fin.castSucc) (hSdiffB t htL)⟩

      have hTrisLastLen : lkTris_last.length = 2 * E_e.length := by
        rw [hTrisLastEq, hEe_len]
        have hLen2 : ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
            (L.flatMap (fun t => σL.map (fun c => (tetFinset t \ {c}).image Fin.castSucc))).length =
            2 * L.length := by
          intro L
          induction L with
          | nil => rfl
          | cons t ts ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map, hσL_len, hCard2, ih]
            simp only [List.length_cons]
            ring
        exact hLen2 L_σ

      have hVertsLastEq : lkVerts_last =
          insert (Fin.castSucc a) (insert (Fin.castSucc b) (V_e.image Fin.castSucc)) := by
        ext y
        simp only [lkVerts_last, Finset.mem_filter, Finset.mem_univ, true_and, hMemTrisLast,
          Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨f', ⟨s, hs_Ee, rfl | rfl⟩, hy_f'⟩
          · rcases Finset.mem_image.mp hy_f' with ⟨x, hxs, rfl⟩
            rcases Finset.mem_insert.mp hxs with rfl | hxs'
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨x, (hEe_props s hs_Ee).2.1 hxs', rfl⟩)
          · rcases Finset.mem_image.mp hy_f' with ⟨x, hxs, rfl⟩
            rcases Finset.mem_insert.mp hxs with rfl | hxs'
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨x, (hEe_props s hs_Ee).2.1 hxs', rfl⟩)
        · rintro (rfl | rfl | ⟨x, hx_Ve, rfl⟩)
          · exact ⟨(insert a s₀).image Fin.castSucc, ⟨s₀, hs₀_Ee, Or.inr rfl⟩,
              Finset.mem_image_of_mem _ (Finset.mem_insert_self a s₀)⟩
          · exact ⟨(insert b s₀).image Fin.castSucc, ⟨s₀, hs₀_Ee, Or.inl rfl⟩,
              Finset.mem_image_of_mem _ (Finset.mem_insert_self b s₀)⟩
          · rcases (Finset.mem_filter.mp hx_Ve).2 with ⟨s, hs_Ee, hxs⟩
            exact ⟨(insert a s).image Fin.castSucc, ⟨s, hs_Ee, Or.inr rfl⟩,
              Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hxs)⟩

      have hVertsLastCard : lkVerts_last.card = V_e.card + 2 := by
        have ha_notin : Fin.castSucc a ∉ insert (Fin.castSucc b) (V_e.image Fin.castSucc) := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with hab | ha_img
          · exact hab_ne (Fin.castSucc_injective W.n hab)
          · rcases Finset.mem_image.mp ha_img with ⟨x, hx, hxa⟩
            exact ha_nVe ((Fin.castSucc_injective W.n hxa) ▸ hx)
        have hb_notin : Fin.castSucc b ∉ V_e.image Fin.castSucc := by
          intro hb_img
          rcases Finset.mem_image.mp hb_img with ⟨x, hx, hxb⟩
          exact hb_nVe ((Fin.castSucc_injective W.n hxb) ▸ hx)
        rw [hVertsLastEq, Finset.card_insert_of_notMem ha_notin,
          Finset.card_insert_of_notMem hb_notin,
          Finset.card_image_of_injective V_e (Fin.castSucc_injective W.n)]

      let E_base : Finset (Finset (Fin (W.n + 1))) :=
        E_e.toFinset.image (Finset.image Fin.castSucc)
      let E_a : Finset (Finset (Fin (W.n + 1))) :=
        V_e.image (fun x => ({Fin.castSucc a, Fin.castSucc x} : Finset (Fin (W.n + 1))))
      let E_b : Finset (Finset (Fin (W.n + 1))) :=
        V_e.image (fun x => ({Fin.castSucc b, Fin.castSucc x} : Finset (Fin (W.n + 1))))

      have hEdgesLastEq : lkEdgesSet_last = E_base ∪ (E_a ∪ E_b) := by
        ext e'
        simp only [lkEdgesSet_last, Finset.mem_filter, Finset.mem_univ, true_and, hMemTrisLast,
          Finset.mem_union]
        constructor
        · rintro ⟨he'2, f', ⟨s, hs_Ee, hOr⟩, hsub⟩
          have hSubHelper : ∀ (d : Fin W.n), d = a ∨ d = b →
              e' ⊆ (insert d s).image Fin.castSucc →
              e' ∈ E_base ∨ (e' ∈ E_a ∨ e' ∈ E_b) := by
            intro d hd_ab hsub_d
            let e : Finset (Fin W.n) := (insert d s).filter (fun z => Fin.castSucc z ∈ e')
            have he_img : e.image Fin.castSucc = e' := by
              ext y
              simp only [Finset.mem_image, e, Finset.mem_filter]
              constructor
              · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact hz
              · intro hy
                rcases Finset.mem_image.mp (hsub_d hy) with ⟨z, hzs, rfl⟩
                exact ⟨z, ⟨hzs, hy⟩, rfl⟩
            have he2 : e.card = 2 := by
              rw [← Finset.card_image_of_injective e (Fin.castSucc_injective W.n), he_img]
              exact he'2
            have he_sub : e ⊆ insert d s := Finset.filter_subset _ _
            by_cases hde : d ∈ e
            · have hsd1 : (e \ {d}).card = 1 := by
                have hadd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hde)
                simp only [Finset.card_singleton] at hadd
                omega
              obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsd1
              have hx_mem : x ∈ e \ {d} := by rw [hx_eq]; exact Finset.mem_singleton_self x
              rcases Finset.mem_sdiff.mp hx_mem with ⟨hxe, hxd⟩
              rw [Finset.mem_singleton] at hxd
              have hx_s : x ∈ s := by
                rcases Finset.mem_insert.mp (he_sub hxe) with rfl | hxs
                · exact absurd rfl hxd
                · exact hxs
              have hx_Ve : x ∈ V_e := (hEe_props s hs_Ee).2.1 hx_s
              have he_pair : e = {d, x} := by
                ext z
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hze
                  by_cases hzd : z = d
                  · exact Or.inl hzd
                  · have hz_sd : z ∈ e \ {d} := Finset.mem_sdiff.mpr ⟨hze, Finset.mem_singleton.not.mpr hzd⟩
                    rw [hx_eq, Finset.mem_singleton] at hz_sd
                    exact Or.inr hz_sd
                · rintro (rfl | rfl)
                  · exact hde
                  · exact hxe
              have he'_pair : e' = {Fin.castSucc d, Fin.castSucc x} := by
                rw [← he_img, he_pair]
                ext y
                simp
              rcases hd_ab with rfl | rfl
              · exact Or.inr (Or.inl (he'_pair ▸ Finset.mem_image_of_mem _ hx_Ve))
              · exact Or.inr (Or.inr (he'_pair ▸ Finset.mem_image_of_mem _ hx_Ve))
            · have he_s : e ⊆ s := by
                intro z hze
                rcases Finset.mem_insert.mp (he_sub hze) with rfl | hzs
                · exact absurd hze hde
                · exact hzs
              have hs2 : s.card = 2 := (hEe_props s hs_Ee).1
              have hes_eq : e = s := Finset.eq_of_subset_of_card_le he_s (by omega)
              left
              rw [← he_img, hes_eq]
              exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hs_Ee)
          rcases hOr with rfl | rfl
          · exact hSubHelper b (Or.inr rfl) hsub
          · exact hSubHelper a (Or.inl rfl) hsub
        · rintro (he_base | he_a | he_b)
          · rcases Finset.mem_image.mp he_base with ⟨s, hs_tf, rfl⟩
            have hs_Ee : s ∈ E_e := List.mem_toFinset.mp hs_tf
            refine ⟨?_, (insert a s).image Fin.castSucc, ⟨s, hs_Ee, Or.inr rfl⟩,
              Finset.image_subset_image (Finset.subset_insert a s)⟩
            rw [Finset.card_image_of_injective s (Fin.castSucc_injective W.n)]
            exact (hEe_props s hs_Ee).1
          · rcases Finset.mem_image.mp he_a with ⟨x, hx_Ve, rfl⟩
            rcases (Finset.mem_filter.mp hx_Ve).2 with ⟨s, hs_Ee, hxs⟩
            have hax : Fin.castSucc a ≠ Fin.castSucc x := fun h =>
              ha_nVe ((Fin.castSucc_injective W.n h) ▸ hx_Ve)
            refine ⟨Finset.card_pair hax, (insert a s).image Fin.castSucc,
              ⟨s, hs_Ee, Or.inr rfl⟩, ?_⟩
            refine Finset.insert_subset_iff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_insert_self a s),
              Finset.singleton_subset_iff.mpr
                (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hxs))⟩
          · rcases Finset.mem_image.mp he_b with ⟨x, hx_Ve, rfl⟩
            rcases (Finset.mem_filter.mp hx_Ve).2 with ⟨s, hs_Ee, hxs⟩
            have hbx : Fin.castSucc b ≠ Fin.castSucc x := fun h =>
              hb_nVe ((Fin.castSucc_injective W.n h) ▸ hx_Ve)
            refine ⟨Finset.card_pair hbx, (insert b s).image Fin.castSucc,
              ⟨s, hs_Ee, Or.inl rfl⟩, ?_⟩
            refine Finset.insert_subset_iff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_insert_self b s),
              Finset.singleton_subset_iff.mpr
                (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hxs))⟩

      have hDisj_ab : Disjoint E_a E_b := by
        rw [Finset.disjoint_left]
        intro e' hea heb
        rcases Finset.mem_image.mp hea with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp heb with ⟨y, hy_Ve, hEq⟩
        have ha_mem : Fin.castSucc a ∈ ({Fin.castSucc b, Fin.castSucc y} : Finset _) :=
          hEq ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at ha_mem
        rcases ha_mem with rfl | rfl
        · exact hab_ne rfl
        · exact ha_nVe hy_Ve

      have hDisj_base : Disjoint E_base (E_a ∪ E_b) := by
        rw [Finset.disjoint_left]
        intro e' he_base he_ab
        rcases Finset.mem_image.mp he_base with ⟨s, hs_tf, rfl⟩
        have hs_Ee : s ∈ E_e := List.mem_toFinset.mp hs_tf
        rcases Finset.mem_union.mp he_ab with hea | heb
        · rcases Finset.mem_image.mp hea with ⟨x, _, hEq⟩
          have ha_in : Fin.castSucc a ∈ s.image Fin.castSucc :=
            hEq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_image.mp ha_in with ⟨z, hzs, hza⟩
          exact (hEe_props s hs_Ee).2.2.1 ((Fin.castSucc_injective W.n hza) ▸ hzs)
        · rcases Finset.mem_image.mp heb with ⟨x, _, hEq⟩
          have hb_in : Fin.castSucc b ∈ s.image Fin.castSucc :=
            hEq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_image.mp hb_in with ⟨z, hzs, hzb⟩
          exact (hEe_props s hs_Ee).2.2.2 ((Fin.castSucc_injective W.n hzb) ▸ hzs)

      have hEdgesLastCard : lkEdgesSet_last.card = E_e.length + 2 * V_e.card := by
        rw [hEdgesLastEq, Finset.card_union_of_disjoint hDisj_base,
          Finset.card_union_of_disjoint hDisj_ab]
        have hc_base : E_base.card = E_e.length := by
          dsimp only [E_base]
          rw [Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective W.n)),
            List.toFinset_card_of_nodup hEe_nodup]
        have hc_a : E_a.card = V_e.card :=
          Finset.card_image_of_injective V_e
            ((hPairInj (Fin.castSucc a)).comp (Fin.castSucc_injective W.n))
        have hc_b : E_b.card = V_e.card :=
          Finset.card_image_of_injective V_e
            ((hPairInj (Fin.castSucc b)).comp (Fin.castSucc_injective W.n))
        rw [hc_base, hc_a, hc_b]
        omega

      
      have hConnLast : IsSimpleGraphConn lkVerts_last lkTris_last := by
        refine hConnOfHub lkVerts_last lkTris_last (Fin.castSucc a) ?_ ?_
        · rw [hVertsLastEq]; exact Finset.mem_insert_self _ _
        · intro y hy
          rw [hVertsLastEq] at hy
          rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact Relation.ReflTransGen.refl
          · rcases Finset.mem_insert.mp hy1 with rfl | hy_Ve
            · have hf_a : (insert a s₀).image Fin.castSucc ∈ lkTris_last :=
                (hMemTrisLast _).mpr ⟨s₀, hs₀_Ee, Or.inr rfl⟩
              have hf_b : (insert b s₀).image Fin.castSucc ∈ lkTris_last :=
                (hMemTrisLast _).mpr ⟨s₀, hs₀_Ee, Or.inl rfl⟩
              exact Relation.ReflTransGen.trans
                (Relation.ReflTransGen.single
                  ⟨(insert a s₀).image Fin.castSucc, hf_a,
                    Finset.mem_image_of_mem _ (Finset.mem_insert_self a s₀),
                    Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx₀_s₀)⟩)
                (Relation.ReflTransGen.single
                  ⟨(insert b s₀).image Fin.castSucc, hf_b,
                    Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx₀_s₀),
                    Finset.mem_image_of_mem _ (Finset.mem_insert_self b s₀)⟩)
            · rcases Finset.mem_image.mp hy_Ve with ⟨x, hx_Ve, rfl⟩
              rcases (Finset.mem_filter.mp hx_Ve).2 with ⟨s, hs_Ee, hxs⟩
              have hf_a : (insert a s).image Fin.castSucc ∈ lkTris_last :=
                (hMemTrisLast _).mpr ⟨s, hs_Ee, Or.inr rfl⟩
              exact Relation.ReflTransGen.single
                ⟨(insert a s).image Fin.castSucc, hf_a,
                  Finset.mem_image_of_mem _ (Finset.mem_insert_self a s),
                  Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hxs)⟩

      
      have hHandshake : ∀ L : List (Finset (Fin W.n)),
          (∀ s ∈ L, s ⊆ V_e ∧ s.card = 2) →
          (∑ x ∈ V_e, (L.filter (fun s => decide (x ∈ s))).length) = 2 * L.length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons s ss ih =>
          intro hL
          obtain ⟨hs_sub, hs2⟩ := hL s List.mem_cons_self
          have hrec := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
          have hStep : ∀ x ∈ V_e,
              ((s :: ss).filter (fun t => decide (x ∈ t))).length =
              (if x ∈ s then 1 else 0) + (ss.filter (fun t => decide (x ∈ t))).length := by
            intro x _
            rw [List.filter_cons]
            by_cases hxs : x ∈ s
            · simp [hxs]; omega
            · simp [hxs]
          rw [Finset.sum_congr rfl hStep, Finset.sum_add_distrib, hrec]
          have hBoole : (∑ x ∈ V_e, if x ∈ s then 1 else 0) = 2 := by
            rw [Finset.sum_boole]
            have hFiltS : V_e.filter (fun x => x ∈ s) = s := by
              ext x
              simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hs_sub h, h⟩⟩
            rw [hFiltS, Nat.cast_id, hs2]
          rw [hBoole, List.length_cons]
          ring

      have hSumEe : (∑ x ∈ V_e, (E_e.filter (fun s => decide (x ∈ s))).length) = 2 * E_e.length :=
        hHandshake E_e (fun s hs => ⟨(hEe_props s hs).2.1, (hEe_props s hs).1⟩)

      obtain ⟨hDeg1Card, hDeg12⟩ := (hEdgeLk σ hCard2 hSimp_σ).2.1 ⟨f₀, hf₀_bdry, hσ_f₀⟩
      change (V_e.filter (fun u => (E_e.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 at hDeg1Card
      change ∀ u ∈ V_e,
        (E_e.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (E_e.filter (fun s => decide (u ∈ s))).length = 2 at hDeg12

      let deg : Fin W.n → ℕ := fun u => (E_e.filter (fun s => decide (u ∈ s))).length
      have hSplitSum := Finset.sum_filter_add_sum_filter_not V_e (fun u => deg u = 1) deg
      have hSplitCard : (V_e.filter (fun u => deg u = 1)).card +
          (V_e.filter (fun u => ¬ (deg u = 1))).card = V_e.card :=
        Finset.card_filter_add_card_filter_not (fun u => deg u = 1)
      have hSum1 : (∑ x ∈ V_e.filter (fun u => deg u = 1), deg x) =
          (V_e.filter (fun u => deg u = 1)).card := by
        calc (∑ x ∈ V_e.filter (fun u => deg u = 1), deg x)
            = ∑ _x ∈ V_e.filter (fun u => deg u = 1), 1 :=
              Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = (V_e.filter (fun u => deg u = 1)).card := by simp
      have hSum2 : (∑ x ∈ V_e.filter (fun u => ¬ (deg u = 1)), deg x) =
          2 * (V_e.filter (fun u => ¬ (deg u = 1))).card := by
        calc (∑ x ∈ V_e.filter (fun u => ¬ (deg u = 1)), deg x)
            = ∑ _x ∈ V_e.filter (fun u => ¬ (deg u = 1)), 2 := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rcases Finset.mem_filter.mp hx with ⟨hx_Ve, hne1⟩
              rcases hDeg12 x hx_Ve with h1 | h2
              · exact absurd h1 hne1
              · exact h2
          _ = (V_e.filter (fun u => ¬ (deg u = 1))).card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
          _ = 2 * (V_e.filter (fun u => ¬ (deg u = 1))).card := Nat.mul_comm _ _
      change (∑ x ∈ V_e, deg x) = 2 * E_e.length at hSumEe
      change (V_e.filter (fun u => deg u = 1)).card = 2 at hDeg1Card
      have hVe_eq : V_e.card = E_e.length + 1 := by omega
      refine ⟨hConnLast, ?_⟩
      rw [hVertsLastCard, hEdgesLastCard, hTrisLastLen]
      omega

    · 
      obtain ⟨f₀, hf₀_bdry, hσ_f₀⟩ := hBdry
      have hσ_eq_f₀ : σ = f₀ := Finset.eq_of_subset_of_card_le hσ_f₀ (by linarith [hf₀_bdry.1])
      have hLσ_len : L_σ.length = 1 := by
        dsimp only [L_σ]
        rw [hσ_eq_f₀]
        exact hf₀_bdry.2
      obtain ⟨t₀, hLσ_eq⟩ : ∃ t₀, L_σ = [t₀] := by
        cases hL : L_σ with
        | nil => rw [hL] at hLσ_len; nomatch hLσ_len
        | cons t₀ rest =>
          cases rest with
          | nil => exact ⟨t₀, rfl⟩
          | cons _ _ => rw [hL] at hLσ_len; simp at hLσ_len
      have ht₀_Lσ : t₀ ∈ L_σ := by rw [hLσ_eq]; exact List.mem_singleton_self t₀
      rcases List.mem_filter.mp ht₀_Lσ with ⟨ht₀_mem, hσ_t₀_dec⟩
      have hσ_t₀ : σ ⊆ tetFinset t₀ := of_decide_eq_true hσ_t₀_dec
      have ht₀_card4 : (tetFinset t₀).card = 4 := hCard4 t₀ ht₀_mem
      have hsdiff_card1 : (tetFinset t₀ \ σ).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hσ_t₀
        omega
      obtain ⟨d₀, hd₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card1
      have hd₀_mem_sd : d₀ ∈ tetFinset t₀ \ σ := by rw [hd₀_eq]; exact Finset.mem_singleton_self d₀
      rcases Finset.mem_sdiff.mp hd₀_mem_sd with ⟨hd₀_t₀, hd₀_nσ⟩

      have hTrisCone : lkTris_last = σL.map (fun c => (tetFinset t₀ \ {c}).image Fin.castSucc) := by
        rw [hTrisLastEq, hLσ_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hTrisConeLen : lkTris_last.length = 3 := by
        rw [hTrisCone, List.length_map, hσL_len, hCard3]

      have hVertsConeEq : lkVerts_last = (tetFinset t₀).image Fin.castSucc := by
        ext y
        simp only [lkVerts_last, hTrisCone, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨c, _, rfl⟩, hy_img⟩
          rcases Finset.mem_image.mp hy_img with ⟨x, hxs, rfl⟩
          exact ⟨x, (Finset.mem_sdiff.mp hxs).1, rfl⟩
        · rintro ⟨x, hxt₀, rfl⟩
          have hnot_sub : ¬ (σ ⊆ ({x} : Finset (Fin W.n))) := by
            intro hbad
            have hle := Finset.card_le_card hbad
            rw [Finset.card_singleton] at hle
            omega
          obtain ⟨c, hc_σ, hc_nx⟩ := Finset.not_subset.mp hnot_sub
          rw [Finset.mem_singleton] at hc_nx
          exact ⟨(tetFinset t₀ \ {c}).image Fin.castSucc,
            ⟨c, (hσL_mem c).mpr hc_σ, rfl⟩,
            Finset.mem_image_of_mem _
              (Finset.mem_sdiff.mpr ⟨hxt₀, Finset.mem_singleton.not.mpr (Ne.symm hc_nx)⟩)⟩
      have hVertsConeCard : lkVerts_last.card = 4 := by
        rw [hVertsConeEq, Finset.card_image_of_injective _ (Fin.castSucc_injective W.n), ht₀_card4]

      have hEdgesConeEq : lkEdgesSet_last = ((tetFinset t₀).image Fin.castSucc).powersetCard 2 := by
        ext s'
        simp only [lkEdgesSet_last, hTrisCone, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hs'2, _, ⟨c, _, rfl⟩, hsub⟩
          exact ⟨hsub.trans (Finset.image_subset_image Finset.sdiff_subset), hs'2⟩
        · rintro ⟨hsub, hs'2⟩
          let s : Finset (Fin W.n) := (tetFinset t₀).filter (fun x => Fin.castSucc x ∈ s')
          have hs_img : s.image Fin.castSucc = s' := by
            ext y
            simp only [Finset.mem_image, s, Finset.mem_filter]
            constructor
            · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
            · intro hy
              rcases Finset.mem_image.mp (hsub hy) with ⟨x, hxt₀, rfl⟩
              exact ⟨x, ⟨hxt₀, hy⟩, rfl⟩
          have hs2 : s.card = 2 := by
            rw [← Finset.card_image_of_injective s (Fin.castSucc_injective W.n), hs_img]
            exact hs'2
          have hnot_sub : ¬ (σ ⊆ s) := by
            intro hbad
            have hle := Finset.card_le_card hbad
            omega
          obtain ⟨c, hc_σ, hc_ns⟩ := Finset.not_subset.mp hnot_sub
          have hs_sub_c : s ⊆ tetFinset t₀ \ {c} := by
            intro x hxs
            refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hxs).1, ?_⟩
            rw [Finset.mem_singleton]
            intro hxc; exact hc_ns (hxc ▸ hxs)
          refine ⟨hs'2, (tetFinset t₀ \ {c}).image Fin.castSucc,
            ⟨c, (hσL_mem c).mpr hc_σ, rfl⟩, ?_⟩
          rw [← hs_img]
          exact Finset.image_subset_image hs_sub_c
      have hEdgesConeCard : lkEdgesSet_last.card = 6 := by
        rw [hEdgesConeEq, Finset.card_powersetCard,
          Finset.card_image_of_injective _ (Fin.castSucc_injective W.n), ht₀_card4]
        decide

      have hConnCone : IsSimpleGraphConn lkVerts_last lkTris_last := by
        refine hConnOfHub lkVerts_last lkTris_last (Fin.castSucc d₀) ?_ ?_
        · rw [hVertsConeEq]; exact Finset.mem_image_of_mem _ hd₀_t₀
        · intro y hy
          rw [hVertsConeEq] at hy
          rcases Finset.mem_image.mp hy with ⟨x, hxt₀, rfl⟩
          have hnot_sub : ¬ (σ ⊆ ({x} : Finset (Fin W.n))) := by
            intro hbad
            have hle := Finset.card_le_card hbad
            rw [Finset.card_singleton] at hle
            omega
          obtain ⟨c, hc_σ, hc_nx⟩ := Finset.not_subset.mp hnot_sub
          rw [Finset.mem_singleton] at hc_nx
          have hcd₀ : c ≠ d₀ := fun h => hd₀_nσ (h ▸ hc_σ)
          have hf_mem : (tetFinset t₀ \ {c}).image Fin.castSucc ∈ lkTris_last := by
            rw [hTrisCone]
            exact List.mem_map.mpr ⟨c, (hσL_mem c).mpr hc_σ, rfl⟩
          exact Relation.ReflTransGen.single
            ⟨(tetFinset t₀ \ {c}).image Fin.castSucc, hf_mem,
              Finset.mem_image_of_mem _
                (Finset.mem_sdiff.mpr ⟨hd₀_t₀, Finset.mem_singleton.not.mpr (Ne.symm hcd₀)⟩),
              Finset.mem_image_of_mem _
                (Finset.mem_sdiff.mpr ⟨hxt₀, Finset.mem_singleton.not.mpr (Ne.symm hc_nx)⟩)⟩

      refine ⟨hConnCone, ?_⟩
      rw [hVertsConeCard, hEdgesConeCard, hTrisConeLen]
      norm_num

  
  
  
  have hCastLink : ∀ u : Fin W.n,
      let lkTris' := ((zhRimSubdivMan W σ).tets.filter
        (fun t => decide (Fin.castSucc u ∈ tetFinset t))).map
        (fun t => tetFinset t \ {Fin.castSucc u})
      let lkEdgesSet' := (Finset.univ : Finset (Finset (Fin (zhRimSubdivMan W σ).n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris', s ⊆ f)
      let lkVerts' := Finset.univ.filter (fun x => ∃ f ∈ lkTris', x ∈ f)
      let lkTris_u := (W.tets.filter (fun t => decide (u ∈ tetFinset t))).map
        (fun t => tetFinset t \ {u})
      let lkEdgesSet_u := (Finset.univ : Finset (Finset (Fin W.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris_u, s ⊆ f)
      let lkVerts_u := Finset.univ.filter (fun x => ∃ f ∈ lkTris_u, x ∈ f)
      IsSimpleGraphConn lkVerts' lkTris' ∧
      (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) =
        (lkVerts_u.card : ℤ) - (lkEdgesSet_u.card : ℤ) + (lkTris_u.length : ℤ) := by
    intro u lkTris' lkEdgesSet' lkVerts' lkTris_u lkEdgesSet_u lkVerts_u
    let τ : Finset (Fin W.n) := σ \ {u}
    let τL : List (Fin W.n) := σL.filter (fun c => decide (c ≠ u))
    have hτL_nodup : τL.Nodup := hσL_nodup.filter _
    have hτL_mem : ∀ c : Fin W.n, c ∈ τL ↔ c ∈ τ := by
      intro c
      simp only [τL, τ, List.mem_filter, hσL_mem, decide_eq_true_eq, Finset.mem_sdiff,
        Finset.mem_singleton]
    have hτL_len : τL.length = τ.card := by
      dsimp only [τL]
      rw [hCountσL]
      congr 1
      ext c
      simp only [Finset.mem_filter, decide_eq_true_eq, τ, Finset.mem_sdiff, Finset.mem_singleton]

    have hlkTris_u_props : lkTris_u.Nodup ∧ ∀ f ∈ lkTris_u, f.card = 3 ∧ u ∉ f := by
      refine ⟨?_, ?_⟩
      · refine List.Nodup.map_on ?_ (hTetsNodup.filter _)
        intro t₁ ht₁ t₂ ht₂ hEq
        have hu1 : u ∈ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hu2 : u ∈ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        refine hTetInj t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 ?_
        have hIns : ∀ (s : Finset (Fin W.n)), u ∈ s → insert u (s \ {u}) = s := by
          intro s hus
          ext x
          by_cases hxu : x = u <;> simp [hxu, hus]
        rw [← hIns _ hu1, ← hIns _ hu2, hEq]
      · intro f hf
        rcases List.mem_map.mp hf with ⟨t, htL, rfl⟩
        rcases List.mem_filter.mp htL with ⟨ht_mem, hut_dec⟩
        have hut : u ∈ tetFinset t := of_decide_eq_true hut_dec
        have hfc : (tetFinset t \ {u}).card = 3 := by
          have hadd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hut)
          have hc4 := hCard4 t ht_mem
          simp only [Finset.card_singleton] at hadd
          omega
        exact ⟨hfc, fun hu_in => (Finset.mem_sdiff.mp hu_in).2 (Finset.mem_singleton_self u)⟩

    
    have hTrisCastEq : lkTris' = lkTris_u.flatMap (fun f =>
        if τ ⊆ f then τL.map (fun c => f.image (rimSubst W.n c))
        else [f.image Fin.castSucc]) := by
      change (((W.tets.flatMap emit).filter
        (fun t => decide (Fin.castSucc u ∈ tetFinset t))).map
        (fun t => tetFinset t \ {Fin.castSucc u})) = _
      dsimp only [lkTris_u]
      have hGen : ∀ ts : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
          (((ts.flatMap emit).filter
            (fun t => decide (Fin.castSucc u ∈ tetFinset t))).map
            (fun t => tetFinset t \ {Fin.castSucc u})) =
          ((ts.filter (fun t => decide (u ∈ tetFinset t))).map
            (fun t => tetFinset t \ {u})).flatMap (fun f =>
              if τ ⊆ f then τL.map (fun c => f.image (rimSubst W.n c))
              else [f.image Fin.castSucc]) := by
        intro ts
        induction ts with
        | nil => rfl
        | cons t ts ih =>
          rw [List.flatMap_cons, List.filter_append, List.map_append, ih, List.filter_cons]
          by_cases hut : u ∈ tetFinset t
          · simp only [decide_eq_true hut, ↓reduceIte, List.map_cons, List.flatMap_cons]
            congr 1
            have hSubIff : σ ⊆ tetFinset t ↔ τ ⊆ tetFinset t \ {u} := by
              constructor
              · intro hσt x hxτ
                rcases Finset.mem_sdiff.mp hxτ with ⟨hxσ, hxu⟩
                exact Finset.mem_sdiff.mpr ⟨hσt hxσ, hxu⟩
              · intro hτt x hxσ
                by_cases hxu : x = u
                · exact hxu ▸ hut
                · exact (Finset.mem_sdiff.mp
                    (hτt (Finset.mem_sdiff.mpr ⟨hxσ, Finset.mem_singleton.not.mpr hxu⟩))).1
            dsimp only [emit]
            by_cases hσt : σ ⊆ tetFinset t
            · have hτt : τ ⊆ tetFinset t \ {u} := hSubIff.mp hσt
              simp only [hσt, hτt, ↓reduceIte, List.filter_map, List.map_map]
              have hFiltEq : σL.filter
                  ((fun t' => decide (Fin.castSucc u ∈ tetFinset t')) ∘
                    fun c => rimMapTet (rimSubst W.n c) t) = τL := by
                dsimp only [τL]
                refine List.filter_congr fun c _ => ?_
                simp only [Function.comp_apply, hTetMap, hCastMemSubst, hut,
                  true_and, ne_comm]
              rw [hFiltEq]
              refine List.map_congr_left fun c hcτL => ?_
              have hcu : c ≠ u := by
                have hcτ := (hτL_mem c).mp hcτL
                exact Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hcτ).2
              simp only [Function.comp_apply, hTetMap, hSubstSdiffCast _ c u hcu]
            · have hnτt : ¬ (τ ⊆ tetFinset t \ {u}) := fun h => hσt (hSubIff.mpr h)
              simp only [hσt, hnτt, ↓reduceIte, List.filter_cons, List.filter_nil]
              have htrue : decide (Fin.castSucc u ∈ tetFinset (rimMapTet Fin.castSucc t)) = true := by
                rw [decide_eq_true_eq, hTetMap]
                exact Finset.mem_image_of_mem _ hut
              rw [htrue]
              simp only [↓reduceIte, List.map_cons, List.map_nil, hTetMap]
              congr 1
              ext y
              refine Fin.lastCases ?_ ?_ y
              · simp [Fin.castSucc_ne_last]
              · intro x
                simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image,
                  Fin.castSucc_inj]
                constructor
                · rintro ⟨⟨z, hz, rfl⟩, hzu⟩
                  exact ⟨z, ⟨hz, hzu⟩, rfl⟩
                · rintro ⟨z, ⟨hz, hzu⟩, rfl⟩
                  exact ⟨⟨z, hz, rfl⟩, hzu⟩
          · rw [decide_eq_false hut]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hNil : (((emit t).filter
                (fun t => decide (Fin.castSucc u ∈ tetFinset t))).map
                (fun t => tetFinset t \ {Fin.castSucc u})) = [] := by
              rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
              intro t' ht'
              dsimp only [emit] at ht'
              by_cases hσt : σ ⊆ tetFinset t
              · simp only [hσt, ↓reduceIte, List.mem_map] at ht'
                rcases ht' with ⟨c, _, rfl⟩
                rw [decide_eq_true_eq, hTetMap, hCastMemSubst]
                exact fun h => hut h.1
              · simp only [hσt, ↓reduceIte, List.mem_singleton] at ht'
                subst ht'
                rw [decide_eq_true_eq, hTetMap, Finset.mem_image]
                rintro ⟨x, hxt, hxu⟩
                exact hut ((Fin.castSucc_injective W.n hxu) ▸ hxt)
            rw [hNil, List.nil_append]
      exact hGen W.tets

    by_cases hExτ : ∃ f ∈ lkTris_u, τ ⊆ f
    · have hτ_card123 : τ.card = 1 ∨ τ.card = 2 ∨ τ.card = 3 := by
        by_cases hu_σ : u ∈ σ
        · have hadd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_σ)
          simp only [Finset.card_singleton] at hadd
          change τ.card + 1 = σ.card at hadd
          rcases hCard with h2 | h3 <;> omega
        · have hτ_eq : τ = σ := by
            ext x
            simp only [τ, Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, fun hxu => hu_σ (hxu ▸ h)⟩⟩
          rw [hτ_eq]
          rcases hCard with h2 | h3
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)

      rcases hτ_card123 with hτ1 | hτ2 | hτ3
      · 
        obtain ⟨d, hτ_eq_d⟩ := Finset.card_eq_one.mp hτ1
        have hτL_eq : τL = [d] := by
          have hlen1 : τL.length = 1 := by rw [hτL_len, hτ1]
          cases hL : τL with
          | nil => rw [hL] at hlen1; nomatch hlen1
          | cons c rest =>
            cases rest with
            | nil =>
              have hcτ : c ∈ τ := (hτL_mem c).mp (by rw [hL]; exact List.mem_singleton_self c)
              rw [hτ_eq_d, Finset.mem_singleton] at hcτ
              rw [hcτ]
            | cons _ _ => rw [hL] at hlen1; simp at hlen1
        refine hInjTransport u (rimSubst W.n d) lkTris' (hRimSubstInj d) ?_
        rw [hTrisCastEq, hτL_eq]
        have hMapEq : ∀ L : List (Finset (Fin W.n)),
            L.flatMap (fun f => if τ ⊆ f then [f.image (rimSubst W.n d)] else [f.image Fin.castSucc]) =
            L.map (Finset.image (rimSubst W.n d)) := by
          intro L
          induction L with
          | nil => rfl
          | cons f fs ih =>
            rw [List.flatMap_cons, List.map_cons, ih]
            split_ifs with hτf
            · rfl
            · simp only [List.singleton_append, List.cons.injEq, and_true]
              refine Finset.image_congr fun x hxf => ?_
              have hxd : x ≠ d := by
                intro hEq; subst hEq
                exact hτf (hτ_eq_d ▸ Finset.singleton_subset_iff.mpr hxf)
              simp [rimSubst, hxd]
        simpa only [List.map_singleton] using hMapEq lkTris_u

      · 
        obtain ⟨p, q, hpq_ne, hτ_eq_pq⟩ := Finset.card_eq_two.mp hτ2
        have hp_τ : p ∈ τ := by simp [hτ_eq_pq]
        have hq_τ : q ∈ τ := by simp [hτ_eq_pq]
        obtain ⟨f₁, hf₁_mem, hτ_f₁⟩ := hExτ
        let L_τ := lkTris_u.filter (fun f => decide (τ ⊆ f))
        have hf₁_Lτ : f₁ ∈ L_τ := List.mem_filter.mpr ⟨hf₁_mem, decide_eq_true hτ_f₁⟩
        have hLτ_nodup : L_τ.Nodup := hlkTris_u_props.1.filter _

        let Y : Finset (Fin W.n) := Finset.univ.filter (fun y => y ∉ τ ∧ ∃ f ∈ L_τ, y ∈ f)
        have hY_bij : Y.image (fun y => insert y τ) = L_τ.toFinset := by
          ext f
          simp only [Finset.mem_image, Y, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_toFinset]
          constructor
          · rintro ⟨y, ⟨hy_nτ, g, hg_Lτ, hyg⟩, rfl⟩
            have hτg : τ ⊆ g := of_decide_eq_true (List.mem_filter.mp hg_Lτ).2
            have hg3 : g.card = 3 := (hlkTris_u_props.2 g (List.mem_filter.mp hg_Lτ).1).1
            have hsub : insert y τ ⊆ g := Finset.insert_subset_iff.mpr ⟨hyg, hτg⟩
            have hcard_ins : (insert y τ).card = 3 := by
              rw [Finset.card_insert_of_notMem hy_nτ, hτ2]
            have hEq : insert y τ = g := Finset.eq_of_subset_of_card_le hsub (by omega)
            exact hEq ▸ hg_Lτ
          · intro hf_Lτ
            have hτf : τ ⊆ f := of_decide_eq_true (List.mem_filter.mp hf_Lτ).2
            have hf3 : f.card = 3 := (hlkTris_u_props.2 f (List.mem_filter.mp hf_Lτ).1).1
            have hsd1 : (f \ τ).card = 1 := by
              have hadd := Finset.card_sdiff_add_card_eq_card hτf
              omega
            obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsd1
            have hy_mem : y ∈ f \ τ := by rw [hy_eq]; exact Finset.mem_singleton_self y
            rcases Finset.mem_sdiff.mp hy_mem with ⟨hyf, hy_nτ⟩
            refine ⟨y, ⟨hy_nτ, f, hf_Lτ, hyf⟩, ?_⟩
            have hsub : insert y τ ⊆ f := Finset.insert_subset_iff.mpr ⟨hyf, hτf⟩
            have hcard_ins : (insert y τ).card = 3 := by
              rw [Finset.card_insert_of_notMem hy_nτ, hτ2]
            exact Finset.eq_of_subset_of_card_le hsub (by omega)

        have hY_card : Y.card = L_τ.length := by
          have hInjY : Set.InjOn (fun y : Fin W.n => insert y τ) (Y : Set (Fin W.n)) := by
            intro y₁ hy₁ y₂ _hy₂ hEq
            dsimp only at hEq
            have hy₁_nτ : y₁ ∉ τ := (Finset.mem_filter.mp hy₁).2.1
            have hy₁_in : y₁ ∈ insert y₂ τ := by
              rw [← hEq]
              exact Finset.mem_insert_self y₁ τ
            rcases Finset.mem_insert.mp hy₁_in with rfl | hbad
            · rfl
            · exact absurd hbad hy₁_nτ
          rw [← Finset.card_image_of_injOn hInjY, hY_bij, List.toFinset_card_of_nodup hLτ_nodup]

        have hTrisLen2 : lkTris'.length = lkTris_u.length + L_τ.length := by
          rw [hTrisCastEq]
          dsimp only [L_τ]
          have hGenLen : ∀ L : List (Finset (Fin W.n)),
              (L.flatMap (fun f => if τ ⊆ f then τL.map (fun c => f.image (rimSubst W.n c))
                else [f.image Fin.castSucc])).length =
              L.length + (L.filter (fun f => decide (τ ⊆ f))).length := by
            intro L
            induction L with
            | nil => rfl
            | cons f fs ih =>
              rw [List.flatMap_cons, List.length_append, ih, List.filter_cons, List.length_cons]
              by_cases hτf : τ ⊆ f
              · rw [decide_eq_true hτf]
                simp only [hτf, ↓reduceIte, List.length_map, hτL_len, hτ2,
                  List.length_cons]
                omega
              · rw [decide_eq_false hτf]
                simp only [hτf, Bool.false_eq_true, ↓reduceIte,
                  List.length_singleton]
                omega
          exact hGenLen lkTris_u

        have hMemTris2 : ∀ f' : Finset (Fin (W.n + 1)),
            f' ∈ lkTris' ↔
              (∃ f ∈ lkTris_u, ¬ (τ ⊆ f) ∧ f' = f.image Fin.castSucc) ∨
              (∃ f ∈ lkTris_u, τ ⊆ f ∧ ∃ c ∈ τ, f' = f.image (rimSubst W.n c)) := by
          intro f'
          rw [hTrisCastEq, List.mem_flatMap]
          constructor
          · rintro ⟨f, hf, hmem⟩
            by_cases hτf : τ ⊆ f
            · simp only [hτf, ↓reduceIte, List.mem_map] at hmem
              rcases hmem with ⟨c, hcL, rfl⟩
              exact Or.inr ⟨f, hf, hτf, c, (hτL_mem c).mp hcL, rfl⟩
            · simp only [hτf, ↓reduceIte, List.mem_singleton] at hmem
              exact Or.inl ⟨f, hf, hτf, hmem⟩
          · rintro (⟨f, hf, hnτf, rfl⟩ | ⟨f, hf, hτf, c, hcτ, rfl⟩)
            · exact ⟨f, hf, by simp [hnτf]⟩
            · refine ⟨f, hf, ?_⟩
              simp only [hτf, ↓reduceIte, List.mem_map]
              exact ⟨c, (hτL_mem c).mpr hcτ, rfl⟩

        have hPickOther : ∀ x : Fin W.n, ∃ c ∈ τ, c ≠ x := by
          intro x
          by_cases hxp : x = p
          · exact ⟨q, hq_τ, hxp ▸ Ne.symm hpq_ne⟩
          · exact ⟨p, hp_τ, Ne.symm hxp⟩

        have hVertsEq2 : lkVerts' = insert (Fin.last W.n) (lkVerts_u.image Fin.castSucc) := by
          ext y
          simp only [lkVerts', lkVerts_u, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨f', hf', hy_f'⟩
            rcases (hMemTris2 f').mp hf' with ⟨f, hf, _, rfl⟩ | ⟨f, hf, _, c, _, rfl⟩
            · rcases Finset.mem_image.mp hy_f' with ⟨x, hxf, rfl⟩
              exact Or.inr ⟨x, ⟨f, hf, hxf⟩, rfl⟩
            · rcases Finset.mem_image.mp hy_f' with ⟨x, hxf, rfl⟩
              dsimp only [rimSubst]
              split_ifs with hxc
              · exact Or.inl rfl
              · exact Or.inr ⟨x, ⟨f, hf, hxf⟩, rfl⟩
          · rintro (rfl | ⟨x, ⟨f, hf, hxf⟩, rfl⟩)
            · refine ⟨f₁.image (rimSubst W.n p),
                (hMemTris2 _).mpr (Or.inr ⟨f₁, hf₁_mem, hτ_f₁, p, hp_τ, rfl⟩), ?_⟩
              rw [hLastMemSubst]
              exact hτ_f₁ hp_τ
            · by_cases hτf : τ ⊆ f
              · obtain ⟨c, hcτ, hcx⟩ := hPickOther x
                refine ⟨f.image (rimSubst W.n c),
                  (hMemTris2 _).mpr (Or.inr ⟨f, hf, hτf, c, hcτ, rfl⟩), ?_⟩
                rw [hCastMemSubst]
                exact ⟨hxf, Ne.symm hcx⟩
              · exact ⟨f.image Fin.castSucc,
                  (hMemTris2 _).mpr (Or.inl ⟨f, hf, hτf, rfl⟩),
                  Finset.mem_image_of_mem _ hxf⟩

        have hVertsCard2 : lkVerts'.card = lkVerts_u.card + 1 := by
          have hlast_notin : Fin.last W.n ∉ lkVerts_u.image Fin.castSucc := by
            rw [Finset.mem_image]; rintro ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
          rw [hVertsEq2, Finset.card_insert_of_notMem hlast_notin,
            Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)]

        have hτ_in_Edges : τ ∈ lkEdgesSet_u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ2, f₁, hf₁_mem, hτ_f₁⟩
        have hEdgesPos : 1 ≤ lkEdgesSet_u.card := Finset.card_pos.mpr ⟨τ, hτ_in_Edges⟩

        let E_keep := (lkEdgesSet_u.erase τ).image (Finset.image Fin.castSucc)
        let E_spokes := (τ ∪ Y).image
          (fun z => ({Fin.castSucc z, Fin.last W.n} : Finset (Fin (W.n + 1))))

        have hEdgesEq2 : lkEdgesSet' = E_keep ∪ E_spokes := by
          ext e'
          simp only [lkEdgesSet', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨he'2, f', hf', hsub⟩
            by_cases hlast : Fin.last W.n ∈ e'
            · right
              have hsd1 : (e' \ {Fin.last W.n}).card = 1 := by
                have hadd := Finset.card_sdiff_add_card_eq_card
                  (Finset.singleton_subset_iff.mpr hlast)
                simp only [Finset.card_singleton] at hadd
                omega
              obtain ⟨z', hz'_eq⟩ := Finset.card_eq_one.mp hsd1
              have hz'_mem : z' ∈ e' \ {Fin.last W.n} := by
                rw [hz'_eq]; exact Finset.mem_singleton_self z'
              rcases Finset.mem_sdiff.mp hz'_mem with ⟨hz'_e', hz'_nlast⟩
              rw [Finset.mem_singleton] at hz'_nlast
              have hz'_cases : z' = Fin.last W.n ∨ ∃ z : Fin W.n, z' = Fin.castSucc z :=
                Fin.lastCases (Or.inl rfl) (fun z => Or.inr ⟨z, rfl⟩) z'
              rcases hz'_cases with hbad | ⟨z, rfl⟩
              · exact absurd hbad hz'_nlast
              · have he'_pair : e' = {Fin.castSucc z, Fin.last W.n} := by
                  ext w
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · intro hwe'
                    by_cases hwl : w = Fin.last W.n
                    · exact Or.inr hwl
                    · have hwsd : w ∈ e' \ {Fin.last W.n} :=
                        Finset.mem_sdiff.mpr ⟨hwe', Finset.mem_singleton.not.mpr hwl⟩
                      rw [hz'_eq, Finset.mem_singleton] at hwsd
                      exact Or.inl hwsd
                  · rintro (rfl | rfl)
                    · exact hz'_e'
                    · exact hlast
                rcases (hMemTris2 f').mp hf' with ⟨f, _, _, rfl⟩ | ⟨f, hf, hτf, c, _, rfl⟩
                · rcases Finset.mem_image.mp (hsub hlast) with ⟨x, _, hx⟩
                  exact absurd hx (Fin.castSucc_ne_last x)
                · have hzf : z ∈ f := ((hCastMemSubst f c z).mp (hsub hz'_e')).1
                  have hz_τY : z ∈ τ ∪ Y := by
                    by_cases hzτ : z ∈ τ
                    · exact Finset.mem_union_left _ hzτ
                    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzτ, ?_⟩)
                      exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hτf⟩, hzf⟩
                  exact he'_pair ▸ Finset.mem_image_of_mem _ hz_τY
            · left
              let e : Finset (Fin W.n) := Finset.univ.filter (fun x => Fin.castSucc x ∈ e')
              have he_img : e.image Fin.castSucc = e' := by
                ext w
                refine Fin.lastCases ?_ ?_ w
                · simp [hlast, Fin.castSucc_ne_last]
                · intro x
                  simp only [Finset.mem_image, Fin.castSucc_inj, e, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
              have he2 : e.card = 2 := by
                rw [← Finset.card_image_of_injective e (Fin.castSucc_injective W.n), he_img]
                exact he'2
              rcases (hMemTris2 f').mp hf' with ⟨f, hf, hnτf, rfl⟩ | ⟨f, hf, _, c, hcτ, rfl⟩
              · have he_f : e ⊆ f := by
                  intro x hxe
                  have hx' : Fin.castSucc x ∈ f.image Fin.castSucc :=
                    hsub ((Finset.mem_filter.mp hxe).2)
                  rcases Finset.mem_image.mp hx' with ⟨y, hyf, hyx⟩
                  exact (Fin.castSucc_injective W.n hyx) ▸ hyf
                have he_ne_τ : e ≠ τ := fun hEq => hnτf (hEq ▸ he_f)
                rw [← he_img]
                exact Finset.mem_image_of_mem _
                  (Finset.mem_erase.mpr ⟨he_ne_τ, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, f, hf, he_f⟩⟩)
              · have he_f_and_nc : (∀ x ∈ e, x ∈ f ∧ x ≠ c) := by
                  intro x hxe
                  exact (hCastMemSubst f c x).mp (hsub (Finset.mem_filter.mp hxe).2)
                have he_f : e ⊆ f := fun x hx => (he_f_and_nc x hx).1
                have he_ne_τ : e ≠ τ := fun hEq => (he_f_and_nc c (hEq.symm ▸ hcτ)).2 rfl
                rw [← he_img]
                exact Finset.mem_image_of_mem _
                  (Finset.mem_erase.mpr ⟨he_ne_τ, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, f, hf, he_f⟩⟩)
          · rintro (he_keep | he_spoke)
            · rcases Finset.mem_image.mp he_keep with ⟨e, he_er, rfl⟩
              rcases Finset.mem_erase.mp he_er with ⟨he_ne_τ, he_mem⟩
              rcases (Finset.mem_filter.mp he_mem).2 with ⟨he2, f, hf, hef⟩
              have he'_card : (e.image Fin.castSucc).card = 2 := by
                rw [Finset.card_image_of_injective e (Fin.castSucc_injective W.n), he2]
              by_cases hτf : τ ⊆ f
              · have hnot_τe : ¬ (τ ⊆ e) := fun hbad =>
                  he_ne_τ (Finset.eq_of_subset_of_card_le hbad (by omega)).symm
                obtain ⟨c, hcτ, hc_ne⟩ := Finset.not_subset.mp hnot_τe
                refine ⟨he'_card, f.image (rimSubst W.n c),
                  (hMemTris2 _).mpr (Or.inr ⟨f, hf, hτf, c, hcτ, rfl⟩), ?_⟩
                intro y hy
                rcases Finset.mem_image.mp hy with ⟨x, hxe, rfl⟩
                rw [hCastMemSubst]
                exact ⟨hef hxe, fun hxc => hc_ne (hxc ▸ hxe)⟩
              · exact ⟨he'_card, f.image Fin.castSucc,
                  (hMemTris2 _).mpr (Or.inl ⟨f, hf, hτf, rfl⟩),
                  Finset.image_subset_image hef⟩
            · rcases Finset.mem_image.mp he_spoke with ⟨z, hz_τY, rfl⟩
              have hpair2 : ({Fin.castSucc z, Fin.last W.n} : Finset (Fin (W.n + 1))).card = 2 :=
                Finset.card_pair (Fin.castSucc_ne_last z)
              rcases Finset.mem_union.mp hz_τY with hzτ | hzY
              · obtain ⟨c, hcτ, hcz⟩ := hPickOther z
                refine ⟨hpair2, f₁.image (rimSubst W.n c),
                  (hMemTris2 _).mpr (Or.inr ⟨f₁, hf₁_mem, hτ_f₁, c, hcτ, rfl⟩), ?_⟩
                refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
                · rw [hCastMemSubst]; exact ⟨hτ_f₁ hzτ, Ne.symm hcz⟩
                · rw [hLastMemSubst]; exact hτ_f₁ hcτ
              · rcases (Finset.mem_filter.mp hzY).2 with ⟨hz_nτ, f, hf_Lτ, hzf⟩
                rcases List.mem_filter.mp hf_Lτ with ⟨hf, hτf_dec⟩
                have hτf : τ ⊆ f := of_decide_eq_true hτf_dec
                refine ⟨hpair2, f.image (rimSubst W.n p),
                  (hMemTris2 _).mpr (Or.inr ⟨f, hf, hτf, p, hp_τ, rfl⟩), ?_⟩
                refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
                · rw [hCastMemSubst]; exact ⟨hzf, fun hzp => hz_nτ (hzp ▸ hp_τ)⟩
                · rw [hLastMemSubst]; exact hτf hp_τ

        have hDisj2 : Disjoint E_keep E_spokes := by
          rw [Finset.disjoint_left]
          intro e' he_keep he_spoke
          rcases Finset.mem_image.mp he_keep with ⟨e, _, rfl⟩
          rcases Finset.mem_image.mp he_spoke with ⟨z, _, hEq⟩
          have hlast_in : Fin.last W.n ∈ e.image Fin.castSucc :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx

        have hSpokeInj : Function.Injective
            (fun z : Fin W.n => ({Fin.castSucc z, Fin.last W.n} : Finset (Fin (W.n + 1)))) := by
          intro z₁ z₂ hEq
          have hEq' : ({Fin.last W.n, Fin.castSucc z₁} : Finset _) =
              {Fin.last W.n, Fin.castSucc z₂} := by
            simpa only [Finset.pair_comm] using hEq
          exact Fin.castSucc_injective W.n (hPairInj (Fin.last W.n) hEq')

        have hDisjτY : Disjoint τ Y := by
          rw [Finset.disjoint_left]
          intro z hzτ hzY
          exact (Finset.mem_filter.mp hzY).2.1 hzτ

        have hEdgesCard2 : lkEdgesSet'.card = lkEdgesSet_u.card + 1 + L_τ.length := by
          rw [hEdgesEq2, Finset.card_union_of_disjoint hDisj2]
          have hc_keep : E_keep.card = lkEdgesSet_u.card - 1 := by
            dsimp only [E_keep]
            rw [Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective W.n)),
              Finset.card_erase_of_mem hτ_in_Edges]
          have hc_spokes : E_spokes.card = 2 + L_τ.length := by
            dsimp only [E_spokes]
            rw [Finset.card_image_of_injective _ hSpokeInj,
              Finset.card_union_of_disjoint hDisjτY, hτ2, hY_card]
          rw [hc_keep, hc_spokes]
          omega

        
        obtain ⟨_, hWalk_u⟩ := (hVertLk u).1
        have hLastToF : ∀ {f : Finset (Fin W.n)}, f ∈ lkTris_u → τ ⊆ f → ∀ x ∈ f,
            Relation.ReflTransGen (fun a b => ∃ c ∈ lkTris', a ∈ c ∧ b ∈ c)
              (Fin.last W.n) (Fin.castSucc x) := by
          intro f hf hτf x hxf
          obtain ⟨c, hcτ, hcx⟩ := hPickOther x
          refine Relation.ReflTransGen.single ⟨f.image (rimSubst W.n c),
            (hMemTris2 _).mpr (Or.inr ⟨f, hf, hτf, c, hcτ, rfl⟩), ?_, ?_⟩
          · rw [hLastMemSubst]; exact hτf hcτ
          · rw [hCastMemSubst]; exact ⟨hxf, Ne.symm hcx⟩

        have hLiftWalk2 : ∀ {a b : Fin W.n},
            Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris_u, x ∈ c ∧ y ∈ c) a b →
            Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris', x ∈ c ∧ y ∈ c)
              (Fin.castSucc a) (Fin.castSucc b) := by
          intro a b hRel
          induction hRel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨f, hf, hxf, hyf⟩
            refine Relation.ReflTransGen.trans ih ?_
            by_cases hτf : τ ⊆ f
            · exact Relation.ReflTransGen.trans
                (hStepSymm lkTris' (hLastToF hf hτf _ hxf))
                (hLastToF hf hτf _ hyf)
            · exact Relation.ReflTransGen.single
                ⟨f.image Fin.castSucc, (hMemTris2 _).mpr (Or.inl ⟨f, hf, hτf, rfl⟩),
                  Finset.mem_image_of_mem _ hxf, Finset.mem_image_of_mem _ hyf⟩

        have hp_u : p ∈ lkVerts_u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, f₁, hf₁_mem, hτ_f₁ hp_τ⟩
        have hConn2 : IsSimpleGraphConn lkVerts' lkTris' := by
          refine hConnOfHub lkVerts' lkTris' (Fin.last W.n) ?_ ?_
          · rw [hVertsEq2]; exact Finset.mem_insert_self _ _
          · intro y hy
            rw [hVertsEq2] at hy
            rcases Finset.mem_insert.mp hy with rfl | hy_img
            · exact Relation.ReflTransGen.refl
            · rcases Finset.mem_image.mp hy_img with ⟨x, hx_u, rfl⟩
              exact Relation.ReflTransGen.trans
                (hLastToF hf₁_mem hτ_f₁ p (hτ_f₁ hp_τ))
                (hLiftWalk2 (hWalk_u p hp_u x hx_u))

        refine ⟨hConn2, ?_⟩
        rw [hVertsCard2, hEdgesCard2, hTrisLen2]
        omega

      · 
        obtain ⟨f₁, hf₁_mem, hτ_f₁⟩ := hExτ
        have hSubEq : ∀ f ∈ lkTris_u, τ ⊆ f ↔ f = τ := by
          intro f hf
          have hf3 : f.card = 3 := (hlkTris_u_props.2 f hf).1
          exact ⟨fun hsub => (Finset.eq_of_subset_of_card_le hsub (by omega)).symm,
            fun hEq => hEq ▸ Finset.Subset.rfl⟩
        have hτ_in_u : τ ∈ lkTris_u := (hSubEq f₁ hf₁_mem).mp hτ_f₁ ▸ hf₁_mem

        have hCountτ1 : (lkTris_u.filter (fun f => decide (τ ⊆ f))).length = 1 := by
          have hnd : (lkTris_u.filter (fun f => decide (τ ⊆ f))).Nodup :=
            hlkTris_u_props.1.filter _
          rw [← List.toFinset_card_of_nodup hnd]
          have hTfEq : (lkTris_u.filter (fun f => decide (τ ⊆ f))).toFinset = {τ} := by
            ext f
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
              Finset.mem_singleton]
            exact ⟨fun ⟨hf, hsub⟩ => (hSubEq f hf).mp hsub,
              fun hEq => ⟨hEq ▸ hτ_in_u, hEq ▸ Finset.Subset.rfl⟩⟩
          rw [hTfEq, Finset.card_singleton]

        have hTrisLen3 : lkTris'.length = lkTris_u.length + 2 := by
          rw [hTrisCastEq]
          have hGenLen3 : ∀ L : List (Finset (Fin W.n)),
              (L.flatMap (fun f => if τ ⊆ f then τL.map (fun c => f.image (rimSubst W.n c))
                else [f.image Fin.castSucc])).length =
              L.length + 2 * (L.filter (fun f => decide (τ ⊆ f))).length := by
            intro L
            induction L with
            | nil => rfl
            | cons f fs ih =>
              rw [List.flatMap_cons, List.length_append, ih, List.filter_cons, List.length_cons]
              by_cases hτf : τ ⊆ f
              · rw [decide_eq_true hτf]
                simp only [hτf, ↓reduceIte, List.length_map, hτL_len, hτ3,
                  List.length_cons]
                omega
              · rw [decide_eq_false hτf]
                simp only [hτf, Bool.false_eq_true, ↓reduceIte,
                  List.length_singleton]
                omega
          rw [hGenLen3 lkTris_u, hCountτ1]

        have hMemTris3 : ∀ f' : Finset (Fin (W.n + 1)),
            f' ∈ lkTris' ↔
              (∃ f ∈ lkTris_u, f ≠ τ ∧ f' = f.image Fin.castSucc) ∨
              (∃ c ∈ τ, f' = τ.image (rimSubst W.n c)) := by
          intro f'
          rw [hTrisCastEq, List.mem_flatMap]
          constructor
          · rintro ⟨f, hf, hmem⟩
            by_cases hτf : τ ⊆ f
            · have hf_eq : f = τ := (hSubEq f hf).mp hτf
              subst hf_eq
              simp only [Finset.Subset.rfl, ↓reduceIte, List.mem_map] at hmem
              rcases hmem with ⟨c, hcL, rfl⟩
              exact Or.inr ⟨c, (hτL_mem c).mp hcL, rfl⟩
            · have hne : f ≠ τ := fun hEq => hτf (hEq ▸ Finset.Subset.rfl)
              simp only [hτf, ↓reduceIte, List.mem_singleton] at hmem
              exact Or.inl ⟨f, hf, hne, hmem⟩
          · rintro (⟨f, hf, hne, rfl⟩ | ⟨c, hcτ, rfl⟩)
            · have hnτf : ¬ (τ ⊆ f) := fun hsub => hne ((hSubEq f hf).mp hsub)
              exact ⟨f, hf, by simp [hnτf]⟩
            · refine ⟨τ, hτ_in_u, ?_⟩
              simp only [Finset.Subset.rfl, ↓reduceIte, List.mem_map]
              exact ⟨c, (hτL_mem c).mpr hcτ, rfl⟩

        obtain ⟨c₀, hc₀_τ⟩ := Finset.card_pos.mp (by rw [hτ3]; omega)
        have hPickOther3 : ∀ x : Fin W.n, ∃ c ∈ τ, c ≠ x := by
          intro x
          have hnot : ¬ (τ ⊆ ({x} : Finset (Fin W.n))) := by
            intro hbad
            have hle := Finset.card_le_card hbad
            rw [Finset.card_singleton] at hle
            omega
          obtain ⟨c, hcτ, hcx⟩ := Finset.not_subset.mp hnot
          exact ⟨c, hcτ, Finset.mem_singleton.not.mp hcx⟩

        have hVertsEq3 : lkVerts' = insert (Fin.last W.n) (lkVerts_u.image Fin.castSucc) := by
          ext y
          simp only [lkVerts', lkVerts_u, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨f', hf', hy_f'⟩
            rcases (hMemTris3 f').mp hf' with ⟨f, hf, _, rfl⟩ | ⟨c, _, rfl⟩
            · rcases Finset.mem_image.mp hy_f' with ⟨x, hxf, rfl⟩
              exact Or.inr ⟨x, ⟨f, hf, hxf⟩, rfl⟩
            · rcases Finset.mem_image.mp hy_f' with ⟨x, hxτ, rfl⟩
              dsimp only [rimSubst]
              split_ifs with hxc
              · exact Or.inl rfl
              · exact Or.inr ⟨x, ⟨τ, hτ_in_u, hxτ⟩, rfl⟩
          · rintro (rfl | ⟨x, ⟨f, hf, hxf⟩, rfl⟩)
            · refine ⟨τ.image (rimSubst W.n c₀),
                (hMemTris3 _).mpr (Or.inr ⟨c₀, hc₀_τ, rfl⟩), ?_⟩
              rw [hLastMemSubst]; exact hc₀_τ
            · by_cases hfeq : f = τ
              · rw [hfeq] at hxf
                obtain ⟨c, hcτ, hcx⟩ := hPickOther3 x
                refine ⟨τ.image (rimSubst W.n c),
                  (hMemTris3 _).mpr (Or.inr ⟨c, hcτ, rfl⟩), ?_⟩
                rw [hCastMemSubst]; exact ⟨hxf, Ne.symm hcx⟩
              · exact ⟨f.image Fin.castSucc,
                  (hMemTris3 _).mpr (Or.inl ⟨f, hf, hfeq, rfl⟩),
                  Finset.mem_image_of_mem _ hxf⟩

        have hVertsCard3 : lkVerts'.card = lkVerts_u.card + 1 := by
          have hlast_notin : Fin.last W.n ∉ lkVerts_u.image Fin.castSucc := by
            rw [Finset.mem_image]; rintro ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
          rw [hVertsEq3, Finset.card_insert_of_notMem hlast_notin,
            Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)]

        let E_old3 := lkEdgesSet_u.image (Finset.image Fin.castSucc)
        let E_spokes3 := τ.image
          (fun z => ({Fin.castSucc z, Fin.last W.n} : Finset (Fin (W.n + 1))))

        have hEdgesEq3 : lkEdgesSet' = E_old3 ∪ E_spokes3 := by
          ext e'
          simp only [lkEdgesSet', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨he'2, f', hf', hsub⟩
            by_cases hlast : Fin.last W.n ∈ e'
            · right
              have hsd1 : (e' \ {Fin.last W.n}).card = 1 := by
                have hadd := Finset.card_sdiff_add_card_eq_card
                  (Finset.singleton_subset_iff.mpr hlast)
                simp only [Finset.card_singleton] at hadd
                omega
              obtain ⟨z', hz'_eq⟩ := Finset.card_eq_one.mp hsd1
              have hz'_mem : z' ∈ e' \ {Fin.last W.n} := by
                rw [hz'_eq]; exact Finset.mem_singleton_self z'
              rcases Finset.mem_sdiff.mp hz'_mem with ⟨hz'_e', hz'_nlast⟩
              rw [Finset.mem_singleton] at hz'_nlast
              have hz'_cases : z' = Fin.last W.n ∨ ∃ z : Fin W.n, z' = Fin.castSucc z :=
                Fin.lastCases (Or.inl rfl) (fun z => Or.inr ⟨z, rfl⟩) z'
              rcases hz'_cases with hbad | ⟨z, rfl⟩
              · exact absurd hbad hz'_nlast
              · have he'_pair : e' = {Fin.castSucc z, Fin.last W.n} := by
                  ext w
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · intro hwe'
                    by_cases hwl : w = Fin.last W.n
                    · exact Or.inr hwl
                    · have hwsd : w ∈ e' \ {Fin.last W.n} :=
                        Finset.mem_sdiff.mpr ⟨hwe', Finset.mem_singleton.not.mpr hwl⟩
                      rw [hz'_eq, Finset.mem_singleton] at hwsd
                      exact Or.inl hwsd
                  · rintro (rfl | rfl)
                    · exact hz'_e'
                    · exact hlast
                rcases (hMemTris3 f').mp hf' with ⟨f, _, _, rfl⟩ | ⟨c, _, rfl⟩
                · rcases Finset.mem_image.mp (hsub hlast) with ⟨x, _, hx⟩
                  exact absurd hx (Fin.castSucc_ne_last x)
                · have hzτ : z ∈ τ := ((hCastMemSubst τ c z).mp (hsub hz'_e')).1
                  exact he'_pair ▸ Finset.mem_image_of_mem _ hzτ
            · left
              let e : Finset (Fin W.n) := Finset.univ.filter (fun x => Fin.castSucc x ∈ e')
              have he_img : e.image Fin.castSucc = e' := by
                ext w
                refine Fin.lastCases ?_ ?_ w
                · simp [hlast, Fin.castSucc_ne_last]
                · intro x
                  simp only [Finset.mem_image, Fin.castSucc_inj, e, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
              have he2 : e.card = 2 := by
                rw [← Finset.card_image_of_injective e (Fin.castSucc_injective W.n), he_img]
                exact he'2
              rcases (hMemTris3 f').mp hf' with ⟨f, hf, _, rfl⟩ | ⟨c, _, rfl⟩
              · have he_f : e ⊆ f := by
                  intro x hxe
                  rcases Finset.mem_image.mp (hsub (Finset.mem_filter.mp hxe).2) with ⟨y, hyf, hyx⟩
                  exact (Fin.castSucc_injective W.n hyx) ▸ hyf
                rw [← he_img]
                exact Finset.mem_image_of_mem _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, f, hf, he_f⟩)
              · have he_τ : e ⊆ τ := fun x hxe =>
                  ((hCastMemSubst τ c x).mp (hsub (Finset.mem_filter.mp hxe).2)).1
                rw [← he_img]
                exact Finset.mem_image_of_mem _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, τ, hτ_in_u, he_τ⟩)
          · rintro (he_old | he_spoke)
            · rcases Finset.mem_image.mp he_old with ⟨e, he_mem, rfl⟩
              rcases (Finset.mem_filter.mp he_mem).2 with ⟨he2, f, hf, hef⟩
              have he'_card : (e.image Fin.castSucc).card = 2 := by
                rw [Finset.card_image_of_injective e (Fin.castSucc_injective W.n), he2]
              by_cases hfeq : f = τ
              · rw [hfeq] at hef
                have hnot_fe : ¬ (τ ⊆ e) := by
                  intro hbad
                  have hle := Finset.card_le_card hbad
                  omega
                obtain ⟨c, hcτ, hc_ne⟩ := Finset.not_subset.mp hnot_fe
                refine ⟨he'_card, τ.image (rimSubst W.n c),
                  (hMemTris3 _).mpr (Or.inr ⟨c, hcτ, rfl⟩), ?_⟩
                intro y hy
                rcases Finset.mem_image.mp hy with ⟨x, hxe, rfl⟩
                rw [hCastMemSubst]
                exact ⟨hef hxe, fun hxc => hc_ne (hxc ▸ hxe)⟩
              · exact ⟨he'_card, f.image Fin.castSucc,
                  (hMemTris3 _).mpr (Or.inl ⟨f, hf, hfeq, rfl⟩),
                  Finset.image_subset_image hef⟩
            · rcases Finset.mem_image.mp he_spoke with ⟨z, hzτ, rfl⟩
              obtain ⟨c, hcτ, hcz⟩ := hPickOther3 z
              refine ⟨Finset.card_pair (Fin.castSucc_ne_last z), τ.image (rimSubst W.n c),
                (hMemTris3 _).mpr (Or.inr ⟨c, hcτ, rfl⟩), ?_⟩
              refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
              · rw [hCastMemSubst]; exact ⟨hzτ, Ne.symm hcz⟩
              · rw [hLastMemSubst]; exact hcτ

        have hDisj3 : Disjoint E_old3 E_spokes3 := by
          rw [Finset.disjoint_left]
          intro e' he_old he_spoke
          rcases Finset.mem_image.mp he_old with ⟨e, _, rfl⟩
          rcases Finset.mem_image.mp he_spoke with ⟨z, _, hEq⟩
          have hlast_in : Fin.last W.n ∈ e.image Fin.castSucc :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx

        have hSpokeInj3 : Function.Injective
            (fun z : Fin W.n => ({Fin.castSucc z, Fin.last W.n} : Finset (Fin (W.n + 1)))) := by
          intro z₁ z₂ hEq
          have hEq' : ({Fin.last W.n, Fin.castSucc z₁} : Finset _) =
              {Fin.last W.n, Fin.castSucc z₂} := by
            simpa only [Finset.pair_comm] using hEq
          exact Fin.castSucc_injective W.n (hPairInj (Fin.last W.n) hEq')

        have hEdgesCard3 : lkEdgesSet'.card = lkEdgesSet_u.card + 3 := by
          rw [hEdgesEq3, Finset.card_union_of_disjoint hDisj3]
          have hc_old : E_old3.card = lkEdgesSet_u.card :=
            Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective W.n))
          have hc_spokes : E_spokes3.card = 3 := by
            dsimp only [E_spokes3]
            rw [Finset.card_image_of_injective _ hSpokeInj3, hτ3]
          rw [hc_old, hc_spokes]

        obtain ⟨_, hWalk_u⟩ := (hVertLk u).1
        have hLastToτ : ∀ x ∈ τ,
            Relation.ReflTransGen (fun a b => ∃ c ∈ lkTris', a ∈ c ∧ b ∈ c)
              (Fin.last W.n) (Fin.castSucc x) := by
          intro x hxτ
          obtain ⟨c, hcτ, hcx⟩ := hPickOther3 x
          refine Relation.ReflTransGen.single
            ⟨τ.image (rimSubst W.n c), (hMemTris3 _).mpr (Or.inr ⟨c, hcτ, rfl⟩), ?_, ?_⟩
          · rw [hLastMemSubst]; exact hcτ
          · rw [hCastMemSubst]; exact ⟨hxτ, Ne.symm hcx⟩

        have hLiftWalk3 : ∀ {a b : Fin W.n},
            Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris_u, x ∈ c ∧ y ∈ c) a b →
            Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris', x ∈ c ∧ y ∈ c)
              (Fin.castSucc a) (Fin.castSucc b) := by
          intro a b hRel
          induction hRel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨f, hf, hxf, hyf⟩
            refine Relation.ReflTransGen.trans ih ?_
            by_cases hfeq : f = τ
            · subst hfeq
              exact Relation.ReflTransGen.trans
                (hStepSymm lkTris' (hLastToτ _ hxf))
                (hLastToτ _ hyf)
            · exact Relation.ReflTransGen.single
                ⟨f.image Fin.castSucc, (hMemTris3 _).mpr (Or.inl ⟨f, hf, hfeq, rfl⟩),
                  Finset.mem_image_of_mem _ hxf, Finset.mem_image_of_mem _ hyf⟩

        have hc₀_u : c₀ ∈ lkVerts_u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, τ, hτ_in_u, hc₀_τ⟩
        have hConn3 : IsSimpleGraphConn lkVerts' lkTris' := by
          refine hConnOfHub lkVerts' lkTris' (Fin.last W.n) ?_ ?_
          · rw [hVertsEq3]; exact Finset.mem_insert_self _ _
          · intro y hy
            rw [hVertsEq3] at hy
            rcases Finset.mem_insert.mp hy with rfl | hy_img
            · exact Relation.ReflTransGen.refl
            · rcases Finset.mem_image.mp hy_img with ⟨x, hx_u, rfl⟩
              exact Relation.ReflTransGen.trans
                (hLastToτ c₀ hc₀_τ)
                (hLiftWalk3 (hWalk_u c₀ hc₀_u x hx_u))

        refine ⟨hConn3, ?_⟩
        rw [hVertsCard3, hEdgesCard3, hTrisLen3]
        omega

    · 
      refine hInjTransport u Fin.castSucc lkTris' (Fin.castSucc_injective W.n) ?_
      rw [hTrisCastEq]
      have hNoSub : ∀ f ∈ lkTris_u, ¬ (τ ⊆ f) := fun f hf hsub => hExτ ⟨f, hf, hsub⟩
      have hGen0 : ∀ L : List (Finset (Fin W.n)),
          (∀ f ∈ L, ¬ (τ ⊆ f)) →
          L.flatMap (fun f => if τ ⊆ f then τL.map (fun c => f.image (rimSubst W.n c))
            else [f.image Fin.castSucc]) = L.map (Finset.image Fin.castSucc) := by
        intro L
        induction L with
        | nil => intros; rfl
        | cons f fs ih =>
          intro hnot
          have hf0 : ¬ (τ ⊆ f) := hnot f List.mem_cons_self
          rw [List.flatMap_cons, List.map_cons,
            ih (fun g hg => hnot g (List.mem_cons_of_mem _ hg))]
          simp [hf0]
      exact hGen0 lkTris_u hNoSub

  
  
  
  refine Fin.lastCases ?_ ?_ v
  · exact ⟨hLastLink.1, fun _ => hLastLink.2, fun hNot => absurd hLastBdry hNot⟩
  · intro u
    obtain ⟨hConn_u', hChiEq⟩ := hCastLink u
    obtain ⟨_, hBdry_u, hInt_u⟩ := hVertLk u
    exact ⟨hConn_u',
      fun hBdry' => hChiEq.trans (hBdry_u ((hCastBdryIff u).mp hBdry')),
      fun hNotBdry' => hChiEq.trans (hInt_u (fun hB => hNotBdry' ((hCastBdryIff u).mpr hB)))⟩


theorem zh_loop_man3_stellar_rim_band_subdivision : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base) (tris_bdry : List (Finset (Fin V.n)))
      (Z₀ : Finset (Fin V.n)),
      IsValidZHLoopMan3 M_carr M_bdry V →
      (∀ f : Finset (Fin V.n), f ∈ tris_bdry ↔ V.isBdryFace f) →
      IsClosedCombSurf2 V.n tris_bdry →
      HasTrivialSurf2ZMod2H1 V.n tris_bdry →
      Z₀.Nonempty →
      Z₀ ⊆ surf2Verts V.n tris_bdry →
      (∀ f_b : Finset (Fin V.n), V.isBdryFace f_b → (f_b ∩ Z₀).Nonempty →
        f_b ∈ V.oldBdry ∧ V.baseMap '' (simplexCarrier V.n f_b) ⊆ O_B) →
      ∃ (K : ZHLoopMan3 N_base) (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
        (emb : Fin V.n → Fin K.n) (midVerts : Finset (Fin K.n))
        (tris_K : List (Finset (Fin K.n))),
        Function.Injective emb ∧
        IsValidZHLoopMan3 M_carr M_bdry K ∧
        IsZHSubmanifoldInclusion K V ι_K ∧
        (∀ v : Fin V.n, ι_K (Pi.single (emb v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
        (∀ f : Finset (Fin K.n), f ∈ tris_K ↔ K.isBdryFace f) ∧
        IsClosedCombSurf2 K.n tris_K ∧
        HasTrivialSurf2ZMod2H1 K.n tris_K ∧
        Disjoint (Z₀.image emb) midVerts ∧
        (∀ f ∈ tris_K, ¬ (f ⊆ Z₀.image emb)) ∧
        (∀ s : Finset (Fin V.n), s.card ≤ 2 → s ⊆ Z₀ → (∃ f₀ ∈ tris_bdry, s ⊆ f₀) →
          ∃ f_K ∈ tris_K, s.image emb ⊆ f_K) ∧
        (∀ f ∈ tris_K, ∀ a ∈ f, ∀ u ∈ f,
          a ∈ Z₀.image emb → u ∉ Z₀.image emb → u ∈ midVerts) ∧
        (∀ m ∈ midVerts,
          (∃ a ∈ Z₀.image emb, ∃ f ∈ tris_K, a ∈ f ∧ m ∈ f) ∧
          (let tris_Dcomp := tris_K.filter (fun f => decide (Disjoint f (Z₀.image emb)))
           m ∈ surf2Verts K.n tris_Dcomp ∧
           let lkEdges := (tris_Dcomp.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m})
           let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
           IsSimpleGraphConn lkVerts lkEdges ∧
           (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
           ∀ u ∈ lkVerts,
             (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
             (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
        (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b →
          (f_b ∩ (Z₀.image emb ∪ midVerts)).Nonempty →
          f_b ∈ K.oldBdry ∧ K.baseMap '' (simplexCarrier K.n f_b) ⊆ O_B) :=
by
  intro N_base M_carr M_bdry O_B V tris_bdry Z₀ hValid_V hMem_V hSurf_V hTriv_V
    _hZ0_ne _hZ0_sub hZ_oldB
  have hIncRefl : IsZHSubmanifoldInclusion V V LinearMap.id := by
    refine ⟨Set.mapsTo_id _, Set.injOn_id _, fun _ => rfl, ?_, fun _ _ hw => hw,
      fun _ hw hnew => ⟨hw, hnew⟩⟩
    intro t ht
    exact ⟨t, ht, by simp⟩
  have hIncTrans : ∀ {K₃ K₂ K₁ : ZHLoopMan3 N_base}
      {ι₂₃ : (Fin K₃.n → ℝ) →ₗ[ℝ] (Fin K₂.n → ℝ)}
      {ι₁₂ : (Fin K₂.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)},
      IsZHSubmanifoldInclusion K₃ K₂ ι₂₃ →
      IsZHSubmanifoldInclusion K₂ K₁ ι₁₂ →
      IsZHSubmanifoldInclusion K₃ K₁ (ι₁₂.comp ι₂₃) := by
    rintro K₃ K₂ K₁ ι₂₃ ι₁₂
      ⟨hMaps₂₃, hInj₂₃, hBase₂₃, hSimp₂₃, hBdry₂₃, hOld₂₃⟩
      ⟨hMaps₁₂, hInj₁₂, hBase₁₂, hSimp₁₂, hBdry₁₂, hOld₁₂⟩
    refine ⟨hMaps₁₂.comp hMaps₂₃, hInj₁₂.comp hInj₂₃ hMaps₂₃, ?_, ?_, ?_, ?_⟩
    · intro w
      change K₁.baseMap (ι₁₂ (ι₂₃ w)) = K₃.baseMap w
      rw [hBase₁₂ (ι₂₃ w), hBase₂₃ w]
    · intro t₃ ht₃
      obtain ⟨t₂, ht₂, hSub₂⟩ := hSimp₂₃ t₃ ht₃
      obtain ⟨t₁, ht₁, hSub₁⟩ := hSimp₁₂ t₂ ht₂
      refine ⟨t₁, ht₁, ?_⟩
      rintro x ⟨w, hw, rfl⟩
      exact hSub₁ (Set.mem_image_of_mem _ (hSub₂ (Set.mem_image_of_mem _ hw)))
    · intro w hw hBdry₁
      exact hBdry₂₃ w hw (hBdry₁₂ (ι₂₃ w) (hMaps₂₃ hw) hBdry₁)
    · intro w hw hNotNew₃
      have h₂ := hOld₂₃ w hw hNotNew₃
      exact hOld₁₂ (ι₂₃ w) h₂.1 h₂.2
  have hStepSubdiv : ∀ (W : ZHLoopMan3 N_base) (tris_W : List (Finset (Fin W.n)))
      (σ : Finset (Fin W.n)),
      IsValidZHLoopMan3 M_carr M_bdry W →
      (∀ f : Finset (Fin W.n), f ∈ tris_W ↔ W.isBdryFace f) →
      IsClosedCombSurf2 W.n tris_W →
      HasTrivialSurf2ZMod2H1 W.n tris_W →
      (σ.card = 2 ∨ σ.card = 3) →
      (∃ f₀ ∈ tris_W, σ ⊆ f₀) →
      let W' := zhRimSubdivMan W σ
      let ι := rimSubdivIncl W.n σ
      let tris_W' := rimSubdivTris W.n tris_W σ
      IsValidZHLoopMan3 M_carr M_bdry W' ∧
      IsZHSubmanifoldInclusion W' W ι ∧
      (∀ v : Fin W.n, ι (Pi.single (Fin.castSucc v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
      (∀ f' : Finset (Fin W'.n), f' ∈ tris_W' ↔ W'.isBdryFace f') ∧
      IsClosedCombSurf2 W'.n tris_W' ∧
      HasTrivialSurf2ZMod2H1 W'.n tris_W' ∧
      (∀ f' ∈ tris_W',
        (∃ f ∈ tris_W, ¬ (σ ⊆ f) ∧ f' = f.image Fin.castSucc ∧
          W'.baseMap '' (simplexCarrier W'.n f') ⊆ W.baseMap '' (simplexCarrier W.n f)) ∨
        (∃ f ∈ tris_W, ∃ c ∈ σ, σ ⊆ f ∧ f' = f.image (rimSubst W.n c) ∧
          W'.baseMap '' (simplexCarrier W'.n f') ⊆ W.baseMap '' (simplexCarrier W.n f))) := by
    intro W tris_W σ hValid hMem hSurf hTriv hCard hInTri
    rcases hInTri with ⟨f₀, hf₀_mem, hσ_f₀⟩
    have hf₀_bdry : W.isBdryFace f₀ := (hMem f₀).mp hf₀_mem
    obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6_det⟩ :=
      zh_rim_subdiv_tets_orient_and_det N_base M_carr M_bdry W σ hValid hCard
        ⟨f₀, hf₀_bdry, hσ_f₀⟩
    obtain ⟨hL6_inj, hL7, hL10, hL11, hL12, hInc, hSingle, hMem', hParent⟩ :=
      zh_rim_subdiv_carrier_bdry_and_inclusion N_base M_carr M_bdry W tris_W σ
        hValid hMem hCard ⟨f₀, hf₀_mem, hσ_f₀⟩
    have hL8 :=
      zh_rim_subdiv_preserves_3d_edge_links N_base M_carr M_bdry W σ hValid hCard
        ⟨f₀, hf₀_bdry, hσ_f₀⟩
    have hL9 :=
      zh_rim_subdiv_preserves_3d_vertex_links N_base M_carr M_bdry W σ hValid hCard
        ⟨f₀, hf₀_bdry, hσ_f₀⟩
    obtain ⟨hSurf', hTriv'⟩ :=
      rim_subdiv_surf2_closed_and_f2_h1 W.n tris_W σ hSurf hTriv hCard ⟨f₀, hf₀_mem, hσ_f₀⟩
    exact ⟨⟨hL1, hL2, hL3, hL4, hL5, fun v' => ⟨hL6_det v', hL6_inj v'⟩,
      hL7, hL8, hL9, hL10, hL11, hL12⟩,
      hInc, hSingle, hMem', hSurf', hTriv', hParent⟩
  have hPhase1 : ∀ c₁ : ℕ,
      ∀ (W : ZHLoopMan3 N_base) (ι_W : (Fin W.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
        (emb_W : Fin V.n → Fin W.n) (tris_W : List (Finset (Fin W.n))),
        (tris_W.filter (fun f => decide (f ⊆ Z₀.image emb_W))).length = c₁ →
        Function.Injective emb_W →
        IsValidZHLoopMan3 M_carr M_bdry W →
        IsZHSubmanifoldInclusion W V ι_W →
        (∀ v : Fin V.n, ι_W (Pi.single (emb_W v) (1 : ℝ)) = Pi.single v (1 : ℝ)) →
        (∀ f : Finset (Fin W.n), f ∈ tris_W ↔ W.isBdryFace f) →
        IsClosedCombSurf2 W.n tris_W →
        HasTrivialSurf2ZMod2H1 W.n tris_W →
        (∀ s : Finset (Fin V.n), s.card ≤ 2 → s ⊆ Z₀ → (∃ f₀ ∈ tris_bdry, s ⊆ f₀) →
          ∃ f_W ∈ tris_W, s.image emb_W ⊆ f_W) →
        (∀ f_b : Finset (Fin W.n), W.isBdryFace f_b →
          (f_b ∩ Z₀.image emb_W).Nonempty →
          f_b ∈ W.oldBdry ∧ W.baseMap '' (simplexCarrier W.n f_b) ⊆ O_B) →
        ∃ (V₁ : ZHLoopMan3 N_base) (ι₁ : (Fin V₁.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
          (emb₁ : Fin V.n → Fin V₁.n) (tris₁ : List (Finset (Fin V₁.n))),
          Function.Injective emb₁ ∧
          IsValidZHLoopMan3 M_carr M_bdry V₁ ∧
          IsZHSubmanifoldInclusion V₁ V ι₁ ∧
          (∀ v : Fin V.n, ι₁ (Pi.single (emb₁ v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
          (∀ f : Finset (Fin V₁.n), f ∈ tris₁ ↔ V₁.isBdryFace f) ∧
          IsClosedCombSurf2 V₁.n tris₁ ∧
          HasTrivialSurf2ZMod2H1 V₁.n tris₁ ∧
          (∀ f ∈ tris₁, ¬ (f ⊆ Z₀.image emb₁)) ∧
          (∀ s : Finset (Fin V.n), s.card ≤ 2 → s ⊆ Z₀ → (∃ f₀ ∈ tris_bdry, s ⊆ f₀) →
            ∃ f₁ ∈ tris₁, s.image emb₁ ⊆ f₁) ∧
          (∀ f_b : Finset (Fin V₁.n), V₁.isBdryFace f_b →
            (f_b ∩ Z₀.image emb₁).Nonempty →
            f_b ∈ V₁.oldBdry ∧ V₁.baseMap '' (simplexCarrier V₁.n f_b) ⊆ O_B) := by
    intro c₁
    refine Nat.strongRecOn c₁ ?_
    intro c₁ ih W ι_W emb_W tris_W hc₁ hEmb hValid hInc hSingle hMem hSurf hTriv hPresS hOldB
    let Z_W : Finset (Fin W.n) := Z₀.image emb_W
    cases hBad : tris_W.filter (fun f => decide (f ⊆ Z_W)) with
    | nil =>
      refine ⟨W, ι_W, emb_W, tris_W, hEmb, hValid, hInc, hSingle, hMem, hSurf, hTriv, ?_, hPresS, hOldB⟩
      intro f hf_mem hf_sub
      have hf_in : f ∈ tris_W.filter (fun g => decide (g ⊆ Z_W)) :=
        List.mem_filter.mpr ⟨hf_mem, decide_eq_true hf_sub⟩
      rw [hBad] at hf_in
      nomatch hf_in
    | cons f₀ rest =>
      have hf₀_filt : f₀ ∈ tris_W.filter (fun f => decide (f ⊆ Z_W)) := by
        rw [hBad]; exact List.mem_cons_self
      rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_mem, hf₀_sub_dec⟩
      have hf₀_sub : f₀ ⊆ Z_W := of_decide_eq_true hf₀_sub_dec
      have hf₀_card : f₀.card = 3 := hSurf.2.2.1 f₀ hf₀_mem
      obtain ⟨hValid', hInc_step, hSingle_step, hMem', hSurf', hTriv', hParent⟩ :=
        hStepSubdiv W tris_W f₀ hValid hMem hSurf hTriv (Or.inr hf₀_card)
          ⟨f₀, hf₀_mem, Finset.Subset.rfl⟩
      let W' := zhRimSubdivMan W f₀
      let ι_W' : (Fin W'.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ) := ι_W.comp (rimSubdivIncl W.n f₀)
      let emb_W' : Fin V.n → Fin W'.n := Fin.castSucc ∘ emb_W
      let tris_W' := rimSubdivTris W.n tris_W f₀
      have hZW_img : Z₀.image emb_W' = Z_W.image Fin.castSucc := by
        dsimp only [Z_W, emb_W']
        exact Finset.image_image.symm
      have hSub_cast : ∀ f : Finset (Fin W.n),
          decide (f.image Fin.castSucc ⊆ Z_W.image Fin.castSucc) = decide (f ⊆ Z_W) := by
        intro f
        refine decide_eq_decide.mpr ⟨?_, Finset.image_subset_image⟩
        intro h x hx
        have hx' : Fin.castSucc x ∈ Z_W.image Fin.castSucc := h (Finset.mem_image_of_mem _ hx)
        rcases Finset.mem_image.mp hx' with ⟨y, hy, hyx⟩
        exact (Fin.castSucc_injective W.n hyx) ▸ hy
      have hNotSub_subst : ∀ (f : Finset (Fin W.n)) (c : Fin W.n), c ∈ f →
          decide (f.image (rimSubst W.n c) ⊆ Z_W.image Fin.castSucc) = false := by
        intro f c hc
        refine decide_eq_false ?_
        intro hsub
        have hlast_f : Fin.last W.n ∈ f.image (rimSubst W.n c) := by
          refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
          simp [rimSubst]
        rcases Finset.mem_image.mp (hsub hlast_f) with ⟨y, _, hy⟩
        exact Fin.castSucc_ne_last y hy
      have hFilt_notMem : ∀ L : List (Finset (Fin W.n)),
          f₀ ∉ L → (∀ f ∈ L, f.card = 3) →
          ((rimSubdivTris W.n L f₀).filter (fun f' => decide (f' ⊆ Z_W.image Fin.castSucc))).length =
            (L.filter (fun f => decide (f ⊆ Z_W))).length := by
        intro L
        induction L with
        | nil => intros; rfl
        | cons g gs ihL =>
          intro hnot hcards
          have hne_gf : g ≠ f₀ := fun h => hnot (h ▸ List.mem_cons_self)
          have hnot_gs : f₀ ∉ gs := fun h => hnot (List.mem_cons_of_mem _ h)
          have hg_card : g.card = 3 := hcards g List.mem_cons_self
          have hnot_sub : ¬ (f₀ ⊆ g) := by
            intro hsub
            exact hne_gf (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hrec := ihL hnot_gs (fun f hf => hcards f (List.mem_cons_of_mem _ hf))
          simp only [rimSubdivTris, List.flatMap_cons, hnot_sub, ↓reduceIte,
            List.singleton_append, List.filter_cons, hSub_cast]
          cases decide (g ⊆ Z_W) <;> simp [rimSubdivTris] at hrec ⊢ <;> exact hrec
      have hFilt_mem : ∀ L : List (Finset (Fin W.n)),
          L.Nodup → (∀ f ∈ L, f.card = 3) → f₀ ∈ L →
          ((rimSubdivTris W.n L f₀).filter (fun f' => decide (f' ⊆ Z_W.image Fin.castSucc))).length + 1 =
            (L.filter (fun f => decide (f ⊆ Z_W))).length := by
        intro L
        induction L with
        | nil => intro _ _ hf; nomatch hf
        | cons g gs ihL =>
          intro hnodup hcards hf_in
          rcases List.nodup_cons.mp hnodup with ⟨hg_not_gs, hgs_nodup⟩
          by_cases hge : g = f₀
          · subst hge
            have hSub_self : g ⊆ g := Finset.Subset.rfl
            have hHeadEmpty :
                (((g.sort (· ≤ ·)).map (fun c => g.image (rimSubst W.n c))).filter
                  (fun f' => decide (f' ⊆ Z_W.image Fin.castSucc))) = [] := by
              rw [List.filter_eq_nil_iff]
              intro f' hf'
              rcases List.mem_map.mp hf' with ⟨c, hc_sort, rfl⟩
              have hc_g : c ∈ g := (Finset.mem_sort (· ≤ ·)).mp hc_sort
              rw [hNotSub_subst g c hc_g]
              decide
            have hTail := hFilt_notMem gs hg_not_gs (fun f hf => hcards f (List.mem_cons_of_mem _ hf))
            simp only [rimSubdivTris, List.flatMap_cons, hSub_self, ↓reduceIte,
              List.filter_append, hHeadEmpty, List.nil_append, List.filter_cons,
              decide_eq_true hf₀_sub, List.length_cons]
            exact congrArg (· + 1) hTail
          · have hf_gs : f₀ ∈ gs := (List.mem_cons.mp hf_in).resolve_left (Ne.symm hge)
            have hg_card : g.card = 3 := hcards g List.mem_cons_self
            have hnot_sub : ¬ (f₀ ⊆ g) := by
              intro hsub
              exact hge (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            have hrec := ihL hgs_nodup (fun f hf => hcards f (List.mem_cons_of_mem _ hf)) hf_gs
            simp only [rimSubdivTris, List.flatMap_cons, hnot_sub, ↓reduceIte,
              List.singleton_append, List.filter_cons, hSub_cast]
            cases decide (g ⊆ Z_W) <;> simp [rimSubdivTris] at hrec ⊢ <;> omega
      let c₁' := (tris_W'.filter (fun f' => decide (f' ⊆ Z₀.image emb_W'))).length
      have hc₁'_lt : c₁' < c₁ := by
        have hEq1 : c₁' + 1 = c₁ := by
          rw [← hc₁]
          dsimp only [c₁', tris_W', Z_W]
          rw [hZW_img]
          exact hFilt_mem tris_W hSurf.2.1 hSurf.2.2.1 hf₀_mem
        omega
      refine ih c₁' hc₁'_lt W' ι_W' emb_W' tris_W' rfl
        ((Fin.castSucc_injective W.n).comp hEmb)
        hValid'
        (hIncTrans hInc_step hInc)
        (fun v => by
          change ι_W ((rimSubdivIncl W.n f₀) (Pi.single (Fin.castSucc (emb_W v)) 1)) = Pi.single v 1
          rw [hSingle_step (emb_W v), hSingle v])
        hMem' hSurf' hTriv' ?_ ?_
      · intro s hs_card hs_sub hs_ex
        obtain ⟨f_W, hf_W, hs_fW⟩ := hPresS s hs_card hs_sub hs_ex
        let s' : Finset (Fin W.n) := s.image emb_W
        have hs'_img : s.image emb_W' = s'.image Fin.castSucc := by
          dsimp only [s', emb_W']
          exact Finset.image_image.symm
        rw [hs'_img]
        by_cases hsub0 : f₀ ⊆ f_W
        · have hs'_card : s'.card ≤ 2 := le_trans Finset.card_image_le hs_card
          have hnot_f0_s' : ¬ (f₀ ⊆ s') := by
            intro hbad_sub
            have hle := Finset.card_le_card hbad_sub
            omega
          obtain ⟨c, hc_f0, hc_not_s'⟩ := Finset.not_subset.mp hnot_f0_s'
          refine ⟨f_W.image (rimSubst W.n c), ?_, ?_⟩
          · dsimp only [tris_W', rimSubdivTris]
            rw [List.mem_flatMap]
            refine ⟨f_W, hf_W, ?_⟩
            simp only [hsub0, ↓reduceIte, List.mem_map]
            exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_f0, rfl⟩
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx_s', rfl⟩
            have hxc : x ≠ c := fun h => hc_not_s' (h ▸ hx_s')
            refine Finset.mem_image.mpr ⟨x, hs_fW hx_s', ?_⟩
            simp [rimSubst, hxc]
        · refine ⟨f_W.image Fin.castSucc, ?_, Finset.image_subset_image hs_fW⟩
          dsimp only [tris_W', rimSubdivTris]
          rw [List.mem_flatMap]
          refine ⟨f_W, hf_W, ?_⟩
          simp [hsub0]
      · intro f'_b hf'_bdry hf'_inter
        have hf'_mem : f'_b ∈ tris_W' := (hMem' f'_b).mpr hf'_bdry
        rw [hZW_img] at hf'_inter
        rcases hParent f'_b hf'_mem with
          ⟨f_b, hf_b_mem, hnot_sub, rfl, hImg_sub⟩ |
          ⟨f_b, hf_b_mem, c, hc_f0, hsub0, rfl, hImg_sub⟩
        · rcases hf'_inter with ⟨y, hy⟩
          rcases Finset.mem_inter.mp hy with ⟨hy_fb, hy_ZW⟩
          rcases Finset.mem_image.mp hy_fb with ⟨u, hu_fb, rfl⟩
          rcases Finset.mem_image.mp hy_ZW with ⟨u', hu'_ZW, hu_eq⟩
          have hu' : u = u' := Fin.castSucc_injective W.n hu_eq.symm
          subst hu'
          obtain ⟨hf_old, hf_OB⟩ := hOldB f_b ((hMem f_b).mp hf_b_mem)
            ⟨u, Finset.mem_inter.mpr ⟨hu_fb, hu'_ZW⟩⟩
          refine ⟨?_, hImg_sub.trans hf_OB⟩
          change f_b.image Fin.castSucc ∈ rimSubdivTris W.n W.oldBdry f₀
          rw [rimSubdivTris, List.mem_flatMap]
          exact ⟨f_b, hf_old, by simp [hnot_sub]⟩
        · have hc_inter : (f_b ∩ Z_W).Nonempty :=
            ⟨c, Finset.mem_inter.mpr ⟨hsub0 hc_f0, hf₀_sub hc_f0⟩⟩
          obtain ⟨hf_old, hf_OB⟩ := hOldB f_b ((hMem f_b).mp hf_b_mem) hc_inter
          refine ⟨?_, hImg_sub.trans hf_OB⟩
          change f_b.image (rimSubst W.n c) ∈ rimSubdivTris W.n W.oldBdry f₀
          rw [rimSubdivTris, List.mem_flatMap]
          refine ⟨f_b, hf_old, ?_⟩
          simp only [hsub0, ↓reduceIte, List.mem_map]
          exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_f0, rfl⟩
  obtain ⟨V₁, ι₁, emb₁, tris₁, hEmb₁, hValid₁, hInc₁, hSingle₁, hMem₁,
      hSurf₁, hTriv₁, hNoAllZ₁, hPresS₁, hOldB₁⟩ :=
    hPhase1 _ V LinearMap.id id tris_bdry rfl Function.injective_id hValid_V hIncRefl
      (fun _ => rfl) hMem_V hSurf_V hTriv_V
      (fun s _ _ ⟨f₀, hf₀, hs⟩ => ⟨f₀, hf₀, by simpa using hs⟩)
      (fun f_b hfb hinter => hZ_oldB f_b hfb (by simpa using hinter))
  let badMixedEdges : ∀ (N : ℕ), List (Finset (Fin N)) → Finset (Fin N) → Finset (Fin N) →
      Finset (Finset (Fin N)) :=
    fun N tris Z M_mid =>
      (surf2Edges N tris).filter (fun e =>
        @decide (∃ a ∈ e, ∃ b ∈ e, a ∈ Z ∧ b ∉ Z ∧ b ∉ M_mid) (Classical.propDecidable _))
  have hPhase2 : ∀ c₂ : ℕ,
      ∀ (W : ZHLoopMan3 N_base) (ι_W : (Fin W.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
        (emb_W : Fin V.n → Fin W.n) (M_W : Finset (Fin W.n))
        (tris_W : List (Finset (Fin W.n))),
        (badMixedEdges W.n tris_W (Z₀.image emb_W) M_W).card = c₂ →
        Function.Injective emb_W →
        IsValidZHLoopMan3 M_carr M_bdry W →
        IsZHSubmanifoldInclusion W V ι_W →
        (∀ v : Fin V.n, ι_W (Pi.single (emb_W v) (1 : ℝ)) = Pi.single v (1 : ℝ)) →
        (∀ f : Finset (Fin W.n), f ∈ tris_W ↔ W.isBdryFace f) →
        IsClosedCombSurf2 W.n tris_W →
        HasTrivialSurf2ZMod2H1 W.n tris_W →
        Disjoint (Z₀.image emb_W) M_W →
        (∀ f ∈ tris_W, ¬ (f ⊆ Z₀.image emb_W)) →
        (∀ s : Finset (Fin V.n), s.card ≤ 2 → s ⊆ Z₀ → (∃ f₀ ∈ tris_bdry, s ⊆ f₀) →
          ∃ f_W ∈ tris_W, s.image emb_W ⊆ f_W) →
        HasRimMidArcDecomp W.n tris_W (Z₀.image emb_W) M_W →
        (∀ f_b : Finset (Fin W.n), W.isBdryFace f_b →
          (f_b ∩ (Z₀.image emb_W ∪ M_W)).Nonempty →
          f_b ∈ W.oldBdry ∧ W.baseMap '' (simplexCarrier W.n f_b) ⊆ O_B) →
        ∃ (K : ZHLoopMan3 N_base) (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
          (emb : Fin V.n → Fin K.n) (midVerts : Finset (Fin K.n))
          (tris_K : List (Finset (Fin K.n))),
          Function.Injective emb ∧
          IsValidZHLoopMan3 M_carr M_bdry K ∧
          IsZHSubmanifoldInclusion K V ι_K ∧
          (∀ v : Fin V.n, ι_K (Pi.single (emb v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
          (∀ f : Finset (Fin K.n), f ∈ tris_K ↔ K.isBdryFace f) ∧
          IsClosedCombSurf2 K.n tris_K ∧
          HasTrivialSurf2ZMod2H1 K.n tris_K ∧
          Disjoint (Z₀.image emb) midVerts ∧
          (∀ f ∈ tris_K, ¬ (f ⊆ Z₀.image emb)) ∧
          (∀ s : Finset (Fin V.n), s.card ≤ 2 → s ⊆ Z₀ → (∃ f₀ ∈ tris_bdry, s ⊆ f₀) →
            ∃ f_K ∈ tris_K, s.image emb ⊆ f_K) ∧
          (∀ f ∈ tris_K, ∀ a ∈ f, ∀ u ∈ f,
            a ∈ Z₀.image emb → u ∉ Z₀.image emb → u ∈ midVerts) ∧
          (∀ m ∈ midVerts,
            (∃ a ∈ Z₀.image emb, ∃ f ∈ tris_K, a ∈ f ∧ m ∈ f) ∧
            (let tris_Dcomp := tris_K.filter (fun f => decide (Disjoint f (Z₀.image emb)))
             m ∈ surf2Verts K.n tris_Dcomp ∧
             let lkEdges := (tris_Dcomp.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m})
             let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
             IsSimpleGraphConn lkVerts lkEdges ∧
             (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
             ∀ u ∈ lkVerts,
               (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
               (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
          (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b →
            (f_b ∩ (Z₀.image emb ∪ midVerts)).Nonempty →
            f_b ∈ K.oldBdry ∧ K.baseMap '' (simplexCarrier K.n f_b) ⊆ O_B) := by
    intro c₂
    refine Nat.strongRecOn c₂ ?_
    intro c₂ ih W ι_W emb_W M_W tris_W hc₂ hEmb hValid hInc hSingle hMem hSurf hTriv
      hDisj hNoAllZ hPresS hArc hOldB
    let Z_W : Finset (Fin W.n) := Z₀.image emb_W
    by_cases hBadNe : (badMixedEdges W.n tris_W Z_W M_W).Nonempty
    · obtain ⟨e₀, he₀_bad⟩ := hBadNe
      have he₀_filt := Finset.mem_filter.mp he₀_bad
      have he₀_edge : e₀ ∈ surf2Edges W.n tris_W := he₀_filt.1
      have he₀_mix : ∃ a ∈ e₀, ∃ b ∈ e₀, a ∈ Z_W ∧ b ∉ Z_W ∧ b ∉ M_W :=
        @of_decide_eq_true _ (Classical.propDecidable _) he₀_filt.2
      rcases he₀_mix with ⟨a₀, ha₀_e, b₀, hb₀_e, ha₀_Z, hb₀_nZ, hb₀_nM⟩
      rcases (Finset.mem_filter.mp he₀_edge).2 with ⟨he₀_card, he₀_in⟩
      obtain ⟨hValid', hInc_step, hSingle_step, hMem', hSurf', hTriv', hParent⟩ :=
        hStepSubdiv W tris_W e₀ hValid hMem hSurf hTriv (Or.inl he₀_card) he₀_in
      let W' := zhRimSubdivMan W e₀
      let ι_W' : (Fin W'.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ) := ι_W.comp (rimSubdivIncl W.n e₀)
      let emb_W' : Fin V.n → Fin W'.n := Fin.castSucc ∘ emb_W
      let M_W' : Finset (Fin W'.n) := insert (Fin.last W.n) (M_W.image Fin.castSucc)
      let tris_W' := rimSubdivTris W.n tris_W e₀
      have hZW_img : Z₀.image emb_W' = Z_W.image Fin.castSucc := by
        dsimp only [Z_W, emb_W']
        exact Finset.image_image.symm
      have hDisj' : Disjoint (Z₀.image emb_W') M_W' := by
        rw [hZW_img, Finset.disjoint_left]
        intro x hx_Z hx_M
        rcases Finset.mem_image.mp hx_Z with ⟨u, hu_Z, rfl⟩
        rcases Finset.mem_insert.mp hx_M with hlast | hx_Mimg
        · exact Fin.castSucc_ne_last u hlast
        · rcases Finset.mem_image.mp hx_Mimg with ⟨v, hv_M, hvu⟩
          have huv : u = v := Fin.castSucc_injective W.n hvu.symm
          exact Finset.disjoint_left.mp hDisj hu_Z (huv ▸ hv_M)
      have hNoAllZ' : ∀ f' ∈ tris_W', ¬ (f' ⊆ Z₀.image emb_W') := by
        intro f' hf' hsub
        rw [hZW_img] at hsub
        rcases hParent f' hf' with
          ⟨f, hf_mem, _, rfl, _⟩ |
          ⟨f, _, c, hc_e0, he0_f, rfl, _⟩
        · refine hNoAllZ f hf_mem (fun x hx => ?_)
          have hx' : Fin.castSucc x ∈ Z_W.image Fin.castSucc :=
            hsub (Finset.mem_image_of_mem _ hx)
          rcases Finset.mem_image.mp hx' with ⟨y, hy, hyx⟩
          exact (Fin.castSucc_injective W.n hyx) ▸ hy
        · have hlast_in : Fin.last W.n ∈ f.image (rimSubst W.n c) := by
            refine Finset.mem_image.mpr ⟨c, he0_f hc_e0, ?_⟩
            simp [rimSubst]
          rcases Finset.mem_image.mp (hsub hlast_in) with ⟨y, _, hy⟩
          exact Fin.castSucc_ne_last y hy
      have hArc' : HasRimMidArcDecomp W'.n tris_W' (Z₀.image emb_W') M_W' := by
        rw [hZW_img]
        exact rim_subdiv_midvert_arc_invariant.2.1 W.n tris_W Z_W M_W e₀
          hSurf hDisj hArc he₀_edge ⟨a₀, ha₀_e, b₀, hb₀_e, ha₀_Z, hb₀_nZ, hb₀_nM⟩
      let B := badMixedEdges W.n tris_W Z_W M_W
      let B' := badMixedEdges W'.n tris_W' (Z₀.image emb_W') M_W'
      have hSub_bad : B' ⊆ (B.erase e₀).image (Finset.image Fin.castSucc) := by
        intro e' he'
        have he'_filt := Finset.mem_filter.mp he'
        rcases (Finset.mem_filter.mp he'_filt.1).2 with ⟨he'_card, f', hf'_mem, he'_f'⟩
        have he'_mix : ∃ a' ∈ e', ∃ b' ∈ e',
            a' ∈ Z₀.image emb_W' ∧ b' ∉ Z₀.image emb_W' ∧ b' ∉ M_W' :=
          @of_decide_eq_true _ (Classical.propDecidable _) he'_filt.2
        rcases he'_mix with ⟨a', ha'_e, b', hb'_e, ha'_Z, hb'_nZ, hb'_nM⟩
        rw [hZW_img] at ha'_Z hb'_nZ
        rcases Finset.mem_image.mp ha'_Z with ⟨a, ha_Z, rfl⟩
        have hb'_cases : b' = Fin.last W.n ∨ ∃ b : Fin W.n, b' = Fin.castSucc b :=
          Fin.lastCases (Or.inl rfl) (fun b => Or.inr ⟨b, rfl⟩) b'
        rcases hb'_cases with rfl | ⟨b, rfl⟩
        · exact absurd (Finset.mem_insert_self _ _) hb'_nM
        · have hb_nZ : b ∉ Z_W := fun hb => hb'_nZ (Finset.mem_image_of_mem _ hb)
          have hb_nM : b ∉ M_W := fun hb =>
            hb'_nM (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb))
          have hab_ne : a ≠ b := fun h => hb_nZ (h ▸ ha_Z)
          have hab'_ne : Fin.castSucc a ≠ Fin.castSucc b := fun h =>
            hab_ne (Fin.castSucc_injective W.n h)
          let e : Finset (Fin W.n) := {a, b}
          have he_card : e.card = 2 := Finset.card_pair hab_ne
          have he'_eq : e' = e.image Fin.castSucc := by
            have hsub_pair : ({Fin.castSucc a, Fin.castSucc b} : Finset (Fin W'.n)) ⊆ e' :=
              Finset.insert_subset_iff.mpr ⟨ha'_e, Finset.singleton_subset_iff.mpr hb'_e⟩
            have hpair_card : ({Fin.castSucc a, Fin.castSucc b} : Finset (Fin W'.n)).card = 2 :=
              Finset.card_pair hab'_ne
            have hEq_pair : ({Fin.castSucc a, Fin.castSucc b} : Finset (Fin W'.n)) = e' :=
              Finset.eq_of_subset_of_card_le hsub_pair (by omega)
            rw [← hEq_pair]
            ext x
            simp [e]
          have he_f_and_ne : (∃ f ∈ tris_W, e ⊆ f) ∧ e ≠ e₀ := by
            rw [he'_eq] at he'_f'
            rcases hParent f' hf'_mem with
              ⟨f, hf_mem, hnot_e0_f, rfl, _⟩ |
              ⟨f, hf_mem, c, hc_e0, he0_f, rfl, _⟩
            · have he_sub_f : e ⊆ f := by
                intro u hu
                have hu' : Fin.castSucc u ∈ f.image Fin.castSucc :=
                  he'_f' (Finset.mem_image_of_mem _ hu)
                rcases Finset.mem_image.mp hu' with ⟨v, hv, hvu⟩
                exact (Fin.castSucc_injective W.n hvu) ▸ hv
              exact ⟨⟨f, hf_mem, he_sub_f⟩, fun hEq => hnot_e0_f (hEq ▸ he_sub_f)⟩
            · have he_sub_and_not_c : ∀ u ∈ e, u ∈ f ∧ u ≠ c := by
                intro u hu
                have hu' : Fin.castSucc u ∈ f.image (rimSubst W.n c) :=
                  he'_f' (Finset.mem_image_of_mem _ hu)
                rcases Finset.mem_image.mp hu' with ⟨v, hv_f, hvu⟩
                by_cases hvc : v = c
                · subst hvc
                  simp only [rimSubst, ↓reduceIte] at hvu
                  exact absurd hvu.symm (Fin.castSucc_ne_last u)
                · simp only [rimSubst, hvc, ↓reduceIte] at hvu
                  have huv : v = u := Fin.castSucc_injective W.n hvu
                  exact ⟨huv ▸ hv_f, huv ▸ hvc⟩
              exact ⟨⟨f, hf_mem, fun u hu => (he_sub_and_not_c u hu).1⟩,
                fun hEq => (he_sub_and_not_c c (hEq.symm ▸ hc_e0)).2 rfl⟩
          have he_in_B : e ∈ B := by
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card, he_f_and_ne.1⟩
            · exact @decide_eq_true _ (Classical.propDecidable _)
                ⟨a, by simp [e], b, by simp [e], ha_Z, hb_nZ, hb_nM⟩
          exact Finset.mem_image.mpr
            ⟨e, Finset.mem_erase.mpr ⟨he_f_and_ne.2, he_in_B⟩, he'_eq.symm⟩
      have hc₂'_lt : B'.card < c₂ := by
        have h1 : B'.card ≤ ((B.erase e₀).image (Finset.image Fin.castSucc)).card :=
          Finset.card_le_card hSub_bad
        have h2 : ((B.erase e₀).image (Finset.image Fin.castSucc)).card ≤ (B.erase e₀).card :=
          Finset.card_image_le
        have h3 : (B.erase e₀).card < c₂ := by
          rw [← hc₂]
          exact Finset.card_erase_lt_of_mem he₀_bad
        omega
      refine ih B'.card hc₂'_lt W' ι_W' emb_W' M_W' tris_W' rfl
        ((Fin.castSucc_injective W.n).comp hEmb)
        hValid'
        (hIncTrans hInc_step hInc)
        (fun v => by
          change ι_W ((rimSubdivIncl W.n e₀) (Pi.single (Fin.castSucc (emb_W v)) 1)) = Pi.single v 1
          rw [hSingle_step (emb_W v), hSingle v])
        hMem' hSurf' hTriv' hDisj' hNoAllZ' ?_ hArc' ?_
      · intro s hs_card hs_sub hs_ex
        obtain ⟨f_W, hf_W, hs_fW⟩ := hPresS s hs_card hs_sub hs_ex
        let s' : Finset (Fin W.n) := s.image emb_W
        have hs'_Z : s' ⊆ Z_W := Finset.image_subset_image hs_sub
        have hs'_img : s.image emb_W' = s'.image Fin.castSucc := by
          dsimp only [s', emb_W']
          exact Finset.image_image.symm
        rw [hs'_img]
        by_cases he0_fW : e₀ ⊆ f_W
        · refine ⟨f_W.image (rimSubst W.n b₀), ?_, ?_⟩
          · dsimp only [tris_W', rimSubdivTris]
            rw [List.mem_flatMap]
            refine ⟨f_W, hf_W, ?_⟩
            simp only [he0_fW, ↓reduceIte, List.mem_map]
            exact ⟨b₀, (Finset.mem_sort (· ≤ ·)).mpr hb₀_e, rfl⟩
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx_s', rfl⟩
            have hxb : x ≠ b₀ := fun h => hb₀_nZ (h ▸ hs'_Z hx_s')
            refine Finset.mem_image.mpr ⟨x, hs_fW hx_s', ?_⟩
            simp [rimSubst, hxb]
        · refine ⟨f_W.image Fin.castSucc, ?_, Finset.image_subset_image hs_fW⟩
          dsimp only [tris_W', rimSubdivTris]
          rw [List.mem_flatMap]
          exact ⟨f_W, hf_W, by simp [he0_fW]⟩
      · intro f'_b hf'_bdry hf'_inter
        have hf'_mem : f'_b ∈ tris_W' := (hMem' f'_b).mpr hf'_bdry
        rw [hZW_img] at hf'_inter
        rcases hParent f'_b hf'_mem with
          ⟨f_b, hf_b_mem, hnot_e0, rfl, hImg_sub⟩ |
          ⟨f_b, hf_b_mem, c, hc_e0, he0_fb, rfl, hImg_sub⟩
        · rcases hf'_inter with ⟨y, hy⟩
          rcases Finset.mem_inter.mp hy with ⟨hy_fb, hy_ZM⟩
          rcases Finset.mem_image.mp hy_fb with ⟨u, hu_fb, rfl⟩
          have hu_ZM : u ∈ Z_W ∪ M_W := by
            rcases Finset.mem_union.mp hy_ZM with hy_Z | hy_M
            · rcases Finset.mem_image.mp hy_Z with ⟨u', hu'_Z, hu_eq⟩
              exact Finset.mem_union_left _ ((Fin.castSucc_injective W.n hu_eq.symm) ▸ hu'_Z)
            · rcases Finset.mem_insert.mp hy_M with hlast | hy_Mimg
              · exact absurd hlast (Fin.castSucc_ne_last u)
              · rcases Finset.mem_image.mp hy_Mimg with ⟨u', hu'_M, hu_eq⟩
                exact Finset.mem_union_right _ ((Fin.castSucc_injective W.n hu_eq.symm) ▸ hu'_M)
          obtain ⟨hf_old, hf_OB⟩ := hOldB f_b ((hMem f_b).mp hf_b_mem)
            ⟨u, Finset.mem_inter.mpr ⟨hu_fb, hu_ZM⟩⟩
          refine ⟨?_, hImg_sub.trans hf_OB⟩
          change f_b.image Fin.castSucc ∈ rimSubdivTris W.n W.oldBdry e₀
          rw [rimSubdivTris, List.mem_flatMap]
          exact ⟨f_b, hf_old, by simp [hnot_e0]⟩
        · have ha0_inter : (f_b ∩ (Z_W ∪ M_W)).Nonempty :=
            ⟨a₀, Finset.mem_inter.mpr ⟨he0_fb ha₀_e, Finset.mem_union_left _ ha₀_Z⟩⟩
          obtain ⟨hf_old, hf_OB⟩ := hOldB f_b ((hMem f_b).mp hf_b_mem) ha0_inter
          refine ⟨?_, hImg_sub.trans hf_OB⟩
          change f_b.image (rimSubst W.n c) ∈ rimSubdivTris W.n W.oldBdry e₀
          rw [rimSubdivTris, List.mem_flatMap]
          refine ⟨f_b, hf_old, ?_⟩
          simp only [he0_fb, ↓reduceIte, List.mem_map]
          exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_e0, rfl⟩
    · have hSep : ∀ f ∈ tris_W, ∀ a ∈ f, ∀ u ∈ f,
          a ∈ Z_W → u ∉ Z_W → u ∈ M_W := by
        intro f hf a ha_f u hu_f ha_Z hu_nZ
        by_contra hu_nM
        have hau_ne : a ≠ u := fun h => hu_nZ (h ▸ ha_Z)
        have he_edge : ({a, u} : Finset (Fin W.n)) ∈ surf2Edges W.n tris_W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hau_ne, f, hf, ?_⟩
          exact Finset.insert_subset_iff.mpr ⟨ha_f, Finset.singleton_subset_iff.mpr hu_f⟩
        have he_bad : ({a, u} : Finset (Fin W.n)) ∈ badMixedEdges W.n tris_W Z_W M_W :=
          Finset.mem_filter.mpr ⟨he_edge,
            @decide_eq_true _ (Classical.propDecidable _)
              ⟨a, by simp, u, by simp, ha_Z, hu_nZ, hu_nM⟩⟩
        exact hBadNe ⟨{a, u}, he_bad⟩
      have hMidProps :=
        rim_subdiv_midvert_arc_invariant.2.2 W.n tris_W Z_W M_W hSurf hDisj hArc hSep
      exact ⟨W, ι_W, emb_W, M_W, tris_W,
        hEmb, hValid, hInc, hSingle, hMem, hSurf, hTriv,
        hDisj, hNoAllZ, hPresS, hSep, hMidProps, hOldB⟩
  exact hPhase2 _ V₁ ι₁ emb₁ ∅ tris₁ rfl hEmb₁ hValid₁ hInc₁ hSingle₁
    hMem₁ hSurf₁ hTriv₁ (Finset.disjoint_empty_right _) hNoAllZ₁ hPresS₁
    (rim_subdiv_midvert_arc_invariant.1 V₁.n tris₁ (Z₀.image emb₁))
    (fun f_b hfb hinter => hOldB₁ f_b hfb (by simpa using hinter))


theorem zh_essential_bdry_cap_disk_extraction : CombDisk2SquareParamProp →
    ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (m : ℕ) (V : ZHLoopMan3 N_base) (f_V : GridVert m → Fin V.n)
      (tris_bdry : List (Finset (Fin V.n))),
      IsOpen O_B →
      IsValidZHLoopMan3 M_carr M_bdry V →
      IsValidZHGridDiskMap O_B M_bdry m V f_V →
      (∀ f : Finset (Fin V.n), f ∈ tris_bdry ↔ V.isBdryFace f) →
      IsClosedCombSurf2 V.n tris_bdry →
      HasTrivialSurf2ZMod2H1 V.n tris_bdry →
      ∃ (K : ZHLoopMan3 N_base) (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
        (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n)),
        IsValidZHLoopMan3 M_carr M_bdry K ∧
        IsZHSubmanifoldInclusion K V ι_K ∧
        (∀ f ∈ tris_D, K.isBdryFace f) ∧
        IsCombDisk2 K.n tris_D ∧
        IsBdryCycleWalk2 K.n tris_D cyc_D ∧
        (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → (∃ v ∈ cyc_D, v ∈ f_b) →
          f_b ∈ K.oldBdry ∧ K.baseMap '' (simplexCarrier K.n f_b) ⊆ O_B) ∧
        ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
          (fun t => K.baseMap (polyCycleLoop cyc_D t)) :=
by
  intro hDiskParam N_base M_carr M_bdry O_B m V f_V tris_bdry
    _hOpen_OB hValid_V hDisk_V hMem_V hSurf_V hTriv_V
  
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOldBdry_V⟩ := id hValid_V
  obtain ⟨hm, _, hVertOld, hHorizOld, hVertEdgeOld, hFaceOB, hEssGrid_V⟩ := hDisk_V
  let bdryGridVerts : Finset (GridVert m) :=
    Finset.univ.filter (fun u : GridVert m =>
      u.1.val = 0 ∨ u.1.val = 2 * m ∨ u.2.val = 0 ∨ u.2.val = 2 * m)
  let Z₀ : Finset (Fin V.n) := bdryGridVerts.image f_V
  have hMemZ₀ : ∀ v : Fin V.n, v ∈ Z₀ ↔ ∃ u : GridVert m, isGridBdryVert m u ∧ f_V u = v := by
    intro v
    simp only [Z₀, bdryGridVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, isGridBdryVert]
  have hInZ₀ : ∀ u : GridVert m, isGridBdryVert m u → f_V u ∈ Z₀ :=
    fun u hu => (hMemZ₀ (f_V u)).mpr ⟨u, hu, rfl⟩
  let u₀0 : GridVert m := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let γ_bot : Fin (2 * m + 1) → GridVert m := fun r => (r, ⟨0, by omega⟩)
  let γ_top : Fin (2 * m + 1) → GridVert m := fun r => (r, ⟨2 * m, by omega⟩)
  let γ_left : Fin (2 * m + 1) → GridVert m := fun r => (⟨0, by omega⟩, r)
  let γ_right : Fin (2 * m + 1) → GridVert m := fun r => (⟨2 * m, by omega⟩, r)
  have hBdry_bot : ∀ r : Fin (2 * m + 1), isGridBdryVert m (γ_bot r) :=
    fun _ => Or.inr (Or.inr (Or.inl rfl))
  have hBdry_top : ∀ r : Fin (2 * m + 1), isGridBdryVert m (γ_top r) :=
    fun _ => Or.inr (Or.inr (Or.inr rfl))
  have hBdry_left : ∀ r : Fin (2 * m + 1), isGridBdryVert m (γ_left r) :=
    fun _ => Or.inl rfl
  have hBdry_right : ∀ r : Fin (2 * m + 1), isGridBdryVert m (γ_right r) :=
    fun _ => Or.inr (Or.inl rfl)
  let sideStep : (Fin (2 * m + 1) → GridVert m) → Fin (2 * m) → Finset (Fin V.n) :=
    fun γ k => {f_V (γ ⟨k.val, by omega⟩), f_V (γ ⟨k.val + 1, by omega⟩)}
  let rawEdges : List (Finset (Fin V.n)) :=
    (List.finRange (2 * m)).map (sideStep γ_bot) ++
    (List.finRange (2 * m)).map (sideStep γ_top) ++
    (List.finRange (2 * m)).map (sideStep γ_left) ++
    (List.finRange (2 * m)).map (sideStep γ_right)
  let Z_edges : List (Finset (Fin V.n)) :=
    rawEdges.filter (fun e => decide (e.card = 2))
  have hPairSubZ₀ : ∀ (γ : Fin (2 * m + 1) → GridVert m),
      (∀ r : Fin (2 * m + 1), isGridBdryVert m (γ r)) →
      ∀ k : Fin (2 * m), sideStep γ k ⊆ Z₀ := by
    intro γ hγ k v hv
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact hInZ₀ _ (hγ _)
    · rw [Finset.mem_singleton.mp hv1]
      exact hInZ₀ _ (hγ _)
  have hBotTri : ∀ k : Fin (2 * m),
      sideStep γ_bot k ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, sideStep γ_bot k ⊆ f := by
    intro k
    refine ⟨hPairSubZ₀ γ_bot hBdry_bot k, ?_⟩
    obtain ⟨f_b, hf_old, hsub⟩ := (hHorizOld k.val (by omega)).1
    exact ⟨f_b, (hMem_V f_b).mpr (hOldBdry_V f_b hf_old).1, hsub⟩
  have hTopTri : ∀ k : Fin (2 * m),
      sideStep γ_top k ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, sideStep γ_top k ⊆ f := by
    intro k
    refine ⟨hPairSubZ₀ γ_top hBdry_top k, ?_⟩
    obtain ⟨f_b, hf_old, hsub⟩ := (hHorizOld k.val (by omega)).2
    exact ⟨f_b, (hMem_V f_b).mpr (hOldBdry_V f_b hf_old).1, hsub⟩
  have hLeftTri : ∀ k : Fin (2 * m),
      sideStep γ_left k ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, sideStep γ_left k ⊆ f := by
    intro k
    refine ⟨hPairSubZ₀ γ_left hBdry_left k, ?_⟩
    obtain ⟨f_b, hf_old, hsub⟩ := (hVertEdgeOld k.val (by omega)).1
    exact ⟨f_b, (hMem_V f_b).mpr (hOldBdry_V f_b hf_old).1, hsub⟩
  have hRightTri : ∀ k : Fin (2 * m),
      sideStep γ_right k ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, sideStep γ_right k ⊆ f := by
    intro k
    refine ⟨hPairSubZ₀ γ_right hBdry_right k, ?_⟩
    obtain ⟨f_b, hf_old, hsub⟩ := (hVertEdgeOld k.val (by omega)).2
    exact ⟨f_b, (hMem_V f_b).mpr (hOldBdry_V f_b hf_old).1, hsub⟩
  have hZ0_ne : Z₀.Nonempty := ⟨f_V u₀0, hInZ₀ u₀0 (Or.inl rfl)⟩
  have hZ0_sub : Z₀ ⊆ surf2Verts V.n tris_bdry := by
    intro v hv
    rcases (hMemZ₀ v).mp hv with ⟨u, hb_u, rfl⟩
    obtain ⟨f_b, hf_old, hv_fb⟩ := hVertOld u hb_u
    rw [surf2Verts, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, f_b, (hMem_V f_b).mpr (hOldBdry_V f_b hf_old).1, hv_fb⟩
  have hZ_edges : ∀ e ∈ Z_edges, e.card = 2 ∧ e ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, e ⊆ f := by
    intro e he
    rcases List.mem_filter.mp he with ⟨he_raw, hcard_dec⟩
    refine ⟨of_decide_eq_true hcard_dec, ?_⟩
    dsimp only [rawEdges] at he_raw
    rcases List.mem_append.mp he_raw with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨k, _, rfl⟩
          exact hBotTri k
        · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
          exact hTopTri k
      · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
        exact hLeftTri k
    · rcases List.mem_map.mp h4 with ⟨k, _, rfl⟩
      exact hRightTri k
  have hZ_oldB : ∀ f_b : Finset (Fin V.n), V.isBdryFace f_b → (f_b ∩ Z₀).Nonempty →
      f_b ∈ V.oldBdry ∧ V.baseMap '' (simplexCarrier V.n f_b) ⊆ O_B := by
    rintro f_b hf_b ⟨v, hv⟩
    rcases Finset.mem_inter.mp hv with ⟨hv_fb, hv_Z₀⟩
    rcases (hMemZ₀ v).mp hv_Z₀ with ⟨u, hb_u, rfl⟩
    exact hFaceOB f_b hf_b ⟨u, hb_u, hv_fb⟩
  let R_conn : Fin V.n → Fin V.n → Prop :=
    Relation.ReflTransGen (fun a b => ∃ c ∈ Z_edges, a ∈ c ∧ b ∈ c)
  have hR_symm : ∀ {a b : Fin V.n}, R_conn a b → R_conn b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨c, hc, hx, hy⟩
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨c, hc, hy, hx⟩) ih
  have hRawStep : ∀ {a b : Fin V.n}, ({a, b} : Finset (Fin V.n)) ∈ rawEdges → R_conn a b := by
    intro a b hmem
    by_cases hab : a = b
    · subst hab
      exact Relation.ReflTransGen.refl
    · have hcard : ({a, b} : Finset (Fin V.n)).card = 2 := Finset.card_pair hab
      have hz : ({a, b} : Finset (Fin V.n)) ∈ Z_edges :=
        List.mem_filter.mpr ⟨hmem, decide_eq_true hcard⟩
      exact Relation.ReflTransGen.single ⟨{a, b}, hz, by simp, by simp⟩
  have hChain : ∀ (γ : Fin (2 * m + 1) → GridVert m),
      (∀ k : Fin (2 * m), sideStep γ k ∈ rawEdges) →
      ∀ (n : ℕ) (hn : n < 2 * m + 1),
        R_conn (f_V (γ ⟨0, by omega⟩)) (f_V (γ ⟨n, hn⟩)) := by
    intro γ hγ n
    induction n with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro hn1
      have hn0 : n < 2 * m := by omega
      exact Relation.ReflTransGen.trans (ih (by omega)) (hRawStep (hγ ⟨n, hn0⟩))
  have hBotRaw : ∀ k : Fin (2 * m), sideStep γ_bot k ∈ rawEdges := by
    intro k
    simp only [rawEdges, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map_of_mem (List.mem_finRange k))))
  have hTopRaw : ∀ k : Fin (2 * m), sideStep γ_top k ∈ rawEdges := by
    intro k
    simp only [rawEdges, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem (List.mem_finRange k))))
  have hLeftRaw : ∀ k : Fin (2 * m), sideStep γ_left k ∈ rawEdges := by
    intro k
    simp only [rawEdges, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map_of_mem (List.mem_finRange k)))
  have hRightRaw : ∀ k : Fin (2 * m), sideStep γ_right k ∈ rawEdges := by
    intro k
    simp only [rawEdges, List.mem_append]
    exact Or.inr (List.mem_map_of_mem (List.mem_finRange k))
  have hConn_bot : ∀ r : Fin (2 * m + 1), R_conn (f_V u₀0) (f_V (γ_bot r)) :=
    fun r => hChain γ_bot hBotRaw r.val r.isLt
  have hConn_left : ∀ r : Fin (2 * m + 1), R_conn (f_V u₀0) (f_V (γ_left r)) :=
    fun r => hChain γ_left hLeftRaw r.val r.isLt
  have hConn_2m0 : R_conn (f_V u₀0) (f_V (⟨2 * m, by omega⟩, ⟨0, by omega⟩)) :=
    hConn_bot ⟨2 * m, by omega⟩
  have hConn_02m : R_conn (f_V u₀0) (f_V (⟨0, by omega⟩, ⟨2 * m, by omega⟩)) :=
    hConn_left ⟨2 * m, by omega⟩
  have hConn_top : ∀ r : Fin (2 * m + 1), R_conn (f_V u₀0) (f_V (γ_top r)) :=
    fun r => Relation.ReflTransGen.trans hConn_02m (hChain γ_top hTopRaw r.val r.isLt)
  have hConn_right : ∀ r : Fin (2 * m + 1), R_conn (f_V u₀0) (f_V (γ_right r)) :=
    fun r => Relation.ReflTransGen.trans hConn_2m0 (hChain γ_right hRightRaw r.val r.isLt)
  have hToBase : ∀ u : GridVert m, isGridBdryVert m u → R_conn (f_V u₀0) (f_V u) := by
    intro u hb
    rcases hb with hx0 | hx2m | hy0 | hy2m
    · have hu : u = γ_left u.2 := Prod.ext (Fin.ext hx0) rfl
      rw [hu]; exact hConn_left u.2
    · have hu : u = γ_right u.2 := Prod.ext (Fin.ext hx2m) rfl
      rw [hu]; exact hConn_right u.2
    · have hu : u = γ_bot u.1 := Prod.ext rfl (Fin.ext hy0)
      rw [hu]; exact hConn_bot u.1
    · have hu : u = γ_top u.1 := Prod.ext rfl (Fin.ext hy2m)
      rw [hu]; exact hConn_top u.1
  have hZ_conn : IsSimpleGraphConn Z₀ Z_edges := by
    refine ⟨hZ0_ne, ?_⟩
    intro v₁ hv₁ v₂ hv₂
    rcases (hMemZ₀ v₁).mp hv₁ with ⟨u₁, hb₁, rfl⟩
    rcases (hMemZ₀ v₂).mp hv₂ with ⟨u₂, hb₂, rfl⟩
    exact Relation.ReflTransGen.trans (hR_symm (hToBase u₁ hb₁)) (hToBase u₂ hb₂)
  
  let p_perim : ℝ → ℝ × ℝ := fun t => sqPerimParam 1 (8 * t)
  have hPerim01 : p_perim 0 = p_perim 1 := by
    dsimp only [p_perim]
    unfold sqPerimParam
    norm_num
  have hPerim_u : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (8 * t) - (8 * (1 : ℝ)) * (Int.floor ((8 * t) / (8 * (1 : ℝ))) : ℝ) = 8 * t := by
    intro t ht0 ht1
    have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
    rw [hdiv]
    have hfl : Int.floor t = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨ht0, ht1⟩
    rw [hfl]
    ring
  have hPerim_q1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), p_perim t = (1, -1 + 8 * t) := by
    rintro t ⟨ht0, ht14⟩
    dsimp only [p_perim]
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hr, ↓reduceIte]
    rw [hPerim_u t ht0 (by linarith)]
    rcases lt_or_eq_of_le ht14 with hlt | rfl
    · have hu2 : 8 * t < 2 * (1 : ℝ) := by linarith
      simp only [hu2, ↓reduceIte]
    · norm_num
  have hPerim_q2 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), p_perim t = (3 - 8 * t, 1) := by
    rintro t ⟨ht14, ht12⟩
    dsimp only [p_perim]
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hr, ↓reduceIte]
    rw [hPerim_u t (by linarith) (by linarith)]
    have hnu2 : ¬ (8 * t < 2 * (1 : ℝ)) := by linarith
    rcases lt_or_eq_of_le ht12 with hlt | rfl
    · have hu4 : 8 * t < 4 * (1 : ℝ) := by linarith
      simp only [hnu2, hu4, ↓reduceIte]
      norm_num
    · norm_num
  have hPerim_q3 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), p_perim t = (-1, 5 - 8 * t) := by
    rintro t ⟨ht12, ht34⟩
    dsimp only [p_perim]
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hr, ↓reduceIte]
    rw [hPerim_u t (by linarith) (by linarith)]
    have hnu2 : ¬ (8 * t < 2 * (1 : ℝ)) := by linarith
    have hnu4 : ¬ (8 * t < 4 * (1 : ℝ)) := by linarith
    rcases lt_or_eq_of_le ht34 with hlt | rfl
    · have hu6 : 8 * t < 6 * (1 : ℝ) := by linarith
      simp only [hnu2, hnu4, hu6, ↓reduceIte]
      norm_num
    · norm_num
  have hPerim_q4 : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, p_perim t = (-7 + 8 * t, -1) := by
    rintro t ⟨ht34, ht1⟩
    rcases lt_or_eq_of_le ht1 with hlt | rfl
    · dsimp only [p_perim]
      unfold sqPerimParam
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [hr, ↓reduceIte]
      rw [hPerim_u t (by linarith) hlt]
      have hnu2 : ¬ (8 * t < 2 * (1 : ℝ)) := by linarith
      have hnu4 : ¬ (8 * t < 4 * (1 : ℝ)) := by linarith
      have hnu6 : ¬ (8 * t < 6 * (1 : ℝ)) := by linarith
      simp only [hnu2, hnu4, hnu6, ↓reduceIte]
      norm_num
    · dsimp only [p_perim]
      unfold sqPerimParam
      norm_num
  have hIccSplit : ∀ {a b c : ℝ}, a ≤ b → b ≤ c →
      Set.Icc a c = Set.Icc a b ∪ Set.Icc b c := by
    intro a b c hab hbc
    ext x
    simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨hxa, hxc⟩
      rcases le_total x b with hxb | hbx
      · exact Or.inl ⟨hxa, hxb⟩
      · exact Or.inr ⟨hbx, hxc⟩
    · rintro (⟨hxa, hxb⟩ | ⟨hbx, hxc⟩)
      · exact ⟨hxa, le_trans hxb hbc⟩
      · exact ⟨le_trans hab hbx, hxc⟩
  have hPerim_quarters : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∈ Set.Icc (0 : ℝ) (1 / 4) ∨ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∨
      t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) ∨ t ∈ Set.Icc (3 / 4 : ℝ) 1 := by
    rintro t ⟨ht0, ht1⟩
    rcases le_total t (1 / 4) with h1 | h1
    · exact Or.inl ⟨ht0, h1⟩
    · rcases le_total t (1 / 2) with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · rcases le_total t (3 / 4) with h3 | h3
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h3, ht1⟩))
  
  have hThreeSingle : ∀ {N : ℕ} (a b d : Fin N) (c₁ c₂ c₃ : ℝ),
      (fun k : Fin N =>
        (if k = a then c₁ else 0) + (if k = b then c₂ else 0) + (if k = d then c₃ else 0)) =
      c₁ • Pi.single a (1 : ℝ) + c₂ • Pi.single b (1 : ℝ) + c₃ • Pi.single d (1 : ℝ) := by
    intro N a b d c₁ c₂ c₃
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
  have hNat_all : ∀ (N_K : ℕ) (emb : Fin V.n → Fin N_K)
      (ι_K : (Fin N_K → ℝ) →ₗ[ℝ] (Fin V.n → ℝ)),
      (∀ v : Fin V.n, ι_K (Pi.single (emb v) (1 : ℝ)) = Pi.single v (1 : ℝ)) →
      ∀ p : ℝ × ℝ,
        ι_K (gridDiskBary m (emb ∘ f_V) p) = gridDiskBary m f_V p := by
    intro N_K emb ι_K hι_K p
    simp only [gridDiskBary, hm, ↓reduceDIte, Function.comp_apply]
    split_ifs
    · rw [hThreeSingle, map_add, map_add, map_smul, map_smul, map_smul,
        hι_K, hι_K, hι_K, ← hThreeSingle]
    · rw [hThreeSingle, map_add, map_add, map_smul, map_smul, map_smul,
        hι_K, hι_K, hι_K, ← hThreeSingle]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  let twoPtBary : ∀ {N : ℕ}, Fin N → Fin N → ℝ → (Fin N → ℝ) :=
    fun a b α k => (if k = a then 1 - α else 0) + (if k = b then α else 0)
  have hTwoPtCarrier : ∀ {N : ℕ} (a b : Fin N) (α : ℝ) (S : Finset (Fin N)),
      0 ≤ α → α ≤ 1 → a ∈ S → b ∈ S → twoPtBary a b α ∈ simplexCarrier N S := by
    intro N a b α S hα0 hα1 ha hb
    refine ⟨?_, ?_, ?_⟩
    · intro k
      dsimp only [twoPtBary]
      refine add_nonneg ?_ ?_
      · split_ifs <;> linarith
      · split_ifs <;> linarith
    · dsimp only [twoPtBary]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    · intro k hk
      dsimp only [twoPtBary]
      have hka : k ≠ a := fun h => hk (h ▸ ha)
      have hkb : k ≠ b := fun h => hk (h ▸ hb)
      simp only [hka, hkb, ↓reduceIte, add_zero]
  have hm2_cast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    have h1 : (2 * m - 1) + 1 = 2 * m := by omega
    have h2 : (((2 * m - 1) + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hClampBounds : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      let u : ℝ := (m : ℝ) * (z + 1)
      let i : ℕ := min (2 * m - 1) (Int.floor u).toNat
      0 ≤ u - (i : ℝ) ∧ u - (i : ℝ) ≤ 1 := by
    rintro z ⟨hz_lo, hz_hi⟩
    dsimp only
    let u : ℝ := (m : ℝ) * (z + 1)
    have hu0 : 0 ≤ u := mul_nonneg (le_of_lt hm_pos) (by linarith)
    have hu2m : u ≤ 2 * (m : ℝ) := by
      calc u = (m : ℝ) * (z + 1) := rfl
        _ ≤ (m : ℝ) * 2 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hm_pos)
        _ = 2 * (m : ℝ) := by ring
    have hfl0 : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
    have hfl_lt : Int.floor u < ((2 * m + 1 : ℕ) : ℤ) := by
      refine Int.floor_lt.mpr ?_
      push_cast
      linarith
    have htoNat_lt : (Int.floor u).toNat < 2 * m + 1 := by omega
    have htoNat_real : ((Int.floor u).toNat : ℝ) = (Int.floor u : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl0
    by_cases hle : (Int.floor u).toNat ≤ 2 * m - 1
    · have hmin : min (2 * m - 1) (Int.floor u).toNat = (Int.floor u).toNat := by omega
      rw [hmin, htoNat_real]
      exact ⟨by linarith [Int.floor_le u], by linarith [Int.lt_floor_add_one u]⟩
    · have htoNat_eq : (Int.floor u).toNat = 2 * m := by omega
      have hmin : min (2 * m - 1) (Int.floor u).toNat = 2 * m - 1 := by omega
      have hfl_eq : (Int.floor u : ℝ) = 2 * (m : ℝ) := by
        rw [← htoNat_real, htoNat_eq]
        push_cast
        ring
      have hu_eq : u = 2 * (m : ℝ) := le_antisymm hu2m (by linarith [Int.floor_le u])
      rw [hmin, hm2_cast]
      change 0 ≤ u - (2 * (m : ℝ) - 1) ∧ u - (2 * (m : ℝ) - 1) ≤ 1
      rw [hu_eq]
      constructor <;> linarith
  have hClampNeg1 :
      min (2 * m - 1) (Int.floor ((m : ℝ) * ((-1 : ℝ) + 1))).toNat = 0 ∧
      (m : ℝ) * ((-1 : ℝ) + 1) -
        ((min (2 * m - 1) (Int.floor ((m : ℝ) * ((-1 : ℝ) + 1))).toNat : ℕ) : ℝ) = 0 := by
    have hu : (m : ℝ) * ((-1 : ℝ) + 1) = 0 := by ring
    rw [hu, Int.floor_zero, Int.toNat_zero]
    have hmin : min (2 * m - 1) 0 = 0 := by omega
    rw [hmin]
    norm_num
  have hClampPos1 :
      min (2 * m - 1) (Int.floor ((m : ℝ) * ((1 : ℝ) + 1))).toNat = 2 * m - 1 ∧
      (m : ℝ) * ((1 : ℝ) + 1) -
        ((min (2 * m - 1) (Int.floor ((m : ℝ) * ((1 : ℝ) + 1))).toNat : ℕ) : ℝ) = 1 := by
    have hu : (m : ℝ) * ((1 : ℝ) + 1) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
    have hfl : (Int.floor ((m : ℝ) * ((1 : ℝ) + 1))).toNat = 2 * m := by
      rw [hu, Int.floor_natCast, Int.toNat_natCast]
    have hmin : min (2 * m - 1) (Int.floor ((m : ℝ) * ((1 : ℝ) + 1))).toNat = 2 * m - 1 := by
      rw [hfl]; omega
    refine ⟨hmin, ?_⟩
    rw [hmin, hm2_cast, hu]
    push_cast
    ring
  let grid1DBary : ∀ {N : ℕ}, (Fin (2 * m + 1) → Fin N) → ℝ → (Fin N → ℝ) :=
    fun h z =>
      let u : ℝ := (m : ℝ) * (z + 1)
      let i : ℕ := min (2 * m - 1) (Int.floor u).toNat
      twoPtBary (h ⟨i, by omega⟩) (h ⟨i + 1, by omega⟩) (u - (i : ℝ))
  have hCont1D : ∀ {N : ℕ} (h : Fin (2 * m + 1) → Fin N),
      ContinuousOn (grid1DBary h) (Set.Icc (-1 : ℝ) 1) := by
    intro N h
    let L_seg : ∀ j : ℕ, j < 2 * m → ℝ → (Fin N → ℝ) := fun j _ z =>
      twoPtBary (h ⟨j, by omega⟩) (h ⟨j + 1, by omega⟩) ((m : ℝ) * (z + 1) - (j : ℝ))
    have hCont_seg : ∀ (j : ℕ) (hj : j < 2 * m), Continuous (L_seg j hj) := by
      intro j hj
      refine continuous_pi fun k => ?_
      dsimp only [L_seg, twoPtBary]
      refine Continuous.add ?_ ?_
      · by_cases h0 : k = h ⟨j, by omega⟩
        · simp only [h0, ↓reduceIte]
          exact continuous_const.sub
            ((continuous_const.mul (continuous_id.add continuous_const)).sub continuous_const)
        · simp only [h0, ↓reduceIte]
          exact continuous_const
      · by_cases h1 : k = h ⟨j + 1, by omega⟩
        · simp only [h1, ↓reduceIte]
          exact (continuous_const.mul (continuous_id.add continuous_const)).sub continuous_const
        · simp only [h1, ↓reduceIte]
          exact continuous_const
    have hEq_seg : ∀ (j : ℕ) (hj : j < 2 * m),
        Set.EqOn (grid1DBary h) (L_seg j hj)
          (Set.Icc (-1 + (j : ℝ) / (m : ℝ)) (-1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ))) := by
      intro j hj z ⟨hz_lo, hz_hi⟩
      let u : ℝ := (m : ℝ) * (z + 1)
      let i : ℕ := min (2 * m - 1) (Int.floor u).toNat
      have hz1_lo : (j : ℝ) / (m : ℝ) ≤ z + 1 := by linarith
      have hz1_hi : z + 1 ≤ ((j + 1 : ℕ) : ℝ) / (m : ℝ) := by linarith
      have hu_lo : (j : ℝ) ≤ u := by
        have h1 : (j : ℝ) ≤ (z + 1) * (m : ℝ) := (div_le_iff₀ hm_pos).mp hz1_lo
        dsimp only [u]; linarith
      have hu_hi : u ≤ ((j + 1 : ℕ) : ℝ) := by
        have h1 : (z + 1) * (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := (le_div_iff₀ hm_pos).mp hz1_hi
        dsimp only [u]; linarith
      have hj1_cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rcases lt_or_eq_of_le hu_hi with hu_lt | hu_eq
      · have hfl : Int.floor u = (j : ℤ) := by
          rw [Int.floor_eq_iff]
          refine ⟨by exact_mod_cast hu_lo, ?_⟩
          have hlt' : u < (j : ℝ) + 1 := by linarith
          exact_mod_cast hlt'
        have hi_eq : i = j := by
          dsimp only [i]; rw [hfl, Int.toNat_natCast]; omega
        have hf0 : (⟨i, by omega⟩ : Fin (2 * m + 1)) = ⟨j, by omega⟩ := Fin.ext hi_eq
        have hf1 : (⟨i + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨j + 1, by omega⟩ :=
          Fin.ext (congrArg (· + 1) hi_eq)
        change twoPtBary (h ⟨i, _⟩) (h ⟨i + 1, _⟩) (u - (i : ℝ)) =
          twoPtBary (h ⟨j, _⟩) (h ⟨j + 1, _⟩) (u - (j : ℝ))
        rw [hf0, hf1, hi_eq]
      · have hfl : (Int.floor u).toNat = j + 1 := by
          rw [hu_eq, Int.floor_natCast, Int.toNat_natCast]
        by_cases hj1 : j + 1 < 2 * m
        · have hi_eq : i = j + 1 := by dsimp only [i]; rw [hfl]; omega
          have hf0 : (⟨i, by omega⟩ : Fin (2 * m + 1)) = ⟨j + 1, by omega⟩ := Fin.ext hi_eq
          have hα0 : u - (i : ℝ) = 0 := by rw [hu_eq, hi_eq]; ring
          have hα1 : u - (j : ℝ) = 1 := by linarith
          change twoPtBary (h ⟨i, _⟩) (h ⟨i + 1, _⟩) (u - (i : ℝ)) =
            twoPtBary (h ⟨j, _⟩) (h ⟨j + 1, _⟩) (u - (j : ℝ))
          rw [hf0, hα0, hα1]
          funext k
          dsimp only [twoPtBary]
          simp only [sub_zero, sub_self, ite_self, add_zero, zero_add]
        · have hi_eq : i = j := by dsimp only [i]; rw [hfl]; omega
          have hf0 : (⟨i, by omega⟩ : Fin (2 * m + 1)) = ⟨j, by omega⟩ := Fin.ext hi_eq
          have hf1 : (⟨i + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨j + 1, by omega⟩ :=
            Fin.ext (congrArg (· + 1) hi_eq)
          change twoPtBary (h ⟨i, _⟩) (h ⟨i + 1, _⟩) (u - (i : ℝ)) =
            twoPtBary (h ⟨j, _⟩) (h ⟨j + 1, _⟩) (u - (j : ℝ))
          rw [hf0, hf1, hi_eq]
    have hPrefix : ∀ r : ℕ, r ≤ 2 * m →
        ContinuousOn (grid1DBary h) (Set.Icc (-1 : ℝ) (-1 + (r : ℝ) / (m : ℝ))) := by
      intro r
      induction r with
      | zero =>
        intro _
        have h0 : (-1 : ℝ) + ((0 : ℕ) : ℝ) / (m : ℝ) = -1 := by norm_num
        rw [h0, Set.Icc_self]
        exact continuousOn_singleton _ _
      | succ r ih =>
        intro hr1
        have hr : r < 2 * m := Nat.lt_of_succ_le hr1
        have hlo : (-1 : ℝ) ≤ -1 + (r : ℝ) / (m : ℝ) := by
          have : (0 : ℝ) ≤ (r : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg r) (le_of_lt hm_pos)
          linarith
        have hhi : -1 + (r : ℝ) / (m : ℝ) ≤ -1 + ((r + 1 : ℕ) : ℝ) / (m : ℝ) := by
          have : (r : ℝ) / (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (m : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hm_pos)
            exact_mod_cast Nat.le_succ r
          linarith
        rw [hIccSplit hlo hhi]
        exact (ih (Nat.le_of_lt hr)).union_of_isClosed
          ((hCont_seg r hr).continuousOn.congr (hEq_seg r hr))
          isClosed_Icc isClosed_Icc
    have hFull := hPrefix (2 * m) le_rfl
    have hEnd : (-1 : ℝ) + ((2 * m : ℕ) : ℝ) / (m : ℝ) = 1 := by
      have hdiv : ((2 * m : ℕ) : ℝ) / (m : ℝ) = 2 := by
        push_cast
        exact mul_div_cancel_right₀ 2 hm_ne
      linarith
    rwa [hEnd] at hFull
  have hSide_east : ∀ {N : ℕ} (g : GridVert m → Fin N) (z : ℝ),
      z ∈ Set.Icc (-1 : ℝ) 1 →
      gridDiskBary m g (1, z) = grid1DBary (g ∘ γ_right) z := by
    intro N g z hz
    let uy : ℝ := (m : ℝ) * (z + 1)
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let ty : ℝ := uy - (iy : ℝ)
    let ux : ℝ := (m : ℝ) * ((1 : ℝ) + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let tx : ℝ := ux - (ix : ℝ)
    obtain ⟨_hty0, hty1⟩ := hClampBounds z hz
    have hix : ix = 2 * m - 1 := hClampPos1.1
    have htx : tx = 1 := hClampPos1.2
    have hix1 : ix + 1 = 2 * m := by omega
    have hv10 : ((⟨ix + 1, by omega⟩, ⟨iy, by omega⟩) : GridVert m) = γ_right ⟨iy, by omega⟩ :=
      Prod.ext (Fin.ext hix1) rfl
    have hv11 : ((⟨ix + 1, by omega⟩, ⟨iy + 1, by omega⟩) : GridVert m) =
        γ_right ⟨iy + 1, by omega⟩ :=
      Prod.ext (Fin.ext hix1) rfl
    have hle : ty ≤ tx := by rw [htx]; exact hty1
    simp only [gridDiskBary, hm, ↓reduceDIte]
    change (if ty ≤ tx then _ else _) =
      twoPtBary (g (γ_right ⟨iy, _⟩)) (g (γ_right ⟨iy + 1, _⟩)) ty
    simp only [hle, ↓reduceIte]
    funext k
    dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
    rw [htx, hv10, hv11]
    simp only [sub_self, ite_self, zero_add]
  have hSide_north : ∀ {N : ℕ} (g : GridVert m → Fin N) (z : ℝ),
      z ∈ Set.Icc (-1 : ℝ) 1 →
      gridDiskBary m g (z, 1) = grid1DBary (g ∘ γ_top) z := by
    intro N g z hz
    let ux : ℝ := (m : ℝ) * (z + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let tx : ℝ := ux - (ix : ℝ)
    let uy : ℝ := (m : ℝ) * ((1 : ℝ) + 1)
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let ty : ℝ := uy - (iy : ℝ)
    obtain ⟨_htx0, htx1⟩ := hClampBounds z hz
    have hiy : iy = 2 * m - 1 := hClampPos1.1
    have hty : ty = 1 := hClampPos1.2
    have hiy1 : iy + 1 = 2 * m := by omega
    have hv01 : ((⟨ix, by omega⟩, ⟨iy + 1, by omega⟩) : GridVert m) = γ_top ⟨ix, by omega⟩ :=
      Prod.ext rfl (Fin.ext hiy1)
    have hv11 : ((⟨ix + 1, by omega⟩, ⟨iy + 1, by omega⟩) : GridVert m) =
        γ_top ⟨ix + 1, by omega⟩ :=
      Prod.ext rfl (Fin.ext hiy1)
    simp only [gridDiskBary, hm, ↓reduceDIte]
    change (if ty ≤ tx then _ else _) =
      twoPtBary (g (γ_top ⟨ix, _⟩)) (g (γ_top ⟨ix + 1, _⟩)) tx
    by_cases hle : ty ≤ tx
    · have htx_eq : tx = 1 := by linarith
      simp only [hle, ↓reduceIte]
      funext k
      dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
      rw [hty, htx_eq, hv11]
      simp only [sub_self, ite_self, zero_add]
    · simp only [hle, ↓reduceIte]
      funext k
      dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
      rw [hty, hv01, hv11]
      simp only [sub_self, ite_self, zero_add]
  have hSide_west : ∀ {N : ℕ} (g : GridVert m → Fin N) (z : ℝ),
      z ∈ Set.Icc (-1 : ℝ) 1 →
      gridDiskBary m g (-1, z) = grid1DBary (g ∘ γ_left) z := by
    intro N g z hz
    let ux : ℝ := (m : ℝ) * ((-1 : ℝ) + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let tx : ℝ := ux - (ix : ℝ)
    let uy : ℝ := (m : ℝ) * (z + 1)
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let ty : ℝ := uy - (iy : ℝ)
    obtain ⟨hty0, _hty1⟩ := hClampBounds z hz
    have hix : ix = 0 := hClampNeg1.1
    have htx : tx = 0 := hClampNeg1.2
    have hv00 : ((⟨ix, by omega⟩, ⟨iy, by omega⟩) : GridVert m) = γ_left ⟨iy, by omega⟩ :=
      Prod.ext (Fin.ext hix) rfl
    have hv01 : ((⟨ix, by omega⟩, ⟨iy + 1, by omega⟩) : GridVert m) =
        γ_left ⟨iy + 1, by omega⟩ :=
      Prod.ext (Fin.ext hix) rfl
    simp only [gridDiskBary, hm, ↓reduceDIte]
    change (if ty ≤ tx then _ else _) =
      twoPtBary (g (γ_left ⟨iy, _⟩)) (g (γ_left ⟨iy + 1, _⟩)) ty
    by_cases hle : ty ≤ tx
    · have hty_eq : ty = 0 := by linarith
      simp only [hle, ↓reduceIte]
      funext k
      dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
      rw [htx, hty_eq, hv00]
      simp only [sub_zero, sub_self, ite_self, add_zero]
    · simp only [hle, ↓reduceIte]
      funext k
      dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
      rw [htx, hv00, hv01]
      simp only [sub_zero, ite_self, add_zero]
  have hSide_south : ∀ {N : ℕ} (g : GridVert m → Fin N) (z : ℝ),
      z ∈ Set.Icc (-1 : ℝ) 1 →
      gridDiskBary m g (z, -1) = grid1DBary (g ∘ γ_bot) z := by
    intro N g z hz
    let ux : ℝ := (m : ℝ) * (z + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let tx : ℝ := ux - (ix : ℝ)
    let uy : ℝ := (m : ℝ) * ((-1 : ℝ) + 1)
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let ty : ℝ := uy - (iy : ℝ)
    obtain ⟨htx0, _htx1⟩ := hClampBounds z hz
    have hiy : iy = 0 := hClampNeg1.1
    have hty : ty = 0 := hClampNeg1.2
    have hv00 : ((⟨ix, by omega⟩, ⟨iy, by omega⟩) : GridVert m) = γ_bot ⟨ix, by omega⟩ :=
      Prod.ext rfl (Fin.ext hiy)
    have hv10 : ((⟨ix + 1, by omega⟩, ⟨iy, by omega⟩) : GridVert m) =
        γ_bot ⟨ix + 1, by omega⟩ :=
      Prod.ext rfl (Fin.ext hiy)
    have hle : ty ≤ tx := by rw [hty]; exact htx0
    simp only [gridDiskBary, hm, ↓reduceDIte]
    change (if ty ≤ tx then _ else _) =
      twoPtBary (g (γ_bot ⟨ix, _⟩)) (g (γ_bot ⟨ix + 1, _⟩)) tx
    simp only [hle, ↓reduceIte]
    funext k
    dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
    rw [hty, hv00, hv10]
    simp only [sub_zero, ite_self, add_zero]
  
  obtain ⟨K, ι_K, emb, midVerts, tris_K, hEmb_inj, hValid_K, hInc_K, hι_emb, hMem_K,
      hSurf_K, hTriv_K, hDisj_ZM, hNoAllZ, hPres_Z, hSep_M, hMid_props, hOldB_K⟩ :=
    zh_loop_man3_stellar_rim_band_subdivision N_base M_carr M_bdry O_B V tris_bdry Z₀
      hValid_V hMem_V hSurf_V hTriv_V hZ0_ne hZ0_sub hZ_oldB
  let Z_K : Finset (Fin K.n) := Z₀.image emb
  let Z_edges_K : List (Finset (Fin K.n)) := Z_edges.map (Finset.image emb)
  have hZK_sub : Z_K ⊆ surf2Verts K.n tris_K := by
    intro v' hv'
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    have hv_surf : v ∈ surf2Verts V.n tris_bdry := hZ0_sub hv
    rcases (Finset.mem_filter.mp hv_surf).2 with ⟨f₀, hf₀, hv_f₀⟩
    obtain ⟨f_K, hf_K, hs_fK⟩ := hPres_Z {v} (by simp)
      (Finset.singleton_subset_iff.mpr hv) ⟨f₀, hf₀, Finset.singleton_subset_iff.mpr hv_f₀⟩
    rw [surf2Verts, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, f_K, hf_K, hs_fK ?_⟩
    simp
  have hZK_conn : IsSimpleGraphConn Z_K Z_edges_K := by
    have hMapRel : ∀ {u v : Fin V.n},
        Relation.ReflTransGen (fun a b => ∃ c ∈ Z_edges, a ∈ c ∧ b ∈ c) u v →
        Relation.ReflTransGen (fun a b => ∃ c ∈ Z_edges_K, a ∈ c ∧ b ∈ c) (emb u) (emb v) := by
      intro u v hRel
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨e, he_mem, hb_e, hc_e⟩
        exact Relation.ReflTransGen.tail ih
          ⟨e.image emb, List.mem_map_of_mem he_mem,
            Finset.mem_image_of_mem emb hb_e, Finset.mem_image_of_mem emb hc_e⟩
    refine ⟨hZ0_ne.image emb, ?_⟩
    intro u' hu' v' hv'
    rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    exact hMapRel (hZ_conn.2 u hu v hv)
  have hZ_edges_K : ∀ e' ∈ Z_edges_K, e'.card = 2 ∧ e' ⊆ Z_K ∧ ∃ f_K ∈ tris_K, e' ⊆ f_K := by
    intro e' he'
    rcases List.mem_map.mp he' with ⟨e, he_mem, rfl⟩
    obtain ⟨he_card, he_sub, f₀, hf₀, he_f₀⟩ := hZ_edges e he_mem
    refine ⟨?_, Finset.image_subset_image he_sub, ?_⟩
    · rw [Finset.card_image_of_injective e hEmb_inj, he_card]
    · exact hPres_Z e (by omega) he_sub ⟨f₀, hf₀, he_f₀⟩
  obtain ⟨tris_Sig, tris_A, caps, tris_punc, cyc_punc, _hCaps_ne, hSig_sub, hA_sub, hA_pres,
      hCar_union, hCar_disj, hCar_inter, hCaps_disk, hDisk_punc, hWalk_punc,
      hPunc_sub_Sig, hA_sub_punc⟩ :=
    closed_surf2_f2_triv_cap_disks_and_puncture K.n tris_K Z_K midVerts Z_edges_K
      hSurf_K hTriv_K hDisj_ZM hZK_sub hZK_conn hZ_edges_K hNoAllZ hSep_M hMid_props
  
  let ℓ_K : ℝ → (Fin K.n → ℝ) := fun t => gridDiskBary m (emb ∘ f_V) (p_perim t)
  have hMaps_q1 : Set.MapsTo (fun t : ℝ => -1 + 8 * t)
      (Set.Icc (0 : ℝ) (1 / 4)) (Set.Icc (-1 : ℝ) 1) :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hMaps_q2 : Set.MapsTo (fun t : ℝ => 3 - 8 * t)
      (Set.Icc (1 / 4 : ℝ) (1 / 2)) (Set.Icc (-1 : ℝ) 1) :=
    fun _ ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hMaps_q3 : Set.MapsTo (fun t : ℝ => 5 - 8 * t)
      (Set.Icc (1 / 2 : ℝ) (3 / 4)) (Set.Icc (-1 : ℝ) 1) :=
    fun _ ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hMaps_q4 : Set.MapsTo (fun t : ℝ => -7 + 8 * t)
      (Set.Icc (3 / 4 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hEq_q1 : Set.EqOn ℓ_K
      (fun t : ℝ => grid1DBary ((emb ∘ f_V) ∘ γ_right) (-1 + 8 * t))
      (Set.Icc (0 : ℝ) (1 / 4)) := by
    intro t ht
    dsimp only [ℓ_K]
    rw [hPerim_q1 t ht, hSide_east (emb ∘ f_V) (-1 + 8 * t) (hMaps_q1 ht)]
  have hEq_q2 : Set.EqOn ℓ_K
      (fun t : ℝ => grid1DBary ((emb ∘ f_V) ∘ γ_top) (3 - 8 * t))
      (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    intro t ht
    dsimp only [ℓ_K]
    rw [hPerim_q2 t ht, hSide_north (emb ∘ f_V) (3 - 8 * t) (hMaps_q2 ht)]
  have hEq_q3 : Set.EqOn ℓ_K
      (fun t : ℝ => grid1DBary ((emb ∘ f_V) ∘ γ_left) (5 - 8 * t))
      (Set.Icc (1 / 2 : ℝ) (3 / 4)) := by
    intro t ht
    dsimp only [ℓ_K]
    rw [hPerim_q3 t ht, hSide_west (emb ∘ f_V) (5 - 8 * t) (hMaps_q3 ht)]
  have hEq_q4 : Set.EqOn ℓ_K
      (fun t : ℝ => grid1DBary ((emb ∘ f_V) ∘ γ_bot) (-7 + 8 * t))
      (Set.Icc (3 / 4 : ℝ) 1) := by
    intro t ht
    dsimp only [ℓ_K]
    rw [hPerim_q4 t ht, hSide_south (emb ∘ f_V) (-7 + 8 * t) (hMaps_q4 ht)]
  have hCont_ℓK : ContinuousOn ℓ_K (Set.Icc (0 : ℝ) 1) := by
    have hc1 : ContinuousOn ℓ_K (Set.Icc (0 : ℝ) (1 / 4)) :=
      ((hCont1D ((emb ∘ f_V) ∘ γ_right)).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        hMaps_q1).congr hEq_q1
    have hc2 : ContinuousOn ℓ_K (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
      ((hCont1D ((emb ∘ f_V) ∘ γ_top)).comp
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        hMaps_q2).congr hEq_q2
    have hc3 : ContinuousOn ℓ_K (Set.Icc (1 / 2 : ℝ) (3 / 4)) :=
      ((hCont1D ((emb ∘ f_V) ∘ γ_left)).comp
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        hMaps_q3).congr hEq_q3
    have hc4 : ContinuousOn ℓ_K (Set.Icc (3 / 4 : ℝ) 1) :=
      ((hCont1D ((emb ∘ f_V) ∘ γ_bot)).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        hMaps_q4).congr hEq_q4
    have hc12 : ContinuousOn ℓ_K (Set.Icc (0 : ℝ) (1 / 2)) := by
      rw [hIccSplit (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hc34 : ContinuousOn ℓ_K (Set.Icc (1 / 2 : ℝ) 1) := by
      rw [hIccSplit (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)]
      exact hc3.union_of_isClosed hc4 isClosed_Icc isClosed_Icc
    rw [hIccSplit (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact hc12.union_of_isClosed hc34 isClosed_Icc isClosed_Icc
  have hPer_ℓK : ℓ_K 0 = ℓ_K 1 := congrArg (gridDiskBary m (emb ∘ f_V)) hPerim01
  have hSideSupp : ∀ (γ : Fin (2 * m + 1) → GridVert m),
      (∀ k : Fin (2 * m), sideStep γ k ⊆ Z₀ ∧ ∃ f₀ ∈ tris_bdry, sideStep γ k ⊆ f₀) →
      ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        ∃ s : Finset (Fin V.n),
          s.Nonempty ∧ s.card ≤ 2 ∧ s ⊆ Z₀ ∧ (∃ f₀ ∈ tris_bdry, s ⊆ f₀) ∧
          grid1DBary ((emb ∘ f_V) ∘ γ) z ∈ simplexCarrier K.n (s.image emb) := by
    intro γ hγ_tri z hz
    let u : ℝ := (m : ℝ) * (z + 1)
    let k : Fin (2 * m) := ⟨min (2 * m - 1) (Int.floor u).toNat, by omega⟩
    let s : Finset (Fin V.n) := sideStep γ k
    obtain ⟨hsubZ, htri⟩ := hγ_tri k
    obtain ⟨hα0, hα1⟩ := hClampBounds z hz
    refine ⟨s, Finset.insert_nonempty _ _, Finset.card_le_two, hsubZ, htri, ?_⟩
    exact hTwoPtCarrier
      (emb (f_V (γ ⟨k.val, by omega⟩)))
      (emb (f_V (γ ⟨k.val + 1, by omega⟩)))
      (u - (k.val : ℝ))
      (s.image emb)
      hα0 hα1
      (Finset.mem_image_of_mem emb (by simp [s, sideStep]))
      (Finset.mem_image_of_mem emb (by simp [s, sideStep]))
  have hSupp_ℓK : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ s : Finset (Fin V.n),
        s.Nonempty ∧ s.card ≤ 2 ∧ s ⊆ Z₀ ∧ (∃ f₀ ∈ tris_bdry, s ⊆ f₀) ∧
        ℓ_K t ∈ simplexCarrier K.n (s.image emb) := by
    intro t ht
    rcases hPerim_quarters t ht with hq | hq | hq | hq
    · rw [hEq_q1 hq]
      exact hSideSupp γ_right hRightTri (-1 + 8 * t) (hMaps_q1 hq)
    · rw [hEq_q2 hq]
      exact hSideSupp γ_top hTopTri (3 - 8 * t) (hMaps_q2 hq)
    · rw [hEq_q3 hq]
      exact hSideSupp γ_left hLeftTri (5 - 8 * t) (hMaps_q3 hq)
    · rw [hEq_q4 hq]
      exact hSideSupp γ_bot hBotTri (-7 + 8 * t) (hMaps_q4 hq)
  
  let L_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin N_base → ℝ) := {
    toFun := K.baseMap
    map_add' := fun x y => by
      ext j
      simp only [ZHLoopMan3.baseMap, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, add_mul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      ext j
      simp only [ZHLoopMan3.baseMap, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
  }
  have hCont_LK : Continuous L_K := L_K.continuous_of_finiteDimensional
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOldBdry_K⟩ := id hValid_K
  let Y : Set (Fin N_base → ℝ) := O_B ∩ M_bdry
  have hMaps_A : Set.MapsTo L_K (surf2Carrier K.n tris_A) Y := by
    rintro w ⟨f, hf_A, hw_f⟩
    obtain ⟨hf_Sig, hf_interZ⟩ := hA_sub f hf_A
    have hf_K : f ∈ tris_K := hSig_sub f hf_Sig
    have hf_bdry : K.isBdryFace f := (hMem_K f).mp hf_K
    have hf_interZM : (f ∩ (Z_K ∪ midVerts)).Nonempty := by
      rcases hf_interZ with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hx_f, hx_Z⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hx_f, Finset.mem_union_left _ hx_Z⟩⟩
    obtain ⟨hf_old, hf_OB⟩ := hOldB_K f hf_bdry hf_interZM
    have hf_bdryM : K.baseMap '' (simplexCarrier K.n f) ⊆ M_bdry :=
      (hOldBdry_K f hf_old).2
    exact ⟨hf_OB (Set.mem_image_of_mem _ hw_f), hf_bdryM (Set.mem_image_of_mem _ hw_f)⟩
  have hMaps_ℓK : Set.MapsTo ℓ_K (Set.Icc (0 : ℝ) 1) (surf2Carrier K.n tris_A) := by
    intro t ht
    obtain ⟨s, hs_ne, hs_card, hs_sub, ⟨f₀, hf₀, hs_f₀⟩, hℓ_mem⟩ := hSupp_ℓK t ht
    obtain ⟨f_K, hf_K, hs_fK⟩ := hPres_Z s hs_card hs_sub ⟨f₀, hf₀, hs_f₀⟩
    obtain ⟨f_A, hf_A, hs_fA⟩ := hA_pres (s.image emb) (hs_ne.image emb)
      (Finset.image_subset_image hs_sub) ⟨f_K, hf_K, hs_fK⟩
    refine ⟨f_A, hf_A, hℓ_mem.1, hℓ_mem.2.1, ?_⟩
    intro i hi_not_fA
    exact hℓ_mem.2.2 i (fun hi_s => hi_not_fA (hs_fA hi_s))
  have hEss_ℓK : ¬ IsZHNullhomotopicLoopIn Y (fun t => L_K (ℓ_K t)) := by
    have hLoopEq : (fun t : ℝ => L_K (ℓ_K t)) =
        (fun t : ℝ => V.baseMap (gridDiskBary m f_V (sqPerimParam 1 (8 * t)))) := by
      funext t
      change K.baseMap (ℓ_K t) = V.baseMap (gridDiskBary m f_V (p_perim t))
      rw [← hInc_K.2.2.1 (ℓ_K t), hNat_all K.n emb ι_K hι_emb (p_perim t)]
    rw [hLoopEq]
    exact hEssGrid_V
  have hExistsEssCap : ∃ dc ∈ caps, ¬ IsZHNullhomotopicLoopIn Y
      (fun t => L_K (polyCycleLoop dc.2 t)) := by
    classical
    have hFactor : ∀ {α β γ : Type} [TopologicalSpace α] [TopologicalSpace β]
        [TopologicalSpace γ] [T2Space β] {Q : Set α} {X : Set β}
        {q : α → β} {h : α → γ} {g : β → γ},
        IsCompact Q → IsClosed Q → q '' Q = X →
        ContinuousOn q Q → ContinuousOn h Q →
        (∀ z ∈ Q, g (q z) = h z) →
        ContinuousOn g X := by
      intro α β γ _ _ _ _ Q X q h g hCompQ hClosedQ hImg hq hh hEq
      rw [continuousOn_iff_isClosed]
      intro C hClosedC
      let K₀ : Set α := Q ∩ h ⁻¹' C
      have hClosedK₀ : IsClosed K₀ := hh.preimage_isClosed_of_isClosed hClosedQ hClosedC
      have hCompK₀ : IsCompact K₀ :=
        IsCompact.of_isClosed_subset hCompQ hClosedK₀ Set.inter_subset_left
      have hCompImg : IsCompact (q '' K₀) :=
        hCompK₀.image_of_continuousOn (hq.mono Set.inter_subset_left)
      refine ⟨q '' K₀, hCompImg.isClosed, ?_⟩
      ext x
      constructor
      · rintro ⟨hxC, hxX⟩
        have hxQ : x ∈ q '' Q := by rwa [hImg]
        rcases hxQ with ⟨z, hzQ, rfl⟩
        refine ⟨⟨z, ⟨hzQ, ?_⟩, rfl⟩, hxX⟩
        change h z ∈ C
        rw [← hEq z hzQ]
        exact hxC
      · rintro ⟨⟨z, ⟨hzQ, hhzC⟩, rfl⟩, hxX⟩
        refine ⟨?_, hxX⟩
        change g (q z) ∈ C
        rw [hEq z hzQ]
        exact hhzC
    have hClosedSimp : ∀ (N : ℕ) (f : Finset (Fin N)), IsClosed (simplexCarrier N f) := by
      intro N f
      have hEq : simplexCarrier N f =
          (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
          ({w : Fin N → ℝ | ∑ i : Fin N, w i = 1} ∩
           (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ f → w i = 0})) := by
        ext w
        simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [hEq]
      have h1 : IsClosed (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) :=
        isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin N → ℝ | ∑ i : Fin N, w i = 1} :=
        isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const
      have h3 : IsClosed (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ f → w i = 0}) := by
        refine isClosed_iInter fun i => ?_
        by_cases hi : i ∈ f
        · have hUniv : {w : Fin N → ℝ | i ∉ f → w i = 0} = Set.univ := by
            ext w; simp [hi]
          rw [hUniv]
          exact isClosed_univ
        · have hZero : {w : Fin N → ℝ | i ∉ f → w i = 0} = {w : Fin N → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hZero]
          exact isClosed_eq (continuous_apply i) continuous_const
      exact h1.inter (h2.inter h3)
    have hClosedSurf : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
        IsClosed (surf2Carrier N tris) := by
      intro N tris
      induction tris with
      | nil =>
        have hEmpty : surf2Carrier N [] = ∅ := by
          ext w; simp [surf2Carrier]
        rw [hEmpty]
        exact isClosed_empty
      | cons f fs ih =>
        have hCons : surf2Carrier N (f :: fs) = simplexCarrier N f ∪ surf2Carrier N fs := by
          ext w
          simp only [surf2Carrier, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · rintro ⟨g, rfl | hg, hw⟩
            · exact Or.inl hw
            · exact Or.inr ⟨g, hg, hw⟩
          · rintro (hw | ⟨g, hg, hw⟩)
            · exact ⟨f, Or.inl rfl, hw⟩
            · exact ⟨g, Or.inr hg, hw⟩
        rw [hCons]
        exact (hClosedSimp N f).union ih
    have hBdrySubSurf : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
        surf2BdryCarrier N tris ⊆ surf2Carrier N tris := by
      intro N tris w hw
      rcases hw with ⟨e, he_bdry, hw_e⟩
      have he_edge : e ∈ surf2Edges N tris := (Finset.mem_filter.mp he_bdry).1
      rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf_mem, he_sub⟩
      refine ⟨f, hf_mem, hw_e.1, hw_e.2.1, ?_⟩
      intro i hi_not_f
      exact hw_e.2.2 i (fun hi_e => hi_not_f (he_sub hi_e))
    have hCont_perim : ContinuousOn p_perim (Set.Icc (0 : ℝ) 1) := by
      have hc1 : ContinuousOn p_perim (Set.Icc (0 : ℝ) (1 / 4)) :=
        (continuous_const.prodMk
          (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.congr hPerim_q1
      have hc2 : ContinuousOn p_perim (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
          continuous_const).continuousOn.congr hPerim_q2
      have hc3 : ContinuousOn p_perim (Set.Icc (1 / 2 : ℝ) (3 / 4)) :=
        (continuous_const.prodMk
          (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.congr hPerim_q3
      have hc4 : ContinuousOn p_perim (Set.Icc (3 / 4 : ℝ) 1) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
          continuous_const).continuousOn.congr hPerim_q4
      have hc12 : ContinuousOn p_perim (Set.Icc (0 : ℝ) (1 / 2)) := by
        rw [hIccSplit (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
        exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
      have hc34 : ContinuousOn p_perim (Set.Icc (1 / 2 : ℝ) 1) := by
        rw [hIccSplit (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)]
        exact hc3.union_of_isClosed hc4 isClosed_Icc isClosed_Icc
      rw [hIccSplit (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact hc12.union_of_isClosed hc34 isClosed_Icc isClosed_Icc
    have hPerim_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        max (|(p_perim t).1|) (|(p_perim t).2|) = 1 := by
      intro t ht
      rcases hPerim_quarters t ht with hq | hq | hq | hq
      · rw [hPerim_q1 t hq]
        have habs : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
        simp only [abs_one, max_eq_left habs]
      · rw [hPerim_q2 t hq]
        have habs : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
        simp only [abs_one, max_eq_right habs]
      · rw [hPerim_q3 t hq]
        have habs : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
        have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
        rw [hneg1, max_eq_left habs]
      · rw [hPerim_q4 t hq]
        have habs : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
        have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
        rw [hneg1, max_eq_right habs]
    have hPerim_surj : ∀ y : ℝ × ℝ, max (|y.1|) (|y.2|) = 1 →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, p_perim t = y := by
      intro y hy
      have hy1_le : |y.1| ≤ 1 := by rw [← hy]; exact le_max_left _ _
      have hy2_le : |y.2| ≤ 1 := by rw [← hy]; exact le_max_right _ _
      rcases abs_le.mp hy1_le with ⟨hy1_lo, hy1_hi⟩
      rcases abs_le.mp hy2_le with ⟨hy2_lo, hy2_hi⟩
      have hmax_or : |y.1| = 1 ∨ |y.2| = 1 := by
        rcases max_choice (|y.1|) (|y.2|) with h | h <;> [left; right] <;> linarith
      rcases hmax_or with h1_abs | h2_abs
      · rcases eq_or_eq_neg_of_abs_eq h1_abs with hy1 | hy1
        · refine ⟨(y.2 + 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerim_q1 ((y.2 + 1) / 8) ⟨by linarith, by linarith⟩]
          ext
          · exact hy1.symm
          · dsimp only; ring
        · refine ⟨(5 - y.2) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerim_q3 ((5 - y.2) / 8) ⟨by linarith, by linarith⟩]
          ext
          · exact hy1.symm
          · dsimp only; ring
      · rcases eq_or_eq_neg_of_abs_eq h2_abs with hy2 | hy2
        · refine ⟨(3 - y.1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerim_q2 ((3 - y.1) / 8) ⟨by linarith, by linarith⟩]
          ext
          · dsimp only; ring
          · exact hy2.symm
        · refine ⟨(7 + y.1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerim_q4 ((7 + y.1) / 8) ⟨by linarith, by linarith⟩]
          ext
          · dsimp only; ring
          · exact hy2.symm
    have hPerim_inj : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        p_perim t₁ = p_perim t₂ → t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases hPerim_quarters t₁ ht₁ with hq₁ | hq₁ | hq₁ | hq₁ <;>
        rcases hPerim_quarters t₂ ht₂ with hq₂ | hq₂ | hq₂ | hq₂
      · rw [hPerim_q1 t₁ hq₁, hPerim_q1 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
      · rw [hPerim_q1 t₁ hq₁, hPerim_q2 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
      · rw [hPerim_q1 t₁ hq₁, hPerim_q3 t₂ hq₂, Prod.mk.injEq] at heq; linarith
      · rw [hPerim_q1 t₁ hq₁, hPerim_q4 t₂ hq₂, Prod.mk.injEq] at heq
        right; left; exact ⟨by linarith, by linarith⟩
      · rw [hPerim_q2 t₁ hq₁, hPerim_q1 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
      · rw [hPerim_q2 t₁ hq₁, hPerim_q2 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
      · rw [hPerim_q2 t₁ hq₁, hPerim_q3 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
      · rw [hPerim_q2 t₁ hq₁, hPerim_q4 t₂ hq₂, Prod.mk.injEq] at heq; linarith
      · rw [hPerim_q3 t₁ hq₁, hPerim_q1 t₂ hq₂, Prod.mk.injEq] at heq; linarith
      · rw [hPerim_q3 t₁ hq₁, hPerim_q2 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
      · rw [hPerim_q3 t₁ hq₁, hPerim_q3 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
      · rw [hPerim_q3 t₁ hq₁, hPerim_q4 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
      · rw [hPerim_q4 t₁ hq₁, hPerim_q1 t₂ hq₂, Prod.mk.injEq] at heq
        right; right; exact ⟨by linarith, by linarith⟩
      · rw [hPerim_q4 t₁ hq₁, hPerim_q2 t₂ hq₂, Prod.mk.injEq] at heq; linarith
      · rw [hPerim_q4 t₁ hq₁, hPerim_q3 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
      · rw [hPerim_q4 t₁ hq₁, hPerim_q4 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
    let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hCompQ : IsCompact Q_sq := isCompact_Icc.prod isCompact_Icc
    have hClosedQ : IsClosed Q_sq := isClosed_Icc.prod isClosed_Icc
    let rad : ℝ × ℝ → ℝ × ℝ :=
      fun z => ((1 - z.1) * (p_perim z.2).1, (1 - z.1) * (p_perim z.2).2)
    have hCont_rad : ContinuousOn rad Q_sq := by
      have h1s : ContinuousOn (fun z : ℝ × ℝ => 1 - z.1) Q_sq :=
        (continuous_const.sub continuous_fst).continuousOn
      have hp : ContinuousOn (fun z : ℝ × ℝ => p_perim z.2) Q_sq :=
        hCont_perim.comp continuous_snd.continuousOn (fun z hz => hz.2)
      exact (h1s.mul (continuous_fst.continuousOn.comp hp (Set.mapsTo_univ _ _))).prodMk
        (h1s.mul (continuous_snd.continuousOn.comp hp (Set.mapsTo_univ _ _)))
    have hRad_norm : ∀ z ∈ Q_sq, max (|(rad z).1|) (|(rad z).2|) = 1 - z.1 := by
      rintro ⟨s, t⟩ ⟨⟨_hs0, hs1⟩, ht⟩
      have h1s : 0 ≤ 1 - s := by linarith
      dsimp only [rad]
      rw [abs_mul, abs_mul, abs_of_nonneg h1s, ← mul_max_of_nonneg _ _ h1s,
        hPerim_norm t ht, mul_one]
    have hRad_maps : Set.MapsTo rad Q_sq (closedSquare2 1) := by
      intro z hz
      have hnorm := hRad_norm z hz
      have hle1 : 1 - z.1 ≤ 1 := by linarith [hz.1.1]
      exact ⟨le_trans (le_max_left _ _) (by linarith),
        le_trans (le_max_right _ _) (by linarith)⟩
    have hRad_img : rad '' Q_sq = closedSquare2 1 := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hRad_maps hz
      · intro hx
        let r : ℝ := max (|x.1|) (|x.2|)
        have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
        have hr1 : r ≤ 1 := max_le hx.1 hx.2
        rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
        · have hx1 : |x.1| ≤ 0 := by rw [hr_zero]; exact le_max_left _ _
          have hx2 : |x.2| ≤ 0 := by rw [hr_zero]; exact le_max_right _ _
          have hx_eq : x = (0, 0) := by
            ext
            · exact abs_eq_zero.mp (le_antisymm hx1 (abs_nonneg _))
            · exact abs_eq_zero.mp (le_antisymm hx2 (abs_nonneg _))
          refine ⟨(1, 0), ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
          rw [hx_eq]
          dsimp only [rad]
          simp
        · have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          let y : ℝ × ℝ := (x.1 / r, x.2 / r)
          have hy_norm : max (|y.1|) (|y.2|) = 1 := by
            dsimp only [y]
            rw [abs_div, abs_div, abs_of_pos hr_pos, div_eq_mul_inv, div_eq_mul_inv,
              ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hr_pos))]
            change r * r⁻¹ = 1
            exact mul_inv_cancel₀ hr_ne
          obtain ⟨t, ht, hpt⟩ := hPerim_surj y hy_norm
          refine ⟨(1 - r, t), ⟨⟨by linarith, by linarith⟩, ht⟩, ?_⟩
          dsimp only [rad]
          rw [hpt]
          dsimp only [y]
          have h1r : 1 - (1 - r) = r := by ring
          rw [h1r]
          ext <;> exact mul_div_cancel₀ _ hr_ne
    by_contra hNoEss_raw
    have hNoEss : ∀ dc ∈ caps, IsZHNullhomotopicLoopIn Y
        (fun t => L_K (polyCycleLoop dc.2 t)) :=
      fun dc hdc => Classical.not_not.mp (fun h => hNoEss_raw ⟨dc, hdc, h⟩)
    have hCapExt : ∀ i : Fin caps.length,
        ∃ G_i : (Fin K.n → ℝ) → (Fin N_base → ℝ),
          ContinuousOn G_i (surf2Carrier K.n caps[i].1) ∧
          Set.MapsTo G_i (surf2Carrier K.n caps[i].1) Y ∧
          (∀ w ∈ surf2BdryCarrier K.n caps[i].1, G_i w = L_K w) := by
      intro i
      let dc := caps[i]
      have hdc_mem : dc ∈ caps := List.getElem_mem i.isLt
      obtain ⟨_, hDisk_dc, hWalk_dc, _⟩ := hCaps_disk dc hdc_mem
      obtain ⟨_sqTris_dc, Φ, θ, _, hCont_Φ, hInj_Φ, hImg_Φ, _, hProp_Φ,
          hCont_θ, hθ0, hθ1, hMaps_θ, hEq_loop⟩ :=
        hDiskParam K.n dc.1 dc.2 hDisk_dc hWalk_dc
      obtain ⟨H, p₀, _hp₀, hCont_H, hMaps_H, hPer_H, hEnd_H⟩ := hNoEss dc hdc_mem
      let q_map : ℝ × ℝ → (Fin K.n → ℝ) := fun z => Φ (rad z)
      let H' : ℝ × ℝ → (Fin N_base → ℝ) := fun z => H (z.1, θ z.2)
      have hCont_q : ContinuousOn q_map Q_sq := hCont_Φ.comp hCont_rad hRad_maps
      have hImg_q : q_map '' Q_sq = surf2Carrier K.n dc.1 := by
        change (Φ ∘ rad) '' Q_sq = surf2Carrier K.n dc.1
        rw [Set.image_comp, hRad_img, hImg_Φ]
      have hCont_H' : ContinuousOn H' Q_sq := by
        have hSub : ContinuousOn (fun z : ℝ × ℝ => (z.1, θ z.2)) Q_sq :=
          continuous_fst.continuousOn.prodMk
            (hCont_θ.comp continuous_snd.continuousOn (fun z hz => hz.2))
        have hMapsSub : Set.MapsTo (fun z : ℝ × ℝ => (z.1, θ z.2)) Q_sq Q_sq :=
          fun z hz => ⟨hz.1, hMaps_θ z.2 hz.2⟩
        exact hCont_H.comp hSub hMapsSub
      have hCompat : ∀ z₁ ∈ Q_sq, ∀ z₂ ∈ Q_sq, q_map z₁ = q_map z₂ → H' z₁ = H' z₂ := by
        intro z₁ hz₁ z₂ hz₂ hq_eq
        have hrad_eq : rad z₁ = rad z₂ := hInj_Φ (hRad_maps hz₁) (hRad_maps hz₂) hq_eq
        have hnorm1 := hRad_norm z₁ hz₁
        have hnorm2 := hRad_norm z₂ hz₂
        rw [hrad_eq] at hnorm1
        have hs_eq : z₁.1 = z₂.1 := by linarith
        rcases eq_or_lt_of_le hz₁.1.2 with hs1 | hs_lt1
        · have hs2 : z₂.1 = 1 := hs_eq.symm.trans hs1
          dsimp only [H']
          rw [hs1, hs2, (hEnd_H (θ z₁.2) (hMaps_θ z₁.2 hz₁.2)).2,
            (hEnd_H (θ z₂.2) (hMaps_θ z₂.2 hz₂.2)).2]
        · have h1s_ne : 1 - z₁.1 ≠ 0 := by linarith
          have hp_eq : p_perim z₁.2 = p_perim z₂.2 := by
            dsimp only [rad] at hrad_eq
            rw [← hs_eq, Prod.mk.injEq] at hrad_eq
            ext
            · exact mul_left_cancel₀ h1s_ne hrad_eq.1
            · exact mul_left_cancel₀ h1s_ne hrad_eq.2
          rcases hPerim_inj z₁.2 hz₁.2 z₂.2 hz₂.2 hp_eq with ht_eq | ⟨ht10, ht21⟩ | ⟨ht11, ht20⟩
          · dsimp only [H']; rw [hs_eq, ht_eq]
          · dsimp only [H']; rw [hs_eq, ht10, ht21, hθ0, hθ1, hPer_H z₂.1 hz₂.1]
          · dsimp only [H']; rw [hs_eq, ht11, ht20, hθ1, hθ0, (hPer_H z₂.1 hz₂.1).symm]
      let G_i : (Fin K.n → ℝ) → (Fin N_base → ℝ) := fun w =>
        if hw : ∃ z ∈ Q_sq, q_map z = w then H' (Classical.choose hw) else 0
      have hG_eq : ∀ z ∈ Q_sq, G_i (q_map z) = H' z := by
        intro z hz
        have hex : ∃ z' ∈ Q_sq, q_map z' = q_map z := ⟨z, hz, rfl⟩
        dsimp only [G_i]
        simp only [hex, ↓reduceDIte]
        obtain ⟨hz', hqz'⟩ := Classical.choose_spec hex
        exact hCompat _ hz' z hz hqz'
      have hCont_Gi : ContinuousOn G_i (surf2Carrier K.n dc.1) :=
        hFactor hCompQ hClosedQ hImg_q hCont_q hCont_H' hG_eq
      have hMaps_Gi : Set.MapsTo G_i (surf2Carrier K.n dc.1) Y := by
        intro w hw
        rw [← hImg_q] at hw
        rcases hw with ⟨z, hz, rfl⟩
        rw [hG_eq z hz]
        exact hMaps_H z.1 hz.1 (θ z.2) (hMaps_θ z.2 hz.2)
      have hBdry_Gi : ∀ w ∈ surf2BdryCarrier K.n dc.1, G_i w = L_K w := by
        intro w hw_bdry
        have hw_car : w ∈ surf2Carrier K.n dc.1 := hBdrySubSurf K.n dc.1 hw_bdry
        rw [← hImg_q] at hw_car
        rcases hw_car with ⟨z, hz, rfl⟩
        have hmax1 : max (|(rad z).1|) (|(rad z).2|) = 1 :=
          (hProp_Φ (rad z) (hRad_maps hz)).mp hw_bdry
        rw [hRad_norm z hz] at hmax1
        have hs0 : z.1 = 0 := by linarith
        have hrad0 : rad z = sqPerimParam 1 (8 * z.2) := by
          dsimp only [rad, p_perim]; rw [hs0]; simp
        rw [hG_eq z hz]
        dsimp only [H', q_map]
        rw [hs0, (hEnd_H (θ z.2) (hMaps_θ z.2 hz.2)).1]
        dsimp only
        rw [hrad0, hEq_loop z.2 hz.2]
      exact ⟨G_i, hCont_Gi, hMaps_Gi, hBdry_Gi⟩
    let G_cap : Fin caps.length → (Fin K.n → ℝ) → (Fin N_base → ℝ) :=
      fun i => Classical.choose (hCapExt i)
    have hGcap_spec : ∀ i : Fin caps.length,
        ContinuousOn (G_cap i) (surf2Carrier K.n caps[i].1) ∧
        Set.MapsTo (G_cap i) (surf2Carrier K.n caps[i].1) Y ∧
        (∀ w ∈ surf2BdryCarrier K.n caps[i].1, G_cap i w = L_K w) :=
      fun i => Classical.choose_spec (hCapExt i)
    let G_all : (Fin K.n → ℝ) → (Fin N_base → ℝ) := fun w =>
      if w ∈ surf2Carrier K.n tris_A then L_K w
      else if h : ∃ i : Fin caps.length, w ∈ surf2Carrier K.n caps[i].1 then
        G_cap (Classical.choose h) w
      else 0
    have hEqOn_A : Set.EqOn G_all L_K (surf2Carrier K.n tris_A) := by
      intro w hw
      dsimp only [G_all]
      simp only [hw, ↓reduceIte]
    have hEqOn_cap : ∀ i : Fin caps.length,
        Set.EqOn G_all (G_cap i) (surf2Carrier K.n caps[i].1) := by
      intro i w hw
      dsimp only [G_all]
      by_cases hwA : w ∈ surf2Carrier K.n tris_A
      · simp only [hwA, ↓reduceIte]
        have hw_bdry : w ∈ surf2BdryCarrier K.n caps[i].1 :=
          hCar_inter caps[i] (List.getElem_mem i.isLt) ⟨hwA, hw⟩
        exact ((hGcap_spec i).2.2 w hw_bdry).symm
      · have hex : ∃ j : Fin caps.length, w ∈ surf2Carrier K.n caps[j].1 := ⟨i, hw⟩
        simp only [hwA, hex, ↓reduceIte, ↓reduceDIte]
        let j := Classical.choose hex
        have hj : w ∈ surf2Carrier K.n caps[j].1 := Classical.choose_spec hex
        have hji : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hCar_disj j i hne) hj hw
        change G_cap j w = G_cap i w
        rw [hji]
    let capPref : ℕ → Set (Fin K.n → ℝ) :=
      Nat.rec (surf2Carrier K.n tris_A) (fun k acc =>
        if hk : k < caps.length then acc ∪ surf2Carrier K.n caps[k].1 else acc)
    have hPrefProps : ∀ k : ℕ,
        IsClosed (capPref k) ∧
        ContinuousOn G_all (capPref k) ∧
        Set.MapsTo G_all (capPref k) Y := by
      intro k
      induction k with
      | zero =>
        refine ⟨hClosedSurf K.n tris_A, hCont_LK.continuousOn.congr hEqOn_A, ?_⟩
        intro w hw
        rw [hEqOn_A hw]
        exact hMaps_A hw
      | succ k ih =>
        dsimp only [capPref]
        by_cases hk : k < caps.length
        · simp only [hk, ↓reduceDIte]
          let idx : Fin caps.length := ⟨k, hk⟩
          have hClosed_k : IsClosed (surf2Carrier K.n caps[k].1) := hClosedSurf K.n caps[k].1
          have hCont_k : ContinuousOn G_all (surf2Carrier K.n caps[k].1) :=
            (hGcap_spec idx).1.congr (hEqOn_cap idx)
          refine ⟨ih.1.union hClosed_k,
            ih.2.1.union_of_isClosed hCont_k ih.1 hClosed_k, ?_⟩
          rintro w (hw_acc | hw_k)
          · exact ih.2.2 hw_acc
          · rw [hEqOn_cap idx hw_k]
            exact (hGcap_spec idx).2.1 hw_k
        · simp only [hk, ↓reduceDIte]
          exact ih
    have hPrefMono : ∀ {a b : ℕ}, a ≤ b → capPref a ⊆ capPref b := by
      intro a b hab
      induction hab with
      | refl => exact Set.Subset.rfl
      | @step m' _ ih =>
        refine ih.trans ?_
        dsimp only [capPref]
        by_cases hm' : m' < caps.length
        · simp only [hm', ↓reduceDIte]; exact Set.subset_union_left
        · simp only [hm', ↓reduceDIte]; exact Set.Subset.rfl
    have hSigma_sub_Pref : surf2Carrier K.n tris_Sig ⊆ capPref caps.length := by
      rw [hCar_union]
      rintro w (hwA | hwCaps)
      · exact hPrefMono (Nat.zero_le _) hwA
      · rw [Set.mem_iUnion₂] at hwCaps
        rcases hwCaps with ⟨dc, hdc_mem, hw_dc⟩
        rcases List.mem_iff_getElem.mp hdc_mem with ⟨k, hk, hget⟩
        have hw_succ : w ∈ capPref (k + 1) := by
          dsimp only [capPref]
          simp only [hk, ↓reduceDIte]
          right
          rwa [hget]
        exact hPrefMono hk hw_succ
    have hCont_Gall : ContinuousOn G_all (surf2Carrier K.n tris_Sig) :=
      (hPrefProps caps.length).2.1.mono hSigma_sub_Pref
    have hMaps_Gall : Set.MapsTo G_all (surf2Carrier K.n tris_Sig) Y :=
      (hPrefProps caps.length).2.2.mono_left hSigma_sub_Pref
    obtain ⟨_sqTris_P, Ψ, _θ_P, _, hCont_Ψ, hInj_Ψ, hImg_Ψ, _, _, _, _, _, _, _⟩ :=
      hDiskParam K.n tris_punc cyc_punc hDisk_punc hWalk_punc
    have hSqEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext p
      simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    have hCompSq : IsCompact (closedSquare2 1) := by
      rw [hSqEq]; exact isCompact_Icc.prod isCompact_Icc
    have hClosedSq : IsClosed (closedSquare2 1) := by
      rw [hSqEq]; exact isClosed_Icc.prod isClosed_Icc
    have hConvSq : Convex ℝ (closedSquare2 1) := by
      rw [hSqEq]; exact (convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)
    let Ψ_inv : (Fin K.n → ℝ) → ℝ × ℝ := fun w =>
      if hw : ∃ p ∈ closedSquare2 1, Ψ p = w then Classical.choose hw else (0, 0)
    have hΨ_left_inv : ∀ p ∈ closedSquare2 1, Ψ_inv (Ψ p) = p := by
      intro p hp
      have hex : ∃ p' ∈ closedSquare2 1, Ψ p' = Ψ p := ⟨p, hp, rfl⟩
      dsimp only [Ψ_inv]
      simp only [hex, ↓reduceDIte]
      obtain ⟨hp', hEq⟩ := Classical.choose_spec hex
      exact hInj_Ψ hp' hp hEq
    have hCont_Ψinv : ContinuousOn Ψ_inv (surf2Carrier K.n tris_punc) :=
      hFactor hCompSq hClosedSq hImg_Ψ hCont_Ψ continuousOn_id hΨ_left_inv
    have hΨ_right_inv : ∀ w ∈ surf2Carrier K.n tris_punc,
        Ψ_inv w ∈ closedSquare2 1 ∧ Ψ (Ψ_inv w) = w := by
      intro w hw
      rw [← hImg_Ψ] at hw
      rcases hw with ⟨p, hp, rfl⟩
      rw [hΨ_left_inv p hp]
      exact ⟨hp, rfl⟩
    let ℓ_sq : ℝ → ℝ × ℝ := fun t => Ψ_inv (ℓ_K t)
    have hMaps_ℓpunc : Set.MapsTo ℓ_K (Set.Icc (0 : ℝ) 1) (surf2Carrier K.n tris_punc) :=
      fun t ht => hA_sub_punc (hMaps_ℓK ht)
    have hCont_ℓsq : ContinuousOn ℓ_sq (Set.Icc (0 : ℝ) 1) :=
      hCont_Ψinv.comp hCont_ℓK hMaps_ℓpunc
    have hMaps_ℓsq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ℓ_sq t ∈ closedSquare2 1 :=
      fun t ht => (hΨ_right_inv (ℓ_K t) (hMaps_ℓpunc ht)).1
    have hRight_ℓsq : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ (ℓ_sq t) = ℓ_K t :=
      fun t ht => (hΨ_right_inv (ℓ_K t) (hMaps_ℓpunc ht)).2
    let H_lin : ℝ × ℝ → ℝ × ℝ := fun z => (1 - z.1) • ℓ_sq z.2 + z.1 • ℓ_sq 0
    have hCont_Hlin : ContinuousOn H_lin Q_sq :=
      (((continuous_const.sub continuous_fst).continuousOn).smul
        (hCont_ℓsq.comp continuous_snd.continuousOn (fun z hz => hz.2))).add
        (continuous_fst.continuousOn.smul continuousOn_const)
    have hMaps_Hlin : Set.MapsTo H_lin Q_sq (closedSquare2 1) := by
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      exact hConvSq (hMaps_ℓsq t ht) (hMaps_ℓsq 0 ⟨le_rfl, zero_le_one⟩)
        (by linarith) hs0 (by ring)
    have hMaps_Ψpunc : Set.MapsTo Ψ (closedSquare2 1) (surf2Carrier K.n tris_Sig) := by
      intro p hp
      apply hPunc_sub_Sig
      rw [← hImg_Ψ]
      exact Set.mem_image_of_mem Ψ hp
    let H_bad : ℝ × ℝ → (Fin N_base → ℝ) := fun z => G_all (Ψ (H_lin z))
    let p_bad : Fin N_base → ℝ := G_all (Ψ (ℓ_sq 0))
    have ht0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hp_bad : p_bad ∈ Y := by
      dsimp only [p_bad]
      rw [hRight_ℓsq 0 ht0_mem, hEqOn_A (hMaps_ℓK ht0_mem)]
      exact hMaps_A (hMaps_ℓK ht0_mem)
    have hCont_Hbad : ContinuousOn H_bad Q_sq :=
      hCont_Gall.comp (hCont_Ψ.comp hCont_Hlin hMaps_Hlin)
        (hMaps_Ψpunc.comp hMaps_Hlin)
    refine hEss_ℓK ⟨H_bad, p_bad, hp_bad, hCont_Hbad, ?_, ?_, ?_⟩
    · intro s hs t ht
      exact hMaps_Gall (hMaps_Ψpunc (hMaps_Hlin ⟨hs, ht⟩))
    · intro s _hs
      dsimp only [H_bad, H_lin, ℓ_sq]
      rw [hPer_ℓK]
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [H_bad, H_lin]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        rw [hRight_ℓsq t ht, hEqOn_A (hMaps_ℓK ht)]
      · dsimp only [H_bad, H_lin, p_bad]
        simp only [sub_self, zero_smul, one_smul, zero_add]
  obtain ⟨dc, hdc_mem, hEss_dc⟩ := hExistsEssCap
  obtain ⟨hdc_tris, hDisk_dc, hWalk_dc, hdc_mid⟩ := hCaps_disk dc hdc_mem
  refine ⟨K, ι_K, dc.1, dc.2, hValid_K, hInc_K, ?_, hDisk_dc, hWalk_dc, ?_, hEss_dc⟩
  · intro f hf
    exact (hMem_K f).mp (hdc_tris f hf)
  · rintro f_b hf_b ⟨v, hv_cyc, hv_fb⟩
    exact hOldB_K f_b hf_b
      ⟨v, Finset.mem_inter.mpr ⟨hv_fb, Finset.mem_union_right _ (hdc_mid v hv_cyc)⟩⟩


theorem zh_slice_tris_edges_and_bdry_spec : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (K : ZHLoopMan3 N_base) (tris_D : List (Finset (Fin K.n))),
      IsValidZHLoopMan3 M_carr M_bdry K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b →
        (∃ a ∈ sdIntVerts K.n tris_D, a ⊆ f_b) → f_b ∈ tris_D) →
      let K_c := zhSliceMan K
      let N_S := sliceN K_c tris_D
      let tris_S := sliceTris K_c tris_D
      (∀ e_S : Finset (Fin N_S),
        e_S ∈ surf2BdryEdges N_S tris_S ↔
          ∃ (σ₀ σ₁ f : Finset (Fin K.n)),
            f ∈ tris_D ∧
            σ₀ ∈ sdBdryVerts K.n tris_D ∧
            σ₀.card = 1 ∧ σ₁.card = 2 ∧
            σ₀ ⊂ σ₁ ∧ σ₁ ⊂ f ∧
            ((∃ (h₁ : (f, σ₀) ∈ sdMidpointFinset K_c tris_D)
                (h₂ : (f, σ₁) ∈ sdMidpointFinset K_c tris_D),
                σ₁ ∈ sdBdryVerts K.n tris_D ∧
                e_S = {sliceEquiv K_c tris_D ⟨(f, σ₀), h₁⟩,
                       sliceEquiv K_c tris_D ⟨(f, σ₁), h₂⟩}) ∨
             (∃ (h₁ : (σ₁, σ₀) ∈ sdMidpointFinset K_c tris_D)
                (h₂ : (f, σ₀) ∈ sdMidpointFinset K_c tris_D),
                σ₁ ∈ sdIntVerts K.n tris_D ∧
                e_S = {sliceEquiv K_c tris_D ⟨(σ₁, σ₀), h₁⟩,
                       sliceEquiv K_c tris_D ⟨(f, σ₀), h₂⟩}))) ∧
      tris_S ≠ [] ∧
      tris_S.Nodup ∧
      (∀ f ∈ tris_S, f.card = 3) ∧
      (∀ e ∈ surf2Edges N_S tris_S,
        (tris_S.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris_S.filter (fun f => decide (e ⊆ f))).length = 2) :=
by
  intro N_base M_carr M_bdry K tris_D hVal hFaces hDisk hIso K_c N_S tris_S
  
  let I₀ : Finset (Finset (Fin K.n)) := sdIntVerts K.n tris_D
  let pairOf : Fin N_S → Finset (Fin K.n) × Finset (Fin K.n) :=
    fun j => ((sliceEquiv K_c tris_D).symm j).val
  let mkMid : ∀ (a b : Finset (Fin K.n)), (a, b) ∈ sdMidpointFinset K_c tris_D → Fin N_S :=
    fun a b h => sliceEquiv K_c tris_D ⟨(a, b), h⟩
  have hTetNodup : (K.tets.map tetFinset).Nodup := hVal.2.1
  have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := hVal.2.2.1
  have hFace12 : ∀ f : Finset (Fin K.n), f.card = 3 → K.isSimplexOf f →
      (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
      (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2 := hVal.2.2.2.2.2.2.1
  have hBdryHasTet : ∀ g : Finset (Fin K.n), K.isBdryFace g → ∃ t ∈ K.tets, g ⊆ tetFinset t := by
    intro g hg
    have hlen := hg.2
    cases hL : K.tets.filter (fun t => decide (g ⊆ tetFinset t)) with
    | nil => rw [hL] at hlen; simp at hlen
    | cons t rest =>
      have ht : t ∈ K.tets.filter (fun t => decide (g ⊆ tetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht
      exact ⟨t, ht.1, of_decide_eq_true ht.2⟩
  have hPairInj : Function.Injective pairOf :=
    Subtype.val_injective.comp (sliceEquiv K_c tris_D).symm.injective
  have hPairMk : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K_c tris_D),
      pairOf (mkMid a b h) = (a, b) := by
    intro a b h
    dsimp only [pairOf, mkMid]
    rw [Equiv.symm_apply_apply]
  have hMkNe : ∀ {a₁ b₁ a₂ b₂ : Finset (Fin K.n)}
      (h₁ : (a₁, b₁) ∈ sdMidpointFinset K_c tris_D)
      (h₂ : (a₂, b₂) ∈ sdMidpointFinset K_c tris_D),
      (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → mkMid a₁ b₁ h₁ ≠ mkMid a₂ b₂ h₂ := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hne hEq
    have hp : (a₁, b₁) = (a₂, b₂) :=
      (hPairMk a₁ b₁ h₁).symm.trans ((congrArg pairOf hEq).trans (hPairMk a₂ b₂ h₂))
    exact hne.elim (fun ha => ha (congrArg Prod.fst hp)) (fun hb => hb (congrArg Prod.snd hp))
  have hMkPair : ∀ (j : Fin N_S) {a b : Finset (Fin K.n)},
      (pairOf j).1 = a → (pairOf j).2 = b →
      ∀ (h : (a, b) ∈ sdMidpointFinset K_c tris_D), mkMid a b h = j := by
    intro j a b ha hb h
    exact hPairInj ((hPairMk a b h).trans (Prod.ext ha.symm hb.symm))
  have hPairOpt : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K_c tris_D),
      slicePairOpt K_c tris_D a b = some (mkMid a b h) := by
    intro a b h
    simp only [slicePairOpt, mkMid, h, ↓reduceDIte]
  have hTriOpt : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Finset (Fin K.n))
      (h₁ : (a₁, b₁) ∈ sdMidpointFinset K_c tris_D)
      (h₂ : (a₂, b₂) ∈ sdMidpointFinset K_c tris_D)
      (h₃ : (a₃, b₃) ∈ sdMidpointFinset K_c tris_D),
      sliceTriOpt K_c tris_D (a₁, b₁) (a₂, b₂) (a₃, b₃) =
        [{mkMid a₁ b₁ h₁, mkMid a₂ b₂ h₂, mkMid a₃ b₃ h₃}] := by
    intro a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃
    dsimp only [sliceTriOpt]
    rw [hPairOpt a₁ b₁ h₁, hPairOpt a₂ b₂ h₂, hPairOpt a₃ b₃ h₃]
  have hMidMemIff : ∀ a b : Finset (Fin K.n),
      (a, b) ∈ sdMidpointFinset K_c tris_D ↔
        a ∈ I₀ ∧ b ∈ combSimplices K_c ∧ b ∉ I₀ ∧ (a ⊂ b ∨ b ⊂ a) := by
    intro a b
    change (a, b) ∈ ((I₀ ×ˢ (combSimplices K_c \ I₀)).filter (fun p => p.1 ⊂ p.2 ∨ p.2 ⊂ p.1)) ↔ _
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨ha, hb1, hb2⟩, hcmp⟩ => ⟨ha, hb1, hb2, hcmp⟩,
           fun ⟨ha, hb1, hb2, hcmp⟩ => ⟨⟨ha, hb1, hb2⟩, hcmp⟩⟩
  have hPairMem : ∀ j : Fin N_S,
      (pairOf j).1 ∈ I₀ ∧ (pairOf j).2 ∈ combSimplices K_c ∧ (pairOf j).2 ∉ I₀ ∧
        ((pairOf j).1 ⊂ (pairOf j).2 ∨ (pairOf j).2 ⊂ (pairOf j).1) :=
    fun j => (hMidMemIff (pairOf j).1 (pairOf j).2).mp ((sliceEquiv K_c tris_D).symm j).2
  have hI0Card : ∀ a ∈ I₀, 1 ≤ a.card ∧ a.card ≤ 3 := by
    intro a ha
    have ha_disk : a ∈ sdDiskVerts K.n tris_D := (Finset.mem_sdiff.mp ha).1
    rcases (Finset.mem_filter.mp ha_disk).2 with ⟨hne, f, hf, haf⟩
    have hf3 : f.card = 3 := hDisk.2.2.1 f hf
    exact ⟨Finset.one_le_card.mpr hne, hf3 ▸ Finset.card_le_card haf⟩
  have hCard4NotI0 : ∀ s : Finset (Fin K.n), s.card = 4 → s ∉ I₀ := by
    intro s hs hmem
    have := (hI0Card s hmem).2
    omega
  have hFaceInI0 : ∀ f ∈ tris_D, f ∈ I₀ := by
    intro f hf
    have hf3 : f.card = 3 := hDisk.2.2.1 f hf
    have hne : f.Nonempty := Finset.card_pos.mp (by omega)
    have hdisk : f ∈ sdDiskVerts K.n tris_D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, f, hf, Finset.Subset.rfl⟩
    have hnb : f ∉ sdBdryVerts K.n tris_D := by
      intro hb
      rcases (Finset.mem_filter.mp hb).2.2 with ⟨e, he, hfe⟩
      have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
      have := Finset.card_le_card hfe
      omega
    exact Finset.mem_sdiff.mpr ⟨hdisk, hnb⟩
  have hBdryInCombOutI0 : ∀ b ∈ sdBdryVerts K.n tris_D, b ∈ combSimplices K_c ∧ b ∉ I₀ := by
    intro b hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨hb_ne, e, he_bdry, hbe⟩
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.2 with ⟨f, hf, hef⟩
    obtain ⟨t, ht, hft⟩ := hBdryHasTet f (hFaces f hf)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne, t, ht, (hbe.trans hef).trans hft⟩, ?_⟩
    intro hbI
    exact (Finset.mem_sdiff.mp hbI).2 hb
  have hBdryDown : ∀ {s b : Finset (Fin K.n)},
      s.Nonempty → s ⊆ b → b ∈ sdBdryVerts K.n tris_D → s ∈ sdBdryVerts K.n tris_D := by
    intro s b hs_ne hsb hb
    rcases (Finset.mem_filter.mp hb).2.2 with ⟨e, he, hbe⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_ne, e, he, hsb.trans hbe⟩

  
  let flagSet : Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) →
      Finset (Finset (Fin K.n)) :=
    fun fl => {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}
  let comp : Finset (Fin N_S) → Finset (Finset (Fin K.n)) :=
    fun S => S.biUnion (fun j => {(pairOf j).1, (pairOf j).2})
  let flagEmit : Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) →
      List (Finset (Fin N_S)) :=
    fun fl =>
      let I₀' := sdIntVerts K_c.n tris_D
      let L := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
      let A := L.filter (fun s => decide (s ∈ I₀'))
      let B := L.filter (fun s => decide (s ∉ I₀'))
      match A, B with
      | [a₀], [b₀, b₁, b₂] =>
          sliceTriOpt K_c tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
      | [a₀, a₁, a₂], [b₀] =>
          sliceTriOpt K_c tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
      | [a₀, a₁], [b₀, b₁] =>
          sliceTriOpt K_c tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
          sliceTriOpt K_c tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
      | _, _ => []
  have hTrisEq : tris_S = (sliceFlagsFinset K_c).toList.flatMap flagEmit := rfl
  have hCompMono : ∀ {S₁ S₂ : Finset (Fin N_S)}, S₁ ⊆ S₂ → comp S₁ ⊆ comp S₂ := by
    intro S₁ S₂ hsub x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hjx⟩
    exact Finset.mem_biUnion.mpr ⟨j, hsub hj, hjx⟩
  have hCompTri : ∀ j₁ j₂ j₃ : Fin N_S,
      comp ({j₁, j₂, j₃} : Finset (Fin N_S)) =
        {(pairOf j₁).1, (pairOf j₁).2, (pairOf j₂).1, (pairOf j₂).2,
         (pairOf j₃).1, (pairOf j₃).2} := by
    intro j₁ j₂ j₃
    ext x
    simp only [comp, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl | rfl | rfl, hx | hx⟩
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨j₁, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨j₁, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨j₂, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨j₂, Or.inr (Or.inl rfl), Or.inr rfl⟩
      · exact ⟨j₃, Or.inr (Or.inr rfl), Or.inl rfl⟩
      · exact ⟨j₃, Or.inr (Or.inr rfl), Or.inr rfl⟩
  have hFlagProps : ∀ {σ₀ σ₁ σ₂ σ₃ : Finset (Fin K.n)},
      (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K_c →
      σ₀.card = 1 ∧ σ₁.card = 2 ∧ σ₂.card = 3 ∧ σ₃.card = 4 ∧
      (flagSet (σ₀, σ₁, σ₂, σ₃)).card = 4 ∧
      (∀ s ∈ flagSet (σ₀, σ₁, σ₂, σ₃), s ∈ combSimplices K_c) ∧
      ∃ t ∈ K.tets, tetFinset t = σ₃ := by
    intro σ₀ σ₁ σ₂ σ₃ hfl
    obtain ⟨_, h0_ne, h01, h12, h23, h3_mem⟩ := Finset.mem_filter.mp hfl
    dsimp only at h0_ne h01 h12 h23 h3_mem
    rcases List.mem_map.mp h3_mem with ⟨t, ht, ht_eq⟩
    have hc0_ge : 1 ≤ σ₀.card := Finset.one_le_card.mpr h0_ne
    have hc01 := Finset.card_lt_card h01
    have hc12 := Finset.card_lt_card h12
    have hc23 := Finset.card_lt_card h23
    have hc3 : σ₃.card = 4 := ht_eq ▸ hTetCard4 t ht
    have hc0 : σ₀.card = 1 := by omega
    have hc1 : σ₁.card = 2 := by omega
    have hc2 : σ₂.card = 3 := by omega
    have hn0 : σ₀ ∉ ({σ₁, σ₂, σ₃} : Finset (Finset (Fin K.n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;> omega
    have hn1 : σ₁ ∉ ({σ₂, σ₃} : Finset (Finset (Fin K.n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> omega
    have hn2 : σ₂ ∉ ({σ₃} : Finset (Finset (Fin K.n))) := by
      simp only [Finset.mem_singleton]
      rintro rfl; omega
    have hfcard : (flagSet (σ₀, σ₁, σ₂, σ₃)).card = 4 := by
      dsimp only [flagSet]
      rw [Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
          Finset.card_insert_of_notMem hn2, Finset.card_singleton]
    refine ⟨hc0, hc1, hc2, hc3, hfcard, ?_, t, ht, ht_eq⟩
    intro s hs
    simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, t, ht,
        (h01.subset.trans (h12.subset.trans h23.subset)).trans ht_eq.symm.subset⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono h01.subset, t, ht,
        (h12.subset.trans h23.subset).trans ht_eq.symm.subset⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        h0_ne.mono (h01.subset.trans h12.subset), t, ht,
        h23.subset.trans ht_eq.symm.subset⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        h0_ne.mono (h01.subset.trans (h12.subset.trans h23.subset)), t, ht,
        ht_eq.symm.subset⟩
  have hMatchRank : ∀ {σ₀ σ₁ σ₂ σ₃ : Finset (Fin K.n)},
      (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K_c →
      ∀ s ∈ flagSet (σ₀, σ₁, σ₂, σ₃),
        (s.card = 1 → s = σ₀) ∧ (s.card = 2 → s = σ₁) ∧
        (s.card = 3 → s = σ₂) ∧ (s.card = 4 → s = σ₃) := by
    intro σ₀ σ₁ σ₂ σ₃ hfl s hs
    obtain ⟨hc0, hc1, hc2, hc3, _, _, _⟩ := hFlagProps hfl
    simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
  have hFlagSetInj : ∀ fl₁ ∈ sliceFlagsFinset K_c, ∀ fl₂ ∈ sliceFlagsFinset K_c,
      flagSet fl₁ = flagSet fl₂ → fl₁ = fl₂ := by
    intro fl₁ hfl₁ fl₂ hfl₂ hEq
    rcases fl₁ with ⟨a₀, a₁, a₂, a₃⟩
    rcases fl₂ with ⟨b₀, b₁, b₂, b₃⟩
    obtain ⟨ha0, ha1, ha2, ha3, _, _, _⟩ := hFlagProps hfl₁
    have hm0 : a₀ ∈ flagSet (b₀, b₁, b₂, b₃) := hEq ▸ (by simp [flagSet])
    have hm1 : a₁ ∈ flagSet (b₀, b₁, b₂, b₃) := hEq ▸ (by simp [flagSet])
    have hm2 : a₂ ∈ flagSet (b₀, b₁, b₂, b₃) := hEq ▸ (by simp [flagSet])
    have hm3 : a₃ ∈ flagSet (b₀, b₁, b₂, b₃) := hEq ▸ (by simp [flagSet])
    have e0 : a₀ = b₀ := (hMatchRank hfl₂ a₀ hm0).1 ha0
    have e1 : a₁ = b₁ := (hMatchRank hfl₂ a₁ hm1).2.1 ha1
    have e2 : a₂ = b₂ := (hMatchRank hfl₂ a₂ hm2).2.2.1 ha2
    have e3 : a₃ = b₃ := (hMatchRank hfl₂ a₃ hm3).2.2.2 ha3
    rw [e0, e1, e2, e3]
  have hPartL : ∀ L : List (Finset (Fin K.n)),
      (L.filter (fun s => decide (s ∈ I₀))).length +
      (L.filter (fun s => decide (s ∉ I₀))).length = L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons s tl ih =>
      by_cases hs : s ∈ I₀
      · have h1 : decide (s ∈ I₀) = true := decide_eq_true hs
        have h2 : decide (s ∉ I₀) = false := decide_eq_false (not_not.mpr hs)
        simp only [List.filter, h1, h2, List.length_cons]
        omega
      · have h1 : decide (s ∈ I₀) = false := decide_eq_false hs
        have h2 : decide (s ∉ I₀) = true := decide_eq_true hs
        simp only [List.filter, h1, h2, List.length_cons]
        omega
  have hFlagCases : ∀ fl ∈ sliceFlagsFinset K_c,
      ((∀ s ∈ flagSet fl, s ∉ I₀) ∧ flagEmit fl = []) ∨
      (∃ (a₀ b₀ b₁ b₂ : Finset (Fin K.n))
         (h0 : (a₀, b₀) ∈ sdMidpointFinset K_c tris_D)
         (h1 : (a₀, b₁) ∈ sdMidpointFinset K_c tris_D)
         (h2 : (a₀, b₂) ∈ sdMidpointFinset K_c tris_D),
         b₀ ≠ b₁ ∧ b₀ ≠ b₂ ∧ b₁ ≠ b₂ ∧
         flagSet fl = {a₀, b₀, b₁, b₂} ∧
         (∀ s ∈ flagSet fl, s ∈ I₀ ↔ s = a₀) ∧
         (∀ s ∈ flagSet fl, s ∉ I₀ ↔ (s = b₀ ∨ s = b₁ ∨ s = b₂)) ∧
         flagEmit fl = [{mkMid a₀ b₀ h0, mkMid a₀ b₁ h1, mkMid a₀ b₂ h2}]) ∨
      (∃ (a₀ a₁ a₂ b₀ : Finset (Fin K.n))
         (h0 : (a₀, b₀) ∈ sdMidpointFinset K_c tris_D)
         (h1 : (a₁, b₀) ∈ sdMidpointFinset K_c tris_D)
         (h2 : (a₂, b₀) ∈ sdMidpointFinset K_c tris_D),
         a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂ ∧
         flagSet fl = {a₀, a₁, a₂, b₀} ∧
         (∀ s ∈ flagSet fl, s ∈ I₀ ↔ (s = a₀ ∨ s = a₁ ∨ s = a₂)) ∧
         (∀ s ∈ flagSet fl, s ∉ I₀ ↔ s = b₀) ∧
         flagEmit fl = [{mkMid a₀ b₀ h0, mkMid a₁ b₀ h1, mkMid a₂ b₀ h2}]) ∨
      (∃ (a₀ a₁ b₀ b₁ : Finset (Fin K.n))
         (h00 : (a₀, b₀) ∈ sdMidpointFinset K_c tris_D)
         (h01 : (a₀, b₁) ∈ sdMidpointFinset K_c tris_D)
         (h10 : (a₁, b₀) ∈ sdMidpointFinset K_c tris_D)
         (h11 : (a₁, b₁) ∈ sdMidpointFinset K_c tris_D),
         a₀ ≠ a₁ ∧ b₀ ≠ b₁ ∧
         flagSet fl = {a₀, a₁, b₀, b₁} ∧
         (∀ s ∈ flagSet fl, s ∈ I₀ ↔ (s = a₀ ∨ s = a₁)) ∧
         (∀ s ∈ flagSet fl, s ∉ I₀ ↔ (s = b₀ ∨ s = b₁)) ∧
         flagEmit fl = [{mkMid a₀ b₀ h00, mkMid a₀ b₁ h01, mkMid a₁ b₁ h11},
                        {mkMid a₀ b₀ h00, mkMid a₁ b₀ h10, mkMid a₁ b₁ h11}]) := by
    intro fl hfl
    rcases fl with ⟨σ₀, σ₁, σ₂, σ₃⟩
    obtain ⟨_, h0_ne, h01, h12, h23, _⟩ := Finset.mem_filter.mp hfl
    dsimp only at h0_ne h01 h12 h23
    obtain ⟨hc0, hc1, hc2, hc3, _, hComb, _⟩ := hFlagProps hfl
    let L : List (Finset (Fin K.n)) := [σ₀, σ₁, σ₂, σ₃]
    let A := L.filter (fun s => decide (s ∈ I₀))
    let B := L.filter (fun s => decide (s ∉ I₀))
    have hMemA : ∀ x, x ∈ A ↔ x ∈ L ∧ x ∈ I₀ := by
      intro x; simp only [A, List.mem_filter, decide_eq_true_eq]
    have hMemB : ∀ x, x ∈ B ↔ x ∈ L ∧ x ∉ I₀ := by
      intro x; simp only [B, List.mem_filter, decide_eq_true_eq]
    have hMemL : ∀ x, x ∈ L ↔ x ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by
      intro x; simp only [L, flagSet, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]
    have hLNodup : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rintro (rfl | rfl | rfl) <;> omega
      · rintro (rfl | rfl) <;> omega
      · rintro rfl; omega
    have hANodup : A.Nodup := hLNodup.filter _
    have hBNodup : B.Nodup := hLNodup.filter _
    have hLenAB : A.length + B.length = 4 := hPartL L
    have hσ3B : σ₃ ∈ B := (hMemB σ₃).mpr ⟨by simp [L], hCard4NotI0 σ₃ hc3⟩
    have hBLenGe1 : 1 ≤ B.length := List.length_pos_iff_exists_mem.mpr ⟨σ₃, hσ3B⟩
    have hALenLe3 : A.length ≤ 3 := by omega
    have hChainL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → a ⊂ b ∨ b ⊂ a := by
      intro a ha b hb hab
      have h02 : σ₀ ⊂ σ₂ := h01.trans h12
      have h03 : σ₀ ⊂ σ₃ := h02.trans h23
      have h13 : σ₁ ⊂ σ₃ := h12.trans h23
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl h01
      · exact Or.inl h02
      · exact Or.inl h03
      · exact Or.inr h01
      · exact absurd rfl hab
      · exact Or.inl h12
      · exact Or.inl h13
      · exact Or.inr h02
      · exact Or.inr h12
      · exact absurd rfl hab
      · exact Or.inl h23
      · exact Or.inr h03
      · exact Or.inr h13
      · exact Or.inr h23
      · exact absurd rfl hab
    have hABMid : ∀ a ∈ A, ∀ b ∈ B, (a, b) ∈ sdMidpointFinset K_c tris_D := by
      intro a ha b hb
      obtain ⟨haL, haI⟩ := (hMemA a).mp ha
      obtain ⟨hbL, hbNI⟩ := (hMemB b).mp hb
      have hab : a ≠ b := fun h => hbNI (h ▸ haI)
      exact (hMidMemIff a b).mpr ⟨haI, hComb b ((hMemL b).mp hbL), hbNI, hChainL a haL b hbL hab⟩
    have hUnionAB : ∀ x, x ∈ flagSet (σ₀, σ₁, σ₂, σ₃) ↔ x ∈ A ∨ x ∈ B := by
      intro x
      rw [← hMemL, hMemA, hMemB]
      by_cases hx : x ∈ I₀
      · exact ⟨fun hL => Or.inl ⟨hL, hx⟩, fun h => h.elim And.left And.left⟩
      · exact ⟨fun hL => Or.inr ⟨hL, hx⟩, fun h => h.elim And.left And.left⟩
    rcases hA : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, tlA⟩⟩⟩⟩
    · left
      refine ⟨fun s hs hsI => ?_, ?_⟩
      · have hsA : s ∈ A := (hMemA s).mpr ⟨(hMemL s).mpr hs, hsI⟩
        rw [hA] at hsA; simp at hsA
      · have hA' : List.filter (fun s => decide (s ∈ sdIntVerts K_c.n tris_D))
            [σ₀, σ₁, σ₂, σ₃] = [] := hA
        dsimp only [flagEmit]
        rw [hA']
    · right; left
      have hBLen3 : B.length = 3 := by rw [hA] at hLenAB; simp at hLenAB; omega
      rcases hB : B with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlB⟩⟩⟩⟩
      · rw [hB] at hBLen3; simp at hBLen3
      · rw [hB] at hBLen3; simp at hBLen3
      · rw [hB] at hBLen3; simp at hBLen3
      · rw [hB] at hBNodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_false_eq_true, List.nodup_nil, and_true, not_or] at hBNodup
        obtain ⟨⟨hb01, hb02⟩, hb12⟩ := hBNodup
        have h0 := hABMid a₀ (by rw [hA]; simp) b₀ (by rw [hB]; simp)
        have h1 := hABMid a₀ (by rw [hA]; simp) b₁ (by rw [hB]; simp)
        have h2 := hABMid a₀ (by rw [hA]; simp) b₂ (by rw [hB]; simp)
        refine ⟨a₀, b₀, b₁, b₂, h0, h1, h2, hb01, hb02, hb12, ?_, ?_, ?_, ?_⟩
        · ext x
          rw [hUnionAB x, hA, hB]
          simp only [List.mem_cons, List.not_mem_nil, or_false,
            Finset.mem_insert, Finset.mem_singleton]
        · intro s hs
          constructor
          · intro hsI
            have hsA : s ∈ A := (hMemA s).mpr ⟨(hMemL s).mpr hs, hsI⟩
            rw [hA, List.mem_singleton] at hsA; exact hsA
          · intro hs_eq; rw [hs_eq]
            exact ((hMemA a₀).mp (by rw [hA]; simp)).2
        · intro s hs
          constructor
          · intro hsNI
            have hsB : s ∈ B := (hMemB s).mpr ⟨(hMemL s).mpr hs, hsNI⟩
            rw [hB] at hsB; simpa using hsB
          · rintro (hs_eq | hs_eq | hs_eq) <;> rw [hs_eq]
            · exact ((hMemB b₀).mp (by rw [hB]; simp)).2
            · exact ((hMemB b₁).mp (by rw [hB]; simp)).2
            · exact ((hMemB b₂).mp (by rw [hB]; simp)).2
        · have hA' : List.filter (fun s => decide (s ∈ sdIntVerts K_c.n tris_D))
              [σ₀, σ₁, σ₂, σ₃] = [a₀] := hA
          have hB' : List.filter (fun s => decide (s ∉ sdIntVerts K_c.n tris_D))
              [σ₀, σ₁, σ₂, σ₃] = [b₀, b₁, b₂] := hB
          dsimp only [flagEmit]
          rw [hA', hB']
          exact hTriOpt a₀ b₀ a₀ b₁ a₀ b₂ h0 h1 h2
      · rw [hB] at hBLen3; simp at hBLen3
    · right; right; right
      have hBLen2 : B.length = 2 := by rw [hA] at hLenAB; simp at hLenAB; omega
      rcases hB : B with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, tlB⟩⟩⟩
      · rw [hB] at hBLen2; simp at hBLen2
      · rw [hB] at hBLen2; simp at hBLen2
      · rw [hA] at hANodup; rw [hB] at hBNodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_false_eq_true, List.nodup_nil, and_true] at hANodup hBNodup
        have h00 := hABMid a₀ (by rw [hA]; simp) b₀ (by rw [hB]; simp)
        have h01 := hABMid a₀ (by rw [hA]; simp) b₁ (by rw [hB]; simp)
        have h10 := hABMid a₁ (by rw [hA]; simp) b₀ (by rw [hB]; simp)
        have h11 := hABMid a₁ (by rw [hA]; simp) b₁ (by rw [hB]; simp)
        refine ⟨a₀, a₁, b₀, b₁, h00, h01, h10, h11, hANodup, hBNodup, ?_, ?_, ?_, ?_⟩
        · ext x
          rw [hUnionAB x, hA, hB]
          simp only [List.mem_cons, List.not_mem_nil, or_false,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | (rfl | rfl))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        · intro s hs
          constructor
          · intro hsI
            have hsA : s ∈ A := (hMemA s).mpr ⟨(hMemL s).mpr hs, hsI⟩
            rw [hA] at hsA; simpa using hsA
          · rintro (hs_eq | hs_eq) <;> rw [hs_eq]
            · exact ((hMemA a₀).mp (by rw [hA]; simp)).2
            · exact ((hMemA a₁).mp (by rw [hA]; simp)).2
        · intro s hs
          constructor
          · intro hsNI
            have hsB : s ∈ B := (hMemB s).mpr ⟨(hMemL s).mpr hs, hsNI⟩
            rw [hB] at hsB; simpa using hsB
          · rintro (hs_eq | hs_eq) <;> rw [hs_eq]
            · exact ((hMemB b₀).mp (by rw [hB]; simp)).2
            · exact ((hMemB b₁).mp (by rw [hB]; simp)).2
        · have hA' : List.filter (fun s => decide (s ∈ sdIntVerts K_c.n tris_D))
              [σ₀, σ₁, σ₂, σ₃] = [a₀, a₁] := hA
          have hB' : List.filter (fun s => decide (s ∉ sdIntVerts K_c.n tris_D))
              [σ₀, σ₁, σ₂, σ₃] = [b₀, b₁] := hB
          dsimp only [flagEmit]
          rw [hA', hB']
          dsimp only
          rw [hTriOpt a₀ b₀ a₀ b₁ a₁ b₁ h00 h01 h11,
              hTriOpt a₀ b₀ a₁ b₀ a₁ b₁ h00 h10 h11]
          rfl
      · rw [hB] at hBLen2; simp at hBLen2
    · right; right; left
      have hBLen1 : B.length = 1 := by rw [hA] at hLenAB; simp at hLenAB; omega
      rcases hB : B with _ | ⟨b₀, _ | ⟨b₁, tlB⟩⟩
      · rw [hB] at hBLen1; simp at hBLen1
      · rw [hA] at hANodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_false_eq_true, List.nodup_nil, and_true, not_or] at hANodup
        obtain ⟨⟨ha01, ha02⟩, ha12⟩ := hANodup
        have h0 := hABMid a₀ (by rw [hA]; simp) b₀ (by rw [hB]; simp)
        have h1 := hABMid a₁ (by rw [hA]; simp) b₀ (by rw [hB]; simp)
        have h2 := hABMid a₂ (by rw [hA]; simp) b₀ (by rw [hB]; simp)
        refine ⟨a₀, a₁, a₂, b₀, h0, h1, h2, ha01, ha02, ha12, ?_, ?_, ?_, ?_⟩
        · ext x
          rw [hUnionAB x, hA, hB]
          simp only [List.mem_cons, List.not_mem_nil, or_false,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl | rfl) | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inr rfl
        · intro s hs
          constructor
          · intro hsI
            have hsA : s ∈ A := (hMemA s).mpr ⟨(hMemL s).mpr hs, hsI⟩
            rw [hA] at hsA; simpa using hsA
          · rintro (hs_eq | hs_eq | hs_eq) <;> rw [hs_eq]
            · exact ((hMemA a₀).mp (by rw [hA]; simp)).2
            · exact ((hMemA a₁).mp (by rw [hA]; simp)).2
            · exact ((hMemA a₂).mp (by rw [hA]; simp)).2
        · intro s hs
          constructor
          · intro hsNI
            have hsB : s ∈ B := (hMemB s).mpr ⟨(hMemL s).mpr hs, hsNI⟩
            rw [hB, List.mem_singleton] at hsB; exact hsB
          · intro hs_eq; rw [hs_eq]
            exact ((hMemB b₀).mp (by rw [hB]; simp)).2
        · have hA' : List.filter (fun s => decide (s ∈ sdIntVerts K_c.n tris_D))
              [σ₀, σ₁, σ₂, σ₃] = [a₀, a₁, a₂] := hA
          have hB' : List.filter (fun s => decide (s ∉ sdIntVerts K_c.n tris_D))
              [σ₀, σ₁, σ₂, σ₃] = [b₀] := hB
          dsimp only [flagEmit]
          rw [hA', hB']
          exact hTriOpt a₀ b₀ a₁ b₀ a₂ b₀ h0 h1 h2
      · rw [hB] at hBLen1; simp at hBLen1
    · rw [hA] at hALenLe3; simp at hALenLe3; omega

  have hEmitProps : ∀ fl ∈ sliceFlagsFinset K_c,
      (flagEmit fl).Nodup ∧
      ((∃ a ∈ flagSet fl, a ∈ I₀) → flagEmit fl ≠ []) ∧
      (∀ T ∈ flagEmit fl, T.card = 3 ∧ comp T = flagSet fl) := by
    intro fl hfl
    rcases hFlagCases fl hfl with
      ⟨hOut, hEm⟩ |
      ⟨a₀, b₀, b₁, b₂, h0, h1, h2, hb01, hb02, hb12, hFS, _, _, hEm⟩ |
      ⟨a₀, a₁, a₂, b₀, h0, h1, h2, ha01, ha02, ha12, hFS, _, _, hEm⟩ |
      ⟨a₀, a₁, b₀, b₁, h00, h01, h10, h11, ha01, hb01, hFS, _, _, hEm⟩
    · rw [hEm]
      refine ⟨List.nodup_nil, ?_, fun _ h => by simp at h⟩
      rintro ⟨a, ha, haI⟩
      exact absurd haI (hOut a ha)
    · rw [hEm]
      have hm01 : mkMid a₀ b₀ h0 ≠ mkMid a₀ b₁ h1 := hMkNe h0 h1 (Or.inr hb01)
      have hm02 : mkMid a₀ b₀ h0 ≠ mkMid a₀ b₂ h2 := hMkNe h0 h2 (Or.inr hb02)
      have hm12 : mkMid a₀ b₁ h1 ≠ mkMid a₀ b₂ h2 := hMkNe h1 h2 (Or.inr hb12)
      refine ⟨List.nodup_singleton _, fun _ => List.cons_ne_nil _ _, ?_⟩
      intro T hT
      rw [List.mem_singleton] at hT
      rw [hT]
      refine ⟨Finset.card_eq_three.mpr ⟨_, _, _, hm01, hm02, hm12, rfl⟩, ?_⟩
      rw [hCompTri, hPairMk, hPairMk, hPairMk, hFS]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rw [hEm]
      have hm01 : mkMid a₀ b₀ h0 ≠ mkMid a₁ b₀ h1 := hMkNe h0 h1 (Or.inl ha01)
      have hm02 : mkMid a₀ b₀ h0 ≠ mkMid a₂ b₀ h2 := hMkNe h0 h2 (Or.inl ha02)
      have hm12 : mkMid a₁ b₀ h1 ≠ mkMid a₂ b₀ h2 := hMkNe h1 h2 (Or.inl ha12)
      refine ⟨List.nodup_singleton _, fun _ => List.cons_ne_nil _ _, ?_⟩
      intro T hT
      rw [List.mem_singleton] at hT
      rw [hT]
      refine ⟨Finset.card_eq_three.mpr ⟨_, _, _, hm01, hm02, hm12, rfl⟩, ?_⟩
      rw [hCompTri, hPairMk, hPairMk, hPairMk, hFS]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inl rfl)
    · rw [hEm]
      let m00 := mkMid a₀ b₀ h00
      let m01 := mkMid a₀ b₁ h01
      let m10 := mkMid a₁ b₀ h10
      let m11 := mkMid a₁ b₁ h11
      have ne_00_01 : m00 ≠ m01 := hMkNe h00 h01 (Or.inr hb01)
      have ne_00_10 : m00 ≠ m10 := hMkNe h00 h10 (Or.inl ha01)
      have ne_00_11 : m00 ≠ m11 := hMkNe h00 h11 (Or.inl ha01)
      have ne_01_10 : m01 ≠ m10 := hMkNe h01 h10 (Or.inl ha01)
      have ne_01_11 : m01 ≠ m11 := hMkNe h01 h11 (Or.inl ha01)
      have ne_10_11 : m10 ≠ m11 := hMkNe h10 h11 (Or.inr hb01)
      have hT12_ne : ({m00, m01, m11} : Finset (Fin N_S)) ≠ {m00, m10, m11} := by
        intro hEq
        have hm : m01 ∈ ({m00, m10, m11} : Finset (Fin N_S)) :=
          hEq ▸ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact ne_00_01 h.symm
        · exact ne_01_10 h
        · exact ne_01_11 h
      have hNod : ([({m00, m01, m11} : Finset (Fin N_S)), {m00, m10, m11}]).Nodup := by
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]
        exact hT12_ne
      refine ⟨hNod, fun _ => List.cons_ne_nil _ _, ?_⟩
      intro T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · refine ⟨Finset.card_eq_three.mpr ⟨_, _, _, ne_00_01, ne_00_11, ne_01_11, rfl⟩, ?_⟩
        rw [hCompTri, hPairMk, hPairMk, hPairMk, hFS]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · refine ⟨Finset.card_eq_three.mpr ⟨_, _, _, ne_00_10, ne_00_11, ne_10_11, rfl⟩, ?_⟩
        rw [hCompTri, hPairMk, hPairMk, hPairMk, hFS]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

  
  have hTriMem : ∀ T : Finset (Fin N_S),
      T ∈ tris_S ↔ ∃ fl ∈ sliceFlagsFinset K_c, T ∈ flagEmit fl := by
    intro T
    rw [hTrisEq, List.mem_flatMap]
    exact ⟨fun ⟨fl, hfl, hT⟩ => ⟨fl, Finset.mem_toList.mp hfl, hT⟩,
           fun ⟨fl, hfl, hT⟩ => ⟨fl, Finset.mem_toList.mpr hfl, hT⟩⟩
  have hCard3 : ∀ f ∈ tris_S, f.card = 3 := by
    intro f hf
    obtain ⟨fl, hfl, hf_em⟩ := (hTriMem f).mp hf
    exact ((hEmitProps fl hfl).2.2 f hf_em).1
  have hNodup : tris_S.Nodup := by
    rw [hTrisEq, List.nodup_flatMap]
    refine ⟨fun fl hfl => (hEmitProps fl (Finset.mem_toList.mp hfl)).1, ?_⟩
    have hFlNodup : (sliceFlagsFinset K_c).toList.Nodup := Finset.nodup_toList _
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij T hTi hTj
    rw [List.Nodup, List.pairwise_iff_getElem] at hFlNodup
    have hfl_ne : (sliceFlagsFinset K_c).toList[i] ≠ (sliceFlagsFinset K_c).toList[j] :=
      hFlNodup i j hi hj hij
    have hfl_i : (sliceFlagsFinset K_c).toList[i] ∈ sliceFlagsFinset K_c :=
      Finset.mem_toList.mp (List.getElem_mem hi)
    have hfl_j : (sliceFlagsFinset K_c).toList[j] ∈ sliceFlagsFinset K_c :=
      Finset.mem_toList.mp (List.getElem_mem hj)
    have hci := ((hEmitProps _ hfl_i).2.2 T hTi).2
    have hcj := ((hEmitProps _ hfl_j).2.2 T hTj).2
    exact hfl_ne (hFlagSetInj _ hfl_i _ hfl_j (hci.symm.trans hcj))
  have hNe : tris_S ≠ [] := by
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil tris_D hDisk.1
    have hf₀_bdry : K.isBdryFace f₀ := hFaces f₀ hf₀
    obtain ⟨t₀, ht₀, hf₀_sub⟩ := hBdryHasTet f₀ hf₀_bdry
    obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hf₀_eq⟩ := Finset.card_eq_three.mp hf₀_bdry.1
    let fl₀ := (({v₀} : Finset (Fin K.n)), ({v₀, v₁} : Finset (Fin K.n)), f₀, tetFinset t₀)
    have hs01 : ({v₀} : Finset (Fin K.n)) ⊂ {v₀, v₁} := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun h => ?_⟩
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self _ _
      · have : v₁ ∈ ({v₀} : Finset (Fin K.n)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
        exact hv01 (Finset.mem_singleton.mp this).symm
    have hs12 : ({v₀, v₁} : Finset (Fin K.n)) ⊂ f₀ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, fun h => ?_⟩
      · rw [hf₀_eq]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        exact hx.elim Or.inl (fun h' => Or.inr (Or.inl h'))
      · have hc : ({v₀, v₁} : Finset (Fin K.n)).card = f₀.card := congrArg Finset.card h
        rw [Finset.card_pair hv01, hf₀_bdry.1] at hc
        omega
    have hs23 : f₀ ⊂ tetFinset t₀ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hf₀_sub, fun h => ?_⟩
      have hc : f₀.card = (tetFinset t₀).card := congrArg Finset.card h
      rw [hf₀_bdry.1, hTetCard4 t₀ ht₀] at hc
      omega
    have hfl₀_mem : fl₀ ∈ sliceFlagsFinset K_c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty v₀,
        hs01, hs12, hs23, List.mem_map.mpr ⟨t₀, ht₀, rfl⟩⟩
    have hEm_ne : flagEmit fl₀ ≠ [] :=
      (hEmitProps fl₀ hfl₀_mem).2.1 ⟨f₀, by simp [flagSet, fl₀], hFaceInI0 f₀ hf₀⟩
    intro hNil
    rw [hTrisEq, List.flatMap_eq_nil_iff] at hNil
    exact hEm_ne (hNil fl₀ (Finset.mem_toList.mpr hfl₀_mem))

  
  have hDegEqCard : ∀ e : Finset (Fin N_S),
      (tris_S.filter (fun f => decide (e ⊆ f))).length =
      (tris_S.toFinset.filter (fun f => e ⊆ f)).card := by
    intro e
    have hSubNodup : (tris_S.filter (fun f => decide (e ⊆ f))).Nodup := hNodup.filter _
    rw [← List.toFinset_card_of_nodup hSubNodup]
    congr 1
    ext f
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
  have hCompPair : ∀ j₁ j₂ : Fin N_S,
      comp ({j₁, j₂} : Finset (Fin N_S)) =
        {(pairOf j₁).1, (pairOf j₂).1} ∪ {(pairOf j₁).2, (pairOf j₂).2} := by
    intro j₁ j₂
    ext x
    simp only [comp, Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl | rfl, hx | hx⟩
      · exact Or.inl (Or.inl hx)
      · exact Or.inr (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (Or.inr hx)
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨j₁, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨j₂, Or.inr rfl, Or.inl rfl⟩
      · exact ⟨j₁, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨j₂, Or.inr rfl, Or.inr rfl⟩
  have hCompCard2 : ∀ {j₁ j₂ : Fin N_S}, j₁ ≠ j₂ →
      (((comp ({j₁, j₂} : Finset (Fin N_S))).card = 3 ∨
        (comp ({j₁, j₂} : Finset (Fin N_S))).card = 4) ∧
       ((comp ({j₁, j₂} : Finset (Fin N_S))).card = 4 ↔
          (pairOf j₁).1 ≠ (pairOf j₂).1 ∧ (pairOf j₁).2 ≠ (pairOf j₂).2) ∧
       ((comp ({j₁, j₂} : Finset (Fin N_S))).card = 3 ↔
          ((pairOf j₁).1 = (pairOf j₂).1 ∧ (pairOf j₁).2 ≠ (pairOf j₂).2) ∨
          ((pairOf j₁).1 ≠ (pairOf j₂).1 ∧ (pairOf j₁).2 = (pairOf j₂).2))) := by
    intro j₁ j₂ hne
    have hp_ne : pairOf j₁ ≠ pairOf j₂ := fun h => hne (hPairInj h)
    let SA : Finset (Finset (Fin K.n)) := {(pairOf j₁).1, (pairOf j₂).1}
    let SB : Finset (Finset (Fin K.n)) := {(pairOf j₁).2, (pairOf j₂).2}
    have hDisj : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have hxI : x ∈ I₀ := by
        simp only [SA, Finset.mem_insert, Finset.mem_singleton] at hxA
        rcases hxA with rfl | rfl
        · exact (hPairMem j₁).1
        · exact (hPairMem j₂).1
      have hxNI : x ∉ I₀ := by
        simp only [SB, Finset.mem_insert, Finset.mem_singleton] at hxB
        rcases hxB with rfl | rfl
        · exact (hPairMem j₁).2.2.1
        · exact (hPairMem j₂).2.2.1
      exact hxNI hxI
    have hCardSum : (comp ({j₁, j₂} : Finset (Fin N_S))).card = SA.card + SB.card := by
      rw [hCompPair j₁ j₂]
      exact Finset.card_union_of_disjoint hDisj
    by_cases h1 : (pairOf j₁).1 = (pairOf j₂).1 <;> by_cases h2 : (pairOf j₁).2 = (pairOf j₂).2
    · exact absurd (Prod.ext h1 h2) hp_ne
    · have hcA : SA.card = 1 := by simp [SA, h1]
      have hcB : SB.card = 2 := Finset.card_pair h2
      rw [hCardSum, hcA, hcB]
      exact ⟨Or.inl rfl,
        ⟨fun h => by omega, fun ⟨ha, _⟩ => absurd h1 ha⟩,
        ⟨fun _ => Or.inl ⟨h1, h2⟩, fun _ => rfl⟩⟩
    · have hcA : SA.card = 2 := Finset.card_pair h1
      have hcB : SB.card = 1 := by simp [SB, h2]
      rw [hCardSum, hcA, hcB]
      exact ⟨Or.inl rfl,
        ⟨fun h => by omega, fun ⟨_, hb⟩ => absurd h2 hb⟩,
        ⟨fun _ => Or.inr ⟨h1, h2⟩, fun _ => rfl⟩⟩
    · have hcA : SA.card = 2 := Finset.card_pair h1
      have hcB : SB.card = 2 := Finset.card_pair h2
      rw [hCardSum, hcA, hcB]
      exact ⟨Or.inr rfl,
        ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩,
        ⟨fun h => by omega, fun h => h.elim (fun ⟨ha, _⟩ => absurd ha h1) (fun ⟨_, hb⟩ => absurd hb h2)⟩⟩

  have hDiagDeg2 : ∀ e ∈ surf2Edges N_S tris_S, (comp e).card = 4 →
      (tris_S.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he hc4
    rcases (Finset.mem_filter.mp he).2 with ⟨he2, T₀, hT₀_mem, he_sub_T₀⟩
    obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp he2
    obtain ⟨hne1, hne2⟩ := ((hCompCard2 hj12).2.1).mp hc4
    obtain ⟨fl₀, hfl₀, hT₀_em⟩ := (hTriMem T₀).mp hT₀_mem
    have hCompT₀ : comp T₀ = flagSet fl₀ := ((hEmitProps fl₀ hfl₀).2.2 T₀ hT₀_em).2
    have hFl₀Card : (flagSet fl₀).card = 4 := by
      rcases fl₀ with ⟨s0, s1, s2, s3⟩
      exact (hFlagProps hfl₀).2.2.2.2.1
    have hCompEqFl₀ : comp ({j₁, j₂} : Finset (Fin N_S)) = flagSet fl₀ :=
      Finset.eq_of_subset_of_card_le (hCompT₀ ▸ hCompMono he_sub_T₀) (by rw [hFl₀Card, hc4])
    have hj1A_fl : (pairOf j₁).1 ∈ flagSet fl₀ :=
      hCompEqFl₀ ▸ (by rw [hCompPair]; simp)
    have hj2A_fl : (pairOf j₂).1 ∈ flagSet fl₀ :=
      hCompEqFl₀ ▸ (by rw [hCompPair]; simp)
    have hj1B_fl : (pairOf j₁).2 ∈ flagSet fl₀ :=
      hCompEqFl₀ ▸ (by rw [hCompPair]; simp)
    have hj2B_fl : (pairOf j₂).2 ∈ flagSet fl₀ :=
      hCompEqFl₀ ▸ (by rw [hCompPair]; simp)
    rcases hFlagCases fl₀ hfl₀ with
      ⟨hOut, _⟩ |
      ⟨a₀, b₀, b₁, b₂, _, _, _, _, _, _, _, hInIff, _, _⟩ |
      ⟨a₀, a₁, a₂, b₀, _, _, _, _, _, _, _, _, hOutIff, _⟩ |
      ⟨a₀, a₁, b₀, b₁, h00, h01, h10, h11, ha01, hb01, _, _, _, hEm₀⟩
    · exact absurd (hPairMem j₁).1 (hOut _ hj1A_fl)
    · have e1 : (pairOf j₁).1 = a₀ := (hInIff _ hj1A_fl).mp (hPairMem j₁).1
      have e2 : (pairOf j₂).1 = a₀ := (hInIff _ hj2A_fl).mp (hPairMem j₂).1
      exact absurd (e1.trans e2.symm) hne1
    · have e1 : (pairOf j₁).2 = b₀ := (hOutIff _ hj1B_fl).mp (hPairMem j₁).2.2.1
      have e2 : (pairOf j₂).2 = b₀ := (hOutIff _ hj2B_fl).mp (hPairMem j₂).2.2.1
      exact absurd (e1.trans e2.symm) hne2
    · let m00 := mkMid a₀ b₀ h00
      let m01 := mkMid a₀ b₁ h01
      let m10 := mkMid a₁ b₀ h10
      let m11 := mkMid a₁ b₁ h11
      let T₁ : Finset (Fin N_S) := {m00, m01, m11}
      let T₂ : Finset (Fin N_S) := {m00, m10, m11}
      have hNotM01 : m01 ∉ ({j₁, j₂} : Finset (Fin N_S)) := by
        intro hm
        have hOther : ∃ k ∈ ({j₁, j₂} : Finset (Fin N_S)),
            (pairOf m01).1 ≠ (pairOf k).1 ∧ (pairOf m01).2 ≠ (pairOf k).2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact ⟨j₂, by simp, hne1, hne2⟩
          · exact ⟨j₁, by simp, hne1.symm, hne2.symm⟩
        obtain ⟨k, hk_mem, hk1, hk2⟩ := hOther
        have hk_T₀ : k ∈ T₀ := he_sub_T₀ hk_mem
        rw [hEm₀] at hT₀_em
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT₀_em
        rcases hT₀_em with rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hk_T₀
          rcases hk_T₀ with rfl | rfl | rfl
          · exact hk1 (by simp [m01, hPairMk])
          · exact hk1 rfl
          · exact hk2 (by simp [m01, hPairMk])
        · have hm_T2 : m01 ∈ ({m00, m10, m11} : Finset (Fin N_S)) := he_sub_T₀ hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_T2
          rcases hm_T2 with h | h | h
          · exact hMkNe h01 h00 (Or.inr hb01.symm) h
          · exact hMkNe h01 h10 (Or.inl ha01) h
          · exact hMkNe h01 h11 (Or.inl ha01) h
      have hNotM10 : m10 ∉ ({j₁, j₂} : Finset (Fin N_S)) := by
        intro hm
        have hOther : ∃ k ∈ ({j₁, j₂} : Finset (Fin N_S)),
            (pairOf m10).1 ≠ (pairOf k).1 ∧ (pairOf m10).2 ≠ (pairOf k).2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact ⟨j₂, by simp, hne1, hne2⟩
          · exact ⟨j₁, by simp, hne1.symm, hne2.symm⟩
        obtain ⟨k, hk_mem, hk1, hk2⟩ := hOther
        have hk_T₀ : k ∈ T₀ := he_sub_T₀ hk_mem
        rw [hEm₀] at hT₀_em
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT₀_em
        rcases hT₀_em with rfl | rfl
        · have hm_T1 : m10 ∈ ({m00, m01, m11} : Finset (Fin N_S)) := he_sub_T₀ hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_T1
          rcases hm_T1 with h | h | h
          · exact hMkNe h10 h00 (Or.inl ha01.symm) h
          · exact hMkNe h10 h01 (Or.inl ha01.symm) h
          · exact hMkNe h10 h11 (Or.inr hb01) h
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hk_T₀
          rcases hk_T₀ with rfl | rfl | rfl
          · exact hk2 (by simp [m10, hPairMk])
          · exact hk1 rfl
          · exact hk1 (by simp [m10, hPairMk])
      have heSubDiag : ({j₁, j₂} : Finset (Fin N_S)) ⊆ {m00, m11} := by
        intro x hx
        have hx_T₀ : x ∈ T₀ := he_sub_T₀ hx
        rw [hEm₀] at hT₀_em
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT₀_em
        rcases hT₀_em with rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_T₀ ⊢
          rcases hx_T₀ with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx hNotM01
          · exact Or.inr rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_T₀ ⊢
          rcases hx_T₀ with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx hNotM10
          · exact Or.inr rfl
      have heEqDiag : ({j₁, j₂} : Finset (Fin N_S)) = {m00, m11} :=
        Finset.eq_of_subset_of_card_le heSubDiag
          (le_trans (Finset.card_insert_le _ _) (by simp [he2]))
      have hNodT12 : ([T₁, T₂]).Nodup := hEm₀ ▸ (hEmitProps fl₀ hfl₀).1
      have hT12_ne : T₁ ≠ T₂ := by
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true] at hNodT12
        exact hNodT12
      have hFilterEq : tris_S.toFinset.filter (fun f => ({j₁, j₂} : Finset (Fin N_S)) ⊆ f) =
          {T₁, T₂} := by
        ext T
        simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hT_S, he_T⟩
          obtain ⟨fl, hfl, hT_em⟩ := (hTriMem T).mp hT_S
          have hCompT : comp T = flagSet fl := ((hEmitProps fl hfl).2.2 T hT_em).2
          have hFlCard : (flagSet fl).card = 4 := by
            rcases fl with ⟨s0, s1, s2, s3⟩
            exact (hFlagProps hfl).2.2.2.2.1
          have hFsEq : flagSet fl₀ = flagSet fl :=
            Finset.eq_of_subset_of_card_le
              (hCompEqFl₀ ▸ hCompT ▸ hCompMono he_T)
              (by rw [hFlCard, hFl₀Card])
          have hFlEq : fl = fl₀ := (hFlagSetInj fl₀ hfl₀ fl hfl hFsEq).symm
          rw [hFlEq, hEm₀] at hT_em
          simpa [T₁, T₂, m00, m01, m10, m11] using hT_em
        · rintro (rfl | rfl)
          · refine ⟨(hTriMem T₁).mpr ⟨fl₀, hfl₀, by rw [hEm₀]; exact List.mem_cons_self⟩, ?_⟩
            rw [heEqDiag]
            intro x hx
            simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            exact hx.elim Or.inl (fun h => Or.inr (Or.inr h))
          · refine ⟨(hTriMem T₂).mpr ⟨fl₀, hfl₀, by
              rw [hEm₀]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩
            rw [heEqDiag]
            intro x hx
            simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            exact hx.elim Or.inl (fun h => Or.inr (Or.inr h))
      rw [hDegEqCard, hFilterEq, Finset.card_pair hT12_ne]

  
  have hUniqueTriInFlag : ∀ {e : Finset (Fin N_S)}, e.card = 2 → (comp e).card = 3 →
      ∀ fl ∈ sliceFlagsFinset K_c, comp e ⊆ flagSet fl →
      (∃ T ∈ flagEmit fl, e ⊆ T) ∧
      (∀ T₁ ∈ flagEmit fl, ∀ T₂ ∈ flagEmit fl, e ⊆ T₁ → e ⊆ T₂ → T₁ = T₂) := by
    intro e he2 hc3 fl hfl hSubFl
    obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp he2
    have hSame := ((hCompCard2 hj12).2.2).mp hc3
    have hjA : ∀ j ∈ ({j₁, j₂} : Finset (Fin N_S)), (pairOf j).1 ∈ flagSet fl ∧ (pairOf j).1 ∈ I₀ := by
      intro j hj
      refine ⟨hSubFl (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩), (hPairMem j).1⟩
    have hjB : ∀ j ∈ ({j₁, j₂} : Finset (Fin N_S)), (pairOf j).2 ∈ flagSet fl ∧ (pairOf j).2 ∉ I₀ := by
      intro j hj
      refine ⟨hSubFl (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩), (hPairMem j).2.2.1⟩
    rcases hFlagCases fl hfl with
      ⟨hOut, _⟩ |
      ⟨a₀, b₀, b₁, b₂, h0, h1, h2, _, _, _, _, hInIff, hOutIff, hEm⟩ |
      ⟨a₀, a₁, a₂, b₀, h0, h1, h2, _, _, _, _, hInIff, hOutIff, hEm⟩ |
      ⟨a₀, a₁, b₀, b₁, h00, h01, h10, h11, ha01, hb01, _, hInIff, hOutIff, hEm⟩
    · obtain ⟨h1fl, h1I⟩ := hjA j₁ (by simp)
      exact absurd h1I (hOut _ h1fl)
    · rw [hEm]
      refine ⟨⟨_, List.mem_singleton_self _, ?_⟩, ?_⟩
      · intro j hj
        have ha : (pairOf j).1 = a₀ := (hInIff _ (hjA j hj).1).mp (hjA j hj).2
        have hb : (pairOf j).2 = b₀ ∨ (pairOf j).2 = b₁ ∨ (pairOf j).2 = b₂ :=
          (hOutIff _ (hjB j hj).1).mp (hjB j hj).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hb with hb0 | hb1 | hb2
        · exact Or.inl (hMkPair j ha hb0 h0).symm
        · exact Or.inr (Or.inl (hMkPair j ha hb1 h1).symm)
        · exact Or.inr (Or.inr (hMkPair j ha hb2 h2).symm)
      · intro T₁ hT₁ T₂ hT₂ _ _
        rw [List.mem_singleton.mp hT₁, List.mem_singleton.mp hT₂]
    · rw [hEm]
      refine ⟨⟨_, List.mem_singleton_self _, ?_⟩, ?_⟩
      · intro j hj
        have ha : (pairOf j).1 = a₀ ∨ (pairOf j).1 = a₁ ∨ (pairOf j).1 = a₂ :=
          (hInIff _ (hjA j hj).1).mp (hjA j hj).2
        have hb : (pairOf j).2 = b₀ := (hOutIff _ (hjB j hj).1).mp (hjB j hj).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases ha with ha0 | ha1 | ha2
        · exact Or.inl (hMkPair j ha0 hb h0).symm
        · exact Or.inr (Or.inl (hMkPair j ha1 hb h1).symm)
        · exact Or.inr (Or.inr (hMkPair j ha2 hb h2).symm)
      · intro T₁ hT₁ T₂ hT₂ _ _
        rw [List.mem_singleton.mp hT₁, List.mem_singleton.mp hT₂]
    · rw [hEm]
      let m00 := mkMid a₀ b₀ h00
      let m01 := mkMid a₀ b₁ h01
      let m10 := mkMid a₁ b₀ h10
      let m11 := mkMid a₁ b₁ h11
      let U₁ : Finset (Fin N_S) := {m00, m01, m11}
      let U₂ : Finset (Fin N_S) := {m00, m10, m11}
      refine ⟨?_, ?_⟩
      · rcases hSame with ⟨hSameA, _⟩ | ⟨_, hSameB⟩
        · have ha_or : (pairOf j₁).1 = a₀ ∨ (pairOf j₁).1 = a₁ :=
            (hInIff _ (hjA j₁ (by simp)).1).mp (hjA j₁ (by simp)).2
          rcases ha_or with ha0 | ha1
          · refine ⟨U₁, List.mem_cons_self, fun j hj => ?_⟩
            have hj_a : (pairOf j).1 = a₀ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl
              · exact ha0
              · exact hSameA.symm.trans ha0
            have hj_b := (hOutIff _ (hjB j hj).1).mp (hjB j hj).2
            simp only [U₁, m00, m01, Finset.mem_insert, Finset.mem_singleton]
            rcases hj_b with hb0 | hb1
            · exact Or.inl (hMkPair j hj_a hb0 h00).symm
            · exact Or.inr (Or.inl (hMkPair j hj_a hb1 h01).symm)
          · refine ⟨U₂, List.mem_cons_of_mem _ List.mem_cons_self, fun j hj => ?_⟩
            have hj_a : (pairOf j).1 = a₁ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl
              · exact ha1
              · exact hSameA.symm.trans ha1
            have hj_b := (hOutIff _ (hjB j hj).1).mp (hjB j hj).2
            simp only [U₂, m10, m11, Finset.mem_insert, Finset.mem_singleton]
            rcases hj_b with hb0 | hb1
            · exact Or.inr (Or.inl (hMkPair j hj_a hb0 h10).symm)
            · exact Or.inr (Or.inr (hMkPair j hj_a hb1 h11).symm)
        · have hb_or : (pairOf j₁).2 = b₀ ∨ (pairOf j₁).2 = b₁ :=
            (hOutIff _ (hjB j₁ (by simp)).1).mp (hjB j₁ (by simp)).2
          rcases hb_or with hb0 | hb1
          · refine ⟨U₂, List.mem_cons_of_mem _ List.mem_cons_self, fun j hj => ?_⟩
            have hj_b : (pairOf j).2 = b₀ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl
              · exact hb0
              · exact hSameB.symm.trans hb0
            have hj_a := (hInIff _ (hjA j hj).1).mp (hjA j hj).2
            simp only [U₂, m00, m10, Finset.mem_insert, Finset.mem_singleton]
            rcases hj_a with ha0 | ha1
            · exact Or.inl (hMkPair j ha0 hj_b h00).symm
            · exact Or.inr (Or.inl (hMkPair j ha1 hj_b h10).symm)
          · refine ⟨U₁, List.mem_cons_self, fun j hj => ?_⟩
            have hj_b : (pairOf j).2 = b₁ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl
              · exact hb1
              · exact hSameB.symm.trans hb1
            have hj_a := (hInIff _ (hjA j hj).1).mp (hjA j hj).2
            simp only [U₁, m01, m11, Finset.mem_insert, Finset.mem_singleton]
            rcases hj_a with ha0 | ha1
            · exact Or.inr (Or.inl (hMkPair j ha0 hj_b h01).symm)
            · exact Or.inr (Or.inr (hMkPair j ha1 hj_b h11).symm)
      · intro T₁ hT₁ T₂ hT₂ hsub1 hsub2
        have hNotBoth : ¬ (({j₁, j₂} : Finset (Fin N_S)) ⊆ U₁ ∧ ({j₁, j₂} : Finset (Fin N_S)) ⊆ U₂) := by
          rintro ⟨hs1, hs2⟩
          have hm01_not_U2 : m01 ∉ U₂ := by
            simp only [U₂, Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h)
            · exact hMkNe h01 h00 (Or.inr hb01.symm) h
            · exact hMkNe h01 h10 (Or.inl ha01) h
            · exact hMkNe h01 h11 (Or.inl ha01) h
          have hSubDiag : ({j₁, j₂} : Finset (Fin N_S)) ⊆ {m00, m11} := by
            intro x hx
            have hx1 := hs1 hx
            have hx2 := hs2 hx
            simp only [U₁, Finset.mem_insert, Finset.mem_singleton] at hx1 ⊢
            rcases hx1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hx2 hm01_not_U2
            · exact Or.inr rfl
          have hEqDiag : ({j₁, j₂} : Finset (Fin N_S)) = {m00, m11} :=
            Finset.eq_of_subset_of_card_le hSubDiag
              (le_trans (Finset.card_insert_le _ _) (by simp [he2]))
          have hm00_ne_m11 : m00 ≠ m11 := hMkNe h00 h11 (Or.inl ha01)
          have hc4_diag : (comp ({m00, m11} : Finset (Fin N_S))).card = 4 :=
            ((hCompCard2 hm00_ne_m11).2.1).mpr
              ⟨by simp [m00, m11, hPairMk, ha01], by simp [m00, m11, hPairMk, hb01]⟩
          rw [hEqDiag] at hc3
          omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT₁ hT₂
        rcases hT₁ with rfl | rfl <;> rcases hT₂ with rfl | rfl
        · rfl
        · exact absurd ⟨hsub1, hsub2⟩ hNotBoth
        · exact absurd ⟨hsub2, hsub1⟩ hNotBoth
        · rfl

  have hCount3 : ∀ (e : Finset (Fin N_S)), e.card = 2 → (comp e).card = 3 →
      (tris_S.filter (fun f => decide (e ⊆ f))).length =
      ((sliceFlagsFinset K_c).filter (fun fl => comp e ⊆ flagSet fl)).card := by
    intro e he2 hc3
    rw [hDegEqCard e]
    let T_fin := tris_S.toFinset.filter (fun f => e ⊆ f)
    let F_fin := (sliceFlagsFinset K_c).filter (fun fl => comp e ⊆ flagSet fl)
    have hBij : T_fin.card = (F_fin.image flagSet).card := by
      refine Finset.card_bij (fun T _ => comp T) ?_ ?_ ?_
      · intro T hT
        obtain ⟨hT_S, he_T⟩ := Finset.mem_filter.mp hT
        obtain ⟨fl, hfl, hT_em⟩ := (hTriMem T).mp (List.mem_toFinset.mp hT_S)
        have hCompT : comp T = flagSet fl := ((hEmitProps fl hfl).2.2 T hT_em).2
        rw [hCompT]
        exact Finset.mem_image_of_mem flagSet
          (Finset.mem_filter.mpr ⟨hfl, hCompT ▸ hCompMono he_T⟩)
      · intro T₁ hT₁ T₂ hT₂ hEqComp
        obtain ⟨hT₁_S, he_T₁⟩ := Finset.mem_filter.mp hT₁
        obtain ⟨hT₂_S, he_T₂⟩ := Finset.mem_filter.mp hT₂
        obtain ⟨fl₁, hfl₁, hT₁_em⟩ := (hTriMem T₁).mp (List.mem_toFinset.mp hT₁_S)
        obtain ⟨fl₂, hfl₂, hT₂_em⟩ := (hTriMem T₂).mp (List.mem_toFinset.mp hT₂_S)
        have hc1 := ((hEmitProps fl₁ hfl₁).2.2 T₁ hT₁_em).2
        have hc2 := ((hEmitProps fl₂ hfl₂).2.2 T₂ hT₂_em).2
        have hFlEq : fl₁ = fl₂ := hFlagSetInj fl₁ hfl₁ fl₂ hfl₂ (hc1.symm.trans (hEqComp.trans hc2))
        rw [hFlEq] at hT₁_em
        exact (hUniqueTriInFlag he2 hc3 fl₂ hfl₂ (hc2 ▸ hCompMono he_T₂)).2
          T₁ hT₁_em T₂ hT₂_em he_T₁ he_T₂
      · intro Y hY
        rcases Finset.mem_image.mp hY with ⟨fl, hfl_F, rfl⟩
        obtain ⟨hfl, hSub⟩ := Finset.mem_filter.mp hfl_F
        obtain ⟨T, hT_em, he_T⟩ := (hUniqueTriInFlag he2 hc3 fl hfl hSub).1
        refine ⟨T, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr ((hTriMem T).mpr ⟨fl, hfl, hT_em⟩), he_T⟩,
          ((hEmitProps fl hfl).2.2 T hT_em).2⟩
    have hImgCard : (F_fin.image flagSet).card = F_fin.card :=
      Finset.card_image_of_injOn (fun fl₁ h₁ fl₂ h₂ hEq =>
        hFlagSetInj fl₁ (Finset.mem_filter.mp h₁).1 fl₂ (Finset.mem_filter.mp h₂).1 hEq)
    exact hBij.trans hImgCard

  
  have hBetweenTwo : ∀ (s_lo s_hi : Finset (Fin K.n)),
      s_lo ⊆ s_hi → (s_hi \ s_lo).card = 2 →
      ∃ u v : Fin K.n,
        insert u s_lo ≠ insert v s_lo ∧
        s_lo ⊂ insert u s_lo ∧ insert u s_lo ⊂ s_hi ∧
        s_lo ⊂ insert v s_lo ∧ insert v s_lo ⊂ s_hi ∧
        ∀ τ : Finset (Fin K.n),
          (s_lo ⊂ τ ∧ τ ⊂ s_hi) ↔ (τ = insert u s_lo ∨ τ = insert v s_lo) := by
    intro s_lo s_hi hsub hdiff
    obtain ⟨u, v, huv, hEqDiff⟩ := Finset.card_eq_two.mp hdiff
    have hu_mem : u ∈ s_hi \ s_lo := hEqDiff ▸ Finset.mem_insert_self u {v}
    have hv_mem : v ∈ s_hi \ s_lo :=
      hEqDiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    obtain ⟨hu_hi, hu_nlo⟩ := Finset.mem_sdiff.mp hu_mem
    obtain ⟨hv_hi, hv_nlo⟩ := Finset.mem_sdiff.mp hv_mem
    have hInsNe : insert u s_lo ≠ insert v s_lo := by
      intro hEq
      have hu_in : u ∈ insert v s_lo := hEq ▸ Finset.mem_insert_self u s_lo
      rcases Finset.mem_insert.mp hu_in with rfl | hu_lo
      · exact huv rfl
      · exact hu_nlo hu_lo
    have hu_ssub_lo : s_lo ⊂ insert u s_lo := Finset.ssubset_insert hu_nlo
    have hv_ssub_lo : s_lo ⊂ insert v s_lo := Finset.ssubset_insert hv_nlo
    have hu_ssub_hi : insert u s_lo ⊂ s_hi := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hu_hi, hsub⟩, fun hEq => ?_⟩
      have hv_in : v ∈ insert u s_lo := hEq.symm ▸ hv_hi
      rcases Finset.mem_insert.mp hv_in with rfl | hv_lo
      · exact huv rfl
      · exact hv_nlo hv_lo
    have hv_ssub_hi : insert v s_lo ⊂ s_hi := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hv_hi, hsub⟩, fun hEq => ?_⟩
      have hu_in : u ∈ insert v s_lo := hEq.symm ▸ hu_hi
      rcases Finset.mem_insert.mp hu_in with rfl | hu_lo
      · exact huv rfl
      · exact hu_nlo hu_lo
    refine ⟨u, v, hInsNe, hu_ssub_lo, hu_ssub_hi, hv_ssub_lo, hv_ssub_hi, fun τ => ⟨?_, ?_⟩⟩
    · rintro ⟨h_lo_τ, h_τ_hi⟩
      obtain ⟨w, hw_τ, hw_nlo⟩ := Finset.exists_of_ssubset h_lo_τ
      obtain ⟨z, hz_hi, hz_nτ⟩ := Finset.exists_of_ssubset h_τ_hi
      have hw_diff : w ∈ s_hi \ s_lo := Finset.mem_sdiff.mpr ⟨h_τ_hi.subset hw_τ, hw_nlo⟩
      have hz_diff : z ∈ s_hi \ s_lo :=
        Finset.mem_sdiff.mpr ⟨hz_hi, fun hz_lo => hz_nτ (h_lo_τ.subset hz_lo)⟩
      rw [hEqDiff] at hw_diff hz_diff
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_diff hz_diff
      rcases hw_diff with rfl | rfl
      · left
        have hz_eq_v : z = v := hz_diff.elim (fun h => absurd (h ▸ hw_τ) hz_nτ) id
        rw [hz_eq_v] at hz_nτ
        ext x
        simp only [Finset.mem_insert]
        constructor
        · intro hx
          by_cases hx_lo : x ∈ s_lo
          · exact Or.inr hx_lo
          · have hx_d : x ∈ s_hi \ s_lo := Finset.mem_sdiff.mpr ⟨h_τ_hi.subset hx, hx_lo⟩
            rw [hEqDiff] at hx_d
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_d
            exact Or.inl (hx_d.elim id (fun hxv => absurd (hxv ▸ hx) hz_nτ))
        · rintro (rfl | hx_lo)
          · exact hw_τ
          · exact h_lo_τ.subset hx_lo
      · right
        have hz_eq_u : z = u := hz_diff.elim id (fun h => absurd (h ▸ hw_τ) hz_nτ)
        rw [hz_eq_u] at hz_nτ
        ext x
        simp only [Finset.mem_insert]
        constructor
        · intro hx
          by_cases hx_lo : x ∈ s_lo
          · exact Or.inr hx_lo
          · have hx_d : x ∈ s_hi \ s_lo := Finset.mem_sdiff.mpr ⟨h_τ_hi.subset hx, hx_lo⟩
            rw [hEqDiff] at hx_d
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_d
            exact Or.inl (hx_d.elim (fun hxu => absurd (hxu ▸ hx) hz_nτ) id)
        · rintro (rfl | hx_lo)
          · exact hw_τ
          · exact h_lo_τ.subset hx_lo
    · rintro (rfl | rfl)
      · exact ⟨hu_ssub_lo, hu_ssub_hi⟩
      · exact ⟨hv_ssub_lo, hv_ssub_hi⟩

  have hSubcaseM012 : ∀ {σ₀ σ₁ σ₂ σ₃ : Finset (Fin K.n)},
      (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K_c →
      ∀ C : Finset (Finset (Fin K.n)),
        C ⊆ flagSet (σ₀, σ₁, σ₂, σ₃) → C.card = 3 →
        (σ₀ ∉ C ∨ σ₁ ∉ C ∨ σ₂ ∉ C) →
        ((sliceFlagsFinset K_c).filter (fun fl => C ⊆ flagSet fl)).card = 2 := by
    intro σ₀ σ₁ σ₂ σ₃ hfl₀ C hC_sub hC3 hMiss
    obtain ⟨_, h0_ne, h01, h12, h23, h3_mem⟩ := Finset.mem_filter.mp hfl₀
    dsimp only at h0_ne h01 h12 h23 h3_mem
    obtain ⟨hc0, hc1, hc2, hc3, _, _, _⟩ := hFlagProps hfl₀
    rcases hMiss with hNot0 | hNot1 | hNot2
    · have hC_eq : C = {σ₁, σ₂, σ₃} := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · have hx_fl := hC_sub hx
          simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hx_fl ⊢
          rcases hx_fl with rfl | h1 | h2 | h3
          · exact absurd hx hNot0
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · calc ({σ₁, σ₂, σ₃} : Finset _).card
              ≤ ({σ₂, σ₃} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({σ₃} : Finset _).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by rw [Finset.card_singleton]
            _ = C.card := hC3.symm
      have hDiff2 : (σ₁ \ ∅).card = 2 := by simpa using hc1
      obtain ⟨u, v, hInsNe, hu_lo, hu_hi, hv_lo, hv_hi, hChar⟩ :=
        hBetweenTwo ∅ σ₁ (Finset.empty_subset σ₁) hDiff2
      let fl_u := (insert u (∅ : Finset (Fin K.n)), σ₁, σ₂, σ₃)
      let fl_v := (insert v (∅ : Finset (Fin K.n)), σ₁, σ₂, σ₃)
      have hFluNe : fl_u ≠ fl_v := fun h => hInsNe (congrArg Prod.fst h)
      have hSetEq : (sliceFlagsFinset K_c).filter (fun fl => C ⊆ flagSet fl) = {fl_u, fl_v} := by
        ext ⟨τ₀, τ₁, τ₂, τ₃⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hfl, hSub⟩
          rw [hC_eq] at hSub
          have e1 : τ₁ = σ₁ :=
            ((hMatchRank hfl σ₁ (hSub (by simp))).2.1 hc1).symm
          have e2 : τ₂ = σ₂ :=
            ((hMatchRank hfl σ₂ (hSub (by simp))).2.2.1 hc2).symm
          have e3 : τ₃ = σ₃ :=
            ((hMatchRank hfl σ₃ (hSub (by simp))).2.2.2 hc3).symm
          subst e1; subst e2; subst e3
          obtain ⟨_, hτ0_ne, hτ01, _, _, _⟩ := Finset.mem_filter.mp hfl
          dsimp only at hτ0_ne hτ01
          have hEmptySsub : (∅ : Finset (Fin K.n)) ⊂ τ₀ := by
            rcases hτ0_ne with ⟨w, hw⟩
            exact Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.empty_subset τ₀, fun h => by rw [← h] at hw; exact Finset.notMem_empty w hw⟩
          rcases (hChar τ₀).mp ⟨hEmptySsub, hτ01⟩ with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h | h) <;> injection h with e0 e1 <;> injection e1 with e1 e2 <;>
            injection e2 with e2 e3 <;> subst e0 e1 e2 e3
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, Finset.mem_insert_self u ∅⟩,
              hu_hi, h12, h23, h3_mem⟩, ?_⟩
            rw [hC_eq]
            intro x hx
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            exact Or.inr hx
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, Finset.mem_insert_self v ∅⟩,
              hv_hi, h12, h23, h3_mem⟩, ?_⟩
            rw [hC_eq]
            intro x hx
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            exact Or.inr hx
      rw [hSetEq, Finset.card_pair hFluNe]
    · have hC_eq : C = {σ₀, σ₂, σ₃} := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · have hx_fl := hC_sub hx
          simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hx_fl ⊢
          rcases hx_fl with h0 | rfl | h2 | h3
          · exact Or.inl h0
          · exact absurd hx hNot1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · calc ({σ₀, σ₂, σ₃} : Finset _).card
              ≤ ({σ₂, σ₃} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({σ₃} : Finset _).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by rw [Finset.card_singleton]
            _ = C.card := hC3.symm
      have h02_sub : σ₀ ⊆ σ₂ := h01.subset.trans h12.subset
      have hDiff2 : (σ₂ \ σ₀).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h02_sub, hc2, hc0]
      obtain ⟨u, v, hInsNe, hu_lo, hu_hi, hv_lo, hv_hi, hChar⟩ :=
        hBetweenTwo σ₀ σ₂ h02_sub hDiff2
      let fl_u := (σ₀, insert u σ₀, σ₂, σ₃)
      let fl_v := (σ₀, insert v σ₀, σ₂, σ₃)
      have hFluNe : fl_u ≠ fl_v := fun h => hInsNe (congrArg (fun x => x.2.1) h)
      have hSetEq : (sliceFlagsFinset K_c).filter (fun fl => C ⊆ flagSet fl) = {fl_u, fl_v} := by
        ext ⟨τ₀, τ₁, τ₂, τ₃⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hfl, hSub⟩
          rw [hC_eq] at hSub
          have e0 : τ₀ = σ₀ :=
            ((hMatchRank hfl σ₀ (hSub (by simp))).1 hc0).symm
          have e2 : τ₂ = σ₂ :=
            ((hMatchRank hfl σ₂ (hSub (by simp))).2.2.1 hc2).symm
          have e3 : τ₃ = σ₃ :=
            ((hMatchRank hfl σ₃ (hSub (by simp))).2.2.2 hc3).symm
          subst e0; subst e2; subst e3
          obtain ⟨_, _, hτ01, hτ12, _, _⟩ := Finset.mem_filter.mp hfl
          dsimp only at hτ01 hτ12
          rcases (hChar τ₁).mp ⟨hτ01, hτ12⟩ with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h | h) <;> injection h with e0 e1 <;> injection e1 with e1 e2 <;>
            injection e2 with e2 e3 <;> subst e0 e1 e2 e3
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, hu_lo, hu_hi, h23, h3_mem⟩, ?_⟩
            rw [hC_eq]
            intro x hx
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            exact hx.elim Or.inl (fun h' => Or.inr (Or.inr h'))
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, hv_lo, hv_hi, h23, h3_mem⟩, ?_⟩
            rw [hC_eq]
            intro x hx
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            exact hx.elim Or.inl (fun h' => Or.inr (Or.inr h'))
      rw [hSetEq, Finset.card_pair hFluNe]
    · have hC_eq : C = {σ₀, σ₁, σ₃} := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · have hx_fl := hC_sub hx
          simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hx_fl ⊢
          rcases hx_fl with h0 | h1 | rfl | h3
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact absurd hx hNot2
          · exact Or.inr (Or.inr h3)
        · calc ({σ₀, σ₁, σ₃} : Finset _).card
              ≤ ({σ₁, σ₃} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({σ₃} : Finset _).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by rw [Finset.card_singleton]
            _ = C.card := hC3.symm
      have h13_sub : σ₁ ⊆ σ₃ := h12.subset.trans h23.subset
      have hDiff2 : (σ₃ \ σ₁).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h13_sub, hc3, hc1]
      obtain ⟨u, v, hInsNe, hu_lo, hu_hi, hv_lo, hv_hi, hChar⟩ :=
        hBetweenTwo σ₁ σ₃ h13_sub hDiff2
      let fl_u := (σ₀, σ₁, insert u σ₁, σ₃)
      let fl_v := (σ₀, σ₁, insert v σ₁, σ₃)
      have hFluNe : fl_u ≠ fl_v := fun h => hInsNe (congrArg (fun x => x.2.2.1) h)
      have hSetEq : (sliceFlagsFinset K_c).filter (fun fl => C ⊆ flagSet fl) = {fl_u, fl_v} := by
        ext ⟨τ₀, τ₁, τ₂, τ₃⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hfl, hSub⟩
          rw [hC_eq] at hSub
          have e0 : τ₀ = σ₀ :=
            ((hMatchRank hfl σ₀ (hSub (by simp))).1 hc0).symm
          have e1 : τ₁ = σ₁ :=
            ((hMatchRank hfl σ₁ (hSub (by simp))).2.1 hc1).symm
          have e3 : τ₃ = σ₃ :=
            ((hMatchRank hfl σ₃ (hSub (by simp))).2.2.2 hc3).symm
          subst e0; subst e1; subst e3
          obtain ⟨_, _, _, hτ12, hτ23, _⟩ := Finset.mem_filter.mp hfl
          dsimp only at hτ12 hτ23
          rcases (hChar τ₂).mp ⟨hτ12, hτ23⟩ with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h | h) <;> injection h with e0 e1 <;> injection e1 with e1 e2 <;>
            injection e2 with e2 e3 <;> subst e0 e1 e2 e3
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, h01, hu_lo, hu_hi, h3_mem⟩, ?_⟩
            rw [hC_eq]
            intro x hx
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, h01, hv_lo, hv_hi, h3_mem⟩, ?_⟩
            rw [hC_eq]
            intro x hx
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
      rw [hSetEq, Finset.card_pair hFluNe]

  have hCardExt4 : ∀ (σ₀ σ₁ σ₂ : Finset (Fin K.n)),
      σ₀.card = 1 → σ₁.card = 2 → σ₂.card = 3 → σ₀ ⊂ σ₁ → σ₁ ⊂ σ₂ →
      ((sliceFlagsFinset K_c).filter (fun fl => ({σ₀, σ₁, σ₂} : Finset _) ⊆ flagSet fl)).card =
      (K.tets.filter (fun t => decide (σ₂ ⊆ tetFinset t))).length := by
    intro σ₀ σ₁ σ₂ hc0 hc1 hc2 h01 h12
    have h0_ne : σ₀.Nonempty := Finset.card_pos.mp (by omega)
    let L_filt := K.tets.filter (fun t => decide (σ₂ ⊆ tetFinset t))
    let L_tets := L_filt.map tetFinset
    have hLNod : L_tets.Nodup :=
      hTetNodup.sublist ((List.filter_sublist).map tetFinset)
    have hLCard : L_tets.toFinset.card = L_filt.length := by
      rw [List.toFinset_card_of_nodup hLNod, List.length_map]
    have hSetEq : (sliceFlagsFinset K_c).filter
          (fun fl => ({σ₀, σ₁, σ₂} : Finset _) ⊆ flagSet fl) =
        L_tets.toFinset.image (fun τ₃ => (σ₀, σ₁, σ₂, τ₃)) := by
      ext ⟨τ₀, τ₁, τ₂, τ₃⟩
      simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨hfl, hSub⟩
        have e0 : τ₀ = σ₀ := ((hMatchRank hfl σ₀ (hSub (by simp))).1 hc0).symm
        have e1 : τ₁ = σ₁ := ((hMatchRank hfl σ₁ (hSub (by simp))).2.1 hc1).symm
        have e2 : τ₂ = σ₂ := ((hMatchRank hfl σ₂ (hSub (by simp))).2.2.1 hc2).symm
        subst e0; subst e1; subst e2
        obtain ⟨_, _, _, _, h23, h3_mem⟩ := Finset.mem_filter.mp hfl
        dsimp only at h23 h3_mem
        rcases List.mem_map.mp h3_mem with ⟨t, ht, ht_eq⟩
        refine ⟨τ₃, List.mem_map.mpr ⟨t, List.mem_filter.mpr
          ⟨ht, decide_eq_true (ht_eq ▸ h23.subset)⟩, ht_eq⟩, rfl⟩
      · rintro ⟨s₃, hs₃, hEq⟩
        injection hEq with e0 e1; injection e1 with e1 e2; injection e2 with e2 e3
        subst e0 e1 e2 e3
        rcases List.mem_map.mp hs₃ with ⟨t, ht_filt, ht_eq⟩
        obtain ⟨ht, hsub_dec⟩ := List.mem_filter.mp ht_filt
        have hsub23 : σ₂ ⊆ s₃ := ht_eq ▸ of_decide_eq_true hsub_dec
        have hc3 : s₃.card = 4 := ht_eq ▸ hTetCard4 t ht
        have hs23 : σ₂ ⊂ s₃ := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub23, fun h => by rw [h] at hc2; omega⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, h01, h12, hs23,
          List.mem_map.mpr ⟨t, ht, ht_eq⟩⟩, ?_⟩
        intro x hx
        simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
    have hInj : Function.Injective
        (fun τ₃ : Finset (Fin K.n) => (σ₀, σ₁, σ₂, τ₃)) := by
      intro x y h
      injection h with _ h1; injection h1 with _ h2; injection h2
    rw [hSetEq, Finset.card_image_of_injective _ hInj, hLCard]

  have hSplit3InFlag : ∀ {σ₀ σ₁ σ₂ σ₃ : Finset (Fin K.n)},
      (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K_c →
      ∀ C : Finset (Finset (Fin K.n)),
        C ⊆ flagSet (σ₀, σ₁, σ₂, σ₃) → C.card = 3 →
        (σ₀ ∉ C ∨ σ₁ ∉ C ∨ σ₂ ∉ C) ∨ C = {σ₀, σ₁, σ₂} := by
    intro σ₀ σ₁ σ₂ σ₃ hfl C hC_sub hC3
    obtain ⟨hc0, hc1, hc2, _, _, _, _⟩ := hFlagProps hfl
    by_cases h0 : σ₀ ∈ C
    · by_cases h1 : σ₁ ∈ C
      · by_cases h2 : σ₂ ∈ C
        · right
          have hSub : ({σ₀, σ₁, σ₂} : Finset _) ⊆ C := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hNe01 : σ₀ ≠ σ₁ := fun h => by rw [h] at hc0; omega
          have hNe02 : σ₀ ≠ σ₂ := fun h => by rw [h] at hc0; omega
          have hNe12 : σ₁ ≠ σ₂ := fun h => by rw [h] at hc1; omega
          have hCard012 : ({σ₀, σ₁, σ₂} : Finset _).card = 3 :=
            Finset.card_eq_three.mpr ⟨σ₀, σ₁, σ₂, hNe01, hNe02, hNe12, rfl⟩
          exact (Finset.eq_of_subset_of_card_le hSub (by rw [hC3, hCard012])).symm
        · exact Or.inl (Or.inr (Or.inr h2))
      · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inl (Or.inl h0)

  have hEdgeDeg : ∀ e ∈ surf2Edges N_S tris_S,
      (tris_S.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris_S.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨he2, T₀, hT₀_mem, he_sub_T₀⟩
    obtain ⟨j₁, j₂, hj12, hEqE⟩ := Finset.card_eq_two.mp he2
    have hDich := (hCompCard2 hj12).1
    rw [← hEqE] at hDich
    rcases hDich with hc3 | hc4
    · obtain ⟨⟨σ₀, σ₁, σ₂, σ₃⟩, hfl₀, hT₀_em⟩ := (hTriMem T₀).mp hT₀_mem
      have hCompSub : comp e ⊆ flagSet (σ₀, σ₁, σ₂, σ₃) :=
        ((hEmitProps _ hfl₀).2.2 T₀ hT₀_em).2 ▸ hCompMono he_sub_T₀
      rcases hSplit3InFlag hfl₀ (comp e) hCompSub hc3 with hMiss | hEq012
      · right
        rw [hCount3 e he2 hc3]
        exact hSubcaseM012 hfl₀ (comp e) hCompSub hc3 hMiss
      · obtain ⟨hc0, hc1, hc2, _, _, _, t, ht, ht_eq⟩ := hFlagProps hfl₀
        obtain ⟨_, _, h01, h12, h23, _⟩ := Finset.mem_filter.mp hfl₀
        dsimp only at h01 h12 h23
        have hSimp2 : K.isSimplexOf σ₂ :=
          ⟨Finset.card_pos.mp (by omega), t, ht, ht_eq ▸ h23.subset⟩
        rw [hCount3 e he2 hc3, hEq012, hCardExt4 σ₀ σ₁ σ₂ hc0 hc1 hc2 h01 h12]
        exact hFace12 σ₂ hc2 hSimp2
    · exact Or.inr (hDiagDeg2 e he hc4)

  
  have hBdryEdges : ∀ e_S : Finset (Fin N_S),
      e_S ∈ surf2BdryEdges N_S tris_S ↔
        ∃ (σ₀ σ₁ f : Finset (Fin K.n)),
          f ∈ tris_D ∧
          σ₀ ∈ sdBdryVerts K.n tris_D ∧
          σ₀.card = 1 ∧ σ₁.card = 2 ∧
          σ₀ ⊂ σ₁ ∧ σ₁ ⊂ f ∧
          ((∃ (h₁ : (f, σ₀) ∈ sdMidpointFinset K_c tris_D)
              (h₂ : (f, σ₁) ∈ sdMidpointFinset K_c tris_D),
              σ₁ ∈ sdBdryVerts K.n tris_D ∧
              e_S = {sliceEquiv K_c tris_D ⟨(f, σ₀), h₁⟩,
                     sliceEquiv K_c tris_D ⟨(f, σ₁), h₂⟩}) ∨
           (∃ (h₁ : (σ₁, σ₀) ∈ sdMidpointFinset K_c tris_D)
              (h₂ : (f, σ₀) ∈ sdMidpointFinset K_c tris_D),
              σ₁ ∈ sdIntVerts K.n tris_D ∧
              e_S = {sliceEquiv K_c tris_D ⟨(σ₁, σ₀), h₁⟩,
                     sliceEquiv K_c tris_D ⟨(f, σ₀), h₂⟩})) := by
    intro e_S
    constructor
    · intro he_bdry
      obtain ⟨he_edge, hlen1⟩ := Finset.mem_filter.mp he_bdry
      rcases (Finset.mem_filter.mp he_edge).2 with ⟨he2, T₀, hT₀_mem, he_sub_T₀⟩
      obtain ⟨j₁, j₂, hj12, hEqE⟩ := Finset.card_eq_two.mp he2
      have hDich := (hCompCard2 hj12).1
      rw [← hEqE] at hDich
      have hc3 : (comp e_S).card = 3 := by
        rcases hDich with hc3 | hc4
        · exact hc3
        · have h2 := hDiagDeg2 e_S he_edge hc4
          omega
      obtain ⟨⟨σ₀, σ₁, σ₂, σ₃⟩, hfl₀, hT₀_em⟩ := (hTriMem T₀).mp hT₀_mem
      have hCompSub : comp e_S ⊆ flagSet (σ₀, σ₁, σ₂, σ₃) :=
        ((hEmitProps _ hfl₀).2.2 T₀ hT₀_em).2 ▸ hCompMono he_sub_T₀
      have hEq012 : comp e_S = {σ₀, σ₁, σ₂} := by
        rcases hSplit3InFlag hfl₀ (comp e_S) hCompSub hc3 with hMiss | hEq
        · have h2 : (tris_S.filter (fun f => decide (e_S ⊆ f))).length = 2 := by
            rw [hCount3 e_S he2 hc3]
            exact hSubcaseM012 hfl₀ (comp e_S) hCompSub hc3 hMiss
          omega
        · exact hEq
      obtain ⟨hc0, hc1, hc2, _, _, _, _⟩ := hFlagProps hfl₀
      obtain ⟨_, h0_ne, h01, h12, _, _⟩ := Finset.mem_filter.mp hfl₀
      dsimp only at h0_ne h01 h12
      have hLenTet1 : (K.tets.filter (fun t => decide (σ₂ ⊆ tetFinset t))).length = 1 := by
        have hcnt := hCount3 e_S he2 hc3
        rw [hlen1, hEq012, hCardExt4 σ₀ σ₁ σ₂ hc0 hc1 hc2 h01 h12] at hcnt
        exact hcnt.symm
      have hσ₂_bdry : K.isBdryFace σ₂ := ⟨hc2, hLenTet1⟩
      have hj1_mem : j₁ ∈ e_S := hEqE ▸ Finset.mem_insert_self j₁ {j₂}
      have ha1_in_012 : (pairOf j₁).1 ∈ ({σ₀, σ₁, σ₂} : Finset _) :=
        hEq012 ▸ Finset.mem_biUnion.mpr ⟨j₁, hj1_mem, by simp⟩
      have ha1_sub_σ₂ : (pairOf j₁).1 ⊆ σ₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_in_012
        rcases ha1_in_012 with h | h | h
        · rw [h]; exact h01.subset.trans h12.subset
        · rw [h]; exact h12.subset
        · rw [h]
      have hσ₂_D : σ₂ ∈ tris_D := hIso σ₂ hσ₂_bdry ⟨(pairOf j₁).1, (hPairMem j₁).1, ha1_sub_σ₂⟩
      have hσ₂_I0 : σ₂ ∈ I₀ := hFaceInI0 σ₂ hσ₂_D
      have hσ₀_disk : σ₀ ∈ sdDiskVerts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, σ₂, hσ₂_D, h01.subset.trans h12.subset⟩
      have hσ₁_disk : σ₁ ∈ sdDiskVerts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono h01.subset, σ₂, hσ₂_D, h12.subset⟩
      have hb1_in_012 : (pairOf j₁).2 ∈ ({σ₀, σ₁, σ₂} : Finset _) :=
        hEq012 ▸ Finset.mem_biUnion.mpr ⟨j₁, hj1_mem, by simp⟩
      have hb1_NI : (pairOf j₁).2 ∉ I₀ := (hPairMem j₁).2.2.1
      have hσ₀_bdry : σ₀ ∈ sdBdryVerts K.n tris_D := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb1_in_012
        rcases hb1_in_012 with hb0 | hb1 | hb2
        · have hbd : σ₀ ∈ sdBdryVerts K.n tris_D := by
            by_contra hnb
            exact hb1_NI (hb0 ▸ Finset.mem_sdiff.mpr ⟨hσ₀_disk, hnb⟩)
          exact hbd
        · have hbd1 : σ₁ ∈ sdBdryVerts K.n tris_D := by
            by_contra hnb
            exact hb1_NI (hb1 ▸ Finset.mem_sdiff.mpr ⟨hσ₁_disk, hnb⟩)
          exact hBdryDown h0_ne h01.subset hbd1
        · exact absurd (hb2 ▸ hσ₂_I0) hb1_NI
      obtain ⟨hσ₀_comb, hσ₀_NI⟩ := hBdryInCombOutI0 σ₀ hσ₀_bdry
      have hMid_20 : (σ₂, σ₀) ∈ sdMidpointFinset K_c tris_D :=
        (hMidMemIff σ₂ σ₀).mpr ⟨hσ₂_I0, hσ₀_comb, hσ₀_NI, Or.inr (h01.trans h12)⟩
      refine ⟨σ₀, σ₁, σ₂, hσ₂_D, hσ₀_bdry, hc0, hc1, h01, h12, ?_⟩
      by_cases hσ₁_bdry : σ₁ ∈ sdBdryVerts K.n tris_D
      · left
        obtain ⟨hσ₁_comb, hσ₁_NI⟩ := hBdryInCombOutI0 σ₁ hσ₁_bdry
        have hMid_21 : (σ₂, σ₁) ∈ sdMidpointFinset K_c tris_D :=
          (hMidMemIff σ₂ σ₁).mpr ⟨hσ₂_I0, hσ₁_comb, hσ₁_NI, Or.inr h12⟩
        refine ⟨hMid_20, hMid_21, hσ₁_bdry, ?_⟩
        have hSubPair : e_S ⊆ {mkMid σ₂ σ₀ hMid_20, mkMid σ₂ σ₁ hMid_21} := by
          intro j hj
          have hjA : (pairOf j).1 ∈ ({σ₀, σ₁, σ₂} : Finset _) :=
            hEq012 ▸ Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
          have hjB : (pairOf j).2 ∈ ({σ₀, σ₁, σ₂} : Finset _) :=
            hEq012 ▸ Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
          have hjAI : (pairOf j).1 ∈ I₀ := (hPairMem j).1
          have hjBNI : (pairOf j).2 ∉ I₀ := (hPairMem j).2.2.1
          have ha_eq : (pairOf j).1 = σ₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hjA
            rcases hjA with h | h | h
            · exact absurd (h ▸ hjAI) hσ₀_NI
            · exact absurd (h ▸ hjAI) hσ₁_NI
            · exact h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjB ⊢
          rcases hjB with hb0 | hb1 | hb2
          · exact Or.inl (hMkPair j ha_eq hb0 hMid_20).symm
          · exact Or.inr (hMkPair j ha_eq hb1 hMid_21).symm
          · exact absurd (hb2 ▸ hσ₂_I0) hjBNI
        exact Finset.eq_of_subset_of_card_le hSubPair
          (le_trans (Finset.card_insert_le _ _) (by simp [he2]))
      · right
        have hσ₁_I0 : σ₁ ∈ I₀ := Finset.mem_sdiff.mpr ⟨hσ₁_disk, hσ₁_bdry⟩
        have hMid_10 : (σ₁, σ₀) ∈ sdMidpointFinset K_c tris_D :=
          (hMidMemIff σ₁ σ₀).mpr ⟨hσ₁_I0, hσ₀_comb, hσ₀_NI, Or.inr h01⟩
        refine ⟨hMid_10, hMid_20, hσ₁_I0, ?_⟩
        have hSubPair : e_S ⊆ {mkMid σ₁ σ₀ hMid_10, mkMid σ₂ σ₀ hMid_20} := by
          intro j hj
          have hjA : (pairOf j).1 ∈ ({σ₀, σ₁, σ₂} : Finset _) :=
            hEq012 ▸ Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
          have hjB : (pairOf j).2 ∈ ({σ₀, σ₁, σ₂} : Finset _) :=
            hEq012 ▸ Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
          have hjAI : (pairOf j).1 ∈ I₀ := (hPairMem j).1
          have hjBNI : (pairOf j).2 ∉ I₀ := (hPairMem j).2.2.1
          have hb_eq : (pairOf j).2 = σ₀ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hjB
            rcases hjB with hb0 | hb1 | hb2
            · exact hb0
            · exact absurd (hb1 ▸ hσ₁_I0) hjBNI
            · exact absurd (hb2 ▸ hσ₂_I0) hjBNI
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjA ⊢
          rcases hjA with ha0 | ha1 | ha2
          · exact absurd (ha0 ▸ hjAI) hσ₀_NI
          · exact Or.inl (hMkPair j ha1 hb_eq hMid_10).symm
          · exact Or.inr (hMkPair j ha2 hb_eq hMid_20).symm
        exact Finset.eq_of_subset_of_card_le hSubPair
          (le_trans (Finset.card_insert_le _ _) (by simp [he2]))
    · rintro ⟨σ₀, σ₁, f, hf_D, _, hc0, hc1, h01, h1f, hType⟩
      obtain ⟨hc2, hf_len1⟩ := hFaces f hf_D
      have hNe01 : σ₀ ≠ σ₁ := fun h => by rw [h] at hc0; omega
      have hNe0f : σ₀ ≠ f := fun h => by rw [h] at hc0; omega
      have hNe1f : σ₁ ≠ f := fun h => by rw [h] at hc1; omega
      have hCard01f : ({σ₀, σ₁, f} : Finset _).card = 3 :=
        Finset.card_eq_three.mpr ⟨σ₀, σ₁, f, hNe01, hNe0f, hNe1f, rfl⟩
      have heCardAndComp : e_S.card = 2 ∧ comp e_S = {σ₀, σ₁, f} := by
        rcases hType with ⟨h₁, h₂, _, rfl⟩ | ⟨h₁, h₂, _, rfl⟩
        · change ({mkMid f σ₀ h₁, mkMid f σ₁ h₂} : Finset (Fin N_S)).card = 2 ∧
            comp {mkMid f σ₀ h₁, mkMid f σ₁ h₂} = {σ₀, σ₁, f}
          have hm_ne : mkMid f σ₀ h₁ ≠ mkMid f σ₁ h₂ := fun h =>
            hNe01 (congrArg Prod.snd ((hPairMk f σ₀ h₁).symm.trans (h ▸ hPairMk f σ₁ h₂)))
          refine ⟨Finset.card_pair hm_ne, ?_⟩
          rw [hCompPair, hPairMk, hPairMk]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | (rfl | rfl))
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (Or.inl rfl)
        · change ({mkMid σ₁ σ₀ h₁, mkMid f σ₀ h₂} : Finset (Fin N_S)).card = 2 ∧
            comp {mkMid σ₁ σ₀ h₁, mkMid f σ₀ h₂} = {σ₀, σ₁, f}
          have hm_ne : mkMid σ₁ σ₀ h₁ ≠ mkMid f σ₀ h₂ := fun h =>
            hNe1f (congrArg Prod.fst ((hPairMk σ₁ σ₀ h₁).symm.trans (h ▸ hPairMk f σ₀ h₂)))
          refine ⟨Finset.card_pair hm_ne, ?_⟩
          rw [hCompPair, hPairMk, hPairMk]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | (rfl | rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
            · exact Or.inl rfl
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr rfl)
      obtain ⟨he2, hCompEq⟩ := heCardAndComp
      have hc3 : (comp e_S).card = 3 := hCompEq ▸ hCard01f
      have hLenS1 : (tris_S.filter (fun T => decide (e_S ⊆ T))).length = 1 := by
        rw [hCount3 e_S he2 hc3, hCompEq, hCardExt4 σ₀ σ₁ f hc0 hc1 hc2 h01 h1f]
        exact hf_len1
      have hExTri : ∃ T₀ ∈ tris_S, e_S ⊆ T₀ := by
        cases hLF : tris_S.filter (fun T => decide (e_S ⊆ T)) with
        | nil => rw [hLF] at hLenS1; simp at hLenS1
        | cons T₀ rest =>
          have hT₀ : T₀ ∈ tris_S.filter (fun T => decide (e_S ⊆ T)) := by
            rw [hLF]; exact List.mem_cons_self
          rw [List.mem_filter] at hT₀
          exact ⟨T₀, hT₀.1, of_decide_eq_true hT₀.2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, hExTri⟩, hLenS1⟩

  
  exact ⟨hBdryEdges, hNe, hNodup, hCard3, hEdgeDeg⟩

