import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part045
import Submission.ConwayDiagram.ZeroHandle.Part066

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1imb_link_lists_and_bdry_star : ∀ (K : ZHCombMan3) (a b : Fin K.n),
      IsFC1CombMan3 K →
      a ≠ b →
      (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
      (∀ f : Finset (Fin K.n), K.isBdryFace f → ¬ (a ∈ f ∧ b ∈ f)) →
      let K' := fc1iMidBisect K a b
      (∀ f' : Finset (Fin (K.n + 1)),
        K'.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc) →
      let lkK := fun v : Fin K.n =>
        (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {v})
      let lkK' := fun v' : Fin K'.n =>
        (K'.tets.filter (fun t' => decide (v' ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v'})
      let C_ab := (K.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
        (fun t => (zhTetFinset t \ {a, b}).image Fin.castSucc)
      let V_ab := Finset.univ.filter (fun u : Fin (K.n + 1) => ∃ s ∈ C_ab, u ∈ s)
      (C_ab ≠ [] ∧ C_ab.Nodup ∧
        (∀ s ∈ C_ab, s.card = 2 ∧ Fin.castSucc a ∉ s ∧ Fin.castSucc b ∉ s) ∧
        IsSimpleGraphConn V_ab C_ab ∧
        (∀ u ∈ V_ab, (C_ab.filter (fun s => decide (u ∈ s))).length = 2) ∧
        lkK' (Fin.last K.n) =
          C_ab.flatMap (fun s => [insert (Fin.castSucc a) s, insert (Fin.castSucc b) s])) ∧
      (lkK' (Fin.castSucc a) = (lkK a).map (fun f => f.image (fc1iRepVert b)) ∧
        ∀ e ∈ surf2BdryEdges K.n (lkK a), b ∉ e) ∧
      (lkK' (Fin.castSucc b) = (lkK b).map (fun f => f.image (fc1iRepVert a)) ∧
        ∀ e ∈ surf2BdryEdges K.n (lkK b), a ∉ e) ∧
      (∀ v : Fin K.n, v ≠ a → v ≠ b →
        lkK' (Fin.castSucc v) = (lkK v).map (fun f => f.image Fin.castSucc) ∨
        (((lkK v).filter (fun f => decide ({a, b} ⊆ f))).length = 2 ∧
          lkK' (Fin.castSucc v) = (lkK v).flatMap (fun f =>
            if a ∈ f ∧ b ∈ f then
              [f.image (fc1iRepVert b), f.image (fc1iRepVert a)]
            else
              [f.image Fin.castSucc]))) ∧
      (∀ v : Fin K.n,
        ((∃ f' : Finset (Fin (K.n + 1)), K'.isBdryFace f' ∧ Fin.castSucc v ∈ f') ↔
          (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f)) ∧
        ((∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
          (∀ e' : Finset (Fin (K.n + 1)),
            (∃ e ∈ surf2BdryEdges K.n (lkK v), e' = e.image Fin.castSucc) ↔
              (e'.card = 2 ∧ Fin.castSucc v ∉ e' ∧ K'.isBdryFace (insert (Fin.castSucc v) e'))) ∧
          K'.closedStar (Fin.castSucc v) ∩ K'.bdryCarrier =
            {w' : Fin (K.n + 1) → ℝ | ∃ f' : Finset (Fin (K.n + 1)),
              K'.isBdryFace f' ∧ Fin.castSucc v ∈ f' ∧ w' ∈ zhSimplexCarrier (K.n + 1) f'})) :=
by
  intro K a b hFC1 hab hEdge hNotBdry K' hBdryIff lkK lkK' C_ab V_ab
  let emit : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
    fun t =>
      if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
        [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
      else
        [fc1iMapTet4 Fin.castSucc t]
  have hTetMap : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro m₁ m₂ g t
    simp only [zhTetFinset, fc1iMapTet4, Finset.image_insert, Finset.image_singleton]
  have hInjRep : ∀ target : Fin K.n, Function.Injective (fc1iRepVert target) := by
    intro target x y hxy
    unfold fc1iRepVert at hxy
    split_ifs at hxy with hx hy hy
    · exact hx.trans hy.symm
    · exact absurd hxy.symm (Fin.castSucc_ne_last y)
    · exact absurd hxy (Fin.castSucc_ne_last x)
    · exact Fin.castSucc_inj.mp hxy
  have hInjCast : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
    Fin.castSucc_injective K.n
  have hRep_mem_last : ∀ (target : Fin K.n) (S : Finset (Fin K.n)),
      Fin.last K.n ∈ S.image (fc1iRepVert target) ↔ target ∈ S := by
    intro target S
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hxS, hxEq⟩
      unfold fc1iRepVert at hxEq
      split_ifs at hxEq with hxt
      · exact hxt ▸ hxS
      · exact absurd hxEq (Fin.castSucc_ne_last x)
    · intro htS
      refine ⟨target, htS, ?_⟩
      simp [fc1iRepVert]
  have hRep_mem_cast : ∀ (target i : Fin K.n) (S : Finset (Fin K.n)),
      Fin.castSucc i ∈ S.image (fc1iRepVert target) ↔ (i ∈ S ∧ i ≠ target) := by
    intro target i S
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hxS, hxEq⟩
      unfold fc1iRepVert at hxEq
      split_ifs at hxEq with hxt
      · exact absurd hxEq.symm (Fin.castSucc_ne_last i)
      · have hxi : x = i := Fin.castSucc_inj.mp hxEq
        subst hxi
        exact ⟨hxS, hxt⟩
    · rintro ⟨hiS, hit⟩
      refine ⟨i, hiS, ?_⟩
      simp [fc1iRepVert, hit]
  have hCast_mem_cast : ∀ (i : Fin K.n) (S : Finset (Fin K.n)),
      Fin.castSucc i ∈ S.image Fin.castSucc ↔ i ∈ S := by
    intro i S
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hxS, hxEq⟩
      exact (Fin.castSucc_inj.mp hxEq) ▸ hxS
    · intro hiS
      exact ⟨i, hiS, rfl⟩
  have hLast_notMem_cast : ∀ (S : Finset (Fin K.n)),
      Fin.last K.n ∉ S.image Fin.castSucc := by
    intro S hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, hxEq⟩
    exact Fin.castSucc_ne_last x hxEq
  have hSdiffImg : ∀ {g : Fin K.n → Fin (K.n + 1)} (hg : Function.Injective g)
      (S : Finset (Fin K.n)) (v : Fin K.n),
      S.image g \ {g v} = (S \ {v}).image g := by
    intro g hg S v
    rw [Finset.image_sdiff S {v} hg, Finset.image_singleton]

  have hNoPoleBdryEdge : ∀ (p q : Fin K.n),
      (∀ f : Finset (Fin K.n), K.isBdryFace f → ¬ (p ∈ f ∧ q ∈ f)) →
      ∀ e ∈ surf2BdryEdges K.n (lkK p), q ∉ e := by
    intro p q hNotPQ e he hq
    have he_pair := Finset.mem_filter.mp he
    have he_edge : e ∈ surf2Edges K.n (lkK p) := he_pair.1
    have he_len1 : ((lkK p).filter (fun f => decide (e ⊆ f))).length = 1 := he_pair.2
    rcases Classical.em (∃ fb : Finset (Fin K.n), K.isBdryFace fb ∧ p ∈ fb) with hExP | hNoExP
    · obtain ⟨_, hBdryE_p, _⟩ := (hFC1.2.2.2.2.2.2 p).2 hExP
      have hBdry_ins : K.isBdryFace (insert p e) := ((hBdryE_p e).mp he).2.2
      exact hNotPQ (insert p e) hBdry_ins
        ⟨Finset.mem_insert_self p e, Finset.mem_insert_of_mem hq⟩
    · have hNoBdryP : ∀ fb : Finset (Fin K.n), K.isBdryFace fb → p ∉ fb :=
        fun fb hfb hp => hNoExP ⟨fb, hfb, hp⟩
      obtain ⟨hClosed_p, _, _⟩ := (hFC1.2.2.2.2.2.2 p).1 hNoBdryP
      have he_len2 : ((lkK p).filter (fun f => decide (e ⊆ f))).length = 2 :=
        hClosed_p.2.2.2.1 e he_edge
      omega
  have hBdryExclA : ∀ e ∈ surf2BdryEdges K.n (lkK a), b ∉ e :=
    hNoPoleBdryEdge a b hNotBdry
  have hBdryExclB : ∀ e ∈ surf2BdryEdges K.n (lkK b), a ∉ e :=
    hNoPoleBdryEdge b a (fun f hf ⟨hb, ha⟩ => hNotBdry f hf ⟨ha, hb⟩)

  let L_ab := K.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))
  let C₀ := L_ab.map (fun t => zhTetFinset t \ {a, b})
  let V₀ := Finset.univ.filter (fun u : Fin K.n => ∃ s₀ ∈ C₀, u ∈ s₀)
  have hCab_eq : C_ab = C₀.map (fun s₀ => s₀.image Fin.castSucc) := by
    symm; exact List.map_map

  obtain ⟨t_e, ht_e, ha_e, hb_e⟩ := hEdge
  have ht_e_Lab : t_e ∈ L_ab :=
    List.mem_filter.mpr ⟨ht_e, decide_eq_true ⟨ha_e, hb_e⟩⟩
  have hCab_ne : C_ab ≠ [] := by
    intro hNil
    have hmem : (zhTetFinset t_e \ {a, b}).image Fin.castSucc ∈ C_ab :=
      List.mem_map_of_mem ht_e_Lab
    rw [hNil] at hmem
    cases hmem
  have hb_vert : b ∈ surf2Verts K.n (lkK a) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, zhTetFinset t_e \ {a}, ?_, ?_⟩
    · exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ht_e, decide_eq_true ha_e⟩)
    · simp [hb_e, hab.symm]

  have hC0_nd : C₀.Nodup := by
    have hSub : L_ab.Sublist K.tets := List.filter_sublist
    have hNd_tet : (L_ab.map zhTetFinset).Nodup :=
      hFC1.2.1.sublist (hSub.map zhTetFinset)
    have hC0_map : C₀ = (L_ab.map zhTetFinset).map (fun S => S \ {a, b}) := by
      symm; exact List.map_map
    rw [hC0_map]
    refine hNd_tet.map_on ?_
    intro S₁ hS₁ S₂ hS₂ hEq
    rcases List.mem_map.mp hS₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hS₂ with ⟨t₂, ht₂, rfl⟩
    have hab₁ : a ∈ zhTetFinset t₁ ∧ b ∈ zhTetFinset t₁ :=
      of_decide_eq_true (List.mem_filter.mp ht₁).2
    have hab₂ : a ∈ zhTetFinset t₂ ∧ b ∈ zhTetFinset t₂ :=
      of_decide_eq_true (List.mem_filter.mp ht₂).2
    have hSub₁ : ({a, b} : Finset (Fin K.n)) ⊆ zhTetFinset t₁ :=
      Finset.insert_subset_iff.mpr ⟨hab₁.1, Finset.singleton_subset_iff.mpr hab₁.2⟩
    have hSub₂ : ({a, b} : Finset (Fin K.n)) ⊆ zhTetFinset t₂ :=
      Finset.insert_subset_iff.mpr ⟨hab₂.1, Finset.singleton_subset_iff.mpr hab₂.2⟩
    calc zhTetFinset t₁
        = zhTetFinset t₁ \ {a, b} ∪ {a, b} := (Finset.sdiff_union_of_subset hSub₁).symm
      _ = zhTetFinset t₂ \ {a, b} ∪ {a, b} := by rw [hEq]
      _ = zhTetFinset t₂ := Finset.sdiff_union_of_subset hSub₂
  have hCab_nd : C_ab.Nodup := by
    rw [hCab_eq]
    exact hC0_nd.map (Finset.image_injective hInjCast)

  have hCab_card : ∀ s ∈ C_ab, s.card = 2 ∧ Fin.castSucc a ∉ s ∧ Fin.castSucc b ∉ s := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht_Lab, rfl⟩
    have ht : t ∈ K.tets := (List.mem_filter.mp ht_Lab).1
    have hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t :=
      of_decide_eq_true (List.mem_filter.mp ht_Lab).2
    have hSub : ({a, b} : Finset (Fin K.n)) ⊆ zhTetFinset t :=
      Finset.insert_subset_iff.mpr ⟨hab_t.1, Finset.singleton_subset_iff.mpr hab_t.2⟩
    have hCardAdd := Finset.card_sdiff_add_card_eq_card hSub
    have hPairCard : ({a, b} : Finset (Fin K.n)).card = 2 := Finset.card_pair hab
    have hTetCard : (zhTetFinset t).card = 4 := hFC1.2.2.1 t ht
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hInjCast]
      omega
    · rw [hCast_mem_cast]
      simp
    · rw [hCast_mem_cast]
      simp

  have hLkEdges_gen : ∀ (ts : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
      (((ts.filter (fun t => decide (a ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {a})).filter
        (fun f => decide (b ∈ f))).map (fun f => f \ {b}) =
      (ts.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {a, b}) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
        by_cases ha : a ∈ zhTetFinset t
        · by_cases hb : b ∈ zhTetFinset t
          · have hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t := ⟨ha, hb⟩
            have hba : b ∈ zhTetFinset t \ {a} := by simp [hb, hab.symm]
            have hSdiff2 : (zhTetFinset t \ {a}) \ {b} = zhTetFinset t \ {a, b} := by
              ext x; simp [and_assoc]
            simp only [List.filter_cons, decide_eq_true ha, decide_eq_true hab_t,
              ↓reduceIte, List.map_cons, decide_eq_true hba, hSdiff2, ih]
          · have hba : b ∉ zhTetFinset t \ {a} := by simp [hb]
            have hnab : ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) := fun h => hb h.2
            simp only [List.filter_cons, decide_eq_true ha, decide_eq_false hnab,
              ↓reduceIte, Bool.false_eq_true, List.map_cons, decide_eq_false hba, ih]
        · have hnab : ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) := fun h => ha h.1
          simp only [List.filter_cons, decide_eq_false ha, decide_eq_false hnab,
            Bool.false_eq_true, ↓reduceIte, ih]
  have hLkEdges_eq :
      (((lkK a).filter (fun f => decide (b ∈ f))).map (fun f => f \ {b})) = C₀ :=
    hLkEdges_gen K.tets

  have hC0_props : IsSimpleGraphConn V₀ C₀ ∧
      ∀ u₀ ∈ V₀, (C₀.filter (fun s₀ => decide (u₀ ∈ s₀))).length = 2 := by
    rcases Classical.em (∃ fb : Finset (Fin K.n), K.isBdryFace fb ∧ a ∈ fb) with hExA | hNoExA
    · obtain ⟨hDisk_a, _, _⟩ := (hFC1.2.2.2.2.2.2 a).2 hExA
      have hLkB := hDisk_a.2.2.2.2.1 b hb_vert
      dsimp only at hLkB
      rw [hLkEdges_eq] at hLkB
      have hNotInBdryE : ¬ ∃ e ∈ surf2BdryEdges K.n (lkK a), b ∈ e := by
        rintro ⟨e, he, hbe⟩
        exact hBdryExclA e he hbe
      exact ⟨hLkB.1, hLkB.2.2 hNotInBdryE⟩
    · have hNoBdryA : ∀ fb : Finset (Fin K.n), K.isBdryFace fb → a ∉ fb :=
        fun fb hfb ha => hNoExA ⟨fb, hfb, ha⟩
      obtain ⟨hClosed_a, _, _⟩ := (hFC1.2.2.2.2.2.2 a).1 hNoBdryA
      have hPair := hClosed_a.2.2.2.2 b hb_vert
      dsimp only at hPair
      rw [hLkEdges_eq] at hPair
      exact hPair
  obtain ⟨hConn₀, hDeg₀⟩ := hC0_props

  have hV_eq : V_ab = V₀.image Fin.castSucc := by
    ext u
    constructor
    · intro hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
      rw [hCab_eq] at hs
      rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
      rcases Finset.mem_image.mp hus with ⟨u₀, hu₀, rfl⟩
      exact Finset.mem_image.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, hs₀, hu₀⟩, rfl⟩
    · intro hu
      rcases Finset.mem_image.mp hu with ⟨u₀, hu₀_V, rfl⟩
      rcases (Finset.mem_filter.mp hu₀_V).2 with ⟨s₀, hs₀, hu₀⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀.image Fin.castSucc, ?_,
        Finset.mem_image_of_mem _ hu₀⟩
      rw [hCab_eq]
      exact List.mem_map_of_mem hs₀
  have hPushWalk : ∀ {x y : Fin K.n},
      Relation.ReflTransGen (fun p q => ∃ c ∈ C₀, p ∈ c ∧ q ∈ c) x y →
      Relation.ReflTransGen (fun p q => ∃ c ∈ C_ab, p ∈ c ∧ q ∈ c)
        (Fin.castSucc x) (Fin.castSucc y) := by
    intro x y hWalk
    induction hWalk with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hStep ih =>
        rcases hStep with ⟨s₀, hs₀, hx_s, hy_s⟩
        refine Relation.ReflTransGen.tail ih ⟨s₀.image Fin.castSucc, ?_,
          Finset.mem_image_of_mem _ hx_s, Finset.mem_image_of_mem _ hy_s⟩
        rw [hCab_eq]
        exact List.mem_map_of_mem hs₀
  have hCab_conn : IsSimpleGraphConn V_ab C_ab := by
    refine ⟨?_, ?_⟩
    · rw [hV_eq]
      exact hConn₀.1.image Fin.castSucc
    · intro u' hu' v' hv'
      rw [hV_eq] at hu' hv'
      rcases Finset.mem_image.mp hu' with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v₀, hv₀, rfl⟩
      exact hPushWalk (hConn₀.2 u₀ hu₀ v₀ hv₀)
  have hCab_deg2 : ∀ u ∈ V_ab, (C_ab.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro u' hu'
    rw [hV_eq] at hu'
    rcases Finset.mem_image.mp hu' with ⟨u₀, hu₀, rfl⟩
    have hLen_gen : ∀ (L : List (Finset (Fin K.n))),
        ((L.map (fun s₀ => s₀.image Fin.castSucc)).filter
          (fun s => decide (Fin.castSucc u₀ ∈ s))).length =
        (L.filter (fun s₀ => decide (u₀ ∈ s₀))).length := by
      intro L
      induction L with
      | nil => rfl
      | cons s₀ L ih =>
          have hIff : Fin.castSucc u₀ ∈ s₀.image Fin.castSucc ↔ u₀ ∈ s₀ :=
            hCast_mem_cast u₀ s₀
          by_cases hm : u₀ ∈ s₀
          · have hm' : Fin.castSucc u₀ ∈ s₀.image Fin.castSucc := hIff.mpr hm
            simp only [List.map_cons, List.filter_cons, decide_eq_true hm,
              decide_eq_true hm', ↓reduceIte, List.length_cons, ih]
          · have hm' : Fin.castSucc u₀ ∉ s₀.image Fin.castSucc := mt hIff.mp hm
            simp only [List.map_cons, List.filter_cons, decide_eq_false hm,
              decide_eq_false hm', Bool.false_eq_true, ↓reduceIte, ih]
    rw [hCab_eq, hLen_gen C₀]
    exact hDeg₀ u₀ hu₀

  have hSusp_gen : ∀ (ts : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
      (((ts.flatMap emit).filter (fun t' => decide (Fin.last K.n ∈ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {Fin.last K.n})) =
      (((ts.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
        (fun t => (zhTetFinset t \ {a, b}).image Fin.castSucc)).flatMap
        (fun s => [insert (Fin.castSucc a) s, insert (Fin.castSucc b) s])) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
        rw [List.flatMap_cons, List.filter_append, List.map_append]
        by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
        · have hemit : emit t = [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t] :=
            if_pos hab_t
          have hm1 : Fin.last K.n ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
            rw [hTetMap, hRep_mem_last]; exact hab_t.2
          have hm2 : Fin.last K.n ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
            rw [hTetMap, hRep_mem_last]; exact hab_t.1
          have hSet1 : zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) \ {Fin.last K.n} =
              insert (Fin.castSucc a) ((zhTetFinset t \ {a, b}).image Fin.castSucc) := by
            ext y
            refine Fin.lastCases ?_ (fun i => ?_) y
            · simp only [Finset.mem_sdiff, Finset.mem_singleton_self, not_true_eq_false,
                and_false, Finset.mem_insert, (Fin.castSucc_ne_last a).symm,
                hLast_notMem_cast, or_self]
            · rw [Finset.mem_sdiff, hTetMap, hRep_mem_cast, Finset.mem_singleton,
                Finset.mem_insert, Fin.castSucc_inj, hCast_mem_cast]
              simp only [Fin.castSucc_ne_last, not_false_eq_true, and_true,
                Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
              constructor
              · rintro ⟨hi, hib⟩
                by_cases hia : i = a
                · exact Or.inl hia
                · exact Or.inr ⟨hi, hia, hib⟩
              · rintro (rfl | ⟨hi, _, hib⟩)
                · exact ⟨hab_t.1, hab⟩
                · exact ⟨hi, hib⟩
          have hSet2 : zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) \ {Fin.last K.n} =
              insert (Fin.castSucc b) ((zhTetFinset t \ {a, b}).image Fin.castSucc) := by
            ext y
            refine Fin.lastCases ?_ (fun i => ?_) y
            · simp only [Finset.mem_sdiff, Finset.mem_singleton_self, not_true_eq_false,
                and_false, Finset.mem_insert, (Fin.castSucc_ne_last b).symm,
                hLast_notMem_cast, or_self]
            · rw [Finset.mem_sdiff, hTetMap, hRep_mem_cast, Finset.mem_singleton,
                Finset.mem_insert, Fin.castSucc_inj, hCast_mem_cast]
              simp only [Fin.castSucc_ne_last, not_false_eq_true,
                and_true, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
              constructor
              · rintro ⟨hi, hia⟩
                by_cases hib : i = b
                · exact Or.inl hib
                · exact Or.inr ⟨hi, hia, hib⟩
              · rintro (rfl | ⟨hi, hia, _⟩)
                · exact ⟨hab_t.2, hab.symm⟩
                · exact ⟨hi, hia⟩
          rw [hemit]
          simp only [List.filter_cons, decide_eq_true hm1, decide_eq_true hm2,
            decide_eq_true hab_t, ↓reduceIte, List.filter_nil, List.map_cons,
            List.map_nil, List.flatMap_cons, List.cons_append, List.nil_append,
            hSet1, hSet2, ih]
        · have hemit : emit t = [fc1iMapTet4 Fin.castSucc t] := if_neg hab_t
          have hm0 : Fin.last K.n ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
            rw [hTetMap]; exact hLast_notMem_cast _
          rw [hemit]
          simp only [List.filter_cons, decide_eq_false hm0, decide_eq_false hab_t,
            Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil,
            List.nil_append, ih]
  have hLkLast_eq : lkK' (Fin.last K.n) =
      C_ab.flatMap (fun s => [insert (Fin.castSucc a) s, insert (Fin.castSucc b) s]) :=
    hSusp_gen K.tets

  have hLkA_gen : ∀ (ts : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
      (((ts.flatMap emit).filter (fun t' => decide (Fin.castSucc a ∈ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {Fin.castSucc a})) =
      ((ts.filter (fun t => decide (a ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {a})).map (fun f => f.image (fc1iRepVert b)) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
        rw [List.flatMap_cons, List.filter_append, List.map_append]
        by_cases ha : a ∈ zhTetFinset t
        · by_cases hb : b ∈ zhTetFinset t
          · have hemit : emit t = [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t] :=
              if_pos ⟨ha, hb⟩
            have hm1 : Fin.castSucc a ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
              rw [hTetMap, hRep_mem_cast]; exact ⟨ha, hab⟩
            have hm2 : Fin.castSucc a ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
              rw [hTetMap, hRep_mem_cast]; simp
            have hRep_ba : fc1iRepVert b a = Fin.castSucc a := if_neg hab
            have hSet1 : zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) \ {Fin.castSucc a} =
                (zhTetFinset t \ {a}).image (fc1iRepVert b) := by
              rw [hTetMap, ← hRep_ba, hSdiffImg (hInjRep b)]
            rw [hemit]
            simp only [List.filter_cons, decide_eq_true hm1, decide_eq_false hm2,
              decide_eq_true ha, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
              List.map_cons, List.map_nil, List.cons_append, List.nil_append, hSet1, ih]
          · have hnab : ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) := fun h => hb h.2
            have hemit : emit t = [fc1iMapTet4 Fin.castSucc t] := if_neg hnab
            have hm0 : Fin.castSucc a ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
              rw [hTetMap, hCast_mem_cast]; exact ha
            have hSet0 : zhTetFinset (fc1iMapTet4 Fin.castSucc t) \ {Fin.castSucc a} =
                (zhTetFinset t \ {a}).image (fc1iRepVert b) := by
              rw [hTetMap, hSdiffImg hInjCast]
              refine Finset.image_congr (fun x hx => ?_)
              have hxb : x ≠ b := fun hEq => hb (hEq ▸ (Finset.mem_sdiff.mp hx).1)
              simp [fc1iRepVert, hxb]
            rw [hemit]
            simp only [List.filter_cons, decide_eq_true hm0, decide_eq_true ha,
              ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append, hSet0, ih]
        · have hnab : ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) := fun h => ha h.1
          have hemit : emit t = [fc1iMapTet4 Fin.castSucc t] := if_neg hnab
          have hm0 : Fin.castSucc a ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
            rw [hTetMap, hCast_mem_cast]; exact ha
          rw [hemit]
          simp only [List.filter_cons, decide_eq_false hm0, decide_eq_false ha,
            Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil,
            List.nil_append, ih]
  have hLkA_eq : lkK' (Fin.castSucc a) = (lkK a).map (fun f => f.image (fc1iRepVert b)) :=
    hLkA_gen K.tets

  have hLkB_gen : ∀ (ts : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
      (((ts.flatMap emit).filter (fun t' => decide (Fin.castSucc b ∈ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {Fin.castSucc b})) =
      ((ts.filter (fun t => decide (b ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {b})).map (fun f => f.image (fc1iRepVert a)) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
        rw [List.flatMap_cons, List.filter_append, List.map_append]
        by_cases hb : b ∈ zhTetFinset t
        · by_cases ha : a ∈ zhTetFinset t
          · have hemit : emit t = [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t] :=
              if_pos ⟨ha, hb⟩
            have hm1 : Fin.castSucc b ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
              rw [hTetMap, hRep_mem_cast]; simp
            have hm2 : Fin.castSucc b ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
              rw [hTetMap, hRep_mem_cast]; exact ⟨hb, hab.symm⟩
            have hRep_ab : fc1iRepVert a b = Fin.castSucc b := if_neg hab.symm
            have hSet2 : zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) \ {Fin.castSucc b} =
                (zhTetFinset t \ {b}).image (fc1iRepVert a) := by
              rw [hTetMap, ← hRep_ab, hSdiffImg (hInjRep a)]
            rw [hemit]
            simp only [List.filter_cons, decide_eq_false hm1, decide_eq_true hm2,
              decide_eq_true hb, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
              List.map_cons, List.map_nil, List.cons_append, List.nil_append, hSet2, ih]
          · have hnab : ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) := fun h => ha h.1
            have hemit : emit t = [fc1iMapTet4 Fin.castSucc t] := if_neg hnab
            have hm0 : Fin.castSucc b ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
              rw [hTetMap, hCast_mem_cast]; exact hb
            have hSet0 : zhTetFinset (fc1iMapTet4 Fin.castSucc t) \ {Fin.castSucc b} =
                (zhTetFinset t \ {b}).image (fc1iRepVert a) := by
              rw [hTetMap, hSdiffImg hInjCast]
              refine Finset.image_congr (fun x hx => ?_)
              have hxa : x ≠ a := fun hEq => ha (hEq ▸ (Finset.mem_sdiff.mp hx).1)
              simp [fc1iRepVert, hxa]
            rw [hemit]
            simp only [List.filter_cons, decide_eq_true hm0, decide_eq_true hb,
              ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append, hSet0, ih]
        · have hnab : ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) := fun h => hb h.2
          have hemit : emit t = [fc1iMapTet4 Fin.castSucc t] := if_neg hnab
          have hm0 : Fin.castSucc b ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
            rw [hTetMap, hCast_mem_cast]; exact hb
          rw [hemit]
          simp only [List.filter_cons, decide_eq_false hm0, decide_eq_false hb,
            Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil,
            List.nil_append, ih]
  have hLkB_eq : lkK' (Fin.castSucc b) = (lkK b).map (fun f => f.image (fc1iRepVert a)) :=
    hLkB_gen K.tets

  have hLkOther : ∀ v : Fin K.n, v ≠ a → v ≠ b →
      lkK' (Fin.castSucc v) = (lkK v).map (fun f => f.image Fin.castSucc) ∨
      (((lkK v).filter (fun f => decide ({a, b} ⊆ f))).length = 2 ∧
        lkK' (Fin.castSucc v) = (lkK v).flatMap (fun f =>
          if a ∈ f ∧ b ∈ f then
            [f.image (fc1iRepVert b), f.image (fc1iRepVert a)]
          else
            [f.image Fin.castSucc])) := by
    intro v hva hvb
    let step_v : Finset (Fin K.n) → List (Finset (Fin (K.n + 1))) := fun f =>
      if a ∈ f ∧ b ∈ f then
        [f.image (fc1iRepVert b), f.image (fc1iRepVert a)]
      else
        [f.image Fin.castSucc]
    have hLkV_gen : ∀ (ts : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
        (((ts.flatMap emit).filter (fun t' => decide (Fin.castSucc v ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {Fin.castSucc v})) =
        ((ts.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})).flatMap step_v := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t ts ih =>
          rw [List.flatMap_cons, List.filter_append, List.map_append]
          by_cases hv : v ∈ zhTetFinset t
          · by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
            · have hemit : emit t = [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t] :=
                if_pos hab_t
              have hm1 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
                rw [hTetMap, hRep_mem_cast]; exact ⟨hv, hvb⟩
              have hm2 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
                rw [hTetMap, hRep_mem_cast]; exact ⟨hv, hva⟩
              have hRep_bv : fc1iRepVert b v = Fin.castSucc v := if_neg hvb
              have hRep_av : fc1iRepVert a v = Fin.castSucc v := if_neg hva
              have hSet1 : zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) \ {Fin.castSucc v} =
                  (zhTetFinset t \ {v}).image (fc1iRepVert b) := by
                rw [hTetMap, ← hRep_bv, hSdiffImg (hInjRep b)]
              have hSet2 : zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) \ {Fin.castSucc v} =
                  (zhTetFinset t \ {v}).image (fc1iRepVert a) := by
                rw [hTetMap, ← hRep_av, hSdiffImg (hInjRep a)]
              have hab_f : a ∈ zhTetFinset t \ {v} ∧ b ∈ zhTetFinset t \ {v} :=
                ⟨Finset.mem_sdiff.mpr ⟨hab_t.1, by simp [hva.symm]⟩,
                 Finset.mem_sdiff.mpr ⟨hab_t.2, by simp [hvb.symm]⟩⟩
              have hStep : step_v (zhTetFinset t \ {v}) =
                  [(zhTetFinset t \ {v}).image (fc1iRepVert b),
                   (zhTetFinset t \ {v}).image (fc1iRepVert a)] := if_pos hab_f
              rw [hemit]
              simp only [List.filter_cons, decide_eq_true hm1, decide_eq_true hm2,
                decide_eq_true hv, ↓reduceIte, List.filter_nil, List.map_cons,
                List.map_nil, List.flatMap_cons, List.cons_append, List.nil_append,
                hSet1, hSet2, hStep, ih]
            · have hemit : emit t = [fc1iMapTet4 Fin.castSucc t] := if_neg hab_t
              have hm0 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                rw [hTetMap, hCast_mem_cast]; exact hv
              have hSet0 : zhTetFinset (fc1iMapTet4 Fin.castSucc t) \ {Fin.castSucc v} =
                  (zhTetFinset t \ {v}).image Fin.castSucc := by
                rw [hTetMap, hSdiffImg hInjCast]
              have hnab_f : ¬ (a ∈ zhTetFinset t \ {v} ∧ b ∈ zhTetFinset t \ {v}) := by
                rintro ⟨ha_s, hb_s⟩
                exact hab_t ⟨(Finset.mem_sdiff.mp ha_s).1, (Finset.mem_sdiff.mp hb_s).1⟩
              have hStep : step_v (zhTetFinset t \ {v}) =
                  [(zhTetFinset t \ {v}).image Fin.castSucc] := if_neg hnab_f
              rw [hemit]
              simp only [List.filter_cons, decide_eq_true hm0, decide_eq_true hv,
                ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
                List.flatMap_cons, List.cons_append, List.nil_append,
                hSet0, hStep, ih]
          · by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
            · have hemit : emit t = [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t] :=
                if_pos hab_t
              have hm1 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
                rw [hTetMap, hRep_mem_cast]; exact fun h => hv h.1
              have hm2 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
                rw [hTetMap, hRep_mem_cast]; exact fun h => hv h.1
              rw [hemit]
              simp only [List.filter_cons, decide_eq_false hm1, decide_eq_false hm2,
                decide_eq_false hv, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
                List.map_nil, List.nil_append, ih]
            · have hemit : emit t = [fc1iMapTet4 Fin.castSucc t] := if_neg hab_t
              have hm0 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                rw [hTetMap, hCast_mem_cast]; exact hv
              rw [hemit]
              simp only [List.filter_cons, decide_eq_false hm0, decide_eq_false hv,
                Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil,
                List.nil_append, ih]
    have hLkV_eq : lkK' (Fin.castSucc v) = (lkK v).flatMap step_v := hLkV_gen K.tets
    rcases Classical.em (∃ f₀ ∈ lkK v, a ∈ f₀ ∧ b ∈ f₀) with ⟨f₀, hf₀, ha_f, hb_f⟩ | hNoEx
    · right
      refine ⟨?_, hLkV_eq⟩
      have he_sub : ({a, b} : Finset (Fin K.n)) ⊆ f₀ :=
        Finset.insert_subset_iff.mpr ⟨ha_f, Finset.singleton_subset_iff.mpr hb_f⟩
      have he_edge : ({a, b} : Finset (Fin K.n)) ∈ surf2Edges K.n (lkK v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, f₀, hf₀, he_sub⟩
      rcases Classical.em (∃ fb : Finset (Fin K.n), K.isBdryFace fb ∧ v ∈ fb) with hExV | hNoExV
      · obtain ⟨hDisk_v, hBdryE_v, _⟩ := (hFC1.2.2.2.2.2.2 v).2 hExV
        rcases hDisk_v.2.2.2.1 {a, b} he_edge with hLen1 | hLen2
        · exfalso
          have he_bdry : ({a, b} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n (lkK v) :=
            Finset.mem_filter.mpr ⟨he_edge, hLen1⟩
          have hBdry_ins : K.isBdryFace (insert v {a, b}) := ((hBdryE_v {a, b}).mp he_bdry).2.2
          exact hNotBdry (insert v {a, b}) hBdry_ins
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self a {b}),
             Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
        · exact hLen2
      · have hNoBdryV : ∀ fb : Finset (Fin K.n), K.isBdryFace fb → v ∉ fb :=
          fun fb hfb hv => hNoExV ⟨fb, hfb, hv⟩
        obtain ⟨hClosed_v, _, _⟩ := (hFC1.2.2.2.2.2.2 v).1 hNoBdryV
        exact hClosed_v.2.2.2.1 {a, b} he_edge
    · left
      have hNoSplit : ∀ (L : List (Finset (Fin K.n))),
          (∀ f ∈ L, ¬ (a ∈ f ∧ b ∈ f)) →
          L.flatMap step_v = L.map (fun f => f.image Fin.castSucc) := by
        intro L hL
        induction L with
        | nil => rfl
        | cons f fs ih =>
            have hf_not : ¬ (a ∈ f ∧ b ∈ f) := hL f List.mem_cons_self
            have hStep : step_v f = [f.image Fin.castSucc] := if_neg hf_not
            rw [List.flatMap_cons, hStep, List.singleton_append, List.map_cons,
              ih (fun g hg => hL g (List.mem_cons_of_mem _ hg))]
      exact hLkV_eq.trans (hNoSplit (lkK v) (fun f hf hab_f => hNoEx ⟨f, hf, hab_f⟩))

  have hBdryV : ∀ v : Fin K.n,
      ((∃ f' : Finset (Fin (K.n + 1)), K'.isBdryFace f' ∧ Fin.castSucc v ∈ f') ↔
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f)) ∧
      ((∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
        (∀ e' : Finset (Fin (K.n + 1)),
          (∃ e ∈ surf2BdryEdges K.n (lkK v), e' = e.image Fin.castSucc) ↔
            (e'.card = 2 ∧ Fin.castSucc v ∉ e' ∧ K'.isBdryFace (insert (Fin.castSucc v) e'))) ∧
        K'.closedStar (Fin.castSucc v) ∩ K'.bdryCarrier =
          {w' : Fin (K.n + 1) → ℝ | ∃ f' : Finset (Fin (K.n + 1)),
            K'.isBdryFace f' ∧ Fin.castSucc v ∈ f' ∧ w' ∈ zhSimplexCarrier (K.n + 1) f'}) := by
    intro v
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨f', hf', hv'⟩
        rcases (hBdryIff f').mp hf' with ⟨f, hf, rfl⟩
        exact ⟨f, hf, (hCast_mem_cast v f).mp hv'⟩
      · rintro ⟨f, hf, hv⟩
        exact ⟨f.image Fin.castSucc, (hBdryIff _).mpr ⟨f, hf, rfl⟩,
          Finset.mem_image_of_mem Fin.castSucc hv⟩
    · intro hExV
      obtain ⟨_, hBdryE_v, hStar_v⟩ := (hFC1.2.2.2.2.2.2 v).2 hExV
      refine ⟨?_, ?_⟩
      · intro e'
        constructor
        · rintro ⟨e, he, rfl⟩
          obtain ⟨he_card, hv_not, hBdry_ins⟩ := (hBdryE_v e).mp he
          refine ⟨Finset.card_image_of_injective e hInjCast ▸ he_card, ?_, ?_⟩
          · rw [hCast_mem_cast]; exact hv_not
          · exact (hBdryIff _).mpr ⟨insert v e, hBdry_ins,
              (Finset.image_insert Fin.castSucc v e).symm⟩
        · rintro ⟨he'_card, hv'_not, hf'_bdry⟩
          rcases (hBdryIff (insert (Fin.castSucc v) e')).mp hf'_bdry with ⟨f, hf_bdry, hf_eq⟩
          have hv_f : v ∈ f := by
            have hmem : Fin.castSucc v ∈ f.image Fin.castSucc :=
              hf_eq ▸ Finset.mem_insert_self (Fin.castSucc v) e'
            exact (hCast_mem_cast v f).mp hmem
          let e : Finset (Fin K.n) := f.erase v
          have he_img : e.image Fin.castSucc = e' := by
            dsimp [e]
            rw [Finset.image_erase hInjCast f v, ← hf_eq, Finset.erase_insert hv'_not]
          have he_card : e.card = 2 := by
            have hci := Finset.card_image_of_injective e hInjCast
            rw [he_img] at hci
            exact hci.symm.trans he'_card
          have hv_not_e : v ∉ e := Finset.notMem_erase v f
          have hIns_eq : insert v e = f := Finset.insert_erase hv_f
          have he_bdry : e ∈ surf2BdryEdges K.n (lkK v) :=
            (hBdryE_v e).mpr ⟨he_card, hv_not_e, hIns_eq.symm ▸ hf_bdry⟩
          exact ⟨e, he_bdry, he_img.symm⟩
      · ext w'
        constructor
        · rintro ⟨hw'_star, hw'_bdry⟩
          rcases hw'_bdry with ⟨f₀', hf₀'_bdry, hw'_f₀'⟩
          rcases (hBdryIff f₀').mp hf₀'_bdry with ⟨f₀, hf₀_bdry, hf₀'_eq⟩
          have hw'_last : w' (Fin.last K.n) = 0 := by
            apply hw'_f₀'.2.2 (Fin.last K.n)
            intro hmem
            have hmem' : Fin.last K.n ∈ f₀.image Fin.castSucc := hf₀'_eq ▸ hmem
            exact hLast_notMem_cast f₀ hmem'
          let w₀ : Fin K.n → ℝ := fun i => w' (Fin.castSucc i)
          have hw₀_nonneg : ∀ i : Fin K.n, 0 ≤ w₀ i :=
            fun i => hw'_f₀'.1 (Fin.castSucc i)
          have hw'_sum1 : ∑ j : Fin (K.n + 1), w' j = 1 := hw'_f₀'.2.1
          have hw₀_sum : ∑ i : Fin K.n, w₀ i = 1 := by
            have hSum := Fin.sum_univ_castSucc w'
            rw [hw'_sum1, hw'_last, add_zero] at hSum
            exact hSum.symm
          have hw₀_bdry : w₀ ∈ K.bdryCarrier := by
            refine ⟨f₀, hf₀_bdry, hw₀_nonneg, hw₀_sum, ?_⟩
            intro i hi_not
            apply hw'_f₀'.2.2 (Fin.castSucc i)
            intro hmem
            have hmem' : Fin.castSucc i ∈ f₀.image Fin.castSucc := hf₀'_eq ▸ hmem
            exact hi_not ((hCast_mem_cast i f₀).mp hmem')
          rcases hw'_star with ⟨t', ht'_mem, hv'_t', hw'_t'⟩
          have ht'_flat : t' ∈ K.tets.flatMap emit := ht'_mem
          rcases List.mem_flatMap.mp ht'_flat with ⟨t, ht_mem, ht'_emit⟩
          have hCastBack : ∀ i : Fin K.n, Fin.castSucc i ∈ zhTetFinset t' → i ∈ zhTetFinset t := by
            intro i hi_t'
            let t'₀ : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) := t'
            have hi_t'₀ : Fin.castSucc i ∈ zhTetFinset t'₀ := hi_t'
            have ht'_if : t'₀ ∈
                (if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
                  [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
                else
                  [fc1iMapTet4 Fin.castSucc t]) := ht'_emit
            split_ifs at ht'_if with hab_t
            · rcases List.mem_cons.mp ht'_if with h1 | h2
              · rw [h1, hTetMap, hRep_mem_cast] at hi_t'₀; exact hi_t'₀.1
              · rcases List.mem_cons.mp h2 with h2' | hnil
                · rw [h2', hTetMap, hRep_mem_cast] at hi_t'₀; exact hi_t'₀.1
                · cases hnil
            · rcases List.mem_cons.mp ht'_if with h0 | hnil
              · rw [h0, hTetMap, hCast_mem_cast] at hi_t'₀; exact hi_t'₀
              · cases hnil
          have hw₀_star : w₀ ∈ K.closedStar v := by
            refine ⟨t, ht_mem, hCastBack v hv'_t', hw₀_nonneg, hw₀_sum, ?_⟩
            intro i hi_not
            exact hw'_t'.2.2 (Fin.castSucc i) (mt (hCastBack i) hi_not)
          have hw₀_mem : w₀ ∈ K.closedStar v ∩ K.bdryCarrier := ⟨hw₀_star, hw₀_bdry⟩
          rw [hStar_v] at hw₀_mem
          rcases hw₀_mem with ⟨f_v, hf_v_bdry, hv_fv, hw₀_fv⟩
          refine ⟨f_v.image Fin.castSucc, (hBdryIff _).mpr ⟨f_v, hf_v_bdry, rfl⟩,
            Finset.mem_image_of_mem Fin.castSucc hv_fv, hw'_f₀'.1, hw'_sum1, ?_⟩
          intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · intro _; exact hw'_last
          · intro hj_not
            have hi_not : i ∉ f_v := fun hi => hj_not (Finset.mem_image_of_mem Fin.castSucc hi)
            exact hw₀_fv.2.2 i hi_not
        · rintro ⟨f', hf'_bdry, hv'_f', hw'_f'⟩
          refine ⟨?_, ⟨f', hf'_bdry, hw'_f'⟩⟩
          have hLen1 : (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 :=
            hf'_bdry.2
          cases hFilt : K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) with
          | nil =>
              rw [hFilt] at hLen1
              cases hLen1
          | cons t' ts' =>
              have ht'_in : t' ∈ K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) :=
                hFilt ▸ List.mem_cons_self
              have ht'_mem : t' ∈ K'.tets := (List.mem_filter.mp ht'_in).1
              have hf'_sub : f' ⊆ zhTetFinset t' :=
                of_decide_eq_true (List.mem_filter.mp ht'_in).2
              refine ⟨t', ht'_mem, hf'_sub hv'_f', hw'_f'.1, hw'_f'.2.1, ?_⟩
              intro j hj_not
              exact hw'_f'.2.2 j (fun hj => hj_not (hf'_sub hj))

  exact ⟨⟨hCab_ne, hCab_nd, hCab_card, hCab_conn, hCab_deg2, hLkLast_eq⟩,
    ⟨hLkA_eq, hBdryExclA⟩, ⟨hLkB_eq, hBdryExclB⟩, hLkOther, hBdryV⟩


theorem fc1imb_carrier_and_shell_geom : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (a b : Fin K.n),
      IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
      a ≠ b →
      let K' := fc1iMidBisect K a b
      let ι' := fc1iMidIncl ι_K a b
      let f_minus' := f_minus_K.image Fin.castSucc
      (∀ f' : Finset (Fin (K.n + 1)),
        K'.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc) →
      IsPreconnected K'.carrier ∧
      Set.InjOn ι' K'.carrier ∧
      ι' '' K'.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
      ι' '' K'.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
      K'.isBdryFace f_minus' ∧
      zhSimplexCarrier K'.n f_minus' ⊆ K'.bdryCarrier ∧
      ι' '' zhSimplexCarrier K'.n f_minus' =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
      (∃ A_mK' : R3 →ᵃ[ℝ] (Fin K'.n → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_mK' u ∈ zhSimplexCarrier K'.n f_minus' ∧
          ι' (A_mK' u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
      (∀ i : Fin K.n, ι' (Pi.single (Fin.castSucc i) 1) = ι_K (Pi.single i 1)) ∧
      ι' (Pi.single (Fin.last K.n) 1) =
        (1 / 2 : ℝ) • ι_K (Pi.single a 1) + (1 / 2 : ℝ) • ι_K (Pi.single b 1) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K a b hShell hab K' ι' f_minus' hBdryIff
  rcases hShell with
    ⟨_hFC1, hPre_K, hInj_K, hCarr_K, hBdryCarr_K, hf_minus_bdry, _hf_minus_sub,
     hf_minus_img, ⟨A_mK, hAmK⟩⟩
  let m : Fin (K.n + 1) := Fin.last K.n
  let π : (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) :=
    { toFun := fun w' i =>
        w' (Fin.castSucc i) +
          w' m * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0))
      map_add' := fun u v => by
        ext i
        simp only [Pi.add_apply]
        ring
      map_smul' := fun r u => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let σ_inv : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ) := fun w =>
    let μ : ℝ := min (w a) (w b)
    Fin.lastCases (2 * μ) (fun i =>
      w i - ((if i = a then μ else 0) + (if i = b then μ else 0)))
  let extZero : (Fin K.n → ℝ) →ₗ[ℝ] (Fin (K.n + 1) → ℝ) :=
    { toFun := fun w => Fin.lastCases (0 : ℝ) w
      map_add' := fun u v => by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [Fin.lastCases_last]
        · simp [Fin.lastCases_castSucc]
      map_smul' := fun r u => by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [Fin.lastCases_last]
        · simp [Fin.lastCases_castSucc] }
  have hext_last : ∀ w : Fin K.n → ℝ, extZero w (Fin.last K.n) = 0 := by
    intro w
    simp [extZero, Fin.lastCases_last]
  have hext_cast : ∀ (w : Fin K.n → ℝ) (i : Fin K.n), extZero w (Fin.castSucc i) = w i := by
    intro w i
    simp [extZero, Fin.lastCases_castSucc]
  have hσ_last : ∀ w : Fin K.n → ℝ, σ_inv w (Fin.last K.n) = 2 * min (w a) (w b) := by
    intro w
    simp [σ_inv, Fin.lastCases_last]
  have hσ_cast : ∀ (w : Fin K.n → ℝ) (i : Fin K.n),
      σ_inv w (Fin.castSucc i) =
        w i - ((if i = a then min (w a) (w b) else 0) + (if i = b then min (w a) (w b) else 0)) := by
    intro w i
    simp [σ_inv, Fin.lastCases_castSucc]

  have hBasis_vec : ∀ w : Fin K.n → ℝ, w = ∑ i : Fin K.n, w i • Pi.single i (1 : ℝ) := by
    intro w
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hBasis_ι : ∀ w : Fin K.n → ℝ, ι_K w = ∑ i : Fin K.n, w i • ι_K (Pi.single i 1) := by
    intro w
    conv_lhs => rw [hBasis_vec w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  have hπ_decomp : ∀ w' : Fin (K.n + 1) → ℝ,
      π w' = (fun i => w' (Fin.castSucc i)) +
        w' m • ((1 / 2 : ℝ) • (Pi.single a (1 : ℝ) : Fin K.n → ℝ) +
                (1 / 2 : ℝ) • (Pi.single b (1 : ℝ) : Fin K.n → ℝ)) := by
    intro w'
    ext i
    let e_a : Fin K.n → ℝ := Pi.single a 1
    let e_b : Fin K.n → ℝ := Pi.single b 1
    change w' (Fin.castSucc i) +
        w' m * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0)) =
      w' (Fin.castSucc i) + w' m * ((1 / 2 : ℝ) * e_a i + (1 / 2 : ℝ) * e_b i)
    have ha_eq : (1 / 2 : ℝ) * e_a i = if i = a then (1 / 2 : ℝ) else 0 := by
      dsimp [e_a]
      by_cases hia : i = a
      · subst hia; simp [Pi.single_eq_same]
      · simp [hia]
    have hb_eq : (1 / 2 : ℝ) * e_b i = if i = b then (1 / 2 : ℝ) else 0 := by
      dsimp [e_b]
      by_cases hib : i = b
      · subst hib; simp [Pi.single_eq_same]
      · simp [hib]
    rw [ha_eq, hb_eq]
  have hFactor : ∀ w' : Fin (K.n + 1) → ℝ, ι' w' = ι_K (π w') := by
    intro w'
    rw [hπ_decomp w', map_add, map_smul, map_add, map_smul, map_smul,
        hBasis_ι (fun i => w' (Fin.castSucc i))]
    rfl
  have hπ_ext : ∀ w : Fin K.n → ℝ, π (extZero w) = w := by
    intro w
    ext i
    change extZero w (Fin.castSucc i) +
      extZero w m * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0)) = w i
    rw [hext_cast w i, hext_last w]
    ring
  have hExt_ι : ∀ w : Fin K.n → ℝ, ι' (extZero w) = ι_K w := by
    intro w
    rw [hFactor, hπ_ext]
  have hEvalCast : ∀ i : Fin K.n, ι' (Pi.single (Fin.castSucc i) 1) = ι_K (Pi.single i 1) := by
    intro i
    let e_i' : Fin (K.n + 1) → ℝ := Pi.single (Fin.castSucc i) 1
    let e_i : Fin K.n → ℝ := Pi.single i 1
    have hSingleEq : e_i' = extZero e_i := by
      ext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [hext_last]
        dsimp [e_i']
        rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
      · rw [hext_cast]
        dsimp [e_i', e_i]
        by_cases hki : k = i
        · subst hki; simp [Pi.single_eq_same]
        · have hne : Fin.castSucc k ≠ Fin.castSucc i := fun h => hki (Fin.castSucc_inj.mp h)
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hki]
    change ι' e_i' = ι_K e_i
    rw [hSingleEq, hExt_ι]
  have hEvalLast : ι' (Pi.single (Fin.last K.n) 1) =
      (1 / 2 : ℝ) • ι_K (Pi.single a 1) + (1 / 2 : ℝ) • ι_K (Pi.single b 1) := by
    let e_m : Fin (K.n + 1) → ℝ := Pi.single (Fin.last K.n) 1
    change (∑ i : Fin K.n, (e_m (Fin.castSucc i)) • ι_K (Pi.single i 1)) +
      (e_m (Fin.last K.n)) •
        ((1 / 2 : ℝ) • ι_K (Pi.single a 1) + (1 / 2 : ℝ) • ι_K (Pi.single b 1)) = _
    have hSum0 : (∑ i : Fin K.n, (e_m (Fin.castSucc i)) • ι_K (Pi.single i 1)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp [e_m]
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), zero_smul]
    have hm1 : e_m (Fin.last K.n) = 1 := Pi.single_eq_same (Fin.last K.n) 1
    rw [hSum0, hm1, one_smul, zero_add]

  have hSum_π : ∀ w' : Fin (K.n + 1) → ℝ, (∑ i : Fin K.n, π w' i) = ∑ j : Fin (K.n + 1), w' j := by
    intro w'
    have hExpand : (∑ i : Fin K.n, π w' i) =
        (∑ i : Fin K.n, w' (Fin.castSucc i)) +
        w' m * ((∑ i : Fin K.n, if i = a then (1 / 2 : ℝ) else 0) +
                (∑ i : Fin K.n, if i = b then (1 / 2 : ℝ) else 0)) := by
      change (∑ i : Fin K.n, (w' (Fin.castSucc i) +
        w' m * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0)))) = _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hExpand, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Fin.sum_univ_castSucc]
    dsimp [m]
    ring
  have hRight_all : ∀ w : Fin K.n → ℝ, π (σ_inv w) = w := by
    intro w
    ext i
    change σ_inv w (Fin.castSucc i) +
      σ_inv w m * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0)) = w i
    rw [hσ_cast w i, hσ_last w]
    split_ifs <;> ring
  have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro m₁ m₂ g t
    simp only [zhTetFinset, fc1iMapTet4, Finset.image_insert, Finset.image_singleton]
  have hRepEqCast : ∀ (target x i : Fin K.n),
      fc1iRepVert target x = Fin.castSucc i ↔ (x ≠ target ∧ x = i) := by
    intro target x i
    unfold fc1iRepVert
    by_cases hxt : x = target
    · simp only [hxt, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
      exact (Fin.castSucc_ne_last i).symm
    · simp only [hxt, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Fin.castSucc_inj]
  let tets' : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
    K.tets.flatMap (fun t =>
      if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
        [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
      else
        [fc1iMapTet4 Fin.castSucc t])
  have hCarrDef : K'.carrier =
      {w' : Fin (K.n + 1) → ℝ | ∃ τ ∈ tets', w' ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset τ)} := rfl
  have hNoBoth : ∀ τ ∈ tets',
      Fin.castSucc a ∉ zhTetFinset τ ∨ Fin.castSucc b ∉ zhTetFinset τ := by
    intro τ hτ
    rcases List.mem_flatMap.mp hτ with ⟨t, _, hτ_em⟩
    by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · simp only [hab_t, ↓reduceIte] at hτ_em
      rcases List.mem_cons.mp hτ_em with rfl | hτ_tail
      · right
        rw [hMapTetFinset]
        rintro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        have h := (hRepEqCast b x b).mp hx
        exact h.1 h.2
      · rw [List.mem_singleton.mp hτ_tail]
        left
        rw [hMapTetFinset]
        rintro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        have h := (hRepEqCast a x a).mp hx
        exact h.1 h.2
    · simp only [hab_t, ↓reduceIte, List.mem_singleton] at hτ_em
      subst hτ_em
      rw [hMapTetFinset]
      by_cases ha_mem : Fin.castSucc a ∈ (zhTetFinset t).image Fin.castSucc
      · right
        intro hb_mem
        rcases Finset.mem_image.mp ha_mem with ⟨xa, hxa, hxa_eq⟩
        rcases Finset.mem_image.mp hb_mem with ⟨xb, hxb, hxb_eq⟩
        rw [Fin.castSucc_inj.mp hxa_eq] at hxa
        rw [Fin.castSucc_inj.mp hxb_eq] at hxb
        exact hab_t ⟨hxa, hxb⟩
      · exact Or.inl ha_mem
  have hLeft_carr : ∀ w' ∈ K'.carrier, σ_inv (π w') = w' := by
    rw [hCarrDef]
    rintro w' ⟨τ, hτ, hw'_nn, _, hw'_supp⟩
    have hZeroAB : w' (Fin.castSucc a) = 0 ∨ w' (Fin.castSucc b) = 0 := by
      rcases hNoBoth τ hτ with hna | hnb
      · exact Or.inl (hw'_supp (Fin.castSucc a) hna)
      · exact Or.inr (hw'_supp (Fin.castSucc b) hnb)
    have hπa : π w' a = w' (Fin.castSucc a) + (1 / 2 : ℝ) * w' m := by
      change w' (Fin.castSucc a) +
        w' m * ((if a = a then (1 / 2 : ℝ) else 0) + (if a = b then (1 / 2 : ℝ) else 0)) = _
      simp only [↓reduceIte, hab, add_zero]
      ring
    have hπb : π w' b = w' (Fin.castSucc b) + (1 / 2 : ℝ) * w' m := by
      change w' (Fin.castSucc b) +
        w' m * ((if b = a then (1 / 2 : ℝ) else 0) + (if b = b then (1 / 2 : ℝ) else 0)) = _
      simp only [hab.symm, ↓reduceIte, zero_add]
      ring
    have hMinEq : min (π w' a) (π w' b) = (1 / 2 : ℝ) * w' m := by
      have ha_nn : 0 ≤ w' (Fin.castSucc a) := hw'_nn (Fin.castSucc a)
      have hb_nn : 0 ≤ w' (Fin.castSucc b) := hw'_nn (Fin.castSucc b)
      rcases hZeroAB with ha0 | hb0
      · rw [hπa, hπb, ha0, zero_add]
        exact min_eq_left (by linarith)
      · rw [hπa, hπb, hb0, zero_add]
        exact min_eq_right (by linarith)
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hσ_last, hMinEq]
      dsimp [m]
      ring
    · rw [hσ_cast, hMinEq]
      change (w' (Fin.castSucc i) +
        w' m * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0))) -
        ((if i = a then (1 / 2 : ℝ) * w' m else 0) + (if i = b then (1 / 2 : ℝ) * w' m else 0)) =
        w' (Fin.castSucc i)
      split_ifs <;> ring

  have hMaps_π : Set.MapsTo π K'.carrier K.carrier := by
    intro w' hw'
    rw [hCarrDef] at hw'
    rcases hw' with ⟨τ, hτ, hw'_nn, hw'_sum, hw'_supp⟩
    rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_em⟩
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · intro i
      have h1 : 0 ≤ w' (Fin.castSucc i) := hw'_nn (Fin.castSucc i)
      have h2 : 0 ≤ w' m := hw'_nn m
      have h3 : 0 ≤ (if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hmul : 0 ≤ w' m * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0)) :=
        mul_nonneg h2 h3
      change 0 ≤ w' (Fin.castSucc i) +
        w' m * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0))
      linarith
    · rw [hSum_π, hw'_sum]
    · intro i hi_not
      by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
      · simp only [hab_t, ↓reduceIte] at hτ_em
        have hia : i ≠ a := fun h => hi_not (h ▸ hab_t.1)
        have hib : i ≠ b := fun h => hi_not (h ▸ hab_t.2)
        have hCastNot : Fin.castSucc i ∉ zhTetFinset τ := by
          rcases List.mem_cons.mp hτ_em with rfl | hτ_tail
          · rw [hMapTetFinset]
            rintro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
            exact hi_not (((hRepEqCast b x i).mp hxeq).2 ▸ hx)
          · rw [List.mem_singleton.mp hτ_tail, hMapTetFinset]
            rintro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
            exact hi_not (((hRepEqCast a x i).mp hxeq).2 ▸ hx)
        have hw'_i0 : w' (Fin.castSucc i) = 0 := hw'_supp (Fin.castSucc i) hCastNot
        change w' (Fin.castSucc i) +
          w' m * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0)) = 0
        simp [hw'_i0, hia, hib]
      · simp only [hab_t, ↓reduceIte, List.mem_singleton] at hτ_em
        subst hτ_em
        have hCastNot : Fin.castSucc i ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
          rw [hMapTetFinset]
          rintro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
          exact hi_not (Fin.castSucc_inj.mp hxeq ▸ hx)
        have hLastNot : m ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
          rw [hMapTetFinset]
          rintro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, _, hxeq⟩
          exact Fin.castSucc_ne_last x hxeq
        have hw'_i0 : w' (Fin.castSucc i) = 0 := hw'_supp (Fin.castSucc i) hCastNot
        have hw'_m0 : w' m = 0 := hw'_supp m hLastNot
        change w' (Fin.castSucc i) +
          w' m * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0)) = 0
        rw [hw'_i0, hw'_m0]
        ring
  have hMaps_σ : Set.MapsTo σ_inv K.carrier K'.carrier := by
    rintro w ⟨t, ht, hw_nn, hw_sum, hw_supp⟩
    rw [hCarrDef]
    let μ : ℝ := min (w a) (w b)
    have hμ_nn : 0 ≤ μ := le_min (hw_nn a) (hw_nn b)
    have hμ_le_a : μ ≤ w a := min_le_left (w a) (w b)
    have hμ_le_b : μ ≤ w b := min_le_right (w a) (w b)
    have hσ_nn : ∀ j : Fin (K.n + 1), 0 ≤ σ_inv w j := by
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hσ_last]
        change 0 ≤ 2 * μ
        linarith
      · rw [hσ_cast]
        change 0 ≤ w i - ((if i = a then μ else 0) + (if i = b then μ else 0))
        by_cases hia : i = a
        · subst hia
          simp only [↓reduceIte, hab, add_zero]
          linarith
        · by_cases hib : i = b
          · subst hib
            simp only [hia, ↓reduceIte, zero_add]
            linarith
          · simp only [hia, hib, ↓reduceIte, add_zero, sub_zero]
            exact hw_nn i
    have hσ_sum : (∑ j : Fin (K.n + 1), σ_inv w j) = 1 := by
      rw [← hSum_π (σ_inv w), hRight_all w, hw_sum]
    by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · rcases le_total (w b) (w a) with hba | hab_le
      · have hμ_eq : min (w a) (w b) = w b := min_eq_right hba
        let τ₁ := fc1iMapTet4 (fc1iRepVert b) t
        have hτ₁_mem : τ₁ ∈ tets' := by
          refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          simp [hab_t, τ₁]
        refine ⟨τ₁, hτ₁_mem, hσ_nn, hσ_sum, ?_⟩
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> intro hj_not
        · exfalso
          apply hj_not
          dsimp [τ₁]
          rw [hMapTetFinset]
          exact Finset.mem_image.mpr ⟨b, hab_t.2, by simp [fc1iRepVert]⟩
        · rw [hσ_cast, hμ_eq]
          by_cases hib : i = b
          · subst hib
            simp [hab.symm]
          · have hi_not_t : i ∉ zhTetFinset t := by
              intro hi_t
              apply hj_not
              dsimp [τ₁]
              rw [hMapTetFinset]
              exact Finset.mem_image.mpr ⟨i, hi_t, by simp [fc1iRepVert, hib]⟩
            have hia : i ≠ a := fun h => hi_not_t (h ▸ hab_t.1)
            rw [hw_supp i hi_not_t]
            simp [hia, hib]
      · have hμ_eq : min (w a) (w b) = w a := min_eq_left hab_le
        let τ₂ := fc1iMapTet4 (fc1iRepVert a) t
        have hτ₂_mem : τ₂ ∈ tets' := by
          refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          simp [hab_t, τ₂]
        refine ⟨τ₂, hτ₂_mem, hσ_nn, hσ_sum, ?_⟩
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> intro hj_not
        · exfalso
          apply hj_not
          dsimp [τ₂]
          rw [hMapTetFinset]
          exact Finset.mem_image.mpr ⟨a, hab_t.1, by simp [fc1iRepVert]⟩
        · rw [hσ_cast, hμ_eq]
          by_cases hia : i = a
          · subst hia
            simp [hab]
          · have hi_not_t : i ∉ zhTetFinset t := by
              intro hi_t
              apply hj_not
              dsimp [τ₂]
              rw [hMapTetFinset]
              exact Finset.mem_image.mpr ⟨i, hi_t, by simp [fc1iRepVert, hia]⟩
            have hib : i ≠ b := fun h => hi_not_t (h ▸ hab_t.2)
            rw [hw_supp i hi_not_t]
            simp [hia, hib]
    · have hμ_zero : min (w a) (w b) = 0 := by
        change μ = 0
        by_cases ha_in : a ∈ zhTetFinset t
        · have hb_not : b ∉ zhTetFinset t := fun hb_in => hab_t ⟨ha_in, hb_in⟩
          have hwb0 : w b = 0 := hw_supp b hb_not
          linarith
        · have hwa0 : w a = 0 := hw_supp a ha_in
          linarith
      let τ₀ := fc1iMapTet4 Fin.castSucc t
      have hτ₀_mem : τ₀ ∈ tets' := by
        refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
        simp [hab_t, τ₀]
      refine ⟨τ₀, hτ₀_mem, hσ_nn, hσ_sum, ?_⟩
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> intro hj_not
      · rw [hσ_last, hμ_zero, mul_zero]
      · rw [hσ_cast, hμ_zero]
        have hi_not_t : i ∉ zhTetFinset t := by
          intro hi_t
          apply hj_not
          dsimp [τ₀]
          rw [hMapTetFinset]
          exact Finset.mem_image_of_mem Fin.castSucc hi_t
        rw [hw_supp i hi_not_t]
        simp
  have hCarr_eq_σ : K'.carrier = σ_inv '' K.carrier := by
    ext w'
    constructor
    · intro hw'
      exact ⟨π w', hMaps_π hw', hLeft_carr w' hw'⟩
    · rintro ⟨w, hw, rfl⟩
      exact hMaps_σ hw
  have hImg_π : π '' K'.carrier = K.carrier := by
    ext w
    constructor
    · rintro ⟨w', hw', rfl⟩
      exact hMaps_π hw'
    · intro hw
      exact ⟨σ_inv w, hMaps_σ hw, hRight_all w⟩

  have hCont_σ : Continuous σ_inv := by
    refine continuous_pi fun j => ?_
    have hCont_μ : Continuous (fun w : Fin K.n → ℝ => min (w a) (w b)) :=
      (continuous_apply a).min (continuous_apply b)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [hσ_last]
      exact continuous_const.mul hCont_μ
    · simp only [hσ_cast]
      have h1 : Continuous (fun w : Fin K.n → ℝ => if i = a then min (w a) (w b) else 0) := by
        by_cases hia : i = a
        · simp only [hia, ↓reduceIte]; exact hCont_μ
        · simp only [hia, ↓reduceIte]; exact continuous_const
      have h2 : Continuous (fun w : Fin K.n → ℝ => if i = b then min (w a) (w b) else 0) := by
        by_cases hib : i = b
        · simp only [hib, ↓reduceIte]; exact hCont_μ
        · simp only [hib, ↓reduceIte]; exact continuous_const
      exact (continuous_apply i).sub (h1.add h2)
  have hPre' : IsPreconnected K'.carrier := by
    rw [hCarr_eq_σ]
    exact hPre_K.image σ_inv hCont_σ.continuousOn
  have hInj' : Set.InjOn ι' K'.carrier := by
    intro w₁' hw₁' w₂' hw₂' hEq
    rw [hFactor w₁', hFactor w₂'] at hEq
    have hπ_eq : π w₁' = π w₂' := hInj_K (hMaps_π hw₁') (hMaps_π hw₂') hEq
    calc w₁' = σ_inv (π w₁') := (hLeft_carr w₁' hw₁').symm
      _ = σ_inv (π w₂') := congrArg σ_inv hπ_eq
      _ = w₂' := hLeft_carr w₂' hw₂'
  have hCarr' : ι' '' K'.carrier =
      W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) := by
    have hFnEq : (ι' : (Fin (K.n + 1) → ℝ) → (Fin W₁₁.n → ℝ)) = fun w' => ι_K (π w') := by
      funext w'
      exact hFactor w'
    change (ι' : (Fin (K.n + 1) → ℝ) → (Fin W₁₁.n → ℝ)) '' K'.carrier = _
    rw [hFnEq, ← Set.image_image ι_K π K'.carrier, hImg_π, hCarr_K]

  have hSimpExt : ∀ s : Finset (Fin K.n),
      zhSimplexCarrier (K.n + 1) (s.image Fin.castSucc) = extZero '' zhSimplexCarrier K.n s := by
    intro s
    ext w'
    constructor
    · rintro ⟨hw'_nn, hw'_sum, hw'_supp⟩
      have hm_not : m ∉ s.image Fin.castSucc := by
        rintro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx
      have hw'_m0 : w' m = 0 := hw'_supp m hm_not
      let w : Fin K.n → ℝ := fun i => w' (Fin.castSucc i)
      refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        exact hw'_nn (Fin.castSucc i)
      · have hsum := Fin.sum_univ_castSucc w'
        change (∑ j : Fin (K.n + 1), w' j) = (∑ i : Fin K.n, w i) + w' m at hsum
        rw [hw'_sum, hw'_m0, add_zero] at hsum
        exact hsum.symm
      · intro i hi_not
        have hCastNot : Fin.castSucc i ∉ s.image Fin.castSucc := by
          rintro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
          exact hi_not (Fin.castSucc_inj.mp hxeq ▸ hx)
        exact hw'_supp (Fin.castSucc i) hCastNot
      · ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [hext_last]
          exact hw'_m0.symm
        · rw [hext_cast]
    · rintro ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [hext_last]
        · rw [hext_cast]
          exact hw_nn i
      · rw [Fin.sum_univ_castSucc]
        have hc : (∑ i : Fin K.n, extZero w (Fin.castSucc i)) = ∑ i : Fin K.n, w i := by
          refine Finset.sum_congr rfl fun i _ => hext_cast w i
        rw [hc, hext_last w, hw_sum, add_zero]
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> intro hj_not
        · exact hext_last w
        · rw [hext_cast]
          exact hw_supp i (fun hi_s => hj_not (Finset.mem_image_of_mem Fin.castSucc hi_s))
  have hBdryExt : K'.bdryCarrier = extZero '' K.bdryCarrier := by
    ext w'
    constructor
    · rintro ⟨f', hf'_bdry, hw'_f'⟩
      rcases (hBdryIff f').mp hf'_bdry with ⟨f, hf_bdry, rfl⟩
      change w' ∈ zhSimplexCarrier (K.n + 1) (f.image Fin.castSucc) at hw'_f'
      rw [hSimpExt f] at hw'_f'
      rcases hw'_f' with ⟨w, hw_f, rfl⟩
      exact ⟨w, ⟨f, hf_bdry, hw_f⟩, rfl⟩
    · rintro ⟨w, ⟨f, hf_bdry, hw_f⟩, rfl⟩
      refine ⟨f.image Fin.castSucc, (hBdryIff _).mpr ⟨f, hf_bdry, rfl⟩, ?_⟩
      change extZero w ∈ zhSimplexCarrier (K.n + 1) (f.image Fin.castSucc)
      rw [hSimpExt f]
      exact Set.mem_image_of_mem extZero hw_f
  have hExtComp : ((ι' : (Fin (K.n + 1) → ℝ) → _) ∘ (extZero : (Fin K.n → ℝ) → _)) = ι_K := by
    funext w
    exact hExt_ι w
  have hBdryCarr' : ι' '' K'.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) := by
    rw [hBdryExt, ← Set.image_comp, hExtComp, hBdryCarr_K]
  have hf_minus_bdry' : K'.isBdryFace f_minus' :=
    (hBdryIff f_minus').mpr ⟨f_minus_K, hf_minus_bdry, rfl⟩
  have hf_minus_sub' : zhSimplexCarrier K'.n f_minus' ⊆ K'.bdryCarrier :=
    fun w' hw' => ⟨f_minus', hf_minus_bdry', hw'⟩
  have hf_minus_img' : ι' '' zhSimplexCarrier K'.n f_minus' =
      zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
        {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} := by
    change (ι' : (Fin (K.n + 1) → ℝ) → (Fin W₁₁.n → ℝ)) ''
        zhSimplexCarrier (K.n + 1) (f_minus_K.image Fin.castSucc) = _
    rw [hSimpExt f_minus_K, ← Set.image_comp, hExtComp, hf_minus_img]
  have hAmK' : ∃ A_mK' : R3 →ᵃ[ℝ] (Fin K'.n → ℝ),
      ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
        A_mK' u ∈ zhSimplexCarrier K'.n f_minus' ∧
        ι' (A_mK' u) = zhStdTetEmbed W₁₁.n t₀ u := by
    refine ⟨extZero.toAffineMap.comp A_mK, fun u hu => ?_⟩
    obtain ⟨hu_mem, hu_eq⟩ := hAmK u hu
    refine ⟨?_, ?_⟩
    · change extZero (A_mK u) ∈ zhSimplexCarrier (K.n + 1) (f_minus_K.image Fin.castSucc)
      rw [hSimpExt f_minus_K]
      exact Set.mem_image_of_mem extZero hu_mem
    · change ι' (extZero (A_mK u)) = zhStdTetEmbed W₁₁.n t₀ u
      rw [hExt_ι, hu_eq]
  exact ⟨hPre', hInj', hCarr', hBdryCarr', hf_minus_bdry', hf_minus_sub',
    hf_minus_img', hAmK', hEvalCast, hEvalLast⟩


theorem fc1_interior_edge_mid_bisect_invariants : FC1iMidBisectSpec :=
by
  intro W₁₁ t₀ K ι_K f_minus_K a b hShell hab hEdge hNotBdry
  dsimp only
  set K' := fc1iMidBisect K a b
  set ι' := fc1iMidIncl ι_K a b
  set f_minus' := f_minus_K.image Fin.castSucc
  have hFC1 : IsFC1CombMan3 K := hShell.1
  obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6, hBdryIff⟩ :=
    fc1imb_facets_bdry_and_orient K a b hFC1 hab hEdge hNotBdry
  obtain ⟨hRelabel, hSusp⟩ := fc1imb_surf2_relabel_and_cycle_susp
  obtain ⟨hMid, hLkA, hLkB, hLkOther, hBdryV⟩ :=
    fc1imb_link_lists_and_bdry_star K a b hFC1 hab hEdge hNotBdry hBdryIff
  obtain ⟨hPre', hInj', hCarr', hBdryCarr', hf_minus_bdry', hf_minus_sub',
      hf_minus_img', hAmK', hEvalCast, hEvalLast⟩ :=
    fc1imb_carrier_and_shell_geom W₁₁ t₀ K ι_K f_minus_K a b hShell hab hBdryIff
  have hInj_rep : ∀ target : Fin K.n, Function.Injective (fc1iRepVert target) := by
    intro target x y hEq
    unfold fc1iRepVert at hEq
    split_ifs at hEq with hx hy hy
    · rw [hx, hy]
    · exact absurd hEq.symm (Fin.castSucc_ne_last y)
    · exact absurd hEq (Fin.castSucc_ne_last x)
    · exact Fin.castSucc_inj.mp hEq
  let isSph : ∀ (k : ℕ), List (Finset (Fin k)) → Prop := fun k T =>
    IsClosedCombSurf2 k T ∧
    IsSimpleGraphConn (surf2Verts k T) T ∧
    ((surf2Verts k T).card : ℤ) - ((surf2Edges k T).card : ℤ) + (T.length : ℤ) = 2
  let lkK : Fin K.n → List (Finset (Fin K.n)) := fun v =>
    (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {v})
  let lkK' : Fin K'.n → List (Finset (Fin K'.n)) := fun v' =>
    (K'.tets.filter (fun t' => decide (v' ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v'})
  have hC7 : ∀ v' : Fin K'.n,
      ((∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → v' ∉ f') →
        IsClosedCombSurf2 K'.n (lkK' v') ∧
        IsSimpleGraphConn (surf2Verts K'.n (lkK' v')) (lkK' v') ∧
        ((surf2Verts K'.n (lkK' v')).card : ℤ) - ((surf2Edges K'.n (lkK' v')).card : ℤ) +
          ((lkK' v').length : ℤ) = 2) ∧
      ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') →
        IsCombDisk2 K'.n (lkK' v') ∧
        (∀ e' : Finset (Fin K'.n),
          e' ∈ surf2BdryEdges K'.n (lkK' v') ↔
            (e'.card = 2 ∧ v' ∉ e' ∧ K'.isBdryFace (insert v' e'))) ∧
        K'.closedStar v' ∩ K'.bdryCarrier =
          {w' : Fin K'.n → ℝ | ∃ f' : Finset (Fin K'.n),
            K'.isBdryFace f' ∧ v' ∈ f' ∧ w' ∈ zhSimplexCarrier K'.n f'}) := by
    intro v'
    refine Fin.lastCases ?_ (fun v => ?_) v'
    · have hNotMemLast : ∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → Fin.last K.n ∉ f' := by
        intro f' hf' hmem
        rcases (hBdryIff f').mp hf' with ⟨f, _, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx
      constructor
      · intro _
        rcases hMid with ⟨hCab_ne, hCab_nd, hCab_card, hCab_conn, hCab_deg2, hLkLast_eq⟩
        have hab' : (Fin.castSucc a : Fin (K.n + 1)) ≠ Fin.castSucc b :=
          fun hEq => hab (Fin.castSucc_inj.mp hEq)
        have hEqLast : (lkK' (Fin.last K.n) : List (Finset (Fin (K.n + 1)))) =
            ((K.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
              (fun t => (zhTetFinset t \ {a, b}).image Fin.castSucc)).flatMap
              (fun s => [insert (Fin.castSucc a) s, insert (Fin.castSucc b) s]) := hLkLast_eq
        have hSphRhs : isSph (K.n + 1)
            (((K.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
              (fun t => (zhTetFinset t \ {a, b}).image Fin.castSucc)).flatMap
              (fun s => [insert (Fin.castSucc a) s, insert (Fin.castSucc b) s])) :=
          hSusp (K.n + 1) (Fin.castSucc a) (Fin.castSucc b) _
            hab' hCab_ne hCab_nd hCab_card hCab_conn hCab_deg2
        exact Eq.mpr (congrArg (isSph (K.n + 1)) hEqLast) hSphRhs
      · rintro ⟨f', hf', hmem⟩
        exact absurd hmem (hNotMemLast f' hf')
    · have hC7_K := hFC1.2.2.2.2.2.2 v
      have hLiftEq : ∀ (L : List (Finset (Fin (K.n + 1)))),
          (lkK' (Fin.castSucc v) : List (Finset (Fin (K.n + 1)))) = L →
          ((isSph K.n (lkK v) → isSph (K.n + 1) L) ∧
            (IsCombDisk2 K.n (lkK v) →
              IsCombDisk2 (K.n + 1) L ∧
              ∀ e' : Finset (Fin (K.n + 1)),
                e' ∈ surf2BdryEdges (K.n + 1) L ↔
                  ∃ e ∈ surf2BdryEdges K.n (lkK v), e' = e.image Fin.castSucc)) →
          (isSph K.n (lkK v) →
            isSph (K.n + 1) (lkK' (Fin.castSucc v))) ∧
          (IsCombDisk2 K.n (lkK v) →
            IsCombDisk2 (K.n + 1) (lkK' (Fin.castSucc v)) ∧
            ∀ e' : Finset (Fin (K.n + 1)),
              e' ∈ surf2BdryEdges (K.n + 1) (lkK' (Fin.castSucc v)) ↔
                ∃ e ∈ surf2BdryEdges K.n (lkK v), e' = e.image Fin.castSucc) := by
        intro L hEq hL
        refine ⟨fun hS => Eq.mpr (congrArg (isSph (K.n + 1)) hEq) (hL.1 hS),
          fun hD => ?_⟩
        obtain ⟨hD_L, hBdry_L⟩ := hL.2 hD
        refine ⟨Eq.mpr (congrArg (IsCombDisk2 (K.n + 1)) hEq) hD_L, fun e' => ?_⟩
        have hMemEq := congrArg (fun M => e' ∈ surf2BdryEdges (K.n + 1) M) hEq
        exact ⟨fun hm => (hBdry_L e').mp (Eq.mp hMemEq hm),
          fun hm => Eq.mpr hMemEq ((hBdry_L e').mpr hm)⟩
      have hTrans :
          (isSph K.n (lkK v) →
            isSph (K.n + 1) (lkK' (Fin.castSucc v))) ∧
          (IsCombDisk2 K.n (lkK v) →
            IsCombDisk2 (K.n + 1) (lkK' (Fin.castSucc v)) ∧
            ∀ e' : Finset (Fin (K.n + 1)),
              e' ∈ surf2BdryEdges (K.n + 1) (lkK' (Fin.castSucc v)) ↔
                ∃ e ∈ surf2BdryEdges K.n (lkK v), e' = e.image Fin.castSucc) := by
        by_cases hva : v = a
        · subst hva
          have hRel := hRelabel K.n (K.n + 1) (lkK v) (fc1iRepVert b) (hInj_rep b)
          refine hLiftEq ((lkK v).map (fun f => f.image (fc1iRepVert b))) hLkA.1 ⟨hRel.1, ?_⟩
          intro hD
          obtain ⟨hD', hBdryE⟩ := hRel.2 hD
          refine ⟨hD', fun e' => (hBdryE e').trans ?_⟩
          constructor
          · rintro ⟨e, he, rfl⟩
            refine ⟨e, he, Finset.image_congr (fun x hx => ?_)⟩
            have hxb : x ≠ b := fun hEq => hLkA.2 e he (hEq ▸ hx)
            simp [fc1iRepVert, hxb]
          · rintro ⟨e, he, rfl⟩
            refine ⟨e, he, Finset.image_congr (fun x hx => ?_)⟩
            have hxb : x ≠ b := fun hEq => hLkA.2 e he (hEq ▸ hx)
            simp [fc1iRepVert, hxb]
        · by_cases hvb : v = b
          · subst hvb
            have hRel := hRelabel K.n (K.n + 1) (lkK v) (fc1iRepVert a) (hInj_rep a)
            refine hLiftEq ((lkK v).map (fun f => f.image (fc1iRepVert a))) hLkB.1 ⟨hRel.1, ?_⟩
            intro hD
            obtain ⟨hD', hBdryE⟩ := hRel.2 hD
            refine ⟨hD', fun e' => (hBdryE e').trans ?_⟩
            constructor
            · rintro ⟨e, he, rfl⟩
              refine ⟨e, he, Finset.image_congr (fun x hx => ?_)⟩
              have hxa : x ≠ a := fun hEq => hLkB.2 e he (hEq ▸ hx)
              simp [fc1iRepVert, hxa]
            · rintro ⟨e, he, rfl⟩
              refine ⟨e, he, Finset.image_congr (fun x hx => ?_)⟩
              have hxa : x ≠ a := fun hEq => hLkB.2 e he (hEq ▸ hx)
              simp [fc1iRepVert, hxa]
          · rcases hLkOther v hva hvb with hUntouched | ⟨hMult2, hSubdiv⟩
            · exact hLiftEq ((lkK v).map (fun f => f.image Fin.castSucc)) hUntouched
                (hRelabel K.n (K.n + 1) (lkK v) Fin.castSucc (Fin.castSucc_injective K.n))
            · exact hLiftEq
                ((lkK v).flatMap (fun f =>
                  if a ∈ f ∧ b ∈ f then
                    [f.image (fc1iRepVert b), f.image (fc1iRepVert a)]
                  else
                    [f.image Fin.castSucc]))
                hSubdiv
                (fc1imb_surf2_interior_edge_subdiv K.n (lkK v) a b hab hMult2)
      constructor
      · intro hNoBdry'
        have hNoBdry : ∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f := by
          intro f hf hvf
          exact hNoBdry' (f.image Fin.castSucc)
            ((hBdryIff _).mpr ⟨f, hf, rfl⟩) (Finset.mem_image_of_mem _ hvf)
        exact hTrans.1 (hC7_K.1 hNoBdry)
      · intro hExBdry'
        have hExBdry : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f :=
          (hBdryV v).1.mp hExBdry'
        obtain ⟨hDisk_v, _⟩ := hC7_K.2 hExBdry
        obtain ⟨hDisk_v', hBdryE_iff⟩ := hTrans.2 hDisk_v
        obtain ⟨hBdryFace_iff, hStarEq⟩ := (hBdryV v).2 hExBdry
        exact ⟨hDisk_v', fun e' => (hBdryE_iff e').trans (hBdryFace_iff e'), hStarEq⟩
  have hFC1' : IsFC1CombMan3 K' := ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩
  have hShell' : IsFC1iManifoldShell W₁₁ t₀ K' ι' f_minus' :=
    ⟨hFC1', hPre', hInj', hCarr', hBdryCarr',
     hf_minus_bdry', hf_minus_sub', hf_minus_img', hAmK'⟩
  exact ⟨hShell', hBdryIff, hEvalCast, hEvalLast⟩


theorem fc1_two_stage_mesh_and_bdry_isolation : FC1iMidBisectSpec →
    ∀ (W₁₁ M₀ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₀ : Finset (Fin M₀.n))
      (δ : ℝ),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsFC1iManifoldShell W₁₁ t₀ M₀ ι₀ f_minus₀ →
      0 < δ →
      δ ≤ 1 / 64 →
      ∃ (K₀ : ZHCombMan3)
        (ι_K₀ : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K₀ : Finset (Fin K₀.n)),
        IsFC1iManifoldShell W₁₁ t₀ K₀ ι_K₀ f_minus_K₀ ∧
        (∀ t ∈ K₀.tets,
          (∃ v ∈ zhTetFinset t, ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
          ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t) ⊆
            zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32)) ∧
        (∀ t ∈ K₀.tets,
          (∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f) →
          ∀ w₁ ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
          ∀ w₂ ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
            ‖ι_K₀ w₁ - ι_K₀ w₂‖ < δ) ∧
        (∀ t ∈ K₀.tets,
          ¬ Disjoint (ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t))
              (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (7 / 16)) →
          ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t) ⊆
            zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 2)) :=
by
  classical
  intro hBisect W₁₁ M₀ t₀ ι₀ f_minus₀ δ hMan_W11 ht₀ hShell₀ hδ_pos hδ_le
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hSingleMem : ∀ {n : ℕ} {s : Finset (Fin n)} {u : Fin n},
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hiu : i = u
      · subst hiu; simp
      · rw [Pi.single_eq_of_ne hiu]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro z _ hzu
        exact Pi.single_eq_of_ne hzu 1
      · intro hu_univ
        exact absurd (Finset.mem_univ u) hu_univ
    · intro i hi
      have hiu : i ≠ u := fun hEq => hi (hEq ▸ hu)
      exact Pi.single_eq_of_ne hiu 1
  have hSimpSum : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n s → ∑ z ∈ s, w z = 1 := by
    intro n s w hw
    rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hw.2.2 i hi)]
    exact hw.2.1
  have hSimpExpand : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n s → w = ∑ z ∈ s, w z • Pi.single z (1 : ℝ) := by
    intro n s w hw
    ext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i]
      · simp
      · intro z _ hzi
        rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm hzi), mul_zero]
      · intro hi_not
        exact absurd hi hi_not
    · rw [hw.2.2 i hi, Finset.sum_eq_zero]
      intro z hz
      have hiz : i ≠ z := fun hEq => hi (hEq ▸ hz)
      rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hiz, mul_zero]
  have hSimpLin : ∀ {n m : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ}
      (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m),
      w ∈ zhSimplexCarrier n s →
      (L w) i = ∑ z ∈ s, w z * (L (Pi.single z 1)) i := by
    intro n m s w L i hw
    conv_lhs => rw [hSimpExpand hw]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]

  
  let q₀ : Fin W₁₁.n := t₀.1
  let q₁ : Fin W₁₁.n := t₀.2.1
  let q₂ : Fin W₁₁.n := t₀.2.2.1
  let q₃ : Fin W₁₁.n := t₀.2.2.2
  have ht₀_card : (zhTetFinset t₀).card = 4 := hMan_W11.2.2.1 t₀ ht₀
  have hc_23 : (insert q₂ ({q₃} : Finset (Fin W₁₁.n))).card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by simp)
  have hc_123 : (insert q₁ (insert q₂ ({q₃} : Finset (Fin W₁₁.n)))).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (by omega)
  have hq₀_not : q₀ ∉ insert q₁ (insert q₂ ({q₃} : Finset (Fin W₁₁.n))) := by
    intro hmem
    have heq := Finset.insert_eq_of_mem hmem
    have h4 : (insert q₀ (insert q₁ (insert q₂ ({q₃} : Finset (Fin W₁₁.n))))).card = 4 :=
      ht₀_card
    rw [heq] at h4
    omega
  have hc_123_eq : (insert q₁ (insert q₂ ({q₃} : Finset (Fin W₁₁.n)))).card = 3 := by
    have h4 : (insert q₀ (insert q₁ (insert q₂ ({q₃} : Finset (Fin W₁₁.n))))).card = 4 :=
      ht₀_card
    rw [Finset.card_insert_of_notMem hq₀_not] at h4
    omega
  have hq₁_not : q₁ ∉ insert q₂ ({q₃} : Finset (Fin W₁₁.n)) := by
    intro hmem
    have heq := Finset.insert_eq_of_mem hmem
    rw [heq] at hc_123_eq
    omega
  have hc_23_eq : (insert q₂ ({q₃} : Finset (Fin W₁₁.n))).card = 2 := by
    have h3 := hc_123_eq
    rw [Finset.card_insert_of_notMem hq₁_not] at h3
    omega
  have hq₂_not : q₂ ∉ ({q₃} : Finset (Fin W₁₁.n)) := by
    intro hmem
    have heq := Finset.insert_eq_of_mem hmem
    rw [heq] at hc_23_eq
    simp at hc_23_eq
  have hq01 : q₀ ≠ q₁ := fun h => hq₀_not (by simp [h])
  have hq02 : q₀ ≠ q₂ := fun h => hq₀_not (by simp [h])
  have hq03 : q₀ ≠ q₃ := fun h => hq₀_not (by simp [h])
  have hq12 : q₁ ≠ q₂ := fun h => hq₁_not (by simp [h])
  have hq13 : q₁ ≠ q₃ := fun h => hq₁_not (by simp [h])
  have hq23 : q₂ ≠ q₃ := fun h => hq₂_not (by simp [h])
  have hBary_q0 : ∀ lam : Fin 4 → ℝ, (zhTetBaryComb W₁₁.n t₀ lam) q₀ = lam 0 := by
    intro lam
    simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show t₀.1 = q₀ from rfl, show t₀.2.1 = q₁ from rfl,
      show t₀.2.2.1 = q₂ from rfl, show t₀.2.2.2 = q₃ from rfl,
      Pi.single_eq_same, Pi.single_eq_of_ne hq01, Pi.single_eq_of_ne hq02,
      Pi.single_eq_of_ne hq03]
    ring
  have hBary_q1 : ∀ lam : Fin 4 → ℝ, (zhTetBaryComb W₁₁.n t₀ lam) q₁ = lam 1 := by
    intro lam
    simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show t₀.1 = q₀ from rfl, show t₀.2.1 = q₁ from rfl,
      show t₀.2.2.1 = q₂ from rfl, show t₀.2.2.2 = q₃ from rfl,
      Pi.single_eq_of_ne hq01.symm, Pi.single_eq_same, Pi.single_eq_of_ne hq12,
      Pi.single_eq_of_ne hq13]
    ring
  have hBary_q2 : ∀ lam : Fin 4 → ℝ, (zhTetBaryComb W₁₁.n t₀ lam) q₂ = lam 2 := by
    intro lam
    simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show t₀.1 = q₀ from rfl, show t₀.2.1 = q₁ from rfl,
      show t₀.2.2.1 = q₂ from rfl, show t₀.2.2.2 = q₃ from rfl,
      Pi.single_eq_of_ne hq02.symm, Pi.single_eq_of_ne hq12.symm, Pi.single_eq_same,
      Pi.single_eq_of_ne hq23]
    ring
  have hBary_q3 : ∀ lam : Fin 4 → ℝ, (zhTetBaryComb W₁₁.n t₀ lam) q₃ = lam 3 := by
    intro lam
    simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show t₀.1 = q₀ from rfl, show t₀.2.1 = q₁ from rfl,
      show t₀.2.2.1 = q₂ from rfl, show t₀.2.2.2 = q₃ from rfl,
      Pi.single_eq_of_ne hq03.symm, Pi.single_eq_of_ne hq13.symm,
      Pi.single_eq_of_ne hq23.symm, Pi.single_eq_same]
    ring
  have hBary_out : ∀ (lam : Fin 4 → ℝ) (i : Fin W₁₁.n),
      i ∉ zhTetFinset t₀ → (zhTetBaryComb W₁₁.n t₀ lam) i = 0 := by
    intro lam i hi
    have hi0 : i ≠ q₀ := fun h => hi (by simp [zhTetFinset, q₀, h])
    have hi1 : i ≠ q₁ := fun h => hi (by simp [zhTetFinset, q₁, h])
    have hi2 : i ≠ q₂ := fun h => hi (by simp [zhTetFinset, q₂, h])
    have hi3 : i ≠ q₃ := fun h => hi (by simp [zhTetFinset, q₃, h])
    simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show t₀.1 = q₀ from rfl, show t₀.2.1 = q₁ from rfl,
      show t₀.2.2.1 = q₂ from rfl, show t₀.2.2.2 = q₃ from rfl,
      Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
      Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
    ring
  have hHomFwd : ∀ {α : ℝ} {p : Fin W₁₁.n → ℝ},
      0 ≤ α →
      p ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α →
      ∀ q ∈ zhTetFinset t₀, (1 - α) / 4 ≤ p q := by
    rintro α p hα0 ⟨u, ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩, rfl⟩ q hq
    have hb0 : wtBary3 0 = 1 / 4 := hMkR3_0 _ _ _
    have hb1 : wtBary3 1 = 1 / 4 := hMkR3_1 _ _ _
    have hb2 : wtBary3 2 = 1 / 4 := hMkR3_2 _ _ _
    let u₀_pt : R3 := (1 - α) • wtBary3 + α • v
    have hu0 : u₀_pt 0 = (1 - α) / 4 + α * v 0 := by
      simp only [u₀_pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0]; ring
    have hu1 : u₀_pt 1 = (1 - α) / 4 + α * v 1 := by
      simp only [u₀_pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1]; ring
    have hu2 : u₀_pt 2 = (1 - α) / 4 + α * v 2 := by
      simp only [u₀_pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb2]; ring
    change (1 - α) / 4 ≤ (zhStdTetEmbed W₁₁.n t₀ u₀_pt) q
    have hq_cases : q = q₀ ∨ q = q₁ ∨ q = q₂ ∨ q = q₃ := by
      simpa [zhTetFinset, q₀, q₁, q₂, q₃] using hq
    rcases hq_cases with rfl | rfl | rfl | rfl
    · rw [zhStdTetEmbed, hBary_q0]
      change (1 - α) / 4 ≤ 1 - u₀_pt 0 - u₀_pt 1 - u₀_pt 2
      rw [hu0, hu1, hu2]
      have hmul : 0 ≤ α * (1 - v 0 - v 1 - v 2) := mul_nonneg hα0 (by linarith)
      linarith
    · rw [zhStdTetEmbed, hBary_q1]
      change (1 - α) / 4 ≤ u₀_pt 0
      rw [hu0]
      have hmul : 0 ≤ α * v 0 := mul_nonneg hα0 hv0
      linarith
    · rw [zhStdTetEmbed, hBary_q2]
      change (1 - α) / 4 ≤ u₀_pt 1
      rw [hu1]
      have hmul : 0 ≤ α * v 1 := mul_nonneg hα0 hv1
      linarith
    · rw [zhStdTetEmbed, hBary_q3]
      change (1 - α) / 4 ≤ u₀_pt 2
      rw [hu2]
      have hmul : 0 ≤ α * v 2 := mul_nonneg hα0 hv2
      linarith
  have hHomBwd : ∀ {α : ℝ} {p : Fin W₁₁.n → ℝ},
      0 < α → α < 1 →
      p ∈ W₁₁.carrier →
      (∀ q ∈ zhTetFinset t₀, (1 - α) / 4 ≤ p q) →
      p ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α := by
    intro α p hα0 hα1 hp_carr hp_ge
    rcases hp_carr with ⟨t', ht', _, hp_sum, hp_zero⟩
    have hSub : zhTetFinset t₀ ⊆ zhTetFinset t' := by
      intro q hq
      have hpos : 0 < p q := lt_of_lt_of_le (by linarith) (hp_ge q hq)
      by_contra hnot
      have hz := hp_zero q hnot
      linarith
    have hEqTet : zhTetFinset t₀ = zhTetFinset t' :=
      Finset.eq_of_subset_of_card_le hSub (by rw [hMan_W11.2.2.1 t' ht', ht₀_card])
    have hp_out : ∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → p i = 0 := by
      intro i hi
      rw [hEqTet] at hi
      exact hp_zero i hi
    have hp_sum4 : p q₀ + p q₁ + p q₂ + p q₃ = 1 := by
      have hsum_tet : ∑ i ∈ zhTetFinset t₀, p i = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hp_out i hi)]
        exact hp_sum
      change ∑ i ∈ insert q₀ (insert q₁ (insert q₂ {q₃})), p i = 1 at hsum_tet
      rw [Finset.sum_insert hq₀_not, Finset.sum_insert hq₁_not,
        Finset.sum_insert hq₂_not, Finset.sum_singleton] at hsum_tet
      linarith
    have hge0 : (1 - α) / 4 ≤ p q₀ := hp_ge q₀ (by simp [zhTetFinset, q₀])
    have hge1 : (1 - α) / 4 ≤ p q₁ := hp_ge q₁ (by simp [zhTetFinset, q₁])
    have hge2 : (1 - α) / 4 ≤ p q₂ := hp_ge q₂ (by simp [zhTetFinset, q₂])
    have hge3 : (1 - α) / 4 ≤ p q₃ := hp_ge q₃ (by simp [zhTetFinset, q₃])
    let v : R3 := BraidClosure.mkR3
      ((p q₁ - (1 - α) / 4) / α)
      ((p q₂ - (1 - α) / 4) / α)
      ((p q₃ - (1 - α) / 4) / α)
    have hv0_eq : v 0 = (p q₁ - (1 - α) / 4) / α := hMkR3_0 _ _ _
    have hv1_eq : v 1 = (p q₂ - (1 - α) / 4) / α := hMkR3_1 _ _ _
    have hv2_eq : v 2 = (p q₃ - (1 - α) / 4) / α := hMkR3_2 _ _ _
    have hv_tet : v ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hv0_eq]; exact div_nonneg (by linarith) (le_of_lt hα0)
      · rw [hv1_eq]; exact div_nonneg (by linarith) (le_of_lt hα0)
      · rw [hv2_eq]; exact div_nonneg (by linarith) (le_of_lt hα0)
      · rw [hv0_eq, hv1_eq, hv2_eq]
        have hnum : (p q₁ - (1 - α) / 4) + (p q₂ - (1 - α) / 4) + (p q₃ - (1 - α) / 4) ≤ α := by
          linarith
        calc (p q₁ - (1 - α) / 4) / α + (p q₂ - (1 - α) / 4) / α + (p q₃ - (1 - α) / 4) / α
            = ((p q₁ - (1 - α) / 4) + (p q₂ - (1 - α) / 4) + (p q₃ - (1 - α) / 4)) / α := by ring
          _ ≤ α / α := div_le_div_of_nonneg_right hnum (le_of_lt hα0)
          _ = 1 := div_self (ne_of_gt hα0)
    let u : R3 := (1 - α) • wtBary3 + α • v
    have hα_ne : α ≠ 0 := ne_of_gt hα0
    have hb0 : wtBary3 0 = 1 / 4 := hMkR3_0 _ _ _
    have hb1 : wtBary3 1 = 1 / 4 := hMkR3_1 _ _ _
    have hb2 : wtBary3 2 = 1 / 4 := hMkR3_2 _ _ _
    have hu0 : u 0 = p q₁ := by
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, hv0_eq]
      rw [mul_div_cancel₀ _ hα_ne]; ring
    have hu1 : u 1 = p q₂ := by
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1, hv1_eq]
      rw [mul_div_cancel₀ _ hα_ne]; ring
    have hu2 : u 2 = p q₃ := by
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb2, hv2_eq]
      rw [mul_div_cancel₀ _ hα_ne]; ring
    refine ⟨u, ⟨v, hv_tet, rfl⟩, ?_⟩
    ext i
    by_cases hi : i ∈ zhTetFinset t₀
    · have hi_cases : i = q₀ ∨ i = q₁ ∨ i = q₂ ∨ i = q₃ := by
        simpa [zhTetFinset, q₀, q₁, q₂, q₃] using hi
      rcases hi_cases with rfl | rfl | rfl | rfl
      · rw [zhStdTetEmbed, hBary_q0]
        change 1 - u 0 - u 1 - u 2 = p q₀
        linarith
      · rw [zhStdTetEmbed, hBary_q1]
        exact hu0
      · rw [zhStdTetEmbed, hBary_q2]
        exact hu1
      · rw [zhStdTetEmbed, hBary_q3]
        exact hu2
    · rw [zhStdTetEmbed, hBary_out _ i hi, hp_out i hi]
  have hShellCarr : ∀ {K : ZHCombMan3}
      {ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)}
      {f_minus_K : Finset (Fin K.n)},
      IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
      ∀ t ∈ K.tets, ∀ w ∈ zhSimplexCarrier K.n (zhTetFinset t), ι_K w ∈ W₁₁.carrier := by
    intro K ι_K f_minus_K hSh t ht w hw
    have himg : ι_K w ∈ ι_K '' K.carrier := Set.mem_image_of_mem ι_K ⟨t, ht, hw⟩
    rw [hSh.2.2.2.1] at himg
    exact himg.1
  have hSimpHom : ∀ {K : ZHCombMan3}
      {ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)}
      {f_minus_K : Finset (Fin K.n)} {α : ℝ},
      IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
      0 < α → α < 1 →
      ∀ t ∈ K.tets,
      (∀ z ∈ zhTetFinset t, ∀ q ∈ zhTetFinset t₀, (1 - α) / 4 ≤ (ι_K (Pi.single z 1)) q) →
      ι_K '' zhSimplexCarrier K.n (zhTetFinset t) ⊆ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α := by
    intro K ι_K f_minus_K α hSh hα0 hα1 t ht hVerts
    rintro _ ⟨w, hw, rfl⟩
    refine hHomBwd hα0 hα1 (hShellCarr hSh t ht w hw) ?_
    intro q hq
    rw [hSimpLin ι_K q hw]
    calc (1 - α) / 4
        = (∑ z ∈ zhTetFinset t, w z) * ((1 - α) / 4) := by rw [hSimpSum hw, one_mul]
      _ = ∑ z ∈ zhTetFinset t, w z * ((1 - α) / 4) := Finset.sum_mul _ _ _
      _ ≤ ∑ z ∈ zhTetFinset t, w z * (ι_K (Pi.single z 1)) q :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hVerts z hz q hq) (hw.1 z)

  let isBV : ∀ (K : ZHCombMan3), Fin K.n → Prop :=
    fun K v => ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f
  have hNonneg₀ : ∀ (u : Fin M₀.n), ∀ q ∈ zhTetFinset t₀,
      0 ≤ (ι₀ (Pi.single u 1)) q := by
    intro u q _
    obtain ⟨t, ht, hu_t⟩ := hShell₀.1.2.2.2.1 u
    rcases hShellCarr hShell₀ t ht (Pi.single u 1) (hSingleMem hu_t) with ⟨_, _, hnn, _, _⟩
    exact hnn q
  have hBdry₀ : ∀ (v : Fin M₀.n), isBV M₀ v →
      ∀ q ∈ zhTetFinset t₀, 3 / 16 ≤ (ι₀ (Pi.single v 1)) q := by
    rintro v ⟨f, hf, hv_f⟩ q hq
    have hv_bdry : Pi.single v (1 : ℝ) ∈ M₀.bdryCarrier := ⟨f, hf, hSingleMem hv_f⟩
    have himg : ι₀ (Pi.single v 1) ∈ ι₀ '' M₀.bdryCarrier := Set.mem_image_of_mem ι₀ hv_bdry
    rw [hShell₀.2.2.2.2.1] at himg
    rcases himg with ⟨u, ⟨hu_cl, _⟩, hEq⟩
    have hge := hHomFwd (α := 1 / 4) (by norm_num) ⟨u, hu_cl, hEq⟩ q hq
    linarith

  
  have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro m₁ m₂ g t
    ext y
    simp [zhTetFinset, fc1iMapTet4]
  have hBisectBV : ∀ {K : ZHCombMan3} {a b : Fin K.n},
      (∀ f' : Finset (Fin (K.n + 1)),
        (fc1iMidBisect K a b).isBdryFace f' ↔
          ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc) →
      (∀ i : Fin K.n, isBV (fc1iMidBisect K a b) (Fin.castSucc i) ↔ isBV K i) ∧
      ¬ isBV (fc1iMidBisect K a b) (Fin.last K.n) := by
    intro K a b hBdryEq
    constructor
    · intro i
      constructor
      · rintro ⟨f', hf', hmem⟩
        obtain ⟨f, hf, rfl⟩ := (hBdryEq f').mp hf'
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
        rw [Fin.castSucc_inj.mp hji] at hj
        exact ⟨f, hf, hj⟩
      · rintro ⟨f, hf, hi⟩
        exact ⟨f.image Fin.castSucc, (hBdryEq _).mpr ⟨f, hf, rfl⟩,
          Finset.mem_image_of_mem Fin.castSucc hi⟩
    · rintro ⟨f', hf', hmem⟩
      obtain ⟨f, _, rfl⟩ := (hBdryEq f').mp hf'
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact Fin.castSucc_ne_last j hj
  have hBisectTet : ∀ {K : ZHCombMan3} {a b : Fin K.n}
      {τ : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
      τ ∈ (fc1iMidBisect K a b).tets →
      ∃ t ∈ K.tets,
        (∀ x : Fin K.n, Fin.castSucc x ∈ zhTetFinset τ → x ∈ zhTetFinset t) ∧
        (Fin.last K.n ∈ zhTetFinset τ → a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
        (a ≠ b → ¬ (Fin.castSucc a ∈ zhTetFinset τ ∧ Fin.castSucc b ∈ zhTetFinset τ)) := by
    intro K a b τ hτ
    obtain ⟨t, ht, hτ_mem⟩ := List.mem_flatMap.mp hτ
    refine ⟨t, ht, ?_⟩
    by_cases hab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · simp [hab] at hτ_mem
      rcases hτ_mem with rfl | rfl
      · rw [hMapTetFinset]
        refine ⟨?_, fun _ => hab, ?_⟩
        · intro x hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
          dsimp [fc1iRepVert] at hyx
          split_ifs at hyx with hyb
          · exact absurd hyx.symm (Fin.castSucc_ne_last x)
          · rwa [← Fin.castSucc_inj.mp hyx]
        · rintro _ ⟨_, hcb⟩
          obtain ⟨y, _, hyb⟩ := Finset.mem_image.mp hcb
          dsimp [fc1iRepVert] at hyb
          split_ifs at hyb with hy_eq
          · exact Fin.castSucc_ne_last b hyb.symm
          · exact hy_eq (Fin.castSucc_inj.mp hyb)
      · rw [hMapTetFinset]
        refine ⟨?_, fun _ => hab, ?_⟩
        · intro x hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
          dsimp [fc1iRepVert] at hyx
          split_ifs at hyx with hya
          · exact absurd hyx.symm (Fin.castSucc_ne_last x)
          · rwa [← Fin.castSucc_inj.mp hyx]
        · rintro _ ⟨hca, _⟩
          obtain ⟨y, _, hya⟩ := Finset.mem_image.mp hca
          dsimp [fc1iRepVert] at hya
          split_ifs at hya with hy_eq
          · exact Fin.castSucc_ne_last a hya.symm
          · exact hy_eq (Fin.castSucc_inj.mp hya)
    · simp [hab] at hτ_mem
      subst hτ_mem
      rw [hMapTetFinset]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
        rwa [← Fin.castSucc_inj.mp hyx]
      · intro hlast
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hlast
        exact absurd hy (Fin.castSucc_ne_last y)
      · rintro _ ⟨hca, hcb⟩
        obtain ⟨ya, hya, hya_eq⟩ := Finset.mem_image.mp hca
        obtain ⟨yb, hyb, hyb_eq⟩ := Finset.mem_image.mp hcb
        rw [Fin.castSucc_inj.mp hya_eq] at hya
        rw [Fin.castSucc_inj.mp hyb_eq] at hyb
        exact hab ⟨hya, hyb⟩
  have hEmbInj : ∀ (n : ℕ), Function.Injective
      (fun p : Fin n × Fin n => (Fin.castSucc p.1, Fin.castSucc p.2)) := by
    intro n p₁ p₂ hEq
    rcases p₁ with ⟨x₁, y₁⟩
    rcases p₂ with ⟨x₂, y₂⟩
    simp only [Prod.mk.injEq, Fin.castSucc_inj] at hEq
    exact Prod.ext hEq.1 hEq.2

  
  let E_slow : ∀ (K : ZHCombMan3),
      ((Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)) → ℝ → Finset (Fin K.n × Fin K.n) :=
    fun K ι_K β' =>
      Finset.univ.filter (fun p : Fin K.n × Fin K.n =>
        (∃ t ∈ K.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t) ∧
        isBV K p.1 ∧ ¬ isBV K p.2 ∧
        ¬ (∀ q ∈ zhTetFinset t₀, β' ≤ (ι_K (Pi.single p.2 1)) q))
  have hRound : ∀ (β : ℝ), 0 ≤ β → β ≤ 3 / 16 →
      ∀ (k : ℕ) (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n)),
        (E_slow K ι_K ((3 / 16 + β) / 2)).card = k →
        IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
        (∀ v : Fin K.n, isBV K v → ∀ q ∈ zhTetFinset t₀, 3 / 16 ≤ (ι_K (Pi.single v 1)) q) →
        (∀ t ∈ K.tets, (∃ v ∈ zhTetFinset t, isBV K v) →
          ∀ u ∈ zhTetFinset t, ¬ isBV K u →
          ∀ q ∈ zhTetFinset t₀, β ≤ (ι_K (Pi.single u 1)) q) →
        ∃ (K_r : ZHCombMan3)
          (ι_r : (Fin K_r.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (f_minus_r : Finset (Fin K_r.n)),
          IsFC1iManifoldShell W₁₁ t₀ K_r ι_r f_minus_r ∧
          (∀ v : Fin K_r.n, isBV K_r v →
            ∀ q ∈ zhTetFinset t₀, 3 / 16 ≤ (ι_r (Pi.single v 1)) q) ∧
          (∀ t ∈ K_r.tets, (∃ v ∈ zhTetFinset t, isBV K_r v) →
            ∀ u ∈ zhTetFinset t, ¬ isBV K_r u →
            ∀ q ∈ zhTetFinset t₀, (3 / 16 + β) / 2 ≤ (ι_r (Pi.single u 1)) q) := by
    intro β hβ0 hβ_hi k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro K ι_K f_minus_K hcard hShell hBV_ge hInt_ge
      let β' : ℝ := (3 / 16 + β) / 2
      by_cases hne : (E_slow K ι_K β').Nonempty
      · obtain ⟨⟨v₀, u₀⟩, hmem⟩ := hne
        have hmem' : (∃ t ∈ K.tets, v₀ ∈ zhTetFinset t ∧ u₀ ∈ zhTetFinset t) ∧
            isBV K v₀ ∧ ¬ isBV K u₀ ∧
            ¬ (∀ q ∈ zhTetFinset t₀, β' ≤ (ι_K (Pi.single u₀ 1)) q) := by
          simpa only [E_slow, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
        rcases hmem' with ⟨hEdge, hv₀_bv, hu₀_nbv, _⟩
        have hv₀_ne_u₀ : v₀ ≠ u₀ := fun hEq => hu₀_nbv (hEq ▸ hv₀_bv)
        have hNotBdry : ∀ f : Finset (Fin K.n), K.isBdryFace f → ¬ (v₀ ∈ f ∧ u₀ ∈ f) :=
          fun f hf ⟨_, hu_f⟩ => hu₀_nbv ⟨f, hf, hu_f⟩
        obtain ⟨hShell', hBdryEq, hInclOld, hInclLast⟩ :=
          hBisect W₁₁ t₀ K ι_K f_minus_K v₀ u₀ hShell hv₀_ne_u₀ hEdge hNotBdry
        let K' := fc1iMidBisect K v₀ u₀
        let ι' := fc1iMidIncl ι_K v₀ u₀
        let f_minus' := f_minus_K.image Fin.castSucc
        obtain ⟨hBV_iff, hBV_last⟩ := hBisectBV hBdryEq
        have hBV_ge' : ∀ v' : Fin K'.n, isBV K' v' →
            ∀ q ∈ zhTetFinset t₀, 3 / 16 ≤ (ι' (Pi.single v' 1)) q := by
          intro v' hv' q hq
          refine Fin.lastCases (fun hlast => False.elim (hBV_last hlast)) ?_ v' hv'
          intro v hv_cs
          rw [hInclOld v]
          exact hBV_ge v ((hBV_iff v).mp hv_cs) q hq
        have hMid : ∀ q ∈ zhTetFinset t₀, β' ≤ (ι' (Pi.single (Fin.last K.n) 1)) q := by
          intro q hq
          rcases hEdge with ⟨t_e, ht_e, hv₀_t, hu₀_t⟩
          have h1 : 3 / 16 ≤ (ι_K (Pi.single v₀ 1)) q := hBV_ge v₀ hv₀_bv q hq
          have h2 : β ≤ (ι_K (Pi.single u₀ 1)) q :=
            hInt_ge t_e ht_e ⟨v₀, hv₀_t, hv₀_bv⟩ u₀ hu₀_t hu₀_nbv q hq
          change β' ≤ (fc1iMidIncl ι_K v₀ u₀ (Pi.single (Fin.last K.n) 1)) q
          rw [hInclLast]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          dsimp [β']
          linarith
        have hInt_ge' : ∀ τ ∈ K'.tets, (∃ v' ∈ zhTetFinset τ, isBV K' v') →
            ∀ u' ∈ zhTetFinset τ, ¬ isBV K' u' →
            ∀ q ∈ zhTetFinset t₀, β ≤ (ι' (Pi.single u' 1)) q := by
          rintro τ hτ ⟨v', hv'_τ, hv'_bv⟩ u' hu'_τ hu'_nbv q hq
          obtain ⟨t, ht, hOld_t, _, _⟩ := hBisectTet hτ
          have hv_ex : ∃ v : Fin K.n, v' = Fin.castSucc v ∧ isBV K v := by
            refine Fin.lastCases (fun hlast => False.elim (hBV_last hlast)) ?_ v' hv'_bv
            intro v hv_cs
            exact ⟨v, rfl, (hBV_iff v).mp hv_cs⟩
          rcases hv_ex with ⟨v, rfl, hv_bv⟩
          have hv_t : v ∈ zhTetFinset t := hOld_t v hv'_τ
          refine Fin.lastCases ?_ ?_ u' hu'_τ hu'_nbv
          · intro _ _
            have hm := hMid q hq
            dsimp [β'] at hm
            linarith
          · intro u hu_cs_τ hu_cs_nbv
            rw [hInclOld u]
            exact hInt_ge t ht ⟨v, hv_t, hv_bv⟩ u (hOld_t u hu_cs_τ)
              (fun hbv => hu_cs_nbv ((hBV_iff u).mpr hbv)) q hq
        let emb : Fin K.n × Fin K.n → Fin K'.n × Fin K'.n :=
          fun p => (Fin.castSucc p.1, Fin.castSucc p.2)
        have hSub : E_slow K' ι' β' ⊆ ((E_slow K ι_K β').erase (v₀, u₀)).image emb := by
          rintro ⟨v', u'⟩ hp'
          simp only [E_slow, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
          rcases hp' with ⟨⟨τ, hτ, hv'_τ, hu'_τ⟩, hv'_bv, hu'_nbv, hSlow'⟩
          obtain ⟨t, ht, hOld_t, _, hNotBoth⟩ := hBisectTet hτ
          have hv_ex : ∃ v : Fin K.n, v' = Fin.castSucc v ∧ isBV K v := by
            refine Fin.lastCases (fun hlast => False.elim (hBV_last hlast)) ?_ v' hv'_bv
            intro v hv_cs
            exact ⟨v, rfl, (hBV_iff v).mp hv_cs⟩
          rcases hv_ex with ⟨v, rfl, hv_bv⟩
          have hu_ex : ∃ u : Fin K.n, u' = Fin.castSucc u := by
            refine Fin.lastCases ?_ (fun u _ => ⟨u, rfl⟩) u' hSlow'
            intro hSlow_last
            exact False.elim (hSlow_last hMid)
          rcases hu_ex with ⟨u, rfl⟩
          have hu_nbv : ¬ isBV K u := fun hbv => hu'_nbv ((hBV_iff u).mpr hbv)
          have hSlow : ¬ (∀ q ∈ zhTetFinset t₀, β' ≤ (ι_K (Pi.single u 1)) q) := by
            intro hall
            apply hSlow'
            intro q hq
            change β' ≤ (fc1iMidIncl ι_K v₀ u₀ (Pi.single (Fin.castSucc u) 1)) q
            rw [hInclOld u]
            exact hall q hq
          have hvu_ne : (v, u) ≠ (v₀, u₀) := by
            intro hEq
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact hNotBoth hv₀_ne_u₀ ⟨hv'_τ, hu'_τ⟩
          have hvu_mem : (v, u) ∈ E_slow K ι_K β' := by
            simp only [E_slow, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨t, ht, hOld_t v hv'_τ, hOld_t u hu'_τ⟩, hv_bv, hu_nbv, hSlow⟩
          exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_erase.mpr ⟨hvu_ne, hvu_mem⟩, rfl⟩
        have hcard_lt : (E_slow K' ι' β').card < k := by
          calc (E_slow K' ι' β').card
              ≤ (((E_slow K ι_K β').erase (v₀, u₀)).image emb).card := Finset.card_le_card hSub
            _ = ((E_slow K ι_K β').erase (v₀, u₀)).card :=
                Finset.card_image_of_injective _ (hEmbInj K.n)
            _ < (E_slow K ι_K β').card := Finset.card_erase_lt_of_mem hmem
            _ = k := hcard
        exact ih _ hcard_lt K' ι' f_minus' rfl hShell' hBV_ge' hInt_ge'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨K, ι_K, f_minus_K, hShell, hBV_ge, ?_⟩
        rintro t ht ⟨v, hv_t, hv_bv⟩ u hu_t hu_nbv
        by_contra hnot
        have hmem : (v, u) ∈ E_slow K ι_K β' := by
          simp only [E_slow, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨t, ht, hv_t, hu_t⟩, hv_bv, hu_nbv, hnot⟩
        rw [hne] at hmem
        simp at hmem

  obtain ⟨M₁, ι_M₁, f_minus_M₁, hShell_M₁, hBV_M₁, hInt_M₁⟩ :=
    hRound 0 le_rfl (by norm_num) _ M₀ ι₀ f_minus₀ rfl hShell₀ hBdry₀
      (fun _ _ _ u _ _ q hq => hNonneg₀ u q hq)
  have hInt_M₁' : ∀ t ∈ M₁.tets, (∃ v ∈ zhTetFinset t, isBV M₁ v) →
      ∀ u ∈ zhTetFinset t, ¬ isBV M₁ u →
      ∀ q ∈ zhTetFinset t₀, (3 / 32 : ℝ) ≤ (ι_M₁ (Pi.single u 1)) q := by
    intro t ht hex u hu hnbv q hq
    have h := hInt_M₁ t ht hex u hu hnbv q hq
    linarith
  obtain ⟨M₂, ι_M₂, f_minus_M₂, hShell_M₂, hBV_M₂, hInt_M₂⟩ :=
    hRound (3 / 32) (by norm_num) (by norm_num) _ M₁ ι_M₁ f_minus_M₁ rfl hShell_M₁ hBV_M₁ hInt_M₁'
  have hInt_M₂' : ∀ t ∈ M₂.tets, (∃ v ∈ zhTetFinset t, isBV M₂ v) →
      ∀ u ∈ zhTetFinset t, ¬ isBV M₂ u →
      ∀ q ∈ zhTetFinset t₀, (9 / 64 : ℝ) ≤ (ι_M₂ (Pi.single u 1)) q := by
    intro t ht hex u hu hnbv q hq
    have h := hInt_M₂ t ht hex u hu hnbv q hq
    linarith
  obtain ⟨K₁, ι₁, f_minus₁, hShell₁, hBV_K₁, hInt_K₁⟩ :=
    hRound (9 / 64) (by norm_num) (by norm_num) _ M₂ ι_M₂ f_minus_M₂ rfl hShell_M₂ hBV_M₂ hInt_M₂'
  have hBdryStar₁ : ∀ t ∈ K₁.tets, (∃ v ∈ zhTetFinset t, isBV K₁ v) →
      ∀ z ∈ zhTetFinset t, ∀ q ∈ zhTetFinset t₀, 21 / 128 ≤ (ι₁ (Pi.single z 1)) q := by
    intro t ht hex z hz q hq
    by_cases hbz : isBV K₁ z
    · have h := hBV_K₁ z hbz q hq
      linarith
    · have h := hInt_K₁ t ht hex z hz hbz q hq
      linarith

  
  have hSqSelf : ∀ p : Fin W₁₁.n → ℝ, fc1iSqDist p p = 0 := by
    intro p; simp [fc1iSqDist]
  have hSqNonneg : ∀ p q : Fin W₁₁.n → ℝ, 0 ≤ fc1iSqDist p q := by
    intro p q; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSqSymm : ∀ p q : Fin W₁₁.n → ℝ, fc1iSqDist p q = fc1iSqDist q p := by
    intro p q
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hApollonius : ∀ w p q : Fin W₁₁.n → ℝ,
      fc1iSqDist w ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) =
        (1 / 2 : ℝ) * fc1iSqDist w p + (1 / 2 : ℝ) * fc1iSqDist w q -
          (1 / 4 : ℝ) * fc1iSqDist p q := by
    intro w p q
    have hpt : ∀ i : Fin W₁₁.n,
        (w i - (((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) i)) ^ 2 =
          (1 / 2 : ℝ) * (w i - p i) ^ 2 + (1 / 2 : ℝ) * (w i - q i) ^ 2 -
            (1 / 4 : ℝ) * (p i - q i) ^ 2 := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [fc1iSqDist]
    calc ∑ i : Fin W₁₁.n, (w i - (((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) i)) ^ 2
        = ∑ i : Fin W₁₁.n, ((1 / 2 : ℝ) * (w i - p i) ^ 2 +
            (1 / 2 : ℝ) * (w i - q i) ^ 2 - (1 / 4 : ℝ) * (p i - q i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => hpt i
      _ = (∑ i : Fin W₁₁.n, (1 / 2 : ℝ) * (w i - p i) ^ 2) +
          (∑ i : Fin W₁₁.n, (1 / 2 : ℝ) * (w i - q i) ^ 2) -
          (∑ i : Fin W₁₁.n, (1 / 4 : ℝ) * (p i - q i) ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (1 / 2 : ℝ) * (∑ i : Fin W₁₁.n, (w i - p i) ^ 2) +
          (1 / 2 : ℝ) * (∑ i : Fin W₁₁.n, (w i - q i) ^ 2) -
          (1 / 4 : ℝ) * (∑ i : Fin W₁₁.n, (p i - q i) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

  let A_ord : ∀ (K : ZHCombMan3), Finset (Fin K.n × Fin K.n) :=
    fun K => Finset.univ.filter (fun p : Fin K.n × Fin K.n =>
      p.1 < p.2 ∧
      (∃ t ∈ K.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t) ∧
      ¬ isBV K p.1 ∧ ¬ isBV K p.2)
  let sqEdge : ∀ (K : ZHCombMan3),
      ((Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)) → Fin K.n × Fin K.n → ℝ :=
    fun _ ι_K p => fc1iSqDist (ι_K (Pi.single p.1 1)) (ι_K (Pi.single p.2 1))
  let B_ord : ∀ (K : ZHCombMan3),
      ((Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)) → ℝ → Finset (Fin K.n × Fin K.n) :=
    fun K ι_K S₀ => (A_ord K).filter (fun p => (5 / 6 : ℝ) * S₀ < sqEdge K ι_K p)

  have hSweep : ∀ (S₀ : ℝ), 0 < S₀ →
      ∀ (k : ℕ) (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n)),
        (B_ord K ι_K S₀).card = k →
        IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
        (∀ t ∈ K.tets, (∃ v ∈ zhTetFinset t, isBV K v) →
          ∀ z ∈ zhTetFinset t, ∀ q ∈ zhTetFinset t₀, 21 / 128 ≤ (ι_K (Pi.single z 1)) q) →
        (∀ p ∈ A_ord K, sqEdge K ι_K p ≤ S₀) →
        ∃ (K_sw : ZHCombMan3)
          (ι_sw : (Fin K_sw.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (f_minus_sw : Finset (Fin K_sw.n)),
          IsFC1iManifoldShell W₁₁ t₀ K_sw ι_sw f_minus_sw ∧
          (∀ t ∈ K_sw.tets, (∃ v ∈ zhTetFinset t, isBV K_sw v) →
            ∀ z ∈ zhTetFinset t, ∀ q ∈ zhTetFinset t₀, 21 / 128 ≤ (ι_sw (Pi.single z 1)) q) ∧
          (∀ p ∈ A_ord K_sw, sqEdge K_sw ι_sw p ≤ (5 / 6 : ℝ) * S₀) := by
    intro S₀ hS₀ k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro K ι_K f_minus_K hcard hShell hBdryStar hUp
      by_cases hne : (B_ord K ι_K S₀).Nonempty
      · obtain ⟨⟨a, b⟩, hab_mem⟩ := hne
        have hab_prop : ((a < b ∧ (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
            ¬ isBV K a ∧ ¬ isBV K b) ∧ (5 / 6 : ℝ) * S₀ < sqEdge K ι_K (a, b)) := by
          simpa only [B_ord, A_ord, Finset.mem_filter, Finset.mem_univ, true_and] using hab_mem
        rcases hab_prop with ⟨⟨hab_lt, hEdge, ha_nbv, hb_nbv⟩, hab_gt⟩
        have hab_ne : a ≠ b := ne_of_lt hab_lt
        have hNotBdry : ∀ f : Finset (Fin K.n), K.isBdryFace f → ¬ (a ∈ f ∧ b ∈ f) :=
          fun f hf ⟨ha_f, _⟩ => ha_nbv ⟨f, hf, ha_f⟩
        obtain ⟨hShell', hBdryEq, hInclOld, hInclLast⟩ :=
          hBisect W₁₁ t₀ K ι_K f_minus_K a b hShell hab_ne hEdge hNotBdry
        let K' := fc1iMidBisect K a b
        let ι' := fc1iMidIncl ι_K a b
        let f_minus' := f_minus_K.image Fin.castSucc
        obtain ⟨hBV_iff, hBV_last⟩ := hBisectBV hBdryEq
        have hBdryStar' : ∀ τ ∈ K'.tets, (∃ v' ∈ zhTetFinset τ, isBV K' v') →
            ∀ z' ∈ zhTetFinset τ, ∀ q ∈ zhTetFinset t₀,
              21 / 128 ≤ (ι' (Pi.single z' 1)) q := by
          rintro τ hτ ⟨v', hv'_τ, hv'_bv⟩ z' hz'_τ q hq
          obtain ⟨t, ht, hOld_t, hLast_t, _⟩ := hBisectTet hτ
          have hv_ex : ∃ v : Fin K.n, v' = Fin.castSucc v ∧ isBV K v := by
            refine Fin.lastCases (fun hlast => False.elim (hBV_last hlast)) ?_ v' hv'_bv
            intro v hv_cs
            exact ⟨v, rfl, (hBV_iff v).mp hv_cs⟩
          rcases hv_ex with ⟨v, rfl, hv_bv⟩
          have hex_t : ∃ v ∈ zhTetFinset t, isBV K v := ⟨v, hOld_t v hv'_τ, hv_bv⟩
          refine Fin.lastCases ?_ ?_ z' hz'_τ
          · intro hlast_τ
            obtain ⟨ha_t, hb_t⟩ := hLast_t hlast_τ
            have ha_q := hBdryStar t ht hex_t a ha_t q hq
            have hb_q := hBdryStar t ht hex_t b hb_t q hq
            change 21 / 128 ≤ (fc1iMidIncl ι_K a b (Pi.single (Fin.last K.n) 1)) q
            rw [hInclLast]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linarith
          · intro z hz_cs_τ
            rw [hInclOld z]
            exact hBdryStar t ht hex_t z (hOld_t z hz_cs_τ) q hq
        let emb : Fin K.n × Fin K.n → Fin K'.n × Fin K'.n :=
          fun p => (Fin.castSucc p.1, Fin.castSucc p.2)
        have hNewEdges : ∀ p' ∈ A_ord K',
            sqEdge K' ι' p' ≤ S₀ ∧
            ((5 / 6 : ℝ) * S₀ < sqEdge K' ι' p' →
              p' ∈ ((B_ord K ι_K S₀).erase (a, b)).image emb) := by
          rintro ⟨x', y'⟩ hp'
          simp only [A_ord, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
          rcases hp' with ⟨hxy'_lt, ⟨τ, hτ, hx'_τ, hy'_τ⟩, hx'_nbv, hy'_nbv⟩
          obtain ⟨t, ht, hOld_t, hLast_t, hNotBoth⟩ := hBisectTet hτ
          have hx_ex : ∃ x : Fin K.n, x' = Fin.castSucc x := by
            refine Fin.lastCases ?_ (fun x _ => ⟨x, rfl⟩) x' hxy'_lt
            intro hlt_last
            have h1 : K.n < y'.val := hlt_last
            have h2 : y'.val < K.n + 1 := y'.isLt
            omega
          rcases hx_ex with ⟨x, rfl⟩
          have hx_t : x ∈ zhTetFinset t := hOld_t x hx'_τ
          have hx_nbv : ¬ isBV K x := fun hbv => hx'_nbv ((hBV_iff x).mpr hbv)
          refine Fin.lastCases ?_ ?_ y' hxy'_lt hy'_τ hy'_nbv
          · intro _ hlast_τ _
            obtain ⟨ha_t, hb_t⟩ := hLast_t hlast_τ
            have hPairUp : ∀ {c : Fin K.n}, c ∈ zhTetFinset t → ¬ isBV K c →
                fc1iSqDist (ι_K (Pi.single x 1)) (ι_K (Pi.single c 1)) ≤ S₀ := by
              intro c hc_t hc_nbv
              rcases lt_trichotomy x c with hlt | rfl | hgt
              · refine hUp (x, c) ?_
                simp only [A_ord, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hlt, ⟨t, ht, hx_t, hc_t⟩, hx_nbv, hc_nbv⟩
              · rw [hSqSelf]; exact le_of_lt hS₀
              · rw [hSqSymm]
                refine hUp (c, x) ?_
                simp only [A_ord, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hgt, ⟨t, ht, hc_t, hx_t⟩, hc_nbv, hx_nbv⟩
            have hMidSq : sqEdge K' ι' (Fin.castSucc x, Fin.last K.n) ≤ (19 / 24 : ℝ) * S₀ := by
              change fc1iSqDist (fc1iMidIncl ι_K a b (Pi.single (Fin.castSucc x) 1))
                (fc1iMidIncl ι_K a b (Pi.single (Fin.last K.n) 1)) ≤ (19 / 24 : ℝ) * S₀
              rw [hInclOld x, hInclLast, hApollonius]
              have hxa := hPairUp ha_t ha_nbv
              have hxb := hPairUp hb_t hb_nbv
              dsimp only [sqEdge] at hab_gt
              linarith
            exact ⟨by linarith, fun hgt => False.elim (by linarith)⟩
          · intro y hxy_cs hy_cs_τ hy_cs_nbv
            have hxy_lt : x < y := Fin.castSucc_lt_castSucc_iff.mp hxy_cs
            have hy_t : y ∈ zhTetFinset t := hOld_t y hy_cs_τ
            have hy_nbv : ¬ isBV K y := fun hbv => hy_cs_nbv ((hBV_iff y).mpr hbv)
            have hxy_mem_A : (x, y) ∈ A_ord K := by
              simp only [A_ord, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hxy_lt, ⟨t, ht, hx_t, hy_t⟩, hx_nbv, hy_nbv⟩
            have hSqEq : sqEdge K' ι' (Fin.castSucc x, Fin.castSucc y) = sqEdge K ι_K (x, y) := by
              change fc1iSqDist (fc1iMidIncl ι_K a b (Pi.single (Fin.castSucc x) 1))
                (fc1iMidIncl ι_K a b (Pi.single (Fin.castSucc y) 1)) =
                fc1iSqDist (ι_K (Pi.single x 1)) (ι_K (Pi.single y 1))
              rw [hInclOld x, hInclOld y]
            have hxy_ne : (x, y) ≠ (a, b) := by
              intro hEq
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact hNotBoth hab_ne ⟨hx'_τ, hy_cs_τ⟩
            refine ⟨by rw [hSqEq]; exact hUp (x, y) hxy_mem_A, ?_⟩
            intro hgt
            rw [hSqEq] at hgt
            have hxy_mem_B : (x, y) ∈ B_ord K ι_K S₀ := by
              simp only [B_ord, Finset.mem_filter]
              exact ⟨hxy_mem_A, hgt⟩
            exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_erase.mpr ⟨hxy_ne, hxy_mem_B⟩, rfl⟩
        have hUp' : ∀ p' ∈ A_ord K', sqEdge K' ι' p' ≤ S₀ :=
          fun p' hp' => (hNewEdges p' hp').1
        have hSub : B_ord K' ι' S₀ ⊆ ((B_ord K ι_K S₀).erase (a, b)).image emb := by
          intro p' hp'
          have hp'_mem : p' ∈ A_ord K' ∧ (5 / 6 : ℝ) * S₀ < sqEdge K' ι' p' := by
            simpa only [B_ord, Finset.mem_filter] using hp'
          exact (hNewEdges p' hp'_mem.1).2 hp'_mem.2
        have hcard_lt : (B_ord K' ι' S₀).card < k := by
          calc (B_ord K' ι' S₀).card
              ≤ (((B_ord K ι_K S₀).erase (a, b)).image emb).card := Finset.card_le_card hSub
            _ = ((B_ord K ι_K S₀).erase (a, b)).card :=
                Finset.card_image_of_injective _ (hEmbInj K.n)
            _ < (B_ord K ι_K S₀).card := Finset.card_erase_lt_of_mem hab_mem
            _ = k := hcard
        exact ih _ hcard_lt K' ι' f_minus' rfl hShell' hBdryStar' hUp'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨K, ι_K, f_minus_K, hShell, hBdryStar, ?_⟩
        intro p hp
        by_contra hnot
        have hgt : (5 / 6 : ℝ) * S₀ < sqEdge K ι_K p := lt_of_not_ge hnot
        have hmem_B : p ∈ B_ord K ι_K S₀ := by
          simp only [B_ord, Finset.mem_filter]
          exact ⟨hp, hgt⟩
        rw [hne] at hmem_B
        simp at hmem_B

  let S_init : ℝ := 1 + ∑ p ∈ A_ord K₁, sqEdge K₁ ι₁ p
  have hSum_nonneg : 0 ≤ ∑ p ∈ A_ord K₁, sqEdge K₁ ι₁ p :=
    Finset.sum_nonneg fun _ _ => hSqNonneg _ _
  have hS_init_pos : 0 < S_init := by dsimp [S_init]; linarith
  have hUp_init : ∀ p ∈ A_ord K₁, sqEdge K₁ ι₁ p ≤ S_init := by
    intro p hp
    have hle := Finset.single_le_sum (f := sqEdge K₁ ι₁) (fun _ _ => hSqNonneg _ _) hp
    dsimp [S_init]; linarith
  have hIter : ∀ (r : ℕ),
      ∃ (K_r : ZHCombMan3)
        (ι_r : (Fin K_r.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_r : Finset (Fin K_r.n)),
        IsFC1iManifoldShell W₁₁ t₀ K_r ι_r f_minus_r ∧
        (∀ t ∈ K_r.tets, (∃ v ∈ zhTetFinset t, isBV K_r v) →
          ∀ z ∈ zhTetFinset t, ∀ q ∈ zhTetFinset t₀, 21 / 128 ≤ (ι_r (Pi.single z 1)) q) ∧
        (∀ p ∈ A_ord K_r, sqEdge K_r ι_r p ≤ (5 / 6 : ℝ) ^ r * S_init) := by
    intro r
    induction r with
    | zero =>
      refine ⟨K₁, ι₁, f_minus₁, hShell₁, hBdryStar₁, ?_⟩
      intro p hp
      simpa using hUp_init p hp
    | succ r ih =>
      obtain ⟨K_r, ι_r, f_minus_r, hSh_r, hBS_r, hUp_r⟩ := ih
      have hSr_pos : 0 < (5 / 6 : ℝ) ^ r * S_init :=
        mul_pos (pow_pos (by norm_num) r) hS_init_pos
      obtain ⟨K_next, ι_next, f_next, hSh_n, hBS_n, hUp_n⟩ :=
        hSweep ((5 / 6 : ℝ) ^ r * S_init) hSr_pos _ K_r ι_r f_minus_r rfl hSh_r hBS_r hUp_r
      refine ⟨K_next, ι_next, f_next, hSh_n, hBS_n, ?_⟩
      intro p hp
      calc sqEdge K_next ι_next p
          ≤ (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ r * S_init) := hUp_n p hp
        _ = (5 / 6 : ℝ) ^ (r + 1) * S_init := by rw [pow_succ']; ring

  obtain ⟨R, hR_pow⟩ := exists_pow_lt_of_lt_one
    (div_pos (sq_pos_of_pos hδ_pos) hS_init_pos) (by norm_num : (5 / 6 : ℝ) < 1)
  have hR_lt : (5 / 6 : ℝ) ^ R * S_init < δ ^ 2 :=
    (lt_div_iff₀ hS_init_pos).mp hR_pow
  obtain ⟨K₀, ι_K₀, f_minus_K₀, hShell_K₀, hBdryStar_K₀, hUp_K₀⟩ := hIter R

  have hMesh_K₀ : ∀ t ∈ K₀.tets,
      (∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f) →
      ∀ w₁ ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
      ∀ w₂ ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
        ‖ι_K₀ w₁ - ι_K₀ w₂‖ < δ := by
    intro t ht hNoTouch w₁ hw₁ w₂ hw₂
    let S := zhTetFinset t
    have hS_ne : S.Nonempty := ⟨t.1, by simp [S, zhTetFinset]⟩
    have hNoBV : ∀ v ∈ S, ¬ isBV K₀ v := by
      rintro v hv ⟨f, hf, hvf⟩
      exact hNoTouch v hv f hf hvf
    have hVertDiff : ∀ u ∈ S, ∀ v ∈ S, ∀ i : Fin W₁₁.n,
        |(ι_K₀ (Pi.single u 1)) i - (ι_K₀ (Pi.single v 1)) i| < δ := by
      intro u hu v hv i
      by_cases huv : u = v
      · subst huv; simp [hδ_pos]
      · have hsq_lt : fc1iSqDist (ι_K₀ (Pi.single u 1)) (ι_K₀ (Pi.single v 1)) < δ ^ 2 := by
          rcases lt_trichotomy u v with hlt | hEq | hgt
          · refine lt_of_le_of_lt (hUp_K₀ (u, v) ?_) hR_lt
            simp only [A_ord, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hlt, ⟨t, ht, hu, hv⟩, hNoBV u hu, hNoBV v hv⟩
          · exact absurd hEq huv
          · rw [hSqSymm]
            refine lt_of_le_of_lt (hUp_K₀ (v, u) ?_) hR_lt
            simp only [A_ord, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hgt, ⟨t, ht, hv, hu⟩, hNoBV v hv, hNoBV u hu⟩
        have hcoord_sq : ((ι_K₀ (Pi.single u 1)) i - (ι_K₀ (Pi.single v 1)) i) ^ 2 ≤
            fc1iSqDist (ι_K₀ (Pi.single u 1)) (ι_K₀ (Pi.single v 1)) := by
          unfold fc1iSqDist
          exact Finset.single_le_sum
            (f := fun j : Fin W₁₁.n => ((ι_K₀ (Pi.single u 1)) j - (ι_K₀ (Pi.single v 1)) j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have habs := sq_lt_sq.mp (lt_of_le_of_lt hcoord_sq hsq_lt)
        rwa [abs_of_pos hδ_pos] at habs
    rw [pi_norm_lt_iff hδ_pos]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    obtain ⟨u_lo, hu_lo_mem, hu_lo⟩ :=
      Finset.exists_min_image S (fun u => (ι_K₀ (Pi.single u 1)) i) hS_ne
    obtain ⟨u_hi, hu_hi_mem, hu_hi⟩ :=
      Finset.exists_max_image S (fun u => (ι_K₀ (Pi.single u 1)) i) hS_ne
    have hBound : ∀ w ∈ zhSimplexCarrier K₀.n S,
        (ι_K₀ (Pi.single u_lo 1)) i ≤ (ι_K₀ w) i ∧
        (ι_K₀ w) i ≤ (ι_K₀ (Pi.single u_hi 1)) i := by
      intro w hw
      rw [hSimpLin ι_K₀ i hw]
      constructor
      · calc (ι_K₀ (Pi.single u_lo 1)) i
            = (∑ u ∈ S, w u) * (ι_K₀ (Pi.single u_lo 1)) i := by rw [hSimpSum hw, one_mul]
          _ = ∑ u ∈ S, w u * (ι_K₀ (Pi.single u_lo 1)) i := Finset.sum_mul _ _ _
          _ ≤ ∑ u ∈ S, w u * (ι_K₀ (Pi.single u 1)) i :=
              Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hu_lo u hu) (hw.1 u)
      · calc ∑ u ∈ S, w u * (ι_K₀ (Pi.single u 1)) i
            ≤ ∑ u ∈ S, w u * (ι_K₀ (Pi.single u_hi 1)) i :=
              Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hu_hi u hu) (hw.1 u)
          _ = (∑ u ∈ S, w u) * (ι_K₀ (Pi.single u_hi 1)) i := (Finset.sum_mul _ _ _).symm
          _ = (ι_K₀ (Pi.single u_hi 1)) i := by rw [hSimpSum hw, one_mul]
    obtain ⟨h1_lo, h1_hi⟩ := hBound w₁ hw₁
    obtain ⟨h2_lo, h2_hi⟩ := hBound w₂ hw₂
    have habs_le : |(ι_K₀ w₁) i - (ι_K₀ w₂) i| ≤
        (ι_K₀ (Pi.single u_hi 1)) i - (ι_K₀ (Pi.single u_lo 1)) i :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact lt_of_le_of_lt
      (le_trans habs_le (le_abs_self _))
      (hVertDiff u_hi hu_hi_mem u_lo hu_lo_mem i)

  
  refine ⟨K₀, ι_K₀, f_minus_K₀, hShell_K₀, ?_, hMesh_K₀, ?_⟩
  · intro t ht hTouch
    refine hSimpHom hShell_K₀ (by norm_num) (by norm_num) t ht ?_
    intro z hz q hq
    have h := hBdryStar_K₀ t ht hTouch z hz q hq
    linarith
  · intro t ht hNotDisj
    obtain ⟨_, ⟨w₀, hw₀, rfl⟩, hp₀_716⟩ := Set.not_disjoint_iff.mp hNotDisj
    have hw₀_964 : ∀ q ∈ zhTetFinset t₀, 9 / 64 ≤ (ι_K₀ w₀) q := by
      intro q hq
      have h := hHomFwd (α := 7 / 16) (by norm_num) hp₀_716 q hq
      linarith
    by_cases hTouch : ∃ v ∈ zhTetFinset t, isBV K₀ v
    · refine hSimpHom hShell_K₀ (by norm_num) (by norm_num) t ht ?_
      intro z hz q hq
      have h := hBdryStar_K₀ t ht hTouch z hz q hq
      linarith
    · have hNoTouch : ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f :=
        fun v hv f hf hvf => hTouch ⟨v, hv, f, hf, hvf⟩
      rintro _ ⟨w, hw, rfl⟩
      refine hHomBwd (by norm_num) (by norm_num) (hShellCarr hShell_K₀ t ht w hw) ?_
      intro q hq
      have hlt : ‖ι_K₀ w - ι_K₀ w₀‖ < δ := hMesh_K₀ t ht hNoTouch w hw w₀ hw₀
      have hcoord : ‖(ι_K₀ w - ι_K₀ w₀) q‖ < δ := (pi_norm_lt_iff hδ_pos).mp hlt q
      rw [Pi.sub_apply, Real.norm_eq_abs] at hcoord
      have hdiff := abs_lt.mp hcoord
      have h964 := hw₀_964 q hq
      linarith


theorem fc1_winding_edge_walk_extraction : ∀ (W₁₁ K₀ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι_K₀ : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K₀ : Finset (Fin K₀.n))
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₀ : (Fin W₁₁.n → ℝ) → Torus3)
      (H₀ : ℝ × (Fin W₁₁.n → ℝ) → Torus3),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsFC1iManifoldShell W₁₁ t₀ K₀ ι_K₀ f_minus_K₀ →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      ContinuousOn φ₀ W₁₁.carrier →
      ContinuousOn H₀ (Set.Icc (0 : ℝ) 1 ×ˢ W₁₁.carrier) →
      (∀ w ∈ W₁₁.carrier, H₀ (0, w) = Φ₁₁ w ∧ H₀ (1, w) = φ₀ w) →
      (∀ u ∈ wtClosedHomTet (1 / 2), φ₀ (zhStdTetEmbed W₁₁.n t₀ u) = 0) →
      (∀ t ∈ K₀.tets,
        ∀ w₁ ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
        ∀ w₂ ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
          fc1iCircleClose (1 / 32) (φ₀ (ι_K₀ w₁)).1 (φ₀ (ι_K₀ w₂)).1) →
      (∀ t ∈ K₀.tets,
        ¬ Disjoint (ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t))
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (7 / 16)) →
        ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t) ⊆
          zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 2)) →
      ∃ (W₀ : List (Fin K₀.n)) (L : Fin (W₀.length + 1) → ℝ),
        3 ≤ W₀.length ∧
        (∀ k : Fin W₀.length,
          ∃ t ∈ K₀.tets,
            ({W₀[k.val]'k.isLt,
              W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin K₀.n)) ⊆ zhTetFinset t) ∧
        (∀ k : Fin W₀.length,
          QuotientAddGroup.mk (L k.castSucc) =
            (φ₀ (ι_K₀ (Pi.single (W₀[k.val]'k.isLt) 1))).1) ∧
        (∀ h0 : 0 < W₀.length,
          QuotientAddGroup.mk (L (Fin.last W₀.length)) =
            (φ₀ (ι_K₀ (Pi.single (W₀[0]'h0) 1))).1) ∧
        (∀ k : Fin W₀.length, |L k.succ - L k.castSucc| < 1 / 8) ∧
        L (Fin.last W₀.length) = L 0 + 1 :=
by
  classical
  intro W₁₁ K₀ t₀ ι_K₀ f_minus_K₀ Φ₁₁ Φ₁₁_inv φ₀ H₀
    hMan_W11 ht0 hShell
    _hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv _hLeft_Φ11 hRight_Φ11
    _hCont_φ0 hCont_H0 hH0_ends hφ0_zero
    hVar_K0 hBuf7_16
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let q₁ : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hc₁ : IsCoveringMap q₁ := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hq1_zero : q₁ 0 = 0 := QuotientAddGroup.mk_zero _
  have hq1_int : ∀ m : ℤ, q₁ (m : ℝ) = 0 := by
    intro m
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
  have hq1_one : q₁ 1 = 0 := by
    simpa using hq1_int 1
  have hq1_add : ∀ a b : ℝ, q₁ (a + b) = q₁ a + q₁ b :=
    fun a b => QuotientAddGroup.mk_add _ a b
  have hq1_sub : ∀ a b : ℝ, q₁ (a - b) = q₁ a - q₁ b :=
    fun a b => QuotientAddGroup.mk_sub _ a b
  have hq1_eq_zero_int : ∀ x : ℝ, q₁ x = 0 → ∃ m : ℤ, x = (m : ℝ) := by
    intro x hx
    rcases (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hx with ⟨m, hm⟩
    exact ⟨m, by simpa using hm.symm⟩
  have hq1_small_zero : ∀ x : ℝ, q₁ x = 0 → |x| < 1 → x = 0 := by
    intro x hx hlt
    rcases hq1_eq_zero_int x hx with ⟨m, rfl⟩
    by_contra hm0
    have hm_ne : m ≠ 0 := fun h => hm0 (by simp [h])
    have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    have h1r : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h1
    linarith
  have hint_close_eq : ∀ m₁ m₂ : ℤ, |(m₂ : ℝ) - (m₁ : ℝ)| < 1 → m₁ = m₂ := by
    intro m₁ m₂ hlt
    by_contra hne
    have hdiff : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have h1 : (1 : ℤ) ≤ |m₂ - m₁| := Int.one_le_abs hdiff
    have h1r : (1 : ℝ) ≤ |((m₂ - m₁ : ℤ) : ℝ)| := by exact_mod_cast h1
    rw [Int.cast_sub] at h1r
    linarith

  
  
  
  let γ_raw : ℝ → (Fin W₁₁.n → ℝ) :=
    fun t => Φ₁₁_inv (torus3Proj (BraidClosure.mkR3 t 0 0))
  have hmk_smul : ∀ t : ℝ, BraidClosure.mkR3 t 0 0 = t • BraidClosure.mkR3 1 0 0 := by
    intro t
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply]
  have hCont_mk : Continuous (fun t : ℝ => BraidClosure.mkR3 t 0 0) := by
    rw [show (fun t : ℝ => BraidClosure.mkR3 t 0 0) =
      (fun t : ℝ => t • BraidClosure.mkR3 1 0 0) from funext hmk_smul]
    exact continuous_id.smul continuous_const
  have hCont_coord3 : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_tproj : Continuous torus3Proj :=
    (continuous_quot_mk.comp (hCont_coord3 0)).prodMk
      ((continuous_quot_mk.comp (hCont_coord3 1)).prodMk
        (continuous_quot_mk.comp (hCont_coord3 2)))
  have hCont_γ : Continuous γ_raw := hCont_Φ11inv.comp (hCont_tproj.comp hCont_mk)
  have hγ_mem : ∀ t : ℝ, γ_raw t ∈ W₁₁.carrier :=
    fun t => hMaps_Φ11inv (Set.mem_univ _)
  have hγ_per : γ_raw 1 = γ_raw 0 := by
    dsimp only [γ_raw]
    congr 1
    unfold torus3Proj
    have h10 : (BraidClosure.mkR3 1 0 0) 0 = 1 := rfl
    have h11 : (BraidClosure.mkR3 1 0 0) 1 = 0 := rfl
    have h12 : (BraidClosure.mkR3 1 0 0) 2 = 0 := rfl
    have h00 : (BraidClosure.mkR3 0 0 0) 0 = 0 := rfl
    have h01 : (BraidClosure.mkR3 0 0 0) 1 = 0 := rfl
    have h02 : (BraidClosure.mkR3 0 0 0) 2 = 0 := rfl
    rw [h10, h11, h12, h00, h01, h02]
    change (q₁ 1, q₁ 0, q₁ 0) = (q₁ 0, q₁ 0, q₁ 0)
    rw [hq1_one, hq1_zero]
  let g_st : ↑unitInterval × ↑unitInterval → ℝ × (Fin W₁₁.n → ℝ) :=
    fun p => ((p.1 : ℝ), γ_raw (p.2 : ℝ))
  have hCont_gst : Continuous g_st :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (hCont_γ.comp (continuous_subtype_val.comp continuous_snd))
  have hMaps_gst : ∀ p : ↑unitInterval × ↑unitInterval,
      g_st p ∈ Set.Icc (0 : ℝ) 1 ×ˢ W₁₁.carrier :=
    fun p => ⟨p.1.2, hγ_mem (p.2 : ℝ)⟩
  let F_hom : C(↑unitInterval × ↑unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun p => (H₀ (g_st p)).1,
     continuous_fst.comp (hCont_H0.comp_continuous hCont_gst hMaps_gst)⟩
  let f₀_lift : C(↑unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hF0_eq : ∀ a : ↑unitInterval, F_hom (0, a) = q₁ (f₀_lift a) := by
    intro a
    change (H₀ (0, γ_raw (a : ℝ))).1 = q₁ (a : ℝ)
    rw [(hH0_ends (γ_raw (a : ℝ)) (hγ_mem (a : ℝ))).1]
    dsimp only [γ_raw]
    rw [hRight_Φ11]
    rfl
  let H_lift := hc₁.liftHomotopy F_hom f₀_lift hF0_eq
  have hH_zero : ∀ a : ↑unitInterval, H_lift (0, a) = (a : ℝ) :=
    hc₁.liftHomotopy_zero F_hom f₀_lift hF0_eq
  have hH_lifts : ∀ p : ↑unitInterval × ↑unitInterval, q₁ (H_lift p) = F_hom p :=
    fun p => congrFun (hc₁.liftHomotopy_lifts F_hom f₀_lift hF0_eq) p
  let δ_fn : ↑unitInterval → ℝ := fun s => H_lift (s, 1) - H_lift (s, 0)
  let c_one : ↑unitInterval → ℝ := fun _ => 1
  have hCont_δ : Continuous δ_fn :=
    (H_lift.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (H_lift.continuous.comp (continuous_id.prodMk continuous_const))
  have hComp_δ : q₁ ∘ δ_fn = q₁ ∘ c_one := by
    funext s
    dsimp only [Function.comp_apply, δ_fn, c_one]
    rw [hq1_sub, hH_lifts (s, 1), hH_lifts (s, 0), hq1_one]
    change (H₀ ((s : ℝ), γ_raw 1)).1 - (H₀ ((s : ℝ), γ_raw 0)).1 = 0
    rw [hγ_per, sub_self]
  have hδ_at_0 : δ_fn 0 = c_one 0 := by
    dsimp only [δ_fn, c_one]
    rw [hH_zero 1, hH_zero 0]
    norm_num
  have hδ_eq_one : δ_fn = c_one :=
    hc₁.eq_of_comp_eq hCont_δ continuous_const hComp_δ 0 hδ_at_0
  have hH_wind1 : H_lift (1, 1) = H_lift (1, 0) + 1 := by
    have h1 := congrFun hδ_eq_one 1
    dsimp only [δ_fn, c_one] at h1
    linarith
  let clamp01 : ℝ → ↑unitInterval :=
    fun t => ⟨max 0 (min 1 t), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩
  have hCont_clamp : Continuous clamp01 :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let G : ℝ → ℝ := fun t => H_lift (1, clamp01 t)
  have hCont_G : Continuous G :=
    H_lift.continuous.comp (continuous_const.prodMk hCont_clamp)
  have hG_lift : ∀ t ∈ Set.Icc (0 : ℝ) 1, q₁ (G t) = (φ₀ (γ_raw t)).1 := by
    intro t ht
    have hcl : clamp01 t = ⟨t, ht⟩ := by
      ext
      dsimp only [clamp01]
      rw [min_eq_right ht.2, max_eq_right ht.1]
    dsimp only [G]
    rw [hcl, hH_lifts (1, ⟨t, ht⟩)]
    change (H₀ (1, γ_raw t)).1 = (φ₀ (γ_raw t)).1
    rw [(hH0_ends (γ_raw t) (hγ_mem t)).2]
  have hG_wind : G 1 = G 0 + 1 := by
    have hc1_eq : clamp01 1 = 1 := by ext; simp [clamp01]
    have hc0_eq : clamp01 0 = 0 := by ext; simp [clamp01]
    dsimp only [G]
    rw [hc1_eq, hc0_eq]
    exact hH_wind1

  
  
  
  have hVert_mem : ∀ {m : ℕ} {s : Finset (Fin m)} {u : Fin m},
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier m s := by
    intro m s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hiu : i = u
      · subst hiu; simp
      · simp [hiu]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hbu; exact Pi.single_eq_of_ne hbu 1
      · intro hu_univ; exact absurd (Finset.mem_univ u) hu_univ
    · intro i hi
      have hne : i ≠ u := fun hEq => hi (hEq ▸ hu)
      exact Pi.single_eq_of_ne hne 1
  have hComp_simp : ∀ s : Finset (Fin K₀.n), IsCompact (zhSimplexCarrier K₀.n s) := by
    intro s
    let B_box : Set (Fin K₀.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact B_box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hSub_box : zhSimplexCarrier K₀.n s ⊆ B_box := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin K₀.n, w j :=
            Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hClosed_s : IsClosed (zhSimplexCarrier K₀.n s) := by
      have hEq : zhSimplexCarrier K₀.n s =
          (⋂ i : Fin K₀.n, {w : Fin K₀.n → ℝ | 0 ≤ w i}) ∩
          ({w : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, w i = 1} ∩
           ⋂ i : Fin K₀.n, if i ∈ s then Set.univ else {w : Fin K₀.n → ℝ | w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i => ?_⟩,
                fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => ?_⟩⟩
        · split_ifs with his
          · trivial
          · exact h3 i his
        · have h3i := h3 i
          simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at h3i
          exact h3i
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
          (isClosed_iInter fun i => ?_))
      split_ifs
      · exact isClosed_univ
      · exact isClosed_eq (continuous_apply i) continuous_const
    exact IsCompact.of_isClosed_subset hComp_box hClosed_s hSub_box
  have hCont_ι : Continuous ι_K₀ := ι_K₀.continuous_of_finiteDimensional
  have hPairSep : ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets,
      Disjoint (zhTetFinset t₁) (zhTetFinset t₂) →
      ∃ d : ℝ, 0 < d ∧
        ∀ w₁ ∈ zhSimplexCarrier K₀.n (zhTetFinset t₁),
        ∀ w₂ ∈ zhSimplexCarrier K₀.n (zhTetFinset t₂),
          d ≤ ‖ι_K₀ w₁ - ι_K₀ w₂‖ := by
    intro t₁ ht₁ t₂ ht₂ hDisj
    let P := zhSimplexCarrier K₀.n (zhTetFinset t₁) ×ˢ zhSimplexCarrier K₀.n (zhTetFinset t₂)
    have hComp_P : IsCompact P := (hComp_simp _).prod (hComp_simp _)
    have hNe_P : P.Nonempty :=
      ⟨(Pi.single t₁.1 1, Pi.single t₂.1 1),
       hVert_mem (by simp [zhTetFinset]),
       hVert_mem (by simp [zhTetFinset])⟩
    let g_dist : (Fin K₀.n → ℝ) × (Fin K₀.n → ℝ) → ℝ := fun p => ‖ι_K₀ p.1 - ι_K₀ p.2‖
    have hCont_g : Continuous g_dist :=
      ((hCont_ι.comp continuous_fst).sub (hCont_ι.comp continuous_snd)).norm
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hComp_P.exists_isMinOn hNe_P hCont_g.continuousOn
    have hp₀_le : ∀ p ∈ P, g_dist p₀ ≤ g_dist p := isMinOn_iff.mp hp₀_min
    have hne_img : ι_K₀ p₀.1 ≠ ι_K₀ p₀.2 := by
      intro hEq
      have hwEq : p₀.1 = p₀.2 :=
        hShell.2.2.1 ⟨t₁, ht₁, hp₀_mem.1⟩ ⟨t₂, ht₂, hp₀_mem.2⟩ hEq
      have hsum_ne : ∑ i : Fin K₀.n, p₀.1 i ≠ 0 := by
        rw [hp₀_mem.1.2.1]; norm_num
      obtain ⟨v, _, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hv1 : v ∈ zhTetFinset t₁ := by
        by_contra hnv1
        exact hv_ne (hp₀_mem.1.2.2 v hnv1)
      have hv2 : v ∈ zhTetFinset t₂ := by
        by_contra hnv2
        have hz2 := hp₀_mem.2.2.2 v hnv2
        rw [← hwEq] at hz2
        exact hv_ne hz2
      exact Finset.disjoint_left.mp hDisj hv1 hv2
    refine ⟨g_dist p₀, norm_sub_pos_iff.mpr hne_img, ?_⟩
    intro w₁ hw₁ w₂ hw₂
    exact hp₀_le (w₁, w₂) ⟨hw₁, hw₂⟩
  have hListSep : ∀ L : List ((Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) ×
      (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)),
      ∃ η : ℝ, 0 < η ∧
        ∀ p ∈ L, p.1 ∈ K₀.tets → p.2 ∈ K₀.tets →
          Disjoint (zhTetFinset p.1) (zhTetFinset p.2) →
          ∀ w₁ ∈ zhSimplexCarrier K₀.n (zhTetFinset p.1),
          ∀ w₂ ∈ zhSimplexCarrier K₀.n (zhTetFinset p.2),
            η ≤ ‖ι_K₀ w₁ - ι_K₀ w₂‖ := by
    intro L
    induction L with
    | nil =>
        exact ⟨1, zero_lt_one, fun p hp => False.elim (List.not_mem_nil hp)⟩
    | cons p₀ rest ih =>
        obtain ⟨η', hη'_pos, hη'⟩ := ih
        by_cases hCond : p₀.1 ∈ K₀.tets ∧ p₀.2 ∈ K₀.tets ∧
            Disjoint (zhTetFinset p₀.1) (zhTetFinset p₀.2)
        · obtain ⟨d, hd_pos, hd⟩ := hPairSep p₀.1 hCond.1 p₀.2 hCond.2.1 hCond.2.2
          refine ⟨min d η', lt_min hd_pos hη'_pos, ?_⟩
          intro p hp hp1 hp2 hDisj w₁ hw₁ w₂ hw₂
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact le_trans (min_le_left _ _) (hd w₁ hw₁ w₂ hw₂)
          · exact le_trans (min_le_right _ _) (hη' p hmem hp1 hp2 hDisj w₁ hw₁ w₂ hw₂)
        · refine ⟨η', hη'_pos, ?_⟩
          intro p hp hp1 hp2 hDisj w₁ hw₁ w₂ hw₂
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact absurd ⟨hp1, hp2, hDisj⟩ hCond
          · exact hη' p hmem hp1 hp2 hDisj w₁ hw₁ w₂ hw₂
  obtain ⟨η_disj, hη_pos, hAllSep⟩ :=
    hListSep (K₀.tets.flatMap (fun t₁ => K₀.tets.map (fun t₂ => (t₁, t₂))))
  have hSep : ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets,
      ∀ w₁ ∈ zhSimplexCarrier K₀.n (zhTetFinset t₁),
      ∀ w₂ ∈ zhSimplexCarrier K₀.n (zhTetFinset t₂),
        ‖ι_K₀ w₁ - ι_K₀ w₂‖ < η_disj →
        (zhTetFinset t₁ ∩ zhTetFinset t₂).Nonempty := by
    intro t₁ ht₁ t₂ ht₂ w₁ hw₁ w₂ hw₂ hlt
    have hNotDisj : ¬ Disjoint (zhTetFinset t₁) (zhTetFinset t₂) := by
      intro hDisj
      have hmem : (t₁, t₂) ∈ K₀.tets.flatMap (fun a => K₀.tets.map (fun b => (a, b))) :=
        List.mem_flatMap.mpr ⟨t₁, ht₁, List.mem_map_of_mem ht₂⟩
      have hle := hAllSep (t₁, t₂) hmem ht₁ ht₂ hDisj w₁ hw₁ w₂ hw₂
      linarith
    obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.mp hNotDisj
    exact ⟨a, Finset.mem_inter.mpr ⟨ha1, ha2⟩⟩

  
  
  
  let θ₀ : Fin K₀.n → AddCircle (1 : ℝ) :=
    fun u => (φ₀ (ι_K₀ (Pi.single u 1))).1
  let OpenChain : List (Fin K₀.n × ℝ) → Fin K₀.n → ℝ → Fin K₀.n → ℝ → Prop :=
    fun S v_s A_s v_e A_e =>
      S ≠ [] ∧
      S.head? = some (v_s, A_s) ∧
      (∀ p ∈ S, q₁ p.2 = θ₀ p.1) ∧
      (∀ (i : ℕ) (h : i + 1 < (S ++ [(v_e, A_e)]).length),
        (∃ t ∈ K₀.tets,
          ({((S ++ [(v_e, A_e)])[i]'(Nat.lt_of_succ_lt h)).1,
            ((S ++ [(v_e, A_e)])[i + 1]'h).1} : Finset (Fin K₀.n)) ⊆
            zhTetFinset t) ∧
        |((S ++ [(v_e, A_e)])[i + 1]'h).2 - ((S ++ [(v_e, A_e)])[i]'(Nat.lt_of_succ_lt h)).2| < 1 / 8)
  have hSingle : ∀ t ∈ K₀.tets, ∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
      ∀ A B : ℝ, q₁ A = θ₀ u → |B - A| < 1 / 8 →
      OpenChain [(u, A)] u A v B := by
    intro t ht u hu v hv A B hqA hBA
    refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_⟩
    · intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact hqA
    · intro i hi
      have hi0 : i = 0 := by
        simp only [List.singleton_append, List.length_cons, List.length_nil] at hi
        omega
      subst hi0
      refine ⟨⟨t, ht, ?_⟩, hBA⟩
      change ({u, v} : Finset (Fin K₀.n)) ⊆ zhTetFinset t
      exact Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
  have hAppend : ∀ {S₁ S₂ : List (Fin K₀.n × ℝ)} {v₁ v₂ v₃ : Fin K₀.n} {A₁ A₂ A₃ : ℝ},
      OpenChain S₁ v₁ A₁ v₂ A₂ →
      OpenChain S₂ v₂ A₂ v₃ A₃ →
      OpenChain (S₁ ++ S₂) v₁ A₁ v₃ A₃ := by
    intro S₁ S₂ v₁ v₂ v₃ A₁ A₂ A₃ h1 h2
    rcases h1 with ⟨hne1, hhead1, hproj1, hstep1⟩
    rcases h2 with ⟨hne2, hhead2, hproj2, hstep2⟩
    have hlen1 : 0 < S₁.length := List.length_pos_iff.mpr hne1
    have hlen2 : 0 < S₂.length := List.length_pos_iff.mpr hne2
    have hS2_0 : S₂[0]'hlen2 = (v₂, A₂) := by
      rcases List.exists_cons_of_ne_nil hne2 with ⟨x, xs, hEq2⟩
      subst hEq2
      simp only [List.head?_cons, Option.some.injEq] at hhead2
      exact hhead2
    refine ⟨List.append_ne_nil_of_left_ne_nil hne1 S₂, ?_, ?_, ?_⟩
    · rcases List.exists_cons_of_ne_nil hne1 with ⟨x, xs, hEq1⟩
      subst hEq1
      exact hhead1
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hproj1 p hp1
      · exact hproj2 p hp2
    · intro i hi
      let ext₁ := S₁ ++ [(v₂, A₂)]
      let ext₂ := S₂ ++ [(v₃, A₃)]
      have hlen_ext : ((S₁ ++ S₂) ++ [(v₃, A₃)]).length = S₁.length + S₂.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hget_assoc : ∀ (k : ℕ) (hk : k < ((S₁ ++ S₂) ++ [(v₃, A₃)]).length),
          ((S₁ ++ S₂) ++ [(v₃, A₃)])[k]'hk =
            (S₁ ++ ext₂)[k]'(by simp only [ext₂, List.length_append, List.length_singleton] at hk ⊢; omega) := by
        intro k hk
        congr 1
        exact List.append_assoc S₁ S₂ [(v₃, A₃)]
      by_cases hlt1 : i + 1 < S₁.length
      · have hi_s1 : i < S₁.length := Nat.lt_of_succ_lt hlt1
        have hi_e1 : i + 1 < ext₁.length := by simp [ext₁]; omega
        have heq_i : ((S₁ ++ S₂) ++ [(v₃, A₃)])[i]'(Nat.lt_of_succ_lt hi) =
            ext₁[i]'(Nat.lt_of_succ_lt hi_e1) := by
          rw [hget_assoc, List.getElem_append_left hi_s1]
          exact (List.getElem_append_left hi_s1).symm
        have heq_i1 : ((S₁ ++ S₂) ++ [(v₃, A₃)])[i + 1]'hi = ext₁[i + 1]'hi_e1 := by
          rw [hget_assoc, List.getElem_append_left hlt1]
          exact (List.getElem_append_left hlt1).symm
        rw [heq_i, heq_i1]
        exact hstep1 i hi_e1
      · by_cases heq1 : i + 1 = S₁.length
        · have hi_s1 : i < S₁.length := by omega
          have hi_e1 : i + 1 < ext₁.length := by simp [ext₁]; omega
          have heq_i : ((S₁ ++ S₂) ++ [(v₃, A₃)])[i]'(Nat.lt_of_succ_lt hi) =
              ext₁[i]'(Nat.lt_of_succ_lt hi_e1) := by
            rw [hget_assoc, List.getElem_append_left hi_s1]
            exact (List.getElem_append_left hi_s1).symm
          have heq_i1 : ((S₁ ++ S₂) ++ [(v₃, A₃)])[i + 1]'hi = ext₁[i + 1]'hi_e1 := by
            rw [hget_assoc, List.getElem_append_right (le_of_eq heq1.symm)]
            have hsub0 : i + 1 - S₁.length = 0 := by omega
            have h0_ext2 : 0 < ext₂.length := by simp [ext₂]
            have hlhs : ext₂[i + 1 - S₁.length]'(by simp [ext₂]; omega) = (v₂, A₂) := by
              simp only [hsub0]
              rw [show ext₂[0]'h0_ext2 = S₂[0]'hlen2 from List.getElem_append_left hlen2]
              exact hS2_0
            have hrhs : ext₁[i + 1]'hi_e1 = (v₂, A₂) := by
              dsimp only [ext₁]
              rw [List.getElem_append_right (le_of_eq heq1.symm)]
              simp [hsub0]
            rw [hlhs, hrhs]
          rw [heq_i, heq_i1]
          exact hstep1 i hi_e1
        · have hge1 : S₁.length ≤ i := by omega
          let j : ℕ := i - S₁.length
          have hj_e2 : j + 1 < ext₂.length := by
            simp only [ext₂, List.length_append, List.length_singleton]
            omega
          have heq_i : ((S₁ ++ S₂) ++ [(v₃, A₃)])[i]'(Nat.lt_of_succ_lt hi) =
              ext₂[j]'(Nat.lt_of_succ_lt hj_e2) := by
            rw [hget_assoc, List.getElem_append_right hge1]
          have heq_i1 : ((S₁ ++ S₂) ++ [(v₃, A₃)])[i + 1]'hi = ext₂[j + 1]'hj_e2 := by
            rw [hget_assoc, List.getElem_append_right (by omega : S₁.length ≤ i + 1)]
            congr 1
            omega
          rw [heq_i, heq_i1]
          exact hstep2 j hj_e2

  
  
  
  let minT0 : (Fin W₁₁.n → ℝ) → ℝ :=
    fun w => min (min (w t₀.1) (w t₀.2.1)) (min (w t₀.2.2.1) (w t₀.2.2.2))
  have hLip_minT0 : ∀ w₁ w₂ : Fin W₁₁.n → ℝ, |minT0 w₁ - minT0 w₂| ≤ ‖w₁ - w₂‖ := by
    have hHalf : ∀ a b : Fin W₁₁.n → ℝ, minT0 b - minT0 a ≤ ‖a - b‖ := by
      intro a b
      have hcoord : ∀ q : Fin W₁₁.n, b q - ‖a - b‖ ≤ a q := by
        intro q
        have hle : ‖(a - b) q‖ ≤ ‖a - b‖ := norm_le_pi_norm (a - b) q
        rw [Pi.sub_apply, Real.norm_eq_abs] at hle
        linarith [(abs_le.mp hle).1]
      have hm1 : minT0 b ≤ b t₀.1 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hm2 : minT0 b ≤ b t₀.2.1 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hm3 : minT0 b ≤ b t₀.2.2.1 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hm4 : minT0 b ≤ b t₀.2.2.2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hbound : minT0 b - ‖a - b‖ ≤ minT0 a :=
        le_min
          (le_min (by linarith [hcoord t₀.1]) (by linarith [hcoord t₀.2.1]))
          (le_min (by linarith [hcoord t₀.2.2.1]) (by linarith [hcoord t₀.2.2.2]))
      linarith
    intro w₁ w₂
    rw [abs_sub_le_iff]
    refine ⟨?_, hHalf w₁ w₂⟩
    have hsym := hHalf w₂ w₁
    rwa [norm_sub_rev] at hsym
  have hCard_t0 : (zhTetFinset t₀).card = 4 := hMan_W11.2.2.1 t₀ ht0
  have hCard3_le : ∀ x y z : Fin W₁₁.n, ({x, y, z} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro x y z
    calc ({x, y, z} : Finset (Fin W₁₁.n)).card
        ≤ ({y, z} : Finset (Fin W₁₁.n)).card + 1 := Finset.card_insert_le x {y, z}
      _ ≤ ({z} : Finset (Fin W₁₁.n)).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le y {z}
      _ = 3 := by simp
  have hNoSub3 : ∀ x y z : Fin W₁₁.n, ¬ (zhTetFinset t₀ ⊆ ({x, y, z} : Finset (Fin W₁₁.n))) := by
    intro x y z hsub
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le x y z)
    omega
  have ht0_12 : t₀.1 ≠ t₀.2.1 := fun h => hNoSub3 t₀.2.1 t₀.2.2.1 t₀.2.2.2 (by
    intro q hq; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl <;> simp [h])
  have ht0_13 : t₀.1 ≠ t₀.2.2.1 := fun h => hNoSub3 t₀.2.1 t₀.2.2.1 t₀.2.2.2 (by
    intro q hq; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl <;> simp [h])
  have ht0_14 : t₀.1 ≠ t₀.2.2.2 := fun h => hNoSub3 t₀.2.1 t₀.2.2.1 t₀.2.2.2 (by
    intro q hq; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl <;> simp [h])
  have ht0_23 : t₀.2.1 ≠ t₀.2.2.1 := fun h => hNoSub3 t₀.1 t₀.2.2.1 t₀.2.2.2 (by
    intro q hq; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl <;> simp [h])
  have ht0_24 : t₀.2.1 ≠ t₀.2.2.2 := fun h => hNoSub3 t₀.1 t₀.2.2.1 t₀.2.2.2 (by
    intro q hq; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl <;> simp [h])
  have ht0_34 : t₀.2.2.1 ≠ t₀.2.2.2 := fun h => hNoSub3 t₀.1 t₀.2.1 t₀.2.2.2 (by
    intro q hq; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl <;> simp [h])
  have hBary_eval : ∀ lam : Fin 4 → ℝ,
      zhTetBaryComb W₁₁.n t₀ lam t₀.1 = lam 0 ∧
      zhTetBaryComb W₁₁.n t₀ lam t₀.2.1 = lam 1 ∧
      zhTetBaryComb W₁₁.n t₀ lam t₀.2.2.1 = lam 2 ∧
      zhTetBaryComb W₁₁.n t₀ lam t₀.2.2.2 = lam 3 ∧
      (∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → zhTetBaryComb W₁₁.n t₀ lam i = 0) := by
    intro lam
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [zhTetBaryComb, Pi.single_eq_same, Pi.single_eq_of_ne ht0_12,
        Pi.single_eq_of_ne ht0_13, Pi.single_eq_of_ne ht0_14]
    · simp [zhTetBaryComb, Pi.single_eq_same, Pi.single_eq_of_ne ht0_12.symm,
        Pi.single_eq_of_ne ht0_23, Pi.single_eq_of_ne ht0_24]
    · simp [zhTetBaryComb, Pi.single_eq_same, Pi.single_eq_of_ne ht0_13.symm,
        Pi.single_eq_of_ne ht0_23.symm, Pi.single_eq_of_ne ht0_34]
    · simp [zhTetBaryComb, Pi.single_eq_same, Pi.single_eq_of_ne ht0_14.symm,
        Pi.single_eq_of_ne ht0_24.symm, Pi.single_eq_of_ne ht0_34.symm]
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hi1, hi2, hi3, hi4⟩
      simp [zhTetBaryComb, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2,
        Pi.single_eq_of_ne hi3, Pi.single_eq_of_ne hi4]
  have hSum_single_W : ∀ v : Fin W₁₁.n,
      ∑ i : Fin W₁₁.n, (Pi.single v (1 : ℝ) : Fin W₁₁.n → ℝ) i = 1 := by
    intro v
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hbv; exact Pi.single_eq_of_ne hbv 1
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hEmbed_mem_W11 : ∀ u : R3, (∀ j : Fin 4, 0 ≤ stpLam u j) →
      zhStdTetEmbed W₁₁.n t₀ u ∈ W₁₁.carrier := by
    intro u hnonneg
    refine ⟨t₀, ht0, ?_, ?_, ?_⟩
    · change ∀ i : Fin W₁₁.n, 0 ≤ zhTetBaryComb W₁₁.n t₀ (stpLam u) i
      intro i
      by_cases hi : i ∈ zhTetFinset t₀
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [(hBary_eval (stpLam u)).1]; exact hnonneg 0
        · rw [(hBary_eval (stpLam u)).2.1]; exact hnonneg 1
        · rw [(hBary_eval (stpLam u)).2.2.1]; exact hnonneg 2
        · rw [(hBary_eval (stpLam u)).2.2.2.1]; exact hnonneg 3
      · rw [(hBary_eval (stpLam u)).2.2.2.2 i hi]
    · change ∑ i : Fin W₁₁.n, zhTetBaryComb W₁₁.n t₀ (stpLam u) i = 1
      simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hSum_single_W, mul_one]
      change (1 - u 0 - u 1 - u 2) + u 0 + u 1 + u 2 = 1
      ring
    · intro i hi
      exact (hBary_eval (stpLam u)).2.2.2.2 i hi
  have hCollapse_t0 : ∀ w ∈ W₁₁.carrier, 0 < minT0 w →
      let u := BraidClosure.mkR3 (w t₀.2.1) (w t₀.2.2.1) (w t₀.2.2.2)
      w = zhStdTetEmbed W₁₁.n t₀ u ∧
      stpLam u 0 = w t₀.1 ∧ stpLam u 1 = w t₀.2.1 ∧
      stpLam u 2 = w t₀.2.2.1 ∧ stpLam u 3 = w t₀.2.2.2 := by
    intro w ⟨t', ht', hw⟩ hpos
    let u := BraidClosure.mkR3 (w t₀.2.1) (w t₀.2.2.1) (w t₀.2.2.2)
    have hsub_t0 : zhTetFinset t₀ ⊆ zhTetFinset t' := by
      intro q hq
      have hq_pos : 0 < w q := by
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        have hm1 : minT0 w ≤ w t₀.1 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hm2 : minT0 w ≤ w t₀.2.1 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hm3 : minT0 w ≤ w t₀.2.2.1 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hm4 : minT0 w ≤ w t₀.2.2.2 := le_trans (min_le_right _ _) (min_le_right _ _)
        rcases hq with rfl | rfl | rfl | rfl <;> linarith
      by_contra hnq
      have hzero := hw.2.2 q hnq
      linarith
    have hEq_finset : zhTetFinset t₀ = zhTetFinset t' :=
      Finset.eq_of_subset_of_card_le hsub_t0
        (by rw [hMan_W11.2.2.1 t' ht', hCard_t0])
    have hsum4 : w t₀.1 + w t₀.2.1 + w t₀.2.2.1 + w t₀.2.2.2 = 1 := by
      have hsum_univ : ∑ i : Fin W₁₁.n, w i = ∑ i ∈ zhTetFinset t₀, w i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        exact hw.2.2 i (hEq_finset ▸ hi)
      rw [hw.2.1] at hsum_univ
      dsimp only [zhTetFinset] at hsum_univ
      rw [Finset.sum_insert (by simp [ht0_12, ht0_13, ht0_14]),
          Finset.sum_insert (by simp [ht0_23, ht0_24]),
          Finset.sum_insert (by simp [ht0_34]),
          Finset.sum_singleton] at hsum_univ
      linarith
    have hu0 : u 0 = w t₀.2.1 := rfl
    have hu1 : u 1 = w t₀.2.2.1 := rfl
    have hu2 : u 2 = w t₀.2.2.2 := rfl
    have hlam0 : stpLam u 0 = w t₀.1 := by
      change 1 - u 0 - u 1 - u 2 = w t₀.1
      rw [hu0, hu1, hu2]
      linarith
    refine ⟨?_, hlam0, hu0, hu1, hu2⟩
    ext i
    change w i = zhTetBaryComb W₁₁.n t₀ (stpLam u) i
    by_cases hi : i ∈ zhTetFinset t₀
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · rw [(hBary_eval (stpLam u)).1, hlam0]
      · rw [(hBary_eval (stpLam u)).2.1]; exact hu0.symm
      · rw [(hBary_eval (stpLam u)).2.2.1]; exact hu1.symm
      · rw [(hBary_eval (stpLam u)).2.2.2.1]; exact hu2.symm
    · rw [(hBary_eval (stpLam u)).2.2.2.2 i hi]
      exact hw.2.2 i (hEq_finset ▸ hi)
  have hHom_of_lam : ∀ (u : R3) (α : ℝ), 0 < α →
      (∀ j : Fin 4, (1 - α) / 4 ≤ stpLam u j) → u ∈ wtClosedHomTet α := by
    intro u α hα hlam
    let c : ℝ := (1 - α) / 4
    let v : R3 := BraidClosure.mkR3 ((u 0 - c) / α) ((u 1 - c) / α) ((u 2 - c) / α)
    have hv0_eq : v 0 = (u 0 - c) / α := rfl
    have hv1_eq : v 1 = (u 1 - c) / α := rfl
    have hv2_eq : v 2 = (u 2 - c) / α := rfl
    have hl0 : c ≤ 1 - u 0 - u 1 - u 2 := hlam 0
    have hl1 : c ≤ u 0 := hlam 1
    have hl2 : c ≤ u 1 := hlam 2
    have hl3 : c ≤ u 2 := hlam 3
    have hv_mem : v ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hv0_eq]; exact div_nonneg (by linarith) (le_of_lt hα)
      · rw [hv1_eq]; exact div_nonneg (by linarith) (le_of_lt hα)
      · rw [hv2_eq]; exact div_nonneg (by linarith) (le_of_lt hα)
      · have hsum_eq : (u 0 - c) / α + (u 1 - c) / α + (u 2 - c) / α =
            (u 0 + u 1 + u 2 - 3 * c) / α := by ring
        rw [hv0_eq, hv1_eq, hv2_eq, hsum_eq, div_le_one hα]
        dsimp only [c] at hl0 ⊢
        linarith
    refine ⟨v, hv_mem, ?_⟩
    have hne : α ≠ 0 := ne_of_gt hα
    ext i
    have hb_i : wtBary3 i = 1 / 4 := by
      fin_cases i <;> rfl
    have hv_i : v i = (u i - c) / α := by
      fin_cases i <;> rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_i, hv_i]
    dsimp only [c]
    field_simp [hne]
    ring
  have hIn_K0 : ∀ w ∈ W₁₁.carrier, minT0 w ≤ 3 / 16 → w ∈ ι_K₀ '' K₀.carrier := by
    intro w hw hle
    rw [hShell.2.2.2.1]
    refine ⟨hw, ?_⟩
    rintro ⟨u, ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩, rfl⟩
    let u₀ : R3 := (1 - 1 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • v
    have hu0_0 : u₀ 0 = 3 / 16 + v 0 / 4 := by
      change (1 - 1 / 4 : ℝ) * (1 / 4) + (1 / 4) * v 0 = 3 / 16 + v 0 / 4; ring
    have hu0_1 : u₀ 1 = 3 / 16 + v 1 / 4 := by
      change (1 - 1 / 4 : ℝ) * (1 / 4) + (1 / 4) * v 1 = 3 / 16 + v 1 / 4; ring
    have hu0_2 : u₀ 2 = 3 / 16 + v 2 / 4 := by
      change (1 - 1 / 4 : ℝ) * (1 / 4) + (1 / 4) * v 2 = 3 / 16 + v 2 / 4; ring
    have hz1 : 3 / 16 < zhStdTetEmbed W₁₁.n t₀ u₀ t₀.1 := by
      change 3 / 16 < zhTetBaryComb W₁₁.n t₀ (stpLam u₀) t₀.1
      rw [(hBary_eval (stpLam u₀)).1]
      change 3 / 16 < 1 - u₀ 0 - u₀ 1 - u₀ 2
      rw [hu0_0, hu0_1, hu0_2]; linarith
    have hz2 : 3 / 16 < zhStdTetEmbed W₁₁.n t₀ u₀ t₀.2.1 := by
      change 3 / 16 < zhTetBaryComb W₁₁.n t₀ (stpLam u₀) t₀.2.1
      rw [(hBary_eval (stpLam u₀)).2.1]
      change 3 / 16 < u₀ 0
      rw [hu0_0]; linarith
    have hz3 : 3 / 16 < zhStdTetEmbed W₁₁.n t₀ u₀ t₀.2.2.1 := by
      change 3 / 16 < zhTetBaryComb W₁₁.n t₀ (stpLam u₀) t₀.2.2.1
      rw [(hBary_eval (stpLam u₀)).2.2.1]
      change 3 / 16 < u₀ 1
      rw [hu0_1]; linarith
    have hz4 : 3 / 16 < zhStdTetEmbed W₁₁.n t₀ u₀ t₀.2.2.2 := by
      change 3 / 16 < zhTetBaryComb W₁₁.n t₀ (stpLam u₀) t₀.2.2.2
      rw [(hBary_eval (stpLam u₀)).2.2.2.1]
      change 3 / 16 < u₀ 2
      rw [hu0_2]; linarith
    have hgt : 3 / 16 < minT0 (zhStdTetEmbed W₁₁.n t₀ u₀) :=
      lt_min (lt_min hz1 hz2) (lt_min hz3 hz4)
    change minT0 (zhStdTetEmbed W₁₁.n t₀ u₀) ≤ 3 / 16 at hle
    linarith
  have hIn_716 : ∀ w ∈ W₁₁.carrier, 9 / 64 ≤ minT0 w →
      w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (7 / 16) := by
    intro w hw hge
    have hpos : 0 < minT0 w := by linarith
    obtain ⟨hEq, hl0, hl1, hl2, hl3⟩ := hCollapse_t0 w hw hpos
    let u := BraidClosure.mkR3 (w t₀.2.1) (w t₀.2.2.1) (w t₀.2.2.2)
    have hm1 : minT0 w ≤ w t₀.1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hm2 : minT0 w ≤ w t₀.2.1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hm3 : minT0 w ≤ w t₀.2.2.1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm4 : minT0 w ≤ w t₀.2.2.2 := le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨u, hHom_of_lam u (7 / 16) (by norm_num) ?_, hEq.symm⟩
    intro j
    fin_cases j
    · change (1 - 7 / 16 : ℝ) / 4 ≤ stpLam u 0; rw [hl0]; linarith
    · change (1 - 7 / 16 : ℝ) / 4 ≤ stpLam u 1; rw [hl1]; linarith
    · change (1 - 7 / 16 : ℝ) / 4 ≤ stpLam u 2; rw [hl2]; linarith
    · change (1 - 7 / 16 : ℝ) / 4 ≤ stpLam u 3; rw [hl3]; linarith
  have hZero_18 : ∀ w ∈ W₁₁.carrier, 1 / 8 ≤ minT0 w → (φ₀ w).1 = 0 := by
    intro w hw hge
    have hpos : 0 < minT0 w := by linarith
    obtain ⟨hEq, hl0, hl1, hl2, hl3⟩ := hCollapse_t0 w hw hpos
    let u := BraidClosure.mkR3 (w t₀.2.1) (w t₀.2.2.1) (w t₀.2.2.2)
    have hm1 : minT0 w ≤ w t₀.1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hm2 : minT0 w ≤ w t₀.2.1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hm3 : minT0 w ≤ w t₀.2.2.1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm4 : minT0 w ≤ w t₀.2.2.2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hu_mem : u ∈ wtClosedHomTet (1 / 2) := by
      refine hHom_of_lam u (1 / 2) (by norm_num) ?_
      intro j
      fin_cases j
      · change (1 - 1 / 2 : ℝ) / 4 ≤ stpLam u 0; rw [hl0]; linarith
      · change (1 - 1 / 2 : ℝ) / 4 ≤ stpLam u 1; rw [hl1]; linarith
      · change (1 - 1 / 2 : ℝ) / 4 ≤ stpLam u 2; rw [hl2]; linarith
      · change (1 - 1 / 2 : ℝ) / 4 ≤ stpLam u 3; rw [hl3]; linarith
    rw [hEq, hφ0_zero u hu_mem]
    rfl
  have hBuf_theta_zero : ∀ t ∈ K₀.tets,
      (∃ y ∈ ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t),
        y ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (7 / 16)) →
      ∀ v ∈ zhTetFinset t, θ₀ v = 0 := by
    intro t ht ⟨y, hy1, hy2⟩ v hv
    have hNotDisj : ¬ Disjoint (ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (7 / 16)) :=
      Set.not_disjoint_iff.mpr ⟨y, hy1, hy2⟩
    have hsub12 := hBuf7_16 t ht hNotDisj
    have hv_img : ι_K₀ (Pi.single v 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 2) :=
      hsub12 (Set.mem_image_of_mem ι_K₀ (hVert_mem hv))
    rcases hv_img with ⟨u', hu', hEq_u'⟩
    dsimp only [θ₀]
    rw [← hEq_u', hφ0_zero u' hu']
    rfl
  have hLam_aff : ∀ (s : ℝ) (ua ub : R3) (j : Fin 4),
      stpLam ((1 - s) • ua + s • ub) j = (1 - s) * stpLam ua j + s * stpLam ub j := by
    intro s ua ub j
    fin_cases j
    · change 1 - (((1 - s) • ua + s • ub) 0) - (((1 - s) • ua + s • ub) 1) -
        (((1 - s) • ua + s • ub) 2) =
        (1 - s) * (1 - ua 0 - ua 1 - ua 2) + s * (1 - ub 0 - ub 1 - ub 2)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · change ((1 - s) • ua + s • ub) 0 = (1 - s) * ua 0 + s * ub 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · change ((1 - s) • ua + s • ub) 1 = (1 - s) * ua 1 + s * ub 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · change ((1 - s) • ua + s • ub) 2 = (1 - s) * ua 2 + s * ub 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hEmbed_aff : ∀ (s : ℝ) (ua ub : R3),
      zhStdTetEmbed W₁₁.n t₀ ((1 - s) • ua + s • ub) =
        (1 - s) • zhStdTetEmbed W₁₁.n t₀ ua + s • zhStdTetEmbed W₁₁.n t₀ ub := by
    intro s ua ub
    ext i
    change zhTetBaryComb W₁₁.n t₀ (stpLam ((1 - s) • ua + s • ub)) i =
      (1 - s) * zhTetBaryComb W₁₁.n t₀ (stpLam ua) i +
      s * zhTetBaryComb W₁₁.n t₀ (stpLam ub) i
    simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hLam_aff s ua ub 0, hLam_aff s ua ub 1, hLam_aff s ua ub 2, hLam_aff s ua ub 3]
    ring
  let G_piece : Fin 4 → Set R3 :=
    fun j₀ => {u : R3 | (∀ j : Fin 4, 9 / 64 ≤ stpLam u j) ∧ stpLam u j₀ ≤ 3 / 16}
  have hGpiece_props : ∀ (j₀ : Fin 4) {u : R3}, u ∈ G_piece j₀ →
      zhStdTetEmbed W₁₁.n t₀ u ∈ W₁₁.carrier ∧
      zhStdTetEmbed W₁₁.n t₀ u ∈ ι_K₀ '' K₀.carrier ∧
      zhStdTetEmbed W₁₁.n t₀ u ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (7 / 16) := by
    intro j₀ u ⟨hlo, hhi⟩
    have hw_mem : zhStdTetEmbed W₁₁.n t₀ u ∈ W₁₁.carrier :=
      hEmbed_mem_W11 u (fun j => le_trans (by norm_num) (hlo j))
    have hmin_eq : minT0 (zhStdTetEmbed W₁₁.n t₀ u) =
        min (min (stpLam u 0) (stpLam u 1)) (min (stpLam u 2) (stpLam u 3)) := by
      dsimp only [minT0]
      change min (min (zhTetBaryComb W₁₁.n t₀ (stpLam u) t₀.1)
                      (zhTetBaryComb W₁₁.n t₀ (stpLam u) t₀.2.1))
                 (min (zhTetBaryComb W₁₁.n t₀ (stpLam u) t₀.2.2.1)
                      (zhTetBaryComb W₁₁.n t₀ (stpLam u) t₀.2.2.2)) = _
      rw [(hBary_eval (stpLam u)).1, (hBary_eval (stpLam u)).2.1,
          (hBary_eval (stpLam u)).2.2.1, (hBary_eval (stpLam u)).2.2.2.1]
    have hmin_lo : 9 / 64 ≤ minT0 (zhStdTetEmbed W₁₁.n t₀ u) := by
      rw [hmin_eq]
      exact le_min (le_min (hlo 0) (hlo 1)) (le_min (hlo 2) (hlo 3))
    have hmin_hi : minT0 (zhStdTetEmbed W₁₁.n t₀ u) ≤ 3 / 16 := by
      rw [hmin_eq]
      fin_cases j₀
      · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hhi
      · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) hhi
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) hhi
      · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) hhi
    exact ⟨hw_mem, hIn_K0 _ hw_mem hmin_hi, hIn_716 _ hw_mem hmin_lo⟩
  have hSegWalk : ∀ (j₀ : Fin 4) {u_a u_b : R3}
      (hua : u_a ∈ G_piece j₀) (hub : u_b ∈ G_piece j₀)
      (t_a : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (hta : t_a ∈ K₀.tets)
      (v_a : Fin K₀.n) (hva : v_a ∈ zhTetFinset t_a)
      (hya : zhStdTetEmbed W₁₁.n t₀ u_a ∈ ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t_a))
      (t_b : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (htb : t_b ∈ K₀.tets)
      (v_b : Fin K₀.n) (hvb : v_b ∈ zhTetFinset t_b)
      (hyb : zhStdTetEmbed W₁₁.n t₀ u_b ∈ ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t_b))
      (m : ℤ),
      ∃ P : List (Fin K₀.n × ℝ), OpenChain P v_a (m : ℝ) v_b (m : ℝ) := by
    intro j₀ u_a u_b hua hub t_a hta v_a hva hya t_b htb v_b hvb hyb m
    let y_a := zhStdTetEmbed W₁₁.n t₀ u_a
    let y_b := zhStdTetEmbed W₁₁.n t₀ u_b
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (‖y_b - y_a‖ / η_disj)
    let M : ℕ := max M₀ 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hStep_lt : (1 / (M : ℝ)) * ‖y_b - y_a‖ < η_disj := by
      have hltM : ‖y_b - y_a‖ / η_disj < (M : ℝ) :=
        lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_max_left _ _))
      have hmul : ‖y_b - y_a‖ < η_disj * (M : ℝ) := by
        linarith [(div_lt_iff₀ hη_pos).mp hltM]
      calc (1 / (M : ℝ)) * ‖y_b - y_a‖
          = ‖y_b - y_a‖ / (M : ℝ) := by ring
        _ < (η_disj * (M : ℝ)) / (M : ℝ) := div_lt_div_of_pos_right hmul hM_pos
        _ = η_disj := mul_div_cancel_right₀ η_disj hM_ne
    let u_pt : ℕ → R3 := fun r => (1 - (r : ℝ) / (M : ℝ)) • u_a + ((r : ℝ) / (M : ℝ)) • u_b
    let y_pt : ℕ → (Fin W₁₁.n → ℝ) := fun r => zhStdTetEmbed W₁₁.n t₀ (u_pt r)
    have hy_0 : y_pt 0 = y_a := by simp [y_pt, u_pt, y_a]
    have hy_M : y_pt M = y_b := by
      dsimp only [y_pt, u_pt, y_b]
      rw [div_self hM_ne, sub_self, zero_smul, one_smul, zero_add]
    have hu_in_G : ∀ r ≤ M, u_pt r ∈ G_piece j₀ := by
      intro r hr
      have hs0 : 0 ≤ (r : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg r) (le_of_lt hM_pos)
      have hs1 : (r : ℝ) / (M : ℝ) ≤ 1 :=
        (div_le_one hM_pos).mpr (Nat.cast_le.mpr hr)
      have h1s0 : 0 ≤ 1 - (r : ℝ) / (M : ℝ) := by linarith
      refine ⟨fun j => ?_, ?_⟩
      · rw [hLam_aff]
        have ha := hua.1 j
        have hb := hub.1 j
        calc (9 / 64 : ℝ)
            = (1 - (r : ℝ) / (M : ℝ)) * (9 / 64) + ((r : ℝ) / (M : ℝ)) * (9 / 64) := by ring
          _ ≤ (1 - (r : ℝ) / (M : ℝ)) * stpLam u_a j + ((r : ℝ) / (M : ℝ)) * stpLam u_b j :=
              add_le_add (mul_le_mul_of_nonneg_left ha h1s0) (mul_le_mul_of_nonneg_left hb hs0)
      · rw [hLam_aff]
        have ha := hua.2
        have hb := hub.2
        calc (1 - (r : ℝ) / (M : ℝ)) * stpLam u_a j₀ + ((r : ℝ) / (M : ℝ)) * stpLam u_b j₀
            ≤ (1 - (r : ℝ) / (M : ℝ)) * (3 / 16) + ((r : ℝ) / (M : ℝ)) * (3 / 16) :=
              add_le_add (mul_le_mul_of_nonneg_left ha h1s0) (mul_le_mul_of_nonneg_left hb hs0)
          _ = 3 / 16 := by ring
    have hy_ex_tet : ∀ r ≤ M,
        ∃ t ∈ K₀.tets, y_pt r ∈ ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t) := by
      intro r hr
      rcases (hGpiece_props j₀ (hu_in_G r hr)).2.1 with ⟨w, ⟨t, ht, hw⟩, hEq⟩
      exact ⟨t, ht, w, hw, hEq⟩
    let τ_seg : ℕ → Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n :=
      fun r =>
        if r = 0 then t_a
        else if r = M then t_b
        else if hr : r ≤ M then Classical.choose (hy_ex_tet r hr)
        else t_a
    have hτ_props : ∀ r ≤ M,
        τ_seg r ∈ K₀.tets ∧
        y_pt r ∈ ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset (τ_seg r)) ∧
        (∀ u ∈ zhTetFinset (τ_seg r), θ₀ u = 0) := by
      intro r hr
      have hcore : τ_seg r ∈ K₀.tets ∧
          y_pt r ∈ ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset (τ_seg r)) := by
        dsimp only [τ_seg]
        split_ifs with hr0 hrM
        · subst hr0; exact ⟨hta, hy_0.symm ▸ hya⟩
        · subst hrM; exact ⟨htb, hy_M.symm ▸ hyb⟩
        · exact Classical.choose_spec (hy_ex_tet r hr)
      refine ⟨hcore.1, hcore.2, ?_⟩
      exact hBuf_theta_zero (τ_seg r) hcore.1
        ⟨y_pt r, hcore.2, (hGpiece_props j₀ (hu_in_G r hr)).2.2⟩
    have hy_step_norm : ∀ r < M, ‖y_pt (r + 1) - y_pt r‖ < η_disj := by
      intro r _
      have hdiff : y_pt (r + 1) - y_pt r = (1 / (M : ℝ)) • (y_b - y_a) := by
        ext i
        dsimp only [y_pt, u_pt]
        rw [hEmbed_aff, hEmbed_aff]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        change ((1 - ((r : ℝ) + 1) / (M : ℝ)) * y_a i + (((r : ℝ) + 1) / (M : ℝ)) * y_b i) -
          ((1 - (r : ℝ) / (M : ℝ)) * y_a i + ((r : ℝ) / (M : ℝ)) * y_b i) =
          (1 / (M : ℝ)) * (y_b i - y_a i)
        ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (le_of_lt hM_pos))]
      exact hStep_lt
    have hz_ex : ∀ r < M, (zhTetFinset (τ_seg r) ∩ zhTetFinset (τ_seg (r + 1))).Nonempty := by
      intro r hr
      rcases (hτ_props r (le_of_lt hr)).2.1 with ⟨w₁, hw₁, heq₁⟩
      rcases (hτ_props (r + 1) (Nat.succ_le_of_lt hr)).2.1 with ⟨w₂, hw₂, heq₂⟩
      refine hSep (τ_seg r) (hτ_props r (le_of_lt hr)).1
        (τ_seg (r + 1)) (hτ_props (r + 1) (Nat.succ_le_of_lt hr)).1 w₁ hw₁ w₂ hw₂ ?_
      rw [heq₁, heq₂, norm_sub_rev]
      exact hy_step_norm r hr
    let z_mid : ℕ → Fin K₀.n :=
      fun r => if hr : r < M then (hz_ex r hr).choose else v_a
    have hz_mem : ∀ r (hr : r < M),
        z_mid r ∈ zhTetFinset (τ_seg r) ∧ z_mid r ∈ zhTetFinset (τ_seg (r + 1)) := by
      intro r hr
      have hspec : z_mid r ∈ zhTetFinset (τ_seg r) ∩ zhTetFinset (τ_seg (r + 1)) := by
        simp only [z_mid, hr, ↓reduceDIte]
        exact (hz_ex r hr).choose_spec
      exact Finset.mem_inter.mp hspec
    let x_v : ℕ → Fin K₀.n :=
      fun k => if k = 0 then v_a else if k ≤ M then z_mid (k - 1) else v_b
    have hx_0 : x_v 0 = v_a := rfl
    have hx_M1 : x_v (M + 1) = v_b := by
      dsimp only [x_v]
      have h2 : ¬ (M + 1 ≤ M) := by omega
      simp [h2]
    have hx_in_τ : ∀ k ≤ M,
        x_v k ∈ zhTetFinset (τ_seg k) ∧
        x_v (k + 1) ∈ zhTetFinset (τ_seg k) ∧
        θ₀ (x_v k) = 0 := by
      intro k hk
      have hxk : x_v k ∈ zhTetFinset (τ_seg k) := by
        by_cases hk0 : k = 0
        · subst hk0
          have hτ0 : τ_seg 0 = t_a := rfl
          rw [hx_0, hτ0]
          exact hva
        · simp only [x_v, hk0, hk, ↓reduceIte]
          have hkm1 : k - 1 < M := by omega
          have hkeq : k - 1 + 1 = k := by omega
          have hmem2 := (hz_mem (k - 1) hkm1).2
          rwa [hkeq] at hmem2
      have hxk1 : x_v (k + 1) ∈ zhTetFinset (τ_seg k) := by
        by_cases hlt : k < M
        · have hne0 : k + 1 ≠ 0 := by omega
          have hleM : k + 1 ≤ M := by omega
          simp only [x_v, hne0, hleM, ↓reduceIte, Nat.add_sub_cancel]
          exact (hz_mem k hlt).1
        · have hkM : k = M := by omega
          subst hkM
          rw [hx_M1]
          have hτM : τ_seg M = t_b := by
            dsimp only [τ_seg]
            have hMne0 : M ≠ 0 := by omega
            simp [hMne0]
          rw [hτM]
          exact hvb
      exact ⟨hxk, hxk1, (hτ_props k hk).2.2 (x_v k) hxk⟩
    have hInd_seg : ∀ k ≤ M,
        ∃ P : List (Fin K₀.n × ℝ), OpenChain P (x_v 0) (m : ℝ) (x_v (k + 1)) (m : ℝ) := by
      intro k
      induction k with
      | zero =>
          intro hk0
          obtain ⟨hx0_in, hx1_in, hθx0⟩ := hx_in_τ 0 hk0
          refine ⟨[(x_v 0, (m : ℝ))],
            hSingle (τ_seg 0) (hτ_props 0 hk0).1 (x_v 0) hx0_in (x_v 1) hx1_in
              (m : ℝ) (m : ℝ) ?_ ?_⟩
          · rw [hq1_int, hθx0]
          · simp
      | succ k' ih =>
          intro hk'
          obtain ⟨P₁, hP₁⟩ := ih (Nat.le_of_succ_le hk')
          obtain ⟨hx_in, hx1_in, hθx⟩ := hx_in_τ (k' + 1) hk'
          have hP₂ : OpenChain [(x_v (k' + 1), (m : ℝ))]
              (x_v (k' + 1)) (m : ℝ) (x_v (k' + 2)) (m : ℝ) := by
            refine hSingle (τ_seg (k' + 1)) (hτ_props (k' + 1) hk').1
              (x_v (k' + 1)) hx_in (x_v (k' + 2)) hx1_in (m : ℝ) (m : ℝ) ?_ ?_
            · rw [hq1_int, hθx]
            · simp
          exact ⟨P₁ ++ [(x_v (k' + 1), (m : ℝ))], hAppend hP₁ hP₂⟩
    obtain ⟨P, hP⟩ := hInd_seg M le_rfl
    rw [hx_0, hx_M1] at hP
    exact ⟨P, hP⟩

  
  let Q_0 : R3 := BraidClosure.mkR3 (9 / 64) (9 / 64) (9 / 64)
  let Q_3 : R3 := BraidClosure.mkR3 (9 / 64) (9 / 64) (37 / 64)
  have hQ0_lam : ∀ j : Fin 4, 9 / 64 ≤ stpLam Q_0 j := by
    intro j
    fin_cases j
    · change (9 / 64 : ℝ) ≤ 1 - Q_0 0 - Q_0 1 - Q_0 2
      change (9 / 64 : ℝ) ≤ 1 - 9 / 64 - 9 / 64 - 9 / 64; norm_num
    · change (9 / 64 : ℝ) ≤ 9 / 64; norm_num
    · change (9 / 64 : ℝ) ≤ 9 / 64; norm_num
    · change (9 / 64 : ℝ) ≤ 9 / 64; norm_num
  have hQ0_G1 : Q_0 ∈ G_piece 1 := ⟨hQ0_lam, show (9 / 64 : ℝ) ≤ 3 / 16 by norm_num⟩
  have hQ0_G2 : Q_0 ∈ G_piece 2 := ⟨hQ0_lam, show (9 / 64 : ℝ) ≤ 3 / 16 by norm_num⟩
  have hQ0_G3 : Q_0 ∈ G_piece 3 := ⟨hQ0_lam, show (9 / 64 : ℝ) ≤ 3 / 16 by norm_num⟩
  have hQ3_lam : ∀ j : Fin 4, 9 / 64 ≤ stpLam Q_3 j := by
    intro j
    fin_cases j
    · change (9 / 64 : ℝ) ≤ 1 - Q_3 0 - Q_3 1 - Q_3 2
      change (9 / 64 : ℝ) ≤ 1 - 9 / 64 - 9 / 64 - 37 / 64; norm_num
    · change (9 / 64 : ℝ) ≤ 9 / 64; norm_num
    · change (9 / 64 : ℝ) ≤ 9 / 64; norm_num
    · change (9 / 64 : ℝ) ≤ 37 / 64; norm_num
  have hQ3_G0 : Q_3 ∈ G_piece 0 :=
    ⟨hQ3_lam, show 1 - (9 / 64 : ℝ) - 9 / 64 - 37 / 64 ≤ 3 / 16 by norm_num⟩
  have hQ3_G1 : Q_3 ∈ G_piece 1 :=
    ⟨hQ3_lam, show (9 / 64 : ℝ) ≤ 3 / 16 by norm_num⟩
  obtain ⟨w_star, ⟨t_star, ht_star, hw_star⟩, hy_Q0_eq⟩ := (hGpiece_props 1 hQ0_G1).2.1
  let v_star : Fin K₀.n := t_star.1
  have hv_star_in : v_star ∈ zhTetFinset t_star := by simp [v_star, zhTetFinset]
  have hy_Q0_mem : zhStdTetEmbed W₁₁.n t₀ Q_0 ∈
      ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t_star) := ⟨w_star, hw_star, hy_Q0_eq⟩
  have hv_star_zero : θ₀ v_star = 0 :=
    hBuf_theta_zero t_star ht_star
      ⟨zhStdTetEmbed W₁₁.n t₀ Q_0, hy_Q0_mem, (hGpiece_props 1 hQ0_G1).2.2⟩
      v_star hv_star_in
  obtain ⟨w_Q3, ⟨t_Q3, ht_Q3, hw_Q3⟩, hy_Q3_eq⟩ := (hGpiece_props 1 hQ3_G1).2.1
  let v_Q3 : Fin K₀.n := t_Q3.1
  have hv_Q3_in : v_Q3 ∈ zhTetFinset t_Q3 := by simp [v_Q3, zhTetFinset]
  have hy_Q3_mem : zhStdTetEmbed W₁₁.n t₀ Q_3 ∈
      ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t_Q3) := ⟨w_Q3, hw_Q3, hy_Q3_eq⟩
  have hShellWalk : ∀ t_end ∈ K₀.tets, ∀ v_end ∈ zhTetFinset t_end,
      ∀ y_end ∈ ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t_end),
        y_end ∈ W₁₁.carrier →
        9 / 64 ≤ minT0 y_end →
        minT0 y_end ≤ 3 / 16 →
        ∀ m : ℤ,
          (∃ P_out : List (Fin K₀.n × ℝ), OpenChain P_out v_end (m : ℝ) v_star (m : ℝ)) ∧
          (∃ P_in : List (Fin K₀.n × ℝ), OpenChain P_in v_star (m : ℝ) v_end (m : ℝ)) := by
    intro t_end ht_end v_end hv_end y_end hy_end hy_W11 hlo_y hhi_y m
    obtain ⟨hy_eq, hl0, hl1, hl2, hl3⟩ :=
      hCollapse_t0 y_end hy_W11 (by linarith : 0 < minT0 y_end)
    let u_end := BraidClosure.mkR3 (y_end t₀.2.1) (y_end t₀.2.2.1) (y_end t₀.2.2.2)
    have hy_u_mem : zhStdTetEmbed W₁₁.n t₀ u_end ∈
        ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t_end) := hy_eq ▸ hy_end
    have hm1 : minT0 y_end ≤ y_end t₀.1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hm2 : minT0 y_end ≤ y_end t₀.2.1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hm3 : minT0 y_end ≤ y_end t₀.2.2.1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm4 : minT0 y_end ≤ y_end t₀.2.2.2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hu_all_lo : ∀ j : Fin 4, 9 / 64 ≤ stpLam u_end j := by
      intro j
      fin_cases j
      · change 9 / 64 ≤ stpLam u_end 0; rw [hl0]; linarith
      · change 9 / 64 ≤ stpLam u_end 1; rw [hl1]; linarith
      · change 9 / 64 ≤ stpLam u_end 2; rw [hl2]; linarith
      · change 9 / 64 ≤ stpLam u_end 3; rw [hl3]; linarith
    have hcase4 : stpLam u_end 0 ≤ 3 / 16 ∨ stpLam u_end 1 ≤ 3 / 16 ∨
        stpLam u_end 2 ≤ 3 / 16 ∨ stpLam u_end 3 ≤ 3 / 16 := by
      rw [hl0, hl1, hl2, hl3]
      dsimp only [minT0] at hhi_y
      rcases min_le_iff.mp hhi_y with hL | hR
      · rcases min_le_iff.mp hL with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
      · rcases min_le_iff.mp hR with h2 | h3
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3))
    rcases hcase4 with hc0 | hc1 | hc2 | hc3
    · have hu_G0 : u_end ∈ G_piece 0 := ⟨hu_all_lo, hc0⟩
      obtain ⟨P_o1, hPo1⟩ := hSegWalk 0 hu_G0 hQ3_G0 t_end ht_end v_end hv_end hy_u_mem
        t_Q3 ht_Q3 v_Q3 hv_Q3_in hy_Q3_mem m
      obtain ⟨P_o2, hPo2⟩ := hSegWalk 1 hQ3_G1 hQ0_G1 t_Q3 ht_Q3 v_Q3 hv_Q3_in hy_Q3_mem
        t_star ht_star v_star hv_star_in hy_Q0_mem m
      obtain ⟨P_i1, hPi1⟩ := hSegWalk 1 hQ0_G1 hQ3_G1 t_star ht_star v_star hv_star_in hy_Q0_mem
        t_Q3 ht_Q3 v_Q3 hv_Q3_in hy_Q3_mem m
      obtain ⟨P_i2, hPi2⟩ := hSegWalk 0 hQ3_G0 hu_G0 t_Q3 ht_Q3 v_Q3 hv_Q3_in hy_Q3_mem
        t_end ht_end v_end hv_end hy_u_mem m
      exact ⟨⟨P_o1 ++ P_o2, hAppend hPo1 hPo2⟩, ⟨P_i1 ++ P_i2, hAppend hPi1 hPi2⟩⟩
    · have hu_G1 : u_end ∈ G_piece 1 := ⟨hu_all_lo, hc1⟩
      exact ⟨hSegWalk 1 hu_G1 hQ0_G1 t_end ht_end v_end hv_end hy_u_mem
               t_star ht_star v_star hv_star_in hy_Q0_mem m,
             hSegWalk 1 hQ0_G1 hu_G1 t_star ht_star v_star hv_star_in hy_Q0_mem
               t_end ht_end v_end hv_end hy_u_mem m⟩
    · have hu_G2 : u_end ∈ G_piece 2 := ⟨hu_all_lo, hc2⟩
      exact ⟨hSegWalk 2 hu_G2 hQ0_G2 t_end ht_end v_end hv_end hy_u_mem
               t_star ht_star v_star hv_star_in hy_Q0_mem m,
             hSegWalk 2 hQ0_G2 hu_G2 t_star ht_star v_star hv_star_in hy_Q0_mem
               t_end ht_end v_end hv_end hy_u_mem m⟩
    · have hu_G3 : u_end ∈ G_piece 3 := ⟨hu_all_lo, hc3⟩
      exact ⟨hSegWalk 3 hu_G3 hQ0_G3 t_end ht_end v_end hv_end hy_u_mem
               t_star ht_star v_star hv_star_in hy_Q0_mem m,
             hSegWalk 3 hQ0_G3 hu_G3 t_star ht_star v_star hv_star_in hy_Q0_mem
               t_end ht_end v_end hv_end hy_u_mem m⟩

  
  
  
  have hUC_γ : UniformContinuousOn γ_raw (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hCont_γ.continuousOn
  have hUC_G : UniformContinuousOn G (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hCont_G.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuousOn_iff.mp hUC_γ (min η_disj (1 / 64))
      (lt_min hη_pos (by norm_num))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.uniformContinuousOn_iff.mp hUC_G (1 / 16) (by norm_num)
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max N₀ 3
  have hN3 : 3 ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hInvN_lt_δ : 1 / (N : ℝ) < δ := by
    have hltN : 1 / δ < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left _ _))
    have hmul : 1 < δ * (N : ℝ) := by
      linarith [(div_lt_iff₀ hδ_pos).mp hltN]
    calc 1 / (N : ℝ)
        < (δ * (N : ℝ)) / (N : ℝ) := div_lt_div_of_pos_right hmul hN_pos
      _ = δ := mul_div_cancel_right₀ δ hN_ne
  let y : ℕ → (Fin W₁₁.n → ℝ) :=
    fun r => if r < N then γ_raw ((r : ℝ) / (N : ℝ)) else γ_raw 0
  let g_val : ℕ → ℝ :=
    fun r => if r < N then G ((r : ℝ) / (N : ℝ)) else G 1
  have hy_mem_W11 : ∀ r : ℕ, y r ∈ W₁₁.carrier := by
    intro r
    dsimp only [y]
    split_ifs <;> exact hγ_mem _
  have hg_lift_all : ∀ r ≤ N, q₁ (g_val r) = (φ₀ (y r)).1 := by
    intro r hr
    dsimp only [g_val, y]
    split_ifs with hlt
    · refine hG_lift ((r : ℝ) / (N : ℝ)) ⟨div_nonneg (Nat.cast_nonneg r) (le_of_lt hN_pos), ?_⟩
      exact (div_le_one hN_pos).mpr (Nat.cast_le.mpr (le_of_lt hlt))
    · have hrN : r = N := by omega
      subst hrN
      rw [← hγ_per]
      exact hG_lift 1 ⟨zero_le_one, le_rfl⟩
  have hy_step : ∀ r < N, ‖y (r + 1) - y r‖ < min η_disj (1 / 64) := by
    intro r hr
    have ha_mem : ((r : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg r) (le_of_lt hN_pos),
       (div_le_one hN_pos).mpr (Nat.cast_le.mpr (le_of_lt hr))⟩
    have hb_mem : (((r + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos),
       (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hr))⟩
    have hy_r : y r = γ_raw ((r : ℝ) / (N : ℝ)) := by simp [y, hr]
    have hy_r1 : y (r + 1) = γ_raw (((r + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      dsimp only [y]
      split_ifs with hr1
      · rfl
      · have hEqN : r + 1 = N := by omega
        rw [hEqN, div_self hN_ne, hγ_per]
    have hdist_t : dist (((r + 1 : ℕ) : ℝ) / (N : ℝ)) ((r : ℝ) / (N : ℝ)) < δ₁ := by
      rw [Real.dist_eq]
      have hdiff : (((r + 1 : ℕ) : ℝ) / (N : ℝ)) - ((r : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by
        push_cast; ring
      rw [hdiff, abs_of_pos (div_pos one_pos hN_pos)]
      exact lt_of_lt_of_le hInvN_lt_δ (min_le_left _ _)
    have hd := hδ₁ (((r + 1 : ℕ) : ℝ) / (N : ℝ)) hb_mem ((r : ℝ) / (N : ℝ)) ha_mem hdist_t
    rwa [dist_eq_norm, ← hy_r1, ← hy_r] at hd
  have hg_step : ∀ r < N, |g_val (r + 1) - g_val r| < 1 / 16 := by
    intro r hr
    have ha_mem : ((r : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg r) (le_of_lt hN_pos),
       (div_le_one hN_pos).mpr (Nat.cast_le.mpr (le_of_lt hr))⟩
    have hb_mem : (((r + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos),
       (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hr))⟩
    have hg_r : g_val r = G ((r : ℝ) / (N : ℝ)) := by simp [g_val, hr]
    have hg_r1 : g_val (r + 1) = G (((r + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      dsimp only [g_val]
      split_ifs with hr1
      · rfl
      · have hEqN : r + 1 = N := by omega
        rw [hEqN, div_self hN_ne]
    have hdist_t : dist (((r + 1 : ℕ) : ℝ) / (N : ℝ)) ((r : ℝ) / (N : ℝ)) < δ₂ := by
      rw [Real.dist_eq]
      have hdiff : (((r + 1 : ℕ) : ℝ) / (N : ℝ)) - ((r : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by
        push_cast; ring
      rw [hdiff, abs_of_pos (div_pos one_pos hN_pos)]
      exact lt_of_lt_of_le hInvN_lt_δ (min_le_right _ _)
    have hd := hδ₂ (((r + 1 : ℕ) : ℝ) / (N : ℝ)) hb_mem ((r : ℝ) / (N : ℝ)) ha_mem hdist_t
    rwa [Real.dist_eq, ← hg_r1, ← hg_r] at hd

  
  have hEx_sample : ∀ r < N, minT0 (y r) ≤ 11 / 64 →
      ∃ td : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) × ℝ,
        td.1 ∈ K₀.tets ∧
        y r ∈ ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset td.1) ∧
        |td.2| < 1 / 32 ∧
        θ₀ td.1.1 - (φ₀ (y r)).1 = q₁ td.2 := by
    intro r _ hle
    have hy_in_K0 : y r ∈ ι_K₀ '' K₀.carrier :=
      hIn_K0 (y r) (hy_mem_W11 r) (le_trans hle (by norm_num))
    rcases hy_in_K0 with ⟨w, ⟨t, ht, hw⟩, hEq⟩
    obtain ⟨d, hd_abs, hd_eq⟩ :=
      hVar_K0 t ht (Pi.single t.1 1) (hVert_mem (by simp [zhTetFinset])) w hw
    rw [hEq] at hd_eq
    exact ⟨(t, d), ht, ⟨w, hw, hEq⟩, hd_abs, hd_eq⟩
  let t_raw : ℕ → Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n :=
    fun r =>
      if hr : r < N then
        if hle : minT0 (y r) ≤ 11 / 64 then (hEx_sample r hr hle).choose.1 else t_star
      else t_star
  let d_raw : ℕ → ℝ :=
    fun r =>
      if hr : r < N then
        if hle : minT0 (y r) ≤ 11 / 64 then (hEx_sample r hr hle).choose.2 else 0
      else 0
  let v_raw : ℕ → Fin K₀.n :=
    fun r =>
      if r < N then
        if minT0 (y r) ≤ 11 / 64 then (t_raw r).1 else v_star
      else v_star
  let A_raw : ℕ → ℝ := fun r => g_val r + d_raw r
  have hRaw_props : ∀ r < N,
      t_raw r ∈ K₀.tets ∧
      v_raw r ∈ zhTetFinset (t_raw r) ∧
      q₁ (A_raw r) = θ₀ (v_raw r) ∧
      |A_raw r - g_val r| < 1 / 32 ∧
      (minT0 (y r) ≤ 11 / 64 →
        y r ∈ ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset (t_raw r))) ∧
      (11 / 64 < minT0 (y r) → t_raw r = t_star ∧ v_raw r = v_star) ∧
      (9 / 64 ≤ minT0 (y r) → A_raw r = g_val r) := by
    intro r hr
    by_cases hle : minT0 (y r) ≤ 11 / 64
    · have hspec := (hEx_sample r hr hle).choose_spec
      have ht_eq : t_raw r = (hEx_sample r hr hle).choose.1 := by
        simp [t_raw, hr, hle]
      have hd_eq : d_raw r = (hEx_sample r hr hle).choose.2 := by
        simp [d_raw, hr, hle]
      have hv_eq : v_raw r = (t_raw r).1 := by
        simp [v_raw, hr, hle]
      rw [← ht_eq, ← hd_eq] at hspec
      rcases hspec with ⟨ht_mem, hy_in_t, hd_abs, hd_proj⟩
      refine ⟨ht_mem, ?_, ?_, ?_, fun _ => hy_in_t, fun hgt => absurd hle (not_le_of_gt hgt), ?_⟩
      · rw [hv_eq]; simp [zhTetFinset]
      · dsimp only [A_raw]
        rw [hv_eq, hq1_add, hg_lift_all r (le_of_lt hr), ← hd_proj]
        abel
      · dsimp only [A_raw]
        simpa using hd_abs
      · intro hge9
        have hy_716 : y r ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (7 / 16) :=
          hIn_716 (y r) (hy_mem_W11 r) hge9
        have hθ_z : θ₀ (t_raw r).1 = 0 :=
          hBuf_theta_zero (t_raw r) ht_mem ⟨y r, hy_in_t, hy_716⟩
            (t_raw r).1 (by simp [zhTetFinset])
        have hφ_z : (φ₀ (y r)).1 = 0 :=
          hZero_18 (y r) (hy_mem_W11 r) (by linarith)
        have hqd_z : q₁ (d_raw r) = 0 := by
          rw [← hd_proj, hθ_z, hφ_z, sub_self]
        have hd_z : d_raw r = 0 :=
          hq1_small_zero (d_raw r) hqd_z (lt_trans hd_abs (by norm_num))
        dsimp only [A_raw]
        rw [hd_z, add_zero]
    · have hgt : 11 / 64 < minT0 (y r) := lt_of_not_ge hle
      have ht_eq : t_raw r = t_star := by simp [t_raw, hr, hle]
      have hd_eq : d_raw r = 0 := by simp [d_raw, hr, hle]
      have hv_eq : v_raw r = v_star := by simp [v_raw, hr, hle]
      have hφ_z : (φ₀ (y r)).1 = 0 :=
        hZero_18 (y r) (hy_mem_W11 r) (by linarith)
      refine ⟨ht_eq ▸ ht_star, ?_, ?_, ?_, fun hle' => absurd hle' hle,
              fun _ => ⟨ht_eq, hv_eq⟩, fun _ => ?_⟩
      · rw [ht_eq, hv_eq]; exact hv_star_in
      · dsimp only [A_raw]
        rw [hd_eq, add_zero, hv_eq, hv_star_zero, hg_lift_all r (le_of_lt hr), hφ_z]
      · dsimp only [A_raw]
        rw [hd_eq]; simp
      · dsimp only [A_raw]
        rw [hd_eq, add_zero]
  let t_arr : ℕ → Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n :=
    fun r => if r < N then t_raw r else t_raw 0
  let v_arr : ℕ → Fin K₀.n :=
    fun r => if r < N then v_raw r else v_raw 0
  let A_arr : ℕ → ℝ :=
    fun r => if r < N then A_raw r else A_raw 0 + 1
  have hArr_props : ∀ r ≤ N,
      t_arr r ∈ K₀.tets ∧
      v_arr r ∈ zhTetFinset (t_arr r) ∧
      q₁ (A_arr r) = θ₀ (v_arr r) ∧
      |A_arr r - g_val r| < 1 / 32 ∧
      (minT0 (y r) ≤ 11 / 64 →
        y r ∈ ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset (t_arr r))) ∧
      (11 / 64 < minT0 (y r) → t_arr r = t_star ∧ v_arr r = v_star) ∧
      (9 / 64 ≤ minT0 (y r) → A_arr r = g_val r) := by
    intro r hr
    by_cases hlt : r < N
    · simp only [t_arr, v_arr, A_arr, hlt, ↓reduceIte]
      exact hRaw_props r hlt
    · have hrN : r = N := by omega
      subst hrN
      have h0lt : 0 < N := by omega
      have hyN : y N = y 0 := by
        simp [y, h0lt]
      have hgN : g_val N = g_val 0 + 1 := by
        simp only [g_val, lt_self_iff_false, ↓reduceIte, h0lt]
        simpa using hG_wind
      obtain ⟨ht0_m, hv0_m, hq0_m, hd0_m, hin0_m, hgt0_m, hge0_m⟩ := hRaw_props 0 h0lt
      simp only [t_arr, v_arr, A_arr, lt_self_iff_false, ↓reduceIte, hyN, hgN]
      refine ⟨ht0_m, hv0_m, ?_, ?_, hin0_m, hgt0_m, ?_⟩
      · rw [hq1_add, hq0_m, hq1_one, add_zero]
      · rw [show A_raw 0 + 1 - (g_val 0 + 1) = A_raw 0 - g_val 0 by ring]
        exact hd0_m
      · intro hge9
        rw [hge0_m hge9]

  
  have hStep_chain : ∀ r < N,
      ∃ P_r : List (Fin K₀.n × ℝ),
        OpenChain P_r (v_arr r) (A_arr r) (v_arr (r + 1)) (A_arr (r + 1)) := by
    intro r hr
    have hr_le : r ≤ N := le_of_lt hr
    have hr1_le : r + 1 ≤ N := Nat.succ_le_of_lt hr
    obtain ⟨ht_r, hv_r, hq_r, hd_r, hin_r, hgt_r, hge_r⟩ := hArr_props r hr_le
    obtain ⟨ht_r1, hv_r1, hq_r1, hd_r1, hin_r1, hgt_r1, hge_r1⟩ := hArr_props (r + 1) hr1_le
    have hy_norm_r := hy_step r hr
    have hg_diff_r := hg_step r hr
    by_cases hBoth : minT0 (y r) ≤ 11 / 64 ∧ minT0 (y (r + 1)) ≤ 11 / 64
    · 
      rcases hin_r hBoth.1 with ⟨w₀, hw₀, hw₀_eq⟩
      rcases hin_r1 hBoth.2 with ⟨w₁, hw₁, hw₁_eq⟩
      have hlt_η : ‖ι_K₀ w₀ - ι_K₀ w₁‖ < η_disj := by
        rw [hw₀_eq, hw₁_eq, norm_sub_rev]
        exact lt_of_lt_of_le hy_norm_r (min_le_left _ _)
      obtain ⟨u_mid, hu_inter⟩ := hSep (t_arr r) ht_r (t_arr (r + 1)) ht_r1 w₀ hw₀ w₁ hw₁ hlt_η
      rcases Finset.mem_inter.mp hu_inter with ⟨hu_in_r, hu_in_r1⟩
      obtain ⟨η_r, hη_abs, hη_proj⟩ :=
        hVar_K0 (t_arr r) ht_r (Pi.single u_mid 1) (hVert_mem hu_in_r) w₀ hw₀
      rw [hw₀_eq] at hη_proj
      let B_mid : ℝ := g_val r + η_r
      have hq_Bmid : q₁ B_mid = θ₀ u_mid := by
        dsimp only [B_mid]
        rw [hq1_add, hg_lift_all r hr_le]
        change (φ₀ (y r)).1 + QuotientAddGroup.mk η_r = θ₀ u_mid
        rw [← hη_proj]
        change (φ₀ (y r)).1 + (θ₀ u_mid - (φ₀ (y r)).1) = θ₀ u_mid
        abel
      have hStep_1a : |B_mid - A_arr r| < 1 / 8 := by
        have hEq : B_mid - A_arr r = η_r - (A_arr r - g_val r) := by
          dsimp only [B_mid]; ring
        rw [hEq]
        rcases abs_lt.mp hη_abs with ⟨h1, h2⟩
        rcases abs_lt.mp hd_r with ⟨h3, h4⟩
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hStep_1b : |A_arr (r + 1) - B_mid| < 1 / 8 := by
        have hEq : A_arr (r + 1) - B_mid =
            (A_arr (r + 1) - g_val (r + 1)) + (g_val (r + 1) - g_val r) - η_r := by
          dsimp only [B_mid]; ring
        rw [hEq]
        rcases abs_lt.mp hd_r1 with ⟨h1, h2⟩
        rcases abs_lt.mp hg_diff_r with ⟨h3, h4⟩
        rcases abs_lt.mp hη_abs with ⟨h5, h6⟩
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hC1 : OpenChain [(v_arr r, A_arr r)] (v_arr r) (A_arr r) u_mid B_mid :=
        hSingle (t_arr r) ht_r (v_arr r) hv_r u_mid hu_in_r (A_arr r) B_mid hq_r hStep_1a
      have hC2 : OpenChain [(u_mid, B_mid)] u_mid B_mid (v_arr (r + 1)) (A_arr (r + 1)) :=
        hSingle (t_arr (r + 1)) ht_r1 u_mid hu_in_r1 (v_arr (r + 1)) hv_r1 B_mid
          (A_arr (r + 1)) hq_Bmid hStep_1b
      exact ⟨[(v_arr r, A_arr r)] ++ [(u_mid, B_mid)], hAppend hC1 hC2⟩
    · 
      have hLip_step : |minT0 (y (r + 1)) - minT0 (y r)| < 1 / 64 :=
        lt_of_le_of_lt (hLip_minT0 (y (r + 1)) (y r))
          (lt_of_lt_of_le hy_norm_r (min_le_right _ _))
      have hEither : 11 / 64 < minT0 (y r) ∨ 11 / 64 < minT0 (y (r + 1)) := by
        by_cases h0 : minT0 (y r) ≤ 11 / 64
        · right
          exact lt_of_not_ge (fun h1 => hBoth ⟨h0, h1⟩)
        · exact Or.inl (lt_of_not_ge h0)
      have hBoth_10_64 : 10 / 64 < minT0 (y r) ∧ 10 / 64 < minT0 (y (r + 1)) := by
        rcases abs_lt.mp hLip_step with ⟨hL, hR⟩
        rcases hEither with h0 | h1
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
      have hAr_eq : A_arr r = g_val r := hge_r (by linarith [hBoth_10_64.1])
      have hAr1_eq : A_arr (r + 1) = g_val (r + 1) := hge_r1 (by linarith [hBoth_10_64.2])
      have hqg_r : q₁ (g_val r) = 0 := by
        rw [hg_lift_all r hr_le]
        exact hZero_18 (y r) (hy_mem_W11 r) (by linarith [hBoth_10_64.1])
      have hqg_r1 : q₁ (g_val (r + 1)) = 0 := by
        rw [hg_lift_all (r + 1) hr1_le]
        exact hZero_18 (y (r + 1)) (hy_mem_W11 (r + 1)) (by linarith [hBoth_10_64.2])
      obtain ⟨m₁, hm₁⟩ := hq1_eq_zero_int (g_val r) hqg_r
      obtain ⟨m₂, hm₂⟩ := hq1_eq_zero_int (g_val (r + 1)) hqg_r1
      have hm_eq : m₁ = m₂ := by
        apply hint_close_eq
        rw [← hm₁, ← hm₂]
        exact lt_trans hg_diff_r (by norm_num)
      subst hm_eq
      have hAr_m : A_arr r = (m₁ : ℝ) := hAr_eq.trans hm₁
      have hAr1_m : A_arr (r + 1) = (m₁ : ℝ) := hAr1_eq.trans hm₂
      rw [hAr_m, hAr1_m]
      by_cases h0 : minT0 (y r) ≤ 11 / 64
      · 
        have h1 : 11 / 64 < minT0 (y (r + 1)) :=
          lt_of_not_ge (fun h1 => hBoth ⟨h0, h1⟩)
        rw [(hgt_r1 h1).2]
        exact (hShellWalk (t_arr r) ht_r (v_arr r) hv_r (y r) (hin_r h0)
          (hy_mem_W11 r) (by linarith [hBoth_10_64.1])
          (le_trans h0 (by norm_num)) m₁).1
      · have h0_gt : 11 / 64 < minT0 (y r) := lt_of_not_ge h0
        rw [(hgt_r h0_gt).2]
        by_cases h1 : minT0 (y (r + 1)) ≤ 11 / 64
        · 
          exact (hShellWalk (t_arr (r + 1)) ht_r1 (v_arr (r + 1)) hv_r1 (y (r + 1))
            (hin_r1 h1) (hy_mem_W11 (r + 1)) (by linarith [hBoth_10_64.2])
            (le_trans h1 (by norm_num)) m₁).2
        · 
          have h1_gt : 11 / 64 < minT0 (y (r + 1)) := lt_of_not_ge h1
          rw [(hgt_r1 h1_gt).2]
          refine ⟨[(v_star, (m₁ : ℝ))],
            hSingle t_star ht_star v_star hv_star_in v_star hv_star_in
              (m₁ : ℝ) (m₁ : ℝ) ?_ ?_⟩
          · rw [hq1_int, hv_star_zero]
          · simp

  
  have hConcat_N : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∃ S : List (Fin K₀.n × ℝ),
        k ≤ S.length ∧ OpenChain S (v_arr 0) (A_arr 0) (v_arr k) (A_arr k) := by
    intro k
    induction k with
    | zero =>
        intro hk1
        omega
    | succ k' ih =>
        intro _ hk_le
        by_cases hk'0 : k' = 0
        · subst hk'0
          obtain ⟨P₀, hP₀⟩ := hStep_chain 0 (by omega)
          have hlen_pos : 1 ≤ P₀.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hP₀.1)
          exact ⟨P₀, hlen_pos, hP₀⟩
        · have hk'1 : 1 ≤ k' := by omega
          have hk'_lt : k' < N := by omega
          obtain ⟨S₁, hlen₁, hS₁⟩ := ih hk'1 (le_of_lt hk'_lt)
          obtain ⟨P_k, hP_k⟩ := hStep_chain k' hk'_lt
          have hlen_Pk : 1 ≤ P_k.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hP_k.1)
          refine ⟨S₁ ++ P_k, ?_, hAppend hS₁ hP_k⟩
          rw [List.length_append]
          omega
  obtain ⟨S, hLen_SN, hChain_S⟩ := hConcat_N N (by omega) le_rfl
  have hLen3_S : 3 ≤ S.length := le_trans hN3 hLen_SN
  have hvN_eq : v_arr N = v_arr 0 := by simp [v_arr]
  have hAN_eq : A_arr N = A_arr 0 + 1 := by simp [A_arr, show 0 < N by omega]
  rw [hvN_eq, hAN_eq] at hChain_S

  
  
  
  let v₀ : Fin K₀.n := v_arr 0
  let A₀ : ℝ := A_arr 0
  rcases hChain_S with ⟨hS_ne, hS_head, hS_proj, hS_step⟩
  let W₀ : List (Fin K₀.n) := S.map Prod.fst
  let ext : List (Fin K₀.n × ℝ) := S ++ [(v₀, A₀ + 1)]
  have hLen_W0_eq : W₀.length = S.length := List.length_map _
  have hLen_ext_eq : ext.length = W₀.length + 1 := by
    simp [ext, hLen_W0_eq]
  have hS_pos : 0 < S.length := List.length_pos_iff.mpr hS_ne
  have hS_0 : S[0]'hS_pos = (v₀, A₀) := by
    rcases List.exists_cons_of_ne_nil hS_ne with ⟨x, xs, hEqS⟩
    subst hEqS
    simp only [List.head?_cons, Option.some.injEq] at hS_head
    exact hS_head
  let L : Fin (W₀.length + 1) → ℝ :=
    fun k => (ext[k.val]'(by omega)).2
  refine ⟨W₀, L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    rw [hLen_W0_eq]
    exact hLen3_S
  · 
    intro k
    have hk_S : k.val < S.length := by omega
    have hk1_ext : k.val + 1 < ext.length := by omega
    obtain ⟨⟨t, ht, hsub_t⟩, _⟩ := hS_step k.val hk1_ext
    refine ⟨t, ht, ?_⟩
    have hext_k : (ext[k.val]'(Nat.lt_of_succ_lt hk1_ext)).1 = W₀[k.val]'k.isLt := by
      dsimp only [ext, W₀]
      rw [List.getElem_append_left hk_S, List.getElem_map]
    have hext_k1 : (ext[k.val + 1]'hk1_ext).1 =
        W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
      by_cases hlt : k.val + 1 < S.length
      · have hlt_W : k.val + 1 < W₀.length := by omega
        have hmod : (k.val + 1) % W₀.length = k.val + 1 := Nat.mod_eq_of_lt hlt_W
        dsimp only [ext]
        rw [List.getElem_append_left hlt]
        simp only [W₀, hmod, List.getElem_map]
      · have heq_S : k.val + 1 = S.length := by omega
        have heq_W : k.val + 1 = W₀.length := by omega
        have hmod : (k.val + 1) % W₀.length = 0 := by rw [heq_W, Nat.mod_self]
        have hlhs : (ext[k.val + 1]'hk1_ext).1 = v₀ := by
          dsimp only [ext]
          rw [List.getElem_append_right (le_of_eq heq_S.symm)]
          simp [heq_S]
        have hrhs : W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = v₀ := by
          simp only [hmod]
          dsimp only [W₀]
          rw [List.getElem_map, hS_0]
        rw [hlhs, hrhs]
    rwa [← hext_k, ← hext_k1]
  · 
    intro k
    have hk_S : k.val < S.length := by omega
    have hL_eq : L k.castSucc = (S[k.val]'hk_S).2 := by
      dsimp only [L, Fin.val_castSucc, ext]
      rw [List.getElem_append_left hk_S]
    have hW_eq : W₀[k.val]'k.isLt = (S[k.val]'hk_S).1 := by
      dsimp only [W₀]
      rw [List.getElem_map]
    rw [hL_eq, hW_eq]
    exact hS_proj (S[k.val]'hk_S) (List.getElem_mem _)
  · 
    intro h0
    have hL_last : L (Fin.last W₀.length) = A₀ + 1 := by
      dsimp only [L, Fin.val_last, ext]
      rw [List.getElem_append_right (le_of_eq hLen_W0_eq.symm)]
      simp [hLen_W0_eq]
    have hW_0 : W₀[0]'h0 = v₀ := by
      dsimp only [W₀]
      rw [List.getElem_map, hS_0]
    have hq_A0 : q₁ A₀ = θ₀ v₀ := by
      have hp0 := hS_proj (S[0]'hS_pos) (List.getElem_mem _)
      rwa [hS_0] at hp0
    rw [hL_last, hW_0]
    change q₁ (A₀ + 1) = θ₀ v₀
    rw [hq1_add, hq_A0, hq1_one, add_zero]
  · 
    intro k
    have hk1_ext : k.val + 1 < ext.length := by
      rw [hLen_ext_eq]
      exact Nat.succ_lt_succ k.isLt
    exact (hS_step k.val hk1_ext).2
  · 
    have hL_last : L (Fin.last W₀.length) = A₀ + 1 := by
      dsimp only [L, Fin.val_last, ext]
      rw [List.getElem_append_right (le_of_eq hLen_W0_eq.symm)]
      simp [hLen_W0_eq]
    have hL_zero : L 0 = A₀ := by
      have h0_ext : (0 : Fin (W₀.length + 1)).val < S.length := by
        rw [Fin.val_zero]
        exact hS_pos
      dsimp only [L, ext]
      rw [List.getElem_append_left h0_ext]
      simp only [Fin.val_zero, hS_0]
    rw [hL_last, hL_zero]


theorem fc1t_regular_value_and_crossing_data : ∀ (W₁₁ K₀ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι_K₀ : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (θ₀ : Fin K₀.n → AddCircle (1 : ℝ))
      (W₀ : List (Fin K₀.n))
      (L : Fin (W₀.length + 1) → ℝ),
      (∀ t ∈ K₀.tets, ∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
        fc1iCircleClose (1 / 32) (θ₀ u) (θ₀ v)) →
      (∀ t ∈ K₀.tets,
        (∃ v ∈ zhTetFinset t, ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
        ∀ u ∈ zhTetFinset t, θ₀ u = 0) →
      (∀ t ∈ K₀.tets,
        ¬ Disjoint (ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t))
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) →
        ∀ u ∈ zhTetFinset t, θ₀ u = 0) →
      3 ≤ W₀.length →
      (∀ k : Fin W₀.length,
        ∃ t ∈ K₀.tets,
          ({W₀[k.val]'k.isLt,
            W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin K₀.n)) ⊆ zhTetFinset t) →
      (∀ k : Fin W₀.length,
        QuotientAddGroup.mk (L k.castSucc) = θ₀ (W₀[k.val]'k.isLt)) →
      (∀ h0 : 0 < W₀.length,
        QuotientAddGroup.mk (L (Fin.last W₀.length)) = θ₀ (W₀[0]'h0)) →
      (∀ k : Fin W₀.length, |L k.succ - L k.castSucc| < 1 / 8) →
      L (Fin.last W₀.length) = L 0 + 1 →
      ∃ (σ₀ : Fin K₀.n → ℤ)
        (m : ℕ)
        (e_fn : Fin m → Fin K₀.n × Fin K₀.n),
        IsFC1tValidCrossData W₁₁ K₀ t₀ ι_K₀ σ₀ m e_fn ∧
        (((List.finRange W₀.length).filter (fun k =>
          let u := W₀[k.val]'k.isLt
          let v := W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          decide (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}))).length : ZMod 2) = 1 :=
by
  classical
  intro W₁₁ K₀ t₀ ι_K₀ θ₀ W₀ L
    hθ0_close hθ0_bdry hθ0_buf hLen_W0 hEdges_W0 hLift_W0 hLift_last hStep_L hWind_L
  have h0 : 0 < W₀.length := by omega
  let q₁ : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hq₁_zero : ∀ a : ℝ, q₁ a = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
    intro a
    rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]
    simp only [zsmul_one]
  have hq₁_int : ∀ k : ℤ, q₁ (k : ℝ) = 0 := fun k => (hq₁_zero (k : ℝ)).mpr ⟨k, rfl⟩
  have hq₁_sub : ∀ x y : ℝ, q₁ (x - y) = q₁ x - q₁ y := by
    intro x y
    dsimp only [q₁]
    rw [QuotientAddGroup.mk_sub]
  have hq₁_add : ∀ x y : ℝ, q₁ (x + y) = q₁ x + q₁ y := by
    intro x y
    dsimp only [q₁]
    rw [QuotientAddGroup.mk_add]
  have hq₁_eq : ∀ x y : ℝ, q₁ x = q₁ y ↔ ∃ k : ℤ, (k : ℝ) = x - y := by
    intro x y
    rw [← sub_eq_zero, ← hq₁_sub, hq₁_zero]

  have hInj_mid : Set.InjOn q₁ (Set.Ioo (3 / 8 : ℝ) (5 / 8)) := by
    rintro x ⟨hx_lo, hx_hi⟩ y ⟨hy_lo, hy_hi⟩ hxy
    obtain ⟨k, hk⟩ := (hq₁_eq x y).mp hxy
    have hk_lo : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have hk_hi : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hk0 : k = 0 := by
      have := Int.cast_lt.mp hk_lo
      have := Int.cast_lt.mp hk_hi
      omega
    rw [hk0, Int.cast_zero] at hk
    linarith
  have hInf_img : (q₁ '' Set.Ioo (3 / 8 : ℝ) (5 / 8)).Infinite :=
    (Set.Ioo_infinite (by norm_num : (3 / 8 : ℝ) < 5 / 8)).image hInj_mid
  obtain ⟨y₀, hy₀_mem, hy₀_not⟩ := hInf_img.exists_notMem_finset (Finset.univ.image θ₀)
  rcases hy₀_mem with ⟨c₀, ⟨hc₀_lo, hc₀_hi⟩, rfl⟩
  have hAvoid : ∀ v : Fin K₀.n, θ₀ v ≠ q₁ c₀ := by
    intro v hv
    exact hy₀_not (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩)

  let r₀ : Fin K₀.n → ℝ := fun v => Classical.choose (QuotientAddGroup.mk_surjective (θ₀ v))
  have hr₀ : ∀ v : Fin K₀.n, q₁ (r₀ v) = θ₀ v :=
    fun v => Classical.choose_spec (QuotientAddGroup.mk_surjective (θ₀ v))
  let u_can : Fin K₀.n → ℝ := fun v => r₀ v - (Int.floor (r₀ v - c₀ + 1 / 2) : ℝ)
  have hu_q : ∀ v : Fin K₀.n, q₁ (u_can v) = θ₀ v := by
    intro v
    dsimp only [u_can]
    rw [hq₁_sub, hr₀ v, hq₁_int, sub_zero]
  have hu_bd : ∀ v : Fin K₀.n, -(1 / 2 : ℝ) ≤ u_can v - c₀ ∧ u_can v - c₀ < 1 / 2 := by
    intro v
    have h1 := Int.floor_le (r₀ v - c₀ + 1 / 2)
    have h2 := Int.lt_floor_add_one (r₀ v - c₀ + 1 / 2)
    dsimp only [u_can]
    exact ⟨by linarith, by linarith⟩
  have hu_ne : ∀ v : Fin K₀.n, u_can v ≠ c₀ := by
    intro v hv
    apply hAvoid v
    rw [← hu_q v, hv]
  have hu_uniq : ∀ (v : Fin K₀.n) (x : ℝ), q₁ x = θ₀ v → |x - c₀| < 1 / 2 → u_can v = x := by
    intro v x hx h_abs
    have hx_q : q₁ x = q₁ (u_can v) := hx.trans (hu_q v).symm
    obtain ⟨k, hk⟩ := (hq₁_eq x (u_can v)).mp hx_q
    rcases abs_lt.mp h_abs with ⟨hx_lo, hx_hi⟩
    obtain ⟨hu_lo, hu_hi⟩ := hu_bd v
    have hk_lo : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have hk_hi : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hk0 : k = 0 := by
      have := Int.cast_lt.mp hk_lo
      have := Int.cast_lt.mp hk_hi
      omega
    rw [hk0, Int.cast_zero] at hk
    linarith

  let u_k : Fin W₀.length → Fin K₀.n := fun k => W₀[k.val]'k.isLt
  let v_k : Fin W₀.length → Fin K₀.n :=
    fun k => W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
  have hGet_eq : ∀ (i j : ℕ) (hi : i < W₀.length) (hj : j < W₀.length),
      i = j → W₀[i]'hi = W₀[j]'hj := by
    intro i j _ _ h
    subst h
    rfl
  have hLift_succ : ∀ k : Fin W₀.length, q₁ (L k.succ) = θ₀ (v_k k) := by
    intro k
    by_cases hk1 : k.val + 1 < W₀.length
    · let k' : Fin W₀.length := ⟨k.val + 1, hk1⟩
      have hsucc : k.succ = k'.castSucc := Fin.ext rfl
      have hmod : (k.val + 1) % W₀.length = k.val + 1 := Nat.mod_eq_of_lt hk1
      have hvk : v_k k = W₀[k'.val]'k'.isLt := hGet_eq _ _ _ _ hmod
      rw [hsucc, hvk]
      exact hLift_W0 k'
    · have hk_eq : k.val + 1 = W₀.length := by omega
      have hsucc : k.succ = Fin.last W₀.length := Fin.ext hk_eq
      have hmod : (k.val + 1) % W₀.length = 0 := by rw [hk_eq, Nat.mod_self]
      have hvk : v_k k = W₀[0]'h0 := hGet_eq _ _ _ _ hmod
      rw [hsucc, hvk]
      exact hLift_last h0

  have hz_strict : ∀ (x : ℝ) (w : Fin K₀.n), q₁ x = θ₀ w → (Int.floor (x - c₀) : ℝ) < x - c₀ := by
    intro x w hxw
    refine lt_of_le_of_ne (Int.floor_le (x - c₀)) ?_
    intro hEq
    have hsub0 : q₁ (x - c₀) = 0 := by
      rw [← hEq]
      exact hq₁_int _
    rw [hq₁_sub, hxw, sub_eq_zero] at hsub0
    exact hAvoid w hsub0

  let z : Fin (W₀.length + 1) → ℤ := fun i => Int.floor (L i - c₀)
  let IsBandCross : Fin K₀.n → Fin K₀.n → Prop := fun a b =>
    |u_can a - c₀| < 1 / 4 ∧ |u_can b - c₀| < 1 / 4 ∧
      ((u_can a < c₀ ∧ c₀ < u_can b) ∨ (c₀ < u_can a ∧ u_can b < c₀))
  have hFloor_neg : ∀ {r : ℝ}, -(1 / 4 : ℝ) < r → r < 0 → Int.floor r = -1 := by
    intro r hr_lo hr_hi
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨by linarith, by linarith⟩
  have hFloor_pos : ∀ {r : ℝ}, 0 < r → r < 1 / 4 → Int.floor r = 0 := by
    intro r hr_lo hr_hi
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨by linarith, by linarith⟩

  have hStep_z : ∀ k : Fin W₀.length,
      (z k.castSucc - 1 ≤ z k.succ ∧ z k.succ ≤ z k.castSucc + 1) ∧
      (z k.succ ≠ z k.castSucc ↔ IsBandCross (u_k k) (v_k k)) := by
    intro k
    let x := L k.castSucc
    let y := L k.succ
    let n₁ := z k.castSucc
    let n₂ := z k.succ
    have hx_lo : (n₁ : ℝ) < x - c₀ := hz_strict x (u_k k) (hLift_W0 k)
    have hx_hi : x - c₀ < (n₁ : ℝ) + 1 := Int.lt_floor_add_one (x - c₀)
    have hy_lo : (n₂ : ℝ) < y - c₀ := hz_strict y (v_k k) (hLift_succ k)
    have hy_hi : y - c₀ < (n₂ : ℝ) + 1 := Int.lt_floor_add_one (y - c₀)
    have hxy_step : -(1 / 8 : ℝ) < y - x ∧ y - x < 1 / 8 := abs_lt.mp (hStep_L k)
    rcases hxy_step with ⟨hxy_lo, hxy_hi⟩
    have hn_hi : (n₂ : ℝ) < ((n₁ + 2 : ℤ) : ℝ) := by push_cast; linarith
    have hn_lo : (n₁ : ℝ) < ((n₂ + 2 : ℤ) : ℝ) := by push_cast; linarith
    have hn_bd : n₁ - 1 ≤ n₂ ∧ n₂ ≤ n₁ + 1 := by
      have := Int.cast_lt.mp hn_hi
      have := Int.cast_lt.mp hn_lo
      omega
    refine ⟨hn_bd, ?_⟩
    constructor
    · intro hne
      have hLift_x : q₁ x = θ₀ (u_k k) := hLift_W0 k
      have hcases : n₂ = n₁ + 1 ∨ n₁ = n₂ + 1 := by omega
      rcases hcases with h_up | h_dn
      · have hn₂_eq : (n₂ : ℝ) = (n₁ : ℝ) + 1 := by exact_mod_cast h_up
        let x' : ℝ := x - (n₂ : ℝ)
        let y' : ℝ := y - (n₂ : ℝ)
        have hx'_q : q₁ x' = θ₀ (u_k k) := by
          dsimp only [x']
          rw [hq₁_sub, hLift_x, hq₁_int, sub_zero]
        have hy'_q : q₁ y' = θ₀ (v_k k) := by
          dsimp only [y']
          rw [hq₁_sub, hLift_succ k, hq₁_int, sub_zero]
        have hx'_abs2 : |x' - c₀| < 1 / 2 :=
          abs_lt.mpr ⟨by dsimp only [x']; linarith, by dsimp only [x']; linarith⟩
        have hy'_abs2 : |y' - c₀| < 1 / 2 :=
          abs_lt.mpr ⟨by dsimp only [y']; linarith, by dsimp only [y']; linarith⟩
        have hux : u_can (u_k k) = x' := hu_uniq (u_k k) x' hx'_q hx'_abs2
        have hvy : u_can (v_k k) = y' := hu_uniq (v_k k) y' hy'_q hy'_abs2
        refine ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩
        · rw [hux]; exact abs_lt.mpr ⟨by dsimp only [x']; linarith, by dsimp only [x']; linarith⟩
        · rw [hvy]; exact abs_lt.mpr ⟨by dsimp only [y']; linarith, by dsimp only [y']; linarith⟩
        · rw [hux]; dsimp only [x']; linarith
        · rw [hvy]; dsimp only [y']; linarith
      · have hn₁_eq : (n₁ : ℝ) = (n₂ : ℝ) + 1 := by exact_mod_cast h_dn
        let x' : ℝ := x - (n₁ : ℝ)
        let y' : ℝ := y - (n₁ : ℝ)
        have hx'_q : q₁ x' = θ₀ (u_k k) := by
          dsimp only [x']
          rw [hq₁_sub, hLift_x, hq₁_int, sub_zero]
        have hy'_q : q₁ y' = θ₀ (v_k k) := by
          dsimp only [y']
          rw [hq₁_sub, hLift_succ k, hq₁_int, sub_zero]
        have hx'_abs2 : |x' - c₀| < 1 / 2 :=
          abs_lt.mpr ⟨by dsimp only [x']; linarith, by dsimp only [x']; linarith⟩
        have hy'_abs2 : |y' - c₀| < 1 / 2 :=
          abs_lt.mpr ⟨by dsimp only [y']; linarith, by dsimp only [y']; linarith⟩
        have hux : u_can (u_k k) = x' := hu_uniq (u_k k) x' hx'_q hx'_abs2
        have hvy : u_can (v_k k) = y' := hu_uniq (v_k k) y' hy'_q hy'_abs2
        refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
        · rw [hux]; exact abs_lt.mpr ⟨by dsimp only [x']; linarith, by dsimp only [x']; linarith⟩
        · rw [hvy]; exact abs_lt.mpr ⟨by dsimp only [y']; linarith, by dsimp only [y']; linarith⟩
        · rw [hux]; dsimp only [x']; linarith
        · rw [hvy]; dsimp only [y']; linarith
    · rintro ⟨hu_abs, hv_abs, h_opp⟩
      have hx_q : q₁ x = q₁ (u_can (u_k k)) := (hLift_W0 k).trans (hu_q (u_k k)).symm
      obtain ⟨m₁, hm₁⟩ := (hq₁_eq x (u_can (u_k k))).mp hx_q
      rcases abs_lt.mp hu_abs with ⟨hu_lo4, hu_hi4⟩
      rcases abs_lt.mp hv_abs with ⟨hv_lo4, hv_hi4⟩
      let y' : ℝ := y - (m₁ : ℝ)
      have hy'_q : q₁ y' = θ₀ (v_k k) := by
        dsimp only [y']
        rw [hq₁_sub, hLift_succ k, hq₁_int, sub_zero]
      have hy'_abs2 : |y' - c₀| < 1 / 2 :=
        abs_lt.mpr ⟨by dsimp only [y']; linarith, by dsimp only [y']; linarith⟩
      have hvy : u_can (v_k k) = y' := hu_uniq (v_k k) y' hy'_q hy'_abs2
      have hx_decomp : x - c₀ = (u_can (u_k k) - c₀) + (m₁ : ℝ) := by linarith
      have hy_decomp : y - c₀ = (u_can (v_k k) - c₀) + (m₁ : ℝ) := by
        dsimp only [y'] at hvy
        linarith
      have hn₁_fl : n₁ = Int.floor (u_can (u_k k) - c₀) + m₁ := by
        change Int.floor (x - c₀) = _
        rw [hx_decomp, Int.floor_add_intCast]
      have hn₂_fl : n₂ = Int.floor (u_can (v_k k) - c₀) + m₁ := by
        change Int.floor (y - c₀) = _
        rw [hy_decomp, Int.floor_add_intCast]
      rcases h_opp with ⟨hu_lt, hv_gt⟩ | ⟨hu_gt, hv_lt⟩
      · have hf₁ : Int.floor (u_can (u_k k) - c₀) = -1 :=
          hFloor_neg hu_lo4 (by linarith)
        have hf₂ : Int.floor (u_can (v_k k) - c₀) = 0 :=
          hFloor_pos (by linarith) hv_hi4
        omega
      · have hf₁ : Int.floor (u_can (u_k k) - c₀) = 0 :=
          hFloor_pos (by linarith) hu_hi4
        have hf₂ : Int.floor (u_can (v_k k) - c₀) = -1 :=
          hFloor_neg hv_lo4 (by linarith)
        omega

  have hMod2_step : ∀ k : Fin W₀.length,
      (if decide (IsBandCross (u_k k) (v_k k)) then (1 : ZMod 2) else 0) =
        (z k.succ : ZMod 2) - (z k.castSucc : ZMod 2) := by
    intro k
    obtain ⟨h_bd, h_iff⟩ := hStep_z k
    by_cases hne : z k.succ = z k.castSucc
    · have hnot : ¬ IsBandCross (u_k k) (v_k k) := fun h => h_iff.mpr h hne
      simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, hne, sub_self]
    · have hbc : IsBandCross (u_k k) (v_k k) := h_iff.mp hne
      simp only [decide_eq_true hbc, ↓reduceIte]
      have hpm : z k.succ - z k.castSucc = 1 ∨ z k.succ - z k.castSucc = -1 := by omega
      rw [← Int.cast_sub]
      rcases hpm with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; decide

  have hFilter_len_mod2 : ∀ (p : Fin W₀.length → Bool) (l : List (Fin W₀.length)),
      ((l.filter p).length : ZMod 2) =
        (l.map (fun k => if p k then (1 : ZMod 2) else 0)).sum := by
    intro p l
    induction l with
    | nil => simp
    | cons a as ih =>
      cases hpa : p a
      · simp [hpa, ih]
      · simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons, Nat.cast_add,
          Nat.cast_one, List.map_cons, List.sum_cons, ih]
        ring

  let f_z : Fin (W₀.length + 1) → ZMod 2 := fun i => (z i : ZMod 2)
  have hTel : (∑ k : Fin W₀.length, (f_z k.succ - f_z k.castSucc)) =
      f_z (Fin.last W₀.length) - f_z 0 := by
    have h1 : ∑ i : Fin (W₀.length + 1), f_z i = f_z 0 + ∑ k : Fin W₀.length, f_z k.succ :=
      Fin.sum_univ_succ f_z
    have h2 : ∑ i : Fin (W₀.length + 1), f_z i =
        (∑ k : Fin W₀.length, f_z k.castSucc) + f_z (Fin.last W₀.length) :=
      Fin.sum_univ_castSucc f_z
    have h12 : f_z 0 + ∑ k : Fin W₀.length, f_z k.succ =
        (∑ k : Fin W₀.length, f_z k.castSucc) + f_z (Fin.last W₀.length) :=
      h1.symm.trans h2
    rw [Finset.sum_sub_distrib]
    calc (∑ k : Fin W₀.length, f_z k.succ) - (∑ k : Fin W₀.length, f_z k.castSucc)
        = (f_z 0 + ∑ k : Fin W₀.length, f_z k.succ) - f_z 0 -
            (∑ k : Fin W₀.length, f_z k.castSucc) := by ring
      _ = ((∑ k : Fin W₀.length, f_z k.castSucc) + f_z (Fin.last W₀.length)) - f_z 0 -
            (∑ k : Fin W₀.length, f_z k.castSucc) := by rw [h12]
      _ = f_z (Fin.last W₀.length) - f_z 0 := by ring

  have hz_last : z (Fin.last W₀.length) = z 0 + 1 := by
    dsimp only [z]
    have hL_sh : L (Fin.last W₀.length) - c₀ = (L 0 - c₀) + 1 := by linarith [hWind_L]
    rw [hL_sh, Int.floor_add_one]

  have hOdd_band :
      (((List.finRange W₀.length).filter
          (fun k => decide (IsBandCross (u_k k) (v_k k)))).length : ZMod 2) = 1 := by
    rw [hFilter_len_mod2, ← Fin.sum_univ_def]
    simp_rw [hMod2_step]
    change (∑ k : Fin W₀.length, (f_z k.succ - f_z k.castSucc)) = 1
    rw [hTel]
    dsimp only [f_z]
    rw [hz_last]
    push_cast
    ring

  have hExCross : ∃ k₀ : Fin W₀.length, IsBandCross (u_k k₀) (v_k k₀) := by
    cases hfl : (List.finRange W₀.length).filter
        (fun k => decide (IsBandCross (u_k k) (v_k k))) with
    | nil =>
      rw [hfl] at hOdd_band
      exact absurd hOdd_band zero_ne_one
    | cons k₀ rest =>
      have hk₀_mem : k₀ ∈ (List.finRange W₀.length).filter
          (fun k => decide (IsBandCross (u_k k) (v_k k))) := by
        rw [hfl]
        exact List.mem_cons_self
      exact ⟨k₀, of_decide_eq_true (List.mem_filter.mp hk₀_mem).2⟩
  obtain ⟨k₀, hBC₀⟩ := hExCross
  obtain ⟨t_k0, ht_k0, hsub_k0⟩ := hEdges_W0 k₀
  have hu0_tet : u_k k₀ ∈ zhTetFinset t_k0 := hsub_k0 (Finset.mem_insert_self _ _)
  have hv0_tet : v_k k₀ ∈ zhTetFinset t_k0 :=
    hsub_k0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

  let IsNear : Fin K₀.n → Prop := fun v => |u_can v - c₀| < 1 / 4
  let σ₀ : Fin K₀.n → ℤ := fun v => if IsNear v ∧ u_can v < c₀ then -1 else 1
  have hσ₀_pm : ∀ v : Fin K₀.n, σ₀ v = -1 ∨ σ₀ v = 1 := by
    intro v
    dsimp only [σ₀]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσ₀_diff_near : ∀ {u v : Fin K₀.n}, IsNear u → IsNear v →
      (σ₀ u ≠ σ₀ v ↔ ((u_can u < c₀ ∧ c₀ < u_can v) ∨ (c₀ < u_can u ∧ u_can v < c₀))) := by
    intro u v hu hv
    rcases lt_or_gt_of_ne (hu_ne u) with hu_lt | hu_gt <;>
      rcases lt_or_gt_of_ne (hu_ne v) with hv_lt | hv_gt
    · have hsu : σ₀ u = -1 := ite_eq_left ⟨hu, hu_lt⟩
      have hsv : σ₀ v = -1 := ite_eq_left ⟨hv, hv_lt⟩
      rw [hsu, hsv]
      exact ⟨fun h => absurd rfl h, fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith⟩
    · have hsu : σ₀ u = -1 := ite_eq_left ⟨hu, hu_lt⟩
      have hsv : σ₀ v = 1 := ite_eq_right (fun h => not_lt_of_gt hv_gt h.2)
      rw [hsu, hsv]
      exact ⟨fun _ => Or.inl ⟨hu_lt, hv_gt⟩, fun _ => by omega⟩
    · have hsu : σ₀ u = 1 := ite_eq_right (fun h => not_lt_of_gt hu_gt h.2)
      have hsv : σ₀ v = -1 := ite_eq_left ⟨hv, hv_lt⟩
      rw [hsu, hsv]
      exact ⟨fun _ => Or.inr ⟨hu_gt, hv_lt⟩, fun _ => by omega⟩
    · have hsu : σ₀ u = 1 := ite_eq_right (fun h => not_lt_of_gt hu_gt h.2)
      have hsv : σ₀ v = 1 := ite_eq_right (fun h => not_lt_of_gt hv_gt h.2)
      rw [hsu, hsv]
      exact ⟨fun h => absurd rfl h, fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith⟩
  have hBC_iff_sgn : ∀ u v : Fin K₀.n,
      IsBandCross u v ↔ (IsNear u ∧ IsNear v ∧ σ₀ u ≠ σ₀ v) := by
    intro u v
    constructor
    · rintro ⟨hu, hv, hopp⟩
      exact ⟨hu, hv, (hσ₀_diff_near hu hv).mpr hopp⟩
    · rintro ⟨hu, hv, hne⟩
      exact ⟨hu, hv, (hσ₀_diff_near hu hv).mp hne⟩

  let IsCrossEdge : Fin K₀.n → Fin K₀.n → Prop := fun u v =>
    IsNear u ∧ IsNear v ∧ σ₀ u ≠ σ₀ v ∧ ∃ t ∈ K₀.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t
  have hCE_symm : ∀ {u v : Fin K₀.n}, IsCrossEdge u v → IsCrossEdge v u := by
    rintro u v ⟨hu, hv, hne, t, ht, hut, hvt⟩
    exact ⟨hv, hu, hne.symm, t, ht, hvt, hut⟩
  have hCE_ne : ∀ {u v : Fin K₀.n}, IsCrossEdge u v → u ≠ v := by
    rintro u v ⟨_, _, hne, _⟩ rfl
    exact hne rfl

  let E_list : List (Fin K₀.n × Fin K₀.n) :=
    (Finset.univ : Finset (Fin K₀.n × Fin K₀.n)).toList.filter
      (fun p => decide (p.1 < p.2 ∧ IsCrossEdge p.1 p.2))
  let m : ℕ := E_list.length
  let e_fn : Fin m → Fin K₀.n × Fin K₀.n := fun j => E_list[j.val]'j.isLt
  have hNodup : E_list.Nodup := (Finset.nodup_toList _).filter _
  have he_prop : ∀ j : Fin m, (e_fn j).1 < (e_fn j).2 ∧ IsCrossEdge (e_fn j).1 (e_fn j).2 := by
    intro j
    have hj_mem : e_fn j ∈ E_list := List.getElem_mem _
    exact of_decide_eq_true (List.mem_filter.mp hj_mem).2

  have he_inj : ∀ i j : Fin m, fc1tPairFinset (e_fn i) = fc1tPairFinset (e_fn j) → i = j := by
    intro i j hPairEq
    have hi_lt : (e_fn i).1.val < (e_fn i).2.val := (he_prop i).1
    have hj_lt : (e_fn j).1.val < (e_fn j).2.val := (he_prop j).1
    have hmem_i1 : (e_fn i).1 ∈ ({(e_fn j).1, (e_fn j).2} : Finset (Fin K₀.n)) := by
      change (e_fn i).1 ∈ fc1tPairFinset (e_fn j)
      rw [← hPairEq]
      exact Finset.mem_insert_self _ _
    have hmem_i2 : (e_fn i).2 ∈ ({(e_fn j).1, (e_fn j).2} : Finset (Fin K₀.n)) := by
      change (e_fn i).2 ∈ fc1tPairFinset (e_fn j)
      rw [← hPairEq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hmem_j2 : (e_fn j).2 ∈ ({(e_fn i).1, (e_fn i).2} : Finset (Fin K₀.n)) := by
      change (e_fn j).2 ∈ fc1tPairFinset (e_fn i)
      rw [hPairEq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem_i1 with h11 | h12_s
    · rcases Finset.mem_insert.mp hmem_j2 with h21 | h22_s
      · exfalso
        have h11v := congrArg Fin.val h11
        have h21v := congrArg Fin.val h21
        omega
      · have h22 : (e_fn j).2 = (e_fn i).2 := Finset.mem_singleton.mp h22_s
        have heq_p : e_fn i = e_fn j := Prod.ext h11 h22.symm
        exact Fin.ext ((hNodup.getElem_inj_iff).mp heq_p)
    · exfalso
      have h12 : (e_fn i).1 = (e_fn j).2 := Finset.mem_singleton.mp h12_s
      rcases Finset.mem_insert.mp hmem_i2 with h21 | h22_s
      · have h12v := congrArg Fin.val h12
        have h21v := congrArg Fin.val h21
        omega
      · have h22 : (e_fn i).2 = (e_fn j).2 := Finset.mem_singleton.mp h22_s
        have h12v := congrArg Fin.val h12
        have h22v := congrArg Fin.val h22
        omega

  have hPair_iff : ∀ u v : Fin K₀.n,
      (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ IsCrossEdge u v := by
    intro u v
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨hab_lt, hab_ce⟩ := he_prop j
      have hab_ne : (e_fn j).1 ≠ (e_fn j).2 := ne_of_lt hab_lt
      have ha_mem : (e_fn j).1 ∈ ({u, v} : Finset (Fin K₀.n)) := by
        rw [← hj]; exact Finset.mem_insert_self _ _
      have hb_mem : (e_fn j).2 ∈ ({u, v} : Finset (Fin K₀.n)) := by
        rw [← hj]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp ha_mem with hau | hav_s
      · rcases Finset.mem_insert.mp hb_mem with hbu | hbv_s
        · exact absurd (hau.trans hbu.symm) hab_ne
        · have hbv : (e_fn j).2 = v := Finset.mem_singleton.mp hbv_s
          rwa [hau, hbv] at hab_ce
      · have hav : (e_fn j).1 = v := Finset.mem_singleton.mp hav_s
        rcases Finset.mem_insert.mp hb_mem with hbu | hbv_s
        · rw [hav, hbu] at hab_ce
          exact hCE_symm hab_ce
        · have hbv : (e_fn j).2 = v := Finset.mem_singleton.mp hbv_s
          exact absurd (hav.trans hbv.symm) hab_ne
    · intro hce
      rcases lt_or_gt_of_ne (hCE_ne hce) with hlt | hgt
      · have hmem : (u, v) ∈ E_list :=
          List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), decide_eq_true ⟨hlt, hce⟩⟩
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
        refine ⟨⟨i, hi⟩, ?_⟩
        change fc1tPairFinset (E_list[i]'hi) = {u, v}
        rw [hget]
        rfl
      · have hmem : (v, u) ∈ E_list :=
          List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _),
            decide_eq_true ⟨hgt, hCE_symm hce⟩⟩
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
        refine ⟨⟨i, hi⟩, ?_⟩
        change fc1tPairFinset (E_list[i]'hi) = {u, v}
        rw [hget]
        exact Finset.pair_comm v u

  have hCE₀ : IsCrossEdge (u_k k₀) (v_k k₀) := by
    obtain ⟨hu0, hv0, hne0⟩ := (hBC_iff_sgn _ _).mp hBC₀
    exact ⟨hu0, hv0, hne0, t_k0, ht_k0, hu0_tet, hv0_tet⟩
  obtain ⟨j₀, _⟩ := (hPair_iff (u_k k₀) (v_k k₀)).mpr hCE₀
  have hm_pos : 0 < m := Nat.zero_lt_of_lt j₀.isLt

  have he_valid : ∀ j : Fin m,
      (e_fn j).1 ≠ (e_fn j).2 ∧
      σ₀ (e_fn j).1 ≠ σ₀ (e_fn j).2 ∧
      ∃ t ∈ K₀.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t := by
    intro j
    obtain ⟨hlt, _, _, hne, htet⟩ := he_prop j
    exact ⟨ne_of_lt hlt, hne, htet⟩

  have ht_active : ∀ t ∈ K₀.tets,
      (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t) →
      (∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
        (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ σ₀ u ≠ σ₀ v) ∧
      Disjoint (ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
      (∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f) := by
    rintro t ht ⟨j, hj_sub⟩
    let a := (e_fn j).1
    let b := (e_fn j).2
    have ha_t : a ∈ zhTetFinset t := hj_sub (Finset.mem_insert_self _ _)
    have hb_t : b ∈ zhTetFinset t :=
      hj_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨_, ha_near, hb_near, hab_sgn, _⟩ := he_prop j
    obtain ⟨d, hd_abs, hd_eq⟩ := hθ0_close t ht a ha_t b hb_t
    rcases abs_lt.mp ha_near with ⟨ha_lo4, ha_hi4⟩
    rcases abs_lt.mp hd_abs with ⟨hd_lo, hd_hi⟩
    have hd_q : q₁ d = θ₀ a - θ₀ b := hd_eq.symm
    have hqa_sub_d : q₁ (u_can a - d) = θ₀ b := by
      rw [hq₁_sub, hu_q a, hd_q]
      abel
    have ha_sub_d_abs2 : |(u_can a - d) - c₀| < 1 / 2 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hub_eq : u_can b = u_can a - d := hu_uniq b (u_can a - d) hqa_sub_d ha_sub_d_abs2
    have ha_opp : (u_can a < c₀ ∧ c₀ < u_can b) ∨ (c₀ < u_can a ∧ u_can b < c₀) :=
      (hσ₀_diff_near ha_near hb_near).mp hab_sgn
    have ha_tight : -(1 / 32 : ℝ) < u_can a - c₀ ∧ u_can a - c₀ < 1 / 32 := by
      rcases ha_opp with ⟨ha_lt, hb_gt⟩ | ⟨ha_gt, hb_lt⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hw_near : ∀ w ∈ zhTetFinset t, IsNear w := by
      intro w hw_t
      obtain ⟨dw, hdw_abs, hdw_eq⟩ := hθ0_close t ht w hw_t a ha_t
      rcases abs_lt.mp hdw_abs with ⟨hdw_lo, hdw_hi⟩
      have hdw_q : q₁ dw = θ₀ w - θ₀ a := hdw_eq.symm
      have hqw : q₁ (u_can a + dw) = θ₀ w := by
        rw [hq₁_add, hu_q a, hdw_q]
        abel
      have hdw_abs2 : |(u_can a + dw) - c₀| < 1 / 2 :=
        abs_lt.mpr ⟨by linarith [ha_tight.1], by linarith [ha_tight.2]⟩
      have huw : u_can w = u_can a + dw := hu_uniq w (u_can a + dw) hqw hdw_abs2
      change |u_can w - c₀| < 1 / 4
      rw [huw]
      exact abs_lt.mpr ⟨by linarith [ha_tight.1], by linarith [ha_tight.2]⟩
    have hθa_ne0 : θ₀ a ≠ 0 := by
      intro hθ0
      have hq0 : q₁ (u_can a) = 0 := (hu_q a).trans hθ0
      obtain ⟨k, hk⟩ := (hq₁_zero (u_can a)).mp hq0
      have hk_lo : ((0 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith [ha_tight.1]
      have hk_hi : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ha_tight.2]
      have := Int.cast_lt.mp hk_lo
      have := Int.cast_lt.mp hk_hi
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro u hu_t v hv_t
      rw [hPair_iff u v]
      constructor
      · exact fun h => h.2.2.1
      · intro hne
        exact ⟨hw_near u hu_t, hw_near v hv_t, hne, t, ht, hu_t, hv_t⟩
    · by_contra hNotDisj
      exact hθa_ne0 (hθ0_buf t ht hNotDisj a ha_t)
    · intro v hv_t f hf hvf
      exact hθa_ne0 (hθ0_bdry t ht ⟨v, hv_t, f, hf, hvf⟩ a ha_t)

  have hFlt_eq :
      (List.finRange W₀.length).filter (fun k =>
        let u := W₀[k.val]'k.isLt
        let v := W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        decide (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v})) =
      (List.finRange W₀.length).filter (fun k => decide (IsBandCross (u_k k) (v_k k))) := by
    refine List.filter_congr ?_
    intro k _
    dsimp only
    obtain ⟨t, ht, hsub⟩ := hEdges_W0 k
    have hu_t : u_k k ∈ zhTetFinset t := hsub (Finset.mem_insert_self _ _)
    have hv_t : v_k k ∈ zhTetFinset t :=
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine decide_eq_decide.mpr ?_
    change (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u_k k, v_k k}) ↔ IsBandCross (u_k k) (v_k k)
    rw [hPair_iff (u_k k) (v_k k), hBC_iff_sgn (u_k k) (v_k k)]
    exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, t, ht, hu_t, hv_t⟩⟩

  refine ⟨σ₀, m, e_fn, ⟨hm_pos, hσ₀_pm, he_inj, he_valid, ht_active⟩, ?_⟩
  rw [hFlt_eq]
  exact hOdd_band


theorem fc1t_iter_bisect_shell_and_walk_parity : FC1iMidBisectSpec →
    ∀ (W₁₁ K₀ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι_K₀ : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K₀ : Finset (Fin K₀.n))
      (σ₀ : Fin K₀.n → ℤ)
      (m : ℕ)
      (e_fn : Fin m → Fin K₀.n × Fin K₀.n)
      (W₀ : List (Fin K₀.n)),
      IsFC1iManifoldShell W₁₁ t₀ K₀ ι_K₀ f_minus_K₀ →
      IsFC1tValidCrossData W₁₁ K₀ t₀ ι_K₀ σ₀ m e_fn →
      3 ≤ W₀.length →
      (∀ k : Fin W₀.length,
        ∃ t ∈ K₀.tets,
          ({W₀[k.val]'k.isLt,
            W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin K₀.n)) ⊆ zhTetFinset t) →
      (((List.finRange W₀.length).filter (fun k =>
        let u := W₀[k.val]'k.isLt
        let v := W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        decide (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}))).length : ZMod 2) = 1 →
      let K := fc1tIterMan K₀ m e_fn
      let ι_K := fc1tIterIncl m ι_K₀ e_fn
      let f_minus_K := f_minus_K₀.image fc1tCast0
      let X₀ := fc1tSliceVerts K₀.n m
      let σ_side := fc1tSideSign m σ₀
      let W_loop := fc1tSubdivWalk W₀ e_fn
      IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K ∧
      (∀ τ ∈ K.tets, (zhTetFinset τ ∩ X₀).Nonempty →
        Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset τ))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
        ∀ v ∈ zhTetFinset τ, ∀ f' : Finset (Fin K.n), K.isBdryFace f' → v ∉ f') ∧
      (∀ v : Fin K.n, σ_side v = 0 ↔ v ∈ X₀) ∧
      3 ≤ W_loop.length ∧
      (∀ k : Fin W_loop.length,
        let u := W_loop[k.val]'k.isLt
        let v := W_loop[(k.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        (∃ t ∈ K.tets, ({u, v} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
        ¬ (u ∈ X₀ ∧ v ∈ X₀)) ∧
      fc1WalkCrossMod2 X₀ σ_side W_loop = 1 :=
by
  intro hBisect W₁₁ K₀ t₀ ι_K₀ f_minus_K₀ σ₀ m e_fn W₀ hShell₀ hCross hLen₀ hEdges₀ hOdd₀
  rcases hCross with ⟨_hm_pos, hσ₀_pm, he_inj, he_valid, ht_active⟩
  
  have he_nbdry : ∀ j : Fin m, ∀ f : Finset (Fin K₀.n),
      K₀.isBdryFace f → ¬ ((e_fn j).1 ∈ f ∧ (e_fn j).2 ∈ f) := by
    intro j f hf ⟨ha_f, hb_f⟩
    have hlen1 : (K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 := hf.2
    cases hflt : K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => rw [hflt] at hlen1; simp at hlen1
    | cons t_b rest =>
      have hmem_flt : t_b ∈ K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        simp [hflt]
      obtain ⟨ht_b, hf_dec⟩ := List.mem_filter.mp hmem_flt
      have hf_sub : f ⊆ zhTetFinset t_b := of_decide_eq_true hf_dec
      have hpair_sub : fc1tPairFinset (e_fn j) ⊆ zhTetFinset t_b := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hf_sub ha_f
        · rw [Finset.mem_singleton.mp hz']
          exact hf_sub hb_f
      exact (ht_active t_b ht_b ⟨j, hpair_sub⟩).2.2 (e_fn j).1 (hf_sub ha_f) f hf ha_f
  
  have hMapTetFinset : ∀ {n₁ n₂ : ℕ} (g : Fin n₁ → Fin n₂)
      (τ : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁),
      zhTetFinset (fc1iMapTet4 g τ) = (zhTetFinset τ).image g := by
    intro n₁ n₂ g τ
    ext y
    simp [zhTetFinset, fc1iMapTet4]
  have hStepUnbisect : ∀ {n : ℕ} (tets : List (Fin n × Fin n × Fin n × Fin n))
      (a' b' : Fin n) (S' : Finset (Fin n)),
      a' ≠ b' → S'.card ≤ 2 → S' ≠ {a', b'} →
      (∃ τ ∈ tets, S' ⊆ zhTetFinset τ) →
      ∃ τ' ∈ fc1tBisectTets tets a' b', S'.image Fin.castSucc ⊆ zhTetFinset τ' := by
    intro n tets a' b' S' hab' hcard hne ⟨τ, hτ, hsub⟩
    by_cases h_in : a' ∈ zhTetFinset τ ∧ b' ∈ zhTetFinset τ
    · have hnot_both : ¬ (a' ∈ S' ∧ b' ∈ S') := by
        rintro ⟨haS, hbS⟩
        have hpair_sub : ({a', b'} : Finset (Fin n)) ⊆ S' := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact haS
          · rw [Finset.mem_singleton.mp hz']; exact hbS
        have hcard2 : ({a', b'} : Finset (Fin n)).card = 2 := Finset.card_pair hab'
        exact hne (Finset.eq_of_subset_of_card_le hpair_sub (by omega)).symm
      by_cases hbS : b' ∈ S'
      · have haS : a' ∉ S' := fun haS => hnot_both ⟨haS, hbS⟩
        refine ⟨fc1iMapTet4 (fc1iRepVert a') τ,
          List.mem_flatMap.mpr ⟨τ, hτ, by simp [h_in]⟩, ?_⟩
        rw [hMapTetFinset]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
        have hxa : x ≠ a' := fun h => haS (h ▸ hxS)
        exact Finset.mem_image.mpr ⟨x, hsub hxS, by simp [fc1iRepVert, hxa]⟩
      · refine ⟨fc1iMapTet4 (fc1iRepVert b') τ,
          List.mem_flatMap.mpr ⟨τ, hτ, by simp [h_in]⟩, ?_⟩
        rw [hMapTetFinset]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
        have hxb : x ≠ b' := fun h => hbS (h ▸ hxS)
        exact Finset.mem_image.mpr ⟨x, hsub hxS, by simp [fc1iRepVert, hxb]⟩
    · refine ⟨fc1iMapTet4 Fin.castSucc τ,
        List.mem_flatMap.mpr ⟨τ, hτ, by simp [h_in]⟩, ?_⟩
      rw [hMapTetFinset]
      exact Finset.image_subset_image hsub
  have hStepHalfEdges : ∀ {n : ℕ} (tets : List (Fin n × Fin n × Fin n × Fin n))
      (a' b' : Fin n),
      a' ≠ b' → (∃ τ ∈ tets, a' ∈ zhTetFinset τ ∧ b' ∈ zhTetFinset τ) →
      (∃ τ₁ ∈ fc1tBisectTets tets a' b',
        ({Fin.castSucc a', Fin.last n} : Finset (Fin (n + 1))) ⊆ zhTetFinset τ₁) ∧
      (∃ τ₂ ∈ fc1tBisectTets tets a' b',
        ({Fin.castSucc b', Fin.last n} : Finset (Fin (n + 1))) ⊆ zhTetFinset τ₂) := by
    intro n tets a' b' hab' ⟨τ, hτ, h_in⟩
    constructor
    · refine ⟨fc1iMapTet4 (fc1iRepVert b') τ,
        List.mem_flatMap.mpr ⟨τ, hτ, by simp [h_in]⟩, ?_⟩
      rw [hMapTetFinset]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_image.mpr ⟨a', h_in.1, by simp [fc1iRepVert, hab']⟩
      · rw [Finset.mem_singleton.mp hy']
        exact Finset.mem_image.mpr ⟨b', h_in.2, by simp [fc1iRepVert]⟩
    · refine ⟨fc1iMapTet4 (fc1iRepVert a') τ,
        List.mem_flatMap.mpr ⟨τ, hτ, by simp [h_in]⟩, ?_⟩
      rw [hMapTetFinset]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_image.mpr ⟨b', h_in.2, by simp [fc1iRepVert, hab'.symm]⟩
      · rw [Finset.mem_singleton.mp hy']
        exact Finset.mem_image.mpr ⟨a', h_in.1, by simp [fc1iRepVert]⟩
  have hStepParent : ∀ {n : ℕ} (tets : List (Fin n × Fin n × Fin n × Fin n))
      (a' b' : Fin n) (τ' : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)),
      τ' ∈ fc1tBisectTets tets a' b' →
      ∃ τ ∈ tets,
        (∀ x : Fin n, Fin.castSucc x ∈ zhTetFinset τ' → x ∈ zhTetFinset τ) ∧
        (Fin.last n ∈ zhTetFinset τ' → a' ∈ zhTetFinset τ ∧ b' ∈ zhTetFinset τ) := by
    intro n tets a' b' τ' hτ'
    rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, hmem⟩
    by_cases h_in : a' ∈ zhTetFinset τ ∧ b' ∈ zhTetFinset τ
    · simp only [h_in, and_self, ↓reduceIte] at hmem
      refine ⟨τ, hτ, ?_, fun _ => h_in⟩
      intro x hx
      have hrep : ∀ target : Fin n,
          Fin.castSucc x ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert target) τ) →
          x ∈ zhTetFinset τ := by
        intro target hx_img
        rw [hMapTetFinset] at hx_img
        rcases Finset.mem_image.mp hx_img with ⟨z, hz, heq⟩
        by_cases hzt : z = target
        · simp [fc1iRepVert, hzt] at heq
          exact absurd heq.symm (Fin.castSucc_ne_last x)
        · simp [fc1iRepVert, hzt] at heq
          exact heq ▸ hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hrep b' hx
      · exact hrep a' hx
    · simp only [h_in, ↓reduceIte, List.mem_singleton] at hmem
      subst hmem
      refine ⟨τ, hτ, ?_, ?_⟩
      · intro x hx
        rw [hMapTetFinset] at hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, heq⟩
        exact (Fin.castSucc_inj.mp heq) ▸ hz
      · intro hlast
        rw [hMapTetFinset] at hlast
        rcases Finset.mem_image.mp hlast with ⟨z, _, heq⟩
        exact absurd heq (Fin.castSucc_ne_last z)
  
  have hCast0_inj : ∀ {r : ℕ}, Function.Injective (fc1tCast0 (n₀ := K₀.n) (m := r)) := by
    intro r u₁ u₂ h
    exact Fin.ext (congrArg (fun x : Fin (K₀.n + r) => x.val) h)
  have hCast0_zero : fc1tCast0 (n₀ := K₀.n) (m := 0) = id := by
    funext u; exact Fin.ext rfl
  have hCast0_succ : ∀ (r : ℕ) (u : Fin K₀.n),
      Fin.castSucc (fc1tCast0 (m := r) u) = fc1tCast0 (m := r + 1) u :=
    fun _ _ => Fin.ext rfl
  have hCast0_succ_comp : ∀ (r : ℕ),
      (Fin.castSucc ∘ fc1tCast0 (n₀ := K₀.n) (m := r)) = fc1tCast0 (m := r + 1) := by
    intro r; funext u; exact Fin.ext rfl
  have hMid_succ : ∀ (r : ℕ) (j : Fin r),
      Fin.castSucc (fc1tMidVert K₀.n (m := r) j) = fc1tMidVert K₀.n (m := r + 1) j.castSucc :=
    fun _ _ => Fin.ext rfl
  have hMid_last : ∀ (r : ℕ),
      Fin.last (K₀.n + r) = fc1tMidVert K₀.n (m := r + 1) (Fin.last r) :=
    fun _ => Fin.ext rfl
  have hIterProps : ∀ (r : ℕ) (e_r : Fin r → Fin K₀.n × Fin K₀.n),
      (∀ i j : Fin r, fc1tPairFinset (e_r i) = fc1tPairFinset (e_r j) → i = j) →
      (∀ j : Fin r, (e_r j).1 ≠ (e_r j).2 ∧
        ∃ t ∈ K₀.tets, (e_r j).1 ∈ zhTetFinset t ∧ (e_r j).2 ∈ zhTetFinset t) →
      (∀ j : Fin r, ∀ f : Finset (Fin K₀.n),
        K₀.isBdryFace f → ¬ ((e_r j).1 ∈ f ∧ (e_r j).2 ∈ f)) →
      let K_r := fc1tIterMan K₀ r e_r
      let ι_r := fc1tIterIncl r ι_K₀ e_r
      let f_r := f_minus_K₀.image fc1tCast0
      IsFC1iManifoldShell W₁₁ t₀ K_r ι_r f_r ∧
      (∀ f' : Finset (Fin (K₀.n + r)),
        K_r.isBdryFace f' ↔ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ f' = f.image fc1tCast0) ∧
      (∀ u : Fin K₀.n, ι_r (Pi.single (fc1tCast0 u) 1) = ι_K₀ (Pi.single u 1)) ∧
      (∀ j : Fin r, ι_r (Pi.single (fc1tMidVert K₀.n j) 1) =
        (1 / 2 : ℝ) • ι_K₀ (Pi.single (e_r j).1 1) +
        (1 / 2 : ℝ) • ι_K₀ (Pi.single (e_r j).2 1)) ∧
      (∀ s : Finset (Fin K₀.n), s.card ≤ 2 → (∃ t ∈ K₀.tets, s ⊆ zhTetFinset t) →
        (∀ j : Fin r, fc1tPairFinset (e_r j) ≠ s) →
        ∃ τ ∈ K_r.tets, s.image fc1tCast0 ⊆ zhTetFinset τ) ∧
      (∀ j : Fin r,
        (∃ τ₁ ∈ K_r.tets,
          ({fc1tCast0 (e_r j).1, fc1tMidVert K₀.n j} : Finset (Fin (K₀.n + r))) ⊆ zhTetFinset τ₁) ∧
        (∃ τ₂ ∈ K_r.tets,
          ({fc1tCast0 (e_r j).2, fc1tMidVert K₀.n j} : Finset (Fin (K₀.n + r))) ⊆ zhTetFinset τ₂)) ∧
      (∀ τ ∈ K_r.tets, ∃ t ∈ K₀.tets,
        (∀ u : Fin K₀.n, fc1tCast0 u ∈ zhTetFinset τ → u ∈ zhTetFinset t) ∧
        (∀ j : Fin r, fc1tMidVert K₀.n j ∈ zhTetFinset τ →
          fc1tPairFinset (e_r j) ⊆ zhTetFinset t)) := by
    intro r
    induction r with
    | zero =>
      intro e_r _ _ _
      dsimp only [fc1tIterMan, fc1tIterTets, fc1tIterIncl]
      rw [hCast0_zero, Finset.image_id]
      refine ⟨hShell₀, ?_, ?_, fun j => Fin.elim0 j, ?_, fun j => Fin.elim0 j, ?_⟩
      · intro f'
        constructor
        · intro hf'; exact ⟨f', hf', (Finset.image_id).symm⟩
        · rintro ⟨f, hf, rfl⟩; rwa [Finset.image_id]
      · intro u; rfl
      · intro s _ ⟨t, ht, hsub⟩ _
        exact ⟨t, ht, by rwa [Finset.image_id]⟩
      · intro τ hτ
        exact ⟨τ, hτ, fun u hu => hu, fun j => Fin.elim0 j⟩
    | succ r ih =>
      intro e_r her_inj her_edge her_nbdry
      let e_prev : Fin r → Fin K₀.n × Fin K₀.n := fun j => e_r j.castSucc
      let p := e_r (Fin.last r)
      obtain ⟨hShell_p, hBdry_p, hInclC_p, hInclM_p, hUnb_p, hHalf_p, hPar_p⟩ :=
        ih e_prev
          (fun i j hij => Fin.castSucc_inj.mp (her_inj i.castSucc j.castSucc hij))
          (fun j => her_edge j.castSucc)
          (fun j => her_nbdry j.castSucc)
      let K_r := fc1tIterMan K₀ r e_prev
      let ι_r := fc1tIterIncl r ι_K₀ e_prev
      let f_r := f_minus_K₀.image (fc1tCast0 (m := r))
      let a' : Fin K_r.n := fc1tCast0 (m := r) p.1
      let b' : Fin K_r.n := fc1tCast0 (m := r) p.2
      have hab' : a' ≠ b' := fun h => (her_edge (Fin.last r)).1 (hCast0_inj h)
      have hex_ab' : ∃ τ ∈ K_r.tets, a' ∈ zhTetFinset τ ∧ b' ∈ zhTetFinset τ := by
        obtain ⟨t, ht, ha_t, hb_t⟩ := (her_edge (Fin.last r)).2
        have hsub_t : ({p.1, p.2} : Finset (Fin K₀.n)) ⊆ zhTetFinset t := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ha_t
          · rw [Finset.mem_singleton.mp hz']; exact hb_t
        have hnot_prev : ∀ j : Fin r, fc1tPairFinset (e_prev j) ≠ {p.1, p.2} := by
          intro j hj
          have heq_idx := her_inj j.castSucc (Fin.last r) hj
          exact Fin.castSucc_ne_last j heq_idx
        obtain ⟨τ, hτ, hsub_τ⟩ := hUnb_p {p.1, p.2}
          ((Finset.card_insert_le _ _).trans (by simp)) ⟨t, ht, hsub_t⟩ hnot_prev
        refine ⟨τ, hτ, ?_, ?_⟩
        · exact hsub_τ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
        · exact hsub_τ (Finset.mem_image_of_mem _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hnbdry_ab' : ∀ f' : Finset (Fin K_r.n), K_r.isBdryFace f' → ¬ (a' ∈ f' ∧ b' ∈ f') := by
        intro f' hf' ⟨ha', hb'⟩
        obtain ⟨f, hf, rfl⟩ := (hBdry_p f').mp hf'
        rcases Finset.mem_image.mp ha' with ⟨u₁, hu₁, heq₁⟩
        rcases Finset.mem_image.mp hb' with ⟨u₂, hu₂, heq₂⟩
        have ha_f : p.1 ∈ f := hCast0_inj heq₁ ▸ hu₁
        have hb_f : p.2 ∈ f := hCast0_inj heq₂ ▸ hu₂
        exact her_nbdry (Fin.last r) f hf ⟨ha_f, hb_f⟩
      obtain ⟨hShell_next, hBdry_next, hIncl_castSucc, hIncl_last⟩ :=
        hBisect W₁₁ t₀ K_r ι_r f_r a' b' hShell_p hab' hex_ab' hnbdry_ab'
      have hf_next_eq : f_r.image Fin.castSucc = f_minus_K₀.image (fc1tCast0 (m := r + 1)) := by
        dsimp only [f_r]
        rw [Finset.image_image, hCast0_succ_comp]
      rw [hf_next_eq] at hShell_next
      refine ⟨hShell_next, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro f'
        change (fc1iMidBisect K_r a' b').isBdryFace f' ↔ _
        rw [hBdry_next f']
        constructor
        · rintro ⟨f₁, hf₁, rfl⟩
          obtain ⟨f, hf, rfl⟩ := (hBdry_p f₁).mp hf₁
          exact ⟨f, hf, by rw [Finset.image_image, hCast0_succ_comp]⟩
        · rintro ⟨f, hf, rfl⟩
          refine ⟨f.image (fc1tCast0 (m := r)), (hBdry_p _).mpr ⟨f, hf, rfl⟩, ?_⟩
          rw [Finset.image_image, hCast0_succ_comp]
      · intro u
        rw [← hCast0_succ r u]
        exact (hIncl_castSucc (fc1tCast0 (m := r) u)).trans (hInclC_p u)
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · rw [← hMid_last r]
          exact hIncl_last.trans (by rw [hInclC_p p.1, hInclC_p p.2])
        · intro j₀
          rw [← hMid_succ r j₀]
          exact (hIncl_castSucc (fc1tMidVert K₀.n j₀)).trans (hInclM_p j₀)
      · intro s hs_card hs_tet hs_not
        have hs_not_prev : ∀ j : Fin r, fc1tPairFinset (e_prev j) ≠ s :=
          fun j => hs_not j.castSucc
        obtain ⟨τ, hτ, hsub_τ⟩ := hUnb_p s hs_card hs_tet hs_not_prev
        have himg_card : (s.image (fc1tCast0 (m := r))).card ≤ 2 :=
          Finset.card_image_le.trans hs_card
        have himg_ne : s.image (fc1tCast0 (m := r)) ≠ {a', b'} := by
          intro heq
          have heq_p : ({a', b'} : Finset (Fin K_r.n)) =
              (fc1tPairFinset p).image (fc1tCast0 (m := r)) := by
            simp [fc1tPairFinset, a', b']
          rw [heq_p] at heq
          exact hs_not (Fin.last r) (Finset.image_injective hCast0_inj heq).symm
        obtain ⟨τ', hτ', hsub_τ'⟩ :=
          hStepUnbisect K_r.tets a' b' (s.image (fc1tCast0 (m := r))) hab' himg_card himg_ne
            ⟨τ, hτ, hsub_τ⟩
        rw [Finset.image_image, hCast0_succ_comp] at hsub_τ'
        exact ⟨τ', hτ', hsub_τ'⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · obtain ⟨⟨τ₁, hτ₁, hsub₁⟩, ⟨τ₂, hτ₂, hsub₂⟩⟩ :=
            hStepHalfEdges K_r.tets a' b' hab' hex_ab'
          rw [hCast0_succ r p.1, hMid_last r] at hsub₁
          rw [hCast0_succ r p.2, hMid_last r] at hsub₂
          exact ⟨⟨τ₁, hτ₁, hsub₁⟩, ⟨τ₂, hτ₂, hsub₂⟩⟩
        · intro j₀
          obtain ⟨⟨τ₁, hτ₁, hsub₁⟩, ⟨τ₂, hτ₂, hsub₂⟩⟩ := hHalf_p j₀
          have hne_ab : ∀ u : Fin K₀.n,
              ({fc1tCast0 (m := r) u, fc1tMidVert K₀.n j₀} : Finset (Fin K_r.n)) ≠ {a', b'} := by
            intro u heq
            have hmem : fc1tMidVert K₀.n j₀ ∈ ({a', b'} : Finset (Fin K_r.n)) := by
              rw [← heq]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · have hv := congrArg Fin.val h1
              dsimp [fc1tMidVert, a', fc1tCast0] at hv
              omega
            · have hv := congrArg Fin.val (Finset.mem_singleton.mp h2)
              dsimp [fc1tMidVert, b', fc1tCast0] at hv
              omega
          obtain ⟨τ₁', hτ₁', hsub₁'⟩ := hStepUnbisect K_r.tets a' b'
            {fc1tCast0 (m := r) (e_prev j₀).1, fc1tMidVert K₀.n j₀} hab'
            ((Finset.card_insert_le _ _).trans (by simp))
            (hne_ab (e_prev j₀).1) ⟨τ₁, hτ₁, hsub₁⟩
          obtain ⟨τ₂', hτ₂', hsub₂'⟩ := hStepUnbisect K_r.tets a' b'
            {fc1tCast0 (m := r) (e_prev j₀).2, fc1tMidVert K₀.n j₀} hab'
            ((Finset.card_insert_le _ _).trans (by simp))
            (hne_ab (e_prev j₀).2) ⟨τ₂, hτ₂, hsub₂⟩
          simp only [Finset.image_insert, Finset.image_singleton,
            hCast0_succ, hMid_succ] at hsub₁' hsub₂'
          exact ⟨⟨τ₁', hτ₁', hsub₁'⟩, ⟨τ₂', hτ₂', hsub₂'⟩⟩
      · intro τ' hτ'
        obtain ⟨τ, hτ, hB_cast, hB_last⟩ := hStepParent K_r.tets a' b' τ' hτ'
        obtain ⟨t, ht, ht_cast, ht_mid⟩ := hPar_p τ hτ
        refine ⟨t, ht, ?_, ?_⟩
        · intro u hu
          rw [← hCast0_succ r u] at hu
          exact ht_cast u (hB_cast _ hu)
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · intro hj
            rw [← hMid_last r] at hj
            obtain ⟨ha_τ, hb_τ⟩ := hB_last hj
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ht_cast p.1 ha_τ
            · rw [Finset.mem_singleton.mp hz']
              exact ht_cast p.2 hb_τ
          · intro j₀ hj₀
            rw [← hMid_succ r j₀] at hj₀
            exact ht_mid j₀ (hB_cast _ hj₀)
  
  obtain ⟨hShell_K, hBdry_iff, hIncl_cast, hIncl_mid, hUnbisect, hHalfEdges, hParent⟩ :=
    hIterProps m e_fn he_inj (fun j => ⟨(he_valid j).1, (he_valid j).2.2⟩) he_nbdry
  intro K ι_K f_minus_K X₀ σ_side W_loop
  
  have hBasisExpand : ∀ {N : ℕ} (z : Fin N → ℝ),
      z = ∑ i : Fin N, z i • Pi.single i (1 : ℝ) := by
    intro N z
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hCast_eq_castAdd : fc1tCast0 (n₀ := K₀.n) (m := m) = Fin.castAdd m := by
    funext u; exact Fin.ext rfl
  have hMid_eq_natAdd : fc1tMidVert K₀.n (m := m) = Fin.natAdd K₀.n := by
    funext j; exact Fin.ext rfl
  have hClear : ∀ τ ∈ K.tets, (zhTetFinset τ ∩ X₀).Nonempty →
      Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset τ))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
      ∀ v ∈ zhTetFinset τ, ∀ f' : Finset (Fin K.n), K.isBdryFace f' → v ∉ f' := by
    intro τ hτ ⟨x, hx⟩
    obtain ⟨hx_τ, hx_X0⟩ := Finset.mem_inter.mp hx
    have hx_ge : K₀.n ≤ x.val := (Finset.mem_filter.mp hx_X0).2
    have hx_lt : x.val < K₀.n + m := x.isLt
    let j₀ : Fin m := ⟨x.val - K₀.n, by omega⟩
    have hx_mid : fc1tMidVert K₀.n j₀ = x := by
      apply Fin.ext
      dsimp [fc1tMidVert, j₀]
      omega
    obtain ⟨t, ht_mem, ht_cast, ht_mid⟩ := hParent τ hτ
    have hj0_sub : fc1tPairFinset (e_fn j₀) ⊆ zhTetFinset t :=
      ht_mid j₀ (hx_mid.symm ▸ hx_τ)
    obtain ⟨_, hDisj_t, hNoBdry_t⟩ := ht_active t ht_mem ⟨j₀, hj0_sub⟩
    refine ⟨?_, ?_⟩
    · have hCarrier_sub : ι_K '' zhSimplexCarrier (K₀.n + m) (zhTetFinset τ) ⊆
          ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t) := by
        rintro y ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
        let w₀ : Fin K₀.n → ℝ := fun u =>
          w (fc1tCast0 u) +
          (∑ j : Fin m, if u = (e_fn j).1 then (1 / 2 : ℝ) * w (fc1tMidVert K₀.n j) else 0) +
          (∑ j : Fin m, if u = (e_fn j).2 then (1 / 2 : ℝ) * w (fc1tMidVert K₀.n j) else 0)
        refine ⟨w₀, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro u
          refine add_nonneg (add_nonneg (hw_nn _) (Finset.sum_nonneg fun j _ => ?_))
            (Finset.sum_nonneg fun j _ => ?_)
          · split_ifs
            · exact mul_nonneg (by norm_num) (hw_nn _)
            · exact le_rfl
          · split_ifs
            · exact mul_nonneg (by norm_num) (hw_nn _)
            · exact le_rfl
        · dsimp only [w₀]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hsum1 : (∑ u : Fin K₀.n, ∑ j : Fin m,
              if u = (e_fn j).1 then (1 / 2 : ℝ) * w (fc1tMidVert K₀.n j) else 0) =
              ∑ j : Fin m, (1 / 2 : ℝ) * w (fc1tMidVert K₀.n j) := by
            rw [Finset.sum_comm]
            simp
          have hsum2 : (∑ u : Fin K₀.n, ∑ j : Fin m,
              if u = (e_fn j).2 then (1 / 2 : ℝ) * w (fc1tMidVert K₀.n j) else 0) =
              ∑ j : Fin m, (1 / 2 : ℝ) * w (fc1tMidVert K₀.n j) := by
            rw [Finset.sum_comm]
            simp
          rw [hsum1, hsum2, add_assoc, ← Finset.sum_add_distrib]
          have hhalf : (∑ j : Fin m,
              ((1 / 2 : ℝ) * w (fc1tMidVert K₀.n j) + (1 / 2 : ℝ) * w (fc1tMidVert K₀.n j))) =
              ∑ j : Fin m, w (fc1tMidVert K₀.n j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hhalf, hCast_eq_castAdd, hMid_eq_natAdd, ← Fin.sum_univ_add w]
          exact hw_sum
        · intro u hu_not
          dsimp only [w₀]
          have hw_cast0 : w (fc1tCast0 u) = 0 :=
            hw_supp _ (fun hc => hu_not (ht_cast u hc))
          have hw_s1 : (∑ j : Fin m,
              if u = (e_fn j).1 then (1 / 2 : ℝ) * w (fc1tMidVert K₀.n j) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with h1
            · subst h1
              have hnot_m : fc1tMidVert K₀.n j ∉ zhTetFinset τ :=
                fun hm => hu_not (ht_mid j hm (Finset.mem_insert_self _ _))
              rw [hw_supp _ hnot_m, mul_zero]
            · rfl
          have hw_s2 : (∑ j : Fin m,
              if u = (e_fn j).2 then (1 / 2 : ℝ) * w (fc1tMidVert K₀.n j) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with h2
            · subst h2
              have hnot_m : fc1tMidVert K₀.n j ∉ zhTetFinset τ :=
                fun hm => hu_not (ht_mid j hm
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              rw [hw_supp _ hnot_m, mul_zero]
            · rfl
          rw [hw_cast0, hw_s1, hw_s2, add_zero, add_zero]
        · conv_lhs => rw [hBasisExpand w₀]
          rw [map_sum]
          simp only [map_smul]
          dsimp only [w₀]
          simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, zero_smul]
          have hv1 : (∑ x : Fin K₀.n, ∑ i : Fin m,
              if x = (e_fn i).1 then
                ((1 / 2 : ℝ) * w (fc1tMidVert K₀.n i)) • ι_K₀ (Pi.single x 1)
              else 0) =
              ∑ i : Fin m, ((1 / 2 : ℝ) * w (fc1tMidVert K₀.n i)) •
                ι_K₀ (Pi.single (e_fn i).1 1) := by
            rw [Finset.sum_comm]
            simp
          have hv2 : (∑ x : Fin K₀.n, ∑ i : Fin m,
              if x = (e_fn i).2 then
                ((1 / 2 : ℝ) * w (fc1tMidVert K₀.n i)) • ι_K₀ (Pi.single x 1)
              else 0) =
              ∑ i : Fin m, ((1 / 2 : ℝ) * w (fc1tMidVert K₀.n i)) •
                ι_K₀ (Pi.single (e_fn i).2 1) := by
            rw [Finset.sum_comm]
            simp
          rw [hv1, hv2, add_assoc, ← Finset.sum_add_distrib]
          have hv_cast : (∑ x : Fin K₀.n, w (fc1tCast0 x) • ι_K₀ (Pi.single x 1)) =
              ∑ x : Fin K₀.n, w (Fin.castAdd m x) • ι_K (Pi.single (Fin.castAdd m x) 1) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← hIncl_cast x, hCast_eq_castAdd]
          have hv_mid : (∑ i : Fin m,
              (((1 / 2 : ℝ) * w (fc1tMidVert K₀.n i)) • ι_K₀ (Pi.single (e_fn i).1 1) +
               ((1 / 2 : ℝ) * w (fc1tMidVert K₀.n i)) • ι_K₀ (Pi.single (e_fn i).2 1))) =
              ∑ i : Fin m, w (Fin.natAdd K₀.n i) • ι_K (Pi.single (Fin.natAdd K₀.n i) 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm (1 / 2 : ℝ), mul_smul, mul_smul,
              ← smul_add, ← hIncl_mid i, hMid_eq_natAdd]
          rw [hv_cast, hv_mid, ← Fin.sum_univ_add (fun v => w v • ι_K (Pi.single v 1))]
          simp only [← map_smul, ← map_sum]
          exact congrArg ι_K (hBasisExpand w).symm
      exact Disjoint.mono_left hCarrier_sub hDisj_t
    · intro v hv_τ f' hf' hv_f'
      obtain ⟨f, hf, rfl⟩ := (hBdry_iff f').mp hf'
      rcases Finset.mem_image.mp hv_f' with ⟨u, hu_f, rfl⟩
      exact hNoBdry_t u (ht_cast u hv_τ) f hf hu_f
  
  have hZero_iff : ∀ v : Fin K.n, σ_side v = 0 ↔ v ∈ X₀ := by
    intro v
    dsimp only [σ_side, fc1tSideSign, X₀, fc1tSliceVerts]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases hlt : v.val < K₀.n
    · simp only [hlt, ↓reduceDIte]
      constructor
      · intro h0
        rcases hσ₀_pm ⟨v.val, hlt⟩ with hneg | hpos <;> omega
      · intro hge; omega
    · simp only [hlt, ↓reduceDIte]
      exact ⟨fun _ => by omega, fun _ => trivial⟩
  have hCast_not_X0 : ∀ u : Fin K₀.n, fc1tCast0 (m := m) u ∉ X₀ := by
    intro u hu
    have hge := (Finset.mem_filter.mp hu).2
    dsimp [fc1tCast0] at hge
    omega
  have hMid_mem_X0 : ∀ j : Fin m, fc1tMidVert K₀.n j ∈ X₀ := by
    intro j
    dsimp only [X₀, fc1tSliceVerts]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp [fc1tMidVert]; omega⟩
  have hSide_cast : ∀ u : Fin K₀.n, σ_side (fc1tCast0 u) = σ₀ u := by
    intro u
    simp [σ_side, fc1tSideSign, fc1tCast0, u.isLt]
  let M := W₀.length
  have hM_pos : 0 < M := by omega
  let dflt : Fin K.n := fc1tCast0 (W₀[0]'hM_pos)
  let ValidOpenSteps (A : List (Fin K.n)) (t_end : Fin K.n) : Prop :=
    ∀ i : ℕ, i < A.length →
      let u := A.getD i dflt
      let v := (A ++ [t_end]).getD (i + 1) dflt
      (∃ t ∈ K.tets, ({u, v} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
      ¬ (u ∈ X₀ ∧ v ∈ X₀)
  let openPred (A : List (Fin K.n)) (t_end : Fin K.n) (i : ℕ) : Bool :=
    decide (0 < i) &&
    decide ((A.getD i dflt) ∈ X₀ ∧
      σ_side (A.getD (i - 1) dflt) * σ_side ((A ++ [t_end]).getD (i + 1) dflt) = -1)
  let openCrossCount (A : List (Fin K.n)) (t_end : Fin K.n) : ℕ :=
    ((List.range A.length).filter (openPred A t_end)).length
  have hNext_append_left : ∀ (A B : List (Fin K.n)) (t_end : Fin K.n) (i : ℕ),
      0 < B.length → i < A.length →
      ((A ++ B) ++ [t_end]).getD (i + 1) dflt = (A ++ [B.getD 0 dflt]).getD (i + 1) dflt := by
    intro A B t_end i hB hi
    rw [List.append_assoc]
    by_cases hi1 : i + 1 < A.length
    · rw [List.getD_append A (B ++ [t_end]) dflt (i + 1) hi1,
          List.getD_append A [B.getD 0 dflt] dflt (i + 1) hi1]
    · have hi_eq : i + 1 = A.length := by omega
      rw [hi_eq,
          List.getD_append_right A (B ++ [t_end]) dflt A.length le_rfl,
          List.getD_append_right A [B.getD 0 dflt] dflt A.length le_rfl,
          Nat.sub_self,
          List.getD_append B [t_end] dflt 0 hB]
      simp
  have hValid_append : ∀ (A B : List (Fin K.n)) (t_end : Fin K.n),
      0 < B.length →
      ValidOpenSteps A (B.getD 0 dflt) →
      ValidOpenSteps B t_end →
      ValidOpenSteps (A ++ B) t_end := by
    intro A B t_end hB hVA hVB i hi
    rw [List.length_append] at hi
    by_cases hiA : i < A.length
    · have hu : (A ++ B).getD i dflt = A.getD i dflt := List.getD_append A B dflt i hiA
      have hv := hNext_append_left A B t_end i hB hiA
      dsimp only
      rw [hu, hv]
      exact hVA i hiA
    · have hle : A.length ≤ i := by omega
      have hq : i - A.length < B.length := by omega
      have hu : (A ++ B).getD i dflt = B.getD (i - A.length) dflt :=
        List.getD_append_right A B dflt i hle
      have hv : ((A ++ B) ++ [t_end]).getD (i + 1) dflt =
          (B ++ [t_end]).getD (i - A.length + 1) dflt := by
        rw [List.append_assoc, List.getD_append_right A (B ++ [t_end]) dflt (i + 1) (by omega)]
        congr 1; omega
      dsimp only
      rw [hu, hv]
      exact hVB (i - A.length) hq
  have hCount_append : ∀ (A B : List (Fin K.n)) (t_end : Fin K.n),
      0 < B.length →
      B.getD 0 dflt ∉ X₀ →
      openCrossCount (A ++ B) t_end = openCrossCount A (B.getD 0 dflt) + openCrossCount B t_end := by
    intro A B t_end hB hB0
    dsimp only [openCrossCount]
    rw [List.length_append, List.range_add, List.filter_append, List.length_append,
        List.filter_map, List.length_map]
    congr 1
    · congr 1
      refine List.filter_congr fun i hi => ?_
      have hiA : i < A.length := List.mem_range.mp hi
      dsimp only [openPred]
      by_cases hipos : 0 < i
      · have hi_sub : i - 1 < A.length := by omega
        rw [List.getD_append A B dflt i hiA,
            List.getD_append A B dflt (i - 1) hi_sub,
            hNext_append_left A B t_end i hB hiA]
      · simp [hipos]
    · congr 1
      refine List.filter_congr fun q hq => ?_
      have hqB : q < B.length := List.mem_range.mp hq
      dsimp only [Function.comp_apply, openPred]
      by_cases hq0 : q = 0
      · subst hq0
        rw [Nat.add_zero, List.getD_append_right A B dflt A.length le_rfl, Nat.sub_self]
        have hdecB0 : decide (B.getD 0 dflt ∈ X₀ ∧
            σ_side ((A ++ B).getD (A.length - 1) dflt) *
              σ_side (((A ++ B) ++ [t_end]).getD (A.length + 1) dflt) = -1) = false :=
          decide_eq_false (fun h => hB0 h.1)
        rw [hdecB0, Bool.and_false]
        rfl
      · have hqpos : 0 < q := by omega
        have hapos : 0 < A.length + q := by omega
        have hcur : (A ++ B).getD (A.length + q) dflt = B.getD q dflt := by
          rw [List.getD_append_right A B dflt (A.length + q) (by omega)]
          simp
        have hprev : (A ++ B).getD (A.length + q - 1) dflt = B.getD (q - 1) dflt := by
          have heq : A.length + q - 1 = A.length + (q - 1) := by omega
          rw [heq, List.getD_append_right A B dflt (A.length + (q - 1)) (by omega)]
          simp
        have hnext : ((A ++ B) ++ [t_end]).getD (A.length + q + 1) dflt =
            (B ++ [t_end]).getD (q + 1) dflt := by
          rw [List.append_assoc,
              List.getD_append_right A (B ++ [t_end]) dflt (A.length + q + 1) (by omega)]
          congr 1; omega
        rw [decide_eq_true hapos, decide_eq_true hqpos, hcur, hprev, hnext]
  
  let seg : Fin M → List (Fin K.n) := fun k =>
    let u := W₀[k.val]'k.isLt
    let v := W₀[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    match (List.finRange m).find? (fun j => decide (fc1tPairFinset (e_fn j) = {u, v})) with
    | some j => [fc1tCast0 u, fc1tMidVert K₀.n j]
    | none   => [fc1tCast0 u]
  let isCrossStep : Fin M → Bool := fun k =>
    let u := W₀[k.val]'k.isLt
    let v := W₀[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    decide (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v})
  let endV : ℕ → Fin K.n := fun r =>
    fc1tCast0 (W₀[r % M]'(Nat.mod_lt _ hM_pos))
  have hSeg_props : ∀ k : Fin M,
      1 ≤ (seg k).length ∧
      (seg k).getD 0 dflt = fc1tCast0 (W₀[k.val]'k.isLt) ∧
      ValidOpenSteps (seg k) (endV (k.val + 1)) ∧
      openCrossCount (seg k) (endV (k.val + 1)) = if isCrossStep k then 1 else 0 := by
    intro k
    let u₀ := W₀[k.val]'k.isLt
    let v₀ := W₀[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)
    dsimp only [seg, isCrossStep, endV]
    cases hfind : (List.finRange m).find?
        (fun j => decide (fc1tPairFinset (e_fn j) = {u₀, v₀})) with
    | none =>
      have hno_j : ∀ j : Fin m, fc1tPairFinset (e_fn j) ≠ {u₀, v₀} := by
        intro j hj
        have hmem_fr : j ∈ List.finRange m := List.mem_finRange j
        exact (List.find?_eq_none.mp hfind j hmem_fr) (decide_eq_true hj)
      have hdec_false : decide (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u₀, v₀}) = false :=
        decide_eq_false (fun ⟨j, hj⟩ => hno_j j hj)
      refine ⟨by simp, by simp, ?_, ?_⟩
      · intro i hi
        simp only [List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.singleton_append, List.getD_cons_zero, List.getD_cons_succ]
        obtain ⟨τ, hτ, hsub⟩ := hUnbisect {u₀, v₀}
          ((Finset.card_insert_le _ _).trans (by simp)) (hEdges₀ k) hno_j
        simp only [Finset.image_insert, Finset.image_singleton] at hsub
        exact ⟨⟨τ, hτ, hsub⟩, fun hboth => hCast_not_X0 u₀ hboth.1⟩
      · change openCrossCount [fc1tCast0 u₀] (fc1tCast0 v₀) =
            if decide (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u₀, v₀}) = true then 1 else 0
        simp only [hdec_false, Bool.false_eq_true, ↓reduceIte]
        dsimp [openCrossCount, openPred]
        rfl
    | some j =>
      have hj_dec : decide (fc1tPairFinset (e_fn j) = {u₀, v₀}) = true :=
        @List.find?_some _ (fun j' => decide (fc1tPairFinset (e_fn j') = {u₀, v₀})) j _ hfind
      have hj_eq : fc1tPairFinset (e_fn j) = {u₀, v₀} := of_decide_eq_true hj_dec
      have hdec_true : decide (∃ j' : Fin m, fc1tPairFinset (e_fn j') = {u₀, v₀}) = true :=
        decide_eq_true ⟨j, hj_eq⟩
      have hu_mem : u₀ = (e_fn j).1 ∨ u₀ = (e_fn j).2 := by
        have h : u₀ ∈ fc1tPairFinset (e_fn j) := by
          rw [hj_eq]; exact Finset.mem_insert_self _ _
        simpa [fc1tPairFinset] using h
      have hv_mem : v₀ = (e_fn j).1 ∨ v₀ = (e_fn j).2 := by
        have h : v₀ ∈ fc1tPairFinset (e_fn j) := by
          rw [hj_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simpa [fc1tPairFinset] using h
      have hhalf_u : ∃ τ ∈ K.tets,
          ({fc1tCast0 u₀, fc1tMidVert K₀.n j} : Finset (Fin K.n)) ⊆ zhTetFinset τ := by
        rcases hu_mem with h1 | h2
        · rw [h1]; exact (hHalfEdges j).1
        · rw [h2]; exact (hHalfEdges j).2
      have hhalf_v : ∃ τ ∈ K.tets,
          ({fc1tMidVert K₀.n j, fc1tCast0 v₀} : Finset (Fin K.n)) ⊆ zhTetFinset τ := by
        rw [Finset.pair_comm]
        rcases hv_mem with h1 | h2
        · rw [h1]; exact (hHalfEdges j).1
        · rw [h2]; exact (hHalfEdges j).2
      have hprod_neg1 : σ₀ u₀ * σ₀ v₀ = -1 := by
        have hopp_uv : σ₀ u₀ ≠ σ₀ v₀ := by
          intro hsame
          have ha_mem : (e_fn j).1 = u₀ ∨ (e_fn j).1 = v₀ := by
            have h : (e_fn j).1 ∈ ({u₀, v₀} : Finset (Fin K₀.n)) := by
              rw [← hj_eq]; exact Finset.mem_insert_self _ _
            simpa using h
          have hb_mem : (e_fn j).2 = u₀ ∨ (e_fn j).2 = v₀ := by
            have h : (e_fn j).2 ∈ ({u₀, v₀} : Finset (Fin K₀.n)) := by
              rw [← hj_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simpa using h
          apply (he_valid j).2.1
          rcases ha_mem with ha | ha <;> rcases hb_mem with hb | hb <;>
            simp [ha, hb, hsame]
        rcases hσ₀_pm u₀ with hu1 | hu1 <;> rcases hσ₀_pm v₀ with hv1 | hv1 <;>
          (rw [hu1, hv1] at hopp_uv ⊢; first | exact absurd rfl hopp_uv | rfl)
      refine ⟨by simp, by simp, ?_, ?_⟩
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
          exact ⟨hhalf_u, fun hboth => hCast_not_X0 u₀ hboth.1⟩
        · simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
          exact ⟨hhalf_v, fun hboth => hCast_not_X0 v₀ hboth.2⟩
      · change openCrossCount [fc1tCast0 u₀, fc1tMidVert K₀.n j] (fc1tCast0 v₀) =
            if decide (∃ j' : Fin m, fc1tPairFinset (e_fn j') = {u₀, v₀}) = true then 1 else 0
        simp only [hdec_true, ↓reduceIte]
        dsimp only [openCrossCount]
        have hr2 : List.range ([fc1tCast0 u₀, fc1tMidVert K₀.n j] : List (Fin K.n)).length =
            [0, 1] := rfl
        rw [hr2]
        have hp0 : openPred [fc1tCast0 u₀, fc1tMidVert K₀.n j] (fc1tCast0 v₀) 0 = false := rfl
        have hp1 : openPred [fc1tCast0 u₀, fc1tMidVert K₀.n j] (fc1tCast0 v₀) 1 = true := by
          dsimp only [openPred]
          simp only [Nat.zero_lt_one, decide_true, Bool.true_and, Nat.sub_self,
            List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
            decide_eq_true_eq]
          rw [hSide_cast u₀, hSide_cast v₀]
          exact ⟨hMid_mem_X0 j, hprod_neg1⟩
        simp [List.filter, hp0, hp1]
  
  let P_pref : ℕ → List (Fin K.n) := fun r => ((List.finRange M).take r).flatMap seg
  have hTake1 : (List.finRange M).take 1 = [⟨0, hM_pos⟩] := by
    have h := @List.take_add_one (Fin M) (List.finRange M) 0
    have h0len : 0 < (List.finRange M).length := by simp [hM_pos]
    rw [List.take_zero, List.nil_append, List.getElem?_eq_getElem h0len,
        List.getElem_finRange] at h
    exact h
  have hPref : ∀ r : ℕ, 1 ≤ r → r ≤ M →
      r ≤ (P_pref r).length ∧
      (P_pref r).getD 0 dflt = fc1tCast0 (W₀[0]'hM_pos) ∧
      ValidOpenSteps (P_pref r) (endV r) ∧
      openCrossCount (P_pref r) (endV r) =
        (((List.finRange M).take r).filter isCrossStep).length := by
    intro r hr1
    induction r with
    | zero => omega
    | succ q ih =>
      intro hqM
      by_cases hq0 : q = 0
      · subst hq0
        dsimp only [P_pref]
        rw [hTake1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        obtain ⟨hlen1, hget0, hval1, hcnt1⟩ := hSeg_props ⟨0, hM_pos⟩
        refine ⟨hlen1, hget0, hval1, ?_⟩
        rw [hcnt1]
        by_cases hc : isCrossStep ⟨0, hM_pos⟩ <;> simp [hc]
      · have hq1 : 1 ≤ q := by omega
        have hq_lt : q < M := by omega
        obtain ⟨hlen_q, hget_q, hval_q, hcnt_q⟩ := ih hq1 (by omega)
        have hq_fr : q < (List.finRange M).length := by simp [hq_lt]
        have htake_succ : (List.finRange M).take (q + 1) =
            (List.finRange M).take q ++ [⟨q, hq_lt⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hq_fr, List.getElem_finRange]
          rfl
        have hP_succ : P_pref (q + 1) = P_pref q ++ seg ⟨q, hq_lt⟩ := by
          dsimp only [P_pref]
          rw [htake_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        obtain ⟨hlen_s, hget_s, hval_s, hcnt_s⟩ := hSeg_props ⟨q, hq_lt⟩
        have hend_q : (seg ⟨q, hq_lt⟩).getD 0 dflt = endV q := by
          rw [hget_s]
          dsimp only [endV]
          congr 1
          congr 1
          exact (Nat.mod_eq_of_lt hq_lt).symm
        rw [hP_succ]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.length_append]; omega
        · rw [List.getD_append (P_pref q) (seg ⟨q, hq_lt⟩) dflt 0 (by omega)]
          exact hget_q
        · refine hValid_append (P_pref q) (seg ⟨q, hq_lt⟩) (endV (q + 1)) (by omega) ?_ hval_s
          rw [hend_q]; exact hval_q
        · rw [hCount_append (P_pref q) (seg ⟨q, hq_lt⟩) (endV (q + 1)) (by omega)
            (by rw [hget_s]; exact hCast_not_X0 _),
            hend_q, hcnt_q, hcnt_s, htake_succ, List.filter_append, List.length_append]
          by_cases hc : isCrossStep ⟨q, hq_lt⟩ <;> simp [hc]
  
  obtain ⟨hLen_PM, hGet0_PM, hVal_PM, hCnt_PM⟩ := hPref M (by omega) le_rfl
  have hTakeM : (List.finRange M).take M = List.finRange M :=
    List.take_of_length_le (by simp)
  have hPM_eq : P_pref M = W_loop := by
    dsimp only [P_pref, W_loop, fc1tSubdivWalk, M]
    rw [hTakeM]
    rfl
  rw [hPM_eq] at hLen_PM hGet0_PM hVal_PM
  rw [hPM_eq, hTakeM] at hCnt_PM
  have hend_M : endV M = W_loop.getD 0 dflt := by
    rw [hGet0_PM]
    dsimp only [endV]
    congr 1
    simp [Nat.mod_self]
  rw [hend_M] at hVal_PM hCnt_PM
  have hLen_loop : 3 ≤ W_loop.length := le_trans hLen₀ hLen_PM
  have hL_pos : 0 < W_loop.length := by omega
  have hCycNext_eq : ∀ k : Fin W_loop.length,
      W_loop[(k.val + 1) % W_loop.length]'(Nat.mod_lt _ hL_pos) =
      (W_loop ++ [W_loop.getD 0 dflt]).getD (k.val + 1) dflt := by
    intro k
    by_cases hk1 : k.val + 1 < W_loop.length
    · have hmod : (k.val + 1) % W_loop.length = k.val + 1 := Nat.mod_eq_of_lt hk1
      rw [List.getD_append W_loop [W_loop.getD 0 dflt] dflt (k.val + 1) hk1,
          List.getD_eq_getElem _ dflt hk1]
      congr 1
    · have hk_eq : k.val + 1 = W_loop.length := by omega
      rw [hk_eq, List.getD_append_right W_loop [W_loop.getD 0 dflt] dflt W_loop.length le_rfl,
          Nat.sub_self, List.getD_cons_zero, List.getD_eq_getElem _ dflt hL_pos]
      congr 1
      exact Nat.mod_self _
  have hFinRange_val : ∀ N : ℕ, (List.finRange N).map Fin.val = List.range N := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [List.finRange_succ_last, List.range_succ, List.map_append, List.map_map]
      simp [Function.comp_def, ih]
  have hWalkCross_eq : fc1WalkCrossMod2 X₀ σ_side W_loop = 1 := by
    dsimp only [fc1WalkCrossMod2]
    have hlen_eq :
        ((List.finRange W_loop.length).filter (fun k =>
          let prev := W_loop[(k.val + W_loop.length - 1) % W_loop.length]'(Nat.mod_lt _ hL_pos)
          let cur  := W_loop[k.val]'k.isLt
          let next := W_loop[(k.val + 1) % W_loop.length]'(Nat.mod_lt _ hL_pos)
          decide (cur ∈ X₀ ∧ σ_side prev * σ_side next = -1))).length =
        openCrossCount W_loop (W_loop.getD 0 dflt) := by
      dsimp only [openCrossCount]
      rw [← hFinRange_val W_loop.length, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun k _ => ?_
      dsimp only [Function.comp_apply, openPred]
      have hcur_eq : W_loop.getD k.val dflt = W_loop[k.val]'k.isLt :=
        List.getD_eq_getElem W_loop dflt k.isLt
      by_cases hk0 : k.val = 0
      · have hcur0 : W_loop[k.val]'k.isLt = fc1tCast0 (W₀[0]'hM_pos) := by
          rw [← hcur_eq, hk0, hGet0_PM]
        have hnotX0 : W_loop[k.val]'k.isLt ∉ X₀ := by
          rw [hcur0]; exact hCast_not_X0 _
        rw [decide_eq_false (fun h => hnotX0 h.1), hk0]
        rfl
      · have hkpos : 0 < k.val := by omega
        have hksub : k.val - 1 < W_loop.length := by omega
        have hmod_prev : (k.val + W_loop.length - 1) % W_loop.length = k.val - 1 := by
          have h1 : k.val + W_loop.length - 1 = (k.val - 1) + W_loop.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hksub]
        have hprev_eq : W_loop.getD (k.val - 1) dflt =
            W_loop[(k.val + W_loop.length - 1) % W_loop.length]'(Nat.mod_lt _ hL_pos) := by
          rw [List.getD_eq_getElem W_loop dflt hksub]
          congr 1
          exact hmod_prev.symm
        have hnext_eq := (hCycNext_eq k).symm
        rw [decide_eq_true hkpos, Bool.true_and, hcur_eq, hprev_eq, hnext_eq]
    rw [hlen_eq, hCnt_PM]
    exact hOdd₀
  refine ⟨hShell_K, hClear, hZero_iff, hLen_loop, ?_, hWalkCross_eq⟩
  intro k
  have hk_val := hVal_PM k.val k.isLt
  have hu_eq : W_loop[k.val]'k.isLt = W_loop.getD k.val dflt :=
    (List.getD_eq_getElem W_loop dflt k.isLt).symm
  have hv_eq := hCycNext_eq k
  dsimp only at hk_val ⊢
  rw [hu_eq, hv_eq]
  exact hk_val

